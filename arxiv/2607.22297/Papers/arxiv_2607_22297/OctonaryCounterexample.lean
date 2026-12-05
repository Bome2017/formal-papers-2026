module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Alderson, "On the Maximality of
   Additive Codes", arXiv:2607.22297 (v1), https://arxiv.org/abs/2607.22297. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.LinearSet.BlockingSet
public import Papers.arxiv_2607_22297.BinarySixDim
public import Papers.arxiv_2607_22297.KFourIncidence
public import Papers.arxiv_2607_22297.SemilinearEquivalence

import PaperLib.LinearAlgebra.LinearSet.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.Algebra.CharP.Two

/-!
# The Octonary $(30, 2, 24)_{8/2}$ Counterexample and Blocking Geometry

This module formalizes Section 7.2 ("The code"), Remarks `rem:sevensharp`, `rem:contrast`, and
`rem:properlyadd`, and the Section 9 blocking-without-solid property from Alderson
(`arXiv:2607.22297v1`), under standard Lean axioms:

1. **Construction and properties (`defn:codeC`, `prop:codeC`)**: `w34Enum`, `octonaryCoordMap`,
   `octonaryCodeEncode`, `octonaryCode`, `octonaryCodeEncoding`, `isAdditiveCode_octonaryCode`,
   `isNondegenerateCode_octonaryCode`, `isFaithfulCode_octonaryCode`,
   `octonaryCode_two_distance`, `dualSystem_octonaryCode`, `fatPoints_octonaryCode`, and
   `ncard_fatPoints_octonaryCode`.
2. **Non-additive-extendability and explicit extension (`prop:noadd`, `prop:ext`, `thm:counter`)**:
   `not_isAdditivelyExtendable_octonaryCode`, `octonaryTransversal`, `octonarySubspaceV`,
   `octonarySubspaceV_mem_W34`, `octonaryTransversal_ncard`,
   `affineDirectionSet_octonaryTransversal`, `isExtendable_octonaryCode`, the explicit
   $(31, 2, 25)_8$-extension `octonaryCodeExt`, `octonaryCode_extendable_not_additivelyExtendable`,
   and the concrete `GaloisField 2 3` witness `exists_extendable_not_additivelyExtendable_30_8_2`.
3. **Remarks and Section 9 geometry (`rem:properlyadd`, `rem:sevensharp`, `rem:contrast`)**:
   `octonaryCode_not_semilinearlyEquiv_linear`, `sidonSeven6` (`sidonSeven_fin_six_no_plane`),
   `contrast_sixteen_vs_eight`, and `octonaryCode_fatPoints_blocking_and_no_solid`.

## Main declarations

* `w34Enum`, `octonaryCoordMap`, `octonaryCodeEncode`, `octonaryCode`, `octonaryFin6Equiv`,
  `octonaryCodeEncoding`
* `isAdditiveCode_octonaryCode`, `isNondegenerateCode_octonaryCode`,
  `isFaithfulCode_octonaryCode`, `octonaryCode_two_distance`, `dualSystem_octonaryCode`,
  `fatPoints_octonaryCode`, `ncard_fatPoints_octonaryCode`
* `not_isAdditivelyExtendable_octonaryCode`, `octonaryTransversal`, `octonarySubspaceV`,
  `octonarySubspaceV_mem_W34`, `octonaryTransversal_ncard`,
  `affineDirectionSet_octonaryTransversal`, `isExtendable_octonaryCode`, `octonaryCodeExt`,
  `isGeneralCode_octonaryCodeExt`, `isExtensionOf_octonaryCodeExt`
* `octonaryCode_extendable_not_additivelyExtendable`,
  `exists_extendable_not_additivelyExtendable_30_8_2`
* `octonaryCode_not_semilinearlyEquiv_linear`, `sidonSeven6`, `sidonSeven_fin_six_no_plane`,
  `contrast_sixteen_vs_eight`, `octonaryCode_fatPoints_blocking_and_no_solid`

## Source correspondence

Citing `Additive-Extensions-Arxiv.tex` (`arXiv:2607.22297v1`):

* Section `\label{sec:counter}`, Definition `\label{defn:codeC}` and Proposition
  `\label{prop:codeC}`: `w34Enum`, `octonaryCoordMap`, `octonaryCodeEncode`, `octonaryCode`,
  `isAdditiveCode_octonaryCode`, `isNondegenerateCode_octonaryCode`,
  `isFaithfulCode_octonaryCode`, `octonaryCode_two_distance`, `dualSystem_octonaryCode`,
  `fatPoints_octonaryCode`, `ncard_fatPoints_octonaryCode`.
* Proposition `\label{prop:noadd}`: `not_isAdditivelyExtendable_octonaryCode`.
* Proposition `\label{prop:ext}`: `octonaryTransversal`, `octonarySubspaceV`,
  `octonarySubspaceV_mem_W34`, `octonaryTransversal_ncard`,
  `affineDirectionSet_octonaryTransversal`, `isExtendable_octonaryCode`, `octonaryCodeExt`,
  `isGeneralCode_octonaryCodeExt`, `isExtensionOf_octonaryCodeExt`.
* Theorem `\label{thm:counter}`: `octonaryCode_extendable_not_additivelyExtendable`,
  `exists_extendable_not_additivelyExtendable_30_8_2`.
* Remark `\label{rem:properlyadd}`: `octonaryCode_not_semilinearlyEquiv_linear`.
* Remark `\label{rem:sevensharp}`: `sidonSeven6`, `sidonSeven_fin_six_no_plane`.
* Remark `\label{rem:contrast}`: `contrast_sixteen_vs_eight`.
* Section `\label{sec:remarks}` (blocking without a solid):
  `octonaryCode_fatPoints_blocking_and_no_solid`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22297

open scoped LinearAlgebra.Projectivization

/-! ### 1. Construction of $C$ (`defn:codeC`) and `prop:codeC` -/

section CodeConstruction

/-- Chosen bijection enumerating the `30` subspaces of `W34` (`defn:codeC`). -/
noncomputable def w34Enum : Fin 30 ≃ W34 :=
  let _ : Finite W34 := finite_W34.to_subtype
  let _ : Fintype W34 := Fintype.ofFinite W34
  (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_W34])).symm

/-- Every enumerated subspace `w34Enum j` belongs to `W34`. -/
theorem w34Enum_mem (j : Fin 30) : (w34Enum j).1 ∈ W34 :=
  (w34Enum j).2

private noncomputable def coordMapOfW34 (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) (W : Submodule (ZMod 2) (Fin 6 → ZMod 2))
    (hW : W ∈ W34) :
    {ρ : (Fin 6 → ZMod 2) →ₗ[ZMod 2] K // LinearMap.ker ρ = W ∧ Function.Surjective ρ} := by
  have _ : FiniteDimensional (ZMod 2) K := Module.finite_of_finrank_eq_succ hK
  have hdimW : Module.finrank (ZMod 2) W = 3 := (mem_W34_iff.mp hW).1
  have hsum : Module.finrank (ZMod 2) ((Fin 6 → ZMod 2) ⧸ W) + Module.finrank (ZMod 2) W = 6 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_quotient_add_finrank W
  have hdimQ : Module.finrank (ZMod 2) ((Fin 6 → ZMod 2) ⧸ W) = 3 := by omega
  let eQ : ((Fin 6 → ZMod 2) ⧸ W) ≃ₗ[ZMod 2] K :=
    (Module.finBasis (ZMod 2) ((Fin 6 → ZMod 2) ⧸ W)).equiv (Module.finBasis (ZMod 2) K)
      (finCongr (hdimQ.trans hK.symm))
  let ρ : (Fin 6 → ZMod 2) →ₗ[ZMod 2] K := eQ.toLinearMap.comp W.mkQ
  exact ⟨ρ, by ext v; simp [ρ], eQ.surjective.comp (Submodule.mkQ_surjective W)⟩

/-- Chosen surjective `ZMod 2`-linear coordinate map `(Fin 6 → ZMod 2) →ₗ[ZMod 2] K` with kernel
`(w34Enum j).1` (`defn:codeC`). -/
noncomputable def octonaryCoordMap (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) (j : Fin 30) : (Fin 6 → ZMod 2) →ₗ[ZMod 2] K :=
  (coordMapOfW34 K hK (w34Enum j).1 (w34Enum j).2).1

/-- The kernel of `octonaryCoordMap K hK j` is `(w34Enum j).1`. -/
theorem ker_octonaryCoordMap (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) (j : Fin 30) :
    LinearMap.ker (octonaryCoordMap K hK j) = (w34Enum j).1 :=
  (coordMapOfW34 K hK (w34Enum j).1 (w34Enum j).2).2.1

/-- Each coordinate map `octonaryCoordMap K hK j` is surjective onto `K`. -/
theorem surjective_octonaryCoordMap (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) (j : Fin 30) :
    Function.Surjective (octonaryCoordMap K hK j) :=
  (coordMapOfW34 K hK (w34Enum j).1 (w34Enum j).2).2.2

/-- Encoding map `(Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin 30 → K)` for the octonary additive code $C$
(`defn:codeC`). -/
noncomputable def octonaryCodeEncode (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) :
    (Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin 30 → K) :=
  LinearMap.pi (octonaryCoordMap K hK)

/-- Definitional unfolding of `octonaryCodeEncode`. -/
theorem octonaryCodeEncode_def (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) :
    octonaryCodeEncode K hK = LinearMap.pi (octonaryCoordMap K hK) := by rfl

/-- Evaluation of `octonaryCodeEncode`. -/
@[simp, grind =]
theorem octonaryCodeEncode_apply (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) (v : Fin 6 → ZMod 2) (j : Fin 30) :
    octonaryCodeEncode K hK v j = octonaryCoordMap K hK j v := by rfl

/-- The octonary additive $(30, 2, 24)_{8/2}$-code $C \le K^{30}$ (`defn:codeC`). -/
noncomputable def octonaryCode (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) : Submodule (ZMod 2) (Fin 30 → K) :=
  LinearMap.range (octonaryCodeEncode K hK)

/-- Definitional unfolding of `octonaryCode`. -/
theorem octonaryCode_def (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) :
    octonaryCode K hK = LinearMap.range (octonaryCodeEncode K hK) := by rfl

/-- Membership criterion for `octonaryCode`. -/
@[simp, grind =]
theorem mem_octonaryCode_iff (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) {w : Fin 30 → K} :
    w ∈ octonaryCode K hK ↔ ∃ v : Fin 6 → ZMod 2, (fun j ↦ octonaryCoordMap K hK j v) = w := by
  rw [octonaryCode_def, LinearMap.mem_range]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨v, funext fun j ↦ by simpa using congrFun hv j⟩,
    fun ⟨v, hv⟩ ↦ ⟨v, funext fun j ↦ by simpa using congrFun hv j⟩⟩

/-- Linear transport equivalence `(Fin 6 → ZMod 2) ≃ₗ[ZMod 2]
(Fin (2 * Module.finrank (ZMod 2) K) → ZMod 2)` when `Module.finrank (ZMod 2) K = 3`. -/
noncomputable def octonaryFin6Equiv (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) :
    (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * Module.finrank (ZMod 2) K) → ZMod 2) :=
  LinearEquiv.piCongrLeft (ZMod 2) (fun _ ↦ ZMod 2) (finCongr (by rw [hK]))

/-- Definitional unfolding of `octonaryFin6Equiv`. -/
theorem octonaryFin6Equiv_def (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) :
    octonaryFin6Equiv K hK =
      LinearEquiv.piCongrLeft (ZMod 2) (fun _ ↦ ZMod 2) (finCongr (by rw [hK])) := by rfl

end CodeConstruction

/-! ### 2. Properties of $C$ (`prop:codeC`) -/

section CodeProperties

private lemma card_eq_eight_of_finrank_three {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] (hK : Module.finrank (ZMod 2) K = 3) :
    Fintype.card K = 8 := by
  rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K),
    Nat.card_zmod, hK]
  norm_num

private lemma ncard_zero_coord_octonaryCodeEncode (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) (v : Fin 6 → ZMod 2) :
    {j : Fin 30 | octonaryCoordMap K hK j v = 0}.ncard = {W ∈ W34 | v ∈ W}.ncard := by
  refine Set.ncard_congr (fun j _ ↦ (w34Enum j).1) ?_ ?_ ?_
  · intro j hj
    rw [Set.mem_ofPred_eq, ← LinearMap.mem_ker, ker_octonaryCoordMap] at hj
    exact ⟨w34Enum_mem j, hj⟩
  · intro j₁ _ j₂ _ h
    exact w34Enum.injective (Subtype.ext h)
  · rintro W ⟨hW, hvW⟩
    refine ⟨w34Enum.symm ⟨W, hW⟩, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, ← LinearMap.mem_ker, ker_octonaryCoordMap]
      simpa using hvW
    · exact congrArg Subtype.val (w34Enum.apply_symm_apply ⟨W, hW⟩)

/-- Hamming weight of `octonaryCodeEncode K hK v` for `v ≠ 0`: equals `24` if
`hammingNorm v ∈ {3, 4}` and `30` otherwise (`prop:codeC`). -/
theorem hammingNorm_octonaryCodeEncode (K : Type*) [Field K] [Algebra (ZMod 2) K]
    [DecidableEq K] (hK : Module.finrank (ZMod 2) K = 3) {v : Fin 6 → ZMod 2} (hv : v ≠ 0) :
    hammingNorm (octonaryCodeEncode K hK v) =
      if hammingNorm v = 3 ∨ hammingNorm v = 4 then 24 else 30 := by
  classical
  have hsum : hammingNorm (octonaryCodeEncode K hK v) +
      (Finset.univ.filter fun j : Fin 30 ↦ octonaryCoordMap K hK j v = 0).card = 30 := by
    unfold hammingNorm
    simp only [octonaryCodeEncode_apply]
    simpa using Finset.card_filter_add_card_filter_not
      (p := fun j : Fin 30 ↦ octonaryCoordMap K hK j v ≠ 0) (s := Finset.univ)
  have hzero : (Finset.univ.filter fun j : Fin 30 ↦ octonaryCoordMap K hK j v = 0).card =
      {W ∈ W34 | v ∈ W}.ncard := by
    rw [← ncard_zero_coord_octonaryCodeEncode K hK v, ← Set.ncard_coe_finset]
    congr 1; ext j; simp
  split_ifs with h34
  · rcases h34 with h3 | h4
    · rw [ncard_W34_weight_three h3] at hzero; omega
    · rw [ncard_W34_weight_four h4] at hzero; omega
  · push Not at h34
    rw [ncard_W34_weight_ne hv h34.1 h34.2] at hzero; omega

/-- Injectivity of `octonaryCodeEncode K hK`. -/
theorem octonaryCodeEncode_injective (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) :
    Function.Injective (octonaryCodeEncode K hK) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv0
  have hwt := hammingNorm_octonaryCodeEncode K hK hv0
  rw [hv, hammingNorm_zero] at hwt
  split_ifs at hwt

/-- Canonical encoding equivalence `(Fin (2 * Module.finrank (ZMod 2) K) → ZMod 2) ≃ₗ[ZMod 2]
octonaryCode K hK`. -/
noncomputable def octonaryCodeEncoding (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) :
    (Fin (2 * Module.finrank (ZMod 2) K) → ZMod 2) ≃ₗ[ZMod 2] octonaryCode K hK :=
  (octonaryFin6Equiv K hK).symm.trans
    (LinearEquiv.ofInjective (octonaryCodeEncode K hK) (octonaryCodeEncode_injective K hK))

/-- Evaluation of `octonaryCodeEncoding`. -/
@[simp, grind =]
theorem coe_octonaryCodeEncoding_apply (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3)
    (v : Fin (2 * Module.finrank (ZMod 2) K) → ZMod 2) :
    (octonaryCodeEncoding K hK v : Fin 30 → K) =
      octonaryCodeEncode K hK ((octonaryFin6Equiv K hK).symm v) := by rfl

/-- Two-distance property for `octonaryCode K hK` (`prop:codeC`): distinct codewords lie at
Hamming distance `24` or `30`, and both distances are attained. -/
theorem octonaryCode_two_distance (K : Type*) [Field K] [Algebra (ZMod 2) K] [DecidableEq K]
    (hK : Module.finrank (ZMod 2) K = 3) :
    (∀ x ∈ octonaryCode K hK, ∀ y ∈ octonaryCode K hK, x ≠ y →
      hammingDist x y = 24 ∨ hammingDist x y = 30) ∧
      (∃ x ∈ octonaryCode K hK, ∃ y ∈ octonaryCode K hK, x ≠ y ∧ hammingDist x y = 24) ∧
      (∃ x ∈ octonaryCode K hK, ∃ y ∈ octonaryCode K hK, x ≠ y ∧ hammingDist x y = 30) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ hx _ hy hxy
    rw [octonaryCode_def, LinearMap.mem_range] at hx hy
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    have huv : u - v ≠ 0 := sub_ne_zero.mpr (fun h ↦ hxy (by subst h; rfl))
    have hdist : hammingDist (octonaryCodeEncode K hK u) (octonaryCodeEncode K hK v) =
        hammingNorm (octonaryCodeEncode K hK (u - v)) := by
      rw [hammingDist_comm, hammingDist_eq_hammingNorm, neg_add_eq_sub, ← map_sub]
    rw [hdist, hammingNorm_octonaryCodeEncode K hK huv]
    split_ifs <;> simp
  · let v₃ : Fin 6 → ZMod 2 := ![1, 1, 1, 0, 0, 0]
    have hv₃ : v₃ ≠ 0 := by decide
    have hwt₃ : hammingNorm v₃ = 3 := by decide
    have hnd : hammingDist (octonaryCodeEncode K hK v₃) 0 = 24 := by
      rw [hammingDist_zero_right, hammingNorm_octonaryCodeEncode K hK hv₃,
        ite_eq_left (Or.inl hwt₃)]
    exact ⟨octonaryCodeEncode K hK v₃, LinearMap.mem_range_self _ v₃, 0,
      (octonaryCode K hK).zero_mem, fun h ↦ hv₃ (octonaryCodeEncode_injective K hK
        (h.trans (map_zero _).symm)), hnd⟩
  · let v₁ : Fin 6 → ZMod 2 := stdBasis6 0
    have hv₁ : v₁ ≠ 0 := fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (by simpa [v₁] using congrFun h 0)
    have hwt₁ : hammingNorm v₁ = 1 := hammingNorm_stdBasis6 0
    have hnd : hammingDist (octonaryCodeEncode K hK v₁) 0 = 30 := by
      rw [hammingDist_zero_right, hammingNorm_octonaryCodeEncode K hK hv₁,
        ite_eq_right (by omega)]
    exact ⟨octonaryCodeEncode K hK v₁, LinearMap.mem_range_self _ v₁, 0,
      (octonaryCode K hK).zero_mem, fun h ↦ hv₁ (octonaryCodeEncode_injective K hK
        (h.trans (map_zero _).symm)), hnd⟩

/-- `octonaryCode K hK` is an additive $(30, 2, 24)_{8/2}$-code (`prop:codeC`). -/
theorem isAdditiveCode_octonaryCode (K : Type*) [Field K] [Algebra (ZMod 2) K] [DecidableEq K]
    (hK : Module.finrank (ZMod 2) K = 3) :
    IsAdditiveCode (ZMod 2) K 30 2 24 (octonaryCode K hK) := by
  have _ : FiniteDimensional (ZMod 2) K := Module.finite_of_finrank_eq_succ hK
  have _ : Finite K := Module.finite_of_finite (ZMod 2)
  have hdim : Module.finrank (ZMod 2) (octonaryCode K hK) = 2 * Module.finrank (ZMod 2) K := by
    have heq := LinearEquiv.ofInjective (octonaryCodeEncode K hK)
      (octonaryCodeEncode_injective K hK)
    rw [octonaryCode_def, ← heq.finrank_eq, Module.finrank_fin_fun, hK]
  obtain ⟨hall, ⟨x₀, hx₀, y₀, hy₀, hne₀, hd₀⟩, _⟩ := octonaryCode_two_distance K hK
  have hnt : (octonaryCode K hK : Set (Fin 30 → K)).Nontrivial := ⟨x₀, hx₀, y₀, hy₀, hne₀⟩
  have hd_ge : 24 ≤ Set.hammingMinDist (octonaryCode K hK : Set (Fin 30 → K)) := by
    rw [Set.le_hammingMinDist_iff hnt]
    intro x hx y hy hxy
    rcases hall x hx y hy hxy with h | h <;> omega
  have hd_le : Set.hammingMinDist (octonaryCode K hK : Set (Fin 30 → K)) ≤ 24 :=
    hd₀ ▸ Set.hammingMinDist_le hx₀ hy₀ hne₀
  rw [isAdditiveCode_iff]
  exact ⟨inferInstance, ‹Finite K›, by omega, by omega, hdim, le_antisymm hd_le hd_ge⟩

/-- `octonaryCode K hK` is faithful (`prop:codeC`). -/
theorem isFaithfulCode_octonaryCode (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) :
    IsFaithfulCode (octonaryCode K hK) := by
  rw [isFaithfulCode_iff]
  intro j y
  obtain ⟨v, hv⟩ := surjective_octonaryCoordMap K hK j y
  exact ⟨⟨octonaryCodeEncode K hK v, LinearMap.mem_range_self _ v⟩, hv⟩

/-- `octonaryCode K hK` is nondegenerate (`prop:codeC`). -/
theorem isNondegenerateCode_octonaryCode (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) :
    IsNondegenerateCode (octonaryCode K hK) :=
  (isFaithfulCode_octonaryCode K hK).isNondegenerateCode

/-- The dual system of `octonaryCode K hK` consists of the `30` planes `w34Enum j` transported to
`ℙ (ZMod 2) (Fin (2 * Module.finrank (ZMod 2) K) → ZMod 2)` (`prop:codeC`). -/
theorem dualSystem_octonaryCode (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) (j : Fin 30) :
    dualSystem (octonaryCodeEncoding K hK) j =
      Projectivization.Subspace.map (octonaryFin6Equiv K hK).toLinearMap
        (octonaryFin6Equiv K hK).injective (w34Enum j).1.projectivization := by
  apply Projectivization.Subspace.submodule.injective
  rw [dualSystem_apply, submodule_nullFlat, Projectivization.Subspace.submodule_map,
    Projectivization.Subspace.submodule.apply_symm_apply]
  ext v
  simp only [LinearMap.mem_ker, coordMap_apply, coe_octonaryCodeEncoding_apply,
    octonaryCodeEncode_apply, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · intro hv
    refine ⟨(octonaryFin6Equiv K hK).symm v, ?_, (octonaryFin6Equiv K hK).apply_symm_apply v⟩
    rw [← ker_octonaryCoordMap K hK j, LinearMap.mem_ker]
    exact hv
  · rintro ⟨w, hw, rfl⟩
    rw [LinearEquiv.symm_apply_apply, ← LinearMap.mem_ker, ker_octonaryCoordMap K hK j]
    exact hw

/-- The `30` planes in `dualSystem (octonaryCodeEncoding K hK)` are pairwise distinct. -/
theorem dualSystem_octonaryCode_injective (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) :
    Function.Injective (dualSystem (octonaryCodeEncoding K hK)) := by
  intro j₁ j₂ h
  rw [dualSystem_octonaryCode K hK j₁, dualSystem_octonaryCode K hK j₂] at h
  have hsub := congrArg Projectivization.Subspace.submodule h
  simp only [Projectivization.Subspace.submodule_map,
    Projectivization.Subspace.submodule.apply_symm_apply] at hsub
  have hW : (w34Enum j₁).1 = (w34Enum j₂).1 := by
    ext v
    have hmem : (octonaryFin6Equiv K hK) v ∈
        (w34Enum j₁).1.map (octonaryFin6Equiv K hK).toLinearMap ↔
        (octonaryFin6Equiv K hK) v ∈
        (w34Enum j₂).1.map (octonaryFin6Equiv K hK).toLinearMap := by rw [hsub]
    simpa [Submodule.mem_map, LinearEquiv.coe_coe] using hmem
  exact w34Enum.injective (Subtype.ext hW)

/-- Pointwise characterization of `fatPoints` for `octonaryCode K hK` (`prop:codeC`): a projective
point belongs to `fatPoints` iff its representative in `Fin 6 → ZMod 2` has Hamming weight `3`
or `4`. -/
theorem mem_fatPoints_octonaryCode_iff (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3)
    (P : ℙ (ZMod 2) (Fin (2 * Module.finrank (ZMod 2) K) → ZMod 2)) :
    P ∈ fatPoints (dualSystem (octonaryCodeEncoding K hK)) 24 ↔
      ∃ (v : Fin 6 → ZMod 2) (hv : v ≠ 0),
        Projectivization.mapEquiv (octonaryFin6Equiv K hK)
          (Projectivization.mk (ZMod 2) v hv) = P ∧
          (hammingNorm v = 3 ∨ hammingNorm v = 4) := by
  classical
  let ε := octonaryCodeEncoding K hK
  let e6 := octonaryFin6Equiv K hK
  induction P using Projectivization.ind with | h w hw =>
  let v := e6.symm w
  have hv : v ≠ 0 := map_zero e6.symm ▸ e6.symm.injective.ne hw
  have hmap : Projectivization.mapEquiv e6 (Projectivization.mk (ZMod 2) v hv) =
      Projectivization.mk (ZMod 2) w hw := by
    rw [Projectivization.mapEquiv_mk]
    congr 1
  have hfold : foldNumber (dualSystem ε) (Projectivization.mk (ZMod 2) w hw) =
      {j : Fin 30 | octonaryCoordMap K hK j v = 0}.ncard := by
    rw [foldNumber_def]
    congr 1; ext j
    simp only [Set.mem_ofPred_eq, dualSystem_apply,
      ← Projectivization.Subspace.mem_submodule_iff _ hw, submodule_nullFlat, LinearMap.mem_ker,
      coordMap_apply, coe_octonaryCodeEncoding_apply, octonaryCodeEncode_apply, ε, e6, v]
  rw [mem_fatPoints_iff, hfold, ncard_zero_coord_octonaryCodeEncode K hK v]
  constructor
  · intro h6
    have h34 : hammingNorm v = 3 ∨ hammingNorm v = 4 := by
      by_contra hnot
      push Not at hnot
      rw [ncard_W34_weight_ne hv hnot.1 hnot.2] at h6
      omega
    exact ⟨v, hv, hmap, h34⟩
  · rintro ⟨u, hu, hmk, h34⟩
    have heqP : Projectivization.mk (ZMod 2) (e6 u) (map_zero e6 ▸ e6.injective.ne hu) =
        Projectivization.mk (ZMod 2) w hw := by
      rwa [← Projectivization.mapEquiv_mk]
    have huw : e6 u = w := (mk_eq_mk_iff_zmod_two _ hw).mp heqP
    have huv : u = v := by
      simpa [v] using congrArg e6.symm huw
    subst huv
    rcases h34 with h3 | h4
    · rw [ncard_W34_weight_three h3]
    · rw [ncard_W34_weight_four h4]

/-- Set-theoretic identification of `fatPoints` for `octonaryCode K hK` as the weight-`{3, 4}`
projective points (`prop:codeC`). -/
theorem fatPoints_octonaryCode (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) :
    fatPoints (dualSystem (octonaryCodeEncoding K hK)) 24 =
      Projectivization.mapEquiv (octonaryFin6Equiv K hK) ''
        {P : ℙ (ZMod 2) (Fin 6 → ZMod 2) |
          ∃ (v : Fin 6 → ZMod 2) (hv : v ≠ 0),
            Projectivization.mk (ZMod 2) v hv = P ∧
              (hammingNorm v = 3 ∨ hammingNorm v = 4)} := by
  ext P
  rw [mem_fatPoints_octonaryCode_iff K hK P, Set.mem_image]
  constructor
  · rintro ⟨v, hv, hmk, h34⟩
    exact ⟨Projectivization.mk (ZMod 2) v hv, ⟨v, hv, rfl, h34⟩, hmk⟩
  · rintro ⟨_, ⟨v, hv, rfl, h34⟩, rfl⟩
    exact ⟨v, hv, rfl, h34⟩

private lemma ncard_proj_weights_fin_six {S : Set ℕ} (h0 : 0 ∉ S) :
    {P : ℙ (ZMod 2) (Fin 6 → ZMod 2) |
      ∃ (v : Fin 6 → ZMod 2) (hv : v ≠ 0),
        Projectivization.mk (ZMod 2) v hv = P ∧ hammingNorm v ∈ S}.ncard =
      {v : Fin 6 → ZMod 2 | hammingNorm v ∈ S}.ncard := by
  have hv_ne : ∀ v ∈ {v : Fin 6 → ZMod 2 | hammingNorm v ∈ S}, v ≠ 0 := by
    intro v hv h0v
    subst h0v
    simp only [Set.mem_ofPred_eq, hammingNorm_zero] at hv
    exact h0 hv
  refine (Set.ncard_congr (fun v hv ↦ Projectivization.mk (ZMod 2) v (hv_ne v hv))
    ?_ ?_ ?_).symm
  · intro v hv
    exact ⟨v, hv_ne v hv, rfl, hv⟩
  · intro u v hu hv hmk
    exact (mk_eq_mk_iff_zmod_two (hv_ne u hu) (hv_ne v hv)).mp hmk
  · rintro P ⟨v, hv, rfl, hvS⟩
    exact ⟨v, hvS, rfl⟩

/-- The fat-point set `fatPoints (dualSystem (octonaryCodeEncoding K hK)) 24` has cardinality
`35` (`prop:codeC`). -/
theorem ncard_fatPoints_octonaryCode (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) :
    (fatPoints (dualSystem (octonaryCodeEncoding K hK)) 24).ncard = 35 := by
  rw [fatPoints_octonaryCode K hK,
    Set.ncard_image_of_injective _ (Projectivization.mapEquiv (octonaryFin6Equiv K hK)).injective]
  have heq : {P : ℙ (ZMod 2) (Fin 6 → ZMod 2) |
      ∃ (v : Fin 6 → ZMod 2) (hv : v ≠ 0),
        Projectivization.mk (ZMod 2) v hv = P ∧ (hammingNorm v = 3 ∨ hammingNorm v = 4)} =
      {P : ℙ (ZMod 2) (Fin 6 → ZMod 2) |
        ∃ (v : Fin 6 → ZMod 2) (hv : v ≠ 0),
          Projectivization.mk (ZMod 2) v hv = P ∧ hammingNorm v ∈ ({3, 4} : Set ℕ)} := by
    ext P; simp
  rw [heq, ncard_proj_weights_fin_six (by simp)]
  have hcoe : {v : Fin 6 → ZMod 2 | hammingNorm v ∈ ({3, 4} : Set ℕ)} =
      ((Finset.univ.filter fun v : Fin 6 → ZMod 2 ↦ hammingNorm v = 3) ∪
        (Finset.univ.filter fun v : Fin 6 → ZMod 2 ↦ hammingNorm v = 4) :
        Finset (Fin 6 → ZMod 2)) := by
    ext v; simp
  have hdisj : Disjoint (Finset.univ.filter fun v : Fin 6 → ZMod 2 ↦ hammingNorm v = 3)
      (Finset.univ.filter fun v : Fin 6 → ZMod 2 ↦ hammingNorm v = 4) := by
    rw [Finset.disjoint_left]
    intro v h3 h4
    simp only [Finset.mem_filter] at h3 h4
    omega
  rw [hcoe, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
    card_filter_hammingNorm_eq 3, card_filter_hammingNorm_eq 4]
  decide

end CodeProperties

/-! ### 3. Non-Additive-Extendability (`prop:noadd`), Explicit Extension (`prop:ext`), and
`thm:counter` -/

section Counterexample

/-- **Proposition (`prop:noadd`)**: `octonaryCode K hK` admits no additive extension. -/
theorem not_isAdditivelyExtendable_octonaryCode (K : Type*) [Field K] [Algebra (ZMod 2) K]
    [DecidableEq K] (hK : Module.finrank (ZMod 2) K = 3) :
    ¬ IsAdditivelyExtendable (ZMod 2) K 30 2 24 (octonaryCode K hK) := by
  intro hext
  let ε := octonaryCodeEncoding K hK
  let e6 := octonaryFin6Equiv K hK
  have hC := isAdditiveCode_octonaryCode K hK
  obtain ⟨Λ, hdimΛ, hdisj⟩ := (isAdditivelyExtendable_iff_exists_disjoint_flat hC ε).mp hext
  let W : Submodule (ZMod 2) (Fin 6 → ZMod 2) := Λ.submodule.map e6.symm.toLinearMap
  have hdimW : Module.finrank (ZMod 2) W = 3 := by
    rw [LinearEquiv.finrank_map_eq, hdimΛ, hK]
  obtain ⟨v, hvW, hv0, hv34⟩ := exists_hammingNorm_three_or_four_of_finrank_three hdimW
  have hv_in : e6 v ∈ Λ.submodule := by
    obtain ⟨w, hwΛ, hw⟩ := Submodule.mem_map.mp hvW
    have hweq : e6 v = w := by simpa using (congrArg e6 hw).symm
    rwa [hweq]
  have he6v0 : e6 v ≠ 0 := map_zero e6 ▸ e6.injective.ne hv0
  have hPΛ : Projectivization.mk (ZMod 2) (e6 v) he6v0 ∈ Λ :=
    (Projectivization.Subspace.mem_submodule_iff Λ he6v0).mp hv_in
  have hPfat : Projectivization.mk (ZMod 2) (e6 v) he6v0 ∈ fatPoints (dualSystem ε) 24 :=
    (mem_fatPoints_octonaryCode_iff K hK _).mpr
      ⟨v, hv0, Projectivization.mapEquiv_mk e6 v hv0, hv34⟩
  exact (Set.disjoint_left.mp hdisj) hPΛ hPfat

/-- The $8$-point transversal `T = {0, e₁, …, e₆, 1}` in `Fin 6 → ZMod 2` (`prop:ext`). -/
def octonaryTransversal : Set (Fin 6 → ZMod 2) :=
  insert 0 (insert allOnes6 (Set.range stdBasis6))

/-- Definitional unfolding of `octonaryTransversal`. -/
theorem octonaryTransversal_def :
    octonaryTransversal = insert 0 (insert allOnes6 (Set.range stdBasis6)) := by rfl

/-- Membership characterization for `octonaryTransversal`. -/
@[simp, grind =]
theorem mem_octonaryTransversal_iff {x : Fin 6 → ZMod 2} :
    x ∈ octonaryTransversal ↔ x = 0 ∨ x = allOnes6 ∨ ∃ i : Fin 6, stdBasis6 i = x := by
  rfl

/-- The $3$-dimensional subspace `V = ⟨110100, 011010, 001101⟩ ≤ Fin 6 → ZMod 2` (`prop:ext`). -/
def octonarySubspaceV : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
  Submodule.span (ZMod 2) {![1, 1, 0, 1, 0, 0], ![0, 1, 1, 0, 1, 0], ![0, 0, 1, 1, 0, 1]}

/-- Definitional unfolding of `octonarySubspaceV`. -/
theorem octonarySubspaceV_def :
    octonarySubspaceV =
      Submodule.span (ZMod 2)
        {![1, 1, 0, 1, 0, 0], ![0, 1, 1, 0, 1, 0], ![0, 0, 1, 1, 0, 1]} := by rfl

/-- The subspace `octonarySubspaceV` belongs to `W34` (`prop:ext`). -/
theorem octonarySubspaceV_mem_W34 : octonarySubspaceV ∈ W34 := by
  let g0 : Fin 6 → ZMod 2 := ![1, 1, 0, 1, 0, 0]
  let g1 : Fin 6 → ZMod 2 := ![0, 1, 1, 0, 1, 0]
  let g2 : Fin 6 → ZMod 2 := ![0, 0, 1, 1, 0, 1]
  have hspan : octonarySubspaceV = Submodule.span (ZMod 2) (Set.range ![g0, g1, g2]) := by
    rw [octonarySubspaceV_def]
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false]
    tauto
  have hli : LinearIndependent (ZMod 2) ![g0, g1, g2] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : c 0 = 0 := by
      have := congrFun hc 0
      simpa [Fin.sum_univ_three, g0, g1, g2] using this
    have h2 : c 2 = 0 := by
      have := congrFun hc 5
      simpa [Fin.sum_univ_three, g0, g1, g2] using this
    have h1 : c 1 = 0 := by
      have := congrFun hc 1
      simpa [Fin.sum_univ_three, g0, g1, g2, h0] using this
    fin_cases i <;> assumption
  have hdim : Module.finrank (ZMod 2) octonarySubspaceV = 3 := by
    rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
  rw [mem_W34_iff]
  refine ⟨hdim, fun v hv hv0 ↦ ?_⟩
  rw [octonarySubspaceV_def, Submodule.mem_span_insert] at hv
  rcases hv with ⟨a, z, hz, rfl⟩
  rw [Submodule.mem_span_insert] at hz
  rcases hz with ⟨b, y, hy, rfl⟩
  rw [Submodule.mem_span_singleton] at hy
  rcases hy with ⟨c, rfl⟩
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c with rfl | rfl
  · exact False.elim (hv0 (by simp))
  · left; decide
  · left; decide
  · right; decide
  · left; decide
  · right; decide
  · right; decide
  · left; decide

private lemma stdBasis6_injective : Function.Injective stdBasis6 := by
  intro i j hij
  by_contra hne
  have := congrFun hij i
  simp [stdBasis6_apply, hne] at this

/-- The transversal `octonaryTransversal` has cardinality `8` (`prop:ext`). -/
theorem octonaryTransversal_ncard : octonaryTransversal.ncard = 8 := by
  rw [octonaryTransversal_def]
  have h1 : allOnes6 ∉ Set.range stdBasis6 := by
    rintro ⟨i, hi⟩
    have := congrArg hammingNorm hi
    rw [hammingNorm_stdBasis6, hammingNorm_allOnes6] at this
    omega
  have h0 : (0 : Fin 6 → ZMod 2) ∉ insert allOnes6 (Set.range stdBasis6) := by
    rintro (h | ⟨i, hi⟩)
    · have := congrArg hammingNorm h; rw [hammingNorm_zero, hammingNorm_allOnes6] at this; omega
    · have := congrArg hammingNorm hi
      rw [hammingNorm_zero, hammingNorm_stdBasis6] at this; omega
  have hrange : (Set.range stdBasis6).ncard = 6 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ stdBasis6_injective,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1, hrange]

private lemma eq_allOnes6_of_hammingNorm_six {v : Fin 6 → ZMod 2} (hv : hammingNorm v = 6) :
    v = allOnes6 := by
  rw [hammingNorm_eq_card_supp6] at hv
  have hs : supp6 v = Finset.univ :=
    Finset.eq_univ_of_card (supp6 v) (by simpa [Fintype.card_fin] using hv)
  rw [← ind6_supp6 v, hs]; ext i; simp

private lemma exists_stdBasis6_of_hammingNorm_one {v : Fin 6 → ZMod 2} (hv : hammingNorm v = 1) :
    ∃ a : Fin 6, v = stdBasis6 a := by
  rw [hammingNorm_eq_card_supp6, Finset.card_eq_one] at hv
  rcases hv with ⟨a, ha⟩
  exact ⟨a, by rw [← ind6_supp6 v, ha]; ext i; simp⟩

private lemma exists_pair_stdBasis6_of_hammingNorm_two {v : Fin 6 → ZMod 2}
    (hv : hammingNorm v = 2) :
    ∃ a b : Fin 6, a ≠ b ∧ v = stdBasis6 a + stdBasis6 b := by
  rw [hammingNorm_eq_card_supp6, Finset.card_eq_two] at hv
  rcases hv with ⟨a, b, hab, hsupp⟩
  refine ⟨a, b, hab, ?_⟩
  rw [← ind6_supp6 v, hsupp]
  ext i
  simp only [ind6_apply, Finset.mem_insert, Finset.mem_singleton, Pi.add_apply, stdBasis6_apply]
  by_cases hia : i = a <;> by_cases hib : i = b <;> simp [hia, hib, hab, hab.symm]

private lemma exists_add_stdBasis6_of_hammingNorm_five {v : Fin 6 → ZMod 2}
    (hv : hammingNorm v = 5) :
    ∃ a : Fin 6, v = allOnes6 + stdBasis6 a := by
  have hcompl : (supp6 v)ᶜ.card = 1 := by
    have := Finset.card_compl (supp6 v)
    rw [← hammingNorm_eq_card_supp6, hv, Fintype.card_fin] at this; omega
  rcases Finset.card_eq_one.mp hcompl with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  ext i
  have hi : i ∈ supp6 v ↔ i ≠ a := by
    have h1 : i ∈ (supp6 v)ᶜ ↔ i = a := by rw [ha, Finset.mem_singleton]
    simpa [Finset.mem_compl] using not_congr h1
  by_cases hia : i = a
  · have hni : v a = 0 := not_ne_iff.mp fun hnz ↦ (hi.mp (mem_supp6.mpr (hia ▸ hnz))) hia
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [hia, hni, h2]
  · simp [hia, mem_supp6_iff_eq_one.mp (hi.mpr hia)]

private lemma hammingNorm_add_stdBasis6_pair {a b : Fin 6} (hab : a ≠ b) :
    hammingNorm (stdBasis6 a + stdBasis6 b) = 2 := by
  have hadd := hammingNorm_add_add_two_mul_inter (stdBasis6 a) (stdBasis6 b)
  have hinter : supp6 (stdBasis6 a) ∩ supp6 (stdBasis6 b) = ∅ := by
    ext i
    simp only [Finset.mem_inter, mem_supp6, stdBasis6_apply, Finset.notMem_empty, iff_false,
      not_and, ne_eq, not_not, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    intro hia hib
    exact hab (hia.symm.trans hib)
  rw [hinter, Finset.card_empty, hammingNorm_stdBasis6, hammingNorm_stdBasis6] at hadd
  omega

private lemma hammingNorm_allOnes6_add_stdBasis6 (a : Fin 6) :
    hammingNorm (allOnes6 + stdBasis6 a) = 5 := by
  have hadd := hammingNorm_add_add_two_mul_inter allOnes6 (stdBasis6 a)
  have hinter : (supp6 allOnes6 ∩ supp6 (stdBasis6 a)).card = 1 := by
    have hs : supp6 allOnes6 ∩ supp6 (stdBasis6 a) = {a} := by
      ext i; simp [mem_supp6, stdBasis6_apply]
    rw [hs, Finset.card_singleton]
  rw [hinter, hammingNorm_allOnes6, hammingNorm_stdBasis6] at hadd
  omega

private lemma fin6_sub_eq_add (x y : Fin 6 → ZMod 2) : x - y = x + y := by
  ext i
  simp [sub_eq_add_neg, CharTwo.neg_eq]

/-- The affine direction set of `octonaryTransversal` consists precisely of the projective points
`[v]` with `hammingNorm v ∈ {1, 2, 5, 6}` (`prop:ext`). -/
theorem affineDirectionSet_octonaryTransversal :
    Projectivization.affineDirectionSet (ZMod 2) octonaryTransversal =
      {P : ℙ (ZMod 2) (Fin 6 → ZMod 2) |
        ∃ (v : Fin 6 → ZMod 2) (hv : v ≠ 0),
          Projectivization.mk (ZMod 2) v hv = P ∧
            hammingNorm v ∈ ({1, 2, 5, 6} : Set ℕ)} := by
  ext P
  constructor
  · rintro ⟨u, hu, w, hw, huw, rfl⟩
    have hwt : hammingNorm (u - w) ∈ ({1, 2, 5, 6} : Set ℕ) := by
      rw [fin6_sub_eq_add]
      rcases mem_octonaryTransversal_iff.mp hu with rfl | rfl | ⟨i, rfl⟩ <;>
        rcases mem_octonaryTransversal_iff.mp hw with rfl | rfl | ⟨j, rfl⟩
      · exact False.elim (huw (sub_self _))
      · simp
      · simp [hammingNorm_stdBasis6]
      · simp
      · exact False.elim (huw (sub_self _))
      · simp [hammingNorm_allOnes6_add_stdBasis6]
      · simp [hammingNorm_stdBasis6]
      · rw [add_comm]; simp [hammingNorm_allOnes6_add_stdBasis6]
      · have hij : i ≠ j := fun h ↦ huw (by subst h; exact sub_self _)
        simp [hammingNorm_add_stdBasis6_pair hij]
    exact ⟨u - w, huw, rfl, hwt⟩
  · rintro ⟨v, hv, rfl, hmem⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | h2 | h5 | h6
    · obtain ⟨a, rfl⟩ := exists_stdBasis6_of_hammingNorm_one h1
      exact ⟨stdBasis6 a, Or.inr (Or.inr ⟨a, rfl⟩), 0, Or.inl rfl, by simpa using hv, by simp⟩
    · obtain ⟨a, b, _, rfl⟩ := exists_pair_stdBasis6_of_hammingNorm_two h2
      refine ⟨stdBasis6 a, Or.inr (Or.inr ⟨a, rfl⟩), stdBasis6 b, Or.inr (Or.inr ⟨b, rfl⟩), ?_, ?_⟩
      · rw [fin6_sub_eq_add]; exact hv
      · congr 1; exact fin6_sub_eq_add _ _
    · obtain ⟨a, rfl⟩ := exists_add_stdBasis6_of_hammingNorm_five h5
      refine ⟨allOnes6, Or.inr (Or.inl rfl), stdBasis6 a, Or.inr (Or.inr ⟨a, rfl⟩), ?_, ?_⟩
      · rw [fin6_sub_eq_add]; exact hv
      · congr 1; exact fin6_sub_eq_add _ _
    · obtain rfl := eq_allOnes6_of_hammingNorm_six h6
      exact ⟨allOnes6, Or.inr (Or.inl rfl), 0, Or.inl rfl, by simpa using hv, by simp⟩

/-- Canonical bijection `octonaryTransversal × octonarySubspaceV ≃ (Fin 6 → ZMod 2)` given by
`(t, v) ↦ t + v` (`prop:ext`). -/
noncomputable def transversalAddEquiv :
    octonaryTransversal × octonarySubspaceV ≃ (Fin 6 → ZMod 2) := by
  let Φ : octonaryTransversal × octonarySubspaceV → (Fin 6 → ZMod 2) :=
    fun ⟨t, v⟩ ↦ t.1 + v.1
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨⟨t₁, ht₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨t₂, ht₂⟩, ⟨v₂, hv₂⟩⟩ h
    dsimp only [Φ] at h
    have hdiff : t₁ - t₂ = v₁ + v₂ := by
      ext i
      exact (by decide : ∀ a b c d : ZMod 2, a + c = b + d → a - b = c + d)
        (t₁ i) (t₂ i) (v₁ i) (v₂ i) (congrFun h i)
    have ht_eq : t₁ = t₂ := by
      by_contra hne
      have hsub_ne : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
      have hdir : Projectivization.mk (ZMod 2) (t₁ - t₂) hsub_ne ∈
          Projectivization.affineDirectionSet (ZMod 2) octonaryTransversal :=
        ⟨t₁, ht₁, t₂, ht₂, hsub_ne, rfl⟩
      rw [affineDirectionSet_octonaryTransversal] at hdir
      obtain ⟨w, hw, hmk, hw_mem⟩ := hdir
      have hweq : w = t₁ - t₂ := (mk_eq_mk_iff_zmod_two hw hsub_ne).mp hmk
      rw [hweq] at hw_mem
      have hv_mem : t₁ - t₂ ∈ octonarySubspaceV := by
        rw [hdiff]; exact octonarySubspaceV.add_mem hv₁ hv₂
      rcases (mem_W34_iff.mp octonarySubspaceV_mem_W34).2 (t₁ - t₂) hv_mem hsub_ne with h3 | h4
      · simp [h3] at hw_mem
      · simp [h4] at hw_mem
    subst ht_eq
    have hv_eq : v₁ = v₂ := add_left_cancel h
    subst hv_eq
    rfl
  have _ : Fintype octonaryTransversal := Fintype.ofFinite _
  have _ : Fintype octonarySubspaceV := Fintype.ofFinite _
  have hcardT : Fintype.card octonaryTransversal = 8 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, octonaryTransversal_ncard]
  have hcardV : Fintype.card octonarySubspaceV = 8 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := octonarySubspaceV), ZMod.card,
      (mem_W34_iff.mp octonarySubspaceV_mem_W34).1]
    decide
  have hbij : Function.Bijective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, by
      rw [Fintype.card_prod, hcardT, hcardV, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      decide⟩
  exact Equiv.ofBijective Φ hbij

/-- Evaluation of `transversalAddEquiv` on `(t, v)`. -/
@[simp, grind =]
theorem transversalAddEquiv_apply (t : octonaryTransversal) (v : octonarySubspaceV) :
    transversalAddEquiv (t, v) = t.1 + v.1 := by rfl

/-- Membership in the translate `octonaryTransversal + v` (`v ∈ octonarySubspaceV`) is equivalent
to `(transversalAddEquiv.symm x).2 = v`. -/
theorem mem_translate_octonaryTransversal_iff (x : Fin 6 → ZMod 2) (v : octonarySubspaceV) :
    x ∈ (fun t ↦ t + (v : Fin 6 → ZMod 2)) '' octonaryTransversal ↔
      (transversalAddEquiv.symm x).2 = v := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h := transversalAddEquiv.symm_apply_apply (⟨t, ht⟩, v)
    simpa [transversalAddEquiv_apply] using congrArg Prod.snd h
  · intro hv
    refine ⟨(transversalAddEquiv.symm x).1.1, (transversalAddEquiv.symm x).1.2, ?_⟩
    have h : (transversalAddEquiv.symm x).1.1 + (transversalAddEquiv.symm x).2.1 = x :=
      transversalAddEquiv.apply_symm_apply x
    rwa [hv] at h

/-- **Proposition (`prop:ext`, partition)**: the `8` translates `{T + v : v ∈ octonarySubspaceV}`
are pairwise disjoint and cover `Fin 6 → ZMod 2`. -/
theorem octonaryTransversal_translates_partition :
    Set.PairwiseDisjoint (Set.univ : Set octonarySubspaceV)
      (fun v ↦ (fun t ↦ t + (v : Fin 6 → ZMod 2)) '' octonaryTransversal) ∧
      (⋃ v : octonarySubspaceV,
        (fun t ↦ t + (v : Fin 6 → ZMod 2)) '' octonaryTransversal) = Set.univ := by
  refine ⟨fun v₁ _ v₂ _ hv ↦ ?_, ?_⟩
  · change Disjoint _ _
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hv (((mem_translate_octonaryTransversal_iff x v₁).mp hx₁).symm.trans
      ((mem_translate_octonaryTransversal_iff x v₂).mp hx₂))
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨(transversalAddEquiv.symm x).2,
      (mem_translate_octonaryTransversal_iff x _).mpr rfl⟩

/-- **Proposition (`prop:ext`, transversals)**: every translate
`(fun t ↦ t + v) '' octonaryTransversal` (transported via `octonaryFin6Equiv K hK`) is a
transversal of `fatPoints (dualSystem (octonaryCodeEncoding K hK)) 24`. -/
theorem isTransversal_octonaryTransversal_translate (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) (v : Fin 6 → ZMod 2) :
    IsTransversal
      ((octonaryFin6Equiv K hK) '' ((fun t ↦ t + v) '' octonaryTransversal))
      (fatPoints (dualSystem (octonaryCodeEncoding K hK)) 24) := by
  let e6 := octonaryFin6Equiv K hK
  rw [isTransversal_iff, Set.disjoint_left]
  rintro P ⟨x, hx, y, hy, hxy, rfl⟩ hfat
  rcases hx with ⟨_, ⟨t₁, ht₁, rfl⟩, rfl⟩
  rcases hy with ⟨_, ⟨t₂, ht₂, rfl⟩, rfl⟩
  have ht_ne : t₁ ≠ t₂ := by
    intro h; subst h; exact hxy (sub_self _)
  have hsub_eq : e6 (t₁ + v) - e6 (t₂ + v) = e6 (t₁ - t₂) := by
    rw [← map_sub, add_sub_add_right_eq_sub]
  have hP_dir : Projectivization.mk (ZMod 2) (t₁ - t₂) (sub_ne_zero.mpr ht_ne) ∈
      Projectivization.affineDirectionSet (ZMod 2) octonaryTransversal :=
    ⟨t₁, ht₁, t₂, ht₂, sub_ne_zero.mpr ht_ne, rfl⟩
  rw [affineDirectionSet_octonaryTransversal] at hP_dir
  obtain ⟨w₁, hw₁, hmk₁, hw₁_mem⟩ := hP_dir
  have hw₁_eq : w₁ = t₁ - t₂ := (mk_eq_mk_iff_zmod_two hw₁ (sub_ne_zero.mpr ht_ne)).mp hmk₁
  rw [mem_fatPoints_octonaryCode_iff K hK] at hfat
  obtain ⟨w₂, hw₂, hmk₂, hw₂_mem⟩ := hfat
  have hmk_eq : Projectivization.mk (ZMod 2) (e6 w₂) (map_zero e6 ▸ e6.injective.ne hw₂) =
      Projectivization.mk (ZMod 2) (e6 (t₁ - t₂))
        (map_zero e6 ▸ e6.injective.ne (sub_ne_zero.mpr ht_ne)) := by
    rw [← Projectivization.mapEquiv_mk]
    refine hmk₂.trans ?_
    congr 1
  have hw₂_eq : w₂ = t₁ - t₂ := e6.injective ((mk_eq_mk_iff_zmod_two _ _).mp hmk_eq)
  rw [hw₁_eq] at hw₁_mem
  rw [hw₂_eq] at hw₂_mem
  rcases hw₂_mem with h3 | h3 <;> simp [h3] at hw₁_mem

/-- `octonaryTransversal` itself (transported via `octonaryFin6Equiv K hK`) is a transversal of
`fatPoints (dualSystem (octonaryCodeEncoding K hK)) 24`. -/
theorem isTransversal_octonaryTransversal (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) :
    IsTransversal ((octonaryFin6Equiv K hK) '' octonaryTransversal)
      (fatPoints (dualSystem (octonaryCodeEncoding K hK)) 24) := by
  simpa using isTransversal_octonaryTransversal_translate K hK 0

/-- **Proposition (`prop:ext`)**: `octonaryCode K hK` is extendable via the partition of
`Fin 6 → ZMod 2` into the `8` translates `{T + v : v ∈ octonarySubspaceV}`. -/
theorem isExtendable_octonaryCode (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 2) K]
    [DecidableEq K] (hK : Module.finrank (ZMod 2) K = 3) :
    IsExtendable (Fintype.card K) 30 2 24 (octonaryCode K hK : Set (Fin 30 → K)) := by
  let ε := octonaryCodeEncoding K hK
  let e6 := octonaryFin6Equiv K hK
  have hC := isAdditiveCode_octonaryCode K hK
  let _ : Fintype octonarySubspaceV := Fintype.ofFinite _
  have hcardV : Fintype.card octonarySubspaceV = Fintype.card (Fin (Fintype.card K)) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := octonarySubspaceV), ZMod.card,
      (mem_W34_iff.mp octonarySubspaceV_mem_W34).1, Fintype.card_fin,
      card_eq_eight_of_finrank_three hK]
    decide
  let eVK : octonarySubspaceV ≃ Fin (Fintype.card K) := Fintype.equivOfCardEq hcardV
  let S : Fin (Fintype.card K) → Set (Fin (2 * Module.finrank (ZMod 2) K) → ZMod 2) :=
    fun i ↦ e6 '' ((fun t ↦ t + (eVK.symm i : Fin 6 → ZMod 2)) '' octonaryTransversal)
  refine (isExtendable_iff_exists_transversal_partition hC ε).mpr ⟨S, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro y ⟨x₁, hx₁, hy₁⟩ ⟨x₂, hx₂, hy₂⟩
    have heq : x₁ = x₂ := e6.injective (hy₁.trans hy₂.symm)
    subst heq
    have hdisj := octonaryTransversal_translates_partition.1 (Set.mem_univ (eVK.symm i))
      (Set.mem_univ (eVK.symm j)) (eVK.symm.injective.ne hij)
    exact (Set.disjoint_left.mp hdisj) hx₁ hx₂
  · ext y
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true, S]
    have hmem : e6.symm y ∈ ⋃ v : octonarySubspaceV,
        (fun t ↦ t + (v : Fin 6 → ZMod 2)) '' octonaryTransversal := by
      rw [octonaryTransversal_translates_partition.2]
      exact Set.mem_univ _
    obtain ⟨v, t, ht, htv⟩ := Set.mem_iUnion.mp hmem
    exact ⟨eVK v, e6.symm y, ⟨t, ht, by simpa [Equiv.symm_apply_apply] using htv⟩,
      e6.apply_symm_apply y⟩
  · intro i
    exact isTransversal_octonaryTransversal_translate K hK (eVK.symm i : Fin 6 → ZMod 2)

/-- Chosen bijection identifying the `8`-element subspace `octonarySubspaceV` with the alphabet `K`
for the extension coordinate of `octonaryCodeExt` (`prop:ext`). -/
noncomputable def octonarySubspaceVEquiv (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) : octonarySubspaceV ≃ K :=
  let _ : Fintype octonarySubspaceV := Fintype.ofFinite _
  Fintype.equivOfCardEq (by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := octonarySubspaceV), ZMod.card,
      (mem_W34_iff.mp octonarySubspaceV_mem_W34).1, card_eq_eight_of_finrank_three hK]
    decide)

/-- Explicit $(31, 2, 25)_8$-code extension of `octonaryCode K hK` appending to `octonaryCodeEncode
K hK x` the unique `v ∈ octonarySubspaceV` with `x ∈ octonaryTransversal + v` (`prop:ext`). -/
noncomputable def octonaryCodeExt (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) : Set (Fin 31 → K) :=
  Set.range fun x : Fin 6 → ZMod 2 ↦
    Fin.snoc (octonaryCodeEncode K hK x)
      (octonarySubspaceVEquiv K hK (transversalAddEquiv.symm x).2)

/-- Definitional unfolding of `octonaryCodeExt`. -/
theorem octonaryCodeExt_def (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) :
    octonaryCodeExt K hK =
      Set.range fun x : Fin 6 → ZMod 2 ↦
        Fin.snoc (octonaryCodeEncode K hK x)
          (octonarySubspaceVEquiv K hK (transversalAddEquiv.symm x).2) := by rfl

/-- Membership characterization for `octonaryCodeExt`: a word belongs to `octonaryCodeExt K hK` iff
it is `Fin.snoc (octonaryCodeEncode K hK x) (octonarySubspaceVEquiv K hK v)` for `x` in the unique
translate `octonaryTransversal + v` (`prop:ext`). -/
@[simp, grind =]
theorem mem_octonaryCodeExt_iff (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) {w : Fin 31 → K} :
    w ∈ octonaryCodeExt K hK ↔
      ∃ (x : Fin 6 → ZMod 2) (v : octonarySubspaceV),
        x ∈ (fun t ↦ t + (v : Fin 6 → ZMod 2)) '' octonaryTransversal ∧
          Fin.snoc (octonaryCodeEncode K hK x) (octonarySubspaceVEquiv K hK v) = w := by
  rw [octonaryCodeExt_def]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, (transversalAddEquiv.symm x).2,
      (mem_translate_octonaryTransversal_iff x _).mpr rfl, rfl⟩
  · rintro ⟨x, v, hxv, rfl⟩
    exact ⟨x, by dsimp only; rw [(mem_translate_octonaryTransversal_iff x v).mp hxv]⟩

/-- Puncturing `octonaryCodeExt K hK` at the last coordinate recovers `octonaryCode K hK`
(`prop:ext`). -/
theorem isExtensionOf_octonaryCodeExt (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) :
    IsExtensionOf (octonaryCodeExt K hK) (octonaryCode K hK : Set (Fin 30 → K)) := by
  rw [isExtensionOf_iff]
  refine ⟨Fin.last 30, ?_⟩
  ext y
  rw [mem_punctureAtCoord_iff]
  simp only [octonaryCodeExt_def, Set.mem_range, Fin.succAbove_last, SetLike.mem_coe,
    octonaryCode_def, LinearMap.mem_range]
  constructor
  · rintro ⟨w, ⟨x, rfl⟩, hy⟩
    exact ⟨x, funext fun i ↦ by simpa [Fin.snoc_castSucc] using hy i⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, fun i ↦ Fin.snoc_castSucc _ _ i⟩

private lemma hammingDist_succAbove_add {n : ℕ} {α : Type*} [DecidableEq α]
    (j : Fin (n + 1)) (x y : Fin (n + 1) → α) :
    hammingDist x y =
      (if x j ≠ y j then 1 else 0) +
        hammingDist (fun i : Fin n ↦ x (j.succAbove i))
          (fun i : Fin n ↦ y (j.succAbove i)) := by
  unfold hammingDist
  simp only [Finset.card_filter]
  exact Fin.sum_univ_succAbove (fun r : Fin (n + 1) ↦ if x r ≠ y r then 1 else 0) j

/-- `octonaryCodeExt K hK` is a general $(31, 2, 25)_8$-code (`prop:ext`). -/
theorem isGeneralCode_octonaryCodeExt (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 2) K]
    [DecidableEq K] (hK : Module.finrank (ZMod 2) K = 3) :
    IsGeneralCode 8 31 2 25 (octonaryCodeExt K hK) := by
  let eVK := octonarySubspaceVEquiv K hK
  let enc : (Fin 6 → ZMod 2) → (Fin 31 → K) := fun x ↦
    Fin.snoc (octonaryCodeEncode K hK x) (eVK (transversalAddEquiv.symm x).2)
  have hext_eq : octonaryCodeExt K hK = Set.range enc := octonaryCodeExt_def K hK
  have henc_inj : Function.Injective enc := by
    intro x y hxy
    apply octonaryCodeEncode_injective K hK
    ext i
    simpa [enc, Fin.snoc_castSucc] using congrFun hxy i.castSucc
  have hcard : (octonaryCodeExt K hK).ncard = 8 ^ 2 := by
    rw [hext_eq, ← Set.image_univ, Set.ncard_image_of_injective _ henc_inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    decide
  have hnt : (octonaryCodeExt K hK).Nontrivial :=
    Set.one_lt_ncard_iff_nontrivial.mp (by rw [hcard]; decide)
  have hd_ge : 25 ≤ Set.hammingMinDist (octonaryCodeExt K hK) := by
    rw [Set.le_hammingMinDist_iff hnt]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    have hne : x ≠ y := fun h ↦ hxy (by subst h; rfl)
    have hsplit := hammingDist_succAbove_add (Fin.last 30) (enc x) (enc y)
    simp only [enc, Fin.snoc_last, Fin.succAbove_last, Fin.snoc_castSucc] at hsplit
    change hammingDist (enc x) (enc y) =
      (if eVK (transversalAddEquiv.symm x).2 ≠ eVK (transversalAddEquiv.symm y).2
        then 1 else 0) +
        hammingDist (octonaryCodeEncode K hK x) (octonaryCodeEncode K hK y) at hsplit
    rw [hsplit]
    by_cases hfib : (transversalAddEquiv.symm x).2 = (transversalAddEquiv.symm y).2
    · have hxt := transversalAddEquiv.apply_symm_apply x
      have hyt := transversalAddEquiv.apply_symm_apply y
      have hdiff : x - y = (transversalAddEquiv.symm x).1.1 -
          (transversalAddEquiv.symm y).1.1 := by
        rw [transversalAddEquiv_apply] at hxt hyt
        conv_lhs => rw [← hxt, ← hyt]
        rw [hfib, add_sub_add_right_eq_sub]
      have hdir : Projectivization.mk (ZMod 2) (x - y) (sub_ne_zero.mpr hne) ∈
          Projectivization.affineDirectionSet (ZMod 2) octonaryTransversal := by
        refine ⟨(transversalAddEquiv.symm x).1.1, (transversalAddEquiv.symm x).1.2,
          (transversalAddEquiv.symm y).1.1, (transversalAddEquiv.symm y).1.2, ?_, ?_⟩
        · rw [← hdiff]; exact sub_ne_zero.mpr hne
        · congr 1; exact hdiff.symm
      rw [affineDirectionSet_octonaryTransversal] at hdir
      obtain ⟨w, hw, hmk, hw_mem⟩ := hdir
      have hweq : w = x - y := (mk_eq_mk_iff_zmod_two hw (sub_ne_zero.mpr hne)).mp hmk
      rw [hweq] at hw_mem
      have h30 : hammingDist (octonaryCodeEncode K hK x) (octonaryCodeEncode K hK y) = 30 := by
        rw [hammingDist_comm, hammingDist_eq_hammingNorm, neg_add_eq_sub, ← map_sub,
          hammingNorm_octonaryCodeEncode K hK (sub_ne_zero.mpr hne), ite_eq_right]
        intro h34
        rcases h34 with h3 | h3 <;> simp [h3] at hw_mem
      omega
    · have hne_last : eVK (transversalAddEquiv.symm x).2 ≠
          eVK (transversalAddEquiv.symm y).2 := eVK.injective.ne hfib
      have h24 : 24 ≤ hammingDist (octonaryCodeEncode K hK x) (octonaryCodeEncode K hK y) := by
        rw [← (isAdditiveCode_octonaryCode K hK).hammingMinDist_eq]
        exact Set.hammingMinDist_le (LinearMap.mem_range_self _ x)
          (LinearMap.mem_range_self _ y) (fun h ↦ hne (octonaryCodeEncode_injective K hK h))
      rw [ite_eq_left hne_last]
      omega
  have hd_le : Set.hammingMinDist (octonaryCodeExt K hK) ≤ 25 := by
    let v₀ : Fin 6 → ZMod 2 := ![1, 1, 0, 1, 0, 0]
    have hv₀_mem : v₀ ∈ octonarySubspaceV := by
      rw [octonarySubspaceV_def]; exact Submodule.subset_span (by simp [v₀])
    have hv₀_ne : v₀ ≠ 0 := by decide
    have hv₀_wt : hammingNorm v₀ = 3 := by decide
    have hsym0 : transversalAddEquiv.symm (0 : Fin 6 → ZMod 2) =
        (⟨0, Or.inl rfl⟩, ⟨0, octonarySubspaceV.zero_mem⟩) :=
      transversalAddEquiv.symm_apply_eq.mpr (by rw [transversalAddEquiv_apply, zero_add])
    have hsymv₀ : transversalAddEquiv.symm v₀ =
        (⟨0, Or.inl rfl⟩, ⟨v₀, hv₀_mem⟩) :=
      transversalAddEquiv.symm_apply_eq.mpr (by rw [transversalAddEquiv_apply, zero_add])
    have hne_fib : eVK (transversalAddEquiv.symm v₀).2 ≠
        eVK (transversalAddEquiv.symm (0 : Fin 6 → ZMod 2)).2 := by
      apply eVK.injective.ne
      rw [hsym0, hsymv₀]
      intro h
      exact hv₀_ne (congrArg Subtype.val h)
    have hle := Set.hammingMinDist_le (x := enc v₀) (y := enc 0)
      (hext_eq ▸ Set.mem_range_self v₀) (hext_eq ▸ Set.mem_range_self 0) (henc_inj.ne hv₀_ne)
    have hsplit := hammingDist_succAbove_add (Fin.last 30) (enc v₀) (enc 0)
    simp only [enc, Fin.snoc_last, Fin.succAbove_last, Fin.snoc_castSucc] at hsplit
    change hammingDist (enc v₀) (enc 0) =
      (if eVK (transversalAddEquiv.symm v₀).2 ≠
          eVK (transversalAddEquiv.symm (0 : Fin 6 → ZMod 2)).2 then 1 else 0) +
        hammingDist (octonaryCodeEncode K hK v₀) (octonaryCodeEncode K hK 0) at hsplit
    rw [LinearMap.map_zero, hammingDist_zero_right,
      hammingNorm_octonaryCodeEncode K hK hv₀_ne, ite_eq_left (Or.inl hv₀_wt),
      ite_eq_left hne_fib] at hsplit
    omega
  rw [isGeneralCode_iff]
  exact ⟨card_eq_eight_of_finrank_three hK, by omega, hcard, hnt, le_antisymm hd_le hd_ge⟩

/-- **Remark (`rem:properlyadd`)**: `octonaryCode K hK` is properly additive (not semilinearly
equivalent to any $K$-linear code). -/
theorem octonaryCode_not_semilinearlyEquiv_linear (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) :
    ∀ L : Submodule K (Fin 30 → K),
      ¬ AreSemilinearlyEquiv (octonaryCode K hK : Set (Fin 30 → K)) (L : Set (Fin 30 → K)) := by
  classical
  have _ : FiniteDimensional (ZMod 2) K := Module.finite_of_finrank_eq_succ hK
  have _ : Finite K := Module.finite_of_finite (ZMod 2)
  let _ : Fintype K := Fintype.ofFinite K
  exact not_semilinearlyEquiv_linear_of_extendable_k_two
    (isAdditiveCode_octonaryCode K hK)
    (isExtendable_octonaryCode K hK)
    (not_isAdditivelyExtendable_octonaryCode K hK)

/-- **Theorem (`thm:counter`)**: complete summary for `octonaryCode K hK`: it is an extendable,
faithful, nondegenerate, properly additive $(30, 2, 24)_{8/2}$-code that is additively maximal yet
not maximal, with a complete projective system of planes yet not maximal. -/
theorem octonaryCode_extendable_not_additivelyExtendable (K : Type*) [Field K] [Fintype K]
    [Algebra (ZMod 2) K] [DecidableEq K] (hK : Module.finrank (ZMod 2) K = 3) :
    Fintype.card K = 8 ∧
    IsAdditiveCode (ZMod 2) K 30 2 24 (octonaryCode K hK) ∧
    IsNondegenerateCode (octonaryCode K hK) ∧
    IsFaithfulCode (octonaryCode K hK) ∧
    IsExtendable 8 30 2 24 (octonaryCode K hK : Set (Fin 30 → K)) ∧
    ¬ IsAdditivelyExtendable (ZMod 2) K 30 2 24 (octonaryCode K hK) ∧
    IsAdditivelyMaximal (ZMod 2) K 30 2 24 (octonaryCode K hK) ∧
    ¬ IsMaximal 8 30 2 24 (octonaryCode K hK : Set (Fin 30 → K)) ∧
    (∀ L : Submodule K (Fin 30 → K),
      ¬ AreSemilinearlyEquiv (octonaryCode K hK : Set (Fin 30 → K)) (L : Set (Fin 30 → K))) ∧
    (∀ (b : Module.Basis (Fin 3) (ZMod 2) K)
       (ε : (Fin (2 * Module.finrank (ZMod 2) K) → ZMod 2) ≃ₗ[ZMod 2] octonaryCode K hK),
       ¬ ∃ (σ : Projectivization.Subspace (ZMod 2)
             (Fin (2 * Module.finrank (ZMod 2) K) → ZMod 2))
           (C' : Submodule (ZMod 2) (Fin 31 → K))
           (ε' : (Fin (2 * Module.finrank (ZMod 2) K) → ZMod 2) ≃ₗ[ZMod 2] C'),
           Module.finrank (ZMod 2) σ.submodule = Module.finrank (ZMod 2) K ∧
             IsAdditiveCode (ZMod 2) K 31 2 25 C' ∧
             Fin.snoc (projSystem b ε) σ = projSystem b ε') := by
  have h8 : Fintype.card K = 8 := card_eq_eight_of_finrank_three hK
  have hC := isAdditiveCode_octonaryCode K hK
  have hex : IsExtendable 8 30 2 24 (octonaryCode K hK : Set (Fin 30 → K)) := by
    rw [← h8]; exact isExtendable_octonaryCode K hK
  have hno := not_isAdditivelyExtendable_octonaryCode K hK
  have haddMax : IsAdditivelyMaximal (ZMod 2) K 30 2 24 (octonaryCode K hK) :=
    isAdditivelyMaximal_iff.mpr ⟨hC, hno⟩
  have hnotMax : ¬ IsMaximal 8 30 2 24 (octonaryCode K hK : Set (Fin 30 → K)) :=
    fun hm ↦ (isMaximal_iff.mp hm).2 hex
  refine ⟨h8, hC, isNondegenerateCode_octonaryCode K hK, isFaithfulCode_octonaryCode K hK,
    hex, hno, haddMax, hnotMax, octonaryCode_not_semilinearlyEquiv_linear K hK, fun b ε ↦ ?_⟩
  exact ((isAdditivelyMaximal_tfae hC ε b).out 1 3).mp haddMax

/-- **Theorem (`thm:counter`, concrete instantiation)**: instantiated at `K = GaloisField 2 3`,
there exists an extendable, faithful, nondegenerate, properly additive $(30, 2, 24)_{8/2}$-code
that is additively maximal yet admits no additive extension and has a complete projective system of
planes. -/
theorem exists_extendable_not_additivelyExtendable_30_8_2 :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (_ : Algebra (ZMod 2) K) (C : Submodule (ZMod 2) (Fin 30 → K)),
      Fintype.card K = 8 ∧
      Module.finrank (ZMod 2) K = 3 ∧
      IsAdditiveCode (ZMod 2) K 30 2 24 C ∧
      IsNondegenerateCode C ∧
      IsFaithfulCode C ∧
      IsExtendable 8 30 2 24 (C : Set (Fin 30 → K)) ∧
      ¬ IsAdditivelyExtendable (ZMod 2) K 30 2 24 C ∧
      IsAdditivelyMaximal (ZMod 2) K 30 2 24 C ∧
      ¬ IsMaximal 8 30 2 24 (C : Set (Fin 30 → K)) ∧
      (∀ L : Submodule K (Fin 30 → K),
        ¬ AreSemilinearlyEquiv (C : Set (Fin 30 → K)) (L : Set (Fin 30 → K))) ∧
      (∀ (b : Module.Basis (Fin 3) (ZMod 2) K)
         (ε : (Fin (2 * Module.finrank (ZMod 2) K) → ZMod 2) ≃ₗ[ZMod 2] C),
         ¬ ∃ (σ : Projectivization.Subspace (ZMod 2)
               (Fin (2 * Module.finrank (ZMod 2) K) → ZMod 2))
             (C' : Submodule (ZMod 2) (Fin 31 → K))
             (ε' : (Fin (2 * Module.finrank (ZMod 2) K) → ZMod 2) ≃ₗ[ZMod 2] C'),
             Module.finrank (ZMod 2) σ.submodule = Module.finrank (ZMod 2) K ∧
               IsAdditiveCode (ZMod 2) K 31 2 25 C' ∧
               Fin.snoc (projSystem b ε) σ = projSystem b ε') := by
  classical
  let K := GaloisField 2 3
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Module.finrank (ZMod 2) K = 3 := GaloisField.finrank 2 (by norm_num)
  rcases octonaryCode_extendable_not_additivelyExtendable K hK with
    ⟨h8, hC, hnd, hf, hex, hno, haddMax, hnotMax, hprop, hcomp⟩
  exact ⟨K, inferInstance, ‹Fintype K›, Classical.decEq K, inferInstance, octonaryCode K hK,
    h8, hK, hC, hnd, hf, hex, hno, haddMax, hnotMax, hprop, hcomp⟩

end Counterexample

/-! ### 4. Remarks (`rem:sevensharp`, `rem:contrast`) and Section 9 Blocking Property -/

section RemarksAndBlocking

/-- The $7$-point Sidon set `S = {0, e₁, …, e₆}` in `Fin 6 → ZMod 2` (`rem:sevensharp`). -/
def sidonSeven6 : Set (Fin 6 → ZMod 2) :=
  insert 0 (Set.range stdBasis6)

/-- Definitional unfolding of `sidonSeven6`. -/
theorem sidonSeven6_def : sidonSeven6 = insert 0 (Set.range stdBasis6) := by rfl

/-- Membership characterization for `sidonSeven6`. -/
@[simp, grind =]
theorem mem_sidonSeven6_iff {x : Fin 6 → ZMod 2} :
    x ∈ sidonSeven6 ↔ x = 0 ∨ ∃ i : Fin 6, stdBasis6 i = x := by rfl

/-- `sidonSeven6` has cardinality `7` (`rem:sevensharp`). -/
theorem sidonSeven6_ncard : sidonSeven6.ncard = 7 := by
  rw [sidonSeven6_def]
  have h0 : (0 : Fin 6 → ZMod 2) ∉ Set.range stdBasis6 := by
    rintro ⟨i, hi⟩
    have := congrArg hammingNorm hi
    rw [hammingNorm_zero, hammingNorm_stdBasis6] at this
    omega
  have hrange : (Set.range stdBasis6).ncard = 6 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ stdBasis6_injective,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Set.ncard_insert_of_notMem h0, hrange]

/-- The affine direction set of `sidonSeven6` consists precisely of the projective points `[v]`
with Hamming weight `1` or `2` (`rem:sevensharp`). -/
theorem affineDirectionSet_sidonSeven6 :
    Projectivization.affineDirectionSet (ZMod 2) sidonSeven6 =
      {P : ℙ (ZMod 2) (Fin 6 → ZMod 2) |
        ∃ (v : Fin 6 → ZMod 2) (hv : v ≠ 0),
          Projectivization.mk (ZMod 2) v hv = P ∧
            (hammingNorm v = 1 ∨ hammingNorm v = 2)} := by
  ext P
  constructor
  · rintro ⟨u, hu, w, hw, huw, rfl⟩
    have hwt : hammingNorm (u - w) = 1 ∨ hammingNorm (u - w) = 2 := by
      rw [fin6_sub_eq_add]
      rcases mem_sidonSeven6_iff.mp hu with rfl | ⟨i, rfl⟩ <;>
        rcases mem_sidonSeven6_iff.mp hw with rfl | ⟨j, rfl⟩
      · exact False.elim (huw (sub_self _))
      · left; simp [hammingNorm_stdBasis6]
      · left; simp [hammingNorm_stdBasis6]
      · have hij : i ≠ j := fun h ↦ huw (by subst h; exact sub_self _)
        right; exact hammingNorm_add_stdBasis6_pair hij
    exact ⟨u - w, huw, rfl, hwt⟩
  · rintro ⟨v, hv, rfl, h1 | h2⟩
    · obtain ⟨a, rfl⟩ := exists_stdBasis6_of_hammingNorm_one h1
      exact ⟨stdBasis6 a, Or.inr ⟨a, rfl⟩, 0, Or.inl rfl, by simpa using hv, by simp⟩
    · obtain ⟨a, b, _, rfl⟩ := exists_pair_stdBasis6_of_hammingNorm_two h2
      refine ⟨stdBasis6 a, Or.inr ⟨a, rfl⟩, stdBasis6 b, Or.inr ⟨b, rfl⟩, ?_, ?_⟩
      · rw [fin6_sub_eq_add]; exact hv
      · congr 1; exact fin6_sub_eq_add _ _

/-- The direction set of `sidonSeven6` has cardinality `21` (`rem:sevensharp`). -/
theorem ncard_affineDirectionSet_sidonSeven6 :
    (Projectivization.affineDirectionSet (ZMod 2) sidonSeven6).ncard = 21 := by
  rw [affineDirectionSet_sidonSeven6]
  have heq : {P : ℙ (ZMod 2) (Fin 6 → ZMod 2) |
      ∃ (v : Fin 6 → ZMod 2) (hv : v ≠ 0),
        Projectivization.mk (ZMod 2) v hv = P ∧ (hammingNorm v = 1 ∨ hammingNorm v = 2)} =
      {P : ℙ (ZMod 2) (Fin 6 → ZMod 2) |
        ∃ (v : Fin 6 → ZMod 2) (hv : v ≠ 0),
          Projectivization.mk (ZMod 2) v hv = P ∧ hammingNorm v ∈ ({1, 2} : Set ℕ)} := by
    ext P; simp
  rw [heq, ncard_proj_weights_fin_six (by simp)]
  have hcoe : {v : Fin 6 → ZMod 2 | hammingNorm v ∈ ({1, 2} : Set ℕ)} =
      ((Finset.univ.filter fun v : Fin 6 → ZMod 2 ↦ hammingNorm v = 1) ∪
        (Finset.univ.filter fun v : Fin 6 → ZMod 2 ↦ hammingNorm v = 2) :
        Finset (Fin 6 → ZMod 2)) := by
    ext v; simp
  have hdisj : Disjoint (Finset.univ.filter fun v : Fin 6 → ZMod 2 ↦ hammingNorm v = 1)
      (Finset.univ.filter fun v : Fin 6 → ZMod 2 ↦ hammingNorm v = 2) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [hcoe, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
    card_filter_hammingNorm_eq 1, card_filter_hammingNorm_eq 2]
  decide

private lemma stdBasis6_ne_add_stdBasis6 {u v w : Fin 6} (hvw : v ≠ w) :
    stdBasis6 u ≠ stdBasis6 v + stdBasis6 w := by
  intro h
  have hwt := congrArg hammingNorm h
  rw [hammingNorm_stdBasis6, hammingNorm_add_stdBasis6_pair hvw] at hwt
  omega

/-- `sidonSeven6` is a Sidon set: no four distinct elements of `sidonSeven6` sum to `0`
(`rem:sevensharp`). -/
theorem sidonSeven6_isSidon {a b c e : Fin 6 → ZMod 2}
    (ha : a ∈ sidonSeven6) (hb : b ∈ sidonSeven6) (hc : c ∈ sidonSeven6) (he : e ∈ sidonSeven6)
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) :
    a + b + c + e ≠ 0 := by
  intro hsum
  have heq : a + b = c + e := by
    rw [← TauCeti.add_eq_zero_iff_eq_of_charTwo (ZMod 2), ← add_assoc]
    exact hsum
  have hsupp := congrArg supp6 heq
  rw [supp6_add, supp6_add] at hsupp
  rcases mem_sidonSeven6_iff.mp ha with rfl | ⟨ia, rfl⟩ <;>
    rcases mem_sidonSeven6_iff.mp hb with rfl | ⟨ib, rfl⟩ <;>
    rcases mem_sidonSeven6_iff.mp hc with rfl | ⟨ic, rfl⟩ <;>
    rcases mem_sidonSeven6_iff.mp he with rfl | ⟨ie, rfl⟩
  all_goals
    try
      first
      | exact hab rfl
      | exact hac rfl
      | exact hae rfl
      | exact hbc rfl
      | exact hbe rfl
      | exact hce rfl
      | (rw [zero_add] at heq
         exact stdBasis6_ne_add_stdBasis6 (fun h ↦ hce (congrArg stdBasis6 h)) heq)
      | (rw [add_zero] at heq
         exact stdBasis6_ne_add_stdBasis6 (fun h ↦ hce (congrArg stdBasis6 h)) heq)
      | (rw [zero_add] at heq
         exact stdBasis6_ne_add_stdBasis6 (fun h ↦ hab (congrArg stdBasis6 h)) heq.symm)
      | (rw [add_zero] at heq
         exact stdBasis6_ne_add_stdBasis6 (fun h ↦ hab (congrArg stdBasis6 h)) heq.symm)
  have hic_ne_ie : ic ≠ ie := fun h ↦ hce (congrArg stdBasis6 h)
  have hic_mem : ic ∈ symmDiff (supp6 (stdBasis6 ia)) (supp6 (stdBasis6 ib)) := by
    rw [hsupp, Finset.mem_symmDiff]
    left
    refine ⟨?_, ?_⟩
    · simp [mem_supp6, stdBasis6_apply]
    · simp [mem_supp6, stdBasis6_apply, hic_ne_ie]
  simp only [Finset.mem_symmDiff, mem_supp6, stdBasis6_apply, ne_eq] at hic_mem
  rcases hic_mem with ⟨hcia, _⟩ | ⟨hcib, _⟩
  · exact hac (congrArg stdBasis6 (by simpa using hcia : ic = ia)).symm
  · exact hbc (congrArg stdBasis6 (by simpa using hcib : ic = ib)).symm

/-- **Remark (`rem:sevensharp`)**: `sidonSeven6` is a `7`-point set in `Fin 6 → ZMod 2` whose
direction set has cardinality `21`, consists of points of weight `1` or `2`, and contains no
projective plane of `PG(5, 2)` (showing sharpness of the ambient dimension `5` in `lem:seven`). -/
theorem sidonSeven_fin_six_no_plane :
    sidonSeven6.ncard = 7 ∧
    (Projectivization.affineDirectionSet (ZMod 2) sidonSeven6).ncard = 21 ∧
    (∀ π : Projectivization.Subspace (ZMod 2) (Fin 6 → ZMod 2),
      Module.finrank (ZMod 2) π.submodule = 3 →
        ¬ (π : Set (ℙ (ZMod 2) (Fin 6 → ZMod 2))) ⊆
          Projectivization.affineDirectionSet (ZMod 2) sidonSeven6) := by
  refine ⟨sidonSeven6_ncard, ncard_affineDirectionSet_sidonSeven6, fun π hπ hsub ↦ ?_⟩
  obtain ⟨v, hvπ, hv0, hv34⟩ := exists_hammingNorm_three_or_four_of_finrank_three hπ
  have hPπ : Projectivization.mk (ZMod 2) v hv0 ∈ π :=
    (Projectivization.Subspace.mem_submodule_iff π hv0).mp hvπ
  have hdir := hsub hPπ
  rw [affineDirectionSet_sidonSeven6] at hdir
  obtain ⟨w, hw, hmk, hw12⟩ := hdir
  have hvw : w = v := (mk_eq_mk_iff_zmod_two hw hv0).mp hmk
  rw [hvw] at hw12
  rcases hv34 with h3 | h4 <;> rcases hw12 with h1 | h2 <;> omega

/-- No projective plane of `PG(5, 2)` is contained in
`Projectivization.affineDirectionSet (ZMod 2) octonaryTransversal` (`rem:contrast`). -/
theorem not_plane_subset_affineDirectionSet_octonaryTransversal
    {π : Projectivization.Subspace (ZMod 2) (Fin 6 → ZMod 2)}
    (hπ : Module.finrank (ZMod 2) π.submodule = 3) :
    ¬ (π : Set (ℙ (ZMod 2) (Fin 6 → ZMod 2))) ⊆
      Projectivization.affineDirectionSet (ZMod 2) octonaryTransversal := by
  intro hsub
  obtain ⟨v, hvπ, hv0, hv34⟩ := exists_hammingNorm_three_or_four_of_finrank_three hπ
  have hPπ : Projectivization.mk (ZMod 2) v hv0 ∈ π :=
    (Projectivization.Subspace.mem_submodule_iff π hv0).mp hvπ
  have hdir := hsub hPπ
  rw [affineDirectionSet_octonaryTransversal] at hdir
  obtain ⟨w, hw, hmk, hw_mem⟩ := hdir
  have hvw : w = v := (mk_eq_mk_iff_zmod_two hw hv0).mp hmk
  rw [hvw] at hw_mem
  rcases hv34 with h3 | h3 <;> simp [h3] at hw_mem

/-- **Remark (`rem:contrast`)**: in `Fin 6 → ZMod 2`, every `16`-point set determines all `15`
points of a solid (`thm:dir16`), whereas the `8`-point set `octonaryTransversal` determines no
projective plane (`prop:ext`). -/
theorem contrast_sixteen_vs_eight :
    (∀ T : Set (Fin 6 → ZMod 2), T.ncard = 16 →
      ∃ U : Projectivization.Subspace (ZMod 2) (Fin 6 → ZMod 2),
        Module.finrank (ZMod 2) U.submodule = 4 ∧
          (U : Set (ℙ (ZMod 2) (Fin 6 → ZMod 2))) ⊆
            Projectivization.affineDirectionSet (ZMod 2) T) ∧
    (octonaryTransversal.ncard = 8 ∧
      ∀ π : Projectivization.Subspace (ZMod 2) (Fin 6 → ZMod 2),
        Module.finrank (ZMod 2) π.submodule = 3 →
          ¬ (π : Set (ℙ (ZMod 2) (Fin 6 → ZMod 2))) ⊆
            Projectivization.affineDirectionSet (ZMod 2) octonaryTransversal) :=
  ⟨fun _ hT ↦ exists_solid_subset_affineDirectionSet_fin_six_zmod_two hT,
    octonaryTransversal_ncard,
    fun _ hπ ↦ not_plane_subset_affineDirectionSet_octonaryTransversal hπ⟩

/-- **Section 9 blocking-without-solid property**: `fatPoints` of `octonaryCode K hK` blocks
every projective plane (`finrank = 3`) of `PG(5, 2)` yet contains no solid (`finrank = 4`). -/
theorem octonaryCode_fatPoints_blocking_and_no_solid (K : Type*) [Field K] [Algebra (ZMod 2) K]
    (hK : Module.finrank (ZMod 2) K = 3) :
    Projectivization.IsBlockingSet 3
        (fatPoints (dualSystem (octonaryCodeEncoding K hK)) 24) ∧
      ∀ M : Projectivization.Subspace (ZMod 2)
          (Fin (2 * Module.finrank (ZMod 2) K) → ZMod 2),
        Module.finrank (ZMod 2) M.submodule = 4 →
          ¬ (M : Set (ℙ (ZMod 2) (Fin (2 * Module.finrank (ZMod 2) K) → ZMod 2))) ⊆
            fatPoints (dualSystem (octonaryCodeEncoding K hK)) 24 := by
  classical
  have _ : FiniteDimensional (ZMod 2) K := Module.finite_of_finrank_eq_succ hK
  have _ : Finite K := Module.finite_of_finite (ZMod 2)
  let _ : Fintype K := Fintype.ofFinite K
  let ε := octonaryCodeEncoding K hK
  have hC := isAdditiveCode_octonaryCode K hK
  have hex := isExtendable_octonaryCode K hK
  have hno := not_isAdditivelyExtendable_octonaryCode K hK
  refine ⟨?_, ?_⟩
  · rw [Projectivization.isBlockingSet_def]
    intro Λ hΛ
    by_contra hnone
    have hdisj : Disjoint
        (Λ : Set (ℙ (ZMod 2) (Fin (2 * Module.finrank (ZMod 2) K) → ZMod 2)))
        (fatPoints (dualSystem ε) 24) :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hnone)
    exact hno ((isAdditivelyExtendable_iff_exists_disjoint_flat hC ε).mpr
      ⟨Λ, by omega, hdisj⟩)
  · intro M hM
    exact not_mFlat_subset_fatPoints_of_isExtendable hC ε hex M (by omega)

end RemarksAndBlocking

end Papers.arxiv_2607_22297
