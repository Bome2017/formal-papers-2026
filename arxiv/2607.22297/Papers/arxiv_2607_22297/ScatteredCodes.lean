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

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Papers.arxiv_2607_22297.ScatteredLinearSets
public import Papers.arxiv_2607_22297.SemilinearEquivalence

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Scattered Additive Codes ($C_t$), Subfield Sensitivity, and Blocking Geometry

This module formalizes the scattered additive code construction (`defn:codeCt`), the main
theorem (`thm:scattercode`), the subfield-linearity and properly-additive remarks (`rem:subfield`,
`rem:properlyadd`), and the blocking-without-planes geometry from the concluding remarks of Alderson
(`arXiv:2607.22297v1`), under standard Lean axioms:

1. **Parameters and construction (`defn:codeCt`)**: `scatterCodeLen`, `scatterCodeDist`,
   `externalLineEnum`, `scatterCoordMap`, `scatterCodeEncodeOf`, `scatterCodeOf`,
   `scatterCodeEncode`, `scatterCode`, and the canonical encoding equivalence `scatterCodeEncoding`.
2. **Main theorem (`thm:scattercode`)**: proof for arbitrary enumerations and coordinate maps
   (and specialized to `scatterCode`) that $C_t$ is a faithful, nondegenerate, two-distance additive
   $(n_t, 2, d_t)_{q^2/q}$-code with $n_t = t^4(t - 1)^2(t^2 + t + 1)$ and $d_t = n_t - t^3(t - 1)$,
   dual system consisting of the external lines of $L_U$, fat points equal to
   $\Pi \setminus L_U$, no additive extension over $E = \mathrm{GF}(t^2)$, and an explicit
   coset-partition extension over $K = \mathrm{GF}(t^4)$.
3. **Concrete prime-power instantiations**: explicit $(112, 2, 104)_{16/4}$ and
   $(4212, 2, 4158)_{81/9}$ witnesses built via `GaloisField` and
   `IntermediateField.frobeniusPow`.
4. **Subfield extendability, proper additivity, and blocking geometry**: `rem:subfield`
   (`isAdditivelyExtendable_scatterCode_restrictScalars`), `rem:properlyadd`
   (`scatterCode_not_semilinearlyEquiv_linear`), and the blocking-set / plane-free property
   (`natCard_add_one_le_ncard_plane_inter_linearSet_scatteredSubspace`,
   `scatterCode_fatPoints_blocking_and_no_plane`).

## Main declarations

* `scatterCodeLen`, `scatterCodeDist`, `externalLineEnum`, `scatterCoordMap`
* `scatterCodeEncodeOf`, `scatterCodeOf`, `scatterCodeEncode`, `scatterCode`,
  `scatterFin4Equiv`, `scatterCodeEncodingOf`, `scatterCodeEncoding`
* `isAdditiveCode_scatterCode`, `isFaithfulCode_scatterCode`, `isNondegenerateCode_scatterCode`,
  `scatterCode_two_distance`, `dualSystem_scatterCode`, `fatPoints_scatterCode`,
  `not_isAdditivelyExtendable_scatterCode`, `isExtendable_scatterCode`
* `exists_extendable_not_additivelyExtendable_prime_four`,
  `exists_extendable_not_additivelyExtendable_112_16_4`,
  `exists_extendable_not_additivelyExtendable_4212_81_9`
* `isAdditiveCode_scatterCode_restrictScalars`,
  `isAdditivelyExtendable_scatterCode_restrictScalars`,
  `scatterCode_not_semilinearlyEquiv_linear`,
  `natCard_add_one_le_ncard_plane_inter_linearSet_scatteredSubspace`,
  `scatterCode_fatPoints_blocking_and_no_plane`

## Source correspondence

Citing `Additive-Extensions-Arxiv.tex` (`arXiv:2607.22297v1`):

* Definition `\label{defn:codeCt}`: `scatterCodeLen`, `scatterCodeDist`, `externalLineEnum`,
  `scatterCoordMap`, `scatterCodeEncode`, `scatterCode`.
* Theorem `\label{thm:scattercode}`: `isAdditiveCode_scatterCode`, `isFaithfulCode_scatterCode`,
  `isNondegenerateCode_scatterCode`, `scatterCode_two_distance`, `dualSystem_scatterCode`,
  `fatPoints_scatterCode`, `not_isAdditivelyExtendable_scatterCode`, `isExtendable_scatterCode`,
  `exists_extendable_not_additivelyExtendable_112_16_4`,
  `exists_extendable_not_additivelyExtendable_4212_81_9`.
* Remark `\label{rem:subfield}`: `isAdditiveCode_scatterCode_restrictScalars`,
  `isAdditivelyExtendable_scatterCode_restrictScalars`.
* Remark `\label{rem:properlyadd}`: `scatterCode_not_semilinearlyEquiv_linear`.
* Section `\label{sec:remarks}` (blocking-without-planes geometry):
  `natCard_add_one_le_ncard_plane_inter_linearSet_scatteredSubspace`,
  `scatterCode_fatPoints_blocking_and_no_plane`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22297

open scoped LinearAlgebra.Projectivization

/-! ### 1. Parameters and Construction of $C_t$ (`defn:codeCt`) -/

section CodeConstruction

/-- Length $n_t = t^4(t - 1)^2(t^2 + t + 1)$ of the scattered additive code $C_t$. -/
def scatterCodeLen (t : ℕ) : ℕ :=
  t ^ 4 * (t - 1) ^ 2 * (t ^ 2 + t + 1)

/-- Definitional unfolding of `scatterCodeLen`. -/
theorem scatterCodeLen_def (t : ℕ) :
    scatterCodeLen t = t ^ 4 * (t - 1) ^ 2 * (t ^ 2 + t + 1) := by rfl

/-- Minimum distance $d_t = n_t - t^3(t - 1)$ of the scattered additive code $C_t$. -/
def scatterCodeDist (t : ℕ) : ℕ :=
  scatterCodeLen t - t ^ 3 * (t - 1)

/-- Definitional unfolding of `scatterCodeDist`. -/
theorem scatterCodeDist_def (t : ℕ) :
    scatterCodeDist t = scatterCodeLen t - t ^ 3 * (t - 1) := by rfl

/-- For `2 ≤ t`, the difference term `t^3 * (t - 1)` is strictly smaller than `scatterCodeLen t`. -/
theorem scatterCode_gap_lt_len {t : ℕ} (ht : 2 ≤ t) :
    t ^ 3 * (t - 1) < scatterCodeLen t := by
  rw [scatterCodeLen_def]
  have ht1 : 1 ≤ t := by omega
  zify [ht1]
  have hfactor :
      (t : ℤ) ^ 4 * ((t : ℤ) - 1) ^ 2 * ((t : ℤ) ^ 2 + t + 1) -
        (t : ℤ) ^ 3 * ((t : ℤ) - 1) =
      (t : ℤ) ^ 3 * ((t : ℤ) - 1) *
        ((t : ℤ) * ((t : ℤ) - 1) * ((t : ℤ) ^ 2 + t + 1) - 1) := by ring
  have htZ : (2 : ℤ) ≤ t := by exact_mod_cast ht
  have hpos1 : (0 : ℤ) < (t : ℤ) ^ 3 * ((t : ℤ) - 1) := by nlinarith
  have hpos2 : (0 : ℤ) < (t : ℤ) * ((t : ℤ) - 1) * ((t : ℤ) ^ 2 + t + 1) - 1 := by nlinarith
  linarith [mul_pos hpos1 hpos2]

/-- For `2 ≤ t`, `scatterCodeLen t` is positive (in fact at least `2`). -/
theorem two_le_scatterCodeLen {t : ℕ} (ht : 2 ≤ t) : 2 ≤ scatterCodeLen t := by
  have hgap : 2 ≤ t ^ 3 * (t - 1) := by
    have h1 : 8 ≤ t ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ t ^ 3 := Nat.pow_le_pow_left ht 3
    have h2 : 1 ≤ t - 1 := by omega
    nlinarith
  exact hgap.trans (scatterCode_gap_lt_len ht).le

/-- For `2 ≤ t`, `scatterCodeDist t < scatterCodeLen t`. -/
theorem scatterCodeDist_lt_scatterCodeLen {t : ℕ} (ht : 2 ≤ t) :
    scatterCodeDist t < scatterCodeLen t := by
  rw [scatterCodeDist_def]
  have hgap_pos : 0 < t ^ 3 * (t - 1) := by
    have h1 : 1 ≤ t ^ 3 := Nat.one_le_pow 3 t (by omega)
    have h2 : 1 ≤ t - 1 := by omega
    positivity
  have hlen_pos : 0 < scatterCodeLen t := by
    have := two_le_scatterCodeLen ht
    omega
  exact Nat.sub_lt hlen_pos hgap_pos

/-- For `2 ≤ t`, `scatterCodeDist t` is positive. -/
theorem scatterCodeDist_pos {t : ℕ} (ht : 2 ≤ t) : 0 < scatterCodeDist t := by
  rw [scatterCodeDist_def]
  exact Nat.sub_pos_of_lt (scatterCode_gap_lt_len ht)

/-- For `2 ≤ t`, `scatterCodeLen t - scatterCodeDist t = t ^ 3 * (t - 1)`. -/
theorem scatterCodeLen_sub_scatterCodeDist {t : ℕ} (ht : 2 ≤ t) :
    scatterCodeLen t - scatterCodeDist t = t ^ 3 * (t - 1) := by
  rw [scatterCodeDist_def]
  exact Nat.sub_sub_self (scatterCode_gap_lt_len ht).le

/-- Chosen enumeration of all external lines of `linearSet E (scatteredSubspace F E)` in
$\mathrm{PG}(3, E)$ (`defn:codeCt`). -/
noncomputable def externalLineEnum (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Finite F] [Finite E] (hFE : Module.finrank F E = 2) :
    Fin (scatterCodeLen (Nat.card F)) ≃
      {L : Projectivization.Subspace E (Fin 4 → E) //
        IsExternalLine L (Projectivization.linearSet E (scatteredSubspace F E))} :=
  let _ : Finite (Fin 4 → E) := Module.finite_of_finite E
  let _ : Finite (Projectivization.Subspace E (Fin 4 → E)) :=
    Finite.of_injective (SetLike.coe : _ → Set (ℙ E (Fin 4 → E))) SetLike.coe_injective
  let _ : Fintype {L : Projectivization.Subspace E (Fin 4 → E) //
      IsExternalLine L (Projectivization.linearSet E (scatteredSubspace F E))} :=
    Fintype.ofFinite _
  (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ncard_externalLine_scatteredSubspace hFE,
      scatterCodeLen_def])).symm

private noncomputable def coordMapOfLine {E K : Type*} [Field E] [Field K] [Algebra E K]
    (hEK : Module.finrank E K = 2) (L : Projectivization.Subspace E (Fin 4 → E))
    (hL : Module.finrank E L.submodule = 2) :
    {ρ : (Fin 4 → E) →ₗ[E] K // LinearMap.ker ρ = L.submodule ∧ Function.Surjective ρ} := by
  have _ : FiniteDimensional E K := Module.finite_of_finrank_eq_succ hEK
  have hsum : Module.finrank E ((Fin 4 → E) ⧸ L.submodule) + Module.finrank E L.submodule = 4 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_quotient_add_finrank L.submodule
  have hdimQ : Module.finrank E ((Fin 4 → E) ⧸ L.submodule) = 2 := by omega
  let eQ : ((Fin 4 → E) ⧸ L.submodule) ≃ₗ[E] K :=
    (Module.finBasis E ((Fin 4 → E) ⧸ L.submodule)).equiv (Module.finBasis E K)
      (finCongr (hdimQ.trans hEK.symm))
  let ρ : (Fin 4 → E) →ₗ[E] K := eQ.toLinearMap.comp L.submodule.mkQ
  exact ⟨ρ, by ext v; simp [ρ], eQ.surjective.comp (Submodule.mkQ_surjective _)⟩

/-- Chosen surjective `E`-linear coordinate map `(Fin 4 → E) →ₗ[E] K` whose kernel corresponds to
the `j`-th external line `externalLineEnum F E hFE j` (`defn:codeCt`). -/
noncomputable def scatterCoordMap (F E K : Type*) [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2)
    (j : Fin (scatterCodeLen (Nat.card F))) : (Fin 4 → E) →ₗ[E] K :=
  (coordMapOfLine hEK (externalLineEnum F E hFE j).1
    (isExternalLine_iff.mp (externalLineEnum F E hFE j).2).1).1

/-- The kernel of `scatterCoordMap` equals the submodule of the `j`-th external line. -/
theorem ker_scatterCoordMap (F E K : Type*) [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2)
    (j : Fin (scatterCodeLen (Nat.card F))) :
    LinearMap.ker (scatterCoordMap F E K hFE hEK j) =
      (externalLineEnum F E hFE j).1.submodule :=
  (coordMapOfLine hEK (externalLineEnum F E hFE j).1
    (isExternalLine_iff.mp (externalLineEnum F E hFE j).2).1).2.1

/-- Each coordinate map `scatterCoordMap` is surjective onto `K`. -/
theorem surjective_scatterCoordMap (F E K : Type*) [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2)
    (j : Fin (scatterCodeLen (Nat.card F))) :
    Function.Surjective (scatterCoordMap F E K hFE hEK j) :=
  (coordMapOfLine hEK (externalLineEnum F E hFE j).1
    (isExternalLine_iff.mp (externalLineEnum F E hFE j).2).1).2.2

/-- General `E`-linear encoding map `(Fin 4 → E) →ₗ[E] (Fin n → K)` from a family of coordinate
maps `ρ : Fin n → (Fin 4 → E) →ₗ[E] K` (`defn:codeCt`). -/
def scatterCodeEncodeOf {E K : Type*} [Field E] [Field K] [Algebra E K] {n : ℕ}
    (ρ : Fin n → (Fin 4 → E) →ₗ[E] K) : (Fin 4 → E) →ₗ[E] (Fin n → K) :=
  LinearMap.pi ρ

/-- Definitional unfolding of `scatterCodeEncodeOf`. -/
theorem scatterCodeEncodeOf_def {E K : Type*} [Field E] [Field K] [Algebra E K] {n : ℕ}
    (ρ : Fin n → (Fin 4 → E) →ₗ[E] K) :
    scatterCodeEncodeOf ρ = LinearMap.pi ρ := by rfl

/-- Evaluation of `scatterCodeEncodeOf`. -/
@[simp, grind =]
theorem scatterCodeEncodeOf_apply {E K : Type*} [Field E] [Field K] [Algebra E K] {n : ℕ}
    (ρ : Fin n → (Fin 4 → E) →ₗ[E] K) (v : Fin 4 → E) (j : Fin n) :
    scatterCodeEncodeOf ρ v j = ρ j v := by rfl

/-- General `E`-linear scattered code `{(ρ 0 v, ..., ρ (n - 1) v) : v ∈ Fin 4 → E}`
(`defn:codeCt`). -/
def scatterCodeOf {E K : Type*} [Field E] [Field K] [Algebra E K] {n : ℕ}
    (ρ : Fin n → (Fin 4 → E) →ₗ[E] K) : Submodule E (Fin n → K) :=
  LinearMap.range (scatterCodeEncodeOf ρ)

/-- Definitional unfolding of `scatterCodeOf`. -/
theorem scatterCodeOf_def {E K : Type*} [Field E] [Field K] [Algebra E K] {n : ℕ}
    (ρ : Fin n → (Fin 4 → E) →ₗ[E] K) :
    scatterCodeOf ρ = LinearMap.range (scatterCodeEncodeOf ρ) := by rfl

/-- Membership criterion for `scatterCodeOf`. -/
@[simp, grind =]
theorem mem_scatterCodeOf_iff {E K : Type*} [Field E] [Field K] [Algebra E K] {n : ℕ}
    {ρ : Fin n → (Fin 4 → E) →ₗ[E] K} {w : Fin n → K} :
    w ∈ scatterCodeOf ρ ↔ ∃ v : Fin 4 → E, (fun j ↦ ρ j v) = w := by
  rw [scatterCodeOf_def, LinearMap.mem_range]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨v, funext fun j ↦ by simpa using congrFun hv j⟩,
    fun ⟨v, hv⟩ ↦ ⟨v, funext fun j ↦ by simpa using congrFun hv j⟩⟩

/-- Canonical encoding map `(Fin 4 → E) →ₗ[E] (Fin (scatterCodeLen (Nat.card F)) → K)` for
$C_t$ (`defn:codeCt`). -/
noncomputable def scatterCodeEncode (F E K : Type*) [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2) :
    (Fin 4 → E) →ₗ[E] (Fin (scatterCodeLen (Nat.card F)) → K) :=
  scatterCodeEncodeOf (scatterCoordMap F E K hFE hEK)

/-- Definitional unfolding of `scatterCodeEncode`. -/
theorem scatterCodeEncode_def (F E K : Type*) [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2) :
    scatterCodeEncode F E K hFE hEK = scatterCodeEncodeOf (scatterCoordMap F E K hFE hEK) := by
  rfl

/-- Evaluation of `scatterCodeEncode`. -/
@[simp, grind =]
theorem scatterCodeEncode_apply (F E K : Type*) [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2)
    (v : Fin 4 → E) (j : Fin (scatterCodeLen (Nat.card F))) :
    scatterCodeEncode F E K hFE hEK v j = scatterCoordMap F E K hFE hEK j v := by rfl

/-- The canonical scattered additive code $C_t \le K^{n_t}$ (`defn:codeCt`). -/
noncomputable def scatterCode (F E K : Type*) [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2) :
    Submodule E (Fin (scatterCodeLen (Nat.card F)) → K) :=
  scatterCodeOf (scatterCoordMap F E K hFE hEK)

/-- Definitional unfolding of `scatterCode`. -/
theorem scatterCode_def (F E K : Type*) [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2) :
    scatterCode F E K hFE hEK = scatterCodeOf (scatterCoordMap F E K hFE hEK) := by rfl

/-- Membership criterion for `scatterCode`. -/
@[simp, grind =]
theorem mem_scatterCode_iff {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2)
    {w : Fin (scatterCodeLen (Nat.card F)) → K} :
    w ∈ scatterCode F E K hFE hEK ↔
      ∃ v : Fin 4 → E, (fun j ↦ scatterCoordMap F E K hFE hEK j v) = w :=
  mem_scatterCodeOf_iff

/-- Linear transport equivalence `(Fin 4 → E) ≃ₗ[E] (Fin (2 * Module.finrank E K) → E)` when
`Module.finrank E K = 2`. -/
noncomputable def scatterFin4Equiv (E K : Type*) [Field E] [Field K] [Algebra E K]
    (hEK : Module.finrank E K = 2) :
    (Fin 4 → E) ≃ₗ[E] (Fin (2 * Module.finrank E K) → E) :=
  LinearEquiv.piCongrLeft E (fun _ ↦ E) (finCongr (by rw [hEK]))

/-- Definitional unfolding of `scatterFin4Equiv`. -/
theorem scatterFin4Equiv_def (E K : Type*) [Field E] [Field K] [Algebra E K]
    (hEK : Module.finrank E K = 2) :
    scatterFin4Equiv E K hEK =
      LinearEquiv.piCongrLeft E (fun _ ↦ E) (finCongr (by rw [hEK])) := by rfl

end CodeConstruction

/-! ### 2. Weight Formula, Dual System, and Main Theorem (`thm:scattercode`) -/

section MainTheorem

private lemma pi_single_zero_notMem_linearSet {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite F] :
    Projectivization.mk E (Pi.single 0 (1 : E) : Fin 4 → E) (by
      intro h0; exact one_ne_zero (α := E) (by simpa using congrFun h0 0)) ∉
      Projectivization.linearSet E (scatteredSubspace F E) := by
  rw [Projectivization.mk_mem_linearSet_iff]
  rintro ⟨c, hc0, hcmem⟩
  have h2 := (mem_scatteredSubspace_iff.mp hcmem).1
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
    mul_zero, mul_one] at h2
  exact hc0 (eq_zero_of_pow_eq_zero h2.symm)

private lemma ncard_zero_coord_scatterCodeEncodeOf_of_mem {F E K : Type*} [Field F] [Field E]
    [Field K] [Algebra F E] [Algebra E K] [Finite F]
    (extLines : Fin (scatterCodeLen (Nat.card F)) ≃
      {L : Projectivization.Subspace E (Fin 4 → E) //
        IsExternalLine L (Projectivization.linearSet E (scatteredSubspace F E))})
    {ρ : Fin (scatterCodeLen (Nat.card F)) → (Fin 4 → E) →ₗ[E] K}
    (hker : ∀ j, LinearMap.ker (ρ j) = (extLines j).1.submodule)
    {v : Fin 4 → E} (hv : v ≠ 0)
    (hQ : Projectivization.mk E v hv ∈ Projectivization.linearSet E (scatteredSubspace F E)) :
    ({j : Fin (scatterCodeLen (Nat.card F)) | ρ j v = 0}).ncard = 0 := by
  let Q := Projectivization.mk E v hv
  have hempty : {j : Fin (scatterCodeLen (Nat.card F)) | ρ j v = 0} = ∅ := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rw [← LinearMap.mem_ker, hker j, Projectivization.Subspace.mem_submodule_iff _ hv]
    intro hQj
    exact Set.notMem_empty Q ((isExternalLine_iff.mp (extLines j).2).2 ▸ ⟨hQj, hQ⟩)
  rw [hempty, Set.ncard_empty]

private lemma ncard_zero_coord_scatterCodeEncodeOf_of_notMem {F E K : Type*} [Field F] [Field E]
    [Field K] [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2)
    (extLines : Fin (scatterCodeLen (Nat.card F)) ≃
      {L : Projectivization.Subspace E (Fin 4 → E) //
        IsExternalLine L (Projectivization.linearSet E (scatteredSubspace F E))})
    {ρ : Fin (scatterCodeLen (Nat.card F)) → (Fin 4 → E) →ₗ[E] K}
    (hker : ∀ j, LinearMap.ker (ρ j) = (extLines j).1.submodule)
    {v : Fin 4 → E} (hv : v ≠ 0)
    (hQ : Projectivization.mk E v hv ∉ Projectivization.linearSet E (scatteredSubspace F E)) :
    ({j : Fin (scatterCodeLen (Nat.card F)) | ρ j v = 0}).ncard =
      Nat.card F ^ 3 * (Nat.card F - 1) := by
  classical
  let U_set := Projectivization.linearSet E (scatteredSubspace F E)
  let Q := Projectivization.mk E v hv
  have hmem_iff : ∀ j : Fin (scatterCodeLen (Nat.card F)), ρ j v = 0 ↔ Q ∈ (extLines j).1 := by
    intro j
    rw [← LinearMap.mem_ker, hker j, Projectivization.Subspace.mem_submodule_iff _ hv]
  let S : Set (Projectivization.Subspace E (Fin 4 → E)) := {L | Q ∈ L ∧ IsExternalLine L U_set}
  have heqv : {j : Fin (scatterCodeLen (Nat.card F)) // ρ j v = 0} ≃ S :=
    { toFun := fun ⟨j, hj⟩ ↦ ⟨(extLines j).1, (hmem_iff j).mp hj, (extLines j).2⟩
      invFun := fun ⟨L, hQL, hLext⟩ ↦ ⟨extLines.symm ⟨L, hLext⟩, by
        rw [hmem_iff]
        simpa using hQL⟩
      left_inv := fun ⟨j, _⟩ ↦ Subtype.ext (extLines.symm_apply_apply j)
      right_inv := fun ⟨L, _, hLext⟩ ↦ Subtype.ext (by
        dsimp
        exact congrArg Subtype.val (extLines.apply_symm_apply ⟨L, hLext⟩)) }
  rw [← Nat.card_coe_set_eq]
  refine (Nat.card_congr heqv).trans ?_
  rw [Nat.card_coe_set_eq]
  exact ncard_externalLine_mem_of_notMem hFE hQ

/-- Hamming weight of `scatterCodeEncodeOf ρ v` when the projective point of `v` lies in
`linearSet E (scatteredSubspace F E)` (`thm:scattercode`). -/
theorem hammingNorm_scatterCodeEncodeOf_of_mem {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [DecidableEq K]
    (extLines : Fin (scatterCodeLen (Nat.card F)) ≃
      {L : Projectivization.Subspace E (Fin 4 → E) //
        IsExternalLine L (Projectivization.linearSet E (scatteredSubspace F E))})
    {ρ : Fin (scatterCodeLen (Nat.card F)) → (Fin 4 → E) →ₗ[E] K}
    (hker : ∀ j, LinearMap.ker (ρ j) = (extLines j).1.submodule)
    {v : Fin 4 → E} (hv : v ≠ 0)
    (hQ : Projectivization.mk E v hv ∈ Projectivization.linearSet E (scatteredSubspace F E)) :
    hammingNorm (scatterCodeEncodeOf ρ v) = scatterCodeLen (Nat.card F) := by
  classical
  have hnc := ncard_zero_coord_scatterCodeEncodeOf_of_mem extLines hker hv hQ
  have hcard_filter : (Finset.univ.filter fun j ↦ ρ j v = 0).card =
      ({j : Fin (scatterCodeLen (Nat.card F)) | ρ j v = 0}).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext j; simp
  have hsum : hammingNorm (scatterCodeEncodeOf ρ v) +
      (Finset.univ.filter fun j ↦ ρ j v = 0).card = scatterCodeLen (Nat.card F) := by
    unfold hammingNorm
    simp only [scatterCodeEncodeOf_apply]
    simpa using Finset.card_filter_add_card_filter_not
      (p := fun j ↦ ρ j v ≠ 0) (s := Finset.univ)
  omega

/-- Hamming weight of `scatterCodeEncodeOf ρ v` when the projective point of `v` lies outside
`linearSet E (scatteredSubspace F E)` (`thm:scattercode`). -/
theorem hammingNorm_scatterCodeEncodeOf_of_notMem {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E] [DecidableEq K]
    (hFE : Module.finrank F E = 2)
    (extLines : Fin (scatterCodeLen (Nat.card F)) ≃
      {L : Projectivization.Subspace E (Fin 4 → E) //
        IsExternalLine L (Projectivization.linearSet E (scatteredSubspace F E))})
    {ρ : Fin (scatterCodeLen (Nat.card F)) → (Fin 4 → E) →ₗ[E] K}
    (hker : ∀ j, LinearMap.ker (ρ j) = (extLines j).1.submodule)
    {v : Fin 4 → E} (hv : v ≠ 0)
    (hQ : Projectivization.mk E v hv ∉ Projectivization.linearSet E (scatteredSubspace F E)) :
    hammingNorm (scatterCodeEncodeOf ρ v) = scatterCodeDist (Nat.card F) := by
  classical
  have hnc := ncard_zero_coord_scatterCodeEncodeOf_of_notMem hFE extLines hker hv hQ
  have hcard_filter : (Finset.univ.filter fun j ↦ ρ j v = 0).card =
      ({j : Fin (scatterCodeLen (Nat.card F)) | ρ j v = 0}).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext j; simp
  have hsum : hammingNorm (scatterCodeEncodeOf ρ v) +
      (Finset.univ.filter fun j ↦ ρ j v = 0).card = scatterCodeLen (Nat.card F) := by
    unfold hammingNorm
    simp only [scatterCodeEncodeOf_apply]
    simpa using Finset.card_filter_add_card_filter_not
      (p := fun j ↦ ρ j v ≠ 0) (s := Finset.univ)
  rw [scatterCodeDist_def]
  omega

/-- Injectivity of `scatterCodeEncodeOf ρ` (`thm:scattercode`). -/
theorem scatterCodeEncodeOf_injective {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2)
    (extLines : Fin (scatterCodeLen (Nat.card F)) ≃
      {L : Projectivization.Subspace E (Fin 4 → E) //
        IsExternalLine L (Projectivization.linearSet E (scatteredSubspace F E))})
    {ρ : Fin (scatterCodeLen (Nat.card F)) → (Fin 4 → E) →ₗ[E] K}
    (hker : ∀ j, LinearMap.ker (ρ j) = (extLines j).1.submodule) :
    Function.Injective (scatterCodeEncodeOf ρ) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv0
  have ht : 2 ≤ Nat.card F := Finite.one_lt_card
  have hpos1 : 0 < scatterCodeLen (Nat.card F) := by
    have := two_le_scatterCodeLen ht; omega
  have hpos2 : 0 < scatterCodeDist (Nat.card F) := scatterCodeDist_pos ht
  by_cases hQ : Projectivization.mk E v hv0 ∈ Projectivization.linearSet E (scatteredSubspace F E)
  · have hn := hammingNorm_scatterCodeEncodeOf_of_mem extLines hker hv0 hQ
    rw [hv, hammingNorm_zero] at hn
    omega
  · have hn := hammingNorm_scatterCodeEncodeOf_of_notMem hFE extLines hker hv0 hQ
    rw [hv, hammingNorm_zero] at hn
    omega

/-- Injectivity of the canonical encoding map `scatterCodeEncode` (`thm:scattercode`). -/
theorem scatterCodeEncode_injective {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2) :
    Function.Injective (scatterCodeEncode F E K hFE hEK) :=
  scatterCodeEncodeOf_injective hFE (externalLineEnum F E hFE)
    (ker_scatterCoordMap F E K hFE hEK)

/-- Encoding equivalence `(Fin (2 * Module.finrank E K) → E) ≃ₗ[E] scatterCodeOf ρ`. -/
noncomputable def scatterCodeEncodingOf {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2)
    (extLines : Fin (scatterCodeLen (Nat.card F)) ≃
      {L : Projectivization.Subspace E (Fin 4 → E) //
        IsExternalLine L (Projectivization.linearSet E (scatteredSubspace F E))})
    {ρ : Fin (scatterCodeLen (Nat.card F)) → (Fin 4 → E) →ₗ[E] K}
    (hker : ∀ j, LinearMap.ker (ρ j) = (extLines j).1.submodule) :
    (Fin (2 * Module.finrank E K) → E) ≃ₗ[E] scatterCodeOf ρ :=
  (scatterFin4Equiv E K hEK).symm.trans
    (LinearEquiv.ofInjective (scatterCodeEncodeOf ρ)
      (scatterCodeEncodeOf_injective hFE extLines hker))

/-- Evaluation of `scatterCodeEncodingOf`. -/
@[simp, grind =]
theorem coe_scatterCodeEncodingOf_apply {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2)
    (extLines : Fin (scatterCodeLen (Nat.card F)) ≃
      {L : Projectivization.Subspace E (Fin 4 → E) //
        IsExternalLine L (Projectivization.linearSet E (scatteredSubspace F E))})
    {ρ : Fin (scatterCodeLen (Nat.card F)) → (Fin 4 → E) →ₗ[E] K}
    (hker : ∀ j, LinearMap.ker (ρ j) = (extLines j).1.submodule)
    (v : Fin (2 * Module.finrank E K) → E) :
    (scatterCodeEncodingOf hFE hEK extLines hker v :
        Fin (scatterCodeLen (Nat.card F)) → K) =
      scatterCodeEncodeOf ρ ((scatterFin4Equiv E K hEK).symm v) := by rfl

/-- Canonical encoding equivalence `(Fin (2 * Module.finrank E K) → E) ≃ₗ[E] scatterCode`. -/
noncomputable def scatterCodeEncoding (F E K : Type*) [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2) :
    (Fin (2 * Module.finrank E K) → E) ≃ₗ[E] scatterCode F E K hFE hEK :=
  scatterCodeEncodingOf hFE hEK (externalLineEnum F E hFE) (ker_scatterCoordMap F E K hFE hEK)

/-- Evaluation of `scatterCodeEncoding`. -/
@[simp, grind =]
theorem coe_scatterCodeEncoding_apply (F E K : Type*) [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2)
    (v : Fin (2 * Module.finrank E K) → E) :
    (scatterCodeEncoding F E K hFE hEK v :
        Fin (scatterCodeLen (Nat.card F)) → K) =
      scatterCodeEncode F E K hFE hEK ((scatterFin4Equiv E K hEK).symm v) := by rfl

/-- Two-distance property for `scatterCodeOf ρ`: distinct codewords lie at Hamming distance
`scatterCodeDist (Nat.card F)` or `scatterCodeLen (Nat.card F)`, and both distances are attained
(`thm:scattercode`). -/
theorem scatterCodeOf_two_distance {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E] [DecidableEq K]
    (hFE : Module.finrank F E = 2)
    (extLines : Fin (scatterCodeLen (Nat.card F)) ≃
      {L : Projectivization.Subspace E (Fin 4 → E) //
        IsExternalLine L (Projectivization.linearSet E (scatteredSubspace F E))})
    {ρ : Fin (scatterCodeLen (Nat.card F)) → (Fin 4 → E) →ₗ[E] K}
    (hker : ∀ j, LinearMap.ker (ρ j) = (extLines j).1.submodule) :
    (∀ x ∈ scatterCodeOf ρ, ∀ y ∈ scatterCodeOf ρ, x ≠ y →
      hammingDist x y = scatterCodeDist (Nat.card F) ∨
        hammingDist x y = scatterCodeLen (Nat.card F)) ∧
      (∃ x ∈ scatterCodeOf ρ, ∃ y ∈ scatterCodeOf ρ,
        x ≠ y ∧ hammingDist x y = scatterCodeDist (Nat.card F)) ∧
      (∃ x ∈ scatterCodeOf ρ, ∃ y ∈ scatterCodeOf ρ,
        x ≠ y ∧ hammingDist x y = scatterCodeLen (Nat.card F)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro _ hx _ hy huv
    rw [scatterCodeOf_def, LinearMap.mem_range] at hx hy
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    have hne : u ≠ v := fun h ↦ huv (by subst h; rfl)
    have hsub_ne : u - v ≠ 0 := sub_ne_zero.mpr hne
    rw [hammingDist_comm, hammingDist_eq_hammingNorm_sub_eq, ← map_sub]
    by_cases hmem : Projectivization.mk E (u - v) hsub_ne ∈
        Projectivization.linearSet E (scatteredSubspace F E)
    · exact Or.inr (hammingNorm_scatterCodeEncodeOf_of_mem extLines hker hsub_ne hmem)
    · exact Or.inl (hammingNorm_scatterCodeEncodeOf_of_notMem hFE extLines hker hsub_ne hmem)
  · let v₀ : Fin 4 → E := Pi.single 0 1
    have hv₀ : v₀ ≠ 0 := fun h ↦ one_ne_zero (α := E) (by simpa [v₀] using congrFun h 0)
    have hnot : Projectivization.mk E v₀ hv₀ ∉
        Projectivization.linearSet E (scatteredSubspace F E) :=
      pi_single_zero_notMem_linearSet
    have hnd : hammingDist (scatterCodeEncodeOf ρ v₀) 0 = scatterCodeDist (Nat.card F) := by
      rw [hammingDist_zero_right]
      exact hammingNorm_scatterCodeEncodeOf_of_notMem hFE extLines hker hv₀ hnot
    exact ⟨scatterCodeEncodeOf ρ v₀, mem_scatterCodeOf_iff.mpr ⟨v₀, rfl⟩, 0,
      (scatterCodeOf ρ).zero_mem, fun h ↦ hv₀ (scatterCodeEncodeOf_injective hFE extLines hker
        (h.trans (map_zero _).symm)), hnd⟩
  · let u₀ : Fin 4 → E := scatteredParamMap F E (1, 0)
    have hu₀ : u₀ ≠ 0 := fun h ↦ one_ne_zero (α := E)
      (by simpa [u₀, scatteredParamMap_apply] using congrFun h 0)
    have hmem : Projectivization.mk E u₀ hu₀ ∈
        Projectivization.linearSet E (scatteredSubspace F E) := by
      rw [Projectivization.mk_mem_linearSet_iff]
      refine ⟨1, one_ne_zero, ?_⟩
      rw [one_smul, scatteredSubspace_def]
      exact LinearMap.mem_range_self _ (1, 0)
    have hnd : hammingDist (scatterCodeEncodeOf ρ u₀) 0 = scatterCodeLen (Nat.card F) := by
      rw [hammingDist_zero_right]
      exact hammingNorm_scatterCodeEncodeOf_of_mem extLines hker hu₀ hmem
    exact ⟨scatterCodeEncodeOf ρ u₀, mem_scatterCodeOf_iff.mpr ⟨u₀, rfl⟩, 0,
      (scatterCodeOf ρ).zero_mem, fun h ↦ hu₀ (scatterCodeEncodeOf_injective hFE extLines hker
        (h.trans (map_zero _).symm)), hnd⟩
where
  hammingDist_eq_hammingNorm_sub_eq (x y : Fin (scatterCodeLen (Nat.card F)) → K) :
      hammingDist y x = hammingNorm (x - y) := by
    rw [hammingDist_eq_hammingNorm, sub_eq_neg_add]

/-- Two-distance property for `scatterCode` (`thm:scattercode`). -/
theorem scatterCode_two_distance {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E] [DecidableEq K]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2) :
    (∀ x ∈ scatterCode F E K hFE hEK, ∀ y ∈ scatterCode F E K hFE hEK, x ≠ y →
      hammingDist x y = scatterCodeDist (Nat.card F) ∨
        hammingDist x y = scatterCodeLen (Nat.card F)) ∧
      (∃ x ∈ scatterCode F E K hFE hEK, ∃ y ∈ scatterCode F E K hFE hEK,
        x ≠ y ∧ hammingDist x y = scatterCodeDist (Nat.card F)) ∧
      (∃ x ∈ scatterCode F E K hFE hEK, ∃ y ∈ scatterCode F E K hFE hEK,
        x ≠ y ∧ hammingDist x y = scatterCodeLen (Nat.card F)) :=
  scatterCodeOf_two_distance hFE (externalLineEnum F E hFE) (ker_scatterCoordMap F E K hFE hEK)

/-- `scatterCodeOf ρ` is an additive $(n_t, 2, d_t)_{q^2/q}$-code over `K / E`
(`thm:scattercode`). -/
theorem isAdditiveCode_scatterCodeOf {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E] [Finite K] [DecidableEq K]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2)
    (extLines : Fin (scatterCodeLen (Nat.card F)) ≃
      {L : Projectivization.Subspace E (Fin 4 → E) //
        IsExternalLine L (Projectivization.linearSet E (scatteredSubspace F E))})
    {ρ : Fin (scatterCodeLen (Nat.card F)) → (Fin 4 → E) →ₗ[E] K}
    (hker : ∀ j, LinearMap.ker (ρ j) = (extLines j).1.submodule) :
    IsAdditiveCode E K (scatterCodeLen (Nat.card F)) 2 (scatterCodeDist (Nat.card F))
      (scatterCodeOf ρ) := by
  have ht : 2 ≤ Nat.card F := Finite.one_lt_card
  have hinj := scatterCodeEncodeOf_injective hFE extLines hker
  have hdim : Module.finrank E (scatterCodeOf ρ) = 2 * Module.finrank E K := by
    have heq := LinearEquiv.ofInjective (scatterCodeEncodeOf ρ) hinj
    rw [scatterCodeOf_def, ← heq.finrank_eq, Module.finrank_fin_fun, hEK]
  obtain ⟨hall, ⟨x₀, hx₀, y₀, hy₀, hne₀, hd₀⟩, _⟩ :=
    scatterCodeOf_two_distance hFE extLines hker
  have hnt : (scatterCodeOf ρ : Set (Fin (scatterCodeLen (Nat.card F)) → K)).Nontrivial :=
    ⟨x₀, hx₀, y₀, hy₀, hne₀⟩
  have hlt := scatterCodeDist_lt_scatterCodeLen ht
  have hd_ge : scatterCodeDist (Nat.card F) ≤
      Set.hammingMinDist (scatterCodeOf ρ : Set (Fin (scatterCodeLen (Nat.card F)) → K)) := by
    rw [Set.le_hammingMinDist_iff hnt]
    intro x hx y hy hxy
    rcases hall x hx y hy hxy with h | h <;> omega
  have hd_le : Set.hammingMinDist
      (scatterCodeOf ρ : Set (Fin (scatterCodeLen (Nat.card F)) → K)) ≤
      scatterCodeDist (Nat.card F) :=
    hd₀ ▸ Set.hammingMinDist_le hx₀ hy₀ hne₀
  rw [isAdditiveCode_iff]
  exact ⟨‹Finite E›, ‹Finite K›, by omega, two_le_scatterCodeLen ht, hdim,
    le_antisymm hd_le hd_ge⟩

/-- The canonical code `scatterCode` is an additive $(n_t, 2, d_t)_{q^2/q}$-code over `K / E`
(`thm:scattercode`). -/
theorem isAdditiveCode_scatterCode {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E] [Finite K] [DecidableEq K]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2) :
    IsAdditiveCode E K (scatterCodeLen (Nat.card F)) 2 (scatterCodeDist (Nat.card F))
      (scatterCode F E K hFE hEK) :=
  isAdditiveCode_scatterCodeOf hFE hEK (externalLineEnum F E hFE)
    (ker_scatterCoordMap F E K hFE hEK)

/-- `scatterCodeOf ρ` is faithful when each `ρ j` is surjective (`thm:scattercode`). -/
theorem isFaithfulCode_scatterCodeOf {E K : Type*} [Field E] [Field K] [Algebra E K] {n : ℕ}
    {ρ : Fin n → (Fin 4 → E) →ₗ[E] K} (hsurj : ∀ j, Function.Surjective (ρ j)) :
    IsFaithfulCode (scatterCodeOf ρ) := by
  rw [isFaithfulCode_iff]
  intro j y
  obtain ⟨v, hv⟩ := hsurj j y
  exact ⟨⟨scatterCodeEncodeOf ρ v, mem_scatterCodeOf_iff.mpr ⟨v, rfl⟩⟩, hv⟩

/-- The canonical code `scatterCode` is faithful (`thm:scattercode`). -/
theorem isFaithfulCode_scatterCode {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2) :
    IsFaithfulCode (scatterCode F E K hFE hEK) :=
  isFaithfulCode_scatterCodeOf (surjective_scatterCoordMap F E K hFE hEK)

/-- `scatterCodeOf ρ` is nondegenerate when each `ρ j` is surjective (`thm:scattercode`). -/
theorem isNondegenerateCode_scatterCodeOf {E K : Type*} [Field E] [Field K] [Algebra E K] {n : ℕ}
    {ρ : Fin n → (Fin 4 → E) →ₗ[E] K} (hsurj : ∀ j, Function.Surjective (ρ j)) :
    IsNondegenerateCode (scatterCodeOf ρ) :=
  (isFaithfulCode_scatterCodeOf hsurj).isNondegenerateCode

/-- The canonical code `scatterCode` is nondegenerate (`thm:scattercode`). -/
theorem isNondegenerateCode_scatterCode {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2) :
    IsNondegenerateCode (scatterCode F E K hFE hEK) :=
  (isFaithfulCode_scatterCode hFE hEK).isNondegenerateCode

/-- Every null flat of the dual system of `scatterCodeOf ρ` matches the corresponding external line
`extLines j` transported along `scatterFin4Equiv E K hEK` (`thm:scattercode`). -/
theorem dualSystem_scatterCodeOf {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2)
    (extLines : Fin (scatterCodeLen (Nat.card F)) ≃
      {L : Projectivization.Subspace E (Fin 4 → E) //
        IsExternalLine L (Projectivization.linearSet E (scatteredSubspace F E))})
    {ρ : Fin (scatterCodeLen (Nat.card F)) → (Fin 4 → E) →ₗ[E] K}
    (hker : ∀ j, LinearMap.ker (ρ j) = (extLines j).1.submodule)
    (j : Fin (scatterCodeLen (Nat.card F))) :
    dualSystem (scatterCodeEncodingOf hFE hEK extLines hker) j =
      Projectivization.Subspace.map (scatterFin4Equiv E K hEK).toLinearMap
        (scatterFin4Equiv E K hEK).injective (extLines j).1 := by
  apply Projectivization.Subspace.submodule.injective
  rw [dualSystem_apply, submodule_nullFlat, Projectivization.Subspace.submodule_map]
  ext v
  simp only [LinearMap.mem_ker, coordMap_apply, coe_scatterCodeEncodingOf_apply,
    scatterCodeEncodeOf_apply, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · intro hv
    refine ⟨(scatterFin4Equiv E K hEK).symm v, ?_, (scatterFin4Equiv E K hEK).apply_symm_apply v⟩
    rw [← hker j, LinearMap.mem_ker]
    exact hv
  · rintro ⟨w, hw, rfl⟩
    rw [LinearEquiv.symm_apply_apply, ← LinearMap.mem_ker, hker j]
    exact hw

/-- Every null flat of the dual system of `scatterCode` matches `externalLineEnum F E hFE j`
(`thm:scattercode`). -/
theorem dualSystem_scatterCode {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2)
    (j : Fin (scatterCodeLen (Nat.card F))) :
    dualSystem (scatterCodeEncoding F E K hFE hEK) j =
      Projectivization.Subspace.map (scatterFin4Equiv E K hEK).toLinearMap
        (scatterFin4Equiv E K hEK).injective (externalLineEnum F E hFE j).1 :=
  dualSystem_scatterCodeOf hFE hEK (externalLineEnum F E hFE)
    (ker_scatterCoordMap F E K hFE hEK) j

/-- Polar characterization of the coordinate flats of `scatterCodeOf ρ`: each `coordFlat b ε j`
is the `dotProductBilin`-orthogonal complement of the transported external line `extLines j`. -/
theorem submodule_coordFlat_scatterCodeOf {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2)
    (extLines : Fin (scatterCodeLen (Nat.card F)) ≃
      {L : Projectivization.Subspace E (Fin 4 → E) //
        IsExternalLine L (Projectivization.linearSet E (scatteredSubspace F E))})
    {ρ : Fin (scatterCodeLen (Nat.card F)) → (Fin 4 → E) →ₗ[E] K}
    (hker : ∀ j, LinearMap.ker (ρ j) = (extLines j).1.submodule)
    {m : ℕ} (b : Module.Basis (Fin m) E K) (j : Fin (scatterCodeLen (Nat.card F))) :
    (coordFlat b (scatterCodeEncodingOf hFE hEK extLines hker) j).submodule =
      LinearMap.BilinForm.orthogonal (dotProductBilin E E)
        ((extLines j).1.submodule.map (scatterFin4Equiv E K hEK).toLinearMap) := by
  let ε := scatterCodeEncodingOf hFE hEK extLines hker
  let B : LinearMap.BilinForm E (Fin (2 * Module.finrank E K) → E) := dotProductBilin E E
  have hnd : B.Nondegenerate := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · ext s; simpa [B, dotProduct, Pi.single_apply] using hx (Pi.single s 1)
    · ext s; simpa [B, dotProduct, Pi.single_apply] using hy (Pi.single s 1)
  have hrefl : B.IsRefl := fun x y hxy ↦ by
    change x ⬝ᵥ y = 0 at hxy; change y ⬝ᵥ x = 0; rwa [dotProduct_comm]
  have horth : (nullFlat ε j).submodule = B.orthogonal (coordFlat b ε j).submodule := by
    ext v
    rw [submodule_nullFlat, LinearMap.BilinForm.mem_orthogonal_iff]
    exact mem_ker_coordMap_iff_forall_coordFlat_dotProduct b ε j v
  have hnull : (nullFlat ε j).submodule =
      (extLines j).1.submodule.map (scatterFin4Equiv E K hEK).toLinearMap := by
    have hds := dualSystem_scatterCodeOf hFE hEK extLines hker j
    rw [dualSystem_apply] at hds
    simpa [Projectivization.Subspace.submodule_map] using
      congrArg Projectivization.Subspace.submodule hds
  rw [← hnull, horth]
  exact (LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl (coordFlat b ε j).submodule).symm

/-- Pointwise membership characterization of `fatPoints` for `scatterCodeOf ρ` (`thm:scattercode`).
-/
theorem mem_fatPoints_scatterCodeOf_iff {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2)
    (extLines : Fin (scatterCodeLen (Nat.card F)) ≃
      {L : Projectivization.Subspace E (Fin 4 → E) //
        IsExternalLine L (Projectivization.linearSet E (scatteredSubspace F E))})
    {ρ : Fin (scatterCodeLen (Nat.card F)) → (Fin 4 → E) →ₗ[E] K}
    (hker : ∀ j, LinearMap.ker (ρ j) = (extLines j).1.submodule)
    (P : ℙ E (Fin (2 * Module.finrank E K) → E)) :
    P ∈ fatPoints (dualSystem (scatterCodeEncodingOf hFE hEK extLines hker))
        (scatterCodeDist (Nat.card F)) ↔
      Projectivization.mapEquiv (scatterFin4Equiv E K hEK).symm P ∉
        Projectivization.linearSet E (scatteredSubspace F E) := by
  classical
  let ε := scatterCodeEncodingOf hFE hEK extLines hker
  let e4 := scatterFin4Equiv E K hEK
  have ht : 2 ≤ Nat.card F := Finite.one_lt_card
  have hsub := scatterCodeLen_sub_scatterCodeDist ht
  induction P using Projectivization.ind with | h v hv =>
  have hv' : e4.symm v ≠ 0 := map_zero e4.symm ▸ e4.symm.injective.ne hv
  have hmap : Projectivization.mapEquiv e4.symm (Projectivization.mk E v hv) =
      Projectivization.mk E (e4.symm v) hv' :=
    Projectivization.mapEquiv_mk e4.symm v hv
  have hfold : foldNumber (dualSystem ε) (Projectivization.mk E v hv) =
      ({j : Fin (scatterCodeLen (Nat.card F)) | ρ j (e4.symm v) = 0}).ncard := by
    rw [foldNumber_def]
    congr 1; ext j
    simp only [Set.mem_ofPred_eq, dualSystem_apply,
      ← Projectivization.Subspace.mem_submodule_iff _ hv, submodule_nullFlat, LinearMap.mem_ker,
      coordMap_apply, coe_scatterCodeEncodingOf_apply, scatterCodeEncodeOf_apply, ε, e4]
  rw [mem_fatPoints_iff, hfold, hmap, hsub]
  have hpos : 0 < Nat.card F ^ 3 * (Nat.card F - 1) := by
    have h1 : 1 ≤ Nat.card F ^ 3 := Nat.one_le_pow 3 _ Finite.card_pos
    have h2 : 1 ≤ Nat.card F - 1 := by omega
    positivity
  by_cases hmem : Projectivization.mk E (e4.symm v) hv' ∈
      Projectivization.linearSet E (scatteredSubspace F E)
  · rw [ncard_zero_coord_scatterCodeEncodeOf_of_mem extLines hker hv' hmem]
    simp [hmem, hpos.ne]
  · rw [ncard_zero_coord_scatterCodeEncodeOf_of_notMem hFE extLines hker hv' hmem]
    simp [hmem]

/-- Identification of `fatPoints` for `scatterCodeOf ρ` as the image of
`(linearSet E (scatteredSubspace F E))ᶜ` under
`Projectivization.mapEquiv (scatterFin4Equiv E K hEK)` (`thm:scattercode`). -/
theorem fatPoints_scatterCodeOf {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2)
    (extLines : Fin (scatterCodeLen (Nat.card F)) ≃
      {L : Projectivization.Subspace E (Fin 4 → E) //
        IsExternalLine L (Projectivization.linearSet E (scatteredSubspace F E))})
    {ρ : Fin (scatterCodeLen (Nat.card F)) → (Fin 4 → E) →ₗ[E] K}
    (hker : ∀ j, LinearMap.ker (ρ j) = (extLines j).1.submodule) :
    fatPoints (dualSystem (scatterCodeEncodingOf hFE hEK extLines hker))
        (scatterCodeDist (Nat.card F)) =
      Projectivization.mapEquiv (scatterFin4Equiv E K hEK) ''
        (Projectivization.linearSet E (scatteredSubspace F E))ᶜ := by
  ext P
  rw [mem_fatPoints_scatterCodeOf_iff hFE hEK extLines hker P]
  refine ⟨fun hnot ↦ ⟨Projectivization.mapEquiv (scatterFin4Equiv E K hEK).symm P, hnot, ?_⟩,
    ?_⟩
  · rw [← Projectivization.mapEquiv_symm]
    exact (Projectivization.mapEquiv (scatterFin4Equiv E K hEK)).apply_symm_apply P
  · rintro ⟨Q, hQ, rfl⟩
    rw [← Projectivization.mapEquiv_symm, Equiv.symm_apply_apply]
    exact hQ

/-- Identification of `fatPoints` for the canonical code `scatterCode` (`thm:scattercode`). -/
theorem fatPoints_scatterCode {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2) :
    fatPoints (dualSystem (scatterCodeEncoding F E K hFE hEK))
        (scatterCodeDist (Nat.card F)) =
      Projectivization.mapEquiv (scatterFin4Equiv E K hEK) ''
        (Projectivization.linearSet E (scatteredSubspace F E))ᶜ :=
  fatPoints_scatterCodeOf hFE hEK (externalLineEnum F E hFE) (ker_scatterCoordMap F E K hFE hEK)

/-- Mapping `fatPoints` of `scatterCode` back to `ℙ E (Fin 4 → E)` via
`Projectivization.mapEquiv (scatterFin4Equiv E K hEK).symm` recovers the complement of
`linearSet E (scatteredSubspace F E)` (`thm:scattercode`). -/
theorem mapEquiv_symm_image_fatPoints_scatterCode {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2) :
    Projectivization.mapEquiv (scatterFin4Equiv E K hEK).symm ''
        fatPoints (dualSystem (scatterCodeEncoding F E K hFE hEK))
          (scatterCodeDist (Nat.card F)) =
      (Projectivization.linearSet E (scatteredSubspace F E))ᶜ := by
  rw [fatPoints_scatterCode hFE hEK, Set.image_image]
  ext Q
  simp only [Set.mem_image, ← Projectivization.mapEquiv_symm, Equiv.symm_apply_apply,
    exists_eq_right]

/-- `scatterCodeOf ρ` admits no additive extension over `E` (`thm:scattercode`). -/
theorem not_isAdditivelyExtendable_scatterCodeOf {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E] [Finite K] [DecidableEq K]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2)
    (extLines : Fin (scatterCodeLen (Nat.card F)) ≃
      {L : Projectivization.Subspace E (Fin 4 → E) //
        IsExternalLine L (Projectivization.linearSet E (scatteredSubspace F E))})
    {ρ : Fin (scatterCodeLen (Nat.card F)) → (Fin 4 → E) →ₗ[E] K}
    (hker : ∀ j, LinearMap.ker (ρ j) = (extLines j).1.submodule) :
    ¬ IsAdditivelyExtendable E K (scatterCodeLen (Nat.card F)) 2
        (scatterCodeDist (Nat.card F)) (scatterCodeOf ρ) := by
  intro hext
  let ε := scatterCodeEncodingOf hFE hEK extLines hker
  let hC := isAdditiveCode_scatterCodeOf hFE hEK extLines hker
  obtain ⟨Λ, hdimΛ, hdisj⟩ := (isAdditivelyExtendable_iff_exists_disjoint_flat hC ε).mp hext
  let e4 := scatterFin4Equiv E K hEK
  let L : Projectivization.Subspace E (Fin 4 → E) :=
    Projectivization.Subspace.map e4.symm.toLinearMap e4.symm.injective Λ
  have hLdim : Module.finrank E L.submodule = 2 := by
    rw [Projectivization.Subspace.submodule_map, LinearEquiv.finrank_map_eq, hdimΛ, hEK]
  have hLsub : (L : Set (ℙ E (Fin 4 → E))) ⊆
      Projectivization.linearSet E (scatteredSubspace F E) := by
    intro Q hQL
    rw [SetLike.mem_coe, Projectivization.Subspace.mem_map_iff] at hQL
    rcases hQL with ⟨P, hPΛ, rfl⟩
    by_contra hnot
    have hPfat : P ∈ fatPoints (dualSystem ε) (scatterCodeDist (Nat.card F)) := by
      rw [mem_fatPoints_scatterCodeOf_iff hFE hEK extLines hker P, Projectivization.mapEquiv_apply]
      exact hnot
    exact (Set.disjoint_left.mp hdisj) hPΛ hPfat
  exact not_line_subset_linearSet_scatteredSubspace hFE.ge hLdim hLsub

/-- The canonical code `scatterCode` admits no additive extension over `E` (`thm:scattercode`). -/
theorem not_isAdditivelyExtendable_scatterCode {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E] [Finite K] [DecidableEq K]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2) :
    ¬ IsAdditivelyExtendable E K (scatterCodeLen (Nat.card F)) 2
        (scatterCodeDist (Nat.card F)) (scatterCode F E K hFE hEK) :=
  not_isAdditivelyExtendable_scatterCodeOf hFE hEK (externalLineEnum F E hFE)
    (ker_scatterCoordMap F E K hFE hEK)

/-- `scatterCodeOf ρ` is extendable over `K` (`thm:scattercode`), proved by partitioning
`Fin 4 → E` into the `Fintype.card K` cosets of `scatteredSubspace F E`. -/
theorem isExtendable_scatterCodeOf {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E] [Fintype K] [DecidableEq K]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2)
    (extLines : Fin (scatterCodeLen (Nat.card F)) ≃
      {L : Projectivization.Subspace E (Fin 4 → E) //
        IsExternalLine L (Projectivization.linearSet E (scatteredSubspace F E))})
    {ρ : Fin (scatterCodeLen (Nat.card F)) → (Fin 4 → E) →ₗ[E] K}
    (hker : ∀ j, LinearMap.ker (ρ j) = (extLines j).1.submodule) :
    IsExtendable (Fintype.card K) (scatterCodeLen (Nat.card F)) 2
      (scatterCodeDist (Nat.card F))
      (scatterCodeOf ρ : Set (Fin (scatterCodeLen (Nat.card F)) → K)) := by
  let ε := scatterCodeEncodingOf hFE hEK extLines hker
  have hC := isAdditiveCode_scatterCodeOf hFE hEK extLines hker
  let e4 := scatterFin4Equiv E K hEK
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : Finite ((Fin 4 → E) ⧸ scatteredSubspace F E) := Module.finite_of_finite F
  let _ : Fintype ((Fin 4 → E) ⧸ scatteredSubspace F E) := Fintype.ofFinite _
  have hsum : Module.finrank F ((Fin 4 → E) ⧸ scatteredSubspace F E) +
      Module.finrank F (scatteredSubspace F E) = Module.finrank F (Fin 4 → E) :=
    Submodule.finrank_quotient_add_finrank (scatteredSubspace F E)
  have hdim4 : Module.finrank F (Fin 4 → E) = 8 := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hFE]
  have hdimU : Module.finrank F (scatteredSubspace F E) = 4 := by
    rw [finrank_scatteredSubspace, hFE]
  have hdimQ : Module.finrank F ((Fin 4 → E) ⧸ scatteredSubspace F E) = 4 := by omega
  have hcardQ : Fintype.card ((Fin 4 → E) ⧸ scatteredSubspace F E) = Fintype.card K := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := F) (V := (Fin 4 → E) ⧸ scatteredSubspace F E), hdimQ,
      Module.natCard_eq_pow_finrank (K := E) (V := K), hEK,
      Module.natCard_eq_pow_finrank (K := F) (V := E), hFE, ← pow_mul]
  let eQ : ((Fin 4 → E) ⧸ scatteredSubspace F E) ≃ Fin (Fintype.card K) :=
    Fintype.equivFinOfCardEq hcardQ
  let S : Fin (Fintype.card K) → Set (Fin (2 * Module.finrank E K) → E) :=
    fun i ↦ {v | eQ ((scatteredSubspace F E).mkQ (e4.symm v)) = i}
  refine (isExtendable_iff_exists_transversal_partition hC ε).mpr ⟨S, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro v hvi hvj
    exact hij (hvi.symm.trans hvj)
  · ext v
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S]
    exact ⟨_, rfl⟩
  · intro i
    rw [isTransversal_iff, Set.disjoint_left]
    rintro P ⟨u, hu, w, hw, huw, rfl⟩ hfat
    have hq_eq : (scatteredSubspace F E).mkQ (e4.symm u) =
        (scatteredSubspace F E).mkQ (e4.symm w) := eQ.injective (hu.trans hw.symm)
    have hdiff_mem : e4.symm (u - w) ∈ scatteredSubspace F E := by
      rw [← Submodule.ker_mkQ (scatteredSubspace F E), LinearMap.mem_ker, map_sub,
        map_sub, hq_eq, sub_self]
    have hdiff_ne : e4.symm (u - w) ≠ 0 :=
      map_zero e4.symm ▸ e4.symm.injective.ne huw
    have hP_mem : Projectivization.mapEquiv e4.symm
        (Projectivization.mk E (u - w) huw) ∈
        Projectivization.linearSet E (scatteredSubspace F E) := by
      rw [Projectivization.mapEquiv_mk, Projectivization.mem_linearSet_iff]
      exact ⟨e4.symm (u - w), hdiff_mem, hdiff_ne, rfl⟩
    exact ((mem_fatPoints_scatterCodeOf_iff hFE hEK extLines hker _).mp hfat) hP_mem

/-- The canonical code `scatterCode` is extendable over `K` (`thm:scattercode`). -/
theorem isExtendable_scatterCode {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E] [Fintype K] [DecidableEq K]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2) :
    IsExtendable (Fintype.card K) (scatterCodeLen (Nat.card F)) 2
      (scatterCodeDist (Nat.card F))
      (scatterCode F E K hFE hEK : Set (Fin (scatterCodeLen (Nat.card F)) → K)) :=
  isExtendable_scatterCodeOf hFE hEK (externalLineEnum F E hFE)
    (ker_scatterCoordMap F E K hFE hEK)

end MainTheorem

/-! ### 3. Subfield Extendability, Proper Additivity, and Blocking Geometry -/

section SubfieldAndRemarks

/-- Over the prime-power subfield `F`, restricting scalars of `scatterCodeOf ρ` yields an additive
$(n_t, 2, d_t)_{t^4/t}$-code (`rem:subfield`). -/
theorem isAdditiveCode_scatterCodeOf_restrictScalars {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K]
    [Finite F] [Finite E] [Finite K] [DecidableEq K]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2)
    (extLines : Fin (scatterCodeLen (Nat.card F)) ≃
      {L : Projectivization.Subspace E (Fin 4 → E) //
        IsExternalLine L (Projectivization.linearSet E (scatteredSubspace F E))})
    {ρ : Fin (scatterCodeLen (Nat.card F)) → (Fin 4 → E) →ₗ[E] K}
    (hker : ∀ j, LinearMap.ker (ρ j) = (extLines j).1.submodule) :
    IsAdditiveCode F K (scatterCodeLen (Nat.card F)) 2 (scatterCodeDist (Nat.card F))
      ((scatterCodeOf ρ).restrictScalars F) := by
  have hC := isAdditiveCode_scatterCodeOf hFE hEK extLines hker
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional E K := Module.Finite.of_finite
  have _ : FiniteDimensional E (scatterCodeOf ρ) := Module.Finite.of_finite
  have hdimF : Module.finrank F ((scatterCodeOf ρ).restrictScalars F) =
      2 * Module.finrank F K := by
    have hmul1 : Module.finrank F E * Module.finrank E (scatterCodeOf ρ) =
        Module.finrank F (scatterCodeOf ρ) :=
      Module.finrank_mul_finrank F E (scatterCodeOf ρ)
    have hmul2 : Module.finrank F E * Module.finrank E K = Module.finrank F K :=
      Module.finrank_mul_finrank F E K
    have hCE : Module.finrank E (scatterCodeOf ρ) = 2 * Module.finrank E K := hC.finrank_eq
    change Module.finrank F (scatterCodeOf ρ) = 2 * Module.finrank F K
    rw [← hmul1, ← hmul2, hCE, hFE, hEK]
  rw [isAdditiveCode_iff]
  exact ⟨‹Finite F›, ‹Finite K›, hC.one_le_k, hC.k_le_n, hdimF, hC.hammingMinDist_eq⟩

/-- Over `F`, `(scatterCode F E K hFE hEK).restrictScalars F` is an additive
$(n_t, 2, d_t)_{t^4/t}$-code (`rem:subfield`). -/
theorem isAdditiveCode_scatterCode_restrictScalars {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K]
    [Finite F] [Finite E] [Finite K] [DecidableEq K]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2) :
    IsAdditiveCode F K (scatterCodeLen (Nat.card F)) 2 (scatterCodeDist (Nat.card F))
      ((scatterCode F E K hFE hEK).restrictScalars F) :=
  isAdditiveCode_scatterCodeOf_restrictScalars hFE hEK (externalLineEnum F E hFE)
    (ker_scatterCoordMap F E K hFE hEK)

/-- When restricted to scalars `F`, `scatterCodeOf ρ` admits an $F$-additive extension via the
quotient coordinate `(Fin 4 → E) ⧸ (scatteredSubspace F E) ≃ₗ[F] K` (`rem:subfield`). -/
theorem isAdditivelyExtendable_scatterCodeOf_restrictScalars {F E K : Type*}
    [Field F] [Field E] [Field K] [Algebra F E] [Algebra E K] [Algebra F K]
    [IsScalarTower F E K] [Finite F] [Finite E] [Finite K] [DecidableEq K]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2)
    (extLines : Fin (scatterCodeLen (Nat.card F)) ≃
      {L : Projectivization.Subspace E (Fin 4 → E) //
        IsExternalLine L (Projectivization.linearSet E (scatteredSubspace F E))})
    {ρ : Fin (scatterCodeLen (Nat.card F)) → (Fin 4 → E) →ₗ[E] K}
    (hker : ∀ j, LinearMap.ker (ρ j) = (extLines j).1.submodule) :
    IsAdditivelyExtendable F K (scatterCodeLen (Nat.card F)) 2
      (scatterCodeDist (Nat.card F)) ((scatterCodeOf ρ).restrictScalars F) := by
  classical
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional E K := Module.Finite.of_finite
  have _ : FiniteDimensional F K := Module.Finite.of_finite
  let U := scatteredSubspace F E
  let n := scatterCodeLen (Nat.card F)
  let d := scatterCodeDist (Nat.card F)
  have ht : 2 ≤ Nat.card F := Finite.one_lt_card
  have hsum : Module.finrank F ((Fin 4 → E) ⧸ U) + Module.finrank F U =
      Module.finrank F (Fin 4 → E) := Submodule.finrank_quotient_add_finrank U
  have hdim4 : Module.finrank F (Fin 4 → E) = 8 := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hFE]
  have hdimU : Module.finrank F U = 4 := by rw [finrank_scatteredSubspace, hFE]
  have hdimQ : Module.finrank F ((Fin 4 → E) ⧸ U) = 4 := by omega
  have hdimFK : Module.finrank F K = 4 := by
    rw [← Module.finrank_mul_finrank F E K, hFE, hEK]
  let eQ : ((Fin 4 → E) ⧸ U) ≃ₗ[F] K :=
    (Module.finBasis F ((Fin 4 → E) ⧸ U)).equiv (Module.finBasis F K)
      (finCongr (hdimQ.trans hdimFK.symm))
  let ρLast : (Fin 4 → E) →ₗ[F] K := eQ.toLinearMap.comp U.mkQ
  have hkerLast : LinearMap.ker ρLast = U := by
    ext v; simp [ρLast]
  let enc : (Fin 4 → E) →ₗ[F] (Fin (n + 1) → K) :=
    { toFun := fun v ↦ Fin.snoc (scatterCodeEncodeOf ρ v) (ρLast v)
      map_add' := fun u v ↦ by
        ext i; cases i using Fin.lastCases <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      map_smul' := fun a v ↦ by
        ext i
        cases i using Fin.lastCases with
        | last => simp [Fin.snoc_last]
        | cast j =>
          have hsm : scatterCodeEncodeOf ρ (a • v) = a • scatterCodeEncodeOf ρ v := by
            rw [← algebraMap_smul E a v, ← algebraMap_smul E a (scatterCodeEncodeOf ρ v),
              map_smul]
          simp [Fin.snoc_castSucc, hsm] }
  have henc_inj : Function.Injective enc := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply scatterCodeEncodeOf_injective hFE extLines hker
    ext j
    simpa [enc, Fin.snoc_castSucc] using congrFun hv j.castSucc
  let C' : Submodule F (Fin (n + 1) → K) := LinearMap.range enc
  have hdimC' : Module.finrank F C' = 2 * Module.finrank F K := by
    have heq := LinearEquiv.ofInjective enc henc_inj
    rw [← heq.finrank_eq, hdim4, hdimFK]
  have hntC' : (C' : Set (Fin (n + 1) → K)).Nontrivial :=
    ⟨enc (Pi.single 0 1), LinearMap.mem_range_self _ _, 0, C'.zero_mem, fun h ↦ by
      have h0 := henc_inj (h.trans (map_zero enc).symm)
      exact one_ne_zero (α := E) (by simpa using congrFun h0 0)⟩
  have hd_ge : d + 1 ≤ Set.hammingMinDist (C' : Set (Fin (n + 1) → K)) := by
    rw [Set.le_hammingMinDist_iff hntC']
    rintro _ hu _ hv huv
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hu
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hv
    have hne : u ≠ v := fun h ↦ huv (by subst h; rfl)
    rw [hammingDist_comm, hammingDist_eq_hammingNorm, neg_add_eq_sub, ← map_sub]
    have hsplit : hammingNorm (enc (u - v)) =
        (if ρLast (u - v) ≠ 0 then 1 else 0) +
          hammingNorm (scatterCodeEncodeOf ρ (u - v)) := by
      unfold hammingNorm
      simp only [Finset.card_filter]
      simpa [enc, Fin.snoc_last, Fin.snoc_castSucc] using
        Fin.sum_univ_succAbove
          (fun r : Fin (n + 1) ↦ if enc (u - v) r ≠ 0 then 1 else 0) (Fin.last n)
    rw [hsplit]
    by_cases hu_mem : u - v ∈ U
    · have hP : Projectivization.mk E (u - v) (sub_ne_zero.mpr hne) ∈
          Projectivization.linearSet E (scatteredSubspace F E) :=
        Projectivization.mem_linearSet_iff.mpr ⟨u - v, hu_mem, sub_ne_zero.mpr hne, rfl⟩
      have hnorm := hammingNorm_scatterCodeEncodeOf_of_mem extLines hker
        (sub_ne_zero.mpr hne) hP
      have hlt := scatterCodeDist_lt_scatterCodeLen ht
      dsimp only [d]
      omega
    · have hρLast_ne : ρLast (u - v) ≠ 0 := by
        rw [ne_eq, ← LinearMap.mem_ker, hkerLast]
        exact hu_mem
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (not_not.mp h) hρLast_ne)]
      have hlt := scatterCodeDist_lt_scatterCodeLen ht
      by_cases hP : Projectivization.mk E (u - v) (sub_ne_zero.mpr hne) ∈
          Projectivization.linearSet E (scatteredSubspace F E)
      · have hnorm := hammingNorm_scatterCodeEncodeOf_of_mem extLines hker
          (sub_ne_zero.mpr hne) hP
        dsimp only [d]
        omega
      · have hnorm := hammingNorm_scatterCodeEncodeOf_of_notMem hFE extLines hker
          (sub_ne_zero.mpr hne) hP
        dsimp only [d]
        omega
  have hd_le : Set.hammingMinDist (C' : Set (Fin (n + 1) → K)) ≤ d + 1 := by
    let v₀ : Fin 4 → E := Pi.single 0 1
    have hv₀ : v₀ ≠ 0 := fun h ↦ one_ne_zero (α := E) (by simpa [v₀] using congrFun h 0)
    have hv₀_notU : v₀ ∉ U := by
      intro hm
      have h2 := (mem_scatteredSubspace_iff.mp hm).1
      simp only [v₀, Pi.single_apply, Fin.reduceEq, ↓reduceIte] at h2
      exact one_ne_zero (eq_zero_of_pow_eq_zero h2.symm)
    have hρLast_ne : ρLast v₀ ≠ 0 := by
      rw [ne_eq, ← LinearMap.mem_ker, hkerLast]
      exact hv₀_notU
    have hsplit : hammingNorm (enc v₀) =
        (if ρLast v₀ ≠ 0 then 1 else 0) + hammingNorm (scatterCodeEncodeOf ρ v₀) := by
      unfold hammingNorm
      simp only [Finset.card_filter]
      simpa [enc, Fin.snoc_last, Fin.snoc_castSucc] using
        Fin.sum_univ_succAbove (fun r : Fin (n + 1) ↦ if enc v₀ r ≠ 0 then 1 else 0) (Fin.last n)
    have hnot : Projectivization.mk E v₀ hv₀ ∉
        Projectivization.linearSet E (scatteredSubspace F E) :=
      pi_single_zero_notMem_linearSet
    have hnorm := hammingNorm_scatterCodeEncodeOf_of_notMem hFE extLines hker hv₀ hnot
    have hle : (C' : Set (Fin (n + 1) → K)).hammingMinDist ≤ hammingDist (enc v₀) 0 :=
      Set.hammingMinDist_le (C := (C' : Set (Fin (n + 1) → K)))
        (LinearMap.mem_range_self _ v₀) C'.zero_mem
        (fun h ↦ hv₀ (henc_inj (h.trans (map_zero _).symm)))
    rw [hammingDist_zero_right, hsplit, hnorm,
      ite_eq_left_iff.mpr (fun h ↦ absurd (not_not.mp h) hρLast_ne)] at hle
    dsimp only [d]
    omega
  have hpunc : punctureAtCoord (Fin.last n) (C' : Set (Fin (n + 1) → K)) =
      ((scatterCodeOf ρ).restrictScalars F : Set (Fin n → K)) := by
    ext y
    rw [mem_punctureAtCoord_iff, SetLike.mem_coe, Submodule.restrictScalars_mem,
      scatterCodeOf_def, LinearMap.mem_range]
    constructor
    · rintro ⟨_, hw, hy⟩
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hw
      refine ⟨v, funext fun i ↦ ?_⟩
      simpa [enc, Fin.snoc_castSucc] using hy i
    · rintro ⟨v, rfl⟩
      refine ⟨enc v, LinearMap.mem_range_self _ v, fun i ↦ ?_⟩
      simp [enc, Fin.snoc_castSucc]
  rw [isAdditivelyExtendable_iff]
  refine ⟨C', ?_, isExtensionOf_iff.mpr ⟨Fin.last n, hpunc⟩⟩
  rw [isAdditiveCode_iff]
  exact ⟨‹Finite F›, ‹Finite K›, by omega, Nat.le_succ_of_le (two_le_scatterCodeLen ht), hdimC',
    le_antisymm hd_le hd_ge⟩

/-- When restricted to scalars `F`, `scatterCode` admits an $F$-additive extension (`rem:subfield`).
-/
theorem isAdditivelyExtendable_scatterCode_restrictScalars {F E K : Type*}
    [Field F] [Field E] [Field K] [Algebra F E] [Algebra E K] [Algebra F K]
    [IsScalarTower F E K] [Finite F] [Finite E] [Finite K] [DecidableEq K]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2) :
    IsAdditivelyExtendable F K (scatterCodeLen (Nat.card F)) 2
      (scatterCodeDist (Nat.card F)) ((scatterCode F E K hFE hEK).restrictScalars F) :=
  isAdditivelyExtendable_scatterCodeOf_restrictScalars hFE hEK (externalLineEnum F E hFE)
    (ker_scatterCoordMap F E K hFE hEK)

/-- `scatterCodeOf ρ` is properly additive: it is not semilinearly equivalent to any $K$-linear
code (`rem:properlyadd`). -/
theorem scatterCodeOf_not_semilinearlyEquiv_linear {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2)
    (extLines : Fin (scatterCodeLen (Nat.card F)) ≃
      {L : Projectivization.Subspace E (Fin 4 → E) //
        IsExternalLine L (Projectivization.linearSet E (scatteredSubspace F E))})
    {ρ : Fin (scatterCodeLen (Nat.card F)) → (Fin 4 → E) →ₗ[E] K}
    (hker : ∀ j, LinearMap.ker (ρ j) = (extLines j).1.submodule) :
    ∀ L : Submodule K (Fin (scatterCodeLen (Nat.card F)) → K),
      ¬ AreSemilinearlyEquiv (scatterCodeOf ρ : Set (Fin (scatterCodeLen (Nat.card F)) → K))
          (L : Set (Fin (scatterCodeLen (Nat.card F)) → K)) := by
  classical
  have _ : FiniteDimensional E K := Module.finite_of_finrank_eq_succ hEK
  have _ : Finite K := Module.finite_of_finite E
  let _ : Fintype K := Fintype.ofFinite K
  exact not_semilinearlyEquiv_linear_of_extendable_k_two
    (isAdditiveCode_scatterCodeOf hFE hEK extLines hker)
    (isExtendable_scatterCodeOf hFE hEK extLines hker)
    (not_isAdditivelyExtendable_scatterCodeOf hFE hEK extLines hker)

/-- The canonical code `scatterCode` is properly additive: it is not semilinearly equivalent to
any $K$-linear code (`rem:properlyadd`). -/
theorem scatterCode_not_semilinearlyEquiv_linear {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2) :
    ∀ L : Submodule K (Fin (scatterCodeLen (Nat.card F)) → K),
      ¬ AreSemilinearlyEquiv
          (scatterCode F E K hFE hEK : Set (Fin (scatterCodeLen (Nat.card F)) → K))
          (L : Set (Fin (scatterCodeLen (Nat.card F)) → K)) :=
  scatterCodeOf_not_semilinearlyEquiv_linear hFE hEK (externalLineEnum F E hFE)
    (ker_scatterCoordMap F E K hFE hEK)

/-- Direct Grassmann plane intersection bound: every projective plane `H` of $\mathrm{PG}(3, E)$
meets `linearSet E (scatteredSubspace F E)` in at least `Nat.card F + 1` points. -/
theorem natCard_add_one_le_ncard_plane_inter_linearSet_scatteredSubspace {F E : Type*}
    [Field F] [Field E] [Algebra F E] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) {H : Projectivization.Subspace E (Fin 4 → E)}
    (hH : Module.finrank E H.submodule = 3) :
    Nat.card F + 1 ≤
      ((H : Set (ℙ E (Fin 4 → E))) ∩
        Projectivization.linearSet E (scatteredSubspace F E)).ncard := by
  classical
  have _ : Finite (Fin 4 → E) := Module.finite_of_finite E
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F (Fin 4 → E) := Module.Finite.trans E (Fin 4 → E)
  let W : Submodule F (Fin 4 → E) := (H.submodule.restrictScalars F) ⊓ scatteredSubspace F E
  have hdimH_F : Module.finrank F (H.submodule.restrictScalars F) = 6 := by
    have hmul := Module.finrank_mul_finrank F E H.submodule
    change Module.finrank F E * Module.finrank E H.submodule = Module.finrank F H.submodule at hmul
    change Module.finrank F H.submodule = 6
    rw [hFE, hH] at hmul
    exact hmul.symm
  have hdim4 : Module.finrank F (Fin 4 → E) = 8 := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hFE]
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
    (H.submodule.restrictScalars F) (scatteredSubspace F E)
  have hsup_le : Module.finrank F
      ↥((H.submodule.restrictScalars F) ⊔ scatteredSubspace F E) ≤ 8 :=
    hdim4 ▸ Submodule.finrank_le _
  have hU_F : Module.finrank F (scatteredSubspace F E) = 4 := by
    rw [finrank_scatteredSubspace, hFE]
  have hj_ge : 2 ≤ Module.finrank F W := by
    change Module.finrank F ↥((H.submodule.restrictScalars F) ⊓ scatteredSubspace F E) ≥ 2
    omega
  let _ : Fintype (Projectivization.linearSet E W) := Fintype.ofFinite _
  have hsum := Projectivization.sum_pow_linearSetWeight_sub_one (E := E) W
  have hwt : ∀ P ∈ (Projectivization.linearSet E W).toFinset,
      Projectivization.linearSetWeight E W P = 1 := by
    intro P hP
    rw [Set.mem_toFinset, ← Projectivization.linearSet_inter_subspace H (scatteredSubspace F E)]
      at hP
    rw [Projectivization.linearSetWeight_inter_subspace H (scatteredSubspace F E) hP.1]
    exact linearSetWeight_scatteredSubspace_eq_one hFE.ge hP.2
  have hmul_eq : (Projectivization.linearSet E W).ncard * (Nat.card F - 1) =
      Nat.card F ^ Module.finrank F W - 1 := by
    rwa [Finset.sum_congr rfl fun P hP ↦ by rw [hwt P hP, pow_one],
      Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card' (Projectivization.linearSet E W)]
      at hsum
  have ht : 1 < Nat.card F := Finite.one_lt_card
  have hpow : Nat.card F ^ 2 ≤ Nat.card F ^ Module.finrank F W :=
    Nat.pow_le_pow_right ht.le hj_ge
  have hmul_ge : (Nat.card F + 1) * (Nat.card F - 1) ≤
      (Projectivization.linearSet E W).ncard * (Nat.card F - 1) := by
    rw [hmul_eq]
    have hsq : (Nat.card F + 1) * (Nat.card F - 1) = Nat.card F ^ 2 - 1 := by
      zify [ht.le, Nat.one_le_pow 2 (Nat.card F) Finite.card_pos]; ring
    omega
  rw [Projectivization.linearSet_inter_subspace H (scatteredSubspace F E)]
  exact Nat.le_of_mul_le_mul_right hmul_ge (Nat.sub_pos_of_lt ht)

/-- Blocking-without-planes property for `scatterCode`: `fatPoints` is a $2$-blocking set
(meets every projective line), yet contains no projective plane (`Module.finrank E H.submodule = 3`,
i.e., $m$-flat with $m = 2$). -/
theorem scatterCode_fatPoints_blocking_and_no_plane {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Finite F] [Finite E]
    (hFE : Module.finrank F E = 2) (hEK : Module.finrank E K = 2) :
    Projectivization.IsBlockingSet 2
        (fatPoints (dualSystem (scatterCodeEncoding F E K hFE hEK))
          (scatterCodeDist (Nat.card F))) ∧
      ∀ H : Projectivization.Subspace E (Fin (2 * Module.finrank E K) → E),
        Module.finrank E H.submodule = 3 →
          ¬ (H : Set (ℙ E (Fin (2 * Module.finrank E K) → E))) ⊆
            fatPoints (dualSystem (scatterCodeEncoding F E K hFE hEK))
              (scatterCodeDist (Nat.card F)) := by
  classical
  have _ : FiniteDimensional E K := Module.finite_of_finrank_eq_succ hEK
  have _ : Finite K := Module.finite_of_finite E
  let _ : Fintype K := Fintype.ofFinite K
  let ε := scatterCodeEncoding F E K hFE hEK
  have hC := isAdditiveCode_scatterCode (F := F) (E := E) (K := K) hFE hEK
  have hex := isExtendable_scatterCode (F := F) (E := E) (K := K) hFE hEK
  have hno := not_isAdditivelyExtendable_scatterCode (F := F) (E := E) (K := K) hFE hEK
  refine ⟨?_, ?_⟩
  · rw [Projectivization.isBlockingSet_def]
    intro L hL
    by_contra hnone
    have hdisj : Disjoint (L : Set (ℙ E (Fin (2 * Module.finrank E K) → E)))
        (fatPoints (dualSystem ε) (scatterCodeDist (Nat.card F))) :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hnone)
    exact hno ((isAdditivelyExtendable_iff_exists_disjoint_flat hC ε).mpr
      ⟨L, by omega, hdisj⟩)
  · intro H hH
    exact not_mFlat_subset_fatPoints_of_isExtendable hC ε hex H (by omega)

end SubfieldAndRemarks

/-! ### 4. Concrete Instantiations for $t = 2$ and $t = 3$ (`thm:scattercode`) -/

section ConcreteInstances

private lemma exists_scatterCode_prime_four_of_eq (p : ℕ) [Fact p.Prime] {n d qE qK : ℕ}
    (hn : scatterCodeLen p = n) (hd : scatterCodeDist p = d)
    (hqE : p ^ 2 = qE) (hqK : p ^ 4 = qK) :
    ∃ (E K : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E)
      (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (_ : Algebra E K) (C : Submodule E (Fin n → K)),
      Fintype.card E = qE ∧ Fintype.card K = qK ∧
      IsAdditiveCode E K n 2 d C ∧
      IsNondegenerateCode C ∧
      IsFaithfulCode C ∧
      IsExtendable qK n 2 d (C : Set (Fin n → K)) ∧
      ¬ IsAdditivelyExtendable E K n 2 d C ∧
      (∀ L : Submodule K (Fin n → K),
        ¬ AreSemilinearlyEquiv (C : Set (Fin n → K)) (L : Set (Fin n → K))) := by
  classical
  let K := GaloisField p 4
  let E_sub : IntermediateField (ZMod p) K := IntermediateField.frobeniusPow (ZMod p) K 2
  let E := ↥E_sub
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype K := Fintype.ofFinite K
  have hFE : Module.finrank (ZMod p) E = 2 := by
    have h4 : Module.finrank (ZMod p) K = 4 := GaloisField.finrank p (by norm_num)
    exact IntermediateField.finrank_frobeniusPow_of_dvd (K := ZMod p) (L := K)
      (by rw [h4]; norm_num)
  have hEK : Module.finrank E K = 2 := by
    have hmul := Module.finrank_mul_finrank (ZMod p) E K
    have h4 : Module.finrank (ZMod p) K = 4 := GaloisField.finrank p (by norm_num)
    rw [hFE, h4] at hmul
    omega
  have hcardF : Nat.card (ZMod p) = p := Nat.card_zmod p
  have hn' : scatterCodeLen (Nat.card (ZMod p)) = n := by rw [hcardF, hn]
  have hd' : scatterCodeDist (Nat.card (ZMod p)) = d := by rw [hcardF, hd]
  have hcardE : Fintype.card E = qE := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p) (V := E),
      hcardF, hFE, hqE]
  have hcardK : Fintype.card K = qK := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (GaloisField p 4) = qK
    rw [GaloisField.card p 4 (by norm_num), hqK]
  subst hn'; subst hd'
  refine ⟨E, K, inferInstance, ‹Fintype E›, Classical.decEq E, inferInstance, ‹Fintype K›,
    Classical.decEq K, inferInstance, scatterCode (ZMod p) E K hFE hEK, hcardE, hcardK, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact isAdditiveCode_scatterCode hFE hEK
  · exact isNondegenerateCode_scatterCode hFE hEK
  · exact isFaithfulCode_scatterCode hFE hEK
  · rw [← hcardK]
    exact isExtendable_scatterCode hFE hEK
  · exact not_isAdditivelyExtendable_scatterCode hFE hEK
  · exact scatterCode_not_semilinearlyEquiv_linear hFE hEK

/-- For every prime $p$, the scattered code construction yields an extendable, faithful,
nondegenerate, properly additive $(n_p, 2, d_p)_{p^4/p^2}$-code admitting no additive extension. -/
theorem exists_extendable_not_additivelyExtendable_prime_four (p : ℕ) [Fact p.Prime] :
    ∃ (E K : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E)
      (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (_ : Algebra E K) (C : Submodule E (Fin (scatterCodeLen p) → K)),
      Fintype.card E = p ^ 2 ∧ Fintype.card K = p ^ 4 ∧
      IsAdditiveCode E K (scatterCodeLen p) 2 (scatterCodeDist p) C ∧
      IsNondegenerateCode C ∧
      IsFaithfulCode C ∧
      IsExtendable (p ^ 4) (scatterCodeLen p) 2 (scatterCodeDist p)
        (C : Set (Fin (scatterCodeLen p) → K)) ∧
      ¬ IsAdditivelyExtendable E K (scatterCodeLen p) 2 (scatterCodeDist p) C ∧
      (∀ L : Submodule K (Fin (scatterCodeLen p) → K),
        ¬ AreSemilinearlyEquiv (C : Set (Fin (scatterCodeLen p) → K))
          (L : Set (Fin (scatterCodeLen p) → K))) :=
  exists_scatterCode_prime_four_of_eq p rfl rfl rfl rfl

/-- Explicit $(112, 2, 104)_{16/4}$-code ($t = 2$, $q = 4$) that is extendable over
$\mathrm{GF}(16)$ and properly additive, yet admits no $\mathrm{GF}(4)$-additive extension
(`thm:scattercode`). -/
theorem exists_extendable_not_additivelyExtendable_112_16_4 :
    ∃ (E K : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E)
      (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (_ : Algebra E K) (C : Submodule E (Fin 112 → K)),
      Fintype.card E = 4 ∧ Fintype.card K = 16 ∧
      IsAdditiveCode E K 112 2 104 C ∧
      IsNondegenerateCode C ∧
      IsFaithfulCode C ∧
      IsExtendable 16 112 2 104 (C : Set (Fin 112 → K)) ∧
      ¬ IsAdditivelyExtendable E K 112 2 104 C ∧
      (∀ L : Submodule K (Fin 112 → K),
        ¬ AreSemilinearlyEquiv (C : Set (Fin 112 → K)) (L : Set (Fin 112 → K))) :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exists_scatterCode_prime_four_of_eq 2
    (by norm_num [scatterCodeLen_def]) (by norm_num [scatterCodeDist_def, scatterCodeLen_def])
    (by norm_num) (by norm_num)

/-- Explicit $(4212, 2, 4158)_{81/9}$-code ($t = 3$, $q = 9$) that is extendable over
$\mathrm{GF}(81)$ and properly additive, yet admits no $\mathrm{GF}(9)$-additive extension
(`thm:scattercode`). -/
theorem exists_extendable_not_additivelyExtendable_4212_81_9 :
    ∃ (E K : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E)
      (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (_ : Algebra E K) (C : Submodule E (Fin 4212 → K)),
      Fintype.card E = 9 ∧ Fintype.card K = 81 ∧
      IsAdditiveCode E K 4212 2 4158 C ∧
      IsNondegenerateCode C ∧
      IsFaithfulCode C ∧
      IsExtendable 81 4212 2 4158 (C : Set (Fin 4212 → K)) ∧
      ¬ IsAdditivelyExtendable E K 4212 2 4158 C ∧
      (∀ L : Submodule K (Fin 4212 → K),
        ¬ AreSemilinearlyEquiv (C : Set (Fin 4212 → K)) (L : Set (Fin 4212 → K))) :=
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exists_scatterCode_prime_four_of_eq 3
    (by norm_num [scatterCodeLen_def]) (by norm_num [scatterCodeDist_def, scatterCodeLen_def])
    (by norm_num) (by norm_num)

end ConcreteInstances

end Papers.arxiv_2607_22297
