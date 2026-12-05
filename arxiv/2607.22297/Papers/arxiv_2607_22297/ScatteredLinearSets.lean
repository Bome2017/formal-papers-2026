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

public import PaperLib.LinearAlgebra.LinearSet.Basic
public import PaperLib.LinearAlgebra.LinearSet.BlockingSet
public import PaperLib.LinearAlgebra.LinearSet.Evasive
public import PaperLib.LinearAlgebra.Projectivization.Subspace

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Scattered Linear Sets of Pseudoregulus Type (Section 6.1)

Formalization of Section 6.1 ("Scattered Linear Sets: Counterexamples for Non-Prime $q$", through
Lemma `lem:secants`) of Alderson (`arXiv:2607.22297v1`), under standard Lean axioms:
`eq:defU` (`scatteredParamMap`, `scatteredSubspace`, `scatteredParamEquiv`), `lem:scattered`
(`span_scatteredSubspace_eq_top`, `isHScattered_one_scatteredSubspace`,
`affineDirectionSet_scatteredSubspace`, `ncard_linearSet_scatteredSubspace`), `prop:linefree` and
`e = 1` (`not_line_subset_linearSet_scatteredSubspace`,
`linearSet_scatteredSubspace_eq_line_of_finrank_eq_one`), and `lem:secants` (`IsExternalLine`,
`IsSecantLine`, `isSecantLine_iff_two_le_ncard`, `line_trichotomy`,
`ncard_inter_line_scatteredSubspace_mem`, `secantLineEquivRankTwoSubspace`,
`ncard_secantLine_scatteredSubspace`, `existsUnique_secantLine_of_notMem`,
`ncard_tangentLine_mem_of_notMem`, `ncard_externalLine_mem_of_notMem`,
`ncard_externalLine_scatteredSubspace`).
-/

public section

namespace Papers.arxiv_2607_22297

open scoped LinearAlgebra.Projectivization
open Projectivization (linearSet linearSetWeight linePencil joinLine IsHScattered
  IsTangentLineTo affineDirectionSet)

/-! ### 1. Construction of $U$ (`eq:defU`) and Basic Linear-Algebra API -/

/-- The `F`-linear parametrization `(E × E) →ₗ[F] (Fin 4 → E)` sending `(x, y)` to
`![x, y, x ^ Nat.card F, y ^ Nat.card F]`. -/
noncomputable def scatteredParamMap (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite F] :
    (E × E) →ₗ[F] (Fin 4 → E) where
  toFun p := ![p.1, p.2, p.1 ^ Nat.card F, p.2 ^ Nat.card F]
  map_add' p₁ p₂ := by
    let _ := Fintype.ofFinite F
    ext i; fin_cases i <;> simp <;>
      simp only [← FiniteField.frobeniusAlgHom_apply F E, map_add]
  map_smul' c p := by
    let _ := Fintype.ofFinite F
    ext i; fin_cases i <;> simp <;>
      simp only [← FiniteField.frobeniusAlgHom_apply F E, map_smul]

/-- Definitional unfolding of `scatteredParamMap`. -/
theorem scatteredParamMap_def (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite F] :
    ⇑(scatteredParamMap F E) = fun p : E × E ↦
      ![p.1, p.2, p.1 ^ Nat.card F, p.2 ^ Nat.card F] := by rfl

/-- Evaluation of `scatteredParamMap`. -/
@[simp, grind =]
theorem scatteredParamMap_apply (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite F]
    (p : E × E) : scatteredParamMap F E p =
      ![p.1, p.2, p.1 ^ Nat.card F, p.2 ^ Nat.card F] := by rfl

/-- Injectivity of `scatteredParamMap F E`. -/
theorem scatteredParamMap_injective (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite F] :
    Function.Injective (scatteredParamMap F E) := fun _ _ h ↦
  Prod.ext (by simpa using congrFun h 0) (by simpa using congrFun h 1)

/-- The classical scattered $F$-subspace `U = {(x, y, x^{q₀}, y^{q₀}) : x, y ∈ E}` of `Fin 4 → E`
(`eq:defU`), where `q₀ = Nat.card F`. -/
noncomputable def scatteredSubspace (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite F] :
    Submodule F (Fin 4 → E) := LinearMap.range (scatteredParamMap F E)

/-- Definitional unfolding of `scatteredSubspace`. -/
theorem scatteredSubspace_def (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite F] :
    scatteredSubspace F E = LinearMap.range (scatteredParamMap F E) := by rfl

/-- Membership criterion for `scatteredSubspace F E`. -/
@[simp, grind =]
theorem mem_scatteredSubspace_iff {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite F]
    {v : Fin 4 → E} :
    v ∈ scatteredSubspace F E ↔ v 2 = v 0 ^ Nat.card F ∧ v 3 = v 1 ^ Nat.card F := by
  rw [scatteredSubspace_def, LinearMap.mem_range]
  refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ by simp, fun ⟨h2, h3⟩ ↦ ⟨(v 0, v 1), ?_⟩⟩
  ext i; fin_cases i <;> simp [h2, h3]

/-- Canonical `F`-linear isomorphism between `E × E` and `scatteredSubspace F E`. -/
noncomputable def scatteredParamEquiv (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Finite F] : (E × E) ≃ₗ[F] scatteredSubspace F E where
  toFun p := ⟨scatteredParamMap F E p, LinearMap.mem_range_self _ p⟩
  invFun v := (v.1 0, v.1 1)
  left_inv _ := by simp
  right_inv v := Subtype.ext <| by
    obtain ⟨h2, h3⟩ := mem_scatteredSubspace_iff.mp v.2; ext i; fin_cases i <;> simp [h2, h3]
  map_add' p₁ p₂ := Subtype.ext (map_add (scatteredParamMap F E) p₁ p₂)
  map_smul' c p := Subtype.ext (map_smul (scatteredParamMap F E) c p)

/-- Definitional characterization of `scatteredParamEquiv` via `scatteredParamMap`. -/
theorem scatteredParamEquiv_def (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite F] :
    (scatteredSubspace F E).subtype.comp (scatteredParamEquiv F E).toLinearMap =
      scatteredParamMap F E := LinearMap.ext fun _ ↦ by rfl

/-- Underlying vector value of `scatteredParamEquiv F E p`. -/
@[simp, grind =]
theorem coe_scatteredParamEquiv_apply {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite F]
    (p : E × E) : (scatteredParamEquiv F E p : Fin 4 → E) = scatteredParamMap F E p := by rfl

/-- Evaluation of `(scatteredParamEquiv F E).symm`. -/
@[simp, grind =]
theorem scatteredParamEquiv_symm_apply {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite F]
    (v : scatteredSubspace F E) : (scatteredParamEquiv F E).symm v = (v.1 0, v.1 1) := by rfl

/-- The `F`-dimension of `scatteredSubspace F E` equals `2 * Module.finrank F E`. -/
theorem finrank_scatteredSubspace (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite F]
    [Finite E] : Module.finrank F (scatteredSubspace F E) = 2 * Module.finrank F E := by
  have _ : Module.Finite F E := Module.Finite.of_finite
  rw [← (scatteredParamEquiv F E).finrank_eq, Module.finrank_prod, two_mul]

/-- The cardinality of `scatteredSubspace F E` equals `Nat.card E ^ 2`. -/
theorem natCard_scatteredSubspace (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite F] :
    Nat.card (scatteredSubspace F E) = Nat.card E ^ 2 := by
  rw [← Nat.card_congr (scatteredParamEquiv F E).toEquiv, Nat.card_prod, sq]

/-! ### 2. Lemma `lem:scattered`: Spanning, 1-Scatteredness, Directions, and Size -/

private lemma exists_notMem_range_algebraMap {F E : Type*} [Field F] [Field E] [Algebra F E]
    (hEF : 2 ≤ Module.finrank F E) : ∃ ω : E, ω ∉ Set.range (algebraMap F E) := by
  by_contra hall; push Not at hall
  have hdim := (LinearEquiv.ofBijective (Algebra.linearMap F E)
    ⟨(algebraMap F E).injective, hall⟩).finrank_eq
  rw [Module.finrank_self] at hdim; omega

private lemma mem_range_algebraMap_of_smul_mem_scatteredSubspace {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite F] {u : Fin 4 → E} (hu : u ∈ scatteredSubspace F E) (hu0 : u ≠ 0)
    {c : E} (hcu : c • u ∈ scatteredSubspace F E) : c ∈ Set.range (algebraMap F E) := by
  obtain ⟨hu2, hu3⟩ := mem_scatteredSubspace_iff.mp hu
  obtain ⟨hcu2, hcu3⟩ := mem_scatteredSubspace_iff.mp hcu
  have hc {a b : E} (ha : a ≠ 0) (hb : b = a ^ Nat.card F) (h : (c * a) ^ Nat.card F = c * b) :
      c ^ Nat.card F = c := by rw [mul_pow, hb] at h; exact mul_right_cancel₀ (pow_ne_zero _ ha) h
  refine (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap c).mp ?_
  by_cases h0 : u 0 ≠ 0
  · exact hc h0 hu2 (by simpa [Pi.smul_apply, smul_eq_mul] using hcu2.symm)
  · have h1 : u 1 ≠ 0 := fun h1z ↦ hu0 (by
      ext i; fin_cases i <;>
        simp [not_ne_iff.mp h0, h1z, hu2, hu3, zero_pow Finite.card_pos.ne'])
    exact hc h1 hu3 (by simpa [Pi.smul_apply, smul_eq_mul] using hcu3.symm)

/-- When `2 ≤ Module.finrank F E`, `scatteredSubspace F E` spans `Fin 4 → E` over `E`
(`lem:scattered`). -/
theorem span_scatteredSubspace_eq_top {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite F]
    (hEF : 2 ≤ Module.finrank F E) :
    Submodule.span E (scatteredSubspace F E : Set (Fin 4 → E)) = ⊤ := by
  obtain ⟨ω, hω⟩ := exists_notMem_range_algebraMap hEF
  have hdiff : ω ^ Nat.card F - ω ≠ 0 := sub_ne_zero.mpr (TauCeti.FiniteField.pow_natCard_ne hω)
  have hq0 : Nat.card F ≠ 0 := Nat.ne_of_gt Finite.card_pos
  let S := Submodule.span E (scatteredSubspace F E : Set (Fin 4 → E))
  have hU (x y : E) : scatteredParamMap F E (x, y) ∈ S := Submodule.subset_span ⟨(x, y), rfl⟩
  have h_pair (u v : E × E) (j k : Fin 4)
      (h1 : (ω ^ Nat.card F - ω)⁻¹ • (scatteredParamMap F E u - ω • scatteredParamMap F E v) =
        Pi.single k 1)
      (h2 : scatteredParamMap F E v - Pi.single k 1 = Pi.single j 1) :
      Pi.single j (1 : E) ∈ S ∧ Pi.single k (1 : E) ∈ S := by
    have hk : Pi.single k (1 : E) ∈ S :=
      h1 ▸ S.smul_mem _ (S.sub_mem (hU u.1 u.2) (S.smul_mem ω (hU v.1 v.2)))
    exact ⟨h2 ▸ S.sub_mem (hU v.1 v.2) hk, hk⟩
  obtain ⟨he0, he2⟩ := h_pair (ω, 0) (1, 0) 0 2
    (by ext i; fin_cases i <;> simp [hdiff, hq0]) (by ext i; fin_cases i <;> simp [hq0])
  obtain ⟨he1, he3⟩ := h_pair (0, ω) (0, 1) 1 3
    (by ext i; fin_cases i <;> simp [hdiff, hq0]) (by ext i; fin_cases i <;> simp [hq0])
  rw [eq_top_iff]; intro v _
  rw [show v = ∑ i : Fin 4, v i • Pi.single i (1 : E) by
    ext j; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]]
  refine Submodule.sum_mem S fun i _ ↦ S.smul_mem (v i) ?_; fin_cases i <;> assumption

/-- When `2 ≤ Module.finrank F E`, `scatteredSubspace F E` is `1`-scattered over `E`
(`lem:scattered`). -/
theorem isHScattered_one_scatteredSubspace {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite F] (hEF : 2 ≤ Module.finrank F E) : IsHScattered E 1 (scatteredSubspace F E) := by
  rw [Projectivization.isHScattered_iff]
  refine ⟨span_scatteredSubspace_eq_top hEF, fun W _ hW ↦ ?_⟩
  by_cases hI : (W.restrictScalars F) ⊓ scatteredSubspace F E = ⊥
  · rw [hI]; exact ⟨inferInstance, by simp⟩
  · obtain ⟨u, huI, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have hEW : E ∙ u = W := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huI.1))
      (by rw [finrank_span_singleton hu0, hW])
    have hIF : (W.restrictScalars F) ⊓ scatteredSubspace F E = F ∙ u := by
      refine le_antisymm (fun x hxI ↦ ?_)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huI))
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hEW ▸ hxI.1)
      obtain ⟨a, rfl⟩ := mem_range_algebraMap_of_smul_mem_scatteredSubspace huI.2 hu0 hxI.2
      exact algebraMap_smul E a u ▸ Submodule.smul_mem _ a (Submodule.mem_span_singleton_self u)
    rw [hIF]; exact ⟨Module.Finite.span_of_finite F (Set.finite_singleton u),
      (finrank_span_singleton hu0).le⟩

/-- Every point of `linearSet E (scatteredSubspace F E)` has weight `1`. -/
theorem linearSetWeight_scatteredSubspace_eq_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite F] [Finite E] (hEF : 2 ≤ Module.finrank F E) {P : ℙ E (Fin 4 → E)}
    (hP : P ∈ linearSet E (scatteredSubspace F E)) :
    linearSetWeight E (scatteredSubspace F E) P = 1 := by
  have _ : Module.Finite F E := .of_finite
  have _ : Module.Finite F (scatteredSubspace F E) := .of_finite
  exact (Projectivization.isHScattered_one_iff_linearSetWeight_eq_one.mp
    (isHScattered_one_scatteredSubspace hEF)).2 P hP

/-- The affine direction set of `scatteredSubspace F E` equals its linear set
(`lem:scattered`). -/
theorem affineDirectionSet_scatteredSubspace (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Finite F] :
    affineDirectionSet E (scatteredSubspace F E : Set (Fin 4 → E)) =
      linearSet E (scatteredSubspace F E) :=
  Projectivization.affineDirectionSet_eq_linearSet (scatteredSubspace F E)

private lemma ncard_linearSet_mul_sub_one_of_weight_one {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] (W : Submodule F (Fin 4 → E))
    (hwt : ∀ P ∈ linearSet E W, linearSetWeight E W P = 1) :
    (linearSet E W).ncard * (Nat.card F - 1) = Nat.card F ^ Module.finrank F W - 1 := by
  classical
  have _ : Finite (Fin 4 → E) := Module.finite_of_finite E
  have _ : Fintype (linearSet E W) := Fintype.ofFinite _
  have hsum := Projectivization.sum_pow_linearSetWeight_sub_one (E := E) W
  rwa [Finset.sum_congr rfl fun P hP ↦ by rw [hwt P (Set.mem_toFinset.mp hP), pow_one],
    Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card' (linearSet E W)] at hsum

/-- Fraction-free cardinality identity for `linearSet E (scatteredSubspace F E)`
(`lem:scattered`). -/
theorem mul_ncard_linearSet_scatteredSubspace {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite F] [Finite E] (hEF : 2 ≤ Module.finrank F E) :
    (linearSet E (scatteredSubspace F E)).ncard * (Nat.card F - 1) = Nat.card E ^ 2 - 1 := by
  rw [ncard_linearSet_mul_sub_one_of_weight_one _
    (fun _ ↦ linearSetWeight_scatteredSubspace_eq_one hEF), finrank_scatteredSubspace,
    mul_comm 2, pow_mul, ← Module.natCard_eq_pow_finrank (K := F) (V := E)]

/-- Cardinality of `linearSet E (scatteredSubspace F E)` (`lem:scattered`). -/
theorem ncard_linearSet_scatteredSubspace {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite F] [Finite E] (hEF : 2 ≤ Module.finrank F E) :
    (linearSet E (scatteredSubspace F E)).ncard = (Nat.card E ^ 2 - 1) / (Nat.card F - 1) :=
  Nat.eq_div_of_mul_eq_left (Nat.sub_ne_zero_of_lt (Finite.one_lt_card (α := F)))
    (mul_ncard_linearSet_scatteredSubspace hEF)

/-! ### 3. Proposition `prop:linefree` and the $e = 1$ Remark -/

section LineFreeAndRemark

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite F] [Finite E]

private lemma ncard_inter_subspace_mul_sub_one (hEF : 2 ≤ Module.finrank F E)
    (L : Projectivization.Subspace E (Fin 4 → E)) :
    ((L : Set (ℙ E (Fin 4 → E))) ∩ linearSet E (scatteredSubspace F E)).ncard * (Nat.card F - 1) =
      Nat.card F ^ Module.finrank F
        ↥((L.submodule.restrictScalars F) ⊓ scatteredSubspace F E) - 1 := by
  rw [Projectivization.linearSet_inter_subspace L (scatteredSubspace F E)]
  refine ncard_linearSet_mul_sub_one_of_weight_one _ fun P hP ↦ ?_
  rw [← Projectivization.linearSet_inter_subspace L (scatteredSubspace F E)] at hP
  rw [Projectivization.linearSetWeight_inter_subspace L (scatteredSubspace F E) hP.1,
    linearSetWeight_scatteredSubspace_eq_one hEF hP.2]

/-- For `2 ≤ Module.finrank F E`, no projective line of `ℙ E (Fin 4 → E)` is contained in
`linearSet E (scatteredSubspace F E)` (`prop:linefree`). -/
theorem not_line_subset_linearSet_scatteredSubspace (hEF : 2 ≤ Module.finrank F E)
    {L : Projectivization.Subspace E (Fin 4 → E)} (hL : Module.finrank E L.submodule = 2) :
    ¬ (L : Set (ℙ E (Fin 4 → E))) ⊆ linearSet E (scatteredSubspace F E) := by
  intro hsub; have _ : Finite (Fin 4 → E) := Module.finite_of_finite E
  have hsum := ncard_inter_subspace_mul_sub_one hEF L
  rw [Set.inter_eq_left.mpr hsub, Projectivization.ncard_subspace_eq_qSum, hL,
    Projectivization.qSum_succ, Projectivization.qSum_one, pow_one, add_comm,
    Module.natCard_eq_pow_finrank (K := F) (V := E)] at hsum
  set q₀ := Nat.card F; set e := Module.finrank F E; have hq₀ : 1 < q₀ := Finite.one_lt_card
  set j := Module.finrank F ↥((L.submodule.restrictScalars F) ⊓ scatteredSubspace F E)
  have hpe_lt := Nat.pow_lt_pow_right hq₀ (Nat.sub_lt (by omega : 0 < e) zero_lt_one)
  have heq : q₀ ^ j = q₀ * (q₀ ^ e - q₀ ^ (e - 1) + 1) := by
    have hsp : (q₀ : ℤ) ^ e = q₀ * q₀ ^ (e - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    zify [Nat.one_le_pow j q₀ Finite.card_pos, hq₀.le, hpe_lt.le] at hsum ⊢; linarith
  set m := q₀ ^ e - q₀ ^ (e - 1) + 1
  obtain ⟨r, hr⟩ := Nat.dvd_sub (dvd_pow_self q₀ (by omega : e ≠ 0))
    (dvd_pow_self q₀ (by omega : e - 1 ≠ 0))
  have hcop : Nat.Coprime m q₀ := by rw [show m = q₀ * r + 1 by omega]; simp [Nat.coprime_comm]
  have hdvd := Nat.dvd_gcd dvd_rfl (show m ∣ q₀ ^ j from ⟨q₀, by rw [heq, mul_comm]⟩)
  rw [(hcop.pow_right j).gcd_eq_one] at hdvd; exact absurd (Nat.dvd_one.mp hdvd) (by omega)

/-- Corollary of `prop:linefree`: for `2 ≤ Module.finrank F E`, the affine direction set of
`scatteredSubspace F E` contains no projective line of `ℙ E (Fin 4 → E)`. -/
theorem not_line_subset_affineDirectionSet_scatteredSubspace (hEF : 2 ≤ Module.finrank F E)
    {L : Projectivization.Subspace E (Fin 4 → E)} (hL : Module.finrank E L.submodule = 2) :
    ¬ (L : Set (ℙ E (Fin 4 → E))) ⊆
      affineDirectionSet E (scatteredSubspace F E : Set (Fin 4 → E)) :=
  affineDirectionSet_scatteredSubspace F E ▸
    not_line_subset_linearSet_scatteredSubspace hEF hL

/-- When `Module.finrank F E = 1` (`e = 1`), `scatteredSubspace F E` is closed under
`E`-scalar multiplication. -/
theorem smul_mem_scatteredSubspace_of_finrank_eq_one (he : Module.finrank F E = 1) (c : E)
    {u : Fin 4 → E} (hu : u ∈ scatteredSubspace F E) : c • u ∈ scatteredSubspace F E := by
  have _ : Module.Finite F E := Module.Finite.of_finite
  have htop : LinearMap.range (Algebra.linearMap F E) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [LinearMap.finrank_range_of_inj (algebraMap F E).injective, Module.finrank_self, he])
  obtain ⟨a, ha⟩ := LinearMap.mem_range.mp (htop ▸ Submodule.mem_top : c ∈ _)
  rw [← ha, Algebra.linearMap_apply, algebraMap_smul]; exact (scatteredSubspace F E).smul_mem a hu

/-- When `Module.finrank F E = 1`, the `E`-span of `scatteredSubspace F E` has `E`-dimension
`2`. -/
theorem finrank_span_scatteredSubspace_of_finrank_eq_one (he : Module.finrank F E = 1) :
    Module.finrank E (Submodule.span E (scatteredSubspace F E : Set (Fin 4 → E))) = 2 := by
  have _ : Module.Finite F E := Module.Finite.of_finite
  let U_E : Submodule E (Fin 4 → E) :=
    { carrier := scatteredSubspace F E, add_mem' := (scatteredSubspace F E).add_mem',
      zero_mem' := (scatteredSubspace F E).zero_mem',
      smul_mem' := fun c _ hx ↦ smul_mem_scatteredSubspace_of_finrank_eq_one he c hx }
  have hspan : Submodule.span E (scatteredSubspace F E : Set (Fin 4 → E)) = U_E :=
    le_antisymm (Submodule.span_le.mpr fun _ hx ↦ hx) Submodule.subset_span
  have hmul := Module.finrank_mul_finrank F E U_E
  rw [he, one_mul] at hmul; rw [hspan]; exact hmul.trans
    (by change Module.finrank F (scatteredSubspace F E) = 2; simp [finrank_scatteredSubspace, he])

/-- Remark for `e = 1`: when `Module.finrank F E = 1`, `linearSet E (scatteredSubspace F E)`
equals the projective line spanned by `scatteredSubspace F E`. -/
theorem linearSet_scatteredSubspace_eq_line_of_finrank_eq_one (he : Module.finrank F E = 1) :
    ∃ L : Projectivization.Subspace E (Fin 4 → E), Module.finrank E L.submodule = 2 ∧
      linearSet E (scatteredSubspace F E) = (L : Set (ℙ E (Fin 4 → E))) := by
  let L := Projectivization.Subspace.span (linearSet E (scatteredSubspace F E))
  have hLsub : L.submodule = Submodule.span E (scatteredSubspace F E : Set (Fin 4 → E)) := by
    dsimp only [L]
    rw [Projectivization.span_linearSet, Projectivization.Subspace.submodule.apply_symm_apply]
  refine ⟨L, by rw [hLsub, finrank_span_scatteredSubspace_of_finrank_eq_one he], ?_⟩
  ext P; refine ⟨fun hP ↦ Projectivization.Subspace.subset_span _ hP, fun hPL ↦ ?_⟩
  induction P using Projectivization.ind with | h v hv =>
  have hv_span : v ∈ Submodule.span E (scatteredSubspace F E : Set (Fin 4 → E)) := by
    rwa [← hLsub, Projectivization.Subspace.mem_submodule_iff L hv]
  exact ⟨v, Submodule.span_induction (fun _ hx ↦ hx) (scatteredSubspace F E).zero_mem
    (fun _ _ _ _ hx hy ↦ (scatteredSubspace F E).add_mem hx hy)
    (fun c _ _ hx ↦ smul_mem_scatteredSubspace_of_finrank_eq_one he c hx) hv_span, hv, rfl⟩

end LineFreeAndRemark

/-! ### 4. External, Tangent, and Secant Line Predicates -/

section BasicPreds

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A projective line `L` (`Module.finrank K L.submodule = 2`) is *external* to `S` if
`L ∩ S = ∅`. -/
def IsExternalLine (L : Projectivization.Subspace K V) (S : Set (ℙ K V)) : Prop :=
  Module.finrank K L.submodule = 2 ∧ (L : Set (ℙ K V)) ∩ S = ∅

/-- Definitional unfolding of `IsExternalLine`. -/
theorem isExternalLine_def (L : Projectivization.Subspace K V) (S : Set (ℙ K V)) :
    IsExternalLine L S =
      (Module.finrank K L.submodule = 2 ∧ (L : Set (ℙ K V)) ∩ S = ∅) := by rfl

/-- Characterization of `IsExternalLine`. -/
@[simp, grind =]
theorem isExternalLine_iff {L : Projectivization.Subspace K V} {S : Set (ℙ K V)} :
    IsExternalLine L S ↔ Module.finrank K L.submodule = 2 ∧ (L : Set (ℙ K V)) ∩ S = ∅ := by rfl

/-- A projective line `L` (`Module.finrank K L.submodule = 2`) is *secant* to `S` if it contains
at least two distinct points of `S`. -/
def IsSecantLine (L : Projectivization.Subspace K V) (S : Set (ℙ K V)) : Prop :=
  Module.finrank K L.submodule = 2 ∧ ∃ P ∈ L, ∃ Q ∈ L, P ≠ Q ∧ P ∈ S ∧ Q ∈ S

/-- Definitional unfolding of `IsSecantLine`. -/
theorem isSecantLine_def (L : Projectivization.Subspace K V) (S : Set (ℙ K V)) :
    IsSecantLine L S =
      (Module.finrank K L.submodule = 2 ∧ ∃ P ∈ L, ∃ Q ∈ L, P ≠ Q ∧ P ∈ S ∧ Q ∈ S) := by rfl

/-- Characterization of `IsSecantLine`. -/
@[simp, grind =]
theorem isSecantLine_iff {L : Projectivization.Subspace K V} {S : Set (ℙ K V)} :
    IsSecantLine L S ↔
      Module.finrank K L.submodule = 2 ∧ ∃ P ∈ L, ∃ Q ∈ L, P ≠ Q ∧ P ∈ S ∧ Q ∈ S := by rfl

/-- A line `L` is tangent to `S` iff `Module.finrank K L.submodule = 2` and `|(L ∩ S)| = 1`. -/
theorem isTangentLineTo_iff_ncard_eq_one {L : Projectivization.Subspace K V} {S : Set (ℙ K V)} :
    IsTangentLineTo L S ↔
      Module.finrank K L.submodule = 2 ∧ ((L : Set (ℙ K V)) ∩ S).ncard = 1 := by
  rw [Projectivization.isTangentLineTo_iff]; simp_rw [Projectivization.isTangentLineAt_iff]
  exact ⟨fun ⟨p, hL, hp⟩ ↦ ⟨hL, by rw [hp, Set.ncard_singleton]⟩,
    fun ⟨hL, hcard⟩ ↦ let ⟨p, hp⟩ := Set.ncard_eq_one.mp hcard; ⟨p, hL, hp⟩⟩

end BasicPreds

/-- Over a finite field in finite dimensions, `L` is external to `S` iff `|(L ∩ S)| = 0`. -/
theorem isExternalLine_iff_ncard_eq_zero {K V : Type*} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {L : Projectivization.Subspace K V}
    {S : Set (ℙ K V)} :
    IsExternalLine L S ↔
      Module.finrank K L.submodule = 2 ∧ ((L : Set (ℙ K V)) ∩ S).ncard = 0 := by
  have _ : Finite V := Module.finite_of_finite K
  rw [isExternalLine_iff, Set.ncard_eq_zero (Set.toFinite _)]

/-- Over a finite field in finite dimensions, `L` is secant to `S` iff `2 ≤ |(L ∩ S)|`. -/
theorem isSecantLine_iff_two_le_ncard {K V : Type*} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {L : Projectivization.Subspace K V}
    {S : Set (ℙ K V)} :
    IsSecantLine L S ↔
      Module.finrank K L.submodule = 2 ∧ 2 ≤ ((L : Set (ℙ K V)) ∩ S).ncard := by
  have _ : Finite V := Module.finite_of_finite K
  rw [isSecantLine_iff, show (2 ≤ ((L : Set (ℙ K V)) ∩ S).ncard) ↔
      1 < ((L : Set (ℙ K V)) ∩ S).ncard from by omega,
    Set.one_lt_ncard_iff (Set.toFinite _)]
  refine and_congr_right fun _ ↦ ⟨fun ⟨P, hPL, Q, hQL, hne, hPS, hQS⟩ ↦
      ⟨P, Q, ⟨hPL, hPS⟩, ⟨hQL, hQS⟩, hne⟩,
    fun ⟨P, Q, ⟨hPL, hPS⟩, ⟨hQL, hQS⟩, hne⟩ ↦ ⟨P, hPL, Q, hQL, hne, hPS, hQS⟩⟩

/-- Every projective line in finite dimensions over a finite field is external, tangent, or
secant to `S`. -/
theorem line_trichotomy {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {L : Projectivization.Subspace K V}
    (hL : Module.finrank K L.submodule = 2) (S : Set (ℙ K V)) :
    IsExternalLine L S ∨ IsTangentLineTo L S ∨ IsSecantLine L S := by
  rcases Nat.lt_trichotomy ((L : Set (ℙ K V)) ∩ S).ncard 1 with h0 | h1 | h2
  · exact Or.inl (isExternalLine_iff_ncard_eq_zero.mpr ⟨hL, by omega⟩)
  · exact Or.inr (Or.inl (isTangentLineTo_iff_ncard_eq_one.mpr ⟨hL, h1⟩))
  · exact Or.inr (Or.inr (isSecantLine_iff_two_le_ncard.mpr ⟨hL, by omega⟩))

/-! ### 5. Lemma `lem:secants`: Line Classification for $q = t^2$ -/

private lemma finite_subspace_fin4 (E : Type*) [Field E] [Finite E] :
    Finite (Projectivization.Subspace E (Fin 4 → E)) :=
  have _ : Finite (Fin 4 → E) := Module.finite_of_finite E
  Finite.of_injective (SetLike.coe : _ → Set (ℙ E (Fin 4 → E))) SetLike.coe_injective

private lemma ncard_line_of_finrank_eq_two {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (he : Module.finrank F E = 2) {L : Projectivization.Subspace E (Fin 4 → E)}
    (hL : Module.finrank E L.submodule = 2) :
    (L : Set (ℙ E (Fin 4 → E))).ncard = Nat.card F ^ 2 + 1 := by
  rw [Projectivization.ncard_subspace_eq_qSum L, hL, Projectivization.qSum_succ,
    Projectivization.qSum_one, pow_one, add_comm,
    Module.natCard_eq_pow_finrank (K := F) (V := E), he]

private lemma card_filter_eq_ncard_set {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] (S : Set α) (hS : ∀ x, (x ∈ s ∧ p x) ↔ x ∈ S) :
    (s.filter p).card = S.ncard := by
  rw [Set.ncard_eq_toFinset_card S (s.finite_toSet.subset fun x hx ↦ ((hS x).mpr hx).1)]
  congr 1; ext x; simpa using hS x

private lemma sum_card_filter_comm {α β : Type*} (s : Finset α) (t : Finset β)
    (r : α → β → Prop) [∀ a b, Decidable (r a b)] :
    ∑ a ∈ s, (t.filter (r a ·)).card = ∑ b ∈ t, (s.filter (r · b)).card := by
  simp_rw [Finset.card_filter]; exact Finset.sum_comm

private lemma sq_sub_one_eq_mul {t : ℕ} (ht : 1 < t) : t ^ 2 - 1 = (t + 1) * (t - 1) := by
  zify [ht.le, Nat.one_le_pow 2 t (by omega)]; ring

section

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite F] [Finite E]

private lemma ncard_linearSet_scatteredSubspace_of_finrank_eq_two (he : Module.finrank F E = 2) :
    (linearSet E (scatteredSubspace F E)).ncard =
      Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1 := by
  have hmul := mul_ncard_linearSet_scatteredSubspace (F := F) (E := E) he.ge
  rw [Module.natCard_eq_pow_finrank (K := F) (V := E), he, ← pow_mul] at hmul
  set t := Nat.card F; have ht : 1 < t := Finite.one_lt_card
  have hfac : (t ^ 3 + t ^ 2 + t + 1) * (t - 1) = t ^ (2 * 2) - 1 := by
    zify [ht.le, Nat.one_le_pow (2 * 2) t Finite.card_pos]; ring
  exact Nat.mul_right_cancel (Nat.sub_pos_of_lt ht) (hmul.trans hfac.symm)

private lemma ncard_compl_linearSet (he : Module.finrank F E = 2) :
    (linearSet E (scatteredSubspace F E))ᶜ.ncard =
      Nat.card F * (Nat.card F ^ 2 + 1) * (Nat.card F ^ 3 - 1) := by
  have _ : Finite (Fin 4 → E) := Module.finite_of_finite E
  have hsum := Set.ncard_add_ncard_compl (linearSet E (scatteredSubspace F E)) (Set.toFinite _)
  have huniv : Nat.card (ℙ E (Fin 4 → E)) =
      1 + Nat.card F ^ 2 + Nat.card F ^ 4 + Nat.card F ^ 6 := by
    rw [← Set.ncard_univ, Projectivization.ncard_univ_eq_qSum, Module.finrank_fin_fun,
      Module.natCard_eq_pow_finrank (K := F) (V := E), he, Projectivization.qSum_def]
    simp [Finset.sum_range_succ]; ring
  rw [ncard_linearSet_scatteredSubspace_of_finrank_eq_two he, huniv] at hsum
  zify [Nat.one_le_pow 3 (Nat.card F) Finite.card_pos]; zify at hsum; linarith

private lemma ncard_inter_line_scatteredSubspace_eq (he : Module.finrank F E = 2)
    {L : Projectivization.Subspace E (Fin 4 → E)} (hL : Module.finrank E L.submodule = 2) :
    ((L : Set (ℙ E (Fin 4 → E))) ∩ linearSet E (scatteredSubspace F E)).ncard * (Nat.card F - 1) =
      Nat.card F ^ Module.finrank F
        ↥((L.submodule.restrictScalars F) ⊓ scatteredSubspace F E) - 1 ∧
      Module.finrank F ↥((L.submodule.restrictScalars F) ⊓ scatteredSubspace F E) ≤ 2 := by
  have _ : Finite (Fin 4 → E) := Module.finite_of_finite E
  have hsum := ncard_inter_subspace_mul_sub_one he.ge L; refine ⟨hsum, ?_⟩
  set t := Nat.card F; have ht : 1 < t := Finite.one_lt_card
  have hle : ((L : Set (ℙ E (Fin 4 → E))) ∩ linearSet E (scatteredSubspace F E)).ncard ≤
      t ^ 2 + 1 := (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans_eq
    (ncard_line_of_finrank_eq_two he hL)
  by_contra hgt
  have hmul : t ^ 3 - 1 ≤ (t ^ 2 + 1) * (t - 1) :=
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right ht.le (Nat.lt_of_not_ge hgt)) 1).trans
      (hsum.symm.trans_le (Nat.mul_le_mul_right _ hle))
  have : (2 : ℤ) ≤ t := by exact_mod_cast ht
  zify [ht.le, Nat.one_le_pow 3 t Finite.card_pos] at hmul; nlinarith

/-- For `q = t^2` (`Module.finrank F E = 2`), every projective line meets `L_U` in `0`, `1`, or
`t + 1` points (`lem:secants`(i)). -/
theorem ncard_inter_line_scatteredSubspace_mem (he : Module.finrank F E = 2)
    {L : Projectivization.Subspace E (Fin 4 → E)} (hL : Module.finrank E L.submodule = 2) :
    ((L : Set (ℙ E (Fin 4 → E))) ∩ linearSet E (scatteredSubspace F E)).ncard ∈
      ({0, 1, Nat.card F + 1} : Set ℕ) := by
  obtain ⟨hsum, hdim⟩ := ncard_inter_line_scatteredSubspace_eq he hL
  set t := Nat.card F; have ht : 1 < t := Finite.one_lt_card; have ht1 := Nat.sub_pos_of_lt ht
  set j := Module.finrank F ↥((L.submodule.restrictScalars F) ⊓ scatteredSubspace F E)
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with hj0 | hj1 | hj2
  · rw [hj0, pow_zero, Nat.sub_self] at hsum
    simp [(Nat.mul_eq_zero.mp hsum).resolve_right ht1.ne']
  · rw [hj1, pow_one] at hsum; simp [Nat.mul_right_cancel ht1 (hsum.trans (one_mul _).symm)]
  · rw [hj2, sq_sub_one_eq_mul ht] at hsum; simp [Nat.mul_right_cancel ht1 hsum]

/-- For `q = t^2`, a line `L` is secant to `L_U` iff `|(L ∩ L_U)| = t + 1` (`lem:secants`(i)). -/
theorem isSecantLine_scatteredSubspace_iff_ncard (he : Module.finrank F E = 2)
    {L : Projectivization.Subspace E (Fin 4 → E)} :
    IsSecantLine L (linearSet E (scatteredSubspace F E)) ↔ Module.finrank E L.submodule = 2 ∧
      ((L : Set (ℙ E (Fin 4 → E))) ∩ linearSet E (scatteredSubspace F E)).ncard =
        Nat.card F + 1 := by
  have ht : 1 < Nat.card F := Finite.one_lt_card
  rw [isSecantLine_iff_two_le_ncard]
  refine and_congr_right fun hL ↦ ⟨fun hge ↦ ?_, fun heq ↦ by omega⟩
  have hmem := ncard_inter_line_scatteredSubspace_mem he hL
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem; omega

/-- For `q = t^2`, a line `L` is secant to `L_U` iff `Module.finrank F ((L|_F) ⊓ U) = 2`
(`lem:secants`(i)). -/
theorem isSecantLine_scatteredSubspace_iff_finrank (he : Module.finrank F E = 2)
    {L : Projectivization.Subspace E (Fin 4 → E)} :
    IsSecantLine L (linearSet E (scatteredSubspace F E)) ↔ Module.finrank E L.submodule = 2 ∧
      Module.finrank F ↥((L.submodule.restrictScalars F) ⊓ scatteredSubspace F E) = 2 := by
  rw [isSecantLine_scatteredSubspace_iff_ncard he]; refine and_congr_right fun hL ↦ ?_
  obtain ⟨hsum, _⟩ := ncard_inter_line_scatteredSubspace_eq he hL
  set t := Nat.card F; have ht : 1 < t := Finite.one_lt_card
  refine ⟨fun hnc ↦ ?_, fun hj2 ↦ Nat.mul_right_cancel (Nat.sub_pos_of_lt ht)
    (hsum.trans (by rw [hj2, sq_sub_one_eq_mul ht]))⟩
  rw [hnc, ← sq_sub_one_eq_mul ht] at hsum
  have hpow : t ^ 2 = t ^ Module.finrank F ↥((L.submodule.restrictScalars F) ⊓
      scatteredSubspace F E) := by
    have h1 := Nat.one_le_pow 2 t Finite.card_pos
    have h2 := Nat.one_le_pow (Module.finrank F ↥((L.submodule.restrictScalars F) ⊓
      scatteredSubspace F E)) t Finite.card_pos
    omega
  exact Nat.pow_right_injective ht hpow.symm

private lemma span_and_inter_of_rankTwo_le_scattered (he : Module.finrank F E = 2)
    {W : Submodule F (Fin 4 → E)} (hWU : W ≤ scatteredSubspace F E)
    (hW : Module.finrank F W = 2) :
    Module.finrank E (Submodule.span E (W : Set (Fin 4 → E))) = 2 ∧
      ((Submodule.span E (W : Set (Fin 4 → E))).restrictScalars F) ⊓
        scatteredSubspace F E = W := by
  have _ : Module.Finite F (Fin 4 → E) := .of_finite
  let b : Module.Basis (Fin 2) F W := (Module.finBasis F W).reindex (finCongr hW)
  let w0 : Fin 4 → E := (b 0 : Fin 4 → E); let w1 : Fin 4 → E := (b 1 : Fin 4 → E)
  have hw0 : w0 ≠ 0 := fun h ↦ b.ne_zero 0 (Subtype.ext h)
  have hw1 : w1 ≠ 0 := fun h ↦ b.ne_zero 1 (Subtype.ext h)
  have hmk_ne : Projectivization.mk E w0 hw0 ≠ Projectivization.mk E w1 hw1 := by
    intro heq; obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff E w0 w1 hw0 hw1).mp heq
    obtain ⟨a, ha⟩ := mem_range_algebraMap_of_smul_mem_scatteredSubspace (hWU (b 1).2) hw1
      (by rw [← Units.smul_def, hc]; exact hWU (b 0).2)
    have hbw : a • b 1 = b 0 := Subtype.ext (by
      change a • w1 = w0; rw [← algebraMap_smul E a w1, ha, ← Units.smul_def, hc])
    simpa using Fintype.linearIndependent_iff.mp b.linearIndependent ![-1, a]
      (by simp [Fin.sum_univ_two, hbw]) 0
  let L := joinLine (Projectivization.mk E w0 hw0) (Projectivization.mk E w1 hw1)
  have hLsub : L.submodule = Submodule.span E (W : Set (Fin 4 → E)) := by
    rw [Projectivization.submodule_joinLine, Projectivization.submodule_mk,
      Projectivization.submodule_mk]
    refine le_antisymm (sup_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span (b 0).2)))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span (b 1).2))))
      (Submodule.span_le.mpr fun w hw ↦ ?_)
    have hval : w = b.equivFun ⟨w, hw⟩ 0 • w0 + b.equivFun ⟨w, hw⟩ 1 • w1 := by
      have h := congrArg Subtype.val (b.sum_equivFun ⟨w, hw⟩).symm
      rwa [Submodule.coe_sum, Fin.sum_univ_two] at h
    rw [hval, ← algebraMap_smul E (b.equivFun ⟨w, hw⟩ 0),
      ← algebraMap_smul E (b.equivFun ⟨w, hw⟩ 1)]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _))) (Submodule.mem_sup_right (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _)))
  have hLdim := Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hmk_ne
  have hW_le : W ≤ (L.submodule.restrictScalars F) ⊓ scatteredSubspace F E :=
    le_inf (fun _ hw ↦ hLsub ▸ Submodule.subset_span hw) hWU
  exact ⟨hLsub ▸ hLdim, hLsub ▸ (Submodule.eq_of_le_of_finrank_eq hW_le (hW.trans (le_antisymm
    (ncard_inter_line_scatteredSubspace_eq he hLdim).2
    (hW ▸ Submodule.finrank_mono hW_le)).symm)).symm⟩

/-- Bijection between rank-`2` `F`-subspaces of `scatteredSubspace F E` and secant lines of
`linearSet E (scatteredSubspace F E)` when `q = t^2` (`lem:secants`(i)). -/
noncomputable def secantLineEquivRankTwoSubspace (he : Module.finrank F E = 2) :
    {W : Submodule F (Fin 4 → E) // W ≤ scatteredSubspace F E ∧ Module.finrank F W = 2} ≃
      {L : Projectivization.Subspace E (Fin 4 → E) //
        IsSecantLine L (linearSet E (scatteredSubspace F E))} where
  toFun W := ⟨Projectivization.Subspace.span (linearSet E W.1), by
    obtain ⟨hdimE, hinter⟩ := span_and_inter_of_rankTwo_le_scattered he W.2.1 W.2.2
    rw [isSecantLine_scatteredSubspace_iff_finrank he, Projectivization.span_linearSet,
      Projectivization.Subspace.submodule.apply_symm_apply]
    exact ⟨hdimE, by rw [hinter, W.2.2]⟩⟩
  invFun L := ⟨(L.1.submodule.restrictScalars F) ⊓ scatteredSubspace F E, inf_le_right,
    ((isSecantLine_scatteredSubspace_iff_finrank he).mp L.2).2⟩
  left_inv W := Subtype.ext <| by
    dsimp only; rw [Projectivization.span_linearSet,
      Projectivization.Subspace.submodule.apply_symm_apply]
    exact (span_and_inter_of_rankTwo_le_scattered he W.2.1 W.2.2).2
  right_inv L := Subtype.ext <| by
    dsimp only; rw [Projectivization.span_linearSet]
    apply Projectivization.Subspace.submodule.injective
    rw [Projectivization.Subspace.submodule.apply_symm_apply]
    obtain ⟨hLdim, hWdim⟩ := (isSecantLine_scatteredSubspace_iff_finrank he).mp L.2
    exact Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr fun _ hx ↦ hx.1)
      ((span_and_inter_of_rankTwo_le_scattered he inf_le_right hWdim).1.trans hLdim.symm)

/-- Forward evaluation of `secantLineEquivRankTwoSubspace`. -/
@[simp, grind =]
theorem secantLineEquivRankTwoSubspace_apply (he : Module.finrank F E = 2)
    (W : {W : Submodule F (Fin 4 → E) // W ≤ scatteredSubspace F E ∧ Module.finrank F W = 2}) :
    (secantLineEquivRankTwoSubspace he W : Projectivization.Subspace E (Fin 4 → E)) =
      Projectivization.Subspace.span (linearSet E W.1) := by rfl

/-- Inverse evaluation of `secantLineEquivRankTwoSubspace`. -/
@[simp, grind =]
theorem secantLineEquivRankTwoSubspace_symm_apply (he : Module.finrank F E = 2)
    (L : {L : Projectivization.Subspace E (Fin 4 → E) //
      IsSecantLine L (linearSet E (scatteredSubspace F E))}) :
    ((secantLineEquivRankTwoSubspace he).symm L : Submodule F (Fin 4 → E)) =
      (L.1.submodule.restrictScalars F) ⊓ scatteredSubspace F E := by rfl

private lemma qBinom_four_two (t : ℕ) : qBinom t 4 2 = (t ^ 2 + 1) * (t ^ 2 + t + 1) := by
  have h21 : qBinom t 2 1 = t + 1 := by
    rw [qBinom_succ_succ, qBinom_zero_right, qBinom_self t 1]; ring
  rw [qBinom_succ_succ, qBinom_succ_succ, qBinom_self t 2, h21, qBinom_succ_succ,
    qBinom_zero_right, h21]; ring

/-- For `q = t^2` (`Module.finrank F E = 2`), the number of secant lines to `L_U` equals
`(t^2 + 1) * (t^2 + t + 1)` (`lem:secants`(i)). -/
theorem ncard_secantLine_scatteredSubspace (he : Module.finrank F E = 2) :
    Nat.card {L : Projectivization.Subspace E (Fin 4 → E) //
        IsSecantLine L (linearSet E (scatteredSubspace F E))} =
      (Nat.card F ^ 2 + 1) * (Nat.card F ^ 2 + Nat.card F + 1) := by
  have _ : Module.Finite F E := .of_finite; have _ : Module.Finite F (Fin 4 → E) := .of_finite
  rw [Nat.card_congr (secantLineEquivRankTwoSubspace he).symm,
    Submodule.natCard_le_and_finrank_eq (scatteredSubspace F E) 2,
    finrank_scatteredSubspace, he, mul_two, qBinom_four_two]

private lemma unique_secantLine_of_notMem (he : Module.finrank F E = 2) {P : ℙ E (Fin 4 → E)}
    (hP : P ∉ linearSet E (scatteredSubspace F E))
    {L₁ L₂ : Projectivization.Subspace E (Fin 4 → E)}
    (hPL₁ : P ∈ L₁) (hL₁ : IsSecantLine L₁ (linearSet E (scatteredSubspace F E)))
    (hPL₂ : P ∈ L₂) (hL₂ : IsSecantLine L₂ (linearSet E (scatteredSubspace F E))) :
    L₁ = L₂ := by
  have _ : Module.Finite F (Fin 4 → E) := .of_finite
  by_contra hne
  let W₁ := (L₁.submodule.restrictScalars F) ⊓ scatteredSubspace F E
  let W₂ := (L₂.submodule.restrictScalars F) ⊓ scatteredSubspace F E
  have hinf : W₁ ⊓ W₂ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro w hw; by_contra hw0
    have hQP : Projectivization.mk E w hw0 ≠ P := fun h ↦ hP (h ▸ ⟨w, hw.1.2, hw0, rfl⟩)
    exact hne ((Projectivization.eq_joinLine_of_mem_linePencil ⟨hPL₁, hL₁.1⟩
      ((Projectivization.Subspace.mem_submodule_iff L₁ hw0).mp hw.1.1) hQP).trans
      (Projectivization.eq_joinLine_of_mem_linePencil ⟨hPL₂, hL₂.1⟩
      ((Projectivization.Subspace.mem_submodule_iff L₂ hw0).mp hw.2.1) hQP).symm)
  have hW_grass := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  rw [hinf, finrank_bot, add_zero, ((isSecantLine_scatteredSubspace_iff_finrank he).mp hL₁).2,
    ((isSecantLine_scatteredSubspace_iff_finrank he).mp hL₂).2] at hW_grass
  have hW_sup : W₁ ⊔ W₂ = scatteredSubspace F E := Submodule.eq_of_le_of_finrank_eq
    (sup_le inf_le_right inf_le_right) (hW_grass.trans (by rw [finrank_scatteredSubspace, he]))
  have hr : P.rep ∈ (L₁ ⊓ L₂).submodule := Projectivization.Subspace.submodule_inf L₁ L₂ ▸
    ⟨(Projectivization.Subspace.mem_submodule_iff L₁ P.rep_ne_zero).mpr (by simpa using hPL₁),
     (Projectivization.Subspace.mem_submodule_iff L₂ P.rep_ne_zero).mpr (by simpa using hPL₂)⟩
  have hinf_ge : 1 ≤ Module.finrank E (L₁ ⊓ L₂).submodule := by
    simpa [finrank_span_singleton P.rep_ne_zero] using
      Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hr))
  have hL_grass := Projectivization.Subspace.finrank_sup_add_finrank_inf_eq L₁ L₂
  have hU_le : scatteredSubspace F E ≤ ((L₁ ⊔ L₂).submodule.restrictScalars F) :=
    hW_sup ▸ sup_le (fun _ hw ↦ Projectivization.Subspace.submodule.monotone le_sup_left hw.1)
      (fun _ hw ↦ Projectivization.Subspace.submodule.monotone le_sup_right hw.1)
  have htop : (L₁ ⊔ L₂).submodule = ⊤ := top_le_iff.mp
    ((span_scatteredSubspace_eq_top he.ge).symm.trans_le (Submodule.span_le.mpr hU_le))
  rw [hL₁.1, hL₂.1, htop, finrank_top, Module.finrank_fin_fun] at hL_grass; omega

/-- Every point outside `L_U` lies on a unique secant line when `q = t^2` (`lem:secants`(ii)). -/
theorem existsUnique_secantLine_of_notMem (he : Module.finrank F E = 2) {P : ℙ E (Fin 4 → E)}
    (hP : P ∉ linearSet E (scatteredSubspace F E)) :
    ∃! L : Projectivization.Subspace E (Fin 4 → E),
      P ∈ L ∧ IsSecantLine L (linearSet E (scatteredSubspace F E)) := by
  classical
  have _ : Finite (Fin 4 → E) := Module.finite_of_finite E; have _ := finite_subspace_fin4 E
  let _ := Fintype.ofFinite (ℙ E (Fin 4 → E))
  let _ := Fintype.ofFinite (Projectivization.Subspace E (Fin 4 → E))
  set t := Nat.card F; have ht : 1 < t := Finite.one_lt_card
  let S := Finset.univ.filter fun L : Projectivization.Subspace E (Fin 4 → E) ↦
    IsSecantLine L (linearSet E (scatteredSubspace F E))
  let M := Finset.univ.filter fun Q : ℙ E (Fin 4 → E) ↦ Q ∉ linearSet E (scatteredSubspace F E)
  have hScard : S.card = (t ^ 2 + 1) * (t ^ 2 + t + 1) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ncard_secantLine_scatteredSubspace he]
  have hMcard : M.card = t * (t ^ 2 + 1) * (t ^ 3 - 1) :=
    (card_filter_eq_ncard_set Finset.univ _ _ fun _ ↦ by simp).trans (ncard_compl_linearSet he)
  have hfiber : ∀ L ∈ S, (M.filter fun Q ↦ Q ∈ L).card = t * (t - 1) := fun L hL ↦ by
    have hLsec := (Finset.mem_filter.mp hL).2
    rw [card_filter_eq_ncard_set M _ ((L : Set (ℙ E (Fin 4 → E))) \
        ((L : Set (ℙ E (Fin 4 → E))) ∩ linearSet E (scatteredSubspace F E)))
        (fun _ ↦ by simp [M, and_comm]),
      Set.ncard_sdiff Set.inter_subset_left (Set.toFinite _),
      ncard_line_of_finrank_eq_two he hLsec.1,
      ((isSecantLine_scatteredSubspace_iff_ncard he).mp hLsec).2]
    have hle : t + 1 ≤ t ^ 2 + 1 := Nat.succ_le_succ (Nat.le_self_pow (by norm_num) _)
    change t ^ 2 + 1 - (t + 1) = t * (t - 1); zify [ht.le, hle]; ring
  have hdouble : ∑ Q ∈ M, (S.filter fun L ↦ Q ∈ L).card = M.card := by
    rw [sum_card_filter_comm M S (fun Q L ↦ Q ∈ L), Finset.sum_congr rfl hfiber,
      Finset.sum_const, smul_eq_mul, hScard, hMcard]
    zify [ht.le, Nat.one_le_pow 3 t Finite.card_pos]; ring
  have hle_one : ∀ Q ∈ M, (S.filter fun L ↦ Q ∈ L).card ≤ 1 := fun Q hQ ↦
    Finset.card_le_one.mpr fun L₁ h₁ L₂ h₂ ↦ by
      rw [Finset.mem_filter] at h₁ h₂
      exact unique_secantLine_of_notMem he (Finset.mem_filter.mp hQ).2
        h₁.2 (Finset.mem_filter.mp h₁.1).2 h₂.2 (Finset.mem_filter.mp h₂.1).2
  have hP_pos : 0 < (S.filter fun L ↦ P ∈ L).card := by
    have hP_mem : P ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ P, hP⟩
    by_contra h0
    have hsum_le : ∑ Q ∈ M, (S.filter fun L ↦ Q ∈ L).card ≤ M.card - 1 := by
      rw [← Finset.add_sum_erase M _ hP_mem, show (S.filter fun L ↦ P ∈ L).card = 0 by omega,
        zero_add]
      exact (Finset.sum_le_sum fun Q hQ ↦ hle_one Q (Finset.mem_of_mem_erase hQ)).trans_eq
        (by simp [Finset.card_erase_of_mem hP_mem])
    have : 0 < M.card := Finset.card_pos.mpr ⟨P, hP_mem⟩; omega
  obtain ⟨L, hL⟩ := Finset.card_pos.mp hP_pos; rw [Finset.mem_filter] at hL
  exact ⟨L, ⟨hL.2, (Finset.mem_filter.mp hL.1).2⟩, fun L' ⟨hPL', hL'⟩ ↦
    unique_secantLine_of_notMem he hP hPL' hL' hL.2 (Finset.mem_filter.mp hL.1).2⟩

/-- Every point outside `L_U` lies on exactly `t^3 + t^2` tangent lines when `q = t^2`
(`lem:secants`(iii)). -/
theorem ncard_tangentLine_mem_of_notMem (he : Module.finrank F E = 2) {P : ℙ E (Fin 4 → E)}
    (hP : P ∉ linearSet E (scatteredSubspace F E)) :
    {L : Projectivization.Subspace E (Fin 4 → E) |
        P ∈ L ∧ IsTangentLineTo L (linearSet E (scatteredSubspace F E))}.ncard =
      Nat.card F ^ 3 + Nat.card F ^ 2 := by
  have _ : Finite (Fin 4 → E) := Module.finite_of_finite E
  obtain ⟨Lsec, ⟨hPLsec, hLsec⟩, hLsec_uniq⟩ := existsUnique_secantLine_of_notMem he hP
  let U_set := linearSet E (scatteredSubspace F E)
  let S : Set (ℙ E (Fin 4 → E)) := U_set \ (Lsec : Set (ℙ E (Fin 4 → E)))
  have hf_img : joinLine P '' S = {L | P ∈ L ∧ IsTangentLineTo L U_set} := by
    ext L; simp only [Set.mem_image, Set.mem_sdiff, SetLike.mem_coe, Set.mem_ofPred_eq, S]
    refine ⟨?_, ?_⟩
    · rintro ⟨Q, ⟨hQU, hQLsec⟩, rfl⟩
      have hLP := Projectivization.joinLine_mem_linePencil (fun (h : Q = P) ↦ hP (h ▸ hQU))
      refine ⟨hLP.1, ?_⟩
      rcases line_trichotomy hLP.2 U_set with hext | htang | hsec
      · exact absurd ⟨Projectivization.mem_joinLine_right P Q, hQU⟩
          (hext.2 ▸ Set.notMem_empty Q)
      · exact htang
      · exact absurd ((hLsec_uniq _ ⟨hLP.1, hsec⟩).symm ▸
          Projectivization.mem_joinLine_right P Q) hQLsec
    · rintro ⟨hPL, htang⟩
      obtain ⟨Q, hLQ, hQinter⟩ := Projectivization.isTangentLineTo_iff.mp htang
      have hQU : Q ∈ U_set := (hQinter ▸ Set.mem_singleton Q).2
      have hQP : Q ≠ P := fun h ↦ hP (h ▸ hQU)
      have hLQ_eq := Projectivization.eq_joinLine_of_mem_linePencil ⟨hPL, hLQ⟩
        (hQinter ▸ Set.mem_singleton Q).1 hQP
      refine ⟨Q, ⟨hQU, fun hQsec ↦ ?_⟩, hLQ_eq.symm⟩
      have h1 : ((Lsec : Set (ℙ E (Fin 4 → E))) ∩ U_set).ncard = 1 :=
        (isTangentLineTo_iff_ncard_eq_one.mp (hLQ_eq.trans
          (Projectivization.eq_joinLine_of_mem_linePencil ⟨hPLsec, hLsec.1⟩ hQsec hQP).symm ▸
          htang)).2
      have h2 : 2 ≤ ((Lsec : Set (ℙ E (Fin 4 → E))) ∩ U_set).ncard :=
        (isSecantLine_iff_two_le_ncard.mp hLsec).2
      omega
  have hf_inj : Set.InjOn (joinLine P) S := fun Q₁ hQ₁ Q₂ hQ₂ heq ↦ by
    obtain ⟨R, _, hR⟩ := Projectivization.isTangentLineTo_iff.mp
      (hf_img ▸ Set.mem_image_of_mem (joinLine P) hQ₁).2
    have h1 : Q₁ ∈ ({R} : Set _) := hR ▸ ⟨Projectivization.mem_joinLine_right _ _, hQ₁.1⟩
    have h2 : Q₂ ∈ ({R} : Set _) := hR ▸ ⟨heq ▸ Projectivization.mem_joinLine_right _ _, hQ₂.1⟩
    exact h1.trans h2.symm
  rw [show {L : Projectivization.Subspace E (Fin 4 → E) | P ∈ L ∧ IsTangentLineTo L U_set} =
      joinLine P '' S from hf_img.symm, hf_inj.ncard_image,
    show S = U_set \ (U_set ∩ (Lsec : Set (ℙ E (Fin 4 → E)))) by ext; simp [S],
    Set.ncard_sdiff Set.inter_subset_left (Set.toFinite _),
    ncard_linearSet_scatteredSubspace_of_finrank_eq_two he,
    Set.inter_comm U_set _, ((isSecantLine_scatteredSubspace_iff_ncard he).mp hLsec).2]
  omega

/-- Every point outside `L_U` lies on exactly `t^3 * (t - 1)` external lines when `q = t^2`
(`lem:secants`(iii)). -/
theorem ncard_externalLine_mem_of_notMem (he : Module.finrank F E = 2) {P : ℙ E (Fin 4 → E)}
    (hP : P ∉ linearSet E (scatteredSubspace F E)) :
    {L : Projectivization.Subspace E (Fin 4 → E) |
        P ∈ L ∧ IsExternalLine L (linearSet E (scatteredSubspace F E))}.ncard =
      Nat.card F ^ 3 * (Nat.card F - 1) := by
  classical
  have _ : Finite (Fin 4 → E) := Module.finite_of_finite E; have _ := finite_subspace_fin4 E
  let _ := Fintype.ofFinite (Projectivization.Subspace E (Fin 4 → E))
  let U_set := linearSet E (scatteredSubspace F E)
  let Pset := (Set.toFinite (linePencil P)).toFinset
  have hsum : (Pset.filter fun L ↦ IsExternalLine L U_set).card +
      (Pset.filter fun L ↦ IsTangentLineTo L U_set).card +
      (Pset.filter fun L ↦ IsSecantLine L U_set).card = Pset.card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]; rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    have htri := line_trichotomy ((Set.Finite.mem_toFinset _).mp hL).2 U_set
    simp only [isExternalLine_iff_ncard_eq_zero, isTangentLineTo_iff_ncard_eq_one,
      isSecantLine_iff_two_le_ncard] at htri ⊢; split_ifs <;> omega
  have hPcard : Pset.card = 1 + Nat.card F ^ 2 + Nat.card F ^ 4 := by
    rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), Projectivization.ncard_linePencil,
      Module.finrank_fin_fun, Module.natCard_eq_pow_finrank (K := F) (V := E), he,
      Projectivization.qSum_def]; simp [Finset.sum_range_succ]; ring
  have hcf (p : Projectivization.Subspace E (Fin 4 → E) → Prop) [DecidablePred p]
      (hp : ∀ L, p L → Module.finrank E L.submodule = 2) :
      (Pset.filter p).card = {L | P ∈ L ∧ p L}.ncard :=
    card_filter_eq_ncard_set Pset p _ fun L ↦ by
      simp only [Set.Finite.mem_toFinset, Projectivization.mem_linePencil_iff, Set.mem_ofPred_eq,
        Pset]; exact ⟨fun ⟨h, hpL⟩ ↦ ⟨h.1, hpL⟩, fun ⟨hPL, hpL⟩ ↦ ⟨⟨hPL, hp L hpL⟩, hpL⟩⟩
  have hTcard : (Pset.filter fun L ↦ IsTangentLineTo L U_set).card =
      Nat.card F ^ 3 + Nat.card F ^ 2 :=
    (hcf _ fun _ h ↦ (isTangentLineTo_iff_ncard_eq_one.mp h).1).trans
      (ncard_tangentLine_mem_of_notMem he hP)
  have hScard : (Pset.filter fun L ↦ IsSecantLine L U_set).card = 1 := by
    obtain ⟨Lsec, hLsec, huniq⟩ := existsUnique_secantLine_of_notMem he hP
    rw [hcf _ fun _ h ↦ h.1, Set.ncard_eq_one]
    exact ⟨Lsec, Set.eq_singleton_iff_unique_mem.mpr ⟨hLsec, fun L hL ↦ huniq L hL⟩⟩
  rw [← hcf _ fun _ h ↦ h.1]
  zify [Nat.one_le_of_lt (Finite.one_lt_card (α := F))]
  zify at hsum hPcard hTcard hScard; linarith

/-- Total number of external lines to `L_U` when `q = t^2` equals
`t^4 * (t - 1)^2 * (t^2 + t + 1)` (`lem:secants`(iii)). -/
theorem ncard_externalLine_scatteredSubspace (he : Module.finrank F E = 2) :
    Nat.card {L : Projectivization.Subspace E (Fin 4 → E) //
        IsExternalLine L (linearSet E (scatteredSubspace F E))} =
      Nat.card F ^ 4 * (Nat.card F - 1) ^ 2 * (Nat.card F ^ 2 + Nat.card F + 1) := by
  classical
  have _ : Finite (Fin 4 → E) := Module.finite_of_finite E; have _ := finite_subspace_fin4 E
  let _ := Fintype.ofFinite (Projectivization.Subspace E (Fin 4 → E))
  let _ := Fintype.ofFinite (ℙ E (Fin 4 → E))
  set t := Nat.card F; have ht : 1 < t := Finite.one_lt_card
  let Ext := Finset.univ.filter fun L : Projectivization.Subspace E (Fin 4 → E) ↦
    IsExternalLine L (linearSet E (scatteredSubspace F E))
  let M := Finset.univ.filter fun Q : ℙ E (Fin 4 → E) ↦ Q ∉ linearSet E (scatteredSubspace F E)
  have hLHS : ∀ L ∈ Ext, (M.filter fun Q ↦ Q ∈ L).card = t ^ 2 + 1 := fun L hL ↦ by
    have hLext := (Finset.mem_filter.mp hL).2
    rw [← ncard_line_of_finrank_eq_two he hLext.1]
    refine card_filter_eq_ncard_set M _ (L : Set (ℙ E (Fin 4 → E))) fun Q ↦ ?_
    simpa [M] using fun hQL hm ↦
      Set.notMem_empty Q (hLext.2 ▸ (⟨hQL, hm⟩ : Q ∈ (L : Set _) ∩ _))
  have hRHS : ∀ Q ∈ M, (Ext.filter fun L ↦ Q ∈ L).card = t ^ 3 * (t - 1) := fun Q hQ ↦ by
    rw [← ncard_externalLine_mem_of_notMem he (Finset.mem_filter.mp hQ).2]
    exact card_filter_eq_ncard_set Ext _ _ fun L ↦ by simp [Ext, and_comm]
  have hMcard : M.card = t * (t ^ 2 + 1) * (t ^ 3 - 1) :=
    (card_filter_eq_ncard_set Finset.univ _ _ fun _ ↦ by simp).trans (ncard_compl_linearSet he)
  have hdouble : Ext.card * (t ^ 2 + 1) = M.card * (t ^ 3 * (t - 1)) := by
    rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl hLHS,
      sum_card_filter_comm Ext M (fun L Q ↦ Q ∈ L), Finset.sum_congr rfl hRHS,
      Finset.sum_const, smul_eq_mul]
  have hprod : Ext.card * (t ^ 2 + 1) =
      (t ^ 4 * (t - 1) ^ 2 * (t ^ 2 + t + 1)) * (t ^ 2 + 1) := by
    rw [hdouble, hMcard]; zify [ht.le, Nat.one_le_pow 3 t Finite.card_pos]; ring
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact Nat.mul_right_cancel (by omega) hprod

end

end Papers.arxiv_2607_22297
