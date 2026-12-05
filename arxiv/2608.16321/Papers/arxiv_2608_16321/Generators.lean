module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zicheng Han, Xiande Zhang, and Yuhao Zhao,
   "Supersaturation for Eventown via Generator Switching", arXiv:2608.16321 (v1),
   https://arxiv.org/abs/2608.16321v1. Original paper copyright (c) 2026 Zicheng Han, Xiande Zhang,
   and Yuhao Zhao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.Eventown
public import Mathlib.Order.Minimal
public import Papers.arxiv_2608_16321.VectorSpaceModel

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Generators of the Even-Weight Space and the Set-Family Indicator Bridge

This module develops totally isotropic subspaces and maximum-dimensional totally isotropic
subspaces (*generators*) of `evenVecSubspace n`, establishes their structure, extension,
half-neighbor regularity, and duality with maximum eventown subfamilies, and bridges set families
on `Fin n` with vector families in `Fin n → ZMod 2`:

1. **Totally isotropic subspaces and generators**: `IsTotallyIsotropicInEven`,
   `IsMaximalTotallyIsotropicInEven`, and `IsGenerator`, dimension bound `n / 2`, extension of
   every totally isotropic subspace to a generator, cardinality `2 ^ (n / 2)`, and
   self-orthogonality `(stdBilin n).orthogonal W ⊓ evenVecSubspace n = W`.
2. **Half-neighbor regularity**: every even-weight vector `x ∉ W` outside a generator `W` has dot
   product `1` with exactly `2 ^ (n / 2 - 1)` elements of `W`.
3. **Maximum eventown subfamilies and generators**: embedding eventown families in generators and
   characterizing maximum eventown subfamilies of `ℛ` as maximum-intersection slices
   `ℛ ∩ subspaceFinset W` across generators `W`.
4. **Set-family ↔ vector-space indicator bridge**: `toVecFamily`, `ofVecFamily`, and
   `IsSetGenerator`, transporting cardinalities, Boolean operations, even-weight membership, the
   eventown property, and odd-intersection pair counts across
   `Finset.zmodTwoIndicatorEquiv (Fin n)`, and identifying `Finset.pairedEventownFamily n` as a
   concrete set generator.

## Main declarations

* `Papers.arxiv_2608_16321.IsTotallyIsotropicInEven`,
  `Papers.arxiv_2608_16321.IsMaximalTotallyIsotropicInEven`,
  `Papers.arxiv_2608_16321.IsGenerator`: totally isotropic, inclusion-maximal totally isotropic,
  and maximum-dimensional totally isotropic subspaces of `evenVecSubspace n`.
* `Papers.arxiv_2608_16321.IsTotallyIsotropicInEven.finrank_le`,
  `Papers.arxiv_2608_16321.IsTotallyIsotropicInEven.exists_isGenerator_le`,
  `Papers.arxiv_2608_16321.IsGenerator.finrank_eq`,
  `Papers.arxiv_2608_16321.IsGenerator.card_subspaceFinset`,
  `Papers.arxiv_2608_16321.IsGenerator.orthogonal_inf_evenVecSubspace`: structure and extension
  of generators.
* `Papers.arxiv_2608_16321.IsGenerator.card_filter_dotProduct_eq_one`,
  `Papers.arxiv_2608_16321.IsGenerator.card_filter_dotProduct_eq_one_real`: half-neighbor
  regularity outside a generator.
* `Papers.arxiv_2608_16321.IsVecEventown.exists_isGenerator_subset`,
  `Papers.arxiv_2608_16321.IsMaxVecEventownSubfamily.inter_subspaceFinset_eq`,
  `Papers.arxiv_2608_16321.IsMaxVecEventownSubfamily.card_inter_subspaceFinset_le`,
  `Papers.arxiv_2608_16321.isMaxVecEventownSubfamily_inter_of_forall_card_inter_le`: duality
  between maximum eventown subfamilies and maximum-intersection generators.
* `Papers.arxiv_2608_16321.toVecFamily`, `Papers.arxiv_2608_16321.ofVecFamily`,
  `Papers.arxiv_2608_16321.IsSetGenerator`,
  `Papers.arxiv_2608_16321.isSetGenerator_pairedEventownFamily`: indicator dictionary between
  set families on `Fin n` and vector families in `Fin n → ZMod 2`.

## Source correspondence

Corresponds to `eventown.tex` (`arXiv:2608.16321v1`), Section
`\label{sec:model}` ("The vector-space model and generators"):
* Ambient dictionary & definitions (`\label{sec:model}`, lines 172–201): `toVecFamily`,
  `ofVecFamily`, `IsTotallyIsotropicInEven`, `IsMaximalTotallyIsotropicInEven`, `IsGenerator`,
  `IsSetGenerator`, `isSetGenerator_pairedEventownFamily`.
* `\label{lem:structure}`: `IsTotallyIsotropicInEven.finrank_le`,
  `IsTotallyIsotropicInEven.exists_isGenerator_le`, `exists_isGenerator`,
  `isGenerator_iff_finrank_eq`, `isMaximalTotallyIsotropicInEven_iff_isGenerator`,
  `IsGenerator.finrank_eq`, `IsGenerator.card_eq`, `IsGenerator.card_subspaceFinset`,
  `IsGenerator.orthogonal_inf_evenVecSubspace`.
* `\label{cor:half-neighbors}`: `IsGenerator.one_le_div_two_of_mem_sdiff`,
  `IsGenerator.card_filter_dotProduct_eq_one`, `IsGenerator.card_filter_dotProduct_eq_one_real`.
* `\label{lem:maximum-eventown}`: `IsVecEventown.exists_isGenerator_subset`,
  `IsVecEventown.exists_isGenerator_subset_subspaceFinset`,
  `IsMaxVecEventownSubfamily.inter_subspaceFinset_eq`,
  `IsMaxVecEventownSubfamily.sdiff_subspaceFinset_eq`,
  `IsMaxVecEventownSubfamily.card_inter_subspaceFinset_le`,
  `isMaxVecEventownSubfamily_inter_of_forall_card_inter_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_16321

open Finset

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  match a with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma zmod_two_eq_one_iff_ne_zero {a : ZMod 2} : a = 1 ↔ a ≠ 0 := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> decide

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 :=
  match a with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private lemma vec_add_self {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 := by
  ext i
  exact zmod_two_add_self (v i)

/-! ### Part 1: Totally isotropic subspaces and generators -/

/-- A submodule `W` of `Fin n → ZMod 2` is a *totally isotropic subspace of `𝒱`* if `W` is
contained in `evenVecSubspace n` and every pair of vectors in `W` has dot product `0`. -/
def IsTotallyIsotropicInEven (n : ℕ) (W : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  W ≤ evenVecSubspace n ∧ ∀ w ∈ W, ∀ w' ∈ W, w ⬝ᵥ w' = 0

/-- Explicit definition of `IsTotallyIsotropicInEven`. -/
theorem isTotallyIsotropicInEven_def (n : ℕ) (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    IsTotallyIsotropicInEven n W ↔
      W ≤ evenVecSubspace n ∧ ∀ w ∈ W, ∀ w' ∈ W, w ⬝ᵥ w' = 0 :=
  Iff.rfl

@[simp]
theorem isTotallyIsotropicInEven_bot (n : ℕ) :
    IsTotallyIsotropicInEven n ⊥ :=
  ⟨bot_le, fun w hw _ _ ↦ by rw [(Submodule.mem_bot (R := ZMod 2)).mp hw]; simp⟩

/-- Inclusion in `evenVecSubspace n` for a totally isotropic subspace. -/
theorem IsTotallyIsotropicInEven.le_evenVecSubspace {n : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hW : IsTotallyIsotropicInEven n W) :
    W ≤ evenVecSubspace n :=
  hW.1

/-- Vanishing of dot products on a totally isotropic subspace. -/
theorem IsTotallyIsotropicInEven.dotProduct_eq_zero {n : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hW : IsTotallyIsotropicInEven n W)
    {w w' : Fin n → ZMod 2} (hw : w ∈ W) (hw' : w' ∈ W) : w ⬝ᵥ w' = 0 :=
  hW.2 w hw w' hw'

/-- Over `ZMod 2`, `IsTotallyIsotropicInEven n W` is equivalent to self-orthogonality
`W ≤ (stdBilin n).orthogonal W`. -/
theorem isTotallyIsotropicInEven_iff_le_orthogonal {n : ℕ}
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    IsTotallyIsotropicInEven n W ↔ W ≤ (stdBilin n).orthogonal W := by
  rw [isTotallyIsotropicInEven_def]
  constructor
  · rintro ⟨-, horth⟩ w' hw'
    rw [mem_orthogonal_stdBilin_iff]
    exact fun w hw ↦ horth w hw w' hw'
  · intro hle
    have horth : ∀ w ∈ W, ∀ w' ∈ W, w ⬝ᵥ w' = 0 := fun w hw w' hw' ↦
      mem_orthogonal_stdBilin_iff.mp (hle hw') w hw
    refine ⟨fun w hw ↦ ?_, horth⟩
    rw [mem_evenVecSubspace, ← dotProduct_self_eq_dotProduct_allOnesVec]
    exact horth w hw w hw

/-- Monotonicity of `IsTotallyIsotropicInEven` for submodules `U ≤ W`. -/
theorem IsTotallyIsotropicInEven.mono {n : ℕ}
    {U W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hW : IsTotallyIsotropicInEven n W)
    (hUW : U ≤ W) : IsTotallyIsotropicInEven n U :=
  ⟨hUW.trans hW.1, fun u hu u' hu' ↦ hW.2 u (hUW hu) u' (hUW hu')⟩

/-- The underlying finite set `subspaceFinset W` of a totally isotropic subspace `W` is eventown. -/
theorem IsTotallyIsotropicInEven.isVecEventown_subspaceFinset {n : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hW : IsTotallyIsotropicInEven n W) :
    IsVecEventown (subspaceFinset W) := by
  rw [isVecEventown_iff_forall_dotProduct_eq_zero]
  intro w hw w' hw'
  exact hW.dotProduct_eq_zero ((mem_subspaceFinset W).mp hw) ((mem_subspaceFinset W).mp hw')

/-- Adjoining a vector `z ∈ evenVecSubspace n` orthogonal to a totally isotropic subspace `K`
preserves `IsTotallyIsotropicInEven`. -/
theorem IsTotallyIsotropicInEven.sup_span_singleton {n : ℕ}
    {K : Submodule (ZMod 2) (Fin n → ZMod 2)} {z : Fin n → ZMod 2}
    (hK : IsTotallyIsotropicInEven n K) (hzV : z ∈ evenVecSubspace n)
    (hzK : ∀ w ∈ K, z ⬝ᵥ w = 0) :
    IsTotallyIsotropicInEven n (K ⊔ Submodule.span (ZMod 2) {z}) := by
  rw [isTotallyIsotropicInEven_iff_le_orthogonal]
  have hKorth : K ≤ (stdBilin n).orthogonal K :=
    (isTotallyIsotropicInEven_iff_le_orthogonal K).mp hK
  have hz_orth : z ∈ (stdBilin n).orthogonal K := by
    rw [mem_orthogonal_stdBilin_iff]
    intro w hw
    rw [dotProduct_comm]
    exact hzK w hw
  have hzz : z ⬝ᵥ z = 0 := dotProduct_self_eq_zero_of_mem_evenVecSubspace hzV
  intro u hu
  rw [mem_orthogonal_stdBilin_iff]
  intro v hv
  obtain ⟨k₁, hk₁, s₁, hs₁, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨k₂, hk₂, s₂, hs₂, rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hs₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hs₂
  have hk₁₂ : k₁ ⬝ᵥ k₂ = 0 := mem_orthogonal_stdBilin_iff.mp (hKorth hk₂) k₁ hk₁
  have hk₁z : k₁ ⬝ᵥ z = 0 := mem_orthogonal_stdBilin_iff.mp hz_orth k₁ hk₁
  have hzk₂ : z ⬝ᵥ k₂ = 0 := hzK k₂ hk₂
  simp [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hk₁₂, hk₁z, hzk₂, hzz]

/-- Inclusion-maximal totally isotropic subspaces of `evenVecSubspace n`. -/
def IsMaximalTotallyIsotropicInEven (n : ℕ) (W : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  Maximal (IsTotallyIsotropicInEven n) W

/-- Explicit definition of `IsMaximalTotallyIsotropicInEven`. -/
theorem isMaximalTotallyIsotropicInEven_def (n : ℕ)
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    IsMaximalTotallyIsotropicInEven n W ↔ Maximal (IsTotallyIsotropicInEven n) W :=
  Iff.rfl

/-- A *generator* is a maximum-dimensional totally isotropic subspace of `evenVecSubspace n`. -/
def IsGenerator (n : ℕ) (W : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  IsTotallyIsotropicInEven n W ∧
    ∀ W', IsTotallyIsotropicInEven n W' →
      Module.finrank (ZMod 2) W' ≤ Module.finrank (ZMod 2) W

/-- Explicit definition of `IsGenerator`. -/
theorem isGenerator_def (n : ℕ) (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    IsGenerator n W ↔
      IsTotallyIsotropicInEven n W ∧
        ∀ W', IsTotallyIsotropicInEven n W' →
          Module.finrank (ZMod 2) W' ≤ Module.finrank (ZMod 2) W :=
  Iff.rfl

/-- Every generator is totally isotropic in `evenVecSubspace n`. -/
theorem IsGenerator.isTotallyIsotropicInEven {n : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hW : IsGenerator n W) :
    IsTotallyIsotropicInEven n W :=
  hW.1

/-- Every generator is contained in `evenVecSubspace n`. -/
theorem IsGenerator.le_evenVecSubspace {n : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hW : IsGenerator n W) :
    W ≤ evenVecSubspace n :=
  hW.1.1

/-- Any two vectors in a generator have dot product `0`. -/
theorem IsGenerator.dotProduct_eq_zero {n : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hW : IsGenerator n W)
    {w w' : Fin n → ZMod 2} (hw : w ∈ W) (hw' : w' ∈ W) : w ⬝ᵥ w' = 0 :=
  hW.1.2 w hw w' hw'

/-! ### Part 2: Structure, dimension, and extension of generators -/

/-- Every totally isotropic subspace `U` of `evenVecSubspace n` has dimension at most `n / 2`. -/
theorem IsTotallyIsotropicInEven.finrank_le {n : ℕ}
    {U : Submodule (ZMod 2) (Fin n → ZMod 2)} (hU : IsTotallyIsotropicInEven n U) :
    Module.finrank (ZMod 2) U ≤ n / 2 := by
  have h2 := LinearMap.BilinForm.two_mul_finrank_le_finrank_of_le_orthogonal
    (nondegenerate_stdBilin n) ((isTotallyIsotropicInEven_iff_le_orthogonal U).mp hU)
  rw [Module.finrank_fin_fun] at h2
  omega

private lemma exists_isotropic_superset_finrank_eq_aux (n k : ℕ) :
    ∀ {U : Submodule (ZMod 2) (Fin n → ZMod 2)},
      IsTotallyIsotropicInEven n U → n / 2 - Module.finrank (ZMod 2) U = k →
        ∃ W, IsTotallyIsotropicInEven n W ∧ U ≤ W ∧ Module.finrank (ZMod 2) W = n / 2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U hU hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hle := hU.finrank_le
      exact ⟨U, hU, le_rfl, by omega⟩
    · have hlt : Module.finrank (ZMod 2) U < n / 2 := by omega
      have hn1 : 1 ≤ n := by omega
      let M := (stdBilin n).orthogonal U ⊓ evenVecSubspace n
      have hUle : U ≤ M :=
        le_inf ((isTotallyIsotropicInEven_iff_le_orthogonal U).mp hU) hU.1
      have horth_dim := LinearMap.BilinForm.finrank_orthogonal (nondegenerate_stdBilin n) U
      rw [Module.finrank_fin_fun] at horth_dim
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
        ((stdBilin n).orthogonal U) (evenVecSubspace n)
      have hsup_le := Submodule.finrank_le ((stdBilin n).orthogonal U ⊔ evenVecSubspace n)
      rw [Module.finrank_fin_fun] at hsup_le
      have hV_dim := finrank_evenVecSubspace hn1
      have hinf_gt : Module.finrank (ZMod 2) U < Module.finrank (ZMod 2) M := by
        dsimp only [M]
        omega
      have hssub : U < M :=
        lt_of_le_of_ne hUle fun heq ↦ by rw [heq] at hinf_gt; exact lt_irrefl _ hinf_gt
      obtain ⟨v, hv_mem, hvU⟩ := Set.exists_of_ssubset (SetLike.coe_ssubset_coe.mpr hssub)
      obtain ⟨hv_orth, hvV⟩ := Submodule.mem_inf.mp hv_mem
      let U' : Submodule (ZMod 2) (Fin n → ZMod 2) := U ⊔ Submodule.span (ZMod 2) {v}
      have hU'_iso : IsTotallyIsotropicInEven n U' := hU.sup_span_singleton hvV fun w hw ↦ by
        rw [dotProduct_comm]
        exact mem_orthogonal_stdBilin_iff.mp hv_orth w hw
      have hUU'_lt : U < U' := lt_of_le_of_ne le_sup_left fun heq ↦ hvU <| by
        rw [heq]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
      have hdim_lt : Module.finrank (ZMod 2) U < Module.finrank (ZMod 2) U' :=
        Submodule.finrank_lt_finrank_of_lt hUU'_lt
      have hU'_le := hU'_iso.finrank_le
      obtain ⟨W, hW_iso, hU'W, hW_dim⟩ :=
        ih (n / 2 - Module.finrank (ZMod 2) U') (by omega) hU'_iso rfl
      exact ⟨W, hW_iso, le_sup_left.trans hU'W, hW_dim⟩

/-- Every totally isotropic subspace `U` of `evenVecSubspace n` extends to a generator `W`
containing `U`. -/
theorem IsTotallyIsotropicInEven.exists_isGenerator_le {n : ℕ}
    {U : Submodule (ZMod 2) (Fin n → ZMod 2)} (hU : IsTotallyIsotropicInEven n U) :
    ∃ W, IsGenerator n W ∧ U ≤ W := by
  obtain ⟨W, hW_iso, hUW, hW_dim⟩ :=
    exists_isotropic_superset_finrank_eq_aux n (n / 2 - Module.finrank (ZMod 2) U) hU rfl
  refine ⟨W, ⟨hW_iso, fun W' hW' ↦ ?_⟩, hUW⟩
  rw [hW_dim]
  exact hW'.finrank_le

/-- For every `n : ℕ`, there exists a generator in `Fin n → ZMod 2`. -/
theorem exists_isGenerator (n : ℕ) : ∃ W, IsGenerator n W := by
  obtain ⟨W, hW, -⟩ := (isTotallyIsotropicInEven_bot n).exists_isGenerator_le
  exact ⟨W, hW⟩

/-- A subspace `W` is a generator if and only if `W` is totally isotropic in `evenVecSubspace n`
and `Module.finrank (ZMod 2) W = n / 2`. -/
theorem isGenerator_iff_finrank_eq {n : ℕ}
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    IsGenerator n W ↔ IsTotallyIsotropicInEven n W ∧ Module.finrank (ZMod 2) W = n / 2 := by
  constructor
  · rintro ⟨hW, hmax⟩
    obtain ⟨W₀, hW₀⟩ := exists_isGenerator n
    obtain ⟨W₁, hW₁_iso, -, hW₁_dim⟩ :=
      exists_isotropic_superset_finrank_eq_aux n (n / 2 - Module.finrank (ZMod 2) W₀) hW₀.1 rfl
    have hle1 := hW.finrank_le
    have hle2 := hmax W₁ hW₁_iso
    exact ⟨hW, by omega⟩
  · rintro ⟨hW, hdim⟩
    refine ⟨hW, fun W' hW' ↦ ?_⟩
    rw [hdim]
    exact hW'.finrank_le

/-- Every generator in `Fin n → ZMod 2` has dimension `n / 2`. -/
theorem IsGenerator.finrank_eq {n : ℕ} {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hW : IsGenerator n W) : Module.finrank (ZMod 2) W = n / 2 :=
  ((isGenerator_iff_finrank_eq W).mp hW).2

/-- Inclusion-maximal totally isotropic subspaces of `evenVecSubspace n` coincide with
generators. -/
theorem isMaximalTotallyIsotropicInEven_iff_isGenerator {n : ℕ}
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    IsMaximalTotallyIsotropicInEven n W ↔ IsGenerator n W := by
  rw [isMaximalTotallyIsotropicInEven_def]
  constructor
  · intro hmax
    obtain ⟨W', hW', hle⟩ := hmax.prop.exists_isGenerator_le
    have heq : W = W' := le_antisymm hle (hmax.2 hW'.1 hle)
    exact heq ▸ hW'
  · intro hW
    refine ⟨hW.1, fun W' hW' hle ↦ ?_⟩
    have hdim : Module.finrank (ZMod 2) W' ≤ Module.finrank (ZMod 2) W := hW.2 W' hW'
    exact (Submodule.eq_of_le_of_finrank_le hle hdim).ge

/-- Every generator `W` in `Fin n → ZMod 2` has `Nat.card W = 2 ^ (n / 2)`. -/
theorem IsGenerator.card_eq {n : ℕ} {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hW : IsGenerator n W) : Nat.card W = 2 ^ (n / 2) := by
  let e : W ≃ (Fin (Module.finrank (ZMod 2) W) → ZMod 2) :=
    (Module.finBasis (ZMod 2) W).repr.toEquiv.trans Finsupp.equivFunOnFinite
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    hW.finrank_eq]

/-- Every generator `W` in `Fin n → ZMod 2` satisfies `#(subspaceFinset W) = 2 ^ (n / 2)`. -/
theorem IsGenerator.card_subspaceFinset {n : ℕ} {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hW : IsGenerator n W) : #(subspaceFinset W) = 2 ^ (n / 2) := by
  rw [Papers.arxiv_2608_16321.card_subspaceFinset, hW.card_eq]

/-- For every generator `W`, its ambient orthogonal complement intersected with `evenVecSubspace n`
equals `W`. -/
theorem IsGenerator.orthogonal_inf_evenVecSubspace {n : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hW : IsGenerator n W) :
    (stdBilin n).orthogonal W ⊓ evenVecSubspace n = W := by
  have hle : W ≤ (stdBilin n).orthogonal W ⊓ evenVecSubspace n :=
    le_inf ((isTotallyIsotropicInEven_iff_le_orthogonal W).mp hW.1) hW.1.1
  refine (Submodule.eq_of_le_of_finrank_le hle ?_).symm
  let S : Submodule (ZMod 2) (Fin n → ZMod 2) := W ⊔ Submodule.span (ZMod 2) {allOnesVec n}
  have hsup_orth : (stdBilin n).orthogonal S = (stdBilin n).orthogonal W ⊓ evenVecSubspace n := by
    dsimp only [S]
    rw [LinearMap.BilinForm.orthogonal, Submodule.orthogonalBilin_sup,
      ← LinearMap.BilinForm.orthogonal, ← LinearMap.BilinForm.orthogonal,
      orthogonal_span_allOnesVec]
  have hdim := LinearMap.BilinForm.finrank_orthogonal (nondegenerate_stdBilin n) S
  rw [hsup_orth, Module.finrank_fin_fun] at hdim
  have hWdim := hW.finrank_eq
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨ℓ, rfl⟩ := heven
    have hWle : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) S :=
      Submodule.finrank_mono le_sup_left
    omega
  · have hnotMemV : allOnesVec n ∉ evenVecSubspace n := by
      rw [allOnesVec_mem_evenVecSubspace_iff]
      exact Nat.not_even_iff_odd.mpr hodd
    have hnotMemW : allOnesVec n ∉ W := fun hm ↦ hnotMemV (hW.le_evenVecSubspace hm)
    have hlt : W < S :=
      lt_of_le_of_ne le_sup_left fun heq ↦ hnotMemW <| by
        rw [heq]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have hdim_lt : Module.finrank (ZMod 2) W < Module.finrank (ZMod 2) S :=
      Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨ℓ, rfl⟩ := hodd
    omega

/-! ### Part 3: Half-neighbor regularity outside a generator -/

/-- If `W` is a generator and `x ∈ evenVecSubspace n` lies outside `W`, then `1 ≤ n / 2`. -/
theorem IsGenerator.one_le_div_two_of_mem_sdiff {n : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} {x : Fin n → ZMod 2}
    (hW : IsGenerator n W) (hxV : x ∈ evenVecSubspace n) (hxW : x ∉ W) :
    1 ≤ n / 2 := by
  by_contra! hzero
  have hdim0 : Module.finrank (ZMod 2) W = 0 := by
    rw [hW.finrank_eq]
    omega
  have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hdim0
  have hxorth : x ∈ (stdBilin n).orthogonal W := by
    rw [hWbot, mem_orthogonal_stdBilin_iff]
    intro w hw
    rw [(Submodule.mem_bot (R := ZMod 2)).mp hw]
    simp
  have hxmem : x ∈ (stdBilin n).orthogonal W ⊓ evenVecSubspace n :=
    Submodule.mem_inf.mpr ⟨hxorth, hxV⟩
  rw [hW.orthogonal_inf_evenVecSubspace] at hxmem
  exact hxW hxmem

/-- Every vector `x ∈ evenVecSubspace n` outside a generator `W` has dot product `1` with exactly
`2 ^ (n / 2 - 1)` elements of `W`. -/
theorem IsGenerator.card_filter_dotProduct_eq_one {n : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} {x : Fin n → ZMod 2}
    (hW : IsGenerator n W) (hxV : x ∈ evenVecSubspace n) (hxW : x ∉ W) :
    #{w ∈ subspaceFinset W | x ⬝ᵥ w = 1} = 2 ^ (n / 2 - 1) := by
  have h1 : 1 ≤ n / 2 := hW.one_le_div_two_of_mem_sdiff hxV hxW
  have hxnot_orth : x ∉ (stdBilin n).orthogonal W := fun horth ↦
    hxW (hW.orthogonal_inf_evenVecSubspace ▸ Submodule.mem_inf.mpr ⟨horth, hxV⟩)
  rw [mem_orthogonal_stdBilin_iff] at hxnot_orth
  push Not at hxnot_orth
  obtain ⟨w₀, hw₀W, hw₀_ne⟩ := hxnot_orth
  rw [dotProduct_comm, ← zmod_two_eq_one_iff_ne_zero] at hw₀_ne
  let S₁ := {w ∈ subspaceFinset W | x ⬝ᵥ w = 1}
  let S₀ := {w ∈ subspaceFinset W | x ⬝ᵥ w = 0}
  have hunion : S₁ ∪ S₀ = subspaceFinset W := by
    ext w
    simp only [S₁, S₀, mem_union, mem_filter]
    rcases zmod_two_eq_zero_or_one (x ⬝ᵥ w) with h0 | h1'
    · simp [h0]
    · simp [h1']
  have hdisj : Disjoint S₁ S₀ := by
    rw [Finset.disjoint_left]
    intro w hw1 hw0
    simp only [S₁, S₀, mem_filter] at hw1 hw0
    exact zero_ne_one (hw0.2.symm.trans hw1.2)
  have hbij : #S₁ = #S₀ := by
    refine card_bij (fun w _ ↦ w + w₀) (fun w hw ↦ ?_) (fun u _ v _ huv ↦ ?_) (fun w hw ↦ ?_)
    · simp only [S₁, S₀, mem_filter, mem_subspaceFinset] at hw ⊢
      refine ⟨W.add_mem hw.1 hw₀W, ?_⟩
      rw [dotProduct_add, hw.2, hw₀_ne]
      decide
    · exact add_right_cancel huv
    · simp only [S₁, S₀, mem_filter, mem_subspaceFinset] at hw ⊢
      refine ⟨w + w₀, ⟨W.add_mem hw.1 hw₀W, ?_⟩, ?_⟩
      · rw [dotProduct_add, hw.2, hw₀_ne, zero_add]
      · rw [add_assoc, vec_add_self, add_zero]
  have hsum : #S₁ + #S₀ = #(subspaceFinset W) := by rw [← card_union_of_disjoint hdisj, hunion]
  rw [hW.card_subspaceFinset, ← hbij] at hsum
  have hpow : 2 ^ (n / 2) = 2 * 2 ^ (n / 2 - 1) := by
    conv_lhs => rw [show n / 2 = (n / 2 - 1) + 1 by omega]
    ring
  change #S₁ = 2 ^ (n / 2 - 1)
  omega

/-- Real-valued version of `IsGenerator.card_filter_dotProduct_eq_one` with integer-power exponent
`(n / 2 : ℤ) - 1`. -/
theorem IsGenerator.card_filter_dotProduct_eq_one_real {n : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} {x : Fin n → ZMod 2}
    (hW : IsGenerator n W) (hxV : x ∈ evenVecSubspace n) (hxW : x ∉ W) :
    (#{w ∈ subspaceFinset W | x ⬝ᵥ w = 1} : ℝ) = (2 : ℝ) ^ ((n / 2 : ℤ) - 1) := by
  have h1 : 1 ≤ n / 2 := hW.one_le_div_two_of_mem_sdiff hxV hxW
  rw [hW.card_filter_dotProduct_eq_one hxV hxW, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]
  congr 1
  omega

/-! ### Part 4: Maximum eventown subfamilies and maximum-intersection generators -/

/-- Every eventown family `ℰ` in `Fin n → ZMod 2` is contained in a generator `W`. -/
theorem IsVecEventown.exists_isGenerator_subset {n : ℕ} {ℰ : Finset (Fin n → ZMod 2)}
    (hℰ : IsVecEventown ℰ) :
    ∃ W, IsGenerator n W ∧ (ℰ : Set (Fin n → ZMod 2)) ⊆ W := by
  have hspan_iso : IsTotallyIsotropicInEven n (Submodule.span (ZMod 2) (ℰ : Set _)) := by
    rw [isTotallyIsotropicInEven_iff_le_orthogonal, Submodule.span_le]
    intro x hx
    simp only [SetLike.mem_coe, LinearMap.BilinForm.orthogonal, Submodule.mem_orthogonalBilin_span,
      stdBilin_apply]
    intro y hy
    exact hℰ.dotProduct_eq_zero hy hx
  obtain ⟨W, hW, hle⟩ := hspan_iso.exists_isGenerator_le
  exact ⟨W, hW, Submodule.subset_span.trans hle⟩

/-- `Finset`-inclusion version of `IsVecEventown.exists_isGenerator_subset`. -/
theorem IsVecEventown.exists_isGenerator_subset_subspaceFinset {n : ℕ}
    {ℰ : Finset (Fin n → ZMod 2)} (hℰ : IsVecEventown ℰ) :
    ∃ W, IsGenerator n W ∧ ℰ ⊆ subspaceFinset W := by
  obtain ⟨W, hW, hsub⟩ := hℰ.exists_isGenerator_subset
  exact ⟨W, hW, fun x hx ↦ (mem_subspaceFinset W).mpr (hsub hx)⟩

/-- If `ℰ` is a maximum eventown subfamily of `ℛ` and `W` is any generator containing `ℰ`, then
`ℛ ∩ subspaceFinset W = ℰ`. -/
theorem IsMaxVecEventownSubfamily.inter_subspaceFinset_eq {n : ℕ}
    {ℛ ℰ : Finset (Fin n → ZMod 2)} {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hℰ : IsMaxVecEventownSubfamily ℰ ℛ) (hW : IsGenerator n W)
    (hℰW : (ℰ : Set (Fin n → ZMod 2)) ⊆ W) :
    ℛ ∩ subspaceFinset W = ℰ := by
  have hsub : ℰ ⊆ ℛ ∩ subspaceFinset W := fun x hx ↦
    mem_inter.mpr ⟨hℰ.subset hx, (mem_subspaceFinset W).mpr (hℰW hx)⟩
  have hev : IsVecEventown (ℛ ∩ subspaceFinset W) :=
    hW.isTotallyIsotropicInEven.isVecEventown_subspaceFinset.subset inter_subset_right
  exact (eq_of_subset_of_card_le hsub (hℰ.card_le inter_subset_left hev)).symm

/-- If `ℰ` is a maximum eventown subfamily of `ℛ` and `W` is any generator containing `ℰ`, then
`ℛ \ subspaceFinset W = ℛ \ ℰ`. -/
theorem IsMaxVecEventownSubfamily.sdiff_subspaceFinset_eq {n : ℕ}
    {ℛ ℰ : Finset (Fin n → ZMod 2)} {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hℰ : IsMaxVecEventownSubfamily ℰ ℛ) (hW : IsGenerator n W)
    (hℰW : (ℰ : Set (Fin n → ZMod 2)) ⊆ W) :
    ℛ \ subspaceFinset W = ℛ \ ℰ := by
  ext x
  simp only [mem_sdiff, ← hℰ.inter_subspaceFinset_eq hW hℰW, mem_inter]
  tauto

/-- Every generator `W` containing a maximum eventown subfamily `ℰ` of `ℛ` maximizes
`#(ℛ ∩ subspaceFinset W')` over all generators `W'`. -/
theorem IsMaxVecEventownSubfamily.card_inter_subspaceFinset_le {n : ℕ}
    {ℛ ℰ : Finset (Fin n → ZMod 2)} {W W' : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hℰ : IsMaxVecEventownSubfamily ℰ ℛ) (hW : IsGenerator n W)
    (hℰW : (ℰ : Set (Fin n → ZMod 2)) ⊆ W) (hW' : IsGenerator n W') :
    #(ℛ ∩ subspaceFinset W') ≤ #(ℛ ∩ subspaceFinset W) := by
  rw [hℰ.inter_subspaceFinset_eq hW hℰW]
  exact hℰ.card_le inter_subset_left
    (hW'.isTotallyIsotropicInEven.isVecEventown_subspaceFinset.subset inter_subset_right)

/-- Conversely, if `W` is a generator maximizing `#(ℛ ∩ subspaceFinset W)` among all generators,
then `ℛ ∩ subspaceFinset W` is a maximum eventown subfamily of `ℛ`. -/
theorem isMaxVecEventownSubfamily_inter_of_forall_card_inter_le {n : ℕ}
    {ℛ : Finset (Fin n → ZMod 2)} {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hW : IsGenerator n W)
    (hmax : ∀ W', IsGenerator n W' → #(ℛ ∩ subspaceFinset W') ≤ #(ℛ ∩ subspaceFinset W)) :
    IsMaxVecEventownSubfamily (ℛ ∩ subspaceFinset W) ℛ := by
  refine ⟨inter_subset_left,
    hW.isTotallyIsotropicInEven.isVecEventown_subspaceFinset.subset inter_subset_right,
    fun ℰ' hsub hev ↦ ?_⟩
  obtain ⟨W', hW', hℰ'W'⟩ := hev.exists_isGenerator_subset_subspaceFinset
  exact (card_le_card (subset_inter hsub hℰ'W')).trans (hmax W' hW')

/-! ### Part 5: Set-family ↔ vector-space indicator bridge -/

/-- Map a finite family of subsets of `Fin n` to the corresponding family of modulo-`2`
characteristic vectors in `Fin n → ZMod 2`. -/
def toVecFamily {n : ℕ} (ℱ : Finset (Finset (Fin n))) : Finset (Fin n → ZMod 2) :=
  ℱ.map (Finset.zmodTwoIndicatorEquiv (Fin n)).toEmbedding

/-- Explicit definition of `toVecFamily`. -/
theorem toVecFamily_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    toVecFamily ℱ = ℱ.map (Finset.zmodTwoIndicatorEquiv (Fin n)).toEmbedding :=
  rfl

/-- `toVecFamily` preserves family cardinality. -/
@[simp]
theorem card_toVecFamily {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    #(toVecFamily ℱ) = #ℱ := by
  rw [toVecFamily_def, card_map]

/-- Membership characterization for `toVecFamily`. -/
@[simp, grind =]
theorem mem_toVecFamily {n : ℕ} {ℱ : Finset (Finset (Fin n))} {x : Fin n → ZMod 2} :
    x ∈ toVecFamily ℱ ↔ ∃ A ∈ ℱ, Finset.zmodTwoIndicator A = x := by
  rw [toVecFamily_def, mem_map]
  simp

/-- Subset monotonicity equivalence for `toVecFamily`. -/
@[simp, grind =]
theorem toVecFamily_subset_iff {n : ℕ} {ℱ₁ ℱ₂ : Finset (Finset (Fin n))} :
    toVecFamily ℱ₁ ⊆ toVecFamily ℱ₂ ↔ ℱ₁ ⊆ ℱ₂ := by
  rw [toVecFamily_def, toVecFamily_def, map_subset_map]

/-- `toVecFamily` commutes with finite set intersection. -/
theorem toVecFamily_inter {n : ℕ} (ℱ₁ ℱ₂ : Finset (Finset (Fin n))) :
    toVecFamily (ℱ₁ ∩ ℱ₂) = toVecFamily ℱ₁ ∩ toVecFamily ℱ₂ := by
  simp [toVecFamily_def, map_inter]

/-- `toVecFamily` commutes with finite set difference. -/
theorem toVecFamily_sdiff {n : ℕ} (ℱ₁ ℱ₂ : Finset (Finset (Fin n))) :
    toVecFamily (ℱ₁ \ ℱ₂) = toVecFamily ℱ₁ \ toVecFamily ℱ₂ := by
  simp [toVecFamily_def, map_sdiff]

/-- `toVecFamily` commutes with symmetric difference. -/
theorem toVecFamily_symmDiff {n : ℕ} (ℱ₁ ℱ₂ : Finset (Finset (Fin n))) :
    toVecFamily (symmDiff ℱ₁ ℱ₂) = symmDiff (toVecFamily ℱ₁) (toVecFamily ℱ₂) := by
  simp only [symmDiff_def, toVecFamily_def, map_union, map_sdiff]

/-- Reconstruct a finite family of subsets of `Fin n` from a family of vectors in
`Fin n → ZMod 2` via `(Finset.zmodTwoIndicatorEquiv (Fin n)).symm`. -/
def ofVecFamily {n : ℕ} (𝒜 : Finset (Fin n → ZMod 2)) : Finset (Finset (Fin n)) :=
  𝒜.map (Finset.zmodTwoIndicatorEquiv (Fin n)).symm.toEmbedding

/-- Explicit definition of `ofVecFamily`. -/
theorem ofVecFamily_def {n : ℕ} (𝒜 : Finset (Fin n → ZMod 2)) :
    ofVecFamily 𝒜 = 𝒜.map (Finset.zmodTwoIndicatorEquiv (Fin n)).symm.toEmbedding :=
  rfl

/-- `ofVecFamily` preserves family cardinality. -/
@[simp]
theorem card_ofVecFamily {n : ℕ} (𝒜 : Finset (Fin n → ZMod 2)) :
    #(ofVecFamily 𝒜) = #𝒜 := by
  rw [ofVecFamily_def, card_map]

/-- A subset `A` belongs to `ofVecFamily 𝒜` if and only if its modulo-`2` characteristic vector
belongs to `𝒜`. -/
@[simp, grind =]
theorem mem_ofVecFamily {n : ℕ} {𝒜 : Finset (Fin n → ZMod 2)} {A : Finset (Fin n)} :
    A ∈ ofVecFamily 𝒜 ↔ Finset.zmodTwoIndicator A ∈ 𝒜 := by
  rw [ofVecFamily_def, mem_map_equiv]
  rfl

/-- Subset monotonicity equivalence for `ofVecFamily`. -/
@[simp, grind =]
theorem ofVecFamily_subset_iff {n : ℕ} {𝒜₁ 𝒜₂ : Finset (Fin n → ZMod 2)} :
    ofVecFamily 𝒜₁ ⊆ ofVecFamily 𝒜₂ ↔ 𝒜₁ ⊆ 𝒜₂ := by
  rw [ofVecFamily_def, ofVecFamily_def, map_subset_map]

/-- Left inverse identity `ofVecFamily (toVecFamily ℱ) = ℱ`. -/
@[simp]
theorem ofVecFamily_toVecFamily {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    ofVecFamily (toVecFamily ℱ) = ℱ := by
  ext A
  simp [Finset.zmodTwoIndicator_injective.eq_iff]

/-- Right inverse identity `toVecFamily (ofVecFamily 𝒜) = 𝒜`. -/
@[simp]
theorem toVecFamily_ofVecFamily {n : ℕ} (𝒜 : Finset (Fin n → ZMod 2)) :
    toVecFamily (ofVecFamily 𝒜) = 𝒜 := by
  rw [toVecFamily_def, ofVecFamily_def, map_map]
  simp

/-- The characteristic vector `Finset.zmodTwoIndicator A` lies in `evenVecSubspace n` if and only
if `A` has even cardinality. -/
theorem zmodTwoIndicator_mem_evenVecSubspace_iff {n : ℕ} (A : Finset (Fin n)) :
    Finset.zmodTwoIndicator A ∈ evenVecSubspace n ↔ Even #A := by
  rw [mem_evenVecSubspace, allOnesVec_def, Finset.even_card_iff_dotProduct_one_eq_zero]

/-- Every vector in `toVecFamily ℱ` lies in `evenVecSubspace n` if and only if every member of `ℱ`
has even cardinality. -/
theorem forall_mem_toVecFamily_evenVecSubspace_iff {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    (∀ x ∈ toVecFamily ℱ, x ∈ evenVecSubspace n) ↔ ∀ A ∈ ℱ, Even #A := by
  refine ⟨fun h A hA ↦ (zmodTwoIndicator_mem_evenVecSubspace_iff A).mp
    (h _ (mem_toVecFamily.mpr ⟨A, hA, rfl⟩)), fun h x hx ↦ ?_⟩
  rcases mem_toVecFamily.mp hx with ⟨A, hA, rfl⟩
  exact (zmodTwoIndicator_mem_evenVecSubspace_iff A).mpr (h A hA)

/-- `toVecFamily ℱ` is a vector eventown family if and only if `ℱ` is an eventown set family. -/
theorem isVecEventown_toVecFamily_iff {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    IsVecEventown (toVecFamily ℱ) ↔ ℱ.IsEventown := by
  rw [isVecEventown_iff_forall_dotProduct_eq_zero, Finset.isEventown_iff_forall_even_inter]
  simp [Finset.even_card_inter_iff_dotProduct_eq_zero]

/-- `ofVecFamily 𝒜` is an eventown set family if and only if `𝒜` is a vector eventown family. -/
theorem isEventown_ofVecFamily_iff {n : ℕ} (𝒜 : Finset (Fin n → ZMod 2)) :
    (ofVecFamily 𝒜).IsEventown ↔ IsVecEventown 𝒜 := by
  rw [← isVecEventown_toVecFamily_iff, toVecFamily_ofVecFamily]

/-- `toVecFamily` transports unordered odd-intersection set pairs to odd dot-product edges
`oddVecEdges`. -/
@[simp]
theorem oddVecEdges_toVecFamily {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    oddVecEdges (toVecFamily ℱ) = Finset.oddInterPairs ℱ := by
  suffices h2 : 2 * oddVecEdges (toVecFamily ℱ) = 2 * Finset.oddInterPairs ℱ from
    Nat.mul_left_cancel zero_lt_two h2
  rw [two_mul_oddVecEdges_eq_card_offDiag, Finset.two_mul_oddInterPairs_eq_card_offDiag]
  symm
  refine card_bij (fun p _ ↦ (Finset.zmodTwoIndicator p.1, Finset.zmodTwoIndicator p.2))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
  · rcases mem_filter.mp hp with ⟨hpoff, hpodd⟩
    rcases mem_offDiag.mp hpoff with ⟨hp1, hp2, hne⟩
    refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_toVecFamily.mpr ⟨p.1, hp1, rfl⟩,
      mem_toVecFamily.mpr ⟨p.2, hp2, rfl⟩,
      fun heq ↦ hne (Finset.zmodTwoIndicator_injective heq)⟩,
      Finset.odd_card_inter_iff_dotProduct_eq_one.mp hpodd⟩
  · exact Prod.ext (Finset.zmodTwoIndicator_injective (Prod.mk.inj h).1)
      (Finset.zmodTwoIndicator_injective (Prod.mk.inj h).2)
  · rcases q with ⟨q₁, q₂⟩
    rcases mem_filter.mp hq with ⟨hqoff, hqdot⟩
    rcases mem_offDiag.mp hqoff with ⟨hq1, hq2, hne⟩
    rcases mem_toVecFamily.mp hq1 with ⟨A, hA, rfl⟩
    rcases mem_toVecFamily.mp hq2 with ⟨B, hB, rfl⟩
    refine ⟨(A, B), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hA, hB,
      fun hAB ↦ hne (congrArg Finset.zmodTwoIndicator hAB)⟩,
      Finset.odd_card_inter_iff_dotProduct_eq_one.mpr hqdot⟩, rfl⟩

/-- `ofVecFamily` transports odd dot-product edges `oddVecEdges` to unordered odd-intersection set
pairs `Finset.oddInterPairs`. -/
@[simp]
theorem oddInterPairs_ofVecFamily {n : ℕ} (𝒜 : Finset (Fin n → ZMod 2)) :
    Finset.oddInterPairs (ofVecFamily 𝒜) = oddVecEdges 𝒜 := by
  rw [← oddVecEdges_toVecFamily, toVecFamily_ofVecFamily]

/-- Any family `ℱ` of even-weight vectors in `Fin n → ZMod 2` with `2 ^ (n / 2) < #ℱ` forces
`1 ≤ n / 2`. -/
theorem one_le_div_two_of_gt_two_pow {n : ℕ} {ℱ : Finset (Fin n → ZMod 2)}
    (hℱ : ∀ x ∈ ℱ, x ∈ evenVecSubspace n) (hgt : 2 ^ (n / 2) < #ℱ) :
    1 ≤ n / 2 := by
  by_contra! hlt
  have hsub : ℱ ⊆ subspaceFinset (evenVecSubspace n) :=
    fun x hx ↦ (mem_subspaceFinset (evenVecSubspace n)).mpr (hℱ x hx)
  have hle : #ℱ ≤ #(subspaceFinset (evenVecSubspace n)) := card_le_card hsub
  have hn : n ≤ 1 := by omega
  interval_cases n
  · rw [card_evenVecSubspace_zero] at hle
    omega
  · rw [card_evenVecSubspace le_rfl] at hle
    omega

/-- A family `𝒲` of subsets of `Fin n` is a *set-family generator* if its modulo-`2`
characteristic vectors form a generator subspace of `evenVecSubspace n`. -/
def IsSetGenerator (n : ℕ) (𝒲 : Finset (Finset (Fin n))) : Prop :=
  ∃ W, IsGenerator n W ∧ 𝒲 = ofVecFamily (subspaceFinset W)

/-- Explicit definition of `IsSetGenerator`. -/
theorem isSetGenerator_def (n : ℕ) (𝒲 : Finset (Finset (Fin n))) :
    IsSetGenerator n 𝒲 ↔ ∃ W, IsGenerator n W ∧ 𝒲 = ofVecFamily (subspaceFinset W) :=
  Iff.rfl

/-- Every set-family generator `𝒲` is an eventown family on `Fin n`. -/
theorem IsSetGenerator.isEventown {n : ℕ} {𝒲 : Finset (Finset (Fin n))}
    (h𝒲 : IsSetGenerator n 𝒲) : 𝒲.IsEventown := by
  obtain ⟨W, hW, rfl⟩ := h𝒲
  rw [isEventown_ofVecFamily_iff]
  exact hW.isTotallyIsotropicInEven.isVecEventown_subspaceFinset

/-- Every set-family generator `𝒲` on `Fin n` has cardinality `2 ^ (n / 2)`. -/
theorem IsSetGenerator.card_eq {n : ℕ} {𝒲 : Finset (Finset (Fin n))}
    (h𝒲 : IsSetGenerator n 𝒲) : #𝒲 = 2 ^ (n / 2) := by
  obtain ⟨W, hW, rfl⟩ := h𝒲
  rw [card_ofVecFamily, hW.card_subspaceFinset]

/-- Every extremal eventown family on `Fin n` of size `2 ^ (n / 2)` is a set-family generator. -/
theorem isSetGenerator_of_isEventown_of_card_eq {n : ℕ} {𝒲 : Finset (Finset (Fin n))}
    (hev : 𝒲.IsEventown) (hcard : #𝒲 = 2 ^ (n / 2)) :
    IsSetGenerator n 𝒲 := by
  have hvec : IsVecEventown (toVecFamily 𝒲) := (isVecEventown_toVecFamily_iff 𝒲).mpr hev
  obtain ⟨W, hW, hsub⟩ := hvec.exists_isGenerator_subset_subspaceFinset
  have heq : toVecFamily 𝒲 = subspaceFinset W :=
    eq_of_subset_of_card_le hsub (by rw [hW.card_subspaceFinset, card_toVecFamily, hcard])
  exact ⟨W, hW, by rw [← heq, ofVecFamily_toVecFamily]⟩

/-- The canonical paired-block eventown family `Finset.pairedEventownFamily n` is a set-family
generator for every `n : ℕ`. -/
theorem isSetGenerator_pairedEventownFamily (n : ℕ) :
    IsSetGenerator n (Finset.pairedEventownFamily n) :=
  isSetGenerator_of_isEventown_of_card_eq (Finset.isEventown_pairedEventownFamily n)
    (Finset.card_pairedEventownFamily n)

end Papers.arxiv_2608_16321
