module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell C. Siegel, "The Hydra Map and Numen
   Formalisms for Collatz-Type Problems", arXiv:2601.17030 (v4),
   https://arxiv.org/abs/2601.17030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Papers.arxiv_2601_17030.HydraDefs
public import Papers.arxiv_2601_17030.NumenExtension
public import Papers.arxiv_2601_17030.PAdicRing
public import Papers.arxiv_2601_17030.PadicFourier
public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
public import TauCeti.NumberTheory.LocalField.Different.Basic
public import TauCeti.NumberTheory.LocalField.Different.Trace
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.NormedField
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.RamificationIndex
public import TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.Two

import all Papers.arxiv_2601_17030.PadicFourier
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RingTheory.Valuation.ValuationRing

/-!
# Section 7c: Non-Archimedean Dual Filtration, Adjoint Identity, and Fourier Inversion

Formalizes Section 7c (`Hydra_Map_Formalism.tex:2025-2145`) of Maxwell C. Siegel, *The Hydra Map
and Numen Formalisms for Collatz-Type Problems* (`arXiv:2601.17030v4`), together with repaired
statements and concrete counterexamples documented in the formalization notes:

- `valuationBallAddSubgroup`, `localDualQuot`, `dualBallSubgroup`, `dualBallFinset`,
  `natCard_dualBallSubgroup`, `natCard_dualBallSubgroup_eq_pow_inertiaDegree`,
  `natCard_dualBallSubgroup_eq_rpow_finrank`: Proposition
  `prop:cardinality of neighborhoods of 0 in O_K_ell-hat` (eq. 2042).
- `mulUniformizerPowQuotHom`, `mulUniformizerPowHom`, `mulUniformizerPowHom_surjective`,
  `adjoint_sum_identity`, `adjoint_sum_const`, `adjoint_identity_printed_false`:
  repaired Proposition `prop:adjoint identity` (eq. 2052) and Counterexample to the printed RHS.
- `sum_localAddChar_dualBall`, `sum_localAddChar_dualBall_unramified`: character orthogonality
  on `π^{-n} 𝒪_L / 𝒪_L` for general (possibly ramified) and unramified local fields `L / ℚ_[q]`.
- `fourierInversion_nonarchimedean_general`, `fourierInversion_nonarchimedean_unramified`,
  `fourierInversion_numenExt_general`, `fourierInversion_numenExt_unramified`:
  repaired Proposition `prop:Fourier inversion of non-archimedean X_H probability` (eq. 2063)
  and its instantiation on `numenExt` for general (not necessarily scalar) proper Hydra maps.
- `fourier_inversion_ramified_counterexample`: Counterexample to unshifted eq. (2063) in ramified
  extensions (even with the `v4` normalization `q^{-n[K_ℓ:ℚ_q]/e_{K,ℓ}}`), instantiated on a proper
  centered Hydra map over `ℚ(√2) ↪ ℚ_2(√2)`.
-/
public section
namespace Papers.arxiv_2601_17030
open Filter MeasureTheory Set ValuativeRel IsLocalRing
open PAdicBase (pAdicHaar)
open scoped ENNReal Pointwise ValuativeRel WithZero
/-! ### 1. Pontryagin Dual Filtration and Proposition `prop:cardinality` (L2035–2044) -/
section DualFiltration
variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
private lemma uniformizer_coe_ne_zero {π : 𝒪[L]} (hπ : Irreducible π) : (π : L) ≠ 0 :=
  fun h ↦ hπ.ne_zero (Subtype.ext h)
private lemma normalizedValuationWithZero_eq_exp_of_ne_zero {x : L} (hx : x ≠ 0) :
    TauCeti.normalizedValuationWithZero L x =
      WithZero.exp (TauCeti.normalizedValuation L (Units.mk0 x hx)).toAdd := by
  have hcoe := TauCeti.normalizedValuationWithZero_coe (Units.mk0 x hx)
  rw [Units.val_mk0] at hcoe
  rw [hcoe, WithZero.exp_eq_coe_ofAdd]
  rfl
private lemma mem_valuationBallCarrier_iff_normalizedAbsoluteValue_le {k : ℤ} {x : L} :
    (x = 0 ∨ WithZero.exp k ≤ TauCeti.normalizedValuationWithZero L x) ↔
      TauCeti.normalizedAbsoluteValue L x ≤ (Nat.card 𝓀[L] : ℚ≥0) ^ (-k) := by
  have hq : (1 : ℚ≥0) < Nat.card 𝓀[L] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[L])
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simp only [hx, false_or]
    rw [TauCeti.normalizedAbsoluteValue_apply_ne_zero x hx, zpow_le_zpow_iff_right₀ hq,
      neg_le_neg_iff, normalizedValuationWithZero_eq_exp_of_ne_zero hx, WithZero.exp_le_exp]
variable (L) in
/-- The fractional valuation ball `π^k 𝒪[L] = {x ∈ L | v_L(x) ≥ k}` as an `AddSubgroup L`,
defined directly on `TauCeti` primitives. -/
def valuationBallAddSubgroup (k : ℤ) : AddSubgroup L where
  carrier := {x : L | x = 0 ∨ WithZero.exp k ≤ TauCeti.normalizedValuationWithZero L x}
  zero_mem' := Or.inl rfl
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq,
      mem_valuationBallCarrier_iff_normalizedAbsoluteValue_le] at hx hy ⊢
    exact (TauCeti.isNonarchimedean_normalizedAbsoluteValue x y).trans (max_le hx hy)
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq,
      mem_valuationBallCarrier_iff_normalizedAbsoluteValue_le] at hx ⊢
    have hneg1 : TauCeti.normalizedAbsoluteValue L (-1) = 1 :=
      TauCeti.normalizedAbsoluteValue_coe_unit (-1)
    rwa [← neg_one_mul, map_mul, hneg1, one_mul]
private lemma mem_valuationBallAddSubgroup_iff {k : ℤ} {x : L} :
    x ∈ valuationBallAddSubgroup L k ↔
      x = 0 ∨ WithZero.exp k ≤ TauCeti.normalizedValuationWithZero L x := Iff.rfl
private lemma mem_valuationBallAddSubgroup_iff_normalizedAbsoluteValue_le {k : ℤ} {x : L} :
    x ∈ valuationBallAddSubgroup L k ↔
      TauCeti.normalizedAbsoluteValue L x ≤ (Nat.card 𝓀[L] : ℚ≥0) ^ (-k) :=
  mem_valuationBallCarrier_iff_normalizedAbsoluteValue_le
private lemma mem_valuationBallAddSubgroup_zero_iff {x : L} :
    x ∈ valuationBallAddSubgroup L 0 ↔ x ∈ 𝒪[L] := by
  rw [mem_valuationBallAddSubgroup_iff_normalizedAbsoluteValue_le, neg_zero, zpow_zero,
    TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one]
private lemma coe_valuationBallAddSubgroup_eq_smul_integer {ϖ : Lˣ}
    (hϖ : TauCeti.normalizedValuation L ϖ = .ofAdd 1) (k : ℤ) :
    (valuationBallAddSubgroup L k : Set L) = ((ϖ ^ k : Lˣ) : L) • (𝒪[L] : Set L) := by
  have hq : (Nat.card 𝓀[L] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hϖ_abs : TauCeti.normalizedAbsoluteValue L ((ϖ ^ k : Lˣ) : L) =
      (Nat.card 𝓀[L] : ℚ≥0) ^ (-k) := by
    rw [TauCeti.normalizedAbsoluteValue_coe,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd]
  ext x; rw [SetLike.mem_coe, mem_valuationBallAddSubgroup_iff_normalizedAbsoluteValue_le]
  simp only [Set.mem_smul_set, SetLike.mem_coe,
    TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one]
  refine ⟨fun hx ↦ ⟨((ϖ ^ (-k) : Lˣ) : L) * x, ?_, ?_⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
  · rw [map_mul, TauCeti.normalizedAbsoluteValue_coe,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd, neg_neg]
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq
      (by rw [← zpow_add₀ hq, add_neg_cancel, zpow_zero])
  · rw [smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
      Units.val_one, one_mul]
  · subst hxy; rw [smul_eq_mul, map_mul, hϖ_abs]
    exact mul_le_of_le_one_right (by positivity) hy
private lemma image_maximalIdeal_pow_eq_valuationBallAddSubgroup (k : ℕ) :
    ((↑) : 𝒪[L] → L) '' ↑(𝓂[L] ^ k) = (valuationBallAddSubgroup L k : Set L) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  rw [hϖ.image_maximalIdeal_pow_eq_smul k,
    coe_valuationBallAddSubgroup_eq_smul_integer (TauCeti.normalizedValuation_irreducible hϖ) k,
    zpow_natCast, Units.val_pow_eq_pow_val]; rfl
private lemma mem_valuationBall_mul_zpow_iff {π : 𝒪[L]} (hπ : Irreducible π) (m k : ℤ) (x : L) :
    (π : L) ^ m * x ∈ valuationBallAddSubgroup L k ↔ x ∈ valuationBallAddSubgroup L (k - m) := by
  have hq0 : (Nat.card 𝓀[L] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hπa : TauCeti.normalizedAbsoluteValue L ((π : L) ^ m) = (Nat.card 𝓀[L] : ℚ≥0) ^ (-m) := by
    rw [map_zpow₀, TauCeti.normalizedAbsoluteValue_irreducible hπ, inv_zpow', zpow_neg]
  rw [mem_valuationBallAddSubgroup_iff_normalizedAbsoluteValue_le,
    mem_valuationBallAddSubgroup_iff_normalizedAbsoluteValue_le, map_mul, hπa]
  have hpos : (0 : ℚ≥0) < (Nat.card 𝓀[L] : ℚ≥0) ^ (-m) := zpow_pos (Nat.cast_pos.mpr Nat.card_pos) _
  rw [show (Nat.card 𝓀[L] : ℚ≥0) ^ (-k) = (Nat.card 𝓀[L] : ℚ≥0) ^ (-m) *
      (Nat.card 𝓀[L] : ℚ≥0) ^ (-(k - m)) by rw [← zpow_add₀ hq0]; congr 1; ring,
    mul_le_mul_iff_right₀ hpos]
private lemma valuationBall_mono_of_le {a b : ℤ} (hab : a ≤ b) :
    valuationBallAddSubgroup L b ≤ valuationBallAddSubgroup L a := fun x hx ↦ by
  rw [mem_valuationBallAddSubgroup_iff_normalizedAbsoluteValue_le] at hx ⊢
  have hq : (1 : ℚ≥0) ≤ Nat.card 𝓀[L] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[L]).le
  exact hx.trans (zpow_le_zpow_right₀ hq (neg_le_neg hab))
private lemma isOpen_valuationBall_local (k : ℤ) :
    IsOpen (valuationBallAddSubgroup L k : Set L) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := L) (.ofAdd 1)
  rw [coe_valuationBallAddSubgroup_eq_smul_integer hϖ k]
  exact Valuation.isOpen_integer.smul₀ ((ϖ ^ k : Lˣ).ne_zero)
variable (L) in
/-- The Pontryagin dual quotient `𝒪̂_L = L ⧸ 𝒪[L]` (Section 7c, L2039). -/
abbrev localDualQuot : Type _ := L ⧸ (𝒪[L].toAddSubgroup)
variable (L) in
/-- The `n`-th dual filtration subgroup `G_n = π^{-n} 𝒪[L] / 𝒪[L] ≤ L ⧸ 𝒪[L]`. -/
noncomputable def dualBallSubgroup (n : ℕ) : AddSubgroup (localDualQuot L) :=
  (valuationBallAddSubgroup L (-(n : ℤ))).map (QuotientAddGroup.mk' 𝒪[L].toAddSubgroup)
/-- A coset `mk x ∈ L ⧸ 𝒪[L]` lies in `G_n` iff `x ∈ π^{-n} 𝒪[L]`. -/
@[simp] theorem mem_dualBallSubgroup_mk_iff (n : ℕ) (x : L) :
    (QuotientAddGroup.mk x : localDualQuot L) ∈ dualBallSubgroup L n ↔
      x ∈ valuationBallAddSubgroup L (-(n : ℤ)) := by
  simp only [dualBallSubgroup, AddSubgroup.mem_map, QuotientAddGroup.mk'_apply]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hO : x - y ∈ 𝒪[L] := by
    have hsub : -x + y ∈ 𝒪[L] := QuotientAddGroup.eq.mp hyx.symm
    simpa [sub_eq_add_neg, add_comm] using neg_mem hsub
  have hdiff : x - y ∈ valuationBallAddSubgroup L (-(n : ℤ)) :=
    valuationBall_mono_of_le (by omega : -(n : ℤ) ≤
      0) (mem_valuationBallAddSubgroup_zero_iff.mpr hO)
  simpa [sub_add_cancel] using (valuationBallAddSubgroup L (-(n : ℤ))).add_mem hdiff hy
/-- Any representative `Quotient.out t` of `t ∈ G_n` lies in `π^{-n} 𝒪[L]`. -/
theorem out_mem_valuationBall_of_mem_dualBallSubgroup {n : ℕ} {t : localDualQuot L}
    (ht : t ∈ dualBallSubgroup L n) :
    Quotient.out t ∈ valuationBallAddSubgroup L (-(n : ℤ)) := by
  rw [← mem_dualBallSubgroup_mk_iff n]; simpa only [Quotient.out_eq] using ht
/-- Monotonicity of the dual filtration: `G_m ≤ G_n` whenever `m ≤ n`. -/
theorem dualBallSubgroup_mono {m n : ℕ} (hmn : m ≤ n) :
    dualBallSubgroup L m ≤ dualBallSubgroup L n := fun t ht ↦ by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [mem_dualBallSubgroup_mk_iff] at ht ⊢; exact valuationBall_mono_of_le (by omega) ht
/-- At `n = 0`, `G_0 = {0} ≤ L ⧸ 𝒪[L]`. -/
@[simp] theorem dualBallSubgroup_zero : dualBallSubgroup L 0 = ⊥ := by
  ext t; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [AddSubgroup.mem_bot, mem_dualBallSubgroup_mk_iff, Nat.cast_zero, neg_zero,
    mem_valuationBallAddSubgroup_zero_iff, QuotientAddGroup.eq_zero_iff, Subring.mem_toAddSubgroup]
/-- Multiplication by `π^m` descends to an additive endomorphism of `L ⧸ 𝒪[L]`. -/
noncomputable def mulUniformizerPowQuotHom (π : 𝒪[L]) (m : ℕ) :
    localDualQuot L →+ localDualQuot L :=
  QuotientAddGroup.lift 𝒪[L].toAddSubgroup
    ((QuotientAddGroup.mk' 𝒪[L].toAddSubgroup).comp (AddMonoidHom.mulLeft ((π : L) ^ m)))
    fun _ hx ↦ (QuotientAddGroup.eq_zero_iff _).mpr
      (Subring.mem_toAddSubgroup.mpr (mul_mem (pow_mem π.2 m) (Subring.mem_toAddSubgroup.mp hx)))
omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
@[simp] theorem mulUniformizerPowQuotHom_mk (π : 𝒪[L]) (m : ℕ) (x : L) :
    mulUniformizerPowQuotHom π m (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ((π : L) ^ m * x) := by
  unfold mulUniformizerPowQuotHom; rfl
/-- Canonical right inverse (section) of `mulUniformizerPowQuotHom π m` on `L ⧸ 𝒪[L]`, mapping
`s` to `mk (π^{-m} * out s)`. -/
noncomputable def mulUniformizerPowSection (π : 𝒪[L]) (m : ℕ) (s : localDualQuot L) :
    localDualQuot L := QuotientAddGroup.mk ((π : L) ^ (-(m : ℤ)) * Quotient.out s)
/-- `mulUniformizerPowQuotHom π m` maps `G_n` into `G_{n - m}` for `m ≤ n`. -/
theorem mulUniformizerPowQuotHom_mem_dualBallSubgroup {π : 𝒪[L]} (hπ : Irreducible π)
    {m n : ℕ} (hmn : m ≤ n) {t : localDualQuot L} (ht : t ∈ dualBallSubgroup L n) :
    mulUniformizerPowQuotHom π m t ∈ dualBallSubgroup L (n - m) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [mem_dualBallSubgroup_mk_iff] at ht
  rw [mulUniformizerPowQuotHom_mk, mem_dualBallSubgroup_mk_iff]
  have h1 : (π : L) ^ (m : ℤ) * x ∈ valuationBallAddSubgroup L (-((n - m : ℕ) : ℤ)) := by
    rw [mem_valuationBall_mul_zpow_iff hπ, show -((n - m : ℕ) : ℤ) - (m : ℤ) = -(n : ℤ) by omega]
    exact ht
  simpa only [zpow_natCast] using h1
/-- Kernel characterization of `mulUniformizerPowQuotHom π m` on `L ⧸ 𝒪[L]`. -/
theorem mulUniformizerPowQuotHom_eq_zero_iff {π : 𝒪[L]} (hπ : Irreducible π) (m : ℕ)
    (t : localDualQuot L) : mulUniformizerPowQuotHom π m t = 0 ↔ t ∈ dualBallSubgroup L m := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [mulUniformizerPowQuotHom_mk, QuotientAddGroup.eq_zero_iff, mem_dualBallSubgroup_mk_iff]
  have h1 : (π : L) ^ (m : ℤ) * x ∈ valuationBallAddSubgroup L 0 ↔
      x ∈ valuationBallAddSubgroup L (-(m : ℤ)) := by
        rw [mem_valuationBall_mul_zpow_iff hπ, zero_sub]
  simpa only [mem_valuationBallAddSubgroup_zero_iff, zpow_natCast,
    Subring.mem_toAddSubgroup] using h1
/-- `mulUniformizerPowSection π m` maps `G_{n - m}` into `G_n` for `m ≤ n`. -/
theorem mulUniformizerPowSection_mem {π : 𝒪[L]} (hπ : Irreducible π) {m n : ℕ} (hmn : m ≤ n)
    {s : localDualQuot L} (hs : s ∈ dualBallSubgroup L (n - m)) :
    mulUniformizerPowSection π m s ∈ dualBallSubgroup L n := by
  rw [mulUniformizerPowSection, mem_dualBallSubgroup_mk_iff, mem_valuationBall_mul_zpow_iff hπ,
    show -(n : ℤ) - -(m : ℤ) = -((n - m : ℕ) : ℤ) by omega]
  exact out_mem_valuationBall_of_mem_dualBallSubgroup hs
omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- `mulUniformizerPowSection π m` is a right inverse to `mulUniformizerPowQuotHom π m`. -/
theorem mulUniformizerPowQuotHom_section {π : 𝒪[L]} (hπ : Irreducible π) (m : ℕ)
    (s : localDualQuot L) : mulUniformizerPowQuotHom π m (mulUniformizerPowSection π m s) = s := by
  rw [mulUniformizerPowSection, mulUniformizerPowQuotHom_mk, ← zpow_natCast, ← mul_assoc,
    ← zpow_add₀ (uniformizer_coe_ne_zero hπ), add_neg_cancel, zpow_zero, one_mul]
  exact Quotient.out_eq s
/-- Restriction of multiplication by `π^m` to `G_n →+ G_{n - m}` for `m ≤ n`. -/
noncomputable def mulUniformizerPowHom {π : 𝒪[L]} (hπ : Irreducible π) {m n : ℕ} (hmn : m ≤ n) :
    dualBallSubgroup L n →+ dualBallSubgroup L (n - m) where
  toFun t := ⟨mulUniformizerPowQuotHom π m t.1,
    mulUniformizerPowQuotHom_mem_dualBallSubgroup hπ hmn t.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
/-- Multiplication by `π^m : G_n →+ G_{n - m}` is surjective for `m ≤ n`. -/
theorem mulUniformizerPowHom_surjective {π : 𝒪[L]} (hπ : Irreducible π) {m n : ℕ} (hmn : m ≤ n) :
    Function.Surjective (mulUniformizerPowHom hπ hmn) := fun s ↦
  ⟨⟨mulUniformizerPowSection π m s.1, mulUniformizerPowSection_mem hπ hmn s.2⟩,
    Subtype.ext (mulUniformizerPowQuotHom_section hπ m s.1)⟩
/-- The kernel of `mulUniformizerPowHom hπ hmn : G_n →+ G_{n - m}` is canonically isomorphic
to `G_m`. -/
noncomputable def mulUniformizerPowHom_kerEquiv {π : 𝒪[L]} (hπ : Irreducible π) {m n : ℕ}
    (hmn : m ≤ n) : (mulUniformizerPowHom hπ hmn).ker ≃+ dualBallSubgroup L m where
  toFun x := ⟨x.1.1, (mulUniformizerPowQuotHom_eq_zero_iff hπ m x.1.1).mp
    (congr_arg Subtype.val x.2)⟩
  invFun r := ⟨⟨r.1, dualBallSubgroup_mono hmn r.2⟩,
    Subtype.ext ((mulUniformizerPowQuotHom_eq_zero_iff hπ m r.1).mpr r.2)⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
private noncomputable def dualBallSubgroupSuccEquiv {π : 𝒪[L]} (hπ : Irreducible π) (k : ℕ) :
    dualBallSubgroup L (k + 1) ≃ dualBallSubgroup L k × dualBallSubgroup L 1 where
  toFun t :=
    let s : localDualQuot L := mulUniformizerPowQuotHom π 1 t.1
    have hs : s ∈ dualBallSubgroup L k := by
      simpa using mulUniformizerPowQuotHom_mem_dualBallSubgroup hπ (Nat.le_add_left 1 k) t.2
    (⟨s, hs⟩, ⟨t.1 - mulUniformizerPowSection π 1 s,
      (mulUniformizerPowQuotHom_eq_zero_iff hπ 1 _).mp
        (by rw [map_sub, mulUniformizerPowQuotHom_section hπ 1 s, sub_self])⟩)
  invFun p := ⟨mulUniformizerPowSection π 1 p.1.1 + p.2.1,
    (dualBallSubgroup L (k + 1)).add_mem
      (mulUniformizerPowSection_mem hπ (Nat.le_add_left 1 k) (by simp [p.1.2]))
      (dualBallSubgroup_mono (Nat.le_add_left 1 k) p.2.2)⟩
  left_inv t := Subtype.ext (add_sub_cancel _ _)
  right_inv p := by
    have hmul : mulUniformizerPowQuotHom π 1 (mulUniformizerPowSection π 1 p.1.1 + p.2.1) = p.1.1 :=
      by rw [map_add, mulUniformizerPowQuotHom_section hπ 1,
        (mulUniformizerPowQuotHom_eq_zero_iff hπ 1 _).mpr p.2.2, add_zero]
    exact Prod.ext (Subtype.ext hmul) (Subtype.ext (by simp [hmul]))
private noncomputable def residueFieldEquivDualBallOne {π : 𝒪[L]} (hπ : Irreducible π) :
    (𝒪[L] ⧸ (𝓂[L].toAddSubgroup)) ≃+ dualBallSubgroup L 1 := by
  let φ : 𝒪[L] →+ dualBallSubgroup L 1 :=
    { toFun := fun a ↦ ⟨QuotientAddGroup.mk ((π : L)⁻¹ * (a : L)), by
        rw [mem_dualBallSubgroup_mk_iff]
        have h1 : (π : L) ^ (-1 : ℤ) * (a : L) ∈ valuationBallAddSubgroup L (-1 : ℤ) := by
          rw [mem_valuationBall_mul_zpow_iff hπ, sub_self, mem_valuationBallAddSubgroup_zero_iff]
          exact a.2
        simpa only [zpow_neg_one, Nat.cast_one] using h1⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b ↦ Subtype.ext (by
        change QuotientAddGroup.mk ((π : L)⁻¹ * ((a : L) + (b : L))) =
          QuotientAddGroup.mk ((π : L)⁻¹ * (a : L)) + QuotientAddGroup.mk ((π : L)⁻¹ * (b : L))
        rw [mul_add]; rfl) }
  have hsurj : Function.Surjective φ := fun t ↦ by
    let x : L := Quotient.out t.1
    have hπx : (π : L) * x ∈ 𝒪[L] := by
      have h1 : (π : L) ^ (1 : ℤ) * x ∈ valuationBallAddSubgroup L 0 := by
        rw [mem_valuationBall_mul_zpow_iff hπ, zero_sub]
        simpa using out_mem_valuationBall_of_mem_dualBallSubgroup t.2
      rw [zpow_one, mem_valuationBallAddSubgroup_zero_iff] at h1; exact h1
    refine ⟨⟨(π : L) * x, hπx⟩, Subtype.ext ?_⟩
    change QuotientAddGroup.mk ((π : L)⁻¹ * ((π : L) * x)) = t.1
    rw [inv_mul_cancel_left₀ (uniformizer_coe_ne_zero hπ)]; exact Quotient.out_eq t.1
  have hker : φ.ker = 𝓂[L].toAddSubgroup := by
    ext a
    simp only [AddMonoidHom.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero,
      Submodule.mem_toAddSubgroup]
    change QuotientAddGroup.mk ((π : L)⁻¹ * (a : L)) = (0 : localDualQuot L) ↔ a ∈ 𝓂[L]
    rw [QuotientAddGroup.eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
    refine ⟨fun ha ↦ ⟨⟨(π : L)⁻¹ * (a : L), ha⟩, Subtype.ext ?_⟩, fun ⟨b, hb⟩ ↦ ?_⟩
    · change (a : L) = (π : L) * ((π : L)⁻¹ * (a : L))
      rw [mul_inv_cancel_left₀ (uniformizer_coe_ne_zero hπ)]
    · rw [congr_arg Subtype.val hb, Subring.coe_mul,
        inv_mul_cancel_left₀ (uniformizer_coe_ne_zero hπ)]; exact b.2
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)
variable (L) in
/-- Every dual filtration subgroup `G_n = π^{-n} 𝒪[L] / 𝒪[L]` is finite. -/
theorem dualBallSubgroup_finite (n : ℕ) : Finite (dualBallSubgroup L n) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have h1 : Finite (dualBallSubgroup L 1) := by
    have : Finite (𝒪[L] ⧸ 𝓂[L].toAddSubgroup) := inferInstanceAs (Finite 𝓀[L])
    exact Finite.of_equiv _ (residueFieldEquivDualBallOne hπ).toEquiv
  induction n with
  | zero =>
    have : Subsingleton (dualBallSubgroup L 0) := by rw [dualBallSubgroup_zero]; infer_instance
    infer_instance
  | succ k ih => exact Finite.of_equiv _ (dualBallSubgroupSuccEquiv hπ k).symm
variable (L) in
/-- Proposition `prop:cardinality of neighborhoods of 0 in O_K_ell-hat` (residue-field form):
`|G_n| = |𝓀[L]|^n`. -/
theorem natCard_dualBallSubgroup (n : ℕ) :
    Nat.card (dualBallSubgroup L n) = (Nat.card 𝓀[L]) ^ n := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have hcard1 : Nat.card (dualBallSubgroup L 1) = Nat.card 𝓀[L] := by
    rw [← Nat.card_congr (residueFieldEquivDualBallOne hπ).toEquiv]; rfl
  induction n with
  | zero => rw [pow_zero, dualBallSubgroup_zero]; exact Nat.card_unique
  | succ k ih =>
    rw [Nat.card_congr (dualBallSubgroupSuccEquiv hπ k), Nat.card_prod, ih, hcard1, pow_succ]
variable (L) in
/-- Finite set of elements of `G_n = π^{-n} 𝒪[L] / 𝒪[L] ⊆ L ⧸ 𝒪[L]`. -/
noncomputable def dualBallFinset (n : ℕ) : Finset (localDualQuot L) :=
  let _ : Finite (dualBallSubgroup L n) := dualBallSubgroup_finite L n
  (Set.toFinite (dualBallSubgroup L n : Set (localDualQuot L))).toFinset
@[simp] theorem mem_dualBallFinset {n : ℕ} {t : localDualQuot L} :
    t ∈ dualBallFinset L n ↔ t ∈ dualBallSubgroup L n := by simp [dualBallFinset]
@[simp] theorem card_dualBallFinset (n : ℕ) :
    (dualBallFinset L n).card = Nat.card (dualBallSubgroup L n) := by
  rw [← Set.ncard_coe_finset,
    show (dualBallFinset L n : Set (localDualQuot L)) = dualBallSubgroup L n by
      ext t; simp [mem_dualBallFinset]]
  exact (Nat.card_coe_set_eq (dualBallSubgroup L n : Set (localDualQuot L))).symm
@[simp] theorem dualBallFinset_zero : dualBallFinset L 0 = {0} := by
  ext t; simp [mem_dualBallFinset, dualBallSubgroup_zero]
variable (L) in
/-- Cardinality of `G_n` over `ℚ_[q]` in terms of inertia degree: `|G_n| = q^{n f(L/ℚ_q)}`. -/
theorem natCard_dualBallSubgroup_eq_pow_inertiaDegree (q : ℕ) [Fact q.Prime] [Algebra ℚ_[q] L]
    [ValuativeExtension ℚ_[q] L] (n : ℕ) :
    Nat.card (dualBallSubgroup L n) = q ^ (n * TauCeti.inertiaDegree ℚ_[q] L) := by
  rw [natCard_dualBallSubgroup L n, TauCeti.natCard_residueField ℚ_[q] L,
    Padic.natCard_residueField q, ← pow_mul, mul_comm]
variable (L) in
/-- Proposition `prop:cardinality of neighborhoods of 0 in O_K_ell-hat` (eq. 2042):
`|G_n| = (q^{n / e(L/ℚ_q)})^{[L : ℚ_q]}`. -/
theorem natCard_dualBallSubgroup_eq_rpow_finrank (q : ℕ) [Fact q.Prime] [Algebra ℚ_[q] L]
    [ValuativeExtension ℚ_[q] L] (n : ℕ) :
    (Nat.card (dualBallSubgroup L n) : ℝ) =
      ((q : ℝ) ^ ((n : ℝ) / (TauCeti.ramificationIndex ℚ_[q] L : ℝ))) ^
        (Module.finrank ℚ_[q] L) := by
  have he_pos : (0 : ℝ) < (TauCeti.ramificationIndex ℚ_[q] L : ℝ) :=
    Nat.cast_pos.mpr TauCeti.ramificationIndex_pos
  have hef : (Module.finrank ℚ_[q] L : ℝ) =
      (TauCeti.ramificationIndex ℚ_[q] L : ℝ) * (TauCeti.inertiaDegree ℚ_[q] L : ℝ) := by
    exact_mod_cast (TauCeti.ramificationIndex_mul_inertiaDegree ℚ_[q] L).symm
  rw [natCard_dualBallSubgroup_eq_pow_inertiaDegree L q n, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg q), hef,
    show (n : ℝ) / (TauCeti.ramificationIndex ℚ_[q] L : ℝ) *
        ((TauCeti.ramificationIndex ℚ_[q] L : ℝ) * (TauCeti.inertiaDegree ℚ_[q] L : ℝ)) =
      ((n * TauCeti.inertiaDegree ℚ_[q] L : ℕ) : ℝ) by
      push_cast; field_simp [he_pos.ne'], Real.rpow_natCast]; norm_cast
end DualFiltration
/-! ### 2. Repaired Proposition `prop:adjoint identity` (L2046–2054) & Counterexample -/
section AdjointIdentity
variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
/-- Repaired Proposition `prop:adjoint identity` (eq. 2052): for `m ≤ n`, any uniformizer `π`,
any section `σ` of multiplication by `π^m` mapping `G_{n - m}` into `G_n`, and any functions
`fHat, gHat : L ⧸ 𝒪[L] → A` into a semiring `A`:
`∑_{t ∈ G_n} fHat(π^m t) * gHat(t) = ∑_{s ∈ G_{n - m}} fHat(s) * ∑_{r ∈ G_m} gHat(σ s + r)`. -/
theorem adjoint_sum_identity {π : 𝒪[L]} (hπ : Irreducible π) {m n : ℕ} (hmn : m ≤ n)
    {A : Type*} [NonUnitalNonAssocSemiring A] (fHat gHat : localDualQuot L → A)
    (σ : localDualQuot L → localDualQuot L)
    (hσ_mem : ∀ s ∈ dualBallSubgroup L (n - m), σ s ∈ dualBallSubgroup L n)
    (hσ_right : ∀ s ∈ dualBallSubgroup L (n - m), mulUniformizerPowQuotHom π m (σ s) = s) :
    ∑ t ∈ dualBallFinset L n, fHat (mulUniformizerPowQuotHom π m t) * gHat t =
      ∑ s ∈ dualBallFinset L (n - m), fHat s * ∑ r ∈ dualBallFinset L m, gHat (σ s + r) := by
  simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun t ↦ (mulUniformizerPowQuotHom π m t, t - σ (mulUniformizerPowQuotHom π m t)))
    (fun p ↦ σ p.1 + p.2) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have hs := mulUniformizerPowQuotHom_mem_dualBallSubgroup hπ hmn (mem_dualBallFinset.mp ht)
    rw [Finset.mem_product, mem_dualBallFinset, mem_dualBallFinset]
    exact ⟨hs, (mulUniformizerPowQuotHom_eq_zero_iff hπ m _).mp (by
      rw [map_sub, hσ_right _ hs, sub_self])⟩
  · intro p hp; rw [Finset.mem_product, mem_dualBallFinset, mem_dualBallFinset] at hp
    exact mem_dualBallFinset.mpr
      ((dualBallSubgroup L n).add_mem (hσ_mem p.1 hp.1) (dualBallSubgroup_mono hmn hp.2))
  · intro t _; simp [add_sub_cancel]
  · intro p hp; rw [Finset.mem_product, mem_dualBallFinset, mem_dualBallFinset] at hp
    have hmul : mulUniformizerPowQuotHom π m (σ p.1 + p.2) = p.1 := by
      rw [map_add, hσ_right p.1 hp.1, (mulUniformizerPowQuotHom_eq_zero_iff hπ m p.2).mpr hp.2,
        add_zero]
    exact Prod.ext hmul (by rw [hmul, add_sub_cancel_left])
  · intro t _; dsimp only; rw [add_sub_cancel]
/-- Special case of repaired `prop:adjoint identity` used at L2140 (`gHat ≡ 1`):
`∑_{t ∈ G_n} hHat(π^m t) = |G_m| * ∑_{s ∈ G_{n - m}} hHat(s)`. -/
theorem adjoint_sum_const {π : 𝒪[L]} (hπ : Irreducible π) {m n : ℕ} (hmn : m ≤ n)
    (hHat : localDualQuot L → ℂ) :
    ∑ t ∈ dualBallFinset L n, hHat (mulUniformizerPowQuotHom π m t) =
      (Nat.card (dualBallSubgroup L m) : ℂ) * ∑ s ∈ dualBallFinset L (n - m), hHat s := by
  have h := adjoint_sum_identity hπ hmn hHat (fun _ ↦ (1 : ℂ)) (mulUniformizerPowSection π m)
    (fun _ hs ↦ mulUniformizerPowSection_mem hπ hmn hs)
    (fun s _ ↦ mulUniformizerPowQuotHom_section hπ m s)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul, card_dualBallFinset] at h
  rw [h, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Counterexample to the printed eq. (2052) of `prop:adjoint identity` (`v4`, L2046–2054): on
`L = ℚ_[2]` at `n = m = 1`, `π = 2`, `fHat = 1_{0}`, `gHat = 1_{1/2 + ℤ_2}`, the LHS equals `1`
whereas the printed RHS (with `fHat` and `gHat` swapped) equals `0`. -/
theorem adjoint_identity_printed_false :
    let π : 𝒪[ℚ_[2]] := (2 : 𝒪[ℚ_[2]])
    let t₁ : localDualQuot ℚ_[2] := QuotientAddGroup.mk ((2 : ℚ_[2])⁻¹)
    let fHat : localDualQuot ℚ_[2] → ℂ := Set.indicator {0} 1
    let gHat : localDualQuot ℚ_[2] → ℂ := Set.indicator {t₁} 1
    Irreducible π ∧
      (∑ t ∈ dualBallFinset ℚ_[2] 1, fHat (mulUniformizerPowQuotHom π 1 t) * gHat t) ≠
        (∑ t ∈ dualBallFinset ℚ_[2] (1 - 1),
          (∑ s ∈ dualBallFinset ℚ_[2] 1, fHat (s + mulUniformizerPowSection π 1 t)) * gHat t) := by
  classical
  intro π t₁ fHat gHat
  have hπ : Irreducible π := TauCeti.Padic.irreducible_natCast_self 2
  have hnorm2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
    simpa only [Nat.cast_ofNat] using Padic.norm_p (p := 2)
  have ht₁_ne : t₁ ≠ 0 := fun h0 ↦ by
    have hmem : (2 : ℚ_[2])⁻¹ ∈ 𝒪[ℚ_[2]] := (QuotientAddGroup.eq_zero_iff _).mp h0
    rw [Padic.integerRing_eq_subring, PadicInt.mem_subring_iff, norm_inv, hnorm2] at hmem
    norm_num at hmem
  have ht₁_mem : t₁ ∈ dualBallFinset ℚ_[2] 1 := by
    rw [mem_dualBallFinset, mem_dualBallSubgroup_mk_iff,
      mem_valuationBallAddSubgroup_iff_normalizedAbsoluteValue_le]
    have hnorm : (TauCeti.normalizedAbsoluteValue ℚ_[2] (2 : ℚ_[2])⁻¹ : ℝ) = 2 := by
      rw [show (TauCeti.normalizedAbsoluteValue ℚ_[2] (2 : ℚ_[2])⁻¹ : ℝ) =
        (((TauCeti.normalizedAbsoluteValue ℚ_[2] (2 : ℚ_[2])⁻¹ : ℚ≥0) : NNReal) : ℝ) from rfl,
        Padic.normalizedAbsoluteValue_eq_nnnorm, coe_nnNorm, norm_inv, hnorm2, inv_inv]
    have hle : (TauCeti.normalizedAbsoluteValue ℚ_[2] (2 : ℚ_[2])⁻¹ : ℝ) ≤
        ((Nat.card 𝓀[ℚ_[2]] : ℚ≥0) ^ (-(-(1 : ℤ))) : ℚ≥0) := by
      rw [hnorm, Padic.natCard_residueField 2]; norm_num
    exact_mod_cast hle
  have h0_mem : (0 : localDualQuot ℚ_[2]) ∈ dualBallFinset ℚ_[2] 1 :=
    mem_dualBallFinset.mpr (zero_mem _)
  have hG1 : dualBallFinset ℚ_[2] 1 = {0, t₁} := by
    have hcard : (dualBallFinset ℚ_[2] 1).card = 2 := by
      rw [card_dualBallFinset, natCard_dualBallSubgroup, Padic.natCard_residueField 2, pow_one]
    have hsub : ({0, t₁} : Finset (localDualQuot ℚ_[2])) ⊆ dualBallFinset ℚ_[2] 1 := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair ht₁_ne.symm])).symm
  have hRHS : (∑ t ∈ dualBallFinset ℚ_[2] (1 - 1),
      (∑ s ∈ dualBallFinset ℚ_[2] 1, fHat (s + mulUniformizerPowSection π 1 t)) * gHat t) = 0 := by
    simp only [Nat.sub_self, dualBallFinset_zero, Finset.sum_singleton, gHat,
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr ht₁_ne.symm), mul_zero]
  have hsum_g : ∑ t ∈ dualBallFinset ℚ_[2] 1, fHat 0 * gHat t = 1 := by
    rw [hG1, Finset.sum_pair ht₁_ne.symm]
    simp only [fHat, gHat, Set.indicator_of_mem (Set.mem_singleton (0 : localDualQuot ℚ_[2])),
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr ht₁_ne.symm),
      Set.indicator_of_mem (Set.mem_singleton t₁), Pi.one_apply]; norm_num
  have hLHS : (∑ t ∈ dualBallFinset ℚ_[2] 1,
      fHat (mulUniformizerPowQuotHom π 1 t) * gHat t) = 1 := by
    rw [Finset.sum_congr rfl fun t ht ↦ by
      rw [(mulUniformizerPowQuotHom_eq_zero_iff hπ 1 t).mpr (mem_dualBallFinset.mp ht)], hsum_g]
  exact ⟨hπ, by rw [hLHS, hRHS]; exact one_ne_zero⟩
end AdjointIdentity
/-! ### 3. Character Orthogonality on `dualBallSubgroup L n` -/
section GenericLocalTrace
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
private lemma isSeparable_gen [CharZero K] : Algebra.IsSeparable K L := by
  have : FiniteDimensional K L := TauCeti.finite_of_valuativeExtension K L
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField
private lemma coe_intTrace_eq_trace_gen [Algebra.IsSeparable K L] (z : 𝒪[L]) :
    ((Algebra.intTrace 𝒪[K] 𝒪[L] z : 𝒪[K]) : K) = Algebra.trace K L (z : L) := by
  have : FiniteDimensional K L := TauCeti.finite_of_valuativeExtension K L
  rw [Algebra.intTrace_eq_trace, TauCeti.coe_trace_integerRing]
private lemma trace_mem_maximalIdeal_pow_of_mem_gen [Algebra.IsSeparable K L]
    {m r : ℕ} {z : 𝒪[L]} (hz : z ∈ 𝓂[L] ^ m)
    (h : TauCeti.ramificationIndex K L * r ≤ m + TauCeti.differentExponent K L) :
    ∃ t ∈ 𝓂[K] ^ r, (t : K) = Algebra.trace K L (z : L) :=
  ⟨Algebra.intTrace 𝒪[K] 𝒪[L] z, TauCeti.intTrace_mem_maximalIdeal_pow_of_mem hz h,
    coe_intTrace_eq_trace_gen z⟩
private lemma exists_mem_maximalIdeal_pow_trace_eq_gen [Algebra.IsSeparable K L]
    (m : ℕ) {t : 𝒪[K]}
    (ht : t ∈ 𝓂[K] ^ ((m + TauCeti.differentExponent K L) / TauCeti.ramificationIndex K L)) :
    ∃ z ∈ 𝓂[L] ^ m, Algebra.trace K L (z : L) = (t : K) := by
  rw [← TauCeti.map_intTrace_maximalIdeal_pow K L m, Submodule.mem_map] at ht
  obtain ⟨z, hz, htr⟩ := ht; exact ⟨z, hz, by rw [← coe_intTrace_eq_trace_gen z, htr]⟩
end GenericLocalTrace
section CharacterOrthogonality
variable {q : ℕ} [Fact q.Prime] {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra ℚ_[q] L] [ValuativeExtension ℚ_[q] L]
private lemma isSeparable_of_padic : Algebra.IsSeparable ℚ_[q] L := isSeparable_gen
private lemma valuationBall_mul_natCast_prime_pow (k : ℕ) (m : ℤ) (y : L) :
    (q : L) ^ k * y ∈ valuationBallAddSubgroup L (m + k * TauCeti.ramificationIndex ℚ_[q] L) ↔
      y ∈ valuationBallAddSubgroup L m := by
  have hqL : (q : L) ≠ 0 := by
    have : (q : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
    simpa only [map_natCast] using (map_ne_zero (algebraMap ℚ_[q] L)).mpr this
  have hqK : Irreducible (q : 𝒪[ℚ_[q]]) := TauCeti.Padic.irreducible_natCast_self q
  have hvq : (TauCeti.normalizedValuation L (Units.mk0 (q : L) hqL)).toAdd =
      (TauCeti.ramificationIndex ℚ_[q] L : ℤ) := by
    have h := TauCeti.normalizedValuation_algebraMap_irreducible (K := ℚ_[q]) (L := L) hqK
    have heq : Units.map (algebraMap ℚ_[q] L : ℚ_[q] →* L)
        (Units.mk0 ((q : 𝒪[ℚ_[q]]) : ℚ_[q])
          (fun h0 ↦ hqK.ne_zero (Subtype.ext h0))) = Units.mk0 (q : L) hqL := by ext; simp
    rw [heq] at h; rw [h, toAdd_ofAdd]
  have hq0 : (Nat.card 𝓀[L] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hqa : TauCeti.normalizedAbsoluteValue L ((q : L) ^ k) =
      (Nat.card 𝓀[L] : ℚ≥0) ^ (-(k * TauCeti.ramificationIndex ℚ_[q] L : ℤ)) := by
    rw [map_pow, TauCeti.normalizedAbsoluteValue_apply_ne_zero _ hqL, hvq, ← zpow_natCast,
      ← zpow_mul]; congr 1; ring
  have hpos : (0 : ℚ≥0) <
      (Nat.card 𝓀[L] : ℚ≥0) ^ (-(k * TauCeti.ramificationIndex ℚ_[q] L : ℤ)) :=
    zpow_pos (Nat.cast_pos.mpr Nat.card_pos) _
  rw [mem_valuationBallAddSubgroup_iff_normalizedAbsoluteValue_le,
    mem_valuationBallAddSubgroup_iff_normalizedAbsoluteValue_le, map_mul, hqa,
    show (Nat.card 𝓀[L] : ℚ≥0) ^ (-(m + k * TauCeti.ramificationIndex ℚ_[q] L : ℤ)) =
      (Nat.card 𝓀[L] : ℚ≥0) ^ (-(k * TauCeti.ramificationIndex ℚ_[q] L : ℤ)) *
        (Nat.card 𝓀[L] : ℚ≥0) ^ (-m) by rw [← zpow_add₀ hq0]; congr 1; ring,
    mul_le_mul_iff_right₀ hpos]
/-- For every `y ∈ 𝔡(L/ℚ_q)⁻¹ = π^{-d} 𝒪[L]`, `Tr_{L/ℚ_q}(y) ∈ 𝒪[ℚ_q]`. -/
theorem trace_mem_integers_of_mem_valuationBall_neg_differentExponent {y : L}
    (hy : y ∈ valuationBallAddSubgroup L (-(TauCeti.differentExponent ℚ_[q] L : ℤ))) :
    Algebra.trace ℚ_[q] L y ∈ 𝒪[ℚ_[q]] := by
  have : Algebra.IsSeparable ℚ_[q] L := isSeparable_of_padic
  set d := TauCeti.differentExponent ℚ_[q] L; set e := TauCeti.ramificationIndex ℚ_[q] L
  have he : 1 ≤ e := TauCeti.ramificationIndex_pos
  have hde : d ≤ d * e := Nat.le_mul_of_pos_right d he
  have hqy : (q : L) ^ d * y ∈ valuationBallAddSubgroup L ((d * e - d : ℕ) : ℤ) := by
    rw [show ((d * e - d : ℕ) : ℤ) = -(d : ℤ) + (d : ℤ) * (e : ℤ) by omega,
      valuationBall_mul_natCast_prime_pow (q := q)]; exact hy
  rw [← SetLike.mem_coe, ← image_maximalIdeal_pow_eq_valuationBallAddSubgroup] at hqy
  obtain ⟨z, hz, hzy⟩ := hqy
  obtain ⟨t, ht_mem, ht_eq⟩ := trace_mem_maximalIdeal_pow_of_mem_gen (K := ℚ_[q]) (L := L) hz
    (by change e * d ≤ (d * e - d) + d; rw [mul_comm e d]; omega)
  have htr_norm : ‖(t : ℚ_[q])‖ ≤ (q : ℝ) ^ (-(d : ℤ)) :=
    (TauCeti.Padic.mem_maximalIdeal_pow_iff_norm_le).mp ht_mem
  rw [ht_eq, hzy, show (q : L) ^ d * y = algebraMap ℚ_[q] L ((q : ℚ_[q]) ^ d) * y by simp,
    ← Algebra.smul_def, map_smul, smul_eq_mul, norm_mul, norm_pow, Padic.norm_p] at htr_norm
  rw [Padic.integerRing_eq_subring, PadicInt.mem_subring_iff]
  have hqpos : (0 : ℝ) < ((q : ℝ)⁻¹) ^ d := by
    have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos; positivity
  rw [show (q : ℝ) ^ (-(d : ℤ)) = ((q : ℝ)⁻¹) ^ d * 1 by
    rw [zpow_neg, zpow_natCast, inv_pow, mul_one]] at htr_norm
  exact le_of_mul_le_mul_left htr_norm hqpos
/-- `localAddChar q L y = 1` whenever `y ∈ π^{-d} 𝒪[L]`. -/
theorem localAddChar_eq_one_of_mem_valuationBall_neg_differentExponent {y : L}
    (hy : y ∈ valuationBallAddSubgroup L (-(TauCeti.differentExponent ℚ_[q] L : ℤ))) :
    localAddChar q L y = 1 := by
  change padicAddChar q (Algebra.trace ℚ_[q] L y) = 1
  apply padicAddChar_eq_one_of_norm_le_one
  have h := trace_mem_integers_of_mem_valuationBall_neg_differentExponent (q := q) hy
  rwa [Padic.integerRing_eq_subring, PadicInt.mem_subring_iff] at h
private lemma exists_mem_valuationBall_trace_eq_inv_prime :
    ∃ w : L,
      w ∈ valuationBallAddSubgroup L (-((TauCeti.differentExponent ℚ_[q] L + 1 : ℕ) : ℤ)) ∧
      Algebra.trace ℚ_[q] L w = (q : ℚ_[q])⁻¹ := by
  have : Algebra.IsSeparable ℚ_[q] L := isSeparable_of_padic
  set d := TauCeti.differentExponent ℚ_[q] L; set e := TauCeti.ramificationIndex ℚ_[q] L
  have he : 0 < e := TauCeti.ramificationIndex_pos
  set m : ℕ := (d + 1) * e - (d + 1)
  have hdiv : (m + d) / e = d := by
    have h1 : m + d = e * d + (e - 1) := by
      have : d + 1 ≤ (d + 1) * e := Nat.le_mul_of_pos_right (d + 1) he
      have : (d + 1) * e = e * d + e := by ring
      omega
    rw [h1, Nat.mul_add_div he, Nat.div_eq_of_lt (by omega), add_zero]
  have hqd_mem : (q : 𝒪[ℚ_[q]]) ^ d ∈ 𝓂[ℚ_[q]] ^ ((m + d) / e) := by
    rw [hdiv, TauCeti.Padic.mem_maximalIdeal_pow_iff_norm_le]; simp [zpow_neg, zpow_natCast]
  obtain ⟨z, hz, htr⟩ := exists_mem_maximalIdeal_pow_trace_eq_gen (K := ℚ_[q]) (L := L) m hqd_mem
  let w : L := ((q : L) ^ (d + 1))⁻¹ * (z : L)
  have hqK_ne : (q : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hqL_ne : (q : L) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero (algebraMap ℚ_[q] L)).mpr hqK_ne
  refine ⟨w, ?_, ?_⟩
  · rw [← valuationBall_mul_natCast_prime_pow (q := q) (d + 1),
      mul_inv_cancel_left₀ (pow_ne_zero (d + 1) hqL_ne) (z : L),
      show -((d + 1 : ℕ) : ℤ) + ((d + 1 : ℕ) : ℤ) * (e : ℤ) = (m : ℤ) by
        have : d + 1 ≤ (d + 1) * e := Nat.le_mul_of_pos_right (d + 1) he; omega,
      ← SetLike.mem_coe, ← image_maximalIdeal_pow_eq_valuationBallAddSubgroup]
    exact ⟨z, hz, rfl⟩
  · rw [show w = ((q : ℚ_[q]) ^ (d + 1))⁻¹ • (z : L) by
      rw [Algebra.smul_def, map_inv₀, map_pow, map_natCast], map_smul, smul_eq_mul, htr]
    push_cast; rw [pow_succ', mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hqK_ne), mul_one]
/-- If `x ∈ L` does not lie in `π^n 𝒪[L]`, there is `u ∈ π^{-n} 𝒪[L]` with
`localAddChar q L (π^{-d} * u * x) ≠ 1`. -/
theorem exists_localAddChar_ne_one_of_notMem_valuationBall {π : 𝒪[L]} (hπ : Irreducible π)
    {n : ℕ} {x : L} (hx : x ∉ valuationBallAddSubgroup L (n : ℤ)) :
    ∃ u ∈ valuationBallAddSubgroup L (-(n : ℤ)),
      localAddChar q L ((π : L) ^ (-(TauCeti.differentExponent ℚ_[q] L : ℤ)) * u * x) ≠ 1 := by
  have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ (valuationBallAddSubgroup L _).zero_mem)
  obtain ⟨w, hw, htr⟩ := exists_mem_valuationBall_trace_eq_inv_prime (q := q) (L := L)
  set d := TauCeti.differentExponent ℚ_[q] L; let u : L := (π : L) ^ (d : ℤ) * w * x⁻¹
  have hvx_lt : (TauCeti.normalizedValuation L (Units.mk0 x hx0)).toAdd < (n : ℤ) := by
    by_contra hge; push Not at hge; apply hx; rw [mem_valuationBallAddSubgroup_iff]; right
    have hcoe := TauCeti.normalizedValuationWithZero_coe (Units.mk0 x hx0)
    rw [Units.val_mk0] at hcoe
    rw [hcoe, ← ofAdd_toAdd (TauCeti.normalizedValuation L (Units.mk0 x hx0)),
      ← WithZero.exp_eq_coe_ofAdd, WithZero.exp_le_exp]; exact hge
  have hu_mem : u ∈ valuationBallAddSubgroup L (-(n : ℤ)) := by
    rw [mem_valuationBallAddSubgroup_iff_normalizedAbsoluteValue_le] at hw ⊢
    have hq0 : (Nat.card 𝓀[L] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hq1 : (1 : ℚ≥0) ≤ Nat.card 𝓀[L] := by
      exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[L]).le
    have hπa : TauCeti.normalizedAbsoluteValue L ((π : L) ^ (d : ℤ)) =
        (Nat.card 𝓀[L] : ℚ≥0) ^ (-(d : ℤ)) := by
      rw [map_zpow₀, TauCeti.normalizedAbsoluteValue_irreducible hπ, inv_zpow', zpow_neg]
    have hxa : TauCeti.normalizedAbsoluteValue L x⁻¹ =
        (Nat.card 𝓀[L] : ℚ≥0) ^ (TauCeti.normalizedValuation L (Units.mk0 x hx0)).toAdd := by
      rw [map_inv₀, TauCeti.normalizedAbsoluteValue_apply_ne_zero x hx0, zpow_neg, inv_inv]
    rw [show u = (π : L) ^ (d : ℤ) * w * x⁻¹ from rfl, map_mul, map_mul, hπa, hxa]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity)).trans ?_
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, neg_neg]; exact zpow_le_zpow_right₀ hq1 (by omega)
  refine ⟨u, hu_mem, ?_⟩
  rw [show (π : L) ^ (-(d : ℤ)) * u * x = w by
    dsimp only [u]; rw [← mul_assoc, ← mul_assoc, ← zpow_add₀ (uniformizer_coe_ne_zero hπ),
      neg_add_cancel, zpow_zero, one_mul, mul_assoc, inv_mul_cancel₀ hx0, mul_one]]
  change padicAddChar q (Algebra.trace ℚ_[q] L w) ≠ 1
  rw [htr]; exact padicAddChar_inv_prime_ne_one q
/-- Well-definedness of `u ↦ e_ℓ(π^{-d} u x)` on `L ⧸ 𝒪[L]` for `x ∈ 𝒪[L]`. -/
theorem localAddChar_congr_mk {π : 𝒪[L]} (hπ : Irreducible π) {x : L} (hx : x ∈ 𝒪[L])
    {u₁ u₂ : L} (h : (QuotientAddGroup.mk u₁ : localDualQuot L) = QuotientAddGroup.mk u₂) :
    localAddChar q L ((π : L) ^ (-(TauCeti.differentExponent ℚ_[q] L : ℤ)) * u₁ * x) =
      localAddChar q L ((π : L) ^ (-(TauCeti.differentExponent ℚ_[q] L : ℤ)) * u₂ * x) := by
  set d := TauCeti.differentExponent ℚ_[q] L
  have hdiff : u₁ - u₂ ∈ 𝒪[L] := by
    have hsub : -u₂ + u₁ ∈ 𝒪[L] := QuotientAddGroup.eq.mp h.symm
    simpa [sub_eq_add_neg, add_comm] using hsub
  have hmem :
      (π : L) ^ (-(d : ℤ)) * (u₁ - u₂) * x ∈ valuationBallAddSubgroup L (-(d : ℤ)) := by
    rw [mul_assoc, mem_valuationBall_mul_zpow_iff hπ, sub_self,
      mem_valuationBallAddSubgroup_zero_iff]
    exact mul_mem hdiff hx
  have h1 := localAddChar_eq_one_of_mem_valuationBall_neg_differentExponent (q := q) hmem
  rw [show (π : L) ^ (-(d : ℤ)) * u₁ * x =
      (π : L) ^ (-(d : ℤ)) * (u₁ - u₂) * x + (π : L) ^ (-(d : ℤ)) * u₂ * x by ring,
    AddChar.map_add_eq_mul, h1, one_mul]
/-- Character orthogonality on `G_n = π^{-n} 𝒪[L] / 𝒪[L]` for any (possibly ramified) local
field `L / ℚ_[q]` with different exponent `d = d(L/ℚ_q)`:
`∑_{t ∈ G_n} e_ℓ(π^{-d} * lift(t) * x) = 1_{π^n 𝒪[L]}(x) * |G_n|`. -/
theorem sum_localAddChar_dualBall {π : 𝒪[L]} (hπ : Irreducible π) (n : ℕ) {x : L}
    (hx : x ∈ 𝒪[L]) :
    ∑ t ∈ dualBallFinset L n,
        localAddChar q L
          ((π : L) ^ (-(TauCeti.differentExponent ℚ_[q] L : ℤ)) * Quotient.out t * x) =
      (valuationBallAddSubgroup L (n : ℤ) : Set L).indicator
        (fun _ ↦ (Nat.card (dualBallSubgroup L n) : ℂ)) x := by
  set d := TauCeti.differentExponent ℚ_[q] L
  let χ : localDualQuot L → ℂ :=
    fun t ↦ localAddChar q L ((π : L) ^ (-(d : ℤ)) * Quotient.out t * x)
  have hχ_mk : ∀ u : L, χ (QuotientAddGroup.mk u) =
      localAddChar q L ((π : L) ^ (-(d : ℤ)) * u * x) := fun u ↦
    localAddChar_congr_mk (q := q) hπ hx (Quotient.out_eq _)
  have hχ_add : ∀ s t : localDualQuot L, χ (s + t) = χ s * χ t := fun s t ↦ by
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective s
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective t
    change χ (QuotientAddGroup.mk (u + v)) = _
    rw [hχ_mk, hχ_mk, hχ_mk, mul_add, add_mul, AddChar.map_add_eq_mul]
  change ∑ t ∈ dualBallFinset L n, χ t = _
  by_cases hmem : x ∈ valuationBallAddSubgroup L (n : ℤ)
  · rw [Set.indicator_of_mem (SetLike.mem_coe.mpr hmem)]
    have hconst : ∀ t ∈ dualBallFinset L n, χ t = 1 := fun t ht ↦ by
      apply localAddChar_eq_one_of_mem_valuationBall_neg_differentExponent (q := q)
      have hout := out_mem_valuationBall_of_mem_dualBallSubgroup (mem_dualBallFinset.mp ht)
      rw [mul_assoc, mem_valuationBall_mul_zpow_iff hπ, sub_self]
      rw [mem_valuationBallAddSubgroup_iff_normalizedAbsoluteValue_le] at hout hmem ⊢
      have hq0 : (Nat.card 𝓀[L] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      rw [map_mul, neg_zero, zpow_zero]
      exact (mul_le_mul' hout hmem).trans_eq
        (by rw [← zpow_add₀ hq0, neg_neg, add_neg_cancel, zpow_zero])
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one, card_dualBallFinset]
  · rw [Set.indicator_of_notMem (SetLike.mem_coe.not.mpr hmem)]
    obtain ⟨u, hu, hne⟩ := exists_localAddChar_ne_one_of_notMem_valuationBall (q := q) hπ hmem
    let t₀ : localDualQuot L := QuotientAddGroup.mk u
    have ht₀ : t₀ ∈ dualBallSubgroup L n := (mem_dualBallSubgroup_mk_iff n u).mpr hu
    have hχt₀ : χ t₀ ≠ 1 := by rwa [hχ_mk]
    have hshift : χ t₀ * ∑ t ∈ dualBallFinset L n, χ t = ∑ t ∈ dualBallFinset L n, χ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun t ↦ t₀ + t) (fun t ↦ -t₀ + t)
        (fun t ht ↦ mem_dualBallFinset.mpr ((dualBallSubgroup L n).add_mem ht₀
          (mem_dualBallFinset.mp ht)))
        (fun t ht ↦ mem_dualBallFinset.mpr ((dualBallSubgroup L n).add_mem
          ((dualBallSubgroup L n).neg_mem ht₀) (mem_dualBallFinset.mp ht)))
        (fun t _ ↦ by simp) (fun t _ ↦ by simp) (fun t _ ↦ (hχ_add t₀ t).symm)
    exact (mul_eq_zero.mp (show (χ t₀ - 1) * ∑ t ∈ dualBallFinset L n, χ t = 0 by
      linear_combination hshift)).resolve_left (sub_ne_zero.mpr hχt₀)
/-- Unramified character orthogonality (`d(L/ℚ_q) = 0`, no uniformizer shift needed):
`∑_{t ∈ G_n} e_ℓ(lift(t) * x) = 1_{π^n 𝒪[L]}(x) * |G_n|`. -/
theorem sum_localAddChar_dualBall_unramified [TauCeti.IsUnramified ℚ_[q] L] (n : ℕ) {x : L}
    (hx : x ∈ 𝒪[L]) :
    ∑ t ∈ dualBallFinset L n, localAddChar q L (Quotient.out t * x) =
      (valuationBallAddSubgroup L (n : ℤ) : Set L).indicator
        (fun _ ↦ (Nat.card (dualBallSubgroup L n) : ℂ)) x := by
  have : Algebra.IsSeparable ℚ_[q] L := isSeparable_of_padic
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have hd : TauCeti.differentExponent ℚ_[q] L = 0 :=
    (TauCeti.differentExponent_eq_zero_iff ℚ_[q] L).mpr inferInstance
  simpa [hd] using sum_localAddChar_dualBall (q := q) hπ n hx
end CharacterOrthogonality
/-! ### 4. Repaired Proposition `prop:Fourier inversion` (L2057–2145) -/
section FourierInversion
variable {q : ℕ} [Fact q.Prime] {p : ℕ} {L : Type*} [NormedField L] [ValuativeRel L]
  [IsNonarchimedeanLocalField L] [Algebra ℚ_[q] L] [ValuativeExtension ℚ_[q] L]
  [MeasurableSpace L] [BorelSpace L]
/-- Repaired Proposition `prop:Fourier inversion of non-archimedean X_H probability` (general
form, valid for any possibly ramified local field `L / ℚ_[q]` with different exponent `d`,
any integer bound `B : ℤ` with `X z ∈ π^{-B} 𝒪[L]` a.e. and `w ∈ π^{-B} 𝒪[L]`, and any
`n : ℕ` with `0 ≤ n + B`): letting `N = (n + B).toNat`,
`P(X ≡ w mod π^n) = |G_N|⁻¹ * ∑_{t ∈ G_N} φ_X(π^{B - d} t) e_ℓ(π^{B - d} t w)`. -/
theorem fourierInversion_nonarchimedean_general (hp : 2 ≤ p) {π : 𝒪[L]} (hπ : Irreducible π)
    {X : PAdicBase p → L} (hX : AEMeasurable X (pAdicHaar hp)) (B : ℤ)
    (hXB : ∀ᵐ z ∂(pAdicHaar hp), X z ∈ valuationBallAddSubgroup L (-B))
    {w : L} (hw : w ∈ valuationBallAddSubgroup L (-B)) (n : ℕ) (hnB : 0 ≤ (n : ℤ) + B) :
    let d := TauCeti.differentExponent ℚ_[q] L
    let N := ((n : ℤ) + B).toNat
    ((pAdicHaar hp {z | X z - w ∈ valuationBallAddSubgroup L (n : ℤ)}).toReal : ℂ) =
      ((Nat.card (dualBallSubgroup L N) : ℂ)⁻¹) *
        ∑ t ∈ dualBallFinset L N,
          charFunc (localAddChar q L) X hp ((π : L) ^ (B - (d : ℤ)) * Quotient.out t) *
            localAddChar q L ((π : L) ^ (B - (d : ℤ)) * Quotient.out t * w) := by
  intro d N
  have hN : (N : ℤ) = (n : ℤ) + B := Int.toNat_of_nonneg hnB
  have hπ0 : (π : L) ≠ 0 := uniformizer_coe_ne_zero hπ
  let S : Set (PAdicBase p) := {z | X z - w ∈ valuationBallAddSubgroup L (n : ℤ)}
  let X' : PAdicBase p → L := hX.mk X
  let S' : Set (PAdicBase p) := {z | X' z - w ∈ valuationBallAddSubgroup L (n : ℤ)}
  have hS'_meas : MeasurableSet S' :=
    (isOpen_valuationBall_local (n : ℤ)).measurableSet.preimage
      (hX.measurable_mk.sub measurable_const)
  have hSS' : pAdicHaar hp S = pAdicHaar hp S' := measure_congr <| by
    filter_upwards [hX.ae_eq_mk] with z hz
    simp only [S, S', X', Set.mem_ofPred_eq, hz]
  have hae : (fun z ↦ ∑ t ∈ dualBallFinset L N,
        localAddChar q L (-(((π : L) ^ (B - (d : ℤ)) * Quotient.out t) * X z)) *
          localAddChar q L (((π : L) ^ (B - (d : ℤ)) * Quotient.out t) * w)) =ᵐ[pAdicHaar hp]
      S'.indicator (fun _ ↦ (Nat.card (dualBallSubgroup L N) : ℂ)) := by
    filter_upwards [hXB, hX.ae_eq_mk] with z hzB hzx
    have hyO : (π : L) ^ B * (w - X z) ∈ 𝒪[L] := by
      have h1 : (π : L) ^ B * (w - X z) ∈ valuationBallAddSubgroup L 0 := by
        rw [mem_valuationBall_mul_zpow_iff hπ, zero_sub]
        exact (valuationBallAddSubgroup L (-B)).sub_mem hw hzB
      rwa [mem_valuationBallAddSubgroup_zero_iff] at h1
    have hiff : (π : L) ^ B * (w - X z) ∈ valuationBallAddSubgroup L (N : ℤ) ↔ z ∈ S' := by
      rw [mem_valuationBall_mul_zpow_iff hπ, hN, add_sub_cancel_right]
      change w - X z ∈ valuationBallAddSubgroup L (n : ℤ) ↔
        X' z - w ∈ valuationBallAddSubgroup L (n : ℤ)
      rw [hzx, ← neg_mem_iff, neg_sub]
    have hterm : ∀ t ∈ dualBallFinset L N,
        localAddChar q L (-(((π : L) ^ (B - (d : ℤ)) * Quotient.out t) * X z)) *
            localAddChar q L (((π : L) ^ (B - (d : ℤ)) * Quotient.out t) * w) =
          localAddChar q L ((π : L) ^ (-(d : ℤ)) * Quotient.out t * ((π : L) ^ B * (w - X z))) :=
      fun t _ ↦ by
        rw [← AddChar.map_add_eq_mul]; congr 1
        rw [show (π : L) ^ (B - (d : ℤ)) = (π : L) ^ (-(d : ℤ)) * (π : L) ^ B by
          rw [← zpow_add₀ hπ0]; congr 1; ring]; ring
    rw [Finset.sum_congr rfl hterm, sum_localAddChar_dualBall (q := q) hπ N hyO]
    by_cases hzS : z ∈ S'
    · rw [Set.indicator_of_mem hzS, Set.indicator_of_mem (SetLike.mem_coe.mpr (hiff.mpr hzS))]
    · rw [Set.indicator_of_notMem hzS,
        Set.indicator_of_notMem (SetLike.mem_coe.not.mpr (mt hiff.mp hzS))]
  have hint_lhs : ∫ z, (∑ t ∈ dualBallFinset L N,
        localAddChar q L (-(((π : L) ^ (B - (d : ℤ)) * Quotient.out t) * X z)) *
          localAddChar q L (((π : L) ^ (B - (d : ℤ)) * Quotient.out t) * w)) ∂(pAdicHaar hp) =
      ∑ t ∈ dualBallFinset L N,
        charFunc (localAddChar q L) X hp ((π : L) ^ (B - (d : ℤ)) * Quotient.out t) *
          localAddChar q L ((π : L) ^ (B - (d : ℤ)) * Quotient.out t * w) := by
    rw [integral_finsetSum _ fun t _ ↦
      (integrable_charFunc_integrand hp (continuous_localAddChar q L)
        (norm_localAddChar q L) hX _).mul_const _]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [integral_mul_const]; rfl
  have hint_rhs : ∫ z, S'.indicator (fun _ ↦ (Nat.card (dualBallSubgroup L N) : ℂ)) z
        ∂(pAdicHaar hp) =
      ((pAdicHaar hp S).toReal : ℂ) * (Nat.card (dualBallSubgroup L N) : ℂ) := by
    rw [integral_indicator_const _ hS'_meas, Measure.real_def, hSS', Complex.real_smul]
  have hcomb : ((pAdicHaar hp S).toReal : ℂ) * (Nat.card (dualBallSubgroup L N) : ℂ) =
      ∑ t ∈ dualBallFinset L N,
        charFunc (localAddChar q L) X hp ((π : L) ^ (B - (d : ℤ)) * Quotient.out t) *
          localAddChar q L ((π : L) ^ (B - (d : ℤ)) * Quotient.out t * w) := by
    rw [← hint_rhs, ← hint_lhs, integral_congr_ae hae]
  have hcard_ne : (Nat.card (dualBallSubgroup L N) : ℂ) ≠ 0 := by
    rw [natCard_dualBallSubgroup]; exact Nat.cast_ne_zero.mpr (pow_ne_zero N Nat.card_pos.ne')
  rw [← hcomb, mul_left_comm, inv_mul_cancel₀ hcard_ne, mul_one]
/-- Repaired Proposition `prop:Fourier inversion of non-archimedean X_H probability` in the
unramified integral case (`IsUnramified ℚ_[q] L`, `X z ∈ 𝒪[L]` a.e., `w ∈ 𝒪[L]`):
`P(X ≡ w mod π^n) = q^{-n f(L/ℚ_q)} * ∑_{t ∈ G_n} φ_X(t) e_ℓ(t w)`. -/
theorem fourierInversion_nonarchimedean_unramified [TauCeti.IsUnramified ℚ_[q] L] (hp : 2 ≤ p)
    {X : PAdicBase p → L} (hX : AEMeasurable X (pAdicHaar hp))
    (hXO : ∀ᵐ z ∂(pAdicHaar hp), X z ∈ 𝒪[L]) {w : L} (hw : w ∈ 𝒪[L]) (n : ℕ) :
    ((pAdicHaar hp {z | X z - w ∈ valuationBallAddSubgroup L (n : ℤ)}).toReal : ℂ) =
      ((q : ℂ) ^ (n * TauCeti.inertiaDegree ℚ_[q] L))⁻¹ *
        ∑ t ∈ dualBallFinset L n,
          charFunc (localAddChar q L) X hp (Quotient.out t) *
            localAddChar q L (Quotient.out t * w) := by
  have : Algebra.IsSeparable ℚ_[q] L := isSeparable_of_padic
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have hd : TauCeti.differentExponent ℚ_[q] L = 0 :=
    (TauCeti.differentExponent_eq_zero_iff ℚ_[q] L).mpr inferInstance
  have h := fourierInversion_nonarchimedean_general (q := q) hp hπ hX 0
    (by filter_upwards [hXO] with z hz; rwa [neg_zero, mem_valuationBallAddSubgroup_zero_iff])
    (by rwa [neg_zero, mem_valuationBallAddSubgroup_zero_iff]) n (by omega)
  simp only [hd, Nat.cast_zero, sub_zero, zpow_zero, one_mul, add_zero, Int.toNat_natCast,
    natCard_dualBallSubgroup_eq_pow_inertiaDegree L q n, Nat.cast_pow] at h
  exact h
omit [MeasurableSpace L] [BorelSpace L] in
/-- Norm-to-valuation-ball comparison under integer-ring norm compatibility `‖x‖ ≤ 1 ↔ x ∈ 𝒪[L]`. -/
theorem norm_le_uniformizer_zpow_iff {π : 𝒪[L]} (hπ : Irreducible π)
    (hnorm_int : ∀ x : L, ‖x‖ ≤ 1 ↔ x ∈ 𝒪[L]) (k : ℤ) (x : L) :
    ‖x‖ ≤ ‖(π : L)‖ ^ k ↔ x ∈ valuationBallAddSubgroup L k := by
  have hπ_pos : 0 < ‖(π : L)‖ := norm_pos_iff.mpr (uniformizer_coe_ne_zero hπ)
  have h1 : x ∈ valuationBallAddSubgroup L k ↔ (π : L) ^ (-k) * x ∈ 𝒪[L] := by
    rw [← mem_valuationBallAddSubgroup_zero_iff, mem_valuationBall_mul_zpow_iff hπ,
      zero_sub, neg_neg]
  rw [h1, ← hnorm_int, norm_mul, norm_zpow, zpow_neg]
  refine ⟨fun h ↦ (mul_le_mul_of_nonneg_left h
      (inv_nonneg.mpr (zpow_nonneg hπ_pos.le k))).trans_eq
      (inv_mul_cancel₀ (zpow_ne_zero k hπ_pos.ne')),
    fun h ↦ by
      calc ‖x‖ = ‖(π : L)‖ ^ k * ((‖(π : L)‖ ^ k)⁻¹ * ‖x‖) := by
            rw [mul_inv_cancel_left₀ (zpow_ne_zero k hπ_pos.ne')]
        _ ≤ ‖(π : L)‖ ^ k * 1 := mul_le_mul_of_nonneg_left h (zpow_nonneg hπ_pos.le k)
        _ = ‖(π : L)‖ ^ k := mul_one _⟩
/-- Direct instantiation of repaired `prop:Fourier inversion` on the numen extension
`numenExt H β hP ι` of a general (not necessarily scalar) proper Hydra map with bounded additive
extensions `rExt`, `ρ_{H,ℓ} < 1`, and `∀ j, normR j ≤ 1`. -/
theorem fourierInversion_numenExt_general [CompleteSpace L] [IsUltrametricDist L]
    {F : Type*} [Field F] {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Algebra F K]
    {Λ : Ideal R} {H : HydraMap F R K Λ} (β : CosetEnum R Λ p)
    (hP : H.IsProper) {ι : K →+* L} {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hpos : ∀ j : Fin p, 0 < normR j)
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖)
    (hle : ∀ j : Fin p, normR j ≤ 1) (hrho : contractionProd normR < 1)
    {π : 𝒪[L]} (hπ : Irreducible π) (hnorm_int : ∀ x : L, ‖x‖ ≤ 1 ↔ x ∈ 𝒪[L])
    (B : ℤ) (hB : maxShiftNorm H β ι ≤ ‖(π : L)‖ ^ (-B))
    {w : L} (hw : w ∈ valuationBallAddSubgroup L (-B)) (n : ℕ) (hnB : 0 ≤ (n : ℤ) + B) :
    let d := TauCeti.differentExponent ℚ_[q] L
    let N := ((n : ℤ) + B).toNat
    ((pAdicHaar β.two_le {z | numenExt H β hP ι z -
      w ∈ valuationBallAddSubgroup L (n : ℤ)}).toReal :
        ℂ) =
      ((Nat.card (dualBallSubgroup L N) : ℂ)⁻¹) *
        ∑ t ∈ dualBallFinset L N,
          charFunc (localAddChar q L) (numenExt H β hP ι) β.two_le
              ((π : L) ^ (B - (d : ℤ)) * Quotient.out t) *
            localAddChar q L ((π : L) ^ (B - (d : ℤ)) * Quotient.out t * w) := by
  have hae := ae_norm_numenExt_le_of_contractionProd_lt_one_ultra β hP hpos hcompat hbound hle hrho
  refine fourierInversion_nonarchimedean_general (q := q) β.two_le hπ
    (aemeasurable_numenExt H β hP ι) B ?_ hw n hnB
  filter_upwards [hae] with z hz
  exact (norm_le_uniformizer_zpow_iff hπ hnorm_int (-B) _).mp (hz.trans hB)
/-- Unramified integral instantiation of repaired `prop:Fourier inversion` on `numenExt` for a
general (not necessarily scalar) proper Hydra map when `max_j ‖ι(c_j)‖ ≤ 1` (`B = 0`, `d = 0`):
`P(X_H ≡ w mod π^n) = q^{-n f(L/ℚ_q)} * ∑_{t ∈ G_n} φ_{X_H}(t) e_ℓ(t w)`. -/
theorem fourierInversion_numenExt_unramified [CompleteSpace L] [IsUltrametricDist L]
    [TauCeti.IsUnramified ℚ_[q] L]
    {F : Type*} [Field F] {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Algebra F K]
    {Λ : Ideal R} {H : HydraMap F R K Λ} (β : CosetEnum R Λ p)
    (hP : H.IsProper) {ι : K →+* L} {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hpos : ∀ j : Fin p, 0 < normR j)
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖)
    (hle : ∀ j : Fin p, normR j ≤ 1) (hrho : contractionProd normR < 1)
    (hnorm_int : ∀ x : L, ‖x‖ ≤ 1 ↔ x ∈ 𝒪[L])
    (hshift : maxShiftNorm H β ι ≤ 1) {w : L} (hw : w ∈ 𝒪[L]) (n : ℕ) :
    ((pAdicHaar β.two_le {z | numenExt H β hP ι z -
      w ∈ valuationBallAddSubgroup L (n : ℤ)}).toReal :
        ℂ) =
      ((q : ℂ) ^ (n * TauCeti.inertiaDegree ℚ_[q] L))⁻¹ *
        ∑ t ∈ dualBallFinset L n,
          charFunc (localAddChar q L) (numenExt H β hP ι) β.two_le (Quotient.out t) *
            localAddChar q L (Quotient.out t * w) := by
  have hae := ae_norm_numenExt_le_of_contractionProd_lt_one_ultra β hP hpos hcompat hbound hle hrho
  refine fourierInversion_nonarchimedean_unramified (q := q) β.two_le
    (aemeasurable_numenExt H β hP ι) ?_ hw n
  filter_upwards [hae] with z hz; exact (hnorm_int _).mp (hz.trans hshift)
end FourierInversion
/-! ### 5. Counterexample to Unshifted Fourier Inversion in Ramified Extensions -/
section RamifiedCounterexample
private lemma valuationBall_mul {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] {m n : ℤ} {x y : L}
    (hx : x ∈ valuationBallAddSubgroup L m) (hy : y ∈ valuationBallAddSubgroup L n) :
    x * y ∈ valuationBallAddSubgroup L (m + n) := by
  have hq0 : (Nat.card 𝓀[L] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [mem_valuationBallAddSubgroup_iff_normalizedAbsoluteValue_le] at hx hy ⊢
  rw [map_mul, neg_add, zpow_add₀ hq0]
  exact mul_le_mul' hx hy
private abbrev twoIdeal (K : Type) [Field K] : Ideal (NumberField.RingOfIntegers K) :=
  Ideal.span {(2 : NumberField.RingOfIntegers K)}
private noncomputable abbrev twoCard (K : Type) [Field K] : ℕ :=
  Nat.card (NumberField.RingOfIntegers K ⧸ twoIdeal K)
private lemma span_two_ne_bot (K : Type) [Field K] [NumberField K] : twoIdeal K ≠ ⊥ := by
  simp [twoIdeal]
private lemma span_two_ne_top (K : Type) [Field K] [NumberField K] : twoIdeal K ≠ ⊤ := by
  intro htop
  rw [twoIdeal, Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
  rcases htop with ⟨y, hy⟩
  have hyK : algebraMap (NumberField.RingOfIntegers K) K y = algebraMap ℚ K (2⁻¹ : ℚ) := by
    have h2 : (2 : K) * algebraMap (NumberField.RingOfIntegers K) K y = 1 := by
      simpa [map_mul, map_ofNat, map_one] using
        congr_arg (algebraMap (NumberField.RingOfIntegers K) K) hy.symm
    rw [map_inv₀, map_ofNat]
    exact mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0) (by rw [h2, mul_inv_cancel₀ two_ne_zero])
  have hy2 : IsIntegral ℤ (y : K) := y.2
  rw [NumberField.RingOfIntegers.coe_eq_algebraMap, hyK] at hy2
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hy2)
  have hn' : (n : ℚ) = 2⁻¹ := hn
  have hn2 : (2 : ℤ) * n = 1 := by
    exact_mod_cast (show (2 : ℚ) * (n : ℚ) = 1 by rw [hn']; norm_num)
  omega
private noncomputable def twoCosetEnumOfNumberField (K : Type) [Field K] [NumberField K] :
    CosetEnum (NumberField.RingOfIntegers K) (twoIdeal K) (twoCard K) := by
  have hfin : Finite (NumberField.RingOfIntegers K ⧸ twoIdeal K) :=
    Ring.HasFiniteQuotients.finiteQuotient (span_two_ne_bot K)
  have hnt : Nontrivial (NumberField.RingOfIntegers K ⧸ twoIdeal K) :=
    Ideal.Quotient.nontrivial_iff.mpr (span_two_ne_top K)
  have h2 : 2 ≤ twoCard K := Finite.one_lt_card
  let _ : Fintype (NumberField.RingOfIntegers K ⧸ twoIdeal K) := Fintype.ofFinite _
  let e0 := Fintype.equivFinOfCardEq
    (Nat.card_eq_fintype_card (α := NumberField.RingOfIntegers K ⧸ twoIdeal K)).symm
  exact
    { two_le := h2
      equiv := e0.trans (Equiv.swap (e0 0) ⟨0, Nat.lt_of_lt_of_le (by omega) h2⟩)
      map_zero := by simp [e0] }
private noncomputable def doubleShiftHydra (K : Type) [Field K] [NumberField K]
    (c : NumberField.RingOfIntegers K) :
    HydraMap ℚ (NumberField.RingOfIntegers K) K (twoIdeal K) where
  ideal_ne_bot := span_two_ne_bot K
  ideal_ne_top := span_two_ne_top K
  branch j :=
    let β := twoCosetEnumOfNumberField K
    AffMap.ofScalar (Units.mk0 (2 : K) two_ne_zero)
      (if β.equiv j = β.zeroFin then 0 else algebraMap (NumberField.RingOfIntegers K) K c)
  maps_coset j z _ := by
    let β := twoCosetEnumOfNumberField K
    by_cases hj : β.equiv j = β.zeroFin
    · exact ⟨2 * z, by simp [β, hj, map_mul, map_ofNat]⟩
    · exact ⟨2 * z + c, by simp [β, hj, map_add, map_mul, map_ofNat]⟩
private lemma doubleShiftHydra_isProper (K : Type) [Field K] [NumberField K]
    (c : NumberField.RingOfIntegers K) : (doubleShiftHydra K c).IsProper :=
  Function.bijective_iff_has_inverse.mpr ⟨fun x ↦ -x,
    fun x ↦ by change -(x - (2 : K) * x) = x; ring,
    fun x ↦ by change (-x) - (2 : K) * (-x) = x; ring⟩
private lemma doubleShiftHydra_isCentered (K : Type) [Field K] [NumberField K]
    (c : NumberField.RingOfIntegers K) : (doubleShiftHydra K c).IsCentered := by
  rw [HydraMap.isCentered_iff_shift_eq_zero]
  have h0 : (twoCosetEnumOfNumberField K).equiv 0 = (twoCosetEnumOfNumberField K).zeroFin :=
    (twoCosetEnumOfNumberField K).map_zero
  change (if (twoCosetEnumOfNumberField K).equiv 0 = (twoCosetEnumOfNumberField K).zeroFin then 0
    else algebraMap (NumberField.RingOfIntegers K) K c) = 0
  simp [h0]
private lemma doubleShiftHydra_isScalar (K : Type) [Field K] [NumberField K]
    (c : NumberField.RingOfIntegers K) : (doubleShiftHydra K c).IsScalarHydra :=
  fun _ ↦ AffMap.isScalar_ofScalar _ _
private lemma doubleShiftHydra_shift_eq (K : Type) [Field K] [NumberField K]
    (c : NumberField.RingOfIntegers K) (j : Fin (twoCard K)) :
    ((doubleShiftHydra K c).branchFin (twoCosetEnumOfNumberField K) j).shift =
      if j = (twoCosetEnumOfNumberField K).zeroFin then 0
      else algebraMap (NumberField.RingOfIntegers K) K c := by
  change (if (twoCosetEnumOfNumberField K).equiv ((twoCosetEnumOfNumberField K).equiv.symm j) =
      (twoCosetEnumOfNumberField K).zeroFin then 0
    else algebraMap (NumberField.RingOfIntegers K) K c) = _
  simp
private lemma doubleShiftHydra_scalarCoeff (K : Type) [Field K] [NumberField K]
    (c : NumberField.RingOfIntegers K) (j : Fin (twoCard K)) :
    (scalarCoeff (doubleShiftHydra K c) (twoCosetEnumOfNumberField K)
      (doubleShiftHydra_isScalar K c) j : K) = 2 := by
  have hs := scalarCoeff_spec (doubleShiftHydra K c) (twoCosetEnumOfNumberField K)
    (doubleShiftHydra_isScalar K c) j 1
  have hl : ((doubleShiftHydra K c).branchFin (twoCosetEnumOfNumberField K) j).linear 1 = 2 := by
    change (2 : K) * 1 = 2; ring
  simpa [hl] using hs.symm
private lemma normalizedAbsoluteValue_padic_two :
    (TauCeti.normalizedAbsoluteValue ℚ_[2] 2 : ℝ) = 1 / 2 := by
  have h2 : (TauCeti.normalizedAbsoluteValue ℚ_[2] 2 : ℝ) =
      (((TauCeti.normalizedAbsoluteValue ℚ_[2] 2 : ℚ≥0) : NNReal) : ℝ) := rfl
  rw [h2, Padic.normalizedAbsoluteValue_eq_nnnorm, coe_nnNorm,
    ← Nat.cast_ofNat (R := ℚ_[2]), Padic.norm_p]; norm_num
private lemma two_mem_valuationBall_one (L : Type*) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra ℚ_[2] L]
    [ValuativeExtension ℚ_[2] L] : (2 : L) ∈ valuationBallAddSubgroup L (1 : ℤ) := by
  have h1 : (2 : L) ^ 1 * (1 : L) ∈
      valuationBallAddSubgroup L (0 + (1 : ℕ) * TauCeti.ramificationIndex ℚ_[2] L) :=
    (valuationBall_mul_natCast_prime_pow (q := 2) 1 0 (1 : L)).mpr
      (by rw [mem_valuationBallAddSubgroup_zero_iff]; exact one_mem _)
  simp only [pow_one, mul_one, zero_add, Nat.cast_one, one_mul] at h1
  exact valuationBall_mono_of_le (Int.ofNat_le.mpr TauCeti.ramificationIndex_pos) h1
private lemma doubleShiftHydra_scalarNormR_eq {K : Type} [Field K] [NumberField K]
    (c : NumberField.RingOfIntegers K) {L : Type*} [NormedField L] (ι : K →+* L)
    (h2 : ‖(2 : L)‖ = 1 / 2) (j : Fin (twoCard K)) :
    scalarNormR (doubleShiftHydra K c) (twoCosetEnumOfNumberField K)
      (doubleShiftHydra_isScalar K c) ι j = 1 / 2 := by
  change ‖ι (scalarCoeff (doubleShiftHydra K c) (twoCosetEnumOfNumberField K)
    (doubleShiftHydra_isScalar K c) j : K)‖ = 1 / 2
  rw [doubleShiftHydra_scalarCoeff, map_ofNat, h2]
private lemma doubleShiftHydra_contractionProd_lt_one {K : Type} [Field K] [NumberField K]
    (c : NumberField.RingOfIntegers K) {L : Type*} [NormedField L] (ι : K →+* L)
    (h2 : ‖(2 : L)‖ = 1 / 2) :
    contractionProd (scalarNormR (doubleShiftHydra K c) (twoCosetEnumOfNumberField K)
      (doubleShiftHydra_isScalar K c) ι) < 1 := by
  change (∏ j : Fin (twoCard K), scalarNormR (doubleShiftHydra K c)
    (twoCosetEnumOfNumberField K) (doubleShiftHydra_isScalar K c) ι j) < 1
  simp only [doubleShiftHydra_scalarNormR_eq c ι h2, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hp : 1 ≤ twoCard K := le_trans (by omega) (twoCosetEnumOfNumberField K).two_le
  exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
private lemma finrank_adjoin_quad_eq_two {L : Type*} [Field L] [CharZero L]
    {α : L} {P : Polynomial ℚ} (hmon : P.Monic) (hdeg : P.natDegree = 2)
    (hroot : Polynomial.aeval α P = 0) (hnrat : ∀ q : ℚ, algebraMap ℚ L q ≠ α) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {α}) = 2 := by
  have hint : IsIntegral ℚ α := ⟨P, hmon, hroot⟩
  have hfd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {α}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have hpos : 0 < Module.finrank ℚ (IntermediateField.adjoin ℚ {α}) := Module.finrank_pos
  have hle : Module.finrank ℚ (IntermediateField.adjoin ℚ {α}) ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hint]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ _ hroot) hmon.ne_zero).trans_eq hdeg
  have hne1 : Module.finrank ℚ (IntermediateField.adjoin ℚ {α}) ≠ 1 := by
    rw [ne_eq, IntermediateField.finrank_adjoin_simple_eq_one_iff]
    rintro ⟨q, hq⟩; exact hnrat q hq
  omega
/-- Counterexample (ramified HydraMap instantiation on `ℚ(√2) ↪ ℚ_2(√2)`, i.e.
`TauCeti.DyadicSqrtTwo`) to unshifted eq. (2063) (`v4`, L2057–2145): `e = 2`, `f = 1`,
`[ℚ(√2) : ℚ] = [ℚ_2(√2) : ℚ_2] = 2`, `d = 3`, `|G_1| = 2`, and `H` is a proper, centered, scalar
`(2)`-Hydra map on `𝓞_{ℚ(√2)}` with `r_j = 2`, `c_0 = 0`, `c_j = 1 ≠ 0` (`j ≠ 0`), so
`ρ_{H,ℓ} < 1`, `max_j ‖r_j‖ = 1/2 ≤ 1`, and `max_j ‖ι(c_j)‖ = 1` (`B = 0`). At `n = 1`,
`w = 1 ∈ 𝒪[L]`, even with the `v4` normalization `|G_1|⁻¹ = 2⁻¹`,
LHS `= P(d_0(z) ≠ 0) = 1 - p⁻¹ < 1 =` unshifted RHS. -/
theorem fourier_inversion_ramified_counterexample :
    let _ : NormedField TauCeti.DyadicSqrtTwo :=
      TauCeti.algebraicExtensionNormedField ℚ_[2] TauCeti.DyadicSqrtTwo
    TauCeti.ramificationIndex ℚ_[2] TauCeti.DyadicSqrtTwo = 2 ∧
      TauCeti.inertiaDegree ℚ_[2] TauCeti.DyadicSqrtTwo = 1 ∧
      TauCeti.differentExponent ℚ_[2] TauCeti.DyadicSqrtTwo = 3 ∧
      (1 : TauCeti.DyadicSqrtTwo) ∈ 𝒪[TauCeti.DyadicSqrtTwo] ∧
      ∃ (K : Type) (_ : Field K) (_ : NumberField K)
        (ι : K →+* TauCeti.DyadicSqrtTwo)
        (Λ : Ideal (NumberField.RingOfIntegers K)) (p : ℕ)
        (β : CosetEnum (NumberField.RingOfIntegers K) Λ p)
        (H : HydraMap ℚ (NumberField.RingOfIntegers K) K Λ)
        (hP : H.IsProper) (hSc : H.IsScalarHydra),
        Module.finrank ℚ K = 2 ∧
          H.IsCentered ∧
          contractionProd (scalarNormR H β hSc ι) < 1 ∧
          (∀ j : Fin p, scalarNormR H β hSc ι j ≤ 1) ∧
          (∃ j : Fin p, ι (H.branchFin β j).shift ≠ 0) ∧
          maxShiftNorm H β ι = 1 ∧
          ((pAdicHaar β.two_le
            {z | numenExt H β hP ι z - 1 ∈
              valuationBallAddSubgroup TauCeti.DyadicSqrtTwo (1 : ℤ)}).toReal : ℂ) ≠
            ((Nat.card (dualBallSubgroup TauCeti.DyadicSqrtTwo 1) : ℂ)⁻¹) *
              ∑ t ∈ dualBallFinset TauCeti.DyadicSqrtTwo 1,
                charFunc (localAddChar 2 TauCeti.DyadicSqrtTwo)
                    (numenExt H β hP ι) β.two_le (Quotient.out t) *
                  localAddChar 2 TauCeti.DyadicSqrtTwo (Quotient.out t * 1) := by
  let _ : NormedField TauCeti.DyadicSqrtTwo :=
    TauCeti.algebraicExtensionNormedField ℚ_[2] TauCeti.DyadicSqrtTwo
  have h2norm : ‖(2 : TauCeti.DyadicSqrtTwo)‖ = 1 / 2 := by
    rw [← map_ofNat (algebraMap ℚ_[2] TauCeti.DyadicSqrtTwo) 2,
      TauCeti.algebraicExtensionNormedField_norm_algebraMap, normalizedAbsoluteValue_padic_two]
  have : CompleteSpace TauCeti.DyadicSqrtTwo :=
    TauCeti.algebraicExtensionNormedField_completeSpace ℚ_[2] TauCeti.DyadicSqrtTwo
  have : IsUltrametricDist TauCeti.DyadicSqrtTwo :=
    TauCeti.algebraicExtensionNormedField_isUltrametricDist ℚ_[2] TauCeti.DyadicSqrtTwo
  let Ksub : IntermediateField ℚ TauCeti.DyadicSqrtTwo :=
    IntermediateField.adjoin ℚ {TauCeti.DyadicSqrtTwo.sqrtTwo}
  have hfd : FiniteDimensional ℚ Ksub := IntermediateField.adjoin.finiteDimensional
    ⟨Polynomial.X ^ 2 - Polynomial.C 2, by monicity!, by simp [TauCeti.DyadicSqrtTwo.sqrtTwo_sq]⟩
  let _ : NumberField Ksub := ⟨⟩
  have hfinrank : Module.finrank ℚ Ksub = 2 :=
    finrank_adjoin_quad_eq_two (P := Polynomial.X ^ 2 - Polynomial.C 2)
      (by monicity!) (by compute_degree!)
      (by simp [TauCeti.DyadicSqrtTwo.sqrtTwo_sq]) fun q hq ↦ by
        have hrel : (algebraMap ℚ TauCeti.DyadicSqrtTwo) (q ^ 2 - 2) = 0 := by
          rw [map_sub, map_pow, map_ofNat, hq, TauCeti.DyadicSqrtTwo.sqrtTwo_sq, sub_self]
        have hq2 : q ^ 2 = 2 := sub_eq_zero.mp <|
          (algebraMap ℚ TauCeti.DyadicSqrtTwo).injective (by simpa using hrel)
        have hnum : (q.num : ℤ) ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
          have hqeq : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
            have := congr_arg (· * (q.den : ℚ) ^ 2) hq2
            rw [← mul_pow, Rat.mul_den_eq_num] at this; exact this
          exact_mod_cast hqeq
        have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 :=
          Int.ofNat.inj (by simpa [sq, Int.natAbs_mul_self'] using hnum)
        obtain ⟨k, hk⟩ := Nat.Prime.dvd_of_dvd_pow (n := 2) Nat.prime_two ⟨q.den ^ 2, hnat⟩
        have h2den : 2 ∣ q.den :=
          Nat.Prime.dvd_of_dvd_pow (n := 2) Nat.prime_two ⟨k ^ 2, by nlinarith⟩
        have hgcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ h2den
        rw [q.reduced] at hgcd; omega
  let ι : Ksub →+* TauCeti.DyadicSqrtTwo := Ksub.val.toRingHom
  have hP := doubleShiftHydra_isProper Ksub 1
  have hC := doubleShiftHydra_isCentered Ksub 1
  have hSc := doubleShiftHydra_isScalar Ksub 1
  have hmax_lt : ∀ j : Fin (twoCard Ksub),
      scalarNormR (doubleShiftHydra Ksub 1) (twoCosetEnumOfNumberField Ksub) hSc ι j < 1 :=
    fun j ↦ by rw [doubleShiftHydra_scalarNormR_eq 1 ι h2norm]; norm_num
  let j1 : Fin (twoCard Ksub) := ⟨1, by have := (twoCosetEnumOfNumberField Ksub).two_le; omega⟩
  have hj1_ne : j1 ≠ (twoCosetEnumOfNumberField Ksub).zeroFin := by
    intro h; have := congr_arg Fin.val h; simp [j1] at this
  have hj1_shift : ι ((doubleShiftHydra Ksub 1).branchFin (twoCosetEnumOfNumberField Ksub) j1).shift
      = 1 := by
    rw [doubleShiftHydra_shift_eq]; simp [hj1_ne, ι]
  have hmaxShift : maxShiftNorm (doubleShiftHydra Ksub 1) (twoCosetEnumOfNumberField Ksub) ι = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by
      rw [doubleShiftHydra_shift_eq]; split_ifs <;> simp [ι])
      (by
        have hle := Finset.le_sup' (f := fun j : Fin (twoCard Ksub) ↦
          ‖ι ((doubleShiftHydra Ksub 1).branchFin (twoCosetEnumOfNumberField Ksub) j).shift‖)
          (Finset.mem_univ j1)
        rw [hj1_shift, norm_one] at hle; exact hle)
  have hconv : ∀ z : PAdicBase (twoCard Ksub),
      NumenConverges (doubleShiftHydra Ksub 1) (twoCosetEnumOfNumberField Ksub) hP ι z :=
    numenConverges_of_max_lt_one (twoCosetEnumOfNumberField Ksub) hP (scalarRExt_compat _ _ hSc ι)
      (scalarRExt_bound _ _ hSc ι) hmax_lt
  set X := numenExt (doubleShiftHydra Ksub 1) (twoCosetEnumOfNumberField Ksub) hP ι
  have hXO : ∀ z : PAdicBase (twoCard Ksub), X z ∈ 𝒪[TauCeti.DyadicSqrtTwo] := fun z ↦ by
    have hnorm : ‖X z‖ ≤ ‖(1 : TauCeti.DyadicSqrtTwo)‖ := by
      rw [norm_one, ← hmaxShift]
      exact norm_numenExt_le_of_isCentered_ultra _ hP hC (scalarRExt_compat _ _ hSc ι)
        (scalarRExt_bound _ _ hSc ι) (fun j ↦ (hmax_lt j).le) (hconv z)
    have hvle : X z ≤ᵥ (1 : TauCeti.DyadicSqrtTwo) :=
      (TauCeti.algebraicExtensionValuativeRel_vle_iff (K := ℚ_[2]) _ _).mpr hnorm
    have h0 : X z ∈ valuationBallAddSubgroup TauCeti.DyadicSqrtTwo 0 := by
      rw [mem_valuationBallAddSubgroup_iff_normalizedAbsoluteValue_le, neg_zero, zpow_zero,
        ← map_one (TauCeti.normalizedAbsoluteValue TauCeti.DyadicSqrtTwo)]
      exact (TauCeti.normalizedAbsoluteValue_le_normalizedAbsoluteValue_iff _ _).mpr
        ((ValuativeRel.valuation _).vle_iff_le.mp hvle)
    rwa [mem_valuationBallAddSubgroup_zero_iff] at h0
  have h1_not_ball : (1 : TauCeti.DyadicSqrtTwo) ∉
      valuationBallAddSubgroup TauCeti.DyadicSqrtTwo (1 : ℤ) := by
    rw [mem_valuationBallAddSubgroup_iff_normalizedAbsoluteValue_le, map_one,
      TauCeti.DyadicSqrtTwo.natCard_residueField]; norm_num
  have hfeq : ∀ z : PAdicBase (twoCard Ksub),
      X z = 2 * X (PAdicBase.shift (twoCosetEnumOfNumberField Ksub).two_le z) +
          ι ((doubleShiftHydra Ksub 1).branchFin (twoCosetEnumOfNumberField Ksub)
            (PAdicBase.digit (twoCosetEnumOfNumberField Ksub).two_le 0 z)).shift := fun z ↦ by
    have h := (numenExt_functionalEq (twoCosetEnumOfNumberField Ksub) hP
      (scalarRExt_compat _ _ hSc ι) (scalarRExt_bound _ _ hSc ι)
      (hconv (PAdicBase.shift (twoCosetEnumOfNumberField Ksub).two_le z))
      (PAdicBase.digit (twoCosetEnumOfNumberField Ksub).two_le 0 z)).2
    rw [PAdicBase.mul_p_add_digit_zero (twoCosetEnumOfNumberField Ksub).two_le z] at h
    change X z = ι (scalarCoeff (doubleShiftHydra Ksub 1) (twoCosetEnumOfNumberField Ksub) hSc
      (PAdicBase.digit (twoCosetEnumOfNumberField Ksub).two_le 0 z) : Ksub) *
      X (PAdicBase.shift (twoCosetEnumOfNumberField Ksub).two_le z) + _ at h
    rw [doubleShiftHydra_scalarCoeff, map_ofNat] at h; exact h
  have hset : {z : PAdicBase (twoCard Ksub) |
      X z - 1 ∈ valuationBallAddSubgroup TauCeti.DyadicSqrtTwo (1 : ℤ)} =
      (PAdicBase.cosetBall 1 0)ᶜ := by
    ext z
    have h2x : 2 * X (PAdicBase.shift (twoCosetEnumOfNumberField Ksub).two_le z) ∈
        valuationBallAddSubgroup TauCeti.DyadicSqrtTwo (1 : ℤ) := by
      have h0 : X (PAdicBase.shift (twoCosetEnumOfNumberField Ksub).two_le z) ∈
          valuationBallAddSubgroup TauCeti.DyadicSqrtTwo 0 := by
        rw [mem_valuationBallAddSubgroup_zero_iff]; exact hXO _
      simpa using valuationBall_mul (two_mem_valuationBall_one TauCeti.DyadicSqrtTwo) h0
    have hcos : z ∈ PAdicBase.cosetBall 1 0 ↔
        PAdicBase.digit (twoCosetEnumOfNumberField Ksub).two_le 0 z =
          (twoCosetEnumOfNumberField Ksub).zeroFin := by
      rw [PAdicBase.mem_cosetBall_iff, Nat.zero_mod]
      exact ⟨fun h ↦ Fin.ext (by change PAdicBase.apprPow 1 z / twoCard Ksub ^ 0 = 0; simp [h]),
        fun h ↦ by
          have hv := congr_arg Fin.val h
          change PAdicBase.apprPow 1 z / twoCard Ksub ^ 0 = 0 at hv; simpa using hv⟩
    rw [Set.mem_compl_iff, hcos, Set.mem_ofPred_eq, hfeq z, doubleShiftHydra_shift_eq]
    by_cases hd : PAdicBase.digit (twoCosetEnumOfNumberField Ksub).two_le 0 z =
        (twoCosetEnumOfNumberField Ksub).zeroFin
    · simp only [hd, ↓reduceIte, map_zero, add_zero, not_true_eq_false, iff_false]
      intro hmem
      have hsub := (valuationBallAddSubgroup TauCeti.DyadicSqrtTwo 1).sub_mem h2x hmem
      rw [sub_sub_cancel] at hsub
      exact h1_not_ball hsub
    · simp only [hd, ↓reduceIte, map_one, add_sub_cancel_right, not_false_eq_true, iff_true]
      exact h2x
  have hLHS : ((pAdicHaar (twoCosetEnumOfNumberField Ksub).two_le
      {z | X z - 1 ∈ valuationBallAddSubgroup TauCeti.DyadicSqrtTwo (1 : ℤ)}).toReal : ℂ) ≠
      1 := by
    rw [hset, prob_compl_eq_one_sub
      (PAdicBase.measurableSet_cosetBall (twoCosetEnumOfNumberField Ksub).two_le 1 0),
      PAdicBase.pAdicHaar_cosetBall, pow_one]
    have hp_pos : (0 : ℝ) < (twoCard Ksub : ℝ) :=
      Nat.cast_pos.mpr (twoCosetEnumOfNumberField Ksub).zero_pos
    have hle1 : (twoCard Ksub : ENNReal)⁻¹ ≤ 1 := by
      rw [ENNReal.inv_le_one]
      exact_mod_cast (by have := (twoCosetEnumOfNumberField Ksub).two_le; omega : 1 ≤ twoCard Ksub)
    have htr : ((1 - (twoCard Ksub : ENNReal)⁻¹).toReal : ℝ) = 1 - (twoCard Ksub : ℝ)⁻¹ := by
      rw [ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
    rw [htr]; intro h1
    have hr : (1 : ℝ) - (twoCard Ksub : ℝ)⁻¹ = 1 := by exact_mod_cast h1
    exact inv_ne_zero hp_pos.ne' (by linarith)
  have hball_one : ∀ y : TauCeti.DyadicSqrtTwo,
      y ∈ valuationBallAddSubgroup TauCeti.DyadicSqrtTwo (-(1 : ℤ)) →
      localAddChar 2 TauCeti.DyadicSqrtTwo y = 1 := fun y hy ↦ by
    apply localAddChar_eq_one_of_mem_valuationBall_neg_differentExponent (q := 2)
    rw [TauCeti.DyadicSqrtTwo.differentExponent_eq_three]
    exact valuationBall_mono_of_le (by omega : -(3 : ℤ) ≤ -(1 : ℤ)) hy
  have hRHS : ((Nat.card (dualBallSubgroup TauCeti.DyadicSqrtTwo 1) : ℂ)⁻¹) *
      ∑ t ∈ dualBallFinset TauCeti.DyadicSqrtTwo 1,
        charFunc (localAddChar 2 TauCeti.DyadicSqrtTwo) X
            (twoCosetEnumOfNumberField Ksub).two_le (Quotient.out t) *
          localAddChar 2 TauCeti.DyadicSqrtTwo (Quotient.out t * 1) = 1 := by
    have hterm : ∀ t ∈ dualBallFinset TauCeti.DyadicSqrtTwo 1,
        charFunc (localAddChar 2 TauCeti.DyadicSqrtTwo) X
            (twoCosetEnumOfNumberField Ksub).two_le (Quotient.out t) *
          localAddChar 2 TauCeti.DyadicSqrtTwo (Quotient.out t * 1) = 1 := fun t ht ↦ by
      have htball := out_mem_valuationBall_of_mem_dualBallSubgroup (mem_dualBallFinset.mp ht)
      have hpt : ∀ z : PAdicBase (twoCard Ksub),
          localAddChar 2 TauCeti.DyadicSqrtTwo (-(Quotient.out t * X z)) = 1 := fun z ↦
        hball_one _ <| neg_mem_iff.mpr <| by
          have hp := valuationBall_mul htball
            (by rw [mem_valuationBallAddSubgroup_zero_iff]; exact hXO z)
          rwa [add_zero] at hp
      have hcf : charFunc (localAddChar 2 TauCeti.DyadicSqrtTwo) X
          (twoCosetEnumOfNumberField Ksub).two_le (Quotient.out t) = 1 := by
        change ∫ z, localAddChar 2 TauCeti.DyadicSqrtTwo (-(Quotient.out t * X z)) ∂_ = 1
        simp [hpt, integral_const]
      rw [hcf, hball_one _ (by simpa using htball), mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, card_dualBallFinset]
    have hcard : (Nat.card (dualBallSubgroup TauCeti.DyadicSqrtTwo 1) : ℂ) ≠ 0 := by
      rw [natCard_dualBallSubgroup, TauCeti.DyadicSqrtTwo.natCard_residueField]; norm_num
    exact inv_mul_cancel₀ hcard
  refine ⟨TauCeti.DyadicSqrtTwo.ramificationIndex_eq_two,
    TauCeti.DyadicSqrtTwo.inertiaDegree_eq_one,
    TauCeti.DyadicSqrtTwo.differentExponent_eq_three, one_mem _,
    Ksub, inferInstance, inferInstance, ι, twoIdeal Ksub, twoCard Ksub,
    twoCosetEnumOfNumberField Ksub, doubleShiftHydra Ksub 1, hP, hSc, hfinrank, hC,
    doubleShiftHydra_contractionProd_lt_one 1 ι h2norm,
    fun j ↦ (hmax_lt j).le, ⟨j1, by rw [hj1_shift]; exact one_ne_zero⟩, hmaxShift, ?_⟩
  change ((pAdicHaar (twoCosetEnumOfNumberField Ksub).two_le
    {z | X z - 1 ∈ valuationBallAddSubgroup TauCeti.DyadicSqrtTwo (1 : ℤ)}).toReal : ℂ) ≠ _
  rwa [hRHS]
end RamifiedCounterexample
end Papers.arxiv_2601_17030
