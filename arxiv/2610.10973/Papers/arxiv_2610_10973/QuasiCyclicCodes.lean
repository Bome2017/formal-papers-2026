module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeow Meng Chee, "A $G$-Invariant
   Erdős--Hanani Theorem with Applications to Optical Orthogonal and Constant-Weight Codes",
   arXiv:2610.10973, https://arxiv.org/abs/2610.10973. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ConstantWeight
public import Papers.arxiv_2610_10973.GroupOOC

import Mathlib.Algebra.BigOperators.Field
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Positivity

/-!
# Cyclic and Quasi-Cyclic Binary Constant-Weight Codes

Formalizes cyclic and quasi-cyclic binary constant-weight codes and their exact and asymptotic
packing correspondences for `arXiv:2610.10973`:
- **Rödl Attainment for $A(n, 2\delta, w)$**: `binaryMaxConstantWeightCodeCard_two_eq`,
  `binaryMaxConstantWeightCodeCard_le_johnsonPackingBound`,
  `binaryMaxConstantWeightCodeCard_bounds`, and
  `tendsto_binaryMaxConstantWeightCodeCard_div_choose`.
- **Cyclic Shift Subgroup of Index $\ell$**: `cyclicShiftSubgroup`, semiregular/cyclic instances,
  `involutionCount_cyclicShiftSubgroup_le_one`, and `card_cyclicShiftSubgroup`.
- **Quasi-Cyclic & Free Quasi-Cyclic Codes**: `IsQuasiCyclicCWCode`, `IsFreeQuasiCyclicCWCode`,
  support-packing equivalences, `freeQuasiCyclicCWMaxCard`, and `quasiCyclicCWMaxCard`.
- **Uniform Asymptotics, Endpoints & Witnesses**:
  `freeQuasiCyclicCWMaxCard_eq_freeInvariantPackingNum`,
  `freeQuasiCyclicCWMaxCard_asymptotic_uniform`, `ℓ = 1` OOC and `ℓ = n` specializations,
  unrestricted `Q` asymptotics, and concrete witnesses on `ZMod 7` and `ZMod 6`.

## Source correspondence
- `G-invariant.tex` (`arXiv:2610.10973`), Subsection 5.2 (`sec:cw`,
  lines 963–1036): Rödl attainment for `A(n, 2δ, w)`, index-`ℓ` quasi-cyclic codes, Corollary 18
  (`cor:cyclic`), `ℓ = 1` OOC and `ℓ = n` specializations, and unrestricted maximum `Q`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2610_10973
open Finset MulAction Coding TauCeti
open scoped Finset Nat Pointwise Multiplicative

private lemma tendsto_one_of_sandwich {α : Type*} (num den : α → ℝ) (l : Filter α)
    (h : ∀ ε > 0, ∀ᶠ k in l, 0 < den k ∧ (1 - ε) * den k ≤ num k ∧ num k ≤ den k) :
    Filter.Tendsto (fun k ↦ num k / den k) l (nhds 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [h (ε / 2) (by linarith)] with k ⟨hd, hlow, hup⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(le_div_iff₀ hd).mpr hlow], by linarith [(div_le_one hd).mpr hup]⟩

private lemma one_le_binaryMaxConstantWeightCodeCard {n d w : ℕ} (hwn : w ≤ n) :
    1 ≤ binaryMaxConstantWeightCodeCard n d w := by
  obtain ⟨S, hS⟩ := Finset.powersetCard_nonempty.mpr
    (show w ≤ #(univ : Finset (Fin n)) by simpa using hwn)
  have hC := isConstantWeightCode_singleton d
    ((hammingNorm_binarySupportEquiv_symm (Fin n) S).trans (mem_powersetCard.mp hS).2)
  simpa using hC.card_le_maxConstantWeightCodeCard (Fintype.card_fin n) (ZMod.card 2)

/-! ### 1. Rödl Asymptotic Attainment for $A(n, 2\delta, w)$ -/
section RodlConstantWeight
/-- At minimum distance `2` (`δ = 1`) and `1 ≤ w`, `A(n, 2, w) = n.choose w`. -/
theorem binaryMaxConstantWeightCodeCard_two_eq (n : ℕ) {w : ℕ} (hw : 1 ≤ w) :
    binaryMaxConstantWeightCodeCard n 2 w = n.choose w := by
  have heq := binaryMaxConstantWeightCodeCard_eq_packingNum (Fin n) (w := w) (δ := 1) hw
  simpa [Fintype.card_fin, show w - 1 + 1 = w by omega, Finset.packingNum_self_eq_choose] using heq
/-- Nested-floor Johnson upper bound on `A(n, 2δ, w)` (`1 ≤ δ ≤ w`). -/
theorem binaryMaxConstantWeightCodeCard_le_johnsonPackingBound (n : ℕ) {w δ : ℕ}
    (hδ1 : 1 ≤ δ) (hδw : δ ≤ w) :
    binaryMaxConstantWeightCodeCard n (2 * δ) w ≤ johnsonPackingBound n w (w - δ + 1) := by
  have h1 := binaryMaxConstantWeightCodeCard_eq_packingNum (Fin n) hδw
  have h2 := packingNum_le_johnsonPackingBound (Fin n) (k := w) (t := w - δ + 1)
    (by omega) (by omega)
  simpa [Fintype.card_fin] using h1.trans_le h2
/-- Threshold sandwich bounds for `A(n, 2δ, w)` (`1 ≤ δ`, `δ + 1 ≤ w`). -/
theorem binaryMaxConstantWeightCodeCard_bounds {w δ : ℕ} (hδ : 1 ≤ δ) (hw : δ + 1 ≤ w)
    {ε : ℝ} (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (1 - ε) * (n.choose (w - δ + 1) : ℝ) / (w.choose (w - δ + 1) : ℝ) ≤
          (binaryMaxConstantWeightCodeCard n (2 * δ) w : ℝ) ∧
        (binaryMaxConstantWeightCodeCard n (2 * δ) w : ℝ) ≤
          (n.choose (w - δ + 1) : ℝ) / (w.choose (w - δ + 1) : ℝ) := by
  rcases eq_or_lt_of_le hδ with rfl | hδ2
  · refine ⟨0, fun n _ ↦ ?_⟩
    rw [show 2 * 1 = 2 by rfl, binaryMaxConstantWeightCodeCard_two_eq n (by omega),
      show w - 1 + 1 = w by omega, Nat.choose_self, Nat.cast_one, div_one, div_one]
    exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (n.choose w)], le_refl _⟩
  · obtain ⟨v₀, hv₀⟩ := packingNum_ge_of_card_ge.{0} w (w - δ + 1) (by omega) (by omega) ε hε
    refine ⟨v₀, fun n hn ↦ ⟨?_, binaryMaxConstantWeightCodeCard_le_choose_div n hδ (by omega)⟩⟩
    have hlow := hv₀ (V := Fin n) (by simpa [Fintype.card_fin] using hn)
    have heq := binaryMaxConstantWeightCodeCard_eq_packingNum (Fin n) (w := w) (δ := δ) (by omega)
    rw [Fintype.card_fin] at hlow heq; exact hlow.trans_eq (by exact_mod_cast heq.symm)
/-- Asymptotic attainment of the first-order Johnson bound for `A(n, 2δ, w)`. -/
theorem tendsto_binaryMaxConstantWeightCodeCard_div_choose {w δ : ℕ} (hδ : 1 ≤ δ) (hw : δ + 1 ≤ w) :
    Filter.Tendsto (fun n : ℕ ↦ (binaryMaxConstantWeightCodeCard n (2 * δ) w : ℝ) /
      ((n.choose (w - δ + 1) : ℝ) / (w.choose (w - δ + 1) : ℝ))) Filter.atTop (nhds 1) := by
  refine tendsto_one_of_sandwich _ _ Filter.atTop fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := binaryMaxConstantWeightCodeCard_bounds hδ hw hε
  rw [Filter.eventually_atTop]; refine ⟨max N₀ w, fun n hn ↦ ?_⟩
  obtain ⟨hlow, hup⟩ := hN₀ n ((le_max_left N₀ w).trans hn)
  have hwn : w ≤ n := (le_max_right N₀ w).trans hn
  exact ⟨div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))), by rwa [mul_div_assoc'], hup⟩
end RodlConstantWeight

/-! ### 2. Cyclic Shift Subgroup of Index `ℓ` -/
section CyclicShiftSubgroup
/-- Subgroup of `Multiplicative (ZMod n)` generated by the cyclic shift by `ℓ` positions. -/
def cyclicShiftSubgroup (n ℓ : ℕ) : Subgroup (Multiplicative (ZMod n)) :=
  Subgroup.zpowers (Multiplicative.ofAdd (ℓ : ZMod n))
lemma cyclicShiftSubgroup_def (n ℓ : ℕ) :
    cyclicShiftSubgroup n ℓ = Subgroup.zpowers (Multiplicative.ofAdd (ℓ : ZMod n)) := by rfl
/-- Membership characterization for `cyclicShiftSubgroup n ℓ` (`[NeZero n]`). -/
theorem mem_cyclicShiftSubgroup_iff_exists_zmod {n ℓ : ℕ} [NeZero n]
    {g : Multiplicative (ZMod n)} : g ∈ cyclicShiftSubgroup n ℓ ↔
      ∃ a : ZMod n, Multiplicative.ofAdd (a * (ℓ : ZMod n)) = g := by
  rw [cyclicShiftSubgroup_def, Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨(m : ZMod n), by rw [← hm, ← zsmul_eq_mul, ofAdd_zsmul]⟩,
    fun ⟨a, ha⟩ ↦ ⟨(a.val : ℤ), ?_⟩⟩
  rw [← ha, ← ofAdd_zsmul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
/-- Computable membership decidability for `cyclicShiftSubgroup n ℓ` (`[NeZero n]`). -/
instance instDecidablePredMemCyclicShiftSubgroup (n ℓ : ℕ) [NeZero n] :
    DecidablePred (· ∈ cyclicShiftSubgroup n ℓ) :=
  fun _ ↦ decidable_of_iff _ mem_cyclicShiftSubgroup_iff_exists_zmod.symm
/-- `cyclicShiftSubgroup n ℓ` acts semiregularly (`IsCancelSMul`) on `ZMod n`. -/
instance instIsCancelSMulCyclicShiftSubgroup (n ℓ : ℕ) :
    IsCancelSMul (cyclicShiftSubgroup n ℓ) (ZMod n) where
  left_cancel' g x y h := IsCancelSMul.left_cancel (g : Multiplicative (ZMod n)) x y h
  right_cancel' g₁ g₂ x h := Subtype.ext (IsCancelSMul.right_cancel
    (g₁ : Multiplicative (ZMod n)) (g₂ : Multiplicative (ZMod n)) x h)
/-- `cyclicShiftSubgroup n ℓ` is cyclic. -/
instance instIsCyclicCyclicShiftSubgroup (n ℓ : ℕ) : IsCyclic (cyclicShiftSubgroup n ℓ) := by
  rw [cyclicShiftSubgroup_def]; infer_instance
/-- Being cyclic, `cyclicShiftSubgroup n ℓ` has at most one involution. -/
theorem involutionCount_cyclicShiftSubgroup_le_one (n ℓ : ℕ) :
    Group.involutionCount (cyclicShiftSubgroup n ℓ) ≤ 1 :=
  Group.involutionCount_le_one_of_isCyclic (cyclicShiftSubgroup n ℓ)
/-- `Nat.card` form of the order of `cyclicShiftSubgroup n ℓ` (`[NeZero n]`, `ℓ ∣ n`). -/
theorem natCard_cyclicShiftSubgroup (n ℓ : ℕ) [NeZero n] (hℓ : ℓ ∣ n) :
    Nat.card (cyclicShiftSubgroup n ℓ) = n / ℓ := by
  rw [cyclicShiftSubgroup_def, Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf,
    ZMod.addOrderOf_coe ℓ (NeZero.ne n), Nat.gcd_eq_right hℓ]
/-- Exact cardinality `Fintype.card (cyclicShiftSubgroup n ℓ) = n / ℓ` (`[NeZero n]`, `ℓ ∣ n`). -/
theorem card_cyclicShiftSubgroup (n ℓ : ℕ) [NeZero n] (hℓ : ℓ ∣ n) :
    Fintype.card (cyclicShiftSubgroup n ℓ) = n / ℓ := by
  rw [← Nat.card_eq_fintype_card, natCard_cyclicShiftSubgroup n ℓ hℓ]
/-- At index `ℓ = 1`, `cyclicShiftSubgroup n 1` is the full translation group `⊤`. -/
@[simp] theorem cyclicShiftSubgroup_one (n : ℕ) : cyclicShiftSubgroup n 1 = ⊤ := by
  rw [Subgroup.eq_top_iff']; intro g; rw [cyclicShiftSubgroup_def, Subgroup.mem_zpowers_iff]
  rcases eq_or_ne n 0 with rfl | hn
  · let m : ℤ := g.toAdd
    exact ⟨m, by change Multiplicative.ofAdd (1 : ℤ) ^ m = g; rw [← ofAdd_zsmul, zsmul_one]; rfl⟩
  · let _ : NeZero n := ⟨hn⟩
    exact ⟨(g.toAdd.val : ℤ), by rw [← ofAdd_zsmul, zsmul_eq_mul, Nat.cast_one, mul_one,
      Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]⟩
/-- At index `ℓ = n`, `cyclicShiftSubgroup n n` is the trivial subgroup `⊥`. -/
@[simp] theorem cyclicShiftSubgroup_self (n : ℕ) : cyclicShiftSubgroup n n = ⊥ := by
  rw [cyclicShiftSubgroup_def, ZMod.natCast_self, ofAdd_zero, Subgroup.zpowers_one_eq_bot]
end CyclicShiftSubgroup

/-! ### 3. Quasi-Cyclic and Free Quasi-Cyclic Binary Constant-Weight Codes -/
section QuasiCyclicDefs
private def cyclicShiftGen (n ℓ : ℕ) : cyclicShiftSubgroup n ℓ :=
  ⟨Multiplicative.ofAdd (ℓ : ZMod n), Subgroup.mem_zpowers _⟩
private lemma inv_cyclicShiftGen_smul {n ℓ : ℕ} (i : ZMod n) :
    (cyclicShiftGen n ℓ)⁻¹ • i = i - (ℓ : ZMod n) := by
  change -(ℓ : ZMod n) + i = i - (ℓ : ZMod n); abel
/-- Binary constant-weight `(w, d)`-code in `ZMod n → ZMod 2` closed under cyclic shift by `ℓ`. -/
def IsQuasiCyclicCWCode (n ℓ w d : ℕ) [NeZero n] (C : Finset (ZMod n → ZMod 2)) : Prop :=
  IsConstantWeightCode w d C ∧ ∀ x ∈ C, (fun i ↦ x (i - (ℓ : ZMod n))) ∈ C
lemma isQuasiCyclicCWCode_def (n ℓ w d : ℕ) [NeZero n] (C : Finset (ZMod n → ZMod 2)) :
    IsQuasiCyclicCWCode n ℓ w d C =
      (IsConstantWeightCode w d C ∧ ∀ x ∈ C, (fun i ↦ x (i - (ℓ : ZMod n))) ∈ C) := by rfl
@[simp, grind =] lemma isQuasiCyclicCWCode_iff {n ℓ w d : ℕ} [NeZero n]
    {C : Finset (ZMod n → ZMod 2)} : IsQuasiCyclicCWCode n ℓ w d C ↔
      IsConstantWeightCode w d C ∧ ∀ x ∈ C, (fun i ↦ x (i - (ℓ : ZMod n))) ∈ C := by rfl
lemma isQuasiCyclicCWCode_empty (n ℓ w d : ℕ) [NeZero n] :
    IsQuasiCyclicCWCode n ℓ w d (∅ : Finset (ZMod n → ZMod 2)) :=
  ⟨isConstantWeightCode_empty w d, fun _ hx ↦ False.elim (notMem_empty _ hx)⟩
/-- Equivalence of `ℓ`-shift closure with closure under `cyclicShiftSubgroup n ℓ`. -/
theorem isQuasiCyclicCWCode_iff_forall_group {n ℓ w d : ℕ} [NeZero n]
    {C : Finset (ZMod n → ZMod 2)} : IsQuasiCyclicCWCode n ℓ w d C ↔ IsConstantWeightCode w d C ∧
      ∀ g : cyclicShiftSubgroup n ℓ, ∀ x ∈ C, (fun i ↦ x (g⁻¹ • i)) ∈ C := by
  rw [isQuasiCyclicCWCode_iff]
  refine and_congr_right fun _ ↦ ⟨fun hshift g x hx ↦ ?_, fun hgrp x hx ↦ ?_⟩
  · have hpow : ∀ k : ℕ, ∀ y ∈ C, (fun i ↦ y (((cyclicShiftGen n ℓ) ^ k)⁻¹ • i)) ∈ C := fun k ↦ by
      induction k with
      | zero => intro y hy; simpa using hy
      | succ k ih =>
        intro y hy; have hk := hshift _ (ih y hy)
        have hfun : (fun i ↦ y (((cyclicShiftGen n ℓ) ^ k)⁻¹ • (i - (ℓ : ZMod n)))) =
            (fun i ↦ y (((cyclicShiftGen n ℓ) ^ (k + 1))⁻¹ • i)) := by
          funext i; rw [← inv_cyclicShiftGen_smul i, ← mul_smul, ← mul_inv_rev, ← pow_succ']
        rwa [hfun] at hk
    obtain ⟨a, ha⟩ := mem_cyclicShiftSubgroup_iff_exists_zmod.mp g.2
    have hg_eq : g = (cyclicShiftGen n ℓ) ^ a.val := by
      apply Subtype.ext; rw [Subgroup.coe_pow, ← ha]
      change Multiplicative.ofAdd (a * (ℓ : ZMod n)) = (Multiplicative.ofAdd (ℓ : ZMod n)) ^ a.val
      rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [hg_eq]; exact hpow a.val x hx
  · simpa only [inv_cyclicShiftGen_smul] using hgrp (cyclicShiftGen n ℓ) x hx
/-- Equivalence of `IsQuasiCyclicCWCode` with `cyclicShiftSubgroup n ℓ`-invariance of supports. -/
theorem isQuasiCyclicCWCode_iff_isInvariant_support {n ℓ w d : ℕ} [NeZero n]
    {C : Finset (ZMod n → ZMod 2)} : IsQuasiCyclicCWCode n ℓ w d C ↔ IsConstantWeightCode w d C ∧
      (C.image (binarySupportEquiv (ZMod n))).IsInvariant (cyclicShiftSubgroup n ℓ) := by
  rw [isQuasiCyclicCWCode_iff_forall_group, Finset.isInvariant_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun g ↦ ⟨fun h β hβ ↦ ?_, fun h x hx ↦ ?_⟩
  · rcases mem_image.mp hβ with ⟨x, hx, rfl⟩
    rw [← binarySupportEquiv_comp_inv_smul]; exact mem_image_of_mem _ (h x hx)
  · have hmem := h _ (mem_image_of_mem (binarySupportEquiv (ZMod n)) hx)
    rw [← binarySupportEquiv_comp_inv_smul] at hmem
    rcases mem_image.mp hmem with ⟨y, hy, heq⟩
    rwa [← (binarySupportEquiv (ZMod n)).injective heq]
/-- Support-packing characterization of `IsQuasiCyclicCWCode n ℓ w (2 * δ)` (`δ ≤ w`). -/
theorem isQuasiCyclicCWCode_iff_isTPacking_and_isInvariant {n ℓ w δ : ℕ} [NeZero n] (hδ : δ ≤ w)
    {C : Finset (ZMod n → ZMod 2)} : IsQuasiCyclicCWCode n ℓ w (2 * δ) C ↔
      (C.image (binarySupportEquiv (ZMod n))).IsTPacking (w - δ + 1) n w ∧
        (C.image (binarySupportEquiv (ZMod n))).IsInvariant (cyclicShiftSubgroup n ℓ) := by
  rw [isQuasiCyclicCWCode_iff_isInvariant_support, isConstantWeightCode_binary_iff_isTPacking hδ,
    ZMod.card]
/-- Inverse-support characterization of `IsQuasiCyclicCWCode n ℓ w (2 * δ)` (`δ ≤ w`). -/
theorem isQuasiCyclicCWCode_image_binarySupportEquiv_symm_iff {n ℓ w δ : ℕ} [NeZero n]
    (hδ : δ ≤ w) {B : Finset (Finset (ZMod n))} :
    IsQuasiCyclicCWCode n ℓ w (2 * δ) (B.image (binarySupportEquiv (ZMod n)).symm) ↔
      B.IsTPacking (w - δ + 1) n w ∧ B.IsInvariant (cyclicShiftSubgroup n ℓ) := by
  have himg : (B.image (binarySupportEquiv (ZMod n)).symm).image (binarySupportEquiv (ZMod n)) =
      B := by ext S; simp
  rw [isQuasiCyclicCWCode_iff_isTPacking_and_isInvariant hδ, himg]
/-- Quasi-cyclic `(w, d)`-code of index `ℓ` in which every codeword has `n / ℓ` distinct images
under `cyclicShiftSubgroup n ℓ`. -/
def IsFreeQuasiCyclicCWCode (n ℓ w d : ℕ) [NeZero n] (C : Finset (ZMod n → ZMod 2)) : Prop :=
  IsQuasiCyclicCWCode n ℓ w d C ∧ ∀ x ∈ C, #((Finset.univ : Finset (cyclicShiftSubgroup n ℓ)).image
    (fun g : cyclicShiftSubgroup n ℓ ↦ fun i ↦ x (g⁻¹ • i))) = n / ℓ
lemma isFreeQuasiCyclicCWCode_def (n ℓ w d : ℕ) [NeZero n] (C : Finset (ZMod n → ZMod 2)) :
    IsFreeQuasiCyclicCWCode n ℓ w d C = (IsQuasiCyclicCWCode n ℓ w d C ∧
      ∀ x ∈ C, #((Finset.univ : Finset (cyclicShiftSubgroup n ℓ)).image
        (fun g : cyclicShiftSubgroup n ℓ ↦ fun i ↦ x (g⁻¹ • i))) = n / ℓ) := by rfl
@[simp, grind =] lemma isFreeQuasiCyclicCWCode_iff {n ℓ w d : ℕ} [NeZero n]
    {C : Finset (ZMod n → ZMod 2)} : IsFreeQuasiCyclicCWCode n ℓ w d C ↔
      IsQuasiCyclicCWCode n ℓ w d C ∧ ∀ x ∈ C,
        #((Finset.univ : Finset (cyclicShiftSubgroup n ℓ)).image
          (fun g : cyclicShiftSubgroup n ℓ ↦ fun i ↦ x (g⁻¹ • i))) = n / ℓ := by rfl
lemma isFreeQuasiCyclicCWCode_empty (n ℓ w d : ℕ) [NeZero n] :
    IsFreeQuasiCyclicCWCode n ℓ w d (∅ : Finset (ZMod n → ZMod 2)) :=
  ⟨isQuasiCyclicCWCode_empty n ℓ w d, fun _ hx ↦ False.elim (notMem_empty _ hx)⟩
private lemma card_orbit_word_eq_div_iff_stabilizer_eq_bot {n ℓ : ℕ} [NeZero n] (hℓ : ℓ ∣ n)
    (x : ZMod n → ZMod 2) :
    #((Finset.univ : Finset (cyclicShiftSubgroup n ℓ)).image
        (fun g : cyclicShiftSubgroup n ℓ ↦ fun i ↦ x (g⁻¹ • i))) = n / ℓ ↔
      MulAction.stabilizer (cyclicShiftSubgroup n ℓ) (binarySupportEquiv (ZMod n) x) = ⊥ := by
  let G := cyclicShiftSubgroup n ℓ; let S := binarySupportEquiv (ZMod n) x
  have himg_card : #((Finset.univ : Finset G).image (fun g : G ↦ fun i ↦ x (g⁻¹ • i))) =
      #((Finset.univ : Finset G).image (fun g : G ↦ g • S)) := by
    rw [← card_image_of_injective _ (binarySupportEquiv (ZMod n)).injective, Finset.image_image]
    exact congrArg card (Finset.image_congr fun g _ ↦ binarySupportEquiv_comp_inv_smul g x)
  have hGcard : #(Finset.univ : Finset G) = n / ℓ :=
    card_univ.trans (card_cyclicShiftSubgroup n ℓ hℓ)
  rw [himg_card, ← hGcard, Finset.card_image_iff, Subgroup.eq_bot_iff_forall]
  refine ⟨fun hinj g hg ↦ hinj (mem_coe.mpr (mem_univ g)) (mem_coe.mpr (mem_univ (1 : G)))
    ((MulAction.mem_stabilizer_iff.mp hg).trans (one_smul G S).symm), fun htriv g₁ _ g₂ _ heq ↦ ?_⟩
  dsimp only at heq
  have hstab : g₂⁻¹ * g₁ ∈ MulAction.stabilizer G S := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, heq, inv_smul_smul]
  exact (inv_mul_eq_one.mp (htriv (g₂⁻¹ * g₁) hstab)).symm
/-- Exact correspondence between free quasi-cyclic `(w, 2 * δ)`-codes (`ℓ ∣ n`, `δ ≤ w`) and free
`cyclicShiftSubgroup n ℓ`-invariant `(w - δ + 1)`-`(n, w, 1)`-packings. -/
theorem isFreeQuasiCyclicCWCode_iff_isFreeInvariantTPacking {n ℓ w δ : ℕ} [NeZero n]
    (hℓ : ℓ ∣ n) (hδ : δ ≤ w) {C : Finset (ZMod n → ZMod 2)} :
    IsFreeQuasiCyclicCWCode n ℓ w (2 * δ) C ↔
      (C.image (binarySupportEquiv (ZMod n))).IsFreeInvariantTPacking
        (cyclicShiftSubgroup n ℓ) (w - δ + 1) n w := by
  rw [isFreeQuasiCyclicCWCode_iff, isQuasiCyclicCWCode_iff_isTPacking_and_isInvariant hδ,
    Finset.isFreeInvariantTPacking_iff, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun x _ ↦ card_orbit_word_eq_div_iff_stabilizer_eq_bot hℓ x
/-- Inverse-support correspondence for `IsFreeQuasiCyclicCWCode` (`ℓ ∣ n`, `δ ≤ w`). -/
theorem isFreeQuasiCyclicCWCode_image_binarySupportEquiv_symm_iff {n ℓ w δ : ℕ} [NeZero n]
    (hℓ : ℓ ∣ n) (hδ : δ ≤ w) {B : Finset (Finset (ZMod n))} :
    IsFreeQuasiCyclicCWCode n ℓ w (2 * δ) (B.image (binarySupportEquiv (ZMod n)).symm) ↔
      B.IsFreeInvariantTPacking (cyclicShiftSubgroup n ℓ) (w - δ + 1) n w := by
  have himg : (B.image (binarySupportEquiv (ZMod n)).symm).image (binarySupportEquiv (ZMod n)) =
      B := by ext S; simp
  rw [isFreeQuasiCyclicCWCode_iff_isFreeInvariantTPacking hℓ hδ, himg]
/-- Maximum size of a free quasi-cyclic `(w, d)` constant-weight code (`0` at `n = 0`). -/
noncomputable def freeQuasiCyclicCWMaxCard (n ℓ w d : ℕ) : ℕ :=
  if hn : n = 0 then 0 else let _ : NeZero n := ⟨hn⟩
    by classical exact (Finset.univ.filter fun C ↦ IsFreeQuasiCyclicCWCode n ℓ w d C).sup card
lemma freeQuasiCyclicCWMaxCard_def (n ℓ w d : ℕ) : freeQuasiCyclicCWMaxCard n ℓ w d =
    if hn : n = 0 then 0 else let _ : NeZero n := ⟨hn⟩
      by classical exact (Finset.univ.filter fun C ↦ IsFreeQuasiCyclicCWCode n ℓ w d C).sup card :=
  by rfl
@[simp] lemma freeQuasiCyclicCWMaxCard_zero (ℓ w d : ℕ) :
    freeQuasiCyclicCWMaxCard 0 ℓ w d = 0 := by rfl
/-- Attainment of `freeQuasiCyclicCWMaxCard n ℓ w d` (`[NeZero n]`). -/
theorem exists_isFreeQuasiCyclicCWCode_card_eq (n ℓ w d : ℕ) [NeZero n] :
    ∃ C : Finset (ZMod n → ZMod 2),
      IsFreeQuasiCyclicCWCode n ℓ w d C ∧ #C = freeQuasiCyclicCWMaxCard n ℓ w d := by
  classical
  obtain ⟨C, hC, hsup⟩ := exists_mem_eq_sup
    (Finset.univ.filter fun C ↦ IsFreeQuasiCyclicCWCode n ℓ w d C)
    ⟨∅, mem_filter.mpr ⟨mem_univ _, isFreeQuasiCyclicCWCode_empty n ℓ w d⟩⟩ card
  rw [freeQuasiCyclicCWMaxCard_def, dite_eq_right_of_eq_false (eq_false (NeZero.ne n))]
  exact ⟨C, (mem_filter.mp hC).2, hsup.symm⟩
/-- Upper bound `#C ≤ freeQuasiCyclicCWMaxCard n ℓ w d` for any free quasi-cyclic code `C`. -/
theorem IsFreeQuasiCyclicCWCode.card_le_freeQuasiCyclicCWMaxCard {n ℓ w d : ℕ} [NeZero n]
    {C : Finset (ZMod n → ZMod 2)} (hC : IsFreeQuasiCyclicCWCode n ℓ w d C) :
    #C ≤ freeQuasiCyclicCWMaxCard n ℓ w d := by
  classical
  rw [freeQuasiCyclicCWMaxCard_def, dite_eq_right_of_eq_false (eq_false (NeZero.ne n))]
  exact le_sup (mem_filter.mpr ⟨mem_univ _, hC⟩)
/-- Maximum size of an unrestricted quasi-cyclic `(w, d)` constant-weight code (`0` at `n = 0`). -/
noncomputable def quasiCyclicCWMaxCard (n ℓ w d : ℕ) : ℕ :=
  if hn : n = 0 then 0 else let _ : NeZero n := ⟨hn⟩
    by classical exact (Finset.univ.filter fun C ↦ IsQuasiCyclicCWCode n ℓ w d C).sup card
lemma quasiCyclicCWMaxCard_def (n ℓ w d : ℕ) : quasiCyclicCWMaxCard n ℓ w d =
    if hn : n = 0 then 0 else let _ : NeZero n := ⟨hn⟩
      by classical exact (Finset.univ.filter fun C ↦ IsQuasiCyclicCWCode n ℓ w d C).sup card := by
  rfl
@[simp] lemma quasiCyclicCWMaxCard_zero (ℓ w d : ℕ) : quasiCyclicCWMaxCard 0 ℓ w d = 0 := by rfl
/-- Attainment of `quasiCyclicCWMaxCard n ℓ w d` (`[NeZero n]`). -/
theorem exists_isQuasiCyclicCWCode_card_eq (n ℓ w d : ℕ) [NeZero n] :
    ∃ C : Finset (ZMod n → ZMod 2),
      IsQuasiCyclicCWCode n ℓ w d C ∧ #C = quasiCyclicCWMaxCard n ℓ w d := by
  classical
  obtain ⟨C, hC, hsup⟩ := exists_mem_eq_sup
    (Finset.univ.filter fun C ↦ IsQuasiCyclicCWCode n ℓ w d C)
    ⟨∅, mem_filter.mpr ⟨mem_univ _, isQuasiCyclicCWCode_empty n ℓ w d⟩⟩ card
  rw [quasiCyclicCWMaxCard_def, dite_eq_right_of_eq_false (eq_false (NeZero.ne n))]
  exact ⟨C, (mem_filter.mp hC).2, hsup.symm⟩
/-- Upper bound `#C ≤ quasiCyclicCWMaxCard n ℓ w d` for any quasi-cyclic code `C`. -/
theorem IsQuasiCyclicCWCode.card_le_quasiCyclicCWMaxCard {n ℓ w d : ℕ} [NeZero n]
    {C : Finset (ZMod n → ZMod 2)} (hC : IsQuasiCyclicCWCode n ℓ w d C) :
    #C ≤ quasiCyclicCWMaxCard n ℓ w d := by
  classical
  rw [quasiCyclicCWMaxCard_def, dite_eq_right_of_eq_false (eq_false (NeZero.ne n))]
  exact le_sup (mem_filter.mpr ⟨mem_univ _, hC⟩)
/-- Monotonicity `freeQuasiCyclicCWMaxCard n ℓ w d ≤ quasiCyclicCWMaxCard n ℓ w d`. -/
theorem freeQuasiCyclicCWMaxCard_le_quasiCyclicCWMaxCard (n ℓ w d : ℕ) :
    freeQuasiCyclicCWMaxCard n ℓ w d ≤ quasiCyclicCWMaxCard n ℓ w d := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  let _ : NeZero n := ⟨hn⟩; obtain ⟨C, hC, hcard⟩ := exists_isFreeQuasiCyclicCWCode_card_eq n ℓ w d
  exact hcard ▸ hC.1.card_le_quasiCyclicCWMaxCard
/-- Upper bound `quasiCyclicCWMaxCard n ℓ w d ≤ binaryMaxConstantWeightCodeCard n d w`. -/
theorem quasiCyclicCWMaxCard_le_binaryMaxConstantWeightCodeCard (n ℓ w d : ℕ) :
    quasiCyclicCWMaxCard n ℓ w d ≤ binaryMaxConstantWeightCodeCard n d w := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  let _ : NeZero n := ⟨hn⟩; obtain ⟨C, hC, hcard⟩ := exists_isQuasiCyclicCWCode_card_eq n ℓ w d
  exact hcard ▸ hC.1.card_le_maxConstantWeightCodeCard (ZMod.card n) (ZMod.card 2)
end QuasiCyclicDefs

/-! ### 4. Exact Packing Identity and Uniform Asymptotic Attainment -/
section UniformAsymptotics
/-- Exact packing identity (`[NeZero n]`, `ℓ ∣ n`, `δ ≤ w`). -/
theorem freeQuasiCyclicCWMaxCard_eq_freeInvariantPackingNum (n ℓ : ℕ) [NeZero n] {w δ : ℕ}
    (hℓ : ℓ ∣ n) (hδ : δ ≤ w) : freeQuasiCyclicCWMaxCard n ℓ w (2 * δ) =
      Finset.freeInvariantPackingNum (cyclicShiftSubgroup n ℓ) (ZMod n) w (w - δ + 1) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hcard⟩ := exists_isFreeQuasiCyclicCWCode_card_eq n ℓ w (2 * δ)
    have hB := ((isFreeQuasiCyclicCWCode_iff_isFreeInvariantTPacking hℓ hδ).mp hC).of_card_ground_eq
      (ZMod.card n).symm
    exact (hcard.symm.trans (card_image_of_injective C
      (binarySupportEquiv (ZMod n)).injective).symm).trans_le hB.card_le_freeInvariantPackingNum
  · obtain ⟨B, hB, hcard⟩ := Finset.exists_isFreeInvariantTPacking_card_eq
      (cyclicShiftSubgroup n ℓ) (ZMod n) w (w - δ + 1)
    have hC := (isFreeQuasiCyclicCWCode_image_binarySupportEquiv_symm_iff hℓ hδ).mpr
      (hB.of_card_ground_eq (ZMod.card n))
    exact (hcard.symm.trans (card_image_of_injective B
      (binarySupportEquiv (ZMod n)).symm.injective).symm).trans_le
      hC.card_le_freeQuasiCyclicCWMaxCard
/-- Orbit-size divisibility `(n / ℓ) ∣ freeQuasiCyclicCWMaxCard n ℓ w (2 * δ)`. -/
theorem div_dvd_freeQuasiCyclicCWMaxCard (n ℓ : ℕ) [NeZero n] {w δ : ℕ} (hℓ : ℓ ∣ n)
    (hδ : δ ≤ w) : (n / ℓ) ∣ freeQuasiCyclicCWMaxCard n ℓ w (2 * δ) := by
  rw [freeQuasiCyclicCWMaxCard_eq_freeInvariantPackingNum n ℓ hℓ hδ]
  obtain ⟨B, hB, hcard⟩ :=
    Finset.exists_isFreeInvariantTPacking_card_eq (cyclicShiftSubgroup n ℓ) (ZMod n) w (w - δ + 1)
  rw [← hcard, ← natCard_cyclicShiftSubgroup n ℓ hℓ]; exact hB.natCard_dvd_card
/-- Uniform asymptotic attainment for free quasi-cyclic binary constant-weight codes (`2 ≤ δ`,
`δ + 1 ≤ w`) over all divisors `ℓ ∣ n`. -/
theorem freeQuasiCyclicCWMaxCard_asymptotic_uniform {w δ : ℕ} (hδ : 2 ≤ δ) (hw : δ + 1 ≤ w)
    {ε : ℝ} (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ {n ℓ : ℕ} [NeZero n], ℓ ∣ n → N₀ ≤ n →
      (1 - ε) * (n.choose (w - δ + 1) : ℝ) / (w.choose (w - δ + 1) : ℝ) ≤
          (freeQuasiCyclicCWMaxCard n ℓ w (2 * δ) : ℝ) ∧
        (freeQuasiCyclicCWMaxCard n ℓ w (2 * δ) : ℝ) ≤
          (n.choose (w - δ + 1) : ℝ) / (w.choose (w - δ + 1) : ℝ) ∧
        (1 - ε) * (binaryMaxConstantWeightCodeCard n (2 * δ) w : ℝ) ≤
          (freeQuasiCyclicCWMaxCard n ℓ w (2 * δ) : ℝ) ∧
        (freeQuasiCyclicCWMaxCard n ℓ w (2 * δ) : ℝ) ≤
          (binaryMaxConstantWeightCodeCard n (2 * δ) w : ℝ) := by
  let ε' : ℝ := min ε (1 / 2)
  have hsub_le : 1 - ε ≤ 1 - ε' := by linarith [min_le_left ε (1 / 2)]
  have h1sub : 0 ≤ 1 - ε' := by linarith [min_le_right ε (1 / 2)]
  obtain ⟨v₁, hv₁⟩ := freeInvariantPackingNum_bounds_of_involutionCount_le_three.{0, 0}
    w (w - δ + 1) (by omega) (by omega) ε' (lt_min hε (by norm_num))
  refine ⟨v₁, fun {n ℓ} _ hℓ hn ↦ ?_⟩
  have hinv : Group.involutionCount (cyclicShiftSubgroup n ℓ) ≤ 3 :=
    (involutionCount_cyclicShiftSubgroup_le_one n ℓ).trans (by decide)
  obtain ⟨hlow', hup_ch⟩ :=
    hv₁ (G := cyclicShiftSubgroup n ℓ) (V := ZMod n) hinv (by simpa [ZMod.card] using hn)
  rw [ZMod.card, ← freeQuasiCyclicCWMaxCard_eq_freeInvariantPackingNum n ℓ hℓ (by omega)]
    at hlow' hup_ch
  have hlow_ch : (1 - ε) * (n.choose (w - δ + 1) : ℝ) / (w.choose (w - δ + 1) : ℝ) ≤
      (freeQuasiCyclicCWMaxCard n ℓ w (2 * δ) : ℝ) := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_right hsub_le (by positivity)).trans (by rwa [← mul_div_assoc])
  have hA_le := binaryMaxConstantWeightCodeCard_le_choose_div n (w := w) (δ := δ)
    (by omega) (by omega)
  have hlow_A : (1 - ε) * (binaryMaxConstantWeightCodeCard n (2 * δ) w : ℝ) ≤
      (freeQuasiCyclicCWMaxCard n ℓ w (2 * δ) : ℝ) :=
    (mul_le_mul_of_nonneg_right hsub_le (Nat.cast_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hA_le h1sub).trans (by rwa [← mul_div_assoc]))
  exact ⟨hlow_ch, hup_ch, hlow_A, Nat.cast_le.mpr
    ((freeQuasiCyclicCWMaxCard_le_quasiCyclicCWMaxCard n ℓ w (2 * δ)).trans
      (quasiCyclicCWMaxCard_le_binaryMaxConstantWeightCodeCard n ℓ w (2 * δ)))⟩
/-- Limit form against the binomial Johnson bound along `n k → ∞` with `ℓ k ∣ n k`. -/
theorem tendsto_freeQuasiCyclicCWMaxCard_div_choose {w δ : ℕ} (hδ : 2 ≤ δ) (hw : δ + 1 ≤ w)
    {n ℓ : ℕ → ℕ} (hℓ : ∀ k, ℓ k ∣ n k) (hn : Filter.Tendsto n Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k ↦ (freeQuasiCyclicCWMaxCard (n k) (ℓ k) w (2 * δ) : ℝ) /
      (((n k).choose (w - δ + 1) : ℝ) / (w.choose (w - δ + 1) : ℝ))) Filter.atTop (nhds 1) := by
  refine tendsto_one_of_sandwich _ _ Filter.atTop fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := freeQuasiCyclicCWMaxCard_asymptotic_uniform hδ hw hε
  filter_upwards [hn.eventually (Filter.eventually_ge_atTop (max N₀ w))] with k hk
  have hnk_w : w ≤ n k := (le_max_right N₀ w).trans hk; let _ : NeZero (n k) := ⟨by omega⟩
  obtain ⟨hlow, hup, -, -⟩ := hN₀ (hℓ k) ((le_max_left N₀ w).trans hk)
  exact ⟨div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))), by rwa [mul_div_assoc'], hup⟩
/-- Limit form against `A(n k, 2δ, w)` along `n k → ∞` with `ℓ k ∣ n k` (`2 ≤ δ`, `δ + 1 ≤ w`). -/
theorem tendsto_freeQuasiCyclicCWMaxCard_div_binaryMaxConstantWeightCodeCard {w δ : ℕ}
    (hδ : 2 ≤ δ) (hw : δ + 1 ≤ w) {n ℓ : ℕ → ℕ} (hℓ : ∀ k, ℓ k ∣ n k)
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k ↦ (freeQuasiCyclicCWMaxCard (n k) (ℓ k) w (2 * δ) : ℝ) /
      (binaryMaxConstantWeightCodeCard (n k) (2 * δ) w : ℝ)) Filter.atTop (nhds 1) := by
  refine tendsto_one_of_sandwich _ _ Filter.atTop fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := freeQuasiCyclicCWMaxCard_asymptotic_uniform hδ hw hε
  filter_upwards [hn.eventually (Filter.eventually_ge_atTop (max N₀ w))] with k hk
  have hnk_w : w ≤ n k := (le_max_right N₀ w).trans hk; let _ : NeZero (n k) := ⟨by omega⟩
  obtain ⟨-, -, hlow, hup⟩ := hN₀ (hℓ k) ((le_max_left N₀ w).trans hk)
  exact ⟨Nat.cast_pos.mpr (one_le_binaryMaxConstantWeightCodeCard hnk_w), hlow, hup⟩
end UniformAsymptotics

/-! ### 5. Endpoint Specializations (`ℓ = 1`, `ℓ = n`) and Unrestricted Quasi-Cyclic Maximum `Q` -/
section SpecializationsAndUnrestricted
private def cyclicShiftSubgroupOneMulEquiv (n : ℕ) :
    cyclicShiftSubgroup n 1 ≃* Multiplicative (ZMod n) :=
  (MulEquiv.subgroupCongr (cyclicShiftSubgroup_one n)).trans Subgroup.topEquiv
private lemma isFreeInvariantTPacking_cyclicShiftSubgroup_one_iff {n t v w : ℕ} [NeZero n]
    {B : Finset (Finset (ZMod n))} :
    B.IsFreeInvariantTPacking (cyclicShiftSubgroup n 1) t v w ↔
      B.IsFreeInvariantTPacking (Multiplicative (ZMod n)) t v w := by
  rw [Finset.isFreeInvariantTPacking_iff, Finset.isFreeInvariantTPacking_iff,
    Finset.isInvariant_iff, Finset.isInvariant_iff]
  refine and_congr_right fun _ ↦ and_congr
    ⟨fun h u β hβ ↦ h ⟨u, by simp⟩ β hβ, fun h g β hβ ↦ h g.1 β hβ⟩ (forall₂_congr fun β _ ↦ ?_)
  rw [Subgroup.eq_bot_iff_forall, Subgroup.eq_bot_iff_forall]
  exact ⟨fun h u hu ↦ congrArg Subtype.val (h ⟨u, by simp⟩ hu), fun h g hg ↦ Subtype.ext (h g.1 hg)⟩
private lemma ofAdd_smul_finset_zmod {n : ℕ} (a : ZMod n) (S : Finset (ZMod n)) :
    (Multiplicative.ofAdd a) • S = S.image (· + a) := by
  ext y; simp only [mem_smul_finset, mem_image]
  exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, by change a + z = y at h; rw [← h, add_comm]⟩,
    fun ⟨z, hz, h⟩ ↦ ⟨z, hz, by change a + z = y; rw [← h, add_comm]⟩⟩
private lemma binarySupportEquiv_sub_eq_image_add {n : ℕ} [NeZero n] (x : ZMod n → ZMod 2)
    (a : ZMod n) : binarySupportEquiv (ZMod n) (fun i ↦ x (i - a)) =
      (binarySupportEquiv (ZMod n) x).image (· + a) := by
  have hshift : (fun i ↦ x (i - a)) = fun i ↦ x ((Multiplicative.ofAdd a)⁻¹ • i) := by
    funext i; change x (i - a) = x (-a + i); congr 1; abel
  rw [hshift, binarySupportEquiv_comp_inv_smul, ofAdd_smul_finset_zmod]
private lemma image_support_biUnion_shifts {n : ℕ} [NeZero n] (R : Finset (ZMod n → ZMod 2)) :
    (R.biUnion fun x ↦ (univ : Finset (ZMod n)).image fun a i ↦ x (i - a)).image
        (binarySupportEquiv (ZMod n)) =
      (R.image (binarySupportEquiv (ZMod n))).biUnion fun c ↦
        (univ : Finset (ZMod n)).image fun a ↦ c.image (· + a) := by
  ext β; simp only [mem_image, mem_biUnion, mem_univ, true_and]; constructor
  · rintro ⟨_, ⟨x, hx, a, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, a, (binarySupportEquiv_sub_eq_image_add x a).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, a, rfl⟩
    exact ⟨fun i ↦ x (i - a), ⟨x, hx, a, rfl⟩, binarySupportEquiv_sub_eq_image_add x a⟩
/-- Orbit-expansion equivalence at `ℓ = 1` (`[NeZero n]`, `1 ≤ δ ≤ w`). -/
theorem isOOC_iff_isFreeQuasiCyclicCWCode_biUnion {n w δ : ℕ} [NeZero n] (hδ : 1 ≤ δ)
    (hw : δ ≤ w) {R : Finset (ZMod n → ZMod 2)} : IsOOC n w (w - δ) R ↔
      IsFreeQuasiCyclicCWCode n 1 w (2 * δ)
          (R.biUnion fun x ↦ (univ : Finset (ZMod n)).image fun a i ↦ x (i - a)) ∧
        #(R.biUnion fun x ↦ (univ : Finset (ZMod n)).image fun a i ↦ x (i - a)) = n * #R := by
  have hlw : w - δ < w := by omega
  rw [isOOC_iff_isFreeInvariantTPacking_biUnion hlw,
    isFreeQuasiCyclicCWCode_iff_isFreeInvariantTPacking (one_dvd n) hw,
    isFreeInvariantTPacking_cyclicShiftSubgroup_one_iff, image_support_biUnion_shifts,
    ← card_image_of_injective
      (R.biUnion fun x ↦ (univ : Finset (ZMod n)).image fun a i ↦ x (i - a))
      (binarySupportEquiv (ZMod n)).injective, image_support_biUnion_shifts]
/-- Every free cyclic (`ℓ = 1`) `(w, 2 * δ)`-code `C` (`[NeZero n]`, `δ ≤ w`) admits an
orbit-representative `(n, w, w - δ)` OOC `R ⊆ C` with `#C = n * #R`. -/
theorem exists_ooc_orbitReps_of_isFreeQuasiCyclicCWCode {n w δ : ℕ} [NeZero n]
    (hw : δ ≤ w) {C : Finset (ZMod n → ZMod 2)} (hC : IsFreeQuasiCyclicCWCode n 1 w (2 * δ) C) :
    ∃ R ⊆ C, IsOOC n w (w - δ) R ∧
      C = (R.biUnion fun x ↦ (univ : Finset (ZMod n)).image fun a i ↦ x (i - a)) ∧
      #C = n * #R := by
  have h1 := (isFreeQuasiCyclicCWCode_iff_isFreeInvariantTPacking (one_dvd n) hw).mp hC
  have hB : (C.image (binarySupportEquiv (ZMod n))).IsFreeInvariantTPacking
      (Multiplicative (ZMod n)) ((w - δ) + 1) (Fintype.card (ZMod n)) w :=
    (isFreeInvariantTPacking_cyclicShiftSubgroup_one_iff.mp h1).of_card_ground_eq (ZMod.card n).symm
  obtain ⟨B₀, hB₀_sub, -, -, hBeq, hBcard, hOOC⟩ := exists_orbitReps_of_isFreeInvariantTPacking hB
  let R := B₀.image (binarySupportEquiv (ZMod n)).symm
  have hR_sub : R ⊆ C := fun x hx ↦ by
    rcases mem_image.mp hx with ⟨S, hS, rfl⟩; rcases mem_image.mp (hB₀_sub hS) with ⟨y, hy, hSy⟩
    rw [← hSy, Equiv.symm_apply_apply]; exact hy
  have hC_eq : C = R.biUnion fun x ↦ (univ : Finset (ZMod n)).image fun a i ↦ x (i - a) := by
    apply Finset.image_injective (binarySupportEquiv (ZMod n)).injective
    rw [image_support_biUnion_shifts, show R.image (binarySupportEquiv (ZMod n)) = B₀ by
      ext S; simp [R], hBeq]
    refine biUnion_congr rfl fun S _ ↦ ?_; ext β; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g.toAdd, (ofAdd_smul_finset_zmod g.toAdd S).symm.trans hg⟩,
      fun ⟨a, ha⟩ ↦ ⟨Multiplicative.ofAdd a, (ofAdd_smul_finset_zmod a S).trans ha⟩⟩
  have hC_card : #C = n * #R := by
    rw [← card_image_of_injective C (binarySupportEquiv (ZMod n)).injective, hBcard,
      Fintype.card_multiplicative, ZMod.card,
      card_image_of_injective B₀ (binarySupportEquiv (ZMod n)).symm.injective]
  exact ⟨R, hR_sub, isOOC_image_binarySupportEquiv_symm_iff.mpr hOOC, hC_eq, hC_card⟩
/-- Exact `ℓ = 1` OOC identity (`[NeZero n]`, `1 ≤ δ ≤ w`). -/
theorem freeQuasiCyclicCWMaxCard_one_eq_mul_oocMaxCard (n : ℕ) [NeZero n] {w δ : ℕ}
    (hδ : 1 ≤ δ) (hw : δ ≤ w) :
    freeQuasiCyclicCWMaxCard n 1 w (2 * δ) = n * oocMaxCard n w (w - δ) := by
  have hlw : w - δ < w := by omega
  have hcongr := (Finset.freeInvariantPackingNum_congr (cyclicShiftSubgroupOneMulEquiv n)
    (Equiv.refl (ZMod n)) (fun _ _ ↦ rfl) w (w - δ + 1)).symm
  rw [freeQuasiCyclicCWMaxCard_eq_freeInvariantPackingNum n 1 (one_dvd n) hw, hcongr,
    ← groupOOCMaxCard_mul_card_eq_freeInvariantPackingNum (Multiplicative (ZMod n)) (ZMod n) hlw,
    ← oocMaxCard_eq_groupOOCMaxCard, Fintype.card_multiplicative, ZMod.card, mul_comm]
/-- At `ℓ = n` (`[NeZero n]`), `IsQuasiCyclicCWCode n n w d` is `IsConstantWeightCode w d`. -/
theorem isQuasiCyclicCWCode_self_iff {n w d : ℕ} [NeZero n] {C : Finset (ZMod n → ZMod 2)} :
    IsQuasiCyclicCWCode n n w d C ↔ IsConstantWeightCode w d C := by
  rw [isQuasiCyclicCWCode_iff]; simp
/-- At `ℓ = n` (`[NeZero n]`), `IsFreeQuasiCyclicCWCode n n w d` is `IsConstantWeightCode w d`. -/
theorem isFreeQuasiCyclicCWCode_self_iff {n w d : ℕ} [NeZero n] {C : Finset (ZMod n → ZMod 2)} :
    IsFreeQuasiCyclicCWCode n n w d C ↔ IsConstantWeightCode w d C := by
  rw [isFreeQuasiCyclicCWCode_iff, isQuasiCyclicCWCode_self_iff, Nat.div_self (NeZero.pos n)]
  have hsub : Subsingleton (cyclicShiftSubgroup n n) := by
    rw [cyclicShiftSubgroup_self]; infer_instance
  refine and_iff_left fun x _ ↦ ?_
  rw [show (Finset.univ : Finset (cyclicShiftSubgroup n n)) = {1} by
    ext g; simp [Subsingleton.elim g 1]]; simp
/-- At `ℓ = n` (`[NeZero n]`), `freeQuasiCyclicCWMaxCard` equals
`binaryMaxConstantWeightCodeCard`. -/
@[simp] theorem freeQuasiCyclicCWMaxCard_self (n w d : ℕ) [NeZero n] :
    freeQuasiCyclicCWMaxCard n n w d = binaryMaxConstantWeightCodeCard n d w := by
  refine le_antisymm ((freeQuasiCyclicCWMaxCard_le_quasiCyclicCWMaxCard n n w d).trans
    (quasiCyclicCWMaxCard_le_binaryMaxConstantWeightCodeCard n n w d)) ?_
  obtain ⟨C, hC, hcard⟩ := exists_isConstantWeightCode_zmod_card_eq (ZMod.card n) d w
  exact hcard ▸ (isFreeQuasiCyclicCWCode_self_iff.mpr hC).card_le_freeQuasiCyclicCWMaxCard
/-- At `ℓ = n` (`[NeZero n]`), `quasiCyclicCWMaxCard` equals `binaryMaxConstantWeightCodeCard`. -/
@[simp] theorem quasiCyclicCWMaxCard_self (n w d : ℕ) [NeZero n] :
    quasiCyclicCWMaxCard n n w d = binaryMaxConstantWeightCodeCard n d w := by
  refine le_antisymm (quasiCyclicCWMaxCard_le_binaryMaxConstantWeightCodeCard n n w d) ?_
  rw [← freeQuasiCyclicCWMaxCard_self n w d]
  exact freeQuasiCyclicCWMaxCard_le_quasiCyclicCWMaxCard n n w d
/-- Sandwich `P_G(n, w, w - δ + 1) ≤ Q ≤ A(n, 2δ, w)` (`[NeZero n]`, `ℓ ∣ n`, `δ ≤ w`). -/
theorem freeInvariantPackingNum_le_quasiCyclicCWMaxCard_and_le (n ℓ : ℕ) [NeZero n] {w δ : ℕ}
    (hℓ : ℓ ∣ n) (hδ : δ ≤ w) :
    Finset.freeInvariantPackingNum (cyclicShiftSubgroup n ℓ) (ZMod n) w (w - δ + 1) ≤
        quasiCyclicCWMaxCard n ℓ w (2 * δ) ∧
      quasiCyclicCWMaxCard n ℓ w (2 * δ) ≤ binaryMaxConstantWeightCodeCard n (2 * δ) w := by
  rw [← freeQuasiCyclicCWMaxCard_eq_freeInvariantPackingNum n ℓ hℓ hδ]
  exact ⟨freeQuasiCyclicCWMaxCard_le_quasiCyclicCWMaxCard n ℓ w (2 * δ),
    quasiCyclicCWMaxCard_le_binaryMaxConstantWeightCodeCard n ℓ w (2 * δ)⟩
/-- Uniform asymptotic attainment of `(1 - o(1)) * A(n, 2δ, w)` and the binomial Johnson bound by
`quasiCyclicCWMaxCard n ℓ w (2 * δ)` over all divisors `ℓ ∣ n` (`2 ≤ δ`, `δ + 1 ≤ w`). -/
theorem quasiCyclicCWMaxCard_asymptotic_uniform {w δ : ℕ} (hδ : 2 ≤ δ) (hw : δ + 1 ≤ w)
    {ε : ℝ} (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ {n ℓ : ℕ} [NeZero n], ℓ ∣ n → N₀ ≤ n →
      (1 - ε) * (binaryMaxConstantWeightCodeCard n (2 * δ) w : ℝ) ≤
          (quasiCyclicCWMaxCard n ℓ w (2 * δ) : ℝ) ∧
        (quasiCyclicCWMaxCard n ℓ w (2 * δ) : ℝ) ≤
          (binaryMaxConstantWeightCodeCard n (2 * δ) w : ℝ) ∧
        (1 - ε) * (n.choose (w - δ + 1) : ℝ) / (w.choose (w - δ + 1) : ℝ) ≤
          (quasiCyclicCWMaxCard n ℓ w (2 * δ) : ℝ) ∧
        (quasiCyclicCWMaxCard n ℓ w (2 * δ) : ℝ) ≤
          (n.choose (w - δ + 1) : ℝ) / (w.choose (w - δ + 1) : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := freeQuasiCyclicCWMaxCard_asymptotic_uniform hδ hw hε
  refine ⟨N₀, fun {n ℓ} _ hℓ hn ↦ ?_⟩
  obtain ⟨hlow_ch, -, hlow_A, -⟩ := hN₀ hℓ hn
  have hPQ : (freeQuasiCyclicCWMaxCard n ℓ w (2 * δ) : ℝ) ≤
      (quasiCyclicCWMaxCard n ℓ w (2 * δ) : ℝ) :=
    Nat.cast_le.mpr (freeQuasiCyclicCWMaxCard_le_quasiCyclicCWMaxCard n ℓ w (2 * δ))
  have hQA : (quasiCyclicCWMaxCard n ℓ w (2 * δ) : ℝ) ≤
      (binaryMaxConstantWeightCodeCard n (2 * δ) w : ℝ) :=
    Nat.cast_le.mpr (quasiCyclicCWMaxCard_le_binaryMaxConstantWeightCodeCard n ℓ w (2 * δ))
  exact ⟨hlow_A.trans hPQ, hQA, hlow_ch.trans hPQ,
    hQA.trans (binaryMaxConstantWeightCodeCard_le_choose_div n (by omega) (by omega))⟩
/-- Limit form `Q / (n.choose t / w.choose t) → 1` along `n k → ∞` with `ℓ k ∣ n k`. -/
theorem tendsto_quasiCyclicCWMaxCard_div_choose {w δ : ℕ} (hδ : 2 ≤ δ) (hw : δ + 1 ≤ w)
    {n ℓ : ℕ → ℕ} (hℓ : ∀ k, ℓ k ∣ n k) (hn : Filter.Tendsto n Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k ↦ (quasiCyclicCWMaxCard (n k) (ℓ k) w (2 * δ) : ℝ) /
      (((n k).choose (w - δ + 1) : ℝ) / (w.choose (w - δ + 1) : ℝ))) Filter.atTop (nhds 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_freeQuasiCyclicCWMaxCard_div_choose hδ hw hℓ hn)
    ((tendsto_binaryMaxConstantWeightCodeCard_div_choose (by omega) hw).comp hn)
    (fun _ ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (freeQuasiCyclicCWMaxCard_le_quasiCyclicCWMaxCard _ _ _ _)) (by positivity))
    (fun _ ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (quasiCyclicCWMaxCard_le_binaryMaxConstantWeightCodeCard _ _ _ _))
      (by positivity))
/-- Limit form `Q / A(n k, 2δ, w) → 1` along `n k → ∞` with `ℓ k ∣ n k` (`2 ≤ δ`, `δ + 1 ≤ w`). -/
theorem tendsto_quasiCyclicCWMaxCard_div_binaryMaxConstantWeightCodeCard {w δ : ℕ}
    (hδ : 2 ≤ δ) (hw : δ + 1 ≤ w) {n ℓ : ℕ → ℕ} (hℓ : ∀ k, ℓ k ∣ n k)
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k ↦ (quasiCyclicCWMaxCard (n k) (ℓ k) w (2 * δ) : ℝ) /
      (binaryMaxConstantWeightCodeCard (n k) (2 * δ) w : ℝ)) Filter.atTop (nhds 1) := by
  refine tendsto_one_of_sandwich _ _ Filter.atTop fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := quasiCyclicCWMaxCard_asymptotic_uniform hδ hw hε
  filter_upwards [hn.eventually (Filter.eventually_ge_atTop (max N₀ w))] with k hk
  have hnk_w : w ≤ n k := (le_max_right N₀ w).trans hk; let _ : NeZero (n k) := ⟨by omega⟩
  obtain ⟨hlow, hup, -, -⟩ := hN₀ (hℓ k) ((le_max_left N₀ w).trans hk)
  exact ⟨Nat.cast_pos.mpr (one_le_binaryMaxConstantWeightCodeCard hnk_w), hlow, hup⟩
end SpecializationsAndUnrestricted

/-! ### 6. Concrete Witnesses on `ZMod 7` and `ZMod 6` -/
section ConcreteWitnesses
/-- `Coding.fanoWeightThreeCode` on `ZMod 7 → ZMod 2` is a free cyclic (`ℓ = 1`) `(3, 4)` code. -/
theorem isFreeQuasiCyclicCWCode_fanoWeightThreeCode :
    IsFreeQuasiCyclicCWCode 7 1 3 4 fanoWeightThreeCode := by
  let x₀ : ZMod 7 → ZMod 2 := (binarySupportEquiv (ZMod 7)).symm {0, 1, 3}
  have hOOC : IsOOC 7 3 (3 - 2) ({x₀} : Finset (ZMod 7 → ZMod 2)) := by
    rw [isOOC_iff]
    refine ⟨fun x hx ↦ by rw [mem_singleton.mp hx]; decide,
      fun x hx a ha ↦ by rw [mem_singleton.mp hx]; revert a ha; decide,
      fun x hx y hy hne _ ↦ absurd ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm) hne⟩
  have hbi : (({x₀} : Finset (ZMod 7 → ZMod 2)).biUnion fun x ↦
      (univ : Finset (ZMod 7)).image fun a i ↦ x (i - a)) = fanoWeightThreeCode := by
    rw [singleton_biUnion, fanoWeightThreeCode_def]
    refine Finset.image_congr fun a _ ↦ (binarySupportEquiv (ZMod 7)).injective ?_
    rw [binarySupportEquiv_sub_eq_image_add, (binarySupportEquiv (ZMod 7)).apply_symm_apply,
      (binarySupportEquiv (ZMod 7)).apply_symm_apply]; revert a; decide
  have hf := ((isOOC_iff_isFreeQuasiCyclicCWCode_biUnion
    (n := 7) (w := 3) (δ := 2) (by decide) (by decide)).mp hOOC).1
  rwa [hbi] at hf
/-- Concrete witness on `ZMod 7` (`n = 7, ℓ = 1, w = 3, δ = 2`): exact coincidence `7 = 7 = 7`. -/
theorem zmod_seven_cyclic_cw_witness :
    freeQuasiCyclicCWMaxCard 7 1 3 4 = 7 ∧ quasiCyclicCWMaxCard 7 1 3 4 = 7 ∧
      binaryMaxConstantWeightCodeCard 7 4 3 = 7 := by
  have hA := binaryMaxConstantWeightCodeCard_seven_four_three
  have hlb : 7 ≤ freeQuasiCyclicCWMaxCard 7 1 3 4 := by
    simpa [card_fanoWeightThreeCode] using
      isFreeQuasiCyclicCWCode_fanoWeightThreeCode.card_le_freeQuasiCyclicCWMaxCard
  have hPQ := freeQuasiCyclicCWMaxCard_le_quasiCyclicCWMaxCard 7 1 3 4
  have hQA := quasiCyclicCWMaxCard_le_binaryMaxConstantWeightCodeCard 7 1 3 4
  exact ⟨by omega, by omega, hA⟩
private abbrev zmodSixFreeBlocks : Finset (Finset (ZMod 6)) := {{0, 1, 3}, {2, 3, 5}, {4, 5, 1}}
private abbrev zmodSixQuasiCyclicBlocks : Finset (Finset (ZMod 6)) :=
  insert ({0, 2, 4} : Finset (ZMod 6)) zmodSixFreeBlocks
/-- The `4`-codeword index-`2` quasi-cyclic binary `(3, 4)` code on `ZMod 6` formed from
`{{0, 1, 3}, {2, 3, 5}, {4, 5, 1}, {0, 2, 4}}`. -/
def zmodSixQuasiCyclicCode : Finset (ZMod 6 → ZMod 2) :=
  (({{0, 2, 4}, {0, 1, 3}, {2, 3, 5}, {4, 5, 1}} : Finset (Finset (ZMod 6)))).image
    (binarySupportEquiv (ZMod 6)).symm
lemma zmodSixQuasiCyclicCode_def : zmodSixQuasiCyclicCode =
    (({{0, 2, 4}, {0, 1, 3}, {2, 3, 5}, {4, 5, 1}} : Finset (Finset (ZMod 6)))).image
      (binarySupportEquiv (ZMod 6)).symm := by rfl
private lemma isTPacking_and_isInvariant_zmodSixQuasiCyclicBlocks :
    zmodSixQuasiCyclicBlocks.IsTPacking 2 6 3 ∧
      zmodSixQuasiCyclicBlocks.IsInvariant (cyclicShiftSubgroup 6 2) := by
  rw [Finset.isTPacking_iff_pairwise_inter_card_lt, Finset.isInvariant_iff]
  refine ⟨⟨ZMod.card 6, by decide, by decide⟩, fun g β hβ ↦ ?_⟩
  obtain ⟨a, ha⟩ := mem_cyclicShiftSubgroup_iff_exists_zmod.mp g.2
  have hsmul : g • β = (Multiplicative.ofAdd (a * ((2 : ℕ) : ZMod 6))) • β := by
    change g.1 • β = _; rw [← ha]
  rw [hsmul]; clear ha hsmul g; revert a β hβ; decide
private lemma isFreeInvariantTPacking_zmodSixFreeBlocks :
    zmodSixFreeBlocks.IsFreeInvariantTPacking (cyclicShiftSubgroup 6 2) 2 6 3 := by
  rw [Finset.isFreeInvariantTPacking_iff, Finset.isInvariant_iff]
  refine ⟨isTPacking_and_isInvariant_zmodSixQuasiCyclicBlocks.1.subset (subset_insert _ _),
    fun g β hβ ↦ ?_, fun β hβ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := mem_cyclicShiftSubgroup_iff_exists_zmod.mp g.2
    have hsmul : g • β = (Multiplicative.ofAdd (a * ((2 : ℕ) : ZMod 6))) • β := by
      change g.1 • β = _; rw [← ha]
    rw [hsmul]; clear ha hsmul g; revert a β hβ; decide
  · rw [Subgroup.eq_bot_iff_forall]; intro g hg; rw [MulAction.mem_stabilizer_iff] at hg
    obtain ⟨a, ha⟩ := mem_cyclicShiftSubgroup_iff_exists_zmod.mp g.2
    have hsmul : (Multiplicative.ofAdd (a * ((2 : ℕ) : ZMod 6))) • β = β := by rwa [ha]
    apply Subtype.ext; change g.1 = 1; rw [← ha]; clear hg ha g; revert a β hβ hsmul; decide
/-- The codeword `(binarySupportEquiv (ZMod 6)).symm {0, 2, 4}` in `zmodSixQuasiCyclicCode` has
only `1 < 6 / 2` distinct images under `cyclicShiftSubgroup 6 2`. -/
theorem card_orbit_shortWord_zmodSix_eq_one :
    let x : ZMod 6 → ZMod 2 := (binarySupportEquiv (ZMod 6)).symm {0, 2, 4}
    x ∈ zmodSixQuasiCyclicCode ∧ #((Finset.univ : Finset (cyclicShiftSubgroup 6 2)).image
      (fun g : cyclicShiftSubgroup 6 2 ↦ fun i ↦ x (g⁻¹ • i))) = 1 := by
  intro x; refine ⟨by rw [zmodSixQuasiCyclicCode_def]; exact mem_image_of_mem _ (by simp), ?_⟩
  have hfix : ∀ g : cyclicShiftSubgroup 6 2, (fun i ↦ x (g⁻¹ • i)) = x := fun g ↦ by
    apply (binarySupportEquiv (ZMod 6)).injective; rw [binarySupportEquiv_comp_inv_smul]
    dsimp only [x]; rw [(binarySupportEquiv (ZMod 6)).apply_symm_apply]
    obtain ⟨a, ha⟩ := mem_cyclicShiftSubgroup_iff_exists_zmod.mp g.2
    change g.1 • ({0, 2, 4} : Finset (ZMod 6)) = {0, 2, 4}; rw [← ha]; clear ha g; revert a; decide
  have himg : ((Finset.univ : Finset (cyclicShiftSubgroup 6 2)).image
      (fun g : cyclicShiftSubgroup 6 2 ↦ fun i ↦ x (g⁻¹ • i))) = {x} := by
    ext y; simp only [mem_image, mem_univ, true_and, mem_singleton]
    exact ⟨fun ⟨g, hg⟩ ↦ ((hfix g).symm.trans hg).symm, fun hy ↦ ⟨1, hy ▸ hfix 1⟩⟩
  rw [himg, card_singleton]
/-- Strict separation witness on `ZMod 6` (`n = 6, ℓ = 2, w = 3, δ = 2`):
`freeQuasiCyclicCWMaxCard 6 2 3 4 = 3 < 4 = quasiCyclicCWMaxCard 6 2 3 4 =
binaryMaxConstantWeightCodeCard 6 4 3`. -/
theorem zmod_six_quasi_cyclic_separation_witness :
    IsQuasiCyclicCWCode 6 2 3 4 zmodSixQuasiCyclicCode ∧
      ¬ IsFreeQuasiCyclicCWCode 6 2 3 4 zmodSixQuasiCyclicCode ∧
      freeQuasiCyclicCWMaxCard 6 2 3 4 = 3 ∧ quasiCyclicCWMaxCard 6 2 3 4 = 4 ∧
      binaryMaxConstantWeightCodeCard 6 4 3 = 4 := by
  have hQC : IsQuasiCyclicCWCode 6 2 3 4 zmodSixQuasiCyclicCode := by
    rw [zmodSixQuasiCyclicCode_def]
    exact (isQuasiCyclicCWCode_image_binarySupportEquiv_symm_iff (by decide : 2 ≤ 3)).mpr
      isTPacking_and_isInvariant_zmodSixQuasiCyclicBlocks
  have hnotFree : ¬ IsFreeQuasiCyclicCWCode 6 2 3 4 zmodSixQuasiCyclicCode := fun hfree ↦ by
    obtain ⟨hx, hcard1⟩ := card_orbit_shortWord_zmodSix_eq_one
    have hcard3 := (isFreeQuasiCyclicCWCode_iff.mp hfree).2 _ hx; rw [hcard1] at hcard3; omega
  have hcard_QC : #zmodSixQuasiCyclicCode = 4 := by
    rw [zmodSixQuasiCyclicCode_def,
      card_image_of_injective _ (binarySupportEquiv (ZMod 6)).symm.injective]; decide
  have hA_le : binaryMaxConstantWeightCodeCard 6 4 3 ≤ 4 :=
    (binaryMaxConstantWeightCodeCard_le_johnsonPackingBound 6 (w := 3) (δ := 2)
      (by decide) (by decide)).trans_eq (by
        rw [show (2 : ℕ) = 1 + 1 by rfl, johnsonPackingBound_succ_of_one_le (le_refl 1),
          johnsonPackingBound_one])
  have hQ_ge : 4 ≤ quasiCyclicCWMaxCard 6 2 3 4 := hcard_QC ▸ hQC.card_le_quasiCyclicCWMaxCard
  have hQA := quasiCyclicCWMaxCard_le_binaryMaxConstantWeightCodeCard 6 2 3 4
  have hQ_eq : quasiCyclicCWMaxCard 6 2 3 4 = 4 := le_antisymm (hQA.trans hA_le) hQ_ge
  have hA_eq : binaryMaxConstantWeightCodeCard 6 4 3 = 4 := le_antisymm hA_le (hQ_ge.trans hQA)
  have hP_ge : 3 ≤ freeQuasiCyclicCWMaxCard 6 2 3 4 := by
    let Cfree := zmodSixFreeBlocks.image (binarySupportEquiv (ZMod 6)).symm
    have hCfree : IsFreeQuasiCyclicCWCode 6 2 3 4 Cfree :=
      (isFreeQuasiCyclicCWCode_image_binarySupportEquiv_symm_iff (by decide : 2 ∣ 6)
        (by decide : 2 ≤ 3)).mpr isFreeInvariantTPacking_zmodSixFreeBlocks
    have hc : #Cfree = 3 := by
      rw [card_image_of_injective _ (binarySupportEquiv (ZMod 6)).symm.injective]; decide
    exact hc ▸ hCfree.card_le_freeQuasiCyclicCWMaxCard
  have hP_le : freeQuasiCyclicCWMaxCard 6 2 3 4 ≤ 4 :=
    (freeQuasiCyclicCWMaxCard_le_quasiCyclicCWMaxCard 6 2 3 4).trans_eq hQ_eq
  have hdvd : (6 / 2) ∣ freeQuasiCyclicCWMaxCard 6 2 3 (2 * 2) :=
    div_dvd_freeQuasiCyclicCWMaxCard 6 2 (by decide) (by decide)
  have hP_eq : freeQuasiCyclicCWMaxCard 6 2 3 4 = 3 := by
    rcases hdvd with ⟨k, hk⟩; rw [show 6 / 2 = 3 from rfl, show 2 * 2 = 4 from rfl] at hk; omega
  exact ⟨hQC, hnotFree, hP_eq, hQ_eq, hA_eq⟩
end ConcreteWitnesses
end Papers.arxiv_2610_10973
