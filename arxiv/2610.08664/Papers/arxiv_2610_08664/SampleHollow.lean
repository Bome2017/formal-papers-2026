module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin R. Albrecht, Benjamin Benčina,
   Russell W. F. Lai, "Algorithms for Sampling Self-Orthogonal and Totally Self-Orthogonal Codes
   in Odd Characteristic", arXiv:2610.08664 (v1), https://arxiv.org/abs/2610.08664. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08664.HollowCodeSampling
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Conditioned Uniformity of `SampleCode`, `SampleHollow`, and Self-Dual Samplers

Completes Section 3.3.4 (`thm:algo:samplecode` part 4, `def:algo:samplehollow`,
`fig:algo:samplehollow`, `cor:algo:samplehollow`, plus `hollow.py` L224–248) of
Albrecht–Benčina–Lai (`arXiv:2610.08664v1`) under standard Lean axioms:

1. **Conditioned uniformity of `SampleCode` (`thm:algo:samplecode`, part 4)**: proves exact
   uniformity `condSomePMF (sampleCode K n k h χ) hnone = typedHollowMatPMF K n k h χ hne` via
   block-diagonal `GL` invariance and iterative application of `lem_hollow_unif`, together with
   nonemptiness of `TypedHollowMatSet` and `HollowMatSet` outside the impossible self-dual regime.
2. **`SampleHollow`, `SampleSelfOrthogonalCode`, `SampleSelfDualCode` (`def:algo:samplehollow`,
   `fig:algo:samplehollow`, `hollow.py`)**: formalizes `sampleHollow` (returning `sampleCode ... 1`
   when `h = k`, else sampling `χ` uniformly from `{1, -1}` and calling `sampleCode`), along with
   `sampleSelfOrthogonalCode` (`h = k`) and `sampleSelfDualCode` (`2 * k = n`, `h = k`).
3. **Analysis of `SampleHollow` (`cor:algo:samplehollow`)**: support soundness, exact abort
   characterization `sampleHollow ... none = 1 ↔ 2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1`,
   explicit Weierstrass failure bound, exact uniformity `= hollowMatPMF K n k k` when `h = k`,
   exact TV identity `| |X^{+1,h}| - |X^{-1,h}| | / (2 |X^h|) ≤ q ^ (-(k - h) / 2)` for the
   balanced conditioned mixture (`self-orthogonal.tex` L688–692), and both the exact TV identity
   `|(1 - p₁) / ((1 - p₁) + (1 - p₂)) - r₁|` and explicit upper bound
   `≤ q ^ (-(k - h) / 2) + |p₂ - p₁| / (2 * ((1 - p₁) + (1 - p₂)))` for the jointly conditioned
   output distribution `condSomePMF (sampleHollow K n k h) hnone`.
4. **Concrete non-vacuity witnesses on `ZMod 3` and `ZMod 5`**: non-degenerate `h < k`,
   self-orthogonal `h = k`, achievable self-dual (`ZMod 5`, `n = 2, k = 1` and `ZMod 3`,
   `n = 4, k = 2`), and impossible self-dual abort (`ZMod 3`, `n = 2, k = 1`).

## Source correspondence

* `self-orthogonal.tex` (`arXiv:2610.08664v1`), `hollow.py`:
  `\label{thm:algo:samplecode}`, `\label{def:algo:samplehollow}`, `\label{fig:algo:samplehollow}`,
  `\label{cor:algo:samplehollow}`, `SampleSelfOrthogonalCode`, `SampleSelfDualCode`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_08664

open Matrix Submodule
open scoped Matrix BigOperators ENNReal NNReal

/-! ### 1. Conditioned Uniform Output Distribution of `SampleCode` (`thm:algo:samplecode`) -/

section SampleCodeUniformity

private lemma tsum_option_ennreal' {α : Type*} (f : Option α → ℝ≥0∞) :
    ∑' o : Option α, f o = f none + ∑' a : α, f (some a) := by
  have hsplit := tsum_eq_add_tsum_ite (f := f) none
  let g : Option α → ℝ≥0∞ := fun x ↦ @ite ℝ≥0∞ (x = none) (Classical.propDecidable _) 0 (f x)
  have hinj : (∑' a : α, g (some a)) = ∑' o : Option α, g o :=
    Function.Injective.tsum_eq (Option.some_injective α)
      (by rintro (_ | a) hx <;> [simp [g] at hx; exact ⟨a, rfl⟩])
  rw [← show (∑' a : α, g (some a)) = ∑' a : α, f (some a) from tsum_congr fun a ↦ by simp [g],
    hinj]
  exact hsplit

private lemma tsum_some_eq_one_sub_none'' {α : Type*} (μ : PMF (Option α)) :
    ∑' a : α, μ (some a) = 1 - μ none :=
  ENNReal.eq_sub_of_add_eq (μ.apply_ne_top none)
    (by rw [add_comm, ← tsum_option_ennreal', μ.tsum_coe])

private lemma condSomePMF_congr' {α : Type*} {μ₁ μ₂ : PMF (Option α)} (heq : μ₁ = μ₂)
    (h₁ : μ₁ none ≠ 1) (h₂ : μ₂ none ≠ 1) : condSomePMF μ₁ h₁ = condSomePMF μ₂ h₂ := by
  subst heq; rfl

private lemma condSomePMF_bind_const_none {α β : Type*} (μ : PMF (Option α))
    (f : α → PMF (Option β)) (g : α → PMF β) (p : ℝ≥0∞) (hp : p ≠ 1) (hμ : μ none ≠ 1)
    (hf_none : ∀ a, some a ∈ μ.support → f a none = p)
    (hf_some : ∀ a, some a ∈ μ.support → ∀ b, f a (some b) = (1 - p) * g a b)
    (hbind : (μ.bind fun o ↦ o.elim (PMF.pure none) f) none ≠ 1) :
    condSomePMF (μ.bind fun o ↦ o.elim (PMF.pure none) f) hbind =
      (condSomePMF μ hμ).bind g := by
  let ν := μ.bind fun o ↦ o.elim (PMF.pure none) f
  obtain ⟨a₀, ha₀⟩ := exists_some_mem_support_of_none_ne_one μ hμ
  have hp_le1 : p ≤ 1 := (hf_none a₀ ha₀).symm ▸ (f a₀).coe_le_one none
  have h1p0 : 1 - p ≠ 0 := (tsub_pos_iff_lt.mpr (hp_le1.lt_of_ne hp)).ne'
  have h1ptop : 1 - p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hμ0 : 1 - μ none ≠ 0 := (tsub_pos_iff_lt.mpr ((μ.coe_le_one none).lt_of_ne hμ)).ne'
  have hμtop : 1 - μ none ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hν_none : ν none = μ none + (1 - μ none) * p := by
    rw [PMF.bind_apply, tsum_option_ennreal']; dsimp only [Option.elim]
    simp only [PMF.pure_apply_self, mul_one]
    rw [← tsum_some_eq_one_sub_none'', ← ENNReal.tsum_mul_right]
    refine congrArg (μ none + ·) (tsum_congr fun a ↦ ?_)
    by_cases ha : some a ∈ μ.support
    · rw [hf_none a ha]
    · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
  have hden_eq : 1 - ν none = (1 - μ none) * (1 - p) := by
    refine (ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top ν none) ?_).symm
    rw [hν_none, add_comm ((1 - μ none) * (1 - p)), add_assoc, ← mul_add,
      add_tsub_cancel_of_le hp_le1, mul_one, add_tsub_cancel_of_le (μ.coe_le_one none)]
  ext b
  have hnum : ν (some b) = (1 - p) * ∑' a : α, μ (some a) * g a b := by
    rw [PMF.bind_apply, tsum_option_ennreal']; dsimp only [Option.elim]
    rw [PMF.pure_apply_of_ne _ _ (Option.some_ne_none b), mul_zero, zero_add,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun a ↦ ?_
    by_cases ha : some a ∈ μ.support
    · rw [hf_some a ha b, mul_left_comm]
    · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
  rw [condSomePMF_apply, hnum, hden_eq, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hμ0) (Or.inl hμtop)]
  calc ((1 - p) * ∑' a : α, μ (some a) * g a b) * ((1 - μ none)⁻¹ * (1 - p)⁻¹)
      = ((1 - p) * (1 - p)⁻¹) * ((1 - μ none)⁻¹ * ∑' a : α, μ (some a) * g a b) := by ring
    _ = ∑' a : α, (μ (some a) / (1 - μ none)) * g a b := by
        rw [ENNReal.mul_inv_cancel h1p0 h1ptop, one_mul, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun a ↦ by rw [div_eq_mul_inv, mul_left_comm, ← mul_assoc]
    _ = ((condSomePMF μ hμ).bind g) b := by
        rw [PMF.bind_apply]; exact tsum_congr fun a ↦ by rw [condSomePMF_apply]

private lemma condSomePMF_sampleHullTrial {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n m i : ℕ} {χ : ℤ} {A : Matrix (Fin m) (Fin n) K}
    (hA : A ∈ typedHollowMatFinset K n m i χ) (hrank : 2 ≤ ((algoDual A) * (algoDual A)ᵀ).rank)
    (hne_none : sampleHullTrial K i A none ≠ 1)
    (hne_diff : (dualSoDiffHullFinset A.generatedBy).Nonempty) :
    condSomePMF (sampleHullTrial K i A) hne_none =
      (PMF.uniformFinset (dualSoDiffHullFinset A.generatedBy) hne_diff).map (appendRow A) := by
  have hAm := mem_typedHollowMatFinset.mp hA
  have hA_ok : LinearIndependent K A.row ∧ A.generatedBy.hullDim = i ∧
      2 ≤ ((algoDual A) * (algoDual A)ᵀ).rank :=
    ⟨hAm.1, by rw [Submodule.hullDim_def, hAm.2.1], hrank⟩
  set μ := sampleSelfOrthogonal (algoDual A) (linearIndependent_algoDual_row A) hrank
  have hμ_lt := sampleSelfOrthogonal_none_lt_one (algoDual A) (linearIndependent_algoDual_row A)
    hrank
  have ⟨hdisj, hunion⟩ := soVarietyFinset_euclideanDual_eq_union A.generatedBy
  have hVcard : (soVarietyFinset A.generatedBy.euclideanDual).card =
      (hullFinset A.generatedBy).card + (dualSoDiffHullFinset A.generatedBy).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  set V := ((soVarietyFinset A.generatedBy.euclideanDual).card : ℝ≥0∞)
  set H := ((hullFinset A.generatedBy).card : ℝ≥0∞)
  set D := ((dualSoDiffHullFinset A.generatedBy).card : ℝ≥0∞)
  have hV0 : V ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (nonempty_soVarietyFinset _)).ne'
  have hD0 : D ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne_diff).ne'
  have hV_eq : V = H + D := by dsimp [V, H, D]; exact_mod_cast hVcard
  have hsum_inv : H * V⁻¹ + D * V⁻¹ = 1 := by
    rw [← add_mul, ← hV_eq, ENNReal.mul_inv_cancel hV0 (ENNReal.natCast_ne_top _)]
  have hden : 1 - sampleHullTrial K i A none = (1 - μ none) * (D * V⁻¹) := by
    refine (ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top _ _) ?_).symm
    rw [sampleHullTrial_none_eq hA_ok, add_comm ((1 - μ none) * (D * V⁻¹)), add_assoc,
      mul_assoc (1 - μ none) H, ← mul_add, hsum_inv, mul_one, add_tsub_cancel_of_le hμ_lt.le]
  have h1p0 : 1 - μ none ≠ 0 := (tsub_pos_iff_lt.mpr hμ_lt).ne'
  have h1ptop : 1 - μ none ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  ext B; rw [condSomePMF_apply, sampleHullTrial_some_eq hA_ok B, hden, PMF.map_apply]
  split_ifs with hex
  · obtain ⟨y, hy, rfl⟩ := hex
    rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl h1p0) (Or.inl h1ptop),
      ENNReal.mul_inv (Or.inl hD0) (Or.inl (ENNReal.natCast_ne_top _)), inv_inv]
    have hcalc : ((1 - μ none) * V⁻¹) * ((1 - μ none)⁻¹ * (D⁻¹ * V)) = D⁻¹ := by
      calc ((1 - μ none) * V⁻¹) * ((1 - μ none)⁻¹ * (D⁻¹ * V))
          = ((1 - μ none) * (1 - μ none)⁻¹) * (V⁻¹ * V) * D⁻¹ := by ring
        _ = D⁻¹ := by
            rw [ENNReal.mul_inv_cancel h1p0 h1ptop,
              ENNReal.inv_mul_cancel hV0 (ENNReal.natCast_ne_top _), one_mul, one_mul]
    rw [hcalc, tsum_eq_single y]
    · simp [PMF.uniformFinset_apply_of_mem _ hy, D]
    · intro z hz; simp [mt (fun h ↦ (appendRow_injective A h).symm) hz]
  · rw [ENNReal.zero_div, eq_comm, tsum_eq_zero_iff]; intro y
    by_cases hy : y ∈ dualSoDiffHullFinset A.generatedBy
    · split_ifs with h
      · exact (hex ⟨y, hy, h.symm⟩).elim
      · rfl
    · simp [PMF.uniformFinset_apply_of_notMem _ hy]

private def randomizeBasis {K : Type*} [Field K] [Fintype K] [DecidableEq K] (m n : ℕ)
    (μ : PMF (Matrix (Fin m) (Fin n) K)) : PMF (Matrix (Fin m) (Fin n) K) :=
  μ.bind fun A ↦ (PMF.uniformFintype (GL (Fin m) K)).map fun U : GL (Fin m) K ↦
    (U : Matrix (Fin m) (Fin m) K) * A

private lemma gl_mul_linearIndependent_iff {K : Type*} [Field K] {m n : ℕ} (U : GL (Fin m) K)
    (A : Matrix (Fin m) (Fin n) K) :
    LinearIndependent K ((U : Matrix (Fin m) (Fin m) K) * A).row ↔ LinearIndependent K A.row := by
  have step : ∀ {V : GL (Fin m) K} {M : Matrix (Fin m) (Fin n) K},
      LinearIndependent K M.row → LinearIndependent K ((V : Matrix (Fin m) (Fin m) K) * M).row :=
    fun {V M} hM ↦ Matrix.vecMul_injective_iff.mp fun a b hab ↦ by
      have h1 : (a ᵥ* (V : Matrix (Fin m) (Fin m) K)) ᵥ* M =
          (b ᵥ* (V : Matrix (Fin m) (Fin m) K)) ᵥ* M := by simpa [Matrix.vecMul_vecMul] using hab
      simpa [Matrix.vecMul_vecMul, ← Units.val_mul] using congrArg
        (· ᵥ* ((V⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
        (Matrix.vecMul_injective_iff.mpr hM h1)
  refine ⟨fun h ↦ ?_, step⟩
  simpa [← Matrix.mul_assoc, ← Units.val_mul] using step (V := U⁻¹) h

private lemma gl_mul_mem_typedHollowMatFinset_iff {K : Type*} [Field K] [Fintype K]
    [Invertible (2 : K)] {n m j : ℕ} {χ : ℤ} (U : GL (Fin m) K)
    (A : Matrix (Fin m) (Fin n) K) :
    ((U : Matrix (Fin m) (Fin m) K) * A) ∈ typedHollowMatFinset K n m j χ ↔
      A ∈ typedHollowMatFinset K n m j χ := by
  rw [mem_typedHollowMatFinset, mem_typedHollowMatFinset,
    Matrix.generatedBy_mul_eq_of_isUnit _ _ ⟨U, rfl⟩, gl_mul_linearIndependent_iff]

private lemma uniformFintype_map_mul_right {G : Type*} [Group G] [Fintype G] (g : G) :
    (PMF.uniformFintype G).map (· * g) = PMF.uniformFintype G := by
  ext x; rw [PMF.map_apply, tsum_eq_single (x * g⁻¹)]
  · simp [PMF.uniformFintype_apply]
  · intro y hy; split_ifs with h
    · exact (hy (eq_mul_inv_iff_mul_eq.mpr h.symm)).elim
    · rfl

private lemma map_gl_mul_typedHollowMatPMF {K : Type*} [Field K] [Fintype K]
    [Invertible (2 : K)] {n m j : ℕ} {χ : ℤ} (U : GL (Fin m) K)
    (hne : Nonempty (TypedHollowMatSet K n m j χ)) :
    (typedHollowMatPMF K n m j χ hne).map (fun A ↦ (U : Matrix (Fin m) (Fin m) K) * A) =
      typedHollowMatPMF K n m j χ hne := by
  ext B; rw [PMF.map_apply, tsum_eq_single (((U⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * B)]
  · simp only [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul,
      ↓reduceIte]
    by_cases hB : B ∈ typedHollowMatFinset K n m j χ
    · have hB' : ((U⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * B ∈
          typedHollowMatFinset K n m j χ := (gl_mul_mem_typedHollowMatFinset_iff U⁻¹ B).mpr hB
      rw [typedHollowMatPMF_apply_of_mem hne (mem_typedHollowMatFinset.mp hB'),
        typedHollowMatPMF_apply_of_mem hne (mem_typedHollowMatFinset.mp hB)]
    · have hB' : ((U⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * B ∉
          typedHollowMatFinset K n m j χ :=
        fun h ↦ hB ((gl_mul_mem_typedHollowMatFinset_iff U⁻¹ B).mp h)
      rw [typedHollowMatPMF_apply_of_notMem hne (mt mem_typedHollowMatFinset.mpr hB'),
        typedHollowMatPMF_apply_of_notMem hne (mt mem_typedHollowMatFinset.mpr hB)]
  · intro A hA
    have hne_mul : B ≠ (U : Matrix (Fin m) (Fin m) K) * A := fun h ↦ hA (by
      rw [h, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul])
    simp [hne_mul]

private lemma randomizeBasis_typedHollowMatPMF {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n m j : ℕ} {χ : ℤ} (hne : Nonempty (TypedHollowMatSet K n m j χ)) :
    randomizeBasis m n (typedHollowMatPMF K n m j χ hne) = typedHollowMatPMF K n m j χ hne := by
  ext B; simp only [randomizeBasis, PMF.bind_apply, PMF.map_apply]
  have hpush : (∑' A, typedHollowMatPMF K n m j χ hne A *
      ∑' U : GL (Fin m) K, @ite ℝ≥0∞ (B = (U : Matrix (Fin m) (Fin m) K) * A)
        (Classical.propDecidable _) (PMF.uniformFintype (GL (Fin m) K) U) 0) =
      ∑' A, ∑' U : GL (Fin m) K, typedHollowMatPMF K n m j χ hne A *
        @ite ℝ≥0∞ (B = (U : Matrix (Fin m) (Fin m) K) * A) (Classical.propDecidable _)
          (PMF.uniformFintype (GL (Fin m) K) U) 0 :=
    tsum_congr fun A ↦ (ENNReal.tsum_mul_left).symm
  rw [hpush, tsum_comm]
  have hmap : ∀ U : GL (Fin m) K, (∑' A, typedHollowMatPMF K n m j χ hne A *
      @ite ℝ≥0∞ (B = (U : Matrix (Fin m) (Fin m) K) * A) (Classical.propDecidable _)
        (PMF.uniformFintype (GL (Fin m) K) U) 0) =
      PMF.uniformFintype (GL (Fin m) K) U * typedHollowMatPMF K n m j χ hne B := fun U ↦ by
    have h := congrArg (fun μ : PMF (Matrix (Fin m) (Fin n) K) ↦ μ B)
      (map_gl_mul_typedHollowMatPMF U hne)
    rw [PMF.map_apply] at h; rw [← h, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun A ↦ by
      by_cases hB : B = (U : Matrix (Fin m) (Fin m) K) * A <;> simp [hB, mul_comm]
  simp_rw [hmap, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private def blockDiagOne {K : Type*} [Zero K] [One K] {m : ℕ} (M : Matrix (Fin m) (Fin m) K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  Matrix.of fun a b ↦ match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
    | Sum.inl a', Sum.inl b' => M a' b'
    | Sum.inr _, Sum.inr _ => 1
    | _, _ => 0

private lemma blockDiagOne_one {K : Type*} [Zero K] [One K] (m : ℕ) :
    blockDiagOne (1 : Matrix (Fin m) (Fin m) K) = 1 := by
  ext a b; simp only [blockDiagOne, Matrix.of_apply, Matrix.one_apply]
  have hinj := (finSumFinEquiv (m := m) (n := 1)).symm.injective
  cases ha : finSumFinEquiv.symm a with
  | inl a' => cases hb : finSumFinEquiv.symm b with
    | inl b' =>
        by_cases h : a' = b'
        · subst h; simp [hinj (ha.trans hb.symm)]
        · have hab : a ≠ b := fun he ↦ h (Sum.inl.inj (ha.symm.trans (he ▸ hb)))
          simp [hab, h]
    | inr _ => simp [show a ≠ b from fun he ↦ by rw [he, hb] at ha; cases ha]
  | inr a' => cases hb : finSumFinEquiv.symm b with
    | inl _ => simp [show a ≠ b from fun he ↦ by rw [he, hb] at ha; cases ha]
    | inr b' =>
        have hab : a = b := hinj (ha.trans ((congrArg Sum.inr (Subsingleton.elim a' b')).trans
          hb.symm))
        simp [hab]

private lemma blockDiagOne_mul {K : Type*} [CommRing K] {m : ℕ} (M N : Matrix (Fin m) (Fin m) K) :
    blockDiagOne (M * N) = blockDiagOne M * blockDiagOne N := by
  ext a b
  have hsum := Fintype.sum_equiv (finSumFinEquiv (m := m) (n := 1)).symm
    (fun j ↦ blockDiagOne M a j * blockDiagOne N j b)
    (fun c' ↦ (match finSumFinEquiv.symm a, c' with
        | Sum.inl a', Sum.inl b' => M a' b' | Sum.inr _, Sum.inr _ => 1 | _, _ => 0) *
      (match c', finSumFinEquiv.symm b with
        | Sum.inl a', Sum.inl b' => N a' b' | Sum.inr _, Sum.inr _ => 1 | _, _ => 0))
    (fun j ↦ by simp [blockDiagOne])
  rw [Matrix.mul_apply, hsum, Fintype.sum_sum_type, Fin.sum_univ_one]
  dsimp only [blockDiagOne, Matrix.of_apply]
  cases ha : finSumFinEquiv.symm a <;> cases hb : finSumFinEquiv.symm b <;>
    simp [Matrix.mul_apply]

private def blockDiagGL {K : Type*} [Field K] {m : ℕ} (V : GL (Fin m) K) :
    GL (Fin (m + 1)) K :=
  ⟨blockDiagOne V.1, blockDiagOne V⁻¹.1,
    by rw [← blockDiagOne_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, blockDiagOne_one],
    by rw [← blockDiagOne_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, blockDiagOne_one]⟩

private lemma blockDiagOne_mul_appendRow {K : Type*} [CommRing K] {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) K) (A : Matrix (Fin m) (Fin n) K) (y : Fin n → K) :
    blockDiagOne M * appendRow A y = appendRow (M * A) y := by
  ext a j; rw [Matrix.mul_apply]
  simp only [blockDiagOne, appendRow_def, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
  rw [Equiv.sum_comp (finSumFinEquiv (m := m) (n := 1)).symm
    (fun c' ↦ (match finSumFinEquiv.symm a, c' with
        | Sum.inl a', Sum.inl b' => M a' b'
        | Sum.inr _, Sum.inr _ => 1
        | _, _ => 0) * (Matrix.fromRows A (Matrix.of ![y])) c' j),
    Fintype.sum_sum_type, Fin.sum_univ_one]
  cases ha : finSumFinEquiv.symm a with
  | inl a' => simp [Matrix.mul_apply]
  | inr a' => simp [Subsingleton.elim a' 0]

private lemma dualSoDiffHullFinset_nonempty_of_ratio {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Invertible (2 : K)] {n k h i : ℕ} (hhk : h ≤ k) (h2k : 2 * k ≤ n)
    (hi : i < h) {χ : ℤ} (hχk : h = k → χ = 1)
    (hne : ¬ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1))
    {A : Matrix (Fin (k - h + i)) (Fin n) K}
    (hA : A ∈ typedHollowMatFinset K n (k - h + i) i χ) :
    (dualSoDiffHullFinset A.generatedBy).Nonempty := by
  have hratio := card_hullFinset_div_card_soVarietyFinset_le hhk h2k hi hχk hne hA
  have hq : (3 : ℝ) ≤ Nat.card K := by exact_mod_cast FiniteField.three_le_natCard (K := K)
  have hS_pos : (0 : ℝ) < (soVarietyFinset A.generatedBy.euclideanDual).card := by
    exact_mod_cast Finset.card_pos.mpr (nonempty_soVarietyFinset _)
  have hlt_real : ((hullFinset A.generatedBy).card : ℝ) <
      ((soVarietyFinset A.generatedBy.euclideanDual).card : ℝ) := by
    rw [div_le_iff₀ hS_pos] at hratio
    exact hratio.trans_lt (mul_lt_of_lt_one_left hS_pos (inv_lt_one_of_one_lt₀ (by linarith)))
  have ⟨hdisj, hunion⟩ := soVarietyFinset_euclideanDual_eq_union A.generatedBy
  have hV : (soVarietyFinset A.generatedBy.euclideanDual).card =
      (hullFinset A.generatedBy).card + (dualSoDiffHullFinset A.generatedBy).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hlt_nat : (hullFinset A.generatedBy).card <
      (soVarietyFinset A.generatedBy.euclideanDual).card := by exact_mod_cast hlt_real
  exact Finset.card_pos.mp (by omega)

private lemma pmf_bind_congr_support {α β : Type*} (μ : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g := by
  ext b; simp only [PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]

private lemma randomizeBasis_condSomePMF_sampleCodeStage2 {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Invertible (2 : K)] {n k h : ℕ} (hhk : h ≤ k) (h2k : 2 * k ≤ n)
    (hk0 : 0 < k) {χ : ℤ} (hχ : χ = 1 ∨ χ = -1) (hχk : h = k → χ = 1)
    (hne : ¬ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1)) :
    ∀ i ≤ h, ∀ (hi_ne : sampleCodeStage2 K n k (k - h) χ i none ≠ 1)
      (hne_i : Nonempty (TypedHollowMatSet K n (k - h + i) i χ)),
      randomizeBasis (k - h + i) n (condSomePMF (sampleCodeStage2 K n k (k - h) χ i) hi_ne) =
        typedHollowMatPMF K n (k - h + i) i χ hne_i
  | 0, _, hi_ne, hne_0 => by
      have hk₀ : k - h = 0 → χ = 1 := fun h0 ↦ hχk (by omega)
      have h0_eq := sampleCodeStage2_zero K n k (k - h) χ
      have hr_ne : retryPMF k (sampleLCD K n (k - h) χ) none ≠ 1 := by rwa [← h0_eq]
      have hlcd_ne := (sampleLCD_none_lt_one K (by omega : 2 * (k - h) ≤ n) hχ hk₀).ne
      rw [condSomePMF_congr' h0_eq hi_ne hr_ne, condSomePMF_retryPMF hk0 _ hr_ne hlcd_ne,
        condSomePMF_sampleLCD K (by omega : 2 * (k - h) ≤ n) hχ hk₀ hlcd_ne hne_0]
      exact randomizeBasis_typedHollowMatPMF hne_0
  | i + 1, hi, hi1_ne, hne_i1 => by
      have hk₀ : k - h = 0 → χ = 1 := fun h0 ↦ hχk (by omega)
      have hi_lt : i < h := by omega
      have hi_ne : sampleCodeStage2 K n k (k - h) χ i none ≠ 1 :=
        (sampleCodeStage2_none_lt_one K hhk h2k hk0 hχ hχk hne i (by omega)).ne
      have hne_i := nonempty_typedHollowMatSet_stage2 K hhk h2k hχ hχk hne i (by omega)
      have ih := randomizeBasis_condSomePMF_sampleCodeStage2 hhk h2k hk0 hχ hχk hne
        i (by omega) hi_ne hne_i
      let m := k - h + i
      let g : Matrix (Fin m) (Fin n) K → PMF (Matrix (Fin (m + 1)) (Fin n) K) := fun A ↦
        if hA : A ∈ typedHollowMatFinset K n m i χ then
          (PMF.uniformFinset (dualSoDiffHullFinset A.generatedBy)
            (dualSoDiffHullFinset_nonempty_of_ratio hhk h2k hi_lt hχk hne hA)).map (appendRow A)
        else PMF.pure 0
      have hp_lt := (hullStageNoneProb_lt_bound hhk h2k hk0 hi_lt hχ hχk hne).2.2
      have hsucc_eq : sampleCodeStage2 K n k (k - h) χ (i + 1) =
          (sampleCodeStage2 K n k (k - h) χ i).bind
            (fun o ↦ o.elim (PMF.pure none) (fun A ↦ retryPMF k (sampleHullTrial K i A))) := by
        rw [sampleCodeStage2_succ]; congr 1; funext o; cases o <;> rfl
      have hsucc_ne : ((sampleCodeStage2 K n k (k - h) χ i).bind
          fun o ↦ o.elim (PMF.pure none)
            (fun A ↦ retryPMF k (sampleHullTrial K i A))) none ≠ 1 := by
        rwa [← hsucc_eq]
      have hcond_succ : condSomePMF (sampleCodeStage2 K n k (k - h) χ (i + 1)) hi1_ne =
          (condSomePMF (sampleCodeStage2 K n k (k - h) χ i) hi_ne).bind g := by
        rw [condSomePMF_congr' hsucc_eq hi1_ne hsucc_ne]
        refine condSomePMF_bind_const_none (sampleCodeStage2 K n k (k - h) χ i)
          (fun A ↦ retryPMF k (sampleHullTrial K i A)) g
          (hullStageNoneProb K n k h i χ) hp_lt.ne hi_ne (fun A hAsup ↦ ?_)
          (fun A hAsup B ↦ ?_) hsucc_ne
        · rw [retryPMF_none, sampleHullTrial_none_eq_of_mem hhk h2k hi_lt
            (sampleCodeStage2_support_spec K hk0 hk₀ i hAsup), hullStageNoneProb_def]
        · have hA := sampleCodeStage2_support_spec K hk0 hk₀ i hAsup
          have hr_eq_p : retryPMF k (sampleHullTrial K i A) none =
              hullStageNoneProb K n k h i χ := by
            rw [retryPMF_none, sampleHullTrial_none_eq_of_mem hhk h2k hi_lt hA,
              hullStageNoneProb_def]
          have htrial_ne : sampleHullTrial K i A none ≠ 1 := fun h1 ↦ hp_lt.ne (by
            rw [hullStageNoneProb_def, ← sampleHullTrial_none_eq_of_mem hhk h2k hi_lt hA, h1,
              one_pow])
          have hr_ne : retryPMF k (sampleHullTrial K i A) none ≠ 1 := hr_eq_p ▸ hp_lt.ne
          have hcond_eq : condSomePMF (retryPMF k (sampleHullTrial K i A)) hr_ne = g A := by
            rw [condSomePMF_retryPMF hk0 _ hr_ne htrial_ne]
            have hrank := two_le_rank_algoDual_mul_transpose_of_mem hhk h2k hi_lt hA
            dsimp [g]; split_ifs with hA'
            · exact condSomePMF_sampleHullTrial hA hrank htrial_ne _
            · exact (hA' hA).elim
          have hB := congrArg (fun ν : PMF (Matrix (Fin (m + 1)) (Fin n) K) ↦ ν B) hcond_eq
          rw [condSomePMF_apply] at hB
          have hmul := congrArg (· * (1 - retryPMF k (sampleHullTrial K i A) none)) hB
          rw [hr_eq_p, ENNReal.div_mul_cancel (tsub_pos_iff_lt.mpr hp_lt).ne'
            (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)] at hmul
          exact hmul.trans (mul_comm _ _)
      let H : Matrix (Fin m) (Fin n) K → PMF (Matrix (Fin (m + 1)) (Fin n) K) :=
        fun A ↦ randomizeBasis (m + 1) n (g A)
      have hinv_H : ∀ A ∈ typedHollowMatFinset K n m i χ, ∀ V : GL (Fin m) K,
          H ((V : Matrix (Fin m) (Fin m) K) * A) = H A := fun A hA V ↦ by
        have hVA := (gl_mul_mem_typedHollowMatFinset_iff V A).mpr hA
        have hgen : ((V : Matrix (Fin m) (Fin m) K) * A).generatedBy = A.generatedBy :=
          Matrix.generatedBy_mul_eq_of_isUnit _ _ ⟨V, rfl⟩
        dsimp [H, g, randomizeBasis]
        split_ifs
        rw [PMF.bind_map, PMF.bind_map]
        have hunif_eq : PMF.uniformFinset (dualSoDiffHullFinset
              ((V : Matrix (Fin m) (Fin m) K) * A).generatedBy)
              (dualSoDiffHullFinset_nonempty_of_ratio hhk h2k hi_lt hχk hne hVA) =
            PMF.uniformFinset (dualSoDiffHullFinset A.generatedBy)
              (dualSoDiffHullFinset_nonempty_of_ratio hhk h2k hi_lt hχk hne hA) := by
          simp_rw [hgen]
        rw [hunif_eq]
        refine pmf_bind_congr_support _ fun y _ ↦ ?_
        dsimp only [Function.comp_apply]
        have hstep : (PMF.uniformFintype (GL (Fin (m + 1)) K)).map
            (fun U : GL (Fin (m + 1)) K ↦ (U : Matrix (Fin (m + 1)) (Fin (m + 1)) K) *
              appendRow ((V : Matrix (Fin m) (Fin m) K) * A) y) =
            ((PMF.uniformFintype (GL (Fin (m + 1)) K)).map (· * blockDiagGL V)).map
              (fun U' : GL (Fin (m + 1)) K ↦
                (U' : Matrix (Fin (m + 1)) (Fin (m + 1)) K) * appendRow A y) := by
          rw [PMF.map_comp]; congr 1; funext U
          rw [Function.comp_apply, Units.val_mul, blockDiagGL, Units.val_mk, Matrix.mul_assoc,
            blockDiagOne_mul_appendRow]
        rw [hstep, uniformFintype_map_mul_right]
      have hrand_eq : randomizeBasis (m + 1) n (condSomePMF (sampleCodeStage2 K n k (k - h) χ
          (i + 1)) hi1_ne) =
          (randomizeBasis m n (condSomePMF (sampleCodeStage2 K n k (k - h) χ i) hi_ne)).bind H := by
        rw [hcond_succ, randomizeBasis, PMF.bind_bind, randomizeBasis, PMF.bind_bind]
        refine pmf_bind_congr_support _ fun A hAsup ↦ ?_
        rw [PMF.mem_support_iff, condSomePMF_apply] at hAsup
        have hA_mem : A ∈ typedHollowMatFinset K n m i χ :=
          sampleCodeStage2_support_spec K hk0 hk₀ i
            (by rw [PMF.mem_support_iff]; intro h0; simp [h0] at hAsup)
        rw [PMF.bind_map]; symm
        have hconst : (PMF.uniformFintype (GL (Fin m) K)).bind
              (H ∘ fun V : GL (Fin m) K ↦ (V : Matrix (Fin m) (Fin m) K) * A) =
            (PMF.uniformFintype (GL (Fin m) K)).bind (fun _ ↦ H A) :=
          pmf_bind_congr_support _ fun V _ ↦ hinv_H A hA_mem V
        rw [hconst]
        ext B; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]; rfl
      change randomizeBasis (m + 1) n (condSomePMF (sampleCodeStage2 K n k (k - h) χ
          (i + 1)) hi1_ne) = typedHollowMatPMF K n (m + 1) (i + 1) χ hne_i1
      rw [hrand_eq, ih]
      have hstep_eq : (typedHollowMatPMF K n m i χ hne_i).bind H =
          extendHollowMatStep n m i χ (by omega) hne_i hne_i1 := by
        rw [extendHollowMatStep_def]
        refine pmf_bind_congr_support _ fun A hAsup ↦ ?_
        have hA : A ∈ typedHollowMatFinset K n m i χ := by
          rw [support_typedHollowMatPMF] at hAsup; exact Finset.mem_coe.mp hAsup
        dsimp [H, g, randomizeBasis]
        split_ifs
        rw [PMF.bind_map]; rfl
      exact hstep_eq.trans (lem_hollow_unif n m i χ (by omega) hne_i hne_i1)

private lemma matrix_submatrix_mul {K : Type*} [CommRing K] {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix β β K) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e (fun c : α ↦ A (e i) (e c) * B (e c) (e j))
    (fun c' : β ↦ A (e i) c' * B c' (e j)) fun _ ↦ rfl).symm

private lemma mul_submatrix_eq {K : Type*} [CommRing K] {α β γ : Type*} [Fintype α] [Fintype β]
    (σ : α ≃ β) (M : Matrix α α K) (A : Matrix β γ K) :
    M * A.submatrix σ id = ((M.submatrix σ.symm σ.symm) * A).submatrix σ id := by
  ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply, id_eq, Equiv.symm_apply_apply]
  exact Fintype.sum_equiv σ (fun c ↦ M i c * A (σ c) j)
    (fun c' ↦ M i (σ.symm c') * A c' j) fun c ↦ by simp

private def glConjEquiv {K : Type*} [Field K] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (σ : α ≃ β) : GL α K ≃ GL β K where
  toFun U := ⟨U.1.submatrix σ.symm σ.symm, U⁻¹.1.submatrix σ.symm σ.symm,
    by rw [← matrix_submatrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
       ext i j; simp [Matrix.one_apply],
    by rw [← matrix_submatrix_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
       ext i j; simp [Matrix.one_apply]⟩
  invFun V := ⟨V.1.submatrix σ σ, V⁻¹.1.submatrix σ σ,
    by rw [← matrix_submatrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
       ext i j; simp [Matrix.one_apply],
    by rw [← matrix_submatrix_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
       ext i j; simp [Matrix.one_apply]⟩
  left_inv U := Units.ext (by ext i j; simp)
  right_inv V := Units.ext (by ext i j; simp)

/-- Nonemptiness of `TypedHollowMatSet K n k h χ` outside the impossible self-dual regime
`2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1`. -/
theorem nonempty_typedHollowMatSet_of_reg (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hhk : h ≤ k) (hk : 2 * k ≤ n) {χ : ℤ}
    (hχ : χ = 1 ∨ χ = -1) (hχk : h = k → χ = 1)
    (hne : ¬ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1)) :
    Nonempty (TypedHollowMatSet K n k h χ) := by
  obtain ⟨A, hli, hh, hχA⟩ := nonempty_typedHollowMatSet_stage2 K hhk hk hχ hχk hne h le_rfl
  let σ : Fin k ≃ Fin (k - h + h) := finCongr (Nat.sub_add_cancel hhk).symm
  have hgen := Matrix.generatedBy_submatrix_rows_eq_of_surjective A σ σ.surjective
  exact ⟨⟨A.submatrix σ id, hli.comp σ σ.injective, by rw [hgen, hh], hgen ▸ hχA⟩⟩

/-- Nonemptiness of `HollowMatSet K n k h` outside the impossible self-dual regime
`2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1`. -/
theorem nonempty_hollowMatSet_of_reg (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hhk : h ≤ k) (hk : 2 * k ≤ n)
    (hne : ¬ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1)) :
    Nonempty (HollowMatSet K n k h) := by
  obtain ⟨A, hli, hh, _⟩ :=
    nonempty_typedHollowMatSet_of_reg K hhk hk (Or.inl rfl) (fun _ ↦ rfl) hne
  exact ⟨⟨A, hli, hh⟩⟩

/-- Exact conditioned uniform output distribution (`thm:algo:samplecode`, part 4): outside the
impossible self-dual regime, conditioned on not aborting, `sampleCode K n k h χ` equals
`typedHollowMatPMF K n k h χ`. -/
theorem condSomePMF_sampleCode (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hhk : h ≤ k) (hk : 2 * k ≤ n) (hk0 : 0 < k) {χ : ℤ}
    (hχ : χ = 1 ∨ χ = -1) (hχk : h = k → χ = 1) (hnone : sampleCode K n k h χ none ≠ 1)
    (hne : Nonempty (TypedHollowMatSet K n k h χ)) :
    condSomePMF (sampleCode K n k h χ) hnone = typedHollowMatPMF K n k h χ hne := by
  have hreg : ¬ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1) :=
    fun himp ↦ hnone ((sampleCode_none_eq_one_iff K hhk hk hk0 hχ hχk).mpr himp)
  let σ : Fin k ≃ Fin (k - h + h) := finCongr (Nat.sub_add_cancel hhk).symm
  have h2_ne : sampleCodeStage2 K n k (k - h) χ h none ≠ 1 :=
    (sampleCodeStage2_none_lt_one K hhk hk hk0 hχ hχk hreg h le_rfl).ne
  have hne' := nonempty_typedHollowMatSet_stage2 K hhk hk hχ hχk hreg h le_rfl
  let fsc : Matrix (Fin (k - h + h)) (Fin n) K → PMF (Option (Matrix (Fin k) (Fin n) K)) :=
    fun A ↦ (PMF.uniformFintype (GL (Fin k) K)).map fun U : GL (Fin k) K ↦
      some ((U : Matrix (Fin k) (Fin k) K) * A.submatrix σ id)
  let gsc : Matrix (Fin (k - h + h)) (Fin n) K → PMF (Matrix (Fin k) (Fin n) K) :=
    fun A ↦ (PMF.uniformFintype (GL (Fin k) K)).map fun U : GL (Fin k) K ↦
      (U : Matrix (Fin k) (Fin k) K) * A.submatrix σ id
  have hsc : sampleCode K n k h χ =
      (sampleCodeStage2 K n k (k - h) χ h).bind fun o ↦ o.elim (PMF.pure none) fsc := by
    rw [sampleCode_of_le K n hhk χ]; congr 1; funext o; cases o <;> rfl
  have hsc_ne : ((sampleCodeStage2 K n k (k - h) χ h).bind
      fun o ↦ o.elim (PMF.pure none) fsc) none ≠ 1 := by rwa [← hsc]
  have hcond : condSomePMF (sampleCode K n k h χ) hnone =
      (condSomePMF (sampleCodeStage2 K n k (k - h) χ h) h2_ne).bind gsc := by
    rw [condSomePMF_congr' hsc hnone hsc_ne]
    refine condSomePMF_bind_const_none (sampleCodeStage2 K n k (k - h) χ h) fsc gsc 0 zero_ne_one
      h2_ne (fun A _ ↦ by
        dsimp only [fsc]
        rw [PMF.map_apply, tsum_fintype]; exact Finset.sum_eq_zero fun _ _ ↦ by simp)
      (fun A _ B ↦ by
        dsimp only [fsc, gsc]
        rw [tsub_zero, one_mul, PMF.map_apply, PMF.map_apply]
        exact tsum_congr fun U ↦ by simp)
      hsc_ne
  have hconj : ∀ A : Matrix (Fin (k - h + h)) (Fin n) K, gsc A =
      ((PMF.uniformFintype (GL (Fin (k - h + h)) K)).map fun V : GL (Fin (k - h + h)) K ↦
          (V : Matrix (Fin (k - h + h)) (Fin (k - h + h)) K) * A).map
        (·.submatrix σ id) := fun A ↦ by
    have hunif_eq : (PMF.uniformFintype (GL (Fin k) K)).map (glConjEquiv σ) =
        PMF.uniformFintype (GL (Fin (k - h + h)) K) := by
      ext V; rw [PMF.map_apply, tsum_eq_single ((glConjEquiv σ).symm V)]
      · simp [PMF.uniformFintype_apply, Fintype.card_congr (glConjEquiv σ)]
      · intro U hU
        split_ifs with h
        · exact (hU ((glConjEquiv σ).eq_symm_apply.mpr h.symm)).elim
        · rfl
    dsimp [gsc]; rw [← hunif_eq, PMF.map_comp, PMF.map_comp]
    congr 1; funext U; exact mul_submatrix_eq σ U.1 A
  have hbind_eq : (condSomePMF (sampleCodeStage2 K n k (k - h) χ h) h2_ne).bind gsc =
      (randomizeBasis (k - h + h) n
        (condSomePMF (sampleCodeStage2 K n k (k - h) χ h) h2_ne)).map (·.submatrix σ id) := by
    dsimp only [randomizeBasis]
    rw [PMF.map_bind]
    exact pmf_bind_congr_support _ fun A _ ↦ hconj A
  rw [hcond, hbind_eq,
    randomizeBasis_condSomePMF_sampleCodeStage2 hhk hk hk0 hχ hχk hreg h le_rfl h2_ne hne']
  ext B; rw [PMF.map_apply, tsum_eq_single (B.submatrix σ.symm id)]
  · have hsub_id : (B.submatrix σ.symm id).submatrix σ id = B := by ext i j; simp
    simp only [hsub_id, ↓reduceIte]
    have hcard_eq : (typedHollowMatFinset K n (k - h + h) h χ).card =
        (typedHollowMatFinset K n k h χ).card := by
      refine Finset.card_bij (fun A _ ↦ A.submatrix σ id) (fun A hA ↦ ?_) (fun A₁ _ A₂ _ h ↦ ?_)
        (fun C hC ↦ ⟨C.submatrix σ.symm id, ?_, by ext i j; simp⟩)
      · rcases mem_typedHollowMatFinset.mp hA with ⟨hli, hh, hχA⟩
        have hgen := Matrix.generatedBy_submatrix_rows_eq_of_surjective A σ σ.surjective
        exact mem_typedHollowMatFinset.mpr ⟨hli.comp σ σ.injective, by rw [hgen, hh], hgen ▸ hχA⟩
      · ext i j; simpa using congrFun (congrFun h (σ.symm i)) j
      · rcases mem_typedHollowMatFinset.mp hC with ⟨hli, hh, hχC⟩
        have hgen := Matrix.generatedBy_submatrix_rows_eq_of_surjective C σ.symm σ.symm.surjective
        exact mem_typedHollowMatFinset.mpr
          ⟨hli.comp σ.symm σ.symm.injective, by rw [hgen, hh], hgen ▸ hχC⟩
    by_cases hB : B ∈ typedHollowMatFinset K n k h χ
    · have hB' : B.submatrix σ.symm id ∈ typedHollowMatFinset K n (k - h + h) h χ := by
        rcases mem_typedHollowMatFinset.mp hB with ⟨hli, hh, hχB⟩
        have hgen := Matrix.generatedBy_submatrix_rows_eq_of_surjective B σ.symm σ.symm.surjective
        exact mem_typedHollowMatFinset.mpr
          ⟨hli.comp σ.symm σ.symm.injective, by rw [hgen, hh], hgen ▸ hχB⟩
      rw [typedHollowMatPMF_apply_of_mem hne' (mem_typedHollowMatFinset.mp hB'),
        typedHollowMatPMF_apply_of_mem hne (mem_typedHollowMatFinset.mp hB), hcard_eq]
    · have hB' : B.submatrix σ.symm id ∉ typedHollowMatFinset K n (k - h + h) h χ := fun h ↦ hB (by
        rcases mem_typedHollowMatFinset.mp h with ⟨hli, hh, hχB⟩
        have hgen := Matrix.generatedBy_submatrix_rows_eq_of_surjective (B.submatrix σ.symm id)
          σ σ.surjective
        rw [hsub_id] at hgen
        have hli' : LinearIndependent K B.row := by
          convert hli.comp σ σ.injective using 1; ext i j; simp
        exact mem_typedHollowMatFinset.mpr ⟨hli', by rw [hgen, hh], hgen ▸ hχB⟩)
      rw [typedHollowMatPMF_apply_of_notMem hne' (mt mem_typedHollowMatFinset.mpr hB'),
        typedHollowMatPMF_apply_of_notMem hne (mt mem_typedHollowMatFinset.mpr hB)]
  · intro A hA
    have hne_sub : B ≠ A.submatrix σ id := fun h ↦ hA (by
      ext i j; simpa using congrFun (congrFun h.symm (σ.symm i)) j)
    simp [hne_sub]

end SampleCodeUniformity

/-! ### 2. `SampleHollow`, `SampleSelfOrthogonalCode`, and `SampleSelfDualCode` -/

section SampleHollowDefinitions

/-- Algorithm `SampleHollow(n, k, h, q)` (`def:algo:samplehollow`, `fig:algo:samplehollow`):
when `h = k`, calls `sampleCode K n k h 1`; otherwise draws `χ` uniformly from `{1, -1}` and calls
`sampleCode K n k h χ`. -/
def sampleHollow (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    (n k h : ℕ) : PMF (Option (Matrix (Fin k) (Fin n) K)) :=
  if h = k then sampleCode K n k h 1
  else (PMF.uniformFinset ({1, -1} : Finset ℤ) (by decide)).bind (sampleCode K n k h)

/-- Definitional expansion of `sampleHollow` when `h = k`. -/
@[simp] theorem sampleHollow_self (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] (n k : ℕ) :
    sampleHollow K n k k = sampleCode K n k k 1 := by
  rw [sampleHollow.eq_def]; simp

/-- Definitional expansion of `sampleHollow` when `h ≠ k`. -/
theorem sampleHollow_of_ne (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hne : h ≠ k) :
    sampleHollow K n k h =
      (PMF.uniformFinset ({1, -1} : Finset ℤ) (by decide)).bind (sampleCode K n k h) := by
  rw [sampleHollow.eq_def]; simp [hne]

/-- Exact mass evaluation of `sampleHollow` when `h ≠ k`. -/
theorem sampleHollow_apply_of_ne (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hne : h ≠ k) (o : Option (Matrix (Fin k) (Fin n) K)) :
    sampleHollow K n k h o =
      (2 : ℝ≥0∞)⁻¹ * sampleCode K n k h 1 o + (2 : ℝ≥0∞)⁻¹ * sampleCode K n k h (-1) o := by
  rw [sampleHollow_of_ne K hne, PMF.bind_apply,
    tsum_eq_sum (s := ({1, -1} : Finset ℤ)) fun χ hχ ↦ by
      rw [PMF.uniformFinset_apply_of_notMem _ hχ, zero_mul],
    Finset.sum_pair (by decide : (1 : ℤ) ≠ -1),
    PMF.uniformFinset_apply_of_mem _ (by decide), PMF.uniformFinset_apply_of_mem _ (by decide)]
  norm_num

/-- Algorithm `SampleSelfOrthogonalCode(n, k, q)` (`hollow.py` L234–238): samples a uniformly
random `[n, k]` self-orthogonal code over `K` by calling `sampleCode K n k k 1`. -/
def sampleSelfOrthogonalCode (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] (n k : ℕ) : PMF (Option (Matrix (Fin k) (Fin n) K)) :=
  sampleCode K n k k 1

/-- Definitional expansion of `sampleSelfOrthogonalCode`. -/
theorem sampleSelfOrthogonalCode_def (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] (n k : ℕ) :
    sampleSelfOrthogonalCode K n k = sampleCode K n k k 1 :=
  sampleSelfOrthogonalCode.eq_def K n k

/-- `sampleSelfOrthogonalCode K n k` coincides with `sampleHollow K n k k`. -/
@[simp] theorem sampleSelfOrthogonalCode_eq_sampleHollow (K : Type*) [Field K] [Fintype K]
    [DecidableEq K] [Invertible (2 : K)] (n k : ℕ) :
    sampleSelfOrthogonalCode K n k = sampleHollow K n k k := by
  rw [sampleSelfOrthogonalCode_def, sampleHollow_self]

/-- Algorithm `SampleSelfDualCode(k, q)` (`hollow.py` L241–247): samples a uniformly random
`[2 * k, k]` self-dual code over `K` by calling `sampleSelfOrthogonalCode K (2 * k) k`. -/
def sampleSelfDualCode (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    (k : ℕ) : PMF (Option (Matrix (Fin k) (Fin (2 * k)) K)) :=
  sampleSelfOrthogonalCode K (2 * k) k

/-- Definitional expansion of `sampleSelfDualCode`. -/
theorem sampleSelfDualCode_def (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] (k : ℕ) :
    sampleSelfDualCode K k = sampleSelfOrthogonalCode K (2 * k) k :=
  sampleSelfDualCode.eq_def K k

/-- Balanced conditioned mixture `(1 / 2) * condSomePMF (sampleCode ... 1) +
(1 / 2) * condSomePMF (sampleCode ... (-1))`, corresponding to conditioning `SampleCode` on
non-abortion after choosing `χ` uniformly from `{1, -1}` (`self-orthogonal.tex` L688–692). -/
def sampleHollowBalancedMixture (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (h1 : sampleCode K n k h 1 none ≠ 1)
    (h2 : sampleCode K n k h (-1) none ≠ 1) : PMF (Matrix (Fin k) (Fin n) K) :=
  (PMF.uniformFintype Bool).bind fun b ↦
    if b then condSomePMF (sampleCode K n k h 1) h1
    else condSomePMF (sampleCode K n k h (-1)) h2

/-- Exact mass evaluation of `sampleHollowBalancedMixture`. -/
@[simp] theorem sampleHollowBalancedMixture_apply (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (h1 : sampleCode K n k h 1 none ≠ 1)
    (h2 : sampleCode K n k h (-1) none ≠ 1) (A : Matrix (Fin k) (Fin n) K) :
    sampleHollowBalancedMixture K h1 h2 A =
      (2 : ℝ≥0∞)⁻¹ * condSomePMF (sampleCode K n k h 1) h1 A +
        (2 : ℝ≥0∞)⁻¹ * condSomePMF (sampleCode K n k h (-1)) h2 A := by
  rw [sampleHollowBalancedMixture, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  simp

end SampleHollowDefinitions

/-! ### 3. Analysis of `SampleHollow` (`cor:algo:samplehollow`) -/

section SampleHollowAnalysis

private lemma toReal_half_add_half' {x y : ℝ≥0∞} (hx : x ≠ ∞) (hy : y ≠ ∞) :
    ((2 : ℝ≥0∞)⁻¹ * x + (2 : ℝ≥0∞)⁻¹ * y).toReal = (1 / 2 : ℝ) * (x.toReal + y.toReal) := by
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) hx)
      (ENNReal.mul_ne_top (by norm_num) hy),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    show ((2 : ℝ≥0∞)).toReal = 2 by norm_num, ← mul_add, one_div]

private lemma card_typedHollowMatFinset_real' (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hhk : h ≤ k) (hkn : k ≤ n - h) {χ : ℤ}
    (hχ : χ = 1 ∨ χ = -1) :
    ((typedHollowMatFinset K n k h χ).card : ℝ) =
      ((Submodule.hollowTypedMass (Nat.card K) (quadraticChar K (-1)) n k h χ : ℚ) : ℝ) *
        (Nat.card (GL (Fin k) K) : ℝ) := by
  rw [card_typedHollowMatFinset_eq_natCard,
    natCard_typedHollowMatSet_eq_card_typedHollowCodeSet_mul_card_GL, Nat.cast_mul]
  congr 1
  exact_mod_cast prop_count_hollow_typed K hhk hkn hχ

private lemma card_hollowMatFinset_real' (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hhk : h ≤ k) (hkn : k ≤ n - h) :
    ((hollowMatFinset K n k h).card : ℝ) =
      ((Submodule.hollowMass (Nat.card K) (quadraticChar K (-1)) n k h : ℚ) : ℝ) *
        (Nat.card (GL (Fin k) K) : ℝ) := by
  rw [card_hollowMatFinset_eq_natCard,
    natCard_hollowMatSet_eq_card_hollowCodeSet_mul_card_GL, Nat.cast_mul]
  congr 1
  exact_mod_cast prop_count_hollow K hhk hkn

private lemma two_block_pmfL1Dist_eq' {α : Type*} [Fintype α] [DecidableEq α]
    (S₁ S₂ S : Finset α) (hdisj : Disjoint S₁ S₂) (hunion : S = S₁ ∪ S₂)
    (h1_pos : (0 : ℝ) < S₁.card) (h2_pos : (0 : ℝ) < S₂.card)
    (p q : PMF α) {a₁ a₂ r₁ r₂ : ℝ} (hadd : a₁ + a₂ ≠ 0)
    (hr1 : r₁ = (S₁.card : ℝ) / (S.card : ℝ)) (hr2 : r₁ + r₂ = 1)
    (hp : ∀ x, (p x).toReal =
      (if x ∈ S₁ then a₁ / ((a₁ + a₂) * (S₁.card : ℝ)) else 0) +
        (if x ∈ S₂ then a₂ / ((a₁ + a₂) * (S₂.card : ℝ)) else 0))
    (hq : ∀ x, (q x).toReal = if x ∈ S then (S.card : ℝ)⁻¹ else 0) :
    InformationTheory.pmfL1Dist p q = 2 * |a₁ / (a₁ + a₂) - r₁| := by
  have hcard : (S.card : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast (by rw [hunion, Finset.card_union_of_disjoint hdisj] :
      S.card = S₁.card + S₂.card)
  have hS_pos : (0 : ℝ) < S.card := by linarith
  have hr2_eq : r₂ = (S₂.card : ℝ) / (S.card : ℝ) := by
    have : (S₁.card : ℝ) / (S.card : ℝ) + (S₂.card : ℝ) / (S.card : ℝ) = 1 := by
      rw [← add_div, ← hcard, div_self hS_pos.ne']
    linarith
  have hsplit : (∑ x : α, |(p x).toReal - (q x).toReal|) =
      ∑ x ∈ S, |(p x).toReal - (q x).toReal| := by
    symm; refine Finset.sum_subset (Finset.subset_univ S) fun x _ hxS ↦ ?_
    have hx1 : x ∉ S₁ := fun h ↦ hxS (hunion ▸ Finset.mem_union_left S₂ h)
    have hx2 : x ∉ S₂ := fun h ↦ hxS (hunion ▸ Finset.mem_union_right S₁ h)
    simp [hp x, hq x, hxS, hx1, hx2]
  have hsum1 : (∑ x ∈ S₁, |(p x).toReal - (q x).toReal|) = |a₁ / (a₁ + a₂) - r₁| := by
    have hterm1 : ∀ x ∈ S₁, |(p x).toReal - (q x).toReal| =
        |a₁ / ((a₁ + a₂) * (S₁.card : ℝ)) - (S.card : ℝ)⁻¹| := fun x hx1 ↦ by
      simp [hp x, hq x, hx1, Finset.disjoint_left.mp hdisj hx1,
        hunion ▸ Finset.mem_union_left S₂ hx1]
    rw [Finset.sum_congr rfl hterm1, Finset.sum_const, nsmul_eq_mul,
      show (S₁.card : ℝ) * |a₁ / ((a₁ + a₂) * (S₁.card : ℝ)) - (S.card : ℝ)⁻¹| =
        |(S₁.card : ℝ) * (a₁ / ((a₁ + a₂) * (S₁.card : ℝ)) - (S.card : ℝ)⁻¹)| by
        rw [abs_mul, abs_of_pos h1_pos]]
    congr 1; rw [hr1]; field_simp [hadd, h1_pos.ne', hS_pos.ne']
  have hsum2 : (∑ x ∈ S₂, |(p x).toReal - (q x).toReal|) = |a₁ / (a₁ + a₂) - r₁| := by
    have hterm2 : ∀ x ∈ S₂, |(p x).toReal - (q x).toReal| =
        |a₂ / ((a₁ + a₂) * (S₂.card : ℝ)) - (S.card : ℝ)⁻¹| := fun x hx2 ↦ by
      simp [hp x, hq x, hx2, Finset.disjoint_right.mp hdisj hx2,
        hunion ▸ Finset.mem_union_right S₁ hx2]
    have hstep : (S₂.card : ℝ) * (a₂ / ((a₁ + a₂) * (S₂.card : ℝ)) - (S.card : ℝ)⁻¹) =
        -(a₁ / (a₁ + a₂) - r₁) := by
      have hid1 : a₁ / (a₁ + a₂) + a₂ / (a₁ + a₂) = 1 := by rw [← add_div, div_self hadd]
      have hid2 : (S₂.card : ℝ) * (a₂ / ((a₁ + a₂) * (S₂.card : ℝ)) - (S.card : ℝ)⁻¹) =
          a₂ / (a₁ + a₂) - r₂ := by rw [hr2_eq]; field_simp [hadd, h2_pos.ne', hS_pos.ne']
      linarith
    rw [Finset.sum_congr rfl hterm2, Finset.sum_const, nsmul_eq_mul,
      show (S₂.card : ℝ) * |a₂ / ((a₁ + a₂) * (S₂.card : ℝ)) - (S.card : ℝ)⁻¹| =
        |(S₂.card : ℝ) * (a₂ / ((a₁ + a₂) * (S₂.card : ℝ)) - (S.card : ℝ)⁻¹)| by
        rw [abs_mul, abs_of_pos h2_pos], hstep, abs_neg]
  rw [InformationTheory.pmfL1Dist_def, hsplit, hunion, Finset.sum_union hdisj, hsum1, hsum2,
    two_mul]

/-- Support correctness of `sampleHollow` (`cor:algo:samplehollow`): every matrix output by
`sampleHollow K n k h` satisfies `h ≤ k`, has full row rank, and has hull dimension `h`. -/
theorem sampleHollow_support_spec (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hk : 0 < k) {A : Matrix (Fin k) (Fin n) K}
    (hA : some A ∈ (sampleHollow K n k h).support) :
    h ≤ k ∧ LinearIndependent K A.row ∧ A.generatedBy.hullDim = h := by
  by_cases heq : h = k
  · subst heq; rw [sampleHollow_self] at hA
    obtain ⟨h1, h2, h3, _⟩ := sampleCode_support_spec K hk (fun _ ↦ rfl) hA
    exact ⟨h1, h2, h3⟩
  · rw [sampleHollow_of_ne K heq, PMF.mem_support_bind_iff] at hA
    rcases hA with ⟨χ, _, hAχ⟩
    obtain ⟨h1, h2, h3, _⟩ := sampleCode_support_spec K hk (fun h0 ↦ (heq h0).elim) hAχ
    exact ⟨h1, h2, h3⟩

/-- Outside the impossible self-dual regime, `sampleHollow` aborts with probability `< 1`. -/
theorem sampleHollow_none_lt_one (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hhk : h ≤ k) (h2k : 2 * k ≤ n) (hk0 : 0 < k)
    (hne : ¬ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1)) :
    sampleHollow K n k h none < 1 := by
  by_cases heq : h = k
  · subst heq; rw [sampleHollow_self]
    exact sampleCode_none_lt_one K le_rfl h2k hk0 (Or.inl rfl) (fun _ ↦ rfl) hne
  · rw [sampleHollow_apply_of_ne K heq]
    have h1 := sampleCode_none_lt_one K hhk h2k hk0 (Or.inl rfl) (fun h0 ↦ (heq h0).elim) hne
    have h2 := sampleCode_none_lt_one K hhk h2k hk0 (Or.inr rfl) (fun h0 ↦ (heq h0).elim) hne
    have hmul : ∀ {x : ℝ≥0∞}, x < 1 → (2 : ℝ≥0∞)⁻¹ * x < (2 : ℝ≥0∞)⁻¹ := fun hx ↦ by
      simpa only [mul_one] using ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hx
    exact (ENNReal.add_lt_add (hmul h1) (hmul h2)).trans_eq ENNReal.inv_two_add_inv_two

/-- Exact abort equivalence (`cor:algo:samplehollow`): `sampleHollow K n k h` always aborts
(`none = 1`) iff `2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1`. -/
theorem sampleHollow_none_eq_one_iff (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hhk : h ≤ k) (h2k : 2 * k ≤ n) (hk0 : 0 < k) :
    sampleHollow K n k h none = 1 ↔ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1) := by
  refine ⟨fun h1 ↦ Classical.byContradiction fun hne ↦
      (sampleHollow_none_lt_one K hhk h2k hk0 hne).ne h1, fun himp ↦ ?_⟩
  rcases himp with ⟨hn, rfl, hq⟩
  rw [sampleHollow_self]
  exact (sampleCode_none_eq_one_iff K le_rfl h2k hk0 (Or.inl rfl) (fun _ ↦ rfl)).mpr ⟨hn, rfl, hq⟩

/-- Explicit Weierstrass upper bound on the failure probability of `sampleHollow`
(`cor:algo:samplehollow`). Note that when `h = k`, `sampleLCD K n 0 χ none = 0` so the LCD term
vanishes identically. -/
theorem sampleHollow_none_le_weierstrass (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hhk : h ≤ k) (h2k : 2 * k ≤ n) (hk0 : 0 < k)
    (hne : ¬ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1)) :
    (sampleHollow K n k h none).toReal ≤
      (1 / 2 : ℝ) * ((sampleLCD K n (k - h) 1 none).toReal ^ k +
          (sampleLCD K n (k - h) (-1) none).toReal ^ k) +
        (h : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 2) + (Nat.card K : ℝ)⁻¹) ^ k := by
  by_cases heq : h = k
  · subst heq; rw [sampleHollow_self, Nat.sub_self]
    have hsc := sampleCode_none_le_weierstrass K le_rfl h2k hk0 (Or.inl rfl) (fun _ ↦ rfl) hne
    have h0 : ∀ χ : ℤ, (sampleLCD K n 0 χ none).toReal = 0 := fun χ ↦ by
      rw [sampleLCD_zero, PMF.pure_apply_of_ne _ _ (Option.some_ne_none _).symm,
        ENNReal.toReal_zero]
    rw [Nat.sub_self, h0 1, zero_pow hk0.ne', zero_add] at hsc
    rw [h0 1, h0 (-1), zero_pow hk0.ne', add_zero, mul_zero, zero_add]
    exact hsc
  · rw [sampleHollow_apply_of_ne K heq,
      toReal_half_add_half' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    have h1 := sampleCode_none_le_weierstrass K hhk h2k hk0 (Or.inl rfl)
      (fun h0 ↦ (heq h0).elim) hne
    have h2 := sampleCode_none_le_weierstrass K hhk h2k hk0 (Or.inr rfl)
      (fun h0 ↦ (heq h0).elim) hne
    linarith

private lemma typedHollowMatFinset_selfOrthogonal_eq (K : Type*) [Field K] [Fintype K]
    [Invertible (2 : K)] {n k : ℕ} (hk : 2 * k ≤ n) :
    typedHollowMatFinset K n k k 1 = hollowMatFinset K n k k := by
  classical
  have hneg0 : (TypedHollowCodeSet K n k k (-1)).card = 0 := by
    have hq := prop_count_hollow_typed K (n := n) (k := k) (h := k) le_rfl (by omega) (Or.inr rfl)
    rw [hollowTypedMass_selfOrthogonal_neg_one] at hq
    exact_mod_cast hq
  ext A; simp only [mem_typedHollowMatFinset, mem_hollowMatFinset]
  refine ⟨fun ⟨hli, hh, _⟩ ↦ ⟨hli, hh⟩, fun ⟨hli, hh⟩ ↦ ⟨hli, hh, ?_⟩⟩
  rcases Submodule.euclideanSquareClass_eq_one_or_neg_one A.generatedBy with h1 | hm1
  · exact h1
  · exfalso
    have hdim : Module.finrank K A.generatedBy = k := by
      rw [A.generatedBy_eq_span_rows, finrank_span_eq_card hli, Fintype.card_fin]
    have hmem : A.generatedBy ∈ TypedHollowCodeSet K n k k (-1) :=
      mem_typedHollowCodeSet.mpr ⟨hdim, hh, hm1⟩
    exact absurd (Finset.card_pos.mpr ⟨_, hmem⟩) (by omega)

/-- Exact conditioned uniformity for `h = k` (`cor:algo:samplehollow`, self-orthogonal case):
conditioned on not aborting, `sampleHollow K n k k` equals `hollowMatPMF K n k k hne`. -/
theorem condSomePMF_sampleHollow_selfOrthogonal (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k : ℕ} (hk : 2 * k ≤ n) (hk0 : 0 < k)
    (hnone : sampleHollow K n k k none ≠ 1) (hne : Nonempty (HollowMatSet K n k k)) :
    condSomePMF (sampleHollow K n k k) hnone = hollowMatPMF K n k k hne := by
  have hreg : ¬ (2 * k = n ∧ k = k ∧ quadraticChar K (-1) ^ k ≠ 1) :=
    fun himp ↦ hnone ((sampleHollow_none_eq_one_iff K le_rfl hk hk0).mpr himp)
  have hne1 := nonempty_typedHollowMatSet_of_reg K le_rfl hk (Or.inl rfl) (fun _ ↦ rfl) hreg
  have hsc_ne : sampleCode K n k k 1 none ≠ 1 := by rwa [← sampleHollow_self]
  rw [condSomePMF_congr' (sampleHollow_self K n k) hnone hsc_ne,
    condSomePMF_sampleCode K le_rfl hk hk0 (Or.inl rfl) (fun _ ↦ rfl) hsc_ne hne1]
  have hset := typedHollowMatFinset_selfOrthogonal_eq K hk
  ext A
  by_cases hA : A ∈ hollowMatFinset K n k k
  · have hA1 : A ∈ typedHollowMatFinset K n k k 1 := hset ▸ hA
    rw [typedHollowMatPMF_apply_of_mem hne1 (mem_typedHollowMatFinset.mp hA1),
      hollowMatPMF_apply_of_mem hne (mem_hollowMatFinset.mp hA), hset]
  · have hA1 : A ∉ typedHollowMatFinset K n k k 1 := hset ▸ hA
    rw [typedHollowMatPMF_apply_of_notMem hne1 (mt mem_typedHollowMatFinset.mpr hA1),
      hollowMatPMF_apply_of_notMem hne (mt mem_hollowMatFinset.mpr hA)]

/-- Exact support specification for `sampleSelfOrthogonalCode`: every output matrix generates a
self-orthogonal `[n, k]` linear code. -/
theorem sampleSelfOrthogonalCode_support_spec (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k : ℕ} (hk : 0 < k) {A : Matrix (Fin k) (Fin n) K}
    (hA : some A ∈ (sampleSelfOrthogonalCode K n k).support) :
    LinearIndependent K A.row ∧ A.generatedBy.IsSelfOrthogonal := by
  rw [sampleSelfOrthogonalCode_eq_sampleHollow] at hA
  obtain ⟨_, hli, hh⟩ := sampleHollow_support_spec K hk hA
  rw [Submodule.hullDim_def] at hh
  have hdim : Module.finrank K A.generatedBy = k := by
    rw [A.generatedBy_eq_span_rows, finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨hli, Submodule.euclideanHull_eq_self_iff_isSelfOrthogonal.mp
    (Submodule.eq_of_le_of_finrank_eq A.generatedBy.euclideanHull_le_self (by omega))⟩

/-- Exact conditioned uniformity for `sampleSelfOrthogonalCode`. -/
theorem condSomePMF_sampleSelfOrthogonalCode (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k : ℕ} (hk : 2 * k ≤ n) (hk0 : 0 < k)
    (hnone : sampleSelfOrthogonalCode K n k none ≠ 1) (hne : Nonempty (HollowMatSet K n k k)) :
    condSomePMF (sampleSelfOrthogonalCode K n k) hnone = hollowMatPMF K n k k hne := by
  have hnone' : sampleHollow K n k k none ≠ 1 := by
    rwa [← sampleSelfOrthogonalCode_eq_sampleHollow]
  rw [condSomePMF_congr' (sampleSelfOrthogonalCode_eq_sampleHollow K n k) hnone hnone']
  exact condSomePMF_sampleHollow_selfOrthogonal K hk hk0 hnone' hne

/-- Support correctness for `sampleSelfDualCode`: every output matrix generates a self-dual
`[2 * k, k]` linear code. -/
theorem sampleSelfDualCode_support_spec (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {k : ℕ} (hk : 0 < k) {A : Matrix (Fin k) (Fin (2 * k)) K}
    (hA : some A ∈ (sampleSelfDualCode K k).support) :
    LinearIndependent K A.row ∧ A.generatedBy.IsSelfDual := by
  rw [sampleSelfDualCode_def] at hA
  obtain ⟨hli, hso⟩ := sampleSelfOrthogonalCode_support_spec K hk hA
  have hdim : Module.finrank K A.generatedBy = k := by
    rw [A.generatedBy_eq_span_rows, finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨hli, Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq.mpr
    ⟨hso, by rw [Fintype.card_fin, hdim]⟩⟩

/-- Exact abort equivalence for `sampleSelfDualCode`: it always aborts iff
`quadraticChar K (-1) ^ k ≠ 1`. -/
theorem sampleSelfDualCode_none_eq_one_iff (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {k : ℕ} (hk : 0 < k) :
    sampleSelfDualCode K k none = 1 ↔ quadraticChar K (-1) ^ k ≠ 1 := by
  rw [sampleSelfDualCode_def, sampleSelfOrthogonalCode_eq_sampleHollow,
    sampleHollow_none_eq_one_iff K le_rfl le_rfl hk]
  simp

/-- Exact conditioned uniformity for `sampleSelfDualCode` when `quadraticChar K (-1) ^ k = 1`. -/
theorem condSomePMF_sampleSelfDualCode (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {k : ℕ} (hk : 0 < k) (hnone : sampleSelfDualCode K k none ≠ 1)
    (hne : Nonempty (HollowMatSet K (2 * k) k k)) :
    condSomePMF (sampleSelfDualCode K k) hnone = hollowMatPMF K (2 * k) k k hne := by
  have hnone' : sampleSelfOrthogonalCode K (2 * k) k none ≠ 1 := by
    rwa [← sampleSelfDualCode_def]
  rw [condSomePMF_congr' (sampleSelfDualCode_def K k) hnone hnone']
  exact condSomePMF_sampleSelfOrthogonalCode K le_rfl hk hnone' hne

private lemma sampleCode_some_toReal (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hhk : h < k) (hk : 2 * k ≤ n) {χ : ℤ}
    (hχ : χ = 1 ∨ χ = -1) (A : Matrix (Fin k) (Fin n) K) :
    (sampleCode K n k h χ (some A)).toReal =
      (1 - (sampleCode K n k h χ none).toReal) *
        (if A ∈ typedHollowMatFinset K n k h χ then
          ((typedHollowMatFinset K n k h χ).card : ℝ)⁻¹ else 0) := by
  have hk0 : 0 < k := by omega
  have hχk : h = k → χ = 1 := fun h0 ↦ (hhk.ne h0).elim
  have hreg : ¬ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1) := fun h0 ↦ hhk.ne h0.2.1
  have hlt := sampleCode_none_lt_one K hhk.le hk hk0 hχ hχk hreg
  have hne := nonempty_typedHollowMatSet_of_reg K hhk.le hk hχ hχk hreg
  have hmul : sampleCode K n k h χ (some A) =
      (1 - sampleCode K n k h χ none) * typedHollowMatPMF K n k h χ hne A := by
    rw [← condSomePMF_sampleCode K hhk.le hk hk0 hχ hχk hlt.ne hne, condSomePMF_apply,
      div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel (tsub_pos_iff_lt.mpr hlt).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self), mul_one]
  rw [hmul, ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
    ENNReal.toReal_one]
  congr 1; split_ifs with hA
  · rw [typedHollowMatPMF_apply_of_mem hne (mem_typedHollowMatFinset.mp hA),
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · rw [typedHollowMatPMF_apply_of_notMem hne (mt mem_typedHollowMatFinset.mpr hA),
      ENNReal.toReal_zero]

private lemma hollow_two_block_setup (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hhk : h < k) (hk : 2 * k ≤ n) :
    let S₁ := typedHollowMatFinset K n k h 1
    let S₂ := typedHollowMatFinset K n k h (-1)
    let S := hollowMatFinset K n k h
    let r₁ : ℝ := ((TypedHollowCodeSet K n k h 1).card : ℝ) / ((HollowCodeSet K n k h).card : ℝ)
    let r₂ : ℝ := ((TypedHollowCodeSet K n k h (-1)).card : ℝ) / ((HollowCodeSet K n k h).card : ℝ)
    Disjoint S₁ S₂ ∧ S = S₁ ∪ S₂ ∧ (0 : ℝ) < S₁.card ∧ (0 : ℝ) < S₂.card ∧
      r₁ = (S₁.card : ℝ) / (S.card : ℝ) ∧ r₁ + r₂ = 1 ∧
      r₁ = ((Submodule.hollowTypedMass (Nat.card K) (quadraticChar K (-1)) n k h 1 : ℚ) : ℝ) /
        ((Submodule.hollowMass (Nat.card K) (quadraticChar K (-1)) n k h : ℚ) : ℝ) := by
  have hq3 := FiniteField.three_le_natCard (K := K)
  have hε := quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := K)))
  have hreg : ¬ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1) := fun h0 ↦ hhk.ne h0.2.1
  have hne1 := nonempty_typedHollowMatSet_of_reg K hhk.le hk (Or.inl rfl)
    (fun h0 ↦ (hhk.ne h0).elim) hreg
  have hne2 := nonempty_typedHollowMatSet_of_reg K hhk.le hk (Or.inr rfl)
    (fun h0 ↦ (hhk.ne h0).elim) hreg
  have hdisj : Disjoint (typedHollowMatFinset K n k h 1) (typedHollowMatFinset K n k h (-1)) :=
    Finset.disjoint_left.mpr fun A h1 h2 ↦ by
      have := (mem_typedHollowMatFinset.mp h1).2.2; have := (mem_typedHollowMatFinset.mp h2).2.2
      omega
  have hunion : hollowMatFinset K n k h =
      typedHollowMatFinset K n k h 1 ∪ typedHollowMatFinset K n k h (-1) := by
    ext A; simp only [Finset.mem_union, mem_hollowMatFinset, mem_typedHollowMatFinset]
    exact ⟨fun ⟨hli, hh⟩ ↦ (Submodule.euclideanSquareClass_eq_one_or_neg_one A.generatedBy).elim
        (fun e1 ↦ Or.inl ⟨hli, hh, e1⟩) (fun em1 ↦ Or.inr ⟨hli, hh, em1⟩),
      fun hA ↦ hA.elim (fun ⟨hli, hh, _⟩ ↦ ⟨hli, hh⟩) (fun ⟨hli, hh, _⟩ ↦ ⟨hli, hh⟩)⟩
  have hM1_pos : (0 : ℝ) < (typedHollowMatFinset K n k h 1).card := by
    exact_mod_cast Finset.card_pos.mpr (nonempty_typedHollowMatFinset hne1)
  have hM2_pos : (0 : ℝ) < (typedHollowMatFinset K n k h (-1)).card := by
    exact_mod_cast Finset.card_pos.mpr (nonempty_typedHollowMatFinset hne2)
  have hmass_pos : (0 : ℝ) < ((Submodule.hollowMass (Nat.card K) (quadraticChar K (-1))
      n k h : ℚ) : ℝ) := by exact_mod_cast hollowMass_pos hq3 hhk.le hk hε hreg
  have hGL_ne : (Nat.card (GL (Fin k) K) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := GL (Fin k) K)).ne'
  have hc1 : ((TypedHollowCodeSet K n k h 1).card : ℝ) =
      ((Submodule.hollowTypedMass (Nat.card K) (quadraticChar K (-1)) n k h 1 : ℚ) : ℝ) := by
    exact_mod_cast prop_count_hollow_typed K hhk.le (by omega) (Or.inl rfl)
  have hc2 : ((TypedHollowCodeSet K n k h (-1)).card : ℝ) =
      ((Submodule.hollowTypedMass (Nat.card K) (quadraticChar K (-1)) n k h (-1) : ℚ) : ℝ) := by
    exact_mod_cast prop_count_hollow_typed K hhk.le (by omega) (Or.inr rfl)
  have hc : ((HollowCodeSet K n k h).card : ℝ) =
      ((Submodule.hollowMass (Nat.card K) (quadraticChar K (-1)) n k h : ℚ) : ℝ) := by
    exact_mod_cast prop_count_hollow K hhk.le (by omega)
  refine ⟨hdisj, hunion, hM1_pos, hM2_pos, ?_, ?_, by rw [hc1, hc]⟩
  · rw [hc1, hc, card_typedHollowMatFinset_real' K hhk.le (by omega) (Or.inl rfl),
      card_hollowMatFinset_real' K hhk.le (by omega), mul_div_mul_right _ _ hGL_ne]
  · rw [hc1, hc2, hc, ← add_div, div_eq_one_iff_eq hmass_pos.ne']
    exact_mod_cast Submodule.hollowTypedMass_pos_add_neg hq3 hhk.le (by omega) hε

private lemma hollowMatPMF_toReal_eval {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n k h : ℕ} (hne : Nonempty (HollowMatSet K n k h)) (A : Matrix (Fin k) (Fin n) K) :
    (hollowMatPMF K n k h hne A).toReal =
      if A ∈ hollowMatFinset K n k h then ((hollowMatFinset K n k h).card : ℝ)⁻¹ else 0 := by
  split_ifs with hA
  · rw [hollowMatPMF_apply_of_mem hne (mem_hollowMatFinset.mp hA), ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  · rw [hollowMatPMF_apply_of_notMem hne (mt mem_hollowMatFinset.mpr hA), ENNReal.toReal_zero]

/-- Exact TV identity and upper bound for the balanced conditioned mixture
`(1 / 2) * condSomePMF (sampleCode ... 1) + (1 / 2) * condSomePMF (sampleCode ... (-1))`
(`cor:algo:samplehollow`, matching `self-orthogonal.tex` L688–692 verbatim):
`(1 / 2) * pmfL1Dist μ_mix (hollowMatPMF K n k h hne) =
  | |X^{+1,h}| - |X^{-1,h}| | / (2 * |X^h|) ≤ q ^ (-(k - h) / 2)`. -/
theorem tv_condSomePMF_sampleHollow_mixture_le (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hhk : h < k) (hk : 2 * k ≤ n)
    (h1 : sampleCode K n k h 1 none ≠ 1) (h2 : sampleCode K n k h (-1) none ≠ 1)
    (hne : Nonempty (HollowMatSet K n k h)) :
    (1 / 2 : ℝ) * InformationTheory.pmfL1Dist (sampleHollowBalancedMixture K h1 h2)
        (hollowMatPMF K n k h hne) =
      |((TypedHollowCodeSet K n k h 1).card : ℝ) -
          ((TypedHollowCodeSet K n k h (-1)).card : ℝ)| /
        (2 * ((HollowCodeSet K n k h).card : ℝ)) ∧
      (1 / 2 : ℝ) * InformationTheory.pmfL1Dist (sampleHollowBalancedMixture K h1 h2)
          (hollowMatPMF K n k h hne) ≤
        (Nat.card K : ℝ) ^ (-(((k - h : ℕ) : ℝ) / 2)) := by
  have hk0 : 0 < k := by omega
  have hq3 := FiniteField.three_le_natCard (K := K)
  have hε := quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := K)))
  have hreg : ¬ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1) := fun h0 ↦ hhk.ne h0.2.1
  have hne1 := nonempty_typedHollowMatSet_of_reg K hhk.le hk (Or.inl rfl)
    (fun h0 ↦ (hhk.ne h0).elim) hreg
  have hne2 := nonempty_typedHollowMatSet_of_reg K hhk.le hk (Or.inr rfl)
    (fun h0 ↦ (hhk.ne h0).elim) hreg
  obtain ⟨hdisj, hunion, hM1_pos, hM2_pos, hr1_eq, hr_sum, hr1_mass⟩ :=
    hollow_two_block_setup K hhk hk
  have hp_eval : ∀ A : Matrix (Fin k) (Fin n) K,
      (sampleHollowBalancedMixture K h1 h2 A).toReal =
        (if A ∈ typedHollowMatFinset K n k h 1 then
            (1 : ℝ) / (((1 : ℝ) + 1) * ((typedHollowMatFinset K n k h 1).card : ℝ)) else 0) +
          (if A ∈ typedHollowMatFinset K n k h (-1) then
            (1 : ℝ) / (((1 : ℝ) + 1) * ((typedHollowMatFinset K n k h (-1)).card : ℝ)) else 0) :=
    fun A ↦ by
      rw [sampleHollowBalancedMixture_apply,
        toReal_half_add_half' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        condSomePMF_sampleCode K hhk.le hk hk0 (Or.inl rfl) (fun h0 ↦ (hhk.ne h0).elim) h1 hne1,
        condSomePMF_sampleCode K hhk.le hk hk0 (Or.inr rfl) (fun h0 ↦ (hhk.ne h0).elim) h2 hne2,
        mul_add]
      congr 1
      · split_ifs with hA
        · rw [typedHollowMatPMF_apply_of_mem hne1 (mem_typedHollowMatFinset.mp hA),
            ENNReal.toReal_inv, ENNReal.toReal_natCast]
          field_simp [hM1_pos.ne']; ring
        · rw [typedHollowMatPMF_apply_of_notMem hne1 (mt mem_typedHollowMatFinset.mpr hA),
            ENNReal.toReal_zero, mul_zero]
      · split_ifs with hA
        · rw [typedHollowMatPMF_apply_of_mem hne2 (mem_typedHollowMatFinset.mp hA),
            ENNReal.toReal_inv, ENNReal.toReal_natCast]
          field_simp [hM2_pos.ne']; ring
        · rw [typedHollowMatPMF_apply_of_notMem hne2 (mt mem_typedHollowMatFinset.mpr hA),
            ENNReal.toReal_zero, mul_zero]
  have hl1 := two_block_pmfL1Dist_eq' (typedHollowMatFinset K n k h 1)
    (typedHollowMatFinset K n k h (-1)) (hollowMatFinset K n k h) hdisj hunion hM1_pos hM2_pos
    (sampleHollowBalancedMixture K h1 h2) (hollowMatPMF K n k h hne) (a₁ := 1) (a₂ := 1)
    (by norm_num) hr1_eq hr_sum hp_eval (hollowMatPMF_toReal_eval hne)
  have htv_eq : (1 / 2 : ℝ) * InformationTheory.pmfL1Dist (sampleHollowBalancedMixture K h1 h2)
      (hollowMatPMF K n k h hne) =
      |1 / 2 - ((TypedHollowCodeSet K n k h 1).card : ℝ) / ((HollowCodeSet K n k h).card : ℝ)| := by
    rw [hl1]; ring_nf
  have hC_pos : (0 : ℝ) < ((HollowCodeSet K n k h).card : ℝ) := by
    have hmass := hollowMass_pos hq3 hhk.le hk hε hreg
    have hc : ((HollowCodeSet K n k h).card : ℝ) =
        ((Submodule.hollowMass (Nat.card K) (quadraticChar K (-1)) n k h : ℚ) : ℝ) := by
      exact_mod_cast prop_count_hollow K hhk.le (by omega)
    rw [hc]; exact_mod_cast hmass
  have hC_sum : ((TypedHollowCodeSet K n k h 1).card : ℝ) +
      ((TypedHollowCodeSet K n k h (-1)).card : ℝ) = ((HollowCodeSet K n k h).card : ℝ) := by
    have ⟨hd, hu⟩ := prop_count_hollow_partition K n k h
    exact_mod_cast (by rw [hu, Finset.card_union_of_disjoint hd] :
      (TypedHollowCodeSet K n k h 1).card + (TypedHollowCodeSet K n k h (-1)).card =
        (HollowCodeSet K n k h).card)
  have hexact : |1 / 2 - ((TypedHollowCodeSet K n k h 1).card : ℝ) /
        ((HollowCodeSet K n k h).card : ℝ)| =
      |((TypedHollowCodeSet K n k h 1).card : ℝ) -
          ((TypedHollowCodeSet K n k h (-1)).card : ℝ)| /
        (2 * ((HollowCodeSet K n k h).card : ℝ)) := by
    rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 * ((HollowCodeSet K n k h).card : ℝ)),
      ← abs_div, ← abs_neg]
    congr 1; field_simp [hC_pos.ne']; linarith
  have hbound : |1 / 2 - ((TypedHollowCodeSet K n k h 1).card : ℝ) /
        ((HollowCodeSet K n k h).card : ℝ)| ≤ (Nat.card K : ℝ) ^ (-(((k - h : ℕ) : ℝ) / 2)) := by
    rw [hr1_mass, abs_sub_comm]
    exact abs_hollowTypedMass_div_hollowMass_sub_one_half_le hq3 hhk hk hε (Or.inl rfl)
  exact ⟨htv_eq.trans hexact, htv_eq ▸ hbound⟩

/-- Exact TV distance identity for the jointly conditioned `sampleHollow` distribution (`h < k`):
`(1 / 2) * pmfL1Dist (condSomePMF (sampleHollow K n k h) hnone) (hollowMatPMF K n k h hne) =
  |(1 - p₁) / ((1 - p₁) + (1 - p₂)) - |X^{+1,h}| / |X^h||`,
where `p₁, p₂` are the abort probabilities of `sampleCode` for `χ = 1, -1`. -/
theorem tv_condSomePMF_sampleHollow_eq (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hhk : h < k) (hk : 2 * k ≤ n)
    (hnone : sampleHollow K n k h none ≠ 1) (hne : Nonempty (HollowMatSet K n k h)) :
    (1 / 2 : ℝ) * InformationTheory.pmfL1Dist (condSomePMF (sampleHollow K n k h) hnone)
        (hollowMatPMF K n k h hne) =
      |(1 - (sampleCode K n k h 1 none).toReal) /
          ((1 - (sampleCode K n k h 1 none).toReal) +
            (1 - (sampleCode K n k h (-1) none).toReal)) -
        ((TypedHollowCodeSet K n k h 1).card : ℝ) / ((HollowCodeSet K n k h).card : ℝ)| := by
  have hk0 : 0 < k := by omega
  have hreg : ¬ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1) := fun h0 ↦ hhk.ne h0.2.1
  have h1_lt := sampleCode_none_lt_one K hhk.le hk hk0 (Or.inl rfl) (fun h0 ↦ (hhk.ne h0).elim) hreg
  have h2_lt := sampleCode_none_lt_one K hhk.le hk hk0 (Or.inr rfl) (fun h0 ↦ (hhk.ne h0).elim) hreg
  obtain ⟨hdisj, hunion, hM1_pos, hM2_pos, hr1_eq, hr_sum, _⟩ := hollow_two_block_setup K hhk hk
  let a₁ : ℝ := 1 - (sampleCode K n k h 1 none).toReal
  let a₂ : ℝ := 1 - (sampleCode K n k h (-1) none).toReal
  have ha1_pos : 0 < a₁ := sub_pos.mpr (by
    simpa using (ENNReal.toReal_lt_toReal h1_lt.ne_top ENNReal.one_ne_top).mpr h1_lt)
  have ha2_pos : 0 < a₂ := sub_pos.mpr (by
    simpa using (ENNReal.toReal_lt_toReal h2_lt.ne_top ENNReal.one_ne_top).mpr h2_lt)
  have hadd_ne : a₁ + a₂ ≠ 0 := (add_pos ha1_pos ha2_pos).ne'
  have hp_eval : ∀ A : Matrix (Fin k) (Fin n) K,
      ((condSomePMF (sampleHollow K n k h) hnone) A).toReal =
        (if A ∈ typedHollowMatFinset K n k h 1 then
            a₁ / ((a₁ + a₂) * ((typedHollowMatFinset K n k h 1).card : ℝ)) else 0) +
          (if A ∈ typedHollowMatFinset K n k h (-1) then
            a₂ / ((a₁ + a₂) * ((typedHollowMatFinset K n k h (-1)).card : ℝ)) else 0) := fun A ↦ by
    have hnum : (sampleHollow K n k h (some A)).toReal = (1 / 2 : ℝ) *
        ((sampleCode K n k h 1 (some A)).toReal + (sampleCode K n k h (-1) (some A)).toReal) := by
      rw [sampleHollow_apply_of_ne K hhk.ne,
        toReal_half_add_half' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    have hden : (1 - sampleHollow K n k h none).toReal = (1 / 2 : ℝ) * (a₁ + a₂) := by
      rw [ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top, ENNReal.toReal_one,
        sampleHollow_apply_of_ne K hhk.ne,
        toReal_half_add_half' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
      dsimp only [a₁, a₂]; ring
    rw [condSomePMF_apply, ENNReal.toReal_div, hnum, hden,
      sampleCode_some_toReal K hhk hk (Or.inl rfl) A,
      sampleCode_some_toReal K hhk hk (Or.inr rfl) A,
      mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0), add_div]
    congr 1
    · dsimp only [a₁]; split_ifs <;> [field_simp [hM1_pos.ne', hadd_ne]; simp]
    · dsimp only [a₂]; split_ifs <;> [field_simp [hM2_pos.ne', hadd_ne]; simp]
  rw [two_block_pmfL1Dist_eq' (typedHollowMatFinset K n k h 1) (typedHollowMatFinset K n k h (-1))
      (hollowMatFinset K n k h) hdisj hunion hM1_pos hM2_pos _ _ hadd_ne hr1_eq hr_sum
      hp_eval (hollowMatPMF_toReal_eval hne)]
  ring

/-- Explicit TV upper bound for the jointly conditioned `sampleHollow` distribution (`h < k`):
combines the hollow square-class equidistribution bound `q ^ (-(k - h) / 2)` with the branch
abort-asymmetry term `|p₂ - p₁| / (2 * ((1 - p₁) + (1 - p₂)))`. -/
theorem tv_condSomePMF_sampleHollow_le (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hhk : h < k) (hk : 2 * k ≤ n)
    (hnone : sampleHollow K n k h none ≠ 1) (hne : Nonempty (HollowMatSet K n k h)) :
    (1 / 2 : ℝ) * InformationTheory.pmfL1Dist (condSomePMF (sampleHollow K n k h) hnone)
        (hollowMatPMF K n k h hne) ≤
      (Nat.card K : ℝ) ^ (-(((k - h : ℕ) : ℝ) / 2)) +
        |(sampleCode K n k h (-1) none).toReal - (sampleCode K n k h 1 none).toReal| /
          (2 * ((1 - (sampleCode K n k h 1 none).toReal) +
            (1 - (sampleCode K n k h (-1) none).toReal))) := by
  have hk0 : 0 < k := by omega
  have hq3 := FiniteField.three_le_natCard (K := K)
  have hε := quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := K)))
  have hreg : ¬ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1) := fun h0 ↦ hhk.ne h0.2.1
  have h1_lt := sampleCode_none_lt_one K hhk.le hk hk0 (Or.inl rfl) (fun h0 ↦ (hhk.ne h0).elim) hreg
  have h2_lt := sampleCode_none_lt_one K hhk.le hk hk0 (Or.inr rfl) (fun h0 ↦ (hhk.ne h0).elim) hreg
  obtain ⟨_, _, _, _, _, _, hr1_mass⟩ := hollow_two_block_setup K hhk hk
  let p₁ : ℝ := (sampleCode K n k h 1 none).toReal
  let p₂ : ℝ := (sampleCode K n k h (-1) none).toReal
  let a₁ : ℝ := 1 - p₁; let a₂ : ℝ := 1 - p₂
  have ha1_pos : 0 < a₁ := sub_pos.mpr (by
    simpa [p₁] using (ENNReal.toReal_lt_toReal h1_lt.ne_top ENNReal.one_ne_top).mpr h1_lt)
  have ha2_pos : 0 < a₂ := sub_pos.mpr (by
    simpa [p₂] using (ENNReal.toReal_lt_toReal h2_lt.ne_top ENNReal.one_ne_top).mpr h2_lt)
  have hadd_pos : 0 < a₁ + a₂ := add_pos ha1_pos ha2_pos
  rw [tv_condSomePMF_sampleHollow_eq K hhk hk hnone hne]
  let r₁ : ℝ := ((TypedHollowCodeSet K n k h 1).card : ℝ) / ((HollowCodeSet K n k h).card : ℝ)
  have hbias : |a₁ / (a₁ + a₂) - 1 / 2| = |p₂ - p₁| / (2 * (a₁ + a₂)) := by
    rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 * (a₁ + a₂)), ← abs_div]
    congr 1; have hne_sum : (1 - p₁) + (1 - p₂) ≠ 0 := hadd_pos.ne'
    dsimp only [a₁, a₂]; field_simp [hne_sum]; ring
  have hr1_bnd : |1 / 2 - r₁| ≤ (Nat.card K : ℝ) ^ (-(((k - h : ℕ) : ℝ) / 2)) := by
    dsimp only [r₁]; rw [hr1_mass, abs_sub_comm]
    exact abs_hollowTypedMass_div_hollowMass_sub_one_half_le hq3 hhk hk hε (Or.inl rfl)
  calc |a₁ / (a₁ + a₂) - r₁|
      = |(1 / 2 - r₁) + (a₁ / (a₁ + a₂) - 1 / 2)| := by ring_nf
    _ ≤ |1 / 2 - r₁| + |a₁ / (a₁ + a₂) - 1 / 2| := abs_add_le _ _
    _ ≤ (Nat.card K : ℝ) ^ (-(((k - h : ℕ) : ℝ) / 2)) + |p₂ - p₁| / (2 * (a₁ + a₂)) := by
        rw [hbias]; linarith

end SampleHollowAnalysis

/-! ### 4. Concrete Non-Vacuity Witnesses on `ZMod 3` and `ZMod 5` -/

section ConcreteWitnesses

/-- Concrete non-vacuity witness over `ZMod 3` (`n = 4, k = 2, h = 1`): `sampleHollow` succeeds
with positive probability, outputs genuine `1`-hollow full-row-rank `2 × 4` matrices, and
`sampleCode` for both `χ = 1` and `χ = -1` achieves exact typed uniformity. -/
theorem witness_sampleHollow_zmod_three_partial_hull :
    let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
    ∃ (A : Matrix (Fin 2) (Fin 4) (ZMod 3)),
      sampleHollow (ZMod 3) 4 2 1 none < 1 ∧
      some A ∈ (sampleHollow (ZMod 3) 4 2 1).support ∧
      LinearIndependent (ZMod 3) A.row ∧ A.generatedBy.hullDim = 1 ∧
      Nonempty (HollowMatSet (ZMod 3) 4 2 1) ∧
      ∃ (h1 : sampleCode (ZMod 3) 4 2 1 1 none ≠ 1)
        (h2 : sampleCode (ZMod 3) 4 2 1 (-1) none ≠ 1)
        (hne1 : Nonempty (TypedHollowMatSet (ZMod 3) 4 2 1 1))
        (hne2 : Nonempty (TypedHollowMatSet (ZMod 3) 4 2 1 (-1))),
        condSomePMF (sampleCode (ZMod 3) 4 2 1 1) h1 =
          typedHollowMatPMF (ZMod 3) 4 2 1 1 hne1 ∧
        condSomePMF (sampleCode (ZMod 3) 4 2 1 (-1)) h2 =
          typedHollowMatPMF (ZMod 3) 4 2 1 (-1) hne2 := by
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩; dsimp only
  have hreg : ¬ (2 * 2 = 4 ∧ 1 = 2 ∧ quadraticChar (ZMod 3) (-1) ^ 2 ≠ 1) := by omega
  have hlt := sampleHollow_none_lt_one (ZMod 3) (n := 4) (k := 2) (h := 1)
    (by omega) (by omega) (by omega) hreg
  obtain ⟨A, hAsup⟩ := exists_some_mem_support_of_none_ne_one _ hlt.ne
  obtain ⟨_, hli, hh⟩ := sampleHollow_support_spec (ZMod 3) (by omega) hAsup
  have hne := nonempty_hollowMatSet_of_reg (ZMod 3) (n := 4) (k := 2) (h := 1)
    (by omega) (by omega) hreg
  have h1 := (sampleCode_none_lt_one (ZMod 3) (n := 4) (k := 2) (h := 1) (by omega) (by omega)
    (by omega) (Or.inl rfl) (by omega) hreg).ne
  have h2 := (sampleCode_none_lt_one (ZMod 3) (n := 4) (k := 2) (h := 1) (by omega) (by omega)
    (by omega) (Or.inr rfl) (by omega) hreg).ne
  have hne1 := nonempty_typedHollowMatSet_of_reg (ZMod 3) (n := 4) (k := 2) (h := 1) (by omega)
    (by omega) (Or.inl rfl) (by omega) hreg
  have hne2 := nonempty_typedHollowMatSet_of_reg (ZMod 3) (n := 4) (k := 2) (h := 1) (by omega)
    (by omega) (Or.inr rfl) (by omega) hreg
  exact ⟨A, hlt, hAsup, hli, hh, hne, h1, h2, hne1, hne2,
    condSomePMF_sampleCode (ZMod 3) (by omega) (by omega) (by omega) (Or.inl rfl) (by omega)
      h1 hne1,
    condSomePMF_sampleCode (ZMod 3) (by omega) (by omega) (by omega) (Or.inr rfl) (by omega)
      h2 hne2⟩

/-- Concrete non-vacuity witness for self-orthogonal and self-dual sampling over `ZMod 3`
(`n = 4, k = 2`, where `χ(-1)^2 = 1`) and `ZMod 5` (`n = 2, k = 1`, where `χ(-1) = 1`),
together with exact abortion (`none = 1`) on the impossible self-dual parameter `ZMod 3`,
`n = 2, k = 1` (where `χ(-1)^1 = -1 ≠ 1`). -/
theorem witness_sampleSelfDual_zmod_three_and_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
    let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
    (∃ (hnone3 : sampleSelfDualCode (ZMod 3) 2 none ≠ 1)
       (hne3 : Nonempty (HollowMatSet (ZMod 3) 4 2 2))
       (A₃ : Matrix (Fin 2) (Fin 4) (ZMod 3)),
       some A₃ ∈ (sampleSelfDualCode (ZMod 3) 2).support ∧
       A₃.generatedBy.IsSelfDual ∧
       condSomePMF (sampleSelfDualCode (ZMod 3) 2) hnone3 = hollowMatPMF (ZMod 3) 4 2 2 hne3) ∧
    (∃ (hnone5 : sampleSelfDualCode (ZMod 5) 1 none ≠ 1)
       (hne5 : Nonempty (HollowMatSet (ZMod 5) 2 1 1))
       (A₅ : Matrix (Fin 1) (Fin 2) (ZMod 5)),
       some A₅ ∈ (sampleSelfDualCode (ZMod 5) 1).support ∧
       A₅.generatedBy.IsSelfDual ∧
       condSomePMF (sampleSelfDualCode (ZMod 5) 1) hnone5 = hollowMatPMF (ZMod 5) 2 1 1 hne5) ∧
    sampleSelfDualCode (ZMod 3) 1 none = 1 ∧
    sampleHollow (ZMod 3) 2 1 1 none = 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
  dsimp only
  have hχ3 : quadraticChar (ZMod 3) (-1) = -1 := by
    rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; decide), ZMod.card]; decide
  have hχ5 : quadraticChar (ZMod 5) (-1) = 1 := by
    rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; decide), ZMod.card]; decide
  have hq3_2 : quadraticChar (ZMod 3) (-1) ^ 2 = 1 := by rw [hχ3]; norm_num
  have hq3_1 : quadraticChar (ZMod 3) (-1) ^ 1 ≠ 1 := by rw [hχ3]; norm_num
  have hq5_1 : quadraticChar (ZMod 5) (-1) ^ 1 = 1 := by rw [hχ5]; norm_num
  have hnone3 : sampleSelfDualCode (ZMod 3) 2 none ≠ 1 :=
    mt (sampleSelfDualCode_none_eq_one_iff (ZMod 3) (by omega)).mp (not_not.mpr hq3_2)
  have hne3 : Nonempty (HollowMatSet (ZMod 3) 4 2 2) :=
    nonempty_hollowMatSet_of_reg (ZMod 3) (n := 4) (k := 2) (h := 2) le_rfl (by omega)
      (fun h ↦ h.2.2 hq3_2)
  obtain ⟨A₃, hA₃⟩ := exists_some_mem_support_of_none_ne_one _ hnone3
  have hsd3 := (sampleSelfDualCode_support_spec (ZMod 3) (by omega) hA₃).2
  have hnone5 : sampleSelfDualCode (ZMod 5) 1 none ≠ 1 :=
    mt (sampleSelfDualCode_none_eq_one_iff (ZMod 5) (by omega)).mp (not_not.mpr hq5_1)
  have hne5 : Nonempty (HollowMatSet (ZMod 5) 2 1 1) :=
    nonempty_hollowMatSet_of_reg (ZMod 5) (n := 2) (k := 1) (h := 1) le_rfl (by omega)
      (fun h ↦ h.2.2 hq5_1)
  obtain ⟨A₅, hA₅⟩ := exists_some_mem_support_of_none_ne_one _ hnone5
  have hsd5 := (sampleSelfDualCode_support_spec (ZMod 5) (by omega) hA₅).2
  have habort_sd : sampleSelfDualCode (ZMod 3) 1 none = 1 :=
    (sampleSelfDualCode_none_eq_one_iff (ZMod 3) (by omega)).mpr hq3_1
  have habort_h : sampleHollow (ZMod 3) 2 1 1 none = 1 :=
    (sampleHollow_none_eq_one_iff (ZMod 3) le_rfl (by omega) (by omega)).mpr ⟨rfl, rfl, hq3_1⟩
  exact ⟨⟨hnone3, hne3, A₃, hA₃, hsd3,
      condSomePMF_sampleSelfDualCode (ZMod 3) (by omega) hnone3 hne3⟩,
    ⟨hnone5, hne5, A₅, hA₅, hsd5,
      condSomePMF_sampleSelfDualCode (ZMod 5) (by omega) hnone5 hne5⟩,
    habort_sd, habort_h⟩

end ConcreteWitnesses

end Papers.arxiv_2610_08664

end
