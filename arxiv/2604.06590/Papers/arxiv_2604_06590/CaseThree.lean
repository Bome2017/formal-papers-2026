module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pritish Kamath, Ravi Kumar, Pasin
   Manurangsi, "When Majority Fails: Tight Bounds for Correlation Distillation Conjectures",
   arXiv:2604.06590, https://arxiv.org/abs/2604.06590. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06590.Counterexample
public import Papers.arxiv_2604_06590.PositiveBounds
import CslibFrontier.Foundations.BooleanAnalysis.Unate
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `n = 3` Case, Background Positive Results, and Non-Vacuity (`arXiv:2604.06590`, Section 6)

This module formalizes Section 6 of *When Majority Fails: Tight Bounds for Correlation
Distillation Conjectures* (`arXiv:2604.06590`), proving:
- Theorem `thm:n3` (`main.tex:320-328`) for both `Stab_ρ` and `Φ_p` with strictness,
- a public counterexample theorem (`three_case_reduction_counterexample`) refuting the literal
  statement of Lemma `lem:three-case-reduction` (`main.tex:749-755`) for `f(x) = x_1 x_2` and
  every `p ∈ (0, 1)`, together with its sharp repair (`three_case_reduction_repaired`),
- the cited positive background theorems (`thm:gopi-positive`, `main.tex:265-267`, and
  `thm:ix-positive`, `main.tex:285-287`) for all odd `n ≥ 1`, and
- concrete non-degenerate joint-hypothesis non-vacuity witnesses for the main theorems.

## Main definitions

* `Papers.arxiv_2604_06590.IsTwoXorThree`: the 6 two-variable parity functions `± x_i x_j` on
  `BitString 3`.
* `Papers.arxiv_2604_06590.IsThreeXorThree`: the 2 three-variable parity functions
  `± x_0 x_1 x_2` on `BitString 3`.

## Main results

* `Papers.arxiv_2604_06590.noiseStability_majority_three_le_of_isUnate`,
  `Papers.arxiv_2604_06590.noiseStability_majority_three_le_of_isPTF`: Theorem `thm:n3` (1).
* `Papers.arxiv_2604_06590.three_case_reduction_counterexample`: refutation of the literal
  statement of Lemma `lem:three-case-reduction` at `f(x) = x_1 x_2`.
* `Papers.arxiv_2604_06590.three_case_reduction_repaired`: sharp repair of Lemma
  `lem:three-case-reduction`.
* `Papers.arxiv_2604_06590.erasureCorrelation_le_majority_three`: Theorem `thm:n3` (2).
* `Papers.arxiv_2604_06590.theorem_n3`: combined Theorem `thm:n3` (`main.tex:320-328`).
* `Papers.arxiv_2604_06590.gopi_positive`: Theorem `thm:gopi-positive` (`main.tex:265-267`).
* `Papers.arxiv_2604_06590.ivanisvili_xie_positive`: Theorem `thm:ix-positive`
  (`main.tex:285-287`).
-/

public section

namespace Papers.arxiv_2604_06590

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-! ### Part 1: `Stab_ρ` for `n = 3` (`thm:n3` (1)) -/

/-- On `n = 3`, the top-level subset gap `G_{univ}(f)` is always nonnegative (for any Boolean
function `f`, since `Maj_3(x) Maj_3(-x) = -1 ≤ f(x) f(-x)`). -/
theorem stabSubsetGap_univ_nonneg_three (f : BooleanFunction 3) :
    0 ≤ stabSubsetGap f Finset.univ := by
  rw [stabSubsetGap_eq_abs]
  refine expect_nonneg fun x _ ↦ ?_
  have hflip : flipOn Finset.univ x = fun i ↦ !x i := by
    funext i; simp [flipOn]
  rw [hflip, majority_not_odd (n := 3) ⟨1, rfl⟩]
  cases majority 3 x <;> cases f x <;> cases f (fun i ↦ !x i) <;> norm_num

/-- **Theorem `thm:n3` (1), unate strengthening (`main.tex:324, 327, 738-745`)**: for every unate
`f : BooleanFunction 3` (not necessarily unbiased) and every `ρ ∈ (0, 1)`,
`Stab_ρ[Maj_3] ≤ Stab_ρ[f]`, strictly whenever `f` is not `Maj_3` up to sign flips. -/
theorem noiseStability_majority_three_le_of_isUnate {f : BooleanFunction 3} (hf : IsUnate f)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    noiseStability ρ (fun x ↦ signVal (majority 3 x)) ≤ noiseStability ρ (fun x ↦ signVal (f x)) ∧
      (¬ IsMajorityUpToSignFlips f →
        noiseStability ρ (fun x ↦ signVal (majority 3 x)) <
          noiseStability ρ (fun x ↦ signVal (f x))) := by
  obtain ⟨a, hmono⟩ := exists_monotone_comp_add_of_isUnate hf
  let f' : BooleanFunction 3 := fun x ↦ f (x + a)
  have hstab_eq : noiseStability ρ (fun x ↦ signVal (f' x)) =
      noiseStability ρ (fun x ↦ signVal (f x)) :=
    noiseStability_comp_add ρ (fun x ↦ signVal (f x)) a
  rw [← hstab_eq]
  set q : ℝ := (1 - ρ) / 2
  have hρeq : ρ = 1 - 2 * q := by simp only [q]; ring
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq_half : q < 1 / 2 := by dsimp only [q]; linarith
  have h1q : 0 < 1 - q := by linarith
  rw [hρeq]
  have hgap :
      noiseStability (1 - 2 * q) (fun x ↦ signVal (f' x)) -
        noiseStability (1 - 2 * q) (fun x ↦ signVal (majority 3 x)) =
      q * (1 - q) ^ 2 * ∑ S ∈ (univ : Finset (Fin 3)).powersetCard 1, stabSubsetGap f' S +
      q ^ 2 * (1 - q) * ∑ S ∈ (univ : Finset (Fin 3)).powersetCard 2, stabSubsetGap f' S +
      q ^ 3 * stabSubsetGap f' univ := by
    rw [noiseStability_sub_majority_eq_gap, gapFunctional_eq_sum]
    have hIcc : Icc 1 3 = {1, 2, 3} := by decide
    have hpc3 : (univ : Finset (Fin 3)).powersetCard 3 = {univ} := by
      ext S
      simp only [mem_powersetCard, subset_univ, true_and, mem_singleton]
      exact ⟨fun h ↦ eq_univ_of_card S (by simpa using h), fun h ↦ by simp [h]⟩
    rw [hIcc]
    simp only [sum_insert, mem_insert, mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, sum_singleton, hpc3]
    norm_num
    ring
  have hk1 := gap_level_one_ge (n := 3) ⟨1, rfl⟩ f' (stabSubsetGap f') (by norm_num : (0 : ℝ) < 2)
    (stabSubsetGap_singleton_of_monotone hmono)
  have hk2 := gap_level_two_ge (n := 3) ⟨1, rfl⟩ f' (stabSubsetGap f') (by norm_num : (0 : ℝ) < 2)
    (fun i j hij ↦ stabSubsetGap_pair_ge_of_monotone hmono hij)
  have hk3 := stabSubsetGap_univ_nonneg_three f'
  have hlb :
      4 * disagreementProb f' * q * (1 - q) * (1 - 2 * q) ≤
        noiseStability (1 - 2 * q) (fun x ↦ signVal (f' x)) -
          noiseStability (1 - 2 * q) (fun x ↦ signVal (majority 3 x)) := by
    rw [hgap]
    have h1 : q * (1 - q) ^ 2 * (2 * 2 * disagreementProb f') ≤
        q * (1 - q) ^ 2 * ∑ S ∈ (univ : Finset (Fin 3)).powersetCard 1, stabSubsetGap f' S :=
      mul_le_mul_of_nonneg_left hk1 (by positivity)
    have h2 : q ^ 2 * (1 - q) * (-2 * ((3 : ℝ) - 1) ^ 2 / 2 * disagreementProb f') ≤
        q ^ 2 * (1 - q) * ∑ S ∈ (univ : Finset (Fin 3)).powersetCard 2, stabSubsetGap f' S :=
      mul_le_mul_of_nonneg_left hk2 (by positivity)
    have h3 : 0 ≤ q ^ 3 * stabSubsetGap f' univ := mul_nonneg (by positivity) hk3
    linarith
  have hfac_pos : 0 < 4 * q * (1 - q) * (1 - 2 * q) := by
    have : 0 < 1 - 2 * q := by linarith
    positivity
  refine ⟨?_, fun hnot ↦ ?_⟩
  · have hmu_nn := disagreementProb_nonneg f'
    have hnn : 0 ≤ 4 * disagreementProb f' * q * (1 - q) * (1 - 2 * q) := by
      have : 4 * disagreementProb f' * q * (1 - q) * (1 - 2 * q) =
          disagreementProb f' * (4 * q * (1 - q) * (1 - 2 * q)) := by ring
      rw [this]
      exact mul_nonneg hmu_nn hfac_pos.le
    linarith
  · have hne : f' ≠ majority 3 := fun heq ↦
      hnot ((isMajorityUpToSignFlips_comp_add f a).1 ⟨0, by simpa [f'] using heq⟩)
    have hmu_pos : 0 < disagreementProb f' := (disagreementProb_pos_iff f').2 hne
    have hpos : 0 < 4 * disagreementProb f' * q * (1 - q) * (1 - 2 * q) := by
      have : 4 * disagreementProb f' * q * (1 - q) * (1 - 2 * q) =
          disagreementProb f' * (4 * q * (1 - q) * (1 - 2 * q)) := by ring
      rw [this]
      exact mul_pos hmu_pos hfac_pos
    linarith

/-- **Theorem `thm:n3` (1) (`main.tex:324, 327`)**: for every unbiased LTF `f : BooleanFunction 3`
and `ρ ∈ (0, 1)`, `Stab_ρ[Maj_3] ≤ Stab_ρ[f]`, strictly unless `f` is `Maj_3` up to sign flips. -/
theorem noiseStability_majority_three_le_of_isPTF {f : BooleanFunction 3}
    (_hf_unb : IsUnbiased f) (hf_ltf : IsPTF 1 f) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    noiseStability ρ (fun x ↦ signVal (majority 3 x)) ≤ noiseStability ρ (fun x ↦ signVal (f x)) ∧
      (¬ IsMajorityUpToSignFlips f →
        noiseStability ρ (fun x ↦ signVal (majority 3 x)) <
          noiseStability ρ (fun x ↦ signVal (f x))) :=
  noiseStability_majority_three_le_of_isUnate hf_ltf.isUnate hρ0 hρ1

/-! ### Part 2: `Φ_p` for `n = 3`, Disproof & Repair of Lemma `lem:three-case-reduction` -/

/-- The 6 two-variable parity functions `± x_i x_j` on `BitString 3`. -/
@[expose] def IsTwoXorThree (f : BooleanFunction 3) : Prop :=
  ∃ (i j : Fin 3) (b : Bool), i ≠ j ∧ f = fun x ↦ b ^^ (x i ^^ x j)

/-- The 2 three-variable parity functions `± x_0 x_1 x_2` on `BitString 3`. -/
@[expose] def IsThreeXorThree (f : BooleanFunction 3) : Prop :=
  ∃ b : Bool, f = fun x ↦ b ^^ (x 0 ^^ x 1 ^^ x 2)

/-- Helper: concrete bit-string constructor on `Fin 3`. -/
private def mk3 (a b c : Bool) : BitString 3
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private theorem mk3_zero (a b c : Bool) : mk3 a b c 0 = a := rfl
private theorem mk3_one (a b c : Bool) : mk3 a b c 1 = b := rfl
private theorem mk3_two (a b c : Bool) : mk3 a b c 2 = c := rfl

private theorem exists_perm_fin3 {i j : Fin 3} (hij : i ≠ j) :
    ∃ e : Fin 3 ≃ Fin 3, e.symm 0 = i ∧ e.symm 1 = j := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨Equiv.refl _, rfl, rfl⟩
  · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
  · exact absurd rfl hij
  · exact ⟨(Equiv.swap 0 2).trans (Equiv.swap 0 1), by decide, by decide⟩
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2), by decide, by decide⟩
  · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
  · exact absurd rfl hij

private theorem sum_bitString3 {M : Type*} [AddCommMonoid M] (F : BitString 3 → M) :
    ∑ x : BitString 3, F x =
      F (mk3 false false false) + F (mk3 false false true) +
      F (mk3 false true false) + F (mk3 false true true) +
      F (mk3 true false false) + F (mk3 true false true) +
      F (mk3 true true false) + F (mk3 true true true) := by
  let e : (Bool × Bool × Bool) ≃ BitString 3 :=
    { toFun := fun ⟨a, b, c⟩ ↦ mk3 a b c
      invFun := fun x ↦ (x 0, x 1, x 2)
      left_inv := fun ⟨a, b, c⟩ ↦ rfl
      right_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun p ↦ F (e p)) F fun _ ↦ rfl]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Equiv.coe_fn_mk, e]
  ac_rfl

private theorem expect_bitString3 (F : BitString 3 → ℝ) :
    𝔼 x : BitString 3, F x =
      (F (mk3 false false false) + F (mk3 false false true) +
       F (mk3 false true false) + F (mk3 false true true) +
       F (mk3 true false false) + F (mk3 true false true) +
       F (mk3 true true false) + F (mk3 true true true)) / 8 := by
  rw [Fintype.expect_eq_sum_div_card, sum_bitString3]
  have hcard : (Fintype.card (BitString 3) : ℝ) = 8 := by norm_num
  rw [hcard]

private theorem bernoulliAverage_bitString3 (p : ℝ) (F : BitString 3 → ℝ) :
    bernoulliAverage p F =
      (1 - p) ^ 3 * F (mk3 false false false) +
      p * (1 - p) ^ 2 * (F (mk3 true false false) + F (mk3 false true false) +
        F (mk3 false false true)) +
      p ^ 2 * (1 - p) * (F (mk3 true true false) + F (mk3 true false true) +
        F (mk3 false true true)) +
      p ^ 3 * F (mk3 true true true) := by
  rw [bernoulliAverage, sum_bitString3]
  have hw (a b c : Bool) :
      bernoulliWeight p (mk3 a b c) =
        (if a then p else 1 - p) * (if b then p else 1 - p) * (if c then p else 1 - p) := by
    cases a <;> cases b <;> cases c <;>
      simp [bernoulliWeight, Fin.prod_univ_three, mk3_zero, mk3_one, mk3_two]
  simp only [hw, Bool.false_eq_true, ↓reduceIte]
  ring

private theorem projectionAverage_bitString3 (g : BitString 3 → ℝ) (a b c x0 x1 x2 : Bool) :
    projectionAverage g (mk3 a b c) (mk3 x0 x1 x2) =
      (g (mk3 (if a then x0 else false) (if b then x1 else false) (if c then x2 else false)) +
       g (mk3 (if a then x0 else false) (if b then x1 else false) (if c then x2 else true)) +
       g (mk3 (if a then x0 else false) (if b then x1 else true) (if c then x2 else false)) +
       g (mk3 (if a then x0 else false) (if b then x1 else true) (if c then x2 else true)) +
       g (mk3 (if a then x0 else true) (if b then x1 else false) (if c then x2 else false)) +
       g (mk3 (if a then x0 else true) (if b then x1 else false) (if c then x2 else true)) +
       g (mk3 (if a then x0 else true) (if b then x1 else true) (if c then x2 else false)) +
       g (mk3 (if a then x0 else true) (if b then x1 else true) (if c then x2 else true))) / 8 := by
  have hres (d e f' : Bool) :
      resample (mk3 a b c) (mk3 d e f') (mk3 x0 x1 x2) =
        mk3 (if a then x0 else d) (if b then x1 else e) (if c then x2 else f') := by
    funext k; fin_cases k <;> rfl
  rw [projectionAverage, expect_bitString3]
  simp only [hres]

private theorem expect_abs_projectionAverage_bitString3 (g : BitString 3 → ℝ) (a b c : Bool) :
    𝔼 x : BitString 3, |projectionAverage g (mk3 a b c) x| =
      (|projectionAverage g (mk3 a b c) (mk3 false false false)| +
       |projectionAverage g (mk3 a b c) (mk3 false false true)| +
       |projectionAverage g (mk3 a b c) (mk3 false true false)| +
       |projectionAverage g (mk3 a b c) (mk3 false true true)| +
       |projectionAverage g (mk3 a b c) (mk3 true false false)| +
       |projectionAverage g (mk3 a b c) (mk3 true false true)| +
       |projectionAverage g (mk3 a b c) (mk3 true true false)| +
       |projectionAverage g (mk3 a b c) (mk3 true true true)|) / 8 :=
  expect_bitString3 _

/-- Exact closed form `Φ_p[Maj_3] = (3 / 2) p (1 - p) + p^3`. -/
theorem erasureCorrelation_majority_three (p : ℝ) :
    erasureCorrelation p (majority 3) = 3 / 2 * p * (1 - p) + p ^ 3 := by
  rw [erasureCorrelation_eq_bernoulliAverage, bernoulliAverage_bitString3]
  have hval (a b c : Bool) :
      majority 3 (mk3 a b c) = decide (2 ≤ a.toNat + b.toNat + c.toNat) := by
    rw [majority, threshold_apply, weight_eq_sum_toNat, Fin.sum_univ_three]
    rfl
  simp only [expect_abs_projectionAverage_bitString3]
  simp only [projectionAverage_bitString3, hval]
  norm_num
  ring

/-- Exact closed form `Φ_p[x_0 ⊕ x_1] = p^2`. -/
theorem erasureCorrelation_twoXor01 (p : ℝ) :
    erasureCorrelation p (fun x : BitString 3 ↦ x 0 ^^ x 1) = p ^ 2 := by
  rw [erasureCorrelation_eq_bernoulliAverage, bernoulliAverage_bitString3]
  simp only [expect_abs_projectionAverage_bitString3]
  simp only [projectionAverage_bitString3, mk3_zero, mk3_one]
  norm_num
  ring

/-- Every 2-XOR function `± x_i x_j` on `BitString 3` has `Φ_p[f] = p^2`. -/
theorem erasureCorrelation_of_isTwoXorThree (p : ℝ) {f : BooleanFunction 3}
    (hf : IsTwoXorThree f) : erasureCorrelation p f = p ^ 2 := by
  obtain ⟨i, j, b, hij, rfl⟩ := hf
  have hneg : erasureCorrelation p (fun x : BitString 3 ↦ b ^^ (x i ^^ x j)) =
      erasureCorrelation p (fun x : BitString 3 ↦ x i ^^ x j) := by
    cases b
    · simp only [Bool.false_xor]
    · simpa only [Bool.true_xor] using erasureCorrelation_not p (fun x : BitString 3 ↦ x i ^^ x j)
  rw [hneg]
  obtain ⟨e, he0, he1⟩ := exists_perm_fin3 hij
  have hfun : (fun x : BitString 3 ↦ x i ^^ x j) =
      fun x ↦ (fun y : BitString 3 ↦ y 0 ^^ y 1) (fun k ↦ x (e.symm k)) := by
    funext x; simp [he0, he1]
  rw [hfun, erasureCorrelation_comp_equiv e p (fun y : BitString 3 ↦ y 0 ^^ y 1),
    erasureCorrelation_twoXor01]

/-- Exact closed form `Φ_p[f] = p^3` for any 3-XOR function `± x_0 x_1 x_2`. -/
theorem erasureCorrelation_of_isThreeXorThree (p : ℝ) {f : BooleanFunction 3}
    (hf : IsThreeXorThree f) : erasureCorrelation p f = p ^ 3 := by
  obtain ⟨b, rfl⟩ := hf
  have hneg : erasureCorrelation p (fun x : BitString 3 ↦ b ^^ (x 0 ^^ x 1 ^^ x 2)) =
      erasureCorrelation p (fun x : BitString 3 ↦ x 0 ^^ x 1 ^^ x 2) := by
    cases b
    · simp only [Bool.false_xor]
    · simpa only [Bool.true_xor] using
        erasureCorrelation_not p (fun x : BitString 3 ↦ x 0 ^^ x 1 ^^ x 2)
  rw [hneg, erasureCorrelation_eq_bernoulliAverage, bernoulliAverage_bitString3]
  simp only [expect_abs_projectionAverage_bitString3]
  simp only [projectionAverage_bitString3, mk3_zero, mk3_one, mk3_two]
  norm_num

/-- Tower law / Jensen monotonicity of `𝔼_x |projectionAverage f s x|` in the mask `s`. -/
theorem expect_abs_projectionAverage_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) {s t : ι → Bool} (hst : s ≤ t) :
    (𝔼 x, |projectionAverage f s x|) ≤ 𝔼 x, |projectionAverage f t x| := by
  have htower (x : ι → Bool) :
      projectionAverage f s x = projectionAverage (projectionAverage f t) s x := by
    simp only [projectionAverage]
    have hres (y z : ι → Bool) :
        resample t z (resample s y x) = resample s (resample t z y) x := by
      funext i
      simp only [resample_apply]
      have hi := hst i
      cases hs : s i <;> cases ht : t i <;> simp_all [Bool.le_iff_imp]
    simp_rw [hres]
    rw [Finset.expect_comm]
    exact (expect_resample (fun w ↦ f (resample s w x)) t).symm
  calc (𝔼 x, |projectionAverage f s x|)
      = 𝔼 x, |projectionAverage (projectionAverage f t) s x| :=
        expect_congr rfl fun x _ ↦ congrArg abs (htower x)
    _ ≤ 𝔼 x, projectionAverage (fun z ↦ |projectionAverage f t z|) s x :=
        expect_le_expect fun x _ ↦ abs_expect_le _ _
    _ = 𝔼 x, |projectionAverage f t x| := expect_projectionAverage _ s

/-- Classification of unbiased 3-variable Boolean functions with all degree-one Fourier
coefficients zero: they are precisely the 6 two-XORs and 2 three-XORs. -/
theorem isTwoXorThree_or_isThreeXorThree_of_fourierCoeff_zero {f : BooleanFunction 3}
    (hf_unb : IsUnbiased f)
    (hfc : ∀ i : Fin 3, fourierCoeff (fun x ↦ signVal (f x)) {i} = 0) :
    IsTwoXorThree f ∨ IsThreeXorThree f := by
  have h0 : 𝔼 x : BitString 3, signVal (f x) = 0 := hf_unb.expect_signVal_eq_zero
  have h1 := hfc 0
  have h2 := hfc 1
  have h3 := hfc 2
  simp only [fourierCoeff, chi_singleton, expect_bitString3, mk3_zero, mk3_one, mk3_two,
    signVal_false, signVal_true] at h0 h1 h2 h3
  set a := f (mk3 false false false)
  set b := f (mk3 false false true)
  set c := f (mk3 false true false)
  set d := f (mk3 false true true)
  set e := f (mk3 true false false)
  set g := f (mk3 true false true)
  set h := f (mk3 true true false)
  set k := f (mk3 true true true)
  have hsum :
      signVal a + signVal b + signVal c + signVal d +
        signVal e + signVal g + signVal h + signVal k = 0 := by linarith
  have hx0 :
      signVal a + signVal b + signVal c + signVal d -
        signVal e - signVal g - signVal h - signVal k = 0 := by linarith
  have hx1 :
      signVal a + signVal b - signVal c - signVal d +
        signVal e + signVal g - signVal h - signVal k = 0 := by linarith
  have hx2 :
      signVal a - signVal b + signVal c - signVal d +
        signVal e - signVal g + signVal h - signVal k = 0 := by linarith
  have habcd : signVal a + signVal b + signVal c + signVal d = 0 := by linarith
  have habeg : signVal a + signVal b + signVal e + signVal g = 0 := by linarith
  have haceh : signVal a + signVal c + signVal e + signVal h = 0 := by linarith
  have hfun (φ : BooleanFunction 3)
      (h000 : a = φ (mk3 false false false))
      (h001 : b = φ (mk3 false false true))
      (h010 : c = φ (mk3 false true false))
      (h011 : d = φ (mk3 false true true))
      (h100 : e = φ (mk3 true false false))
      (h101 : g = φ (mk3 true false true))
      (h110 : h = φ (mk3 true true false))
      (h111 : k = φ (mk3 true true true)) : f = φ := by
    funext x
    have hx : x = mk3 (x 0) (x 1) (x 2) := funext fun i ↦ by fin_cases i <;> rfl
    rw [hx]
    cases hx0' : x 0 <;> cases hx1' : x 1 <;> cases hx2' : x 2
    · exact h000
    · exact h001
    · exact h010
    · exact h011
    · exact h100
    · exact h101
    · exact h110
    · exact h111
  rcases Bool.eq_false_or_eq_true a with ha | ha <;>
  rcases Bool.eq_false_or_eq_true b with hb | hb <;>
  rcases Bool.eq_false_or_eq_true c with hc | hc <;>
  rcases Bool.eq_false_or_eq_true d with hd | hd <;>
  (simp only [ha, hb, hc, hd, signVal_false, signVal_true] at habcd hsum habeg haceh;
    try linarith) <;>
  rcases Bool.eq_false_or_eq_true e with he | he <;>
  rcases Bool.eq_false_or_eq_true g with hg | hg <;>
  (simp only [he, hg, signVal_false, signVal_true] at hsum habeg haceh;
    try linarith) <;>
  rcases Bool.eq_false_or_eq_true h with hh | hh <;>
  (simp only [hh, signVal_false, signVal_true] at hsum haceh;
    try linarith) <;>
  rcases Bool.eq_false_or_eq_true k with hk | hk <;>
  (simp only [hk, signVal_false, signVal_true] at hsum;
    try linarith)
  · left; exact ⟨0, 1, true, by decide, hfun _ (by simpa [mk3_zero, mk3_one] using ha)
      (by simpa [mk3_zero, mk3_one] using hb) (by simpa [mk3_zero, mk3_one] using hc)
      (by simpa [mk3_zero, mk3_one] using hd) (by simpa [mk3_zero, mk3_one] using he)
      (by simpa [mk3_zero, mk3_one] using hg) (by simpa [mk3_zero, mk3_one] using hh)
      (by simpa [mk3_zero, mk3_one] using hk)⟩
  · left; exact ⟨0, 2, true, by decide, hfun _ (by simpa [mk3_zero, mk3_two] using ha)
      (by simpa [mk3_zero, mk3_two] using hb) (by simpa [mk3_zero, mk3_two] using hc)
      (by simpa [mk3_zero, mk3_two] using hd) (by simpa [mk3_zero, mk3_two] using he)
      (by simpa [mk3_zero, mk3_two] using hg) (by simpa [mk3_zero, mk3_two] using hh)
      (by simpa [mk3_zero, mk3_two] using hk)⟩
  · left; exact ⟨1, 2, true, by decide, hfun _ (by simpa [mk3_one, mk3_two] using ha)
      (by simpa [mk3_one, mk3_two] using hb) (by simpa [mk3_one, mk3_two] using hc)
      (by simpa [mk3_one, mk3_two] using hd) (by simpa [mk3_one, mk3_two] using he)
      (by simpa [mk3_one, mk3_two] using hg) (by simpa [mk3_one, mk3_two] using hh)
      (by simpa [mk3_one, mk3_two] using hk)⟩
  · right; exact ⟨true, hfun _ (by simpa [mk3_zero, mk3_one, mk3_two] using ha)
      (by simpa [mk3_zero, mk3_one, mk3_two] using hb)
      (by simpa [mk3_zero, mk3_one, mk3_two] using hc)
      (by simpa [mk3_zero, mk3_one, mk3_two] using hd)
      (by simpa [mk3_zero, mk3_one, mk3_two] using he)
      (by simpa [mk3_zero, mk3_one, mk3_two] using hg)
      (by simpa [mk3_zero, mk3_one, mk3_two] using hh)
      (by simpa [mk3_zero, mk3_one, mk3_two] using hk)⟩
  · right; exact ⟨false, hfun _ (by simpa [mk3_zero, mk3_one, mk3_two] using ha)
      (by simpa [mk3_zero, mk3_one, mk3_two] using hb)
      (by simpa [mk3_zero, mk3_one, mk3_two] using hc)
      (by simpa [mk3_zero, mk3_one, mk3_two] using hd)
      (by simpa [mk3_zero, mk3_one, mk3_two] using he)
      (by simpa [mk3_zero, mk3_one, mk3_two] using hg)
      (by simpa [mk3_zero, mk3_one, mk3_two] using hh)
      (by simpa [mk3_zero, mk3_one, mk3_two] using hk)⟩
  · left; exact ⟨1, 2, false, by decide, hfun _ (by simpa [mk3_one, mk3_two] using ha)
      (by simpa [mk3_one, mk3_two] using hb) (by simpa [mk3_one, mk3_two] using hc)
      (by simpa [mk3_one, mk3_two] using hd) (by simpa [mk3_one, mk3_two] using he)
      (by simpa [mk3_one, mk3_two] using hg) (by simpa [mk3_one, mk3_two] using hh)
      (by simpa [mk3_one, mk3_two] using hk)⟩
  · left; exact ⟨0, 2, false, by decide, hfun _ (by simpa [mk3_zero, mk3_two] using ha)
      (by simpa [mk3_zero, mk3_two] using hb) (by simpa [mk3_zero, mk3_two] using hc)
      (by simpa [mk3_zero, mk3_two] using hd) (by simpa [mk3_zero, mk3_two] using he)
      (by simpa [mk3_zero, mk3_two] using hg) (by simpa [mk3_zero, mk3_two] using hh)
      (by simpa [mk3_zero, mk3_two] using hk)⟩
  · left; exact ⟨0, 1, false, by decide, hfun _ (by simpa [mk3_zero, mk3_one] using ha)
      (by simpa [mk3_zero, mk3_one] using hb) (by simpa [mk3_zero, mk3_one] using hc)
      (by simpa [mk3_zero, mk3_one] using hd) (by simpa [mk3_zero, mk3_one] using he)
      (by simpa [mk3_zero, mk3_one] using hg) (by simpa [mk3_zero, mk3_one] using hh)
      (by simpa [mk3_zero, mk3_one] using hk)⟩

/-- **Disproof of the literal statement of Lemma `lem:three-case-reduction` (`main.tex:749-755`)**:
for the unbiased 2-XOR function `f₀(x) = x_0 ⊕ x_1` and ANY `p ∈ (0, 1)`, there exists NO unbiased
function `f' : BooleanFunction 3` with `Φ_p[f'] = Φ_p[f₀]` admitting an optimal decoder `g`
satisfying property (ii) of `lem:three-case-reduction` (`g(x_{i,j}) = (x_i + x_j)/2` whenever
`x_i = x_j`). (At `main.tex:773`, the proof proposes replacing `-x_1 x_2` with `+x_1 x_2`, but
`+x_1 x_2` still violates (ii) at `x_1 = x_2 = -1`, where `𝔼[x_1 x_2 | x_1 = x_2 = -1] = +1`.) -/
theorem three_case_reduction_counterexample {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let f₀ : BooleanFunction 3 := fun x ↦ x 0 ^^ x 1
    IsUnbiased f₀ ∧
      ¬ ∃ (f' : BooleanFunction 3) (g : BitString 3 → BitString 3 → ℝ),
        IsUnbiased f' ∧
        erasureCorrelation p f' = erasureCorrelation p f₀ ∧
        IsOptimalDecoder f' g ∧
        (∀ (i j : Fin 3), i ≠ j → ∀ x : BitString 3, x i = x j →
          g (fun k ↦ decide (k = i ∨ k = j)) x = (signVal (x i) + signVal (x j)) / 2) := by
  intro f₀
  have hf0_unb : IsUnbiased f₀ := by
    rw [isUnbiased_iff_expect_zero, expect_bitString3]
    simp [f₀, mk3_zero, mk3_one]
  refine ⟨hf0_unb, ?_⟩
  rintro ⟨f', g, hf'_unb, hphi_eq, hg_opt, hg_pair⟩
  rw [erasureCorrelation_twoXor01] at hphi_eq
  by_cases hfc_zero : ∀ i : Fin 3, fourierCoeff (fun x ↦ signVal (f' x)) {i} = 0
  · rcases isTwoXorThree_or_isThreeXorThree_of_fourierCoeff_zero hf'_unb hfc_zero with h2 | h3
    · obtain ⟨i, j, b, hij, rfl⟩ := h2
      let s : BitString 3 := fun k ↦ decide (k = i ∨ k = j)
      cases b
      · -- `f'(x) = x i ^^ x j`: violates (ii) at `x = fun _ ↦ true` (`x_i = x_j = -1`).
        let x : BitString 3 := fun _ ↦ true
        have hproj : projectionAverage (fun y : BitString 3 ↦ signVal (false ^^ (y i ^^ y j))) s x =
            1 := by
          simp only [projectionAverage, Bool.false_xor]
          have hpt (y : BitString 3) : signVal (resample s y x i ^^ resample s y x j) = 1 := by
            simp [resample, s, x]
          simp_rw [hpt]
          exact Fintype.expect_const _
        have hopt := hg_opt.mul_projectionAverage_eq_abs s x
        rw [hproj, mul_one, abs_one] at hopt
        have hpair := hg_pair i j hij x rfl
        simp only [s, x, signVal_true] at hopt hpair
        linarith
      · -- `f'(x) = !(x i ^^ x j)`: violates (ii) at `x = fun _ ↦ false` (`x_i = x_j = +1`).
        let x : BitString 3 := fun _ ↦ false
        have hproj : projectionAverage (fun y : BitString 3 ↦ signVal (true ^^ (y i ^^ y j))) s x =
            -1 := by
          simp only [projectionAverage, Bool.true_xor]
          have hpt (y : BitString 3) : signVal (!(resample s y x i ^^ resample s y x j)) = -1 := by
            simp [resample, s, x]
          simp_rw [hpt]
          exact Fintype.expect_const _
        have hopt := hg_opt.mul_projectionAverage_eq_abs s x
        rw [hproj, mul_neg_one, abs_neg, abs_one] at hopt
        have hpair := hg_pair i j hij x rfl
        simp only [s, x, signVal_false] at hopt hpair
        linarith
    · rw [erasureCorrelation_of_isThreeXorThree p h3] at hphi_eq
      have : p ^ 3 < p ^ 2 := by nlinarith [sq_pos_of_pos hp0]
      linarith
  · -- Some degree-one Fourier coefficient is nonzero, hence `≥ 1/2` in absolute value, forcing
    -- `Φ_p[f'] ≥ (1/2) p (1 - p)^2 + p^2 (1 - p) + p^3 > p^2`.
    push Not at hfc_zero
    obtain ⟨i₀, hi₀⟩ := hfc_zero
    have hge_half : (1 / 2 : ℝ) ≤ |fourierCoeff (fun x ↦ signVal (f' x)) {i₀}| := by
      have h8 : (8 : ℝ) * fourierCoeff (fun x ↦ signVal (f' x)) {i₀} =
          ∑ x : BitString 3, signVal (f' x) * signVal (x i₀) := by
        rw [fourierCoeff, Fintype.expect_eq_sum_div_card]
        simp only [chi_singleton, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
        norm_num
        ring
      have hsum_int :
          ∃ z : ℤ, (∑ x : BitString 3, signVal (f' x) * signVal (x i₀)) = 4 * (z : ℝ) := by
        -- Sum of 8 `±1`s with `∑ signVal (f' x) = 0` is congruent to `0 (mod 4)`!
        have h0 : ∑ x : BitString 3, signVal (f' x) = 0 := by
          have := hf'_unb.expect_signVal_eq_zero
          rw [Fintype.expect_eq_sum_div_card] at this
          have hne : (Fintype.card (BitString 3) : ℝ) ≠ 0 := by positivity
          exact (div_eq_zero_iff.1 this).resolve_right hne
        have hadd :
            (∑ x : BitString 3, signVal (f' x) * signVal (x i₀)) =
              2 * ∑ x : BitString 3, if x i₀ = false then signVal (f' x) else 0 := by
          have hpt (x : BitString 3) :
              signVal (f' x) * signVal (x i₀) + signVal (f' x) =
                2 * if x i₀ = false then signVal (f' x) else 0 := by
            cases x i₀ <;> simp; ring
          have := sum_congr rfl fun x (_ : x ∈ univ) ↦ hpt x
          rw [sum_add_distrib, h0, add_zero, ← mul_sum] at this
          exact this
        let k : ℕ := #{x : BitString 3 | x i₀ = false ∧ f' x = true}
        have hcard_half : #{x : BitString 3 | x i₀ = false} = 4 := by
          fin_cases i₀ <;> decide
        have hk_sum :
            (∑ x : BitString 3, if x i₀ = false then signVal (f' x) else 0) =
              4 - 2 * (k : ℝ) := by
          have hpt (x : BitString 3) :
              (if x i₀ = false then signVal (f' x) else 0) =
                (if x i₀ = false then (1 : ℝ) else 0) -
                  2 * (if x i₀ = false ∧ f' x = true then (1 : ℝ) else 0) := by
            cases x i₀ <;> cases f' x <;> norm_num
          simp_rw [hpt, sum_sub_distrib, ← mul_sum, sum_boole]
          dsimp only [k]
          rw [hcard_half]
          norm_num
        refine ⟨2 - (k : ℤ), ?_⟩
        rw [hadd, hk_sum]
        push_cast
        ring
      obtain ⟨z, hz⟩ := hsum_int
      have hz_ne : z ≠ 0 := by
        intro h0
        apply hi₀
        simp only [h0, Int.cast_zero, mul_zero] at hz
        linarith
      have hz_abs : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz_ne
      have habs : 8 * |fourierCoeff (fun x ↦ signVal (f' x)) {i₀}| = 4 * |(z : ℝ)| := by
        have h1 : |8 * fourierCoeff (fun x ↦ signVal (f' x)) {i₀}| = |4 * (z : ℝ)| :=
          congrArg abs (h8.trans hz)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
          abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
        exact h1
      linarith
    -- Compute singleton expectation at `s₀ = {i₀}`.
    let s₀ : BitString 3 := fun k ↦ decide (k = i₀)
    have hs₀_val :
        (1 / 2 : ℝ) ≤ 𝔼 x : BitString 3, |projectionAverage (fun y ↦ signVal (f' y)) s₀ x| := by
      have hproj (x : BitString 3) :
          projectionAverage (fun y ↦ signVal (f' y)) s₀ x =
            signVal (x i₀) * fourierCoeff (fun y ↦ signVal (f' y)) {i₀} := by
        have hres (y : BitString 3) : resample s₀ y x = Function.update y i₀ (x i₀) := by
          funext k
          by_cases hk : k = i₀
          · subst hk; simp [s₀, resample]
          · simp [s₀, resample, hk]
        have h1 :
            (𝔼 y : BitString 3, signVal (f' y) * (1 + signVal (x i₀) * signVal (y i₀))) =
              𝔼 y : BitString 3, signVal (f' (Function.update y i₀ (x i₀))) := by
          have hsum_eq := sum_update_false_add_update_true i₀
            (fun y : BitString 3 ↦ signVal (f' y) * (1 + signVal (x i₀) * signVal (y i₀)))
          have hpair (y : BitString 3) :
              signVal (f' (Function.update y i₀ false)) *
                (1 + signVal (x i₀) * signVal (Function.update y i₀ false i₀)) +
              signVal (f' (Function.update y i₀ true)) *
                (1 + signVal (x i₀) * signVal (Function.update y i₀ true i₀)) =
                2 * signVal (f' (Function.update y i₀ (x i₀))) := by
            simp only [Function.update_self]
            cases x i₀ <;> simp <;> ring
          simp_rw [hpair, ← mul_sum] at hsum_eq
          rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
          congr 1; linarith
        rw [projectionAverage]
        simp_rw [hres]
        rw [← h1]
        have hexp :
            (fun y : BitString 3 ↦ signVal (f' y) * (1 + signVal (x i₀) * signVal (y i₀))) =
              fun y ↦ signVal (f' y) + signVal (x i₀) * (signVal (f' y) * signVal (y i₀)) :=
          funext fun y ↦ by ring
        have hunb : 𝔼 y : BitString 3, signVal (f' y) = 0 := hf'_unb.expect_signVal_eq_zero
        rw [hexp, expect_add_distrib, ← mul_expect, hunb, zero_add, fourierCoeff]
        simp only [chi_singleton]
      simp_rw [hproj, abs_mul, abs_signVal, one_mul, Fintype.expect_const]
      exact hge_half
    -- Lower-bound `Φ_p[f']` via `k = 1`, `k = 2` (two pairs containing `i₀`), and `k = 3`.
    have hphi_lb :
        (1 / 2) * p * (1 - p) ^ 2 + p ^ 2 * (1 - p) + p ^ 3 ≤ erasureCorrelation p f' := by
      rw [erasureCorrelation_eq_bernoulliAverage]
      have hpt_nn (s : BitString 3) :
          0 ≤ 𝔼 x : BitString 3, |projectionAverage (fun y ↦ signVal (f' y)) s x| :=
        expect_nonneg fun _ _ ↦ abs_nonneg _
      have hmask1 :
          (1 / 2 : ℝ) ≤ ∑ S ∈ (univ : Finset (Fin 3)).powersetCard 1,
            𝔼 x : BitString 3, |projectionAverage (fun y ↦ signVal (f' y))
              (fun k ↦ decide (k ∈ S)) x| := by
        have hmem : ({i₀} : Finset (Fin 3)) ∈ (univ : Finset (Fin 3)).powersetCard 1 :=
          mem_powersetCard.2 ⟨subset_univ _, card_singleton i₀⟩
        have hle := single_le_sum (fun S _ ↦ hpt_nn (fun k ↦ decide (k ∈ S))) hmem
        have hseq : (fun k : Fin 3 ↦ decide (k ∈ ({i₀} : Finset (Fin 3)))) = s₀ := by
          funext k; simp [s₀]
        rw [hseq] at hle
        exact hs₀_val.trans hle
      have hmask2 :
          (1 : ℝ) ≤ ∑ S ∈ (univ : Finset (Fin 3)).powersetCard 2,
            𝔼 x : BitString 3, |projectionAverage (fun y ↦ signVal (f' y))
              (fun k ↦ decide (k ∈ S)) x| := by
        have hpair_ge (j : Fin 3) (hj : j ≠ i₀) :
            (1 / 2 : ℝ) ≤ 𝔼 x : BitString 3, |projectionAverage (fun y ↦ signVal (f' y))
              (fun k ↦ decide (k ∈ ({i₀, j} : Finset (Fin 3)))) x| := by
          refine hs₀_val.trans (expect_abs_projectionAverage_mono _ fun k ↦ ?_)
          by_cases hk : k = i₀ <;> simp [s₀, hk]
        -- Pick the two distinct elements `j₁, j₂ ∈ univ.erase i₀`.
        have hcard2 : (univ.erase i₀ : Finset (Fin 3)).card = 2 := by
          rw [card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
        obtain ⟨j₁, j₂, hj12, heq_er⟩ := card_eq_two.1 hcard2
        have hj1 : j₁ ≠ i₀ := (mem_erase.1 (heq_er ▸ mem_insert_self j₁ {j₂})).1
        have hj2 : j₂ ≠ i₀ := (mem_erase.1 (heq_er ▸ mem_insert_of_mem (mem_singleton_self j₂))).1
        have hsub : ({({i₀, j₁} : Finset (Fin 3)), {i₀, j₂}} : Finset (Finset (Fin 3))) ⊆
            (univ : Finset (Fin 3)).powersetCard 2 := by
          intro S hS
          simp only [mem_insert, mem_singleton] at hS
          rcases hS with rfl | rfl
          · exact mem_powersetCard.2 ⟨subset_univ _, card_pair hj1.symm⟩
          · exact mem_powersetCard.2 ⟨subset_univ _, card_pair hj2.symm⟩
        have hne_pair : ({i₀, j₁} : Finset (Fin 3)) ≠ {i₀, j₂} := by
          intro heq
          have hm : j₁ ∈ ({i₀, j₂} : Finset (Fin 3)) :=
            heq ▸ mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact hj1 rfl
          · exact hj12 rfl
        have hsum_le := sum_le_sum_of_subset_of_nonneg
          (f := fun S : Finset (Fin 3) ↦
            𝔼 x : BitString 3, |projectionAverage (fun y ↦ signVal (f' y))
              (fun k ↦ decide (k ∈ S)) x|)
          hsub fun S _ _ ↦ hpt_nn _
        rw [sum_pair hne_pair] at hsum_le
        linarith [hpair_ge j₁ hj1, hpair_ge j₂ hj2]
      have hmask3 :
          ∑ S ∈ (univ : Finset (Fin 3)).powersetCard 3,
            𝔼 x : BitString 3, |projectionAverage (fun y ↦ signVal (f' y))
              (fun k ↦ decide (k ∈ S)) x| = 1 := by
        have hpc3 : (univ : Finset (Fin 3)).powersetCard 3 = {univ} := by
          ext S; simp only [mem_powersetCard, subset_univ, true_and, mem_singleton]
          exact ⟨fun h ↦ eq_univ_of_card S (by simpa using h), fun h ↦ by simp [h]⟩
        rw [hpc3, sum_singleton]
        have htrue : (fun k : Fin 3 ↦ decide (k ∈ (univ : Finset (Fin 3)))) = fun _ ↦ true := by
          funext k; simp
        rw [htrue]
        have hpt (x : BitString 3) :
            |projectionAverage (fun y ↦ signVal (f' y)) (fun _ ↦ true) x| = 1 := by
          simp [projectionAverage, resample_true]
        simp [hpt]
      have hrew := bernoulliAverage_eq_sum_powersetCard (ι := Fin 3) p
        (fun S ↦ 𝔼 x : BitString 3, |projectionAverage (fun y ↦ signVal (f' y))
          (fun k ↦ decide (k ∈ S)) x|)
      have hpt_eq :
          (fun s : BitString 3 ↦
              𝔼 x : BitString 3, |projectionAverage (fun y ↦ signVal (f' y)) s x|) =
            fun s ↦ 𝔼 x : BitString 3, |projectionAverage (fun y ↦ signVal (f' y))
              (fun k ↦ decide (k ∈ univ.filter fun i ↦ s i = true)) x| := by
        funext s; rw [mask_eq_decide_mem_filter]
      rw [hpt_eq, hrew, Fintype.card_fin]
      have hr4 : range 4 = {0, 1, 2, 3} := by decide
      rw [hr4]
      simp only [sum_insert, mem_insert, mem_singleton, Nat.reduceEqDiff, OfNat.zero_ne_ofNat,
        or_self, not_false_eq_true, sum_singleton]
      have h1p_nn : 0 ≤ 1 - p := by linarith
      have h0nn :
          0 ≤ p ^ 0 * (1 - p) ^ (3 - 0) * ∑ S ∈ (univ : Finset (Fin 3)).powersetCard 0,
            𝔼 x : BitString 3, |projectionAverage (fun y ↦ signVal (f' y))
              (fun k ↦ decide (k ∈ S)) x| :=
        mul_nonneg (by positivity) (sum_nonneg fun S _ ↦ hpt_nn _)
      have ht1 : p * (1 - p) ^ 2 * (1 / 2) ≤
          p ^ 1 * (1 - p) ^ (3 - 1) * ∑ S ∈ (univ : Finset (Fin 3)).powersetCard 1,
            𝔼 x : BitString 3, |projectionAverage (fun y ↦ signVal (f' y))
              (fun k ↦ decide (k ∈ S)) x| := by
        simpa using mul_le_mul_of_nonneg_left hmask1 (by positivity : 0 ≤ p * (1 - p) ^ 2)
      have ht2 : p ^ 2 * (1 - p) * 1 ≤
          p ^ 2 * (1 - p) ^ (3 - 2) * ∑ S ∈ (univ : Finset (Fin 3)).powersetCard 2,
            𝔼 x : BitString 3, |projectionAverage (fun y ↦ signVal (f' y))
              (fun k ↦ decide (k ∈ S)) x| := by
        simpa using mul_le_mul_of_nonneg_left hmask2 (by positivity : 0 ≤ p ^ 2 * (1 - p))
      rw [hmask3]
      norm_num at h0nn ht1 ht2 ⊢
      linarith
    have hstrict : p ^ 2 < (1 / 2) * p * (1 - p) ^ 2 + p ^ 2 * (1 - p) + p ^ 3 := by
      have : (1 / 2) * p * (1 - p) ^ 2 + p ^ 2 * (1 - p) + p ^ 3 - p ^ 2 =
          (1 / 2) * p * (1 - p) ^ 2 := by ring
      have hpos : 0 < (1 / 2) * p * (1 - p) ^ 2 := by
        have : 0 < 1 - p := by linarith
        positivity
      linarith
    linarith

/-- **Sharp repair of Lemma `lem:three-case-reduction` (`main.tex:749-755`)**: for every unbiased
`f : BooleanFunction 3`, either `f` is a 2-XOR function (`IsTwoXorThree f`, where
`Φ_p[f] = p^2`), or there exists a coordinate sign-flip `f'(x) = f(x + a)` (preserving `Φ_p`)
whose canonical optimal decoder `g⋆` satisfies both (i) and (ii). -/
theorem three_case_reduction_repaired {f : BooleanFunction 3} (hf_unb : IsUnbiased f) :
    IsTwoXorThree f ∨
      ∃ a : BitString 3,
        let f' : BooleanFunction 3 := fun x ↦ f (x + a)
        let g := canonicalOptimalDecoder f'
        IsOptimalDecoder f' g ∧
        (∀ (i : Fin 3) (x : BitString 3), g (fun k ↦ decide (k = i)) x = signVal (x i)) ∧
        (∀ (i j : Fin 3), i ≠ j → ∀ x : BitString 3, x i = x j →
          g (fun k ↦ decide (k = i ∨ k = j)) x = (signVal (x i) + signVal (x j)) / 2) := by
  obtain ⟨a, hfc⟩ := exists_comp_add_fourierCoeff_singleton_nonneg f
  let f' : BooleanFunction 3 := fun x ↦ f (x + a)
  have hf'_unb : IsUnbiased f' := (isUnbiased_comp_add f a).2 hf_unb
  let g := canonicalOptimalDecoder f'
  have hg_opt := canonicalOptimalDecoder_isOptimal f'
  have hg_sing : ∀ (i : Fin 3) (x : BitString 3), g (fun k ↦ decide (k = i)) x = signVal (x i) :=
    canonicalOptimalDecoder_singleton hf'_unb hfc
  by_cases hpair : ∀ (i j : Fin 3), i ≠ j → ∀ x : BitString 3, x i = x j →
      g (fun k ↦ decide (k = i ∨ k = j)) x = (signVal (x i) + signVal (x j)) / 2
  · exact Or.inr ⟨a, hg_opt, hg_sing, hpair⟩
  · -- If property (ii) fails for `f'`, then `f'` must be `± x_i x_j`, hence so is `f`.
    left
    push Not at hpair
    obtain ⟨i, j, hij, x₀, hx0_eq, hx0_ne⟩ := hpair
    -- Show `f'` is a 2-XOR on `{i, j}`, then translate back by `a`.
    have hf'_twoXor : IsTwoXorThree f' := by
      -- First show the failure forces `signVal (x₀ i) * proj < 0` on `s = {i, j}`.
      let s : BitString 3 := fun k ↦ decide (k = i ∨ k = j)
      have hproj_neg :
          signVal (x₀ i) * projectionAverage (fun y ↦ signVal (f' y)) s x₀ < 0 := by
        by_contra hnn; push Not at hnn
        exact hx0_ne (canonicalOptimalDecoder_pair_of_signVal_mul_proj_nonneg f' hij hx0_eq hnn)
      obtain ⟨e, he0, he1⟩ := exists_perm_fin3 hij
      let h' : BooleanFunction 3 := fun y ↦ f' (fun k ↦ y (e k))
      have hh'_unb : IsUnbiased h' := by
        have hcomp := Fintype.expect_comp_arrowCongr e.symm (fun z ↦ signVal (f' z))
        rw [isUnbiased_iff_expect_zero]
        simpa [h'] using hcomp.trans hf'_unb.expect_signVal_eq_zero
      have hh'_fc0 : 0 ≤ fourierCoeff (fun y ↦ signVal (h' y)) {0} := by
        have h1 : fourierCoeff (fun y ↦ signVal (h' y)) {0} =
            fourierCoeff (fun z ↦ signVal (f' z)) {i} := by
          simp only [fourierCoeff, chi_singleton, h']
          have hei : e i = 0 := by rw [← he0, Equiv.apply_symm_apply]
          have := Fintype.expect_comp_arrowCongr e.symm (fun z ↦ signVal (f' z) * signVal (z i))
          simpa [hei] using this
        rw [h1]; exact hfc i
      have hh'_fc1 : 0 ≤ fourierCoeff (fun y ↦ signVal (h' y)) {1} := by
        have h1 : fourierCoeff (fun y ↦ signVal (h' y)) {1} =
            fourierCoeff (fun z ↦ signVal (f' z)) {j} := by
          simp only [fourierCoeff, chi_singleton, h']
          have hej : e j = 1 := by rw [← he1, Equiv.apply_symm_apply]
          have := Fintype.expect_comp_arrowCongr e.symm (fun z ↦ signVal (f' z) * signVal (z j))
          simpa [hej] using this
        rw [h1]; exact hfc j
      have hh'_proj :
          signVal (x₀ i) *
            (signVal (h' (mk3 (x₀ i) (x₀ i) false)) +
              signVal (h' (mk3 (x₀ i) (x₀ i) true))) < 0 := by
        have hs' : (fun k : Fin 3 ↦ s (e.symm k)) = mk3 true true false := by
          funext k; fin_cases k
          · simp [s, he0, mk3_zero]
          · simp [s, he1, mk3_one]
          · have h2i : e.symm 2 ≠ i := fun h ↦ by
              have := e.symm.injective (h.trans he0.symm); exact absurd this (by decide)
            have h2j : e.symm 2 ≠ j := fun h ↦ by
              have := e.symm.injective (h.trans he1.symm); exact absurd this (by decide)
            simp [s, h2i, h2j, mk3_two]
        have hx0' : (fun k : Fin 3 ↦ x₀ (e.symm k)) = mk3 (x₀ i) (x₀ i) (x₀ (e.symm 2)) := by
          funext k; fin_cases k <;> simp [he0, he1, hx0_eq, mk3_zero, mk3_one, mk3_two]
        have hpr_eq :
            projectionAverage (fun z ↦ signVal (f' z)) s x₀ =
              projectionAverage (fun y ↦ signVal (h' y)) (mk3 true true false)
                (mk3 (x₀ i) (x₀ i) (x₀ (e.symm 2))) := by
          have h1 := projectionAverage_reindex e.symm (fun z ↦ signVal (f' z))
            (fun k ↦ s (e.symm k)) (fun k ↦ x₀ (e.symm k))
          simp only [Equiv.symm_symm, Equiv.symm_apply_apply] at h1
          rw [← hs', ← hx0']
          exact h1.symm
        rw [hpr_eq, projectionAverage, expect_bitString3] at hproj_neg
        have hres (d1 d2 d3 : Bool) :
            resample (mk3 true true false) (mk3 d1 d2 d3) (mk3 (x₀ i) (x₀ i) (x₀ (e.symm 2))) =
              mk3 (x₀ i) (x₀ i) d3 := by
          funext k; fin_cases k <;> rfl
        simp only [hres] at hproj_neg
        linarith
      -- Now solve the 8-value system for `h'` (lines 768-773 of `main.tex`).
      have hu := hh'_unb.expect_signVal_eq_zero
      rw [expect_bitString3] at hu
      simp only [fourierCoeff, chi_singleton, expect_bitString3, mk3_zero, mk3_one,
        signVal_false, signVal_true] at hh'_fc0 hh'_fc1
      set v000 := h' (mk3 false false false)
      set v001 := h' (mk3 false false true)
      set v010 := h' (mk3 false true false)
      set v011 := h' (mk3 false true true)
      set v100 := h' (mk3 true false false)
      set v101 := h' (mk3 true false true)
      set v110 := h' (mk3 true true false)
      set v111 := h' (mk3 true true true)
      have hsum0 :
          signVal v000 + signVal v001 + signVal v010 + signVal v011 +
            signVal v100 + signVal v101 + signVal v110 + signVal v111 = 0 := by linarith
      have hfc0' :
          0 ≤ signVal v000 + signVal v001 + signVal v010 + signVal v011 -
            signVal v100 - signVal v101 - signVal v110 - signVal v111 := by linarith
      have hfc1' :
          0 ≤ signVal v000 + signVal v001 - signVal v010 - signVal v011 +
            signVal v100 + signVal v101 - signVal v110 - signVal v111 := by linarith
      have hmk (b0 : Bool)
          (h000 : v000 = b0) (h001 : v001 = b0)
          (h010 : v010 = !b0) (h011 : v011 = !b0)
          (h100 : v100 = !b0) (h101 : v101 = !b0)
          (h110 : v110 = b0) (h111 : v111 = b0) :
          IsTwoXorThree f' := by
        refine ⟨i, j, b0, hij, funext fun z ↦ ?_⟩
        have hz : f' z = h' (fun k ↦ z (e.symm k)) := by
          simp only [h']; congr 1; funext k; simp
        rw [hz]
        have hvec : (fun k ↦ z (e.symm k)) = mk3 (z i) (z j) (z (e.symm 2)) := by
          funext k; fin_cases k <;> simp [he0, he1, mk3_zero, mk3_one, mk3_two]
        rw [hvec]
        cases hzi : z i <;> cases hzj : z j <;> cases hz2 : z (e.symm 2)
        · exact h000.trans (by cases b0 <;> rfl)
        · exact h001.trans (by cases b0 <;> rfl)
        · exact h010.trans (by cases b0 <;> rfl)
        · exact h011.trans (by cases b0 <;> rfl)
        · exact h100.trans (by cases b0 <;> rfl)
        · exact h101.trans (by cases b0 <;> rfl)
        · exact h110.trans (by cases b0 <;> rfl)
        · exact h111.trans (by cases b0 <;> rfl)
      cases hx : x₀ i
      · rw [hx, signVal_false, one_mul] at hh'_proj
        have hv000 : v000 = true := by
          cases h1 : v000 <;> cases h2 : v001 <;>
            simp [v000, v001, h1, h2] at hh'_proj ⊢; norm_num at hh'_proj
        have hv001 : v001 = true := by
          cases h1 : v000 <;> cases h2 : v001 <;>
            simp [v000, v001, h1, h2] at hh'_proj ⊢; norm_num at hh'_proj
        have hv010 : v010 = false := by
          have : 0 ≤ signVal v000 + signVal v001 + signVal v010 + signVal v011 := by linarith
          cases h1 : v010 <;> cases h2 : v011 <;>
            simp [hv000, hv001, h1, h2] at this ⊢ <;> norm_num at this
        have hv011 : v011 = false := by
          have : 0 ≤ signVal v000 + signVal v001 + signVal v010 + signVal v011 := by linarith
          cases h1 : v010 <;> cases h2 : v011 <;>
            simp [hv000, hv001, h1, h2] at this ⊢ <;> norm_num at this
        have hv100 : v100 = false := by
          have : 0 ≤ signVal v000 + signVal v001 + signVal v100 + signVal v101 := by linarith
          cases h1 : v100 <;> cases h2 : v101 <;>
            simp [hv000, hv001, h1, h2] at this ⊢ <;> norm_num at this
        have hv101 : v101 = false := by
          have : 0 ≤ signVal v000 + signVal v001 + signVal v100 + signVal v101 := by linarith
          cases h1 : v100 <;> cases h2 : v101 <;>
            simp [hv000, hv001, h1, h2] at this ⊢ <;> norm_num at this
        have hv110 : v110 = true := by
          cases h1 : v110 <;> cases h2 : v111 <;>
            simp [hv000, hv001, hv010, hv011, hv100, hv101, h1, h2] at hsum0 ⊢;
            norm_num at hsum0
        have hv111 : v111 = true := by
          cases h1 : v110 <;> cases h2 : v111 <;>
            simp [hv000, hv001, hv010, hv011, hv100, hv101, h1, h2] at hsum0 ⊢;
            norm_num at hsum0
        exact hmk true hv000 hv001 hv010 hv011 hv100 hv101 hv110 hv111
      · rw [hx, signVal_true, neg_one_mul, neg_lt_zero] at hh'_proj
        have hv110 : v110 = false := by
          cases h1 : v110 <;> cases h2 : v111 <;>
            simp [v110, v111, h1, h2] at hh'_proj ⊢; norm_num at hh'_proj
        have hv111 : v111 = false := by
          cases h1 : v110 <;> cases h2 : v111 <;>
            simp [v110, v111, h1, h2] at hh'_proj ⊢; norm_num at hh'_proj
        have hv100 : v100 = true := by
          have : signVal v100 + signVal v101 + signVal v110 + signVal v111 ≤ 0 := by linarith
          cases h1 : v100 <;> cases h2 : v101 <;>
            simp [hv110, hv111, h1, h2] at this ⊢ <;> norm_num at this
        have hv101 : v101 = true := by
          have : signVal v100 + signVal v101 + signVal v110 + signVal v111 ≤ 0 := by linarith
          cases h1 : v100 <;> cases h2 : v101 <;>
            simp [hv110, hv111, h1, h2] at this ⊢ <;> norm_num at this
        have hv010 : v010 = true := by
          have : signVal v010 + signVal v011 + signVal v110 + signVal v111 ≤ 0 := by linarith
          cases h1 : v010 <;> cases h2 : v011 <;>
            simp [hv110, hv111, h1, h2] at this ⊢ <;> norm_num at this
        have hv011 : v011 = true := by
          have : signVal v010 + signVal v011 + signVal v110 + signVal v111 ≤ 0 := by linarith
          cases h1 : v010 <;> cases h2 : v011 <;>
            simp [hv110, hv111, h1, h2] at this ⊢ <;> norm_num at this
        have hv000 : v000 = false := by
          cases h1 : v000 <;> cases h2 : v001 <;>
            simp [hv010, hv011, hv100, hv101, hv110, hv111, h1, h2] at hsum0 ⊢;
            norm_num at hsum0
        have hv001 : v001 = false := by
          cases h1 : v000 <;> cases h2 : v001 <;>
            simp [hv010, hv011, hv100, hv101, hv110, hv111, h1, h2] at hsum0 ⊢;
            norm_num at hsum0
        exact hmk false hv000 hv001 hv010 hv011 hv100 hv101 hv110 hv111
    -- Translate `IsTwoXorThree f'` back to `IsTwoXorThree f`.
    obtain ⟨i', j', b', hij', hfeq⟩ := hf'_twoXor
    refine ⟨i', j', b' ^^ (a i' ^^ a j'), hij', funext fun x ↦ ?_⟩
    have hx := congrFun hfeq (x + a)
    have hxa : x + a + a = x := by
      funext k; change ((x k ^^ a k) ^^ a k) = x k; cases x k <;> cases a k <;> rfl
    dsimp only [f'] at hx
    rw [hxa] at hx
    rw [hx]
    change (b' ^^ ((x i' ^^ a i') ^^ (x j' ^^ a j'))) =
      ((b' ^^ (a i' ^^ a j')) ^^ (x i' ^^ x j'))
    cases b' <;> cases a i' <;> cases a j' <;> cases x i' <;> cases x j' <;> rfl

/-- **Theorem `thm:n3` (2) (`main.tex:325, 327`)**: for every unbiased `f : BooleanFunction 3` and
`p ∈ (0, 1 / 2)`, `Φ_p[f] ≤ Φ_p[Maj_3]`, strictly unless `f` is `Maj_3` up to sign flips. -/
theorem erasureCorrelation_le_majority_three {f : BooleanFunction 3} (hf_unb : IsUnbiased f)
    {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    erasureCorrelation p f ≤ erasureCorrelation p (majority 3) ∧
      (¬ IsMajorityUpToSignFlips f →
        erasureCorrelation p f < erasureCorrelation p (majority 3)) := by
  have hp1 : p ≤ 1 := by linarith
  have h1p : 0 < 1 - p := by linarith
  rcases three_case_reduction_repaired hf_unb with h2xor | ⟨a, hg_opt, hg_sing, hg_pair⟩
  · have hstrict : erasureCorrelation p f < erasureCorrelation p (majority 3) := by
      rw [erasureCorrelation_of_isTwoXorThree p h2xor, erasureCorrelation_majority_three]
      have : 3 / 2 * p * (1 - p) + p ^ 3 - p ^ 2 = p * (1 - p) * (3 - 2 * p) / 2 := by ring
      have hpos : 0 < p * (1 - p) * (3 - 2 * p) / 2 := by
        have : 0 < 3 - 2 * p := by linarith
        positivity
      linarith
    exact ⟨hstrict.le, fun _ ↦ hstrict⟩
  · let f' : BooleanFunction 3 := fun x ↦ f (x + a)
    let g := canonicalOptimalDecoder f'
    have hphi_eq : erasureCorrelation p f' = erasureCorrelation p f :=
      erasureCorrelation_comp_add p f a
    have hunb' : IsUnbiased f' := (isUnbiased_comp_add f a).2 hf_unb
    rw [← hphi_eq]
    -- Compare `Φ_p[Maj_3] - Φ_p[f']` level by level, noting `k = 0` and `k = 3` cancel!
    have hdiff_ge :
        p * (1 - p) ^ 2 * ∑ S ∈ (univ : Finset (Fin 3)).powersetCard 1, erasureSubsetGap f' g S +
        p ^ 2 * (1 - p) * ∑ S ∈ (univ : Finset (Fin 3)).powersetCard 2, erasureSubsetGap f' g S ≤
          erasureCorrelation p (majority 3) - erasureCorrelation p f' := by
      rw [erasureCorrelation_eq_bernoulliAverage, erasureCorrelation_eq_bernoulliAverage,
        ← bernoulliAverage_sub]
      have hpt_eq :
          (fun s : BitString 3 ↦
            (𝔼 x, |projectionAverage (fun y ↦ signVal (majority 3 y)) s x|) -
              (𝔼 x, |projectionAverage (fun y ↦ signVal (f' y)) s x|)) =
          fun s ↦
            (fun S : Finset (Fin 3) ↦
              (𝔼 x, |projectionAverage (fun y ↦ signVal (majority 3 y))
                  (fun k ↦ decide (k ∈ S)) x|) -
                (𝔼 x, |projectionAverage (fun y ↦ signVal (f' y)) (fun k ↦ decide (k ∈ S)) x|))
              (univ.filter fun i ↦ s i = true) := by
        funext s; dsimp only; rw [mask_eq_decide_mem_filter]
      have hrew := bernoulliAverage_eq_sum_powersetCard (ι := Fin 3) p
        (fun S : Finset (Fin 3) ↦
          (𝔼 x, |projectionAverage (fun y ↦ signVal (majority 3 y))
              (fun k ↦ decide (k ∈ S)) x|) -
            (𝔼 x, |projectionAverage (fun y ↦ signVal (f' y)) (fun k ↦ decide (k ∈ S)) x|))
      rw [hpt_eq, hrew, Fintype.card_fin]
      have hr4 : range 4 = {0, 1, 2, 3} := by decide
      rw [hr4]
      simp only [sum_insert, mem_insert, mem_singleton, Nat.reduceEqDiff, OfNat.zero_ne_ofNat,
        or_self, not_false_eq_true, sum_singleton]
      have hk0 :
          ∑ S ∈ (univ : Finset (Fin 3)).powersetCard 0,
            ((𝔼 x, |projectionAverage (fun y ↦ signVal (majority 3 y))
                (fun k ↦ decide (k ∈ S)) x|) -
              (𝔼 x, |projectionAverage (fun y ↦ signVal (f' y))
                (fun k ↦ decide (k ∈ S)) x|)) = 0 := by
        rw [powersetCard_zero, sum_singleton]
        have hf0 : (fun k : Fin 3 ↦ decide (k ∈ (∅ : Finset (Fin 3)))) = fun _ ↦ false := by
          funext k; simp
        rw [hf0]
        have hM (x : BitString 3) :
            projectionAverage (fun y ↦ signVal (majority 3 y)) (fun _ ↦ false) x = 0 := by
          simpa [projectionAverage, resample_false] using
            (isUnbiased_majority (n := 3) ⟨1, rfl⟩).expect_signVal_eq_zero
        have hF (x : BitString 3) :
            projectionAverage (fun y ↦ signVal (f' y)) (fun _ ↦ false) x = 0 := by
          simpa [projectionAverage, resample_false] using hunb'.expect_signVal_eq_zero
        simp [hM, hF]
      have hk3 :
          ∑ S ∈ (univ : Finset (Fin 3)).powersetCard 3,
            ((𝔼 x, |projectionAverage (fun y ↦ signVal (majority 3 y))
                (fun k ↦ decide (k ∈ S)) x|) -
              (𝔼 x, |projectionAverage (fun y ↦ signVal (f' y))
                (fun k ↦ decide (k ∈ S)) x|)) = 0 := by
        have hpc3 : (univ : Finset (Fin 3)).powersetCard 3 = {univ} := by
          ext S; simp only [mem_powersetCard, subset_univ, true_and, mem_singleton]
          exact ⟨fun h ↦ eq_univ_of_card S (by simpa using h), fun h ↦ by simp [h]⟩
        rw [hpc3, sum_singleton]
        have htr : (fun k : Fin 3 ↦ decide (k ∈ (univ : Finset (Fin 3)))) = fun _ ↦ true := by
          funext k; simp
        rw [htr]
        have hM (x : BitString 3) :
            |projectionAverage (fun y ↦ signVal (majority 3 y)) (fun _ ↦ true) x| = 1 := by
          simp [projectionAverage, resample_true]
        have hF (x : BitString 3) :
            |projectionAverage (fun y ↦ signVal (f' y)) (fun _ ↦ true) x| = 1 := by
          simp [projectionAverage, resample_true]
        simp [hM, hF]
      have hS_le (S : Finset (Fin 3)) :
          erasureSubsetGap f' g S ≤
            (𝔼 x, |projectionAverage (fun y ↦ signVal (majority 3 y))
                (fun k ↦ decide (k ∈ S)) x|) -
              (𝔼 x, |projectionAverage (fun y ↦ signVal (f' y))
                (fun k ↦ decide (k ∈ S)) x|) := by
        let s : BitString 3 := fun k ↦ decide (k ∈ S)
        have h1 : 𝔼 x, signVal (majority 3 x) * g s x ≤
            𝔼 x, |projectionAverage (fun y ↦ signVal (majority 3 y)) s x| := by
          rw [expect_mul_eq_expect_projectionAverage_mul _ g hg_opt.depends_on s]
          refine expect_le_expect fun x _ ↦ ?_
          calc projectionAverage (fun y ↦ signVal (majority 3 y)) s x * g s x
              ≤ |projectionAverage (fun y ↦ signVal (majority 3 y)) s x * g s x| := le_abs_self _
            _ = |projectionAverage (fun y ↦ signVal (majority 3 y)) s x| * |g s x| := abs_mul _ _
            _ ≤ |projectionAverage (fun y ↦ signVal (majority 3 y)) s x| * 1 :=
                mul_le_mul_of_nonneg_left (hg_opt.abs_le_one s x) (abs_nonneg _)
            _ = |projectionAverage (fun y ↦ signVal (majority 3 y)) s x| := mul_one _
        have h2 : 𝔼 x, signVal (f' x) * g s x =
            𝔼 x, |projectionAverage (fun y ↦ signVal (f' y)) s x| := by
          rw [expect_mul_eq_expect_projectionAverage_mul _ g hg_opt.depends_on s]
          exact expect_congr rfl fun x _ ↦ by rw [mul_comm, hg_opt.mul_projectionAverage_eq_abs s x]
        have hsub : erasureSubsetGap f' g S =
            (𝔼 x, signVal (majority 3 x) * g s x) - (𝔼 x, signVal (f' x) * g s x) := by
          rw [erasureSubsetGap_eq_expect, ← expect_sub_distrib]
          exact expect_congr rfl fun x _ ↦ by ring
        linarith
      rw [hk0, hk3, mul_zero, mul_zero, zero_add, add_zero]
      have h1 := mul_le_mul_of_nonneg_left
        (sum_le_sum fun S (_ : S ∈ (univ : Finset (Fin 3)).powersetCard 1) ↦ hS_le S)
        (by positivity : 0 ≤ p * (1 - p) ^ 2)
      have h2 := mul_le_mul_of_nonneg_left
        (sum_le_sum fun S (_ : S ∈ (univ : Finset (Fin 3)).powersetCard 2) ↦ hS_le S)
        (by positivity : 0 ≤ p ^ 2 * (1 - p))
      norm_num at h1 h2 ⊢
      linarith
    have hk1 := gap_level_one_ge (n := 3) ⟨1, rfl⟩ f' (erasureSubsetGap f' g) one_pos fun i ↦ by
      have hmask : (fun k : Fin 3 ↦ decide (k ∈ ({i} : Finset (Fin 3)))) =
          fun k ↦ decide (k = i) := by funext k; simp
      rw [erasureSubsetGap_eq_expect, hmask, one_mul]
      refine expect_congr rfl fun x _ ↦ by dsimp only [g, f']; rw [hg_sing i x, mul_comm]
    have hk2 := gap_level_two_ge (n := 3) ⟨1, rfl⟩ f' (erasureSubsetGap f' g) one_pos fun i j hij ↦
      erasureSubsetGap_pair_ge f' g hg_opt.abs_le_one hij (hg_pair i j hij)
    have hlb :
        disagreementProb f' * p * (1 - p) * (2 - 4 * p) ≤
          erasureCorrelation p (majority 3) - erasureCorrelation p f' := by
      have h1 := mul_le_mul_of_nonneg_left hk1 (by positivity : 0 ≤ p * (1 - p) ^ 2)
      have h2 := mul_le_mul_of_nonneg_left hk2 (by positivity : 0 ≤ p ^ 2 * (1 - p))
      linarith
    have hfac_pos : 0 < p * (1 - p) * (2 - 4 * p) := by
      have : 0 < 2 - 4 * p := by linarith
      positivity
    refine ⟨?_, fun hnot ↦ ?_⟩
    · have hmu_nn := disagreementProb_nonneg f'
      have hnn : 0 ≤ disagreementProb f' * p * (1 - p) * (2 - 4 * p) := by
        have : disagreementProb f' * p * (1 - p) * (2 - 4 * p) =
            disagreementProb f' * (p * (1 - p) * (2 - 4 * p)) := by ring
        rw [this]
        exact mul_nonneg hmu_nn hfac_pos.le
      linarith
    · have hne : f' ≠ majority 3 := fun heq ↦
        hnot ((isMajorityUpToSignFlips_comp_add f a).1 ⟨0, by simpa [f'] using heq⟩)
      have hmu_pos : 0 < disagreementProb f' := (disagreementProb_pos_iff f').2 hne
      have hpos : 0 < disagreementProb f' * p * (1 - p) * (2 - 4 * p) := by
        have : disagreementProb f' * p * (1 - p) * (2 - 4 * p) =
            disagreementProb f' * (p * (1 - p) * (2 - 4 * p)) := by ring
        rw [this]
        exact mul_pos hmu_pos hfac_pos
      linarith

/-- **Theorem `thm:n3` (`main.tex:320-328`)**: combined statement for `n = 3`. -/
theorem theorem_n3 :
    (∀ (f : BooleanFunction 3), IsUnbiased f → IsPTF 1 f → ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      noiseStability ρ (fun x ↦ signVal (majority 3 x)) ≤
        noiseStability ρ (fun x ↦ signVal (f x)) ∧
      (¬ IsMajorityUpToSignFlips f →
        noiseStability ρ (fun x ↦ signVal (majority 3 x)) <
          noiseStability ρ (fun x ↦ signVal (f x)))) ∧
    (∀ (f : BooleanFunction 3), IsUnbiased f → ∀ p : ℝ, 0 < p → p < 1 / 2 →
      erasureCorrelation p f ≤ erasureCorrelation p (majority 3) ∧
      (¬ IsMajorityUpToSignFlips f →
        erasureCorrelation p f < erasureCorrelation p (majority 3))) :=
  ⟨fun _ h1 h2 _ h3 h4 ↦ noiseStability_majority_three_le_of_isPTF h1 h2 h3 h4,
   fun _ h1 _ h2 h3 ↦ erasureCorrelation_le_majority_three h1 h2 h3⟩

/-! ### Part 3: Background Positive Theorems (`thm:gopi-positive`, `thm:ix-positive`) -/

private theorem noiseStability_one_signVal {n : ℕ} (f : BooleanFunction n) :
    noiseStability 1 (fun x ↦ signVal (f x)) = 1 := by
  rw [noiseStability_one]
  have hpt (x : BitString n) : signVal (f x) ^ 2 = 1 := by cases f x <;> norm_num
  simp [hpt]

private theorem noiseStability_majority_one_le (f : BooleanFunction 1) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    noiseStability ρ (fun x ↦ signVal (majority 1 x)) ≤
      noiseStability ρ (fun x ↦ signVal (f x)) := by
  have hmaj : (fun x : BitString 1 ↦ signVal (majority 1 x)) = chi ℝ {0} := by
    funext x
    have hm : majority 1 x = x 0 := by
      rw [majority, threshold_apply, weight_eq_sum_toNat, Fin.sum_univ_one]
      cases x 0 <;> decide
    simp [hm, chi_singleton]
  have hmaj_stab : noiseStability ρ (fun x ↦ signVal (majority 1 x)) = ρ := by
    rw [hmaj, noiseStability, expect_mul_noiseOp_eq_sum]
    rw [sum_eq_single ({0} : Finset (Fin 1))]
    · simp [fourierCoeff_chi]
    · intro S _ hS; simp [fourierCoeff_chi, hS.symm]
    · intro h; exact absurd (mem_univ _) h
  rw [hmaj_stab, noiseStability_eq_sum]
  have huniv : (univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
    ext S
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 1) ∈ S
    · right; ext i; fin_cases i; simp [h0]
    · left; ext i; fin_cases i; simp [h0]
  have hsum_sq :
      fourierCoeff (fun x ↦ signVal (f x)) ∅ ^ 2 +
        fourierCoeff (fun x ↦ signVal (f x)) {0} ^ 2 = 1 := by
    have h := sum_fourierCoeff_sq_signVal f
    rw [huniv, sum_pair (by decide : (∅ : Finset (Fin 1)) ≠ {0})] at h
    exact h
  rw [huniv, sum_pair (by decide : (∅ : Finset (Fin 1)) ≠ {0})]
  simp only [card_empty, pow_zero, one_mul, card_singleton, pow_one]
  nlinarith [sq_nonneg (fourierCoeff (fun x ↦ signVal (f x)) ∅)]

/-- **Theorem `thm:gopi-positive` (Gopi 2013, `main.tex:265-267`)**: for every odd `n`, there exists
`ζ_n > 0` such that `Stab_ρ[f] ≥ Stab_ρ[Maj_n]` for all LTFs `f : BooleanFunction n` and all
`ρ ∈ [1 - ζ_n, 1]`. -/
theorem gopi_positive {n : ℕ} (hn : Odd n) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ ρ : ℝ, 1 - ζ ≤ ρ → ρ ≤ 1 →
      ∀ f : BooleanFunction n, IsPTF 1 f →
        noiseStability ρ (fun x ↦ signVal (majority n x)) ≤
          noiseStability ρ (fun x ↦ signVal (f x)) := by
  obtain ⟨h, rfl⟩ := hn
  rcases h with _ | _ | h
  · -- `n = 1`
    refine ⟨1 / 2, by norm_num, fun ρ hlo hhi f _ ↦
      noiseStability_majority_one_le f (by linarith) hhi⟩
  · -- `n = 3`
    refine ⟨1 / 2, by norm_num, fun ρ hlo hhi f hf ↦ ?_⟩
    rcases hhi.eq_or_lt with rfl | hlt
    · rw [noiseStability_one_signVal, noiseStability_one_signVal]
    · exact (noiseStability_majority_three_le_of_isUnate hf.isUnate (by linarith) hlt).1
  · -- `n = 2 * (h + 2) + 1 ≥ 5`
    have hn5 : 5 ≤ 2 * (h + 2) + 1 := by omega
    have hpos : 0 < gammaThreshold (2 * (h + 2) + 1) := by
      rw [gammaThreshold_val]
      have : (5 : ℝ) ≤ (2 * (h + 2) + 1 : ℕ) := by exact_mod_cast hn5
      have : (0 : ℝ) <
          (((2 * (h + 2) + 1 : ℕ) : ℝ) + 7) * (((2 * (h + 2) + 1 : ℕ) : ℝ) - 1) := by
        nlinarith
      positivity
    refine ⟨gammaThreshold (2 * (h + 2) + 1), hpos, fun ρ hlo hhi f hf ↦ ?_⟩
    rcases hhi.eq_or_lt with rfl | hlt
    · rw [noiseStability_one_signVal, noiseStability_one_signVal]
    · exact (main_example_stab ⟨h + 2, rfl⟩ hn5 hf.isUnate (by linarith) hlt).1

private theorem erasureCorrelation_le_majority_one {f : BooleanFunction 1} (hf : IsUnbiased f)
    (p : ℝ) : erasureCorrelation p f ≤ erasureCorrelation p (majority 1) := by
  have hmaj : majority 1 = fun x : BitString 1 ↦ x 0 := by
    funext x
    rw [majority, threshold_apply, weight_eq_sum_toNat, Fin.sum_univ_one]
    cases x 0 <;> decide
  have hsum : signVal (f (fun _ ↦ false)) + signVal (f (fun _ ↦ true)) = 0 := by
    have h1 : 𝔼 x : BitString 1, signVal (f x) = 0 := hf.expect_signVal_eq_zero
    rw [Fintype.expect_eq_sum_div_card] at h1
    have hcard : (Fintype.card (BitString 1) : ℝ) = 2 := by norm_num
    have hsum_eq : ∑ x : BitString 1, signVal (f x) =
        signVal (f (fun _ ↦ false)) + signVal (f (fun _ ↦ true)) := by
      let e : Bool ≃ BitString 1 :=
        { toFun := fun b _ ↦ b
          invFun := fun x ↦ x 0
          left_inv := fun _ ↦ rfl
          right_inv := fun x ↦ funext fun i ↦ by fin_cases i; rfl }
      rw [← Fintype.sum_equiv e (fun b ↦ signVal (f (e b))) (fun x ↦ signVal (f x)) fun _ ↦ rfl,
        Fintype.sum_bool]
      simp [e, add_comm]
    rw [hcard, hsum_eq] at h1
    linarith
  have hcases : f = majority 1 ∨ f = fun x ↦ !majority 1 x := by
    cases hf0 : f (fun _ ↦ false) <;> cases hf1 : f (fun _ ↦ true)
    · rw [hf0, hf1] at hsum; norm_num at hsum
    · left; funext x; rw [hmaj]
      have hx : x = fun _ ↦ x 0 := funext fun i ↦ by fin_cases i; rfl
      rw [hx]; cases hx0 : x 0
      · exact hf0
      · exact hf1
    · right; funext x; rw [hmaj]
      have hx : x = fun _ ↦ x 0 := funext fun i ↦ by fin_cases i; rfl
      rw [hx]; cases hx0 : x 0
      · exact hf0
      · exact hf1
    · rw [hf0, hf1] at hsum; norm_num at hsum
  rcases hcases with rfl | rfl
  · exact le_rfl
  · rw [erasureCorrelation_not]

/-- **Theorem `thm:ix-positive` (Ivanisvili–Xie 2025, `main.tex:285-287`)**: for every odd `n`,
there exists `γ_n > 0` such that `Φ_p[f] ≤ Φ_p[Maj_n]` for all unbiased `f : BooleanFunction n`
and all `p ∈ [0, γ_n]`. -/
theorem ivanisvili_xie_positive {n : ℕ} (hn : Odd n) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ f : BooleanFunction n, IsUnbiased f →
      ∀ p : ℝ, 0 ≤ p → p ≤ γ →
        erasureCorrelation p f ≤ erasureCorrelation p (majority n) := by
  obtain ⟨h, rfl⟩ := hn
  rcases h with _ | _ | h
  · -- `n = 1`: every unbiased function is `majority 1` up to sign flip.
    exact ⟨1 / 4, by norm_num, fun f hf p _ _ ↦ erasureCorrelation_le_majority_one hf p⟩
  · -- `n = 3`
    refine ⟨1 / 4, by norm_num, fun f hf p hp0 hp1 ↦ ?_⟩
    rcases hp0.eq_or_lt with rfl | hpos
    · rw [erasureCorrelation_zero_of_isUnbiased hf,
        erasureCorrelation_zero_of_isUnbiased (isUnbiased_majority ⟨1, rfl⟩)]
    · exact (erasureCorrelation_le_majority_three hf hpos (by linarith)).1
  · -- `n = 2 * (h + 2) + 1 ≥ 5`
    have hn5 : 5 ≤ 2 * (h + 2) + 1 := by omega
    have hpos : 0 < gammaPrimeThreshold (2 * (h + 2) + 1) / 2 := by
      rw [gammaPrimeThreshold_val]
      have : (5 : ℝ) ≤ (2 * (h + 2) + 1 : ℕ) := by exact_mod_cast hn5
      have : (0 : ℝ) <
          (((2 * (h + 2) + 1 : ℕ) : ℝ) + 2) * (((2 * (h + 2) + 1 : ℕ) : ℝ) - 1) := by
        nlinarith
      positivity
    refine ⟨gammaPrimeThreshold (2 * (h + 2) + 1) / 2, hpos, fun f hf p hp0 hp1 ↦ ?_⟩
    rcases hp0.eq_or_lt with rfl | hlt
    · rw [erasureCorrelation_zero_of_isUnbiased hf,
        erasureCorrelation_zero_of_isUnbiased (isUnbiased_majority ⟨h + 2, rfl⟩)]
    · exact (main_example_erasure_general ⟨h + 2, rfl⟩ hn5 hf hlt (by linarith)).1

/-! ### Part 4: Concrete Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `main_counterexample` at `n = 5`: `gopiCounterexample 5` is an
unbiased LTF strictly beating `majority 5` at `ρ = 1 / 10` and `p = 9 / 20`. -/
theorem witness_main_counterexample_five :
    IsUnbiased (gopiCounterexample 5) ∧
    IsPTF 1 (gopiCounterexample 5) ∧
    noiseStability (1 / 10) (fun x ↦ signVal (gopiCounterexample 5 x)) <
      noiseStability (1 / 10) (fun x ↦ signVal (majority 5 x)) ∧
    erasureCorrelation (9 / 20) (majority 5) <
      erasureCorrelation (9 / 20) (gopiCounterexample 5) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := main_counterexample (n := 5) ⟨2, rfl⟩ (by decide : 5 ≤ 5)
  exact ⟨h1, h2, h3 (1 / 10) (by norm_num) (by rw [epsThreshold_val]; norm_num),
    h4 (9 / 20) (by rw [epsThreshold_val]; norm_num) (by norm_num)⟩

/-- Non-vacuity witness for `main_example` (i)–(ii) at `n = 5`: the dictator `x ↦ x 0` is an
unbiased unate LTF that is not `majority 5` up to sign flips, so strict inequalities hold. -/
theorem witness_main_example_dictator_five :
    let d : BooleanFunction 5 := fun x ↦ x 0
    IsUnate d ∧ IsUnbiased d ∧ ¬ IsMajorityUpToSignFlips d ∧
    noiseStability (11 / 12) (fun x ↦ signVal (majority 5 x)) <
      noiseStability (11 / 12) (fun x ↦ signVal (d x)) ∧
    erasureCorrelation (1 / 24) d < erasureCorrelation (1 / 24) (majority 5) := by
  intro d
  have hmono : Monotone d := fun _ _ hxy ↦ hxy 0
  have hunate : IsUnate d := hmono.isUnate
  have hunb : IsUnbiased d := isUnbiased_of_selfDual fun _ ↦ rfl
  have hnot : ¬ IsMajorityUpToSignFlips d := by
    rintro ⟨a, ha⟩
    -- Evaluate at `a` (where `a + a = 0` has weight 0) and at `a` with bit 0 flipped (weight 1):
    -- `majority 5` gives `false` at both, while `d` differs at them!
    have h1 := congrFun ha a
    have h2 := congrFun ha (Function.update a 0 (!a 0))
    have haa : a + a = 0 := funext fun i ↦ by change (a i ^^ a i) = false; cases a i <;> rfl
    have hupd : Function.update a 0 (!a 0) + a = fun i ↦ decide (i = 0) := by
      funext i
      by_cases hi : i = 0
      · subst hi; simp only [decide_true]; change (!a 0 ^^ a 0) = true; cases a 0 <;> rfl
      · simp only [hi, decide_false]
        change (Function.update a 0 (!a 0) i ^^ a i) = false
        simp only [Function.update_of_ne hi]; cases a i <;> rfl
    have hm1 : majority 5 (a + a) = false := by
      rw [haa]; decide
    have hm2 : majority 5 (Function.update a 0 (!a 0) + a) = false := by
      rw [hupd]; decide
    dsimp only [d] at h1 h2
    rw [hm1] at h1
    rw [hm2, Function.update_self] at h2
    cases h : a 0 <;> simp [h] at h1 h2
  have hstab := (main_example_stab (n := 5) ⟨2, rfl⟩ (by decide : 5 ≤ 5) hunate (ρ := 11 / 12)
    (by rw [gammaThreshold_val]; norm_num) (by norm_num)).2 hnot
  have heras := (main_example_erasure_unate (n := 5) ⟨2, rfl⟩ (by decide : 5 ≤ 5) hunate hunb
    (p := 1 / 24) (by norm_num) (by rw [gammaThreshold_val]; norm_num)).2 hnot
  exact ⟨hunate, hunb, hnot, hstab, heras⟩

/-- Non-vacuity witness for `theorem_n3`: the 2-XOR function `x ↦ x 0 ^^ x 1` on `BitString 3`
is unbiased, non-unate, and strictly below `majority 3` under `Φ_{1/4}`. -/
theorem witness_n3_twoXor :
    let f : BooleanFunction 3 := fun x ↦ x 0 ^^ x 1
    IsUnbiased f ∧ ¬ IsUnate f ∧ ¬ IsMajorityUpToSignFlips f ∧
    erasureCorrelation (1 / 4) f < erasureCorrelation (1 / 4) (majority 3) := by
  intro f
  have hunb : IsUnbiased f := (three_case_reduction_counterexample (p := 1 / 4)
    (by norm_num) (by norm_num)).1
  have hnot_unate : ¬ IsUnate f := by
    intro hu
    rcases hu 0 with hinc | hdec
    · have := hinc (mk3 false true false)
      simp only [f, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        mk3_one, Bool.false_xor, Bool.true_xor, Bool.not_true] at this
      exact absurd this (by decide)
    · have := hdec (mk3 false false false)
      simp only [f, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        mk3_one, Bool.false_xor, Bool.true_xor, Bool.not_false] at this
      exact absurd this (by decide)
  have hnot_maj : ¬ IsMajorityUpToSignFlips f := by
    rintro ⟨a, ha⟩
    have hlt : erasureCorrelation (1 / 4) f < erasureCorrelation (1 / 4) (majority 3) := by
      rw [erasureCorrelation_twoXor01, erasureCorrelation_majority_three]; norm_num
    rw [ha, erasureCorrelation_comp_add] at hlt
    exact lt_irrefl _ hlt
  exact ⟨hunb, hnot_unate, hnot_maj,
    (erasureCorrelation_le_majority_three hunb (by norm_num) (by norm_num)).2 hnot_maj⟩

end Papers.arxiv_2604_06590
