module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Cristi, Matteo Russo, Jiechen Zhang,
   "Moment Ambiguity and the Limits of Robust Stochastic Optimization", arXiv:2609.31090 (v3),
   https://arxiv.org/abs/2609.31090v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31090.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Finite Vandermonde Nullspaces and Binary Separator Barycentric Weights

Finite Vandermonde moment-matching and tightness (`finite_binary_vandermonde`,
`finite_vandermonde_tightness`), support nodes (`binaryNode`), finite-`K` and limiting barycentric
weights (`finiteBinaryWeight`, `binaryWeight`, `tendsto_finiteBinaryWeight`), uniform all-moment
decay (`binaryDecayL`, `binaryDecayConst`, `abs_finiteBinaryWeight_le_decay`,
`abs_binaryWeight_le_decay`), and infinite signed moment annihilation
(`summable_binaryWeight_mul_pow`, `tsum_binaryWeight_mul_pow_eq_zero`).

## Source correspondence
* `sections/impossibility.tex` and `sections/proofs.tex` in
  `arXiv:2609.31090v3`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2609_31090
open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped Topology ENNReal

/-! ### Finite Binary Vandermonde Lemma and Tightness -/

private lemma sign_prod_sub_erase {m r : ℕ} (hr : r < m) {f : ℕ → ℝ} (hf : StrictMono f) :
    0 < (-1 : ℝ) ^ (m - 1 - r) * ∏ i ∈ (Finset.range m).erase r, (f r - f i) := by
  have hp : (Finset.range m).erase r = Finset.range r ∪ Finset.Ico (r + 1) m := by
    ext; simp [Finset.mem_Ico]; omega
  have hd : Disjoint (Finset.range r) (Finset.Ico (r + 1) m) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp at h1 h2; omega
  have h1 : 0 < ∏ i ∈ Finset.range r, (f r - f i) :=
    Finset.prod_pos fun _ hi ↦ sub_pos.mpr (hf (Finset.mem_range.mp hi))
  have h2 : 0 < ∏ i ∈ Finset.Ico (r + 1) m, (f i - f r) :=
    Finset.prod_pos fun _ hi ↦ sub_pos.mpr (hf (Finset.mem_Ico.mp hi).1)
  have hsq : (-1 : ℝ) ^ (m - 1 - r) * (-1 : ℝ) ^ (m - 1 - r) = 1 := by rw [← mul_pow]; norm_num
  rw [hp, Finset.prod_union hd, Finset.prod_congr rfl fun i (_ : i ∈ Finset.Ico (r + 1) m) ↦
      show f r - f i = (-1 : ℝ) * (f i - f r) by ring, Finset.prod_mul_distrib, Finset.prod_const,
    Nat.card_Ico, show m - (r + 1) = m - 1 - r by omega]
  exact (mul_pos h1 h2).trans_eq (by linear_combination -hsq *
    ((∏ i ∈ Finset.range r, (f r - f i)) * ∏ i ∈ Finset.Ico (r + 1) m, (f i - f r)))
private noncomputable def finDirac {k : ℕ} (x w : Fin k → ℝ) : Measure ℝ :=
  Measure.sum (fun i ↦ ENNReal.ofReal (w i) • Measure.dirac (x i))
private lemma finDirac_props {k : ℕ} (x w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (f : ℝ → ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    finDirac x w A = ∑ i : Fin k, A.indicator (fun _ ↦ ENNReal.ofReal (w i)) (x i) ∧
      ∫ t, f t ∂finDirac x w = ∑ i : Fin k, w i * f (x i) := by
  refine ⟨?_, ?_⟩
  · rw [finDirac, Measure.sum_apply_of_countable, tsum_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]; by_cases hx : x i ∈ A <;> simp [hx]
  · rw [finDirac, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_lt_top.ne), tsum_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [ENNReal.toReal_ofReal (hw i)]
private lemma lagrange_sum_annihilation {ι : Type*} [DecidableEq ι] {S : Finset ι} {v : ι → ℝ}
    (hv : Set.InjOn v S) {s : ℕ} (hs : s + 1 < S.card) :
    ∑ i ∈ S, (v i) ^ s / ∏ j ∈ S.erase i, (v i - v j) = 0 := by
  have hdeg : ((X : ℝ[X]) ^ s).degree < (S.card : WithBot ℕ) := by
    rw [degree_X_pow]; exact mod_cast (by omega : s < S.card)
  have hc := Lagrange.coeff_eq_sum hv hdeg; rw [coeff_X_pow] at hc
  simpa [show ¬ (S.card - 1 = s) by omega] using hc.symm
private lemma eq_zero_of_sum_mul_pow_eq_zero {ι : Type*} {S : Finset ι} {v d : ι → ℝ}
    (hv : Set.InjOn v S) (hsum : ∀ s < S.card, ∑ i ∈ S, d i * (v i) ^ s = 0) {j : ι}
    (hj : j ∈ S) : d j = 0 := by
  classical
  let L : ℝ[X] := Lagrange.basis S v j
  have hdeg : L.natDegree ≤ S.card - 1 := by rw [Lagrange.natDegree_basis hv hj]
  rw [show d j = ∑ i ∈ S, d i * L.eval (v i) by
    rw [Finset.sum_eq_single j (fun i hi hij ↦ by
        rw [Lagrange.eval_basis_of_ne hij.symm hi, mul_zero]) (fun hnot ↦ absurd hj hnot),
      Lagrange.eval_basis_self hv hj, mul_one]]
  simp_rw [eval_eq_sum_range, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s hs ↦ ?_; have hs_lt : s < S.card := by
    have := Finset.card_pos.mpr ⟨j, hj⟩; rw [Finset.mem_range] at hs; omega
  simp_rw [mul_left_comm (d _), ← Finset.mul_sum, hsum s hs_lt, mul_zero]
/-- Disjoint-support probability measures on `k ≥ 2` increasing nodes matching `k - 1` moments. -/
theorem finite_binary_vandermonde {k : ℕ} (hk : 2 ≤ k) {x : Fin k → ℝ} (hx : StrictMono x) :
    ∃ (μPos μNeg : Measure ℝ) (SPos SNeg : Set ℝ),
      Disjoint SPos SNeg ∧ SPos ∪ SNeg ⊆ Set.range x ∧ μPos SPosᶜ = 0 ∧ μNeg SNegᶜ = 0 ∧
      IsProbabilityMeasure μPos ∧ IsProbabilityMeasure μNeg ∧ μPos ≠ μNeg ∧
      ∀ s : ℕ, s ≤ k - 2 → ∫ t, t ^ s ∂μPos = ∫ t, t ^ s ∂μNeg := by
  classical
  let a : Fin k → ℝ := fun i ↦ (∏ j ∈ Finset.univ.erase i, (x i - x j))⁻¹
  have ha_sum : ∀ s ≤ k - 2, ∑ i : Fin k, a i * (x i) ^ s = 0 := fun s hs ↦ by
    simpa [a, div_eq_inv_mul] using lagrange_sum_annihilation
      (S := (Finset.univ : Finset (Fin k))) hx.injective.injOn (s := s) (by simp; omega)
  let iTop : Fin k := ⟨k - 1, by omega⟩
  have hiTop : 0 < a iTop := inv_pos.mpr <| Finset.prod_pos fun j hj ↦ sub_pos.mpr <| hx <|
    Fin.lt_def.mpr (lt_of_le_of_ne (Nat.le_sub_one_of_lt j.2)
      fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h))
  let uP : Fin k → ℝ := fun i ↦ max (a i) 0; let uN : Fin k → ℝ := fun i ↦ max (-a i) 0
  have hsub (i : Fin k) : uP i - uN i = a i := by
    dsimp only [uP, uN]; rcases le_total 0 (a i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hsum_eq : ∀ s ≤ k - 2, ∑ i, uP i * x i ^ s = ∑ i, uN i * x i ^ s := fun s hs ↦ by
    have := ha_sum s hs; simp_rw [← hsub, sub_mul, Finset.sum_sub_distrib] at this; linarith
  have hW : 0 < ∑ i, uP i := lt_of_lt_of_le (lt_max_of_lt_left hiTop)
    (Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ iTop))
  have hWN : ∑ i, uN i = ∑ i, uP i := by simpa using (hsum_eq 0 (by omega)).symm
  have hp (u : Fin k → ℝ) (hu : ∀ i, 0 ≤ u i) (hs : 0 < ∑ i, u i) (s : ℕ) :
      finDirac x (fun i ↦ u i / ∑ j, u j) (x '' {i | 0 < u i})ᶜ = 0 ∧
      IsProbabilityMeasure (finDirac x (fun i ↦ u i / ∑ j, u j)) ∧
      ∫ t, t ^ s ∂finDirac x (fun i ↦ u i / ∑ j, u j) = (∑ i, u i * x i ^ s) / ∑ j, u j := by
    have hw : ∀ i, 0 ≤ u i / ∑ j, u j := fun i ↦ div_nonneg (hu i) hs.le; refine ⟨?_, ⟨?_⟩, ?_⟩
    · rw [(finDirac_props x _ hw id (Set.toFinite _).measurableSet.compl).1]
      refine Finset.sum_eq_zero fun i _ ↦ ?_; by_cases hi : 0 < u i
      · exact Set.indicator_of_notMem (s := (x '' {j | 0 < u j})ᶜ) (fun hc ↦ hc ⟨i, hi, rfl⟩) _
      · simp [le_antisymm (not_lt.mp hi) (hu i)]
    · rw [(finDirac_props x _ hw id MeasurableSet.univ).1]; simp only [Set.indicator_univ,
        ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw i, ← Finset.sum_div, div_self hs.ne',
        ENNReal.ofReal_one]
    · rw [(finDirac_props x _ hw (· ^ s) MeasurableSet.univ).2]
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  have hpP := hp uP (fun _ ↦ le_max_right _ _) hW
  have hpN := hp uN (fun _ ↦ le_max_right _ _) (hWN ▸ hW)
  have hdisj : Disjoint (x '' {i | 0 < uP i}) (x '' {i | 0 < uN i}) :=
    Set.disjoint_image_of_injective hx.injective <| Set.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Set.mem_ofPred_eq, uP, uN, lt_max_iff, lt_self_iff_false, or_false] at h1 h2
      linarith
  refine ⟨_, _, _, _, hdisj, by rintro _ (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact ⟨i, rfl⟩,
    (hpP 0).1, (hpN 0).1, (hpP 0).2.1, (hpN 0).2.1, fun heq ↦ ?_, fun s hs ↦ ?_⟩
  · have := (hpP 0).2.1; have h1 := (prob_compl_eq_zero_iff (Set.toFinite _).measurableSet).mp
      (hpP 0).1
    rw [heq, measure_mono_null hdisj.subset_compl_right (hpN 0).1] at h1; exact zero_ne_one h1
  · rw [(hpP s).2.2, (hpN s).2.2, hWN, hsum_eq s hs]
/-- Probability measures on `k` distinct nodes agreeing on moments `s < k` are equal. -/
theorem finite_vandermonde_tightness {k : ℕ} {x : Fin k → ℝ} (hx : Function.Injective x)
    {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hsupp₁ : μ₁ (Set.range x)ᶜ = 0) (hsupp₂ : μ₂ (Set.range x)ᶜ = 0)
    (hmom : ∀ s < k, ∫ t, t ^ s ∂μ₁ = ∫ t, t ^ s ∂μ₂) : μ₁ = μ₂ := by
  classical
  have hrep (μ : Measure ℝ) [IsProbabilityMeasure μ] (hsupp : μ (Set.range x)ᶜ = 0) :
      μ = finDirac x (fun i ↦ μ.real {x i}) := by
    ext A hA; have hsp := measure_inter_add_sdiff A (Set.finite_range x).measurableSet (μ := μ)
    rw [measure_mono_null (Set.sdiff_subset_compl A (Set.range x)) hsupp, add_zero] at hsp
    have hset : A ∩ Set.range x = ⋃ i ∈ Finset.univ.filter (x · ∈ A), ({x i} : Set ℝ) := by
      ext; aesop
    rw [← hsp, hset, measure_biUnion_finset (fun _ _ _ _ hij ↦ Set.disjoint_singleton.mpr
      (hx.ne hij)) (fun _ _ ↦ measurableSet_singleton _),
      (finDirac_props x _ (fun _ ↦ measureReal_nonneg) id hA).1]
    simp_rw [Set.indicator_apply]; rw [← Finset.sum_filter (p := (x · ∈ A))]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [hrep μ₁ hsupp₁, hrep μ₂ hsupp₂]; congr 1; ext i
  refine sub_eq_zero.mp <| eq_zero_of_sum_mul_pow_eq_zero (S := Finset.univ)
    (d := fun j ↦ μ₁.real {x j} - μ₂.real {x j}) hx.injOn (fun s hs ↦ ?_) (Finset.mem_univ i)
  rw [Finset.card_univ, Fintype.card_fin] at hs; have hm := hmom s hs
  rw [hrep μ₁ hsupp₁, (finDirac_props x _ (fun _ ↦ measureReal_nonneg) _ MeasurableSet.univ).2,
    hrep μ₂ hsupp₂, (finDirac_props x _ (fun _ ↦ measureReal_nonneg) _ MeasurableSet.univ).2]
    at hm; simp only [sub_mul, Finset.sum_sub_distrib, hm, sub_self]

/-! ### Super-Exponential Support Nodes `binaryNode` -/

/-- Support nodes `x_0 = 1`, `x_1 = B`, and `x_j = (n * B) ^ (B ^ (j - 2))` for `j ≥ 2`. -/
def binaryNode (n B j : ℕ) : ℝ :=
  match j with | 0 => 1 | 1 => B | m + 2 => ((n * B : ℕ) : ℝ) ^ (B ^ m)
theorem binaryNode_def (n B : ℕ) : binaryNode n B = fun j ↦
    match j with | 0 => 1 | 1 => B | m + 2 => ((n * B : ℕ) : ℝ) ^ (B ^ m) := by rfl
@[simp, grind =] theorem binaryNode_zero (n B : ℕ) : binaryNode n B 0 = 1 := by rfl
@[simp, grind =] theorem binaryNode_one (n B : ℕ) : binaryNode n B 1 = (B : ℝ) := by rfl
@[simp, grind =] theorem binaryNode_add_two (n B m : ℕ) :
    binaryNode n B (m + 2) = ((n * B : ℕ) : ℝ) ^ (B ^ m) := by rfl
local notation "xN" => binaryNode
/-- Evaluation `binaryNode n B 2 = n * B`. -/
theorem binaryNode_two (n B : ℕ) : binaryNode n B 2 = ((n * B : ℕ) : ℝ) := by
  change xN n B (0 + 2) = _; simp
/-- Every support node `binaryNode n B j` is at least `1` when `3 ≤ n` and `3 ≤ B`. -/
theorem binaryNode_ge_one {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) : ∀ j, 1 ≤ binaryNode n B j
  | 0 => by rw [binaryNode_zero]
  | 1 => by rw [binaryNode_one]; exact mod_cast (by omega : 1 ≤ B)
  | m + 2 => one_le_pow₀ (mod_cast (by nlinarith : 1 ≤ n * B))
/-- Every support node `binaryNode n B j` is strictly positive when `3 ≤ n` and `3 ≤ B`. -/
theorem binaryNode_pos {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (j : ℕ) : 0 < binaryNode n B j :=
  lt_of_lt_of_le zero_lt_one (binaryNode_ge_one hn hB j)
/-- Super-exponential recurrence `x_{j + 1} = x_j^B` for all `j ≥ 2`. -/
theorem binaryNode_succ_eq_pow {n B j : ℕ} (hj : 2 ≤ j) :
    binaryNode n B (j + 1) = (binaryNode n B j) ^ B := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  change xN n B ((m + 1) + 2) = (xN n B (m + 2)) ^ B
  rw [binaryNode_add_two, binaryNode_add_two, pow_succ, pow_mul]
/-- The sequence `j ↦ binaryNode n B j` is strictly increasing for `3 ≤ n` and `3 ≤ B`. -/
theorem strictMono_binaryNode {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) : StrictMono (binaryNode n B) :=
  strictMono_nat_of_lt_succ fun
  | 0 => by rw [binaryNode_zero, binaryNode_one]; exact mod_cast (by omega : 1 < B)
  | 1 => by rw [binaryNode_one, binaryNode_two]; exact mod_cast (by nlinarith : B < n * B)
  | m + 2 => by
    rw [binaryNode_succ_eq_pow (by omega : 2 ≤ m + 2)]; simpa using pow_lt_pow_right₀ (one_lt_pow₀
      (mod_cast (by nlinarith : 1 < n * B)) (Nat.ne_of_gt (Nat.one_le_pow m B (by omega))))
      (by omega : 1 < B)
private lemma nb_bounds {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    (9 : ℝ) ≤ ((n * B : ℕ) : ℝ) ∧ (0 : ℝ) < (B : ℝ) - 1 ∧ (B : ℝ) ≤ ((n * B : ℕ) : ℝ) ∧
      (((n * B : ℕ) : ℝ) - 1) / ((B : ℝ) - 1) ≤ 2 * (n : ℝ) ∧ (729 : ℝ) ≤ xN n B 3 ∧
      ((n * B : ℕ) : ℝ) ^ 3 ≤ xN n B 3 ∧ 2 * ((n * B : ℕ) : ℝ) ≤ xN n B 3 := by
  have hn3 : (3 : ℝ) ≤ n := mod_cast hn; have hB3 : (3 : ℝ) ≤ B := mod_cast hB
  have hmul : ((n * B : ℕ) : ℝ) = (n : ℝ) * B := Nat.cast_mul n B
  have h9 : (9 : ℝ) ≤ (n * B : ℕ) := by nlinarith
  have hsq : (81 : ℝ) ≤ ((n * B : ℕ) : ℝ) ^ 2 := by nlinarith
  have hc : ((n * B : ℕ) : ℝ) ^ 3 ≤ xN n B 3 := by
    change _ ≤ xN n B (1 + 2); rw [binaryNode_add_two, pow_one]
    exact pow_le_pow_right₀ (by linarith) hB
  have hp3 : ((n * B : ℕ) : ℝ) ^ 3 = (n * B : ℕ) * ((n * B : ℕ) : ℝ) ^ 2 := by ring
  exact ⟨h9, by linarith, by nlinarith, (div_le_iff₀ (by linarith)).mpr (by nlinarith),
    by nlinarith, hc, by nlinarith⟩
private lemma two_mul_le_binaryNode_succ {n B j : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (hj : 3 ≤ j) :
    2 * xN n B j ≤ xN n B (j + 1) := by
  have hx := (nb_bounds hn hB).2.2.2.2.1.trans ((strictMono_binaryNode hn hB).monotone hj)
  have hc := (pow_le_pow_right₀ (binaryNode_ge_one hn hB j) hB).trans_eq
    (binaryNode_succ_eq_pow (by omega : 2 ≤ j)).symm
  have hsq : (9 : ℝ) ≤ (xN n B j) ^ 2 := by nlinarith
  nlinarith [show (xN n B j) ^ 3 = xN n B j * (xN n B j) ^ 2 by ring]
private lemma inv_pow_geom {n B m p : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (hm : 3 ≤ m) (hp : 1 ≤ p) :
    Summable (fun j : ℕ ↦ ((xN n B (j + m)) ^ p)⁻¹) ∧
      (∑' j : ℕ, ((xN n B (j + m)) ^ p)⁻¹) ≤ 2 / (xN n B m) ^ p := by
  rw [div_eq_mul_inv]
  have hstep (k : ℕ) (hk : 3 ≤ k) : 2 * (xN n B k) ^ p ≤ (xN n B (k + 1)) ^ p :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega))
      (pow_nonneg (binaryNode_pos hn hB k).le p)).trans ((mul_pow 2 (xN n B k) p).symm.trans_le
        (pow_le_pow_left₀ (by linarith [binaryNode_pos hn hB k])
          (two_mul_le_binaryNode_succ hn hB hk) p))
  have hind (j : ℕ) : (2 : ℝ) ^ j * (xN n B m) ^ p ≤ (xN n B (j + m)) ^ p := by
    induction j with | zero => simp | succ j ih =>
      have := hstep (j + m) (by omega); rw [Nat.succ_add, pow_succ']; nlinarith
  have hg := hasSum_geometric_two.summable.mul_right (((xN n B m) ^ p)⁻¹)
  have hle (j : ℕ) : ((xN n B (j + m)) ^ p)⁻¹ ≤ ((1 : ℝ) / 2) ^ j * ((xN n B m) ^ p)⁻¹ :=
    (inv_anti₀ (mul_pos (by positivity) (pow_pos (binaryNode_pos hn hB m) p)) (hind j)).trans_eq
      (by rw [mul_inv, one_div, inv_pow])
  have hs := Summable.of_nonneg_of_le
    (fun _ ↦ inv_nonneg.mpr (pow_nonneg (binaryNode_pos hn hB _).le p)) hle hg
  exact ⟨hs, (Summable.tsum_le_tsum hle hs hg).trans_eq
    (by rw [tsum_mul_right, tsum_geometric_two])⟩
/-- Geometric tail bound `∑' j, (x_{j + m})⁻¹ ≤ 2 / x_m` for `m ≥ 3`. -/
theorem tsum_inv_binaryNode_add_le {n B m : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (hm : 3 ≤ m) :
    (∑' j : ℕ, (binaryNode n B (j + m))⁻¹) ≤ 2 / binaryNode n B m := by
  simpa using (inv_pow_geom hn hB hm le_rfl).2
/-- Geometric tail bound `∑' j, (x_{j + m}^2)⁻¹ ≤ 2 / x_m^2` for `m ≥ 3`. -/
theorem tsum_inv_sq_binaryNode_add_le {n B m : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (hm : 3 ≤ m) :
    (∑' j : ℕ, ((binaryNode n B (j + m)) ^ 2)⁻¹) ≤ 2 / (binaryNode n B m) ^ 2 :=
  (inv_pow_geom hn hB hm (by omega)).2
/-- Summability of `(binaryNode n B j)⁻¹` for `3 ≤ n` and `3 ≤ B`. -/
theorem summable_inv_binaryNode {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    Summable (fun j : ℕ ↦ (binaryNode n B j)⁻¹) :=
  (summable_nat_add_iff 3).mp (by simpa using (inv_pow_geom hn hB le_rfl le_rfl).1)
/-- Summability of `((binaryNode n B j) ^ 2)⁻¹` for `3 ≤ n` and `3 ≤ B`. -/
theorem summable_inv_sq_binaryNode {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    Summable (fun j : ℕ ↦ ((binaryNode n B j) ^ 2)⁻¹) :=
  (summable_nat_add_iff 3).mp (inv_pow_geom hn hB le_rfl (by omega)).1
private lemma sum_Ico_inv_binaryNode_le {n B m L : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (hm : 3 ≤ m) :
    ∑ l ∈ Finset.Ico m L, (xN n B l)⁻¹ ≤ 2 / xN n B m := by
  rcases le_or_gt m L with hmL | hLm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmL
    have hsh := Finset.sum_Ico_add' (fun l ↦ (xN n B l)⁻¹) 0 d m
    rw [Nat.zero_add, Nat.Ico_zero_eq_range, add_comm d m] at hsh; rw [← hsh]
    exact (Summable.sum_le_tsum (Finset.range d) (fun _ _ ↦ inv_nonneg.mpr
      (binaryNode_pos hn hB _).le) (by simpa using (inv_pow_geom hn hB hm le_rfl).1)).trans
      (tsum_inv_binaryNode_add_le hn hB hm)
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (by norm_num) (binaryNode_pos hn hB m).le

/-! ### Finite-`K` Normalized Barycentric Weights `finiteBinaryWeight` -/

/-- Finite-`K` normalized barycentric weight `w_j^{(n, K)}` (`0 ≤ j ≤ K + 2`, `0` otherwise). -/
noncomputable def finiteBinaryWeight (n B K j : ℕ) : ℝ := if j ≤ K + 2 then
  (∏ i ∈ (Finset.range (K + 3)).erase 2, (binaryNode n B 2 - binaryNode n B i)) /
    (∏ i ∈ (Finset.range (K + 3)).erase j, (binaryNode n B j - binaryNode n B i)) else 0
theorem finiteBinaryWeight_def (n B K : ℕ) : finiteBinaryWeight n B K = fun j ↦
    if j ≤ K + 2 then (∏ i ∈ (Finset.range (K + 3)).erase 2, (xN n B 2 - xN n B i)) /
      (∏ i ∈ (Finset.range (K + 3)).erase j, (xN n B j - xN n B i)) else 0 := by rfl
@[simp, grind =] theorem finiteBinaryWeight_apply (n B K j : ℕ) :
    finiteBinaryWeight n B K j = if j ≤ K + 2 then
      (∏ i ∈ (Finset.range (K + 3)).erase 2, (binaryNode n B 2 - binaryNode n B i)) /
        (∏ i ∈ (Finset.range (K + 3)).erase j, (binaryNode n B j - binaryNode n B i)) else 0 := by
  rfl
local notation "fBW" => finiteBinaryWeight
/-- For `j ≤ K + 2`, `finiteBinaryWeight n B K j` equals the normalized barycentric quotient. -/
theorem finiteBinaryWeight_of_le {n B K j : ℕ} (hj : j ≤ K + 2) : finiteBinaryWeight n B K j =
    (∏ i ∈ (Finset.range (K + 3)).erase 2, (binaryNode n B 2 - binaryNode n B i)) /
      (∏ i ∈ (Finset.range (K + 3)).erase j, (binaryNode n B j - binaryNode n B i)) := by
  simp only [finiteBinaryWeight_apply, hj, ↓reduceIte]
/-- For `j > K + 2`, `finiteBinaryWeight n B K j = 0`. -/
theorem finiteBinaryWeight_of_gt {n B K j : ℕ} (hj : K + 2 < j) :
    finiteBinaryWeight n B K j = 0 := by simp [show ¬ j ≤ K + 2 by omega]
/-- Normalization `finiteBinaryWeight n B K 2 = 1` for `3 ≤ n` and `3 ≤ B`. -/
theorem finiteBinaryWeight_two {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (K : ℕ) :
    finiteBinaryWeight n B K 2 = 1 := by
  rw [finiteBinaryWeight_of_le (by omega)]
  exact div_self <| Finset.prod_ne_zero_iff.mpr fun i hi ↦
    sub_ne_zero.mpr ((strictMono_binaryNode hn hB).injective.ne (Finset.ne_of_mem_erase hi).symm)
/-- Moment annihilation `∑_{j = 0}^{K + 2} w_j^{(n, K)} x_j^s = 0` for all `s ≤ K + 1`. -/
theorem finiteBinaryWeight_annihilation {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (K : ℕ) {s : ℕ}
    (hs : s ≤ K + 1) :
    ∑ j ∈ Finset.range (K + 3), finiteBinaryWeight n B K j * (binaryNode n B j) ^ s = 0 := by
  have h0 := lagrange_sum_annihilation (S := Finset.range (K + 3))
    (strictMono_binaryNode hn hB).injective.injOn (s := s) (by simp; omega)
  rw [show (∑ j ∈ Finset.range (K + 3), fBW n B K j * (xN n B j) ^ s) =
      (∏ i ∈ (Finset.range (K + 3)).erase 2, (xN n B 2 - xN n B i)) *
        ∑ j ∈ Finset.range (K + 3), (xN n B j) ^ s /
          ∏ i ∈ (Finset.range (K + 3)).erase j, (xN n B j - xN n B i) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; rw [finiteBinaryWeight_of_le (by omega)]; ring, h0, mul_zero]
/-- Uniqueness of finite-`K` weights annihilating moments `0, ..., K + 1` with `u 2 = 1`. -/
theorem finiteBinaryWeight_unique {n B K : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) {u : ℕ → ℝ}
    (hann : ∀ s ≤ K + 1, ∑ j ∈ Finset.range (K + 3), u j * (binaryNode n B j) ^ s = 0)
    (hu2 : u 2 = 1) {j : ℕ} (hj : j ≤ K + 2) : u j = finiteBinaryWeight n B K j := by
  by_cases hj2 : j = 2
  · rw [hj2, hu2, finiteBinaryWeight_two hn hB K]
  · refine sub_eq_zero.mp <| eq_zero_of_sum_mul_pow_eq_zero (S := (Finset.range (K + 3)).erase 2)
      (d := fun i ↦ u i - fBW n B K i) (strictMono_binaryNode hn hB).injective.injOn
      (fun s hs ↦ ?_) (Finset.mem_erase.mpr ⟨hj2, Finset.mem_range.mpr (by omega)⟩)
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hs
    have hfull : ∑ i ∈ Finset.range (K + 3), (u i - fBW n B K i) * (xN n B i) ^ s = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [hann s (by omega), finiteBinaryWeight_annihilation hn hB K (by omega), sub_zero]
    rwa [← Finset.insert_erase (Finset.mem_range.mpr (by omega : 2 < K + 3)),
      Finset.sum_insert (Finset.notMem_erase 2 _), hu2, finiteBinaryWeight_two hn hB K,
      sub_self, zero_mul, zero_add] at hfull
/-- Alternating sign property `0 < (-1)^j w_j^{(n, K)}` for all `j ≤ K + 2`. -/
theorem neg_one_pow_mul_finiteBinaryWeight_pos {n B K j : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B)
    (hj : j ≤ K + 2) : 0 < (-1 : ℝ) ^ j * finiteBinaryWeight n B K j := by
  rw [finiteBinaryWeight_of_le hj]
  have hnum := sign_prod_sub_erase (m := K + 3) (r := 2) (by omega) (strictMono_binaryNode hn hB)
  have hden := sign_prod_sub_erase (m := K + 3) (r := j) (by omega) (strictMono_binaryNode hn hB)
  rw [show K + 3 - 1 - 2 = K by omega] at hnum
  rw [show K + 3 - 1 - j = K + 2 - j by omega] at hden
  have hpow : (-1 : ℝ) ^ K = (-1 : ℝ) ^ (K + 2 - j) * (-1 : ℝ) ^ j := by
    rw [← pow_add, show K + 2 - j + j = K + 2 by omega, pow_add]; norm_num
  have hq := div_pos hnum hden
  rw [hpow, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))] at hq
  rwa [← mul_div_assoc]
/-- Absolute value identity `|w_j^{(n, K)}| = (-1)^j w_j^{(n, K)}` for `j ≤ K + 2`. -/
theorem abs_finiteBinaryWeight_eq {n B K j : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (hj : j ≤ K + 2) :
    |finiteBinaryWeight n B K j| = (-1 : ℝ) ^ j * finiteBinaryWeight n B K j := by
  have h1 := abs_of_pos (neg_one_pow_mul_finiteBinaryWeight_pos hn hB hj)
  rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h1
/-- Step recurrence `w_j^{(n, K + 1)} = w_j^{(n, K)} * (x_2 - x_{K + 3}) / (x_j - x_{K + 3})`. -/
theorem finiteBinaryWeight_succ {n B K j : ℕ} (hj : j ≤ K + 2) :
    finiteBinaryWeight n B (K + 1) j = finiteBinaryWeight n B K j *
      ((binaryNode n B 2 - binaryNode n B (K + 3)) /
        (binaryNode n B j - binaryNode n B (K + 3))) := by
  rw [finiteBinaryWeight_of_le (by omega), finiteBinaryWeight_of_le hj]
  have herase (r : ℕ) (hr : r ≤ K + 2) : (Finset.range (K + 4)).erase r =
      insert (K + 3) ((Finset.range (K + 3)).erase r) := by ext; simp; omega
  have hnot (r : ℕ) : K + 3 ∉ (Finset.range (K + 3)).erase r := by simp
  rw [show K + 1 + 3 = K + 4 by omega, herase 2 (by omega), herase j hj,
    Finset.prod_insert (hnot 2), Finset.prod_insert (hnot j), mul_comm _ (∏ i ∈ _, _),
    mul_comm (xN n B j - _) (∏ i ∈ _, _), mul_div_mul_comm]

/-! ### Explicit Finite-`K` Atom Bounds and Uniform All-Moment Decay -/

private lemma abs_finiteBinaryWeight_eq_prod_erase {n B K j : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B)
    (hj : j ≤ K + 2) (hj2 : j ≠ 2) : |fBW n B K j| =
      ∏ i ∈ ((Finset.range (K + 3)).erase 2).erase j,
        (|xN n B 2 - xN n B i| / |xN n B j - xN n B i|) := by
  rw [finiteBinaryWeight_of_le hj, abs_div, Finset.abs_prod, Finset.abs_prod]
  set T : Finset ℕ := ((Finset.range (K + 3)).erase 2).erase j with hT
  have hnum : (Finset.range (K + 3)).erase 2 = insert j T := by ext; simp [hT]; omega
  have hden : (Finset.range (K + 3)).erase j = insert 2 T := by ext; simp [hT]; omega
  rw [hnum, hden, Finset.prod_insert (Finset.notMem_erase j _), Finset.prod_insert (by simp [hT]),
    abs_sub_comm (xN n B 2) (xN n B j), mul_div_mul_left _ _ (abs_ne_zero.mpr (sub_ne_zero.mpr
      ((strictMono_binaryNode hn hB).injective.ne hj2))), Finset.prod_div_distrib]
private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ S, 0 ≤ a i) (ha1 : ∀ i ∈ S, a i ≤ 1) :
    1 - ∑ i ∈ S, a i ≤ ∏ i ∈ S, (1 - a i) := by
  classical
  induction S using Finset.induction_on with | empty => simp | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hjs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi)
    have := ha0 j (Finset.mem_insert_self j s); have := ha1 j (Finset.mem_insert_self j s)
    have := Finset.sum_nonneg hjs0
    exact (by nlinarith : 1 - (a j + ∑ i ∈ s, a i) ≤ (1 - a j) * (1 - ∑ i ∈ s, a i)).trans
      (mul_le_mul_of_nonneg_left (ih hjs0 fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi))
        (by linarith))
private lemma lt_two_bounds {n B K j : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (hj : j < 2) :
    (if j = 1 then (n : ℝ) else 1) ≤ |fBW n B K j| ∧ |fBW n B K j| ≤ 2 * (n : ℝ) := by
  have hnb := nb_bounds hn hB; have hsm := strictMono_binaryNode hn hB
  have hnb_pos : (0 : ℝ) < ((n * B : ℕ) : ℝ) := by linarith [hnb.1]
  let a : ℕ → ℝ := fun l ↦ (xN n B 2 - xN n B j) / (xN n B l - xN n B j)
  have heq : |fBW n B K j| = (xN n B 2 - xN n B (1 - j)) / ((B : ℝ) - 1) *
      ∏ l ∈ Finset.Ico 3 (K + 3), (1 - a l) := by
    rw [abs_finiteBinaryWeight_eq_prod_erase hn hB (by omega) (by omega), show
        ((Finset.range (K + 3)).erase 2).erase j = insert (1 - j) (Finset.Ico 3 (K + 3)) by
        ext; simp [Finset.mem_Ico]; omega, Finset.prod_insert (by simp; omega)]
    congr 1
    · rw [abs_of_pos (sub_pos.mpr (hsm (by omega)))]
      interval_cases j <;> simp [abs_sub_comm (1 : ℝ), abs_of_pos hnb.2.1]
    · refine Finset.prod_congr rfl fun l hl ↦ ?_; rw [Finset.mem_Ico] at hl; dsimp only [a]
      have hjl := hsm (by omega : j < l)
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hsm (by omega : 2 < l))),
        abs_sub_comm (xN n B j), abs_of_pos (sub_pos.mpr hjl)]
      have := (sub_pos.mpr hjl).ne'; field_simp; ring
  have ha (l : ℕ) (hl : 3 ≤ l) :
      0 ≤ a l ∧ a l ≤ 1 ∧ a l ≤ 2 * ((n * B : ℕ) : ℝ) * (xN n B l)⁻¹ := by
    have hxl3 := hsm.monotone hl; have hxl_pos := binaryNode_pos hn hB l
    have hxjB : xN n B j ≤ B := by simpa [binaryNode_one] using hsm.monotone (by omega : j ≤ 1)
    have hsub : 0 < xN n B l - xN n B j := sub_pos.mpr (hsm (by omega))
    refine ⟨div_nonneg (sub_nonneg.mpr (hsm hj).le) hsub.le,
      div_le_one_of_le₀ (by linarith [hsm (by omega : 2 < l)]) hsub.le, ?_⟩
    rw [← div_eq_mul_inv, div_le_div_iff₀ hsub hxl_pos, binaryNode_two]
    nlinarith [binaryNode_pos hn hB j, hnb.2.2.1, hnb.2.2.2.2.2.2]
  have hsum : ∑ l ∈ Finset.Ico 3 (K + 3), a l ≤ 4 / ((n * B : ℕ) : ℝ) ^ 2 :=
    ((Finset.sum_le_sum fun l hl ↦ (ha l (Finset.mem_Ico.mp hl).1).2.2).trans_eq
      (Finset.mul_sum ..).symm).trans <| (mul_le_mul_of_nonneg_left ((sum_Ico_inv_binaryNode_le
        hn hB le_rfl).trans (div_le_div_of_nonneg_left (by norm_num) (pow_pos hnb_pos 3)
          hnb.2.2.2.2.2.1)) (by positivity)).trans_eq (by field_simp; ring)
  have hp_ge := (sub_le_sub_left hsum 1).trans (one_sub_sum_le_prod_one_sub _ a
    (fun l hl ↦ (ha l (Finset.mem_Ico.mp hl).1).1) fun l hl ↦ (ha l (Finset.mem_Ico.mp hl).1).2.1)
  have hp_le := Finset.prod_le_one₀ (s := Finset.Ico 3 (K + 3))
    (fun l hl ↦ sub_nonneg.mpr (ha l (Finset.mem_Ico.mp hl).1).2.1)
    fun l hl ↦ sub_le_self 1 (ha l (Finset.mem_Ico.mp hl).1).1
  have hlead_nn : 0 ≤ (xN n B 2 - xN n B (1 - j)) / ((B : ℝ) - 1) :=
    div_nonneg (sub_nonneg.mpr (hsm (by omega)).le) hnb.2.1.le
  rw [heq]; refine ⟨?_, ((mul_le_mul_of_nonneg_left hp_le hlead_nn).trans_eq (mul_one _)).trans
    (by rw [binaryNode_two]; exact (div_le_div_of_nonneg_right
      (by linarith [binaryNode_ge_one hn hB (1 - j)]) hnb.2.1.le).trans hnb.2.2.2.1)⟩
  refine (?_ : _ ≤ (xN n B 2 - xN n B (1 - j)) / ((B : ℝ) - 1) *
    (1 - 4 / ((n * B : ℕ) : ℝ) ^ 2)).trans (mul_le_mul_of_nonneg_left hp_ge hlead_nn)
  have hn3 : (3 : ℝ) ≤ n := mod_cast hn; have hB3 : (3 : ℝ) ≤ B := mod_cast hB
  have hmul : ((n * B : ℕ) : ℝ) = (n : ℝ) * B := Nat.cast_mul n B
  have h2B : 2 * (B : ℝ) ≤ (n * B : ℕ) := by nlinarith
  have h9B : 9 * (B : ℝ) ≤ ((n * B : ℕ) : ℝ) ^ 2 := by nlinarith [hnb.1]
  rw [div_mul_eq_mul_div, le_div_iff₀ hnb.2.1, show 1 - 4 / ((n * B : ℕ) : ℝ) ^ 2 =
      (((n * B : ℕ) : ℝ) ^ 2 - 4) / ((n * B : ℕ) : ℝ) ^ 2 by have := hnb_pos.ne'; field_simp,
    ← mul_div_assoc, le_div_iff₀ (pow_pos hnb_pos 2)]
  interval_cases j <;> simp only [Nat.reduceSub, Nat.zero_ne_one, ↓reduceIte, binaryNode_zero,
    binaryNode_one, binaryNode_two] <;> nlinarith [hnb.1]
/-- Threshold index `L_M := max {0, ⌈(M - 2) / (1 - 1 / B)⌉}` for moment-`M` weight decay. -/
noncomputable def binaryDecayL (B M : ℕ) : ℕ := Nat.ceil (((M : ℝ) - 2) / (1 - (B : ℝ)⁻¹))
theorem binaryDecayL_def (B : ℕ) :
    binaryDecayL B = fun M : ℕ ↦ Nat.ceil (((M : ℝ) - 2) / (1 - (B : ℝ)⁻¹)) := by rfl
@[simp, grind =] theorem binaryDecayL_apply (B M : ℕ) :
    binaryDecayL B M = Nat.ceil (((M : ℝ) - 2) / (1 - (B : ℝ)⁻¹)) := by rfl
/-- Initial-index decay constant `C_M^{(0, 1, 2)} := max {2n, 2n B^M, (n B)^M}`. -/
def binaryDecayConstSmall (n B M : ℕ) : ℝ :=
  max (max (2 * (n : ℝ)) (2 * (n : ℝ) * (B : ℝ) ^ M)) (((n * B : ℕ) : ℝ) ^ M)
theorem binaryDecayConstSmall_def (n B : ℕ) : binaryDecayConstSmall n B = fun M ↦
    max (max (2 * (n : ℝ)) (2 * (n : ℝ) * (B : ℝ) ^ M)) (((n * B : ℕ) : ℝ) ^ M) := by rfl
@[simp, grind =] theorem binaryDecayConstSmall_apply (n B M : ℕ) : binaryDecayConstSmall n B M =
    max (max (2 * (n : ℝ)) (2 * (n : ℝ) * (B : ℝ) ^ M)) (((n * B : ℕ) : ℝ) ^ M) := by rfl
/-- Tail-index decay constant `C_M^{(≥ 3)}` (`8 (n B)^2` for `M ≤ 2`, else scaled by `L_M`). -/
noncomputable def binaryDecayConstLarge (n B M : ℕ) : ℝ :=
  if M ≤ 2 then 8 * ((n * B : ℕ) : ℝ) ^ 2 else 8 * ((n * B : ℕ) : ℝ) ^ 2 *
    max ((binaryNode n B (binaryDecayL B M + 2)) ^ (M - 2)) ((2 : ℝ) ^ (binaryDecayL B M))
theorem binaryDecayConstLarge_def (n B : ℕ) : binaryDecayConstLarge n B = fun M ↦
    if M ≤ 2 then 8 * ((n * B : ℕ) : ℝ) ^ 2 else 8 * ((n * B : ℕ) : ℝ) ^ 2 *
      max ((xN n B (binaryDecayL B M + 2)) ^ (M - 2)) ((2 : ℝ) ^ (binaryDecayL B M)) := by rfl
@[simp, grind =] theorem binaryDecayConstLarge_apply (n B M : ℕ) :
    binaryDecayConstLarge n B M = if M ≤ 2 then 8 * ((n * B : ℕ) : ℝ) ^ 2 else
      8 * ((n * B : ℕ) : ℝ) ^ 2 * max ((binaryNode n B (binaryDecayL B M + 2)) ^ (M - 2))
        ((2 : ℝ) ^ (binaryDecayL B M)) := by rfl
/-- Combined all-moment weight decay constant `C_M := max {C_M^{(0, 1, 2)}, C_M^{(≥ 3)}}`. -/
noncomputable def binaryDecayConst (n B M : ℕ) : ℝ :=
  max (binaryDecayConstSmall n B M) (binaryDecayConstLarge n B M)
theorem binaryDecayConst_def (n B : ℕ) : binaryDecayConst n B = fun M ↦
    max (binaryDecayConstSmall n B M) (binaryDecayConstLarge n B M) := by rfl
@[simp, grind =] theorem binaryDecayConst_apply (n B M : ℕ) : binaryDecayConst n B M =
    max (binaryDecayConstSmall n B M) (binaryDecayConstLarge n B M) := by rfl
/-- Uniform-in-`K` all-moment weight decay `|w_j^{(n, K)}| ≤ C_M / x_j^M` for all `M ≥ 1`. -/
theorem abs_finiteBinaryWeight_le_decay {n B M : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (_hM : 1 ≤ M)
    (K j : ℕ) :
    |finiteBinaryWeight n B K j| ≤ binaryDecayConst n B M / (binaryNode n B j) ^ M := by
  have hxj_pos := binaryNode_pos hn hB j; have hxj_ge1 := binaryNode_ge_one hn hB j
  have hnb := nb_bounds hn hB; have hsm := strictMono_binaryNode hn hB
  rw [le_div_iff₀ (pow_pos hxj_pos M)]; by_cases hjK : j ≤ K + 2
  · rcases lt_or_ge j 3 with hj3 | hj3
    · interval_cases j
      · rw [binaryNode_zero, one_pow, mul_one]; exact (lt_two_bounds hn hB (j := 0)
          (by omega)).2.trans ((le_max_left _ _).trans <| (le_max_left _ _).trans
            (le_max_left _ _))
      · rw [binaryNode_one]; exact (mul_le_mul_of_nonneg_right (lt_two_bounds hn hB (by omega)).2
          (by positivity)).trans ((le_max_right _ _).trans <| (le_max_left _ _).trans
            (le_max_left _ _))
      · rw [finiteBinaryWeight_two hn hB K, abs_one, one_mul, binaryNode_two]
        exact (le_max_right _ _).trans (le_max_left _ _)
    · set f : ℕ → ℝ := fun i ↦ |xN n B 2 - xN n B i| / |xN n B j - xN n B i|
      set g : ℕ → ℝ := fun m ↦ (xN n B m - xN n B 2) / (xN n B j - xN n B m)
      have hmid_bd (m : ℕ) (hm : m ∈ Finset.Ico 3 j) : 0 ≤ g m ∧ g m ≤ 1 := by
        rw [Finset.mem_Ico] at hm; have := binaryNode_pos hn hB 2
        have h2m := hsm (by omega : 2 < m)
        have h2j := (two_mul_le_binaryNode_succ hn hB hm.1).trans (hsm.monotone hm.2)
        exact ⟨div_nonneg (by linarith) (by linarith),
          div_le_one_of_le₀ (by linarith) (by linarith)⟩
      have htail : ∏ l ∈ Finset.Ico (j + 1) (K + 3), f l ≤ 2 := by
        set S := Finset.Ico (j + 1) (K + 3)
        have hxj_ge : (729 : ℝ) ≤ xN n B j := hnb.2.2.2.2.1.trans (hsm.monotone hj3)
        have hc : (xN n B j) ^ 3 ≤ xN n B (j + 1) := (pow_le_pow_right₀ hxj_ge1 hB).trans_eq
          (binaryNode_succ_eq_pow (by omega)).symm
        have hsum : ∑ l ∈ S, xN n B j * (xN n B l)⁻¹ ≤ 1 / 2 := by
          rw [← Finset.mul_sum]; refine ((mul_le_mul_of_nonneg_left ((sum_Ico_inv_binaryNode_le hn
              hB (by omega)).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hc))
              hxj_pos.le).trans_eq (show _ = 2 / (xN n B j) ^ 2 by
              have := hxj_pos.ne'; field_simp)).trans ?_
          rw [div_le_iff₀ (by positivity)]; nlinarith
        have hle1 (l : ℕ) (hl : l ∈ S) : xN n B j * (xN n B l)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv]; exact div_le_one_of_le₀
            (hsm (by rw [Finset.mem_Ico] at hl; omega)).le (binaryNode_pos hn hB l).le
        have hlow := (sub_le_sub_left hsum 1).trans (one_sub_sum_le_prod_one_sub S _
          (fun l _ ↦ mul_nonneg hxj_pos.le (inv_nonneg.mpr (binaryNode_pos hn hB l).le)) hle1)
        have hprod1 : (∏ l ∈ S, (1 - xN n B j * (xN n B l)⁻¹)) * ∏ l ∈ S, f l ≤ 1 := by
          rw [← Finset.prod_mul_distrib]; refine Finset.prod_le_one₀ (fun l hl ↦ mul_nonneg
            (sub_nonneg.mpr (hle1 l hl)) (by positivity)) fun l hl ↦ ?_
          rw [Finset.mem_Ico] at hl; have h2l := hsm (by omega : 2 < l)
          have hjl := hsm (by omega : j < l); have hxl := binaryNode_pos hn hB l
          dsimp only [f]; rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h2l),
            abs_sub_comm (xN n B j), abs_of_pos (sub_pos.mpr hjl),
            show (1 - xN n B j * (xN n B l)⁻¹) * ((xN n B l - xN n B 2) /
              (xN n B l - xN n B j)) = (xN n B l - xN n B 2) / xN n B l by
              have := hxl.ne'; have := (sub_pos.mpr hjl).ne'; field_simp]
          exact div_le_one_of_le₀ (by linarith [binaryNode_pos hn hB 2]) hxl.le
        linarith [(mul_le_mul_of_nonneg_right hlow
          (Finset.prod_nonneg fun _ _ ↦ by positivity)).trans hprod1]
      have hbase : |fBW n B K j| * (xN n B j) ^ 2 ≤
          8 * ((n * B : ℕ) : ℝ) ^ 2 * ∏ m ∈ Finset.Ico 3 j, g m := by
        rw [abs_finiteBinaryWeight_eq_prod_erase hn hB hjK (by omega), show
            ((Finset.range (K + 3)).erase 2).erase j =
              insert 0 (insert 1 (Finset.Ico 3 j ∪ Finset.Ico (j + 1) (K + 3))) by
            ext; simp [Finset.mem_Ico]; omega,
          Finset.prod_insert (by simp), Finset.prod_insert (by simp; omega),
          Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp at h1 h2; omega)]
        have hxj_2B : 2 * (B : ℝ) ≤ xN n B j := (by linarith [hnb.2.2.1, hnb.2.2.2.2.2.2] :
          2 * (B : ℝ) ≤ xN n B 3).trans (hsm.monotone hj3)
        have hf01 (i : ℕ) (hi : i < 2) : f i * xN n B j ≤ 2 * ((n * B : ℕ) : ℝ) := by
          have hxiB : xN n B i ≤ B := by
            simpa [binaryNode_one] using hsm.monotone (by omega : i ≤ 1)
          have hsub : 0 < xN n B j - xN n B i := sub_pos.mpr (hsm (by omega : i < j))
          dsimp only [f]; rw [abs_of_pos (sub_pos.mpr (hsm hi)), abs_of_pos hsub,
            div_mul_eq_mul_div, div_le_iff₀ hsub, binaryNode_two]
          nlinarith [binaryNode_pos hn hB i, hnb.1]
        have hfac1 : f 0 * f 1 * (xN n B j) ^ 2 ≤ 4 * ((n * B : ℕ) : ℝ) ^ 2 := by
          have := hf01 0 (by omega); have := hf01 1 (by omega)
          have : 0 ≤ f 0 * xN n B j := mul_nonneg (by positivity) hxj_pos.le
          rw [show f 0 * f 1 * (xN n B j) ^ 2 = (f 0 * xN n B j) * (f 1 * xN n B j) by ring]
          nlinarith [hnb.1]
        have hmid_eq : ∏ m ∈ Finset.Ico 3 j, f m = ∏ m ∈ Finset.Ico 3 j, g m :=
          Finset.prod_congr rfl fun m hm ↦ by
            rw [Finset.mem_Ico] at hm; dsimp only [f, g]; rw [abs_sub_comm,
              abs_of_pos (sub_pos.mpr (hsm (by omega))), abs_of_pos (sub_pos.mpr (hsm hm.2))]
        rw [hmid_eq, show f 0 * (f 1 * ((∏ m ∈ Finset.Ico 3 j, g m) *
            ∏ l ∈ Finset.Ico (j + 1) (K + 3), f l)) * (xN n B j) ^ 2 =
            (f 0 * f 1 * (xN n B j) ^ 2) * (∏ l ∈ Finset.Ico (j + 1) (K + 3), f l) *
              ∏ m ∈ Finset.Ico 3 j, g m by ring]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul hfac1 htail
          (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity))
          (Finset.prod_nonneg fun m hm ↦ (hmid_bd m hm).1)).trans_eq (by ring)
      have hsq : |fBW n B K j| * (xN n B j) ^ 2 ≤ 8 * ((n * B : ℕ) : ℝ) ^ 2 :=
        (hbase.trans (mul_le_mul_of_nonneg_left (Finset.prod_le_one₀
          (fun m hm ↦ (hmid_bd m hm).1) (fun m hm ↦ (hmid_bd m hm).2))
          (by positivity))).trans_eq (mul_one _)
      rcases le_or_gt M 2 with hM2 | hM3
      · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hxj_ge1 hM2) (abs_nonneg _)).trans
          (hsq.trans ((show _ ≤ binaryDecayConstLarge n B M by simp [hM2]).trans
            (le_max_right _ _)))
      · have hM2 : ¬ M ≤ 2 := by omega
        set L := binaryDecayL B M
        have hLrg {z : ℝ} (hz : z ≤ max ((xN n B (L + 2)) ^ (M - 2)) ((2 : ℝ) ^ L)) :
            8 * ((n * B : ℕ) : ℝ) ^ 2 * z ≤ binaryDecayConst n B M :=
          (show _ ≤ binaryDecayConstLarge n B M by
            simp only [binaryDecayConstLarge_apply, hM2, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left hz (by positivity)).trans (le_max_right _ _)
        rcases le_or_gt j (L + 2) with hjL | hjL
        · rw [show (xN n B j) ^ M = (xN n B j) ^ 2 * (xN n B j) ^ (M - 2) by
            rw [← pow_add]; congr 1; omega, ← mul_assoc]
          exact (mul_le_mul hsq (pow_le_pow_left₀ hxj_pos.le (hsm.monotone hjL) _)
            (by positivity) (by positivity)).trans (hLrg (le_max_left _ _))
        · let y := xN n B (j - 1); have hy_ge1 := binaryNode_ge_one hn hB (j - 1)
          have hy_pos := binaryNode_pos hn hB (j - 1)
          have hxj_eq : xN n B j = y ^ B := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega]
            exact binaryNode_succ_eq_pow (by omega)
          have hmid_sub : ∏ m ∈ Finset.Ico 3 j, g m ≤ ∏ m ∈ Finset.Ico (j - L) j, g m :=
            Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.Ico_subset_Ico (by omega) le_rfl)
              (fun m hm ↦ (hmid_bd m hm).1) fun m hm _ ↦ (hmid_bd m hm).2
          have hmid_pow :
              (∏ m ∈ Finset.Ico (j - L) j, g m) * y ^ ((B - 1) * L) ≤ (2 : ℝ) ^ L := by
            rw [show y ^ ((B - 1) * L) = ∏ _m ∈ Finset.Ico (j - L) j, y ^ (B - 1) by
                rw [Finset.prod_const, Nat.card_Ico, show j - (j - L) = L by omega, pow_mul],
              ← Finset.prod_mul_distrib]
            refine (Finset.prod_le_prod₀ (g := fun _ ↦ (2 : ℝ)) (fun m hm ↦ mul_nonneg
              (hmid_bd m (Finset.Ico_subset_Ico (by omega) le_rfl hm)).1 (by positivity))
              fun m hm ↦ ?_).trans_eq
              (by rw [Finset.prod_const, Nat.card_Ico, show j - (j - L) = L by omega])
            rw [Finset.mem_Ico] at hm
            have hmy : xN n B m ≤ y := hsm.monotone (by omega : m ≤ j - 1)
            have h2y : 2 * y ≤ y ^ B := hxj_eq ▸ (two_mul_le_binaryNode_succ hn hB
              (by omega : 3 ≤ j - 1)).trans_eq (by congr 1; omega)
            have hden : 0 < y ^ B - xN n B m := hxj_eq ▸ sub_pos.mpr (hsm hm.2)
            dsimp only [g]; rw [hxj_eq, div_mul_eq_mul_div, div_le_iff₀ hden]
            have hyB : y * y ^ (B - 1) = y ^ B := by
              conv_rhs => rw [show B = (B - 1) + 1 by omega, pow_succ']
            nlinarith [binaryNode_pos hn hB 2, pow_nonneg hy_pos.le (B - 1)]
          have hexp_ineq : B * M ≤ 2 * B + (B - 1) * L := by
            have h1B : 0 < 1 - (B : ℝ)⁻¹ := by
              rw [sub_pos, inv_lt_one_iff₀]; right; linarith [hnb.2.1]
            have hceil : ((M : ℝ) - 2) ≤ (L : ℝ) * (1 - (B : ℝ)⁻¹) :=
              (div_le_iff₀ h1B).mp (Nat.le_ceil _)
            have hmul := mul_le_mul_of_nonneg_right hceil (by positivity : (0 : ℝ) ≤ B)
            rw [show (L : ℝ) * (1 - (B : ℝ)⁻¹) * (B : ℝ) = (L : ℝ) * ((B : ℝ) - 1) by
              field_simp] at hmul
            exact mod_cast (by push_cast [Nat.cast_sub (by omega : 1 ≤ B)]; linarith :
              ((B * M : ℕ) : ℝ) ≤ ((2 * B + (B - 1) * L : ℕ) : ℝ))
          have hpowM : (xN n B j) ^ M ≤ (xN n B j) ^ 2 * y ^ ((B - 1) * L) := by
            rw [hxj_eq, ← pow_mul, ← pow_mul, show B * 2 = 2 * B by ring, ← pow_add]
            exact pow_le_pow_right₀ hy_ge1 hexp_ineq
          have hstep : |fBW n B K j| * ((xN n B j) ^ 2 * y ^ ((B - 1) * L)) ≤
              8 * ((n * B : ℕ) : ℝ) ^ 2 * ((∏ m ∈ Finset.Ico (j - L) j, g m) *
                y ^ ((B - 1) * L)) := by
            rw [← mul_assoc, ← mul_assoc]; exact mul_le_mul_of_nonneg_right
              (hbase.trans (mul_le_mul_of_nonneg_left hmid_sub (by positivity))) (by positivity)
          exact ((mul_le_mul_of_nonneg_left hpowM (abs_nonneg _)).trans hstep).trans
            ((mul_le_mul_of_nonneg_left hmid_pow (by positivity)).trans (hLrg (le_max_right _ _)))
  · rw [finiteBinaryWeight_of_gt (by omega), abs_zero, zero_mul]
    exact (by positivity : 0 ≤ 2 * (n : ℝ)).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))

/-! ### Limiting Barycentric Weights `binaryWeight` and Convergence -/

/-- Limiting barycentric weight `w_j := lim_{K → ∞} w_j^{(n, K)}`. -/
noncomputable def binaryWeight (n B j : ℕ) : ℝ :=
  limUnder Filter.atTop (fun K ↦ finiteBinaryWeight n B K j)
theorem binaryWeight_def (n B : ℕ) : binaryWeight n B = fun j ↦
    limUnder Filter.atTop (fun K ↦ finiteBinaryWeight n B K j) := by rfl
@[simp, grind =] theorem binaryWeight_apply (n B j : ℕ) :
    binaryWeight n B j = limUnder Filter.atTop (fun K ↦ finiteBinaryWeight n B K j) := by rfl
private lemma exists_tendsto_finiteBinaryWeight {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (j : ℕ) :
    ∃ r > 0, Filter.Tendsto (fun K ↦ fBW n B K j) Filter.atTop (nhds ((-1 : ℝ) ^ j * r)) := by
  have hsm := strictMono_binaryNode hn hB; let a : ℕ → ℝ := fun K ↦ (-1 : ℝ) ^ j * fBW n B K j
  have ha_succ (K : ℕ) (hK : j ≤ K + 2) :
      a (K + 1) = a K * ((xN n B (K + 3) - xN n B 2) / (xN n B (K + 3) - xN n B j)) := by
    dsimp only [a]; rw [finiteBinaryWeight_succ hK, ← mul_assoc]; congr 1
    rw [← neg_sub _ (xN n B 2), ← neg_sub _ (xN n B j), neg_div_neg_eq]
  suffices h : ∃ r > 0, Filter.Tendsto a Filter.atTop (nhds r) by
    obtain ⟨r, hr, ht⟩ := h; refine ⟨r, hr, (ht.const_mul ((-1 : ℝ) ^ j)).congr fun K ↦ ?_⟩
    dsimp only [a]; rw [← mul_assoc, ← mul_pow]; norm_num
  rcases le_or_gt j 2 with hj2 | hj2
  · have hanti : Antitone a := antitone_nat_of_succ_le fun K ↦ by
      rw [ha_succ K (by omega)]
      have hpos := neg_one_pow_mul_finiteBinaryWeight_pos hn hB (K := K) (j := j) (by omega)
      exact (mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (sub_le_sub_left (hsm.monotone hj2) _)
        (sub_nonneg.mpr (hsm (by omega : j < K + 3)).le)) hpos.le).trans_eq (mul_one _)
    have h1le (K : ℕ) : 1 ≤ a K := by
      dsimp only [a]; rw [← abs_finiteBinaryWeight_eq hn hB (by omega)]
      rcases eq_or_lt_of_le hj2 with rfl | hjlt
      · rw [finiteBinaryWeight_two hn hB K, abs_one]
      · refine (?_ : (1 : ℝ) ≤ if j = 1 then (n : ℝ) else 1).trans (lt_two_bounds hn hB hjlt).1
        split_ifs <;> [exact mod_cast (by omega : 1 ≤ n); exact le_rfl]
    have ht := tendsto_atTop_ciInf hanti ⟨1, by rintro _ ⟨K, rfl⟩; exact h1le K⟩
    exact ⟨_, lt_of_lt_of_le zero_lt_one (ge_of_tendsto ht (Eventually.of_forall h1le)), ht⟩
  · let b : ℕ → ℝ := fun d ↦ a (j - 2 + d)
    have hmono : Monotone b := monotone_nat_of_le_succ fun d ↦ by
      dsimp only [b]; rw [show j - 2 + (d + 1) = (j - 2 + d) + 1 by omega, ha_succ _ (by omega)]
      have hpos := neg_one_pow_mul_finiteBinaryWeight_pos hn hB (K := j - 2 + d) (j := j)
        (by omega)
      exact (mul_one (a (j - 2 + d))).symm.trans_le (mul_le_mul_of_nonneg_left ((one_le_div
        (sub_pos.mpr (hsm (by omega)))).mpr (sub_le_sub_left (hsm hj2).le _)) hpos.le)
    have hbdd : BddAbove (Set.range b) := ⟨binaryDecayConst n B 1 / (xN n B j) ^ 1, by
      rintro _ ⟨d, rfl⟩; dsimp only [b, a]; rw [← abs_finiteBinaryWeight_eq hn hB (by omega)]
      exact abs_finiteBinaryWeight_le_decay hn hB le_rfl _ j⟩
    have htb := tendsto_atTop_ciSup hmono hbdd; have hb0 : 0 < b 0 := by
      simpa [b, a] using neg_one_pow_mul_finiteBinaryWeight_pos hn hB (j := j) (by omega)
    refine ⟨_, lt_of_lt_of_le hb0 (ge_of_tendsto htb
      (Eventually.of_forall fun d ↦ hmono d.zero_le)),
      (htb.comp (tendsto_sub_atTop_nat (j - 2))).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (j - 2)] with K hK; simp [b, Nat.add_sub_of_le hK]
/-- Convergence of `finiteBinaryWeight n B K j` as `K → ∞` to `binaryWeight n B j`. -/
theorem tendsto_finiteBinaryWeight {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (j : ℕ) :
    Filter.Tendsto (fun K ↦ finiteBinaryWeight n B K j) Filter.atTop
      (nhds (binaryWeight n B j)) := by
  obtain ⟨r, _, hr⟩ := exists_tendsto_finiteBinaryWeight hn hB j
  rw [binaryWeight_apply, hr.limUnder_eq]; exact hr
/-- Normalization `binaryWeight n B 2 = 1` for `3 ≤ n` and `3 ≤ B`. -/
theorem binaryWeight_two {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) : binaryWeight n B 2 = 1 :=
  tendsto_nhds_unique (tendsto_finiteBinaryWeight hn hB 2) <|
    (by simp_rw [finiteBinaryWeight_two hn hB]; exact tendsto_const_nhds)
/-- Strict alternating sign property `0 < (-1)^j * binaryWeight n B j` for all `j : ℕ`. -/
theorem neg_one_pow_mul_binaryWeight_pos {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (j : ℕ) :
    0 < (-1 : ℝ) ^ j * binaryWeight n B j := by
  obtain ⟨r, hr_pos, hr⟩ := exists_tendsto_finiteBinaryWeight hn hB j
  rw [binaryWeight_apply, hr.limUnder_eq, ← mul_assoc, ← mul_pow]; simpa using hr_pos
/-- Absolute value identity `|binaryWeight n B j| = (-1)^j * binaryWeight n B j`. -/
theorem abs_binaryWeight_eq {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (j : ℕ) :
    |binaryWeight n B j| = (-1 : ℝ) ^ j * binaryWeight n B j := by
  have h1 := abs_of_pos (neg_one_pow_mul_binaryWeight_pos hn hB j)
  rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h1
/-- `binaryWeight n B j > 0` if and only if `j` is even. -/
theorem binaryWeight_pos_iff_even {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (j : ℕ) :
    0 < binaryWeight n B j ↔ Even j := by
  have h := neg_one_pow_mul_binaryWeight_pos hn hB j; rcases Nat.even_or_odd j with he | ho
  · rw [Even.neg_one_pow he, one_mul] at h; exact ⟨fun _ ↦ he, fun _ ↦ h⟩
  · rw [Odd.neg_one_pow ho] at h
    exact ⟨fun h0 ↦ by linarith, fun h' ↦ absurd h' (Nat.not_even_iff_odd.mpr ho)⟩
/-- `binaryWeight n B j < 0` if and only if `j` is odd. -/
theorem binaryWeight_neg_iff_odd {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (j : ℕ) :
    binaryWeight n B j < 0 ↔ Odd j := by
  have h := neg_one_pow_mul_binaryWeight_pos hn hB j; rcases Nat.even_or_odd j with he | ho
  · rw [Even.neg_one_pow he] at h
    exact ⟨fun h0 ↦ by linarith, fun h' ↦ absurd h' (Nat.not_odd_iff_even.mpr he)⟩
  · rw [Odd.neg_one_pow ho] at h; exact ⟨fun _ ↦ ho, fun _ ↦ by linarith⟩
/-- Explicit atom upper bound `binaryWeight n B 0 ≤ 2 * n` for `3 ≤ n` and `3 ≤ B`. -/
theorem binaryWeight_zero_le {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    binaryWeight n B 0 ≤ 2 * (n : ℝ) := by
  rw [← abs_of_pos ((binaryWeight_pos_iff_even hn hB 0).mpr ⟨0, rfl⟩)]
  exact le_of_tendsto (tendsto_finiteBinaryWeight hn hB 0).abs
    (Eventually.of_forall fun K ↦ (lt_two_bounds hn hB (K := K) (j := 0) (by omega)).2)
/-- Explicit atom lower bound `n ≤ |binaryWeight n B 1|` for `3 ≤ n` and `3 ≤ B`. -/
theorem le_abs_binaryWeight_one {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    (n : ℝ) ≤ |binaryWeight n B 1| := ge_of_tendsto (tendsto_finiteBinaryWeight hn hB 1).abs
  (Eventually.of_forall fun K ↦ (lt_two_bounds hn hB (K := K) (j := 1) (by omega)).1)
/-- All-moment decay bound `|w_j| ≤ C_M / x_j^M` for every `M ≥ 1` and `j : ℕ`. -/
theorem abs_binaryWeight_le_decay {n B M : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (hM : 1 ≤ M) (j : ℕ) :
    |binaryWeight n B j| ≤ binaryDecayConst n B M / (binaryNode n B j) ^ M :=
  le_of_tendsto (tendsto_finiteBinaryWeight hn hB j).abs
    (Eventually.of_forall fun K ↦ abs_finiteBinaryWeight_le_decay hn hB hM K j)
/-- Explicit value `binaryDecayConst n B 2 = 8 (n B)^2` for `3 ≤ n` and `3 ≤ B`. -/
theorem binaryDecayConst_two {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    binaryDecayConst n B 2 = 8 * ((n * B : ℕ) : ℝ) ^ 2 := by
  rw [binaryDecayConst_apply, binaryDecayConstSmall_apply, binaryDecayConstLarge_apply]
  simp only [Nat.reduceLeDiff, ↓reduceIte]
  have hn3 : (3 : ℝ) ≤ n := mod_cast hn; have hB3 : (3 : ℝ) ≤ B := mod_cast hB
  have hnb : ((n * B : ℕ) : ℝ) = (n : ℝ) * B := Nat.cast_mul n B
  have h1 : 2 * (n : ℝ) * B ^ 2 ≤ ((n * B : ℕ) : ℝ) ^ 2 := by nlinarith
  have h0 : 2 * (n : ℝ) ≤ 2 * (n : ℝ) * (B : ℝ) ^ 2 := by nlinarith
  exact max_eq_right (max_le (max_le (h0.trans (h1.trans (by nlinarith)))
    (h1.trans (by nlinarith))) (by nlinarith))
/-- Quadratic weight decay `|w_j| ≤ 8 (n B)^2 / x_j^2` for all `j : ℕ`. -/
theorem abs_binaryWeight_le_sq {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (j : ℕ) :
    |binaryWeight n B j| ≤ 8 * ((n * B : ℕ) : ℝ) ^ 2 / (binaryNode n B j) ^ 2 :=
  binaryDecayConst_two hn hB ▸ abs_binaryWeight_le_decay hn hB (M := 2) (by omega) j

/-! ### All-Moment Infinite Signed Annihilation -/

private lemma norm_mul_pow_le_decay_inv_sq {n B s j : ℕ} {w : ℝ} (hn : 3 ≤ n) (hB : 3 ≤ B)
    (hw : |w| ≤ binaryDecayConst n B (s + 2) / (xN n B j) ^ (s + 2)) :
    ‖w * (xN n B j) ^ s‖ ≤ binaryDecayConst n B (s + 2) * ((xN n B j) ^ 2)⁻¹ := by
  have hx := binaryNode_pos hn hB j; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hx s)]
  exact (mul_le_mul_of_nonneg_right hw (by positivity)).trans_eq (by rw [pow_add]; field_simp)
/-- Absolute summability of `j ↦ binaryWeight n B j * (binaryNode n B j) ^ s`. -/
theorem summable_binaryWeight_mul_pow {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (s : ℕ) :
    Summable (fun j : ℕ ↦ binaryWeight n B j * (binaryNode n B j) ^ s) :=
  Summable.of_norm_bounded ((summable_inv_sq_binaryNode hn hB).mul_left _) fun j ↦
    norm_mul_pow_le_decay_inv_sq hn hB (abs_binaryWeight_le_decay hn hB (M := s + 2) (by omega) j)
/-- Infinite-support signed moment annihilation `∑' j, w_j x_j^s = 0` for every `s : ℕ`. -/
theorem tsum_binaryWeight_mul_pow_eq_zero {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) (s : ℕ) :
    (∑' j : ℕ, binaryWeight n B j * (binaryNode n B j) ^ s) = 0 := by
  have ht := tendsto_tsum_of_dominated_convergence (𝓕 := Filter.atTop)
    (f := fun K j : ℕ ↦ fBW n B K j * (xN n B j) ^ s)
    (g := fun j : ℕ ↦ binaryWeight n B j * (xN n B j) ^ s)
    (bound := fun j : ℕ ↦ binaryDecayConst n B (s + 2) * ((xN n B j) ^ 2)⁻¹)
    ((summable_inv_sq_binaryNode hn hB).mul_left _)
    (fun j ↦ (tendsto_finiteBinaryWeight hn hB j).mul_const _)
    (Eventually.of_forall fun K j ↦ norm_mul_pow_le_decay_inv_sq hn hB
      (abs_finiteBinaryWeight_le_decay hn hB (M := s + 2) (by omega) K j))
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop s] with K hK; symm
  refine (tsum_eq_sum fun j hj ↦ ?_).trans (finiteBinaryWeight_annihilation hn hB K (by omega))
  rw [Finset.mem_range] at hj; rw [finiteBinaryWeight_of_gt (by omega), zero_mul]

end Papers.arxiv_2609_31090
