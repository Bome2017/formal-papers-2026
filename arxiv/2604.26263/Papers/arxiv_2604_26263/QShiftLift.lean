module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangjin Lee, Sangkook Choi, "qSHIFT: An
   Adaptive Sampling Protocol for Higher-Order Quantum Simulation", arXiv:2604.26263,
   https://arxiv.org/abs/2604.26263. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26263.Defs
public import Papers.arxiv_2604_26263.NoncommFPS

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Banach-Algebra Lifting of `NoncommFPS` to Heisenberg Conjugation

Bridges the algebraic formal power series ring `NoncommFPS L` to convergent Heisenberg-picture
operator expansions on any complete complex normed ring `A` (in particular bounded linear
operators `E →L[ℂ] E` on a complex Hilbert space).

For any outer-to-inner index list `s : List (Fin L)`, the unitary operator
`H.outerSeqOp N t s = H.seqOp N t s.reverse` conjugates any observable `Q` via
`heisenbergConj (H.outerSeqOp N t s) Q = seqConjCLM H.terms s (t * H.totalWeight / N) Q`,
which expands as the absolutely convergent series
`∑' d, ((Complex.I * τ) ^ d) • evalFPSDeg H.terms (expSeq s) d Q`
with an explicit non-asymptotic remainder bound at every order `m ≥ 1`.

## Main definitions

* `Papers.arxiv_2604_26263.HamiltonianSum.outerSeqOp`: unitary sequence ordered so that the head
  of `s` acts outermost under Heisenberg conjugation.
* `Papers.arxiv_2604_26263.evalWordCLM`: product `ad_{H_{w_1}} ∘ ⋯ ∘ ad_{H_{w_d}}` of adjoint
  derivations along a word `w`.
* `Papers.arxiv_2604_26263.evalFPSDeg`: degree-`d` homogeneous evaluation of `f : NoncommFPS L`
  as a bounded linear operator `A →L[ℂ] A`.
* `Papers.arxiv_2604_26263.seqConjCLM`: ordered product of `exp(i τ ad_{H_{s_j}})`.

## Main results

* `Papers.arxiv_2604_26263.evalFPSDeg_fpsMul`: Cauchy-product multiplicativity of `evalFPSDeg`.
* `Papers.arxiv_2604_26263.evalFPSDeg_expGen`, `evalFPSDeg_expTarget`: exact evaluation of
  exponential generators and ideal target exponentials.
* `Papers.arxiv_2604_26263.heisenbergConj_outerSeqOp_eq_seqConjCLM`: exact conjugation identity.
* `Papers.arxiv_2604_26263.seqConjCLM_eq_tsum`: exact convergent series expansion of `seqConjCLM`.
* `Papers.arxiv_2604_26263.norm_seqConjCLM_sub_partialSum_le`: explicit degree-`m` remainder
  bound for any sequence `s` and any `m ≥ 1`.
-/

public section

namespace Papers.arxiv_2604_26263

open scoped BigOperators Topology

/-! ### Outer-to-inner unitary sequences -/

namespace HamiltonianSum

/-- Unitary sequence `V_{s_m} ⋯ V_{s_1}` associated with an outer-to-inner list `s = [s_1, …, s_m]`,
so that under Heisenberg conjugation `V† Q V = V_{s_1}† ⋯ V_{s_m}† Q V_{s_m} ⋯ V_{s_1}` the head
`s_1` acts outermost (`main.tex:166, 693`). -/
noncomputable def outerSeqOp {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [Star B] {L : ℕ}
    (H : HamiltonianSum B L) (N : ℕ) (t : ℝ) (s : List (Fin L)) : B :=
  H.seqOp N t s.reverse

@[simp]
theorem outerSeqOp_nil {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [Star B] {L : ℕ}
    (H : HamiltonianSum B L) (N : ℕ) (t : ℝ) :
    H.outerSeqOp N t [] = 1 := by
  simp [outerSeqOp]

theorem outerSeqOp_cons {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [Star B] {L : ℕ}
    (H : HamiltonianSum B L) (N : ℕ) (t : ℝ) (i : Fin L) (s : List (Fin L)) :
    H.outerSeqOp N t (i :: s) = H.outerSeqOp N t s * H.poolOp N t i := by
  simp [outerSeqOp, seqOp_append]

theorem outerSeqOp_append {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [Star B] {L : ℕ}
    (H : HamiltonianSum B L) (N : ℕ) (t : ℝ) (s₁ s₂ : List (Fin L)) :
    H.outerSeqOp N t (s₁ ++ s₂) = H.outerSeqOp N t s₂ * H.outerSeqOp N t s₁ := by
  simp [outerSeqOp, seqOp_append]

theorem outerSeqOp_mem_unitary {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [StarRing B]
    [ContinuousStar B] [CompleteSpace B] [StarModule ℂ B] {L : ℕ} (H : HamiltonianSum B L)
    (N : ℕ) (t : ℝ) (s : List (Fin L)) :
    H.outerSeqOp N t s ∈ unitary B := by
  induction s with
  | nil => rw [outerSeqOp_nil]; exact one_mem _
  | cons i s ih =>
    rw [outerSeqOp_cons, H.poolOp_eq]
    exact mul_mem ih (expUnitaryOp_mem_unitary (H.terms_selfAdjoint i) _)

end HamiltonianSum

/-! ### Word evaluation `evalWordCLM` and homogeneous degree evaluation `evalFPSDeg` -/

/-- Ordered product `ad_{H_{w_1}} ∘ ⋯ ∘ ad_{H_{w_d}}` of adjoint derivations along a word `w`. -/
noncomputable def evalWordCLM {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ}
    (H : Fin L → A) (w : List (Fin L)) : A →L[ℂ] A :=
  (w.map (fun i ↦ adCLM (H i))).prod

@[simp]
theorem evalWordCLM_nil {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ} (H : Fin L → A) :
    evalWordCLM H [] = 1 := by
  simp [evalWordCLM]

@[simp]
theorem evalWordCLM_cons {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ} (H : Fin L → A)
    (i : Fin L) (w : List (Fin L)) :
    evalWordCLM H (i :: w) = adCLM (H i) * evalWordCLM H w := by
  simp [evalWordCLM]

theorem evalWordCLM_append {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ} (H : Fin L → A)
    (w₁ w₂ : List (Fin L)) :
    evalWordCLM H (w₁ ++ w₂) = evalWordCLM H w₁ * evalWordCLM H w₂ := by
  simp [evalWordCLM]

theorem evalWordCLM_replicate {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ}
    (H : Fin L → A) (i : Fin L) (n : ℕ) :
    evalWordCLM H (List.replicate n i) = (adCLM (H i)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, evalWordCLM_cons, ih, pow_succ']

theorem norm_evalWordCLM_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ}
    (H : Fin L → A) {M : ℝ} (hM : ∀ i, ‖H i‖ ≤ M) (hM0 : 0 ≤ M) (w : List (Fin L)) :
    ‖evalWordCLM H w‖ ≤ (2 * M) ^ w.length := by
  induction w with
  | nil =>
    simp only [evalWordCLM_nil, List.length_nil, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | cons i w ih =>
    rw [evalWordCLM_cons, List.length_cons, pow_succ']
    calc
      ‖adCLM (H i) * evalWordCLM H w‖ ≤ ‖adCLM (H i)‖ * ‖evalWordCLM H w‖ := norm_mul_le _ _
      _ ≤ (2 * ‖H i‖) * (2 * M) ^ w.length :=
        mul_le_mul (norm_adCLM_le (H i)) ih (norm_nonneg _) (by positivity)
      _ ≤ (2 * M) * (2 * M) ^ w.length :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM i) (by positivity))
          (by positivity)

/-- Degree-`d` homogeneous evaluation of `f : NoncommFPS L` at generators `H : Fin L → A`:
`∑_{w : Fin d → Fin L} f(w) • ad_{H_{w_1}} ⋯ ad_{H_{w_d}}`. -/
noncomputable def evalFPSDeg {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ}
    (H : Fin L → A) (f : NoncommFPS L) (d : ℕ) : A →L[ℂ] A :=
  ∑ w : Fin d → Fin L, (f (List.ofFn w) : ℂ) • evalWordCLM H (List.ofFn w)

theorem evalFPSDeg_eq {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ}
    (H : Fin L → A) (f : NoncommFPS L) (d : ℕ) :
    evalFPSDeg H f d =
      ∑ w : Fin d → Fin L, (f (List.ofFn w) : ℂ) • evalWordCLM H (List.ofFn w) := by
  rfl

theorem evalFPSDeg_zero {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ} (H : Fin L → A)
    (d : ℕ) : evalFPSDeg H 0 d = 0 := by
  simp [evalFPSDeg]

theorem evalFPSDeg_add {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ} (H : Fin L → A)
    (f g : NoncommFPS L) (d : ℕ) :
    evalFPSDeg H (f + g) d = evalFPSDeg H f d + evalFPSDeg H g d := by
  simp only [evalFPSDeg, Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

theorem evalFPSDeg_sub {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ} (H : Fin L → A)
    (f g : NoncommFPS L) (d : ℕ) :
    evalFPSDeg H (f - g) d = evalFPSDeg H f d - evalFPSDeg H g d := by
  simp only [evalFPSDeg, Pi.sub_apply, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]

theorem evalFPSDeg_smul {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ} (H : Fin L → A)
    (c : ℝ) (f : NoncommFPS L) (d : ℕ) :
    evalFPSDeg H (c • f) d = (c : ℂ) • evalFPSDeg H f d := by
  simp only [evalFPSDeg, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul,
    ← Finset.smul_sum]

theorem evalFPSDeg_sum {A ι : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ} (H : Fin L → A)
    (s : Finset ι) (f : ι → NoncommFPS L) (d : ℕ) :
    evalFPSDeg H (∑ i ∈ s, f i) d = ∑ i ∈ s, evalFPSDeg H (f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalFPSDeg_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, evalFPSDeg_add, ih, Finset.sum_insert hi]

theorem evalFPSDeg_congr {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ} (H : Fin L → A)
    {f g : NoncommFPS L} {d : ℕ} (hfg : ∀ w : List (Fin L), w.length = d → f w = g w) :
    evalFPSDeg H f d = evalFPSDeg H g d := by
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hfg (List.ofFn w) (List.length_ofFn)]

theorem evalFPSDeg_fpsOne {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ} (H : Fin L → A)
    (d : ℕ) :
    evalFPSDeg H fpsOne d = if d = 0 then 1 else 0 := by
  cases d with
  | zero =>
    simp [evalFPSDeg, List.ofFn_zero]
  | succ d =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, evalFPSDeg]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    simp [fpsOne_apply]

/-- Exact Cauchy-product multiplicativity of `evalFPSDeg`. -/
theorem evalFPSDeg_fpsMul {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ} (H : Fin L → A)
    (f g : NoncommFPS L) (d : ℕ) :
    evalFPSDeg H (fpsMul f g) d =
      ∑ k ∈ Finset.range (d + 1), evalFPSDeg H f k * evalFPSDeg H g (d - k) := by
  simp only [evalFPSDeg, fpsMul_apply, List.length_ofFn, Complex.ofReal_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun w ↦ (fun j : Fin k ↦ w ⟨j.1, by omega⟩, fun j : Fin (d - k) ↦ w ⟨k + j.1, by omega⟩))
    (fun p i ↦ if hi : i.1 < k then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - k, by omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun w _ ↦ by
      funext i
      by_cases hi : i.1 < k
      · simp [hi]
      · simp only [hi, ↓reduceDIte]
        congr 1; ext; dsimp; omega)
    (fun p _ ↦ by
      ext j
      · simp [j.2]
      · have hnot : ¬ k + j.1 < k := by omega
        simp only [hnot, ↓reduceDIte]
        exact congr_arg (fun x : Fin (d - k) ↦ (p.2 x).val) (Fin.ext (by simp)))
    (fun w _ ↦ ?_)
  have htake : (List.ofFn w).take k = List.ofFn (fun j : Fin k ↦ w ⟨j.1, by omega⟩) := by
    refine List.ext_getElem (by simp [List.length_take, Nat.min_eq_left hkd]) fun i _ _ ↦ by simp
  have hdrop :
      (List.ofFn w).drop k = List.ofFn (fun j : Fin (d - k) ↦ w ⟨k + j.1, by omega⟩) := by
    refine List.ext_getElem (by simp [List.length_drop]) fun i _ _ ↦ by simp
  have happ : List.ofFn w =
      List.ofFn (fun j : Fin k ↦ w ⟨j.1, by omega⟩) ++
        List.ofFn (fun j : Fin (d - k) ↦ w ⟨k + j.1, by omega⟩) := by
    rw [← htake, ← hdrop, List.take_append_drop]
  rw [htake, hdrop, happ, evalWordCLM_append, Complex.ofReal_mul, mul_comm]

theorem evalFPSDeg_expGen {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ} (H : Fin L → A)
    (i : Fin L) (d : ℕ) :
    evalFPSDeg H (expGen i) d = ((d.factorial : ℂ)⁻¹) • (adCLM (H i)) ^ d := by
  rw [evalFPSDeg, Finset.sum_eq_single (fun _ : Fin d ↦ i)]
  · have hrep : List.ofFn (fun _ : Fin d ↦ i) = List.replicate d i := by
      refine List.ext_getElem (by simp) fun j _ _ ↦ by simp
    have hall : (List.replicate d i).all (· == i) = true := by simp
    simp only [hrep, expGen_apply, hall, ↓reduceIte, List.length_replicate, evalWordCLM_replicate]
    simp
  · intro w _ hw
    have hnotall : ((List.ofFn w).all (· == i)) = false := by
      cases h : (List.ofFn w).all (· == i) with
      | false => rfl
      | true =>
        exfalso
        apply hw
        funext j
        have hmem : w j ∈ List.ofFn w := List.mem_ofFn.mpr ⟨j, rfl⟩
        exact beq_iff_eq.mp (List.all_eq_true.mp h (w j) hmem)
    simp [expGen_apply, hnotall]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem evalFPSDeg_expTarget {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ}
    (H : Fin L → A) (x : Fin L → ℝ) (d : ℕ) :
    evalFPSDeg H (expTarget x) d =
      ((d.factorial : ℂ)⁻¹) • (adCLM (∑ i : Fin L, (x i : ℂ) • H i)) ^ d := by
  have hpow : ∀ n : ℕ,
      (adCLM (∑ i : Fin L, (x i : ℂ) • H i)) ^ n =
        ∑ w : Fin n → Fin L, (((List.ofFn w).map x).prod : ℂ) • evalWordCLM H (List.ofFn w) := by
    intro n
    induction n with
    | zero => simp [List.ofFn_zero]
    | succ n ih =>
      rw [pow_succ', ih, adCLM_sum]
      simp_rw [adCLM_smul]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [← Finset.sum_product']
      refine Finset.sum_nbij'
        (fun p ↦ Fin.cons p.1 p.2)
        (fun w ↦ (w 0, fun j : Fin n ↦ w j.succ))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun p _ ↦ by ext <;> simp)
        (fun w _ ↦ by
          funext j
          refine Fin.cases ?_ ?_ j <;> simp)
        (fun p _ ↦ ?_)
      simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.map_cons, List.prod_cons,
        Complex.ofReal_mul, evalWordCLM_cons]
  rw [hpow d, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [expTarget_apply, List.length_ofFn, Complex.ofReal_mul, mul_smul]
  simp

theorem norm_evalFPSDeg_expSeq_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ}
    (H : Fin L → A) {M : ℝ} (hM : ∀ i, ‖H i‖ ≤ M) (hM0 : 0 ≤ M) (s : List (Fin L)) (d : ℕ) :
    ‖evalFPSDeg H (expSeq s) d‖ ≤ (2 * M * (s.length : ℝ)) ^ d / (d.factorial : ℝ) := by
  induction s generalizing d with
  | nil =>
    rw [expSeq_nil, evalFPSDeg_fpsOne, List.length_nil, Nat.cast_zero, mul_zero]
    cases d with
    | zero =>
      simp only [↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      exact ContinuousLinearMap.norm_id_le
    | succ d => simp
  | cons i s ih =>
    rw [expSeq_cons, evalFPSDeg_fpsMul, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hgen : ∀ k : ℕ, ‖evalFPSDeg H (expGen i) k‖ ≤ (2 * M) ^ k / (k.factorial : ℝ) := by
      intro k
      rw [evalFPSDeg_expGen, norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      cases k with
      | zero =>
        simp only [pow_zero]
        exact ContinuousLinearMap.norm_id_le
      | succ k =>
        calc
          ‖(adCLM (H i)) ^ (k + 1)‖ ≤ ‖adCLM (H i)‖ ^ (k + 1) :=
            norm_pow_le' _ (Nat.succ_pos k)
          _ ≤ (2 * M) ^ (k + 1) :=
            pow_le_pow_left₀ (norm_nonneg _)
              (le_trans (norm_adCLM_le (H i)) (mul_le_mul_of_nonneg_left (hM i) (by positivity))) _
    calc
      ‖∑ k ∈ Finset.range (d + 1), evalFPSDeg H (expGen i) k * evalFPSDeg H (expSeq s) (d - k)‖
          ≤ ∑ k ∈ Finset.range (d + 1),
            ‖evalFPSDeg H (expGen i) k * evalFPSDeg H (expSeq s) (d - k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (d + 1),
            ((2 * M) ^ k / (k.factorial : ℝ)) *
              ((2 * M * (s.length : ℝ)) ^ (d - k) / ((d - k).factorial : ℝ)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact le_trans (norm_mul_le _ _)
          (mul_le_mul (hgen k) (ih (d - k)) (norm_nonneg _) (by positivity))
      _ = (2 * M * ((s.length : ℝ) + 1)) ^ d / (d.factorial : ℝ) := by
        have hbinom := add_pow (2 * M) (2 * M * (s.length : ℝ)) d
        have hsum_eq : 2 * M + 2 * M * (s.length : ℝ) = 2 * M * ((s.length : ℝ) + 1) := by ring
        rw [hsum_eq] at hbinom
        rw [hbinom, Finset.sum_div]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hch : (d.choose k : ℝ) * (k.factorial : ℝ) * ((d - k).factorial : ℝ) =
            (d.factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkd
        have hne_d : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        have hne_k : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hne_dk : ((d - k).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - k))
        field_simp [hne_d, hne_k, hne_dk]
        rw [← hch]
        ring

/-! ### Ordered conjugation operator `seqConjCLM` and convergent power series -/

/-- Ordered product `exp(i τ ad_{H_{s_1}}) ⋯ exp(i τ ad_{H_{s_m}})` as a bounded operator on `A`. -/
noncomputable def seqConjCLM {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ}
    (H : Fin L → A) (s : List (Fin L)) (τ : ℝ) : A →L[ℂ] A :=
  (s.map (fun i ↦ NormedSpace.exp ((Complex.I * (τ : ℂ)) • adCLM (H i)))).prod

@[simp]
theorem seqConjCLM_nil {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ} (H : Fin L → A)
    (τ : ℝ) : seqConjCLM H [] τ = 1 := by
  simp [seqConjCLM]

@[simp]
theorem seqConjCLM_cons {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ} (H : Fin L → A)
    (i : Fin L) (s : List (Fin L)) (τ : ℝ) :
    seqConjCLM H (i :: s) τ =
      NormedSpace.exp ((Complex.I * (τ : ℂ)) • adCLM (H i)) * seqConjCLM H s τ := by
  simp [seqConjCLM]

theorem seqConjCLM_append {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ} (H : Fin L → A)
    (s₁ s₂ : List (Fin L)) (τ : ℝ) :
    seqConjCLM H (s₁ ++ s₂) τ = seqConjCLM H s₁ τ * seqConjCLM H s₂ τ := by
  simp [seqConjCLM]

/-- Exact Heisenberg-conjugation lifting identity:
`heisenbergConj (H.outerSeqOp N t s) Q = seqConjCLM H.terms s (t * H.totalWeight / N) Q`. -/
theorem heisenbergConj_outerSeqOp_eq_seqConjCLM {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [StarRing A] [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A] {L : ℕ}
    (H : HamiltonianSum A L) (N : ℕ) (t : ℝ) (s : List (Fin L)) (Q : A) :
    heisenbergConj (H.outerSeqOp N t s) Q =
      seqConjCLM H.terms s (t * H.totalWeight / (N : ℝ)) Q := by
  induction s generalizing Q with
  | nil => simp
  | cons i s ih =>
    rw [H.outerSeqOp_cons, heisenbergConj_mul, H.poolOp_eq,
      heisenbergConj_expUnitaryOp_eq_exp_ad (H.terms_selfAdjoint i), ih, seqConjCLM_cons,
      mul_apply_eq_comp]

theorem summable_norm_evalFPSDeg_expSeq {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {L : ℕ}
    (H : Fin L → A) (s : List (Fin L)) (τ : ℝ) :
    Summable fun d : ℕ ↦ ‖((Complex.I * (τ : ℂ)) ^ d) • evalFPSDeg H (expSeq s) d‖ := by
  set M : ℝ := ∑ i : Fin L, ‖H i‖
  have hM : ∀ i, ‖H i‖ ≤ M := fun i ↦
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (H j)) (Finset.mem_univ i)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ norm_nonneg (H j)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ ?_)
    (Real.summable_pow_div_factorial (2 * M * |τ| * (s.length : ℝ)))
  rw [norm_smul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    |τ| ^ d * ‖evalFPSDeg H (expSeq s) d‖
        ≤ |τ| ^ d * ((2 * M * (s.length : ℝ)) ^ d / (d.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (norm_evalFPSDeg_expSeq_le H hM hM0 s d) (by positivity)
    _ = (2 * M * |τ| * (s.length : ℝ)) ^ d / (d.factorial : ℝ) := by
      rw [← mul_div_assoc, ← mul_pow]; congr 2; ring

/-- Exact convergent series expansion of `seqConjCLM`:
`seqConjCLM H s τ = ∑' d, (i τ)^d • evalFPSDeg H (expSeq s) d`. -/
theorem seqConjCLM_eq_tsum {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {L : ℕ} (H : Fin L → A) (s : List (Fin L)) (τ : ℝ) :
    seqConjCLM H s τ =
      ∑' d : ℕ, ((Complex.I * (τ : ℂ)) ^ d) • evalFPSDeg H (expSeq s) d := by
  induction s with
  | nil =>
    rw [seqConjCLM_nil, expSeq_nil]
    symm
    rw [tsum_eq_single 0]
    · simp [evalFPSDeg_fpsOne]
    · intro d hd
      simp [evalFPSDeg_fpsOne, hd]
  | cons i s ih =>
    have hgen : NormedSpace.exp ((Complex.I * (τ : ℂ)) • adCLM (H i)) =
        ∑' d : ℕ, ((Complex.I * (τ : ℂ)) ^ d) • evalFPSDeg H (expGen i) d := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      refine tsum_congr fun d ↦ ?_
      rw [evalFPSDeg_expGen, smul_pow, smul_smul, smul_smul, mul_comm]
    have hsum_gen : Summable fun d : ℕ ↦
        ‖((Complex.I * (τ : ℂ)) ^ d) • evalFPSDeg H (expGen i) d‖ := by
      have h1 := summable_norm_evalFPSDeg_expSeq H [i] τ
      simpa [expSeq_cons, expSeq_nil, fpsMul_one_right] using h1
    have hsum_s := summable_norm_evalFPSDeg_expSeq H s τ
    rw [seqConjCLM_cons, hgen, ih,
      tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum_gen hsum_s]
    refine tsum_congr fun d ↦ ?_
    rw [expSeq_cons, evalFPSDeg_fpsMul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, Nat.add_sub_cancel' hkd]

/-- Explicit non-asymptotic degree-`m` Taylor remainder bound for `seqConjCLM` (`m ≥ 1`):
`‖seqConjCLM H s τ - ∑_{d < m} (i τ)^d • evalFPSDeg H (expSeq s) d‖ ≤
(2 M |τ| |s|)^m / m! · exp(2 M |τ| |s|)`. -/
theorem norm_seqConjCLM_sub_partialSum_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {L : ℕ} (H : Fin L → A) {M : ℝ} (hM : ∀ i, ‖H i‖ ≤ M) (hM0 : 0 ≤ M)
    (s : List (Fin L)) (τ : ℝ) {m : ℕ} :
    ‖seqConjCLM H s τ -
        ∑ d ∈ Finset.range m, ((Complex.I * (τ : ℂ)) ^ d) • evalFPSDeg H (expSeq s) d‖ ≤
      (2 * M * |τ| * (s.length : ℝ)) ^ m / (m.factorial : ℝ) *
        Real.exp (2 * M * |τ| * (s.length : ℝ)) := by
  set f : ℕ → (A →L[ℂ] A) := fun d ↦ ((Complex.I * (τ : ℂ)) ^ d) • evalFPSDeg H (expSeq s) d
  have hsn : Summable fun d ↦ ‖f d‖ := summable_norm_evalFPSDeg_expSeq H s τ
  have hs : Summable f := hsn.of_norm
  have hsplit := hs.sum_add_tsum_nat_add m
  rw [seqConjCLM_eq_tsum, ← hsplit, add_sub_cancel_left]
  set r : ℝ := 2 * M * |τ| * (s.length : ℝ)
  have hr : 0 ≤ r := by positivity
  have hle : ∀ k : ℕ, ‖f (k + m)‖ ≤ r ^ (m + k) / ((m + k).factorial : ℝ) := by
    intro k
    rw [Nat.add_comm k m]
    simp only [f, norm_smul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    calc
      |τ| ^ (m + k) * ‖evalFPSDeg H (expSeq s) (m + k)‖
          ≤ |τ| ^ (m + k) * ((2 * M * (s.length : ℝ)) ^ (m + k) / ((m + k).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (norm_evalFPSDeg_expSeq_le H hM hM0 s (m + k)) (by positivity)
      _ = r ^ (m + k) / ((m + k).factorial : ℝ) := by
        rw [← mul_div_assoc, ← mul_pow]; congr 2; simp only [r]; ring
  have hmaj : Summable fun k : ℕ ↦ r ^ (m + k) / ((m + k).factorial : ℝ) := by
    have h := (Real.summable_pow_div_factorial r).comp_injective (add_right_injective m)
    exact h.congr fun k ↦ by simp
  have hshift : Summable fun k : ℕ ↦ ‖f (k + m)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hmaj
  calc
    ‖∑' k : ℕ, f (k + m)‖ ≤ ∑' k : ℕ, ‖f (k + m)‖ := norm_tsum_le_tsum_norm hshift
    _ ≤ ∑' k : ℕ, r ^ (m + k) / ((m + k).factorial : ℝ) := hshift.tsum_le_tsum hle hmaj
    _ ≤ r ^ m / (m.factorial : ℝ) * Real.exp r := tsum_pow_div_factorial_tail_le hr m

/-- Exact convergent series expansion of ideal Heisenberg evolution `e^{i (m τ) ∑ y_j H_j} Q e^{-…}`
in terms of `evalFPSDeg H (expTarget (m • y))`. -/
theorem heisenbergConj_expUnitaryOp_eq_tsum_evalFPSDeg {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [StarRing A] [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A]
    {L : ℕ} [NeZero L] (H : HamiltonianSum A L) {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (t : ℝ) (Q : A) :
    heisenbergConj (expUnitaryOp H.totalOp ((m : ℝ) * t / (N : ℝ))) Q =
      (∑' d : ℕ, ((Complex.I * ((t * H.totalWeight / (N : ℝ) : ℝ) : ℂ)) ^ d) •
        evalFPSDeg H.terms (expTarget ((m : ℝ) • H.probWeight)) d) Q := by
  rw [heisenbergConj_expUnitaryOp_eq_exp_ad H.totalOp_isSelfAdjoint]
  congr 1
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hH_eq : ((Complex.I * (((m : ℝ) * t / (N : ℝ) : ℝ) : ℂ)) • adCLM H.totalOp) =
      (Complex.I * ((t * H.totalWeight / (N : ℝ) : ℝ) : ℂ)) •
        adCLM (∑ i : Fin L, ((((m : ℝ) • H.probWeight) i : ℝ) : ℂ) • H.terms i) := by
    have hsum : ∑ i : Fin L, ((((m : ℝ) • H.probWeight) i : ℝ) : ℂ) • H.terms i =
        (((m : ℝ) / H.totalWeight : ℝ) : ℂ) • H.totalOp := by
      rw [H.totalOp_eq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
      congr 1
      simp only [Pi.smul_apply, smul_eq_mul, HamiltonianSum.probWeight_eq]
      push_cast; ring
    rw [hsum, adCLM_smul, smul_smul]
    congr 1
    have hlam : (H.totalWeight : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt H.totalWeight_pos)
    have hNc : ((N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast
    field_simp [hlam, hNc]
  rw [hH_eq]
  refine tsum_congr fun d ↦ ?_
  rw [evalFPSDeg_expTarget, smul_pow, smul_smul, smul_smul, mul_comm]

/-- Explicit non-asymptotic degree-`p` Taylor remainder bound for ideal evolution (`p ≥ 1`):
`‖e^{i (m t / N) H} Q e^{-i (m t / N) H} - ∑_{d < p} (i τ)^d evalFPSDeg(expTarget(m • y), d) Q‖
≤ (2 M (m λ |t| / N))^p / p! · exp(2 M (m λ |t| / N)) · ‖Q‖`. -/
theorem norm_ideal_sub_partialSum_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [StarRing A] [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A] {L : ℕ} [NeZero L]
    (H : HamiltonianSum A L) {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (t : ℝ) (Q : A) {p : ℕ} (hp : 1 ≤ p) :
    ‖heisenbergConj (expUnitaryOp H.totalOp ((m : ℝ) * t / (N : ℝ))) Q -
        (∑ d ∈ Finset.range p,
          ((Complex.I * ((t * H.totalWeight / (N : ℝ) : ℝ) : ℂ)) ^ d) •
            evalFPSDeg H.terms (expTarget ((m : ℝ) • H.probWeight)) d) Q‖ ≤
      (2 * H.maxTermNorm * ((m : ℝ) * H.totalWeight * |t| / (N : ℝ))) ^ p / (p.factorial : ℝ) *
        Real.exp (2 * H.maxTermNorm * ((m : ℝ) * H.totalWeight * |t| / (N : ℝ))) * ‖Q‖ := by
  set X : A →L[ℂ] A := (Complex.I * (((m : ℝ) * t / (N : ℝ) : ℝ) : ℂ)) • adCLM H.totalOp
  have hH_eq : X = (Complex.I * ((t * H.totalWeight / (N : ℝ) : ℝ) : ℂ)) •
      adCLM (∑ i : Fin L, ((((m : ℝ) • H.probWeight) i : ℝ) : ℂ) • H.terms i) := by
    have hsum : ∑ i : Fin L, ((((m : ℝ) • H.probWeight) i : ℝ) : ℂ) • H.terms i =
        (((m : ℝ) / H.totalWeight : ℝ) : ℂ) • H.totalOp := by
      rw [H.totalOp_eq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]; congr 1
      simp only [Pi.smul_apply, smul_eq_mul, HamiltonianSum.probWeight_eq]
      push_cast; ring
    rw [hsum, adCLM_smul, smul_smul]
    simp only [X]
    congr 1
    have hlam : (H.totalWeight : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt H.totalWeight_pos)
    have hNc : ((N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast
    field_simp [hlam, hNc]
  have hpart :
      ∑ d ∈ Finset.range p, ((Complex.I * ((t * H.totalWeight / (N : ℝ) : ℝ) : ℂ)) ^ d) •
          evalFPSDeg H.terms (expTarget ((m : ℝ) • H.probWeight)) d =
        ∑ d ∈ Finset.range p, ((d.factorial : ℂ)⁻¹) • X ^ d := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hH_eq, evalFPSDeg_expTarget, smul_pow, smul_smul, smul_smul, mul_comm]
  rw [heisenbergConj_expUnitaryOp_eq_exp_ad H.totalOp_isSelfAdjoint, hpart, ← sub_apply]
  have hM0 : 0 ≤ H.maxTermNorm := H.maxTermNorm_nonneg
  have hlam0 : 0 ≤ H.totalWeight := H.totalWeight_nonneg
  have hnorm_H : ‖H.totalOp‖ ≤ H.totalWeight * H.maxTermNorm := by
    rw [H.totalOp_eq]
    calc
      ‖∑ i : Fin L, (H.weights i : ℂ) • H.terms i‖
          ≤ ∑ i : Fin L, ‖(H.weights i : ℂ) • H.terms i‖ := norm_sum_le _ _
      _ = ∑ i : Fin L, H.weights i * ‖H.terms i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (H.weights_pos i)]
      _ ≤ ∑ i : Fin L, H.weights i * H.maxTermNorm :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (H.norm_term_le_maxTermNorm i) (le_of_lt (H.weights_pos i))
      _ = H.totalWeight * H.maxTermNorm := by rw [← Finset.sum_mul, H.totalWeight_eq]
  have hX : ‖X‖ ≤ 2 * H.maxTermNorm * ((m : ℝ) * H.totalWeight * |t| / (N : ℝ)) := by
    simp only [X, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_mul, Nat.abs_cast]
    calc
      (m : ℝ) * |t| / (N : ℝ) * ‖adCLM H.totalOp‖
          ≤ (m : ℝ) * |t| / (N : ℝ) * (2 * ‖H.totalOp‖) :=
        mul_le_mul_of_nonneg_left (norm_adCLM_le _) (by positivity)
      _ ≤ (m : ℝ) * |t| / (N : ℝ) * (2 * (H.totalWeight * H.maxTermNorm)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hnorm_H (by positivity)) (by positivity)
      _ = 2 * H.maxTermNorm * ((m : ℝ) * H.totalWeight * |t| / (N : ℝ)) := by ring
  calc
    ‖(NormedSpace.exp X - ∑ d ∈ Finset.range p, ((d.factorial : ℂ)⁻¹) • X ^ d) Q‖
        ≤ ‖NormedSpace.exp X - ∑ d ∈ Finset.range p, ((d.factorial : ℂ)⁻¹) • X ^ d‖ * ‖Q‖ :=
      ContinuousLinearMap.le_opNorm _ Q
    _ ≤ (‖X‖ ^ p / (p.factorial : ℝ) * Real.exp ‖X‖) * ‖Q‖ :=
      mul_le_mul_of_nonneg_right (norm_exp_sub_partialSum_le X hp) (norm_nonneg Q)
    _ ≤ (2 * H.maxTermNorm * ((m : ℝ) * H.totalWeight * |t| / (N : ℝ))) ^ p / (p.factorial : ℝ) *
          Real.exp (2 * H.maxTermNorm * ((m : ℝ) * H.totalWeight * |t| / (N : ℝ))) * ‖Q‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg Q)
      exact mul_le_mul
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg X) hX p) (by positivity))
        (Real.exp_le_exp.mpr hX) (Real.exp_nonneg _) (by positivity)

end Papers.arxiv_2604_26263
