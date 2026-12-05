module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Arnal, F. Casas, J. L. Ruiz-Benito,
   "Error bounds for the truncated Baker--Campbell--Hausdorff and Zassenhaus formulas in unitary
   problems", arXiv:2607.07692 (v1), https://arxiv.org/abs/2607.07692. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2607_07692.LieExpressions
public import Papers.arxiv_2607_07692.MultiOperatorBCH
public import Papers.arxiv_2607_07692.UnitaryEstimates

import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Symmetric Baker--Campbell--Hausdorff Series and Explicit Terms

This module formalizes the three-operator symmetric generator setup and the symmetric
Baker--Campbell--Hausdorff (BCH) Lie polynomials `W_n(A, B)` from `arXiv:2607.07692v1` (Section 5),
including explicit Hall-basis formulas `W_1, ..., W_5` and sign symmetry `W_n(-A, -B) = (-1)^n W_n`.

## Main declarations

* `Papers.arxiv_2607_07692.symGen`, `Papers.arxiv_2607_07692.symGen_mem_skewAdjoint`,
  `Papers.arxiv_2607_07692.expProd_symGen`: three-operator symmetric splitting generator tuple.
* `Papers.arxiv_2607_07692.symBchWExpr`, `Papers.arxiv_2607_07692.symBchWExpr_deg`,
  `Papers.arxiv_2607_07692.symBchW`, `Papers.arxiv_2607_07692.symBchW_eq_multiBchPhi`,
  `Papers.arxiv_2607_07692.symBchW_mem_skewAdjoint`,
  `Papers.arxiv_2607_07692.symBchW_neg`: syntactic and evaluated symmetric BCH Lie polynomials.
* `Papers.arxiv_2607_07692.symBchW_one`, `Papers.arxiv_2607_07692.symBchW_two`,
  `Papers.arxiv_2607_07692.symBchW_three`, `Papers.arxiv_2607_07692.symBchW_four`,
  `Papers.arxiv_2607_07692.symBchW_five`: explicit symmetric BCH terms up to degree `5`.

## Source correspondence

* `BBCHZ.tex` Section 5 (`lines 688-707`): eq. `\label{sBCH1}` and explicit formulas `W_1..W_5`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07692

open NormedSpace
open scoped Nat

section SymmetricGenerator

/-- Symmetric three-operator generator tuple `![(1 / 2 : ℝ) • A, B, (1 / 2 : ℝ) • A]`. -/
noncomputable def symGen {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) : Fin 3 → 𝒜 :=
  ![(1 / 2 : ℝ) • A, B, (1 / 2 : ℝ) • A]

/-- Definitional equation for `symGen`. -/
theorem symGen_def {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    symGen A B = ![(1 / 2 : ℝ) • A, B, (1 / 2 : ℝ) • A] := by rw [symGen]

/-- Component evaluation of `symGen`. -/
@[simp]
theorem symGen_apply {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) (i : Fin 3) :
    symGen A B i = ![(1 / 2 : ℝ) • A, B, (1 / 2 : ℝ) • A] i := by rw [symGen_def]

/-- All components of `symGen A B` are skew-adjoint when `A` and `B` are skew-adjoint. -/
theorem symGen_mem_skewAdjoint {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [ContinuousStar 𝒜]
    [NormedAlgebra ℝ 𝒜] {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) :
    ∀ i : Fin 3, symGen A B i ∈ skewAdjoint 𝒜 := fun i => by
  fin_cases i <;> [exact smul_mem_skewAdjoint hA; exact hB; exact smul_mem_skewAdjoint hA]

/-- Ordered exponential product for `symGen A B` equals
`exp ((t / 2) • A) * (exp (t • B) * exp ((t / 2) • A))`. -/
theorem expProd_symGen {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜] (A B : 𝒜) (t : ℝ) :
    expProd (symGen A B) t = exp ((t / 2) • A) * (exp (t • B) * exp ((t / 2) • A)) := by
  have h0 : symGen A B 0 = (1 / 2 : ℝ) • A := by rw [symGen_def]; rfl
  have h1 : symGen A B 1 = B := by rw [symGen_def]; rfl
  have h2 : symGen A B 2 = (1 / 2 : ℝ) • A := by rw [symGen_def]; rfl
  rw [expProd_three, h2, h1, h0, smul_smul, mul_one_div]

end SymmetricGenerator

section SymmetricBCHSeries

private def transSymLie : MultiLieExpr 3 → ℚ × BinaryLieExpr
  | .gen 0 => (1 / 2, .genA)
  | .gen 1 => (1, .genB)
  | .gen 2 => (1 / 2, .genA)
  | .bracket e₁ e₂ =>
    let p₁ := transSymLie e₁; let p₂ := transSymLie e₂; (p₁.1 * p₂.1, .bracket p₁.2 p₂.2)

private theorem deg_transSymLie : ∀ e : MultiLieExpr 3, (transSymLie e).2.deg = e.deg
  | .gen 0 | .gen 1 | .gen 2 => by simp [transSymLie]
  | .bracket e₁ e₂ => by simp [transSymLie, deg_transSymLie e₁, deg_transSymLie e₂]

private theorem eval_transSymLie {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    ∀ e : MultiLieExpr 3,
      ((transSymLie e).1 : ℝ) • (transSymLie e).2.eval A B = e.eval (symGen A B)
  | .gen 0 | .gen 1 | .gen 2 => by simp [transSymLie]
  | .bracket e₁ e₂ => by
    have ih₁ := eval_transSymLie A B e₁; have ih₂ := eval_transSymLie A B e₂
    simp only [transSymLie, Rat.cast_mul, BinaryLieExpr.eval_bracket, MultiLieExpr.eval_bracket,
      ← ih₁, ← ih₂, mul_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]
    rw [smul_comm ((transSymLie e₁).1 : ℝ) ((transSymLie e₂).1 : ℝ)]

/-- Syntactic homogeneous degree-`n` Lie polynomial `W_n(A, B)` in the symmetric BCH series
(`BBCHZ.tex:692-698`). -/
def symBchWExpr (n : ℕ) : List (ℚ × BinaryLieExpr) :=
  (multiBchPhiExpr 3 n).map fun (c, e) => let p := transSymLie e; (c * p.1, p.2)

/-- Every Lie bracket tree in `symBchWExpr n` (`n ≥ 1`) has homogeneous degree `n`. -/
theorem symBchWExpr_deg {n : ℕ} (hn : 1 ≤ n) : ∀ p ∈ symBchWExpr n, p.2.deg = n := by
  intro p hp; rw [symBchWExpr] at hp
  rcases List.mem_map.mp hp with ⟨⟨c, e⟩, he, rfl⟩
  dsimp only; rw [deg_transSymLie, multiBchPhiExpr_deg 3 n hn (c, e) he]

/-- Homogeneous degree-`n` symmetric BCH operator `W_n(A, B)` (`BBCHZ.tex:692-706`). -/
noncomputable def symBchW {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (n : ℕ) (A B : 𝒜) : 𝒜 :=
  evalBinaryLieList (symBchWExpr n) A B

/-- Definitional equation for `symBchW`. -/
theorem symBchW_def {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (n : ℕ) (A B : 𝒜) :
    symBchW n A B = evalBinaryLieList (symBchWExpr n) A B := by rw [symBchW]

/-- Evaluation equation for `symBchW`. -/
@[simp]
theorem symBchW_apply {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (n : ℕ) (A B : 𝒜) :
    symBchW n A B = evalBinaryLieList (symBchWExpr n) A B := by rw [symBchW_def]

/-- Equivalence between `symBchW n A B` and `multiBchPhi (symGen A B) n`. -/
theorem symBchW_eq_multiBchPhi {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (n : ℕ) (A B : 𝒜) :
    symBchW n A B = multiBchPhi (symGen A B) n := by
  rw [symBchW_apply, symBchWExpr, evalBinaryLieList_def, multiBchPhi_apply,
    evalMultiLieList_def, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun ⟨c, e⟩ _ => ?_)
  dsimp only [Function.comp_def]; rw [Rat.cast_mul, mul_smul, eval_transSymLie]

/-- `symBchW n A B` is skew-adjoint whenever `A` and `B` are skew-adjoint. -/
theorem symBchW_mem_skewAdjoint {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [ContinuousStar 𝒜]
    [NormedAlgebra ℝ 𝒜] {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜)
    (n : ℕ) : symBchW n A B ∈ skewAdjoint 𝒜 := by
  rw [symBchW_eq_multiBchPhi]; exact multiBchPhi_mem_skewAdjoint (symGen_mem_skewAdjoint hA hB) n

private theorem eval_neg_neg_eq {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    ∀ e : BinaryLieExpr, e.eval (-A) (-B) = (-1 : ℝ) ^ e.deg • e.eval A B
  | .genA => by simp
  | .genB => by simp
  | .bracket e₁ e₂ => by
    rw [BinaryLieExpr.eval_bracket, eval_neg_neg_eq A B e₁, eval_neg_neg_eq A B e₂,
      BinaryLieExpr.deg_bracket, BinaryLieExpr.eval_bracket, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      mul_comm ((-1 : ℝ) ^ e₂.deg), ← pow_add, ← smul_sub]

/-- Sign symmetry `W_n(-A, -B) = (-1)^n W_n(A, B)` for `1 ≤ n`. -/
theorem symBchW_neg {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] {n : ℕ} (hn : 1 ≤ n) (A B : 𝒜) :
    symBchW n (-A) (-B) = (-1 : ℝ) ^ n • symBchW n A B := by
  rw [symBchW_apply, symBchW_apply, evalBinaryLieList_def, evalBinaryLieList_def]
  have hmap : ∀ L : List (ℚ × BinaryLieExpr), (∀ p ∈ L, p.2.deg = n) →
      (L.map fun p => (p.1 : ℝ) • p.2.eval (-A) (-B)).sum =
        (-1 : ℝ) ^ n • (L.map fun p => (p.1 : ℝ) • p.2.eval A B).sum := fun L hL => by
    induction L with
    | nil => simp
    | cons hd _ ih =>
      simp only [List.map_cons, List.sum_cons, smul_add]
      rw [ih fun q hq => hL q (List.mem_cons_of_mem hd hq),
        eval_neg_neg_eq A B hd.2, hL hd List.mem_cons_self, smul_comm]
  exact hmap _ (symBchWExpr_deg hn)

end SymmetricBCHSeries

section ExplicitFormulas

private theorem sum_range_eq_sum_range_ite {M : Type*} [AddCommMonoid M]
    {D N : ℕ} (hDN : D ≤ N) (f : ℕ → M) :
    ∑ i ∈ Finset.range D, f i = ∑ i ∈ Finset.range N, if i < D then f i else 0 := by
  rw [← Finset.sum_subset (Finset.range_mono hDN) (fun i _ h => by
    rw [Finset.mem_range] at h; simp [h])]
  exact Finset.sum_congr rfl fun i hi => by rw [Finset.mem_range] at hi; simp [hi]

private theorem sum_Icc_eq_sum_range_ite {M : Type*} [AddCommMonoid M]
    {a b N : ℕ} (hb : b < N) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc a b, f j = ∑ j ∈ Finset.range N, if a ≤ j ∧ j ≤ b then f j else 0 := by
  have hsub : Finset.Icc a b ⊆ Finset.range N := fun j hj =>
    Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega)
  rw [← Finset.sum_subset hsub (fun j _ h => by
    rw [Finset.mem_Icc] at h; simp [h])]
  exact Finset.sum_congr rfl fun j hj => by rw [Finset.mem_Icc] at hj; simp [hj]

private theorem poly_coeff_eq_zero {M : Type*} [AddCommGroup M] [Module ℝ M] :
    ∀ (K : ℕ) (c : ℕ → M), (∀ s : ℝ, ∑ r ∈ Finset.range K, s ^ r • c r = 0) → ∀ r < K, c r = 0
  | 0, _, _, _, hr => by omega
  | K + 1, c, hc, r, hr => by
    have hdiff : ∀ s : ℝ,
        ∑ j ∈ Finset.range K, s ^ j • (((2 : ℝ) ^ K - (2 : ℝ) ^ j) • c j) = 0 := fun s => by
      have h3 : (2 : ℝ) ^ K • (∑ j ∈ Finset.range (K + 1), s ^ j • c j) -
          ∑ j ∈ Finset.range (K + 1), (2 * s) ^ j • c j = 0 := by
        rw [hc s, hc (2 * s), smul_zero, sub_self]
      rw [Finset.smul_sum, Finset.sum_range_succ, Finset.sum_range_succ, add_sub_add_comm,
        ← Finset.sum_sub_distrib, (show (2 : ℝ) ^ K • (s ^ K • c K) - (2 * s) ^ K • c K = 0 by
          rw [mul_pow, smul_smul, sub_self]), add_zero] at h3
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h3
      simp only [mul_pow, smul_smul, ← sub_smul]; congr 1; ring
    have hlt : ∀ j < K, c j = 0 := fun j hj =>
      (smul_eq_zero.mp (poly_coeff_eq_zero K _ hdiff j hj)).resolve_left
        (sub_ne_zero.mpr (ne_of_gt (pow_lt_pow_right₀ (by norm_num) hj)))
    by_cases hreq : r = K
    · rw [hreq]; have h1 := hc 1
      rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj => by
        rw [hlt j (Finset.mem_range.mp hj), smul_zero])] at h1
      simpa using h1
    · exact hlt r (by omega)

private def IsPolyInS {𝒜 : Type*} [AddCommMonoid 𝒜] [Module ℝ 𝒜] (f : ℝ → 𝒜) : Prop :=
  ∃ (D : ℕ) (d : ℕ → 𝒜), ∀ s : ℝ, f s = ∑ i ∈ Finset.range D, s ^ i • d i

private theorem isPolyInS_const {𝒜 : Type*} [AddCommMonoid 𝒜] [Module ℝ 𝒜] (x : 𝒜) :
    IsPolyInS (fun _ : ℝ => x) := ⟨1, fun _ => x, fun _ => by simp⟩

private theorem isPolyInS_pow_smul {𝒜 : Type*} [AddCommMonoid 𝒜] [Module ℝ 𝒜] (k : ℕ)
    {f : ℝ → 𝒜} (hf : IsPolyInS f) : IsPolyInS (fun s => s ^ k • f s) := by
  rcases hf with ⟨D, d, hd⟩
  refine ⟨k + D, fun r => if k ≤ r then d (r - k) else 0, fun s => ?_⟩; dsimp only
  rw [Finset.sum_range_add, Finset.sum_eq_zero (fun r hr => by
    rw [Finset.mem_range] at hr; simp [show ¬(k ≤ r) by omega]), zero_add, hd s, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [smul_smul, pow_add]

private theorem isPolyInS_id_smul {𝒜 : Type*} [AddCommMonoid 𝒜] [Module ℝ 𝒜]
    {f : ℝ → 𝒜} (hf : IsPolyInS f) : IsPolyInS (fun s => s • f s) := by
  simpa only [pow_one] using isPolyInS_pow_smul 1 hf

private theorem isPolyInS_add {𝒜 : Type*} [AddCommMonoid 𝒜] [Module ℝ 𝒜] {f g : ℝ → 𝒜}
    (hf : IsPolyInS f) (hg : IsPolyInS g) : IsPolyInS (fun s => f s + g s) := by
  rcases hf with ⟨D₁, d₁, hd₁⟩; rcases hg with ⟨D₂, d₂, hd₂⟩
  refine ⟨max D₁ D₂, fun i => (if i < D₁ then d₁ i else 0) + (if i < D₂ then d₂ i else 0),
    fun s => ?_⟩; dsimp only
  rw [hd₁ s, hd₂ s, sum_range_eq_sum_range_ite (le_max_left D₁ D₂),
    sum_range_eq_sum_range_ite (le_max_right D₁ D₂), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [smul_add]; split_ifs <;> simp

private theorem isPolyInS_neg {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜] {f : ℝ → 𝒜}
    (hf : IsPolyInS f) : IsPolyInS (fun s => -f s) :=
  hf.elim fun D ⟨d, hd⟩ => ⟨D, fun i => -d i, fun s => by simp [hd s, Finset.sum_neg_distrib]⟩

private theorem isPolyInS_sub {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜] {f g : ℝ → 𝒜}
    (hf : IsPolyInS f) (hg : IsPolyInS g) : IsPolyInS (fun s => f s - g s) := by
  simpa [sub_eq_add_neg] using isPolyInS_add hf (isPolyInS_neg hg)

private theorem isPolyInS_smul {𝒜 : Type*} [AddCommMonoid 𝒜] [Module ℝ 𝒜] (c : ℝ)
    {f : ℝ → 𝒜} (hf : IsPolyInS f) : IsPolyInS (fun s => c • f s) :=
  hf.elim fun D ⟨d, hd⟩ => ⟨D, fun i => c • d i, fun s => by
    simp [hd s, Finset.smul_sum, smul_comm c]⟩

private theorem isPolyInS_mul {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] {f g : ℝ → 𝒜}
    (hf : IsPolyInS f) (hg : IsPolyInS g) : IsPolyInS (fun s => f s * g s) := by
  rcases hf with ⟨D, d, hd⟩
  have hconst : ∀ x : 𝒜, IsPolyInS (fun s => x * g s) := fun x =>
    hg.elim fun D' ⟨d', hd'⟩ => ⟨D', fun i => x * d' i, fun s => by
      simp [hd' s, Finset.mul_sum, Algebra.mul_smul_comm]⟩
  have haux : ∀ m : ℕ, IsPolyInS (fun s => (∑ i ∈ Finset.range m, s ^ i • d i) * g s) := by
    intro m; induction m with
    | zero => simpa using isPolyInS_const (0 : 𝒜)
    | succ k ih =>
      simp_rw [Finset.sum_range_succ, add_mul, Algebra.smul_mul_assoc]
      exact isPolyInS_add ih (isPolyInS_pow_smul k (hconst (d k)))
  exact (haux D).elim fun D' ⟨d', hd'⟩ => ⟨D', d', fun s => by dsimp only; rw [hd s]; exact hd' s⟩

private theorem poly_low_coeffs_eq_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    (m U : ℕ) (c b : ℕ → M) (rem : ℝ → M) (hrem : IsPolyInS rem)
    (heq : ∀ s : ℝ, (∑ r ∈ Finset.range m, s ^ r • c r) + s ^ m • rem s =
      ∑ j ∈ Finset.Icc m U, s ^ j • b j) : ∀ r < m, c r = 0 := by
  rcases hrem with ⟨D, d, hd⟩; let N := max (m + D) (U + 1)
  let f : ℕ → M := fun r => (if r < m then c r else 0) +
    (if m ≤ r ∧ r < m + D then d (r - m) else 0) - (if m ≤ r ∧ r ≤ U then b r else 0)
  have hzero : ∀ s : ℝ, ∑ r ∈ Finset.range N, s ^ r • f r = 0 := fun s => by
    have h2 : (∑ r ∈ Finset.range N, if m ≤ r ∧ r < m + D then s ^ r • d (r - m) else 0) =
        s ^ m • rem s := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : m + D ≤ N)) (fun r _ hr => by
        rw [Finset.mem_range] at hr; simp [show ¬(r < m + D) by omega])]
      rw [Finset.sum_range_add, Finset.sum_eq_zero (fun r hr => by
        rw [Finset.mem_range] at hr; simp [show ¬(m ≤ r) by omega]), zero_add, hd s,
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi => by
        rw [Finset.mem_range] at hi; simp [hi, smul_smul, pow_add]
    have hsplit : ∑ r ∈ Finset.range N, s ^ r • f r = (∑ r ∈ Finset.range m, s ^ r • c r) +
        s ^ m • rem s - ∑ j ∈ Finset.Icc m U, s ^ j • b j := by
      simp only [f, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_ite,
        smul_zero]
      rw [← sum_range_eq_sum_range_ite (by omega : m ≤ N), h2,
        ← sum_Icc_eq_sum_range_ite (by omega : U < N)]
    rw [hsplit, heq s, sub_self]
  intro r hr
  simpa [f, hr, show ¬(m ≤ r) by omega] using poly_coeff_eq_zero N f hzero r (by omega)

/-- Values `C_{1,0}, C_{2,0}, C_{2,n}` for the symmetric generator `symGen A B`. -/
theorem multiC_symGen_init {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    (multiC (Fin.init (symGen A B)) 0 = (1 / 2 : ℝ) • A + B) ∧
      (∀ n : ℕ, 1 ≤ n →
        multiC (Fin.init (symGen A B)) n = (1 / (2 * (n ! : ℝ))) • adPow B n A) := by
  refine ⟨by rw [multiC_zero_deg, Fin.sum_univ_two]; simp [Fin.init], fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [multiC_succ_succ, show Fin.init (symGen A B) (Fin.last 1) = B from rfl,
    Finset.sum_eq_single (m + 1)]
  · rw [Nat.sub_self, multiC_one_len, ite_eq_left_iff.mpr (fun h => absurd rfl h),
      show Fin.init (Fin.init (symGen A B)) 0 = (1 / 2 : ℝ) • A from rfl,
      adPow_smul_right, smul_smul]; congr 1; ring
  · intro j hj hne; rw [Finset.mem_range] at hj
    rw [multiC_one_len, ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
      adPow_zero_right, smul_zero]
  · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

private theorem multiC_symGen_eval {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    (multiC (symGen A B) 0 = A + B) ∧ (multiC (symGen A B) 1 = 0) ∧
      (multiC (symGen A B) 2 =
        -(1 / 8 : ℝ) • adPow A 2 B - (1 / 4 : ℝ) • adPow B 1 (A * B - B * A)) ∧
      (multiC (symGen A B) 3 = -(1 / 24 : ℝ) • adPow A 3 B -
        (1 / 8 : ℝ) • adPow A 1 (adPow B 1 (A * B - B * A)) -
        (1 / 12 : ℝ) • adPow B 2 (A * B - B * A)) ∧
      (multiC (symGen A B) 4 = -(1 / 128 : ℝ) • adPow A 4 B -
        (1 / 32 : ℝ) • adPow A 2 (adPow B 1 (A * B - B * A)) -
        (1 / 24 : ℝ) • adPow A 1 (adPow B 2 (A * B - B * A)) -
        (1 / 48 : ℝ) • adPow B 3 (A * B - B * A)) := by
  obtain ⟨hc0, hcn⟩ := multiC_symGen_init A B
  have hc1 := hcn 1 le_rfl; have hc2 := hcn 2 (by decide)
  have hc3 := hcn 3 (by decide); have hc4 := hcn 4 (by decide)
  have hlast : symGen A B (Fin.last 2) = (1 / 2 : ℝ) • A := rfl
  have hs0 : symGen A B 0 = (1 / 2 : ℝ) • A := by rw [symGen_def]; rfl
  have hs1 : symGen A B 1 = B := by rw [symGen_def]; rfl
  have hs2 : symGen A B 2 = (1 / 2 : ℝ) • A := by rw [symGen_def]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [multiC_zero_deg, Fin.sum_univ_three, hs0, hs1, hs2]; module
  · rw [multiC_succ_succ, hlast, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.zero_add, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, adPow_zero,
      Nat.sub_zero, hc1, Nat.factorial_one, adPow_succ, Nat.sub_self, hc0, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, mul_add, add_mul]; module
  · rw [multiC_succ_succ, hlast, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.sub_zero, hc2, hc1, Nat.sub_self, hc0, Nat.factorial, Nat.cast_one, div_one,
      adPow_succ, adPow_zero, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_add, add_mul,
      mul_sub, sub_mul, mul_assoc]; module
  · rw [multiC_succ_succ, hlast, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, hc3, hc2, hc1, Nat.sub_self, hc0, Nat.factorial, Nat.cast_one,
      div_one, adPow_succ, adPow_zero, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_add,
      add_mul, mul_sub, sub_mul, mul_assoc]; module
  · rw [multiC_succ_succ, hlast, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, hc4, hc3, hc2, hc1, Nat.sub_self, hc0, Nat.factorial, Nat.cast_one,
      div_one, adPow_succ, adPow_zero, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_add,
      add_mul, mul_sub, sub_mul, mul_assoc]; module

/-- Explicit first term `W_1(A, B) = A + B` (`BBCHZ.tex:701`). -/
theorem symBchW_one {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) : symBchW 1 A B = A + B := by
  have hres := multiBchResidual_two (0 : ℝ) (symGen A B)
  rw [multiBchResidual_apply] at hres
  simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton, Nat.zero_add, adPow_zero,
    multiBchTruncDeriv_apply] at hres
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, zero_smul, add_zero,
    one_smul, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)] at hres
  simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_smul, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, mul_zero, zero_smul, add_zero, Nat.factorial_one, div_one,
    ← symBchW_eq_multiBchPhi, (multiC_symGen_eval A B).1] at hres
  exact (sub_eq_zero.mp hres).symm

/-- Unconditional vanishing `W_2(A, B) = 0` (`BBCHZ.tex:697`). -/
theorem symBchW_two {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) : symBchW 2 A B = 0 := by
  have hres := multiBchResidual_two (1 : ℝ) (symGen A B)
  rw [multiBchResidual_apply] at hres
  simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton, Nat.zero_add, adPow_zero,
    multiBchTruncDeriv_apply] at hres
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, one_smul,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)] at hres
  simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_smul, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, Nat.factorial_one, div_one, ← symBchW_eq_multiBchPhi, symBchW_one,
    (multiC_symGen_eval A B).1, (multiC_symGen_eval A B).2.1, add_zero] at hres
  have h2 : (2 : ℝ) • symBchW 2 A B = 0 :=
    add_left_cancel (((sub_eq_zero.mp hres).symm).trans (add_zero _).symm)
  simpa [smul_smul] using congrArg ((1 / 2 : ℝ) • ·) h2

/-- Explicit third term `W_3(A, B) = -(1/24) [A, [A, B]] - (1/12) [B, [A, B]]`
(`BBCHZ.tex:702`). -/
theorem symBchW_three {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    symBchW 3 A B =
      -(1 / 24 : ℝ) • adPow A 2 B - (1 / 12 : ℝ) • adPow B 1 (A * B - B * A) := by
  let u₁ := symBchW 1 A B; let u₃ := symBchW 3 A B
  let cs := [multiC (symGen A B) 0 - u₁, multiC (symGen A B) 1,
    multiC (symGen A B) 2 - (3 : ℝ) • u₃]
  have hcoeff : ∀ s : ℝ, (∑ r ∈ Finset.range 3, s ^ r • (cs[r]?.getD 0)) +
      s ^ 3 • (-(u₁ * u₃ - u₃ * u₁)) =
      ∑ j ∈ Finset.Icc 3 ((3 - 1) * 3 - 2), s ^ j • multiBchResidualCoeff 3 (symGen A B) j := by
    intro s; have hres := multiBchResidual_eq_sum_Icc (N := 3) (m := 3) (by decide) s (symGen A B)
    rw [multiBchResidual_apply] at hres
    have hT : multiBchTrunc 3 s (symGen A B) = s • u₁ + s ^ 3 • u₃ := by
      rw [multiBchTrunc_apply, show Finset.Icc 1 3 = {1, 2, 3} by decide,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp only [← symBchW_eq_multiBchPhi, symBchW_two, smul_zero, zero_add, pow_one, u₁, u₃]
    have hTd : multiBchTruncDeriv 3 s (symGen A B) = u₁ + (3 * s ^ 2) • u₃ := by
      rw [multiBchTruncDeriv_apply, show Finset.Icc 1 3 = {1, 2, 3} by decide,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp only [← symBchW_eq_multiBchPhi, symBchW_two, smul_zero, zero_add, Nat.cast_one,
        Nat.sub_self, pow_zero, mul_one, one_smul, Nat.cast_ofNat, Nat.reduceSub, u₁, u₃]
    rw [hT, hTd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      show 3 - 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one] at hres
    simp only [Nat.zero_add, Nat.cast_one, div_one, one_smul, adPow_zero, Nat.factorial_one,
      adPow_succ, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_add, add_mul] at hres
    refine Eq.trans ?_ hres
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [cs, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; module
  have h2 := poly_low_coeffs_eq_zero 3 ((3 - 1) * 3 - 2) _ _ _
    (isPolyInS_const (-(u₁ * u₃ - u₃ * u₁))) hcoeff 2 (by decide)
  simp only [cs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    sub_eq_zero] at h2
  have hinv := congrArg ((1 / 3 : ℝ) • ·) h2.symm
  rw [smul_smul, show (1 / 3 : ℝ) * 3 = 1 by norm_num, one_smul,
    (multiC_symGen_eval A B).2.2.1] at hinv
  rw [show symBchW 3 A B = u₃ from rfl, hinv]; module

/-- Unconditional vanishing `W_4(A, B) = 0` (`BBCHZ.tex:697`). -/
theorem symBchW_four {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) : symBchW 4 A B = 0 := by
  let u₁ := symBchW 1 A B; let u₃ := symBchW 3 A B; let u₄ := symBchW 4 A B
  let P : ℝ → 𝒜 := fun s => u₁ + s ^ 2 • u₃ + s ^ 3 • u₄; let T : ℝ → 𝒜 := fun s => s • P s
  let T' : ℝ → 𝒜 := fun s => u₁ + (3 * s ^ 2) • u₃ + (4 * s ^ 3) • u₄
  let R₁ : ℝ → 𝒜 := fun s => (3 : ℝ) • (u₁ * u₄ - u₄ * u₁) + s ^ 2 • (u₃ * u₄ - u₄ * u₃)
  let Q₁ : ℝ → 𝒜 := fun s => (2 : ℝ) • (u₁ * u₃ - u₃ * u₁) + s • R₁ s
  have hP_poly : IsPolyInS P := isPolyInS_add (isPolyInS_add (isPolyInS_const u₁)
    (isPolyInS_pow_smul 2 (isPolyInS_const u₃))) (isPolyInS_pow_smul 3 (isPolyInS_const u₄))
  have hR₁_poly : IsPolyInS R₁ :=
    isPolyInS_add (isPolyInS_const _) (isPolyInS_pow_smul 2 (isPolyInS_const _))
  have hQ₁_poly : IsPolyInS Q₁ := isPolyInS_add (isPolyInS_const _) (isPolyInS_id_smul hR₁_poly)
  have hcomm1 : ∀ s : ℝ, adPow (T s) 1 (T' s) =
      s ^ 3 • ((2 : ℝ) • (u₁ * u₃ - u₃ * u₁)) + s ^ 4 • R₁ s := fun s => by
    simp only [adPow_succ, adPow_zero, T, P, T', R₁, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, mul_add, add_mul, smul_smul]; module
  have hcomm2 : ∀ s : ℝ, adPow (T s) 2 (T' s) = s ^ 4 • (P s * Q₁ s - Q₁ s * P s) := fun s => by
    rw [adPow_succ, hcomm1 s, (show s ^ 3 • ((2 : ℝ) • (u₁ * u₃ - u₃ * u₁)) + s ^ 4 • R₁ s =
      s ^ 3 • Q₁ s by simp only [Q₁, smul_add, smul_smul, pow_succ])]
    rw [show T s = s • P s from rfl, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, smul_smul, mul_comm s (s ^ 3),
      ← pow_succ, ← smul_sub]
  let rem : ℝ → 𝒜 := fun s => -(1 / 2 : ℝ) • R₁ s - (1 / 6 : ℝ) • (P s * Q₁ s - Q₁ s * P s)
  have hrem_poly : IsPolyInS rem := isPolyInS_sub (isPolyInS_smul _ hR₁_poly) (isPolyInS_smul _
    (isPolyInS_sub (isPolyInS_mul hP_poly hQ₁_poly) (isPolyInS_mul hQ₁_poly hP_poly)))
  let cs := [multiC (symGen A B) 0 - u₁, multiC (symGen A B) 1,
    multiC (symGen A B) 2 - (3 : ℝ) • u₃,
    multiC (symGen A B) 3 - (4 : ℝ) • u₄ - (u₁ * u₃ - u₃ * u₁)]
  have hcoeff : ∀ s : ℝ, (∑ r ∈ Finset.range 4, s ^ r • (cs[r]?.getD 0)) + s ^ 4 • rem s =
      ∑ j ∈ Finset.Icc 4 ((4 - 1) * 4 - 2), s ^ j • multiBchResidualCoeff 4 (symGen A B) j := by
    intro s; have hres := multiBchResidual_eq_sum_Icc (N := 3) (m := 4) (by decide) s (symGen A B)
    rw [multiBchResidual_apply] at hres
    have hT : multiBchTrunc 4 s (symGen A B) = T s := by
      rw [multiBchTrunc_apply, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp only [← symBchW_eq_multiBchPhi, symBchW_two, smul_zero, zero_add, T, P, u₁, u₃, u₄]
      module
    have hTd : multiBchTruncDeriv 4 s (symGen A B) = T' s := by
      rw [multiBchTruncDeriv_apply, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp only [← symBchW_eq_multiBchPhi, symBchW_two, smul_zero, zero_add, Nat.cast_one,
        Nat.sub_self, pow_zero, mul_one, one_smul, Nat.cast_ofNat, Nat.reduceSub, T', u₁, u₃, u₄]
      module
    rw [hT, hTd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, show 4 - 1 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at hres
    simp only [Nat.factorial, adPow_zero, hcomm1 s, hcomm2 s] at hres
    refine Eq.trans ?_ hres
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [cs, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      T', rem]; module
  have h3 := poly_low_coeffs_eq_zero 4 ((4 - 1) * 4 - 2) _ _ rem hrem_poly hcoeff 3 (by decide)
  simp only [cs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at h3
  have h4 : (4 : ℝ) • u₄ = multiC (symGen A B) 3 - (u₁ * u₃ - u₃ * u₁) :=
    eq_of_sub_eq_zero (by rw [← neg_zero, ← h3]; module)
  have hu13 : u₁ * u₃ - u₃ * u₁ = multiC (symGen A B) 3 := by
    dsimp only [u₁, u₃]; rw [symBchW_one, symBchW_three, (multiC_symGen_eval A B).2.2.2.1]
    simp only [adPow_succ, adPow_zero, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_add,
      add_mul, mul_sub, sub_mul, mul_assoc]; module
  rw [hu13, sub_self] at h4; simpa [smul_smul, u₄] using congrArg ((1 / 4 : ℝ) • ·) h4

/-- Explicit fifth term `W_5(A, B)` (`BBCHZ.tex:703-705`). -/
theorem symBchW_five {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    symBchW 5 A B =
      (7 / 5760 : ℝ) • adPow A 4 B +
        (7 / 1440 : ℝ) • adPow B 1 (adPow A 3 B) +
        (1 / 180 : ℝ) • adPow B 2 (adPow A 2 B) +
        (1 / 720 : ℝ) • adPow B 3 (adPow A 1 B) +
        (1 / 480 : ℝ) • adPow (A * B - B * A) 1 (adPow A 2 B) -
        (1 / 360 : ℝ) • adPow (A * B - B * A) 1 (adPow B 1 (adPow A 1 B)) := by
  let u₁ := symBchW 1 A B; let u₃ := symBchW 3 A B; let u₅ := symBchW 5 A B
  let P : ℝ → 𝒜 := fun s => u₁ + s ^ 2 • u₃ + s ^ 4 • u₅; let T : ℝ → 𝒜 := fun s => s • P s
  let T' : ℝ → 𝒜 := fun s => u₁ + (3 * s ^ 2) • u₃ + (5 * s ^ 4) • u₅
  let R₁ : ℝ → 𝒜 :=
    fun s => (4 : ℝ) • (u₁ * u₅ - u₅ * u₁) + s ^ 2 • ((2 : ℝ) • (u₃ * u₅ - u₅ * u₃))
  let Q₁ : ℝ → 𝒜 := fun s => (2 : ℝ) • (u₁ * u₃ - u₃ * u₁) + s ^ 2 • R₁ s
  let V : ℝ → 𝒜 := fun s => u₃ + s ^ 2 • u₅
  let R₂ : ℝ → 𝒜 := fun s => s • (u₁ * R₁ s - R₁ s * u₁) + s • (V s * Q₁ s - Q₁ s * V s)
  let Q₂ : ℝ → 𝒜 := fun s => (2 : ℝ) • adPow u₁ 2 u₃ + s • R₂ s
  have hP_poly : IsPolyInS P := isPolyInS_add (isPolyInS_add (isPolyInS_const u₁)
    (isPolyInS_pow_smul 2 (isPolyInS_const u₃))) (isPolyInS_pow_smul 4 (isPolyInS_const u₅))
  have hR₁_poly : IsPolyInS R₁ :=
    isPolyInS_add (isPolyInS_const _) (isPolyInS_pow_smul 2 (isPolyInS_const _))
  have hQ₁_poly : IsPolyInS Q₁ := isPolyInS_add (isPolyInS_const _) (isPolyInS_pow_smul 2 hR₁_poly)
  have hV_poly : IsPolyInS V :=
    isPolyInS_add (isPolyInS_const u₃) (isPolyInS_pow_smul 2 (isPolyInS_const u₅))
  have hR₂_poly : IsPolyInS R₂ := isPolyInS_add
    (isPolyInS_id_smul (isPolyInS_sub (isPolyInS_mul (isPolyInS_const u₁) hR₁_poly)
      (isPolyInS_mul hR₁_poly (isPolyInS_const u₁))))
    (isPolyInS_id_smul (isPolyInS_sub (isPolyInS_mul hV_poly hQ₁_poly)
      (isPolyInS_mul hQ₁_poly hV_poly)))
  have hQ₂_poly : IsPolyInS Q₂ := isPolyInS_add (isPolyInS_const _) (isPolyInS_id_smul hR₂_poly)
  have hcomm1 : ∀ s : ℝ, adPow (T s) 1 (T' s) =
      s ^ 3 • ((2 : ℝ) • (u₁ * u₃ - u₃ * u₁)) + s ^ 5 • R₁ s := fun s => by
    simp only [adPow_succ, adPow_zero, T, P, T', R₁, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, mul_add, add_mul, smul_smul]; module
  have hcomm2 : ∀ s : ℝ, adPow (T s) 2 (T' s) =
      s ^ 4 • ((2 : ℝ) • adPow u₁ 2 u₃) + s ^ 5 • R₂ s := fun s => by
    rw [adPow_succ, hcomm1 s, show T s = s • u₁ + s ^ 3 • V s by
      simp only [T, P, V, smul_add, smul_smul]; module]
    simp only [adPow_succ, adPow_zero, R₂, Q₁, mul_add, add_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, smul_smul]; module
  have hcomm3 : ∀ s : ℝ, adPow (T s) 3 (T' s) = s ^ 5 • (P s * Q₂ s - Q₂ s * P s) := fun s => by
    rw [adPow_succ, hcomm2 s, (show s ^ 4 • ((2 : ℝ) • adPow u₁ 2 u₃) + s ^ 5 • R₂ s =
      s ^ 4 • Q₂ s by simp only [Q₂, smul_add, smul_smul, pow_succ])]
    rw [show T s = s • P s from rfl, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, smul_smul, mul_comm s (s ^ 4),
      ← pow_succ, ← smul_sub]
  let rem : ℝ → 𝒜 := fun s => -(1 / 2 : ℝ) • R₁ s - (1 / 6 : ℝ) • R₂ s -
    (1 / 24 : ℝ) • (P s * Q₂ s - Q₂ s * P s)
  have hrem_poly : IsPolyInS rem := isPolyInS_sub (isPolyInS_sub (isPolyInS_smul _ hR₁_poly)
    (isPolyInS_smul _ hR₂_poly)) (isPolyInS_smul _ (isPolyInS_sub (isPolyInS_mul hP_poly hQ₂_poly)
      (isPolyInS_mul hQ₂_poly hP_poly)))
  let cs := [multiC (symGen A B) 0 - u₁, multiC (symGen A B) 1,
    multiC (symGen A B) 2 - (3 : ℝ) • u₃, multiC (symGen A B) 3 - (u₁ * u₃ - u₃ * u₁),
    multiC (symGen A B) 4 - (5 : ℝ) • u₅ - (1 / 3 : ℝ) • adPow u₁ 2 u₃]
  have hcoeff : ∀ s : ℝ, (∑ r ∈ Finset.range 5, s ^ r • (cs[r]?.getD 0)) + s ^ 5 • rem s =
      ∑ j ∈ Finset.Icc 5 ((5 - 1) * 5 - 2), s ^ j • multiBchResidualCoeff 5 (symGen A B) j := by
    intro s; have hres := multiBchResidual_eq_sum_Icc (N := 3) (m := 5) (by decide) s (symGen A B)
    rw [multiBchResidual_apply] at hres
    have hT : multiBchTrunc 5 s (symGen A B) = T s := by
      rw [multiBchTrunc_apply, show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp only [← symBchW_eq_multiBchPhi, symBchW_two, symBchW_four, smul_zero, zero_add,
        T, P, u₁, u₃, u₅]; module
    have hTd : multiBchTruncDeriv 5 s (symGen A B) = T' s := by
      rw [multiBchTruncDeriv_apply, show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp only [← symBchW_eq_multiBchPhi, symBchW_two, symBchW_four, smul_zero, zero_add,
        Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_smul, Nat.cast_ofNat,
        Nat.reduceSub, T', u₁, u₃, u₅]; module
    rw [hT, hTd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, show 5 - 1 = 4 by rfl, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hres
    simp only [Nat.factorial, adPow_zero, hcomm1 s, hcomm2 s, hcomm3 s] at hres
    refine Eq.trans ?_ hres
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [cs, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      T', rem]; module
  have h4 := poly_low_coeffs_eq_zero 5 ((5 - 1) * 5 - 2) _ _ rem hrem_poly hcoeff 4 (by decide)
  simp only [cs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at h4
  have h5 : (5 : ℝ) • u₅ = multiC (symGen A B) 4 - (1 / 3 : ℝ) • adPow u₁ 2 u₃ :=
    eq_of_sub_eq_zero (by rw [← neg_zero, ← h4]; module)
  have hinv := congrArg ((1 / 5 : ℝ) • ·) h5
  rw [smul_smul, show (1 / 5 : ℝ) * 5 = 1 by norm_num, one_smul,
    (multiC_symGen_eval A B).2.2.2.2] at hinv
  rw [show symBchW 5 A B = u₅ from rfl, hinv]; dsimp only [u₁, u₃]
  rw [symBchW_one, symBchW_three]
  simp only [adPow_succ, adPow_zero, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_add,
    add_mul, mul_sub, sub_mul, mul_assoc]; module

end ExplicitFormulas

end Papers.arxiv_2607_07692
