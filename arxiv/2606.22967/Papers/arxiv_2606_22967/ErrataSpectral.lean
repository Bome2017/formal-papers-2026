module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Elena Magnanini, "Spatial
   Coagulation Systems with Mercer Kernels: Replicator Dynamics and Gelation",
   arXiv:2606.22967v1, https://arxiv.org/abs/2606.22967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Coagulation.MercerExamples
public import Papers.arxiv_2606_22967.Examples

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Formal Counterexamples for Countably Infinite Reversible Markov Semigroups

This module formalizes the countably infinite spectral counterexample for Example 3.13
(`\label{ex:semigroup-mercer}`, `main.tex:282, 758-803`) of Ivan Kryven and Elena Magnanini,
*Spatial Coagulation Systems with Mercer Kernels: Replicator Dynamics and Gelation*
(`arXiv:2606.22967v1`, `main.tex`):

On $\mathcal{S} = \mathbb{Z}$ (`main.tex:282`), the continuous-time simple symmetric random walk
semigroup (`rwSemigroup`) is strictly positive for $s > 0$, reversible wrt $\pi \equiv 1$, bounded
by $1$, and Mercer (driving a classical `PreGelationSystem ℤ`), yet admits **no nonzero
$\ell^2(\mathbb{Z})$ eigenvector** (`counterexample_semigroup_Z_no_l2_eigenvector`), demonstrating
why the orthonormal eigenbasis expansion in `PreGelationSystem.symmMarkovKernel_spectral_gelation`
is scoped to finite site sets `[Fintype S]`.

## Main declarations

* `Papers.arxiv_2606_22967.rwStepProb`, `Papers.arxiv_2606_22967.rwSemigroup`:
  $n$-step discrete-time and continuous-time simple symmetric random walk transition probabilities
  on $\mathbb{Z}$.
* `Papers.arxiv_2606_22967.counterexample_semigroup_Z_no_l2_eigenvector`: proof that
  `rwSemigroup s` ($s > 0$) forms a strictly positive reversible Mercer Markov semigroup driving a
  `PreGelationSystem ℤ` with no nonzero $\ell^2(\mathbb{Z})$ eigenvector.

## Source correspondence

* `\label{ex:semigroup-mercer}` (`main.tex:282, 758-803`):
  `rwStepProb`, `rwSemigroup`, `counterexample_semigroup_Z_no_l2_eigenvector`.

## Formalization Notes

Documented as Discrepancy 3b in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2606_22967

open Coagulation Filter Function MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

/-! ### Discrepancy 3b: Countably Infinite Markov Semigroup Without $\ell^2$ Eigenvectors -/

section Discrepancy3Z

/-- $n$-step transition probability $q_n(z) = \mathbb{P}_0(X_n = z)$ of the discrete-time simple
symmetric random walk on $\mathbb{Z}$ ($q_0(z) = \mathbf{1}_{z = 0}$,
$q_{n+1}(z) = \tfrac{1}{2}(q_n(z - 1) + q_n(z + 1))$). -/
noncomputable def rwStepProb : ℕ → ℤ → ℝ
  | 0, z => if z = 0 then 1 else 0
  | n + 1, z => (1 / 2 : ℝ) * rwStepProb n (z - 1) + (1 / 2 : ℝ) * rwStepProb n (z + 1)

/-- Continuous-time simple symmetric random walk semigroup on $\mathbb{Z}$:
$P_s(x, y) = e^{-s} \sum_{n=0}^{\infty} \frac{s^n}{n!} q_n(y - x)$. -/
noncomputable def rwSemigroup (s : ℝ) (x y : ℤ) : ℝ :=
  Real.exp (-s) * ∑' n : ℕ, (s ^ n / (n.factorial : ℝ)) * rwStepProb n (y - x)

private lemma rwStepProb_nonneg (n : ℕ) (z : ℤ) : 0 ≤ rwStepProb n z := by
  induction n generalizing z with
  | zero => dsimp [rwStepProb]; split_ifs <;> norm_num
  | succ n ih =>
    exact add_nonneg (mul_nonneg (by norm_num) (ih _)) (mul_nonneg (by norm_num) (ih _))

private lemma rwStepProb_le_one (n : ℕ) (z : ℤ) : rwStepProb n z ≤ 1 := by
  induction n generalizing z with
  | zero => dsimp [rwStepProb]; split_ifs <;> norm_num
  | succ n ih => dsimp [rwStepProb]; linarith [ih (z - 1), ih (z + 1)]

private lemma rwStepProb_neg (n : ℕ) (z : ℤ) : rwStepProb n (-z) = rwStepProb n z := by
  induction n generalizing z with
  | zero => simp [rwStepProb]
  | succ n ih =>
    dsimp [rwStepProb]
    have h1 : -z - 1 = -(z + 1) := by ring
    have h2 : -z + 1 = -(z - 1) := by ring
    rw [h1, h2, ih (z + 1), ih (z - 1), add_comm]

private lemma rwStepProb_natCast_pos (k : ℕ) : 0 < rwStepProb k (k : ℤ) := by
  induction k with
  | zero => simp [rwStepProb]
  | succ k ih =>
    dsimp [rwStepProb]
    have hk : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
    have hnn := rwStepProb_nonneg k ((k : ℤ) + 1 + 1)
    rw [hk]
    linarith

private lemma hasSum_rwStepProb (n : ℕ) : HasSum (rwStepProb n) 1 := by
  induction n with
  | zero =>
    change HasSum (fun z : ℤ ↦ if z = 0 then (1 : ℝ) else 0) 1
    exact hasSum_ite_eq 0 1
  | succ n ih =>
    have h1 : HasSum (fun z : ℤ ↦ (1 / 2 : ℝ) * rwStepProb n (z - 1)) (1 / 2) := by
      simpa using ((Equiv.subRight (1 : ℤ)).hasSum_iff.2 ih).mul_left (1 / 2 : ℝ)
    have h2 : HasSum (fun z : ℤ ↦ (1 / 2 : ℝ) * rwStepProb n (z + 1)) (1 / 2) := by
      simpa using ((Equiv.addRight (1 : ℤ)).hasSum_iff.2 ih).mul_left (1 / 2 : ℝ)
    simpa only [rwStepProb, add_halves] using h1.add h2

private lemma hasSum_rwStepProb_comp (m n : ℕ) (z : ℤ) :
    HasSum (fun w : ℤ ↦ rwStepProb m w * rwStepProb n (z - w)) (rwStepProb (m + n) z) := by
  induction m generalizing z with
  | zero =>
    have hite : (fun w : ℤ ↦ rwStepProb 0 w * rwStepProb n (z - w)) =
        fun w : ℤ ↦ if w = 0 then rwStepProb n z else 0 := by
      ext w; dsimp [rwStepProb]; split_ifs with hw <;> simp [hw]
    rw [zero_add, hite]
    exact hasSum_ite_eq 0 (rwStepProb n z)
  | succ m ih =>
    have h1 : HasSum (fun w : ℤ ↦ ((1 / 2 : ℝ) * rwStepProb m (w - 1)) * rwStepProb n (z - w))
        ((1 / 2 : ℝ) * rwStepProb (m + n) (z - 1)) := by
      have hev := (Equiv.subRight (1 : ℤ)).hasSum_iff.2 (ih (z - 1))
      have hmul := hev.mul_left (1 / 2 : ℝ)
      refine hmul.congr_fun fun w ↦ ?_
      simp only [Function.comp_apply, Equiv.subRight_apply]
      have hsub : z - 1 - (w - 1) = z - w := by ring
      rw [hsub]; ring
    have h2 : HasSum (fun w : ℤ ↦ ((1 / 2 : ℝ) * rwStepProb m (w + 1)) * rwStepProb n (z - w))
        ((1 / 2 : ℝ) * rwStepProb (m + n) (z + 1)) := by
      have hev := (Equiv.addRight (1 : ℤ)).hasSum_iff.2 (ih (z + 1))
      have hmul := hev.mul_left (1 / 2 : ℝ)
      refine hmul.congr_fun fun w ↦ ?_
      simp only [Function.comp_apply, Equiv.coe_addRight]
      have hsub : z + 1 - (w + 1) = z - w := by ring
      rw [hsub]; ring
    have hadd := h1.add h2
    have heq_idx : m + 1 + n = (m + n) + 1 := by omega
    rw [heq_idx]
    refine hadd.congr_fun fun w ↦ ?_
    dsimp [rwStepProb]; ring

private lemma summable_rwSemigroup_series {s : ℝ} (hs : 0 ≤ s) (z : ℤ) :
    Summable fun n : ℕ ↦ (s ^ n / (n.factorial : ℝ)) * rwStepProb n z :=
  Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (div_nonneg (pow_nonneg hs n) (by positivity)) (rwStepProb_nonneg n z))
    (fun n ↦ mul_le_of_le_one_right (div_nonneg (pow_nonneg hs n) (by positivity))
      (rwStepProb_le_one n z))
    (Real.summable_pow_div_factorial s)

private lemma rwSemigroup_zero (x y : ℤ) :
    rwSemigroup 0 x y = if x = y then 1 else 0 := by
  dsimp [rwSemigroup]
  rw [neg_zero, Real.exp_zero, one_mul]
  have h0 : (fun n : ℕ ↦ ((0 : ℝ) ^ n / (n.factorial : ℝ)) * rwStepProb n (y - x)) =
      fun n : ℕ ↦ if n = 0 then rwStepProb 0 (y - x) else 0 := by
    ext n; cases n with
    | zero => simp
    | succ n => simp
  rw [h0, tsum_ite_eq]
  dsimp [rwStepProb]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
    simp [hxy, hne]

private lemma rwSemigroup_pos {s : ℝ} (hs : 0 < s) (x y : ℤ) : 0 < rwSemigroup s x y := by
  dsimp [rwSemigroup]
  refine mul_pos (Real.exp_pos (-s)) ?_
  let k : ℕ := (y - x).natAbs
  have hterm : 0 < (s ^ k / (k.factorial : ℝ)) * rwStepProb k (y - x) := by
    refine mul_pos (div_pos (pow_pos hs k) (by positivity)) ?_
    rcases Int.natAbs_eq (y - x) with h | h
    · rw [h]; exact rwStepProb_natCast_pos k
    · rw [← rwStepProb_neg k (y - x), h, neg_neg]; exact rwStepProb_natCast_pos k
  exact hterm.trans_le ((summable_rwSemigroup_series hs.le (y - x)).le_tsum k fun n _ ↦
    mul_nonneg (div_nonneg (pow_nonneg hs.le n) (by positivity)) (rwStepProb_nonneg n _))

private lemma rwSemigroup_symm (s : ℝ) (x y : ℤ) : rwSemigroup s x y = rwSemigroup s y x := by
  dsimp [rwSemigroup]
  congr 1; refine tsum_congr fun n ↦ ?_
  rw [show y - x = -(x - y) by ring, rwStepProb_neg]

private lemma hasSum_exp_div (r : ℝ) :
    HasSum (fun n : ℕ ↦ r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
  have hexp : ∑' n : ℕ, r ^ n / (n.factorial : ℝ) = Real.exp r := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact tsum_congr fun n ↦ by simp [div_eq_mul_inv, mul_comm, smul_eq_mul]
  exact hexp ▸ (Real.summable_pow_div_factorial r).hasSum

private lemma hasSum_rwSemigroup {s : ℝ} (hs : 0 ≤ s) (x : ℤ) : HasSum (rwSemigroup s x) 1 := by
  let F : ℕ × ℤ → ℝ := fun p ↦ (s ^ p.1 / (p.1.factorial : ℝ)) * rwStepProb p.1 (p.2 - x)
  have hF_nn : ∀ p : ℕ × ℤ, 0 ≤ F p := fun p ↦
    mul_nonneg (div_nonneg (pow_nonneg hs p.1) (by positivity)) (rwStepProb_nonneg p.1 _)
  have hF_row (n : ℕ) : HasSum (fun y : ℤ ↦ F (n, y)) (s ^ n / (n.factorial : ℝ)) := by
    have hshift : HasSum (fun y : ℤ ↦ rwStepProb n (y - x)) 1 :=
      (Equiv.subRight x).hasSum_iff.2 (hasSum_rwStepProb n)
    simpa [F] using hshift.mul_left (s ^ n / (n.factorial : ℝ))
  have hF_sum : Summable F := (summable_prod_of_nonneg hF_nn).2
    ⟨fun n ↦ (hF_row n).summable, by
      simpa [(hF_row _).tsum_eq] using Real.summable_pow_div_factorial s⟩
  have hexp_s : (∑' n : ℕ, ∑' y : ℤ, F (n, y)) = Real.exp s := by
    rw [tsum_congr fun n ↦ (hF_row n).tsum_eq]
    exact (hasSum_exp_div s).tsum_eq
  have hswap_sum : Summable (fun p : ℤ × ℕ ↦ F p.swap) := hF_sum.prod_symm
  have h_col_pair := (summable_prod_of_nonneg (fun p : ℤ × ℕ ↦ hF_nn p.swap)).1 hswap_sum
  have htsum_eq : (∑' y : ℤ, ∑' n : ℕ, F (n, y)) = Real.exp s := by
    calc (∑' y : ℤ, ∑' n : ℕ, F (n, y))
        = ∑' p : ℤ × ℕ, F p.swap := (hswap_sum.tsum_prod' h_col_pair.1).symm
      _ = ∑' p : ℕ × ℤ, F p := (Equiv.prodComm ℤ ℕ).tsum_eq F
      _ = ∑' n : ℕ, ∑' y : ℤ, F (n, y) := hF_sum.tsum_prod' fun n ↦ (hF_row n).summable
      _ = Real.exp s := hexp_s
  have hcomm : HasSum (fun y : ℤ ↦ ∑' n : ℕ, F (n, y)) (Real.exp s) :=
    htsum_eq ▸ h_col_pair.2.hasSum
  have hexp_cancel : Real.exp (-s) * Real.exp s = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  exact hexp_cancel ▸ (hcomm.mul_left (Real.exp (-s))).congr_fun fun _ ↦ rfl

private lemma hasSum_rwSemigroup_comp {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : ℤ) :
    HasSum (fun z : ℤ ↦ rwSemigroup s x z * rwSemigroup t z y) (rwSemigroup (s + t) x y) := by
  let A (m n : ℕ) (z : ℤ) : ℝ :=
    ((s ^ m / (m.factorial : ℝ)) * (t ^ n / (n.factorial : ℝ))) *
      (rwStepProb m (z - x) * rwStepProb n (y - z))
  have hA_nn (mn : ℕ × ℕ) (z : ℤ) : 0 ≤ A mn.1 mn.2 z :=
    mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg hs _) (by positivity))
      (div_nonneg (pow_nonneg ht _) (by positivity)))
      (mul_nonneg (rwStepProb_nonneg _ _) (rwStepProb_nonneg _ _))
  have hA_z (m n : ℕ) : HasSum (fun z : ℤ ↦ A m n z)
      (((s ^ m / (m.factorial : ℝ)) * (t ^ n / (n.factorial : ℝ))) *
        rwStepProb (m + n) (y - x)) := by
    have hshift : HasSum (fun z : ℤ ↦ rwStepProb m (z - x) * rwStepProb n (y - z))
        (rwStepProb (m + n) (y - x)) := by
      have hc := (Equiv.subRight x).hasSum_iff.2 (hasSum_rwStepProb_comp m n (y - x))
      refine hc.congr_fun fun z ↦ ?_
      simp only [Function.comp_apply, Equiv.subRight_apply]
      have hsub : y - x - (z - x) = y - z := by ring
      rw [hsub]
    simpa [A] using hshift.mul_left _
  have hmn_sum : Summable fun mn : ℕ × ℕ ↦ ∑' z : ℤ, A mn.1 mn.2 z := by
    have hbd : Summable fun mn : ℕ × ℕ ↦
        (s ^ mn.1 / (mn.1.factorial : ℝ)) * (t ^ mn.2 / (mn.2.factorial : ℝ)) :=
      (Real.summable_pow_div_factorial s).mul_of_nonneg (Real.summable_pow_div_factorial t)
        (fun _ ↦ div_nonneg (pow_nonneg hs _) (by positivity))
        (fun _ ↦ div_nonneg (pow_nonneg ht _) (by positivity))
    refine Summable.of_nonneg_of_le (fun mn ↦ tsum_nonneg (hA_nn mn)) (fun mn ↦ ?_) hbd
    rw [(hA_z mn.1 mn.2).tsum_eq]
    exact mul_le_of_le_one_right (mul_nonneg (div_nonneg (pow_nonneg hs _) (by positivity))
      (div_nonneg (pow_nonneg ht _) (by positivity))) (rwStepProb_le_one _ _)
  have hF_sum : Summable fun p : (ℕ × ℕ) × ℤ ↦ A p.1.1 p.1.2 p.2 :=
    (summable_prod_of_nonneg fun p ↦ hA_nn p.1 p.2).2 ⟨fun mn ↦ (hA_z mn.1 mn.2).summable, hmn_sum⟩
  have hz_sum (z : ℤ) :
      rwSemigroup s x z * rwSemigroup t z y =
        Real.exp (-(s + t)) * ∑' mn : ℕ × ℕ, A mn.1 mn.2 z := by
    have hms : Summable fun m : ℕ ↦ (s ^ m / (m.factorial : ℝ)) * rwStepProb m (z - x) :=
      summable_rwSemigroup_series hs (z - x)
    have hnt : Summable fun n : ℕ ↦ (t ^ n / (n.factorial : ℝ)) * rwStepProb n (y - z) :=
      summable_rwSemigroup_series ht (y - z)
    have hprod_mn : Summable fun mn : ℕ × ℕ ↦ A mn.1 mn.2 z :=
      (hms.mul_of_nonneg hnt (fun m ↦ mul_nonneg (div_nonneg (pow_nonneg hs _) (by positivity))
        (rwStepProb_nonneg _ _))
        (fun n ↦ mul_nonneg (div_nonneg (pow_nonneg ht _) (by positivity))
          (rwStepProb_nonneg _ _))).congr fun mn ↦ by dsimp [A]; ring
    rw [rwSemigroup, rwSemigroup]
    have hexp : Real.exp (-s) * Real.exp (-t) = Real.exp (-(s + t)) := by
      rw [← Real.exp_add, neg_add]
    calc (Real.exp (-s) * ∑' m, (s ^ m / (m.factorial : ℝ)) * rwStepProb m (z - x)) *
          (Real.exp (-t) * ∑' n, (t ^ n / (n.factorial : ℝ)) * rwStepProb n (y - z))
        = Real.exp (-(s + t)) *
            ((∑' m, (s ^ m / (m.factorial : ℝ)) * rwStepProb m (z - x)) *
              (∑' n, (t ^ n / (n.factorial : ℝ)) * rwStepProb n (y - z))) := by
            rw [← hexp]; ring
      _ = Real.exp (-(s + t)) * ∑' mn : ℕ × ℕ, A mn.1 mn.2 z := by
            rw [hms.tsum_mul_tsum hnt (hprod_mn.congr fun mn ↦ by dsimp [A]; ring)]
            congr 1; exact tsum_congr fun mn ↦ by dsimp [A]; ring
  let B (mn : ℕ × ℕ) : ℝ :=
    ((s ^ mn.1 / (mn.1.factorial : ℝ)) * (t ^ mn.2 / (mn.2.factorial : ℝ))) *
      rwStepProb (mn.1 + mn.2) (y - x)
  have hB_eq : (fun mn : ℕ × ℕ ↦ ∑' z : ℤ, A mn.1 mn.2 z) = B :=
    funext fun mn ↦ (hA_z mn.1 mn.2).tsum_eq
  have hB_sum : Summable B := hB_eq ▸ hmn_sum
  have hB_anti (k : ℕ) : ∑ mn ∈ Finset.antidiagonal k, B mn =
      ((s + t) ^ k / (k.factorial : ℝ)) * rwStepProb k (y - x) := by
    have hterm : ∑ mn ∈ Finset.antidiagonal k, B mn =
        (∑ mn ∈ Finset.antidiagonal k,
          (s ^ mn.1 / (mn.1.factorial : ℝ)) * (t ^ mn.2 / (mn.2.factorial : ℝ))) *
          rwStepProb k (y - x) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun mn hmn ↦ ?_
      dsimp [B]; rw [Finset.mem_antidiagonal.1 hmn]
    rw [hterm]
    congr 1
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m n ↦
      (s ^ m / (m.factorial : ℝ)) * (t ^ n / (n.factorial : ℝ)))]
    rw [add_pow, Finset.sum_div]
    refine (Finset.sum_congr rfl fun m hm ↦ ?_).symm
    have hmk : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [Nat.cast_choose ℝ hmk]
    have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (m.factorial : ℝ) ≠ 0 := by positivity
    have h3 : ((k - m).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hA_anti : (∑' mn : ℕ × ℕ, ∑' z : ℤ, A mn.1 mn.2 z) =
      ∑' k : ℕ, ((s + t) ^ k / (k.factorial : ℝ)) * rwStepProb k (y - x) := by
    rw [hB_eq]
    let e : (ℕ × ℕ) ≃ Σ k : ℕ, {mn : ℕ × ℕ // mn ∈ Finset.antidiagonal k} :=
      { toFun := fun mn ↦ ⟨mn.1 + mn.2, ⟨mn, Finset.mem_antidiagonal.2 rfl⟩⟩
        invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun p ↦ by
          rcases p with ⟨k, ⟨mn, hmn⟩⟩
          obtain rfl : mn.1 + mn.2 = k := Finset.mem_antidiagonal.1 hmn
          rfl }
    have hsig : Summable fun p : Σ k : ℕ, {mn : ℕ × ℕ // mn ∈ Finset.antidiagonal k} ↦ B p.2.1 :=
      e.symm.summable_iff.2 hB_sum
    have he_tsum : (∑' k : ℕ, ∑ mn : {mn : ℕ × ℕ // mn ∈ Finset.antidiagonal k}, B mn.1) =
        ∑' mn : ℕ × ℕ, B mn := by
      calc (∑' k : ℕ, ∑ mn : {mn : ℕ × ℕ // mn ∈ Finset.antidiagonal k}, B mn.1)
          = ∑' k : ℕ, ∑' mn : {mn : ℕ × ℕ // mn ∈ Finset.antidiagonal k}, B mn.1 := by
              refine tsum_congr fun k ↦ (tsum_fintype _).symm
        _ = ∑' p : Σ k : ℕ, {mn : ℕ × ℕ // mn ∈ Finset.antidiagonal k}, B p.2.1 :=
              (hsig.tsum_sigma' fun _ ↦ Summable.of_finite).symm
        _ = ∑' mn : ℕ × ℕ, B mn := e.symm.tsum_eq B
    rw [← he_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [Finset.sum_coe_sort (Finset.antidiagonal k) B]
    exact hB_anti k
  have hswap_sum : Summable fun p : ℤ × (ℕ × ℕ) ↦ A p.2.1 p.2.2 p.1 := hF_sum.prod_symm
  have hcol_pair := (summable_prod_of_nonneg fun p : ℤ × (ℕ × ℕ) ↦ hA_nn p.2 p.1).1 hswap_sum
  have htsum_total : (∑' z : ℤ, ∑' mn : ℕ × ℕ, A mn.1 mn.2 z) =
      ∑' k : ℕ, ((s + t) ^ k / (k.factorial : ℝ)) * rwStepProb k (y - x) := by
    calc (∑' z : ℤ, ∑' mn : ℕ × ℕ, A mn.1 mn.2 z)
        = ∑' p : ℤ × (ℕ × ℕ), A p.2.1 p.2.2 p.1 := (hswap_sum.tsum_prod' hcol_pair.1).symm
      _ = ∑' p : (ℕ × ℕ) × ℤ, A p.1.1 p.1.2 p.2 :=
            (Equiv.prodComm ℤ (ℕ × ℕ)).tsum_eq fun p ↦ A p.1.1 p.1.2 p.2
      _ = ∑' mn : ℕ × ℕ, ∑' z : ℤ, A mn.1 mn.2 z :=
            hF_sum.tsum_prod' fun mn ↦ (hA_z mn.1 mn.2).summable
      _ = _ := hA_anti
  have htotal : HasSum (fun z : ℤ ↦ ∑' mn : ℕ × ℕ, A mn.1 mn.2 z)
      (∑' k : ℕ, ((s + t) ^ k / (k.factorial : ℝ)) * rwStepProb k (y - x)) :=
    htsum_total ▸ hcol_pair.2.hasSum
  exact (htotal.mul_left (Real.exp (-(s + t)))).congr_fun hz_sum

private lemma haarAddCircle_singleton_eq_zero (c : AddCircle (1 : ℝ)) :
    AddCircle.haarAddCircle {c} = 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have h0 : AddCircle.haarAddCircle {c} = AddCircle.haarAddCircle {(0 : AddCircle (1 : ℝ))} := by
    have hpre : ((fun x : AddCircle (1 : ℝ) ↦ c + x) ⁻¹' {c}) = {(0 : AddCircle (1 : ℝ))} := by
      ext x; simp
    rw [← hpre, measure_preimage_add]
  rw [h0]
  by_contra hne
  have hpos : 0 < AddCircle.haarAddCircle {(0 : AddCircle (1 : ℝ))} := pos_iff_ne_zero.2 hne
  have hlt : AddCircle.haarAddCircle {(0 : AddCircle (1 : ℝ))} < ⊤ := measure_lt_top _ _
  have hrpos : 0 < (AddCircle.haarAddCircle {(0 : AddCircle (1 : ℝ))}).toReal :=
    ENNReal.toReal_pos hne hlt.ne
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hrpos
  let pts : ℕ → AddCircle (1 : ℝ) := fun k ↦ ((1 / ((k : ℝ) + 2) : ℝ) : AddCircle (1 : ℝ))
  have hinj : ∀ j k : ℕ, pts j = pts k → j = k := by
    intro j k hjk
    have hj : (1 / ((j : ℝ) + 2)) ∈ Ico (0 : ℝ) (0 + 1) :=
      ⟨by positivity, by rw [zero_add, div_lt_one (by positivity)]; linarith⟩
    have hk : (1 / ((k : ℝ) + 2)) ∈ Ico (0 : ℝ) (0 + 1) :=
      ⟨by positivity, by rw [zero_add, div_lt_one (by positivity)]; linarith⟩
    have hre : (1 / ((j : ℝ) + 2)) = 1 / ((k : ℝ) + 2) :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico hj hk).1 hjk
    have hden : (j : ℝ) + 2 = (k : ℝ) + 2 := by
      simpa [one_div] using congrArg Inv.inv hre
    exact Nat.cast_injective (R := ℝ) (by linarith)
  have hdisj : (Finset.range (N + 1) : Set ℕ).PairwiseDisjoint fun k ↦ ({pts k} : Set _) := by
    intro j _ k _ hne'
    simp only [Function.onFun, Set.disjoint_singleton_right, Set.mem_singleton_iff]
    exact fun h ↦ hne' (hinj k j h).symm
  have hsum_le : ∑ k ∈ Finset.range (N + 1), AddCircle.haarAddCircle {pts k} ≤ 1 := by
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
    calc AddCircle.haarAddCircle (⋃ k ∈ Finset.range (N + 1), {pts k})
        ≤ AddCircle.haarAddCircle Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have heq_c (k : ℕ) :
      AddCircle.haarAddCircle {pts k} = AddCircle.haarAddCircle {(0 : AddCircle (1 : ℝ))} := by
    have hpre :
        ((fun x : AddCircle (1 : ℝ) ↦ pts k + x) ⁻¹' {pts k}) = {(0 : AddCircle (1 : ℝ))} := by
      ext x; simp
    rw [← hpre, measure_preimage_add]
  simp_rw [heq_c, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
  have hto := ENNReal.toReal_mono ENNReal.one_ne_top hsum_le
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at hto
  have hlt1 :
      1 < ((N + 1 : ℕ) : ℝ) * (AddCircle.haarAddCircle {(0 : AddCircle (1 : ℝ))}).toReal := by
    calc (1 : ℝ) = ((N + 1 : ℕ) : ℝ) * (1 / ((N : ℝ) + 1)) := by
          push_cast; field_simp
      _ < ((N + 1 : ℕ) : ℝ) * (AddCircle.haarAddCircle {(0 : AddCircle (1 : ℝ))}).toReal := by
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          simpa [Nat.cast_add, Nat.cast_one] using hN
  linarith

private noncomputable def cosCirc : C(AddCircle (1 : ℝ), ℝ) where
  toFun t := (fourier (T := (1 : ℝ)) 1 t).re
  continuous_toFun := Complex.continuous_re.comp (fourier 1).continuous

private lemma cosCirc_coe_apply (r : ℝ) :
    cosCirc (r : AddCircle (1 : ℝ)) = Real.cos (2 * Real.pi * r) := by
  change (fourier (T := (1 : ℝ)) 1 (r : AddCircle (1 : ℝ))).re = _
  rw [fourier_coe_apply]
  have harg : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (r : ℂ) / (1 : ℝ)) =
      ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

private lemma cosCirc_ofReal (t : AddCircle (1 : ℝ)) :
    (cosCirc t : ℂ) = (fourier (T := (1 : ℝ)) 1 t + fourier (T := (1 : ℝ)) (-1) t) / 2 := by
  change ((fourier (T := (1 : ℝ)) 1 t).re : ℂ) = _
  rw [fourier_neg, Complex.add_conj]
  simp

private lemma abs_cosCirc_le_one (t : AddCircle (1 : ℝ)) : |cosCirc t| ≤ 1 := by
  change |(fourier (T := (1 : ℝ)) 1 t).re| ≤ 1
  have hnorm : ‖fourier (T := (1 : ℝ)) 1 t‖ = 1 := Circle.norm_coe _
  exact (Complex.abs_re_le_norm _).trans_eq hnorm

private lemma integral_cosCirc_pow_mul_fourier (n : ℕ) (z : ℤ) :
    ∫ t : AddCircle (1 : ℝ), (cosCirc t : ℂ) ^ n * fourier (T := (1 : ℝ)) z t
      ∂AddCircle.haarAddCircle = (rwStepProb n (-z) : ℂ) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  induction n generalizing z with
  | zero =>
    simp only [pow_zero, one_mul]
    have hcoeff : ∫ t : AddCircle (1 : ℝ), fourier (T := (1 : ℝ)) (-(-z)) t * (1 : ℂ)
        ∂AddCircle.haarAddCircle =
        fourierCoeff (T := (1 : ℝ)) (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℂ)) (-z) := rfl
    have h1 : (fun t : AddCircle (1 : ℝ) ↦ fourier (T := (1 : ℝ)) z t) =
        fun t ↦ fourier (T := (1 : ℝ)) (-(-z)) t * 1 := by
      ext t; simp [neg_neg]
    rw [h1, hcoeff, fourierCoeff_const]
    dsimp [rwStepProb]
    by_cases hz : -z = 0
    · rw [hz, Pi.single_eq_same]; simp
    · rw [Pi.single_eq_of_ne hz]; simp [hz]
  | succ n ih =>
    have hstep (t : AddCircle (1 : ℝ)) :
        (cosCirc t : ℂ) ^ (n + 1) * fourier (T := (1 : ℝ)) z t =
          (1 / 2 : ℂ) * ((cosCirc t : ℂ) ^ n * fourier (T := (1 : ℝ)) (z + 1) t) +
          (1 / 2 : ℂ) * ((cosCirc t : ℂ) ^ n * fourier (T := (1 : ℝ)) (z - 1) t) := by
      rw [pow_succ, mul_assoc]
      nth_rw 2 [cosCirc_ofReal]
      have ha1 : fourier (T := (1 : ℝ)) 1 t * fourier (T := (1 : ℝ)) z t =
          fourier (T := (1 : ℝ)) (z + 1) t := by rw [← fourier_add, add_comm 1 z]
      have ha2 : fourier (T := (1 : ℝ)) (-1) t * fourier (T := (1 : ℝ)) z t =
          fourier (T := (1 : ℝ)) (z - 1) t := by
        rw [← fourier_add, add_comm (-1) z, ← sub_eq_add_neg]
      calc (cosCirc t : ℂ) ^ n *
              ((fourier (T := (1 : ℝ)) 1 t + fourier (T := (1 : ℝ)) (-1) t) / 2 *
                fourier (T := (1 : ℝ)) z t)
          = (1 / 2 : ℂ) * ((cosCirc t : ℂ) ^ n *
                (fourier (T := (1 : ℝ)) 1 t * fourier (T := (1 : ℝ)) z t)) +
              (1 / 2 : ℂ) * ((cosCirc t : ℂ) ^ n *
                (fourier (T := (1 : ℝ)) (-1) t * fourier (T := (1 : ℝ)) z t)) := by ring
        _ = _ := by rw [ha1, ha2]
    have hint (k : ℤ) : Integrable (fun t : AddCircle (1 : ℝ) ↦
        (cosCirc t : ℂ) ^ n * fourier (T := (1 : ℝ)) k t) AddCircle.haarAddCircle :=
      Continuous.integrable_of_hasCompactSupport
        (((Complex.continuous_ofReal.comp cosCirc.continuous).pow n).mul (fourier k).continuous)
        (.of_compactSpace _)
    simp_rw [hstep]
    rw [integral_add ((hint _).const_mul _) ((hint _).const_mul _),
      integral_const_mul, integral_const_mul, ih (z + 1), ih (z - 1)]
    have hneg1 : -(z + 1) = -z - 1 := by ring
    have hneg2 : -(z - 1) = -z + 1 := by ring
    rw [hneg1, hneg2]
    dsimp [rwStepProb]
    push_cast; ring

private noncomputable def symbolCirc (s : ℝ) : C(AddCircle (1 : ℝ), ℝ) where
  toFun t := Real.exp (s * (cosCirc t - 1))
  continuous_toFun :=
    Real.continuous_exp.comp (continuous_const.mul (cosCirc.continuous.sub continuous_const))

private lemma norm_symbolCirc_le_one {s : ℝ} (hs : 0 ≤ s) (t : AddCircle (1 : ℝ)) :
    ‖(symbolCirc s t : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]
  dsimp [symbolCirc]
  rw [abs_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hs ?_)
  linarith [(abs_le.1 (abs_cosCirc_le_one t)).2]

private lemma integral_symbolCirc_fourier {s : ℝ} (hs : 0 ≤ s) (x y : ℤ) :
    ∫ t : AddCircle (1 : ℝ), (symbolCirc s t : ℂ) * fourier (T := (1 : ℝ)) (-x) t *
      fourier (T := (1 : ℝ)) y t ∂AddCircle.haarAddCircle = (rwSemigroup s x y : ℂ) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let F (n : ℕ) (t : AddCircle (1 : ℝ)) : ℂ :=
    ((Real.exp (-s) * (s ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) *
      ((cosCirc t : ℂ) ^ n * (fourier (T := (1 : ℝ)) (y - x) t : ℂ))
  have hterm (t : AddCircle (1 : ℝ)) : (symbolCirc s t : ℂ) * fourier (T := (1 : ℝ)) (-x) t *
      fourier (T := (1 : ℝ)) y t = ∑' n : ℕ, F n t := by
    have hsum_real_pow :
        HasSum (fun n : ℕ ↦ (s ^ n / (n.factorial : ℝ)) * (cosCirc t) ^ n)
          (Real.exp (s * cosCirc t)) := by
      refine (hasSum_exp_div (s * cosCirc t)).congr_fun fun n ↦ ?_
      rw [mul_pow]; ring
    have hreal :
        HasSum (fun n : ℕ ↦ Real.exp (-s) * ((s ^ n / (n.factorial : ℝ)) * (cosCirc t) ^ n))
          (symbolCirc s t) := by
      have heq : symbolCirc s t = Real.exp (-s) * Real.exp (s * cosCirc t) := by
        dsimp [symbolCirc]
        rw [show s * (cosCirc t - 1) = -s + s * cosCirc t by ring, Real.exp_add]
      rw [heq]
      exact hsum_real_pow.mul_left (Real.exp (-s))
    have hsum_c : HasSum (fun n : ℕ ↦
        ((Real.exp (-s) * (s ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) * (cosCirc t : ℂ) ^ n)
        (symbolCirc s t : ℂ) := by
      refine (Complex.ofRealCLM.hasSum hreal).congr_fun fun n ↦ ?_
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow]; ring
    have hfourier : (fourier (T := (1 : ℝ)) (-x) t : ℂ) * fourier (T := (1 : ℝ)) y t =
        fourier (T := (1 : ℝ)) (y - x) t := by
      rw [← fourier_add, add_comm (-x) y, ← sub_eq_add_neg]
    rw [mul_assoc, hfourier]
    have hmul := (hsum_c.mul_right (fourier (T := (1 : ℝ)) (y - x) t : ℂ)).tsum_eq
    refine hmul.symm.trans (tsum_congr fun n ↦ ?_)
    dsimp [F]; ring
  simp_rw [hterm]
  have hF_int (n : ℕ) : Integrable (F n) AddCircle.haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport
      (continuous_const.mul (((Complex.continuous_ofReal.comp cosCirc.continuous).pow n).mul
        (fourier (y - x)).continuous)) (.of_compactSpace _)
  have hF_sum : Summable fun n : ℕ ↦
      ∫ t : AddCircle (1 : ℝ), ‖F n t‖ ∂AddCircle.haarAddCircle := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial s).mul_left (Real.exp (-s)))
    have hle : ∫ t : AddCircle (1 : ℝ), ‖F n t‖ ∂AddCircle.haarAddCircle ≤
        ∫ _t : AddCircle (1 : ℝ), Real.exp (-s) * (s ^ n / (n.factorial : ℝ))
          ∂AddCircle.haarAddCircle := by
      refine integral_mono (hF_int n).norm (integrable_const _) fun t ↦ ?_
      have hf1 : ‖fourier (T := (1 : ℝ)) (y - x) t‖ = 1 := Circle.norm_coe _
      have hnorm_F : ‖F n t‖ =
          (Real.exp (-s) * (s ^ n / (n.factorial : ℝ))) * (‖cosCirc t‖ ^ n * 1) := by
        calc ‖F n t‖
            = ‖((Real.exp (-s) * (s ^ n / (n.factorial : ℝ)) : ℝ) : ℂ)‖ *
                (‖(cosCirc t : ℂ)‖ ^ n * ‖fourier (T := (1 : ℝ)) (y - x) t‖) := by
                simp only [F, norm_mul, norm_pow]
          _ = (Real.exp (-s) * (s ^ n / (n.factorial : ℝ))) * (‖cosCirc t‖ ^ n * 1) := by
                rw [Complex.norm_real, Real.norm_of_nonneg
                  (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg hs n) (by positivity))),
                  Complex.norm_real, hf1]
      rw [hnorm_F, mul_one]
      exact mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le
        (div_nonneg (pow_nonneg hs n) (by positivity)))
        (pow_le_one₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using abs_cosCirc_le_one t))
    simpa using hle
  have hint_tsum : (∫ t : AddCircle (1 : ℝ), ∑' n : ℕ, F n t ∂AddCircle.haarAddCircle) =
      ∑' n : ℕ, ∫ t : AddCircle (1 : ℝ), F n t ∂AddCircle.haarAddCircle :=
    (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  have hcoeff (n : ℕ) : ∫ t : AddCircle (1 : ℝ), F n t ∂AddCircle.haarAddCircle =
      (Real.exp (-s) : ℂ) *
        (((s ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * (rwStepProb n (y - x) : ℂ)) := by
    change ∫ t : AddCircle (1 : ℝ),
        ((Real.exp (-s) * (s ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) *
          ((cosCirc t : ℂ) ^ n * fourier (T := (1 : ℝ)) (y - x) t) ∂AddCircle.haarAddCircle = _
    rw [integral_const_mul, integral_cosCirc_pow_mul_fourier]
    have hneg : rwStepProb n (-(y - x)) = rwStepProb n (y - x) := rwStepProb_neg n (y - x)
    rw [hneg, Complex.ofReal_mul]; ring
  rw [hint_tsum, tsum_congr hcoeff]
  have hs_C : Summable fun n : ℕ ↦
      ((s ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * (rwStepProb n (y - x) : ℂ) :=
    (Complex.ofRealCLM.hasSum (summable_rwSemigroup_series hs (y - x)).hasSum).summable.congr
      fun n ↦ by simp [Complex.ofRealCLM_apply]
  rw [hs_C.tsum_mul_left]
  dsimp [rwSemigroup]
  rw [Complex.ofReal_mul, Complex.ofReal_tsum]
  congr 1
  exact tsum_congr fun n ↦ by rw [Complex.ofReal_mul]

private lemma symbolCirc_eq_level_finite {s : ℝ} (hs : 0 < s) (μ : ℝ) :
    {t : AddCircle (1 : ℝ) | symbolCirc s t = μ}.Finite := by
  let S1 : Set ℝ := Icc 0 (1 / 2)
  let S2 : Set ℝ := Icc (1 / 2) 1
  have hanti : StrictAntiOn (fun r : ℝ ↦ symbolCirc s (r : AddCircle (1 : ℝ))) S1 := by
    intro a ha b hb hab
    dsimp [symbolCirc]; rw [cosCirc_coe_apply, cosCirc_coe_apply]
    refine Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left (sub_lt_sub_right ?_ 1) hs)
    exact Real.strictAntiOn_cos
      ⟨by nlinarith [Real.pi_pos, ha.1], by nlinarith [Real.pi_pos, ha.2]⟩
      ⟨by nlinarith [Real.pi_pos, hb.1], by nlinarith [Real.pi_pos, hb.2]⟩
      (mul_lt_mul_of_pos_left hab (by positivity))
  have hmono : StrictMonoOn (fun r : ℝ ↦ symbolCirc s (r : AddCircle (1 : ℝ))) S2 := by
    intro a ha b hb hab
    dsimp [symbolCirc]; rw [cosCirc_coe_apply, cosCirc_coe_apply]
    rw [← Real.cos_two_pi_sub (2 * Real.pi * a), ← Real.cos_two_pi_sub (2 * Real.pi * b)]
    refine Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left (sub_lt_sub_right ?_ 1) hs)
    have hlt : 2 * Real.pi - 2 * Real.pi * b < 2 * Real.pi - 2 * Real.pi * a := by
      linarith [mul_lt_mul_of_pos_left hab (by positivity : 0 < 2 * Real.pi)]
    exact Real.strictAntiOn_cos
      ⟨by nlinarith [Real.pi_pos, hb.2], by nlinarith [Real.pi_pos, hb.1]⟩
      ⟨by nlinarith [Real.pi_pos, ha.2], by nlinarith [Real.pi_pos, ha.1]⟩ hlt
  have hsub1 : ({r ∈ S1 | symbolCirc s (r : AddCircle (1 : ℝ)) = μ}).Subsingleton := by
    rintro a ⟨ha, rfl⟩ b ⟨hb, hab⟩
    exact hanti.injOn ha hb hab.symm
  have hsub2 : ({r ∈ S2 | symbolCirc s (r : AddCircle (1 : ℝ)) = μ}).Subsingleton := by
    rintro a ⟨ha, rfl⟩ b ⟨hb, hab⟩
    exact hmono.injOn ha hb hab.symm
  have hcov : {t : AddCircle (1 : ℝ) | symbolCirc s t = μ} ⊆
      ((fun r : ℝ ↦ (r : AddCircle (1 : ℝ))) ''
        {r ∈ S1 | symbolCirc s (r : AddCircle (1 : ℝ)) = μ}) ∪
      ((fun r : ℝ ↦ (r : AddCircle (1 : ℝ))) ''
        {r ∈ S2 | symbolCirc s (r : AddCircle (1 : ℝ)) = μ}) := by
    intro t ht
    let r : ℝ := (AddCircle.equivIco (1 : ℝ) 0 t : ℝ)
    have hr_mem : r ∈ Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco (1 : ℝ) 0 t).2
    have hrt : (r : AddCircle (1 : ℝ)) = t :=
      AddCircle.equivIco (1 : ℝ) 0 |>.symm_apply_apply t
    rw [zero_add] at hr_mem
    by_cases hr_le : r ≤ 1 / 2
    · exact Or.inl ⟨r, ⟨⟨hr_mem.1, hr_le⟩, hrt ▸ ht⟩, hrt⟩
    · exact Or.inr ⟨r, ⟨⟨le_of_not_ge hr_le, hr_mem.2.le⟩, hrt ▸ ht⟩, hrt⟩
  exact ((hsub1.finite.image _).union (hsub2.finite.image _)).subset hcov

private lemma rwSemigroup_no_l2_eigenvector {s : ℝ} (hs : 0 < s) (μ : ℝ) (f : ℤ → ℝ)
    (hf2 : Summable fun x : ℤ ↦ (f x) ^ 2)
    (heig : ∀ x : ℤ, ∑' y : ℤ, rwSemigroup s x y * f y = μ * f x) :
    ∀ x : ℤ, f x = 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hfC : Memℓp (fun x : ℤ ↦ (f x : ℂ)) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa [Real.norm_eq_abs, sq_abs] using hf2
  let v : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨fun x ↦ (f x : ℂ), hfC⟩
  let u : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) := fourierBasis.repr.symm v
  have hcoeff_u (x : ℤ) : fourierCoeff (T := (1 : ℝ)) u x = (f x : ℂ) := by
    rw [← fourierBasis_repr u x]
    exact congrArg (fun w : lp (fun _ : ℤ ↦ ℂ) 2 ↦ w x) (fourierBasis.repr.apply_symm_apply v)
  have hsum_u : HasSum (fun y : ℤ ↦ (f y : ℂ) • fourierLp (T := (1 : ℝ)) 2 y) u := by
    simpa only [hcoeff_u] using hasSum_fourier_series_L2 u
  have hw_aesm : AEStronglyMeasurable
      (fun t : AddCircle (1 : ℝ) ↦ (symbolCirc s t : ℂ) * u t)
      AddCircle.haarAddCircle :=
    (Complex.continuous_ofReal.comp (symbolCirc s).continuous).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u)
  have hw_mem : MemLp (fun t : AddCircle (1 : ℝ) ↦ (symbolCirc s t : ℂ) * u t) 2
      AddCircle.haarAddCircle := by
    refine (Lp.memLp u).norm.mono' hw_aesm (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_symbolCirc_le_one hs.le t)
  let w : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) := hw_mem.toLp _
  have hw_eq : w = (μ : ℂ) • u := by
    apply fourierBasis.repr.injective
    ext x
    change (fourierBasis.repr w) x = (fourierBasis.repr ((μ : ℂ) • u)) x
    rw [fourierBasis_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, fourierBasis_repr]
    let g_x_cont : C(AddCircle (1 : ℝ), ℂ) :=
      ⟨fun t ↦ (symbolCirc s t : ℂ) * fourier (T := (1 : ℝ)) x t,
        (Complex.continuous_ofReal.comp (symbolCirc s).continuous).mul (fourier x).continuous⟩
    let g_x : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g_x_cont
    have hinner_fourier (y : ℤ) :
        ⟪g_x, fourierLp (T := (1 : ℝ)) 2 y⟫_ℂ = (rwSemigroup s x y : ℂ) := by
      rw [L2.inner_def]
      have hint : (∫ t : AddCircle (1 : ℝ),
          inner ℂ ((g_x : AddCircle (1 : ℝ) → ℂ) t)
            ((fourierLp (T := (1 : ℝ)) 2 y : AddCircle (1 : ℝ) → ℂ) t)
            ∂AddCircle.haarAddCircle) =
          ∫ t : AddCircle (1 : ℝ), (symbolCirc s t : ℂ) * fourier (T := (1 : ℝ)) (-x) t *
            fourier (T := (1 : ℝ)) y t ∂AddCircle.haarAddCircle := by
        refine integral_congr_ae ?_
        filter_upwards
          [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle g_x_cont,
          coeFn_fourierLp (T := (1 : ℝ)) 2 y] with t hg hf
        rw [hg, hf]
        have hg_val : g_x_cont t = (symbolCirc s t : ℂ) * (fourier (T := (1 : ℝ)) x t : ℂ) := rfl
        have hconj : starRingEnd ℂ (fourier (T := (1 : ℝ)) x t : ℂ) =
            (fourier (T := (1 : ℝ)) (-x) t : ℂ) :=
          (fourier_neg (T := (1 : ℝ)) (n := x) (x := t)).symm
        rw [hg_val, RCLike.inner_apply', map_mul, Complex.conj_ofReal, hconj]
      rw [hint, integral_symbolCirc_fourier hs.le x y]
    have hinner_sum : HasSum (fun y : ℤ ↦ (f y : ℂ) * (rwSemigroup s x y : ℂ)) ⟪g_x, u⟫_ℂ := by
      have hc := (innerSL ℂ g_x).hasSum hsum_u
      refine hc.congr_fun fun y ↦ ?_
      change _ = ⟪g_x, (f y : ℂ) • fourierLp (T := (1 : ℝ)) 2 y⟫_ℂ
      rw [inner_smul_right, hinner_fourier y]
    have hcoeff_w : fourierCoeff (T := (1 : ℝ)) w x = ⟪g_x, u⟫_ℂ := by
      rw [fourierCoeff, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards
        [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle g_x_cont,
        hw_mem.coeFn_toLp] with t hg hw'
      rw [hg, hw']
      have hg_val : g_x_cont t = (symbolCirc s t : ℂ) * (fourier (T := (1 : ℝ)) x t : ℂ) := rfl
      have hconj : starRingEnd ℂ (fourier (T := (1 : ℝ)) x t : ℂ) =
          (fourier (T := (1 : ℝ)) (-x) t : ℂ) :=
        (fourier_neg (T := (1 : ℝ)) (n := x) (x := t)).symm
      rw [hg_val, RCLike.inner_apply', map_mul, Complex.conj_ofReal, hconj, smul_eq_mul]
      ring
    have hsum_real : (∑' y : ℤ, (f y : ℂ) * (rwSemigroup s x y : ℂ)) = ((μ * f x : ℝ) : ℂ) := by
      rw [← heig x, Complex.ofReal_tsum]
      refine tsum_congr fun y ↦ by push_cast; ring
    rw [hcoeff_w, ← hinner_sum.tsum_eq, hsum_real, hcoeff_u x, smul_eq_mul]
    push_cast; ring
  have hae_mul : ∀ᵐ t ∂AddCircle.haarAddCircle,
      ((symbolCirc s t - μ : ℝ) : ℂ) * u t = 0 := by
    have hae_w := hw_mem.coeFn_toLp
    have hae_smul : (w : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun t ↦ (μ : ℂ) * u t := by
      rw [hw_eq]
      filter_upwards [Lp.coeFn_smul (μ : ℂ) u] with t ht
      simpa [smul_eq_mul] using ht
    filter_upwards [hae_w, hae_smul] with t hwt hst
    have heq : (symbolCirc s t : ℂ) * u t = (μ : ℂ) * u t := hwt.symm.trans hst
    push_cast
    rw [sub_mul, heq, sub_self]
  have hae_ne : ∀ᵐ t ∂AddCircle.haarAddCircle, symbolCirc s t ≠ μ := by
    have hnull : AddCircle.haarAddCircle {t : AddCircle (1 : ℝ) | symbolCirc s t = μ} = 0 := by
      rw [← Set.biUnion_of_singleton {t : AddCircle (1 : ℝ) | symbolCirc s t = μ}]
      have hfin := symbolCirc_eq_level_finite hs μ
      refine measure_biUnion_null_iff hfin.countable |>.2 fun t _ ↦
        haarAddCircle_singleton_eq_zero t
    exact ae_iff.2 (by simpa [ne_eq, not_not] using hnull)
  have hu_zero_ae : (u : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle] 0 := by
    filter_upwards [hae_mul, hae_ne] with t hmul hne
    have hc : ((symbolCirc s t - μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hne)
    exact (mul_eq_zero.1 hmul).resolve_left hc
  have hu0 : u = 0 := Lp.ext (hu_zero_ae.trans (Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle).symm)
  intro x
  have hc0 : (f x : ℂ) = 0 := by
    rw [← hcoeff_u x, hu0]
    simp [fourierCoeff]
  exact Complex.ofReal_eq_zero.1 hc0

/-- Continuous-time simple symmetric random walk semigroup $(P_s)_{s \ge 0}$ on $\mathcal{S} =
\mathbb{Z}$ (`\label{ex:semigroup-mercer}`, `main.tex:282, 758-803`, `arXiv:2606.22967v1`):
for $s \ge 0$, `rwSemigroup s` satisfies $P_0 = I$, $P_{s+t} = P_s P_t$, row-sum $1$, symmetry and
reversibility wrt $\pi \equiv 1$, and strict positivity for $s > 0$. For every $s > 0$,
`G := symmMarkovKernel (rwSemigroup s) (fun _ ↦ 1)` equals `rwSemigroup s`, is bounded by $1$, is
a Mercer kernel, and drives a classical `PreGelationSystem ℤ`, yet **admits no nonzero
$\ell^2(\mathbb{Z})$ eigenvector** (hence no orthonormal $\ell^2(\mathbb{Z})$ eigenbasis
expansion). -/
theorem counterexample_semigroup_Z_no_l2_eigenvector :
    let π : ℤ → ℝ := fun _ ↦ 1
    (∀ x : ℤ, 0 < π x) ∧
    (∀ x y : ℤ, rwSemigroup 0 x y = if x = y then 1 else 0) ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x y : ℤ,
      HasSum (fun z : ℤ ↦ rwSemigroup s x z * rwSemigroup t z y) (rwSemigroup (s + t) x y)) ∧
    ∀ s : ℝ, 0 < s →
      (∀ x y : ℤ, 0 < rwSemigroup s x y) ∧
      (∀ x : ℤ, HasSum (rwSemigroup s x) 1) ∧
      (∀ x y : ℤ, π x * rwSemigroup s x y = π y * rwSemigroup s y x) ∧
      symmMarkovKernel (rwSemigroup s) π = rwSemigroup s ∧
      IsBoundedNonnegKernel (symmMarkovKernel (rwSemigroup s) π) 1 ∧
      IsMercerKernel (symmMarkovKernel (rwSemigroup s) π) ∧
      (∃ sys : PreGelationSystem ℤ,
        sys.G = symmMarkovKernel (rwSemigroup s) π ∧
        (∀ x y : ℤ, 0 < sys.G x y) ∧
        IsMonodisperseIC (sys.lam 0)) ∧
      (∀ (μ : ℝ) (f : ℤ → ℝ),
        Summable (fun x : ℤ ↦ (f x) ^ 2) →
        (∀ x : ℤ, ∑' y : ℤ, symmMarkovKernel (rwSemigroup s) π x y * f y = μ * f x) →
        ∀ x : ℤ, f x = 0) ∧
      (¬ ∃ (ψ : ℤ → ℝ) (σ : ℝ),
        Summable (fun x : ℤ ↦ (ψ x) ^ 2) ∧
        (∑' x : ℤ, (ψ x) ^ 2 = 1) ∧
        ∀ x : ℤ, HasSum (fun y : ℤ ↦ symmMarkovKernel (rwSemigroup s) π x y * ψ y) (σ * ψ x)) := by
  intro π
  refine ⟨fun _ ↦ zero_lt_one, rwSemigroup_zero,
    fun s t hs ht x y ↦ hasSum_rwSemigroup_comp hs ht x y, fun s hs ↦ ?_⟩
  have hpos := fun x y ↦ rwSemigroup_pos hs x y
  have hrow := fun x ↦ hasSum_rwSemigroup hs.le x
  have hrev : ∀ x y : ℤ, π x * rwSemigroup s x y = π y * rwSemigroup s y x := fun x y ↦ by
    simp [π, rwSemigroup_symm s x y]
  have hrev_half : ∀ x y : ℤ, π x * rwSemigroup (s / 2) x y = π y * rwSemigroup (s / 2) y x :=
    fun x y ↦ by simp [π, rwSemigroup_symm (s / 2) x y]
  have hsemi : ∀ x y : ℤ,
      HasSum (fun z : ℤ ↦ rwSemigroup (s / 2) x z * rwSemigroup (s / 2) z y) (rwSemigroup s x y) :=
    fun x y ↦ by
      simpa only [add_halves s] using
        hasSum_rwSemigroup_comp (half_pos hs).le (half_pos hs).le x y
  have hsymm_eq : symmMarkovKernel (rwSemigroup s) π = rwSemigroup s := by
    ext x y; simp [symmMarkovKernel_apply, π]
  have hGbdd : IsBoundedNonnegKernel (symmMarkovKernel (rwSemigroup s) π) 1 :=
    symmMarkovKernel_isBoundedNonnegKernel (fun _ ↦ zero_lt_one) (fun x y ↦ (hpos x y).le)
      hrow hrev_half hrev hsemi
  have hGm : IsMercerKernel (symmMarkovKernel (rwSemigroup s) π) :=
    symmMarkovKernel_isMercerKernel (fun _ ↦ zero_lt_one) (fun x y ↦ (hpos x y).le)
      hrow hrev_half hrev hsemi
  obtain ⟨sys, hsysG, _, _, hsysIC, _, _⟩ :=
    exists_preGelationSystem_of_probProfile hGbdd (isProbProfile_single (0 : ℤ))
  have hno_eig : ∀ (μ : ℝ) (f : ℤ → ℝ),
      Summable (fun x : ℤ ↦ (f x) ^ 2) →
      (∀ x : ℤ, ∑' y : ℤ, symmMarkovKernel (rwSemigroup s) π x y * f y = μ * f x) →
      ∀ x : ℤ, f x = 0 := by
    intro μ f hf2 heig
    rw [hsymm_eq] at heig
    exact rwSemigroup_no_l2_eigenvector hs μ f hf2 heig
  refine ⟨hpos, hrow, hrev, hsymm_eq, hGbdd, hGm,
    ⟨sys, hsysG, fun x y ↦ by rw [hsysG, hsymm_eq]; exact hpos x y, hsysIC⟩, hno_eig, ?_⟩
  rintro ⟨ψ, σ, hψ2, hnorm1, hψ_eig⟩
  have hzero : ∀ x : ℤ, ψ x = 0 := hno_eig σ ψ hψ2 fun x ↦ (hψ_eig x).tsum_eq
  simp [hzero] at hnorm1

end Discrepancy3Z

end Papers.arxiv_2606_22967
