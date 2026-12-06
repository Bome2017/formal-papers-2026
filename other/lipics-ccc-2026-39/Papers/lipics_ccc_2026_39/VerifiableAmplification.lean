module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj, "Faux
   Determinism", lipics-ccc-2026-39, DOI: https://doi.org/10.4230/LIPIcs.CCC.2026.39. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2026_39.Defs

import Papers.lipics_ccc_2026_39.TreeOfORs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Verifiable Search Amplification and Adversarial Reductions

This module formalizes Lemma 23 (subsampling randomized solvers to `O(n)` deterministic decision
trees) and the classical and quantum reductions from verifiable search problems to `FIND1`
(components of Theorem 22) in Shalev Ben-David and M. H. Ebtehaj, *Faux Determinism* (LIPIcs
CCC 2026, DOI `10.4230/LIPIcs.CCC.2026.39`), on standard Lean axioms.

## Main definitions

- `uniformTupleDist`: uniform randomized decision tree over a finite tuple of trees.
- `bindDTree`, `composeTree`, `composeRandTree`: tree composition reducing verifiable search
  problems `S` with verifier `Vs` and tree tuple `Ts` to `FIND1_m`.
- `reduceClassicalAdv`: 1-to-1 classical adversary reduction from `composeTree` to `FIND1_m`.
- `encIdx`: one-hot XOR register encoding on `Fin m`.

## Main results

- `lemma_23_exists_tuple`, `lemma_23`: Lemma 23 — a randomized solver with error `≤ 1/3` can be
  subsampled to a uniform distribution over `O(n)` decision trees of the same depth with error
  `≤ 1/2` on every `x ∈ dom(S)`.
- `theorem_22_classical`: 1-to-1 classical security preservation under `composeRandTree`.
- `theorem_22_quantum`: 2-query-per-call quantum security preservation under `composeRandTree`.
-/

public section

namespace Papers.lipics_ccc_2026_39

open Cslib Cslib.BitString Cslib.Quantum QueryComplexity

/-! ### Private probability and arithmetic utilities -/

private lemma summable_pmf_toReal {α : Type*} (p : PMF α) :
    Summable fun a => (p a).toReal :=
  ENNReal.summable_toReal (by simp [PMF.tsum_coe])

private lemma tsum_pmf_toReal {α : Type*} (p : PMF α) :
    ∑' a, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun a => p.apply_ne_top a), PMF.tsum_coe, ENNReal.toReal_one]

private lemma pmf_toOuterMeasure_toReal_eq_tsum {α : Type*} (p : PMF α) (s : Set α) :
    (p.toOuterMeasure s).toReal =
      ∑' a, by classical exact if a ∈ s then (p a).toReal else 0 := by
  classical
  rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq]
  · congr 1; ext a; by_cases ha : a ∈ s <;> simp [ha]
  · intro a; by_cases ha : a ∈ s
    · simpa [Set.indicator_of_mem ha] using p.apply_ne_top a
    · simp [Set.indicator_of_notMem ha]

private lemma tsum_pmf_map_mul {α β : Type*} (f : α → β) (p : PMF α) (g : β → ℝ)
    (hg0 : ∀ b, 0 ≤ g b) (hg1 : ∀ b, g b ≤ 1) :
    (∑' b : β, ((PMF.map f p) b).toReal * g b) = ∑' a : α, (p a).toReal * g (f a) := by
  classical
  have hs : Summable fun a : α => (p a).toReal * g (f a) :=
    (summable_pmf_toReal p).of_nonneg_of_le
      (fun a => mul_nonneg ENNReal.toReal_nonneg (hg0 (f a)))
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (hg1 (f a)))
  let e : α ≃ (b : β) × { a : α // f a = b } :=
    { toFun := fun a => ⟨f a, ⟨a, rfl⟩⟩
      invFun := fun s => s.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨b, ⟨a, hab⟩⟩ => by subst hab; rfl }
  have hs_sig : Summable fun s : (b : β) × { a : α // f a = b } =>
      (p s.2.1).toReal * g (f s.2.1) := (e.symm.summable_iff).mpr hs
  have hfib : ∀ b : β,
      ((PMF.map f p) b).toReal * g b =
        ∑' c : { a : α // f a = b }, (p c.1).toReal * g (f c.1) := fun b => by
    rw [PMF.map_apply]
    have hsub : (∑' a : α, if b = f a then p a else 0) =
        ∑' c : { a : α // f a = b }, p c.1 := by
      have hind : (fun a : α => if b = f a then p a else 0) = { a : α | f a = b }.indicator p := by
        ext a; by_cases h : f a = b
        · rw [Set.indicator_of_mem h, ite_eq_left h.symm]
        · rw [Set.indicator_of_notMem h, ite_eq_right (Ne.symm h)]
      rw [hind]; exact (tsum_subtype { a : α | f a = b } (fun a => p a)).symm
    have htoReal : (∑' c : { a : α // f a = b }, p c.1).toReal =
        ∑' c : { a : α // f a = b }, (p c.1).toReal :=
      ENNReal.tsum_toReal_eq fun c => p.apply_ne_top c.1
    rw [hsub, htoReal, ← tsum_mul_right]
    congr 1; ext c; rw [c.2]
  have hsig : (∑' b : β, ∑' c : { a : α // f a = b }, (p c.1).toReal * g (f c.1)) =
      ∑' s : (b : β) × { a : α // f a = b }, (p s.2.1).toReal * g (f s.2.1) :=
    hs_sig.tsum_sigma.symm
  simp_rw [hfib]
  exact hsig.trans (e.symm.tsum_eq fun a => (p a).toReal * g (f a))

private lemma bernoulli_sub_le' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (d : ℕ) :
    1 - (d : ℝ) * x ≤ (1 - x) ^ d := by
  induction d with
  | zero => simp
  | succ m ih =>
    have h1 : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (m : ℝ) * x * x := by positivity
    rw [pow_succ, Nat.cast_succ]; linarith

private lemma four_mul_add_six_le_two_pow {k : ℕ} (hk : 5 ≤ k) : 4 * k + 6 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

private noncomputable def expectPow {α : Type*} (p : PMF α) :
    (m : ℕ) → ((Fin m → α) → ℝ) → ℝ
  | 0, g => g Fin.elim0
  | m + 1, g => ∑' a : α, (p a).toReal * expectPow p m (fun f => g (Fin.cons a f))

private lemma expectPow_bounds {α : Type*} (p : PMF α) :
    ∀ (m : ℕ) (g : (Fin m → α) → ℝ) (C : ℝ), 0 ≤ C →
      (∀ f, 0 ≤ g f) → (∀ f, g f ≤ C) → 0 ≤ expectPow p m g ∧ expectPow p m g ≤ C
  | 0, _, _, _, h0, hle => ⟨h0 _, hle _⟩
  | m + 1, g, C, hC, h0, hle => by
    have hih := fun a => expectPow_bounds p m (fun f => g (Fin.cons a f)) C hC
      (fun f => h0 _) (fun f => hle _)
    have hsumm : Summable fun a => (p a).toReal * expectPow p m (fun f => g (Fin.cons a f)) :=
      ((summable_pmf_toReal p).mul_right C).of_nonneg_of_le
        (fun a => mul_nonneg ENNReal.toReal_nonneg (hih a).1)
        (fun a => mul_le_mul_of_nonneg_left (hih a).2 ENNReal.toReal_nonneg)
    refine ⟨tsum_nonneg fun a => mul_nonneg ENNReal.toReal_nonneg (hih a).1, ?_⟩
    calc ∑' a, (p a).toReal * expectPow p m (fun f => g (Fin.cons a f))
        ≤ ∑' a, (p a).toReal * C :=
          hsumm.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hih a).2 ENNReal.toReal_nonneg)
            ((summable_pmf_toReal p).mul_right C)
      _ = C := by rw [tsum_mul_right, tsum_pmf_toReal, one_mul]

private lemma expectPow_summable {α : Type*} (p : PMF α) (m : ℕ)
    (g : (Fin (m + 1) → α) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h0 : ∀ f, 0 ≤ g f) (hle : ∀ f, g f ≤ C) :
    Summable fun a => (p a).toReal * expectPow p m (fun f => g (Fin.cons a f)) :=
  ((summable_pmf_toReal p).mul_right C).of_nonneg_of_le
    (fun _a => mul_nonneg ENNReal.toReal_nonneg
      (expectPow_bounds p m _ C hC (fun _f => h0 _) (fun _f => hle _)).1)
    (fun _a => mul_le_mul_of_nonneg_left
      (expectPow_bounds p m _ C hC (fun _f => h0 _) (fun _f => hle _)).2 ENNReal.toReal_nonneg)

private lemma expectPow_mono {α : Type*} (p : PMF α) :
    ∀ (m : ℕ) (g₁ g₂ : (Fin m → α) → ℝ) (C : ℝ), 0 ≤ C →
      (∀ f, 0 ≤ g₁ f) → (∀ f, g₁ f ≤ C) →
      (∀ f, 0 ≤ g₂ f) → (∀ f, g₂ f ≤ C) →
      (∀ f, g₁ f ≤ g₂ f) → expectPow p m g₁ ≤ expectPow p m g₂
  | 0, _, _, _, _, _, _, _, _, hle => hle _
  | m + 1, g₁, g₂, C, hC, h01, hc1, h02, hc2, hle =>
    (expectPow_summable p m g₁ C hC h01 hc1).tsum_le_tsum
      (fun _a => mul_le_mul_of_nonneg_left
        (expectPow_mono p m _ _ C hC (fun _f => h01 _) (fun _f => hc1 _)
          (fun _f => h02 _) (fun _f => hc2 _) (fun _f => hle _))
        ENNReal.toReal_nonneg)
      (expectPow_summable p m g₂ C hC h02 hc2)

private lemma expectPow_mul_const {α : Type*} (p : PMF α) (c : ℝ) :
    ∀ (m : ℕ) (g : (Fin m → α) → ℝ),
      expectPow p m (fun f => c * g f) = c * expectPow p m g
  | 0, _ => rfl
  | m + 1, g => by
    simp only [expectPow, expectPow_mul_const p c m]
    have hrew : (fun a : α => (p a).toReal * (c * expectPow p m fun f => g (Fin.cons a f))) =
        fun a : α => c * ((p a).toReal * expectPow p m fun f => g (Fin.cons a f)) := by
      ext a; ring
    rw [hrew, tsum_mul_left]

private lemma expectPow_prod {α : Type*} (p : PMF α) (h : α → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hh0 : ∀ a, 0 ≤ h a) (hhC : ∀ a, h a ≤ C) :
    ∀ m : ℕ, expectPow p m (fun f => ∏ i : Fin m, h (f i)) = (∑' a : α, (p a).toReal * h a) ^ m
  | 0 => by simp [expectPow]
  | m + 1 => by
    unfold expectPow
    have hstep : ∀ a : α,
        expectPow p m (fun f : Fin m → α =>
          ∏ i : Fin (m + 1), h (Fin.cons (α := fun _ => α) a f i)) =
        h a * expectPow p m (fun f : Fin m → α => ∏ i : Fin m, h (f i)) := fun a => by
      have hprod : (fun f : Fin m → α =>
            ∏ i : Fin (m + 1), h (Fin.cons (α := fun _ => α) a f i)) =
          fun f : Fin m → α => h a * ∏ i : Fin m, h (f i) := by
        ext f; rw [Fin.prod_univ_succ]; simp
      rw [hprod, expectPow_mul_const]
    simp_rw [hstep, expectPow_prod p h C hC hh0 hhC m]
    have hrew : (fun a : α => (p a).toReal * (h a * (∑' b : α, (p b).toReal * h b) ^ m)) =
        fun a : α => ((p a).toReal * h a) * (∑' b : α, (p b).toReal * h b) ^ m := by
      ext a; ring
    rw [hrew, tsum_mul_right, pow_succ']

private lemma expectPow_add {α : Type*} (p : PMF α) :
    ∀ (m : ℕ) (g₁ g₂ : (Fin m → α) → ℝ) (C₁ C₂ : ℝ), 0 ≤ C₁ → 0 ≤ C₂ →
      (∀ f, 0 ≤ g₁ f) → (∀ f, g₁ f ≤ C₁) →
      (∀ f, 0 ≤ g₂ f) → (∀ f, g₂ f ≤ C₂) →
      expectPow p m (fun f => g₁ f + g₂ f) = expectPow p m g₁ + expectPow p m g₂
  | 0, _, _, _, _, _, _, _, _, _, _ => rfl
  | m + 1, g₁, g₂, C₁, C₂, hC1, hC2, h01, hc1, h02, hc2 => by
    have hih : ∀ a : α,
        expectPow p m (fun f => g₁ (Fin.cons a f) + g₂ (Fin.cons a f)) =
        expectPow p m (fun f => g₁ (Fin.cons a f)) +
        expectPow p m (fun f => g₂ (Fin.cons a f)) := fun a =>
      expectPow_add p m _ _ C₁ C₂ hC1 hC2 (fun f => h01 _) (fun f => hc1 _)
        (fun f => h02 _) (fun f => hc2 _)
    unfold expectPow
    simp_rw [hih, mul_add]
    exact (expectPow_summable p m g₁ C₁ hC1 h01 hc1).tsum_add
      (expectPow_summable p m g₂ C₂ hC2 h02 hc2)

private lemma expectPow_zero_fun {α : Type*} (p : PMF α) :
    ∀ m : ℕ, expectPow p m (fun _ => (0 : ℝ)) = 0
  | 0 => rfl
  | m + 1 => by simp [expectPow, expectPow_zero_fun p m]

private lemma expectPow_sum_finset {α ι : Type*} (p : PMF α) (s : Finset ι) (m : ℕ)
    (G : ι → (Fin m → α) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h0 : ∀ i f, 0 ≤ G i f) (hC_le : ∀ i f, G i f ≤ C) :
    expectPow p m (fun f => ∑ i ∈ s, G i f) = ∑ i ∈ s, expectPow p m (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using expectPow_zero_fun p m
  | @insert x t hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hadd := expectPow_add p m (G x) (fun f => ∑ i ∈ t, G i f) C ((t.card : ℝ) * C)
      hC (mul_nonneg (Nat.cast_nonneg _) hC) (h0 x) (hC_le x)
      (fun f => Finset.sum_nonneg fun i _ => h0 i f)
      (fun f => by
        calc ∑ i ∈ t, G i f ≤ ∑ _i ∈ t, C := Finset.sum_le_sum fun i _ => hC_le i f
          _ = (t.card : ℝ) * C := by simp)
    rw [hadd, ih]

private lemma exists_lt_one_of_expectPow_lt_one {α : Type*} (p : PMF α) :
    ∀ (m : ℕ) (g : (Fin m → α) → ℝ) (C : ℝ), 0 ≤ C →
      (∀ f, 0 ≤ g f) → (∀ f, g f ≤ C) → expectPow p m g < 1 →
      ∃ f : Fin m → α, (∀ i : Fin m, f i ∈ p.support) ∧ g f < 1
  | 0, g, _, _, _, _, hlt => ⟨Fin.elim0, fun i => i.elim0, hlt⟩
  | m + 1, g, C, hC, h0, hle, hlt => by
    have hex : ∃ a ∈ p.support, expectPow p m (fun f => g (Fin.cons a f)) < 1 := by
      by_contra hnot
      push Not at hnot
      have hterm : ∀ a : α, (p a).toReal ≤
          (p a).toReal * expectPow p m (fun f => g (Fin.cons a f)) := fun a => by
        by_cases ha : a ∈ p.support
        · exact le_mul_of_one_le_right ENNReal.toReal_nonneg (hnot a ha)
        · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
      have hge : 1 ≤ expectPow p (m + 1) g := by
        rw [← tsum_pmf_toReal p]
        exact (summable_pmf_toReal p).tsum_le_tsum hterm (expectPow_summable p m g C hC h0 hle)
      linarith
    obtain ⟨a, ha, hlt_a⟩ := hex
    obtain ⟨f, hf_supp, hgf⟩ := exists_lt_one_of_expectPow_lt_one p m
      (fun f => g (Fin.cons a f)) C hC (fun f => h0 _) (fun f => hle _) hlt_a
    exact ⟨Fin.cons a f, Fin.cases ha hf_supp, hgf⟩

/-! ### Part 1: Lemma 23 (Subsampling randomized solvers to `O(n)` trees) -/

/-- **Lemma 23 (tuple form)**: given any randomized solver `R` for `S` with error at most `1/3`,
for `m = 12 * n + 12` there exist `m` deterministic trees `Ts : Fin m → DTree (Fin n) Bool O` in
`R.dist.support` such that for every `x ∈ S.dom`, at least `m / 2` of the trees output a valid
solution (`m ≤ 2 * |{i | S x ((Ts i).eval x)}|`). -/
theorem lemma_23_exists_tuple {n : ℕ} {O : Type*} (S : SearchRel n O)
    (R : RandDTree (Fin n) Bool O) (hR : IsRandSolver S (1 / 3) R) :
    ∃ Ts : Fin (12 * n + 12) → DTree (Fin n) Bool O,
      (∀ i, Ts i ∈ R.dist.support) ∧
      ∀ x ∈ S.dom,
        12 * n + 12 ≤ 2 * Nat.card { i : Fin (12 * n + 12) // S x ((Ts i).eval x) } := by
  classical
  let k : ℕ := 6 * n + 6
  let m : ℕ := 12 * n + 12
  have hm_eq : m = 2 * k := by omega
  let w : BitString n → DTree (Fin n) Bool O → ℝ := fun x T =>
    if S x (T.eval x) then 1 else 2
  let bad : BitString n → (Fin m → DTree (Fin n) Bool O) → ℝ := fun x Ts =>
    if k ≤ (Finset.univ.filter fun i : Fin m => ¬ S x ((Ts i).eval x)).card then 1 else 0
  let G : BitString n → (Fin m → DTree (Fin n) Bool O) → ℝ := fun x Ts =>
    if x ∈ S.dom then bad x Ts else 0
  have hw_bounds : ∀ x T, 0 ≤ w x T ∧ w x T ≤ 2 := fun x T => by
    dsimp only [w]; split_ifs <;> norm_num
  have hbad_le_prod : ∀ x Ts, (2 : ℝ) ^ k * bad x Ts ≤ ∏ i : Fin m, w x (Ts i) := by
    intro x Ts
    dsimp only [bad]
    split_ifs with hk_le
    · rw [mul_one]
      let failSet := Finset.univ.filter fun i : Fin m => ¬ S x ((Ts i).eval x)
      have hprod_eq : (∏ i : Fin m, w x (Ts i)) = (2 : ℝ) ^ failSet.card := by
        have hrew : (fun i : Fin m => w x (Ts i)) =
            fun i => if i ∈ failSet then (2 : ℝ) else 1 := by
          ext i; dsimp only [w, failSet]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp_all
        rw [hrew, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 2; ext i; simp [failSet]
      rw [hprod_eq]
      exact pow_le_pow_right₀ (by norm_num) hk_le
    · rw [mul_zero]
      exact Finset.prod_nonneg fun i _ => (hw_bounds x (Ts i)).1
  have hsingle_exp : ∀ x ∈ S.dom,
      ∑' T : DTree (Fin n) Bool O, (R.dist T).toReal * w x T ≤ 4 / 3 := by
    intro x hx
    have hrew : (fun T : DTree (Fin n) Bool O => (R.dist T).toReal * w x T) =
        fun T => (R.dist T).toReal +
          (if T ∈ { T : DTree (Fin n) Bool O | ¬ S x (T.eval x) }
            then (R.dist T).toReal else 0) := by
      ext T; dsimp only [w]; simp only [Set.mem_ofPred_eq]
      by_cases h1 : S x (T.eval x) <;> simp [h1]; ring
    have hs1 := summable_pmf_toReal R.dist
    have hs2 : Summable fun T : DTree (Fin n) Bool O =>
        if T ∈ { T : DTree (Fin n) Bool O | ¬ S x (T.eval x) }
          then (R.dist T).toReal else 0 :=
      hs1.of_nonneg_of_le (fun T => by split_ifs <;> positivity)
        (fun T => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
    have herr_eq : (∑' T : DTree (Fin n) Bool O,
        if T ∈ { T : DTree (Fin n) Bool O | ¬ S x (T.eval x) }
          then (R.dist T).toReal else 0) = R.errorProb S x := by
      rw [RandDTree.errorProb_def, pmf_toOuterMeasure_toReal_eq_tsum]
      congr 1; ext T; simp only [Set.mem_ofPred_eq]; convert rfl
    rw [hrew, hs1.tsum_add hs2, tsum_pmf_toReal, herr_eq]
    linarith [isRandSolver_iff.mp hR x hx]
  have hbad_exp : ∀ x ∈ S.dom, expectPow R.dist m (bad x) ≤ (8 / 9 : ℝ) ^ k := by
    intro x hx
    have h1 : expectPow R.dist m (fun Ts => (2 : ℝ) ^ k * bad x Ts) ≤
        expectPow R.dist m (fun Ts => ∏ i : Fin m, w x (Ts i)) :=
      expectPow_mono R.dist m _ _ ((2 : ℝ) ^ m) (by positivity)
        (fun Ts => mul_nonneg (by positivity) (by dsimp only [bad]; split_ifs <;> norm_num))
        (fun Ts => by
          calc (2 : ℝ) ^ k * bad x Ts ≤ (2 : ℝ) ^ k * 1 :=
                mul_le_mul_of_nonneg_left (by dsimp only [bad]; split_ifs <;> norm_num)
                  (by positivity)
            _ = (2 : ℝ) ^ k := mul_one _
            _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega))
        (fun Ts => Finset.prod_nonneg fun i _ => (hw_bounds x (Ts i)).1)
        (fun Ts => by
          have hle_s : ∀ s : Finset (Fin m), ∏ i ∈ s, w x (Ts i) ≤ (2 : ℝ) ^ s.card := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | @insert i t hi ih =>
              rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
              exact mul_le_mul (hw_bounds x (Ts i)).2 ih
                (Finset.prod_nonneg fun j _ => (hw_bounds x (Ts j)).1) (by norm_num)
          simpa using hle_s Finset.univ)
        (hbad_le_prod x)
    rw [expectPow_mul_const, expectPow_prod R.dist (w x) 2 (by norm_num)
      (fun T => (hw_bounds x T).1) (fun T => (hw_bounds x T).2)] at h1
    have hpow_le : (∑' T : DTree (Fin n) Bool O, (R.dist T).toReal * w x T) ^ m ≤
        (4 / 3 : ℝ) ^ m :=
      pow_le_pow_left₀
        (tsum_nonneg fun T => mul_nonneg ENNReal.toReal_nonneg (hw_bounds x T).1)
        (hsingle_exp x hx) m
    have h43 : (4 / 3 : ℝ) ^ m = (16 / 9 : ℝ) ^ k := by
      rw [hm_eq, pow_mul]; norm_num
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc expectPow R.dist m (bad x)
        ≤ (16 / 9 : ℝ) ^ k / (2 : ℝ) ^ k :=
          (le_div_iff₀' h2pos).mpr (h1.trans (hpow_le.trans_eq h43))
      _ = (8 / 9 : ℝ) ^ k := by rw [← div_pow]; norm_num
  have hG_exp : expectPow R.dist m (fun Ts => ∑ x : BitString n, G x Ts) < 1 := by
    rw [expectPow_sum_finset R.dist Finset.univ m G 1 zero_le_one
      (fun x Ts => by dsimp only [G, bad]; split_ifs <;> norm_num)
      (fun x Ts => by dsimp only [G, bad]; split_ifs <;> norm_num)]
    have hterm_le : ∀ x : BitString n, expectPow R.dist m (G x) ≤ (8 / 9 : ℝ) ^ k := fun x => by
      by_cases hx : x ∈ S.dom
      · have hG_eq : G x = bad x := by ext Ts; simp [G, hx]
        rw [hG_eq]; exact hbad_exp x hx
      · have hG_eq : G x = fun _ => 0 := by ext Ts; simp [G, hx]
        rw [hG_eq, expectPow_zero_fun]; positivity
    have hsum_le : (∑ x : BitString n, expectPow R.dist m (G x)) ≤
        (2 : ℝ) ^ n * (8 / 9 : ℝ) ^ k := by
      calc ∑ x : BitString n, expectPow R.dist m (G x)
          ≤ ∑ _x : BitString n, (8 / 9 : ℝ) ^ k := Finset.sum_le_sum fun x _ => hterm_le x
        _ = (2 : ℝ) ^ n * (8 / 9 : ℝ) ^ k := by simp [Fintype.card_bool]
    have h89 : (8 / 9 : ℝ) ^ 6 < 1 / 2 := by norm_num
    have hpow_lt : (8 / 9 : ℝ) ^ k < (1 / 2 : ℝ) ^ (n + 1) := by
      rw [show k = 6 * (n + 1) by omega, pow_mul]
      exact pow_lt_pow_left₀ h89 (by positivity) (Nat.succ_ne_zero n)
    calc (∑ x : BitString n, expectPow R.dist m (G x))
        ≤ (2 : ℝ) ^ n * (8 / 9 : ℝ) ^ k := hsum_le
      _ < (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n + 1) := mul_lt_mul_of_pos_left hpow_lt (by positivity)
      _ = 1 / 2 := by rw [pow_succ, one_div, inv_pow]; field_simp
      _ < 1 := by norm_num
  obtain ⟨Ts, hsupp, hlt1⟩ := exists_lt_one_of_expectPow_lt_one R.dist m
    (fun Ts => ∑ x : BitString n, G x Ts) ((2 : ℝ) ^ n) (by positivity)
    (fun Ts => Finset.sum_nonneg fun x _ => by dsimp only [G, bad]; split_ifs <;> norm_num)
    (fun Ts => by
      calc ∑ x : BitString n, G x Ts
          ≤ ∑ _x : BitString n, (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => by dsimp only [G, bad]; split_ifs <;> norm_num
        _ = (2 : ℝ) ^ n := by simp [Fintype.card_bool])
    hG_exp
  refine ⟨Ts, hsupp, fun x hx => ?_⟩
  have hGx_lt : G x Ts < 1 := by
    have hle : G x Ts ≤ ∑ y : BitString n, G y Ts :=
      Finset.single_le_sum (f := fun y => G y Ts)
        (fun y _ => by dsimp only [G, bad]; split_ifs <;> norm_num) (Finset.mem_univ x)
    exact lt_of_le_of_lt hle hlt1
  have hfail_lt : (Finset.univ.filter fun i : Fin m => ¬ S x ((Ts i).eval x)).card < k := by
    by_contra hge
    push Not at hge
    have h1 : G x Ts = 1 := by simp [G, bad, hx, hge]
    linarith
  let succSet := Finset.univ.filter fun i : Fin m => S x ((Ts i).eval x)
  have hpart : succSet.card +
      (Finset.univ.filter fun i : Fin m => ¬ S x ((Ts i).eval x)).card = m := by
    rw [← Finset.card_union_of_disjoint]
    · have hun : succSet ∪ (Finset.univ.filter fun i : Fin m => ¬ S x ((Ts i).eval x)) =
          Finset.univ := by
        ext i; simp only [succSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ => trivial, fun _ => em _⟩
      rw [hun, Finset.card_univ, Fintype.card_fin]
    · exact Finset.disjoint_left.mpr fun i ha hb =>
        (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  have hcard_eq : Nat.card { i : Fin (12 * n + 12) // S x ((Ts i).eval x) } = succSet.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard_eq]
  omega

/-- Uniform distribution over a finite tuple of deterministic decision trees `Ts : Fin m → DTree`.
-/
@[nolint defsWithUnderscore]
noncomputable def uniformTupleDist {n m : ℕ} [NeZero m] {O : Type*}
    (Ts : Fin m → DTree (Fin n) Bool O) : RandDTree (Fin n) Bool O where
  dist := PMF.map Ts (uniformPMF (Fin m))
  bddDepth := by
    refine ⟨Finset.univ.sup fun i : Fin m => (Ts i).depth, ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    rw [PMF.support_map] at hT
    obtain ⟨i, _, rfl⟩ := hT
    exact Finset.le_sup (f := fun i : Fin m => (Ts i).depth) (Finset.mem_univ i)

/-- **Lemma 23**: there exists a constant `c` (`c = 24`) such that for every `n ≥ 1` and every
randomized solver `R` for `S` with error at most `1/3`, there exists a randomized decision tree `R'`
supported uniformly on `m ≤ c * n` decision trees of depth at most `R.maxDepth` satisfying
`IsRandSolver S (1 / 2) R'`. -/
theorem lemma_23 : ∃ c : ℕ, 0 < c ∧
    ∀ (n : ℕ) [NeZero n] {O : Type*} (S : SearchRel n O) (R : RandDTree (Fin n) Bool O),
      IsRandSolver S (1 / 3) R →
      ∃ (m : ℕ) (_ : NeZero m), m ≤ c * n ∧ ∃ Ts : Fin m → DTree (Fin n) Bool O,
        (uniformTupleDist Ts).maxDepth ≤ R.maxDepth ∧
        IsRandSolver S (1 / 2) (uniformTupleDist Ts) := by
  classical
  refine ⟨24, by omega, fun n hn O S R hR => ?_⟩
  let m : ℕ := 12 * n + 12
  have _ : NeZero m := ⟨by omega⟩
  obtain ⟨Ts, hsupp, hgood⟩ := lemma_23_exists_tuple S R hR
  refine ⟨m, inferInstance, by have := hn.out; omega, Ts, ?_, ?_⟩
  · rw [RandDTree.maxDepth_le_iff]
    intro T hT
    unfold uniformTupleDist at hT; dsimp only at hT
    rw [PMF.support_map] at hT
    obtain ⟨i, _, rfl⟩ := hT
    exact (RandDTree.maxDepth_le_iff R).mp le_rfl (Ts i) (hsupp i)
  · rw [isRandSolver_iff]
    intro x hx
    rw [RandDTree.errorProb_def]
    unfold uniformTupleDist; dsimp only
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype]
    let failSet : Finset (Fin m) := Finset.univ.filter fun i : Fin m => ¬ S x ((Ts i).eval x)
    have hsum_eq :
        (∑ i : Fin m, (Ts ⁻¹' {T : DTree (Fin n) Bool O | ¬ S x (T.eval x)}).indicator
          (⇑(uniformPMF (Fin m))) i) =
          ((failSet.card : ENNReal) / (m : ENNReal)) := by
      have hterm : ∀ i : Fin m,
          (Ts ⁻¹' {T : DTree (Fin n) Bool O | ¬ S x (T.eval x)}).indicator
            (⇑(uniformPMF (Fin m))) i =
          if i ∈ failSet then ((m : ENNReal))⁻¹ else 0 := fun i => by
        by_cases hi : i ∈ failSet
        · have hmem : i ∈ Ts ⁻¹' {T : DTree (Fin n) Bool O | ¬ S x (T.eval x)} :=
            (Finset.mem_filter.mp hi).2
          rw [Set.indicator_of_mem hmem, uniformPMF_apply, Fintype.card_fin]
          exact (ite_eq_left_iff.mpr fun hc => (hc hi).elim).symm
        · have hnot : i ∉ Ts ⁻¹' {T : DTree (Fin n) Bool O | ¬ S x (T.eval x)} := by
            intro h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [Set.indicator_of_notMem hnot]
          exact (ite_eq_right_iff.mpr fun h => (hi h).elim).symm
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
      simp [div_eq_mul_inv]
    rw [hsum_eq, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    have hsucc := hgood x hx
    let succSet := Finset.univ.filter fun i : Fin m => S x ((Ts i).eval x)
    have hcard_eq : Nat.card { i : Fin (12 * n + 12) // S x ((Ts i).eval x) } = succSet.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hpart : succSet.card + failSet.card = m := by
      rw [← Finset.card_union_of_disjoint]
      · have hun : succSet ∪ failSet = Finset.univ := by
          ext i; simp only [succSet, failSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨fun _ => trivial, fun _ => em _⟩
        rw [hun, Finset.card_univ, Fintype.card_fin]
      · exact Finset.disjoint_left.mpr fun i ha hb =>
          (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
    have hfail_nat : 2 * failSet.card ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [div_le_iff₀ hm_pos]
    have hcast : 2 * (failSet.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hfail_nat
    linarith

/-! ### Part 2: Decision-tree composition and general classical/quantum reductions -/

/-- Monadic bind (sequential composition) for decision trees over the same oracle alphabet. -/
@[nolint defsWithUnderscore]
def bindDTree {I A O₁ O₂ : Type*} (T₁ : DTree I A O₁) (k : O₁ → DTree I A O₂) :
    DTree I A O₂ :=
  match T₁ with
  | .leaf o => k o
  | .node i f => .node i (fun a => bindDTree (f a) k)

lemma eval_bindDTree {I A O₁ O₂ : Type*} (T₁ : DTree I A O₁) (k : O₁ → DTree I A O₂)
    (x : I → A) : (bindDTree T₁ k).eval x = (k (T₁.eval x)).eval x := by
  induction T₁ with
  | leaf o => rfl
  | node i _ ih => exact ih (x i)

lemma depth_bindDTree_le {I A O₁ O₂ : Type*} [Fintype A] (T₁ : DTree I A O₁)
    (k : O₁ → DTree I A O₂) (D : ℕ) (hk : ∀ o, (k o).depth ≤ D) :
    (bindDTree T₁ k).depth ≤ T₁.depth + D := by
  induction T₁ with
  | leaf o => simpa [bindDTree] using hk o
  | node i f ih =>
    simp only [bindDTree, DTree.depth_node]
    have hsup : (Finset.univ.sup fun a => (bindDTree (f a) k).depth) ≤
        (Finset.univ.sup fun a => (f a).depth) + D :=
      Finset.sup_le fun a _ =>
        le_trans (ih a) (Nat.add_le_add_right
          (Finset.le_sup (f := fun a : A => (f a).depth) (Finset.mem_univ a)) D)
    omega

/-- Composes a `FIND1_m` decision tree `T₀` with a tuple of trees
`Ts : Fin m → DTree (Fin n) Bool O` and a verifier family `Vs : O → DTree (Fin n) Bool Bool`. -/
@[nolint defsWithUnderscore]
def composeTree {n m : ℕ} {O : Type*} (Ts : Fin m → DTree (Fin n) Bool O)
    (Vs : O → DTree (Fin n) Bool Bool) : DTree (Fin m) Bool (Fin m) → DTree (Fin n) Bool O
  | .leaf i => Ts i
  | .node i k =>
      bindDTree (Ts i) fun y =>
        bindDTree (Vs y) fun b =>
          composeTree Ts Vs (k b)

lemma depth_composeTree_le {n m r v : ℕ} {O : Type*} (Ts : Fin m → DTree (Fin n) Bool O)
    (Vs : O → DTree (Fin n) Bool Bool) (hTs : ∀ i, (Ts i).depth ≤ r)
    (hVs : ∀ y, (Vs y).depth ≤ v) (T₀ : DTree (Fin m) Bool (Fin m)) :
    (composeTree Ts Vs T₀).depth ≤ T₀.depth * (r + v) + r := by
  induction T₀ with
  | leaf i => simpa [composeTree] using hTs i
  | node i k ih =>
    simp only [composeTree, DTree.depth_node]
    have hinner : ∀ y : O,
        (bindDTree (Vs y) fun b => composeTree Ts Vs (k b)).depth ≤
          v + ((Finset.univ.sup fun b => (k b).depth) * (r + v) + r) := fun y => by
      have hb := depth_bindDTree_le (Vs y) (fun b => composeTree Ts Vs (k b))
        ((Finset.univ.sup fun b => (k b).depth) * (r + v) + r) fun b => by
        have h1 := ih b
        have hsup : (k b).depth ≤ Finset.univ.sup fun b' => (k b').depth :=
          Finset.le_sup (f := fun b' : Bool => (k b').depth) (Finset.mem_univ b)
        have hmul : (k b).depth * (r + v) ≤ (Finset.univ.sup fun b' => (k b').depth) * (r + v) :=
          Nat.mul_le_mul_right (r + v) hsup
        omega
      exact hb.trans (Nat.add_le_add_right (hVs y) _)
    have houter := depth_bindDTree_le (Ts i) _ _ hinner
    have hTi := hTs i
    calc (composeTree Ts Vs (.node i k)).depth
        ≤ (Ts i).depth + (v + ((Finset.univ.sup fun b => (k b).depth) * (r + v) + r)) := houter
      _ ≤ r + (v + ((Finset.univ.sup fun b => (k b).depth) * (r + v) + r)) := by omega
      _ = (1 + Finset.univ.sup fun b => (k b).depth) * (r + v) + r := by ring

lemma eval_composeTree {n m : ℕ} {O : Type*} (S : SearchRel n O)
    (Ts : Fin m → DTree (Fin n) Bool O) (Vs : O → DTree (Fin n) Bool Bool)
    (hVs : ∀ y, ∀ x ∈ S.dom, (Vs y).eval x = true ↔ S x y)
    (T₀ : DTree (Fin m) Bool (Fin m)) {x : BitString n} (hx : x ∈ S.dom) :
    (composeTree Ts Vs T₀).eval x =
      (Ts (T₀.eval fun i => by classical exact decide (S x ((Ts i).eval x)))).eval x := by
  classical
  induction T₀ with
  | leaf i => rfl
  | node i k ih =>
    simp only [composeTree, eval_bindDTree, DTree.eval_node]
    have hb : (Vs ((Ts i).eval x)).eval x = decide (S x ((Ts i).eval x)) := by
      cases h : (Vs ((Ts i).eval x)).eval x
      · have hnot : ¬ S x ((Ts i).eval x) := by
          intro hs; have ht := (hVs ((Ts i).eval x) x hx).mpr hs; rw [h] at ht; cases ht
        simp [hnot]
      · simp [(hVs ((Ts i).eval x) x hx).mp h]
    rw [hb, ih]

/-- Pushforward distribution `𝒯₀.map (composeTree Ts Vs)` for bounded-depth `Ts` and `Vs`. -/
@[nolint defsWithUnderscore]
noncomputable def composeRandTree {n m r v : ℕ} {O : Type*}
    (Ts : Fin m → DTree (Fin n) Bool O) (Vs : O → DTree (Fin n) Bool Bool)
    (hTs : ∀ i, (Ts i).depth ≤ r) (hVs : ∀ y, (Vs y).depth ≤ v)
    (𝒯₀ : RandDTree (Fin m) Bool (Fin m)) : RandDTree (Fin n) Bool O where
  dist := PMF.map (composeTree Ts Vs) 𝒯₀.dist
  bddDepth := by
    refine ⟨𝒯₀.maxDepth * (r + v) + r, ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    rw [PMF.support_map] at hT
    obtain ⟨T₀, hT₀, rfl⟩ := hT
    have hTd : T₀.depth ≤ 𝒯₀.maxDepth := (RandDTree.maxDepth_le_iff 𝒯₀).mp le_rfl T₀ hT₀
    exact (depth_composeTree_le Ts Vs hTs hVs T₀).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right (r + v) hTd) r)

lemma maxDepth_composeRandTree_le {n m r v : ℕ} {O : Type*}
    (Ts : Fin m → DTree (Fin n) Bool O) (Vs : O → DTree (Fin n) Bool Bool)
    (hTs : ∀ i, (Ts i).depth ≤ r) (hVs : ∀ y, (Vs y).depth ≤ v)
    (𝒯₀ : RandDTree (Fin m) Bool (Fin m)) :
    (composeRandTree Ts Vs hTs hVs 𝒯₀).maxDepth ≤ 𝒯₀.maxDepth * (r + v) + r := by
  rw [RandDTree.maxDepth_le_iff]
  intro T hT
  unfold composeRandTree at hT; dsimp only at hT
  rw [PMF.support_map] at hT
  obtain ⟨T₀, hT₀, rfl⟩ := hT
  have hTd : T₀.depth ≤ 𝒯₀.maxDepth := (RandDTree.maxDepth_le_iff 𝒯₀).mp le_rfl T₀ hT₀
  exact (depth_composeTree_le Ts Vs hTs hVs T₀).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right (r + v) hTd) r)

/-- Maps a classical adversary `A` on `S` to a classical adversary on `findOneRel m` using
`z x i = decide (S x ((Ts i).eval x))`. -/
@[nolint defsWithUnderscore]
def reduceClassicalAdv {n m : ℕ} {O : Type*} (Ts : Fin m → DTree (Fin n) Bool O)
    (z : BitString n → BitString m) :
    DTree (BitString n) O (BitString n) → DTree (BitString m) (Fin m) (BitString m)
  | .leaf x => .leaf (z x)
  | .node x k => .node (z x) (fun i => reduceClassicalAdv Ts z (k ((Ts i).eval x)))

private lemma queriesInDom_reduceClassicalAdv {n m : ℕ} {O : Type*}
    (S : SearchRel n O) (Ts : Fin m → DTree (Fin n) Bool O)
    (z : BitString n → BitString m) (hz : ∀ x ∈ S.dom, z x ∈ (findOneRel m).dom)
    (A : DTree (BitString n) O (BitString n)) (hdom : AdversaryQueriesInDom S A) :
    AdversaryQueriesInDom (findOneRel m) (reduceClassicalAdv Ts z A) := by
  induction hdom with
  | leaf x => exact .leaf (z x)
  | node x hx k _ ih => exact .node (z x) (hz x hx) _ fun i => ih ((Ts i).eval x)

private lemma cost_reduceClassicalAdv {n m : ℕ} {O : Type*}
    (Ts : Fin m → DTree (Fin n) Bool O) (z : BitString n → BitString m)
    (A : DTree (BitString n) O (BitString n)) (f : BitString m → Fin m) :
    (reduceClassicalAdv Ts z A).cost f = A.cost (fun x => (Ts (f (z x))).eval x) := by
  induction A with
  | leaf x => rfl
  | node x k ih => simp [reduceClassicalAdv, DTree.cost_node, ih]

private lemma eval_reduceClassicalAdv {n m : ℕ} {O : Type*}
    (S : SearchRel n O) (Ts : Fin m → DTree (Fin n) Bool O) (Vs : O → DTree (Fin n) Bool Bool)
    (hVs : ∀ y, ∀ x ∈ S.dom, (Vs y).eval x = true ↔ S x y)
    (z : BitString n → BitString m)
    (hz_eq : ∀ x i, z x i = by classical exact decide (S x ((Ts i).eval x)))
    (A : DTree (BitString n) O (BitString n)) (hdom : AdversaryQueriesInDom S A)
    (T₀ : DTree (Fin m) Bool (Fin m)) :
    (reduceClassicalAdv Ts z A).eval T₀.eval = z (A.eval (composeTree Ts Vs T₀).eval) := by
  classical
  induction hdom with
  | leaf x => rfl
  | node x hx k _ ih =>
    simp only [reduceClassicalAdv, DTree.eval_node]
    have hev : (composeTree Ts Vs T₀).eval x = (Ts (T₀.eval (z x))).eval x := by
      rw [eval_composeTree S Ts Vs hVs T₀ hx,
        show (fun i => decide (S x ((Ts i).eval x))) = z x from
          funext fun i => (hz_eq x i).symm]
    rw [hev, ih]

/-- **Theorem 22 (classical reduction)**: if `𝒯₀` is `(q, ε)`-faux-deterministic for `findOneRel m`,
then `composeRandTree Ts Vs hTs hVs_depth 𝒯₀` is `(q, ε)`-faux-deterministic for `S`. -/
theorem theorem_22_classical {n m r v : ℕ} [NeZero m] {O : Type*} (S : SearchRel n O)
    (Ts : Fin m → DTree (Fin n) Bool O) (Vs : O → DTree (Fin n) Bool Bool)
    (hTs : ∀ i, (Ts i).depth ≤ r) (hVs_depth : ∀ y, (Vs y).depth ≤ v)
    (hVs : ∀ y, ∀ x ∈ S.dom, (Vs y).eval x = true ↔ S x y)
    (hgood : ∀ x ∈ S.dom,
      m ≤ 2 * Nat.card { i : Fin m // S x ((Ts i).eval x) })
    (𝒯₀ : RandDTree (Fin m) Bool (Fin m)) (q ε : ℝ)
    (h𝒯₀ : IsFauxDet (findOneRel m) q ε 𝒯₀) :
    IsFauxDet S q ε (composeRandTree Ts Vs hTs hVs_depth 𝒯₀) := by
  classical
  let z : BitString n → BitString m := fun x i => decide (S x ((Ts i).eval x))
  have hz_dom : ∀ x ∈ S.dom, z x ∈ (findOneRel m).dom := by
    intro x hx
    rw [mem_dom_findOneRel_iff (NeZero.pos m)]
    have hfin : (Finset.univ.filter fun i : Fin m => z x i = true) =
        Finset.univ.filter fun i : Fin m => S x ((Ts i).eval x) := by
      ext i; simp [z]
    have hwt : BitString.weight (z x) = Nat.card { i : Fin m // S x ((Ts i).eval x) } := by
      rw [BitString.weight, Nat.card_eq_fintype_card, Fintype.card_subtype, hfin]
    rw [hwt]; exact hgood x hx
  rw [isFauxDet_iff]
  intro A hdom hcost
  let A' := reduceClassicalAdv Ts z A
  have hdom' := queriesInDom_reduceClassicalAdv S Ts z hz_dom A hdom
  have hcost' : ∀ f : BitString m → Fin m, (A'.cost f : ℝ) < q := fun f => by
    rw [cost_reduceClassicalAdv]; exact hcost (fun x => (Ts (f (z x))).eval x)
  have hbound : advSuccessProb (findOneRel m) 𝒯₀ A' ≤ ε := isFauxDet_iff.mp h𝒯₀ A' hdom' hcost'
  have hsub : composeTree Ts Vs ⁻¹'
      { T : DTree (Fin n) Bool O | IsAdversarialInput S T (A.eval T.eval) } ⊆
      { T₀ : DTree (Fin m) Bool (Fin m) | IsAdversarialInput (findOneRel m) T₀ (A'.eval T₀.eval) }
        :=
    fun T₀ hT₀ => by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hT₀ ⊢
    rw [isAdversarialInput_iff] at hT₀ ⊢
    rcases hT₀ with ⟨hx_dom, hfail⟩
    rw [eval_reduceClassicalAdv S Ts Vs hVs z (fun _ _ => rfl) A hdom T₀]
    refine ⟨hz_dom _ hx_dom, ?_⟩
    rw [findOneRel_iff]
    rintro ⟨_, htrue⟩
    apply hfail
    have heval : (composeTree Ts Vs T₀).eval (A.eval (composeTree Ts Vs T₀).eval) =
        (Ts (T₀.eval (z (A.eval (composeTree Ts Vs T₀).eval)))).eval
          (A.eval (composeTree Ts Vs T₀).eval) :=
      eval_composeTree S Ts Vs hVs T₀ hx_dom
    rw [heval]; simpa [z] using htrue
  have hle : advSuccessProb S (composeRandTree Ts Vs hTs hVs_depth 𝒯₀) A ≤
      advSuccessProb (findOneRel m) 𝒯₀ A' := by
    rw [advSuccessProb_eq, advSuccessProb_eq]
    unfold composeRandTree; dsimp only
    rw [PMF.toOuterMeasure_map_apply]
    exact ENNReal.toReal_mono (by
      have h1 : 𝒯₀.dist.toOuterMeasure
          { T₀ : DTree (Fin m) Bool (Fin m) |
            IsAdversarialInput (findOneRel m) T₀ (A'.eval T₀.eval) } ≤ 1 :=
        (𝒯₀.dist.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
          (by simp [PMF.toOuterMeasure_apply, PMF.tsum_coe])
      exact ne_top_of_le_ne_top ENNReal.one_ne_top h1)
      (𝒯₀.dist.toOuterMeasure.mono hsub)
  exact hle.trans hbound

/-! ### Quantum adversary reduction (Theorem 22, quantum part) -/

/-- One-hot encoding of `i : Fin m` into `XorReg m` (`ZMod 2`-valued answer register). -/
@[nolint defsWithUnderscore]
def encIdx (m : ℕ) (i : Fin m) : XorReg m := fun j => if i = j then 1 else 0

private lemma encIdx_injective (m : ℕ) : Function.Injective (encIdx m) := by
  intro i₁ i₂ heq
  have h := congrFun heq i₁
  simp only [encIdx, ↓reduceIte] at h
  by_contra hne
  have h0 : (if i₂ = i₁ then (1 : ZMod 2) else 0) = 0 := ite_eq_right (Ne.symm hne)
  rw [h0] at h; revert h; decide

private lemma xorReg_sub_sub_cancel {b : ℕ} (v a : XorReg b) : v - a - a = v := by
  ext j; exact (by decide : ∀ x y : ZMod 2, x - y - y = x) (v j) (a j)

private lemma bitString_xor_invol {m : ℕ} (y z : BitString m) :
    (fun j => xor (xor (y j) (z j)) (z j)) = y := by
  ext j; cases y j <;> cases z j <;> rfl

private noncomputable def permIso {α : Type*} [Fintype α] (σ : α ≃ α) :
    EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α where
  toLinearMap :=
    { toFun := fun φ => WithLp.toLp 2 fun a => φ.ofLp (σ.symm a)
      map_add' := fun φ ψ => by ext a; rfl
      map_smul' := fun c φ => by ext a; rfl }
  norm_map' := fun φ => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv σ.symm _ _ (fun _ => rfl)

private lemma permIso_apply {α : Type*} [Fintype α] (σ : α ≃ α)
    (φ : EuclideanSpace ℂ α) (a : α) :
    (permIso σ φ).ofLp a = φ.ofLp (σ.symm a) := rfl

private noncomputable def liftToSlices {n m b : ℕ} {W : Type*} [Fintype W]
    (U : ValueState (BitString n) (XorReg b) W →ₗᵢ[ℂ]
      ValueState (BitString n) (XorReg b) W) :
    ValueState (BitString m) (XorReg m) (BitString n × XorReg b × W) →ₗᵢ[ℂ]
      ValueState (BitString m) (XorReg m) (BitString n × XorReg b × W) where
  toLinearMap :=
    { toFun := fun φ => WithLp.toLp 2 fun p =>
        (U (WithLp.toLp 2 fun q => φ.ofLp (p.1, p.2.1, q))).ofLp p.2.2
      map_add' := fun φ ψ => by
        ext p
        have hadd : (WithLp.toLp 2 fun q => (φ + ψ).ofLp (p.1, p.2.1, q)) =
            (WithLp.toLp 2 fun q => φ.ofLp (p.1, p.2.1, q)) +
              (WithLp.toLp 2 fun q => ψ.ofLp (p.1, p.2.1, q)) := by ext q; rfl
        simp only [hadd, map_add]; rfl
      map_smul' := fun c φ => by
        ext p
        have hsmul : (WithLp.toLp 2 fun q => (c • φ).ofLp (p.1, p.2.1, q)) =
            c • (WithLp.toLp 2 fun q => φ.ofLp (p.1, p.2.1, q)) := by ext q; rfl
        simp only [hsmul, map_smul]; rfl }
  norm_map' := fun φ => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    change (∑ q : BitString n × XorReg b × W,
        ‖(U (WithLp.toLp 2 fun q' => φ.ofLp (y, r, q'))).ofLp q‖ ^ 2) =
      ∑ q : BitString n × XorReg b × W, ‖φ.ofLp (y, r, q)‖ ^ 2
    rw [← EuclideanSpace.norm_sq_eq, U.norm_map, EuclideanSpace.norm_sq_eq]

private noncomputable def embedState {n m b : ℕ} {W : Type*}
    (φ : ValueState (BitString n) (XorReg b) W) :
    ValueState (BitString m) (XorReg m) (BitString n × XorReg b × W) :=
  WithLp.toLp 2 fun p => if p.1 = 0 ∧ p.2.1 = 0 then φ.ofLp p.2.2 else 0

private lemma norm_embedState {n m b : ℕ} {W : Type*} [Fintype W]
    (φ : ValueState (BitString n) (XorReg b) W) :
    ‖embedState (m := m) φ‖ = ‖φ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  conv_lhs => rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : BitString m)]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : XorReg m)]
    · simp [embedState]
    · intro r _ hr; exact Finset.sum_eq_zero fun q _ => by simp [embedState, hr]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  · intro y _ hy
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun q _ => by simp [embedState, hy]
  · intro h0; exact (h0 (Finset.mem_univ _)).elim

private lemma liftToSlices_embedState {n m b : ℕ} {W : Type*} [Fintype W]
    (U : ValueState (BitString n) (XorReg b) W →ₗᵢ[ℂ]
      ValueState (BitString n) (XorReg b) W)
    (φ : ValueState (BitString n) (XorReg b) W) :
    liftToSlices (m := m) U (embedState φ) = embedState (U φ) := by
  ext p
  change (U (WithLp.toLp 2 fun q => (embedState (m := m) φ).ofLp (p.1, p.2.1, q))).ofLp p.2.2 =
    (embedState (m := m) (U φ)).ofLp p
  by_cases hp : p.1 = 0 ∧ p.2.1 = 0
  · have hslice : (WithLp.toLp 2 fun q => (embedState (m := m) φ).ofLp (p.1, p.2.1, q)) = φ := by
      ext q; simp [embedState, hp.1, hp.2]
    rw [hslice]; simp [embedState, hp.1, hp.2]
  · have hslice : (WithLp.toLp 2 fun q => (embedState (m := m) φ).ofLp (p.1, p.2.1, q)) = 0 := by
      ext q; simp [embedState, hp]
    rw [hslice, map_zero]; simp [embedState, hp]

private def equivUY (m n b : ℕ) (W : Type*) (z : BitString n → BitString m) :
    (BitString m × XorReg m × (BitString n × XorReg b × W)) ≃
      (BitString m × XorReg m × (BitString n × XorReg b × W)) where
  toFun := fun p => (fun j => xor (p.1 j) (z p.2.2.1 j), p.2.1, p.2.2)
  invFun := fun p => (fun j => xor (p.1 j) (z p.2.2.1 j), p.2.1, p.2.2)
  left_inv := fun p => by exact Prod.ext (bitString_xor_invol _ _) rfl
  right_inv := fun p => by exact Prod.ext (bitString_xor_invol _ _) rfl

private noncomputable def shiftUR (n m b : ℕ) {O : Type*} (S : SearchRel n O)
    (Ts : Fin m → DTree (Fin n) Bool O) (enc : O → XorReg b)
    (x : BitString n) (q : XorReg m) : XorReg b :=
  by classical exact
    if x ∈ S.dom then
      if h : ∃ i : Fin m, q = encIdx m i then enc ((Ts (Classical.choose h)).eval x) else 0
    else 0

private lemma shiftUR_of_mem {n m b : ℕ} {O : Type*} (S : SearchRel n O)
    (Ts : Fin m → DTree (Fin n) Bool O) (enc : O → XorReg b)
    {x : BitString n} (hx : x ∈ S.dom) (i : Fin m) :
    shiftUR n m b S Ts enc x (encIdx m i) = enc ((Ts i).eval x) := by
  classical
  unfold shiftUR
  have hex : ∃ j : Fin m, encIdx m i = encIdx m j := ⟨i, rfl⟩
  simp only [hx, ↓reduceIte, hex, ↓reduceDIte]
  rw [encIdx_injective m (Classical.choose_spec hex).symm]

private lemma shiftUR_of_not_mem {n m b : ℕ} {O : Type*} (S : SearchRel n O)
    (Ts : Fin m → DTree (Fin n) Bool O) (enc : O → XorReg b)
    {x : BitString n} (hx : x ∉ S.dom) (q : XorReg m) :
    shiftUR n m b S Ts enc x q = 0 := by
  classical simp [shiftUR, hx]

private noncomputable def equivUR (n m b : ℕ) (W : Type*) {O : Type*} (S : SearchRel n O)
    (Ts : Fin m → DTree (Fin n) Bool O) (enc : O → XorReg b) :
    (BitString m × XorReg m × (BitString n × XorReg b × W)) ≃
      (BitString m × XorReg m × (BitString n × XorReg b × W)) where
  toFun := fun p =>
    (p.1, p.2.1, (p.2.2.1, p.2.2.2.1 - shiftUR n m b S Ts enc p.2.2.1 p.2.1, p.2.2.2.2))
  invFun := fun p =>
    (p.1, p.2.1, (p.2.2.1, p.2.2.2.1 - shiftUR n m b S Ts enc p.2.2.1 p.2.1, p.2.2.2.2))
  left_inv := fun p => by simp only [Prod.mk.eta, xorReg_sub_sub_cancel]
  right_inv := fun p => by simp only [Prod.mk.eta, xorReg_sub_sub_cancel]

private lemma quantum_query_step_sim {n m b : ℕ} {O W : Type*} [Fintype W]
    (S : SearchRel n O) (Ts : Fin m → DTree (Fin n) Bool O) (Vs : O → DTree (Fin n) Bool Bool)
    (hVs : ∀ y, ∀ x ∈ S.dom, (Vs y).eval x = true ↔ S x y) (enc : O → XorReg b)
    (z : BitString n → BitString m) (hz_dom : ∀ x ∈ S.dom, z x ∈ (findOneRel m).dom)
    (hz_eq : ∀ x i, z x i = by classical exact decide (S x ((Ts i).eval x)))
    (T₀ : DTree (Fin m) Bool (Fin m)) (φ : ValueState (BitString n) (XorReg b) W) :
    let uY := permIso (equivUY m n b W z)
    let uR := permIso (equivUR n m b W S Ts enc)
    let O0 := valueOracle (addStep (V := XorReg m)) (oracleTable (findOneRel m) (encIdx m) T₀)
    uY (O0 (uR (O0 (uY (embedState (m := m) φ))))) =
      embedState (m := m)
        (valueOracle (addStep (V := XorReg b)) (oracleTable S enc (composeTree Ts Vs T₀)) φ) := by
  classical
  intro uY uR O0
  ext p
  rcases p with ⟨y, r, ⟨x, v, w⟩⟩
  have hevalO0 : ∀ (ψ : ValueState (BitString m) (XorReg m) (BitString n × XorReg b × W))
      (y' : BitString m) (r' : XorReg m) (q' : BitString n × XorReg b × W),
      (O0 ψ).ofLp (y', r', q') =
        ψ.ofLp (y', r' - oracleTable (findOneRel m) (encIdx m) T₀ y', q') := fun ψ y' r' q' => by
    dsimp only [O0]; rw [valueOracle_apply, addStep_apply]
  change (O0 (uR (O0 (uY (embedState (m := m) φ))))).ofLp
      (equivUY m n b W z |>.symm (y, r, (x, v, w))) =
    (embedState (m := m)
      (valueOracle (addStep (V := XorReg b)) (oracleTable S enc (composeTree Ts Vs T₀)) φ)).ofLp
      (y, r, (x, v, w))
  dsimp only [equivUY]
  rw [hevalO0]
  let y1 : BitString m := fun j => xor (y j) (z x j)
  let tbl₀ := oracleTable (findOneRel m) (encIdx m) T₀ y1
  change (O0 (uY (embedState (m := m) φ))).ofLp
      (equivUR n m b W S Ts enc |>.symm (y1, r - tbl₀, (x, v, w))) = _
  dsimp only [equivUR]
  rw [hevalO0]
  change (uY (embedState (m := m) φ)).ofLp
      (y1, (r - tbl₀) - tbl₀, (x, v - shiftUR n m b S Ts enc x (r - tbl₀), w)) = _
  rw [xorReg_sub_sub_cancel r tbl₀]
  change (embedState (m := m) φ).ofLp
      (equivUY m n b W z |>.symm (y1, r, (x, v - shiftUR n m b S Ts enc x (r - tbl₀), w))) = _
  dsimp only [equivUY]
  change (embedState (m := m) φ).ofLp
      (fun j => xor (y1 j) (z x j), r, (x, v - shiftUR n m b S Ts enc x (r - tbl₀), w)) = _
  rw [bitString_xor_invol y (z x)]
  by_cases hyr : y = 0 ∧ r = 0
  · rcases hyr with ⟨rfl, rfl⟩
    have hy1 : y1 = z x := by ext j; change xor false (z x j) = z x j; cases z x j <;> rfl
    have h0sub : (0 : XorReg m) - tbl₀ = tbl₀ := by
      ext j; exact (by decide : ∀ a : ZMod 2, 0 - a = a) (tbl₀ j)
    simp only [embedState, and_self, ↓reduceIte]
    rw [valueOracle_apply, addStep_apply]
    change φ.ofLp (x, v - shiftUR n m b S Ts enc x ((0 : XorReg m) - tbl₀), w) =
      φ.ofLp (x, v - oracleTable S enc (composeTree Ts Vs T₀) x, w)
    rw [h0sub]
    have htbl_eq : shiftUR n m b S Ts enc x tbl₀ =
        oracleTable S enc (composeTree Ts Vs T₀) x := by
      by_cases hx : x ∈ S.dom
      · have htbl₀ : tbl₀ = encIdx m (T₀.eval (z x)) := by
          dsimp only [tbl₀]; rw [hy1, oracleTable_of_mem (hz_dom x hx)]
        rw [htbl₀, shiftUR_of_mem S Ts enc hx, oracleTable_of_mem hx,
          eval_composeTree S Ts Vs hVs T₀ hx,
          show (fun i => decide (S x ((Ts i).eval x))) = z x from
            funext fun i => (hz_eq x i).symm]
      · rw [shiftUR_of_not_mem S Ts enc hx, oracleTable_of_not_mem hx]
    rw [htbl_eq]
  · simp [embedState, hyr]

private noncomputable def reduceQuantumAdv {n m b q' : ℕ} {O W : Type*} [Fintype W]
    (S : SearchRel n O) (Ts : Fin m → DTree (Fin n) Bool O) (enc : O → XorReg b)
    (z : BitString n → BitString m) (𝒬 : QuantumAdversary n b W q') :
    QuantumAdversary m m (BitString n × XorReg b × W) (2 * q') where
  init := embedState (m := m) 𝒬.init
  norm_init := by rw [norm_embedState, 𝒬.norm_init]
  unitary t :=
    let uY := permIso (equivUY m n b W z)
    let uR := permIso (equivUR n m b W S Ts enc)
    if t = 0 then uY.comp (liftToSlices (m := m) (𝒬.unitary 0))
    else if t % 2 = 1 then uR
    else uY.comp ((liftToSlices (m := m) (𝒬.unitary (t / 2))).comp uY)

private lemma reduceQuantumAdv_state_eq {n m b q' : ℕ} {O W : Type*} [Fintype W]
    (S : SearchRel n O) (Ts : Fin m → DTree (Fin n) Bool O) (Vs : O → DTree (Fin n) Bool Bool)
    (hVs : ∀ y, ∀ x ∈ S.dom, (Vs y).eval x = true ↔ S x y) (enc : O → XorReg b)
    (z : BitString n → BitString m) (hz_dom : ∀ x ∈ S.dom, z x ∈ (findOneRel m).dom)
    (hz_eq : ∀ x i, z x i = by classical exact decide (S x ((Ts i).eval x)))
    (𝒬 : QuantumAdversary n b W q') (T₀ : DTree (Fin m) Bool (Fin m)) :
    ∀ k : ℕ,
      runValue (addStep (V := XorReg m)) (reduceQuantumAdv S Ts enc z 𝒬).unitary
        (reduceQuantumAdv S Ts enc z 𝒬).init (oracleTable (findOneRel m) (encIdx m) T₀) (2 * k) =
      permIso (equivUY m n b W z) (embedState (m := m)
        (runValue (addStep (V := XorReg b)) 𝒬.unitary 𝒬.init
          (oracleTable S enc (composeTree Ts Vs T₀)) k))
  | 0 => by
    change (reduceQuantumAdv S Ts enc z 𝒬).unitary 0 (embedState (m := m) 𝒬.init) =
      permIso (equivUY m n b W z) (embedState (m := m) (𝒬.unitary 0 𝒬.init))
    dsimp only [reduceQuantumAdv]
    rw [ite_eq_left rfl]
    exact congrArg (permIso (equivUY m n b W z)) (liftToSlices_embedState (𝒬.unitary 0) 𝒬.init)
  | k + 1 => by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
    change (reduceQuantumAdv S Ts enc z 𝒬).unitary (2 * k + 2)
        (valueOracle (addStep (V := XorReg m)) (oracleTable (findOneRel m) (encIdx m) T₀)
          ((reduceQuantumAdv S Ts enc z 𝒬).unitary (2 * k + 1)
            (valueOracle (addStep (V := XorReg m)) (oracleTable (findOneRel m) (encIdx m) T₀)
              (runValue (addStep (V := XorReg m)) (reduceQuantumAdv S Ts enc z 𝒬).unitary
                (reduceQuantumAdv S Ts enc z 𝒬).init
                (oracleTable (findOneRel m) (encIdx m) T₀) (2 * k))))) =
      permIso (equivUY m n b W z) (embedState (m := m)
        (𝒬.unitary (k + 1) (valueOracle (addStep (V := XorReg b))
          (oracleTable S enc (composeTree Ts Vs T₀))
          (runValue (addStep (V := XorReg b)) 𝒬.unitary 𝒬.init
            (oracleTable S enc (composeTree Ts Vs T₀)) k))))
    rw [reduceQuantumAdv_state_eq S Ts Vs hVs enc z hz_dom hz_eq 𝒬 T₀ k]
    have hU1 : (reduceQuantumAdv S Ts enc z 𝒬).unitary (2 * k + 1) =
        permIso (equivUR n m b W S Ts enc) := by
      dsimp only [reduceQuantumAdv]
      rw [ite_eq_right (by omega : 2 * k + 1 ≠ 0), ite_eq_left (by omega : (2 * k + 1) % 2 = 1)]
    have hU2 : (reduceQuantumAdv S Ts enc z 𝒬).unitary (2 * k + 2) =
        (permIso (equivUY m n b W z)).comp
          ((liftToSlices (m := m) (𝒬.unitary (k + 1))).comp (permIso (equivUY m n b W z))) := by
      dsimp only [reduceQuantumAdv]
      rw [ite_eq_right (by omega : 2 * k + 2 ≠ 0),
        ite_eq_right (by omega : (2 * k + 2) % 2 ≠ 1),
        show (2 * k + 2) / 2 = k + 1 by omega]
    rw [hU1, hU2]
    change permIso (equivUY m n b W z) (liftToSlices (m := m) (𝒬.unitary (k + 1))
        (permIso (equivUY m n b W z)
          (valueOracle (addStep (V := XorReg m)) (oracleTable (findOneRel m) (encIdx m) T₀)
            (permIso (equivUR n m b W S Ts enc)
              (valueOracle (addStep (V := XorReg m)) (oracleTable (findOneRel m) (encIdx m) T₀)
                (permIso (equivUY m n b W z) _)))))) = _
    rw [quantum_query_step_sim S Ts Vs hVs enc z hz_dom hz_eq T₀, liftToSlices_embedState]

/-- **Theorem 22 (quantum reduction)**: if `𝒯₀` is `(q, ε)`-quantum-faux-deterministic for
`findOneRel m` with encoding `encIdx m`, then for every `b : ℕ` and every encoding
`enc : O → XorReg b`, `composeRandTree Ts Vs hTs hVs_depth 𝒯₀` is `(q / 2, ε)`-quantum-faux-
deterministic for `S`. -/
theorem theorem_22_quantum {n m r v : ℕ} [NeZero m] {O : Type*} (S : SearchRel n O)
    (Ts : Fin m → DTree (Fin n) Bool O) (Vs : O → DTree (Fin n) Bool Bool)
    (hTs : ∀ i, (Ts i).depth ≤ r) (hVs_depth : ∀ y, (Vs y).depth ≤ v)
    (hVs : ∀ y, ∀ x ∈ S.dom, (Vs y).eval x = true ↔ S x y)
    (hgood : ∀ x ∈ S.dom,
      m ≤ 2 * Nat.card { i : Fin m // S x ((Ts i).eval x) })
    (𝒯₀ : RandDTree (Fin m) Bool (Fin m)) (q ε : ℝ)
    (h𝒯₀ : IsQuantumFauxDet (findOneRel m) (encIdx m) q ε 𝒯₀) :
    ∀ (b : ℕ) (enc : O → XorReg b),
      IsQuantumFauxDet S enc (q / 2) ε (composeRandTree Ts Vs hTs hVs_depth 𝒯₀) := by
  classical
  let z : BitString n → BitString m := fun x i => decide (S x ((Ts i).eval x))
  have hz_dom : ∀ x ∈ S.dom, z x ∈ (findOneRel m).dom := fun x hx => by
    rw [mem_dom_findOneRel_iff (NeZero.pos m)]
    have hfin : (Finset.univ.filter fun i : Fin m => z x i = true) =
        Finset.univ.filter fun i : Fin m => S x ((Ts i).eval x) := by
      ext i; simp [z]
    have hwt : BitString.weight (z x) = Nat.card { i : Fin m // S x ((Ts i).eval x) } := by
      rw [BitString.weight, Nat.card_eq_fintype_card, Fintype.card_subtype, hfin]
    rw [hwt]; exact hgood x hx
  intro b enc
  rw [isQuantumFauxDet_iff]
  intro W _ q' hq' 𝒬
  have h2q' : ((2 * q' : ℕ) : ℝ) < q := by push_cast; linarith
  let 𝒬' := reduceQuantumAdv S Ts enc z 𝒬
  have hbound : qAdvExpectedSuccessProb (findOneRel m) (encIdx m) 𝒯₀ 𝒬' ≤ ε :=
    isQuantumFauxDet_iff.mp h𝒯₀ (BitString n × XorReg b × W) (2 * q') h2q' 𝒬'
  have hpt : ∀ T₀ : DTree (Fin m) Bool (Fin m),
      qAdvSuccessProb S enc 𝒬 (composeTree Ts Vs T₀) ≤
        qAdvSuccessProb (findOneRel m) (encIdx m) 𝒬' T₀ := by
    intro T₀
    rw [qAdvSuccessProb_eq, qAdvSuccessProb_eq]
    have hfin : 𝒬'.finalState (findOneRel m) (encIdx m) T₀ =
        permIso (equivUY m n b W z) (embedState (m := m)
          (𝒬.finalState S enc (composeTree Ts Vs T₀))) :=
      reduceQuantumAdv_state_eq S Ts Vs hVs enc z hz_dom (fun _ _ => rfl) 𝒬 T₀ q'
    rw [hfin]
    let ψ := 𝒬.finalState S enc (composeTree Ts Vs T₀)
    let inj : (BitString n × XorReg b × W) →
        (BitString m × XorReg m × (BitString n × XorReg b × W)) :=
      fun p => (z p.1, 0, p)
    have hinj : Function.Injective inj := fun p₁ p₂ h => congrArg (fun t => t.2.2) h
    have hreidx :
        (∑ p : BitString n × XorReg b × W,
          if IsAdversarialInput S (composeTree Ts Vs T₀) p.1 then ‖ψ.ofLp p‖ ^ 2 else 0) =
        ∑ p : BitString n × XorReg b × W,
          if IsAdversarialInput S (composeTree Ts Vs T₀) p.1 then
            ‖(permIso (equivUY m n b W z) (embedState (m := m) ψ)).ofLp (inj p)‖ ^ 2
            else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs
      · rw [permIso_apply]
        change ‖ψ.ofLp p‖ ^ 2 =
          ‖(embedState (m := m) ψ).ofLp
            ((fun j => xor (z p.1 j) (z p.1 j)), (0 : XorReg m), p)‖ ^ 2
        have hxz : (fun j : Fin m => xor (z p.1 j) (z p.1 j)) = 0 := by
          ext j; cases z p.1 j <;> rfl
        rw [hxz]; simp [embedState]
      · rfl
    rw [hreidx]
    calc (∑ p : BitString n × XorReg b × W,
          if IsAdversarialInput S (composeTree Ts Vs T₀) p.1 then
            ‖(permIso (equivUY m n b W z) (embedState (m := m) ψ)).ofLp (inj p)‖ ^ 2 else 0)
        ≤ ∑ p : BitString n × XorReg b × W,
            if IsAdversarialInput (findOneRel m) T₀ (inj p).1 then
              ‖(permIso (equivUY m n b W z) (embedState (m := m) ψ)).ofLp (inj p)‖ ^ 2 else 0 := by
          refine Finset.sum_le_sum fun p _ => ?_
          by_cases hadv : IsAdversarialInput S (composeTree Ts Vs T₀) p.1
          · have hadv' : IsAdversarialInput (findOneRel m) T₀ (z p.1) := by
              rw [isAdversarialInput_iff] at hadv ⊢
              refine ⟨hz_dom _ hadv.1, ?_⟩
              rw [findOneRel_iff]; rintro ⟨_, htrue⟩; apply hadv.2
              have hev : (composeTree Ts Vs T₀).eval p.1 =
                  (Ts (T₀.eval (z p.1))).eval p.1 :=
                eval_composeTree S Ts Vs hVs T₀ hadv.1
              rw [hev]; simpa [z] using htrue
            change (if IsAdversarialInput S (composeTree Ts Vs T₀) p.1 then _ else 0) ≤
              if IsAdversarialInput (findOneRel m) T₀ (z p.1) then _ else 0
            simp only [hadv, hadv', ↓reduceIte, le_refl]
          · simp only [hadv, ↓reduceIte]; split_ifs <;> positivity
      _ ≤ ∑ q_p : BitString m × XorReg m × (BitString n × XorReg b × W),
            if IsAdversarialInput (findOneRel m) T₀ q_p.1 then
              ‖(permIso (equivUY m n b W z) (embedState (m := m) ψ)).ofLp q_p‖ ^ 2 else 0 := by
          rw [← Finset.sum_image (f := fun q_p : BitString m × XorReg m ×
              (BitString n × XorReg b × W) =>
              if IsAdversarialInput (findOneRel m) T₀ q_p.1 then
                ‖(permIso (equivUY m n b W z) (embedState (m := m) ψ)).ofLp q_p‖ ^ 2 else 0)
            (fun p₁ _ p₂ _ h => hinj h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => by split_ifs <;> positivity)
  have hexp_le : qAdvExpectedSuccessProb S enc (composeRandTree Ts Vs hTs hVs_depth 𝒯₀) 𝒬 ≤
      qAdvExpectedSuccessProb (findOneRel m) (encIdx m) 𝒯₀ 𝒬' := by
    rw [qAdvExpectedSuccessProb_eq, qAdvExpectedSuccessProb_eq]
    unfold composeRandTree; dsimp only
    rw [tsum_pmf_map_mul (composeTree Ts Vs) 𝒯₀.dist (qAdvSuccessProb S enc 𝒬)
      (qAdvSuccessProb_nonneg S enc 𝒬) (qAdvSuccessProb_le_one S enc 𝒬)]
    have hs₁ : Summable fun T₀ : DTree (Fin m) Bool (Fin m) =>
        (𝒯₀.dist T₀).toReal * qAdvSuccessProb S enc 𝒬 (composeTree Ts Vs T₀) :=
      (summable_pmf_toReal 𝒯₀.dist).of_nonneg_of_le
        (fun T₀ => mul_nonneg ENNReal.toReal_nonneg (qAdvSuccessProb_nonneg _ _ _ _))
        (fun T₀ => mul_le_of_le_one_right ENNReal.toReal_nonneg (qAdvSuccessProb_le_one _ _ _ _))
    have hs₂ : Summable fun T₀ : DTree (Fin m) Bool (Fin m) =>
        (𝒯₀.dist T₀).toReal * qAdvSuccessProb (findOneRel m) (encIdx m) 𝒬' T₀ :=
      (summable_pmf_toReal 𝒯₀.dist).of_nonneg_of_le
        (fun T₀ => mul_nonneg ENNReal.toReal_nonneg (qAdvSuccessProb_nonneg _ _ _ _))
        (fun T₀ => mul_le_of_le_one_right ENNReal.toReal_nonneg (qAdvSuccessProb_le_one _ _ _ _))
    exact hs₁.tsum_le_tsum (fun T₀ => mul_le_mul_of_nonneg_left (hpt T₀) ENNReal.toReal_nonneg) hs₂
  exact hexp_le.trans hbound


end Papers.lipics_ccc_2026_39

end
