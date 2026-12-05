module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2608_25743.Defs
public import Papers.arxiv_2608_25743.SigmoidGadgets

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2608_25743.ShallowApprox2D

/-!
# Constructive Sigmoid Subnetwork Approximation (`le1`)

This module proves Lemma 1 (`le1_sigmoid_subnetwork_approx`, Kohler 2026 Theorem 3) constructively
under standard Lean axioms: any `(p, C)`-smooth function `m` on `halfOpenCube d αbar` is uniformly
approximated within `c_err / K ^ p` by a sum of `K ^ d` depth-`L`, width-`r` logistic-sigmoid
subnetworks with input weights bounded by `αbar * K * log K`, hidden weights bounded by `B_n`,
output weights bounded by `c_out * K ^ (smoothOrder p + d)`, and layer-0 hidden in-degree at most
`8 * max 2 (smoothOrder p + d)` (`le1_sigmoid_subnetwork_approx_sparse`).

## Source correspondence (`neurogradprun6.tex`, `arXiv:2608.25743v1`)

- , , : `closedCube_subset_halfOpenCube_succ`,
  `le1_sigmoid_subnetwork_approx_sparse`, `le1_sigmoid_subnetwork_approx`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators NNReal

namespace Papers.arxiv_2608_25743

/-! ### Constructive Sigmoid Subnetwork Approximation (`le1`) -/

section LemmaLe1

/-- Any point in `closedCube d α` lies strictly inside `halfOpenCube d (α + 1)`. -/
theorem closedCube_subset_halfOpenCube_succ {d : ℕ} {α : ℝ} (x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ closedCube d α) : x ∈ halfOpenCube d (α + 1) :=
  fun i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

private noncomputable def maxProdAtomOut (M : ℕ) (z₀ : ℝ) (hM : 2 ≤ M) : ℝ :=
  1 + ∑ k ∈ Finset.Icc 1 4, ∑ a : ProdAtomIdx M k, |prodAtomOut M z₀ hM k a|

private lemma one_le_maxProdAtomOut (M : ℕ) (z₀ : ℝ) (hM : 2 ≤ M) :
    1 ≤ maxProdAtomOut M z₀ hM := by
  dsimp [maxProdAtomOut]
  linarith [Finset.sum_nonneg (s := Finset.Icc 1 4) fun k _ ↦
    Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ abs_nonneg (prodAtomOut M z₀ hM k a)]

private lemma abs_prodAtomOut_le (M : ℕ) (z₀ : ℝ) (hM : 2 ≤ M) {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (a : ProdAtomIdx M k) : |prodAtomOut M z₀ hM k a| ≤ maxProdAtomOut M z₀ hM := by
  dsimp [maxProdAtomOut]
  have h1 := Finset.single_le_sum (f := fun b ↦ |prodAtomOut M z₀ hM k b|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
  have h2 := Finset.single_le_sum (f := fun j ↦ ∑ b : ProdAtomIdx M j, |prodAtomOut M z₀ hM j b|)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_Icc.mpr ⟨hk1, hk4⟩)
  linarith

private lemma abs_prod_sub_prod_le {k : ℕ} (u v : Fin k → ℝ) (hv : ∀ i, |v i| ≤ 1) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (huv : ∀ i, |u i - v i| ≤ δ) :
    |∏ i : Fin k, u i - ∏ i : Fin k, v i| ≤ (k : ℝ) * (1 + δ) ^ k * δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ (n := k), Fin.prod_univ_succ (n := k),
      show u 0 * (∏ i : Fin k, u i.succ) - v 0 * (∏ i : Fin k, v i.succ) =
        (u 0 - v 0) * (∏ i : Fin k, u i.succ) + v 0 * ((∏ i : Fin k, u i.succ) -
          ∏ i : Fin k, v i.succ) by ring]
    have hu_bd : ∀ i : Fin (k + 1), |u i| ≤ 1 + δ := fun i ↦ by
      linarith [abs_sub_abs_le_abs_sub (u i) (v i), hv i, huv i]
    have hprod_u : |∏ i : Fin k, u i.succ| ≤ (1 + δ) ^ (k + 1) :=
      (fin_prod_abs_le_pow (fun i : Fin k ↦ u i.succ) (by linarith) (fun i ↦ hu_bd i.succ)).trans
        (pow_le_pow_right₀ (by linarith) (Nat.le_succ k))
    have h1 : |(u 0 - v 0) * ∏ i : Fin k, u i.succ| ≤ δ * (1 + δ) ^ (k + 1) := by
      rw [abs_mul]; exact mul_le_mul (huv 0) hprod_u (abs_nonneg _) hδ0
    have h2 : |v 0 * ((∏ i : Fin k, u i.succ) - ∏ i : Fin k, v i.succ)| ≤
        1 * ((k : ℝ) * (1 + δ) ^ (k + 1) * δ) := by
      rw [abs_mul]; exact mul_le_mul (hv 0) ((ih _ _ (fun i ↦ hv i.succ) (fun i ↦ huv i.succ)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith) (Nat.le_succ k)) (Nat.cast_nonneg k)) hδ0))
        (abs_nonneg _) zero_le_one
    refine (abs_add_le _ _).trans (le_trans (add_le_add h1 h2) ?_); push_cast; linarith

private lemma prodGadget_rel_step {M : ℕ} (hM : 2 ≤ M) {z₀ Cerr R δ : ℝ} (hCerr : 0 ≤ Cerr)
    (hR0 : 0 ≤ R) (hR8 : R ≤ 1 / 8) (hδ0 : 0 ≤ δ) (hδR : δ ≤ R)
    (hpg : ∀ {k : ℕ}, 1 ≤ k → k ≤ 4 → ∀ y : Fin k → ℝ, (∑ i : Fin k, |y i|) ≤ 1 →
      |prodGadget M z₀ hM k y - ∏ i : Fin k, y i| ≤ Cerr * (∑ i : Fin k, |y i|) ^ (2 * M + 1))
    {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) {u v : Fin k → ℝ}
    (hv : ∀ i, |v i| ≤ R) (huv : ∀ i, |u i - v i| ≤ δ) :
    |∏ i : Fin k, v i| ≤ R ∧
      |prodGadget M z₀ hM k u - ∏ i : Fin k, v i| ≤ Cerr * (8 * R) ^ (2 * M + 1) + 10 * δ := by
  have hk_real : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
  have hv1 : ∀ i, |v i| ≤ 1 := fun i ↦ (hv i).trans (by linarith)
  have hu_bd : ∀ i, |u i| ≤ 2 * R := fun i ↦ by
    linarith [abs_sub_abs_le_abs_sub (u i) (v i), hv i, huv i]
  have hsum_u : ∑ i : Fin k, |u i| ≤ 8 * R :=
    (Finset.sum_le_sum (g := fun _ ↦ 2 * R) fun i _ ↦ hu_bd i).trans (by simp; nlinarith)
  have hprod_v : |∏ i : Fin k, v i| ≤ R := (fin_prod_abs_le_pow v hR0 hv).trans
    ((pow_le_pow_of_le_one hR0 (by linarith) hk1).trans_eq (pow_one _))
  have hp1 : |prodGadget M z₀ hM k u - ∏ i : Fin k, u i| ≤ Cerr * (8 * R) ^ (2 * M + 1) :=
    (hpg hk1 hk4 u (hsum_u.trans (by linarith))).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum_u _) hCerr)
  have hp2 : |∏ i : Fin k, u i - ∏ i : Fin k, v i| ≤ 10 * δ := by
    refine (abs_prod_sub_prod_le u v hv1 hδ0 huv).trans ?_
    have h1δ : (1 + δ) ^ k ≤ (5 / 4 : ℝ) ^ 4 :=
      (pow_le_pow_left₀ (by linarith) (by linarith : 1 + δ ≤ 5 / 4) k).trans
        (pow_le_pow_right₀ (by norm_num) hk4)
    exact mul_le_mul_of_nonneg_right (by nlinarith [show (5 / 4 : ℝ) ^ 4 ≤ 5 / 2 by norm_num]) hδ0
  refine ⟨hprod_v, (abs_sub_le (prodGadget M z₀ hM k u) (∏ i, u i) (∏ i, v i)).trans
    (add_le_add hp1 hp2)⟩

private noncomputable def finEmbedOfCardLe {α : Type*} [Fintype α] {r : ℕ}
    (h : Fintype.card α ≤ r) :
    { p : (α → Fin r) × (Fin r → Option α) //
      Function.Injective p.1 ∧ (∀ a : α, p.2 (p.1 a) = some a) ∧
        (∀ k a, p.2 k = some a → p.1 a = k) } := by
  classical
  let e : α ↪ Fin r := (Fintype.equivFin α).toEmbedding.trans
    ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt h⟩, fun _ _ hij ↦ Fin.ext (Fin.mk.inj hij)⟩
  refine ⟨⟨e, fun k ↦ if hk : ∃ a, e a = k then some (Classical.choose hk) else none⟩,
    e.injective, fun a ↦ ?_, fun k a hk ↦ ?_⟩
  · have hex : ∃ a', e a' = e a := ⟨a, rfl⟩
    simp only [hex, ↓reduceDIte, congrArg some (e.injective (Classical.choose_spec hex))]
  · by_cases hex : ∃ a', e a' = k
    · simp only [hex, ↓reduceDIte, Option.some.injEq] at hk; exact hk ▸ Classical.choose_spec hex
    · simp [hex] at hk

private def stageWidth (N₀ : ℕ) : ℕ → ℕ
  | 0 => N₀ | 1 => (N₀ + 3) / 4 | s + 2 => (stageWidth N₀ (s + 1) + 1) / 2

private lemma stageWidth_bounds {N₀ L : ℕ} (hN1 : 1 ≤ N₀) (hL2 : 2 ≤ L) (hNL : N₀ ≤ 2 ^ L) :
    ∀ s, 1 ≤ s → s ≤ L - 1 → 1 ≤ stageWidth N₀ s ∧ stageWidth N₀ s ≤ 2 ^ (L - 1 - s) := by
  intro s hs1 hsL; induction s with
  | zero => omega
  | succ s ih =>
    rcases s with _ | s'
    · have h4 : 2 ^ L = 4 * 2 ^ (L - 2) := by
        conv_lhs => rw [show L = (L - 2) + 2 by omega]
        rw [pow_add, mul_comm]; norm_num
      rw [show L - 1 - 1 = L - 2 by omega]; dsimp [stageWidth]; exact ⟨by omega, by omega⟩
    · obtain ⟨h1, h2⟩ := ih (by omega) (by omega)
      rw [show L - 1 - (s' + 1) = (L - 1 - (s' + 1 + 1)) + 1 by omega, pow_succ'] at h2
      dsimp [stageWidth]; exact ⟨by omega, by omega⟩

private lemma stageWidth_top {N₀ L : ℕ} (hN1 : 1 ≤ N₀) (hL2 : 2 ≤ L) (hNL : N₀ ≤ 2 ^ L) :
    stageWidth N₀ (L - 1) = 1 := by
  obtain ⟨h1, h2⟩ := stageWidth_bounds hN1 hL2 hNL (L - 1) (by omega) le_rfl
  rw [Nat.sub_self, pow_zero] at h2; omega

private def stageArity (N₀ s j : ℕ) : ℕ :=
  if s = 0 then min 4 (N₀ - 4 * j) else if 2 * j + 1 < stageWidth N₀ s then 2 else 1

private def stageChild (s j c : ℕ) : ℕ := if s = 0 then 4 * j + c else 2 * j + c

private lemma stageArity_bounds {N₀ s : ℕ} (j : Fin (stageWidth N₀ (s + 1))) :
    1 ≤ stageArity N₀ s j.val ∧ stageArity N₀ s j.val ≤ 4 := by
  rcases s with _ | s' <;> (dsimp [stageWidth, stageArity] at j ⊢; try split_ifs) <;> omega

private lemma stageChild_lt {N₀ s j c : ℕ} (hj : j < stageWidth N₀ (s + 1))
    (hc : c < stageArity N₀ s j) : stageChild s j c < stageWidth N₀ s := by
  rcases s with _ | s' <;>
    (dsimp [stageWidth, stageArity, stageChild] at hj hc ⊢; try split_ifs at hc) <;> omega

private lemma stageChild_inj {N₀ s j₁ j₂ c₁ c₂ : ℕ} (hc₁ : c₁ < stageArity N₀ s j₁)
    (hc₂ : c₂ < stageArity N₀ s j₂) (heq : stageChild s j₁ c₁ = stageChild s j₂ c₂) :
    j₁ = j₂ ∧ c₁ = c₂ := by
  rcases s with _ | s' <;>
    (dsimp [stageArity, stageChild] at hc₁ hc₂ heq; try split_ifs at hc₁ hc₂) <;> omega

private lemma prod_stage_eq_prod_next (N₀ s : ℕ) (v : Fin (stageWidth N₀ s) → ℝ) :
    (∏ j : Fin (stageWidth N₀ (s + 1)),
      ∏ c : Fin (stageArity N₀ s j.val),
        v ⟨stageChild s j.val c.val, stageChild_lt j.isLt c.isLt⟩) =
      ∏ i : Fin (stageWidth N₀ s), v i := by
  rw [← Fintype.prod_sigma (f := fun p : Σ j : Fin (stageWidth N₀ (s + 1)),
    Fin (stageArity N₀ s j.val) ↦
      v ⟨stageChild s p.1.val p.2.val, stageChild_lt p.1.isLt p.2.isLt⟩)]
  refine Finset.prod_bij
    (fun (p : Σ j : Fin (stageWidth N₀ (s + 1)), Fin (stageArity N₀ s j.val)) _ ↦
      (⟨stageChild s p.1.val p.2.val, stageChild_lt p.1.isLt p.2.isLt⟩ : Fin (stageWidth N₀ s)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun p₁ _ p₂ _ h ↦ by
      rcases p₁ with ⟨j₁, c₁⟩; rcases p₂ with ⟨j₂, c₂⟩
      obtain ⟨hj, hc⟩ := stageChild_inj c₁.isLt c₂.isLt (Fin.mk.inj h)
      have hj' : j₁ = j₂ := Fin.ext hj; subst hj'; cases Fin.ext hc; rfl)
    (fun i _ ↦ ?_) (fun _ _ ↦ rfl)
  rcases s with _ | s'
  · exact ⟨⟨⟨i.val / 4, by dsimp [stageWidth]; omega⟩,
        ⟨i.val % 4, by dsimp [stageArity, stageWidth] at *; omega⟩⟩,
      Finset.mem_univ _, Fin.ext (by dsimp [stageChild]; omega)⟩
  · exact ⟨⟨⟨i.val / 2, by dsimp [stageWidth]; omega⟩,
        ⟨i.val % 2, by dsimp [stageArity]; split_ifs <;> omega⟩⟩,
      Finset.mem_univ _, Fin.ext (by dsimp [stageChild]; omega)⟩

private noncomputable def stageStageApprox (M : ℕ) (z₀ : ℝ) (hM : 2 ≤ M) (N₀ : ℕ)
    (u₀ : Fin N₀ → ℝ) : (s : ℕ) → Fin (stageWidth N₀ s) → ℝ
  | 0, i => u₀ i
  | s + 1, j => prodGadget M z₀ hM (stageArity N₀ s j.val) fun c ↦
      stageStageApprox M z₀ hM N₀ u₀ s ⟨stageChild s j.val c.val, stageChild_lt j.isLt c.isLt⟩

private noncomputable def stageStageExact (N₀ : ℕ) (v₀ : Fin N₀ → ℝ) :
    (s : ℕ) → Fin (stageWidth N₀ s) → ℝ
  | 0, i => v₀ i
  | s + 1, j => ∏ c : Fin (stageArity N₀ s j.val),
      stageStageExact N₀ v₀ s ⟨stageChild s j.val c.val, stageChild_lt j.isLt c.isLt⟩

private lemma stageStageExact_top {N₀ L : ℕ} (hN1 : 1 ≤ N₀) (hL2 : 2 ≤ L) (hNL : N₀ ≤ 2 ^ L)
    (v₀ : Fin N₀ → ℝ) :
    stageStageExact N₀ v₀ (L - 1) ⟨0, by have := stageWidth_top hN1 hL2 hNL; omega⟩ =
      ∏ i : Fin N₀, v₀ i := by
  have hprod : ∀ s : ℕ, ∏ j : Fin (stageWidth N₀ s), stageStageExact N₀ v₀ s j =
      ∏ i : Fin N₀, v₀ i := fun s ↦ by
    induction s with | zero => rfl | succ s ih =>
      simp_rw [stageStageExact]; rw [prod_stage_eq_prod_next, ih]
  have hw := stageWidth_top hN1 hL2 hNL
  have h1 := hprod (L - 1)
  rwa [Finset.prod_eq_single ⟨0, by omega⟩ (fun j' _ hne ↦ False.elim (hne (Fin.ext (by omega))))
    (by simp)] at h1

private lemma stageStageApprox_err {M : ℕ} (hM : 2 ≤ M) {z₀ Cerr R : ℝ} (hCerr : 0 ≤ Cerr)
    (hR0 : 0 ≤ R) (hR8 : R ≤ 1 / 8)
    (hpg : ∀ {k : ℕ}, 1 ≤ k → k ≤ 4 → ∀ y : Fin k → ℝ, (∑ i : Fin k, |y i|) ≤ 1 →
      |prodGadget M z₀ hM k y - ∏ i : Fin k, y i| ≤ Cerr * (∑ i : Fin k, |y i|) ^ (2 * M + 1))
    {N₀ : ℕ} {u₀ v₀ : Fin N₀ → ℝ} {δ₀ : ℝ} (hδ0 : 0 ≤ δ₀)
    (hv₀ : ∀ i, |v₀ i| ≤ R) (huv₀ : ∀ i, |u₀ i - v₀ i| ≤ δ₀) :
    ∀ (s : ℕ), ((10 : ℝ) ^ s - 1) / 9 * (Cerr * (8 * R) ^ (2 * M + 1)) + 10 ^ s * δ₀ ≤ R →
      ∀ j : Fin (stageWidth N₀ s),
        |stageStageExact N₀ v₀ s j| ≤ R ∧
          |stageStageApprox M z₀ hM N₀ u₀ s j - stageStageExact N₀ v₀ s j| ≤
            ((10 : ℝ) ^ s - 1) / 9 * (Cerr * (8 * R) ^ (2 * M + 1)) + 10 ^ s * δ₀ := by
  intro s; set T := Cerr * (8 * R) ^ (2 * M + 1); have hT0 : 0 ≤ T := by positivity
  induction s with
  | zero => intro _ j; exact ⟨hv₀ j, by simpa [stageStageApprox, stageStageExact] using huv₀ j⟩
  | succ s ih =>
    intro hs j
    have hs' : ((10 : ℝ) ^ s - 1) / 9 * T + 10 ^ s * δ₀ ≤ R := by
      have h10 : (1 : ℝ) ≤ 10 ^ s := one_le_pow₀ (by norm_num)
      exact (show ((10 : ℝ) ^ s - 1) / 9 * T + 10 ^ s * δ₀ ≤
        ((10 : ℝ) ^ (s + 1) - 1) / 9 * T + 10 ^ (s + 1) * δ₀ by rw [pow_succ]; nlinarith).trans hs
    have hδs0 : 0 ≤ ((10 : ℝ) ^ s - 1) / 9 * T + 10 ^ s * δ₀ := by
      have h10 : (1 : ℝ) ≤ 10 ^ s := one_le_pow₀ (by norm_num); positivity
    have hstep := prodGadget_rel_step hM hCerr hR0 hR8 hδs0 hs' hpg
      (stageArity_bounds j).1 (stageArity_bounds j).2
      (u := fun c ↦
        stageStageApprox M z₀ hM N₀ u₀ s ⟨stageChild s j.val c.val, stageChild_lt j.isLt c.isLt⟩)
      (v := fun c ↦
        stageStageExact N₀ v₀ s ⟨stageChild s j.val c.val, stageChild_lt j.isLt c.isLt⟩)
      (fun c ↦ (ih hs' ⟨stageChild s j.val c.val, stageChild_lt j.isLt c.isLt⟩).1)
      (fun c ↦ (ih hs' ⟨stageChild s j.val c.val, stageChild_lt j.isLt c.isLt⟩).2)
    refine ⟨hstep.1, hstep.2.trans_eq ?_⟩; rw [pow_succ]; ring

private abbrev BinAtom (M N₀ l : ℕ) : Type :=
  Σ j : Fin (stageWidth N₀ (l + 1)), ProdAtomIdx M (stageArity N₀ l j.val)

private abbrev Layer0Atom (d k M : ℕ) : Type := Fin d ⊕ (Fin k × ProdAtomIdx M 1)

private noncomputable def le1ConstructiveNet {d L r k : ℕ} (hL2 : 2 ≤ L)
    (M : ℕ) (z₀ : ℝ) (hM : 2 ≤ M) (K : ℕ) (αbar : ℝ)
    (m : Fin d → Fin K) (b : Fin d → Fin 2) (α : Fin k → Fin d) (c_m : EuclideanSpace ℝ (Fin d))
    (inv0 : Fin r → Option (Layer0Atom d k M))
    (inv : ∀ l : Fin (L - 1), Fin r → Option (BinAtom M (d + k) l.val))
    (outScale : ℝ) : WeightVec d L r :=
  WithLp.toLp 2 fun e ↦
    match e with
    | .inputW i dIdx =>
      match inv0 i with
      | some (Sum.inl j) =>
        if dIdx = j then psiSlope K ((K : ℝ) * Real.log (K : ℝ)) (m j) (b j) else 0
      | some (Sum.inr ⟨rIdx, a⟩) =>
        if dIdx = α rIdx then prodAtomIn M 1 a 0 * (1 / (2 * αbar * (K : ℝ))) else 0
      | none => 0
    | .inputB i =>
      match inv0 i with
      | some (Sum.inl j) => psiBias αbar K ((K : ℝ) * Real.log (K : ℝ)) (m j) (b j)
      | some (Sum.inr ⟨rIdx, a⟩) =>
        z₀ + prodAtomIn M 1 a 0 * (-c_m (α rIdx) / (2 * αbar * (K : ℝ)))
      | none => 0
    | .hiddenW lIdx i i' =>
      if hl0 : lIdx.val = 0 then
        match inv ⟨0, by omega⟩ i, inv0 i' with
        | some ⟨j, a⟩, some (Sum.inl j0) =>
          if hc : ∃ c : Fin (stageArity (d + k) 0 j.val), stageChild 0 j.val c.val = j0.val then
            prodAtomIn M (stageArity (d + k) 0 j.val) a (Classical.choose hc) * (1 / (K : ℝ))
          else 0
        | some ⟨j, a⟩, some (Sum.inr ⟨rIdx, b1⟩) =>
          if hc : ∃ c : Fin (stageArity (d + k) 0 j.val),
              stageChild 0 j.val c.val = d + rIdx.val then
            prodAtomIn M (stageArity (d + k) 0 j.val) a (Classical.choose hc) *
              prodAtomOut M z₀ hM 1 b1
          else 0
        | _, _ => 0
      else
        match inv ⟨lIdx.val, by omega⟩ i, inv ⟨lIdx.val - 1, by omega⟩ i' with
        | some ⟨j, a⟩, some ⟨j', b'⟩ =>
          if hc : ∃ c : Fin (stageArity (d + k) lIdx.val j.val),
              stageChild lIdx.val j.val c.val = j'.val then
            prodAtomIn M (stageArity (d + k) lIdx.val j.val) a (Classical.choose hc) *
              prodAtomOut M z₀ hM (stageArity (d + k) (lIdx.val - 1) j'.val) b'
          else 0
        | _, _ => 0
    | .hiddenB lIdx i =>
      match inv ⟨lIdx.val, by omega⟩ i with | some _ => z₀ | none => 0
    | .outputW i' =>
      match inv ⟨L - 2, by omega⟩ i' with
      | some ⟨j, a⟩ => outScale * prodAtomOut M z₀ hM (stageArity (d + k) (L - 2) j.val) a
      | none => 0

private lemma sum_eq_sum_emb {α β : Type*} [Fintype α] [Fintype β]
    (emb : α → β) (hemb : Function.Injective emb) (f : β → ℝ)
    (hzero : ∀ b : β, (∀ a : α, emb a ≠ b) → f b = 0) :
    ∑ b : β, f b = ∑ a : α, f (emb a) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) fun b _ hb ↦
      hzero b fun a ha ↦ hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩),
    Finset.sum_image fun _ _ _ _ h ↦ hemb h]

private lemma sum_stageChild_ite {N₀ s : ℕ} {j : Fin (stageWidth N₀ (s + 1))} (n : ℕ)
    (f : Fin (stageArity N₀ s j.val) → ℝ) :
    (∑ c : Fin (stageArity N₀ s j.val), if stageChild s j.val c.val = n then f c else 0) =
      if hc : ∃ c : Fin (stageArity N₀ s j.val), stageChild s j.val c.val = n then
        f (Classical.choose hc)
      else 0 := by
  split_ifs with hc
  · rw [Finset.sum_eq_single (Classical.choose hc)
        (fun c _ hne ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim (hne (Fin.ext
          ((stageChild_inj c.isLt (Classical.choose hc).isLt
            (heq.trans (Classical.choose_spec hc).symm)).2)))) (by simp)]
    simp [Classical.choose_spec hc]
  · exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim (hc ⟨c, heq⟩)

private lemma evalLayerNet_le1ConstructiveNet {d L r k : ℕ} (hL2 : 2 ≤ L)
    (M : ℕ) (z₀ : ℝ) (hM : 2 ≤ M) (K : ℕ) (αbar : ℝ)
    (m : Fin d → Fin K) (b : Fin d → Fin 2) (α : Fin k → Fin d) (c_m : EuclideanSpace ℝ (Fin d))
    (emb0 : Layer0Atom d k M → Fin r) (inv0 : Fin r → Option (Layer0Atom d k M))
    (hemb0 : Function.Injective emb0) (hinv0 : ∀ a, inv0 (emb0 a) = some a)
    (hinv0_some : ∀ i' a, inv0 i' = some a → emb0 a = i')
    (emb : ∀ l : Fin (L - 1), BinAtom M (d + k) l.val → Fin r)
    (inv : ∀ l : Fin (L - 1), Fin r → Option (BinAtom M (d + k) l.val))
    (hemb : ∀ l, Function.Injective (emb l)) (hinv : ∀ l a, inv l (emb l a) = some a)
    (hinv_some : ∀ l i' a, inv l i' = some a → emb l a = i')
    (outScale : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    let w := le1ConstructiveNet hL2 M z₀ hM K αbar m b α c_m inv0 inv outScale
    let u₀ : Fin (d + k) → ℝ := fun idx ↦
      if h : idx.val < d then
        Real.sigmoid (psiSlope K ((K : ℝ) * Real.log (K : ℝ)) (m ⟨idx.val, h⟩) (b ⟨idx.val, h⟩) *
          x ⟨idx.val, h⟩ +
          psiBias αbar K ((K : ℝ) * Real.log (K : ℝ)) (m ⟨idx.val, h⟩) (b ⟨idx.val, h⟩)) / (K : ℝ)
      else
        prodGadget M z₀ hM 1 fun _ ↦
          (x (α ⟨idx.val - d, by omega⟩) - c_m (α ⟨idx.val - d, by omega⟩)) / (2 * αbar * (K : ℝ))
    evalNet w x = outScale * ∑ j : Fin (stageWidth (d + k) (L - 1)),
      stageStageApprox M z₀ hM (d + k) u₀ (L - 1) j := by
  dsimp only
  set w := le1ConstructiveNet hL2 M z₀ hM K αbar m b α c_m inv0 inv outScale
  set u₀ : Fin (d + k) → ℝ := fun idx ↦
    if h : idx.val < d then
      Real.sigmoid (psiSlope K ((K : ℝ) * Real.log (K : ℝ)) (m ⟨idx.val, h⟩) (b ⟨idx.val, h⟩) *
        x ⟨idx.val, h⟩ +
        psiBias αbar K ((K : ℝ) * Real.log (K : ℝ)) (m ⟨idx.val, h⟩) (b ⟨idx.val, h⟩)) / (K : ℝ)
    else
      prodGadget M z₀ hM 1 fun _ ↦
        (x (α ⟨idx.val - d, by omega⟩) - c_m (α ⟨idx.val - d, by omega⟩)) / (2 * αbar * (K : ℝ))
  have hlayer0_inl : ∀ j : Fin d, evalLayerNet w 0 (emb0 (Sum.inl j)) x =
      Real.sigmoid (psiSlope K ((K : ℝ) * Real.log (K : ℝ)) (m j) (b j) * x j +
        psiBias αbar K ((K : ℝ) * Real.log (K : ℝ)) (m j) (b j)) := fun j ↦ by
    rw [evalLayerNet_zero]; congr 1
    simp [w, le1ConstructiveNet, hinv0 (Sum.inl j), ite_mul]
  have hlayer0_inr : ∀ (rIdx : Fin k) (b1 : ProdAtomIdx M 1),
      evalLayerNet w 0 (emb0 (Sum.inr ⟨rIdx, b1⟩)) x =
        Real.sigmoid (z₀ + prodAtomIn M 1 b1 0 *
          ((x (α rIdx) - c_m (α rIdx)) / (2 * αbar * (K : ℝ)))) := fun rIdx b1 ↦ by
    rw [evalLayerNet_zero]; congr 1
    simp only [w, le1ConstructiveNet, WithLp.ofLp_toLp, hinv0 (Sum.inr ⟨rIdx, b1⟩),
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hhidden : ∀ (s : ℕ) (hs : s < L - 1) (j : Fin (stageWidth (d + k) (s + 1)))
      (a : ProdAtomIdx M (stageArity (d + k) s j.val)),
      evalLayerNet w (s + 1) (emb ⟨s, hs⟩ ⟨j, a⟩) x =
        Real.sigmoid (z₀ + ∑ c : Fin (stageArity (d + k) s j.val),
          prodAtomIn M (stageArity (d + k) s j.val) a c *
            stageStageApprox M z₀ hM (d + k) u₀ s
              ⟨stageChild s j.val c.val, stageChild_lt j.isLt c.isLt⟩) := by
    intro s; induction s with
    | zero =>
      intro hs j a; rw [evalLayerNet_succ _ hs]; congr 1
      let l0 : Fin (L - 1) := ⟨0, hs⟩
      have hb : w (.hiddenB l0 (emb l0 ⟨j, a⟩)) = z₀ := by
        simp [w, le1ConstructiveNet, l0, hinv l0 ⟨j, a⟩]
      rw [hb, add_comm]; congr 1
      have hsum : ∑ i' : Fin r, w (.hiddenW l0 (emb l0 ⟨j, a⟩) i') * evalLayerNet w 0 i' x =
          ∑ a0 : Layer0Atom d k M, w (.hiddenW l0 (emb l0 ⟨j, a⟩) (emb0 a0)) *
            evalLayerNet w 0 (emb0 a0) x :=
        sum_eq_sum_emb emb0 hemb0 _ fun i' hnot ↦ by
          have hw0 : w (.hiddenW l0 (emb l0 ⟨j, a⟩) i') = 0 := by
            dsimp only [w, le1ConstructiveNet]
            simp only [l0, ↓reduceDIte, hinv l0 ⟨j, a⟩]
            cases hi' : inv0 i' with
            | none => rfl
            | some a0 => exact False.elim (hnot a0 (hinv0_some i' a0 hi'))
          rw [hw0, zero_mul]
      rw [hsum, Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hlt : ∀ c : Fin (stageArity (d + k) 0 j.val), stageChild 0 j.val c.val < d + k :=
        fun c ↦ by have := stageChild_lt j.isLt c.isLt; dsimp [stageWidth] at this; exact this
      have hinl : ∑ j0 : Fin d, w (.hiddenW l0 (emb l0 ⟨j, a⟩) (emb0 (Sum.inl j0))) *
            evalLayerNet w 0 (emb0 (Sum.inl j0)) x =
          ∑ c : Fin (stageArity (d + k) 0 j.val), if h : stageChild 0 j.val c.val < d then
            prodAtomIn M (stageArity (d + k) 0 j.val) a c * u₀ ⟨stageChild 0 j.val c.val, hlt c⟩
          else 0 := by
        have hstep : ∀ j0 : Fin d, w (.hiddenW l0 (emb l0 ⟨j, a⟩) (emb0 (Sum.inl j0))) *
              evalLayerNet w 0 (emb0 (Sum.inl j0)) x =
            ∑ c : Fin (stageArity (d + k) 0 j.val), if stageChild 0 j.val c.val = j0.val then
              prodAtomIn M (stageArity (d + k) 0 j.val) a c *
                (evalLayerNet w 0 (emb0 (Sum.inl j0)) x / (K : ℝ)) else 0 := fun j0 ↦ by
          rw [sum_stageChild_ite]; dsimp only [w, le1ConstructiveNet]
          simp only [l0, ↓reduceDIte, hinv l0 ⟨j, a⟩, hinv0 (Sum.inl j0)]
          split_ifs <;> ring
        simp_rw [hstep]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        split_ifs with hd1
        · rw [Finset.sum_eq_single ⟨stageChild 0 j.val c.val, hd1⟩
              (fun j0 _ hne ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hne (Fin.ext h.symm)))
              (by simp), ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hlayer0_inl]
          dsimp [u₀]; simp [hd1]
        · exact Finset.sum_eq_zero fun j0 _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
      have hinr : ∑ rIdx : Fin k, ∑ b1 : ProdAtomIdx M 1,
          w (.hiddenW l0 (emb l0 ⟨j, a⟩) (emb0 (Sum.inr ⟨rIdx, b1⟩))) *
            evalLayerNet w 0 (emb0 (Sum.inr ⟨rIdx, b1⟩)) x =
          ∑ c : Fin (stageArity (d + k) 0 j.val), if h : stageChild 0 j.val c.val < d then 0
          else prodAtomIn M (stageArity (d + k) 0 j.val) a c *
            u₀ ⟨stageChild 0 j.val c.val, hlt c⟩ := by
        have hstep : ∀ rIdx : Fin k, (∑ b1 : ProdAtomIdx M 1,
            w (.hiddenW l0 (emb l0 ⟨j, a⟩) (emb0 (Sum.inr ⟨rIdx, b1⟩))) *
              evalLayerNet w 0 (emb0 (Sum.inr ⟨rIdx, b1⟩)) x) =
            ∑ c : Fin (stageArity (d + k) 0 j.val), if stageChild 0 j.val c.val = d + rIdx.val then
              prodAtomIn M (stageArity (d + k) 0 j.val) a c *
                prodGadget M z₀ hM 1 fun _ ↦ (x (α rIdx) - c_m (α rIdx)) / (2 * αbar * (K : ℝ))
            else 0 := fun rIdx ↦ by
          rw [sum_stageChild_ite]
          have hwb : ∀ b1, w (.hiddenW l0 (emb l0 ⟨j, a⟩) (emb0 (Sum.inr ⟨rIdx, b1⟩))) =
              if hc : ∃ c : Fin (stageArity (d + k) 0 j.val),
                  stageChild 0 j.val c.val = d + rIdx.val then
                prodAtomIn M (stageArity (d + k) 0 j.val) a (Classical.choose hc) *
                  prodAtomOut M z₀ hM 1 b1 else 0 := fun b1 ↦ by
            simp [w, le1ConstructiveNet, l0, hinv l0 ⟨j, a⟩, hinv0 (Sum.inr ⟨rIdx, b1⟩)]
          simp_rw [hwb]; split_ifs with hc
          · rw [prodGadget_eq_sum_sigmoid M z₀ hM le_rfl (by omega), Finset.mul_sum]
            refine Finset.sum_congr rfl fun b1 _ ↦ ?_
            rw [hlayer0_inr, Fin.sum_univ_one]; ring
          · simp
        simp_rw [hstep]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hltc := hlt c
        split_ifs with hd1
        · exact Finset.sum_eq_zero fun rIdx _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
        · let r0 : Fin k := ⟨stageChild 0 j.val c.val - d, by omega⟩
          rw [Finset.sum_eq_single r0
              (fun rIdx _ hne ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hne (Fin.ext (by
                dsimp [r0]; omega)))) (by simp),
            ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp [r0]; omega) h]
          dsimp [u₀, r0]; simp [hd1]
      rw [hinl, hinr, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ by dsimp [stageStageApprox]; split_ifs <;> ring
    | succ s' ih =>
      intro hs j a; rw [evalLayerNet_succ _ hs]; congr 1
      let ls : Fin (L - 1) := ⟨s' + 1, hs⟩
      let lsp : Fin (L - 1) := ⟨s', by omega⟩
      have hb : w (.hiddenB ls (emb ls ⟨j, a⟩)) = z₀ := by
        simp [w, le1ConstructiveNet, ls, hinv ls ⟨j, a⟩]
      rw [hb, add_comm]; congr 1
      have hsum : ∑ i' : Fin r, w (.hiddenW ls (emb ls ⟨j, a⟩) i') * evalLayerNet w (s' + 1) i' x =
          ∑ p' : BinAtom M (d + k) s', w (.hiddenW ls (emb ls ⟨j, a⟩) (emb lsp p')) *
            evalLayerNet w (s' + 1) (emb lsp p') x :=
        sum_eq_sum_emb (emb lsp) (hemb lsp) _ fun i' hnot ↦ by
          have hw0 : w (.hiddenW ls (emb ls ⟨j, a⟩) i') = 0 := by
            dsimp only [w, le1ConstructiveNet]
            simp only [ls, Nat.add_one_ne_zero, ↓reduceDIte, hinv ls ⟨j, a⟩]
            cases hi' : inv lsp i' with
            | none => exact (by rw [show inv ⟨s' + 1 - 1, _⟩ i' = none from hi'])
            | some p' => exact False.elim (hnot p' (hinv_some lsp i' p' hi'))
          rw [hw0, zero_mul]
      rw [hsum, Fintype.sum_sigma]
      have hstep : ∀ j' : Fin (stageWidth (d + k) (s' + 1)),
          (∑ b' : ProdAtomIdx M (stageArity (d + k) s' j'.val),
            w (.hiddenW ls (emb ls ⟨j, a⟩) (emb lsp ⟨j', b'⟩)) *
              evalLayerNet w (s' + 1) (emb lsp ⟨j', b'⟩) x) =
          ∑ c : Fin (stageArity (d + k) (s' + 1) j.val),
            if stageChild (s' + 1) j.val c.val = j'.val then
              prodAtomIn M (stageArity (d + k) (s' + 1) j.val) a c *
                stageStageApprox M z₀ hM (d + k) u₀ (s' + 1) j' else 0 := fun j' ↦ by
        rw [sum_stageChild_ite]
        have hwb : ∀ b' : ProdAtomIdx M (stageArity (d + k) s' j'.val),
            w (.hiddenW ls (emb ls ⟨j, a⟩) (emb lsp ⟨j', b'⟩)) =
            if hc : ∃ c : Fin (stageArity (d + k) (s' + 1) j.val),
                stageChild (s' + 1) j.val c.val = j'.val then
              prodAtomIn M (stageArity (d + k) (s' + 1) j.val) a (Classical.choose hc) *
                prodAtomOut M z₀ hM (stageArity (d + k) s' j'.val) b' else 0 := fun b' ↦ by
          dsimp only [w, le1ConstructiveNet]
          have hinv_b : inv ⟨s' + 1 - 1, by omega⟩ (emb lsp ⟨j', b'⟩) = some ⟨j', b'⟩ := hinv lsp _
          simp only [ls, Nat.add_one_ne_zero, ↓reduceDIte, hinv ls ⟨j, a⟩, hinv_b]
          rfl
        simp_rw [hwb]; split_ifs with hc
        · rw [stageStageApprox, prodGadget_eq_sum_sigmoid M z₀ hM (stageArity_bounds j').1
            (stageArity_bounds j').2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b' _ ↦ ?_; rw [ih (by omega) j' b']; ring
        · simp
      simp_rw [hstep]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_eq_single ⟨stageChild (s' + 1) j.val c.val, stageChild_lt j.isLt c.isLt⟩
          (fun j' _ hne ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hne (Fin.ext h.symm)))
          (by simp), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
  rw [evalNet_eq_sum (by omega : 1 ≤ L' + 2)]
  let lTop : Fin (L' + 1) := ⟨L', by omega⟩
  have hsum : ∑ i' : Fin r, w (.outputW i') * evalLayerNet w (L' + 1) i' x =
      ∑ p : BinAtom M (d + k) L', w (.outputW (emb lTop p)) *
        evalLayerNet w (L' + 1) (emb lTop p) x :=
    sum_eq_sum_emb (emb lTop) (hemb lTop) _ fun i' hnot ↦ by
      have hw0 : w (.outputW i') = 0 := by
        dsimp only [w, le1ConstructiveNet]
        cases hi' : inv lTop i' with
        | none => exact (by rw [show inv ⟨L' + 2 - 2, _⟩ i' = none from hi'])
        | some p => exact False.elim (hnot p (hinv_some lTop i' p hi'))
      rw [hw0, zero_mul]
  change ∑ i' : Fin r, w (.outputW i') * evalLayerNet w (L' + 1) i' x =
    outScale * ∑ j : Fin (stageWidth (d + k) (L' + 1)),
      stageStageApprox M z₀ hM (d + k) u₀ (L' + 1) j
  rw [hsum, Fintype.sum_sigma, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [stageStageApprox, prodGadget_eq_sum_sigmoid M z₀ hM (stageArity_bounds j).1
    (stageArity_bounds j).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hw : w (.outputW (emb lTop ⟨j, a⟩)) =
      outScale * prodAtomOut M z₀ hM (stageArity (d + k) L' j.val) a := by
    have hinvTop : inv ⟨L' + 2 - 2, by omega⟩ (emb lTop ⟨j, a⟩) = some ⟨j, a⟩ := hinv lTop ⟨j, a⟩
    dsimp only [w, le1ConstructiveNet]; rw [hinvTop]; rfl
  rw [hw, hhidden L' (by omega) j a, mul_assoc]

private lemma sum_two_pow_binArity (w : ℕ) :
    ∑ j : Fin ((w + 1) / 2), 2 ^ (if 2 * j.val + 1 < w then 2 else 1) = 2 * w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rcases w with _ | _ | w'
    · simp
    · simp
    · rw [show (w' + 2 + 1) / 2 = (w' + 1) / 2 + 1 by omega, Fin.sum_univ_succ]
      simp only [Fin.val_zero, mul_zero, zero_add, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ,
        ↓reduceIte, Fin.val_succ]
      have hsh : ∀ j : Fin ((w' + 1) / 2),
          (if 2 * (j.val + 1) + 1 < w' + 2 then 2 else 1) =
            if 2 * j.val + 1 < w' then 2 else 1 := fun j ↦ by
        by_cases h : 2 * j.val + 1 < w' <;>
          simp [h, show 2 * (j.val + 1) + 1 < w' + 2 ↔ 2 * j.val + 1 < w' by omega]
      simp_rw [hsh]; rw [ih w' (by omega)]; ring

private lemma card_binAtom_one_le (M l : ℕ) : Fintype.card (BinAtom M 1 l) ≤ 2 * M := by
  rw [Fintype.card_sigma]
  have h1 : ∑ j : Fin (stageWidth 1 (l + 1)),
      Fintype.card (ProdAtomIdx M (stageArity 1 l j.val)) =
      M * ∑ j : Fin (stageWidth 1 (l + 1)), 2 ^ stageArity 1 l j.val := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [card_prodAtomIdx]
    obtain ⟨a', ha'⟩ : ∃ a', stageArity 1 l j.val = a' + 1 :=
      ⟨stageArity 1 l j.val - 1, by have := (stageArity_bounds j).1; omega⟩
    rw [ha', Nat.add_sub_cancel, pow_succ]; ring
  rw [h1]
  have hw1 : ∀ s : ℕ, stageWidth 1 s = 1 := fun s ↦ by
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      rcases s with _ | _ | s' <;> [rfl; rfl; (dsimp [stageWidth]; rw [ih (s' + 1) (by omega)])]
  have hsum : ∑ j : Fin (stageWidth 1 (l + 1)), 2 ^ stageArity 1 l j.val = 2 := by
    rcases l with _ | l'
    · decide
    · have ha0 : stageArity 1 (l' + 1) 0 = 1 := by dsimp [stageArity]; rw [hw1]; simp
      rw [← Equiv.sum_comp (Fin.castOrderIso (hw1 (l' + 2))).symm.toEquiv,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hcast : ((Fin.castOrderIso (hw1 (l' + 2))).symm.toEquiv (0 : Fin 1)).val = 0 := rfl
      rw [hcast, ha0, pow_one]
  rw [hsum]; omega

private lemma card_layer0Atom_le_four_mul (d k M q r : ℕ) (hd : 1 ≤ d) (hk : k ≤ q)
    (hMeq : M = max 2 (q + d)) (hqdr : 4 * (q + d) * (q + d) ≤ r) :
    Fintype.card (Layer0Atom d k M) ≤ r := by
  have hc : Fintype.card (Layer0Atom d k M) ≤ d + 2 * M * q := by
    dsimp only [Layer0Atom]
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_prodAtomIdx]
    norm_num; nlinarith
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · rw [mul_zero, add_zero] at hc
    exact hc.trans ((show d ≤ 4 * (0 + d) * (0 + d) by nlinarith [Nat.le_mul_self d]).trans hqdr)
  · have hM_val : M = q + d := by rw [hMeq]; omega
    subst hM_val
    exact hc.trans ((by nlinarith : d + 2 * (q + d) * q ≤ 4 * (q + d) * (q + d)).trans hqdr)

private lemma card_binAtom_le_four_mul (M N₀ l : ℕ) (hN1 : 1 ≤ N₀) :
    Fintype.card (BinAtom M N₀ l) ≤ 4 * M * N₀ := by
  rw [Fintype.card_sigma]
  have h1 : ∑ j : Fin (stageWidth N₀ (l + 1)),
      Fintype.card (ProdAtomIdx M (stageArity N₀ l j.val)) =
      M * ∑ j : Fin (stageWidth N₀ (l + 1)), 2 ^ stageArity N₀ l j.val := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [card_prodAtomIdx]
    obtain ⟨a', ha'⟩ : ∃ a', stageArity N₀ l j.val = a' + 1 :=
      ⟨stageArity N₀ l j.val - 1, by have := (stageArity_bounds j).1; omega⟩
    rw [ha', Nat.add_sub_cancel, pow_succ]; ring
  rw [h1]; rcases l with _ | l'
  · have hterm : ∀ j : Fin (stageWidth N₀ 1),
        2 ^ stageArity N₀ 0 j.val ≤ 4 * stageArity N₀ 0 j.val := fun j ↦ by
      obtain ⟨ha1, ha4⟩ := stageArity_bounds j
      rcases (by omega : stageArity N₀ 0 j.val = 1 ∨ stageArity N₀ 0 j.val = 2 ∨
        stageArity N₀ 0 j.val = 3 ∨ stageArity N₀ 0 j.val = 4) with h | h | h | h <;>
        rw [h] <;> norm_num
    have hsum_ar_aux : ∀ n : ℕ, ∑ j : Fin ((n + 3) / 4), min 4 (n - 4 * j.val) = n := fun n ↦ by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rcases (by omega : n ≤ 4 ∨ 5 ≤ n) with hn4 | hn5
        · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with
            rfl | rfl | rfl | rfl | rfl <;> decide
        · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 4 := ⟨n - 4, by omega⟩
          rw [show (n' + 4 + 3) / 4 = (n' + 3) / 4 + 1 by omega, Fin.sum_univ_succ]
          simp only [Fin.val_zero, mul_zero, tsub_zero, Fin.val_succ]
          have hcong : ∑ j : Fin ((n' + 3) / 4), min 4 (n' + 4 - 4 * (j.val + 1)) =
              ∑ j : Fin ((n' + 3) / 4), min 4 (n' - 4 * j.val) :=
            Finset.sum_congr rfl fun j _ ↦ by congr 1; omega
          rw [hcong, ih n' (by omega), show min 4 (n' + 4) = 4 by omega]; omega
    calc M * ∑ j : Fin (stageWidth N₀ 1), 2 ^ stageArity N₀ 0 j.val
        ≤ M * ∑ j : Fin (stageWidth N₀ 1), 4 * stageArity N₀ 0 j.val :=
          Nat.mul_le_mul_left M (Finset.sum_le_sum fun j _ ↦ hterm j)
      _ = 4 * M * ∑ j : Fin ((N₀ + 3) / 4), min 4 (N₀ - 4 * j.val) := by
          rw [← Finset.mul_sum]
          change M * (4 * ∑ j : Fin ((N₀ + 3) / 4), min 4 (N₀ - 4 * j.val)) = _; ring
      _ = 4 * M * N₀ := by rw [hsum_ar_aux N₀]
  · have hw_le : ∀ s : ℕ, stageWidth N₀ (s + 1) ≤ N₀ := fun s ↦ by
      induction s with | zero => dsimp [stageWidth]; omega | succ s ih => dsimp [stageWidth]; omega
    have hsum : ∑ j : Fin (stageWidth N₀ (l' + 2)), 2 ^ stageArity N₀ (l' + 1) j.val =
        2 * stageWidth N₀ (l' + 1) := sum_two_pow_binArity _
    rw [hsum]; have h2 := hw_le l'; nlinarith

private lemma card_binAtom_le_of_params (d k M q r l : ℕ) (hd : 1 ≤ d) (hk : k ≤ q)
    (hMeq : M = max 2 (q + d)) (hqdr : 4 * (q + d) * (q + d) ≤ r) :
    Fintype.card (BinAtom M (d + k) l) ≤ r := by
  rcases (by omega : d + k = 1 ∨ 2 ≤ d + k) with hdk1 | hdk2
  · have hle : Fintype.card (BinAtom M (d + k) l) ≤ 2 * M := by
      rw [hdk1]; exact card_binAtom_one_le M l
    have hM_le : M ≤ 2 * (q + d) := by rw [hMeq]; exact max_le (by omega) (by omega)
    exact hle.trans ((by nlinarith : 2 * M ≤ 4 * (q + d) * (q + d)).trans hqdr)
  · have hM_val : M = q + d := by rw [hMeq]; omega
    subst hM_val
    exact (card_binAtom_le_four_mul (q + d) (d + k) l (by omega)).trans
      ((Nat.mul_le_mul_left (4 * (q + d)) (by omega)).trans hqdr)

private abbrev SubIdx (d K q : ℕ) : Type := (Fin d → Fin K) × (Fin d → Fin 2) × TaylorIdx d q

private noncomputable def subIdxCenter {d K : ℕ} (αbar : ℝ) (mGrid : Fin d → Fin K) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ gridPt αbar K (mGrid j).val + αbar / (K : ℝ)

private lemma subIdxCenter_mem_closedCube {d K : ℕ} (hK : 1 ≤ K) {αbar : ℝ} (hα : 0 ≤ αbar)
    (mGrid : Fin d → Fin K) : subIdxCenter αbar mGrid ∈ closedCube d αbar := by
  intro j; dsimp [subIdxCenter]; rw [gridPt_def]
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hmK : ((mGrid j).val : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast (mGrid j).isLt
  have hm0 : (0 : ℝ) ≤ (mGrid j).val := Nat.cast_nonneg _
  refine ⟨by nlinarith [div_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * αbar) hm0) hK0.le,
    div_nonneg hα hK0.le], ?_⟩
  have hdiv : (2 * αbar * ((mGrid j).val : ℝ) + αbar) / (K : ℝ) ≤ 2 * αbar := by
    rw [div_le_iff₀ hK0]; nlinarith
  linarith [show 2 * αbar * ((mGrid j).val : ℝ) / (K : ℝ) + αbar / (K : ℝ) =
    (2 * αbar * ((mGrid j).val : ℝ) + αbar) / (K : ℝ) by rw [add_div]]

private lemma le1_partition_taylor_bound {d : ℕ} {p C αbar : ℝ} (hd : 1 ≤ d) (hp : 0 < p)
    (hC : 0 < C) (hα : 1 ≤ αbar) {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : IsPSmooth p C m) :
    ∃ C_pt : ℝ, 0 < C_pt ∧ ∀ (K : ℕ), 3 ≤ K → ∀ x ∈ halfOpenCube d αbar,
      |m x - ∑ mGrid : Fin d → Fin K,
        (∏ j : Fin d, psi1D αbar K ((K : ℝ) * Real.log (K : ℝ)) (mGrid j) (x j)) *
        taylorPoly (q := smoothOrder p) m (subIdxCenter αbar mGrid) x| ≤ C_pt / (K : ℝ) ^ p := by
  set q := smoothOrder p
  let N_tail : ℕ := Nat.ceil (p + (d : ℝ) + 2)
  let c_tay : ℝ := ((q.factorial : ℝ)⁻¹ * (d : ℝ) ^ q * C)
  let C_near : ℝ := c_tay * (Real.sqrt (d : ℝ) * (2 * αbar * (N_tail + 1 : ℝ))) ^ p
  let C_far : ℝ := c_tay * (2 * Real.sqrt (d : ℝ) * αbar) ^ p
  refine ⟨C_near + C_far + 1, by dsimp [C_near, C_far, c_tay]; positivity, fun K hK x hx ↦ ?_⟩
  have hK0 : (0 : ℝ) < K := by positivity
  set M_sc : ℝ := (K : ℝ) * Real.log (K : ℝ)
  have hlog0 : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
  have hM0 : 0 ≤ M_sc := by positivity
  let w : (Fin d → Fin K) → ℝ := fun mGrid ↦ ∏ j : Fin d, psi1D αbar K M_sc (mGrid j) (x j)
  have hw0 : ∀ mGrid, 0 ≤ w mGrid := fun mGrid ↦
    Finset.prod_nonneg fun j _ ↦ psi1D_nonneg (by positivity) hM0 (mGrid j) (x j)
  have hw1 : ∑ mGrid : Fin d → Fin K, w mGrid = 1 := by
    have hps := Fintype.prod_sum (fun (j : Fin d) (m_j : Fin K) ↦ psi1D αbar K M_sc m_j (x j))
    rw [← hps]; exact Finset.prod_eq_one fun j _ ↦ sum_psi1D (by omega) M_sc (x j)
  have hdiff_eq : m x - ∑ mGrid : Fin d → Fin K, w mGrid *
        taylorPoly (q := q) m (subIdxCenter αbar mGrid) x =
      ∑ mGrid : Fin d → Fin K,
        w mGrid * (m x - taylorPoly (q := q) m (subIdxCenter αbar mGrid) x) := by
    conv_lhs => rw [← one_mul (m x), ← hw1, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let mStar : Fin d → Fin K := fun j ↦ gridIdx αbar (by omega) (x j)
  let nearP : (Fin d → Fin K) → Prop := fun mGrid ↦
    ∀ j : Fin d, Int.natAbs ((mGrid j).val - (mStar j).val) ≤ N_tail
  classical
  have hnear_bd : |∑ mGrid ∈ Finset.univ.filter nearP,
      w mGrid * (m x - taylorPoly (q := q) m (subIdxCenter αbar mGrid) x)| ≤
        C_near / (K : ℝ) ^ p := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ mGrid ∈ Finset.univ.filter nearP,
        |w mGrid * (m x - taylorPoly (q := q) m (subIdxCenter αbar mGrid) x)| ≤
          w mGrid * (C_near / (K : ℝ) ^ p) := fun mGrid hmG ↦ by
      have hnear := (Finset.mem_filter.mp hmG).2
      rw [abs_mul, abs_of_nonneg (hw0 mGrid)]
      refine mul_le_mul_of_nonneg_left
        ((abs_sub_taylorPoly_le hp hC.le hm _ _).trans ?_) (hw0 mGrid)
      have hnorm : ‖x - subIdxCenter αbar mGrid‖ ≤
          Real.sqrt (d : ℝ) * (2 * αbar * (N_tail + 1 : ℝ)) / (K : ℝ) := by
        rw [EuclideanSpace.norm_eq]
        have hsq : ∑ j : Fin d, ‖(x - subIdxCenter αbar mGrid) j‖ ^ 2 ≤
            (d : ℝ) * (2 * αbar * (N_tail + 1 : ℝ) / (K : ℝ)) ^ 2 := by
          refine (Finset.sum_le_sum (g := fun _ ↦ (2 * αbar * (N_tail + 1 : ℝ) / (K : ℝ)) ^ 2)
              (fun j _ ↦ ?_)).trans_eq (by simp)
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          have hbox := mem_gridBox (by positivity : 0 < αbar) (by omega : 1 ≤ K) (hx j)
          have hna : |((mStar j).val : ℝ) - ((mGrid j).val : ℝ)| ≤ (N_tail : ℝ) := by
            have hz : |(((mGrid j).val : ℤ) - ((mStar j).val : ℤ))| ≤ (N_tail : ℤ) := by
              rw [← Int.natCast_natAbs]; exact_mod_cast hnear j
            rw [abs_sub_comm]; simpa [Int.cast_abs] using (Int.cast_le (R := ℝ)).mpr hz
          have hcoord : |x j - subIdxCenter αbar mGrid j| ≤
              2 * αbar * (N_tail + 1 : ℝ) / (K : ℝ) := by
            dsimp [subIdxCenter]; rw [gridPt_def]
            have hlo : -αbar + 2 * αbar * ((mStar j).val : ℝ) / (K : ℝ) ≤ x j := by
              simpa [gridPt_def] using hbox.1
            have hup : x j ≤ -αbar + 2 * αbar * (((mStar j).val : ℝ) + 1) / (K : ℝ) := by
              simpa [gridPt_def, Nat.cast_add, Nat.cast_one] using hbox.2.le
            rw [abs_le] at hna ⊢
            have hdiv : 2 * αbar * ((mStar j).val : ℝ) / (K : ℝ) -
                2 * αbar * ((mGrid j).val : ℝ) / (K : ℝ) =
                2 * αbar * (((mStar j).val : ℝ) - ((mGrid j).val : ℝ)) / (K : ℝ) := by ring
            have hlo_d : -(2 * αbar * (N_tail : ℝ) / (K : ℝ)) ≤
                2 * αbar * (((mStar j).val : ℝ) - ((mGrid j).val : ℝ)) / (K : ℝ) := by
              rw [← neg_div]; exact div_le_div_of_nonneg_right (by nlinarith) hK0.le
            have hhi_d : 2 * αbar * (((mStar j).val : ℝ) - ((mGrid j).val : ℝ)) / (K : ℝ) ≤
                2 * αbar * (N_tail : ℝ) / (K : ℝ) :=
              div_le_div_of_nonneg_right (by nlinarith) hK0.le
            have hup_eq : 2 * αbar * (((mStar j).val : ℝ) + 1) / (K : ℝ) =
                2 * αbar * ((mStar j).val : ℝ) / (K : ℝ) + 2 * (αbar / (K : ℝ)) := by ring
            have hbd_eq : 2 * αbar * ((N_tail : ℝ) + 1) / (K : ℝ) =
                2 * αbar * (N_tail : ℝ) / (K : ℝ) + 2 * (αbar / (K : ℝ)) := by ring
            have hαK : 0 ≤ αbar / (K : ℝ) := by positivity
            constructor <;> linarith
          have hsq' := mul_le_mul hcoord hcoord (abs_nonneg _) (by positivity)
          rwa [← sq, sq_abs, ← sq] at hsq'
        exact (Real.sqrt_le_sqrt hsq).trans_eq (by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]; ring)
      calc c_tay * ‖x - subIdxCenter αbar mGrid‖ ^ p
          ≤ c_tay * (Real.sqrt (d : ℝ) * (2 * αbar * (N_tail + 1 : ℝ)) / (K : ℝ)) ^ p :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hnorm hp.le)
              (by positivity)
        _ = C_near / (K : ℝ) ^ p := by
            rw [Real.div_rpow (by positivity) hK0.le]; dsimp [C_near]; ring
    refine (Finset.sum_le_sum hterm).trans ?_; rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset nearP Finset.univ)
        fun _ _ _ ↦ hw0 _).trans_eq hw1) (by positivity)).trans_eq (one_mul _)
  have hfar_bd : |∑ mGrid ∈ Finset.univ.filter (fun g ↦ ¬ nearP g),
      w mGrid * (m x - taylorPoly (q := q) m (subIdxCenter αbar mGrid) x)| ≤
        C_far / (K : ℝ) ^ p := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ mGrid ∈ Finset.univ.filter (fun g ↦ ¬ nearP g),
        |w mGrid * (m x - taylorPoly (q := q) m (subIdxCenter αbar mGrid) x)| ≤
          (1 / ((K : ℝ) ^ d * (K : ℝ) ^ p)) * C_far := fun mGrid hmG ↦ by
      have hnot := (Finset.mem_filter.mp hmG).2
      have hex_far : ∃ j₀ : Fin d, N_tail < Int.natAbs ((mGrid j₀).val - (mStar j₀).val) := by
        by_contra hall; push Not at hall; exact hnot hall
      obtain ⟨j₀, hj₀⟩ := hex_far
      rw [abs_mul, abs_of_nonneg (hw0 mGrid)]
      have hw_bd : w mGrid ≤ 1 / ((K : ℝ) ^ d * (K : ℝ) ^ p) := by
        have hα0 : 0 ≤ αbar := by linarith
        have hprod1 : w mGrid ≤ psi1D αbar K M_sc (mGrid j₀) (x j₀) := by
          dsimp [w]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
          exact mul_le_of_le_one_right (psi1D_nonneg hα0 hM0 _ _) <|
            Finset.induction_on (Finset.univ.erase j₀) (by simp) fun a s ha ih ↦ by
              rw [Finset.prod_insert ha]
              exact (mul_le_mul (psi1D_le_one _ _) ih (Finset.prod_nonneg fun j _ ↦
                psi1D_nonneg hα0 hM0 _ _) zero_le_one).trans_eq (one_mul 1)
        refine hprod1.trans ((psi1D_tail_le (by positivity) (by omega) hM0
          (mem_gridBox (by positivity) (by omega) (hx j₀)) (Nat.succ_le_of_lt hj₀)).trans ?_)
        have hexp_ge : (p + (d : ℝ)) * Real.log (K : ℝ) ≤
            M_sc * (2 * αbar * (N_tail : ℝ) / (K : ℝ)) := by
          have hNt : p + (d : ℝ) + 2 ≤ (N_tail : ℝ) := Nat.le_ceil _
          have heq : M_sc * (2 * αbar * (N_tail : ℝ) / (K : ℝ)) =
              (2 * αbar * (N_tail : ℝ)) * Real.log (K : ℝ) := by
            dsimp [M_sc]; field_simp [hK0.ne']
          rw [heq]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        calc Real.exp (-(M_sc * (2 * αbar * (N_tail : ℝ) / (K : ℝ))))
            ≤ Real.exp (-((p + (d : ℝ)) * Real.log (K : ℝ))) :=
              Real.exp_le_exp.mpr (neg_le_neg hexp_ge)
          _ = ((K : ℝ) ^ (p + (d : ℝ)))⁻¹ := by
              rw [Real.exp_neg, mul_comm, ← Real.rpow_def_of_pos hK0]
          _ = 1 / ((K : ℝ) ^ d * (K : ℝ) ^ p) := by
              rw [Real.rpow_add hK0, Real.rpow_natCast, one_div, mul_comm]
      have htay_bd : |m x - taylorPoly (q := q) m (subIdxCenter αbar mGrid) x| ≤ C_far := by
        refine (abs_sub_taylorPoly_le hp hC.le hm _ _).trans ?_
        have hnorm : ‖x - subIdxCenter αbar mGrid‖ ≤ 2 * Real.sqrt (d : ℝ) * αbar := by
          calc ‖x - subIdxCenter αbar mGrid‖ ≤ ‖x‖ + ‖subIdxCenter αbar mGrid‖ := norm_sub_le _ _
            _ ≤ Real.sqrt (d : ℝ) * αbar + Real.sqrt (d : ℝ) * αbar :=
                add_le_add (norm_le_of_mem_closedCube (by positivity)
                  (halfOpenCube_subset_closedCube d αbar hx))
                  (norm_le_of_mem_closedCube (by positivity)
                    (subIdxCenter_mem_closedCube (by omega) (by positivity) mGrid))
            _ = 2 * Real.sqrt (d : ℝ) * αbar := by ring
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hnorm hp.le)
          (by positivity)
      exact mul_le_mul hw_bd htay_bd (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_; simp only [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter (fun g : Fin d → Fin K ↦ ¬ nearP g)).card : ℝ) ≤
        (K : ℝ) ^ d := by
      have hle : (Finset.univ.filter (fun g : Fin d → Fin K ↦ ¬ nearP g)).card ≤
          (Finset.univ : Finset (Fin d → Fin K)).card := Finset.card_filter_le _ _
      simpa using (Nat.cast_le.mpr hle : ((Finset.univ.filter _).card : ℝ) ≤ _)
    calc ((Finset.univ.filter _).card : ℝ) * (1 / ((K : ℝ) ^ d * (K : ℝ) ^ p) * C_far)
        ≤ (K : ℝ) ^ d * (1 / ((K : ℝ) ^ d * (K : ℝ) ^ p) * C_far) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C_far / (K : ℝ) ^ p := by field_simp [pow_ne_zero d hK0.ne']
  rw [hdiff_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ nearP]
  have hle_sum : C_near / (K : ℝ) ^ p + C_far / (K : ℝ) ^ p ≤
      (C_near + C_far + 1) / (K : ℝ) ^ p := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact (abs_add_le _ _).trans ((add_le_add hnear_bd hfar_bd).trans hle_sum)

private noncomputable def subIdxTarget {d K q : ℕ} (αbar : ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (pIdx : SubIdx d K q)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∏ j : Fin d, psiCoef K (pIdx.1 j) (pIdx.2.1 j) *
    Real.sigmoid (psiSlope K ((K : ℝ) * Real.log (K : ℝ)) (pIdx.1 j) (pIdx.2.1 j) * x j +
      psiBias αbar K ((K : ℝ) * Real.log (K : ℝ)) (pIdx.1 j) (pIdx.2.1 j))) *
  (taylorCoeff m (subIdxCenter αbar pIdx.1) pIdx.2.2 *
    ∏ rIdx : Fin pIdx.2.2.1.val, (x (pIdx.2.2.2 rIdx) - subIdxCenter αbar pIdx.1 (pIdx.2.2.2 rIdx)))

private lemma sum_subIdxTarget_eq {d K q : ℕ} (αbar : ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ pIdx : SubIdx d K q, subIdxTarget αbar m pIdx x =
      ∑ mGrid : Fin d → Fin K,
        (∏ j : Fin d, psi1D αbar K ((K : ℝ) * Real.log (K : ℝ)) (mGrid j) (x j)) *
        taylorPoly (q := q) m (subIdxCenter αbar mGrid) x := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun mGrid _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have h1 : ∀ b : Fin d → Fin 2, (∑ idx : TaylorIdx d q, subIdxTarget αbar m (mGrid, b, idx) x) =
      (∏ j : Fin d, psiCoef K (mGrid j) (b j) *
        Real.sigmoid (psiSlope K ((K : ℝ) * Real.log (K : ℝ)) (mGrid j) (b j) * x j +
          psiBias αbar K ((K : ℝ) * Real.log (K : ℝ)) (mGrid j) (b j))) *
        taylorPoly (q := q) m (subIdxCenter αbar mGrid) x := fun b ↦ by
    rw [taylorPoly_def, Finset.mul_sum]; rfl
  simp_rw [h1]; rw [← Finset.sum_mul]; congr 1
  rw [← Fintype.prod_sum (fun (j : Fin d) (a : Fin 2) ↦
    psiCoef K (mGrid j) a *
      Real.sigmoid (psiSlope K ((K : ℝ) * Real.log (K : ℝ)) (mGrid j) a * x j +
        psiBias αbar K ((K : ℝ) * Real.log (K : ℝ)) (mGrid j) a))]
  exact Finset.prod_congr rfl fun j _ ↦ (psi1D_eq_sum_two αbar _ (mGrid j) (x j)).symm

private noncomputable def le1SubWeight {d L r K q : ℕ} (hL2 : 2 ≤ L)
    (M : ℕ) (z₀ : ℝ) (hM : 2 ≤ M) (αbar : ℝ) (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (inv0Of : ∀ k ≤ q, Fin r → Option (Layer0Atom d k M))
    (invOf : ∀ (k : ℕ) (_ : k ≤ q) (l : Fin (L - 1)), Fin r → Option (BinAtom M (d + k) l.val))
    (pIdx : SubIdx d K q) : WeightVec d L r :=
  have hk : pIdx.2.2.1.val ≤ q := Nat.lt_succ_iff.mp pIdx.2.2.1.isLt
  le1ConstructiveNet hL2 M z₀ hM K αbar pIdx.1 pIdx.2.1 pIdx.2.2.2 (subIdxCenter αbar pIdx.1)
    (inv0Of pIdx.2.2.1.val hk) (invOf pIdx.2.2.1.val hk)
    ((∏ j : Fin d, psiCoef K (pIdx.1 j) (pIdx.2.1 j)) *
      taylorCoeff m (subIdxCenter αbar pIdx.1) pIdx.2.2 *
      (2 * αbar) ^ pIdx.2.2.1.val * (K : ℝ) ^ (d + pIdx.2.2.1.val))

private lemma le1SubWeight_bounds {d L r K q : ℕ} (hL2 : 2 ≤ L)
    (M : ℕ) (z₀ : ℝ) (hM : 2 ≤ M) (hK : 3 ≤ K) (hMK : |z₀| + (M : ℝ) ≤ (K : ℝ))
    {αbar : ℝ} (hα : 1 ≤ αbar) (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (inv0Of : ∀ k ≤ q, Fin r → Option (Layer0Atom d k M))
    (invOf : ∀ (k : ℕ) (_ : k ≤ q) (l : Fin (L - 1)), Fin r → Option (BinAtom M (d + k) l.val))
    {c_out : ℝ} (hc_out : 0 ≤ c_out)
    (hout_bd : ∀ (mGrid : Fin d → Fin K) (bSign : Fin d → Fin 2) (idx : TaylorIdx d q),
      |(∏ j : Fin d, psiCoef K (mGrid j) (bSign j)) *
        taylorCoeff m (subIdxCenter αbar mGrid) idx *
        (2 * αbar) ^ idx.1.val * (K : ℝ) ^ (d + idx.1.val)| ≤ c_out * (K : ℝ) ^ (q + d))
    (pIdx : SubIdx d K q) :
    let B_n : ℝ := max 1 (max ((M : ℝ) * maxProdAtomOut M z₀ hM) |z₀|)
    (∀ i j, |le1SubWeight hL2 M z₀ hM αbar m inv0Of invOf pIdx (.inputW i j)| ≤
      αbar * (K : ℝ) * Real.log (K : ℝ)) ∧
    (∀ i, |le1SubWeight hL2 M z₀ hM αbar m inv0Of invOf pIdx (.inputB i)| ≤
      αbar * (K : ℝ) * Real.log (K : ℝ)) ∧
    (∀ l i k, |le1SubWeight hL2 M z₀ hM αbar m inv0Of invOf pIdx (.hiddenW l i k)| ≤ B_n) ∧
    (∀ l i, |le1SubWeight hL2 M z₀ hM αbar m inv0Of invOf pIdx (.hiddenB l i)| ≤ B_n) ∧
    (∀ k, |le1SubWeight hL2 M z₀ hM αbar m inv0Of invOf pIdx (.outputW k)| ≤
      c_out * maxProdAtomOut M z₀ hM * (K : ℝ) ^ (q + d)) := by
  dsimp only; rcases pIdx with ⟨mGrid, bSign, idx⟩
  have hk : idx.1.val ≤ q := Nat.lt_succ_iff.mp idx.1.isLt
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hlog1 : 1 ≤ Real.log (K : ℝ) := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans
      (by linarith [show (3 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK])))
  have hK_le : (K : ℝ) ≤ αbar * (K : ℝ) * Real.log (K : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hlog1 (by positivity : 0 ≤ αbar * (K : ℝ))]
  have hKlog_le : (K : ℝ) * Real.log (K : ℝ) ≤ αbar * (K : ℝ) * Real.log (K : ℝ) := by
    have : 0 ≤ (K : ℝ) * Real.log (K : ℝ) := by positivity
    nlinarith
  have hBn0 : 0 ≤ max 1 (max ((M : ℝ) * maxProdAtomOut M z₀ hM) |z₀|) := by positivity
  have h0in : 0 ≤ αbar * (K : ℝ) * Real.log (K : ℝ) := by positivity
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun lIdx i kIdx ↦ ?_, fun lIdx i ↦ ?_, fun kIdx ↦ ?_⟩
  · dsimp [le1SubWeight, le1ConstructiveNet]
    cases inv0Of idx.1.val hk i with
    | none => simpa using h0in
    | some a0 =>
      rcases a0 with j0 | ⟨rIdx, a⟩ <;> dsimp only <;> split_ifs
      · exact (abs_psiSlope_le K (by positivity) _ _).trans hKlog_le
      · simpa using h0in
      · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * αbar * (K : ℝ)))]
        have hinv1 : 1 / (2 * αbar * (K : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
        exact ((mul_le_mul (abs_prodAtomIn_le M 1 a 0) hinv1 (by positivity)
          (Nat.cast_nonneg _)).trans_eq (mul_one _)).trans
          ((by linarith [abs_nonneg z₀] : (M : ℝ) ≤ (K : ℝ)).trans hK_le)
      · simpa using h0in
  · dsimp [le1SubWeight, le1ConstructiveNet]
    cases inv0Of idx.1.val hk i with
    | none => simpa using h0in
    | some a0 =>
      rcases a0 with j0 | ⟨rIdx, a⟩ <;> dsimp only
      · exact (abs_psiBias_le (by positivity) (by omega) (by positivity) _ _).trans_eq (by ring)
      · refine ((abs_add_le _ _).trans (add_le_add le_rfl ?_)).trans (hMK.trans hK_le)
        rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * αbar * (K : ℝ))]
        have hcm_r : |subIdxCenter αbar mGrid (idx.2 rIdx)| ≤ αbar :=
          abs_le.mpr (subIdxCenter_mem_closedCube (by omega) (by positivity) mGrid (idx.2 rIdx))
        have hdiv1 : |subIdxCenter αbar mGrid (idx.2 rIdx)| / (2 * αbar * (K : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        exact (mul_le_mul (abs_prodAtomIn_le M 1 a 0) hdiv1 (by positivity)
          (Nat.cast_nonneg _)).trans_eq (mul_one _)
  · dsimp [le1SubWeight, le1ConstructiveNet]
    have h1K : 1 / (K : ℝ) ≤ maxProdAtomOut M z₀ hM :=
      ((div_le_one hK0).mpr hK1).trans (one_le_maxProdAtomOut M z₀ hM)
    split_ifs with hl0
    · cases invOf idx.1.val hk ⟨0, by omega⟩ i with
      | none => simp [hBn0]
      | some p =>
        rcases p with ⟨jp, ap⟩; cases inv0Of idx.1.val hk kIdx with
        | none => simp [hBn0]
        | some a0 =>
          rcases a0 with j0 | ⟨rIdx, b1⟩ <;> dsimp only <;> split_ifs
          · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (K : ℝ))]
            exact (mul_le_mul (abs_prodAtomIn_le M _ ap _) h1K (by positivity)
              (Nat.cast_nonneg _)).trans ((le_max_left _ _).trans (le_max_right _ _))
          · simp [hBn0]
          · rw [abs_mul]
            exact (mul_le_mul (abs_prodAtomIn_le M _ ap _) (abs_prodAtomOut_le M z₀ hM le_rfl
              (by omega) b1) (abs_nonneg _) (Nat.cast_nonneg _)).trans
              ((le_max_left _ _).trans (le_max_right _ _))
          · simp [hBn0]
    · cases invOf idx.1.val hk ⟨lIdx.val, by omega⟩ i with
      | none => simp [hBn0]
      | some p =>
        rcases p with ⟨jp, ap⟩; cases invOf idx.1.val hk ⟨lIdx.val - 1, by omega⟩ kIdx with
        | none => simp [hBn0]
        | some p' =>
          rcases p' with ⟨jp', bp'⟩; dsimp only; split_ifs
          · rw [abs_mul]
            exact (mul_le_mul (abs_prodAtomIn_le M _ ap _) (abs_prodAtomOut_le M z₀ hM
              (stageArity_bounds jp').1 (stageArity_bounds jp').2 bp') (abs_nonneg _)
              (Nat.cast_nonneg _)).trans ((le_max_left _ _).trans (le_max_right _ _))
          · simp [hBn0]
  · dsimp [le1SubWeight, le1ConstructiveNet]
    cases invOf idx.1.val hk ⟨lIdx.val, by omega⟩ i with
    | none => simp [hBn0] | some _ => exact (le_max_right _ _).trans (le_max_right _ _)
  · dsimp [le1SubWeight, le1ConstructiveNet]
    have h1_out : (0 : ℝ) ≤ maxProdAtomOut M z₀ hM :=
      zero_le_one.trans (one_le_maxProdAtomOut M z₀ hM)
    cases invOf idx.1.val hk ⟨L - 2, by omega⟩ kIdx with
    | none => simpa using show 0 ≤ c_out * maxProdAtomOut M z₀ hM * (K : ℝ) ^ (q + d) by positivity
    | some p =>
      rcases p with ⟨jp, ap⟩; dsimp only; rw [abs_mul]
      exact (mul_le_mul (hout_bd mGrid bSign idx)
        (abs_prodAtomOut_le M z₀ hM (stageArity_bounds jp).1 (stageArity_bounds jp).2 ap)
        (abs_nonneg _) (mul_nonneg hc_out (pow_nonneg hK0.le _))).trans_eq (by ring)

private lemma le1SubWeight_err {d L r K q M : ℕ} (hd : 1 ≤ d) (hL2 : 2 ≤ L)
    (hL_clog : Nat.clog 2 (q + d) ≤ L) (hM2 : 2 ≤ M)
    {p z₀ Cerr_pg αbar c_out : ℝ} (hα : 1 ≤ αbar) (hCerr_pg : 0 ≤ Cerr_pg)
    (hc_out : 0 ≤ c_out) (hM_deg : p + (q : ℝ) + 2 * (d : ℝ) ≤ ((2 * M : ℕ) : ℝ) + 1)
    (hK8 : 8 ≤ K)
    (hCpg_K : ((10 : ℝ) ^ (L - 1) - 1) / 9 * (Cerr_pg * 8 ^ (2 * M + 1)) +
      10 ^ (L - 1) * Cerr_pg ≤ (K : ℝ))
    (hpg : ∀ {k : ℕ}, 1 ≤ k → k ≤ 4 → ∀ y : Fin k → ℝ, (∑ i : Fin k, |y i|) ≤ 1 →
      |prodGadget M z₀ hM2 k y - ∏ i : Fin k, y i| ≤
        Cerr_pg * (∑ i : Fin k, |y i|) ^ (2 * M + 1))
    (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (hout_bd : ∀ (mGrid : Fin d → Fin K) (bSign : Fin d → Fin 2) (idx : TaylorIdx d q),
      |(∏ j : Fin d, psiCoef K (mGrid j) (bSign j)) *
        taylorCoeff m (subIdxCenter αbar mGrid) idx *
        (2 * αbar) ^ idx.1.val * (K : ℝ) ^ (d + idx.1.val)| ≤ c_out * (K : ℝ) ^ (q + d))
    (emb0Of : ∀ k ≤ q, Layer0Atom d k M → Fin r)
    (inv0Of : ∀ k ≤ q, Fin r → Option (Layer0Atom d k M))
    (hemb0 : ∀ k hk, Function.Injective (emb0Of k hk))
    (hinv0 : ∀ k hk a, inv0Of k hk (emb0Of k hk a) = some a)
    (hinv0_some : ∀ k hk i' a, inv0Of k hk i' = some a → emb0Of k hk a = i')
    (embOf : ∀ (k : ℕ) (_ : k ≤ q) (l : Fin (L - 1)), BinAtom M (d + k) l.val → Fin r)
    (invOf : ∀ (k : ℕ) (_ : k ≤ q) (l : Fin (L - 1)), Fin r → Option (BinAtom M (d + k) l.val))
    (hemb : ∀ k hk l, Function.Injective (embOf k hk l))
    (hinv : ∀ k hk l a, invOf k hk l (embOf k hk l a) = some a)
    (hinv_some : ∀ k hk l i' a, invOf k hk l i' = some a → embOf k hk l a = i')
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ halfOpenCube d αbar) (pIdx : SubIdx d K q) :
    let C_pg_tot : ℝ := ((10 : ℝ) ^ (L - 1) - 1) / 9 * (Cerr_pg * 8 ^ (2 * M + 1)) +
      10 ^ (L - 1) * Cerr_pg
    |evalNet (le1SubWeight hL2 M z₀ hM2 αbar m inv0Of invOf pIdx) x -
      subIdxTarget αbar m pIdx x| ≤ c_out * max 0 C_pg_tot / ((K : ℝ) ^ d * (K : ℝ) ^ p) := by
  dsimp only; rcases pIdx with ⟨mGrid, bSign, idx⟩
  set k := idx.1.val
  have hk : k ≤ q := Nat.lt_succ_iff.mp idx.1.isLt
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hNL : d + k ≤ 2 ^ L := le_trans (by omega : d + k ≤ q + d)
    ((Nat.clog_le_iff_le_pow one_lt_two).mp hL_clog)
  let outSc := (∏ j : Fin d, psiCoef K (mGrid j) (bSign j)) *
    taylorCoeff m (subIdxCenter αbar mGrid) idx * (2 * αbar) ^ k * (K : ℝ) ^ (d + k)
  let u₀ : Fin (d + k) → ℝ := fun i ↦
    if h : i.val < d then
      Real.sigmoid (psiSlope K ((K : ℝ) * Real.log (K : ℝ)) (mGrid ⟨i.val, h⟩)
        (bSign ⟨i.val, h⟩) * x ⟨i.val, h⟩ +
        psiBias αbar K ((K : ℝ) * Real.log (K : ℝ)) (mGrid ⟨i.val, h⟩)
          (bSign ⟨i.val, h⟩)) / (K : ℝ)
    else prodGadget M z₀ hM2 1 fun _ ↦
      (x (idx.2 ⟨i.val - d, by omega⟩) - subIdxCenter αbar mGrid (idx.2 ⟨i.val - d, by omega⟩)) /
        (2 * αbar * (K : ℝ))
  let v₀ : Fin (d + k) → ℝ := fun i ↦
    if h : i.val < d then
      Real.sigmoid (psiSlope K ((K : ℝ) * Real.log (K : ℝ)) (mGrid ⟨i.val, h⟩)
        (bSign ⟨i.val, h⟩) * x ⟨i.val, h⟩ +
        psiBias αbar K ((K : ℝ) * Real.log (K : ℝ)) (mGrid ⟨i.val, h⟩)
          (bSign ⟨i.val, h⟩)) / (K : ℝ)
    else (x (idx.2 ⟨i.val - d, by omega⟩) - subIdxCenter αbar mGrid (idx.2 ⟨i.val - d, by omega⟩)) /
      (2 * αbar * (K : ℝ))
  have hev_net := evalLayerNet_le1ConstructiveNet hL2 M z₀ hM2 K αbar mGrid bSign idx.2
    (subIdxCenter αbar mGrid) (emb0Of k hk) (inv0Of k hk) (hemb0 k hk) (hinv0 k hk)
    (hinv0_some k hk) (embOf k hk) (invOf k hk) (hemb k hk) (hinv k hk) (hinv_some k hk) outSc x
  have hw_top := stageWidth_top (by omega : 1 ≤ d + k) hL2 hNL
  let jTop : Fin (stageWidth (d + k) (L - 1)) := ⟨0, by omega⟩
  have hev_single : evalNet (le1SubWeight hL2 M z₀ hM2 αbar m inv0Of invOf ⟨mGrid, bSign, idx⟩) x =
      outSc * stageStageApprox M z₀ hM2 (d + k) u₀ (L - 1) jTop := by
    rw [show le1SubWeight hL2 M z₀ hM2 αbar m inv0Of invOf ⟨mGrid, bSign, idx⟩ =
      le1ConstructiveNet hL2 M z₀ hM2 K αbar mGrid bSign idx.2 (subIdxCenter αbar mGrid)
        (inv0Of k hk) (invOf k hk) outSc from rfl, hev_net]
    congr 1
    exact Finset.sum_eq_single jTop
      (fun j _ hne ↦ False.elim (hne (Fin.ext (by have := j.isLt; dsimp [jTop]; omega)))) (by simp)
  have hexact_prod : outSc * stageStageExact (d + k) v₀ (L - 1) jTop =
      subIdxTarget αbar m ⟨mGrid, bSign, idx⟩ x := by
    dsimp [jTop, subIdxTarget]
    rw [stageStageExact_top (by omega : 1 ≤ d + k) hL2 hNL v₀, Fin.prod_univ_add]
    have hp1 : (∏ i : Fin d, v₀ (Fin.castAdd k i)) =
        (∏ j : Fin d, Real.sigmoid (psiSlope K ((K : ℝ) * Real.log (K : ℝ)) (mGrid j)
          (bSign j) * x j + psiBias αbar K ((K : ℝ) * Real.log (K : ℝ)) (mGrid j)
          (bSign j))) / (K : ℝ) ^ d := by simp [v₀, Finset.prod_div_distrib]
    have hp2 : (∏ i : Fin k, v₀ (Fin.natAdd d i)) =
        (∏ rIdx : Fin k, (x (idx.2 rIdx) - subIdxCenter αbar mGrid (idx.2 rIdx))) /
          ((2 * αbar) ^ k * (K : ℝ) ^ k) := by
      have hidx : ∀ i : Fin k, v₀ (Fin.natAdd d i) =
          (x (idx.2 i) - subIdxCenter αbar mGrid (idx.2 i)) / (2 * αbar * (K : ℝ)) := fun i ↦ by
        dsimp [v₀]; split_ifs with h <;> [omega; simp]
      simp_rw [hidx, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin, mul_pow]
    rw [hp1, hp2]; dsimp [outSc]; rw [Finset.prod_mul_distrib, pow_add]
    field_simp [pow_ne_zero d hK0.ne', pow_ne_zero k hK0.ne',
      pow_ne_zero k (by positivity : 2 * αbar ≠ 0)]
    ring
  have hv0_bd : ∀ i : Fin (d + k), |v₀ i| ≤ 1 / (K : ℝ) := fun i ↦ by
    dsimp [v₀]; split_ifs with h
    · rw [abs_div, abs_of_nonneg hK0.le, abs_of_nonneg (Real.sigmoid_nonneg _)]
      exact div_le_div_of_nonneg_right (Real.sigmoid_le_one _) hK0.le
    · rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * αbar * (K : ℝ))]
      let dIdx := idx.2 ⟨i.val - d, by omega⟩
      have h1 := abs_le.mpr (halfOpenCube_subset_closedCube d αbar hx dIdx)
      have h2 := abs_le.mpr (subIdxCenter_mem_closedCube (by omega) (by positivity) mGrid dIdx)
      have hxd : |x dIdx - subIdxCenter αbar mGrid dIdx| ≤ 2 * αbar :=
        (abs_sub _ _).trans (by linarith)
      rw [div_le_div_iff₀ (by positivity) hK0]; nlinarith
  let δ₀ : ℝ := Cerr_pg * (1 / (K : ℝ)) ^ (2 * M + 1)
  have huv0_bd : ∀ i : Fin (d + k), |u₀ i - v₀ i| ≤ δ₀ := fun i ↦ by
    dsimp [u₀, v₀]; split_ifs with h
    · rw [sub_self, abs_zero]; dsimp [δ₀]; positivity
    · set y : ℝ := (x (idx.2 ⟨i.val - d, by omega⟩) -
        subIdxCenter αbar mGrid (idx.2 ⟨i.val - d, by omega⟩)) / (2 * αbar * (K : ℝ))
      have hy1 : |y| ≤ 1 / (K : ℝ) := by
        have hv := hv0_bd i; dsimp [v₀] at hv; simp only [h, ↓reduceDIte] at hv; exact hv
      have hpg1 := hpg le_rfl (by omega) (fun _ : Fin 1 ↦ y)
        (by rw [Fin.sum_univ_one]; exact hy1.trans ((div_le_one hK0).mpr hK1))
      simp only [Fin.prod_univ_one, Fin.sum_univ_one] at hpg1
      exact hpg1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy1 _) hCerr_pg)
  let C_pg_tot : ℝ := ((10 : ℝ) ^ (L - 1) - 1) / 9 * (Cerr_pg * 8 ^ (2 * M + 1)) +
    10 ^ (L - 1) * Cerr_pg
  have hst_simp : ((10 : ℝ) ^ (L - 1) - 1) / 9 * (Cerr_pg * (8 * (1 / (K : ℝ))) ^ (2 * M + 1)) +
      10 ^ (L - 1) * δ₀ = C_pg_tot / (K : ℝ) ^ (2 * M + 1) := by
    dsimp [C_pg_tot, δ₀]; rw [mul_pow, one_div_pow]; ring
  have h10δ : ((10 : ℝ) ^ (L - 1) - 1) / 9 * (Cerr_pg * (8 * (1 / (K : ℝ))) ^ (2 * M + 1)) +
      10 ^ (L - 1) * δ₀ ≤ 1 / (K : ℝ) := by
    rw [hst_simp, div_le_div_iff₀ (pow_pos hK0 _) hK0]
    have hK_pow : (K : ℝ) * (K : ℝ) ≤ (K : ℝ) ^ (2 * M + 1) := by
      rw [← sq]; exact pow_le_pow_right₀ hK1 (by omega)
    nlinarith [show C_pg_tot ≤ (K : ℝ) from hCpg_K, show 0 ≤ C_pg_tot by
      have h10 : (1 : ℝ) ≤ 10 ^ (L - 1) := one_le_pow₀ (by norm_num); dsimp [C_pg_tot]; positivity]
  have hst := (stageStageApprox_err hM2 hCerr_pg (by positivity)
    ((div_le_div_iff₀ hK0 (by norm_num)).mpr (by linarith [show (8 : ℝ) ≤ K by exact_mod_cast hK8]))
    hpg (by positivity) hv0_bd huv0_bd (L - 1) h10δ jTop).2
  rw [hev_single, ← hexact_prod, ← mul_sub, abs_mul]
  refine (mul_le_mul (hout_bd mGrid bSign idx) (hst.trans_eq hst_simp) (abs_nonneg _)
    (mul_nonneg hc_out (pow_nonneg hK0.le _))).trans ?_
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_max_right 0 C_pg_tot)
    (by positivity)) (mul_nonneg hc_out (pow_nonneg hK0.le _))).trans ?_
  have hexp_K : (K : ℝ) ^ (q + 2 * d) * (K : ℝ) ^ p ≤ (K : ℝ) ^ (2 * M + 1) := by
    rw [← Real.rpow_natCast (K : ℝ) (q + 2 * d), ← Real.rpow_add hK0,
      ← Real.rpow_natCast (K : ℝ) (2 * M + 1)]
    exact Real.rpow_le_rpow_of_exponent_le hK1 (by push_cast at hM_deg ⊢; linarith)
  rw [mul_div_assoc',
    div_le_div_iff₀ (pow_pos hK0 _) (mul_pos (pow_pos hK0 d) (Real.rpow_pos_of_pos hK0 p))]
  calc c_out * (K : ℝ) ^ (q + d) * max 0 C_pg_tot * ((K : ℝ) ^ d * (K : ℝ) ^ p)
      = c_out * max 0 C_pg_tot * ((K : ℝ) ^ (q + 2 * d) * (K : ℝ) ^ p) := by
          rw [show q + 2 * d = (q + d) + d by omega, pow_add]; ring
    _ ≤ c_out * max 0 C_pg_tot * (K : ℝ) ^ (2 * M + 1) :=
          mul_le_mul_of_nonneg_left hexp_K (mul_nonneg hc_out (le_max_left _ _))

private lemma le1ConstructiveNet_layer0_sparse {d L r k : ℕ} (hL2 : 2 ≤ L)
    (M : ℕ) (z₀ : ℝ) (hM : 2 ≤ M) (K : ℕ) (αbar : ℝ)
    (m : Fin d → Fin K) (b : Fin d → Fin 2) (α : Fin k → Fin d) (c_m : EuclideanSpace ℝ (Fin d))
    (emb0 : Layer0Atom d k M → Fin r) (inv0 : Fin r → Option (Layer0Atom d k M))
    (hinv0_some : ∀ i' a, inv0 i' = some a → emb0 a = i')
    (inv : ∀ l : Fin (L - 1), Fin r → Option (BinAtom M (d + k) l.val))
    (outScale : ℝ) (lIdx : Fin (L - 1)) (i : Fin r) (hl0 : lIdx.val = 0) :
    ∃ S : Finset (Fin r), S.card ≤ 8 * M ∧ ∀ i' : Fin r, i' ∉ S →
      le1ConstructiveNet hL2 M z₀ hM K αbar m b α c_m inv0 inv outScale (.hiddenW lIdx i i') =
        0 := by
  classical
  cases hinv : inv ⟨0, by omega⟩ i with
  | none => exact ⟨∅, by simp, fun i' _ ↦ by simp [le1ConstructiveNet, hl0, hinv]⟩
  | some p =>
    rcases p with ⟨j, a⟩
    let f : Fin (stageArity (d + k) 0 j.val) × ProdAtomIdx M 1 → Fin r := fun ⟨c, b1⟩ ↦
      if h : stageChild 0 j.val c.val < d then emb0 (Sum.inl ⟨stageChild 0 j.val c.val, h⟩)
      else emb0 (Sum.inr ⟨⟨stageChild 0 j.val c.val - d, by
        have := stageChild_lt j.isLt c.isLt; dsimp [stageWidth] at this; omega⟩, b1⟩)
    refine ⟨Finset.univ.image f, ?_, fun i' hi' ↦ ?_⟩
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, card_prodAtomIdx]
      simp only [Nat.sub_self, pow_zero, one_mul]
      exact (Nat.mul_le_mul_right _ (stageArity_bounds j).2).trans_eq (by ring)
    · dsimp only [le1ConstructiveNet]; simp only [hl0, ↓reduceDIte, hinv]
      cases h0 : inv0 i' with
      | none => rfl
      | some a0 =>
        rcases a0 with j0 | ⟨rIdx, b1⟩ <;> dsimp only <;> split_ifs with hc
        · exfalso; refine hi' (Finset.mem_image.mpr
            ⟨(Classical.choose hc, (fun _ ↦ false, ⟨0, by omega⟩, false)), Finset.mem_univ _, ?_⟩)
          have hspec := Classical.choose_spec hc
          have hlt : stageChild 0 j.val (Classical.choose hc).val < d := by
            rw [hspec]; exact j0.isLt
          dsimp only [f]; simp only [hlt, ↓reduceDIte]
          rw [show (⟨stageChild 0 j.val (Classical.choose hc).val, hlt⟩ : Fin d) = j0 from
            Fin.ext hspec]
          exact hinv0_some i' (Sum.inl j0) h0
        · rfl
        · exfalso
          refine hi' (Finset.mem_image.mpr ⟨(Classical.choose hc, b1), Finset.mem_univ _, ?_⟩)
          have hspec := Classical.choose_spec hc
          have hge : ¬ stageChild 0 j.val (Classical.choose hc).val < d := by omega
          dsimp only [f]; simp only [hge, ↓reduceDIte]
          rw [show (⟨stageChild 0 j.val (Classical.choose hc).val - d, _⟩ : Fin k) = rIdx from
            Fin.ext (by dsimp; omega)]
          exact hinv0_some i' (Sum.inr ⟨rIdx, b1⟩) h0
        · rfl

private theorem le1_sigmoid_subnetwork_approx_raw {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 0 < p) :
    ∃ B_n : ℝ, 1 ≤ B_n ∧
      ∀ {L r : ℕ} {C αbar : ℝ}, 0 < C → 1 ≤ αbar → 1 ≤ L →
        Nat.clog 2 (smoothOrder p + d) ≤ L → (2 ≤ smoothOrder p + d → 2 ≤ L) →
        4 * (p + (d : ℝ)) * ((smoothOrder p + d : ℕ) : ℝ) ≤ (r : ℝ) →
        ∀ {m : EuclideanSpace ℝ (Fin d) → ℝ}, IsPSmooth p C m →
          ∃ (C_sub : ℕ) (c_out c_err : ℝ) (K₀ : ℕ),
            1 ≤ C_sub ∧ 0 < c_out ∧ 0 < c_err ∧ 2 ≤ K₀ ∧
            ∀ K : ℕ, K₀ ≤ K →
              ∃ (M_sub : ℕ) (wSub : Fin M_sub → WeightVec d L r),
                M_sub ≤ C_sub * K ^ d ∧
                (∀ s i j, |wSub s (.inputW i j)| ≤ αbar * (K : ℝ) * Real.log (K : ℝ)) ∧
                (∀ s i, |wSub s (.inputB i)| ≤ αbar * (K : ℝ) * Real.log (K : ℝ)) ∧
                (∀ s l i k, |wSub s (.hiddenW l i k)| ≤ B_n) ∧
                (∀ s l i, |wSub s (.hiddenB l i)| ≤ B_n) ∧
                (∀ s k, |wSub s (.outputW k)| ≤ c_out * (K : ℝ) ^ (smoothOrder p + d)) ∧
                (∀ (s : Fin M_sub) (l : Fin (L - 1)) (i : Fin r), l.val = 0 →
                  ∃ S : Finset (Fin r), S.card ≤ 8 * max 2 (smoothOrder p + d) ∧
                    ∀ k : Fin r, k ∉ S → wSub s (.hiddenW l i k) = 0) ∧
                ∀ x ∈ halfOpenCube d αbar,
                  |m x - ∑ s : Fin M_sub, evalNet (wSub s) x| ≤ c_err / (K : ℝ) ^ p := by
  classical
  set q := smoothOrder p
  have hqp : (q : ℝ) ≤ p := by linarith [smoothOrder_add_smoothFrac p, smoothFrac_pos hp]
  let M : ℕ := max 2 (q + d)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_deg : p + (q : ℝ) + 2 * (d : ℝ) ≤ ((2 * M : ℕ) : ℝ) + 1 := by
    have hs1 := smoothFrac_le_one hp; have hps := (smoothOrder_add_smoothFrac p).symm
    have hqd_r : ((q + d : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    push_cast at hqd_r ⊢; linarith
  obtain ⟨z₀, Cerr_pg, hCerr_pg, hpg⟩ := prodGadget_approx_bound M hM2
  let B_n : ℝ := max 1 (max ((M : ℝ) * maxProdAtomOut M z₀ hM2) |z₀|)
  refine ⟨B_n, le_max_left _ _, fun {L r} {C αbar} hC hα hL hL_clog hL2 hr {m} hm ↦ ?_⟩
  obtain ⟨B_tay, hBtay0, hBtay⟩ := taylorCoeff_bound_on_closedCube p C αbar hm
  obtain ⟨C_pt, hCpt, hpt_bd⟩ := le1_partition_taylor_bound hd hp hC hα hm
  let C_sub : ℕ := 2 ^ d * Fintype.card (TaylorIdx d q)
  have hCsub1 : 1 ≤ C_sub := Nat.mul_pos Nat.one_le_two_pow
    (Fintype.card_pos_iff.mpr ⟨⟨⟨0, Nat.succ_pos q⟩, Fin.elim0⟩⟩)
  let c_out0 : ℝ := max 1 (B_tay * (2 * αbar) ^ q)
  let c_out : ℝ := c_out0 * maxProdAtomOut M z₀ hM2
  let C_pg_tot : ℝ := ((10 : ℝ) ^ (L - 1) - 1) / 9 * (Cerr_pg * 8 ^ (2 * M + 1)) +
    10 ^ (L - 1) * Cerr_pg
  let c_err : ℝ := C_pt + (C_sub : ℝ) * c_out0 * max 0 C_pg_tot
  let K₀ : ℕ := max 8 (max (Nat.ceil (|z₀| + (M : ℝ)) + 3) (Nat.ceil C_pg_tot + 3))
  have hc_out_pos : 0 < c_out := mul_pos (by positivity)
    (lt_of_lt_of_le zero_lt_one (one_le_maxProdAtomOut M z₀ hM2))
  have hc_err_pos : 0 < c_err := by
    have : 0 ≤ (C_sub : ℝ) * c_out0 * max 0 C_pg_tot := by positivity
    dsimp [c_err]; linarith
  refine ⟨C_sub, c_out, c_err, K₀, hCsub1, hc_out_pos, hc_err_pos, by omega, fun K hK ↦ ?_⟩
  have hK8 : 8 ≤ K := le_trans (le_max_left _ _) hK
  have hK0 : (0 : ℝ) < K := by positivity
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hlog0 : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg hK1
  have hM_le_K : |z₀| + (M : ℝ) ≤ (K : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (le_trans (by omega) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK)))
  have hCpg_K : C_pg_tot ≤ (K : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (le_trans (by omega) ((le_trans (le_max_right _ _) (le_max_right _ _)).trans hK)))
  have hKlog_le : (K : ℝ) * Real.log (K : ℝ) ≤ αbar * (K : ℝ) * Real.log (K : ℝ) := by
    have : 0 ≤ (K : ℝ) * Real.log (K : ℝ) := by positivity
    nlinarith
  let M_sub : ℕ := Fintype.card (SubIdx d K q)
  have hMsub_eq : M_sub = C_sub * K ^ d := by
    dsimp [M_sub, SubIdx, C_sub]; simp [Fintype.card_prod]; ring
  have hout_bd : ∀ (mGrid : Fin d → Fin K) (bSign : Fin d → Fin 2) (idx : TaylorIdx d q),
      |(∏ j : Fin d, psiCoef K (mGrid j) (bSign j)) *
        taylorCoeff m (subIdxCenter αbar mGrid) idx *
        (2 * αbar) ^ idx.1.val * (K : ℝ) ^ (d + idx.1.val)| ≤ c_out0 * (K : ℝ) ^ (q + d) := by
    intro mGrid bSign idx; have hk_le : idx.1.val ≤ q := Nat.lt_succ_iff.mp idx.1.isLt
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (by positivity : 0 ≤ 2 * αbar) _),
      abs_of_nonneg (pow_nonneg hK0.le _)]
    have hp1 : |∏ j : Fin d, psiCoef K (mGrid j) (bSign j)| ≤ 1 :=
      (fin_prod_abs_le_pow _ zero_le_one fun j ↦ abs_psiCoef_le K (mGrid j) (bSign j)).trans_eq
        (one_pow d)
    have hp2 := hBtay _ (subIdxCenter_mem_closedCube (by omega) (by positivity) mGrid) idx
    have hp3 : (2 * αbar) ^ idx.1.val ≤ (2 * αbar) ^ q := pow_le_pow_right₀ (by linarith) hk_le
    have hp4 : (K : ℝ) ^ (d + idx.1.val) ≤ (K : ℝ) ^ (q + d) := pow_le_pow_right₀ hK1 (by omega)
    calc _ ≤ 1 * B_tay * (2 * αbar) ^ q * (K : ℝ) ^ (q + d) :=
          mul_le_mul (mul_le_mul (mul_le_mul hp1 hp2 (abs_nonneg _) zero_le_one) hp3
            (by positivity) (by positivity)) hp4 (by positivity) (by positivity)
      _ ≤ c_out0 * (K : ℝ) ^ (q + d) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hr1 : 1 ≤ r := (Nat.cast_le (α := ℝ)).mp ((show ((1 : ℕ) : ℝ) ≤
      4 * (p + (d : ℝ)) * ((q + d : ℕ) : ℝ) by
        have hd1 : (1 : ℝ) ≤ (q + d : ℕ) := by exact_mod_cast (by omega : 1 ≤ q + d)
        push_cast; nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]).trans hr)
  rcases (by omega : L = 1 ∨ 2 ≤ L) with rfl | hL2_ge
  · have hqd_lt : q + d < 2 := by by_contra hge; exact absurd (hL2 (by omega)) (by omega)
    have hq0 : q = 0 := by omega
    have hd1 : d = 1 := by omega
    let i0 : Fin r := ⟨0, hr1⟩
    let wRaw : SubIdx d K q → WeightVec d 1 r := fun ⟨mGrid, bSign, idx⟩ ↦
      WithLp.toLp 2 fun e ↦ match e with
        | .inputW i j =>
          if i = i0 then psiSlope K ((K : ℝ) * Real.log (K : ℝ)) (mGrid j) (bSign j) else 0
        | .inputB i => if i = i0 then psiBias αbar K ((K : ℝ) * Real.log (K : ℝ))
            (mGrid ⟨0, by omega⟩) (bSign ⟨0, by omega⟩) else 0
        | .hiddenW l _ _ => Fin.elim0 l
        | .hiddenB l _ => Fin.elim0 l
        | .outputW k => if k = i0 then (∏ j : Fin d, psiCoef K (mGrid j) (bSign j)) *
            taylorCoeff m (subIdxCenter αbar mGrid) idx else 0
    have h0in : 0 ≤ αbar * (K : ℝ) * Real.log (K : ℝ) := by positivity
    refine ⟨M_sub, fun s ↦ wRaw ((Fintype.equivFin (SubIdx d K q)).symm s), hMsub_eq.le,
      ?_, ?_, fun _ l ↦ Fin.elim0 l, fun _ l ↦ Fin.elim0 l, ?_, fun _ l ↦ Fin.elim0 l, ?_⟩
    · intro s i j; dsimp only; rcases (Fintype.equivFin (SubIdx d K q)).symm s with ⟨mGrid, bSign,
      idx⟩
      dsimp [wRaw]; split_ifs
      · exact (abs_psiSlope_le K (by positivity) _ _).trans hKlog_le
      · simpa using h0in
    · intro s i; dsimp only; rcases (Fintype.equivFin (SubIdx d K q)).symm s with ⟨mGrid, bSign,
      idx⟩
      dsimp [wRaw]; split_ifs
      · exact (abs_psiBias_le (by positivity) (by omega) (by positivity) _ _).trans_eq (by ring)
      · simpa using h0in
    · intro s k; dsimp only; rcases (Fintype.equivFin (SubIdx d K q)).symm s with ⟨mGrid, bSign,
      idx⟩
      dsimp [wRaw]; split_ifs
      · have h0 := hout_bd mGrid bSign idx
        have hk0 : idx.1.val = 0 := by have := idx.1.isLt; omega
        rw [hk0, pow_zero, mul_one, add_zero] at h0
        have h1 : |(∏ j : Fin d, psiCoef K (mGrid j) (bSign j)) *
            taylorCoeff m (subIdxCenter αbar mGrid) idx| ≤ c_out0 * (K : ℝ) ^ (q + d) :=
          (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hK1)).trans
            (by rwa [← abs_of_nonneg (pow_nonneg hK0.le d), ← abs_mul])
        exact h1.trans (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) (one_le_maxProdAtomOut M z₀ hM2)) (by positivity))
      · simpa using show 0 ≤ c_out * (K : ℝ) ^ (q + d) by positivity
    · intro x hx
      have hev : ∀ pIdx : SubIdx d K q, evalNet (wRaw pIdx) x = subIdxTarget αbar m pIdx x := by
        intro ⟨mGrid, bSign, idx⟩; have hk0 : idx.1.val = 0 := by have := idx.1.isLt; omega
        rw [evalNet_eq_sum le_rfl, Finset.sum_eq_single i0
          (fun k _ hne ↦ by simp [wRaw, hne]) (by simp), evalLayerNet_zero]
        dsimp [wRaw, subIdxTarget]
        have hprod0 : ∏ rIdx : Fin idx.1.val,
            (x (idx.2 rIdx) - subIdxCenter αbar mGrid (idx.2 rIdx)) = 1 :=
          Finset.prod_eq_one fun rIdx _ ↦ False.elim (by have := rIdx.isLt; omega)
        rw [hprod0, mul_one]; subst hd1
        rw [Fin.sum_univ_one, Fin.prod_univ_one, Fin.prod_univ_one]
        simp_rw [show ∀ h : 0 < 1, (⟨0, h⟩ : Fin 1) = 0 from fun _ ↦ rfl]; ring
      rw [(Fintype.equivFin (SubIdx d K q)).symm.sum_comp (fun pIdx ↦ evalNet (wRaw pIdx) x)]
      simp_rw [hev]; rw [sum_subIdxTarget_eq]
      refine (hpt_bd K (by omega) x hx).trans ?_
      gcongr; linarith [show 0 ≤ (C_sub : ℝ) * c_out0 * max 0 C_pg_tot by positivity]
  · have hqdr_le_r : 4 * (q + d) * (q + d) ≤ r := Nat.cast_le.mp <|
      (show ((4 * (q + d) * (q + d) : ℕ) : ℝ) ≤ 4 * (p + (d : ℝ)) * ((q + d : ℕ) : ℝ) by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (q + d)]).trans hr
    have hq_cd_le_r : ∀ k ≤ q, Fintype.card (Layer0Atom d k M) ≤ r ∧
        ∀ l : Fin (L - 1), Fintype.card (BinAtom M (d + k) l.val) ≤ r := fun k hk ↦
      ⟨card_layer0Atom_le_four_mul d k M q r hd hk rfl hqdr_le_r,
       fun l ↦ card_binAtom_le_of_params d k M q r l.val hd hk rfl hqdr_le_r⟩
    let p0 := fun k hk ↦ finEmbedOfCardLe (hq_cd_le_r k hk).1
    let pB := fun k hk l ↦ finEmbedOfCardLe ((hq_cd_le_r k hk).2 l)
    let emb0Of := fun k hk ↦ (p0 k hk).val.1; let inv0Of := fun k hk ↦ (p0 k hk).val.2
    let embOf := fun k hk l ↦ (pB k hk l).val.1; let invOf := fun k hk l ↦ (pB k hk l).val.2
    have hbds := fun pIdx ↦ le1SubWeight_bounds hL2_ge M z₀ hM2 (by omega) hM_le_K hα m
      inv0Of invOf (by positivity) hout_bd pIdx
    refine ⟨M_sub, fun s ↦ le1SubWeight hL2_ge M z₀ hM2 αbar m inv0Of invOf
        ((Fintype.equivFin (SubIdx d K q)).symm s), hMsub_eq.le,
      fun s ↦ (hbds _).1, fun s ↦ (hbds _).2.1, fun s ↦ (hbds _).2.2.1,
      fun s ↦ (hbds _).2.2.2.1, fun s ↦ (hbds _).2.2.2.2, fun s l i hl0 ↦ ?_, fun x hx ↦ ?_⟩
    · let pIdx := (Fintype.equivFin (SubIdx d K q)).symm s
      have hk := Nat.lt_succ_iff.mp pIdx.2.2.1.isLt
      exact le1ConstructiveNet_layer0_sparse hL2_ge M z₀ hM2 K αbar pIdx.1 pIdx.2.1 pIdx.2.2.2
        (subIdxCenter αbar pIdx.1) (emb0Of _ hk) (inv0Of _ hk) (p0 _ hk).prop.2.2
        (invOf _ hk) _ l i hl0
    · let wSubP := le1SubWeight (K := K) hL2_ge M z₀ hM2 αbar m inv0Of invOf
      rw [(Fintype.equivFin (SubIdx d K q)).symm.sum_comp (fun pIdx ↦ evalNet (wSubP pIdx) x)]
      have htri : |m x - ∑ pIdx : SubIdx d K q, evalNet (wSubP pIdx) x| ≤
          |m x - ∑ mGrid : Fin d → Fin K,
            (∏ j : Fin d, psi1D αbar K ((K : ℝ) * Real.log (K : ℝ)) (mGrid j) (x j)) *
            taylorPoly (q := q) m (subIdxCenter αbar mGrid) x| +
          |∑ pIdx : SubIdx d K q, evalNet (wSubP pIdx) x -
            ∑ pIdx : SubIdx d K q, subIdxTarget αbar m pIdx x| := by
        rw [← sum_subIdxTarget_eq, abs_sub_comm (∑ pIdx : SubIdx d K q, evalNet (wSubP pIdx) x)]
        exact abs_sub_le _ _ _
      have hsum_err : |∑ pIdx : SubIdx d K q, evalNet (wSubP pIdx) x -
          ∑ pIdx : SubIdx d K q, subIdxTarget αbar m pIdx x| ≤
          ((C_sub : ℝ) * c_out0 * max 0 C_pg_tot) / (K : ℝ) ^ p := by
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun pIdx _ ↦
          le1SubWeight_err hd hL2_ge hL_clog hM2 hα hCerr_pg (by positivity) hM_deg hK8 hCpg_K hpg
            m hout_bd emb0Of inv0Of (fun k hk ↦ (p0 k hk).prop.1) (fun k hk ↦ (p0 k hk).prop.2.1)
            (fun k hk ↦ (p0 k hk).prop.2.2) embOf invOf (fun k hk l ↦ (pB k hk l).prop.1)
            (fun k hk l ↦ (pB k hk l).prop.2.1) (fun k hk l ↦ (pB k hk l).prop.2.2) hx pIdx).trans
          ?_)
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          show Fintype.card (SubIdx d K q) =
            C_sub * K ^ d from hMsub_eq, Nat.cast_mul, Nat.cast_pow]
        refine le_of_eq ?_; field_simp [pow_ne_zero d hK0.ne']; dsimp [C_pg_tot]; congr 2; ring
      exact htri.trans ((add_le_add (hpt_bd K (by omega) x hx) hsum_err).trans_eq
        (by dsimp [c_err]; ring))

/-- Constructive sigmoid subnetwork approximation (`le1`, Kohler 2026 Theorem 3) under standard
Lean axioms, with exact `K ^ d` subnetworks and layer-0 hidden in-degree sparsity bound
`≤ 8 * max 2 (smoothOrder p + d)`. -/
theorem le1_sigmoid_subnetwork_approx_sparse {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 0 < p) :
    ∃ B_n : ℝ, 1 ≤ B_n ∧
      ∀ {L r : ℕ} {C αbar : ℝ}, 0 < C → 1 ≤ αbar → 1 ≤ L →
        Nat.clog 2 (smoothOrder p + d) ≤ L →
        4 * (p + (d : ℝ)) * ((smoothOrder p + d : ℕ) : ℝ) ≤ (r : ℝ) →
        ∀ {m : EuclideanSpace ℝ (Fin d) → ℝ}, IsPSmooth p C m →
          ∃ (c_out c_err : ℝ) (K₀ : ℕ),
            0 < c_out ∧ 0 < c_err ∧ 2 ≤ K₀ ∧
            ∀ K : ℕ, K₀ ≤ K →
              ∃ wSub : Fin (K ^ d) → WeightVec d L r,
                (∀ s i j, |wSub s (.inputW i j)| ≤ αbar * (K : ℝ) * Real.log (K : ℝ)) ∧
                (∀ s i, |wSub s (.inputB i)| ≤ αbar * (K : ℝ) * Real.log (K : ℝ)) ∧
                (∀ s l i k, |wSub s (.hiddenW l i k)| ≤ B_n) ∧
                (∀ s l i, |wSub s (.hiddenB l i)| ≤ B_n) ∧
                (∀ s k, |wSub s (.outputW k)| ≤ c_out * (K : ℝ) ^ (smoothOrder p + d)) ∧
                (∀ (s : Fin (K ^ d)) (l : Fin (L - 1)) (i : Fin r), l.val = 0 →
                  ∃ S : Finset (Fin r), S.card ≤ 8 * max 2 (smoothOrder p + d) ∧
                    ∀ k : Fin r, k ∉ S → wSub s (.hiddenW l i k) = 0) ∧
                ∀ x ∈ halfOpenCube d αbar,
                  |m x - ∑ s : Fin (K ^ d), evalNet (wSub s) x| ≤ c_err / (K : ℝ) ^ p := by
  obtain ⟨B_n, hBn1, hraw⟩ := le1_sigmoid_subnetwork_approx_raw hd hp
  refine ⟨B_n, hBn1, fun {L r} {C αbar} hC hα hL hL_clog hr {m} hm ↦ ?_⟩
  by_cases hL2 : 2 ≤ smoothOrder p + d → 2 ≤ L
  · obtain ⟨C_sub, c_out, c_err, K₀, hCsub1, hc_out, hc_err, hK₀2, hsub⟩ :=
      hraw hC hα hL hL_clog hL2 hr hm
    refine ⟨c_out, c_err * (2 * (C_sub : ℝ)) ^ p, C_sub * K₀, hc_out,
      mul_pos hc_err (Real.rpow_pos_of_pos (by positivity) p),
      hK₀2.trans (Nat.le_mul_of_pos_left K₀ hCsub1), fun K hK ↦ ?_⟩
    let K' : ℕ := K / C_sub
    have hK'ge : K₀ ≤ K' := (Nat.le_div_iff_mul_le hCsub1).mpr (by simpa [mul_comm] using hK)
    have hK'le : K' ≤ K := Nat.div_le_self K C_sub; have hK'2 : 2 ≤ K' := hK₀2.trans hK'ge
    obtain ⟨M_sub, wRaw, hMsub, hInW, hInB, hHidW, hHidB, hOutW, hSp, hErr⟩ := hsub K' hK'ge
    have hM_le : M_sub ≤ K ^ d := calc
      M_sub ≤ C_sub * K' ^ d := hMsub
      _ ≤ C_sub ^ d * K' ^ d :=
        Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right hCsub1 hd)
      _ = (C_sub * K') ^ d := (Nat.mul_pow C_sub K' d).symm
      _ ≤ K ^ d := Nat.pow_le_pow_left (Nat.mul_div_le K C_sub) d
    have hK'pos : (0 : ℝ) < K' := by exact_mod_cast (by omega : 0 < K')
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hK'leR : (K' : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK'le
    have hK'log_le : αbar * (K' : ℝ) * Real.log (K' : ℝ) ≤ αbar * (K : ℝ) * Real.log (K : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hK'leR (by linarith)) (Real.log_le_log hK'pos hK'leR)
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K'))) (by positivity)
    have h0in : 0 ≤ αbar * (K : ℝ) * Real.log (K : ℝ) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K)))
    let wSub : Fin (K ^ d) → WeightVec d L r :=
      fun s ↦ if h : s.val < M_sub then wRaw ⟨s.val, h⟩ else 0
    refine ⟨wSub, fun s i j ↦ ?_, fun s i ↦ ?_, fun s l i k ↦ ?_, fun s l i ↦ ?_,
      fun s k ↦ ?_, fun s l i hl0 ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp only [wSub]; split_ifs with hs
      exacts [(hInW ⟨s.val, hs⟩ i j).trans hK'log_le, by simpa using h0in]
    · dsimp only [wSub]; split_ifs with hs
      exacts [(hInB ⟨s.val, hs⟩ i).trans hK'log_le, by simpa using h0in]
    · dsimp only [wSub]; split_ifs with hs
      exacts [hHidW ⟨s.val, hs⟩ l i k, by simp only [PiLp.zero_apply, abs_zero]; linarith]
    · dsimp only [wSub]; split_ifs with hs
      exacts [hHidB ⟨s.val, hs⟩ l i, by simp only [PiLp.zero_apply, abs_zero]; linarith]
    · dsimp only [wSub]; split_ifs with hs
      exacts [(hOutW ⟨s.val, hs⟩ k).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK'pos.le hK'leR _) hc_out.le),
        by simp only [PiLp.zero_apply, abs_zero]; positivity]
    · dsimp only [wSub]; split_ifs with hs
      exacts [hSp ⟨s.val, hs⟩ l i hl0, ⟨∅, by simp, fun _ _ ↦ by simp⟩]
    · have hsum_eq : ∑ s : Fin (K ^ d), evalNet (wSub s) x =
          ∑ s : Fin M_sub, evalNet (wRaw s) x := by
        rw [sum_eq_sum_emb (Fin.castLE hM_le)
          (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)) _ fun s hnot ↦ ?_]
        · exact Finset.sum_congr rfl fun s _ ↦ by simp [wSub, s.isLt]
        · have hge : ¬ s.val < M_sub := fun hlt ↦ hnot ⟨s.val, hlt⟩ (Fin.ext rfl)
          simp [wSub, hge, evalNet_eq_sum hL]
      have hK_nat : K ≤ 2 * C_sub * K' := by
        rw [mul_assoc]; have hdm := Nat.div_add_mod K C_sub; have hmod := Nat.mod_lt K hCsub1
        have h1 : C_sub ≤ C_sub * K' := Nat.le_mul_of_pos_right C_sub (by omega)
        change C_sub * K' + K % C_sub = K at hdm; omega
      have hpow : (K : ℝ) ^ p ≤ (2 * (C_sub : ℝ)) ^ p * (K' : ℝ) ^ p := by
        rw [← Real.mul_rpow (by positivity) hK'pos.le]
        exact Real.rpow_le_rpow hKpos.le (by exact_mod_cast hK_nat) hp.le
      rw [hsum_eq]; refine (hErr x hx).trans ?_
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hK'pos p) (Real.rpow_pos_of_pos hKpos p)]
      nlinarith [mul_le_mul_of_nonneg_left hpow hc_err.le]
  · exact le1_shallow_boundary hd hp hC hα hL hL_clog hL2 hr hm

/-- Constructive sigmoid subnetwork approximation (`le1`, Kohler 2026 Theorem 3) under standard
Lean axioms: any `(p, C)`-smooth function `m` on `halfOpenCube d αbar` is uniformly approximated
within `c_err / K ^ p` by a sum of `K ^ d` depth-`L`, width-`r` logistic-sigmoid subnetworks
with input weights bounded by `αbar * K * log K`, hidden weights bounded by `B_n` (depending only
on `d, p`), and output weights bounded by `c_out * K ^ (smoothOrder p + d)`. -/
theorem le1_sigmoid_subnetwork_approx {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 0 < p) :
    ∃ B_n : ℝ, 1 ≤ B_n ∧
      ∀ {L r : ℕ} {C αbar : ℝ}, 0 < C → 1 ≤ αbar → 1 ≤ L →
        Nat.clog 2 (smoothOrder p + d) ≤ L →
        4 * (p + (d : ℝ)) * ((smoothOrder p + d : ℕ) : ℝ) ≤ (r : ℝ) →
        ∀ {m : EuclideanSpace ℝ (Fin d) → ℝ}, IsPSmooth p C m →
          ∃ (c_out c_err : ℝ) (K₀ : ℕ),
            0 < c_out ∧ 0 < c_err ∧ 2 ≤ K₀ ∧
            ∀ K : ℕ, K₀ ≤ K →
              ∃ wSub : Fin (K ^ d) → WeightVec d L r,
                (∀ s i j, |wSub s (.inputW i j)| ≤ αbar * (K : ℝ) * Real.log (K : ℝ)) ∧
                (∀ s i, |wSub s (.inputB i)| ≤ αbar * (K : ℝ) * Real.log (K : ℝ)) ∧
                (∀ s l i k, |wSub s (.hiddenW l i k)| ≤ B_n) ∧
                (∀ s l i, |wSub s (.hiddenB l i)| ≤ B_n) ∧
                (∀ s k, |wSub s (.outputW k)| ≤ c_out * (K : ℝ) ^ (smoothOrder p + d)) ∧
                ∀ x ∈ halfOpenCube d αbar,
                  |m x - ∑ s : Fin (K ^ d), evalNet (wSub s) x| ≤ c_err / (K : ℝ) ^ p := by
  obtain ⟨B_n, hBn1, hsp⟩ := le1_sigmoid_subnetwork_approx_sparse hd hp
  refine ⟨B_n, hBn1, fun {_ _ _ _} hC hα hL hL_clog hr {_} hm ↦ ?_⟩
  obtain ⟨c_out, c_err, K₀, hc_out, hc_err, hK₀, hK⟩ := hsp hC hα hL hL_clog hr hm
  exact ⟨c_out, c_err, K₀, hc_out, hc_err, hK₀, fun K hle ↦
    let ⟨wSub, h1, h2, h3, h4, h5, _, h6⟩ := hK K hle; ⟨wSub, h1, h2, h3, h4, h5, h6⟩⟩

end LemmaLe1

end Papers.arxiv_2608_25743
