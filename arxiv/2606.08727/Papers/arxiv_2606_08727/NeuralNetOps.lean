module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Elbrächter, Philipp Petersen,
   "Compositional Approximation Can Strictly Outperform Superpositional Approximation",
   arXiv:2606.08727, https://arxiv.org/abs/2606.08727. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08727.HatConstruction
public import Papers.arxiv_2606_08727.NeuralNets

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Compositional Hat Networks and Depth-Preserving ReLU Identity Padding

Constructs explicit ReLU neural networks realizing the multi-hat and compositional hat families
from Section 4 (`lem:toyspoon_rates`), together with depth-preserving ReLU identity networks and
depth padding from Section 6 of Elbrächter and Petersen (arXiv:2606.08727).

## Main declarations

- `Papers.arxiv_2606_08727.multiHatNet`: depth-2 ReLU network realizing `multiHatFn a`, with
  connectivity at most `9 * #{j : Fin m | a j}` and weight bound at most `max 4 m`.
- `Papers.arxiv_2606_08727.composedHatNet`: depth-`2 * k` ReLU network realizing
  `composedHatFn a`.
- `Papers.arxiv_2606_08727.reluIdNet`, `Papers.arxiv_2606_08727.padToDepth`: ReLU identity
  network of depth `p + 1` and depth padding preserving the realization.

## Source correspondence

- `arxiv_version.tex`:
  - Section 4 proof of `\label{lem:toyspoon_rates}`: `multiHatNet`, `composedHatNet`.
  - Section 6 `\label{NN_lincomb}` (depth padding): `reluIdNet`, `padToDepth`.

## Formalization Notes

None in this module. (See `Papers/arxiv_2606_08727/NeuralNetLinComb.lean` and
`README.md#formalization-notes` for `NN_lincomb` in Section 6.)
-/

@[expose] public section

noncomputable section

open TauCeti.Neuromanifold
open scoped Finset

namespace Papers.arxiv_2606_08727

/-! ### 1. Multi-Hat and Compositional Hat ReLU Networks -/

section HatNetworks

/-- First-layer weight matrix of `multiHatNet`. -/
def multiHatW0 (m : ℕ) (a : Fin m → Bool) : Matrix (Fin (m * 3)) (Fin 1) ℝ :=
  Matrix.of fun r _ ↦
    let p := finProdFinEquiv.symm r
    if a p.1 then (m : ℝ) else 0

/-- First-layer bias vector of `multiHatNet`. -/
def multiHatB0 (m : ℕ) (a : Fin m → Bool) : Fin (m * 3) → ℝ :=
  fun r ↦
    let p := finProdFinEquiv.symm r
    if a p.1 then
      match p.2 with
      | ⟨0, _⟩ => -(p.1 : ℝ)
      | ⟨1, _⟩ => -((p.1 : ℝ) + 1 / 2)
      | ⟨2, _⟩ => -((p.1 : ℝ) + 1)
    else 0

/-- Output-layer weight matrix of `multiHatNet`. -/
def multiHatW1 (m : ℕ) (a : Fin m → Bool) : Matrix (Fin 1) (Fin (m * 3)) ℝ :=
  Matrix.of fun _ c ↦
    let p := finProdFinEquiv.symm c
    if a p.1 then
      match p.2 with
      | ⟨0, _⟩ => 2
      | ⟨1, _⟩ => -4
      | ⟨2, _⟩ => 2
    else 0

/-- Depth-2 ReLU network realizing `multiHatFn a` for `1 ≤ m`. -/
def multiHatNet {m : ℕ} (_hm : 1 ≤ m) (a : Fin m → Bool) : NeuralNet 1 1 where
  depthMinusOne := 1
  widths := ![1, m * 3, 1]
  h0 := rfl
  hlast := rfl
  weights i := match i with
    | ⟨0, _⟩ => multiHatW0 m a
    | ⟨1, _⟩ => multiHatW1 m a
  biases i := match i with
    | ⟨0, _⟩ => multiHatB0 m a
    | ⟨1, _⟩ => 0

@[simp] theorem multiHatNet_depth {m : ℕ} (hm : 1 ≤ m) (a : Fin m → Bool) :
    (multiHatNet hm a).depth = 2 := rfl

private lemma card_prod_filter_fst {m k : ℕ} (a : Fin m → Bool) :
    (Finset.univ.filter fun r : Fin (m * k) ↦ a (finProdFinEquiv.symm r).1 = true).card =
      k * #{j : Fin m | a j} := by
  have heq : (Finset.univ.filter fun r : Fin (m * k) ↦ a (finProdFinEquiv.symm r).1 = true).card =
      (Finset.univ.filter fun p : Fin m × Fin k ↦ a p.1 = true).card := by
    refine Finset.card_bij (fun r _ ↦ finProdFinEquiv.symm r) ?_ ?_ ?_
    · intro r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
    · intro _ _ _ _ h; exact finProdFinEquiv.symm.injective h
    · intro p hp
      refine ⟨finProdFinEquiv p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        finProdFinEquiv.symm_apply_apply p⟩
      rw [finProdFinEquiv.symm_apply_apply]
      exact (Finset.mem_filter.mp hp).2
  have hprod : (Finset.univ.filter fun p : Fin m × Fin k ↦ a p.1 = true) =
      (Finset.univ.filter fun j : Fin m ↦ a j = true) ×ˢ (Finset.univ : Finset (Fin k)) := by
    ext ⟨j, t⟩; simp
  rw [heq, hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

theorem multiHatNet_connectivity_le {m : ℕ} (hm : 1 ≤ m) (a : Fin m → Bool) :
    (multiHatNet hm a).connectivity ≤ 9 * #{j : Fin m | a j} := by
  change (∑ i : Fin 2, (NeuralNet.nonZeroMatrixCount ((multiHatNet hm a).weights i) +
      NeuralNet.nonZeroVecCount ((multiHatNet hm a).biases i))) ≤ 9 * #{j : Fin m | a j}
  rw [Fin.sum_univ_two]
  have hw0 : NeuralNet.nonZeroMatrixCount ((multiHatNet hm a).weights (0 : Fin 2)) ≤
      3 * #{j : Fin m | a j} := by
    change (Finset.univ.filter fun p : Fin (m * 3) × Fin 1 ↦
      multiHatW0 m a p.1 p.2 ≠ 0).card ≤ 3 * #{j : Fin m | a j}
    refine (Finset.card_le_card (Finset.subset_iff.mpr fun ⟨r, c⟩ hp ↦ ?_)).trans
      ((Finset.card_image_le (f := fun r : Fin (m * 3) ↦ (r, (0 : Fin 1)))).trans_eq
        (card_prod_filter_fst a))
    have hc : c = 0 := Fin.eq_zero c; subst hc
    refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    by_contra hfalse
    have hp2 := (Finset.mem_filter.mp hp).2
    dsimp [multiHatW0] at hp2
    exact hp2 (ite_eq_right hfalse)
  have hb0 : NeuralNet.nonZeroVecCount ((multiHatNet hm a).biases (0 : Fin 2)) ≤
      3 * #{j : Fin m | a j} := by
    change (Finset.univ.filter fun r : Fin (m * 3) ↦ multiHatB0 m a r ≠ 0).card ≤
      3 * #{j : Fin m | a j}
    refine (Finset.card_le_card (Finset.subset_iff.mpr fun r hr ↦ ?_)).trans
      (card_prod_filter_fst a).le
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hfalse
    have hr2 := (Finset.mem_filter.mp hr).2
    dsimp [multiHatB0] at hr2
    exact hr2 (ite_eq_right hfalse)
  have hw1 : NeuralNet.nonZeroMatrixCount ((multiHatNet hm a).weights (1 : Fin 2)) ≤
      3 * #{j : Fin m | a j} := by
    change (Finset.univ.filter fun p : Fin 1 × Fin (m * 3) ↦
      multiHatW1 m a p.1 p.2 ≠ 0).card ≤ 3 * #{j : Fin m | a j}
    refine (Finset.card_le_card (Finset.subset_iff.mpr fun ⟨r, c⟩ hp ↦ ?_)).trans
      ((Finset.card_image_le (f := fun c : Fin (m * 3) ↦ ((0 : Fin 1), c))).trans_eq
        (card_prod_filter_fst a))
    have hr : r = 0 := Fin.eq_zero r; subst hr
    refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    by_contra hfalse
    have hp2 := (Finset.mem_filter.mp hp).2
    dsimp [multiHatW1] at hp2
    exact hp2 (ite_eq_right hfalse)
  have hb1 : NeuralNet.nonZeroVecCount ((multiHatNet hm a).biases (1 : Fin 2)) = 0 := by
    change (Finset.univ.filter fun r : Fin 1 ↦ (0 : ℝ) ≠ 0).card = 0; simp
  omega

theorem multiHatNet_weightBound_le {m : ℕ} (hm : 1 ≤ m) (a : Fin m → Bool) :
    (multiHatNet hm a).weightBound ≤ max 4 (m : ℝ) := by
  have hB : 0 ≤ max 4 (m : ℝ) := by positivity
  refine ((multiHatNet hm a).weightBound_le_iff hB).mpr ⟨?_, ?_⟩
  · change ∀ i : Fin 2, ∀ j k, |(multiHatNet hm a).weights i j k| ≤ max 4 (m : ℝ)
    rw [Fin.forall_fin_two]
    refine ⟨fun (j : Fin (m * 3)) (k : Fin 1) ↦ ?_, fun (j : Fin 1) (k : Fin (m * 3)) ↦ ?_⟩
    · change |multiHatW0 m a j k| ≤ max 4 (m : ℝ)
      dsimp [multiHatW0]; split_ifs
      · exact (abs_of_nonneg (Nat.cast_nonneg m)).le.trans (le_max_right _ _)
      · rw [abs_zero]; exact hB
    · change |multiHatW1 m a j k| ≤ max 4 (m : ℝ)
      dsimp [multiHatW1]; split_ifs
      · rcases (finProdFinEquiv.symm k).2 with ⟨t, ht⟩
        interval_cases t <;> norm_num
      · rw [abs_zero]; exact hB
  · change ∀ i : Fin 2, ∀ j, |(multiHatNet hm a).biases i j| ≤ max 4 (m : ℝ)
    rw [Fin.forall_fin_two]
    refine ⟨fun (j : Fin (m * 3)) ↦ ?_, fun _ ↦ ?_⟩
    · change |multiHatB0 m a j| ≤ max 4 (m : ℝ)
      dsimp [multiHatB0]; split_ifs
      · rcases (finProdFinEquiv.symm j).2 with ⟨t, ht⟩
        have hjm : ((finProdFinEquiv.symm j).1 : ℝ) + 1 ≤ (m : ℝ) := by
          exact_mod_cast (finProdFinEquiv.symm j).1.isLt
        have hj0 : (0 : ℝ) ≤ ((finProdFinEquiv.symm j).1 : ℝ) := Nat.cast_nonneg _
        interval_cases t <;> simp only [abs_neg]
        · exact (abs_of_nonneg hj0).le.trans ((by linarith : _ ≤ (m : ℝ)).trans (le_max_right _ _))
        · rw [abs_of_nonneg (by linarith)]
          exact (by linarith : _ ≤ (m : ℝ)).trans (le_max_right _ _)
        · rw [abs_of_nonneg (by linarith)]; exact hjm.trans (le_max_right _ _)
      · rw [abs_zero]; exact hB
    · change |(0 : ℝ)| ≤ max 4 (m : ℝ); rw [abs_zero]; exact hB

theorem multiHatNet_realizeScalar {m : ℕ} (hm : 1 ≤ m) (a : Fin m → Bool) :
    (multiHatNet hm a).realizeScalar Real.relu = multiHatFn a := by
  ext x
  let N := multiHatNet hm a
  have hdm : N.depthMinusOne = 1 := rfl
  have hd : N.depth = 2 := rfl
  let x0 : Fin ((N.toMLPSpec Real.relu).width 0) → ℝ := (fun _ ↦ x) ∘ Fin.cast N.h0
  have hev0 : (N.toMLPSpec Real.relu).evalPrefix (N.toParameters Real.relu) x0
      ⟨0, Nat.lt_succ_of_lt (Nat.succ_pos _)⟩ = x0 := MLPSpec.evalPrefix_zero _ _ x0
  have hw1 : N.widths ⟨1, by change 1 < 3; omega⟩ = m * 3 := rfl
  have hw2 : N.widths ⟨2, by change 2 < 3; omega⟩ = 1 := rfl
  have hev1 : ∀ r : Fin (m * 3),
      (N.toMLPSpec Real.relu).evalPrefix (N.toParameters Real.relu) x0
          ⟨1, by change 1 < 3; omega⟩ (r.cast hw1.symm) =
        Real.relu (multiHatW0 m a r 0 * x + multiHatB0 m a r) := by
    intro r
    rw [NeuralNet.evalPrefix_succ_at N Real.relu x0 0 (Nat.succ_pos _) (r.cast hw1.symm)
        (Nat.lt_succ_of_lt (Nat.succ_pos _)),
      (N.toMLPSpec Real.relu).layerActivation_of_lt _ (by change 0 + 1 < N.depth; rw [hd]; omega),
      hev0]
    change Real.relu ((∑ i : Fin 1, multiHatW0 m a r i * x) + multiHatB0 m a r) = _
    rw [Fin.sum_univ_one]
  let rlast : Fin (N.widths ⟨2, by change 2 < 3; omega⟩) := (0 : Fin 1).cast hw2.symm
  rw [NeuralNet.realizeScalar_def,
    NeuralNet.realize_at N Real.relu (fun _ ↦ x) 0 2 hd rlast rfl,
    NeuralNet.evalPrefix_succ_at N Real.relu x0 1 (by change 1 < 2; omega) rlast
      (by change 1 < 3; omega),
    MLPSpec.layerActivation_of_val_add_one_eq _ _ (by change 1 + 1 = N.depth; rw [hd])]
  dsimp only [id_eq]
  change (∑ r : Fin (m * 3), multiHatW1 m a 0 r *
      (N.toMLPSpec Real.relu).evalPrefix (N.toParameters Real.relu) x0
        ⟨1, by change 1 < 3; omega⟩ (r.cast hw1.symm)) + 0 =
    multiHatFn a x
  rw [add_zero, multiHatFn_def, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [hev1, Fin.sum_univ_three]
  dsimp [multiHatW0, multiHatB0, multiHatW1]
  simp only [Equiv.symm_apply_apply]
  by_cases haj : a j = true
  · simp only [haj, ↓reduceIte]
    rw [hatFn_eq_relu]
    have h0 : (m : ℝ) * x + -(j : ℝ) = (m : ℝ) * x - j := by ring
    have h1 : (m : ℝ) * x + -((j : ℝ) + 1 / 2) = (m : ℝ) * x - j - 1 / 2 := by ring
    have h2 : (m : ℝ) * x + -((j : ℝ) + 1) = (m : ℝ) * x - j - 1 := by ring
    rw [h0, h1, h2]
    ring
  · simp [haj]

private lemma reluComp_realizeScalar (Φ₁ Φ₂ : NeuralNet 1 1) (x : ℝ) :
    (reluComp Φ₁ Φ₂).realizeScalar Real.relu x =
      Φ₂.realizeScalar Real.relu (Φ₁.realizeScalar Real.relu x) := by
  rw [NeuralNet.realizeScalar_def, reluComp_realize]
  have hy : Φ₁.realize Real.relu (fun _ ↦ x) = fun _ ↦ Φ₁.realizeScalar Real.relu x := by
    ext i
    rw [Fin.eq_zero i, NeuralNet.realizeScalar_def]
  rw [hy]
  rfl

/-- Depth-`2 * k` ReLU network realizing `composedHatFn a` for `1 ≤ m` and `1 ≤ k`. -/
def composedHatNet {m : ℕ} (hm : 1 ≤ m) :
    ∀ {k : ℕ}, 1 ≤ k → (Fin k → Fin m → Bool) → NeuralNet 1 1
  | 0, hk, _ => absurd hk (by decide)
  | 1, _, a => multiHatNet hm (a 0)
  | k + 2, _, a =>
      reluComp (composedHatNet hm (Nat.succ_pos k) (Fin.init a))
        (multiHatNet hm (a (Fin.last (k + 1))))

theorem composedHatNet_depth {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (a : Fin k → Fin m → Bool) :
    (composedHatNet hm hk a).depth = 2 * k := by
  induction k with
  | zero => exact absurd hk (by decide)
  | succ k ih =>
    cases k with
    | zero => simp [composedHatNet]
    | succ k =>
      dsimp [composedHatNet]
      rw [reluComp_depth, ih (Nat.succ_pos k), multiHatNet_depth]
      ring

theorem composedHatNet_weightBound_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (a : Fin k → Fin m → Bool) :
    (composedHatNet hm hk a).weightBound ≤ max 4 (m : ℝ) := by
  induction k with
  | zero => exact absurd hk (by decide)
  | succ k ih =>
    cases k with
    | zero => exact multiHatNet_weightBound_le hm (a 0)
    | succ k =>
      dsimp [composedHatNet]
      exact (reluComp_weightBound_le _ _).trans
        (max_le (ih (Nat.succ_pos k) (Fin.init a)) (multiHatNet_weightBound_le hm _))

theorem composedHatNet_connectivity_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (a : Fin k → Fin m → Bool) :
    (composedHatNet hm hk a).connectivity ≤ 2 ^ k * 9 * (∑ j : Fin k, #{i : Fin m | a j i}) := by
  induction k with
  | zero => exact absurd hk (by decide)
  | succ k ih =>
    cases k with
    | zero =>
      dsimp [composedHatNet]
      rw [Fin.sum_univ_one]
      have h0 := multiHatNet_connectivity_le hm (a 0)
      calc (multiHatNet hm (a 0)).connectivity
          ≤ 9 * #{i : Fin m | a 0 i} := h0
        _ ≤ 2 ^ 1 * 9 * #{i : Fin m | a 0 i} := by omega
    | succ k =>
      dsimp [composedHatNet]
      have hcomp := reluComp_connectivity_le
        (composedHatNet hm (Nat.succ_pos k) (Fin.init a))
        (multiHatNet hm (a (Fin.last (k + 1))))
      have ih' := ih (Nat.succ_pos k) (Fin.init a)
      have hlast := multiHatNet_connectivity_le hm (a (Fin.last (k + 1)))
      have hpow : 2 ≤ 2 ^ (k + 2) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hsum : (∑ j : Fin (k + 2), #{i : Fin m | a j i}) =
          (∑ j : Fin (k + 1), #{i : Fin m | Fin.init a j i}) +
            #{i : Fin m | a (Fin.last (k + 1)) i} := by
        rw [Fin.sum_univ_castSucc]
        rfl
      calc (reluComp _ _).connectivity
          ≤ 2 * (composedHatNet hm (Nat.succ_pos k) (Fin.init a)).connectivity +
            2 * (multiHatNet hm (a (Fin.last (k + 1)))).connectivity := hcomp
        _ ≤ 2 * (2 ^ (k + 1) * 9 * ∑ j : Fin (k + 1), #{i : Fin m | Fin.init a j i}) +
            2 * (9 * #{i : Fin m | a (Fin.last (k + 1)) i}) := by gcongr
        _ = 2 ^ (k + 2) * 9 * ∑ j : Fin (k + 1), #{i : Fin m | Fin.init a j i} +
            2 * (9 * #{i : Fin m | a (Fin.last (k + 1)) i}) := by
          rw [pow_succ]; ring
        _ ≤ 2 ^ (k + 2) * 9 * ∑ j : Fin (k + 1), #{i : Fin m | Fin.init a j i} +
            2 ^ (k + 2) * (9 * #{i : Fin m | a (Fin.last (k + 1)) i}) := by gcongr
        _ = 2 ^ (k + 2) * 9 * (∑ j : Fin (k + 2), #{i : Fin m | a j i}) := by
          rw [hsum]; ring

theorem composedHatNet_realizeScalar {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (a : Fin k → Fin m → Bool) :
    (composedHatNet hm hk a).realizeScalar Real.relu = composedHatFn a := by
  induction k with
  | zero => exact absurd hk (by decide)
  | succ k ih =>
    cases k with
    | zero =>
      ext x
      dsimp [composedHatNet]
      rw [multiHatNet_realizeScalar]
    | succ k =>
      ext x
      dsimp [composedHatNet]
      rw [reluComp_realizeScalar, ih (Nat.succ_pos k) (Fin.init a), multiHatNet_realizeScalar,
        composedHatFn_succ]

end HatNetworks

/-! ### 2. Depth-Preserving ReLU Identity Network and Depth Padding -/

section DepthPadding

/-- Layer widths of the depth-`(p + 1)` ReLU identity network `reluIdNet d p`. -/
def reluIdWidths (d p : ℕ) (ℓ : Fin (p + 2)) : ℕ :=
  if ℓ.1 = 0 ∨ ℓ.1 = p + 1 then d else d + d

lemma reluIdWidths_zero (d p : ℕ) :
    reluIdWidths d p ⟨0, Nat.succ_pos _⟩ = d := by
  simp [reluIdWidths]

lemma reluIdWidths_last (d p : ℕ) :
    reluIdWidths d p ⟨p + 1, Nat.lt_succ_self _⟩ = d := by
  simp [reluIdWidths]

lemma reluIdWidths_mid (d q : ℕ) {ℓ : Fin (q + 3)} (h0 : ℓ.1 ≠ 0)
    (hlast : ℓ.1 ≠ q + 2) :
    reluIdWidths d (q + 1) ℓ = d + d := by
  dsimp [reluIdWidths]
  split_ifs with h
  · exfalso; rcases h with h | h <;> contradiction
  · rfl

/-- Layer weight matrices of the depth-`(q + 2)` ReLU identity network `reluIdNet d (q + 1)`. -/
def reluIdWeight (d q : ℕ) (i : Fin (q + 2)) :
    Matrix (Fin (reluIdWidths d (q + 1) i.succ))
      (Fin (reluIdWidths d (q + 1) i.castSucc)) ℝ :=
  Matrix.of fun r c ↦
    if h0 : i.1 = 0 then
      have hr : reluIdWidths d (q + 1) i.succ = d + d :=
        reluIdWidths_mid d q (by simp [h0]) (by simp [h0])
      have hc : reluIdWidths d (q + 1) i.castSucc = d := by
        simp [reluIdWidths, h0]
      match finSumFinEquiv.symm (r.cast hr) with
      | Sum.inl k => if k = c.cast hc then 1 else 0
      | Sum.inr k => if k = c.cast hc then -1 else 0
    else if hlast : i.1 = q + 1 then
      have hr : reluIdWidths d (q + 1) i.succ = d := by
        simp [reluIdWidths, hlast]
      have hc : reluIdWidths d (q + 1) i.castSucc = d + d :=
        reluIdWidths_mid d q (by simp [h0]) (by simp [hlast])
      match finSumFinEquiv.symm (c.cast hc) with
      | Sum.inl k => if r.cast hr = k then 1 else 0
      | Sum.inr k => if r.cast hr = k then -1 else 0
    else
      have hr : reluIdWidths d (q + 1) i.succ = d + d :=
        reluIdWidths_mid d q (by simp) (by simp; omega)
      have hc : reluIdWidths d (q + 1) i.castSucc = d + d :=
        reluIdWidths_mid d q (by simp [h0]) (by simp; omega)
      if (r.cast hr : Fin (d + d)) = c.cast hc then 1 else 0

private lemma reluIdWeight_zero (d q : ℕ) (i : Fin (q + 2)) (h0 : i.1 = 0)
    (hr : reluIdWidths d (q + 1) i.succ = d + d)
    (hc : reluIdWidths d (q + 1) i.castSucc = d)
    (r : Fin (reluIdWidths d (q + 1) i.succ))
    (c : Fin (reluIdWidths d (q + 1) i.castSucc)) :
    reluIdWeight d q i r c =
      match finSumFinEquiv.symm (r.cast hr) with
      | Sum.inl k => if k = c.cast hc then 1 else 0
      | Sum.inr k => if k = c.cast hc then -1 else 0 := by
  dsimp [reluIdWeight]
  rw [dite_eq_left h0]

private lemma reluIdWeight_last (d q : ℕ) (i : Fin (q + 2)) (h0 : i.1 ≠ 0)
    (hlast : i.1 = q + 1) (hr : reluIdWidths d (q + 1) i.succ = d)
    (hc : reluIdWidths d (q + 1) i.castSucc = d + d)
    (r : Fin (reluIdWidths d (q + 1) i.succ))
    (c : Fin (reluIdWidths d (q + 1) i.castSucc)) :
    reluIdWeight d q i r c =
      match finSumFinEquiv.symm (c.cast hc) with
      | Sum.inl k => if r.cast hr = k then 1 else 0
      | Sum.inr k => if r.cast hr = k then -1 else 0 := by
  dsimp [reluIdWeight]
  rw [dite_eq_right h0, dite_eq_left hlast]

private lemma reluIdWeight_mid (d q : ℕ) (i : Fin (q + 2)) (h0 : i.1 ≠ 0)
    (hlast : i.1 ≠ q + 1) (hr : reluIdWidths d (q + 1) i.succ = d + d)
    (hc : reluIdWidths d (q + 1) i.castSucc = d + d)
    (r : Fin (reluIdWidths d (q + 1) i.succ))
    (c : Fin (reluIdWidths d (q + 1) i.castSucc)) :
    reluIdWeight d q i r c =
      if (r.cast hr : Fin (d + d)) = c.cast hc then 1 else 0 := by
  dsimp [reluIdWeight]
  rw [dite_eq_right h0, dite_eq_right hlast]

/-- Depth-`(p + 1)` ReLU identity network `x ↦ x` (`idNet d` for `p = 0`). -/
def reluIdNet (d : ℕ) : ℕ → NeuralNet d d
  | 0 => idNet d
  | q + 1 =>
      { depthMinusOne := q + 1
        widths := reluIdWidths d (q + 1)
        h0 := reluIdWidths_zero d (q + 1)
        hlast := reluIdWidths_last d (q + 1)
        weights := reluIdWeight d q
        biases := fun _ _ ↦ 0 }

@[simp] theorem reluIdNet_depth (d p : ℕ) : (reluIdNet d p).depth = p + 1 := by
  cases p <;> rfl

private lemma filter_card_le_sum_image {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {P : α → Prop} [DecidablePred P] {Q₁ : β → Prop} [DecidablePred Q₁]
    {Q₂ : γ → Prop} [DecidablePred Q₂]
    (g₁ : β → α) (g₂ : γ → α)
    (hcov : ∀ a, P a → (∃ b, Q₁ b ∧ g₁ b = a) ∨ (∃ c, Q₂ c ∧ g₂ c = a)) :
    (Finset.univ.filter P).card ≤
      (Finset.univ.filter Q₁).card + (Finset.univ.filter Q₂).card := by
  classical
  refine (Finset.card_le_card (Finset.subset_iff.mpr fun a ha ↦ ?_)).trans
    ((Finset.card_union_le ((Finset.univ.filter Q₁).image g₁)
      ((Finset.univ.filter Q₂).image g₂)).trans
      (add_le_add (Finset.card_image_le (f := g₁)) (Finset.card_image_le (f := g₂))))
  rcases hcov a (Finset.mem_filter.mp ha).2 with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
  · exact Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩)

theorem reluIdNet_connectivity_le (d p : ℕ) :
    (reluIdNet d p).connectivity ≤ 4 * d * (p + 1) := by
  cases p with
  | zero =>
    change (idNet d).connectivity ≤ 4 * d * 1
    rw [idNet_connectivity]; omega
  | succ q =>
    rw [NeuralNet.connectivity_def]
    have hlayer : ∀ i : Fin (q + 2),
        NeuralNet.nonZeroMatrixCount (reluIdWeight d q i) +
          NeuralNet.nonZeroVecCount (fun _ : Fin (reluIdWidths d (q + 1) i.succ) ↦ (0 : ℝ)) ≤
          2 * d := fun i ↦ by
      have hb : NeuralNet.nonZeroVecCount
          (fun _ : Fin (reluIdWidths d (q + 1) i.succ) ↦ (0 : ℝ)) = 0 := by
        change (Finset.univ.filter fun _ : Fin (reluIdWidths d (q + 1) i.succ) ↦
          (0 : ℝ) ≠ 0).card = 0
        simp
      rw [hb, add_zero]
      change (Finset.univ.filter fun p : Fin _ × Fin _ ↦
        reluIdWeight d q i p.1 p.2 ≠ 0).card ≤ 2 * d
      by_cases h0 : i.1 = 0
      · have hr : reluIdWidths d (q + 1) i.succ = d + d :=
          reluIdWidths_mid d q (by simp [h0]) (by simp [h0])
        have hc : reluIdWidths d (q + 1) i.castSucc = d := by simp [reluIdWidths, h0]
        let f : Fin (reluIdWidths d (q + 1) i.succ) →
            Fin (reluIdWidths d (q + 1) i.succ) × Fin (reluIdWidths d (q + 1) i.castSucc) :=
          fun r ↦ (r, (match finSumFinEquiv.symm (r.cast hr) with
            | Sum.inl k => k | Sum.inr k => k).cast hc.symm)
        have himg : (Finset.univ.filter fun p : Fin _ × Fin _ ↦ reluIdWeight d q i p.1 p.2 ≠ 0) ⊆
            Finset.univ.image f := fun ⟨r, c⟩ hp ↦ by
          have hp' := (Finset.mem_filter.mp hp).2
          rw [reluIdWeight_zero d q i h0 hr hc r c] at hp'
          refine Finset.mem_image.mpr ⟨r, Finset.mem_univ _, Prod.ext rfl (Fin.ext ?_)⟩
          dsimp [f]
          cases hs : finSumFinEquiv.symm (r.cast hr) <;>
            · rw [hs] at hp'; dsimp only at hp'; split_ifs at hp' with hkc <;> simp_all
        refine (Finset.card_le_card himg).trans (Finset.card_image_le.trans_eq ?_)
        rw [Finset.card_univ, Fintype.card_fin, hr]; ring
      · by_cases hlast : i.1 = q + 1
        · have hr : reluIdWidths d (q + 1) i.succ = d := by simp [reluIdWidths, hlast]
          have hc : reluIdWidths d (q + 1) i.castSucc = d + d :=
            reluIdWidths_mid d q (by simp [h0]) (by simp [hlast])
          let f : Fin (reluIdWidths d (q + 1) i.castSucc) →
              Fin (reluIdWidths d (q + 1) i.succ) × Fin (reluIdWidths d (q + 1) i.castSucc) :=
            fun c ↦ ((match finSumFinEquiv.symm (c.cast hc) with
              | Sum.inl k => k | Sum.inr k => k).cast hr.symm, c)
          refine (Finset.card_le_card (t := Finset.univ.image f)
            (Finset.subset_iff.mpr fun x hp ↦ by
              rcases x with ⟨r, c⟩
              have hp' := (Finset.mem_filter.mp hp).2
              rw [reluIdWeight_last d q i h0 hlast hr hc r c] at hp'
              refine Finset.mem_image.mpr ⟨c, Finset.mem_univ _, Prod.ext (Fin.ext ?_) rfl⟩
              dsimp [f]
              cases hs : finSumFinEquiv.symm (c.cast hc) <;>
                · rw [hs] at hp'; dsimp only at hp' ⊢
                  split_ifs at hp' with hrk
                  · exact (congrArg Fin.val hrk).symm
                  · exact absurd rfl hp')).trans
            ((Finset.card_image_le (s := Finset.univ) (f := f)).trans_eq
              (by rw [Finset.card_univ, Fintype.card_fin, hc]; ring))
        · have hr : reluIdWidths d (q + 1) i.succ = d + d :=
            reluIdWidths_mid d q (by simp) (by simp; omega)
          have hc : reluIdWidths d (q + 1) i.castSucc = d + d :=
            reluIdWidths_mid d q (by simp [h0]) (by simp; omega)
          let f : Fin (reluIdWidths d (q + 1) i.succ) →
              Fin (reluIdWidths d (q + 1) i.succ) × Fin (reluIdWidths d (q + 1) i.castSucc) :=
            fun r ↦ (r, r.cast (hr.trans hc.symm))
          refine (Finset.card_le_card (t := Finset.univ.image f)
            (Finset.subset_iff.mpr fun x hp ↦ by
              rcases x with ⟨r, c⟩
              have hp' := (Finset.mem_filter.mp hp).2
              rw [reluIdWeight_mid d q i h0 hlast hr hc r c] at hp'
              refine Finset.mem_image.mpr ⟨r, Finset.mem_univ _, Prod.ext rfl (Fin.ext ?_)⟩
              dsimp [f]
              split_ifs at hp' with hrc
              · exact congrArg Fin.val hrc
              · exact absurd rfl hp')).trans
            ((Finset.card_image_le (s := Finset.univ) (f := f)).trans_eq
              (by rw [Finset.card_univ, Fintype.card_fin, hr]; ring))
    calc (∑ i : Fin (q + 2), _) ≤ ∑ _ : Fin (q + 2), (2 * d) :=
          Finset.sum_le_sum fun i _ ↦ hlayer i
      _ = (q + 2) * (2 * d) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
      _ ≤ 4 * d * (q + 2) := by nlinarith

theorem reluIdNet_weightBound_le (d p : ℕ) : (reluIdNet d p).weightBound ≤ 1 := by
  cases p with
  | zero => exact idNet_weightBound_le d
  | succ q =>
    refine ((reluIdNet d (q + 1)).weightBound_le_iff zero_le_one).mpr ⟨?_, ?_⟩
    · change ∀ (i : Fin (q + 2)) j k, |reluIdWeight d q i j k| ≤ 1
      intro i j k
      by_cases h0 : i.1 = 0
      · have hr : reluIdWidths d (q + 1) i.succ = d + d :=
          reluIdWidths_mid d q (by simp [h0]) (by simp [h0])
        have hc : reluIdWidths d (q + 1) i.castSucc = d := by simp [reluIdWidths, h0]
        rw [reluIdWeight_zero d q i h0 hr hc j k]
        cases finSumFinEquiv.symm (j.cast hr) <;> dsimp <;> split_ifs <;> norm_num
      · by_cases hlast : i.1 = q + 1
        · have hr : reluIdWidths d (q + 1) i.succ = d := by simp [reluIdWidths, hlast]
          have hc : reluIdWidths d (q + 1) i.castSucc = d + d :=
            reluIdWidths_mid d q (by simp [h0]) (by simp [hlast])
          rw [reluIdWeight_last d q i h0 hlast hr hc j k]
          cases finSumFinEquiv.symm (k.cast hc) <;> dsimp <;> split_ifs <;> norm_num
        · have hr : reluIdWidths d (q + 1) i.succ = d + d :=
            reluIdWidths_mid d q (by simp) (by simp; omega)
          have hc : reluIdWidths d (q + 1) i.castSucc = d + d :=
            reluIdWidths_mid d q (by simp [h0]) (by simp; omega)
          rw [reluIdWeight_mid d q i h0 hlast hr hc j k]
          split_ifs <;> norm_num
    · change ∀ (i : Fin (q + 2)) j, |(0 : ℝ)| ≤ 1
      intro _ _
      norm_num

theorem reluIdNet_realize (d p : ℕ) (x : Fin d → ℝ) :
    (reluIdNet d p).realize Real.relu x = x := by
  cases p with
  | zero => exact idNet_realize d Real.relu x
  | succ q =>
    have hd : (reluIdNet d (q + 1)).depth = q + 2 := rfl
    let x0 : Fin (((reluIdNet d (q + 1)).toMLPSpec Real.relu).width 0) → ℝ :=
      x ∘ Fin.cast (reluIdNet d (q + 1)).h0
    have hprefix : ∀ (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ q + 1)
        (hℓ3 : ℓ < (reluIdNet d (q + 1)).depth + 1)
        (r : Fin (reluIdWidths d (q + 1) ⟨ℓ, by omega⟩)),
        ((reluIdNet d (q + 1)).toMLPSpec Real.relu).evalPrefix
            ((reluIdNet d (q + 1)).toParameters Real.relu) x0 ⟨ℓ, hℓ3⟩ r =
          match finSumFinEquiv.symm
              (r.cast (reluIdWidths_mid d q (ℓ := ⟨ℓ, by omega⟩) (by simp; omega)
                (by simp; omega))) with
          | Sum.inl k => Real.relu (x k)
          | Sum.inr k => Real.relu (-x k) := by
      intro ℓ
      induction ℓ with
      | zero => intro hℓ1; exact absurd hℓ1 (by decide)
      | succ ℓ ih =>
        intro hℓ1 hℓ2 hℓ3 r
        have hm : reluIdWidths d (q + 1) ⟨ℓ + 1, by omega⟩ = d + d :=
          reluIdWidths_mid d q (ℓ := ⟨ℓ + 1, by omega⟩) (by simp) (by simp; omega)
        cases ℓ with
        | zero =>
          have hk0 : 0 < (reluIdNet d (q + 1)).depthMinusOne + 1 := by
            change 0 < q + 2; omega
          have hk0' : 0 < (reluIdNet d (q + 1)).depthMinusOne + 2 := by
            change 0 < q + 3; omega
          rw [NeuralNet.evalPrefix_succ_at (reluIdNet d (q + 1)) Real.relu x0 0 hk0 r hk0',
            ((reluIdNet d (q + 1)).toMLPSpec Real.relu).layerActivation_of_lt _
              (by change 0 + 1 < q + 2; omega)]
          have hz : ((reluIdNet d (q + 1)).toMLPSpec Real.relu).evalPrefix
              ((reluIdNet d (q + 1)).toParameters Real.relu) x0 ⟨0, hk0'⟩ = x0 :=
            MLPSpec.evalPrefix_zero _ _ x0
          rw [hz]
          have hmul : Matrix.mulVec (reluIdWeight d q ⟨0, by omega⟩) x0 r =
              match finSumFinEquiv.symm (r.cast hm) with
              | Sum.inl k => x k
              | Sum.inr k => -x k := by
            simp only [Matrix.mulVec, dotProduct]
            have hcw : reluIdWidths d (q + 1)
                (⟨0, by omega⟩ : Fin (q + 2)).castSucc = d := by
              simp [reluIdWidths]
            have hcw_w : ((reluIdNet d (q + 1)).toMLPSpec Real.relu).width 0 = d := hcw
            rw [← Equiv.sum_comp (Fin.castOrderIso hcw).toEquiv.symm]
            have hcast : ∀ c : Fin d,
                (Fin.castOrderIso hcw).toEquiv.symm c = c.cast hcw.symm := fun _ ↦ rfl
            simp_rw [hcast]
            cases hs : finSumFinEquiv.symm (r.cast hm) with
            | inl k =>
              have hterm : ∀ c : Fin d,
                  reluIdWeight d q ⟨0, by omega⟩ r (c.cast hcw.symm) * x0 (c.cast hcw_w.symm) =
                    if k = c then x c else 0 := fun c ↦ by
                rw [reluIdWeight_zero d q ⟨0, by omega⟩ rfl hm hcw r (c.cast hcw.symm), hs]
                have hc' : (c.cast hcw.symm).cast hcw = c := Fin.ext rfl
                rw [hc']
                by_cases hkc : k = c
                · simp only [hkc, ↓reduceIte, one_mul, x0, Function.comp_apply]
                  exact congrArg x (Fin.ext rfl)
                · simp [hkc]
              refine (Finset.sum_congr rfl fun c _ ↦ hterm c).trans ?_
              simp
            | inr k =>
              have hterm : ∀ c : Fin d,
                  reluIdWeight d q ⟨0, by omega⟩ r (c.cast hcw.symm) * x0 (c.cast hcw_w.symm) =
                    if k = c then -x c else 0 := fun c ↦ by
                rw [reluIdWeight_zero d q ⟨0, by omega⟩ rfl hm hcw r (c.cast hcw.symm), hs]
                have hc' : (c.cast hcw.symm).cast hcw = c := Fin.ext rfl
                rw [hc']
                by_cases hkc : k = c
                · simp only [hkc, ↓reduceIte, neg_one_mul, neg_inj, x0, Function.comp_apply]
                  exact congrArg x (Fin.ext rfl)
                · simp [hkc]
              refine (Finset.sum_congr rfl fun c _ ↦ hterm c).trans ?_
              simp
          have hb0 : (reluIdNet d (q + 1)).biases ⟨0, hk0⟩ r = 0 := rfl
          change Real.relu (Matrix.mulVec (reluIdWeight d q ⟨0, by omega⟩) x0 r +
              (reluIdNet d (q + 1)).biases ⟨0, hk0⟩ r) = _
          rw [hmul, hb0, add_zero]
          have hsym_eq : finSumFinEquiv.symm
              (r.cast (reluIdWidths_mid d q (ℓ := ⟨0 + 1, by omega⟩) (by simp)
                (by simp))) = finSumFinEquiv.symm (r.cast hm) := by
            congr 1
          rw [hsym_eq]
          cases finSumFinEquiv.symm (r.cast hm) <;> rfl
        | succ ℓ =>
          have hℓ_ge1 : 1 ≤ ℓ + 1 := Nat.succ_pos _
          have hℓ_le : ℓ + 1 ≤ q + 1 := Nat.le_of_succ_le hℓ2
          have hk1 : ℓ + 1 < (reluIdNet d (q + 1)).depthMinusOne + 1 := by
            change ℓ + 1 < q + 2; omega
          have hk1' : ℓ + 1 < (reluIdNet d (q + 1)).depthMinusOne + 2 := by
            change ℓ + 1 < q + 3; omega
          have hk2 : ℓ + 1 < (reluIdNet d (q + 1)).depth + 1 := by
            change ℓ + 1 < q + 3; omega
          rw [NeuralNet.evalPrefix_succ_at (reluIdNet d (q + 1)) Real.relu x0 (ℓ + 1) hk1 r hk1',
            ((reluIdNet d (q + 1)).toMLPSpec Real.relu).layerActivation_of_lt _
              (by change ℓ + 1 + 1 < q + 2; omega)]
          have hcm : reluIdWidths d (q + 1) (⟨ℓ + 1, by omega⟩ : Fin (q + 2)).castSucc = d + d :=
            reluIdWidths_mid d q (by simp) (by simp; omega)
          have hcm_w : ((reluIdNet d (q + 1)).toMLPSpec Real.relu).width ⟨ℓ + 1, hk2⟩ = d + d := hcm
          have hrm : reluIdWidths d (q + 1) (⟨ℓ + 1, by omega⟩ : Fin (q + 2)).succ = d + d :=
            reluIdWidths_mid d q (by simp) (by simp; omega)
          have hmul : Matrix.mulVec (reluIdWeight d q ⟨ℓ + 1, by omega⟩)
                (((reluIdNet d (q + 1)).toMLPSpec Real.relu).evalPrefix
                  ((reluIdNet d (q + 1)).toParameters Real.relu) x0 ⟨ℓ + 1, hk2⟩) r =
              ((reluIdNet d (q + 1)).toMLPSpec Real.relu).evalPrefix
                ((reluIdNet d (q + 1)).toParameters Real.relu) x0
                ⟨ℓ + 1, hk2⟩ (r.cast (hrm.trans hcm_w.symm)) := by
            simp only [Matrix.mulVec, dotProduct]
            rw [← Equiv.sum_comp (Fin.castOrderIso hcm).toEquiv.symm]
            have hcast_c : ∀ z : Fin (d + d),
                (Fin.castOrderIso hcm).toEquiv.symm z = z.cast hcm.symm := fun _ ↦ rfl
            simp_rw [hcast_c]
            have hterm : ∀ z : Fin (d + d),
                reluIdWeight d q ⟨ℓ + 1, by omega⟩ r (z.cast hcm.symm) *
                  ((reluIdNet d (q + 1)).toMLPSpec Real.relu).evalPrefix
                    ((reluIdNet d (q + 1)).toParameters Real.relu) x0
                    ⟨ℓ + 1, hk2⟩ (z.cast hcm_w.symm) =
                if r.cast hrm = z then
                  ((reluIdNet d (q + 1)).toMLPSpec Real.relu).evalPrefix
                    ((reluIdNet d (q + 1)).toParameters Real.relu) x0
                    ⟨ℓ + 1, hk2⟩ (z.cast hcm_w.symm)
                else 0 := fun z ↦ by
              rw [reluIdWeight_mid d q ⟨ℓ + 1, by omega⟩ (by simp) (by simp; omega)
                hrm hcm r (z.cast hcm.symm)]
              rw [show (z.cast hcm.symm).cast hcm = z from Fin.ext rfl]
              split_ifs <;> simp
            refine (Finset.sum_congr rfl fun z _ ↦ hterm z).trans ?_
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl
          have hbi : (reluIdNet d (q + 1)).biases ⟨ℓ + 1, hk1⟩ r = 0 := rfl
          change Real.relu (Matrix.mulVec (reluIdWeight d q ⟨ℓ + 1, by omega⟩) _ r +
              (reluIdNet d (q + 1)).biases ⟨ℓ + 1, hk1⟩ r) = _
          rw [hmul, hbi, add_zero]
          refine (congrArg Real.relu (ih hℓ_ge1 hℓ_le hk2 (r.cast (hrm.trans hcm.symm)))).trans ?_
          rw [show finSumFinEquiv.symm ((r.cast (hrm.trans hcm.symm)).cast
                (reluIdWidths_mid d q (ℓ := ⟨ℓ + 1, by omega⟩) (by simp) (by simp; omega))) =
              finSumFinEquiv.symm (r.cast hm) by congr 1,
            show finSumFinEquiv.symm (r.cast (reluIdWidths_mid d q (ℓ := ⟨ℓ + 1 + 1, by omega⟩)
                (by simp) (by simp; omega))) = finSumFinEquiv.symm (r.cast hm) by congr 1]
          cases finSumFinEquiv.symm (r.cast hm) <;> exact Real.relu_of_nonneg (Real.relu_nonneg _)
    ext j
    have hk1 : q + 1 < (reluIdNet d (q + 1)).depthMinusOne + 1 := by change q + 1 < q + 2; omega
    have hk2 : q + 1 < (reluIdNet d (q + 1)).depth + 1 := by change q + 1 < q + 3; omega
    let rlast : Fin (reluIdWidths d (q + 1) ⟨q + 2, by omega⟩) :=
      j.cast (reluIdNet d (q + 1)).hlast.symm
    rw [NeuralNet.realize_at (reluIdNet d (q + 1)) Real.relu x j (q + 2) hd rlast rfl,
      NeuralNet.evalPrefix_succ_at (reluIdNet d (q + 1)) Real.relu x0 (q + 1) hk1 rlast
        (by change q + 1 < q + 3; omega),
      MLPSpec.layerActivation_of_val_add_one_eq _ _ (by change q + 1 + 1 = q + 2; rfl)]
    dsimp only [id_eq]
    have hbl : (reluIdNet d (q + 1)).biases ⟨q + 1, hk1⟩ rlast = 0 := rfl
    change Matrix.mulVec (reluIdWeight d q ⟨q + 1, by omega⟩) _ rlast +
        (reluIdNet d (q + 1)).biases ⟨q + 1, hk1⟩ rlast = x j
    rw [hbl, add_zero]
    simp only [Matrix.mulVec, dotProduct]
    have hcw : reluIdWidths d (q + 1) (⟨q + 1, by omega⟩ : Fin (q + 2)).castSucc = d + d :=
      reluIdWidths_mid d q (by simp) (by simp)
    have hcw_w : ((reluIdNet d (q + 1)).toMLPSpec Real.relu).width ⟨q + 1, hk2⟩ = d + d := hcw
    have hrw : reluIdWidths d (q + 1) (⟨q + 1, by omega⟩ : Fin (q + 2)).succ = d := by
      simp [reluIdWidths]
    rw [← Equiv.sum_comp (Fin.castOrderIso hcw).toEquiv.symm, ← Equiv.sum_comp finSumFinEquiv]
    have hcast_d : ∀ z : Fin (d + d),
        (Fin.castOrderIso hcw).toEquiv.symm z = z.cast hcw.symm := fun _ ↦ rfl
    simp_rw [hcast_d]
    have hLR : ∀ s : Fin d ⊕ Fin d,
        reluIdWeight d q ⟨q + 1, by omega⟩ rlast ((finSumFinEquiv s).cast hcw.symm) *
          ((reluIdNet d (q + 1)).toMLPSpec Real.relu).evalPrefix
            ((reluIdNet d (q + 1)).toParameters Real.relu) x0
            ⟨q + 1, hk2⟩ ((finSumFinEquiv s).cast hcw_w.symm) =
          match s with
          | Sum.inl k => if j = k then Real.relu (x k) else 0
          | Sum.inr k => if j = k then -Real.relu (-x k) else 0 := fun s ↦ by
      rw [reluIdWeight_last d q ⟨q + 1, by omega⟩ (by simp) rfl hrw hcw rlast _]
      have hsym : finSumFinEquiv.symm (((finSumFinEquiv s).cast hcw.symm).cast hcw) = s := by
        rw [show (((finSumFinEquiv s).cast hcw.symm).cast hcw) = finSumFinEquiv s from Fin.ext rfl,
          Equiv.symm_apply_apply]
      have hsym' : finSumFinEquiv.symm (((finSumFinEquiv s).cast hcw.symm).cast
            (reluIdWidths_mid d q (ℓ := ⟨q + 1, by omega⟩) (by simp) (by simp))) = s := by
        rw [show (((finSumFinEquiv s).cast hcw.symm).cast
              (reluIdWidths_mid d q (ℓ := ⟨q + 1, by omega⟩) (by simp) (by simp))) =
            finSumFinEquiv s from Fin.ext rfl, Equiv.symm_apply_apply]
      have hp := hprefix (q + 1) (Nat.succ_pos _) le_rfl hk2 ((finSumFinEquiv s).cast hcw.symm)
      rw [hsym]; rw [hsym'] at hp
      refine (congrArg ((match s with
          | Sum.inl k => if rlast.cast hrw = k then (1 : ℝ) else 0
          | Sum.inr k => if rlast.cast hrw = k then -1 else 0) * ·) hp).trans ?_
      rw [show rlast.cast hrw = j from Fin.ext rfl]
      cases s with
      | inl k => by_cases hjk : j = k <;> simp [hjk]
      | inr k => by_cases hjk : j = k <;> simp [hjk]
    refine (Finset.sum_congr rfl fun s _ ↦ hLR s).trans ?_
    rw [Fintype.sum_sum_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← sub_eq_add_neg, Real.relu_sub_relu_neg]

/-- Pads a ReLU network `Φ` of depth at most `L` to exact depth `L` while preserving its
realization. -/
def padToDepth {d d' : ℕ} (L : ℕ) (Φ : NeuralNet d d') (_hL : Φ.depth ≤ L) : NeuralNet d d' :=
  if Φ.depth = L then Φ else reluComp Φ (reluIdNet d' (L - Φ.depth - 1))

theorem padToDepth_depth {d d' : ℕ} (L : ℕ) (Φ : NeuralNet d d') (hL : Φ.depth ≤ L) :
    (padToDepth L Φ hL).depth = L := by
  dsimp [padToDepth]
  split_ifs with h
  · exact h
  · rw [reluComp_depth, reluIdNet_depth]
    omega

theorem padToDepth_connectivity_le {d d' : ℕ} (L : ℕ) (Φ : NeuralNet d d') (hL : Φ.depth ≤ L) :
    (padToDepth L Φ hL).connectivity ≤ 2 * Φ.connectivity + 8 * d' * (L - Φ.depth) := by
  dsimp [padToDepth]
  split_ifs with h
  · omega
  · have hcomp := reluComp_connectivity_le Φ (reluIdNet d' (L - Φ.depth - 1))
    have hid := reluIdNet_connectivity_le d' (L - Φ.depth - 1)
    have hsub : (L - Φ.depth - 1) + 1 = L - Φ.depth := by omega
    rw [hsub] at hid
    calc (reluComp Φ (reluIdNet d' (L - Φ.depth - 1))).connectivity
        ≤ 2 * Φ.connectivity + 2 * (reluIdNet d' (L - Φ.depth - 1)).connectivity := hcomp
      _ ≤ 2 * Φ.connectivity + 2 * (4 * d' * (L - Φ.depth)) := by gcongr
      _ = 2 * Φ.connectivity + 8 * d' * (L - Φ.depth) := by ring

theorem padToDepth_weightBound_le {d d' : ℕ} (L : ℕ) (Φ : NeuralNet d d') (hL : Φ.depth ≤ L) :
    (padToDepth L Φ hL).weightBound ≤ max 1 Φ.weightBound := by
  dsimp [padToDepth]
  split_ifs
  · exact le_max_right _ _
  · exact (reluComp_weightBound_le _ _).trans
      (max_le (le_max_right _ _) ((reluIdNet_weightBound_le d' _).trans (le_max_left _ _)))

theorem padToDepth_realize {d d' : ℕ} (L : ℕ) (Φ : NeuralNet d d') (hL : Φ.depth ≤ L)
    (x : Fin d → ℝ) :
    (padToDepth L Φ hL).realize Real.relu x = Φ.realize Real.relu x := by
  dsimp [padToDepth]
  split_ifs
  · rfl
  · rw [reluComp_realize, reluIdNet_realize]

end DepthPadding

end Papers.arxiv_2606_08727
