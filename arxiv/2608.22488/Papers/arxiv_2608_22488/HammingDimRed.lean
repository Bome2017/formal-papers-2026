module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Asaf Petruschka, Nir
   Petruschka, "Fast Metric Decompositions in High Dimension", arXiv:2608.22488,
   https://arxiv.org/abs/2608.22488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2608_22488.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Dimension Reduction for Fixed-Scale Hamming Nearest-Neighbor Search

Unconditional formalization of the deterministic Hamming dimension reduction (`Indyk00`,
`AIR19` Section 3, cited at `main.tex:1245-1248`) under standard Lean axioms. For any $n$-point
dataset $P \subseteq \{0, 1\}^D$, scale $r \ge 1$, and target approximation parameter $K \ge 32$,
constructs via the method of conditional expectations $M = O(D \log D)$ deterministic linear
$\mathbb{F}_2$-maps $A_j : \{0, 1\}^D \to \{0, 1\}^k$ ($k = O(\log n)$) such that:
1. More than $M / 2$ of the maps preserve all $K r$-far pairs in $P$ to distance $\ge k / 8$.
2. Every coordinate column $a \in \mathrm{Fin}\,D$ has total weight $\sum_j \mathrm{col}_a(A_j)
   \le M k / (K r)$ across all $M$ maps.

Consequently, every query $q$ with $\min_{x \in P} d_{\mathcal{H}}(q, x) \le r$ has at least one
good map $A_{j^*}$ with $d_{\mathcal{H}}(A_{j^*} q, A_{j^*} x^*) < 2 k / K$.

## Main definitions

- `bernoulliExpect`, `bernoulliMCE`: exact finite Bernoulli($p$) expectation and deterministic
  method of conditional expectations.
- `applyGF2Mat`: linear $\mathbb{F}_2$-projection `{0, 1}^D → {0, 1}^k` given by a boolean matrix.
- `hammingDimRedFamily`: deterministic family of $M$ matrices in `{0, 1}^{k × D}` for `(P, r, K)`.

## Main results

- `bernoulliMCE_le`: deterministic MCE achieves value $\le$ exact Bernoulli($p$) expectation.
- `hammingDimRed_exists`: unconditional guarantee for `hammingDimRedFamily` (good-map majority,
  far-pair preservation, and uniform column-weight bound).
- `hammingDimRed_fixedScale`: fixed-scale $(K + 1, r)$-NN reduction from `{0, 1}^D` to
  $O(D \log D)$ low-dimensional $c_0$-ANNs in `{0, 1}^{O(\log n)}`.
-/

public section

namespace Papers.arxiv_2608_22488

open scoped BigOperators

/-! ### Finite Bernoulli expectation and Method of Conditional Expectations -/

/-- Exact expectation of `F : (Fin N → Bool) → ℝ` under i.i.d. $\mathrm{Bernoulli}(p)$ bits. -/
def bernoulliExpect : (N : ℕ) → ℝ → ((Fin N → Bool) → ℝ) → ℝ
  | 0, _, F => F Fin.elim0
  | N + 1, p, F =>
      (1 - p) * bernoulliExpect N p (fun w => F (Fin.cons false w)) +
        p * bernoulliExpect N p (fun w => F (Fin.cons true w))

/-- Deterministic Method of Conditional Expectations finding `x : Fin N → Bool` with
`F x ≤ bernoulliExpect N p F`. -/
noncomputable def bernoulliMCE : (N : ℕ) → ℝ → ((Fin N → Bool) → ℝ) → (Fin N → Bool)
  | 0, _, _ => Fin.elim0
  | N + 1, p, F => by
      classical
      let e0 := bernoulliExpect N p (fun w => F (Fin.cons false w))
      let e1 := bernoulliExpect N p (fun w => F (Fin.cons true w))
      exact if e1 < e0 then
        Fin.cons true (bernoulliMCE N p (fun w => F (Fin.cons true w)))
      else
        Fin.cons false (bernoulliMCE N p (fun w => F (Fin.cons false w)))

/-- Deterministic MCE achieves value at most the Bernoulli($p$) expectation. -/
theorem bernoulliMCE_le : ∀ (N : ℕ) {p : ℝ}, 0 ≤ p → p ≤ 1 →
    ∀ (F : (Fin N → Bool) → ℝ), F (bernoulliMCE N p F) ≤ bernoulliExpect N p F
  | 0, _, _, _, F => by
      simp only [bernoulliMCE, bernoulliExpect, le_rfl]
  | N + 1, p, hp0, hp1, F => by
      classical
      change F (if bernoulliExpect N p (fun w => F (Fin.cons true w)) <
          bernoulliExpect N p (fun w => F (Fin.cons false w)) then
          Fin.cons true (bernoulliMCE N p (fun w => F (Fin.cons true w)))
        else
          Fin.cons false (bernoulliMCE N p (fun w => F (Fin.cons false w)))) ≤
        (1 - p) * bernoulliExpect N p (fun w => F (Fin.cons false w)) +
          p * bernoulliExpect N p (fun w => F (Fin.cons true w))
      set e0 := bernoulliExpect N p (fun w => F (Fin.cons false w))
      set e1 := bernoulliExpect N p (fun w => F (Fin.cons true w))
      have ih0 := bernoulliMCE_le N hp0 hp1 (fun w => F (Fin.cons false w))
      have ih1 := bernoulliMCE_le N hp0 hp1 (fun w => F (Fin.cons true w))
      split_ifs with hlt
      · calc F (Fin.cons true (bernoulliMCE N p (fun w => F (Fin.cons true w))))
            ≤ e1 := ih1
          _ = (1 - p) * e1 + p * e1 := by ring
          _ ≤ (1 - p) * e0 + p * e1 := by nlinarith
      · push Not at hlt
        calc F (Fin.cons false (bernoulliMCE N p (fun w => F (Fin.cons false w))))
            ≤ e0 := ih0
          _ = (1 - p) * e0 + p * e0 := by ring
          _ ≤ (1 - p) * e0 + p * e1 := by nlinarith

theorem bernoulliExpect_const : ∀ (N : ℕ) (p c : ℝ),
    bernoulliExpect N p (fun _ => c) = c
  | 0, _, _ => rfl
  | N + 1, p, c => by
      simp only [bernoulliExpect, bernoulliExpect_const N p c]; ring

theorem bernoulliExpect_add : ∀ (N : ℕ) (p : ℝ) (F G : (Fin N → Bool) → ℝ),
    bernoulliExpect N p (fun x => F x + G x) = bernoulliExpect N p F + bernoulliExpect N p G
  | 0, _, _, _ => rfl
  | N + 1, p, F, G => by
      simp only [bernoulliExpect, bernoulliExpect_add N p]; ring

theorem bernoulliExpect_const_mul : ∀ (N : ℕ) (p c : ℝ) (F : (Fin N → Bool) → ℝ),
    bernoulliExpect N p (fun x => c * F x) = c * bernoulliExpect N p F
  | 0, _, _, _ => rfl
  | N + 1, p, c, F => by
      simp only [bernoulliExpect, bernoulliExpect_const_mul N p]; ring

theorem bernoulliExpect_sum {ι : Type*} (s : Finset ι) (N : ℕ) (p : ℝ)
    (F : ι → (Fin N → Bool) → ℝ) :
    bernoulliExpect N p (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, bernoulliExpect N p (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bernoulliExpect_const N p 0
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [bernoulliExpect_add, ih]

/-- Expectation of a product of single-coordinate functions factors completely. -/
theorem bernoulliExpect_prod : ∀ (N : ℕ) (p : ℝ) (g : Fin N → Bool → ℝ),
    bernoulliExpect N p (fun x => ∏ i : Fin N, g i (x i)) =
      ∏ i : Fin N, ((1 - p) * g i false + p * g i true)
  | 0, _, _ => by simp [bernoulliExpect]
  | N + 1, p, g => by
      simp only [bernoulliExpect, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [bernoulliExpect_const_mul, bernoulliExpect_const_mul,
        bernoulliExpect_prod N p (fun i => g i.succ)]
      ring

/-- Expectation of a product over pairwise disjoint index subsets factors into the product of
expectations. -/
private theorem bernoulliExpect_mul_disjoint : ∀ (N : ℕ) (p : ℝ)
    (S T : Finset (Fin N)) (_hdisj : Disjoint S T)
    (F G : (Fin N → Bool) → ℝ),
    (∀ x y : Fin N → Bool, (∀ i ∈ S, x i = y i) → F x = F y) →
    (∀ x y : Fin N → Bool, (∀ i ∈ T, x i = y i) → G x = G y) →
    bernoulliExpect N p (fun x => F x * G x) = bernoulliExpect N p F * bernoulliExpect N p G
  | 0, _, _, _, _, _, _, _, _ => rfl
  | N + 1, p, S, T, hdisj, F, G, hF, hG => by
      let S' : Finset (Fin N) := Finset.univ.filter (fun i => i.succ ∈ S)
      let T' : Finset (Fin N) := Finset.univ.filter (fun i => i.succ ∈ T)
      have hdisj' : Disjoint S' T' := by
        rw [Finset.disjoint_left]
        intro i hiS hiT
        exact Finset.disjoint_left.1 hdisj (Finset.mem_filter.1 hiS).2 (Finset.mem_filter.1 hiT).2
      have hF' : ∀ b : Bool, ∀ w₁ w₂ : Fin N → Bool, (∀ i ∈ S', w₁ i = w₂ i) →
          F (Fin.cons b w₁) = F (Fin.cons b w₂) := by
        intro b w₁ w₂ hw
        refine hF _ _ (fun i hi => ?_)
        refine Fin.cases (fun _ => rfl) (fun j hj => ?_) i hi
        exact hw j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
      have hG' : ∀ b : Bool, ∀ w₁ w₂ : Fin N → Bool, (∀ i ∈ T', w₁ i = w₂ i) →
          G (Fin.cons b w₁) = G (Fin.cons b w₂) := by
        intro b w₁ w₂ hw
        refine hG _ _ (fun i hi => ?_)
        refine Fin.cases (fun _ => rfl) (fun j hj => ?_) i hi
        exact hw j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
      simp only [bernoulliExpect]
      rw [bernoulliExpect_mul_disjoint N p S' T' hdisj' _ _ (hF' false) (hG' false),
        bernoulliExpect_mul_disjoint N p S' T' hdisj' _ _ (hF' true) (hG' true)]
      by_cases h0S : (0 : Fin (N + 1)) ∈ S
      · have h0T : (0 : Fin (N + 1)) ∉ T := Finset.disjoint_left.1 hdisj h0S
        have hGeq : ∀ w : Fin N → Bool, G (Fin.cons true w) = G (Fin.cons false w) := fun w =>
          hG _ _ (fun i hi => by
            refine Fin.cases (fun h => absurd h h0T) (fun _ _ => rfl) i hi)
        have hGe : bernoulliExpect N p (fun w => G (Fin.cons true w)) =
            bernoulliExpect N p (fun w => G (Fin.cons false w)) := by
          congr 1; ext w; exact hGeq w
        rw [hGe]; ring
      · have hFeq : ∀ w : Fin N → Bool, F (Fin.cons true w) = F (Fin.cons false w) := fun w =>
          hF _ _ (fun i hi => by
            refine Fin.cases (fun h => absurd h h0S) (fun _ _ => rfl) i hi)
        have hFe : bernoulliExpect N p (fun w => F (Fin.cons true w)) =
            bernoulliExpect N p (fun w => F (Fin.cons false w)) := by
          congr 1; ext w; exact hFeq w
        rw [hFe]; ring

/-- Expectation of a finite product of functions on pairwise disjoint coordinate blocks factors. -/
private theorem bernoulliExpect_finset_prod_disjoint {ι : Type*} (I : Finset ι) (N : ℕ) (p : ℝ)
    (supp : ι → Finset (Fin N)) (hdisj : Set.PairwiseDisjoint (I : Set ι) supp)
    (F : ι → (Fin N → Bool) → ℝ)
    (hdep : ∀ a ∈ I, ∀ x y : Fin N → Bool, (∀ i ∈ supp a, x i = y i) → F a x = F a y) :
    bernoulliExpect N p (fun x => ∏ a ∈ I, F a x) = ∏ a ∈ I, bernoulliExpect N p (F a) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using bernoulliExpect_const N p 1
  | @insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    have hdisj_at : Disjoint (supp a) (t.biUnion supp) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    have hdep_a := hdep a (Finset.mem_insert_self a t)
    have hdep_t : ∀ x y : Fin N → Bool, (∀ i ∈ t.biUnion supp, x i = y i) →
        (∏ b ∈ t, F b x) = ∏ b ∈ t, F b y := by
      intro x y hxy
      refine Finset.prod_congr rfl (fun b hb => hdep b (Finset.mem_insert_of_mem hb) x y
        (fun i hi => hxy i (Finset.mem_biUnion.2 ⟨b, hb, hi⟩)))
    rw [bernoulliExpect_mul_disjoint N p (supp a) (t.biUnion supp) hdisj_at _ _ hdep_a hdep_t]
    congr 1
    exact ih (hdisj.subset (Finset.subset_insert a t))
      (fun b hb => hdep b (Finset.mem_insert_of_mem hb))

/-- Exact piling-up lemma under i.i.d. $\mathrm{Bernoulli}(p)$ bits: for any subset `S` of `Fin N`
and real `α`, the expected value of `if (parity of x on S) = odd then α else 1` equals
`(1 + α) / 2 + (1 - α) / 2 * (1 - 2 * p) ^ S.card`. -/
private theorem bernoulliExpect_parity : ∀ (N : ℕ) (p α : ℝ) (S : Finset (Fin N)),
    bernoulliExpect N p (fun x =>
      if (S.filter (fun i => x i = true)).card % 2 = 1 then α else 1) =
    (1 + α) / 2 + (1 - α) / 2 * (1 - 2 * p) ^ S.card := by
  intro N p α S
  -- Prove the identity directly by expanding the indicator as `(1+α)/2 + (1-α)/2 * ∏ (-1)^{x_i}`.
  have hpoint : ∀ x : Fin N → Bool,
      (if (S.filter (fun i => x i = true)).card % 2 = 1 then α else 1) =
        (1 + α) / 2 + (1 - α) / 2 * ∏ i : Fin N, (if i ∈ S ∧ x i = true then (-1 : ℝ) else 1) := by
    intro x
    have hprod : ∏ i : Fin N, (if i ∈ S ∧ x i = true then (-1 : ℝ) else 1) =
        (-1 : ℝ) ^ (S.filter (fun i => x i = true)).card := by
      have h1 : ∏ i : Fin N, (if i ∈ S ∧ x i = true then (-1 : ℝ) else 1) =
          ∏ _i ∈ S.filter (fun i => x i = true), (-1 : ℝ) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        congr 1
        ext i; simp [Finset.mem_filter]
      rw [h1, Finset.prod_const]
    rw [hprod]
    rcases Nat.mod_two_eq_zero_or_one (S.filter (fun i => x i = true)).card with h0 | h1
    · have heven : Even (S.filter (fun i => x i = true)).card := Nat.even_iff.2 h0
      simp only [h0, zero_ne_one, ↓reduceIte, Even.neg_one_pow heven]; ring
    · have hodd : Odd (S.filter (fun i => x i = true)).card := Nat.odd_iff.2 h1
      simp only [h1, ↓reduceIte, Odd.neg_one_pow hodd]; ring
  simp_rw [hpoint]
  rw [bernoulliExpect_add, bernoulliExpect_const, bernoulliExpect_const_mul,
    bernoulliExpect_prod N p (fun i b => if i ∈ S ∧ b = true then (-1 : ℝ) else 1)]
  congr 2
  have hprod_S : ∏ i : Fin N,
      ((1 - p) * (if i ∈ S ∧ false = true then (-1 : ℝ) else 1) +
        p * (if i ∈ S ∧ true = true then (-1 : ℝ) else 1)) =
      ∏ _i ∈ S, (1 - 2 * p) := by
    have hsimp : ∀ i : Fin N,
        ((1 - p) * (if i ∈ S ∧ false = true then (-1 : ℝ) else 1) +
          p * (if i ∈ S ∧ true = true then (-1 : ℝ) else 1)) =
        if i ∈ S then 1 - 2 * p else 1 := by
      intro i
      by_cases hi : i ∈ S
      · simp [hi]; ring
      · simp [hi]
    rw [Finset.prod_congr rfl (fun i _ => hsimp i), Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1; ext i; simp
  rw [hprod_S, Finset.prod_const]

/-! ### $\mathbb{F}_2$-linear Hamming projections and deterministic MCE construction -/

/-- Apply a boolean `k × D` matrix over $\mathbb{F}_2$ to `x ∈ {0, 1}^D`, returning a vector in
`HammingCube k` whose `t`-th bit is the parity of `{a | A t a = true ∧ x a = true}`. -/
def applyGF2Mat {k D : ℕ} (A : Fin k → Fin D → Bool) (x : HammingCube D) : HammingCube k :=
  Hamming.toHamming (fun t : Fin k =>
    decide ((Finset.univ.filter (fun a : Fin D =>
      A t a = true ∧ Hamming.ofHamming x a = true)).card % 2 = 1))

/-- Column weight of coordinate `a` in matrix `A`: number of rows `t` with `A t a = true`. -/
def colWeight {k D : ℕ} (A : Fin k → Fin D → Bool) (a : Fin D) : ℕ :=
  (Finset.univ.filter (fun t : Fin k => A t a = true)).card

/-- Linearity of `applyGF2Mat`: bit `t` differs on `x, y` iff the parity of `A t` over the
difference set `{a | x a ≠ y a}` is odd. -/
theorem applyGF2Mat_ne_iff {k D : ℕ} (A : Fin k → Fin D → Bool) (x y : HammingCube D) (t : Fin k) :
    Hamming.ofHamming (applyGF2Mat A x) t ≠ Hamming.ofHamming (applyGF2Mat A y) t ↔
      (Finset.univ.filter (fun a : Fin D =>
        A t a = true ∧ Hamming.ofHamming x a ≠ Hamming.ofHamming y a)).card % 2 = 1 := by
  simp only [applyGF2Mat, Hamming.ofHamming_toHamming, ne_eq, decide_eq_decide]
  set Sx := Finset.univ.filter (fun a : Fin D => A t a = true ∧ Hamming.ofHamming x a = true)
  set Sy := Finset.univ.filter (fun a : Fin D => A t a = true ∧ Hamming.ofHamming y a = true)
  set Sxy := Finset.univ.filter (fun a : Fin D =>
    A t a = true ∧ Hamming.ofHamming x a = true ∧ Hamming.ofHamming y a = true)
  set Sdiff := Finset.univ.filter (fun a : Fin D =>
    A t a = true ∧ Hamming.ofHamming x a ≠ Hamming.ofHamming y a)
  have h1 : Sdiff = (Sx \ Sxy) ∪ (Sy \ Sxy) := by
    ext a
    simp only [Sdiff, Sx, Sy, Sxy, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    cases hx : Hamming.ofHamming x a <;> cases hy : Hamming.ofHamming y a <;>
      cases hA : A t a <;> simp
  have hdisj : Disjoint (Sx \ Sxy) (Sy \ Sxy) := by
    rw [Finset.disjoint_left]
    intro a hax hay
    have h1x := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hax).1).2
    have h1y := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hay).1).2
    have hnot := (Finset.mem_sdiff.1 hax).2
    exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ a, h1x.1, h1x.2, h1y.2⟩)
  have hsubx : Sxy ⊆ Sx := fun a ha => by
    have h := (Finset.mem_filter.1 ha).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ a, h.1, h.2.1⟩
  have hsuby : Sxy ⊆ Sy := fun a ha => by
    have h := (Finset.mem_filter.1 ha).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ a, h.1, h.2.2⟩
  have hcard : Sdiff.card = (Sx.card - Sxy.card) + (Sy.card - Sxy.card) := by
    rw [h1, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hsubx,
      Finset.card_sdiff_of_subset hsuby]
  have hle_x : Sxy.card ≤ Sx.card := Finset.card_le_card hsubx
  have hle_y : Sxy.card ≤ Sy.card := Finset.card_le_card hsuby
  omega

/-- The projected Hamming distance is bounded by the sum of column weights over differing
coordinates. -/
theorem hammingDist_applyGF2Mat_le {k D : ℕ} (A : Fin k → Fin D → Bool) (x y : HammingCube D) :
    hammingDist (Hamming.ofHamming (applyGF2Mat A x)) (Hamming.ofHamming (applyGF2Mat A y)) ≤
      ∑ a ∈ Finset.univ.filter (fun a : Fin D => Hamming.ofHamming x a ≠ Hamming.ofHamming y a),
        colWeight A a := by
  unfold hammingDist colWeight
  set Δ := Finset.univ.filter (fun a : Fin D => Hamming.ofHamming x a ≠ Hamming.ofHamming y a)
  have hsub : Finset.univ.filter (fun t : Fin k =>
        Hamming.ofHamming (applyGF2Mat A x) t ≠ Hamming.ofHamming (applyGF2Mat A y) t) ⊆
      Δ.biUnion (fun a => Finset.univ.filter (fun t : Fin k => A t a = true)) := by
    intro t ht
    have hodd := (applyGF2Mat_ne_iff A x y t).1 (Finset.mem_filter.1 ht).2
    have hne : (Finset.univ.filter (fun a : Fin D =>
        A t a = true ∧ Hamming.ofHamming x a ≠ Hamming.ofHamming y a)).Nonempty :=
      Finset.card_pos.1 (by omega)
    obtain ⟨a, ha⟩ := hne
    have ha' := (Finset.mem_filter.1 ha).2
    exact Finset.mem_biUnion.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, ha'.2⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ t, ha'.1⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- Target reduced Hamming dimension $k = 32 (\lfloor \log_2 n \rfloor + 2) = O(\log n)$. -/
def dimRedTargetDim (n : ℕ) : ℕ :=
  32 * (Nat.log 2 n + 2)

/-- Number of matrices $M = \lceil 4 (\lfloor \log_2 D \rfloor + 4) / (k p) \rceil + 1 =
O(D \log D)$ used in the deterministic Hamming dimension reduction when $K r < D$. -/
noncomputable def dimRedNumMats (D n r K : ℕ) : ℕ :=
  let k := dimRedTargetDim n
  let p : ℝ := 1 / (2 * (K : ℝ) * (r : ℝ))
  Nat.ceil (4 * ((Nat.log 2 D : ℝ) + 4) / ((k : ℝ) * p)) + 1

/-- `dimRedNumMats` is always strictly positive. -/
theorem dimRedNumMats_pos (D n r K : ℕ) : 0 < dimRedNumMats D n r K := by
  unfold dimRedNumMats; dsimp only; omega

theorem dimRedTargetDim_le {n : ℕ} (hn : 16 ≤ n) :
    (dimRedTargetDim n : ℝ) ≤ 48 * Real.logb 2 n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogN_ge4 : (4 : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hn_pos]
    norm_num; exact_mod_cast hn
  have hnat : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
    have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hn_pos, Real.rpow_natCast]
    exact hpow
  unfold dimRedTargetDim
  push_cast
  linarith

theorem dimRedNumMats_le {D n r K : ℕ} (hn : 16 ≤ n) (hr : 1 ≤ r) (hK : 32 ≤ K)
    (hKrD : K * r < D) :
    (dimRedNumMats D n r K : ℝ) ≤ (D : ℝ) * ((Nat.log 2 D : ℝ) + 4) + 2 := by
  unfold dimRedNumMats
  set k := dimRedTargetDim n
  set p : ℝ := 1 / (2 * (K : ℝ) * (r : ℝ))
  have hk_ge : (192 : ℝ) ≤ (k : ℝ) := by
    have h4 : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
    unfold k dimRedTargetDim
    exact_mod_cast (by omega : 192 ≤ 32 * (Nat.log 2 n + 2))
  have hp_pos : 0 < p := by positivity
  have hquot : 4 * ((Nat.log 2 D : ℝ) + 4) / ((k : ℝ) * p) ≤ (D : ℝ) * ((Nat.log 2 D : ℝ) + 4) := by
    have hEq : 4 * ((Nat.log 2 D : ℝ) + 4) / ((k : ℝ) * p) =
        (8 * (K : ℝ) * (r : ℝ) / (k : ℝ)) * ((Nat.log 2 D : ℝ) + 4) := by
      simp only [p]; field_simp [(by linarith : (k : ℝ) ≠ 0)]; ring
    rw [hEq]
    have hcoeff : 8 * (K : ℝ) * (r : ℝ) / (k : ℝ) ≤ (D : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      have hKr_lt : (K : ℝ) * (r : ℝ) < (D : ℝ) := by exact_mod_cast hKrD
      nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hceil : (Nat.ceil (4 * ((Nat.log 2 D : ℝ) + 4) / ((k : ℝ) * p)) : ℝ) ≤
      4 * ((Nat.log 2 D : ℝ) + 4) / ((k : ℝ) * p) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  push_cast
  linarith

/-- Index equivalence `Fin M × Fin k × Fin D ≃ Fin (M * k * D)` for packing `M` boolean matrices. -/
private def dimRedEquiv (M k D : ℕ) : Fin M × Fin k × Fin D ≃ Fin (M * k * D) :=
  (Equiv.prodAssoc (Fin M) (Fin k) (Fin D)).symm.trans
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin D))).trans finProdFinEquiv)

/-- Unpack a flat boolean vector in `Fin (M * k * D) → Bool` into `M` boolean `k × D` matrices. -/
private def dimRedUnpack {M k D : ℕ} (v : Fin (M * k * D) → Bool) :
    Fin M → Fin k → Fin D → Bool :=
  fun j t a => v (dimRedEquiv M k D (j, t, a))

/-- Exponential potential function minimized by `bernoulliMCE` for `hammingDimRedFamily`. -/
private noncomputable def dimRedPot {D : ℕ} (P : Finset (HammingCube D)) (r K : ℕ)
    (v : Fin (dimRedNumMats D P.card r K * dimRedTargetDim P.card * D) → Bool) : ℝ :=
  let n := P.card
  let k := dimRedTargetDim n
  let M := dimRedNumMats D n r K
  let p : ℝ := 1 / (2 * (K : ℝ) * (r : ℝ))
  let A := dimRedUnpack v
  let farPairs : Finset (HammingCube D × HammingCube D) :=
    (P ×ˢ P).filter (fun xy =>
      K * r ≤ hammingDist (Hamming.ofHamming xy.1) (Hamming.ofHamming xy.2))
  (2 / (M : ℝ)) * (∑ j : Fin M, ∑ xy ∈ farPairs,
    Real.exp ((k : ℝ) / 8 -
      (hammingDist (Hamming.ofHamming (applyGF2Mat (A j) xy.1))
        (Hamming.ofHamming (applyGF2Mat (A j) xy.2)) : ℝ))) +
  ∑ a : Fin D, Real.exp (Real.log 2 *
    ((∑ j : Fin M, (colWeight (A j) a : ℝ)) - 2 * (M : ℝ) * (k : ℝ) * p))

/-- Deterministic family of `M` matrices `Fin M → Fin k → Fin D → Bool` constructed by
`bernoulliMCE` for a dataset `P ⊆ HammingCube D` at scale `r` and far threshold `K`. -/
noncomputable def hammingDimRedFamily {D : ℕ} (P : Finset (HammingCube D)) (r K : ℕ) :
    Fin (dimRedNumMats D P.card r K) → Fin (dimRedTargetDim P.card) → Fin D → Bool :=
  let n := P.card
  let k := dimRedTargetDim n
  let M := dimRedNumMats D n r K
  let p : ℝ := 1 / (2 * (K : ℝ) * (r : ℝ))
  dimRedUnpack (bernoulliMCE (M * k * D) p (dimRedPot P r K))

/-- Deduce majority far-pair preservation and per-column weight bounds from `pot < 1`,
abstracted over the distance and column-weight maps so elaboration never unfolds `applyGF2Mat` or
`bernoulliMCE`. -/
private theorem hammingDimRed_of_pot_lt_one {α : Type*} {D M k r K : ℕ} (P : Finset α)
    (hM_pos : 1 ≤ M) (hr : 1 ≤ r) (hK : 32 ≤ K)
    (dOrig : α → α → ℕ) (dProj : Fin M → α → α → ℕ) (w : Fin M → Fin D → ℕ)
    [inst : DecidablePred (fun j : Fin M =>
      ∀ x ∈ P, ∀ y ∈ P, K * r ≤ dOrig x y → k ≤ 8 * dProj j x y)]
    (hpot : (2 / (M : ℝ)) * (∑ j : Fin M, ∑ xy ∈ (P ×ˢ P).filter (fun xy =>
        K * r ≤ dOrig xy.1 xy.2),
      Real.exp ((k : ℝ) / 8 - (dProj j xy.1 xy.2 : ℝ))) +
      ∑ a : Fin D, Real.exp (Real.log 2 *
        ((∑ j : Fin M, (w j a : ℝ)) -
          2 * (M : ℝ) * (k : ℝ) * (1 / (2 * (K : ℝ) * (r : ℝ))))) < 1) :
    let Good := @Finset.filter (Fin M) _ inst Finset.univ
    M < 2 * Good.card ∧
    ∀ a : Fin D, ((∑ j : Fin M, w j a : ℕ) : ℝ) <
      (M : ℝ) * (k : ℝ) / ((K : ℝ) * (r : ℝ)) := by
  set p : ℝ := 1 / (2 * (K : ℝ) * (r : ℝ))
  set farPairs : Finset (α × α) :=
    (P ×ˢ P).filter (fun xy => K * r ≤ dOrig xy.1 xy.2)
  have hterm1_nn : 0 ≤ (2 / (M : ℝ)) * (∑ j : Fin M, ∑ xy ∈ farPairs,
      Real.exp ((k : ℝ) / 8 - (dProj j xy.1 xy.2 : ℝ))) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)))
  have hterm2_nn : 0 ≤ ∑ a : Fin D, Real.exp (Real.log 2 *
      ((∑ j : Fin M, (w j a : ℝ)) - 2 * (M : ℝ) * (k : ℝ) * p)) :=
    Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  refine ⟨?_, ?_⟩
  · set Good := @Finset.filter (Fin M) _ inst Finset.univ
    set Bad := @Finset.filter (Fin M) _ (fun j => @instDecidableNot _ (inst j)) Finset.univ
    have hbad_ge1 : ∀ j ∈ Bad, (1 : ℝ) ≤ ∑ xy ∈ farPairs,
        Real.exp ((k : ℝ) / 8 - (dProj j xy.1 xy.2 : ℝ)) := by
      intro j hj
      have hnot := (Finset.mem_filter.1 hj).2
      push Not at hnot
      obtain ⟨x, hx, y, hy, hfar, hlt⟩ := hnot
      have hxy : (x, y) ∈ farPairs :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hfar⟩
      have hge1 : (1 : ℝ) ≤ Real.exp ((k : ℝ) / 8 - (dProj j x y : ℝ)) := by
        rw [Real.one_le_exp_iff]
        have hlt_r : 8 * (dProj j x y : ℝ) < (k : ℝ) := by exact_mod_cast hlt
        linarith
      exact hge1.trans (Finset.single_le_sum
        (f := fun xy : α × α => Real.exp ((k : ℝ) / 8 - (dProj j xy.1 xy.2 : ℝ)))
        (fun _ _ => (Real.exp_pos _).le) hxy)
    have hbad_sum : (Bad.card : ℝ) ≤ ∑ j : Fin M, ∑ xy ∈ farPairs,
        Real.exp ((k : ℝ) / 8 - (dProj j xy.1 xy.2 : ℝ)) := by
      calc (Bad.card : ℝ) = ∑ _j ∈ Bad, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ j ∈ Bad, ∑ xy ∈ farPairs, _ := Finset.sum_le_sum hbad_ge1
        _ ≤ ∑ j : Fin M, ∑ xy ∈ farPairs, _ :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ =>
              Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))
    have hbad_lt : (2 / (M : ℝ)) * (Bad.card : ℝ) < 1 := by
      have h1 := mul_le_mul_of_nonneg_left hbad_sum (by positivity : (0 : ℝ) ≤ 2 / (M : ℝ))
      linarith
    have h2bad : 2 * Bad.card < M := by
      have h1 : (2 : ℝ) * (Bad.card : ℝ) < (M : ℝ) := by
        have h := (mul_lt_mul_iff_of_pos_right (by positivity : (0 : ℝ) < (M : ℝ))).2 hbad_lt
        have hM_ne : (M : ℝ) ≠ 0 := by positivity
        have hl : 2 / (M : ℝ) * (Bad.card : ℝ) * (M : ℝ) = 2 * (Bad.card : ℝ) := by
          field_simp [hM_ne]
        linarith
      exact_mod_cast h1
    have hpart := @Finset.card_filter_add_card_filter_not (Fin M)
      (Finset.univ : Finset (Fin M)) _ inst (fun j => @instDecidableNot _ (inst j))
    simp only [Finset.card_univ, Fintype.card_fin] at hpart
    change Good.card + Bad.card = M at hpart
    omega
  · intro a
    have hcol_lt1 : Real.exp (Real.log 2 *
        ((∑ j : Fin M, (w j a : ℝ)) - 2 * (M : ℝ) * (k : ℝ) * p)) < 1 := by
      have hle := Finset.single_le_sum (f := fun a' : Fin D => Real.exp (Real.log 2 *
          ((∑ j : Fin M, (w j a' : ℝ)) - 2 * (M : ℝ) * (k : ℝ) * p)))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ a)
      linarith
    rw [Real.exp_lt_one_iff] at hcol_lt1
    have hneg : (∑ j : Fin M, (w j a : ℝ)) - 2 * (M : ℝ) * (k : ℝ) * p < 0 :=
      neg_of_mul_neg_right hcol_lt1 (Real.log_pos (by norm_num)).le
    have h2p : 2 * (M : ℝ) * (k : ℝ) * p = (M : ℝ) * (k : ℝ) / ((K : ℝ) * (r : ℝ)) := by
      simp only [p]; field_simp [(by positivity : (K : ℝ) ≠ 0), (by positivity : (r : ℝ) ≠ 0)]
    rw [Nat.cast_sum]
    linarith

/-- Per-pair far-distance exponential moment bound under i.i.d. $\mathrm{Bernoulli}(p)$ matrices. -/
private theorem hammingDimRed_exp_far {D M k r K : ℕ} (hr : 1 ≤ r) (hK : 32 ≤ K)
    (j : Fin M) (x y : HammingCube D)
    (hfar : K * r ≤ hammingDist (Hamming.ofHamming x) (Hamming.ofHamming y)) :
    let p : ℝ := 1 / (2 * (K : ℝ) * (r : ℝ))
    bernoulliExpect (M * k * D) p (fun v =>
      Real.exp ((k : ℝ) / 8 -
        (hammingDist (Hamming.ofHamming (applyGF2Mat (dimRedUnpack v j) x))
          (Hamming.ofHamming (applyGF2Mat (dimRedUnpack v j) y)) : ℝ))) ≤
    Real.exp (-(k : ℝ) / 16) := by
  let p : ℝ := 1 / (2 * (K : ℝ) * (r : ℝ))
  let e := dimRedEquiv M k D
  have hp1 : p ≤ 1 / 64 := by
    simp only [p]
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    have hK_r : (32 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hr_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  set Δ : Finset (Fin D) :=
    Finset.univ.filter (fun a : Fin D => Hamming.ofHamming x a ≠ Hamming.ofHamming y a)
  have hΔ_card : K * r ≤ Δ.card := hfar
  have hrew : ∀ v : Fin (M * k * D) → Bool,
      Real.exp ((k : ℝ) / 8 -
        (hammingDist (Hamming.ofHamming (applyGF2Mat (dimRedUnpack v j) x))
          (Hamming.ofHamming (applyGF2Mat (dimRedUnpack v j) y)) : ℝ)) =
      ∏ t : Fin k, (Real.exp (1 / 8) *
        (if ((Δ.image (fun a => e (j, t, a))).filter (fun idx => v idx = true)).card % 2 = 1
          then Real.exp (-1) else 1)) := by
    intro v
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_nat_mul]
    have hcard_eq : ∀ t : Fin k,
        ((Δ.image (fun a => e (j, t, a))).filter (fun idx => v idx = true)).card =
        (Finset.univ.filter (fun a : Fin D =>
          dimRedUnpack v j t a = true ∧ Hamming.ofHamming x a ≠ Hamming.ofHamming y a)).card := by
      intro t
      refine Finset.card_bij (fun idx hidx => (e.symm idx).2.2) (fun idx hidx => ?_)
        (fun i₁ h₁ i₂ h₂ heq => ?_) (fun a ha => ?_)
      · obtain ⟨hmem, hv⟩ := Finset.mem_filter.1 hidx
        obtain ⟨a, haΔ, rfl⟩ := Finset.mem_image.1 hmem
        simp only [Equiv.symm_apply_apply]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ a, hv, (Finset.mem_filter.1 haΔ).2⟩
      · obtain ⟨hmem₁, _⟩ := Finset.mem_filter.1 h₁
        obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.1 hmem₁
        obtain ⟨hmem₂, _⟩ := Finset.mem_filter.1 h₂
        obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.1 hmem₂
        simp only [Equiv.symm_apply_apply] at heq
        subst heq; rfl
      · have ha' := (Finset.mem_filter.1 ha).2
        refine ⟨e (j, t, a), Finset.mem_filter.2
          ⟨Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, ha'.2⟩, rfl⟩, ha'.1⟩,
          by simp⟩
    have hprod_row : ∏ t : Fin k,
          (if ((Δ.image (fun a => e (j, t, a))).filter (fun idx => v idx = true)).card % 2 = 1
            then Real.exp (-1) else 1) =
        Real.exp (-(hammingDist (Hamming.ofHamming (applyGF2Mat (dimRedUnpack v j) x))
          (Hamming.ofHamming (applyGF2Mat (dimRedUnpack v j) y)) : ℝ)) := by
      simp_rw [hcard_eq, ← applyGF2Mat_ne_iff]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
        ← Real.exp_nat_mul]
      congr 1; unfold hammingDist; ring
    rw [hprod_row, ← Real.exp_add]
    congr 1; ring
  simp_rw [hrew]
  let supp : Fin k → Finset (Fin (M * k * D)) := fun t => Δ.image (fun a => e (j, t, a))
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) supp := by
    intro t₁ _ t₂ _ ht
    change Disjoint (supp t₁) (supp t₂)
    rw [Finset.disjoint_left]
    intro idx h₁ h₂
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨a₂, _, heq⟩ := Finset.mem_image.1 h₂
    have hp := e.injective heq
    exact ht (congrArg (fun z => z.2.1) hp).symm
  have hdep : ∀ t ∈ (Finset.univ : Finset (Fin k)), ∀ v₁ v₂ : Fin (M * k * D) → Bool,
      (∀ idx ∈ supp t, v₁ idx = v₂ idx) →
      Real.exp (1 / 8) * (if ((supp t).filter (fun idx => v₁ idx = true)).card % 2 = 1
        then Real.exp (-1) else 1) =
      Real.exp (1 / 8) * (if ((supp t).filter (fun idx => v₂ idx = true)).card % 2 = 1
        then Real.exp (-1) else 1) := by
    intro t _ v₁ v₂ hv
    congr 2
    have hf : (supp t).filter (fun idx => v₁ idx = true) =
        (supp t).filter (fun idx => v₂ idx = true) := by
      refine Finset.filter_congr (fun idx hidx => ?_)
      rw [hv idx hidx]
    rw [hf]
  rw [bernoulliExpect_finset_prod_disjoint Finset.univ (M * k * D) p supp hdisj _ hdep]
  have hrow_le : ∀ t : Fin k,
      bernoulliExpect (M * k * D) p (fun v =>
        Real.exp (1 / 8) * (if ((supp t).filter (fun idx => v idx = true)).card % 2 = 1
          then Real.exp (-1) else 1)) ≤ Real.exp (-(1 / 16 : ℝ)) := by
    intro t
    rw [bernoulliExpect_const_mul, bernoulliExpect_parity]
    have hsupp_card : (supp t).card = Δ.card := by
      refine Finset.card_image_of_injective Δ (fun a₁ a₂ heq => ?_)
      exact congrArg (fun z => z.2.2) (e.injective heq)
    rw [hsupp_card]
    have h1sub_nn : 0 ≤ 1 - 2 * p := by linarith
    have hpow_le : (1 - 2 * p) ^ Δ.card ≤ Real.exp (-1) := by
      have h1 : (1 - 2 * p) ^ Δ.card ≤ Real.exp (-(2 * p)) ^ Δ.card :=
        pow_le_pow_left₀ h1sub_nn (by linarith [Real.add_one_le_exp (-(2 * p))]) Δ.card
      rw [← Real.exp_nat_mul] at h1
      refine h1.trans (Real.exp_le_exp.2 ?_)
      have h2pd : (1 : ℝ) ≤ (Δ.card : ℝ) * (2 * p) := by
        have hp0 : 0 < p := by positivity
        have hKr_r : (K : ℝ) * (r : ℝ) ≤ (Δ.card : ℝ) := by exact_mod_cast hΔ_card
        have hmul : (K : ℝ) * (r : ℝ) * (2 * p) = 1 := by
          simp only [p]; field_simp [(by positivity : (K : ℝ) ≠ 0), (by positivity : (r : ℝ) ≠ 0)]
        nlinarith
      linarith
    have hexp1 : Real.exp (-1) ≤ 0.37 := by
      rw [Real.exp_neg]
      have he := Real.exp_one_gt_d9
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    have hq_ge : (0.31 : ℝ) ≤ (1 - (1 - 2 * p) ^ Δ.card) / 2 := by linarith
    have hfac_le : (1 + Real.exp (-1)) / 2 + (1 - Real.exp (-1)) / 2 * (1 - 2 * p) ^ Δ.card ≤
        Real.exp (-0.195) := by
      have hrew2 : (1 + Real.exp (-1)) / 2 + (1 - Real.exp (-1)) / 2 * (1 - 2 * p) ^ Δ.card =
          1 - ((1 - (1 - 2 * p) ^ Δ.card) / 2) * (1 - Real.exp (-1)) := by ring
      rw [hrew2]
      have hsub : 1 - ((1 - (1 - 2 * p) ^ Δ.card) / 2) * (1 - Real.exp (-1)) ≤ 1 - 0.195 := by
        nlinarith
      exact hsub.trans (by linarith [Real.add_one_le_exp (-0.195 : ℝ)])
    calc Real.exp (1 / 8) * ((1 + Real.exp (-1)) / 2 +
          (1 - Real.exp (-1)) / 2 * (1 - 2 * p) ^ Δ.card)
        ≤ Real.exp (1 / 8) * Real.exp (-0.195) :=
          mul_le_mul_of_nonneg_left hfac_le (Real.exp_pos _).le
      _ = Real.exp (1 / 8 + -0.195) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(1 / 16 : ℝ)) := Real.exp_le_exp.2 (by norm_num)
  have hprod_le : ∏ t : Fin k,
      bernoulliExpect (M * k * D) p (fun v =>
        Real.exp (1 / 8) * (if ((supp t).filter (fun idx => v idx = true)).card % 2 = 1
          then Real.exp (-1) else 1)) ≤
      ∏ _t : Fin k, Real.exp (-(1 / 16 : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun t _ => ?_) (fun t _ => hrow_le t)
    rw [bernoulliExpect_const_mul, bernoulliExpect_parity]
    have h1 : 0 ≤ (1 - 2 * p) ^ (supp t).card := pow_nonneg (by linarith) _
    have h2 : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
    exact mul_nonneg (Real.exp_pos _).le
      (add_nonneg (by positivity) (mul_nonneg (by linarith) h1))
  refine hprod_le.trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  congr 1; ring

/-- Per-column weight exponential moment bound under i.i.d. $\mathrm{Bernoulli}(p)$ matrices. -/
private theorem hammingDimRed_exp_col {D M k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (a : Fin D) :
    bernoulliExpect (M * k * D) p (fun v =>
      Real.exp (Real.log 2 *
        ((∑ j : Fin M, (colWeight (dimRedUnpack v j) a : ℝ)) - 2 * (M : ℝ) * (k : ℝ) * p))) ≤
    Real.exp (-(0.38 : ℝ) * (M : ℝ) * (k : ℝ) * p) := by
  let e := dimRedEquiv M k D
  set colIdx : Finset (Fin (M * k * D)) :=
    (Finset.univ : Finset (Fin M × Fin k)).image (fun jt => e (jt.1, jt.2, a))
  have hcol_card : colIdx.card = M * k := by
    rw [Finset.card_image_of_injective _ (fun x y h => by
      have h' := e.injective h
      exact Prod.ext (Prod.mk.inj h').1 (Prod.mk.inj (Prod.mk.inj h').2).1)]
    simp
  have hrew : ∀ v : Fin (M * k * D) → Bool,
      Real.exp (Real.log 2 *
        ((∑ j : Fin M, (colWeight (dimRedUnpack v j) a : ℝ)) - 2 * (M : ℝ) * (k : ℝ) * p)) =
      Real.exp (-(2 * Real.log 2 * (M : ℝ) * (k : ℝ) * p)) *
        ∏ idx : Fin (M * k * D), (if idx ∈ colIdx ∧ v idx = true then (2 : ℝ) else 1) := by
    intro v
    have hsum_eq : ∑ j : Fin M, (colWeight (dimRedUnpack v j) a : ℝ) =
        ((colIdx.filter (fun idx => v idx = true)).card : ℝ) := by
      have hnat : ∑ j : Fin M, colWeight (dimRedUnpack v j) a =
          (colIdx.filter (fun idx => v idx = true)).card := by
        unfold colWeight
        have hsum_prod : ∑ j : Fin M, (Finset.univ.filter (fun t : Fin k =>
            dimRedUnpack v j t a = true)).card =
            ((Finset.univ : Finset (Fin M × Fin k)).filter (fun jt =>
              dimRedUnpack v jt.1 jt.2 a = true)).card := by
          simp only [Finset.card_filter, ← Finset.sum_product', Finset.univ_product_univ]
        rw [hsum_prod]
        refine Finset.card_bij (fun jt _ => e (jt.1, jt.2, a))
          (fun jt hjt => Finset.mem_filter.2
            ⟨Finset.mem_image.2 ⟨jt, Finset.mem_univ jt, rfl⟩, (Finset.mem_filter.1 hjt).2⟩)
          (fun jt₁ _ jt₂ _ heq => by
            have h' := e.injective heq
            exact Prod.ext (Prod.mk.inj h').1 (Prod.mk.inj (Prod.mk.inj h').2).1)
          (fun idx hidx => by
            obtain ⟨hmem, hv⟩ := Finset.mem_filter.1 hidx
            obtain ⟨jt, _, rfl⟩ := Finset.mem_image.1 hmem
            exact ⟨jt, Finset.mem_filter.2 ⟨Finset.mem_univ jt, hv⟩, rfl⟩)
      exact_mod_cast hnat
    have hprod2 : ∏ idx : Fin (M * k * D),
          (if idx ∈ colIdx ∧ v idx = true then (2 : ℝ) else 1) =
        (2 : ℝ) ^ (colIdx.filter (fun idx => v idx = true)).card := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hflt : Finset.univ.filter (fun idx : Fin (M * k * D) =>
          idx ∈ colIdx ∧ v idx = true) = colIdx.filter (fun idx => v idx = true) := by
        ext idx; simp [Finset.mem_filter]
      rw [hflt]
    rw [hsum_eq, hprod2]
    have h2pow : ∀ m : ℕ, (2 : ℝ) ^ m = Real.exp (Real.log 2 * (m : ℝ)) := fun m => by
      rw [mul_comm, ← Real.log_pow, Real.exp_log (by positivity)]
    rw [h2pow, ← Real.exp_add]
    congr 1; ring
  simp_rw [hrew]
  rw [bernoulliExpect_const_mul,
    bernoulliExpect_prod (M * k * D) p
      (fun idx b => if idx ∈ colIdx ∧ b = true then (2 : ℝ) else 1)]
  have hprod_val : ∏ idx : Fin (M * k * D),
      ((1 - p) * (if idx ∈ colIdx ∧ false = true then (2 : ℝ) else 1) +
        p * (if idx ∈ colIdx ∧ true = true then (2 : ℝ) else 1)) =
      (1 + p) ^ (M * k) := by
    have hsimp : ∀ idx : Fin (M * k * D),
        ((1 - p) * (if idx ∈ colIdx ∧ false = true then (2 : ℝ) else 1) +
          p * (if idx ∈ colIdx ∧ true = true then (2 : ℝ) else 1)) =
        if idx ∈ colIdx then 1 + p else 1 := by
      intro idx
      by_cases h : idx ∈ colIdx
      · simp [h]; ring
      · simp [h]
    rw [Finset.prod_congr rfl (fun idx _ => hsimp idx), Finset.prod_ite,
      Finset.prod_const_one, mul_one, Finset.prod_const]
    have hflt : Finset.univ.filter (fun idx => idx ∈ colIdx) = colIdx := by ext i; simp
    rw [hflt, hcol_card]
  rw [hprod_val]
  have h1p : (1 + p) ^ (M * k) ≤ Real.exp ((M : ℝ) * (k : ℝ) * p) := by
    have h1 : (1 + p) ^ (M * k) ≤ Real.exp p ^ (M * k) :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp p]) (M * k)
    rw [← Real.exp_nat_mul] at h1
    simpa [Nat.cast_mul, mul_assoc, mul_comm] using h1
  calc Real.exp (-(2 * Real.log 2 * (M : ℝ) * (k : ℝ) * p)) * (1 + p) ^ (M * k)
      ≤ Real.exp (-(2 * Real.log 2 * (M : ℝ) * (k : ℝ) * p)) *
          Real.exp ((M : ℝ) * (k : ℝ) * p) :=
        mul_le_mul_of_nonneg_left h1p (Real.exp_pos _).le
    _ = Real.exp ((1 - 2 * Real.log 2) * ((M : ℝ) * (k : ℝ) * p)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(0.38 : ℝ) * (M : ℝ) * (k : ℝ) * p) := by
        apply Real.exp_le_exp.2
        have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hmkp : 0 ≤ (M : ℝ) * (k : ℝ) * p := by positivity
        nlinarith

/-- Specialize `hammingDimRed_of_pot_lt_one` to an opaque bit-vector `v` so `hammingDimRed_spec`
never triggers kernel `whnf` unfolding of `bernoulliMCE`. -/
private theorem hammingDimRed_of_vec {D : ℕ} (P : Finset (HammingCube D))
    {r K : ℕ} (hr : 1 ≤ r) (hK : 32 ≤ K)
    (v : Fin (dimRedNumMats D P.card r K * dimRedTargetDim P.card * D) → Bool)
    (hv : dimRedPot P r K v < 1) :
    let n := P.card
    let k := dimRedTargetDim n
    let M := dimRedNumMats D n r K
    let A := dimRedUnpack v
    let Good := Finset.univ.filter (fun j : Fin M =>
      ∀ x ∈ P, ∀ y ∈ P,
        K * r ≤ hammingDist (Hamming.ofHamming x) (Hamming.ofHamming y) →
        k ≤ 8 * hammingDist (Hamming.ofHamming (applyGF2Mat (A j) x))
          (Hamming.ofHamming (applyGF2Mat (A j) y)))
    M < 2 * Good.card ∧
    ∀ a : Fin D, ((∑ j : Fin M, colWeight (A j) a : ℕ) : ℝ) <
      (M : ℝ) * (k : ℝ) / ((K : ℝ) * (r : ℝ)) := by
  have hM_pos : 1 ≤ dimRedNumMats D P.card r K := by unfold dimRedNumMats; dsimp only; omega
  exact hammingDimRed_of_pot_lt_one P hM_pos hr hK
    (fun x y => hammingDist (Hamming.ofHamming x) (Hamming.ofHamming y))
    (fun j x y => hammingDist (Hamming.ofHamming (applyGF2Mat (dimRedUnpack v j) x))
      (Hamming.ofHamming (applyGF2Mat (dimRedUnpack v j) y)))
    (fun j a => colWeight (dimRedUnpack v j) a) hv

/-- Main theorem of deterministic Hamming dimension reduction (`Indyk00`, `AIR19` Section 3):
when `n ≥ 16`, `r ≥ 1`, `K ≥ 32`, and `K * r < D`, `hammingDimRedFamily P r K` satisfies:
1. Every coordinate column `a : Fin D` has total weight `< 2 * M * k * p = M * k / (K * r)`.
2. The subset `Good` of matrices preserving all `K * r`-far pairs in `P` to distance `≥ k / 8`
   has size `> M / 2`. -/
theorem hammingDimRed_spec {D : ℕ} (P : Finset (HammingCube D)) (hn : 16 ≤ P.card)
    {r K : ℕ} (hr : 1 ≤ r) (hK : 32 ≤ K) (hKrD : K * r < D) :
    let n := P.card
    let k := dimRedTargetDim n
    let M := dimRedNumMats D n r K
    let A := hammingDimRedFamily P r K
    let Good := Finset.univ.filter (fun j : Fin M =>
      ∀ x ∈ P, ∀ y ∈ P,
        K * r ≤ hammingDist (Hamming.ofHamming x) (Hamming.ofHamming y) →
        k ≤ 8 * hammingDist (Hamming.ofHamming (applyGF2Mat (A j) x))
          (Hamming.ofHamming (applyGF2Mat (A j) y)))
    M < 2 * Good.card ∧
    ∀ a : Fin D, ((∑ j : Fin M, colWeight (A j) a : ℕ) : ℝ) <
      (M : ℝ) * (k : ℝ) / ((K : ℝ) * (r : ℝ)) := by
  set n := P.card
  set k := dimRedTargetDim n
  set M := dimRedNumMats D n r K
  set p : ℝ := 1 / (2 * (K : ℝ) * (r : ℝ))
  have hD_pos : 1 ≤ D := by nlinarith
  have hk_pos : 0 < k := by unfold k dimRedTargetDim; omega
  have hM_pos : 1 ≤ M := by unfold M dimRedNumMats; dsimp only; omega
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 / 64 := by
    simp only [p]
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    have hK_r : (32 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hr_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hp_le1 : p ≤ 1 := by linarith
  let farPairs : Finset (HammingCube D × HammingCube D) :=
    (P ×ˢ P).filter (fun xy =>
      K * r ≤ hammingDist (Hamming.ofHamming xy.1) (Hamming.ofHamming xy.2))
  -- Step 1: Bound the initial Bernoulli expectation `bernoulliExpect (M * k * D) p ... < 1`.
  have hpot_lt1 : dimRedPot P r K (bernoulliMCE (M * k * D) p (dimRedPot P r K)) < 1 := by
    refine lt_of_le_of_lt (bernoulliMCE_le (M * k * D) hp0.le hp_le1 (dimRedPot P r K)) ?_
    unfold dimRedPot
    dsimp only
    rw [bernoulliExpect_add, bernoulliExpect_const_mul, bernoulliExpect_sum, bernoulliExpect_sum]
    have hpart1 : (2 / (M : ℝ)) * (∑ j : Fin M,
        bernoulliExpect (M * k * D) p (fun v => ∑ xy ∈ farPairs,
          Real.exp ((k : ℝ) / 8 -
            (hammingDist (Hamming.ofHamming (applyGF2Mat (dimRedUnpack v j) xy.1))
              (Hamming.ofHamming (applyGF2Mat (dimRedUnpack v j) xy.2)) : ℝ)))) < 1 / 2 := by
      have hinner : ∀ j : Fin M,
          bernoulliExpect (M * k * D) p (fun v => ∑ xy ∈ farPairs,
            Real.exp ((k : ℝ) / 8 -
              (hammingDist (Hamming.ofHamming (applyGF2Mat (dimRedUnpack v j) xy.1))
                (Hamming.ofHamming (applyGF2Mat (dimRedUnpack v j) xy.2)) : ℝ))) ≤
          (n : ℝ) ^ 2 * Real.exp (-(k : ℝ) / 16) := by
        intro j
        rw [bernoulliExpect_sum]
        calc ∑ xy ∈ farPairs, bernoulliExpect (M * k * D) p _
            ≤ ∑ _xy ∈ farPairs, Real.exp (-(k : ℝ) / 16) :=
              Finset.sum_le_sum (fun xy hxy =>
                hammingDimRed_exp_far hr hK j xy.1 xy.2 (Finset.mem_filter.1 hxy).2)
          _ = (farPairs.card : ℝ) * Real.exp (-(k : ℝ) / 16) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) ^ 2 * Real.exp (-(k : ℝ) / 16) := by
              have hcard : farPairs.card ≤ n * n :=
                (Finset.card_filter_le _ _).trans (by simp [Finset.card_product, n])
              have hcard_r : (farPairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
                have : (farPairs.card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hcard
                linarith [sq (n : ℝ)]
              exact mul_le_mul_of_nonneg_right hcard_r (Real.exp_pos _).le
      have hsum_le : (2 / (M : ℝ)) * (∑ j : Fin M, bernoulliExpect (M * k * D) p (fun v =>
            ∑ xy ∈ farPairs, Real.exp ((k : ℝ) / 8 -
              (hammingDist (Hamming.ofHamming (applyGF2Mat (dimRedUnpack v j) xy.1))
                (Hamming.ofHamming (applyGF2Mat (dimRedUnpack v j) xy.2)) : ℝ)))) ≤
          2 * ((n : ℝ) ^ 2 * Real.exp (-(k : ℝ) / 16)) := by
        have h1 : (∑ j : Fin M, bernoulliExpect (M * k * D) p (fun v => ∑ xy ∈ farPairs,
            Real.exp ((k : ℝ) / 8 -
              (hammingDist (Hamming.ofHamming (applyGF2Mat (dimRedUnpack v j) xy.1))
                (Hamming.ofHamming (applyGF2Mat (dimRedUnpack v j) xy.2)) : ℝ)))) ≤
            (M : ℝ) * ((n : ℝ) ^ 2 * Real.exp (-(k : ℝ) / 16)) := by
          calc _ ≤ ∑ _j : Fin M, ((n : ℝ) ^ 2 * Real.exp (-(k : ℝ) / 16)) :=
                Finset.sum_le_sum (fun j _ => hinner j)
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / (M : ℝ))
        have hM_ne : (M : ℝ) ≠ 0 := by positivity
        have hcancel : (2 / (M : ℝ)) * ((M : ℝ) * ((n : ℝ) ^ 2 * Real.exp (-(k : ℝ) / 16))) =
            2 * ((n : ℝ) ^ 2 * Real.exp (-(k : ℝ) / 16)) := by field_simp [hM_ne]
        linarith
      refine hsum_le.trans_lt ?_
      have hn_lt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
      have hnsq_lt : (n : ℝ) ^ 2 < Real.exp (2 * (Nat.log 2 n : ℝ) + 2) := by
        have h1 : (n : ℝ) ^ 2 < ((2 : ℝ) ^ (Nat.log 2 n + 1)) ^ 2 :=
          pow_lt_pow_left₀ hn_lt (Nat.cast_nonneg n) (by norm_num)
        have h2 : ((2 : ℝ) ^ (Nat.log 2 n + 1)) ^ 2 =
            Real.exp ((2 * (Nat.log 2 n : ℝ) + 2) * Real.log 2) := by
          rw [← pow_mul, ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ _), Real.log_pow]
          congr 1; push_cast; ring
        rw [h2] at h1
        have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
        exact h1.trans (Real.exp_lt_exp.2 (by nlinarith))
      have hk16 : -(k : ℝ) / 16 = -(2 * (Nat.log 2 n : ℝ) + 4) := by
        unfold k dimRedTargetDim; push_cast; ring
      have hprod_lt : (n : ℝ) ^ 2 * Real.exp (-(k : ℝ) / 16) < Real.exp (-2) := by
        calc (n : ℝ) ^ 2 * Real.exp (-(k : ℝ) / 16)
            < Real.exp (2 * (Nat.log 2 n : ℝ) + 2) * Real.exp (-(2 * (Nat.log 2 n : ℝ) + 4)) := by
              rw [hk16]; exact mul_lt_mul_of_pos_right hnsq_lt (Real.exp_pos _)
          _ = Real.exp (-2) := by rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-2) < 1 / 4 := by
        rw [Real.exp_neg, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        have he := Real.exp_one_gt_d9
        rw [inv_lt_comm₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have hpart2 : (∑ a : Fin D, bernoulliExpect (M * k * D) p (fun v =>
        Real.exp (Real.log 2 *
          ((∑ j : Fin M, (colWeight (dimRedUnpack v j) a : ℝ)) -
            2 * (M : ℝ) * (k : ℝ) * p)))) < 1 / 2 := by
      have hsum_le : (∑ a : Fin D, bernoulliExpect (M * k * D) p (fun v =>
          Real.exp (Real.log 2 *
            ((∑ j : Fin M, (colWeight (dimRedUnpack v j) a : ℝ)) -
              2 * (M : ℝ) * (k : ℝ) * p)))) ≤
          (D : ℝ) * Real.exp (-(0.38 : ℝ) * (M : ℝ) * (k : ℝ) * p) := by
        calc _ ≤ ∑ _a : Fin D, Real.exp (-(0.38 : ℝ) * (M : ℝ) * (k : ℝ) * p) :=
              Finset.sum_le_sum (fun a _ => hammingDimRed_exp_col hp0.le a)
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine hsum_le.trans_lt ?_
      have hmkp_ge : 4 * ((Nat.log 2 D : ℝ) + 4) ≤ (M : ℝ) * (k : ℝ) * p := by
        have hM_ge : 4 * ((Nat.log 2 D : ℝ) + 4) / ((k : ℝ) * p) ≤ (M : ℝ) := by
          unfold M dimRedNumMats
          push_cast
          have h := Nat.le_ceil (4 * ((Nat.log 2 D : ℝ) + 4) / ((k : ℝ) * p))
          linarith
        have h := (div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) * p)).1 hM_ge
        linarith
      have hD_lt : (D : ℝ) < Real.exp (((Nat.log 2 D : ℝ) + 1) * Real.log 2) := by
        have h1 : (D : ℝ) < (2 : ℝ) ^ (Nat.log 2 D + 1) := by
          exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) D
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ _), Real.log_pow] at h1
        simpa [Nat.cast_add, Nat.cast_one] using h1
      have hlog2_lt : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
      calc (D : ℝ) * Real.exp (-(0.38 : ℝ) * (M : ℝ) * (k : ℝ) * p)
          < Real.exp (((Nat.log 2 D : ℝ) + 1) * Real.log 2) *
              Real.exp (-(0.38 : ℝ) * (M : ℝ) * (k : ℝ) * p) :=
            mul_lt_mul_of_pos_right hD_lt (Real.exp_pos _)
        _ = Real.exp (((Nat.log 2 D : ℝ) + 1) * Real.log 2 -
              0.38 * ((M : ℝ) * (k : ℝ) * p)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-2) := by
            apply Real.exp_le_exp.2
            nlinarith
        _ < 1 / 2 := by
            rw [Real.exp_neg, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            have he := Real.exp_one_gt_d9
            rw [inv_lt_comm₀ (by positivity) (by norm_num)]
            nlinarith
    linarith
  -- Step 2: Deduce both deterministic guarantees from `dimRedPot ... < 1` without unfolding
  -- `bernoulliMCE`.
  dsimp only [hammingDimRedFamily]
  exact hammingDimRed_of_vec P hr hK
    (bernoulliMCE (M * k * D) p (dimRedPot P r K)) hpot_lt1

/-- Fixed-scale reduction theorem: if `q` has a near neighbor `x ∈ P` with `d_H(q, x) ≤ r`, then
among the good matrices `j ∈ Good` of `hammingDimRedFamily P r K` (with `K ≥ 32 * c0`), there is
at least one `j` such that any `c0`-approximate nearest neighbor `p_j ∈ P` in the projected space
`applyGF2Mat (A j)` satisfies `d_H(q, p_j) ≤ (K + 1) * r`. -/
theorem hammingDimRed_fixedScale_hit {D : ℕ} (P : Finset (HammingCube D)) (hn : 16 ≤ P.card)
    {r K : ℕ} {c0 : ℝ} (hr : 1 ≤ r) (hc0 : 1 ≤ c0) (hK32 : 32 ≤ K)
    (hKc0 : 32 * c0 ≤ (K : ℝ)) (hKrD : K * r < D)
    {q x : HammingCube D} (hx : x ∈ P)
    (hqx : hammingDist (Hamming.ofHamming q) (Hamming.ofHamming x) ≤ r) :
    let M := dimRedNumMats D P.card r K
    let A := hammingDimRedFamily P r K
    ∃ j : Fin M, ∀ y ∈ P,
      (hammingDist (Hamming.ofHamming (applyGF2Mat (A j) q))
          (Hamming.ofHamming (applyGF2Mat (A j) y)) : ℝ) ≤
        c0 * (hammingDist (Hamming.ofHamming (applyGF2Mat (A j) q))
          (Hamming.ofHamming (applyGF2Mat (A j) x)) : ℝ) →
      hammingDist (Hamming.ofHamming q) (Hamming.ofHamming y) ≤ (K + 1) * r := by
  classical
  set n := P.card
  set k := dimRedTargetDim n
  set M := dimRedNumMats D n r K
  set A := hammingDimRedFamily P r K
  obtain ⟨hgood_maj, hcol⟩ := hammingDimRed_spec P hn hr hK32 hKrD
  set Good := Finset.univ.filter (fun j : Fin M =>
    ∀ u ∈ P, ∀ v ∈ P,
      K * r ≤ hammingDist (Hamming.ofHamming u) (Hamming.ofHamming v) →
      k ≤ 8 * hammingDist (Hamming.ofHamming (applyGF2Mat (A j) u))
        (Hamming.ofHamming (applyGF2Mat (A j) v)))
  have hM_pos : 1 ≤ M := by unfold M dimRedNumMats; dsimp only; omega
  have hgood_pos : 0 < Good.card := by omega
  -- Sum `d_H(A_j q, A_j x)` over `j ∈ Good` and apply pigeonhole!
  set Δ := Finset.univ.filter (fun a : Fin D => Hamming.ofHamming q a ≠ Hamming.ofHamming x a)
  have hsum_le : (∑ j ∈ Good, (hammingDist (Hamming.ofHamming (applyGF2Mat (A j) q))
      (Hamming.ofHamming (applyGF2Mat (A j) x)) : ℝ)) ≤
      (M : ℝ) * (k : ℝ) / (K : ℝ) := by
    calc ∑ j ∈ Good, (hammingDist (Hamming.ofHamming (applyGF2Mat (A j) q))
            (Hamming.ofHamming (applyGF2Mat (A j) x)) : ℝ)
        ≤ ∑ j : Fin M, (hammingDist (Hamming.ofHamming (applyGF2Mat (A j) q))
            (Hamming.ofHamming (applyGF2Mat (A j) x)) : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
      _ ≤ ∑ j : Fin M, ∑ a ∈ Δ, (colWeight (A j) a : ℝ) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          exact_mod_cast hammingDist_applyGF2Mat_le (A j) q x
      _ = ∑ a ∈ Δ, ((∑ j : Fin M, colWeight (A j) a : ℕ) : ℝ) := by
          rw [Finset.sum_comm]; simp [Nat.cast_sum]
      _ ≤ ∑ _a ∈ Δ, ((M : ℝ) * (k : ℝ) / ((K : ℝ) * (r : ℝ))) :=
          Finset.sum_le_sum (fun a _ => (hcol a).le)
      _ = (Δ.card : ℝ) * ((M : ℝ) * (k : ℝ) / ((K : ℝ) * (r : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (r : ℝ) * ((M : ℝ) * (k : ℝ) / ((K : ℝ) * (r : ℝ))) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hqx) (by positivity)
      _ = (M : ℝ) * (k : ℝ) / (K : ℝ) := by
          field_simp [(by positivity : (r : ℝ) ≠ 0), (by positivity : (K : ℝ) ≠ 0)]
  have hex_good : ∃ j ∈ Good,
      (hammingDist (Hamming.ofHamming (applyGF2Mat (A j) q))
        (Hamming.ofHamming (applyGF2Mat (A j) x)) : ℝ) < (2 * (k : ℝ)) / (K : ℝ) := by
    by_contra hall
    push Not at hall
    have hge : (Good.card : ℝ) * ((2 * (k : ℝ)) / (K : ℝ)) ≤
        ∑ j ∈ Good, (hammingDist (Hamming.ofHamming (applyGF2Mat (A j) q))
          (Hamming.ofHamming (applyGF2Mat (A j) x)) : ℝ) := by
      calc (Good.card : ℝ) * ((2 * (k : ℝ)) / (K : ℝ))
          = ∑ _j ∈ Good, ((2 * (k : ℝ)) / (K : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hall
    have hM_lt : (M : ℝ) < 2 * (Good.card : ℝ) := by exact_mod_cast hgood_maj
    have hk_pos : (0 : ℝ) < (k : ℝ) := by unfold k dimRedTargetDim; positivity
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hstrict : (M : ℝ) * (k : ℝ) / (K : ℝ) < (Good.card : ℝ) * (2 * (k : ℝ) / (K : ℝ)) := by
      have h1 := mul_lt_mul_of_pos_right hM_lt (div_pos hk_pos hK_pos)
      linarith [show (2 * (Good.card : ℝ)) * ((k : ℝ) / (K : ℝ)) =
        (Good.card : ℝ) * (2 * (k : ℝ) / (K : ℝ)) by ring,
        show (M : ℝ) * ((k : ℝ) / (K : ℝ)) = (M : ℝ) * (k : ℝ) / (K : ℝ) by ring]
    linarith
  obtain ⟨j, hjGood, hj_small⟩ := hex_good
  refine ⟨j, fun y hy happrox => ?_⟩
  have htri_k : (hammingDist (Hamming.ofHamming (applyGF2Mat (A j) x))
      (Hamming.ofHamming (applyGF2Mat (A j) y)) : ℝ) < (k : ℝ) / 8 := by
    have h1 : hammingDist (Hamming.ofHamming (applyGF2Mat (A j) x))
        (Hamming.ofHamming (applyGF2Mat (A j) y)) ≤
        hammingDist (Hamming.ofHamming (applyGF2Mat (A j) q))
          (Hamming.ofHamming (applyGF2Mat (A j) x)) +
        hammingDist (Hamming.ofHamming (applyGF2Mat (A j) q))
          (Hamming.ofHamming (applyGF2Mat (A j) y)) := by
      rw [hammingDist_comm (Hamming.ofHamming (applyGF2Mat (A j) q))]
      exact hammingDist_triangle _ _ _
    have h1r : (hammingDist (Hamming.ofHamming (applyGF2Mat (A j) x))
        (Hamming.ofHamming (applyGF2Mat (A j) y)) : ℝ) ≤
        (hammingDist (Hamming.ofHamming (applyGF2Mat (A j) q))
          (Hamming.ofHamming (applyGF2Mat (A j) x)) : ℝ) +
        (hammingDist (Hamming.ofHamming (applyGF2Mat (A j) q))
          (Hamming.ofHamming (applyGF2Mat (A j) y)) : ℝ) := by exact_mod_cast h1
    have hsum_c : (1 + c0) * (2 * (k : ℝ) / (K : ℝ)) ≤ (k : ℝ) / 8 := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [show (1 + c0) * (2 * (k : ℝ) / (K : ℝ)) = (2 * (1 + c0) * (k : ℝ)) / (K : ℝ) by ring,
        div_le_div_iff₀ hK_pos (by norm_num)]
      nlinarith
    have hlt_sum : (1 + c0) * (hammingDist (Hamming.ofHamming (applyGF2Mat (A j) q))
        (Hamming.ofHamming (applyGF2Mat (A j) x)) : ℝ) < (1 + c0) * (2 * (k : ℝ) / (K : ℝ)) :=
      mul_lt_mul_of_pos_left hj_small (by linarith)
    linarith
  have hxy_close : hammingDist (Hamming.ofHamming x) (Hamming.ofHamming y) < K * r := by
    by_contra hfar
    push Not at hfar
    have hgood_j := (Finset.mem_filter.1 hjGood).2 x hx y hy hfar
    have hge : (k : ℝ) ≤ 8 * (hammingDist (Hamming.ofHamming (applyGF2Mat (A j) x))
        (Hamming.ofHamming (applyGF2Mat (A j) y)) : ℝ) := by exact_mod_cast hgood_j
    linarith
  have htri_D := hammingDist_triangle (Hamming.ofHamming q) (Hamming.ofHamming x)
    (Hamming.ofHamming y)
  have hmul : (K + 1) * r = K * r + r := by ring
  omega

end Papers.arxiv_2608_22488
