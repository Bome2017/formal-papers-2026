module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joanna Horbaczewska, Radosław Opoka,
   Łukasz Pawelec, "Dimension of the accumulation set of any hair for the exponential map",
   arXiv:2608.16445, https://arxiv.org/abs/2608.16445. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16445.MidLevelCovering

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Multi-Level Coverings (`\mathcal{F}_{\mathbf{c}}^n`) and Inductive Estimates

This module formalizes the inductive multi-level covering families
$\mathcal{F}_{\mathbf{c}}^n = \mathcal{R}_{\mathbf{c}}^n \cup \mathcal{L}_{\mathbf{c}}^n \cup
\mathcal{M}_{\mathbf{c}}^n$ for every $n \ge 1$ (`n = m + 1`) and their inductive diameter and
$(1 + \delta)$-sum estimates from Subsections 3.5--3.6 (`lines 903--1006`) of `arXiv:2608.16445`:

* `rightLevelSliceIndex` / `rightLevelSliceCell`, `leftLevelSliceIndex` / `leftLevelSliceCell`,
  `midLevelCell`, `stageIndex` / `stageCell` (at stage `m`, representing level `n = m + 1`), and
  `levelNIndex` / `levelNCell` (representing $\mathcal{F}_{\mathbf{c}}^n$ for $n \ge 1$).
* `instCountableRightLevelSliceIndex`: countable index types at every level.
* `levelNCell_isBounded` and `levelNCell_diam_le`: every cell in $\mathcal{F}_{\mathbf{c}}^n$
  is bounded with $\mathrm{diam}(Q) \le (1/2)^n$.
* `goodItinerarySet_subset_iUnion_levelNCell`: $\Lambda_{\mathbf{c}}^{\mathrm{good}} \subseteq
  \bigcup \mathcal{F}_{\mathbf{c}}^n$ for every $n \ge 1$.
* `tsum_levelNCell_le`: under the threshold `\eqref{ineq:<<1}`,
  $\sum_{Q \in \mathcal{F}_{\mathbf{c}}^n} (\mathrm{diam}\, Q)^{1 + \delta} \le 1$ for every
  $n \ge 1$.

## Source correspondence

In `final.tex` (`arXiv:2608.16445`, Subsections 3.5--3.6):

* Lines 903--945: `rightLevelSliceCell`, `leftLevelSliceCell`, `midLevelCell`, `levelNCell`.
* Lines 947--1006: `levelNCell_diam_le`, `goodItinerarySet_subset_iUnion_levelNCell`,
  `tsum_levelNCell_le`.
-/

public section

namespace Papers.arxiv_2608_16445

open Complex Metric Set Filter Topology

/-! ### Stage Radii, Index Types, and Inductive Cell Construction -/

/-- Stage diameter bound $B e^{-l} (1/2)^m$ on right-strip cells at stage $m$ (level $m + 1$). -/
noncomputable def stageRightRadius (M : ℝ) (m : ℕ) (l : {l : ℤ // ⌊M⌋ ≤ l}) : ℝ :=
  constB * Real.exp (-(l.1 : ℝ)) * (1 / 2 : ℝ) ^ m

lemma stageRightRadius_def (M : ℝ) (m : ℕ) (l : {l : ℤ // ⌊M⌋ ≤ l}) :
    stageRightRadius M m l = constB * Real.exp (-(l.1 : ℝ)) * (1 / 2 : ℝ) ^ m := by
  unfold stageRightRadius; rfl

lemma stageRightRadius_pos (M : ℝ) (m : ℕ) (l : {l : ℤ // ⌊M⌋ ≤ l}) :
    0 < stageRightRadius M m l := by
  rw [stageRightRadius_def]; have := constB_pos; positivity

lemma stageRightRadius_le_strip (M : ℝ) (m : ℕ) (l : {l : ℤ // ⌊M⌋ ≤ l}) :
    stageRightRadius M m l ≤ constB * Real.exp (-(l.1 : ℝ)) := by
  rw [stageRightRadius_def]
  have := constB_pos
  have hpow : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc constB * Real.exp (-(l.1 : ℝ)) * (1 / 2 : ℝ) ^ m
      ≤ constB * Real.exp (-(l.1 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = constB * Real.exp (-(l.1 : ℝ)) := mul_one _

lemma stageRightRadius_le_top (M : ℝ) (m : ℕ) (l : {l : ℤ // ⌊M⌋ ≤ l}) :
    stageRightRadius M m l ≤ constB * Real.exp (-(⌊M⌋ : ℝ)) * (1 / 2 : ℝ) ^ m := by
  rw [stageRightRadius_def]
  have := constB_pos
  have hexp : Real.exp (-(l.1 : ℝ)) ≤ Real.exp (-(⌊M⌋ : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast l.2))
  gcongr

/-- Left-strip slice index pulling back a right-strip index family `ιR`. -/
abbrev leftSliceIndex (M : ℝ) (ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type)
    (c : Itinerary) (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) : Type :=
  Bool × (l : {l : ℤ // ⌊M⌋ ≤ l}) × ιR (shiftItinerary^[leftExitTime k.1 + 1] c) l

/-- Combined stage index built from a right-strip index family `ιR`. -/
abbrev stageTotalIndex (M : ℝ) (ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type)
    (c : Itinerary) : Type :=
  ((l : {l : ℤ // ⌊M⌋ ≤ l}) × ιR c l) ⊕
    ((k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × leftSliceIndex M ιR c k) ⊕
    midCoverIndex M c ιR (leftSliceIndex M ιR)

/-- Right-strip slice index at stage `m` (representing level `m + 1`). -/
@[expose] def rightLevelSliceIndex (M : ℝ) : ℕ → Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type
  | 0, _, _ => Bool × ℤ × Bool
  | m + 1, c, _ =>
      Bool × ℤ × Bool × stageTotalIndex M (rightLevelSliceIndex M m) (shiftItinerary c)

/-- Left-strip slice index at stage `m` (representing level `m + 1`). -/
abbrev leftLevelSliceIndex (M : ℝ) (m : ℕ) (c : Itinerary)
    (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) : Type :=
  leftSliceIndex M (rightLevelSliceIndex M m) c k

/-- Total index type at stage `m` (representing level `m + 1`). -/
abbrev stageIndex (M : ℝ) (m : ℕ) (c : Itinerary) : Type :=
  stageTotalIndex M (rightLevelSliceIndex M m) c

/-- Index type for the $n$-th level covering $\mathcal{F}_{\mathbf{c}}^n$ ($n \ge 1$). -/
abbrev levelNIndex (M : ℝ) (n : ℕ) (c : Itinerary) : Type :=
  stageIndex M (n - 1) c

instance instCountableRightLevelSliceIndex (M : ℝ) (m : ℕ) (c : Itinerary)
    (l : {l : ℤ // ⌊M⌋ ≤ l}) : Countable (rightLevelSliceIndex M m c l) := by
  induction m generalizing c l with
  | zero => dsimp [rightLevelSliceIndex]; infer_instance
  | succ m ih =>
    have := ih
    dsimp [rightLevelSliceIndex]
    infer_instance

/-- Left-strip slice cells pulling back a right-strip cell family `R`. -/
noncomputable def leftSliceCell {M : ℝ} {ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type}
    (R : (c : Itinerary) → (l : {l : ℤ // ⌊M⌋ ≤ l}) → ιR c l → Set ℂ)
    (c : Itinerary) (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)})
    (q : leftSliceIndex M ιR c k) : Set ℂ :=
  leftPullback (c 0) k.1 q.1 (R (shiftItinerary^[leftExitTime k.1 + 1] c) q.2.1 q.2.2)

lemma leftSliceCell_def {M : ℝ} {ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type}
    (R : (c : Itinerary) → (l : {l : ℤ // ⌊M⌋ ≤ l}) → ιR c l → Set ℂ)
    (c : Itinerary) (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)})
    (q : leftSliceIndex M ιR c k) :
    leftSliceCell R c k q =
      leftPullback (c 0) k.1 q.1 (R (shiftItinerary^[leftExitTime k.1 + 1] c) q.2.1 q.2.2) := by
  unfold leftSliceCell; rfl

/-- Combined stage cell family built from a right-strip cell family `R` and radius `rR`. -/
noncomputable def stageTotalCell (M : ℝ) {ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type}
    (R : (c : Itinerary) → (l : {l : ℤ // ⌊M⌋ ≤ l}) → ιR c l → Set ℂ)
    (rR : {l : ℤ // ⌊M⌋ ≤ l} → ℝ) (c : Itinerary) :
    stageTotalIndex M ιR c → Set ℂ
  | Sum.inl p => R c p.1 p.2
  | Sum.inr (Sum.inl p) => leftSliceCell R c p.1 p.2
  | Sum.inr (Sum.inr idx) => midCoverCell M c R rR (leftSliceCell R) idx

@[simp]
lemma stageTotalCell_inl (M : ℝ) {ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type}
    (R : (c : Itinerary) → (l : {l : ℤ // ⌊M⌋ ≤ l}) → ιR c l → Set ℂ)
    (rR : {l : ℤ // ⌊M⌋ ≤ l} → ℝ) (c : Itinerary)
    (p : (l : {l : ℤ // ⌊M⌋ ≤ l}) × ιR c l) :
    stageTotalCell M R rR c (Sum.inl p) = R c p.1 p.2 := by
  unfold stageTotalCell; rfl

@[simp]
lemma stageTotalCell_inr_inl (M : ℝ) {ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type}
    (R : (c : Itinerary) → (l : {l : ℤ // ⌊M⌋ ≤ l}) → ιR c l → Set ℂ)
    (rR : {l : ℤ // ⌊M⌋ ≤ l} → ℝ) (c : Itinerary)
    (p : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × leftSliceIndex M ιR c k) :
    stageTotalCell M R rR c (Sum.inr (Sum.inl p)) = leftSliceCell R c p.1 p.2 := by
  unfold stageTotalCell; rfl

@[simp]
lemma stageTotalCell_inr_inr (M : ℝ) {ιR : Itinerary → {l : ℤ // ⌊M⌋ ≤ l} → Type}
    (R : (c : Itinerary) → (l : {l : ℤ // ⌊M⌋ ≤ l}) → ιR c l → Set ℂ)
    (rR : {l : ℤ // ⌊M⌋ ≤ l} → ℝ) (c : Itinerary)
    (idx : midCoverIndex M c ιR (leftSliceIndex M ιR)) :
    stageTotalCell M R rR c (Sum.inr (Sum.inr idx)) =
      midCoverCell M c R rR (leftSliceCell R) idx := by
  unfold stageTotalCell; rfl

/-- Right-strip slice cell family at stage `m` ($\mathcal{R}_{\mathbf{c}}^{m+1}$). -/
noncomputable def rightLevelSliceCell (M : ℝ) :
    (m : ℕ) → (c : Itinerary) → (l : {l : ℤ // ⌊M⌋ ≤ l}) →
      rightLevelSliceIndex M m c l → Set ℂ
  | 0, c, l, p => rightLevelOneCell M c (l, p.1, p.2.1, p.2.2)
  | m + 1, c, l, p =>
      rightLevelOneCell M c (l, p.1, p.2.1, p.2.2.1) ∩
        Complex.exp ⁻¹'
          stageTotalCell M (rightLevelSliceCell M m) (stageRightRadius M m)
            (shiftItinerary c) p.2.2.2

/-- Left-strip slice cell family at stage `m` ($\mathcal{L}_{\mathbf{c}}^{m+1}$). -/
noncomputable def leftLevelSliceCell (M : ℝ) (m : ℕ) (c : Itinerary)
    (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) (q : leftLevelSliceIndex M m c k) : Set ℂ :=
  leftSliceCell (rightLevelSliceCell M m) c k q

/-- Middle-strip cell family at stage `m` ($\mathcal{M}_{\mathbf{c}}^{m+1}$). -/
noncomputable def midLevelCell (M : ℝ) (m : ℕ) (c : Itinerary)
    (idx : midCoverIndex M c (rightLevelSliceIndex M m) (leftLevelSliceIndex M m)) : Set ℂ :=
  midCoverCell M c (rightLevelSliceCell M m) (stageRightRadius M m)
    (leftLevelSliceCell M m) idx

/-- Cell of the `(m + 1)`-st level covering $\mathcal{F}_{\mathbf{c}}^{m+1}$. -/
noncomputable def stageCell (M : ℝ) (m : ℕ) (c : Itinerary)
    (idx : stageIndex M m c) : Set ℂ :=
  stageTotalCell M (rightLevelSliceCell M m) (stageRightRadius M m) c idx

/-- Cell of the $n$-th level covering $\mathcal{F}_{\mathbf{c}}^n$ ($n \ge 1$). -/
noncomputable def levelNCell (M : ℝ) (n : ℕ) (c : Itinerary)
    (idx : levelNIndex M n c) : Set ℂ :=
  stageCell M (n - 1) c idx

lemma levelNCell_def (M : ℝ) (n : ℕ) (c : Itinerary) (idx : levelNIndex M n c) :
    levelNCell M n c idx = stageCell M (n - 1) c idx := by
  unfold levelNCell; rfl

/-! ### Rectangle Containment, Boundedness, and Inductive Diameter Decay -/

/-- Sign bit $\sigma_0$ of a right-strip slice index at any stage $m$. -/
def rightLevelSliceSign {M : ℝ} :
    {m : ℕ} → {c : Itinerary} → {l : {l : ℤ // ⌊M⌋ ≤ l}} →
      rightLevelSliceIndex M m c l → Bool
  | 0, _, _, p => p.1
  | _ + 1, _, _, p => p.1

lemma rightLevelSliceCell_subset_halfStripRect (M : ℝ) (m : ℕ) (c : Itinerary)
    (l : {l : ℤ // ⌊M⌋ ≤ l}) (i : rightLevelSliceIndex M m c l) :
    rightLevelSliceCell M m c l i ⊆ halfStripRect l.1 (c 0) (rightLevelSliceSign i) := by
  cases m with
  | zero => exact rightLevelOneCell_subset_halfStripRect M c (l, i.1, i.2.1, i.2.2)
  | succ m =>
    exact Set.inter_subset_left.trans
      (rightLevelOneCell_subset_halfStripRect M c (l, i.1, i.2.1, i.2.2.1))

lemma rightLevelSliceCell_subset_stripRect (M : ℝ) (m : ℕ) (c : Itinerary)
    (l : {l : ℤ // ⌊M⌋ ≤ l}) (i : rightLevelSliceIndex M m c l) :
    rightLevelSliceCell M m c l i ⊆ stripRect l.1 (c 0) :=
  (rightLevelSliceCell_subset_halfStripRect M m c l i).trans
    (halfStripRect_subset_stripRect _ _ _)

lemma rightLevelSliceCell_isBounded (M : ℝ) (m : ℕ) (c : Itinerary)
    (l : {l : ℤ // ⌊M⌋ ≤ l}) (i : rightLevelSliceIndex M m c l) :
    Bornology.IsBounded (rightLevelSliceCell M m c l i) :=
  (stripRect_isBounded l.1 (c 0)).subset (rightLevelSliceCell_subset_stripRect M m c l i)

lemma leftLevelSliceCell_subset_stripRect (M : ℝ) (m : ℕ) (c : Itinerary)
    (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) (q : leftLevelSliceIndex M m c k) :
    leftLevelSliceCell M m c k q ⊆ stripRect (-k.1) (c 0) :=
  (leftPullback_subset_halfStripRect (c 0) k.1 q.1 _).trans
    (halfStripRect_subset_stripRect _ _ _)

lemma leftLevelSliceCell_isBounded (M : ℝ) (m : ℕ) (c : Itinerary)
    (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) (q : leftLevelSliceIndex M m c k) :
    Bornology.IsBounded (leftLevelSliceCell M m c k q) :=
  (stripRect_isBounded (-k.1) (c 0)).subset (leftLevelSliceCell_subset_stripRect M m c k q)

private lemma exp_neg_floor_le_inv_ten_pow_thirteen {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) :
    Real.exp (-(⌊M⌋ : ℝ)) ≤ 1 / (10 : ℝ) ^ 13 := by
  have h1 : (10000 : ℝ) ≤ (⌊M⌋ : ℝ) := real_ge_ten_thousand_of_floor_le hN_M hM le_rfl
  exact (Real.exp_le_exp.mpr (by linarith)).trans inv_exp_ten_thousand_le

private lemma stageCell_of_right_diam {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (m : ℕ)
    (hR_diam : ∀ c' l i,
      Metric.diam (rightLevelSliceCell M m c' l i) ≤ stageRightRadius M m l) :
    ∀ c idx, Bornology.IsBounded (stageCell M m c idx) ∧
      Metric.diam (stageCell M m c idx) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
  have hB := constB_pos
  have hexp13 := exp_neg_floor_le_inv_ten_pow_thirteen hN_M hM
  let C_R : ℝ := constB * Real.exp (-(⌊M⌋ : ℝ)) * (1 / 2 : ℝ) ^ m
  let rL : ℝ := 12000 * constB * Real.exp (-(⌊M⌋ : ℝ)) * (1 / 2 : ℝ) ^ m
  have hCR_le_rL : C_R ≤ rL := by
    dsimp [C_R, rL]
    have hpow : 0 ≤ constB * Real.exp (-(⌊M⌋ : ℝ)) * (1 / 2 : ℝ) ^ m := by positivity
    linarith
  have h12rL_le : 12 * rL ≤ (1 / 2 : ℝ) ^ (m + 1) := by
    rw [pow_succ']
    have hnum : 12 * (12000 * constB * Real.exp (-(⌊M⌋ : ℝ))) ≤ 1 / 2 := by
      rw [constB_def]
      have h1 := mul_le_mul_of_nonneg_left hexp13 (by norm_num : (0 : ℝ) ≤ 12 * (12000 * 7))
      linarith
    calc 12 * rL
        = (12 * (12000 * constB * Real.exp (-(⌊M⌋ : ℝ)))) * (1 / 2 : ℝ) ^ m := by
          dsimp [rL]; ring
      _ ≤ (1 / 2) * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hnum (by positivity)
  have hrL_le : rL ≤ (1 / 2 : ℝ) ^ (m + 1) := by
    have : rL ≤ 12 * rL := by linarith
    exact this.trans h12rL_le
  have hCR_le : C_R ≤ (1 / 2 : ℝ) ^ (m + 1) := hCR_le_rL.trans hrL_le
  intro c idx
  rcases idx with ⟨l, i⟩ | ⟨k, q⟩ | idx
  · refine ⟨rightLevelSliceCell_isBounded M m c l i, ?_⟩
    exact (hR_diam c l i).trans ((stageRightRadius_le_top M m l).trans hCR_le)
  · refine ⟨leftLevelSliceCell_isBounded M m c k q, ?_⟩
    have hlp := leftPullback_diam_le_mul_diam hN_M hM (c 0) k.2 q.1
      (rightLevelSliceCell_isBounded M m _ q.2.1 q.2.2)
    have htop := (hR_diam _ q.2.1 q.2.2).trans (stageRightRadius_le_top M m q.2.1)
    calc Metric.diam (stageCell M m c (Sum.inr (Sum.inl ⟨k, q⟩)))
        = Metric.diam (leftLevelSliceCell M m c k q) := rfl
      _ ≤ 12000 * Metric.diam (rightLevelSliceCell M m _ q.2.1 q.2.2) := hlp
      _ ≤ 12000 * C_R := mul_le_mul_of_nonneg_left htop (by norm_num)
      _ = rL := by dsimp [C_R, rL]; ring
      _ ≤ (1 / 2 : ℝ) ^ (m + 1) := hrL_le
  · have hL_diam : ∀ c' k j, Metric.diam (leftLevelSliceCell M m c' k j) ≤ rL := by
      intro c' k j
      have hlp := leftPullback_diam_le_mul_diam hN_M hM (c' 0) k.2 j.1
        (rightLevelSliceCell_isBounded M m _ j.2.1 j.2.2)
      have htop := (hR_diam _ j.2.1 j.2.2).trans (stageRightRadius_le_top M m j.2.1)
      calc Metric.diam (leftLevelSliceCell M m c' k j)
          ≤ 12000 * Metric.diam (rightLevelSliceCell M m _ j.2.1 j.2.2) := hlp
        _ ≤ 12000 * C_R := mul_le_mul_of_nonneg_left htop (by norm_num)
        _ = rL := by dsimp [C_R, rL]; ring
    refine ⟨midCoverCell_isBounded hN_M hM c (rightLevelSliceCell M m) (stageRightRadius M m)
      (stageRightRadius_pos M m) (stageRightRadius_le_strip M m)
      (rightLevelSliceCell_isBounded M m) (leftLevelSliceCell M m)
      (leftLevelSliceCell_isBounded M m) idx, ?_⟩
    have hd := midCoverCell_diam_le hN_M hM c (rightLevelSliceCell M m) (stageRightRadius M m)
      (stageRightRadius_pos M m) (stageRightRadius_le_strip M m)
      (stageRightRadius_le_top M m) (rightLevelSliceCell_isBounded M m) hR_diam
      (leftLevelSliceCell M m) (leftLevelSliceCell_isBounded M m) hL_diam idx
    rw [max_eq_left hCR_le_rL] at hd
    exact hd.trans h12rL_le

private lemma rightLevelSliceCell_diam_and_stage_aux {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (m : ℕ) :
    (∀ c l i, Metric.diam (rightLevelSliceCell M m c l i) ≤ stageRightRadius M m l) ∧
    (∀ c idx, Bornology.IsBounded (stageCell M m c idx) ∧
      Metric.diam (stageCell M m c idx) ≤ (1 / 2 : ℝ) ^ (m + 1)) := by
  induction m with
  | zero =>
    have hR0 : ∀ c l i,
        Metric.diam (rightLevelSliceCell M 0 c l i) ≤ stageRightRadius M 0 l := fun c l i ↦ by
      simpa [rightLevelSliceCell, stageRightRadius_def] using
        rightLevelOneCell_diam_le M c (l, i.1, i.2.1, i.2.2)
    exact ⟨hR0, stageCell_of_right_diam hN_M hM 0 hR0⟩
  | succ m ih =>
    have hRsucc : ∀ c l i,
        Metric.diam (rightLevelSliceCell M (m + 1) c l i) ≤ stageRightRadius M (m + 1) l := by
      intro c l ⟨σ₀, l', σ₁, s⟩
      have hB := constB_pos
      have hpi : Real.pi / 2 ≤ constB := by
        rw [constB_def]; linarith [Real.pi_lt_d2]
      refine Metric.diam_le_of_forall_dist_le (stageRightRadius_pos M (m + 1) l).le
        fun z₁ hz₁ z₂ hz₂ ↦ ?_
      rw [Complex.dist_eq]
      have hz₁_half : z₁ ∈ halfStripRect l.1 (c 0) σ₀ :=
        rightLevelOneCell_subset_halfStripRect M c (l, σ₀, l', σ₁) hz₁.1
      have hz₂_half : z₂ ∈ halfStripRect l.1 (c 0) σ₀ :=
        rightLevelOneCell_subset_halfStripRect M c (l, σ₀, l', σ₁) hz₂.1
      have hsub := norm_sub_le_of_mem_halfStripRect hz₁_half hz₂_half
      have hS := ih.2 (shiftItinerary c) s
      have hexp_dist : ‖Complex.exp z₁ - Complex.exp z₂‖ ≤ (1 / 2 : ℝ) ^ (m + 1) := by
        rw [← Complex.dist_eq]
        exact (Metric.dist_le_diam_of_mem hS.1 hz₁.2 hz₂.2).trans hS.2
      calc ‖z₁ - z₂‖
          ≤ Real.pi / 2 * Real.exp (-(l.1 : ℝ)) * ‖Complex.exp z₁ - Complex.exp z₂‖ := hsub
        _ ≤ constB * Real.exp (-(l.1 : ℝ)) * (1 / 2 : ℝ) ^ (m + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hpi (Real.exp_pos _).le)
              hexp_dist (norm_nonneg _) (by positivity)
        _ = stageRightRadius M (m + 1) l := (stageRightRadius_def M (m + 1) l).symm
    exact ⟨hRsucc, stageCell_of_right_diam hN_M hM (m + 1) hRsucc⟩

lemma rightLevelSliceCell_diam_le {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (m : ℕ) (c : Itinerary) (l : {l : ℤ // ⌊M⌋ ≤ l})
    (i : rightLevelSliceIndex M m c l) :
    Metric.diam (rightLevelSliceCell M m c l i) ≤ stageRightRadius M m l :=
  (rightLevelSliceCell_diam_and_stage_aux hN_M hM m).1 c l i

lemma stageCell_isBounded {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (m : ℕ) (c : Itinerary) (idx : stageIndex M m c) :
    Bornology.IsBounded (stageCell M m c idx) :=
  ((rightLevelSliceCell_diam_and_stage_aux hN_M hM m).2 c idx).1

lemma stageCell_diam_le {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (m : ℕ) (c : Itinerary) (idx : stageIndex M m c) :
    Metric.diam (stageCell M m c idx) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
  ((rightLevelSliceCell_diam_and_stage_aux hN_M hM m).2 c idx).2

theorem levelNCell_isBounded {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (n : ℕ) (c : Itinerary) (idx : levelNIndex M n c) :
    Bornology.IsBounded (levelNCell M n c idx) :=
  stageCell_isBounded hN_M hM (n - 1) c idx

theorem levelNCell_diam_le {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) {n : ℕ} (hn : 1 ≤ n) (c : Itinerary)
    (idx : levelNIndex M n c) :
    Metric.diam (levelNCell M n c idx) ≤ (1 / 2 : ℝ) ^ n := by
  have h := stageCell_diam_le hN_M hM (n - 1) c idx
  rwa [show n - 1 + 1 = n by omega] at h

/-! ### Covering of `goodItinerarySet` at Every Level -/

private lemma left_cov_of_right_cov {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (m : ℕ)
    (hR_cov : ∀ c', goodItinerarySet c' M ∩ closedRightHalfPlane M ⊆
      ⋃ l, ⋃ i : rightLevelSliceIndex M m c' l, rightLevelSliceCell M m c' l i)
    (c : Itinerary) :
    goodItinerarySet c M ∩ closedLeftHalfPlane (-M) ⊆
      ⋃ k, ⋃ q : leftLevelSliceIndex M m c k, leftLevelSliceCell M m c k q := by
  rintro z ⟨hz_good, hz_le⟩
  rw [mem_closedLeftHalfPlane_iff] at hz_le
  have hM4 : iterRealExp 4 0 ≤ M := by rw [hM]; exact iterRealExp_zero_strictMono.monotone hN_M
  have hflM : 0 ≤ ⌊M⌋ := Int.floor_nonneg.mpr (by linarith [ten_thousand_le_iterRealExp_four])
  have hfl_le : ⌊z.re⌋ ≤ -⌊M⌋ := by
    rw [Int.floor_le_iff]
    have hM_ge : (⌊M⌋ : ℝ) ≤ M := Int.floor_le M
    push_cast; linarith
  let k : ℕ := (-⌊z.re⌋).toNat
  have hk_eq : -(k : ℤ) = ⌊z.re⌋ := by
    dsimp [k]; have := Int.toNat_of_nonneg (by omega : 0 ≤ -⌊z.re⌋); omega
  have hk_ge : ⌊M⌋ ≤ (k : ℤ) := by omega
  let σ₀ : Bool := decide ((2 * (c 0 : ℝ) * Real.pi) ≤ z.im)
  have hz_rect : z ∈ stripRect (-k) (c 0) := by
    rw [mem_stripRect_iff, hk_eq]
    have hz_it := ((mem_goodItinerarySet_iff c M z).mp hz_good).1 0
    exact ⟨by simpa using hz_it, Int.floor_le z.re, Int.lt_floor_add_one z.re⟩
  have himg_re : iterExp (leftExitTime k + 1) z ∈ closedRightHalfPlane M := by
    have hsub := mapsTo_iterExp_leftExitTime_succ_closedRightHalfPlane hN_M hM hk_ge (c 0) hz_rect
    rw [mem_closedRightHalfPlane_iff] at hsub ⊢
    have hrk := leftExitRadius_gt_succ hN_M hM hk_ge
    have hM_lt : M < (⌊M⌋ : ℝ) + 1 := Int.lt_floor_add_one M
    have hk_re : (⌊M⌋ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    linarith
  have himg_good := iterExp_mem_goodItinerarySet_shift hz_good (leftExitTime k + 1)
  obtain ⟨l, i, hi⟩ := by
    have hm := hR_cov (shiftItinerary^[leftExitTime k + 1] c) ⟨himg_good, himg_re⟩
    simpa only [Set.mem_iUnion] using hm
  rw [Set.mem_iUnion]
  refine ⟨⟨k, hk_ge⟩, Set.mem_iUnion.mpr ⟨(σ₀, ⟨l, i⟩), ?_⟩⟩
  rw [leftLevelSliceCell, leftSliceCell_def, mem_leftPullback_iff]
  refine ⟨⟨hz_rect, ?_⟩, hi⟩
  by_cases h0 : (2 * (c 0 : ℝ) * Real.pi) ≤ z.im <;> simp [σ₀, h0, lt_of_not_ge]

private lemma stage_cov_of_right_cov {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (m : ℕ)
    (hR_cov : ∀ c', goodItinerarySet c' M ∩ closedRightHalfPlane M ⊆
      ⋃ l, ⋃ i : rightLevelSliceIndex M m c' l, rightLevelSliceCell M m c' l i) :
    ∀ c, goodItinerarySet c M ⊆ ⋃ idx : stageIndex M m c, stageCell M m c idx := by
  have hL_cov := left_cov_of_right_cov hN_M hM m hR_cov
  have hM_cov : ∀ c, goodItinerarySet c M ∩ midStrip M ⊆
      ⋃ idx, midLevelCell M m c idx := fun c ↦
    goodItinerarySet_inter_midStrip_subset_iUnion_midCoverCell hN_M hM c
      (rightLevelSliceCell M m) (stageRightRadius M m)
      (stageRightRadius_pos M m) (stageRightRadius_le_strip M m)
      (fun c' l i ↦ rightLevelSliceCell_subset_stripRect M m c' l i)
      (rightLevelSliceCell_isBounded M m)
      (rightLevelSliceCell_diam_le hN_M hM m)
      hR_cov
      (leftLevelSliceCell M m)
      (fun c' k q ↦ leftLevelSliceCell_subset_stripRect M m c' k q)
      hL_cov
  intro c z hz
  by_cases hR : M ≤ z.re
  · obtain ⟨l, i, hi⟩ := by
      have hm := hR_cov c ⟨hz, hR⟩
      simpa only [Set.mem_iUnion] using hm
    exact Set.mem_iUnion.mpr ⟨Sum.inl ⟨l, i⟩, hi⟩
  · by_cases hL : z.re ≤ -M
    · obtain ⟨k, q, hq⟩ := by
        have hm := hL_cov c ⟨hz, hL⟩
        simpa only [Set.mem_iUnion] using hm
      exact Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inl ⟨k, q⟩), hq⟩
    · have hmid : z ∈ midStrip M := by
        rw [mem_midStrip_iff, abs_lt]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp (hM_cov c ⟨hz, hmid⟩)
      exact Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inr idx), hidx⟩

private lemma goodItinerarySet_cov_aux {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (m : ℕ) :
    (∀ c, goodItinerarySet c M ∩ closedRightHalfPlane M ⊆
      ⋃ l, ⋃ i : rightLevelSliceIndex M m c l, rightLevelSliceCell M m c l i) ∧
    (∀ c, goodItinerarySet c M ⊆ ⋃ idx : stageIndex M m c, stageCell M m c idx) := by
  induction m with
  | zero =>
    have hR0 : ∀ c, goodItinerarySet c M ∩ closedRightHalfPlane M ⊆
        ⋃ l, ⋃ i : rightLevelSliceIndex M 0 c l, rightLevelSliceCell M 0 c l i := by
      intro c z ⟨hz_good, hz_re⟩
      obtain ⟨⟨l, σ₀, l', σ₁⟩, hv⟩ := Set.mem_iUnion.mp
        (itinerarySet_inter_closedRightHalfPlane_subset_iUnion_rightLevelOneCell M c
          ⟨goodItinerarySet_subset_itinerarySet c M hz_good, hz_re⟩)
      exact Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨(σ₀, l', σ₁), hv⟩⟩
    exact ⟨hR0, stage_cov_of_right_cov hN_M hM 0 hR0⟩
  | succ m ih =>
    have hRsucc : ∀ c, goodItinerarySet c M ∩ closedRightHalfPlane M ⊆
        ⋃ l, ⋃ i : rightLevelSliceIndex M (m + 1) c l, rightLevelSliceCell M (m + 1) c l i := by
      intro c z ⟨hz_good, hz_re⟩
      obtain ⟨⟨l, σ₀, l', σ₁⟩, hv⟩ := Set.mem_iUnion.mp
        (itinerarySet_inter_closedRightHalfPlane_subset_iUnion_rightLevelOneCell M c
          ⟨goodItinerarySet_subset_itinerarySet c M hz_good, hz_re⟩)
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp
        (ih.2 (shiftItinerary c) (exp_mem_goodItinerarySet_shift hz_good))
      exact Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨(σ₀, l', σ₁, s), ⟨hv, hs⟩⟩⟩
    exact ⟨hRsucc, stage_cov_of_right_cov hN_M hM (m + 1) hRsucc⟩

theorem goodItinerarySet_subset_iUnion_levelNCell {M : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (n : ℕ) (c : Itinerary) :
    goodItinerarySet c M ⊆ ⋃ idx : levelNIndex M n c, levelNCell M n c idx :=
  (goodItinerarySet_cov_aux hN_M hM (n - 1)).2 c

/-! ### Inductive `(1 + δ)` Sum Estimate -/

private lemma summable_sum_elim_n {α β : Type*} (f : α → ℝ) (g : β → ℝ)
    (hf : Summable f) (hg : Summable g) : Summable (Sum.elim f g) := by
  let f' : α ⊕ β → ℝ := Sum.elim f 0
  let g' : α ⊕ β → ℝ := Sum.elim 0 g
  have hf' : HasSum f' (∑' a, f a) :=
    (Sum.inl_injective.hasSum_iff (f := f') (fun x hx ↦ by
      cases x with
      | inl a => exact absurd ⟨a, rfl⟩ hx
      | inr b => simp [f'])).mp hf.hasSum
  have hg' : HasSum g' (∑' b, g b) :=
    (Sum.inr_injective.hasSum_iff (f := g') (fun x hx ↦ by
      cases x with
      | inl a => simp [g']
      | inr b => exact absurd ⟨b, rfl⟩ hx)).mp hg.hasSum
  have heq : Sum.elim f g = f' + g' := by ext (a | b) <;> simp [f', g']
  rw [heq]
  exact (hf'.add hg').summable

private lemma tsum_sum_elim_n {α β : Type*} (f : α → ℝ) (g : β → ℝ)
    (hf : Summable f) (hg : Summable g) :
    ∑' x : α ⊕ β, Sum.elim f g x = (∑' a : α, f a) + ∑' b : β, g b := by
  let f' : α ⊕ β → ℝ := Sum.elim f 0
  let g' : α ⊕ β → ℝ := Sum.elim 0 g
  have hf' : HasSum f' (∑' a, f a) :=
    (Sum.inl_injective.hasSum_iff (f := f') (fun x hx ↦ by
      cases x with
      | inl a => exact absurd ⟨a, rfl⟩ hx
      | inr b => simp [f'])).mp hf.hasSum
  have hg' : HasSum g' (∑' b, g b) :=
    (Sum.inr_injective.hasSum_iff (f := g') (fun x hx ↦ by
      cases x with
      | inl a => simp [g']
      | inr b => exact absurd ⟨b, rfl⟩ hx)).mp hg.hasSum
  have heq : Sum.elim f g = f' + g' := by ext (a | b) <;> simp [f', g']
  rw [heq]
  exact (hf'.add hg').tsum_eq

private lemma tsum_sigma_right_of_strip_le {M δ : ℝ} (hδ0 : 0 < δ)
    {ιR : {l : ℤ // ⌊M⌋ ≤ l} → Type}
    (R : (l : {l : ℤ // ⌊M⌋ ≤ l}) → ιR l → Set ℂ)
    (hR_sum : ∀ l, Summable (fun i : ιR l ↦ (Metric.diam (R l i)) ^ (1 + δ)) ∧
      ∑' i : ιR l, (Metric.diam (R l i)) ^ (1 + δ) ≤ constC * Real.exp (-(l.1 : ℝ) * δ)) :
    Summable (fun p : (l : {l : ℤ // ⌊M⌋ ≤ l}) × ιR l ↦ (Metric.diam (R p.1 p.2)) ^ (1 + δ)) ∧
    ∑' p : (l : {l : ℤ // ⌊M⌋ ≤ l}) × ιR l, (Metric.diam (R p.1 p.2)) ^ (1 + δ) ≤
      constC * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) := by
  have := constC_pos
  let eL : ℕ ≃ {l : ℤ // ⌊M⌋ ≤ l} :=
    { toFun := fun n ↦ ⟨⌊M⌋ + (n : ℤ), by omega⟩
      invFun := fun l ↦ (l.1 - ⌊M⌋).toNat
      left_inv := fun n ↦ by dsimp; omega
      right_inv := fun ⟨l, hl⟩ ↦ Subtype.ext (by dsimp; omega) }
  have hexp_outer := tsum_shifted_exp_neg_mul (k₀ := ⌊M⌋) hδ0
  have hcomp : (fun n : ℕ ↦ Real.exp (-((eL n).1 : ℝ) * δ)) =
      (fun n : ℕ ↦ Real.exp (-((⌊M⌋ + (n : ℤ) : ℤ) : ℝ) * δ)) := rfl
  have hsum_comp :
      Summable ((fun l : {l : ℤ // ⌊M⌋ ≤ l} ↦ Real.exp (-(l.1 : ℝ) * δ)) ∘ eL) := by
    rw [Function.comp_def, hcomp]; exact hexp_outer.1
  have hexp_l_sum : Summable (fun l : {l : ℤ // ⌊M⌋ ≤ l} ↦ Real.exp (-(l.1 : ℝ) * δ)) :=
    eL.summable_iff.mp hsum_comp
  have hexp_l_eq : ∑' l : {l : ℤ // ⌊M⌋ ≤ l}, Real.exp (-(l.1 : ℝ) * δ) =
      Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ)) := by
    rw [← eL.tsum_eq (fun l ↦ Real.exp (-(l.1 : ℝ) * δ)), hcomp, hexp_outer.2]
  have houter : Summable (fun l : {l : ℤ // ⌊M⌋ ≤ l} ↦
      ∑' i : ιR l, (Metric.diam (R l i)) ^ (1 + δ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _)
      (fun l ↦ (hR_sum l).2) (hexp_l_sum.mul_left constC)
  have hsig : Summable (fun p : (l : {l : ℤ // ⌊M⌋ ≤ l}) × ιR l ↦
      (Metric.diam (R p.1 p.2)) ^ (1 + δ)) :=
    (summable_sigma_of_nonneg fun _ ↦
      Real.rpow_nonneg Metric.diam_nonneg _).mpr ⟨fun l ↦ (hR_sum l).1, houter⟩
  refine ⟨hsig, ?_⟩
  rw [hsig.tsum_sigma' (fun l ↦ (hR_sum l).1)]
  calc ∑' l : {l : ℤ // ⌊M⌋ ≤ l}, ∑' i : ιR l, (Metric.diam (R l i)) ^ (1 + δ)
      ≤ ∑' l : {l : ℤ // ⌊M⌋ ≤ l}, constC * Real.exp (-(l.1 : ℝ) * δ) :=
        houter.tsum_le_tsum (fun l ↦ (hR_sum l).2) (hexp_l_sum.mul_left constC)
    _ = constC * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) := by
        rw [tsum_mul_left, hexp_l_eq]

private lemma tsum_sigma_left_of_strip_le {M δ : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (hδ0 : 0 < δ)
    {ιL : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)} → Type}
    (L : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) → ιL k → Set ℂ)
    (hL_sum : ∀ k, Summable (fun i : ιL k ↦ (Metric.diam (L k i)) ^ (1 + δ)) ∧
      ∑' i : ιL k, (Metric.diam (L k i)) ^ (1 + δ) ≤ constCTilde * Real.exp (-(k.1 : ℝ) * δ)) :
    Summable (fun p : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × ιL k ↦
      (Metric.diam (L p.1 p.2)) ^ (1 + δ)) ∧
    ∑' p : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × ιL k, (Metric.diam (L p.1 p.2)) ^ (1 + δ) ≤
      constCTilde * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) := by
  have := constCTilde_pos
  have hM4 : iterRealExp 4 0 ≤ M := by rw [hM]; exact iterRealExp_zero_strictMono.monotone hN_M
  have hflM : 0 ≤ ⌊M⌋ := Int.floor_nonneg.mpr (by linarith [ten_thousand_le_iterRealExp_four])
  let eK : ℕ ≃ {k : ℕ // ⌊M⌋ ≤ (k : ℤ)} :=
    { toFun := fun n ↦ ⟨(⌊M⌋ + (n : ℤ)).toNat, by
        have := Int.toNat_of_nonneg (by omega : 0 ≤ ⌊M⌋ + (n : ℤ)); omega⟩
      invFun := fun k ↦ ((k.1 : ℤ) - ⌊M⌋).toNat
      left_inv := fun n ↦ by dsimp; omega
      right_inv := fun ⟨k, hk⟩ ↦ Subtype.ext (by dsimp; omega) }
  have hexp_outer := tsum_shifted_exp_neg_mul (k₀ := ⌊M⌋) hδ0
  have hcomp : (fun n : ℕ ↦ Real.exp (-((eK n).1 : ℝ) * δ)) =
      (fun n : ℕ ↦ Real.exp (-((⌊M⌋ + (n : ℤ) : ℤ) : ℝ) * δ)) := by
    ext n
    have hkn : ((eK n).1 : ℝ) = ((⌊M⌋ + (n : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ ⌊M⌋ + (n : ℤ))
    rw [hkn]
  have hsum_comp :
      Summable ((fun k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)} ↦ Real.exp (-(k.1 : ℝ) * δ)) ∘ eK) := by
    rw [Function.comp_def, hcomp]; exact hexp_outer.1
  have hexp_k_sum : Summable (fun k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)} ↦ Real.exp (-(k.1 : ℝ) * δ)) :=
    eK.summable_iff.mp hsum_comp
  have hexp_k_eq : ∑' k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}, Real.exp (-(k.1 : ℝ) * δ) =
      Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ)) := by
    rw [← eK.tsum_eq (fun k ↦ Real.exp (-(k.1 : ℝ) * δ)), hcomp, hexp_outer.2]
  have houter : Summable (fun k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)} ↦
      ∑' i : ιL k, (Metric.diam (L k i)) ^ (1 + δ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _)
      (fun k ↦ (hL_sum k).2) (hexp_k_sum.mul_left constCTilde)
  have hsig : Summable (fun p : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × ιL k ↦
      (Metric.diam (L p.1 p.2)) ^ (1 + δ)) :=
    (summable_sigma_of_nonneg fun _ ↦
      Real.rpow_nonneg Metric.diam_nonneg _).mpr ⟨fun k ↦ (hL_sum k).1, houter⟩
  refine ⟨hsig, ?_⟩
  rw [hsig.tsum_sigma' (fun k ↦ (hL_sum k).1)]
  calc ∑' k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}, ∑' i : ιL k, (Metric.diam (L k i)) ^ (1 + δ)
      ≤ ∑' k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}, constCTilde * Real.exp (-(k.1 : ℝ) * δ) :=
        houter.tsum_le_tsum (fun k ↦ (hL_sum k).2) (hexp_k_sum.mul_left constCTilde)
    _ = constCTilde * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) := by
        rw [tsum_mul_left, hexp_k_eq]

private lemma tsum_stage_of_right_sum {M δ : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM_small : max (max constC constCTilde) (constCHat δ) *
      (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) ≤ 1 / 3)
    (m : ℕ)
    (hR_sum : ∀ (c : Itinerary) (l : {l : ℤ // ⌊M⌋ ≤ l}),
      Summable (fun i : rightLevelSliceIndex M m c l ↦
        (Metric.diam (rightLevelSliceCell M m c l i)) ^ (1 + δ)) ∧
      ∑' i : rightLevelSliceIndex M m c l,
        (Metric.diam (rightLevelSliceCell M m c l i)) ^ (1 + δ) ≤
        constC * Real.exp (-(l.1 : ℝ) * δ)) :
    ∀ c : Itinerary,
      Summable (fun idx : stageIndex M m c ↦ (Metric.diam (stageCell M m c idx)) ^ (1 + δ)) ∧
      ∑' idx : stageIndex M m c, (Metric.diam (stageCell M m c idx)) ^ (1 + δ) ≤ 1 := by
  have hden_pos : 0 < 1 - Real.exp (-δ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hratio_nn : 0 ≤ Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ)) := by positivity
  have hC_le : constC * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) ≤ 1 / 3 :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hratio_nn).trans
      hM_small
  have hCTilde_le : constCTilde * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) ≤ 1 / 3 :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hratio_nn).trans
      hM_small
  have hCHat_le : constCHat δ * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) ≤ 1 / 3 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hratio_nn).trans hM_small
  have hL_strip : ∀ (c' : Itinerary) (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}),
      Summable (fun q : leftLevelSliceIndex M m c' k ↦
        (Metric.diam (leftLevelSliceCell M m c' k q)) ^ (1 + δ)) ∧
      ∑' q : leftLevelSliceIndex M m c' k,
        (Metric.diam (leftLevelSliceCell M m c' k q)) ^ (1 + δ) ≤
        constCTilde * Real.exp (-(k.1 : ℝ) * δ) := by
    intro c' k
    exact tsum_leftPullback_strip_le hN_M hM hδ0 hδ1 (c' 0) k.2
      (rightLevelSliceCell M m (shiftItinerary^[leftExitTime k.1 + 1] c'))
      (fun l i _ hz ↦ (rightLevelSliceCell_subset_stripRect M m _ l i hz).2)
      (rightLevelSliceCell_isBounded M m _)
      (fun l ↦ hR_sum _ l)
  have hL_tot : ∀ c' : Itinerary,
      Summable (fun p : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × leftLevelSliceIndex M m c' k ↦
        (Metric.diam (leftLevelSliceCell M m c' p.1 p.2)) ^ (1 + δ)) ∧
      ∑' p : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × leftLevelSliceIndex M m c' k,
        (Metric.diam (leftLevelSliceCell M m c' p.1 p.2)) ^ (1 + δ) ≤
        constCTilde * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) :=
    fun c' ↦ tsum_sigma_left_of_strip_le hN_M hM hδ0 (leftLevelSliceCell M m c') (hL_strip c')
  intro c
  have hR_tot := tsum_sigma_right_of_strip_le hδ0 (rightLevelSliceCell M m c) (hR_sum c)
  have hM_tot := tsum_midCoverCell_le hN_M hM hδ0 hδ1 c
    (rightLevelSliceCell M m) (stageRightRadius M m)
    (stageRightRadius_pos M m) (stageRightRadius_le_strip M m)
    (rightLevelSliceCell_isBounded M m) hR_sum
    (leftLevelSliceCell M m) (leftLevelSliceCell_isBounded M m) hL_tot
  have heq : (fun idx : stageIndex M m c ↦ (Metric.diam (stageCell M m c idx)) ^ (1 + δ)) =
      Sum.elim
        (fun p : (l : {l : ℤ // ⌊M⌋ ≤ l}) × rightLevelSliceIndex M m c l ↦
          (Metric.diam (rightLevelSliceCell M m c p.1 p.2)) ^ (1 + δ))
        (Sum.elim
          (fun p : (k : {k : ℕ // ⌊M⌋ ≤ (k : ℤ)}) × leftLevelSliceIndex M m c k ↦
            (Metric.diam (leftLevelSliceCell M m c p.1 p.2)) ^ (1 + δ))
          (fun idx ↦ (Metric.diam (midCoverCell M c (rightLevelSliceCell M m)
            (stageRightRadius M m) (leftLevelSliceCell M m) idx)) ^ (1 + δ))) := by
    ext (p | p | idx) <;> rfl
  rw [heq]
  have hLM_sum := summable_sum_elim_n _ _ (hL_tot c).1 hM_tot.1
  refine ⟨summable_sum_elim_n _ _ hR_tot.1 hLM_sum, ?_⟩
  rw [tsum_sum_elim_n _ _ hR_tot.1 hLM_sum, tsum_sum_elim_n _ _ (hL_tot c).1 hM_tot.1]
  linarith [hR_tot.2, hC_le, (hL_tot c).2, hCTilde_le, hM_tot.2, hCHat_le]

private lemma tsum_right_succ_of_stage {M δ : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (hδ0 : 0 < δ) (hδ1 : δ < 1) (m : ℕ)
    (hS_sum : ∀ c : Itinerary,
      Summable (fun s : stageIndex M m c ↦ (Metric.diam (stageCell M m c s)) ^ (1 + δ)) ∧
      ∑' s : stageIndex M m c, (Metric.diam (stageCell M m c s)) ^ (1 + δ) ≤ 1) :
    ∀ (c : Itinerary) (l : {l : ℤ // ⌊M⌋ ≤ l}),
      Summable (fun i : rightLevelSliceIndex M (m + 1) c l ↦
        (Metric.diam (rightLevelSliceCell M (m + 1) c l i)) ^ (1 + δ)) ∧
      ∑' i : rightLevelSliceIndex M (m + 1) c l,
        (Metric.diam (rightLevelSliceCell M (m + 1) c l i)) ^ (1 + δ) ≤
        constC * Real.exp (-(l.1 : ℝ) * δ) := by
  classical
  have h1d_pos : 0 < 1 + δ := by linarith
  intro c l
  let c' : Itinerary := shiftItinerary c
  let e : (stageIndex M m c' × (Bool × ℤ × Bool)) ≃ rightLevelSliceIndex M (m + 1) c l :=
    { toFun := fun ⟨s, σ₀, l', σ₁⟩ ↦ (σ₀, l', σ₁, s)
      invFun := fun ⟨σ₀, l', σ₁, s⟩ ↦ (s, σ₀, l', σ₁)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  have hl_ge : (10000 : ℝ) ≤ (l.1 : ℝ) := real_ge_ten_thousand_of_floor_le hN_M hM l.2
  have hexp_le1 : Real.exp (-(l.1 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_rpow : (Real.exp (-(l.1 : ℝ))) ^ (1 + δ) ≤ Real.exp (-(l.1 : ℝ) * δ) := by
    have heq : (Real.exp (-(l.1 : ℝ))) ^ (1 + δ) =
        Real.exp (-(l.1 : ℝ)) * Real.exp (-(l.1 : ℝ) * δ) := by
      rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
    rw [heq]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hexp_le1
  have hpi_rpow : (Real.pi / 2) ^ (1 + δ) ≤ 4 := by
    have h1 : (Real.pi / 2) ^ (1 + δ) ≤ (2 : ℝ) ^ (1 + δ) :=
      Real.rpow_le_rpow (by positivity [Real.pi_pos]) (by linarith [Real.pi_lt_d2]) h1d_pos.le
    have h2 : (2 : ℝ) ^ (1 + δ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_two] at h2
    linarith
  have hs_slice : ∀ s : stageIndex M m c',
      Summable (fun q : Bool × ℤ × Bool ↦
        (Metric.diam (rightLevelSliceCell M (m + 1) c l (q.1, q.2.1, q.2.2, s))) ^ (1 + δ)) ∧
      ∑' q : Bool × ℤ × Bool,
        (Metric.diam (rightLevelSliceCell M (m + 1) c l (q.1, q.2.1, q.2.2, s))) ^ (1 + δ) ≤
        48 * Real.exp (-(l.1 : ℝ) * δ) * (Metric.diam (stageCell M m c' s)) ^ (1 + δ) := by
    intro s
    let S := stageCell M m c' s
    let L_s : Finset (Bool × ℤ × Bool) :=
      if hne : S.Nonempty then
        (Finset.univ : Finset Bool) ×ˢ
          (Finset.Icc (⌊hne.some.re⌋ - 1) (⌊hne.some.re⌋ + 1) ×ˢ (Finset.univ : Finset Bool))
      else ∅
    have hL_card : L_s.card ≤ 12 := by
      by_cases hne : S.Nonempty
      · have heq : L_s = (Finset.univ : Finset Bool) ×ˢ
            (Finset.Icc (⌊hne.some.re⌋ - 1) (⌊hne.some.re⌋ + 1) ×ˢ
              (Finset.univ : Finset Bool)) :=
          dite_eq_left_of_eq_true (eq_true hne)
        rw [heq, Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool,
          Int.card_Icc, show ⌊hne.some.re⌋ + 1 + 1 - (⌊hne.some.re⌋ - 1) = 3 by ring]
        norm_num
      · have heq : L_s = ∅ := dite_eq_right_of_eq_false (eq_false hne)
        rw [heq, Finset.card_empty]
        norm_num
    have hzero : ∀ q ∉ L_s,
        (Metric.diam (rightLevelSliceCell M (m + 1) c l (q.1, q.2.1, q.2.2, s))) ^ (1 + δ) =
          0 := by
      intro q hq
      have hemp : rightLevelSliceCell M (m + 1) c l (q.1, q.2.1, q.2.2, s) = ∅ := by
        by_contra hne_cell
        obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne_cell
        have hne : S.Nonempty := ⟨Complex.exp z, hz.2⟩
        have hz_half : Complex.exp z ∈ halfStripRect q.2.1 (c 1) q.2.2 :=
          (mem_rightLevelOneCell_iff M c (l, q.1, q.2.1, q.2.2) z).mp hz.1 |>.2
        have hre_rect : (q.2.1 : ℝ) ≤ (Complex.exp z).re ∧ (Complex.exp z).re < (q.2.1 : ℝ) + 1 :=
          ⟨hz_half.1.2.1, hz_half.1.2.2⟩
        have hS_bdd := stageCell_isBounded hN_M hM m c' s
        have hS_diam : Metric.diam S ≤ 1 / 2 := by
          have h1 := stageCell_diam_le hN_M hM m c' s
          rw [pow_succ'] at h1
          have hpow : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        have hdist : |(Complex.exp z).re - hne.some.re| ≤ 1 / 2 := by
          have h1 : |(Complex.exp z).re - hne.some.re| ≤ ‖Complex.exp z - hne.some‖ :=
            Complex.abs_re_le_norm (Complex.exp z - hne.some)
          rw [← Complex.dist_eq] at h1
          exact h1.trans ((Metric.dist_le_diam_of_mem hS_bdd hz.2 hne.some_mem).trans hS_diam)
        have hdiff := abs_le.mp hdist
        have hfl_le := Int.floor_le hne.some.re
        have hfl_lt := Int.lt_floor_add_one hne.some.re
        have hlo : ⌊hne.some.re⌋ - 1 ≤ q.2.1 := by
          have h1 : ((⌊hne.some.re⌋ - 1 : ℤ) : ℝ) < ((q.2.1 + 1 : ℤ) : ℝ) := by
            push_cast; linarith [hre_rect.2, hdiff.1]
          have h2 : ⌊hne.some.re⌋ - 1 < q.2.1 + 1 := by exact_mod_cast h1
          omega
        have hhi : q.2.1 ≤ ⌊hne.some.re⌋ + 1 := by
          have h1 : (q.2.1 : ℝ) < ((⌊hne.some.re⌋ + 2 : ℤ) : ℝ) := by
            push_cast; linarith [hre_rect.1, hdiff.2]
          have h2 : q.2.1 < ⌊hne.some.re⌋ + 2 := by exact_mod_cast h1
          omega
        exact hq (by
          dsimp [L_s]; rw [dite_eq_left_of_eq_true (eq_true hne)]
          exact Finset.mk_mem_product (Finset.mem_univ _)
            (Finset.mk_mem_product (Finset.mem_Icc.mpr ⟨hlo, hhi⟩) (Finset.mem_univ _)))
      rw [hemp, Metric.diam_empty, Real.zero_rpow h1d_pos.ne']
    have hterm : ∀ q : Bool × ℤ × Bool,
        (Metric.diam (rightLevelSliceCell M (m + 1) c l (q.1, q.2.1, q.2.2, s))) ^ (1 + δ) ≤
          4 * Real.exp (-(l.1 : ℝ) * δ) * (Metric.diam S) ^ (1 + δ) := by
      intro q
      have hdiam_le : Metric.diam (rightLevelSliceCell M (m + 1) c l (q.1, q.2.1, q.2.2, s)) ≤
          (Real.pi / 2 * Real.exp (-(l.1 : ℝ))) * Metric.diam S := by
        refine Metric.diam_le_of_forall_dist_le
          (by have := Metric.diam_nonneg (s := S); positivity [Real.pi_pos])
          fun z₁ hz₁ z₂ hz₂ ↦ ?_
        rw [Complex.dist_eq]
        have hz₁_h := rightLevelOneCell_subset_halfStripRect M c (l, q.1, q.2.1, q.2.2) hz₁.1
        have hz₂_h := rightLevelOneCell_subset_halfStripRect M c (l, q.1, q.2.1, q.2.2) hz₂.1
        have hsub := norm_sub_le_of_mem_halfStripRect hz₁_h hz₂_h
        have hdist_S : ‖Complex.exp z₁ - Complex.exp z₂‖ ≤ Metric.diam S := by
          rw [← Complex.dist_eq]
          exact Metric.dist_le_diam_of_mem (stageCell_isBounded hN_M hM m c' s) hz₁.2 hz₂.2
        calc ‖z₁ - z₂‖
            ≤ Real.pi / 2 * Real.exp (-(l.1 : ℝ)) * ‖Complex.exp z₁ - Complex.exp z₂‖ := hsub
          _ ≤ (Real.pi / 2 * Real.exp (-(l.1 : ℝ))) * Metric.diam S :=
              mul_le_mul_of_nonneg_left hdist_S (by positivity [Real.pi_pos])
      have hrpow := Real.rpow_le_rpow Metric.diam_nonneg hdiam_le h1d_pos.le
      rw [Real.mul_rpow (by positivity [Real.pi_pos]) Metric.diam_nonneg,
        Real.mul_rpow (by positivity [Real.pi_pos]) (Real.exp_pos _).le] at hrpow
      exact hrpow.trans (mul_le_mul_of_nonneg_right (mul_le_mul hpi_rpow hexp_rpow
        (Real.rpow_nonneg (Real.exp_pos _).le _) (by norm_num))
        (Real.rpow_nonneg Metric.diam_nonneg _))
    refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
    rw [tsum_eq_sum hzero]
    calc ∑ q ∈ L_s,
          (Metric.diam (rightLevelSliceCell M (m + 1) c l (q.1, q.2.1, q.2.2, s))) ^ (1 + δ)
        ≤ ∑ _q ∈ L_s, (4 * Real.exp (-(l.1 : ℝ) * δ) * (Metric.diam S) ^ (1 + δ)) :=
          Finset.sum_le_sum fun q _ ↦ hterm q
      _ = (L_s.card : ℝ) * (4 * Real.exp (-(l.1 : ℝ) * δ) * (Metric.diam S) ^ (1 + δ)) := by
          simp
      _ ≤ 12 * (4 * Real.exp (-(l.1 : ℝ) * δ) * (Metric.diam S) ^ (1 + δ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hL_card) (by positivity)
      _ = 48 * Real.exp (-(l.1 : ℝ) * δ) * (Metric.diam (stageCell M m c' s)) ^ (1 + δ) := by
          dsimp [S]; ring
  have houter : Summable (fun s : stageIndex M m c' ↦
      ∑' q : Bool × ℤ × Bool,
        (Metric.diam (rightLevelSliceCell M (m + 1) c l (q.1, q.2.1, q.2.2, s))) ^ (1 + δ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _)
      (fun s ↦ (hs_slice s).2) ((hS_sum c').1.mul_left _)
  have hprod : Summable (fun p : stageIndex M m c' × (Bool × ℤ × Bool) ↦
      (Metric.diam (rightLevelSliceCell M (m + 1) c l (e p))) ^ (1 + δ)) :=
    (summable_prod_of_nonneg fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _).mpr
      ⟨fun s ↦ (hs_slice s).1, houter⟩
  refine ⟨e.summable_iff.mp hprod, ?_⟩
  rw [← e.tsum_eq (fun i ↦ (Metric.diam (rightLevelSliceCell M (m + 1) c l i)) ^ (1 + δ)),
    hprod.tsum_prod]
  have hC_ge48 : (48 : ℝ) ≤ constC := by rw [constC_def, constA_def, constB_def]; norm_num
  calc ∑' s : stageIndex M m c', ∑' q : Bool × ℤ × Bool,
        (Metric.diam (rightLevelSliceCell M (m + 1) c l (q.1, q.2.1, q.2.2, s))) ^ (1 + δ)
      ≤ ∑' s : stageIndex M m c',
          (48 * Real.exp (-(l.1 : ℝ) * δ)) * (Metric.diam (stageCell M m c' s)) ^ (1 + δ) :=
        houter.tsum_le_tsum (fun s ↦ (hs_slice s).2) ((hS_sum c').1.mul_left _)
    _ = 48 * Real.exp (-(l.1 : ℝ) * δ) *
          ∑' s : stageIndex M m c', (Metric.diam (stageCell M m c' s)) ^ (1 + δ) :=
        tsum_mul_left
    _ ≤ 48 * Real.exp (-(l.1 : ℝ) * δ) * 1 :=
        mul_le_mul_of_nonneg_left (hS_sum c').2 (by positivity)
    _ ≤ constC * Real.exp (-(l.1 : ℝ) * δ) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_right hC_ge48 (Real.exp_pos _).le

private lemma tsum_stage_aux {M δ : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM_small : max (max constC constCTilde) (constCHat δ) *
      (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) ≤ 1 / 3) (m : ℕ) :
    (∀ c : Itinerary,
      Summable (fun idx : stageIndex M m c ↦ (Metric.diam (stageCell M m c idx)) ^ (1 + δ)) ∧
      ∑' idx : stageIndex M m c, (Metric.diam (stageCell M m c idx)) ^ (1 + δ) ≤ 1) ∧
    (∀ (c : Itinerary) (l : {l : ℤ // ⌊M⌋ ≤ l}),
      Summable (fun i : rightLevelSliceIndex M m c l ↦
        (Metric.diam (rightLevelSliceCell M m c l i)) ^ (1 + δ)) ∧
      ∑' i : rightLevelSliceIndex M m c l,
        (Metric.diam (rightLevelSliceCell M m c l i)) ^ (1 + δ) ≤
        constC * Real.exp (-(l.1 : ℝ) * δ)) := by
  induction m with
  | zero =>
    have hM4 : iterRealExp 4 0 ≤ M := by rw [hM]; exact iterRealExp_zero_strictMono.monotone hN_M
    have hM100 : 100 ≤ M := by linarith [ten_thousand_le_iterRealExp_four]
    have hR0 : ∀ (c : Itinerary) (l : {l : ℤ // ⌊M⌋ ≤ l}),
        Summable (fun i : rightLevelSliceIndex M 0 c l ↦
          (Metric.diam (rightLevelSliceCell M 0 c l i)) ^ (1 + δ)) ∧
        ∑' i : rightLevelSliceIndex M 0 c l,
          (Metric.diam (rightLevelSliceCell M 0 c l i)) ^ (1 + δ) ≤
          constC * Real.exp (-(l.1 : ℝ) * δ) := fun c l ↦
      tsum_rightLevelOneCell_strip_le hM100 hδ0 hδ1 c l.2
    exact ⟨tsum_stage_of_right_sum hN_M hM hδ0 hδ1 hM_small 0 hR0, hR0⟩
  | succ m ih =>
    have hR_succ := tsum_right_succ_of_stage hN_M hM hδ0 hδ1 m ih.1
    exact ⟨tsum_stage_of_right_sum hN_M hM hδ0 hδ1 hM_small (m + 1) hR_succ, hR_succ⟩

/-- Inductive $(1 + \delta)$-sum bound on the $n$-th level covering
$\mathcal{F}_{\mathbf{c}}^n$ (`lines 948--1003`). -/
theorem tsum_levelNCell_le {M δ : ℝ} {N_M : ℕ} (hN_M : 4 ≤ N_M)
    (hM : M = iterRealExp N_M 0) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM_small : max (max constC constCTilde) (constCHat δ) *
      (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) ≤ 1 / 3)
    (n : ℕ) (c : Itinerary) :
    Summable (fun idx : levelNIndex M n c ↦ (Metric.diam (levelNCell M n c idx)) ^ (1 + δ)) ∧
    ∑' idx : levelNIndex M n c, (Metric.diam (levelNCell M n c idx)) ^ (1 + δ) ≤ 1 :=
  (tsum_stage_aux hN_M hM hδ0 hδ1 hM_small (n - 1)).1 c

end Papers.arxiv_2608_16445
