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

public import Papers.arxiv_2608_16445.EtaExpansion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Covering Constants, Zeroth-Level Covering, and Right First-Level Covering (`\mathcal{R}^1`)

This module defines the quantitative covering constants and formalizes the zeroth-level covering
$\mathcal{F}_{\mathbf{c}}^0$ and the right first-level covering $\mathcal{R}_{\mathbf{c}}^1$
from Subsections 3.3 and 3.4 (`lines 501--590` and `785--811`) of `arXiv:2608.16445`:

* Covering constants $A, B, C, D, E, \tilde{C}, \hat{C}(\delta)$ (`constA`, `constB`, `constC`,
  `constD`, `constE`, `constCTilde`, `constCHat`), reusing $\eta = 11/10$ (`etaConst`) from
  `EtaFourStep.lean`.
* Rectangle boundedness and diameter bounds for `stripRect` and `halfStripRect`.
* Zeroth-level covering $\mathcal{F}_{\mathbf{c}}^0$ (`levelZeroCell`) and right first-level
  covering $\mathcal{R}_{\mathbf{c}}^1$ (`rightLevelOneCell`), proving
  $\Lambda_{\mathbf{c}} \cap H_M^+ \subseteq \bigcup \mathcal{R}_{\mathbf{c}}^1$, the diameter
  estimate `\eqref{eq:R_diam_estimate}`, the per-strip count bound
  `\eqref{eq:R_no_ele_estimate}`, the per-strip $(1+\delta)$-sum `\eqref{eq:R<e^-k}`, and the
  total right sum `\eqref{eq:R<1}`.

## Source correspondence

In `final.tex` (`arXiv:2608.16445`, Subsections 3.3--3.4):

* Lines 504--515: `levelZeroCell`, `rightLevelOneCell`,
  `itinerarySet_inter_closedRightHalfPlane_subset_iUnion_rightLevelOneCell`.
* `\eqref{eq:R_no_ele_estimate}`--`\eqref{eq:R<1}` (`lines 788--811`):
  `rightLevelOneCell_nonempty_ncard_le`, `rightLevelOneCell_diam_le`,
  `tsum_rightLevelOneCell_strip_le`, `tsum_rightLevelOneCell_le`.
-/

public section

namespace Papers.arxiv_2608_16445

open Complex Metric Set Filter Topology

/-! ### Quantitative Covering Constants -/

/-- Cardinality constant $A = 36$ in `\eqref{eq:R_no_ele_estimate}`. -/
noncomputable def constA : ℝ := 36

/-- Diameter constant $B = 7$ in `\eqref{eq:R_diam_estimate}`. -/
noncomputable def constB : ℝ := 7

/-- Combined right-covering constant $C = A B^2$ in `\eqref{eq:R<e^-k}`. -/
noncomputable def constC : ℝ := constA * constB ^ 2

/-- Distortion constant $D = 2 e^{\pi/3 + 1}$ in Lemma `\label{lem:distortion}`. -/
noncomputable def constD : ℝ := 2 * Real.exp (Real.pi / 3 + 1)

/-- Interval-count constant $E = 2700$ satisfying `l_max - l_min ≤ E * diam(F(R))` and
absorbing pullback distortion factors in `\eqref{eq:estimation_on_L1}`. -/
noncomputable def constE : ℝ := 2700

/-- Combined left-covering constant $\tilde{C} = C D^2 E (4\pi^2 + 1) \frac{6}{\pi}$ in
`\eqref{eq:L<1}`. -/
noncomputable def constCTilde : ℝ :=
  constC * constD ^ 2 * constE * (4 * Real.pi ^ 2 + 1) * (6 / Real.pi)

/-- Combined middle-covering constant $\hat{C}(\delta)$ summing Koebe-piece pullbacks of right
and left exit coverings (`(433 C + 432 \tilde{C}) / (\eta^{1+\delta} - 1)`). -/
noncomputable def constCHat (δ : ℝ) : ℝ :=
  (433 * constC + 432 * constCTilde) / (etaConst ^ (1 + δ) - 1)

lemma constA_def : constA = 36 := by unfold constA; rfl
lemma constB_def : constB = 7 := by unfold constB; rfl
lemma constC_def : constC = constA * constB ^ 2 := by unfold constC; rfl
lemma constD_def : constD = 2 * Real.exp (Real.pi / 3 + 1) := by unfold constD; rfl
lemma constE_def : constE = 2700 := by unfold constE; rfl

lemma constCTilde_def :
    constCTilde = constC * constD ^ 2 * constE * (4 * Real.pi ^ 2 + 1) * (6 / Real.pi) := by
  unfold constCTilde; rfl

lemma constCHat_def (δ : ℝ) :
    constCHat δ = (433 * constC + 432 * constCTilde) / (etaConst ^ (1 + δ) - 1) := by
  unfold constCHat; rfl

lemma constA_pos : 0 < constA := by rw [constA_def]; norm_num
lemma constB_pos : 0 < constB := by rw [constB_def]; norm_num

lemma constC_pos : 0 < constC := by
  rw [constC_def]; exact mul_pos constA_pos (sq_pos_of_pos constB_pos)

lemma constD_pos : 0 < constD := by rw [constD_def]; positivity
lemma constE_pos : 0 < constE := by rw [constE_def]; norm_num

lemma constCTilde_pos : 0 < constCTilde := by
  rw [constCTilde_def]
  have hpi := Real.pi_pos
  have h1 := constC_pos; have h2 := constD_pos; have h3 := constE_pos
  positivity

lemma constCHat_pos {δ : ℝ} (hδ : 0 < δ) : 0 < constCHat δ := by
  rw [constCHat_def]
  have hnum : 0 < 433 * constC + 432 * constCTilde := by linarith [constC_pos, constCTilde_pos]
  exact div_pos hnum (sub_pos.mpr (Real.one_lt_rpow one_lt_etaConst (by linarith)))

/-! ### Rectangle Geometry, Zeroth-Level and Right First-Level Coverings -/

/-- Index type for the zeroth-level covering $\mathcal{F}_{\mathbf{c}}^0$. -/
abbrev levelZeroIndex := ℤ × Bool

/-- Cell $R_k^{c_0, \sigma_0}$ of the zeroth-level covering $\mathcal{F}_{\mathbf{c}}^0$. -/
def levelZeroCell (c : Itinerary) (idx : levelZeroIndex) : Set ℂ :=
  halfStripRect idx.1 (c 0) idx.2

lemma levelZeroCell_def (c : Itinerary) (idx : levelZeroIndex) :
    levelZeroCell c idx = halfStripRect idx.1 (c 0) idx.2 := by
  unfold levelZeroCell; rfl

lemma iUnion_levelZeroCell (c : Itinerary) :
    (⋃ idx : levelZeroIndex, levelZeroCell c idx) = strip (c 0) := by
  ext z
  simp only [Set.mem_iUnion, levelZeroCell_def, Prod.exists]
  refine ⟨fun ⟨_, _, hz⟩ ↦ hz.1.1, fun hz ↦ ?_⟩
  refine ⟨⌊z.re⌋, decide ((2 * (c 0 : ℝ) * Real.pi) ≤ z.im),
    ⟨⟨hz, Int.floor_le z.re, Int.lt_floor_add_one z.re⟩, ?_⟩⟩
  by_cases him : (2 * (c 0 : ℝ) * Real.pi) ≤ z.im <;> simp [him, lt_of_not_ge]

lemma itinerarySet_subset_iUnion_levelZeroCell (c : Itinerary) :
    itinerarySet c ⊆ ⋃ idx : levelZeroIndex, levelZeroCell c idx := by
  rw [iUnion_levelZeroCell]; exact fun z hz ↦ by simpa using hz 0

lemma stripRect_isBounded (k p : ℤ) : Bornology.IsBounded (stripRect k p) := by
  refine (isCompact_closedBall (0 : ℂ)
    (|(k : ℝ)| + 1 + ((2 * |p| + 1 : ℤ) : ℝ) * Real.pi)).isBounded.subset fun z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hre : |z.re| ≤ |(k : ℝ)| + 1 :=
    abs_le.mpr ⟨by linarith [hz.2.1, neg_abs_le (k : ℝ)], by linarith [hz.2.2, le_abs_self (k : ℝ)]⟩
  have him : |z.im| ≤ ((2 * |p| + 1 : ℤ) : ℝ) * Real.pi := by
    have := neg_abs_le p; have := le_abs_self p
    refine abs_le.mpr ⟨?_, ?_⟩
    · have : -((2 * |p| + 1 : ℤ) : ℝ) ≤ ((2 * p - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega)
      nlinarith [hz.1.1, Real.pi_pos]
    · have : ((2 * p + 1 : ℤ) : ℝ) ≤ ((2 * |p| + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega)
      nlinarith [hz.1.2, Real.pi_pos]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hre him)

lemma halfStripRect_isBounded (k p : ℤ) (σ : Bool) :
    Bornology.IsBounded (halfStripRect k p σ) :=
  (stripRect_isBounded k p).subset (halfStripRect_subset_stripRect k p σ)

lemma isBounded_iterExp_image_stripRect (n : ℕ) (k p : ℤ) :
    Bornology.IsBounded (iterExp n '' stripRect k p) := by
  obtain ⟨R_bd, hR_bd⟩ := (stripRect_isBounded k p).subset_closedBall 0
  exact ((isCompact_closedBall (0 : ℂ) R_bd).image
    (differentiable_iterExp n).continuous).isBounded.subset (Set.image_mono hR_bd)

lemma stripRect_diam_le (k p : ℤ) :
    Metric.diam (stripRect k p) ≤ Real.sqrt (4 * Real.pi ^ 2 + 1) := by
  refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rw [Complex.dist_eq]
  have hre : |z₁.re - z₂.re| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [hz₁.2.2, hz₂.2.1], by linarith [hz₂.2.2, hz₁.2.1]⟩
  have him : |z₁.im - z₂.im| ≤ 2 * Real.pi := by
    have h1 := hz₁.1; have h2 := hz₂.1; rw [mem_strip_iff] at h1 h2; push_cast at h1 h2
    exact abs_sub_le_iff.mpr ⟨by linarith [h1.2, h2.1], by linarith [h2.2, h1.1]⟩
  have hsq : ‖z₁ - z₂‖ ^ 2 ≤ 4 * Real.pi ^ 2 + 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hre 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) him 2
    simp only [sq_abs] at h1 h2; linarith
  exact Real.le_sqrt_of_sq_le hsq

lemma stripRect_center_mem (k p : ℤ) :
    (((k : ℝ) + 1 / 2 : ℝ) : ℂ) + ((2 * (p : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I ∈
      stripRect k p := by
  rw [mem_stripRect_iff, mem_strip_iff]
  have him : ((((k : ℝ) + 1 / 2 : ℝ) : ℂ) +
      ((2 * (p : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I).im = 2 * (p : ℝ) * Real.pi := by simp
  refine ⟨⟨?_, ?_⟩, by simp, by simp; norm_num⟩ <;> · rw [him]; push_cast; linarith [Real.pi_pos]

lemma stripRect_diam_pos (k p : ℤ) : 0 < Metric.diam (stripRect k p) := by
  let z₁ : ℂ := ((k : ℝ) : ℂ) + ((2 * (p : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I
  let z₂ : ℂ := (((k : ℝ) + 1 / 2 : ℝ) : ℂ) + ((2 * (p : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I
  have hz₁ : z₁ ∈ stripRect k p := by
    rw [mem_stripRect_iff, mem_strip_iff]
    have him : z₁.im = 2 * (p : ℝ) * Real.pi := by simp [z₁]
    refine ⟨⟨?_, ?_⟩, by simp [z₁], by simp [z₁]⟩ <;> · rw [him]; push_cast; linarith [Real.pi_pos]
  have hdist : (1 / 2 : ℝ) ≤ dist z₁ z₂ := by
    rw [Complex.dist_eq]
    have hsub : z₂ - z₁ = ((1 / 2 : ℝ) : ℂ) := by dsimp [z₁, z₂]; push_cast; ring
    rw [norm_sub_rev, hsub, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  exact lt_of_lt_of_le (by norm_num)
    (hdist.trans (Metric.dist_le_diam_of_mem (stripRect_isBounded k p) hz₁
      (stripRect_center_mem k p)))

/-- Index type for $\mathcal{R}_{\mathbf{c}}^1$: tuples `(k, σ₀, l, σ₁)` with `⌊M⌋ ≤ k`. -/
abbrev rightLevelOneIndex (M : ℝ) := {k : ℤ // ⌊M⌋ ≤ k} × Bool × ℤ × Bool

/-- Cell $R_k^{c_0, \sigma_0} \cap \exp^{-1}(R_l^{c_1, \sigma_1})$ of
$\mathcal{R}_{\mathbf{c}}^1$. -/
noncomputable def rightLevelOneCell (M : ℝ) (c : Itinerary) (v : rightLevelOneIndex M) :
    Set ℂ :=
  halfStripRect v.1.1 (c 0) v.2.1 ∩ Complex.exp ⁻¹' (halfStripRect v.2.2.1 (c 1) v.2.2.2)

lemma rightLevelOneCell_def (M : ℝ) (c : Itinerary) (v : rightLevelOneIndex M) :
    rightLevelOneCell M c v =
      halfStripRect v.1.1 (c 0) v.2.1 ∩
        Complex.exp ⁻¹' (halfStripRect v.2.2.1 (c 1) v.2.2.2) := by
  unfold rightLevelOneCell; rfl

@[simp]
lemma mem_rightLevelOneCell_iff (M : ℝ) (c : Itinerary) (v : rightLevelOneIndex M) (z : ℂ) :
    z ∈ rightLevelOneCell M c v ↔
      z ∈ halfStripRect v.1.1 (c 0) v.2.1 ∧
        Complex.exp z ∈ halfStripRect v.2.2.1 (c 1) v.2.2.2 := by
  rw [rightLevelOneCell_def]; rfl

lemma rightLevelOneCell_subset_halfStripRect (M : ℝ) (c : Itinerary) (v : rightLevelOneIndex M) :
    rightLevelOneCell M c v ⊆ halfStripRect v.1.1 (c 0) v.2.1 := fun _ h ↦
  (mem_rightLevelOneCell_iff M c v _).mp h |>.1

lemma rightLevelOneCell_subset_stripRect (M : ℝ) (c : Itinerary) (v : rightLevelOneIndex M) :
    rightLevelOneCell M c v ⊆ stripRect v.1.1 (c 0) := fun _ h ↦
  (rightLevelOneCell_subset_halfStripRect M c v h).1

lemma rightLevelOneCell_isBounded (M : ℝ) (c : Itinerary) (v : rightLevelOneIndex M) :
    Bornology.IsBounded (rightLevelOneCell M c v) :=
  (halfStripRect_isBounded v.1.1 (c 0) v.2.1).subset
    (rightLevelOneCell_subset_halfStripRect M c v)

lemma itinerarySet_inter_closedRightHalfPlane_subset_iUnion_rightLevelOneCell
    (M : ℝ) (c : Itinerary) :
    itinerarySet c ∩ closedRightHalfPlane M ⊆
      ⋃ v : rightLevelOneIndex M, rightLevelOneCell M c v := by
  rintro z ⟨hz_it, hz_re⟩
  rw [mem_closedRightHalfPlane_iff] at hz_re
  rw [Set.mem_iUnion]
  let σ₀ : Bool := decide ((2 * (c 0 : ℝ) * Real.pi) ≤ z.im)
  let σ₁ : Bool := decide ((2 * (c 1 : ℝ) * Real.pi) ≤ (Complex.exp z).im)
  refine ⟨(⟨⌊z.re⌋, Int.floor_mono hz_re⟩, σ₀, ⌊(Complex.exp z).re⌋, σ₁), ?_⟩
  rw [mem_rightLevelOneCell_iff]
  refine ⟨⟨⟨by simpa using hz_it 0, Int.floor_le z.re, Int.lt_floor_add_one z.re⟩, ?_⟩,
    ⟨⟨by simpa [iterExp_succ] using hz_it 1, Int.floor_le (Complex.exp z).re,
      Int.lt_floor_add_one (Complex.exp z).re⟩, ?_⟩⟩
  · by_cases h0 : (2 * (c 0 : ℝ) * Real.pi) ≤ z.im <;> simp [σ₀, h0, lt_of_not_ge]
  · by_cases h1 : (2 * (c 1 : ℝ) * Real.pi) ≤ (Complex.exp z).im <;> simp [σ₁, h1, lt_of_not_ge]

private lemma norm_sub_le_four_of_mem_halfStripRect {l p : ℤ} {σ : Bool} {w₁ w₂ : ℂ}
    (h₁ : w₁ ∈ halfStripRect l p σ) (h₂ : w₂ ∈ halfStripRect l p σ) : ‖w₁ - w₂‖ ≤ 4 := by
  have hre : |w₁.re - w₂.re| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [h₁.1.2.2, h₂.1.2.1], by linarith [h₂.1.2.2, h₁.1.2.1]⟩
  have him := im_sub_abs_le_pi_of_mem_halfStripRect h₁ h₂
  have hsq : ‖w₁ - w₂‖ ^ 2 ≤ 4 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hre 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) him 2
    have h3 : Real.pi ^ 2 ≤ (7 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ Real.pi_pos.le (by linarith [Real.pi_lt_d2]) 2
    simp only [sq_abs] at h1 h2; linarith
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by norm_num))

/-- Diameter bound `\eqref{eq:R_diam_estimate}`:
$\mathrm{diam}(R_k^{c_0, \sigma_0} \cap \exp^{-1}(R_l^{c_1, \sigma_1})) \le B e^{-k}$. -/
theorem rightLevelOneCell_diam_le (M : ℝ) (c : Itinerary) (v : rightLevelOneIndex M) :
    Metric.diam (rightLevelOneCell M c v) ≤ constB * Real.exp (-v.1.1) := by
  have hB := constB_pos
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rw [mem_rightLevelOneCell_iff] at hz₁ hz₂; rw [Complex.dist_eq]
  have hpi : Real.pi / 2 * 4 ≤ constB := by rw [constB_def]; linarith [Real.pi_lt_d2]
  calc ‖z₁ - z₂‖
      ≤ Real.pi / 2 * Real.exp (-v.1.1) * ‖Complex.exp z₁ - Complex.exp z₂‖ :=
        norm_sub_le_of_mem_halfStripRect hz₁.1 hz₂.1
    _ ≤ Real.pi / 2 * Real.exp (-v.1.1) * 4 :=
        mul_le_mul_of_nonneg_left (norm_sub_le_four_of_mem_halfStripRect hz₁.2 hz₂.2)
          (by positivity)
    _ ≤ constB * Real.exp (-v.1.1) := by
        have := mul_le_mul_of_nonneg_right hpi (Real.exp_pos (-v.1.1 : ℝ)).le; linarith

/-- Finite support bounding the target indices `(σ₀, l, σ₁)` of nonempty cells of
$\mathcal{R}_{\mathbf{c}}^1$ inside $R_k^{c_0}$. -/
noncomputable def rightSliceSupport (k : ℤ) : Finset (Bool × ℤ × Bool) :=
  (Finset.univ : Finset Bool) ×ˢ
    (Finset.Icc (-⌈Real.exp ((k : ℝ) + 1)⌉ - 1) ⌈Real.exp ((k : ℝ) + 1)⌉ ×ˢ
      (Finset.univ : Finset Bool))

lemma rightSliceSupport_card_le {k : ℤ} (hk : 100 ≤ k) :
    ((rightSliceSupport k).card : ℝ) ≤ constA * Real.exp k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
  let N : ℤ := ⌈Real.exp ((k : ℝ) + 1)⌉
  have hN_nonneg : 0 ≤ N := Int.ceil_nonneg (Real.exp_pos _).le
  have hsupp_card : (rightSliceSupport k).card = 4 * (2 * N + 2).toNat := by
    unfold rightSliceSupport
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool, Int.card_Icc]
    rw [show N + 1 - (-N - 1) = 2 * N + 2 by ring]; ring
  have htoNat : ((2 * N + 2).toNat : ℝ) = 2 * (N : ℝ) + 2 := by
    exact_mod_cast (Int.toNat_of_nonneg (by omega) : ((2 * N + 2).toNat : ℤ) = 2 * N + 2)
  have hN_lt := Int.ceil_lt_add_one (Real.exp ((k : ℝ) + 1))
  have hexp_k1 : Real.exp ((k : ℝ) + 1) = Real.exp 1 * Real.exp k := by rw [add_comm, Real.exp_add]
  have he1_lt := real_exp_one_lt_three
  have hek_ge : (2 : ℝ) ≤ Real.exp k := by linarith [Real.add_one_le_exp (k : ℝ)]
  rw [hsupp_card, Nat.cast_mul, Nat.cast_ofNat, htoNat, constA_def]
  nlinarith [Real.exp_pos (k : ℝ)]

lemma mem_rightSliceSupport_of_nonempty {M : ℝ} {c : Itinerary} {k : ℤ} (hk : ⌊M⌋ ≤ k)
    {p : Bool × ℤ × Bool}
    (hne : (rightLevelOneCell M c (⟨k, hk⟩, p.1, p.2.1, p.2.2)).Nonempty) :
    p ∈ rightSliceSupport k := by
  obtain ⟨z, hz⟩ := hne; rw [mem_rightLevelOneCell_iff] at hz
  have hexp_norm : ‖Complex.exp z‖ < Real.exp ((k : ℝ) + 1) := by
    rw [Complex.norm_exp]; exact Real.exp_lt_exp.mpr hz.1.1.2.2
  have hre_abs := Complex.abs_re_le_norm (Complex.exp z)
  have hceil := Int.le_ceil (Real.exp ((k : ℝ) + 1))
  unfold rightSliceSupport
  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and, and_true]
  refine ⟨?_, ?_⟩
  · by_contra hlt; push Not at hlt
    have h1 : (p.2.1 : ℝ) + 1 ≤ ((-⌈Real.exp ((k : ℝ) + 1)⌉ - 1 : ℤ) : ℝ) := by exact_mod_cast hlt
    push_cast at h1; linarith [(abs_le.mp hre_abs).1, hz.2.1.2.2]
  · by_contra hgt; push Not at hgt
    have h1 : (⌈Real.exp ((k : ℝ) + 1)⌉ : ℝ) + 1 ≤ (p.2.1 : ℝ) := by exact_mod_cast hgt
    linarith [(abs_le.mp hre_abs).2, hz.2.1.2.1]

/-- Count bound `\eqref{eq:R_no_ele_estimate}`: for $M \ge 100$ and $k \ge \lfloor M \rfloor$, at
most $A e^k$ cells of $\mathcal{R}_{\mathbf{c}}^1$ inside $R_k^{c_0}$ are nonempty. -/
theorem rightLevelOneCell_nonempty_ncard_le {M : ℝ} (hM : 100 ≤ M) (c : Itinerary)
    {k : ℤ} (hk : ⌊M⌋ ≤ k) :
    {p : Bool × ℤ × Bool |
      (rightLevelOneCell M c (⟨k, hk⟩, p.1, p.2.1, p.2.2)).Nonempty}.Finite ∧
    ({p : Bool × ℤ × Bool |
      (rightLevelOneCell M c (⟨k, hk⟩, p.1, p.2.1, p.2.2)).Nonempty}.ncard : ℝ) ≤
      constA * Real.exp k := by
  classical
  let F := (rightSliceSupport k).filter fun p ↦
    (rightLevelOneCell M c (⟨k, hk⟩, p.1, p.2.1, p.2.2)).Nonempty
  have hsub : {p : Bool × ℤ × Bool |
      (rightLevelOneCell M c (⟨k, hk⟩, p.1, p.2.1, p.2.2)).Nonempty} ⊆ (F : Set _) :=
    fun _ hp ↦ Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨mem_rightSliceSupport_of_nonempty hk hp, hp⟩)
  refine ⟨F.finite_toSet.subset hsub, ?_⟩
  have hncard_le : ({p : Bool × ℤ × Bool |
      (rightLevelOneCell M c (⟨k, hk⟩, p.1, p.2.1, p.2.2)).Nonempty}.ncard : ℝ) ≤
      (rightSliceSupport k).card := by
    exact_mod_cast (Set.ncard_le_ncard hsub F.finite_toSet).trans
      ((Set.ncard_coe_finset F).le.trans (Finset.card_filter_le _ _))
  exact hncard_le.trans (rightSliceSupport_card_le ((Int.le_floor.mpr hM).trans hk))

/-- Per-strip right-level-one sum bound `\eqref{eq:R<e^-k}`. -/
theorem tsum_rightLevelOneCell_strip_le {M δ : ℝ} (hM : 100 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (c : Itinerary) {k : ℤ} (hk : ⌊M⌋ ≤ k) :
    Summable (fun p : Bool × ℤ × Bool ↦
      (Metric.diam (rightLevelOneCell M c (⟨k, hk⟩, p.1, p.2.1, p.2.2))) ^ (1 + δ)) ∧
    ∑' p : Bool × ℤ × Bool,
      (Metric.diam (rightLevelOneCell M c (⟨k, hk⟩, p.1, p.2.1, p.2.2))) ^ (1 + δ) ≤
      constC * Real.exp (-(k : ℝ) * δ) := by
  classical
  let F := (rightSliceSupport k).filter fun p ↦
    (rightLevelOneCell M c (⟨k, hk⟩, p.1, p.2.1, p.2.2)).Nonempty
  have h1d_pos : 0 < 1 + δ := by linarith
  have hzero : ∀ p ∉ F,
      (Metric.diam (rightLevelOneCell M c (⟨k, hk⟩, p.1, p.2.1, p.2.2))) ^ (1 + δ) = 0 := by
    intro p hp
    have hemp : rightLevelOneCell M c (⟨k, hk⟩, p.1, p.2.1, p.2.2) = ∅ := by
      by_contra hne; have hne' := Set.nonempty_iff_ne_empty.mpr hne
      exact hp (Finset.mem_filter.mpr ⟨mem_rightSliceSupport_of_nonempty hk hne', hne'⟩)
    rw [hemp, Metric.diam_empty, Real.zero_rpow h1d_pos.ne']
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero]
  have hterm : ∀ p ∈ F,
      (Metric.diam (rightLevelOneCell M c (⟨k, hk⟩, p.1, p.2.1, p.2.2))) ^ (1 + δ) ≤
        constB ^ 2 * Real.exp (-(k : ℝ) * (1 + δ)) := by
    intro p _
    have hrpow := Real.rpow_le_rpow Metric.diam_nonneg
      (rightLevelOneCell_diam_le M c (⟨k, hk⟩, p.1, p.2.1, p.2.2)) h1d_pos.le
    rw [Real.mul_rpow constB_pos.le (Real.exp_pos _).le, ← Real.exp_mul] at hrpow
    have hB_le : constB ^ (1 + δ) ≤ constB ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by rw [constB_def]; norm_num) (by linarith)
    rw [Real.rpow_two] at hB_le
    exact hrpow.trans (mul_le_mul_of_nonneg_right hB_le (Real.exp_pos _).le)
  have hF_eq : (F : Set _) = {p : Bool × ℤ × Bool |
      (rightLevelOneCell M c (⟨k, hk⟩, p.1, p.2.1, p.2.2)).Nonempty} := by
    ext p; simp only [F, Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq,
      and_iff_right_iff_imp]; exact mem_rightSliceSupport_of_nonempty hk
  have hcard : (F.card : ℝ) ≤ constA * Real.exp k := by
    have hnc := (rightLevelOneCell_nonempty_ncard_le hM c hk).2
    rwa [← hF_eq, Set.ncard_coe_finset] at hnc
  have hexp_id : Real.exp (k : ℝ) * Real.exp (-(k : ℝ) * (1 + δ)) = Real.exp (-(k : ℝ) * δ) := by
    rw [← Real.exp_add]; ring_nf
  calc ∑ p ∈ F, (Metric.diam (rightLevelOneCell M c (⟨k, hk⟩, p.1, p.2.1, p.2.2))) ^ (1 + δ)
      ≤ (F.card : ℝ) * (constB ^ 2 * Real.exp (-(k : ℝ) * (1 + δ))) := by
        simpa using Finset.sum_le_sum hterm
    _ ≤ (constA * Real.exp k) * (constB ^ 2 * Real.exp (-(k : ℝ) * (1 + δ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = constC * Real.exp (-(k : ℝ) * δ) := by rw [constC_def, ← hexp_id]; ring

lemma tsum_shifted_exp_neg_mul {k₀ : ℤ} {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ ↦ Real.exp (-((k₀ + (n : ℤ) : ℤ) : ℝ) * δ)) ∧
    ∑' n : ℕ, Real.exp (-((k₀ + (n : ℤ) : ℤ) : ℝ) * δ) =
      Real.exp (-(k₀ : ℝ) * δ) / (1 - Real.exp (-δ)) := by
  have hgeom := hasSum_geometric_of_lt_one (Real.exp_pos (-δ)).le
    (Real.exp_lt_one_iff.mpr (by linarith))
  have hterm : ∀ n : ℕ, Real.exp (-((k₀ + (n : ℤ) : ℤ) : ℝ) * δ) =
      Real.exp (-(k₀ : ℝ) * δ) * (Real.exp (-δ)) ^ n := fun n ↦ by
    push_cast; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hsum := hgeom.mul_left (Real.exp (-(k₀ : ℝ) * δ)); simp only [← hterm] at hsum
  exact ⟨hsum.summable, by rw [hsum.tsum_eq, div_eq_mul_inv]⟩

/-- Total right-level-one sum bound `\eqref{eq:R<1}`. -/
theorem tsum_rightLevelOneCell_le {M δ : ℝ} (hM : 100 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (c : Itinerary) :
    Summable (fun v : rightLevelOneIndex M ↦
      (Metric.diam (rightLevelOneCell M c v)) ^ (1 + δ)) ∧
    ∑' v : rightLevelOneIndex M, (Metric.diam (rightLevelOneCell M c v)) ^ (1 + δ) ≤
      constC * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) := by
  classical
  let e : (ℕ × (Bool × ℤ × Bool)) ≃ rightLevelOneIndex M :=
    { toFun := fun ⟨n, σ₀, l, σ₁⟩ ↦ (⟨⌊M⌋ + (n : ℤ), by omega⟩, σ₀, l, σ₁)
      invFun := fun ⟨⟨k, _⟩, σ₀, l, σ₁⟩ ↦ ((k - ⌊M⌋).toNat, σ₀, l, σ₁)
      left_inv := fun ⟨n, σ₀, l, σ₁⟩ ↦ by
        simp only [Prod.mk.injEq, and_true]
        omega
      right_inv := fun ⟨⟨k, hk⟩, σ₀, l, σ₁⟩ ↦ by
        simp only [Prod.mk.injEq, Subtype.mk.injEq, and_true]
        omega }
  have hslice : ∀ n : ℕ,
      Summable (fun p : Bool × ℤ × Bool ↦
        (Metric.diam (rightLevelOneCell M c (e (n, p)))) ^ (1 + δ)) ∧
      ∑' p : Bool × ℤ × Bool, (Metric.diam (rightLevelOneCell M c (e (n, p)))) ^ (1 + δ) ≤
        constC * Real.exp (-((⌊M⌋ + (n : ℤ) : ℤ) : ℝ) * δ) := fun n ↦
    tsum_rightLevelOneCell_strip_le hM hδ0 hδ1 c (by omega : ⌊M⌋ ≤ ⌊M⌋ + (n : ℤ))
  have houter := tsum_shifted_exp_neg_mul (k₀ := ⌊M⌋) hδ0
  have houter_dom : Summable (fun n : ℕ ↦
      ∑' p : Bool × ℤ × Bool, (Metric.diam (rightLevelOneCell M c (e (n, p)))) ^ (1 + δ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _)
      (fun n ↦ (hslice n).2) (houter.1.mul_left constC)
  have hprod_sum : Summable (fun q : ℕ × (Bool × ℤ × Bool) ↦
      (Metric.diam (rightLevelOneCell M c (e q))) ^ (1 + δ)) :=
    (summable_prod_of_nonneg fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _).mpr
      ⟨fun n ↦ (hslice n).1, houter_dom⟩
  refine ⟨e.summable_iff.mp hprod_sum, ?_⟩
  rw [← e.tsum_eq (fun v ↦ (Metric.diam (rightLevelOneCell M c v)) ^ (1 + δ)), hprod_sum.tsum_prod]
  calc ∑' n : ℕ, ∑' p : Bool × ℤ × Bool,
        (Metric.diam (rightLevelOneCell M c (e (n, p)))) ^ (1 + δ)
      ≤ ∑' n : ℕ, constC * Real.exp (-((⌊M⌋ + (n : ℤ) : ℤ) : ℝ) * δ) :=
        houter_dom.tsum_le_tsum (fun n ↦ (hslice n).2) (houter.1.mul_left constC)
    _ = constC * (Real.exp (-(⌊M⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) := by
        rw [tsum_mul_left, houter.2]

end Papers.arxiv_2608_16445
