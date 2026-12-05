module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnankan Landry Regis N'guessan, "FI-KAN:
   Fractal Interpolation Kolmogorov-Arnold Networks", arXiv:2603.28288 (v1),
   https://arxiv.org/abs/2603.28288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.BoxDimension
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Papers.arxiv_2603_28288.FIF

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fractal Dimension of Fractal Interpolation Functions

Formalization of Barnsley's box-counting dimension theorem for the graph of a univariate
fractal interpolation function (FIF) on a uniform grid, together with non-collinearity witnesses
for interior Kronecker ordinate data and a sharpness counterexample for collinear ordinate data,
from `arXiv:2603.28288v1`.

## Main declarations

* `Papers.arxiv_2603_28288.fifGraphSet`, `isCompact_fifGraphSet`, `isBounded_fifGraphSet`:
  the graph `{(x, f*(x)) | x ∈ [a, b]} ⊆ ℝ × ℝ` of the FIF and its compactness and boundedness.
* `Papers.arxiv_2603_28288.NonCollinearData`, `nonCollinearData_kroneckerOrd`: non-collinearity
  predicate for uniform-grid interpolation ordinates and verification for interior Kronecker
  delta vectors.
* `Papers.arxiv_2603_28288.one_le_lowerBoxDim_fifGraphSet`: universal lower bound
  `1 ≤ Metric.lowerBoxDim (fifGraphSet ...)` via Lipschitz projection onto `[a, b]`.
* `Papers.arxiv_2603_28288.upperBoxDim_fifGraphSet_eq_one_of_sum_le_one`,
  `lowerBoxDim_fifGraphSet_eq_one_of_sum_le_one`: subcritical and critical regime
  `∑ i, |d i| ≤ 1`, where both lower and upper box-counting dimensions equal `1`.
* `Papers.arxiv_2603_28288.lowerBoxDim_fifGraphSet_eq_of_sum_gt_one`,
  `upperBoxDim_fifGraphSet_eq_of_sum_gt_one`: supercritical regime `1 < ∑ i, |d i|` under
  non-collinearity of the interpolation ordinates, where both lower and upper box-counting
  dimensions equal `1 + log(∑ i, |d i|) / log N`.
* `Papers.arxiv_2603_28288.upperBoxDim_fifGraphSet_zero_ord_eq_one`: sharpness counterexample
  with collinear ordinates `y = 0` and `∑ i, |d i| = 3 / 2 > 1` whose graph has upper
  box-counting dimension `1`.

## Source correspondence

* Theorem `\label{thm:fractal-dim}` (`main.tex`, lines 311--322)
* Remark `\label{rem:ci-zero}` (`main.tex`, lines 339--345)

## Formalization Notes

Theorem `\label{thm:fractal-dim}` in `arXiv:2603.28288v1` omits the standard non-collinearity
hypothesis on the interpolation points `(x_i, y_i)` when `∑_i |d_i| > 1`; see
`upperBoxDim_fifGraphSet_zero_ord_eq_one` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_28288

open Bornology Filter Set
open scoped ENNReal NNReal Topology

section GraphAndNonCollinearity

/-- The graph `{(x, f*(x)) | x ∈ [a, b]} ⊆ ℝ × ℝ` of the fractal interpolation function. -/
def fifGraphSet {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) : Set (ℝ × ℝ) :=
  Set.range fun x : Set.Icc a b ↦ (x.1, fif hab hN y d hd x)

/-- Membership characterization for `fifGraphSet`. -/
@[simp]
theorem mem_fifGraphSet {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (p : ℝ × ℝ) :
    p ∈ fifGraphSet hab hN y d hd ↔
      ∃ x : Set.Icc a b, (x.1, fif hab hN y d hd x) = p :=
  Iff.rfl

/-- The graph `fifGraphSet` is compact in `ℝ × ℝ`. -/
theorem isCompact_fifGraphSet {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) :
    IsCompact (fifGraphSet hab hN y d hd) :=
  isCompact_range (continuous_subtype_val.prodMk (fif hab hN y d hd).continuous)

/-- The graph `fifGraphSet` is bounded in `ℝ × ℝ`. -/
theorem isBounded_fifGraphSet {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) :
    Bornology.IsBounded (fifGraphSet hab hN y d hd) :=
  (isCompact_fifGraphSet hab hN y d hd).isBounded

/-- Non-collinearity of interpolation ordinates `y : Fin (N + 1) → ℝ` on a uniform grid: at least
one node `(x_i, y_i)` does not lie on the chord joining `(x_0, y_0)` and `(x_N, y_N)`. -/
def NonCollinearData {N : ℕ} (y : Fin (N + 1) → ℝ) : Prop :=
  ∃ i : Fin (N + 1), y i ≠ y 0 + (y (Fin.last N) - y 0) * ((i : ℝ) / N)

/-- Every Kronecker delta ordinate vector (`2 ≤ N`) is non-collinear. -/
theorem nonCollinearData_kroneckerOrd {N : ℕ} (hN2 : 2 ≤ N) (j : Fin (N + 1)) :
    NonCollinearData (kroneckerOrd N j) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_two hN2)
  have hN2' : (2 : ℝ) ≤ N := Nat.cast_le.2 hN2
  rcases eq_or_ne j 0 with rfl | hj0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    have h10 : (⟨1, by omega⟩ : Fin (N + 1)) ≠ 0 := by simp [Fin.ext_iff]
    have hlast0 : Fin.last N ≠ 0 := by simp [Fin.ext_iff]; omega
    simp only [kroneckerOrd_def, h10, hlast0, ↓reduceIte, Nat.cast_one]
    intro hEq
    have : (N : ℝ) = 1 := by field_simp [hN_pos.ne'] at hEq; linarith
    linarith
  · rcases eq_or_ne j (Fin.last N) with rfl | hjN
    · refine ⟨⟨1, by omega⟩, ?_⟩
      have h1N : (⟨1, by omega⟩ : Fin (N + 1)) ≠ Fin.last N := by simp [Fin.ext_iff]; omega
      have h0N : (0 : Fin (N + 1)) ≠ Fin.last N := by simp [Fin.ext_iff]; omega
      simp only [kroneckerOrd_def, h1N, h0N, ↓reduceIte, Nat.cast_one, sub_zero, zero_add, one_mul]
      exact (div_pos zero_lt_one hN_pos).ne
    · refine ⟨j, ?_⟩
      simp [kroneckerOrd_def, hj0.symm, hjN.symm]

private theorem coveringNumber_fifGraphSet_ne_top {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε (fifGraphSet hab hN y d hd) ≠ ⊤ := by
  have htb : TotallyBounded (fifGraphSet hab hN y d hd) :=
    (isCompact_fifGraphSet hab hN y d hd).totallyBounded
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.1 htb ((ε : ℝ) / 2) (half_pos (NNReal.coe_pos.2 hε))
  have hcov : Metric.IsCover (ε / 2) (fifGraphSet hab hN y d hd) t := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro p hp
    rcases mem_iUnion₂.1 (ht_cov hp) with ⟨c, hc, hpc⟩
    rw [Metric.mem_ball] at hpc
    refine mem_iUnion₂.2 ⟨c, hc, ?_⟩
    rw [Metric.mem_closedBall, NNReal.coe_div, NNReal.coe_ofNat]
    exact hpc.le
  have h2 : 2 * (ε / 2) = ε := mul_div_cancel₀ ε (by norm_num : (2 : ℝ≥0) ≠ 0)
  have hle : Metric.coveringNumber ε (fifGraphSet hab hN y d hd) ≤ ht_fin.toFinset.card := by
    rw [← h2]
    refine (Metric.coveringNumber_two_mul_le_externalCoveringNumber (ε / 2) _).trans ?_
    refine hcov.externalCoveringNumber_le_encard.trans_eq ?_
    rw [← Set.encard_coe_eq_coe_finsetCard, ht_fin.coe_toFinset]
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle

end GraphAndNonCollinearity

section UniversalLowerBound

private theorem biLipschitzOnWith_affine_Icc {a b : ℝ} (hab : a < b) :
    let K : ℝ≥0 := ⟨b - a, (sub_pos.2 hab).le⟩
    BiLipschitzOnWith K⁻¹ K (fun t : ℝ ↦ a + t * (b - a)) (Set.Icc 0 1) := by
  intro K
  have hba : 0 < b - a := sub_pos.2 hab
  have hK_pos : 0 < K := hba
  have hdist : ∀ t₁ t₂ : ℝ, dist (a + t₁ * (b - a)) (a + t₂ * (b - a)) = (K : ℝ) * dist t₁ t₂ := by
    intro t₁ t₂
    rw [Real.dist_eq, Real.dist_eq]
    have heq : (a + t₁ * (b - a)) - (a + t₂ * (b - a)) = (b - a) * (t₁ - t₂) := by ring
    rw [heq, abs_mul, abs_of_pos hba]
    rfl
  rw [biLipschitzOnWith_iff_dist]
  refine fun t₁ _ t₂ _ ↦ ⟨?_, (hdist t₁ t₂).le⟩
  rw [hdist, NNReal.coe_inv, ← mul_assoc, inv_mul_cancel₀ (NNReal.coe_pos.2 hK_pos).ne', one_mul]

private theorem image_affine_Icc {a b : ℝ} (hab : a < b) :
    (fun t : ℝ ↦ a + t * (b - a)) '' Set.Icc 0 1 = Set.Icc a b := by
  have hba : 0 < b - a := sub_pos.2 hab
  ext x
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hax, hxb⟩
    refine ⟨(x - a) / (b - a),
      ⟨div_nonneg (sub_nonneg.2 hax) hba.le, (div_le_one hba).2 (by linarith)⟩, ?_⟩
    rw [div_mul_cancel₀ _ hba.ne']
    ring

private theorem lowerBoxDim_Icc_eq_one {a b : ℝ} (hab : a < b) :
    Metric.lowerBoxDim (Set.Icc a b) = 1 := by
  rw [← image_affine_Icc hab, (biLipschitzOnWith_affine_Icc hab).lowerBoxDim_image,
    Metric.lowerBoxDim_Icc_zero_one]

/-- Universal lower bound `1 ≤ Metric.lowerBoxDim (fifGraphSet ...)` via Lipschitz projection
onto `[a, b]`. -/
theorem one_le_lowerBoxDim_fifGraphSet {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) :
    1 ≤ Metric.lowerBoxDim (fifGraphSet hab hN y d hd) := by
  have hfst_img : Prod.fst '' fifGraphSet hab hN y d hd = Set.Icc a b := by
    ext x
    simp only [Set.mem_image, mem_fifGraphSet, Set.mem_Icc]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact z.2
    · intro hx
      exact ⟨(x, fif hab hN y d hd ⟨x, hx⟩), ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  have hfst_lip : LipschitzOnWith 1 (Prod.fst : ℝ × ℝ → ℝ) (fifGraphSet hab hN y d hd) :=
    LipschitzWith.prod_fst.lipschitzOnWith
  have hcov_le : ∀ ε : ℝ≥0,
      Metric.coveringNumber ε (Set.Icc a b) ≤
        Metric.coveringNumber ε (fifGraphSet hab hN y d hd) := by
    intro ε
    simpa [hfst_img] using Metric.coveringNumber_image_le_of_lipschitzOnWith (ε := ε) hfst_lip
  rw [← lowerBoxDim_Icc_eq_one hab]
  refine le_iInf₂ fun s ⟨C, _, hC⟩ ↦ ?_
  refine Metric.lowerBoxDim_le_of_hasLowerBoxScaling (C := C)
    ⟨Metric.isBounded_Icc a b, fun δ hδ ↦ ?_⟩
  obtain ⟨ε, hε0, hεδ, hcov⟩ := hC hδ
  exact ⟨ε, hε0, hεδ, (ENat.toENNReal_mono (hcov_le ε)).trans hcov⟩

end UniversalLowerBound

section IteratedSubintervals

private def iterSubMap (a b : ℝ) (N : ℕ) : ∀ {k : ℕ}, (Fin k → Fin N) → ℝ → ℝ
  | 0, _, x => x
  | _ + 1, σ, x => affineSubMap a b N (σ 0) (iterSubMap a b N (Fin.tail σ) x)

private theorem iterSubMap_mem_Icc {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 0 < N) :
    ∀ {k : ℕ} (σ : Fin k → Fin N) {x : ℝ}, x ∈ Set.Icc a b → iterSubMap a b N σ x ∈ Set.Icc a b
  | 0, _, _, hx => hx
  | _ + 1, σ, _, hx => affineSubMap_mem_Icc hab hN (σ 0) (iterSubMap_mem_Icc hab hN (Fin.tail σ) hx)

private def iterSubPt {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {k : ℕ} (σ : Fin k → Fin N) (u : Set.Icc a b) : Set.Icc a b :=
  ⟨iterSubMap a b N σ u.1, iterSubMap_mem_Icc hab.le hN σ u.2⟩

private theorem iterSubMap_sub (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    ∀ {k : ℕ} (σ : Fin k → Fin N) (u v : ℝ),
      iterSubMap a b N σ u - iterSubMap a b N σ v = (u - v) / (N : ℝ) ^ k
  | 0, _, u, v => by simp [iterSubMap]
  | k + 1, σ, u, v => by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    calc
      iterSubMap a b N σ u - iterSubMap a b N σ v
        = (iterSubMap a b N (Fin.tail σ) u - iterSubMap a b N (Fin.tail σ) v) / N := by
            simp only [iterSubMap, affineSubMap_def]; ring
      _ = ((u - v) / (N : ℝ) ^ k) / N := by
            rw [iterSubMap_sub a b hN (Fin.tail σ) u v]
      _ = (u - v) / (N : ℝ) ^ (k + 1) := by
            rw [pow_succ]; field_simp [hN0]

private theorem exists_iterSubMap_pt {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 0 < N) :
    ∀ (k : ℕ) (x : Set.Icc a b),
      ∃ (σ : Fin k → Fin N) (u : Set.Icc a b), iterSubMap a b N σ u.1 = x.1
  | 0, x => ⟨Fin.elim0, x, rfl⟩
  | k + 1, x => by
    obtain ⟨i₀, hx₀⟩ := exists_mem_uniformGrid_Icc hab hN x.2
    let w : Set.Icc a b := ⟨affineSubMapInv a b N i₀ x.1, affineSubMapInv_mem_Icc hN hx₀⟩
    obtain ⟨τ, u, hu⟩ := exists_iterSubMap_pt hab hN k w
    refine ⟨Fin.cons i₀ τ, u, ?_⟩
    simp [iterSubMap, hu, w, hN]

private theorem iterSubMap_snoc (a b : ℝ) (N : ℕ) :
    ∀ {m : ℕ} (τ : Fin m → Fin N) (i : Fin N) (x : ℝ),
      iterSubMap a b N (Fin.snoc (α := fun _ ↦ Fin N) τ i) x =
        iterSubMap a b N τ (affineSubMap a b N i x)
  | 0, _, _, _ => rfl
  | m + 1, τ, i, x => by
    have h0 : Fin.snoc (α := fun _ ↦ Fin N) τ i 0 = τ 0 := rfl
    have htail : Fin.tail (Fin.snoc (α := fun _ ↦ Fin N) τ i) =
        Fin.snoc (α := fun _ ↦ Fin N) (Fin.tail τ) i := by
      ext r
      simp only [Fin.tail, Fin.snoc, Fin.val_succ, add_lt_add_iff_right]
      split_ifs <;> rfl
    calc
      iterSubMap a b N (Fin.snoc (α := fun _ ↦ Fin N) τ i) x
        = affineSubMap a b N (Fin.snoc (α := fun _ ↦ Fin N) τ i 0)
            (iterSubMap a b N (Fin.tail (Fin.snoc (α := fun _ ↦ Fin N) τ i)) x) := rfl
      _ = affineSubMap a b N (τ 0)
            (iterSubMap a b N (Fin.snoc (α := fun _ ↦ Fin N) (Fin.tail τ) i) x) := by
          rw [h0, htail]
      _ = affineSubMap a b N (τ 0)
            (iterSubMap a b N (Fin.tail τ) (affineSubMap a b N i x)) := by
          rw [iterSubMap_snoc a b N (Fin.tail τ) i x]

private theorem affineSubMap_le_of_lt {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 0 < N)
    {i j : Fin N} (hij : i < j) {u v : ℝ} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) :
    affineSubMap a b N i u ≤ affineSubMap a b N j v := by
  have h1 := (affineSubMap_mem_subIcc hN i hu).2
  have h2 := (affineSubMap_mem_subIcc hN j hv).1
  have hle : i.succ ≤ j.castSucc := Fin.mk_le_mk.2 (Nat.succ_le_of_lt hij)
  exact h1.trans ((uniformGrid_mono hab hN hle).trans h2)

private theorem iterSubMap_disjoint_strip {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 0 < N) :
    ∀ {m : ℕ} {τ₁ τ₂ : Fin m → Fin N}, τ₁ ≠ τ₂ →
      iterSubMap a b N τ₁ b ≤ iterSubMap a b N τ₂ a ∨
        iterSubMap a b N τ₂ b ≤ iterSubMap a b N τ₁ a
  | 0, τ₁, τ₂, hne => False.elim (hne (Subsingleton.elim τ₁ τ₂))
  | m + 1, τ₁, τ₂, hne => by
    have hb : b ∈ Set.Icc a b := Set.right_mem_Icc.2 hab
    have ha : a ∈ Set.Icc a b := Set.left_mem_Icc.2 hab
    by_cases h0 : τ₁ 0 = τ₂ 0
    · have htail : Fin.tail τ₁ ≠ Fin.tail τ₂ := fun ht ↦ hne (by
        ext r
        cases r using Fin.cases with
        | zero => exact congrArg Fin.val h0
        | succ s => exact congrArg Fin.val (congrFun ht s))
      have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
      rcases iterSubMap_disjoint_strip hab hN htail with h12 | h21
      · left
        simp only [iterSubMap, h0, affineSubMap_def]
        gcongr
      · right
        simp only [iterSubMap, h0, affineSubMap_def]
        gcongr
    · rcases lt_or_gt_of_ne h0 with hlt | hgt
      · left
        exact affineSubMap_le_of_lt hab hN hlt
          (iterSubMap_mem_Icc hab hN _ hb) (iterSubMap_mem_Icc hab hN _ ha)
      · right
        exact affineSubMap_le_of_lt hab hN hgt
          (iterSubMap_mem_Icc hab hN _ hb) (iterSubMap_mem_Icc hab hN _ ha)

private def stripHeightBound (a b : ℝ) {N : ℕ} (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ)
    (M : ℝ) : ∀ {k : ℕ}, (Fin k → Fin N) → ℝ
  | 0, _ => M
  | m + 1, σ =>
    |fifShear a b y d (σ 0)| * ((b - a) / (N : ℝ) ^ m) +
      |d (σ 0)| * stripHeightBound a b y d M (Fin.tail σ)

private theorem stripHeightBound_nonneg {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∀ {k : ℕ} (σ : Fin k → Fin N), 0 ≤ stripHeightBound a b y d M σ
  | 0, _ => hM
  | m + 1, σ => by
    have hba : 0 ≤ b - a := (sub_pos.2 hab).le
    have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ m := by positivity
    have h1 := stripHeightBound_nonneg hab hN y d hM (Fin.tail σ)
    unfold stripHeightBound
    positivity

private theorem abs_fif_iterSubPt_sub_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1)
    {M : ℝ} (hM : ∀ u v : Set.Icc a b, |fif hab hN y d hd u - fif hab hN y d hd v| ≤ M) :
    ∀ {k : ℕ} (σ : Fin k → Fin N) (u v : Set.Icc a b),
      |fif hab hN y d hd (iterSubPt hab hN σ u) - fif hab hN y d hd (iterSubPt hab hN σ v)| ≤
        stripHeightBound a b y d M σ
  | 0, _, u, v => hM u v
  | m + 1, σ, u, v => by
    have h1 := fif_rb_eq hab hN y d hd (σ 0) (iterSubPt hab hN (Fin.tail σ) u)
    have h2 := fif_rb_eq hab hN y d hd (σ 0) (iterSubPt hab hN (Fin.tail σ) v)
    have hdiff :
        fif hab hN y d hd (iterSubPt hab hN σ u) - fif hab hN y d hd (iterSubPt hab hN σ v) =
          fifShear a b y d (σ 0) *
              (iterSubMap a b N (Fin.tail σ) u.1 - iterSubMap a b N (Fin.tail σ) v.1) +
            d (σ 0) *
              (fif hab hN y d hd (iterSubPt hab hN (Fin.tail σ) u) -
                fif hab hN y d hd (iterSubPt hab hN (Fin.tail σ) v)) := by
      change fif hab hN y d hd
        ⟨affineSubMap a b N (σ 0) (iterSubPt hab hN (Fin.tail σ) u).1, _⟩ -
        fif hab hN y d hd
          ⟨affineSubMap a b N (σ 0) (iterSubPt hab hN (Fin.tail σ) v).1, _⟩ = _
      rw [h1, h2]
      dsimp only [iterSubPt]
      ring
    have hsub := iterSubMap_sub a b hN (Fin.tail σ) u.1 v.1
    have huv : |u.1 - v.1| ≤ b - a :=
      abs_le.2 ⟨by linarith [u.2.1, v.2.2], by linarith [u.2.2, v.2.1]⟩
    have hNpow : (0 : ℝ) < (N : ℝ) ^ m := pow_pos (Nat.cast_pos.2 hN) m
    have hx_le : |iterSubMap a b N (Fin.tail σ) u.1 - iterSubMap a b N (Fin.tail σ) v.1| ≤
        (b - a) / (N : ℝ) ^ m := by
      rw [hsub, abs_div, abs_of_pos hNpow]
      exact div_le_div_of_nonneg_right huv hNpow.le
    have hy_le := abs_fif_iterSubPt_sub_le hab hN y d hd hM (Fin.tail σ) u v
    calc
      |fif hab hN y d hd (iterSubPt hab hN σ u) - fif hab hN y d hd (iterSubPt hab hN σ v)|
        ≤ |fifShear a b y d (σ 0) *
              (iterSubMap a b N (Fin.tail σ) u.1 - iterSubMap a b N (Fin.tail σ) v.1)| +
            |d (σ 0) *
              (fif hab hN y d hd (iterSubPt hab hN (Fin.tail σ) u) -
                fif hab hN y d hd (iterSubPt hab hN (Fin.tail σ) v))| := by
          rw [hdiff]; exact abs_add_le _ _
      _ = |fifShear a b y d (σ 0)| *
              |iterSubMap a b N (Fin.tail σ) u.1 - iterSubMap a b N (Fin.tail σ) v.1| +
            |d (σ 0)| *
              |fif hab hN y d hd (iterSubPt hab hN (Fin.tail σ) u) -
                fif hab hN y d hd (iterSubPt hab hN (Fin.tail σ) v)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |fifShear a b y d (σ 0)| * ((b - a) / (N : ℝ) ^ m) +
            |d (σ 0)| * stripHeightBound a b y d M (Fin.tail σ) :=
          add_le_add (mul_le_mul_of_nonneg_left hx_le (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hy_le (abs_nonneg _))

private theorem sum_stripHeightBound_succ (a b : ℝ) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (M : ℝ) (k : ℕ) :
    ∑ σ : Fin (k + 1) → Fin N, stripHeightBound a b y d M σ =
      (∑ i : Fin N, |fifShear a b y d i|) * (b - a) +
        (∑ i : Fin N, |d i|) * ∑ τ : Fin k → Fin N, stripHeightBound a b y d M τ := by
  let e : Fin N × (Fin k → Fin N) ≃ (Fin (k + 1) → Fin N) :=
    Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin N)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hterm : ∀ (i : Fin N) (τ : Fin k → Fin N),
      stripHeightBound a b y d M (e (i, τ)) =
        |fifShear a b y d i| * ((b - a) / (N : ℝ) ^ k) +
          |d i| * stripHeightBound a b y d M τ := by
    intro i τ
    simp [stripHeightBound, e]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have hNpow : (N : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.2 hN.ne')
  have hcancel :
      ((N ^ k : ℕ) : ℝ) * ((∑ i : Fin N, |fifShear a b y d i|) * ((b - a) / (N : ℝ) ^ k)) =
        (∑ i : Fin N, |fifShear a b y d i|) * (b - a) := by
    push_cast
    field_simp [hNpow]
  rw [hcancel]

private theorem sum_stripHeightBound_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) {M : ℝ} (hM : 0 ≤ M) (k : ℕ) :
    ∑ σ : Fin k → Fin N, stripHeightBound a b y d M σ ≤
      (M + (k : ℝ) * ((∑ i : Fin N, |fifShear a b y d i|) * (b - a))) *
        (max (∑ i : Fin N, |d i|) 1) ^ k := by
  let Cs : ℝ := (∑ i : Fin N, |fifShear a b y d i|) * (b - a)
  let S : ℝ := ∑ i : Fin N, |d i|
  let B : ℝ := max S 1
  have hCs : 0 ≤ Cs := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (sub_pos.2 hab).le
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB1 : 1 ≤ B := le_max_right S 1
  have hSB : S ≤ B := le_max_left S 1
  induction k with
  | zero =>
    simp [stripHeightBound]
  | succ k ih =>
    rw [sum_stripHeightBound_succ a b hN y d M k]
    change Cs + S * ∑ τ : Fin k → Fin N, stripHeightBound a b y d M τ ≤
      (M + ((k + 1 : ℕ) : ℝ) * Cs) * B ^ (k + 1)
    have hsum_nn : 0 ≤ ∑ τ : Fin k → Fin N, stripHeightBound a b y d M τ :=
      Finset.sum_nonneg fun τ _ ↦ stripHeightBound_nonneg hab hN y d hM τ
    have h1 : Cs ≤ Cs * B ^ (k + 1) :=
      le_mul_of_one_le_right hCs (one_le_pow₀ hB1)
    have h2 : S * ∑ τ : Fin k → Fin N, stripHeightBound a b y d M τ ≤
        B * ((M + (k : ℝ) * Cs) * B ^ k) :=
      mul_le_mul hSB ih hsum_nn (zero_le_one.trans hB1)
    have h3 : B * ((M + (k : ℝ) * Cs) * B ^ k) = (M + (k : ℝ) * Cs) * B ^ (k + 1) := by
      rw [pow_succ]; ring
    push_cast
    linarith

end IteratedSubintervals

section UpperBound

private theorem coveringNumber_fifGraphSet_pow_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (k : ℕ) :
    let M : ℝ := 2 * ‖fif hab hN y d hd‖
    let Cs : ℝ := (∑ i : Fin N, |fifShear a b y d i|) * (b - a)
    let B : ℝ := max (∑ i : Fin N, |d i|) 1
    let C₀ : ℝ := 2 * (M + Cs) / (b - a) + 1
    ((Metric.coveringNumber (Real.toNNReal ((b - a) * (N : ℝ)⁻¹ ^ k))
      (fifGraphSet hab hN y d hd)).toNat : ℝ) ≤
      C₀ * ((k : ℝ) + 1) * ((N : ℝ) * B) ^ k := by
  intro M Cs B C₀
  have hba : 0 < b - a := sub_pos.2 hab
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  let ρ : ℝ := (b - a) * (N : ℝ)⁻¹ ^ k
  have hρ_pos : 0 < ρ := mul_pos hba (pow_pos (inv_pos.2 hN_pos) k)
  let ε : ℝ≥0 := Real.toNNReal (ρ / 2)
  have hε_coe : (ε : ℝ) = ρ / 2 := Real.coe_toNNReal _ (half_pos hρ_pos).le
  have h2ε : 2 * ε = Real.toNNReal ρ := by
    ext
    rw [NNReal.coe_mul, NNReal.coe_ofNat, hε_coe, Real.coe_toNNReal _ hρ_pos.le]
    ring
  have hM_nn : 0 ≤ M := mul_nonneg zero_le_two (norm_nonneg _)
  have hM_osc : ∀ u v : Set.Icc a b,
      |fif hab hN y d hd u - fif hab hN y d hd v| ≤ M := by
    intro u v
    calc
      |fif hab hN y d hd u - fif hab hN y d hd v|
        ≤ |fif hab hN y d hd u| + |fif hab hN y d hd v| := abs_sub _ _
      _ ≤ ‖fif hab hN y d hd‖ + ‖fif hab hN y d hd‖ :=
          add_le_add ((fif hab hN y d hd).norm_coe_le_norm u)
            ((fif hab hN y d hd).norm_coe_le_norm v)
      _ = M := by dsimp [M]; ring
  let ptA : Set.Icc a b := ⟨a, Set.left_mem_Icc.2 hab.le⟩
  let cnt : (Fin k → Fin N) → ℕ := fun σ ↦
    ⌊2 * stripHeightBound a b y d M σ / ρ⌋₊ + 1
  let center : (σ : Fin k → Fin N) → ℕ → ℝ × ℝ := fun σ m ↦
    (iterSubMap a b N σ a + ρ / 2,
      fif hab hN y d hd (iterSubPt hab hN σ ptA) - stripHeightBound a b y d M σ +
        ((2 * (m : ℝ) + 1) * (ρ / 2)))
  let F : Finset (ℝ × ℝ) :=
    (Finset.univ.sigma fun σ : Fin k → Fin N ↦ Finset.range (cnt σ)).image
      fun p ↦ center p.1 p.2
  have hcov : Metric.IsCover ε (fifGraphSet hab hN y d hd) (F : Set (ℝ × ℝ)) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    rintro _ ⟨x, rfl⟩
    obtain ⟨σ, u, hu_eq⟩ := exists_iterSubMap_pt hab.le hN k x
    have hx_pt : x = iterSubPt hab hN σ u := Subtype.ext hu_eq.symm
    let H : ℝ := stripHeightBound a b y d M σ
    have hH_nn : 0 ≤ H := stripHeightBound_nonneg hab hN y d hM_nn σ
    let z0 : ℝ := fif hab hN y d hd (iterSubPt hab hN σ ptA)
    have hz_diff : |fif hab hN y d hd x - z0| ≤ H := by
      rw [hx_pt]
      exact abs_fif_iterSubPt_sub_le hab hN y d hd hM_osc σ u ptA
    have hz_lo : 0 ≤ fif hab hN y d hd x - (z0 - H) := by linarith [(abs_le.1 hz_diff).1]
    have hz_hi : fif hab hN y d hd x - (z0 - H) ≤ 2 * H := by linarith [(abs_le.1 hz_diff).2]
    let m : ℕ := ⌊(fif hab hN y d hd x - (z0 - H)) / ρ⌋₊
    have hm_lt : m < cnt σ := by
      dsimp [m, cnt]
      exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hz_hi hρ_pos.le))
    refine mem_iUnion₂.mpr ⟨center σ m,
      Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨σ, m⟩,
        Finset.mem_sigma.2 ⟨Finset.mem_univ σ, Finset.mem_range.2 hm_lt⟩, rfl⟩), ?_⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, hε_coe]
    refine max_le ?_ ?_
    · rw [Real.dist_eq]
      have hx_sub : x.1 - iterSubMap a b N σ a = (u.1 - a) / (N : ℝ) ^ k := by
        rw [← hu_eq]
        exact iterSubMap_sub a b hN σ u.1 a
      have hx_lo : 0 ≤ x.1 - iterSubMap a b N σ a := by
        rw [hx_sub]
        exact div_nonneg (sub_nonneg.2 u.2.1) (pow_nonneg hN_pos.le k)
      have hx_hi : x.1 - iterSubMap a b N σ a ≤ ρ := by
        rw [hx_sub, div_eq_mul_inv, ← inv_pow]
        exact mul_le_mul_of_nonneg_right (by linarith [u.2.2])
          (pow_nonneg (inv_nonneg.2 hN_pos.le) k)
      dsimp only [center]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [Real.dist_eq]
      have hm_le : (m : ℝ) ≤ (fif hab hN y d hd x - (z0 - H)) / ρ :=
        Nat.floor_le (div_nonneg hz_lo hρ_pos.le)
      have hm_gt : (fif hab hN y d hd x - (z0 - H)) / ρ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 : (m : ℝ) * ρ ≤ fif hab hN y d hd x - (z0 - H) := (le_div_iff₀ hρ_pos).1 hm_le
      have h2 : fif hab hN y d hd x - (z0 - H) < ((m : ℝ) + 1) * ρ := (div_lt_iff₀ hρ_pos).1 hm_gt
      dsimp only [center, z0, H]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hcov_num : Metric.coveringNumber (Real.toNNReal ρ) (fifGraphSet hab hN y d hd) ≤ F.card := by
    rw [← h2ε]
    exact (Metric.coveringNumber_two_mul_le_externalCoveringNumber ε _).trans
      ((hcov.externalCoveringNumber_le_encard).trans_eq (Set.encard_coe_eq_coe_finsetCard F))
  have hcov_ne_top :
      Metric.coveringNumber (Real.toNNReal ρ) (fifGraphSet hab hN y d hd) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top F.card) hcov_num
  have hcard_le : (F.card : ℝ) ≤ ∑ σ : Fin k → Fin N, (cnt σ : ℝ) := by
    have h1 : F.card ≤ ∑ σ : Fin k → Fin N, cnt σ := by
      calc
        F.card ≤ (Finset.univ.sigma fun σ : Fin k → Fin N ↦ Finset.range (cnt σ)).card :=
          Finset.card_image_le
        _ = ∑ σ : Fin k → Fin N, cnt σ := by simp
    exact_mod_cast h1
  have hcnt_le : ∀ σ : Fin k → Fin N,
      (cnt σ : ℝ) ≤ 2 * stripHeightBound a b y d M σ / ρ + 1 := by
    intro σ
    dsimp [cnt]
    push_cast
    have hfl := Nat.floor_le (div_nonneg (mul_nonneg zero_le_two
      (stripHeightBound_nonneg hab hN y d hM_nn σ)) hρ_pos.le)
    linarith
  have hsum_cnt : ∑ σ : Fin k → Fin N, (cnt σ : ℝ) ≤
      (2 / ρ) * (∑ σ : Fin k → Fin N, stripHeightBound a b y d M σ) + (N : ℝ) ^ k := by
    calc
      ∑ σ : Fin k → Fin N, (cnt σ : ℝ)
        ≤ ∑ σ : Fin k → Fin N, (2 * stripHeightBound a b y d M σ / ρ + 1) :=
          Finset.sum_le_sum fun σ _ ↦ hcnt_le σ
      _ = (2 / ρ) * (∑ σ : Fin k → Fin N, stripHeightBound a b y d M σ) + (N : ℝ) ^ k := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, div_eq_mul_inv, mul_assoc,
            ← Finset.mul_sum, ← Finset.sum_mul]
          ring
  have hbound := sum_stripHeightBound_le hab hN y d hM_nn k
  have hCs_nn : 0 ≤ Cs := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hba.le
  have hB1 : 1 ≤ B := le_max_right _ 1
  have h2ρ : 0 ≤ 2 / ρ := div_nonneg zero_le_two hρ_pos.le
  have h_inv_ρ : 2 / ρ = (2 / (b - a)) * (N : ℝ) ^ k := by
    dsimp [ρ]
    rw [inv_pow]
    field_simp [hba.ne', (pow_ne_zero k hN_pos.ne')]
  have hcov_real :
      ((Metric.coveringNumber (Real.toNNReal ρ) (fifGraphSet hab hN y d hd)).toNat : ℝ) ≤
        (F.card : ℝ) := by
    have hcast :
        ((Metric.coveringNumber (Real.toNNReal ρ) (fifGraphSet hab hN y d hd)).toNat : ℕ∞) =
          Metric.coveringNumber (Real.toNNReal ρ) (fifGraphSet hab hN y d hd) :=
      ENat.natCast_toNat hcov_ne_top
    have hnat : (Metric.coveringNumber (Real.toNNReal ρ) (fifGraphSet hab hN y d hd)).toNat ≤
        F.card :=
      (Nat.cast_le (α := ℕ∞)).1 (hcast.trans_le hcov_num)
    exact_mod_cast hnat
  calc
    ((Metric.coveringNumber (Real.toNNReal ρ) (fifGraphSet hab hN y d hd)).toNat : ℝ)
      ≤ (F.card : ℝ) := hcov_real
    _ ≤ ∑ σ : Fin k → Fin N, (cnt σ : ℝ) := hcard_le
    _ ≤ (2 / ρ) * (∑ σ : Fin k → Fin N, stripHeightBound a b y d M σ) + (N : ℝ) ^ k := hsum_cnt
    _ ≤ (2 / ρ) * ((M + (k : ℝ) * Cs) * B ^ k) + (N : ℝ) ^ k :=
        add_le_add_left (mul_le_mul_of_nonneg_left hbound h2ρ) _
    _ = (2 * (M + (k : ℝ) * Cs) / (b - a)) * ((N : ℝ) * B) ^ k + (N : ℝ) ^ k := by
        rw [h_inv_ρ, mul_pow]; ring
    _ ≤ (2 * ((M + Cs) * ((k : ℝ) + 1)) / (b - a)) * ((N : ℝ) * B) ^ k +
          1 * (((k : ℝ) + 1) * ((N : ℝ) * B) ^ k) := by
        have hlin : M + (k : ℝ) * Cs ≤ (M + Cs) * ((k : ℝ) + 1) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        have hpow1 : (N : ℝ) ^ k ≤ 1 * (((k : ℝ) + 1) * ((N : ℝ) * B) ^ k) := by
          have hNB : (N : ℝ) ^ k ≤ ((N : ℝ) * B) ^ k :=
            pow_le_pow_left₀ hN_pos.le (le_mul_of_one_le_right hN_pos.le hB1) k
          have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          nlinarith [pow_nonneg (mul_nonneg hN_pos.le (zero_le_one.trans hB1)) k]
        exact add_le_add
          (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlin zero_le_two) hba.le)
            (pow_nonneg (mul_nonneg hN_pos.le (zero_le_one.trans hB1)) k))
          hpow1
    _ = C₀ * ((k : ℝ) + 1) * ((N : ℝ) * B) ^ k := by
        dsimp [C₀]; ring

private theorem tendsto_log_upper_bound {C₀ : ℝ} (hC₀ : 0 < C₀) {N : ℕ} (hN2 : 2 ≤ N)
    {B : ℝ} (hB1 : 1 ≤ B) :
    Tendsto
      (fun k : ℕ ↦
        Real.log (C₀ * ((k : ℝ) + 1) * ((N : ℝ) * B) ^ k) / ((k : ℝ) * Real.log N))
      atTop (𝓝 (1 + Real.log B / Real.log N)) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hN2)
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  have h1 : Tendsto (fun k : ℕ ↦ Real.log C₀ / ((k : ℝ) * Real.log N)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.log N) atTop atTop :=
      Tendsto.atTop_mul_const hlogN tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hmul
  have h2 : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 1) / ((k : ℝ) * Real.log N)) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hcomp : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 1) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      hlog_div.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hratio : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1) / (k : ℝ)) * (1 / Real.log N))
        atTop (𝓝 (1 * (1 / Real.log N))) := by
      have hr : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / (k : ℝ)) atTop (𝓝 1) := by
        have hadd : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / (k : ℝ)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
        refine hadd.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        field_simp
      exact hr.mul_const _
    have hprod : Tendsto
        (fun k : ℕ ↦
          (Real.log ((k : ℝ) + 1) / ((k : ℝ) + 1)) * ((((k : ℝ) + 1) / (k : ℝ)) * (1 / Real.log N)))
        atTop (𝓝 0) := by
      simpa using hcomp.mul hratio
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk0, hk1, hlogN.ne']
  have h3 : Tendsto (fun _ : ℕ ↦ 1 + Real.log B / Real.log N) atTop
      (𝓝 (1 + Real.log B / Real.log N)) := tendsto_const_nhds
  have hsum : Tendsto
      (fun k : ℕ ↦
        Real.log C₀ / ((k : ℝ) * Real.log N) +
          Real.log ((k : ℝ) + 1) / ((k : ℝ) * Real.log N) +
          (1 + Real.log B / Real.log N))
      atTop (𝓝 (1 + Real.log B / Real.log N)) := by
    simpa using (h1.add h2).add h3
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hNB : (0 : ℝ) < (N : ℝ) * B := mul_pos hN0 hB0
  rw [Real.log_mul (mul_pos hC₀ hk1).ne' (pow_pos hNB k).ne',
    Real.log_mul hC₀.ne' hk1.ne', Real.log_pow, Real.log_mul hN0.ne' hB0.ne']
  field_simp [hk0, hlogN.ne']

private theorem upperBoxDim_fifGraphSet_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN2 : 2 ≤ N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) :
    let hN : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_two hN2
    Metric.upperBoxDim (fifGraphSet hab hN y d hd) ≤
      ENNReal.ofReal (1 + Real.log (max (∑ i : Fin N, |d i|) 1) / Real.log N) := by
  intro hN
  have hba : 0 < b - a := sub_pos.2 hab
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hN2)
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
  let r : ℝ := (N : ℝ)⁻¹
  have hr0 : 0 < r := inv_pos.2 hN0
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hN1
  let countFn : ℝ → ℕ := fun ρ ↦
    (Metric.coveringNumber (Real.toNNReal ((b - a) * ρ)) (fifGraphSet hab hN y d hd)).toNat
  have hcov_ne_top : ∀ ρ : ℝ, 0 < ρ →
      Metric.coveringNumber (Real.toNNReal ((b - a) * ρ)) (fifGraphSet hab hN y d hd) ≠ ⊤ := by
    intro ρ hρ
    exact coveringNumber_fifGraphSet_ne_top hab hN y d hd (Real.toNNReal_pos.2 (mul_pos hba hρ))
  have hcount_ge : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      Metric.coveringNumber (Real.toNNReal ((b - a) * ρ)) (fifGraphSet hab hN y d hd) ≤
        countFn ρ := by
    intro ρ hρ
    exact (ENat.natCast_toNat (hcov_ne_top ρ hρ.1)).ge
  have hcount_anti : ∀ ⦃ρ₁ ρ₂ : ℝ⦄, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 → countFn ρ₂ ≤ countFn ρ₁ := by
    intro ρ₁ ρ₂ hρ₁ hρ₁₂ _
    have hle : Metric.coveringNumber (Real.toNNReal ((b - a) * ρ₂)) (fifGraphSet hab hN y d hd) ≤
        Metric.coveringNumber (Real.toNNReal ((b - a) * ρ₁)) (fifGraphSet hab hN y d hd) :=
      Metric.coveringNumber_anti (Real.toNNReal_mono (mul_le_mul_of_nonneg_left hρ₁₂ hba.le))
    have hc₁ := ENat.natCast_toNat (hcov_ne_top ρ₁ hρ₁)
    have hc₂ := ENat.natCast_toNat (hcov_ne_top ρ₂ (hρ₁.trans_le hρ₁₂))
    exact (Nat.cast_le (α := ℕ∞)).1 (hc₂.trans_le (hle.trans_eq hc₁.symm))
  have hlim := (Metric.upperBoxDim_le_limsup_log_div_neg_log
    (isBounded_fifGraphSet hab hN y d hd) hba zero_lt_one hcount_ge).trans_eq
    (Metric.limsup_log_div_neg_log_eq_limsup_pow hr0 hr1 hcount_anti)
  refine hlim.trans ?_
  let M : ℝ := 2 * ‖fif hab hN y d hd‖
  let Cs : ℝ := (∑ i : Fin N, |fifShear a b y d i|) * (b - a)
  let B : ℝ := max (∑ i : Fin N, |d i|) 1
  let C₀ : ℝ := 2 * (M + Cs) / (b - a) + 1
  have hM_nn : 0 ≤ M := mul_nonneg zero_le_two (norm_nonneg _)
  have hCs_nn : 0 ≤ Cs := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hba.le
  have hB1 : 1 ≤ B := le_max_right _ 1
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  have hneg_log_r : -Real.log r = Real.log N := by
    dsimp [r]; rw [Real.log_inv, neg_neg]
  have htend_rhs : Tendsto
      (fun k : ℕ ↦
        ENNReal.ofReal
          (Real.log (C₀ * ((k : ℝ) + 1) * ((N : ℝ) * B) ^ k) / ((k : ℝ) * Real.log N)))
      atTop (𝓝 (ENNReal.ofReal (1 + Real.log B / Real.log N))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_log_upper_bound hC₀_pos hN2 hB1)
  rw [← htend_rhs.limsup_eq]
  refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop 1] with k hk
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hneg_log_r]
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hk)
  refine div_le_div_of_nonneg_right ?_ (mul_pos hk0 hlogN).le
  rcases Nat.eq_zero_or_pos (countFn (r ^ k)) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    have h1 : 1 ≤ C₀ := by
      dsimp [C₀]
      linarith [div_nonneg (mul_nonneg zero_le_two (add_nonneg hM_nn hCs_nn)) hba.le]
    have h2 : 1 ≤ (k : ℝ) + 1 := by linarith
    have h3 : 1 ≤ ((N : ℝ) * B) ^ k := one_le_pow₀ (by nlinarith)
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3)
  · exact Real.log_le_log (Nat.cast_pos.2 hpos) (coveringNumber_fifGraphSet_pow_le hab hN y d hd k)

/-- In the subcritical/critical regime `∑ i, |d i| ≤ 1`, the upper box-counting dimension of
`fifGraphSet` equals `1` for any interpolation ordinates `y` (Theorem 2.3). -/
theorem upperBoxDim_fifGraphSet_eq_one_of_sum_le_one {a b : ℝ} (hab : a < b) {N : ℕ} (hN2 : 2 ≤ N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1)
    (hS : ∑ i : Fin N, |d i| ≤ 1) :
    let hN : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_two hN2
    Metric.upperBoxDim (fifGraphSet hab hN y d hd) = 1 := by
  intro hN
  refine le_antisymm ?_ ?_
  · have hmax : max (∑ i : Fin N, |d i|) 1 = 1 := max_eq_right hS
    have hle := upperBoxDim_fifGraphSet_le hab hN2 y d hd
    rw [hmax, Real.log_one, zero_div, add_zero, ENNReal.ofReal_one] at hle
    exact hle
  · exact (one_le_lowerBoxDim_fifGraphSet hab hN y d hd).trans (Metric.lowerBoxDim_le_upperBoxDim _)

/-- In the subcritical/critical regime `∑ i, |d i| ≤ 1`, the lower box-counting dimension of
`fifGraphSet` equals `1` for any interpolation ordinates `y` (Theorem 2.3). -/
theorem lowerBoxDim_fifGraphSet_eq_one_of_sum_le_one {a b : ℝ} (hab : a < b) {N : ℕ} (hN2 : 2 ≤ N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1)
    (hS : ∑ i : Fin N, |d i| ≤ 1) :
    let hN : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_two hN2
    Metric.lowerBoxDim (fifGraphSet hab hN y d hd) = 1 := by
  intro hN
  refine le_antisymm ?_ (one_le_lowerBoxDim_fifGraphSet hab hN y d hd)
  exact (Metric.lowerBoxDim_le_upperBoxDim _).trans_eq
    (upperBoxDim_fifGraphSet_eq_one_of_sum_le_one hab hN2 y d hd hS)

end UpperBound

section LowerBoundSupercritical

private def chordDev (a b : ℝ) {N : ℕ} (hab : a < b) (hN : 0 < N)
    (g : Set.Icc a b → ℝ) (i₀ : Fin (N + 1)) : ℝ :=
  g ⟨uniformGrid a b N i₀, uniformGrid_mem_Icc hab.le hN i₀⟩ -
    (g ⟨a, Set.left_mem_Icc.2 hab.le⟩ +
      (g ⟨b, Set.right_mem_Icc.2 hab.le⟩ - g ⟨a, Set.left_mem_Icc.2 hab.le⟩) * ((i₀ : ℝ) / N))

private theorem chordDev_fif {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (i₀ : Fin (N + 1)) :
    chordDev a b hab hN (fif hab hN y d hd) i₀ =
      y i₀ - (y 0 + (y (Fin.last N) - y 0) * ((i₀ : ℝ) / N)) := by
  have ha : (⟨a, Set.left_mem_Icc.2 hab.le⟩ : Set.Icc a b) =
      ⟨uniformGrid a b N 0, uniformGrid_mem_Icc hab.le hN 0⟩ := by ext; simp
  have hb : (⟨b, Set.right_mem_Icc.2 hab.le⟩ : Set.Icc a b) =
      ⟨uniformGrid a b N (Fin.last N), uniformGrid_mem_Icc hab.le hN (Fin.last N)⟩ := by
    ext; simp [hN]
  simp only [chordDev, fif_apply_grid, ha, hb]

private theorem chordDev_affine {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (α β : ℝ) (i₀ : Fin (N + 1)) :
    chordDev a b hab hN (fun u : Set.Icc a b ↦ α * u.1 + β) i₀ = 0 := by
  simp only [chordDev, uniformGrid_def]
  ring

private theorem chordDev_iterSubPt {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (i₀ : Fin (N + 1)) :
    ∀ {k : ℕ} (σ : Fin k → Fin N),
      chordDev a b hab hN (fun u ↦ fif hab hN y d hd (iterSubPt hab hN σ u)) i₀ =
        (∏ m : Fin k, d (σ m)) * chordDev a b hab hN (fif hab hN y d hd) i₀
  | 0, _ => by simp [iterSubPt, iterSubMap]
  | m + 1, σ => by
    have hdecomp : ∀ u : Set.Icc a b,
        fif hab hN y d hd (iterSubPt hab hN σ u) =
          d (σ 0) * fif hab hN y d hd (iterSubPt hab hN (Fin.tail σ) u) +
            ((fifShear a b y d (σ 0) / (N : ℝ) ^ m) * u.1 +
              (fifShear a b y d (σ 0) *
                (iterSubMap a b N (Fin.tail σ) a - a / (N : ℝ) ^ m) +
                  fifShift a b y d (σ 0))) := by
      intro u
      have hrb := fif_rb_eq hab hN y d hd (σ 0) (iterSubPt hab hN (Fin.tail σ) u)
      have hsub := iterSubMap_sub a b hN (Fin.tail σ) u.1 a
      have hlin : fifShear a b y d (σ 0) * iterSubMap a b N (Fin.tail σ) u.1 +
          fifShift a b y d (σ 0) =
          (fifShear a b y d (σ 0) / (N : ℝ) ^ m) * u.1 +
            (fifShear a b y d (σ 0) *
              (iterSubMap a b N (Fin.tail σ) a - a / (N : ℝ) ^ m) +
                fifShift a b y d (σ 0)) := by
        have hx : iterSubMap a b N (Fin.tail σ) u.1 =
            iterSubMap a b N (Fin.tail σ) a + (u.1 - a) / (N : ℝ) ^ m := by linarith
        calc
          fifShear a b y d (σ 0) * iterSubMap a b N (Fin.tail σ) u.1 + fifShift a b y d (σ 0)
            = fifShear a b y d (σ 0) *
                (iterSubMap a b N (Fin.tail σ) a + (u.1 - a) / (N : ℝ) ^ m) +
                fifShift a b y d (σ 0) := by rw [hx]
          _ = _ := by ring
      change fif hab hN y d hd
        ⟨affineSubMap a b N (σ 0) (iterSubPt hab hN (Fin.tail σ) u).1, _⟩ = _
      dsimp only [iterSubPt] at hrb ⊢
      linarith
    have hcd :
        chordDev a b hab hN (fun u ↦ fif hab hN y d hd (iterSubPt hab hN σ u)) i₀ =
          d (σ 0) *
            chordDev a b hab hN
              (fun u ↦ fif hab hN y d hd (iterSubPt hab hN (Fin.tail σ) u)) i₀ := by
      have haff := chordDev_affine hab hN
        (fifShear a b y d (σ 0) / (N : ℝ) ^ m)
        (fifShear a b y d (σ 0) *
          (iterSubMap a b N (Fin.tail σ) a - a / (N : ℝ) ^ m) +
            fifShift a b y d (σ 0)) i₀
      simp only [chordDev, hdecomp] at haff ⊢
      linarith
    rw [hcd, chordDev_iterSubPt hab hN y d hd i₀ (Fin.tail σ), Fin.prod_univ_succ, mul_assoc]
    rfl

private theorem exists_oscillation_ge_abs_chordDev {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (g : Set.Icc a b → ℝ) (i₀ : Fin (N + 1)) :
    ∃ u v : Set.Icc a b, |chordDev a b hab hN g i₀| ≤ |g u - g v| := by
  let xa : Set.Icc a b := ⟨a, Set.left_mem_Icc.2 hab.le⟩
  let xb : Set.Icc a b := ⟨b, Set.right_mem_Icc.2 hab.le⟩
  let xi : Set.Icc a b := ⟨uniformGrid a b N i₀, uniformGrid_mem_Icc hab.le hN i₀⟩
  let t : ℝ := (i₀ : ℝ) / N
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ht1 : t ≤ 1 := by
    have hle : (i₀ : ℝ) ≤ N := Nat.cast_le.2 (Nat.le_of_lt_succ i₀.2)
    exact (div_le_one (Nat.cast_pos.2 hN)).2 hle
  have hident : chordDev a b hab hN g i₀ = (1 - t) * (g xi - g xa) + t * (g xi - g xb) := by
    dsimp [chordDev, xa, xb, xi, t]; ring
  let M : ℝ := max |g xi - g xa| |g xi - g xb|
  have hleM : |chordDev a b hab hN g i₀| ≤ M := by
    calc
      |chordDev a b hab hN g i₀|
        ≤ |(1 - t) * (g xi - g xa)| + |t * (g xi - g xb)| := by
          rw [hident]; exact abs_add_le _ _
      _ = (1 - t) * |g xi - g xa| + t * |g xi - g xb| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
      _ ≤ (1 - t) * M + t * M :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
      _ = M := by ring
  rcases le_total |g xi - g xa| |g xi - g xb| with h12 | h21
  · exact ⟨xi, xb, hleM.trans_eq (max_eq_right h12)⟩
  · exact ⟨xi, xa, hleM.trans_eq (max_eq_left h21)⟩

private theorem Icc_subset_range_of_oscillation {a b L : ℝ} (hab : a < b)
    {g : Set.Icc a b → ℝ} (hg : Continuous g)
    {u v : Set.Icc a b} (hL : L ≤ |g u - g v|) :
    ∃ yMin : ℝ, Set.Icc yMin (yMin + L) ⊆ Set.range g := by
  let g' : ℝ → ℝ := fun x ↦ g (Set.projIcc a b hab.le x)
  have hg' : Continuous g' := hg.comp continuous_projIcc
  have hconn : IsPreconnected (g' '' Set.Icc a b) :=
    (isPreconnected_Icc : IsPreconnected (Set.Icc a b)).image g' hg'.continuousOn
  have hu_eq : g' u.1 = g u := by simp [g', Set.projIcc_of_mem hab.le u.2]
  have hv_eq : g' v.1 = g v := by simp [g', Set.projIcc_of_mem hab.le v.2]
  have himg_sub : g' '' Set.Icc a b ⊆ Set.range g := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨Set.projIcc a b hab.le x, rfl⟩
  rcases le_total (g u) (g v) with huv | hvu
  · have hdiff : L ≤ g v - g u := by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)] at hL
    refine ⟨g u, fun z hz ↦ himg_sub (hconn.Icc_subset ⟨u.1, u.2, hu_eq⟩ ⟨v.1, v.2, hv_eq⟩
      ⟨hz.1, hz.2.trans (by linarith)⟩)⟩
  · have hdiff : L ≤ g u - g v := by rwa [abs_of_nonneg (sub_nonneg.2 hvu)] at hL
    refine ⟨g v, fun z hz ↦ himg_sub (hconn.Icc_subset ⟨v.1, v.2, hv_eq⟩ ⟨u.1, u.2, hu_eq⟩
      ⟨hz.1, hz.2.trans (by linarith)⟩)⟩

private theorem exists_isSeparated_fifGraphSet {a b : ℝ} (hab : a < b) {N : ℕ} (hN2 : 2 ≤ N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1)
    (hS : 1 < ∑ i : Fin N, |d i|) (hy : NonCollinearData y) :
    let hN : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_two hN2
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ m : ℕ,
      let S : ℝ := ∑ i : Fin N, |d i|
      let ε : ℝ≥0 := Real.toNNReal (((b - a) / 2) * (N : ℝ)⁻¹ ^ (m + 1))
      ∃ P : Finset (ℝ × ℝ), (P : Set (ℝ × ℝ)) ⊆ fifGraphSet hab hN y d hd ∧
        Metric.IsSeparated ε (P : Set (ℝ × ℝ)) ∧
        C₁ * ((N : ℝ) * S) ^ m - (N : ℝ) ^ m ≤ (P.card : ℝ) := by
  intro hN
  have hba : 0 < b - a := sub_pos.2 hab
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hN2_real : (2 : ℝ) ≤ N := Nat.cast_le.2 hN2
  let S : ℝ := ∑ i : Fin N, |d i|
  have hS0 : 0 < S := zero_lt_one.trans hS
  have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨iStar, _, hiStar_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin N ↦ |d i|) Finset.univ_nonempty
  have hdStar_pos : 0 < |d iStar| := by
    have hsum_le : S ≤ (N : ℝ) * |d iStar| := by
      calc
        S = ∑ i : Fin N, |d i| := rfl
        _ ≤ ∑ _ : Fin N, |d iStar| := Finset.sum_le_sum fun i _ ↦ hiStar_max i (Finset.mem_univ i)
        _ = (N : ℝ) * |d iStar| := by simp
    nlinarith
  obtain ⟨i₀, hi₀⟩ := hy
  let δ₀ : ℝ := |chordDev a b hab hN (fif hab hN y d hd) i₀|
  have hδ₀_pos : 0 < δ₀ := by
    dsimp [δ₀]
    rw [chordDev_fif, abs_pos]
    exact sub_ne_zero.2 hi₀
  refine ⟨δ₀ * |d iStar| * (N : ℝ) / (b - a), by positivity, fun m ↦ ?_⟩
  let ρ : ℝ := (b - a) / (N : ℝ) ^ (m + 1)
  have hρ_pos : 0 < ρ := div_pos hba (pow_pos hN_pos (m + 1))
  let ε : ℝ≥0 := Real.toNNReal (((b - a) / 2) * (N : ℝ)⁻¹ ^ (m + 1))
  have hε_coe : (ε : ℝ) = ρ / 2 := by
    rw [Real.coe_toNNReal _ (by positivity)]
    dsimp [ρ]
    rw [inv_pow]
    ring
  let gτ : (Fin m → Fin N) → Set.Icc a b → ℝ := fun τ u ↦
    fif hab hN y d hd (iterSubPt hab hN (Fin.snoc (α := fun _ ↦ Fin N) τ iStar) u)
  let Lτ : (Fin m → Fin N) → ℝ := fun τ ↦
    δ₀ * ∏ r : Fin (m + 1), |d ((Fin.snoc (α := fun _ ↦ Fin N) τ iStar) r)|
  have hLτ_nn : ∀ τ, 0 ≤ Lτ τ := fun τ ↦
    mul_nonneg hδ₀_pos.le (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  have hex_yMin :
      ∀ τ : Fin m → Fin N, ∃ yMin : ℝ, Set.Icc yMin (yMin + Lτ τ) ⊆ Set.range (gτ τ) := by
    intro τ
    obtain ⟨u, v, huv⟩ := exists_oscillation_ge_abs_chordDev hab hN (gτ τ) i₀
    have hcd : |chordDev a b hab hN (gτ τ) i₀| = Lτ τ := by
      dsimp [gτ, Lτ, δ₀]
      rw [chordDev_iterSubPt, abs_mul, Finset.abs_prod, mul_comm]
    rw [hcd] at huv
    exact Icc_subset_range_of_oscillation hab
      ((fif hab hN y d hd).continuous.comp
        (Continuous.subtype_mk (by
          have hlin : ∀ w : Set.Icc a b,
              iterSubMap a b N (Fin.snoc (α := fun _ ↦ Fin N) τ iStar) w.1 =
                iterSubMap a b N (Fin.snoc (α := fun _ ↦ Fin N) τ iStar) a +
                  (w.1 - a) / (N : ℝ) ^ (m + 1) := by
            intro w
            linarith [iterSubMap_sub a b hN (Fin.snoc (α := fun _ ↦ Fin N) τ iStar) w.1 a]
          simp_rw [hlin]; fun_prop) _)) huv
  choose yMin hyMin using hex_yMin
  let nτ : (Fin m → Fin N) → ℕ := fun τ ↦ ⌊Lτ τ / ρ⌋₊
  have hex_pt : ∀ (τ : Fin m → Fin N) (q : ℕ), q < nτ τ →
      ∃ u : Set.Icc a b, gτ τ u = yMin τ + (q : ℝ) * ρ := by
    intro τ q hq
    have hq_le : (q : ℝ) ≤ Lτ τ / ρ :=
      (Nat.cast_le.2 (Nat.le_of_lt hq)).trans (Nat.floor_le (div_nonneg (hLτ_nn τ) hρ_pos.le))
    have hqρ : (q : ℝ) * ρ ≤ Lτ τ := (le_div_iff₀ hρ_pos).1 hq_le
    exact hyMin τ ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hρ_pos.le], by linarith⟩
  let pickPt : (p : Σ _ : Fin m → Fin N, ℕ) → ℝ × ℝ := fun p ↦
    if h : p.2 < nτ p.1 then
      let u := (hex_pt p.1 p.2 h).choose
      (iterSubMap a b N (Fin.snoc (α := fun _ ↦ Fin N) p.1 iStar) u.1, gτ p.1 u)
    else (a, 0)
  let idxSet : Finset (Σ _ : Fin m → Fin N, ℕ) :=
    Finset.univ.sigma fun τ : Fin m → Fin N ↦ Finset.range (nτ τ)
  have hpick_mem : ∀ p ∈ idxSet, pickPt p ∈ fifGraphSet hab hN y d hd := by
    intro p hp
    have hq : p.2 < nτ p.1 := Finset.mem_range.1 (Finset.mem_sigma.1 hp).2
    simp only [pickPt, hq, ↓reduceDIte]
    exact ⟨iterSubPt hab hN (Fin.snoc (α := fun _ ↦ Fin N) p.1 iStar)
      (hex_pt p.1 p.2 hq).choose, rfl⟩
  have hpick_sep : ∀ p₁ ∈ idxSet, ∀ p₂ ∈ idxSet, p₁ ≠ p₂ →
      ρ ≤ dist (pickPt p₁) (pickPt p₂) := by
    intro p₁ hp₁ p₂ hp₂ hp_ne
    have hq₁ : p₁.2 < nτ p₁.1 := Finset.mem_range.1 (Finset.mem_sigma.1 hp₁).2
    have hq₂ : p₂.2 < nτ p₂.1 := Finset.mem_range.1 (Finset.mem_sigma.1 hp₂).2
    simp only [pickPt, hq₁, hq₂, ↓reduceDIte]
    by_cases hτ : p₁.1 = p₂.1
    · rcases p₁ with ⟨τ₁, q₁⟩
      rcases p₂ with ⟨τ₂, q₂⟩
      dsimp only at hτ hq₁ hq₂ hp_ne ⊢
      subst hτ
      have hq_ne : q₁ ≠ q₂ := fun hq ↦ hp_ne (congrArg (Sigma.mk τ₁) hq)
      have hy₁ := (hex_pt τ₁ q₁ hq₁).choose_spec
      have hy₂ := (hex_pt τ₁ q₂ hq₂).choose_spec
      have hq_diff : (1 : ℝ) ≤ |(q₁ : ℝ) - (q₂ : ℝ)| := by
        rcases lt_or_gt_of_ne hq_ne with hlt | hgt
        · have hle : (q₁ : ℝ) + 1 ≤ (q₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        · have hle : (q₂ : ℝ) + 1 ≤ (q₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          rw [abs_of_nonneg (by linarith)]; linarith
      have hydist :
          ρ ≤ |(gτ τ₁ (hex_pt τ₁ q₁ hq₁).choose) - (gτ τ₁ (hex_pt τ₁ q₂ hq₂).choose)| := by
        rw [hy₁, hy₂]
        have heq : (yMin τ₁ + (q₁ : ℝ) * ρ) - (yMin τ₁ + (q₂ : ℝ) * ρ) =
            ((q₁ : ℝ) - (q₂ : ℝ)) * ρ := by ring
        rw [heq, abs_mul, abs_of_pos hρ_pos]
        exact le_mul_of_one_le_left hρ_pos.le hq_diff
      rw [Prod.dist_eq, Real.dist_eq]
      exact hydist.trans (le_max_right _ _)
    · have hstrip_bounds : ∀ (τ : Fin m → Fin N) (u : Set.Icc a b),
          iterSubMap a b N (Fin.snoc (α := fun _ ↦ Fin N) τ iStar) u.1 ∈
            Set.Icc (iterSubMap a b N τ a + (iStar : ℝ) * ρ)
              (iterSubMap a b N τ a + ((iStar : ℝ) + 1) * ρ) := by
        intro τ u
        rw [iterSubMap_snoc]
        have hsub1 := iterSubMap_sub a b hN τ (affineSubMap a b N iStar u.1) a
        have haff_mem := affineSubMap_mem_subIcc hN iStar u.2
        have haff_lo : (iStar : ℝ) * ((b - a) / N) ≤ affineSubMap a b N iStar u.1 - a := by
          have h := haff_mem.1
          rw [uniformGrid_def] at h
          have heq : (iStar : ℝ) * ((b - a) / N) = (iStar.castSucc : ℝ) * (b - a) / N := by
            simp [mul_div_assoc]
          linarith
        have haff_hi : affineSubMap a b N iStar u.1 - a ≤ ((iStar : ℝ) + 1) * ((b - a) / N) := by
          have h := haff_mem.2
          rw [uniformGrid_def, Fin.val_succ] at h
          push_cast at h
          have heq : ((iStar : ℝ) + 1) * ((b - a) / N) = ((iStar : ℝ) + 1) * (b - a) / N := by
            ring
          linarith
        have hNm : (0 : ℝ) < (N : ℝ) ^ m := pow_pos hN_pos m
        have hstep_eq : ((b - a) / (N : ℝ)) / (N : ℝ) ^ m = ρ := by
          dsimp [ρ]; rw [pow_succ]; field_simp [hN_pos.ne']
        refine ⟨?_, ?_⟩
        · have hdiv := div_le_div_of_nonneg_right haff_lo hNm.le
          rw [mul_div_assoc, hstep_eq] at hdiv
          linarith
        · have hdiv := div_le_div_of_nonneg_right haff_hi hNm.le
          rw [mul_div_assoc, hstep_eq] at hdiv
          linarith
      have h1 := hstrip_bounds p₁.1 (hex_pt p₁.1 p₁.2 hq₁).choose
      have h2 := hstrip_bounds p₂.1 (hex_pt p₂.1 p₂.2 hq₂).choose
      have hlen : ∀ τ : Fin m → Fin N,
          iterSubMap a b N τ b - iterSubMap a b N τ a = (N : ℝ) * ρ := by
        intro τ
        rw [iterSubMap_sub a b hN τ b a]
        dsimp [ρ]; rw [pow_succ]; field_simp [hN_pos.ne']
      have hxdist : ρ ≤
          |iterSubMap a b N (Fin.snoc (α := fun _ ↦ Fin N) p₁.1 iStar)
              (hex_pt p₁.1 p₁.2 hq₁).choose.1 -
            iterSubMap a b N (Fin.snoc (α := fun _ ↦ Fin N) p₂.1 iStar)
              (hex_pt p₂.1 p₂.2 hq₂).choose.1| := by
        rcases iterSubMap_disjoint_strip hab.le hN hτ with h12 | h21
        · have hgap : (N : ℝ) * ρ ≤ iterSubMap a b N p₂.1 a - iterSubMap a b N p₁.1 a := by
            linarith [hlen p₁.1]
          rw [abs_sub_comm, abs_of_nonneg (by nlinarith [h1.2, h2.1])]
          nlinarith [h1.2, h2.1]
        · have hgap : (N : ℝ) * ρ ≤ iterSubMap a b N p₁.1 a - iterSubMap a b N p₂.1 a := by
            linarith [hlen p₂.1]
          rw [abs_of_nonneg (by nlinarith [h1.1, h2.2])]
          nlinarith [h1.1, h2.2]
      rw [Prod.dist_eq, Real.dist_eq]
      exact hxdist.trans (le_max_left _ _)
  let P : Finset (ℝ × ℝ) := idxSet.image pickPt
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hx) with ⟨p, hp, rfl⟩
    exact hpick_mem p hp
  · intro x₁ hx₁ x₂ hx₂ hne
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hx₁) with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hx₂) with ⟨p₂, hp₂, rfl⟩
    have hp_ne : p₁ ≠ p₂ := fun h ↦ hne (congrArg pickPt h)
    rw [edist_dist]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 ?_
    have hhalf : (b - a) / 2 * (N : ℝ)⁻¹ ^ (m + 1) = ρ / 2 := by
      dsimp [ρ]; rw [inv_pow]; ring
    linarith [hpick_sep p₁ hp₁ p₂ hp₂ hp_ne]
  · have hinj : Set.InjOn pickPt (idxSet : Set (Σ _ : Fin m → Fin N, ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      by_contra hp_ne
      have hd_ge := hpick_sep p₁ hp₁ p₂ hp₂ hp_ne
      rw [heq, dist_self] at hd_ge
      linarith
    have hcard_eq : P.card = ∑ τ : Fin m → Fin N, nτ τ := by
      rw [Finset.card_image_of_injOn hinj]
      simp [idxSet]
    have hsum_L : ∑ τ : Fin m → Fin N, Lτ τ = δ₀ * |d iStar| * S ^ m := by
      have hprod_snoc : ∀ τ : Fin m → Fin N,
          Lτ τ = (δ₀ * |d iStar|) * ∏ r : Fin m, |d (τ r)| := by
        intro τ
        dsimp [Lτ]
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        ring
      simp_rw [hprod_snoc, ← Finset.mul_sum]
      rw [Fintype.sum_pow (fun i : Fin N ↦ |d i|) m]
    have hcard_ge :
        (1 / ρ) * (∑ τ : Fin m → Fin N, Lτ τ) - (N : ℝ) ^ m ≤ (P.card : ℝ) := by
      rw [hcard_eq]
      push_cast
      have hterm : ∀ τ : Fin m → Fin N, Lτ τ / ρ - 1 ≤ (nτ τ : ℝ) := by
        intro τ
        have hlt := Nat.lt_floor_add_one (Lτ τ / ρ)
        dsimp [nτ]; linarith
      calc
        (1 / ρ) * (∑ τ : Fin m → Fin N, Lτ τ) - (N : ℝ) ^ m
          = ∑ τ : Fin m → Fin N, (Lτ τ / ρ - 1) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, div_eq_mul_inv,
              mul_comm _ ρ⁻¹, ← Finset.mul_sum]
            ring
        _ ≤ ∑ τ : Fin m → Fin N, (nτ τ : ℝ) := Finset.sum_le_sum fun τ _ ↦ hterm τ
    have hcoeff_eq : (1 / ρ) * (δ₀ * |d iStar| * S ^ m) =
        (δ₀ * |d iStar| * (N : ℝ) / (b - a)) * ((N : ℝ) * S) ^ m := by
      dsimp [ρ]
      rw [pow_succ, mul_pow]
      field_simp [hba.ne', (pow_ne_zero m hN_pos.ne')]
    rw [hsum_L, hcoeff_eq] at hcard_ge
    exact hcard_ge

private theorem lowerBoxDim_fifGraphSet_ge_of_sum_gt_one {a b : ℝ} (hab : a < b) {N : ℕ}
    (hN2 : 2 ≤ N) (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1)
    (hS : 1 < ∑ i : Fin N, |d i|) (hy : NonCollinearData y) :
    let hN : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_two hN2
    ENNReal.ofReal (1 + Real.log (∑ i : Fin N, |d i|) / Real.log N) ≤
      Metric.lowerBoxDim (fifGraphSet hab hN y d hd) := by
  intro hN
  have hba : 0 < b - a := sub_pos.2 hab
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hN2)
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
  let r : ℝ := (N : ℝ)⁻¹
  have hr0 : 0 < r := inv_pos.2 hN0
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hN1
  let c : ℝ := (b - a) / 2
  have hc : 0 < c := half_pos hba
  let packFn : ℝ → ℕ := fun ρ ↦
    (Metric.packingNumber (Real.toNNReal (c * ρ)) (fifGraphSet hab hN y d hd)).toNat
  have hpack_ne_top : ∀ ρ : ℝ, 0 < ρ →
      Metric.packingNumber (Real.toNNReal (c * ρ)) (fifGraphSet hab hN y d hd) ≠ ⊤ := by
    intro ρ hρ
    let ε : ℝ≥0 := Real.toNNReal (c * ρ)
    have hε : 0 < ε := Real.toNNReal_pos.2 (mul_pos hc hρ)
    have hle : Metric.packingNumber ε (fifGraphSet hab hN y d hd) ≤
        Metric.coveringNumber (ε / 2) (fifGraphSet hab hN y d hd) := by
      calc
        Metric.packingNumber ε (fifGraphSet hab hN y d hd)
          = Metric.packingNumber (2 * (ε / 2)) (fifGraphSet hab hN y d hd) := by ring_nf
        _ ≤ Metric.externalCoveringNumber (ε / 2) (fifGraphSet hab hN y d hd) :=
            Metric.packingNumber_two_mul_le_externalCoveringNumber _ _
        _ ≤ Metric.coveringNumber (ε / 2) (fifGraphSet hab hN y d hd) :=
            Metric.externalCoveringNumber_le_coveringNumber _ _
    exact ne_top_of_le_ne_top (coveringNumber_fifGraphSet_ne_top hab hN y d hd (half_pos hε)) hle
  have hpack_le : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      (packFn ρ : ℕ∞) ≤
        Metric.packingNumber (Real.toNNReal (c * ρ)) (fifGraphSet hab hN y d hd) := by
    intro ρ hρ
    exact (ENat.natCast_toNat (hpack_ne_top ρ hρ.1)).le
  have hpack_anti : ∀ ⦃ρ₁ ρ₂ : ℝ⦄, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 → packFn ρ₂ ≤ packFn ρ₁ := by
    intro ρ₁ ρ₂ hρ₁ hρ₁₂ _
    have hle : Metric.packingNumber (Real.toNNReal (c * ρ₂)) (fifGraphSet hab hN y d hd) ≤
        Metric.packingNumber (Real.toNNReal (c * ρ₁)) (fifGraphSet hab hN y d hd) := by
      simp only [Metric.packingNumber, iSup_le_iff]
      intro C hC hsep
      have hsep' : Metric.IsSeparated (Real.toNNReal (c * ρ₁)) C := by
        intro x hx y hy hxy
        have hrad : ((Real.toNNReal (c * ρ₁) : ℝ≥0) : ℝ≥0∞) ≤
            ((Real.toNNReal (c * ρ₂) : ℝ≥0) : ℝ≥0∞) :=
          ENNReal.coe_le_coe.2 (Real.toNNReal_mono (mul_le_mul_of_nonneg_left hρ₁₂ hc.le))
        exact lt_of_le_of_lt hrad (hsep hx hy hxy)
      exact hsep'.encard_le_packingNumber hC
    have hc₁ := ENat.natCast_toNat (hpack_ne_top ρ₁ hρ₁)
    have hc₂ := ENat.natCast_toNat (hpack_ne_top ρ₂ (hρ₁.trans_le hρ₁₂))
    exact (Nat.cast_le (α := ℕ∞)).1 (hc₂.trans_le (hle.trans_eq hc₁.symm))
  have hlim := (Metric.liminf_log_div_neg_log_eq_liminf_pow hr0 hr1 hpack_anti).symm.trans_le
    (Metric.liminf_log_div_neg_log_le_lowerBoxDim hc zero_lt_one hpack_le)
  obtain ⟨C₁, hC₁, hsep⟩ := exists_isSeparated_fifGraphSet hab hN2 y d hd hS hy
  let S : ℝ := ∑ i : Fin N, |d i|
  have hS0 : 0 < S := zero_lt_one.trans hS
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  have hneg_log_r : -Real.log r = Real.log N := by
    dsimp [r]; rw [Real.log_inv, neg_neg]
  have hev_card : ∀ᶠ m : ℕ in atTop,
      (C₁ / 2) * ((N : ℝ) * S) ^ m ≤ (packFn (r ^ (m + 1)) : ℝ) := by
    have htend0 : Tendsto (fun m : ℕ ↦ (1 / S) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hS0).2 hS)
    filter_upwards [(tendsto_order.1 htend0).2 (C₁ / 2) (half_pos hC₁)] with m hm
    obtain ⟨P, hP_sub, hP_sep, hP_card⟩ := hsep m
    have hP_le : (P.card : ℕ∞) ≤
        Metric.packingNumber (Real.toNNReal (c * r ^ (m + 1))) (fifGraphSet hab hN y d hd) := by
      simpa [Set.encard_coe_eq_coe_finsetCard, c, r] using hP_sep.encard_le_packingNumber hP_sub
    have hP_nat : P.card ≤ packFn (r ^ (m + 1)) := by
      dsimp [packFn]
      have hcast := ENat.natCast_toNat (hpack_ne_top (r ^ (m + 1)) (pow_pos hr0 (m + 1)))
      exact (Nat.cast_le (α := ℕ∞)).1 (hP_le.trans_eq hcast.symm)
    have hP_real : (P.card : ℝ) ≤ (packFn (r ^ (m + 1)) : ℝ) := Nat.cast_le.2 hP_nat
    have hdom : (N : ℝ) ^ m ≤ (C₁ / 2) * ((N : ℝ) * S) ^ m := by
      have h1 : (1 / S) ^ m ≤ C₁ / 2 := hm.le
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (mul_nonneg hN0.le hS0.le) m)
      have h3 : (1 / S) ^ m * ((N : ℝ) * S) ^ m = (N : ℝ) ^ m := by
        rw [mul_pow, mul_comm ((N : ℝ) ^ m), ← mul_assoc, ← mul_pow, one_div_mul_cancel hS0.ne',
          one_pow, one_mul]
      linarith
    linarith
  have htend_lb : Tendsto
      (fun m : ℕ ↦
        ENNReal.ofReal
          (Real.log ((C₁ / 2) * ((N : ℝ) * S) ^ m) / (((m + 1 : ℕ) : ℝ) * Real.log N)))
      atTop (𝓝 (ENNReal.ofReal (1 + Real.log S / Real.log N))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h1 : Tendsto (fun m : ℕ ↦ Real.log (C₁ / 2) / (((m + 1 : ℕ) : ℝ) * Real.log N))
        atTop (𝓝 0) := by
      have hmul : Tendsto (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) * Real.log N)) atTop atTop :=
        Tendsto.atTop_mul_const hlogN (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact tendsto_const_nhds.div_atTop hmul
    have h2 : Tendsto
        (fun m : ℕ ↦ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (1 + Real.log S / Real.log N))
        atTop (𝓝 (1 * (1 + Real.log S / Real.log N))) := by
      have hr : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
        have hsub : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        refine hsub.congr fun m ↦ ?_
        push_cast
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hm1]; ring
      exact hr.mul_const _
    have hsum : Tendsto
        (fun m : ℕ ↦
          Real.log (C₁ / 2) / (((m + 1 : ℕ) : ℝ) * Real.log N) +
            ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (1 + Real.log S / Real.log N))
        atTop (𝓝 (1 + Real.log S / Real.log N)) := by
      simpa using h1.add h2
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m _
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hNS : (0 : ℝ) < (N : ℝ) * S := mul_pos hN0 hS0
    rw [Real.log_mul (half_pos hC₁).ne' (pow_pos hNS m).ne', Real.log_pow,
      Real.log_mul hN0.ne' hS0.ne']
    field_simp [hm1, hlogN.ne']
  set lbSeq : ℕ → ℝ≥0∞ :=
    fun n : ℕ ↦
      ENNReal.ofReal (Real.log ((C₁ / 2) * ((N : ℝ) * S) ^ (n - 1)) / ((n : ℝ) * Real.log N))
  have htend_lb' : Tendsto lbSeq atTop (𝓝 (ENNReal.ofReal (1 + Real.log S / Real.log N))) :=
    (tendsto_add_atTop_iff_nat 1).mp htend_lb
  have hev_lb : ∀ᶠ n : ℕ in atTop,
      lbSeq n ≤
        ENNReal.ofReal (Real.log (packFn (r ^ n) : ℝ) / ((n : ℝ) * (-Real.log r))) := by
    have hev_m := (tendsto_sub_atTop_nat 1).eventually hev_card
    filter_upwards [hev_m, eventually_ge_atTop 1] with n hm hn1
    have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn1
    rw [← hn_eq] at hm ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hneg_log_r]
    have hm1 : (0 : ℝ) < (((n - 1) + 1 : ℕ) : ℝ) := by positivity
    refine div_le_div_of_nonneg_right ?_ (mul_pos hm1 hlogN).le
    exact Real.log_le_log (mul_pos (half_pos hC₁) (pow_pos (mul_pos hN0 hS0) (n - 1))) hm
  calc
    ENNReal.ofReal (1 + Real.log (∑ i : Fin N, |d i|) / Real.log N)
      = liminf lbSeq atTop := htend_lb'.liminf_eq.symm
    _ ≤ liminf
          (fun n : ℕ ↦
            ENNReal.ofReal (Real.log (packFn (r ^ n) : ℝ) / ((n : ℝ) * (-Real.log r))))
          atTop := liminf_le_liminf hev_lb (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ Metric.lowerBoxDim (fifGraphSet hab hN y d hd) := hlim

/-- In the supercritical regime `1 < ∑ i, |d i|` with non-collinear interpolation ordinates, the
lower box-counting dimension of `fifGraphSet` equals `1 + log(∑ i, |d i|) / log N`
(Theorem 2.3). -/
theorem lowerBoxDim_fifGraphSet_eq_of_sum_gt_one {a b : ℝ} (hab : a < b) {N : ℕ} (hN2 : 2 ≤ N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1)
    (hS : 1 < ∑ i : Fin N, |d i|) (hy : NonCollinearData y) :
    let hN : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_two hN2
    Metric.lowerBoxDim (fifGraphSet hab hN y d hd) =
      ENNReal.ofReal (1 + Real.log (∑ i : Fin N, |d i|) / Real.log N) := by
  intro hN
  refine le_antisymm ?_ (lowerBoxDim_fifGraphSet_ge_of_sum_gt_one hab hN2 y d hd hS hy)
  have hmax : max (∑ i : Fin N, |d i|) 1 = ∑ i : Fin N, |d i| := max_eq_left hS.le
  have hle :=
    (Metric.lowerBoxDim_le_upperBoxDim _).trans (upperBoxDim_fifGraphSet_le hab hN2 y d hd)
  rwa [hmax] at hle

/-- In the supercritical regime `1 < ∑ i, |d i|` with non-collinear interpolation ordinates, the
upper box-counting dimension of `fifGraphSet` equals `1 + log(∑ i, |d i|) / log N`
(Theorem 2.3). -/
theorem upperBoxDim_fifGraphSet_eq_of_sum_gt_one {a b : ℝ} (hab : a < b) {N : ℕ} (hN2 : 2 ≤ N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1)
    (hS : 1 < ∑ i : Fin N, |d i|) (hy : NonCollinearData y) :
    let hN : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_two hN2
    Metric.upperBoxDim (fifGraphSet hab hN y d hd) =
      ENNReal.ofReal (1 + Real.log (∑ i : Fin N, |d i|) / Real.log N) := by
  intro hN
  refine le_antisymm ?_ ?_
  · have hmax : max (∑ i : Fin N, |d i|) 1 = ∑ i : Fin N, |d i| := max_eq_left hS.le
    have hle := upperBoxDim_fifGraphSet_le hab hN2 y d hd
    rwa [hmax] at hle
  · exact (lowerBoxDim_fifGraphSet_ge_of_sum_gt_one hab hN2 y d hd hS hy).trans
      (Metric.lowerBoxDim_le_upperBoxDim _)

end LowerBoundSupercritical

section SharpnessCounterexample

/-- Sharpness counterexample showing non-collinearity is essential in Theorem 2.3 when
`∑ i, |d i| > 1`: for `a = 0`, `b = 1`, `N = 2`, `y = 0`, and `d = ![3 / 4, 3 / 4]`, we have
`∑ i, |d i| = 3 / 2 > 1` and `fifShear = 0`, yet the graph is `[0, 1] × {0}` and has upper
box-counting dimension `1`. -/
theorem upperBoxDim_fifGraphSet_zero_ord_eq_one :
    let d : Fin 2 → ℝ := ![3 / 4, 3 / 4]
    have hd : ∀ i, |d i| < 1 := fun i ↦ by fin_cases i <;> norm_num [d]
    1 < ∑ i : Fin 2, |d i| ∧
      (∀ i : Fin 2, fifShear 0 1 0 d i = 0) ∧
      Metric.upperBoxDim (fifGraphSet zero_lt_one Nat.zero_lt_two 0 d hd) = 1 := by
  intro d hd
  have hsum : 1 < ∑ i : Fin 2, |d i| := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, d]
    norm_num
  have hf0 : fif zero_lt_one Nat.zero_lt_two 0 d hd = 0 := by
    ext x
    rw [fif_eq_sum_fifBasis]
    simp
  have hshift : ∀ i : Fin 2, fifShift 0 1 0 d i = 0 := by
    intro i
    have hrb :=
      fif_rb_eq zero_lt_one Nat.zero_lt_two 0 d hd i ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
    rw [hf0] at hrb
    simpa using hrb.symm
  have hshear : ∀ i : Fin 2, fifShear 0 1 0 d i = 0 := by
    intro i
    have hrb :=
      fif_rb_eq zero_lt_one Nat.zero_lt_two 0 d hd i ⟨1, Set.right_mem_Icc.2 zero_le_one⟩
    rw [hf0, hshift i] at hrb
    simpa using hrb.symm
  have hgraph : fifGraphSet zero_lt_one Nat.zero_lt_two 0 d hd =
      (fun x : ℝ ↦ (x, (0 : ℝ))) '' Set.Icc 0 1 := by
    ext p
    simp only [mem_fifGraphSet, hf0, ContinuousMap.zero_apply, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hisom : Isometry (fun x : ℝ ↦ (x, (0 : ℝ))) := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    simp [Prod.dist_eq]
  refine ⟨hsum, hshear, ?_⟩
  rw [hgraph, (hisom.biLipschitzOnWith).upperBoxDim_image, Metric.upperBoxDim_Icc_zero_one]

end SharpnessCounterexample

end Papers.arxiv_2603_28288

end
