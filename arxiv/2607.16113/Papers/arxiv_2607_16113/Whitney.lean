module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Duncan, Ana Vargas, "Sharp L^4
   restriction estimates for surfaces of codimension two in R^5", arXiv:2607.16113,
   https://arxiv.org/abs/2607.16113. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Dyadic Whitney decomposition and Plancherel sumset orthogonality

1D and 3D dyadic Whitney decompositions of `[0, 1]` and `[0, 1]³` together with the `L²` sumset
orthogonality estimate for the codimension-two Fourier extension operator on `ℝ⁵`.

## Main declarations

* `Papers.«arxiv-2607.16113».dyadicIco`, `Papers.«arxiv-2607.16113».WhitneyPair1D`,
  `Papers.«arxiv-2607.16113».whitneyPair1D_sep`,
  `Papers.«arxiv-2607.16113».whitneyPair1D_unique_partition`,
  `Papers.«arxiv-2607.16113».whitneyPair1D_sumset_overlap`,
  `Papers.«arxiv-2607.16113».whitneyPair1D_fiber_card`: 1D dyadic intervals, Whitney pairs,
  separation, unique partition of `[0, 1)² \ Δ`, sumset overlap `≤ 4`, and fiber card `≤ 4`.
* `Papers.«arxiv-2607.16113».unitCubeIco`, `Papers.«arxiv-2607.16113».unitCube`,
  `Papers.«arxiv-2607.16113».dyadicBox`, `Papers.«arxiv-2607.16113».WhitneyPair3D`,
  `Papers.«arxiv-2607.16113».whitneyPairs3D`, `Papers.«arxiv-2607.16113».whitneyPair3D_sep`,
  `Papers.«arxiv-2607.16113».whitneyPair3D_unique_partition`,
  `Papers.«arxiv-2607.16113».whitneyPair3D_partition_eq`,
  `Papers.«arxiv-2607.16113».volume_unitCube_prod_sdiff_whitneyDomain`,
  `Papers.«arxiv-2607.16113».whitneyPair3D_sumset_overlap`,
  `Papers.«arxiv-2607.16113».whitneyPair3D_fiber_card`: 3D dyadic boxes, Whitney pairs, partition
  away from coordinate diagonals, null complement, and overlap/fiber `≤ 64`.
* `Papers.«arxiv-2607.16113».phaseExtOp`, `Papers.«arxiv-2607.16113».eLpNorm_whitney_sumset_le`:
  extension operator `ℝ³ → ℝ⁵` and 3D Plancherel sumset orthogonality with constant `64`.
* `Papers.«arxiv-2607.16113».phaseExtOp_indicator_sq_eq_tsum`,
  `Papers.«arxiv-2607.16113».eLpNorm_tsum_le`,
  `Papers.«arxiv-2607.16113».eLpNorm_phaseExtOp_indicator_sq_le`: Whitney decomposition of
  `(phaseExtOp ψ unitCube (Ω.indicator 1) x) ^ 2` and the Minkowski + orthogonality bound.

## Source correspondence

Section `\label{CMt}` (around `\label{bilinearCM}` and `\label{linearCM}`) of
`L4-estimates_archiv_submission.tex` (`arXiv:2607.16113v1`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Convolution ENNReal FourierTransform Pointwise RealInnerProductSpace

namespace Papers.arxiv_2607_16113

open MeasureTheory

/-! ### 1D dyadic intervals and Whitney pairs -/

/-- The half-open dyadic interval `[m · 2⁻ʲ, (m + 1) · 2⁻ʲ)` of level `j` and index `m`. -/
def dyadicIco (j m : ℕ) : Set ℝ :=
  Set.Ico ((m : ℝ) * (2 : ℝ)⁻¹ ^ j) (((m : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j)

theorem dyadicIco_def (j m : ℕ) :
    dyadicIco j m = Set.Ico ((m : ℝ) * (2 : ℝ)⁻¹ ^ j) (((m : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j) := rfl

@[simp, grind =]
theorem mem_dyadicIco {j m : ℕ} {x : ℝ} :
    x ∈ dyadicIco j m ↔ (m : ℝ) * (2 : ℝ)⁻¹ ^ j ≤ x ∧ x < ((m : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j :=
  Iff.rfl

@[measurability]
theorem measurableSet_dyadicIco (j m : ℕ) : MeasurableSet (dyadicIco j m) := measurableSet_Ico

/-- Every 1D dyadic interval is nonempty. -/
theorem dyadicIco_nonempty (j m : ℕ) : (dyadicIco j m).Nonempty := by
  have h : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
  exact ⟨(m : ℝ) * (2 : ℝ)⁻¹ ^ j, le_rfl, by linarith⟩

/-- For `m < 2 ^ j`, `dyadicIco j m` lies in `[0, 1)`. -/
theorem dyadicIco_subset_Ico_zero_one {j m : ℕ} (hm : m < 2 ^ j) :
    dyadicIco j m ⊆ Set.Ico (0 : ℝ) 1 := fun _ hx ↦ by
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
  have hm1 : ((m : ℝ) + 1) ≤ (2 ^ j : ℕ) := by exact_mod_cast hm
  refine ⟨le_trans (by positivity) hx.1, hx.2.trans_le ?_⟩
  calc ((m : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j ≤ ((2 ^ j : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ j := by gcongr
    _ = 1 := by push_cast; rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]

/-- For `m < 2 ^ j`, `dyadicIco j m` lies in `[0, 1]`. -/
theorem dyadicIco_subset_Icc_zero_one {j m : ℕ} (hm : m < 2 ^ j) :
    dyadicIco j m ⊆ Set.Icc (0 : ℝ) 1 :=
  (dyadicIco_subset_Ico_zero_one hm).trans Set.Ico_subset_Icc_self

/-- The Lebesgue measure of `dyadicIco j m` is `2⁻ʲ`. -/
theorem volume_dyadicIco (j m : ℕ) : volume (dyadicIco j m) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) := by
  rw [dyadicIco_def, Real.volume_Ico]; congr 1; ring

/-- The real Lebesgue measure of `dyadicIco j m` is `2⁻ʲ`. -/
theorem volume_real_dyadicIco (j m : ℕ) : volume.real (dyadicIco j m) = (2 : ℝ)⁻¹ ^ j := by
  rw [measureReal_def, volume_dyadicIco, ENNReal.toReal_ofReal (by positivity)]

/-- Distinct dyadic intervals of the same level are disjoint. -/
theorem disjoint_dyadicIco {j m n : ℕ} (hmn : m ≠ n) :
    Disjoint (dyadicIco j m) (dyadicIco j n) := by
  rw [Set.disjoint_left]; intro x hxm hxn
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
  rcases lt_or_gt_of_ne hmn with hlt | hlt
  · have h1 : ((m : ℝ) + 1) ≤ n := by exact_mod_cast hlt
    nlinarith [hxm.2, hxn.1]
  · have h1 : ((n : ℝ) + 1) ≤ m := by exact_mod_cast hlt
    nlinarith [hxn.2, hxm.1]

private lemma mem_dyadicIco_iff_natFloor {j m : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    x ∈ dyadicIco j m ↔ Nat.floor (x * 2 ^ j) = m := by
  have hpos : (0 : ℝ) < 2 ^ j := by positivity
  rw [mem_dyadicIco, inv_pow, mul_inv_le_iff₀ hpos, lt_mul_inv_iff₀ hpos,
    Nat.floor_eq_iff (mul_nonneg hx hpos.le)]

private lemma mem_dyadicIco_div_two {j m : ℕ} {x : ℝ} (hx : x ∈ dyadicIco (j + 1) m) :
    x ∈ dyadicIco j (m / 2) := by
  rw [mem_dyadicIco] at hx ⊢
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (j + 1) := by positivity
  have hpow : (2 : ℝ)⁻¹ ^ j = 2 * (2 : ℝ)⁻¹ ^ (j + 1) := by rw [pow_succ', ← mul_assoc]; norm_num
  have h1 : ((2 * (m / 2) : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.mul_div_le m 2
  have h2 : ((m + 1 : ℕ) : ℝ) ≤ 2 * ((m / 2 : ℕ) + 1) := by
    exact_mod_cast (by omega : m + 1 ≤ 2 * (m / 2 + 1))
  push_cast at h1 h2; rw [hpow]; exact ⟨by nlinarith, by nlinarith⟩

private lemma natFloor_mul_two_pow_lt {j : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Nat.floor (x * 2 ^ j) < 2 ^ j := by
  have hpos : (0 : ℝ) < 2 ^ j := by positivity
  rw [Nat.floor_lt (mul_nonneg hx0 hpos.le)]; push_cast
  exact (mul_lt_mul_of_pos_right hx1 hpos).trans_eq (one_mul _)

/-- A pair `(m, n)` of dyadic indices at level `j` is a 1D Whitney pair if `m, n < 2 ^ j`,
`2 ≤ |m - n|`, and `|m / 2 - n / 2| ≤ 1`. -/
def WhitneyPair1D (j m n : ℕ) : Prop :=
  m < 2 ^ j ∧ n < 2 ^ j ∧ 2 ≤ Int.natAbs ((m : ℤ) - n) ∧
    Int.natAbs ((m / 2 : ℤ) - (n / 2 : ℤ)) ≤ 1

theorem whitneyPair1D_def (j m n : ℕ) :
    WhitneyPair1D j m n ↔ m < 2 ^ j ∧ n < 2 ^ j ∧ 2 ≤ Int.natAbs ((m : ℤ) - n) ∧
      Int.natAbs ((m / 2 : ℤ) - (n / 2 : ℤ)) ≤ 1 := Iff.rfl

instance instDecidableWhitneyPair1D (j m n : ℕ) : Decidable (WhitneyPair1D j m n) :=
  inferInstanceAs (Decidable (m < 2 ^ j ∧ n < 2 ^ j ∧ 2 ≤ Int.natAbs ((m : ℤ) - n) ∧
    Int.natAbs ((m / 2 : ℤ) - (n / 2 : ℤ)) ≤ 1))

/-- Symmetry of 1D Whitney pairs. -/
theorem WhitneyPair1D.symm {j m n : ℕ} (h : WhitneyPair1D j m n) : WhitneyPair1D j n m := by
  rcases h with ⟨hm, hn, hsep, hpar⟩; exact ⟨hn, hm, by omega, by omega⟩

/-- Every 1D Whitney pair occurs at level `j ≥ 2`. -/
theorem WhitneyPair1D.two_le_level {j m n : ℕ} (h : WhitneyPair1D j m n) : 2 ≤ j := by
  rcases h with ⟨hm, hn, hsep, -⟩
  by_contra hlt; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp at hm hn <;> omega

/-- In any 1D Whitney pair `(m, n)`, the index gap `|m - n|` is `2` or `3`. -/
theorem WhitneyPair1D.natAbs_sub_mem {j m n : ℕ} (h : WhitneyPair1D j m n) :
    Int.natAbs ((m : ℤ) - n) ∈ ({2, 3} : Set ℕ) := by
  rcases h with ⟨-, -, hsep, hpar⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

private lemma whitneyPair1D_sep_of_lt {j m n : ℕ} (hlo : m + 2 ≤ n) (hhi : n ≤ m + 3) :
    (∀ x ∈ dyadicIco j m, ∀ y ∈ dyadicIco j n,
      (2 : ℝ)⁻¹ ^ j ≤ |x - y| ∧ |x - y| ≤ 4 * (2 : ℝ)⁻¹ ^ j) ∧
    (∀ x ∈ dyadicIco j m, ∀ y ∈ dyadicIco j n, x < y) := by
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
  have hlt : ∀ x ∈ dyadicIco j m, ∀ y ∈ dyadicIco j n, x < y := fun x hx y hy ↦ by
    have h1 : ((m : ℝ) + 1) ≤ n := by exact_mod_cast (by omega : m + 1 ≤ n)
    nlinarith [hx.2, hy.1]
  refine ⟨fun x hx y hy ↦ ?_, hlt⟩
  have h1 : (m : ℝ) + 2 ≤ n := by exact_mod_cast hlo
  have h2 : (n : ℝ) ≤ m + 3 := by exact_mod_cast hhi
  rw [abs_of_neg (sub_neg.2 (hlt x hx y hy)), neg_sub]
  exact ⟨by nlinarith [hx.2, hy.1], by nlinarith [hx.1, hy.2]⟩

/-- Points in a 1D Whitney pair at level `j` satisfy `2⁻ʲ ≤ |x - y| ≤ 4 · 2⁻ʲ`, and the
intervals lie strictly on one side of each other. -/
theorem whitneyPair1D_sep {j m n : ℕ} (h : WhitneyPair1D j m n) :
    (∀ x ∈ dyadicIco j m, ∀ y ∈ dyadicIco j n,
      (2 : ℝ)⁻¹ ^ j ≤ |x - y| ∧ |x - y| ≤ 4 * (2 : ℝ)⁻¹ ^ j) ∧
    ((∀ x ∈ dyadicIco j m, ∀ y ∈ dyadicIco j n, x < y) ∨
      (∀ x ∈ dyadicIco j m, ∀ y ∈ dyadicIco j n, y < x)) := by
  have hmem := h.natAbs_sub_mem; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases lt_or_gt_of_ne (by omega : m ≠ n) with hlt | hlt
  · have hs := whitneyPair1D_sep_of_lt (j := j) (by omega : m + 2 ≤ n) (by omega : n ≤ m + 3)
    exact ⟨hs.1, Or.inl hs.2⟩
  · have hs := whitneyPair1D_sep_of_lt (j := j) (by omega : n + 2 ≤ m) (by omega : m ≤ n + 3)
    exact ⟨fun x hx y hy ↦ by simpa only [abs_sub_comm] using hs.1 y hy x hx,
      Or.inr fun x hx y hy ↦ hs.2 y hy x hx⟩

/-- Every pair of distinct points in `[0, 1)` belongs to a unique 1D Whitney pair `(j, m, n)`. -/
theorem whitneyPair1D_unique_partition {x y : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hy : y ∈ Set.Ico (0 : ℝ) 1) (hxy : x ≠ y) :
    ∃! q : ℕ × ℕ × ℕ,
      WhitneyPair1D q.1 q.2.1 q.2.2 ∧ x ∈ dyadicIco q.1 q.2.1 ∧ y ∈ dyadicIco q.1 q.2.2 := by
  classical
  let idx (z : ℝ) (j : ℕ) : ℕ := Nat.floor (z * 2 ^ j)
  have hmem (z : ℝ) (hz : z ∈ Set.Ico (0 : ℝ) 1) (j : ℕ) : z ∈ dyadicIco j (idx z j) :=
    (mem_dyadicIco_iff_natFloor hz.1).2 rfl
  have hdiv (z : ℝ) (hz : z ∈ Set.Ico (0 : ℝ) 1) (j : ℕ) : idx z (j + 1) / 2 = idx z j :=
    ((mem_dyadicIco_iff_natFloor hz.1).1 (mem_dyadicIco_div_two (hmem z hz (j + 1)))).symm
  let sep (j : ℕ) : ℕ := Int.natAbs ((idx x j : ℤ) - idx y j)
  have hstep (j : ℕ) (hj : 2 ≤ sep j) : 2 ≤ sep (j + 1) := by
    have hx' : ((idx x (j + 1) / 2 : ℕ) : ℤ) = idx x j := by exact_mod_cast hdiv x hx j
    have hy' : ((idx y (j + 1) / 2 : ℕ) : ℤ) = idx y j := by exact_mod_cast hdiv y hy j
    dsimp only [sep] at hj ⊢; omega
  have hmono (j k : ℕ) (hjk : j ≤ k) (hj : 2 ≤ sep j) : 2 ≤ sep k := by
    induction k, hjk using Nat.le_induction with
    | base => exact hj
    | succ k _ ih => exact hstep k ih
  have hex : ∃ j : ℕ, 2 ≤ sep j := by
    have hdx : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxy)
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 / |x - y|) (one_lt_two (α := ℝ))
    refine ⟨j, ?_⟩; by_contra hle; dsimp only [sep] at hle
    have hxm := mem_dyadicIco.1 (hmem x hx j); have hyn := mem_dyadicIco.1 (hmem y hy j)
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
    have h1 : (idx x j : ℝ) - idx y j ≤ 1 := by
      exact_mod_cast (by omega : (idx x j : ℤ) - idx y j ≤ 1)
    have h2 : (idx y j : ℝ) - idx x j ≤ 1 := by
      exact_mod_cast (by omega : (idx y j : ℤ) - idx x j ≤ 1)
    have hbound : |x - y| < 2 * (2 : ℝ)⁻¹ ^ j := abs_sub_lt_iff.2 ⟨by nlinarith, by nlinarith⟩
    have h2' : 2 * (2 : ℝ)⁻¹ ^ j < |x - y| := by
      rw [inv_pow, mul_inv_lt_iff₀ (by positivity)]; exact (div_lt_iff₀' hdx).1 hj
    linarith
  set j₀ := Nat.find hex; have hj₀_spec : 2 ≤ sep j₀ := Nat.find_spec hex
  have hj₀_pos : 0 < j₀ := Nat.pos_of_ne_zero fun h0 ↦ by
    have : sep 0 = 0 := by simp [sep, idx, Nat.floor_eq_zero.2 hx.2, Nat.floor_eq_zero.2 hy.2]
    rw [h0, this] at hj₀_spec; omega
  have hj₀_pred : sep (j₀ - 1) ≤ 1 := by
    have : ¬2 ≤ sep (j₀ - 1) := Nat.find_min hex (Nat.sub_lt hj₀_pos zero_lt_one); omega
  have hdiv_eq (z : ℝ) (hz : z ∈ Set.Ico (0 : ℝ) 1) {j : ℕ} (hj : 0 < j) :
      ((idx z j : ℤ) / 2) = idx z (j - 1) := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_ediv]
    exact_mod_cast (by conv_lhs => rw [← Nat.sub_add_cancel hj]; exact hdiv z hz (j - 1))
  refine ⟨(j₀, idx x j₀, idx y j₀), ⟨⟨natFloor_mul_two_pow_lt hx.1 hx.2,
    natFloor_mul_two_pow_lt hy.1 hy.2, hj₀_spec,
    by rw [hdiv_eq x hx hj₀_pos, hdiv_eq y hy hj₀_pos]; exact hj₀_pred⟩,
    hmem x hx j₀, hmem y hy j₀⟩, ?_⟩
  rintro ⟨j, m, n⟩ ⟨hw, hxm, hyn⟩
  obtain rfl : idx x j = m := (mem_dyadicIco_iff_natFloor hx.1).1 hxm
  obtain rfl : idx y j = n := (mem_dyadicIco_iff_natFloor hy.1).1 hyn
  have hsep_pred : sep (j - 1) ≤ 1 := by
    have hpar := hw.2.2.2; dsimp only [sep]
    rwa [← hdiv_eq x hx (by have := hw.two_le_level; omega),
      ← hdiv_eq y hy (by have := hw.two_le_level; omega)]
  have hj_eq : j = j₀ := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Nat.find_min hex hlt hw.2.2.1
    · have := hmono j₀ (j - 1) (by omega) hj₀_spec; omega
  subst hj_eq; rfl

/-- For any `j : ℕ` and `u : ℝ`, at most `4` pairs in `Fin (2 ^ j) × Fin (2 ^ j)` are 1D Whitney
pairs whose sumset `dyadicIco j p.1 + dyadicIco j p.2` contains `u`. -/
theorem whitneyPair1D_sumset_overlap (j : ℕ) (u : ℝ) :
    {p : Fin (2 ^ j) × Fin (2 ^ j) |
      WhitneyPair1D j p.1 p.2 ∧ u ∈ dyadicIco j p.1 + dyadicIco j p.2}.ncard ≤ 4 := by
  classical
  let hinv : ℝ := (2 : ℝ)⁻¹ ^ j; have hpos : (0 : ℝ) < hinv := by positivity
  let k : ℤ := Int.floor (u / hinv)
  let f : Fin (2 ^ j) × Fin (2 ^ j) → ℤ := fun p ↦ (p.1.val : ℤ) - p.2.val
  let S : Set (Fin (2 ^ j) × Fin (2 ^ j)) :=
    {p | WhitneyPair1D j p.1 p.2 ∧ u ∈ dyadicIco j p.1 + dyadicIco j p.2}
  have himage : f '' S ⊆ (({-3, -2, 2, 3} : Finset ℤ) : Set ℤ) := by
    rintro _ ⟨p, hp, rfl⟩; have hmem := hp.1.natAbs_sub_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, f] at hmem ⊢; omega
  have hinj : Set.InjOn f S := fun p hp q hq hpq ↦ by
    have hsum_range (r : Fin (2 ^ j) × Fin (2 ^ j)) (hr : u ∈ dyadicIco j r.1 + dyadicIco j r.2) :
        (r.1.val : ℤ) + r.2.val = k - 1 ∨ (r.1.val : ℤ) + r.2.val = k := by
      rcases Set.mem_add.1 hr with ⟨a, ha, b, hb, rfl⟩; rw [mem_dyadicIco] at ha hb
      have hlo : ((r.1.val : ℝ) + r.2.val) ≤ (a + b) / hinv := by
        rw [le_div_iff₀ hpos]; dsimp only [hinv]; linarith [ha.1, hb.1]
      have hhi : (a + b) / hinv < ((r.1.val : ℝ) + r.2.val) + 2 := by
        rw [div_lt_iff₀ hpos]; dsimp only [hinv]; linarith [ha.2, hb.2]
      have h1z : (r.1.val : ℤ) + r.2.val < k + 1 := by
        exact_mod_cast (show ((r.1.val : ℤ) + r.2.val : ℝ) < k + 1 by
          push_cast; exact hlo.trans_lt (Int.lt_floor_add_one _))
      have h2z : k < (r.1.val : ℤ) + r.2.val + 2 := by
        exact_mod_cast (show (k : ℝ) < ((r.1.val : ℤ) + r.2.val : ℝ) + 2 by
          push_cast; exact (Int.floor_le ((a + b) / hinv)).trans_lt hhi)
      omega
    have := hsum_range p hp.2; have := hsum_range q hq.2
    have hdiff : (p.1.val : ℤ) - p.2.val = (q.1.val : ℤ) - q.2.val := hpq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  calc S.ncard = (f '' S).ncard := hinj.ncard_image.symm
    _ ≤ (({-3, -2, 2, 3} : Finset ℤ) : Set ℤ).ncard := Set.ncard_le_ncard himage (Set.toFinite _)
    _ = ({-3, -2, 2, 3} : Finset ℤ).card := Set.ncard_coe_finset _
    _ = 4 := by decide

/-- Finset version of `whitneyPair1D_sumset_overlap`. -/
theorem card_le_four_of_mem_dyadicIco_add {j : ℕ} {u : ℝ}
    {S : Finset (Fin (2 ^ j) × Fin (2 ^ j))}
    (hS : ∀ p ∈ S, WhitneyPair1D j p.1 p.2 ∧ u ∈ dyadicIco j p.1 + dyadicIco j p.2) :
    S.card ≤ 4 := by
  rw [← Set.ncard_coe_finset S]
  exact (Set.ncard_le_ncard (fun p hp ↦ hS p hp) (Set.toFinite _)).trans
    (whitneyPair1D_sumset_overlap j u)

/-- For fixed `j` and `m`, at most `4` indices `n : Fin (2 ^ j)` form a 1D Whitney pair with `m`. -/
theorem whitneyPair1D_fiber_card (j : ℕ) (m : Fin (2 ^ j)) :
    (Finset.univ.filter fun n : Fin (2 ^ j) ↦ WhitneyPair1D j m n).card ≤ 4 := by
  let S := Finset.univ.filter fun n : Fin (2 ^ j) ↦ WhitneyPair1D j m n
  let f : Fin (2 ^ j) → ℤ := fun n ↦ (m.val : ℤ) - n.val
  have himage : S.image f ⊆ {-3, -2, 2, 3} := fun d hd ↦ by
    rcases Finset.mem_image.1 hd with ⟨n, hn, rfl⟩
    have hmem := ((Finset.mem_filter.1 hn).2).natAbs_sub_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton, f] at hmem ⊢; omega
  have hinj : Set.InjOn f S := fun n _ n' _ hnn' ↦ Fin.ext (by dsimp [f] at hnn'; omega)
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ({-3, -2, 2, 3} : Finset ℤ).card := Finset.card_le_card himage
    _ = 4 := by decide

/-! ### 3D dyadic boxes and Whitney pairs -/

/-- The half-open unit cube `[0, 1)³` in `EuclideanSpace ℝ (Fin 3)`. -/
def unitCubeIco : Set (EuclideanSpace ℝ (Fin 3)) := {ξ | ∀ i, ξ i ∈ Set.Ico (0 : ℝ) 1}

/-- The closed unit cube `[0, 1]³` in `EuclideanSpace ℝ (Fin 3)`. -/
def unitCube : Set (EuclideanSpace ℝ (Fin 3)) := {ξ | ∀ i, ξ i ∈ Set.Icc (0 : ℝ) 1}

@[simp, grind =]
theorem mem_unitCubeIco {ξ : EuclideanSpace ℝ (Fin 3)} :
    ξ ∈ unitCubeIco ↔ ∀ i, ξ i ∈ Set.Ico (0 : ℝ) 1 := Iff.rfl

@[simp, grind =]
theorem mem_unitCube {ξ : EuclideanSpace ℝ (Fin 3)} :
    ξ ∈ unitCube ↔ ∀ i, ξ i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- `[0, 1)³` is contained in `[0, 1]³`. -/
theorem unitCubeIco_subset_unitCube : unitCubeIco ⊆ unitCube :=
  fun _ h i ↦ Set.Ico_subset_Icc_self (h i)

private lemma measurableSet_coord_box (s : Fin 3 → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
    MeasurableSet {ξ : EuclideanSpace ℝ (Fin 3) | ∀ i, ξ i ∈ s i} := by
  rw [show {ξ : EuclideanSpace ℝ (Fin 3) | ∀ i, ξ i ∈ s i} =
      ⋂ i : Fin 3, (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ξ i) ⁻¹' s i from by ext ξ; simp]
  exact MeasurableSet.iInter fun i ↦ (hs i).preimage (EuclideanSpace.proj i).continuous.measurable

@[measurability]
theorem measurableSet_unitCubeIco : MeasurableSet unitCubeIco :=
  measurableSet_coord_box _ fun _ ↦ measurableSet_Ico

@[measurability]
theorem measurableSet_unitCube : MeasurableSet unitCube :=
  measurableSet_coord_box _ fun _ ↦ measurableSet_Icc

/-- `[0, 1]³` is compact. -/
theorem isCompact_unitCube : IsCompact unitCube := by
  have h : unitCube = WithLp.toLp 2 '' Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1 := by
    ext ξ; simp only [mem_unitCube, Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun hξ ↦ ⟨ξ.ofLp, hξ, rfl⟩, fun ⟨x, hx, hxe⟩ i ↦ hxe ▸ hx i⟩
  rw [h]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

private lemma volume_preimage_ofLp_pi {n : ℕ} (I : Fin n → Set ℝ) (hI : ∀ i, MeasurableSet (I i)) :
    volume ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹' Set.univ.pi I) =
      ∏ i : Fin n, volume (I i) := by
  rw [(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi hI).nullMeasurableSet, volume_pi, Measure.pi_pi]

/-- The volume of `[0, 1)³` is `1`. -/
theorem volume_unitCubeIco : volume unitCubeIco = 1 := by
  rw [show unitCubeIco = (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) ⁻¹'
      Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1 from by ext ξ; simp [mem_unitCubeIco],
    volume_preimage_ofLp_pi _ (fun _ ↦ measurableSet_Ico)]
  simp [Real.volume_Ico]

/-- The volume of `[0, 1]³` is `1`. -/
theorem volume_unitCube : volume unitCube = 1 := by
  have h : unitCube = (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) ⁻¹'
      Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1 := by
    ext ξ; simp only [mem_unitCube, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc]
  rw [h, volume_preimage_ofLp_pi _ (fun _ ↦ measurableSet_Icc)]; simp [Real.volume_Icc]

/-- The difference `[0, 1]³ \ [0, 1)³` has Lebesgue measure zero. -/
theorem volume_unitCube_sdiff_unitCubeIco : volume (unitCube \ unitCubeIco) = 0 := by
  rw [measure_sdiff unitCubeIco_subset_unitCube measurableSet_unitCubeIco.nullMeasurableSet
    (by simp [volume_unitCubeIco]), volume_unitCube, volume_unitCubeIco, tsub_self]

/-- The 3D dyadic box of side lengths `2⁻ʲ × 2⁻ᵏ × 2⁻ˡ` indexed by `(m₁, m₂, m₃)`. -/
def dyadicBox (j k ℓ m₁ m₂ m₃ : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {ξ | ξ 0 ∈ dyadicIco j m₁ ∧ ξ 1 ∈ dyadicIco k m₂ ∧ ξ 2 ∈ dyadicIco ℓ m₃}

theorem dyadicBox_def (j k ℓ m₁ m₂ m₃ : ℕ) :
    dyadicBox j k ℓ m₁ m₂ m₃ =
      {ξ | ξ 0 ∈ dyadicIco j m₁ ∧ ξ 1 ∈ dyadicIco k m₂ ∧ ξ 2 ∈ dyadicIco ℓ m₃} := rfl

@[simp, grind =]
theorem mem_dyadicBox {j k ℓ m₁ m₂ m₃ : ℕ} {ξ : EuclideanSpace ℝ (Fin 3)} :
    ξ ∈ dyadicBox j k ℓ m₁ m₂ m₃ ↔
      ξ 0 ∈ dyadicIco j m₁ ∧ ξ 1 ∈ dyadicIco k m₂ ∧ ξ 2 ∈ dyadicIco ℓ m₃ := Iff.rfl

@[measurability]
theorem measurableSet_dyadicBox (j k ℓ m₁ m₂ m₃ : ℕ) :
    MeasurableSet (dyadicBox j k ℓ m₁ m₂ m₃) := by
  rw [show dyadicBox j k ℓ m₁ m₂ m₃ = {ξ : EuclideanSpace ℝ (Fin 3) |
      ∀ i, ξ i ∈ ![dyadicIco j m₁, dyadicIco k m₂, dyadicIco ℓ m₃] i}
    from by ext ξ; simp [Fin.forall_fin_succ]]
  exact measurableSet_coord_box _ fun i ↦ by fin_cases i <;> exact measurableSet_dyadicIco _ _

/-- A 3D dyadic box with `m₁ < 2 ^ j`, `m₂ < 2 ^ k`, `m₃ < 2 ^ ℓ` lies in `[0, 1)³`. -/
theorem dyadicBox_subset_unitCubeIco {j k ℓ m₁ m₂ m₃ : ℕ}
    (hm₁ : m₁ < 2 ^ j) (hm₂ : m₂ < 2 ^ k) (hm₃ : m₃ < 2 ^ ℓ) :
    dyadicBox j k ℓ m₁ m₂ m₃ ⊆ unitCubeIco := fun _ hξ i ↦ by
  fin_cases i
  · exact dyadicIco_subset_Ico_zero_one hm₁ hξ.1
  · exact dyadicIco_subset_Ico_zero_one hm₂ hξ.2.1
  · exact dyadicIco_subset_Ico_zero_one hm₃ hξ.2.2

/-- A 3D dyadic box with `m₁ < 2 ^ j`, `m₂ < 2 ^ k`, `m₃ < 2 ^ ℓ` lies in `[0, 1]³`. -/
theorem dyadicBox_subset_unitCube {j k ℓ m₁ m₂ m₃ : ℕ}
    (hm₁ : m₁ < 2 ^ j) (hm₂ : m₂ < 2 ^ k) (hm₃ : m₃ < 2 ^ ℓ) :
    dyadicBox j k ℓ m₁ m₂ m₃ ⊆ unitCube :=
  (dyadicBox_subset_unitCubeIco hm₁ hm₂ hm₃).trans unitCubeIco_subset_unitCube

/-- The union of all dyadic boxes at scale `(j, k, ℓ)` equals `[0, 1)³`. -/
theorem iUnion_dyadicBox_eq_unitCubeIco (j k ℓ : ℕ) :
    (⋃ m : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ),
      dyadicBox j k ℓ m.1 m.2.1 m.2.2) = unitCubeIco := by
  ext ξ; refine ⟨fun h ↦ ?_, fun hξ ↦ ?_⟩
  · rcases Set.mem_iUnion.1 h with ⟨m, hm⟩
    exact dyadicBox_subset_unitCubeIco m.1.isLt m.2.1.isLt m.2.2.isLt hm
  · refine Set.mem_iUnion.2 ⟨(⟨Nat.floor (ξ 0 * 2 ^ j),
      natFloor_mul_two_pow_lt (hξ 0).1 (hξ 0).2⟩,
      ⟨Nat.floor (ξ 1 * 2 ^ k), natFloor_mul_two_pow_lt (hξ 1).1 (hξ 1).2⟩,
      ⟨Nat.floor (ξ 2 * 2 ^ ℓ), natFloor_mul_two_pow_lt (hξ 2).1 (hξ 2).2⟩), ?_⟩
    exact ⟨(mem_dyadicIco_iff_natFloor (hξ 0).1).2 rfl,
      (mem_dyadicIco_iff_natFloor (hξ 1).1).2 rfl, (mem_dyadicIco_iff_natFloor (hξ 2).1).2 rfl⟩

/-- The Lebesgue measure of `dyadicBox j k ℓ m₁ m₂ m₃` is `2⁻⁽ʲ⁺ᵏ⁺ˡ⁾`. -/
theorem volume_dyadicBox (j k ℓ m₁ m₂ m₃ : ℕ) :
    volume (dyadicBox j k ℓ m₁ m₂ m₃) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + k + ℓ)) := by
  let I : Fin 3 → Set ℝ := ![dyadicIco j m₁, dyadicIco k m₂, dyadicIco ℓ m₃]
  have h : dyadicBox j k ℓ m₁ m₂ m₃ =
      (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) ⁻¹' Set.univ.pi I := by
    ext ξ; simp only [mem_dyadicBox, Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_succ,
      Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true, I,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h, volume_preimage_ofLp_pi I (fun i ↦ by fin_cases i <;> exact measurableSet_dyadicIco _ _),
    Fin.prod_univ_three]
  dsimp [I]
  rw [volume_dyadicIco, volume_dyadicIco, volume_dyadicIco,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [pow_add, pow_add]

/-- The real Lebesgue measure of `dyadicBox j k ℓ m₁ m₂ m₃` is `2⁻⁽ʲ⁺ᵏ⁺ˡ⁾`. -/
theorem volume_real_dyadicBox (j k ℓ m₁ m₂ m₃ : ℕ) :
    volume.real (dyadicBox j k ℓ m₁ m₂ m₃) = (2 : ℝ)⁻¹ ^ (j + k + ℓ) := by
  rw [measureReal_def, volume_dyadicBox, ENNReal.toReal_ofReal (by positivity)]

/-- Distinct dyadic boxes of the same scale `(j, k, ℓ)` are disjoint. -/
theorem disjoint_dyadicBox {j k ℓ m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (hne : (m₁, m₂, m₃) ≠ (n₁, n₂, n₃)) :
    Disjoint (dyadicBox j k ℓ m₁ m₂ m₃) (dyadicBox j k ℓ n₁ n₂ n₃) := by
  rw [Set.disjoint_left]; intro ξ hξm hξn
  by_cases h1 : m₁ ≠ n₁
  · exact Set.disjoint_left.1 (disjoint_dyadicIco h1) hξm.1 hξn.1
  by_cases h2 : m₂ ≠ n₂
  · exact Set.disjoint_left.1 (disjoint_dyadicIco h2) hξm.2.1 hξn.2.1
  exact Set.disjoint_left.1 (disjoint_dyadicIco (fun h3 ↦ hne (by simp [not_not.1 h1,
    not_not.1 h2, h3]))) hξm.2.2 hξn.2.2

/-- Coordinatewise inclusion for the sumset of two 3D dyadic boxes. -/
theorem mem_dyadicBox_add {j k ℓ m₁ m₂ m₃ n₁ n₂ n₃ : ℕ} {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ dyadicBox j k ℓ m₁ m₂ m₃ + dyadicBox j k ℓ n₁ n₂ n₃) :
    u 0 ∈ dyadicIco j m₁ + dyadicIco j n₁ ∧ u 1 ∈ dyadicIco k m₂ + dyadicIco k n₂ ∧
      u 2 ∈ dyadicIco ℓ m₃ + dyadicIco ℓ n₃ := by
  rcases Set.mem_add.1 hu with ⟨ξ, hξ, η, hη, rfl⟩
  exact ⟨Set.add_mem_add hξ.1 hη.1, Set.add_mem_add hξ.2.1 hη.2.1, Set.add_mem_add hξ.2.2 hη.2.2⟩

/-- A pair of 3D dyadic box indices `(m, n)` at scale `(j, k, ℓ)` is a 3D Whitney pair if each
of its three coordinates forms a 1D Whitney pair at the corresponding level. -/
def WhitneyPair3D (j k ℓ : ℕ) (m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) : Prop :=
  WhitneyPair1D j m.1 n.1 ∧ WhitneyPair1D k m.2.1 n.2.1 ∧ WhitneyPair1D ℓ m.2.2 n.2.2

theorem whitneyPair3D_def (j k ℓ : ℕ) (m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) :
    WhitneyPair3D j k ℓ m n ↔
      WhitneyPair1D j m.1 n.1 ∧ WhitneyPair1D k m.2.1 n.2.1 ∧ WhitneyPair1D ℓ m.2.2 n.2.2 :=
  Iff.rfl

instance instDecidableWhitneyPair3D (j k ℓ : ℕ)
    (m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) : Decidable (WhitneyPair3D j k ℓ m n) :=
  inferInstanceAs (Decidable
    (WhitneyPair1D j m.1 n.1 ∧ WhitneyPair1D k m.2.1 n.2.1 ∧ WhitneyPair1D ℓ m.2.2 n.2.2))

/-- Symmetry of 3D Whitney pairs. -/
theorem WhitneyPair3D.symm {j k ℓ : ℕ} {m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)}
    (h : WhitneyPair3D j k ℓ m n) : WhitneyPair3D j k ℓ n m :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- The finite set of all 3D Whitney pairs at scale `(j, k, ℓ)`. -/
def whitneyPairs3D (j k ℓ : ℕ) :
    Finset ((Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) ×
      (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ))) :=
  Finset.univ.filter fun p ↦ WhitneyPair3D j k ℓ p.1 p.2

theorem whitneyPairs3D_def (j k ℓ : ℕ) :
    whitneyPairs3D j k ℓ = Finset.univ.filter (fun p ↦ WhitneyPair3D j k ℓ p.1 p.2) := rfl

@[simp, grind =]
theorem mem_whitneyPairs3D {j k ℓ : ℕ}
    {p : (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) ×
      (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ))} :
    p ∈ whitneyPairs3D j k ℓ ↔ WhitneyPair3D j k ℓ p.1 p.2 := by simp [whitneyPairs3D]

/-- Coordinatewise separation and constant-sign ordering for a 3D Whitney pair. -/
theorem whitneyPair3D_sep {j k ℓ : ℕ} {m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)}
    (h : WhitneyPair3D j k ℓ m n) :
    (∀ ξ ∈ dyadicBox j k ℓ m.1 m.2.1 m.2.2, ∀ η ∈ dyadicBox j k ℓ n.1 n.2.1 n.2.2,
      ((2 : ℝ)⁻¹ ^ j ≤ |ξ 0 - η 0| ∧ |ξ 0 - η 0| ≤ 4 * (2 : ℝ)⁻¹ ^ j) ∧
      ((2 : ℝ)⁻¹ ^ k ≤ |ξ 1 - η 1| ∧ |ξ 1 - η 1| ≤ 4 * (2 : ℝ)⁻¹ ^ k) ∧
      ((2 : ℝ)⁻¹ ^ ℓ ≤ |ξ 2 - η 2| ∧ |ξ 2 - η 2| ≤ 4 * (2 : ℝ)⁻¹ ^ ℓ)) ∧
    ((∀ ξ ∈ dyadicBox j k ℓ m.1 m.2.1 m.2.2, ∀ η ∈ dyadicBox j k ℓ n.1 n.2.1 n.2.2, ξ 0 < η 0) ∨
      (∀ ξ ∈ dyadicBox j k ℓ m.1 m.2.1 m.2.2, ∀ η ∈ dyadicBox j k ℓ n.1 n.2.1 n.2.2, η 0 < ξ 0)) ∧
    ((∀ ξ ∈ dyadicBox j k ℓ m.1 m.2.1 m.2.2, ∀ η ∈ dyadicBox j k ℓ n.1 n.2.1 n.2.2, ξ 1 < η 1) ∨
      (∀ ξ ∈ dyadicBox j k ℓ m.1 m.2.1 m.2.2, ∀ η ∈ dyadicBox j k ℓ n.1 n.2.1 n.2.2, η 1 < ξ 1)) ∧
    ((∀ ξ ∈ dyadicBox j k ℓ m.1 m.2.1 m.2.2, ∀ η ∈ dyadicBox j k ℓ n.1 n.2.1 n.2.2, ξ 2 < η 2) ∨
      (∀ ξ ∈ dyadicBox j k ℓ m.1 m.2.1 m.2.2, ∀ η ∈ dyadicBox j k ℓ n.1 n.2.1 n.2.2,
        η 2 < ξ 2)) := by
  have h0 := whitneyPair1D_sep h.1; have h1 := whitneyPair1D_sep h.2.1
  have h2 := whitneyPair1D_sep h.2.2
  refine ⟨fun ξ hξ η hη ↦ ⟨h0.1 _ hξ.1 _ hη.1, h1.1 _ hξ.2.1 _ hη.2.1, h2.1 _ hξ.2.2 _ hη.2.2⟩,
    h0.2.imp (fun hs _ hξ _ hη ↦ hs _ hξ.1 _ hη.1) (fun hs _ hξ _ hη ↦ hs _ hξ.1 _ hη.1),
    h1.2.imp (fun hs _ hξ _ hη ↦ hs _ hξ.2.1 _ hη.2.1) (fun hs _ hξ _ hη ↦ hs _ hξ.2.1 _ hη.2.1),
    h2.2.imp (fun hs _ hξ _ hη ↦ hs _ hξ.2.2 _ hη.2.2) (fun hs _ hξ _ hη ↦ hs _ hξ.2.2 _ hη.2.2)⟩

/-- Every pair of points `(ξ, η) ∈ [0, 1)³ × [0, 1)³` with `ξ i ≠ η i` for all `i : Fin 3`
belongs to a unique 3D Whitney pair of dyadic boxes. -/
theorem whitneyPair3D_unique_partition {ξ η : EuclideanSpace ℝ (Fin 3)}
    (hξ : ξ ∈ unitCubeIco) (hη : η ∈ unitCubeIco) (hneq : ∀ i : Fin 3, ξ i ≠ η i) :
    ∃! q : Σ t : ℕ × ℕ × ℕ,
        (Fin (2 ^ t.1) × Fin (2 ^ t.2.1) × Fin (2 ^ t.2.2)) ×
          (Fin (2 ^ t.1) × Fin (2 ^ t.2.1) × Fin (2 ^ t.2.2)),
      WhitneyPair3D q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2 ∧
        ξ ∈ dyadicBox q.1.1 q.1.2.1 q.1.2.2 q.2.1.1 q.2.1.2.1 q.2.1.2.2 ∧
        η ∈ dyadicBox q.1.1 q.1.2.1 q.1.2.2 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  obtain ⟨⟨j, m₁, n₁⟩, ⟨hw0, hξ0, hη0⟩, u0⟩ := whitneyPair1D_unique_partition (hξ 0) (hη 0) (hneq 0)
  obtain ⟨⟨k, m₂, n₂⟩, ⟨hw1, hξ1, hη1⟩, u1⟩ := whitneyPair1D_unique_partition (hξ 1) (hη 1) (hneq 1)
  obtain ⟨⟨ℓ, m₃, n₃⟩, ⟨hw2, hξ2, hη2⟩, u2⟩ := whitneyPair1D_unique_partition (hξ 2) (hη 2) (hneq 2)
  refine ⟨⟨(j, k, ℓ), ((⟨m₁, hw0.1⟩, ⟨m₂, hw1.1⟩, ⟨m₃, hw2.1⟩),
    (⟨n₁, hw0.2.1⟩, ⟨n₂, hw1.2.1⟩, ⟨n₃, hw2.2.1⟩))⟩, ⟨⟨hw0, hw1, hw2⟩, ⟨hξ0, hξ1, hξ2⟩,
      ⟨hη0, hη1, hη2⟩⟩, ?_⟩
  rintro ⟨⟨j', k', ℓ'⟩, ⟨⟨m₁', m₂', m₃'⟩, ⟨n₁', n₂', n₃'⟩⟩⟩ ⟨⟨hw0', hw1', hw2'⟩, hξ', hη'⟩
  obtain ⟨rfl, h0'⟩ := Prod.mk.inj (u0 (j', m₁'.val, n₁'.val) ⟨hw0', hξ'.1, hη'.1⟩)
  obtain ⟨rfl, h1'⟩ := Prod.mk.inj (u1 (k', m₂'.val, n₂'.val) ⟨hw1', hξ'.2.1, hη'.2.1⟩)
  obtain ⟨rfl, h2'⟩ := Prod.mk.inj (u2 (ℓ', m₃'.val, n₃'.val) ⟨hw2', hξ'.2.2, hη'.2.2⟩)
  obtain ⟨hm1, hn1⟩ := Prod.mk.inj h0'; obtain ⟨hm2, hn2⟩ := Prod.mk.inj h1'
  obtain ⟨hm3, hn3⟩ := Prod.mk.inj h2'
  congr 1; ext <;> simp [hm1, hm2, hm3, hn1, hn2, hn3]

private lemma ne_coords_of_mem_whitneyPair3D {j k ℓ : ℕ}
    {m n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)} (hp : WhitneyPair3D j k ℓ m n)
    {ξ η : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ dyadicBox j k ℓ m.1 m.2.1 m.2.2)
    (hη : η ∈ dyadicBox j k ℓ n.1 n.2.1 n.2.2) : ∀ i : Fin 3, ξ i ≠ η i := by
  have hsep := (whitneyPair3D_sep hp).1 ξ hξ η hη; intro i heq; fin_cases i
  · have := hsep.1.1; have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
    have h0 : ξ 0 = η 0 := heq; rw [h0, sub_self, abs_zero] at this; linarith
  · have := hsep.2.1.1; have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    have h1 : ξ 1 = η 1 := heq; rw [h1, sub_self, abs_zero] at this; linarith
  · have := hsep.2.2.1; have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ ℓ := by positivity
    have h2 : ξ 2 = η 2 := heq; rw [h2, sub_self, abs_zero] at this; linarith

/-- Pairwise disjointness across distinct scale triples `(j, k, ℓ)` of the union of 3D Whitney
box pairs. -/
theorem pairwiseDisjoint_whitneyLevelBox :
    Pairwise fun t₁ t₂ : ℕ × ℕ × ℕ ↦ Disjoint
      (⋃ p ∈ whitneyPairs3D t₁.1 t₁.2.1 t₁.2.2,
        dyadicBox t₁.1 t₁.2.1 t₁.2.2 p.1.1 p.1.2.1 p.1.2.2 ×ˢ
          dyadicBox t₁.1 t₁.2.1 t₁.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (⋃ p ∈ whitneyPairs3D t₂.1 t₂.2.1 t₂.2.2,
        dyadicBox t₂.1 t₂.2.1 t₂.2.2 p.1.1 p.1.2.1 p.1.2.2 ×ˢ
          dyadicBox t₂.1 t₂.2.1 t₂.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
  intro t₁ t₂ hne; rw [Set.disjoint_left]; rintro ⟨ξ, η⟩ h1 h2
  simp only [Set.mem_iUnion, Set.mem_prod, mem_whitneyPairs3D, exists_prop] at h1 h2
  rcases h1 with ⟨p₁, hp₁, hξ₁, hη₁⟩; rcases h2 with ⟨p₂, hp₂, hξ₂, hη₂⟩
  obtain ⟨q, -, huniq⟩ := whitneyPair3D_unique_partition
    (dyadicBox_subset_unitCubeIco p₁.1.1.isLt p₁.1.2.1.isLt p₁.1.2.2.isLt hξ₁)
    (dyadicBox_subset_unitCubeIco p₁.2.1.isLt p₁.2.2.1.isLt p₁.2.2.2.isLt hη₁)
    (ne_coords_of_mem_whitneyPair3D hp₁ hξ₁ hη₁)
  exact hne ((congrArg Sigma.fst (huniq ⟨t₁, p₁⟩ ⟨hp₁, hξ₁, hη₁⟩)).trans
    (congrArg Sigma.fst (huniq ⟨t₂, p₂⟩ ⟨hp₂, hξ₂, hη₂⟩)).symm)

/-- For a fixed scale `(j, k, ℓ)`, distinct pairs in `whitneyPairs3D j k ℓ` give disjoint
product boxes. -/
theorem pairwiseDisjoint_whitneyPairs3D (j k ℓ : ℕ) :
    Set.Pairwise (whitneyPairs3D j k ℓ : Set ((Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) ×
        (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)))) fun p₁ p₂ ↦ Disjoint
      (dyadicBox j k ℓ p₁.1.1 p₁.1.2.1 p₁.1.2.2 ×ˢ dyadicBox j k ℓ p₁.2.1 p₁.2.2.1 p₁.2.2.2)
      (dyadicBox j k ℓ p₂.1.1 p₂.1.2.1 p₂.1.2.2 ×ˢ dyadicBox j k ℓ p₂.2.1 p₂.2.2.1 p₂.2.2.2) := by
  intro p₁ _ p₂ _ hne; rw [Set.disjoint_left]; rintro ⟨ξ, η⟩ hξ hη
  by_cases h1 : (p₁.1.1.val, p₁.1.2.1.val, p₁.1.2.2.val) ≠ (p₂.1.1.val, p₂.1.2.1.val, p₂.1.2.2.val)
  · exact Set.disjoint_left.1 (disjoint_dyadicBox h1) hξ.1 hη.1
  · refine Set.disjoint_left.1 (disjoint_dyadicBox fun h2 ↦ hne ?_) hξ.2 hη.2
    simp only [ne_eq, not_not, Prod.mk.injEq] at h1 h2
    rcases p₁ with ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩; rcases p₂ with ⟨⟨a1', a2', a3'⟩, ⟨b1', b2', b3'⟩⟩
    simp only [Prod.mk.injEq, Fin.ext_iff] at h1 h2 ⊢
    exact ⟨⟨h1.1, h1.2.1, h1.2.2⟩, ⟨h2.1, h2.2.1, h2.2.2⟩⟩

/-- The 3D Whitney partition identity on `[0, 1)³ × [0, 1)³` away from the three coordinate
diagonals. -/
theorem whitneyPair3D_partition_eq :
    (unitCubeIco ×ˢ unitCubeIco) \
        (⋃ i : Fin 3, {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | z.1 i = z.2 i}) =
      ⋃ t : ℕ × ℕ × ℕ, ⋃ p ∈ whitneyPairs3D t.1 t.2.1 t.2.2,
        dyadicBox t.1 t.2.1 t.2.2 p.1.1 p.1.2.1 p.1.2.2 ×ˢ
          dyadicBox t.1 t.2.1 t.2.2 p.2.1 p.2.2.1 p.2.2.2 := by
  ext ⟨ξ, η⟩
  simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists,
    mem_whitneyPairs3D, exists_prop]
  constructor
  · rintro ⟨⟨hξ, hη⟩, hneq⟩
    obtain ⟨⟨t, p⟩, ⟨hp, hξp, hηp⟩, -⟩ := whitneyPair3D_unique_partition hξ hη hneq
    exact ⟨t, p, hp, hξp, hηp⟩
  · rintro ⟨t, p, hp, hξp, hηp⟩
    exact ⟨⟨dyadicBox_subset_unitCubeIco p.1.1.isLt p.1.2.1.isLt p.1.2.2.isLt hξp,
      dyadicBox_subset_unitCubeIco p.2.1.isLt p.2.2.1.isLt p.2.2.2.isLt hηp⟩,
      ne_coords_of_mem_whitneyPair3D hp hξp hηp⟩

/-- The complement in `[0, 1]³ × [0, 1]³` of the 3D Whitney domain has measure zero. -/
theorem volume_unitCube_prod_sdiff_whitneyDomain :
    volume ((unitCube ×ˢ unitCube) \ ((unitCubeIco ×ˢ unitCubeIco) \ ⋃ i : Fin 3,
      {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | z.1 i = z.2 i})) = 0 := by
  let D : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
    ⋃ i : Fin 3, {z | z.1 i = z.2 i}
  have hD : volume D = 0 := by
    refine measure_iUnion_null fun i ↦ ?_
    have hm : MeasurableSet
        {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | z.1 i = z.2 i} :=
      measurableSet_eq_fun ((EuclideanSpace.proj i).continuous.measurable.comp measurable_fst)
        ((EuclideanSpace.proj i).continuous.measurable.comp measurable_snd)
    rw [Measure.volume_eq_prod, Measure.prod_apply hm]
    refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hm).aemeasurable).2
      (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; let I : Fin 3 → Set ℝ := Function.update (fun _ ↦ Set.univ) i {ξ i}
    have hset : Prod.mk ξ ⁻¹'
        {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | z.1 i = z.2 i} =
        (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) ⁻¹' Set.univ.pi I := by
      ext η; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
      refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
      · by_cases hj : j = i
        · subst hj; simp [I, h.symm]
        · simp [I, hj]
      · have hi := h i; dsimp [I] at hi; rw [Function.update_self] at hi; exact hi.symm
    have hI : ∀ j, MeasurableSet (I j) := fun j ↦ by
      by_cases hj : j = i <;> [subst hj; simp [I, hj]]; simp [I]
    rw [hset, volume_preimage_ofLp_pi I hI]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [I])
  have hsub : (unitCube ×ˢ unitCube) \ ((unitCubeIco ×ˢ unitCubeIco) \ D) ⊆
      ((unitCube \ unitCubeIco) ×ˢ unitCube) ∪ (unitCube ×ˢ (unitCube \ unitCubeIco)) ∪ D := by
    rintro ⟨ξ, η⟩ ⟨⟨hξ, hη⟩, hnot⟩
    by_cases hDmem : (ξ, η) ∈ D
    · exact Or.inr hDmem
    by_cases hξ' : ξ ∈ unitCubeIco
    · by_cases hη' : η ∈ unitCubeIco
      · exact (hnot ⟨⟨hξ', hη'⟩, hDmem⟩).elim
      · exact Or.inl (Or.inr ⟨hξ, ⟨hη, hη'⟩⟩)
    · exact Or.inl (Or.inl ⟨⟨hξ, hξ'⟩, hη⟩)
  refine measure_mono_null hsub (measure_union_null (measure_union_null ?_ ?_) hD) <;>
    simp [Measure.volume_eq_prod, Measure.prod_prod, volume_unitCube_sdiff_unitCubeIco]

/-- For fixed `(j, k, ℓ)` and any `u : EuclideanSpace ℝ (Fin 3)`, at most `64` 3D Whitney pairs
have sumset containing `u`. -/
theorem whitneyPair3D_sumset_overlap (j k ℓ : ℕ) (u : EuclideanSpace ℝ (Fin 3)) :
    {p : (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) ×
        (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) |
      WhitneyPair3D j k ℓ p.1 p.2 ∧
        u ∈ dyadicBox j k ℓ p.1.1 p.1.2.1 p.1.2.2 +
          dyadicBox j k ℓ p.2.1 p.2.2.1 p.2.2.2}.ncard ≤ 64 := by
  let S₀ : Set (Fin (2 ^ j) × Fin (2 ^ j)) :=
    {q | WhitneyPair1D j q.1 q.2 ∧ u 0 ∈ dyadicIco j q.1 + dyadicIco j q.2}
  let S₁ : Set (Fin (2 ^ k) × Fin (2 ^ k)) :=
    {q | WhitneyPair1D k q.1 q.2 ∧ u 1 ∈ dyadicIco k q.1 + dyadicIco k q.2}
  let S₂ : Set (Fin (2 ^ ℓ) × Fin (2 ^ ℓ)) :=
    {q | WhitneyPair1D ℓ q.1 q.2 ∧ u 2 ∈ dyadicIco ℓ q.1 + dyadicIco ℓ q.2}
  let f : ((Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) × (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ))) →
      (Fin (2 ^ j) × Fin (2 ^ j)) × (Fin (2 ^ k) × Fin (2 ^ k)) × (Fin (2 ^ ℓ) × Fin (2 ^ ℓ)) :=
    fun p ↦ ((p.1.1, p.2.1), (p.1.2.1, p.2.2.1), (p.1.2.2, p.2.2.2))
  have hinj : Function.Injective f := by
    rintro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ ⟨⟨a1', a2', a3'⟩, ⟨b1', b2', b3'⟩⟩ h
    simp only [f, Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
  let S := {p : (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) ×
      (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) |
    WhitneyPair3D j k ℓ p.1 p.2 ∧
      u ∈ dyadicBox j k ℓ p.1.1 p.1.2.1 p.1.2.2 + dyadicBox j k ℓ p.2.1 p.2.2.1 p.2.2.2}
  have himage : f '' S ⊆ S₀ ×ˢ (S₁ ×ˢ S₂) := by
    rintro _ ⟨p, hp, rfl⟩; have hadd := mem_dyadicBox_add hp.2
    exact ⟨⟨hp.1.1, hadd.1⟩, ⟨⟨hp.1.2.1, hadd.2.1⟩, ⟨hp.1.2.2, hadd.2.2⟩⟩⟩
  calc S.ncard = (f '' S).ncard := hinj.injOn.ncard_image.symm
    _ ≤ (S₀ ×ˢ (S₁ ×ˢ S₂)).ncard := Set.ncard_le_ncard himage (Set.toFinite _)
    _ = S₀.ncard * (S₁.ncard * S₂.ncard) := by simp [Set.ncard_prod]
    _ ≤ 4 * (4 * 4) := by gcongr; exacts [whitneyPair1D_sumset_overlap j (u 0),
        whitneyPair1D_sumset_overlap k (u 1), whitneyPair1D_sumset_overlap ℓ (u 2)]
    _ = 64 := by norm_num

/-- Finset version of `whitneyPair3D_sumset_overlap`. -/
theorem card_le_sixtyFour_of_mem_dyadicBox_add {j k ℓ : ℕ} {u : EuclideanSpace ℝ (Fin 3)}
    {S : Finset ((Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) ×
      (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)))}
    (hS : ∀ p ∈ S, WhitneyPair3D j k ℓ p.1 p.2 ∧
      u ∈ dyadicBox j k ℓ p.1.1 p.1.2.1 p.1.2.2 + dyadicBox j k ℓ p.2.1 p.2.2.1 p.2.2.2) :
    S.card ≤ 64 := by
  rw [← Set.ncard_coe_finset S]
  exact (Set.ncard_le_ncard (fun p hp ↦ hS p hp) (Set.toFinite _)).trans
    (whitneyPair3D_sumset_overlap j k ℓ u)

/-- For fixed `(j, k, ℓ)` and `m`, at most `64` indices `n` form a 3D Whitney pair with `m`. -/
theorem whitneyPair3D_fiber_card (j k ℓ : ℕ) (m : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) :
    (Finset.univ.filter fun n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ) ↦
      WhitneyPair3D j k ℓ m n).card ≤ 64 := by
  let S := Finset.univ.filter fun n : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ) ↦
    WhitneyPair3D j k ℓ m n
  let F₀ := Finset.univ.filter fun n : Fin (2 ^ j) ↦ WhitneyPair1D j m.1 n
  let F₁ := Finset.univ.filter fun n : Fin (2 ^ k) ↦ WhitneyPair1D k m.2.1 n
  let F₂ := Finset.univ.filter fun n : Fin (2 ^ ℓ) ↦ WhitneyPair1D ℓ m.2.2 n
  have hsub : S ⊆ F₀ ×ˢ (F₁ ×ˢ F₂) := fun n hn ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, F₀, F₁, F₂]
      at hn ⊢; exact ⟨hn.1, hn.2.1, hn.2.2⟩
  calc S.card ≤ (F₀ ×ˢ (F₁ ×ˢ F₂)).card := Finset.card_le_card hsub
    _ = F₀.card * (F₁.card * F₂.card) := by simp [Finset.card_product]
    _ ≤ 4 * (4 * 4) := by gcongr; exacts [whitneyPair1D_fiber_card j m.1,
        whitneyPair1D_fiber_card k m.2.1, whitneyPair1D_fiber_card ℓ m.2.2]
    _ = 64 := by norm_num

/-! ### Extension operator, 3D Plancherel sumset orthogonality, and Whitney decomposition -/

/-- The Fourier extension operator associated to a surface parameterization
`ξ ↦ (ξ, ψ ξ)` over a domain `K ⊆ EuclideanSpace ℝ (Fin 3)`, evaluated at
`x : EuclideanSpace ℝ (Fin 5)`. -/
def phaseExtOp (ψ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ) (K : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 5)) : ℂ :=
  ∫ ξ in K, Complex.exp (Complex.I * (x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2 +
    x 3 * (ψ ξ).1 + x 4 * (ψ ξ).2 : ℝ)) * f ξ

theorem phaseExtOp_def (ψ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    phaseExtOp ψ K f x = ∫ ξ in K, Complex.exp (Complex.I * (x 0 * ξ 0 + x 1 * ξ 1 +
      x 2 * ξ 2 + x 3 * (ψ ξ).1 + x 4 * (ψ ξ).2 : ℝ)) * f ξ := rfl

/-- Express `phaseExtOp` in terms of the 5D Euclidean inner product. -/
theorem phaseExtOp_eq_integral_exp_inner (ψ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    phaseExtOp ψ K f x = ∫ ξ in K,
      Complex.exp (Complex.I * ⟪x, WithLp.toLp 2 ![ξ 0, ξ 1, ξ 2, (ψ ξ).1, (ψ ξ).2]⟫) * f ξ := by
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only; congr 3
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_five]
  simp [mul_comm, add_assoc]

/-- `phaseExtOp ψ K f` equals `phaseExtOp ψ K' f` whenever `Function.support f ⊆ K ⊆ K'`. -/
theorem phaseExtOp_eq_of_support_subset {ψ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ}
    {K K' : Set (EuclideanSpace ℝ (Fin 3))} {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hKK' : K ⊆ K') (hsupp : Function.support f ⊆ K) (x : EuclideanSpace ℝ (Fin 5)) :
    phaseExtOp ψ K' f x = phaseExtOp ψ K f x := by
  have h0 {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : K ⊆ S) :
      phaseExtOp ψ S f x = ∫ ξ, Complex.exp (Complex.I * (x 0 * ξ 0 + x 1 * ξ 1 +
        x 2 * ξ 2 + x 3 * (ψ ξ).1 + x 4 * (ψ ξ).2 : ℝ)) * f ξ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
      simp [Function.notMem_support.1 fun h ↦ hξ (hS (hsupp h))]
  rw [h0 hKK', h0 Set.Subset.rfl]

/-- `phaseExtOp ψ K f` is strongly measurable on `EuclideanSpace ℝ (Fin 5)` whenever `ψ` is
a.e. measurable and `f` is a.e. strongly measurable on `K`. -/
theorem stronglyMeasurable_phaseExtOp {ψ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ}
    (hψ : AEMeasurable ψ volume) {K : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : AEStronglyMeasurable f (volume.restrict K)) :
    StronglyMeasurable (phaseExtOp ψ K f) := by
  let ψ' := hψ.mk ψ; let f' := hf.mk f
  have heq : phaseExtOp ψ K f = fun x ↦ ∫ ξ in K, Complex.exp (Complex.I * (x 0 * ξ 0 + x 1 * ξ 1 +
      x 2 * ξ 2 + x 3 * (ψ' ξ).1 + x 4 * (ψ' ξ).2 : ℝ)) * f' ξ := by
    ext x; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hψ.ae_eq_mk, hf.ae_eq_mk] with ξ h1 h2; rw [h1, h2]
  rw [heq]; have hψ'm : Measurable ψ' := hψ.measurable_mk
  have h5 (i : Fin 5) : Measurable
      (fun p : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 3) ↦ p.1 i) :=
    (EuclideanSpace.proj i).continuous.measurable.comp measurable_fst
  have h3 (j : Fin 3) : Measurable
      (fun p : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 3) ↦ p.2 j) :=
    (EuclideanSpace.proj j).continuous.measurable.comp measurable_snd
  have harg : Measurable (fun p : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 3) ↦
      p.1 0 * p.2 0 + p.1 1 * p.2 1 + p.1 2 * p.2 2 + p.1 3 * (ψ' p.2).1 + p.1 4 * (ψ' p.2).2) :=
    ((((h5 0).mul (h3 0)).add ((h5 1).mul (h3 1))).add ((h5 2).mul (h3 2))).add
      ((h5 3).mul (measurable_fst.comp (hψ'm.comp measurable_snd))) |>.add
      ((h5 4).mul (measurable_snd.comp (hψ'm.comp measurable_snd)))
  exact ((Complex.continuous_exp.measurable.comp (measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp harg))).stronglyMeasurable.mul
    (hf.stronglyMeasurable_mk.comp_measurable measurable_snd)).integral_prod_right'

private lemma measurePreserving_finAddEquivProd_32_symm :
    MeasurePreserving
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)).symm volume volume := by
  have heq : ⇑(EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)).symm =
      ⇑(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finSumFinEquiv (m := 3) (n := 2)).symm).symm ∘
      ⇑(PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 3 ⊕ Fin 2 ↦ ℝ)).symm ∘ WithLp.toLp 2 := rfl
  rw [heq]
  exact (LinearIsometryEquiv.measurePreserving _).comp
    ((LinearIsometryEquiv.measurePreserving _).comp
      (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2))))

private lemma finAddEquivProd_32_symm_coords
    (y : EuclideanSpace ℝ (Fin 3)) (t : EuclideanSpace ℝ (Fin 2)) :
    let x := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)).symm (y, t)
    x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 ∧ x 3 = t 0 ∧ x 4 = t 1 := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [EuclideanSpace.finAddEquivProd, LinearIsometryEquiv.piLpCongrLeft_symm,
      Equiv.piCongrLeft'_apply, finSumFinEquiv] <;> rfl

private lemma eLpNorm_two_sq_eq_lintegral {α E : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [TopologicalSpace E] [ENorm E] {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using
    eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf

private lemma eLpNorm_fin5_sq_eq_lintegral_fin2 (F : EuclideanSpace ℝ (Fin 5) → ℂ)
    (hF : AEStronglyMeasurable F volume) :
    eLpNorm F 2 volume ^ 2 = ∫⁻ t : EuclideanSpace ℝ (Fin 2),
      eLpNorm (fun y : EuclideanSpace ℝ (Fin 3) ↦
        F ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)).symm (y, t)))
        2 volume ^ 2 ∂volume := by
  let e := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)
  have hmp := measurePreserving_finAddEquivProd_32_symm
  have hswap : MeasurePreserving Prod.swap
      (volume.prod volume : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)))
      (volume.prod volume) := Measure.measurePreserving_swap
  have heq : eLpNorm F 2 volume = eLpNorm (fun p : EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 3) ↦ F (e.symm (p.2, p.1))) 2 (volume.prod volume) := by
    rw [← eLpNorm_comp_measurePreserving hF hmp, ← Measure.volume_eq_prod]
    exact (eLpNorm_comp_measurePreserving (hF.comp_measurePreserving hmp) hswap).symm
  have hmeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 3) ↦ F (e.symm (p.2, p.1))) (volume.prod volume) :=
    (hF.comp_measurePreserving hmp).comp_measurePreserving hswap
  rw [heq, TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hmeas]
  exact eLpNorm_two_sq_eq_lintegral hmeas.eLpNorm_prod_right

private lemma modSlice_memLp_and_integrable {ψ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ}
    (hψ : AEMeasurable ψ volume) {u : EuclideanSpace ℝ (Fin 3) → ℂ} (hu : MemLp u 2 volume)
    (hsupp : Function.support u ⊆ unitCube) (t : EuclideanSpace ℝ (Fin 2)) :
    let F : EuclideanSpace ℝ (Fin 3) → ℂ := fun ξ ↦
      Complex.exp (Complex.I * (t 0 * (ψ ξ).1 + t 1 * (ψ ξ).2 : ℝ)) * u ξ
    MemLp F 2 volume ∧ Integrable F volume := by
  intro F
  have hph : AEMeasurable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (Complex.I * (t 0 * (ψ ξ).1 + t 1 * (ψ ξ).2 : ℝ))) volume :=
    Complex.continuous_exp.measurable.comp_aemeasurable (AEMeasurable.const_mul
      (Complex.continuous_ofReal.measurable.comp_aemeasurable (((measurable_fst.comp_aemeasurable
        hψ).const_mul (t 0)).add ((measurable_snd.comp_aemeasurable hψ).const_mul (t 1)))) _)
  have hFm : AEStronglyMeasurable F volume := hph.aestronglyMeasurable.mul hu.aestronglyMeasurable
  have hMem : MemLp F 2 volume := by
    rw [memLp_iff, eLpNorm_congr_norm_ae hFm hu.aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ by rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul])]
    exact hu.eLpNorm_lt_top
  have : IsFiniteMeasure (volume.restrict unitCube) :=
    isFiniteMeasure_restrict.2 (by simp [volume_unitCube])
  exact ⟨hMem, (integrableOn_iff_integrable_of_support_subset fun ξ hξ ↦
    hsupp fun hu0 ↦ hξ (by simp [F, hu0])).1 ((hMem.restrict unitCube).integrable one_le_two)⟩

private lemma conv_memLp_and_integrable {F G : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hFm : MemLp F 2 volume) (hFi : Integrable F volume) (hGm : MemLp G 2 volume)
    (hGi : Integrable G volume) {A B : Set (EuclideanSpace ℝ (Fin 3))} (hA : A ⊆ unitCube)
    (hB : B ⊆ unitCube) (hFs : Function.support F ⊆ A) (hGs : Function.support G ⊆ B) :
    Integrable (F ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G) volume ∧
      MemLp (F ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G) 2 volume ∧
      Function.support (F ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G) ⊆ A + B := by
  set H := F ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G
  have hInt : Integrable H volume := hFi.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hGi
  have hSupp : Function.support H ⊆ A + B :=
    (support_convolution_subset (ContinuousLinearMap.mul ℂ ℂ)).trans (Set.add_subset_add hFs hGs)
  let box2 : Set (EuclideanSpace ℝ (Fin 3)) := {u | ∀ i, u i ∈ Set.Icc (0 : ℝ) 2}
  have hbox2_meas : MeasurableSet box2 := measurableSet_coord_box _ fun _ ↦ measurableSet_Icc
  have hbox2_vol : volume box2 = ENNReal.ofReal 8 := by
    have h : box2 = (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) ⁻¹'
        Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 2 := by
      ext ξ; simp only [box2, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc]
    rw [h, volume_preimage_ofLp_pi _ (fun _ ↦ measurableSet_Icc)]; simp [Real.volume_Icc]; norm_num
  have hSupp2 : Function.support H ⊆ box2 := fun u hu i ↦ by
    rcases Set.mem_add.1 (hSupp hu) with ⟨a, ha, b, hb, hab⟩
    have ha' := hA ha i; have hb' := hB hb i
    rw [← hab]; simp only [PiLp.add_apply, Set.mem_Icc] at ha' hb' ⊢
    exact ⟨by linarith, by linarith⟩
  have hL : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg z)) fun w ↦
        (norm_mul_le z w).trans_eq (by ring)
  have hC_bound (ξ) : ‖H ξ‖ₑ ≤ eLpNorm F 2 volume * eLpNorm G 2 volume := by
    refine (eNorm_convolution_le (p := 2) (q := 2) (ContinuousLinearMap.mul ℂ ℂ)
      hFm.aestronglyMeasurable hGm.aestronglyMeasurable ξ).trans ?_
    calc ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm F 2 volume * eLpNorm G 2 volume
        ≤ 1 * eLpNorm F 2 volume * eLpNorm G 2 volume := by gcongr
      _ = eLpNorm F 2 volume * eLpNorm G 2 volume := by rw [one_mul]
  have hMem : MemLp H 2 volume := by
    rw [memLp_iff]; set C := eLpNorm F 2 volume * eLpNorm G 2 volume
    have hle : eLpNorm H 2 volume ≤ eLpNorm (box2.indicator fun _ ↦ C) 2 volume :=
      eLpNorm_mono_eNorm hInt.aestronglyMeasurable fun ξ ↦ by
        by_cases hξ : ξ ∈ box2
        · simpa [Set.indicator_of_mem hξ] using hC_bound ξ
        · simp [Function.notMem_support.1 fun h ↦ hξ (hSupp2 h)]
    refine hle.trans_lt ?_
    rw [eLpNorm_indicator_const hbox2_meas.nullMeasurableSet two_ne_zero ENNReal.coe_ne_top]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hFm.eLpNorm_lt_top hGm.eLpNorm_lt_top)
      (by simpa [hbox2_vol] using
        ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.ofReal_ne_top (r := 8)))
  exact ⟨hInt, hMem, hSupp⟩

private lemma phaseExtOp_eq_fourier_slice {ψ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → ℂ} (hsupp : Function.support u ⊆ unitCube)
    (y : EuclideanSpace ℝ (Fin 3)) (t : EuclideanSpace ℝ (Fin 2)) :
    let F : EuclideanSpace ℝ (Fin 3) → ℂ := fun ξ ↦
      Complex.exp (Complex.I * (t 0 * (ψ ξ).1 + t 1 * (ψ ξ).2 : ℝ)) * u ξ
    phaseExtOp ψ unitCube u
        ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)).symm (y, t)) =
      𝓕 F (-((2 * Real.pi)⁻¹ • y)) := by
  intro F; obtain ⟨hx0, hx1, hx2, hx3, hx4⟩ := finAddEquivProd_32_symm_coords y t
  rw [phaseExtOp_def, Real.fourier_eq]
  have heq : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ Complex.exp (Complex.I *
      ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)).symm (y, t) 0 * ξ 0 +
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)).symm (y, t) 1 * ξ 1 +
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)).symm (y, t) 2 * ξ 2 +
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)).symm (y, t) 3 * (ψ ξ).1 +
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)).symm (y, t) 4 * (ψ ξ).2 : ℝ)) *
      u ξ) = fun ξ ↦ 𝐞 (-⟪ξ, -((2 * Real.pi)⁻¹ • y)⟫) • F ξ := by
    ext ξ; rw [hx0, hx1, hx2, hx3, hx4, inner_neg_right, neg_neg, Circle.smul_def, smul_eq_mul,
      ← TauCeti.exp_inner_mul_I_eq_fourierChar]
    have hinner : y 0 * ξ 0 + y 1 * ξ 1 + y 2 * ξ 2 = ⟪ξ, y⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp [add_assoc]
    have harg : Complex.I * ((y 0 * ξ 0 + y 1 * ξ 1 + y 2 * ξ 2 + t 0 * (ψ ξ).1 +
        t 1 * (ψ ξ).2 : ℝ) : ℂ) =
        ⟪ξ, y⟫ * Complex.I + Complex.I * ((t 0 * (ψ ξ).1 + t 1 * (ψ ξ).2 : ℝ) : ℂ) := by
      rw [← hinner]; push_cast; ring
    rw [harg, Complex.exp_add, mul_assoc]
  rw [heq]; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ ?_
  simp [F, Function.notMem_support.1 fun h ↦ hξ (hsupp h)]

private lemma fourier_finset_sum {ι : Type*} (s : Finset ι)
    {H : ι → EuclideanSpace ℝ (Fin 3) → ℂ} (hH : ∀ p ∈ s, Integrable (H p) volume)
    (z : EuclideanSpace ℝ (Fin 3)) : ∑ p ∈ s, 𝓕 (H p) z = 𝓕 (∑ p ∈ s, H p) z := by
  simp only [Real.fourier_eq]
  rw [← integral_finsetSum s fun p hp ↦ (Real.fourierIntegral_convergent_iff z).2 (hH p hp)]
  exact integral_congr_ae (ae_of_all _ fun v ↦ by simp [Finset.sum_apply, Finset.smul_sum])

private def fourierScale3 : ℝ≥0∞ :=
  ENNReal.ofReal (|(-(2 * Real.pi) : ℝ)| ^
    ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / (2 : ℝ≥0∞).toReal)) ^ 2

private lemma eLpNorm_fourier_invTwoPi_sq (K : EuclideanSpace ℝ (Fin 3) → ℂ)
    (hKi : Integrable K volume) (hKm : MemLp K 2 volume) :
    eLpNorm (fun y : EuclideanSpace ℝ (Fin 3) ↦ 𝓕 K (-((2 * Real.pi)⁻¹ • y))) 2 volume ^ 2 =
      fourierScale3 * eLpNorm K 2 volume ^ 2 := by
  have hr : (-(2 * Real.pi) : ℝ) ≠ 0 := neg_ne_zero.2 (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ 𝓕 K (-((2 * Real.pi)⁻¹ • y))) =
      fun y ↦ 𝓕 K ((-(2 * Real.pi))⁻¹ • y) from funext fun y ↦ by rw [inv_neg, neg_smul],
    Measure.eLpNorm_comp_inv_smul volume (𝓕 K) hr 2, mul_pow, hKi.eLpNorm_fourier_two_eq hKm,
    fourierScale3]

private lemma eLpNorm_sum_overlap_le {ι : Type*} (S : Finset ι)
    (H : ι → EuclideanSpace ℝ (Fin 3) → ℂ) (hHm : ∀ p ∈ S, MemLp (H p) 2 volume)
    (B : ι → Set (EuclideanSpace ℝ (Fin 3))) (hsupp : ∀ p ∈ S, Function.support (H p) ⊆ B p)
    (N : ℕ) (hN : ∀ ξ, {p ∈ (S : Set ι) | ξ ∈ B p}.ncard ≤ N) :
    eLpNorm (∑ p ∈ S, H p) 2 volume ^ 2 ≤ (N : ℝ≥0∞) * ∑ p ∈ S, eLpNorm (H p) 2 volume ^ 2 := by
  classical
  have hsum_m : MemLp (∑ p ∈ S, H p) 2 volume := by
    rw [show (∑ p ∈ S, H p) = fun ξ ↦ ∑ p ∈ S, H p ξ from funext fun ξ ↦ Finset.sum_apply ξ S H]
    exact memLp_finsetSum S hHm
  have hpoint (ξ : EuclideanSpace ℝ (Fin 3)) :
      ‖(∑ p ∈ S, H p) ξ‖ₑ ^ 2 ≤ (N : ℝ≥0∞) * ∑ p ∈ S, ‖H p ξ‖ₑ ^ 2 := by
    let Sξ := S.filter fun p ↦ ξ ∈ B p
    have hcard : Sξ.card ≤ N := by
      rw [← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard (fun p hp ↦ by simpa [Sξ] using hp) (Set.toFinite _)).trans (hN ξ)
    have hsum_filter : (∑ p ∈ S, H p) ξ = ∑ p ∈ Sξ, H p ξ := by
      rw [Finset.sum_apply, ← Finset.sum_filter_add_sum_filter_not S (fun p ↦ ξ ∈ B p)]
      have h0 : ∑ p ∈ S with ξ ∉ B p, H p ξ = 0 := Finset.sum_eq_zero fun p hp ↦
        Function.notMem_support.1 fun h ↦
          (Finset.mem_filter.1 hp).2 (hsupp p (Finset.mem_filter.1 hp).1 h)
      rw [h0, add_zero]
    have hreal : ‖(∑ p ∈ S, H p) ξ‖ ^ 2 ≤ (N : ℝ) * ∑ p ∈ S, ‖H p ξ‖ ^ 2 := by
      rw [hsum_filter]
      calc ‖∑ p ∈ Sξ, H p ξ‖ ^ 2 ≤ (∑ p ∈ Sξ, ‖H p ξ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (Sξ.card : ℝ) * ∑ p ∈ Sξ, ‖H p ξ‖ ^ 2 := sq_sum_le_card_mul_sum_sq
        _ ≤ (N : ℝ) * ∑ p ∈ Sξ, ‖H p ξ‖ ^ 2 := by gcongr
        _ ≤ (N : ℝ) * ∑ p ∈ S, ‖H p ξ‖ ^ 2 := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    have he2 : (N : ℝ≥0∞) * ∑ p ∈ S, ‖H p ξ‖ₑ ^ 2 =
        ENNReal.ofReal ((N : ℝ) * ∑ p ∈ S, ‖H p ξ‖ ^ 2) := by
      simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    rw [he2]; exact ENNReal.ofReal_le_ofReal hreal
  have hH_meas (p) (hp : p ∈ S) : AEMeasurable (fun ξ ↦ ‖H p ξ‖ₑ ^ 2) volume :=
    (hHm p hp).aestronglyMeasurable.eNorm.pow_const 2
  rw [eLpNorm_two_sq_eq_lintegral hsum_m.aestronglyMeasurable]
  calc ∫⁻ ξ, ‖(∑ p ∈ S, H p) ξ‖ₑ ^ 2 ∂volume ≤ ∫⁻ ξ, (N : ℝ≥0∞) * ∑ p ∈ S, ‖H p ξ‖ₑ ^ 2 ∂volume :=
        lintegral_mono hpoint
    _ = (N : ℝ≥0∞) * ∑ p ∈ S, ∫⁻ ξ, ‖H p ξ‖ₑ ^ 2 ∂volume := by
        rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum S hH_meas),
          lintegral_finsetSum' S hH_meas]
    _ = (N : ℝ≥0∞) * ∑ p ∈ S, eLpNorm (H p) 2 volume ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun p hp ↦
          (eLpNorm_two_sq_eq_lintegral (hHm p hp).aestronglyMeasurable).symm

private lemma eLpNorm_fourier_sum_mul_le {ι : Type*} (S : Finset ι)
    (F G : ι → EuclideanSpace ℝ (Fin 3) → ℂ)
    (hFm : ∀ p ∈ S, MemLp (F p) 2 volume) (hFi : ∀ p ∈ S, Integrable (F p) volume)
    (hGm : ∀ p ∈ S, MemLp (G p) 2 volume) (hGi : ∀ p ∈ S, Integrable (G p) volume)
    (A B : ι → Set (EuclideanSpace ℝ (Fin 3))) (hA : ∀ p ∈ S, A p ⊆ unitCube)
    (hB : ∀ p ∈ S, B p ⊆ unitCube) (hFs : ∀ p ∈ S, Function.support (F p) ⊆ A p)
    (hGs : ∀ p ∈ S, Function.support (G p) ⊆ B p) (N : ℕ)
    (hN : ∀ ξ, {p ∈ (S : Set ι) | ξ ∈ A p + B p}.ncard ≤ N) :
    eLpNorm (fun y : EuclideanSpace ℝ (Fin 3) ↦ ∑ p ∈ S,
        𝓕 (F p) (-((2 * Real.pi)⁻¹ • y)) * 𝓕 (G p) (-((2 * Real.pi)⁻¹ • y))) 2 volume ^ 2 ≤
      (N : ℝ≥0∞) * ∑ p ∈ S, eLpNorm (fun y : EuclideanSpace ℝ (Fin 3) ↦
        𝓕 (F p) (-((2 * Real.pi)⁻¹ • y)) * 𝓕 (G p) (-((2 * Real.pi)⁻¹ • y))) 2 volume ^ 2 := by
  let H (p : ι) : EuclideanSpace ℝ (Fin 3) → ℂ := F p ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G p
  have hH (p) (hp : p ∈ S) := conv_memLp_and_integrable (hFm p hp) (hFi p hp) (hGm p hp)
    (hGi p hp) (hA p hp) (hB p hp) (hFs p hp) (hGs p hp)
  have hL : (fun y : EuclideanSpace ℝ (Fin 3) ↦ ∑ p ∈ S, 𝓕 (F p) (-((2 * Real.pi)⁻¹ • y)) *
      𝓕 (G p) (-((2 * Real.pi)⁻¹ • y))) = fun y ↦ 𝓕 (∑ p ∈ S, H p) (-((2 * Real.pi)⁻¹ • y)) := by
    ext y; calc ∑ p ∈ S, 𝓕 (F p) (-((2 * Real.pi)⁻¹ • y)) * 𝓕 (G p) (-((2 * Real.pi)⁻¹ • y))
        = ∑ p ∈ S, 𝓕 (H p) (-((2 * Real.pi)⁻¹ • y)) := Finset.sum_congr rfl fun p hp ↦
          (Real.fourier_mul_convolution_eq (hFi p hp) (hGi p hp) _).symm
      _ = 𝓕 (∑ p ∈ S, H p) (-((2 * Real.pi)⁻¹ • y)) :=
          fourier_finset_sum S (fun p hp ↦ (hH p hp).1) _
  have hR (p) (hp : p ∈ S) : eLpNorm (fun y : EuclideanSpace ℝ (Fin 3) ↦
      𝓕 (F p) (-((2 * Real.pi)⁻¹ • y)) * 𝓕 (G p) (-((2 * Real.pi)⁻¹ • y))) 2 volume ^ 2 =
      fourierScale3 * eLpNorm (H p) 2 volume ^ 2 := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ _) =
        fun y ↦ 𝓕 (H p) (-((2 * Real.pi)⁻¹ • y)) from funext fun y ↦
      (Real.fourier_mul_convolution_eq (hFi p hp) (hGi p hp) _).symm]
    exact eLpNorm_fourier_invTwoPi_sq (H p) (hH p hp).1 (hH p hp).2.1
  have hHsum_m : MemLp (∑ p ∈ S, H p) 2 volume := by
    rw [show (∑ p ∈ S, H p) = fun ξ ↦ ∑ p ∈ S, H p ξ from funext fun ξ ↦ Finset.sum_apply ξ S H]
    exact memLp_finsetSum S fun p hp ↦ (hH p hp).2.1
  have hHsum_i : Integrable (∑ p ∈ S, H p) volume := by
    rw [show (∑ p ∈ S, H p) = fun ξ ↦ ∑ p ∈ S, H p ξ from funext fun ξ ↦ Finset.sum_apply ξ S H]
    exact integrable_finsetSum S fun p hp ↦ (hH p hp).1
  have hL2 := eLpNorm_sum_overlap_le S H (fun p hp ↦ (hH p hp).2.1) (fun p ↦ A p + B p)
    (fun p hp ↦ (hH p hp).2.2) N hN
  rw [hL, eLpNorm_fourier_invTwoPi_sq (∑ p ∈ S, H p) hHsum_i hHsum_m]
  calc fourierScale3 * eLpNorm (∑ p ∈ S, H p) 2 volume ^ 2
      ≤ fourierScale3 * ((N : ℝ≥0∞) * ∑ p ∈ S, eLpNorm (H p) 2 volume ^ 2) := by gcongr
    _ = (N : ℝ≥0∞) * ∑ p ∈ S, (fourierScale3 * eLpNorm (H p) 2 volume ^ 2) := by
        rw [mul_left_comm, Finset.mul_sum]
    _ = (N : ℝ≥0∞) * ∑ p ∈ S, _ := by congr 1; exact Finset.sum_congr rfl fun p hp ↦ (hR p hp).symm

private lemma eLpNorm_whitney_sumset_slice_le {j k ℓ : ℕ}
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ} (hψ : AEMeasurable ψ volume)
    {f g : (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) → EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : ∀ m, MemLp (f m) 2 volume) (hg : ∀ n, MemLp (g n) 2 volume)
    (hfsupp : ∀ m, Function.support (f m) ⊆ dyadicBox j k ℓ m.1 m.2.1 m.2.2)
    (hgsupp : ∀ n, Function.support (g n) ⊆ dyadicBox j k ℓ n.1 n.2.1 n.2.2)
    (S : Finset ((Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) ×
      (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ))))
    (hS : ∀ p ∈ S, WhitneyPair3D j k ℓ p.1 p.2) (t : EuclideanSpace ℝ (Fin 2)) :
    eLpNorm (fun y : EuclideanSpace ℝ (Fin 3) ↦ ∑ p ∈ S, phaseExtOp ψ unitCube (f p.1)
        ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)).symm (y, t)) *
        phaseExtOp ψ unitCube (g p.2)
        ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)).symm (y, t))) 2 volume ^ 2 ≤
      64 * ∑ p ∈ S, eLpNorm (fun y : EuclideanSpace ℝ (Fin 3) ↦ phaseExtOp ψ unitCube (f p.1)
        ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)).symm (y, t)) *
        phaseExtOp ψ unitCube (g p.2)
        ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)).symm (y, t)))
        2 volume ^ 2 := by
  have hbox_sub (m : Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) :
      dyadicBox j k ℓ m.1 m.2.1 m.2.2 ⊆ unitCube :=
    dyadicBox_subset_unitCube m.1.isLt m.2.1.isLt m.2.2.isLt
  let F (p : (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) ×
      (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ))) (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
    Complex.exp (Complex.I * (t 0 * (ψ ξ).1 + t 1 * (ψ ξ).2 : ℝ)) * f p.1 ξ
  let G (p : (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) ×
      (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ))) (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
    Complex.exp (Complex.I * (t 0 * (ψ ξ).1 + t 1 * (ψ ξ).2 : ℝ)) * g p.2 ξ
  have hF_prop (m) := modSlice_memLp_and_integrable hψ (hf m) ((hfsupp m).trans (hbox_sub m)) t
  have hG_prop (n) := modSlice_memLp_and_integrable hψ (hg n) ((hgsupp n).trans (hbox_sub n)) t
  have hmain := eLpNorm_fourier_sum_mul_le S F G (fun p _ ↦ (hF_prop p.1).1)
    (fun p _ ↦ (hF_prop p.1).2) (fun p _ ↦ (hG_prop p.2).1) (fun p _ ↦ (hG_prop p.2).2)
    (fun p ↦ dyadicBox j k ℓ p.1.1 p.1.2.1 p.1.2.2) (fun p ↦ dyadicBox j k ℓ p.2.1 p.2.2.1 p.2.2.2)
    (fun p _ ↦ hbox_sub p.1) (fun p _ ↦ hbox_sub p.2)
    (fun p _ ξ hξ ↦ hfsupp p.1 fun h0 ↦ hξ (by simp [F, h0]))
    (fun p _ ξ hξ ↦ hgsupp p.2 fun h0 ↦ hξ (by simp [G, h0])) 64 fun ξ ↦ by
      refine (Set.ncard_le_ncard (fun p hp ↦ ?_) (Set.toFinite _)).trans
        (whitneyPair3D_sumset_overlap j k ℓ ξ)
      exact ⟨hS p hp.1, hp.2⟩
  have hterm (p) (y : EuclideanSpace ℝ (Fin 3)) :
      phaseExtOp ψ unitCube (f p.1)
          ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)).symm (y, t)) *
        phaseExtOp ψ unitCube (g p.2)
          ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)).symm (y, t)) =
        𝓕 (F p) (-((2 * Real.pi)⁻¹ • y)) * 𝓕 (G p) (-((2 * Real.pi)⁻¹ • y)) := by
    rw [phaseExtOp_eq_fourier_slice ((hfsupp p.1).trans (hbox_sub p.1)) y t,
      phaseExtOp_eq_fourier_slice ((hgsupp p.2).trans (hbox_sub p.2)) y t]
  have hL : (fun y : EuclideanSpace ℝ (Fin 3) ↦ ∑ p ∈ S, phaseExtOp ψ unitCube (f p.1)
      ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)).symm (y, t)) *
      phaseExtOp ψ unitCube (g p.2)
      ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)).symm (y, t))) =
      fun y ↦ ∑ p ∈ S, 𝓕 (F p) (-((2 * Real.pi)⁻¹ • y)) * 𝓕 (G p) (-((2 * Real.pi)⁻¹ • y)) :=
    funext fun y ↦ Finset.sum_congr rfl fun p _ ↦ hterm p y
  have hR : (∑ p ∈ S, eLpNorm (fun y : EuclideanSpace ℝ (Fin 3) ↦ phaseExtOp ψ unitCube (f p.1)
      ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)).symm (y, t)) *
      phaseExtOp ψ unitCube (g p.2)
      ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)).symm (y, t))) 2 volume ^ 2) =
      ∑ p ∈ S, eLpNorm (fun y : EuclideanSpace ℝ (Fin 3) ↦
        𝓕 (F p) (-((2 * Real.pi)⁻¹ • y)) * 𝓕 (G p) (-((2 * Real.pi)⁻¹ • y))) 2 volume ^ 2 :=
    Finset.sum_congr rfl fun p _ ↦ by rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ _) =
      fun y ↦ 𝓕 (F p) (-((2 * Real.pi)⁻¹ • y)) * 𝓕 (G p) (-((2 * Real.pi)⁻¹ • y)) from
      funext (hterm p)]
  rw [hL, hR]; simpa only [Nat.cast_ofNat] using hmain

/-- **General 3D Plancherel Sumset Orthogonality Lemma.** For a fixed dyadic scale `(j, k, ℓ)` and
`L²` functions `f m`, `g n` supported in `dyadicBox j k ℓ m` and `dyadicBox j k ℓ n`, summing the
bilinear products `phaseExtOp ψ unitCube (f p.1) * phaseExtOp ψ unitCube (g p.2)` over any finite
set `S` of 3D Whitney pairs costs at most the overlap factor `64` in `L²(ℝ⁵)²`. -/
theorem eLpNorm_whitney_sumset_le {j k ℓ : ℕ}
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ} (hψ : AEMeasurable ψ volume)
    {f g : (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) → EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : ∀ m, MemLp (f m) 2 volume) (hg : ∀ n, MemLp (g n) 2 volume)
    (hfsupp : ∀ m, Function.support (f m) ⊆ dyadicBox j k ℓ m.1 m.2.1 m.2.2)
    (hgsupp : ∀ n, Function.support (g n) ⊆ dyadicBox j k ℓ n.1 n.2.1 n.2.2)
    (S : Finset ((Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) ×
      (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ))))
    (hS : ∀ p ∈ S, WhitneyPair3D j k ℓ p.1 p.2) :
    eLpNorm (fun x : EuclideanSpace ℝ (Fin 5) ↦
        ∑ p ∈ S, phaseExtOp ψ unitCube (f p.1) x * phaseExtOp ψ unitCube (g p.2) x) 2 volume ^ 2 ≤
      64 * ∑ p ∈ S, eLpNorm (fun x : EuclideanSpace ℝ (Fin 5) ↦
        phaseExtOp ψ unitCube (f p.1) x * phaseExtOp ψ unitCube (g p.2) x) 2 volume ^ 2 := by
  classical
  have hmeas_term (p : (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) ×
      (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ))) :
      AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 5) ↦
        phaseExtOp ψ unitCube (f p.1) x * phaseExtOp ψ unitCube (g p.2) x) volume :=
    ((stronglyMeasurable_phaseExtOp hψ (hf p.1).aestronglyMeasurable.restrict).mul
      (stronglyMeasurable_phaseExtOp hψ
        (hg p.2).aestronglyMeasurable.restrict)).aestronglyMeasurable
  let e := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 3) (m := 2)
  rw [eLpNorm_fin5_sq_eq_lintegral_fin2 _ (Finset.aestronglyMeasurable_fun_sum S fun p _ ↦
    hmeas_term p)]
  have hslice_meas (p : (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ)) ×
      (Fin (2 ^ j) × Fin (2 ^ k) × Fin (2 ^ ℓ))) :
      AEMeasurable (fun t : EuclideanSpace ℝ (Fin 2) ↦ eLpNorm (fun y : EuclideanSpace ℝ (Fin 3) ↦
        phaseExtOp ψ unitCube (f p.1) (e.symm (y, t)) *
          phaseExtOp ψ unitCube (g p.2) (e.symm (y, t))) 2 volume ^ 2) volume := by
    have hswap : MeasurePreserving Prod.swap
        (volume.prod volume : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)))
        (volume.prod volume) := Measure.measurePreserving_swap
    exact (((hmeas_term p).comp_measurePreserving
      measurePreserving_finAddEquivProd_32_symm).comp_measurePreserving
        hswap).eLpNorm_prod_right.aemeasurable.pow_const 2
  calc ∫⁻ t : EuclideanSpace ℝ (Fin 2), eLpNorm (fun y : EuclideanSpace ℝ (Fin 3) ↦
        ∑ p ∈ S, phaseExtOp ψ unitCube (f p.1) (e.symm (y, t)) *
          phaseExtOp ψ unitCube (g p.2) (e.symm (y, t))) 2 volume ^ 2 ∂volume
      ≤ ∫⁻ t : EuclideanSpace ℝ (Fin 2), 64 * ∑ p ∈ S, eLpNorm (fun y : EuclideanSpace ℝ (Fin 3) ↦
          phaseExtOp ψ unitCube (f p.1) (e.symm (y, t)) *
            phaseExtOp ψ unitCube (g p.2) (e.symm (y, t))) 2 volume ^ 2 ∂volume :=
        lintegral_mono (eLpNorm_whitney_sumset_slice_le hψ hf hg hfsupp hgsupp S hS)
    _ = 64 * ∑ p ∈ S, ∫⁻ t : EuclideanSpace ℝ (Fin 2),
          eLpNorm (fun y : EuclideanSpace ℝ (Fin 3) ↦
            phaseExtOp ψ unitCube (f p.1) (e.symm (y, t)) *
              phaseExtOp ψ unitCube (g p.2) (e.symm (y, t))) 2 volume ^ 2 ∂volume := by
        rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum S fun p _ ↦ hslice_meas p),
          lintegral_finsetSum' S fun p _ ↦ hslice_meas p]
    _ = 64 * ∑ p ∈ S, eLpNorm (fun x : EuclideanSpace ℝ (Fin 5) ↦
          phaseExtOp ψ unitCube (f p.1) x * phaseExtOp ψ unitCube (g p.2) x) 2 volume ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun p _ ↦
          (eLpNorm_fin5_sq_eq_lintegral_fin2 _ (hmeas_term p)).symm

/-- For fixed `x : EuclideanSpace ℝ (Fin 5)`, the level sums in the Whitney decomposition of
`(phaseExtOp ψ unitCube (Ω.indicator 1) x) ^ 2` have summable norms. -/
theorem summable_norm_whitneySum (ψ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 5)) :
    Summable fun t : ℕ × ℕ × ℕ ↦ ‖∑ p ∈ whitneyPairs3D t.1 t.2.1 t.2.2,
      phaseExtOp ψ unitCube ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.1.1 p.1.2.1 p.1.2.2).indicator
        (fun _ ↦ (1 : ℂ))) x * phaseExtOp ψ unitCube
        ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.2.1 p.2.2.1 p.2.2.2).indicator (fun _ ↦ (1 : ℂ))) x‖ := by
  have hsingle (t : ℕ × ℕ × ℕ) (m : Fin (2 ^ t.1) × Fin (2 ^ t.2.1) × Fin (2 ^ t.2.2)) :
      ‖phaseExtOp ψ unitCube ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 m.1 m.2.1 m.2.2).indicator
        (fun _ ↦ (1 : ℂ))) x‖ ≤ (2 : ℝ)⁻¹ ^ (t.1 + t.2.1 + t.2.2) := by
    rw [phaseExtOp_eq_of_support_subset (dyadicBox_subset_unitCube m.1.isLt m.2.1.isLt m.2.2.isLt)
      (Set.support_indicator_subset.trans Set.inter_subset_right), phaseExtOp_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ ξ in dyadicBox t.1 t.2.1 t.2.2 m.1 m.2.1 m.2.2,
            ‖Complex.exp (Complex.I * (x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2 +
              x 3 * (ψ ξ).1 + x 4 * (ψ ξ).2 : ℝ)) *
            (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 m.1 m.2.1 m.2.2).indicator (fun _ ↦ (1 : ℂ)) ξ‖
        ≤ ∫ _ in dyadicBox t.1 t.2.1 t.2.2 m.1 m.2.1 m.2.2, (1 : ℝ) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrableOn_const (C := (1 : ℝ))
              (hs := by rw [volume_dyadicBox]; exact ENNReal.ofReal_ne_top))
            (ae_of_all _ fun ξ ↦ ?_)
          dsimp only; rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
          by_cases hξ : ξ ∈ Ω ∩ dyadicBox t.1 t.2.1 t.2.2 m.1 m.2.1 m.2.2 <;> simp [hξ]
      _ = (2 : ℝ)⁻¹ ^ (t.1 + t.2.1 + t.2.2) := by simp [volume_real_dyadicBox]
  have hcard (t : ℕ × ℕ × ℕ) :
      (whitneyPairs3D t.1 t.2.1 t.2.2).card ≤ 64 * 2 ^ (t.1 + t.2.1 + t.2.2) := by
    let F := fun m : Fin (2 ^ t.1) × Fin (2 ^ t.2.1) × Fin (2 ^ t.2.2) ↦
      (Finset.univ.filter fun n : Fin (2 ^ t.1) × Fin (2 ^ t.2.1) × Fin (2 ^ t.2.2) ↦
        WhitneyPair3D t.1 t.2.1 t.2.2 m n).image (Prod.mk m)
    have hbi : whitneyPairs3D t.1 t.2.1 t.2.2 = Finset.univ.biUnion F := by ext ⟨m, n⟩; simp [F]
    calc (whitneyPairs3D t.1 t.2.1 t.2.2).card
        ≤ ∑ m : Fin (2 ^ t.1) × Fin (2 ^ t.2.1) × Fin (2 ^ t.2.2), (F m).card :=
          hbi ▸ Finset.card_biUnion_le
      _ ≤ ∑ _m : Fin (2 ^ t.1) × Fin (2 ^ t.2.1) × Fin (2 ^ t.2.2), 64 :=
          Finset.sum_le_sum fun m _ ↦
            Finset.card_image_le.trans (whitneyPair3D_fiber_card t.1 t.2.1 t.2.2 m)
      _ = 64 * 2 ^ (t.1 + t.2.1 + t.2.2) := by simp [Fintype.card_prod, pow_add]; ring
  have hbound (t : ℕ × ℕ × ℕ) : ‖∑ p ∈ whitneyPairs3D t.1 t.2.1 t.2.2,
      phaseExtOp ψ unitCube ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.1.1 p.1.2.1 p.1.2.2).indicator
        (fun _ ↦ (1 : ℂ))) x * phaseExtOp ψ unitCube
        ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.2.1 p.2.2.1 p.2.2.2).indicator (fun _ ↦ (1 : ℂ))) x‖ ≤
      64 * ((2 : ℝ)⁻¹ ^ t.1 * ((2 : ℝ)⁻¹ ^ t.2.1 * (2 : ℝ)⁻¹ ^ t.2.2)) := by
    calc ‖∑ p ∈ whitneyPairs3D t.1 t.2.1 t.2.2, _‖
        ≤ ∑ p ∈ whitneyPairs3D t.1 t.2.1 t.2.2, ((2 : ℝ)⁻¹ ^ (t.1 + t.2.1 + t.2.2)) ^ 2 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ by
            rw [norm_mul, sq]; exact mul_le_mul (hsingle t p.1) (hsingle t p.2) (norm_nonneg _)
              (by positivity))
      _ = ((whitneyPairs3D t.1 t.2.1 t.2.2).card : ℝ) *
            ((2 : ℝ)⁻¹ ^ (t.1 + t.2.1 + t.2.2)) ^ 2 := by simp
      _ ≤ (64 * (2 : ℝ) ^ (t.1 + t.2.1 + t.2.2)) * ((2 : ℝ)⁻¹ ^ (t.1 + t.2.1 + t.2.2)) ^ 2 := by
          gcongr; exact_mod_cast hcard t
      _ = 64 * ((2 : ℝ)⁻¹ ^ t.1 * ((2 : ℝ)⁻¹ ^ t.2.1 * (2 : ℝ)⁻¹ ^ t.2.2)) := by
          rw [sq, mul_assoc (64 : ℝ), ← mul_assoc ((2 : ℝ) ^ _), ← mul_pow,
            mul_inv_cancel₀ two_ne_zero, one_pow, one_mul, pow_add, pow_add, mul_assoc]
  have h1 : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h23 : Summable (fun q : ℕ × ℕ ↦ (2 : ℝ)⁻¹ ^ q.1 * (2 : ℝ)⁻¹ ^ q.2) :=
    h1.mul_of_nonneg h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
    ((h1.mul_of_nonneg h23 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left 64)

/-- Whitney decomposition identity for `(phaseExtOp ψ unitCube (Ω.indicator 1) x) ^ 2`. -/
theorem phaseExtOp_indicator_sq_eq_tsum {ψ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ}
    (hψ : AEMeasurable ψ volume) {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : NullMeasurableSet Ω volume) (x : EuclideanSpace ℝ (Fin 5)) :
    phaseExtOp ψ unitCube (Ω.indicator (fun _ ↦ (1 : ℂ))) x ^ 2 =
      ∑' t : ℕ × ℕ × ℕ, ∑ p ∈ whitneyPairs3D t.1 t.2.1 t.2.2,
        phaseExtOp ψ unitCube ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.1.1 p.1.2.1 p.1.2.2).indicator
          (fun _ ↦ (1 : ℂ))) x *
        phaseExtOp ψ unitCube ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.2.1 p.2.2.1 p.2.2.2).indicator
          (fun _ ↦ (1 : ℂ))) x := by
  let φ (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
    Complex.exp (Complex.I * (x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2 +
      x 3 * (ψ ξ).1 + x 4 * (ψ ξ).2 : ℝ)) * Ω.indicator (fun _ ↦ (1 : ℂ)) ξ
  have hφ_meas : AEStronglyMeasurable φ volume := by
    have harg : AEMeasurable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2 + x 3 * (ψ ξ).1 + x 4 * (ψ ξ).2) volume :=
      ((((EuclideanSpace.proj 0).continuous.measurable.aemeasurable.const_mul (x 0)).add
        ((EuclideanSpace.proj 1).continuous.measurable.aemeasurable.const_mul (x 1))).add
        ((EuclideanSpace.proj 2).continuous.measurable.aemeasurable.const_mul (x 2))).add
        ((measurable_fst.comp_aemeasurable hψ).const_mul (x 3)) |>.add
        ((measurable_snd.comp_aemeasurable hψ).const_mul (x 4))
    exact (Complex.continuous_exp.measurable.comp_aemeasurable (AEMeasurable.const_mul
      (Complex.continuous_ofReal.measurable.comp_aemeasurable harg) _)).aestronglyMeasurable.mul
      ((aestronglyMeasurable_const).indicator₀ hΩ)
  have hφ_int : IntegrableOn φ unitCube volume :=
    (integrableOn_const (C := (1 : ℝ))
      (hs := by rw [volume_unitCube]; exact ENNReal.one_ne_top)).mono'
      hφ_meas.restrict (ae_of_all _ fun ξ ↦ by
        rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]; by_cases hξ : ξ ∈ Ω <;> simp [hξ])
  have hprod_int : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      φ z.1 * φ z.2) (unitCube ×ˢ unitCube) volume := by
    rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict]; exact hφ_int.mul_prod hφ_int
  let W : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
    (unitCubeIco ×ˢ unitCubeIco) \
      ⋃ i : Fin 3, {z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | z.1 i = z.2 i}
  have hW_sub : W ⊆ unitCube ×ˢ unitCube :=
    Set.sdiff_subset.trans (Set.prod_mono unitCubeIco_subset_unitCube unitCubeIco_subset_unitCube)
  have hW_ae : (unitCube ×ˢ unitCube : Set _) =ᵐ[volume] W :=
    ae_eq_set.2 ⟨volume_unitCube_prod_sdiff_whitneyDomain,
      measure_mono_null (Set.sdiff_eq_empty.2 hW_sub).subset (by simp)⟩
  have hlevel_meas (t : ℕ × ℕ × ℕ) :
      MeasurableSet (⋃ p ∈ whitneyPairs3D t.1 t.2.1 t.2.2,
        dyadicBox t.1 t.2.1 t.2.2 p.1.1 p.1.2.1 p.1.2.2 ×ˢ
          dyadicBox t.1 t.2.1 t.2.2 p.2.1 p.2.2.1 p.2.2.2) :=
    Finset.measurableSet_biUnion _ fun p _ ↦
      (measurableSet_dyadicBox _ _ _ _ _ _).prod (measurableSet_dyadicBox _ _ _ _ _ _)
  have hW_int : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      φ z.1 * φ z.2) W volume := hprod_int.mono_set hW_sub
  rw [sq, phaseExtOp_def, ← setIntegral_prod_mul (f := φ) (g := φ), ← Measure.volume_eq_prod,
    setIntegral_congr_set hW_ae]
  dsimp only [W] at hW_int ⊢
  rw [whitneyPair3D_partition_eq] at hW_int ⊢
  rw [integral_iUnion hlevel_meas pairwiseDisjoint_whitneyLevelBox hW_int]
  refine tsum_congr fun t ↦ ?_
  rw [integral_biUnion_finset (whitneyPairs3D t.1 t.2.1 t.2.2)
    (fun p _ ↦ (measurableSet_dyadicBox _ _ _ _ _ _).prod (measurableSet_dyadicBox _ _ _ _ _ _))
    (pairwiseDisjoint_whitneyPairs3D t.1 t.2.1 t.2.2) (fun p _ ↦ hprod_int.mono_set (Set.prod_mono
      (dyadicBox_subset_unitCube p.1.1.isLt p.1.2.1.isLt p.1.2.2.isLt)
      (dyadicBox_subset_unitCube p.2.1.isLt p.2.2.1.isLt p.2.2.2.isLt)))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Measure.volume_eq_prod, setIntegral_prod_mul]; congr 1
  · rw [phaseExtOp_eq_of_support_subset (dyadicBox_subset_unitCube p.1.1.isLt p.1.2.1.isLt
        p.1.2.2.isLt) (Set.support_indicator_subset.trans Set.inter_subset_right), phaseExtOp_def]
    refine setIntegral_congr_fun (measurableSet_dyadicBox _ _ _ _ _ _) fun ξ hξ ↦ ?_
    by_cases hΩξ : ξ ∈ Ω <;> simp [φ, hξ, hΩξ]
  · rw [phaseExtOp_eq_of_support_subset (dyadicBox_subset_unitCube p.2.1.isLt p.2.2.1.isLt
        p.2.2.2.isLt) (Set.support_indicator_subset.trans Set.inter_subset_right), phaseExtOp_def]
    refine setIntegral_congr_fun (measurableSet_dyadicBox _ _ _ _ _ _) fun ξ hξ ↦ ?_
    by_cases hΩξ : ξ ∈ Ω <;> simp [φ, hξ, hΩξ]

/-- Minkowski's inequality for a countable `tsum` in `L^p(μ)` for `1 ≤ p < ∞` when the series
converges almost everywhere. -/
theorem eLpNorm_tsum_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {F : ι → α → ℂ}
    (hFm : ∀ i, AEStronglyMeasurable (F i) μ) (hsum : ∀ᵐ x ∂μ, Summable fun i ↦ F i x) :
    eLpNorm (fun x ↦ ∑' i, F i x) p μ ≤ ∑' i, eLpNorm (F i) p μ := by
  let g : ι → α → ℝ≥0∞ := fun i x ↦ (hFm i).eNorm.mk (fun x ↦ ‖F i x‖ₑ) x
  have hgm (i : ι) : Measurable (g i) := (hFm i).eNorm.measurable_mk
  have hgae : ∀ᵐ x ∂μ, ∀ i, ‖F i x‖ₑ = g i x := ae_all_iff.2 fun i ↦ (hFm i).eNorm.ae_eq_mk
  let G : α → ι → ℝ≥0∞ := fun x i ↦ g i x
  have hGm : Measurable (Function.uncurry G) := fun s hs ↦ by
    have hpre : Function.uncurry G ⁻¹' s = ⋃ i : ι, (g i ⁻¹' s) ×ˢ {i} := by ext ⟨x, i⟩; simp [G]
    rw [hpre]; exact MeasurableSet.iUnion fun i ↦ (hgm i hs).prod (MeasurableSet.singleton i)
  have hsum_meas : AEStronglyMeasurable (fun x ↦ ∑' i, F i x) μ := by
    rcases finite_or_infinite ι with hfin | hinf
    · let : Fintype ι := Fintype.ofFinite ι
      simpa only [tsum_fintype] using Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ hFm i
    · obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ι)
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (f := fun (N : ℕ) (x : α) ↦ ∑ n ∈ Finset.range N, F (e n) x)
        (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ hFm (e n)) ?_
      filter_upwards [hsum] with x hx
      exact ((Equiv.hasSum_iff e).2 hx.hasSum).tendsto_sum_nat
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_real : 1 ≤ p.toReal := by rw [← ENNReal.ofReal_le_iff_le_toReal hp_top]; simpa using hp
  calc eLpNorm (fun x ↦ ∑' i, F i x) p μ
      = (∫⁻ x, ‖∑' i, F i x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hsum_meas
    _ ≤ (∫⁻ x, (∫⁻ i, G x i ∂Measure.count) ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
        filter_upwards [hgae] with x hx
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        calc ‖∑' i, F i x‖ₑ ≤ ∑' i, ‖F i x‖ₑ := eNorm_tsum_le_tsum_eNorm
          _ = ∑' i, G x i := tsum_congr fun i ↦ hx i
          _ = ∫⁻ i, G x i ∂Measure.count := (lintegral_count _).symm
    _ ≤ ∫⁻ i, (∫⁻ x, G x i ^ p.toReal ∂μ) ^ (1 / p.toReal) ∂Measure.count :=
        TauCeti.lintegral_Lp_lintegral_le hGm.aemeasurable hp_real
    _ = ∑' i, (∫⁻ x, G x i ^ p.toReal ∂μ) ^ (1 / p.toReal) := lintegral_count _
    _ = ∑' i, eLpNorm (F i) p μ := tsum_congr fun i ↦ by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hFm i)]
        congr 1; exact lintegral_congr_ae (hgae.mono fun x hx ↦ congrArg (· ^ p.toReal) (hx i).symm)

/-- Combined Whitney decomposition, Minkowski, and 3D Plancherel sumset orthogonality bound
for `phaseExtOp ψ unitCube (Ω.indicator 1) ^ 2`. -/
theorem eLpNorm_phaseExtOp_indicator_sq_le {ψ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ}
    (hψ : AEMeasurable ψ volume) {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : NullMeasurableSet Ω volume) :
    eLpNorm (fun x : EuclideanSpace ℝ (Fin 5) ↦
        phaseExtOp ψ unitCube (Ω.indicator (fun _ ↦ (1 : ℂ))) x ^ 2) 2 volume ≤
      8 * ∑' t : ℕ × ℕ × ℕ,
        (∑ p ∈ whitneyPairs3D t.1 t.2.1 t.2.2,
          eLpNorm (fun x : EuclideanSpace ℝ (Fin 5) ↦
            phaseExtOp ψ unitCube ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.1.1 p.1.2.1 p.1.2.2).indicator
              (fun _ ↦ (1 : ℂ))) x *
            phaseExtOp ψ unitCube ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.2.1 p.2.2.1 p.2.2.2).indicator
              (fun _ ↦ (1 : ℂ))) x) 2 volume ^ 2) ^ (1 / 2 : ℝ) := by
  let T (t : ℕ × ℕ × ℕ) (x : EuclideanSpace ℝ (Fin 5)) : ℂ :=
    ∑ p ∈ whitneyPairs3D t.1 t.2.1 t.2.2,
      phaseExtOp ψ unitCube ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.1.1 p.1.2.1 p.1.2.2).indicator
        (fun _ ↦ (1 : ℂ))) x *
      phaseExtOp ψ unitCube ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.2.1 p.2.2.1 p.2.2.2).indicator
        (fun _ ↦ (1 : ℂ))) x
  have hbox_memLp (t : ℕ × ℕ × ℕ) (m : Fin (2 ^ t.1) × Fin (2 ^ t.2.1) × Fin (2 ^ t.2.2)) :
      MemLp ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 m.1 m.2.1 m.2.2).indicator
        (fun _ ↦ (1 : ℂ))) 2 volume := by
    rw [memLp_indicator_iff_restrict
      (hΩ.inter (measurableSet_dyadicBox _ _ _ _ _ _).nullMeasurableSet)]
    have : IsFiniteMeasure (volume.restrict (Ω ∩ dyadicBox t.1 t.2.1 t.2.2 m.1 m.2.1 m.2.2)) :=
      isFiniteMeasure_restrict.2 ((measure_mono Set.inter_subset_right).trans_lt
        (by rw [volume_dyadicBox]; exact ENNReal.ofReal_lt_top)).ne
    exact memLp_const (1 : ℂ)
  have hTm (t : ℕ × ℕ × ℕ) : AEStronglyMeasurable (T t) volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun p _ ↦
      ((stronglyMeasurable_phaseExtOp hψ (hbox_memLp t p.1).aestronglyMeasurable.restrict).mul
        (stronglyMeasurable_phaseExtOp hψ
          (hbox_memLp t p.2).aestronglyMeasurable.restrict)).aestronglyMeasurable
  rw [show (fun x : EuclideanSpace ℝ (Fin 5) ↦
      phaseExtOp ψ unitCube (Ω.indicator (fun _ ↦ (1 : ℂ))) x ^ 2) = fun x ↦ ∑' t, T t x
    from funext fun x ↦ phaseExtOp_indicator_sq_eq_tsum hψ hΩ x]
  calc eLpNorm (fun x ↦ ∑' t : ℕ × ℕ × ℕ, T t x) 2 volume
      ≤ ∑' t : ℕ × ℕ × ℕ, eLpNorm (T t) 2 volume :=
        eLpNorm_tsum_le one_le_two ENNReal.ofNat_ne_top hTm
          (ae_of_all _ fun x ↦ (summable_norm_whitneySum ψ Ω x).of_norm)
    _ ≤ ∑' t : ℕ × ℕ × ℕ, 8 * (∑ p ∈ whitneyPairs3D t.1 t.2.1 t.2.2,
          eLpNorm (fun x : EuclideanSpace ℝ (Fin 5) ↦
            phaseExtOp ψ unitCube ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.1.1 p.1.2.1 p.1.2.2).indicator
              (fun _ ↦ (1 : ℂ))) x *
            phaseExtOp ψ unitCube ((Ω ∩ dyadicBox t.1 t.2.1 t.2.2 p.2.1 p.2.2.1 p.2.2.2).indicator
              (fun _ ↦ (1 : ℂ))) x) 2 volume ^ 2) ^ (1 / 2 : ℝ) := by
        refine tsum_le_tsum fun t ↦ ?_
        have horth := eLpNorm_whitney_sumset_le hψ (hbox_memLp t) (hbox_memLp t)
          (fun m ↦ Set.support_indicator_subset.trans Set.inter_subset_right)
          (fun n ↦ Set.support_indicator_subset.trans Set.inter_subset_right)
          (whitneyPairs3D t.1 t.2.1 t.2.2) (fun p hp ↦ (mem_whitneyPairs3D).1 hp)
        rw [← ENNReal.rpow_two] at horth
        calc eLpNorm (T t) 2 volume
            = (eLpNorm (T t) 2 volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
          _ ≤ (64 * ∑ p ∈ whitneyPairs3D t.1 t.2.1 t.2.2, _) ^ (1 / 2 : ℝ) :=
              ENNReal.rpow_le_rpow horth (by positivity)
          _ = 8 * _ := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]; congr 1
              rw [show (64 : ℝ≥0∞) = (8 : ℝ≥0∞) ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul,
                one_div, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
    _ = _ := ENNReal.tsum_mul_left

end Papers.arxiv_2607_16113
