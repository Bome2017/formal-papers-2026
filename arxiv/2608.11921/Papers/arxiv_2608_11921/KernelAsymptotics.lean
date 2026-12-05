module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan-Hui Yang and Lilu Zhao, "Products of
   Two Integers Avoiding Perfect Powers", arXiv:2608.11921 (2026-08-12 source),
   https://arxiv.org/abs/2608.11921. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11921.CoordinateBoundary

import Mathlib.Tactic.Positivity

/-!
# Asymptotics and Uniform Upper Bounds for $K_d(X)$

Formalization of Section 4 (`\label{prop:Kd}`, `\eqref{eq:Kdasymp}`–`\eqref{eq:boundaryvolume}`)
of Quan-Hui Yang and Lilu Zhao, *Products of Two Integers Avoiding Perfect Powers*
(`arXiv:2608.11921`).

## Main declarations
- **Uniform upper bound**: `exists_boundedPairKernelCount_le` (`\eqref{eq:Kdupper}`).
- **Central region and multiplicative boxes**: `centralTwoHeightRegion`,
  `mem_centralTwoHeightRegion_iff`, `centralTwoHeightRegion_subset_twoHeightRegion`,
  `measurableSet_centralTwoHeightRegion`, `centralTwoHeightRegion_eq_sdiff`, `mulBox`,
  `mem_mulBox_iff`, `measurableSet_mulBox`, `volume_real_mulBox`, `pairwiseDisjoint_mulBox`.
- **Asymptotic formula**: `tendsto_boundedPairKernelCount_sub_mul_volume_div`,
  `tendsto_boundedPairKernelCount_div` (`\label{prop:Kd}`, `\eqref{eq:Kdasymp}`).

## Source correspondence
- Section 4 (`lines 633–784`): `exists_boundedPairKernelCount_le` (`\eqref{eq:Kdupper}`),
  `centralTwoHeightRegion` ($D_\varepsilon(X)$), `mulBox` ($B_{\mathbf{m}}$),
  `tendsto_boundedPairKernelCount_div` (`\label{prop:Kd}`, `\eqref{eq:Kdasymp}`).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2608_11921

open Filter MeasureTheory Set
open scoped Topology

section ImportedHelpers

private lemma mem_twoHeightRegion_iff {d : ℕ} {X : ℝ} {x : EuclideanSpace ℝ (Fin (d - 1))} :
    x ∈ twoHeightRegion d X ↔
      (∀ j, 1 ≤ x j) ∧ (∏ j : Fin (d - 1), (x j) ^ (j.1 + 1) ≤ X) ∧
        (∏ j : Fin (d - 1), (x j) ^ (d - (j.1 + 1)) ≤ X) :=
  Iff.rfl

end ImportedHelpers

section UniformUpperBound

/-- Uniform dyadic upper bound for $K_d(X)$ (`\eqref{eq:Kdupper}`): for fixed `d ≥ 3`,
there exists `C > 0` such that `(boundedPairKernelCount d X : ℝ) ≤ C * X ^ (2 / d) *
(1 + Real.log X) ^ (d - 3)` for all `X ≥ 1`. -/
theorem exists_boundedPairKernelCount_le {d : ℕ} (hd : 3 ≤ d) :
    ∃ C > 0, ∀ X : ℝ, 1 ≤ X →
      (boundedPairKernelCount d X : ℝ) ≤
        C * X ^ ((2 : ℝ) / d) * (1 + Real.log X) ^ (d - 3) := by
  obtain ⟨C, hC_pos, hC⟩ := sum_dyadicExponentFinset_le hd
  refine ⟨C, hC_pos, fun X hX ↦ ?_⟩
  classical
  rw [boundedPairKernelCount_eq_card_twoHeightRegion hd (by linarith)]
  have hcard : (((Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 1 ⌊X⌋₊).filter
      fun u ↦ WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X ∧
        Squarefree (∏ j, u j)).card : ℝ) ≤
      (((Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 1 ⌊X⌋₊).filter
        fun u ↦ WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X).card : ℝ) := by
    exact_mod_cast Finset.card_le_card fun u hu ↦ by
      simp only [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.1⟩
  exact hcard.trans ((twoHeightRegion_int_le_dyadicSum (by omega) hX).trans (hC X hX))

end UniformUpperBound

section MultiplicativeBoxes

/-- Central region $D_\varepsilon(X) = \{x \in \mathcal{R}_d(X) : x_j \ge X^\varepsilon
\text{ for all } j\}$. -/
def centralTwoHeightRegion (d : ℕ) (ε X : ℝ) : Set (EuclideanSpace ℝ (Fin (d - 1))) :=
  {x ∈ twoHeightRegion d X | ∀ j : Fin (d - 1), X ^ ε ≤ x j}

/-- Membership characterization for `centralTwoHeightRegion`. -/
@[simp, grind =]
theorem mem_centralTwoHeightRegion_iff {d : ℕ} {ε X : ℝ}
    {x : EuclideanSpace ℝ (Fin (d - 1))} :
    x ∈ centralTwoHeightRegion d ε X ↔
      x ∈ twoHeightRegion d X ∧ ∀ j : Fin (d - 1), X ^ ε ≤ x j :=
  Iff.rfl

/-- `centralTwoHeightRegion d ε X` is contained in `twoHeightRegion d X`. -/
theorem centralTwoHeightRegion_subset_twoHeightRegion (d : ℕ) (ε X : ℝ) :
    centralTwoHeightRegion d ε X ⊆ twoHeightRegion d X :=
  fun _ hx ↦ hx.1

/-- `centralTwoHeightRegion d ε X` is Borel measurable. -/
theorem measurableSet_centralTwoHeightRegion (d : ℕ) (ε X : ℝ) :
    MeasurableSet (centralTwoHeightRegion d ε X) := by
  have heq : centralTwoHeightRegion d ε X =
      twoHeightRegion d X ∩ ⋂ j : Fin (d - 1),
        {x : EuclideanSpace ℝ (Fin (d - 1)) | X ^ ε ≤ x j} := by
    ext x
    simp [Set.mem_iInter]
  rw [heq]
  exact (measurableSet_twoHeightRegion d X).inter (MeasurableSet.iInter fun j ↦
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ j)).measurableSet)

/-- `centralTwoHeightRegion d ε X` is the complement of `smallCoordTwoHeightRegion d ε X`
inside `twoHeightRegion d X`. -/
theorem centralTwoHeightRegion_eq_sdiff (d : ℕ) (ε X : ℝ) :
    centralTwoHeightRegion d ε X = twoHeightRegion d X \ smallCoordTwoHeightRegion d ε X := by
  ext x
  simp only [mem_centralTwoHeightRegion_iff, Set.mem_sdiff, mem_smallCoordTwoHeightRegion_iff]
  constructor
  · rintro ⟨hx, hge⟩
    exact ⟨hx, fun ⟨_, j, hj⟩ ↦ (not_le_of_gt hj) (hge j)⟩
  · rintro ⟨hx, hn⟩
    refine ⟨hx, fun j ↦ ?_⟩
    by_contra hlt
    exact hn ⟨hx, j, lt_of_not_ge hlt⟩

/-- Multiplicative box $\prod_j (\lambda^{m_j}, \lambda^{m_j + 1}]$ in
`EuclideanSpace ℝ (Fin (d - 1))`. -/
def mulBox (d : ℕ) (lam : ℝ) (m : Fin (d - 1) → ℕ) :
    Set (EuclideanSpace ℝ (Fin (d - 1))) :=
  {x | ∀ j : Fin (d - 1), lam ^ (m j) < x j ∧ x j ≤ lam ^ (m j + 1)}

/-- Membership characterization for `mulBox`. -/
@[simp, grind =]
theorem mem_mulBox_iff {d : ℕ} {lam : ℝ} {m : Fin (d - 1) → ℕ}
    {x : EuclideanSpace ℝ (Fin (d - 1))} :
    x ∈ mulBox d lam m ↔
      ∀ j : Fin (d - 1), lam ^ (m j) < x j ∧ x j ≤ lam ^ (m j + 1) :=
  Iff.rfl

/-- `mulBox d lam m` is Borel measurable. -/
theorem measurableSet_mulBox (d : ℕ) (lam : ℝ) (m : Fin (d - 1) → ℕ) :
    MeasurableSet (mulBox d lam m) := by
  have heq : mulBox d lam m =
      ⋂ j : Fin (d - 1),
        {x : EuclideanSpace ℝ (Fin (d - 1)) | lam ^ (m j) < x j} ∩
        {x : EuclideanSpace ℝ (Fin (d - 1)) | x j ≤ lam ^ (m j + 1)} := by
    ext x
    simp [Set.mem_iInter]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ j)).measurableSet.inter
      (isClosed_le (PiLp.continuous_apply 2 _ j) continuous_const).measurableSet

private lemma mulBox_volume_ne_top (d : ℕ) (lam : ℝ) (m : Fin (d - 1) → ℕ) :
    volume (mulBox d lam m) ≠ ⊤ := by
  let S : Set (Fin (d - 1) → ℝ) :=
    Set.pi Set.univ fun j ↦ Set.Ioc (lam ^ (m j)) (lam ^ (m j + 1))
  have hpre : mulBox d lam m = (@WithLp.ofLp 2 (Fin (d - 1) → ℝ)) ⁻¹' S := by
    ext x; simp [S, Set.mem_Ioc]
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hmp :=
    (PiLp.volume_preserving_ofLp (Fin (d - 1))).measure_preimage hS_meas.nullMeasurableSet
  rw [hpre, hmp, Real.volume_pi_Ioc]
  exact (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top).ne

/-- Lebesgue volume of `mulBox d lam m` for `1 ≤ lam`. -/
theorem volume_real_mulBox {d : ℕ} {lam : ℝ} (hlam : 1 ≤ lam) (m : Fin (d - 1) → ℕ) :
    volume.real (mulBox d lam m) = ∏ j : Fin (d - 1), (lam ^ (m j + 1) - lam ^ (m j)) := by
  let S : Set (Fin (d - 1) → ℝ) :=
    Set.pi Set.univ fun j ↦ Set.Ioc (lam ^ (m j)) (lam ^ (m j + 1))
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hpre : mulBox d lam m = (@WithLp.ofLp 2 (Fin (d - 1) → ℝ)) ⁻¹' S := by
    ext x; simp [S, Set.mem_Ioc]
  have hmp :=
    (PiLp.volume_preserving_ofLp (Fin (d - 1))).measure_preimage hS_meas.nullMeasurableSet
  rw [Measure.real, hpre, hmp,
    Real.volume_pi_Ioc_toReal (fun j ↦ pow_le_pow_right₀ hlam (Nat.le_succ _))]

/-- Distinct multiplicative boxes `mulBox d lam m` are pairwise disjoint when `1 < lam`. -/
theorem pairwiseDisjoint_mulBox {d : ℕ} {lam : ℝ} (hlam : 1 < lam) :
    (Set.univ : Set (Fin (d - 1) → ℕ)).PairwiseDisjoint (mulBox d lam) := by
  intro m₁ _ m₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext j
  by_contra hj
  rcases lt_or_gt_of_ne hj with hlt | hlt
  · have hpow : lam ^ (m₁ j + 1) ≤ lam ^ (m₂ j) :=
      pow_le_pow_right₀ hlam.le (Nat.succ_le_of_lt hlt)
    linarith [(hx₁ j).2, (hx₂ j).1]
  · have hpow : lam ^ (m₂ j + 1) ≤ lam ^ (m₁ j) :=
      pow_le_pow_right₀ hlam.le (Nat.succ_le_of_lt hlt)
    linarith [(hx₂ j).2, (hx₁ j).1]

end MultiplicativeBoxes

section BoxCoveringHelpers

private def twoHeightExpSum (d : ℕ) : ℕ := d * (d - 1) / 2

private lemma sum_fin_succ_eq_twoHeightExpSum (d : ℕ) :
    (∑ j : Fin (d - 1), (j.1 + 1)) = twoHeightExpSum d ∧
      (∑ j : Fin (d - 1), (d - (j.1 + 1))) = twoHeightExpSum d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp [twoHeightExpSum]
  · have hrev : (∑ j : Fin (d - 1), (d - (j.1 + 1))) = ∑ j : Fin (d - 1), (j.1 + 1) := by
      refine Finset.sum_bij (fun j _ ↦ ⟨d - 2 - j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ hab ↦ Fin.ext (by
          have ha := a.2; have hb := b.2
          have h := congrArg Fin.val hab
          dsimp at h; omega))
        (fun b _ ↦ ⟨⟨d - 2 - b.1, by omega⟩, Finset.mem_univ _, Fin.ext (by
          have hb := b.2; dsimp; omega)⟩)
        (fun a _ ↦ by have ha := a.2; dsimp; omega)
    have hadd : (∑ j : Fin (d - 1), (j.1 + 1)) + ∑ j : Fin (d - 1), (d - (j.1 + 1)) =
        (d - 1) * d := by
      rw [← Finset.sum_add_distrib]
      calc ∑ j : Fin (d - 1), (j.1 + 1 + (d - (j.1 + 1)))
          = ∑ _j : Fin (d - 1), d := Finset.sum_congr rfl fun j _ ↦ by omega
        _ = (d - 1) * d := by simp
    have h2 : 2 * (∑ j : Fin (d - 1), (j.1 + 1)) = d * (d - 1) := by linarith [mul_comm d (d - 1)]
    have h1 : (∑ j : Fin (d - 1), (j.1 + 1)) = twoHeightExpSum d := by
      dsimp only [twoHeightExpSum]; omega
    exact ⟨h1, hrev.trans h1⟩

private lemma twoHeightExpSum_pos {d : ℕ} (hd : 3 ≤ d) : 0 < twoHeightExpSum d := by
  have h1 : 3 * 2 ≤ d * (d - 1) := Nat.mul_le_mul hd (by omega)
  dsimp only [twoHeightExpSum]; omega

private lemma mem_twoHeightRegion_coord_le_X {d : ℕ} {X : ℝ}
    {x : EuclideanSpace ℝ (Fin (d - 1))} (hx : x ∈ twoHeightRegion d X) (j₀ : Fin (d - 1)) :
    x j₀ ≤ X := by
  rw [mem_twoHeightRegion_iff] at hx
  have hsingle : (x j₀) ^ (j₀.1 + 1) ≤ ∏ j : Fin (d - 1), (x j) ^ (j.1 + 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans (hx.1 j₀)) _)
      (Finset.prod_induction _ (fun v ↦ 1 ≤ v)
        (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
        fun k _ ↦ one_le_pow₀ (hx.1 k))
  exact (le_self_pow₀ (hx.1 j₀) (Nat.succ_ne_zero j₀.1)).trans (hsingle.trans hx.2.1)

private lemma exists_mulBox_mem_of_mem_central {d : ℕ} {lam ε X : ℝ} (hlam : 1 < lam)
    (hε : 0 < ε) (hX : 1 < X) {x : EuclideanSpace ℝ (Fin (d - 1))}
    (hx : x ∈ centralTwoHeightRegion d ε X) :
    ∃ m ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Finset.Icc 0 ⌈Real.logb lam X⌉₊),
      x ∈ mulBox d lam m := by
  let m : Fin (d - 1) → ℕ := fun j ↦ ⌈Real.logb lam (x j)⌉₊ - 1
  have hX_pos : 0 < X := zero_lt_one.trans hX
  have hXε : 1 < X ^ ε := Real.one_lt_rpow hX hε
  refine ⟨m, Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, ?_⟩
  · have hxj_pos : 0 < x j := lt_of_lt_of_le zero_lt_one (hx.1.1 j)
    have hxj_le : x j ≤ X := mem_twoHeightRegion_coord_le_X hx.1 j
    have hlog_le : Real.logb lam (x j) ≤ Real.logb lam X :=
      Real.logb_le_logb_of_le hlam hxj_pos hxj_le
    exact le_trans (Nat.sub_le _ 1) (Nat.ceil_mono hlog_le)
  · intro j
    have hxj1 : 1 < x j := lt_of_lt_of_le hXε (hx.2 j)
    have hxj_pos : 0 < x j := zero_lt_one.trans hxj1
    have hlog_pos : 0 < Real.logb lam (x j) := Real.logb_pos hlam hxj1
    have hceil_ge1 : 1 ≤ ⌈Real.logb lam (x j)⌉₊ := Nat.one_le_ceil_iff.mpr hlog_pos
    have hcast_eq : ((m j + 1 : ℕ) : ℝ) = (⌈Real.logb lam (x j)⌉₊ : ℝ) := by
      dsimp only [m]; rw [Nat.sub_add_cancel hceil_ge1]
    have hm_lt : (m j : ℝ) < Real.logb lam (x j) := by
      dsimp only [m]
      rw [Nat.cast_sub hceil_ge1, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one hlog_pos.le]
    have hm_le : Real.logb lam (x j) ≤ (m j + 1 : ℕ) := by
      rw [hcast_eq]; exact Nat.le_ceil _
    refine ⟨?_, ?_⟩
    · calc lam ^ (m j) = lam ^ (m j : ℝ) := (Real.rpow_natCast lam (m j)).symm
        _ < lam ^ Real.logb lam (x j) := Real.rpow_lt_rpow_of_exponent_lt hlam hm_lt
        _ = x j := Real.rpow_logb (zero_lt_one.trans hlam) hlam.ne' hxj_pos
    · calc x j = lam ^ Real.logb lam (x j) :=
          (Real.rpow_logb (zero_lt_one.trans hlam) hlam.ne' hxj_pos).symm
        _ ≤ lam ^ ((m j + 1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hlam.le hm_le
        _ = lam ^ (m j + 1) := Real.rpow_natCast lam (m j + 1)

private lemma mulBox_lower_endpoint_ge {d : ℕ} {lam ε X : ℝ} (hlam : 1 < lam)
    {m : Fin (d - 1) → ℕ} {x : EuclideanSpace ℝ (Fin (d - 1))}
    (hx_box : x ∈ mulBox d lam m) (hx_cen : x ∈ centralTwoHeightRegion d ε X)
    (j : Fin (d - 1)) : X ^ ε / lam ≤ lam ^ (m j) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  rw [div_le_iff₀ hlam_pos, mul_comm, ← pow_succ']
  exact (hx_cen.2 j).trans (hx_box j).2

private lemma mulBox_subset_twoHeightRegion_mul {d : ℕ} {lam ε X : ℝ}
    (hlam : 1 ≤ lam) {m : Fin (d - 1) → ℕ}
    (hne : (mulBox d lam m ∩ centralTwoHeightRegion d ε X).Nonempty) :
    mulBox d lam m ⊆ twoHeightRegion d (X * lam ^ twoHeightExpSum d) := by
  obtain ⟨x₀, hx₀_box, hx₀_cen⟩ := hne
  intro x hx_box
  rw [mem_twoHeightRegion_iff]
  have hcoord : ∀ j : Fin (d - 1), 1 ≤ x j ∧ x j ≤ lam * x₀ j := fun j ↦ by
    have h1 : 1 ≤ lam ^ (m j) := one_le_pow₀ hlam
    have hle : x j ≤ lam * lam ^ (m j) := by
      calc x j ≤ lam ^ (m j + 1) := (hx_box j).2
        _ = lam * lam ^ (m j) := by rw [pow_succ']
    exact ⟨(h1.trans_lt (hx_box j).1).le,
      hle.trans (mul_le_mul_of_nonneg_left (hx₀_box j).1.le (by linarith))⟩
  obtain ⟨hs1, hs2⟩ := sum_fin_succ_eq_twoHeightExpSum d
  refine ⟨fun j ↦ (hcoord j).1, ?_, ?_⟩
  · calc ∏ j : Fin (d - 1), (x j) ^ (j.1 + 1)
        ≤ ∏ j : Fin (d - 1), (lam * x₀ j) ^ (j.1 + 1) :=
          Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (by linarith [(hcoord j).1]) _)
            fun j _ ↦ pow_le_pow_left₀ (by linarith [(hcoord j).1]) (hcoord j).2 _
      _ = (∏ j : Fin (d - 1), lam ^ (j.1 + 1)) * ∏ j : Fin (d - 1), (x₀ j) ^ (j.1 + 1) := by
          simp_rw [mul_pow, Finset.prod_mul_distrib]
      _ = lam ^ twoHeightExpSum d * ∏ j : Fin (d - 1), (x₀ j) ^ (j.1 + 1) := by
          rw [Finset.prod_pow_eq_pow_sum, hs1]
      _ ≤ lam ^ twoHeightExpSum d * X :=
          mul_le_mul_of_nonneg_left hx₀_cen.1.2.1 (pow_nonneg (by linarith) _)
      _ = X * lam ^ twoHeightExpSum d := mul_comm _ _
  · calc ∏ j : Fin (d - 1), (x j) ^ (d - (j.1 + 1))
        ≤ ∏ j : Fin (d - 1), (lam * x₀ j) ^ (d - (j.1 + 1)) :=
          Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (by linarith [(hcoord j).1]) _)
            fun j _ ↦ pow_le_pow_left₀ (by linarith [(hcoord j).1]) (hcoord j).2 _
      _ = (∏ j : Fin (d - 1), lam ^ (d - (j.1 + 1))) *
            ∏ j : Fin (d - 1), (x₀ j) ^ (d - (j.1 + 1)) := by
          simp_rw [mul_pow, Finset.prod_mul_distrib]
      _ = lam ^ twoHeightExpSum d * ∏ j : Fin (d - 1), (x₀ j) ^ (d - (j.1 + 1)) := by
          rw [Finset.prod_pow_eq_pow_sum, hs2]
      _ ≤ lam ^ twoHeightExpSum d * X :=
          mul_le_mul_of_nonneg_left hx₀_cen.1.2.2 (pow_nonneg (by linarith) _)
      _ = X * lam ^ twoHeightExpSum d := mul_comm _ _

private lemma boundary_mulBox_subset {d : ℕ} {lam ε X : ℝ} (hlam : 1 < lam)
    (hε : 0 < ε) (hX : 1 ≤ X) (hlamX : lam ≤ X ^ ε) {m : Fin (d - 1) → ℕ}
    (hne : (mulBox d lam m ∩ centralTwoHeightRegion d ε X).Nonempty)
    (hnot : ¬ mulBox d lam m ⊆ centralTwoHeightRegion d ε X) :
    mulBox d lam m ⊆
      (twoHeightRegion d (X * lam ^ twoHeightExpSum d) \
        twoHeightRegion d (X / lam ^ twoHeightExpSum d)) ∪
      smallCoordTwoHeightRegion d (2 * ε) (X * lam ^ twoHeightExpSum d) := by
  have hsub_big : mulBox d lam m ⊆ twoHeightRegion d (X * lam ^ twoHeightExpSum d) :=
    mulBox_subset_twoHeightRegion_mul hlam.le hne
  obtain ⟨x₁, hx₁_box, hx₁_not⟩ := Set.not_subset.mp hnot
  have hx₁_ge1 : ∀ j, 1 ≤ x₁ j := fun j ↦
    ((one_le_pow₀ hlam.le).trans_lt (hx₁_box j).1).le
  have hx_cmp : ∀ x ∈ mulBox d lam m, ∀ j : Fin (d - 1),
      0 ≤ x j ∧ x j ≤ lam * x₁ j ∧ x₁ j ≤ lam * x j := fun x hx_box j ↦ by
    have hx_ge1 : 1 ≤ x j := ((one_le_pow₀ hlam.le).trans_lt (hx_box j).1).le
    have hxj_le : x j ≤ lam * lam ^ (m j) := by
      calc x j ≤ lam ^ (m j + 1) := (hx_box j).2
        _ = lam * lam ^ (m j) := by rw [pow_succ']
    have hx₁_le : x₁ j ≤ lam * lam ^ (m j) := by
      calc x₁ j ≤ lam ^ (m j + 1) := (hx₁_box j).2
        _ = lam * lam ^ (m j) := by rw [pow_succ']
    exact ⟨by linarith,
      hxj_le.trans (mul_le_mul_of_nonneg_left (hx₁_box j).1.le (by linarith)),
      hx₁_le.trans (mul_le_mul_of_nonneg_left (hx_box j).1.le (by linarith))⟩
  obtain ⟨hs1, hs2⟩ := sum_fin_succ_eq_twoHeightExpSum d
  have hM_pos : 0 < lam ^ twoHeightExpSum d := pow_pos (by linarith) _
  by_cases hx₁_R : x₁ ∈ twoHeightRegion d X
  · have hex : ∃ j₀ : Fin (d - 1), x₁ j₀ < X ^ ε := by
      by_contra hnotj
      push Not at hnotj
      exact hx₁_not ⟨hx₁_R, hnotj⟩
    obtain ⟨j₀, hj₀⟩ := hex
    intro x hx_box
    right
    refine ⟨hsub_big hx_box, j₀, ?_⟩
    have hpow_le : X ^ (2 * ε) ≤ (X * lam ^ twoHeightExpSum d) ^ (2 * ε) :=
      Real.rpow_le_rpow (by positivity)
        (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hlam.le)) (by linarith)
    calc x j₀ ≤ lam * x₁ j₀ := (hx_cmp x hx_box j₀).2.1
      _ < lam * X ^ ε := mul_lt_mul_of_pos_left hj₀ (by linarith)
      _ ≤ X ^ ε * X ^ ε := mul_le_mul_of_nonneg_right hlamX (by positivity)
      _ = X ^ (2 * ε) := by rw [← Real.rpow_add (by linarith), two_mul]
      _ ≤ (X * lam ^ twoHeightExpSum d) ^ (2 * ε) := hpow_le
  · intro x hx_box
    left
    refine ⟨hsub_big hx_box, fun hx_sm ↦ hx₁_R ⟨hx₁_ge1, ?_, ?_⟩⟩
    · calc ∏ j : Fin (d - 1), (x₁ j) ^ (j.1 + 1)
          ≤ ∏ j : Fin (d - 1), (lam * x j) ^ (j.1 + 1) :=
            Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (by linarith [hx₁_ge1 j]) _)
              fun j _ ↦ pow_le_pow_left₀ (by linarith [hx₁_ge1 j]) (hx_cmp x hx_box j).2.2 _
        _ = (∏ j : Fin (d - 1), lam ^ (j.1 + 1)) * ∏ j : Fin (d - 1), (x j) ^ (j.1 + 1) := by
            simp_rw [mul_pow, Finset.prod_mul_distrib]
        _ = lam ^ twoHeightExpSum d * ∏ j : Fin (d - 1), (x j) ^ (j.1 + 1) := by
            rw [Finset.prod_pow_eq_pow_sum, hs1]
        _ ≤ lam ^ twoHeightExpSum d * (X / lam ^ twoHeightExpSum d) :=
            mul_le_mul_of_nonneg_left (mem_twoHeightRegion_iff.mp hx_sm).2.1 hM_pos.le
        _ = X := mul_div_cancel₀ X hM_pos.ne'
    · calc ∏ j : Fin (d - 1), (x₁ j) ^ (d - (j.1 + 1))
          ≤ ∏ j : Fin (d - 1), (lam * x j) ^ (d - (j.1 + 1)) :=
            Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (by linarith [hx₁_ge1 j]) _)
              fun j _ ↦ pow_le_pow_left₀ (by linarith [hx₁_ge1 j]) (hx_cmp x hx_box j).2.2 _
        _ = (∏ j : Fin (d - 1), lam ^ (d - (j.1 + 1))) *
              ∏ j : Fin (d - 1), (x j) ^ (d - (j.1 + 1)) := by
            simp_rw [mul_pow, Finset.prod_mul_distrib]
        _ = lam ^ twoHeightExpSum d * ∏ j : Fin (d - 1), (x j) ^ (d - (j.1 + 1)) := by
            rw [Finset.prod_pow_eq_pow_sum, hs2]
        _ ≤ lam ^ twoHeightExpSum d * (X / lam ^ twoHeightExpSum d) :=
            mul_le_mul_of_nonneg_left (mem_twoHeightRegion_iff.mp hx_sm).2.2 hM_pos.le
        _ = X := mul_div_cancel₀ X hM_pos.ne'

private lemma abs_prod_sub_prod_le {q : ℕ} {x y : Fin q → ℝ} {η : ℝ}
    (hη : 0 ≤ η) (hy : ∀ i, 0 ≤ y i) (hxy : ∀ i, |x i - y i| ≤ η * y i) :
    |∏ i, x i - ∏ i, y i| ≤ ((1 + η) ^ q - 1) * ∏ i, y i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have htail := ih (fun j ↦ hy j.succ) (fun j ↦ hxy j.succ)
    have hx0 : |x 0| ≤ (1 + η) * y 0 := by
      calc |x 0| = |(x 0 - y 0) + y 0| := by ring_nf
        _ ≤ |x 0 - y 0| + |y 0| := abs_add_le _ _
        _ ≤ η * y 0 + y 0 := by rw [abs_of_nonneg (hy 0)]; linarith [hxy 0]
        _ = (1 + η) * y 0 := by ring
    have hY : 0 ≤ ∏ j : Fin q, y j.succ := Finset.prod_nonneg fun j _ ↦ hy j.succ
    have hA := mul_le_mul hx0 htail (abs_nonneg _) (mul_nonneg (by linarith) (hy 0))
    have hB := mul_le_mul_of_nonneg_right (hxy 0) hY
    have hexpand : x 0 * ∏ j : Fin q, x j.succ - y 0 * ∏ j : Fin q, y j.succ =
        x 0 * (∏ j : Fin q, x j.succ - ∏ j : Fin q, y j.succ) +
          (x 0 - y 0) * ∏ j : Fin q, y j.succ := by ring
    rw [hexpand]
    calc |x 0 * (∏ j : Fin q, x j.succ - ∏ j : Fin q, y j.succ) +
          (x 0 - y 0) * ∏ j : Fin q, y j.succ|
        ≤ |x 0| * |∏ j : Fin q, x j.succ - ∏ j : Fin q, y j.succ| +
            |x 0 - y 0| * ∏ j : Fin q, y j.succ := by
          refine (abs_add_le _ _).trans_eq ?_; rw [abs_mul, abs_mul, abs_of_nonneg hY]
      _ ≤ ((1 + η) * y 0) * (((1 + η) ^ q - 1) * ∏ j : Fin q, y j.succ) +
            (η * y 0) * ∏ j : Fin q, y j.succ := by linarith [hA, hB]
      _ = ((1 + η) ^ (q + 1) - 1) * (y 0 * ∏ j : Fin q, y j.succ) := by
          rw [pow_succ (1 + η) q]; ring

private lemma exists_box_card_sub_volume_le {d : ℕ} {lam τ : ℝ} (hlam : 1 < lam) (hτ : 0 < τ) :
    ∃ M₀ > 0, ∀ m : Fin (d - 1) → ℕ, (∀ j, M₀ ≤ lam ^ (m j)) →
      |(∏ j : Fin (d - 1),
          ((Finset.Ioc ⌊lam ^ (m j)⌋₊ ⌊lam * lam ^ (m j)⌋₊).card : ℝ)) -
          volume.real (mulBox d lam m)| ≤ τ * volume.real (mulBox d lam m) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ (1 + t) ^ (d - 1) - 1) 0 := by fun_prop
  have h0 : (1 + (0 : ℝ)) ^ (d - 1) - 1 = 0 := by norm_num
  obtain ⟨r, hr, hr_ball⟩ := Metric.tendsto_nhds_nhds.mp (h0 ▸ hcont.tendsto) τ hτ
  let η : ℝ := min (1 / 2) (r / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hr)
  have hη_pow : (1 + η) ^ (d - 1) - 1 ≤ τ := by
    have hball := hr_ball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hr))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ (by linarith)))]
      at hball
    exact hball.le
  let M₀ : ℝ := max 1 (1 / (η * (lam - 1)))
  have hlam1 : 0 < lam - 1 := sub_pos.mpr hlam
  refine ⟨M₀, by positivity, fun m hm ↦ ?_⟩
  rw [volume_real_mulBox hlam.le m]
  have hy : ∀ j : Fin (d - 1), 0 ≤ lam ^ (m j + 1) - lam ^ (m j) := fun j ↦
    sub_nonneg.mpr (pow_le_pow_right₀ hlam.le (Nat.le_succ _))
  have hxy : ∀ j : Fin (d - 1),
      |((Finset.Ioc ⌊lam ^ (m j)⌋₊ ⌊lam * lam ^ (m j)⌋₊).card : ℝ) -
          (lam ^ (m j + 1) - lam ^ (m j))| ≤
        η * (lam ^ (m j + 1) - lam ^ (m j)) := fun j ↦ by
    have hMj : 1 ≤ lam ^ (m j) := (le_max_left _ _).trans (hm j)
    have hA_nn : 0 ≤ lam ^ (m j) := by linarith
    have hle_fl : ⌊lam ^ (m j)⌋₊ ≤ ⌊lam * lam ^ (m j)⌋₊ :=
      Nat.floor_mono (le_mul_of_one_le_left hA_nn hlam.le)
    have hcard_eq : ((Finset.Ioc ⌊lam ^ (m j)⌋₊ ⌊lam * lam ^ (m j)⌋₊).card : ℝ) =
        (⌊lam * lam ^ (m j)⌋₊ : ℝ) - (⌊lam ^ (m j)⌋₊ : ℝ) := by
      rw [Nat.card_Ioc, Nat.cast_sub hle_fl]
    have hpow_eq : lam ^ (m j + 1) - lam ^ (m j) = (lam - 1) * lam ^ (m j) := by
      rw [pow_succ']; ring
    have h1 : |((Finset.Ioc ⌊lam ^ (m j)⌋₊ ⌊lam * lam ^ (m j)⌋₊).card : ℝ) -
        (lam ^ (m j + 1) - lam ^ (m j))| ≤ 1 := by
      rw [hcard_eq, pow_succ', abs_le]
      have hfl1 := Nat.floor_le hA_nn
      have hlt1 := Nat.lt_floor_add_one (lam ^ (m j))
      have hfl2 : (⌊lam * lam ^ (m j)⌋₊ : ℝ) ≤ lam * lam ^ (m j) :=
        Nat.floor_le (mul_nonneg (by linarith) hA_nn)
      have hlt2 := Nat.lt_floor_add_one (lam * lam ^ (m j))
      constructor <;> linarith
    have h2 : 1 ≤ η * (lam ^ (m j + 1) - lam ^ (m j)) := by
      rw [hpow_eq, ← mul_assoc]
      have hdiv : 1 / (η * (lam - 1)) ≤ lam ^ (m j) := (le_max_right _ _).trans (hm j)
      exact (div_le_iff₀' (mul_pos hη_pos hlam1)).mp hdiv
    exact h1.trans h2
  exact (abs_prod_sub_prod_le hη_pos.le hy hxy).trans
    (mul_le_mul_of_nonneg_right hη_pow (Finset.prod_nonneg fun j _ ↦ hy j))

private lemma tendsto_volume_twoHeightRegion_scale_div {d : ℕ} (hd : 3 ≤ d) {c : ℝ}
    (hc : 0 < c) :
    Tendsto
      (fun X : ℝ ↦ volume.real (twoHeightRegion d (c * X)) /
        (alphaConst d * c ^ ((2 : ℝ) / d) * X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)))
      atTop (𝓝 1) := by
  have hbase := (tendsto_volume_twoHeightRegion_div hd).comp
    (tendsto_id.const_mul_atTop hc)
  have hlog : Tendsto (fun X : ℝ ↦ (Real.log (c * X) / Real.log X) ^ (d - 3))
      atTop (𝓝 1) := by
    have hratio : Tendsto (fun X : ℝ ↦ Real.log (c * X) / Real.log X) atTop (𝓝 1) := by
      have h0 : Tendsto (fun X : ℝ ↦ Real.log c / Real.log X + 1) atTop (𝓝 (0 + 1)) :=
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
      rw [zero_add] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
      have hX_pos : 0 < X := zero_lt_one.trans hX
      have hlogX : Real.log X ≠ 0 := (Real.log_pos hX).ne'
      rw [Real.log_mul hc.ne' hX_pos.ne', add_div, div_self hlogX]
    simpa using hratio.pow (d - 3)
  have hmul := hbase.mul hlog
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 (1 / c))] with X hX
  have hX1 : 1 < X := (le_max_left _ _).trans_lt hX
  have hcX1 : 1 < c * X := by
    have hinv : 1 / c < X := (le_max_right _ _).trans_lt hX
    exact (div_lt_iff₀' hc).mp hinv
  have ha_ne : alphaConst d ≠ 0 := (alphaConst_pos hd).ne'
  have hc_ne : c ^ ((2 : ℝ) / d) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have hX_ne : X ^ ((2 : ℝ) / d) ≠ 0 := (Real.rpow_pos_of_pos (zero_lt_one.trans hX1) _).ne'
  have hcX_ne : (c * X) ^ ((2 : ℝ) / d) ≠ 0 :=
    (Real.rpow_pos_of_pos (zero_lt_one.trans hcX1) _).ne'
  have hlogX_ne : Real.log X ≠ 0 := (Real.log_pos hX1).ne'
  have hlogcX_ne : Real.log (c * X) ≠ 0 := (Real.log_pos hcX1).ne'
  dsimp only [Function.comp_apply, id_eq]
  rw [Real.mul_rpow hc.le (zero_lt_one.trans hX1).le, div_pow]
  field_simp [ha_ne, hc_ne, hX_ne, hcX_ne, hlogX_ne, hlogcX_ne]

end BoxCoveringHelpers

section KernelAsymptoticsMain

private lemma squarefreeTupleBoxCount_eq_card_mulBox {d : ℕ} {lam X : ℝ} (hlam : 1 ≤ lam)
    (hX : 0 ≤ X) (m : Fin (d - 1) → ℕ)
    (hm_sub : mulBox d lam m ⊆ twoHeightRegion d X)
    [DecidablePred fun u : Fin (d - 1) → ℕ ↦
      WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ mulBox d lam m ∧ Squarefree (∏ j, u j)] :
    Nat.squarefreeTupleBoxCount (d - 1) (fun j ↦ lam ^ (m j)) lam =
      ((Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 1 ⌊X⌋₊).filter
        fun u : Fin (d - 1) → ℕ ↦ WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ mulBox d lam m ∧
          Squarefree (∏ j, u j)).card := by
  classical
  let A : Fin (d - 1) → ℝ := fun j ↦ lam ^ (m j)
  have hA_nn : ∀ j, 0 ≤ A j := fun j ↦ pow_nonneg (by linarith) _
  let U_box := (Fintype.piFinset fun j : Fin (d - 1) ↦ Finset.Ioc ⌊A j⌋₊ ⌊lam * A j⌋₊).filter
    fun u ↦ Squarefree (∏ j, u j)
  let U_big := (Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 1 ⌊X⌋₊).filter
    fun u : Fin (d - 1) → ℕ ↦ WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ mulBox d lam m ∧
      Squarefree (∏ j, u j)
  rw [Nat.squarefreeTupleBoxCount_eq_card_filter_piFinset hA_nn]
  have hcard : U_box.card = U_big.card := congrArg Finset.card (Finset.ext fun u ↦ by
    simp only [U_box, U_big, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ioc,
      Finset.mem_Icc, mem_mulBox_iff]
    constructor
    · rintro ⟨hu, hsq⟩
      have hmul : ∀ j, lam ^ (m j) < (u j : ℝ) ∧ (u j : ℝ) ≤ lam ^ (m j + 1) := fun j ↦ by
        have hlamA : 0 ≤ lam * A j := mul_nonneg (by linarith) (hA_nn j)
        have h1 : A j < (u j : ℝ) := (Nat.floor_lt (hA_nn j)).mp (hu j).1
        have h2 : (u j : ℝ) ≤ lam * A j := (Nat.le_floor_iff hlamA).mp (hu j).2
        simpa [A, pow_succ'] using ⟨h1, h2⟩
      have hx_R : WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X := hm_sub hmul
      refine ⟨fun j ↦ ?_, hmul, hsq⟩
      have hu1 : 1 ≤ u j := Nat.one_le_cast.mp (mem_twoHeightRegion_iff.mp hx_R |>.1 j)
      have huX : u j ≤ ⌊X⌋₊ :=
        (Nat.le_floor_iff hX).mpr (by simpa [PiLp.toLp_apply] using
          mem_twoHeightRegion_coord_le_X hx_R j)
      exact ⟨hu1, huX⟩
    · rintro ⟨_, hmul, hsq⟩
      refine ⟨fun j ↦ ?_, hsq⟩
      have h1 : ⌊A j⌋₊ < u j := (Nat.floor_lt (hA_nn j)).mpr (hmul j).1
      have h2 : u j ≤ ⌊lam * A j⌋₊ := by
        have hle : (u j : ℝ) ≤ lam * A j := by
          simpa [A, pow_succ'] using (hmul j).2
        exact (Nat.le_floor_iff (mul_nonneg (by linarith) (hA_nn j))).mpr hle
      exact ⟨h1, h2⟩)
  exact hcard.trans (congrArg Finset.card (Finset.ext fun _ ↦ Iff.rfl))

private noncomputable def hitMulBoxes (d : ℕ) (lam ε X : ℝ) : Finset (Fin (d - 1) → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 0 ⌈Real.logb lam X⌉₊).filter
    fun m ↦ (mulBox d lam m ∩ centralTwoHeightRegion d ε X).Nonempty

private noncomputable def innerMulBoxes (d : ℕ) (lam ε X : ℝ) :
    Finset (Fin (d - 1) → ℕ) := by
  classical
  exact (hitMulBoxes d lam ε X).filter fun m ↦ mulBox d lam m ⊆ centralTwoHeightRegion d ε X

private lemma mem_hitMulBoxes_iff {d : ℕ} {lam ε X : ℝ} {m : Fin (d - 1) → ℕ} :
    m ∈ hitMulBoxes d lam ε X ↔
      (∀ j : Fin (d - 1), m j ≤ ⌈Real.logb lam X⌉₊) ∧
        (mulBox d lam m ∩ centralTwoHeightRegion d ε X).Nonempty := by
  classical
  rw [hitMulBoxes, Finset.mem_filter, Fintype.mem_piFinset]
  simp [Finset.mem_Icc]

private lemma mem_innerMulBoxes_iff {d : ℕ} {lam ε X : ℝ} {m : Fin (d - 1) → ℕ} :
    m ∈ innerMulBoxes d lam ε X ↔
      m ∈ hitMulBoxes d lam ε X ∧ mulBox d lam m ⊆ centralTwoHeightRegion d ε X := by
  classical
  rw [innerMulBoxes, Finset.mem_filter]

private lemma innerMulBoxes_subset_hitMulBoxes (d : ℕ) (lam ε X : ℝ) :
    innerMulBoxes d lam ε X ⊆ hitMulBoxes d lam ε X :=
  fun _ hm ↦ (mem_innerMulBoxes_iff.mp hm).1

private lemma central_count_bounds {d : ℕ} (hd : 3 ≤ d) {lam ε X : ℝ} (hlam : 1 < lam)
    (hε : 0 < ε) (hX : 1 < X) :
    let G := hitMulBoxes d lam ε X
    let I := innerMulBoxes d lam ε X
    let S_box : (Fin (d - 1) → ℕ) → ℝ :=
      fun m ↦ (Nat.squarefreeTupleBoxCount (d - 1) (fun j ↦ lam ^ (m j)) lam : ℝ)
    let N_box : (Fin (d - 1) → ℕ) → ℝ := fun m ↦
      ∏ j : Fin (d - 1), ((Finset.Ioc ⌊lam ^ (m j)⌋₊ ⌊lam * lam ^ (m j)⌋₊).card : ℝ)
    let V_box : (Fin (d - 1) → ℕ) → ℝ := fun m ↦ volume.real (mulBox d lam m)
    (∑ m ∈ I, S_box m) ≤ (boundedPairKernelCount d X : ℝ) ∧
    (boundedPairKernelCount d X : ℝ) ≤ (∑ m ∈ I, S_box m) +
      (∑ m ∈ G \ I, N_box m) + (smallCoordTwoHeightIntCount d ε X : ℝ) ∧
    (∑ m ∈ I, V_box m) ≤ volume.real (twoHeightRegion d X) ∧
    volume.real (twoHeightRegion d X) ≤ (∑ m ∈ I, V_box m) + (∑ m ∈ G \ I, V_box m) +
      smallCoordTwoHeightVolume d ε X := by
  classical
  intro G I S_box N_box V_box
  let U_all := (Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 1 ⌊X⌋₊).filter
    fun u : Fin (d - 1) → ℕ ↦ WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X ∧
      Squarefree (∏ j, u j)
  let U_cen := U_all.filter
    fun u ↦ WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ centralTwoHeightRegion d ε X
  let U_small := (Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 1 ⌊X⌋₊).filter
    fun u : Fin (d - 1) → ℕ ↦ WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ smallCoordTwoHeightRegion d ε X
  have hK_eq : boundedPairKernelCount d X = U_all.card :=
    boundedPairKernelCount_eq_card_twoHeightRegion hd (by linarith)
  have hN_eq : smallCoordTwoHeightIntCount d ε X = U_small.card :=
    smallCoordTwoHeightIntCount_def d ε X
  have hcen_le_K : U_cen.card ≤ U_all.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hK_le_cen : U_all.card ≤ U_cen.card + U_small.card := by
    have hsub : U_all ⊆ U_cen ∪ U_small := fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨hu_box, hxR, hsq⟩
      by_cases hxc : WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ centralTwoHeightRegion d ε X
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hxc⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu_box, ?_⟩)
        have hxs : WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈
            twoHeightRegion d X \ centralTwoHeightRegion d ε X := ⟨hxR, hxc⟩
        rw [centralTwoHeightRegion_eq_sdiff, sdiff_sdiff_eq_self
          (smallCoordTwoHeightRegion_subset_twoHeightRegion d ε X)] at hxs
        exact hxs
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le U_cen U_small)
  let U_box : (Fin (d - 1) → ℕ) → Finset (Fin (d - 1) → ℕ) := fun m ↦
    (Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 1 ⌊X⌋₊).filter
      fun u : Fin (d - 1) → ℕ ↦ WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ mulBox d lam m ∧
        Squarefree (∏ j, u j)
  have hS_box_eq_I : ∀ m ∈ I,
      Nat.squarefreeTupleBoxCount (d - 1) (fun j ↦ lam ^ (m j)) lam = (U_box m).card := by
    intro m hm
    have hsub_cen := (mem_innerMulBoxes_iff.mp hm).2
    exact squarefreeTupleBoxCount_eq_card_mulBox (d := d) hlam.le (by linarith) m
      (hsub_cen.trans (centralTwoHeightRegion_subset_twoHeightRegion d ε X))
  have hdisj_U : (I : Set (Fin (d - 1) → ℕ)).PairwiseDisjoint U_box := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    have hm₁ := (Finset.mem_filter.mp hu₁).2.1
    have hm₂ := (Finset.mem_filter.mp hu₂).2.1
    exact Set.disjoint_left.mp
      (pairwiseDisjoint_mulBox hlam (Set.mem_univ m₁) (Set.mem_univ m₂) hne) hm₁ hm₂
  have hI_le_cen : (∑ m ∈ I, S_box m) ≤ (U_cen.card : ℝ) := by
    have hbi_sub : I.biUnion U_box ⊆ U_cen := fun u hu ↦ by
      rcases Finset.mem_biUnion.mp hu with ⟨m, hmI, hum⟩
      rcases Finset.mem_filter.mp hum with ⟨hu_pi, hmu, hsq⟩
      have hxc := (mem_innerMulBoxes_iff.mp hmI).2 hmu
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hu_pi, hxc.1, hsq⟩, hxc⟩
    have hnat : (∑ m ∈ I, (U_box m).card) ≤ U_cen.card := by
      rw [← Finset.card_biUnion hdisj_U]; exact Finset.card_le_card hbi_sub
    have hsum_eq : (∑ m ∈ I, S_box m) = ((∑ m ∈ I, (U_box m).card : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun m hm ↦ congrArg (Nat.cast (R := ℝ)) (hS_box_eq_I m hm)
    exact hsum_eq ▸ by exact_mod_cast hnat
  have hS_le_N : ∀ m, S_box m ≤ N_box m := fun m ↦ by
    have hA_nn : ∀ j, 0 ≤ lam ^ (m j) := fun j ↦ pow_nonneg (by linarith) _
    dsimp only [S_box, N_box]
    rw [Nat.squarefreeTupleBoxCount_eq_card_filter_piFinset hA_nn, ← Nat.cast_prod,
      ← Fintype.card_piFinset]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hcen_le_G : (U_cen.card : ℝ) ≤ ∑ m ∈ G, S_box m := by
    let B_m : (Fin (d - 1) → ℕ) → Finset (Fin (d - 1) → ℕ) := fun m ↦
      (Fintype.piFinset fun j : Fin (d - 1) ↦
        Finset.Ioc ⌊lam ^ (m j)⌋₊ ⌊lam * lam ^ (m j)⌋₊).filter
        fun u ↦ Squarefree (∏ j, u j)
    have hB_card : ∀ m, ((B_m m).card : ℝ) = S_box m := fun m ↦ by
      dsimp only [S_box, B_m]
      rw [Nat.squarefreeTupleBoxCount_eq_card_filter_piFinset
        (fun j ↦ pow_nonneg (by linarith) _)]
    have hsub_G : U_cen ⊆ G.biUnion B_m := fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨hu_all, hxc⟩
      have hsq := (Finset.mem_filter.mp hu_all).2.2
      obtain ⟨m, hmAll, hxm⟩ := exists_mulBox_mem_of_mem_central hlam hε hX hxc
      have hm_le : ∀ j, m j ≤ ⌈Real.logb lam X⌉₊ := fun j ↦
        (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hmAll j)).2
      refine Finset.mem_biUnion.mpr ⟨m, mem_hitMulBoxes_iff.mpr ⟨hm_le, ⟨_, hxm, hxc⟩⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Ioc.mpr ?_, hsq⟩
      have hA_nn : 0 ≤ lam ^ (m j) := pow_nonneg (by linarith) _
      have h1 : lam ^ (m j) < (u j : ℝ) := (hxm j).1
      have h2 : (u j : ℝ) ≤ lam * lam ^ (m j) := by
        simpa [pow_succ'] using (hxm j).2
      exact ⟨(Nat.floor_lt hA_nn).mpr h1,
        (Nat.le_floor_iff (mul_nonneg (by linarith) hA_nn)).mpr h2⟩
    have hnat : U_cen.card ≤ ∑ m ∈ G, (B_m m).card :=
      (Finset.card_le_card hsub_G).trans Finset.card_biUnion_le
    calc (U_cen.card : ℝ) ≤ ((∑ m ∈ G, (B_m m).card : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = ∑ m ∈ G, S_box m := by
          rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun m _ ↦ hB_card m
  have hsum_G : ∑ m ∈ G, S_box m = (∑ m ∈ I, S_box m) + ∑ m ∈ G \ I, S_box m := by
    rw [← Finset.sum_sdiff (innerMulBoxes_subset_hitMulBoxes d lam ε X), add_comm]
  have hGI_le_N : ∑ m ∈ G \ I, S_box m ≤ ∑ m ∈ G \ I, N_box m :=
    Finset.sum_le_sum fun m _ ↦ hS_le_N m
  have hdisj_G : (G : Set (Fin (d - 1) → ℕ)).PairwiseDisjoint (mulBox d lam) :=
    (pairwiseDisjoint_mulBox hlam).subset (Set.subset_univ _)
  have hvol_I : (∑ m ∈ I, V_box m) ≤ volume.real (twoHeightRegion d X) := by
    have hsub : (⋃ m ∈ I, mulBox d lam m) ⊆ twoHeightRegion d X := by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨m, hmI, hxm⟩
      exact (mem_innerMulBoxes_iff.mp hmI).2 hxm |>.1
    have hbi := MeasureTheory.measureReal_biUnion_finset (μ := volume)
      (hdisj_G.subset (innerMulBoxes_subset_hitMulBoxes d lam ε X))
      (fun m _ ↦ measurableSet_mulBox d lam m) (fun m _ ↦ mulBox_volume_ne_top d lam m)
    rw [← hbi]
    exact MeasureTheory.measureReal_mono hsub (volume_twoHeightRegion_ne_top d X)
  have hvol_R_le : volume.real (twoHeightRegion d X) ≤
      (∑ m ∈ I, V_box m) + (∑ m ∈ G \ I, V_box m) + smallCoordTwoHeightVolume d ε X := by
    have hcen_sub : centralTwoHeightRegion d ε X ⊆ ⋃ m ∈ G, mulBox d lam m := by
      intro x hx
      obtain ⟨m, hmAll, hxm⟩ := exists_mulBox_mem_of_mem_central hlam hε hX hx
      have hm_le : ∀ j, m j ≤ ⌈Real.logb lam X⌉₊ := fun j ↦
        (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hmAll j)).2
      exact Set.mem_iUnion₂.mpr ⟨m, mem_hitMulBoxes_iff.mpr ⟨hm_le, ⟨x, hxm, hx⟩⟩, hxm⟩
    have hR_sub : twoHeightRegion d X ⊆
        (⋃ m ∈ G, mulBox d lam m) ∪ smallCoordTwoHeightRegion d ε X := by
      intro x hx
      by_cases hxc : x ∈ centralTwoHeightRegion d ε X
      · exact Or.inl (hcen_sub hxc)
      · have hxs : x ∈ twoHeightRegion d X \ centralTwoHeightRegion d ε X := ⟨hx, hxc⟩
        rw [centralTwoHeightRegion_eq_sdiff, sdiff_sdiff_eq_self
          (smallCoordTwoHeightRegion_subset_twoHeightRegion d ε X)] at hxs
        exact Or.inr hxs
    have hfin_G : volume (⋃ m ∈ G, mulBox d lam m) ≠ ⊤ :=
      (measure_biUnion_lt_top G.finite_toSet
        fun m _ ↦ lt_top_iff_ne_top.mpr (mulBox_volume_ne_top d lam m)).ne
    have hfin_small : volume (smallCoordTwoHeightRegion d ε X) ≠ ⊤ :=
      ne_top_of_le_ne_top (volume_twoHeightRegion_ne_top d X)
        (measure_mono (smallCoordTwoHeightRegion_subset_twoHeightRegion d ε X))
    have hbi := MeasureTheory.measureReal_biUnion_finset (μ := volume) hdisj_G
      (fun m _ ↦ measurableSet_mulBox d lam m) (fun m _ ↦ mulBox_volume_ne_top d lam m)
    have hG_split : ∑ m ∈ G, V_box m = (∑ m ∈ I, V_box m) + ∑ m ∈ G \ I, V_box m := by
      rw [← Finset.sum_sdiff (innerMulBoxes_subset_hitMulBoxes d lam ε X), add_comm]
    calc volume.real (twoHeightRegion d X)
        ≤ volume.real ((⋃ m ∈ G, mulBox d lam m) ∪ smallCoordTwoHeightRegion d ε X) :=
          MeasureTheory.measureReal_mono hR_sub (measure_union_ne_top hfin_G hfin_small)
      _ ≤ volume.real (⋃ m ∈ G, mulBox d lam m) +
            volume.real (smallCoordTwoHeightRegion d ε X) :=
          MeasureTheory.measureReal_union_le _ _
      _ = (∑ m ∈ I, V_box m) + (∑ m ∈ G \ I, V_box m) + smallCoordTwoHeightVolume d ε X := by
          rw [hbi, hG_split, smallCoordTwoHeightVolume_def]
  refine ⟨?_, ?_, hvol_I, hvol_R_le⟩
  · rw [hK_eq]
    exact hI_le_cen.trans (by exact_mod_cast hcen_le_K)
  · rw [hK_eq, hN_eq]
    have h1 : (U_all.card : ℝ) ≤ (U_cen.card : ℝ) + (U_small.card : ℝ) := by
      exact_mod_cast hK_le_cen
    linarith [hcen_le_G, hsum_G, hGI_le_N]

/-- Difference form of Proposition 4.3:
$K_d(X) - \Delta_{d-1} \mathrm{vol}(\mathcal{R}_d(X)) = o(X^{2/d} (\log X)^{d-3})$. -/
theorem tendsto_boundedPairKernelCount_sub_mul_volume_div {d : ℕ} (hd : 3 ≤ d) :
    Tendsto
      (fun X : ℝ ↦ ((boundedPairKernelCount d X : ℝ) -
        EulerProduct.squarefreeBoxDelta (d - 1) * volume.real (twoHeightRegion d X)) /
        (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  classical
  intro δ hδ
  set Δ : ℝ := EulerProduct.squarefreeBoxDelta (d - 1)
  set α : ℝ := alphaConst d
  set M_d : ℕ := twoHeightExpSum d
  let e : ℝ := (2 : ℝ) * (M_d : ℝ) / (d : ℝ)
  have hΔ_pos : 0 < Δ := EulerProduct.squarefreeBoxDelta_pos (d - 1)
  have hα_pos : 0 < α := alphaConst_pos hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have he_pos : 0 < e := div_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr (twoHeightExpSum_pos hd)))
    hd_pos
  have hcont_lam : ContinuousAt (fun t : ℝ ↦ (2 + Δ) * α * (t ^ e - t ^ (-e))) 1 := by
    have h1 : ContinuousAt (fun t : ℝ ↦ t ^ e) 1 :=
      Real.continuousAt_rpow_const 1 e (Or.inl one_ne_zero)
    have h2 : ContinuousAt (fun t : ℝ ↦ t ^ (-e)) 1 :=
      Real.continuousAt_rpow_const 1 (-e) (Or.inl one_ne_zero)
    exact (continuousAt_const.mul (h1.sub h2))
  have h0_lam : (2 + Δ) * α * ((1 : ℝ) ^ e - (1 : ℝ) ^ (-e)) = 0 := by simp
  obtain ⟨r_lam, hr_lam, hr_lam_ball⟩ :=
    Metric.tendsto_nhds_nhds.mp (h0_lam ▸ hcont_lam.tendsto) (δ / 8) (by positivity)
  let η : ℝ := min (1 / 2) (r_lam / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hr_lam)
  let lam : ℝ := 1 + η
  have hlam : 1 < lam := by linarith
  have hlam_shell : (2 + Δ) * α * (lam ^ e - lam ^ (-e)) < δ / 8 := by
    have hball := hr_lam_ball (by
      rw [Real.dist_eq, show lam - 1 = η by ring, abs_of_pos hη_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hr_lam))
    have hnn : 0 ≤ lam ^ e - lam ^ (-e) := by
      have h1 : lam ^ (-e) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlam.le (by linarith)
      have h2 : 1 ≤ lam ^ e := Real.one_le_rpow hlam.le he_pos.le
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) hnn)] at hball
    exact hball
  let δ₁ : ℝ := δ / (16 * (2 + Δ) * (lam ^ e + 1))
  have hδ₁_pos : 0 < δ₁ := by positivity
  obtain ⟨ε₀, hε₀_pos, hsmall_ev⟩ := eventually_smallCoordTwoHeight_lt hd hδ₁_pos
  let ε : ℝ := min (ε₀ / 3) (1 / 6)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_mem : ε ∈ Ioo (0 : ℝ) ε₀ :=
    ⟨hε_pos, (min_le_left _ _).trans_lt (by linarith)⟩
  have h2ε_mem : 2 * ε ∈ Ioo (0 : ℝ) ε₀ :=
    ⟨by linarith, lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two)
      (by linarith)⟩
  let τ_sieve : ℝ := min (1 / 2) (δ / (32 * α))
  let τ_vol : ℝ := min (1 / 2) (δ / (32 * α * (1 + Δ)))
  have hτ_sieve_pos : 0 < τ_sieve := lt_min (by norm_num) (by positivity)
  have hτ_vol_pos : 0 < τ_vol := lt_min (by norm_num) (by positivity)
  obtain ⟨M_sieve, hM_sieve_pos, hbox_sieve⟩ := boxSieve_twoHeight hd hlam τ_sieve hτ_sieve_pos
  obtain ⟨M_vol, hM_vol_pos, hbox_vol⟩ := exists_box_card_sub_volume_le (d := d) hlam hτ_vol_pos
  let c_lam : ℝ := lam ^ M_d
  have hc_pos : 0 < c_lam := pow_pos (by linarith) _
  have hc_rpow : c_lam ^ ((2 : ℝ) / d) = lam ^ e := by
    dsimp only [c_lam, e]
    rw [← Real.rpow_natCast lam M_d, ← Real.rpow_mul (by linarith)]
    congr 1; ring
  have hc_inv_rpow : c_lam⁻¹ ^ ((2 : ℝ) / d) = lam ^ (-e) := by
    dsimp only [c_lam, e]
    rw [Real.inv_rpow (pow_nonneg (by linarith) _), ← Real.rpow_natCast lam M_d,
      ← Real.rpow_mul (by linarith), ← Real.rpow_neg (by linarith)]
    congr 1; ring
  have hvol_main := (tendsto_volume_twoHeightRegion_div hd).eventually
    (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hscale_up := tendsto_volume_twoHeightRegion_scale_div hd hc_pos
  have hscale_lo := tendsto_volume_twoHeightRegion_scale_div hd (inv_pos.mpr hc_pos)
  have hshell_lim : Tendsto
      (fun X : ℝ ↦ (volume.real (twoHeightRegion d (X * c_lam)) -
          volume.real (twoHeightRegion d (X / c_lam))) /
        (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)))
      atTop (𝓝 (α * (lam ^ e - lam ^ (-e)))) := by
    have hsub := ((hscale_up.const_mul (α * lam ^ e)).sub
      (hscale_lo.const_mul (α * lam ^ (-e))))
    have hlim_eq : α * lam ^ e * 1 - α * lam ^ (-e) * 1 = α * (lam ^ e - lam ^ (-e)) := by ring
    rw [hlim_eq] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    have hX_pow : X ^ ((2 : ℝ) / d) ≠ 0 :=
      (Real.rpow_pos_of_pos (zero_lt_one.trans hX) _).ne'
    have hlog_pow : (Real.log X) ^ (d - 3) ≠ 0 := pow_ne_zero _ (Real.log_pos hX).ne'
    dsimp only [α]
    rw [mul_comm X c_lam, div_eq_mul_inv X c_lam, mul_comm X c_lam⁻¹, hc_rpow, hc_inv_rpow]
    field_simp [(alphaConst_pos hd).ne', (Real.rpow_pos_of_pos (by linarith : 0 < lam) e).ne',
      (Real.rpow_pos_of_pos (by linarith : 0 < lam) (-e)).ne', hX_pow, hlog_pow]
  have hshell_ev := hshell_lim.eventually
    (gt_mem_nhds (lt_add_of_pos_right _ (by positivity : 0 < δ / (16 * (2 + Δ)))))
  have hQ_scale_lim : Tendsto
      (fun X : ℝ ↦ ((X * c_lam) ^ ((2 : ℝ) / d) * (Real.log (X * c_lam)) ^ (d - 3)) /
        (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)))
      atTop (𝓝 (lam ^ e)) := by
    have hlog : Tendsto (fun X : ℝ ↦ (Real.log (X * c_lam) / Real.log X) ^ (d - 3))
        atTop (𝓝 1) := by
      have hratio : Tendsto (fun X : ℝ ↦ Real.log (X * c_lam) / Real.log X) atTop (𝓝 1) := by
        have h0 : Tendsto (fun X : ℝ ↦ 1 + Real.log c_lam / Real.log X) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
        rw [add_zero] at h0
        refine h0.congr' ?_
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
        have hX_pos : 0 < X := zero_lt_one.trans hX
        have hlogX : Real.log X ≠ 0 := (Real.log_pos hX).ne'
        rw [Real.log_mul hX_pos.ne' hc_pos.ne', add_div, div_self hlogX]
      simpa using hratio.pow (d - 3)
    have hlim := (tendsto_const_nhds (x := lam ^ e)).mul hlog
    rw [mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    have hX_pos : 0 < X := zero_lt_one.trans hX
    have hX_pow : X ^ ((2 : ℝ) / d) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
    have hlog_pow : (Real.log X) ^ (d - 3) ≠ 0 := pow_ne_zero _ (Real.log_pos hX).ne'
    rw [Real.mul_rpow hX_pos.le hc_pos.le, hc_rpow, div_pow]
    field_simp [hX_pow, hlog_pow]
  have hQ_scale_ev := hQ_scale_lim.eventually
    (gt_mem_nhds (lt_mul_of_one_lt_right (Real.rpow_pos_of_pos (by linarith) e)
      (by norm_num : (1 : ℝ) < 2)))
  have hlam_pos : 0 < lam := by linarith
  have hXε_lam : ∀ᶠ X : ℝ in atTop, lam ≤ X ^ ε :=
    (tendsto_rpow_atTop hε_pos).eventually (eventually_ge_atTop lam)
  have hXε_M : ∀ᶠ X : ℝ in atTop, max M_sieve M_vol ≤ X ^ ε / lam :=
    ((tendsto_rpow_atTop hε_pos).atTop_div_const hlam_pos).eventually
      (eventually_ge_atTop (max M_sieve M_vol))
  have hsmall_ε := hsmall_ev ε hε_mem
  have hsmall_2ε := (tendsto_id.atTop_mul_const hc_pos).eventually (hsmall_ev (2 * ε) h2ε_mem)
  have hAll_ev : ∀ᶠ X : ℝ in atTop,
      (1 < X ∧ lam ≤ X ^ ε ∧ max M_sieve M_vol ≤ X ^ ε / lam) ∧
      volume.real (twoHeightRegion d X) /
          (α * X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) < 2 ∧
      (volume.real (twoHeightRegion d (X * c_lam)) -
          volume.real (twoHeightRegion d (X / c_lam))) /
          (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) <
        α * (lam ^ e - lam ^ (-e)) + δ / (16 * (2 + Δ)) ∧
      ((X * c_lam) ^ ((2 : ℝ) / d) * (Real.log (X * c_lam)) ^ (d - 3)) /
          (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) < 2 * lam ^ e ∧
      (smallCoordTwoHeightVolume d ε X < δ₁ * X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3) ∧
        (smallCoordTwoHeightIntCount d ε X : ℝ) <
          δ₁ * X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) ∧
      smallCoordTwoHeightVolume d (2 * ε) (X * c_lam) <
        δ₁ * (X * c_lam) ^ ((2 : ℝ) / d) * (Real.log (X * c_lam)) ^ (d - 3) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hXε_lam, hXε_M, hvol_main, hshell_ev,
      hQ_scale_ev, hsmall_ε, hsmall_2ε] with X hX1 hlamX hMX hvol hsh hQs hs1 hs2
    exact ⟨⟨hX1, hlamX, hMX⟩, hvol, hsh, hQs.trans_eq (mul_comm _ _), hs1, hs2.1⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hAll_ev
  refine ⟨X₀, fun X hX ↦ ?_⟩
  rcases hX₀ X hX with ⟨⟨hX1, hlamX, hMX⟩, hvol_lt, hsh_lt, hQs_lt, ⟨hVε, hNε⟩, hV2ε⟩
  have hQ_pos : 0 < X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3) :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hX1) _) (pow_pos (Real.log_pos hX1) _)
  let G := hitMulBoxes d lam ε X
  let I := innerMulBoxes d lam ε X
  let S_box : (Fin (d - 1) → ℕ) → ℝ :=
    fun m ↦ (Nat.squarefreeTupleBoxCount (d - 1) (fun j ↦ lam ^ (m j)) lam : ℝ)
  let N_box : (Fin (d - 1) → ℕ) → ℝ := fun m ↦
    ∏ j : Fin (d - 1), ((Finset.Ioc ⌊lam ^ (m j)⌋₊ ⌊lam * lam ^ (m j)⌋₊).card : ℝ)
  let V_box : (Fin (d - 1) → ℕ) → ℝ := fun m ↦ volume.real (mulBox d lam m)
  obtain ⟨hK_lo, hK_hi, hV_lo, hV_hi⟩ := central_count_bounds hd hlam hε_pos hX1
  have hG_sieve : ∀ m ∈ G,
      |S_box m - Δ * N_box m| ≤ τ_sieve * N_box m ∧ |N_box m - V_box m| ≤ τ_vol * V_box m := by
    intro m hm
    obtain ⟨x₀, hx₀_box, hx₀_cen⟩ := (mem_hitMulBoxes_iff.mp hm).2
    have hlow : ∀ j, max M_sieve M_vol ≤ lam ^ (m j) := fun j ↦
      hMX.trans (mulBox_lower_endpoint_ge hlam hx₀_box hx₀_cen j)
    refine ⟨hbox_sieve (fun j ↦ lam ^ (m j)) fun j ↦ (le_max_left _ _).trans (hlow j),
      hbox_vol m fun j ↦ (le_max_right _ _).trans (hlow j)⟩
  have hV_nn : ∀ m, 0 ≤ V_box m := fun _ ↦ ENNReal.toReal_nonneg
  have hN_le_GI : ∑ m ∈ G \ I, N_box m ≤ (1 + τ_vol) * ∑ m ∈ G \ I, V_box m := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hvol_m := (hG_sieve m (Finset.mem_sdiff.mp hm).1).2
    linarith [(abs_le.mp hvol_m).2]
  have hI_err : |(∑ m ∈ I, S_box m) - Δ * ∑ m ∈ I, V_box m| ≤
      (τ_sieve * (1 + τ_vol) + Δ * τ_vol) * volume.real (twoHeightRegion d X) := by
    have hterm : ∀ m ∈ I, |S_box m - Δ * V_box m| ≤
        (τ_sieve * (1 + τ_vol) + Δ * τ_vol) * V_box m := fun m hm ↦ by
      obtain ⟨hs, hv⟩ := hG_sieve m (mem_innerMulBoxes_iff.mp hm).1
      have hN_nn : 0 ≤ N_box m := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hN_le : N_box m ≤ (1 + τ_vol) * V_box m := by linarith [(abs_le.mp hv).2]
      calc |S_box m - Δ * V_box m|
          = |(S_box m - Δ * N_box m) + Δ * (N_box m - V_box m)| := by ring_nf
        _ ≤ |S_box m - Δ * N_box m| + |Δ * (N_box m - V_box m)| := abs_add_le _ _
        _ = |S_box m - Δ * N_box m| + Δ * |N_box m - V_box m| := by
            rw [abs_mul, abs_of_pos hΔ_pos]
        _ ≤ τ_sieve * N_box m + Δ * (τ_vol * V_box m) := add_le_add hs
            (mul_le_mul_of_nonneg_left hv hΔ_pos.le)
        _ ≤ τ_sieve * ((1 + τ_vol) * V_box m) + Δ * (τ_vol * V_box m) :=
            add_le_add (mul_le_mul_of_nonneg_left hN_le hτ_sieve_pos.le) le_rfl
        _ = (τ_sieve * (1 + τ_vol) + Δ * τ_vol) * V_box m := by ring
    calc |(∑ m ∈ I, S_box m) - Δ * ∑ m ∈ I, V_box m|
        = |∑ m ∈ I, (S_box m - Δ * V_box m)| := by
          rw [Finset.mul_sum, Finset.sum_sub_distrib]
      _ ≤ ∑ m ∈ I, |S_box m - Δ * V_box m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ I, (τ_sieve * (1 + τ_vol) + Δ * τ_vol) * V_box m := Finset.sum_le_sum hterm
      _ = (τ_sieve * (1 + τ_vol) + Δ * τ_vol) * ∑ m ∈ I, V_box m := (Finset.mul_sum _ _ _).symm
      _ ≤ (τ_sieve * (1 + τ_vol) + Δ * τ_vol) * volume.real (twoHeightRegion d X) :=
          mul_le_mul_of_nonneg_left hV_lo (by positivity)
  have hGI_vol_le : ∑ m ∈ G \ I, V_box m ≤
      (volume.real (twoHeightRegion d (X * c_lam)) -
        volume.real (twoHeightRegion d (X / c_lam))) +
      smallCoordTwoHeightVolume d (2 * ε) (X * c_lam) := by
    have hdisj_GI : (↑(G \ I) : Set (Fin (d - 1) → ℕ)).PairwiseDisjoint (mulBox d lam) :=
      (pairwiseDisjoint_mulBox hlam).subset (Set.subset_univ _)
    have hbi := MeasureTheory.measureReal_biUnion_finset (μ := volume) hdisj_GI
      (fun m _ ↦ measurableSet_mulBox d lam m) (fun m _ ↦ mulBox_volume_ne_top d lam m)
    have hsub_union : (⋃ m ∈ G \ I, mulBox d lam m) ⊆
        (twoHeightRegion d (X * c_lam) \ twoHeightRegion d (X / c_lam)) ∪
        smallCoordTwoHeightRegion d (2 * ε) (X * c_lam) := by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨m, hm, hxm⟩
      rcases Finset.mem_sdiff.mp hm with ⟨hmG, hmI⟩
      have hnot_sub : ¬ mulBox d lam m ⊆ centralTwoHeightRegion d ε X :=
        fun hsub ↦ hmI (mem_innerMulBoxes_iff.mpr ⟨hmG, hsub⟩)
      exact boundary_mulBox_subset hlam hε_pos (by linarith) hlamX
        (mem_hitMulBoxes_iff.mp hmG).2 hnot_sub hxm
    have hfin_sh : volume (twoHeightRegion d (X * c_lam) \ twoHeightRegion d (X / c_lam)) ≠ ⊤ :=
      ne_top_of_le_ne_top (volume_twoHeightRegion_ne_top d (X * c_lam)) (measure_mono sdiff_subset)
    have hfin_sm : volume (smallCoordTwoHeightRegion d (2 * ε) (X * c_lam)) ≠ ⊤ :=
      ne_top_of_le_ne_top (volume_twoHeightRegion_ne_top d (X * c_lam))
        (measure_mono (smallCoordTwoHeightRegion_subset_twoHeightRegion d (2 * ε) (X * c_lam)))
    have hlo_sub_hi : twoHeightRegion d (X / c_lam) ⊆ twoHeightRegion d (X * c_lam) := by
      intro x hx
      rw [mem_twoHeightRegion_iff] at hx ⊢
      have hdiv_le_mul : X / c_lam ≤ X * c_lam := by
        have h1 : X / c_lam ≤ X := div_le_self (by linarith) (one_le_pow₀ hlam.le)
        have h2 : X ≤ X * c_lam := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hlam.le)
        exact h1.trans h2
      exact ⟨hx.1, hx.2.1.trans hdiv_le_mul, hx.2.2.trans hdiv_le_mul⟩
    calc ∑ m ∈ G \ I, V_box m
        = volume.real (⋃ m ∈ G \ I, mulBox d lam m) := hbi.symm
      _ ≤ volume.real ((twoHeightRegion d (X * c_lam) \ twoHeightRegion d (X / c_lam)) ∪
            smallCoordTwoHeightRegion d (2 * ε) (X * c_lam)) :=
          MeasureTheory.measureReal_mono hsub_union (measure_union_ne_top hfin_sh hfin_sm)
      _ ≤ volume.real (twoHeightRegion d (X * c_lam) \ twoHeightRegion d (X / c_lam)) +
            volume.real (smallCoordTwoHeightRegion d (2 * ε) (X * c_lam)) :=
          MeasureTheory.measureReal_union_le _ _
      _ = (volume.real (twoHeightRegion d (X * c_lam)) -
            volume.real (twoHeightRegion d (X / c_lam))) +
            smallCoordTwoHeightVolume d (2 * ε) (X * c_lam) := by
          rw [MeasureTheory.measureReal_sdiff hlo_sub_hi
            (measurableSet_twoHeightRegion d (X / c_lam))
            (volume_twoHeightRegion_ne_top d (X * c_lam)), smallCoordTwoHeightVolume_def]
  have hmain_abs : |(boundedPairKernelCount d X : ℝ) - Δ * volume.real (twoHeightRegion d X)| ≤
      (τ_sieve * (1 + τ_vol) + Δ * τ_vol) * volume.real (twoHeightRegion d X) +
        (1 + τ_vol + Δ) * ∑ m ∈ G \ I, V_box m +
        (smallCoordTwoHeightIntCount d ε X : ℝ) + Δ * smallCoordTwoHeightVolume d ε X := by
    have hV_GI_nn : 0 ≤ ∑ m ∈ G \ I, V_box m := Finset.sum_nonneg fun m _ ↦ hV_nn m
    have hsm_V_nn : 0 ≤ smallCoordTwoHeightVolume d ε X := smallCoordTwoHeightVolume_nonneg d ε X
    have hsm_N_nn : 0 ≤ (smallCoordTwoHeightIntCount d ε X : ℝ) := Nat.cast_nonneg _
    have hlo_I : -((τ_sieve * (1 + τ_vol) + Δ * τ_vol) * volume.real (twoHeightRegion d X)) ≤
        (∑ m ∈ I, S_box m) - Δ * ∑ m ∈ I, V_box m := (abs_le.mp hI_err).1
    have hhi_I : (∑ m ∈ I, S_box m) - Δ * ∑ m ∈ I, V_box m ≤
        (τ_sieve * (1 + τ_vol) + Δ * τ_vol) * volume.real (twoHeightRegion d X) :=
      (abs_le.mp hI_err).2
    change (∑ m ∈ I, S_box m) ≤ (boundedPairKernelCount d X : ℝ) at hK_lo
    change (boundedPairKernelCount d X : ℝ) ≤ (∑ m ∈ I, S_box m) +
      (∑ m ∈ G \ I, N_box m) + (smallCoordTwoHeightIntCount d ε X : ℝ) at hK_hi
    change (∑ m ∈ I, V_box m) ≤ volume.real (twoHeightRegion d X) at hV_lo
    change volume.real (twoHeightRegion d X) ≤ (∑ m ∈ I, V_box m) +
      (∑ m ∈ G \ I, V_box m) + smallCoordTwoHeightVolume d ε X at hV_hi
    rw [abs_le]
    constructor
    · have hΔ_V_hi : Δ * volume.real (twoHeightRegion d X) ≤
          Δ * (∑ m ∈ I, V_box m) + Δ * (∑ m ∈ G \ I, V_box m) +
            Δ * smallCoordTwoHeightVolume d ε X := by
        linarith [mul_le_mul_of_nonneg_left hV_hi hΔ_pos.le]
      have h1τ_V_nn : 0 ≤ (1 + τ_vol) * ∑ m ∈ G \ I, V_box m :=
        mul_nonneg (by positivity) hV_GI_nn
      linarith only [hK_lo, hΔ_V_hi, hlo_I, h1τ_V_nn, hsm_N_nn]
    · have hΔ_V_lo : Δ * (∑ m ∈ I, V_box m) ≤ Δ * volume.real (twoHeightRegion d X) :=
        mul_le_mul_of_nonneg_left hV_lo hΔ_pos.le
      have hΔ_V_GI_nn : 0 ≤ Δ * ∑ m ∈ G \ I, V_box m := mul_nonneg hΔ_pos.le hV_GI_nn
      have hΔ_sm_nn : 0 ≤ Δ * smallCoordTwoHeightVolume d ε X := mul_nonneg hΔ_pos.le hsm_V_nn
      linarith only [hK_hi, hΔ_V_lo, hhi_I, hN_le_GI, hΔ_V_GI_nn, hΔ_sm_nn]
  have hterm1 : (τ_sieve * (1 + τ_vol) + Δ * τ_vol) * volume.real (twoHeightRegion d X) <
      (δ / 4) * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) := by
    have hvol_bd : volume.real (twoHeightRegion d X) <
        2 * α * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) := by
      have hden_pos : 0 < α * X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3) := by
        rw [mul_assoc]; exact mul_pos hα_pos hQ_pos
      rw [div_lt_iff₀ hden_pos] at hvol_lt
      exact hvol_lt.trans_eq (by ring)
    have hτ1 : τ_sieve * (1 + τ_vol) ≤ δ / (32 * α) * (3 / 2) :=
      mul_le_mul (min_le_right _ _) (by linarith [min_le_left (1 / 2 : ℝ) (δ / (32 * α * (1 + Δ)))])
        (by positivity) (by positivity)
    have hτ2 : Δ * τ_vol ≤ Δ * (δ / (32 * α * (1 + Δ))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hΔ_pos.le
    have hΔ_div : Δ * (δ / (32 * α * (1 + Δ))) < δ / (32 * α) := by
      have h1 : Δ / (1 + Δ) < 1 := (div_lt_one (by linarith only [hΔ_pos])).mpr (by linarith only)
      calc Δ * (δ / (32 * α * (1 + Δ)))
          = (Δ / (1 + Δ)) * (δ / (32 * α)) := by
            field_simp [(by linarith only [hΔ_pos] : 1 + Δ ≠ 0)]
        _ < 1 * (δ / (32 * α)) := mul_lt_mul_of_pos_right h1 (by positivity)
        _ = δ / (32 * α) := one_mul _
    have hcoef_lt : τ_sieve * (1 + τ_vol) + Δ * τ_vol < δ / (8 * α) := by
      calc τ_sieve * (1 + τ_vol) + Δ * τ_vol
          < δ / (32 * α) * (3 / 2) + δ / (32 * α) :=
            add_lt_add_of_le_of_lt hτ1 (hτ2.trans_lt hΔ_div)
        _ = (5 / 64 : ℝ) * (δ / α) := by ring
        _ < (8 / 64 : ℝ) * (δ / α) :=
            mul_lt_mul_of_pos_right (by norm_num) (div_pos hδ hα_pos)
        _ = δ / (8 * α) := by ring
    calc (τ_sieve * (1 + τ_vol) + Δ * τ_vol) * volume.real (twoHeightRegion d X)
        ≤ (τ_sieve * (1 + τ_vol) + Δ * τ_vol) *
            (2 * α * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3))) :=
          mul_le_mul_of_nonneg_left hvol_bd.le (by positivity)
      _ < (δ / (8 * α)) * (2 * α * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3))) :=
          mul_lt_mul_of_pos_right hcoef_lt (mul_pos (by positivity) hQ_pos)
      _ = (δ / 4) * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) := by
          field_simp [hα_pos.ne']; ring
  have hterm2 : (1 + τ_vol + Δ) * ∑ m ∈ G \ I, V_box m +
      (smallCoordTwoHeightIntCount d ε X : ℝ) + Δ * smallCoordTwoHeightVolume d ε X <
      (3 * δ / 8) * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) := by
    have hτ_le2 : 1 + τ_vol + Δ ≤ 2 + Δ := by
      linarith only [min_le_left (1 / 2 : ℝ) (δ / (32 * α * (1 + Δ)))]
    have hsh_bd : volume.real (twoHeightRegion d (X * c_lam)) -
        volume.real (twoHeightRegion d (X / c_lam)) <
        (α * (lam ^ e - lam ^ (-e)) + δ / (16 * (2 + Δ))) *
          (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) :=
      (div_lt_iff₀ hQ_pos).mp hsh_lt
    have hV2ε_bd : smallCoordTwoHeightVolume d (2 * ε) (X * c_lam) <
        δ₁ * (2 * lam ^ e) * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) := by
      have hQ_bd : (X * c_lam) ^ ((2 : ℝ) / d) * (Real.log (X * c_lam)) ^ (d - 3) <
          2 * lam ^ e * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) :=
        (div_lt_iff₀ hQ_pos).mp hQs_lt
      calc smallCoordTwoHeightVolume d (2 * ε) (X * c_lam)
          < δ₁ * ((X * c_lam) ^ ((2 : ℝ) / d) * (Real.log (X * c_lam)) ^ (d - 3)) :=
            hV2ε.trans_eq (by ring)
        _ < δ₁ * (2 * lam ^ e * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3))) :=
            mul_lt_mul_of_pos_left hQ_bd hδ₁_pos
        _ = δ₁ * (2 * lam ^ e) * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) := by ring
    have h1 : (1 + τ_vol + Δ) * ∑ m ∈ G \ I, V_box m ≤
        (2 + Δ) * ((volume.real (twoHeightRegion d (X * c_lam)) -
          volume.real (twoHeightRegion d (X / c_lam))) +
          smallCoordTwoHeightVolume d (2 * ε) (X * c_lam)) :=
      mul_le_mul hτ_le2 hGI_vol_le (Finset.sum_nonneg fun m _ ↦ hV_nn m) (by positivity)
    have h2 : (2 + Δ) * (volume.real (twoHeightRegion d (X * c_lam)) -
        volume.real (twoHeightRegion d (X / c_lam))) <
        (3 * δ / 16) * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) := by
      have hlt : (2 + Δ) * (α * (lam ^ e - lam ^ (-e)) + δ / (16 * (2 + Δ))) < 3 * δ / 16 := by
        have hid : (2 + Δ) * (α * (lam ^ e - lam ^ (-e)) + δ / (16 * (2 + Δ))) =
            (2 + Δ) * α * (lam ^ e - lam ^ (-e)) + δ / 16 := by
          field_simp [(by positivity : 2 + Δ ≠ 0)]
        linarith only [hlam_shell, hid]
      calc (2 + Δ) * (volume.real (twoHeightRegion d (X * c_lam)) -
              volume.real (twoHeightRegion d (X / c_lam)))
          < (2 + Δ) * ((α * (lam ^ e - lam ^ (-e)) + δ / (16 * (2 + Δ))) *
              (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3))) :=
            mul_lt_mul_of_pos_left hsh_bd (by positivity)
        _ = ((2 + Δ) * (α * (lam ^ e - lam ^ (-e)) + δ / (16 * (2 + Δ)))) *
              (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) := by ring
        _ < (3 * δ / 16) * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) :=
            mul_lt_mul_of_pos_right hlt hQ_pos
    have h3 : (2 + Δ) * smallCoordTwoHeightVolume d (2 * ε) (X * c_lam) +
        (smallCoordTwoHeightIntCount d ε X : ℝ) + Δ * smallCoordTwoHeightVolume d ε X <
        (3 * δ / 16) * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) := by
      have hcoef : (2 + Δ) * (δ₁ * (2 * lam ^ e)) + δ₁ + Δ * δ₁ ≤ 3 * δ / 16 := by
        have hid : (2 + Δ) * (δ₁ * (2 * lam ^ e)) + δ₁ + Δ * δ₁ =
            (2 * (2 + Δ) * lam ^ e + (1 + Δ)) * δ₁ := by ring
        have h1Δ : 1 + Δ ≤ 2 * (2 + Δ) := by linarith only [hΔ_pos]
        have hle_b : 2 * (2 + Δ) * lam ^ e + (1 + Δ) ≤ 2 * (2 + Δ) * (lam ^ e + 1) := by
          calc 2 * (2 + Δ) * lam ^ e + (1 + Δ)
              ≤ 2 * (2 + Δ) * lam ^ e + 2 * (2 + Δ) := add_le_add le_rfl h1Δ
            _ = 2 * (2 + Δ) * (lam ^ e + 1) := by ring
        have hmul_b : (2 * (2 + Δ) * lam ^ e + (1 + Δ)) * δ₁ ≤
            2 * (2 + Δ) * (lam ^ e + 1) * δ₁ :=
          mul_le_mul_of_nonneg_right hle_b hδ₁_pos.le
        have hid2 : 2 * (2 + Δ) * (lam ^ e + 1) * δ₁ = δ / 8 := by
          dsimp only [δ₁]
          field_simp [(by positivity : 2 + Δ ≠ 0), (by positivity : lam ^ e + 1 ≠ 0)]
          ring
        linarith only [hid, hmul_b, hid2, hδ]
      calc (2 + Δ) * smallCoordTwoHeightVolume d (2 * ε) (X * c_lam) +
              (smallCoordTwoHeightIntCount d ε X : ℝ) + Δ * smallCoordTwoHeightVolume d ε X
          < (2 + Δ) * (δ₁ * (2 * lam ^ e) * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3))) +
              δ₁ * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) +
              Δ * (δ₁ * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3))) := by
            refine add_lt_add (add_lt_add (mul_lt_mul_of_pos_left hV2ε_bd (by positivity))
              (hNε.trans_eq (by ring))) (mul_lt_mul_of_pos_left (hVε.trans_eq (by ring)) hΔ_pos)
        _ = ((2 + Δ) * (δ₁ * (2 * lam ^ e)) + δ₁ + Δ * δ₁) *
              (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) := by ring
        _ ≤ (3 * δ / 16) * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) :=
            mul_le_mul_of_nonneg_right hcoef hQ_pos.le
    calc (1 + τ_vol + Δ) * ∑ m ∈ G \ I, V_box m +
            (smallCoordTwoHeightIntCount d ε X : ℝ) + Δ * smallCoordTwoHeightVolume d ε X
        ≤ (2 + Δ) * (volume.real (twoHeightRegion d (X * c_lam)) -
              volume.real (twoHeightRegion d (X / c_lam))) +
            ((2 + Δ) * smallCoordTwoHeightVolume d (2 * ε) (X * c_lam) +
              (smallCoordTwoHeightIntCount d ε X : ℝ) + Δ * smallCoordTwoHeightVolume d ε X) := by
          linarith only [h1]
      _ < (3 * δ / 16) * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) +
            (3 * δ / 16) * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) := add_lt_add h2 h3
      _ = (3 * δ / 8) * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) := by ring
  have hsum : |(boundedPairKernelCount d X : ℝ) - Δ * volume.real (twoHeightRegion d X)| <
      δ * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) := by
    have h1 : (δ / 4) * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) +
        (3 * δ / 8) * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) <
        δ * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) := by
      have h58 : (5 / 8 : ℝ) * δ < δ := by linarith only [hδ]
      calc (δ / 4) * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) +
              (3 * δ / 8) * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3))
          = ((5 / 8 : ℝ) * δ) * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) := by ring
        _ < δ * (X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)) :=
            mul_lt_mul_of_pos_right h58 hQ_pos
    linarith only [hmain_abs, hterm1, hterm2, h1]
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hQ_pos]
  exact (div_lt_iff₀ hQ_pos).mpr hsum

/-- Main asymptotic formula for $K_d(X)$ (`\label{prop:Kd}`, `\eqref{eq:Kdasymp}`):
for fixed `d ≥ 3`, `(boundedPairKernelCount d X : ℝ) ~ alphaConst d *
EulerProduct.squarefreeBoxDelta (d - 1) * X ^ (2 / d) * (Real.log X) ^ (d - 3)` as `X → ∞`. -/
theorem tendsto_boundedPairKernelCount_div {d : ℕ} (hd : 3 ≤ d) :
    Tendsto
      (fun X : ℝ ↦ (boundedPairKernelCount d X : ℝ) /
        (alphaConst d * EulerProduct.squarefreeBoxDelta (d - 1) *
          X ^ ((2 : ℝ) / d) * (Real.log X) ^ (d - 3)))
      atTop (𝓝 1) := by
  have hα : alphaConst d ≠ 0 := (alphaConst_pos hd).ne'
  have hΔ : EulerProduct.squarefreeBoxDelta (d - 1) ≠ 0 :=
    (EulerProduct.squarefreeBoxDelta_pos (d - 1)).ne'
  have h1 := (tendsto_boundedPairKernelCount_sub_mul_volume_div hd).div_const
    (alphaConst d * EulerProduct.squarefreeBoxDelta (d - 1))
  rw [zero_div] at h1
  have hsum := h1.add (tendsto_volume_twoHeightRegion_div hd)
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  have hX_pow : X ^ ((2 : ℝ) / d) ≠ 0 := (Real.rpow_pos_of_pos (zero_lt_one.trans hX) _).ne'
  have hlog_pow : (Real.log X) ^ (d - 3) ≠ 0 := pow_ne_zero _ (Real.log_pos hX).ne'
  field_simp [hα, hΔ, hX_pow, hlog_pow]
  ring

end KernelAsymptoticsMain

end Papers.arxiv_2608_11921
