module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Accadia, Danilo Lewański, Sergej
   Monavari, "On the combinatorics of the refined 1-leg DT/PT correspondence", arXiv:2603.29435,
   https://arxiv.org/abs/2603.29435. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2603_29435.TectonicSubdivision

/-!
# Tectonic overlap, surjectivity, and the thin Bessenrodt bijection

This module formalizes Propositions 3.3 and 3.4, the external antidiagonal decomposition, and
Bessenrodt's hook-type-preserving bijection (Theorem 3.5) for thin partitions via the tectonic
movement `Θ_λ` under standard Lean axioms.

## Main declarations

* `shiftedIntervalReal`, `plateImageReal`, `prop_stella_i`, `prop_stella_self_counterexample`,
  `prop_stella_ii`, `prop_stella_iii`: Proposition 3.3 (`prop:123:stella`) describing the
  intersections of shifted tectonic plates for thin partitions, plus a counterexample showing
  plate distinctness is required in part (i).
* `tectonicAntidiagonal`, `biUnion_tectonicAntidiagonal_eq`,
  `iUnion_tectonicAntidiagonal_plateSetReal`, `prop_surj_antidiagonal_omission_counterexample`,
  `tectonicMoveReal_surjOn`, `tectonicMoveCells_surjective`: Proposition 3.4 (`prop:surj`) and an
  exact witness showing the 1-based range `1 ≤ k ≤ K` omits plate `(K + 1, K + 1)`.
* `exists_antidiag_section_equiv`, `bessenrodtEquivThin`, `bessenrodtEquivThin_hookType`:
  Theorem 3.5 (`thm: Bessen_original_thin`) constructing an explicit hook-type-preserving
  bijection `ExternalCell μ ≃ ExternalCell ⊥ ⊕ InternalCell μ` for thin partitions `μ`.

## Source correspondence

* §3.2, `prop:123:stella`: `plateImageReal`, `prop_stella_i`, `prop_stella_self_counterexample`,
  `prop_stella_ii`, `prop_stella_iii`.
* §3.2, `prop:surj`: `tectonicAntidiagonal`, `biUnion_tectonicAntidiagonal_eq`,
  `iUnion_tectonicAntidiagonal_plateSetReal`, `prop_surj_antidiagonal_omission_counterexample`,
  `tectonicMoveReal_surjOn`, `tectonicMoveCells_surjective`.
* §3.2, `thm: Bessen_original_thin`: `exists_antidiag_section_equiv`, `bessenrodtEquivThin`,
  `bessenrodtEquivThin_hookType`.

## Formalization Notes

* `prop:123:stella` (i): requires the two tectonic plates to be distinct (`(i, j) ≠ (α, β)`),
  witnessed by `prop_stella_self_counterexample`.
* `prop:surj`: the 1-based antidiagonal union `⋃_{k=1}^K AD'_k(λ)` omits plate `(K + 1, K + 1)`
  (`k = K + 1`), witnessed by `prop_surj_antidiagonal_omission_counterexample`.
-/

public section

namespace Papers.arxiv_2603_29435

open scoped MeasureTheory

/-! ### Proposition 3.3 (`prop:123:stella`), Proposition 3.4 (`prop:surj`), and Theorem 3.5 -/

/-- The shifted 1D interval for strip `i` shifted down by `bd s` (`s ≤ i.1`). -/
@[expose] def shiftedIntervalReal (bd : ℕ → ℕ) (K : ℕ) (i : Fin (K + 1)) (s : ℕ) : Set ℝ :=
  if i.1 < K then Set.Ico ((bd i.1 : ℝ) - bd s) ((bd (i.1 + 1) : ℝ) - bd s)
  else Set.Ici ((bd K : ℝ) - bd s)

/-- The image `Θ_λ(R_{i, j})` of plate `(i, j)` under `tectonicMoveReal`. -/
@[expose] noncomputable def plateImageReal (μ : YoungDiagram)
    (i j : Fin (numDistinctParts μ + 1)) : Set (ℝ × ℝ) :=
  tectonicMoveReal μ '' plateSetReal μ i j

theorem plateImageReal_eq_prod {μ : YoungDiagram} {i j : Fin (numDistinctParts μ + 1)}
    (hij : numDistinctParts μ ≤ i.1 + j.1) :
    plateImageReal μ i j =
      shiftedIntervalReal (boundaryCol μ) (numDistinctParts μ) i (numDistinctParts μ - j.1) ×ˢ
        shiftedIntervalReal (boundaryRow μ) (numDistinctParts μ) j
          (numDistinctParts μ - i.1) := by
  ext ⟨x, y⟩; simp only [plateImageReal, Set.mem_image, Set.mem_prod]; constructor
  · rintro ⟨⟨a, b⟩, hab, heq⟩; rw [tectonicMoveReal_of_mem_plateSetReal hij hab] at heq
    obtain ⟨hx, hy⟩ := Prod.mk.inj heq; dsimp at hx hy
    have ha := hab.1; have hb := hab.2
    simp only [stripIntervalReal_def, shiftedIntervalReal] at ha hb ⊢; constructor
    · split_ifs at ha ⊢ <;> [exact ⟨by linarith [ha.1], by linarith [ha.2]⟩;
        exact (by simp only [Set.mem_Ici] at ha ⊢; linarith)]
    · split_ifs at hb ⊢ <;> [exact ⟨by linarith [hb.1], by linarith [hb.2]⟩;
        exact (by simp only [Set.mem_Ici] at hb ⊢; linarith)]
  · rintro ⟨hx, hy⟩
    have hmem : (x + boundaryCol μ (numDistinctParts μ - j.1),
        y + boundaryRow μ (numDistinctParts μ - i.1)) ∈ plateSetReal μ i j := by
      simp only [plateSetReal_def, stripIntervalReal_def, shiftedIntervalReal, Set.mem_prod]
        at hx hy ⊢
      constructor
      · split_ifs at hx ⊢ <;> [exact ⟨by linarith [hx.1], by linarith [hx.2]⟩;
          exact (by simp only [Set.mem_Ici] at hx ⊢; linarith)]
      · split_ifs at hy ⊢ <;> [exact ⟨by linarith [hy.1], by linarith [hy.2]⟩;
          exact (by simp only [Set.mem_Ici] at hy ⊢; linarith)]
    refine ⟨_, hmem, ?_⟩; rw [tectonicMoveReal_of_mem_plateSetReal hij hmem]; ext <;> simp

private theorem shiftedInterval_disjoint_of_upper_le_lower {bd : ℕ → ℕ} {K : ℕ}
    {i₁ i₂ : Fin (K + 1)} {s₁ s₂ : ℕ} (hi₁ : i₁.1 < K)
    (hle : (bd (i₁.1 + 1) : ℝ) - bd s₁ ≤ (bd i₂.1 : ℝ) - bd s₂) :
    Disjoint (shiftedIntervalReal bd K i₁ s₁) (shiftedIntervalReal bd K i₂ s₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  simp only [shiftedIntervalReal, hi₁, ↓reduceIte, Set.mem_Ico] at hx₁
  simp only [shiftedIntervalReal] at hx₂; split_ifs at hx₂ with hi₂
  · linarith [hx₁.2, hx₂.1]
  · have hK : i₂.1 = K := by omega
    simp only [Set.mem_Ici] at hx₂; rw [← hK] at hx₂; linarith [hx₁.2, hx₂]

private theorem cast_sub_le_cast_sub {a b c d : ℕ} (hle : a - b ≤ c - d) (hba : b ≤ a)
    (hdc : d ≤ c) : (a : ℝ) - b ≤ (c : ℝ) - d := by
  have hc : ((a - b : ℕ) : ℝ) ≤ ((c - d : ℕ) : ℝ) := Nat.cast_le.mpr hle
  rwa [Nat.cast_sub hba, Nat.cast_sub hdc] at hc

private theorem boundary_sub_le_of_thin {bd : ℕ → ℕ} {K : ℕ}
    (h0 : bd 0 = 0) (hmono : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ ≤ K → bd r₁ ≤ bd r₂)
    (hthin : ∀ n, n + 1 < K → bd (n + 1) ≤ bd (n + 2) - bd (n + 1))
    {a b c d : ℕ} (hcd : c < d) (hd : d ≤ K) (hbd : b ≤ d - 1) :
    bd b - bd a ≤ bd d - bd c := by
  have h1 : bd b - bd a ≤ bd (d - 1) := by have := hmono b (d - 1) hbd (by omega); omega
  have h2 : bd (d - 1) ≤ bd d - bd (d - 1) := by
    rcases Nat.eq_zero_or_pos (d - 1) with h0' | hpos
    · rw [h0', h0]; exact Nat.zero_le _
    · have := hthin (d - 2) (by omega)
      rw [show d - 2 + 1 = d - 1 by omega, show d - 2 + 2 = d by omega] at this; exact this
  have h3 : bd d - bd (d - 1) ≤ bd d - bd c := by
    have := hmono c (d - 1) (by omega) (by omega); omega
  omega

private theorem thin_boundaryCol {μ : YoungDiagram} (hμ : IsThinPartition μ) :
    ∀ n, n + 1 < numDistinctParts μ →
      boundaryCol μ (n + 1) ≤ boundaryCol μ (n + 2) - boundaryCol μ (n + 1) := fun n hn ↦
  ((isThinPartition_iff_boundary μ).mp hμ n hn).1

private theorem thin_boundaryRow {μ : YoungDiagram} (hμ : IsThinPartition μ) :
    ∀ n, n + 1 < numDistinctParts μ →
      boundaryRow μ (n + 1) ≤ boundaryRow μ (n + 2) - boundaryRow μ (n + 1) := fun n hn ↦ by
  have h := ((isThinPartition_iff_boundary μ).mp hμ n hn).2
  have hs := boundaryRow_succ (μ := μ) (r := n + 1) hn
  rw [show n + 1 + 1 = n + 2 from rfl] at hs; omega

theorem plateImageReal_disjoint_of_ne {μ : YoungDiagram} (hμ : IsThinPartition μ)
    {i j α β : Fin (numDistinctParts μ + 1)}
    (hij : numDistinctParts μ ≤ i.1 + j.1) (hαβ : numDistinctParts μ ≤ α.1 + β.1)
    (hne : (i, j) ≠ (α, β))
    (h1 : ¬(α.1 = i.1 + 1 ∧ i.1 + 1 ≤ numDistinctParts μ ∧ j.1 = β.1 + 1))
    (h2 : ¬(i.1 = α.1 + 1 ∧ α.1 + 1 ≤ numDistinctParts μ ∧ β.1 = j.1 + 1))
    (h3 : ¬(i.1 + j.1 = numDistinctParts μ ∧ α.1 + β.1 = numDistinctParts μ)) :
    Disjoint (plateImageReal μ i j) (plateImageReal μ α β) := by
  wlog hle : i.1 ≤ α.1 generalizing i j α β
  · exact (this hαβ hij hne.symm h2 h1 (by tauto) (by omega)).symm
  have hi_le := Nat.le_of_lt_succ i.2; have hj_le := Nat.le_of_lt_succ j.2
  have hα_le := Nat.le_of_lt_succ α.2; have hβ_le := Nat.le_of_lt_succ β.2
  rw [plateImageReal_eq_prod hij, plateImageReal_eq_prod hαβ]
  have hrow_dis : ∀ {u v s₁ s₂ : Fin (numDistinctParts μ + 1)},
      u.1 < numDistinctParts μ → s₁.1 ≤ u.1 + 1 → s₂.1 < v.1 → u.1 + 1 ≤ v.1 - 1 →
      Disjoint (shiftedIntervalReal (boundaryRow μ) (numDistinctParts μ) u s₁.1)
        (shiftedIntervalReal (boundaryRow μ) (numDistinctParts μ) v s₂.1) :=
    fun {u v s₁ s₂} hu hA hC hbd ↦ shiftedInterval_disjoint_of_upper_le_lower hu <|
      cast_sub_le_cast_sub (boundary_sub_le_of_thin (boundaryRow_zero μ)
        (fun _ _ ↦ boundaryRow_le_boundaryRow) (thin_boundaryRow hμ) hC
        (Nat.le_of_lt_succ v.2) hbd) (boundaryRow_le_boundaryRow hA (by omega))
        (boundaryRow_le_boundaryRow hC.le (Nat.le_of_lt_succ v.2))
  rcases eq_or_lt_of_le hle with hia | hia
  · have hjb : j.1 ≠ β.1 := fun h ↦ hne (Prod.ext (Fin.ext hia) (Fin.ext h))
    wlog hjb_lt : j.1 < β.1 generalizing i j α β
    · exact (this hαβ hij hne.symm h2 h1 (by tauto) hia.symm.le hα_le hβ_le hi_le hj_le
        hia.symm hjb.symm (by omega)).symm
    refine Set.disjoint_prod.mpr (Or.inr
      (shiftedInterval_disjoint_of_upper_le_lower (by omega : j.1 < numDistinctParts μ) ?_))
    rw [show numDistinctParts μ - i.1 = numDistinctParts μ - α.1 by omega]
    linarith [Nat.cast_le (α := ℝ).mpr (boundaryRow_le_boundaryRow (by omega : j.1 + 1 ≤ β.1)
      hβ_le)]
  · have hiK : i.1 < numDistinctParts μ := by omega
    have hdis_x : i.1 + 1 < α.1 → numDistinctParts μ - j.1 ≤ i.1 + 1 →
        numDistinctParts μ - β.1 < α.1 →
        Disjoint
          (shiftedIntervalReal (boundaryCol μ) (numDistinctParts μ) i (numDistinctParts μ - j.1) ×ˢ
            shiftedIntervalReal (boundaryRow μ) (numDistinctParts μ) j (numDistinctParts μ - i.1))
          (shiftedIntervalReal (boundaryCol μ) (numDistinctParts μ) α (numDistinctParts μ - β.1) ×ˢ
            shiftedIntervalReal (boundaryRow μ) (numDistinctParts μ) β
              (numDistinctParts μ - α.1)) :=
      fun _ hA hC ↦ Set.disjoint_prod.mpr (Or.inl (shiftedInterval_disjoint_of_upper_le_lower hiK <|
        cast_sub_le_cast_sub (boundary_sub_le_of_thin (boundaryCol_zero μ)
          (fun _ _ ↦ boundaryCol_le_boundaryCol) (thin_boundaryCol hμ) hC hα_le (by omega))
          (boundaryCol_le_boundaryCol hA (by omega)) (boundaryCol_le_boundaryCol hC.le hα_le)))
    rcases lt_trichotomy j.1 β.1 with hjb | hjb | hjb
    · by_cases hi1 : i.1 + 1 < α.1
      · exact hdis_x hi1 (by omega) (by omega)
      · by_cases hj1 : j.1 + 1 < β.1
        · exact Set.disjoint_prod.mpr (Or.inr (hrow_dis (s₁ := ⟨numDistinctParts μ - i.1, by omega⟩)
            (s₂ := ⟨numDistinctParts μ - α.1, by omega⟩) (by omega) (by dsimp only; omega)
            (by dsimp only; omega) (by omega)))
        · refine Set.disjoint_prod.mpr (Or.inl (shiftedInterval_disjoint_of_upper_le_lower hiK ?_))
          have hltR := Nat.cast_lt (α := ℝ).mpr (boundaryCol_lt_boundaryCol (μ := μ)
            (by omega : numDistinctParts μ - β.1 < numDistinctParts μ - j.1) (by omega))
          rw [show α.1 = i.1 + 1 by omega]; linarith
    · refine Set.disjoint_prod.mpr (Or.inl (shiftedInterval_disjoint_of_upper_le_lower hiK ?_))
      have hleR := Nat.cast_le (α := ℝ).mpr (boundaryCol_le_boundaryCol (by omega : i.1 + 1 ≤ α.1)
        hα_le)
      rw [hjb]; linarith
    · by_cases hαβ_eq : α.1 + β.1 = numDistinctParts μ
      · have hij_gt : numDistinctParts μ < i.1 + j.1 := by
          have : i.1 + j.1 ≠ numDistinctParts μ := fun h ↦ h3 ⟨h, hαβ_eq⟩; omega
        refine Set.disjoint_prod.mpr (Or.inr (shiftedInterval_disjoint_of_upper_le_lower
          (by omega : β.1 < numDistinctParts μ) ?_).symm)
        rw [show numDistinctParts μ - α.1 = β.1 by omega]
        have hth1 : boundaryRow μ (β.1 + 1) - boundaryRow μ β.1 = tileHeight μ ⟨β.1, by omega⟩ :=
          by have := boundaryRow_succ (μ := μ) (r := β.1) (by omega); omega
        have hthin := tileHeight_mono_of_isThin hμ
          (show (⟨β.1, by omega⟩ : Fin (numDistinctParts μ)) ≤ ⟨j.1 - 1, by omega⟩ from
            Fin.mk_le_mk.mpr (by omega))
        have hth2 : tileHeight μ ⟨j.1 - 1, by omega⟩ =
            boundaryRow μ j.1 - boundaryRow μ (j.1 - 1) := by
          have := boundaryRow_succ (μ := μ) (r := j.1 - 1) (by omega)
          rw [show j.1 - 1 + 1 = j.1 by omega] at this; omega
        have hle_j := boundaryRow_le_boundaryRow (μ := μ)
          (by omega : numDistinctParts μ - i.1 ≤ j.1 - 1) (by omega)
        exact cast_sub_le_cast_sub (by omega) (boundaryRow_le_boundaryRow (by omega) (by omega))
          (boundaryRow_le_boundaryRow (by omega) hj_le)
      · by_cases hi1 : i.1 + 1 < α.1
        · exact hdis_x hi1 (by omega) (by omega)
        · have hα_eq : α.1 = i.1 + 1 := by omega
          have hj1 : β.1 + 1 < j.1 := by by_contra hnot; exact h1 ⟨hα_eq, by omega, by omega⟩
          exact Set.disjoint_prod.mpr (Or.inr (hrow_dis (s₁ := ⟨numDistinctParts μ - α.1, by omega⟩)
            (s₂ := ⟨numDistinctParts μ - i.1, by omega⟩) (by omega) (by dsimp only; omega)
            (by dsimp only; omega) (by omega)).symm)

private theorem volume_prod_pos_of_interval {s t : Set ℝ}
    (hs : 0 < MeasureTheory.volume s) (ht : 0 < MeasureTheory.volume t) :
    0 < MeasureTheory.volume (s ×ˢ t) := by
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
  exact ENNReal.mul_pos hs.ne' ht.ne'

private theorem volume_shiftedInterval_pos {bd : ℕ → ℕ} {K : ℕ}
    (hmono : ∀ r₁ r₂, r₁ < r₂ → r₂ ≤ K → bd r₁ < bd r₂) (i : Fin (K + 1)) (s : ℕ) :
    0 < MeasureTheory.volume (shiftedIntervalReal bd K i s) := by
  simp only [shiftedIntervalReal]; split_ifs with hi
  · rw [Real.volume_Ico, ENNReal.ofReal_pos]
    linarith [Nat.cast_lt (α := ℝ).mpr (hmono i.1 (i.1 + 1) (Nat.lt_add_one i.1) hi)]
  · rw [Real.volume_Ici]; exact bot_lt_top

/-- Proposition 3.3(i) (`prop:123:stella`): distinct tectonic plates have measure-zero overlap
except on antidiagonal vertex-sharing pairs and pairs on the first antidiagonal. -/
theorem prop_stella_i {μ : YoungDiagram} (hμ : IsThinPartition μ)
    {i j α β : Fin (numDistinctParts μ + 1)}
    (hij : numDistinctParts μ ≤ i.1 + j.1) (hαβ : numDistinctParts μ ≤ α.1 + β.1)
    (hne : (i, j) ≠ (α, β))
    (h1 : ¬(α.1 = i.1 + 1 ∧ i.1 + 1 ≤ numDistinctParts μ ∧ j.1 = β.1 + 1))
    (h2 : ¬(i.1 = α.1 + 1 ∧ α.1 + 1 ≤ numDistinctParts μ ∧ β.1 = j.1 + 1))
    (h3 : ¬(i.1 + j.1 = numDistinctParts μ ∧ α.1 + β.1 = numDistinctParts μ)) :
    MeasureTheory.volume (plateImageReal μ i j ∩ plateImageReal μ α β) = 0 := by
  rw [(plateImageReal_disjoint_of_ne hμ hij hαβ hne h1 h2 h3).inter_eq,
    MeasureTheory.measure_empty]

/-- Counterexample showing `prop_stella_i` requires distinctness `(i, j) ≠ (α, β)`: on
`figThinExample` (`K = 4`), taking `(i, j) = (α, β) = (4, 1)` satisfies `IsThinPartition μ`,
`K ≤ i + j`, and the negations of exceptions (1) and (2), yet the self-intersection has positive
measure. -/
theorem prop_stella_self_counterexample :
    let μ := figThinExample
    let i : Fin (numDistinctParts μ + 1) := ⟨4, by simp [μ, numDistinctParts_def,
      distinctParts_figThinExample]⟩
    let j : Fin (numDistinctParts μ + 1) := ⟨1, by simp [μ, numDistinctParts_def,
      distinctParts_figThinExample]⟩
    IsThinPartition μ ∧ numDistinctParts μ ≤ i.1 + j.1 ∧
      ¬(i.1 = i.1 + 1 ∧ i.1 + 1 ≤ numDistinctParts μ ∧ j.1 = j.1 + 1) ∧
      ¬(i.1 + j.1 = numDistinctParts μ ∧ i.1 + j.1 = numDistinctParts μ) ∧
      0 < MeasureTheory.volume (plateImageReal μ i j ∩ plateImageReal μ i j) := by
  intro μ i j
  have hK : numDistinctParts μ = 4 := by
    simp [μ, numDistinctParts_def, distinctParts_figThinExample]
  have hle : numDistinctParts μ ≤ i.1 + j.1 := by
    change numDistinctParts figThinExample ≤ 4 + 1; rw [hK]; omega
  refine ⟨isThinPartition_figThinExample, hle, fun h ↦ by omega, fun h ↦ ?_, ?_⟩
  · have hi : i.1 = 4 := rfl
    have hj : j.1 = 1 := rfl
    omega
  · rw [Set.inter_self, plateImageReal_eq_prod hle]
    exact volume_prod_pos_of_interval
      (volume_shiftedInterval_pos (fun _ _ ↦ boundaryCol_lt_boundaryCol) i _)
      (volume_shiftedInterval_pos (fun _ _ ↦ boundaryRow_lt_boundaryRow) j _)

private theorem shiftedInterval_inter_pair_eq_Ico {bd : ℕ → ℕ} {K : ℕ}
    (hmono : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ ≤ K → bd r₁ ≤ bd r₂)
    (hthin : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ < K → bd (r₁ + 1) - bd r₁ ≤ bd (r₂ + 1) - bd r₂)
    {u v : ℕ} (huv : u + v < K) :
    shiftedIntervalReal bd K ⟨K - v, by omega⟩ (u + 1) ∩
      shiftedIntervalReal bd K ⟨K - 1 - v, by omega⟩ u =
        Set.Ico ((bd (K - v) : ℝ) - bd (u + 1)) ((bd (K - v) : ℝ) - bd u) := by
  have hlt1 : K - 1 - v < K := by omega
  have hsum : K - 1 - v + 1 = K - v := by omega
  simp only [shiftedIntervalReal, hlt1, ↓reduceIte, hsum]
  have hle_u : (bd (K - 1 - v) : ℝ) - bd u ≤ (bd (K - v) : ℝ) - bd (u + 1) := by
    have h1 := hthin u (K - 1 - v) (by omega) hlt1
    have hcast := cast_sub_le_cast_sub (by rw [hsum] at h1; exact h1)
      (hmono u (u + 1) (Nat.le_add_right u 1) (by omega))
      (hmono (K - 1 - v) (K - v) (by omega) (by omega))
    linarith
  split_ifs with hlt2
  · rw [Set.Ico_inter_Ico, max_eq_left hle_u, min_eq_right ?_]
    have hcast := cast_sub_le_cast_sub (hthin u (K - v) (by omega) hlt2)
      (hmono u (u + 1) (Nat.le_add_right u 1) (by omega))
      (hmono (K - v) (K - v + 1) (Nat.le_add_right _ 1) hlt2)
    linarith
  · have hKv : K - v = K := by omega
    simp only [hKv] at hle_u ⊢; rw [Set.inter_comm, Set.Ico_inter_Ici, max_eq_right hle_u]

private theorem stella_pair_rect_eq {μ : YoungDiagram} (hμ : IsThinPartition μ)
    {i j : Fin (numDistinctParts μ + 1)} (hij : i.1 + j.1 < numDistinctParts μ) :
    let K := numDistinctParts μ
    let p₁ : Fin (K + 1) × Fin (K + 1) := (⟨K - j.1, by omega⟩, ⟨K - 1 - i.1, by omega⟩)
    let p₂ : Fin (K + 1) × Fin (K + 1) := (⟨K - 1 - j.1, by omega⟩, ⟨K - i.1, by omega⟩)
    let ax : ℕ := boundaryCol μ (K - j.1) - boundaryCol μ (i.1 + 1)
    let ay : ℕ := boundaryRow μ (K - i.1) - boundaryRow μ (j.1 + 1)
    plateImageReal μ p₁.1 p₁.2 ∩ plateImageReal μ p₂.1 p₂.2 =
      Set.Ico (ax : ℝ) ((ax + tileWidth μ ⟨i.1, by omega⟩ : ℕ) : ℝ) ×ˢ
        Set.Ico (ay : ℝ) ((ay + tileHeight μ ⟨j.1, by omega⟩ : ℕ) : ℝ) := by
  intro K p₁ p₂ ax ay
  have hp1 : K ≤ p₁.1.1 + p₁.2.1 := by dsimp [p₁]; omega
  have hp2 : K ≤ p₂.1.1 + p₂.2.1 := by dsimp [p₂]; omega
  have hx1 := boundaryCol_le_boundaryCol (μ := μ) (by omega : i.1 + 1 ≤ K - j.1) (by omega)
  have hx0 := boundaryCol_le_boundaryCol (μ := μ) (by omega : i.1 ≤ K - j.1) (by omega)
  have hy1 := boundaryRow_le_boundaryRow (μ := μ) (by omega : j.1 + 1 ≤ K - i.1) (by omega)
  have hy0 := boundaryRow_le_boundaryRow (μ := μ) (by omega : j.1 ≤ K - i.1) (by omega)
  have haw_eq : ax + tileWidth μ ⟨i.1, by omega⟩ =
      boundaryCol μ (K - j.1) - boundaryCol μ i.1 := by
    dsimp [ax]; simp only [tileWidth_def]
    have := boundaryCol_le_boundaryCol (μ := μ) (Nat.le_add_right i.1 1) (by omega : i.1 + 1 ≤ K)
    omega
  have hay_eq : ay + tileHeight μ ⟨j.1, by omega⟩ =
      boundaryRow μ (K - i.1) - boundaryRow μ j.1 := by
    dsimp [ay]; have := boundaryRow_succ (μ := μ) (r := j.1) (by omega); omega
  have hx_inter := shiftedInterval_inter_pair_eq_Ico (bd := boundaryCol μ) (K := K)
    (fun _ _ ↦ boundaryCol_le_boundaryCol)
    (fun r₁ r₂ h12 hr2 ↦ tileWidth_mono_of_isThin hμ
      (show (⟨r₁, by omega⟩ : Fin (numDistinctParts μ)) ≤ ⟨r₂, hr2⟩ from Fin.mk_le_mk.mpr h12))
    (u := i.1) (v := j.1) hij
  have hy_inter := shiftedInterval_inter_pair_eq_Ico (bd := boundaryRow μ) (K := K)
    (fun _ _ ↦ boundaryRow_le_boundaryRow)
    (fun r₁ r₂ h12 hr2 ↦ by
      have hm := tileHeight_mono_of_isThin hμ
        (show (⟨r₁, by omega⟩ : Fin (numDistinctParts μ)) ≤ ⟨r₂, hr2⟩ from Fin.mk_le_mk.mpr h12)
      have hs1 := boundaryRow_succ (μ := μ) (r := r₁) (by omega)
      have hs2 := boundaryRow_succ (μ := μ) (r := r₂) hr2; omega) (u := j.1) (v := i.1) (by omega)
  rw [plateImageReal_eq_prod hp1, plateImageReal_eq_prod hp2, Set.prod_inter_prod]
  change (shiftedIntervalReal (boundaryCol μ) K p₁.1 (K - p₁.2.1) ∩
      shiftedIntervalReal (boundaryCol μ) K p₂.1 (K - p₂.2.1)) ×ˢ
    (shiftedIntervalReal (boundaryRow μ) K p₁.2 (K - p₁.1.1) ∩
      shiftedIntervalReal (boundaryRow μ) K p₂.2 (K - p₂.1.1)) = _
  rw [show K - p₁.2.1 = i.1 + 1 by dsimp [p₁]; omega,
    show K - p₂.2.1 = i.1 by dsimp [p₂]; omega, show K - p₁.1.1 = j.1 by dsimp [p₁]; omega,
    show K - p₂.1.1 = j.1 + 1 by dsimp [p₂]; omega]
  congr 1
  · convert hx_inter using 1; rw [haw_eq, Nat.cast_sub hx1, Nat.cast_sub hx0]
  · rw [Set.inter_comm]; convert hy_inter using 1; rw [hay_eq, Nat.cast_sub hy1, Nat.cast_sub hy0]

/-- Proposition 3.3(ii): for every `μ`-tile `(i, j)` (`i + j < K`), the intersection of the
images of `(K - j, K - 1 - i)` and `(K - 1 - j, K - i)` is a rectangle of width `x_i` and
height `y_j` whose lattice cells are in hook-type-preserving bijection with the internal cells of
tile `(i, j)`. -/
theorem prop_stella_ii {μ : YoungDiagram} (hμ : IsThinPartition μ)
    {i j : Fin (numDistinctParts μ + 1)} (hij : i.1 + j.1 < numDistinctParts μ) :
    let K := numDistinctParts μ
    let p₁ : Fin (K + 1) × Fin (K + 1) := (⟨K - j.1, by omega⟩, ⟨K - 1 - i.1, by omega⟩)
    let p₂ : Fin (K + 1) × Fin (K + 1) := (⟨K - 1 - j.1, by omega⟩, ⟨K - i.1, by omega⟩)
    let ax : ℕ := boundaryCol μ (K - j.1) - boundaryCol μ (i.1 + 1)
    let ay : ℕ := boundaryRow μ (K - i.1) - boundaryRow μ (j.1 + 1)
    let w : ℕ := tileWidth μ ⟨i.1, by omega⟩
    let h : ℕ := tileHeight μ ⟨j.1, by omega⟩
    plateImageReal μ p₁.1 p₁.2 ∩ plateImageReal μ p₂.1 p₂.2 =
      Set.Ico (ax : ℝ) ((ax + w : ℕ) : ℝ) ×ˢ Set.Ico (ay : ℝ) ((ay + h : ℕ) : ℝ) ∧
    ∃ e : {c : ExternalCell ⊥ //
        ((c.1.2 : ℝ), (c.1.1 : ℝ)) ∈
          plateImageReal μ p₁.1 p₁.2 ∩ plateImageReal μ p₂.1 p₂.2} ≃
        {c : InternalCell μ // c.1 ∈ plateLatticeCells μ i j},
      ∀ c, intHookType μ (e c).1 = extHookType ⊥ c.1 := by
  intro K p₁ p₂ ax ay w h
  have hrect := stella_pair_rect_eq hμ hij; refine ⟨hrect, ?_⟩
  have hx1 := boundaryCol_le_boundaryCol (μ := μ) (by omega : i.1 + 1 ≤ K - j.1) (by omega)
  have hx0 := boundaryCol_le_boundaryCol (μ := μ) (by omega : i.1 ≤ K - j.1) (by omega)
  have hy1 := boundaryRow_le_boundaryRow (μ := μ) (by omega : j.1 + 1 ≤ K - i.1) (by omega)
  have hy0 := boundaryRow_le_boundaryRow (μ := μ) (by omega : j.1 ≤ K - i.1) (by omega)
  have haw_eq : ax + w = boundaryCol μ (K - j.1) - boundaryCol μ i.1 := by
    dsimp [ax, w]; simp only [tileWidth_def]
    have := boundaryCol_le_boundaryCol (μ := μ) (Nat.le_add_right i.1 1) (by omega : i.1 + 1 ≤ K)
    omega
  have hay_eq : ay + h = boundaryRow μ (K - i.1) - boundaryRow μ j.1 := by
    dsimp [ay, h]; have := boundaryRow_succ (μ := μ) (r := j.1) (by omega); omega
  have hbox_to : ∀ (b' a' : ℕ),
      ((a' : ℝ), (b' : ℝ)) ∈ plateImageReal μ p₁.1 p₁.2 ∩ plateImageReal μ p₂.1 p₂.2 →
        (boundaryRow μ (K - i.1) - 1 - b', boundaryCol μ (K - j.1) - 1 - a') ∈
          plateLatticeCells μ i j ∧
        (boundaryRow μ (K - i.1) - 1 - b', boundaryCol μ (K - j.1) - 1 - a') ∈ μ ∧
        a' < boundaryCol μ (K - j.1) - boundaryCol μ i.1 ∧
        b' < boundaryRow μ (K - i.1) - boundaryRow μ j.1 := by
    intro b' a' hmem; rw [hrect, Set.mem_prod, Set.mem_Ico, Set.mem_Ico] at hmem
    have ha1 := Nat.cast_le.mp hmem.1.1; have ha2 := Nat.cast_lt.mp hmem.1.2
    have hb1 := Nat.cast_le.mp hmem.2.1; have hb2 := Nat.cast_lt.mp hmem.2.2
    rw [haw_eq] at ha2; rw [hay_eq] at hb2; dsimp [K, ax, ay, w, h] at *
    have hlat : (boundaryRow μ (numDistinctParts μ - i.1) - 1 - b',
        boundaryCol μ (numDistinctParts μ - j.1) - 1 - a') ∈ plateLatticeCells μ i j :=
      mem_plateLatticeCells.mpr ⟨by omega, fun _ ↦ by omega, by omega, fun _ ↦ by omega⟩
    exact ⟨hlat, (mem_youngDiagram_iff_of_mem_plateLatticeCells hlat).mpr hij, ha2, hb2⟩
  have hbox_from : ∀ (b a : ℕ), (b, a) ∈ plateLatticeCells μ i j →
      (((boundaryCol μ (K - j.1) - 1 - a : ℕ) : ℝ),
        ((boundaryRow μ (K - i.1) - 1 - b : ℕ) : ℝ)) ∈
        plateImageReal μ p₁.1 p₁.2 ∩ plateImageReal μ p₂.1 p₂.2 := by
    intro b a hlat; obtain ⟨ha1, ha2, hb1, hb2⟩ := mem_plateLatticeCells.mp hlat
    have ha2' := ha2 (by omega); have hb2' := hb2 (by omega); dsimp [K, ax, ay, w, h] at *
    rw [hrect, Set.mem_prod, Set.mem_Ico, Set.mem_Ico]
    exact ⟨⟨Nat.cast_le.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩,
      ⟨Nat.cast_le.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩⟩
  let toF : {c : ExternalCell ⊥ // ((c.1.2 : ℝ), (c.1.1 : ℝ)) ∈
        plateImageReal μ p₁.1 p₁.2 ∩ plateImageReal μ p₂.1 p₂.2} →
      {c : InternalCell μ // c.1 ∈ plateLatticeCells μ i j} :=
    fun c ↦ ⟨⟨_, (hbox_to c.1.1.1 c.1.1.2 c.2).2.1⟩, (hbox_to c.1.1.1 c.1.1.2 c.2).1⟩
  let invF : {c : InternalCell μ // c.1 ∈ plateLatticeCells μ i j} →
      {c : ExternalCell ⊥ // ((c.1.2 : ℝ), (c.1.1 : ℝ)) ∈
        plateImageReal μ p₁.1 p₁.2 ∩ plateImageReal μ p₂.1 p₂.2} :=
    fun d ↦ ⟨⟨(boundaryRow μ (K - i.1) - 1 - d.1.1.1,
        boundaryCol μ (K - j.1) - 1 - d.1.1.2), YoungDiagram.notMem_bot _⟩,
      hbox_from d.1.1.1 d.1.1.2 d.2⟩
  refine ⟨⟨toF, invF, ?_, ?_⟩, ?_⟩
  · rintro ⟨⟨⟨b', a'⟩, _⟩, hmem⟩; obtain ⟨_, _, ha2, hb2⟩ := hbox_to b' a' hmem
    apply Subtype.ext; apply Subtype.ext; dsimp only [toF, invF, K] at *
    exact Prod.ext (by omega) (by omega)
  · rintro ⟨⟨⟨b, a⟩, _⟩, hlat⟩; obtain ⟨ha1, ha2, hb1, hb2⟩ := mem_plateLatticeCells.mp hlat
    have ha2' := ha2 (by omega); have hb2' := hb2 (by omega)
    apply Subtype.ext; apply Subtype.ext; dsimp only [toF, invF, K] at *
    exact Prod.ext (by omega) (by omega)
  · rintro ⟨⟨⟨b', a'⟩, hbot⟩, hmem⟩; obtain ⟨hlat, hmem_in, ha2, hb2⟩ := hbox_to b' a' hmem
    change (μ.armLength (boundaryRow μ (K - i.1) - 1 - b',
          boundaryCol μ (K - j.1) - 1 - a'),
        μ.legLength (boundaryRow μ (K - i.1) - 1 - b',
          boundaryCol μ (K - j.1) - 1 - a')) = extHookType ⊥ ⟨(b', a'), hbot⟩
    simp only [YoungDiagram.armLength_def, YoungDiagram.legLength_def,
      rowLen_of_mem_plateLatticeCells hlat, colLen_of_mem_plateLatticeCells hlat,
      extHookType_bot ⟨(b', a'), hbot⟩]
    dsimp [K] at *; exact Prod.ext (by omega) (by omega)

/-- Proposition 3.3(iii): any two tectonic plates on the first antidiagonal `i + j = K` have
images intersecting at `(0, 0)` with strictly positive Lebesgue measure. -/
theorem prop_stella_iii {μ : YoungDiagram} {i j α β : Fin (numDistinctParts μ + 1)}
    (hij : i.1 + j.1 = numDistinctParts μ) (hαβ : α.1 + β.1 = numDistinctParts μ) :
    ((0 : ℝ), (0 : ℝ)) ∈ plateImageReal μ i j ∩ plateImageReal μ α β ∧
      0 < MeasureTheory.volume (plateImageReal μ i j ∩ plateImageReal μ α β) := by
  rw [plateImageReal_eq_prod hij.ge, plateImageReal_eq_prod hαβ.ge, Set.prod_inter_prod,
    show numDistinctParts μ - j.1 = i.1 by omega, show numDistinctParts μ - i.1 = j.1 by omega,
    show numDistinctParts μ - β.1 = α.1 by omega, show numDistinctParts μ - α.1 = β.1 by omega]
  have hz : ∀ {bd : ℕ → ℕ} (hm : ∀ r₁ r₂, r₁ < r₂ → r₂ ≤ numDistinctParts μ → bd r₁ < bd r₂)
      (k : Fin (numDistinctParts μ + 1)),
      (0 : ℝ) ∈ shiftedIntervalReal bd (numDistinctParts μ) k k.1 := fun hm k ↦ by
    simp only [shiftedIntervalReal]; split_ifs with hk
    · rw [sub_self]; exact ⟨le_refl 0, sub_pos.mpr (Nat.cast_lt.mpr (hm _ _ (Nat.lt_add_one _) hk))⟩
    · rw [show k.1 = numDistinctParts μ by omega, sub_self]; exact le_refl 0
  have hinter : ∀ {bd : ℕ → ℕ} (hm : ∀ r₁ r₂, r₁ < r₂ → r₂ ≤ numDistinctParts μ → bd r₁ < bd r₂)
      (a b : Fin (numDistinctParts μ + 1)),
      0 < MeasureTheory.volume (shiftedIntervalReal bd (numDistinctParts μ) a a.1 ∩
        shiftedIntervalReal bd (numDistinctParts μ) b b.1) := fun hm a b ↦ by
    simp only [shiftedIntervalReal]; split_ifs with ha hb hb'
    · rw [sub_self, sub_self, Set.Ico_inter_Ico, max_self, Real.volume_Ico, ENNReal.ofReal_pos,
        sub_zero, lt_min_iff]
      exact ⟨sub_pos.mpr (Nat.cast_lt.mpr (hm _ _ (Nat.lt_add_one _) ha)),
        sub_pos.mpr (Nat.cast_lt.mpr (hm _ _ (Nat.lt_add_one _) hb))⟩
    · rw [sub_self, show b.1 = numDistinctParts μ by omega, sub_self, Set.Ico_inter_Ici, max_self,
        Real.volume_Ico, ENNReal.ofReal_pos, sub_zero]
      exact sub_pos.mpr (Nat.cast_lt.mpr (hm _ _ (Nat.lt_add_one _) ha))
    · rw [sub_self, show a.1 = numDistinctParts μ by omega, sub_self, Set.inter_comm,
        Set.Ico_inter_Ici, max_self, Real.volume_Ico, ENNReal.ofReal_pos, sub_zero]
      exact sub_pos.mpr (Nat.cast_lt.mpr (hm _ _ (Nat.lt_add_one _) hb'))
    · rw [show a.1 = numDistinctParts μ by omega, show b.1 = numDistinctParts μ by omega,
        sub_self, Set.Ici_inter_Ici, max_self, Real.volume_Ici]; exact bot_lt_top
  exact ⟨⟨⟨hz (fun _ _ ↦ boundaryCol_lt_boundaryCol) i,
        hz (fun _ _ ↦ boundaryCol_lt_boundaryCol) α⟩,
      ⟨hz (fun _ _ ↦ boundaryRow_lt_boundaryRow) j,
        hz (fun _ _ ↦ boundaryRow_lt_boundaryRow) β⟩⟩,
    volume_prod_pos_of_interval (hinter (fun _ _ ↦ boundaryCol_lt_boundaryCol) i α)
      (hinter (fun _ _ ↦ boundaryRow_lt_boundaryRow) j β)⟩

/-- The `k`-th external antidiagonal (`0 ≤ k ≤ K`): plates `(i, j)` with `i + j = K + k`. -/
@[expose] def tectonicAntidiagonal (μ : YoungDiagram) (k : ℕ) :
    Finset (Fin (numDistinctParts μ + 1) × Fin (numDistinctParts μ + 1)) :=
  Finset.univ.filter fun p ↦ p.1.1 + p.2.1 = numDistinctParts μ + k

@[simp, grind =]
theorem mem_tectonicAntidiagonal {μ : YoungDiagram} {k : ℕ}
    {p : Fin (numDistinctParts μ + 1) × Fin (numDistinctParts μ + 1)} :
    p ∈ tectonicAntidiagonal μ k ↔ p.1.1 + p.2.1 = numDistinctParts μ + k := by
  simp [tectonicAntidiagonal]

theorem tectonicAntidiagonal_subset_plates {μ : YoungDiagram} (k : ℕ)
    {p : Fin (numDistinctParts μ + 1) × Fin (numDistinctParts μ + 1)}
    (hp : p ∈ tectonicAntidiagonal μ k) :
    numDistinctParts μ ≤ p.1.1 + p.2.1 := by
  rw [mem_tectonicAntidiagonal] at hp; omega

theorem biUnion_tectonicAntidiagonal_eq (μ : YoungDiagram) :
    (Finset.range (numDistinctParts μ + 1)).biUnion (tectonicAntidiagonal μ) =
      Finset.univ.filter fun p : Fin (numDistinctParts μ + 1) × Fin (numDistinctParts μ + 1) ↦
        numDistinctParts μ ≤ p.1.1 + p.2.1 := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_tectonicAntidiagonal, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, _, hk⟩; omega
  · intro hle
    exact ⟨p.1.1 + p.2.1 - numDistinctParts μ, by have := p.1.2; have := p.2.2; omega, by omega⟩

theorem iUnion_tectonicAntidiagonal_plateSetReal (μ : YoungDiagram) :
    (⋃ k ∈ Finset.range (numDistinctParts μ + 1),
        ⋃ p ∈ tectonicAntidiagonal μ k, plateSetReal μ p.1 p.2) =
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q ∉ youngDiagramReal μ} := by
  ext ⟨x, y⟩
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, _, p, hp, hmem⟩
    have hij := tectonicAntidiagonal_subset_plates k hp
    have hx : 0 ≤ x := le_trans (Nat.cast_nonneg _) (mem_stripIntervalReal.mp hmem.1).1
    have hy : 0 ≤ y := le_trans (Nat.cast_nonneg _) (mem_stripIntervalReal.mp hmem.2).1
    have hnot : (x, y) ∉ youngDiagramReal μ := by
      rw [mem_youngDiagramReal_iff_of_mem_plateSetReal hmem]; omega
    exact ⟨hx, hy, hnot⟩
  · rintro ⟨hx, hy, hnot⟩
    set K := numDistinctParts μ
    set i := stripIndexReal (boundaryCol μ) K x
    set j := stripIndexReal (boundaryRow μ) K y
    have hmem : (x, y) ∈ plateSetReal μ i j :=
      (mem_plateSetReal_iff_stripIndex hx hy i j).mpr ⟨rfl, rfl⟩
    have hij : K ≤ i.1 + j.1 := by
      by_contra hlt; exact hnot ((mem_youngDiagramReal_iff_of_mem_plateSetReal hmem).mpr (by omega))
    have hi : i.1 < K + 1 := i.2
    have hj : j.1 < K + 1 := j.2
    have hK_eq : K = numDistinctParts μ := rfl
    refine ⟨i.1 + j.1 - K, Finset.mem_range.mpr (by omega), (i, j), ?_, hmem⟩
    rw [mem_tectonicAntidiagonal]
    dsimp only; omega

/-- Counterexample for the 1-based antidiagonal index range `1 ≤ k ≤ K` in `prop:surj`
(`main.tex:547,555`): plate `(K, K)` (1-based `(K + 1, K + 1)`) lies in `ℝ_{\ge 0}^2 \ Y_μ`
(witnessed by `(μ.rowLen 0, μ.colLen 0)`), yet belongs to none of the 1-based antidiagonals
`AD'_k` for `1 ≤ k ≤ K` (`i₁ + j₁ = K + 1 + k`). -/
theorem prop_surj_antidiagonal_omission_counterexample (μ : YoungDiagram) :
    let K := numDistinctParts μ
    let topPlate : Fin (K + 1) × Fin (K + 1) := (⟨K, Nat.lt_succ_self K⟩, ⟨K, Nat.lt_succ_self K⟩)
    let pt : ℝ × ℝ := (μ.rowLen 0, μ.colLen 0)
    pt ∈ plateSetReal μ topPlate.1 topPlate.2 ∧
      0 ≤ pt.1 ∧ 0 ≤ pt.2 ∧ pt ∉ youngDiagramReal μ ∧
      topPlate.1.1 + topPlate.2.1 = K + K ∧
      ∀ k ∈ Finset.Icc 1 K, (topPlate.1.1 + 1) + (topPlate.2.1 + 1) ≠ K + 1 + k := by
  intro K topPlate pt
  have hmem : pt ∈ plateSetReal μ topPlate.1 topPlate.2 := by
    dsimp only [pt, topPlate, K]
    simp only [plateSetReal_def, stripIntervalReal_def, lt_self_iff_false, ↓reduceIte,
      Set.mem_prod, Set.mem_Ici, boundaryCol_numDistinctParts, boundaryRow_numDistinctParts,
      le_refl, and_self]
  have hnot : pt ∉ youngDiagramReal μ := by
    rw [mem_youngDiagramReal_iff_of_mem_plateSetReal hmem]
    dsimp [topPlate]; omega
  refine ⟨hmem, Nat.cast_nonneg _, Nat.cast_nonneg _, hnot, rfl, fun k hk ↦ ?_⟩
  rw [Finset.mem_Icc] at hk; dsimp [topPlate]; omega

private theorem exists_plateImageReal_of_nonneg {μ : YoungDiagram} (hμ : IsThinPartition μ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ i j : Fin (numDistinctParts μ + 1),
      numDistinctParts μ ≤ i.1 + j.1 ∧ (x, y) ∈ plateImageReal μ i j := by
  classical
  set K := numDistinctParts μ
  let P : Fin (K + 1) × Fin (K + 1) → Prop := fun p ↦ K ≤ p.1.1 + p.2.1 ∧
    (boundaryCol μ p.1.1 : ℝ) - boundaryCol μ (K - p.2.1) ≤ x ∧
    (boundaryRow μ p.2.1 : ℝ) - boundaryRow μ (K - p.1.1) ≤ y
  let S := Finset.univ.filter P
  have hS_ne : S.Nonempty := ⟨(⟨K, Nat.lt_succ_self K⟩, ⟨0, Nat.succ_pos K⟩), by
    simp [S, P, hx, hy]⟩
  let M := S.sup fun p ↦ p.1.1 + p.2.1
  let SM := S.filter fun p ↦ p.1.1 + p.2.1 = M
  have hSM_ne : SM.Nonempty := by
    obtain ⟨q, hq, hqM⟩ := Finset.exists_mem_eq_sup S hS_ne (fun p ↦ p.1.1 + p.2.1)
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hqM.symm⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := Finset.exists_mem_eq_sup SM hSM_ne (fun p ↦ p.1.1)
  have hp₀_S : P p₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀_mem).1).2
  have hp₀_sum : p₀.1.1 + p₀.2.1 = M := (Finset.mem_filter.mp hp₀_mem).2
  have hp₀_x : x ∈ shiftedIntervalReal (boundaryCol μ) K p₀.1 (K - p₀.2.1) := by
    simp only [shiftedIntervalReal]; split_ifs with hi
    · refine ⟨hp₀_S.2.1, ?_⟩; by_contra hnot; push Not at hnot
      have hj1 : 1 ≤ p₀.2.1 := by have := hp₀_S.1; omega
      have hfail_y : y < (boundaryRow μ p₀.2.1 : ℝ) - boundaryRow μ (K - (p₀.1.1 + 1)) := by
        by_contra hy'
        have hup : (⟨p₀.1.1 + 1, by omega⟩, p₀.2) ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by dsimp [P]; exact ⟨by omega, hnot, not_lt.mp hy'⟩⟩
        have hleM := Finset.le_sup (f := fun p ↦ p.1.1 + p.2.1) hup; dsimp at hleM; omega
      let p' : Fin (K + 1) × Fin (K + 1) := (⟨p₀.1.1 + 1, by omega⟩, ⟨p₀.2.1 - 1, by omega⟩)
      have hp'_S : p' ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp [p']; omega, ?_, ?_⟩⟩
        · have := Nat.cast_le (α := ℝ).mpr (boundaryCol_le_boundaryCol (μ := μ)
            (by omega : K - p₀.2.1 ≤ K - (p₀.2.1 - 1)) (by omega))
          dsimp [p']; linarith
        · have hth := tileHeight_mono_of_isThin hμ
            (show (⟨K - p₀.1.1 - 1, by omega⟩ : Fin K) ≤ ⟨p₀.2.1 - 1, by omega⟩ from
              Fin.mk_le_mk.mpr (by have := hp₀_S.1; omega))
          have hs1 := boundaryRow_succ (μ := μ) (r := K - p₀.1.1 - 1) (by omega)
          have hs2 := boundaryRow_succ (μ := μ) (r := p₀.2.1 - 1) (by omega)
          rw [show K - p₀.1.1 - 1 + 1 = K - p₀.1.1 by omega] at hs1
          rw [show p₀.2.1 - 1 + 1 = p₀.2.1 by omega] at hs2
          have hsub := cast_sub_le_cast_sub (a := boundaryRow μ (p₀.2.1 - 1))
            (b := boundaryRow μ (K - p₀.1.1 - 1)) (c := boundaryRow μ p₀.2.1)
            (d := boundaryRow μ (K - p₀.1.1)) (by omega)
            (boundaryRow_le_boundaryRow (by have := hp₀_S.1; omega) (by omega))
            (boundaryRow_le_boundaryRow (by have := hp₀_S.1; omega) (by omega))
          rw [show K - p₀.1.1 - 1 = K - (p₀.1.1 + 1) by omega] at hsub
          dsimp [p']; linarith [hp₀_S.2.2]
      have hle_i := Finset.le_sup (f := fun p ↦ p.1.1)
        (show p' ∈ SM from Finset.mem_filter.mpr ⟨hp'_S, by dsimp [p']; omega⟩)
      dsimp [p'] at hle_i; omega
    · have hK : p₀.1.1 = K := by omega
      simpa [hK] using hp₀_S.2.1
  let SM' := SM.filter fun p ↦ x ∈ shiftedIntervalReal (boundaryCol μ) K p.1 (K - p.2.1)
  obtain ⟨p₁, hp₁_mem, hp₁_max⟩ := Finset.exists_mem_eq_sup SM'
    ⟨p₀, Finset.mem_filter.mpr ⟨hp₀_mem, hp₀_x⟩⟩ (fun p ↦ p.2.1)
  have hp₁_SM := (Finset.mem_filter.mp hp₁_mem).1
  have hp₁_S : P p₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁_SM).1).2
  have hp₁_sum : p₁.1.1 + p₁.2.1 = M := (Finset.mem_filter.mp hp₁_SM).2
  have hp₁_x : x ∈ shiftedIntervalReal (boundaryCol μ) K p₁.1 (K - p₁.2.1) :=
    (Finset.mem_filter.mp hp₁_mem).2
  have hp₁_y : y ∈ shiftedIntervalReal (boundaryRow μ) K p₁.2 (K - p₁.1.1) := by
    simp only [shiftedIntervalReal]; split_ifs with hj
    · refine ⟨hp₁_S.2.2, ?_⟩; by_contra hnot; push Not at hnot
      have hi1 : 1 ≤ p₁.1.1 := by have := hp₁_S.1; omega
      have hfail_x : x < (boundaryCol μ p₁.1.1 : ℝ) - boundaryCol μ (K - (p₁.2.1 + 1)) := by
        by_contra hx'
        have hup : (p₁.1, ⟨p₁.2.1 + 1, by omega⟩) ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by dsimp [P]; exact ⟨by omega, not_lt.mp hx', hnot⟩⟩
        have hleM := Finset.le_sup (f := fun p ↦ p.1.1 + p.2.1) hup; dsimp at hleM; omega
      let p'' : Fin (K + 1) × Fin (K + 1) := (⟨p₁.1.1 - 1, by omega⟩, ⟨p₁.2.1 + 1, by omega⟩)
      have hp''_P : P p'' := by
        refine ⟨by dsimp [p'']; omega, ?_, ?_⟩
        · have hth := tileWidth_mono_of_isThin hμ
            (show (⟨K - p₁.2.1 - 1, by omega⟩ : Fin K) ≤ ⟨p₁.1.1 - 1, by omega⟩ from
              Fin.mk_le_mk.mpr (by have := hp₁_S.1; omega))
          simp only [tileWidth_def] at hth
          rw [show K - p₁.2.1 - 1 + 1 = K - p₁.2.1 by omega,
            show p₁.1.1 - 1 + 1 = p₁.1.1 by omega] at hth
          have hm1 := boundaryCol_le_boundaryCol (μ := μ)
            (by omega : K - p₁.2.1 - 1 ≤ K - p₁.2.1) (by omega)
          have hm2 := boundaryCol_le_boundaryCol (μ := μ)
            (by omega : p₁.1.1 - 1 ≤ p₁.1.1) (Nat.le_of_lt_succ p₁.1.2)
          have hsub := cast_sub_le_cast_sub (a := boundaryCol μ (p₁.1.1 - 1))
            (b := boundaryCol μ (K - p₁.2.1 - 1)) (c := boundaryCol μ p₁.1.1)
            (d := boundaryCol μ (K - p₁.2.1)) (by omega)
            (boundaryCol_le_boundaryCol (by have := hp₁_S.1; omega) (by omega))
            (boundaryCol_le_boundaryCol (by have := hp₁_S.1; omega) (by omega))
          rw [show K - p₁.2.1 - 1 = K - (p₁.2.1 + 1) by omega] at hsub
          dsimp [p'']; linarith [hp₁_S.2.1]
        · have := Nat.cast_le (α := ℝ).mpr (boundaryRow_le_boundaryRow (μ := μ)
            (by omega : K - p₁.1.1 ≤ K - (p₁.1.1 - 1)) (by omega))
          dsimp [p'']; linarith
      have hp''_x : x ∈ shiftedIntervalReal (boundaryCol μ) K p''.1 (K - p''.2.1) := by
        simp only [shiftedIntervalReal, show p''.1.1 < K by dsimp [p'']; omega, ↓reduceIte,
          Set.mem_Ico]
        refine ⟨hp''_P.2.1, ?_⟩
        dsimp [p'']; rw [show p₁.1.1 - 1 + 1 = p₁.1.1 by omega]; exact hfail_x
      have hp''_SM : p'' ∈ SM := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp''_P⟩, by dsimp [p'']; omega⟩
      have hle_j := Finset.le_sup (f := fun p ↦ p.2.1)
        (show p'' ∈ SM' from Finset.mem_filter.mpr ⟨hp''_SM, hp''_x⟩)
      dsimp [p''] at hle_j; omega
    · have hK : p₁.2.1 = K := by omega
      simpa [hK] using hp₁_S.2.2
  refine ⟨p₁.1, p₁.2, hp₁_S.1, ?_⟩; rw [plateImageReal_eq_prod hp₁_S.1]; exact ⟨hp₁_x, hp₁_y⟩

/-- Proposition 3.4 (`prop:surj`): for a thin partition `μ`, `tectonicMoveReal μ` maps
`ℝ_{\ge 0}^2 \ Y_μ` surjectively onto `ℝ_{\ge 0}^2`. -/
theorem tectonicMoveReal_surjOn {μ : YoungDiagram} (hμ : IsThinPartition μ) :
    Set.SurjOn (tectonicMoveReal μ)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p ∉ youngDiagramReal μ}
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨i, j, hij, q, hq, heq⟩ := exists_plateImageReal_of_nonneg hμ hx hy
  have hnot : q ∉ youngDiagramReal μ := by
    rw [mem_youngDiagramReal_iff_of_mem_plateSetReal hq]; omega
  exact ⟨q, ⟨le_trans (Nat.cast_nonneg _) (mem_stripIntervalReal.mp hq.1).1,
    le_trans (Nat.cast_nonneg _) (mem_stripIntervalReal.mp hq.2).1, hnot⟩, heq⟩

private theorem mem_shiftedIntervalReal_add {bd : ℕ → ℕ} {K : ℕ} {i : Fin (K + 1)} {s n : ℕ}
    (hn : (n : ℝ) ∈ shiftedIntervalReal bd K i s) :
    bd i.1 ≤ n + bd s ∧ (i.1 < K → n + bd s < bd (i.1 + 1)) := by
  simp only [shiftedIntervalReal] at hn; split_ifs at hn with hi
  · exact ⟨by exact_mod_cast (by linarith [hn.1] : (bd i.1 : ℝ) ≤ n + bd s),
      fun _ ↦ by exact_mod_cast (by linarith [hn.2] : (n : ℝ) + bd s < bd (i.1 + 1))⟩
  · have hK : i.1 = K := by omega
    simp only [Set.mem_Ici] at hn
    exact ⟨by rw [hK]; exact_mod_cast (by linarith : (bd K : ℝ) ≤ n + bd s),
      fun h ↦ absurd h hi⟩

/-- Discrete surjectivity of `tectonicMoveCells μ` for thin partitions `μ`. -/
theorem tectonicMoveCells_surjective {μ : YoungDiagram} (hμ : IsThinPartition μ) :
    Function.Surjective (tectonicMoveCells μ) := by
  intro c'
  obtain ⟨i, j, hij, hmem⟩ := exists_plateImageReal_of_nonneg hμ
    (Nat.cast_nonneg c'.1.2) (Nat.cast_nonneg c'.1.1)
  rw [plateImageReal_eq_prod hij] at hmem
  have hx := mem_shiftedIntervalReal_add hmem.1; have hy := mem_shiftedIntervalReal_add hmem.2
  have hlat : (c'.1.1 + boundaryRow μ (numDistinctParts μ - i.1),
      c'.1.2 + boundaryCol μ (numDistinctParts μ - j.1)) ∈ plateLatticeCells μ i j :=
    mem_plateLatticeCells.mpr ⟨hx.1, hx.2, hy.1, hy.2⟩
  have hcnot : (c'.1.1 + boundaryRow μ (numDistinctParts μ - i.1),
      c'.1.2 + boundaryCol μ (numDistinctParts μ - j.1)) ∉ μ := by
    rw [mem_youngDiagram_iff_of_mem_plateLatticeCells hlat]; omega
  refine ⟨⟨_, hcnot⟩, ?_⟩
  obtain ⟨hi, hj⟩ := (mem_plateLatticeCells_iff_stripIndex i j).mp hlat
  apply Subtype.ext
  refine (tectonicMoveCells_fst μ _).trans ?_; simp only [hi, hj, Nat.add_sub_cancel]

/-! ### Theorem 3.5 (`thm: Bessen_original_thin`): Bessenrodt bijection for thin partitions -/

private theorem shiftedInterval_mem_of_lt {bd : ℕ → ℕ} {K : ℕ}
    (hmono : ∀ r₁ r₂, r₁ < r₂ → r₂ ≤ K → bd r₁ < bd r₂)
    {i : Fin (K + 1)} {s : ℕ} (hs : s ≤ i.1) (x : ℝ)
    (hx : x ∈ shiftedIntervalReal bd K i s) :
    0 ≤ x := by
  simp only [shiftedIntervalReal] at hx
  have hle := Nat.cast_le (α := ℝ).mpr <|
    (eq_or_lt_of_le hs).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hmono s i.1 h (Nat.le_of_lt_succ i.2)).le
  split_ifs at hx
  · linarith [hx.1]
  · simp only [Set.mem_Ici] at hx
    have hK : i.1 = K := by omega
    rw [hK] at hle; linarith

private theorem plateLatticeCells_partition (μ : YoungDiagram) (c : ExternalCell μ) :
    ∃! p : Fin (numDistinctParts μ + 1) × Fin (numDistinctParts μ + 1),
      numDistinctParts μ ≤ p.1.1 + p.2.1 ∧ c.1 ∈ plateLatticeCells μ p.1 p.2 := by
  set i := stripIndexNat (boundaryCol μ) (numDistinctParts μ) c.1.2
  set j := stripIndexNat (boundaryRow μ) (numDistinctParts μ) c.1.1
  have hc : c.1 ∈ plateLatticeCells μ i j :=
    (mem_plateLatticeCells_iff_stripIndex i j).mpr ⟨rfl, rfl⟩
  have hij : numDistinctParts μ ≤ i.1 + j.1 := by
    by_contra hlt; exact c.2 ((mem_youngDiagram_iff_of_mem_plateLatticeCells hc).mpr (by omega))
  refine ⟨(i, j), ⟨hij, hc⟩, ?_⟩
  rintro ⟨i', j'⟩ ⟨_, hc'⟩
  obtain ⟨rfl, rfl⟩ := (mem_plateLatticeCells_iff_stripIndex i' j').mp hc'
  rfl

private theorem tectonicMoveCells_mem_plateImageReal (μ : YoungDiagram) (c : ExternalCell μ)
    {i j : Fin (numDistinctParts μ + 1)} (hc : c.1 ∈ plateLatticeCells μ i j) :
    (((tectonicMoveCells μ c).1.2 : ℝ), ((tectonicMoveCells μ c).1.1 : ℝ)) ∈
      plateImageReal μ i j := by
  refine ⟨((c.1.2 : ℝ), (c.1.1 : ℝ)), mem_plateLatticeCells_iff_mem_plateSetReal.mp hc, ?_⟩
  have hij : numDistinctParts μ ≤ i.1 + j.1 := by
    by_contra hlt; exact c.2 ((mem_youngDiagram_iff_of_mem_plateLatticeCells hc).mpr (by omega))
  obtain ⟨hi, hj⟩ := (mem_plateLatticeCells_iff_stripIndex i j).mp hc
  rw [tectonicMoveReal_of_mem_plateSetReal hij
    (mem_plateLatticeCells_iff_mem_plateSetReal.mp hc)]
  have hfst := tectonicMoveCells_fst μ c
  rw [hi, hj] at hfst
  obtain ⟨ha1, _, hb1, _⟩ := mem_plateLatticeCells.mp hc
  have ha_le : boundaryCol μ (numDistinctParts μ - j.1) ≤ c.1.2 :=
    (boundaryCol_le_boundaryCol (by omega) (Nat.le_of_lt_succ i.2)).trans ha1
  have hb_le : boundaryRow μ (numDistinctParts μ - i.1) ≤ c.1.1 :=
    (boundaryRow_le_boundaryRow (by omega) (Nat.le_of_lt_succ j.2)).trans hb1
  rw [hfst]; dsimp only
  rw [Nat.cast_sub ha_le, Nat.cast_sub hb_le]

private def plateOfCell (μ : YoungDiagram) (c : ExternalCell μ) :
    Fin (numDistinctParts μ + 1) × Fin (numDistinctParts μ + 1) :=
  (stripIndexNat (boundaryCol μ) (numDistinctParts μ) c.1.2,
    stripIndexNat (boundaryRow μ) (numDistinctParts μ) c.1.1)

private theorem plateOfCell_mem (μ : YoungDiagram) (c : ExternalCell μ) :
    c.1 ∈ plateLatticeCells μ (plateOfCell μ c).1 (plateOfCell μ c).2 :=
  (mem_plateLatticeCells_iff_stripIndex _ _).mpr ⟨rfl, rfl⟩

private theorem plateOfCell_sum_ge (μ : YoungDiagram) (c : ExternalCell μ) :
    numDistinctParts μ ≤ (plateOfCell μ c).1.1 + (plateOfCell μ c).2.1 := by
  by_contra hlt
  exact c.2 ((mem_youngDiagram_iff_of_mem_plateLatticeCells (plateOfCell_mem μ c)).mpr (by omega))

private theorem tectonicMoveCells_injOn_plate (μ : YoungDiagram)
    (p : Fin (numDistinctParts μ + 1) × Fin (numDistinctParts μ + 1))
    (c₁ c₂ : ExternalCell μ) (h1 : plateOfCell μ c₁ = p) (h2 : plateOfCell μ c₂ = p)
    (heq : tectonicMoveCells μ c₁ = tectonicMoveCells μ c₂) : c₁ = c₂ := by
  rcases p with ⟨i, j⟩
  have h1' : stripIndexNat (boundaryCol μ) (numDistinctParts μ) c₁.1.2 = i ∧
      stripIndexNat (boundaryRow μ) (numDistinctParts μ) c₁.1.1 = j := Prod.mk.inj h1
  have h2' : stripIndexNat (boundaryCol μ) (numDistinctParts μ) c₂.1.2 = i ∧
      stripIndexNat (boundaryRow μ) (numDistinctParts μ) c₂.1.1 = j := Prod.mk.inj h2
  have hc1 := (mem_plateLatticeCells_iff_stripIndex i j).mpr h1'
  have hc2 := (mem_plateLatticeCells_iff_stripIndex i j).mpr h2'
  obtain ⟨ha1, _, hb1, _⟩ := mem_plateLatticeCells.mp hc1
  obtain ⟨ha2, _, hb2, _⟩ := mem_plateLatticeCells.mp hc2
  have hij : numDistinctParts μ ≤ i.1 + j.1 := by
    by_contra hlt
    exact c₁.2 ((mem_youngDiagram_iff_of_mem_plateLatticeCells hc1).mpr (by omega))
  have ha1_le := (boundaryCol_le_boundaryCol (by omega : numDistinctParts μ - j.1 ≤ i.1)
    (Nat.le_of_lt_succ i.2)).trans ha1
  have hb1_le := (boundaryRow_le_boundaryRow (by omega : numDistinctParts μ - i.1 ≤ j.1)
    (Nat.le_of_lt_succ j.2)).trans hb1
  have ha2_le := (boundaryCol_le_boundaryCol (by omega : numDistinctParts μ - j.1 ≤ i.1)
    (Nat.le_of_lt_succ i.2)).trans ha2
  have hb2_le := (boundaryRow_le_boundaryRow (by omega : numDistinctParts μ - i.1 ≤ j.1)
    (Nat.le_of_lt_succ j.2)).trans hb2
  have hf1 := tectonicMoveCells_fst μ c₁; rw [h1'.1, h1'.2] at hf1
  have hf2 := tectonicMoveCells_fst μ c₂; rw [h2'.1, h2'.2] at hf2
  have hfst := congrArg (fun x : ExternalCell ⊥ ↦ x.1) heq
  rw [hf1, hf2] at hfst
  obtain ⟨hb_eq, ha_eq⟩ := Prod.mk.inj hfst
  apply Subtype.ext; exact Prod.ext (by omega) (by omega)

private noncomputable def thinBasePlateFinset {μ : YoungDiagram} (_hμ : IsThinPartition μ)
    (c' : ExternalCell ⊥) :
    Finset (Fin (numDistinctParts μ + 1) ×ₗ Fin (numDistinctParts μ + 1)) :=
  @Finset.filter _
    (fun p : Fin (numDistinctParts μ + 1) ×ₗ Fin (numDistinctParts μ + 1) ↦
      numDistinctParts μ ≤ (ofLex p).1.1 + (ofLex p).2.1 ∧
        ((c'.1.2 : ℝ), (c'.1.1 : ℝ)) ∈ plateImageReal μ (ofLex p).1 (ofLex p).2)
    (Classical.decPred _) Finset.univ

private theorem mem_thinBasePlateFinset {μ : YoungDiagram} (hμ : IsThinPartition μ)
    (c' : ExternalCell ⊥) (p : Fin (numDistinctParts μ + 1) ×ₗ Fin (numDistinctParts μ + 1)) :
    p ∈ thinBasePlateFinset hμ c' ↔
      numDistinctParts μ ≤ (ofLex p).1.1 + (ofLex p).2.1 ∧
        ((c'.1.2 : ℝ), (c'.1.1 : ℝ)) ∈ plateImageReal μ (ofLex p).1 (ofLex p).2 := by
  classical
  unfold thinBasePlateFinset
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem thinBasePlateFinset_nonempty {μ : YoungDiagram} (hμ : IsThinPartition μ)
    (c' : ExternalCell ⊥) : (thinBasePlateFinset hμ c').Nonempty := by
  obtain ⟨i, j, hij, hmem⟩ := exists_plateImageReal_of_nonneg hμ
    (Nat.cast_nonneg c'.1.2) (Nat.cast_nonneg c'.1.1)
  exact ⟨toLex (i, j), (mem_thinBasePlateFinset hμ c' _).mpr ⟨hij, hmem⟩⟩

private noncomputable def thinBasePlate {μ : YoungDiagram} (hμ : IsThinPartition μ)
    (c' : ExternalCell ⊥) :
    Fin (numDistinctParts μ + 1) × Fin (numDistinctParts μ + 1) :=
  ofLex ((thinBasePlateFinset hμ c').min' (thinBasePlateFinset_nonempty hμ c'))

private theorem thinBasePlate_mem {μ : YoungDiagram} (hμ : IsThinPartition μ)
    (c' : ExternalCell ⊥) :
    numDistinctParts μ ≤ (thinBasePlate hμ c').1.1 + (thinBasePlate hμ c').2.1 ∧
      ((c'.1.2 : ℝ), (c'.1.1 : ℝ)) ∈
        plateImageReal μ (thinBasePlate hμ c').1 (thinBasePlate hμ c').2 :=
  (mem_thinBasePlateFinset hμ c' _).mp
    ((thinBasePlateFinset hμ c').min'_mem (thinBasePlateFinset_nonempty hμ c'))

private theorem thinBasePlate_min {μ : YoungDiagram} (hμ : IsThinPartition μ)
    (c' : ExternalCell ⊥) (p : Fin (numDistinctParts μ + 1) × Fin (numDistinctParts μ + 1))
    (hp1 : numDistinctParts μ ≤ p.1.1 + p.2.1)
    (hp2 : ((c'.1.2 : ℝ), (c'.1.1 : ℝ)) ∈ plateImageReal μ p.1 p.2) :
    toLex (thinBasePlate hμ c') ≤ toLex p :=
  Finset.min'_le _ (toLex p) ((mem_thinBasePlateFinset hμ c' (toLex p)).mpr ⟨hp1, hp2⟩)

private noncomputable def thinSection {μ : YoungDiagram} (hμ : IsThinPartition μ)
    (c' : ExternalCell ⊥) : ExternalCell μ :=
  let K := numDistinctParts μ
  let i := (thinBasePlate hμ c').1
  let j := (thinBasePlate hμ c').2
  have hprod : ((c'.1.2 : ℝ), (c'.1.1 : ℝ)) ∈
      shiftedIntervalReal (boundaryCol μ) K i (K - j.1) ×ˢ
        shiftedIntervalReal (boundaryRow μ) K j (K - i.1) := by
    rw [← plateImageReal_eq_prod (thinBasePlate_mem hμ c').1]
    exact (thinBasePlate_mem hμ c').2
  have hlat : (c'.1.1 + boundaryRow μ (K - i.1), c'.1.2 + boundaryCol μ (K - j.1)) ∈
      plateLatticeCells μ i j :=
    mem_plateLatticeCells.mpr
      ⟨(mem_shiftedIntervalReal_add hprod.1).1, (mem_shiftedIntervalReal_add hprod.1).2,
       (mem_shiftedIntervalReal_add hprod.2).1, (mem_shiftedIntervalReal_add hprod.2).2⟩
  ⟨(c'.1.1 + boundaryRow μ (K - i.1), c'.1.2 + boundaryCol μ (K - j.1)), by
    have hij := (thinBasePlate_mem hμ c').1
    rw [mem_youngDiagram_iff_of_mem_plateLatticeCells hlat]; omega⟩

private theorem plateOfCell_thinSection {μ : YoungDiagram} (hμ : IsThinPartition μ)
    (c' : ExternalCell ⊥) : plateOfCell μ (thinSection hμ c') = thinBasePlate hμ c' := by
  set K := numDistinctParts μ
  set i := (thinBasePlate hμ c').1
  set j := (thinBasePlate hμ c').2
  have hprod : ((c'.1.2 : ℝ), (c'.1.1 : ℝ)) ∈
      shiftedIntervalReal (boundaryCol μ) K i (K - j.1) ×ˢ
        shiftedIntervalReal (boundaryRow μ) K j (K - i.1) := by
    rw [← plateImageReal_eq_prod (thinBasePlate_mem hμ c').1]
    exact (thinBasePlate_mem hμ c').2
  have hlat : (thinSection hμ c').1 ∈ plateLatticeCells μ i j :=
    mem_plateLatticeCells.mpr
      ⟨(mem_shiftedIntervalReal_add hprod.1).1, (mem_shiftedIntervalReal_add hprod.1).2,
       (mem_shiftedIntervalReal_add hprod.2).1, (mem_shiftedIntervalReal_add hprod.2).2⟩
  obtain ⟨hi, hj⟩ := (mem_plateLatticeCells_iff_stripIndex i j).mp hlat
  exact Prod.ext hi hj

private theorem thinSection_right_inverse {μ : YoungDiagram} (hμ : IsThinPartition μ)
    (c' : ExternalCell ⊥) : tectonicMoveCells μ (thinSection hμ c') = c' := by
  have hlat : (thinSection hμ c').1 ∈
      plateLatticeCells μ (thinBasePlate hμ c').1 (thinBasePlate hμ c').2 :=
    (mem_plateLatticeCells_iff_stripIndex _ _).mpr
      (Prod.mk.inj (plateOfCell_thinSection hμ c'))
  obtain ⟨hi, hj⟩ := (mem_plateLatticeCells_iff_stripIndex _ _).mp hlat
  apply Subtype.ext; refine (tectonicMoveCells_fst μ (thinSection hμ c')).trans ?_
  change ((thinSection hμ c').1.1 - boundaryRow μ (numDistinctParts μ -
        (stripIndexNat (boundaryCol μ) (numDistinctParts μ) (thinSection hμ c').1.2).1),
      (thinSection hμ c').1.2 - boundaryCol μ (numDistinctParts μ -
        (stripIndexNat (boundaryRow μ) (numDistinctParts μ) (thinSection hμ c').1.1).1)) = c'.1
  rw [hi, hj]; dsimp [thinSection]; simp

private theorem thinSection_injective {μ : YoungDiagram} (hμ : IsThinPartition μ) :
    Function.Injective (thinSection hμ) := fun c₁ c₂ heq ↦ by
  have := congrArg (tectonicMoveCells μ) heq
  rwa [thinSection_right_inverse hμ c₁, thinSection_right_inverse hμ c₂] at this

private theorem mem_range_thinSection_iff {μ : YoungDiagram} (hμ : IsThinPartition μ)
    (d : ExternalCell μ) :
    d ∈ Set.range (thinSection hμ) ↔
      plateOfCell μ d = thinBasePlate hμ (tectonicMoveCells μ d) := by
  constructor
  · rintro ⟨c', rfl⟩
    rw [thinSection_right_inverse hμ c', plateOfCell_thinSection hμ c']
  · intro hp
    refine ⟨tectonicMoveCells μ d, ?_⟩
    apply tectonicMoveCells_injOn_plate μ (plateOfCell μ d) _ d
      ((plateOfCell_thinSection hμ _).trans hp.symm) rfl
    rw [thinSection_right_inverse hμ]

private theorem mem_plateImageReal_first_antidiag_step {μ : YoungDiagram} (hμ : IsThinPartition μ)
    {b p₁ : Fin (numDistinctParts μ + 1) × Fin (numDistinctParts μ + 1)} {x : ℝ × ℝ}
    (hb : b.1.1 + b.2.1 = numDistinctParts μ) (hp1 : p₁.1.1 + p₁.2.1 = numDistinctParts μ)
    (hlt : b.1.1 < p₁.1.1) (hxb : x ∈ plateImageReal μ b.1 b.2)
    (hxp1 : x ∈ plateImageReal μ p₁.1 p₁.2) :
    x ∈ plateImageReal μ ⟨p₁.1.1 - 1, by omega⟩ ⟨p₁.2.1 + 1, by omega⟩ := by
  have hp1_1 : 1 ≤ p₁.1.1 := by omega
  have hp1_2 : p₁.2.1 < numDistinctParts μ := by omega
  let p₂ : Fin (numDistinctParts μ + 1) × Fin (numDistinctParts μ + 1) :=
    (⟨p₁.1.1 - 1, by omega⟩, ⟨p₁.2.1 + 1, by omega⟩)
  have hp2 : numDistinctParts μ ≤ p₂.1.1 + p₂.2.1 := by dsimp [p₂]; omega
  rw [plateImageReal_eq_prod hb.ge] at hxb
  rw [plateImageReal_eq_prod hp1.ge] at hxp1
  change x ∈ plateImageReal μ p₂.1 p₂.2
  rw [plateImageReal_eq_prod hp2]
  have hbx : numDistinctParts μ - b.2.1 = b.1.1 := by omega
  have hp1y : numDistinctParts μ - p₁.1.1 = p₁.2.1 := by omega
  have hp2x : numDistinctParts μ - p₂.2.1 = p₂.1.1 := by dsimp [p₂]; omega
  have hp2y : numDistinctParts μ - p₂.1.1 = p₂.2.1 := by dsimp [p₂]; omega
  have hx1 := hxb.1; rw [hbx] at hx1
  have hy1 := hxp1.2; rw [hp1y] at hy1
  rw [hp2x, hp2y]
  constructor
  · have hb_lt : b.1.1 < numDistinctParts μ := by omega
    have hp2_lt : p₂.1.1 < numDistinctParts μ := by dsimp [p₂]; omega
    simp only [shiftedIntervalReal, hb_lt, hp2_lt, ↓reduceIte, sub_self, Set.mem_Ico] at hx1 ⊢
    have hth := tileWidth_mono_of_isThin hμ
      (show (⟨b.1.1, hb_lt⟩ : Fin (numDistinctParts μ)) ≤ ⟨p₂.1.1, hp2_lt⟩ from
        Fin.mk_le_mk.mpr (by dsimp [p₂]; omega))
    simp only [tileWidth_def] at hth
    have h1 := boundaryCol_le_boundaryCol (μ := μ) (Nat.le_add_right b.1.1 1) hb_lt
    have h2 := boundaryCol_le_boundaryCol (μ := μ) (Nat.le_add_right p₂.1.1 1) hp2_lt
    have hcast := cast_sub_le_cast_sub hth h1 h2
    exact ⟨hx1.1, lt_of_lt_of_le hx1.2 hcast⟩
  · have hp1_lt : p₁.2.1 < numDistinctParts μ := by omega
    simp only [shiftedIntervalReal, hp1_lt, ↓reduceIte, sub_self, Set.mem_Ico] at hy1
    simp only [shiftedIntervalReal]
    split_ifs with hp2_lt
    · rw [sub_self, Set.mem_Ico]
      have hth := tileHeight_mono_of_isThin hμ
        (show (⟨p₁.2.1, hp1_lt⟩ : Fin (numDistinctParts μ)) ≤ ⟨p₂.2.1, hp2_lt⟩ from
          Fin.mk_le_mk.mpr (by dsimp [p₂]; omega))
      have hs1 := boundaryRow_succ (μ := μ) (r := p₁.2.1) hp1_lt
      have hs2 := boundaryRow_succ (μ := μ) (r := p₂.2.1) hp2_lt
      have h1 := boundaryRow_le_boundaryRow (μ := μ) (Nat.le_add_right p₁.2.1 1) hp1_lt
      have h2 := boundaryRow_le_boundaryRow (μ := μ) (Nat.le_add_right p₂.2.1 1) hp2_lt
      have hcast := cast_sub_le_cast_sub (by omega :
        boundaryRow μ (p₁.2.1 + 1) - boundaryRow μ p₁.2.1 ≤
          boundaryRow μ (p₂.2.1 + 1) - boundaryRow μ p₂.2.1) h1 h2
      exact ⟨hy1.1, lt_of_lt_of_le hy1.2 hcast⟩
    · rw [show p₂.2.1 = numDistinctParts μ by dsimp [p₂] at hp2_lt ⊢; omega, sub_self]
      exact hy1.1

private theorem notMem_range_thinSection_iff {μ : YoungDiagram} (hμ : IsThinPartition μ)
    (d : ExternalCell μ) :
    d ∉ Set.range (thinSection hμ) ↔
      ∃ (i j : Fin (numDistinctParts μ + 1)) (hij : i.1 + j.1 < numDistinctParts μ),
        let K := numDistinctParts μ
        let p₁ : Fin (K + 1) × Fin (K + 1) := (⟨K - j.1, by omega⟩, ⟨K - 1 - i.1, by omega⟩)
        let p₂ : Fin (K + 1) × Fin (K + 1) := (⟨K - 1 - j.1, by omega⟩, ⟨K - i.1, by omega⟩)
        (((tectonicMoveCells μ d).1.2 : ℝ), ((tectonicMoveCells μ d).1.1 : ℝ)) ∈
          plateImageReal μ p₁.1 p₁.2 ∩ plateImageReal μ p₂.1 p₂.2 ∧
        plateOfCell μ d = p₁ := by
  set K := numDistinctParts μ
  set c' := tectonicMoveCells μ d
  set x := ((c'.1.2 : ℝ), (c'.1.1 : ℝ))
  have hxd : x ∈ plateImageReal μ (plateOfCell μ d).1 (plateOfCell μ d).2 :=
    tectonicMoveCells_mem_plateImageReal μ d (plateOfCell_mem μ d)
  have hxb : x ∈ plateImageReal μ (thinBasePlate hμ c').1 (thinBasePlate hμ c').2 :=
    (thinBasePlate_mem hμ c').2
  rw [mem_range_thinSection_iff]; constructor
  · intro hne
    have hlt : toLex (thinBasePlate hμ c') < toLex (plateOfCell μ d) :=
      lt_of_le_of_ne (thinBasePlate_min hμ c' (plateOfCell μ d) (plateOfCell_sum_ge μ d) hxd)
        (fun h ↦ hne (congrArg ofLex h).symm)
    have hdisj : ¬ Disjoint (plateImageReal μ (thinBasePlate hμ c').1 (thinBasePlate hμ c').2)
        (plateImageReal μ (plateOfCell μ d).1 (plateOfCell μ d).2) :=
      Set.not_disjoint_iff.mpr ⟨x, hxb, hxd⟩
    by_contra hno
    rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨h1, h2⟩
    · have h1' : (thinBasePlate hμ c').1.1 < (plateOfCell μ d).1.1 := Fin.lt_def.mp h1
      by_cases hfirst : (thinBasePlate hμ c').1.1 + (thinBasePlate hμ c').2.1 = K ∧
          (plateOfCell μ d).1.1 + (plateOfCell μ d).2.1 = K
      · have hp2_lt : (plateOfCell μ d).2.1 < K := by omega
        have hij_lt : (K - 1 - (plateOfCell μ d).2.1) + (K - (plateOfCell μ d).1.1) < K := by
          omega
        apply hno ⟨⟨K - 1 - (plateOfCell μ d).2.1, by omega⟩,
          ⟨K - (plateOfCell μ d).1.1, by omega⟩, hij_lt, ?_⟩
        have hp1_eq : ((⟨K - (K - (plateOfCell μ d).1.1), by omega⟩,
            ⟨K - 1 - (K - 1 - (plateOfCell μ d).2.1), by omega⟩) : Fin (K + 1) × Fin (K + 1)) =
            ((plateOfCell μ d).1, (plateOfCell μ d).2) := by
          ext <;> dsimp <;> omega
        have hp2_eq : ((⟨K - 1 - (K - (plateOfCell μ d).1.1), by omega⟩,
            ⟨K - (K - 1 - (plateOfCell μ d).2.1), by omega⟩) : Fin (K + 1) × Fin (K + 1)) =
            (⟨(plateOfCell μ d).1.1 - 1, by omega⟩, ⟨(plateOfCell μ d).2.1 + 1, by omega⟩) := by
          ext <;> dsimp <;> omega
        have hx_step := mem_plateImageReal_first_antidiag_step hμ hfirst.1 hfirst.2 h1' hxb hxd
        refine ⟨⟨?_, ?_⟩, hp1_eq.symm ▸ rfl⟩
        · convert hxd using 2 <;> [exact congrArg Prod.fst hp1_eq;
            exact congrArg Prod.snd hp1_eq]
        · convert hx_step using 2 <;> [exact congrArg Prod.fst hp2_eq;
            exact congrArg Prod.snd hp2_eq]
      · by_cases hcond :
            (plateOfCell μ d).1.1 = (thinBasePlate hμ c').1.1 + 1 ∧
            (thinBasePlate hμ c').1.1 + 1 ≤ K ∧
            (thinBasePlate hμ c').2.1 = (plateOfCell μ d).2.1 + 1
        · have hij_lt : (K - 1 - (plateOfCell μ d).2.1) + (K - (plateOfCell μ d).1.1) < K := by
            have := plateOfCell_sum_ge μ d; have := (thinBasePlate_mem hμ c').1; omega
          apply hno ⟨⟨K - 1 - (plateOfCell μ d).2.1, by omega⟩,
            ⟨K - (plateOfCell μ d).1.1, by omega⟩, hij_lt, ?_⟩
          have hp1_eq : ((⟨K - (K - (plateOfCell μ d).1.1), by omega⟩,
              ⟨K - 1 - (K - 1 - (plateOfCell μ d).2.1), by omega⟩) : Fin (K + 1) × Fin (K + 1)) =
              ((plateOfCell μ d).1, (plateOfCell μ d).2) := by
            ext <;> dsimp <;> omega
          have hp2_eq : ((⟨K - 1 - (K - (plateOfCell μ d).1.1), by omega⟩,
              ⟨K - (K - 1 - (plateOfCell μ d).2.1), by omega⟩) : Fin (K + 1) × Fin (K + 1)) =
              ((thinBasePlate hμ c').1, (thinBasePlate hμ c').2) := by
            ext <;> dsimp <;> omega
          refine ⟨⟨?_, ?_⟩, hp1_eq.symm ▸ rfl⟩
          · convert hxd using 2 <;> [exact congrArg Prod.fst hp1_eq;
              exact congrArg Prod.snd hp1_eq]
          · convert hxb using 2 <;> [exact congrArg Prod.fst hp2_eq;
              exact congrArg Prod.snd hp2_eq]
        · exact hdisj (plateImageReal_disjoint_of_ne hμ (thinBasePlate_mem hμ c').1
            (plateOfCell_sum_ge μ d) (fun h ↦ hne h.symm) hcond
            (fun ⟨ha, _⟩ ↦ by omega) hfirst)
    · have h1' : (thinBasePlate hμ c').1.1 = (plateOfCell μ d).1.1 := congrArg Fin.val h1
      have h2' : (thinBasePlate hμ c').2.1 < (plateOfCell μ d).2.1 := Fin.lt_def.mp h2
      have hfirst : ¬ ((thinBasePlate hμ c').1.1 + (thinBasePlate hμ c').2.1 = K ∧
          (plateOfCell μ d).1.1 + (plateOfCell μ d).2.1 = K) := by
        intro ⟨hs1, hs2⟩; have := (thinBasePlate_mem hμ c').1; omega
      exact hdisj (plateImageReal_disjoint_of_ne hμ (thinBasePlate_mem hμ c').1
        (plateOfCell_sum_ge μ d) (fun h ↦ hne h.symm) (fun ⟨ha, _⟩ ↦ by omega)
        (fun ⟨ha, _⟩ ↦ by omega) hfirst)
  · rintro ⟨i, j, hij, hp⟩ heq
    set p₁ : Fin (K + 1) × Fin (K + 1) := (⟨K - j.1, by omega⟩, ⟨K - 1 - i.1, by omega⟩)
    set p₂ : Fin (K + 1) × Fin (K + 1) := (⟨K - 1 - j.1, by omega⟩, ⟨K - i.1, by omega⟩)
    have hp2_lt : toLex p₂ < toLex p₁ :=
      Prod.Lex.lt_iff.mpr (Or.inl (Fin.mk_lt_mk.mpr (by omega)))
    have hp2_hij : K ≤ p₂.1.1 + p₂.2.1 := by dsimp [p₂]; omega
    have hle := thinBasePlate_min hμ c' p₂ hp2_hij hp.1.2
    rw [← heq, hp.2] at hle; exact not_lt_of_ge hle hp2_lt

private theorem thinOverlapUniqueTile {μ : YoungDiagram} (hμ : IsThinPartition μ)
    (d : ExternalCell μ) (hd : d ∉ Set.range (thinSection hμ)) :
    ∃! ij : {p : Fin (numDistinctParts μ + 1) × Fin (numDistinctParts μ + 1) //
        p.1.1 + p.2.1 < numDistinctParts μ},
      let K := numDistinctParts μ
      let p₁ : Fin (K + 1) × Fin (K + 1) :=
        (⟨K - ij.1.2.1, by omega⟩, ⟨K - 1 - ij.1.1.1, by omega⟩)
      let p₂ : Fin (K + 1) × Fin (K + 1) :=
        (⟨K - 1 - ij.1.2.1, by omega⟩, ⟨K - ij.1.1.1, by omega⟩)
      (((tectonicMoveCells μ d).1.2 : ℝ), ((tectonicMoveCells μ d).1.1 : ℝ)) ∈
        plateImageReal μ p₁.1 p₁.2 ∩ plateImageReal μ p₂.1 p₂.2 ∧
      plateOfCell μ d = p₁ := by
  obtain ⟨i, j, hij, h⟩ := (notMem_range_thinSection_iff hμ d).mp hd
  refine ⟨⟨(i, j), hij⟩, h, ?_⟩
  rintro ⟨⟨i', j'⟩, hij'⟩ ⟨_, hp'⟩
  dsimp only at hij hij'
  have h1 := congrArg (fun p : Fin (numDistinctParts μ + 1) × Fin (numDistinctParts μ + 1) ↦ p.1.1)
    (h.2.symm.trans hp')
  have h2 := congrArg (fun p : Fin (numDistinctParts μ + 1) × Fin (numDistinctParts μ + 1) ↦ p.2.1)
    (h.2.symm.trans hp')
  change numDistinctParts μ - j.1 = numDistinctParts μ - j'.1 at h1
  change numDistinctParts μ - 1 - i.1 = numDistinctParts μ - 1 - i'.1 at h2
  have hi_lt : i.1 < numDistinctParts μ := by omega
  have hj_lt : j.1 < numDistinctParts μ := by omega
  have hi'_lt : i'.1 < numDistinctParts μ := by omega
  have hj'_lt : j'.1 < numDistinctParts μ := by omega
  have hi_eq : i'.1 = i.1 := by omega
  have hj_eq : j'.1 = j.1 := by omega
  exact Subtype.ext (Prod.ext (Fin.ext hi_eq) (Fin.ext hj_eq))

private noncomputable def thinOverlapTileEquiv {μ : YoungDiagram} (hμ : IsThinPartition μ)
    (i j : Fin (numDistinctParts μ + 1)) (hij : i.1 + j.1 < numDistinctParts μ) :
    {c : ExternalCell ⊥ // ((c.1.2 : ℝ), (c.1.1 : ℝ)) ∈
      plateImageReal μ ⟨numDistinctParts μ - j.1, by omega⟩
        ⟨numDistinctParts μ - 1 - i.1, by omega⟩ ∩
      plateImageReal μ ⟨numDistinctParts μ - 1 - j.1, by omega⟩
        ⟨numDistinctParts μ - i.1, by omega⟩} ≃
      {c : InternalCell μ // c.1 ∈ plateLatticeCells μ i j} :=
  (prop_stella_ii hμ hij).2.choose

private theorem thinOverlapTileEquiv_hookType {μ : YoungDiagram} (hμ : IsThinPartition μ)
    (i j : Fin (numDistinctParts μ + 1)) (hij : i.1 + j.1 < numDistinctParts μ)
    (c : {c : ExternalCell ⊥ // ((c.1.2 : ℝ), (c.1.1 : ℝ)) ∈
      plateImageReal μ ⟨numDistinctParts μ - j.1, by omega⟩
        ⟨numDistinctParts μ - 1 - i.1, by omega⟩ ∩
      plateImageReal μ ⟨numDistinctParts μ - 1 - j.1, by omega⟩
        ⟨numDistinctParts μ - i.1, by omega⟩}) :
    intHookType μ (thinOverlapTileEquiv hμ i j hij c).1 = extHookType ⊥ c.1 :=
  (prop_stella_ii hμ hij).2.choose_spec c

private noncomputable def thinOverlapPullback (μ : YoungDiagram)
    (i j : Fin (numDistinctParts μ + 1)) (hij : i.1 + j.1 < numDistinctParts μ)
    (c' : {c : ExternalCell ⊥ // ((c.1.2 : ℝ), (c.1.1 : ℝ)) ∈
      plateImageReal μ ⟨numDistinctParts μ - j.1, by omega⟩
        ⟨numDistinctParts μ - 1 - i.1, by omega⟩ ∩
      plateImageReal μ ⟨numDistinctParts μ - 1 - j.1, by omega⟩
        ⟨numDistinctParts μ - i.1, by omega⟩}) :
    {d : ExternalCell μ //
      plateOfCell μ d =
        (⟨numDistinctParts μ - j.1, by omega⟩, ⟨numDistinctParts μ - 1 - i.1, by omega⟩) ∧
      tectonicMoveCells μ d = c'.1} := by
  let p₁ : Fin (numDistinctParts μ + 1) × Fin (numDistinctParts μ + 1) :=
    (⟨numDistinctParts μ - j.1, by omega⟩, ⟨numDistinctParts μ - 1 - i.1, by omega⟩)
  have hp1_hij : numDistinctParts μ ≤ p₁.1.1 + p₁.2.1 := by dsimp [p₁]; omega
  have hprod : ((c'.1.1.2 : ℝ), (c'.1.1.1 : ℝ)) ∈
      shiftedIntervalReal (boundaryCol μ) (numDistinctParts μ) p₁.1 (numDistinctParts μ - p₁.2.1) ×ˢ
        shiftedIntervalReal (boundaryRow μ) (numDistinctParts μ) p₁.2
          (numDistinctParts μ - p₁.1.1) := by
    rw [← plateImageReal_eq_prod hp1_hij]; exact c'.2.1
  have hx := mem_shiftedIntervalReal_add hprod.1
  have hy := mem_shiftedIntervalReal_add hprod.2
  have hlat : (c'.1.1.1 + boundaryRow μ (numDistinctParts μ - p₁.1.1),
      c'.1.1.2 + boundaryCol μ (numDistinctParts μ - p₁.2.1)) ∈ plateLatticeCells μ p₁.1 p₁.2 :=
    mem_plateLatticeCells.mpr ⟨hx.1, hx.2, hy.1, hy.2⟩
  have hcnot : (c'.1.1.1 + boundaryRow μ (numDistinctParts μ - p₁.1.1),
      c'.1.1.2 + boundaryCol μ (numDistinctParts μ - p₁.2.1)) ∉ μ := by
    rw [mem_youngDiagram_iff_of_mem_plateLatticeCells hlat]; omega
  refine ⟨⟨_, hcnot⟩, ?_, ?_⟩
  · obtain ⟨hi, hj⟩ := (mem_plateLatticeCells_iff_stripIndex p₁.1 p₁.2).mp hlat
    exact Prod.ext hi hj
  · obtain ⟨hi, hj⟩ := (mem_plateLatticeCells_iff_stripIndex p₁.1 p₁.2).mp hlat
    apply Subtype.ext; refine (tectonicMoveCells_fst μ _).trans ?_
    change (_ - boundaryRow μ (numDistinctParts μ - (stripIndexNat (boundaryCol μ) _ _).1),
      _ - boundaryCol μ (numDistinctParts μ - (stripIndexNat (boundaryRow μ) _ _).1)) = c'.1.1
    rw [hi, hj]; simp

private noncomputable def thinOverlapEquivTo {μ : YoungDiagram} (hμ : IsThinPartition μ) :
    {d : ExternalCell μ // d ∉ Set.range (thinSection hμ)} → InternalCell μ := fun ⟨d, hd⟩ ↦
  let ij := Classical.choose (thinOverlapUniqueTile hμ d hd)
  let hspec := (Classical.choose_spec (thinOverlapUniqueTile hμ d hd)).1
  (thinOverlapTileEquiv hμ ij.1.1 ij.1.2 ij.2 ⟨tectonicMoveCells μ d, hspec.1⟩).1

private noncomputable def thinOverlapEquivInv {μ : YoungDiagram} (hμ : IsThinPartition μ) :
    InternalCell μ → {d : ExternalCell μ // d ∉ Set.range (thinSection hμ)} := fun c ↦
  let K := numDistinctParts μ
  let i := stripIndexNat (boundaryCol μ) K c.1.2
  let j := stripIndexNat (boundaryRow μ) K c.1.1
  have hc : c.1 ∈ plateLatticeCells μ i j :=
    (mem_plateLatticeCells_iff_stripIndex i j).mpr ⟨rfl, rfl⟩
  have hij : i.1 + j.1 < K := (mem_youngDiagram_iff_of_mem_plateLatticeCells hc).mp c.2
  let c' := (thinOverlapTileEquiv hμ i j hij).symm ⟨c, hc⟩
  let d := (thinOverlapPullback μ i j hij c').1
  ⟨d, by
    rw [notMem_range_thinSection_iff]
    refine ⟨i, j, hij, ?_, (thinOverlapPullback μ i j hij c').2.1⟩
    rw [(thinOverlapPullback μ i j hij c').2.2]; exact c'.2⟩

private theorem thinOverlapTileEquiv_symm_eq {μ : YoungDiagram} (hμ : IsThinPartition μ)
    (a b : {p : Fin (numDistinctParts μ + 1) × Fin (numDistinctParts μ + 1) //
      p.1.1 + p.2.1 < numDistinctParts μ})
    (hab : a = b) (x : InternalCell μ) (hx1 : x.1 ∈ plateLatticeCells μ a.1.1 a.1.2)
    (hx2 : x.1 ∈ plateLatticeCells μ b.1.1 b.1.2) :
    ((thinOverlapTileEquiv hμ a.1.1 a.1.2 a.2).symm ⟨x, hx1⟩).1 =
      ((thinOverlapTileEquiv hμ b.1.1 b.1.2 b.2).symm ⟨x, hx2⟩).1 := by
  rcases a with ⟨⟨a1, a2⟩, ha⟩; rcases b with ⟨⟨b1, b2⟩, hb⟩; cases hab; rfl

private theorem thinOverlapTileEquiv_eq {μ : YoungDiagram} (hμ : IsThinPartition μ)
    (a b : {p : Fin (numDistinctParts μ + 1) × Fin (numDistinctParts μ + 1) //
      p.1.1 + p.2.1 < numDistinctParts μ})
    (hab : a = b) (x : ExternalCell ⊥)
    (hx1 : ((x.1.2 : ℝ), (x.1.1 : ℝ)) ∈
      plateImageReal μ ⟨numDistinctParts μ - a.1.2.1, by have := a.2; omega⟩
        ⟨numDistinctParts μ - 1 - a.1.1.1, by have := a.2; omega⟩ ∩
      plateImageReal μ ⟨numDistinctParts μ - 1 - a.1.2.1, by have := a.2; omega⟩
        ⟨numDistinctParts μ - a.1.1.1, by have := a.2; omega⟩)
    (hx2 : ((x.1.2 : ℝ), (x.1.1 : ℝ)) ∈
      plateImageReal μ ⟨numDistinctParts μ - b.1.2.1, by have := b.2; omega⟩
        ⟨numDistinctParts μ - 1 - b.1.1.1, by have := b.2; omega⟩ ∩
      plateImageReal μ ⟨numDistinctParts μ - 1 - b.1.2.1, by have := b.2; omega⟩
        ⟨numDistinctParts μ - b.1.1.1, by have := b.2; omega⟩) :
    (thinOverlapTileEquiv hμ a.1.1 a.1.2 a.2 ⟨x, hx1⟩).1.1 =
      (thinOverlapTileEquiv hμ b.1.1 b.1.2 b.2 ⟨x, hx2⟩).1.1 := by
  rcases a with ⟨⟨a1, a2⟩, ha⟩; rcases b with ⟨⟨b1, b2⟩, hb⟩; cases hab; rfl

private noncomputable def thinOverlapEquiv {μ : YoungDiagram} (hμ : IsThinPartition μ) :
    {c : ExternalCell μ // c ∉ Set.range (thinSection hμ)} ≃ InternalCell μ where
  toFun := thinOverlapEquivTo hμ
  invFun := thinOverlapEquivInv hμ
  left_inv := by
    rintro ⟨d, hd⟩; apply Subtype.ext
    set K := numDistinctParts μ
    set ij := Classical.choose (thinOverlapUniqueTile hμ d hd)
    have hspec := (Classical.choose_spec (thinOverlapUniqueTile hμ d hd)).1
    set c_int := thinOverlapTileEquiv hμ ij.1.1 ij.1.2 ij.2 ⟨tectonicMoveCells μ d, hspec.1⟩
    set i_int := stripIndexNat (boundaryCol μ) K c_int.1.1.2
    set j_int := stripIndexNat (boundaryRow μ) K c_int.1.1.1
    have hc_int : c_int.1.1 ∈ plateLatticeCells μ i_int j_int :=
      (mem_plateLatticeCells_iff_stripIndex i_int j_int).mpr ⟨rfl, rfl⟩
    have hij_int : i_int.1 + j_int.1 < K :=
      (mem_youngDiagram_iff_of_mem_plateLatticeCells hc_int).mp c_int.1.2
    obtain ⟨hi, hj⟩ := (mem_plateLatticeCells_iff_stripIndex ij.1.1 ij.1.2).mp c_int.2
    have hij_eq : (⟨(i_int, j_int), hij_int⟩ :
        {p : Fin (K + 1) × Fin (K + 1) // p.1.1 + p.2.1 < K}) = ij :=
      Subtype.ext (Prod.ext hi hj)
    set c_out := (thinOverlapTileEquiv hμ i_int j_int hij_int).symm ⟨c_int.1, hc_int⟩
    have hc'_eq : (c_out.1 : ExternalCell ⊥) = tectonicMoveCells μ d := by
      rw [show (c_out.1 : ExternalCell ⊥) =
          ((thinOverlapTileEquiv hμ i_int j_int hij_int).symm ⟨c_int.1, hc_int⟩).1 from rfl,
        thinOverlapTileEquiv_symm_eq hμ ⟨(i_int, j_int), hij_int⟩ ij hij_eq c_int.1 hc_int
          c_int.2]
      exact congrArg Subtype.val ((thinOverlapTileEquiv hμ ij.1.1 ij.1.2 ij.2).left_inv
        ⟨tectonicMoveCells μ d, hspec.1⟩)
    dsimp [thinOverlapEquivInv, thinOverlapEquivTo]
    set p₁ : Fin (K + 1) × Fin (K + 1) :=
      (⟨K - ij.1.2.1, by have := ij.2; omega⟩, ⟨K - 1 - ij.1.1.1, by have := ij.2; omega⟩)
    set d_out := (thinOverlapPullback μ i_int j_int hij_int c_out).1
    have hplate_out : plateOfCell μ d_out = p₁ := by
      have hp_eq := (thinOverlapPullback μ i_int j_int hij_int c_out).2.1
      have ha1 : i_int.1 = ij.1.1.1 := congrArg Fin.val hi
      have hb1 : j_int.1 = ij.1.2.1 := congrArg Fin.val hj
      rw [hp_eq]; ext <;> dsimp [p₁] <;> omega
    apply tectonicMoveCells_injOn_plate μ p₁ d_out d hplate_out hspec.2
    rw [(thinOverlapPullback μ i_int j_int hij_int c_out).2.2]; exact hc'_eq
  right_inv := by
    intro c; apply Subtype.ext
    set K := numDistinctParts μ
    set i := stripIndexNat (boundaryCol μ) K c.1.2
    set j := stripIndexNat (boundaryRow μ) K c.1.1
    have hc : c.1 ∈ plateLatticeCells μ i j :=
      (mem_plateLatticeCells_iff_stripIndex i j).mpr ⟨rfl, rfl⟩
    have hij : i.1 + j.1 < K := (mem_youngDiagram_iff_of_mem_plateLatticeCells hc).mp c.2
    set c' := (thinOverlapTileEquiv hμ i j hij).symm ⟨c, hc⟩
    set d := (thinOverlapPullback μ i j hij c').1
    have hd : d ∉ Set.range (thinSection hμ) := by
      rw [notMem_range_thinSection_iff]
      refine ⟨i, j, hij, ?_, (thinOverlapPullback μ i j hij c').2.1⟩
      rw [(thinOverlapPullback μ i j hij c').2.2]; exact c'.2
    dsimp only [thinOverlapEquivInv, thinOverlapEquivTo]
    set ij := Classical.choose (thinOverlapUniqueTile hμ d hd)
    have hspec := (Classical.choose_spec (thinOverlapUniqueTile hμ d hd)).1
    have hij_uniq := (Classical.choose_spec (thinOverlapUniqueTile hμ d hd)).2 ⟨(i, j), hij⟩
      ⟨by rw [(thinOverlapPullback μ i j hij c').2.2]; exact c'.2,
        (thinOverlapPullback μ i j hij c').2.1⟩
    have hinv_eq : ∀ (x : ExternalCell ⊥) (hx : ((x.1.2 : ℝ), (x.1.1 : ℝ)) ∈
          plateImageReal μ ⟨K - j.1, by omega⟩ ⟨K - 1 - i.1, by omega⟩ ∩
          plateImageReal μ ⟨K - 1 - j.1, by omega⟩ ⟨K - i.1, by omega⟩),
        x = c'.1 → (thinOverlapTileEquiv hμ i j hij ⟨x, hx⟩).1 = c := by
      intro x hx heqx; subst heqx
      exact congrArg Subtype.val ((thinOverlapTileEquiv hμ i j hij).right_inv ⟨c, hc⟩)
    rw [thinOverlapTileEquiv_eq hμ ij ⟨(i, j), hij⟩ hij_uniq.symm (tectonicMoveCells μ d) hspec.1
      (by rw [(thinOverlapPullback μ i j hij c').2.2]; exact c'.2)]
    exact congrArg (fun z : InternalCell μ ↦ z.1)
      (hinv_eq _ _ (thinOverlapPullback μ i j hij c').2.2)

private theorem thinOverlapEquiv_hookType {μ : YoungDiagram} (hμ : IsThinPartition μ)
    (d : {c : ExternalCell μ // c ∉ Set.range (thinSection hμ)}) :
    intHookType μ (thinOverlapEquiv hμ d) = extHookType μ d.1 := by
  set ij := Classical.choose (thinOverlapUniqueTile hμ d.1 d.2)
  have hspec := (Classical.choose_spec (thinOverlapUniqueTile hμ d.1 d.2)).1
  exact (thinOverlapTileEquiv_hookType hμ ij.1.1 ij.1.2 ij.2
    ⟨tectonicMoveCells μ d.1, hspec.1⟩).trans (extHookType_tectonicMoveCells μ d.1)

theorem exists_antidiag_section_equiv {μ : YoungDiagram} (hμ : IsThinPartition μ) :
    ∃ (f : ExternalCell ⊥ → ExternalCell μ)
      (g : {c : ExternalCell μ // c ∉ Set.range f} ≃ InternalCell μ),
      (∀ c', tectonicMoveCells μ (f c') = c') ∧
      (∀ d, intHookType μ (g d) = extHookType μ d.1) :=
  ⟨thinSection hμ, thinOverlapEquiv hμ, thinSection_right_inverse hμ, thinOverlapEquiv_hookType hμ⟩

/-- Theorem 3.5 (`thm: Bessen_original_thin`): for a thin partition `μ`, there is an explicit
hook-type-preserving bijection `ExternalCell μ ≃ ExternalCell ⊥ ⊕ InternalCell μ`. -/
noncomputable def bessenrodtEquivThin {μ : YoungDiagram} (hμ : IsThinPartition μ) :
    ExternalCell μ ≃ ExternalCell ⊥ ⊕ InternalCell μ := by
  classical
  exact (Equiv.Set.sumCompl (Set.range (thinSection hμ))).symm.trans
    ((Equiv.ofInjective (thinSection hμ) (thinSection_injective hμ)).symm.sumCongr
      (thinOverlapEquiv hμ))

theorem bessenrodtEquivThin_hookType {μ : YoungDiagram} (hμ : IsThinPartition μ)
    (x : ExternalCell μ) :
    Sum.elim (extHookType ⊥) (intHookType μ) (bessenrodtEquivThin hμ x) = extHookType μ x := by
  classical
  dsimp only [bessenrodtEquivThin]
  by_cases hx : x ∈ Set.range (thinSection hμ)
  · obtain ⟨c', rfl⟩ := hx
    have hmem : thinSection hμ c' ∈ Set.range (thinSection hμ) := ⟨c', rfl⟩
    simp only [Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hmem,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl]
    rw [show (⟨thinSection hμ c', hmem⟩ : Set.range (thinSection hμ)) =
        Equiv.ofInjective (thinSection hμ) (thinSection_injective hμ) c' from rfl,
      Equiv.symm_apply_apply]
    exact (congrArg (extHookType ⊥) (thinSection_right_inverse hμ c').symm).trans
      (extHookType_tectonicMoveCells μ (thinSection hμ c'))
  · simp only [Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_notMem hx,
      Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr]
    exact thinOverlapEquiv_hookType hμ ⟨x, hx⟩

end Papers.arxiv_2603_29435
