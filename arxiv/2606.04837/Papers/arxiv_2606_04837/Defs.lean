module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Deelan Cunden, Noemi Cuppone,
   Giovanni Gramegna, Pierpaolo Vivo, "Maximal Minimal Spacing for Random Points",
   arXiv:2606.04837v2, https://arxiv.org/abs/2606.04837v2, DOI:
   https://doi.org/10.1007/s10955-026-03680-5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators

/-!
# Combinatorial Model, Max-Min Spacing, and Partial-Sum Walk

Core combinatorial and deterministic definitions for the max-min spacing problem from Sections 1,
2, and 5 of `MaxMinSpacing_final_arXiv.tex` (`arXiv:2606.04837v2`):

* Admissible index selections `I_{M,N}` (`IsAdmissibleSelection`, `admissibleSelections`) and
  their cardinality `(N - 1).choose (M - 1)`.
* Selection minimal spacing `S^{(i)}` (`selectionMinSpacing`), max-min spacing `S^*`
  (`maxMinSpacing`), and relative max-min spacing `\widetilde{S}` (`relMaxMinSpacing`), together
  with endpoint optimality, positive homogeneity, `M = 1` / `M = N` boundary identities, and the
  total-range upper bound `(P N - P 0) / M`.
* Partial-sum walk `P_n` (`walkPos`) with 0-based increment indexing (`T j` represents `T_{j+1}`).
* Measurability (`@[fun_prop]`) and a.e.-measurability of `walkPos`, `selectionMinSpacing`,
  `maxMinSpacing`, and `relMaxMinSpacing`.

## Source correspondence

`MaxMinSpacing_final_arXiv.tex` (`arXiv:2606.04837v2`):
* Section 1 (`I_MN`, cardinality): `IsAdmissibleSelection`, `admissibleSelections`,
  `card_admissibleSelections`.
* Section 1 (endpoint optimality): `selectionMinSpacing_le_maxMinSpacing_of_strictMono`.
* Section 1 (`eq:min_spacing`, `eq:def_maxmin`, `eq:def_relmaxmin`):
  `selectionMinSpacing`, `maxMinSpacing`, `relMaxMinSpacing`.
* Section 2 (`def:RWP_i`, `eq:min_spac_gaps`): `walkPos`, `selectionMinSpacing_walkPos`.
* Section 5 (total-range upper bound): `maxMinSpacing_le_div`, `relMaxMinSpacing_le_inv`.
* Section 6 (scaling homogeneity): `maxMinSpacing_const_mul`,
  `relMaxMinSpacing_walkPos_const_mul`.
-/

public section

open Finset

namespace Papers.arxiv_2606_04837

/-! ### Admissible selections and cardinality -/

/-- An index tuple `i : Fin (M + 1) → ℕ` is an admissible selection for `(M, N)` if
`0 = i 0 < i 1 < ... < i M = N`. -/
def IsAdmissibleSelection (M N : ℕ) (i : Fin (M + 1) → ℕ) : Prop :=
  i 0 = 0 ∧ StrictMono i ∧ i (Fin.last M) = N

/-- Definitional unfolding of `IsAdmissibleSelection`. -/
theorem isAdmissibleSelection_def (M N : ℕ) (i : Fin (M + 1) → ℕ) :
    IsAdmissibleSelection M N i ↔ i 0 = 0 ∧ StrictMono i ∧ i (Fin.last M) = N :=
  Iff.rfl

theorem isAdmissibleSelection_zero_eq {M N : ℕ} {i : Fin (M + 1) → ℕ}
    (hi : IsAdmissibleSelection M N i) : i 0 = 0 :=
  hi.1

theorem isAdmissibleSelection_strictMono {M N : ℕ} {i : Fin (M + 1) → ℕ}
    (hi : IsAdmissibleSelection M N i) : StrictMono i :=
  hi.2.1

theorem isAdmissibleSelection_last_eq {M N : ℕ} {i : Fin (M + 1) → ℕ}
    (hi : IsAdmissibleSelection M N i) : i (Fin.last M) = N :=
  hi.2.2

theorem isAdmissibleSelection_le_self {M N : ℕ} {i : Fin (M + 1) → ℕ}
    (hi : IsAdmissibleSelection M N i) (j : Fin (M + 1)) : i j ≤ N := by
  calc
    i j ≤ i (Fin.last M) := hi.2.1.monotone (Fin.le_last j)
    _ = N := hi.2.2

/-- The finite set `I_{M,N}` of admissible index selections from `{0, ..., N}`. -/
noncomputable def admissibleSelections (M N : ℕ) : Finset (Fin (M + 1) → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin (M + 1) ↦ Finset.Iic N).filter
    (IsAdmissibleSelection M N)

/-- Definitional unfolding of `admissibleSelections`. -/
theorem admissibleSelections_def (M N : ℕ) :
    admissibleSelections M N =
      @Finset.filter (Fin (M + 1) → ℕ) (IsAdmissibleSelection M N) (Classical.decPred _)
        (Fintype.piFinset fun _ : Fin (M + 1) ↦ Finset.Iic N) :=
  (rfl)

@[simp]
theorem mem_admissibleSelections {M N : ℕ} {i : Fin (M + 1) → ℕ} :
    i ∈ admissibleSelections M N ↔ IsAdmissibleSelection M N i := by
  classical
  rw [admissibleSelections, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun hi ↦ ⟨fun j ↦ Finset.mem_Iic.mpr
    (isAdmissibleSelection_le_self hi j), hi⟩⟩

/-- Canonical witness showing `I_{M,N}` is nonempty for `1 ≤ M ≤ N`. -/
theorem admissibleSelections_nonempty {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    (admissibleSelections M N).Nonempty := by
  refine ⟨fun j ↦ if (j : ℕ) < M then (j : ℕ) else N, mem_admissibleSelections.mpr ?_⟩
  refine ⟨by simp [show 0 < M from hM], fun a b hab ↦ ?_, by simp⟩
  dsimp only
  rw [Fin.lt_def] at hab
  split_ifs with ha hb hb
  · exact hab
  · exact Nat.lt_of_lt_of_le ha hMN
  · omega
  · have haM : (a : ℕ) = M := Nat.le_antisymm (Nat.lt_succ_iff.mp a.2) (Nat.le_of_not_lt ha)
    have hbM : (b : ℕ) = M := Nat.le_antisymm (Nat.lt_succ_iff.mp b.2) (Nat.le_of_not_lt hb)
    exact absurd hab (by omega)

/-- The cardinality of `I_{M,N}` is `(N - 1).choose (M - 1)` for `1 ≤ M ≤ N`. -/
theorem card_admissibleSelections {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    (admissibleSelections M N).card = (N - 1).choose (M - 1) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  simp only [Nat.add_sub_cancel]
  let S : Finset (Finset ℕ) := (Finset.Ico 1 N).powersetCard m
  have hS : S.card = (N - 1).choose m := by
    rw [Finset.card_powersetCard, Nat.card_Ico]
  rw [← hS]
  refine Finset.card_bij
    (fun (i : Fin (m + 1 + 1) → ℕ) _ ↦
      Finset.univ.image fun k : Fin m ↦ i ⟨k.1 + 1, by omega⟩)
    ?_ ?_ ?_
  · intro i hi
    rw [mem_admissibleSelections] at hi
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      rw [Finset.mem_Ico]
      refine ⟨?_, ?_⟩
      · calc
          1 ≤ i 0 + 1 := by simp [hi.1]
          _ ≤ i ⟨k.1 + 1, by omega⟩ := hi.2.1 (by simp [Fin.lt_def])
      · calc
          i ⟨k.1 + 1, by omega⟩ < i (Fin.last (m + 1)) := hi.2.1 (by
            simp only [Fin.lt_def, Fin.val_last]
            omega)
          _ = N := hi.2.2
    · rw [Finset.card_image_of_injective _ ?_, Finset.card_fin]
      intro a b hab
      have hfin : (⟨a.1 + 1, by omega⟩ : Fin (m + 2)) = ⟨b.1 + 1, by omega⟩ :=
        hi.2.1.injective hab
      exact Fin.ext (Nat.succ.inj (Fin.mk.inj hfin))
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [mem_admissibleSelections] at hi₁ hi₂
    funext j
    have hlt : j = 0 ∨ j = Fin.last (m + 1) ∨ ∃ k : Fin m, j = ⟨k.1 + 1, by omega⟩ := by
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · left; exact Fin.ext hj0
      · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp j.2) with hjlast | hjmid
        · right; left; exact Fin.ext hjlast
        · right; right; exact ⟨⟨j.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    rcases hlt with rfl | rfl | ⟨k, rfl⟩
    · exact hi₁.1.trans hi₂.1.symm
    · exact hi₁.2.2.trans hi₂.2.2.symm
    · have hmono₁ : StrictMono (fun r : Fin m ↦ i₁ ⟨r.1 + 1, by omega⟩) := by
        intro a b hab
        exact hi₁.2.1 (by simpa only [Fin.lt_def] using Nat.add_lt_add_right hab 1)
      have hmono₂ : StrictMono (fun r : Fin m ↦ i₂ ⟨r.1 + 1, by omega⟩) := by
        intro a b hab
        exact hi₂.2.1 (by simpa only [Fin.lt_def] using Nat.add_lt_add_right hab 1)
      have hrange : Set.range (fun r : Fin m ↦ i₁ ⟨r.1 + 1, by omega⟩) =
          Set.range (fun r : Fin m ↦ i₂ ⟨r.1 + 1, by omega⟩) := by
        simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
          congrArg (fun s : Finset ℕ ↦ (s : Set ℕ)) heq
      have horder : (fun r : Fin m ↦ i₁ ⟨r.1 + 1, by omega⟩) =
          (fun r : Fin m ↦ i₂ ⟨r.1 + 1, by omega⟩) :=
        (hmono₁.range_inj_of_wellFoundedLT hmono₂).mp hrange
      exact congrFun horder k
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    rcases ht with ⟨htsub, htcard⟩
    let e : Fin m ≃o t := t.orderIsoOfFin htcard
    let i : Fin (m + 2) → ℕ := fun j ↦
      if h0 : j.1 = 0 then 0
      else if hlast : j.1 = m + 1 then N
      else (e ⟨j.1 - 1, by omega⟩ : ℕ)
    have hN0 : 0 < N := by omega
    refine ⟨i, mem_admissibleSelections.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · simp [i]
    · intro a b hab
      rw [Fin.lt_def] at hab
      have ha_lt : a.1 < m + 1 := Nat.lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.2)
      have hb_pos : 0 < b.1 := Nat.lt_of_le_of_lt (Nat.zero_le a.1) hab
      dsimp only [i]
      by_cases ha0 : a.1 = 0 <;> by_cases hbM : b.1 = m + 1
      · simp only [ha0, hbM, ↓reduceDIte]
        exact hN0
      · simp only [ha0, hbM, hb_pos.ne', ↓reduceDIte]
        exact Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Ico.mp (htsub (e ⟨b.1 - 1, by omega⟩).2)).1
      · simp only [ha0, hbM, ha_lt.ne, ↓reduceDIte]
        exact (Finset.mem_Ico.mp (htsub (e ⟨a.1 - 1, by omega⟩).2)).2
      · simp only [ha0, hbM, ha_lt.ne, hb_pos.ne', ↓reduceDIte]
        have hlt : (⟨a.1 - 1, by omega⟩ : Fin m) < ⟨b.1 - 1, by omega⟩ := by
          simp only [Fin.lt_def]
          omega
        exact OrderIso.strictMono e hlt
    · simp [i]
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        dsimp only [i]
        have hk : k.1 ≠ m := k.isLt.ne
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_right_cancel_iff, hk, Nat.add_sub_cancel]
        exact (e k).2
      · intro hx
        refine ⟨e.symm ⟨x, hx⟩, ?_⟩
        dsimp only [i]
        have hk : (e.symm ⟨x, hx⟩).1 ≠ m := (e.symm ⟨x, hx⟩).isLt.ne
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_right_cancel_iff, hk, Nat.add_sub_cancel, Fin.eta, e.apply_symm_apply]

/-! ### Minimal spacing, max-min spacing, and relative max-min spacing -/

/-- Minimal spacing `S^{(i)}` among points selected by `i : Fin (M + 1) → ℕ`. -/
noncomputable def selectionMinSpacing (M : ℕ) (P : ℕ → ℝ) (i : Fin (M + 1) → ℕ) : ℝ :=
  if hM : 0 < M then
    (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      fun j ↦ P (i j.succ) - P (i j.castSucc)
  else 0

/-- Definitional unfolding of `selectionMinSpacing`. -/
theorem selectionMinSpacing_def (M : ℕ) (P : ℕ → ℝ) (i : Fin (M + 1) → ℕ) :
    selectionMinSpacing M P i =
      if hM : 0 < M then
        (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
          fun j ↦ P (i j.succ) - P (i j.castSucc)
      else 0 :=
  (rfl)

@[simp]
theorem selectionMinSpacing_of_pos {M : ℕ} (hM : 0 < M) (P : ℕ → ℝ) (i : Fin (M + 1) → ℕ) :
    selectionMinSpacing M P i =
      (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
        fun j ↦ P (i j.succ) - P (i j.castSucc) := by
  simp [selectionMinSpacing_def, hM]

theorem le_selectionMinSpacing_iff {M : ℕ} (hM : 0 < M) (P : ℕ → ℝ) (i : Fin (M + 1) → ℕ)
    (s : ℝ) :
    s ≤ selectionMinSpacing M P i ↔ ∀ j : Fin M, s ≤ P (i j.succ) - P (i j.castSucc) := by
  rw [selectionMinSpacing_of_pos hM]
  exact Finset.le_inf'_iff _ _ |>.trans ⟨fun h j ↦ h j (Finset.mem_univ _), fun h j _ ↦ h j⟩

theorem selectionMinSpacing_le {M : ℕ} (hM : 0 < M) (P : ℕ → ℝ) (i : Fin (M + 1) → ℕ)
    (j : Fin M) :
    selectionMinSpacing M P i ≤ P (i j.succ) - P (i j.castSucc) :=
  (le_selectionMinSpacing_iff hM P i _).mp le_rfl j

private theorem sum_fin_sub_succ {M : ℕ} (f : Fin (M + 1) → ℝ) :
    ∑ j : Fin M, (f j.succ - f j.castSucc) = f (Fin.last M) - f 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    rw [ih (fun j ↦ f j.castSucc),
      show (Fin.last M).succ = Fin.last (M + 1) by ext; simp,
      show (0 : Fin (M + 1)).castSucc = 0 from rfl]
    ring

theorem mul_selectionMinSpacing_le {M N : ℕ} (hM : 0 < M) (P : ℕ → ℝ)
    {i : Fin (M + 1) → ℕ} (hi : IsAdmissibleSelection M N i) :
    (M : ℝ) * selectionMinSpacing M P i ≤ P N - P 0 := by
  calc
    (M : ℝ) * selectionMinSpacing M P i
        = ∑ _j : Fin M, selectionMinSpacing M P i := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j : Fin M, (P (i j.succ) - P (i j.castSucc)) :=
        Finset.sum_le_sum fun j _ ↦ selectionMinSpacing_le hM P i j
    _ = P (i (Fin.last M)) - P (i 0) := sum_fin_sub_succ (fun j ↦ P (i j))
    _ = P N - P 0 := by rw [hi.2.2, hi.1]

/-- Max-min spacing `S^*` over all admissible selections in `I_{M,N}`. -/
noncomputable def maxMinSpacing (M N : ℕ) (P : ℕ → ℝ) : ℝ :=
  if h : (admissibleSelections M N).Nonempty then
    (admissibleSelections M N).sup' h (selectionMinSpacing M P)
  else 0

/-- Definitional unfolding of `maxMinSpacing`. -/
theorem maxMinSpacing_def (M N : ℕ) (P : ℕ → ℝ) :
    maxMinSpacing M N P =
      if h : (admissibleSelections M N).Nonempty then
        (admissibleSelections M N).sup' h (selectionMinSpacing M P)
      else 0 :=
  (rfl)

@[simp]
theorem maxMinSpacing_of_le {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (P : ℕ → ℝ) :
    maxMinSpacing M N P =
      (admissibleSelections M N).sup' (admissibleSelections_nonempty hM hMN)
        (selectionMinSpacing M P) := by
  simp [maxMinSpacing_def, admissibleSelections_nonempty hM hMN]

theorem le_maxMinSpacing_iff {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (P : ℕ → ℝ) (s : ℝ) :
    s ≤ maxMinSpacing M N P ↔
      ∃ i ∈ admissibleSelections M N, ∀ j : Fin M, s ≤ P (i j.succ) - P (i j.castSucc) := by
  rw [maxMinSpacing_of_le hM hMN, Finset.le_sup'_iff]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦
    le_selectionMinSpacing_iff (Nat.lt_of_lt_of_le Nat.zero_lt_one hM) P i s

theorem selectionMinSpacing_le_maxMinSpacing {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (P : ℕ → ℝ)
    {i : Fin (M + 1) → ℕ} (hi : i ∈ admissibleSelections M N) :
    selectionMinSpacing M P i ≤ maxMinSpacing M N P := by
  rw [maxMinSpacing_of_le hM hMN]
  exact Finset.le_sup' (selectionMinSpacing M P) hi

theorem maxMinSpacing_nonneg {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {P : ℕ → ℝ}
    (hP : Monotone P) :
    0 ≤ maxMinSpacing M N P := by
  obtain ⟨i, hi⟩ := admissibleSelections_nonempty hM hMN
  refine (le_maxMinSpacing_iff hM hMN P 0).mpr ⟨i, hi, fun j ↦ ?_⟩
  have hi' := mem_admissibleSelections.mp hi
  exact sub_nonneg.mpr (hP (hi'.2.1.monotone (Fin.castSucc_le_succ j)))

theorem maxMinSpacing_le_div {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (P : ℕ → ℝ) :
    maxMinSpacing M N P ≤ (P N - P 0) / M := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [le_div_iff₀' hM0, maxMinSpacing_of_le hM hMN]
  rw [show (M : ℝ) * (admissibleSelections M N).sup' _ (selectionMinSpacing M P) =
      (admissibleSelections M N).sup' (admissibleSelections_nonempty hM hMN)
        (fun i ↦ (M : ℝ) * selectionMinSpacing M P i) from by
    have hmono : Monotone (fun x : ℝ ↦ (M : ℝ) * x) :=
      fun x y hxy ↦ mul_le_mul_of_nonneg_left hxy hM0.le
    exact Finset.apply_sup'_eq_sup'_comp _ (fun x ↦ (M : ℝ) * x) fun x y ↦ hmono.map_sup x y]
  refine Finset.sup'_le _ _ fun i hi ↦ ?_
  exact mul_selectionMinSpacing_le hM P (mem_admissibleSelections.mp hi)

/-- Including the extremal points `0` and `N` cannot decrease the minimal spacing: any strictly
increasing selection `0 ≤ j 0 < ... < j M ≤ N` is bounded by `maxMinSpacing M N P`. -/
theorem selectionMinSpacing_le_maxMinSpacing_of_strictMono {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    {P : ℕ → ℝ} (hP : Monotone P) {j : Fin (M + 1) → ℕ}
    (hj : StrictMono j) (hjN : j (Fin.last M) ≤ N) :
    selectionMinSpacing M P j ≤ maxMinSpacing M N P := by
  have hM0 : M ≠ 0 := Nat.ne_of_gt hM
  let i : Fin (M + 1) → ℕ := fun k ↦
    if k.1 = 0 then 0 else if k.1 = M then N else j k
  have hi : IsAdmissibleSelection M N i := by
    refine ⟨by simp [i], ?_, by simp [i, hM0]⟩
    intro a b hab
    rw [Fin.lt_def] at hab
    have hb_lt := b.2
    have ha_lt_M : a.1 < M := Nat.lt_of_lt_of_le hab (Nat.lt_succ_iff.mp hb_lt)
    have hb_pos : 0 < b.1 := Nat.lt_of_le_of_lt (Nat.zero_le a.1) hab
    have hN0 : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one (hM.trans hMN)
    dsimp only [i]
    simp only [ha_lt_M.ne, hb_pos.ne', ↓reduceIte]
    split_ifs with ha0 hbM
    · exact hN0
    · exact lt_of_le_of_lt (Nat.zero_le (j 0)) (hj (Fin.lt_def.mpr hb_pos))
    · exact lt_of_lt_of_le (hj (Fin.lt_def.mpr ha_lt_M)) hjN
    · exact hj (Fin.lt_def.mpr hab)
  refine le_trans ?_ (selectionMinSpacing_le_maxMinSpacing hM hMN P
    (mem_admissibleSelections.mpr hi))
  rw [le_selectionMinSpacing_iff hM]
  intro r
  refine le_trans (selectionMinSpacing_le hM P j r) ?_
  have hr_lt : r.1 < M := r.2
  dsimp only [i]
  have h1 : P (j r.succ) ≤
      P (if r.succ.1 = 0 then 0 else if r.succ.1 = M then N else j r.succ) := by
    simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    split_ifs with hlast
    · exact hP ((hj.monotone (Fin.le_last r.succ)).trans hjN)
    · exact le_rfl
  have h2 : P (if r.castSucc.1 = 0 then 0 else if r.castSucc.1 = M then N else j r.castSucc) ≤
      P (j r.castSucc) := by
    simp only [Fin.val_castSucc, hr_lt.ne, ↓reduceIte]
    split_ifs with hzero
    · exact hP (Nat.zero_le _)
    · exact le_rfl
  linarith

/-- Boundary case `M = 1`: `I_{1,N} = {(0, N)}` and `S^* = P_N - P_0`. -/
theorem maxMinSpacing_one {N : ℕ} (hN : 1 ≤ N) (P : ℕ → ℝ) :
    maxMinSpacing 1 N P = P N - P 0 := by
  let i0 : Fin 2 → ℕ := fun j ↦ if j.1 = 0 then 0 else N
  have hi0 : i0 ∈ admissibleSelections 1 N := by
    rw [mem_admissibleSelections]
    have hN0 : 0 < N := hN
    refine ⟨by simp [i0], fun a b hab ↦ ?_, by simp [i0]⟩
    fin_cases a <;> fin_cases b <;> simp_all [i0]
  have heq : admissibleSelections 1 N = {i0} := by
    ext i
    rw [Finset.mem_singleton, mem_admissibleSelections]
    constructor
    · intro hi
      funext j
      fin_cases j
      · exact hi.1
      · exact hi.2.2
    · rintro rfl
      exact mem_admissibleSelections.mp hi0
  have hsup : (admissibleSelections 1 N).sup' (admissibleSelections_nonempty le_rfl hN)
      (selectionMinSpacing 1 P) = selectionMinSpacing 1 P i0 := by
    simp [heq]
  have hinf : (Finset.univ : Finset (Fin 1)).inf' ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _⟩
      (fun j ↦ P (i0 j.succ) - P (i0 j.castSucc)) =
      P (i0 (0 : Fin 1).succ) - P (i0 (0 : Fin 1).castSucc) := by
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0)) ?_
    refine Finset.le_inf' _ _ fun j _ ↦ ?_
    rw [Subsingleton.elim j 0]
  rw [maxMinSpacing_of_le le_rfl hN, hsup, selectionMinSpacing_of_pos Nat.zero_lt_one, hinf]
  simp [i0]

/-- Boundary case `M = N`: `I_{N,N} = {(0, 1, ..., N)}` and `S^* = min_j (P_{j+1} - P_j)`. -/
theorem maxMinSpacing_self {N : ℕ} (hN : 1 ≤ N) (P : ℕ → ℝ) :
    maxMinSpacing N N P =
      (Finset.univ : Finset (Fin N)).inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        fun j ↦ P (j.1 + 1) - P j.1 := by
  let i0 : Fin (N + 1) → ℕ := fun j ↦ j.1
  have hi0 : i0 ∈ admissibleSelections N N := by
    rw [mem_admissibleSelections]
    exact ⟨rfl, fun a b hab ↦ hab, rfl⟩
  have heq : admissibleSelections N N = {i0} := by
    ext i
    rw [Finset.mem_singleton, mem_admissibleSelections]
    constructor
    · intro hi
      funext j
      have hj1 : j.1 ≤ i j := by
        induction hj : j.1 generalizing j with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          have hk : k < N + 1 := by omega
          have hstep : i ⟨k, hk⟩ < i j := hi.2.1 (by simp [Fin.lt_def, hj])
          have := ih ⟨k, hk⟩ rfl
          omega
      have hj2 : ∀ d : ℕ, ∀ k : Fin (N + 1), N - k.1 = d → i k ≤ k.1 := by
        intro d
        induction d with
        | zero =>
          intro k hk
          have hk_eq : k = Fin.last N := Fin.ext (by have := k.2; simp only [Fin.val_last]; omega)
          rw [hk_eq, hi.2.2]
          simp
        | succ d ih =>
          intro k hk
          have hk_lt : k.1 < N := by omega
          have hstep := ih ⟨k.1 + 1, by omega⟩ (by dsimp only; omega)
          dsimp only at hstep
          have hlt : i k < i ⟨k.1 + 1, by omega⟩ := hi.2.1 (by simp [Fin.lt_def])
          omega
      exact Nat.le_antisymm (hj2 (N - j.1) j rfl) hj1
    · rintro rfl
      exact mem_admissibleSelections.mp hi0
  have hsup : (admissibleSelections N N).sup' (admissibleSelections_nonempty hN le_rfl)
      (selectionMinSpacing N P) = selectionMinSpacing N P i0 := by
    simp [heq]
  rw [maxMinSpacing_of_le hN le_rfl, hsup, selectionMinSpacing_of_pos hN]
  rfl

/-- Relative max-min spacing `\widetilde{S} = S^* / (P_N - P_0)`. -/
noncomputable def relMaxMinSpacing (M N : ℕ) (P : ℕ → ℝ) : ℝ :=
  maxMinSpacing M N P / (P N - P 0)

/-- Definitional unfolding of `relMaxMinSpacing`. -/
theorem relMaxMinSpacing_def (M N : ℕ) (P : ℕ → ℝ) :
    relMaxMinSpacing M N P = maxMinSpacing M N P / (P N - P 0) :=
  (rfl)

theorem relMaxMinSpacing_nonneg {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {P : ℕ → ℝ}
    (hP : Monotone P) :
    0 ≤ relMaxMinSpacing M N P :=
  div_nonneg (maxMinSpacing_nonneg hM hMN hP) (sub_nonneg.mpr (hP (Nat.zero_le N)))

theorem relMaxMinSpacing_le_inv {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {P : ℕ → ℝ}
    (hPN : P 0 < P N) :
    relMaxMinSpacing M N P ≤ 1 / M := by
  rw [relMaxMinSpacing_def, div_le_div_iff₀ (sub_pos.mpr hPN) (Nat.cast_pos.mpr hM), one_mul]
  have hle := maxMinSpacing_le_div hM hMN P
  rwa [le_div_iff₀ (Nat.cast_pos.mpr hM)] at hle

/-! ### Random walk partial sums and scaling homogeneity -/

/-- Partial-sum process `P_0 = 0`, `P_n = ∑_{j=0}^{n-1} T_j`, where `T j` corresponds to the
`(j + 1)`-st increment `T_{j+1}`. -/
def walkPos (T : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, T j

/-- Definitional unfolding of `walkPos`. -/
theorem walkPos_def (T : ℕ → ℝ) : walkPos T = fun n ↦ ∑ j ∈ Finset.range n, T j :=
  (rfl)

@[simp]
theorem walkPos_zero (T : ℕ → ℝ) : walkPos T 0 = 0 := by
  simp [walkPos]

@[simp]
theorem walkPos_succ (T : ℕ → ℝ) (n : ℕ) : walkPos T (n + 1) = walkPos T n + T n := by
  simp [walkPos, Finset.sum_range_succ]

theorem walkPos_sub_walkPos {T : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n) :
    walkPos T n - walkPos T m = ∑ j ∈ Finset.Ico m n, T j := by
  rw [walkPos, walkPos, ← Finset.sum_range_add_sum_Ico T hmn, add_sub_cancel_left]

theorem walkPos_add (T : ℕ → ℝ) (m k : ℕ) :
    walkPos T (m + k) = walkPos T m + walkPos (fun j ↦ T (m + j)) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, walkPos_succ, walkPos_succ, ih, add_assoc]

theorem monotone_walkPos {T : ℕ → ℝ} (hT : ∀ j, 0 ≤ T j) : Monotone (walkPos T) := by
  intro m n hmn
  rw [← sub_nonneg, walkPos_sub_walkPos hmn]
  exact Finset.sum_nonneg fun j _ ↦ hT j

theorem strictMono_walkPos {T : ℕ → ℝ} (hT : ∀ j, 0 < T j) : StrictMono (walkPos T) := by
  intro m n hmn
  rw [← sub_pos, walkPos_sub_walkPos hmn.le]
  exact Finset.sum_pos (fun j _ ↦ hT j) (Finset.nonempty_Ico.mpr hmn)

theorem selectionMinSpacing_walkPos {M N : ℕ} (hM : 0 < M) (T : ℕ → ℝ) {i : Fin (M + 1) → ℕ}
    (hi : IsAdmissibleSelection M N i) :
    selectionMinSpacing M (walkPos T) i =
      (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
        fun j ↦ ∑ ℓ ∈ Finset.Ico (i j.castSucc) (i j.succ), T ℓ := by
  rw [selectionMinSpacing_of_pos hM]
  refine congrArg _ (funext fun j ↦ ?_)
  exact walkPos_sub_walkPos (hi.2.1.monotone (Fin.castSucc_le_succ j))

theorem walkPos_const_mul (c : ℝ) (T : ℕ → ℝ) (n : ℕ) :
    walkPos (fun j ↦ c * T j) n = c * walkPos T n := by
  simp [walkPos, Finset.mul_sum]

theorem maxMinSpacing_const_mul {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {c : ℝ} (hc : 0 ≤ c)
    (P : ℕ → ℝ) :
    maxMinSpacing M N (fun n ↦ c * P n) = c * maxMinSpacing M N P := by
  rw [maxMinSpacing_of_le hM hMN, maxMinSpacing_of_le hM hMN]
  have hmono : Monotone (fun x : ℝ ↦ c * x) :=
    fun x y hxy ↦ mul_le_mul_of_nonneg_left hxy hc
  have hS : ∀ i, selectionMinSpacing M (fun n ↦ c * P n) i = c * selectionMinSpacing M P i := by
    intro i
    have hM0 : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one hM
    rw [selectionMinSpacing_of_pos hM0, selectionMinSpacing_of_pos hM0]
    simp_rw [← mul_sub]
    exact (Finset.apply_inf'_eq_inf'_comp _ (fun x ↦ c * x) fun x y ↦ hmono.map_inf x y).symm
  simp_rw [hS]
  exact (Finset.apply_sup'_eq_sup'_comp _ (fun x ↦ c * x) fun x y ↦ hmono.map_sup x y).symm

theorem relMaxMinSpacing_walkPos_const_mul {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {c : ℝ}
    (hc : 0 < c) (T : ℕ → ℝ) :
    relMaxMinSpacing M N (walkPos (fun j ↦ c * T j)) = relMaxMinSpacing M N (walkPos T) := by
  rw [relMaxMinSpacing_def, relMaxMinSpacing_def]
  have hfun : walkPos (fun j ↦ c * T j) = fun n ↦ c * walkPos T n :=
    funext (walkPos_const_mul c T)
  rw [hfun, maxMinSpacing_const_mul hM hMN hc.le]
  dsimp only
  rw [walkPos_zero, mul_zero, sub_zero, sub_zero, mul_div_mul_left _ _ hc.ne']

/-! ### Measurability of combinatorial observables -/

private theorem measurable_finset_inf' {Ω ι : Type*} [MeasurableSpace Ω] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.inf' hs fun i ↦ f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hne : s.Nonempty
    · have heq : (fun ω ↦ (insert a s).inf' hs fun i ↦ f i ω) =
          fun ω ↦ min (f a ω) (s.inf' hne fun i ↦ f i ω) := by
        funext ω
        exact Finset.inf'_insert hne (fun i ↦ f i ω)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).min
        (ih hne fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [show (fun ω ↦ (insert a (∅ : Finset ι)).inf' hs fun i ↦ f i ω) = f a by
        funext ω; simp]
      exact hf a (Finset.mem_singleton_self a)

private theorem measurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup' hs fun i ↦ f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hne : s.Nonempty
    · have heq : (fun ω ↦ (insert a s).sup' hs fun i ↦ f i ω) =
          fun ω ↦ max (f a ω) (s.sup' hne fun i ↦ f i ω) := by
        funext ω
        exact Finset.sup'_insert hne (fun i ↦ f i ω)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hne fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [show (fun ω ↦ (insert a (∅ : Finset ι)).sup' hs fun i ↦ f i ω) = f a by
        funext ω; simp]
      exact hf a (Finset.mem_singleton_self a)

@[fun_prop]
theorem measurable_walkPos {Ω : Type*} [MeasurableSpace Ω] {T : ℕ → Ω → ℝ}
    (hT : ∀ j, Measurable (T j)) (n : ℕ) :
    Measurable (fun ω ↦ walkPos (fun j ↦ T j ω) n) := by
  simp_rw [walkPos_def]
  exact Finset.measurable_sum _ fun j _ ↦ hT j

theorem aemeasurable_walkPos {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {T : ℕ → Ω → ℝ} (hT : ∀ j, AEMeasurable (T j) μ) (n : ℕ) :
    AEMeasurable (fun ω ↦ walkPos (fun j ↦ T j ω) n) μ := by
  simp_rw [walkPos_def]
  exact Finset.aemeasurable_fun_sum _ fun j _ ↦ hT j

@[fun_prop]
theorem measurable_selectionMinSpacing {Ω : Type*} [MeasurableSpace Ω] (M : ℕ)
    {P : ℕ → Ω → ℝ} (hP : ∀ n, Measurable (P n)) (i : Fin (M + 1) → ℕ) :
    Measurable (fun ω ↦ selectionMinSpacing M (fun n ↦ P n ω) i) := by
  by_cases hM : 0 < M
  · simp_rw [selectionMinSpacing_of_pos hM]
    exact measurable_finset_inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ _ fun j _ ↦
      (hP (i j.succ)).sub (hP (i j.castSucc))
  · simp_rw [selectionMinSpacing_def, dite_eq_right (fun h ↦ absurd h hM)]
    exact measurable_const

theorem aemeasurable_selectionMinSpacing {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (M : ℕ) {P : ℕ → Ω → ℝ}
    (hP : ∀ n, AEMeasurable (P n) μ) (i : Fin (M + 1) → ℕ) :
    AEMeasurable (fun ω ↦ selectionMinSpacing M (fun n ↦ P n ω) i) μ := by
  classical
  let g : (Fin (M + 1) → ℝ) → ℝ := fun v ↦
    if hM : 0 < M then
      (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
        fun j ↦ v j.succ - v j.castSucc
    else 0
  have hg : Measurable g := by
    by_cases hM : 0 < M
    · simp_rw [show g = fun v ↦ (Finset.univ : Finset (Fin M)).inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
          fun j ↦ v j.succ - v j.castSucc from funext fun v ↦ by simp [g, hM]]
      exact measurable_finset_inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ _ fun j _ ↦
        (measurable_pi_apply j.succ).sub (measurable_pi_apply j.castSucc)
    · rw [show g = fun _ ↦ (0 : ℝ) by funext v; simp [g, hM]]
      exact measurable_const
  have hcomp : (fun ω ↦ selectionMinSpacing M (fun n ↦ P n ω) i) =
      g ∘ (fun ω j ↦ P (i j) ω) := by
    funext ω
    by_cases hM : 0 < M <;> simp [g, hM, selectionMinSpacing_def]
  rw [hcomp]
  exact hg.comp_aemeasurable (aemeasurable_pi_iff.mpr fun j ↦ hP (i j))

@[fun_prop]
theorem measurable_maxMinSpacing {Ω : Type*} [MeasurableSpace Ω] (M N : ℕ)
    {P : ℕ → Ω → ℝ} (hP : ∀ n, Measurable (P n)) :
    Measurable (fun ω ↦ maxMinSpacing M N (fun n ↦ P n ω)) := by
  by_cases hne : (admissibleSelections M N).Nonempty
  · rw [show (fun ω ↦ maxMinSpacing M N (fun n ↦ P n ω)) =
        fun ω ↦ (admissibleSelections M N).sup' hne fun i ↦
          selectionMinSpacing M (fun n ↦ P n ω) i by
      funext ω; simp [maxMinSpacing_def, hne]]
    exact measurable_finset_sup' hne _ fun i _ ↦ measurable_selectionMinSpacing M hP i
  · simp_rw [maxMinSpacing_def, dite_eq_right (fun h ↦ absurd h hne)]
    exact measurable_const

theorem aemeasurable_maxMinSpacing {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (M N : ℕ) {P : ℕ → Ω → ℝ}
    (hP : ∀ n, AEMeasurable (P n) μ) :
    AEMeasurable (fun ω ↦ maxMinSpacing M N (fun n ↦ P n ω)) μ := by
  classical
  by_cases hne : (admissibleSelections M N).Nonempty
  · let g : (Fin (N + 1) → ℝ) → ℝ := fun v ↦
      (admissibleSelections M N).sup' hne fun i ↦
        selectionMinSpacing M (fun n ↦ if hn : n ≤ N then v ⟨n, Nat.lt_succ_of_le hn⟩ else 0) i
    have hg : Measurable g := by
      refine measurable_finset_sup' hne _ fun i _ ↦ measurable_selectionMinSpacing M ?_ i
      intro n
      by_cases hn : n ≤ N
      · rw [show (fun v : Fin (N + 1) → ℝ ↦
            if h : n ≤ N then v ⟨n, Nat.lt_succ_of_le h⟩ else 0) =
            fun v ↦ v ⟨n, Nat.lt_succ_of_le hn⟩ by funext v; simp [hn]]
        exact measurable_pi_apply _
      · rw [show (fun v : Fin (N + 1) → ℝ ↦
            if h : n ≤ N then v ⟨n, Nat.lt_succ_of_le h⟩ else 0) = fun _ ↦ 0 by
          funext v; simp [hn]]
        exact measurable_const
    have hcomp : (fun ω ↦ maxMinSpacing M N (fun n ↦ P n ω)) =
        g ∘ (fun ω (n : Fin (N + 1)) ↦ P n.1 ω) := by
      funext ω
      simp only [Function.comp_apply, maxMinSpacing_def, hne, ↓reduceDIte, g]
      refine le_antisymm ?_ ?_ <;> refine Finset.sup'_le _ _ fun i hi ↦ ?_
      · refine le_trans ?_ (Finset.le_sup' _ hi)
        by_cases hM : 0 < M
        · simp_rw [selectionMinSpacing_of_pos hM]
          have hi' := mem_admissibleSelections.mp hi
          refine le_of_eq (congrArg (Finset.univ.inf' _) (funext fun j ↦ ?_))
          have hj1 : i j.succ ≤ N := isAdmissibleSelection_le_self hi' j.succ
          have hj2 : i j.castSucc ≤ N := isAdmissibleSelection_le_self hi' j.castSucc
          simp [hj1, hj2]
        · simp [selectionMinSpacing_def, hM]
      · refine le_trans ?_ (Finset.le_sup' _ hi)
        by_cases hM : 0 < M
        · simp_rw [selectionMinSpacing_of_pos hM]
          have hi' := mem_admissibleSelections.mp hi
          refine le_of_eq (congrArg (Finset.univ.inf' _) (funext fun j ↦ ?_))
          have hj1 : i j.succ ≤ N := isAdmissibleSelection_le_self hi' j.succ
          have hj2 : i j.castSucc ≤ N := isAdmissibleSelection_le_self hi' j.castSucc
          simp [hj1, hj2]
        · simp [selectionMinSpacing_def, hM]
    rw [hcomp]
    exact hg.comp_aemeasurable (aemeasurable_pi_iff.mpr fun n ↦ hP n.1)
  · simp_rw [maxMinSpacing_def, dite_eq_right (fun h ↦ absurd h hne)]
    exact aemeasurable_const

@[fun_prop]
theorem measurable_relMaxMinSpacing {Ω : Type*} [MeasurableSpace Ω] (M N : ℕ)
    {P : ℕ → Ω → ℝ} (hP : ∀ n, Measurable (P n)) :
    Measurable (fun ω ↦ relMaxMinSpacing M N (fun n ↦ P n ω)) := by
  simp_rw [relMaxMinSpacing_def]
  exact (measurable_maxMinSpacing M N hP).div ((hP N).sub (hP 0))

theorem aemeasurable_relMaxMinSpacing {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (M N : ℕ) {P : ℕ → Ω → ℝ}
    (hP : ∀ n, AEMeasurable (P n) μ) :
    AEMeasurable (fun ω ↦ relMaxMinSpacing M N (fun n ↦ P n ω)) μ := by
  simp_rw [relMaxMinSpacing_def]
  exact (aemeasurable_maxMinSpacing M N hP).div ((hP N).sub (hP 0))

end Papers.arxiv_2606_04837
