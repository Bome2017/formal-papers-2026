module

public import PaperLib.Probability.SkorokhodSpace.HalfLine

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanlin Qu, Peter Glynn, "A Harris recurrent
   continuous-time Markov process without wide-sense regenerative structure", arXiv:2608.15344,
   https://arxiv.org/abs/2608.15344. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Piecewise-Linear Time Changes and Rational Step-Path Approximations

This module provides the piecewise-linear time-change and rational step-path approximation
machinery on `ProbabilityTheory.SkorokhodSpace S` for arbitrary topological and pseudometric state
spaces `S`, supporting the Skorokhod Borel and rational-evaluation measurability arguments in
Section 6.3–6.4 of Yanlin Qu and Peter Glynn, *A Harris recurrent continuous-time Markov process
without wide-sense regenerative structure* (`arXiv:2608.15344`). All proofs use standard Lean
axioms.

## Main declarations

- **Piecewise-linear grid interpolation and time changes**: `exists_grid_Ico`, `pwLin`,
  `pwLin_of_Ico`, `pwLin_of_ge`, `pwLin_maps_Ico`, `pwLin_left_inv`, `pwLin_strictMonoOn`,
  `pwLin_sub_abs_le`, `pwLin_zero`, `pwLin_nonneg`, `mkPwLinTimeChange`, `coe_mkPwLinTimeChange`,
  `mkPwLinTimeChange_symm`, `mkPwLinTimeChange_apply`.
- **Rational step paths and Skorokhod $J_1$ approximation**: `stepIndexQ`, `stepIndexQ_spec`,
  `stepIndexQ_eq_of_mem_Ico'`, `stepIndexQ_eq_of_mem_Ico`, `stepIndexQ_eq_last_of_le`,
  `ratStepPath`, `ratStepPath_apply`, `exists_osc_partition_nnreal`,
  `exists_ratStepPath_cost_lt`.

## Source correspondence

- Specification file: `aap-template.tex`
  - `\label{sec_details}` (Section 6.3–6.4): background for Borel measurability of the
    Skorokhod space $D([0, \infty), S)$ via rational-time evaluations and $J_1$-approximation by
    rational-grid step paths.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15344

open Filter Set TopologicalSpace Topology
open ProbabilityTheory.SkorokhodSpace
open scoped NNReal Topology

/-! ### Piecewise-Linear Grid Interpolation and Time Changes -/

/-- Given a strictly increasing real grid `t : Fin (k + 1) → ℝ` with `t 0 = 0`, every point
`y ∈ [0, t_k)` lies in a unique half-open grid interval `[t_m, t_{m+1})`. -/
theorem exists_grid_Ico {k : ℕ} {t : Fin (k + 1) → ℝ} (ht0 : t 0 = 0)
    (_ht : StrictMono t) {y : ℝ} (hy0 : 0 ≤ y) (hylast : y < t (Fin.last k)) :
    ∃ m : Fin k, t m.castSucc ≤ y ∧ y < t m.succ := by
  classical
  let S := Finset.univ.filter fun i : Fin (k + 1) ↦ t i ≤ y
  have h0S : (0 : Fin (k + 1)) ∈ S := by simp [S, ht0, hy0]
  let i := S.max' ⟨0, h0S⟩
  have hi_le : t i ≤ y := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
  have hi_ne : i ≠ Fin.last k := fun heq ↦ by rw [heq] at hi_le; linarith
  let m : Fin k := ⟨i.1, Nat.lt_of_le_of_ne (Fin.is_le i) (Fin.val_ne_of_ne hi_ne)⟩
  have hmi : m.castSucc = i := Fin.ext rfl
  refine ⟨m, hmi ▸ hi_le, ?_⟩
  by_contra! hge
  exact not_lt_of_ge
    (hmi ▸ Finset.le_max' S m.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩))
    m.castSucc_lt_succ

/-- Piecewise-linear interpolation mapping grid points `t i` to `s i`, extended linearly with
slope `1` beyond the last node `t (Fin.last k)`. -/
noncomputable def pwLin {k : ℕ} (t s : Fin (k + 1) → ℝ) (y : ℝ) : ℝ := by
  classical
  exact if h : ∃ m : Fin k, t m.castSucc ≤ y ∧ y < t m.succ then
    let m := Classical.choose h
    s m.castSucc + (s m.succ - s m.castSucc) / (t m.succ - t m.castSucc) * (y - t m.castSucc)
  else
    s (Fin.last k) + (y - t (Fin.last k))

/-- Explicit affine formula for `pwLin t s` on the grid interval `[t_m, t_{m+1})`. -/
theorem pwLin_of_Ico {k : ℕ} {t s : Fin (k + 1) → ℝ} (ht : StrictMono t) (m : Fin k)
    {y : ℝ} (hlo : t m.castSucc ≤ y) (hhi : y < t m.succ) :
    pwLin t s y =
      s m.castSucc +
        (s m.succ - s m.castSucc) / (t m.succ - t m.castSucc) * (y - t m.castSucc) := by
  classical
  have hex : ∃ m' : Fin k, t m'.castSucc ≤ y ∧ y < t m'.succ := ⟨m, hlo, hhi⟩
  have huniq : Classical.choose hex = m := by
    have hs := Classical.choose_spec hex
    refine le_antisymm ?_ ?_
    · by_contra! hgt; have := ht.monotone (Fin.succ_le_castSucc_iff.mpr hgt); linarith [hs.1]
    · by_contra! hlt; have := ht.monotone (Fin.succ_le_castSucc_iff.mpr hlt); linarith [hs.2]
  simp [pwLin, hex, huniq]

/-- Explicit unit-slope tail formula for `pwLin t s` on `[t_k, ∞)`. -/
theorem pwLin_of_ge {k : ℕ} {t s : Fin (k + 1) → ℝ} (ht : StrictMono t)
    {y : ℝ} (hge : t (Fin.last k) ≤ y) :
    pwLin t s y = s (Fin.last k) + (y - t (Fin.last k)) := by
  classical
  have hno : ¬ ∃ m : Fin k, t m.castSucc ≤ y ∧ y < t m.succ := by
    rintro ⟨m, _, hhi⟩; have := ht.monotone (Fin.le_last m.succ); linarith
  simp [pwLin, hno]

/-- `pwLin t s` maps each interval `[t_m, t_{m+1})` into `[s_m, s_{m+1})`. -/
theorem pwLin_maps_Ico {k : ℕ} {t s : Fin (k + 1) → ℝ} (ht : StrictMono t)
    (hs : StrictMono s) (m : Fin k) {y : ℝ} (hlo : t m.castSucc ≤ y) (hhi : y < t m.succ) :
    s m.castSucc ≤ pwLin t s y ∧ pwLin t s y < s m.succ := by
  rw [pwLin_of_Ico ht m hlo hhi]
  have ht_pos : 0 < t m.succ - t m.castSucc := sub_pos.mpr (ht m.castSucc_lt_succ)
  have hs_pos : 0 < s m.succ - s m.castSucc := sub_pos.mpr (hs m.castSucc_lt_succ)
  refine ⟨le_add_of_nonneg_right (mul_nonneg (div_nonneg hs_pos.le ht_pos.le)
    (sub_nonneg.mpr hlo)), ?_⟩
  have hmul := mul_lt_mul_of_pos_left (sub_lt_sub_right hhi (t m.castSucc))
    (div_pos hs_pos ht_pos)
  rw [div_mul_cancel₀ _ ht_pos.ne'] at hmul; linarith

/-- Left-inverse property of `pwLin s t` for `pwLin t s` on `[0, ∞)`. -/
theorem pwLin_left_inv {k : ℕ} {t s : Fin (k + 1) → ℝ} (ht0 : t 0 = 0)
    (ht : StrictMono t) (_hs0 : s 0 = 0) (hs : StrictMono s) {y : ℝ} (hy0 : 0 ≤ y) :
    pwLin s t (pwLin t s y) = y := by
  rcases lt_or_ge y (t (Fin.last k)) with hlt | hge
  · obtain ⟨m, hm1, hm2⟩ := exists_grid_Ico ht0 ht hy0 hlt
    have hmap := pwLin_maps_Ico ht hs m hm1 hm2
    rw [pwLin_of_Ico hs m hmap.1 hmap.2, pwLin_of_Ico ht m hm1 hm2]
    have ht_ne : t m.succ - t m.castSucc ≠ 0 := sub_ne_zero.mpr (ht m.castSucc_lt_succ).ne'
    have hs_ne : s m.succ - s m.castSucc ≠ 0 := sub_ne_zero.mpr (hs m.castSucc_lt_succ).ne'
    field_simp [ht_ne, hs_ne]; ring
  · rw [pwLin_of_ge ht hge, pwLin_of_ge hs (by linarith)]; ring

/-- `pwLin t s` is strictly monotone on `[0, ∞)` whenever `t` and `s` are strictly increasing with
`t 0 = 0`. -/
theorem pwLin_strictMonoOn {k : ℕ} {t s : Fin (k + 1) → ℝ} (ht0 : t 0 = 0)
    (ht : StrictMono t) (_hs0 : s 0 = 0) (hs : StrictMono s) :
    StrictMonoOn (pwLin t s) (Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  rcases lt_or_ge y₁ (t (Fin.last k)) with h₁ | h₁
  · obtain ⟨m₁, hm₁a, hm₁b⟩ := exists_grid_Ico ht0 ht hy₁ h₁
    have hmap₁ := pwLin_maps_Ico ht hs m₁ hm₁a hm₁b
    rcases lt_or_ge y₂ (t (Fin.last k)) with h₂ | h₂
    · obtain ⟨m₂, hm₂a, hm₂b⟩ := exists_grid_Ico ht0 ht hy₂ h₂
      have hmap₂ := pwLin_maps_Ico ht hs m₂ hm₂a hm₂b
      rcases lt_trichotomy m₁ m₂ with hm | rfl | hm
      · exact hmap₁.2.trans_le ((hs.monotone (Fin.succ_le_castSucc_iff.mpr hm)).trans hmap₂.1)
      · rw [pwLin_of_Ico ht m₁ hm₁a hm₁b, pwLin_of_Ico ht m₁ hm₂a hm₂b]
        gcongr
        exact div_pos (sub_pos.mpr (hs m₁.castSucc_lt_succ))
          (sub_pos.mpr (ht m₁.castSucc_lt_succ))
      · have := ht.monotone (Fin.succ_le_castSucc_iff.mpr hm); linarith
    · rw [pwLin_of_ge ht h₂]
      have := hs.monotone (Fin.le_last m₁.succ); linarith [hmap₁.2]
  · rw [pwLin_of_ge ht h₁, pwLin_of_ge ht (h₁.trans hlt.le)]; linarith

/-- Uniform deviation bound on `[0, t_k]` for `pwLin t s` from node discrepancies
`|s i - t i| ≤ ε`. -/
theorem pwLin_sub_abs_le {k : ℕ} {t s : Fin (k + 1) → ℝ} (ht0 : t 0 = 0)
    (ht : StrictMono t) {ε : ℝ} (hclose : ∀ i : Fin (k + 1), |s i - t i| ≤ ε)
    {y : ℝ} (hy0 : 0 ≤ y) (hylast : y ≤ t (Fin.last k)) :
    |pwLin t s y - y| ≤ ε := by
  rcases eq_or_lt_of_le hylast with rfl | hlt
  · rw [pwLin_of_ge ht le_rfl]; simpa using hclose (Fin.last k)
  · obtain ⟨m, hm1, hm2⟩ := exists_grid_Ico ht0 ht hy0 hlt
    rw [pwLin_of_Ico ht m hm1 hm2]
    let α := (y - t m.castSucc) / (t m.succ - t m.castSucc)
    have hden : 0 < t m.succ - t m.castSucc := sub_pos.mpr (ht m.castSucc_lt_succ)
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hm1) hden.le
    have hα1 : α ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hm2.le _)
    have hid : s m.castSucc +
        (s m.succ - s m.castSucc) / (t m.succ - t m.castSucc) * (y - t m.castSucc) - y =
        (1 - α) * (s m.castSucc - t m.castSucc) + α * (s m.succ - t m.succ) := by
      dsimp only [α]; have hne := hden.ne'; field_simp [hne]; ring
    rw [hid]
    calc |(1 - α) * (s m.castSucc - t m.castSucc) + α * (s m.succ - t m.succ)|
      _ ≤ (1 - α) * |s m.castSucc - t m.castSucc| + α * |s m.succ - t m.succ| :=
        (abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0])
      _ ≤ (1 - α) * ε + α * ε := add_le_add
        (mul_le_mul_of_nonneg_left (hclose m.castSucc) (sub_nonneg.mpr hα1))
        (mul_le_mul_of_nonneg_left (hclose m.succ) hα0)
      _ = ε := by ring

/-- `pwLin t s` fixes `0` whenever `t 0 = 0`, `s 0 = 0`, and `t` is strictly increasing. -/
theorem pwLin_zero {k : ℕ} {t s : Fin (k + 1) → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t)
    (hs0 : s 0 = 0) : pwLin t s 0 = 0 := by
  rcases eq_or_lt_of_le (ht.monotone (Fin.zero_le (Fin.last k))) with hlast | hlast
  · have hk0 : k = 0 := Fin.ext_iff.mp (ht.injective hlast.symm)
    subst hk0
    rw [pwLin_of_ge ht (by simp [Fin.last_zero, ht0])]; simp [Fin.last_zero, ht0, hs0]
  · have hk0 : 0 < k := Nat.pos_of_ne_zero fun hk ↦ by subst hk; simp at hlast
    have ht1 : (0 : ℝ) < t ⟨1, Nat.succ_lt_succ hk0⟩ := by
      rw [← ht0]; exact ht (Fin.lt_def.mpr Nat.zero_lt_one)
    rw [pwLin_of_Ico ht ⟨0, hk0⟩ (by simp [ht0]) ht1]
    change s 0 + (s ⟨1, Nat.succ_lt_succ hk0⟩ - s 0) /
      (t ⟨1, Nat.succ_lt_succ hk0⟩ - t 0) * (0 - t 0) = 0
    rw [ht0, hs0]; ring

/-- `pwLin t s` is nonnegative on `[0, ∞)` when `t, s` are strictly increasing with
`t 0 = s 0 = 0`. -/
theorem pwLin_nonneg {k : ℕ} {t s : Fin (k + 1) → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs : StrictMono s) {y : ℝ} (hy0 : 0 ≤ y) :
    0 ≤ pwLin t s y := by
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · exact (pwLin_zero ht0 ht hs0).ge
  · exact (pwLin_zero ht0 ht hs0).symm.trans_le
      ((pwLin_strictMonoOn ht0 ht hs0 hs).monotoneOn le_rfl hy0 hy0)

/-- The Skorokhod time change `TimeChange` (`ℝ≥0 ≃o ℝ≥0`) induced by piecewise-linear
interpolation between two strictly increasing grids `t` and `s` starting at `0`. -/
noncomputable def mkPwLinTimeChange {k : ℕ} {t s : Fin (k + 1) → ℝ}
    (ht0 : t 0 = 0) (ht : StrictMono t) (hs0 : s 0 = 0) (hs : StrictMono s) :
    TimeChange where
  toFun y := ⟨pwLin t s (y : ℝ), pwLin_nonneg ht0 ht hs0 hs y.2⟩
  invFun z := ⟨pwLin s t (z : ℝ), pwLin_nonneg hs0 hs ht0 ht z.2⟩
  left_inv y := Subtype.ext (pwLin_left_inv ht0 ht hs0 hs y.2)
  right_inv z := Subtype.ext (pwLin_left_inv hs0 hs ht0 ht z.2)
  map_rel_iff' {y₁ y₂} := (pwLin_strictMonoOn ht0 ht hs0 hs).le_iff_le y₁.2 y₂.2

/-- Coercion of `mkPwLinTimeChange` to `ℝ` evaluates to `pwLin`. -/
@[simp, grind =]
theorem coe_mkPwLinTimeChange {k : ℕ} {t s : Fin (k + 1) → ℝ}
    (ht0 : t 0 = 0) (ht : StrictMono t) (hs0 : s 0 = 0) (hs : StrictMono s) (y : ℝ≥0) :
    (mkPwLinTimeChange ht0 ht hs0 hs y : ℝ) = pwLin t s (y : ℝ) := by
  dsimp [mkPwLinTimeChange]; rfl

/-- Symmetry of `mkPwLinTimeChange` swaps the source and target grids. -/
@[simp, grind =]
theorem mkPwLinTimeChange_symm {k : ℕ} {t s : Fin (k + 1) → ℝ}
    (ht0 : t 0 = 0) (ht : StrictMono t) (hs0 : s 0 = 0) (hs : StrictMono s) :
    (mkPwLinTimeChange ht0 ht hs0 hs).symm = mkPwLinTimeChange hs0 hs ht0 ht := by
  ext z; rfl

/-- Evaluation formula for `mkPwLinTimeChange` in `ℝ≥0`. -/
theorem mkPwLinTimeChange_apply {k : ℕ} {t s : Fin (k + 1) → ℝ}
    (ht0 : t 0 = 0) (ht : StrictMono t) (hs0 : s 0 = 0) (hs : StrictMono s) (y : ℝ≥0) :
    mkPwLinTimeChange ht0 ht hs0 hs y = Real.toNNReal (pwLin t s (y : ℝ)) := by
  ext; rw [coe_mkPwLinTimeChange]
  exact (Real.coe_toNNReal (pwLin t s (y : ℝ)) (pwLin_nonneg ht0 ht hs0 hs y.2)).symm

/-! ### Rational Step Paths and Skorokhod $J_1$ Approximation -/

/-- Index `j : Fin (k + 1)` of the active interval `[q_j, q_{j+1})` for a rational grid
`q : Fin (k + 1) → ℚ≥0` at time `t : ℝ≥0`. -/
noncomputable def stepIndexQ {k : ℕ} (q : Fin (k + 1) → ℚ≥0) (t : ℝ≥0) : Fin (k + 1) := by
  classical
  let S := Finset.univ.filter fun j : Fin (k + 1) ↦ (q j : ℝ≥0) ≤ t
  exact if h : S.Nonempty then S.max' h else 0

/-- Maximality property of `stepIndexQ q t` among grid indices with `q j ≤ t`. -/
theorem stepIndexQ_spec {k : ℕ} {q : Fin (k + 1) → ℚ≥0} (hq0 : q 0 = 0) (t : ℝ≥0) :
    (q (stepIndexQ q t) : ℝ≥0) ≤ t ∧
      ∀ j : Fin (k + 1), (q j : ℝ≥0) ≤ t → j ≤ stepIndexQ q t := by
  classical
  let S := Finset.univ.filter fun j : Fin (k + 1) ↦ (q j : ℝ≥0) ≤ t
  have hne : S.Nonempty := ⟨0, by simp [S, hq0]⟩
  rw [show stepIndexQ q t = S.max' hne by simp [stepIndexQ, hne, S]]
  exact ⟨(Finset.mem_filter.mp (Finset.max'_mem S hne)).2,
    fun j hj ↦ Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩

/-- Interval identification for `stepIndexQ` given consecutive grid indices `j₀, j₁`. -/
theorem stepIndexQ_eq_of_mem_Ico' {k : ℕ} {q : Fin (k + 1) → ℚ≥0} (hq0 : q 0 = 0)
    (hq : StrictMono q) (j₀ j₁ : Fin (k + 1)) (hj : j₁.1 = j₀.1 + 1) {t : ℝ≥0}
    (hlo : (q j₀ : ℝ≥0) ≤ t) (hhi : t < (q j₁ : ℝ≥0)) :
    stepIndexQ q t = j₀ := by
  have hs := stepIndexQ_spec hq0 t
  refine le_antisymm ?_ (hs.2 j₀ hlo)
  by_contra! hgt
  have hmono : ((q j₁ : ℚ≥0) : ℝ) ≤ ((q (stepIndexQ q t) : ℚ≥0) : ℝ) := by
    exact_mod_cast hq.monotone (Fin.le_def.mpr (by rw [hj]; exact Nat.succ_le_of_lt hgt))
  have h1 : ((q (stepIndexQ q t) : ℚ≥0) : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hs.1
  have h2 : (t : ℝ) < ((q j₁ : ℚ≥0) : ℝ) := NNReal.coe_lt_coe.mpr hhi
  linarith

/-- Interval identification `stepIndexQ q t = j.castSucc` for `t ∈ [q j.castSucc, q j.succ)`. -/
theorem stepIndexQ_eq_of_mem_Ico {k : ℕ} {q : Fin (k + 1) → ℚ≥0} (hq0 : q 0 = 0)
    (hq : StrictMono q) (j : Fin k) {t : ℝ≥0}
    (hlo : (q j.castSucc : ℝ≥0) ≤ t) (hhi : t < (q j.succ : ℝ≥0)) :
    stepIndexQ q t = j.castSucc :=
  stepIndexQ_eq_of_mem_Ico' hq0 hq j.castSucc j.succ rfl hlo hhi

/-- Tail identification `stepIndexQ q t = Fin.last k` when `q (Fin.last k) ≤ t`. -/
theorem stepIndexQ_eq_last_of_le {k : ℕ} {q : Fin (k + 1) → ℚ≥0} (hq0 : q 0 = 0)
    {t : ℝ≥0} (hlast : (q (Fin.last k) : ℝ≥0) ≤ t) :
    stepIndexQ q t = Fin.last k :=
  le_antisymm (Fin.le_last _) ((stepIndexQ_spec hq0 t).2 (Fin.last k) hlast)

/-- Càdlàg step path taking value `d (idx j)` on `[q_j, q_{j+1})` and `d (idx (Fin.last k))` on
`[q (Fin.last k), ∞)`. -/
noncomputable def ratStepPath {S : Type*} [TopologicalSpace S] {k : ℕ} (d : ℕ → S)
    (q : Fin (k + 1) → ℚ≥0) (idx : Fin (k + 1) → ℕ) (hq0 : q 0 = 0) (hq : StrictMono q) :
    ProbabilityTheory.SkorokhodSpace S where
  toFun t := d (idx (stepIndexQ q t))
  isCadlag' := by
    let qR : Fin (k + 1) → ℝ := fun i ↦ ((q i : ℚ≥0) : ℝ)
    have hqR0 : qR 0 = 0 := by simp [qR, hq0]
    have hqR : StrictMono qR := fun _ _ h ↦ by dsimp only [qR]; exact_mod_cast hq h
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rcases lt_or_ge (t : ℝ) (qR (Fin.last k)) with hlt | hge
      · obtain ⟨j, hj1, hj2⟩ := exists_grid_Ico hqR0 hqR t.2 hlt
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((isOpen_lt NNReal.continuous_coe continuous_const).mem_nhds hj2)] with s hts hs
        rw [stepIndexQ_eq_of_mem_Ico hq0 hq j
              (NNReal.coe_le_coe.mp (hj1.trans (NNReal.coe_le_coe.mpr hts.le)))
              (NNReal.coe_lt_coe.mp hs),
            stepIndexQ_eq_of_mem_Ico hq0 hq j
              (NNReal.coe_le_coe.mp hj1) (NNReal.coe_lt_coe.mp hj2)]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hts
        rw [stepIndexQ_eq_last_of_le hq0
              (NNReal.coe_le_coe.mp (hge.trans (NNReal.coe_le_coe.mpr hts.le))),
            stepIndexQ_eq_last_of_le hq0 (NNReal.coe_le_coe.mp hge)]
    · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
      · exact ⟨d (idx (stepIndexQ q 0)), by
          rw [show Set.Iio (0 : ℝ≥0) = ∅ by ext s; simp, nhdsWithin_empty]; exact tendsto_bot⟩
      · have hgrid_left : ∀ (i : Fin (k + 1)), i ≠ 0 → (t : ℝ) = qR i →
            ∃ l : S, Tendsto (fun s : ℝ≥0 ↦ d (idx (stepIndexQ q s))) (𝓝[<] t) (𝓝 l) := by
          intro i hi hti
          let m : Fin k := ⟨i.1 - 1, by
            have := i.2; have := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi); omega⟩
          have hmi : m.succ = i :=
            Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)))
          refine ⟨d (idx m.castSucc), tendsto_const_nhds.congr' ?_⟩
          have hlo_lt : qR m.castSucc < (t : ℝ) := by
            rw [hti, ← hmi]; exact hqR m.castSucc_lt_succ
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
            ((isOpen_lt continuous_const NNReal.continuous_coe).mem_nhds hlo_lt)] with s hst hs_lo
          have hst' : (s : ℝ) < qR m.succ :=
            (NNReal.coe_lt_coe.mpr hst).trans_eq (hti.trans (congrArg qR hmi.symm))
          rw [stepIndexQ_eq_of_mem_Ico hq0 hq m
            (NNReal.coe_le_coe.mp hs_lo.le) (NNReal.coe_lt_coe.mp hst')]
        rcases lt_trichotomy (t : ℝ) (qR (Fin.last k)) with hlt | heq | hgt
        · obtain ⟨j, hj1, hj2⟩ := exists_grid_Ico hqR0 hqR t.2 hlt
          rcases eq_or_lt_of_le hj1 with hj_eq | hj_lt
          · have hj0 : j.castSucc ≠ 0 := fun h0 ↦ by
              rw [h0, hqR0] at hj_eq; exact (NNReal.coe_pos.mpr ht0).ne' hj_eq.symm
            exact hgrid_left j.castSucc hj0 hj_eq.symm
          · refine ⟨d (idx j.castSucc), tendsto_const_nhds.congr' ?_⟩
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
              ((isOpen_lt continuous_const NNReal.continuous_coe).mem_nhds hj_lt)]
              with s hst hs_lo
            rw [stepIndexQ_eq_of_mem_Ico hq0 hq j (NNReal.coe_le_coe.mp hs_lo.le)
              (NNReal.coe_lt_coe.mp ((NNReal.coe_lt_coe.mpr hst).trans hj2))]
        · have hlast0 : Fin.last k ≠ 0 := fun h0 ↦ by
            rw [h0, hqR0] at heq; exact (NNReal.coe_pos.mpr ht0).ne' heq
          exact hgrid_left (Fin.last k) hlast0 heq
        · refine ⟨d (idx (Fin.last k)), tendsto_const_nhds.congr' ?_⟩
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
            ((isOpen_lt continuous_const NNReal.continuous_coe).mem_nhds hgt)] with s _ hs_lo
          rw [stepIndexQ_eq_last_of_le hq0 (NNReal.coe_le_coe.mp hs_lo.le)]

/-- Pointwise evaluation formula for `ratStepPath`. -/
@[simp, grind =]
theorem ratStepPath_apply {S : Type*} [TopologicalSpace S] {k : ℕ} (d : ℕ → S)
    (q : Fin (k + 1) → ℚ≥0) (idx : Fin (k + 1) → ℕ) (hq0 : q 0 = 0) (hq : StrictMono q)
    (t : ℝ≥0) :
    ratStepPath d q idx hq0 hq t = d (idx (stepIndexQ q t)) := by
  dsimp [ratStepPath]

/-- Finite oscillation partition of `[0, B]` for a càdlàg path into a pseudometric space. -/
theorem exists_osc_partition_nnreal {S : Type*} [PseudoMetricSpace S]
    (f : ProbabilityTheory.SkorokhodSpace S) (B : ℝ≥0) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (t : Fin (k + 2) → ℝ≥0),
      t 0 = 0 ∧ t (Fin.last (k + 1)) = B ∧ StrictMono t ∧
      ∀ (j : Fin (k + 1)) (u v : ℝ≥0),
        t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ →
          dist (f u) (f v) < ε := by
  let IsOsc (b : ℝ≥0) (k : ℕ) (t : Fin (k + 2) → ℝ≥0) : Prop :=
    t 0 = 0 ∧ t (Fin.last (k + 1)) = b ∧ StrictMono t ∧
      ∀ (j : Fin (k + 1)) (u v : ℝ≥0),
        t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ →
          dist (f u) (f v) < ε
  have hsnoc : ∀ {b₀ : ℝ≥0} {k : ℕ} {t : Fin (k + 2) → ℝ≥0},
      IsOsc b₀ k t → ∀ {b : ℝ≥0}, b₀ < b →
      (∀ u v : ℝ≥0, b₀ ≤ u → u < b → b₀ ≤ v → v < b → dist (f u) (f v) < ε) →
      IsOsc b (k + 1) (Fin.snoc t b) := by
    intro b₀ k t ht b hb hb_osc
    have hcs : ∀ i : Fin (k + 2), (Fin.snoc t b : Fin (k + 3) → ℝ≥0) i.castSucc = t i :=
      fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ≥0) b t i
    have hlast : (Fin.snoc t b : Fin (k + 3) → ℝ≥0) (Fin.last (k + 2)) = b :=
      Fin.snoc_last (α := fun _ ↦ ℝ≥0) b t
    refine ⟨by rw [← Fin.castSucc_zero, hcs, ht.1], hlast,
      Fin.strictMono_iff_lt_succ.mpr fun j ↦ Fin.lastCases
        (by rw [Fin.succ_last, hlast, hcs, ht.2.1]; exact hb)
        (fun i ↦ by rw [Fin.succ_castSucc, hcs, hcs]; exact ht.2.2.1 i.castSucc_lt_succ) j,
      fun j ↦ Fin.lastCases
        (fun u v hu1 hu2 hv1 hv2 ↦ by
          rw [hcs, ht.2.1] at hu1 hv1; rw [Fin.succ_last, hlast] at hu2 hv2
          exact hb_osc u v hu1 hu2 hv1 hv2)
        (fun i u v hu1 hu2 hv1 hv2 ↦ by
          rw [hcs] at hu1 hv1; rw [Fin.succ_castSucc, hcs] at hu2 hv2
          exact ht.2.2.2 i u v hu1 hu2 hv1 hv2) j⟩
  let A : Set ℝ := {x : ℝ | ∃ b : ℝ≥0, (b : ℝ) = x ∧ 0 < b ∧ b ≤ B ∧ ∃ k t, IsOsc b k t}
  have hA_ne : A.Nonempty := by
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (f.isCadlag.isRightContinuous 0) (ε / 2) (half_pos hε)
    let d : ℝ≥0 := min (Real.toNNReal δ) B
    have hd_pos : 0 < d := lt_min (Real.toNNReal_pos.mpr hδ) hB
    refine ⟨(d : ℝ), d, rfl, hd_pos, min_le_right _ _, 0, ![0, d], rfl, rfl,
      Fin.strictMono_iff_lt_succ.mpr fun j ↦ by fin_cases j; exact hd_pos,
      fun j u v _ hu2 _ hv2 ↦ ?_⟩
    fin_cases j
    have hdist : ∀ w : ℝ≥0, w < d → dist (f w) (f 0) < ε / 2 := fun w hw ↦ by
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ w) with rfl | hw0
      · simpa using half_pos hε
      · refine hδ_lt hw0 ?_
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg w)]
        exact (NNReal.coe_lt_coe.mpr (hw.trans_le (min_le_left _ _))).trans_eq
          (Real.coe_toNNReal δ hδ.le)
    calc dist (f u) (f v) ≤ dist (f u) (f 0) + dist (f v) (f 0) := dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hdist u hu2) (hdist v hv2)
      _ = ε := add_halves ε
  have hA_bdd : BddAbove A := ⟨(B : ℝ), by rintro _ ⟨b, rfl, _, hbB, _⟩; exact hbB⟩
  let xStar := sSup A
  have hxStar_pos : 0 < xStar := by
    rcases hA_ne with ⟨x₀, b₀, hx₀, hb₀, hb₀B, k₀, t₀, ht₀⟩
    have hmem₀ : (b₀ : ℝ) ∈ A := ⟨b₀, rfl, hb₀, hb₀B, k₀, t₀, ht₀⟩
    exact (NNReal.coe_pos.mpr hb₀).trans_le (le_csSup hA_bdd hmem₀)
  have hxStar_le : xStar ≤ (B : ℝ) := csSup_le hA_ne fun _ ⟨b, hb, _, hbB, _⟩ ↦ by
    subst hb; exact hbB
  let bStar : ℝ≥0 := ⟨xStar, hxStar_pos.le⟩
  have hbStar_coe : (bStar : ℝ) = xStar := rfl
  have hbStar_mem : xStar ∈ A := by
    obtain ⟨L, hL⟩ := f.isCadlag.tendsto_nhdsLT bStar
    obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hL (ε / 2) (half_pos hε)
    obtain ⟨_, ⟨b, rfl, hb0, hbB, k, t, ht⟩, hx_gt⟩ :=
      exists_lt_of_lt_csSup hA_ne (sub_lt_self xStar hδ₁)
    rcases eq_or_lt_of_le (le_csSup hA_bdd ⟨b, rfl, hb0, hbB, k, t, ht⟩) with h_eq | h_lt
    · exact ⟨b, h_eq, hb0, hbB, k, t, ht⟩
    · refine ⟨bStar, rfl, hxStar_pos, hxStar_le, k + 1, Fin.snoc t bStar,
        hsnoc ht (NNReal.coe_lt_coe.mp h_lt) fun u v hu1 hu2 hv1 hv2 ↦ ?_⟩
      have hdistL : ∀ w : ℝ≥0, b ≤ w → w < bStar → dist (f w) L < ε / 2 := fun w hw1 hw2 ↦ by
        refine hδ₁_lt hw2 ?_
        rw [NNReal.dist_eq, abs_of_neg (sub_neg.mpr (NNReal.coe_lt_coe.mpr hw2)), hbStar_coe]
        have : (b : ℝ) ≤ (w : ℝ) := NNReal.coe_le_coe.mpr hw1; linarith
      calc dist (f u) (f v) ≤ dist (f u) L + dist (f v) L := dist_triangle_right _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hdistL u hu1 hu2) (hdistL v hv1 hv2)
        _ = ε := add_halves ε
  have hbStar_eq : bStar = B := by
    apply NNReal.coe_injective
    by_contra hne
    have hlt : bStar < B := NNReal.coe_lt_coe.mp (lt_of_le_of_ne hxStar_le hne)
    obtain ⟨δ₂, hδ₂, hδ₂_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (f.isCadlag.isRightContinuous bStar) (ε / 2) (half_pos hε)
    let d₂ : ℝ≥0 := min (Real.toNNReal δ₂) (B - bStar)
    have hd₂_pos : 0 < d₂ := lt_min (Real.toNNReal_pos.mpr hδ₂) (tsub_pos_of_lt hlt)
    obtain ⟨b, hb_eq, _, _, k, t, ht⟩ := hbStar_mem
    have hb_eq' : b = bStar := NNReal.coe_injective hb_eq; subst hb_eq'
    have hmem : ((bStar + d₂ : ℝ≥0) : ℝ) ∈ A := by
      have hle_B : bStar + d₂ ≤ B :=
        add_tsub_cancel_of_le hlt.le ▸ add_le_add_right (min_le_right _ _) bStar
      refine ⟨bStar + d₂, rfl, pos_of_gt (lt_add_of_pos_right bStar hd₂_pos), hle_B,
        k + 1, Fin.snoc t (bStar + d₂), hsnoc ht (lt_add_of_pos_right bStar hd₂_pos)
          fun u v hu1 hu2 hv1 hv2 ↦ ?_⟩
      have hdistB : ∀ w : ℝ≥0, bStar ≤ w → w < bStar + d₂ → dist (f w) (f bStar) < ε / 2 :=
        fun w hw1 hw2 ↦ by
          rcases eq_or_lt_of_le hw1 with rfl | hw_gt
          · simpa using half_pos hε
          · refine hδ₂_lt hw_gt ?_
            rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hw1))]
            have hle_d₂ : (w : ℝ) - (bStar : ℝ) < (d₂ : ℝ) := by
              have := NNReal.coe_lt_coe.mpr hw2; push_cast at this; linarith
            exact hle_d₂.trans_le ((NNReal.coe_le_coe.mpr (min_le_left _ _)).trans_eq
              (Real.coe_toNNReal δ₂ hδ₂.le))
      calc dist (f u) (f v) ≤ dist (f u) (f bStar) + dist (f v) (f bStar) :=
          dist_triangle_right _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hdistB u hu1 hu2) (hdistB v hv1 hv2)
        _ = ε := add_halves ε
    have hle := le_csSup hA_bdd hmem
    have : (bStar : ℝ) < ((bStar + d₂ : ℝ≥0) : ℝ) :=
      NNReal.coe_lt_coe.mpr (lt_add_of_pos_right bStar hd₂_pos)
    linarith
  obtain ⟨b, hb_eq, _, _, k, t, ht⟩ := hbStar_mem
  exact ⟨k, t, ht.1, ht.2.1.trans ((NNReal.coe_injective hb_eq).trans hbStar_eq),
    ht.2.2.1, ht.2.2.2⟩

/-- Every càdlàg path in a pseudometric space with dense sequence `d : ℕ → S` is `ε`-close on
`[0, T]` in Skorokhod $J_1$ cost to a rational step path `ratStepPath d q idx hq0 hq`. -/
theorem exists_ratStepPath_cost_lt {S : Type*} [PseudoMetricSpace S] (d : ℕ → S)
    (hd : DenseRange d) (f : ProbabilityTheory.SkorokhodSpace S) (T : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (k : ℕ) (q : Fin (k + 1) → ℚ≥0) (idx : Fin (k + 1) → ℕ)
      (hq0 : q 0 = 0) (hq : StrictMono q) (γ : TimeChange),
      skorokhodCostAt f (ratStepPath d q idx hq0 hq) T γ < ε := by
  let B : ℝ≥0 := T + 1
  obtain ⟨k, t, ht0, htB, ht_mono, ht_osc⟩ :=
    exists_osc_partition_nnreal f B (by positivity) (by linarith : 0 < ε / 4)
  let gap : ℝ := Finset.univ.inf' Finset.univ_nonempty
    fun j : Fin (k + 1) ↦ (t j.succ : ℝ) - (t j.castSucc : ℝ)
  have hgap : 0 < gap := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦
    sub_pos.mpr (NNReal.coe_lt_coe.mpr (ht_mono j.castSucc_lt_succ))
  let δ : ℝ := min (ε / 2) (min (gap / 3) (1 / 2))
  have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hq_ex : ∀ i : Fin (k + 2), ∃ qi : ℚ≥0,
      |((qi : ℚ≥0) : ℝ) - (t i : ℝ)| < δ ∧ (i = 0 → qi = 0) := fun i ↦ by
    by_cases h0 : i = 0
    · exact ⟨0, by simp [h0, ht0, hδ], fun _ ↦ rfl⟩
    · obtain ⟨qi, hqi1, hqi2⟩ := exists_rat_btwn (sub_lt_self (t i : ℝ) hδ)
      have hqi_pos : 0 < qi := by
        let j : Fin (k + 1) := ⟨i.1 - 1, by have := i.2; have := Fin.val_ne_of_ne h0; omega⟩
        have hji : j.succ = i :=
          Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.val_ne_of_ne h0)))
        have h1 : gap ≤ (t j.succ : ℝ) - (t j.castSucc : ℝ) :=
          Finset.inf'_le _ (Finset.mem_univ j)
        have h2 : (0 : ℝ) ≤ (t j.castSucc : ℝ) := (t j.castSucc).2
        have hδ_gap : δ ≤ gap / 3 := (min_le_right _ _).trans (min_le_left _ _)
        rw [hji] at h1; exact (Rat.cast_pos (K := ℝ)).mp (by linarith)
      let qi' : ℚ≥0 := ⟨qi, hqi_pos.le⟩
      refine ⟨qi', ?_, fun h ↦ (h0 h).elim⟩
      change |(qi : ℝ) - (t i : ℝ)| < δ; rw [abs_lt]; exact ⟨by linarith, by linarith⟩
  choose q hq_close hq0_imp using hq_ex
  have hq0 : q 0 = 0 := hq0_imp 0 rfl
  have hq_mono : StrictMono q := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    have hgap_j : gap ≤ (t j.succ : ℝ) - (t j.castSucc : ℝ) :=
      Finset.inf'_le _ (Finset.mem_univ j)
    have hδ_gap : δ ≤ gap / 3 := (min_le_right _ _).trans (min_le_left _ _)
    have hlt : ((q j.castSucc : ℚ≥0) : ℝ) < ((q j.succ : ℚ≥0) : ℝ) := by
      linarith [(abs_lt.mp (hq_close j.castSucc)).2, (abs_lt.mp (hq_close j.succ)).1]
    exact_mod_cast hlt
  have hidx_ex : ∀ i : Fin (k + 2), ∃ n : ℕ, dist (d n) (f (t i)) < ε / 4 := fun i ↦ by
    obtain ⟨n, hn⟩ := hd.exists_dist_lt (f (t i)) (by linarith : 0 < ε / 4)
    exact ⟨n, by rwa [dist_comm]⟩
  choose idx hidx using hidx_ex
  let g := ratStepPath d q idx hq0 hq_mono
  let tR : Fin (k + 2) → ℝ := fun i ↦ (t i : ℝ)
  let qR : Fin (k + 2) → ℝ := fun i ↦ ((q i : ℚ≥0) : ℝ)
  have htR0 : tR 0 = 0 := by simp [tR, ht0]
  have hqR0 : qR 0 = 0 := by simp [qR, hq0]
  have htR_mono : StrictMono tR := fun _ _ h ↦ NNReal.coe_lt_coe.mpr (ht_mono h)
  have hqR_mono : StrictMono qR := fun _ _ h ↦ by dsimp only [qR]; exact_mod_cast hq_mono h
  let γ := mkPwLinTimeChange hqR0 hqR_mono htR0 htR_mono
  have hq_last_gt : (T : ℝ) < qR (Fin.last (k + 1)) := by
    have hlast_eq : tR (Fin.last (k + 1)) = (T : ℝ) + 1 := by simp [tR, htB, B, NNReal.coe_add]
    have hδ_half : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [(abs_lt.mp (hq_close (Fin.last (k + 1)))).1]
  have hδ_ε : δ ≤ ε / 2 := min_le_left _ _
  refine ⟨k + 1, q, idx, hq0, hq_mono, γ,
    (skorokhodCostAt_le_iff.mpr ⟨?_, ?_⟩).trans_lt (half_lt_self hε)⟩
  · refine timeDistortion_le fun s hs ↦ ?_
    have hs_last : (s : ℝ) ≤ qR (Fin.last (k + 1)) :=
      (NNReal.coe_le_coe.mpr hs).trans hq_last_gt.le
    dsimp only [γ]; rw [coe_mkPwLinTimeChange]
    exact (pwLin_sub_abs_le hqR0 hqR_mono
      (fun i ↦ by rw [abs_sub_comm]; exact (hq_close i).le) s.2 hs_last).trans hδ_ε
  · refine distSupAt_le fun s hs ↦ ?_
    have hs_lt : (s : ℝ) < qR (Fin.last (k + 1)) :=
      (NNReal.coe_le_coe.mpr hs).trans_lt hq_last_gt
    obtain ⟨j, hj1, hj2⟩ := exists_grid_Ico hqR0 hqR_mono s.2 hs_lt
    have hs1 : (q j.castSucc : ℝ≥0) ≤ s := NNReal.coe_le_coe.mp hj1
    have hs2 : s < (q j.succ : ℝ≥0) := NNReal.coe_lt_coe.mp hj2
    have hmap := pwLin_maps_Ico hqR_mono htR_mono j hj1 hj2
    have hγ_lo : t j.castSucc ≤ γ s := NNReal.coe_le_coe.mp (by
      dsimp only [γ]; rw [coe_mkPwLinTimeChange]; exact hmap.1)
    have hγ_hi : γ s < t j.succ := NNReal.coe_lt_coe.mp (by
      dsimp only [γ]; rw [coe_mkPwLinTimeChange]; exact hmap.2)
    have hg_eq : g s = d (idx j.castSucc) := by
      dsimp only [g]; rw [ratStepPath_apply, stepIndexQ_eq_of_mem_Ico hq0 hq_mono j hs1 hs2]
    rw [hg_eq]
    calc dist (f (γ s)) (d (idx j.castSucc))
      _ ≤ dist (f (γ s)) (f (t j.castSucc)) + dist (d (idx j.castSucc)) (f (t j.castSucc)) :=
        dist_triangle_right _ _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add
        (ht_osc j (γ s) (t j.castSucc) hγ_lo hγ_hi le_rfl (ht_mono j.castSucc_lt_succ)).le
        (hidx j.castSucc).le
      _ = ε / 2 := by ring

end Papers.arxiv_2608_15344
