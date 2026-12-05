module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Jeang, Vladimir Podolskii, "Tight
   Bounds for Online Scheduling in the One-Fast-Many-Slow Machines Setting", arXiv:2602.22108,
   https://arxiv.org/abs/2602.22108. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22108.Defs
public import Papers.arxiv_2602_22108.FreeIntervals
public import Papers.arxiv_2602_22108.AlgorithmH

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Competitive Analysis of Algorithm `H` (Eventually-Committing Model)

This module formalizes Section 3.2 and Section 3.3 of
John Jeang and Vladimir Podolskii, *Tight Bounds for Online Scheduling in the One-Fast-Many-Slow
Machines Setting* (`arXiv:2602.22108`), proving that Algorithm `H` is `φ`-competitive in the
eventually-committing model.

## Main definitions

- `actualSet`, `fakeSet`, `fakeBigSet`, `fakeSmallSet`: the task sets `A`, `F`, `F_big`, `F_small`
  assigned to `H`'s fast machine (Section 3.2).
- `standbyAt`, `standbyBefore`: the standby sets `S_t` and `S_{t⁻}`.
- `rcopt`, `alphaSet`, `betaSet`, `betaAt`, `alphaBetaGap`: the threshold time `R(C^∞ / φ)`,
  sets `α`, `β`, `β^t`, and slack `ε = C^∞ / φ - (Σ_α + Σ_β)` (Section 3.3).

## Main results

- `actual_or_fake_opt_fast_at_arrival`: **Lemma 2** (`lem:AFstartfast`).
- `set_properties`: **Lemma 3** (`lem:setprops`).
- `fake_arrival_lt_rcopt`: **Lemma 4** (`lem:nolatearrive`).
- `fastLoad_alpha_add_beta_lt`: **Lemma 5** (`lem:boundalphabeta`).
- `early_eligible`: **Lemma 6** (`lem:early_eligible`).
- `fastMakespan_le_of_last_free_eligible`: **Lemma 7** (`lem:weirdgood`).
- `fastMakespan_le_of_late_small_start`: **Lemma 8** (`lem:nolatesmall`).
- `fastMakespan_le_of_late_free`: **Lemma 9** (`lem:lategaps`).
-/

public section

namespace Papers.arxiv_2602_22108

/-! ### Task classification sets for Algorithm `H` (Sections 3.2–3.3) -/

/-- Actual fast tasks `A`: tasks run on the fast machine by both `H` and `OPT(∞)`. -/
noncomputable def actualSet (T : TAP) : Finset (Fin T.n) := by
  classical
  exact Finset.univ.filter fun i ↦
    (algHSchedule T).machine i = .fast ∧ optMachine T i = .fast

/-- Fake fast tasks `F`: tasks run on the fast machine by `H` but on a slow machine by `OPT(∞)`. -/
noncomputable def fakeSet (T : TAP) : Finset (Fin T.n) := by
  classical
  exact Finset.univ.filter fun i ↦
    (algHSchedule T).machine i = .fast ∧ optMachine T i = .slow

/-- Large fake tasks `F_big`: tasks in `F` with largeness strictly exceeding `C^∞ / φ`. -/
noncomputable def fakeBigSet (T : TAP) : Finset (Fin T.n) := by
  classical
  exact (fakeSet T).filter fun i ↦ optMakespan T / Real.goldenRatio < (T.tasks i).largeness

/-- Small fake tasks `F_small`: tasks in `F` with largeness at most `C^∞ / φ`. -/
noncomputable def fakeSmallSet (T : TAP) : Finset (Fin T.n) := by
  classical
  exact (fakeSet T).filter fun i ↦ (T.tasks i).largeness ≤ optMakespan T / Real.goldenRatio

/-- Standby set `S_t`: tasks arrived by `t` that have not started before `t` and are not assigned
to a slow machine at time `t` (thus including any task starting on `H`'s fast machine at `t`). -/
noncomputable def standbyAt (T : TAP) (t : ℝ) : Finset (Fin T.n) := by
  classical
  exact Finset.univ.filter fun i ↦
    (T.tasks i).arrival ≤ t ∧ t ≤ (algHSchedule T).start i ∧
      ¬ ((algHSchedule T).machine i = .slow ∧ (algHSchedule T).start i = t)

/-- Left-limit standby set `S_{t⁻}`: tasks on standby throughout `(t - δ, t)` for all small
`δ > 0`, canonically `{i | t_i < t ∧ t ≤ start i}`. -/
noncomputable def standbyBefore (T : TAP) (t : ℝ) : Finset (Fin T.n) := by
  classical
  exact Finset.univ.filter fun i ↦ (T.tasks i).arrival < t ∧ t ≤ (algHSchedule T).start i

/-- Critical arrival threshold `R(C^∞ / φ)` at which `OPT`'s makespan first reaches `C^∞ / φ`. -/
noncomputable def rcopt (T : TAP) : ℝ :=
  knowTime T (optMakespan T / Real.goldenRatio)

theorem rcopt_eq (T : TAP) : rcopt T = knowTime T (optMakespan T / Real.goldenRatio) := by rfl

/-- Tasks arriving strictly before `R(C^∞ / φ)`. -/
noncomputable def beforeRcoptSet (T : TAP) : Finset (Fin T.n) := by
  classical
  exact Finset.univ.filter fun i ↦ (T.tasks i).arrival < rcopt T

/-- The set `α = S_{t_l} ∩ A` at the last arrival time `t_l < R(C^∞ / φ)` (empty if no task
arrives strictly before `R(C^∞ / φ)`). -/
noncomputable def alphaSet (T : TAP) : Finset (Fin T.n) := by
  classical
  exact if h : (beforeRcoptSet T).Nonempty then
    let tl := ((beforeRcoptSet T).image fun i ↦ (T.tasks i).arrival).max' (h.image _)
    standbyAt T tl ∩ actualSet T
  else ∅

/-- The set `β = S_{t_l} ∩ F_big` at the last arrival time `t_l < R(C^∞ / φ)` (empty if no task
arrives strictly before `R(C^∞ / φ)`). -/
noncomputable def betaSet (T : TAP) : Finset (Fin T.n) := by
  classical
  exact if h : (beforeRcoptSet T).Nonempty then
    let tl := ((beforeRcoptSet T).image fun i ↦ (T.tasks i).arrival).max' (h.image _)
    standbyAt T tl ∩ fakeBigSet T
  else ∅

/-- Remaining large fake tasks `β^t = S_t ∩ F_big` on standby at time `t`. -/
noncomputable def betaAt (T : TAP) (t : ℝ) : Finset (Fin T.n) := by
  classical
  exact standbyAt T t ∩ fakeBigSet T

/-- The slack `ε = C^∞ / φ - (Σ_α + Σ_β)` (eq. (8)). -/
noncomputable def alphaBetaGap (T : TAP) : ℝ :=
  optMakespan T / Real.goldenRatio - (T.fastLoad (alphaSet T) + T.fastLoad (betaSet T))

/-- Large fake tasks arriving at or after `t^*` (`F_big'` in Case 2 of Theorem 1). -/
noncomputable def fbigPrime (T : TAP) (tStar : ℝ) : Finset (Fin T.n) := by
  classical
  exact (fakeBigSet T).filter fun i ↦ tStar ≤ (T.tasks i).arrival

theorem mem_actualSet {T : TAP} {i : Fin T.n} :
    i ∈ actualSet T ↔ (algHSchedule T).machine i = .fast ∧ optMachine T i = .fast := by
  classical unfold actualSet; simp

theorem mem_fakeSet {T : TAP} {i : Fin T.n} :
    i ∈ fakeSet T ↔ (algHSchedule T).machine i = .fast ∧ optMachine T i = .slow := by
  classical unfold fakeSet; simp

theorem mem_fakeBigSet {T : TAP} {i : Fin T.n} :
    i ∈ fakeBigSet T ↔
      i ∈ fakeSet T ∧ optMakespan T / Real.goldenRatio < (T.tasks i).largeness := by
  classical unfold fakeBigSet; simp

theorem mem_fakeSmallSet {T : TAP} {i : Fin T.n} :
    i ∈ fakeSmallSet T ↔
      i ∈ fakeSet T ∧ (T.tasks i).largeness ≤ optMakespan T / Real.goldenRatio := by
  classical unfold fakeSmallSet; simp

theorem mem_beforeRcoptSet {T : TAP} {i : Fin T.n} :
    i ∈ beforeRcoptSet T ↔ (T.tasks i).arrival < rcopt T := by
  classical unfold beforeRcoptSet; simp

theorem mem_standbyAt {T : TAP} {t : ℝ} {i : Fin T.n} :
    i ∈ standbyAt T t ↔
      (T.tasks i).arrival ≤ t ∧ t ≤ (algHSchedule T).start i ∧
        ¬ ((algHSchedule T).machine i = .slow ∧ (algHSchedule T).start i = t) := by
  classical unfold standbyAt; simp

theorem mem_standbyBefore {T : TAP} {t : ℝ} {i : Fin T.n} :
    i ∈ standbyBefore T t ↔ (T.tasks i).arrival < t ∧ t ≤ (algHSchedule T).start i := by
  classical unfold standbyBefore; simp

theorem mem_standbyBefore_iff_eventually {T : TAP} {t : ℝ} {i : Fin T.n} :
    i ∈ standbyBefore T t ↔ ∃ u < t, ∀ r, u < r → r < t → i ∈ standbyAt T r := by
  rw [mem_standbyBefore]
  constructor
  · rintro ⟨harr, hst⟩
    refine ⟨(T.tasks i).arrival, harr, fun r hr1 hr2 ↦ mem_standbyAt.mpr ⟨hr1.le, ?_, ?_⟩⟩
    · exact le_trans hr2.le hst
    · rintro ⟨_, hEq⟩; linarith
  · rintro ⟨u, hut, hu⟩
    have hmid := mem_standbyAt.mp (hu ((u + t) / 2) (by linarith) (by linarith))
    refine ⟨by linarith, ?_⟩
    by_contra hlt
    push Not at hlt
    have hltm : max u ((algHSchedule T).start i) < t := max_lt hut hlt
    have hr := mem_standbyAt.mp (hu ((max u ((algHSchedule T).start i) + t) / 2)
      (by linarith [le_max_left u ((algHSchedule T).start i)]) (by linarith))
    linarith [le_max_right u ((algHSchedule T).start i), hr.2.1]

theorem mem_betaAt {T : TAP} {t : ℝ} {i : Fin T.n} :
    i ∈ betaAt T t ↔ i ∈ standbyAt T t ∧ i ∈ fakeBigSet T := by
  classical unfold betaAt; simp

theorem mem_fbigPrime {T : TAP} {tStar : ℝ} {i : Fin T.n} :
    i ∈ fbigPrime T tStar ↔ i ∈ fakeBigSet T ∧ tStar ≤ (T.tasks i).arrival := by
  classical unfold fbigPrime; simp

theorem fbigPrime_subset_fakeBigSet (T : TAP) (tStar : ℝ) :
    fbigPrime T tStar ⊆ fakeBigSet T := fun _ hi ↦ (mem_fbigPrime.mp hi).1

theorem actualSet_subset_optFastSet (T : TAP) : actualSet T ⊆ optFastSet T := fun _ hi ↦
  mem_optFastSet.mpr (mem_actualSet.mp hi).2

theorem disjoint_actualSet_fakeSet (T : TAP) : Disjoint (actualSet T) (fakeSet T) := by
  rw [Finset.disjoint_left]
  intro i ha hf
  have h1 := (mem_actualSet.mp ha).2
  have h2 := (mem_fakeSet.mp hf).2
  rw [h1] at h2
  exact Machine.noConfusion h2

theorem fakeBigSet_subset_fakeSet (T : TAP) : fakeBigSet T ⊆ fakeSet T := fun _ hi ↦
  (mem_fakeBigSet.mp hi).1

theorem fakeSmallSet_subset_fakeSet (T : TAP) : fakeSmallSet T ⊆ fakeSet T := fun _ hi ↦
  (mem_fakeSmallSet.mp hi).1

theorem alphaSet_subset_actualSet (T : TAP) : alphaSet T ⊆ actualSet T := by
  classical
  unfold alphaSet
  split_ifs
  · exact Finset.inter_subset_right
  · exact Finset.empty_subset _

theorem betaSet_subset_fakeBigSet (T : TAP) : betaSet T ⊆ fakeBigSet T := by
  classical
  unfold betaSet
  split_ifs
  · exact Finset.inter_subset_right
  · exact Finset.empty_subset _

theorem disjoint_alphaSet_betaSet (T : TAP) : Disjoint (alphaSet T) (betaSet T) :=
  (disjoint_actualSet_fakeSet T).mono (alphaSet_subset_actualSet T)
    (Finset.Subset.trans (betaSet_subset_fakeBigSet T) (fakeBigSet_subset_fakeSet T))

theorem fastTask_mem_actual_or_fake {T : TAP} {i : Fin T.n}
    (hf : (algHSchedule T).machine i = .fast) : i ∈ actualSet T ∨ i ∈ fakeSet T := by
  cases ho : optMachine T i with
  | fast => exact Or.inl (mem_actualSet.mpr ⟨hf, ho⟩)
  | slow => exact Or.inr (mem_fakeSet.mpr ⟨hf, ho⟩)

theorem fake_mem_big_or_small {T : TAP} {i : Fin T.n} (hf : i ∈ fakeSet T) :
    i ∈ fakeBigSet T ∨ i ∈ fakeSmallSet T := by
  by_cases h : optMakespan T / Real.goldenRatio < (T.tasks i).largeness
  · exact Or.inl (mem_fakeBigSet.mpr ⟨hf, h⟩)
  · exact Or.inr (mem_fakeSmallSet.mpr ⟨hf, not_lt.mp h⟩)

/-! ### Lemmas 2, 3, 4, 5, and 6 -/

/-- **Lemma 2** (`lem:AFstartfast`, `main.tex:265-268`): Every task `τ_i ∈ A ∪ F` is assigned to
the fast machine by `OPT(t_i)`. -/
theorem actual_or_fake_opt_fast_at_arrival (T : TAP) {i : Fin T.n}
    (hi : i ∈ actualSet T ∨ i ∈ fakeSet T) :
    optMachineAt T (T.tasks i).arrival i = .fast := by
  rcases hi with ha | hf
  · exact optMachineAt_fast_of_optMachine_fast T _ (mem_actualSet.mp ha).2
  · have hmf : (algHSchedule T).machine i = .fast := (mem_fakeSet.mp hf).1
    have hfail := algH_fast_slowCheck_failed T hmf le_rfl ((algHSchedule T).arrival_le_start i)
    rw [optMachineAt_fast_iff]
    have hφ : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
    have hnn : 0 ≤ optMakespanAt T (T.tasks i).arrival := optMakespanAt_nonneg T _
    rw [Task.largeness_eq]
    nlinarith

private lemma fake_fast_lt_slow_div_phi {T : TAP} {i : Fin T.n} (hi : i ∈ fakeSet T) :
    (T.tasks i).fast < (T.tasks i).slow / Real.goldenRatio := by
  have hmf : (algHSchedule T).machine i = .fast := (mem_fakeSet.mp hi).1
  have hfail := algH_fast_slowCheck_failed T hmf le_rfl ((algHSchedule T).arrival_le_start i)
  have hopt_fast : optMachineAt T (T.tasks i).arrival i = .fast :=
    actual_or_fake_opt_fast_at_arrival T (Or.inr hi)
  have hmem : i ∈ optFastSetAt T (T.tasks i).arrival := mem_optFastSetAt.mpr ⟨le_rfl, hopt_fast⟩
  have hopt_le := optFastMakespanAt_le_optMakespanAt T (T.tasks i).arrival
  rw [optFastMakespanAt_eq] at hopt_le
  have hle : (T.tasks i).arrival + (T.tasks i).fast ≤ optMakespanAt T (T.tasks i).arrival :=
    le_trans (arrival_add_fast_le_fastMakespan hmem) hopt_le
  have hφ : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ0 : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have harr : 0 ≤ (T.tasks i).arrival := (T.tasks i).arrival_nonneg
  rw [lt_div_iff₀ hφ0]
  nlinarith

/-- **Lemma 3** (`lem:setprops`, `main.tex:284-295`): Largeness ordering and fast-runtime bounds
for tasks `τ_a ∈ A`, `τ_b ∈ F_big`, and `τ_m ∈ F_small`. -/
theorem set_properties (T : TAP) {a b m : Fin T.n}
    (ha : a ∈ actualSet T) (hb : b ∈ fakeBigSet T) (hm : m ∈ fakeSmallSet T) :
    (T.tasks m).largeness ≤ optMakespan T / Real.goldenRatio ∧
      optMakespan T / Real.goldenRatio < (T.tasks b).largeness ∧
      (T.tasks b).largeness ≤ optMakespan T ∧
      optMakespan T < (T.tasks a).largeness ∧
      (T.tasks b).fast ≤ optMakespan T / Real.goldenRatio ∧
      (T.tasks m).fast ≤ optMakespan T / Real.goldenRatio ^ 2 := by
  have hφ0 : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hm1 : (T.tasks m).largeness ≤ optMakespan T / Real.goldenRatio := (mem_fakeSmallSet.mp hm).2
  have hb1 : optMakespan T / Real.goldenRatio < (T.tasks b).largeness := (mem_fakeBigSet.mp hb).2
  have hb2 : (T.tasks b).largeness ≤ optMakespan T :=
    optMachine_slow_iff.mp (mem_fakeSet.mp (fakeBigSet_subset_fakeSet T hb)).2
  have ha1 : optMakespan T < (T.tasks a).largeness :=
    optMachine_fast_iff.mp (mem_actualSet.mp ha).2
  have hfb : (T.tasks b).fast ≤ optMakespan T / Real.goldenRatio := by
    have h1 := fake_fast_lt_slow_div_phi (fakeBigSet_subset_fakeSet T hb)
    have h2 : (T.tasks b).slow ≤ optMakespan T := by
      rw [Task.largeness_eq] at hb2; linarith [(T.tasks b).arrival_nonneg]
    exact le_trans h1.le (div_le_div_of_nonneg_right h2 hφ0.le)
  have hfm : (T.tasks m).fast ≤ optMakespan T / Real.goldenRatio ^ 2 := by
    have h1 := fake_fast_lt_slow_div_phi (fakeSmallSet_subset_fakeSet T hm)
    have h2 : (T.tasks m).slow ≤ optMakespan T / Real.goldenRatio := by
      rw [Task.largeness_eq] at hm1; linarith [(T.tasks m).arrival_nonneg]
    have h3 : (T.tasks m).slow / Real.goldenRatio ≤
        (optMakespan T / Real.goldenRatio) / Real.goldenRatio :=
      div_le_div_of_nonneg_right h2 hφ0.le
    rw [div_div, ← sq] at h3
    exact le_trans h1.le h3
  exact ⟨hm1, hb1, hb2, ha1, hfb, hfm⟩

/-- Standalone fast-runtime bound for a task in `F_small`: `f_m ≤ C^∞ / φ^2` (Lemma 3, item 3). -/
theorem fakeSmall_fast_le (T : TAP) {m : Fin T.n} (hm : m ∈ fakeSmallSet T) :
    (T.tasks m).fast ≤ optMakespan T / Real.goldenRatio ^ 2 := by
  have hφ0 : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hm1 : (T.tasks m).largeness ≤ optMakespan T / Real.goldenRatio := (mem_fakeSmallSet.mp hm).2
  have h1 := fake_fast_lt_slow_div_phi (fakeSmallSet_subset_fakeSet T hm)
  have h2 : (T.tasks m).slow ≤ optMakespan T / Real.goldenRatio := by
    rw [Task.largeness_eq] at hm1; linarith [(T.tasks m).arrival_nonneg]
  have h3 : (T.tasks m).slow / Real.goldenRatio ≤
      (optMakespan T / Real.goldenRatio) / Real.goldenRatio :=
    div_le_div_of_nonneg_right h2 hφ0.le
  rw [div_div, ← sq] at h3
  exact le_trans h1.le h3

/-- **Lemma 4** (`lem:nolatearrive`, `main.tex:324-327`): Every fake task `τ_i ∈ F` arrives
strictly before `R(C^∞ / φ)`. -/
theorem fake_arrival_lt_rcopt (T : TAP) {i : Fin T.n} (hi : i ∈ fakeSet T) :
    (T.tasks i).arrival < rcopt T := by
  have hT : T.Nonempty := TAP.nonempty_iff.mpr (Fin.pos i)
  have hmf : (algHSchedule T).machine i = .fast := (mem_fakeSet.mp hi).1
  have hfail := algH_fast_slowCheck_failed T hmf le_rfl ((algHSchedule T).arrival_le_start i)
  have hle_opt : (T.tasks i).largeness ≤ optMakespan T :=
    optMachine_slow_iff.mp (mem_fakeSet.mp hi).2
  have hP_le : optMakespan T / Real.goldenRatio ≤ optMakespan T :=
    div_le_self (optMakespan_nonneg T) Real.one_lt_goldenRatio.le
  have hrc : optMakespan T / Real.goldenRatio ≤ optMakespanAt T (rcopt T) :=
    optMakespanAt_knowTime_ge hT hP_le
  have hφ0 : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hlt : optMakespanAt T (T.tasks i).arrival < optMakespanAt T (rcopt T) := by
    rw [Task.largeness_eq] at hle_opt
    have hmul : optMakespan T ≤ Real.goldenRatio * optMakespanAt T (rcopt T) := by
      rwa [div_le_iff₀' hφ0] at hrc
    nlinarith
  by_contra hge
  have hmono := optMakespanAt_mono T (not_lt.mp hge)
  linarith

theorem betaAt_subset_betaAt {T : TAP} {t₁ t₂ : ℝ} (hrc : rcopt T ≤ t₁) (hle : t₁ ≤ t₂) :
    betaAt T t₂ ⊆ betaAt T t₁ := by
  intro i hi
  rcases mem_betaAt.mp hi with ⟨hs, hb⟩
  have h1 := mem_standbyAt.mp hs
  have harr : (T.tasks i).arrival < rcopt T :=
    fake_arrival_lt_rcopt T (fakeBigSet_subset_fakeSet T hb)
  have hmf : (algHSchedule T).machine i = .fast :=
    (mem_fakeSet.mp (fakeBigSet_subset_fakeSet T hb)).1
  refine mem_betaAt.mpr ⟨mem_standbyAt.mpr ⟨by linarith, le_trans hle h1.2.1, ?_⟩, hb⟩
  rintro ⟨hslow, _⟩; rw [hmf] at hslow; exact Machine.noConfusion hslow

theorem betaAt_subset_betaSet {T : TAP} {t : ℝ} (hrc : rcopt T ≤ t) :
    betaAt T t ⊆ betaSet T := by
  classical
  intro i hi
  rcases mem_betaAt.mp hi with ⟨hs, hb⟩
  have h1 := mem_standbyAt.mp hs
  have harr : (T.tasks i).arrival < rcopt T :=
    fake_arrival_lt_rcopt T (fakeBigSet_subset_fakeSet T hb)
  have hne : (beforeRcoptSet T).Nonempty := ⟨i, mem_beforeRcoptSet.mpr harr⟩
  unfold betaSet
  simp only [hne, ↓reduceDIte, Finset.mem_inter]
  refine ⟨mem_standbyAt.mpr ⟨?_, ?_, ?_⟩, hb⟩
  · exact Finset.le_max' ((beforeRcoptSet T).image fun j ↦ (T.tasks j).arrival) _
      (Finset.mem_image_of_mem _ (mem_beforeRcoptSet.mpr harr))
  · have htl_lt : ((beforeRcoptSet T).image fun j ↦ (T.tasks j).arrival).max' (hne.image _) <
        rcopt T := by
      have hmem := Finset.max'_mem _ (hne.image fun j ↦ (T.tasks j).arrival)
      rcases Finset.mem_image.mp hmem with ⟨k, hk, hkeq⟩
      rw [← hkeq]
      exact mem_beforeRcoptSet.mp hk
    linarith
  · rintro ⟨hslow, _⟩
    have hmf : (algHSchedule T).machine i = .fast :=
      (mem_fakeSet.mp (fakeBigSet_subset_fakeSet T hb)).1
    rw [hmf] at hslow; exact Machine.noConfusion hslow

private lemma mem_alphaSet_of_early_standby {T : TAP} {t : ℝ} {i : Fin T.n}
    (ha : i ∈ actualSet T) (harr : (T.tasks i).arrival < rcopt T)
    (hrc : rcopt T ≤ t) (hst : t ≤ (algHSchedule T).start i) :
    i ∈ alphaSet T := by
  classical
  have hne : (beforeRcoptSet T).Nonempty := ⟨i, mem_beforeRcoptSet.mpr harr⟩
  unfold alphaSet
  simp only [hne, ↓reduceDIte, Finset.mem_inter]
  refine ⟨mem_standbyAt.mpr ⟨?_, ?_, ?_⟩, ha⟩
  · exact Finset.le_max' ((beforeRcoptSet T).image fun j ↦ (T.tasks j).arrival) _
      (Finset.mem_image_of_mem _ (mem_beforeRcoptSet.mpr harr))
  · have htl_lt : ((beforeRcoptSet T).image fun j ↦ (T.tasks j).arrival).max' (hne.image _) <
        rcopt T := by
      have hmem := Finset.max'_mem _ (hne.image fun j ↦ (T.tasks j).arrival)
      rcases Finset.mem_image.mp hmem with ⟨k, hk, hkeq⟩
      rw [← hkeq]; exact mem_beforeRcoptSet.mp hk
    linarith
  · rintro ⟨hslow, _⟩
    have hmf : (algHSchedule T).machine i = .fast := (mem_actualSet.mp ha).1
    rw [hmf] at hslow; exact Machine.noConfusion hslow

private lemma alphaSet_arrival_lt_rcopt {T : TAP} {i : Fin T.n} (hi : i ∈ alphaSet T) :
    (T.tasks i).arrival < rcopt T := by
  classical
  unfold alphaSet at hi
  split_ifs at hi with hne
  · have hs := mem_standbyAt.mp (Finset.mem_inter.mp hi).1
    have hmem := Finset.max'_mem _ (hne.image fun j ↦ (T.tasks j).arrival)
    rcases Finset.mem_image.mp hmem with ⟨k, hk, hkeq⟩
    linarith [mem_beforeRcoptSet.mp hk]
  · exact (Finset.notMem_empty _ hi).elim

/-- **Lemma 5** (`lem:boundalphabeta`, `main.tex:363-366`): For any nonempty TAP `T`,
`Σ_α + Σ_β < C^∞ / φ`. -/
theorem fastLoad_alpha_add_beta_lt (T : TAP) (hT : T.Nonempty) :
    T.fastLoad (alphaSet T) + T.fastLoad (betaSet T) < optMakespan T / Real.goldenRatio := by
  classical
  have hP_pos : 0 < optMakespan T / Real.goldenRatio :=
    div_pos (optMakespan_pos hT) Real.goldenRatio_pos
  by_cases hne : (beforeRcoptSet T).Nonempty
  · set tl := ((beforeRcoptSet T).image fun j ↦ (T.tasks j).arrival).max' (hne.image _)
    have htl_lt : tl < rcopt T := by
      have hmem := Finset.max'_mem _ (hne.image fun j ↦ (T.tasks j).arrival)
      rcases Finset.mem_image.mp hmem with ⟨k, hk, hkeq⟩
      dsimp only [tl]; rw [← hkeq]; exact mem_beforeRcoptSet.mp hk
    have hopt_lt : optMakespanAt T tl < optMakespan T / Real.goldenRatio :=
      optMakespanAt_lt_of_lt_knowTime hP_pos htl_lt
    have hsub : alphaSet T ∪ betaSet T ⊆ optFastSetAt T tl := by
      intro i hi
      rcases Finset.mem_union.mp hi with ha | hb
      · unfold alphaSet at ha; simp only [hne, ↓reduceDIte, Finset.mem_inter] at ha
        exact mem_optFastSetAt.mpr ⟨(mem_standbyAt.mp ha.1).1,
          optMachineAt_fast_of_optMachine_fast T tl (mem_actualSet.mp ha.2).2⟩
      · unfold betaSet at hb; simp only [hne, ↓reduceDIte, Finset.mem_inter] at hb
        refine mem_optFastSetAt.mpr ⟨(mem_standbyAt.mp hb.1).1, optMachineAt_fast_iff.mpr ?_⟩
        exact lt_trans hopt_lt (mem_fakeBigSet.mp hb.2).2
    have hsum : T.fastLoad (alphaSet T) + T.fastLoad (betaSet T) =
        T.fastLoad (alphaSet T ∪ betaSet T) :=
      (T.fastLoad_union_disjoint (disjoint_alphaSet_betaSet T)).symm
    rw [hsum]
    exact lt_of_le_of_lt (le_trans (fastLoad_le_optFastMakespanAt hsub)
      (optFastMakespanAt_le_optMakespanAt T tl)) hopt_lt
  · unfold alphaSet betaSet
    simp only [hne, ↓reduceDIte, TAP.fastLoad_empty, add_zero]
    exact hP_pos

theorem alphaBetaGap_pos (T : TAP) (hT : T.Nonempty) : 0 < alphaBetaGap T := by
  unfold alphaBetaGap
  linarith [fastLoad_alpha_add_beta_lt T hT]

/-- **Lemma 6** (`lem:early_eligible`, `main.tex:385-388`): Every task `τ_a ∈ A` that either lies
in `α` or arrives at `t_a ≥ R(C^∞ / φ)` with `β^{t_a} ≠ ∅` is eligible for all
`t ≥ max(t_a, Σ_α, ε + Σ_β - Σ_{β^{t_a}})`. -/
theorem early_eligible (T : TAP) {a : Fin T.n} (ha : a ∈ actualSet T)
    (hcond : a ∈ alphaSet T ∨
      (rcopt T ≤ (T.tasks a).arrival ∧ (betaAt T (T.tasks a).arrival).Nonempty))
    {t : ℝ}
    (ht : max (T.tasks a).arrival
      (max (T.fastLoad (alphaSet T))
        (alphaBetaGap T + T.fastLoad (betaSet T) -
          T.fastLoad (betaAt T (T.tasks a).arrival))) ≤ t) :
    isEligible (T.tasks a) t := by
  classical
  have hφ0 : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hta_le : (T.tasks a).arrival ≤ t := le_trans (le_max_left _ _) ht
  have hα_le : T.fastLoad (alphaSet T) ≤ t :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have hε_le : alphaBetaGap T + T.fastLoad (betaSet T) -
      T.fastLoad (betaAt T (T.tasks a).arrival) ≤ t :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  rcases hcond with hα | ⟨hrc, hβne⟩
  · rw [isEligible_iff]
    have hfa : (T.tasks a).fast ≤ T.fastLoad (alphaSet T) := T.fast_le_fastLoad hα
    exact le_trans (div_le_self (T.tasks a).fast_pos.le hφ1.le) (le_trans hfa hα_le)
  · by_cases helig0 : (T.tasks a).fast / Real.goldenRatio ≤ (T.tasks a).arrival
    · exact isEligible_iff.mpr (le_trans helig0 hta_le)
    · push Not at helig0
      set ta := (T.tasks a).arrival
      have hβ_opt : ∀ j ∈ betaAt T ta, optMachineAt T ta j = .fast := by
        intro j hj
        rcases mem_betaAt.mp hj with ⟨hjs, hjb⟩
        have hj1 := mem_standbyAt.mp hjs
        have hjf : (algHSchedule T).machine j = .fast :=
          (mem_fakeSet.mp (fakeBigSet_subset_fakeSet T hjb)).1
        have hfail := algH_fast_slowCheck_failed T hjf hj1.1 hj1.2.1
        have ha_mem : a ∈ optFastSetAt T ta :=
          mem_optFastSetAt.mpr ⟨le_rfl, optMachineAt_fast_of_optMachine_fast T ta
            (mem_actualSet.mp ha).2⟩
        have hopt_le := optFastMakespanAt_le_optMakespanAt T ta
        rw [optFastMakespanAt_eq] at hopt_le
        have hfa_le : ta + (T.tasks a).fast ≤ optMakespanAt T ta :=
          le_trans (arrival_add_fast_le_fastMakespan ha_mem) hopt_le
        have hfa_lt_sj : Real.goldenRatio * (T.tasks a).fast < (T.tasks j).slow := by
          have hta0 : 0 ≤ ta := (T.tasks a).arrival_nonneg
          nlinarith
        have hta_lt : ta < (T.tasks j).largeness / Real.goldenRatio ^ 2 := by
          have h1 : ta * Real.goldenRatio < (T.tasks a).fast := (lt_div_iff₀ hφ0).mp helig0
          have h2 : ta * Real.goldenRatio ^ 2 < (T.tasks j).slow := by
            have : ta * Real.goldenRatio ^ 2 = Real.goldenRatio * (ta * Real.goldenRatio) := by ring
            rw [this]; nlinarith
          rw [lt_div_iff₀ (pow_pos hφ0 2), Task.largeness_eq]
          linarith [(T.tasks j).arrival_nonneg]
        by_contra hnotf
        have hslow : optMachineAt T ta j = .slow := by
          cases ho : optMachineAt T ta j with
          | slow => rfl
          | fast => exact (hnotf ho).elim
        have hle_c : (T.tasks j).largeness ≤ optMakespanAt T ta := optMachineAt_slow_iff.mp hslow
        have hinv := one_add_inv_goldenRatio_sq_lt
        have hmul : (T.tasks j).slow + ta < Real.goldenRatio * (T.tasks j).largeness := by
          have hsq : (T.tasks j).largeness / Real.goldenRatio ^ 2 =
              (Real.goldenRatio ^ 2)⁻¹ * (T.tasks j).largeness := by rw [div_eq_inv_mul]
          rw [hsq] at hta_lt
          have hLpos : 0 < (T.tasks j).largeness := (T.tasks j).largeness_pos
          have hs_le : (T.tasks j).slow ≤ (T.tasks j).largeness := by
            rw [Task.largeness_eq]; linarith [(T.tasks j).arrival_nonneg]
          nlinarith
        nlinarith
      have hsub : alphaSet T ∪ betaAt T ta ∪ {a} ⊆ optFastSetAt T ta := by
        intro j hj
        rcases Finset.mem_union.mp hj with hj12 | hja
        · rcases Finset.mem_union.mp hj12 with hjα | hjβ
          · exact mem_optFastSetAt.mpr
              ⟨le_trans (alphaSet_arrival_lt_rcopt hjα).le hrc,
                optMachineAt_fast_of_optMachine_fast T ta
                  (mem_actualSet.mp (alphaSet_subset_actualSet T hjα)).2⟩
          · exact mem_optFastSetAt.mpr
              ⟨(mem_standbyAt.mp (mem_betaAt.mp hjβ).1).1, hβ_opt j hjβ⟩
        · rw [Finset.mem_singleton.mp hja]
          exact mem_optFastSetAt.mpr ⟨le_rfl,
            optMachineAt_fast_of_optMachine_fast T ta (mem_actualSet.mp ha).2⟩
      have hd1 : Disjoint (alphaSet T) (betaAt T ta) :=
        (disjoint_alphaSet_betaSet T).mono_right (betaAt_subset_betaSet hrc)
      have hd2 : Disjoint (alphaSet T ∪ betaAt T ta) {a} := by
        rw [Finset.disjoint_singleton_right]
        intro hmem
        rcases Finset.mem_union.mp hmem with hα | hβ
        · linarith [alphaSet_arrival_lt_rcopt hα]
        · exact Finset.disjoint_left.mp (disjoint_actualSet_fakeSet T) ha
            (fakeBigSet_subset_fakeSet T (mem_betaAt.mp hβ).2)
      have hload_le : T.fastLoad (alphaSet T) + T.fastLoad (betaAt T ta) + (T.tasks a).fast ≤
          optMakespanAt T ta := by
        have h1 : T.fastLoad (alphaSet T ∪ betaAt T ta ∪ {a}) =
            T.fastLoad (alphaSet T) + T.fastLoad (betaAt T ta) + (T.tasks a).fast := by
          rw [T.fastLoad_union_disjoint hd2, T.fastLoad_union_disjoint hd1, TAP.fastLoad_singleton]
        rw [← h1]
        exact le_trans (fastLoad_le_optFastMakespanAt hsub) (optFastMakespanAt_le_optMakespanAt T _)
      obtain ⟨i₀, hi₀⟩ := hβne
      rcases mem_betaAt.mp hi₀ with ⟨hi₀s, hi₀b⟩
      have hi₀f : (algHSchedule T).machine i₀ = .fast :=
        (mem_fakeSet.mp (fakeBigSet_subset_fakeSet T hi₀b)).1
      have hfail := algH_fast_slowCheck_failed T hi₀f
        (mem_standbyAt.mp hi₀s).1 (mem_standbyAt.mp hi₀s).2.1
      have hsi₀ : (T.tasks i₀).slow ≤ optMakespan T := by
        have := optMachine_slow_iff.mp (mem_fakeSet.mp (fakeBigSet_subset_fakeSet T hi₀b)).2
        rw [Task.largeness_eq] at this; linarith [(T.tasks i₀).arrival_nonneg]
      have hstrict : Real.goldenRatio *
          (T.fastLoad (alphaSet T) + T.fastLoad (betaAt T ta) + (T.tasks a).fast) <
          optMakespan T + (T.tasks a).fast / Real.goldenRatio := by
        nlinarith
      have hα_eq : T.fastLoad (alphaSet T) =
          optMakespan T / Real.goldenRatio - alphaBetaGap T - T.fastLoad (betaSet T) := by
        unfold alphaBetaGap; ring
      rw [hα_eq] at hstrict
      have hφ_inv : Real.goldenRatio - Real.goldenRatio⁻¹ = 1 := by
        linarith [goldenRatio_eq_one_add_inv]
      have hfa_lt : (T.tasks a).fast <
          Real.goldenRatio * (alphaBetaGap T + T.fastLoad (betaSet T) -
            T.fastLoad (betaAt T ta)) := by
        have h1 : Real.goldenRatio * (optMakespan T / Real.goldenRatio) = optMakespan T :=
          mul_div_cancel₀ _ hφ0.ne'
        have h2 : (T.tasks a).fast / Real.goldenRatio = Real.goldenRatio⁻¹ * (T.tasks a).fast := by
          rw [div_eq_inv_mul]
        rw [h2] at hstrict
        have h3 : Real.goldenRatio * (optMakespan T / Real.goldenRatio - alphaBetaGap T -
            T.fastLoad (betaSet T) + T.fastLoad (betaAt T ta) + (T.tasks a).fast) =
            optMakespan T - Real.goldenRatio * (alphaBetaGap T + T.fastLoad (betaSet T) -
              T.fastLoad (betaAt T ta)) + Real.goldenRatio * (T.tasks a).fast := by
          linarith
        have h4 : (Real.goldenRatio - Real.goldenRatio⁻¹) * (T.tasks a).fast =
            (T.tasks a).fast := by
          rw [hφ_inv, one_mul]
        linarith
      rw [isEligible_iff]
      exact le_trans ((div_lt_iff₀' hφ0).mpr hfa_lt).le hε_le

/-! ### Lemmas 7, 8, and 9 -/

/-- **Lemma 7** (`lem:weirdgood`, `main.tex:430-442`): If `t` is the last free time before `H_f`
and satisfies (1) `t ≥ R(C^∞ / φ)`, (2) `F_small ∩ S_{t⁻} = ∅`, (3) `A ∩ S_{t⁻} ≠ ∅`, and
(4) every task in `A ∩ S_{t⁻}` is eligible at `t⁻`, then `H_f ≤ φ * C^∞`. -/
theorem fastMakespan_le_of_last_free_eligible (T : TAP) {t : ℝ}
    (hfree : (algHSchedule T).fastFree t) (htH : t < (algHSchedule T).fastMakespan)
    (hlast : ∀ r < (algHSchedule T).fastMakespan, (algHSchedule T).fastFree r → r ≤ t)
    (hrc : rcopt T ≤ t)
    (hfsmall : Disjoint (fakeSmallSet T) (standbyBefore T t))
    (hAne : (actualSet T ∩ standbyBefore T t).Nonempty)
    (helig : ∀ a ∈ actualSet T ∩ standbyBefore T t, isEligibleBefore (T.tasks a) t) :
    (algHSchedule T).fastMakespan ≤ Real.goldenRatio * optMakespan T := by
  classical
  obtain ⟨a₀, ha₀⟩ := hAne
  have hT : T.Nonempty := TAP.nonempty_iff.mpr (Fin.pos a₀)
  obtain ⟨t_max, htmax_free, htmax_H, htmax_last, ⟨u, hu0, hut, hgap⟩, _, hbound⟩ :=
    exists_last_fastFree (algHSchedule T) ⟨t, htH, hfree⟩
  have hteq : t_max = t := le_antisymm (hlast t_max htmax_H htmax_free) (htmax_last t htH hfree)
  subst hteq
  have hSb_ne : (standbyBefore T t_max).Nonempty := ⟨a₀, (Finset.mem_inter.mp ha₀).2⟩
  obtain ⟨w, hwS, hwmax⟩ :=
    Finset.exists_max_image (standbyBefore T t_max) (fun i ↦ (T.tasks i).largeness) hSb_ne
  let Lset : Finset ℝ :=
    {u} ∪
      ((Finset.univ.filter fun k : Fin T.n ↦ (T.tasks k).arrival < t_max).image
        fun k ↦ (T.tasks k).arrival) ∪
      ((Finset.univ.filter fun k : Fin T.n ↦ (algHSchedule T).start k < t_max).image
        fun k ↦ (algHSchedule T).start k)
  have hLne : Lset.Nonempty :=
    ⟨u, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self u))⟩
  set L := Lset.max' hLne
  have huL : u ≤ L :=
    Finset.le_max' Lset u
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self u)))
  have hLt : L < t_max := by
    dsimp only [L]
    have hmem := Finset.max'_mem Lset hLne
    rcases Finset.mem_union.mp hmem with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rw [Finset.mem_singleton.mp h1]; exact hut
      · rcases Finset.mem_image.mp h2 with ⟨k, hk, hkeq⟩
        rw [← hkeq]; exact (Finset.mem_filter.mp hk).2
    · rcases Finset.mem_image.mp h3 with ⟨k, hk, hkeq⟩
      rw [← hkeq]; exact (Finset.mem_filter.mp hk).2
  have ht_le_fw : t_max ≤ (T.tasks w).fast / Real.goldenRatio := by
    by_contra hlt
    push Not at hlt
    set r := (max L ((T.tasks w).fast / Real.goldenRatio) + t_max) / 2
    have hm_lt : max L ((T.tasks w).fast / Real.goldenRatio) < t_max := max_lt hLt hlt
    have hLr : L < r := by
      dsimp only [r]; linarith [le_max_left L ((T.tasks w).fast / Real.goldenRatio)]
    have hrt : r < t_max := by dsimp only [r]; linarith
    have hfw_lt_r : (T.tasks w).fast / Real.goldenRatio < r := by
      dsimp only [r]; linarith [le_max_right L ((T.tasks w).fast / Real.goldenRatio)]
    have hnb : ∀ i, (algHSchedule T).machine i = .fast →
        ¬ ((algHSchedule T).start i ≤ r ∧ r < (algHSchedule T).start i + (T.tasks i).fast) := by
      intro i hmi ⟨h1, h2⟩
      exact hgap r (lt_of_le_of_lt huL hLr) hrt
        ((algHSchedule T).fastBusy_iff.mpr ⟨i, hmi, h1, h2.le⟩)
    have hiff_S : ∀ k : Fin T.n,
        ((T.tasks k).arrival ≤ r ∧ r < (algHSchedule T).start k) ↔ k ∈ standbyBefore T t_max := by
      intro k; rw [mem_standbyBefore]
      constructor
      · rintro ⟨hk1, hk2⟩
        refine ⟨lt_of_le_of_lt hk1 hrt, ?_⟩
        by_contra hkst
        have hkL : (algHSchedule T).start k ≤ L :=
          Finset.le_max' Lset _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hkst⟩)))
        linarith
      · rintro ⟨hk1, hk2⟩
        have hkL : (T.tasks k).arrival ≤ L :=
          Finset.le_max' Lset _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩))))
        exact ⟨le_trans hkL hLr.le, lt_of_lt_of_le hrt hk2⟩
    have hw_r := (hiff_S w).mpr hwS
    have hinel := algH_idle_ineligible T (by linarith) hnb hw_r.1 hw_r.2
      (fun k hk1 hk2 ↦ hwmax k ((hiff_S k).mp ⟨hk1, hk2⟩))
    linarith
  have hw_not_A : w ∉ actualSet T := by
    intro hwA
    have hel := isEligibleBefore_iff.mp (helig w (Finset.mem_inter.mpr ⟨hwA, hwS⟩))
    linarith
  have hw_opt : w ∈ optFastSet T := by
    rw [mem_optFastSet, optMachine_fast_iff]
    have ha₀_opt := optMachine_fast_iff.mp (mem_actualSet.mp (Finset.mem_inter.mp ha₀).1).2
    exact lt_of_lt_of_le ha₀_opt (hwmax a₀ (Finset.mem_inter.mp ha₀).2)
  have hloadA : (T.tasks w).fast + T.fastLoad (actualSet T) ≤ optMakespan T := by
    have hsub : insert w (actualSet T) ⊆ optFastSet T :=
      Finset.insert_subset_iff.mpr ⟨hw_opt, actualSet_subset_optFastSet T⟩
    have h1 := le_trans (fastLoad_le_optFastMakespan hsub) (optFastMakespan_le_optMakespan T)
    rw [TAP.fastLoad_eq_sum, Finset.sum_insert hw_not_A, ← TAP.fastLoad_eq_sum] at h1
    exact h1
  let X := (algHSchedule T).fastTasks.filter fun i ↦ t_max ≤ (algHSchedule T).start i
  have hX_sub : X ⊆ actualSet T ∪ betaSet T := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hFT, hist⟩
    have hmi : (algHSchedule T).machine i = .fast := (algHSchedule T).mem_fastTasks.mp hFT
    rcases fastTask_mem_actual_or_fake hmi with hA | hF
    · exact Finset.mem_union_left _ hA
    · refine Finset.mem_union_right _ (betaAt_subset_betaSet hrc ?_)
      have harr : (T.tasks i).arrival < rcopt T := fake_arrival_lt_rcopt T hF
      have hiSb : i ∈ standbyBefore T t_max := mem_standbyBefore.mpr ⟨lt_of_lt_of_le harr hrc, hist⟩
      have hnotS : i ∉ fakeSmallSet T := Finset.disjoint_right.mp hfsmall hiSb
      have hiBig : i ∈ fakeBigSet T := (fake_mem_big_or_small hF).resolve_right hnotS
      refine mem_betaAt.mpr ⟨mem_standbyAt.mpr ⟨by linarith, hist, ?_⟩, hiBig⟩
      rintro ⟨hs, _⟩; rw [hmi] at hs; exact Machine.noConfusion hs
  have hloadX : T.fastLoad X ≤ T.fastLoad (actualSet T) + T.fastLoad (betaSet T) :=
    le_trans (T.fastLoad_mono hX_sub) (T.fastLoad_union_le _ _)
  have hβ_lt : T.fastLoad (betaSet T) < optMakespan T / Real.goldenRatio := by
    linarith [fastLoad_alpha_add_beta_lt T hT, T.fastLoad_nonneg (alphaSet T)]
  have hφ_eq : (1 + Real.goldenRatio⁻¹) * optMakespan T = Real.goldenRatio * optMakespan T := by
    rw [← goldenRatio_eq_one_add_inv]
  have hfw_sub : (T.tasks w).fast / Real.goldenRatio ≤ (T.tasks w).fast :=
    div_le_self (T.tasks w).fast_pos.le Real.one_lt_goldenRatio.le
  have hdiv_eq : optMakespan T / Real.goldenRatio = Real.goldenRatio⁻¹ * optMakespan T := by
    rw [div_eq_inv_mul]
  linarith

private lemma phi_mul_optMakespan (T : TAP) :
    Real.goldenRatio * optMakespan T = optMakespan T + optMakespan T / Real.goldenRatio := by
  rw [div_eq_inv_mul]
  calc Real.goldenRatio * optMakespan T =
      (1 + Real.goldenRatio⁻¹) * optMakespan T := by rw [← goldenRatio_eq_one_add_inv]
    _ = optMakespan T + Real.goldenRatio⁻¹ * optMakespan T := by ring

/-- Every small fake task starts strictly before `C^∞` (Step 1 of Lemma 8). -/
theorem fakeSmall_start_lt_optMakespan {T : TAP} {m : Fin T.n} (hm : m ∈ fakeSmallSet T) :
    (algHSchedule T).start m < optMakespan T := by
  classical
  have hne : (Finset.univ : Finset (Fin T.n)).Nonempty := ⟨m, Finset.mem_univ m⟩
  let arrs := Finset.univ.image fun j : Fin T.n ↦ (T.tasks j).arrival
  set tlast := arrs.max' (hne.image _)
  have htlast_lt : tlast < optMakespan T := by
    dsimp only [tlast]
    have hmem := Finset.max'_mem arrs (hne.image _)
    rcases Finset.mem_image.mp hmem with ⟨k, _, hkeq⟩
    rw [← hkeq]; exact arrival_lt_optMakespan T k
  have hall : ∀ j : Fin T.n, (T.tasks j).arrival ≤ tlast := fun j ↦
    Finset.le_max' arrs _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hopt_eq : optMakespanAt T tlast = optMakespan T :=
    optMakespanAt_eq_optMakespan_of_le_all hall
  by_contra hge
  push Not at hge
  have hmf : (algHSchedule T).machine m = .fast :=
    (mem_fakeSet.mp (fakeSmallSet_subset_fakeSet T hm)).1
  have hfail := algH_fast_slowCheck_failed T hmf (hall m) (le_trans htlast_lt.le hge)
  rw [hopt_eq] at hfail
  have hm_L : (T.tasks m).largeness ≤ optMakespan T / Real.goldenRatio := (mem_fakeSmallSet.mp hm).2
  have hsm : (T.tasks m).slow ≤ optMakespan T / Real.goldenRatio := by
    rw [Task.largeness_eq] at hm_L; linarith [(T.tasks m).arrival_nonneg]
  have hφ_eq := phi_mul_optMakespan T
  linarith

/-- **Lemma 8** (`lem:nolatesmall`, `main.tex:478-481`): If `H` starts some task `τ ∈ F_small` at
a time `t ≥ R(C^∞ / φ)`, then `H_f ≤ φ * C^∞`. -/
theorem fastMakespan_le_of_late_small_start (T : TAP)
    (hsmall : ∃ m ∈ fakeSmallSet T, rcopt T ≤ (algHSchedule T).start m) :
    (algHSchedule T).fastMakespan ≤ Real.goldenRatio * optMakespan T := by
  classical
  let Lsmall := (fakeSmallSet T).filter fun m ↦ rcopt T ≤ (algHSchedule T).start m
  have hLne : Lsmall.Nonempty := by
    obtain ⟨m, hm, hst⟩ := hsmall; exact ⟨m, Finset.mem_filter.mpr ⟨hm, hst⟩⟩
  obtain ⟨m₀, hm₀L, hm₀max⟩ := Finset.exists_max_image Lsmall (algHSchedule T).start hLne
  have hm₀S : m₀ ∈ fakeSmallSet T := (Finset.mem_filter.mp hm₀L).1
  have hm₀rc : rcopt T ≤ (algHSchedule T).start m₀ := (Finset.mem_filter.mp hm₀L).2
  have hm₀f : (algHSchedule T).machine m₀ = .fast :=
    (mem_fakeSet.mp (fakeSmallSet_subset_fakeSet T hm₀S)).1
  set tStar := (algHSchedule T).start m₀
  have htStar_lt : tStar < optMakespan T := fakeSmall_start_lt_optMakespan hm₀S
  have htStar0 : 0 ≤ tStar := (algHSchedule T).start_nonneg m₀
  have hfm₀ : (T.tasks m₀).fast ≤ optMakespan T / Real.goldenRatio ^ 2 := fakeSmall_fast_le T hm₀S
  have hsmall_le : ∀ k ∈ fakeSmallSet T, (algHSchedule T).start k ≤ tStar := by
    intro k hk
    by_cases hrc : rcopt T ≤ (algHSchedule T).start k
    · exact hm₀max k (Finset.mem_filter.mpr ⟨hk, hrc⟩)
    · linarith
  have hno_large_wait : ∀ j, (j ∈ actualSet T ∨ j ∈ fakeBigSet T) →
      (T.tasks j).arrival ≤ tStar → (algHSchedule T).start j < tStar := by
    intro j hj hjarr
    by_contra hge
    push Not at hge
    have hjf : (algHSchedule T).machine j = .fast :=
      hj.elim (fun h ↦ (mem_actualSet.mp h).1)
        (fun h ↦ (mem_fakeSet.mp (fakeBigSet_subset_fakeSet T h)).1)
    have hLle := algH_fast_maximal T hm₀f hjarr hge (by
      rintro ⟨hs, _⟩; rw [hjf] at hs; exact Machine.noConfusion hs)
    have hm₀L_le : (T.tasks m₀).largeness ≤ optMakespan T / Real.goldenRatio :=
      (mem_fakeSmallSet.mp hm₀S).2
    rcases hj with hA | hB
    · have hopt_lt : optMakespan T < (T.tasks j).largeness :=
        optMachine_fast_iff.mp (mem_actualSet.mp hA).2
      have hdiv_le : optMakespan T / Real.goldenRatio ≤ optMakespan T :=
        div_le_self (optMakespan_nonneg T) Real.one_lt_goldenRatio.le
      linarith
    · linarith [(mem_fakeBigSet.mp hB).2]
  have hfake_le_fin : ∀ k ∈ fakeSet T,
      (algHSchedule T).finishTime k ≤ tStar + (T.tasks m₀).fast := by
    intro k hk
    have hkf : (algHSchedule T).machine k = .fast := (mem_fakeSet.mp hk).1
    rw [(algHSchedule T).finishTime_fast hkf]
    by_cases hkeq : k = m₀
    · subst hkeq; exact le_rfl
    · have hkst : (algHSchedule T).start k ≤ tStar := by
        rcases fake_mem_big_or_small hk with hB | hS
        · exact (hno_large_wait k (Or.inr hB)
            (le_trans (fake_arrival_lt_rcopt T hk).le hm₀rc)).le
        · exact hsmall_le k hS
      rcases (algHSchedule T).fast_disjoint k m₀ hkeq hkf hm₀f with h | h
      · linarith [(T.tasks m₀).fast_pos]
      · linarith [(T.tasks m₀).fast_pos]
  set M := max (tStar + (T.tasks m₀).fast) (optMakespan T / Real.goldenRatio)
  have hM0 : 0 ≤ M := le_trans (by linarith [(T.tasks m₀).fast_pos]) (le_max_left _ _)
  have hM_le_phi : M ≤ Real.goldenRatio * optMakespan T := by
    refine max_le ?_ ?_
    · have h1 := one_add_inv_goldenRatio_sq_lt
      have h2 : optMakespan T / Real.goldenRatio ^ 2 =
          (Real.goldenRatio ^ 2)⁻¹ * optMakespan T := by rw [div_eq_inv_mul]
      rw [h2] at hfm₀
      have hnn := optMakespan_nonneg T
      nlinarith
    · exact le_trans (div_le_self (optMakespan_nonneg T) Real.one_lt_goldenRatio.le)
        (le_mul_of_one_le_left (optMakespan_nonneg T) Real.one_lt_goldenRatio.le)
  by_cases hHM : (algHSchedule T).fastMakespan ≤ M
  · exact le_trans hHM hM_le_phi
  · push Not at hHM
    by_cases hfree : ∃ r, M < r ∧ r < (algHSchedule T).fastMakespan ∧ (algHSchedule T).fastFree r
    · obtain ⟨r₀, hr₀M, hr₀H, hr₀free⟩ := hfree
      obtain ⟨t_max, htmax_free, htmax_H, htmax_last, _, _, hbound⟩ :=
        exists_last_fastFree (algHSchedule T) ⟨r₀, hr₀H, hr₀free⟩
      have hMt : M < t_max := lt_of_lt_of_le hr₀M (htmax_last r₀ hr₀H hr₀free)
      have hrc_le : rcopt T ≤ t_max := by
        have : tStar + (T.tasks m₀).fast ≤ M := le_max_left _ _
        linarith [(T.tasks m₀).fast_pos]
      have hfsmall_disj : Disjoint (fakeSmallSet T) (standbyBefore T t_max) := by
        rw [Finset.disjoint_left]
        intro k hk hkSb
        have h1 := hsmall_le k hk
        have h2 := (mem_standbyBefore.mp hkSb).2
        have h3 : tStar + (T.tasks m₀).fast ≤ M := le_max_left _ _
        linarith [(T.tasks m₀).fast_pos]
      by_cases hAne : (actualSet T ∩ standbyBefore T t_max).Nonempty
      · refine fastMakespan_le_of_last_free_eligible T htmax_free htmax_H htmax_last
          hrc_le hfsmall_disj hAne fun a ha ↦ ?_
        rw [isEligibleBefore_iff]
        have hfa : (T.tasks a).fast / Real.goldenRatio ≤ optMakespan T / Real.goldenRatio :=
          div_le_div_of_nonneg_right (fast_le_optMakespan T a) Real.goldenRatio_pos.le
        exact lt_of_le_of_lt (le_trans hfa (le_max_right _ _)) hMt
      · have hAemp : actualSet T ∩ standbyBefore T t_max = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hAne
        let X := (algHSchedule T).fastTasks.filter fun i ↦ t_max ≤ (algHSchedule T).start i
        have hboundX : (algHSchedule T).fastMakespan ≤ t_max + T.fastLoad X := by
          convert hbound using 2
        have hXne : X.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty.mp hemp, TAP.fastLoad_empty, add_zero] at hboundX
          linarith
        have hX_prop : ∀ i ∈ X, i ∈ optFastSet T ∧ t_max ≤ (T.tasks i).arrival := by
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hFT, hist⟩
          have hmi : (algHSchedule T).machine i = .fast := (algHSchedule T).mem_fastTasks.mp hFT
          rcases fastTask_mem_actual_or_fake hmi with hA | hF
          · refine ⟨actualSet_subset_optFastSet T hA, ?_⟩
            by_contra hlt
            have hmem : i ∈ actualSet T ∩ standbyBefore T t_max :=
              Finset.mem_inter.mpr ⟨hA, mem_standbyBefore.mpr ⟨not_le.mp hlt, hist⟩⟩
            rw [hAemp] at hmem; exact Finset.notMem_empty _ hmem
          · exfalso
            have hfin := hfake_le_fin i hF
            rw [(algHSchedule T).finishTime_fast hmi] at hfin
            have h3 : tStar + (T.tasks m₀).fast ≤ M := le_max_left _ _
            linarith [(T.tasks i).fast_pos]
        have hX_sub : X ⊆ optFastSet T := fun i hi ↦ (hX_prop i hi).1
        have htmax_le_opt : t_max ≤ optMakespan T := by
          obtain ⟨i, hi⟩ := hXne
          exact le_trans (hX_prop i hi).2 (arrival_lt_optMakespan T i).le
        have hle_opt : t_max + T.fastLoad X ≤ optMakespan T :=
          cutoff_add_fastLoad_le_optMakespan hX_sub htmax_le_opt fun i hi ↦ (hX_prop i hi).2
        exact le_trans (le_trans hboundX hle_opt)
          (le_mul_of_one_le_left (optMakespan_nonneg T) Real.one_lt_goldenRatio.le)
    · push Not at hfree
      have hbound := fastMakespan_le_add_fastLoad_of_no_free_after (algHSchedule T) hM0 hHM.le hfree
      let X := (algHSchedule T).fastTasks.filter fun i ↦ M < (algHSchedule T).finishTime i
      have hX_prop : ∀ i ∈ X, i ∈ optFastSet T ∧ tStar ≤ (T.tasks i).arrival := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hFT, hifin⟩
        have hmi : (algHSchedule T).machine i = .fast := (algHSchedule T).mem_fastTasks.mp hFT
        have h3 : tStar + (T.tasks m₀).fast ≤ M := le_max_left _ _
        rcases fastTask_mem_actual_or_fake hmi with hA | hF
        · refine ⟨actualSet_subset_optFastSet T hA, ?_⟩
          have hist : tStar ≤ (algHSchedule T).start i := by
            have hne : i ≠ m₀ := by
              rintro rfl
              rw [(algHSchedule T).finishTime_fast hm₀f] at hifin
              linarith
            rcases (algHSchedule T).fast_disjoint i m₀ hne hmi hm₀f with h | h
            · rw [(algHSchedule T).finishTime_fast hmi] at hifin; linarith [(T.tasks m₀).fast_pos]
            · linarith [(T.tasks m₀).fast_pos]
          by_contra hlt
          linarith [hno_large_wait i (Or.inl hA) (not_le.mp hlt).le]
        · exfalso; linarith [hfake_le_fin i hF]
      have hload : tStar + T.fastLoad X ≤ optMakespan T :=
        cutoff_add_fastLoad_le_optMakespan (fun i hi ↦ (hX_prop i hi).1) htStar_lt.le
          (fun i hi ↦ (hX_prop i hi).2)
      have h1 : tStar + (T.tasks m₀).fast + T.fastLoad X ≤ Real.goldenRatio * optMakespan T := by
        have hinv := one_add_inv_goldenRatio_sq_lt
        have h2 : optMakespan T / Real.goldenRatio ^ 2 =
            (Real.goldenRatio ^ 2)⁻¹ * optMakespan T := by rw [div_eq_inv_mul]
        rw [h2] at hfm₀
        have hnn := optMakespan_nonneg T
        nlinarith
      have h2 : optMakespan T / Real.goldenRatio + T.fastLoad X ≤
          Real.goldenRatio * optMakespan T := by
        have hφ_eq := phi_mul_optMakespan T
        linarith
      have hM_add : M + T.fastLoad X ≤ Real.goldenRatio * optMakespan T := by
        dsimp only [M]
        rw [max_add]
        exact max_le h1 h2
      exact le_trans hbound hM_add

/-- **Lemma 9** (`lem:lategaps`, `main.tex:515-518`): If `H`'s fast machine is free at any time
`t` with `R(C^∞ / φ) ≤ t < H_f`, then `H_f ≤ φ * C^∞`. -/
theorem fastMakespan_le_of_late_free (T : TAP) {t : ℝ}
    (hrc : rcopt T ≤ t) (htH : t < (algHSchedule T).fastMakespan)
    (hfree : (algHSchedule T).fastFree t) :
    (algHSchedule T).fastMakespan ≤ Real.goldenRatio * optMakespan T := by
  classical
  have hT : T.Nonempty := by
    by_contra hemp
    have hn0 : T.n = 0 := Nat.eq_zero_of_not_pos (mt TAP.nonempty_iff.mpr hemp)
    have hFT : (algHSchedule T).fastTasks = ∅ := by
      ext i; exact (Nat.not_lt_zero i.1 (hn0 ▸ i.2)).elim
    have h0 := (algHSchedule T).fastMakespan_eq_zero_of_empty hFT
    have hrc0 : 0 ≤ rcopt T := knowTime_nonneg T _
    linarith
  by_cases hsmall : ∃ m ∈ fakeSmallSet T, rcopt T ≤ (algHSchedule T).start m
  · exact fastMakespan_le_of_late_small_start T hsmall
  · push Not at hsmall
    obtain ⟨t_max, htmax_free, htmax_H, htmax_last, ⟨u, hu0, hut, hgap⟩, _, hbound⟩ :=
      exists_last_fastFree (algHSchedule T) ⟨t, htH, hfree⟩
    have hrc_max : rcopt T ≤ t_max := le_trans hrc (htmax_last t htH hfree)
    let X := (algHSchedule T).fastTasks.filter fun i ↦ t_max ≤ (algHSchedule T).start i
    have hboundX : (algHSchedule T).fastMakespan ≤ t_max + T.fastLoad X := by
      convert hbound using 2
    have hXne : X.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, TAP.fastLoad_empty, add_zero] at hboundX
      linarith
    have htmax_lt_opt : t_max < optMakespan T := by
      by_contra hge
      push Not at hge
      let Lset : Finset ℝ :=
        {u} ∪
          (Finset.univ.image fun k : Fin T.n ↦ (T.tasks k).arrival) ∪
          (Finset.univ.image fun k : Fin T.n ↦ (T.tasks k).fast / Real.goldenRatio) ∪
          ((Finset.univ.filter fun k : Fin T.n ↦ (algHSchedule T).start k < t_max).image
            fun k ↦ (algHSchedule T).start k)
      have hLne : Lset.Nonempty := ⟨u, Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_singleton_self u)))⟩
      set L := Lset.max' hLne
      have huL : u ≤ L := Finset.le_max' Lset u (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_singleton_self u))))
      have hLt : L < t_max := by
        dsimp only [L]
        have hmem := Finset.max'_mem Lset hLne
        rcases Finset.mem_union.mp hmem with h123 | h4
        · rcases Finset.mem_union.mp h123 with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · rw [Finset.mem_singleton.mp h1]; exact hut
            · rcases Finset.mem_image.mp h2 with ⟨k, _, hkeq⟩
              rw [← hkeq]; exact lt_of_lt_of_le (arrival_lt_optMakespan T k) hge
          · rcases Finset.mem_image.mp h3 with ⟨k, _, hkeq⟩
            rw [← hkeq]
            have h1 : (T.tasks k).fast / Real.goldenRatio < optMakespan T :=
              lt_of_le_of_lt (div_le_div_of_nonneg_right (fast_le_optMakespan T k)
                Real.goldenRatio_pos.le)
                (div_lt_self (optMakespan_pos hT) Real.one_lt_goldenRatio)
            exact lt_of_lt_of_le h1 hge
        · rcases Finset.mem_image.mp h4 with ⟨k, hk, hkeq⟩
          rw [← hkeq]; exact (Finset.mem_filter.mp hk).2
      set r := (L + t_max) / 2
      have hLr : L < r := by dsimp only [r]; linarith
      have hrt : r < t_max := by dsimp only [r]; linarith
      let W := Finset.univ.filter fun k : Fin T.n ↦
        (T.tasks k).arrival ≤ r ∧ r < (algHSchedule T).start k
      have hWne : W.Nonempty := by
        obtain ⟨i, hiX⟩ := hXne
        have hist := (Finset.mem_filter.mp hiX).2
        have harrL : (T.tasks i).arrival ≤ L :=
          Finset.le_max' Lset _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans harrL hLr.le,
          lt_of_lt_of_le hrt hist⟩⟩
      obtain ⟨j, hjW, hjmax⟩ := Finset.exists_max_image W (fun k ↦ (T.tasks k).largeness) hWne
      have hjprop := (Finset.mem_filter.mp hjW).2
      have hnb : ∀ i, (algHSchedule T).machine i = .fast →
          ¬ ((algHSchedule T).start i ≤ r ∧ r < (algHSchedule T).start i + (T.tasks i).fast) := by
        intro i hmi ⟨h1, h2⟩
        exact hgap r (lt_of_le_of_lt huL hLr) hrt
          ((algHSchedule T).fastBusy_iff.mpr ⟨i, hmi, h1, h2.le⟩)
      have hinel := algH_idle_ineligible T (by linarith) hnb hjprop.1 hjprop.2
        (fun k hk1 hk2 ↦ hjmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1, hk2⟩))
      have hfjL : (T.tasks j).fast / Real.goldenRatio ≤ L :=
        Finset.le_max' Lset _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
      linarith
    have hX_sub : X ⊆ (X ∩ actualSet T) ∪ betaAt T t_max := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hFT, hist⟩
      have hmi : (algHSchedule T).machine i = .fast := (algHSchedule T).mem_fastTasks.mp hFT
      rcases fastTask_mem_actual_or_fake hmi with hA | hF
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hi, hA⟩)
      · refine Finset.mem_union_right _ ?_
        have hnotS : i ∉ fakeSmallSet T := fun hS ↦ by linarith [hsmall i hS]
        have hBig : i ∈ fakeBigSet T := (fake_mem_big_or_small hF).resolve_right hnotS
        have harr := fake_arrival_lt_rcopt T hF
        refine mem_betaAt.mpr ⟨mem_standbyAt.mpr ⟨by linarith, hist, ?_⟩, hBig⟩
        rintro ⟨hs, _⟩; rw [hmi] at hs; exact Machine.noConfusion hs
    have hX_le : T.fastLoad X ≤ T.fastLoad (X ∩ actualSet T) + T.fastLoad (betaAt T t_max) :=
      le_trans (T.fastLoad_mono hX_sub) (T.fastLoad_union_le _ _)
    have hφ_eq := phi_mul_optMakespan T
    have hβmax_le : T.fastLoad (betaAt T t_max) ≤ T.fastLoad (betaSet T) :=
      T.fastLoad_mono (betaAt_subset_betaSet hrc_max)
    have hαβ_lt := fastLoad_alpha_add_beta_lt T hT
    by_cases hAne : (actualSet T ∩ standbyBefore T t_max).Nonempty
    · by_cases hallelig :
          ∀ a ∈ actualSet T ∩ standbyBefore T t_max, isEligibleBefore (T.tasks a) t_max
      · have hfsmall_disj : Disjoint (fakeSmallSet T) (standbyBefore T t_max) := by
          rw [Finset.disjoint_left]
          intro m hm hmSb
          linarith [hsmall m hm, (mem_standbyBefore.mp hmSb).2]
        exact fastMakespan_le_of_last_free_eligible T htmax_free htmax_H htmax_last
          hrc_max hfsmall_disj hAne hallelig
      · push Not at hallelig
        obtain ⟨i₀, hi₀mem, hi₀inelig⟩ := hallelig
        have hi₀A : i₀ ∈ actualSet T := (Finset.mem_inter.mp hi₀mem).1
        have hi₀Sb : i₀ ∈ standbyBefore T t_max := (Finset.mem_inter.mp hi₀mem).2
        have htmax_le_i₀ : t_max ≤ (T.tasks i₀).fast / Real.goldenRatio :=
          not_lt.mp (by rwa [isEligibleBefore_iff] at hi₀inelig)
        let LA := (actualSet T ∩ standbyBefore T t_max).filter fun a ↦
          rcopt T ≤ (T.tasks a).arrival
        by_cases hLAne : LA.Nonempty
        · obtain ⟨a, haLA, hamax⟩ := Finset.exists_max_image LA (fun j ↦ (T.tasks j).arrival) hLAne
          have ha_rc : rcopt T ≤ (T.tasks a).arrival := (Finset.mem_filter.mp haLA).2
          have ha_lt : (T.tasks a).arrival < t_max :=
            (mem_standbyBefore.mp (Finset.mem_inter.mp (Finset.mem_filter.mp haLA).1).2).1
          by_cases hβa : (betaAt T (T.tasks a).arrival).Nonempty
          · have hloadA_le : T.fastLoad (X ∩ actualSet T) ≤ optMakespan T :=
              le_trans (fastLoad_le_optFastMakespan
                (Finset.Subset.trans Finset.inter_subset_right (actualSet_subset_optFastSet T)))
                (optFastMakespan_le_optMakespan T)
            by_cases hi₀_rc : rcopt T ≤ (T.tasks i₀).arrival
            · have hi₀LA : i₀ ∈ LA := Finset.mem_filter.mpr ⟨hi₀mem, hi₀_rc⟩
              have hi₀_le_a : (T.tasks i₀).arrival ≤ (T.tasks a).arrival := hamax i₀ hi₀LA
              have hβi₀_ne : (betaAt T (T.tasks i₀).arrival).Nonempty :=
                hβa.mono (betaAt_subset_betaAt hi₀_rc hi₀_le_a)
              have hbound_t : t_max ≤ max (T.tasks i₀).arrival
                  (max (T.fastLoad (alphaSet T))
                    (alphaBetaGap T + T.fastLoad (betaSet T) -
                      T.fastLoad (betaAt T (T.tasks i₀).arrival))) := by
                by_contra hgt
                push Not at hgt
                set m := max (T.tasks i₀).arrival
                  (max (T.fastLoad (alphaSet T))
                    (alphaBetaGap T + T.fastLoad (betaSet T) -
                      T.fastLoad (betaAt T (T.tasks i₀).arrival)))
                have hel := isEligible_iff.mp
                  (early_eligible T hi₀A (Or.inr ⟨hi₀_rc, hβi₀_ne⟩) (t := m) le_rfl)
                linarith
              have hi₀_lt_tmax : (T.tasks i₀).arrival < t_max := (mem_standbyBefore.mp hi₀Sb).1
              have hbound_t2 : t_max ≤ max (T.fastLoad (alphaSet T))
                  (alphaBetaGap T + T.fastLoad (betaSet T) -
                    T.fastLoad (betaAt T (T.tasks i₀).arrival)) := by
                rcases le_max_iff.mp hbound_t with h1 | h2
                · linarith
                · exact h2
              rcases le_max_iff.mp hbound_t2 with hα | hε
              · linarith
              · have hβ_mono : T.fastLoad (betaAt T t_max) ≤
                    T.fastLoad (betaAt T (T.tasks i₀).arrival) :=
                  T.fastLoad_mono (betaAt_subset_betaAt hi₀_rc hi₀_lt_tmax.le)
                have hgap_def : alphaBetaGap T + T.fastLoad (betaSet T) =
                    optMakespan T / Real.goldenRatio - T.fastLoad (alphaSet T) := by
                  unfold alphaBetaGap; ring
                have hα_nn := T.fastLoad_nonneg (alphaSet T)
                linarith
            · push Not at hi₀_rc
              have hi₀α : i₀ ∈ alphaSet T :=
                mem_alphaSet_of_early_standby hi₀A hi₀_rc hrc_max (mem_standbyBefore.mp hi₀Sb).2
              have htmax_le_α : t_max ≤ T.fastLoad (alphaSet T) :=
                le_trans htmax_le_i₀
                  (le_trans (div_le_self (T.tasks i₀).fast_pos.le Real.one_lt_goldenRatio.le)
                    (T.fast_le_fastLoad hi₀α))
              linarith
          · have hβa_emp : betaAt T (T.tasks a).arrival = ∅ :=
              Finset.not_nonempty_iff_eq_empty.mp hβa
            have hβt_emp : betaAt T t_max = ∅ :=
              Finset.subset_empty.mp (hβa_emp ▸ betaAt_subset_betaAt ha_rc ha_lt.le)
            have hloadA_le : T.fastLoad (X ∩ actualSet T) ≤ optMakespan T :=
              le_trans (fastLoad_le_optFastMakespan
                (Finset.Subset.trans Finset.inter_subset_right (actualSet_subset_optFastSet T)))
                (optFastMakespan_le_optMakespan T)
            have htmax_le_div : t_max ≤ optMakespan T / Real.goldenRatio :=
              le_trans htmax_le_i₀
                (div_le_div_of_nonneg_right (fast_le_optMakespan T i₀) Real.goldenRatio_pos.le)
            rw [hβt_emp, TAP.fastLoad_empty, add_zero] at hX_le
            linarith
        · have hLAemp : LA = ∅ := Finset.not_nonempty_iff_eq_empty.mp hLAne
          let Xearly := (X ∩ actualSet T).filter fun j ↦ (T.tasks j).arrival < t_max
          let Xlate := (X ∩ actualSet T).filter fun j ↦ t_max ≤ (T.tasks j).arrival
          have hXsplit : X ∩ actualSet T ⊆ Xearly ∪ Xlate := by
            intro j hj
            by_cases h : (T.tasks j).arrival < t_max
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, not_lt.mp h⟩)
          have hXearly_sub : Xearly ⊆ alphaSet T := by
            intro j hj
            rcases Finset.mem_filter.mp hj with ⟨hjXA, hjarr⟩
            rcases Finset.mem_inter.mp hjXA with ⟨hjX, hjA⟩
            have hjst := (Finset.mem_filter.mp hjX).2
            have hjSb : j ∈ standbyBefore T t_max := mem_standbyBefore.mpr ⟨hjarr, hjst⟩
            have hj_lt_rc : (T.tasks j).arrival < rcopt T := by
              by_contra hge
              have hmem : j ∈ LA :=
                Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hjA, hjSb⟩, not_lt.mp hge⟩
              rw [hLAemp] at hmem; exact Finset.notMem_empty _ hmem
            exact mem_alphaSet_of_early_standby hjA hj_lt_rc hrc_max hjst
          have hXlate_le : t_max + T.fastLoad Xlate ≤ optMakespan T :=
            cutoff_add_fastLoad_le_optMakespan
              (Finset.Subset.trans (Finset.filter_subset _ _)
                (Finset.Subset.trans Finset.inter_subset_right (actualSet_subset_optFastSet T)))
              htmax_lt_opt.le (fun j hj ↦ (Finset.mem_filter.mp hj).2)
          have hloadXA : T.fastLoad (X ∩ actualSet T) ≤ T.fastLoad Xearly + T.fastLoad Xlate :=
            le_trans (T.fastLoad_mono hXsplit) (T.fastLoad_union_le _ _)
          have hloadE : T.fastLoad Xearly ≤ T.fastLoad (alphaSet T) := T.fastLoad_mono hXearly_sub
          linarith
    · have hAemp : actualSet T ∩ standbyBefore T t_max = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hAne
      have hXA_late : ∀ j ∈ X ∩ actualSet T, t_max ≤ (T.tasks j).arrival := by
        intro j hj
        rcases Finset.mem_inter.mp hj with ⟨hjX, hjA⟩
        by_contra hlt
        have hmem : j ∈ actualSet T ∩ standbyBefore T t_max :=
          Finset.mem_inter.mpr ⟨hjA, mem_standbyBefore.mpr
            ⟨not_le.mp hlt, (Finset.mem_filter.mp hjX).2⟩⟩
        rw [hAemp] at hmem; exact Finset.notMem_empty _ hmem
      have hXA_le : t_max + T.fastLoad (X ∩ actualSet T) ≤ optMakespan T :=
        cutoff_add_fastLoad_le_optMakespan
          (Finset.Subset.trans Finset.inter_subset_right (actualSet_subset_optFastSet T))
          htmax_lt_opt.le hXA_late
      have hα_nn := T.fastLoad_nonneg (alphaSet T)
      linarith

end Papers.arxiv_2602_22108
