module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Tino Brethouwer, Anne Buijsrogge,
   Robbert Fokkink, "Finite Stick Breaking Sequences", arXiv:2610.05067,
   https://arxiv.org/abs/2610.05067. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2610_05067.Basic

/-!
# Greedy Stick-Breaking, Bisection Extension, and the van der Corput Sequence

This module formalizes under standard Lean axioms the infinite bisection extension of finite
ratio-`≤ 2` stick-breaking sequences, the longest-remaining-stick characterization and universal
`ρ_n ≤ 2` bound for greedy stick-breaking, and the dyadic stick-length and ratio analysis of equal
first-break greedy sequences and the classical base-`2` van der Corput sequence.

## Main declarations

* `Papers.arxiv_2610_05067.exists_extension_stickRatio_le_two`: extending any injective finite
  stick-breaking sequence with stick ratio at most `2` to an infinite sequence maintaining stick
  ratio at most `2` by repeatedly bisecting a longest stick.
* `Papers.arxiv_2610_05067.nonempty_erase_brokenStick`,
  `Papers.arxiv_2610_05067.isGreedyStickBreaking_iff_max_remaining`,
  `Papers.arxiv_2610_05067.stickRatio_le_two_of_isGreedyStickBreaking`: equivalence with the
  longest-remaining-stick formulation of greedy stick-breaking and the universal upper bound
  `stickRatio a n ≤ 2`.
* `Papers.arxiv_2610_05067.dyadicStickLengths`, `Papers.arxiv_2610_05067.vanDerCorputReal`,
  `Papers.arxiv_2610_05067.vanDerCorputSeq`,
  `Papers.arxiv_2610_05067.injective_vanDerCorputSeq`,
  `Papers.arxiv_2610_05067.stickLengths_vanDerCorputSeq`,
  `Papers.arxiv_2610_05067.isGreedyStickBreaking_vanDerCorputSeq`,
  `Papers.arxiv_2610_05067.stickLengthEquiv_vanDerCorputSeq_of_isGreedyStickBreaking`,
  `Papers.arxiv_2610_05067.stickRatio_vanDerCorputSeq_pow_two`,
  `Papers.arxiv_2610_05067.stickRatio_vanDerCorputSeq_four`,
  `Papers.arxiv_2610_05067.stickRatio_vanDerCorputSeq_four_ne_two`,
  `Papers.arxiv_2610_05067.stickRatio_vanDerCorputSeq_eq_two`,
  `Papers.arxiv_2610_05067.prefixMaxRatio_vanDerCorputSeq_eq_two`: dyadic stick-length
  determination for greedy sequences with equal first break, the classical van der Corput
  sequence, and sharp pointwise and cumulative stick-ratio evaluations.

## Source correspondence

* Section 2 (`finiteBETs.tex:111-114`): infinite bisection extension of ratio-`≤ 2` finite
  sequences.
* Section 3 (`finiteBETs.tex:259-281`): greedy stick-breaking definition, universal bound
  `ρ_n ≤ 2`, equal first break, and classical van der Corput stick lengths and ratios.

## Formalization Notes

* Section 3 (`finiteBETs.tex:275-276`): pointwise `stickRatio vanDerCorputSeq (2 ^ k) = 1`
  (in particular `stickRatio_vanDerCorputSeq_four_ne_two`), while pointwise `stickRatio` equals `2`
  at non-powers of `2` (`n ≥ 3`) and cumulative `prefixMaxRatio` equals `2` for all `n ≥ 3`.
-/

public section

namespace Papers.arxiv_2610_05067

/-! ### Helper lemmas for stick-length extrema and prefix ratios -/

private theorem injective_seqPrefix {a : ℕ → UnitAddCircle} (ha : Function.Injective a) (n : ℕ) :
    Function.Injective (seqPrefix a n) :=
  fun i j h ↦ Fin.ext (ha (by simpa using h))

private theorem stickMax_mem {a : ℕ → UnitAddCircle} {n : ℕ} (hn : 1 ≤ n) :
    stickMax a n ∈ stickLengths a n := by
  rw [stickMax_def, stickLengths_def]; exact tupleStickMax_mem hn (seqPrefix a n)

private theorem stickMax_le_iff {a : ℕ → UnitAddCircle} {n : ℕ} (hn : 1 ≤ n) {c : ℝ} :
    stickMax a n ≤ c ↔ ∀ x ∈ stickLengths a n, x ≤ c := by
  rw [stickMax_def, stickLengths_def]; exact tupleStickMax_le_iff hn

private theorem le_stickMin_iff {a : ℕ → UnitAddCircle} {n : ℕ} (hn : 1 ≤ n) {c : ℝ} :
    c ≤ stickMin a n ↔ ∀ x ∈ stickLengths a n, c ≤ x := by
  rw [stickMin_def, stickLengths_def]; exact le_tupleStickMin_iff hn

private theorem stickMax_eq_of_mem_of_le {a : ℕ → UnitAddCircle} {n : ℕ} (hn : 1 ≤ n) {M : ℝ}
    (hmem : M ∈ stickLengths a n) (hle : ∀ x ∈ stickLengths a n, x ≤ M) : stickMax a n = M :=
  le_antisymm ((stickMax_le_iff hn).mpr hle) (le_stickMax_of_mem hmem)

private theorem stickMin_eq_of_mem_of_ge {a : ℕ → UnitAddCircle} {n : ℕ} (hn : 1 ≤ n) {m : ℝ}
    (hmem : m ∈ stickLengths a n) (hge : ∀ x ∈ stickLengths a n, m ≤ x) : stickMin a n = m :=
  le_antisymm (stickMin_le_of_mem hmem) ((le_stickMin_iff hn).mpr hge)

private theorem stickLengths_one_eq (a : ℕ → UnitAddCircle) : stickLengths a 1 = {1} := by
  rw [stickLengths_def, tupleStickLengths_one]

private theorem stickRatio_one_eq (a : ℕ → UnitAddCircle) : stickRatio a 1 = 1 := by
  have hmax : stickMax a 1 = 1 := stickMax_eq_of_mem_of_le le_rfl
    (by simp [stickLengths_one_eq]) (fun x hx ↦ by simp [stickLengths_one_eq] at hx; linarith)
  have hmin : stickMin a 1 = 1 := stickMin_eq_of_mem_of_ge le_rfl
    (by simp [stickLengths_one_eq]) (fun x hx ↦ by simp [stickLengths_one_eq] at hx; linarith)
  rw [stickRatio_def, hmax, hmin, div_one]

private theorem stickMin_succ_le (a : ℕ → UnitAddCircle) {n : ℕ} (hn : 1 ≤ n) :
    stickMin a (n + 1) ≤ stickMin a n := by
  obtain ⟨L, _, p₁, _, p₂, hp₂, hsum, hsplit⟩ :=
    exists_split_tupleStickLengths_snoc_nonneg hn (seqPrefix a n) (a n)
  have hlen : stickLengths a (n + 1) = (stickLengths a n).erase L + {p₁, p₂} := by
    rw [stickLengths_def, seqPrefix_succ, hsplit, ← stickLengths_def]
  by_cases hEq : stickMin a n = L
  · exact (stickMin_le_of_mem (x := p₁) (by rw [hlen]; simp)).trans (by linarith)
  · refine stickMin_le_of_mem ?_
    rw [hlen, Multiset.mem_add]
    exact Or.inl ((Multiset.mem_erase_of_ne hEq).mpr (stickMin_mem hn))

private theorem stickMin_antitone_ge (a : ℕ → UnitAddCircle) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) : stickMin a n ≤ stickMin a m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    exact (stickMin_succ_le a (show 1 ≤ m + d by omega)).trans (ih (Nat.le_add_right m d))

private theorem prefixMaxRatio_le_of_forall {N : ℕ} (hN : 1 ≤ N) {a : Fin N → UnitAddCircle}
    {c : ℝ} (h : ∀ (i : ℕ), 1 ≤ i → (hiN : i ≤ N) → finStickRatio a i hiN ≤ c) :
    prefixMaxRatio a ≤ c := by
  by_contra! hc
  have hlt : prefixMaxRatio a < (c + prefixMaxRatio a) / 2 :=
    (prefixMaxRatio_lt_iff hN).mpr fun i hi1 hiN ↦ (h i hi1 hiN).trans_lt (by linarith)
  linarith

/-! ### 1. Extending Finite Ratio-`≤ 2` Sequences -/

private theorem bisect_longest_step {n : ℕ} (hn : 1 ≤ n) {pts : Fin n → UnitAddCircle}
    (hinj : Function.Injective pts) (hratio : tupleStickRatio pts ≤ 2) :
    ∃ q : UnitAddCircle, Function.Injective (Fin.snoc pts q) ∧
      tupleStickRatio (Fin.snoc pts q) ≤ 2 := by
  let M := tupleStickMax pts
  let m := tupleStickMin pts
  have hM_pos : 0 < M := tupleStickMax_pos hn pts
  have hM_le_2m : M ≤ 2 * m := by
    rw [tupleStickRatio_def, div_le_iff₀ (tupleStickMin_pos hn hinj)] at hratio; linarith
  obtain ⟨q, hq_inj, hq_len⟩ :=
    exists_point_split_tupleStickLengths hn hinj (tupleStickMax_mem hn pts)
      (p₁ := M / 2) (p₂ := M / 2) (by positivity) (by positivity) (add_halves M)
  refine ⟨q, hq_inj, ?_⟩
  rw [tupleStickRatio_def, div_le_iff₀ (tupleStickMin_pos (by omega) hq_inj)]
  have hmax_le : tupleStickMax (Fin.snoc pts q) ≤ M := by
    rw [tupleStickMax_le_iff (by omega), hq_len]
    intro x hx
    rcases Multiset.mem_add.mp hx with hx_er | hx_pair
    · exact le_tupleStickMax_of_mem (Multiset.mem_of_mem_erase hx_er)
    · simp at hx_pair; linarith
  have hmin_ge : min m (M / 2) ≤ tupleStickMin (Fin.snoc pts q) := by
    rw [le_tupleStickMin_iff (by omega), hq_len]
    intro x hx
    rcases Multiset.mem_add.mp hx with hx_er | hx_pair
    · exact (min_le_left _ _).trans (tupleStickMin_le_of_mem (Multiset.mem_of_mem_erase hx_er))
    · simp at hx_pair; exact (min_le_right _ _).trans hx_pair.symm.le
  have hM_bound : M ≤ 2 * min m (M / 2) := by
    rcases le_total m (M / 2) with hmM | hMm
    · rw [min_eq_left hmM]; exact hM_le_2m
    · rw [min_eq_right hMm]; linarith
  linarith

/-- Any injective finite stick-breaking sequence `a : Fin N → UnitAddCircle` (`1 ≤ N`) whose
prefixes all satisfy `finStickRatio a k hk ≤ 2` extends to an injective infinite sequence
`b : ℕ → UnitAddCircle` with `seqPrefix b N = a` and `stickRatio b n ≤ 2` for all `n ≥ 1`. -/
theorem exists_extension_stickRatio_le_two {N : ℕ} (hN : 1 ≤ N)
    {a : Fin N → UnitAddCircle} (ha : Function.Injective a)
    (hratio : ∀ (k : ℕ), 1 ≤ k → (hk : k ≤ N) → finStickRatio a k hk ≤ 2) :
    ∃ b : ℕ → UnitAddCircle, Function.Injective b ∧ seqPrefix b N = a ∧
      ∀ n ≥ 1, stickRatio b n ≤ 2 := by
  classical
  have ha_ratio : tupleStickRatio a ≤ 2 := by
    have hN_eq : finStickRatio a N le_rfl = tupleStickRatio a := by
      rw [finStickRatio_def, finStickMax_def, finStickMin_def, finPrefix_self, tupleStickRatio_def]
    exact hN_eq ▸ hratio N hN le_rfl
  let state : (d : ℕ) →
      {pts : Fin (N + d) → UnitAddCircle //
        Function.Injective pts ∧ tupleStickRatio pts ≤ 2} :=
    Nat.rec ⟨a, ha, ha_ratio⟩ (fun d st ↦
      let hstep := bisect_longest_step (by omega : 1 ≤ N + d) st.2.1 st.2.2
      ⟨Fin.snoc st.1 (Classical.choose hstep),
        (Classical.choose_spec hstep).1, (Classical.choose_spec hstep).2⟩)
  have hcompat_le : ∀ {d₁ d₂ i : ℕ} (hd : d₁ ≤ d₂) (hi : i < N + d₁),
      (state d₂).1 ⟨i, by omega⟩ = (state d₁).1 ⟨i, hi⟩ := by
    intro d₁ d₂ i hd hi
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
    induction t with
    | zero => rfl
    | succ t ih =>
      have hlt : i < N + (d₁ + t) := by omega
      have hidx : (⟨i, by omega⟩ : Fin (N + (d₁ + t) + 1)) =
          Fin.castSucc (⟨i, hlt⟩ : Fin (N + (d₁ + t))) := rfl
      let hstep := bisect_longest_step (by omega : 1 ≤ N + (d₁ + t))
        (state (d₁ + t)).2.1 (state (d₁ + t)).2.2
      change (Fin.snoc (state (d₁ + t)).1 (Classical.choose hstep) :
        Fin (N + (d₁ + t) + 1) → UnitAddCircle) ⟨i, by omega⟩ = _
      rw [hidx, Fin.snoc_castSucc (α := fun _ ↦ UnitAddCircle)]
      exact ih (Nat.le_add_right d₁ t)
  let b : ℕ → UnitAddCircle := fun i ↦ (state (i + 1)).1 ⟨i, by omega⟩
  have hstate_eq : ∀ (d i : ℕ) (hi : i < N + d), (state d).1 ⟨i, hi⟩ = b i := fun d i hi ↦ by
    dsimp [b]
    rcases le_total d (i + 1) with hle | hge
    · exact (hcompat_le hle hi).symm
    · exact hcompat_le hge (by omega)
  have hb_inj : Function.Injective b := fun i j hij ↦ by
    let D := max i j + 1
    have hD : (state D).1 ⟨i, by omega⟩ = (state D).1 ⟨j, by omega⟩ := by
      rw [hstate_eq D i (by omega), hstate_eq D j (by omega), hij]
    exact Fin.mk.inj ((state D).2.1 hD)
  have hb_prefN : seqPrefix b N = a := by
    ext i; rw [seqPrefix_apply, ← hstate_eq 0 i.1 i.2]; rfl
  refine ⟨b, hb_inj, hb_prefN, fun n hn ↦ ?_⟩
  rcases le_or_gt n N with hnN | hNn
  · have hpref : seqPrefix b n = finPrefix a n hnN := by
      ext i; rw [seqPrefix_apply, finPrefix_apply, ← hb_prefN, seqPrefix_apply]
    have hrat_eq : stickRatio b n = finStickRatio a n hnN := by
      rw [stickRatio_def, stickMax_def, stickMin_def, finStickRatio_def, finStickMax_def,
        finStickMin_def, hpref]
    exact hrat_eq ▸ hratio n hn hnN
  · let d := n - N
    have hnd : N + d = n := by omega
    have hpref : seqPrefix b (N + d) = (state d).1 := by
      ext i; rw [seqPrefix_apply, hstate_eq d i.1 i.2]
    have hrat_eq : stickRatio b (N + d) = tupleStickRatio (state d).1 := by
      rw [stickRatio_def, stickMax_def, stickMin_def, hpref, tupleStickRatio_def]
    rw [← hnd, hrat_eq]; exact (state d).2.2

/-! ### 2. Greedy Stick-Breaking Characterizations and Universal Ratio Bound -/

/-- For any injective sequence `a` and `2 ≤ n`, the set of remaining sticks
`(circleSticks a n).erase (brokenStick a n)` is nonempty. -/
theorem nonempty_erase_brokenStick {a : ℕ → UnitAddCircle} (ha : Function.Injective a)
    {n : ℕ} (hn : 2 ≤ n) : ((circleSticks a n).erase (brokenStick a n)).Nonempty := by
  have hcard_cs : (circleSticks a n).card = n := by
    rw [circleSticks_def]; exact card_tupleCircleSticks (by omega) (injective_seqPrefix ha n)
  have hcard_er := Finset.card_erase_add_one (brokenStick_mem ha (n := n) (by omega))
  exact Finset.card_pos.mp (by omega)

/-- Equivalence between `IsGreedyStickBreaking` and the longest-remaining-stick condition: at
every step `n ≥ 1` a longest stick is broken, and for `n ≥ 2` each child stick is at most every
remaining stick and at least half of the longest remaining stick. -/
theorem isGreedyStickBreaking_iff_max_remaining (a : ℕ → UnitAddCircle) :
    IsGreedyStickBreaking a ↔
      ∃ ha : Function.Injective a,
        (∀ n ≥ 1, (MeasureTheory.volume (brokenStick a n)).toReal = stickMax a n) ∧
        ∀ (n : ℕ) (hn : 2 ≤ n), ∀ C ∈ childSticks a n,
          (∀ R ∈ (circleSticks a n).erase (brokenStick a n),
            (MeasureTheory.volume C).toReal ≤ (MeasureTheory.volume R).toReal) ∧
          (((circleSticks a n).erase (brokenStick a n)).sup'
            (nonempty_erase_brokenStick ha hn)
            (fun R ↦ (MeasureTheory.volume R).toReal)) / 2 ≤
              (MeasureTheory.volume C).toReal := by
  rw [isGreedyStickBreaking_def]
  constructor
  · rintro ⟨ha, hstep⟩
    refine ⟨ha, fun n hn ↦ (hstep n hn).1, fun n hn C hC ↦ ?_⟩
    have hC_step := (hstep n (by omega)).2 C hC
    refine ⟨fun R hR ↦ (hC_step R hR).1, ?_⟩
    rw [div_le_iff₀ zero_lt_two, Finset.sup'_le_iff]
    exact fun R hR ↦ by linarith [(hC_step R hR).2]
  · rintro ⟨ha, hmax, hrem⟩
    refine ⟨ha, fun n hn ↦ ⟨hmax n hn, fun C hC R hR ↦ ?_⟩⟩
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have hcard1 : (circleSticks a 1).card = 1 := by
        rw [circleSticks_def]; exact card_tupleCircleSticks le_rfl (injective_seqPrefix ha 1)
      have hcard0 : ((circleSticks a 1).erase (brokenStick a 1)).card = 0 := by
        have := Finset.card_erase_add_one (brokenStick_mem ha le_rfl); omega
      rw [Finset.card_eq_zero.mp hcard0] at hR; simp at hR
    · obtain ⟨hle, hsup⟩ := hrem n hn2 C hC
      refine ⟨hle R hR, ?_⟩
      have hR_le := Finset.le_sup' (f := fun T ↦ (MeasureTheory.volume T).toReal) hR
      linarith

/-- Every greedy stick-breaking sequence maintains `stickRatio a n ≤ 2` for all `n ≥ 1`. -/
theorem stickRatio_le_two_of_isGreedyStickBreaking {a : ℕ → UnitAddCircle}
    (ha : IsGreedyStickBreaking a) {n : ℕ} (hn : 1 ≤ n) : stickRatio a n ≤ 2 := by
  have hinj : Function.Injective a := ((isGreedyStickBreaking_def a).mp ha).1
  have hstep := (isGreedyStickBreaking_iff_stickLengths a).mp ha
  rcases eq_or_lt_of_le hn with rfl | hn1
  · rw [stickRatio_one_eq]; norm_num
  rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn2
  · obtain ⟨q₁, _, q₂, _, hq_sum, _, hq_bounds⟩ := hstep 2 (by omega)
    let M := stickMax a 2
    have hM_mem : M ∈ stickLengths a 2 := stickMax_mem (by omega)
    have hcard_er : ((stickLengths a 2).erase M).card = 1 := by
      have := Multiset.card_erase_add_one hM_mem; rw [card_stickLengths] at this; omega
    obtain ⟨r, hr_eq⟩ := Multiset.card_eq_one.mp hcard_er
    have hr_mem : r ∈ (stickLengths a 2).erase M := by simp [hr_eq]
    obtain ⟨hq1_le, hq2_le, _, _⟩ := hq_bounds r hr_mem
    have hlen2 : stickLengths a 2 = M ::ₘ {r} := by
      have hcons := Multiset.cons_erase hM_mem
      rw [hr_eq] at hcons
      exact hcons.symm
    have hr_le_M : r ≤ M := le_stickMax_of_mem (Multiset.mem_of_mem_erase hr_mem)
    have hmin_eq : stickMin a 2 = r := by
      refine stickMin_eq_of_mem_of_ge (by omega) (Multiset.mem_of_mem_erase hr_mem) (fun x hx ↦ ?_)
      rw [hlen2] at hx
      rcases Multiset.mem_cons.mp hx with rfl | hx_s
      · exact hr_le_M
      · rw [Multiset.mem_singleton.mp hx_s]
    rw [stickRatio_def, div_le_iff₀ (stickMin_pos hinj (by omega)), hmin_eq]; linarith
  · let m := n - 1
    have hnm : m + 1 = n := by omega
    obtain ⟨p₁, _, p₂, _, _, hlen_succ, hp_bounds⟩ := hstep m (by omega)
    have hrem_card : ((stickLengths a m).erase (stickMax a m)).card = m - 1 := by
      have := Multiset.card_erase_add_one (stickMax_mem (a := a) (n := m) (by omega))
      rw [card_stickLengths] at this; omega
    have hrem_ne : ((stickLengths a m).erase (stickMax a m)).toFinset.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Multiset.toFinset_eq_empty, ← Multiset.card_eq_zero]
      omega
    let rmax := ((stickLengths a m).erase (stickMax a m)).toFinset.max' hrem_ne
    have hrmax_mem : rmax ∈ (stickLengths a m).erase (stickMax a m) :=
      Multiset.mem_toFinset.mp (Finset.max'_mem _ hrem_ne)
    obtain ⟨hp1_rmax, hp2_rmax, hhalf1, hhalf2⟩ := hp_bounds rmax hrmax_mem
    have hmax_le : stickMax a (m + 1) ≤ rmax := by
      rw [stickMax_le_iff (by omega), hlen_succ]
      intro x hx
      rcases Multiset.mem_add.mp hx with hx_rem | hx_pair
      · exact Finset.le_max' _ x (Multiset.mem_toFinset.mpr hx_rem)
      · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx_pair
        rcases hx_pair with rfl | rfl <;> assumption
    have hmin_ge : rmax / 2 ≤ stickMin a (m + 1) := by
      rw [le_stickMin_iff (by omega), hlen_succ]
      intro x hx
      rcases Multiset.mem_add.mp hx with hx_rem | hx_pair
      · exact hhalf1.trans (hp_bounds x hx_rem).1
      · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx_pair
        rcases hx_pair with rfl | rfl <;> assumption
    rw [← hnm, stickRatio_def, div_le_iff₀ (stickMin_pos hinj (by omega))]; linarith

/-! ### 3. Equal First Break and the Classical van der Corput Sequence -/

/-- The canonical dyadic stick-length multiset after `n` breakpoints (`0` at `n = 0`, and for
`n = 2 ^ k + r` with `0 ≤ r < 2 ^ k`, `2 ^ k - r` sticks of length `(1 / 2) ^ k` and `2 * r`
sticks of length `(1 / 2) ^ (k + 1)`). -/
noncomputable def dyadicStickLengths (n : ℕ) : Multiset ℝ :=
  if n = 0 then 0
  else
    let k := Nat.log 2 n
    let r := n - 2 ^ k
    Multiset.replicate (2 ^ k - r) ((1 / 2 : ℝ) ^ k) +
      Multiset.replicate (2 * r) ((1 / 2 : ℝ) ^ (k + 1))

/-- Unfolding identity for `dyadicStickLengths`. -/
theorem dyadicStickLengths_def (n : ℕ) :
    dyadicStickLengths n =
      if n = 0 then 0
      else
        Multiset.replicate (2 ^ Nat.log 2 n - (n - 2 ^ Nat.log 2 n))
            ((1 / 2 : ℝ) ^ Nat.log 2 n) +
          Multiset.replicate (2 * (n - 2 ^ Nat.log 2 n))
            ((1 / 2 : ℝ) ^ (Nat.log 2 n + 1)) := by rfl

/-- At `n = 0`, `dyadicStickLengths 0` is empty. -/
@[simp]
theorem dyadicStickLengths_zero : dyadicStickLengths 0 = 0 := by rfl

/-- Explicit dyadic decomposition of `dyadicStickLengths (2 ^ k + r)` for `r < 2 ^ k`. -/
theorem dyadicStickLengths_pow_add (k r : ℕ) (hr : r < 2 ^ k) :
    dyadicStickLengths (2 ^ k + r) =
      Multiset.replicate (2 ^ k - r) ((1 / 2 : ℝ) ^ k) +
        Multiset.replicate (2 * r) ((1 / 2 : ℝ) ^ (k + 1)) := by
  have hne : 2 ^ k + r ≠ 0 := by positivity
  have hlog : Nat.log 2 (2 ^ k + r) = k :=
    le_antisymm
      (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow one_lt_two hne).mpr (by rw [pow_succ]; omega)))
      ((Nat.le_log_iff_pow_le one_lt_two hne).mpr (Nat.le_add_right _ _))
  simp [dyadicStickLengths, hlog]

/-- At powers of two `2 ^ k`, `dyadicStickLengths (2 ^ k)` consists of `2 ^ k` equal sticks of
length `(1 / 2) ^ k`. -/
theorem dyadicStickLengths_pow_two (k : ℕ) :
    dyadicStickLengths (2 ^ k) = Multiset.replicate (2 ^ k) ((1 / 2 : ℝ) ^ k) := by
  simpa using dyadicStickLengths_pow_add k 0 (by positivity)

private theorem half_pow_succ_add_self (k : ℕ) :
    (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k := by
  rw [pow_succ]; ring

private theorem dyadicStickLengths_succ (k r : ℕ) (hr : r < 2 ^ k) :
    dyadicStickLengths (2 ^ k + r + 1) =
      (dyadicStickLengths (2 ^ k + r)).erase ((1 / 2 : ℝ) ^ k) +
        {(1 / 2 : ℝ) ^ (k + 1), (1 / 2 : ℝ) ^ (k + 1)} := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 ^ k - r ≠ 0)
  have herase : (dyadicStickLengths (2 ^ k + r)).erase ((1 / 2 : ℝ) ^ k) =
      Multiset.replicate m ((1 / 2 : ℝ) ^ k) +
        Multiset.replicate (2 * r) ((1 / 2 : ℝ) ^ (k + 1)) := by
    rw [dyadicStickLengths_pow_add k r hr, hm, Multiset.replicate_succ, Multiset.cons_add,
      Multiset.erase_cons_head]
  have hrhs : (dyadicStickLengths (2 ^ k + r)).erase ((1 / 2 : ℝ) ^ k) +
      {(1 / 2 : ℝ) ^ (k + 1), (1 / 2 : ℝ) ^ (k + 1)} =
      Multiset.replicate m ((1 / 2 : ℝ) ^ k) +
        Multiset.replicate (2 * r + 2) ((1 / 2 : ℝ) ^ (k + 1)) := by
    rw [herase, show ({(1 / 2 : ℝ) ^ (k + 1), (1 / 2 : ℝ) ^ (k + 1)} : Multiset ℝ) =
      Multiset.replicate 2 ((1 / 2 : ℝ) ^ (k + 1)) from rfl, add_assoc, ← Multiset.replicate_add]
  rw [hrhs]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hr) with hr1 | hr1
  · rw [show 2 ^ k + r + 1 = 2 ^ k + (r + 1) by omega,
      dyadicStickLengths_pow_add k (r + 1) hr1]
    congr 2
    omega
  · have hm0 : m = 0 := by omega
    rw [show 2 ^ k + r + 1 = 2 ^ (k + 1) by rw [pow_succ]; omega,
      dyadicStickLengths_pow_two (k + 1), hm0, Multiset.replicate_zero, zero_add]
    congr 1; rw [pow_succ]; omega

private theorem max_of_dyadicStickLengths {a : ℕ → UnitAddCircle} {k r : ℕ} (hr : r < 2 ^ k)
    (hlen : stickLengths a (2 ^ k + r) = dyadicStickLengths (2 ^ k + r)) :
    stickMax a (2 ^ k + r) = (1 / 2 : ℝ) ^ k := by
  have hn1 : 1 ≤ 2 ^ k + r := by have := Nat.one_le_pow k 2 zero_lt_two; omega
  refine stickMax_eq_of_mem_of_le hn1 ?_ (fun x hx ↦ ?_)
  · rw [hlen, dyadicStickLengths_pow_add k r hr, Multiset.mem_add]
    exact Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
  · rw [hlen, dyadicStickLengths_pow_add k r hr, Multiset.mem_add] at hx
    rcases hx with hx1 | hx2
    · rw [(Multiset.mem_replicate.mp hx1).2]
    · rw [(Multiset.mem_replicate.mp hx2).2, pow_succ]
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]

/-- If a greedy stick-breaking sequence `a` divides the circle into two equal halves on its first
break (`stickLengths a 2 = {1 / 2, 1 / 2}`), then `stickLengths a n = dyadicStickLengths n` for
all `n ≥ 1`. -/
theorem stickLengths_eq_dyadicStickLengths_of_isGreedyStickBreaking {a : ℕ → UnitAddCircle}
    (ha : IsGreedyStickBreaking a) (h2 : stickLengths a 2 = {1 / 2, 1 / 2}) {n : ℕ}
    (hn : 1 ≤ n) : stickLengths a n = dyadicStickLengths n := by
  have hstep := (isGreedyStickBreaking_iff_stickLengths a).mp ha
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hd1 := dyadicStickLengths_pow_two 0
      norm_num at hd1; rw [stickLengths_one_eq, hd1]
    rcases eq_or_lt_of_le (show 1 ≤ m by omega) with rfl | hm1
    · have hd2 := dyadicStickLengths_pow_two 1
      norm_num at hd2; rw [h2, hd2]; rfl
    · have hm_ih : stickLengths a m = dyadicStickLengths m := ih (by omega)
      let k := Nat.log 2 m
      let r := m - 2 ^ k
      have hk_le : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
      have hm_lt : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two m
      have hr_lt : r < 2 ^ k := by rw [pow_succ] at hm_lt; omega
      have hmk : 2 ^ k + r = m := by omega
      have hk_ge1 : 1 ≤ k := by
        by_contra! hk0; have hk_eq0 : k = 0 := by omega
        rw [hk_eq0] at hm_lt; norm_num at hm_lt; omega
      have hmax_m : stickMax a m = (1 / 2 : ℝ) ^ k := by
        rw [← hmk] at hm_ih ⊢; exact max_of_dyadicStickLengths hr_lt hm_ih
      obtain ⟨p₁, _, p₂, _, hp_sum, hlen_succ, hp_bounds⟩ := hstep m (by omega)
      rw [hmax_m] at hp_sum hlen_succ hp_bounds
      rw [hm_ih] at hlen_succ hp_bounds
      obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 ^ k - r ≠ 0)
      have herase : (dyadicStickLengths m).erase ((1 / 2 : ℝ) ^ k) =
          Multiset.replicate u ((1 / 2 : ℝ) ^ k) +
            Multiset.replicate (2 * r) ((1 / 2 : ℝ) ^ (k + 1)) := by
        rw [← hmk, dyadicStickLengths_pow_add k r hr_lt, hu, Multiset.replicate_succ,
          Multiset.cons_add, Multiset.erase_cons_head]
      have hp_eq : p₁ = (1 / 2 : ℝ) ^ (k + 1) ∧ p₂ = (1 / 2 : ℝ) ^ (k + 1) := by
        have hhalf := half_pow_succ_add_self k
        rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
        · have h2k : 2 ≤ 2 ^ k := by
            simpa using Nat.pow_le_pow_right zero_lt_two hk_ge1
          have hmem_rem : (1 / 2 : ℝ) ^ k ∈ (dyadicStickLengths m).erase ((1 / 2 : ℝ) ^ k) := by
            rw [herase, Multiset.mem_add]
            exact Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
          obtain ⟨_, _, h1, h2'⟩ := hp_bounds _ hmem_rem
          have hdiv : (1 / 2 : ℝ) ^ k / 2 = (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
          rw [hdiv] at h1 h2'; exact ⟨by linarith, by linarith⟩
        · have hmem_rem :
              (1 / 2 : ℝ) ^ (k + 1) ∈ (dyadicStickLengths m).erase ((1 / 2 : ℝ) ^ k) := by
            rw [herase, Multiset.mem_add]
            exact Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
          obtain ⟨h1, h2', _, _⟩ := hp_bounds _ hmem_rem
          exact ⟨by linarith, by linarith⟩
      rw [hlen_succ, hp_eq.1, hp_eq.2, ← hmk, ← dyadicStickLengths_succ k r hr_lt]

/-- Real coordinates in `[0, 1)` of the classical base-`2` van der Corput radical-inverse
sequence. -/
noncomputable def vanDerCorputReal (n : ℕ) : ℝ :=
  if n = 0 then 0
  else (((n % 2 : ℕ) : ℝ) + vanDerCorputReal (n / 2)) / 2
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹_›) one_lt_two

/-- Binary recurrence for `vanDerCorputReal` valid for every `n : ℕ`. -/
theorem vanDerCorputReal_def (n : ℕ) :
    vanDerCorputReal n = (((n % 2 : ℕ) : ℝ) + vanDerCorputReal (n / 2)) / 2 := by
  rcases eq_or_ne n 0 with rfl | hn <;> (rw [vanDerCorputReal]; simp [*])

/-- At `n = 0`, `vanDerCorputReal 0 = 0`. -/
@[simp]
theorem vanDerCorputReal_zero : vanDerCorputReal 0 = 0 := by rw [vanDerCorputReal]; simp

/-- Even-index halving identity for `vanDerCorputReal`. -/
theorem vanDerCorputReal_two_mul (m : ℕ) :
    vanDerCorputReal (2 * m) = vanDerCorputReal m / 2 := by
  rw [vanDerCorputReal_def]; simp

/-- Odd-index shifted halving identity for `vanDerCorputReal`. -/
theorem vanDerCorputReal_two_mul_add_one (m : ℕ) :
    vanDerCorputReal (2 * m + 1) = (1 + vanDerCorputReal m) / 2 := by
  rw [vanDerCorputReal_def (2 * m + 1)]
  rw [show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]; norm_num

/-- Every value of `vanDerCorputReal` belongs to `[0, 1)`. -/
theorem vanDerCorputReal_mem_Ico (n : ℕ) : vanDerCorputReal n ∈ Set.Ico (0 : ℝ) 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · obtain ⟨h0, h1⟩ := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) one_lt_two)
      have hrem : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : n % 2 ≤ 1)
      have hrem0 : (0 : ℝ) ≤ ((n % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [vanDerCorputReal_def]; exact ⟨by linarith, by linarith⟩

/-- The classical base-`2` van der Corput sequence projected onto `UnitAddCircle`. -/
noncomputable def vanDerCorputSeq (n : ℕ) : UnitAddCircle :=
  (vanDerCorputReal n : UnitAddCircle)

/-- Unfolding identity for `vanDerCorputSeq`. -/
theorem vanDerCorputSeq_def (n : ℕ) :
    vanDerCorputSeq n = (vanDerCorputReal n : UnitAddCircle) := by rfl

/-- The initial point `vanDerCorputSeq 0` is `0`. -/
@[simp]
theorem vanDerCorputSeq_zero : vanDerCorputSeq 0 = 0 := by simp [vanDerCorputSeq_def]

private def bitRev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (n % 2) * 2 ^ k + bitRev k (n / 2)

private theorem bitRev_lt_pow : ∀ (k n : ℕ), bitRev k n < 2 ^ k
  | 0, _ => by simp [bitRev]
  | k + 1, n => by
    have ih := bitRev_lt_pow k (n / 2)
    have hmul : (n % 2) * 2 ^ k ≤ 2 ^ k := by
      simpa using Nat.mul_le_mul_right (2 ^ k) (by omega : n % 2 ≤ 1)
    dsimp [bitRev]; rw [pow_succ]; omega

private theorem bitRev_inj_lt : ∀ (k : ℕ) {a b : ℕ},
    a < 2 ^ k → b < 2 ^ k → bitRev k a = bitRev k b → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | k + 1, a, b, ha, hb, heq => by
    dsimp [bitRev] at heq
    have ha_lt := bitRev_lt_pow k (a / 2)
    have hb_lt := bitRev_lt_pow k (b / 2)
    have hmod_eq : a % 2 = b % 2 := by
      rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha0 | ha1 <;>
        rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb0 | hb1
      · omega
      · rw [ha0, hb1] at heq; simp at heq; omega
      · rw [ha1, hb0] at heq; simp at heq; omega
      · omega
    rw [hmod_eq] at heq
    have hdiv_eq : a / 2 = b / 2 :=
      bitRev_inj_lt k (by rw [pow_succ] at ha; omega) (by rw [pow_succ] at hb; omega) (by omega)
    omega

private theorem bitRev_div_pow : ∀ (k : ℕ) {n : ℕ},
    n < 2 ^ k → (bitRev k n : ℝ) / (2 : ℝ) ^ k = vanDerCorputReal n
  | 0, n, hn => by
    obtain rfl : n = 0 := Nat.lt_one_iff.mp (by simpa using hn)
    simp [bitRev]
  | k + 1, n, hn => by
    have ih := bitRev_div_pow k (n := n / 2) (by rw [pow_succ] at hn; omega)
    rw [vanDerCorputReal_def, ← ih]; dsimp [bitRev]; push_cast; rw [pow_succ]; field_simp

/-- The van der Corput sequence on `UnitAddCircle` is injective. -/
theorem injective_vanDerCorputSeq : Function.Injective vanDerCorputSeq := by
  intro i j hij
  have hrep : vanDerCorputReal i = vanDerCorputReal j := by
    have := congrArg circleRep hij
    rwa [vanDerCorputSeq_def, vanDerCorputSeq_def,
      circleRep_coe_of_mem_Ico (vanDerCorputReal_mem_Ico i),
      circleRep_coe_of_mem_Ico (vanDerCorputReal_mem_Ico j)] at this
  let k := max i j + 1
  have hik : i < 2 ^ k :=
    (lt_of_le_of_lt (le_max_left i j) (Nat.lt_succ_self _)).trans Nat.lt_two_pow_self
  have hjk : j < 2 ^ k :=
    (lt_of_le_of_lt (le_max_right i j) (Nat.lt_succ_self _)).trans Nat.lt_two_pow_self
  have hdiv : (bitRev k i : ℝ) / (2 : ℝ) ^ k = (bitRev k j : ℝ) / (2 : ℝ) ^ k := by
    rw [bitRev_div_pow k hik, bitRev_div_pow k hjk, hrep]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  exact bitRev_inj_lt k hik hjk (by exact_mod_cast (div_left_inj₀ hpos.ne').mp hdiv)

private theorem stickLengths_vanDerCorputSeq_pow_two (k : ℕ) :
    stickLengths vanDerCorputSeq (2 ^ k) = Multiset.replicate (2 ^ k) ((1 / 2 : ℝ) ^ k) := by
  have hN : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 zero_lt_two
  let x : Fin (2 ^ k) → ℝ := fun j ↦ (j.1 : ℝ) / (2 : ℝ) ^ k
  have hx_mono : Monotone x := fun i j hij ↦
    div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)
  have hx_Ico : ∀ j : Fin (2 ^ k), x j ∈ Set.Ico (0 : ℝ) 1 := fun j ↦
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast j.2)⟩
  have hx_inj : Function.Injective (fun j : Fin (2 ^ k) ↦ (x j : UnitAddCircle)) := fun i j hij ↦ by
    have hrep := congrArg circleRep hij
    rw [circleRep_coe_of_mem_Ico (hx_Ico i), circleRep_coe_of_mem_Ico (hx_Ico j)] at hrep
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    exact Fin.ext (by exact_mod_cast (div_left_inj₀ hpos.ne').mp hrep)
  let f : Fin (2 ^ k) → Fin (2 ^ k) := fun i ↦ ⟨bitRev k i.1, bitRev_lt_pow k i.1⟩
  have hf_inj : Function.Injective f := fun i j h ↦
    Fin.ext (bitRev_inj_lt k i.2 j.2 (congrArg Fin.val h))
  have hf_surj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩).2
  have hrange : Set.range (seqPrefix vanDerCorputSeq (2 ^ k)) =
      Set.range (fun j : Fin (2 ^ k) ↦ (x j : UnitAddCircle)) := by
    ext p; simp only [Set.mem_range, seqPrefix_apply, vanDerCorputSeq_def]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨f i, by dsimp [x, f]; rw [bitRev_div_pow k i.2, hi]⟩,
      fun ⟨j, hj⟩ ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hf_surj j
    exact ⟨i, by dsimp [x, f] at hj; rw [← bitRev_div_pow k i.2, hj]⟩
  rw [stickLengths_def,
    tupleStickLengths_eq_of_range_eq (injective_seqPrefix injective_vanDerCorputSeq _) hx_inj
      hrange,
    tupleStickLengths_of_monotone_Ico hN x hx_mono hx_Ico]
  have hmap_const : ∀ m ∈ (Finset.range (2 ^ k)).val,
      (if hm : m + 1 < 2 ^ k then x ⟨m + 1, hm⟩ - x ⟨m, by omega⟩
       else x ⟨0, hN⟩ + 1 - x ⟨2 ^ k - 1, by omega⟩) = (1 / 2 : ℝ) ^ k := by
    intro m hm
    have hm_lt : m < 2 ^ k := Finset.mem_range.mp hm
    have hpow_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    split_ifs with hm1
    · dsimp [x]; rw [one_div_pow]; push_cast; field_simp; ring
    · dsimp [x]; rw [one_div_pow, Nat.cast_sub hN]; push_cast; field_simp; ring
  rw [Multiset.map_congr rfl hmap_const, Multiset.map_const', Finset.card_val, Finset.card_range]

/-- For every `n ≥ 1`, the stick-length multiset of `vanDerCorputSeq` at step `n` equals
`dyadicStickLengths n`. -/
theorem stickLengths_vanDerCorputSeq {n : ℕ} (hn : 1 ≤ n) :
    stickLengths vanDerCorputSeq n = dyadicStickLengths n := by
  let k := Nat.log 2 n
  have hk_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  suffices h : ∀ r : ℕ, r < 2 ^ k →
      stickLengths vanDerCorputSeq (2 ^ k + r) = dyadicStickLengths (2 ^ k + r) by
    simpa [Nat.add_sub_of_le hk_le] using h (n - 2 ^ k) (by rw [pow_succ] at hn_lt; omega)
  intro r hr
  induction r with
  | zero => simpa [dyadicStickLengths_pow_two k] using stickLengths_vanDerCorputSeq_pow_two k
  | succ r ih =>
    have hr0 : r < 2 ^ k := Nat.lt_of_succ_lt hr
    have hlen_r := ih hr0
    let m := 2 ^ k + r
    have hm1 : 1 ≤ m := by have := Nat.one_le_pow k 2 zero_lt_two; omega
    have hinj_succ :
        Function.Injective (Fin.snoc (seqPrefix vanDerCorputSeq m) (vanDerCorputSeq m)) := by
      rw [← seqPrefix_succ]; exact injective_seqPrefix injective_vanDerCorputSeq (m + 1)
    obtain ⟨L, hL_mem, p₁, _, p₂, _, hsum, hsplit⟩ :=
      exists_split_tupleStickLengths_snoc hm1 hinj_succ
    rw [← stickLengths_def] at hL_mem
    have hlen_succ : stickLengths vanDerCorputSeq (m + 1) =
        (stickLengths vanDerCorputSeq m).erase L + {p₁, p₂} := by
      rw [stickLengths_def, seqPrefix_succ, hsplit, ← stickLengths_def]
    have hmin_next : stickMin vanDerCorputSeq (2 ^ (k + 1)) = (1 / 2 : ℝ) ^ (k + 1) := by
      refine stickMin_eq_of_mem_of_ge (Nat.one_le_pow (k + 1) 2 zero_lt_two) ?_ (fun x hx ↦ ?_)
      · rw [stickLengths_vanDerCorputSeq_pow_two (k + 1)]
        exact Multiset.mem_replicate.mpr ⟨by positivity, rfl⟩
      · rw [stickLengths_vanDerCorputSeq_pow_two (k + 1)] at hx
        rw [(Multiset.mem_replicate.mp hx).2]
    have hmin_ge : (1 / 2 : ℝ) ^ (k + 1) ≤ stickMin vanDerCorputSeq (m + 1) := by
      rw [← hmin_next]
      exact stickMin_antitone_ge vanDerCorputSeq (by omega) (by dsimp [m]; rw [pow_succ]; omega)
    have hp1_ge : (1 / 2 : ℝ) ^ (k + 1) ≤ p₁ :=
      hmin_ge.trans (stickMin_le_of_mem (by rw [hlen_succ]; simp))
    have hp2_ge : (1 / 2 : ℝ) ^ (k + 1) ≤ p₂ :=
      hmin_ge.trans (stickMin_le_of_mem (by rw [hlen_succ]; simp))
    have hL_le : L ≤ (1 / 2 : ℝ) ^ k :=
      max_of_dyadicStickLengths hr0 hlen_r ▸ le_stickMax_of_mem hL_mem
    have hhalf := half_pow_succ_add_self k
    rw [show 2 ^ k + (r + 1) = m + 1 by omega, hlen_succ, hlen_r,
      show L = (1 / 2 : ℝ) ^ k by linarith, show p₁ = (1 / 2 : ℝ) ^ (k + 1) by linarith,
      show p₂ = (1 / 2 : ℝ) ^ (k + 1) by linarith, ← dyadicStickLengths_succ k r hr0]

/-- The classical van der Corput sequence is a greedy stick-breaking sequence. -/
theorem isGreedyStickBreaking_vanDerCorputSeq : IsGreedyStickBreaking vanDerCorputSeq := by
  rw [isGreedyStickBreaking_iff_stickLengths]
  intro n hn
  let k := Nat.log 2 n
  let r := n - 2 ^ k
  have hk_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have hr_lt : r < 2 ^ k := by rw [pow_succ] at hn_lt; omega
  have hnk : 2 ^ k + r = n := by omega
  have hlen_n := stickLengths_vanDerCorputSeq hn
  have hlen_s := stickLengths_vanDerCorputSeq (n := n + 1) (by omega)
  have hmax_n : stickMax vanDerCorputSeq n = (1 / 2 : ℝ) ^ k := by
    rw [← hnk] at hlen_n ⊢; exact max_of_dyadicStickLengths hr_lt hlen_n
  refine ⟨(1 / 2 : ℝ) ^ (k + 1), by positivity, (1 / 2 : ℝ) ^ (k + 1), by positivity,
    (half_pow_succ_add_self k).trans hmax_n.symm, ?_, fun x hx ↦ ?_⟩
  · rw [hlen_s, hlen_n, hmax_n, ← hnk, dyadicStickLengths_succ k r hr_lt]
  · rw [hlen_n, hmax_n, ← hnk, dyadicStickLengths_pow_add k r hr_lt] at hx
    rcases Multiset.mem_add.mp (Multiset.mem_of_mem_erase hx) with hx1 | hx2
    · rw [(Multiset.mem_replicate.mp hx1).2, pow_succ]
      have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rw [(Multiset.mem_replicate.mp hx2).2]
      have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
      exact ⟨le_rfl, le_rfl, by linarith, by linarith⟩

/-- Explicit stick lengths `{1 / 2, 1 / 2}` of `vanDerCorputSeq` at `n = 2`. -/
theorem stickLengths_vanDerCorputSeq_two :
    stickLengths vanDerCorputSeq 2 = {1 / 2, 1 / 2} := by
  have h := stickLengths_vanDerCorputSeq (n := 2) (by omega)
  rw [show (2 : ℕ) = 2 ^ 1 by norm_num, dyadicStickLengths_pow_two 1] at h
  simpa using h

/-- Explicit stick lengths `{1 / 2, 1 / 4, 1 / 4}` of `vanDerCorputSeq` at `n = 3`. -/
theorem stickLengths_vanDerCorputSeq_three :
    stickLengths vanDerCorputSeq 3 = {1 / 2, 1 / 4, 1 / 4} := by
  have h := stickLengths_vanDerCorputSeq (n := 3) (by omega)
  rw [show (3 : ℕ) = 2 ^ 1 + 1 by norm_num, dyadicStickLengths_pow_add 1 1 (by norm_num)] at h
  norm_num [Multiset.replicate] at h; exact h

/-- Explicit stick lengths `{1 / 4, 1 / 4, 1 / 4, 1 / 4}` of `vanDerCorputSeq` at `n = 4`. -/
theorem stickLengths_vanDerCorputSeq_four :
    stickLengths vanDerCorputSeq 4 = {1 / 4, 1 / 4, 1 / 4, 1 / 4} := by
  have h := stickLengths_vanDerCorputSeq (n := 4) (by omega)
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, dyadicStickLengths_pow_two 2] at h
  norm_num [Multiset.replicate] at h; exact h

/-- Every greedy stick-breaking sequence with equal first break `{1 / 2, 1 / 2}` is stick-length
equivalent to `vanDerCorputSeq`. -/
theorem stickLengthEquiv_vanDerCorputSeq_of_isGreedyStickBreaking {a : ℕ → UnitAddCircle}
    (ha : IsGreedyStickBreaking a) (h2 : stickLengths a 2 = {1 / 2, 1 / 2}) :
    StickLengthEquiv a vanDerCorputSeq := by
  rw [stickLengthEquiv_def]
  exact fun n hn ↦ (stickLengths_eq_dyadicStickLengths_of_isGreedyStickBreaking ha h2 hn).trans
    (stickLengths_vanDerCorputSeq hn).symm

/-- At `n = 3`, the stick ratio of `vanDerCorputSeq` first reaches `2`. -/
theorem stickRatio_vanDerCorputSeq_three : stickRatio vanDerCorputSeq 3 = 2 := by
  have hmax : stickMax vanDerCorputSeq 3 = 1 / 2 := by
    refine stickMax_eq_of_mem_of_le (by omega) (by rw [stickLengths_vanDerCorputSeq_three]; simp)
      (fun x hx ↦ ?_)
    rw [stickLengths_vanDerCorputSeq_three] at hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  have hmin : stickMin vanDerCorputSeq 3 = 1 / 4 := by
    refine stickMin_eq_of_mem_of_ge (by omega) (by rw [stickLengths_vanDerCorputSeq_three]; simp)
      (fun x hx ↦ ?_)
    rw [stickLengths_vanDerCorputSeq_three] at hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  rw [stickRatio_def, hmax, hmin]; norm_num

/-- At every power of two `2 ^ k`, all sticks of `vanDerCorputSeq` have equal length `(1 / 2) ^ k`,
so `stickRatio vanDerCorputSeq (2 ^ k) = 1`. -/
theorem stickRatio_vanDerCorputSeq_pow_two (k : ℕ) :
    stickRatio vanDerCorputSeq (2 ^ k) = 1 := by
  have hN : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 zero_lt_two
  have hmax : stickMax vanDerCorputSeq (2 ^ k) = (1 / 2 : ℝ) ^ k := by
    refine stickMax_eq_of_mem_of_le hN ?_ (fun x hx ↦ ?_)
    · rw [stickLengths_vanDerCorputSeq_pow_two k]
      exact Multiset.mem_replicate.mpr ⟨by positivity, rfl⟩
    · rw [stickLengths_vanDerCorputSeq_pow_two k] at hx; rw [(Multiset.mem_replicate.mp hx).2]
  have hmin : stickMin vanDerCorputSeq (2 ^ k) = (1 / 2 : ℝ) ^ k := by
    refine stickMin_eq_of_mem_of_ge hN ?_ (fun x hx ↦ ?_)
    · rw [stickLengths_vanDerCorputSeq_pow_two k]
      exact Multiset.mem_replicate.mpr ⟨by positivity, rfl⟩
    · rw [stickLengths_vanDerCorputSeq_pow_two k] at hx; rw [(Multiset.mem_replicate.mp hx).2]
  rw [stickRatio_def, hmax, hmin, div_self (by positivity)]

/-- At `n = 4`, the pointwise stick ratio of `vanDerCorputSeq` equals `1`. -/
theorem stickRatio_vanDerCorputSeq_four : stickRatio vanDerCorputSeq 4 = 1 := by
  simpa using stickRatio_vanDerCorputSeq_pow_two 2

/-- At `n = 4`, the pointwise stick ratio of `vanDerCorputSeq` is not equal to `2`. -/
theorem stickRatio_vanDerCorputSeq_four_ne_two : stickRatio vanDerCorputSeq 4 ≠ 2 := by
  rw [stickRatio_vanDerCorputSeq_four]; norm_num

/-- Every greedy stick-breaking sequence with equal first break `{1 / 2, 1 / 2}` has pointwise
stick ratio `1` (hence not `2`) at `n = 4`. -/
theorem stickRatio_four_eq_one_of_isGreedyStickBreaking {a : ℕ → UnitAddCircle}
    (ha : IsGreedyStickBreaking a) (h2 : stickLengths a 2 = {1 / 2, 1 / 2}) :
    stickRatio a 4 = 1 := by
  have heq := (stickLengthEquiv_def a vanDerCorputSeq).mp
    (stickLengthEquiv_vanDerCorputSeq_of_isGreedyStickBreaking ha h2) 4 (by omega)
  rw [stickLengths_def, stickLengths_def] at heq
  rw [stickRatio_def, stickMax_def, stickMin_def,
    tupleStickMax_eq_of_tupleStickLengths_eq heq,
    tupleStickMin_eq_of_tupleStickLengths_eq heq,
    ← stickMax_def, ← stickMin_def, ← stickRatio_def, stickRatio_vanDerCorputSeq_four]

/-- For every `n ≥ 3` that is not a power of `2`, the pointwise stick ratio of `vanDerCorputSeq`
equals `2`. -/
theorem stickRatio_vanDerCorputSeq_eq_two {n : ℕ} (hn : 3 ≤ n) (hnpow : ∀ k : ℕ, n ≠ 2 ^ k) :
    stickRatio vanDerCorputSeq n = 2 := by
  let k := Nat.log 2 n
  let r := n - 2 ^ k
  have hk_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have hr_lt : r < 2 ^ k := by rw [pow_succ] at hn_lt; omega
  have hnk : 2 ^ k + r = n := by omega
  have hr_pos : 0 < r := by
    by_contra! hr0; exact hnpow k (by omega)
  have hlen := stickLengths_vanDerCorputSeq (n := n) (by omega)
  have hmax : stickMax vanDerCorputSeq n = (1 / 2 : ℝ) ^ k := by
    rw [← hnk] at hlen ⊢; exact max_of_dyadicStickLengths hr_lt hlen
  have hmin : stickMin vanDerCorputSeq n = (1 / 2 : ℝ) ^ (k + 1) := by
    refine stickMin_eq_of_mem_of_ge (by omega) ?_ (fun x hx ↦ ?_)
    · rw [hlen, ← hnk, dyadicStickLengths_pow_add k r hr_lt, Multiset.mem_add]
      exact Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
    · rw [hlen, ← hnk, dyadicStickLengths_pow_add k r hr_lt, Multiset.mem_add] at hx
      rcases hx with hx1 | hx2
      · rw [(Multiset.mem_replicate.mp hx1).2, pow_succ]
        linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]
      · rw [(Multiset.mem_replicate.mp hx2).2]
  have hpos : (1 / 2 : ℝ) ^ k ≠ 0 := by positivity
  rw [stickRatio_def, hmax, hmin, pow_succ]; field_simp

/-- For all `n ≥ 3`, the cumulative prefix maximum ratio `prefixMaxRatio` of the first `n` points
of `vanDerCorputSeq` equals `2`. -/
theorem prefixMaxRatio_vanDerCorputSeq_eq_two {n : ℕ} (hn : 3 ≤ n) :
    prefixMaxRatio (seqPrefix vanDerCorputSeq n) = 2 := by
  have hpref_rat : ∀ (i : ℕ) (hiN : i ≤ n),
      finStickRatio (seqPrefix vanDerCorputSeq n) i hiN = stickRatio vanDerCorputSeq i := by
    intro i hiN
    have hp : finPrefix (seqPrefix vanDerCorputSeq n) i hiN = seqPrefix vanDerCorputSeq i := by
      ext j; simp
    rw [finStickRatio_def, finStickMax_def, finStickMin_def, stickRatio_def, stickMax_def,
      stickMin_def, hp]
  refine le_antisymm ?_ ?_
  · refine prefixMaxRatio_le_of_forall (by omega) (fun i hi1 hiN ↦ ?_)
    rw [hpref_rat i hiN]
    exact stickRatio_le_two_of_isGreedyStickBreaking isGreedyStickBreaking_vanDerCorputSeq hi1
  · have h3 := le_prefixMaxRatio (seqPrefix vanDerCorputSeq n) (by omega : 1 ≤ 3) hn
    rwa [hpref_rat 3 hn, stickRatio_vanDerCorputSeq_three] at h3

end Papers.arxiv_2610_05067
