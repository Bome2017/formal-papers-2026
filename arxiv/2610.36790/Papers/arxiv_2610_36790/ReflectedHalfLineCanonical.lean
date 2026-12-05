module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Renming Song, Li Wang, "Laws of
   the iterated logarithm for the range of once-reinforced random walk on $\mathbb{Z}$",
   arXiv:2610.36790 (v1), https://arxiv.org/abs/2610.36790v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36790.ReflectedHalfLineWalk

import Mathlib.Data.Finset.Lattice.Fold
import Papers.arxiv_2610_36790.InverseRangeDecomp

/-!
# Canonical Construction of Reflected Once-Reinforced Random Walk on `ℤ₊`

This module proves that `IsReflectedOnceReinforcedWalk` is inhabited for every reinforcement
parameter `c > 0` by time-changing a two-sided once-reinforced random walk `X` on `ℤ` to record
reflected boundary/interior excursions and instantiating the construction on `canonicalORRWWalk`
under `canonicalORRWMeasure c`, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36790.isReflectedOnceReinforcedWalk_of_isOnceReinforcedWalk`: construction
  of a reflected once-reinforced random walk on `ℤ₊` from any two-sided `IsOnceReinforcedWalk`.
* `Papers.arxiv_2610_36790.canonicalReflectedORRWWalk`,
  `Papers.arxiv_2610_36790.isReflectedOnceReinforcedWalk_canonical`: canonical product-space
  realization of `IsReflectedOnceReinforcedWalk` on `(canonicalORRWMeasure c, ℕ → Bool × Bool)`
  for every `c > 0`.

## Source correspondence

* Section 1, Remarks 1.1 and 1.2, and
  Section 2, Remark 2.3 of `arXiv:2610.36790v1`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_36790

/-! ### 1. Cylinder, stopping, and measure decomposition helpers -/

section ReflectedConstruction

private lemma nat_sInf_eq_of_mem_of_lt {S : Set ℕ} {m : ℕ} (hm : m ∈ S) (hmin : ∀ j < m, j ∉ S) :
    sInf S = m :=
  le_antisymm (Nat.sInf_le hm)
    (le_csInf ⟨m, hm⟩ fun j hj ↦ by_contra fun h ↦ hmin j (not_le.mp h) hj)

private lemma nat_sInf_eq_iff_local {S : Set ℕ} {m : ℕ} :
    sInf S = m ↔ (m = 0 ∧ (0 ∈ S ∨ S = ∅)) ∨ (0 < m ∧ m ∈ S ∧ ∀ j < m, j ∉ S) :=
  ⟨fun hs ↦ if hm : m = 0 then Or.inl ⟨hm, S.eq_empty_or_nonempty.elim Or.inr fun h ↦
      Or.inl (by subst hm; exact hs ▸ Nat.sInf_mem h)⟩
    else Or.inr ⟨Nat.pos_of_ne_zero hm, hs ▸ Nat.sInf_mem (by_contra fun he ↦ by
        rw [Set.not_nonempty_iff_eq_empty.mp he, Nat.sInf_empty] at hs; omega),
      fun j _ hjS ↦ absurd (Nat.sInf_le hjS) (by omega)⟩,
   by rintro (⟨rfl, h0 | rfl⟩ | ⟨_, hmS, hmin⟩)
      · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
      · exact Nat.sInf_empty
      · exact nat_sInf_eq_of_mem_of_lt hmS hmin⟩

private lemma measurable_sInf_of_pred_local {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → Prop} (hP : ∀ s : ℕ, MeasurableSet {ω | P s ω}) :
    Measurable (fun ω ↦ sInf {s : ℕ | P s ω}) := measurable_to_countable' fun m ↦ by
  rw [show (fun ω ↦ sInf {s : ℕ | P s ω}) ⁻¹' {m} = if m = 0 then
      {ω | P 0 ω} ∪ ⋂ s : ℕ, {ω | ¬ P s ω}
    else {ω | P m ω} ∩ ⋂ j ∈ Finset.range m, {ω | ¬ P j ω} by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, nat_sInf_eq_iff_local]
    split_ifs with hm0 <;> simp [hm0, Nat.pos_of_ne_zero, Set.eq_empty_iff_forall_notMem]]
  split_ifs
  · exact (hP 0).union (MeasurableSet.iInter fun s ↦ (hP s).compl)
  · exact (hP m).inter (Finset.measurableSet_biInter _ fun j _ ↦ (hP j).compl)

private def cylEvent {Ω : Type*} (X : ℕ → Ω → ℤ) {s : ℕ} (x : Fin (s + 1) → ℤ) : Set Ω :=
  {ω | ∀ j : Fin (s + 1), X j.1 ω = x j}

private def snocInt {s : ℕ} (x : Fin (s + 1) → ℤ) (y : ℤ) : Fin (s + 2) → ℤ := Fin.snoc x y

private def extPath {s : ℕ} (x : Fin (s + 1) → ℤ) (n : ℕ) : ℤ :=
  if hn : n < s + 1 then x ⟨n, hn⟩ else x (Fin.last s)

private lemma extPath_of_lt {s : ℕ} (x : Fin (s + 1) → ℤ) {n : ℕ} (hn : n < s + 1) :
    extPath x n = x ⟨n, hn⟩ := by dsimp only [extPath]; split_ifs; rfl

private lemma measurableSet_cylEvent {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℤ}
    (hX : ∀ n : ℕ, Measurable (X n)) {s : ℕ} (x : Fin (s + 1) → ℤ) :
    MeasurableSet (cylEvent X x) := by
  rw [show cylEvent X x = ⋂ j : Fin (s + 1), X j.1 ⁻¹' {x j} by ext ω; simp [cylEvent]]
  exact MeasurableSet.iInter fun j ↦ hX j.1 (measurableSet_singleton (x j))

private lemma path_congr_le {x₁ x₂ : ℕ → ℤ} {n : ℕ} (h : ∀ j ≤ n, x₁ j = x₂ j) :
    pathMax x₁ n = pathMax x₂ n ∧ pathMin x₁ n = pathMin x₂ n := by
  rw [pathMax_def, pathMax_def, pathMin_def, pathMin_def]
  exact ⟨Finset.sup'_congr Finset.nonempty_range_add_one rfl
      fun j hj ↦ h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
    Finset.inf'_congr Finset.nonempty_range_add_one rfl
      fun j hj ↦ h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩

private lemma sup'_eq_pathMax_extPath {s : ℕ} (x : Fin (s + 1) → ℤ) :
    Finset.univ.sup' Finset.univ_nonempty x = pathMax (extPath x) s := by
  rw [pathMax_def]; exact le_antisymm
    (Finset.sup'_le _ _ fun j _ ↦
      (extPath_of_lt x j.2) ▸ Finset.le_sup' _ (Finset.mem_range.mpr j.2))
    (Finset.sup'_le _ _ fun j hj ↦ (extPath_of_lt x (Finset.mem_range.mp hj)) ▸
      Finset.le_sup' x (Finset.mem_univ _))

private lemma inf'_eq_pathMin_extPath {s : ℕ} (x : Fin (s + 1) → ℤ) :
    Finset.univ.inf' Finset.univ_nonempty x = pathMin (extPath x) s := by
  rw [pathMin_def]; exact le_antisymm
    (Finset.le_inf' _ _ fun j hj ↦ (extPath_of_lt x (Finset.mem_range.mp hj)) ▸
      Finset.inf'_le x (Finset.mem_univ _))
    (Finset.le_inf' _ _ fun j _ ↦
      (extPath_of_lt x j.2) ▸ Finset.inf'_le _ (Finset.mem_range.mpr j.2))

private lemma measureReal_iUnion_disjoint {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] {E : ι → Set Ω}
    (hdisj : Pairwise (Function.onFun Disjoint E)) (hmeas : ∀ a, MeasurableSet (E a)) :
    P.real (⋃ a, E a) = ∑' a, P.real (E a) := by
  rw [Measure.real, measure_iUnion hdisj hmeas,
    ENNReal.tsum_toReal_eq fun a ↦ measure_ne_top P (E a)]; rfl

private lemma measureReal_inter_eq_mul_of_ae_iUnion {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] (P : Measure Ω) [IsProbabilityMeasure P] {A B : Set Ω} {E : ι → Set Ω}
    {q : ℝ} (hB : MeasurableSet B) (hE_meas : ∀ p, MeasurableSet (E p))
    (hE_disj : Pairwise (Function.onFun Disjoint E)) (hae_A : A =ᵐ[P] ⋃ p, E p)
    (hterm : ∀ p, P.real (E p ∩ B) = q * P.real (E p)) : P.real (A ∩ B) = q * P.real A := by
  have hae_AB : A ∩ B =ᵐ[P] ⋃ p, E p ∩ B := hae_A.mono fun ω hω ↦ by
    simp only [Set.mem_inter_iff, Set.mem_iUnion] at hω ⊢; tauto
  have hdisj_EB : Pairwise (Function.onFun Disjoint fun p ↦ E p ∩ B) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp (hE_disj hne) h1.1 h2.1
  calc P.real (A ∩ B) = ∑' p, P.real (E p ∩ B) := by
        rw [measureReal_congr hae_AB,
          measureReal_iUnion_disjoint P hdisj_EB fun p ↦ (hE_meas p).inter hB]
    _ = q * ∑' p, P.real (E p) := by rw [tsum_congr hterm, tsum_mul_left]
    _ = q * P.real A := by
        rw [← measureReal_iUnion_disjoint P hE_disj hE_meas, ← measureReal_congr hae_A]

private def regimePred (bdy : Bool) (x : ℕ → ℤ) (s : ℕ) : Prop :=
  if bdy then x s = pathMax x s ∨ x s = pathMin x s else pathMin x s < x s ∧ x s < pathMax x s

private lemma regimePred_congr {bdy : Bool} {x₁ x₂ : ℕ → ℤ} {s : ℕ} (h : ∀ j ≤ s, x₁ j = x₂ j) :
    regimePred bdy x₁ s ↔ regimePred bdy x₂ s := by
  rcases path_congr_le h with ⟨hM, hm⟩; simp only [regimePred, h s le_rfl, hM, hm]

private noncomputable def nextRegimeTime (bdy : Bool) (x : ℕ → ℤ) (t : ℕ) : ℕ :=
  sInf {s : ℕ | t ≤ s ∧ regimePred bdy x s}

private lemma nextRegimeTime_congr_of_le {bdy : Bool} {x₁ x₂ : ℕ → ℤ} {t s : ℕ}
    (h : ∀ j ≤ s, x₁ j = x₂ j) (hwit : ∃ r ≤ s, t ≤ r ∧ regimePred bdy x₁ r) :
    nextRegimeTime bdy x₁ t = nextRegimeTime bdy x₂ t ∧ nextRegimeTime bdy x₁ t ≤ s := by
  rcases hwit with ⟨r₀, hr₀s, hr₀⟩
  have hm_le : nextRegimeTime bdy x₁ t ≤ s := (Nat.sInf_le hr₀).trans hr₀s
  have hm₂ := (and_congr_right fun _ ↦ regimePred_congr fun j hj ↦ h j (hj.trans hm_le)).mp
    (Nat.sInf_mem (s := {r : ℕ | t ≤ r ∧ regimePred bdy x₁ r}) ⟨r₀, hr₀⟩)
  exact ⟨(nat_sInf_eq_of_mem_of_lt hm₂ fun j hj hj₂ ↦ Nat.not_lt.mpr (Nat.sInf_le
    ((and_congr_right fun _ ↦ regimePred_congr fun k hk ↦ h k (hk.trans (hj.le.trans hm_le))).mpr
      hj₂)) hj).symm, hm_le⟩

private noncomputable def nextGoUp (bdy : Bool) (x : ℕ → ℤ) (t : ℕ) : Bool × ℕ :=
  let τ := nextRegimeTime bdy x t
  (if bdy then if x τ = pathMax x τ then decide (x (τ + 1) = x τ + 1)
    else decide (x (τ + 1) = x τ - 1) else decide (x (τ + 1) = x τ + 1), τ + 1)

private noncomputable def stepReflectedPos (x : ℕ → ℤ) (st : ℤ × ℤ × ℕ) : ℤ × ℤ × ℕ :=
  if st.1 ≤ 0 then (st.1 + 1, max st.2.1 (st.1 + 1), st.2.2)
  else let res := nextGoUp (decide (st.1 = st.2.1)) x st.2.2
    let y' := if res.1 then st.1 + 1 else st.1 - 1; (y', max st.2.1 y', res.2)

/-- Inductive time-change state `(position, runningMax, ambientClock)` extracting a reflected
walk on `ℤ₊` from a two-sided integer walk `x`. -/
noncomputable def reflectedStateFromWalk (x : ℕ → ℤ) : ℕ → ℤ × ℤ × ℕ
  | 0 => (0, 0, 0) | 1 => (1, 1, 1)
  | n + 2 => stepReflectedPos x (reflectedStateFromWalk x (n + 1))

private lemma reflectedStateFromWalk_succ_of_pos (x : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    reflectedStateFromWalk x (n + 1) = stepReflectedPos x (reflectedStateFromWalk x n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0); rfl

private lemma measurable_nextGoUp {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℤ}
    (hX : ∀ n : ℕ, Measurable (X n)) (bdy : Bool) (t : ℕ) :
    Measurable (fun ω ↦ nextGoUp bdy (fun k ↦ X k ω) t) := by
  let τ : Ω → ℕ := fun ω ↦ nextRegimeTime bdy (fun k ↦ X k ω) t
  have hτ : Measurable τ := measurable_sInf_of_pred_local fun s ↦ by
    by_cases hts : t ≤ s
    · cases bdy
      · rw [show {ω | t ≤ s ∧ regimePred false (fun k ↦ X k ω) s} =
            (fun ω ↦ (runningMin X s ω, X s ω)) ⁻¹' {p : ℤ × ℤ | p.1 < p.2} ∩
            (fun ω ↦ (X s ω, runningMax X s ω)) ⁻¹' {p : ℤ × ℤ | p.1 < p.2} by
          ext ω; simp [hts, regimePred, runningMin_def, runningMax_def]]
        exact ((measurable_runningMin hX s).prodMk (hX s) MeasurableSet.of_discrete).inter
          ((hX s).prodMk (measurable_runningMax hX s) MeasurableSet.of_discrete)
      · rw [show {ω | t ≤ s ∧ regimePred true (fun k ↦ X k ω) s} =
            (fun ω ↦ (X s ω, runningMax X s ω)) ⁻¹' {p : ℤ × ℤ | p.1 = p.2} ∪
            (fun ω ↦ (X s ω, runningMin X s ω)) ⁻¹' {p : ℤ × ℤ | p.1 = p.2} by
          ext ω; simp [hts, regimePred, runningMin_def, runningMax_def]]
        exact ((hX s).prodMk (measurable_runningMax hX s) MeasurableSet.of_discrete).union
          ((hX s).prodMk (measurable_runningMin hX s) MeasurableSet.of_discrete)
    · simp [hts]
  have heval : ∀ {g : ℕ → Ω → ℤ}, (∀ s, Measurable (g s)) → Measurable (fun ω ↦ g (τ ω) ω) :=
    fun {g} hg ↦ measurable_to_countable' fun a ↦ by
      rw [show (fun ω ↦ g (τ ω) ω) ⁻¹' {a} = ⋃ s : ℕ, {ω | τ ω = s} ∩ {ω | g s ω = a} by
        ext ω; simp]
      exact MeasurableSet.iUnion fun s ↦
        (hτ (measurableSet_singleton s)).inter (hg s (measurableSet_singleton a))
  have hmaxτ : Measurable (fun ω ↦ pathMax (fun k ↦ X k ω) (τ ω)) := by
    simpa only [runningMax_def] using heval (measurable_runningMax hX)
  exact (Measurable.of_discrete (f := fun p : ℤ × ℤ × ℤ × ℕ ↦
      (if bdy then if p.1 = p.2.2.1 then decide (p.2.1 = p.1 + 1)
        else decide (p.2.1 = p.1 - 1) else decide (p.2.1 = p.1 + 1), p.2.2.2 + 1))).comp
    ((heval hX).prodMk ((heval fun s ↦ hX (s + 1)).prodMk (hmaxτ.prodMk hτ)))

private lemma measurable_reflectedStateFromWalk {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℤ}
    (hX : ∀ n : ℕ, Measurable (X n)) (n : ℕ) :
    Measurable (fun ω ↦ reflectedStateFromWalk (fun k ↦ X k ω) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    rcases n with _ | n
    · exact measurable_const
    · refine measurable_to_countable' fun v ↦ ?_
      rw [show (fun ω ↦ reflectedStateFromWalk (fun k ↦ X k ω) (n + 2)) ⁻¹' {v} =
          ⋃ st : ℤ × ℤ × ℕ, {ω | reflectedStateFromWalk (fun k ↦ X k ω) (n + 1) = st} ∩
            {ω | stepReflectedPos (fun k ↦ X k ω) st = v} by ext ω; simp [reflectedStateFromWalk]]
      refine MeasurableSet.iUnion fun st ↦ (ih (measurableSet_singleton st)).inter ?_
      have hms : Measurable (fun ω ↦ stepReflectedPos (fun k ↦ X k ω) st) := by
        dsimp only [stepReflectedPos]; split_ifs
        · exact measurable_const
        · exact (Measurable.of_discrete (f := fun r : Bool × ℕ ↦
              let y' := if r.1 then st.1 + 1 else st.1 - 1; (y', max st.2.1 y', r.2))).comp
            (measurable_nextGoUp hX (decide (st.1 = st.2.1)) st.2.2)
      exact hms (measurableSet_singleton v)

private lemma ae_interior_infinite_of_isOnceReinforcedWalk {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X) (t : ℕ) :
    ∀ᵐ ω ∂P, ∃ s : ℕ, t ≤ s ∧
      pathMin (fun k ↦ X k ω) s < X s ω ∧ X s ω < pathMax (fun k ↦ X k ω) s := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hcpos := hX.pos_param; let k₀ : ℕ := max t 2
  have hprob1 : ∀ k : ℕ, 1 ≤ k →
      P (rangeIncrement X k ⁻¹' {1}) = ENNReal.ofReal (1 / (1 + c)) := fun k hk ↦ by
    rw [(hX.identDistrib_rangeIncrement hk).measure_mem_eq (measurableSet_singleton 1),
      ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    change ENNReal.ofReal ((orrwExcursionMeasure c).real {ξ | excursionRep k ξ = 1}) = _
    rw [real_excursionRep_eq_qStay hcpos hk 1, qStay_one]; simp
  have hle_pow : ∀ N : ℕ, P.real {ω | ∀ k ≥ k₀, rangeIncrement X k ω = 1} ≤ (1 / (1 + c)) ^ N :=
    fun N ↦ (measureReal_mono (s₁ := {ω | ∀ k ≥ k₀, rangeIncrement X k ω = 1}) (fun ω hω ↦
      Set.mem_iInter₂.mpr fun (i : ℕ) (hi : i ∈ Finset.Ico (k₀ - 1) (k₀ - 1 + N)) ↦
        hω (i + 1) (by simp only [Finset.mem_Ico] at hi; omega)) (measure_ne_top P _)).trans_eq
      (by
        rw [Measure.real, hX.iIndepFun_rangeIncrement_succ.measure_inter_preimage_eq_mul
          (Finset.Ico (k₀ - 1) (k₀ - 1 + N)) (sets := fun _ ↦ {1})
          (fun _ _ ↦ measurableSet_singleton 1),
          Finset.prod_congr rfl fun i _ ↦ hprob1 (i + 1) (by omega), Finset.prod_const,
          Nat.card_Ico, show k₀ - 1 + N - (k₀ - 1) = N by omega, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by positivity)])
  have hnull : P {ω | ∀ k ≥ k₀, rangeIncrement X k ω = 1} = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm (ge_of_tendsto
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by rw [div_lt_one (by linarith)]; linarith))
      (Eventually.of_forall hle_pow)) measureReal_nonneg) |>.resolve_right (measure_ne_top P _)
  have hae_ex : ∀ᵐ ω ∂P, ∃ k ≥ k₀, rangeIncrement X k ω ≠ 1 := by
    rw [ae_iff]; convert hnull using 2; ext ω; simp
  filter_upwards [hX.ae_isNearestNeighborPath, hX.ae_forall_exists_rangeWalk,
    hX.ae_one_le_rangeIncrement, hae_ex] with ω hnn hwit hone ⟨k, hk, hne⟩
  have hge2 : 2 ≤ rangeIncrement X k ω := by have := hone k; omega
  let s₀ := invRange X k ω
  have hw_k : ∃ n, pathRange (fun j ↦ X j ω) n = k := by simpa only [rangeWalk_def] using hwit k
  have hr_s₀ : pathRange (fun j ↦ X j ω) s₀ = k := by
    change pathRange (fun j ↦ X j ω) (invRange X k ω) = k
    rw [invRange_def]; exact hnn.pathRange_pathInvRange hw_k
  have hr_s1 : pathRange (fun j ↦ X j ω) (s₀ + 1) = k := by
    have hlt1 : pathRange (fun j ↦ X j ω) (s₀ + 1) < k + 1 := by
      by_contra hge; push Not at hge
      have hle : invRange X (k + 1) ω ≤ s₀ + 1 := by
        rw [invRange_def]
        exact (hnn.pathInvRange_le_iff (by simpa [rangeWalk_def] using hwit _)).mpr hge
      rw [rangeIncrement_def] at hge2; change invRange X (k + 1) ω - s₀ ≥ 2 at hge2; omega
    have := hr_s₀ ▸ monotone_pathRange (fun j ↦ X j ω) (Nat.le_add_right s₀ 1); omega
  have hbdy := hnn.at_boundary_of_pathInvRange (by omega : 1 ≤ k) hw_k
  rw [← invRange_def] at hbdy
  change X s₀ ω = pathMax (fun j ↦ X j ω) s₀ ∨ X s₀ ω = pathMin (fun j ↦ X j ω) s₀ at hbdy
  have hk_s₀ : k ≤ s₀ := by
    change k ≤ invRange X k ω; rw [invRange_def]; exact hnn.le_pathInvRange hw_k
  have := monotone_pathMax (fun j ↦ X j ω) (Nat.le_add_right s₀ 1)
  have := antitone_pathMin (fun j ↦ X j ω) (Nat.le_add_right s₀ 1)
  have := coe_pathRange (fun j ↦ X j ω) s₀; have := coe_pathRange (fun j ↦ X j ω) (s₀ + 1)
  have hM1 : pathMax (fun j ↦ X j ω) (s₀ + 1) = pathMax (fun j ↦ X j ω) s₀ := by omega
  have hm1 : pathMin (fun j ↦ X j ω) (s₀ + 1) = pathMin (fun j ↦ X j ω) s₀ := by omega
  refine ⟨s₀ + 1, by omega, ?_⟩
  have := le_pathMax (x := fun j ↦ X j ω) (n := s₀ + 1) le_rfl
  have := pathMin_le (x := fun j ↦ X j ω) (n := s₀ + 1) le_rfl
  rcases hnn.step s₀ with hstep | hstep <;> rcases hbdy with hM | hm <;> rw [hM1, hm1] <;> omega

private lemma reflectedStateFromWalk_congr_le {x₁ x₂ : ℕ → ℤ} {n s : ℕ}
    (hx : ∀ r ≤ s, x₁ r = x₂ r)
    (hbound : ∀ k < n, 1 ≤ k → 0 < (reflectedStateFromWalk x₁ k).1 →
      let st := reflectedStateFromWalk x₁ k
      ∃ r, st.2.2 ≤ r ∧ r + 1 ≤ s ∧ regimePred (decide (st.1 = st.2.1)) x₁ r) :
    ∀ k ≤ n, reflectedStateFromWalk x₁ k = reflectedStateFromWalk x₂ k := fun k hk ↦ by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases k with _ | k
    · rfl
    · have hk_lt : k + 1 < n := by omega
      rw [reflectedStateFromWalk_succ_of_pos x₁ (by omega),
        reflectedStateFromWalk_succ_of_pos x₂ (by omega), ← ih hk_lt.le]
      set st := reflectedStateFromWalk x₁ (k + 1)
      by_cases hst0 : st.1 ≤ 0
      · dsimp only [stepReflectedPos]; simp only [hst0, ↓reduceIte]
      · rcases hbound (k + 1) hk_lt (by omega) (Int.not_le.mp hst0) with ⟨r, htr, hrs, hreg⟩
        set bdy := decide (st.1 = st.2.1)
        rcases nextRegimeTime_congr_of_le (bdy := bdy) hx ⟨r, by omega, htr, hreg⟩ with
          ⟨hτ_eq, hτ_le⟩
        have hτ1 : nextRegimeTime bdy x₁ st.2.2 + 1 ≤ s := Nat.add_le_of_le_sub (by omega)
          ((Nat.sInf_le (⟨htr, hreg⟩ : r ∈ {u | st.2.2 ≤ u ∧ regimePred bdy x₁ u})).trans
            (by omega))
        rcases path_congr_le fun j hj ↦ hx j (hj.trans hτ_le) with ⟨hMτ, _⟩
        dsimp only [stepReflectedPos]
        rw [show nextGoUp bdy x₁ st.2.2 = nextGoUp bdy x₂ st.2.2 by
          dsimp only [nextGoUp]; rw [← hτ_eq, hx _ hτ_le, hMτ, hx _ hτ1]]

private def IsGoodWalkPrefix {n : ℕ} (y : Fin (n + 1) → ℤ) (s : ℕ) (v : Fin (s + 1) → ℤ) : Prop :=
  let x := extPath v; let bdy := decide (y (Fin.last n) = Finset.univ.sup' Finset.univ_nonempty y)
  (∀ k < n, 1 ≤ k → 0 < (reflectedStateFromWalk x k).1 →
    let st := reflectedStateFromWalk x k
    ∃ r, st.2.2 ≤ r ∧ r + 1 ≤ s ∧ regimePred (decide (st.1 = st.2.1)) x r) ∧
    (∀ j : Fin (n + 1), (reflectedStateFromWalk x j.1).1 = y j) ∧
    (reflectedStateFromWalk x n).2.2 ≤ s ∧ regimePred bdy x s ∧
    nextRegimeTime bdy x (reflectedStateFromWalk x n).2.2 = s

private lemma goodWalkPrefix_of_walk {n s : ℕ} {y : Fin (n + 1) → ℤ} {x' : ℕ → ℤ}
    (hreg_all : ∀ (b : Bool) (t : ℕ), ∃ r : ℕ, t ≤ r ∧ regimePred b x' r)
    (hωE : ∀ j : Fin (n + 1), (reflectedStateFromWalk x' j.1).1 = y j)
    (hs_def : s = nextRegimeTime
      (decide (y (Fin.last n) = Finset.univ.sup' Finset.univ_nonempty y)) x'
      (reflectedStateFromWalk x' n).2.2) :
    IsGoodWalkPrefix y s (fun j : Fin (s + 1) ↦ x' j.1) := by
  let v : Fin (s + 1) → ℤ := fun j ↦ x' j.1
  have hagree : ∀ r ≤ s, x' r = extPath v r := fun r hr ↦ by simp [extPath, Nat.lt_succ_of_le hr, v]
  have hmem_of : ∀ (b : Bool) (t : ℕ),
      t ≤ nextRegimeTime b x' t ∧ regimePred b x' (nextRegimeTime b x' t) :=
    fun b t ↦ Nat.sInf_mem (s := {r : ℕ | t ≤ r ∧ regimePred b x' r}) (hreg_all b t)
  have hmono_t : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
      (reflectedStateFromWalk x' k₁).2.2 ≤ (reflectedStateFromWalk x' k₂).2.2 := fun k₁ k₂ hk ↦ by
    induction hk with
    | refl => exact le_rfl
    | @step k _ ih =>
      refine ih.trans ?_; rcases k with _ | k
      · simp [reflectedStateFromWalk]
      · rw [reflectedStateFromWalk_succ_of_pos _ (by omega : 1 ≤ k + 1)]
        dsimp only [stepReflectedPos]; split_ifs
        · exact le_rfl
        · exact (hmem_of _ _).1.trans (Nat.le_succ _)
        · exact (hmem_of _ _).1.trans (Nat.le_succ _)
  let bdy := decide (y (Fin.last n) = Finset.univ.sup' Finset.univ_nonempty y)
  have hmem_s : (reflectedStateFromWalk x' n).2.2 ≤ s ∧ regimePred bdy x' s :=
    hs_def ▸ hmem_of bdy (reflectedStateFromWalk x' n).2.2
  have hbound : ∀ k < n, 1 ≤ k → 0 < (reflectedStateFromWalk x' k).1 →
      let st := reflectedStateFromWalk x' k
      ∃ r, st.2.2 ≤ r ∧ r + 1 ≤ s ∧ regimePred (decide (st.1 = st.2.1)) x' r := by
    intro k hk hk1 hpos st
    have hst_succ := (hmono_t (k + 1) n hk).trans hmem_s.1
    rw [reflectedStateFromWalk_succ_of_pos x' hk1, stepReflectedPos,
      ite_eq_right_iff.mpr fun h ↦ by omega] at hst_succ
    have hmem := hmem_of (decide (st.1 = st.2.1)) st.2.2; exact ⟨_, hmem.1, hst_succ, hmem.2⟩
  have h_states := reflectedStateFromWalk_congr_le hagree hbound
  refine ⟨fun k hk hk1 hpos ↦ ?_, fun j ↦ (h_states j.1 (Nat.lt_succ_iff.mp j.2)).symm ▸ hωE j,
    (h_states n le_rfl).symm ▸ hmem_s.1, (regimePred_congr fun j hj ↦ hagree j hj).mp hmem_s.2, ?_⟩
  · rw [← h_states k hk.le] at hpos ⊢
    rcases hbound k hk hk1 hpos with ⟨r, htr, hrs, hreg⟩
    exact ⟨r, htr, hrs, (regimePred_congr fun j hj ↦ hagree j (hj.trans (by omega))).mp hreg⟩
  · rw [← h_states n le_rfl]
    exact (nextRegimeTime_congr_of_le (bdy := bdy) hagree
      ⟨s, le_rfl, hmem_s⟩).1.symm.trans hs_def.symm

/-- Given any two-sided once-reinforced random walk `X` on `ℤ`, time-changing the excursion clock
while reflecting at `0` produces a reflected once-reinforced random walk on `ℤ₊`. -/
theorem isReflectedOnceReinforcedWalk_of_isOnceReinforcedWalk {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X) :
    IsReflectedOnceReinforcedWalk P c (fun n ω ↦ (reflectedStateFromWalk (fun k ↦ X k ω) n).1) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Y : ℕ → Ω → ℤ := fun n ω ↦ (reflectedStateFromWalk (fun k ↦ X k ω) n).1
  have hY_meas : ∀ n : ℕ, Measurable (Y n) := fun n ↦
    measurable_fst.comp (measurable_reflectedStateFromWalk hX.measurable_walk n)
  have hstep_pm : ∀ (x' : ℕ → ℤ) (st : ℤ × ℤ × ℕ),
      (stepReflectedPos x' st).1 = st.1 + 1 ∨ (stepReflectedPos x' st).1 = st.1 - 1 :=
    fun x' st ↦ by dsimp [stepReflectedPos]; split_ifs <;> simp
  have hae_reg : ∀ bdy : Bool, ∀ᵐ ω ∂P, ∀ t : ℕ, ∃ s : ℕ, t ≤ s ∧
      regimePred bdy (fun k ↦ X k ω) s := fun bdy ↦ bdy.rec
    (ae_all_iff.mpr (ae_interior_infinite_of_isOnceReinforcedWalk hX))
    (by
      filter_upwards [hX.ae_isNearestNeighborPath, hX.ae_forall_exists_rangeWalk] with ω hnn hwit t
      let k := pathRange (fun j ↦ X j ω) t + 1
      have hw_k : ∃ m, pathRange (fun j ↦ X j ω) m = k := by simpa [rangeWalk_def] using hwit k
      have hlt : t < pathInvRange (fun j ↦ X j ω) k := by
        by_contra hle; push Not at hle
        have := monotone_pathRange (fun j ↦ X j ω) hle
        rw [hnn.pathRange_pathInvRange hw_k] at this; omega
      exact ⟨_, hlt.le, hnn.at_boundary_of_pathInvRange (by omega : 1 ≤ k) hw_k⟩)
  have h_transUp : ∀ (n : ℕ) (_ : 1 ≤ n) (y : Fin (n + 1) → ℤ),
      let E := {ω | ∀ j : Fin (n + 1), Y j.1 ω = y j}
      P.real (E ∩ {ω | Y (n + 1) ω = y (Fin.last n) + 1}) = reflectedORRWUpProb c y * P.real E := by
    intro n hn y E
    by_cases hy0 : y (Fin.last n) ≤ 0
    · have hsub : E ∩ {ω | Y (n + 1) ω = y (Fin.last n) + 1} = E :=
        Set.inter_eq_left.mpr fun ω hωE ↦ by
          have hlast : (reflectedStateFromWalk (fun k ↦ X k ω) n).1 = y (Fin.last n) :=
            hωE (Fin.last n)
          change (reflectedStateFromWalk _ _).1 = _
          rw [reflectedStateFromWalk_succ_of_pos _ hn, stepReflectedPos,
            ite_eq_left_iff.mpr fun h ↦ absurd (hlast.symm ▸ hy0) h]; exact congrArg (· + 1) hlast
      rw [hsub, reflectedORRWUpProb_def]; dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hy0 h, one_mul]
    · let M_y := Finset.univ.sup' Finset.univ_nonempty y; let bdy := decide (y (Fin.last n) = M_y)
      have hp_eq : reflectedORRWUpProb c y = if bdy then 1 / (1 + c) else 1 / 2 := by
        rw [reflectedORRWUpProb_def]; dsimp only [bdy, M_y]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy0]
        by_cases hM : y (Fin.last n) = Finset.univ.sup' Finset.univ_nonempty y <;> simp [hM]
      rw [hp_eq]; let B : Set Ω := {ω | Y (n + 1) ω = y (Fin.last n) + 1}
      let Idx := Σ s : {s : ℕ // 1 ≤ s}, {v : Fin (s.1 + 1) → ℤ // IsGoodWalkPrefix y s.1 v}
      let C : Idx → Set Ω := fun q ↦ cylEvent X q.2.1
      have hcongr_v : ∀ {s : ℕ} {v : Fin (s + 1) → ℤ} (hv : IsGoodWalkPrefix y s v) {ω : Ω},
          ω ∈ cylEvent X v → ∀ k ≤ n, reflectedStateFromWalk (fun r ↦ X r ω) k =
            reflectedStateFromWalk (extPath v) k := fun {s v} hv {ω} hω k hk ↦
        (reflectedStateFromWalk_congr_le (fun r hr ↦
          ((extPath_of_lt v (Nat.lt_succ_of_le hr)).symm ▸ hω ⟨r, Nat.lt_succ_of_le hr⟩).symm)
          hv.1 k hk).symm
      have hC_exit : ∀ (q : Idx) {ω}, ω ∈ C q →
          nextRegimeTime bdy (fun r ↦ X r ω) (reflectedStateFromWalk (fun r ↦ X r ω) n).2.2 =
            q.1.1 := fun ⟨⟨s, _⟩, ⟨v, hv⟩⟩ ω hω ↦ by
        rw [hcongr_v hv hω n le_rfl]
        exact (nextRegimeTime_congr_of_le (bdy := bdy) (fun r hr ↦
          (extPath_of_lt v (Nat.lt_succ_of_le hr)).trans (hω ⟨r, Nat.lt_succ_of_le hr⟩).symm)
          ⟨s, le_rfl, hv.2.2.1, hv.2.2.2.1⟩).1.symm.trans hv.2.2.2.2
      have hC_disj : Pairwise (Function.onFun Disjoint C) := fun ⟨⟨s₁, hs₁⟩, ⟨v₁, hv₁⟩⟩
          ⟨⟨s₂, hs₂⟩, ⟨v₂, hv₂⟩⟩ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (by
        have hs_eq : s₁ = s₂ := (hC_exit _ h1).symm.trans (hC_exit _ h2); subst hs_eq
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j ↦ (h1 j).symm.trans (h2 j)))))
      have hC_sub_E : ∀ (q : Idx) {ω}, ω ∈ C q → ω ∈ E := fun ⟨⟨s, _⟩, ⟨v, hv⟩⟩ {ω} hω j ↦ by
        change (reflectedStateFromWalk (fun r ↦ X r ω) j.1).1 = y j
        rw [hcongr_v hv hω j.1 (Nat.lt_succ_iff.mp j.2)]; exact hv.2.1 j
      have hae_E : E =ᵐ[P] ⋃ q : Idx, C q := by
        filter_upwards [hae_reg true, hae_reg false] with ω hbdy hint
        have hreg_all : ∀ (b : Bool) (t : ℕ), ∃ s : ℕ, t ≤ s ∧
            regimePred b (fun k ↦ X k ω) s := fun b t ↦ b.rec (hint t) (hbdy t)
        simp only [Set.mem_iUnion]; refine ⟨fun hωE ↦ ?_, fun ⟨q, hωq⟩ ↦ hC_sub_E q hωq⟩
        let tn := (reflectedStateFromWalk (fun r ↦ X r ω) n).2.2
        have hts := (Nat.sInf_mem (s := {r : ℕ | tn ≤ r ∧ regimePred bdy (fun k ↦ X k ω) r})
          (hreg_all bdy tn)).1
        have h1tn : 1 ≤ tn := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
          suffices h : ∀ k : ℕ, 1 ≤ (reflectedStateFromWalk (fun r ↦ X r ω) (k + 1)).2.2 from h m
          intro k; induction k with
          | zero => simp [reflectedStateFromWalk]
          | succ k ih =>
            rw [reflectedStateFromWalk_succ_of_pos _ (by omega)]; dsimp only [stepReflectedPos]
            split_ifs <;> first | exact ih | (dsimp only [nextGoUp]; exact Nat.le_add_left _ _)
        exact ⟨⟨⟨_, h1tn.trans hts⟩, ⟨_, goodWalkPrefix_of_walk hreg_all hωE rfl⟩⟩, fun _ ↦ rfl⟩
      have hterm : ∀ q : Idx,
          P.real (C q ∩ B) = (if bdy then 1 / (1 + c) else 1 / 2) * P.real (C q) := by
        rintro ⟨⟨s, hs⟩, ⟨v, hv⟩⟩
        have hmax_st : ∀ (x' : ℕ → ℤ) (k : ℕ), (reflectedStateFromWalk x' k).2.1 =
            pathMax (fun j ↦ (reflectedStateFromWalk x' j).1) k := fun x' k ↦ by
          induction k with
          | zero => rw [pathMax_zero]; rfl
          | succ k ih =>
            rw [pathMax_succ, ← ih]; rcases k with _ | k
            · rfl
            · rw [reflectedStateFromWalk_succ_of_pos _ (by omega), stepReflectedPos]
              split_ifs <;> rfl
        have h_step_iff : ∀ {ω'}, ω' ∈ C ⟨⟨s, hs⟩, ⟨v, hv⟩⟩ →
            (Y (n + 1) ω' = y (Fin.last n) + 1 ↔ (nextGoUp bdy (fun r ↦ X r ω')
              (reflectedStateFromWalk (fun r ↦ X r ω') n).2.2).1 = true) := fun {ω'} hω' ↦ by
          have hM_eq : (reflectedStateFromWalk (fun r ↦ X r ω') n).2.1 = M_y := by
            rw [hmax_st, pathMax_def]; refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ ?_)
              (Finset.sup'_le _ _ fun j _ ↦ ?_)
            · change Y j ω' ≤ M_y; rw [hC_sub_E _ hω' ⟨j, Finset.mem_range.mp hj⟩]
              exact Finset.le_sup' y (Finset.mem_univ _)
            · rw [← hC_sub_E _ hω' j]
              exact Finset.le_sup' (fun k ↦ Y k ω') (Finset.mem_range.mpr j.2)
          have hlast : (reflectedStateFromWalk (fun r ↦ X r ω') n).1 = y (Fin.last n) :=
            hC_sub_E _ hω' (Fin.last n)
          dsimp only [Y]; rw [reflectedStateFromWalk_succ_of_pos _ hn, stepReflectedPos,
            ite_eq_right_iff.mpr fun h ↦ absurd (hlast ▸ h) hy0]
          dsimp only; rw [show decide ((reflectedStateFromWalk (fun r ↦ X r ω') n).1 =
            (reflectedStateFromWalk (fun r ↦ X r ω') n).2.1) = bdy by rw [hlast, hM_eq], hlast]
          cases (nextGoUp bdy (fun r ↦ X r ω') (reflectedStateFromWalk (fun r ↦ X r ω') n).2.2).1
            <;> simp; omega
        have h_trans_dir : ∀ (dir : Bool) (prob : ℝ),
            (∀ {ω}, ω ∈ cylEvent X v → (Y (n + 1) ω = y (Fin.last n) + 1 ↔
              X (s + 1) ω = if dir then v (Fin.last s) + 1 else v (Fin.last s) - 1)) →
            (if dir then orrwUpProb c v else 1 - orrwUpProb c v) = prob →
            P.real (cylEvent X v ∩ B) = prob * P.real (cylEvent X v) := fun dir prob heqv hpr ↦ by
          rw [show cylEvent X v ∩ B = cylEvent X v ∩ {ω | X (s + 1) ω =
              if dir then v (Fin.last s) + 1 else v (Fin.last s) - 1} by
            ext ω; exact and_congr_right fun hωv ↦ heqv hωv]
          cases dir
          · simp only [Bool.false_eq_true, ↓reduceIte] at hpr ⊢
            change P.real ({ω | ∀ j : Fin (s + 1), X j.1 ω = v j} ∩
              {ω | X (s + 1) ω = v (Fin.last s) - 1}) = prob * P.real (cylEvent X v)
            rw [hX.trans_down s hs v, hpr]; rfl
          · simp only [↓reduceIte] at hpr ⊢
            change P.real ({ω | ∀ j : Fin (s + 1), X j.1 ω = v j} ∩
              {ω | X (s + 1) ω = v (Fin.last s) + 1}) = prob * P.real (cylEvent X v)
            rw [hX.trans_up s hs v, hpr]; rfl
        have hcongr_M : ∀ {ω}, ω ∈ cylEvent X v →
            pathMax (fun r ↦ X r ω) s = Finset.univ.sup' Finset.univ_nonempty v := fun {ω} hωv ↦
          (path_congr_le fun r hr ↦ (extPath_of_lt v (Nat.lt_succ_of_le hr)).symm ▸
            hωv ⟨r, Nat.lt_succ_of_le hr⟩).1.trans (sup'_eq_pathMax_extPath v).symm
        have h_next : ∀ (b : Bool) {ω} (hωv : ω ∈ cylEvent X v) (hex : bdy = b),
            ((nextGoUp bdy (fun r ↦ X r ω) (reflectedStateFromWalk (fun r ↦ X r ω) n).2.2).1 =
              true) ↔ (if b then (if X s ω = pathMax (fun r ↦ X r ω) s
                then X (s + 1) ω = v (Fin.last s) + 1 else X (s + 1) ω = v (Fin.last s) - 1)
              else X (s + 1) ω = v (Fin.last s) + 1) := fun b {ω} hωv hex ↦ by
          dsimp only [nextGoUp]; rw [hC_exit ⟨⟨s, hs⟩, ⟨v, hv⟩⟩ hωv, hex]
          have hxs : X s ω = v (Fin.last s) := hωv (Fin.last s)
          cases b <;> [simp [hxs]; (dsimp only [↓reduceIte]; split_ifs <;> simp [hxs])]
        have hreg_v : regimePred bdy (extPath v) s := hv.2.2.2.1
        by_cases hM : y (Fin.last n) = M_y
        · have hbdy_t : bdy = true := decide_eq_true hM; simp only [hbdy_t, ↓reduceIte]
          have hv_bdy : v (Fin.last s) = Finset.univ.sup' Finset.univ_nonempty v ∨
              v (Fin.last s) = Finset.univ.inf' Finset.univ_nonempty v := by
            have hls : extPath v s = v (Fin.last s) := extPath_of_lt v (Nat.lt_succ_self s)
            rw [sup'_eq_pathMax_extPath, inf'_eq_pathMin_extPath, ← hls]
            simpa [regimePred, hbdy_t] using hreg_v
          by_cases hv_max : v (Fin.last s) = Finset.univ.sup' Finset.univ_nonempty v
          · exact h_trans_dir true _ (fun {ω} hωv ↦ by
              have hX_max : X s ω = pathMax (fun r ↦ X r ω) s :=
                (hωv (Fin.last s)).trans (hv_max.trans (hcongr_M hωv).symm)
              simp [h_step_iff hωv, h_next true hωv hbdy_t, hX_max])
              (by simp [orrwUpProb_def, hv_max])
          · refine h_trans_dir false _ (fun {ω} hωv ↦ by
              have hX_nmax : X s ω ≠ pathMax (fun r ↦ X r ω) s :=
                (hωv (Fin.last s)).symm ▸ (hcongr_M hωv).symm ▸ hv_max
              simp [h_step_iff hωv, h_next true hωv hbdy_t, hX_nmax]) ?_
            simp only [Bool.false_eq_true, ↓reduceIte]; rw [orrwUpProb_def]; dsimp only
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv_max,
              ite_eq_left_iff.mpr fun h ↦ absurd (hv_bdy.resolve_left hv_max) h]
            have hc1 : 1 + c ≠ 0 := by linarith [hX.pos_param]
            field_simp; ring
        · have hbdy_f : bdy = false := decide_eq_false hM
          simp only [hbdy_f, Bool.false_eq_true, ↓reduceIte]
          have hv_int : Finset.univ.inf' Finset.univ_nonempty v < v (Fin.last s) ∧
              v (Fin.last s) < Finset.univ.sup' Finset.univ_nonempty v := by
            have hls : extPath v s = v (Fin.last s) := extPath_of_lt v (Nat.lt_succ_self s)
            rw [sup'_eq_pathMax_extPath, inf'_eq_pathMin_extPath, ← hls]
            simpa [regimePred, hbdy_f] using hreg_v
          refine h_trans_dir true _
            (fun {ω} hωv ↦ by simp [h_step_iff hωv, h_next false hωv hbdy_f]) ?_
          simp only [↓reduceIte]; rw [orrwUpProb_def]; dsimp only
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv_int.2.ne,
            ite_eq_right_iff.mpr fun h ↦ absurd h hv_int.1.ne']
      exact measureReal_inter_eq_mul_of_ae_iUnion P (A := E) (B := B) (E := C)
        (hY_meas (n + 1) (measurableSet_singleton _))
        (fun q ↦ measurableSet_cylEvent hX.measurable_walk q.2.1) hC_disj hae_E hterm
  refine ⟨hX.pos_param, hY_meas, Eventually.of_forall fun _ ↦ rfl,
    by rw [show {ω | Y 1 ω = 1} = Set.univ by ext ω; simp [Y, reflectedStateFromWalk],
      probReal_univ],
    by rw [show {ω | Y 1 ω ≠ 1} = ∅ by ext ω; simp [Y, reflectedStateFromWalk], measure_empty],
    h_transUp, fun n hn y ↦ ?_, fun n hn y z hz1 hz2 ↦ ?_⟩
  · dsimp only
    let E : Set Ω := {ω | ∀ j : Fin (n + 1), Y j.1 ω = y j}
    let B₁ : Set Ω := {ω | Y (n + 1) ω = y (Fin.last n) + 1}
    let B₂ : Set Ω := {ω | Y (n + 1) ω = y (Fin.last n) - 1}
    have hdisj : Disjoint (E ∩ B₁) (E ∩ B₂) := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      have : Y (n + 1) ω = y (Fin.last n) + 1 := h1.2
      have : Y (n + 1) ω = y (Fin.last n) - 1 := h2.2; omega
    have hunion : E = (E ∩ B₁) ∪ (E ∩ B₂) := Set.ext fun ω ↦
      ⟨fun hωE ↦ by
        have hlast : (reflectedStateFromWalk (fun k ↦ X k ω) n).1 = y (Fin.last n) :=
          hωE (Fin.last n)
        change (ω ∈ E ∧ (reflectedStateFromWalk (fun k ↦ X k ω) (n + 1)).1 = y (Fin.last n) + 1) ∨
          (ω ∈ E ∧ (reflectedStateFromWalk (fun k ↦ X k ω) (n + 1)).1 = y (Fin.last n) - 1)
        rw [reflectedStateFromWalk_succ_of_pos _ hn]
        rcases hstep_pm (fun k ↦ X k ω) (reflectedStateFromWalk (fun k ↦ X k ω) n) with h | h <;>
          [exact Or.inl ⟨hωE, by rw [h, hlast]⟩; exact Or.inr ⟨hωE, by rw [h, hlast]⟩],
      fun h ↦ h.elim And.left And.left⟩
    have hsum : P.real E = P.real (E ∩ B₁) + P.real (E ∩ B₂) := by
      conv_lhs => rw [hunion]
      exact measureReal_union hdisj
        ((measurableSet_cylEvent hY_meas y).inter (hY_meas (n + 1) (measurableSet_singleton _)))
    have hup := h_transUp n hn y; dsimp only at hup
    change P.real (E ∩ B₁) = reflectedORRWUpProb c y * P.real E at hup; linarith
  · rw [show {ω | ∀ j : Fin (n + 1), Y j.1 ω = y j} ∩ {ω | Y (n + 1) ω = z} = ∅ by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hωE; have hlast : Y n ω = y (Fin.last n) := hωE (Fin.last n)
      dsimp only [Y] at hlast ⊢; rw [reflectedStateFromWalk_succ_of_pos _ hn]
      rcases hstep_pm (fun k ↦ X k ω) (reflectedStateFromWalk (fun k ↦ X k ω) n) with h | h <;>
        rw [h, hlast] <;> [exact hz1.symm; exact hz2.symm], measure_empty]

/-- Canonical trajectory construction of the reflected once-reinforced random walk on `ℤ₊`
started at `0` on the canonical product space `ℕ → Bool × Bool`. -/
noncomputable def canonicalReflectedORRWWalk (n : ℕ) (ω : ℕ → Bool × Bool) : ℤ :=
  (reflectedStateFromWalk (fun k ↦ canonicalORRWWalk k ω) n).1

/-- For every `c > 0`, `canonicalReflectedORRWWalk` under `canonicalORRWMeasure c` is a reflected
once-reinforced random walk on `ℤ₊` with reinforcement parameter `c`. -/
theorem isReflectedOnceReinforcedWalk_canonical {c : ℝ} (hc : 0 < c) :
    IsReflectedOnceReinforcedWalk (canonicalORRWMeasure c) c canonicalReflectedORRWWalk :=
  isReflectedOnceReinforcedWalk_of_isOnceReinforcedWalk (isOnceReinforcedWalk_canonical hc)

end ReflectedConstruction

end Papers.arxiv_2610_36790
