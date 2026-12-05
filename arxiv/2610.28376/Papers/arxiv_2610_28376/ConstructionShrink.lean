module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Salo, Ingrid Vukusic, Charlie Wilson,
   "Avoiding abelian squares with three colours in the continuous setting", arXiv:2610.28376,
   https://arxiv.org/abs/2610.28376. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28376.ConstructionMachine

/-!
# Iterated Sequence Invariants and Shrinkage (`lem:sas-get-small` Engine)

This module proves multi-step invariants for `stepConstrSeq` under standard Lean axioms: addition
reindexing (`stepConstrSeq_add_*`), dummy endpoint preservation (`stepConstrSeq_endpoints`),
outside congruence (`stepConstrSeq_congr_outside`), `interiorMaxLen` monotonicity
(`stepConstrSeq_interiorMaxLen_mono`), `2 / 3`-factor shrinkage (`stepConstrState_shrink_factor`),
and arbitrary-threshold shrinkage (`stepConstrState_shrink_exists`).

## Main declarations

- `Papers.«arxiv-2610.28376».stepConstrSeq_add_S`, `Papers.«arxiv-2610.28376».stepConstrSeq_add_g`,
  `Papers.«arxiv-2610.28376».stepConstrSeq_add_plan`: additive shift identities.
- `Papers.«arxiv-2610.28376».stepConstrSeq_endpoints`,
  `Papers.«arxiv-2610.28376».stepConstrSeq_congr_outside`,
  `Papers.«arxiv-2610.28376».stepConstrSeq_interiorMaxLen_mono`: multi-step preservation lemmas.
- `Papers.«arxiv-2610.28376».stepConstrState_shrink_factor`,
  `Papers.«arxiv-2610.28376».stepConstrState_shrink_exists`: finite-step queue-drain and
  shrinkage theorems (`lem:sas-get-small` engine).

## Source correspondence

- `abelianSquares3colours_2026_10_16.tex` (`arXiv:2610.28376v1`), Subsections 4.7–4.8
  (`lem:sas-get-small`, `sec:extend`).

-/

public section

namespace Papers.arxiv_2610_28376

open Filter
open scoped Topology

/-! ### Additive shift and multi-step preservation properties -/

private lemma stepConstrState_heq {k₁ k₂ : ℕ} (hk : k₁ = k₂) {st₁ : ConstrState k₁}
    {st₂ : ConstrState k₂} (h : HEq st₁ st₂) :
    HEq (stepConstrState k₁ st₁) (stepConstrState k₂ st₂) := by
  subst hk; cases h; rfl

private lemma stepConstrSeq_S_of_heq {k₁ k₂ : ℕ} (hk : k₁ = k₂) {st₁ : ConstrState k₁}
    {st₂ : ConstrState k₂} (h : HEq st₁ st₂) :
    st₁.S = st₂.S := by
  subst hk; cases h; rfl

private lemma stepConstrSeq_g_of_heq {k₁ k₂ : ℕ} (hk : k₁ = k₂) {st₁ : ConstrState k₁}
    {st₂ : ConstrState k₂} (h : HEq st₁ st₂) :
    st₁.g = st₂.g := by
  subst hk; cases h; rfl

private lemma stepConstrSeq_plan_of_heq {k₁ k₂ : ℕ} (hk : k₁ = k₂) {st₁ : ConstrState k₁}
    {st₂ : ConstrState k₂} (h : HEq st₁ st₂) :
    st₁.plan = st₂.plan := by
  subst hk; cases h; rfl

private lemma stepConstrSeq_heq_of_eq {k0 : ℕ} (st0 : ConstrState k0) {a b : ℕ} (h : a = b) :
    HEq (stepConstrSeq k0 st0 a) (stepConstrSeq k0 st0 b) := by
  subst h; rfl

private lemma stepConstrSeq_add_heq (k0 : ℕ) (st0 : ConstrState k0) (m n : ℕ) :
    HEq (stepConstrSeq k0 st0 (m + n)) (stepConstrSeq (k0 + m) (stepConstrSeq k0 st0 m) n) := by
  induction n with
  | zero =>
    rw [stepConstrSeq_zero]
    exact stepConstrSeq_heq_of_eq st0 (Nat.add_zero m)
  | succ n ih =>
    refine (stepConstrSeq_heq_of_eq st0 (Nat.add_assoc m n 1).symm).trans ?_
    rw [stepConstrSeq_succ, stepConstrSeq_succ]
    exact stepConstrState_heq (Nat.add_assoc k0 m n).symm ih

theorem stepConstrSeq_add_S (k0 : ℕ) (st0 : ConstrState k0) (m n : ℕ) :
    (stepConstrSeq k0 st0 (m + n)).S =
      (stepConstrSeq (k0 + m) (stepConstrSeq k0 st0 m) n).S :=
  stepConstrSeq_S_of_heq (Nat.add_assoc k0 m n).symm (stepConstrSeq_add_heq k0 st0 m n)

theorem stepConstrSeq_add_g (k0 : ℕ) (st0 : ConstrState k0) (m n : ℕ) :
    (stepConstrSeq k0 st0 (m + n)).g =
      (stepConstrSeq (k0 + m) (stepConstrSeq k0 st0 m) n).g :=
  stepConstrSeq_g_of_heq (Nat.add_assoc k0 m n).symm (stepConstrSeq_add_heq k0 st0 m n)

theorem stepConstrSeq_add_plan (k0 : ℕ) (st0 : ConstrState k0) (m n : ℕ) :
    (stepConstrSeq k0 st0 (m + n)).plan =
      (stepConstrSeq (k0 + m) (stepConstrSeq k0 st0 m) n).plan :=
  stepConstrSeq_plan_of_heq (Nat.add_assoc k0 m n).symm (stepConstrSeq_add_heq k0 st0 m n)

/-- Endpoints are preserved along any number of steps of `stepConstrSeq`. -/
theorem stepConstrSeq_endpoints (k0 : ℕ) (st0 : ConstrState k0) (n : ℕ) :
    (stepConstrSeq k0 st0 n).S[0]'(by have := (stepConstrSeq k0 st0 n).hlen; omega) =
        st0.S[0]'(by have := st0.hlen; omega) ∧
      (stepConstrSeq k0 st0 n).S[(stepConstrSeq k0 st0 n).S.length - 1]'(by
          have := (stepConstrSeq k0 st0 n).hlen; omega) =
        st0.S[st0.S.length - 1]'(by have := st0.hlen; omega) := by
  induction n with
  | zero => simp only [stepConstrSeq_zero]; exact ⟨trivial, trivial⟩
  | succ n ih =>
    obtain ⟨h0, hlast⟩ := stepConstrState_endpoints (k0 + n) (stepConstrSeq k0 st0 n)
    simp only [stepConstrSeq_succ]
    exact ⟨h0.trans ih.1, hlast.trans ih.2⟩

/-- `stepConstrSeq` leaves the colouring unchanged outside $(S_0.y, S_{\mathrm{last}}.x)$. -/
theorem stepConstrSeq_congr_outside (k0 : ℕ) (st0 : ConstrState k0) (n : ℕ) {t : ℝ}
    (ht : t ≤ (st0.S[0]'(by have := st0.hlen; omega)).y ∨
      (st0.S[st0.S.length - 1]'(by have := st0.hlen; omega)).x ≤ t) :
    (stepConstrSeq k0 st0 n).g t = st0.g t := by
  induction n with
  | zero => rw [stepConstrSeq_zero]
  | succ n ih =>
    obtain ⟨h0, hlast⟩ := stepConstrSeq_endpoints k0 st0 n
    have ht' : t ≤ ((stepConstrSeq k0 st0 n).S[0]'(by
          have := (stepConstrSeq k0 st0 n).hlen; omega)).y ∨
        ((stepConstrSeq k0 st0 n).S[(stepConstrSeq k0 st0 n).S.length - 1]'(by
          have := (stepConstrSeq k0 st0 n).hlen; omega)).x ≤ t := by
      simpa only [h0, hlast] using ht
    rw [stepConstrSeq_succ]
    exact (stepConstrState_congr_outside (k0 + n) (stepConstrSeq k0 st0 n) ht').trans ih

/-- Maximum interior interval length never increases along `stepConstrSeq`. -/
theorem stepConstrSeq_interiorMaxLen_mono (k0 : ℕ) (st0 : ConstrState k0) (n : ℕ) :
    interiorMaxLen (stepConstrSeq k0 st0 n).S ≤ interiorMaxLen st0.S := by
  induction n with
  | zero => rw [stepConstrSeq_zero]
  | succ n ih =>
    rw [stepConstrSeq_succ]
    exact (stepConstrState_interiorMaxLen_mono _ _).trans ih

/-! ### Queue-drain and shrinkage theorems (`lem:sas-get-small` engine) -/

private lemma reach_chooseLongest (k : ℕ) (st : ConstrState k) :
    ∃ N ≤ 2, (stepConstrSeq k st N).plan = .chooseLongest ∧
      interiorMaxLen (stepConstrSeq k st N).S ≤ interiorMaxLen st.S := by
  cases hp : st.plan with
  | chooseLongest =>
    refine ⟨0, by omega, ?_, ?_⟩ <;> simp only [stepConstrSeq_zero, hp]
    exact le_rfl
  | readyTypeA j =>
    refine ⟨1, by omega, ?_, ?_⟩ <;> simp only [stepConstrSeq_succ, stepConstrSeq_zero]
    · exact (stepConstrState_readyTypeA st hp).1
    · exact stepConstrState_interiorMaxLen_mono k st
  | afterLeft j =>
    rcases stepConstrState_afterLeft st hp with ⟨hplan1, -⟩ | ⟨hplan1, -⟩
    · refine ⟨1, by omega, ?_, ?_⟩ <;> simp only [stepConstrSeq_succ, stepConstrSeq_zero]
      · exact hplan1
      · exact stepConstrState_interiorMaxLen_mono k st
    · refine ⟨2, by omega, ?_, ?_⟩ <;> simp only [stepConstrSeq_succ, stepConstrSeq_zero]
      · exact (stepConstrState_readyTypeA (stepConstrState k st) hplan1).1
      · exact (stepConstrState_interiorMaxLen_mono _ _).trans
          (stepConstrState_interiorMaxLen_mono k st)

private lemma stepConstrSeq_one_heq (k : ℕ) (st : ConstrState k) :
    HEq (stepConstrSeq k st 1) (stepConstrState k st) := by
  refine (stepConstrSeq_heq_of_eq st (show (1 : ℕ) = 0 + 1 by rfl)).trans ?_
  rw [stepConstrSeq_succ, stepConstrSeq_zero]
  exact stepConstrState_heq rfl HEq.rfl

private lemma stepConstrSeq_two_heq (k : ℕ) (st : ConstrState k) :
    HEq (stepConstrSeq k st 2) (stepConstrState (k + 1) (stepConstrState k st)) := by
  refine (stepConstrSeq_heq_of_eq st (show (2 : ℕ) = 1 + 1 by rfl)).trans ?_
  rw [stepConstrSeq_succ]
  exact stepConstrState_heq rfl (stepConstrSeq_one_heq k st)

private lemma stepConstrSeq_three_heq (k : ℕ) (st : ConstrState k) :
    HEq (stepConstrSeq k st 3)
      (stepConstrState (k + 1 + 1) (stepConstrState (k + 1) (stepConstrState k st))) := by
  refine (stepConstrSeq_heq_of_eq st (show (3 : ℕ) = 2 + 1 by rfl)).trans ?_
  rw [stepConstrSeq_succ]
  exact stepConstrState_heq (by omega) (stepConstrSeq_two_heq k st)

private lemma shrink_from_chooseLongest (τ : ℝ) (hτ : 0 < τ) :
    ∀ (m k : ℕ) (st : ConstrState k),
      st.plan = .chooseLongest → interiorMaxLen st.S ≤ τ → countBig st.S τ ≤ m →
      ∃ N ≤ 3 * m, (stepConstrSeq k st N).plan = .chooseLongest ∧
        interiorMaxLen (stepConstrSeq k st N).S ≤ 2 / 3 * τ := by
  intro m
  induction m with
  | zero =>
    intro k st hp _ hcnt
    refine ⟨0, le_rfl, ?_, ?_⟩ <;> simp only [stepConstrSeq_zero]
    · exact hp
    · exact interiorMaxLen_le_of_countBig_eq_zero hτ.le (Nat.le_zero.mp hcnt)
  | succ m ih =>
    intro k st hp hmax hcnt
    by_cases hzero : countBig st.S τ = 0
    · refine ⟨0, by omega, ?_, ?_⟩ <;> simp only [stepConstrSeq_zero]
      · exact hp
      · exact interiorMaxLen_le_of_countBig_eq_zero hτ.le hzero
    · obtain ⟨i, hi1, hi_lt, hibig⟩ := exists_big_of_countBig_pos (Nat.pos_of_ne_zero hzero)
      let j := longestInteriorIdx st.S st.hlen
      have hj1 : 1 ≤ j := longestInteriorIdx_ge st.S st.hlen
      have hj_lt : j + 1 < st.S.length := longestInteriorIdx_lt st.S st.hlen
      have hj_big : 2 / 3 * τ < (st.S[j]'(by omega)).length :=
        hibig.trans_le (le_longestInteriorIdx st.S st.hlen hi1 hi_lt)
      have finish_from : ∀ (d : ℕ), d ≤ 3 →
          let st' := stepConstrSeq k st d
          st'.plan = .chooseLongest → interiorMaxLen st'.S ≤ τ →
          countBig st'.S τ + 1 ≤ countBig st.S τ →
          ∃ N ≤ 3 * (m + 1), (stepConstrSeq k st N).plan = .chooseLongest ∧
            interiorMaxLen (stepConstrSeq k st N).S ≤ 2 / 3 * τ := by
        intro d hd st' hp' hmax' hdrop
        obtain ⟨N', hN', hp_out, hmax_out⟩ := ih (k + d) st' hp' hmax' (by omega)
        refine ⟨d + N', by omega, ?_, ?_⟩
        · rw [stepConstrSeq_add_plan]; exact hp_out
        · rw [stepConstrSeq_add_S]; exact hmax_out
      rcases stepConstrState_chooseLongest st hp with ⟨hp1, hdec1⟩ | ⟨hp1, hlt1, hs1⟩ |
          ⟨hp1, hlt1, hs1⟩
      · refine finish_from 1 (by omega) ?_ ?_ ?_ <;>
          simp only [stepConstrSeq_succ, stepConstrSeq_zero]
        · exact hp1
        · exact (stepConstrState_interiorMaxLen_mono k st).trans hmax
        · exact le_of_eq (hdec1 hmax hj_big)
      · let st1 := stepConstrState k st
        have hdrop1 : countBig st1.S τ ≤ countBig st.S τ :=
          stepConstrState_countBig_le_of_le k st hmax
        have hmax1 : interiorMaxLen st1.S ≤ τ :=
          (stepConstrState_interiorMaxLen_mono k st).trans hmax
        have ⟨hp2, hdec2⟩ := stepConstrState_readyTypeA st1 hp1
        have hbig1 : 2 / 3 * τ < (st1.S[j]'hlt1).length := by
          dsimp only [st1]; rw [hs1]; exact hj_big
        have hj_lt1 : j + 1 < st1.S.length := by
          have hinv := st1.hplan; rw [hp1] at hinv; exact hinv.readyTypeA_lt
        have hdrop2 := hdec2 hmax1 hj1 hj_lt1 hbig1
        refine finish_from 2 (by omega) ?_ ?_ ?_ <;>
          simp only [stepConstrSeq_succ, stepConstrSeq_zero]
        · exact hp2
        · exact (stepConstrState_interiorMaxLen_mono (k + 1) st1).trans hmax1
        · change countBig (stepConstrState (k + 1) st1).S τ + 1 ≤ countBig st.S τ; omega
      · let st1 := stepConstrState k st
        have hdrop1 : countBig st1.S τ ≤ countBig st.S τ :=
          stepConstrState_countBig_le_of_le k st hmax
        have hmax1 : interiorMaxLen st1.S ≤ τ :=
          (stepConstrState_interiorMaxLen_mono k st).trans hmax
        have hj_lt1 : (j + 2) + 1 < st1.S.length := by
          have hinv := st1.hplan; rw [hp1] at hinv; exact hinv.afterLeft_lt
        have hbig1 : 2 / 3 * τ < (st1.S[j + 2]'hlt1).length := by
          dsimp only [st1]; rw [hs1]; exact hj_big
        rcases stepConstrState_afterLeft st1 hp1 with ⟨hp2, hdec2⟩ | ⟨hp2, hlt2, hs2⟩
        · have hdrop2 := hdec2 hmax1 (by omega) hj_lt1 hbig1
          refine finish_from 2 (by omega) ?_ ?_ ?_ <;>
            simp only [stepConstrSeq_succ, stepConstrSeq_zero]
          · exact hp2
          · exact (stepConstrState_interiorMaxLen_mono (k + 1) st1).trans hmax1
          · change countBig (stepConstrState (k + 1) st1).S τ + 1 ≤ countBig st.S τ; omega
        · let st2 := stepConstrState (k + 1) st1
          have hdrop2 : countBig st2.S τ ≤ countBig st1.S τ :=
            stepConstrState_countBig_le_of_le (k + 1) st1 hmax1
          have hmax2 : interiorMaxLen st2.S ≤ τ :=
            (stepConstrState_interiorMaxLen_mono (k + 1) st1).trans hmax1
          have ⟨hp3, hdec3⟩ := stepConstrState_readyTypeA st2 hp2
          have hj_lt2 : (j + 2) + 1 < st2.S.length := by
            have hinv := st2.hplan; rw [hp2] at hinv; exact hinv.readyTypeA_lt
          have hbig2 : 2 / 3 * τ < (st2.S[j + 2]'hlt2).length := by
            dsimp only [st2]; rw [hs2]; exact hbig1
          have hdrop3 := hdec3 hmax2 (by omega) hj_lt2 hbig2
          have hseq3_S : (stepConstrSeq k st 3).S = (stepConstrState (k + 1 + 1) st2).S :=
            stepConstrSeq_S_of_heq (by omega) (stepConstrSeq_three_heq k st)
          have hseq3_plan : (stepConstrSeq k st 3).plan = (stepConstrState (k + 1 + 1) st2).plan :=
            stepConstrSeq_plan_of_heq (by omega) (stepConstrSeq_three_heq k st)
          refine finish_from 3 (by omega) ?_ ?_ ?_
          · rw [hseq3_plan]; exact hp3
          · rw [hseq3_S]
            exact (stepConstrState_interiorMaxLen_mono (k + 1 + 1) st2).trans hmax2
          · rw [hseq3_S]; omega

/-- After finitely many steps from any `st : ConstrState k`, the queue returns to `.chooseLongest`
and `interiorMaxLen` shrinks by a factor of `2 / 3`. -/
theorem stepConstrState_shrink_factor (k : ℕ) (st : ConstrState k) {τ : ℝ} (hτ : 0 < τ)
    (hle : interiorMaxLen st.S ≤ τ) :
    ∃ N : ℕ, (stepConstrSeq k st N).plan = .chooseLongest ∧
      interiorMaxLen (stepConstrSeq k st N).S ≤ 2 / 3 * τ := by
  obtain ⟨N₀, -, hp₀, hmax₀⟩ := reach_chooseLongest k st
  obtain ⟨N₁, -, hp₁, hmax₁⟩ :=
    shrink_from_chooseLongest τ hτ (countBig (stepConstrSeq k st N₀).S τ)
      (k + N₀) (stepConstrSeq k st N₀) hp₀ (hmax₀.trans hle) le_rfl
  refine ⟨N₀ + N₁, ?_, ?_⟩
  · rw [stepConstrSeq_add_plan]; exact hp₁
  · rw [stepConstrSeq_add_S]; exact hmax₁

/-- Arbitrary-threshold shrinkage along `stepConstrSeq` (`lem:sas-get-small` engine): for any
`B > 0`, finitely many steps reach `.chooseLongest` with `interiorMaxLen ≤ B`. -/
theorem stepConstrState_shrink_exists (k0 : ℕ) (st0 : ConstrState k0) {B : ℝ} (hB : 0 < B) :
    ∃ N : ℕ, (stepConstrSeq k0 st0 N).plan = .chooseLongest ∧
      interiorMaxLen (stepConstrSeq k0 st0 N).S ≤ B := by
  let τ₀ := max (interiorMaxLen st0.S) B
  have hτ₀ : 0 < τ₀ := lt_of_lt_of_le hB (le_max_right _ _)
  have hle₀ : interiorMaxLen st0.S ≤ τ₀ := le_max_left _ _
  have htend : Tendsto (fun m : ℕ ↦ (2 / 3 : ℝ) ^ m * τ₀) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)
    simpa using hpow.mul_const τ₀
  obtain ⟨m, hm⟩ := ((tendsto_order.mp htend).2 B hB).exists
  have hpow_step : ∀ (m k : ℕ) (st : ConstrState k) (τ : ℝ), 0 < τ → interiorMaxLen st.S ≤ τ →
      ∃ N : ℕ, (stepConstrSeq k st N).plan = .chooseLongest ∧
        interiorMaxLen (stepConstrSeq k st N).S ≤ (2 / 3 : ℝ) ^ m * τ := by
    intro m
    induction m with
    | zero =>
      intro k st τ _ hle
      obtain ⟨N, -, hp, hmax⟩ := reach_chooseLongest k st
      exact ⟨N, hp, by simpa using hmax.trans hle⟩
    | succ m ih =>
      intro k st τ hτ hle
      obtain ⟨N₁, hp₁, hmax₁⟩ := stepConstrState_shrink_factor k st hτ hle
      obtain ⟨N₂, hp₂, hmax₂⟩ :=
        ih (k + N₁) (stepConstrSeq k st N₁) (2 / 3 * τ) (by positivity) hmax₁
      refine ⟨N₁ + N₂, ?_, ?_⟩
      · rw [stepConstrSeq_add_plan]; exact hp₂
      · rw [stepConstrSeq_add_S]
        calc interiorMaxLen (stepConstrSeq (k + N₁) (stepConstrSeq k st N₁) N₂).S
            ≤ (2 / 3 : ℝ) ^ m * (2 / 3 * τ) := hmax₂
          _ = (2 / 3 : ℝ) ^ (m + 1) * τ := by rw [pow_succ']; ring
  obtain ⟨N, hp, hmax⟩ := hpow_step m k0 st0 τ₀ hτ₀ hle₀
  exact ⟨N, hp, hmax.trans hm.le⟩

end Papers.arxiv_2610_28376
