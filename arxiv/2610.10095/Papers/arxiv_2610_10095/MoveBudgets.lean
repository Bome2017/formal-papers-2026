module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Lesmana, Theodore Tjugiarto, "Making
   Every Number from 1 to N Under a Fixed Cycle of $+$, $\times$, $-$, $\div$", arXiv:2610.10095,
   https://arxiv.org/abs/2610.10095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10095.Rules

/-!
# Move-Budget Bounds and Executable Deciders for AMSD Sequences

Formalizes under standard Lean axioms the division, non-division, and multiplication move-counting
invariants used in the expansion-factor bound and patch-search obstructions of
`amsd_v2_revised.tex` (`arXiv:2610.10095v2`, Sections 6.1, 9, 10,
and 12), together with verified executable Boolean sequence checkers and finite-state search
procedures.

## Main declarations

- `Papers.arxiv_2610_10095.nonDivCount`, `divCount`, `mulCount`: operation counts along a
  4-periodic schedule.
- `Papers.arxiv_2610_10095.nonDivCount_extPhase`, `divCount_extPhase`: closed-form counts in the
  extension phase (`shift = 1`).
- `Papers.arxiv_2610_10095.upper_block_card_le_nonDivCount`: division ceiling bound on upper
  blocks `{x | M < 2 * x}`.
- `Papers.arxiv_2610_10095.divCount_le_card_tight`, `mulCount_le_card_of_div_saturated`: tight
  division-target and composite-multiplication bounds.
- `Papers.arxiv_2610_10095.runMovesBool`, `isPerfectListBool`,
  `isPerfectCycle_of_isPerfectListBool`: verified executable sequence checker.
- `Papers.arxiv_2610_10095.hasPerfectBool`, `hasPerfectBool_iff`: verified finite-domain
  existence decider for small parameters.

## Source correspondence

-  (Section 6.1): `nonDivCount`, `nonDivCount_extPhase`,
  `upper_block_card_le_nonDivCount`.
-  &  (Sections 10.1–10.2): `isPerfectListBool`,
  `isPerfectCycle_of_isPerfectListBool`, `divCount_le_card_tight`,
  `mulCount_le_card_of_div_saturated`.
-  &  (Sections 9 & 12): `hasPerfectBool`,
  `hasPerfectBool_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_10095

/-- Number of non-division moves in `len` steps starting from `(shift, step)`. -/
def nonDivCount (shift step len : ℕ) : ℕ :=
  match len with
  | 0 => 0
  | n + 1 => (if Op.cycle shift step != .div then 1 else 0) + nonDivCount shift (step + 1) n

/-- Number of division moves in `len` steps starting from `(shift, step)`. -/
def divCount (shift step len : ℕ) : ℕ :=
  match len with
  | 0 => 0
  | n + 1 => (if Op.cycle shift step == .div then 1 else 0) + divCount shift (step + 1) n

@[simp]
theorem nonDivCount_zero (shift step : ℕ) : nonDivCount shift step 0 = 0 := rfl

@[simp]
theorem divCount_zero (shift step : ℕ) : divCount shift step 0 = 0 := rfl

theorem nonDivCount_add_divCount (shift step len : ℕ) :
    nonDivCount shift step len + divCount shift step len = len := by
  induction len generalizing step with
  | zero => simp
  | succ n ih =>
    simp only [nonDivCount, divCount]
    have hih := ih (step + 1)
    by_cases h : Op.cycle shift step = .div <;> simp [h] <;> omega

theorem nonDivCount_add (shift step a b : ℕ) :
    nonDivCount shift step (a + b) =
      nonDivCount shift step a + nonDivCount shift (step + a) b := by
  induction a generalizing step with
  | zero => simp
  | succ a ih =>
    have hsucc : a + 1 + b = (a + b) + 1 := by omega
    rw [hsucc]
    simp only [nonDivCount]
    rw [ih (step + 1)]
    have hadd : step + 1 + a = step + (a + 1) := by omega
    rw [hadd]
    omega

private theorem nonDivCount_shift_mod4 {shift₁ shift₂ step len : ℕ}
    (h : shift₁ % 4 = shift₂ % 4) :
    nonDivCount shift₁ step len = nonDivCount shift₂ step len := by
  induction len generalizing step with
  | zero => simp
  | succ n ih =>
    simp only [nonDivCount, Op.cycle_mod_four h]
    rw [ih]

private theorem nonDivCount_shift_add (shift a step len : ℕ) :
    nonDivCount (shift + a) step len = nonDivCount shift (step + a) len := by
  induction len generalizing step with
  | zero => simp
  | succ n ih =>
    have hop : Op.cycle (shift + a) step = Op.cycle shift (step + a) := by
      rw [← Op.cycle_add, Nat.add_comm step a, Op.cycle_add]
    simp only [nonDivCount, hop]
    have hih := ih (step + 1)
    have hadd : step + 1 + a = step + a + 1 := by omega
    rw [hadd] at hih
    rw [hih]

private theorem nonDivCount_four (shift step : ℕ) :
    nonDivCount shift step 4 = 3 := by
  have heq : nonDivCount shift step 4 = nonDivCount ((shift + step) % 4) 0 4 := by
    calc
      nonDivCount shift step 4 = nonDivCount (shift + step) 0 4 := by
        simpa using (nonDivCount_shift_add shift step 0 4).symm
      _ = nonDivCount ((shift + step) % 4) 0 4 :=
        nonDivCount_shift_mod4 (by simp)
  rw [heq]
  have hlt : (shift + step) % 4 < 4 := Nat.mod_lt _ (by omega)
  rcases hq : (shift + step) % 4 with _ | _ | _ | _ | k
  · decide
  · decide
  · decide
  · decide
  · omega

/-- Closed-form count `(3 * len + 2) / 4` of non-division moves in `len` steps of the extension
phase `(shift = 1, step = 0)`. -/
theorem nonDivCount_extPhase (len : ℕ) :
    nonDivCount 1 0 len = (3 * len + 2) / 4 := by
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    rcases len with _ | _ | _ | _ | n
    · decide
    · decide
    · decide
    · decide
    · rw [show n + 1 + 1 + 1 + 1 = 4 + n by omega, nonDivCount_add 1 0 4 n,
        nonDivCount_four, show (4 : ℕ) = 0 + 4 by omega,
        show nonDivCount 1 (0 + 4) n = nonDivCount (1 + 4) 0 n by
          simpa using (nonDivCount_shift_add 1 4 0 n).symm,
        nonDivCount_shift_mod4 (show (1 + 4) % 4 = 1 % 4 by omega), ih n (by omega)]
      omega

/-- Closed-form count `(len + 1) / 4` of division moves in `len` steps of the extension phase
`(shift = 1, step = 0)`. -/
theorem divCount_extPhase (len : ℕ) :
    divCount 1 0 len = (len + 1) / 4 := by
  have h := nonDivCount_add_divCount 1 0 len
  rw [nonDivCount_extPhase] at h
  omega

/-- Division ceiling bound: any sequence whose intermediate values stay in `[1, M]` can insert
into an upper block `U ⊆ {x | M < 2 * x}` only during non-division moves. -/
theorem upper_block_card_le_nonDivCount {shift step : ℕ} {s final U : Finset ℤ}
    {ms : List (ℤ × ℤ)} {M : ℤ}
    (hrun : runMoves shift step s ms = some final)
    (hpos : ∀ x ∈ final, 1 ≤ x) (hle : ∀ x ∈ final, x ≤ M)
    (hU : ∀ x ∈ U, M < 2 * x) :
    (final ∩ U).card ≤ (s ∩ U).card + nonDivCount shift step ms.length := by
  induction ms generalizing shift step s with
  | nil =>
    cases hrun
    simp
  | cons m ms ih =>
    obtain ⟨s', hs', htail⟩ := runMoves_cons_eq_some.mp hrun
    have hs'_sub : s' ⊆ final := runMoves_mono htail
    have hih := ih htail
    simp only [List.length_cons, nonDivCount]
    by_cases hdiv : Op.cycle shift step = .div
    · have heq : s' ∩ U = s ∩ U := by
        obtain ⟨hm1, hm2, c, hc, rfl⟩ := stepMove_eq_some_iff.mp hs'
        rw [hdiv] at hc
        have hm1_fin : m.1 ∈ final := hs'_sub (stepMove_mono hs' hm1)
        have hm2_fin : m.2 ∈ final := hs'_sub (stepMove_mono hs' hm2)
        rcases Op.apply?_div_le_self_or_half hc (hpos m.2 hm2_fin) with ⟨hb1, hca⟩ | ⟨_, h2c⟩
        · have hc_mem : c ∈ s := by rw [hca]; exact hm1
          rw [Finset.insert_eq_of_mem hc_mem]
        · have hc_notU : c ∉ U := by
            intro hcU
            have hlt := hU c hcU
            have hm1le := hle m.1 hm1_fin
            omega
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hxU⟩
            · exact False.elim (hc_notU hxU)
            · exact ⟨hx, hxU⟩
          · rintro ⟨hx, hxU⟩
            exact ⟨Or.inr hx, hxU⟩
      rw [heq] at hih
      simpa [hdiv] using hih
    · have hc_card : (s' ∩ U).card ≤ (s ∩ U).card + 1 := by
        obtain ⟨_, _, c, _, rfl⟩ := stepMove_eq_some_iff.mp hs'
        calc
          (insert c s ∩ U).card ≤ (insert c (s ∩ U)).card := by
            refine Finset.card_le_card ?_
            intro x
            simp only [Finset.mem_inter, Finset.mem_insert]
            rintro ⟨rfl | hx, hxU⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx, hxU⟩
          _ ≤ (s ∩ U).card + 1 := Finset.card_insert_le c (s ∩ U)
      simp only [bne_iff_ne, ne_eq, hdiv, not_false_eq_true, ↓reduceIte]
      omega

/-- Exact division-target bound for tight sequences: every division move creates a distinct
element of `target \ s` satisfying `2 * q ≤ M`. -/
theorem divCount_le_card_tight {shift step : ℕ} {s target final : Finset ℤ}
    {ms : List (ℤ × ℤ)} {M : ℤ}
    (hsub : s ⊆ target) (hlen : s.card + ms.length = target.card)
    (hrun : runMoves shift step s ms = some final) (hcov : target ⊆ final)
    (hpos : ∀ x ∈ target, 1 ≤ x) (hle : ∀ x ∈ target, x ≤ M) :
    divCount shift step ms.length ≤ ((target \ s).filter (fun q => 2 * q ≤ M)).card := by
  induction ms generalizing step s with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨c, s', happly, hm1, hm2, hc_not, hc_target, rfl, hs'_sub, hs'_len, htail⟩ :=
      runMoves_tight_cons hsub hlen hrun hcov
    have hih := ih hs'_sub hs'_len htail
    have hfilt_sub : (target \ insert c s).filter (fun q => 2 * q ≤ M) ⊆
        (target \ s).filter (fun q => 2 * q ≤ M) := by
      intro x
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, not_or]
      rintro ⟨⟨hxt, _, hxs⟩, h2x⟩
      exact ⟨⟨hxt, hxs⟩, h2x⟩
    simp only [List.length_cons, divCount]
    by_cases hdiv : Op.cycle shift step = .div
    · rw [hdiv] at happly
      have h2c : 2 * c ≤ M := by
        rcases Op.apply?_div_le_self_or_half happly (hpos m.2 (hsub hm2)) with ⟨_, hcm⟩ | ⟨_, h2c⟩
        · exact False.elim (hc_not (hcm ▸ hm1))
        · have hm1_le := hle m.1 (hsub hm1)
          omega
      have hc_in : c ∈ (target \ s).filter (fun q => 2 * q ≤ M) := by
        simp [Finset.mem_filter, Finset.mem_sdiff, hc_target, hc_not, h2c]
      have hsub_sdiff : (target \ insert c s).filter (fun q => 2 * q ≤ M) ⊆
          ((target \ s).filter (fun q => 2 * q ≤ M)).erase c := by
        intro x hx
        have hx' := hfilt_sub hx
        have hxne : x ≠ c := by
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, not_or] at hx
          exact hx.1.2.1
        exact Finset.mem_erase.mpr ⟨hxne, hx'⟩
      have hcard_lt : ((target \ insert c s).filter (fun q => 2 * q ≤ M)).card + 1 ≤
          ((target \ s).filter (fun q => 2 * q ≤ M)).card := by
        have h1 := Finset.card_le_card hsub_sdiff
        have h2 := Finset.card_erase_add_one hc_in
        omega
      simp only [beq_iff_eq, hdiv, ↓reduceIte]
      omega
    · have hcard_le := Finset.card_le_card hfilt_sub
      simp only [beq_iff_eq, hdiv, ↓reduceIte]
      omega

/-- Number of multiplication moves in `len` steps starting from `(shift, step)`. -/
def mulCount (shift step len : ℕ) : ℕ :=
  match len with
  | 0 => 0
  | n + 1 => (if Op.cycle shift step == .mul then 1 else 0) + mulCount shift (step + 1) n

@[simp]
theorem mulCount_zero (shift step : ℕ) : mulCount shift step 0 = 0 := rfl

/-- When division moves saturate every missing element satisfying `2 * q ≤ M`, every
multiplication move must produce a composite element `q` with `M < 2 * q`. -/
theorem mulCount_le_card_of_div_saturated {shift step : ℕ} {s target final U : Finset ℤ}
    {ms : List (ℤ × ℤ)} {M : ℤ}
    (hsub : s ⊆ target) (hlen : s.card + ms.length = target.card)
    (hrun : runMoves shift step s ms = some final) (hcov : target ⊆ final)
    (hpos : ∀ x ∈ target, 1 ≤ x) (hle : ∀ x ∈ target, x ≤ M)
    (hsat : ((target \ s).filter (fun q => 2 * q ≤ M)).card ≤ divCount shift step ms.length)
    (hU : ∀ q ∈ target \ s, M < 2 * q →
      (∃ u v : ℤ, 2 ≤ u ∧ 2 ≤ v ∧ u * v = q) → q ∈ U) :
    mulCount shift step ms.length ≤ U.card := by
  induction ms generalizing step s U with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨c, s', happly, hm1, hm2, hc_not, hc_target, rfl, hs'_sub, hs'_len, htail⟩ :=
      runMoves_tight_cons hsub hlen hrun hcov
    have hfilt_div_sub : (target \ insert c s).filter (fun q => 2 * q ≤ M) ⊆
        (target \ s).filter (fun q => 2 * q ≤ M) := by
      intro x
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, not_or]
      rintro ⟨⟨hxt, _, hxs⟩, hx2⟩
      exact ⟨⟨hxt, hxs⟩, hx2⟩
    have hsat_tail : ((target \ insert c s).filter (fun q => 2 * q ≤ M)).card ≤
        divCount shift (step + 1) ms.length := by
      by_cases hdiv : Op.cycle shift step = .div
      · have hc_le_M : 2 * c ≤ M := by
          rw [hdiv] at happly
          rcases Op.apply?_div_le_self_or_half happly (hpos m.2 (hsub hm2)) with
            ⟨_, hcm⟩ | ⟨_, h2c⟩
          · exact False.elim (hc_not (hcm ▸ hm1))
          · have hm1_le := hle m.1 (hsub hm1)
            omega
        have hc_in : c ∈ (target \ s).filter (fun q => 2 * q ≤ M) := by
          simp [Finset.mem_filter, Finset.mem_sdiff, hc_target, hc_not, hc_le_M]
        have hsub_erase : (target \ insert c s).filter (fun q => 2 * q ≤ M) ⊆
            ((target \ s).filter (fun q => 2 * q ≤ M)).erase c := by
          intro x hx
          have hx' := hfilt_div_sub hx
          have hxne : x ≠ c := by
            simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, not_or] at hx
            exact hx.1.2.1
          exact Finset.mem_erase.mpr ⟨hxne, hx'⟩
        have h1 := Finset.card_le_card hsub_erase
        have h2 := Finset.card_erase_add_one hc_in
        simp only [List.length_cons, divCount, beq_iff_eq, hdiv, ↓reduceIte] at hsat
        omega
      · have h1 := Finset.card_le_card hfilt_div_sub
        simp only [List.length_cons, divCount, beq_iff_eq, hdiv, ↓reduceIte] at hsat
        omega
    have hdiv_tail := divCount_le_card_tight hs'_sub hs'_len htail hcov hpos hle
    simp only [List.length_cons, mulCount]
    by_cases hmul : Op.cycle shift step = .mul
    · have hnot_le : ¬ 2 * c ≤ M := by
        intro h2c
        have hc_in : c ∈ (target \ s).filter (fun q => 2 * q ≤ M) := by
          simp [Finset.mem_filter, Finset.mem_sdiff, hc_target, hc_not, h2c]
        have hdiv_step : Op.cycle shift step ≠ .div := by rw [hmul]; simp
        have hsub_erase : (target \ insert c s).filter (fun q => 2 * q ≤ M) ⊆
            ((target \ s).filter (fun q => 2 * q ≤ M)).erase c := by
          intro x hx
          have hx' := hfilt_div_sub hx
          have hxne : x ≠ c := by
            simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, not_or] at hx
            exact hx.1.2.1
          exact Finset.mem_erase.mpr ⟨hxne, hx'⟩
        have h1 := Finset.card_le_card hsub_erase
        have h2 := Finset.card_erase_add_one hc_in
        simp only [List.length_cons, divCount, beq_iff_eq, hdiv_step, ↓reduceIte] at hsat
        omega
      have hMlt : M < 2 * c := by omega
      rw [hmul] at happly
      have hcomp := Op.apply?_mul_composite s hm1 hm2 (fun x hx => hpos x (hsub hx))
        hc_not happly
      have hcU : c ∈ U := hU c (Finset.mem_sdiff.mpr ⟨hc_target, hc_not⟩) hMlt hcomp
      have hU' : ∀ q ∈ target \ insert c s, M < 2 * q →
          (∃ u v : ℤ, 2 ≤ u ∧ 2 ≤ v ∧ u * v = q) → q ∈ U.erase c := by
        intro q hq hq2 hqcomp
        rcases Finset.mem_sdiff.mp hq with ⟨hqt, hqins⟩
        simp only [Finset.mem_insert, not_or] at hqins
        exact Finset.mem_erase.mpr ⟨hqins.1, hU q (Finset.mem_sdiff.mpr ⟨hqt, hqins.2⟩) hq2 hqcomp⟩
      have hih := ih hs'_sub hs'_len htail hsat_tail hU'
      have herase := Finset.card_erase_add_one hcU
      simp only [beq_iff_eq, hmul, ↓reduceIte]
      omega
    · have hU' : ∀ q ∈ target \ insert c s, M < 2 * q →
          (∃ u v : ℤ, 2 ≤ u ∧ 2 ≤ v ∧ u * v = q) → q ∈ U := by
        intro q hq hq2 hqcomp
        rcases Finset.mem_sdiff.mp hq with ⟨hqt, hqins⟩
        simp only [Finset.mem_insert, not_or] at hqins
        exact hU q (Finset.mem_sdiff.mpr ⟨hqt, hqins.2⟩) hq2 hqcomp
      have hih := ih hs'_sub hs'_len htail hsat_tail hU'
      simp only [beq_iff_eq, hmul, ↓reduceIte]
      omega

/-- Executable list-based simulation of `runMoves` for fast kernel verification. -/
def runMovesBool (shift step : ℕ) (xs : List ℤ) : List (ℤ × ℤ) → Option (List ℤ)
  | [] => some xs
  | (a, b) :: ms =>
      if xs.elem a && xs.elem b then
        match (Op.cycle shift step).apply? a b with
        | some c => runMovesBool shift (step + 1) (c :: xs) ms
        | none => none
      else none

/-- Soundness of `runMovesBool` with respect to `runMoves` on `List.toFinset`. -/
theorem runMoves_of_runMovesBool {shift step : ℕ} {xs ys : List ℤ} {ms : List (ℤ × ℤ)}
    (h : runMovesBool shift step xs ms = some ys) :
    runMoves shift step xs.toFinset ms = some ys.toFinset := by
  induction ms generalizing step xs with
  | nil =>
    cases h
    rfl
  | cons m ms ih =>
    rcases m with ⟨a, b⟩
    simp only [runMovesBool, Bool.and_eq_true, List.elem_eq_contains, List.contains_iff_mem] at h
    split_ifs at h with hm
    · cases hop : (Op.cycle shift step).apply? a b with
      | none => simp [hop] at h
      | some c =>
        simp only [hop] at h
        have hstep : stepMove (Op.cycle shift step) xs.toFinset (a, b) =
            some (insert c xs.toFinset) :=
          stepMove_eq_some_of_apply (List.mem_toFinset.mpr hm.1)
            (List.mem_toFinset.mpr hm.2) hop
        rw [runMoves_cons_of_step hstep]
        simpa only [List.toFinset_cons] using ih h

/-- Fast Boolean check that `moves` is a `shift`-perfect sequence for `N` starting from `s`. -/
def isPerfectListBool (shift : ℕ) (s : ℤ) (N : ℕ) (moves : List (ℤ × ℤ)) : Bool :=
  (decide (1 ≤ s) && decide (s ≤ (N : ℤ)) && (moves.length == N - 1)) &&
    match runMovesBool shift 0 [s] moves with
    | some ys => (List.range N).all (fun k => ys.elem ((k : ℤ) + 1))
    | none => false

/-- Soundness of `isPerfectListBool` for verifying explicit perfect sequences. -/
theorem isPerfectCycle_of_isPerfectListBool {shift : ℕ} {s : ℤ} {N : ℕ}
    {moves : List (ℤ × ℤ)} (h : isPerfectListBool shift s N moves = true) :
    IsPerfectCycle shift s N moves := by
  simp only [isPerfectListBool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hs1, hsN⟩, hlen⟩, hmatch⟩
  cases hrunB : runMovesBool shift 0 [s] moves with
  | none => simp [hrunB] at hmatch
  | some ys =>
    simp only [hrunB, List.all_eq_true, List.mem_range, List.elem_eq_contains,
      List.contains_iff_mem] at hmatch
    have hrun := runMoves_of_runMovesBool hrunB
    have hsing : ([s] : List ℤ).toFinset = {s} := by simp
    rw [hsing] at hrun
    refine ⟨hs1, hsN, hlen, ys.toFinset, hrun, ?_⟩
    intro x hx
    rw [Finset.mem_Icc] at hx
    have hlt : (x - 1).toNat < N := by omega
    have hmem := hmatch (x - 1).toNat hlt
    have heq : ((x - 1).toNat : ℤ) + 1 = x := by omega
    rw [heq] at hmem
    exact List.mem_toFinset.mpr hmem

/-- Distinct fresh targets in `{1, ..., N}` reachable in one move from `xs` using `op`. -/
def nextPerfectTargets (op : Op) (N : ℕ) (xs : List ℤ) : List ℤ :=
  ((List.range N).map (fun k : ℕ => (k : ℤ) + 1)).filter fun c =>
    !xs.elem c && xs.any (fun a => xs.any fun b => op.apply? a b == some c)

/-- Exhaustive finite-domain DFS for perfect sequences of remaining length `rem`. -/
def canExtendPerfectBool (shift N step : ℕ) (xs : List ℤ) : ℕ → Bool
  | 0 => true
  | rem + 1 =>
      (nextPerfectTargets (Op.cycle shift step) N xs).any fun c =>
        canExtendPerfectBool shift N (step + 1) (c :: xs) rem

/-- Complete Boolean decision procedure for whether any `shift`-perfect sequence exists from `s`
for `N`. -/
def hasPerfectBool (shift : ℕ) (s : ℤ) (N : ℕ) : Bool :=
  if 1 ≤ s ∧ s ≤ N then canExtendPerfectBool shift N 0 [s] (N - 1) else false

private theorem not_elem_iff_not_mem (xs : List ℤ) (c : ℤ) :
    (!xs.elem c) = true ↔ c ∉ xs := by
  simp [List.elem_eq_contains]

private theorem mem_nextPerfectTargets_iff {op : Op} {N : ℕ} {xs : List ℤ} {c : ℤ} :
    c ∈ nextPerfectTargets op N xs ↔
      1 ≤ c ∧ c ≤ N ∧ c ∉ xs ∧ ∃ a ∈ xs, ∃ b ∈ xs, op.apply? a b = some c := by
  simp only [nextPerfectTargets, List.mem_filter, List.mem_map, List.mem_range,
    Bool.and_eq_true, not_elem_iff_not_mem, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hc_not, ⟨a, ha, b, hb, happly⟩⟩
    exact ⟨by omega, by omega, hc_not, a, ha, b, hb, happly⟩
  · rintro ⟨hc1, hcN, hc_not, a, ha, b, hb, happly⟩
    exact ⟨⟨(c - 1).toNat, by omega, by omega⟩, hc_not, ⟨a, ha, b, hb, happly⟩⟩

private theorem canExtendPerfectBool_iff {shift N : ℕ} :
    ∀ (rem step : ℕ) (xs : List ℤ),
      xs.Nodup → (∀ x ∈ xs, 1 ≤ x ∧ x ≤ N) → xs.length + rem = N →
      (canExtendPerfectBool shift N step xs rem = true ↔
        ∃ moves : List (ℤ × ℤ), moves.length = rem ∧
          runMoves shift step xs.toFinset moves = some (Finset.Icc (1 : ℤ) N)) := by
  intro rem
  induction rem with
  | zero =>
    intro step xs hnodup hsub hlen
    simp only [canExtendPerfectBool, Nat.add_zero] at hlen ⊢
    have heq : xs.toFinset = Finset.Icc (1 : ℤ) N := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        have hx' := List.mem_toFinset.mp hx
        exact Finset.mem_Icc.mpr (hsub x hx')
      · rw [List.toFinset_card_of_nodup hnodup, hlen, Int.card_Icc]
        omega
    constructor
    · intro _
      exact ⟨[], rfl, by simp [heq]⟩
    · intro _
      trivial
  | succ rem ih =>
    intro step xs hnodup hsub hlen
    simp only [canExtendPerfectBool, List.any_eq_true]
    constructor
    · rintro ⟨c, hc_mem, hrec⟩
      obtain ⟨hc1, hcN, hc_not, a, ha, b, hb, happly⟩ := mem_nextPerfectTargets_iff.mp hc_mem
      have hsub' : ∀ x ∈ c :: xs, 1 ≤ x ∧ x ≤ N := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hc1, hcN⟩
        · exact hsub x hx'
      obtain ⟨moves, hmlen, hmrun⟩ :=
        (ih (step + 1) (c :: xs) (List.nodup_cons.mpr ⟨hc_not, hnodup⟩) hsub'
          (by simp; omega)).mp hrec
      refine ⟨(a, b) :: moves, by simp [hmlen], ?_⟩
      have hstep := stepMove_eq_some_of_apply (List.mem_toFinset.mpr ha)
        (List.mem_toFinset.mpr hb) happly
      rw [runMoves_cons_of_step hstep]
      simpa only [List.toFinset_cons] using hmrun
    · rintro ⟨moves, hmlen, hmrun⟩
      cases moves with
      | nil => cases hmlen
      | cons m moves =>
        have hxs_sub : xs.toFinset ⊆ Finset.Icc (1 : ℤ) N := by
          intro x hx
          exact Finset.mem_Icc.mpr (hsub x (List.mem_toFinset.mp hx))
        have hxs_card : xs.toFinset.card + (m :: moves).length = (Finset.Icc (1 : ℤ) N).card := by
          rw [List.toFinset_card_of_nodup hnodup, hmlen, Int.card_Icc]
          omega
        obtain ⟨c, s', happly, hm1, hm2, hc_not, hc_target, rfl, _, _, htail⟩ :=
          runMoves_tight_cons hxs_sub hxs_card hmrun Finset.Subset.rfl
        have hc_icc : 1 ≤ c ∧ c ≤ N := Finset.mem_Icc.mp hc_target
        have hc_mem_list : c ∈ nextPerfectTargets (Op.cycle shift step) N xs :=
          mem_nextPerfectTargets_iff.mpr
            ⟨hc_icc.1, hc_icc.2, fun h => hc_not (List.mem_toFinset.mpr h),
              m.1, List.mem_toFinset.mp hm1, m.2, List.mem_toFinset.mp hm2, happly⟩
        have hsub' : ∀ x ∈ c :: xs, 1 ≤ x ∧ x ≤ N := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hc_icc
          · exact hsub x hx'
        have hrec := (ih (step + 1) (c :: xs)
          (List.nodup_cons.mpr ⟨fun h => hc_not (List.mem_toFinset.mpr h), hnodup⟩)
          hsub' (by simp; omega)).mpr
          ⟨moves, Nat.succ.inj hmlen, by simpa only [List.toFinset_cons] using htail⟩
        exact ⟨c, hc_mem_list, hrec⟩

/-- Equivalence between `hasPerfectBool` and existence of a `shift`-perfect sequence. -/
theorem hasPerfectBool_iff (shift : ℕ) (s : ℤ) (N : ℕ) :
    hasPerfectBool shift s N = true ↔ ∃ moves, IsPerfectCycle shift s N moves := by
  rw [hasPerfectBool]
  split_ifs with hs
  · rcases hs with ⟨hs1, hsN⟩
    have hnodup : ([s] : List ℤ).Nodup := List.nodup_singleton s
    have hsub : ∀ x ∈ ([s] : List ℤ), 1 ≤ x ∧ x ≤ N := by
      intro x hx
      cases List.mem_singleton.mp hx
      exact ⟨hs1, hsN⟩
    have hlen : ([s] : List ℤ).length + (N - 1) = N := by
      simp only [List.length_singleton]
      omega
    rw [canExtendPerfectBool_iff (N - 1) 0 [s] hnodup hsub hlen]
    constructor
    · rintro ⟨moves, hmlen, hmrun⟩
      refine ⟨moves, isPerfectCycle_iff_eq_Icc.mpr ⟨hs1, hsN, hmlen, ?_⟩⟩
      simpa using hmrun
    · rintro ⟨moves, hperf⟩
      obtain ⟨_, _, hmlen, hmrun⟩ := isPerfectCycle_iff_eq_Icc.mp hperf
      exact ⟨moves, hmlen, by simpa using hmrun⟩
  · constructor
    · intro h; simp at h
    · rintro ⟨moves, hperf⟩
      exact hs ⟨hperf.1, hperf.2.1⟩

end Papers.arxiv_2610_10095

end
