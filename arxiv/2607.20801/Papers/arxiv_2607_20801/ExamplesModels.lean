module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Liell-Cock, Sam Staton, "Imprecise
   Probabilistic Programming, Precisely: Credal Sets via Graded Monads, BDDs, and
   Semiring-Parametric Inference (Functional Pearl)", arXiv:2607.20801 (v1),
   https://arxiv.org/abs/2607.20801v1, DOI: https://doi.org/10.1145/3828698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20801.Examples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Further Worked Examples: $N$-Way Ellsberg, Monty Hall, and Two-Child (§5.4, §6)

Formalizes the remaining example programs and theorems from `pearl.tex`:

1. **Scalable $N$-way Ellsberg urn (`ellsbergN`, `§5.4`)**: stick-breaking over `N - 2` Knightian
   coins (`stickBreakChain`) yielding exact credal bounds `[0, 1 - 1 / N]` for `colour = N - 1`.
2. **Monty Hall with Knightian host bias (`montyHall`, `§6.1`)**: vacuous Knightian uncertainty
   yielding the precise switching win probability `[2/3, 2/3]`.
3. **Imprecise two-child problem (`twoChild`, `§6.2`)**: conditioning via `observe` giving exact
   credal bounds `[0, 1/2]` and matching the extreme-point interpretations when the alien child
   resolves to a boy vs. a girl.

## Main declarations

- `Papers.arxiv_2607_20801.stickBreakChain`, `Papers.arxiv_2607_20801.ellsbergN`,
  `Papers.arxiv_2607_20801.intervalProbability_ellsbergN_last`,
  `Papers.arxiv_2607_20801.exists_isSortedGrade_length`,
  `Papers.arxiv_2607_20801.ellsbergN_last_witness`: $N$-way stick-breaking Ellsberg family.
- `Papers.arxiv_2607_20801.Door`, `Papers.arxiv_2607_20801.montyHall`,
  `Papers.arxiv_2607_20801.intervalProbability_montyHall`: Monty Hall with Knightian host bias.
- `Papers.arxiv_2607_20801.twoChild`, `Papers.arxiv_2607_20801.intervalProbability_twoChild`:
  imprecise two-child problem with conditioning.

## Source correspondence

- `pearl.tex` §5.4 (`\label{sec:performance}`, $N$-way Ellsberg urn), §6.1
  (`\label{sec:montyhall}`, `montyHall`), and §6.2 (`\label{sec:twochild}`, `twoChild`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_20801

/-! ### 4. Scalable $N$-Way Stick-Breaking Ellsberg Urn (§5.4) -/

/-- Stick-breaking chain over a strictly sorted list `g` of Knightian coins, returning outcome `1`
if the first firing coin is at index `1`, ..., `g.length + 1` if no coin fires (`§5.4`). -/
def stickBreakChain : {g : List KnightName} → IsSortedGrade g → Imp g ℕ
  | [], _ => Imp.impReturn 1
  | n :: ns, hsort =>
    Imp.impBind (mergeGrades_singleton_cons hsort) (knight n) fun chosen ↦
      Imp.impBind (mergeGrades_nil_right ns)
        (stickBreakChain ((isSortedGrade_iff _).mpr
          (List.pairwise_cons.mp ((isSortedGrade_iff _).mp hsort)).2))
        fun k ↦ Imp.impReturn (if chosen then 1 else k + 1)

@[simp]
theorem stickBreakChain_nil (hg : IsSortedGrade [] := isSortedGrade_nil) :
    stickBreakChain hg = Imp.impReturn 1 := by rfl

theorem stickBreakChain_cons (n : KnightName) (ns : List KnightName)
    (hsort : IsSortedGrade (n :: ns)) :
    stickBreakChain hsort =
      Imp.impBind (mergeGrades_singleton_cons hsort) (knight n) fun chosen ↦
        Imp.impBind (mergeGrades_nil_right ns)
          (stickBreakChain ((isSortedGrade_iff _).mpr
            (List.pairwise_cons.mp ((isSortedGrade_iff _).mp hsort)).2))
          fun k ↦ Imp.impReturn (if chosen then 1 else k + 1) := by rfl

/-- Total mass of `stickBreakChain` is `1` under every valuation. -/
theorem totalMassOfImp_stickBreakChain {g : List KnightName} (hg : IsSortedGrade g)
    (v : KnightValuation) :
    totalMassOfImp (stickBreakChain hg) v = 1 := by
  induction g with
  | nil =>
    simp [stickBreakChain, totalMassOfImp_def]
  | cons n ns ih =>
    have hns : IsSortedGrade ns :=
      (isSortedGrade_iff _).mpr (List.pairwise_cons.mp ((isSortedGrade_iff _).mp hg)).2
    rw [stickBreakChain, totalMassOfImp_bind]
    simp only [knight_def, weightedOutcomes_impKnight, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, one_mul, add_zero]
    rw [totalMassOfImp_bind]
    have hret : ∀ k : ℕ, totalMassOfImp (Imp.impReturn (if v n then 1 else k + 1)) v = 1 :=
      fun k ↦ by simp [totalMassOfImp_def]
    simp only [hret, mul_one]
    have hih := ih hns
    rw [totalMassOfImp_def] at hih
    have hmap_eq : ((weightedOutcomes (stickBreakChain hns) v).map fun p ↦ p.2).sum = 1 := hih
    exact hmap_eq

/-- Unnormalized probability mass of `stickBreakChain` for outcome `c` (`§5.4`). -/
theorem massOfImp_stickBreakChain {g : List KnightName} (hg : IsSortedGrade g)
    (v : KnightValuation) (c : ℕ) :
    massOfImp (stickBreakChain hg) v c =
      if (∀ n ∈ g, v n = false) then (if c = g.length + 1 then 1 else 0)
      else if ∃ (k : ℕ) (hk : k < g.length),
          (∀ i (hi : i < k), v (g[i]'(Nat.lt_trans hi hk)) = false) ∧
            v (g[k]'hk) = true ∧ c = k + 1
      then 1 else 0 := by
  induction g generalizing c with
  | nil =>
    by_cases hc : c = 1
    · simp [stickBreakChain, massOfImp_def, hc]
    · simp [stickBreakChain, massOfImp_def, hc, Ne.symm hc]
  | cons n ns ih =>
    have hns : IsSortedGrade ns :=
      (isSortedGrade_iff _).mpr (List.pairwise_cons.mp ((isSortedGrade_iff _).mp hg)).2
    cases hvn : v n with
    | true =>
      have hnot_all : ¬(∀ x ∈ n :: ns, v x = false) := by
        intro hall
        have := hall n List.mem_cons_self
        rw [hvn] at this
        cases this
      have hex_iff : (∃ (k : ℕ) (hk : k < (n :: ns).length),
          (∀ i (hi : i < k), v ((n :: ns)[i]'(Nat.lt_trans hi hk)) = false) ∧
            v ((n :: ns)[k]'hk) = true ∧ c = k + 1) ↔
          c = 1 := by
        constructor
        · rintro ⟨k, _, hlt, _, rfl⟩
          cases k with
          | zero => rfl
          | succ k =>
            have := hlt 0 (Nat.zero_lt_succ k)
            simp [hvn] at this
        · rintro rfl
          exact ⟨0, Nat.zero_lt_succ _, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, hvn, rfl⟩
      simp only [hnot_all, ↓reduceIte, hex_iff]
      rw [stickBreakChain, massOfImp_bind]
      simp only [knight_def, weightedOutcomes_impKnight, hvn, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, one_mul, add_zero, massOfImp_bind, ↓reduceIte,
        massOfImp_impReturn]
      have htot := totalMassOfImp_stickBreakChain hns v
      rw [totalMassOfImp_def] at htot
      by_cases hc1 : c = 1
      · simp only [hc1, ↓reduceIte, mul_one]
        exact htot
      · simp [hc1, Ne.symm hc1]
    | false =>
      have hstep_mass : massOfImp (stickBreakChain hg) v c =
          match c with
          | 0 => 0
          | c' + 1 => massOfImp (stickBreakChain hns) v c' := by
        rw [stickBreakChain, massOfImp_bind]
        simp only [knight_def, weightedOutcomes_impKnight, hvn, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, one_mul, add_zero, massOfImp_bind, Bool.false_eq_true,
          ↓reduceIte]
        cases c with
        | zero =>
          simp [massOfImp_impReturn]
        | succ c' =>
          dsimp only
          rw [massOfImp_def]
          induction weightedOutcomes (stickBreakChain hns) v with
          | nil => simp
          | cons p ps ihp =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons, ihp]
            by_cases hpc : p.1 = c' <;> simp [hpc]
      rw [hstep_mass]
      cases c with
      | zero =>
        simp [hvn]
      | succ c' =>
        dsimp only
        rw [ih hns c']
        have hall_iff : (∀ x ∈ n :: ns, v x = false) ↔ (∀ x ∈ ns, v x = false) := by
          simp [hvn]
        have hex_iff : (∃ (k : ℕ) (hk : k < (n :: ns).length),
            (∀ i (hi : i < k), v ((n :: ns)[i]'(Nat.lt_trans hi hk)) = false) ∧
              v ((n :: ns)[k]'hk) = true ∧ c' + 1 = k + 1) ↔
            (∃ (k : ℕ) (hk : k < ns.length),
              (∀ i (hi : i < k), v (ns[i]'(Nat.lt_trans hi hk)) = false) ∧
                v (ns[k]'hk) = true ∧ c' = k + 1) := by
          constructor
          · rintro ⟨k, hk, hlt, hvk, hceq⟩
            cases k with
            | zero =>
              simp [hvn] at hvk
            | succ k' =>
              exact ⟨k', Nat.lt_of_succ_lt_succ hk,
                fun i hi ↦ hlt (i + 1) (Nat.succ_lt_succ hi), hvk, Nat.succ.inj hceq⟩
          · rintro ⟨k', hk', hlt', hvk', rfl⟩
            refine ⟨k' + 1, Nat.succ_lt_succ hk', fun i hi ↦ ?_, hvk', rfl⟩
            cases i with
            | zero => exact hvn
            | succ i' => exact hlt' i' (Nat.lt_of_succ_lt_succ hi)
        by_cases hall : ∀ x ∈ ns, v x = false
        · have hall' : ∀ x ∈ n :: ns, v x = false := hall_iff.mpr hall
          simp only [eq_true hall, eq_true hall', ↓reduceIte, List.length_cons,
            Nat.add_right_cancel_iff]
        · have hall' : ¬(∀ x ∈ n :: ns, v x = false) := fun h ↦ hall (hall_iff.mp h)
          simp only [eq_false hall, eq_false hall', ↓reduceIte]
          by_cases hex : ∃ (k : ℕ) (hk : k < ns.length),
              (∀ i (hi : i < k), v (ns[i]'(Nat.lt_trans hi hk)) = false) ∧
                v (ns[k]'hk) = true ∧ c' = k + 1
          · simp only [eq_true hex, eq_true (hex_iff.mpr hex), ↓reduceIte]
          · have hex' : ¬∃ (k : ℕ) (hk : k < (n :: ns).length),
                (∀ i (hi : i < k), v ((n :: ns)[i]'(Nat.lt_trans hi hk)) = false) ∧
                  v ((n :: ns)[k]'hk) = true ∧ c' + 1 = k + 1 :=
              fun h ↦ hex (hex_iff.mp h)
            simp only [eq_false hex, eq_false hex', ↓reduceIte]

/-- Scalable $N$-way Ellsberg urn over `N - 2` Knightian stick-breaking coins (`§5.4`). -/
noncomputable def ellsbergN (n : ℕ) {g : List KnightName} (hg : IsSortedGrade g) : Imp g ℕ :=
  Imp.impBind (mergeGrades_nil_right g) (stickBreakChain hg) fun sb ↦
    Imp.impBind (mergeGrades_nil_left []) (flip (1 / (n : ℝ))) fun isZero ↦
      Imp.impReturn (if isZero then 0 else sb)

theorem ellsbergN_def (n : ℕ) {g : List KnightName} (hg : IsSortedGrade g) :
    ellsbergN n hg =
      Imp.impBind (mergeGrades_nil_right g) (stickBreakChain hg) fun sb ↦
        Imp.impBind (mergeGrades_nil_left []) (flip (1 / (n : ℝ))) fun isZero ↦
          Imp.impReturn (if isZero then 0 else sb) := by rfl

/-- Total mass of `ellsbergN` is `1` under every valuation (`§5.4`). -/
theorem totalMassOfImp_ellsbergN (n : ℕ) {g : List KnightName} (hg : IsSortedGrade g)
    (v : KnightValuation) :
    totalMassOfImp (ellsbergN n hg) v = 1 := by
  have hsb := totalMassOfImp_stickBreakChain hg v
  rw [totalMassOfImp_def] at hsb
  rw [ellsbergN, totalMassOfImp_bind]
  have hinner : ∀ sb : ℕ,
      totalMassOfImp (Imp.impBind (mergeGrades_nil_left []) (flip (1 / (n : ℝ))) fun isZero ↦
        Imp.impReturn (if isZero then 0 else sb)) v = 1 := by
    intro sb
    rw [totalMassOfImp_bind]
    simp only [flip_def, weightedOutcomes_impFlip, totalMassOfImp_def, weightedOutcomes_impReturn,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring
  simp only [hinner, mul_one]
  exact hsb

private lemma foldl_bounds_ellsbergN (g : List KnightName) (hiVal : ℝ) (hnonneg : 0 ≤ hiVal)
    (l : List KnightValuation) (lo hi : ℝ)
    (hmem : ∀ v ∈ l, (if ∀ x ∈ g, v x = false then hiVal else 0) ∈ Set.Icc (0 : ℝ) hiVal)
    (hlo0 : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi1 : hi ≤ hiVal)
    (hmin : (∃ v ∈ l, (if ∀ x ∈ g, v x = false then hiVal else 0) = 0) ∨ lo = 0)
    (hmax : (∃ v ∈ l, (if ∀ x ∈ g, v x = false then hiVal else 0) = hiVal) ∨ hi = hiVal) :
    (l.map fun v ↦ if ∀ x ∈ g, v x = false then hiVal else 0).foldl min lo = 0 ∧
    (l.map fun v ↦ if ∀ x ∈ g, v x = false then hiVal else 0).foldl max hi = hiVal := by
  induction l generalizing lo hi with
  | nil =>
    rcases hmin with ⟨_, hmem, _⟩ | rfl
    · simp at hmem
    · rcases hmax with ⟨_, hmem, _⟩ | rfl
      · simp at hmem
      · exact ⟨rfl, rfl⟩
  | cons v vs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hv_in := hmem v List.mem_cons_self
    let val := if ∀ x ∈ g, v x = false then hiVal else 0
    have hmin_next : (∃ w ∈ vs, (if ∀ x ∈ g, w x = false then hiVal else 0) = 0) ∨
        min lo val = 0 := by
      rcases hmin with ⟨w, hw, hweq⟩ | rfl
      · rcases List.mem_cons.mp hw with rfl | hw'
        · right
          dsimp only [val]
          rw [hweq]
          exact min_eq_right hlo0
        · left; exact ⟨w, hw', hweq⟩
      · right; exact min_eq_left hv_in.1
    have hmax_next : (∃ w ∈ vs, (if ∀ x ∈ g, w x = false then hiVal else 0) = hiVal) ∨
        max hi val = hiVal := by
      rcases hmax with ⟨w, hw, hweq⟩ | rfl
      · rcases List.mem_cons.mp hw with rfl | hw'
        · right
          dsimp only [val]
          rw [hweq]
          exact max_eq_right hhi1
        · left; exact ⟨w, hw', hweq⟩
      · right; exact max_eq_left hv_in.2
    exact ih (min lo val) (max hi val)
      (fun w hw ↦ hmem w (List.mem_cons_of_mem v hw))
      (le_min hlo0 hv_in.1)
      (le_trans (min_le_left _ _) (le_trans hlohi (le_max_left _ _)))
      (max_le hhi1 hv_in.2) hmin_next hmax_next

/-- For `n ≥ 3` and `g.length = n - 2`, the credal interval for `colour = n - 1` in `ellsbergN`
is `[0, 1 - 1 / n]` (`§5.4`). -/
theorem intervalProbability_ellsbergN_last {n : ℕ} (hn : 3 ≤ n)
    {g : List KnightName} (hg : IsSortedGrade g) (hlen : g.length = n - 2) :
    intervalProbability (ellsbergN n hg) (fun c ↦ decide (c = n - 1)) =
      (0, 1 - 1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hclamp : clamp01 (1 / (n : ℝ)) = 1 / (n : ℝ) :=
    clamp01_eq_of_mem_Icc (by positivity)
      (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n)) (le_of_lt hn_pos))
  have hprob_val : ∀ v : KnightValuation,
      (((weightedOutcomes (ellsbergN n hg) v).filter
          fun p ↦ decide (p.1 = n - 1)).map Prod.snd).sum /
        totalMassOfImp (ellsbergN n hg) v =
      if ∀ x ∈ g, v x = false then 1 - 1 / (n : ℝ) else 0 := by
    intro v
    rw [totalMassOfImp_ellsbergN, div_one]
    have hmass_eq : (((weightedOutcomes (ellsbergN n hg) v).filter
        fun p ↦ decide (p.1 = n - 1)).map Prod.snd).sum =
        massOfImp (ellsbergN n hg) v (n - 1) := by rw [massOfImp_def]
    rw [hmass_eq, ellsbergN, massOfImp_bind]
    have h0_ne : (0 : ℕ) ≠ n - 1 := by omega
    have hinner : ∀ sb : ℕ,
        massOfImp (Imp.impBind (mergeGrades_nil_left []) (flip (1 / (n : ℝ))) fun isZero ↦
          Imp.impReturn (if isZero then 0 else sb)) v (n - 1) =
        (if sb = n - 1 then 1 - 1 / (n : ℝ) else 0) := by
      intro sb
      rw [massOfImp_bind]
      simp only [flip_def, weightedOutcomes_impFlip, massOfImp_impReturn,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, hclamp, eq_false h0_ne, mul_zero, zero_add]
      by_cases hsb : sb = n - 1 <;> simp [hsb]
    simp only [hinner]
    have hsum_sb : ((weightedOutcomes (stickBreakChain hg) v).map fun p ↦
        p.2 * if p.1 = n - 1 then 1 - 1 / (n : ℝ) else 0).sum =
        massOfImp (stickBreakChain hg) v (n - 1) * (1 - 1 / (n : ℝ)) := by
      rw [massOfImp_def]
      induction weightedOutcomes (stickBreakChain hg) v with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
        by_cases hp : p.1 = n - 1 <;> simp [hp]; ring
    rw [hsum_sb, massOfImp_stickBreakChain hg v (n - 1)]
    have hlen_eq : g.length + 1 = n - 1 := by omega
    rw [hlen_eq]
    by_cases hall : ∀ x ∈ g, v x = false
    · simp [hall]
    · have hnot_ex : ¬∃ (k : ℕ) (hk : k < g.length),
          (∀ i (hi : i < k), v (g[i]'(Nat.lt_trans hi hk)) = false) ∧
            v (g[k]'hk) = true ∧ n - 1 = k + 1 := by
        rintro ⟨k, hk, _, _, hceq⟩
        omega
      simp only [eq_false hall, eq_false hnot_ex, ↓reduceIte, zero_mul]
  have hnonneg_hi : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n)) (le_of_lt hn_pos)
    linarith
  have hfilt : (allValuations g).filter (fun v ↦ decide (totalMassOfImp (ellsbergN n hg) v ≠ 0)) =
      allValuations g := by
    apply List.filter_eq_self.mpr
    intro v _
    rw [totalMassOfImp_ellsbergN]
    exact decide_eq_true one_ne_zero
  simp only [intervalProbability_def, hfilt]
  have hmap_eq : ((allValuations g).map fun v ↦
      (((weightedOutcomes (ellsbergN n hg) v).filter fun p ↦ decide (p.1 = n - 1)).map
        Prod.snd).sum / totalMassOfImp (ellsbergN n hg) v) =
      (allValuations g).map fun v ↦ if ∀ x ∈ g, v x = false then 1 - 1 / (n : ℝ) else 0 :=
    List.map_congr_left fun v _ ↦ hprob_val v
  rw [hmap_eq]
  rcases exists_mem_allValuations_eqOn g (fun _ ↦ true) with ⟨vTrue, hvTrue_mem, hvTrue_eq⟩
  rcases exists_mem_allValuations_eqOn g (fun _ ↦ false) with ⟨vFalse, hvFalse_mem, hvFalse_eq⟩
  cases hvals : allValuations g with
  | nil =>
    rw [hvals] at hvFalse_mem
    simp at hvFalse_mem
  | cons v₀ vs =>
    simp only [List.map_cons]
    have hv₀_in : (if ∀ x ∈ g, v₀ x = false then 1 - 1 / (n : ℝ) else 0) ∈
        Set.Icc (0 : ℝ) (1 - 1 / (n : ℝ)) := by
      split_ifs
      · exact ⟨hnonneg_hi, le_refl _⟩
      · exact ⟨le_refl _, hnonneg_hi⟩
    have hall_in : ∀ w ∈ vs, (if ∀ x ∈ g, w x = false then 1 - 1 / (n : ℝ) else 0) ∈
        Set.Icc (0 : ℝ) (1 - 1 / (n : ℝ)) := by
      intro w _
      split_ifs
      · exact ⟨hnonneg_hi, le_refl _⟩
      · exact ⟨le_refl _, hnonneg_hi⟩
    have hmin0 : (∃ w ∈ vs, (if ∀ x ∈ g, w x = false then 1 - 1 / (n : ℝ) else 0) = 0) ∨
        (if ∀ x ∈ g, v₀ x = false then 1 - 1 / (n : ℝ) else 0) = 0 := by
      rw [hvals] at hvTrue_mem
      have hnot_f : ¬∀ x ∈ g, vTrue x = false := by
        cases g with
        | nil => simp at hlen; omega
        | cons x xs =>
          intro h
          have hx := h x List.mem_cons_self
          have hxt := hvTrue_eq x List.mem_cons_self
          rw [hxt] at hx
          cases hx
      have heq0 : (if ∀ x ∈ g, vTrue x = false then 1 - 1 / (n : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot_f
      rcases List.mem_cons.mp hvTrue_mem with rfl | hmem'
      · right; exact heq0
      · left; exact ⟨vTrue, hmem', heq0⟩
    have hmax1 : (∃ w ∈ vs,
          (if ∀ x ∈ g, w x = false then 1 - 1 / (n : ℝ) else 0) = 1 - 1 / (n : ℝ)) ∨
        (if ∀ x ∈ g, v₀ x = false then 1 - 1 / (n : ℝ) else 0) = 1 - 1 / (n : ℝ) := by
      rw [hvals] at hvFalse_mem
      have heq1 : (if ∀ x ∈ g, vFalse x = false then 1 - 1 / (n : ℝ) else 0) =
          1 - 1 / (n : ℝ) :=
        ite_eq_left_iff.mpr fun h ↦ absurd hvFalse_eq h
      rcases List.mem_cons.mp hvFalse_mem with rfl | hmem'
      · right; exact heq1
      · left; exact ⟨vFalse, hmem', heq1⟩
    have hres := foldl_bounds_ellsbergN g (1 - 1 / (n : ℝ)) hnonneg_hi vs _ _
      hall_in hv₀_in.1 (le_refl _) hv₀_in.2 hmin0 hmax1
    exact Prod.ext hres.1 hres.2

private lemma replicate_lt_replicate {α : Type*} [LT α] (a : α) {m n : ℕ} (h : m < n) :
    List.replicate m a < List.replicate n a := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ n => exact List.Lex.nil
  | succ m ih =>
    cases n with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ n => exact List.Lex.cons (ih (Nat.lt_of_succ_lt_succ h))

/-- For every `k : ℕ`, there exists a strictly sorted grade of length `k`. -/
theorem exists_isSortedGrade_length (k : ℕ) :
    ∃ g : List KnightName, IsSortedGrade g ∧ g.length = k := by
  refine ⟨(List.range k).map fun i ↦ String.ofList (List.replicate (i + 1) 'a'), ?_, by simp⟩
  rw [isSortedGrade_iff, List.pairwise_iff_getElem]
  intro i j _ _ hij
  simp only [List.getElem_map, List.getElem_range]
  rw [← String.toList_lt_toList_iff, String.toList_ofList, String.toList_ofList]
  exact replicate_lt_replicate 'a' (Nat.succ_lt_succ hij)

/-- Non-vacuity witness for `intervalProbability_ellsbergN_last` for arbitrary `n ≥ 3`. -/
theorem ellsbergN_last_witness (n : ℕ) (hn : 3 ≤ n) :
    ∃ (g : List KnightName) (hg : IsSortedGrade g),
      g.length = n - 2 ∧
      intervalProbability (ellsbergN n hg) (fun c ↦ decide (c = n - 1)) =
        (0, 1 - 1 / (n : ℝ)) := by
  rcases exists_isSortedGrade_length (n - 2) with ⟨g, hg, hlen⟩
  exact ⟨g, hg, hlen, intervalProbability_ellsbergN_last hn hg hlen⟩

/-! ### 5. Monty Hall with Knightian Host Bias (§6.1) -/

/-- Three doors in the Monty Hall problem (`§6.1`). -/
inductive Door where
  | door1 : Door
  | door2 : Door
  | door3 : Door
  deriving DecidableEq, Repr

/-- Monty Hall program with unknown host tie-breaking bias (`montyHall :: Imp '["host_bias"] Bool`
in `§6.1`). -/
noncomputable def montyHall : Imp ["host_bias"] Bool :=
  bindG (g := ["host_bias"]) (flip (1 / 3)) fun c1 ↦
    bindG (g := ["host_bias"]) (flip (1 / 2)) fun c2 ↦
      bindG (g := ["host_bias"]) (knight "host_bias") fun hostBias ↦
        let car : Door := if c1 then .door1 else if c2 then .door2 else .door3
        let host : Door :=
          match car with
          | .door1 => if hostBias then .door2 else .door3
          | .door2 => .door3
          | .door3 => .door2
        let switchTo : Door :=
          match host with
          | .door1 => .door1
          | .door2 => .door3
          | .door3 => .door2
        Imp.impReturn (decide (switchTo = car))

theorem montyHall_def :
    montyHall =
      bindG (g := ["host_bias"]) (flip (1 / 3)) fun c1 ↦
        bindG (g := ["host_bias"]) (flip (1 / 2)) fun c2 ↦
          bindG (g := ["host_bias"]) (knight "host_bias") fun hostBias ↦
            let car : Door := if c1 then .door1 else if c2 then .door2 else .door3
            let host : Door :=
              match car with
              | .door1 => if hostBias then .door2 else .door3
              | .door2 => .door3
              | .door3 => .door2
            let switchTo : Door :=
              match host with
              | .door1 => .door1
              | .door2 => .door3
              | .door3 => .door2
            Imp.impReturn (decide (switchTo = car)) := by rfl

/-- Host bias is vacuous: under every Knightian valuation, switching wins with probability `2/3`
(`§6.1`). -/
theorem condProbOfImp_montyHall (v : KnightValuation) :
    condProbOfImp montyHall v true = 2 / 3 := by
  cases hv : v "host_bias" <;>
    simp [condProbOfImp_def, montyHall, bindG_def, flip_def, knight_def, totalMassOfImp_def,
      massOfImp_def, weightedOutcomes_impBind, weightedOutcomes_impFlip,
      weightedOutcomes_impKnight, weightedOutcomes_impReturn, clamp01_inv_three,
      clamp01_inv_two, hv] <;>
    norm_num

/-- Switching wins with exact probability `2/3` independent of host bias (`§6.1`). -/
theorem intervalProbability_montyHall :
    intervalProbability montyHall id = (2 / 3, 2 / 3) := by
  simp only [intervalProbability_def, allValuations_cons, allValuations_nil, montyHall, bindG_def,
    flip_def, knight_def, totalMassOfImp_def, weightedOutcomes_impBind, weightedOutcomes_impFlip,
    weightedOutcomes_impKnight, weightedOutcomes_impReturn, clamp01_one_third, clamp01_one_half]
  norm_num

/-! ### 6. The Imprecise Two-Child Problem (§6.2) -/

/-- Imprecise two-child problem with one human child (`flip 0.5`), one Knightian child
(`knight "alien"`), and conditioning `observe (humanBoy || alienBoy)` (`twoChild` in `§6.2`). -/
noncomputable def twoChild : Imp ["alien"] Bool :=
  bindG (g := ["alien"]) (flip (1 / 2)) fun humanBoy ↦
    bindG (g := ["alien"]) (knight "alien") fun alienBoy ↦
      bindG (g := []) (observe (humanBoy || alienBoy)) fun _ ↦
        Imp.impReturn (humanBoy && alienBoy)

theorem twoChild_def :
    twoChild =
      bindG (g := ["alien"]) (flip (1 / 2)) fun humanBoy ↦
        bindG (g := ["alien"]) (knight "alien") fun alienBoy ↦
          bindG (g := []) (observe (humanBoy || alienBoy)) fun _ ↦
            Imp.impReturn (humanBoy && alienBoy) := by rfl

/-- Extreme-point interpretations for `twoChild` (`§6.2`): conditioning is feasible under both
alien resolutions, giving `1/2` when `v "alien" = true` and `0` when `v "alien" = false`. -/
theorem condProbOfImp_twoChild_extremes (v : KnightValuation) :
    totalMassOfImp twoChild v ≠ 0 ∧
      condProbOfImp twoChild v true = if v "alien" then 1 / 2 else 0 := by
  cases hv : v "alien" <;>
    simp [condProbOfImp_def, twoChild, bindG_def, flip_def, knight_def, observe_def,
      totalMassOfImp_def, massOfImp_def, weightedOutcomes_impBind, weightedOutcomes_impFlip,
      weightedOutcomes_impKnight, weightedOutcomes_impObserve, weightedOutcomes_impReturn,
      clamp01_inv_two, hv]

/-- Conditional probability that both children are boys lies in `[0, 1/2]` (`§6.2`). -/
theorem intervalProbability_twoChild :
    intervalProbability twoChild id = (0, 1 / 2) := by
  simp only [intervalProbability_def, allValuations_cons, allValuations_nil, twoChild, bindG_def,
    flip_def, knight_def, observe_def, totalMassOfImp_def, weightedOutcomes_impBind,
    weightedOutcomes_impFlip, weightedOutcomes_impKnight, weightedOutcomes_impObserve,
    weightedOutcomes_impReturn, clamp01_one_half]
  norm_num

end Papers.arxiv_2607_20801
