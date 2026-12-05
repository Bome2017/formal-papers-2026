module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingying Zhu, Serge Richard, "Elementary
   cellular automata: spectral properties of Koopman operator for finite periodic realizations",
   arXiv:2610.10967, https://arxiv.org/abs/2610.10967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Multiset.Basic
public import Papers.arxiv_2610_10967.Basic
public import Papers.arxiv_2610_10967.TransitionNetwork
public import Papers.arxiv_2610_10967.KoopmanOperator
public import Papers.arxiv_2610_10967.KoopmanSpectrum
public import Papers.arxiv_2610_10967.Classification
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Multiset.Count
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Category I Spectra, Erratum Witness, and Canonical Category II/III Examples

Formalizes the remaining spectral classification claims of Section 3 of Zhu and Richard
(`arXiv:2610.10967`) under standard Lean axioms:
1. Exact cycle length spectra for Category `I_{1/2}` Rules `32` and `160` for all `n ≥ 4`.
2. Category I spectral summary (`Γ_{R_n}` bounds, `σ(K_{R_n}) ⊆ {0, 1, -1}`, and exact algebraic
   multiplicities of `1` and `-1`) for all `n ≥ 4` and all Category I representatives
   `{0, 8, 32, 128, 136, 160}`.
3. Source erratum witness (`ECA.tex:679`): for Rule `160` and odd `n ≥ 4` (explicitly `n = 5`),
   eigenvalue `1` has algebraic and geometric multiplicity `2`, refuting the paper's claim of
   multiplicity `1`.
4. Exact cycle length spectra and root multiplicities for canonical Category `II_1` (Rule `204`),
   Category `II_2` (Rule `51`), and Category `III_{1/2}` (Rule `15`) examples for all `n ≥ 4`.

## Main declarations

- `Papers.«arxiv-2610.10967».cycleLengthSpectrum_rule32`,
  `Papers.«arxiv-2610.10967».cycleLengthSpectrum_rule160`: Exact spectra for Category `I_{1/2}`.
- `Papers.«arxiv-2610.10967».rootMultiplicity_neg_one_charpoly_koopmanOp`,
  `Papers.«arxiv-2610.10967».categoryI_cycleLengthSpectrum_bounds`,
  `Papers.«arxiv-2610.10967».categoryI_spectrum_subset_zero_one_negOne`,
  `Papers.«arxiv-2610.10967».categoryI_1_rootMultiplicity`,
  `Papers.«arxiv-2610.10967».categoryI_2_rootMultiplicity`,
  `Papers.«arxiv-2610.10967».categoryI_half_rule32_rootMultiplicity`,
  `Papers.«arxiv-2610.10967».categoryI_half_rule160_rootMultiplicity`: Category I spectral
  characterization and exact multiplicities.
- `Papers.«arxiv-2610.10967».rule160_odd_rootMultiplicity_one_eq_two`,
  `Papers.«arxiv-2610.10967».rule160_n5_erratum_witness`: Erratum witness at `ECA.tex:679`.
- `Papers.«arxiv-2610.10967».cycleLengthSpectrum_rule204`,
  `Papers.«arxiv-2610.10967».cycleLengthSpectrum_rule51`,
  `Papers.«arxiv-2610.10967».cycleLengthSpectrum_rule15_parity`: Exact Category `II_1`, `II_2`,
  and `III_{1/2}` examples.

## Source correspondence

- `ECA.tex`, Section 3 (`\label{sec_classification}`: Category I,
  Category II, and Category III paragraphs).
- For Category `I_{1/2}` (Rules `32` and `160`) and odd `n ≥ 4`, Section 3 (`ECA.tex:679`) states
  that the Koopman spectrum excluding `0` consists solely of `1` with multiplicity `1`. This
  holds for Rule `32`, whereas for Rule `160` both uniform states `0...0` and `1...1` are fixed,
  giving `Γ_{160_n} = {1, 1}` and algebraic and geometric multiplicity `2` for eigenvalue `1`
  (`rule160_odd_rootMultiplicity_one_eq_two`, `rule160_n5_erratum_witness`; see `README.md`).
-/

public section

namespace Papers.arxiv_2610_10967

open Function Dynamics Polynomial

/-! ### Private Helpers for State Trajectories and Spectrum Constructions -/

private def constState (n : ℕ) (b : Bool) : State n := fun _ ↦ b
private def altState0 (n : ℕ) : State n := fun j ↦ decide (Odd j.val)
private def altState1 (n : ℕ) : State n := fun j ↦ decide (Even j.val)

private lemma rightNeighbor_iterate_val {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    ((rightNeighbor^[k]) j).val = (j.val + k) % n := by
  induction k generalizing j with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, rightNeighbor_def]
    simp only [Nat.mod_add_mod]
    congr 1
    omega

private lemma leftNeighbor_iterate_val {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    ((leftNeighbor^[k]) j).val = (j.val + k * (n - 1)) % n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  induction k generalizing j with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, leftNeighbor_def]
    simp only [Nat.mod_add_mod]
    congr 1
    have : k + 1 = 1 + k := by omega
    rw [this, Nat.add_mul, one_mul]
    omega

private lemma rightNeighbor_leftNeighbor_iterate {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    rightNeighbor ((leftNeighbor^[k + 1]) j) = (leftNeighbor^[k]) j := by
  induction k generalizing j with
  | zero => exact rightNeighbor_leftNeighbor j
  | succ k ih =>
    rw [Function.iterate_succ_apply leftNeighbor (k + 1) j]
    exact ih (leftNeighbor j)

private lemma rightNeighbor_iterate_leftNeighbor_iterate {n : ℕ} [NeZero n]
    (k : ℕ) (j : Fin n) :
    (rightNeighbor^[k]) ((leftNeighbor^[k]) j) = j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply rightNeighbor k,
      Function.iterate_succ_apply' leftNeighbor k,
      rightNeighbor_leftNeighbor]
    exact ih j

private lemma even_leftNeighbor_iff {m : ℕ} (hm : 0 < m) (j : Fin (m + m)) :
    have : NeZero (m + m) := ⟨by omega⟩
    Even (leftNeighbor j).val ↔ ¬ Even j.val := by
  have : NeZero (m + m) := ⟨by omega⟩
  simp only [leftNeighbor_def]
  have hlt := j.isLt
  by_cases hj0 : j.val = 0
  · simp only [hj0, zero_add, Nat.mod_eq_of_lt (by omega : m + m - 1 < m + m),
      Even.zero, not_true_eq_false, iff_false]
    rintro ⟨a, ha⟩
    omega
  · have hmod : (j.val + (m + m) - 1) % (m + m) = j.val - 1 := by
      have : j.val + (m + m) - 1 = (j.val - 1) + (m + m) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    by_cases hje : Even j.val
    · obtain ⟨a, ha⟩ := hje
      have ho : ¬ Even (j.val - 1) := by
        rw [Nat.not_even_iff_odd]
        exact ⟨a - 1, by omega⟩
      exact iff_of_false ho (not_not.mpr ⟨a, ha⟩)
    · rw [Nat.not_even_iff_odd] at hje
      obtain ⟨a, ha⟩ := hje
      simp [ha]

private lemma even_rightNeighbor_iff {m : ℕ} (hm : 0 < m) (j : Fin (m + m)) :
    have : NeZero (m + m) := ⟨by omega⟩
    Even (rightNeighbor j).val ↔ ¬ Even j.val := by
  have : NeZero (m + m) := ⟨by omega⟩
  simp only [rightNeighbor_def]
  have hlt := j.isLt
  by_cases hlast : j.val + 1 = m + m
  · rw [hlast, Nat.mod_self]
    simp only [Even.zero, true_iff, Nat.not_even_iff_odd]
    exact ⟨m - 1, by omega⟩
  · rw [Nat.mod_eq_of_lt (by omega), Nat.even_add_one]

private lemma altState_neighbors {m : ℕ} (hm : 0 < m) (j : Fin (m + m)) :
    have : NeZero (m + m) := ⟨by omega⟩
    altState0 (m + m) (leftNeighbor j) = altState1 (m + m) j ∧
    altState0 (m + m) (rightNeighbor j) = altState1 (m + m) j ∧
    altState1 (m + m) (leftNeighbor j) = altState0 (m + m) j ∧
    altState1 (m + m) (rightNeighbor j) = altState0 (m + m) j := by
  have : NeZero (m + m) := ⟨by omega⟩
  have hl := even_leftNeighbor_iff hm j
  have hr := even_rightNeighbor_iff hm j
  simp only [altState0, altState1, Nat.not_even_iff_odd.symm]
  by_cases hje : Even j.val <;> simp_all

private lemma spectrum_eq_singleton_one {α : Type*} [Finite α] (T : α → α) (z : α)
    (hz : T z = z) (hall : ∀ u : α, ∃ k : ℕ, (T^[k]) u = z) :
    cycleLengthSpectrum T = ({1} : Multiset ℕ) := by
  let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
  let q₀ := Quotient.mk (funcGraphSetoid T) z
  have huniv : (Finset.univ : Finset (Quotient (funcGraphSetoid T))) = {q₀} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    refine Quotient.inductionOn q fun u ↦ ?_
    obtain ⟨k, hk⟩ := hall u
    exact Quotient.sound ⟨k, 0, hk⟩
  have hz_per : z ∈ periodicPts T := mk_mem_periodicPts zero_lt_one hz
  rw [cycleLengthSpectrum_def, huniv, Finset.singleton_val, Multiset.map_singleton,
    componentCycleLength_eq_minimalPeriod T hz_per, minimalPeriod_eq_one_iff_isFixedPt.mpr hz]

private lemma minimalPeriod_two_of_swap {α : Type*} (T : α → α) (a₀ a₁ : α)
    (ha₀ : T a₀ = a₁) (ha₁ : T a₁ = a₀) (hne : a₀ ≠ a₁) :
    a₀ ∈ periodicPts T ∧ minimalPeriod T a₀ = 2 := by
  have hper2 : IsPeriodicPt T 2 a₀ := by
    simp [IsPeriodicPt, IsFixedPt, Function.iterate_succ_apply, ha₀, ha₁]
  have ha_per : a₀ ∈ periodicPts T := mk_mem_periodicPts (by decide : 0 < 2) hper2
  have hle : minimalPeriod T a₀ ≤ 2 := hper2.minimalPeriod_le (by decide)
  have hpos : 1 ≤ minimalPeriod T a₀ := minimalPeriod_pos_of_mem_periodicPts ha_per
  have hne1 : minimalPeriod T a₀ ≠ 1 := fun h1 ↦
    hne (ha₀.symm.trans (minimalPeriod_eq_one_iff_isFixedPt.mp h1)).symm
  exact ⟨ha_per, by omega⟩

private lemma spectrum_eq_pair_one_two {α : Type*} [Finite α] (T : α → α) (z a₀ a₁ : α)
    (hz : T z = z) (ha₀ : T a₀ = a₁) (ha₁ : T a₁ = a₀) (hne : a₀ ≠ a₁)
    (hall : ∀ u : α, (∃ k : ℕ, (T^[k]) u = z) ∨ (∃ k : ℕ, (T^[k]) u = a₀)) :
    cycleLengthSpectrum T = ({1, 2} : Multiset ℕ) := by
  classical
  let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
  obtain ⟨ha_per, hmp_a⟩ := minimalPeriod_two_of_swap T a₀ a₁ ha₀ ha₁ hne
  have hz_per : z ∈ periodicPts T := mk_mem_periodicPts zero_lt_one hz
  let qz := Quotient.mk (funcGraphSetoid T) z
  let qa := Quotient.mk (funcGraphSetoid T) a₀
  have hq_ne : qz ≠ qa := fun h ↦ by
    have := minimalPeriod_eq_of_funcGraphRel hz_per ha_per (Quotient.exact h)
    rw [minimalPeriod_eq_one_iff_isFixedPt.mpr hz, hmp_a] at this
    omega
  have huniv : (Finset.univ : Finset (Quotient (funcGraphSetoid T))) = {qz, qa} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    refine Quotient.inductionOn q fun u ↦ ?_
    rcases hall u with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inl (Quotient.sound ⟨k, 0, hk⟩)
    · exact Or.inr (Quotient.sound ⟨k, 0, hk⟩)
  rw [cycleLengthSpectrum_def, huniv, Finset.insert_val_of_notMem (by simp [hq_ne]),
    Finset.singleton_val, Multiset.map_cons, Multiset.map_singleton,
    componentCycleLength_eq_minimalPeriod T hz_per,
    componentCycleLength_eq_minimalPeriod T ha_per,
    minimalPeriod_eq_one_iff_isFixedPt.mpr hz, hmp_a]
  rfl

private lemma spectrum_eq_pair_one_one {α : Type*} [Finite α] (T : α → α) (z₀ z₁ : α)
    (hz₀ : T z₀ = z₀) (hz₁ : T z₁ = z₁) (hne : z₀ ≠ z₁)
    (hall : ∀ u : α, (∃ k : ℕ, (T^[k]) u = z₀) ∨ (∃ k : ℕ, (T^[k]) u = z₁)) :
    cycleLengthSpectrum T = ({1, 1} : Multiset ℕ) := by
  classical
  let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
  let q₀ := Quotient.mk (funcGraphSetoid T) z₀
  let q₁ := Quotient.mk (funcGraphSetoid T) z₁
  have hq_ne : q₀ ≠ q₁ := fun h ↦ by
    obtain ⟨a, b, hab⟩ := Quotient.exact h
    rw [Function.IsFixedPt.iterate hz₀ a, Function.IsFixedPt.iterate hz₁ b] at hab
    exact hne hab
  have huniv : (Finset.univ : Finset (Quotient (funcGraphSetoid T))) = {q₀, q₁} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    refine Quotient.inductionOn q fun u ↦ ?_
    rcases hall u with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inl (Quotient.sound ⟨k, 0, hk⟩)
    · exact Or.inr (Quotient.sound ⟨k, 0, hk⟩)
  rw [cycleLengthSpectrum_def, huniv, Finset.insert_val_of_notMem (by simp [hq_ne]),
    Finset.singleton_val, Multiset.map_cons, Multiset.map_singleton,
    componentCycleLength_eq_minimalPeriod T (mk_mem_periodicPts zero_lt_one hz₀),
    componentCycleLength_eq_minimalPeriod T (mk_mem_periodicPts zero_lt_one hz₁),
    minimalPeriod_eq_one_iff_isFixedPt.mpr hz₀, minimalPeriod_eq_one_iff_isFixedPt.mpr hz₁]
  rfl

private lemma spectrum_eq_triple_one_one_two {α : Type*} [Finite α] (T : α → α)
    (z₀ z₁ a₀ a₁ : α) (hz₀ : T z₀ = z₀) (hz₁ : T z₁ = z₁) (hz_ne : z₀ ≠ z₁)
    (ha₀ : T a₀ = a₁) (ha₁ : T a₁ = a₀) (ha_ne : a₀ ≠ a₁)
    (hall : ∀ u : α, (∃ k : ℕ, (T^[k]) u = z₀) ∨ (∃ k : ℕ, (T^[k]) u = z₁) ∨
      (∃ k : ℕ, (T^[k]) u = a₀)) :
    cycleLengthSpectrum T = ({1, 1, 2} : Multiset ℕ) := by
  classical
  let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
  obtain ⟨ha_per, hmp_a⟩ := minimalPeriod_two_of_swap T a₀ a₁ ha₀ ha₁ ha_ne
  have hz₀_per : z₀ ∈ periodicPts T := mk_mem_periodicPts zero_lt_one hz₀
  have hz₁_per : z₁ ∈ periodicPts T := mk_mem_periodicPts zero_lt_one hz₁
  let q₀ := Quotient.mk (funcGraphSetoid T) z₀
  let q₁ := Quotient.mk (funcGraphSetoid T) z₁
  let qa := Quotient.mk (funcGraphSetoid T) a₀
  have h01 : q₀ ≠ q₁ := fun h ↦ by
    obtain ⟨a, b, hab⟩ := Quotient.exact h
    rw [Function.IsFixedPt.iterate hz₀ a, Function.IsFixedPt.iterate hz₁ b] at hab
    exact hz_ne hab
  have h0a : q₀ ≠ qa := fun h ↦ by
    have := minimalPeriod_eq_of_funcGraphRel hz₀_per ha_per (Quotient.exact h)
    rw [minimalPeriod_eq_one_iff_isFixedPt.mpr hz₀, hmp_a] at this
    omega
  have h1a : q₁ ≠ qa := fun h ↦ by
    have := minimalPeriod_eq_of_funcGraphRel hz₁_per ha_per (Quotient.exact h)
    rw [minimalPeriod_eq_one_iff_isFixedPt.mpr hz₁, hmp_a] at this
    omega
  have huniv : (Finset.univ : Finset (Quotient (funcGraphSetoid T))) = {q₀, q₁, qa} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    refine Quotient.inductionOn q fun u ↦ ?_
    rcases hall u with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inl (Quotient.sound ⟨k, 0, hk⟩)
    · exact Or.inr (Or.inl (Quotient.sound ⟨k, 0, hk⟩))
    · exact Or.inr (Or.inr (Quotient.sound ⟨k, 0, hk⟩))
  rw [cycleLengthSpectrum_def, huniv,
    Finset.insert_val_of_notMem (by simp [h01, h0a]),
    Finset.insert_val_of_notMem (by simp [h1a]),
    Finset.singleton_val, Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton,
    componentCycleLength_eq_minimalPeriod T hz₀_per,
    componentCycleLength_eq_minimalPeriod T hz₁_per,
    componentCycleLength_eq_minimalPeriod T ha_per,
    minimalPeriod_eq_one_iff_isFixedPt.mpr hz₀,
    minimalPeriod_eq_one_iff_isFixedPt.mpr hz₁, hmp_a]
  rfl

/-! ### Exact Category `I_{1/2}` Spectra (Rules `32` and `160`) -/

/-- Exact cycle length spectrum for Rule 32 (family `I_{1/2}`): `{1, 2}` for `Even n`, `{1}` for
`Odd n` (`n ≥ 4`). -/
theorem cycleLengthSpectrum_rule32 {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    cycleLengthSpectrum (globalRule (wolframRule 32) (n := n)) =
      if Even n then ({1, 2} : Multiset ℕ) else ({1} : Multiset ℕ) := by
  have : NeZero n := ⟨by omega⟩
  let T := globalRule (wolframRule 32) (n := n)
  have hstep : ∀ (u : State n) (j : Fin n),
      T u j = (u (leftNeighbor j) && !u j && u (rightNeighbor j)) := by
    intro u j
    simp only [T, globalRule_apply]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  have hzero_block : ∀ (v : State n) (k : Fin n),
      v k = false → v (rightNeighbor k) = false → (T^[n]) v = constState n false := by
    intro v k hk0 hk1
    have hgrow : ∀ (m r : ℕ), r ≤ 2 * m + 1 →
        (T^[m]) v ((rightNeighbor^[r]) ((leftNeighbor^[m]) k)) = false := by
      intro m
      induction m with
      | zero => intro r hr; interval_cases r <;> simpa using ‹_›
      | succ m ih =>
        intro r hr
        rw [Function.iterate_succ_apply', hstep]
        by_cases hr1 : r ≤ 1
        · have hidx : rightNeighbor ((rightNeighbor^[r]) ((leftNeighbor^[m + 1]) k)) =
              (rightNeighbor^[r]) ((leftNeighbor^[m]) k) := by
            calc rightNeighbor ((rightNeighbor^[r]) ((leftNeighbor^[m + 1]) k))
                = (rightNeighbor^[r]) (rightNeighbor ((leftNeighbor^[m + 1]) k)) := by
                  rw [← Function.iterate_succ_apply' rightNeighbor r,
                    Function.iterate_succ_apply rightNeighbor r]
              _ = (rightNeighbor^[r]) ((leftNeighbor^[m]) k) := by
                  rw [rightNeighbor_leftNeighbor_iterate]
          rw [hidx, ih r (by omega)]
          simp
        · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
          have hidx : leftNeighbor ((rightNeighbor^[r' + 2]) ((leftNeighbor^[m + 1]) k)) =
              (rightNeighbor^[r']) ((leftNeighbor^[m]) k) := by
            calc leftNeighbor ((rightNeighbor^[r' + 2]) ((leftNeighbor^[m + 1]) k))
                = (rightNeighbor^[r' + 1]) ((leftNeighbor^[m + 1]) k) := by
                  rw [Function.iterate_succ_apply' rightNeighbor (r' + 1),
                    leftNeighbor_rightNeighbor]
              _ = (rightNeighbor^[r']) (rightNeighbor ((leftNeighbor^[m + 1]) k)) :=
                  Function.iterate_succ_apply rightNeighbor r' _
              _ = (rightNeighbor^[r']) ((leftNeighbor^[m]) k) := by
                  rw [rightNeighbor_leftNeighbor_iterate]
          rw [hidx, ih r' (by omega)]
          simp
    ext j
    let r := (j.val + n - ((leftNeighbor^[n]) k).val) % n
    have hr_lt : r < n := Nat.mod_lt _ (by omega)
    have hidx : (rightNeighbor^[r]) ((leftNeighbor^[n]) k) = j := by
      ext
      rw [rightNeighbor_iterate_val]
      simp only [r, Nat.add_mod_mod]
      have h1 : ((leftNeighbor^[n]) k).val + (j.val + n - ((leftNeighbor^[n]) k).val) =
          j.val + n := by have := ((leftNeighbor^[n]) k).isLt; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    rw [← hidx]
    exact hgrow n r (by omega)
  have hno11 : ∀ (u : State n) (k : Fin n),
      ¬ (T u k = true ∧ T u (rightNeighbor k) = true) := by
    intro u k ⟨h1, h2⟩
    rw [hstep] at h1 h2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
    rw [h1.2] at h2
    simp at h2
  have halt_or_zero : ∀ u : State n,
      (∃ m : ℕ, (T^[m]) u = constState n false) ∨
        (Even n ∧ ∃ k : ℕ, (T^[k]) u = altState0 n) := by
    intro u
    by_cases h00 : ∃ k : Fin n, T u k = false ∧ T u (rightNeighbor k) = false
    · obtain ⟨k, hk0, hk1⟩ := h00
      left
      refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hzero_block (T u) k hk0 hk1
    · push Not at h00
      have hflip : ∀ k : Fin n, T u (rightNeighbor k) = !(T u k) := by
        intro k
        have h1 := h00 k
        have h2 := hno11 u k
        cases hvk : T u k <;> cases hvk1 : T u (rightNeighbor k) <;> simp_all
      let j0 : Fin n := ⟨0, by omega⟩
      have hiter_flip : ∀ r : ℕ,
          T u ((rightNeighbor^[r]) j0) = Nat.iterate (! ·) r (T u j0) := by
        intro r
        induction r with
        | zero => rfl
        | succ r ih => rw [Function.iterate_succ_apply', hflip, ih, Function.iterate_succ_apply']
      have hev : Even n := by
        have h0 := hiter_flip n
        have hcyc : (rightNeighbor^[n]) j0 = j0 := by
          ext; rw [rightNeighbor_iterate_val]; simp [j0]
        rw [hcyc] at h0
        by_contra hodd
        rw [Nat.not_even_iff_odd] at hodd
        obtain ⟨k, rfl⟩ := hodd
        have hodd_iter : ∀ (m : ℕ) (b : Bool), Nat.iterate (! ·) (2 * m + 1) b = !b := by
          intro m b
          induction m with
          | zero => simp
          | succ m ih =>
            have : 2 * (m + 1) + 1 = 2 + (2 * m + 1) := by omega
            rw [this, Function.iterate_add_apply, ih]; simp
        rw [hodd_iter] at h0
        cases hTu0 : T u j0 <;> simp [hTu0] at h0
      right
      refine ⟨hev, ?_⟩
      obtain ⟨m, rfl⟩ := hev
      have ha10 : T (altState1 (m + m)) = altState0 (m + m) := by
        ext j
        rw [hstep]
        have ⟨_, _, hl, hr⟩ := altState_neighbors (by omega : 0 < m) j
        rw [hl, hr]
        have hcomp : altState1 (m + m) j = !(altState0 (m + m) j) := by
          simp [altState0, altState1, ← Nat.not_even_iff_odd]
        rw [hcomp]
        cases altState0 (m + m) j <;> rfl
      have hev_iter : ∀ (r : ℕ) (b : Bool), Nat.iterate (! ·) r b = (decide (Odd r) ^^ b) := by
        intro r b
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Function.iterate_succ_apply', ih]
          simp only [Nat.odd_add_one]
          cases hm : decide (Odd r) <;> cases b <;> simp_all
      have hTu_alt : ∀ j : Fin (m + m), T u j = (decide (Odd j.val) ^^ T u j0) := by
        intro j
        have hj : (rightNeighbor^[j.val]) j0 = j := by
          ext; rw [rightNeighbor_iterate_val]; simp [j0, Nat.mod_eq_of_lt j.isLt]
        conv_lhs => rw [← hj]
        rw [hiter_flip, hev_iter]
      cases hb : T u j0
      · refine ⟨1, ?_⟩
        rw [Function.iterate_one]
        exact funext fun j ↦ by simp only [hTu_alt j, hb, Bool.xor_false, altState0]
      · refine ⟨2, ?_⟩
        rw [Function.iterate_succ_apply, Function.iterate_one]
        have heq : T u = altState1 (m + m) := funext fun j ↦ by
          simp only [hTu_alt j, hb, Bool.xor_true, altState1]
          cases hdec : decide (Odd j.val)
          · have hnot : ¬ Odd j.val := of_decide_eq_false hdec
            have hev_j : Even j.val := Nat.not_odd_iff_even.mp hnot
            simp [hev_j]
          · have hodd_j : Odd j.val := of_decide_eq_true hdec
            have hnev_j : ¬ Even j.val := Nat.not_even_iff_odd.mpr hodd_j
            simp [hnev_j]
        rw [heq, ha10]
  split_ifs with hev
  · obtain ⟨m, rfl⟩ := hev
    have ha01 : T (altState0 (m + m)) = altState1 (m + m) := by
      ext j
      rw [hstep]
      have ⟨hl, hr, _, _⟩ := altState_neighbors (by omega : 0 < m) j
      rw [hl, hr]
      have hcomp : altState0 (m + m) j = !(altState1 (m + m) j) := by
        simp [altState0, altState1, ← Nat.not_even_iff_odd]
      rw [hcomp]
      cases altState1 (m + m) j <;> rfl
    have ha10 : T (altState1 (m + m)) = altState0 (m + m) := by
      ext j
      rw [hstep]
      have ⟨_, _, hl, hr⟩ := altState_neighbors (by omega : 0 < m) j
      rw [hl, hr]
      have hcomp : altState1 (m + m) j = !(altState0 (m + m) j) := by
        simp [altState0, altState1, ← Nat.not_even_iff_odd]
      rw [hcomp]
      cases altState0 (m + m) j <;> rfl
    refine spectrum_eq_pair_one_two T (constState (m + m) false) (altState0 (m + m))
      (altState1 (m + m)) (by ext j; simp [hstep, constState]) ha01 ha10
      (fun h ↦ by have := congrFun h ⟨0, by omega⟩; simp [altState0, altState1] at this)
      fun u ↦ ?_
    rcases halt_or_zero u with h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · refine spectrum_eq_singleton_one T (constState n false)
      (by ext j; simp [hstep, constState]) fun u ↦ ?_
    rcases halt_or_zero u with h | ⟨h_ev, _⟩
    · exact h
    · exact absurd h_ev hev

/-- Exact cycle length spectrum for Rule 160 (family `I_{1/2}`): `{1, 1, 2}` for `Even n`,
`{1, 1}` for `Odd n` (`n ≥ 4`). -/
theorem cycleLengthSpectrum_rule160 {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    cycleLengthSpectrum (globalRule (wolframRule 160) (n := n)) =
      if Even n then ({1, 1, 2} : Multiset ℕ) else ({1, 1} : Multiset ℕ) := by
  have : NeZero n := ⟨by omega⟩
  let T := globalRule (wolframRule 160) (n := n)
  have hstep : ∀ (u : State n) (j : Fin n),
      T u j = (u (leftNeighbor j) && u (rightNeighbor j)) := by
    intro u j
    simp only [T, globalRule_apply]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  have hspread : ∀ (u : State n) (j₀ : Fin n), u j₀ = false → ∀ (m r : ℕ), r ≤ m →
      (T^[m]) u ((rightNeighbor^[2 * r]) ((leftNeighbor^[m]) j₀)) = false := by
    intro u j₀ hj₀ m
    induction m with
    | zero => intro r hr; interval_cases r; simpa using hj₀
    | succ m ih =>
      intro r hr
      rw [Function.iterate_succ_apply', hstep]
      by_cases hrm : r ≤ m
      · have hidx : rightNeighbor ((rightNeighbor^[2 * r]) ((leftNeighbor^[m + 1]) j₀)) =
            (rightNeighbor^[2 * r]) ((leftNeighbor^[m]) j₀) := by
          calc rightNeighbor ((rightNeighbor^[2 * r]) ((leftNeighbor^[m + 1]) j₀))
              = (rightNeighbor^[2 * r]) (rightNeighbor ((leftNeighbor^[m + 1]) j₀)) := by
                rw [← Function.iterate_succ_apply' rightNeighbor (2 * r),
                  Function.iterate_succ_apply rightNeighbor (2 * r)]
            _ = (rightNeighbor^[2 * r]) ((leftNeighbor^[m]) j₀) := by
                rw [rightNeighbor_leftNeighbor_iterate]
        rw [hidx, ih r hrm]
        simp
      · obtain rfl : r = m + 1 := by omega
        have hidx : leftNeighbor ((rightNeighbor^[2 * (m + 1)]) ((leftNeighbor^[m + 1]) j₀)) =
            (rightNeighbor^[2 * m]) ((leftNeighbor^[m]) j₀) := by
          have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
          calc leftNeighbor ((rightNeighbor^[2 * (m + 1)]) ((leftNeighbor^[m + 1]) j₀))
              = (rightNeighbor^[2 * m + 1]) ((leftNeighbor^[m + 1]) j₀) := by
                rw [h2, Function.iterate_succ_apply' rightNeighbor (2 * m + 1),
                  leftNeighbor_rightNeighbor]
            _ = (rightNeighbor^[2 * m]) (rightNeighbor ((leftNeighbor^[m + 1]) j₀)) :=
                Function.iterate_succ_apply rightNeighbor (2 * m) _
            _ = (rightNeighbor^[2 * m]) ((leftNeighbor^[m]) j₀) := by
                rw [rightNeighbor_leftNeighbor_iterate]
        rw [hidx, ih m (le_refl m)]
        simp
  split_ifs with hev
  · obtain ⟨m, rfl⟩ := hev
    have ha01 : T (altState0 (m + m)) = altState1 (m + m) := by
      ext j
      rw [hstep]
      have ⟨hl, hr, _, _⟩ := altState_neighbors (by omega : 0 < m) j
      rw [hl, hr]
      cases altState1 (m + m) j <;> rfl
    have ha10 : T (altState1 (m + m)) = altState0 (m + m) := by
      ext j
      rw [hstep]
      have ⟨_, _, hl, hr⟩ := altState_neighbors (by omega : 0 < m) j
      rw [hl, hr]
      cases altState0 (m + m) j <;> rfl
    have hev_pres : ∀ (u : State (m + m)),
        (∀ j : Fin (m + m), Even j.val → u j = true) →
        ∀ (k : ℕ) (j : Fin (m + m)), (Even j.val ↔ Even k) → (T^[k]) u j = true := by
      intro u hu k
      induction k with
      | zero => intro j hj; exact hu j (hj.mpr Even.zero)
      | succ k ih =>
        intro j hj
        rw [Function.iterate_succ_apply', hstep]
        have hl := even_leftNeighbor_iff (by omega : 0 < m) j
        have hr := even_rightNeighbor_iff (by omega : 0 < m) j
        rw [Nat.even_add_one] at hj
        rw [ih _ (by tauto), ih _ (by tauto)]
        rfl
    have hodd_pres : ∀ (u : State (m + m)),
        (∀ j : Fin (m + m), ¬ Even j.val → u j = true) →
        ∀ (k : ℕ) (j : Fin (m + m)), (¬ Even j.val ↔ Even k) → (T^[k]) u j = true := by
      intro u hu k
      induction k with
      | zero => intro j hj; exact hu j (hj.mpr Even.zero)
      | succ k ih =>
        intro j hj
        rw [Function.iterate_succ_apply', hstep]
        have hl := even_leftNeighbor_iff (by omega : 0 < m) j
        have hr := even_rightNeighbor_iff (by omega : 0 < m) j
        rw [Nat.even_add_one] at hj
        rw [ih _ (by tauto), ih _ (by tauto)]
        rfl
    have hkill_par : ∀ (u : State (m + m)) (j₀ j : Fin (m + m)),
        u j₀ = false → (Even j.val ↔ Even j₀.val) → (T^[m + m]) u j = false := by
      intro u j₀ j hj₀ hpar
      have hl_par : Even ((leftNeighbor^[m + m]) j₀).val ↔ Even j₀.val := by
        rw [leftNeighbor_iterate_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j₀.isLt]
      have hlt_a : ((leftNeighbor^[m + m]) j₀).val < m + m := ((leftNeighbor^[m + m]) j₀).isLt
      have hlt_j : j.val < m + m := j.isLt
      have hdiff_even :
          Even ((j.val + (m + m) - ((leftNeighbor^[m + m]) j₀).val) % (m + m)) := by
        have hp := hpar.trans hl_par.symm
        by_cases hle : ((leftNeighbor^[m + m]) j₀).val ≤ j.val
        · have hmod : (j.val + (m + m) - ((leftNeighbor^[m + m]) j₀).val) % (m + m) =
              j.val - ((leftNeighbor^[m + m]) j₀).val := by
            have : j.val + (m + m) - ((leftNeighbor^[m + m]) j₀).val =
                (j.val - ((leftNeighbor^[m + m]) j₀).val) + (m + m) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          by_cases hje : Even j.val
          · obtain ⟨a, ha⟩ := hje; obtain ⟨b, hb⟩ := hp.mp ⟨a, ha⟩; exact ⟨a - b, by omega⟩
          · have hlo : ¬ Even ((leftNeighbor^[m + m]) j₀).val := fun h ↦ hje (hp.mpr h)
            rw [Nat.not_even_iff_odd] at hje hlo
            obtain ⟨a, ha⟩ := hje; obtain ⟨b, hb⟩ := hlo; exact ⟨a - b, by omega⟩
        · have hmod : (j.val + (m + m) - ((leftNeighbor^[m + m]) j₀).val) % (m + m) =
              j.val + (m + m) - ((leftNeighbor^[m + m]) j₀).val := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          by_cases hje : Even j.val
          · obtain ⟨a, ha⟩ := hje; obtain ⟨b, hb⟩ := hp.mp ⟨a, ha⟩
            have hbm : b < m := by omega
            exact ⟨a + m - b, by omega⟩
          · have hlo : ¬ Even ((leftNeighbor^[m + m]) j₀).val := fun h ↦ hje (hp.mpr h)
            rw [Nat.not_even_iff_odd] at hje hlo
            obtain ⟨a, ha⟩ := hje; obtain ⟨b, hb⟩ := hlo
            have hbm : b < m := by omega
            exact ⟨a + m - b, by omega⟩
      obtain ⟨r, hr⟩ := hdiff_even
      have hr_le : r ≤ m + m := by
        have hlt := Nat.mod_lt (j.val + (m + m) - ((leftNeighbor^[m + m]) j₀).val)
          (by omega : 0 < m + m)
        omega
      have hidx : (rightNeighbor^[2 * r]) ((leftNeighbor^[m + m]) j₀) = j := by
        ext
        rw [rightNeighbor_iterate_val, two_mul, ← hr, Nat.add_mod_mod]
        have h1 : ((leftNeighbor^[m + m]) j₀).val +
            (j.val + (m + m) - ((leftNeighbor^[m + m]) j₀).val) = j.val + (m + m) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      rw [← hidx]
      exact hspread u j₀ hj₀ (m + m) r hr_le
    refine spectrum_eq_triple_one_one_two T (constState (m + m) false) (constState (m + m) true)
      (altState0 (m + m)) (altState1 (m + m))
      (by ext j; simp [hstep, constState]) (by ext j; simp [hstep, constState])
      (fun h ↦ by have := congrFun h ⟨0, by omega⟩; simp [constState] at this) ha01 ha10
      (fun h ↦ by have := congrFun h ⟨0, by omega⟩; simp [altState0, altState1] at this)
      fun u ↦ ?_
    by_cases he : ∀ j : Fin (m + m), Even j.val → u j = true
    · by_cases ho : ∀ j : Fin (m + m), ¬ Even j.val → u j = true
      · right
        left
        refine ⟨0, funext fun j ↦ ?_⟩
        by_cases hje : Even j.val
        · exact he j hje
        · exact ho j hje
      · push Not at ho
        obtain ⟨j₁, hj₁_odd, hj₁_ne⟩ := ho
        have hj₁_f : u j₁ = false := Bool.eq_false_iff.mpr hj₁_ne
        right
        right
        refine ⟨m + m + 1, ?_⟩
        have hTn : (T^[m + m]) u = altState1 (m + m) := by
          ext j
          by_cases hje : Even j.val
          · simp only [altState1, hje, decide_true]
            exact hev_pres u he (m + m) j (iff_of_true hje ⟨m, by omega⟩)
          · simp only [altState1, hje, decide_false]
            exact hkill_par u j₁ j hj₁_f (iff_of_false hje (Nat.not_even_iff_odd.mpr hj₁_odd))
        rw [Function.iterate_succ_apply', hTn, ha10]
    · push Not at he
      obtain ⟨j₀, hj₀_ev, hj₀_ne⟩ := he
      have hj₀_f : u j₀ = false := Bool.eq_false_iff.mpr hj₀_ne
      by_cases ho : ∀ j : Fin (m + m), ¬ Even j.val → u j = true
      · right
        right
        refine ⟨m + m, funext fun j ↦ ?_⟩
        by_cases hje : Even j.val
        · simp only [altState0, Nat.not_odd_iff_even.mpr hje, decide_false]
          exact hkill_par u j₀ j hj₀_f (iff_of_true hje hj₀_ev)
        · have hjo := Nat.not_even_iff_odd.mp hje
          simp only [altState0, hjo, decide_true]
          exact hodd_pres u ho (m + m) j (iff_of_true hje ⟨m, by omega⟩)
      · push Not at ho
        obtain ⟨j₁, hj₁_odd, hj₁_ne⟩ := ho
        have hj₁_f : u j₁ = false := Bool.eq_false_iff.mpr hj₁_ne
        left
        refine ⟨m + m, funext fun j ↦ ?_⟩
        by_cases hje : Even j.val
        · exact hkill_par u j₀ j hj₀_f (iff_of_true hje hj₀_ev)
        · exact hkill_par u j₁ j hj₁_f (iff_of_false hje (Nat.not_even_iff_odd.mpr hj₁_odd))
  · rw [Nat.not_even_iff_odd] at hev
    obtain ⟨m, rfl⟩ := hev
    refine spectrum_eq_pair_one_one T (constState (2 * m + 1) false) (constState (2 * m + 1) true)
      (by ext j; simp [hstep, constState]) (by ext j; simp [hstep, constState])
      (fun h ↦ by have := congrFun h ⟨0, by omega⟩; simp [constState] at this) fun u ↦ ?_
    by_cases hall1 : u = constState (2 * m + 1) true
    · exact Or.inr ⟨0, hall1⟩
    · left
      have hex0 : ∃ j₀ : Fin (2 * m + 1), u j₀ = false := by
        by_contra hno
        push Not at hno
        exact hall1 (funext fun j ↦ Bool.eq_true_of_not_eq_false (hno j))
      obtain ⟨j₀, hj₀⟩ := hex0
      refine ⟨2 * m + 1, funext fun j ↦ ?_⟩
      let a := ((leftNeighbor^[2 * m + 1]) j₀).val
      let d := (j.val + (2 * m + 1) - a) % (2 * m + 1)
      let r := (d * (m + 1)) % (2 * m + 1)
      have hidx : (rightNeighbor^[2 * r]) ((leftNeighbor^[2 * m + 1]) j₀) = j := by
        ext
        rw [rightNeighbor_iterate_val]
        change (a + 2 * r) % (2 * m + 1) = j.val
        have h2r : (2 * r) % (2 * m + 1) = d := by
          have h2m : (2 * (m + 1)) % (2 * m + 1) = 1 := by
            have : 2 * (m + 1) = 1 + (2 * m + 1) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          calc (2 * r) % (2 * m + 1)
              = (2 * (d * (m + 1))) % (2 * m + 1) := by simp only [r, Nat.mul_mod_mod]
            _ = (d * (2 * (m + 1))) % (2 * m + 1) := by ring_nf
            _ = (d % (2 * m + 1) * ((2 * (m + 1)) % (2 * m + 1))) % (2 * m + 1) :=
              Nat.mul_mod _ _ _
            _ = d := by
              rw [h2m, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
        have ha_lt : a < 2 * m + 1 := ((leftNeighbor^[2 * m + 1]) j₀).isLt
        have hadd : (a + 2 * r) % (2 * m + 1) = (a + d) % (2 * m + 1) := by
          calc (a + 2 * r) % (2 * m + 1)
              = (a % (2 * m + 1) + (2 * r) % (2 * m + 1)) % (2 * m + 1) := Nat.add_mod _ _ _
            _ = (a + d) % (2 * m + 1) := by rw [Nat.mod_eq_of_lt ha_lt, h2r]
        rw [hadd]
        simp only [d, Nat.add_mod_mod]
        have h1 : a + (j.val + (2 * m + 1) - a) = j.val + (2 * m + 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      rw [← hidx]
      exact hspread u j₀ hj₀ (2 * m + 1) r (le_of_lt (Nat.mod_lt _ (by omega)))

/-! ### Category I Summary, Multiplicities, and Source Erratum Witness -/

private lemma card_eq_count_one_add_count_two {s : Multiset ℕ} (h12 : ∀ m ∈ s, m = 1 ∨ m = 2) :
    s.card = Multiset.count 1 s + Multiset.count 2 s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := h12 a (Multiset.mem_cons_self a t)
    have ht := ih fun m hm ↦ h12 m (Multiset.mem_cons_of_mem hm)
    simp only [Multiset.card_cons, Multiset.count_cons, ht]
    rcases ha with rfl | rfl <;> simp <;> omega

private lemma rootMultiplicity_neg_one_X_pow_sub_one_of_one_or_two {m : ℕ} (hm : m = 1 ∨ m = 2) :
    ((Polynomial.X : Polynomial ℂ) ^ m - 1).rootMultiplicity (-1) = if m = 2 then 1 else 0 := by
  rcases hm with rfl | rfl
  · have hev : ((Polynomial.X : Polynomial ℂ) ^ 1 - 1).eval (-1) ≠ 0 := by norm_num
    rw [Polynomial.rootMultiplicity_eq_zero hev]
    simp
  · have hfac : (Polynomial.X : Polynomial ℂ) ^ 2 - 1 =
        (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (-1)) := by
      simp only [map_neg, map_one]
      ring
    have hev1 : (Polynomial.X - 1 : Polynomial ℂ).eval (-1) ≠ 0 := by norm_num
    have hne1 : (Polynomial.X - 1 : Polynomial ℂ) ≠ 0 := fun h ↦ hev1 (by simp [h])
    rw [hfac,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hne1 (Polynomial.X_sub_C_ne_zero (-1))),
      Polynomial.rootMultiplicity_eq_zero hev1, zero_add,
      Polynomial.rootMultiplicity_X_sub_C_self]
    simp

/-- When every cycle length of `T` is `1` or `2`, the algebraic multiplicity of `1` equals
`count 1 Γ_T + count 2 Γ_T` and that of `-1` equals `count 2 Γ_T`. -/
theorem rootMultiplicity_neg_one_charpoly_koopmanOp {α : Type*} [Finite α]
    (T : α → α) (h12 : ∀ m ∈ cycleLengthSpectrum T, m = 1 ∨ m = 2) :
    (koopmanOp T).charpoly.rootMultiplicity 1 =
      Multiset.count 1 (cycleLengthSpectrum T) + Multiset.count 2 (cycleLengthSpectrum T) ∧
    (koopmanOp T).charpoly.rootMultiplicity (-1) =
      Multiset.count 2 (cycleLengthSpectrum T) := by
  let _ : Fintype α := Fintype.ofFinite α
  refine ⟨?_, ?_⟩
  · rw [rootMultiplicity_one_charpoly_koopmanOp T]
    exact card_eq_count_one_add_count_two h12
  · rw [charpoly_koopmanOp]
    set c := (@Finset.filter _ (fun u : α ↦ u ∉ Function.periodicPts T)
      (Classical.decPred _) Finset.univ).card
    set Q := ((cycleLengthSpectrum T).map fun m : ℕ ↦ (Polynomial.X : Polynomial ℂ) ^ m - 1).prod
    have hQ_ne : Q ≠ 0 := by
      intro h0
      have hprod :
          ((cycleLengthSpectrum T).map fun m : ℕ ↦ (Polynomial.X : Polynomial ℂ) ^ m - 1).prod =
            0 := h0
      rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
      obtain ⟨m, hm, hm0⟩ := hprod
      have hm_pos : 1 ≤ m := mem_cycleLengthSpectrum_pos T hm
      have hev := congrArg (Polynomial.eval (0 : ℂ)) hm0
      simp [zero_pow (by omega : m ≠ 0)] at hev
    have hXc_ne : (Polynomial.X : Polynomial ℂ) ^ c ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    have hXc_eval : ((Polynomial.X : Polynomial ℂ) ^ c).eval (-1) ≠ 0 := by
      simp
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hXc_ne hQ_ne),
      Polynomial.rootMultiplicity_eq_zero hXc_eval, zero_add]
    have hgen : ∀ s : Multiset ℕ, (∀ m ∈ s, m = 1 ∨ m = 2) →
        ((s.map fun m : ℕ ↦ (Polynomial.X : Polynomial ℂ) ^ m - 1).prod).rootMultiplicity (-1) =
          Multiset.count 2 s := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons m s ih =>
        intro hs
        have hm := hs m (Multiset.mem_cons_self m s)
        have hs' : ∀ k ∈ s, k = 1 ∨ k = 2 := fun k hk ↦ hs k (Multiset.mem_cons_of_mem hk)
        have hm_pos : 1 ≤ m := by rcases hm with rfl | rfl <;> omega
        have hpm_ne : ((Polynomial.X : Polynomial ℂ) ^ m - 1) ≠ 0 := by
          intro h
          have hev := congrArg (Polynomial.eval (0 : ℂ)) h
          simp [zero_pow (by omega : m ≠ 0)] at hev
        have hps_ne : ((s.map fun k : ℕ ↦ (Polynomial.X : Polynomial ℂ) ^ k - 1).prod) ≠ 0 := by
          intro h
          rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
          obtain ⟨k, hk, hk0⟩ := h
          have hk_pos : 1 ≤ k := by rcases hs' k hk with rfl | rfl <;> omega
          have hev := congrArg (Polynomial.eval (0 : ℂ)) hk0
          simp [zero_pow (by omega : k ≠ 0)] at hev
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.count_cons]
        rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hpm_ne hps_ne),
          rootMultiplicity_neg_one_X_pow_sub_one_of_one_or_two hm, ih hs']
        rcases hm with rfl | rfl
        · simp
        · simp; omega
    exact hgen (cycleLengthSpectrum T) h12

/-- Category I cycle length spectrum bounds (`ECA.tex:653`) for all `n ≥ 4` and all Category I
representatives `w ∈ {0, 8, 32, 128, 136, 160}`: `Γ_{R_n}` contains only `1` and `2`, with
`count 1 ≤ 2` and `count 2 ≤ 1` (hence `≤ 2`). -/
theorem categoryI_cycleLengthSpectrum_bounds {n : ℕ} (hn : 4 ≤ n) {w : Fin 256}
    (hw : w ∈ ({0, 8, 32, 128, 136, 160} : Finset (Fin 256))) :
    have : NeZero n := ⟨by omega⟩
    (∀ m ∈ cycleLengthSpectrum (globalRule (wolframRule w) (n := n)), m = 1 ∨ m = 2) ∧
    Multiset.count 1 (cycleLengthSpectrum (globalRule (wolframRule w) (n := n))) ≤ 2 ∧
    Multiset.count 2 (cycleLengthSpectrum (globalRule (wolframRule w) (n := n))) ≤ 1 := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · have hs := cycleLengthSpectrum_rule0 hn; dsimp only at hs
    rw [hs]; simp
  · have hs := cycleLengthSpectrum_rule8 hn; dsimp only at hs
    rw [hs]; simp
  · have hs := cycleLengthSpectrum_rule32 hn; dsimp only at hs
    rw [hs]; split_ifs <;> simp
  · have hs := cycleLengthSpectrum_rule128 hn; dsimp only at hs
    rw [hs]; simp
  · have hs := cycleLengthSpectrum_rule136 hn; dsimp only at hs
    rw [hs]; simp
  · have hs := cycleLengthSpectrum_rule160 hn; dsimp only at hs
    rw [hs]; split_ifs <;> simp

/-- Category I spectral inclusion (`ECA.tex:651`): for all `n ≥ 4` and all Category I
representatives `w ∈ {0, 8, 32, 128, 136, 160}`, `σ(K_{w_n}) ⊆ {0, 1, -1}`. -/
theorem categoryI_spectrum_subset_zero_one_negOne {n : ℕ} (hn : 4 ≤ n) {w : Fin 256}
    (hw : w ∈ ({0, 8, 32, 128, 136, 160} : Finset (Fin 256))) :
    have : NeZero n := ⟨by omega⟩
    ∀ z ∈ spectrum ℂ (koopmanRealization (wolframRule w) (n := n)),
      z = 0 ∨ z = 1 ∨ z = -1 := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  have h12 := categoryI_cycleLengthSpectrum_bounds hn hw
  dsimp only at h12
  intro z hz
  rw [koopmanRealization_def, mem_spectrum_koopmanCLM_iff_isRoot_charpoly, Polynomial.IsRoot,
    charpoly_koopmanOp] at hz
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero] at hz
  rcases hz with h0 | hprod
  · exact Or.inl (eq_zero_of_pow_eq_zero h0)
  · have hprod' :
        ((cycleLengthSpectrum (globalRule (wolframRule w) (n := n))).map
          fun m : ℕ ↦ z ^ m - 1).prod = 0 := by
      simpa [Polynomial.eval_multiset_prod, Multiset.map_map] using hprod
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod'
    obtain ⟨m, hm, hzm⟩ := hprod'
    rw [sub_eq_zero] at hzm
    rcases h12.1 m hm with rfl | rfl
    · exact Or.inr (Or.inl (by simpa using hzm))
    · right; exact sq_eq_one_iff.mp hzm

/-- Exact algebraic multiplicities of `1` and `-1` for Category `I_1` (`w ∈ {0, 8}`, `n ≥ 4`). -/
theorem categoryI_1_rootMultiplicity {n : ℕ} (hn : 4 ≤ n) {w : Fin 256}
    (hw : w ∈ ({0, 8} : Finset (Fin 256))) :
    have : NeZero n := ⟨by omega⟩
    (koopmanRealization (wolframRule w) (n := n)).toLinearMap.charpoly.rootMultiplicity 1 = 1 ∧
    (koopmanRealization (wolframRule w) (n := n)).toLinearMap.charpoly.rootMultiplicity (-1) =
      0 := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  have hw' : w ∈ ({0, 8, 32, 128, 136, 160} : Finset (Fin 256)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    tauto
  have h12 := categoryI_cycleLengthSpectrum_bounds hn hw'
  dsimp only at h12
  have hm := rootMultiplicity_neg_one_charpoly_koopmanOp
    (globalRule (wolframRule w) (n := n)) h12.1
  simp only [koopmanRealization_def, toLinearMap_koopmanCLM]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · have hs := cycleLengthSpectrum_rule0 hn; dsimp only at hs
    rw [hs] at hm; simpa [Multiset.count_cons] using hm
  · have hs := cycleLengthSpectrum_rule8 hn; dsimp only at hs
    rw [hs] at hm; simpa [Multiset.count_cons] using hm

/-- Exact algebraic multiplicities of `1` and `-1` for Category `I_2` (`w ∈ {128, 136}`,
`n ≥ 4`). -/
theorem categoryI_2_rootMultiplicity {n : ℕ} (hn : 4 ≤ n) {w : Fin 256}
    (hw : w ∈ ({128, 136} : Finset (Fin 256))) :
    have : NeZero n := ⟨by omega⟩
    (koopmanRealization (wolframRule w) (n := n)).toLinearMap.charpoly.rootMultiplicity 1 = 2 ∧
    (koopmanRealization (wolframRule w) (n := n)).toLinearMap.charpoly.rootMultiplicity (-1) =
      0 := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  have hw' : w ∈ ({0, 8, 32, 128, 136, 160} : Finset (Fin 256)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    tauto
  have h12 := categoryI_cycleLengthSpectrum_bounds hn hw'
  dsimp only at h12
  have hm := rootMultiplicity_neg_one_charpoly_koopmanOp
    (globalRule (wolframRule w) (n := n)) h12.1
  simp only [koopmanRealization_def, toLinearMap_koopmanCLM]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · have hs := cycleLengthSpectrum_rule128 hn; dsimp only at hs
    rw [hs] at hm; simpa [Multiset.count_cons] using hm
  · have hs := cycleLengthSpectrum_rule136 hn; dsimp only at hs
    rw [hs] at hm; simpa [Multiset.count_cons] using hm

/-- Exact algebraic multiplicities of `1` and `-1` for Category `I_{1/2}` Rule `32` (`n ≥ 4`). -/
theorem categoryI_half_rule32_rootMultiplicity {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    (koopmanRealization (wolframRule 32) (n := n)).toLinearMap.charpoly.rootMultiplicity 1 =
      (if Even n then 2 else 1) ∧
    (koopmanRealization (wolframRule 32) (n := n)).toLinearMap.charpoly.rootMultiplicity (-1) =
      (if Even n then 1 else 0) := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  have h12 := categoryI_cycleLengthSpectrum_bounds hn (w := 32) (by decide)
  dsimp only at h12
  have hm := rootMultiplicity_neg_one_charpoly_koopmanOp
    (globalRule (wolframRule 32) (n := n)) h12.1
  have hs := cycleLengthSpectrum_rule32 hn; dsimp only at hs
  rw [hs] at hm
  simp only [koopmanRealization_def, toLinearMap_koopmanCLM]
  by_cases hev : Even n
  · simpa [hev] using hm
  · simpa [hev] using hm

/-- Exact algebraic multiplicities of `1` and `-1` for Category `I_{1/2}` Rule `160` (`n ≥ 4`). -/
theorem categoryI_half_rule160_rootMultiplicity {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    (koopmanRealization (wolframRule 160) (n := n)).toLinearMap.charpoly.rootMultiplicity 1 =
      (if Even n then 3 else 2) ∧
    (koopmanRealization (wolframRule 160) (n := n)).toLinearMap.charpoly.rootMultiplicity (-1) =
      (if Even n then 1 else 0) := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  have h12 := categoryI_cycleLengthSpectrum_bounds hn (w := 160) (by decide)
  dsimp only at h12
  have hm := rootMultiplicity_neg_one_charpoly_koopmanOp
    (globalRule (wolframRule 160) (n := n)) h12.1
  have hs := cycleLengthSpectrum_rule160 hn; dsimp only at hs
  rw [hs] at hm
  simp only [koopmanRealization_def, toLinearMap_koopmanCLM]
  by_cases hev : Even n
  · simpa [hev] using hm
  · simpa [hev] using hm

/-- Erratum (`ECA.tex:679`): for Rule `160` and any odd `n ≥ 4`, eigenvalue `1` has both algebraic
and geometric multiplicity `2` (not `1`). -/
theorem rule160_odd_rootMultiplicity_one_eq_two {n : ℕ} (hn : 4 ≤ n) (hodd : Odd n) :
    have : NeZero n := ⟨by omega⟩
    (koopmanRealization (wolframRule 160) (n := n)).toLinearMap.charpoly.rootMultiplicity 1 = 2 ∧
    Module.finrank ℂ
      (Module.End.eigenspace (koopmanOp (globalRule (wolframRule 160) (n := n))) 1) = 2 := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  have hnev : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
  refine ⟨?_, ?_⟩
  · have hm := categoryI_half_rule160_rootMultiplicity hn
    dsimp only at hm
    simpa [hnev] using hm.1
  · have hs := cycleLengthSpectrum_rule160 hn
    dsimp only at hs
    rw [finrank_eigenspace_one, hs, ite_eq_right_iff.mpr (fun h ↦ absurd h hnev)]
    simp

/-- Explicit `n = 5` counterexample witnessing the erratum at `ECA.tex:679` for Rule `160`:
`1` has algebraic and geometric multiplicity `2` rather than `1`. -/
theorem rule160_n5_erratum_witness :
    4 ≤ 5 ∧ Odd 5 ∧
    (koopmanRealization (wolframRule 160) (n := 5)).toLinearMap.charpoly.rootMultiplicity 1 = 2 ∧
    (koopmanRealization (wolframRule 160) (n := 5)).toLinearMap.charpoly.rootMultiplicity 1 ≠ 1 ∧
    Module.finrank ℂ
      (Module.End.eigenspace (koopmanOp (globalRule (wolframRule 160) (n := 5))) 1) = 2 ∧
    Module.finrank ℂ
      (Module.End.eigenspace (koopmanOp (globalRule (wolframRule 160) (n := 5))) 1) ≠ 1 := by
  have h := rule160_odd_rootMultiplicity_one_eq_two (by decide : 4 ≤ 5) (by decide : Odd 5)
  dsimp only at h
  exact ⟨by decide, by decide, h.1, by omega, h.2, by omega⟩

/-! ### Canonical Category II and Category III Examples (Rules `204`, `51`, and `15`) -/

/-- Exact cycle length spectrum and algebraic multiplicities (`1` and `0`) for Rule `204`
(family `II_1`, identity rule) for all `n ≥ 4`. -/
theorem cycleLengthSpectrum_rule204 {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    cycleLengthSpectrum (globalRule (wolframRule 204) (n := n)) =
      Multiset.replicate (2 ^ n) 1 ∧
    (koopmanRealization (wolframRule 204) (n := n)).toLinearMap.charpoly.rootMultiplicity 1 =
      2 ^ n ∧
    (koopmanRealization (wolframRule 204) (n := n)).toLinearMap.charpoly.rootMultiplicity 0 =
      0 := by
  classical
  dsimp only
  have : NeZero n := ⟨by omega⟩
  let T := globalRule (wolframRule 204) (n := n)
  have hfix : ∀ u : State n, T u = u := by
    intro u
    ext j
    simp only [T, globalRule_apply]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  have hper : ∀ u : State n, u ∈ periodicPts T :=
    fun u ↦ mk_mem_periodicPts zero_lt_one (hfix u)
  have hm1 : ∀ m ∈ cycleLengthSpectrum T, m = 1 := by
    intro m hm
    let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
    rw [cycleLengthSpectrum_def, Multiset.mem_map] at hm
    obtain ⟨q, _, rfl⟩ := hm
    obtain ⟨u, rfl, hu⟩ := exists_mem_periodicPts_in_comp T q
    rw [componentCycleLength_eq_minimalPeriod T hu,
      minimalPeriod_eq_one_iff_isFixedPt.mpr (hfix u)]
  have hrep : cycleLengthSpectrum T = Multiset.replicate (cycleLengthSpectrum T).card 1 :=
    Multiset.eq_replicate.mpr ⟨rfl, hm1⟩
  have hsum : (cycleLengthSpectrum T).sum = 2 ^ n := by
    rw [sum_cycleLengthSpectrum, Fintype.card_congr (Equiv.subtypeUnivEquiv hper), card_state]
  have hcard : (cycleLengthSpectrum T).card = 2 ^ n := by
    have hs := congrArg Multiset.sum hrep
    simp only [Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
    rw [← hs, hsum]
  have hspec : cycleLengthSpectrum T = Multiset.replicate (2 ^ n) 1 := by
    rwa [hcard] at hrep
  refine ⟨hspec, ?_, ?_⟩
  · rw [koopmanRealization_def, toLinearMap_koopmanCLM, rootMultiplicity_one_charpoly_koopmanOp,
      hspec, Multiset.card_replicate]
  · rw [koopmanRealization_def, toLinearMap_koopmanCLM, rootMultiplicity_zero_charpoly_koopmanOp]
    have hempty : (@Finset.filter _ (fun u : State n ↦ u ∉ Function.periodicPts T)
        (Classical.decPred _) Finset.univ) = ∅ := by
      ext u
      simp [hper u]
    rw [hempty, Finset.card_empty]

/-- Exact cycle length spectrum and algebraic multiplicities (`1` and `-1`) for Rule `51`
(family `II_2`, bitwise inversion) for all `n ≥ 4`. -/
theorem cycleLengthSpectrum_rule51 {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    cycleLengthSpectrum (globalRule (wolframRule 51) (n := n)) =
      Multiset.replicate (2 ^ (n - 1)) 2 ∧
    (koopmanRealization (wolframRule 51) (n := n)).toLinearMap.charpoly.rootMultiplicity 1 =
      2 ^ (n - 1) ∧
    (koopmanRealization (wolframRule 51) (n := n)).toLinearMap.charpoly.rootMultiplicity (-1) =
      2 ^ (n - 1) := by
  classical
  dsimp only
  have : NeZero n := ⟨by omega⟩
  let T := globalRule (wolframRule 51) (n := n)
  have hstep : T = compState := by
    ext u j
    simp only [T, globalRule_apply, compState_apply]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  have hper2 : ∀ u : State n, IsPeriodicPt T 2 u := by
    intro u
    change (T^[2]) u = u
    rw [Function.iterate_succ_apply, Function.iterate_one, hstep, compState_compState]
  have hper : ∀ u : State n, u ∈ periodicPts T :=
    fun u ↦ mk_mem_periodicPts (by decide : 0 < 2) (hper2 u)
  have hne : ∀ u : State n, T u ≠ u := by
    intro u h
    have h0 := congrFun h ⟨0, by omega⟩
    rw [hstep, compState_apply] at h0
    cases hb : u ⟨0, by omega⟩ <;> simp at h0
  have hmin2 : ∀ u : State n, minimalPeriod T u = 2 := by
    intro u
    have hle : minimalPeriod T u ≤ 2 := (hper2 u).minimalPeriod_le (by decide)
    have hpos : 1 ≤ minimalPeriod T u := minimalPeriod_pos_of_mem_periodicPts (hper u)
    have hne1 : minimalPeriod T u ≠ 1 :=
      fun h1 ↦ hne u (minimalPeriod_eq_one_iff_isFixedPt.mp h1)
    omega
  have hm2 : ∀ m ∈ cycleLengthSpectrum T, m = 2 := by
    intro m hm
    let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
    rw [cycleLengthSpectrum_def, Multiset.mem_map] at hm
    obtain ⟨q, _, rfl⟩ := hm
    obtain ⟨u, rfl, hu⟩ := exists_mem_periodicPts_in_comp T q
    rw [componentCycleLength_eq_minimalPeriod T hu, hmin2 u]
  have hrep : cycleLengthSpectrum T = Multiset.replicate (cycleLengthSpectrum T).card 2 :=
    Multiset.eq_replicate.mpr ⟨rfl, hm2⟩
  have hsum : (cycleLengthSpectrum T).sum = 2 ^ n := by
    rw [sum_cycleLengthSpectrum, Fintype.card_congr (Equiv.subtypeUnivEquiv hper), card_state]
  have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hcard : (cycleLengthSpectrum T).card = 2 ^ (n - 1) := by
    have hs := congrArg Multiset.sum hrep
    simp only [Multiset.sum_replicate, smul_eq_mul] at hs
    rw [hsum, hpow] at hs
    omega
  have hspec : cycleLengthSpectrum T = Multiset.replicate (2 ^ (n - 1)) 2 := by
    rwa [hcard] at hrep
  have hmult := rootMultiplicity_neg_one_charpoly_koopmanOp T (fun m hm ↦ Or.inr (hm2 m hm))
  rw [hspec, Multiset.count_replicate, Multiset.count_replicate] at hmult
  simp only [koopmanRealization_def, toLinearMap_koopmanCLM]
  refine ⟨hspec, ?_, ?_⟩
  · simpa using hmult.1
  · simpa using hmult.2

/-- Parity dichotomy in the cycle length spectrum of Rule `15` (family `III_{1/2}`) for all
`n ≥ 4`: all cycle lengths divide `n` and `n ∈ Γ_{15_n}` when `Even n`, while all cycle lengths
divide `2 * n` and `2 * n ∈ Γ_{15_n}` when `Odd n`. -/
theorem cycleLengthSpectrum_rule15_parity {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    (Even n →
      (∀ m ∈ cycleLengthSpectrum (globalRule (wolframRule 15) (n := n)), m ∣ n) ∧
      n ∈ cycleLengthSpectrum (globalRule (wolframRule 15) (n := n))) ∧
    (Odd n →
      (∀ m ∈ cycleLengthSpectrum (globalRule (wolframRule 15) (n := n)), m ∣ 2 * n) ∧
      2 * n ∈ cycleLengthSpectrum (globalRule (wolframRule 15) (n := n))) := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  let T := globalRule (wolframRule 15) (n := n)
  have hstep : ∀ (u : State n) (j : Fin n), T u j = !(u (leftNeighbor j)) := by
    intro u j
    simp only [T, globalRule_apply]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  have hiter : ∀ (k : ℕ) (u : State n) (j : Fin n),
      (T^[k]) u j = if Even k then u ((leftNeighbor^[k]) j) else !(u ((leftNeighbor^[k]) j)) := by
    intro k
    induction k with
    | zero => intro u j; simp
    | succ k ih =>
      intro u j
      rw [Function.iterate_succ_apply', hstep, ih u (leftNeighbor j),
        ← Function.iterate_succ_apply leftNeighbor k j]
      by_cases hk : Even k
      · have hodd : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk
        simp [hk, hodd]
      · have hev1 : Even (k + 1) := Nat.even_add_one.mpr hk
        simp [hk, hev1]
  have hleft_n : ∀ j : Fin n, (leftNeighbor^[n]) j = j := by
    intro j
    ext
    rw [leftNeighbor_iterate_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  have hper_even : Even n → ∀ u : State n, IsPeriodicPt T n u := by
    intro hev u
    ext j
    rw [hiter, ite_eq_left_iff.mpr (fun h ↦ absurd hev h), hleft_n j]
  have hper_two_n : ∀ u : State n, IsPeriodicPt T (2 * n) u := by
    intro u
    ext j
    rw [hiter, ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul n) h),
      two_mul, Function.iterate_add_apply, hleft_n, hleft_n]
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  let j2 : Fin n := ⟨2, by omega⟩
  let u0 : State n := fun j ↦ decide (j.val = 0)
  have hper_lower : ∀ (k : ℕ), 0 < k → IsPeriodicPt T k u0 →
      (Even n → n ≤ k) ∧ (Odd n → 2 * n ≤ k) := by
    intro k hk_pos hk_per
    by_cases hk_ev : Even k
    · have hj0 : (T^[k]) u0 j0 = u0 j0 := congrFun hk_per j0
      rw [hiter, ite_eq_left_iff.mpr (fun h ↦ absurd hk_ev h)] at hj0
      have hu0_eq : u0 ((leftNeighbor^[k]) j0) = true := by simpa [u0, j0] using hj0
      have hl_val : (leftNeighbor^[k]) j0 = j0 := by
        ext
        simpa [u0, j0] using hu0_eq
      have hr_val := congrArg (rightNeighbor^[k]) hl_val
      rw [rightNeighbor_iterate_leftNeighbor_iterate] at hr_val
      have hk_mod : k % n = 0 := by
        have hval := congrArg Fin.val hr_val
        rw [rightNeighbor_iterate_val] at hval
        simpa [j0] using hval.symm
      have hdvd : n ∣ k := Nat.dvd_of_mod_eq_zero hk_mod
      obtain ⟨q, rfl⟩ := hdvd
      have hq_pos : 0 < q := by nlinarith
      refine ⟨fun _ ↦ Nat.le_mul_of_pos_right n hq_pos, fun hodd ↦ ?_⟩
      have hq_ev : Even q := by
        by_contra hq_odd
        rw [Nat.not_even_iff_odd] at hq_odd
        exact Nat.not_even_iff_odd.mpr (hodd.mul hq_odd) hk_ev
      obtain ⟨r, rfl⟩ := hq_ev
      have hr_pos : 1 ≤ r := by omega
      have h2q : 2 ≤ r + r := by omega
      rw [mul_comm 2 n]
      exact Nat.mul_le_mul_left n h2q
    · exfalso
      have h1 := congrFun hk_per j1
      have h2 := congrFun hk_per j2
      rw [hiter, ite_eq_right_iff.mpr (fun h ↦ absurd h hk_ev)] at h1 h2
      have hu1 : u0 ((leftNeighbor^[k]) j1) = true := by
        simpa [u0, j1] using h1
      have hu2 : u0 ((leftNeighbor^[k]) j2) = true := by
        simpa [u0, j2] using h2
      have hl1 : (leftNeighbor^[k]) j1 = j0 := by
        ext; simpa [u0, j0] using hu1
      have hl2 : (leftNeighbor^[k]) j2 = j0 := by
        ext; simpa [u0, j0] using hu2
      have hinj : j1 = j2 := by
        have h := congrArg (rightNeighbor^[k]) (hl1.trans hl2.symm)
        rwa [rightNeighbor_iterate_leftNeighbor_iterate,
          rightNeighbor_iterate_leftNeighbor_iterate] at h
      have hv := congrArg Fin.val hinj
      simp [j1, j2] at hv
  refine ⟨fun hev ↦ ⟨?_, ?_⟩, fun hodd ↦ ⟨?_, ?_⟩⟩
  · intro m hm
    let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
    rw [cycleLengthSpectrum_def, Multiset.mem_map] at hm
    obtain ⟨q, _, rfl⟩ := hm
    obtain ⟨u, rfl, hu⟩ := exists_mem_periodicPts_in_comp T q
    rw [componentCycleLength_eq_minimalPeriod T hu]
    exact (hper_even hev u).minimalPeriod_dvd
  · have hu0 : u0 ∈ periodicPts T := mk_mem_periodicPts (by omega) (hper_even hev u0)
    have hmp : minimalPeriod T u0 = n := by
      apply le_antisymm
      · exact (hper_even hev u0).minimalPeriod_le (by omega)
      · exact (hper_lower _ (minimalPeriod_pos_of_mem_periodicPts hu0)
          (isPeriodicPt_minimalPeriod T u0)).1 hev
    let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
    have hmem : componentCycleLength T (Quotient.mk (funcGraphSetoid T) u0) ∈
        cycleLengthSpectrum T :=
      Multiset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
    rwa [componentCycleLength_eq_minimalPeriod T hu0, hmp] at hmem
  · intro m hm
    let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
    rw [cycleLengthSpectrum_def, Multiset.mem_map] at hm
    obtain ⟨q, _, rfl⟩ := hm
    obtain ⟨u, rfl, hu⟩ := exists_mem_periodicPts_in_comp T q
    rw [componentCycleLength_eq_minimalPeriod T hu]
    exact (hper_two_n u).minimalPeriod_dvd
  · have hu0 : u0 ∈ periodicPts T := mk_mem_periodicPts (by omega) (hper_two_n u0)
    have hmp : minimalPeriod T u0 = 2 * n := by
      apply le_antisymm
      · exact (hper_two_n u0).minimalPeriod_le (by omega)
      · exact (hper_lower _ (minimalPeriod_pos_of_mem_periodicPts hu0)
          (isPeriodicPt_minimalPeriod T u0)).2 hodd
    let _ : Fintype (Quotient (funcGraphSetoid T)) := Fintype.ofFinite _
    have hmem : componentCycleLength T (Quotient.mk (funcGraphSetoid T) u0) ∈
        cycleLengthSpectrum T :=
      Multiset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
    rwa [componentCycleLength_eq_minimalPeriod T hu0, hmp] at hmem

end Papers.arxiv_2610_10967
