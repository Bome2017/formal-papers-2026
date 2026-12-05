module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Lehr, Florian Bruse, "Finite
   Convergence of the Modal Mu-Calculus on Almost-Periodic Words", arXiv:2607.08181,
   https://arxiv.org/abs/2607.08181. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Cslib.Foundations.Data.OmegaSequence.Init
public import Mathlib.Computability.Language
public import Mathlib.Computability.Partrec
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Mathlib.Order.Filter.AtTopBot.Defs

import Cslib.Foundations.Data.OmegaSequence.InfOcc
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Infix
import Mathlib.Data.Set.Finite.Lattice

/-!
# Infinite Words, Factors, Almost-Periodicity, and Lemma `lem:fac:finite`

Formalizes the word-combinatorics preliminaries of Section 2 (`sec:prel`, `main.tex:147-180`)
and Lemma `lem:fac:finite` (`main.tex:371-406`) of Lehr and Bruse,
*Finite Convergence of the Modal μ-Calculus on Almost-Periodic Words* (`arXiv:2607.08181`),
built on `Cslib.ωSequence`, `Language`, and `InformationTheory.IsPrefixFree`.

## Main definitions

* `factors`, `infFactors`: sets `F(w)` and `F_∞(w)` of factors and recurrent factors of an
  infinite word `w : Cslib.ωSequence α`.
* `IsUltimatelyPeriodic`: ultimate periodicity (`w = u v^ω` with nonempty finite `u, v`).
* `IsUniformlyRecurrentFactor`, `AbsentAfter`, `IsUniformlyRecurrent`, `IsAlmostPeriodic`:
  recurrence and almost-periodicity of infinite words.
* `recurrenceDist`: recurrence distance `R_w(u)` of a finite word `u` in `w`.
* `EffectivelyConstructible`, `EffectivelyAlmostPeriodic`: computability notions via
  `Computable`.

## Main results

* `lemma_fac_finite_literal_false`: counterexample refuting the literal typo
  `L∗ * L ⊓ F(w)` in `main.tex:374`.
* `lemma_fac_finite`: repaired Lemma `lem:fac:finite` (`Set.Finite (L∗ * L' ⊓ F(w))`).
* `isAlmostPeriodic_slidingWindow`: finite-window annotations of almost-periodic words remain
  almost periodic.
* `exists_ramsey_triangle`: finite 3-clique Ramsey lemma for finite colorings (used downstream for
  bounded idempotent factorizations).
-/

public section

namespace Papers.arxiv_2607_08181

open Cslib Cslib.ωSequence InformationTheory
open scoped Computability

universe u v

variable {α : Type u}

/-! ### Factors and Recurrent Factors -/

/-- The language `F(w)` of finite factors of an infinite word `w`. -/
def factors (w : ωSequence α) : Language α :=
  {v : List α | ∃ i : ℕ, w.extract i (i + v.length) = v}

/-- The language `F_∞(w)` of finite factors occurring infinitely often in `w`. -/
def infFactors (w : ωSequence α) : Language α :=
  {v : List α | ∀ N : ℕ, ∃ i ≥ N, w.extract i (i + v.length) = v}

theorem mem_factors_iff {w : ωSequence α} {v : List α} :
    v ∈ factors w ↔ ∃ i : ℕ, w.extract i (i + v.length) = v :=
  Iff.rfl

theorem mem_infFactors_iff {w : ωSequence α} {v : List α} :
    v ∈ infFactors w ↔ ∀ N : ℕ, ∃ i ≥ N, w.extract i (i + v.length) = v :=
  Iff.rfl

theorem mem_factors_iff_append {w : ωSequence α} {v : List α} :
    v ∈ factors w ↔ ∃ (u : List α) (w' : ωSequence α), u ++ω (v ++ω w') = w := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨w.take i, w.drop (i + v.length), ?_⟩
    rw [← ωSequence.append_append_ωSequence, ← ωSequence.extract_eq_take]
    have hcat : w.extract 0 i ++ v = w.extract 0 (i + v.length) := by
      conv_lhs => rw [← hi]
      exact ωSequence.append_extract_extract (Nat.zero_le i) (Nat.le_add_right i v.length)
    rw [hcat, ωSequence.append_extract_drop]
  · rintro ⟨u, w', rfl⟩
    refine ⟨u.length, ?_⟩
    rw [ωSequence.extract_append_right_right le_rfl, Nat.sub_self,
      Nat.add_sub_cancel_left, ωSequence.extract_eq_take,
      ωSequence.take_append_of_le_length v.length v w' le_rfl, List.take_length]

theorem infFactors_subset_factors (w : ωSequence α) :
    infFactors w ≤ factors w := by
  intro v hv
  obtain ⟨i, _, hi⟩ := hv 0
  exact ⟨i, hi⟩

theorem nil_mem_infFactors (w : ωSequence α) : [] ∈ infFactors w := by
  intro N
  exact ⟨N, le_rfl, by simp⟩

theorem nil_mem_factors (w : ωSequence α) : [] ∈ factors w :=
  infFactors_subset_factors w (nil_mem_infFactors w)

theorem extract_mem_factors (w : ωSequence α) (m n : ℕ) :
    w.extract m n ∈ factors w := by
  by_cases hmn : m ≤ n
  · refine ⟨m, ?_⟩
    rw [ωSequence.length_extract, Nat.add_sub_cancel' hmn]
  · have hnil : w.extract m n = [] := ωSequence.extract_eq_nil_iff.mpr (Nat.le_of_not_ge hmn)
    rw [hnil]
    exact nil_mem_factors w

/-- Every infix of an extracted factor of `w` occurs at an explicit position in `w`. -/
theorem exists_extract_of_infix_extract {w : ωSequence α} {m n : ℕ} {u : List α}
    (hmn : m ≤ n) (h : u <:+: w.extract m n) :
    ∃ i : ℕ, m ≤ i ∧ i + u.length ≤ n ∧ w.extract i (i + u.length) = u := by
  rcases h with ⟨s, t, hst⟩
  have hlen : s.length + u.length + t.length = n - m := by
    have := congrArg List.length hst
    simp only [List.length_append, ωSequence.length_extract] at this
    exact this
  refine ⟨m + s.length, Nat.le_add_right m s.length, by omega, ?_⟩
  have htake : ((s ++ u ++ t).drop s.length).take u.length = u := by
    rw [List.append_assoc, List.drop_left, List.take_left]
  rw [hst] at htake
  rw [ωSequence.drop_extract (by omega), ωSequence.take_extract (by omega)] at htake
  exact htake

/-- Conversely, any occurrence of `u` inside `[m, n]` witnesses `u <:+: w.extract m n`. -/
theorem infix_extract_of_extract_eq {w : ωSequence α} {m n i : ℕ} {u : List α}
    (hmi : m ≤ i) (hin : i + u.length ≤ n) (heq : w.extract i (i + u.length) = u) :
    u <:+: w.extract m n := by
  refine ⟨w.extract m i, w.extract (i + u.length) n, ?_⟩
  have h1 : w.extract m i ++ u = w.extract m (i + u.length) := by
    conv_lhs => rw [← heq]
    exact ωSequence.append_extract_extract hmi (Nat.le_add_right i u.length)
  rw [h1, ωSequence.append_extract_extract (le_trans hmi (Nat.le_add_right i u.length)) hin]

theorem factors_of_infix {w : ωSequence α} {u v : List α} (hv : v ∈ factors w) (huv : u <:+: v) :
    u ∈ factors w := by
  obtain ⟨i, hi⟩ := hv
  rw [← hi] at huv
  obtain ⟨j, _, _, hj⟩ := exists_extract_of_infix_extract (Nat.le_add_right i v.length) huv
  exact ⟨j, hj⟩

theorem infFactors_of_infix {w : ωSequence α} {u v : List α}
    (hv : v ∈ infFactors w) (huv : u <:+: v) : u ∈ infFactors w := by
  intro N
  obtain ⟨i, hiN, hi⟩ := hv N
  rw [← hi] at huv
  obtain ⟨j, hij, _, hj⟩ := exists_extract_of_infix_extract (Nat.le_add_right i v.length) huv
  exact ⟨j, le_trans hiN hij, hj⟩

theorem factors_drop_subset (w : ωSequence α) (n : ℕ) :
    factors (w.drop n) ≤ factors w := by
  rintro v ⟨i, hi⟩
  refine ⟨n + i, ?_⟩
  rw [ωSequence.extract_drop, ← Nat.add_assoc] at hi
  exact hi

theorem infFactors_drop_eq (w : ωSequence α) (n : ℕ) :
    infFactors (w.drop n) = infFactors w := by
  ext v
  constructor
  · intro hv N
    obtain ⟨i, hiN, hi⟩ := hv N
    rw [ωSequence.extract_drop, ← Nat.add_assoc] at hi
    exact ⟨n + i, le_trans hiN (Nat.le_add_left i n), hi⟩
  · intro hv N
    obtain ⟨i, hiN, hi⟩ := hv (n + N)
    refine ⟨i - n, by omega, ?_⟩
    rw [ωSequence.extract_drop]
    have h1 : n + (i - n) = i := by omega
    have h2 : n + (i - n + v.length) = i + v.length := by omega
    rw [h1, h2]
    exact hi

theorem mem_infFactors_iff_frequently {w : ωSequence α} {v : List α} :
    v ∈ infFactors w ↔ ∃ᶠ i in Filter.atTop, w.extract i (i + v.length) = v := by
  rw [Filter.frequently_atTop]
  rfl

theorem exists_infFactor_of_length [Finite α] (w : ωSequence α) (m : ℕ) :
    ∃ v ∈ infFactors w, v.length = m := by
  let f : ℕ → {v : List α // v.length = m} :=
    fun i ↦ ⟨w.extract i (i + m), by simp⟩
  have hfin : Finite {v : List α // v.length = m} := by
    refine Finite.of_equiv (Fin m → α) ?_
    exact
      { toFun := fun g ↦ ⟨List.ofFn g, List.length_ofFn⟩
        invFun := fun l i ↦ l.1[i.1]'(by omega)
        left_inv := fun g ↦ funext fun i ↦ by simp
        right_inv := fun l ↦ Subtype.ext (List.ext_getElem (by simp [l.2]) fun i hi _ ↦ by simp) }
  obtain ⟨⟨v, hv⟩, hinf⟩ := Finite.exists_infinite_fiber f
  refine ⟨v, fun N ↦ ?_, hv⟩
  have hsub : Set.Infinite {i : ℕ | f i = ⟨v, hv⟩} := Set.infinite_coe_iff.mp hinf
  obtain ⟨i, hi, hiN⟩ := hsub.exists_gt N
  refine ⟨i, le_of_lt hiN, ?_⟩
  have hfeq : (f i).1 = v := congrArg Subtype.val hi
  simpa [f, hv] using hfeq

/-! ### Periodicity, Uniform Recurrence, and Almost-Periodicity -/

/-- An infinite word `w` is ultimately periodic (`w = u v^ω` for finite nonempty `u, v`,
matching `main.tex:157`). -/
def IsUltimatelyPeriodic (w : ωSequence α) : Prop :=
  ∃ (u v : List α), u ≠ [] ∧ v ≠ [] ∧ ∃ w' : ωSequence α, w = u ++ω w' ∧ w' = v ++ω w'

theorem isUltimatelyPeriodic_iff_shift {w : ωSequence α} :
    IsUltimatelyPeriodic w ↔ ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ i ≥ N, w (i + p) = w i := by
  constructor
  · rintro ⟨u, v, _, hv, w', rfl, hw'⟩
    refine ⟨v.length, List.length_pos_iff.mpr hv, u.length, fun i hi ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_assoc, ωSequence.get_append_right, ωSequence.get_append_right]
    conv_lhs => rw [hw']
    rw [Nat.add_comm k v.length, ωSequence.get_append_right]
  · rintro ⟨p, hp, N, hper⟩
    refine ⟨w.take (N + p), w.extract N (N + p), ?_, ?_, w.drop (N + p), ?_, ?_⟩
    · intro h
      have := congrArg List.length h
      simp at this
      omega
    · intro h
      have := ωSequence.extract_eq_nil_iff.mp h
      omega
    · exact (ωSequence.append_take_drop (N + p) w).symm
    · ext k
      by_cases hk : k < p
      · have hlen : (w.extract N (N + p)).length = p := by simp
        rw [ωSequence.get_append_left k (w.extract N (N + p)) (w.drop (N + p)) (by omega),
          ωSequence.get_extract (by omega), ωSequence.get_drop]
        have hidx : N + p + k = (N + k) + p := by omega
        rw [hidx]
        exact hper (N + k) (Nat.le_add_right N k)
      · have hlen : (w.extract N (N + p)).length = p := by simp
        rw [ωSequence.get_append_right' (by omega), ωSequence.get_drop, ωSequence.get_drop, hlen]
        have h1 : N + p + k = (N + p + (k - p)) + p := by omega
        rw [h1]
        exact hper (N + p + (k - p)) (by omega)

/-- A finite word `u` is uniformly recurrent in `w` if it occurs in every factor of `w` of some
fixed length `k` (`main.tex:158-159`). -/
def IsUniformlyRecurrentFactor (w : ωSequence α) (u : List α) : Prop :=
  ∃ k : ℕ, ∀ i : ℕ, u <:+: w.extract i (i + k)

theorem isUniformlyRecurrentFactor_iff {w : ωSequence α} {u : List α} :
    IsUniformlyRecurrentFactor w u ↔ ∃ k : ℕ, ∀ i : ℕ, u <:+: w.extract i (i + k) :=
  Iff.rfl

/-- A finite word `u` does not appear in `w` after the prefix of length `k`
(`main.tex:161-162`). -/
def AbsentAfter (w : ωSequence α) (u : List α) (k : ℕ) : Prop :=
  ∀ i ≥ k, w.extract i (i + u.length) ≠ u

theorem absentAfter_iff {w : ωSequence α} {u : List α} {k : ℕ} :
    AbsentAfter w u k ↔ ∀ i ≥ k, w.extract i (i + u.length) ≠ u :=
  Iff.rfl

theorem absentAfter_iff_notMem_factors_drop {w : ωSequence α} {u : List α} {k : ℕ} :
    AbsentAfter w u k ↔ u ∉ factors (w.drop k) := by
  constructor
  · rintro habs ⟨j, hj⟩
    rw [ωSequence.extract_drop, ← Nat.add_assoc] at hj
    exact habs (k + j) (Nat.le_add_right k j) hj
  · intro hnot i hi heq
    apply hnot
    refine ⟨i - k, ?_⟩
    rw [ωSequence.extract_drop]
    have h1 : k + (i - k) = i := by omega
    have h2 : k + (i - k + u.length) = i + u.length := by omega
    rw [h1, h2]
    exact heq

theorem exists_absentAfter_iff_notMem_infFactors {w : ωSequence α} {u : List α} :
    (∃ k : ℕ, AbsentAfter w u k) ↔ u ∉ infFactors w := by
  change (∃ k : ℕ, ∀ i ≥ k, w.extract i (i + u.length) ≠ u) ↔
    ¬ ∀ N : ℕ, ∃ i ≥ N, w.extract i (i + u.length) = u
  push Not
  rfl

theorem isUniformlyRecurrentFactor_imp_mem_infFactors {w : ωSequence α} {u : List α}
    (hu : IsUniformlyRecurrentFactor w u) : u ∈ infFactors w := by
  obtain ⟨k, hk⟩ := hu
  intro N
  obtain ⟨i, hiN, _, hi⟩ := exists_extract_of_infix_extract (Nat.le_add_right N k) (hk N)
  exact ⟨i, hiN, hi⟩

theorem not_isUniformlyRecurrentFactor_of_absentAfter {w : ωSequence α} {u : List α} {k : ℕ}
    (h : AbsentAfter w u k) : ¬ IsUniformlyRecurrentFactor w u :=
  fun hu ↦ (exists_absentAfter_iff_notMem_infFactors.mp ⟨k, h⟩)
    (isUniformlyRecurrentFactor_imp_mem_infFactors hu)

/-- An infinite word `w` is uniformly recurrent if every finite word is either uniformly recurrent
in `w` or does not appear in `w` at all (`main.tex:160`). -/
def IsUniformlyRecurrent (w : ωSequence α) : Prop :=
  ∀ u : List α, IsUniformlyRecurrentFactor w u ∨ u ∉ factors w

/-- An infinite word `w` is almost periodic if every finite word is either uniformly recurrent
in `w` or does not appear after some finite prefix (`main.tex:161-162`). -/
def IsAlmostPeriodic (w : ωSequence α) : Prop :=
  ∀ u : List α, IsUniformlyRecurrentFactor w u ∨ ∃ k : ℕ, AbsentAfter w u k

theorem isAlmostPeriodic_iff_infFactors {w : ωSequence α} :
    IsAlmostPeriodic w ↔ ∀ u ∈ infFactors w, IsUniformlyRecurrentFactor w u := by
  constructor
  · intro hw u hu
    rcases hw u with h | h
    · exact h
    · exact False.elim ((exists_absentAfter_iff_notMem_infFactors.mp h) hu)
  · intro hw u
    by_cases hu : u ∈ infFactors w
    · exact Or.inl (hw u hu)
    · exact Or.inr (exists_absentAfter_iff_notMem_infFactors.mpr hu)

theorem isAlmostPeriodic_of_isUniformlyRecurrent {w : ωSequence α}
    (hw : IsUniformlyRecurrent w) : IsAlmostPeriodic w := by
  intro u
  rcases hw u with h | h
  · exact Or.inl h
  · exact Or.inr ⟨0, fun i _ hi ↦ h ⟨i, hi⟩⟩

/-- Every ultimately periodic word is almost periodic. -/
theorem isAlmostPeriodic_of_isUltimatelyPeriodic {w : ωSequence α}
    (hw : IsUltimatelyPeriodic w) : IsAlmostPeriodic w := by
  obtain ⟨p, hp, N, hper⟩ := isUltimatelyPeriodic_iff_shift.mp hw
  have hper_mul : ∀ m i, N ≤ i → w (i + m * p) = w i := by
    intro m
    induction m with
    | zero => intro i _; simp
    | succ m ih =>
      intro i hi
      have hidx : i + (m + 1) * p = (i + m * p) + p := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      rw [hidx, hper (i + m * p) (by omega), ih i hi]
  rw [isAlmostPeriodic_iff_infFactors]
  intro u hu
  obtain ⟨j, hjN, hj⟩ := hu N
  refine ⟨(j - N) + p + u.length + N, fun i ↦ ?_⟩
  let q := (max i j - j + p - 1) / p
  have hpos : i ≤ j + q * p := by
    have h1 : max i j - j ≤ q * p := by
      have hdm : p * q + (max i j - j + p - 1) % p = max i j - j + p - 1 :=
        Nat.div_add_mod (max i j - j + p - 1) p
      have hmod : (max i j - j + p - 1) % p < p := Nat.mod_lt (max i j - j + p - 1) hp
      rw [Nat.mul_comm] at hdm
      omega
    omega
  have hupper : j + q * p + u.length ≤ i + ((j - N) + p + u.length + N) := by
    by_cases hij : i ≤ j
    · have hq0 : q = 0 := by
        have : max i j - j = 0 := by omega
        simp only [q, this, zero_add]
        exact Nat.div_eq_of_lt (by omega)
      simp only [hq0, zero_mul, add_zero]
      omega
    · have h1 : q * p ≤ max i j - j + p - 1 := Nat.div_mul_le_self _ _
      omega
  refine infix_extract_of_extract_eq hpos hupper ?_
  rw [← hj]
  apply List.ext_getElem (by simp)
  intro r hr _
  rw [ωSequence.get_extract (by simp at hr; omega), ωSequence.get_extract (by simp at hr; omega)]
  have hidx : j + q * p + r = (j + r) + q * p := by omega
  rw [hidx]
  exact hper_mul q (j + r) (by omega)

/-- Suffixes of an almost-periodic word remain almost periodic. -/
theorem isAlmostPeriodic_drop {w : ωSequence α} (hw : IsAlmostPeriodic w) (n : ℕ) :
    IsAlmostPeriodic (w.drop n) := by
  rw [isAlmostPeriodic_iff_infFactors] at hw ⊢
  intro u hu
  rw [infFactors_drop_eq] at hu
  obtain ⟨k, hk⟩ := hw u hu
  refine ⟨k, fun i ↦ ?_⟩
  rw [ωSequence.extract_drop, ← Nat.add_assoc]
  exact hk (n + i)

/-- Every uniformly recurrent factor of `w` occurs in every factor of `w` of length at least its
recurrence bound. -/
theorem infix_of_length_ge_of_uniformlyRecurrent {w : ωSequence α} {u v : List α} {k : ℕ}
    (hk : ∀ i : ℕ, u <:+: w.extract i (i + k)) (hv : v ∈ factors w) (hlen : k ≤ v.length) :
    u <:+: v := by
  obtain ⟨i, hi⟩ := hv
  have h1 : u <:+: w.extract i (i + k) := hk i
  have h2 : w.extract i (i + k) <:+: v := by
    rw [← hi]
    have hlen' : (w.extract i (i + k)).length = k := by simp
    exact infix_extract_of_extract_eq le_rfl (by omega) (by simp [hlen'])
  exact h1.trans h2

/-- The recurrence distance `R_w(u)` (`main.tex:159-162`): the smallest `k` such that `u` occurs
in every factor of length `k` if `u` is uniformly recurrent in `w`, or the smallest `k` after
which `u` does not appear in `w` if `u` occurs only finitely often, and `0` otherwise. -/
noncomputable def recurrenceDist (w : ωSequence α) (u : List α) : ℕ := by
  classical
  exact if h1 : IsUniformlyRecurrentFactor w u then Nat.find h1
    else if h2 : ∃ k : ℕ, AbsentAfter w u k then Nat.find h2
    else 0

theorem recurrenceDist_spec_of_infFactors {w : ωSequence α} (hw : IsAlmostPeriodic w)
    {u : List α} (hu : u ∈ infFactors w) :
    ∀ i : ℕ, u <:+: w.extract i (i + recurrenceDist w u) := by
  classical
  have h1 : IsUniformlyRecurrentFactor w u := isAlmostPeriodic_iff_infFactors.mp hw u hu
  simpa [recurrenceDist, h1] using Nat.find_spec h1

theorem recurrenceDist_spec_of_notMem_infFactors {w : ωSequence α}
    {u : List α} (hu : u ∉ infFactors w) :
    AbsentAfter w u (recurrenceDist w u) := by
  classical
  have h2 : ∃ k : ℕ, AbsentAfter w u k := exists_absentAfter_iff_notMem_infFactors.mpr hu
  have h1 : ¬ IsUniformlyRecurrentFactor w u :=
    fun h ↦ hu (isUniformlyRecurrentFactor_imp_mem_infFactors h)
  simpa [recurrenceDist, h1, h2] using Nat.find_spec h2

theorem recurrenceDist_le_of_uniformlyRecurrent {w : ωSequence α} {u : List α} {k : ℕ}
    (hk : ∀ i : ℕ, u <:+: w.extract i (i + k)) : recurrenceDist w u ≤ k := by
  classical
  have h1 : IsUniformlyRecurrentFactor w u := ⟨k, hk⟩
  simpa [recurrenceDist, h1] using Nat.find_min' h1 hk

theorem recurrenceDist_le_of_absentAfter {w : ωSequence α} {u : List α} {k : ℕ}
    (hk : AbsentAfter w u k) : recurrenceDist w u ≤ k := by
  classical
  have h1 : ¬ IsUniformlyRecurrentFactor w u := not_isUniformlyRecurrentFactor_of_absentAfter hk
  have h2 : ∃ m : ℕ, AbsentAfter w u m := ⟨k, hk⟩
  simpa [recurrenceDist, h1, h2] using Nat.find_min' h2 hk

/-- A factor `v` occurs in `w.drop N` only if `v ∈ F_∞(w)`, once `N` exceeds the non-recurrent
cutoffs for all finitely many words of length `≤ L`. -/
theorem exists_cutoff_factors_infFactors [Finite α] (w : ωSequence α) (L : ℕ) :
    ∃ N : ℕ, ∀ v : List α, v.length ≤ L → v ∈ factors (w.drop N) → v ∈ infFactors w := by
  classical
  have hfin : {v : List α | v.length ≤ L}.Finite := by
    have : {v : List α | v.length ≤ L} =
        ⋃ m ∈ Finset.range (L + 1), {v : List α | v.length = m} := by
      ext v
      simp
    rw [this]
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun m _ ↦ ?_
    have htype : Finite {v : List α // v.length = m} := by
      refine Finite.of_equiv (Fin m → α)
        { toFun := fun g ↦ ⟨List.ofFn g, List.length_ofFn⟩
          invFun := fun l i ↦ l.1[i.1]'(by omega)
          left_inv := fun g ↦ funext fun i ↦ by simp
          right_inv := fun l ↦ Subtype.ext (List.ext_getElem (by simp [l.2]) fun i hi _ ↦ by simp) }
    exact Set.finite_coe_iff.mp htype
  let bad := hfin.toFinset.filter (fun v ↦ v ∉ infFactors w)
  refine ⟨bad.sup (recurrenceDist w), fun v hvL hvfac ↦ ?_⟩
  by_contra hnot
  have hvbad : v ∈ bad := by
    simp only [bad, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨hvL, hnot⟩
  have hle : recurrenceDist w v ≤ bad.sup (recurrenceDist w) := Finset.le_sup hvbad
  have habs := recurrenceDist_spec_of_notMem_infFactors hnot
  obtain ⟨i, hi⟩ := hvfac
  rw [ωSequence.extract_drop, ← Nat.add_assoc] at hi
  exact habs (bad.sup (recurrenceDist w) + i) (by omega) hi

/-- Any sliding-window annotation `i ↦ f (w.extract i (i + d))` of an almost-periodic word over a
finite alphabet is again almost periodic. -/
theorem isAlmostPeriodic_slidingWindow [Finite α] {Γ : Type v} {w : ωSequence α}
    (hw : IsAlmostPeriodic w) (d : ℕ) (f : List α → Γ) :
    IsAlmostPeriodic (ωSequence.mk (fun i ↦ f (w.extract i (i + d)))) := by
  classical
  let w' : ωSequence Γ := ωSequence.mk (fun i ↦ f (w.extract i (i + d)))
  let lift : List α → List Γ := fun u ↦
    List.ofFn (fun j : Fin (u.length - d) ↦ f ((u.drop j.1).take d))
  have hlift_extract : ∀ i m,
      lift (w.extract i (i + (m + d))) = w'.extract i (i + m) := by
    intro i m
    apply List.ext_getElem
    · simp [lift]
    · intro j hj _
      simp only [lift, ωSequence.length_extract, Nat.add_sub_cancel_left,
        Nat.add_sub_cancel, List.length_ofFn] at hj
      rw [show (w'.extract i (i + m))[j] = w' (i + j) from ωSequence.get_extract (by omega)]
      simp only [lift, List.getElem_ofFn, w', ωSequence.get_fun]
      congr 1
      rw [ωSequence.drop_extract (by omega), ωSequence.take_extract (by omega)]
  intro v
  let m := v.length
  have hfin_dom : {u : List α | u.length = m + d}.Finite := by
    have htype : Finite {u : List α // u.length = m + d} := by
      refine Finite.of_equiv (Fin (m + d) → α)
        { toFun := fun g ↦ ⟨List.ofFn g, List.length_ofFn⟩
          invFun := fun l i ↦ l.1[i.1]'(by omega)
          left_inv := fun g ↦ funext fun i ↦ by simp
          right_inv := fun l ↦ Subtype.ext (List.ext_getElem (by simp [l.2]) fun i hi _ ↦ by simp) }
    exact Set.finite_coe_iff.mp htype
  let U := hfin_dom.toFinset.filter (fun u ↦ lift u = v)
  by_cases hrec : ∃ u ∈ U, IsUniformlyRecurrentFactor w u
  · obtain ⟨u, huU, huRec⟩ := hrec
    obtain ⟨k, hk⟩ := huRec
    have hulen : u.length = m + d := by
      simpa [U] using (Finset.mem_filter.mp huU).1
    have hulift : lift u = v := (Finset.mem_filter.mp huU).2
    left
    refine ⟨k, fun i ↦ ?_⟩
    obtain ⟨j, hij, hjk, hj⟩ := exists_extract_of_infix_extract (Nat.le_add_right i k) (hk i)
    refine infix_extract_of_extract_eq hij (by omega) ?_
    have hj' : w.extract j (j + (m + d)) = u := by simpa [hulen] using hj
    have := hlift_extract j m
    rw [hj', hulift] at this
    exact this.symm
  · right
    push Not at hrec
    have habs : ∀ u ∈ U, ∃ k, AbsentAfter w u k := fun u hu ↦
      (hw u).resolve_left (hrec u hu)
    refine ⟨U.sup (recurrenceDist w), fun i hi hvi ↦ ?_⟩
    let u := w.extract i (i + (m + d))
    have huU : u ∈ U := by
      simp only [U, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      refine ⟨by simp [u], ?_⟩
      rw [hlift_extract i m]
      exact hvi
    have hnotinf : u ∉ infFactors w :=
      exists_absentAfter_iff_notMem_infFactors.mp (habs u huU)
    have hle : recurrenceDist w u ≤ U.sup (recurrenceDist w) := Finset.le_sup huU
    have hulen : u.length = m + d := by simp [u]
    exact recurrenceDist_spec_of_notMem_infFactors hnotinf i (le_trans hle hi)
      (by simp [u, hulen])

/-! ### Effective Constructibility and Effective Almost-Periodicity -/

/-- An infinite word `w` is effectively constructible if `n ↦ w n` is computable
(`main.tex:164`). -/
def EffectivelyConstructible [Primcodable α] (w : ωSequence α) : Prop :=
  Computable (fun n : ℕ ↦ w n)

theorem effectivelyConstructible_iff [Primcodable α] {w : ωSequence α} :
    EffectivelyConstructible w ↔ Computable (fun n : ℕ ↦ w n) :=
  Iff.rfl

/-- An infinite word `w` is effectively almost periodic if it is effectively constructible,
almost periodic, and its recurrence distance function `R_w : List α → ℕ` is computable
(`main.tex:165-167`). -/
def EffectivelyAlmostPeriodic [Primcodable α] (w : ωSequence α) : Prop :=
  EffectivelyConstructible w ∧ IsAlmostPeriodic w ∧ Computable (recurrenceDist w)

theorem effectivelyAlmostPeriodic_iff [Primcodable α] {w : ωSequence α} :
    EffectivelyAlmostPeriodic w ↔
      EffectivelyConstructible w ∧ IsAlmostPeriodic w ∧ Computable (recurrenceDist w) :=
  Iff.rfl

/-! ### Lemma `lem:fac:finite` (`main.tex:371-406`) -/

/-- Counterexample refuting the literal statement of Lemma `lem:fac:finite` (`main.tex:374`),
which wrote `L∗ * L ∩ F(w)` instead of `L∗ * L' ∩ F(w)`. On the periodic (hence almost-periodic)
word `false^ω` over `Bool`, taking `L = {[false]}` and `L' = {[true]}` yields a prefix-free
language `L∗ * L' = {false^n true}` with finite `L, L'`, yet `L∗ * L ∩ F(w) = {false^{n+1}}`
is infinite. -/
theorem lemma_fac_finite_literal_false :
    ∃ (w : ωSequence Bool) (L L' : Language Bool),
      IsAlmostPeriodic w ∧
      Set.Finite L ∧
      Set.Finite L' ∧
      IsPrefixFree (L∗ * L') ∧
      Set.Infinite (L∗ * L ⊓ factors w) := by
  let w : ωSequence Bool := ωSequence.const false
  let L : Language Bool := {[false]}
  let L' : Language Bool := {[true]}
  refine ⟨w, L, L', ?_, Set.finite_singleton _, Set.finite_singleton _, ?_, ?_⟩
  · apply isAlmostPeriodic_of_isUltimatelyPeriodic
    rw [isUltimatelyPeriodic_iff_shift]
    exact ⟨1, Nat.one_pos, 0, fun _ _ ↦ rfl⟩
  · intro x hx y hy hxy
    have hform : ∀ z ∈ L∗ * L', ∃ n : ℕ, z = List.replicate n false ++ [true] := by
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Language.mem_mul.mp hz
      obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp ha
      obtain rfl : b = [true] := hb
      refine ⟨S.length, ?_⟩
      congr 1
      clear ha hz
      induction S with
      | nil => rfl
      | cons s ss ih =>
        have hs : s = [false] := hS s List.mem_cons_self
        subst hs
        simp only [List.flatten_cons, List.singleton_append, List.length_cons, List.replicate_succ]
        rw [ih (fun t ht ↦ hS t (List.mem_cons_of_mem _ ht))]
    obtain ⟨m, rfl⟩ := hform x hx
    obtain ⟨n, rfl⟩ := hform y hy
    rcases Nat.lt_trichotomy m n with hlt | rfl | hgt
    · obtain ⟨t, ht⟩ := hxy
      have hget := congrArg (fun l ↦ l[m]?) ht
      simp [List.getElem?_append_left, hlt] at hget
    · rfl
    · have hlen := hxy.length_le
      simp at hlen
      omega
  · refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ List.replicate (n + 1) false)
      (fun m n h ↦ by simpa using congrArg List.length h) fun n ↦ ⟨?_, ?_⟩
    · refine Language.mem_mul.mpr ⟨List.replicate n false, ?_, [false], Set.mem_singleton _, ?_⟩
      · refine Language.mem_kstar.mpr ⟨List.replicate n [false], ?_, fun y hy ↦
          Set.mem_singleton_iff.mpr (List.mem_replicate.mp hy).2⟩
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [List.replicate_succ, List.replicate_succ, List.flatten_cons,
            List.singleton_append, ih]
      · rw [List.replicate_succ']
    · refine ⟨0, ?_⟩
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [ωSequence.length_extract, Nat.add_sub_cancel_left, List.length_replicate] at hi
      rw [ωSequence.get_extract (by omega), List.getElem_replicate]
      rfl

/-- Helper: if `L` is finite and `L∗ * {v} ⊓ F(w)` is infinite, then `L∗ * {v} ⊓ F_∞(w)`
contains arbitrarily long words. -/
private lemma infinite_kstar_mul_singleton_infFactors {L : Language α} (hL : Set.Finite L)
    {w : ωSequence α} {v : List α}
    (hinf : Set.Infinite (L∗ * ({v} : Language α) ⊓ factors w)) :
    ∀ M : ℕ, ∃ x ∈ L∗, M ≤ x.length ∧ x ++ v ∈ infFactors w := by
  classical
  let L₁ : Language α := L - 1
  have hL₁_fin : Set.Finite L₁ := hL.sdiff
  have hkstar_eq : L₁∗ = L∗ := by
    ext x
    simp only [Language.mem_kstar_iff_exists_nonempty, L₁, Language.mem_sub, Language.mem_one]
    constructor
    · rintro ⟨S, rfl, hS⟩
      exact ⟨S, rfl, fun y hy ↦ ⟨(hS y hy).1.1, (hS y hy).2⟩⟩
    · rintro ⟨S, rfl, hS⟩
      exact ⟨S, rfl, fun y hy ↦ ⟨⟨(hS y hy).1, (hS y hy).2⟩, (hS y hy).2⟩⟩
  have hfin_lt : ∀ B : ℕ, {x : List α | x ∈ L₁∗ ∧ x.length < B}.Finite := by
    intro B
    have hsub : {x : List α | x ∈ L₁∗ ∧ x.length < B} ⊆
        ⋃ n ∈ Finset.range B,
        (fun f : Fin n → hL₁_fin.toFinset ↦
          (List.ofFn (fun i ↦ (f i).1)).flatten) '' Set.univ := by
      rintro x ⟨hx, hxlen⟩
      obtain ⟨S, rfl, hS⟩ := Language.mem_kstar_iff_exists_nonempty.mp hx
      have hSlen : S.length ≤ S.flatten.length := by
        have haux : ∀ T : List (List α), (∀ y ∈ T, y ≠ []) → T.length ≤ T.flatten.length := by
          intro T
          induction T with
          | nil => intro _; simp
          | cons s ss ih =>
            intro hT
            have hspos : 1 ≤ s.length := List.length_pos_iff.mpr (hT s List.mem_cons_self)
            have hih := ih (fun y hy ↦ hT y (List.mem_cons_of_mem _ hy))
            simp only [List.length_cons, List.flatten_cons, List.length_append]
            omega
        exact haux S (fun y hy ↦ (hS y hy).2)
      have hSn : S.length ∈ Finset.range B := Finset.mem_range.mpr (lt_of_le_of_lt hSlen hxlen)
      refine Set.mem_biUnion hSn ⟨fun i ↦ ⟨S[i.1], hL₁_fin.mem_toFinset.mpr
        (hS S[i.1] (List.getElem_mem _)).1⟩, Set.mem_univ _, ?_⟩
      simp [List.ofFn_getElem]
    refine (Set.Finite.biUnion (Finset.finite_toSet _) fun n _ ↦ ?_).subset hsub
    have : Finite (Fin n → hL₁_fin.toFinset) := inferInstance
    exact Set.finite_univ.image _
  let k : ℕ := hL₁_fin.toFinset.sup List.length + 1
  intro M
  let S_M : Set (List α) := {x : List α | x ∈ L₁∗ ∧ M ≤ x.length ∧ x.length < M + k}
  have hSM_fin : S_M.Finite := (hfin_lt (M + k)).subset (fun x hx ↦ ⟨hx.1, hx.2.2⟩)
  by_contra hno
  push Not at hno
  have hnotinf : ∀ x ∈ S_M, x ++ v ∉ infFactors w := fun x hx ↦ hno x (hkstar_eq ▸ hx.1) hx.2.1
  let N : ℕ := hSM_fin.toFinset.sup (fun x ↦ recurrenceDist w (x ++ v))
  have hbound : (L∗ * ({v} : Language α) ⊓ factors w : Set (List α)) ⊆
      (fun x ↦ x ++ v) '' {x : List α | x ∈ L₁∗ ∧ x.length < N + M + k} := by
    rintro z ⟨hmul, hfac⟩
    obtain ⟨x, hx, b, hb, rfl⟩ := Language.mem_mul.mp hmul
    have hbv : b = v := hb
    subst b
    rw [← hkstar_eq] at hx
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    by_contra hbig
    push Not at hbig
    obtain ⟨S, hxS, hS⟩ := Language.mem_kstar_iff_exists_nonempty.mp hx
    have hMle : M ≤ S.flatten.length := by rw [← hxS]; omega
    have hex_suf : ∃ x₁ x₂ : List α,
        S.flatten = x₁ ++ x₂ ∧ x₂ ∈ L₁∗ ∧ M ≤ x₂.length ∧ x₂.length < M + k := by
      clear hbig hfac hx hxS hmul
      induction S with
      | nil =>
        simp only [List.flatten_nil, List.length_nil] at hMle
        refine ⟨[], [], rfl, Language.nil_mem_kstar L₁, by omega, ?_⟩
        simp only [List.length_nil, k]
        omega
      | cons s ss ih =>
        by_cases hss : M ≤ ss.flatten.length
        · obtain ⟨x₁, x₂, hsplit, hx₂, hM₂, hk₂⟩ :=
            ih (fun y hy ↦ hS y (List.mem_cons_of_mem _ hy)) hss
          exact ⟨s ++ x₁, x₂, by simp [hsplit, List.append_assoc], hx₂, hM₂, hk₂⟩
        · push Not at hss
          have hslen : s.length ≤ hL₁_fin.toFinset.sup List.length :=
            Finset.le_sup (f := List.length) (hL₁_fin.mem_toFinset.mpr (hS s List.mem_cons_self).1)
          refine ⟨[], (s :: ss).flatten, rfl, Language.join_mem_kstar fun y hy ↦ (hS y hy).1,
            hMle, ?_⟩
          simp only [List.flatten_cons, List.length_append, k]
          omega
    obtain ⟨x₁, x₂, hsplit, hx₂, hM₂, hk₂⟩ := hex_suf
    have hxeq : x = x₁ ++ x₂ := hxS.trans hsplit
    rw [hxeq] at hfac hbig
    have hx₂SM : x₂ ∈ S_M := ⟨hx₂, hM₂, hk₂⟩
    obtain ⟨i, hi⟩ := hfac
    have hx₂fac : w.extract (i + x₁.length) (i + x₁.length + (x₂ ++ v).length) = x₂ ++ v := by
      have := congrArg (fun l ↦ l.drop x₁.length) hi
      rw [List.append_assoc, List.drop_left, ωSequence.drop_extract (by simp)] at this
      have hlen : i + (x₁ ++ (x₂ ++ v)).length = i + x₁.length + (x₂ ++ v).length := by
        simp [Nat.add_assoc]
      rw [← hlen]
      exact this
    have hleN : recurrenceDist w (x₂ ++ v) ≤ N :=
      Finset.le_sup (f := fun x ↦ recurrenceDist w (x ++ v)) (hSM_fin.mem_toFinset.mpr hx₂SM)
    have hge : recurrenceDist w (x₂ ++ v) ≤ i + x₁.length := by
      have : x₁.length + x₂.length = (x₁ ++ x₂).length := (List.length_append).symm
      omega
    exact recurrenceDist_spec_of_notMem_infFactors (hnotinf x₂ hx₂SM)
      (i + x₁.length) hge hx₂fac
  exact hinf (((hfin_lt (N + M + k)).image _).subset hbound)

/-- Repaired **Lemma `lem:fac:finite`** (`main.tex:371-406`): if `w` is almost periodic and
`L, L'` are finite languages of finite words such that `L∗ * L'` is prefix-free, then
`(L∗ * L') ∩ F(w)` is finite. -/
theorem lemma_fac_finite {w : ωSequence α} (hw : IsAlmostPeriodic w)
    {L L' : Language α} (hL : Set.Finite L) (hL' : Set.Finite L')
    (hpf : IsPrefixFree (L∗ * L')) :
    Set.Finite (L∗ * L' ⊓ factors w) := by
  classical
  have hdecomp : (L∗ * L' ⊓ factors w : Set (List α)) =
      ⋃ v ∈ (L' : Set (List α)), (L∗ * ({v} : Language α) ⊓ factors w : Set (List α)) := by
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨hmul, hfac⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Language.mem_mul.mp hmul
      exact ⟨b, hb, Language.mem_mul.mpr ⟨a, ha, b, Set.mem_singleton _, rfl⟩, hfac⟩
    · rintro ⟨v, hv, hmul, hfac⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Language.mem_mul.mp hmul
      obtain rfl : b = v := hb
      exact ⟨Language.mem_mul.mpr ⟨a, ha, b, hv, rfl⟩, hfac⟩
  change Set.Finite (L∗ * L' ⊓ factors w : Set (List α))
  rw [hdecomp]
  refine Set.Finite.biUnion hL' fun v hvL' ↦ ?_
  have hpf_v : IsPrefixFree (L∗ * ({v} : Language α)) := by
    refine hpf.anti ?_
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Language.mem_mul.mp hz
    obtain rfl : b = v := hb
    exact Language.mem_mul.mpr ⟨a, ha, b, hvL', rfl⟩
  by_cases hv : v = []
  · subst hv
    have hnil : [] ∈ (L∗ * ({[]} : Language α) : Set (List α)) :=
      Language.mem_mul.mpr ⟨[], Language.nil_mem_kstar L, [], Set.mem_singleton _, rfl⟩
    have heq := hpf_v.eq_singleton_empty_of_empty_mem hnil
    refine (Set.finite_singleton []).subset ?_
    intro z hz
    exact heq ▸ hz.1
  by_contra hinf
  have hinf' : Set.Infinite (L∗ * ({v} : Language α) ⊓ factors w) := hinf
  have hlong := infinite_kstar_mul_singleton_infFactors hL hinf'
  let L₁ : Language α := L - 1
  have hL₁_fin : Set.Finite L₁ := hL.sdiff
  have hkstar_eq : L₁∗ = L∗ := by
    ext x
    simp only [Language.mem_kstar_iff_exists_nonempty, L₁, Language.mem_sub, Language.mem_one]
    constructor
    · rintro ⟨S, rfl, hS⟩
      exact ⟨S, rfl, fun y hy ↦ ⟨(hS y hy).1.1, (hS y hy).2⟩⟩
    · rintro ⟨S, rfl, hS⟩
      exact ⟨S, rfl, fun y hy ↦ ⟨⟨(hS y hy).1, (hS y hy).2⟩, (hS y hy).2⟩⟩
  let k : ℕ := max v.length (hL₁_fin.toFinset.sup List.length)
  have hk_pos : 0 < k := lt_of_lt_of_le (List.length_pos_iff.mpr hv) (le_max_left _ _)
  have hv_inf : v ∈ infFactors w := by
    obtain ⟨x, _, _, hxv⟩ := hlong 0
    exact infFactors_of_infix hxv ⟨x, [], by simp⟩
  let step : ∀ (x : List α), x ∈ L₁∗ → x ++ v ∈ infFactors w →
      {y : List α // y ∈ L₁∗ ∧ y ++ v ∈ infFactors w ∧ recurrenceDist w (x ++ v) ≤ y.length} :=
    fun x _ _ ↦
      let h := hlong (recurrenceDist w (x ++ v))
      ⟨Classical.choose h, hkstar_eq.symm ▸ (Classical.choose_spec h).1,
        (Classical.choose_spec h).2.2, (Classical.choose_spec h).2.1⟩
  let seq : ℕ → {x : List α // x ∈ L₁∗ ∧ x ++ v ∈ infFactors w} :=
    Nat.rec ⟨[], Language.nil_mem_kstar L₁, by simpa using hv_inf⟩
      fun _ cur ↦
        let nxt := step cur.1 cur.2.1 cur.2.2
        ⟨nxt.1, nxt.2.1, nxt.2.2.1⟩
  have hseq_len : ∀ i, recurrenceDist w ((seq i).1 ++ v) ≤ (seq (i + 1)).1.length :=
    fun i ↦ (step (seq i).1 (seq i).2.1 (seq i).2.2).2.2.2
  have hstep_infix : ∀ i, ∃ pre suf : List α,
      (seq (i + 1)).1 = pre ++ ((seq i).1 ++ v) ++ suf := by
    intro i
    have hfac : (seq (i + 1)).1 ∈ factors w :=
      factors_of_infix (infFactors_subset_factors w (seq (i + 1)).2.2) ⟨[], v, by simp⟩
    have hrec := recurrenceDist_spec_of_infFactors hw (seq i).2.2
    obtain ⟨pre, suf, hps⟩ := infix_of_length_ge_of_uniformlyRecurrent hrec hfac (hseq_len i)
    exact ⟨pre, suf, hps.symm⟩
  choose pre suf hpre_eq using hstep_infix
  let off : ℕ → ℕ := fun i ↦ (Finset.Ico i k).sum (fun t ↦ (pre t).length)
  have hoff_step : ∀ i < k, off i = off (i + 1) + (pre i).length := by
    intro i hi
    simp only [off]
    have hcons : Finset.Ico i k = insert i (Finset.Ico (i + 1) k) := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hcons, Finset.sum_insert (by simp), Nat.add_comm]
  have hembed : ∀ j ≤ k, ∀ i < j,
      ∃ a b : List α, a.length = off i - off j ∧
        (seq j).1 = a ++ ((seq i).1 ++ v) ++ b := by
    intro j hj
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · obtain ⟨a, b, halen, hab⟩ := ih (Nat.le_of_succ_le hj) i hlt
        refine ⟨pre j ++ a, b ++ v ++ suf j, ?_, ?_⟩
        · have h1 : off j = off (j + 1) + (pre j).length := hoff_step j (by omega)
          have h2 : off j ≤ off i := by
            simp only [off]
            exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (Nat.le_of_lt hlt))
          simp only [List.length_append, halen]
          omega
        · rw [hpre_eq j, hab]
          simp [List.append_assoc]
      · refine ⟨pre i, suf i, ?_, hpre_eq i⟩
        have h1 : off i = off (i + 1) + (pre i).length := hoff_step i (by omega)
        omega
  let p : ℕ := off 0
  have hbound_exists : ∀ i : Fin (k + 1),
      ∃ (x z : List α), (seq i.1).1 = x ++ z ∧ x ∈ L₁∗ ∧ z ∈ L₁∗ ∧
        off i.1 + x.length ≤ p ∧ p < off i.1 + x.length + k := by
    intro ⟨i, hi⟩
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨[], [], rfl, Language.nil_mem_kstar L₁, Language.nil_mem_kstar L₁, ?_, ?_⟩
      · simp [p]
      · simp [p, hk_pos]
    · have hipos : 0 < i := Nat.pos_of_ne_zero hi0
      obtain ⟨a, b, halen, hab⟩ := hembed i (Nat.lt_succ_iff.mp hi) 0 hipos
      have hp_ge : off i ≤ p := by
        simp only [p, off]
        exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (Nat.zero_le i))
      have hp_lt : p < off i + (seq i).1.length := by
        have hlen := congrArg List.length hab
        have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
        simp only [List.length_append, halen] at hlen
        omega
      obtain ⟨S, hSflat, hSmem⟩ := Language.mem_kstar_iff_exists_nonempty.mp (seq i).2.1
      have hsplit : ∀ (T : List (List α)) (target : ℕ),
          (∀ u ∈ T, u ∈ L₁ ∧ u ≠ []) →
          target < T.flatten.length →
          ∃ T₁ T₂ : List (List α), T = T₁ ++ T₂ ∧
            T₁.flatten.length ≤ target ∧ target < T₁.flatten.length + k := by
        intro T
        induction T with
        | nil => intro target _ h; simp at h
        | cons u ts ih =>
          intro target hT hlt
          by_cases hu : u.length ≤ target
          · obtain ⟨T₁, T₂, hTeq, hle, hgt⟩ := ih (target - u.length)
              (fun y hy ↦ hT y (List.mem_cons_of_mem _ hy))
              (by simp only [List.flatten_cons, List.length_append] at hlt; omega)
            refine ⟨u :: T₁, T₂, by simp [hTeq], ?_, ?_⟩
            · simp only [List.flatten_cons, List.length_append]; omega
            · simp only [List.flatten_cons, List.length_append]; omega
          · push Not at hu
            have hulen : u.length ≤ k := le_trans
              (Finset.le_sup (f := List.length)
                (hL₁_fin.mem_toFinset.mpr (hT u List.mem_cons_self).1))
              (le_max_right _ _)
            exact ⟨[], u :: ts, rfl, Nat.zero_le _, by omega⟩
      obtain ⟨S₁, S₂, hSeq, hle, hgt⟩ := hsplit S (p - off i) hSmem (by rw [← hSflat]; omega)
      refine ⟨S₁.flatten, S₂.flatten, ?_,
        Language.join_mem_kstar fun y hy ↦ (hSmem y (hSeq ▸ List.mem_append_left _ hy)).1,
        Language.join_mem_kstar fun y hy ↦ (hSmem y (hSeq ▸ List.mem_append_right _ hy)).1,
        ?_, ?_⟩
      · rw [hSflat, hSeq, List.flatten_append]
      · change off i + S₁.flatten.length ≤ p
        omega
      · change p < off i + S₁.flatten.length + k
        omega
  choose xs zs hxz hxmem hzmem hble hbgt using hbound_exists
  let g : Fin (k + 1) → Fin k := fun i ↦ ⟨p - (off i.1 + (xs i).length), by
    have := hble i; have := hbgt i; omega⟩
  obtain ⟨i, j, hij, hgeq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have hb_eq : off i.1 + (xs i).length = off j.1 + (xs j).length := by
    have hval := congrArg Fin.val hgeq
    have h1 := hble i; have h2 := hble j
    simp only [g] at hval
    omega
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hgeq.symm hb_eq.symm (by omega)
  obtain ⟨a, b, halen, hab⟩ := hembed j.1 (Nat.lt_succ_iff.mp j.2) i.1 hlt
  have hoff_le : off j.1 ≤ off i.1 := by
    simp only [off]
    exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (Nat.le_of_lt hlt))
  have hprefix_eq : xs j = a ++ xs i := by
    have h1 : xs j ++ zs j = (a ++ xs i) ++ (zs i ++ v ++ b) := by
      rw [← hxz j, hab, hxz i]
      simp [List.append_assoc]
    have hlen : (xs j).length = (a ++ xs i).length := by
      simp only [List.length_append, halen]
      omega
    exact (List.append_inj h1 hlen).1
  have hpref : xs j ++ zs i ++ v <+: (seq j).1 ++ v := by
    refine ⟨b ++ v, ?_⟩
    rw [hab, hxz i, hprefix_eq]
    simp [List.append_assoc]
  have hmem1 : xs j ++ zs i ++ v ∈ L∗ * ({v} : Language α) := by
    refine Language.mem_mul.mpr ⟨xs j ++ zs i, ?_, v, Set.mem_singleton _, rfl⟩
    rw [← hkstar_eq]
    obtain ⟨S₁, hS₁eq, hS₁⟩ := Language.mem_kstar.mp (hxmem j)
    obtain ⟨S₂, hS₂eq, hS₂⟩ := Language.mem_kstar.mp (hzmem i)
    refine Language.mem_kstar.mpr ⟨S₁ ++ S₂, by rw [List.flatten_append, ← hS₁eq, ← hS₂eq],
      fun y hy ↦ ?_⟩
    rcases List.mem_append.mp hy with h | h
    · exact hS₁ y h
    · exact hS₂ y h
  have hmem2 : (seq j).1 ++ v ∈ L∗ * ({v} : Language α) :=
    Language.mem_mul.mpr ⟨(seq j).1, hkstar_eq ▸ (seq j).2.1, v, Set.mem_singleton _, rfl⟩
  have heq := hpf_v _ hmem1 _ hmem2 hpref
  have hlen_eq := congrArg List.length heq
  have hlen_ab := congrArg List.length hab
  have hlen_xz := congrArg List.length (hxz i)
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  simp only [List.length_append, hprefix_eq] at hlen_eq
  simp only [List.length_append] at hlen_ab hlen_xz
  omega

/-! ### Finite 3-Clique Ramsey Lemma -/

/-- Monochromatic triangle (finite 3-clique Ramsey theorem) for any finite color type `C`:
there exists `M : ℕ` such that every coloring of pairs `a < b < M` by `C` has a monochromatic
triple `a < b < c < M`. -/
theorem exists_ramsey_triangle (C : Type*) [Finite C] :
    ∃ M : ℕ, ∀ (col : ℕ → ℕ → C),
      ∃ a b c : ℕ, a < b ∧ b < c ∧ c < M ∧ col a b = col b c ∧ col a b = col a c := by
  classical
  have : Fintype C := Fintype.ofFinite C
  suffices h : ∀ (n : ℕ), ∃ M : ℕ, ∀ (S : Finset C), S.card = n →
      ∀ (col : ℕ → ℕ → C), (∀ i j, i < j → j < M → col i j ∈ S) →
        ∃ a b c : ℕ, a < b ∧ b < c ∧ c < M ∧ col a b = col b c ∧ col a b = col a c by
    obtain ⟨M, hM⟩ := h (Fintype.card C)
    exact ⟨M, fun col ↦ hM Finset.univ rfl col (fun _ _ _ _ ↦ Finset.mem_univ _)⟩
  intro n
  induction n with
  | zero =>
    refine ⟨2, fun S hS col hcol ↦ ?_⟩
    have h01 : col 0 1 ∈ S := hcol 0 1 (by omega) (by omega)
    rw [Finset.card_eq_zero.mp hS] at h01
    exact absurd h01 (Finset.notMem_empty _)
  | succ n ih =>
    obtain ⟨M', hM'⟩ := ih
    refine ⟨1 + (n + 1) * M', fun S hS col hcol ↦ ?_⟩
    let dom : Finset ℕ := Finset.Ico 1 (1 + (n + 1) * M')
    have hmaps : ∀ x ∈ dom, col 0 x ∈ S := fun x hx ↦
      hcol 0 x (Finset.mem_Ico.mp hx).1 (Finset.mem_Ico.mp hx).2
    have hsum : S.sum (fun c ↦ (dom.filter (fun x ↦ col 0 x = c)).card) = dom.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦ ⟨col 0 x, hmaps x hx, hx, rfl⟩⟩
      · intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    have hcard_dom : dom.card = (n + 1) * M' := by simp [dom]
    have hex_col : ∃ c ∈ S, M' ≤ (dom.filter (fun x ↦ col 0 x = c)).card := by
      by_contra hall
      push Not at hall
      have hlt : S.sum (fun c ↦ (dom.filter (fun x ↦ col 0 x = c)).card) <
          S.sum (fun _ ↦ M') :=
        Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) hall
      rw [Finset.sum_const_nat (fun _ _ ↦ rfl), hS] at hlt
      omega
    obtain ⟨c, hcS, hcard_c⟩ := hex_col
    let T := dom.filter (fun x ↦ col 0 x = c)
    let emb : Fin T.card ↪o ℕ := T.orderEmbOfFin rfl
    have hemb_mem : ∀ i (hi : i < M'), emb ⟨i, lt_of_lt_of_le hi hcard_c⟩ ∈ T :=
      fun i hi ↦ Finset.orderEmbOfFin_mem T rfl ⟨i, lt_of_lt_of_le hi hcard_c⟩
    have hemb_strict : ∀ i j (hi : i < M') (hj : j < M'), i < j →
        emb ⟨i, lt_of_lt_of_le hi hcard_c⟩ < emb ⟨j, lt_of_lt_of_le hj hcard_c⟩ :=
      fun i j hi hj hij ↦ emb.strictMono (by exact hij)
    by_cases hhit : ∃ i j : ℕ, ∃ hi : i < M', ∃ hj : j < M', i < j ∧
        col (emb ⟨i, lt_of_lt_of_le hi hcard_c⟩) (emb ⟨j, lt_of_lt_of_le hj hcard_c⟩) = c
    · obtain ⟨i, j, hi, hj, hij, hcij⟩ := hhit
      let b := emb ⟨i, lt_of_lt_of_le hi hcard_c⟩
      let d := emb ⟨j, lt_of_lt_of_le hj hcard_c⟩
      have hbT := Finset.mem_filter.mp (hemb_mem i hi)
      have hdT := Finset.mem_filter.mp (hemb_mem j hj)
      refine ⟨0, b, d, (Finset.mem_Ico.mp hbT.1).1, hemb_strict i j hi hj hij,
        (Finset.mem_Ico.mp hdT.1).2, ?_, ?_⟩
      · rw [hbT.2, hcij]
      · rw [hbT.2, hdT.2]
    · push Not at hhit
      let col' : ℕ → ℕ → C := fun i j ↦
        if hi : i < M' then
          if hj : j < M' then
            col (emb ⟨i, lt_of_lt_of_le hi hcard_c⟩) (emb ⟨j, lt_of_lt_of_le hj hcard_c⟩)
          else c
        else c
      have hcol' : ∀ i j, i < j → j < M' → col' i j ∈ S.erase c := by
        intro i j hij hj
        have hi : i < M' := lt_trans hij hj
        simp only [col', hi, hj, ↓reduceDIte, Finset.mem_erase]
        refine ⟨hhit i j hi hj hij, ?_⟩
        have hbT := (Finset.mem_filter.mp (hemb_mem i hi)).1
        have hdT := (Finset.mem_filter.mp (hemb_mem j hj)).1
        exact hcol _ _ (hemb_strict i j hi hj hij) (Finset.mem_Ico.mp hdT).2
      obtain ⟨i, j, r, hij, hjr, hrM, h1, h2⟩ :=
        hM' (S.erase c) (by rw [Finset.card_erase_of_mem hcS, hS]; omega) col' hcol'
      have hiM : i < M' := lt_trans hij (lt_trans hjr hrM)
      have hjM : j < M' := lt_trans hjr hrM
      refine ⟨emb ⟨i, lt_of_lt_of_le hiM hcard_c⟩,
        emb ⟨j, lt_of_lt_of_le hjM hcard_c⟩,
        emb ⟨r, lt_of_lt_of_le hrM hcard_c⟩,
        hemb_strict i j hiM hjM hij,
        hemb_strict j r hjM hrM hjr,
        (Finset.mem_Ico.mp (Finset.mem_filter.mp (hemb_mem r hrM)).1).2, ?_, ?_⟩
      · simpa [col', hiM, hjM, hrM] using h1
      · simpa [col', hiM, hjM, hrM] using h2

end Papers.arxiv_2607_08181
