module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyam Tyagi, "Removing $m$ from $m$-pile
   Divisor Nim", arXiv:2610.06925 (v1), https://arxiv.org/abs/2610.06925. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06925.Values
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Multiset
public import TauCeti.NumberTheory.LcmUpto

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Bounding Eventual Periods in $m$-Pile Divisor Nim

This module formalizes Section 3.1--3.2 and the periodicity comparison of Section 1.2, sharpening
Morisawa's eventual-period bound for `n ↦ g(A, n)` using the smallest fixed heap.

## Main declarations

- `Papers.«arxiv-2610.06925».IsEventualPeriod`,
  `Papers.«arxiv-2610.06925».leastEventualPeriod`: eventual periodicity of sequences and the
  least eventual period `ω_A` (`\label{sec:intro}`), with `leastEventualPeriod_dvd`.
- `Papers.«arxiv-2610.06925».attachedGrundySeq_descendant_le_sgCeiling`: descendant SG bound
  `\label{eq:descendantvalues}` for `n ↦ g(Q, n)`.
- `Papers.«arxiv-2610.06925».morisawaLegalityLcm`, `Papers.«arxiv-2610.06925».legalityShift`,
  `Papers.«arxiv-2610.06925».nonemptyDirectSuccs`,
  `Papers.«arxiv-2610.06925».comparisonSpacing`: Morisawa's `M_A`, present legality shift
  `J_A = gcd(M_A, lcmUpto (minHeap A))`, direct nonempty successors, and comparison spacing `W`
  (`\label{eq:legality}`, `\label{lem:legality}`).
- `Papers.«arxiv-2610.06925».exists_eventualPeriod_bound`,
  `Papers.«arxiv-2610.06925».leastEventualPeriod_le_fine`,
  `Papers.«arxiv-2610.06925».leastEventualPeriod_le_separated`: Theorem `thm:period`
  (`\label{thm:period,eq:periodfine,eq:periodseparated}`).
- `Papers.«arxiv-2610.06925».morisawaSmallerBoards`,
  `Papers.«arxiv-2610.06925».morisawaPeriodSpacing`,
  `Papers.«arxiv-2610.06925».comparisonSpacing_dvd_morisawa`,
  `Papers.«arxiv-2610.06925».leastEventualPeriod_le_morisawa`: Morisawa's comparison spacing `ω'`
  and counting bound (`\label{eq:oldperiodbound}`, `\label{tab:periods}`).

## Source correspondence

- `Removing_m_from_m_Pile_Divisor_Nim.tex` (`arXiv:2610.06925v1`):
  - `\label{sec:intro}`, `\label{eq:oldperiodbound}`: `IsEventualPeriod`, `leastEventualPeriod`,
    `morisawaLegalityLcm`, `morisawaSmallerBoards`, `morisawaPeriodSpacing`,
    `leastEventualPeriod_le_morisawa`.
  - `\label{eq:periodrec}`, `\label{eq:legality}`, `\label{lem:legality}`: `legalityShift`,
    `legality_preserved_add_legalityShift`, `adj_attachHeap_iff`.
  - `\label{thm:period}`, `\label{eq:periodfine}`, `\label{eq:periodseparated}`:
    `comparisonSpacing`, `exists_eventualPeriod_bound`, `leastEventualPeriod_le_fine`,
    `leastEventualPeriod_le_separated`.
  - `\label{tab:periods}`, `\label{eq:descendantvalues}`: `comparisonSpacing_dvd_morisawa`,
    `comparisonSpacing_bound_le_morisawa`, `attachedGrundySeq_descendant_le_sgCeiling`.
-/

public section

namespace Papers.arxiv_2610_06925

open Finset

private lemma add_singleton_erase (B : Multiset ℕ) (h : ℕ) : (B + {h}).erase h = B := by
  rw [add_comm]
  exact Multiset.erase_cons_head h B

private lemma mex_eq_of_le_iff {s₁ s₂ : Set ℕ} {hs₁ : s₁.Finite} {hs₂ : s₂.Finite}
    {C : ℕ} (h1 : Nat.mex s₁ hs₁ ≤ C) (h2 : Nat.mex s₂ hs₂ ≤ C)
    (hiff : ∀ x ≤ C, x ∈ s₁ ↔ x ∈ s₂) : Nat.mex s₁ hs₁ = Nat.mex s₂ hs₂ := by
  refine le_antisymm ?_ ?_
  · refine Nat.mex_le_of_notMem ?_
    intro hmem
    exact Nat.mex_notMem s₂ hs₂ ((hiff _ h2).mp hmem)
  · refine Nat.mex_le_of_notMem ?_
    intro hmem
    exact Nat.mex_notMem s₁ hs₁ ((hiff _ h1).mpr hmem)

private lemma mem_le_sum {P : Multiset ℕ} {h : ℕ} (hh : h ∈ P) : h ≤ P.sum := by
  obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem hh
  simp

private lemma gcd_pos_of_valid {A : Multiset ℕ} (hA : IsValidBoard A) (hne : A ≠ 0) :
    0 < A.gcd := by
  rw [Nat.pos_iff_ne_zero, ne_eq, Multiset.gcd_eq_zero_iff]
  push Not
  obtain ⟨h, hh⟩ := Multiset.exists_mem_of_ne_zero hne
  exact ⟨h, hh, ((isValidBoard_iff.mp hA) h hh).ne'⟩

private lemma gcd_le_minHeap {A : Multiset ℕ} (hA : IsValidBoard A) (hne : A ≠ 0) :
    A.gcd ≤ minHeap A :=
  Nat.le_of_dvd (minHeap_pos hA hne) (Multiset.gcd_dvd (minHeap_mem hne))

private lemma fixedStep_card_le {A Q : Multiset ℕ} {d : ℕ} (hstep : FixedStep A d Q) :
    Q.card ≤ A.card := by
  rw [fixedStep_iff] at hstep
  rcases hstep with ⟨h, B, rfl, _, _, _, _, rfl⟩
  simp only [Multiset.card_add, Multiset.card_singleton]
  split_ifs <;> simp

/-! ### 1. Eventual periodicity and least eventual period -/

/-- A sequence `f : ℕ → ℕ` has eventual period `ω` (`0 < ω`) when `f (n₀ + t) = f (n₀ + ω + t)`
for some `n₀` and all `t : ℕ`. -/
def IsEventualPeriod (f : ℕ → ℕ) (ω : ℕ) : Prop :=
  0 < ω ∧ ∃ n₀ : ℕ, ∀ t : ℕ, f (n₀ + t) = f (n₀ + ω + t)

/-- Definitional unfolding of `IsEventualPeriod`. -/
lemma isEventualPeriod_def (f : ℕ → ℕ) (ω : ℕ) :
    IsEventualPeriod f ω = (0 < ω ∧ ∃ n₀ : ℕ, ∀ t : ℕ, f (n₀ + t) = f (n₀ + ω + t)) := (rfl)

/-- Characterization of `IsEventualPeriod`. -/
lemma isEventualPeriod_iff {f : ℕ → ℕ} {ω : ℕ} :
    IsEventualPeriod f ω ↔ 0 < ω ∧ ∃ n₀ : ℕ, ∀ t : ℕ, f (n₀ + t) = f (n₀ + ω + t) := (Iff.rfl)

/-- Shifting by `k * ω` preserves tail values of an `ω`-eventually-periodic sequence. -/
theorem IsEventualPeriod.add_mul {f : ℕ → ℕ} {ω : ℕ} (h : IsEventualPeriod f ω) :
    ∃ n₀ : ℕ, ∀ k t : ℕ, f (n₀ + t + k * ω) = f (n₀ + t) := by
  rcases h with ⟨_, n₀, htail⟩
  refine ⟨n₀, fun k t ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    calc f (n₀ + t + (k + 1) * ω)
        = f (n₀ + ω + (t + k * ω)) := by ring_nf
      _ = f (n₀ + (t + k * ω)) := (htail (t + k * ω)).symm
      _ = f (n₀ + t + k * ω) := by ring_nf
      _ = f (n₀ + t) := ih

/-- Any positive multiple of an eventual period is also an eventual period. -/
theorem IsEventualPeriod.of_dvd {f : ℕ → ℕ} {ω m : ℕ} (h : IsEventualPeriod f ω)
    (hm : 0 < m) (hdvd : ω ∣ m) : IsEventualPeriod f m := by
  rcases hdvd with ⟨k, rfl⟩
  obtain ⟨n₀, hmul⟩ := h.add_mul
  refine ⟨hm, n₀, fun t ↦ ?_⟩
  have h1 := hmul k t
  simpa [add_assoc, add_comm, add_left_comm, mul_comm] using h1.symm

/-- The SG sequence `n ↦ g(A, n)` associated to a fixed board `A`. -/
noncomputable def attachedGrundySeq (A : Multiset ℕ) (n : ℕ) : ℕ :=
  grundy (attachHeap A n)

/-- Definitional unfolding of `attachedGrundySeq`. -/
lemma attachedGrundySeq_def (A : Multiset ℕ) (n : ℕ) :
    attachedGrundySeq A n = grundy (attachHeap A n) := (rfl)

/-- The least eventual period `ω_A` of `n ↦ g(A, n)` (`0` if none exists). -/
noncomputable def leastEventualPeriod (A : Multiset ℕ) : ℕ :=
  sInf {ω : ℕ | IsEventualPeriod (attachedGrundySeq A) ω}

/-- Definitional unfolding of `leastEventualPeriod`. -/
lemma leastEventualPeriod_def (A : Multiset ℕ) :
    leastEventualPeriod A = sInf {ω : ℕ | IsEventualPeriod (attachedGrundySeq A) ω} := (rfl)

/-- Whenever `attachedGrundySeq A` has at least one eventual period, `leastEventualPeriod A` is an
eventual period and divides every eventual period of `attachedGrundySeq A`. -/
theorem leastEventualPeriod_spec {A : Multiset ℕ}
    (hex : ∃ ω : ℕ, IsEventualPeriod (attachedGrundySeq A) ω) :
    IsEventualPeriod (attachedGrundySeq A) (leastEventualPeriod A) ∧
      ∀ p : ℕ, IsEventualPeriod (attachedGrundySeq A) p → leastEventualPeriod A ∣ p := by
  have hne : {ω : ℕ | IsEventualPeriod (attachedGrundySeq A) ω}.Nonempty := hex
  have hmem : IsEventualPeriod (attachedGrundySeq A) (leastEventualPeriod A) :=
    Nat.sInf_mem hne
  refine ⟨hmem, fun p hp ↦ ?_⟩
  set ω := leastEventualPeriod A
  have hωpos : 0 < ω := hmem.1
  by_contra hndvd
  have hrpos : 0 < p % ω := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hndvd)
  have hrlt : p % ω < ω := Nat.mod_lt p hωpos
  obtain ⟨n₁, hmulω⟩ := hmem.add_mul
  rcases hp with ⟨_, n₂, htailp⟩
  let N := max n₁ n₂
  have hN1 : n₁ ≤ N := le_max_left n₁ n₂
  have hN2 : n₂ ≤ N := le_max_right n₁ n₂
  have hp_eq : ω * (p / ω) + p % ω = p := Nat.div_add_mod p ω
  have hper_r : IsEventualPeriod (attachedGrundySeq A) (p % ω) := by
    refine ⟨hrpos, N, fun t ↦ ?_⟩
    calc attachedGrundySeq A (N + t)
        = attachedGrundySeq A (n₂ + ((N - n₂) + t)) := by congr 1; omega
      _ = attachedGrundySeq A (n₂ + p + ((N - n₂) + t)) := htailp ((N - n₂) + t)
      _ = attachedGrundySeq A (n₁ + ((N - n₁) + p % ω + t) + (p / ω) * ω) := by
          let q := (p / ω) * ω
          have hq_eq : q + p % ω = p := by dsimp [q]; rw [mul_comm]; exact hp_eq
          congr 1
          omega
      _ = attachedGrundySeq A (n₁ + ((N - n₁) + p % ω + t)) :=
          hmulω (p / ω) ((N - n₁) + p % ω + t)
      _ = attachedGrundySeq A (N + (p % ω) + t) := by congr 1; omega
  have hle : ω ≤ p % ω := Nat.sInf_le hper_r
  omega

/-- If `attachedGrundySeq A` has eventual period `p`, then `leastEventualPeriod A ∣ p`. -/
theorem leastEventualPeriod_dvd {A : Multiset ℕ} {p : ℕ}
    (hp : IsEventualPeriod (attachedGrundySeq A) p) : leastEventualPeriod A ∣ p :=
  (leastEventualPeriod_spec ⟨p, hp⟩).2 p hp

/-- SG bound for attached sequences: for `n ≥ 1` and valid nonempty `A`,
`attachedGrundySeq A n ≤ sgCeiling (minHeap A)`. -/
theorem attachedGrundySeq_le_sgCeiling {A : Multiset ℕ} (hA : IsValidBoard A) (hne : A ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) : attachedGrundySeq A n ≤ sgCeiling (minHeap A) := by
  have hne0 : n ≠ 0 := by omega
  rw [attachedGrundySeq_def, attachHeap_of_ne_zero A hne0]
  have hvalid : IsValidBoard (A + {n}) :=
    isValidBoard_add.mpr ⟨hA, isValidBoard_singleton.mpr hn⟩
  have hmin : minHeap (A + {n}) ≤ minHeap A := by
    rw [minHeap_add hne (Multiset.singleton_ne_zero n)]
    exact min_le_left _ _
  exact (grundy_le_sgCeiling hvalid (by simp)).trans (sgCeiling_mono hmin)

/-- **Uniform descendant SG bound** (`\label{eq:descendantvalues}`): for every valid nonempty
fixed board `Q` with `maxHeap Q ≤ hmax` (such as a fixed descendant of `A` with `hmax = maxHeap A`)
and every `n : ℕ`, `g(Q, n) ≤ C(hmax)`. -/
theorem attachedGrundySeq_descendant_le_sgCeiling {Q : Multiset ℕ} {hmax : ℕ}
    (hQ : IsValidBoard Q) (hQne : Q ≠ 0) (hQmax : maxHeap Q ≤ hmax) (n : ℕ) :
    attachedGrundySeq Q n ≤ sgCeiling hmax := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [attachedGrundySeq_def, attachHeap_zero]
    have hmin_le : minHeap Q ≤ hmax := (minHeap_le_maxHeap Q).trans hQmax
    exact (grundy_le_sgCeiling hQ hQne).trans (sgCeiling_mono hmin_le)
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    exact (attachedGrundySeq_le_sgCeiling hQ hQne hn1).trans
      (sgCeiling_mono ((minHeap_le_maxHeap Q).trans hQmax))

/-! ### 2. Legality shift `J_A`, direct successors, and recurrence -/

/-- Morisawa's legality LCM `M_A = lcm_{h ∈ A} gcd(A.erase h)` (`\label{sec:intro}`). -/
def morisawaLegalityLcm (A : Multiset ℕ) : ℕ :=
  A.toFinset.lcm fun h ↦ (A.erase h).gcd

/-- Definitional unfolding of `morisawaLegalityLcm`. -/
lemma morisawaLegalityLcm_def (A : Multiset ℕ) :
    morisawaLegalityLcm A = A.toFinset.lcm fun h ↦ (A.erase h).gcd := (rfl)

/-- For valid boards with `2 ≤ A.card`, `0 < M_A`. -/
theorem morisawaLegalityLcm_pos {A : Multiset ℕ} (hA : IsValidBoard A) (hcard : 2 ≤ A.card) :
    0 < morisawaLegalityLcm A := by
  rw [morisawaLegalityLcm_def, Nat.pos_iff_ne_zero]
  refine Finset.lcm_ne_zero_iff.mpr fun h hh ↦ ?_
  have hhA : h ∈ A := Multiset.mem_toFinset.mp hh
  have her_card : (A.erase h).card = A.card - 1 := Multiset.card_erase_of_mem hhA
  have her_ne : A.erase h ≠ 0 := by
    rw [ne_eq, ← Multiset.card_eq_zero, her_card]
    omega
  obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero her_ne
  rw [Multiset.gcd_ne_zero_iff]
  exact ⟨y, hy, ((isValidBoard_iff.mp hA) y (Multiset.mem_of_mem_erase hy)).ne'⟩

/-- For `2 ≤ A.card`, `A.gcd ∣ M_A`. -/
theorem gcd_dvd_morisawaLegalityLcm {A : Multiset ℕ} (hcard : 2 ≤ A.card) :
    A.gcd ∣ morisawaLegalityLcm A := by
  have hne : A ≠ 0 := by
    rw [ne_eq, ← Multiset.card_eq_zero]
    omega
  obtain ⟨h, hh⟩ := Multiset.exists_mem_of_ne_zero hne
  have hsub : A.erase h ⊆ A := Multiset.erase_subset h A
  exact (Multiset.gcd_mono hsub).trans
    (Finset.dvd_lcm (f := fun x ↦ (A.erase x).gcd) (Multiset.mem_toFinset.mpr hh))

/-- The present legality shift `J_A` (`\label{eq:legality}`):
`gcd(M_A, lcmUpto (minHeap A))` when `2 ≤ A.card`, and `lcmUpto (minHeap A)` otherwise. -/
def legalityShift (A : Multiset ℕ) : ℕ :=
  if 2 ≤ A.card then Nat.gcd (morisawaLegalityLcm A) (Nat.lcmUpto (minHeap A))
  else Nat.lcmUpto (minHeap A)

/-- Definitional unfolding of `legalityShift`. -/
lemma legalityShift_def (A : Multiset ℕ) :
    legalityShift A =
      if 2 ≤ A.card then Nat.gcd (morisawaLegalityLcm A) (Nat.lcmUpto (minHeap A))
      else Nat.lcmUpto (minHeap A) := (rfl)

/-- `0 < J_A` always holds. -/
theorem legalityShift_pos (A : Multiset ℕ) : 0 < legalityShift A := by
  rw [legalityShift_def]
  split_ifs
  · exact Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos _)
  · exact Nat.lcmUpto_pos _

/-- `J_A ∣ lcmUpto (minHeap A)` always holds. -/
theorem legalityShift_dvd_lcmUpto (A : Multiset ℕ) :
    legalityShift A ∣ Nat.lcmUpto (minHeap A) := by
  rw [legalityShift_def]
  split_ifs
  · exact Nat.gcd_dvd_right _ _
  · exact dvd_rfl

/-- `J_A ≤ lcmUpto (minHeap A)` always holds. -/
theorem legalityShift_le_lcmUpto (A : Multiset ℕ) :
    legalityShift A ≤ Nat.lcmUpto (minHeap A) :=
  Nat.le_of_dvd (Nat.lcmUpto_pos _) (legalityShift_dvd_lcmUpto A)

/-- For `2 ≤ A.card`, `J_A ∣ M_A`. -/
theorem legalityShift_dvd_morisawaLegalityLcm {A : Multiset ℕ} (hcard : 2 ≤ A.card) :
    legalityShift A ∣ morisawaLegalityLcm A := by
  rw [legalityShift_def]
  simp only [hcard, ↓reduceIte]
  exact Nat.gcd_dvd_left _ _

/-- Every legal fixed-heap removal amount `d` in a step `FixedStep A d Q` divides `J_A`. -/
theorem dvd_legalityShift_of_fixedStep {A Q : Multiset ℕ} {d : ℕ} (hA : IsValidBoard A)
    (hstep : FixedStep A d Q) : d ∣ legalityShift A := by
  rw [fixedStep_iff] at hstep
  rcases hstep with ⟨h, B, rfl, hh, hd1, hdh, hdvd, _⟩
  have hAne : B + {h} ≠ 0 := by simp
  have hd_le_min : d ≤ minHeap (B + {h}) := by
    have hm := minHeap_mem hAne
    rcases Multiset.mem_add.mp hm with hmB | hmh
    · have hm0 : 0 < minHeap (B + {h}) := (isValidBoard_iff.mp hA) _ hm
      exact Nat.le_of_dvd hm0 (hdvd _ hmB)
    · rw [Multiset.mem_singleton.mp hmh]
      exact hdh
  have hd_lcm : d ∣ Nat.lcmUpto (minHeap (B + {h})) := Nat.dvd_lcmUpto hd1 hd_le_min
  rw [legalityShift_def]
  split_ifs with hcard
  · refine Nat.dvd_gcd ?_ hd_lcm
    have hh_mem : h ∈ (B + {h}).toFinset :=
      Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self h)))
    have hd_er : d ∣ ((B + {h}).erase h).gcd := by
      rw [add_singleton_erase]
      exact Multiset.dvd_gcd.mpr hdvd
    exact hd_er.trans (Finset.dvd_lcm (f := fun x ↦ ((B + {h}).erase x).gcd) hh_mem)
  · exact hd_lcm

/-- **Repeating legal moves** (`\label{lem:legality}`): for valid nonempty `A` and `n ≥ minHeap A`,
increasing `n` by `J_A` preserves divisibility of `n` by every legal fixed-heap removal `d` as
well as legality of every varying-heap removal `d` (`1 ≤ d ≤ n` dividing every fixed heap). -/
theorem legality_preserved_add_legalityShift {A : Multiset ℕ} (hA : IsValidBoard A)
    (hAne : A ≠ 0) :
    (∀ ⦃Q : Multiset ℕ⦄ ⦃d : ℕ⦄,
      FixedStep A d Q → ∀ n : ℕ, (d ∣ n ↔ d ∣ n + legalityShift A)) ∧
    (∀ ⦃d : ℕ⦄, d ∣ A.gcd → ∀ n : ℕ, minHeap A ≤ n → d ≤ n) ∧
    (∀ n : ℕ, minHeap A ≤ n → ∀ d : ℕ,
      (1 ≤ d ∧ d ≤ n ∧ ∀ y ∈ A, d ∣ y) ↔
        (1 ≤ d ∧ d ≤ n + legalityShift A ∧ ∀ y ∈ A, d ∣ y)) := by
  have hfit : ∀ ⦃d : ℕ⦄, d ∣ A.gcd → ∀ n : ℕ, minHeap A ≤ n → d ≤ n := fun _ hd _ hn ↦
    (Nat.le_of_dvd (gcd_pos_of_valid hA hAne) hd).trans ((gcd_le_minHeap hA hAne).trans hn)
  refine ⟨fun _ _ hstep n ↦ (Nat.dvd_add_left (dvd_legalityShift_of_fixedStep hA hstep)).symm,
    hfit, fun n hn d ↦ ⟨fun ⟨hd1, hdn, hdA⟩ ↦ ⟨hd1, Nat.le_add_right_of_le hdn, hdA⟩,
      fun ⟨hd1, _, hdA⟩ ↦ ⟨hd1, hfit (Multiset.dvd_gcd.mpr hdA) n hn, hdA⟩⟩⟩

/-- Finset of nonempty direct fixed-heap successors `Q ≠ 0` of `A` in `divisorNimDigraph`. -/
noncomputable def nonemptyDirectSuccs (A : Multiset ℕ) : Finset (Multiset ℕ) :=
  (divisorNim_isOutLocallyFinite A).toFinset.filter (· ≠ 0)

/-- Characterization of `Q ∈ nonemptyDirectSuccs A`. -/
theorem mem_nonemptyDirectSuccs_iff {A Q : Multiset ℕ} :
    Q ∈ nonemptyDirectSuccs A ↔ divisorNimDigraph.Adj A Q ∧ Q ≠ 0 := by
  simp [nonemptyDirectSuccs, Set.Finite.mem_toFinset, Digraph.mem_outNeighborSet_iff]

/-- Recurrence characterization of legal moves from `attachHeap A m` when `A` is valid, nonempty,
and `A.gcd ≤ m`, `1 ≤ m` (`\label{eq:periodrec}`). -/
theorem adj_attachHeap_iff {A : Multiset ℕ} (hA : IsValidBoard A) (hAne : A ≠ 0)
    {m : ℕ} (hm1 : 1 ≤ m) (hmgcd : A.gcd ≤ m) {R : Multiset ℕ} :
    divisorNimDigraph.Adj (attachHeap A m) R ↔
      (∃ d : ℕ, 1 ≤ d ∧ d ∣ A.gcd ∧ R = attachHeap A (m - d)) ∨
        (∃ (d : ℕ) (Q : Multiset ℕ), FixedStep A d Q ∧ d ∣ m ∧ R = attachHeap Q m) := by
  have hm_ne : m ≠ 0 := by omega
  rw [attachHeap_of_ne_zero A hm_ne, divisorNimDigraph_adj_iff]
  constructor
  · rintro ⟨d, hstep⟩
    rw [fixedStep_iff] at hstep
    rcases hstep with ⟨h, B, heq, hh, hd1, hdh, hdvd, rfl⟩
    have hh_mem : h ∈ A + {m} :=
      heq ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self h))
    rcases Multiset.mem_add.mp hh_mem with hhA | hhm
    · obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem hhA
      rw [← Multiset.singleton_add, add_comm] at heq hA ⊢
      have hB : B = A' + {m} := by
        have h1 := congrArg (·.erase h) heq
        rw [show ({m} + ({h} + A') : Multiset ℕ) = (A' + {m}) + {h} by abel,
          add_singleton_erase, add_singleton_erase] at h1
        exact h1.symm
      subst hB
      have hdm : d ∣ m := hdvd m (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self m)))
      have hdA' : ∀ y ∈ A', d ∣ y := fun y hy ↦ hdvd y (Multiset.mem_add.mpr (Or.inl hy))
      refine Or.inr ⟨d, if d = h then A' else A' + {h - d},
        fixedStep_iff.mpr ⟨h, A', rfl, hh, hd1, hdh, hdA', rfl⟩, hdm, ?_⟩
      by_cases hdeq : d = h
      · simp [hdeq, attachHeap_of_ne_zero _ hm_ne]
      · simp only [hdeq, ↓reduceIte, attachHeap_of_ne_zero _ hm_ne]
        abel
    · rw [Multiset.mem_singleton.mp hhm] at heq hdh ⊢
      have hB : B = A := by
        have h1 := congrArg (·.erase m) heq
        rw [add_singleton_erase, add_singleton_erase] at h1
        exact h1.symm
      subst hB
      refine Or.inl ⟨d, hd1, Multiset.dvd_gcd.mpr hdvd, ?_⟩
      by_cases hdm : d = m
      · simp [hdm]
      · have hsub_ne : m - d ≠ 0 := by omega
        simp [hdm, attachHeap_of_ne_zero _ hsub_ne]
  · rintro (⟨d, hd1, hdgcd, rfl⟩ | ⟨d, Q, hstep, hdm, rfl⟩)
    · have hdm : d ≤ m := (Nat.le_of_dvd (gcd_pos_of_valid hA hAne) hdgcd).trans hmgcd
      have hdA : ∀ y ∈ A, d ∣ y := fun y hy ↦ hdgcd.trans (Multiset.gcd_dvd hy)
      refine ⟨d, fixedStep_iff.mpr ⟨m, A, rfl, hm1, hd1, hdm, hdA, ?_⟩⟩
      by_cases hd_eq : d = m
      · simp [hd_eq]
      · have hsub_ne : m - d ≠ 0 := by omega
        simp [hd_eq, attachHeap_of_ne_zero _ hsub_ne]
    · rw [fixedStep_iff] at hstep
      rcases hstep with ⟨h, A', rfl, hh, hd1, hdh, hdA', rfl⟩
      refine ⟨d, fixedStep_iff.mpr ⟨h, A' + {m}, ?_, hh, hd1, hdh, ?_, ?_⟩⟩
      · abel
      · intro y hy
        rcases Multiset.mem_add.mp hy with hyA' | hym
        · exact hdA' y hyA'
        · rw [Multiset.mem_singleton.mp hym]
          exact hdm
      · by_cases hdeq : d = h
        · simp [hdeq, attachHeap_of_ne_zero _ hm_ne]
        · simp only [hdeq, ↓reduceIte, attachHeap_of_ne_zero _ hm_ne]
          abel

/-! ### 3. Core pigeonhole period bound (Theorem `thm:period` and Morisawa comparison) -/

private lemma attachedGrundySeq_step_eq_of_block {A : Multiset ℕ} (hA : IsValidBoard A)
    (hAne : A ≠ 0) {M m : ℕ} (hleg : legalityShift A ∣ M)
    (hm_min : minHeap A ≤ m) (hm_ceil : sgCeiling (minHeap A) + 1 ≤ m)
    (hprev : ∀ d : ℕ, 1 ≤ d → d ∣ A.gcd →
      attachedGrundySeq A (m - d) = attachedGrundySeq A (m + M - d))
    (hsucc : ∀ Q ∈ nonemptyDirectSuccs A, attachedGrundySeq Q m = attachedGrundySeq Q (m + M)) :
    attachedGrundySeq A m = attachedGrundySeq A (m + M) := by
  set C := sgCeiling (minHeap A)
  have hmin1 : 1 ≤ minHeap A := minHeap_pos hA hAne
  have hm1 : 1 ≤ m := hmin1.trans hm_min
  have hmM1 : 1 ≤ m + M := le_add_of_le_left hm1
  have hgcd_m : A.gcd ≤ m := (gcd_le_minHeap hA hAne).trans hm_min
  have hgcd_mM : A.gcd ≤ m + M := hgcd_m.trans (Nat.le_add_right m M)
  have hle1 : attachedGrundySeq A m ≤ C := attachedGrundySeq_le_sgCeiling hA hAne hm1
  have hle2 : attachedGrundySeq A (m + M) ≤ C := attachedGrundySeq_le_sgCeiling hA hAne hmM1
  simp only [attachedGrundySeq_def, grundy_def] at hle1 hle2 ⊢
  rw [Digraph.grundy_def] at hle1 hle2
  rw [Digraph.grundy_def, Digraph.grundy_def]
  refine mex_eq_of_le_iff hle1 hle2 fun x hxC ↦ ?_
  constructor
  · rintro ⟨R, hR, hRx⟩
    rw [← grundy_def] at hRx
    rw [Digraph.mem_outNeighborSet_iff, adj_attachHeap_iff hA hAne hm1 hgcd_m] at hR
    rcases hR with ⟨d, hd1, hdgcd, rfl⟩ | ⟨d, Q, hstep, hdm, rfl⟩
    · refine ⟨attachHeap A (m + M - d), ?_, ?_⟩
      · rw [Digraph.mem_outNeighborSet_iff, adj_attachHeap_iff hA hAne hmM1 hgcd_mM]
        exact Or.inl ⟨d, hd1, hdgcd, rfl⟩
      · rw [← grundy_def, ← attachedGrundySeq_def, ← hprev d hd1 hdgcd, attachedGrundySeq_def,
          hRx]
    · by_cases hQ0 : Q = 0
      · subst hQ0
        have hm0 : m ≠ 0 := by omega
        rw [attachHeap_of_ne_zero 0 hm0, zero_add, grundy_singleton hm1] at hRx
        omega
      · have hQmem : Q ∈ nonemptyDirectSuccs A :=
          mem_nonemptyDirectSuccs_iff.mpr ⟨divisorNimDigraph_adj_iff.mpr ⟨d, hstep⟩, hQ0⟩
        have hdmM : d ∣ m + M :=
          Nat.dvd_add hdm ((dvd_legalityShift_of_fixedStep hA hstep).trans hleg)
        refine ⟨attachHeap Q (m + M), ?_, ?_⟩
        · rw [Digraph.mem_outNeighborSet_iff, adj_attachHeap_iff hA hAne hmM1 hgcd_mM]
          exact Or.inr ⟨d, Q, hstep, hdmM, rfl⟩
        · rw [← grundy_def, ← attachedGrundySeq_def, ← hsucc Q hQmem, attachedGrundySeq_def,
            hRx]
  · rintro ⟨R, hR, hRx⟩
    rw [← grundy_def] at hRx
    rw [Digraph.mem_outNeighborSet_iff, adj_attachHeap_iff hA hAne hmM1 hgcd_mM] at hR
    rcases hR with ⟨d, hd1, hdgcd, rfl⟩ | ⟨d, Q, hstep, hdmM, rfl⟩
    · refine ⟨attachHeap A (m - d), ?_, ?_⟩
      · rw [Digraph.mem_outNeighborSet_iff, adj_attachHeap_iff hA hAne hm1 hgcd_m]
        exact Or.inl ⟨d, hd1, hdgcd, rfl⟩
      · rw [← grundy_def, ← attachedGrundySeq_def, hprev d hd1 hdgcd, attachedGrundySeq_def, hRx]
    · by_cases hQ0 : Q = 0
      · subst hQ0
        have hmM0 : m + M ≠ 0 := by omega
        rw [attachHeap_of_ne_zero 0 hmM0, zero_add, grundy_singleton hmM1] at hRx
        omega
      · have hQmem : Q ∈ nonemptyDirectSuccs A :=
          mem_nonemptyDirectSuccs_iff.mpr ⟨divisorNimDigraph_adj_iff.mpr ⟨d, hstep⟩, hQ0⟩
        have hdM : d ∣ M := (dvd_legalityShift_of_fixedStep hA hstep).trans hleg
        have hdm : d ∣ m := (Nat.dvd_add_left hdM).mp hdmM
        refine ⟨attachHeap Q m, ?_, ?_⟩
        · rw [Digraph.mem_outNeighborSet_iff, adj_attachHeap_iff hA hAne hm1 hgcd_m]
          exact Or.inr ⟨d, Q, hstep, hdm, rfl⟩
        · rw [← grundy_def, ← attachedGrundySeq_def, hsucc Q hQmem, attachedGrundySeq_def, hRx]

/-- **Uniform-spacing eventual-period multiplier** (`\label{thm:period}`,
`\label{lem:commonlayer}`): given a common positive period `T` of all nonempty direct fixed-heap
successors of `A` divisible by `legalityShift A`, there exists
`1 ≤ q ≤ (C(minHeap A) + 1) ^ A.gcd` such that `q * T` is an eventual period of `n ↦ g(A, n)`.
-/
theorem exists_eventualPeriod_mul {A : Multiset ℕ} (hA : IsValidBoard A) (hAne : A ≠ 0)
    {T : ℕ} (hT0 : 0 < T) (hleg : legalityShift A ∣ T)
    (hsucc : ∀ Q ∈ nonemptyDirectSuccs A, IsEventualPeriod (attachedGrundySeq Q) T) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ (sgCeiling (minHeap A) + 1) ^ A.gcd ∧
      IsEventualPeriod (attachedGrundySeq A) (q * T) := by
  classical
  set C := sgCeiling (minHeap A)
  set D := A.gcd
  set N := (C + 1) ^ D
  have hDpos : 1 ≤ D := gcd_pos_of_valid hA hAne
  have hmin1 : 1 ≤ minHeap A := minHeap_pos hA hAne
  have hsucc_mul : ∀ Q ∈ nonemptyDirectSuccs A,
      ∃ nQ : ℕ, ∀ k t : ℕ, attachedGrundySeq Q (nQ + t + k * T) = attachedGrundySeq Q (nQ + t) :=
    fun Q hQ ↦ (hsucc Q hQ).add_mul
  choose nQ hnQ using fun Q : nonemptyDirectSuccs A ↦ hsucc_mul Q.1 Q.2
  let nBase : ℕ :=
    (nonemptyDirectSuccs A).attach.sup (fun Q ↦ nQ Q) + max (minHeap A) (C + 1)
  let block (s : ℕ) (hs : 1 ≤ s) : Fin D → Fin (C + 1) := fun j ↦
    ⟨attachedGrundySeq A (s + j.1),
      Nat.lt_succ_of_le (attachedGrundySeq_le_sgCeiling hA hAne (by omega))⟩
  let seqBlocks : Fin (N + 1) → (Fin D → Fin (C + 1)) := fun i ↦
    block (nBase + i.1 * T) (by
      have h1 : 1 ≤ max (minHeap A) (C + 1) := le_max_of_le_left hmin1
      omega)
  have hcard : Fintype.card (Fin D → Fin (C + 1)) < Fintype.card (Fin (N + 1)) := by
    simp [N]
  obtain ⟨j₁, j₂, hne, heq_blocks⟩ := Fintype.exists_ne_map_eq_of_card_lt seqBlocks hcard
  have hord : ∃ i₁ i₂ : Fin (N + 1), i₁.1 < i₂.1 ∧ seqBlocks i₁ = seqBlocks i₂ := by
    have hjne : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne hne
    rcases Nat.lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
    · exact ⟨j₁, j₂, hlt, heq_blocks⟩
    · exact absurd heq hjne
    · exact ⟨j₂, j₁, hgt, heq_blocks.symm⟩
  rcases hord with ⟨i₁, i₂, hlt, heq⟩
  set q := i₂.1 - i₁.1
  have hq1 : 1 ≤ q := by omega
  have hqN : q ≤ N := by
    have : i₂.1 ≤ N := Nat.lt_succ_iff.mp i₂.2
    omega
  set nStart := nBase + i₁.1 * T
  have hstart_add : nStart + q * T = nBase + i₂.1 * T := by
    dsimp [nStart, q]
    have hmul : i₁.1 * T + (i₂.1 - i₁.1) * T = i₂.1 * T := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hlt.le]
    omega
  have hblock_match : ∀ j < D,
      attachedGrundySeq A (nStart + j) = attachedGrundySeq A (nStart + q * T + j) := by
    intro j hj
    have hfun := congrArg (fun f ↦ (f ⟨j, hj⟩).1) heq
    dsimp [seqBlocks, block] at hfun
    rwa [← hstart_add] at hfun
  have htail : ∀ t : ℕ,
      attachedGrundySeq A (nStart + t) = attachedGrundySeq A (nStart + q * T + t) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      rcases lt_or_ge t D with htD | htD
      · exact hblock_match t htD
      · set m := nStart + t
        have hm_min : minHeap A ≤ m := by
          have := le_max_left (minHeap A) (C + 1)
          omega
        have hm_ceil : C + 1 ≤ m := by
          have := le_max_right (minHeap A) (C + 1)
          omega
        have hqT_leg : legalityShift A ∣ q * T := dvd_mul_of_dvd_right hleg q
        have hprev : ∀ d : ℕ, 1 ≤ d → d ∣ A.gcd →
            attachedGrundySeq A (m - d) = attachedGrundySeq A (m + q * T - d) := by
          intro d hd1 hdgcd
          have hdD : d ≤ D := Nat.le_of_dvd hDpos hdgcd
          have hsub_lt : t - d < t := by omega
          have hm_sub : m - d = nStart + (t - d) := by omega
          have hmM_sub : m + q * T - d = nStart + q * T + (t - d) := by omega
          rw [hm_sub, hmM_sub]
          exact ih (t - d) hsub_lt
        have hsucc_m : ∀ Q ∈ nonemptyDirectSuccs A,
            attachedGrundySeq Q m = attachedGrundySeq Q (m + q * T) := by
          intro Q hQ
          let Qsub : nonemptyDirectSuccs A := ⟨Q, hQ⟩
          have hsup : nQ Qsub ≤ (nonemptyDirectSuccs A).attach.sup (fun x ↦ nQ x) :=
            Finset.le_sup (Finset.mem_attach _ Qsub)
          have hnQ_le : nQ Qsub ≤ m := by omega
          have hm_eq : m = nQ Qsub + (m - nQ Qsub) := (Nat.add_sub_cancel' hnQ_le).symm
          have hmul_eq := hnQ Qsub q (m - nQ Qsub)
          rw [← hm_eq] at hmul_eq
          exact hmul_eq.symm
        simpa [m, add_assoc, add_comm, add_left_comm] using
          attachedGrundySeq_step_eq_of_block hA hAne hqT_leg hm_min hm_ceil hprev hsucc_m
  exact ⟨q, hq1, hqN, Nat.mul_pos hq1 hT0, nStart, htail⟩

/-- Comparison spacing `W = lcm(J_A, lcm_{Q ∈ nonemptyDirectSuccs A} ω Q)` (`\label{sec:periods}`).
When there are no nonempty direct successors, `lcm ∅ ω = 1` so `W = J_A`. -/
noncomputable def comparisonSpacing (A : Multiset ℕ) (ω : Multiset ℕ → ℕ) : ℕ :=
  Nat.lcm (legalityShift A) ((nonemptyDirectSuccs A).lcm ω)

/-- Definitional unfolding of `comparisonSpacing`. -/
lemma comparisonSpacing_def (A : Multiset ℕ) (ω : Multiset ℕ → ℕ) :
    comparisonSpacing A ω = Nat.lcm (legalityShift A) ((nonemptyDirectSuccs A).lcm ω) := (rfl)

/-- **Eventual-period bound** (`\label{thm:period,eq:periodfine}`): given any valid eventual
periods `ω Q` for all nonempty direct fixed-heap successors `Q` of `A`, there exists an eventual
period of `g(A, ·)` at most `W * (C(minHeap A) + 1) ^ A.gcd`. -/
theorem exists_eventualPeriod_bound {A : Multiset ℕ} (hA : IsValidBoard A) (hAne : A ≠ 0)
    (ω : Multiset ℕ → ℕ)
    (hω : ∀ Q ∈ nonemptyDirectSuccs A, IsEventualPeriod (attachedGrundySeq Q) (ω Q)) :
    ∃ p : ℕ, IsEventualPeriod (attachedGrundySeq A) p ∧
      p ≤ comparisonSpacing A ω * (sgCeiling (minHeap A) + 1) ^ A.gcd := by
  set W := comparisonSpacing A ω
  have hsucc_pos : 0 < (nonemptyDirectSuccs A).lcm ω := by
    rw [Nat.pos_iff_ne_zero]
    exact Finset.lcm_ne_zero_iff.mpr fun Q hQ ↦ (hω Q hQ).1.ne'
  have hWpos : 0 < W := Nat.lcm_pos (legalityShift_pos A) hsucc_pos
  have hleg : legalityShift A ∣ W := Nat.dvd_lcm_left _ _
  have hsucc : ∀ Q ∈ nonemptyDirectSuccs A, IsEventualPeriod (attachedGrundySeq Q) W := by
    intro Q hQ
    have hdvd : ω Q ∣ W := (Finset.dvd_lcm hQ).trans (Nat.dvd_lcm_right _ _)
    exact (hω Q hQ).of_dvd hWpos hdvd
  obtain ⟨q, _, hqle, hp⟩ := exists_eventualPeriod_mul hA hAne hWpos hleg hsucc
  refine ⟨q * W, hp, ?_⟩
  rw [mul_comm q W]
  exact Nat.mul_le_mul_left W hqle

/-- Least eventual period bound (`\label{eq:periodfine}`). -/
theorem leastEventualPeriod_le_fine {A : Multiset ℕ} (hA : IsValidBoard A) (hAne : A ≠ 0)
    (ω : Multiset ℕ → ℕ)
    (hω : ∀ Q ∈ nonemptyDirectSuccs A, IsEventualPeriod (attachedGrundySeq Q) (ω Q)) :
    leastEventualPeriod A ≤ comparisonSpacing A ω * (sgCeiling (minHeap A) + 1) ^ A.gcd := by
  obtain ⟨p, hp, hple⟩ := exists_eventualPeriod_bound hA hAne ω hω
  have hdvd := leastEventualPeriod_dvd hp
  exact (Nat.le_of_dvd hp.1 hdvd).trans hple

/-- Separated eventual-period bound (`\label{eq:periodseparated}`): isolates successor periods
`lcm_{Q} (ω Q)` from the term `lcmUpto (minHeap A) * (C(minHeap A) + 1) ^ minHeap A` depending
only on `minHeap A`. -/
theorem leastEventualPeriod_le_separated {A : Multiset ℕ} (hA : IsValidBoard A) (hAne : A ≠ 0)
    (ω : Multiset ℕ → ℕ)
    (hω : ∀ Q ∈ nonemptyDirectSuccs A, IsEventualPeriod (attachedGrundySeq Q) (ω Q)) :
    leastEventualPeriod A ≤
      (nonemptyDirectSuccs A).lcm ω *
        (Nat.lcmUpto (minHeap A) * (sgCeiling (minHeap A) + 1) ^ minHeap A) := by
  have hfine := leastEventualPeriod_le_fine hA hAne ω hω
  have hW_le : comparisonSpacing A ω ≤
      legalityShift A * (nonemptyDirectSuccs A).lcm ω := by
    rw [comparisonSpacing_def]
    refine Nat.le_of_dvd (Nat.mul_pos (legalityShift_pos A) (Nat.pos_iff_ne_zero.mpr
      (Finset.lcm_ne_zero_iff.mpr fun Q hQ ↦ (hω Q hQ).1.ne'))) ?_
    exact Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hJ_le : legalityShift A ≤ Nat.lcmUpto (minHeap A) := legalityShift_le_lcmUpto A
  have hpow_le : (sgCeiling (minHeap A) + 1) ^ A.gcd ≤
      (sgCeiling (minHeap A) + 1) ^ minHeap A :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (gcd_le_minHeap hA hAne)
  calc leastEventualPeriod A
      ≤ comparisonSpacing A ω * (sgCeiling (minHeap A) + 1) ^ A.gcd := hfine
    _ ≤ (legalityShift A * (nonemptyDirectSuccs A).lcm ω) *
          (sgCeiling (minHeap A) + 1) ^ minHeap A := Nat.mul_le_mul hW_le hpow_le
    _ ≤ (Nat.lcmUpto (minHeap A) * (nonemptyDirectSuccs A).lcm ω) *
          (sgCeiling (minHeap A) + 1) ^ minHeap A :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hJ_le)
    _ = (nonemptyDirectSuccs A).lcm ω *
          (Nat.lcmUpto (minHeap A) * (sgCeiling (minHeap A) + 1) ^ minHeap A) := by ring

/-- Morisawa's smaller-board list (`Q` valid, nonempty, `Q.sum < A.sum`, `Q.card ≤ A.card`) used
to define Morisawa's comparison spacing `ω'` in Table `tab:periods`. -/
def morisawaSmallerBoards (A : Multiset ℕ) : Finset (Multiset ℕ) :=
  ((Finset.range (A.card + 1)).biUnion fun k ↦
    (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 A.sum).image fun f ↦
      Multiset.ofList (List.ofFn f)).filter
    fun Q ↦ Q ≠ 0 ∧ Q.sum < A.sum ∧ Q.card ≤ A.card

/-- Every valid nonempty board `Q` with `Q.sum < A.sum` and `Q.card ≤ A.card` lies in
`morisawaSmallerBoards A`, and every member of `morisawaSmallerBoards A` is valid. -/
theorem mem_morisawaSmallerBoards_iff {A Q : Multiset ℕ} :
    Q ∈ morisawaSmallerBoards A ↔
      IsValidBoard Q ∧ Q ≠ 0 ∧ Q.sum < A.sum ∧ Q.card ≤ A.card := by
  rw [morisawaSmallerBoards, Finset.mem_filter]
  constructor
  · rintro ⟨hmem, hne, hsum, hcard⟩
    rw [Finset.mem_biUnion] at hmem
    rcases hmem with ⟨k, _, himg⟩
    rw [Finset.mem_image] at himg
    rcases himg with ⟨f, hf, rfl⟩
    refine ⟨isValidBoard_iff.mpr fun h hh ↦ ?_, hne, hsum, hcard⟩
    rw [Multiset.mem_coe, List.mem_ofFn] at hh
    rcases hh with ⟨i, rfl⟩
    exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf i)).1
  · rintro ⟨hQ, hne, hsum, hcard⟩
    refine ⟨?_, hne, hsum, hcard⟩
    rw [Finset.mem_biUnion]
    refine ⟨Q.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hcard), Finset.mem_image.mpr ?_⟩
    let l := Q.toList
    have hlen : l.length = Q.card := Multiset.length_toList Q
    let f : Fin Q.card → ℕ := fun i ↦ l[i.1]'(hlen.symm ▸ i.2)
    refine ⟨f, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_, ?_⟩
    · have himem : f i ∈ Q := Multiset.mem_toList.mp (List.getElem_mem _)
      exact ⟨(isValidBoard_iff.mp hQ) _ himem, (mem_le_sum himem).trans hsum.le⟩
    · have hfn : List.ofFn f = l := by
        refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ by simp [f]
      rw [hfn]
      exact Multiset.coe_toList Q

/-- Morisawa's comparison spacing `ω' = lcm(M_A, lcm_{Q ∈ morisawaSmallerBoards A} ω Q)`
(`\label{sec:intro,tab:periods}`). -/
def morisawaPeriodSpacing (A : Multiset ℕ) (ω : Multiset ℕ → ℕ) : ℕ :=
  Nat.lcm (morisawaLegalityLcm A) ((morisawaSmallerBoards A).lcm ω)

/-- Definitional unfolding of `morisawaPeriodSpacing`. -/
lemma morisawaPeriodSpacing_def (A : Multiset ℕ) (ω : Multiset ℕ → ℕ) :
    morisawaPeriodSpacing A ω = Nat.lcm (morisawaLegalityLcm A) ((morisawaSmallerBoards A).lcm ω) :=
  (rfl)

/-- Table `tab:periods` divisibility comparison: for `2 ≤ A.card` and valid `A`, `W ∣ ω'`,
together with `A.gcd ≤ M_A` and `C(minHeap A) < 3 * minHeap A`. -/
theorem comparisonSpacing_dvd_morisawa {A : Multiset ℕ} (hA : IsValidBoard A)
    (hcard : 2 ≤ A.card) (ω : Multiset ℕ → ℕ) :
    comparisonSpacing A ω ∣ morisawaPeriodSpacing A ω ∧
      A.gcd ≤ morisawaLegalityLcm A ∧
      sgCeiling (minHeap A) < 3 * minHeap A := by
  have hAne : A ≠ 0 := by rw [ne_eq, ← Multiset.card_eq_zero]; omega
  refine ⟨?_, Nat.le_of_dvd (morisawaLegalityLcm_pos hA hcard) (gcd_dvd_morisawaLegalityLcm hcard),
    sgCeiling_lt_three_mul (minHeap_pos hA hAne)⟩
  rw [comparisonSpacing_def, morisawaPeriodSpacing_def]
  refine Nat.lcm_dvd ?_ ?_
  · exact (legalityShift_dvd_morisawaLegalityLcm hcard).trans (Nat.dvd_lcm_left _ _)
  · refine (Finset.lcm_mono fun Q hQ ↦ ?_).trans (Nat.dvd_lcm_right _ _)
    rw [mem_nonemptyDirectSuccs_iff, divisorNimDigraph_adj_iff] at hQ
    rcases hQ with ⟨⟨d, hstep⟩, hQne⟩
    exact mem_morisawaSmallerBoards_iff.mpr
      ⟨hA.of_fixedStep hstep, hQne, sum_lt_of_fixedStep hstep, fixedStep_card_le hstep⟩

/-- Inequality comparison for Table `tab:periods` (`2 ≤ A.card`, i.e., total heap count
`m = A.card + 1 ≥ 3`): every term in the present bound `W * (C(h_min) + 1) ^ D` is at most
the corresponding term in Morisawa's bound `ω' * ((A.card + 1) * h_min + 1) ^ (M_A + 1)`. -/
theorem comparisonSpacing_bound_le_morisawa {A : Multiset ℕ} (hA : IsValidBoard A)
    (hcard : 2 ≤ A.card) (ω : Multiset ℕ → ℕ)
    (hω : ∀ Q ∈ morisawaSmallerBoards A, 0 < ω Q) :
    comparisonSpacing A ω * (sgCeiling (minHeap A) + 1) ^ A.gcd ≤
      morisawaPeriodSpacing A ω *
        ((A.card + 1) * minHeap A + 1) ^ (morisawaLegalityLcm A + 1) := by
  have hAne : A ≠ 0 := by rw [ne_eq, ← Multiset.card_eq_zero]; omega
  have hmin1 : 1 ≤ minHeap A := minHeap_pos hA hAne
  have ⟨hdvd, hgcd_le, hceil_lt⟩ := comparisonSpacing_dvd_morisawa hA hcard ω
  have hωpos : 0 < morisawaPeriodSpacing A ω := by
    rw [morisawaPeriodSpacing_def]
    refine Nat.lcm_pos (morisawaLegalityLcm_pos hA hcard) (Nat.pos_iff_ne_zero.mpr ?_)
    exact Finset.lcm_ne_zero_iff.mpr fun Q hQ ↦ (hω Q hQ).ne'
  have hW_le : comparisonSpacing A ω ≤ morisawaPeriodSpacing A ω :=
    Nat.le_of_dvd hωpos hdvd
  have hbase_le : sgCeiling (minHeap A) + 1 ≤ (A.card + 1) * minHeap A + 1 := by
    have hmul : 3 * minHeap A ≤ (A.card + 1) * minHeap A := Nat.mul_le_mul_right _ (by omega)
    omega
  have hpow_le : (sgCeiling (minHeap A) + 1) ^ A.gcd ≤
      ((A.card + 1) * minHeap A + 1) ^ (morisawaLegalityLcm A + 1) := by
    calc (sgCeiling (minHeap A) + 1) ^ A.gcd
        ≤ ((A.card + 1) * minHeap A + 1) ^ A.gcd := Nat.pow_le_pow_left hbase_le _
      _ ≤ ((A.card + 1) * minHeap A + 1) ^ (morisawaLegalityLcm A + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.mul_le_mul hW_le hpow_le

/-- **Morisawa's counting period bound** (`\label{eq:oldperiodbound}`): for valid `A` with
`2 ≤ A.card`, the present bound sits between `leastEventualPeriod A` and Morisawa's bound
`ω' * ((A.card + 1) * minHeap A + 1) ^ (M_A + 1)`. -/
theorem leastEventualPeriod_le_morisawa {A : Multiset ℕ} (hA : IsValidBoard A)
    (hcard : 2 ≤ A.card) (ω : Multiset ℕ → ℕ)
    (hω : ∀ Q ∈ morisawaSmallerBoards A, IsEventualPeriod (attachedGrundySeq Q) (ω Q)) :
    leastEventualPeriod A ≤
      morisawaPeriodSpacing A ω *
        ((A.card + 1) * minHeap A + 1) ^ (morisawaLegalityLcm A + 1) := by
  have hAne : A ≠ 0 := by rw [ne_eq, ← Multiset.card_eq_zero]; omega
  have hsucc : ∀ Q ∈ nonemptyDirectSuccs A, IsEventualPeriod (attachedGrundySeq Q) (ω Q) := by
    intro Q hQ
    rw [mem_nonemptyDirectSuccs_iff, divisorNimDigraph_adj_iff] at hQ
    rcases hQ with ⟨⟨d, hstep⟩, hQne⟩
    exact hω Q (mem_morisawaSmallerBoards_iff.mpr
      ⟨hA.of_fixedStep hstep, hQne, sum_lt_of_fixedStep hstep, fixedStep_card_le hstep⟩)
  exact (leastEventualPeriod_le_fine hA hAne ω hsucc).trans
    (comparisonSpacing_bound_le_morisawa hA hcard ω fun Q hQ ↦ (hω Q hQ).1)

end Papers.arxiv_2610_06925
