module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Smolensky, "Cayley graph diameters
   for fixed cycle types are eventually quasipolynomial", arXiv:2610.08385v1,
   https://arxiv.org/abs/2610.08385v1. Original paper copyright © 2026 Andrei Smolensky, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.QuasiPolynomial
public import PaperLib.Geometry.Group.WordMetric
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.GroupTheory.Perm.SwapFactors

import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Foundations: Affine PORC Sequences, Cycle Types, Cayley Diameters, and Transposition Length

Foundational definitions and structural results from the Introduction and Section 1 of Andrei
Smolensky, *Cayley graph diameters for fixed cycle types are eventually quasipolynomial*
(`arXiv:2610.08385`):

1. **Eventually affine PORC sequences**: `EventuallyAffinePorc`, `EventuallyAffinePorcWithSlope`,
   equivalence with rational affine formulas on residue classes, and implication of
   `EventuallyIsQuasiPolynomial`.
2. **Nontrivial cycle types and conjugacy classes**: `IsNontrivialCycleType`, `cycleLengths` ($J$),
   `supportSize` ($b$), `cycleCount` ($h$), `cycleTypeDefect` ($d = b - h$), `cycleClass`
   ($\mathcal{C}_{\lambda,n}$), and `unionCycleClass`.
3. **Generated subgroups**: identification of $G_n = \langle \mathcal{C}_{\lambda,n} \rangle$ for
   $n \ge b + 1$ as $S_n$ when $d$ is odd and $A_n$ when $d$ is even, together with the union
   analog for finite families of nontrivial cycle types.
4. **Cayley graphs, word lengths, and diameters**: `subgroupGen`, `cayleyGraph`, `wordLength`,
   `cayleyDiam`, list-product characterizations, and conjugation invariance.
5. **Transposition length and cycle-swap expansions**: `permTranspositionLength`
   ($\tau(g) = n - c(g)$ via `TauCeti.orbitCount`), subadditivity of $\tau$, and connected
   transposition-pair expansions of cycles (`exists_swap_pairs_of_isCycle`).

## Main declarations

- `Papers.«arxiv-2610.08385».EventuallyAffinePorc`,
  `Papers.«arxiv-2610.08385».EventuallyAffinePorcWithSlope`,
  `Papers.«arxiv-2610.08385».eventuallyAffinePorc_iff_residue_affine`,
  `Papers.«arxiv-2610.08385».EventuallyAffinePorc.eventuallyIsQuasiPolynomial`.
- `Papers.«arxiv-2610.08385».IsNontrivialCycleType`,
  `Papers.«arxiv-2610.08385».cycleLengths`, `Papers.«arxiv-2610.08385».supportSize`,
  `Papers.«arxiv-2610.08385».cycleCount`, `Papers.«arxiv-2610.08385».cycleTypeDefect`,
  `Papers.«arxiv-2610.08385».cycleClass`, `Papers.«arxiv-2610.08385».unionCycleClass`.
- `Papers.«arxiv-2610.08385».closure_cycleClass_eq_alternating`,
  `Papers.«arxiv-2610.08385».closure_cycleClass_eq_top`,
  `Papers.«arxiv-2610.08385».closure_unionCycleClass_eq_alternating`,
  `Papers.«arxiv-2610.08385».closure_unionCycleClass_eq_top`.
- `Papers.«arxiv-2610.08385».cayleyGraph`, `Papers.«arxiv-2610.08385».wordLength`,
  `Papers.«arxiv-2610.08385».cayleyDiam`,
  `Papers.«arxiv-2610.08385».wordLength_le_iff_exists_list`,
  `Papers.«arxiv-2610.08385».cayleyDiam_congr`,
  `Papers.«arxiv-2610.08385».cayleyDiam_permCongr`.
- `Papers.«arxiv-2610.08385».permTranspositionLength`,
  `Papers.«arxiv-2610.08385».orbitCount_add_permTranspositionLength`,
  `Papers.«arxiv-2610.08385».permTranspositionLength_mul_le`,
  `Papers.«arxiv-2610.08385».exists_swap_pairs_of_isCycle`.

## Source correspondence

- `conjugacy_diameter_porc.tex`:
  - Introduction (Definition of eventually affine PORC, `\label{thm:diameters-affine-porc}`
    setup).
  - Section 1 (`b, h, d, J`, `G_n = S_n` or `A_n`, `L_n(g)`, `D_n`, `\tau(g) = n - c(g)`).
-/

public section

namespace Papers.arxiv_2610_08385

open Equiv Equiv.Perm Finset SimpleGraph

/-! ### 1. Eventually Affine PORC Sequences -/

section EventuallyAffinePorc

/-- An integer-valued sequence `a : ℕ → ℕ` is *eventually affine PORC* (with a common positive
slope) if there exist positive integers `P, q, N` such that `a (n + P) = a n + q` for all
`n ≥ N`. -/
def EventuallyAffinePorc (a : ℕ → ℕ) : Prop :=
  ∃ P q N : ℕ, 0 < P ∧ 0 < q ∧ 0 < N ∧ ∀ n, N ≤ n → a (n + P) = a n + q

/-- Unfolding lemma for `EventuallyAffinePorc`. -/
theorem eventuallyAffinePorc_def (a : ℕ → ℕ) :
    EventuallyAffinePorc a =
      (∃ P q N : ℕ, 0 < P ∧ 0 < q ∧ 0 < N ∧ ∀ n, N ≤ n → a (n + P) = a n + q) :=
  by rfl

/-- Characterization of `EventuallyAffinePorc`. -/
@[simp, grind =]
theorem eventuallyAffinePorc_iff (a : ℕ → ℕ) :
    EventuallyAffinePorc a ↔
      ∃ P q N : ℕ, 0 < P ∧ 0 < q ∧ 0 < N ∧ ∀ n, N ≤ n → a (n + P) = a n + q :=
  by rfl

/-- Construct `EventuallyAffinePorc` from any nonnegative threshold `N`. -/
theorem eventuallyAffinePorc_of_ge {a : ℕ → ℕ} {P q N : ℕ} (hP : 0 < P) (hq : 0 < q)
    (hstep : ∀ n, N ≤ n → a (n + P) = a n + q) : EventuallyAffinePorc a :=
  ⟨P, q, max N 1, hP, hq, by omega, fun n hn ↦ hstep n (le_trans (le_max_left _ _) hn)⟩

/-- An integer-valued sequence `a : ℕ → ℕ` is *eventually affine PORC with slope `slope : ℚ`*
if there exist positive integers `P, q, N` with `(q : ℚ) / P = slope` such that
`a (n + P) = a n + q` for all `n ≥ N`. -/
def EventuallyAffinePorcWithSlope (a : ℕ → ℕ) (slope : ℚ) : Prop :=
  ∃ P q N : ℕ, 0 < P ∧ 0 < q ∧ 0 < N ∧ (q : ℚ) / (P : ℚ) = slope ∧
    ∀ n, N ≤ n → a (n + P) = a n + q

/-- Unfolding lemma for `EventuallyAffinePorcWithSlope`. -/
theorem eventuallyAffinePorcWithSlope_def (a : ℕ → ℕ) (slope : ℚ) :
    EventuallyAffinePorcWithSlope a slope =
      (∃ P q N : ℕ, 0 < P ∧ 0 < q ∧ 0 < N ∧ (q : ℚ) / (P : ℚ) = slope ∧
        ∀ n, N ≤ n → a (n + P) = a n + q) :=
  by rfl

/-- Characterization of `EventuallyAffinePorcWithSlope`. -/
@[simp, grind =]
theorem eventuallyAffinePorcWithSlope_iff (a : ℕ → ℕ) (slope : ℚ) :
    EventuallyAffinePorcWithSlope a slope ↔
      ∃ P q N : ℕ, 0 < P ∧ 0 < q ∧ 0 < N ∧ (q : ℚ) / (P : ℚ) = slope ∧
        ∀ n, N ≤ n → a (n + P) = a n + q :=
  by rfl

/-- Construct `EventuallyAffinePorcWithSlope` from any nonnegative threshold `N`. -/
theorem eventuallyAffinePorcWithSlope_of_ge {a : ℕ → ℕ} {slope : ℚ} {P q N : ℕ}
    (hP : 0 < P) (hq : 0 < q) (hslope : (q : ℚ) / (P : ℚ) = slope)
    (hstep : ∀ n, N ≤ n → a (n + P) = a n + q) : EventuallyAffinePorcWithSlope a slope :=
  ⟨P, q, max N 1, hP, hq, by omega, hslope, fun n hn ↦ hstep n (le_trans (le_max_left _ _) hn)⟩

/-- An eventually affine PORC sequence with explicit slope is eventually affine PORC. -/
theorem EventuallyAffinePorcWithSlope.to_eventuallyAffinePorc {a : ℕ → ℕ} {slope : ℚ}
    (h : EventuallyAffinePorcWithSlope a slope) : EventuallyAffinePorc a :=
  let ⟨P, q, N, hP, hq, hN, _, hstep⟩ := h
  ⟨P, q, N, hP, hq, hN, hstep⟩

private lemma add_mul_period_eq {a : ℕ → ℕ} {P q N : ℕ}
    (hstep : ∀ n, N ≤ n → a (n + P) = a n + q) :
    ∀ k m : ℕ, N ≤ m → a (m + k * P) = a m + k * q := by
  intro k
  induction k with
  | zero => intro m _; simp
  | succ k ih =>
    intro m hm
    rw [Nat.succ_mul, ← add_assoc, hstep (m + k * P) (hm.trans (Nat.le_add_right m _)),
      ih m hm, add_assoc, ← Nat.succ_mul]

/-- Equivalent residue-class affine formulation: `a` is eventually affine PORC if and only if
there exist positive integers `P, q, N` and rational constants `c : Fin P → ℚ` such that
`(a n : ℚ) = (q / P) * n + c (n % P)` for all `n ≥ N`. -/
theorem eventuallyAffinePorc_iff_residue_affine (a : ℕ → ℕ) :
    EventuallyAffinePorc a ↔
      ∃ (P q N : ℕ) (hP : 0 < P), 0 < q ∧ 0 < N ∧ ∃ c : Fin P → ℚ,
        ∀ n, N ≤ n →
          (a n : ℚ) = ((q : ℚ) / (P : ℚ)) * (n : ℚ) + c ⟨n % P, Nat.mod_lt n hP⟩ := by
  constructor
  · rintro ⟨P, q, N, hP, hq, hN, hstep⟩
    let n₀ : Fin P → ℕ := fun r ↦ N + (r.val + P - N % P) % P
    have hn₀_ge : ∀ r : Fin P, N ≤ n₀ r := fun r ↦ Nat.le_add_right _ _
    have hn₀_mod : ∀ r : Fin P, n₀ r % P = r.val := fun r ↦ by
      have hNlt : N % P < P := Nat.mod_lt N hP
      have hsum : N % P + (r.val + P - N % P) = r.val + P := by omega
      dsimp only [n₀]
      rw [Nat.add_mod_mod, ← Nat.mod_add_mod, hsum, Nat.add_mod_right,
        Nat.mod_eq_of_lt r.isLt]
    let c : Fin P → ℚ := fun r ↦ (a (n₀ r) : ℚ) - ((q : ℚ) / (P : ℚ)) * (n₀ r : ℚ)
    refine ⟨P, q, N, hP, hq, hN, c, fun n hn ↦ ?_⟩
    set r : Fin P := ⟨n % P, Nat.mod_lt n hP⟩
    have hinv : ∀ m k : ℕ, N ≤ m →
        (a (m + k * P) : ℚ) - ((q : ℚ) / (P : ℚ)) * ((m + k * P : ℕ) : ℚ) =
          (a m : ℚ) - ((q : ℚ) / (P : ℚ)) * (m : ℚ) := by
      intro m k hm
      rw [add_mul_period_eq hstep k m hm]
      push_cast
      have hPne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
      field_simp [hPne]
      ring
    have hmod_eq : n % P = n₀ r % P := (hn₀_mod r).symm
    have hdvd_diff : ∀ x y : ℕ, x ≤ y → x % P = y % P → P ∣ y - x := fun x y hxy hmod ↦ by
      rw [Nat.dvd_iff_mod_eq_zero]
      have h1 : (x + (y - x)) % P = y % P := by rw [Nat.add_sub_of_le hxy]
      rw [Nat.add_mod, ← hmod] at h1
      have hlt1 : x % P < P := Nat.mod_lt x hP
      have hlt2 : (y - x) % P < P := Nat.mod_lt _ hP
      by_contra hnz
      have hpos : 0 < (y - x) % P := Nat.pos_of_ne_zero hnz
      rcases lt_or_ge (x % P + (y - x) % P) P with hlt | hge'
      · rw [Nat.mod_eq_of_lt hlt] at h1
        omega
      · have hsub : (x % P + (y - x) % P) % P = x % P + (y - x) % P - P := by
          rw [Nat.mod_eq_sub_mod hge', Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at h1
        omega
    have heq_const : (a n : ℚ) - ((q : ℚ) / (P : ℚ)) * (n : ℚ) = c r := by
      rcases le_total n (n₀ r) with hle | hge
      · obtain ⟨k, hk⟩ := hdvd_diff n (n₀ r) hle hmod_eq
        have hnk : n + k * P = n₀ r := by
          have hsub := Nat.sub_add_cancel hle
          rw [hk, mul_comm P k] at hsub
          omega
        dsimp only [c]
        rw [← hnk, hinv n k hn]
      · obtain ⟨k, hk⟩ := hdvd_diff (n₀ r) n hge hmod_eq.symm
        have hnk : n₀ r + k * P = n := by
          have hsub := Nat.sub_add_cancel hge
          rw [hk, mul_comm P k] at hsub
          omega
        dsimp only [c]
        rw [← hnk, hinv (n₀ r) k (hn₀_ge r)]
    linarith
  · rintro ⟨P, q, N, hP, hq, hN, c, haff⟩
    refine ⟨P, q, N, hP, hq, hN, fun n hn ↦ ?_⟩
    have h1 := haff n hn
    have h2 := haff (n + P) (hn.trans (Nat.le_add_right n P))
    have hfin : (⟨(n + P) % P, Nat.mod_lt _ hP⟩ : Fin P) = ⟨n % P, Nat.mod_lt n hP⟩ :=
      Fin.ext (Nat.add_mod_right n P)
    rw [hfin] at h2
    have hPne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
    have hcast : ((a (n + P) : ℕ) : ℚ) = ((a n + q : ℕ) : ℚ) := by
      push_cast
      rw [h2, h1]
      field_simp [hPne]
      push_cast
      ring
    exact Nat.cast_injective hcast

/-- Every eventually affine PORC sequence is eventually quasi-polynomial over `ℚ`. -/
theorem EventuallyAffinePorc.eventuallyIsQuasiPolynomial {a : ℕ → ℕ}
    (h : EventuallyAffinePorc a) :
    EventuallyIsQuasiPolynomial ℚ (fun n : ℕ ↦ (a n : ℚ)) := by
  obtain ⟨P, q, N, hP, -, -, c, haff⟩ := (eventuallyAffinePorc_iff_residue_affine a).mp h
  refine ⟨P, hP, N, fun r ↦ Polynomial.C ((q : ℚ) / (P : ℚ)) * Polynomial.X + Polynomial.C (c r),
    fun n hn ↦ ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  exact haff n hn

end EventuallyAffinePorc

/-! ### 2. Cycle Types and Conjugacy Classes -/

section CycleTypes

/-- A multiset `lam : Multiset ℕ` is a *nontrivial cycle type* if it is nonempty and every
part has size at least `2`. -/
def IsNontrivialCycleType (lam : Multiset ℕ) : Prop :=
  lam ≠ 0 ∧ ∀ ℓ ∈ lam, 2 ≤ ℓ

/-- Unfolding lemma for `IsNontrivialCycleType`. -/
theorem isNontrivialCycleType_def (lam : Multiset ℕ) :
    IsNontrivialCycleType lam = (lam ≠ 0 ∧ ∀ ℓ ∈ lam, 2 ≤ ℓ) :=
  by rfl

/-- Characterization of `IsNontrivialCycleType`. -/
@[simp, grind =]
theorem isNontrivialCycleType_iff (lam : Multiset ℕ) :
    IsNontrivialCycleType lam ↔ lam ≠ 0 ∧ ∀ ℓ ∈ lam, 2 ≤ ℓ :=
  by rfl

/-- The finite set `J` of distinct cycle lengths occurring in `lam`. -/
def cycleLengths (lam : Multiset ℕ) : Finset ℕ :=
  lam.toFinset

/-- Unfolding lemma for `cycleLengths`. -/
theorem cycleLengths_def (lam : Multiset ℕ) : cycleLengths lam = lam.toFinset :=
  by rfl

@[simp, grind =]
theorem mem_cycleLengths_iff {lam : Multiset ℕ} {ℓ : ℕ} :
    ℓ ∈ cycleLengths lam ↔ ℓ ∈ lam :=
  Multiset.mem_toFinset

/-- The generator support size `b = ∑ i, λ_i`. -/
def supportSize (lam : Multiset ℕ) : ℕ :=
  lam.sum

/-- Unfolding lemma for `supportSize`. -/
theorem supportSize_def (lam : Multiset ℕ) : supportSize lam = lam.sum :=
  by rfl

/-- The number `h` of nontrivial cycles in `lam`. -/
def cycleCount (lam : Multiset ℕ) : ℕ :=
  lam.card

/-- Unfolding lemma for `cycleCount`. -/
theorem cycleCount_def (lam : Multiset ℕ) : cycleCount lam = lam.card :=
  by rfl

/-- The transposition length `d = b - h = ∑_{ℓ ∈ J} (ℓ - 1) m_ℓ` of `lam`. -/
def cycleTypeDefect (lam : Multiset ℕ) : ℕ :=
  lam.sum - lam.card

/-- Unfolding lemma for `cycleTypeDefect`. -/
theorem cycleTypeDefect_def (lam : Multiset ℕ) : cycleTypeDefect lam = lam.sum - lam.card :=
  by rfl

theorem supportSize_eq_sum (lam : Multiset ℕ) :
    supportSize lam = ∑ ℓ ∈ cycleLengths lam, ℓ * lam.count ℓ := by
  rw [supportSize_def, cycleLengths_def]
  induction lam using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : a ∈ s
    · rw [Multiset.sum_cons, Multiset.toFinset_cons,
        insert_eq_of_mem (Multiset.mem_toFinset.mpr ha), ih]
      have h1 := Finset.add_sum_erase s.toFinset (fun x ↦ x * s.count x)
        (Multiset.mem_toFinset.mpr ha)
      have h2 := Finset.add_sum_erase s.toFinset (fun x ↦ x * (a ::ₘ s).count x)
        (Multiset.mem_toFinset.mpr ha)
      have hrest : ∑ x ∈ s.toFinset.erase a, x * (a ::ₘ s).count x =
          ∑ x ∈ s.toFinset.erase a, x * s.count x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Multiset.count_cons_of_ne (ne_of_mem_erase hx)]
      rw [← h1, ← h2, hrest, Multiset.count_cons_self]
      ring
    · rw [Multiset.sum_cons, Multiset.toFinset_cons,
        Finset.sum_insert (mt Multiset.mem_toFinset.mp ha), ih, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr ha, zero_add, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxa : x ≠ a := fun h ↦ ha (h ▸ Multiset.mem_toFinset.mp hx)
      rw [Multiset.count_cons_of_ne hxa]

theorem cycleCount_eq_sum (lam : Multiset ℕ) :
    cycleCount lam = ∑ ℓ ∈ cycleLengths lam, lam.count ℓ := by
  rw [cycleCount_def, cycleLengths_def]
  induction lam using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : a ∈ s
    · rw [Multiset.card_cons, Multiset.toFinset_cons,
        insert_eq_of_mem (Multiset.mem_toFinset.mpr ha), ih]
      have h1 := Finset.add_sum_erase s.toFinset (fun x ↦ s.count x)
        (Multiset.mem_toFinset.mpr ha)
      have h2 := Finset.add_sum_erase s.toFinset (fun x ↦ (a ::ₘ s).count x)
        (Multiset.mem_toFinset.mpr ha)
      have hrest : ∑ x ∈ s.toFinset.erase a, (a ::ₘ s).count x =
          ∑ x ∈ s.toFinset.erase a, s.count x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Multiset.count_cons_of_ne (ne_of_mem_erase hx)]
      rw [← h1, ← h2, hrest, Multiset.count_cons_self]
      ring
    · rw [Multiset.card_cons, Multiset.toFinset_cons,
        Finset.sum_insert (mt Multiset.mem_toFinset.mp ha), ih, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr ha, zero_add, add_comm 1]
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxa : x ≠ a := fun h ↦ ha (h ▸ Multiset.mem_toFinset.mp hx)
      rw [Multiset.count_cons_of_ne hxa]

theorem cycleCount_le_supportSize_of_one_le {lam : Multiset ℕ} (h : ∀ ℓ ∈ lam, 1 ≤ ℓ) :
    cycleCount lam ≤ supportSize lam := by
  rw [cycleCount_def, supportSize_def]
  induction lam using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 1 ≤ a := h a (Multiset.mem_cons_self a s)
    have hs := ih fun ℓ hℓ ↦ h ℓ (Multiset.mem_cons_of_mem hℓ)
    rw [Multiset.card_cons, Multiset.sum_cons]
    omega

theorem cycleCount_le_supportSize_of_nontrivial {lam : Multiset ℕ} (h : IsNontrivialCycleType lam) :
    2 * cycleCount lam ≤ supportSize lam := by
  rw [cycleCount_eq_sum, supportSize_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
  have h2 : 2 ≤ ℓ := h.2 ℓ (mem_cycleLengths_iff.mp hℓ)
  exact Nat.mul_le_mul_right _ h2

theorem supportSize_ge_two_of_nontrivial {lam : Multiset ℕ} (h : IsNontrivialCycleType lam) :
    2 ≤ supportSize lam := by
  have hne : (0 : ℕ) < cycleCount lam := Multiset.card_pos.mpr h.1
  have hle := cycleCount_le_supportSize_of_nontrivial h
  omega

theorem cycleTypeDefect_pos_of_nontrivial {lam : Multiset ℕ} (h : IsNontrivialCycleType lam) :
    0 < cycleTypeDefect lam := by
  have hne : (0 : ℕ) < cycleCount lam := Multiset.card_pos.mpr h.1
  have hle := cycleCount_le_supportSize_of_nontrivial h
  rw [cycleTypeDefect_def, ← supportSize_def, ← cycleCount_def]
  omega

theorem cycleTypeDefect_eq_sum_map {lam : Multiset ℕ} (h : ∀ ℓ ∈ lam, 1 ≤ ℓ) :
    cycleTypeDefect lam = (lam.map (· - 1)).sum := by
  rw [cycleTypeDefect_def]
  induction lam using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 1 ≤ a := h a (Multiset.mem_cons_self a s)
    have hs : ∀ ℓ ∈ s, 1 ≤ ℓ := fun ℓ hℓ ↦ h ℓ (Multiset.mem_cons_of_mem hℓ)
    have hcard : s.card ≤ s.sum := cycleCount_le_supportSize_of_one_le hs
    have h1 := ih hs
    rw [Multiset.sum_cons, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    omega

theorem cycleTypeDefect_eq_sum {lam : Multiset ℕ} (h : ∀ ℓ ∈ lam, 1 ≤ ℓ) :
    cycleTypeDefect lam = ∑ ℓ ∈ cycleLengths lam, (ℓ - 1) * lam.count ℓ := by
  have hle : cycleCount lam ≤ supportSize lam := cycleCount_le_supportSize_of_one_le h
  have hadd : cycleTypeDefect lam + cycleCount lam = supportSize lam := by
    rw [cycleTypeDefect_def, ← supportSize_def, ← cycleCount_def]
    exact Nat.sub_add_cancel hle
  have hsum : (∑ ℓ ∈ cycleLengths lam, (ℓ - 1) * lam.count ℓ) + cycleCount lam =
      supportSize lam := by
    rw [cycleCount_eq_sum, supportSize_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have h1 : 1 ≤ ℓ := h ℓ (mem_cycleLengths_iff.mp hℓ)
    calc
      (ℓ - 1) * lam.count ℓ + lam.count ℓ = (ℓ - 1 + 1) * lam.count ℓ := by ring
      _ = ℓ * lam.count ℓ := by rw [Nat.sub_add_cancel h1]
  omega

/-- The conjugacy class `\mathcal{C}_{\lambda, n}` of permutations in `Perm (Fin n)` of cycle
type `lam`. -/
def cycleClass (lam : Multiset ℕ) (n : ℕ) : Set (Perm (Fin n)) :=
  {g : Perm (Fin n) | g.cycleType = lam}

/-- Unfolding lemma for `cycleClass`. -/
theorem cycleClass_def (lam : Multiset ℕ) (n : ℕ) :
    cycleClass lam n = {g : Perm (Fin n) | g.cycleType = lam} :=
  by rfl

@[simp, grind =]
theorem mem_cycleClass_iff {lam : Multiset ℕ} {n : ℕ} {g : Perm (Fin n)} :
    g ∈ cycleClass lam n ↔ g.cycleType = lam :=
  by rfl

theorem inv_mem_cycleClass {lam : Multiset ℕ} {n : ℕ} {g : Perm (Fin n)}
    (hg : g ∈ cycleClass lam n) : g⁻¹ ∈ cycleClass lam n := by
  simpa [cycleClass_def] using hg

theorem conj_mem_cycleClass {lam : Multiset ℕ} {n : ℕ} {g π : Perm (Fin n)}
    (hg : g ∈ cycleClass lam n) : π * g * π⁻¹ ∈ cycleClass lam n := by
  simpa [cycleClass_def] using hg

/-- The cycle class `cycleClass lam n` of a nontrivial cycle type is nonempty iff
`supportSize lam ≤ n`. -/
theorem cycleClass_nonempty_iff {lam : Multiset ℕ} {n : ℕ} (hlam : IsNontrivialCycleType lam) :
    (cycleClass lam n).Nonempty ↔ supportSize lam ≤ n := by
  change (∃ g : Perm (Fin n), g.cycleType = lam) ↔ supportSize lam ≤ n
  rw [Equiv.Perm.exists_with_cycleType_iff, Fintype.card_fin, supportSize_def]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hlam.2⟩⟩

/-- Every permutation in `cycleClass lam n` has sign `(-1) ^ cycleTypeDefect lam`. -/
theorem sign_eq_of_mem_cycleClass {lam : Multiset ℕ} {n : ℕ} {g : Perm (Fin n)}
    (hg : g ∈ cycleClass lam n) :
    Perm.sign g = (-1 : ℤˣ) ^ cycleTypeDefect lam := by
  have h1 : ∀ ℓ ∈ lam, 1 ≤ ℓ := fun ℓ hℓ ↦
    Nat.le_of_lt (Equiv.Perm.two_le_of_mem_cycleType ((mem_cycleClass_iff.mp hg).symm ▸ hℓ))
  have hle : lam.card ≤ lam.sum := cycleCount_le_supportSize_of_one_le h1
  rw [sign_of_cycleType, mem_cycleClass_iff.mp hg, cycleTypeDefect_def]
  have heq : lam.sum + lam.card = (lam.sum - lam.card) + 2 * lam.card := by omega
  rw [heq, pow_add, pow_mul, show ((-1 : ℤˣ) ^ 2) = 1 by decide, one_pow, mul_one]

/-- The union `\bigcup_{\lambda \in \Lambda} \cc_{\lambda, n}` of conjugacy classes indexed by
`Λ : Finset (Multiset ℕ)`. -/
def unionCycleClass (Λ : Finset (Multiset ℕ)) (n : ℕ) : Set (Perm (Fin n)) :=
  ⋃ lam ∈ Λ, cycleClass lam n

/-- Unfolding lemma for `unionCycleClass`. -/
theorem unionCycleClass_def (Λ : Finset (Multiset ℕ)) (n : ℕ) :
    unionCycleClass Λ n = ⋃ lam ∈ Λ, cycleClass lam n :=
  by rfl

@[simp, grind =]
theorem mem_unionCycleClass_iff {Λ : Finset (Multiset ℕ)} {n : ℕ} {g : Perm (Fin n)} :
    g ∈ unionCycleClass Λ n ↔ ∃ lam ∈ Λ, g.cycleType = lam := by
  simp [unionCycleClass_def, mem_cycleClass_iff]

theorem inv_mem_unionCycleClass {Λ : Finset (Multiset ℕ)} {n : ℕ} {g : Perm (Fin n)}
    (hg : g ∈ unionCycleClass Λ n) : g⁻¹ ∈ unionCycleClass Λ n := by
  simpa [mem_unionCycleClass_iff] using hg

theorem conj_mem_unionCycleClass {Λ : Finset (Multiset ℕ)} {n : ℕ} {g π : Perm (Fin n)}
    (hg : g ∈ unionCycleClass Λ n) : π * g * π⁻¹ ∈ unionCycleClass Λ n := by
  simpa [mem_unionCycleClass_iff] using hg

end CycleTypes

/-! ### 3. Subgroups Generated by Conjugacy Classes (`G_n = S_n` or `A_n`) -/

section GeneratedSubgroups

private lemma closure_normal_of_conj_invariant {G : Type*} [Group G] {S : Set G}
    (hconj : ∀ π g, g ∈ S → π * g * π⁻¹ ∈ S) : (Subgroup.closure S).Normal where
  conj_mem g hg π := by
    refine Subgroup.closure_induction (fun x hx ↦ Subgroup.subset_closure (hconj π x hx))
      (by simp) (fun x y _ _ hx hy ↦ ?_) (fun x _ hx ↦ ?_) hg
    · simpa [mul_assoc] using Subgroup.mul_mem _ hx hy
    · simpa [mul_assoc] using Subgroup.inv_mem _ hx

private lemma conj_swap_eq {α : Type*} [DecidableEq α] (g : Perm α) (a b : α) :
    g * Equiv.swap a b * g⁻¹ = Equiv.swap (g a) (g b) := by
  ext z
  simp only [Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 <;> simp_all [g.injective.eq_iff, eq_comm]

theorem alternatingGroup_le_closure_of_cycleClass {lam : Multiset ℕ} {n : ℕ}
    (hlam : IsNontrivialCycleType lam) (hn : supportSize lam + 1 ≤ n)
    {S : Set (Perm (Fin n))} (hS_conj : ∀ π g, g ∈ S → π * g * π⁻¹ ∈ S)
    (hsub : cycleClass lam n ⊆ S) :
    alternatingGroup (Fin n) ≤ Subgroup.closure S := by
  have hnorm : (Subgroup.closure S).Normal := closure_normal_of_conj_invariant hS_conj
  have hn' : supportSize lam ≤ n := by omega
  obtain ⟨g, hg⟩ := (cycleClass_nonempty_iff hlam).mpr hn'
  have hg_ne : g ≠ 1 := by
    rw [ne_eq, ← Equiv.Perm.cycleType_eq_zero, mem_cycleClass_iff.mp hg]
    exact hlam.1
  obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr (mt Perm.support_eq_empty_iff.mp hg_ne)
  have hcard_supp : #g.support = supportSize lam := by
    rw [← Perm.sum_cycleType, mem_cycleClass_iff.mp hg, supportSize_def]
  have hnot_univ : g.support ≠ Finset.univ := by
    intro h
    have h1 := congrArg Finset.card h
    rw [hcard_supp, Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin n, x₀ ∉ g.support := by
    by_contra! hall
    exact hnot_univ (Finset.eq_univ_iff_forall.mpr hall)
  have hx₀_fix : g x₀ = x₀ := Perm.notMem_support.mp hx₀
  have hxy : x₀ ≠ y := fun h ↦ hx₀ (h ▸ hy)
  have hygy : y ≠ g y := (Perm.mem_support.mp hy).symm
  have hgy_supp : g y ∈ g.support := Perm.mem_support.mpr (by
    intro h
    exact hygy (g.injective h).symm)
  have hx₀gy : x₀ ≠ g y := fun h ↦ hx₀ (h ▸ hgy_supp)
  let τ : Perm (Fin n) := Equiv.swap x₀ y
  let c : Perm (Fin n) := (τ * g * τ⁻¹) * g⁻¹
  have hc_mem : c ∈ Subgroup.closure S := by
    refine Subgroup.mul_mem _ (Subgroup.subset_closure (hsub (conj_mem_cycleClass hg)))
      (Subgroup.subset_closure (hsub (inv_mem_cycleClass hg)))
  have hc_eq : c = Equiv.swap x₀ y * Equiv.swap x₀ (g y) := by
    have h1 : g * τ⁻¹ * g⁻¹ = Equiv.swap (g x₀) (g y) := by
      simpa [τ] using conj_swap_eq g x₀ y
    calc
      c = τ * (g * τ⁻¹ * g⁻¹) := by dsimp only [c]; group
      _ = Equiv.swap x₀ y * Equiv.swap (g x₀) (g y) := by rw [h1]
      _ = Equiv.swap x₀ y * Equiv.swap x₀ (g y) := by rw [hx₀_fix]
  have hc_three : c.IsThreeCycle := by
    rw [hc_eq]
    exact Equiv.Perm.isThreeCycle_swap_mul_swap_same hxy hx₀gy hygy
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro σ hσ
  have hconj : IsConj c σ :=
    Equiv.Perm.isConj_iff_cycleType_eq.mpr (hc_three.cycleType.trans hσ.cycleType.symm)
  obtain ⟨π, hπ⟩ := isConj_iff.mp hconj
  rw [← hπ]
  exact hnorm.conj_mem c hc_mem π

private lemma closure_eq_top_of_alternating_le_of_notMem {n : ℕ} [Nontrivial (Fin n)]
    {H : Subgroup (Perm (Fin n))} (halt : alternatingGroup (Fin n) ≤ H)
    {g : Perm (Fin n)} (hgH : g ∈ H) (hgA : g ∉ alternatingGroup (Fin n)) : H = ⊤ := by
  have hmul : (alternatingGroup (Fin n)).relIndex H * H.index =
      (alternatingGroup (Fin n)).index := Subgroup.relIndex_mul_index halt
  rw [alternatingGroup.index_eq_two] at hmul
  have hdvd : H.index ∣ 2 := ⟨(alternatingGroup (Fin n)).relIndex H, by linarith⟩
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact Subgroup.index_eq_one.mp h1
  · exfalso
    rw [h2] at hmul
    have hrel : (alternatingGroup (Fin n)).relIndex H = 1 := by omega
    have hle : H ≤ alternatingGroup (Fin n) := Subgroup.relIndex_eq_one.mp hrel
    exact hgA (hle hgH)

/-- For `n ≥ supportSize lam + 1` and `Even (cycleTypeDefect lam)`, the conjugacy class
`cycleClass lam n` generates `alternatingGroup (Fin n)`. -/
theorem closure_cycleClass_eq_alternating {lam : Multiset ℕ} {n : ℕ}
    (hlam : IsNontrivialCycleType lam) (hn : supportSize lam + 1 ≤ n)
    (heven : Even (cycleTypeDefect lam)) :
    Subgroup.closure (cycleClass lam n) = alternatingGroup (Fin n) := by
  refine le_antisymm ?_ (alternatingGroup_le_closure_of_cycleClass hlam hn
    (fun _ _ hg ↦ conj_mem_cycleClass hg) Set.Subset.rfl)
  rw [Subgroup.closure_le]
  intro g hg
  rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup, sign_eq_of_mem_cycleClass hg]
  exact heven.neg_one_pow

/-- For `n ≥ supportSize lam + 1` and `Odd (cycleTypeDefect lam)`, the conjugacy class
`cycleClass lam n` generates all of `Perm (Fin n)`. -/
theorem closure_cycleClass_eq_top {lam : Multiset ℕ} {n : ℕ}
    (hlam : IsNontrivialCycleType lam) (hn : supportSize lam + 1 ≤ n)
    (hodd : Odd (cycleTypeDefect lam)) :
    Subgroup.closure (cycleClass lam n) = ⊤ := by
  have hb2 : 2 ≤ supportSize lam := supportSize_ge_two_of_nontrivial hlam
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let H := Subgroup.closure (cycleClass lam n)
  have halt_le : alternatingGroup (Fin n) ≤ H :=
    alternatingGroup_le_closure_of_cycleClass hlam hn
      (fun _ _ hg ↦ conj_mem_cycleClass hg) Set.Subset.rfl
  have hn' : supportSize lam ≤ n := by omega
  obtain ⟨g, hg⟩ := (cycleClass_nonempty_iff hlam).mpr hn'
  have hg_mem : g ∈ H := Subgroup.subset_closure hg
  have hg_not_alt : g ∉ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup, sign_eq_of_mem_cycleClass hg, hodd.neg_one_pow]
    decide
  exact closure_eq_top_of_alternating_le_of_notMem halt_le hg_mem hg_not_alt

/-- If every cycle type in a nonempty finite family `Λ` is nontrivial with even defect and some
`lam ∈ Λ` satisfies `supportSize lam + 1 ≤ n`, then `unionCycleClass Λ n` generates
`alternatingGroup (Fin n)`. -/
theorem closure_unionCycleClass_eq_alternating {Λ : Finset (Multiset ℕ)} {n : ℕ}
    (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam)
    (heven : ∀ lam ∈ Λ, Even (cycleTypeDefect lam))
    (hex : ∃ lam ∈ Λ, supportSize lam + 1 ≤ n) :
    Subgroup.closure (unionCycleClass Λ n) = alternatingGroup (Fin n) := by
  obtain ⟨lam, hlam_mem, hn⟩ := hex
  refine le_antisymm ?_ (alternatingGroup_le_closure_of_cycleClass (hΛ lam hlam_mem) hn
    (fun _ _ hg ↦ conj_mem_unionCycleClass hg)
    (Set.subset_biUnion_of_mem (u := fun l ↦ cycleClass l n) hlam_mem))
  rw [Subgroup.closure_le]
  intro g hg
  rw [mem_unionCycleClass_iff] at hg
  obtain ⟨l, hl_mem, hl_eq⟩ := hg
  rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup, sign_eq_of_mem_cycleClass hl_eq]
  exact (heven l hl_mem).neg_one_pow

/-- If a finite family `Λ` of nontrivial cycle types contains one with `supportSize lam + 1 ≤ n`
and one (possibly different) with `Odd (cycleTypeDefect lam')` and `supportSize lam' ≤ n`, then
`unionCycleClass Λ n` generates `Perm (Fin n)`. -/
theorem closure_unionCycleClass_eq_top {Λ : Finset (Multiset ℕ)} {n : ℕ}
    (hΛ : ∀ lam ∈ Λ, IsNontrivialCycleType lam)
    (hex : ∃ lam ∈ Λ, supportSize lam + 1 ≤ n)
    (hodd : ∃ lam' ∈ Λ, Odd (cycleTypeDefect lam') ∧ supportSize lam' ≤ n) :
    Subgroup.closure (unionCycleClass Λ n) = ⊤ := by
  obtain ⟨lam, hlam_mem, hn⟩ := hex
  obtain ⟨lam', hlam'_mem, hlam'_odd, hn'⟩ := hodd
  have hb2 : 2 ≤ supportSize lam := supportSize_ge_two_of_nontrivial (hΛ lam hlam_mem)
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let H := Subgroup.closure (unionCycleClass Λ n)
  have halt_le : alternatingGroup (Fin n) ≤ H :=
    alternatingGroup_le_closure_of_cycleClass (hΛ lam hlam_mem) hn
      (fun _ _ hg ↦ conj_mem_unionCycleClass hg)
      (Set.subset_biUnion_of_mem (u := fun l ↦ cycleClass l n) hlam_mem)
  obtain ⟨g, hg⟩ := (cycleClass_nonempty_iff (hΛ lam' hlam'_mem)).mpr hn'
  have hg_mem : g ∈ H := Subgroup.subset_closure (mem_unionCycleClass_iff.mpr ⟨lam', hlam'_mem, hg⟩)
  have hg_not_alt : g ∉ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup, sign_eq_of_mem_cycleClass hg, hlam'_odd.neg_one_pow]
    decide
  exact closure_eq_top_of_alternating_le_of_notMem halt_le hg_mem hg_not_alt

end GeneratedSubgroups

/-! ### 4. Cayley Graphs, Word Lengths, and Diameters -/

section CayleyDiameters

variable {G H : Type*} [Group G] [Group H]

/-- The subset of `Subgroup.closure S` corresponding to the generators `S : Set G`. -/
def subgroupGen (S : Set G) : Set (Subgroup.closure S) :=
  {x : Subgroup.closure S | (x : G) ∈ S}

/-- Unfolding lemma for `subgroupGen`. -/
theorem subgroupGen_def (S : Set G) :
    subgroupGen S = {x : Subgroup.closure S | (x : G) ∈ S} :=
  by rfl

@[simp, grind =]
theorem mem_subgroupGen_iff {S : Set G} {x : Subgroup.closure S} :
    x ∈ subgroupGen S ↔ (x : G) ∈ S :=
  by rfl

/-- The subset `subgroupGen S` generates all of `Subgroup.closure S`. -/
theorem closure_subgroupGen_eq_top (S : Set G) : Subgroup.closure (subgroupGen S) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  rintro ⟨g, hg⟩
  have hle : Subgroup.closure S ≤ (Subgroup.closure (subgroupGen S)).map
      (Subgroup.closure S).subtype := by
    rw [Subgroup.closure_le]
    intro s hs
    exact ⟨⟨s, Subgroup.subset_closure hs⟩, Subgroup.subset_closure hs, rfl⟩
  obtain ⟨⟨y, hy⟩, hy_mem, hy_eq⟩ := hle hg
  dsimp only [Subgroup.coe_subtype] at hy_eq
  have heq : (⟨g, hg⟩ : Subgroup.closure S) = ⟨y, hy⟩ := Subtype.ext hy_eq.symm
  rwa [heq]

/-- The undirected Cayley graph of the subgroup `Subgroup.closure S` with generating set `S`. -/
def cayleyGraph (S : Set G) : SimpleGraph (Subgroup.closure S) :=
  SimpleGraph.mulCayley (subgroupGen S)

/-- Unfolding lemma for `cayleyGraph`. -/
theorem cayleyGraph_def (S : Set G) :
    cayleyGraph S = SimpleGraph.mulCayley (subgroupGen S) :=
  by rfl

/-- The Cayley graph `cayleyGraph S` on `Subgroup.closure S` is always connected. -/
theorem connected_cayleyGraph (S : Set G) : (cayleyGraph S).Connected :=
  SimpleGraph.mulCayley_connected_iff.mpr (closure_subgroupGen_eq_top S)

/-- The word length `L(g)` of an element `g` of `Subgroup.closure S`, realized as shortest-path
distance from `1` in `cayleyGraph S`. -/
noncomputable def wordLength (S : Set G) (g : Subgroup.closure S) : ℕ :=
  (cayleyGraph S).dist 1 g

/-- Unfolding lemma for `wordLength`. -/
theorem wordLength_def (S : Set G) (g : Subgroup.closure S) :
    wordLength S g = (cayleyGraph S).dist 1 g :=
  by rfl

/-- The diameter `D(S)` of the Cayley graph `cayleyGraph S` of `Subgroup.closure S`. -/
noncomputable def cayleyDiam (S : Set G) : ℕ :=
  (cayleyGraph S).diam

/-- Unfolding lemma for `cayleyDiam`. -/
theorem cayleyDiam_def (S : Set G) : cayleyDiam S = (cayleyGraph S).diam :=
  by rfl

/-- When `Subgroup.closure S` is finite, `cayleyGraph S` has finite extended diameter. -/
theorem ediam_cayleyGraph_ne_top (S : Set G) [Finite (Subgroup.closure S)] :
    (cayleyGraph S).ediam ≠ ⊤ :=
  SimpleGraph.connected_iff_ediam_ne_top.mp (connected_cayleyGraph S)

/-- Every element of a finite subgroup `Subgroup.closure S` has word length at most
`cayleyDiam S`. -/
theorem wordLength_le_cayleyDiam (S : Set G) [Finite (Subgroup.closure S)]
    (g : Subgroup.closure S) : wordLength S g ≤ cayleyDiam S :=
  SimpleGraph.dist_le_diam (ediam_cayleyGraph_ne_top S)

/-- Some element of `Subgroup.closure S` achieves `wordLength S g = cayleyDiam S`. -/
theorem exists_wordLength_eq_cayleyDiam (S : Set G) :
    ∃ g : Subgroup.closure S, wordLength S g = cayleyDiam S := by
  obtain ⟨u, v, huv⟩ := SimpleGraph.exists_dist_eq_diam (G := cayleyGraph S)
  let φ : cayleyGraph S ≃g cayleyGraph S := SimpleGraph.mulCayleyLeftIso (subgroupGen S) u⁻¹
  have he : (cayleyGraph S).edist 1 (u⁻¹ * v) = (cayleyGraph S).edist u v := by
    have h1 : φ u = 1 := by
      change (u⁻¹ * u : Subgroup.closure S) = 1
      exact inv_mul_cancel u
    have h2 : φ v = u⁻¹ * v := rfl
    rw [← h1, ← h2, φ.edist_eq]
  have hd : (cayleyGraph S).dist 1 (u⁻¹ * v) = (cayleyGraph S).dist u v := by
    have hr1 : (cayleyGraph S).Reachable 1 (u⁻¹ * v) := connected_cayleyGraph S _ _
    have hr2 : (cayleyGraph S).Reachable u v := connected_cayleyGraph S _ _
    have hcast : (((cayleyGraph S).dist 1 (u⁻¹ * v) : ℕ) : ℕ∞) =
        (((cayleyGraph S).dist u v : ℕ) : ℕ∞) := by
      rw [hr1.coe_dist_eq_edist, hr2.coe_dist_eq_edist, he]
    exact Nat.cast_injective hcast
  exact ⟨u⁻¹ * v, by rw [wordLength_def, hd, huv, cayleyDiam_def]⟩

/-- For finite `Subgroup.closure S`, `cayleyDiam S ≤ k` iff every element has
`wordLength S g ≤ k`. -/
theorem cayleyDiam_le_iff (S : Set G) [Finite (Subgroup.closure S)] {k : ℕ} :
    cayleyDiam S ≤ k ↔ ∀ g : Subgroup.closure S, wordLength S g ≤ k := by
  refine ⟨fun h g ↦ (wordLength_le_cayleyDiam S g).trans h, fun h ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_wordLength_eq_cayleyDiam S
  exact hg ▸ h g

private lemma walk_exists_list_of_symm {S : Set G} (hS : ∀ s ∈ S, s⁻¹ ∈ S) :
    ∀ {u v : Subgroup.closure S} (p : (cayleyGraph S).Walk u v),
      ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ (u : G) * l.prod = v ∧ l.length = p.length
  | u, _, .nil => ⟨[], by simp⟩
  | u, v, .cons (v := w) hadj q => by
    obtain ⟨l, hl, hprod, hlen⟩ := walk_exists_list_of_symm hS q
    have huw : (u⁻¹ * w : G) ∈ S := by
      rcases (SimpleGraph.mulCayley_adj (subgroupGen S) u w).mp hadj with ⟨_, h1 | h2⟩
      · exact h1
      · have hinv : ((w⁻¹ * u : Subgroup.closure S)⁻¹ : Subgroup.closure S) = u⁻¹ * w := by group
        simpa [← hinv] using hS _ h2
    refine ⟨(u⁻¹ * w : G) :: l, fun s hs ↦ ?_, ?_, by simp [hlen]⟩
    · rcases List.mem_cons.mp hs with rfl | hs'
      · exact huw
      · exact hl s hs'
    · rw [List.prod_cons, ← mul_assoc, ← hprod]
      simp

private lemma dist_le_length_of_list {S : Set G} :
    ∀ (l : List G) {u v : Subgroup.closure S},
      (∀ s ∈ l, s ∈ S) → (u : G) * l.prod = v → (cayleyGraph S).dist u v ≤ l.length
  | [], u, v, _, huv => by
    have heq : u = v := Subtype.ext (by simpa using huv)
    subst heq
    simp
  | s :: ls, u, v, hmem, huv => by
    have hs : s ∈ S := hmem s List.mem_cons_self
    let w : Subgroup.closure S := u * ⟨s, Subgroup.subset_closure hs⟩
    have hwv : (w : G) * ls.prod = v := by
      simpa [w, mul_assoc, List.prod_cons] using huv
    have ih := dist_le_length_of_list ls (u := w) (v := v)
      (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)) hwv
    have huw : (cayleyGraph S).dist u w ≤ 1 := by
      by_cases heq : u = w
      · rw [← heq, SimpleGraph.dist_self]
        omega
      · have hadj : (cayleyGraph S).Adj u w := by
          refine (SimpleGraph.mulCayley_adj (subgroupGen S) u w).mpr ⟨heq, Or.inl ?_⟩
          have : (u⁻¹ * w : G) = s := by simp [w]
          simpa [mem_subgroupGen_iff] using this ▸ hs
        exact (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le
    have htri : (cayleyGraph S).dist u v ≤ (cayleyGraph S).dist u w + (cayleyGraph S).dist w v :=
      (connected_cayleyGraph S).dist_triangle
    simp only [List.length_cons]
    omega

/-- For a symmetric generating set `S` (`∀ s ∈ S, s⁻¹ ∈ S`), `wordLength S g ≤ k` holds if and
only if `(g : G)` is the product of at most `k` elements from `S`. -/
theorem wordLength_le_iff_exists_list {S : Set G} (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (g : Subgroup.closure S) (k : ℕ) :
    wordLength S g ≤ k ↔
      ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.prod = (g : G) ∧ l.length ≤ k := by
  constructor
  · intro hk
    obtain ⟨p, hp⟩ := (connected_cayleyGraph S).exists_walk_length_eq_dist 1 g
    obtain ⟨l, hl, hprod, hlen⟩ := walk_exists_list_of_symm hS p
    refine ⟨l, hl, by simpa using hprod, ?_⟩
    rw [hlen, hp]
    exact hk
  · rintro ⟨l, hl, hprod, hlen⟩
    have hdist := dist_le_length_of_list l (u := (1 : Subgroup.closure S)) (v := g) hl
      (by simpa using hprod)
    exact hdist.trans hlen

/-- The identity element has word length `0`. -/
@[simp]
theorem wordLength_one (S : Set G) : wordLength S 1 = 0 := by
  simp [wordLength_def]

/-- An element of `Subgroup.closure S` has word length `0` iff it equals `1`. -/
@[simp]
theorem wordLength_eq_zero_iff (S : Set G) (g : Subgroup.closure S) :
    wordLength S g = 0 ↔ g = 1 := by
  rw [wordLength_def, (connected_cayleyGraph S 1 g).dist_eq_zero_iff, eq_comm]

/-- For a symmetric generating set `S`, word length is invariant under inversion. -/
theorem wordLength_inv {S : Set G} (hS : ∀ s ∈ S, s⁻¹ ∈ S) (g : Subgroup.closure S) :
    wordLength S g⁻¹ = wordLength S g := by
  have hle : ∀ x : Subgroup.closure S, wordLength S x⁻¹ ≤ wordLength S x := fun x ↦ by
    obtain ⟨l, hl, hprod, hlen⟩ := (wordLength_le_iff_exists_list hS x _).mp le_rfl
    refine (wordLength_le_iff_exists_list hS x⁻¹ _).mpr
      ⟨(l.map Inv.inv).reverse, ?_, ?_, by simpa using hlen⟩
    · intro s hs
      simp only [List.mem_reverse, List.mem_map] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      exact hS t (hl t ht)
    · rw [← List.prod_inv_reverse, hprod]
      rfl
  exact le_antisymm (hle g) (by simpa using hle g⁻¹)

/-- For a symmetric generating set `S`, word length is subadditive under multiplication. -/
theorem wordLength_mul_le {S : Set G} (hS : ∀ s ∈ S, s⁻¹ ∈ S) (g h : Subgroup.closure S) :
    wordLength S (g * h) ≤ wordLength S g + wordLength S h := by
  obtain ⟨lg, hlg, hpg, hng⟩ := (wordLength_le_iff_exists_list hS g _).mp le_rfl
  obtain ⟨lh, hlh, hph, hnh⟩ := (wordLength_le_iff_exists_list hS h _).mp le_rfl
  refine (wordLength_le_iff_exists_list hS (g * h) _).mpr ⟨lg ++ lh, ?_, ?_, ?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hlg s hs
    · exact hlh s hs
  · rw [List.prod_append, hpg, hph]; rfl
  · rw [List.length_append]; omega

/-- For a finite generated subgroup, `cayleyDiam S` equals `max_{g ∈ ⟨S⟩} wordLength S g`. -/
theorem cayleyDiam_eq_sup_wordLength (S : Set G) [Fintype (Subgroup.closure S)] :
    cayleyDiam S = Finset.univ.sup (wordLength S) := by
  apply le_antisymm
  · obtain ⟨g, hg⟩ := exists_wordLength_eq_cayleyDiam S
    rw [← hg]
    exact Finset.le_sup (f := wordLength S) (Finset.mem_univ g)
  · exact Finset.sup_le fun g _ ↦ wordLength_le_cayleyDiam S g

/-- Conjugation / group isomorphism invariance of `cayleyDiam`. -/
theorem cayleyDiam_congr (φ : G ≃* H) {S : Set G} {T : Set H} (hST : φ '' S = T) :
    cayleyDiam S = cayleyDiam T := by
  have hcl : (Subgroup.closure S).map φ.toMonoidHom = Subgroup.closure T := by
    rw [MonoidHom.map_closure, MulEquiv.coe_toMonoidHom, hST]
  let eSub : Subgroup.closure S ≃* Subgroup.closure T :=
    (φ.subgroupMap (Subgroup.closure S)).trans (MulEquiv.subgroupCongr hcl)
  have heSub_val : ∀ x : Subgroup.closure S, (eSub x : H) = φ (x : G) := fun _ ↦ rfl
  let gIso : cayleyGraph S ≃g cayleyGraph T :=
    { toEquiv := eSub.toEquiv
      map_rel_iff' := by
        intro u v
        simp only [cayleyGraph_def, SimpleGraph.mulCayley_adj, mem_subgroupGen_iff]
        have hcoe : ∀ x : Subgroup.closure S, eSub.toEquiv x = eSub x := fun _ ↦ rfl
        have hmem : ∀ z : Subgroup.closure S, φ (z : G) ∈ T ↔ (z : G) ∈ S := fun z ↦
          ⟨fun h ↦ by obtain ⟨s, hs, hseq⟩ := hST ▸ h; exact φ.injective hseq ▸ hs,
           fun h ↦ hST ▸ ⟨_, h, rfl⟩⟩
        refine and_congr (eSub.toEquiv.apply_eq_iff_eq.not) (or_congr ?_ ?_)
        · rw [hcoe, hcoe, ← map_inv, ← map_mul, heSub_val]
          exact hmem _
        · rw [hcoe, hcoe, ← map_inv, ← map_mul, heSub_val]
          exact hmem _ }
  have hed : (cayleyGraph S).ediam = (cayleyGraph T).ediam := by
    apply le_antisymm
    · refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
      have heq := gIso.edist_eq u v
      rw [← heq]
      exact SimpleGraph.edist_le_ediam
    · refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
      have heq := gIso.symm.edist_eq u v
      rw [← heq]
      exact SimpleGraph.edist_le_ediam
  rw [cayleyDiam_def, cayleyDiam_def, SimpleGraph.diam, SimpleGraph.diam, hed]

/-- Relabelling invariance of `cayleyDiam` for permutation groups. -/
theorem cayleyDiam_permCongr {α β : Type*} (e : α ≃ β) {S : Set (Perm α)} {T : Set (Perm β)}
    (hST : (Equiv.permCongr e) '' S = T) :
    cayleyDiam S = cayleyDiam T :=
  cayleyDiam_congr (Equiv.permCongrHom e) hST

end CayleyDiameters

/-! ### 5. Orbit Count and Transposition Length (`\tau(g) = n - c(g)`) -/

section TranspositionLength

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Transposition length `\tau(g) = \sum (c - 1) = n - c(g)` of `g : Perm α`. -/
def permTranspositionLength (g : Perm α) : ℕ :=
  g.cycleType.sum - g.cycleType.card

/-- Unfolding lemma for `permTranspositionLength`. -/
theorem permTranspositionLength_def (g : Perm α) :
    permTranspositionLength g = g.cycleType.sum - g.cycleType.card :=
  by rfl

theorem permTranspositionLength_eq_sum_map (g : Perm α) :
    permTranspositionLength g = (g.cycleType.map (· - 1)).sum :=
  cycleTypeDefect_eq_sum_map fun _ hℓ ↦ Nat.le_of_lt (Equiv.Perm.two_le_of_mem_cycleType hℓ)

theorem permTranspositionLength_one : permTranspositionLength (1 : Perm α) = 0 := by
  simp [permTranspositionLength_def]

theorem permTranspositionLength_inv (g : Perm α) :
    permTranspositionLength g⁻¹ = permTranspositionLength g := by
  simp [permTranspositionLength_def]

theorem permTranspositionLength_conj (g π : Perm α) :
    permTranspositionLength (π * g * π⁻¹) = permTranspositionLength g := by
  simp [permTranspositionLength_def]

theorem permTranspositionLength_swap {x y : α} (hxy : x ≠ y) :
    permTranspositionLength (Equiv.swap x y) = 1 := by
  have hcyc : (Equiv.swap x y).cycleType = {2} :=
    Equiv.Perm.isSwap_iff_cycleType.mp ⟨x, y, hxy, rfl⟩
  simp [permTranspositionLength_def, hcyc]

/-- Fundamental cycle-count / transposition-length identity `c(g) + \tau(g) = |α|`. -/
theorem orbitCount_add_permTranspositionLength (g : Perm α) :
    TauCeti.orbitCount g + permTranspositionLength g = Fintype.card α := by
  rw [Equiv.Perm.orbitCount_eq_card_parts_partition, Equiv.Perm.card_parts_partition,
    ← Equiv.Perm.sum_cycleType, permTranspositionLength_def]
  have hle1 : g.cycleType.card ≤ g.cycleType.sum :=
    cycleCount_le_supportSize_of_one_le fun _ hℓ ↦
      Nat.le_of_lt (Equiv.Perm.two_le_of_mem_cycleType hℓ)
  have hle2 : g.cycleType.sum ≤ Fintype.card α := Equiv.Perm.sum_cycleType_le g
  omega

theorem permTranspositionLength_mul_swap_le (g : Perm α) (x y : α) :
    permTranspositionLength (g * Equiv.swap x y) ≤ permTranspositionLength g + 1 := by
  have h1 := orbitCount_add_permTranspositionLength g
  have h2 := orbitCount_add_permTranspositionLength (g * Equiv.swap x y)
  have h3 := g.orbitCount_le_orbitCount_mul_swap_add_one x y
  omega

theorem permTranspositionLength_list_prod_swap_le (g : Perm α) :
    ∀ l : List (Perm α), (∀ t ∈ l, t.IsSwap) →
      permTranspositionLength (g * l.prod) ≤ permTranspositionLength g + l.length
  | [], _ => by simp
  | t :: ts, ht => by
    obtain ⟨x, y, hxy, rfl⟩ := ht t List.mem_cons_self
    have ih := permTranspositionLength_list_prod_swap_le (g * Equiv.swap x y) ts
      (fun s hs ↦ ht s (List.mem_cons_of_mem _ hs))
    have hstep := permTranspositionLength_mul_swap_le g x y
    rw [List.prod_cons, ← mul_assoc, List.length_cons]
    omega

private lemma exists_swap_pairs_of_isCycle_aux :
    ∀ (n : ℕ) (c : Perm α), #c.support = n → c.IsCycle →
      ∃ l : List (α × α),
        l.length = #c.support - 1 ∧
        (∀ p ∈ l, p.1 ≠ p.2 ∧ p.1 ∈ c.support ∧ p.2 ∈ c.support) ∧
        (l.map fun p ↦ Equiv.swap p.1 p.2).prod = c ∧
        let H : SimpleGraph α := SimpleGraph.fromEdgeSet {e | ∃ p ∈ l, e = s(p.1, p.2)}
        ∀ u ∈ c.support, ∀ v ∈ c.support, H.Reachable u v := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c hcard hc
    obtain ⟨x, hx, _⟩ := id hc
    have hx_supp : x ∈ c.support := Perm.mem_support.mpr hx
    have hcx_supp : c x ∈ c.support := Perm.mem_support.mpr (by
      intro h; exact hx (c.injective h))
    have hxcx : x ≠ c x := hx.symm
    by_cases hccx : c (c x) = x
    · have hce : c = Equiv.swap x (c x) := hc.eq_swap_of_apply_apply_eq_self hx hccx
      refine ⟨[(x, c x)], ?_, ?_, ?_, ?_⟩
      · simp only [List.length_singleton]
        conv_rhs => rw [hce]
        rw [Equiv.Perm.card_support_swap hxcx]
      · intro p hp
        rcases List.mem_singleton.mp hp with rfl
        exact ⟨hxcx, hx_supp, hcx_supp⟩
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        exact hce.symm
      · dsimp only
        intro u hu v hv
        have hsupp : c.support = {x, c x} := by
          conv_lhs => rw [hce]
          exact Equiv.Perm.support_swap hxcx
        rw [hsupp] at hu hv
        have hadj : (SimpleGraph.fromEdgeSet {e | ∃ p ∈ [(x, c x)], e = s(p.1, p.2)}).Adj
            x (c x) := by
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨⟨(x, c x), List.mem_singleton.mpr rfl, rfl⟩, hxcx⟩
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact SimpleGraph.Reachable.refl _
          · rw [Finset.mem_singleton.mp hv']
            exact hadj.reachable
        · rw [Finset.mem_singleton.mp hu']
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact hadj.symm.reachable
          · rw [Finset.mem_singleton.mp hv']
    · let c' : Perm α := Equiv.swap x (c x) * c
      have hc' : c'.IsCycle := hc.swap_mul hx hccx
      have hsupp' : c'.support = c.support.erase x := by
        rw [Equiv.Perm.support_swap_mul_eq c x hccx, Finset.sdiff_singleton_eq_erase]
      have hcard' : #c'.support + 1 = #c.support := by
        rw [hsupp']
        exact Finset.card_erase_add_one hx_supp
      have hlt : #c'.support < n := by omega
      obtain ⟨l', hlen', hl', hprod', hconn'⟩ := ih #c'.support hlt c' rfl hc'
      refine ⟨(x, c x) :: l', ?_, ?_, ?_, ?_⟩
      · have h2 : 2 ≤ #c.support := hc.two_le_card_support
        simp only [List.length_cons, hlen']
        omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hxcx, hx_supp, hcx_supp⟩
        · obtain ⟨hne, h1, h2⟩ := hl' p hp'
          rw [hsupp'] at h1 h2
          exact ⟨hne, Finset.erase_subset _ _ h1, Finset.erase_subset _ _ h2⟩
      · rw [List.map_cons, List.prod_cons, hprod']
        dsimp only [c']
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      · dsimp only
        intro u hu v hv
        let H := SimpleGraph.fromEdgeSet {e | ∃ p ∈ (x, c x) :: l', e = s(p.1, p.2)}
        let H' := SimpleGraph.fromEdgeSet {e | ∃ p ∈ l', e = s(p.1, p.2)}
        have hle : H' ≤ H := SimpleGraph.fromEdgeSet_mono fun e ⟨p, hp, he⟩ ↦
          ⟨p, List.mem_cons_of_mem _ hp, he⟩
        have hadj : H.Adj x (c x) := by
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨⟨(x, c x), List.mem_cons_self, rfl⟩, hxcx⟩
        have hcx_supp' : c x ∈ c'.support := by
          rw [hsupp']
          exact Finset.mem_erase.mpr ⟨hxcx.symm, hcx_supp⟩
        have hreach_x : ∀ w ∈ c.support, H.Reachable x w := by
          intro w hw
          by_cases hwx : w = x
          · subst hwx; exact SimpleGraph.Reachable.refl _
          · have hw' : w ∈ c'.support := by
              rw [hsupp']
              exact Finset.mem_erase.mpr ⟨hwx, hw⟩
            exact hadj.reachable.trans ((hconn' (c x) hcx_supp' w hw').mono hle)
        exact (hreach_x u hu).symm.trans (hreach_x v hv)

/-- Every cycle `c : Perm α` expands into `#c.support - 1` transpositions supported in `c.support`
whose edge graph connects all of `c.support`. -/
theorem exists_swap_pairs_of_isCycle {c : Perm α} (hc : c.IsCycle) :
    ∃ l : List (α × α),
      l.length = #c.support - 1 ∧
      (∀ p ∈ l, p.1 ≠ p.2 ∧ p.1 ∈ c.support ∧ p.2 ∈ c.support) ∧
      (l.map fun p ↦ Equiv.swap p.1 p.2).prod = c ∧
      let H : SimpleGraph α := SimpleGraph.fromEdgeSet {e | ∃ p ∈ l, e = s(p.1, p.2)}
      ∀ u ∈ c.support, ∀ v ∈ c.support, H.Reachable u v :=
  exists_swap_pairs_of_isCycle_aux #c.support c rfl hc

/-- Every permutation `g : Perm α` can be factored into `permTranspositionLength g`
transpositions. -/
theorem exists_swap_list_eq_permTranspositionLength (g : Perm α) :
    ∃ l : List (Perm α), (∀ t ∈ l, t.IsSwap) ∧ l.prod = g ∧
      l.length = permTranspositionLength g := by
  obtain ⟨l, hl, hprod, hlen⟩ :=
    g.exists_isSwap_list_prod_eq_and_orbitCount_add_length_eq_card
  have h1 := orbitCount_add_permTranspositionLength g
  rw [Nat.card_eq_fintype_card] at hlen
  exact ⟨l, hl, hprod, by omega⟩

/-- Subadditivity of transposition length under permutation multiplication. -/
theorem permTranspositionLength_mul_le (g h : Perm α) :
    permTranspositionLength (g * h) ≤ permTranspositionLength g + permTranspositionLength h := by
  have h1 := orbitCount_add_permTranspositionLength g
  have h2 := orbitCount_add_permTranspositionLength h
  have h3 := orbitCount_add_permTranspositionLength (g * h)
  have h4 := Equiv.Perm.orbitCount_mul_add_orbitCount_le_orbitCount_add_card (g * h) h⁻¹
  rw [mul_assoc, mul_inv_cancel, mul_one, Equiv.Perm.orbitCount_inv,
    Nat.card_eq_fintype_card] at h4
  omega

/-- Subadditivity of transposition length over arbitrary finite products of permutations. -/
theorem permTranspositionLength_list_prod_le :
    ∀ l : List (Perm α), permTranspositionLength l.prod ≤ (l.map permTranspositionLength).sum
  | [] => by simp [permTranspositionLength_one]
  | g :: gs => by
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    exact (permTranspositionLength_mul_le g gs.prod).trans
      (Nat.add_le_add_left (permTranspositionLength_list_prod_le gs) _)

end TranspositionLength

end Papers.arxiv_2610_08385
