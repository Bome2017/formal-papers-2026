module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Ergezer, "Witness-split +
   window-cardinality refinement for $r_3(N)$: architecture, empirical results, and a structural
   hard pocket", arXiv:2606.04016v1, https://arxiv.org/abs/2606.04016. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.PiLex

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core definitions and structural properties for $r_3(N)$ (`arXiv:2606.04016`)

This module formalizes the foundational definitions and structural results from Sections 1, 2.1,
2.2, 4.6, and 6.1 of Mehmet Ergezer, *"Witness-split + window-cardinality refinement for
$r_3(N)$: architecture, empirical results, and a structural hard pocket"* (`arXiv:2606.04016`),
building directly on Mathlib's canonical `ThreeAPFree`, `addRothNumber`, and `rothNumberNat`
(`Mathlib.Combinatorics.Additive.AP.Three.Defs`) and `Pi.Lex` (`Mathlib.Order.PiLex`).

## Main definitions

* `Papers.arxiv_2606_04016.r3`: abbreviation for `rothNumberNat`, the maximum size of a
  3-AP-free subset of `[1, N]`.
* `Papers.arxiv_2606_04016.supportOn`, `Papers.arxiv_2606_04016.charAssign`: bijection between
  Boolean assignments `ℕ → Bool` restricted to `[1, N]` and subsets `A ⊆ Finset.Icc 1 N`.
* `Papers.arxiv_2606_04016.threeAPTriples`: the finset of all nontrivial 3-term arithmetic
  progressions `(a, b, c)` in `[1, N]` with `1 ≤ a < b < c ≤ N` and `a + c = 2 * b`.
* `Papers.arxiv_2606_04016.apDegree`: the AP-incidence degree `deg(v)` of a point `v` in `[1, N]`.
* `Papers.arxiv_2606_04016.reflectIdx`, `Papers.arxiv_2606_04016.reflectSet`,
  `Papers.arxiv_2606_04016.reflectAssign`, `Papers.arxiv_2606_04016.lexSymBreak`: reflection
  involution `i ↦ N + 1 - i` and lexicographic reflection symmetry-breaking predicate.

## Main results

* `Papers.arxiv_2606_04016.threeAPFree_iff_no_ordered_triple`: equivalence between Mathlib's
  `ThreeAPFree` on `Set ℕ` and the paper's ordered-triple formulation (§1).
* `Papers.arxiv_2606_04016.addRothNumber_Icc_one`: `addRothNumber (Finset.Icc 1 N) = r3 N` (§1).
* `Papers.arxiv_2606_04016.rothNumberNat_le_pred_add_one`: unit-step bound
  `r3 N ≤ r3 (N - 1) + 1` (§4.6).
* `Papers.arxiv_2606_04016.endpoint_forcing`: if `r3 (N - 1) < K`, every `K`-element 3-AP-free
  subset of `[1, N]` contains both endpoints `1` and `N` (§1, §2.1, §6.1).
* `Papers.arxiv_2606_04016.card_threeAPTriples`: `#(threeAPTriples N) = (N - 1) ^ 2 / 4`, with
  specialization `#(threeAPTriples 212) = 11130` (§2.1, §3.3, §5.3).
* `Papers.arxiv_2606_04016.threeAPFree_reflectSet_iff` and
  `Papers.arxiv_2606_04016.lexSymBreak_or_reflectAssign`: reflection preserves 3-AP-freeness,
  cardinality, and endpoints, and every assignment or its reflection satisfies `lexSymBreak` (§2.1).
-/

public section

namespace Papers.arxiv_2606_04016

open Finset

/-! ### 1. The Salem–Spencer / Roth number $r_3(N)$ on $[1, N]$ -/

/-- The maximum cardinality `r_3(N)` of a 3-AP-free subset of `[1, N]`, coinciding with Mathlib's
`rothNumberNat N` (`main.tex:164-169`). -/
public abbrev r3 (N : ℕ) : ℕ := rothNumberNat N

/-- Mathlib's `ThreeAPFree` on `Set ℕ` is equivalent to the ordered-triple condition
`no a < b < c in A satisfy a + c = 2b` (`main.tex:168`). -/
public theorem threeAPFree_iff_no_ordered_triple {s : Set ℕ} :
    ThreeAPFree s ↔ ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a < b → b < c → a + c ≠ 2 * b := by
  constructor
  · intro h a ha b hb c hc hab _ hac
    have heq : a = b := h ha hb hc (by omega)
    omega
  · intro h a ha b hb c hc habc
    rcases lt_trichotomy a c with hac | rfl | hca
    · exfalso
      exact h a ha b hb c hc (by omega) (by omega) (by omega)
    · omega
    · exfalso
      exact h c hc b hb a ha (by omega) (by omega) (by omega)

/-- The additive Roth number of `[1, N]` equals `rothNumberNat N` (`main.tex:168`). -/
public theorem addRothNumber_Icc_one (N : ℕ) :
    addRothNumber (Finset.Icc 1 N) = rothNumberNat N := by
  have h : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [h, addRothNumber_Ico]
  simp

/-- Every 3-AP-free subset `A ⊆ [1, N]` has cardinality at most `rothNumberNat N`. -/
public theorem card_le_rothNumberNat_of_subset_Icc {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hfree : ThreeAPFree (A : Set ℕ)) :
    #A ≤ rothNumberNat N := by
  rw [← addRothNumber_Icc_one N]
  exact hfree.le_addRothNumber hA

/-- There exists a 3-AP-free subset of `[1, N]` attaining size `rothNumberNat N`. -/
public theorem exists_threeAPFree_Icc_card_eq_rothNumberNat (N : ℕ) :
    ∃ A ⊆ Finset.Icc 1 N, #A = rothNumberNat N ∧ ThreeAPFree (A : Set ℕ) := by
  rw [← addRothNumber_Icc_one N]
  exact addRothNumber_spec (Finset.Icc 1 N)

/-- `K ≤ rothNumberNat N` iff there exists a 3-AP-free subset of `[1, N]` of cardinality `K`. -/
public theorem le_rothNumberNat_iff_exists_threeAPFree_Icc (N K : ℕ) :
    K ≤ rothNumberNat N ↔
      ∃ A ⊆ Finset.Icc 1 N, ThreeAPFree (A : Set ℕ) ∧ #A = K := by
  constructor
  · intro hK
    obtain ⟨B, hBsub, hBcard, hBfree⟩ := exists_threeAPFree_Icc_card_eq_rothNumberNat N
    obtain ⟨A, hAB, hAcard⟩ := Finset.exists_subset_card_eq (hK.trans hBcard.symm.le)
    exact ⟨A, hAB.trans hBsub, hBfree.mono (by exact_mod_cast hAB), hAcard⟩
  · rintro ⟨A, hAsub, hAfree, rfl⟩
    exact card_le_rothNumberNat_of_subset_Icc hAsub hAfree

/-- `K ≤ rothNumberNat N` iff there exists a 3-AP-free subset of `[1, N]` of cardinality at least
`K`. -/
public theorem le_rothNumberNat_iff_exists_threeAPFree_Icc_ge (N K : ℕ) :
    K ≤ rothNumberNat N ↔
      ∃ A ⊆ Finset.Icc 1 N, ThreeAPFree (A : Set ℕ) ∧ K ≤ #A := by
  constructor
  · intro hK
    obtain ⟨A, hAsub, hAfree, hAcard⟩ :=
      (le_rothNumberNat_iff_exists_threeAPFree_Icc N K).mp hK
    exact ⟨A, hAsub, hAfree, hAcard.ge⟩
  · rintro ⟨A, hAsub, hAfree, hK⟩
    exact hK.trans (card_le_rothNumberNat_of_subset_Icc hAsub hAfree)

/-- `rothNumberNat 1 = 1`. -/
@[simp]
public theorem rothNumberNat_one : rothNumberNat 1 = 1 := by
  rw [rothNumberNat_def, Finset.range_one, addRothNumber_singleton]

/-- `rothNumberNat 2 = 2`. -/
@[simp]
public theorem rothNumberNat_two : rothNumberNat 2 = 2 := by
  refine le_antisymm (rothNumberNat_le 2) ?_
  have hfree : ThreeAPFree (({0, 1} : Finset ℕ) : Set ℕ) := by
    rw [threeAPFree_iff_no_ordered_triple]
    intro a ha b hb c hc hab hbc
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb hc
    omega
  exact hfree.le_rothNumberNat {0, 1} (by intro x hx; simp at hx; omega) (by decide)

/-- Monotonicity step `r_3(N - 1) ≤ r_3(N)` (`main.tex:1141`). -/
public theorem rothNumberNat_pred_le (N : ℕ) : rothNumberNat (N - 1) ≤ rothNumberNat N :=
  rothNumberNat.mono (Nat.sub_le N 1)

/-- Trivial single-element upper bound `r_3(N) ≤ r_3(N - 1) + 1` for `N ≥ 1` (`main.tex:1141`). -/
public theorem rothNumberNat_le_pred_add_one {N : ℕ} (hN : 1 ≤ N) :
    rothNumberNat N ≤ rothNumberNat (N - 1) + 1 := by
  have h := rothNumberNat_add_le (N - 1) 1
  rw [Nat.sub_add_cancel hN, rothNumberNat_one] at h
  exact h

/-! ### 2. Endpoint forcing (§1, §2.1, §5.1, §6.1) -/

/-- **General endpoint forcing** (`main.tex:191-194`, `main.tex:341-348`, `main.tex:1404-1406`):
if `r_3(N - 1) < K` (in particular, if `r_3(N - 1) = K - 1` with `K ≥ 1`), then every `K`-element
3-AP-free subset of `[1, N]` contains both endpoints `1` and `N`. -/
public theorem endpoint_forcing {N K : ℕ} (hN : 1 ≤ N) (hprev : rothNumberNat (N - 1) < K)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (hfree : ThreeAPFree (A : Set ℕ))
    (hcard : #A = K) :
    1 ∈ A ∧ N ∈ A := by
  constructor
  · by_contra h1
    have hsub : A ⊆ Finset.Ico 2 (N + 1) := by
      intro x hx
      have hxI := Finset.mem_Icc.mp (hA hx)
      have hne : x ≠ 1 := fun h => h1 (h ▸ hx)
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hle : #A ≤ addRothNumber (Finset.Ico 2 (N + 1)) := hfree.le_addRothNumber hsub
    rw [addRothNumber_Ico] at hle
    have hsubEq : N + 1 - 2 = N - 1 := by omega
    rw [hsubEq, hcard] at hle
    omega
  · by_contra hNmem
    have hsub : A ⊆ Finset.Icc 1 (N - 1) := by
      intro x hx
      have hxI := Finset.mem_Icc.mp (hA hx)
      have hne : x ≠ N := fun h => hNmem (h ▸ hx)
      exact Finset.mem_Icc.mpr ⟨hxI.1, by omega⟩
    have hle : #A ≤ rothNumberNat (N - 1) := card_le_rothNumberNat_of_subset_Icc hsub hfree
    omega

/-- Endpoint forcing stated directly under the paper's equality form `r_3(N - 1) = K - 1`
(`main.tex:1404-1406`). -/
public theorem endpoint_forcing_of_eq {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hprev : rothNumberNat (N - 1) = K - 1) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hfree : ThreeAPFree (A : Set ℕ)) (hcard : #A = K) :
    1 ∈ A ∧ N ∈ A :=
  endpoint_forcing hN (by omega) hA hfree hcard

/-- Under `r_3(N - 1) < K`, a `K`-element 3-AP-free subset of `[1, N]` exists iff one exists
containing both endpoints `1` and `N` (`main.tex:1165-1171`). -/
public theorem exists_threeAPFree_iff_exists_endpoints {N K : ℕ} (hN : 1 ≤ N)
    (hprev : rothNumberNat (N - 1) < K) :
    (∃ A ⊆ Finset.Icc 1 N, ThreeAPFree (A : Set ℕ) ∧ #A = K) ↔
      (∃ A ⊆ Finset.Icc 1 N, ThreeAPFree (A : Set ℕ) ∧ #A = K ∧ 1 ∈ A ∧ N ∈ A) := by
  constructor
  · rintro ⟨A, hA, hfree, hcard⟩
    exact ⟨A, hA, hfree, hcard, endpoint_forcing hN hprev hA hfree hcard⟩
  · rintro ⟨A, hA, hfree, hcard, -, -⟩
    exact ⟨A, hA, hfree, hcard⟩

/-! ### 3. Boolean assignments on $[1, N]$ -/

/-- The subset of `[1, N]` selected by a Boolean assignment `x : ℕ → Bool` (`main.tex:304-305`). -/
public def supportOn (N : ℕ) (x : ℕ → Bool) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun i ↦ x i = true)

/-- The indicator assignment `x_i = 1 ↔ i ∈ A` of a finset `A : Finset ℕ`. -/
public def charAssign (A : Finset ℕ) (i : ℕ) : Bool :=
  decide (i ∈ A)

/-- Membership characterization for `supportOn N x`. -/
@[simp]
public theorem mem_supportOn {N : ℕ} {x : ℕ → Bool} {i : ℕ} :
    i ∈ supportOn N x ↔ 1 ≤ i ∧ i ≤ N ∧ x i = true := by
  simp only [supportOn, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- `supportOn N x` is contained in `[1, N]`. -/
public theorem supportOn_subset (N : ℕ) (x : ℕ → Bool) :
    supportOn N x ⊆ Finset.Icc 1 N :=
  Finset.filter_subset _ _

/-- `charAssign A i = true` iff `i ∈ A`. -/
@[simp]
public theorem charAssign_eq_true {A : Finset ℕ} {i : ℕ} :
    charAssign A i = true ↔ i ∈ A := by
  simp [charAssign]

/-- `charAssign A i = false` iff `i ∉ A`. -/
@[simp]
public theorem charAssign_eq_false {A : Finset ℕ} {i : ℕ} :
    charAssign A i = false ↔ i ∉ A := by
  simp [charAssign]

/-- Taking the support on `[1, N]` of the indicator assignment of `A ⊆ [1, N]` recovers `A`. -/
public theorem supportOn_charAssign {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    supportOn N (charAssign A) = A := by
  ext i
  simp only [mem_supportOn, charAssign_eq_true]
  constructor
  · exact fun ⟨_, _, hi⟩ => hi
  · intro hi
    have hI := Finset.mem_Icc.mp (hA hi)
    exact ⟨hI.1, hI.2, hi⟩

/-- The cardinality of `supportOn N x` equals the `0/1` sum `∑_{i ∈ [1, N]} x_i`. -/
public theorem card_supportOn_eq_sum_toNat (N : ℕ) (x : ℕ → Bool) :
    #(supportOn N x) = ∑ i ∈ Finset.Icc 1 N, (x i).toNat := by
  rw [supportOn, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i <;> rfl

/-- The cardinality of `supportOn N x ∩ S` equals `∑_{i ∈ S} x_i` whenever `S ⊆ [1, N]`. -/
public theorem card_supportOn_inter_eq_sum_toNat {N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (x : ℕ → Bool) :
    #(supportOn N x ∩ S) = ∑ i ∈ S, (x i).toNat := by
  have hEq : supportOn N x ∩ S = S.filter (fun i ↦ x i = true) := by
    ext i
    simp only [Finset.mem_inter, mem_supportOn, Finset.mem_filter]
    constructor
    · rintro ⟨⟨_, _, hxi⟩, hiS⟩
      exact ⟨hiS, hxi⟩
    · rintro ⟨hiS, hxi⟩
      have hI := Finset.mem_Icc.mp (hS hiS)
      exact ⟨⟨hI.1, hI.2, hxi⟩, hiS⟩
  rw [hEq, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i <;> rfl

/-! ### 4. The 3-AP triple set, exact count, and AP-incidence degree (§2.1, §2.2) -/

/-- The finset of all nontrivial 3-term arithmetic progressions `(a, b, c)` in `[1, N]` with
`1 ≤ a < b < c ≤ N` and `a + c = 2 * b` (`main.tex:308`, `main.tex:329`). -/
public def threeAPTriples (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 < p.2 ∧ (p.1 + p.2) % 2 = 0)).image
    (fun p ↦ (p.1, (p.1 + p.2) / 2, p.2))

/-- Membership characterization for `threeAPTriples N`. -/
public theorem mem_threeAPTriples {N : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ threeAPTriples N ↔
      1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ N ∧ t.1 + t.2.2 = 2 * t.2.1 := by
  rcases t with ⟨a, b, c⟩
  simp only [threeAPTriples, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a', c'⟩, ⟨⟨⟨ha1, haN⟩, ⟨hc1, hcN⟩⟩, hlt, hmod⟩, rfl, rfl, rfl⟩
    refine ⟨ha1, ?_, ?_, hcN, ?_⟩ <;> omega
  · rintro ⟨ha1, hab, hbc, hcN, habc⟩
    refine ⟨(a, c), ⟨⟨⟨ha1, by omega⟩, ⟨by omega, hcN⟩⟩, by omega, by omega⟩, rfl, ?_, rfl⟩
    omega

/-- `supportOn N x` is 3-AP-free iff every 3-AP triple `(a, b, c)` in `[1, N]` satisfies
`x_a + x_b + x_c ≤ 2` (`main.tex:308`). -/
public theorem threeAPFree_supportOn_iff (N : ℕ) (x : ℕ → Bool) :
    ThreeAPFree (supportOn N x : Set ℕ) ↔
      ∀ t ∈ threeAPTriples N, (x t.1).toNat + (x t.2.1).toNat + (x t.2.2).toNat ≤ 2 := by
  rw [threeAPFree_iff_no_ordered_triple]
  constructor
  · intro hfree t ht
    obtain ⟨ha1, hab, hbc, hcN, habc⟩ := mem_threeAPTriples.mp ht
    rcases hxa : x t.1 with _ | _ <;> rcases hxb : x t.2.1 with _ | _ <;>
      rcases hxc : x t.2.2 with _ | _
    all_goals try (simp; done)
    exfalso
    exact hfree t.1 (mem_supportOn.mpr ⟨ha1, by omega, hxa⟩)
      t.2.1 (mem_supportOn.mpr ⟨by omega, by omega, hxb⟩)
      t.2.2 (mem_supportOn.mpr ⟨by omega, hcN, hxc⟩) hab hbc habc
  · intro h a ha b hb c hc hab hbc habc
    obtain ⟨ha1, _, hxa⟩ := mem_supportOn.mp ha
    obtain ⟨_, _, hxb⟩ := mem_supportOn.mp hb
    obtain ⟨_, hcN, hxc⟩ := mem_supportOn.mp hc
    have ht : (a, b, c) ∈ threeAPTriples N :=
      mem_threeAPTriples.mpr ⟨ha1, hab, hbc, hcN, habc⟩
    have hle := h (a, b, c) ht
    simp [hxa, hxb, hxc] at hle

/-- Helper: count of same-parity ordered pairs `(a, c)` with `1 ≤ a < c ≤ N`. -/
private lemma card_same_parity_pairs (N : ℕ) :
    #((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 < p.2 ∧ (p.1 + p.2) % 2 = 0)) =
      (N - 1) ^ 2 / 4 := by
  induction N with
  | zero => decide
  | succ n ih =>
    have hsplit :
        ((Finset.Icc 1 (n + 1) ×ˢ Finset.Icc 1 (n + 1)).filter
            (fun p ↦ p.1 < p.2 ∧ (p.1 + p.2) % 2 = 0)) =
        ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
            (fun p ↦ p.1 < p.2 ∧ (p.1 + p.2) % 2 = 0)) ∪
        ((Finset.Icc 1 n).filter (fun a ↦ (a + (n + 1)) % 2 = 0)).image
            (fun a ↦ (a, n + 1)) := by
      ext ⟨a, c⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha1, ha⟩, ⟨hc1, hc⟩⟩, hac, hmod⟩
        by_cases hcn : c ≤ n
        · exact Or.inl ⟨⟨⟨ha1, by omega⟩, ⟨hc1, hcn⟩⟩, hac, hmod⟩
        · have hceq : c = n + 1 := by omega
          exact Or.inr ⟨a, ⟨⟨ha1, by omega⟩, by omega⟩, rfl, hceq.symm⟩
      · rintro (⟨⟨⟨ha1, ha⟩, ⟨hc1, hc⟩⟩, hac, hmod⟩ | ⟨a', ⟨⟨ha1, ha⟩, hmod⟩, rfl, rfl⟩)
        · exact ⟨⟨⟨ha1, by omega⟩, ⟨hc1, by omega⟩⟩, hac, hmod⟩
        · exact ⟨⟨⟨ha1, by omega⟩, ⟨by omega, le_rfl⟩⟩, by omega, hmod⟩
    have hdisj : Disjoint
        ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
            (fun p ↦ p.1 < p.2 ∧ (p.1 + p.2) % 2 = 0))
        (((Finset.Icc 1 n).filter (fun a ↦ (a + (n + 1)) % 2 = 0)).image
            (fun a ↦ (a, n + 1))) := by
      rw [Finset.disjoint_left]
      intro ⟨a, c⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1
      simp only [Finset.mem_image, Prod.mk.injEq] at h2
      obtain ⟨_, _, _, rfl⟩ := h2
      omega
    have hnew : #((Finset.Icc 1 n).filter (fun a ↦ (a + (n + 1)) % 2 = 0)) = n / 2 := by
      clear ih hsplit hdisj
      induction n with
      | zero => decide
      | succ m ihm =>
        have hstep :
            (Finset.Icc 1 (m + 1)).filter (fun a ↦ (a + (m + 2)) % 2 = 0) =
            if (m + 1 + (m + 2)) % 2 = 0 then
              insert (m + 1) ((Finset.Icc 1 m).filter (fun a ↦ (a + (m + 2)) % 2 = 0))
            else
              (Finset.Icc 1 m).filter (fun a ↦ (a + (m + 2)) % 2 = 0) := by
          ext a
          split_ifs with hcond
          · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
            constructor
            · rintro ⟨⟨h1, h2⟩, hm⟩
              by_cases ham : a = m + 1
              · exact Or.inl ham
              · exact Or.inr ⟨⟨h1, by omega⟩, hm⟩
            · rintro (rfl | ⟨⟨h1, h2⟩, hm⟩)
              · exact ⟨⟨by omega, le_rfl⟩, hcond⟩
              · exact ⟨⟨h1, by omega⟩, hm⟩
          · simp only [Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨h1, h2⟩, hm⟩
              have hne : a ≠ m + 1 := fun h => hcond (h ▸ hm)
              exact ⟨⟨h1, by omega⟩, hm⟩
            · rintro ⟨⟨h1, h2⟩, hm⟩
              exact ⟨⟨h1, by omega⟩, hm⟩
        have hodd : (m + 1 + (m + 2)) % 2 ≠ 0 := by omega
        rw [hstep, ite_eq_right (fun h => (hodd h).elim)]
        have hcompl :
            #((Finset.Icc 1 m).filter (fun a ↦ (a + (m + 2)) % 2 = 0)) +
            #((Finset.Icc 1 m).filter (fun a ↦ (a + (m + 1)) % 2 = 0)) = m := by
          have hunion :
              (Finset.Icc 1 m).filter (fun a ↦ (a + (m + 2)) % 2 = 0) ∪
              (Finset.Icc 1 m).filter (fun a ↦ (a + (m + 1)) % 2 = 0) = Finset.Icc 1 m := by
            ext a
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h
              by_cases he : (a + (m + 2)) % 2 = 0
              · exact Or.inl ⟨h, he⟩
              · exact Or.inr ⟨h, by omega⟩
          have hd : Disjoint
              ((Finset.Icc 1 m).filter (fun a ↦ (a + (m + 2)) % 2 = 0))
              ((Finset.Icc 1 m).filter (fun a ↦ (a + (m + 1)) % 2 = 0)) := by
            rw [Finset.disjoint_left]
            intro a h1 h2
            simp only [Finset.mem_filter] at h1 h2
            omega
          rw [← Finset.card_union_of_disjoint hd, hunion, Nat.card_Icc]
          omega
        omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hnew]
    rcases n with _ | m
    · simp
    · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
      · have h1 : (2 * k + 1 + 1 - 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by
          simp only [Nat.add_sub_cancel]; ring
        have h2 : (2 * k + 1 - 1) ^ 2 = 4 * k ^ 2 := by
          simp only [Nat.add_sub_cancel]; ring
        omega
      · have h1 : (2 * k + 1 + 1 + 1 - 1) ^ 2 = 4 * (k ^ 2 + 2 * k + 1) := by
          simp only [Nat.add_sub_cancel]; ring
        have h2 : (2 * k + 1 + 1 - 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by
          simp only [Nat.add_sub_cancel]; ring
        omega

/-- **Exact count of 3-AP triples in `[1, N]`**: `#(threeAPTriples N) = (N - 1) ^ 2 / 4`
(`main.tex:329`, `main.tex:752`, `main.tex:1259`). -/
public theorem card_threeAPTriples (N : ℕ) :
    #(threeAPTriples N) = (N - 1) ^ 2 / 4 := by
  rw [threeAPTriples, Finset.card_image_of_injective]
  · exact card_same_parity_pairs N
  · intro ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2

/-- Exact count of 3-AP triple inequalities for `N = 212`: `11,130` (`main.tex:329, 691, 752`). -/
public theorem card_threeAPTriples_212 : #(threeAPTriples 212) = 11130 := by
  rw [card_threeAPTriples]
  norm_num

/-- The AP-incidence degree `deg(v)` of `v` in `[1, N]`, counting 3-AP triples containing `v`
(`main.tex:350`, `main.tex:365-366`). -/
public def apDegree (N v : ℕ) : ℕ :=
  #((threeAPTriples N).filter (fun t ↦ v = t.1 ∨ v = t.2.1 ∨ v = t.2.2))

/-- Handshaking identity: the sum of AP-incidence degrees over `[1, N]` equals `3` times the number
of 3-AP triples. -/
public theorem sum_apDegree_eq_three_mul_card_triples (N : ℕ) :
    ∑ v ∈ Finset.Icc 1 N, apDegree N v = 3 * #(threeAPTriples N) := by
  simp only [apDegree, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ t ∈ threeAPTriples N,
      (∑ v ∈ Finset.Icc 1 N, if v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 then 1 else 0) = 3 := by
    intro t ht
    obtain ⟨ha1, hab, hbc, hcN, -⟩ := mem_threeAPTriples.mp ht
    rw [← Finset.card_filter]
    have hEq : (Finset.Icc 1 N).filter (fun v ↦ v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) =
        {t.1, t.2.1, t.2.2} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun ⟨_, hv⟩ => hv
      · rintro (rfl | rfl | rfl) <;> refine ⟨⟨by omega, by omega⟩, by tauto⟩
    rw [hEq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### 5. Reflection symmetry and lexicographic symmetry breaking (§2.1) -/

/-- Reflection map `i ↦ N + 1 - i` on `[1, N]` (`main.tex:336`). -/
public def reflectIdx (N i : ℕ) : ℕ := N + 1 - i

/-- Reflection of a subset `A ⊆ [1, N]` under `i ↦ N + 1 - i`. -/
public def reflectSet (N : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.image (reflectIdx N)

/-- Reflection of a Boolean assignment on `[1, N]` (`main.tex:333-336`). -/
public def reflectAssign (N : ℕ) (x : ℕ → Bool) (i : ℕ) : Bool :=
  if 1 ≤ i ∧ i ≤ N then x (N + 1 - i) else x i

/-- `reflectIdx N` is an involution on `{0, ..., N + 1}`. -/
public theorem reflectIdx_involutive {N i : ℕ} (hi : i ≤ N + 1) :
    reflectIdx N (reflectIdx N i) = i := by
  simp only [reflectIdx]
  omega

/-- `reflectIdx N` maps `[1, N]` into `[1, N]`. -/
public theorem reflectIdx_mem_Icc {N i : ℕ} (hi : i ∈ Finset.Icc 1 N) :
    reflectIdx N i ∈ Finset.Icc 1 N := by
  simp only [Finset.mem_Icc, reflectIdx] at hi ⊢
  omega

/-- `reflectIdx N` is injective on `[1, N]`. -/
public theorem reflectIdx_injOn (N : ℕ) :
    Set.InjOn (reflectIdx N) (Finset.Icc 1 N : Set ℕ) := by
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
  simp only [reflectIdx] at hab
  omega

/-- Reflection maps subsets of `[1, N]` to subsets of `[1, N]`. -/
public theorem reflectSet_subset {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    reflectSet N A ⊆ Finset.Icc 1 N := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact reflectIdx_mem_Icc (hA hx)

/-- Reflection preserves cardinality for subsets of `[1, N]`. -/
public theorem card_reflectSet {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    #(reflectSet N A) = #A :=
  Finset.card_image_of_injOn ((reflectIdx_injOn N).mono (by exact_mod_cast hA))

/-- Reflection is an involution on subsets of `[1, N]`. -/
public theorem reflectSet_involutive {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    reflectSet N (reflectSet N A) = A := by
  ext x
  simp only [reflectSet, Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    have hzI := Finset.mem_Icc.mp (hA hz)
    rwa [reflectIdx_involutive (by omega)]
  · intro hx
    have hxI := Finset.mem_Icc.mp (hA hx)
    exact ⟨reflectIdx N x, ⟨x, hx, rfl⟩, reflectIdx_involutive (by omega)⟩

/-- Reflection preserves 3-AP-freeness for subsets of `[1, N]` (`main.tex:336`). -/
public theorem threeAPFree_reflectSet_iff {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    ThreeAPFree (reflectSet N A : Set ℕ) ↔ ThreeAPFree (A : Set ℕ) := by
  have forward : ∀ {B : Finset ℕ}, B ⊆ Finset.Icc 1 N →
      ThreeAPFree (B : Set ℕ) → ThreeAPFree (reflectSet N B : Set ℕ) := by
    intro B hB hfree
    rw [threeAPFree_iff_no_ordered_triple] at hfree ⊢
    intro a ha b hb c hc hab hbc habc
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp (by exact_mod_cast ha)
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp (by exact_mod_cast hb)
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp (by exact_mod_cast hc)
    have haI := Finset.mem_Icc.mp (hB ha')
    have hbI := Finset.mem_Icc.mp (hB hb')
    have hcI := Finset.mem_Icc.mp (hB hc')
    simp only [reflectIdx] at hab hbc habc
    exact hfree c' hc' b' hb' a' ha' (by omega) (by omega) (by omega)
  constructor
  · intro h
    rw [← reflectSet_involutive hA]
    exact forward (reflectSet_subset hA) h
  · exact forward hA

/-- Reflection preserves containment of both endpoints `{1, N}` (`main.tex:338`). -/
public theorem endpoints_reflectSet_iff {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) :
    (1 ∈ reflectSet N A ∧ N ∈ reflectSet N A) ↔ (1 ∈ A ∧ N ∈ A) := by
  constructor
  · rintro ⟨h1, hN'⟩
    obtain ⟨a, ha, haEq⟩ := Finset.mem_image.mp h1
    obtain ⟨b, hb, hbEq⟩ := Finset.mem_image.mp hN'
    have haI := Finset.mem_Icc.mp (hA ha)
    have hbI := Finset.mem_Icc.mp (hA hb)
    simp only [reflectIdx] at haEq hbEq
    exact ⟨by convert hb; omega, by convert ha; omega⟩
  · rintro ⟨h1, hN'⟩
    exact ⟨Finset.mem_image.mpr ⟨N, hN', by simp [reflectIdx]⟩,
      Finset.mem_image.mpr ⟨1, h1, by simp [reflectIdx]⟩⟩

/-- Reflection preserves AP-incidence degree: `deg(N + 1 - v) = deg(v)` for `v ∈ [1, N]`. -/
public theorem apDegree_reflect {N v : ℕ} (hv : v ∈ Finset.Icc 1 N) :
    apDegree N (reflectIdx N v) = apDegree N v := by
  simp only [apDegree]
  have hvI := Finset.mem_Icc.mp hv
  refine Finset.card_bij
    (fun t _ ↦ (reflectIdx N t.2.2, reflectIdx N t.2.1, reflectIdx N t.1)) ?_ ?_ ?_
  · intro ⟨a, b, c⟩ ht
    simp only [Finset.mem_filter, mem_threeAPTriples] at ht ⊢
    obtain ⟨⟨ha1, hab, hbc, hcN, habc⟩, hmem⟩ := ht
    simp only [reflectIdx] at hmem ⊢
    refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
    rcases hmem with h | h | h <;> omega
  · intro ⟨a₁, b₁, c₁⟩ ht₁ ⟨a₂, b₂, c₂⟩ ht₂ heq
    simp only [Finset.mem_filter, mem_threeAPTriples] at ht₁ ht₂
    simp only [Prod.mk.injEq, reflectIdx] at heq
    ext <;> dsimp only <;> omega
  · intro ⟨a, b, c⟩ ht
    simp only [Finset.mem_filter, mem_threeAPTriples] at ht
    obtain ⟨⟨ha1, hab, hbc, hcN, habc⟩, hmem⟩ := ht
    refine ⟨(reflectIdx N c, reflectIdx N b, reflectIdx N a), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨mem_threeAPTriples.mpr ?_, ?_⟩
      · simp only [reflectIdx]
        exact ⟨by omega, by omega, by omega, by omega, by omega⟩
      · simp only [reflectIdx]
        rcases hmem with h | h | h <;> omega
    · simp only [Prod.mk.injEq, reflectIdx]
      exact ⟨by omega, by omega, by omega⟩

/-- `reflectAssign N` is an involution on Boolean assignments. -/
public theorem reflectAssign_involutive (N : ℕ) (x : ℕ → Bool) :
    reflectAssign N (reflectAssign N x) = x := by
  funext i
  simp only [reflectAssign]
  split_ifs with h1 h2
  · congr 1; omega
  · exfalso; omega
  · rfl

/-- The support of the reflected assignment equals the reflection of the support. -/
public theorem supportOn_reflectAssign (N : ℕ) (x : ℕ → Bool) :
    supportOn N (reflectAssign N x) = reflectSet N (supportOn N x) := by
  ext i
  simp only [mem_supportOn, reflectAssign, reflectSet, Finset.mem_image, reflectIdx]
  constructor
  · rintro ⟨h1, hN, htrue⟩
    split_ifs at htrue with h
    · exact ⟨N + 1 - i, ⟨by omega, by omega, htrue⟩, by omega⟩
    · exact (h ⟨h1, hN⟩).elim
  · rintro ⟨j, ⟨hj1, hjN, htrue⟩, rfl⟩
    refine ⟨by omega, by omega, ?_⟩
    split_ifs with h
    · have hEq : N + 1 - (N + 1 - j) = j := by omega
      rwa [hEq]
    · exact (h ⟨by omega, by omega⟩).elim

/-- Lexicographic reflection symmetry-breaking constraint
`(x_1, x_2, ..., x_N) ≥_lex (x_N, x_{N-1}, ..., x_1)` (`main.tex:333`), formalized via Mathlib's
canonical `Pi.Lex` on `Fin N → Bool`. -/
public def lexSymBreak (N : ℕ) (x : ℕ → Bool) : Prop :=
  toLex (fun i : Fin N ↦ x (N - i.1)) ≤ toLex (fun i : Fin N ↦ x (i.1 + 1))

/-- Characterization of `lexSymBreak` when an assignment is symmetric under reflection on
`[1, N]`. -/
public theorem lexSymBreak_of_reflect_eq {N : ℕ} {x : ℕ → Bool}
    (h : ∀ i : Fin N, x (N - i.1) = x (i.1 + 1)) :
    lexSymBreak N x := by
  change toLex (fun i : Fin N ↦ x (N - i.1)) ≤ toLex (fun i : Fin N ↦ x (i.1 + 1))
  rw [show (fun i : Fin N ↦ x (N - i.1)) = (fun i : Fin N ↦ x (i.1 + 1)) from funext h]

/-- Every assignment `x` or its reflection `reflectAssign N x` satisfies `lexSymBreak N`
(`main.tex:333-339`). -/
public theorem lexSymBreak_or_reflectAssign (N : ℕ) (x : ℕ → Bool) :
    lexSymBreak N x ∨ lexSymBreak N (reflectAssign N x) := by
  rcases le_total
      (toLex (fun i : Fin N ↦ x (N - i.1)))
      (toLex (fun i : Fin N ↦ x (i.1 + 1))) with h | h
  · exact Or.inl h
  · right
    change toLex (fun i : Fin N ↦ reflectAssign N x (N - i.1)) ≤
      toLex (fun i : Fin N ↦ reflectAssign N x (i.1 + 1))
    have hL : (fun i : Fin N ↦ reflectAssign N x (N - i.1)) =
        (fun i : Fin N ↦ x (i.1 + 1)) := by
      funext i
      simp only [reflectAssign]
      split_ifs with hc
      · congr 1; omega
      · exact (hc ⟨by omega, by omega⟩).elim
    have hR : (fun i : Fin N ↦ reflectAssign N x (i.1 + 1)) =
        (fun i : Fin N ↦ x (N - i.1)) := by
      funext i
      simp only [reflectAssign]
      split_ifs with hc
      · congr 1; omega
      · exact (hc ⟨by omega, by omega⟩).elim
    rw [hL, hR]
    exact h

end Papers.arxiv_2606_04016
