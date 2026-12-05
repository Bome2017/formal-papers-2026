module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "New
   bounds for (weak) sequenceability in $\mathbb{Z}_k$", arXiv:2602.19989,
   https://arxiv.org/abs/2602.19989v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SubsetSequencing.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2602_19989.Acceptability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.UniformSampling

/-!
# Permissible Pairs for Adjacent Dissociated Blocks

Formalizes the permissibility predicate `IsPermissiblePair` for pairs of orderings on adjacent
dissociated blocks `(T_A, T_B)` and proves the `≥ 1 / 2` fraction and probability lower bounds
(`card_permissiblePairs_ge`, `permissiblePairs_uniformOn_ge`) following Bedert–Kravitz Lemma 6.2.

## Main declarations

* `Papers.arxiv_2602_19989.IsPermissiblePair`,
  `Papers.arxiv_2602_19989.isPermissiblePair_def`,
  `Papers.arxiv_2602_19989.isPermissiblePair_iff`,
  `Papers.arxiv_2602_19989.instDecidableIsPermissiblePair`: predicate and API expressing that no
  short suffix of `t_A` and short prefix of `t_B` sum to `0`.
* `Papers.arxiv_2602_19989.card_permissiblePairs_ge`,
  `Papers.arxiv_2602_19989.permissiblePairs_uniformOn_ge`: when `4 * K ≤ q` and `T_A`, `T_B`
  are additively dissociated sets of size `q`, at least half of all pairs of permutations
  `(π_A, π_B)` form a `K`-permissible pair.

## Source correspondence

* Section 2.3 (`permissible` pairs, citing Bedert–Kravitz Lemma 6.2) of
  `new.tex` (`arXiv:2602.19989v1`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_19989

/-! ### 1. Permissible Pairs Predicate -/

/-- A pair of length-`q` sequences `(t_A, t_B)` is `K`-permissible (`IsPermissiblePair K t_A t_B`)
if no suffix of `t_A` of length `1 ≤ i ≤ min K q` and prefix of `t_B` of length `1 ≤ j ≤ min K q`
have zero total sum. -/
@[expose] def IsPermissiblePair {G : Type*} [AddGroup G] {q : ℕ} (K : ℕ) (t_A t_B : Fin q → G) :
    Prop :=
  ∀ (i j : ℕ) (hi1 : 1 ≤ i) (hiK : i ≤ min K q) (hj1 : 1 ≤ j) (hjK : j ≤ min K q),
    partialSum (fun r : Fin q ↦ t_A r.rev) ⟨i - 1, by omega⟩ + partialSum t_B ⟨j - 1, by omega⟩ ≠ 0

/-- Definitional unfolding of `IsPermissiblePair`. -/
theorem isPermissiblePair_def {G : Type*} [AddGroup G] {q : ℕ} (K : ℕ) (t_A t_B : Fin q → G) :
    IsPermissiblePair K t_A t_B ↔
      ∀ (i j : ℕ) (hi1 : 1 ≤ i) (hiK : i ≤ min K q) (hj1 : 1 ≤ j) (hjK : j ≤ min K q),
        partialSum (fun r : Fin q ↦ t_A r.rev) ⟨i - 1, by omega⟩ +
          partialSum t_B ⟨j - 1, by omega⟩ ≠ 0 :=
  Iff.rfl

/-- Canonical decidability of `IsPermissiblePair` via bounded `Fin (min K q)` quantification. -/
instance instDecidableIsPermissiblePair {G : Type*} [AddGroup G] [DecidableEq G] {q : ℕ}
    (K : ℕ) (t_A t_B : Fin q → G) : Decidable (IsPermissiblePair K t_A t_B) :=
  decidable_of_iff
    (∀ p : Fin (min K q) × Fin (min K q),
      partialSum (fun r : Fin q ↦ t_A r.rev) ⟨p.1.1, lt_of_lt_of_le p.1.2 (min_le_right K q)⟩ +
        partialSum t_B ⟨p.2.1, lt_of_lt_of_le p.2.2 (min_le_right K q)⟩ ≠ 0)
    ⟨fun h i j hi1 hiK hj1 hjK ↦ h (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩),
     fun h p ↦ h (p.1.1 + 1) (p.2.1 + 1) (by omega) (by omega) (by omega) (by omega)⟩

@[simp, grind =]
theorem isPermissiblePair_iff {G : Type*} [AddGroup G] {q : ℕ} (K : ℕ) (t_A t_B : Fin q → G) :
    IsPermissiblePair K t_A t_B ↔
      ∀ (i j : ℕ) (hi1 : 1 ≤ i) (hiK : i ≤ min K q) (hj1 : 1 ≤ j) (hjK : j ≤ min K q),
        partialSum (fun r : Fin q ↦ t_A r.rev) ⟨i - 1, by omega⟩ +
          partialSum t_B ⟨j - 1, by omega⟩ ≠ 0 :=
  Iff.rfl

/-! ### 2. Combinatorial Matrix Bound and Pair Anti-Concentration -/

private lemma three_mul_choose_le_succ {m K s : ℕ} (hKm : 4 * K ≤ m) (hs : s + 1 ≤ K) :
    3 * Nat.choose m s ≤ Nat.choose m (s + 1) := by
  have h1 : (s + 1) * Nat.choose m (s + 1) = (m - s) * Nat.choose m s := by
    rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
  have h2 : (s + 1) * (3 * Nat.choose m s) ≤ (s + 1) * Nat.choose m (s + 1) := by
    rw [h1, show (s + 1) * (3 * Nat.choose m s) = 3 * (s + 1) * Nat.choose m s by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos s)

private lemma three_pow_mul_choose_le {m K a d : ℕ} (hKm : 4 * K ≤ m) (had : a + d ≤ K) :
    3 ^ d * Nat.choose m a ≤ Nat.choose m (a + d) := by
  induction d with
  | zero => simp
  | succ u ih =>
    have h1 : 3 * (3 ^ u * Nat.choose m a) ≤ 3 * Nat.choose m (a + u) :=
      Nat.mul_le_mul_left 3 (ih (by omega))
    have h2 : 3 * Nat.choose m (a + u) ≤ Nat.choose m (a + u + 1) :=
      three_mul_choose_le_succ hKm (by omega)
    rw [pow_succ', mul_assoc, ← Nat.add_assoc]
    exact h1.trans h2

private lemma two_mul_sum_three_pow_le (M : ℕ) :
    2 * (∑ r ∈ Finset.range M, 3 ^ (M - r)) + 3 ≤ 3 ^ (M + 1) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show k + 1 - k = 1 by omega, pow_one]
    have hsplit : ∑ r ∈ Finset.range k, 3 ^ (k + 1 - r) =
        3 * ∑ r ∈ Finset.range k, 3 ^ (k - r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrk : r < k := Finset.mem_range.mp hr
      rw [show k + 1 - r = (k - r) + 1 by omega, pow_succ']
    rw [hsplit]
    calc
      2 * (3 * (∑ r ∈ Finset.range k, 3 ^ (k - r)) + 3) + 3
        = 3 * (2 * (∑ r ∈ Finset.range k, 3 ^ (k - r)) + 3) := by ring
      _ ≤ 3 * 3 ^ (k + 1) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (k + 2) := (pow_succ' 3 (k + 1)).symm

private lemma matrix_sum_le_of_bounds {K' q : ℕ} (hKq : 4 * (K' + 1) ≤ q)
    (f : Fin (K' + 1) × Fin (K' + 1) → ℕ) (M : ℕ)
    (h00 : 4 * f (0, 0) ≤ M)
    (hRow : ∀ r : Fin K',
      (∑ j : Fin (K' + 1), f (r.succ, j)) * Nat.choose q (r.1 + 2) ≤ (K' + 1) * M)
    (hCol : ∀ r : Fin K',
      (∑ i : Fin (K' + 1), f (i, r.succ)) * Nat.choose q (r.1 + 2) ≤ (K' + 1) * M) :
    2 * (∑ p : Fin (K' + 1) × Fin (K' + 1), f p) ≤ M := by
  have hprod : ∑ p : Fin (K' + 1) × Fin (K' + 1), f p =
      ∑ i : Fin (K' + 1), ∑ j : Fin (K' + 1), f (i, j) := Fintype.sum_prod_type f
  rw [hprod, Fin.sum_univ_succ (fun i ↦ ∑ j : Fin (K' + 1), f (i, j)),
    Fin.sum_univ_succ (fun j ↦ f (0, j))]
  have h0col : ∑ r : Fin K', f (0, r.succ) ≤ ∑ r : Fin K', ∑ i : Fin (K' + 1), f (i, r.succ) :=
    Finset.sum_le_sum fun r _ ↦
      Finset.single_le_sum (f := fun i : Fin (K' + 1) ↦ f (i, r.succ))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (K' + 1)))
  let B_tail : Fin K' → ℕ := fun r ↦
    (∑ j : Fin (K' + 1), f (r.succ, j)) + (∑ i : Fin (K' + 1), f (i, r.succ))
  have hsplit : (f (0, 0) + ∑ r : Fin K', f (0, r.succ)) +
      ∑ r : Fin K', ∑ j : Fin (K' + 1), f (r.succ, j) ≤
      f (0, 0) + ∑ r : Fin K', B_tail r := by
    have hsum_add : (∑ r : Fin K', ∑ j : Fin (K' + 1), f (r.succ, j)) +
        (∑ r : Fin K', ∑ i : Fin (K' + 1), f (i, r.succ)) = ∑ r : Fin K', B_tail r :=
      (Finset.sum_add_distrib).symm
    omega
  rcases Nat.eq_zero_or_pos K' with rfl | hK'_pos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hsplit ⊢
    omega
  · have hBtail_r : ∀ r : Fin K',
        3 ^ K' * B_tail r * Nat.choose q 2 ≤ 3 ^ (K' - r.1) * (2 * (K' + 1) * M) := by
      intro r
      have hpow_choose : 3 ^ r.1 * Nat.choose q 2 ≤ Nat.choose q (r.1 + 2) := by
        simpa [Nat.add_comm 2 r.1] using
          three_pow_mul_choose_le hKq (show 2 + r.1 ≤ K' + 1 by omega)
      have hsum_rc : B_tail r * Nat.choose q (r.1 + 2) ≤ 2 * (K' + 1) * M := by
        dsimp only [B_tail]
        rw [add_mul]
        exact (Nat.add_le_add (hRow r) (hCol r)).trans_eq (by ring)
      have h3eq : 3 ^ K' = 3 ^ (K' - r.1) * 3 ^ r.1 := by
        rw [← pow_add, show K' - r.1 + r.1 = K' by omega]
      calc
        3 ^ K' * B_tail r * Nat.choose q 2
          = 3 ^ (K' - r.1) * (B_tail r * (3 ^ r.1 * Nat.choose q 2)) := by
            rw [h3eq]
            ring
        _ ≤ 3 ^ (K' - r.1) * (B_tail r * Nat.choose q (r.1 + 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow_choose)
        _ ≤ 3 ^ (K' - r.1) * (2 * (K' + 1) * M) :=
            Nat.mul_le_mul_left _ hsum_rc
    have h3pow_pos : 0 < 3 ^ K' := Nat.pow_pos (by decide)
    have htail_choose2 :
        2 * (∑ r : Fin K', B_tail r) * Nat.choose q 2 ≤ 6 * (K' + 1) * M := by
      have hsum_range : ∑ r : Fin K', 3 ^ (K' - r.1) = ∑ r ∈ Finset.range K', 3 ^ (K' - r) :=
        Fin.sum_univ_eq_sum_range (fun r ↦ 3 ^ (K' - r)) K'
      have hmul3 : 3 ^ K' * (2 * (∑ r : Fin K', B_tail r) * Nat.choose q 2) ≤
          3 ^ K' * (6 * (K' + 1) * M) := by
        calc
          3 ^ K' * (2 * (∑ r : Fin K', B_tail r) * Nat.choose q 2)
            = 2 * (∑ r : Fin K', 3 ^ K' * B_tail r * Nat.choose q 2) := by
              simp only [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
          _ ≤ 2 * (∑ r : Fin K', 3 ^ (K' - r.1) * (2 * (K' + 1) * M)) :=
              Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun r _ ↦ hBtail_r r)
          _ = (2 * ∑ r ∈ Finset.range K', 3 ^ (K' - r)) * (2 * (K' + 1) * M) := by
              rw [← Finset.sum_mul, hsum_range]
              ring
          _ ≤ 3 ^ (K' + 1) * (2 * (K' + 1) * M) :=
              Nat.mul_le_mul_right _
                (Nat.le_trans (Nat.le_add_right _ 3) (two_mul_sum_three_pow_le K'))
          _ = 3 ^ K' * (6 * (K' + 1) * M) := by
              rw [pow_succ']
              ring
      exact Nat.le_of_mul_le_mul_left hmul3 h3pow_pos
    have hchoose2_ge : 14 * (K' + 1) ≤ Nat.choose q 2 := by
      have h2c : 2 * Nat.choose q 2 = q * (q - 1) := by
        rw [mul_comm 2, Nat.choose_succ_right_eq q 1, Nat.choose_one_right]
      have hq8 : 8 ≤ q := by omega
      have hq1 : 7 ≤ q - 1 := by omega
      have hmul : 4 * (K' + 1) * 7 ≤ q * (q - 1) := Nat.mul_le_mul hKq hq1
      omega
    have htail_bound : 28 * (∑ r : Fin K', B_tail r) ≤ 6 * M := by
      have hK_mul : (K' + 1) * (28 * (∑ r : Fin K', B_tail r)) ≤ (K' + 1) * (6 * M) := by
        calc
          (K' + 1) * (28 * (∑ r : Fin K', B_tail r))
            = 2 * (∑ r : Fin K', B_tail r) * (14 * (K' + 1)) := by ring
          _ ≤ 2 * (∑ r : Fin K', B_tail r) * Nat.choose q 2 :=
              Nat.mul_le_mul_left _ hchoose2_ge
          _ ≤ 6 * (K' + 1) * M := htail_choose2
          _ = (K' + 1) * (6 * M) := by ring
      exact Nat.le_of_mul_le_mul_left hK_mul (Nat.succ_pos K')
    omega

private lemma card_pair_prefix_sum_add_eq_zero_le_left {G : Type*} [AddCommGroup G] [DecidableEq G]
    {q : ℕ} {T_A T_B : Finset G} (hTA : AddDissociated (T_A : Set G))
    (e_A : Fin q ≃ T_A) (e_B : Fin q ≃ T_B)
    (i' j' : ℕ) (hi1 : 1 ≤ i') (hiq : i' ≤ q) (hj1 : 1 ≤ j') (hjq : j' ≤ q) :
    #((Finset.univ ×ˢ Finset.univ : Finset (Equiv.Perm (Fin q) × Equiv.Perm (Fin q))).filter
        (fun π ↦ partialSum (fun r : Fin q ↦ (e_A (π.1 r.rev)).1) ⟨i' - 1, by omega⟩ +
          partialSum (fun s : Fin q ↦ (e_B (π.2 s)).1) ⟨j' - 1, by omega⟩ = 0)) *
      Nat.choose q i' ≤ Nat.factorial q * Nat.factorial q := by
  let Bad := (Finset.univ ×ˢ Finset.univ : Finset (Equiv.Perm (Fin q) × Equiv.Perm (Fin q))).filter
    (fun π ↦ partialSum (fun r : Fin q ↦ (e_A (π.1 r.rev)).1) ⟨i' - 1, by omega⟩ +
      partialSum (fun s : Fin q ↦ (e_B (π.2 s)).1) ⟨j' - 1, by omega⟩ = 0)
  let Fiber : Equiv.Perm (Fin q) → Finset (Equiv.Perm (Fin q)) := fun π₂ ↦
    Finset.univ.filter (fun π₁ : Equiv.Perm (Fin q) ↦
      partialSum (fun r : Fin q ↦ (e_A (π₁ r.rev)).1) ⟨i' - 1, by omega⟩ =
        -(partialSum (fun s : Fin q ↦ (e_B (π₂ s)).1) ⟨j' - 1, by omega⟩))
  have hBad_card : #Bad ≤ ∑ π₂ : Equiv.Perm (Fin q), #(Fiber π₂) := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun π ↦ ⟨π.2, π.1⟩) (fun π hπ ↦ ?_)
      (fun π₁ _ π₂ _ h ↦ ?_)
    · have h0 := (Finset.mem_filter.mp hπ).2
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ π.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ π.1, add_eq_zero_iff_eq_neg.mp h0⟩⟩
    · exact Prod.ext (congrArg Sigma.snd h) (congrArg Sigma.fst h)
  have hFiber_card : ∀ π₂ : Equiv.Perm (Fin q),
      #(Fiber π₂) * Nat.choose q i' ≤ Nat.factorial q := by
    intro π₂
    let x : G := -(partialSum (fun s : Fin q ↦ (e_B (π₂ s)).1) ⟨j' - 1, by omega⟩)
    let F' := Finset.univ.filter (fun σ : Equiv.Perm (Fin q) ↦
      partialSum (fun r : Fin q ↦ (inducedSubOrder le_rfl e_A σ r).1) ⟨i' - 1, by omega⟩ = x)
    have hbij : #(Fiber π₂) = #F' := by
      refine Finset.card_bij (fun π₁ _ ↦ Fin.revPerm.trans π₁) (fun π₁ hπ₁ ↦ ?_)
        (fun π₁ _ π₁' _ h ↦ ?_) (fun σ hσ ↦ ?_)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [Fiber, x] using (Finset.mem_filter.mp hπ₁).2
      · refine Equiv.ext fun r ↦ ?_
        simpa using DFunLike.congr_fun h r.rev
      · refine ⟨Fin.revPerm.trans σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa [Fiber, x] using (Finset.mem_filter.mp hσ).2
        · refine Equiv.ext fun r ↦ ?_
          simp
    rw [hbij]
    exact card_perm_prefix_sum_eq_le le_rfl hTA e_A i' hi1 hiq x
  calc
    #Bad * Nat.choose q i'
      ≤ (∑ π₂ : Equiv.Perm (Fin q), #(Fiber π₂)) * Nat.choose q i' :=
        Nat.mul_le_mul_right _ hBad_card
    _ = ∑ π₂ : Equiv.Perm (Fin q), #(Fiber π₂) * Nat.choose q i' :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _π₂ : Equiv.Perm (Fin q), Nat.factorial q :=
        Finset.sum_le_sum fun π₂ _ ↦ hFiber_card π₂
    _ = Nat.factorial q * Nat.factorial q := by
        simp [Fintype.card_perm, Fintype.card_fin]

private lemma card_pair_prefix_sum_add_eq_zero_le_right {G : Type*} [AddCommGroup G] [DecidableEq G]
    {q : ℕ} {T_A T_B : Finset G} (hTB : AddDissociated (T_B : Set G))
    (e_A : Fin q ≃ T_A) (e_B : Fin q ≃ T_B)
    (i' j' : ℕ) (hi1 : 1 ≤ i') (hiq : i' ≤ q) (hj1 : 1 ≤ j') (hjq : j' ≤ q) :
    #((Finset.univ ×ˢ Finset.univ : Finset (Equiv.Perm (Fin q) × Equiv.Perm (Fin q))).filter
        (fun π ↦ partialSum (fun r : Fin q ↦ (e_A (π.1 r.rev)).1) ⟨i' - 1, by omega⟩ +
          partialSum (fun s : Fin q ↦ (e_B (π.2 s)).1) ⟨j' - 1, by omega⟩ = 0)) *
      Nat.choose q j' ≤ Nat.factorial q * Nat.factorial q := by
  let Bad := (Finset.univ ×ˢ Finset.univ : Finset (Equiv.Perm (Fin q) × Equiv.Perm (Fin q))).filter
    (fun π ↦ partialSum (fun r : Fin q ↦ (e_A (π.1 r.rev)).1) ⟨i' - 1, by omega⟩ +
      partialSum (fun s : Fin q ↦ (e_B (π.2 s)).1) ⟨j' - 1, by omega⟩ = 0)
  let Fiber : Equiv.Perm (Fin q) → Finset (Equiv.Perm (Fin q)) := fun π₁ ↦
    Finset.univ.filter (fun π₂ : Equiv.Perm (Fin q) ↦
      partialSum (fun s : Fin q ↦ (e_B (π₂ s)).1) ⟨j' - 1, by omega⟩ =
        -(partialSum (fun r : Fin q ↦ (e_A (π₁ r.rev)).1) ⟨i' - 1, by omega⟩))
  have hBad_card : #Bad ≤ ∑ π₁ : Equiv.Perm (Fin q), #(Fiber π₁) := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun π ↦ ⟨π.1, π.2⟩) (fun π hπ ↦ ?_)
      (fun π₁ _ π₂ _ h ↦ ?_)
    · have h0 := (Finset.mem_filter.mp hπ).2
      rw [add_comm] at h0
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ π.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ π.2, add_eq_zero_iff_eq_neg.mp h0⟩⟩
    · exact Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h)
  have hFiber_card : ∀ π₁ : Equiv.Perm (Fin q),
      #(Fiber π₁) * Nat.choose q j' ≤ Nat.factorial q := by
    intro π₁
    exact card_perm_prefix_sum_eq_le le_rfl hTB e_B j' hj1 hjq
      (-(partialSum (fun r : Fin q ↦ (e_A (π₁ r.rev)).1) ⟨i' - 1, by omega⟩))
  calc
    #Bad * Nat.choose q j'
      ≤ (∑ π₁ : Equiv.Perm (Fin q), #(Fiber π₁)) * Nat.choose q j' :=
        Nat.mul_le_mul_right _ hBad_card
    _ = ∑ π₁ : Equiv.Perm (Fin q), #(Fiber π₁) * Nat.choose q j' :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _π₁ : Equiv.Perm (Fin q), Nat.factorial q :=
        Finset.sum_le_sum fun π₁ _ ↦ hFiber_card π₁
    _ = Nat.factorial q * Nat.factorial q := by
        simp [Fintype.card_perm, Fintype.card_fin]

private def permissibleBadAt {G : Type*} [AddCommGroup G] [DecidableEq G] {q K : ℕ}
    (seqA seqB : Fin q → G) (hKq : K ≤ q) (p : Fin K × Fin K) :
    Finset (Equiv.Perm (Fin q) × Equiv.Perm (Fin q)) :=
  (Finset.univ ×ˢ Finset.univ : Finset (Equiv.Perm (Fin q) × Equiv.Perm (Fin q))).filter
    (fun π ↦
      partialSum (fun r : Fin q ↦ seqA (π.1 r.rev)) ⟨p.1.1, lt_of_lt_of_le p.1.2 hKq⟩ +
        partialSum (fun s : Fin q ↦ seqB (π.2 s)) ⟨p.2.1, lt_of_lt_of_le p.2.2 hKq⟩ = 0)

private lemma mem_permissibleBadAt_iff {G : Type*} [AddCommGroup G] [DecidableEq G] {q K : ℕ}
    (seqA seqB : Fin q → G) (hKq : K ≤ q) (p : Fin K × Fin K)
    (π : Equiv.Perm (Fin q) × Equiv.Perm (Fin q)) :
    π ∈ permissibleBadAt seqA seqB hKq p ↔
      partialSum (fun r : Fin q ↦ seqA (π.1 r.rev)) ⟨p.1.1, lt_of_lt_of_le p.1.2 hKq⟩ +
        partialSum (fun s : Fin q ↦ seqB (π.2 s)) ⟨p.2.1, lt_of_lt_of_le p.2.2 hKq⟩ = 0 := by
  simp [permissibleBadAt]

private lemma card_permissibleBadAt_le_left {G : Type*} [AddCommGroup G] [DecidableEq G]
    {q K : ℕ} (hKq : K ≤ q) {T_A T_B : Finset G} (hTA : AddDissociated (T_A : Set G))
    (e_A : Fin q ≃ T_A) (e_B : Fin q ≃ T_B) (p : Fin K × Fin K) :
    #(permissibleBadAt (fun r ↦ (e_A r).1) (fun s ↦ (e_B s).1) hKq p) *
        Nat.choose q (p.1.1 + 1) ≤
      Nat.factorial q * Nat.factorial q := by
  have h1 := card_pair_prefix_sum_add_eq_zero_le_left hTA e_A e_B (p.1.1 + 1) (p.2.1 + 1)
    (by omega) (by omega) (by omega) (by omega)
  have hcard : #(permissibleBadAt (fun r ↦ (e_A r).1) (fun s ↦ (e_B s).1) hKq p) =
      #((Finset.univ ×ˢ Finset.univ : Finset (Equiv.Perm (Fin q) × Equiv.Perm (Fin q))).filter
        (fun π ↦
          partialSum (fun r : Fin q ↦ (e_A (π.1 r.rev)).1) ⟨p.1.1 + 1 - 1, by omega⟩ +
            partialSum (fun s : Fin q ↦ (e_B (π.2 s)).1) ⟨p.2.1 + 1 - 1, by omega⟩ = 0)) := by
    refine congrArg Finset.card (Finset.ext fun π ↦ ?_)
    simp only [mem_permissibleBadAt_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Nat.add_sub_cancel]
  rwa [hcard]

private lemma card_permissibleBadAt_le_right {G : Type*} [AddCommGroup G] [DecidableEq G]
    {q K : ℕ} (hKq : K ≤ q) {T_A T_B : Finset G} (hTB : AddDissociated (T_B : Set G))
    (e_A : Fin q ≃ T_A) (e_B : Fin q ≃ T_B) (p : Fin K × Fin K) :
    #(permissibleBadAt (fun r ↦ (e_A r).1) (fun s ↦ (e_B s).1) hKq p) *
        Nat.choose q (p.2.1 + 1) ≤
      Nat.factorial q * Nat.factorial q := by
  have h1 := card_pair_prefix_sum_add_eq_zero_le_right hTB e_A e_B (p.1.1 + 1) (p.2.1 + 1)
    (by omega) (by omega) (by omega) (by omega)
  have hcard : #(permissibleBadAt (fun r ↦ (e_A r).1) (fun s ↦ (e_B s).1) hKq p) =
      #((Finset.univ ×ˢ Finset.univ : Finset (Equiv.Perm (Fin q) × Equiv.Perm (Fin q))).filter
        (fun π ↦
          partialSum (fun r : Fin q ↦ (e_A (π.1 r.rev)).1) ⟨p.1.1 + 1 - 1, by omega⟩ +
            partialSum (fun s : Fin q ↦ (e_B (π.2 s)).1) ⟨p.2.1 + 1 - 1, by omega⟩ = 0)) := by
    refine congrArg Finset.card (Finset.ext fun π ↦ ?_)
    simp only [mem_permissibleBadAt_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Nat.add_sub_cancel]
  rwa [hcard]

/-- **Permissible pairs lower bound** (cf. Bedert–Kravitz, Lemma 6.2): when `4 * K ≤ q` and
`T_A`, `T_B` are additively dissociated sets of cardinality `q`, at least half of all permutation
pairs `(π_A, π_B)` form a `K`-permissible pair (and in particular the set of `K`-permissible pairs
is nonempty). -/
theorem card_permissiblePairs_ge {G : Type*} [AddCommGroup G] [DecidableEq G] {q K : ℕ}
    (hKq : 4 * K ≤ q) {T_A T_B : Finset G} (hTA : AddDissociated (T_A : Set G))
    (hTB : AddDissociated (T_B : Set G)) (e_A : Fin q ≃ T_A) (e_B : Fin q ≃ T_B) :
    Nat.factorial q * Nat.factorial q ≤
      2 * #((Finset.univ ×ˢ Finset.univ : Finset (Equiv.Perm (Fin q) × Equiv.Perm (Fin q))).filter
        (fun π : Equiv.Perm (Fin q) × Equiv.Perm (Fin q) ↦
          IsPermissiblePair K (fun r ↦ (e_A (π.1 r)).1) (fun s ↦ (e_B (π.2 s)).1))) ∧
    ((Finset.univ ×ˢ Finset.univ : Finset (Equiv.Perm (Fin q) × Equiv.Perm (Fin q))).filter
      (fun π : Equiv.Perm (Fin q) × Equiv.Perm (Fin q) ↦
        IsPermissiblePair K (fun r ↦ (e_A (π.1 r)).1)
          (fun s ↦ (e_B (π.2 s)).1))).Nonempty := by
  let AllPairs : Finset (Equiv.Perm (Fin q) × Equiv.Perm (Fin q)) := Finset.univ ×ˢ Finset.univ
  let GoodPairs := AllPairs.filter (fun π : Equiv.Perm (Fin q) × Equiv.Perm (Fin q) ↦
    IsPermissiblePair K (fun r ↦ (e_A (π.1 r)).1) (fun s ↦ (e_B (π.2 s)).1))
  let BadPairs := AllPairs.filter (fun π : Equiv.Perm (Fin q) × Equiv.Perm (Fin q) ↦
    ¬ IsPermissiblePair K (fun r ↦ (e_A (π.1 r)).1) (fun s ↦ (e_B (π.2 s)).1))
  have hAll_card : #AllPairs = Nat.factorial q * Nat.factorial q := by
    simp [AllPairs, Fintype.card_perm, Fintype.card_fin]
  have hpart : #GoodPairs + #BadPairs = Nat.factorial q * Nat.factorial q := by
    have h := Finset.card_filter_add_card_filter_not (s := AllPairs)
      (p := fun π : Equiv.Perm (Fin q) × Equiv.Perm (Fin q) ↦
        IsPermissiblePair K (fun r ↦ (e_A (π.1 r)).1) (fun s ↦ (e_B (π.2 s)).1))
    rw [hAll_card] at h
    exact h
  have h2Bad : 2 * #BadPairs ≤ Nat.factorial q * Nat.factorial q := by
    rcases Nat.eq_zero_or_pos K with rfl | hK_pos
    · have hEmpty : BadPairs = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro π _ hnot
        apply hnot
        intro i _ hi1 hiK
        omega
      change 2 * #BadPairs ≤ _
      rw [hEmpty, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
    · obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      have hKq' : K' + 1 ≤ q := by omega
      let BadAt : Fin (K' + 1) × Fin (K' + 1) →
          Finset (Equiv.Perm (Fin q) × Equiv.Perm (Fin q)) :=
        permissibleBadAt (fun r ↦ (e_A r).1) (fun s ↦ (e_B s).1) hKq'
      have hcov : BadPairs ⊆
          (Finset.univ : Finset (Fin (K' + 1) × Fin (K' + 1))).biUnion BadAt := by
        intro π hπ
        rcases Finset.mem_filter.mp hπ with ⟨_, hnot⟩
        rw [isPermissiblePair_def] at hnot
        push Not at hnot
        obtain ⟨i, j, hi1, hiK, hj1, hjK, hsum⟩ := hnot
        have hiK' : i ≤ K' + 1 := hiK.trans (min_le_left (K' + 1) q)
        have hjK' : j ≤ K' + 1 := hjK.trans (min_le_left (K' + 1) q)
        let p : Fin (K' + 1) × Fin (K' + 1) := (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩)
        have hi_eq : (⟨p.1.1, lt_of_lt_of_le p.1.2 hKq'⟩ : Fin q) = ⟨i - 1, by omega⟩ :=
          Fin.ext rfl
        have hj_eq : (⟨p.2.1, lt_of_lt_of_le p.2.2 hKq'⟩ : Fin q) = ⟨j - 1, by omega⟩ :=
          Fin.ext rfl
        refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _,
          (mem_permissibleBadAt_iff _ _ hKq' p π).mpr ?_⟩
        exact hi_eq ▸ hj_eq ▸ hsum
      have hBad_le_sum : #BadPairs ≤ ∑ p : Fin (K' + 1) × Fin (K' + 1), #(BadAt p) :=
        (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      have h00 : 4 * #(BadAt (0, 0)) ≤ Nat.factorial q * Nat.factorial q := by
        have h1 := card_permissibleBadAt_le_left hKq' hTA e_A e_B (0, 0)
        change #(BadAt (0, 0)) * Nat.choose q 1 ≤ _ at h1
        rw [Nat.choose_one_right] at h1
        have h2 : 4 * #(BadAt (0, 0)) ≤ #(BadAt (0, 0)) * q := by
          rw [mul_comm 4 _]
          exact Nat.mul_le_mul_left _ (by omega)
        exact h2.trans h1
      have hRow : ∀ r : Fin K',
          (∑ j : Fin (K' + 1), #(BadAt (r.succ, j))) * Nat.choose q (r.1 + 2) ≤
            (K' + 1) * (Nat.factorial q * Nat.factorial q) := by
        intro r
        rw [Finset.sum_mul]
        calc
          ∑ j : Fin (K' + 1), #(BadAt (r.succ, j)) * Nat.choose q (r.1 + 2)
            ≤ ∑ _j : Fin (K' + 1), Nat.factorial q * Nat.factorial q :=
              Finset.sum_le_sum fun j _ ↦ by
                have h1 := card_permissibleBadAt_le_left hKq' hTA e_A e_B (r.succ, j)
                simpa only [Fin.val_succ, Nat.add_assoc] using h1
          _ = (K' + 1) * (Nat.factorial q * Nat.factorial q) := by simp
      have hCol : ∀ r : Fin K',
          (∑ i : Fin (K' + 1), #(BadAt (i, r.succ))) * Nat.choose q (r.1 + 2) ≤
            (K' + 1) * (Nat.factorial q * Nat.factorial q) := by
        intro r
        rw [Finset.sum_mul]
        calc
          ∑ i : Fin (K' + 1), #(BadAt (i, r.succ)) * Nat.choose q (r.1 + 2)
            ≤ ∑ _i : Fin (K' + 1), Nat.factorial q * Nat.factorial q :=
              Finset.sum_le_sum fun i _ ↦ by
                have h1 := card_permissibleBadAt_le_right hKq' hTB e_A e_B (i, r.succ)
                simpa only [Fin.val_succ, Nat.add_assoc] using h1
          _ = (K' + 1) * (Nat.factorial q * Nat.factorial q) := by simp
      have hMat := matrix_sum_le_of_bounds hKq (fun p ↦ #(BadAt p))
        (Nat.factorial q * Nat.factorial q) h00 hRow hCol
      exact (Nat.mul_le_mul_left 2 hBad_le_sum).trans hMat
  have h2Good : Nat.factorial q * Nat.factorial q ≤ 2 * #GoodPairs := by omega
  have hGood_ne : GoodPairs.Nonempty := by
    have hfact_pos : 0 < Nat.factorial q * Nat.factorial q :=
      Nat.mul_pos (Nat.factorial_pos q) (Nat.factorial_pos q)
    exact Finset.card_pos.mp (by omega)
  exact ⟨h2Good, hGood_ne⟩

/-- **Permissible pairs uniform probability lower bound**: when `4 * K ≤ q` and `T_A`, `T_B` are
additively dissociated sets of cardinality `q`, the uniform probability that a pair of permutations
`(π_A, π_B)` is `K`-permissible is at least `1 / 2`. -/
theorem permissiblePairs_uniformOn_ge {G : Type*} [AddCommGroup G] {q K : ℕ}
    (hKq : 4 * K ≤ q) {T_A T_B : Finset G} (hTA : AddDissociated (T_A : Set G))
    (hTB : AddDissociated (T_B : Set G)) (e_A : Fin q ≃ T_A) (e_B : Fin q ≃ T_B) :
    (1 / 2 : ℝ) ≤ (@ProbabilityTheory.uniformOn (Equiv.Perm (Fin q) × Equiv.Perm (Fin q)) ⊤
      (Set.univ : Set (Equiv.Perm (Fin q) × Equiv.Perm (Fin q)))
      {π : Equiv.Perm (Fin q) × Equiv.Perm (Fin q) |
        IsPermissiblePair K (fun r ↦ (e_A (π.1 r)).1) (fun s ↦ (e_B (π.2 s)).1)}).toReal := by
  classical
  let _ : MeasurableSpace (Equiv.Perm (Fin q) × Equiv.Perm (Fin q)) := ⊤
  rw [TauCeti.Probability.uniformOn_toReal]
  have hcard := (card_permissiblePairs_ge hKq hTA hTB e_A e_B).1
  let GoodPairs :=
    (Finset.univ ×ˢ Finset.univ : Finset (Equiv.Perm (Fin q) × Equiv.Perm (Fin q))).filter
      (fun π : Equiv.Perm (Fin q) × Equiv.Perm (Fin q) ↦
        IsPermissiblePair K (fun r ↦ (e_A (π.1 r)).1) (fun s ↦ (e_B (π.2 s)).1))
  have hnum : Nat.card {x : Equiv.Perm (Fin q) × Equiv.Perm (Fin q) //
      x ∈ (Set.univ : Set (Equiv.Perm (Fin q) × Equiv.Perm (Fin q))) ∩
        {π | IsPermissiblePair K (fun r ↦ (e_A (π.1 r)).1) (fun s ↦ (e_B (π.2 s)).1)}} =
      #GoodPairs := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg Finset.card ?_
    ext π
    simp [GoodPairs]
  have hden : Nat.card {x : Equiv.Perm (Fin q) × Equiv.Perm (Fin q) // x ∈ (Set.univ : Set _)} =
      Nat.factorial q * Nat.factorial q := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [Fintype.card_perm, Fintype.card_fin]
  rw [hnum, hden]
  have hden_pos : (0 : ℝ) < ((Nat.factorial q * Nat.factorial q : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos q) (Nat.factorial_pos q)
  have hreal : ((Nat.factorial q * Nat.factorial q : ℕ) : ℝ) ≤ 2 * (#GoodPairs : ℝ) := by
    exact_mod_cast hcard
  rw [le_div_iff₀ hden_pos]
  linarith

end Papers.arxiv_2602_19989
