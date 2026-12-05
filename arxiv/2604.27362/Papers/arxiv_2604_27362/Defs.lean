module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, "A note on the parameter
   $\ell$ in Buchbinder--Feldman's deterministic submodular matroid algorithm",
   arXiv:2604.27362, https://arxiv.org/abs/2604.27362. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Buchbinder--Feldman Parameter Tightening (`arXiv:2604.27362`)

This module defines the analytic parameter functions and the non-oblivious local search structures
for Shisheng Li's note *"A note on the parameter $\ell$ in Buchbinder--Feldman's deterministic
submodular matroid algorithm"* (`arXiv:2604.27362`, Sections 1--4):

## Main definitions

- `Papers.arxiv_2604_27362.phi`: the decay factor $\phi(x) = (1 + 1/x)^{-x}$.
- `Papers.arxiv_2604_27362.bfRatio`: the approximation ratio
  $\rho(\ell) = 1 - (1 + 1/\ell)^{-\ell}$ from Section 2 (`main.tex:191`).
- `Papers.arxiv_2604_27362.ellBF`, `Papers.arxiv_2604_27362.ellPS`: the Buchbinder--Feldman
  parameter $\ell_{\mathrm{BF}} = 1 + \lceil 1/\varepsilon \rceil$ (`main.tex:105`) and the
  Pólya--Szegő parameter $\ell_{\mathrm{PS}} = \lceil 1/(2e\varepsilon) \rceil$ (`main.tex:293`).
- `Papers.arxiv_2604_27362.sharpExpArg`, `Papers.arxiv_2604_27362.sharpBound`: the
  asymptotically sharp upper bound $\frac{1}{e}\exp(1/(2x) - 1/(3x^2) + 1/(4x^3))$ from
  Theorem 4 (`thm:sharp`, `main.tex:353-354`).
- `Papers.arxiv_2604_27362.BasePartition`, `Papers.arxiv_2604_27362.bfWeight`,
  `Papers.arxiv_2604_27362.bfPotential`, `Papers.arxiv_2604_27362.IsBFLocalOpt`:
  the $\ell$-bucket base partition and non-oblivious potential for Buchbinder--Feldman's idealized
  local search (`main.tex:91-95, 184-188`).
-/

public section

namespace Papers.arxiv_2604_27362

/-! ## Analytic parameter functions -/

/-- The approximation-gap factor $\phi(x) = (1 + 1/x)^{-x}$ for real $x$ (`main.tex:415`). -/
noncomputable def phi (x : ℝ) : ℝ :=
  (1 + 1 / x) ^ (-x)

/-- The Buchbinder--Feldman approximation ratio $\rho(\ell) = 1 - (1 + 1/\ell)^{-\ell}$
(`main.tex:191`). -/
noncomputable def bfRatio (ℓ : ℕ) : ℝ :=
  1 - phi ℓ

/-- Buchbinder and Feldman's parameter choice $\ell_{\mathrm{BF}}(\varepsilon) =
1 + \lceil 1/\varepsilon \rceil$ (`main.tex:105, 491`). -/
noncomputable def ellBF (ε : ℝ) : ℕ :=
  1 + ⌈1 / ε⌉₊

/-- The Pólya--Szegő parameter choice $\ell_{\mathrm{PS}}(\varepsilon) =
\lceil 1/(2e\varepsilon) \rceil$ (`main.tex:293, 493`). -/
noncomputable def ellPS (ε : ℝ) : ℕ :=
  ⌈1 / (2 * Real.exp 1 * ε)⌉₊

/-- The cubic exponent $\eta(x) = \frac{1}{2x} - \frac{1}{3x^2} + \frac{1}{4x^3}$ appearing in
Theorem 4 (`thm:sharp`, `main.tex:354, 386`). -/
noncomputable def sharpExpArg (x : ℝ) : ℝ :=
  1 / (2 * x) - 1 / (3 * x ^ 2) + 1 / (4 * x ^ 3)

/-- The asymptotically sharp upper bound $\frac{1}{e}\exp(\frac{1}{2x} - \frac{1}{3x^2} +
\frac{1}{4x^3})$ from Theorem 4 (`thm:sharp`, `main.tex:353-354`). -/
noncomputable def sharpBound (x : ℝ) : ℝ :=
  (Real.exp 1)⁻¹ * Real.exp (sharpExpArg x)

/-! ### Basic API for `phi`, `bfRatio`, `ellBF`, `ellPS`, and `sharpBound` -/

/-- For positive real `x`, `phi x = exp (-x * log (1 + 1 / x))`. -/
theorem phi_eq_exp_neg_mul_log {x : ℝ} (hx : 0 < x) :
    phi x = Real.exp (-x * Real.log (1 + 1 / x)) := by
  have hpos : 0 < 1 + 1 / x := by positivity
  rw [phi, Real.rpow_def_of_pos hpos, mul_comm]

/-- For positive real `x`, `0 < phi x`. -/
theorem phi_pos {x : ℝ} (hx : 0 < x) : 0 < phi x := by
  rw [phi_eq_exp_neg_mul_log hx]
  exact Real.exp_pos _

/-- At `x = 1`, `phi 1 = 1 / 2`. -/
@[simp]
theorem phi_one : phi 1 = 1 / 2 := by
  rw [phi]
  norm_num

/-- For `ℓ : ℕ`, `phi ℓ` equals `(1 + 1 / (ℓ : ℝ)) ^ (-(ℓ : ℤ))`. -/
theorem phi_nat_eq_zpow (ℓ : ℕ) :
    phi (ℓ : ℝ) = (1 + 1 / (ℓ : ℝ)) ^ (-(ℓ : ℤ)) := by
  rw [phi, ← Real.rpow_intCast]
  simp

/-- For `ℓ : ℕ`, `phi ℓ` equals `((1 + 1 / (ℓ : ℝ)) ^ ℓ)⁻¹`. -/
theorem phi_nat_eq_inv_pow (ℓ : ℕ) :
    phi (ℓ : ℝ) = ((1 + 1 / (ℓ : ℝ)) ^ ℓ)⁻¹ := by
  rw [phi_nat_eq_zpow, zpow_neg, zpow_natCast]

/-- Unfolding lemma for `bfRatio`. -/
theorem bfRatio_eq (ℓ : ℕ) : bfRatio ℓ = 1 - phi ℓ := by
  rw [bfRatio]

/-- Unfolding lemma for `sharpExpArg`. -/
theorem sharpExpArg_eq (x : ℝ) :
    sharpExpArg x = 1 / (2 * x) - 1 / (3 * x ^ 2) + 1 / (4 * x ^ 3) := by
  rw [sharpExpArg]

/-- Unfolding lemma for `sharpBound`. -/
theorem sharpBound_eq (x : ℝ) :
    sharpBound x = (Real.exp 1)⁻¹ * Real.exp (sharpExpArg x) := by
  rw [sharpBound]

/-- For `ε > 0`, `2 ≤ ellBF ε`. -/
theorem two_le_ellBF {ε : ℝ} (hε : 0 < ε) : 2 ≤ ellBF ε := by
  have h1 : 1 ≤ ⌈1 / ε⌉₊ := Nat.one_le_iff_ne_zero.mpr <| by
    intro h0
    have hle : 1 / ε ≤ 0 := by
      rw [← Nat.cast_zero, ← h0]
      exact Nat.le_ceil (1 / ε)
    linarith [one_div_pos.mpr hε]
  dsimp [ellBF]
  omega

/-- `1 + 1 / ε ≤ (ellBF ε : ℝ)`. -/
theorem one_add_inv_le_ellBF (ε : ℝ) :
    1 + 1 / ε ≤ (ellBF ε : ℝ) := by
  dsimp [ellBF]
  push_cast
  linarith [Nat.le_ceil (1 / ε)]

/-- For a positive integer reciprocal `ε = 1 / k`, `ellBF (1 / k) = 1 + k`. -/
theorem ellBF_inv_nat {k : ℕ} (hk : 1 ≤ k) :
    ellBF (1 / (k : ℝ)) = 1 + k := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hdiv : (1 : ℝ) / (1 / (k : ℝ)) = (k : ℝ) := by field_simp
  rw [ellBF, hdiv, Nat.ceil_natCast]

/-- Characterization of `ellPS` as `⌈1 / (2 * e * ε)⌉₊`. -/
theorem ellPS_eq_ceil (ε : ℝ) :
    ellPS ε = ⌈1 / (2 * Real.exp 1 * ε)⌉₊ := by
  rw [ellPS]

/-- For `ε > 0`, `1 ≤ ellPS ε`. -/
theorem one_le_ellPS {ε : ℝ} (hε : 0 < ε) : 1 ≤ ellPS ε := by
  have hpos : 0 < 1 / (2 * Real.exp 1 * ε) := by positivity
  exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have h1 := Nat.le_ceil (1 / (2 * Real.exp 1 * ε))
    have h2 : ((⌈1 / (2 * Real.exp 1 * ε)⌉₊ : ℕ) : ℝ) = 0 := by exact_mod_cast h0
    linarith

/-- `1 / (2 * e * ε) ≤ (ellPS ε : ℝ)`. -/
theorem inv_two_exp_mul_le_ellPS (ε : ℝ) :
    1 / (2 * Real.exp 1 * ε) ≤ (ellPS ε : ℝ) :=
  Nat.le_ceil _

/-- For `ε > 0`, `(ellPS ε : ℝ) < 1 / (2 * e * ε) + 1`. -/
theorem ellPS_lt_inv_two_exp_mul_add_one {ε : ℝ} (hε : 0 < ε) :
    (ellPS ε : ℝ) < 1 / (2 * Real.exp 1 * ε) + 1 :=
  Nat.ceil_lt_add_one (by positivity)

/-- For `ε > 0`, `1 / (2 * e * (ellPS ε : ℝ)) ≤ ε`. -/
theorem inv_two_exp_ellPS_le {ε : ℝ} (hε : 0 < ε) :
    1 / (2 * Real.exp 1 * (ellPS ε : ℝ)) ≤ ε := by
  have hℓ : (0 : ℝ) < (ellPS ε : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (one_le_ellPS hε)
  have hceil : 1 / (2 * Real.exp 1 * ε) ≤ (ellPS ε : ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ 2 * Real.exp 1 * ε * (ellPS ε : ℝ) := by
    have hdenom : 0 < 2 * Real.exp 1 * ε := by positivity
    rwa [div_le_iff₀ hdenom, mul_comm] at hceil
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ## Non-oblivious local search base partitions for Buchbinder--Feldman [BF24, Prop. 1.1] -/

section LocalSearch

variable {α : Type*} [DecidableEq α]

/-- A partition of a base of a matroid `M` into `ℓ` pairwise disjoint finite buckets
$S_1, \dots, S_\ell$, representing a state of Buchbinder--Feldman's idealized non-oblivious
local search (`main.tex:91-95, 184-188`). -/
@[ext]
structure BasePartition (M : Matroid α) (ℓ : ℕ) where
  /-- The `ℓ` disjoint buckets $S_1, \dots, S_\ell$. -/
  bucket : Fin ℓ → Finset α
  /-- Distinct buckets are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (bucket i) (bucket j)
  /-- The union $S_{[\ell]} = \bigcup_{i=1}^\ell S_i$ is a base of `M`. -/
  isBase_union : M.IsBase ((Finset.univ.biUnion bucket : Finset α) : Set α)

/-- For `A ⊆ Fin ℓ`, `P.subsetUnion A` is the partial union $S_A = \bigcup_{i \in A} S_i$. -/
def BasePartition.subsetUnion {M : Matroid α} {ℓ : ℕ}
    (P : BasePartition M ℓ) (A : Finset (Fin ℓ)) : Finset α :=
  A.biUnion P.bucket

/-- The combined base $S_{[\ell]} = \bigcup_{i=1}^\ell S_i$ of a base partition `P`. -/
def BasePartition.total {M : Matroid α} {ℓ : ℕ} (P : BasePartition M ℓ) : Finset α :=
  P.subsetUnion Finset.univ

/-- Membership characterization of `P.subsetUnion A`. -/
theorem BasePartition.mem_subsetUnion {M : Matroid α} {ℓ : ℕ}
    (P : BasePartition M ℓ) {A : Finset (Fin ℓ)} {x : α} :
    x ∈ P.subsetUnion A ↔ ∃ i ∈ A, x ∈ P.bucket i := by
  simp [BasePartition.subsetUnion]

/-- `P.subsetUnion ∅ = ∅`. -/
@[simp]
theorem BasePartition.subsetUnion_empty {M : Matroid α} {ℓ : ℕ} (P : BasePartition M ℓ) :
    P.subsetUnion ∅ = ∅ := by
  simp [BasePartition.subsetUnion]

/-- `P.subsetUnion Finset.univ = P.total`. -/
@[simp]
theorem BasePartition.subsetUnion_univ {M : Matroid α} {ℓ : ℕ} (P : BasePartition M ℓ) :
    P.subsetUnion Finset.univ = P.total := by
  rw [BasePartition.total]

/-- Summing a function over each bucket equals summing it over `P.total`. -/
theorem BasePartition.sum_buckets_eq_sum_total {M : Matroid α} {ℓ : ℕ}
    (P : BasePartition M ℓ) (g : α → ℝ) :
    ∑ j : Fin ℓ, ∑ u ∈ P.bucket j, g u = ∑ u ∈ P.total, g u := by
  unfold BasePartition.total BasePartition.subsetUnion
  rw [Finset.sum_biUnion]
  intro i _ j _ hij
  exact P.pairwise_disjoint hij

/-- `P.total` is a base of `M`. -/
theorem BasePartition.isBase_total {M : Matroid α} {ℓ : ℕ} (P : BasePartition M ℓ) :
    M.IsBase (P.total : Set α) :=
  P.isBase_union

/-- Every bucket is contained in `P.total`. -/
theorem BasePartition.bucket_subset_total {M : Matroid α} {ℓ : ℕ}
    (P : BasePartition M ℓ) (i : Fin ℓ) :
    P.bucket i ⊆ P.total := by
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩

/-- Every partial union `P.subsetUnion A` is contained in `P.total`. -/
theorem BasePartition.subsetUnion_subset_total {M : Matroid α} {ℓ : ℕ}
    (P : BasePartition M ℓ) (A : Finset (Fin ℓ)) :
    P.subsetUnion A ⊆ P.total :=
  Finset.biUnion_subset_biUnion_of_subset_left P.bucket (Finset.subset_univ A)

/-- For `j ∈ A`, `P.subsetUnion (A.erase j)` and `P.bucket j` are disjoint. -/
theorem BasePartition.disjoint_subsetUnion_erase_bucket {M : Matroid α} {ℓ : ℕ}
    (P : BasePartition M ℓ) {A : Finset (Fin ℓ)} (j : Fin ℓ) :
    Disjoint (P.subsetUnion (A.erase j)) (P.bucket j) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases Finset.mem_biUnion.mp hx1 with ⟨i, hi, hxi⟩
  have hij : i ≠ j := (Finset.mem_erase.mp hi).1
  exact Finset.disjoint_left.mp (P.pairwise_disjoint hij) hxi hx2

/-- For `j ∈ A`, `P.subsetUnion A = P.subsetUnion (A.erase j) ∪ P.bucket j`. -/
theorem BasePartition.subsetUnion_eq_erase_union {M : Matroid α} {ℓ : ℕ}
    (P : BasePartition M ℓ) {A : Finset (Fin ℓ)} {j : Fin ℓ} (hj : j ∈ A) :
    P.subsetUnion A = P.subsetUnion (A.erase j) ∪ P.bucket j := by
  ext x
  simp only [BasePartition.subsetUnion, Finset.mem_biUnion, Finset.mem_union, Finset.mem_erase]
  constructor
  · rintro ⟨i, hi, hxi⟩
    by_cases hij : i = j
    · right; rwa [← hij]
    · left; exact ⟨i, ⟨hij, hi⟩, hxi⟩
  · rintro (⟨i, ⟨_, hi⟩, hxi⟩ | hxj)
    · exact ⟨i, hi, hxi⟩
    · exact ⟨j, hj, hxj⟩

/-- Single-element local swap in a base partition: remove `u ∈ P.bucket j` and insert `v` into
bucket `k`, where either `v = u` or `v ∉ P.total` and `insert v (P.total \ {u})` is a base. -/
def BasePartition.swap {M : Matroid α} {ℓ : ℕ} (P : BasePartition M ℓ)
    {j : Fin ℓ} {u : α} (hu : u ∈ P.bucket j) (k : Fin ℓ) {v : α}
    (hv : v = u ∨ v ∉ P.total)
    (hbase : M.IsBase (insert v ((P.total : Set α) \ {u}))) :
    BasePartition M ℓ where
  bucket i :=
    let s := if i = j then (P.bucket i).erase u else P.bucket i
    if i = k then insert v s else s
  pairwise_disjoint := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hmem_orig : ∀ {i}, x ≠ v →
        x ∈ (if i = k then insert v (if i = j then (P.bucket i).erase u else P.bucket i)
             else (if i = j then (P.bucket i).erase u else P.bucket i)) →
        x ∈ P.bucket i := by
      intro i hxv hx
      split_ifs at hx with hik hij hij
      · exact Finset.mem_of_mem_erase ((Finset.mem_insert.mp hx).resolve_left hxv)
      · exact (Finset.mem_insert.mp hx).resolve_left hxv
      · exact Finset.mem_of_mem_erase hx
      · exact hx
    by_cases hxv : x = v
    · subst hxv
      have hnot_other : ∀ {i}, i ≠ k →
          x ∉ (if i = k then insert x (if i = j then (P.bucket i).erase u else P.bucket i)
               else (if i = j then (P.bucket i).erase u else P.bucket i)) := by
        intro i hik hx
        simp only [hik, ↓reduceIte] at hx
        rcases hv with rfl | hv_not
        · by_cases hij : i = j
          · simp only [hij, ↓reduceIte] at hx
            exact (Finset.mem_erase.mp hx).1 rfl
          · simp only [hij, ↓reduceIte] at hx
            exact Finset.disjoint_left.mp (P.pairwise_disjoint hij) hx hu
        · apply hv_not
          have hxi : x ∈ P.bucket i := by
            split_ifs at hx
            · exact Finset.mem_of_mem_erase hx
            · exact hx
          exact P.bucket_subset_total i hxi
      by_cases h1 : i₁ = k
      · exact hnot_other (h1 ▸ hne.symm) hx2
      · exact hnot_other h1 hx1
    · exact Finset.disjoint_left.mp (P.pairwise_disjoint hne)
        (hmem_orig hxv hx1) (hmem_orig hxv hx2)
  isBase_union := by
    have hunion :
        (Finset.univ.biUnion fun i ↦
          let s := if i = j then (P.bucket i).erase u else P.bucket i
          if i = k then insert v s else s) =
        insert v (P.total.erase u) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase, BasePartition.total, BasePartition.subsetUnion]
      constructor
      · rintro ⟨i, hi⟩
        by_cases hxv : x = v
        · exact Or.inl hxv
        · right
          split_ifs at hi with hik hij hij
          · rcases Finset.mem_insert.mp hi with rfl | h'
            · exact absurd rfl hxv
            · exact ⟨(Finset.mem_erase.mp h').1, ⟨i, Finset.mem_of_mem_erase h'⟩⟩
          · rcases Finset.mem_insert.mp hi with rfl | h'
            · exact absurd rfl hxv
            · refine ⟨?_, ⟨i, h'⟩⟩
              rintro rfl
              exact Finset.disjoint_left.mp (P.pairwise_disjoint hij) h' hu
          · exact ⟨(Finset.mem_erase.mp hi).1, ⟨i, Finset.mem_of_mem_erase hi⟩⟩
          · refine ⟨?_, ⟨i, hi⟩⟩
            rintro rfl
            exact Finset.disjoint_left.mp (P.pairwise_disjoint hij) hi hu
      · rintro (rfl | ⟨hxu, i, hxi⟩)
        · refine ⟨k, ?_⟩
          simp
        · refine ⟨i, ?_⟩
          split_ifs
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxu, hxi⟩)
          · exact Finset.mem_insert_of_mem hxi
          · exact Finset.mem_erase.mpr ⟨hxu, hxi⟩
          · exact hxi
    rw [hunion]
    simpa [Finset.coe_insert, Finset.coe_erase] using hbase

/-- Effect of `BasePartition.swap` on any partial union `subsetUnion A`. -/
theorem BasePartition.swap_subsetUnion {M : Matroid α} {ℓ : ℕ} (P : BasePartition M ℓ)
    {j : Fin ℓ} {u : α} (hu : u ∈ P.bucket j) (k : Fin ℓ) {v : α}
    (hv : v = u ∨ v ∉ P.total)
    (hbase : M.IsBase (insert v ((P.total : Set α) \ {u})))
    (A : Finset (Fin ℓ)) :
    (P.swap hu k hv hbase).subsetUnion A =
      let S := if j ∈ A then (P.subsetUnion A).erase u else P.subsetUnion A
      if k ∈ A then insert v S else S := by
  ext x
  simp only [BasePartition.subsetUnion, BasePartition.swap, Finset.mem_biUnion]
  by_cases hkA : k ∈ A <;> by_cases hjA : j ∈ A <;>
    simp only [hkA, hjA, ↓reduceIte, Finset.mem_insert, Finset.mem_erase, Finset.mem_biUnion]
  · constructor
    · rintro ⟨i, hiA, hxi⟩
      by_cases hxv : x = v
      · exact Or.inl hxv
      · right
        split_ifs at hxi with hik hij hij
        · rcases Finset.mem_insert.mp hxi with rfl | h'
          · exact absurd rfl hxv
          · exact ⟨(Finset.mem_erase.mp h').1, ⟨i, hiA, Finset.mem_of_mem_erase h'⟩⟩
        · rcases Finset.mem_insert.mp hxi with rfl | h'
          · exact absurd rfl hxv
          · exact ⟨fun h ↦ Finset.disjoint_left.mp (P.pairwise_disjoint hij) (h ▸ h') hu,
              ⟨i, hiA, h'⟩⟩
        · exact ⟨(Finset.mem_erase.mp hxi).1, ⟨i, hiA, Finset.mem_of_mem_erase hxi⟩⟩
        · exact ⟨fun h ↦ Finset.disjoint_left.mp (P.pairwise_disjoint hij) (h ▸ hxi) hu,
            ⟨i, hiA, hxi⟩⟩
    · rintro (rfl | ⟨hxu, i, hiA, hxi⟩)
      · exact ⟨k, hkA, by simp⟩
      · refine ⟨i, hiA, ?_⟩
        split_ifs
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxu, hxi⟩)
        · exact Finset.mem_insert_of_mem hxi
        · exact Finset.mem_erase.mpr ⟨hxu, hxi⟩
        · exact hxi
  · constructor
    · rintro ⟨i, hiA, hxi⟩
      have hij : i ≠ j := fun h ↦ hjA (h ▸ hiA)
      by_cases hxv : x = v
      · exact Or.inl hxv
      · right
        simp only [hij, ↓reduceIte] at hxi
        by_cases hik : i = k
        · subst hik
          simp only [↓reduceIte] at hxi
          exact ⟨i, hiA, (Finset.mem_insert.mp hxi).resolve_left hxv⟩
        · simp only [hik, ↓reduceIte] at hxi
          exact ⟨i, hiA, hxi⟩
    · rintro (rfl | ⟨i, hiA, hxi⟩)
      · exact ⟨k, hkA, by simp⟩
      · have hij : i ≠ j := fun h ↦ hjA (h ▸ hiA)
        refine ⟨i, hiA, ?_⟩
        simp only [hij, ↓reduceIte]
        split_ifs
        · exact Finset.mem_insert_of_mem hxi
        · exact hxi
  · constructor
    · rintro ⟨i, hiA, hxi⟩
      have hik : i ≠ k := fun h ↦ hkA (h ▸ hiA)
      simp only [hik, ↓reduceIte] at hxi
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte] at hxi
        exact ⟨(Finset.mem_erase.mp hxi).1, ⟨i, hiA, Finset.mem_of_mem_erase hxi⟩⟩
      · simp only [hij, ↓reduceIte] at hxi
        exact ⟨fun h ↦ Finset.disjoint_left.mp (P.pairwise_disjoint hij) (h ▸ hxi) hu,
          ⟨i, hiA, hxi⟩⟩
    · rintro ⟨hxu, i, hiA, hxi⟩
      have hik : i ≠ k := fun h ↦ hkA (h ▸ hiA)
      refine ⟨i, hiA, ?_⟩
      simp only [hik, ↓reduceIte]
      split_ifs
      · exact Finset.mem_erase.mpr ⟨hxu, hxi⟩
      · exact hxi
  · constructor
    · rintro ⟨i, hiA, hxi⟩
      have hik : i ≠ k := fun h ↦ hkA (h ▸ hiA)
      have hij : i ≠ j := fun h ↦ hjA (h ▸ hiA)
      simp only [hij, hik, ↓reduceIte] at hxi
      exact ⟨i, hiA, hxi⟩
    · rintro ⟨i, hiA, hxi⟩
      have hik : i ≠ k := fun h ↦ hkA (h ▸ hiA)
      have hij : i ≠ j := fun h ↦ hjA (h ▸ hiA)
      exact ⟨i, hiA, by simp [hik, hij, hxi]⟩

/-- The Buchbinder--Feldman potential weight
$\alpha_b = \frac{1}{\ell \binom{\ell - 1}{b - 1}} (1 + 1/\ell)^{b - 1}$ for $1 \le b \le \ell$,
and $0$ otherwise. -/
noncomputable def bfWeight (ℓ b : ℕ) : ℝ :=
  if 1 ≤ b ∧ b ≤ ℓ then
    ((ℓ : ℝ) * ((ℓ - 1).choose (b - 1) : ℝ))⁻¹ * (1 + 1 / (ℓ : ℝ)) ^ (b - 1)
  else
    0

/-- `bfWeight ℓ b` is always non-negative. -/
theorem bfWeight_nonneg (ℓ b : ℕ) : 0 ≤ bfWeight ℓ b := by
  unfold bfWeight
  split_ifs
  · positivity
  · exact le_rfl

/-- `bfWeight ℓ 0 = 0`. -/
@[simp]
theorem bfWeight_zero (ℓ : ℕ) : bfWeight ℓ 0 = 0 := by
  simp [bfWeight]

/-- For `1 ≤ ℓ`, `bfWeight ℓ 1 = (ℓ : ℝ)⁻¹`. -/
theorem bfWeight_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : bfWeight ℓ 1 = (ℓ : ℝ)⁻¹ := by
  simp [bfWeight, hℓ]

/-- For `1 ≤ ℓ`, `bfWeight ℓ ℓ = (ℓ : ℝ)⁻¹ * (1 + 1 / (ℓ : ℝ)) ^ (ℓ - 1)`. -/
theorem bfWeight_self {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    bfWeight ℓ ℓ = (ℓ : ℝ)⁻¹ * (1 + 1 / (ℓ : ℝ)) ^ (ℓ - 1) := by
  simp [bfWeight, hℓ]

/-- For `b > ℓ`, `bfWeight ℓ b = 0`. -/
theorem bfWeight_of_gt {ℓ b : ℕ} (hb : ℓ < b) : bfWeight ℓ b = 0 := by
  have hnot : ¬ (1 ≤ b ∧ b ≤ ℓ) := fun h ↦ Nat.not_le_of_lt hb h.2
  simp [bfWeight, hnot]

/-- For `1 ≤ b ≤ ℓ`, `bfWeight ℓ b` equals the explicit binomial weight formula. -/
theorem bfWeight_of_mem_Icc {ℓ b : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ ℓ) :
    bfWeight ℓ b =
      ((ℓ : ℝ) * ((ℓ - 1).choose (b - 1) : ℝ))⁻¹ * (1 + 1 / (ℓ : ℝ)) ^ (b - 1) := by
  simp [bfWeight, hb1, hb2]

/-- The Buchbinder--Feldman non-oblivious potential
$g(S_1, \dots, S_\ell) = \sum_{A \subseteq [\ell]} \alpha_{|A|} f(S_A)$
(requiring $2^\ell$ value-oracle queries on $f$, `main.tex:114-116, 485-486`). -/
noncomputable def bfPotential {M : Matroid α} {ℓ : ℕ}
    (f : Finset α → ℝ) (P : BasePartition M ℓ) : ℝ :=
  ∑ A : Finset (Fin ℓ), bfWeight ℓ A.card * f (P.subsetUnion A)

/-- Difference of `bfPotential f` between two base partitions `P` and `Q`. -/
theorem bfPotential_sub {M : Matroid α} {ℓ : ℕ}
    (f : Finset α → ℝ) (P Q : BasePartition M ℓ) :
    bfPotential f P - bfPotential f Q =
      ∑ A : Finset (Fin ℓ), bfWeight ℓ A.card * (f (P.subsetUnion A) - f (Q.subsetUnion A)) := by
  unfold bfPotential
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ by ring

/-- A base partition `P` is locally optimal for `bfPotential f` if no single-element exchange
(or bucket move) increases `bfPotential f`. -/
def IsBFLocalOpt {M : Matroid α} {ℓ : ℕ}
    (f : Finset α → ℝ) (P : BasePartition M ℓ) : Prop :=
  ∀ (j : Fin ℓ) (u : α) (hu : u ∈ P.bucket j) (k : Fin ℓ) (v : α)
    (hv : v = u ∨ v ∉ P.total)
    (hbase : M.IsBase (insert v ((P.total : Set α) \ {u}))),
    bfPotential f (P.swap hu k hv hbase) ≤ bfPotential f P

/-- Characterization of `IsBFLocalOpt`. -/
theorem isBFLocalOpt_iff {M : Matroid α} {ℓ : ℕ}
    {f : Finset α → ℝ} {P : BasePartition M ℓ} :
    IsBFLocalOpt f P ↔
      ∀ (j : Fin ℓ) (u : α) (hu : u ∈ P.bucket j) (k : Fin ℓ) (v : α)
        (hv : v = u ∨ v ∉ P.total)
        (hbase : M.IsBase (insert v ((P.total : Set α) \ {u}))),
        bfPotential f (P.swap hu k hv hbase) ≤ bfPotential f P := by
  rw [IsBFLocalOpt]

end LocalSearch

end Papers.arxiv_2604_27362
