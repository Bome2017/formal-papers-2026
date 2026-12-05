module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengfeng Liu, Chunming Tang, Cuiling Fan,
   Zhengchun Zhou, "When Do Subset Sums in Finite Abelian Groups Support $2$-Designs?",
   arXiv:2607.24426, https://arxiv.org/abs/2607.24426. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2607_24426.Preliminaries

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Characterization of Subset-Sum $1$-Designs

This module formalizes Subsection 3.1 of Liu, Tang, Fan, and Zhou (`arXiv:2607.24426`),
characterizing when the subset-sum block family `subsetSumBlocks G k x` on a finite additive
abelian group `G` forms a $1$-design, deriving the necessary divisibility condition
`1 < Nat.gcd k (Monoid.exponent (Multiplicative G))`, and specializing the criterion to finite
abelian $p$-groups.

## Main declarations

- `replicationNumber`, `replicationNumber_def`, `replicationNumber_eq`,
  `isBlockDesign_one_subsetSumBlocks_iff`, `isBlockDesign_one_subsetSumBlocks_const_iff`,
  `isTDesign_one_subsetSumBlocks_iff`: replication numbers `r_k^x(g)` and equivalence between
  $1$-designs and constancy of `r_k^x`.
- `replicationNumber_eq_subsetSumCount_erase_zero`: translation-and-puncturing identity
  `r_k^x(g) = N(G \ {0}, k - 1, x - k • g)`.
- `isUnit_one_add_powerSeries_X`, `coeff_inv_one_add_powerSeries_X`,
  `punctured_prod_charVal_powerSeries`, `coeff_one_sub_neg_X_pow_div_one_add_X`,
  `coeff_one_sub_neg_X_pow_div_one_add_X_ne_zero`: formal power series evaluation and
  nonvanishing of `Coef_{k-1} { (1 - (-Z)^d)^{n/d} / (1 + Z) }`.
- `powCharFiber`, `powCharFiber_def`, `mem_powCharFiber_iff`, `one_design_criterion`:
  character-fiber characterization of subset-sum $1$-designs.
- `one_lt_gcd_exponent_of_isBlockDesign_one`, `one_lt_gcd_addExponent_of_isBlockDesign_one`:
  necessary condition `gcd(k, exp(G)) > 1` for subset-sum $1$-designs with `2 ≤ k ≤ |G| - 1`.
- `p_group_one_design_criterion`: explicit characterization for finite abelian $p$-groups of
  exponent `p^α` with `k = p^h u`, `gcd(u, p) = 1`.

## Source correspondence

- `2-design_final.tex` (`arXiv:2607.24426`), Subsection 3.1:
  - Definition of `r_k^x(g)` and Lemma `\label{lem:punctured-subset-count}`:
    `replicationNumber`, `replicationNumber_eq_subsetSumCount_erase_zero`.
  - Equation `\eqref{eq:punctured-coefficient}`: `punctured_prod_charVal_powerSeries`,
    `coeff_one_sub_neg_X_pow_div_one_add_X`, `coeff_one_sub_neg_X_pow_div_one_add_X_ne_zero`.
  - Theorem `\label{thm:one-design-criterion}` (Equation `\eqref{eq:one-design-criterion}`):
    `powCharFiber`, `one_design_criterion`.
  - Proposition `\label{prop:coprime-k-exponent}`: `one_lt_gcd_exponent_of_isBlockDesign_one`,
    `one_lt_gcd_addExponent_of_isBlockDesign_one`.
  - Remark `\label{rem:p-group-one-design}` (Equation `\eqref{eq:p-group-fibre-sum}`):
    `p_group_one_design_criterion`.
-/

@[expose] public section

namespace Papers.arxiv_2607_24426

/-! ### 1. Replication Numbers and Punctured Subset-Sum Enumeration -/

section ReplicationNumbers

/-- The replication number `r_k^x(g) = #{B ∈ ℬ_k^x : g ∈ B}` counting `k`-subsets of `G` with
sum `x` that contain `g`. -/
noncomputable def replicationNumber (G : Type*) [Fintype G] [AddCommMonoid G]
    (k : ℕ) (x : G) (g : G) : ℕ :=
  by classical exact ((subsetSumBlocks G k x).filter (fun B ↦ g ∈ B)).card

/-- Definitional unfolding of `replicationNumber` without requiring `[DecidableEq G]`. -/
lemma replicationNumber_def (G : Type*) [Fintype G] [AddCommMonoid G] (k : ℕ) (x : G) (g : G) :
    replicationNumber G k x g =
      (by classical exact ((subsetSumBlocks G k x).filter (fun B ↦ g ∈ B)).card) := rfl

/-- Explicit formula for `replicationNumber` using `[DecidableEq G]`. -/
@[simp, grind =]
lemma replicationNumber_eq {G : Type*} [Fintype G] [AddCommMonoid G] [DecidableEq G]
    (k : ℕ) (x : G) (g : G) :
    replicationNumber G k x g = ((subsetSumBlocks G k x).filter (fun B ↦ g ∈ B)).card := by
  rw [replicationNumber_def]; congr!

/-- The subset-sum block family `subsetSumBlocks G k x` forms a `1`-`(|G|, k, r)` block design
if and only if every `g : G` has replication number `r`. -/
lemma isBlockDesign_one_subsetSumBlocks_iff {G : Type*} [Fintype G] [AddCommMonoid G]
    (k r : ℕ) (x : G) :
    IsBlockDesign 1 (Fintype.card G) k r (subsetSumBlocks G k x) ↔
      ∀ g : G, replicationNumber G k x g = r := by
  classical
  rw [isBlockDesign_iff]
  refine ⟨fun ⟨_, _, hT⟩ g ↦ ?_, fun hr ↦ ⟨rfl, fun B hB ↦ (mem_subsetSumBlocks.mp hB).1, ?_⟩⟩
  · have hsing : ({g} : Finset G).card = 1 := Finset.card_singleton g
    have hfilt : (subsetSumBlocks G k x).filter ({g} ⊆ ·) =
        (subsetSumBlocks G k x).filter (fun B ↦ g ∈ B) := by
      ext B
      simp only [Finset.mem_filter, Finset.singleton_subset_iff]
    rw [replicationNumber_eq, ← hfilt]
    exact hT {g} hsing
  · intro T hT
    obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp hT
    have hfilt : (subsetSumBlocks G k x).filter ({g} ⊆ ·) =
        (subsetSumBlocks G k x).filter (fun B ↦ g ∈ B) := by
      ext B
      simp only [Finset.mem_filter, Finset.singleton_subset_iff]
    rw [hfilt, ← replicationNumber_eq]
    exact hr g

/-- `subsetSumBlocks G k x` forms a `1`-design for some replication number `r : ℕ` if and only if
the replication number `g ↦ replicationNumber G k x g` is constant on `G`. -/
lemma isBlockDesign_one_subsetSumBlocks_const_iff {G : Type*} [Fintype G] [AddCommMonoid G]
    (k : ℕ) (x : G) :
    (∃ r : ℕ, IsBlockDesign 1 (Fintype.card G) k r (subsetSumBlocks G k x)) ↔
      ∀ g h : G, replicationNumber G k x g = replicationNumber G k x h := by
  simp_rw [isBlockDesign_one_subsetSumBlocks_iff]
  exact ⟨fun ⟨r, hr⟩ g h ↦ (hr g).trans (hr h).symm,
    fun hconst ↦ ⟨replicationNumber G k x 0, fun g ↦ hconst g 0⟩⟩

/-- Equivalence of `Finset.IsTDesign 1` on `subsetSumBlocks G k x` with positive constant
replication number. -/
lemma isTDesign_one_subsetSumBlocks_iff {G : Type*} [Fintype G] [AddCommMonoid G]
    (k r : ℕ) (x : G) :
    (subsetSumBlocks G k x).IsTDesign 1 (Fintype.card G) k r ↔
      0 < r ∧ ∀ g : G, replicationNumber G k x g = r := by
  rw [isTDesign_iff_isBlockDesign_and_pos, isBlockDesign_one_subsetSumBlocks_iff, and_comm]

/-- When `0 < r`, `Finset.IsTDesign 1` on `subsetSumBlocks G k x` coincides with
`IsBlockDesign 1`. -/
lemma isTDesign_one_subsetSumBlocks_of_pos_iff {G : Type*} [Fintype G] [AddCommMonoid G]
    (k : ℕ) {r : ℕ} (hr : 0 < r) (x : G) :
    (subsetSumBlocks G k x).IsTDesign 1 (Fintype.card G) k r ↔
      IsBlockDesign 1 (Fintype.card G) k r (subsetSumBlocks G k x) := by
  rw [isTDesign_iff_isBlockDesign_and_pos]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hr⟩⟩

/-- Translation by `-g` and removal of `0` gives `r_k^x(g) = N(G \ {0}, k - 1, x - k • g)`. -/
theorem replicationNumber_eq_subsetSumCount_erase_zero {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {k : ℕ} (hk : 1 ≤ k) (x g : G) :
    replicationNumber G k x g = subsetSumCount (Finset.univ.erase 0) (k - 1) (x - k • g) := by
  rw [replicationNumber_eq, subsetSumCount_eq]
  refine Finset.card_bij (fun B _ ↦ (B.erase g).image (fun y ↦ y - g))
    (fun B hB ↦ ?_) (fun B₁ hB₁ B₂ hB₂ hEq ↦ ?_) (fun T hT ↦ ?_)
  · simp only [Finset.mem_filter, mem_subsetSumBlocks] at hB
    rcases hB with ⟨⟨hcard, hsum⟩, hgB⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_erase]
      exact ⟨sub_ne_zero.mpr (Finset.ne_of_mem_erase hy), Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injective _ (sub_left_injective),
        Finset.card_erase_of_mem hgB, hcard]
    · rw [Finset.sum_image (fun a _ b _ h ↦ sub_left_injective h)]
      have her := Finset.add_sum_erase B (fun y ↦ y - g) hgB
      rw [sub_self, zero_add] at her
      rw [her, Finset.sum_sub_distrib, hsum, Finset.sum_const, hcard]
  · simp only [Finset.mem_filter, mem_subsetSumBlocks] at hB₁ hB₂
    have her₁ : B₁.erase g = B₂.erase g := by
      ext y
      have hmem : y - g ∈ (B₁.erase g).image (fun z ↦ z - g) ↔
          y - g ∈ (B₂.erase g).image (fun z ↦ z - g) := by rw [hEq]
      simpa only [Finset.mem_image, sub_left_injective.eq_iff, exists_eq_right] using hmem
    rw [← Finset.insert_erase hB₁.2, her₁, Finset.insert_erase hB₂.2]
  · rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    rcases hT with ⟨⟨hTsub, hTcard⟩, hTsum⟩
    have h0not : (0 : G) ∉ T := fun h0 ↦ (Finset.mem_erase.mp (hTsub h0)).1 rfl
    have hgnot : g ∉ T.image (fun z ↦ z + g) := by
      rw [Finset.mem_image]
      rintro ⟨z, hz, hzg⟩
      exact h0not ((by simpa using hzg : z = 0) ▸ hz)
    refine ⟨insert g (T.image (fun z ↦ z + g)), ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_subsetSumBlocks, Finset.mem_insert_self, and_true]
      refine ⟨?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hgnot,
          Finset.card_image_of_injective _ (add_left_injective g), hTcard]
        omega
      · rw [Finset.sum_insert hgnot,
          Finset.sum_image (fun a _ b _ h ↦ add_left_injective g h),
          Finset.sum_add_distrib, Finset.sum_const, hTcard, hTsum,
          ← add_assoc, add_comm g (x - k • g), add_assoc, ← succ_nsmul',
          Nat.sub_add_cancel hk, sub_add_cancel]
    · ext z
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_insert]
      refine ⟨?_, fun hz ↦ ⟨z + g, ⟨?_, Or.inr ⟨z, hz, rfl⟩⟩, add_sub_cancel_right z g⟩⟩
      · rintro ⟨y, ⟨hyg, rfl | ⟨w, hw, rfl⟩⟩, rfl⟩
        · exact absurd rfl hyg
        · rwa [add_sub_cancel_right]
      · intro hzg
        exact h0not ((by simpa using hzg : z = 0) ▸ hz)

end ReplicationNumbers

/-! ### 2. Formal Power Series Coefficient Evaluation -/

section PowerSeriesCoeff

/-- `1 + X` is a unit in `PowerSeries ℂ`. -/
lemma isUnit_one_add_powerSeries_X : IsUnit (1 + PowerSeries.X : PowerSeries ℂ) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- The `j`-th coefficient of `(1 + X)⁻¹` in `PowerSeries ℂ` is `(-1)^j`. -/
lemma coeff_inv_one_add_powerSeries_X (j : ℕ) :
    PowerSeries.coeff j (1 + PowerSeries.X : PowerSeries ℂ)⁻¹ = (-1 : ℂ) ^ j := by
  have hinv : (1 + PowerSeries.X : PowerSeries ℂ)⁻¹ = PowerSeries.mk fun n ↦ (-1 : ℂ) ^ n := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
    exact PowerSeries.mk_neg_one_pow_mul_one_add_eq_one ℂ
  rw [hinv, PowerSeries.coeff_mk]

/-- Punctured product identity in `PowerSeries ℂ`:
`∏_{a ∈ G \ {0}} (1 + χ(a) Z) = (1 - (-Z)^{ord(χ)})^{|G| / ord(χ)} * (1 + Z)⁻¹`. -/
lemma punctured_prod_charVal_powerSeries {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (χ : CharGroup G) :
    ((∏ a ∈ Finset.univ.erase (0 : G),
      (1 + Polynomial.C (charVal χ a) * Polynomial.X) : Polynomial ℂ) : PowerSeries ℂ) =
      (1 - (-PowerSeries.X : PowerSeries ℂ) ^ orderOf χ) ^ (Fintype.card G / orderOf χ) *
        (1 + PowerSeries.X : PowerSeries ℂ)⁻¹ := by
  have hfull : ∏ g : G, (1 + Polynomial.C (charVal χ g) * Polynomial.X) =
      (1 - (-Polynomial.X : Polynomial ℂ) ^ orderOf χ) ^ (Fintype.card G / orderOf χ) := by
    have h := congrArg (fun p : Polynomial ℂ ↦ p.comp (-Polynomial.X))
      (prod_one_sub_charVal_X χ)
    simpa [Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, sub_eq_add_neg] using h
  have herase : (1 + Polynomial.X : Polynomial ℂ) *
      ∏ a ∈ Finset.univ.erase (0 : G), (1 + Polynomial.C (charVal χ a) * Polynomial.X) =
      (1 - (-Polynomial.X : Polynomial ℂ) ^ orderOf χ) ^ (Fintype.card G / orderOf χ) := by
    have hsplit := Finset.mul_prod_erase Finset.univ
      (fun a : G ↦ 1 + Polynomial.C (charVal χ a) * Polynomial.X) (Finset.mem_univ (0 : G))
    rw [charVal_zero, map_one, one_mul] at hsplit
    exact hsplit.trans hfull
  have hps := congrArg (fun p : Polynomial ℂ ↦ (p : PowerSeries ℂ)) herase
  simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_neg,
    Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_pow] at hps
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp), mul_comm]
  exact hps

/-- Closed-form coefficient extraction: for `1 ≤ d`, `1 ≤ k`, `1 ≤ m`, and `k - 1 < m * d`,
`Coef_{k-1} { (1 - (-Z)^d)^m / (1 + Z) } = (-1)^{k - 1 + ⌊(k - 1)/d⌋} * choose(m - 1, ⌊(k - 1)/d⌋)`.
-/
lemma coeff_one_sub_neg_X_pow_div_one_add_X {d k m : ℕ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hm : 1 ≤ m) (hlt : k - 1 < m * d) :
    PowerSeries.coeff (k - 1)
      ((1 - (-PowerSeries.X : PowerSeries ℂ) ^ d) ^ m *
        (1 + PowerSeries.X : PowerSeries ℂ)⁻¹) =
      (-1 : ℂ) ^ (k - 1 + (k - 1) / d) * (((m - 1).choose ((k - 1) / d) : ℕ) : ℂ) := by
  have hbase : -((-PowerSeries.X : PowerSeries ℂ) ^ d) =
      PowerSeries.C ((-1 : ℂ) ^ (d + 1)) * PowerSeries.X ^ d := by
    rw [neg_eq_neg_one_mul, neg_eq_neg_one_mul (PowerSeries.X : PowerSeries ℂ),
      mul_pow, ← mul_assoc, ← pow_succ', ← map_one PowerSeries.C, ← map_neg, ← map_pow]
  have hexp : (1 - (-PowerSeries.X : PowerSeries ℂ) ^ d) ^ m =
      ∑ j ∈ Finset.range (m + 1),
        PowerSeries.C ((-1 : ℂ) ^ ((d + 1) * j) * (m.choose j : ℂ)) * PowerSeries.X ^ (d * j) := by
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hbase, one_pow, mul_one, mul_pow, ← map_pow, ← pow_mul, ← pow_mul,
      ← map_natCast PowerSeries.C, mul_assoc,
      mul_comm (PowerSeries.X ^ (d * j)), ← mul_assoc, ← map_mul]
  rw [hexp, Finset.sum_mul, map_sum]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      PowerSeries.coeff (k - 1)
        (PowerSeries.C ((-1 : ℂ) ^ ((d + 1) * j) * (m.choose j : ℂ)) *
          PowerSeries.X ^ (d * j) * (1 + PowerSeries.X : PowerSeries ℂ)⁻¹) =
      if d * j ≤ k - 1 then
        (-1 : ℂ) ^ (k - 1) * ((-1 : ℂ) ^ j * (m.choose j : ℂ))
      else 0 := by
    intro j _
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      coeff_inv_one_add_powerSeries_X]
    split_ifs with hdj
    · have hexp_eq : (d + 1) * j + (k - 1 - d * j) = k - 1 + j := by
        rw [add_mul, one_mul]
        omega
      calc (-1 : ℂ) ^ ((d + 1) * j) * (m.choose j : ℂ) * (-1 : ℂ) ^ (k - 1 - d * j)
          = (-1 : ℂ) ^ ((d + 1) * j + (k - 1 - d * j)) * (m.choose j : ℂ) := by
              rw [pow_add]; ring
        _ = (-1 : ℂ) ^ (k - 1) * ((-1 : ℂ) ^ j * (m.choose j : ℂ)) := by
              rw [hexp_eq, pow_add, mul_assoc]
    · simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : Finset.filter (fun j ↦ d * j ≤ k - 1) (Finset.range (m + 1)) =
      Finset.range ((k - 1) / d + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨_, hdj⟩ ↦ ?_, fun hj ↦ ?_⟩
    · exact Nat.lt_succ_of_le
        ((Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hdj))
    · have hj_le : j ≤ (k - 1) / d := Nat.lt_succ_iff.mp hj
      have hdj : d * j ≤ k - 1 := by
        calc d * j = j * d := mul_comm d j
          _ ≤ (k - 1) / d * d := Nat.mul_le_mul_right d hj_le
          _ ≤ k - 1 := Nat.div_mul_le_self (k - 1) d
      have hjm : j < m :=
        Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (by simpa [mul_comm] using hdj) hlt)
      exact ⟨Nat.lt_succ_of_lt hjm, hdj⟩
  rw [hfilt, ← Finset.mul_sum]
  have halt : (∑ j ∈ Finset.range ((k - 1) / d + 1), (-1 : ℂ) ^ j * (m.choose j : ℂ)) =
      (-1 : ℂ) ^ ((k - 1) / d) * (((m - 1).choose ((k - 1) / d) : ℕ) : ℂ) := by
    have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    have hcast := congrArg (Int.castRingHom ℂ)
      (Int.alternating_sum_range_choose_eq_choose (n := m - 1) (m := (k - 1) / d))
    rw [hm_eq]
    simpa using hcast
  rw [halt, ← mul_assoc, ← pow_add]

/-- Nonvanishing of `Coef_{k-1} { (1 - (-Z)^d)^{n/d} / (1 + Z) }` whenever `2 ≤ d`, `d ∣ n`, and
`1 ≤ k ≤ n - 1`. -/
lemma coeff_one_sub_neg_X_pow_div_one_add_X_ne_zero {d n k : ℕ}
    (hd : 2 ≤ d) (hdvd : d ∣ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    PowerSeries.coeff (k - 1)
      ((1 - (-PowerSeries.X : PowerSeries ℂ) ^ d) ^ (n / d) *
        (1 + PowerSeries.X : PowerSeries ℂ)⁻¹) ≠ 0 := by
  have hn2 : 2 ≤ n := by omega
  have hd_pos : 0 < d := by omega
  have hm_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
  have hlt : k - 1 < (n / d) * d := by
    rw [Nat.div_mul_cancel hdvd]
    omega
  rw [coeff_one_sub_neg_X_pow_div_one_add_X (by omega) hk1 hm_pos hlt]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
  rw [Nat.cast_ne_zero]
  have hq : (k - 1) / d < n / d := (Nat.div_lt_iff_lt_mul hd_pos).mpr hlt
  exact (Nat.choose_pos (Nat.le_sub_one_of_lt hq)).ne'

end PowerSeriesCoeff

/-! ### 3. Character-Sum Criterion and Exponent Divisibility for $1$-Designs -/

section OneDesignCriterion

/-- The fiber `ℛ_k(ψ) = {χ ∈ Ĝ : χ^k = ψ}` of the `k`-th power endomorphism on `CharGroup G`. -/
noncomputable def powCharFiber (G : Type*) [AddCommGroup G] [Fintype G]
    (k : ℕ) (ψ : CharGroup G) : Finset (CharGroup G) :=
  by classical exact Finset.univ.filter (fun χ : CharGroup G ↦ χ ^ k = ψ)

/-- Definitional unfolding of `powCharFiber` without requiring `[DecidableEq (CharGroup G)]`. -/
lemma powCharFiber_def (G : Type*) [AddCommGroup G] [Fintype G]
    (k : ℕ) (ψ : CharGroup G) :
    powCharFiber G k ψ =
      (by classical exact Finset.univ.filter (fun χ : CharGroup G ↦ χ ^ k = ψ)) := rfl

/-- Membership characterization for `powCharFiber G k ψ`. -/
@[simp, grind =]
lemma mem_powCharFiber_iff {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} {ψ χ : CharGroup G} :
    χ ∈ powCharFiber G k ψ ↔ χ ^ k = ψ := by
  classical
  rw [powCharFiber_def, Finset.mem_filter]
  simp

private noncomputable def puncturedCoeff {G : Type*} [AddCommGroup G] [Fintype G]
    (k : ℕ) (χ : CharGroup G) : ℂ :=
  PowerSeries.coeff (k - 1)
    ((1 - (-PowerSeries.X : PowerSeries ℂ) ^ orderOf χ) ^ (Fintype.card G / orderOf χ) *
      (1 + PowerSeries.X : PowerSeries ℂ)⁻¹)

private lemma replicationNumber_eq_sum_charVal {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (hk : 1 ≤ k) (x g : G) :
    (replicationNumber G k x g : ℂ) =
      (Fintype.card G : ℂ)⁻¹ * ∑ χ : CharGroup G,
        charVal χ (-x) * charVal (χ ^ k) g * puncturedCoeff k χ := by
  classical
  rw [replicationNumber_eq_subsetSumCount_erase_zero hk x g, subsetSumCount_eq_sum_charVal]
  congr 1
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  have hval : charVal χ (-(x - k • g)) = charVal χ (-x) * charVal (χ ^ k) g := by
    rw [neg_sub, sub_eq_add_neg, add_comm, charVal_add, charVal_nsmul, pow_charVal]
  have hcoeff :
      (∏ a ∈ Finset.univ.erase (0 : G),
        (1 + Polynomial.C (charVal χ a) * Polynomial.X)).coeff (k - 1) =
        puncturedCoeff k χ := by
    rw [← Polynomial.coeff_coe, punctured_prod_charVal_powerSeries, puncturedCoeff]
  rw [hval, hcoeff, mul_assoc]

private lemma fourierTransform_replicationNumber_inv {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (hk : 1 ≤ k) (hpos : 0 < Fintype.card G) (x : G) (ψ : CharGroup G) :
    fourierTransform (fun g : G ↦ (replicationNumber G k x g : ℂ)) ψ⁻¹ =
      ∑ χ ∈ powCharFiber G k ψ, charVal χ (-x) * puncturedCoeff k χ := by
  classical
  rw [fourierTransform_def]
  simp_rw [replicationNumber_eq_sum_charVal hk x]
  have hswap :
      (∑ g : G, ((Fintype.card G : ℂ)⁻¹ *
        ∑ χ : CharGroup G, charVal χ (-x) * charVal (χ ^ k) g * puncturedCoeff k χ) *
          charVal ψ⁻¹ g) =
      (Fintype.card G : ℂ)⁻¹ * ∑ χ : CharGroup G,
        charVal χ (-x) * puncturedCoeff k χ * ∑ g : G, charVal (χ ^ k * ψ⁻¹) g := by
    simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
    rw [mul_charVal]
    ring
  rw [hswap]
  have hinner : ∀ χ : CharGroup G,
      charVal χ (-x) * puncturedCoeff k χ * ∑ g : G, charVal (χ ^ k * ψ⁻¹) g =
      if χ ^ k = ψ then
        (Fintype.card G : ℂ) * (charVal χ (-x) * puncturedCoeff k χ)
      else 0 := by
    intro χ
    rw [sum_charVal_group, mul_inv_eq_one]
    split_ifs <;> ring
  simp_rw [hinner, ← Finset.sum_filter, ← Finset.mul_sum]
  have hinv_cancel : (Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')
  rw [← mul_assoc, hinv_cancel, one_mul]
  congr 1

/-- Character-sum characterization of subset-sum `1`-designs: for `2 ≤ k ≤ |G| - 1` and `x ∈ G`,
`(G, ℬ_k^x)` is a `1`-design if and only if for every nontrivial character `ψ ∈ Ĝ`, either
`ℛ_k(ψ) = ∅` or `∑_{χ ∈ ℛ_k(ψ)} χ(-x) Coef_{k-1} {(1 - (-Z)^{ord(χ)})^{|G|/ord(χ)} / (1 + Z)} = 0`.
-/
theorem one_design_criterion {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card G - 1) (x : G) :
    (∃ r : ℕ, IsBlockDesign 1 (Fintype.card G) k r (subsetSumBlocks G k x)) ↔
      ∀ ψ : CharGroup G, ψ ≠ 1 →
        powCharFiber G k ψ = ∅ ∨
          ∑ χ ∈ powCharFiber G k ψ, charVal χ (-x) *
            PowerSeries.coeff (k - 1)
              ((1 - (-PowerSeries.X : PowerSeries ℂ) ^ orderOf χ) ^
                (Fintype.card G / orderOf χ) *
                (1 + PowerSeries.X : PowerSeries ℂ)⁻¹) = 0 := by
  have hk1 : 1 ≤ k := by omega
  have hpos : 0 < Fintype.card G := by omega
  rw [isBlockDesign_one_subsetSumBlocks_const_iff]
  have hcast : (∀ g h : G, replicationNumber G k x g = replicationNumber G k x h) ↔
      ∀ g h : G, (replicationNumber G k x g : ℂ) = (replicationNumber G k x h : ℂ) :=
    forall₂_congr fun _ _ ↦ Nat.cast_inj.symm
  rw [hcast, const_iff_fourierTransform_eq_zero]
  change (∀ φ : CharGroup G, φ ≠ 1 →
      fourierTransform (fun g : G ↦ (replicationNumber G k x g : ℂ)) φ = 0) ↔
    ∀ ψ : CharGroup G, ψ ≠ 1 →
      powCharFiber G k ψ = ∅ ∨
        ∑ χ ∈ powCharFiber G k ψ, charVal χ (-x) * puncturedCoeff k χ = 0
  refine ⟨fun hfour ψ hψ ↦ ?_, fun hfib φ hφ ↦ ?_⟩
  · have hzero := hfour ψ⁻¹ (inv_ne_one.mpr hψ)
    rw [fourierTransform_replicationNumber_inv hk1 hpos x ψ] at hzero
    exact Or.inr hzero
  · have hψ : φ⁻¹ ≠ 1 := inv_ne_one.mpr hφ
    have hfour := fourierTransform_replicationNumber_inv hk1 hpos x φ⁻¹
    rw [inv_inv] at hfour
    rw [hfour]
    rcases hfib φ⁻¹ hψ with hemp | hsum
    · rw [hemp, Finset.sum_empty]
    · exact hsum

private lemma charGroup_pow_exponent_eq_one {G : Type*} [AddCommGroup G] (χ : CharGroup G) :
    χ ^ Monoid.exponent (Multiplicative G) = 1 := by
  refine MonoidHom.ext fun y ↦ ?_
  rw [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow, Monoid.pow_exponent_eq_one, map_one]

private lemma exists_coprime_pow_inv {G : Type*} [AddCommGroup G]
    {u m : ℕ} (hcop : Nat.Coprime u m) (hm : 1 < m) :
    ∃ v : ℕ, ∀ χ : CharGroup G, χ ^ m = 1 → (χ ^ u) ^ v = χ := by
  have hm0 : 0 < m := by omega
  have hbez := Nat.gcd_eq_gcd_ab u m
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  let a : ℤ := Nat.gcdA u m
  let v : ℕ := (a % (m : ℤ)).toNat
  have hv_cast : (v : ℤ) = a % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg a (Nat.cast_ne_zero.mpr hm0.ne'))
  have hmod_sub : a % (m : ℤ) - a = -((m : ℤ) * (a / (m : ℤ))) := by
    linarith [Int.mul_ediv_add_emod a (m : ℤ)]
  have hdvd : (m : ℤ) ∣ ((u : ℤ) * (v : ℤ) - 1) := by
    have hmod : (u : ℤ) * (v : ℤ) - 1 =
        (u : ℤ) * (a % (m : ℤ) - a) - (m : ℤ) * Nat.gcdB u m := by
      rw [hv_cast]
      dsimp only [a]
      linear_combination -hbez
    rw [hmod, hmod_sub]
    exact ⟨-(u * (a / (m : ℤ)) + Nat.gcdB u m), by ring⟩
  have huv_pos : 1 ≤ u * v := by
    by_contra h0
    have huv0 : (u : ℤ) * (v : ℤ) = 0 := by
      have : u * v = 0 := by omega
      exact_mod_cast this
    rw [huv0] at hdvd
    simp only [zero_sub, dvd_neg, Int.natCast_dvd] at hdvd
    have := Nat.le_of_dvd zero_lt_one hdvd
    omega
  have hdvd_nat : m ∣ u * v - 1 := by
    have hcast : ((u * v - 1 : ℕ) : ℤ) = (u : ℤ) * (v : ℤ) - 1 := by
      rw [Nat.cast_sub huv_pos, Nat.cast_mul, Nat.cast_one]
    exact Int.ofNat_dvd.mp (hcast ▸ hdvd)
  obtain ⟨q, hq⟩ := hdvd_nat
  refine ⟨v, fun χ hχm ↦ ?_⟩
  rw [← pow_mul, show u * v = 1 + m * q by omega, pow_add, pow_one, pow_mul, hχm, one_pow,
    mul_one]

/-- Necessary exponent-divisibility condition: if `(G, ℬ_k^x)` is a `1`-design with
`2 ≤ k ≤ |G| - 1`, then `gcd(k, exp(G)) > 1`. -/
theorem one_lt_gcd_exponent_of_isBlockDesign_one {G : Type*} [AddCommGroup G] [Fintype G]
    {k r : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card G - 1) {x : G}
    (hB : IsBlockDesign 1 (Fintype.card G) k r (subsetSumBlocks G k x)) :
    1 < Nat.gcd k (Monoid.exponent (Multiplicative G)) := by
  classical
  have hcard3 : 3 ≤ Fintype.card G := by omega
  have hcard_char : 1 < Fintype.card (CharGroup G) := by
    rw [card_charGroup]
    omega
  have : Nontrivial (CharGroup G) := Fintype.one_lt_card_iff_nontrivial.mp hcard_char
  set e : ℕ := Monoid.exponent (Multiplicative G)
  have he_gt1 : 1 < e := by
    by_contra hle
    have he_pos : 0 < e :=
      Monoid.exponent_pos_of_exists (Fintype.card G) Fintype.card_pos fun y ↦ by
        rw [← ofAdd_toAdd y, ← ofAdd_nsmul, card_nsmul_eq_zero, ofAdd_zero]
    have he1 : e = 1 := by omega
    have hsub : Subsingleton (Multiplicative G) := Monoid.exp_eq_one_iff.mp he1
    have hcard_le : Fintype.card G ≤ 1 := by
      rw [← Fintype.card_multiplicative]
      exact Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  by_contra hgcd
  have hgcd_pos : 0 < Nat.gcd k e := Nat.gcd_pos_of_pos_left e (by omega)
  have hcop : Nat.Coprime k e := Nat.coprime_iff_gcd_eq_one.mpr (by omega)
  obtain ⟨v, hv⟩ := exists_coprime_pow_inv (G := G) hcop he_gt1
  obtain ⟨ψ, hψ⟩ := exists_ne (1 : CharGroup G)
  let χ₀ : CharGroup G := ψ ^ v
  have hχ₀_pow : χ₀ ^ k = ψ := by
    dsimp only [χ₀]
    rw [← pow_mul, mul_comm, pow_mul]
    exact hv ψ (charGroup_pow_exponent_eq_one ψ)
  have hfib_eq : powCharFiber G k ψ = {χ₀} := by
    ext χ
    rw [mem_powCharFiber_iff, Finset.mem_singleton]
    refine ⟨fun hχ ↦ ?_, fun hχ ↦ hχ ▸ hχ₀_pow⟩
    calc χ = (χ ^ k) ^ v := (hv χ (charGroup_pow_exponent_eq_one χ)).symm
      _ = (χ₀ ^ k) ^ v := by rw [hχ, hχ₀_pow]
      _ = χ₀ := hv χ₀ (charGroup_pow_exponent_eq_one χ₀)
  have hcrit := (one_design_criterion hk2 hkn x).mp ⟨r, hB⟩ ψ hψ
  rw [hfib_eq, Finset.sum_singleton] at hcrit
  rcases hcrit with hemp | hzero
  · exact Finset.singleton_ne_empty χ₀ hemp
  · have hχ₀_ne : χ₀ ≠ 1 := by
      intro h1
      apply hψ
      rw [← hχ₀_pow, h1, one_pow]
    have hd2 : 2 ≤ orderOf χ₀ := by
      have hpos := orderOf_pos χ₀
      have hne1 : orderOf χ₀ ≠ 1 := mt orderOf_eq_one_iff.mp hχ₀_ne
      omega
    have hd_dvd : orderOf χ₀ ∣ Fintype.card G := by
      rw [← card_charGroup]
      exact orderOf_dvd_card
    have hcoeff_ne := coeff_one_sub_neg_X_pow_div_one_add_X_ne_zero hd2 hd_dvd (by omega) hkn
    exact mul_ne_zero (charVal_ne_zero χ₀ (-x)) hcoeff_ne hzero

/-- Additive-exponent version of `one_lt_gcd_exponent_of_isBlockDesign_one`. -/
theorem one_lt_gcd_addExponent_of_isBlockDesign_one {G : Type*} [AddCommGroup G] [Fintype G]
    {k r : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card G - 1) {x : G}
    (hB : IsBlockDesign 1 (Fintype.card G) k r (subsetSumBlocks G k x)) :
    1 < Nat.gcd k (AddMonoid.exponent G) :=
  one_lt_gcd_exponent_of_isBlockDesign_one hk2 hkn hB

/-! ### 4. Specialization to Finite Abelian $p$-Groups -/

private def charTorsionSubgroup (G : Type*) [AddCommGroup G] (m : ℕ) : Subgroup (CharGroup G) where
  carrier := {τ : CharGroup G | τ ^ m = 1}
  one_mem' := one_pow m
  mul_mem' {a b} ha hb := show (a * b) ^ m = 1 by rw [mul_pow, ha, hb, mul_one]
  inv_mem' {a} ha := show a⁻¹ ^ m = 1 by rw [inv_pow, ha, inv_one]

private lemma mem_charTorsionSubgroup_iff {G : Type*} [AddCommGroup G] {m : ℕ} {τ : CharGroup G} :
    τ ∈ charTorsionSubgroup G m ↔ τ ^ m = 1 := Iff.rfl

private lemma charAnnihilator_charTorsionSubgroup {G : Type*} [AddCommGroup G] [Finite G]
    (m : ℕ) :
    charAnnihilator (charTorsionSubgroup G m) = AddCommGroup.nsmulSubgroup G m := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  ext x
  rw [mem_charAnnihilator_iff, AddCommGroup.mem_nsmulSubgroup_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ τ hτ ↦ ?_⟩
  · by_contra hnot
    let K := AddCommGroup.nsmulSubgroup G m
    have hxK : x ∉ K := fun h ↦ hnot (AddCommGroup.mem_nsmulSubgroup_iff.mp h)
    let q : G ⧸ K := QuotientAddGroup.mk x
    have hq_ne : q ≠ 0 := mt (QuotientAddGroup.eq_zero_iff x).mp hxK
    have : Finite (G ⧸ K) := Finite.of_surjective _ QuotientAddGroup.mk_surjective
    let _ : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
    have hsum : ∑ φ : CharGroup (G ⧸ K), charVal φ q = 0 := by
      rw [sum_charVal_charGroup q, ite_eq_right hq_ne]
    have hex : ∃ φ : CharGroup (G ⧸ K), charVal φ q ≠ 1 := by
      by_contra! hall
      have hcard_sum : ∑ φ : CharGroup (G ⧸ K), charVal φ q =
          (Fintype.card (G ⧸ K) : ℂ) := by
        simp [hall, card_charGroup]
      rw [hcard_sum] at hsum
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero hsum
    obtain ⟨φ, hφ⟩ := hex
    let τ : CharGroup G :=
      { toFun := fun g ↦ φ (Multiplicative.ofAdd (QuotientAddGroup.mk (Multiplicative.toAdd g)))
        map_one' := by simp
        map_mul' := fun a b ↦ by simp [QuotientAddGroup.mk_add, ofAdd_add] }
    have hτ : τ ∈ charTorsionSubgroup G m := by
      rw [mem_charTorsionSubgroup_iff]
      refine MonoidHom.ext fun g ↦ ?_
      rw [MonoidHom.pow_apply, MonoidHom.one_apply]
      change φ (Multiplicative.ofAdd (QuotientAddGroup.mk (Multiplicative.toAdd g))) ^ m = 1
      rw [← map_pow, ← ofAdd_nsmul, ← QuotientAddGroup.mk_nsmul,
        (QuotientAddGroup.eq_zero_iff _).mpr (AddCommGroup.nsmul_mem_nsmulSubgroup m _),
        ofAdd_zero, map_one]
    exact hφ (hx τ hτ)
  · rw [← hy, charVal_nsmul, ← pow_charVal,
      mem_charTorsionSubgroup_iff.mp hτ, one_charVal]

private lemma orderOf_mul_charTorsion_eq {G : Type*} [AddCommGroup G]
    {p α h : ℕ} (hp : p.Prime)
    (hexp : Monoid.exponent (Multiplicative G) = p ^ α)
    {χ₀ τ : CharGroup G} (hχ₀ : χ₀ ^ (p ^ h) ≠ 1) (hτ : τ ^ (p ^ h) = 1) :
    orderOf (χ₀ * τ) = orderOf χ₀ := by
  have hdvd_of_gt : ∀ ψ : CharGroup G, ψ ^ (p ^ h) ≠ 1 → p ^ h ∣ orderOf ψ := by
    intro ψ hψ
    have hpow_exp : ψ ^ (p ^ α) = 1 := hexp ▸ charGroup_pow_exponent_eq_one ψ
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hpow_exp)
    rw [ha]
    apply pow_dvd_pow p
    by_contra! hlt
    apply hψ
    have hdvd_h : orderOf ψ ∣ p ^ h := ha ▸ pow_dvd_pow p hlt.le
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd_h
  have hχ₀τ_ne : (χ₀ * τ) ^ (p ^ h) ≠ 1 := by
    rw [mul_pow, hτ, mul_one]
    exact hχ₀
  have hd1 : orderOf (χ₀ * τ) ∣ orderOf χ₀ := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_pow, pow_orderOf_eq_one, one_mul]
    obtain ⟨m, hm⟩ := hdvd_of_gt χ₀ hχ₀
    rw [hm, pow_mul, hτ, one_pow]
  have hd2 : orderOf χ₀ ∣ orderOf (χ₀ * τ) := by
    apply orderOf_dvd_of_pow_eq_one
    have hτ_kill : τ ^ orderOf (χ₀ * τ) = 1 := by
      obtain ⟨m, hm⟩ := hdvd_of_gt (χ₀ * τ) hχ₀τ_ne
      rw [hm, pow_mul, hτ, one_pow]
    have hmul : (χ₀ * τ) ^ orderOf (χ₀ * τ) = 1 := pow_orderOf_eq_one _
    rw [mul_pow, hτ_kill, mul_one] at hmul
    exact hmul
  exact Nat.dvd_antisymm hd1 hd2

/-- Characterization of subset-sum `1`-designs in finite abelian `p`-groups: if `exp(G) = p^α` with
`α ≥ 1`, `2 ≤ k ≤ |G| - 1`, and `k = p^h u` with `gcd(u, p) = 1`, then `(G, ℬ_k^x)` is a `1`-design
if and only if either `α ≤ h` or `1 ≤ h < α` and `x ∉ p^h G`. -/
theorem p_group_one_design_criterion {G : Type*} [AddCommGroup G] [Fintype G]
    {p α k h u : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    (hexp : Monoid.exponent (Multiplicative G) = p ^ α)
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card G - 1)
    (hk : k = p ^ h * u) (hcop : Nat.Coprime u p) (x : G) :
    (∃ r : ℕ, IsBlockDesign 1 (Fintype.card G) k r (subsetSumBlocks G k x)) ↔
      α ≤ h ∨ (1 ≤ h ∧ h < α ∧ x ∉ AddCommGroup.nsmulSubgroup G (p ^ h)) := by
  classical
  rw [one_design_criterion hk2 hkn x]
  change (∀ ψ : CharGroup G, ψ ≠ 1 →
      powCharFiber G k ψ = ∅ ∨
        ∑ χ ∈ powCharFiber G k ψ, charVal χ (-x) * puncturedCoeff k χ = 0) ↔ _
  by_cases hαh : α ≤ h
  · refine ⟨fun _ ↦ Or.inl hαh, fun _ ψ hψ ↦ Or.inl ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro χ hχ
    rw [mem_powCharFiber_iff, hk, pow_mul] at hχ
    have hpow_α : χ ^ (p ^ α) = 1 := hexp ▸ charGroup_pow_exponent_eq_one χ
    obtain ⟨m, hm⟩ := pow_dvd_pow p hαh
    rw [hm, pow_mul, hpow_α, one_pow, one_pow] at hχ
    exact hψ hχ.symm
  · push Not at hαh
    have hexp_gt1 : 1 < p ^ α := Nat.one_lt_pow (by omega) hp.one_lt
    have hcop_exp : Nat.Coprime u (p ^ α) := hcop.pow_right α
    obtain ⟨v, hv⟩ := exists_coprime_pow_inv (G := G) hcop_exp hexp_gt1
    have hkill_exp : ∀ χ : CharGroup G, χ ^ (p ^ α) = 1 :=
      fun χ ↦ hexp ▸ charGroup_pow_exponent_eq_one χ
    let H := charTorsionSubgroup G (p ^ h)
    have : Finite H := Subtype.finite
    let _ : Fintype H := Fintype.ofFinite H
    have hsum_H : ∑ τ : H, charVal τ.1 (-x) =
        if x ∈ AddCommGroup.nsmulSubgroup G (p ^ h) then (Fintype.card H : ℂ) else 0 := by
      have hs := sum_charVal_subgroup H (-x)
      have hcongr : (∑ τ : H, charVal τ.1 (-x)) =
          if -x ∈ charAnnihilator H then (Fintype.card H : ℂ) else 0 := by
        simpa using hs
      rw [hcongr, charAnnihilator_charTorsionSubgroup, neg_mem_iff]
    have hpunct_ne : ∀ χ₀ : CharGroup G, χ₀ ^ (p ^ h) ≠ 1 → puncturedCoeff k χ₀ ≠ 0 := by
      intro χ₀ hχ₀_ph
      have hχ₀_ne : χ₀ ≠ 1 := fun h1 ↦ hχ₀_ph (by rw [h1, one_pow])
      have hd2 : 2 ≤ orderOf χ₀ := by
        have hpos := orderOf_pos χ₀
        have hne1 : orderOf χ₀ ≠ 1 := mt orderOf_eq_one_iff.mp hχ₀_ne
        omega
      have hd_dvd : orderOf χ₀ ∣ Fintype.card G := by
        rw [← card_charGroup]
        exact orderOf_dvd_card
      exact coeff_one_sub_neg_X_pow_div_one_add_X_ne_zero hd2 hd_dvd (by omega) hkn
    have hfib_sum : ∀ {ψ : CharGroup G}, ψ ≠ 1 → ∀ χ₀ ∈ powCharFiber G k ψ,
        ∑ χ ∈ powCharFiber G k ψ, charVal χ (-x) * puncturedCoeff k χ =
          charVal χ₀ (-x) * puncturedCoeff k χ₀ * ∑ τ : H, charVal τ.1 (-x) := by
      intro ψ hψ χ₀ hχ₀
      have hχ₀_pow : χ₀ ^ k = ψ := mem_powCharFiber_iff.mp hχ₀
      have hχ₀_ph : χ₀ ^ (p ^ h) ≠ 1 := by
        intro h1
        apply hψ
        rw [← hχ₀_pow, hk, pow_mul, h1, one_pow]
      have hfib_img : powCharFiber G k ψ = Finset.univ.image (fun τ : H ↦ χ₀ * τ.1) := by
        ext χ
        rw [mem_powCharFiber_iff, Finset.mem_image]
        refine ⟨fun hχ ↦ ?_, ?_⟩
        · let τ : CharGroup G := χ₀⁻¹ * χ
          have hτ_u : (τ ^ (p ^ h)) ^ u = 1 := by
            rw [← pow_mul, ← hk, mul_pow, inv_pow, hχ₀_pow, hχ, inv_mul_cancel]
          have hτ_exp : (τ ^ (p ^ h)) ^ (p ^ α) = 1 := by
            rw [← pow_mul, mul_comm, pow_mul, hkill_exp τ, one_pow]
          have hτ_mem : τ ∈ H := by
            rw [mem_charTorsionSubgroup_iff]
            calc τ ^ (p ^ h) = ((τ ^ (p ^ h)) ^ u) ^ v := (hv _ hτ_exp).symm
              _ = 1 ^ v := by rw [hτ_u]
              _ = 1 := one_pow v
          exact ⟨⟨τ, hτ_mem⟩, Finset.mem_univ _, mul_inv_cancel_left χ₀ χ⟩
        · rintro ⟨τ, _, rfl⟩
          rw [mul_pow, hχ₀_pow, hk, pow_mul, mem_charTorsionSubgroup_iff.mp τ.2, one_pow, mul_one]
      rw [hfib_img, Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext (mul_left_cancel hab))]
      have hterm : ∀ τ : H,
          charVal (χ₀ * τ.1) (-x) * puncturedCoeff k (χ₀ * τ.1) =
            charVal χ₀ (-x) * puncturedCoeff k χ₀ * charVal τ.1 (-x) := by
        intro τ
        have hord : orderOf (χ₀ * τ.1) = orderOf χ₀ :=
          orderOf_mul_charTorsion_eq hp hexp hχ₀_ph (mem_charTorsionSubgroup_iff.mp τ.2)
        have hpunct_eq : puncturedCoeff k (χ₀ * τ.1) = puncturedCoeff k χ₀ := by
          simp only [puncturedCoeff, hord]
        rw [hpunct_eq, mul_charVal]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
    have hrhs_iff :
        (α ≤ h ∨ (1 ≤ h ∧ h < α ∧ x ∉ AddCommGroup.nsmulSubgroup G (p ^ h))) ↔
          x ∉ AddCommGroup.nsmulSubgroup G (p ^ h) := by
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro (hle | ⟨_, _, hx⟩)
        · omega
        · exact hx
      · rcases Nat.eq_zero_or_pos h with rfl | hh_pos
        · exfalso
          apply hx
          rw [pow_zero, AddCommGroup.nsmulSubgroup_one]
          trivial
        · exact Or.inr ⟨hh_pos, hαh, hx⟩
    rw [hrhs_iff]
    refine ⟨fun hall ↦ ?_, fun hx_not ψ hψ ↦ ?_⟩
    · have hex_elem : ∃ y : Multiplicative G, y ^ (p ^ h) ≠ 1 :=
        Monoid.exponent_min (p ^ h) (pow_pos hp.pos h)
          (hexp ▸ Nat.pow_lt_pow_right hp.one_lt hαh)
      obtain ⟨y, hy⟩ := hex_elem
      let z : G := Multiplicative.toAdd (y ^ (p ^ h))
      have hz_ne : z ≠ 0 := fun hz ↦ hy (Multiplicative.toAdd.injective (by simpa [z] using hz))
      have hex_char : ∃ χ₀ : CharGroup G, χ₀ ^ (p ^ h) ≠ 1 := by
        by_contra! hall_kill
        have hsum_z : ∑ χ : CharGroup G, charVal χ z = 0 := by
          rw [sum_charVal_charGroup z, ite_eq_right hz_ne]
        have hconst1 : ∀ χ : CharGroup G, charVal χ z = 1 := fun χ ↦ by
          dsimp only [z]
          rw [charVal_def, ofAdd_toAdd, map_pow, ← MonoidHom.pow_apply, hall_kill χ,
            MonoidHom.one_apply, Units.val_one]
        have hsum_card : ∑ χ : CharGroup G, charVal χ z = (Fintype.card G : ℂ) := by
          simp [hconst1, card_charGroup]
        rw [hsum_card] at hsum_z
        exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero hsum_z
      obtain ⟨χ₀, hχ₀_ph⟩ := hex_char
      let ψ : CharGroup G := χ₀ ^ k
      have hψ_ne : ψ ≠ 1 := by
        intro hψ1
        apply hχ₀_ph
        have hkill_u : (χ₀ ^ (p ^ h)) ^ u = 1 := by
          rw [← pow_mul, ← hk]
          exact hψ1
        have hkill_a : (χ₀ ^ (p ^ h)) ^ (p ^ α) = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, hkill_exp χ₀, one_pow]
        calc χ₀ ^ (p ^ h) = ((χ₀ ^ (p ^ h)) ^ u) ^ v := (hv _ hkill_a).symm
          _ = 1 ^ v := by rw [hkill_u]
          _ = 1 := one_pow v
      have hχ₀_mem : χ₀ ∈ powCharFiber G k ψ := mem_powCharFiber_iff.mpr rfl
      rcases hall ψ hψ_ne with hemp | hzero
      · exact absurd (hemp ▸ hχ₀_mem) (Finset.notMem_empty χ₀)
      · rw [hfib_sum hψ_ne χ₀ hχ₀_mem, hsum_H] at hzero
        by_contra hx_mem
        rw [ite_eq_left hx_mem] at hzero
        have hcardH_ne : (Fintype.card H : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        exact mul_ne_zero (mul_ne_zero (charVal_ne_zero χ₀ (-x)) (hpunct_ne χ₀ hχ₀_ph))
          hcardH_ne hzero
    · rcases Finset.eq_empty_or_nonempty (powCharFiber G k ψ) with hemp | ⟨χ₀, hχ₀_mem⟩
      · exact Or.inl hemp
      · refine Or.inr ?_
        rw [hfib_sum hψ χ₀ hχ₀_mem, hsum_H, ite_eq_right hx_not, mul_zero]

end OneDesignCriterion

end Papers.arxiv_2607_24426
