module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Chau, Tai Huy Ha, Thanh Vu,
   "Associated primes and v-numbers of integral closures of powers of edge ideals",
   arXiv:2610.31901, https://arxiv.org/abs/2610.31901. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31901.Defs
public import PaperLib.Combinatorics.SimpleGraph.TensorPower

import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Fractional Vertex Coverings, Capacity Hall Criterion, and Maximal-Ideal Colons

This module formalizes the covering-polyhedron half-integrality, degree rigidity, weighted Hall
capacity characterization, and strict Hall criterion for `\mathfrak{m} ∈ Ass(S / \overline{I^t})`
from Section 3 of Chau–Hà–Vu (*Associated primes and v-numbers of integral closures of powers of
edge ideals*, `arXiv:2610.31901`):

1. `subsetDegree`: subset degree/exponent sums with `Finset.sum` and `Set.ncard` bridges, paired
   with `SimpleGraph.setNeighborSet` (`PaperLib.Combinatorics.Domination.Basic`).
2. `exists_halfIntegral_covering_optimal`: attainment of `fracMatchingNum G b` at a
   `{0, 1/2, 1}`-valued vector in `coveringPolyhedron G`.
3. `lem_deg_maximal_colon`, `lem_deg_maximal_colon_eq`: `(\overline{I(G)^t} : x^a) = \mathfrak{m}`
   forces `a.degree + 1 = 2 * t`.
4. `lem_capacity`: `(\overline{I(G)^t} : x^a) = \mathfrak{m}` iff `a.degree + 1 = 2 * t` and
   `a(U) + 1 ≤ a(N_G(U))` for every nonempty independent set `U`.
5. `lem_stricthall_colon`, `lem_stricthall`: odd-order graphs with `|U| < |N_G(U)|` for all
   nonempty independent sets `U` satisfy `\mathfrak{m} ∈ Ass(S / \overline{I(G)^t})`.

## Main declarations

- `subsetDegree`, `subsetDegree_eq_sum`, `subsetDegree_univ`, `subsetDegree_const_one`
- `exists_halfIntegral_covering_optimal`
- `lem_deg_maximal_colon`, `lem_deg_maximal_colon_eq`
- `lem_capacity`, `lem_stricthall_colon`, `lem_stricthall`

## Source correspondence

Formalizes Section 2 notation (`VnumberIntegralClosures.tex:207-210`) and Section 3 lemmas
(`VnumberIntegralClosures.tex:272-359`) of
`VnumberIntegralClosures.tex` (`arXiv:2610.31901`):

- `\label{lem_deg_maximal_colon}` (`VnumberIntegralClosures.tex:272-274`):
  `lem_deg_maximal_colon`, `lem_deg_maximal_colon_eq`.
- `\label{lem_capacity}`, `\label{lem:weighted_hall}` (`VnumberIntegralClosures.tex:309-315`):
  `lem_capacity`.
- `\label{lem:stricthall}` (`VnumberIntegralClosures.tex:346-355`):
  `lem_stricthall_colon`, `lem_stricthall`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_31901

open MvPolynomial SimpleGraph

/-! ### 1. Subset Degrees -/

section NeighborSetsAndDegree

variable {V : Type*}


/-- The sum `a(X) = ∑_{v ∈ X} a v` of capacities or exponents `a : V → ℕ` over `X : Set V`. -/
noncomputable def subsetDegree (a : V → ℕ) (X : Set V) : ℕ :=
  ∑ᶠ v : {v : V // v ∈ X}, a v.1

/-- Definitional unfolding of `subsetDegree`. -/
theorem subsetDegree_def (a : V → ℕ) (X : Set V) :
    subsetDegree a X = ∑ᶠ v : {v : V // v ∈ X}, a v.1 := by
  rw [subsetDegree]

@[simp]
theorem subsetDegree_coe (a : V → ℕ) (S : Finset V) :
    subsetDegree a (S : Set V) = ∑ v ∈ S, a v := by
  rw [subsetDegree, finsum_eq_sum_of_fintype]
  exact Finset.sum_coe_sort S a

@[simp]
theorem subsetDegree_empty (a : V → ℕ) : subsetDegree a ∅ = 0 := by
  rw [← Finset.coe_empty, subsetDegree_coe, Finset.sum_empty]

@[simp]
theorem subsetDegree_singleton (a : V → ℕ) (v : V) : subsetDegree a {v} = a v := by
  rw [← Finset.coe_singleton, subsetDegree_coe, Finset.sum_singleton]

/-- Over `[Fintype V]`, `subsetDegree a X` equals the filtered `Finset.sum` over `X`. -/
theorem subsetDegree_eq_sum [Fintype V] (a : V → ℕ) (X : Set V) [DecidablePred (· ∈ X)] :
    subsetDegree a X = ∑ v ∈ Finset.univ.filter (· ∈ X), a v := by
  have hcoe : ((Finset.univ.filter (· ∈ X) : Finset V) : Set V) = X := by ext v; simp
  conv_lhs => rw [← hcoe, subsetDegree_coe]

/-- Over `[Finite V]`, `subsetDegree a Set.univ` equals `a.degree` for `a : V →₀ ℕ`. -/
theorem subsetDegree_univ [Finite V] (a : V →₀ ℕ) : subsetDegree a Set.univ = a.degree := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rw [subsetDegree_eq_sum]
  simp only [Set.mem_univ, Finset.filter_true]
  rw [Finsupp.degree_eq_sum]

/-- Monotonicity of `subsetDegree` on finite vertex sets. -/
theorem subsetDegree_mono [Finite V] (a : V → ℕ) {X Y : Set V} (hXY : X ⊆ Y) :
    subsetDegree a X ≤ subsetDegree a Y := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rw [subsetDegree_eq_sum, subsetDegree_eq_sum]
  refine Finset.sum_le_sum_of_subset fun v hv ↦ ?_
  rw [Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, hXY hv.2⟩

/-- For the all-ones capacity `fun _ ↦ 1` on `[Finite V]`, `subsetDegree` equals `X.ncard`. -/
theorem subsetDegree_const_one [Finite V] (X : Set V) :
    subsetDegree (fun _ ↦ 1) X = X.ncard := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rw [subsetDegree_eq_sum, Finset.sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']
  congr 1; ext v; simp

end NeighborSetsAndDegree

/-! ### 2. Half-Integral Optimal Vertex Coverings -/

section HalfIntegralOptimum

private lemma isCompact_coveringPolyhedron_le_one {V : Type*} (G : SimpleGraph V) :
    IsCompact {y : V → ℝ | y ∈ coveringPolyhedron G ∧ ∀ v, y v ≤ 1} := by
  have hK_eq : {y : V → ℝ | y ∈ coveringPolyhedron G ∧ ∀ v, y v ≤ 1} =
      (Set.pi Set.univ fun _ : V ↦ Set.Icc (0 : ℝ) 1) ∩
        ⋂ (p : V × V) (_ : G.Adj p.1 p.2), {y : V → ℝ | 1 ≤ y p.1 + y p.2} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      Set.mem_Icc, true_imp_iff, Set.mem_iInter, Prod.forall, mem_coveringPolyhedron_iff]
    exact ⟨fun ⟨⟨h0, hadj⟩, h1⟩ ↦ ⟨fun v ↦ ⟨h0 v, h1 v⟩, hadj⟩,
      fun ⟨h01, hadj⟩ ↦ ⟨⟨fun v ↦ (h01 v).1, hadj⟩, fun v ↦ (h01 v).2⟩⟩
  rw [hK_eq]
  refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right ?_
  refine isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_Ici.preimage ((continuous_apply p.1).add (continuous_apply p.2))

private lemma exists_min_coveringPolyhedron_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (b : V → ℕ) :
    ∃ y₁ ∈ {y : V → ℝ | y ∈ coveringPolyhedron G ∧ ∀ v, y v ≤ 1},
      IsMinOn (fun y : V → ℝ ↦ ∑ v : V, (b v : ℝ) * y v)
        {y : V → ℝ | y ∈ coveringPolyhedron G ∧ ∀ v, y v ≤ 1} y₁ ∧
      (∑ v : V, (b v : ℝ) * y₁ v) = fracMatchingNum G b := by
  let K : Set (V → ℝ) := {y : V → ℝ | y ∈ coveringPolyhedron G ∧ ∀ v, y v ≤ 1}
  have hK_ne : K.Nonempty :=
    ⟨fun _ ↦ 1, mem_coveringPolyhedron_iff.mpr
      ⟨fun _ ↦ zero_le_one, fun _ _ _ ↦ by norm_num⟩, fun _ ↦ le_rfl⟩
  let L : (V → ℝ) → ℝ := fun y ↦ ∑ v : V, (b v : ℝ) * y v
  have hL_cont : Continuous L :=
    continuous_finsetSum Finset.univ fun v _ ↦ continuous_const.mul (continuous_apply v)
  obtain ⟨y₁, hy₁_mem, hy₁_min⟩ :=
    (isCompact_coveringPolyhedron_le_one G).exists_isMinOn hK_ne hL_cont.continuousOn
  have hL_le_all : ∀ y ∈ coveringPolyhedron G, L y₁ ≤ L y := fun y hy ↦ by
    have hyc := mem_coveringPolyhedron_iff.mp hy
    let y' : V → ℝ := fun v ↦ min (y v) 1
    have hy'K : y' ∈ K := by
      refine ⟨mem_coveringPolyhedron_iff.mpr
        ⟨fun v ↦ le_min (hyc.1 v) zero_le_one, fun u v huv ↦ ?_⟩, fun v ↦ min_le_right _ _⟩
      by_cases hu : 1 ≤ y u
      · linarith [show y' u = 1 from min_eq_right hu, le_min (hyc.1 v) zero_le_one]
      · by_cases hv : 1 ≤ y v
        · linarith [show y' v = 1 from min_eq_right hv, le_min (hyc.1 u) zero_le_one]
        · simp only [y', min_eq_left (le_of_not_ge hu), min_eq_left (le_of_not_ge hv)]
          exact hyc.2 u v huv
    have hLy' : L y' ≤ L y :=
      Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
    exact (hy₁_min hy'K).trans hLy'
  refine ⟨y₁, hy₁_mem, hy₁_min, le_antisymm ?_ ?_⟩
  · rw [fracMatchingNum_eq_sInf_coveringPolyhedron]
    refine le_csInf ⟨_, y₁, hy₁_mem.1, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only; rw [finsum_eq_sum_of_fintype]; exact hL_le_all y hy
  · have hsum := fracMatchingNum_le_sum_covering (a := b) hy₁_mem.1
    rwa [finsum_eq_sum_of_fintype] at hsum

private lemma halfIntegral_of_isMaxOn_sq {V : Type*} [Fintype V]
    {G : SimpleGraph V} {b : V → ℕ} {y : V → ℝ}
    (hy_mem : y ∈ {y : V → ℝ | y ∈ coveringPolyhedron G ∧ ∀ v, y v ≤ 1} ∩
      (fun y : V → ℝ ↦ ∑ v : V, (b v : ℝ) * y v) ⁻¹' {fracMatchingNum G b})
    (hy_min : ∀ y' ∈ {y : V → ℝ | y ∈ coveringPolyhedron G ∧ ∀ v, y v ≤ 1},
      fracMatchingNum G b ≤ ∑ v : V, (b v : ℝ) * y' v)
    (hy_max : IsMaxOn (fun y : V → ℝ ↦ ∑ v : V, (y v - 1 / 2) ^ 2)
      ({y : V → ℝ | y ∈ coveringPolyhedron G ∧ ∀ v, y v ≤ 1} ∩
        (fun y : V → ℝ ↦ ∑ v : V, (b v : ℝ) * y v) ⁻¹' {fracMatchingNum G b}) y) :
    ∀ v : V, y v = 0 ∨ y v = 1 / 2 ∨ y v = 1 := by
  classical
  by_contra! hnot
  obtain ⟨v₀, hv₀0, hv₀half, hv₀1⟩ := hnot
  have hy_cov := mem_coveringPolyhedron_iff.mp hy_mem.1.1
  let d : V → ℝ := fun v ↦
    if 1 / 2 < y v ∧ y v < 1 then 1 else if 0 < y v ∧ y v < 1 / 2 then -1 else 0
  have hd_abs : ∀ v : V, |d v| ≤ 1 := fun v ↦ by dsimp only [d]; split_ifs <;> norm_num
  have hd_eq : ∀ v, (y v = 0 ∨ y v = 1 / 2 ∨ y v = 1 → d v = 0) ∧
      (0 < y v → y v < 1 / 2 → d v = -1) ∧ (1 / 2 < y v → y v < 1 → d v = 1) := fun v ↦ by
    refine ⟨?_, fun h0 h1 ↦ ?_, fun h0 h1 ↦ ?_⟩
    · rintro (h | h | h) <;> dsimp only [d] <;> rw [h] <;> norm_num
    · dsimp only [d]; split_ifs with ha hb; exacts [by linarith, rfl, absurd ⟨h0, h1⟩ hb]
    · dsimp only [d]; split_ifs with ha; exacts [rfl, absurd ⟨h0, h1⟩ ha, absurd ⟨h0, h1⟩ ha]
  have hdv₀_sq : (d v₀) ^ 2 = 1 := by
    rcases lt_or_gt_of_ne hv₀0 with hlt0 | hgt0
    · exact False.elim (hlt0.not_ge (hy_cov.1 v₀))
    · rcases lt_or_gt_of_ne hv₀half with hlth | hgth
      · rw [(hd_eq v₀).2.1 hgt0 hlth]; norm_num
      · rcases lt_or_gt_of_ne hv₀1 with hlt1 | hgt1
        · rw [(hd_eq v₀).2.2 hgth hlt1]; norm_num
        · exact False.elim (hgt1.not_ge (hy_mem.1.2 v₀))
  have htight : ∀ u w : V, G.Adj u w → y u + y w = 1 → d u + d w = 0 := fun u w _ huw ↦ by
    have hu0 : 0 ≤ y u := hy_cov.1 u
    have hu1 : y u ≤ 1 := hy_mem.1.2 u
    rcases lt_trichotomy (y u) (1 / 2) with hlt | heq | hgt
    · rcases eq_or_lt_of_le hu0 with hu0' | hu0'
      · rw [(hd_eq u).1 (Or.inl hu0'.symm),
          (hd_eq w).1 (Or.inr (Or.inr (by linarith))), add_zero]
      · rw [(hd_eq u).2.1 hu0' hlt, (hd_eq w).2.2 (by linarith) (by linarith), neg_add_cancel]
    · rw [(hd_eq u).1 (Or.inr (Or.inl heq)),
        (hd_eq w).1 (Or.inr (Or.inl (by linarith))), add_zero]
    · rcases eq_or_lt_of_le hu1 with hu1' | hu1'
      · rw [(hd_eq u).1 (Or.inr (Or.inr hu1')), (hd_eq w).1 (Or.inl (by linarith)), add_zero]
      · rw [(hd_eq u).2.2 hgt hu1', (hd_eq w).2.1 (by linarith) (by linarith), add_neg_cancel]
  let boundV : V → ℝ := fun v ↦ if d v = 0 then 1 else min (y v) (1 - y v)
  let boundE : V × V → ℝ := fun p ↦
    if G.Adj p.1 p.2 ∧ 1 < y p.1 + y p.2 then (y p.1 + y p.2 - 1) / 2 else 1
  have hboundV_pos : ∀ v, 0 < boundV v := fun v ↦ by
    dsimp only [boundV]; split_ifs with hd0
    · exact zero_lt_one
    · have hy0 : y v ≠ 0 := fun h ↦ hd0 ((hd_eq v).1 (Or.inl h))
      have hy1 : y v ≠ 1 := fun h ↦ hd0 ((hd_eq v).1 (Or.inr (Or.inr h)))
      exact lt_min (lt_of_le_of_ne (hy_cov.1 v) hy0.symm)
        (sub_pos.mpr (lt_of_le_of_ne (hy_mem.1.2 v) hy1))
  have hboundE_pos : ∀ p, 0 < boundE p := fun p ↦ by
    dsimp only [boundE]; split_ifs with hp; exacts [by linarith [hp.2], zero_lt_one]
  let ε₁ : ℝ := Finset.univ.inf' ⟨v₀, Finset.mem_univ v₀⟩ boundV
  let ε₂ : ℝ := Finset.univ.inf' ⟨(v₀, v₀), Finset.mem_univ _⟩ boundE
  let ε : ℝ := min ε₁ ε₂
  have hε_pos : 0 < ε := lt_min
    ((Finset.lt_inf'_iff ⟨v₀, Finset.mem_univ v₀⟩).mpr fun v _ ↦ hboundV_pos v)
    ((Finset.lt_inf'_iff ⟨(v₀, v₀), Finset.mem_univ _⟩).mpr fun p _ ↦ hboundE_pos p)
  have hpert : ∀ t : ℝ, |t| ≤ ε →
      (fun v ↦ y v + t * d v) ∈ {y : V → ℝ | y ∈ coveringPolyhedron G ∧ ∀ v, y v ≤ 1} :=
    fun t ht ↦ by
    have ht₁ : |t| ≤ ε₁ := ht.trans (min_le_left _ _)
    have ht₂ : |t| ≤ ε₂ := ht.trans (min_le_right _ _)
    have hbox : ∀ v : V, 0 ≤ y v + t * d v ∧ y v + t * d v ≤ 1 := fun v ↦ by
      by_cases hdv : d v = 0
      · simp [hdv, hy_cov.1 v, hy_mem.1.2 v]
      · have hbv : boundV v = min (y v) (1 - y v) := by simp [boundV, hdv]
        have hle : |t| ≤ min (y v) (1 - y v) :=
          ht₁.trans ((Finset.inf'_le boundV (Finset.mem_univ v)).trans hbv.le)
        have htd : |t * d v| ≤ min (y v) (1 - y v) := by
          rw [abs_mul]
          exact (mul_le_mul hle (hd_abs v) (abs_nonneg _)
            (le_min (hy_cov.1 v) (sub_nonneg.mpr (hy_mem.1.2 v)))).trans_eq (mul_one _)
        have hmin := abs_le.mp htd
        exact ⟨by linarith [hmin.1, min_le_left (y v) (1 - y v)],
          by linarith [hmin.2, min_le_right (y v) (1 - y v)]⟩
    refine ⟨mem_coveringPolyhedron_iff.mpr ⟨fun v ↦ (hbox v).1, fun u w huw ↦ ?_⟩,
      fun v ↦ (hbox v).2⟩
    rcases eq_or_lt_of_le (hy_cov.2 u w huw) with heq1 | hlt1
    · have hid : y u + t * d u + (y w + t * d w) = y u + y w + t * (d u + d w) := by ring
      rw [hid, htight u w huw heq1.symm, mul_zero, add_zero, ← heq1]
    · have hbe : boundE (u, w) = (y u + y w - 1) / 2 := by simp [boundE, huw, hlt1]
      have hle : |t| ≤ (y u + y w - 1) / 2 :=
        ht₂.trans ((Finset.inf'_le boundE (Finset.mem_univ (u, w))).trans hbe.le)
      have hduw_abs : |d u + d w| ≤ 2 :=
        (abs_add_le (d u) (d w)).trans (by linarith [hd_abs u, hd_abs w])
      have hprod : |t * (d u + d w)| ≤ y u + y w - 1 := by
        rw [abs_mul]
        exact (mul_le_mul hle hduw_abs (abs_nonneg _) (by linarith)).trans_eq (by ring)
      linarith [(abs_le.mp hprod).1,
        show y u + t * d u + (y w + t * d w) = y u + y w + t * (d u + d w) by ring]
  let yPlus : V → ℝ := fun v ↦ y v + ε * d v
  let yMinus : V → ℝ := fun v ↦ y v + (-ε) * d v
  have hyPlus_K := hpert ε (by rw [abs_of_pos hε_pos])
  have hyMinus_K := hpert (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
  have hL_lin : ∀ t : ℝ, ∑ v : V, (b v : ℝ) * (y v + t * d v) =
      (∑ v : V, (b v : ℝ) * y v) + t * ∑ v : V, (b v : ℝ) * d v := fun t ↦ by
    calc ∑ v : V, (b v : ℝ) * (y v + t * d v)
        = ∑ v : V, ((b v : ℝ) * y v + t * ((b v : ℝ) * d v)) :=
          Finset.sum_congr rfl fun v _ ↦ by ring
      _ = (∑ v : V, (b v : ℝ) * y v) + t * ∑ v : V, (b v : ℝ) * d v := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hy_eq : ∑ v : V, (b v : ℝ) * y v = fracMatchingNum G b := hy_mem.2
  have hbd0 : ∑ v : V, (b v : ℝ) * d v = 0 := by
    have h1 := hy_min yPlus hyPlus_K
    have h2 := hy_min yMinus hyMinus_K
    rw [hL_lin ε, hy_eq] at h1
    rw [hL_lin (-ε), hy_eq] at h2
    nlinarith
  have hyPlus_M : yPlus ∈ {y : V → ℝ | y ∈ coveringPolyhedron G ∧ ∀ v, y v ≤ 1} ∩
      (fun y : V → ℝ ↦ ∑ v : V, (b v : ℝ) * y v) ⁻¹' {fracMatchingNum G b} :=
    ⟨hyPlus_K, by change ∑ v : V, (b v : ℝ) * yPlus v = _; rw [hL_lin ε, hbd0]; linarith⟩
  have hyMinus_M : yMinus ∈ {y : V → ℝ | y ∈ coveringPolyhedron G ∧ ∀ v, y v ≤ 1} ∩
      (fun y : V → ℝ ↦ ∑ v : V, (b v : ℝ) * y v) ⁻¹' {fracMatchingNum G b} :=
    ⟨hyMinus_K, by change ∑ v : V, (b v : ℝ) * yMinus v = _; rw [hL_lin (-ε), hbd0]; linarith⟩
  have hΦ_sum : (∑ v : V, (yPlus v - 1 / 2) ^ 2) + (∑ v : V, (yMinus v - 1 / 2) ^ 2) =
      2 * (∑ v : V, (y v - 1 / 2) ^ 2) + 2 * ε ^ 2 * ∑ v : V, (d v) ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by simp only [yPlus, yMinus]; ring
  have hdsq_ge : 1 ≤ ∑ v : V, (d v) ^ 2 := by
    have hle := Finset.single_le_sum (f := fun v : V ↦ (d v) ^ 2)
      (fun v _ ↦ sq_nonneg (d v)) (Finset.mem_univ v₀)
    linarith
  have hle1 : (∑ v : V, (yPlus v - 1 / 2) ^ 2) ≤ ∑ v : V, (y v - 1 / 2) ^ 2 := hy_max hyPlus_M
  have hle2 : (∑ v : V, (yMinus v - 1 / 2) ^ 2) ≤ ∑ v : V, (y v - 1 / 2) ^ 2 := hy_max hyMinus_M
  nlinarith [sq_pos_of_pos hε_pos]

/-- For any finite graph `G` and vertex capacities `b : V → ℕ`, `fracMatchingNum G b` is attained
by a half-integral vertex covering `y ∈ coveringPolyhedron G` (`y v ∈ {0, 1/2, 1}`). -/
theorem exists_halfIntegral_covering_optimal {V : Type*} [Finite V]
    (G : SimpleGraph V) (b : V → ℕ) :
    ∃ y ∈ coveringPolyhedron G,
      (∀ v : V, y v = 0 ∨ y v = 1 / 2 ∨ y v = 1) ∧
        ∑ᶠ v : V, (b v : ℝ) * y v = fracMatchingNum G b := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨y₁, hy₁_mem, hy₁_min, hL_eq⟩ := exists_min_coveringPolyhedron_le_one G b
  let K : Set (V → ℝ) := {y : V → ℝ | y ∈ coveringPolyhedron G ∧ ∀ v, y v ≤ 1}
  let L : (V → ℝ) → ℝ := fun y ↦ ∑ v : V, (b v : ℝ) * y v
  let M : Set (V → ℝ) := K ∩ L ⁻¹' {fracMatchingNum G b}
  have hL_cont : Continuous L :=
    continuous_finsetSum Finset.univ fun v _ ↦ continuous_const.mul (continuous_apply v)
  have hM_compact : IsCompact M :=
    (isCompact_coveringPolyhedron_le_one G).inter_right (isClosed_singleton.preimage hL_cont)
  let Φ : (V → ℝ) → ℝ := fun y ↦ ∑ v : V, (y v - 1 / 2) ^ 2
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum Finset.univ fun v _ ↦ ((continuous_apply v).sub continuous_const).pow 2
  obtain ⟨y, hy_mem, hy_max⟩ :=
    hM_compact.exists_isMaxOn ⟨y₁, hy₁_mem, hL_eq⟩ hΦ_cont.continuousOn
  have hhalf := halfIntegral_of_isMaxOn_sq hy_mem
    (fun y' hy' ↦ hL_eq ▸ hy₁_min hy') hy_max
  refine ⟨y, hy_mem.1.1, hhalf, ?_⟩
  rw [finsum_eq_sum_of_fintype]
  exact hy_mem.2

end HalfIntegralOptimum

/-! ### 3. Degree Rigidity, Weighted Hall Criterion, and Strict Hall Criterion -/

section CapacityHall

private lemma monomial_notMem_of_colon_eq_idealOfVars {V k : Type*} [Field k]
    {J : Ideal (MvPolynomial V k)} {a : V →₀ ℕ}
    (hcol : J.colon ({monomial a (1 : k)} : Set (MvPolynomial V k)) = idealOfVars V k) :
    monomial a (1 : k) ∉ J := by
  intro haJ
  apply (isPrime_idealOfVars V k).ne_top
  rw [← hcol, eq_top_iff]
  intro r _
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  exact J.mul_mem_left r haJ

private lemma mul_X_mem_of_colon_eq_idealOfVars {V k : Type*} [CommSemiring k]
    {J : Ideal (MvPolynomial V k)} {a : V →₀ ℕ}
    (hcol : J.colon ({monomial a (1 : k)} : Set (MvPolynomial V k)) = idealOfVars V k)
    (v : V) :
    monomial (a + Finsupp.single v 1) (1 : k) ∈ J := by
  have hv : X v ∈ idealOfVars V k := by
    rw [← coordVarIdeal_univ, coordVarIdeal_def]
    exact Ideal.subset_span ⟨v, Set.mem_univ v, rfl⟩
  rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul,
    add_comm] at hv
  exact hv

/-- **Degree rigidity for maximal-ideal colon witnesses**:
if `(\overline{I(G)^t} : x^a) = \mathfrak{m}`, then `a.degree + 1 = 2 * t`. -/
theorem lem_deg_maximal_colon {V k : Type*} [Field k] [Finite V] [Nonempty V]
    {G : SimpleGraph V} {t : ℕ} {a : V →₀ ℕ}
    (hcol : (G.edgeIdeal k ^ t).integralClosureIdeal.colon
        ({monomial a (1 : k)} : Set (MvPolynomial V k)) = idealOfVars V k) :
    a.degree + 1 = 2 * t := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have ha_not : monomial a (1 : k) ∉ (G.edgeIdeal k ^ t).integralClosureIdeal :=
    monomial_notMem_of_colon_eq_idealOfVars hcol
  have hlt : fracMatchingNum G a < (t : ℝ) := by
    by_contra! hge
    exact ha_not ((lem_criterion_int G t a).mpr hge)
  have hge_all : ∀ v : V,
      (t : ℝ) ≤ fracMatchingNum G (a + Finsupp.single v (1 : ℕ) : V →₀ ℕ) := fun v ↦
    (lem_criterion_int G t (a + Finsupp.single v 1)).mp (mul_X_mem_of_colon_eq_idealOfVars hcol v)
  obtain ⟨y, hycov, hyhalf, hyopt⟩ := exists_halfIntegral_covering_optimal G a
  have hy_ge_half : ∀ v : V, 1 / 2 ≤ y v := fun v ↦ by
    rcases hyhalf v with hv0 | hvhalf | hv1
    · exfalso
      let b : V →₀ ℕ := a + Finsupp.single v 1
      have hle : fracMatchingNum G b ≤ fracMatchingNum G a := by
        have hcov := fracMatchingNum_le_sum_covering (a := b) hycov
        rw [finsum_eq_sum_of_fintype] at hcov; rw [← hyopt, finsum_eq_sum_of_fintype]
        refine hcov.trans_eq (Finset.sum_congr rfl fun u _ ↦ ?_)
        by_cases huv : u = v
        · subst huv; simp [b, hv0]
        · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne huv, add_zero]
      linarith [hge_all v]
    · linarith
    · linarith
  have hdeg_lt : (a.degree : ℝ) < 2 * (t : ℝ) := by
    have hsum : (a.degree : ℝ) / 2 ≤ fracMatchingNum G a := by
      rw [← hyopt, finsum_eq_sum_of_fintype, Finsupp.degree_eq_sum]
      calc ((∑ v : V, a v : ℕ) : ℝ) / 2 = ∑ v : V, (a v : ℝ) * (1 / 2) := by
            push_cast; rw [← Finset.sum_mul]; ring
        _ ≤ ∑ v : V, (a v : ℝ) * y v :=
            Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hy_ge_half v) (Nat.cast_nonneg _)
    linarith
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hyHalf : (fun _ : V ↦ (1 / 2 : ℝ)) ∈ coveringPolyhedron G :=
    mem_coveringPolyhedron_iff.mpr ⟨fun _ ↦ by norm_num, fun _ _ _ ↦ by norm_num⟩
  have hdeg_ge : 2 * (t : ℝ) ≤ (a.degree : ℝ) + 1 := by
    let b₀ : V →₀ ℕ := a + Finsupp.single v₀ 1
    have hcov := fracMatchingNum_le_sum_covering (a := b₀) hyHalf
    rw [finsum_eq_sum_of_fintype] at hcov
    have hsum_eq : ∑ v : V, (b₀ v : ℝ) * (1 / 2) = ((a.degree : ℝ) + 1) / 2 := by
      rw [← Finset.sum_mul, Finsupp.degree_eq_sum]
      have hnat : ∑ v : V, (b₀ v : ℝ) = (∑ v : V, (a v : ℝ)) + 1 := by
        simp only [b₀, Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single v₀
          (fun v _ hv ↦ by simp [Finsupp.single_eq_of_ne hv]) (by simp)]
        simp
      rw [hnat]; push_cast; ring
    linarith [hge_all v₀]
  have h1 : a.degree < 2 * t := by exact_mod_cast hdeg_lt
  have h2 : 2 * t ≤ a.degree + 1 := by exact_mod_cast hdeg_ge
  omega

/-- Subtraction form of `lem_deg_maximal_colon`: `1 ≤ t ∧ a.degree = 2 * t - 1`. -/
theorem lem_deg_maximal_colon_eq {V k : Type*} [Field k] [Finite V] [Nonempty V]
    {G : SimpleGraph V} {t : ℕ} {a : V →₀ ℕ}
    (hcol : (G.edgeIdeal k ^ t).integralClosureIdeal.colon
        ({monomial a (1 : k)} : Set (MvPolynomial V k)) = idealOfVars V k) :
    1 ≤ t ∧ a.degree = 2 * t - 1 := by
  have h := lem_deg_maximal_colon hcol
  exact ⟨by omega, by omega⟩

private lemma sum_incident_eq_sum_filter {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (z : G.edgeSet → ℝ) (w : V) [Fintype G.edgeSet] :
    (∑ᶠ e : {e : G.edgeSet // w ∈ (e : Sym2 V)}, z e.1) =
      ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ w ∈ (e : Sym2 V)), z e := by
  classical
  have _ : Fintype {e : G.edgeSet // w ∈ (e : Sym2 V)} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  let eEquiv : {e : G.edgeSet // w ∈ (e : Sym2 V)} ≃
      {e : G.edgeSet // e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ w ∈ (e : Sym2 V))} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  rw [Fintype.sum_equiv eEquiv (fun x ↦ z x.1) (fun x ↦ z x.1) fun _ ↦ rfl]
  exact (Finset.sum_subtype _ (fun _ ↦ Iff.rfl) z).symm

private lemma two_mul_sum_edges_eq_sum_vertex_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (z : G.edgeSet → ℝ) [Fintype G.edgeSet] :
    2 * ∑ e : G.edgeSet, z e =
      ∑ v : V, ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)), z e := by
  have hswap : (∑ v : V, ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)), z e) =
      ∑ e : G.edgeSet, ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ∈ (e : Sym2 V)), z e := by
    simp_rw [Finset.sum_filter]; exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u w =>
  have hset : Finset.univ.filter (fun v : V ↦ v ∈ s(u, w)) = {u, w} := by
    ext v; simp [Sym2.mem_iff]
  rw [hset, Finset.sum_pair (G.ne_of_adj he)]; ring

private lemma sum_filter_eq_sum_incident {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (z : G.edgeSet → ℝ) (X : Set V) [DecidablePred (· ∈ X)]
    [Fintype G.edgeSet] :
    (∑ v ∈ Finset.univ.filter (· ∈ X),
        ∑ᶠ e : {e : G.edgeSet // v ∈ (e : Sym2 V)}, z e.1) =
      ∑ e : G.edgeSet,
        ((Finset.univ.filter fun v : V ↦ v ∈ X ∧ v ∈ (e : Sym2 V)).card : ℝ) * z e := by
  have hterm : ∀ v : V, (∑ᶠ e : {e : G.edgeSet // v ∈ (e : Sym2 V)}, z e.1) =
      ∑ e : G.edgeSet, (if v ∈ (e : Sym2 V) then z e else 0) := fun v ↦ by
    rw [sum_incident_eq_sum_filter, Finset.sum_filter]
  simp_rw [hterm]; rw [Finset.sum_filter]
  calc ∑ v : V, (if v ∈ X then ∑ e : G.edgeSet, (if v ∈ (e : Sym2 V) then z e else 0) else 0)
      = ∑ v : V, ∑ e : G.edgeSet, (if v ∈ X ∧ v ∈ (e : Sym2 V) then z e else 0) :=
        Finset.sum_congr rfl fun v _ ↦ by by_cases hv : v ∈ X <;> simp [hv]
    _ = ∑ e : G.edgeSet, ∑ v : V, (if v ∈ X ∧ v ∈ (e : Sym2 V) then z e else 0) := Finset.sum_comm
    _ = ∑ e : G.edgeSet,
          ((Finset.univ.filter fun v : V ↦ v ∈ X ∧ v ∈ (e : Sym2 V)).card : ℝ) * z e :=
        Finset.sum_congr rfl fun e _ ↦ by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma card_filter_indep_le_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {U : Set V} [DecidablePred (· ∈ U)]
    [DecidablePred (· ∈ G.setNeighborSet U)] (hU : G.IsIndepSet U) (e : G.edgeSet) :
    (Finset.univ.filter fun v : V ↦ v ∈ U ∧ v ∈ (e : Sym2 V)).card ≤
      (Finset.univ.filter fun v : V ↦ v ∈ G.setNeighborSet U ∧ v ∈ (e : Sym2 V)).card := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u w =>
  by_cases huU : u ∈ U <;> by_cases hwU : w ∈ U
  · exact False.elim (hU huU hwU (G.ne_of_adj he) he)
  · have hsub : Finset.univ.filter (fun v : V ↦ v ∈ U ∧ v ∈ s(u, w)) ⊆ {u} := fun v hv ↦ by
      rw [Finset.mem_filter] at hv
      rcases Sym2.mem_iff.mp hv.2.2 with rfl | rfl
      · exact Finset.mem_singleton_self _
      · exact False.elim (hwU hv.2.1)
    have hwN : w ∈ Finset.univ.filter (fun v : V ↦ v ∈ G.setNeighborSet U ∧ v ∈ s(u, w)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, (G.mem_setNeighborSet U w).mpr ⟨u, huU, he⟩,
        by simp⟩
    exact ((Finset.card_le_card hsub).trans (by simp)).trans (Finset.card_pos.mpr ⟨w, hwN⟩)
  · have hsub : Finset.univ.filter (fun v : V ↦ v ∈ U ∧ v ∈ s(u, w)) ⊆ {w} := fun v hv ↦ by
      rw [Finset.mem_filter] at hv
      rcases Sym2.mem_iff.mp hv.2.2 with rfl | rfl
      · exact False.elim (huU hv.2.1)
      · exact Finset.mem_singleton_self _
    have huN : u ∈ Finset.univ.filter (fun v : V ↦ v ∈ G.setNeighborSet U ∧ v ∈ s(u, w)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, (G.mem_setNeighborSet U u).mpr ⟨w, hwU, he.symm⟩,
        by simp⟩
    exact ((Finset.card_le_card hsub).trans (by simp)).trans (Finset.card_pos.mpr ⟨u, huN⟩)
  · have hemp : Finset.univ.filter (fun v : V ↦ v ∈ U ∧ v ∈ s(u, w)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
        rw [Finset.mem_filter] at hv
        rcases Sym2.mem_iff.mp hv.2.2 with rfl | rfl
        · exact huU hv.2.1
        · exact hwU hv.2.1
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

private lemma lem_capacity_mp {V k : Type*} [Field k] [Finite V] [Nonempty V]
    {G : SimpleGraph V} {t : ℕ} {a : V →₀ ℕ}
    (hcol : (G.edgeIdeal k ^ t).integralClosureIdeal.colon
        ({monomial a (1 : k)} : Set (MvPolynomial V k)) = idealOfVars V k) :
    a.degree + 1 = 2 * t ∧
      ∀ U : Set V, U.Nonempty → G.IsIndepSet U →
        subsetDegree a U + 1 ≤ subsetDegree a (G.setNeighborSet U) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype G.edgeSet := Fintype.ofFinite _
  have hdeg : a.degree + 1 = 2 * t := lem_deg_maximal_colon hcol
  refine ⟨hdeg, fun U hUne hUind ↦ ?_⟩
  obtain ⟨v, hvU⟩ := hUne
  let b : V →₀ ℕ := a + Finsupp.single v 1
  have hbt : (t : ℝ) ≤ fracMatchingNum G b :=
    (lem_criterion_int G t b).mp (mul_X_mem_of_colon_eq_idealOfVars hcol v)
  obtain ⟨z, hz, hz_eq⟩ := exists_isFracMatching_eq G b
  have hz' := (isFracMatching_iff G b z).mp hz
  have hz_ge : (t : ℝ) ≤ ∑ e : G.edgeSet, z e := by
    rw [← finsum_eq_sum_of_fintype, hz_eq]; exact hbt
  let degZ : V → ℝ := fun w ↦ ∑ᶠ e : {e : G.edgeSet // w ∈ (e : Sym2 V)}, z e.1
  have hdegZ_sum : ∑ w : V, degZ w = 2 * ∑ e : G.edgeSet, z e := by
    simp_rw [degZ, sum_incident_eq_sum_filter]; exact (two_mul_sum_edges_eq_sum_vertex_deg G z).symm
  have hb_sum : ∑ w : V, (b w : ℝ) = 2 * (t : ℝ) := by
    have h1 : ∑ w : V, (b w : ℝ) = (b.degree : ℝ) := by rw [Finsupp.degree_eq_sum]; push_cast; rfl
    have h2 : b.degree = a.degree + 1 := by simp [b, map_add, Finsupp.degree_single]
    rw [h1, h2, hdeg]; push_cast; ring
  have hsat : ∀ w : V, degZ w = (b w : ℝ) := fun w ↦ by
    by_contra hne
    have hlt := lt_of_le_of_ne (hz'.2 w) hne
    linarith [Finset.sum_lt_sum (fun x _ ↦ hz'.2 x) ⟨w, Finset.mem_univ w, hlt⟩]
  have hU_le_N : ∑ u ∈ Finset.univ.filter (· ∈ U), (b u : ℝ) ≤
      ∑ w ∈ Finset.univ.filter (· ∈ G.setNeighborSet U), (b w : ℝ) := by
    have hU_eq : ∑ u ∈ Finset.univ.filter (· ∈ U), (b u : ℝ) =
        ∑ u ∈ Finset.univ.filter (· ∈ U), degZ u := Finset.sum_congr rfl fun u _ ↦ (hsat u).symm
    have hN_eq : ∑ w ∈ Finset.univ.filter (· ∈ G.setNeighborSet U), (b w : ℝ) =
        ∑ w ∈ Finset.univ.filter (· ∈ G.setNeighborSet U), degZ w :=
      Finset.sum_congr rfl fun w _ ↦ (hsat w).symm
    rw [hU_eq, hN_eq, sum_filter_eq_sum_incident, sum_filter_eq_sum_incident]
    refine Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right ?_ (hz'.1 e)
    exact_mod_cast card_filter_indep_le_neighbor hUind e
  have hbU_eq : subsetDegree b U = subsetDegree a U + 1 := by
    rw [subsetDegree_eq_sum, subsetDegree_eq_sum]
    simp only [b, Finsupp.add_apply, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single v (fun u _ huv ↦ Finsupp.single_eq_of_ne huv)
      (fun h ↦ False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvU⟩)))]
    simp
  have hbN_eq : subsetDegree b (G.setNeighborSet U) = subsetDegree a (G.setNeighborSet U) := by
    have hv_notN : v ∉ G.setNeighborSet U :=
      (Set.disjoint_left.mp hUind.disjoint_setNeighborSet) hvU
    rw [subsetDegree_eq_sum, subsetDegree_eq_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hne : w ≠ v := fun h ↦ hv_notN (h ▸ (Finset.mem_filter.mp hw).2)
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, add_zero]
  have hR : ((subsetDegree a U + 1 : ℕ) : ℝ) ≤ (subsetDegree a (G.setNeighborSet U) : ℝ) := by
    rw [← hbU_eq, ← hbN_eq, subsetDegree_eq_sum, subsetDegree_eq_sum]; push_cast; exact hU_le_N
  exact_mod_cast hR

private lemma lem_capacity_mpr {V k : Type*} [Field k] [Finite V]
    {G : SimpleGraph V} {t : ℕ} {a : V →₀ ℕ}
    (hdeg : a.degree + 1 = 2 * t)
    (hHall : ∀ U : Set V, U.Nonempty → G.IsIndepSet U →
      subsetDegree a U + 1 ≤ subsetDegree a (G.setNeighborSet U)) :
    (G.edgeIdeal k ^ t).integralClosureIdeal.colon
        ({monomial a (1 : k)} : Set (MvPolynomial V k)) = idealOfVars V k := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let J : Ideal (MvPolynomial V k) := (G.edgeIdeal k ^ t).integralClosureIdeal
  have hJ_mon : IsMonomialIdeal J :=
    (isMonomialIdeal_edgeIdeal G).pow t |>.isMonomialIdeal_integralClosureIdeal
  have ha_not : monomial a (1 : k) ∉ J := by
    intro haJ
    have hle := (lem_criterion_int G t a).mp haJ
    have hyHalf : (fun _ : V ↦ (1 / 2 : ℝ)) ∈ coveringPolyhedron G :=
      mem_coveringPolyhedron_iff.mpr ⟨fun _ ↦ by norm_num, fun _ _ _ ↦ by norm_num⟩
    have hcov := fracMatchingNum_le_sum_covering (a := ⇑a) hyHalf
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul] at hcov
    have hsum : (∑ v : V, (a v : ℝ)) = (a.degree : ℝ) := by
      rw [Finsupp.degree_eq_sum]; push_cast; rfl
    rw [hsum] at hcov
    have hdegR : (a.degree : ℝ) + 1 = 2 * (t : ℝ) := by exact_mod_cast hdeg
    linarith
  refine le_antisymm ?_ ?_
  · intro p hp
    have hK_mon : IsMonomialIdeal (J.colon ({monomial a (1 : k)} : Set (MvPolynomial V k))) :=
      hJ_mon.isMonomialIdeal_colon_singleton_monomial a
    rw [← coordVarIdeal_univ, mem_coordVarIdeal_iff]
    intro m hm
    have hm_mem : monomial m (1 : k) ∈ J.colon ({monomial a (1 : k)} : Set (MvPolynomial V k)) :=
      hK_mon.mem_iff.mp hp m hm
    by_contra! hm0
    have hm_zero : m = 0 := Finsupp.ext fun i ↦ hm0 i (Set.mem_univ i)
    rw [hm_zero, Submodule.mem_colon_singleton, smul_eq_mul,
      monomial_mul_monomial, zero_add, one_mul] at hm_mem
    exact ha_not hm_mem
  · rw [← coordVarIdeal_univ, coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨v, _, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
      one_mul, add_comm]
    let b : V →₀ ℕ := a + Finsupp.single v 1
    rw [lem_criterion_int]
    obtain ⟨y, hycov, hyhalf, hyopt⟩ := exists_halfIntegral_covering_optimal G b
    have hycov' := mem_coveringPolyhedron_iff.mp hycov
    rw [← hyopt, finsum_eq_sum_of_fintype]
    let Z : Set V := {u : V | y u = 0}
    let U : Set V := {u : V | y u = 1}
    have hZind : G.IsIndepSet Z := fun u₁ hu₁ u₂ hu₂ _ hadj ↦ by
      linarith [hycov'.2 u₁ u₂ hadj, show y u₁ = 0 from hu₁, show y u₂ = 0 from hu₂]
    have hNZU : G.setNeighborSet Z ⊆ U := by
      rintro w hw
      obtain ⟨u, huZ, hadj⟩ := (G.mem_setNeighborSet Z w).mp hw
      rcases hyhalf w with hw0 | hwhalf | hw1
      · exfalso; linarith [hycov'.2 u w hadj, show y u = 0 from huZ]
      · exfalso; linarith [hycov'.2 u w hadj, show y u = 0 from huZ]
      · exact hw1
    have h2a_eq : 2 * ∑ u : V, (a u : ℝ) * y u =
        (a.degree : ℝ) + (subsetDegree a U : ℝ) - (subsetDegree a Z : ℝ) := by
      rw [Finset.mul_sum, Finsupp.degree_eq_sum, subsetDegree_eq_sum, subsetDegree_eq_sum]
      push_cast; simp_rw [Finset.sum_filter]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rcases hyhalf u with hu0 | huhalf | hu1
      · simp [U, Z, hu0]
      · simp [U, Z, huhalf]; ring
      · simp [U, Z, hu1]; ring
    have h2b_eq : 2 * ∑ u : V, (b u : ℝ) * y u = 2 * (∑ u : V, (a u : ℝ) * y u) + 2 * y v := by
      have hb_sum : ∑ u : V, (b u : ℝ) * y u = (∑ u : V, (a u : ℝ) * y u) + y v := by
        simp only [b, Finsupp.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single v
          (fun u _ huv ↦ by simp [Finsupp.single_eq_of_ne huv]) (by simp)]
        simp
      rw [hb_sum]; ring
    have hdegR : (a.degree : ℝ) = 2 * (t : ℝ) - 1 := by
      have h : (a.degree : ℝ) + 1 = 2 * (t : ℝ) := by exact_mod_cast hdeg
      linarith
    by_cases hZne : Z.Nonempty
    · have hhallR : (subsetDegree a Z : ℝ) + 1 ≤ (subsetDegree a U : ℝ) := by
        exact_mod_cast (hHall Z hZne hZind).trans (subsetDegree_mono a hNZU)
      linarith [hycov'.1 v]
    · have hZempty : Z = ∅ := Set.not_nonempty_iff_eq_empty.mp hZne
      have hyvhalf : 1 / 2 ≤ y v := by
        rcases hyhalf v with hv0 | hvhalf | hv1
        · exact False.elim ((by simp [hZempty] : v ∉ Z) hv0)
        · linarith
        · linarith
      have hZ0R : (subsetDegree a Z : ℝ) = 0 := by simp [hZempty]
      linarith [show (0 : ℝ) ≤ (subsetDegree a U : ℝ) from Nat.cast_nonneg _]

/-- **Weighted Hall capacity criterion**:
for a nonempty finite graph `G`, `(\overline{I(G)^t} : x^a) = \mathfrak{m}` if and only if
`a.degree + 1 = 2 * t` and `a(U) + 1 ≤ a(N_G(U))` for every nonempty independent set `U`. -/
theorem lem_capacity {V k : Type*} [Field k] [Finite V] [Nonempty V]
    {G : SimpleGraph V} {t : ℕ} {a : V →₀ ℕ} :
    (G.edgeIdeal k ^ t).integralClosureIdeal.colon
        ({monomial a (1 : k)} : Set (MvPolynomial V k)) = idealOfVars V k ↔
      a.degree + 1 = 2 * t ∧
        ∀ U : Set V, U.Nonempty → G.IsIndepSet U →
          subsetDegree a U + 1 ≤ subsetDegree a (G.setNeighborSet U) :=
  ⟨lem_capacity_mp, fun ⟨hdeg, hHall⟩ ↦ lem_capacity_mpr hdeg hHall⟩

/-- **Strict Hall colon witness**:
if `G` has an odd number of vertices with `Nat.card V + 1 = 2 * t` and
`U.ncard < (G.setNeighborSet U).ncard` for every nonempty independent set `U`, then
`∏ v : V, X v` satisfies `(\overline{I(G)^t} : ∏ v, X v) = \mathfrak{m}`. -/
theorem lem_stricthall_colon {V k : Type*} [Field k] [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {t : ℕ} (hcard : Nat.card V + 1 = 2 * t)
    (hHall : ∀ U : Set V, U.Nonempty → G.IsIndepSet U →
      U.ncard < (G.setNeighborSet U).ncard) :
    (G.edgeIdeal k ^ t).integralClosureIdeal.colon
        ({∏ v : V, MvPolynomial.X v} : Set (MvPolynomial V k)) = idealOfVars V k := by
  let a : V →₀ ℕ := ∑ v : V, Finsupp.single v 1
  have ha_eq : monomial a (1 : k) = ∏ v : V, MvPolynomial.X v := by
    rw [← squarefreeMonomial_eq_monomial, squarefreeMonomial_def]
  have ha_apply : ∀ v : V, a v = 1 := fun v ↦ by
    have hsum : (∑ u : V, Finsupp.single u (1 : ℕ)) v = ∑ u : V, (Finsupp.single u 1 : V →₀ ℕ) v :=
      map_sum (Finsupp.lapply v : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ Finset.univ
    dsimp only [a]
    rw [hsum]
    simp
  have ha_deg : a.degree + 1 = 2 * t := by
    rw [Finsupp.degree_eq_sum]
    have hsum : ∑ v : V, a v = Fintype.card V := by simp [ha_apply]
    rwa [hsum, ← Nat.card_eq_fintype_card]
  rw [← ha_eq, lem_capacity]
  refine ⟨ha_deg, fun U hUne hUind ↦ ?_⟩
  have ha_fun : (a : V → ℕ) = fun _ ↦ 1 := funext ha_apply
  rw [ha_fun, subsetDegree_const_one, subsetDegree_const_one]
  exact hHall U hUne hUind

/-- **Strict Hall associated-prime criterion**:
for a finite graph `G` on an odd number of vertices with `Nat.card V + 1 = 2 * t` satisfying
`U.ncard < (G.setNeighborSet U).ncard` for every nonempty independent set `U`,
`idealOfVars V k ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ \overline{I(G)^t})`. -/
theorem lem_stricthall {V k : Type*} [Field k] [Finite V] [Nonempty V]
    {G : SimpleGraph V} {t : ℕ} (hcard : Nat.card V + 1 = 2 * t)
    (hHall : ∀ U : Set V, U.Nonempty → G.IsIndepSet U →
      U.ncard < (G.setNeighborSet U).ncard) :
    idealOfVars V k ∈
      associatedPrimes (MvPolynomial V k)
        (MvPolynomial V k ⧸ (G.edgeIdeal k ^ t).integralClosureIdeal) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rw [← Ideal.ideal_associatedPrimes_eq_quotient, Submodule.AssociatePrimes.mem_iff,
    Submodule.isAssociatedPrime_iff]
  exact ⟨isPrime_idealOfVars V k, ∏ v : V, MvPolynomial.X v,
    (lem_stricthall_colon hcard hHall).symm⟩

end CapacityHall

end Papers.arxiv_2610_31901
