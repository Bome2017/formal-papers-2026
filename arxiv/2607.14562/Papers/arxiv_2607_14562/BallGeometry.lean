module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bourama Toni, "Beyond Archimedean
   Intelligence: Toward an Intrinsic p-Adic Theory of Learning", arXiv:2607.14562,
   https://arxiv.org/abs/2607.14562. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import PaperLib.NumberTheory.Padics.UltrametricRoot
public import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Ultrametric Ball Geometry, Valuation Depth, and Hierarchical Locality on $\mathbb{Z}_p$

This module formalizes Section 1 ($p$-adic ultrametric and ball geometry, including the sharp
repaired ball subdivision and erratum witness) and Section 4 (information depth, hierarchical
locality, refinement, and valuation scale) of Bourama Toni, *Beyond Archimedean Intelligence:
Toward an Intrinsic $p$-Adic Theory of Learning* (`arXiv:2607.14562`,
`main.tex`).

## Main declarations

- **General ultrametric ball dichotomy and coincidence**:
  `PadicLearning.closedBall_disjoint_or_subset_of_le`,
  `PadicLearning.ball_disjoint_or_subset_of_le`,
  `PadicLearning.closedBall_eq_of_not_disjoint`,
  `PadicLearning.ball_eq_of_not_disjoint`.
- **$p$-adic integers inside $\mathbb{Q}_p$ and rational integrality**:
  `PadicLearning.padicInt_eq_closedBall_zero_one`,
  `PadicLearning.padicRatInter_iff_not_dvd_den`,
  `PadicLearning.mem_padicInt_rat_iff`.
- **Canonical subdivisions and sharp repaired $\mathbb{Q}_p$-ball subdivision**:
  `PadicLearning.padicInt_iUnion_closedBall_mod_p`,
  `PadicLearning.padicInt_pairwiseDisjoint_closedBall_mod_p`,
  `PadicLearning.closedBall_zero_one_eq_iUnion_padic`,
  `PadicLearning.closedBall_zero_one_pairwiseDisjoint_padic`,
  `PadicLearning.padic_closedBall_subdivision_repaired`,
  `PadicLearning.padic_closedBall_subdivision_pairwiseDisjoint`,
  `PadicLearning.padic_closedBall_subdivision_unshifted_counterexample`.
- **Admissible balls and intrinsic information depth**:
  `PadicLearning.padicBall`, `PadicLearning.padicBall_def`,
  `PadicLearning.mem_padicBall_iff`, `PadicLearning.mem_padicBall_iff_dvd`,
  `PadicLearning.mem_padicBall_iff_toZModPow`,
  `PadicLearning.mem_padicBall_iff_le_enatVal`, `PadicLearning.mem_padicBall_self`,
  `PadicLearning.padicBall_zero`, `PadicLearning.padicBall_nonempty`,
  `PadicLearning.isClopen_padicBall`, `PadicLearning.measurableSet_padicBall`,
  `PadicLearning.padicBall_eq_of_mem`, `PadicLearning.padicBall_subset_of_le`,
  `PadicLearning.padicBall_subset_of_mem_of_le`,
  `PadicLearning.padicBall_disjoint_or_nested`,
  `PadicLearning.padicBall_disjoint_or_subset_of_le`,
  `PadicLearning.padicBall_eq_or_disjoint`, `PadicLearning.padicBall_le_of_subset`,
  `PadicLearning.padicBall_depth_unique`, `PadicLearning.padicBall_subdivision`,
  `PadicLearning.padicBall_subdivision_pairwiseDisjoint`, `PadicLearning.padicBall_child_subset`,
  `PadicLearning.padicBall_appr_ssubset`, `PadicLearning.IsPadicBall`,
  `PadicLearning.isPadicBall_def`, `PadicLearning.isPadicBall_iff`,
  `PadicLearning.isPadicBall_padicBall`, `PadicLearning.padicBallDepth`,
  `PadicLearning.padicBallDepth_def`, `PadicLearning.padicBallDepth_eq_of_eq`,
  `PadicLearning.padicBallDepth_padicBall`, `PadicLearning.exists_eq_padicBall_padicBallDepth`,
  `PadicLearning.padicBallDepth_le_of_subset`, `PadicLearning.padicBallDepth_lt_of_ssubset`.
- **Smallest common ultrametric ball and valuation scale**:
  `PadicLearning.smallestCommonPadicBall`, `PadicLearning.smallestCommonPadicBall_def`,
  `PadicLearning.isPadicBall_smallestCommonPadicBall`,
  `PadicLearning.mem_smallestCommonPadicBall_left`,
  `PadicLearning.mem_smallestCommonPadicBall_right`,
  `PadicLearning.smallestCommonPadicBall_subset_of_mem`,
  `PadicLearning.le_valuation_sub_of_mem_padicBall`,
  `PadicLearning.smallestCommonPadicBall_subset_of_isPadicBall`,
  `PadicLearning.smallestCommonPadicBall_comm`,
  `PadicLearning.padicBallDepth_smallestCommonPadicBall`,
  `PadicLearning.enatVal_sub_eq_padicBallDepth`,
  `PadicLearning.not_exists_min_padicBall_self`,
  `PadicLearning.not_exists_min_isPadicBall_self`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.14562`):
- **Section 1** (`lines 85–135`):
  - Ultrametric metric and valuation norm (`lines 85–97`): Mathlib's `IsUltrametricDist`,
    `CompleteSpace`, `Padic.norm_eq_zpow_neg_valuation`, and
    `PadicLearning.padicInt_eq_closedBall_zero_one`.
  - Rational integrality characterization (`lines 108–111`):
    `PadicLearning.padicRatInter_iff_not_dvd_den`, `PadicLearning.mem_padicInt_rat_iff`.
  - Clopen balls, centering, isosceles triangles (`lines 115–124`): Mathlib's
    `IsUltrametricDist.isClopen_closedBall`, `IsUltrametricDist.isClopen_ball`,
    `IsUltrametricDist.closedBall_eq_of_mem`, `IsUltrametricDist.ball_eq_of_mem`,
    `IsUltrametricDist.dist_eq_max_of_dist_ne_dist`, together with
    `PadicLearning.closedBall_disjoint_or_subset_of_le`,
    `PadicLearning.ball_disjoint_or_subset_of_le`,
    `PadicLearning.closedBall_eq_of_not_disjoint`,
    `PadicLearning.ball_eq_of_not_disjoint`.
  - Canonical subdivision of $\mathbb{Z}_p$ (`lines 126–129`):
    `PadicLearning.padicInt_iUnion_closedBall_mod_p`,
    `PadicLearning.padicInt_pairwiseDisjoint_closedBall_mod_p`,
    `PadicLearning.closedBall_zero_one_eq_iUnion_padic`,
    `PadicLearning.closedBall_zero_one_pairwiseDisjoint_padic`.
  - Ball subdivision in $\mathbb{Q}_p$ (`lines 130–133`):
    `PadicLearning.padic_closedBall_subdivision_repaired`,
    `PadicLearning.padic_closedBall_subdivision_pairwiseDisjoint`, and counterexample
    `PadicLearning.padic_closedBall_subdivision_unshifted_counterexample`.
- **Section 4** (`lines 194–273`):
  - Admissible balls and nested digit filtration (`lines 198–215`):
    `PadicLearning.padicBall`, `PadicLearning.IsPadicBall`,
    `PadicLearning.padicBall_appr_ssubset`.
  - Definition 4.1 (`Information depth`, `lines 216–225`):
    `PadicLearning.padicBall_depth_unique`, `PadicLearning.padicBallDepth`,
    `PadicLearning.padicBallDepth_padicBall`, `PadicLearning.padicBallDepth_lt_of_ssubset`.
  - Axiom 4.2 (`Hierarchical locality`, `lines 234–242`):
    `PadicLearning.smallestCommonPadicBall`, `PadicLearning.mem_smallestCommonPadicBall_left`,
    `PadicLearning.mem_smallestCommonPadicBall_right`,
    `PadicLearning.smallestCommonPadicBall_subset_of_mem`,
    `PadicLearning.padicBallDepth_smallestCommonPadicBall`,
    `PadicLearning.not_exists_min_padicBall_self`,
    `PadicLearning.not_exists_min_isPadicBall_self`.
  - Axiom 4.3 (`Refinement`, `lines 244–250`):
    `PadicLearning.padicBall_subdivision`, `PadicLearning.padicBall_subdivision_pairwiseDisjoint`,
    `PadicLearning.padicBall_child_subset`, `PadicLearning.padicBall_subset_of_mem_of_le`.
  - Axiom 4.5 (`Valuation scale`, `lines 262–264`):
    `PadicLearning.mem_padicBall_iff_le_enatVal`, `PadicLearning.enatVal_sub_eq_padicBallDepth`.

## Formalization Notes

1. **Unshifted ball subdivision on $\mathbb{Q}_p$ (`main.tex`, line 132)**: the display asserts
   $B_{p^n}[a] = \bigsqcup_{i=0}^{p-1} B_{p^{n-1}}[a]$ with constant center $a$. For every prime
   $p$, every $a \in \mathbb{Q}_p$, and every $n \in \mathbb{Z}$, the $p$ balls on the right-hand
   side all coincide and contain $a$, so they fail to be pairwise disjoint, and $a + p^{-n}$ lies
   in $B_{p^n}[a]$ but outside $\bigcup_{i=0}^{p-1} B_{p^{n-1}}[a]$
   (`PadicLearning.padic_closedBall_subdivision_unshifted_counterexample`). The sharp repaired
   partition shifts the child centers by $i \cdot p^{-n}$ for $i \in \{0, \dots, p - 1\}$
   (`PadicLearning.padic_closedBall_subdivision_repaired`,
   `PadicLearning.padic_closedBall_subdivision_pairwiseDisjoint`).
-/

public section

namespace PadicLearning

section UltrametricBalls

/-- In any ultrametric pseudometric space, whenever `r ≤ s`, two closed balls of radii `r` and
`s` are either disjoint or satisfy `closedBall a r ⊆ closedBall b s`. -/
theorem closedBall_disjoint_or_subset_of_le {X : Type*} [PseudoMetricSpace X]
    [IsUltrametricDist X] {a b : X} {r s : ℝ} (hrs : r ≤ s) :
    Disjoint (Metric.closedBall a r) (Metric.closedBall b s) ∨
      Metric.closedBall a r ⊆ Metric.closedBall b s := by
  by_cases h : Disjoint (Metric.closedBall a r) (Metric.closedBall b s)
  · exact Or.inl h
  · obtain ⟨z, hza, hzb⟩ := Set.not_disjoint_iff.mp h
    refine Or.inr ?_
    rw [IsUltrametricDist.closedBall_eq_of_mem hza, IsUltrametricDist.closedBall_eq_of_mem hzb]
    exact Metric.closedBall_subset_closedBall hrs

/-- In any ultrametric pseudometric space, whenever `r ≤ s`, two open balls of radii `r` and `s`
are either disjoint or satisfy `ball a r ⊆ ball b s`. -/
theorem ball_disjoint_or_subset_of_le {X : Type*} [PseudoMetricSpace X]
    [IsUltrametricDist X] {a b : X} {r s : ℝ} (hrs : r ≤ s) :
    Disjoint (Metric.ball a r) (Metric.ball b s) ∨
      Metric.ball a r ⊆ Metric.ball b s := by
  by_cases h : Disjoint (Metric.ball a r) (Metric.ball b s)
  · exact Or.inl h
  · obtain ⟨z, hza, hzb⟩ := Set.not_disjoint_iff.mp h
    refine Or.inr ?_
    rw [IsUltrametricDist.ball_eq_of_mem hza, IsUltrametricDist.ball_eq_of_mem hzb]
    exact Metric.ball_subset_ball hrs

/-- In any ultrametric pseudometric space, intersecting closed balls of equal radius coincide. -/
theorem closedBall_eq_of_not_disjoint {X : Type*} [PseudoMetricSpace X]
    [IsUltrametricDist X] {a b : X} {r : ℝ}
    (h : ¬Disjoint (Metric.closedBall a r) (Metric.closedBall b r)) :
    Metric.closedBall a r = Metric.closedBall b r :=
  (IsUltrametricDist.closedBall_eq_or_disjoint a b r).resolve_right h

/-- In any ultrametric pseudometric space, intersecting open balls of equal radius coincide. -/
theorem ball_eq_of_not_disjoint {X : Type*} [PseudoMetricSpace X]
    [IsUltrametricDist X] {a b : X} {r : ℝ}
    (h : ¬Disjoint (Metric.ball a r) (Metric.ball b r)) :
    Metric.ball a r = Metric.ball b r :=
  (IsUltrametricDist.ball_eq_or_disjoint a b r).resolve_right h

end UltrametricBalls

section PadicField

variable {p : ℕ} [hp : Fact p.Prime]

/-- The image of $\mathbb{Z}_p$ in $\mathbb{Q}_p$ under `PadicInt.Coe.ringHom` is the closed
unit ball centered at `0`. -/
theorem padicInt_eq_closedBall_zero_one :
    Set.range (PadicInt.Coe.ringHom (p := p)) = Metric.closedBall (0 : ℚ_[p]) 1 := by
  ext x
  simp only [Set.mem_range, PadicInt.Coe.ringHom_apply, Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ by simpa using y.norm_le_one,
    fun hx ↦ ⟨Padic.lift x hx, rfl⟩⟩

/-- A rational number lies in $\mathbb{Z}_p$ (i.e. has $p$-adic norm at most $1$) if and only if
$p$ does not divide its reduced denominator. -/
theorem padicRatInter_iff_not_dvd_den (q : ℚ) :
    ‖(q : ℚ_[p])‖ ≤ 1 ↔ ¬p ∣ q.den := by
  refine ⟨fun h hdvd ↦ ?_, Padic.norm_rat_le_one⟩
  have hunit : IsUnit (q.den : ℤ_[p]) := PadicInt.isUnit_den q h
  have hcop : p.Coprime q.den :=
    PadicInt.norm_natCast_eq_one_iff.mp (PadicInt.isUnit_iff.mp hunit)
  exact (Nat.Prime.coprime_iff_not_dvd hp.out).mp hcop hdvd

/-- The intersection $\mathbb{Z}_p \cap \mathbb{Q}$ inside $\mathbb{Q}_p$ consists precisely of
ratios $a / b$ with $a \in \mathbb{Z}$, $b \in \mathbb{N} \setminus \{0\}$, and $p \nmid b$. -/
theorem mem_padicInt_rat_iff {x : ℚ_[p]} :
    x ∈ {y : ℚ_[p] | ‖y‖ ≤ 1} ∩ Set.range ((↑) : ℚ → ℚ_[p]) ↔
      ∃ a : ℤ, ∃ b : ℕ, b ≠ 0 ∧ ¬p ∣ b ∧ x = (a : ℚ_[p]) / b := by
  constructor
  · rintro ⟨hx, q, rfl⟩
    refine ⟨q.num, q.den, q.den_nz, (padicRatInter_iff_not_dvd_den q).mp hx, ?_⟩
    have hq : ((q.num : ℚ) / (q.den : ℚ)) = q := Rat.num_div_den q
    calc
      (q : ℚ_[p]) = (((q.num : ℚ) / (q.den : ℚ) : ℚ) : ℚ_[p]) := by rw [hq]
      _ = (q.num : ℚ_[p]) / (q.den : ℚ_[p]) := by push_cast; rfl
  · rintro ⟨a, b, hb0, hpb, rfl⟩
    refine ⟨?_, ((a : ℚ) / (b : ℚ)), by push_cast; rfl⟩
    change ‖(a : ℚ_[p]) / b‖ ≤ 1
    have hcop : p.Coprime b := (Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpb
    have hb_norm : ‖(b : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr hcop
    rw [norm_div, hb_norm, div_one]
    exact Padic.norm_int_le_one a

/-- $\mathbb{Z}_p$ is the union of the $p$ closed balls $B_{1/p}[j]$ for $j \in \mathrm{Fin}\ p$. -/
theorem padicInt_iUnion_closedBall_mod_p :
    (Set.univ : Set ℤ_[p]) =
      ⋃ j : Fin p, Metric.closedBall (j.val : ℤ_[p]) (1 / (p : ℝ)) := by
  ext x
  simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_closedBall, dist_eq_norm, true_iff]
  let r := PadicInt.toZModPow 1 x
  have hrlt : r.val < p := (ZMod.val_lt r).trans_eq (pow_one p)
  refine ⟨⟨r.val, hrlt⟩, ?_⟩
  have hdvd : (p : ℤ_[p]) ^ 1 ∣ x - (r.val : ℤ_[p]) := by
    rw [← PadicInt.toZModPow_eq_iff_dvd_sub 1, map_natCast]
    exact ZMod.natCast_zmod_val r
  have hnorm : ‖x - (r.val : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℕ) : ℤ) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow _ 1).mpr (Ideal.mem_span_singleton.mpr hdvd)
  simpa [one_div] using hnorm

/-- The $p$ closed balls $B_{1/p}[j]$ ($j \in \mathrm{Fin}\ p$) in $\mathbb{Z}_p$ are pairwise
disjoint. -/
theorem padicInt_pairwiseDisjoint_closedBall_mod_p :
    Pairwise fun i j : Fin p ↦
      Disjoint (Metric.closedBall (i.val : ℤ_[p]) (1 / (p : ℝ)))
        (Metric.closedBall (j.val : ℤ_[p]) (1 / (p : ℝ))) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  simp only [Metric.mem_closedBall, dist_eq_norm, one_div] at hxi hxj
  have hi_dvd : (p : ℤ_[p]) ^ 1 ∣ x - (i.val : ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    simpa [zpow_neg_one] using hxi
  have hj_dvd : (p : ℤ_[p]) ^ 1 ∣ x - (j.val : ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    simpa [zpow_neg_one] using hxj
  have hmod : PadicInt.toZModPow 1 (i.val : ℤ_[p]) = PadicInt.toZModPow 1 (j.val : ℤ_[p]) :=
    ((PadicInt.toZModPow_eq_iff_dvd_sub 1).mpr hi_dvd).trans
      ((PadicInt.toZModPow_eq_iff_dvd_sub 1).mpr hj_dvd).symm
  simp only [map_natCast] at hmod
  have hval := congrArg ZMod.val hmod
  rw [ZMod.val_natCast_of_lt (by simp [pow_one]),
    ZMod.val_natCast_of_lt (by simp [pow_one])] at hval
  exact hij (Fin.ext hval)

private lemma mem_closedBall_subdivision_iff (a : ℚ_[p]) (n : ℤ) (x : ℚ_[p]) (i : Fin p) :
    x ∈ Metric.closedBall (a + (i.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-n)) ((p : ℝ) ^ (n - 1)) ↔
      ∃ hy : ‖(x - a) * (p : ℚ_[p]) ^ n‖ ≤ 1,
        Padic.lift ((x - a) * (p : ℚ_[p]) ^ n) hy ∈
          Metric.closedBall (i.val : ℤ_[p]) (1 / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := zpow_pos hp_pos n
  have hscale : ((x - a) * (p : ℚ_[p]) ^ n - (i.val : ℚ_[p])) * (p : ℚ_[p]) ^ (-n) =
      x - (a + (i.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-n)) := by
    rw [sub_mul, mul_assoc, ← zpow_add₀ hp_ne, add_neg_cancel, zpow_zero, mul_one]
    ring
  have hnorm_eq : ‖x - (a + (i.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-n))‖ =
      ‖(x - a) * (p : ℚ_[p]) ^ n - (i.val : ℚ_[p])‖ * (p : ℝ) ^ n := by
    rw [← hscale, norm_mul, Padic.norm_p_zpow, neg_neg]
  have hpow_split : (p : ℝ) ^ (n - 1) = (p : ℝ) ^ (-1 : ℤ) * (p : ℝ) ^ n := by
    rw [← zpow_add₀ hp_pos.ne', neg_add_eq_sub]
  have hle_iff : ‖x - (a + (i.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-n))‖ ≤ (p : ℝ) ^ (n - 1) ↔
      ‖(x - a) * (p : ℚ_[p]) ^ n - (i.val : ℚ_[p])‖ ≤ 1 / (p : ℝ) := by
    rw [hnorm_eq, hpow_split, mul_le_mul_iff_left₀ hpn_pos, zpow_neg_one, one_div]
  simp only [Metric.mem_closedBall, dist_eq_norm]
  constructor
  · intro hx
    have hy_sub : ‖(x - a) * (p : ℚ_[p]) ^ n - (i.val : ℚ_[p])‖ ≤ 1 / (p : ℝ) := hle_iff.mp hx
    have hinv_le : 1 / (p : ℝ) ≤ 1 := by
      rw [div_le_one hp_pos]
      exact_mod_cast hp.out.one_lt.le
    have hy : ‖(x - a) * (p : ℚ_[p]) ^ n‖ ≤ 1 := by
      rw [show (x - a) * (p : ℚ_[p]) ^ n =
        ((x - a) * (p : ℚ_[p]) ^ n - (i.val : ℚ_[p])) + (i.val : ℚ_[p]) by ring]
      exact (Padic.nonarchimedean _ _).trans (max_le (hy_sub.trans hinv_le)
        (by simpa using Padic.norm_int_le_one (i.val : ℤ)))
    refine ⟨hy, ?_⟩
    simpa [PadicInt.norm_def] using hy_sub
  · rintro ⟨hy, hball⟩
    refine hle_iff.mpr ?_
    simpa [PadicInt.norm_def] using hball

/-- **Sharp repaired ball subdivision in $\mathbb{Q}_p$**: every closed ball $B_{p^n}[a]$ is the
union of the $p$ smaller closed balls of radius $p^{n-1}$ centered at $a + i p^{-n}$ for
$i \in \mathrm{Fin}\ p$. -/
theorem padic_closedBall_subdivision_repaired (a : ℚ_[p]) (n : ℤ) :
    Metric.closedBall a ((p : ℝ) ^ n) =
      ⋃ i : Fin p,
        Metric.closedBall (a + (i.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-n)) ((p : ℝ) ^ (n - 1)) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := zpow_pos hp_pos n
  ext x
  simp only [Set.mem_iUnion, mem_closedBall_subdivision_iff]
  have hy_le_iff : ‖(x - a) * (p : ℚ_[p]) ^ n‖ ≤ 1 ↔ x ∈ Metric.closedBall a ((p : ℝ) ^ n) := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_mul, Padic.norm_p_zpow, zpow_neg,
      ← div_eq_mul_inv, div_le_one hpn_pos]
  constructor
  · intro hx
    have hy : ‖(x - a) * (p : ℚ_[p]) ^ n‖ ≤ 1 := hy_le_iff.mpr hx
    have hmem : Padic.lift ((x - a) * (p : ℚ_[p]) ^ n) hy ∈ (Set.univ : Set ℤ_[p]) := trivial
    rw [padicInt_iUnion_closedBall_mod_p, Set.mem_iUnion] at hmem
    obtain ⟨i, hi⟩ := hmem
    exact ⟨i, hy, hi⟩
  · rintro ⟨i, hy, _⟩
    exact hy_le_iff.mp hy

/-- The $p$ child balls $B_{p^{n-1}}[a + i p^{-n}]$ ($i \in \mathrm{Fin}\ p$) in the repaired
subdivision of $B_{p^n}[a] \subset \mathbb{Q}_p$ are pairwise disjoint. -/
theorem padic_closedBall_subdivision_pairwiseDisjoint (a : ℚ_[p]) (n : ℤ) :
    Pairwise fun i j : Fin p ↦
      Disjoint
        (Metric.closedBall (a + (i.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-n)) ((p : ℝ) ^ (n - 1)))
        (Metric.closedBall (a + (j.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-n)) ((p : ℝ) ^ (n - 1))) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  obtain ⟨hy, hi⟩ := (mem_closedBall_subdivision_iff a n x i).mp hxi
  obtain ⟨_, hj⟩ := (mem_closedBall_subdivision_iff a n x j).mp hxj
  exact Set.disjoint_left.mp (padicInt_pairwiseDisjoint_closedBall_mod_p hij) hi hj

/-- The closed unit ball $\mathbb{Z}_p = B_1[0] \subset \mathbb{Q}_p$ is the union of the $p$
closed balls $B_{1/p}[j]$ ($j \in \mathrm{Fin}\ p$). -/
theorem closedBall_zero_one_eq_iUnion_padic :
    Metric.closedBall (0 : ℚ_[p]) 1 =
      ⋃ j : Fin p, Metric.closedBall (j.val : ℚ_[p]) (1 / (p : ℝ)) := by
  have h := padic_closedBall_subdivision_repaired (0 : ℚ_[p]) 0
  simpa [one_div] using h

/-- The $p$ closed balls $B_{1/p}[j]$ ($j \in \mathrm{Fin}\ p$) partitioning $\mathbb{Z}_p \subset
\mathbb{Q}_p$ are pairwise disjoint. -/
theorem closedBall_zero_one_pairwiseDisjoint_padic :
    Pairwise fun i j : Fin p ↦
      Disjoint (Metric.closedBall (i.val : ℚ_[p]) (1 / (p : ℝ)))
        (Metric.closedBall (j.val : ℚ_[p]) (1 / (p : ℝ))) := by
  have h := padic_closedBall_subdivision_pairwiseDisjoint (0 : ℚ_[p]) 0
  simpa [one_div] using h

/-- Counterexample to the unshifted $\mathbb{Q}_p$-ball subdivision formula: for every prime $p$,
$a \in \mathbb{Q}_p$, and $n \in \mathbb{Z}$, the element $a + p^{-n}$ lies in $B_{p^n}[a]$
but not in $\bigcup_{i=0}^{p-1} B_{p^{n-1}}[a]$, so the two sets differ, and moreover the
constant-center family is not pairwise disjoint. -/
theorem padic_closedBall_subdivision_unshifted_counterexample (a : ℚ_[p]) (n : ℤ) :
    (a + (p : ℚ_[p]) ^ (-n) ∈ Metric.closedBall a ((p : ℝ) ^ n) ∧
      a + (p : ℚ_[p]) ^ (-n) ∉ ⋃ _ : Fin p, Metric.closedBall a ((p : ℝ) ^ (n - 1))) ∧
      Metric.closedBall a ((p : ℝ) ^ n) ≠
        ⋃ _ : Fin p, Metric.closedBall a ((p : ℝ) ^ (n - 1)) ∧
      ¬Pairwise (fun _ _ : Fin p ↦
        Disjoint (Metric.closedBall a ((p : ℝ) ^ (n - 1)))
          (Metric.closedBall a ((p : ℝ) ^ (n - 1)))) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hmem : a + (p : ℚ_[p]) ^ (-n) ∈ Metric.closedBall a ((p : ℝ) ^ n) := by
    simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Padic.norm_p_zpow,
      neg_neg, le_refl]
  have hnot : a + (p : ℚ_[p]) ^ (-n) ∉ ⋃ _ : Fin p, Metric.closedBall a ((p : ℝ) ^ (n - 1)) := by
    simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      Padic.norm_p_zpow, neg_neg, not_exists, not_le]
    intro _
    exact (zpow_right_strictMono₀ hp1) (sub_one_lt n)
  have hne : Metric.closedBall a ((p : ℝ) ^ n) ≠
      ⋃ _ : Fin p, Metric.closedBall a ((p : ℝ) ^ (n - 1)) := by
    intro heq
    exact hnot (heq ▸ hmem)
  have hnot_disj : ¬Pairwise (fun _ _ : Fin p ↦
      Disjoint (Metric.closedBall a ((p : ℝ) ^ (n - 1)))
        (Metric.closedBall a ((p : ℝ) ^ (n - 1)))) := by
    intro hpair
    let i₀ : Fin p := ⟨0, hp.out.pos⟩
    let i₁ : Fin p := ⟨1, hp.out.one_lt⟩
    have hi : i₀ ≠ i₁ := by
      intro heq
      have hval := congrArg Fin.val heq
      norm_num [i₀, i₁] at hval
    have hdisj := hpair hi
    have ha : a ∈ Metric.closedBall a ((p : ℝ) ^ (n - 1)) := by
      rw [Metric.mem_closedBall, dist_self]
      exact zpow_nonneg (Nat.cast_nonneg p) _
    exact Set.disjoint_left.mp hdisj ha ha
  exact ⟨⟨hmem, hnot⟩, hne, hnot_disj⟩

end PadicField

section InformationBalls

/-- An admissible closed $p$-adic ball $B_{p^{-k}}[a] = a + p^k \mathbb{Z}_p$ in $\mathbb{Z}_p$
at valuation depth $k \in \mathbb{N}$ around $a \in \mathbb{Z}_p$. -/
noncomputable def padicBall (p : ℕ) [Fact p.Prime] (k : ℕ) (a : ℤ_[p]) : Set ℤ_[p] :=
  Metric.closedBall a ((p : ℝ) ^ (-(k : ℤ)))

theorem padicBall_def (p : ℕ) [Fact p.Prime] (k : ℕ) (a : ℤ_[p]) :
    padicBall p k a = Metric.closedBall a ((p : ℝ) ^ (-(k : ℤ))) := by
  rw [padicBall]

/-- Membership in `PadicLearning.padicBall` is characterized by $p$-adic norm bound. -/
@[simp, grind =]
theorem mem_padicBall_iff {p : ℕ} [Fact p.Prime] {k : ℕ} {a x : ℤ_[p]} :
    x ∈ padicBall p k a ↔ ‖x - a‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [padicBall_def, Metric.mem_closedBall, dist_eq_norm]

/-- Membership in `PadicLearning.padicBall` is characterized by divisibility by $p^k$ in
$\mathbb{Z}_p$. -/
theorem mem_padicBall_iff_dvd {p : ℕ} [Fact p.Prime] {k : ℕ} {a x : ℤ_[p]} :
    x ∈ padicBall p k a ↔ (p : ℤ_[p]) ^ k ∣ x - a := by
  rw [mem_padicBall_iff, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

/-- Membership in `PadicLearning.padicBall` is characterized by agreement of truncations modulo
$p^k$. -/
theorem mem_padicBall_iff_toZModPow {p : ℕ} [Fact p.Prime] {k : ℕ} {a x : ℤ_[p]} :
    x ∈ padicBall p k a ↔ PadicInt.toZModPow k a = PadicInt.toZModPow k x := by
  rw [mem_padicBall_iff_dvd, ← PadicInt.toZModPow_eq_iff_dvd_sub]

/-- Membership in `PadicLearning.padicBall` is characterized by extended-natural valuation
`PadicInt.enatVal (x - a) ≥ k`. -/
theorem mem_padicBall_iff_le_enatVal {p : ℕ} [Fact p.Prime] {k : ℕ} {a x : ℤ_[p]} :
    x ∈ padicBall p k a ↔ (k : ℕ∞) ≤ PadicInt.enatVal (x - a) := by
  rw [mem_padicBall_iff, PadicInt.le_enatVal_iff_norm_le]

/-- Every ball `PadicLearning.padicBall` contains its center. -/
theorem mem_padicBall_self (p : ℕ) [Fact p.Prime] (k : ℕ) (a : ℤ_[p]) :
    a ∈ padicBall p k a := by
  rw [mem_padicBall_iff, sub_self, norm_zero]
  exact zpow_nonneg (Nat.cast_nonneg p) _

/-- The depth-$0$ ball around any center in $\mathbb{Z}_p$ is all of $\mathbb{Z}_p$. -/
@[simp]
theorem padicBall_zero (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) :
    padicBall p 0 a = Set.univ := by
  ext x
  simp only [mem_padicBall_iff, Nat.cast_zero, neg_zero, zpow_zero, Set.mem_univ, iff_true]
  exact PadicInt.norm_le_one (x - a)

/-- Every `PadicLearning.padicBall` is nonempty. -/
theorem padicBall_nonempty (p : ℕ) [Fact p.Prime] (k : ℕ) (a : ℤ_[p]) :
    (padicBall p k a).Nonempty :=
  ⟨a, mem_padicBall_self p k a⟩

/-- Every `PadicLearning.padicBall` is clopen in $\mathbb{Z}_p$. -/
theorem isClopen_padicBall (p : ℕ) [Fact p.Prime] (k : ℕ) (a : ℤ_[p]) :
    IsClopen (padicBall p k a) := by
  have hne : (p : ℝ) ^ (-(k : ℤ)) ≠ 0 :=
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  rw [padicBall_def]
  exact IsUltrametricDist.isClopen_closedBall a hne

/-- Every `PadicLearning.padicBall` is measurable for any measurable structure containing the
open sets of $\mathbb{Z}_p$. -/
theorem measurableSet_padicBall (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [OpensMeasurableSpace ℤ_[p]] (k : ℕ) (a : ℤ_[p]) :
    MeasurableSet (padicBall p k a) :=
  (isClopen_padicBall p k a).isOpen.measurableSet

/-- Every point of a `PadicLearning.padicBall` is a center for that ball. -/
theorem padicBall_eq_of_mem {p : ℕ} [Fact p.Prime] {k : ℕ} {a b : ℤ_[p]}
    (hb : b ∈ padicBall p k a) : padicBall p k a = padicBall p k b := by
  rw [padicBall_def, padicBall_def]
  exact IsUltrametricDist.closedBall_eq_of_mem (by simpa [padicBall_def] using hb)

/-- Increasing depth shrinks a `PadicLearning.padicBall` around the same center. -/
theorem padicBall_subset_of_le {p : ℕ} [Fact p.Prime] {k₁ k₂ : ℕ} (a : ℤ_[p]) (h : k₁ ≤ k₂) :
    padicBall p k₂ a ⊆ padicBall p k₁ a := by
  rw [padicBall_def, padicBall_def]
  exact Metric.closedBall_subset_closedBall
    (zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega))

/-- If $b \in \mathrm{padicBall}\ p\ k_1\ a$ and $k_1 \le k_2$, then
$\mathrm{padicBall}\ p\ k_2\ b \subseteq \mathrm{padicBall}\ p\ k_1\ a$. -/
theorem padicBall_subset_of_mem_of_le {p : ℕ} [Fact p.Prime] {k₁ k₂ : ℕ} {a b : ℤ_[p]}
    (hb : b ∈ padicBall p k₁ a) (h : k₁ ≤ k₂) :
    padicBall p k₂ b ⊆ padicBall p k₁ a := by
  rw [padicBall_eq_of_mem hb]
  exact padicBall_subset_of_le b h

/-- Any two `PadicLearning.padicBall`s in $\mathbb{Z}_p$ are either disjoint or nested. -/
theorem padicBall_disjoint_or_nested {p : ℕ} [Fact p.Prime] (k₁ k₂ : ℕ) (a b : ℤ_[p]) :
    Disjoint (padicBall p k₁ a) (padicBall p k₂ b) ∨
      padicBall p k₁ a ⊆ padicBall p k₂ b ∨
      padicBall p k₂ b ⊆ padicBall p k₁ a := by
  rcases IsUltrametricDist.closedBall_subset_trichotomy (x := a) (r := (p : ℝ) ^ (-(k₁ : ℤ)))
      (y := b) (s := (p : ℝ) ^ (-(k₂ : ℤ))) with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h

/-- Whenever $k_2 \le k_1$, `padicBall p k₁ a` and `padicBall p k₂ b` are either disjoint or
satisfy `padicBall p k₁ a ⊆ padicBall p k₂ b`. -/
theorem padicBall_disjoint_or_subset_of_le {p : ℕ} [Fact p.Prime] {k₁ k₂ : ℕ} (a b : ℤ_[p])
    (h : k₂ ≤ k₁) :
    Disjoint (padicBall p k₁ a) (padicBall p k₂ b) ∨ padicBall p k₁ a ⊆ padicBall p k₂ b := by
  rw [padicBall_def, padicBall_def]
  exact closedBall_disjoint_or_subset_of_le
    (zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega))

/-- Two `PadicLearning.padicBall`s of equal depth either coincide or are disjoint. -/
theorem padicBall_eq_or_disjoint {p : ℕ} [Fact p.Prime] (k : ℕ) (a b : ℤ_[p]) :
    padicBall p k a = padicBall p k b ∨ Disjoint (padicBall p k a) (padicBall p k b) := by
  rw [padicBall_def, padicBall_def]
  exact IsUltrametricDist.closedBall_eq_or_disjoint a b ((p : ℝ) ^ (-(k : ℤ)))

/-- Inclusion `padicBall p k₁ a ⊆ padicBall p k₂ b` forces the reverse inequality of depths
$k_2 \le k_1$. -/
theorem padicBall_le_of_subset {p : ℕ} [Fact p.Prime] {k₁ k₂ : ℕ} {a b : ℤ_[p]}
    (h : padicBall p k₁ a ⊆ padicBall p k₂ b) : k₂ ≤ k₁ := by
  have hx1 : a + (p : ℤ_[p]) ^ k₁ ∈ padicBall p k₁ a := by
    rw [mem_padicBall_iff, add_sub_cancel_left, PadicInt.norm_p_pow]
  have hx2 : a + (p : ℤ_[p]) ^ k₁ ∈ padicBall p k₂ b := h hx1
  have ha2 : a ∈ padicBall p k₂ b := h (mem_padicBall_self p k₁ a)
  rw [mem_padicBall_iff] at hx2 ha2
  have hnorm : ‖(p : ℤ_[p]) ^ k₁‖ ≤ (p : ℝ) ^ (-(k₂ : ℤ)) := by
    rw [show (p : ℤ_[p]) ^ k₁ = ((a + (p : ℤ_[p]) ^ k₁) - b) + (b - a) by ring]
    exact (PadicInt.nonarchimedean _ _).trans
      (max_le hx2 (by rw [norm_sub_rev]; exact ha2))
  rw [PadicInt.norm_p_pow] at hnorm
  have hle : -(k₁ : ℤ) ≤ -(k₂ : ℤ) :=
    (zpow_le_zpow_iff_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)).mp hnorm
  omega

/-- Equal `PadicLearning.padicBall`s in $\mathbb{Z}_p$ must have the same depth. -/
theorem padicBall_depth_unique {p : ℕ} [Fact p.Prime] {k₁ k₂ : ℕ} {a b : ℤ_[p]}
    (h : padicBall p k₁ a = padicBall p k₂ b) : k₁ = k₂ :=
  le_antisymm (padicBall_le_of_subset h.superset) (padicBall_le_of_subset h.subset)

private lemma mem_padicBall_coe_iff {p : ℕ} [Fact p.Prime] {k : ℕ} {a x : ℤ_[p]} :
    x ∈ padicBall p k a ↔
      (x : ℚ_[p]) ∈ Metric.closedBall (a : ℚ_[p]) ((p : ℝ) ^ (-(k : ℤ))) := by
  simp [mem_padicBall_iff, Metric.mem_closedBall, dist_eq_norm, PadicInt.norm_def]

/-- Every ball `padicBall p k a` in $\mathbb{Z}_p$ splits into the union of its $p$ child balls
`padicBall p (k + 1) (a + j * p ^ k)` for $j \in \mathrm{Fin}\ p$. -/
theorem padicBall_subdivision {p : ℕ} [Fact p.Prime] (k : ℕ) (a : ℤ_[p]) :
    padicBall p k a =
      ⋃ j : Fin p, padicBall p (k + 1) (a + (j.val : ℤ_[p]) * (p : ℤ_[p]) ^ k) := by
  have hq := padic_closedBall_subdivision_repaired (a : ℚ_[p]) (-(k : ℤ))
  ext x
  rw [mem_padicBall_coe_iff, hq, Set.mem_iUnion, Set.mem_iUnion]
  refine exists_congr fun j ↦ ?_
  have hcast : ((a + (j.val : ℤ_[p]) * (p : ℤ_[p]) ^ k : ℤ_[p]) : ℚ_[p]) =
      (a : ℚ_[p]) + (j.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-(-(k : ℤ))) := by
    push_cast
    rw [neg_neg, zpow_natCast]
  have hexp : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by omega
  rw [mem_padicBall_coe_iff, hcast, hexp]

/-- The $p$ child balls `padicBall p (k + 1) (a + j * p ^ k)` ($j \in \mathrm{Fin}\ p$) of
`padicBall p k a` are pairwise disjoint. -/
theorem padicBall_subdivision_pairwiseDisjoint {p : ℕ} [Fact p.Prime] (k : ℕ) (a : ℤ_[p]) :
    Pairwise fun i j : Fin p ↦
      Disjoint (padicBall p (k + 1) (a + (i.val : ℤ_[p]) * (p : ℤ_[p]) ^ k))
        (padicBall p (k + 1) (a + (j.val : ℤ_[p]) * (p : ℤ_[p]) ^ k)) := by
  have hq := padic_closedBall_subdivision_pairwiseDisjoint (a : ℚ_[p]) (-(k : ℤ))
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hcast : ∀ m : Fin p, ((a + (m.val : ℤ_[p]) * (p : ℤ_[p]) ^ k : ℤ_[p]) : ℚ_[p]) =
      (a : ℚ_[p]) + (m.val : ℚ_[p]) * (p : ℚ_[p]) ^ (-(-(k : ℤ))) := fun m ↦ by
    push_cast
    rw [neg_neg, zpow_natCast]
  have hexp : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by omega
  rw [mem_padicBall_coe_iff, hcast i, hexp] at hxi
  rw [mem_padicBall_coe_iff, hcast j, hexp] at hxj
  exact Set.disjoint_left.mp (hq hij) hxi hxj

/-- Each child ball `padicBall p (k + 1) (a + j * p ^ k)` is contained in `padicBall p k a`. -/
theorem padicBall_child_subset {p : ℕ} [Fact p.Prime] (k : ℕ) (a : ℤ_[p]) (j : Fin p) :
    padicBall p (k + 1) (a + (j.val : ℤ_[p]) * (p : ℤ_[p]) ^ k) ⊆ padicBall p k a := by
  rw [padicBall_subdivision k a]
  exact Set.subset_iUnion
    (fun m : Fin p ↦ padicBall p (k + 1) (a + (m.val : ℤ_[p]) * (p : ℤ_[p]) ^ k)) j

/-- The canonical $p$-adic approximation balls around $x \in \mathbb{Z}_p$ form a strictly
decreasing nested chain with respect to depth. -/
theorem padicBall_appr_ssubset {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) (k : ℕ) :
    padicBall p (k + 1) (PadicInt.appr x (k + 1) : ℤ_[p]) ⊂
      padicBall p k (PadicInt.appr x k : ℤ_[p]) := by
  have hx_k : x ∈ padicBall p k (PadicInt.appr x k : ℤ_[p]) :=
    mem_padicBall_iff.mpr (PadicInt.norm_sub_appr_le x k)
  have hx_k1 : x ∈ padicBall p (k + 1) (PadicInt.appr x (k + 1) : ℤ_[p]) :=
    mem_padicBall_iff.mpr (PadicInt.norm_sub_appr_le x (k + 1))
  have hsub : padicBall p (k + 1) (PadicInt.appr x (k + 1) : ℤ_[p]) ⊆
      padicBall p k (PadicInt.appr x k : ℤ_[p]) := by
    rw [padicBall_eq_of_mem hx_k1, padicBall_eq_of_mem hx_k]
    exact padicBall_subset_of_le x (Nat.le_succ k)
  refine ⟨hsub, fun hsup ↦ ?_⟩
  have heq := hsub.antisymm hsup
  have hk := padicBall_depth_unique heq
  omega

/-- Predicate characterizing admissible closed $p$-adic balls $B_{p^{-k}}[a] = a + p^k \mathbb{Z}_p$
in $\mathbb{Z}_p$. -/
def IsPadicBall (p : ℕ) [Fact p.Prime] (B : Set ℤ_[p]) : Prop :=
  ∃ k : ℕ, ∃ a : ℤ_[p], B = padicBall p k a

theorem isPadicBall_def (p : ℕ) [Fact p.Prime] (B : Set ℤ_[p]) :
    IsPadicBall p B ↔ ∃ k : ℕ, ∃ a : ℤ_[p], B = padicBall p k a := by
  rw [IsPadicBall]

@[simp, grind =]
theorem isPadicBall_iff {p : ℕ} [Fact p.Prime] {B : Set ℤ_[p]} :
    IsPadicBall p B ↔ ∃ k : ℕ, ∃ a : ℤ_[p], B = padicBall p k a := by
  rw [isPadicBall_def]

/-- Every `PadicLearning.padicBall` satisfies `PadicLearning.IsPadicBall`. -/
theorem isPadicBall_padicBall (p : ℕ) [Fact p.Prime] (k : ℕ) (a : ℤ_[p]) :
    IsPadicBall p (padicBall p k a) :=
  isPadicBall_iff.mpr ⟨k, a, rfl⟩

/-- Intrinsic information depth $\mathrm{depth}(B)$ of a subset $B \subseteq \mathbb{Z}_p$: when
$B = \mathrm{padicBall}\ p\ k\ a$ has radius $p^{-k}$, returns the unique integer $k$; totalized
to `0` off admissible balls. -/
noncomputable def padicBallDepth (p : ℕ) [Fact p.Prime] (B : Set ℤ_[p]) : ℕ :=
  @dite ℕ (IsPadicBall p B) (Classical.propDecidable _)
    (fun h ↦ (isPadicBall_iff.mp h).choose) (fun _ ↦ 0)

theorem padicBallDepth_def (p : ℕ) [Fact p.Prime] (B : Set ℤ_[p]) :
    padicBallDepth p B = @dite ℕ (IsPadicBall p B) (Classical.propDecidable _)
      (fun h ↦ (isPadicBall_iff.mp h).choose) (fun _ ↦ 0) := by
  rw [padicBallDepth]

/-- Whenever $B = \mathrm{padicBall}\ p\ k\ a$, `PadicLearning.padicBallDepth` equals $k$. -/
theorem padicBallDepth_eq_of_eq {p : ℕ} [Fact p.Prime] {B : Set ℤ_[p]} {k : ℕ} {a : ℤ_[p]}
    (hB : B = padicBall p k a) : padicBallDepth p B = k := by
  classical
  have h : IsPadicBall p B := isPadicBall_iff.mpr ⟨k, a, hB⟩
  rw [padicBallDepth_def, dite_eq_left h]
  obtain ⟨b, hb⟩ := (isPadicBall_iff.mp h).choose_spec
  exact padicBall_depth_unique (hb.symm.trans hB)

/-- The intrinsic information depth of `padicBall p k a` is `k`. -/
@[simp, grind =]
theorem padicBallDepth_padicBall (p : ℕ) [Fact p.Prime] (k : ℕ) (a : ℤ_[p]) :
    padicBallDepth p (padicBall p k a) = k :=
  padicBallDepth_eq_of_eq rfl

/-- Any admissible ball $B$ in $\mathbb{Z}_p$ has the form
`padicBall p (padicBallDepth p B) a` for some center $a \in \mathbb{Z}_p$. -/
theorem exists_eq_padicBall_padicBallDepth {p : ℕ} [Fact p.Prime] {B : Set ℤ_[p]}
    (hB : IsPadicBall p B) : ∃ a : ℤ_[p], B = padicBall p (padicBallDepth p B) a := by
  rcases isPadicBall_iff.mp hB with ⟨k, a, rfl⟩
  exact ⟨a, by rw [padicBallDepth_padicBall]⟩

/-- Information refinement (`B₁ ⊆ B₂`) is order-reversing with respect to depth:
`padicBallDepth p B₂ ≤ padicBallDepth p B₁` for admissible balls. -/
theorem padicBallDepth_le_of_subset {p : ℕ} [Fact p.Prime] {B₁ B₂ : Set ℤ_[p]}
    (hB₁ : IsPadicBall p B₁) (hB₂ : IsPadicBall p B₂) (h : B₁ ⊆ B₂) :
    padicBallDepth p B₂ ≤ padicBallDepth p B₁ := by
  rcases isPadicBall_iff.mp hB₁ with ⟨k₁, a₁, rfl⟩
  rcases isPadicBall_iff.mp hB₂ with ⟨k₂, a₂, rfl⟩
  rw [padicBallDepth_padicBall, padicBallDepth_padicBall]
  exact padicBall_le_of_subset h

/-- Strict refinement (`B₁ ⊂ B₂`) strictly increases information depth for admissible balls. -/
theorem padicBallDepth_lt_of_ssubset {p : ℕ} [Fact p.Prime] {B₁ B₂ : Set ℤ_[p]}
    (hB₁ : IsPadicBall p B₁) (hB₂ : IsPadicBall p B₂) (h : B₁ ⊂ B₂) :
    padicBallDepth p B₂ < padicBallDepth p B₁ := by
  rcases isPadicBall_iff.mp hB₁ with ⟨k₁, a₁, rfl⟩
  rcases isPadicBall_iff.mp hB₂ with ⟨k₂, a₂, rfl⟩
  rw [padicBallDepth_padicBall, padicBallDepth_padicBall]
  have hle : k₂ ≤ k₁ := padicBall_le_of_subset h.1
  refine lt_of_le_of_ne hle fun heq ↦ h.2 ?_
  have ha : a₁ ∈ padicBall p k₂ a₂ := h.1 (mem_padicBall_self p k₁ a₁)
  rw [← heq]
  exact (padicBall_eq_of_mem ha).subset

/-- The smallest common ultrametric ball $B(x, y)$ containing distinct $x, y \in \mathbb{Z}_p$,
defined as `padicBall p (x - y).valuation x`. When $x = y$, totalized valuation $0$ yields
$\mathbb{Z}_p$ itself (`PadicLearning.not_exists_min_padicBall_self`). -/
noncomputable def smallestCommonPadicBall {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) : Set ℤ_[p] :=
  padicBall p (x - y).valuation x

theorem smallestCommonPadicBall_def {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) :
    smallestCommonPadicBall x y = padicBall p (x - y).valuation x := by
  rw [smallestCommonPadicBall]

/-- `PadicLearning.smallestCommonPadicBall x y` is an admissible ball in $\mathbb{Z}_p$. -/
theorem isPadicBall_smallestCommonPadicBall {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) :
    IsPadicBall p (smallestCommonPadicBall x y) := by
  rw [smallestCommonPadicBall_def]
  exact isPadicBall_padicBall p (x - y).valuation x

/-- The left endpoint `x` lies in `smallestCommonPadicBall x y`. -/
@[simp]
theorem mem_smallestCommonPadicBall_left {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) :
    x ∈ smallestCommonPadicBall x y := by
  rw [smallestCommonPadicBall_def]
  exact mem_padicBall_self p (x - y).valuation x

/-- The right endpoint `y` lies in `smallestCommonPadicBall x y`. -/
@[simp]
theorem mem_smallestCommonPadicBall_right {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) :
    y ∈ smallestCommonPadicBall x y := by
  by_cases hxy : x = y
  · subst hxy
    exact mem_smallestCommonPadicBall_left x x
  · rw [smallestCommonPadicBall_def, mem_padicBall_iff, norm_sub_rev,
      PadicInt.norm_eq_zpow_neg_valuation (sub_ne_zero.mpr hxy)]

/-- For distinct $x \ne y$ in $\mathbb{Z}_p$, any ball `padicBall p k a` containing both $x$ and
$y$ satisfies $k \le v_p(x - y)$. -/
theorem le_valuation_sub_of_mem_padicBall {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} (hxy : x ≠ y)
    {k : ℕ} {a : ℤ_[p]} (hx : x ∈ padicBall p k a) (hy : y ∈ padicBall p k a) :
    k ≤ (x - y).valuation := by
  rw [mem_padicBall_iff] at hx hy
  have hnorm : ‖x - y‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    rw [show x - y = (x - a) + (a - y) by ring]
    exact (PadicInt.nonarchimedean _ _).trans (max_le hx (by rw [norm_sub_rev]; exact hy))
  exact (PadicInt.norm_le_pow_iff_le_valuation (x - y) (sub_ne_zero.mpr hxy) k).mp hnorm

/-- **Minimality of `smallestCommonPadicBall`**: for distinct $x \ne y$ in $\mathbb{Z}_p$, any
`padicBall p k a` containing both $x$ and $y$ contains `smallestCommonPadicBall x y`. -/
theorem smallestCommonPadicBall_subset_of_mem {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} (hxy : x ≠ y)
    {k : ℕ} {a : ℤ_[p]} (hx : x ∈ padicBall p k a) (hy : y ∈ padicBall p k a) :
    smallestCommonPadicBall x y ⊆ padicBall p k a := by
  rw [smallestCommonPadicBall_def, padicBall_eq_of_mem hx]
  exact padicBall_subset_of_le x (le_valuation_sub_of_mem_padicBall hxy hx hy)

/-- For distinct $x \ne y$ in $\mathbb{Z}_p$, any admissible ball $B$ containing both $x$ and
$y$ contains `smallestCommonPadicBall x y`. -/
theorem smallestCommonPadicBall_subset_of_isPadicBall {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]}
    (hxy : x ≠ y) {B : Set ℤ_[p]} (hB : IsPadicBall p B) (hx : x ∈ B) (hy : y ∈ B) :
    smallestCommonPadicBall x y ⊆ B := by
  rcases isPadicBall_iff.mp hB with ⟨k, a, rfl⟩
  exact smallestCommonPadicBall_subset_of_mem hxy hx hy

/-- Symmetry of `smallestCommonPadicBall`: $B(x, y) = B(y, x)$ for all $x, y \in \mathbb{Z}_p$. -/
theorem smallestCommonPadicBall_comm {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) :
    smallestCommonPadicBall x y = smallestCommonPadicBall y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · exact le_antisymm
      (smallestCommonPadicBall_subset_of_mem hxy
        (mem_smallestCommonPadicBall_right y x) (mem_smallestCommonPadicBall_left y x))
      (smallestCommonPadicBall_subset_of_mem (Ne.symm hxy)
        (mem_smallestCommonPadicBall_right x y) (mem_smallestCommonPadicBall_left x y))

/-- For all $x, y \in \mathbb{Z}_p$, the information depth of `smallestCommonPadicBall x y`
equals `(x - y).valuation` (for $x \ne y$, this is the intrinsic common-ball depth $\ell(x, y)$). -/
theorem padicBallDepth_smallestCommonPadicBall {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) :
    padicBallDepth p (smallestCommonPadicBall x y) = (x - y).valuation := by
  rw [smallestCommonPadicBall_def, padicBallDepth_padicBall]

/-- Bridge between intrinsic common-ball depth and `PadicInt.enatVal`: for $x \ne y$ in
$\mathbb{Z}_p$, `PadicInt.enatVal (x - y)` equals the cast of
`padicBallDepth p (smallestCommonPadicBall x y)`. -/
theorem enatVal_sub_eq_padicBallDepth {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} (hxy : x ≠ y) :
    PadicInt.enatVal (x - y) = (padicBallDepth p (smallestCommonPadicBall x y) : ℕ∞) := by
  rw [padicBallDepth_smallestCommonPadicBall, PadicInt.enatVal_of_ne_zero (sub_ne_zero.mpr hxy)]

/-- No `padicBall p k a` is minimal among all `padicBall p m b` containing $x \in \mathbb{Z}_p$
(corresponding to the diagonal $x = y$ in hierarchical locality). -/
theorem not_exists_min_padicBall_self {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    ¬∃ k : ℕ, ∃ a : ℤ_[p], x ∈ padicBall p k a ∧
      ∀ (m : ℕ) (b : ℤ_[p]), x ∈ padicBall p m b → padicBall p k a ⊆ padicBall p m b := by
  rintro ⟨k, a, _, hmin⟩
  have hsub : padicBall p k a ⊆ padicBall p (k + 1) x :=
    hmin (k + 1) x (mem_padicBall_self p (k + 1) x)
  have hle : k + 1 ≤ k := padicBall_le_of_subset hsub
  omega

/-- No admissible ball $B$ is minimal among all admissible balls containing $x \in \mathbb{Z}_p$
(corresponding to the diagonal $x = y$ in hierarchical locality). -/
theorem not_exists_min_isPadicBall_self {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    ¬∃ B : Set ℤ_[p], IsPadicBall p B ∧ x ∈ B ∧
      ∀ B' : Set ℤ_[p], IsPadicBall p B' → x ∈ B' → B ⊆ B' := by
  rintro ⟨B, hB, hx, hmin⟩
  rcases isPadicBall_iff.mp hB with ⟨k, a, rfl⟩
  exact not_exists_min_padicBall_self x ⟨k, a, hx, fun m b hxb ↦
    hmin (padicBall p m b) (isPadicBall_padicBall p m b) hxb⟩

end InformationBalls

end PadicLearning
