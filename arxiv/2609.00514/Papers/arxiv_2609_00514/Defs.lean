/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
B. Miller, "$n$-Scrambled Cantor Sets", arXiv:2609.00514 (2026-09-24),
https://arxiv.org/abs/2609.00514. Original paper copyright (c) 2026 B. Miller, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Dynamics.Topological.Scrambled
public import PaperLib.SetTheory.Descriptive.BorelHypergraph
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Denumerable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Definitions and Coding Construction for $n$-Scrambled Cantor Sets (`arXiv:2609.00514`)

This module introduces the metric, hypergraph-homomorphism, and coding infrastructure from
B. Miller, *"$n$-Scrambled Cantor Sets"* (`arXiv:2609.00514`, 2026-09-24):

1. **Product metric $\rho$ on $2^\mathbb{Z}$ (`Papers.arxiv_2609_00514.bilateralProductMetric`)**:
   the explicit metric $\rho(c, d) = \sum_{i \in \mathbb{Z}} |c(i) - d(i)| / 2^{|i|}$ inducing the
   product topology on $\mathbb{Z} \to \mathrm{Bool}$, with single-coordinate lower bounds and
   window-agreement tail bounds $\rho(c, d) \le 2 / 2^a$.
2. **Sequence relations and orbit saturation (`injSeqRel`, `clqGeSeqRel`, `indSeqRel`,
   `distScrambledSeqRel`, `distSeparatedSeqRel`, `notSeparatedSeqRel`, `notScrambledSeqRel`,
   `IsSeqHom`, `IsPairSeqHom`, `orbitSat`)**:
   variable-arity finite-sequence relations on $X$, relation-pair homomorphisms, and two-sided
   integer-power orbit saturation $[Y]_T = \bigcup_{i \in \mathbb{Z}} T^i(Y)$.
3. **Near bijections, closed approximations, and coding schemes (`IsNearBijection`, `approxRel`,
   `CodeTag`, `CodingScheme`, `mkCodingScheme`, `CodingScheme.pi`)**:
   prefix cylinders $\mathcal{N}_s$, near bijections $p \colon 2^\ell \to n'$, closed prefix
   approximations $G_{\ell, m}$, the canonical sparse spacing $I$ and coding map
   $\pi \colon 2^\mathbb{N} \to 2^\mathbb{Z}$, and continuity of $\pi$.

## Main declarations

- `Papers.arxiv_2609_00514.rhoTerm`, `Papers.arxiv_2609_00514.rhoDist`,
  `Papers.arxiv_2609_00514.le_rhoDist_of_ne`,
  `Papers.arxiv_2609_00514.rhoDist_le_of_eqOn_Icc`,
  `Papers.arxiv_2609_00514.bilateralProductMetric`.
- `Papers.arxiv_2609_00514.injSeqRel`, `Papers.arxiv_2609_00514.clqGeSeqRel`,
  `Papers.arxiv_2609_00514.indSeqRel`, `Papers.arxiv_2609_00514.distScrambledSeqRel`,
  `Papers.arxiv_2609_00514.distSeparatedSeqRel`, `Papers.arxiv_2609_00514.notSeparatedSeqRel`,
  `Papers.arxiv_2609_00514.notScrambledSeqRel`, `Papers.arxiv_2609_00514.IsSeqHom`,
  `Papers.arxiv_2609_00514.IsPairSeqHom`, `Papers.arxiv_2609_00514.unionSeqRel`,
  `Papers.arxiv_2609_00514.orbitSat`.
- `Papers.arxiv_2609_00514.restrictPrefix`, `Papers.arxiv_2609_00514.prefixCylinder`,
  `Papers.arxiv_2609_00514.IsNearBijection`, `Papers.arxiv_2609_00514.nearBijectionInv`,
  `Papers.arxiv_2609_00514.exists_isNearBijection_of_injective`,
  `Papers.arxiv_2609_00514.approxRel`, `Papers.arxiv_2609_00514.adj_of_forall_approxRel`,
  `Papers.arxiv_2609_00514.CodeTag`, `Papers.arxiv_2609_00514.CodingScheme`,
  `Papers.arxiv_2609_00514.mkCodingScheme`,
  `Papers.arxiv_2609_00514.continuous_mkCodingScheme_pi`.

## Source correspondence

- `threescrambled.tex` (Introduction and §1, `arXiv:2609.00514`):
  - Notation and definitions of $\mathrm{INJ}^n_X$, $\mathrm{CLQ}^{\ge n}_G$, $\mathrm{IND}^n_G$,
    $(\mathrm{D})\mathrm{SCR}_f$, $(\mathrm{D})\mathrm{SEP}_f$, homomorphisms, and saturation
    $[Y]_T$.
  - Coding scheme and product metric $\rho(c, d) = \sum_{i \in \mathbb{Z}} |c(i) - d(i)| / 2^{|i|}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_00514

open Descriptive Dynamics Filter Function Set Topology
open scoped Topology

section BilateralProductMetric

/-- Single-coordinate summand $|c(i) - d(i)| / 2^{|i|}$ of the bilateral product metric $\rho$ on
$\mathbb{Z} \to \mathrm{Bool}$. -/
noncomputable def rhoTerm (c d : ℤ → Bool) (i : ℤ) : ℝ :=
  if c i = d i then 0 else (1 / 2 : ℝ) ^ i.natAbs

lemma rhoTerm_def (c d : ℤ → Bool) (i : ℤ) :
    rhoTerm c d i = if c i = d i then 0 else (1 / 2 : ℝ) ^ i.natAbs := rfl

lemma rhoTerm_nonneg (c d : ℤ → Bool) (i : ℤ) : 0 ≤ rhoTerm c d i := by
  dsimp only [rhoTerm]
  split_ifs <;> positivity

lemma rhoTerm_self (c : ℤ → Bool) (i : ℤ) : rhoTerm c c i = 0 := by
  simp [rhoTerm]

lemma rhoTerm_comm (c d : ℤ → Bool) (i : ℤ) : rhoTerm c d i = rhoTerm d c i := by
  simp only [rhoTerm, eq_comm]

lemma rhoTerm_triangle (c d e : ℤ → Bool) (i : ℤ) :
    rhoTerm c e i ≤ rhoTerm c d i + rhoTerm d e i := by
  dsimp only [rhoTerm]
  by_cases hce : c i = e i
  · rw [ite_eq_left hce]
    split_ifs <;> positivity
  · rw [ite_eq_right hce]
    by_cases hcd : c i = d i
    · have hde : d i ≠ e i := fun h ↦ hce (hcd.trans h)
      rw [ite_eq_left hcd, ite_eq_right hde, zero_add]
    · rw [ite_eq_right hcd]
      have h0 : 0 ≤ if d i = e i then (0 : ℝ) else (1 / 2 : ℝ) ^ i.natAbs := by
        split_ifs <;> positivity
      linarith

lemma rhoTerm_le_pow (c d : ℤ → Bool) (i : ℤ) : rhoTerm c d i ≤ (1 / 2 : ℝ) ^ i.natAbs := by
  dsimp only [rhoTerm]
  split_ifs
  · positivity
  · exact le_rfl

lemma summable_inv_two_natAbs : Summable (fun i : ℤ ↦ (1 / 2 : ℝ) ^ i.natAbs) := by
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · simpa using summable_geometric_two
  · have hshift : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr summable_geometric_two
    refine hshift.congr fun n ↦ ?_
    have hnatAbs : (-(n + 1 : ℤ)).natAbs = n + 1 := by omega
    rw [hnatAbs]

lemma summable_rhoTerm (c d : ℤ → Bool) : Summable (rhoTerm c d) :=
  Summable.of_nonneg_of_le (rhoTerm_nonneg c d) (rhoTerm_le_pow c d) summable_inv_two_natAbs

/-- The bilateral product metric $\rho(c, d) = \sum_{i \in \mathbb{Z}} |c(i) - d(i)| / 2^{|i|}$
on $\mathbb{Z} \to \mathrm{Bool}$. -/
noncomputable def rhoDist (c d : ℤ → Bool) : ℝ :=
  ∑' i : ℤ, rhoTerm c d i

lemma rhoDist_def (c d : ℤ → Bool) : rhoDist c d = ∑' i : ℤ, rhoTerm c d i := rfl

lemma rhoDist_nonneg (c d : ℤ → Bool) : 0 ≤ rhoDist c d :=
  tsum_nonneg (rhoTerm_nonneg c d)

@[simp]
lemma rhoDist_self (c : ℤ → Bool) : rhoDist c c = 0 := by
  simp [rhoDist, rhoTerm_self]

lemma rhoDist_comm (c d : ℤ → Bool) : rhoDist c d = rhoDist d c := by
  simp only [rhoDist, rhoTerm_comm]

lemma rhoDist_triangle (c d e : ℤ → Bool) : rhoDist c e ≤ rhoDist c d + rhoDist d e := by
  rw [rhoDist_def, rhoDist_def, rhoDist_def,
    ← (summable_rhoTerm c d).tsum_add (summable_rhoTerm d e)]
  exact (summable_rhoTerm c e).tsum_le_tsum (rhoTerm_triangle c d e)
    ((summable_rhoTerm c d).add (summable_rhoTerm d e))

/-- Single-coordinate lower bound: if $c(i) \neq d(i)$ then $2^{-|i|} \le \rho(c, d)$. -/
theorem le_rhoDist_of_ne {c d : ℤ → Bool} {i : ℤ} (h : c i ≠ d i) :
    (1 / 2 : ℝ) ^ i.natAbs ≤ rhoDist c d := by
  have hterm : rhoTerm c d i = (1 / 2 : ℝ) ^ i.natAbs := by
    simp [rhoTerm, ite_eq_right h]
  rw [← hterm, rhoDist_def]
  exact (summable_rhoTerm c d).le_tsum i (fun j _ ↦ rhoTerm_nonneg c d j)

lemma rhoDist_eq_zero_iff {c d : ℤ → Bool} : rhoDist c d = 0 ↔ c = d := by
  refine ⟨fun h0 ↦ funext fun i ↦ ?_, fun h ↦ h ▸ rhoDist_self c⟩
  by_contra hne
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ i.natAbs := by positivity
  linarith [le_rhoDist_of_ne hne]

private lemma tsum_tail_inv_two_natAbs (a : ℕ) :
    (∑' i : ℤ, if i.natAbs ≤ a then (0 : ℝ) else (1 / 2 : ℝ) ^ i.natAbs) =
      2 * (1 / 2 : ℝ) ^ a := by
  let g : ℤ → ℝ := fun i ↦ if i.natAbs ≤ a then 0 else (1 / 2 : ℝ) ^ i.natAbs
  have hg_sum : Summable g := by
    refine Summable.of_nonneg_of_le (fun i ↦ by dsimp [g]; split_ifs <;> positivity)
      (fun i ↦ by
        dsimp [g]
        by_cases h_le : i.natAbs ≤ a
        · rw [ite_eq_left h_le]
          positivity
        · rw [ite_eq_right h_le])
      summable_inv_two_natAbs
  have hg_pos : Summable (fun n : ℕ ↦ g (n + 1)) :=
    hg_sum.comp_injective fun _ _ h ↦ by omega
  have hg_neg : Summable (fun n : ℕ ↦ g (-(n + 1 : ℤ))) :=
    hg_sum.comp_injective fun _ _ h ↦ by omega
  have hsplit : ∑' i : ℤ, g i =
      (∑' n : ℕ, g (n + 1)) + g 0 + (∑' n : ℕ, g (-(n + 1 : ℤ))) :=
    tsum_of_add_one_of_neg_add_one hg_pos hg_neg
  have hg0 : g 0 = 0 := by simp [g]
  have hpos_eq : (fun n : ℕ ↦ g (n + 1)) =
      fun n : ℕ ↦ if a ≤ n then (2 : ℝ)⁻¹ ^ (n + 1) else 0 := by
    ext n
    dsimp [g]
    have hna : ((n + 1 : ℤ)).natAbs = n + 1 := by omega
    rw [hna]
    by_cases hle : n + 1 ≤ a
    · have hnot : ¬ a ≤ n := by omega
      rw [ite_eq_left hle, ite_eq_right hnot]
    · have ha : a ≤ n := by omega
      rw [ite_eq_right hle, ite_eq_left ha, one_div]
  have hneg_eq : (fun n : ℕ ↦ g (-(n + 1 : ℤ))) =
      fun n : ℕ ↦ if a ≤ n then (2 : ℝ)⁻¹ ^ (n + 1) else 0 := by
    ext n
    dsimp [g]
    have hna : (-(n + 1 : ℤ)).natAbs = n + 1 := by omega
    rw [hna]
    by_cases hle : n + 1 ≤ a
    · have hnot : ¬ a ≤ n := by omega
      rw [ite_eq_left hle, ite_eq_right hnot]
    · have ha : a ≤ n := by omega
      rw [ite_eq_right hle, ite_eq_left ha, one_div]
  have hbranch : (∑' n : ℕ, if a ≤ n then (2 : ℝ)⁻¹ ^ (n + 1) else (0 : ℝ)) =
      (1 / 2 : ℝ) ^ a := by
    have hmul : (fun n : ℕ ↦ if a ≤ n then (2 : ℝ)⁻¹ ^ (n + 1) else (0 : ℝ)) =
        fun n : ℕ ↦ (if a ≤ n then (2 : ℝ)⁻¹ ^ n else 0) * (2 : ℝ)⁻¹ := by
      ext n
      split_ifs <;> simp [pow_succ]
    rw [hmul, tsum_mul_right, tsum_geometric_inv_two_ge a]
    ring
  rw [hsplit, hg0, add_zero, hpos_eq, hneg_eq, hbranch]
  ring

/-- Window-agreement tail bound: if $c$ and $d$ agree on $[-a, a]$, then
$\rho(c, d) \le 2 / 2^a$. -/
theorem rhoDist_le_of_eqOn_Icc {c d : ℤ → Bool} {a : ℕ}
    (hagree : ∀ i ∈ Set.Icc (-(a : ℤ)) (a : ℤ), c i = d i) :
    rhoDist c d ≤ 2 / (2 : ℝ) ^ a := by
  let tail : ℤ → ℝ := fun i ↦ if i.natAbs ≤ a then 0 else (1 / 2 : ℝ) ^ i.natAbs
  have htail_sum : Summable tail := by
    refine Summable.of_nonneg_of_le (fun i ↦ by dsimp [tail]; split_ifs <;> positivity)
      (fun i ↦ by
        dsimp [tail]
        by_cases h_le : i.natAbs ≤ a
        · rw [ite_eq_left h_le]
          positivity
        · rw [ite_eq_right h_le])
      summable_inv_two_natAbs
  have hle : ∀ i : ℤ, rhoTerm c d i ≤ tail i := fun i ↦ by
    dsimp [rhoTerm, tail]
    by_cases hi : i.natAbs ≤ a
    · have hmem : i ∈ Set.Icc (-(a : ℤ)) (a : ℤ) := by
        simp only [Set.mem_Icc]
        omega
      rw [ite_eq_left (hagree i hmem), ite_eq_left hi]
    · rw [ite_eq_right hi]
      split_ifs
      · positivity
      · exact le_rfl
  have htsum := (summable_rhoTerm c d).tsum_le_tsum hle htail_sum
  rw [tsum_tail_inv_two_natAbs a] at htsum
  calc rhoDist c d ≤ 2 * (1 / 2 : ℝ) ^ a := htsum
    _ = 2 / (2 : ℝ) ^ a := by rw [one_div, inv_pow, div_eq_mul_inv]

/-- The bilateral product metric space on `ℤ → Bool` defined by `rhoDist`, whose induced topology
is definitionally equal to `Pi.topologicalSpace`. -/
@[instance_reducible]
noncomputable def bilateralProductMetric : MetricSpace (ℤ → Bool) :=
  MetricSpace.ofDistTopology rhoDist rhoDist_self rhoDist_comm rhoDist_triangle
    (fun s ↦ by
      refine ⟨fun hs c hcs ↦ ?_, fun h ↦ isOpen_iff_forall_mem_open.mpr fun c hcs ↦ ?_⟩
      · obtain ⟨I, t, ht_mem, hsub⟩ := isOpen_pi_iff.mp hs c hcs
        let a : ℕ := I.sup Int.natAbs
        refine ⟨(1 / 2 : ℝ) ^ a, by positivity, fun d hd ↦ hsub ?_⟩
        intro i hi
        have hle_a : i.natAbs ≤ a := Finset.le_sup (f := Int.natAbs) hi
        have hpow_le : (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ i.natAbs :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hle_a
        have hcd : c i = d i := by
          by_contra hne
          have hlow := le_rhoDist_of_ne hne
          linarith
        rw [← hcd]
        exact (ht_mem i hi).2
      · obtain ⟨ε, hε, hball⟩ := h c hcs
        obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (half_pos hε) one_half_lt_one
        let U : Set (ℤ → Bool) := ⋂ i ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
          (fun d : ℤ → Bool ↦ d i) ⁻¹' {c i}
        refine ⟨U, fun d hd ↦ hball d ?_, ?_, ?_⟩
        · refine (rhoDist_le_of_eqOn_Icc (a := a) fun i hi ↦ ?_).trans_lt ?_
          · have hmem : d ∈ (fun e : ℤ → Bool ↦ e i) ⁻¹' {c i} :=
              Set.mem_iInter₂.mp hd i (Finset.mem_Icc.mpr hi)
            exact (Set.mem_singleton_iff.mp hmem).symm
          · calc 2 / (2 : ℝ) ^ a = 2 * (1 / 2 : ℝ) ^ a := by rw [one_div, inv_pow, div_eq_mul_inv]
              _ < 2 * (ε / 2) := by linarith
              _ = ε := by ring
        · refine isOpen_biInter_finset fun i _ ↦ ?_
          exact (isOpen_discrete _).preimage (continuous_apply i)
        · exact Set.mem_iInter₂.mpr fun i _ ↦ rfl)
    (fun _ _ h ↦ rhoDist_eq_zero_iff.mp h)

lemma bilateralProductMetric_dist_eq (c d : ℤ → Bool) :
    @dist (ℤ → Bool) bilateralProductMetric.toDist c d = rhoDist c d :=
  rfl

lemma bilateralProductMetric_topology_eq :
    @UniformSpace.toTopologicalSpace (ℤ → Bool) bilateralProductMetric.toUniformSpace =
      Pi.topologicalSpace :=
  rfl

end BilateralProductMetric

section SequenceRelationsAndSaturation

/-- Injective tuples of length `n` in `X` ($\mathrm{INJ}^n_X$), viewed as a variable-arity
sequence relation. -/
def injSeqRel (X : Type*) (n : ℕ) (k : ℕ) : Set (Fin k → X) :=
  {c : Fin k → X | k = n ∧ Injective c}

lemma injSeqRel_def (X : Type*) (n k : ℕ) :
    injSeqRel X n k = {c : Fin k → X | k = n ∧ Injective c} := rfl

@[simp, grind =]
lemma mem_injSeqRel_iff {X : Type*} {n k : ℕ} {c : Fin k → X} :
    c ∈ injSeqRel X n k ↔ k = n ∧ Injective c := Iff.rfl

/-- Injective finite sequences of length at least `n` whose images are `G`-cliques
($\mathrm{CLQ}^{\ge n}_G$). -/
def clqGeSeqRel {X : Type*} (G : SimpleGraph X) (n : ℕ) (k : ℕ) : Set (Fin k → X) :=
  {c : Fin k → X | n ≤ k ∧ Injective c ∧ G.IsClique (Set.range c)}

lemma clqGeSeqRel_def {X : Type*} (G : SimpleGraph X) (n k : ℕ) :
    clqGeSeqRel G n k = {c : Fin k → X | n ≤ k ∧ Injective c ∧ G.IsClique (Set.range c)} := rfl

@[simp, grind =]
lemma mem_clqGeSeqRel_iff {X : Type*} {G : SimpleGraph X} {n k : ℕ} {c : Fin k → X} :
    c ∈ clqGeSeqRel G n k ↔ n ≤ k ∧ Injective c ∧ G.IsClique (Set.range c) := Iff.rfl

/-- Injective sequences of length `n` whose images are `G`-independent ($\mathrm{IND}^n_G$). -/
def indSeqRel {X : Type*} (G : SimpleGraph X) (n : ℕ) (k : ℕ) : Set (Fin k → X) :=
  {c : Fin k → X | k = n ∧ Injective c ∧ G.IsIndepSet (Set.range c)}

lemma indSeqRel_def {X : Type*} (G : SimpleGraph X) (n k : ℕ) :
    indSeqRel G n k = {c : Fin k → X | k = n ∧ Injective c ∧ G.IsIndepSet (Set.range c)} := rfl

@[simp, grind =]
lemma mem_indSeqRel_iff {X : Type*} {G : SimpleGraph X} {n k : ℕ} {c : Fin k → X} :
    c ∈ indSeqRel G n k ↔ k = n ∧ Injective c ∧ G.IsIndepSet (Set.range c) := Iff.rfl

/-- Distributionally scrambled finite sequences ($\mathrm{DSCR}_f$). -/
def distScrambledSeqRel {Y : Type*} [PseudoMetricSpace Y] (f : Y → Y) (k : ℕ) :
    Set (Fin k → Y) :=
  {c : Fin k → Y | Dynamics.IsDistScrambledTuple f c}

lemma distScrambledSeqRel_def {Y : Type*} [PseudoMetricSpace Y] (f : Y → Y) (k : ℕ) :
    distScrambledSeqRel f k = {c : Fin k → Y | Dynamics.IsDistScrambledTuple f c} := rfl

@[simp, grind =]
lemma mem_distScrambledSeqRel_iff {Y : Type*} [PseudoMetricSpace Y] {f : Y → Y} {k : ℕ}
    {c : Fin k → Y} : c ∈ distScrambledSeqRel f k ↔ Dynamics.IsDistScrambledTuple f c := Iff.rfl

/-- Distributionally separated finite sequences ($\mathrm{DSEP}_f$). -/
def distSeparatedSeqRel {Y : Type*} [PseudoMetricSpace Y] (f : Y → Y) (k : ℕ) :
    Set (Fin k → Y) :=
  {c : Fin k → Y | Dynamics.IsDistSeparatedTuple f c}

lemma distSeparatedSeqRel_def {Y : Type*} [PseudoMetricSpace Y] (f : Y → Y) (k : ℕ) :
    distSeparatedSeqRel f k = {c : Fin k → Y | Dynamics.IsDistSeparatedTuple f c} := rfl

@[simp, grind =]
lemma mem_distSeparatedSeqRel_iff {Y : Type*} [PseudoMetricSpace Y] {f : Y → Y} {k : ℕ}
    {c : Fin k → Y} : c ∈ distSeparatedSeqRel f k ↔ Dynamics.IsDistSeparatedTuple f c := Iff.rfl

/-- Complement of separated finite sequences ($\mathord{\sim}\mathrm{SEP}_f$). -/
def notSeparatedSeqRel {Y : Type*} [PseudoMetricSpace Y] (f : Y → Y) (k : ℕ) :
    Set (Fin k → Y) :=
  {c : Fin k → Y | ¬ Dynamics.IsSeparatedTuple f c}

lemma notSeparatedSeqRel_def {Y : Type*} [PseudoMetricSpace Y] (f : Y → Y) (k : ℕ) :
    notSeparatedSeqRel f k = {c : Fin k → Y | ¬ Dynamics.IsSeparatedTuple f c} := rfl

@[simp, grind =]
lemma mem_notSeparatedSeqRel_iff {Y : Type*} [PseudoMetricSpace Y] {f : Y → Y} {k : ℕ}
    {c : Fin k → Y} : c ∈ notSeparatedSeqRel f k ↔ ¬ Dynamics.IsSeparatedTuple f c := Iff.rfl

/-- Complement of scrambled finite sequences ($\mathord{\sim}\mathrm{SCR}_f$). -/
def notScrambledSeqRel {Y : Type*} [PseudoMetricSpace Y] (f : Y → Y) (k : ℕ) :
    Set (Fin k → Y) :=
  {c : Fin k → Y | ¬ Dynamics.IsScrambledTuple f c}

lemma notScrambledSeqRel_def {Y : Type*} [PseudoMetricSpace Y] (f : Y → Y) (k : ℕ) :
    notScrambledSeqRel f k = {c : Fin k → Y | ¬ Dynamics.IsScrambledTuple f c} := rfl

@[simp, grind =]
lemma mem_notScrambledSeqRel_iff {Y : Type*} [PseudoMetricSpace Y] {f : Y → Y} {k : ℕ}
    {c : Fin k → Y} : c ∈ notScrambledSeqRel f k ↔ ¬ Dynamics.IsScrambledTuple f c := Iff.rfl

/-- A homomorphism from a finite-sequence relation `R` on `X` to `S` on `Y`. -/
def IsSeqHom {X Y : Type*} (R : ∀ k : ℕ, Set (Fin k → X)) (S : ∀ k : ℕ, Set (Fin k → Y))
    (π : X → Y) : Prop :=
  ∀ ⦃k : ℕ⦄ (c : Fin k → X), c ∈ R k → π ∘ c ∈ S k

lemma isSeqHom_def {X Y : Type*} (R : ∀ k : ℕ, Set (Fin k → X)) (S : ∀ k : ℕ, Set (Fin k → Y))
    (π : X → Y) :
    IsSeqHom R S π = (∀ ⦃k : ℕ⦄ (c : Fin k → X), c ∈ R k → π ∘ c ∈ S k) := rfl

@[simp, grind =]
lemma isSeqHom_iff {X Y : Type*} {R : ∀ k : ℕ, Set (Fin k → X)}
    {S : ∀ k : ℕ, Set (Fin k → Y)} {π : X → Y} :
    IsSeqHom R S π ↔ ∀ ⦃k : ℕ⦄ (c : Fin k → X), c ∈ R k → π ∘ c ∈ S k := Iff.rfl

/-- A pair homomorphism from `(R, R')` to `(S, S')`. -/
def IsPairSeqHom {X Y : Type*} (R R' : ∀ k : ℕ, Set (Fin k → X))
    (S S' : ∀ k : ℕ, Set (Fin k → Y)) (π : X → Y) : Prop :=
  IsSeqHom R S π ∧ IsSeqHom R' S' π

lemma isPairSeqHom_def {X Y : Type*} (R R' : ∀ k : ℕ, Set (Fin k → X))
    (S S' : ∀ k : ℕ, Set (Fin k → Y)) (π : X → Y) :
    IsPairSeqHom R R' S S' π = (IsSeqHom R S π ∧ IsSeqHom R' S' π) := rfl

@[simp, grind =]
lemma isPairSeqHom_iff {X Y : Type*} {R R' : ∀ k : ℕ, Set (Fin k → X)}
    {S S' : ∀ k : ℕ, Set (Fin k → Y)} {π : X → Y} :
    IsPairSeqHom R R' S S' π ↔ IsSeqHom R S π ∧ IsSeqHom R' S' π := Iff.rfl

/-- Union of two variable-arity sequence relations. -/
def unionSeqRel {X : Type*} (R₁ R₂ : ∀ k : ℕ, Set (Fin k → X)) (k : ℕ) : Set (Fin k → X) :=
  R₁ k ∪ R₂ k

@[simp, grind =]
lemma mem_unionSeqRel_iff {X : Type*} {R₁ R₂ : ∀ k : ℕ, Set (Fin k → X)} {k : ℕ}
    {c : Fin k → X} : c ∈ unionSeqRel R₁ R₂ k ↔ c ∈ R₁ k ∨ c ∈ R₂ k := Iff.rfl

/-- Two-sided orbit saturation $[Y]_T = \bigcup_{i \in \mathbb{Z}} T^i(Y)$ under a bijection
`T : Equiv.Perm X`. -/
def orbitSat {X : Type*} (T : Equiv.Perm X) (Y : Set X) : Set X :=
  ⋃ i : ℤ, (T ^ i) '' Y

lemma orbitSat_def {X : Type*} (T : Equiv.Perm X) (Y : Set X) :
    orbitSat T Y = ⋃ i : ℤ, (T ^ i) '' Y := rfl

@[simp, grind =]
lemma mem_orbitSat_iff {X : Type*} {T : Equiv.Perm X} {Y : Set X} {y : X} :
    y ∈ orbitSat T Y ↔ ∃ i : ℤ, ∃ x ∈ Y, (T ^ i) x = y := by
  simp only [orbitSat_def, Set.mem_iUnion, Set.mem_image]

lemma subset_orbitSat {X : Type*} (T : Equiv.Perm X) (Y : Set X) : Y ⊆ orbitSat T Y :=
  fun y hy ↦ mem_orbitSat_iff.mpr ⟨0, y, hy, rfl⟩

lemma image_zpow_orbitSat {X : Type*} (T : Equiv.Perm X) (Y : Set X) (i : ℤ) :
    (T ^ i) '' orbitSat T Y = orbitSat T Y := by
  ext y
  simp only [mem_image, mem_orbitSat_iff]
  constructor
  · rintro ⟨_, ⟨j, x, hx, rfl⟩, rfl⟩
    refine ⟨i + j, x, hx, ?_⟩
    rw [zpow_add, Equiv.Perm.mul_apply]
  · rintro ⟨j, x, hx, rfl⟩
    refine ⟨(T ^ (-i + j)) x, ⟨-i + j, x, hx, rfl⟩, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← zpow_add]
    have hsum : i + (-i + j) = j := by omega
    rw [hsum]

lemma image_orbitSat {X : Type*} (T : Equiv.Perm X) (Y : Set X) :
    T '' orbitSat T Y = orbitSat T Y := by
  have h := image_zpow_orbitSat T Y 1
  rwa [zpow_one] at h

lemma image_symm_orbitSat {X : Type*} (T : Equiv.Perm X) (Y : Set X) :
    T.symm '' orbitSat T Y = orbitSat T Y := by
  have h := image_zpow_orbitSat T Y (-1)
  rwa [zpow_neg_one] at h

end SequenceRelationsAndSaturation

section NearBijectionsAndApproxGraph

/-- Prefix restriction `c ↾ ℓ : Fin ℓ → Bool` of `c : ℕ → Bool`. -/
def restrictPrefix (c : ℕ → Bool) (ℓ : ℕ) : Fin ℓ → Bool :=
  fun i ↦ c i

lemma restrictPrefix_def (c : ℕ → Bool) (ℓ : ℕ) :
    restrictPrefix c ℓ = fun i : Fin ℓ ↦ c i := rfl

@[simp, grind =]
lemma restrictPrefix_apply (c : ℕ → Bool) (ℓ : ℕ) (i : Fin ℓ) :
    restrictPrefix c ℓ i = c i := rfl

lemma continuous_restrictPrefix (ℓ : ℕ) : Continuous (fun c : ℕ → Bool ↦ restrictPrefix c ℓ) :=
  continuous_pi fun i ↦ continuous_apply i.1

/-- The cylinder set $\mathcal{N}_s = \{c \in 2^\mathbb{N} \mid c \upharpoonright \ell = s\}$
for `s : Fin ℓ → Bool`. -/
def prefixCylinder {ℓ : ℕ} (s : Fin ℓ → Bool) : Set (ℕ → Bool) :=
  {c : ℕ → Bool | restrictPrefix c ℓ = s}

lemma prefixCylinder_def {ℓ : ℕ} (s : Fin ℓ → Bool) :
    prefixCylinder s = {c : ℕ → Bool | restrictPrefix c ℓ = s} := rfl

@[simp, grind =]
lemma mem_prefixCylinder_iff {ℓ : ℕ} {s : Fin ℓ → Bool} {c : ℕ → Bool} :
    c ∈ prefixCylinder s ↔ restrictPrefix c ℓ = s := Iff.rfl

/-- A function $p \colon 2^\ell \to n'$ is a **near bijection** if it sends $0^\ell$ to $0$,
has strictly more than one preimage of $0$, and induces a bijection from
$2^\ell \setminus p^{-1}(0)$ onto $n' \setminus \{0\}$. -/
def IsNearBijection {ℓ n' : ℕ} (p : (Fin ℓ → Bool) → Fin n') : Prop :=
  (∃ w₀ : Fin ℓ → Bool, w₀ = (fun _ ↦ false) ∧ (p w₀).val = 0) ∧
    (∃ w₁ : Fin ℓ → Bool, w₁ ≠ (fun _ ↦ false) ∧ (p w₁).val = 0) ∧
    Set.BijOn p {w : Fin ℓ → Bool | (p w).val ≠ 0} {k : Fin n' | k.val ≠ 0}

lemma isNearBijection_def {ℓ n' : ℕ} (p : (Fin ℓ → Bool) → Fin n') :
    IsNearBijection p =
      ((∃ w₀ : Fin ℓ → Bool, w₀ = (fun _ ↦ false) ∧ (p w₀).val = 0) ∧
        (∃ w₁ : Fin ℓ → Bool, w₁ ≠ (fun _ ↦ false) ∧ (p w₁).val = 0) ∧
        Set.BijOn p {w : Fin ℓ → Bool | (p w).val ≠ 0} {k : Fin n' | k.val ≠ 0}) := rfl

lemma IsNearBijection.apply_zero_seq {ℓ n' : ℕ} {p : (Fin ℓ → Bool) → Fin n'}
    (hp : IsNearBijection p) : (p (fun _ ↦ false)).val = 0 := by
  obtain ⟨w₀, rfl, hw₀⟩ := hp.1
  exact hw₀

lemma IsNearBijection.exists_unique_inv {ℓ n' : ℕ} {p : (Fin ℓ → Bool) → Fin n'}
    (hp : IsNearBijection p) {k : Fin n'} (hk : k.val ≠ 0) :
    ∃! w : Fin ℓ → Bool, p w = k := by
  obtain ⟨w, hw_mem, rfl⟩ := hp.2.2.surjOn hk
  refine ⟨w, rfl, fun w' hw' ↦ ?_⟩
  have hw'_mem : w' ∈ {u : Fin ℓ → Bool | (p u).val ≠ 0} := by
    simpa [hw'] using hk
  exact hp.2.2.injOn hw'_mem hw_mem hw'

/-- Canonical inverse $p^{-1}(k) \in 2^\ell$ for `0 < k < n'` under a near bijection `p`. -/
noncomputable def nearBijectionInv {ℓ n' : ℕ} {p : (Fin ℓ → Bool) → Fin n'}
    (hp : IsNearBijection p) {k : Fin n'} (hk : k.val ≠ 0) : Fin ℓ → Bool :=
  (hp.exists_unique_inv hk).choose

lemma nearBijectionInv_apply {ℓ n' : ℕ} {p : (Fin ℓ → Bool) → Fin n'}
    (hp : IsNearBijection p) {k : Fin n'} (hk : k.val ≠ 0) :
    p (nearBijectionInv hp hk) = k :=
  (hp.exists_unique_inv hk).choose_spec.1

lemma eq_nearBijectionInv_of_apply_eq {ℓ n' : ℕ} {p : (Fin ℓ → Bool) → Fin n'}
    (hp : IsNearBijection p) {k : Fin n'} (hk : k.val ≠ 0) {w : Fin ℓ → Bool} (hw : p w = k) :
    w = nearBijectionInv hp hk :=
  (hp.exists_unique_inv hk).choose_spec.2 w hw

/-- Existence of a near bijection realizing prescribed distinct `ℓ`-bit prefixes of an `n'`-tuple
when `2 ≤ n' < 2 ^ ℓ` and nonzero indices avoid the all-zero prefix `0^ℓ`. -/
lemma exists_isNearBijection_of_injective {ℓ n' : ℕ} (hn' : 2 ≤ n') (hl : n' < 2 ^ ℓ)
    {c : Fin n' → (ℕ → Bool)} (hinj : Injective (fun k : Fin n' ↦ restrictPrefix (c k) ℓ))
    (h0_pref : ∀ k : Fin n', k.val ≠ 0 → restrictPrefix (c k) ℓ ≠ (fun _ ↦ false)) :
    ∃ p : (Fin ℓ → Bool) → Fin n',
      IsNearBijection p ∧
      (∀ k : Fin n', k.val ≠ 0 → p (restrictPrefix (c k) ℓ) = k) ∧
      ((p (restrictPrefix (c ⟨0, by omega⟩) ℓ)).val = 0) := by
  classical
  let p : (Fin ℓ → Bool) → Fin n' := fun w ↦
    if h : ∃ k : Fin n', k.val ≠ 0 ∧ restrictPrefix (c k) ℓ = w then h.choose else ⟨0, by omega⟩
  have hp_pos : ∀ k : Fin n', k.val ≠ 0 → p (restrictPrefix (c k) ℓ) = k := fun k hk ↦ by
    dsimp only [p]
    split_ifs with h_if
    · exact hinj h_if.choose_spec.2
    · exact False.elim (h_if ⟨k, hk, rfl⟩)
  have hp_c0 : (p (restrictPrefix (c ⟨0, by omega⟩) ℓ)).val = 0 := by
    dsimp only [p]
    split_ifs with h_if
    · obtain ⟨k, hk, heq⟩ := h_if
      exact False.elim (hk (congrArg Fin.val (hinj heq)))
    · rfl
  have hp_zero_seq : (p (fun _ ↦ false)).val = 0 := by
    dsimp only [p]
    split_ifs with h_if
    · obtain ⟨k, hk, heq⟩ := h_if
      exact False.elim (h0_pref k hk heq)
    · rfl
  have hp_extra : ∃ w₁ : Fin ℓ → Bool, w₁ ≠ (fun _ ↦ false) ∧ (p w₁).val = 0 := by
    let img : Finset (Fin ℓ → Bool) :=
      (Finset.univ.filter fun k : Fin n' ↦ k.val ≠ 0).image fun k ↦ restrictPrefix (c k) ℓ
    let S : Finset (Fin ℓ → Bool) := insert (fun _ ↦ false) img
    have hcard_S : S.card ≤ n' := by
      have hsub_le : (Finset.univ.filter fun k : Fin n' ↦ k.val ≠ 0).card ≤ n' - 1 := by
        have hlt_card :
            (Finset.univ.filter fun k : Fin n' ↦ k.val ≠ 0).card < Fintype.card (Fin n') :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h ↦ by
            have : (⟨0, by omega⟩ : Fin n') ∈ Finset.univ.filter fun k : Fin n' ↦ k.val ≠ 0 := by
              rw [h]; exact Finset.mem_univ _
            simp at this)
        rw [Fintype.card_fin] at hlt_card
        omega
      calc S.card ≤ img.card + 1 := Finset.card_insert_le _ _
        _ ≤ (Finset.univ.filter fun k : Fin n' ↦ k.val ≠ 0).card + 1 :=
            Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ (n' - 1) + 1 := Nat.add_le_add_right hsub_le 1
        _ = n' := Nat.sub_add_cancel (by omega)
    have hcard_univ : S.card < (Finset.univ : Finset (Fin ℓ → Bool)).card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact hcard_S.trans_lt hl
    obtain ⟨w₁, -, hw₁S⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_univ
    refine ⟨w₁, fun h ↦ hw₁S (h ▸ Finset.mem_insert_self _ _), ?_⟩
    dsimp only [p]
    split_ifs with h_if
    · obtain ⟨k, hk, heq⟩ := h_if
      exact False.elim (hw₁S (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, heq⟩)))
    · rfl
  have hp_bij : Set.BijOn p {w : Fin ℓ → Bool | (p w).val ≠ 0} {k : Fin n' | k.val ≠ 0} := by
    refine ⟨fun w hw ↦ hw, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun k hk ↦ ?_⟩
    · have hex₁ : ∃ k : Fin n', k.val ≠ 0 ∧ restrictPrefix (c k) ℓ = w₁ := by
        by_contra hno
        apply hw₁
        dsimp only [p]
        rw [dite_eq_right hno]
      have hex₂ : ∃ k : Fin n', k.val ≠ 0 ∧ restrictPrefix (c k) ℓ = w₂ := by
        by_contra hno
        apply hw₂
        dsimp only [p]
        rw [dite_eq_right hno]
      have hk₁ : p w₁ = hex₁.choose := by
        dsimp only [p]
        exact dite_eq_left hex₁
      have hk₂ : p w₂ = hex₂.choose := by
        dsimp only [p]
        exact dite_eq_left hex₂
      rw [← hex₁.choose_spec.2, ← hex₂.choose_spec.2, ← hk₁, ← hk₂, heq]
    · refine ⟨restrictPrefix (c k) ℓ, ?_, hp_pos k hk⟩
      change (p (restrictPrefix (c k) ℓ)).val ≠ 0
      rw [hp_pos k hk]
      exact hk
  exact ⟨p, ⟨⟨fun _ ↦ false, rfl, hp_zero_seq⟩, hp_extra, hp_bij⟩, hp_pos, hp_c0⟩

/-- Closed prefix approximation relation $G_{\ell, m}$: `(c, c')` agrees up to prefix length `ℓ`
with some edge of $G_m$. -/
def approxRel (G_seq : ℕ → SimpleGraph (ℕ → Bool)) (ℓ m : ℕ) (c c' : ℕ → Bool) : Prop :=
  ∃ d d' : ℕ → Bool,
    (G_seq m).Adj d d' ∧
      restrictPrefix d ℓ = restrictPrefix c ℓ ∧
      restrictPrefix d' ℓ = restrictPrefix c' ℓ

lemma approxRel_def (G_seq : ℕ → SimpleGraph (ℕ → Bool)) (ℓ m : ℕ) (c c' : ℕ → Bool) :
    approxRel G_seq ℓ m c c' =
      (∃ d d' : ℕ → Bool,
        (G_seq m).Adj d d' ∧
          restrictPrefix d ℓ = restrictPrefix c ℓ ∧
          restrictPrefix d' ℓ = restrictPrefix c' ℓ) := rfl

lemma approxRel.symm {G_seq : ℕ → SimpleGraph (ℕ → Bool)} {ℓ m : ℕ} {c c' : ℕ → Bool}
    (h : approxRel G_seq ℓ m c c') : approxRel G_seq ℓ m c' c := by
  obtain ⟨d, d', hadj, hd, hd'⟩ := h
  exact ⟨d', d, hadj.symm, hd', hd⟩

lemma approxRel_of_le {G_seq : ℕ → SimpleGraph (ℕ → Bool)} {ℓ₁ ℓ₂ m : ℕ} (hle : ℓ₁ ≤ ℓ₂)
    {c c' : ℕ → Bool} (h : approxRel G_seq ℓ₂ m c c') : approxRel G_seq ℓ₁ m c c' := by
  obtain ⟨d, d', hadj, hd, hd'⟩ := h
  refine ⟨d, d', hadj, ?_, ?_⟩
  · ext i
    exact congrFun hd ⟨i.1, i.2.trans_le hle⟩
  · ext i
    exact congrFun hd' ⟨i.1, i.2.trans_le hle⟩

/-- Closedness bridge for `G_m`: if `(c, c')` belongs to `approxRel G_seq ℓ m` for all `ℓ`, then
`(G_seq m).Adj c c'`. -/
theorem adj_of_forall_approxRel {G_seq : ℕ → SimpleGraph (ℕ → Bool)} {m : ℕ}
    (hclosed : IsClosed (G_seq m).adjSet) {c c' : ℕ → Bool}
    (h : ∀ ℓ : ℕ, approxRel G_seq ℓ m c c') : (G_seq m).Adj c c' := by
  classical
  choose d d' hd using h
  have ht1 : Filter.Tendsto d Filter.atTop (𝓝 c) := by
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_const_nhds.congr' ?_
    refine (Filter.eventually_ge_atTop (i + 1)).mono fun ℓ hℓ ↦ ?_
    exact (congrFun (hd ℓ).2.1 ⟨i, hℓ⟩).symm
  have ht2 : Filter.Tendsto d' Filter.atTop (𝓝 c') := by
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_const_nhds.congr' ?_
    refine (Filter.eventually_ge_atTop (i + 1)).mono fun ℓ hℓ ↦ ?_
    exact (congrFun (hd ℓ).2.2 ⟨i, hℓ⟩).symm
  have htend : Filter.Tendsto (fun ℓ : ℕ ↦ (d ℓ, d' ℓ)) Filter.atTop (𝓝 (c, c')) :=
    ht1.prodMk_nhds ht2
  have hmem : (c, c') ∈ (G_seq m).adjSet :=
    hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall fun ℓ ↦
      (G_seq m).mem_adjSet.mpr (hd ℓ).1)
  exact (G_seq m).mem_adjSet.mp hmem

end NearBijectionsAndApproxGraph

section CodingSchemeDef

/-- Tag alphabet indexing the three coding block types for a fixed graph exhaustion `G_seq` and
arity `n`. -/
inductive CodeTag (G_seq : ℕ → SimpleGraph (ℕ → Bool)) (n : ℕ) : Type
  /-- Projection coding tag recording coordinate `k` of `c : ℕ → Bool`. -/
  | proj (k : ℕ)
  /-- Pair-separation coding tag for `n`-tuples via near bijection `p : (Fin ℓ → Bool) → Fin n`. -/
  | pairBlock (ℓ : ℕ) (p : (Fin ℓ → Bool) → Fin n) (hp : IsNearBijection p)
  /-- Clique-separation coding tag for `n'`-tuples (`n < n'`) at stage `m` and prefix length
  `ℓ`. -/
  | cliqueBlock (ℓ m n' : ℕ) (hn' : n < n') (p : (Fin ℓ → Bool) → Fin n')
      (hp : IsNearBijection p)
      (hclq : ∀ (j k : Fin n') (hj : j.val ≠ 0) (hk : k.val ≠ 0), j < k →
        ∀ d d' : ℕ → Bool,
          d ∈ prefixCylinder (nearBijectionInv hp hj) →
          d' ∈ prefixCylinder (nearBijectionInv hp hk) →
          approxRel G_seq ℓ m d d')

lemma codeTag_countable (G_seq : ℕ → SimpleGraph (ℕ → Bool)) (n : ℕ) :
    Countable (CodeTag G_seq n) := by
  let f : CodeTag G_seq n →
      ℕ ⊕ (Σ ℓ : ℕ, ((Fin ℓ → Bool) → Fin n)) ⊕
        (Σ x : ℕ × ℕ × ℕ, ((Fin x.1 → Bool) → Fin x.2.2))
    | .proj k => Sum.inl k
    | .pairBlock ℓ p _ => Sum.inr (Sum.inl ⟨ℓ, p⟩)
    | .cliqueBlock ℓ m n' _ p _ _ => Sum.inr (Sum.inr ⟨(ℓ, m, n'), p⟩)
  have hf : Injective f := by
    intro a b hab
    cases a <;> cases b <;> simp only [f, Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.inj_iff,
      reduceCtorEq] at hab
    · subst hab; rfl
    · obtain ⟨rfl, hp⟩ := hab
      cases eq_of_heq hp
      rfl
    · obtain ⟨hxyz, hp⟩ := hab
      cases hxyz
      cases eq_of_heq hp
      rfl
  exact hf.countable

lemma codeTag_infinite (G_seq : ℕ → SimpleGraph (ℕ → Bool)) (n : ℕ) :
    Infinite (CodeTag G_seq n) :=
  Infinite.of_injective CodeTag.proj fun _ _ h ↦ CodeTag.proj.inj h

/-- Width parameter $w(a)$ associated with a coding tag $a$. -/
def tagWidth {G_seq : ℕ → SimpleGraph (ℕ → Bool)} {n : ℕ} : CodeTag G_seq n → ℕ
  | .proj _ => 0
  | .pairBlock _ _ _ => n - 2
  | .cliqueBlock _ m n' _ _ _ _ => (m + 1) * (n' - 2)

@[simp]
lemma tagWidth_proj {G_seq : ℕ → SimpleGraph (ℕ → Bool)} {n : ℕ} (k : ℕ) :
    tagWidth (G_seq := G_seq) (n := n) (.proj k) = 0 := rfl

@[simp]
lemma tagWidth_pairBlock {G_seq : ℕ → SimpleGraph (ℕ → Bool)} {n : ℕ} (ℓ : ℕ)
    (p : (Fin ℓ → Bool) → Fin n) (hp : IsNearBijection p) :
    tagWidth (G_seq := G_seq) (n := n) (.pairBlock ℓ p hp) = n - 2 := rfl

@[simp]
lemma tagWidth_cliqueBlock {G_seq : ℕ → SimpleGraph (ℕ → Bool)} {n : ℕ} (ℓ m n' : ℕ)
    (hn' : n < n') (p : (Fin ℓ → Bool) → Fin n') (hp : IsNearBijection p)
    (hclq : ∀ (j k : Fin n') (hj : j.val ≠ 0) (hk : k.val ≠ 0), j < k →
      ∀ d d' : ℕ → Bool,
        d ∈ prefixCylinder (nearBijectionInv hp hj) →
        d' ∈ prefixCylinder (nearBijectionInv hp hk) →
        approxRel G_seq ℓ m d d') :
    tagWidth (G_seq := G_seq) (n := n) (.cliqueBlock ℓ m n' hn' p hp hclq) =
      (m + 1) * (n' - 2) := rfl

/-- Period parameter $q(a) = \max(1, 2 w(a))$ associated with a coding tag $a$. -/
def tagPeriod {G_seq : ℕ → SimpleGraph (ℕ → Bool)} {n : ℕ} (a : CodeTag G_seq n) : ℕ :=
  max 1 (2 * tagWidth a)

lemma tagPeriod_def {G_seq : ℕ → SimpleGraph (ℕ → Bool)} {n : ℕ} (a : CodeTag G_seq n) :
    tagPeriod a = max 1 (2 * tagWidth a) := rfl

lemma tagPeriod_pos {G_seq : ℕ → SimpleGraph (ℕ → Bool)} {n : ℕ} (a : CodeTag G_seq n) :
    0 < tagPeriod a := by
  simp [tagPeriod]

/-- Complete coding scheme `(I, ϕ, r, w, q)` attached to an $F_\sigma$ graph exhaustion
`G_seq` and arity `n ≥ 2`. -/
structure CodingScheme (G_seq : ℕ → SimpleGraph (ℕ → Bool)) (n : ℕ) where
  /-- Lower arity bound `2 ≤ n`. -/
  hn : 2 ≤ n
  /-- Monotonicity of the closed-graph exhaustion `G_seq`. -/
  graph_mono : Monotone G_seq
  /-- Closedness of each adjacency set `(G_seq m).adjSet`. -/
  isClosed_adjSet : ∀ m : ℕ, IsClosed (G_seq m).adjSet
  /-- Bijection enumerating the coding tag alphabet. -/
  tagEquiv : ℕ ≃ CodeTag G_seq n
  /-- Strictly increasing sparse starting coordinates `i_k ∈ ℕ \ {0}`. -/
  blockStart : ℕ → ℕ
  /-- Positivity `0 < i_k` for every coding block. -/
  blockStart_pos : ∀ k : ℕ, 0 < blockStart k
  /-- Strict monotonicity of coding block starting positions. -/
  blockStart_strictMono : StrictMono blockStart
  /-- Sparse gap invariant `i_k * (i_k + r(i_k) * q(i_k)) < i_{k + 1}`. -/
  blockStart_succ_gt : ∀ k : ℕ,
    blockStart k * (blockStart k + (blockStart k) ^ 2 * tagPeriod (tagEquiv k)) <
      blockStart (k + 1)

namespace CodingScheme

variable {G_seq : ℕ → SimpleGraph (ℕ → Bool)} {n : ℕ} (cs : CodingScheme G_seq n)

/-- Number of repetitions $r(i_k) = i_k^2$ at coding block `k`. -/
def blockRep (k : ℕ) : ℕ := (cs.blockStart k) ^ 2

lemma blockRep_def (k : ℕ) : cs.blockRep k = (cs.blockStart k) ^ 2 := rfl

lemma blockRep_pos (k : ℕ) : 0 < cs.blockRep k := by
  rw [blockRep_def]
  exact pow_pos (cs.blockStart_pos k) 2

/-- Width $w(i_k)$ at coding block `k`. -/
def blockWidth (k : ℕ) : ℕ := tagWidth (cs.tagEquiv k)

lemma blockWidth_def (k : ℕ) : cs.blockWidth k = tagWidth (cs.tagEquiv k) := rfl

/-- Period $q(i_k) = \max(1, 2 w(i_k))$ at coding block `k`. -/
def blockPeriod (k : ℕ) : ℕ := tagPeriod (cs.tagEquiv k)

lemma blockPeriod_def (k : ℕ) : cs.blockPeriod k = tagPeriod (cs.tagEquiv k) := rfl

/-- Active interval $N_{i_k} = [i_k, i_k + w(i_k)]$. -/
def blockInterval (k : ℕ) : Set ℤ :=
  Set.Icc (cs.blockStart k : ℤ) ((cs.blockStart k + cs.blockWidth k : ℕ) : ℤ)

lemma mem_blockInterval_iff {k : ℕ} {z : ℤ} :
    z ∈ cs.blockInterval k ↔
      (cs.blockStart k : ℤ) ≤ z ∧ z ≤ ((cs.blockStart k + cs.blockWidth k : ℕ) : ℤ) :=
  Iff.rfl

/-- Shifted copy $N_{i_k, t} = N_{i_k} + t q(i_k)$. -/
def blockCopy (k t : ℕ) : Set ℤ :=
  Set.Icc ((cs.blockStart k + t * cs.blockPeriod k : ℕ) : ℤ)
    ((cs.blockStart k + t * cs.blockPeriod k + cs.blockWidth k : ℕ) : ℤ)

lemma mem_blockCopy_iff {k t : ℕ} {z : ℤ} :
    z ∈ cs.blockCopy k t ↔
      ((cs.blockStart k + t * cs.blockPeriod k : ℕ) : ℤ) ≤ z ∧
        z ≤ ((cs.blockStart k + t * cs.blockPeriod k + cs.blockWidth k : ℕ) : ℤ) :=
  Iff.rfl

/-- Union $N'_{i_k} = \bigcup_{t < r(i_k)} N_{i_k, t}$. -/
def blockUnion (k : ℕ) : Set ℤ :=
  ⋃ t < cs.blockRep k, cs.blockCopy k t

@[simp]
lemma mem_blockUnion_iff {k : ℕ} {z : ℤ} :
    z ∈ cs.blockUnion k ↔ ∃ t < cs.blockRep k, z ∈ cs.blockCopy k t := by
  simp [blockUnion]

lemma blockCopy_subset_blockUnion {k t : ℕ} (ht : t < cs.blockRep k) :
    cs.blockCopy k t ⊆ cs.blockUnion k := by
  intro _ hz
  rw [mem_blockUnion_iff]
  exact ⟨t, ht, hz⟩

lemma blockPeriod_pos (k : ℕ) : 0 < cs.blockPeriod k :=
  tagPeriod_pos _

lemma blockWidth_lt_blockPeriod (k : ℕ) : cs.blockWidth k < cs.blockPeriod k := by
  simp only [blockWidth, blockPeriod, tagPeriod]
  rcases Nat.eq_zero_or_pos (tagWidth (cs.tagEquiv k)) with h0 | hpos
  · simp [h0]
  · omega

lemma blockWidth_le_blockPeriod (k : ℕ) : cs.blockWidth k ≤ cs.blockPeriod k :=
  (cs.blockWidth_lt_blockPeriod k).le

lemma lt_blockStart (k : ℕ) : k < cs.blockStart k := by
  induction k with
  | zero => exact cs.blockStart_pos 0
  | succ k ih =>
    have hlt := cs.blockStart_strictMono (Nat.lt_succ_self k)
    rw [Nat.succ_eq_add_one] at hlt
    omega

lemma blockStart_add_mul_lt_blockStart_succ (k : ℕ) :
    cs.blockStart k + cs.blockRep k * cs.blockPeriod k < cs.blockStart (k + 1) := by
  have hi : 1 ≤ cs.blockStart k := cs.blockStart_pos k
  have hgt := cs.blockStart_succ_gt k
  have hle : cs.blockStart k + cs.blockRep k * cs.blockPeriod k ≤
      cs.blockStart k * (cs.blockStart k + cs.blockRep k * cs.blockPeriod k) :=
    Nat.le_mul_of_pos_left _ hi
  exact hle.trans_lt hgt

lemma blockUnion_subset_Ico (k : ℕ) :
    cs.blockUnion k ⊆
      Set.Ico (cs.blockStart k : ℤ)
        ((cs.blockStart k + cs.blockRep k * cs.blockPeriod k : ℕ) : ℤ) := by
  intro z hz
  rw [mem_blockUnion_iff] at hz
  obtain ⟨t, ht, hlo, hhi⟩ := hz
  have hw := cs.blockWidth_lt_blockPeriod k
  have hle1 : cs.blockStart k ≤ cs.blockStart k + t * cs.blockPeriod k := Nat.le_add_right _ _
  have hle2 : cs.blockStart k + t * cs.blockPeriod k + cs.blockWidth k <
      cs.blockStart k + cs.blockRep k * cs.blockPeriod k := by
    have ht1 : t + 1 ≤ cs.blockRep k := ht
    calc cs.blockStart k + t * cs.blockPeriod k + cs.blockWidth k
        < cs.blockStart k + t * cs.blockPeriod k + cs.blockPeriod k := by omega
      _ = cs.blockStart k + (t + 1) * cs.blockPeriod k := by ring
      _ ≤ cs.blockStart k + cs.blockRep k * cs.blockPeriod k :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ ht1) _
  exact ⟨(Nat.cast_le.mpr hle1).trans hlo, hhi.trans_lt (Nat.cast_lt.mpr hle2)⟩

lemma blockUnion_subset_Ico_succ (k : ℕ) :
    cs.blockUnion k ⊆ Set.Ico (cs.blockStart k : ℤ) (cs.blockStart (k + 1) : ℤ) :=
  (cs.blockUnion_subset_Ico k).trans
    (Set.Ico_subset_Ico_right (Nat.cast_le.mpr (cs.blockStart_add_mul_lt_blockStart_succ k).le))

lemma blockUnion_disjoint {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (cs.blockUnion j) (cs.blockUnion k) := by
  wlog hlt : j < k generalizing j k
  · exact (this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
  refine Set.disjoint_left.mpr fun z hzj hzk ↦ ?_
  have h1 := (cs.blockUnion_subset_Ico_succ j hzj).2
  have h2 := (cs.blockUnion_subset_Ico_succ k hzk).1
  have hmono : cs.blockStart (j + 1) ≤ cs.blockStart k := cs.blockStart_strictMono.monotone hlt
  have hle : (cs.blockStart (j + 1) : ℤ) ≤ z := (Nat.cast_le.mpr hmono).trans h2
  exact not_lt_of_ge hle h1

lemma blockCopy_disjoint {j t₁ t₂ : ℕ} (ht : t₁ ≠ t₂) :
    Disjoint (cs.blockCopy j t₁) (cs.blockCopy j t₂) := by
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact (this ht.symm (lt_of_le_of_ne (not_lt.mp hlt) ht.symm)).symm
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  rw [mem_blockCopy_iff] at hz₁ hz₂
  have hw := cs.blockWidth_lt_blockPeriod j
  have hgap : cs.blockStart j + t₁ * cs.blockPeriod j + cs.blockWidth j <
      cs.blockStart j + t₂ * cs.blockPeriod j := by
    have ht1 : t₁ + 1 ≤ t₂ := hlt
    calc cs.blockStart j + t₁ * cs.blockPeriod j + cs.blockWidth j
        < cs.blockStart j + t₁ * cs.blockPeriod j + cs.blockPeriod j := by omega
      _ = cs.blockStart j + (t₁ + 1) * cs.blockPeriod j := by ring
      _ ≤ cs.blockStart j + t₂ * cs.blockPeriod j :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ ht1) _
  exact not_lt_of_ge hz₂.1 (hz₁.2.trans_lt (Nat.cast_lt.mpr hgap))

/-- Local single-coordinate evaluation for block `j` of input `c` at nonnegative coordinate `p`.
-/
noncomputable def blockMatches (j : ℕ) (c : ℕ → Bool) (p : ℕ) : Bool := by
  classical
  exact match cs.tagEquiv j with
  | .proj m =>
      decide (∃ t < cs.blockRep j, p = cs.blockStart j + t * cs.blockPeriod j) && c m
  | .pairBlock ℓ q _ =>
      let label := (q (restrictPrefix c ℓ)).val
      decide (0 < label ∧ ∃ t < cs.blockRep j,
        p = cs.blockStart j + t * cs.blockPeriod j + (label - 1))
  | .cliqueBlock ℓ m _ _ q _ _ =>
      let label := (q (restrictPrefix c ℓ)).val
      decide (0 < label ∧ ∃ t < cs.blockRep j,
        p = cs.blockStart j + t * cs.blockPeriod j + (label - 1) * (m + 1))

lemma blockMatches_proj_iff {j m : ℕ} (htag : cs.tagEquiv j = .proj m) (c : ℕ → Bool) (p : ℕ) :
    cs.blockMatches j c p = true ↔
      (∃ t < cs.blockRep j, p = cs.blockStart j + t * cs.blockPeriod j) ∧ c m = true := by
  classical
  dsimp only [blockMatches]
  rw [htag]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

lemma blockMatches_pairBlock_iff {j ℓ : ℕ} {q : (Fin ℓ → Bool) → Fin n}
    {hq : IsNearBijection q} (htag : cs.tagEquiv j = .pairBlock ℓ q hq) (c : ℕ → Bool) (p : ℕ) :
    cs.blockMatches j c p = true ↔
      0 < (q (restrictPrefix c ℓ)).val ∧
        ∃ t < cs.blockRep j,
          p = cs.blockStart j + t * cs.blockPeriod j + ((q (restrictPrefix c ℓ)).val - 1) := by
  classical
  dsimp only [blockMatches]
  rw [htag]
  simp only [decide_eq_true_eq]

lemma blockMatches_cliqueBlock_iff {j ℓ m n' : ℕ} {hn' : n < n'} {q : (Fin ℓ → Bool) → Fin n'}
    {hq : IsNearBijection q}
    {hclq : ∀ (a b : Fin n') (ha : a.val ≠ 0) (hb : b.val ≠ 0), a < b →
      ∀ d d' : ℕ → Bool,
        d ∈ prefixCylinder (nearBijectionInv hq ha) →
        d' ∈ prefixCylinder (nearBijectionInv hq hb) →
        approxRel G_seq ℓ m d d'}
    (htag : cs.tagEquiv j = .cliqueBlock ℓ m n' hn' q hq hclq) (c : ℕ → Bool) (p : ℕ) :
    cs.blockMatches j c p = true ↔
      0 < (q (restrictPrefix c ℓ)).val ∧
        ∃ t < cs.blockRep j,
          p = cs.blockStart j + t * cs.blockPeriod j +
            ((q (restrictPrefix c ℓ)).val - 1) * (m + 1) := by
  classical
  dsimp only [blockMatches]
  rw [htag]
  simp only [decide_eq_true_eq]

lemma blockMatches_ge_blockStart {j : ℕ} {c : ℕ → Bool} {p : ℕ}
    (h : cs.blockMatches j c p = true) :
    cs.blockStart j ≤ p := by
  classical
  dsimp only [blockMatches] at h
  cases htag : cs.tagEquiv j <;> rw [htag] at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨t, _, rfl⟩, -⟩ := h
    omega
  · simp only [decide_eq_true_eq] at h
    obtain ⟨_, t, _, rfl⟩ := h
    omega
  · simp only [decide_eq_true_eq] at h
    obtain ⟨_, t, _, rfl⟩ := h
    omega

lemma blockMatches_mem_blockUnion {j : ℕ} {c : ℕ → Bool} {p : ℕ}
    (h : cs.blockMatches j c p = true) :
    (p : ℤ) ∈ cs.blockUnion j := by
  classical
  dsimp only [blockMatches, blockUnion, blockCopy] at *
  cases htag : cs.tagEquiv j <;> rw [htag] at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨t, ht, rfl⟩, -⟩ := h
    refine Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, ?_⟩⟩
    have hw : cs.blockWidth j = 0 := by
      simp [blockWidth, htag, tagWidth]
    simp [hw]
  · rename_i ℓ q hq
    simp only [decide_eq_true_eq] at h
    obtain ⟨hl_pos, t, ht, rfl⟩ := h
    refine Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, ?_⟩⟩
    have hw : cs.blockWidth j = n - 2 := by
      simp [blockWidth, htag, tagWidth]
    have hlt_n : (q (restrictPrefix c ℓ)).val < n := (q (restrictPrefix c ℓ)).isLt
    have h2 : 2 ≤ n := cs.hn
    simp only [Set.mem_Icc, hw]
    omega
  · rename_i ℓ m n' hn' q hq hclq
    simp only [decide_eq_true_eq] at h
    obtain ⟨hl_pos, t, ht, rfl⟩ := h
    refine Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, ?_⟩⟩
    have hw : cs.blockWidth j = (m + 1) * (n' - 2) := by
      simp [blockWidth, htag, tagWidth]
    have hlt_n' : (q (restrictPrefix c ℓ)).val < n' := (q (restrictPrefix c ℓ)).isLt
    have h2 : 2 ≤ n' := by omega
    have hmul : ((q (restrictPrefix c ℓ)).val - 1) * (m + 1) ≤ (m + 1) * (n' - 2) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left (m + 1) (by omega)
    simp only [Set.mem_Icc, hw]
    omega

lemma blockMatches_eq_false_of_not_mem_blockUnion {j : ℕ} {c : ℕ → Bool} {p : ℕ}
    (hp : (p : ℤ) ∉ cs.blockUnion j) : cs.blockMatches j c p = false :=
  Bool.eq_false_iff.mpr fun h ↦ hp (cs.blockMatches_mem_blockUnion h)

/-- Bounded prefix disjunction helper on `Finset.range N`. -/
noncomputable def anyBelow (P : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => anyBelow P k || P k

lemma anyBelow_eq_true_iff (P : ℕ → Bool) :
    ∀ N : ℕ, anyBelow P N = true ↔ ∃ j < N, P j = true
  | 0 => by simp [anyBelow]
  | k + 1 => by
    simp only [anyBelow, Bool.or_eq_true, anyBelow_eq_true_iff P k]
    constructor
    · rintro (⟨j, hj, hPj⟩ | hPk)
      · exact ⟨j, by omega, hPj⟩
      · exact ⟨k, Nat.lt_succ_self k, hPk⟩
    · rintro ⟨j, hj, hPj⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact Or.inl ⟨j, hlt, hPj⟩
      · exact Or.inr hPj

/-- The coding map $\pi \colon 2^{\mathbb{N}} \to 2^{\mathbb{Z}}$ associated with a coding
scheme. -/
noncomputable def pi (c : ℕ → Bool) (i' : ℤ) : Bool :=
  if i' = 0 then true
  else if i' < 0 then false
  else anyBelow (fun j ↦ cs.blockMatches j c i'.toNat) i'.toNat

@[simp]
lemma pi_zero (c : ℕ → Bool) : cs.pi c 0 = true := by
  simp [pi]

lemma pi_of_neg (c : ℕ → Bool) {i' : ℤ} (h : i' < 0) : cs.pi c i' = false := by
  have h0 : i' ≠ 0 := h.ne
  simp [pi, h0, h]

lemma pi_eq_true_iff (c : ℕ → Bool) (i' : ℤ) :
    cs.pi c i' = true ↔
      i' = 0 ∨ (0 < i' ∧ ∃ j : ℕ, cs.blockMatches j c i'.toNat = true) := by
  dsimp only [pi]
  by_cases h0 : i' = 0
  · simp [h0]
  · by_cases hneg : i' < 0
    · rw [ite_eq_right h0, ite_eq_left hneg]
      refine ⟨fun h ↦ Bool.noConfusion h, ?_⟩
      rintro (rfl | ⟨hpos, -⟩)
      · exact False.elim (h0 rfl)
      · exact False.elim (not_lt_of_ge hneg.le hpos)
    · have hpos : 0 < i' := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm h0)
      rw [ite_eq_right h0, ite_eq_right hneg, anyBelow_eq_true_iff]
      simp only [h0, false_or, hpos, true_and]
      constructor
      · rintro ⟨j, _, hj⟩
        exact ⟨j, hj⟩
      · rintro ⟨j, hj⟩
        exact ⟨j, (cs.lt_blockStart j).trans_le (cs.blockMatches_ge_blockStart hj), hj⟩

lemma pi_eq_true_of_blockMatches {c : ℕ → Bool} {j p : ℕ}
    (h : cs.blockMatches j c p = true) : cs.pi c p = true := by
  have hpos : (0 : ℤ) < p := by
    have h1 := cs.blockStart_pos j
    have h2 := cs.blockMatches_ge_blockStart h
    omega
  refine (cs.pi_eq_true_iff c p).mpr (Or.inr ⟨hpos, j, ?_⟩)
  simpa using h

lemma pi_eq_true_iff_of_mem_blockUnion {c : ℕ → Bool} {j : ℕ} {i' : ℤ}
    (hi' : i' ∈ cs.blockUnion j) :
    cs.pi c i' = true ↔ cs.blockMatches j c i'.toNat = true := by
  have hpos : 0 < i' := by
    have hge := (cs.blockUnion_subset_Ico j hi').1
    have hj := cs.blockStart_pos j
    omega
  rw [cs.pi_eq_true_iff]
  constructor
  · rintro (rfl | ⟨_, j', hj'⟩)
    · exact False.elim (lt_irrefl 0 hpos)
    · have hj'_mem : i' ∈ cs.blockUnion j' := by
        have hcoe : (i'.toNat : ℤ) = i' := Int.toNat_of_nonneg hpos.le
        simpa [hcoe] using cs.blockMatches_mem_blockUnion hj'
      by_cases heq : j' = j
      · rwa [← heq]
      · exact False.elim (Set.disjoint_left.mp (cs.blockUnion_disjoint heq) hj'_mem hi')
  · exact fun h ↦ Or.inr ⟨hpos, j, h⟩

lemma pi_eq_false_of_not_mem_union {c : ℕ → Bool} {i' : ℤ} (h0 : i' ≠ 0)
    (hnot : ∀ j : ℕ, i' ∉ cs.blockUnion j) : cs.pi c i' = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [cs.pi_eq_true_iff] at h
  rcases h with rfl | ⟨hpos, j, hj⟩
  · exact h0 rfl
  · have hcoe : (i'.toNat : ℤ) = i' := Int.toNat_of_nonneg hpos.le
    exact hnot j (hcoe ▸ cs.blockMatches_mem_blockUnion hj)

/-- Continuity of the coding map `cs.pi : (ℕ → Bool) → (ℤ → Bool)`. -/
theorem continuous_pi : Continuous cs.pi := by
  classical
  refine _root_.continuous_pi fun i' ↦ ?_
  by_cases h0 : i' = 0
  · have heq : (fun c : ℕ → Bool ↦ cs.pi c i') = fun _ ↦ true := by
      ext c
      simp [pi, h0]
    rw [heq]
    exact continuous_const
  · by_cases hneg : i' < 0
    · have heq : (fun c : ℕ → Bool ↦ cs.pi c i') = fun _ ↦ false := by
        ext c
        simp [pi, h0, hneg]
      rw [heq]
      exact continuous_const
    · have hcont_j : ∀ j : ℕ, Continuous (fun c : ℕ → Bool ↦
          cs.blockMatches j c i'.toNat) := by
        intro j
        dsimp only [blockMatches]
        cases cs.tagEquiv j <;> dsimp only
        · exact (continuous_of_discreteTopology (f := fun p : Bool × Bool ↦ p.1 && p.2)).comp
            (continuous_const.prodMk (continuous_apply _))
        · rename_i ℓ q _
          let f : (Fin ℓ → Bool) → Bool := fun w ↦
            decide (0 < (q w).val ∧ ∃ t < cs.blockRep j,
              i'.toNat = cs.blockStart j + t * cs.blockPeriod j + ((q w).val - 1))
          exact (continuous_of_discreteTopology (f := f)).comp (continuous_restrictPrefix ℓ)
        · rename_i ℓ m n' _ q _ _
          let f : (Fin ℓ → Bool) → Bool := fun w ↦
            decide (0 < (q w).val ∧ ∃ t < cs.blockRep j,
              i'.toNat = cs.blockStart j + t * cs.blockPeriod j + ((q w).val - 1) * (m + 1))
          exact (continuous_of_discreteTopology (f := f)).comp (continuous_restrictPrefix ℓ)
      have heq : (fun c : ℕ → Bool ↦ cs.pi c i') =
          fun c ↦ anyBelow (fun j ↦ cs.blockMatches j c i'.toNat) i'.toNat := by
        ext c
        simp [pi, h0, hneg]
      rw [heq]
      have hfold : ∀ N : ℕ, Continuous (fun c : ℕ → Bool ↦
          anyBelow (fun j ↦ cs.blockMatches j c i'.toNat) N) := by
        intro N
        induction N with
        | zero => exact continuous_const
        | succ k ih =>
          exact (continuous_of_discreteTopology (f := fun p : Bool × Bool ↦ p.1 || p.2)).comp
            (ih.prodMk (hcont_j k))
      exact hfold i'.toNat

end CodingScheme

private def canonicalBlockStart {G_seq : ℕ → SimpleGraph (ℕ → Bool)} {n : ℕ}
    (e : ℕ ≃ CodeTag G_seq n) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
      let i := canonicalBlockStart e k
      i * (i + i ^ 2 * tagPeriod (e k)) + 1

private lemma canonicalBlockStart_pos {G_seq : ℕ → SimpleGraph (ℕ → Bool)} {n : ℕ}
    (e : ℕ ≃ CodeTag G_seq n) (k : ℕ) :
    0 < canonicalBlockStart e k := by
  cases k with
  | zero => simp [canonicalBlockStart]
  | succ k => simp [canonicalBlockStart]

private lemma canonicalBlockStart_succ_gt {G_seq : ℕ → SimpleGraph (ℕ → Bool)} {n : ℕ}
    (e : ℕ ≃ CodeTag G_seq n) (k : ℕ) :
    canonicalBlockStart e k *
        (canonicalBlockStart e k + (canonicalBlockStart e k) ^ 2 * tagPeriod (e k)) <
      canonicalBlockStart e (k + 1) := by
  simp [canonicalBlockStart]

private lemma canonicalBlockStart_strictMono {G_seq : ℕ → SimpleGraph (ℕ → Bool)} {n : ℕ}
    (e : ℕ ≃ CodeTag G_seq n) :
    StrictMono (canonicalBlockStart e) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hi : 1 ≤ canonicalBlockStart e k := canonicalBlockStart_pos e k
  have hper : 1 ≤ tagPeriod (e k) := tagPeriod_pos _
  have hsq : 1 ≤ (canonicalBlockStart e k) ^ 2 * tagPeriod (e k) :=
    Nat.mul_pos (pow_pos hi 2) hper
  have hlt1 : canonicalBlockStart e k <
      canonicalBlockStart e k *
        (canonicalBlockStart e k + (canonicalBlockStart e k) ^ 2 * tagPeriod (e k)) :=
    calc canonicalBlockStart e k < 1 * (canonicalBlockStart e k + 1) := by omega
      _ ≤ canonicalBlockStart e k *
            (canonicalBlockStart e k + (canonicalBlockStart e k) ^ 2 * tagPeriod (e k)) :=
          Nat.mul_le_mul hi (by omega)
  exact hlt1.trans (canonicalBlockStart_succ_gt e k)

/-- Explicit instantiation of `CodingScheme` for any monotone closed exhaustion `G_seq` and
`n ≥ 2`. -/
@[no_expose] noncomputable def mkCodingScheme {G_seq : ℕ → SimpleGraph (ℕ → Bool)} {n : ℕ}
    (hn : 2 ≤ n) (hmono : Monotone G_seq) (hclosed : ∀ m : ℕ, IsClosed (G_seq m).adjSet) :
    CodingScheme G_seq n :=
  let _ : Countable (CodeTag G_seq n) := codeTag_countable G_seq n
  let _ : Infinite (CodeTag G_seq n) := codeTag_infinite G_seq n
  let e : ℕ ≃ CodeTag G_seq n := Classical.choice nonempty_equiv_of_countable
  { hn := hn
    graph_mono := hmono
    isClosed_adjSet := hclosed
    tagEquiv := e
    blockStart := canonicalBlockStart e
    blockStart_pos := canonicalBlockStart_pos e
    blockStart_strictMono := canonicalBlockStart_strictMono e
    blockStart_succ_gt := canonicalBlockStart_succ_gt e }

/-- Continuity of the coding map `(mkCodingScheme hn hmono hclosed).pi : (ℕ → Bool) → (ℤ → Bool)`.
-/
theorem continuous_mkCodingScheme_pi {G_seq : ℕ → SimpleGraph (ℕ → Bool)} {n : ℕ} (hn : 2 ≤ n)
    (hmono : Monotone G_seq) (hclosed : ∀ m : ℕ, IsClosed (G_seq m).adjSet) :
    Continuous (mkCodingScheme hn hmono hclosed).pi :=
  (mkCodingScheme hn hmono hclosed).continuous_pi

end CodingSchemeDef

end Papers.arxiv_2609_00514
