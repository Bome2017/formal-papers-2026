module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Chen, Eric Vigoda, Xiongxin Yang,
   "Faster FPRAS for the Permanent via Restricted Poincaré Inequalities and Coupled Flows",
   arXiv:2608.26599 (v1), https://arxiv.org/abs/2608.26599. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26599.RestrictedPoincare
public import Papers.arxiv_2608_26599.CanonicalRoutes

import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The JSV Metropolis Chain, Hole-Pattern Partition, and Weight-Perturbation Comparison

Formalization of the Jerrum–Sinclair–Vigoda (JSV) lazy Metropolis chain $\mathrm{MC}(\lambda, w)$
on `MatchingSpace n`, the hole-pattern partition $\mathcal{S}_{\mathrm{holes}}$, rough/accurate
and scaled hole weights, laziness, detailed balance, spectral nonnegativity, irreducibility,
primitivity, and $c^4$ relaxation-time perturbation bounds from Sections 2 and 4.1–4.2 of
Xiaoyu Chen, Eric Vigoda, and Xiongxin Yang (`arXiv:2608.26599v1`), under standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2608.26599v1`)

* Section 2 (`sec:overview`): `jsvUnnormWeight`, `jsvPartFn`, `jsvStationary`,
  `ideal_weights_uniform`, `idealHoleWeight_eq_stationary_ratio`, `IsRoughHoleWeight`,
  `IsAccurateHoleWeight`.
* Section 4.1 (`sec:metropolis-chain`): `jsvMatrix`, `half_le_jsvMatrix_diag`,
  `isStochasticMatrix_jsvMatrix`, `isReversibleMeasure_jsvMatrix`, `spectrum_nonneg_jsvMatrix`,
  `isIrreducible_jsvMatrix`, `isPrimitive_jsvMatrix`.
* Section 4.2 (`lem:restricted-poincare` comparison & `thm:hole-weight-boosting` block masses):
  `holePartition`, `condDist_holePartition_indep`, `blockAvg_holePartition_indep`,
  `scaledHoleWeight`, `holeRelaxationTime`, `fullRelaxationTime`,
  `holeRelaxationTime_le_of_weight_ratio`, `fullRelaxationTime_le_of_weight_ratio`.

## Formalization Notes

None.
-/

public section
noncomputable section
open Finset Matrix ProbabilityTheory
open scoped BigOperators symmDiff

namespace Papers.arxiv_2608_26599
variable {n : ℕ}

/-! ### 1. Unnormalized Weights, Normalizing Constant, and Stationary Distribution -/

section StationaryDefs
variable (lam w : Matrix (Fin n) (Fin n) ℝ)
/-- Unnormalized weight $\mathrm{wt}_{\lambda,w}(s)$ on `MatchingSpace n`. -/
def jsvUnnormWeight : MatchingSpace n → ℝ
  | Sum.inl M => matchingWeight lam M.1
  | Sum.inr ⟨p, M⟩ => w p.1 p.2 * matchingWeight lam M.1
theorem jsvUnnormWeight_def (s : MatchingSpace n) : jsvUnnormWeight lam w s = match s with
  | Sum.inl M => matchingWeight lam M.1 | Sum.inr ⟨p, M⟩ => w p.1 p.2 * matchingWeight lam M.1 := by
  rfl
@[simp] theorem jsvUnnormWeight_perfect (M : PerfectMatching n) :
    jsvUnnormWeight lam w (MatchingSpace.perfect M) = matchingWeight lam M.1 := by
  rw [MatchingSpace.perfect_def, jsvUnnormWeight_def]
@[simp] theorem jsvUnnormWeight_nearPerfect {u z : Fin n} (M : NearPerfectMatching n u z) :
    jsvUnnormWeight lam w (MatchingSpace.nearPerfect M) = w u z * matchingWeight lam M.1 := by
  rw [MatchingSpace.nearPerfect_def, jsvUnnormWeight_def]
/-- Normalizing constant $Z = \sum_{s \in \Omega} \mathrm{wt}_{\lambda,w}(s)$ of the JSV law. -/
def jsvPartFn : ℝ := ∑ s : MatchingSpace n, jsvUnnormWeight lam w s
theorem jsvPartFn_def : jsvPartFn lam w = ∑ s : MatchingSpace n, jsvUnnormWeight lam w s := by rfl
theorem jsvPartFn_eq : jsvPartFn lam w =
    perfectPartFn lam + ∑ u : Fin n, ∑ z : Fin n, w u z * nearPerfectPartFn lam u z := by
  rw [jsvPartFn_def, MatchingSpace.sum_univ]
  simp only [jsvUnnormWeight_perfect, jsvUnnormWeight_nearPerfect, ← mul_sum,
    perfectPartFn_def, nearPerfectPartFn_def]
/-- Stationary distribution $\pi_{\lambda,w}(s) = \mathrm{wt}_{\lambda,w}(s) / Z$. -/
def jsvStationary (s : MatchingSpace n) : ℝ := jsvUnnormWeight lam w s / jsvPartFn lam w
theorem jsvStationary_def :
    jsvStationary lam w = fun s ↦ jsvUnnormWeight lam w s / jsvPartFn lam w := by rfl
@[simp] theorem jsvStationary_apply (s : MatchingSpace n) :
    jsvStationary lam w s = jsvUnnormWeight lam w s / jsvPartFn lam w := by rfl
end StationaryDefs

section StationaryPos
variable {lam w : Matrix (Fin n) (Fin n) ℝ}
theorem jsvUnnormWeight_nonneg (hlam : ∀ i j, 0 ≤ lam i j) (hw : ∀ u z, 0 ≤ w u z)
    (s : MatchingSpace n) : 0 ≤ jsvUnnormWeight lam w s := by
  rcases MatchingSpace.cases s with ⟨M, rfl⟩ | ⟨u, z, M, rfl⟩
  · simpa using matchingWeight_nonneg hlam M.1
  · simpa using mul_nonneg (hw u z) (matchingWeight_nonneg hlam M.1)
theorem jsvPartFn_ideal (hlam : ∀ i j, 0 < lam i j) :
    jsvPartFn lam (idealHoleWeight lam) = ((n : ℝ) ^ 2 + 1) * perfectPartFn lam := by
  let wStar : Matrix (Fin n) (Fin n) ℝ := idealHoleWeight lam; change jsvPartFn lam wStar = _
  rw [jsvPartFn_eq, show (∑ u : Fin n, ∑ z : Fin n, wStar u z * nearPerfectPartFn lam u z) =
    ∑ _u : Fin n, ∑ _z : Fin n, perfectPartFn lam from sum_congr rfl fun u _ ↦
      sum_congr rfl fun z _ ↦ idealHoleWeight_mul_nearPerfectPartFn hlam u z]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
variable (hlam : ∀ i j, 0 < lam i j) (hw : ∀ u z, 0 < w u z)
include hlam hw
theorem jsvUnnormWeight_pos (s : MatchingSpace n) : 0 < jsvUnnormWeight lam w s := by
  rcases MatchingSpace.cases s with ⟨M, rfl⟩ | ⟨u, z, M, rfl⟩
  · simpa using matchingWeight_pos hlam M.1
  · simpa using mul_pos (hw u z) (matchingWeight_pos hlam M.1)
theorem jsvPartFn_pos : 0 < jsvPartFn lam w := by
  rw [jsvPartFn_eq]; exact add_pos_of_pos_of_nonneg (perfectPartFn_pos hlam) (sum_nonneg fun u _ ↦
    sum_nonneg fun z _ ↦ mul_nonneg (hw u z).le
      (nearPerfectPartFn_nonneg (fun i j ↦ (hlam i j).le) u z))
theorem jsvStationary_pos (s : MatchingSpace n) : 0 < jsvStationary lam w s :=
  div_pos (jsvUnnormWeight_pos hlam hw s) (jsvPartFn_pos hlam hw)
theorem isProbDist_jsvStationary : IsProbDist (jsvStationary lam w) :=
  ⟨fun s ↦ (jsvStationary_pos hlam hw s).le, by
    simp only [jsvStationary_apply, ← sum_div, ← jsvPartFn_def]
    exact div_self (jsvPartFn_pos hlam hw).ne'⟩
end StationaryPos

/-! ### 2. Hole-Pattern Partition and Block Probabilities -/

/-- The perfect-matching block $\mathcal{P} \subseteq \Omega$. -/
def perfectBlock (n : ℕ) : Finset (MatchingSpace n) := Finset.univ.image MatchingSpace.perfect
theorem perfectBlock_def (n : ℕ) : perfectBlock n = Finset.univ.image MatchingSpace.perfect := by
  rfl
/-- The near-perfect block $\mathcal{N}(u, z) \subseteq \Omega$ with holes $(u, z)$. -/
def nearPerfectBlock (u z : Fin n) : Finset (MatchingSpace n) :=
  Finset.univ.image (MatchingSpace.nearPerfect (u := u) (z := z))
theorem nearPerfectBlock_def (u z : Fin n) :
    nearPerfectBlock u z = Finset.univ.image (MatchingSpace.nearPerfect (u := u) (z := z)) := by
  rfl
@[simp] theorem mem_perfectBlock_iff {s : MatchingSpace n} :
    s ∈ perfectBlock n ↔ ∃ M : PerfectMatching n, s = MatchingSpace.perfect M := by
  simp only [perfectBlock_def, mem_image, mem_univ, true_and, eq_comm]
@[simp] theorem mem_nearPerfectBlock_iff {u z : Fin n} {s : MatchingSpace n} :
    s ∈ nearPerfectBlock u z ↔
      ∃ M : NearPerfectMatching n u z, s = MatchingSpace.nearPerfect M := by
  simp only [nearPerfectBlock_def, mem_image, mem_univ, true_and, eq_comm]
theorem perfectBlock_nonempty (n : ℕ) : (perfectBlock n).Nonempty :=
  ⟨MatchingSpace.perfect ((perfectMatchingEquivPerm n).symm 1), by simp⟩
theorem nearPerfectBlock_nonempty (u z : Fin n) : (nearPerfectBlock u z).Nonempty :=
  have ⟨M⟩ : Nonempty (NearPerfectMatching n u z) :=
    Fintype.card_pos_iff.mp (by simp [Nat.factorial_pos])
  ⟨MatchingSpace.nearPerfect M, by simp⟩
theorem disjoint_perfectBlock_nearPerfectBlock (u z : Fin n) :
    Disjoint (perfectBlock n) (nearPerfectBlock u z) := by
  rw [Finset.disjoint_left]; rintro _ hsP hsN
  obtain ⟨M₁, rfl⟩ := mem_perfectBlock_iff.mp hsP; obtain ⟨M₂, h⟩ := mem_nearPerfectBlock_iff.mp hsN
  exact MatchingSpace.perfect_ne_nearPerfect M₁ M₂ h
theorem disjoint_nearPerfectBlock {u₁ z₁ u₂ z₂ : Fin n} (hne : (u₁, z₁) ≠ (u₂, z₂)) :
    Disjoint (nearPerfectBlock u₁ z₁) (nearPerfectBlock u₂ z₂) := by
  rw [Finset.disjoint_left]; rintro _ hs₁ hs₂
  obtain ⟨_, rfl⟩ := mem_nearPerfectBlock_iff.mp hs₁
  obtain ⟨_, h⟩ := mem_nearPerfectBlock_iff.mp hs₂
  obtain ⟨rfl, rfl⟩ := MatchingSpace.nearPerfect_eq_holes h; exact hne rfl
@[simp] theorem nearPerfectBlock_inj {u₁ z₁ u₂ z₂ : Fin n} :
    nearPerfectBlock u₁ z₁ = nearPerfectBlock u₂ z₂ ↔ u₁ = u₂ ∧ z₁ = z₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hz⟩ ↦ by subst hu; subst hz; rfl⟩; by_contra hne
  have hd := disjoint_nearPerfectBlock (fun hp : (u₁, z₁) = (u₂, z₂) ↦ hne (Prod.mk.inj hp))
  rw [h, disjoint_self, Finset.bot_eq_empty] at hd
  exact (nearPerfectBlock_nonempty u₂ z₂).ne_empty hd
theorem perfectBlock_ne_nearPerfectBlock (u z : Fin n) : perfectBlock n ≠ nearPerfectBlock u z :=
  fun h ↦ (nearPerfectBlock_nonempty u z).ne_empty <| by
    have hd := disjoint_perfectBlock_nearPerfectBlock u z
    rwa [h, disjoint_self, Finset.bot_eq_empty] at hd
theorem union_perfectBlock_biUnion_nearPerfectBlock (n : ℕ) : perfectBlock n ∪
    (Finset.univ : Finset (Fin n × Fin n)).biUnion (fun p ↦ nearPerfectBlock p.1 p.2) = univ := by
  ext s; simp only [mem_union, mem_biUnion, mem_univ, true_and, iff_true]
  rcases MatchingSpace.cases s with ⟨M, rfl⟩ | ⟨u, z, M, rfl⟩
  · exact Or.inl (by simp)
  · exact Or.inr ⟨(u, z), by simp⟩
/-- The hole-pattern partition $\mathcal{S}_{\mathrm{holes}}$ of `MatchingSpace n`. -/
def holePartition (n : ℕ) : Finpartition (Finset.univ : Finset (MatchingSpace n)) where
  parts := insert (perfectBlock n)
    ((Finset.univ : Finset (Fin n × Fin n)).image fun p ↦ nearPerfectBlock p.1 p.2)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro B₁ hB₁ B₂ hB₂ hne
    simp only [mem_coe, mem_insert, mem_image, mem_univ, true_and] at hB₁ hB₂
    rcases hB₁ with rfl | ⟨⟨u₁, z₁⟩, rfl⟩ <;> rcases hB₂ with rfl | ⟨⟨u₂, z₂⟩, rfl⟩
    · exact absurd rfl hne
    · exact disjoint_perfectBlock_nearPerfectBlock u₂ z₂
    · exact (disjoint_perfectBlock_nearPerfectBlock u₁ z₁).symm
    · exact disjoint_nearPerfectBlock fun hp ↦ hne (by rw [(Prod.mk.inj hp).1, (Prod.mk.inj hp).2])
  sup_parts := by
    ext s; simp only [Finset.mem_sup, id_eq, mem_insert, mem_image, mem_univ, true_and, iff_true]
    rcases MatchingSpace.cases s with ⟨M, rfl⟩ | ⟨u, z, M, rfl⟩
    · exact ⟨perfectBlock n, Or.inl rfl, by simp⟩
    · exact ⟨nearPerfectBlock u z, Or.inr ⟨(u, z), rfl⟩, by simp⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, mem_insert, mem_image, mem_univ, true_and, not_or, not_exists]
    exact ⟨(perfectBlock_nonempty n).ne_empty.symm,
      fun p ↦ (nearPerfectBlock_nonempty p.1 p.2).ne_empty⟩
theorem holePartition_parts (n : ℕ) : (holePartition n).parts = insert (perfectBlock n)
    ((Finset.univ : Finset (Fin n × Fin n)).image fun p ↦ nearPerfectBlock p.1 p.2) := by rfl
theorem mem_holePartition_parts_iff {B : Finset (MatchingSpace n)} :
    B ∈ (holePartition n).parts ↔
      B = perfectBlock n ∨ ∃ u z : Fin n, B = nearPerfectBlock u z := by
  rw [holePartition_parts, mem_insert, mem_image]
  exact or_congr Iff.rfl ⟨fun ⟨⟨u, z⟩, _, h⟩ ↦ ⟨u, z, h.symm⟩,
    fun ⟨u, z, h⟩ ↦ ⟨(u, z), mem_univ _, h.symm⟩⟩
private theorem perfectBlock_notMem_image (n : ℕ) : perfectBlock n ∉
    (Finset.univ : Finset (Fin n × Fin n)).image fun p ↦ nearPerfectBlock p.1 p.2 := by
  rw [mem_image]; rintro ⟨⟨u, z⟩, _, h⟩; exact perfectBlock_ne_nearPerfectBlock u z h.symm
theorem erase_perfectBlock_holePartition (n : ℕ) :
    (holePartition n).parts.erase (perfectBlock n) =
      (Finset.univ : Finset (Fin n × Fin n)).image fun p ↦ nearPerfectBlock p.1 p.2 := by
  rw [holePartition_parts, erase_insert (perfectBlock_notMem_image n)]
@[simp] theorem card_holePartition_parts (n : ℕ) : (holePartition n).parts.card = n ^ 2 + 1 := by
  rw [holePartition_parts, card_insert_of_notMem (perfectBlock_notMem_image n),
    card_image_of_injective _ fun ⟨u₁, z₁⟩ ⟨u₂, z₂⟩ h ↦
      Prod.ext (nearPerfectBlock_inj.mp h).1 (nearPerfectBlock_inj.mp h).2,
    card_univ, Fintype.card_prod, Fintype.card_fin, sq]

section BlockMass
variable (lam w : Matrix (Fin n) (Fin n) ℝ)
theorem blockMass_perfectBlock :
    blockMass (jsvStationary lam w) (perfectBlock n) = perfectPartFn lam / jsvPartFn lam w := by
  rw [blockMass_def, perfectBlock_def, sum_image MatchingSpace.perfect_injective.injOn]
  simp only [jsvStationary_apply, jsvUnnormWeight_perfect, ← sum_div, ← perfectPartFn_def]
theorem blockMass_nearPerfectBlock (u z : Fin n) :
    blockMass (jsvStationary lam w) (nearPerfectBlock u z) =
      w u z * nearPerfectPartFn lam u z / jsvPartFn lam w := by
  rw [blockMass_def, nearPerfectBlock_def,
    sum_image (MatchingSpace.nearPerfect_injective u z).injOn]
  simp only [jsvStationary_apply, jsvUnnormWeight_nearPerfect, ← sum_div, ← mul_sum,
    ← nearPerfectPartFn_def]
end BlockMass

section BlockPos
variable {lam w : Matrix (Fin n) (Fin n) ℝ} (hlam : ∀ i j, 0 < lam i j)
include hlam
theorem ideal_weights_uniform {B : Finset (MatchingSpace n)} (hB : B ∈ (holePartition n).parts) :
    blockMass (jsvStationary lam (idealHoleWeight lam)) B = 1 / ((n : ℝ) ^ 2 + 1) := by
  let wStar : Matrix (Fin n) (Fin n) ℝ := idealHoleWeight lam
  have hZ := (perfectPartFn_pos hlam).ne'; have hn : (n : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have hpart : jsvPartFn lam wStar = ((n : ℝ) ^ 2 + 1) * perfectPartFn lam := jsvPartFn_ideal hlam
  change blockMass (jsvStationary lam wStar) B = _
  rcases mem_holePartition_parts_iff.mp hB with rfl | ⟨u, z, rfl⟩
  · rw [blockMass_perfectBlock, hpart]; field_simp [hZ, hn]
  · rw [blockMass_nearPerfectBlock, hpart, show wStar u z * nearPerfectPartFn lam u z =
      perfectPartFn lam from idealHoleWeight_mul_nearPerfectPartFn hlam u z]; field_simp [hZ, hn]
theorem idealHoleWeight_eq_stationary_ratio (hw : ∀ u z, 0 < w u z) (u z : Fin n) :
    idealHoleWeight lam u z = w u z * (blockMass (jsvStationary lam w) (perfectBlock n) /
      blockMass (jsvStationary lam w) (nearPerfectBlock u z)) := by
  rw [blockMass_perfectBlock, blockMass_nearPerfectBlock, idealHoleWeight_def]
  field_simp [(jsvPartFn_pos hlam hw).ne', (hw u z).ne', (nearPerfectPartFn_pos hlam u z).ne']
theorem condDist_perfectBlock_perfect (hw : ∀ u z, 0 < w u z) (M : PerfectMatching n) :
    condDist (jsvStationary lam w) (perfectBlock n) (MatchingSpace.perfect M) =
      matchingWeight lam M.1 / perfectPartFn lam := by
  rw [condDist_of_mem (by simp), jsvStationary_apply, jsvUnnormWeight_perfect,
    blockMass_perfectBlock, div_div_div_cancel_right₀ (jsvPartFn_pos hlam hw).ne']
theorem condDist_nearPerfectBlock_nearPerfect (hw : ∀ u z, 0 < w u z) {u z : Fin n}
    (M : NearPerfectMatching n u z) :
    condDist (jsvStationary lam w) (nearPerfectBlock u z) (MatchingSpace.nearPerfect M) =
      matchingWeight lam M.1 / nearPerfectPartFn lam u z := by
  rw [condDist_of_mem (by simp), jsvStationary_apply, jsvUnnormWeight_nearPerfect,
    blockMass_nearPerfectBlock, div_div_div_cancel_right₀ (jsvPartFn_pos hlam hw).ne',
    mul_div_mul_left _ _ (hw u z).ne']
theorem condDist_holePartition_indep {w₁ w₂ : Matrix (Fin n) (Fin n) ℝ}
    (hw₁ : ∀ u z, 0 < w₁ u z) (hw₂ : ∀ u z, 0 < w₂ u z)
    {B : Finset (MatchingSpace n)} (hB : B ∈ (holePartition n).parts) :
    condDist (jsvStationary lam w₁) B = condDist (jsvStationary lam w₂) B := by
  ext s; by_cases hs : s ∈ B
  · rcases mem_holePartition_parts_iff.mp hB with rfl | ⟨u, z, rfl⟩
    · obtain ⟨M, rfl⟩ := mem_perfectBlock_iff.mp hs
      rw [condDist_perfectBlock_perfect hlam hw₁, condDist_perfectBlock_perfect hlam hw₂]
    · obtain ⟨M, rfl⟩ := mem_nearPerfectBlock_iff.mp hs
      rw [condDist_nearPerfectBlock_nearPerfect hlam hw₁,
        condDist_nearPerfectBlock_nearPerfect hlam hw₂]
  · rw [condDist_of_notMem hs, condDist_of_notMem hs]
theorem blockAvg_holePartition_indep {w₁ w₂ : Matrix (Fin n) (Fin n) ℝ}
    (hw₁ : ∀ u z, 0 < w₁ u z) (hw₂ : ∀ u z, 0 < w₂ u z) :
    blockAvg (jsvStationary lam w₁) (holePartition n) =
      blockAvg (jsvStationary lam w₂) (holePartition n) := by
  ext f s; rw [blockAvg_apply, blockAvg_apply,
    condDist_holePartition_indep hlam hw₁ hw₂ ((holePartition n).part_mem.2 (mem_univ s))]
end BlockPos

/-! ### 3. Rough, Accurate, and Scaled Hole Weights -/

section HoleWeightDefs
variable (lam w : Matrix (Fin n) (Fin n) ℝ)
/-- Hole weights $w$ are *rough* if $w(u, z) / w^*(u, z) \in [1/2, 2]$ for all $(u, z)$. -/
def IsRoughHoleWeight : Prop :=
  ∀ u z : Fin n, w u z / idealHoleWeight lam u z ∈ Set.Icc (1 / 2 : ℝ) 2
theorem isRoughHoleWeight_def : IsRoughHoleWeight lam w =
    ∀ u z : Fin n, w u z / idealHoleWeight lam u z ∈ Set.Icc (1 / 2 : ℝ) 2 := by rfl
@[simp] theorem isRoughHoleWeight_iff : IsRoughHoleWeight lam w ↔
    ∀ u z : Fin n, w u z / idealHoleWeight lam u z ∈ Set.Icc (1 / 2 : ℝ) 2 := by rfl
/-- Hole weights $w$ are *accurate* if $w / w^* \in [1/\sqrt{2}, \sqrt{2}]$ entrywise. -/
def IsAccurateHoleWeight : Prop :=
  ∀ u z : Fin n, w u z / idealHoleWeight lam u z ∈ Set.Icc (1 / √2) (√2)
theorem isAccurateHoleWeight_def : IsAccurateHoleWeight lam w =
    ∀ u z : Fin n, w u z / idealHoleWeight lam u z ∈ Set.Icc (1 / √2) (√2) := by rfl
@[simp] theorem isAccurateHoleWeight_iff : IsAccurateHoleWeight lam w ↔
    ∀ u z : Fin n, w u z / idealHoleWeight lam u z ∈ Set.Icc (1 / √2) (√2) := by rfl
/-- Rescaled hole weights $w_{\mathrm{sc}}(u, z) = w(u, z) / n^2$ for perfect-matching sampling. -/
def scaledHoleWeight : Matrix (Fin n) (Fin n) ℝ := fun u z ↦ w u z / (n : ℝ) ^ 2
theorem scaledHoleWeight_def : scaledHoleWeight w = fun u z ↦ w u z / (n : ℝ) ^ 2 := by rfl
@[simp] theorem scaledHoleWeight_apply (u z : Fin n) :
    scaledHoleWeight w u z = w u z / (n : ℝ) ^ 2 := by rfl
end HoleWeightDefs

section RoughBounds
variable {lam w : Matrix (Fin n) (Fin n) ℝ}
private theorem scaledHoleWeight_pos (hw : ∀ u z, 0 < w u z) (u z : Fin n) :
    0 < scaledHoleWeight w u z := div_pos (hw u z) (pow_pos (Nat.cast_pos.mpr u.pos) 2)
theorem IsAccurateHoleWeight.isRoughHoleWeight (hw : IsAccurateHoleWeight lam w) :
    IsRoughHoleWeight lam w := fun u z ↦
  have hs2 : √2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  ⟨(one_div_le_one_div_of_le (by positivity) hs2).trans (hw u z).1, (hw u z).2.trans hs2⟩
theorem isAccurateHoleWeight_ideal (hlam : ∀ i j, 0 < lam i j) :
    IsAccurateHoleWeight lam (idealHoleWeight lam) := fun u z ↦ by
  have h1s2 : (1 : ℝ) ≤ √2 := by rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
  rw [div_self (idealHoleWeight_pos hlam u z).ne']
  exact ⟨div_le_one_of_le₀ h1s2 (by positivity), h1s2⟩
variable (hlam : ∀ i j, 0 < lam i j) (hw : IsRoughHoleWeight lam w)
include hlam hw
theorem IsRoughHoleWeight.pos (u z : Fin n) : 0 < w u z := by
  have hi := idealHoleWeight_pos hlam u z; linarith [(le_div_iff₀ hi).mp (hw u z).1]
private theorem mul_nearPerfectPartFn_mem_Icc (u z : Fin n) :
    w u z * nearPerfectPartFn lam u z ∈
      Set.Icc ((1 / 2 : ℝ) * perfectPartFn lam) (2 * perfectPartFn lam) := by
  have hZ := perfectPartFn_pos hlam
  have hr : w u z / idealHoleWeight lam u z =
      w u z * nearPerfectPartFn lam u z / perfectPartFn lam := by
    rw [idealHoleWeight_def, div_div_eq_mul_div]
  exact ⟨(le_div_iff₀ hZ).mp (hr ▸ (hw u z).1), (div_le_iff₀ hZ).mp (hr ▸ (hw u z).2)⟩
theorem jsvPartFn_le_of_isRoughHoleWeight :
    jsvPartFn lam w ≤ (1 + 2 * (n : ℝ) ^ 2) * perfectPartFn lam := by
  rw [jsvPartFn_eq]
  have hsum : ∑ u : Fin n, ∑ z : Fin n, w u z * nearPerfectPartFn lam u z ≤
      ∑ _u : Fin n, ∑ _z : Fin n, 2 * perfectPartFn lam :=
    sum_le_sum fun u _ ↦ sum_le_sum fun z _ ↦ (mul_nearPerfectPartFn_mem_Icc hlam hw u z).2
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum; linarith
theorem blockMass_ge_of_isRoughHoleWeight {B : Finset (MatchingSpace n)}
    (hB : B ∈ (holePartition n).parts) :
    1 / (4 * ((n : ℝ) ^ 2 + 1)) ≤ blockMass (jsvStationary lam w) B := by
  have hZ_pos := jsvPartFn_pos hlam (hw.pos hlam); have hP_pos := perfectPartFn_pos hlam
  have hZ_le := jsvPartFn_le_of_isRoughHoleWeight hlam hw
  rcases mem_holePartition_parts_iff.mp hB with rfl | ⟨u, z, rfl⟩
  · rw [blockMass_perfectBlock, div_le_div_iff₀ (by positivity) hZ_pos]
    nlinarith [sq_nonneg (n : ℝ)]
  · rw [blockMass_nearPerfectBlock, div_le_div_iff₀ (by positivity) hZ_pos]
    nlinarith [sq_nonneg (n : ℝ), (mul_nearPerfectPartFn_mem_Icc hlam hw u z).1]
theorem jsvPartFn_scaledHoleWeight_le :
    jsvPartFn lam (scaledHoleWeight w) ≤ 3 * perfectPartFn lam := by
  rw [jsvPartFn_eq]; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.univ_eq_empty, sum_empty, add_zero]; linarith [perfectPartFn_pos hlam]
  · have hn_sq : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hn) 2
    have hsum : ∑ u : Fin n, ∑ z : Fin n, scaledHoleWeight w u z * nearPerfectPartFn lam u z ≤
        ∑ _u : Fin n, ∑ _z : Fin n, (2 * perfectPartFn lam) / (n : ℝ) ^ 2 :=
      sum_le_sum fun u _ ↦ sum_le_sum fun z _ ↦ by
        rw [scaledHoleWeight_apply, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_nearPerfectPartFn_mem_Icc hlam hw u z).2 hn_sq.le
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith [show (n : ℝ) * ((n : ℝ) * (2 * perfectPartFn lam / (n : ℝ) ^ 2)) =
      2 * perfectPartFn lam by field_simp [hn_sq.ne']]
theorem one_third_le_blockMass_perfectBlock_scaledHoleWeight :
    (1 / 3 : ℝ) ≤ blockMass (jsvStationary lam (scaledHoleWeight w)) (perfectBlock n) := by
  rw [blockMass_perfectBlock, div_le_div_iff₀ (by norm_num)
    (jsvPartFn_pos hlam (scaledHoleWeight_pos (hw.pos hlam)))]
  linarith [jsvPartFn_scaledHoleWeight_le hlam hw]
end RoughBounds

/-! ### 4. Metropolis Transition Matrix, Laziness, Reversibility, Spectrum, and Irreducibility -/

/-- Decidability of the JSV adjacency relation on `MatchingSpace n`. -/
instance instDecidableRelIsJSVAdjacent : DecidableRel (@IsJSVAdjacent n) := Classical.decRel _
theorem IsJSVAdjacent.ne {s₁ s₂ : MatchingSpace n} (h : IsJSVAdjacent s₁ s₂) : s₁ ≠ s₂ := by
  simp only [isJSVAdjacent_def, isAdditionMove_def, isRightFixedSlideMove_def,
    isLeftFixedSlideMove_def] at h
  rcases h with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, M₁, _, hxa, _, rfl, rfl⟩ | ⟨_, _, _, _, M₁, _, hxy, _, rfl, rfl⟩
  · exact MatchingSpace.nearPerfect_ne_perfect _ _
  · exact MatchingSpace.perfect_ne_nearPerfect _ _
  · exact fun heq ↦ (M₁.avoids_holes hxa).1 (MatchingSpace.nearPerfect_eq_holes heq).1.symm
  · exact fun heq ↦ (M₁.avoids_holes hxy).2 (MatchingSpace.nearPerfect_eq_holes heq).2.symm
@[simp] theorem not_isJSVAdjacent_self (s : MatchingSpace n) : ¬ IsJSVAdjacent s s :=
  fun h ↦ h.ne rfl
theorem card_filter_isJSVAdjacent_perfect (M : PerfectMatching n) :
    (Finset.univ.filter (IsJSVAdjacent (MatchingSpace.perfect M))).card = n := by
  rw [← card_image_of_injective _ MatchingSpace.edges_injective]
  have himg : (Finset.univ.filter (IsJSVAdjacent (MatchingSpace.perfect M))).image
      MatchingSpace.edges = M.1.image (fun e ↦ M.1.erase e) := by
    ext E; simp only [mem_image, mem_filter, mem_univ, true_and, isJSVAdjacent_def,
      isAdditionMove_def, isRightFixedSlideMove_def, isLeftFixedSlideMove_def]
    refine ⟨?_, fun ⟨⟨u, z⟩, huz, hE⟩ ↦ ⟨MatchingSpace.nearPerfect (M.eraseEdge huz),
      Or.inr (Or.inl ⟨u, z, M.eraseEdge huz, rfl, by simp⟩), by simp [← hE]⟩⟩
    rintro ⟨_, (⟨_, _, _, h, _⟩ | ⟨u, z, N, rfl, hN⟩ |
      ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩), rfl⟩
    · exact absurd h (MatchingSpace.perfect_ne_nearPerfect _ _)
    · obtain rfl : N.insertHole = M := (MatchingSpace.perfect_inj.mp hN).symm
      exact ⟨(u, z), N.insertHole_mem, by
        rw [NearPerfectMatching.insertHole_edges, erase_insert N.notMem_hole,
          MatchingSpace.edges_nearPerfect]⟩
    · exact absurd h (MatchingSpace.perfect_ne_nearPerfect _ _)
    · exact absurd h (MatchingSpace.perfect_ne_nearPerfect _ _)
  rw [himg, card_image_of_injOn, M.card_eq]; intro e₁ he₁ _ _ heq; dsimp only at heq; by_contra hne
  exact (mem_erase.mp (heq ▸ mem_erase.mpr ⟨hne, he₁⟩)).1 rfl
theorem card_filter_isJSVAdjacent_nearPerfect {u z : Fin n} (M : NearPerfectMatching n u z) :
    (Finset.univ.filter (IsJSVAdjacent (MatchingSpace.nearPerfect M))).card ≤ 2 * n - 1 := by
  rw [← card_image_of_injective _ MatchingSpace.edges_injective]
  let S_add : Finset (Fin n × Fin n) := insert (u, z) M.1
  let S_r := M.1.image (fun e ↦ insert (u, e.2) (M.1.erase e))
  let S_l := M.1.image (fun e ↦ insert (e.1, z) (M.1.erase e))
  have hsub : (Finset.univ.filter (IsJSVAdjacent (MatchingSpace.nearPerfect M))).image
      MatchingSpace.edges ⊆ insert S_add (S_r ∪ S_l) := by
    intro E hE; obtain ⟨s', hs', rfl⟩ := mem_image.mp hE; have hadj := (mem_filter.mp hs').2
    simp only [isJSVAdjacent_def, isAdditionMove_def, isRightFixedSlideMove_def,
      isLeftFixedSlideMove_def] at hadj
    rcases hadj with ⟨_, _, N, hN, rfl⟩ | ⟨_, _, _, _, h⟩ |
      ⟨_, x, a, _, _, _, hxa, hM₂, h₁, rfl⟩ | ⟨_, _, x, y, _, _, hxy, hM₂, h₁, rfl⟩
    · obtain ⟨rfl, rfl⟩ := MatchingSpace.nearPerfect_eq_holes hN
      obtain rfl := MatchingSpace.nearPerfect_inj.mp hN; simp [S_add]
    · exact absurd h (MatchingSpace.nearPerfect_ne_perfect _ _)
    · obtain ⟨rfl, rfl⟩ := MatchingSpace.nearPerfect_eq_holes h₁
      obtain rfl := MatchingSpace.nearPerfect_inj.mp h₁
      exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨(x, a), hxa, by simp [hM₂]⟩))
    · obtain ⟨rfl, rfl⟩ := MatchingSpace.nearPerfect_eq_holes h₁
      obtain rfl := MatchingSpace.nearPerfect_inj.mp h₁
      exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨(x, y), hxy, by simp [hM₂]⟩))
  have hc := (card_le_card hsub).trans (card_insert_le S_add (S_r ∪ S_l))
  have hu := (card_union_le S_r S_l).trans (Nat.add_le_add card_image_le card_image_le)
  have hn : 1 ≤ n := Nat.succ_le_of_lt u.pos; rw [M.card_eq] at hu; omega
theorem card_filter_isJSVAdjacent_le (s : MatchingSpace n) :
    (Finset.univ.filter (IsJSVAdjacent s)).card ≤ 2 * n := by
  rcases MatchingSpace.cases s with ⟨M, rfl⟩ | ⟨u, z, M, rfl⟩
  · rw [card_filter_isJSVAdjacent_perfect]; omega
  · exact (card_filter_isJSVAdjacent_nearPerfect M).trans (Nat.sub_le _ _)
private theorem subsingleton_matchingSpace_zero : Subsingleton (MatchingSpace 0) :=
  ⟨fun s₁ s₂ ↦ by
    rcases MatchingSpace.cases s₁ with ⟨_, rfl⟩ | ⟨u, _, _, _⟩
    · rcases MatchingSpace.cases s₂ with ⟨_, rfl⟩ | ⟨u, _, _, _⟩
      · congr 1; apply PerfectMatching.ext; ext ⟨i, _⟩; exact Fin.elim0 i
      · exact Fin.elim0 u
    · exact Fin.elim0 u⟩
theorem nontrivial_matchingSpace_of_one_le (hn : 1 ≤ n) : Nontrivial (MatchingSpace n) :=
  let M₀ : PerfectMatching n := (perfectMatchingEquivPerm n).symm 1
  ⟨⟨MatchingSpace.perfect M₀,
    MatchingSpace.nearPerfect (M₀.eraseEdge (M₀.partnerLeft_mem ⟨0, hn⟩)),
    MatchingSpace.perfect_ne_nearPerfect _ _⟩⟩

section MatrixDefs
variable (lam w : Matrix (Fin n) (Fin n) ℝ)
/-- Transition matrix $P$ of the lazy JSV Metropolis chain $\mathrm{MC}(\lambda, w)$. -/
def jsvMatrix : Matrix (MatchingSpace n) (MatchingSpace n) ℝ :=
  Matrix.of fun s₁ s₂ ↦
    if s₁ = s₂ then
      1 - ∑ s' ∈ Finset.univ.erase s₁, if IsJSVAdjacent s₁ s' then
        (1 / (4 * (n : ℝ))) * min 1 (jsvStationary lam w s' / jsvStationary lam w s₁) else 0
    else if IsJSVAdjacent s₁ s₂ then
      (1 / (4 * (n : ℝ))) * min 1 (jsvStationary lam w s₂ / jsvStationary lam w s₁) else 0
theorem jsvMatrix_def : jsvMatrix lam w = Matrix.of fun s₁ s₂ ↦
    if s₁ = s₂ then
      1 - ∑ s' ∈ Finset.univ.erase s₁, if IsJSVAdjacent s₁ s' then
        (1 / (4 * (n : ℝ))) * min 1 (jsvStationary lam w s' / jsvStationary lam w s₁) else 0
    else if IsJSVAdjacent s₁ s₂ then
      (1 / (4 * (n : ℝ))) * min 1 (jsvStationary lam w s₂ / jsvStationary lam w s₁) else 0 := by rfl
theorem jsvMatrix_of_ne {s₁ s₂ : MatchingSpace n} (hne : s₁ ≠ s₂) :
    jsvMatrix lam w s₁ s₂ = if IsJSVAdjacent s₁ s₂ then
      (1 / (4 * (n : ℝ))) * min 1 (jsvStationary lam w s₂ / jsvStationary lam w s₁) else 0 := by
  simp [jsvMatrix_def, hne]
theorem jsvMatrix_of_adj {s₁ s₂ : MatchingSpace n} (hadj : IsJSVAdjacent s₁ s₂) :
    jsvMatrix lam w s₁ s₂ =
      (1 / (4 * (n : ℝ))) * min 1 (jsvStationary lam w s₂ / jsvStationary lam w s₁) := by
  rw [jsvMatrix_of_ne lam w hadj.ne]; simp [hadj]
theorem jsvMatrix_of_not_adj {s₁ s₂ : MatchingSpace n} (hne : s₁ ≠ s₂)
    (hnadj : ¬ IsJSVAdjacent s₁ s₂) : jsvMatrix lam w s₁ s₂ = 0 := by
  rw [jsvMatrix_of_ne lam w hne]; simp [hnadj]
theorem jsvMatrix_diag (s : MatchingSpace n) :
    jsvMatrix lam w s s = 1 - ∑ s' ∈ Finset.univ.erase s, jsvMatrix lam w s s' := by
  simp only [jsvMatrix_def, of_apply, ↓reduceIte]; congr 1
  exact sum_congr rfl fun s' hs' ↦ by simp [(mem_erase.mp hs').1.symm]
end MatrixDefs

private theorem card_inter_lt_couplePerfect {u z : Fin n} {J F : PerfectMatching n}
    (huzJ : (u, z) ∈ J.1) (huzF : (u, z) ∉ F.1) :
    (J.1 ∩ F.1).card < ((couplePerfect (J.eraseEdge huzJ) F).1 ∩ F.1).card := by
  set I := J.eraseEdge huzJ; let e₀ : Fin n × Fin n := (u, altWalkRight I F 0)
  have he₀_altF : e₀ ∈ altPathFEdges I F := by
    rw [altPathFEdges_def]; exact mem_image.mpr ⟨0, mem_range.mpr (Nat.succ_pos _), by simp [e₀]⟩
  have he₀_F : e₀ ∈ F.1 := altPathFEdges_subset_F I F he₀_altF
  have he₀_not_JF : e₀ ∉ J.1 ∩ F.1 := fun hmem ↦
    huzF (J.isMatching.eq_of_fst_eq (mem_inter.mp hmem).1 huzJ rfl ▸ he₀_F)
  have hsub : insert e₀ (J.1 ∩ F.1) ⊆ (couplePerfect I F).1 ∩ F.1 := fun e he ↦ by
    rcases mem_insert.mp he with rfl | heJF
    · refine mem_inter.mpr ⟨?_, he₀_F⟩; rw [couplePerfect_edges, I_symmDiff_altPathEdges]
      exact mem_union_right _ he₀_altF
    · obtain ⟨heJ, heF⟩ := mem_inter.mp heJF
      refine mem_inter.mpr ⟨?_, heF⟩; rw [couplePerfect_edges, I_symmDiff_altPathEdges]
      exact mem_union_left _ (mem_sdiff.mpr ⟨by
        rw [J.eraseEdge_edges huzJ]; exact mem_erase.mpr ⟨fun h ↦ huzF (h ▸ heF), heJ⟩,
        Finset.disjoint_right.mp (disjoint_altPathIEdges_F I F) heF⟩)
  exact (lt_of_lt_of_eq (Nat.lt_succ_self _) (card_insert_of_notMem he₀_not_JF).symm).trans_le
    (card_le_card hsub)

section MatrixPos
variable {lam w : Matrix (Fin n) (Fin n) ℝ} (hlam : ∀ i j, 0 < lam i j) (hw : ∀ u z, 0 < w u z)
include hlam hw
theorem jsvMatrix_of_adj_eq_unnorm {s₁ s₂ : MatchingSpace n} (hadj : IsJSVAdjacent s₁ s₂) :
    jsvMatrix lam w s₁ s₂ =
      (1 / (4 * (n : ℝ))) * min 1 (jsvUnnormWeight lam w s₂ / jsvUnnormWeight lam w s₁) := by
  rw [jsvMatrix_of_adj lam w hadj, jsvStationary_apply, jsvStationary_apply,
    div_div_div_cancel_right₀ (jsvPartFn_pos hlam hw).ne']
theorem half_le_jsvMatrix_diag (s : MatchingSpace n) : (1 / 2 : ℝ) ≤ jsvMatrix lam w s s := by
  rw [jsvMatrix_diag]; rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [eq_empty_of_forall_notMem fun s' hs' ↦
      (mem_erase.mp hs').1 (subsingleton_matchingSpace_zero.elim s' s), sum_empty]; norm_num
  · have hle : ∑ s' ∈ Finset.univ.erase s, jsvMatrix lam w s s' ≤
        ∑ s' ∈ Finset.univ.erase s, if IsJSVAdjacent s s' then (1 / (4 * (n : ℝ))) else 0 :=
      sum_le_sum fun s' hs' ↦ by
        rw [jsvMatrix_of_ne lam w (mem_erase.mp hs').1.symm]; split_ifs
        · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (mul_one _)
        · exact le_rfl
    rw [← sum_filter, sum_const, nsmul_eq_mul] at hle
    have hcard : (((Finset.univ.erase s).filter (IsJSVAdjacent s)).card : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans
        (card_filter_isJSVAdjacent_le s)
    linarith [(mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ 1 / (4 * n))).trans_eq
      (by field_simp [(Nat.cast_pos.mpr hn).ne']; ring : (2 * (n : ℝ)) * (1 / (4 * n)) = 1 / 2)]
theorem isStochasticMatrix_jsvMatrix : IsStochasticMatrix (jsvMatrix lam w) := by
  refine ⟨fun s₁ s₂ ↦ ?_, fun s₁ ↦ by
    rw [← Finset.add_sum_erase _ _ (mem_univ s₁), jsvMatrix_diag]; ring⟩
  by_cases h : s₁ = s₂
  · subst h; linarith [half_le_jsvMatrix_diag hlam hw s₁]
  · rw [jsvMatrix_of_ne lam w h]; split_ifs
    · exact mul_nonneg (by positivity) (le_min zero_le_one
        (div_pos (jsvStationary_pos hlam hw s₂) (jsvStationary_pos hlam hw s₁)).le)
    · exact le_rfl
theorem jsvStationary_mul_jsvMatrix_of_adj {s₁ s₂ : MatchingSpace n} (hadj : IsJSVAdjacent s₁ s₂) :
    jsvStationary lam w s₁ * jsvMatrix lam w s₁ s₂ =
      (1 / (4 * (n : ℝ))) * min (jsvStationary lam w s₁) (jsvStationary lam w s₂) := by
  have hπ₁ := jsvStationary_pos hlam hw s₁
  rw [jsvMatrix_of_adj lam w hadj, mul_left_comm, mul_min_of_nonneg _ _ hπ₁.le, mul_one,
    mul_div_cancel₀ _ hπ₁.ne']
theorem isReversibleMeasure_jsvMatrix :
    IsReversibleMeasure (jsvMatrix lam w) (jsvStationary lam w) := fun s₁ s₂ ↦ by
  by_cases heq : s₁ = s₂
  · subst heq; rfl
  · by_cases hadj : IsJSVAdjacent s₁ s₂
    · rw [jsvStationary_mul_jsvMatrix_of_adj hlam hw hadj,
        jsvStationary_mul_jsvMatrix_of_adj hlam hw hadj.symm, min_comm]
    · rw [jsvMatrix_of_not_adj lam w heq hadj,
        jsvMatrix_of_not_adj lam w (Ne.symm heq) (fun h ↦ hadj h.symm), mul_zero, mul_zero]
theorem isStationaryMeasure_jsvMatrix :
    IsStationaryMeasure (jsvMatrix lam w) (jsvStationary lam w) :=
  (isReversibleMeasure_jsvMatrix hlam hw).isStationaryMeasure (isStochasticMatrix_jsvMatrix hlam hw)
theorem jsvMatrix_pos_iff_of_ne {s₁ s₂ : MatchingSpace n} (hne : s₁ ≠ s₂) :
    0 < jsvMatrix lam w s₁ s₂ ↔ IsJSVAdjacent s₁ s₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (subsingleton_matchingSpace_zero.elim s₁ s₂) hne
  · rw [jsvMatrix_of_ne lam w hne]; split_ifs with hadj
    · simp only [hadj, iff_true]; exact mul_pos (div_pos zero_lt_one (by positivity))
        (lt_min zero_lt_one (div_pos (jsvStationary_pos hlam hw s₂) (jsvStationary_pos hlam hw s₁)))
    · simp [hadj]
theorem spectrum_nonneg_jsvMatrix : ∀ r ∈ spectrum ℝ (jsvMatrix lam w), 0 ≤ r := by
  have hP := isStochasticMatrix_jsvMatrix hlam hw
  have hrev := isReversibleMeasure_jsvMatrix hlam hw
  let Q : Matrix (MatchingSpace n) (MatchingSpace n) ℝ :=
    fun s₁ s₂ ↦ 2 * jsvMatrix lam w s₁ s₂ - if s₁ = s₂ then 1 else 0
  have hQ : IsStochasticMatrix Q := ⟨fun s₁ s₂ ↦ by
      dsimp only [Q]; split_ifs with h
      · subst h; linarith [half_le_jsvMatrix_diag hlam hw s₁]
      · linarith [hP.nonneg s₁ s₂],
    fun s₁ ↦ by
      simp only [Q, sum_sub_distrib, ← mul_sum, hP.row_sum s₁, sum_ite_eq, mem_univ, ↓reduceIte]
      norm_num⟩
  have hrevQ : IsReversibleMeasure Q (jsvStationary lam w) := fun s₁ s₂ ↦ by
    dsimp only [Q]; by_cases h : s₁ = s₂
    · subst h; rfl
    · simp only [h, Ne.symm h, ↓reduceIte, sub_zero]; linarith [hrev s₁ s₂]
  have hlazy : Q.lazyChain = jsvMatrix lam w := by
    ext s₁ s₂; rw [Matrix.lazyChain_apply]; dsimp only [Q]; split_ifs <;> ring
  intro r hr; rw [← hlazy] at hr
  exact Matrix.nonneg_of_mem_spectrum_lazyChain hQ hrevQ
    (isProbDist_jsvStationary hlam hw) (jsvStationary_pos hlam hw) hr

private theorem hasAccess_self (s : MatchingSpace n) : (jsvMatrix lam w).HasAccess s s :=
  Matrix.hasAccess_of_pos (by linarith [half_le_jsvMatrix_diag hlam hw s])
private theorem hasAccess_adj {a b : MatchingSpace n} (hadj : IsJSVAdjacent a b) :
    (jsvMatrix lam w).HasAccess a b :=
  Matrix.hasAccess_of_pos ((jsvMatrix_pos_iff_of_ne hlam hw hadj.ne).mpr hadj)
private theorem hasAccess_of_isChain :
    ∀ {l : List (MatchingSpace n)} {a b : MatchingSpace n}, l.IsChain IsJSVAdjacent →
      l.head? = some a → l.getLast? = some b → (jsvMatrix lam w).HasAccess a b
  | [], _, _, _, hh, _ => by simp at hh
  | [x], _, _, _, hh, hl => by
    obtain rfl : x = _ := Option.some.inj hh; obtain rfl : x = _ := Option.some.inj hl
    exact hasAccess_self hlam hw x
  | x :: y :: xs, _, _, hchain, hh, hl => by
    obtain rfl : x = _ := Option.some.inj hh; rw [List.getLast?_cons_cons] at hl
    exact (hasAccess_adj hlam hw (List.IsChain.rel hchain)).trans
      (isStochasticMatrix_jsvMatrix hlam hw).nonneg
      (hasAccess_of_isChain (List.IsChain.tail hchain) rfl hl)
private theorem hasAccess_perfect_perfect (J₀ F : PerfectMatching n) :
    (jsvMatrix lam w).HasAccess (MatchingSpace.perfect J₀) (MatchingSpace.perfect F) := by
  have hnn := (isStochasticMatrix_jsvMatrix hlam hw).nonneg
  suffices ∀ d : ℕ, ∀ J : PerfectMatching n, n - (J.1 ∩ F.1).card = d →
      (jsvMatrix lam w).HasAccess (MatchingSpace.perfect J) (MatchingSpace.perfect F) from
    this (n - (J₀.1 ∩ F.1).card) J₀ rfl
  intro d; refine Nat.strong_induction_on d fun d ih J hd ↦ ?_
  by_cases hJF : J = F
  · subst hJF; exact hasAccess_self hlam hw _
  · have hnot_sub : ¬ J.1 ⊆ F.1 := fun hsub ↦
      hJF (PerfectMatching.ext (Finset.eq_of_subset_of_card_le hsub (by simp)))
    obtain ⟨⟨u, z⟩, huzJ, huzF⟩ := Finset.not_subset.mp hnot_sub; set I := J.eraseEdge huzJ
    have hadj : IsJSVAdjacent (MatchingSpace.perfect J) (MatchingSpace.nearPerfect I) := by
      rw [isJSVAdjacent_def]
      exact Or.inr (Or.inl ((isAdditionMove_def _ _).mpr ⟨u, z, I, rfl, by simp [I]⟩))
    have hroute := hasAccess_of_isChain hlam hw (canonicalRoute_isChain I F)
      (canonicalRoute_head? I F) (canonicalRoute_getLast? I F)
    have hlt : (J.1 ∩ F.1).card < ((couplePerfect I F).1 ∩ F.1).card :=
      card_inter_lt_couplePerfect huzJ huzF
    have hle_n : ((couplePerfect I F).1 ∩ F.1).card ≤ n :=
      (card_le_card inter_subset_right).trans_eq F.card_eq
    exact (hasAccess_adj hlam hw hadj).trans hnn
      (hroute.trans hnn (ih _ (by omega) (couplePerfect I F) rfl))
theorem isIrreducible_jsvMatrix : (jsvMatrix lam w).IsIrreducible := by
  have hnn := (isStochasticMatrix_jsvMatrix hlam hw).nonneg
  rw [Matrix.isIrreducible_iff_forall_hasAccess hnn]
  have hperf : ∀ s : MatchingSpace n, ∃ J : PerfectMatching n,
      (jsvMatrix lam w).HasAccess s (MatchingSpace.perfect J) ∧
        (jsvMatrix lam w).HasAccess (MatchingSpace.perfect J) s := fun s ↦ by
    rcases MatchingSpace.cases s with ⟨J, rfl⟩ | ⟨u, z, M, rfl⟩
    · exact ⟨J, hasAccess_self hlam hw _, hasAccess_self hlam hw _⟩
    · have hadj : IsJSVAdjacent (MatchingSpace.nearPerfect M)
          (MatchingSpace.perfect M.insertHole) := by
        rw [isJSVAdjacent_def]; exact Or.inl ((isAdditionMove_def _ _).mpr ⟨u, z, M, rfl, rfl⟩)
      exact ⟨M.insertHole, hasAccess_adj hlam hw hadj, hasAccess_adj hlam hw hadj.symm⟩
  intro s₁ s₂; obtain ⟨J₁, h₁, _⟩ := hperf s₁; obtain ⟨J₂, _, h₂⟩ := hperf s₂
  exact h₁.trans hnn ((hasAccess_perfect_perfect hlam hw J₁ J₂).trans hnn h₂)
theorem isAperiodic_jsvMatrix : (jsvMatrix lam w).IsAperiodic := by
  have hnn := (isStochasticMatrix_jsvMatrix hlam hw).nonneg
  rw [Matrix.isAperiodic_iff]; intro s; refine ⟨1, fun k hk ↦ ?_⟩
  have h1 : 0 < (jsvMatrix lam w ^ 1) s s := by
    rw [pow_one]; linarith [half_le_jsvMatrix_diag hlam hw s]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction m with
  | zero => simpa using h1
  | succ m ih => rw [Nat.add_succ]; exact Matrix.pow_apply_add_pos_of_pos hnn ih h1
theorem isPrimitive_jsvMatrix : (jsvMatrix lam w).IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mpr
    ⟨isIrreducible_jsvMatrix hlam hw, isAperiodic_jsvMatrix hlam hw⟩
end MatrixPos

/-! ### 5. Relaxation Times and Weight-Perturbation Comparison -/

/-- Hole-restricted relaxation time $\tau_{\mathrm{holes}}(\lambda, w)$ of the JSV chain. -/
def holeRelaxationTime (lam w : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  restrictedRelaxationTime (jsvMatrix lam w) (jsvStationary lam w) (holePartition n)
theorem holeRelaxationTime_def (lam w : Matrix (Fin n) (Fin n) ℝ) : holeRelaxationTime lam w =
    restrictedRelaxationTime (jsvMatrix lam w) (jsvStationary lam w) (holePartition n) := by rfl
/-- Full variational relaxation time $\tau_{\mathrm{rel}}(\lambda, w)$ of the JSV chain. -/
def fullRelaxationTime (lam w : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  variationalRelaxationTime (jsvMatrix lam w) (jsvStationary lam w)
theorem fullRelaxationTime_def (lam w : Matrix (Fin n) (Fin n) ℝ) : fullRelaxationTime lam w =
    variationalRelaxationTime (jsvMatrix lam w) (jsvStationary lam w) := by rfl

section RelaxBasic
variable {lam w : Matrix (Fin n) (Fin n) ℝ}
theorem fullRelaxationTime_eq_relaxationTime [Nontrivial (MatchingSpace n)]
    (hlam : ∀ i j, 0 < lam i j) (hw : ∀ u z, 0 < w u z) :
    fullRelaxationTime lam w = (jsvMatrix lam w).relaxationTime := by
  have hP := isStochasticMatrix_jsvMatrix hlam hw
  have hrev := isReversibleMeasure_jsvMatrix hlam hw
  have hprob := isProbDist_jsvStationary hlam hw
  rw [fullRelaxationTime_def, variationalRelaxationTime_eq_inv_one_sub_secondEigenvalue hP
      (isIrreducible_jsvMatrix hlam hw) hrev hprob,
    ← Matrix.secondEigenvalueAbs_eq_secondEigenvalue_of_spectrum_nonneg hP hrev hprob
      (jsvStationary_pos hlam hw) (spectrum_nonneg_jsvMatrix hlam hw),
    Matrix.relaxationTime_def, Matrix.absSpectralGap_def, one_div]
theorem fullRelaxationTime_eq_relaxationTime_of_one_le (hn : 1 ≤ n)
    (hlam : ∀ i j, 0 < lam i j) (hw : ∀ u z, 0 < w u z) :
    fullRelaxationTime lam w = (jsvMatrix lam w).relaxationTime :=
  have := nontrivial_matchingSpace_of_one_le hn; fullRelaxationTime_eq_relaxationTime hlam hw
variable (hlam : ∀ i j, 0 < lam i j) (hw : ∀ u z, 0 < w u z)
include hlam hw
theorem holeRelaxationTime_nonneg : 0 ≤ holeRelaxationTime lam w :=
  restrictedRelaxationTime_nonneg (isStochasticMatrix_jsvMatrix hlam hw).nonneg
    (isProbDist_jsvStationary hlam hw).nonneg (holePartition n)
theorem fullRelaxationTime_nonneg : 0 ≤ fullRelaxationTime lam w :=
  variationalRelaxationTime_nonneg (isStochasticMatrix_jsvMatrix hlam hw).nonneg
    (isProbDist_jsvStationary hlam hw).nonneg
theorem holeRelaxationTime_le_fullRelaxationTime :
    holeRelaxationTime lam w ≤ fullRelaxationTime lam w :=
  restrictedRelaxationTime_le_variationalRelaxationTime (isStochasticMatrix_jsvMatrix hlam hw)
    (isIrreducible_jsvMatrix hlam hw) (isReversibleMeasure_jsvMatrix hlam hw)
    (isProbDist_jsvStationary hlam hw) (holePartition n)
end RelaxBasic

section WeightRatio
variable {lam w₁ w₂ : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
private theorem jsvUnnormWeight_le_mul (hlam : ∀ i j, 0 < lam i j) (hc : 1 ≤ c)
    (hle : ∀ u z, w₁ u z ≤ c * w₂ u z) (s : MatchingSpace n) :
    jsvUnnormWeight lam w₁ s ≤ c * jsvUnnormWeight lam w₂ s := by
  rcases MatchingSpace.cases s with ⟨M, rfl⟩ | ⟨u, z, M, rfl⟩
  · simp only [jsvUnnormWeight_perfect]; nlinarith [matchingWeight_pos hlam M.1]
  · simp only [jsvUnnormWeight_nearPerfect]; nlinarith [hle u z, matchingWeight_pos hlam M.1]
private theorem le_mul_rev_of_weight_ratio (hw₂ : ∀ u z, 0 < w₂ u z) (hc : 1 ≤ c)
    (hratio : ∀ u z, w₁ u z / w₂ u z ∈ Set.Icc (1 / c) c) (u z : Fin n) :
    w₂ u z ≤ c * w₁ u z := by
  have h := (hratio u z).1
  rwa [div_le_div_iff₀ (zero_lt_one.trans_le hc) (hw₂ u z), one_mul, mul_comm] at h
private theorem pos_of_weight_ratio (hw₂ : ∀ u z, 0 < w₂ u z) (hc : 1 ≤ c)
    (hratio : ∀ u z, w₁ u z / w₂ u z ∈ Set.Icc (1 / c) c) (u z : Fin n) : 0 < w₁ u z :=
  pos_of_mul_pos_right ((hw₂ u z).trans_le (le_mul_rev_of_weight_ratio hw₂ hc hratio u z))
    (zero_le_one.trans hc)
private theorem symm_of_weight_ratio (hw₂ : ∀ u z, 0 < w₂ u z) (hc : 1 ≤ c)
    (hratio : ∀ u z, w₁ u z / w₂ u z ∈ Set.Icc (1 / c) c) (u z : Fin n) :
    w₂ u z / w₁ u z ∈ Set.Icc (1 / c) c := by
  have hw₁ := pos_of_weight_ratio hw₂ hc hratio u z
  refine ⟨?_, (div_le_iff₀ hw₁).mpr (le_mul_rev_of_weight_ratio hw₂ hc hratio u z)⟩
  rw [div_le_div_iff₀ (zero_lt_one.trans_le hc) hw₁, one_mul, mul_comm]
  exact (div_le_iff₀ (hw₂ u z)).mp (hratio u z).2
variable (hlam : ∀ i j, 0 < lam i j) (hw₂ : ∀ u z, 0 < w₂ u z) (hc : 1 ≤ c)
  (hratio : ∀ u z, w₁ u z / w₂ u z ∈ Set.Icc (1 / c) c)
include hlam hw₂ hc hratio
theorem jsvStationary_le_sq_mul_of_weight_ratio (s : MatchingSpace n) :
    jsvStationary lam w₁ s ≤ c ^ 2 * jsvStationary lam w₂ s := by
  have hw₁ := pos_of_weight_ratio hw₂ hc hratio
  have hu := jsvUnnormWeight_le_mul hlam hc (fun u z ↦ (div_le_iff₀ (hw₂ u z)).mp (hratio u z).2) s
  have hZ : jsvPartFn lam w₂ ≤ c * jsvPartFn lam w₁ := by
    rw [jsvPartFn_def, jsvPartFn_def, mul_sum]; exact sum_le_sum fun s' _ ↦
      jsvUnnormWeight_le_mul hlam hc (le_mul_rev_of_weight_ratio hw₂ hc hratio) s'
  rw [jsvStationary_apply, jsvStationary_apply, mul_div_assoc',
    div_le_div_iff₀ (jsvPartFn_pos hlam hw₁) (jsvPartFn_pos hlam hw₂)]
  exact (mul_le_mul hu hZ (jsvPartFn_pos hlam hw₂).le
    (mul_nonneg (zero_le_one.trans hc) (jsvUnnormWeight_pos hlam hw₂ s).le)).trans_eq (by ring)
theorem one_div_sq_mul_jsvStationary_le_of_weight_ratio (s : MatchingSpace n) :
    (1 / c ^ 2) * jsvStationary lam w₂ s ≤ jsvStationary lam w₁ s := by
  rw [one_div_mul_eq_div, div_le_iff₀ (pow_pos (zero_lt_one.trans_le hc) 2), mul_comm]
  exact jsvStationary_le_sq_mul_of_weight_ratio hlam (pos_of_weight_ratio hw₂ hc hratio) hc
    (symm_of_weight_ratio hw₂ hc hratio) s
theorem stationaryVar_jsvStationary_le_of_weight_ratio (g : MatchingSpace n → ℝ) :
    stationaryVar (jsvStationary lam w₁) g ≤ c ^ 2 * stationaryVar (jsvStationary lam w₂) g :=
  (stationaryVar_le_sum_sq_sub (isProbDist_jsvStationary hlam (pos_of_weight_ratio hw₂ hc hratio))
    g (stationaryExp (jsvStationary lam w₂) g)).trans <|
    (sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right
      (jsvStationary_le_sq_mul_of_weight_ratio hlam hw₂ hc hratio s) (sq_nonneg _)).trans_eq
      (by simp only [stationaryVar_def, mul_sum, mul_assoc])
theorem restrictedVar_holePartition_le_of_weight_ratio (f : MatchingSpace n → ℝ) :
    restrictedVar (jsvStationary lam w₁) (holePartition n) f ≤
      c ^ 2 * restrictedVar (jsvStationary lam w₂) (holePartition n) f := by
  rw [restrictedVar_def, restrictedVar_def,
    blockAvg_holePartition_indep hlam (pos_of_weight_ratio hw₂ hc hratio) hw₂]
  exact stationaryVar_jsvStationary_le_of_weight_ratio hlam hw₂ hc hratio _
theorem dirichletForm_jsvMatrix_le_of_weight_ratio (f : MatchingSpace n → ℝ) :
    dirichletForm (jsvMatrix lam w₂) (jsvStationary lam w₂) f ≤
      c ^ 2 * dirichletForm (jsvMatrix lam w₁) (jsvStationary lam w₁) f := by
  have hw₁ := pos_of_weight_ratio hw₂ hc hratio
  have hπ := jsvStationary_le_sq_mul_of_weight_ratio hlam hw₁ hc
    (symm_of_weight_ratio hw₂ hc hratio)
  rw [dirichletForm_def, dirichletForm_def, mul_left_comm (c ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [mul_sum]; refine sum_le_sum fun s₁ _ ↦ ?_; rw [mul_sum]; refine sum_le_sum fun s₂ _ ↦ ?_
  by_cases heq : s₁ = s₂
  · subst heq; simp
  · by_cases hadj : IsJSVAdjacent s₁ s₂
    · rw [jsvStationary_mul_jsvMatrix_of_adj hlam hw₂ hadj,
        jsvStationary_mul_jsvMatrix_of_adj hlam hw₁ hadj]
      have hm : min (jsvStationary lam w₂ s₁) (jsvStationary lam w₂ s₂) ≤
          c ^ 2 * min (jsvStationary lam w₁ s₁) (jsvStationary lam w₁ s₂) := by
        rw [mul_min_of_nonneg _ _ (sq_nonneg c)]; exact min_le_min (hπ s₁) (hπ s₂)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
        (sq_nonneg _)).trans_eq (by ring)
    · rw [jsvMatrix_of_not_adj lam w₂ heq hadj, jsvMatrix_of_not_adj lam w₁ heq hadj]; simp
theorem holeRelaxationTime_le_of_weight_ratio :
    holeRelaxationTime lam w₁ ≤ c ^ 4 * holeRelaxationTime lam w₂ := by
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c; have hτ := holeRelaxationTime_nonneg hlam hw₂
  rw [holeRelaxationTime_def]; refine restrictedRelaxationTime_le_of_isRestrictedPoincareConstant
    (mul_nonneg (by positivity) hτ) ((isRestrictedPoincareConstant_iff _ _ _ _).mpr fun f ↦ ?_)
  have h1 := restrictedVar_holePartition_le_of_weight_ratio hlam hw₂ hc hratio f
  have h2 : restrictedVar (jsvStationary lam w₂) (holePartition n) f ≤
      holeRelaxationTime lam w₂ * dirichletForm (jsvMatrix lam w₂) (jsvStationary lam w₂) f :=
    holeRelaxationTime_def lam w₂ ▸ restrictedVar_le_restrictedRelaxationTime_mul
      (isStochasticMatrix_jsvMatrix hlam hw₂) (isIrreducible_jsvMatrix hlam hw₂)
      (isReversibleMeasure_jsvMatrix hlam hw₂) (isProbDist_jsvStationary hlam hw₂) _ f
  have h3 := dirichletForm_jsvMatrix_le_of_weight_ratio hlam hw₂ hc hratio f
  exact h1.trans ((mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hτ))
    hc2).trans_eq (by ring))
theorem fullRelaxationTime_le_of_weight_ratio :
    fullRelaxationTime lam w₁ ≤ c ^ 4 * fullRelaxationTime lam w₂ := by
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c; have hτ := fullRelaxationTime_nonneg hlam hw₂
  rw [fullRelaxationTime_def]; refine variationalRelaxationTime_le_of_isPoincareConstant
    (mul_nonneg (by positivity) hτ) ((isPoincareConstant_iff _ _ _).mpr fun f ↦ ?_)
  have h1 := stationaryVar_jsvStationary_le_of_weight_ratio hlam hw₂ hc hratio f
  have h2 : stationaryVar (jsvStationary lam w₂) f ≤
      fullRelaxationTime lam w₂ * dirichletForm (jsvMatrix lam w₂) (jsvStationary lam w₂) f :=
    fullRelaxationTime_def lam w₂ ▸ stationaryVar_le_variationalRelaxationTime_mul
      (isStochasticMatrix_jsvMatrix hlam hw₂) (isIrreducible_jsvMatrix hlam hw₂)
      (isReversibleMeasure_jsvMatrix hlam hw₂) (isProbDist_jsvStationary hlam hw₂) f
  have h3 := dirichletForm_jsvMatrix_le_of_weight_ratio hlam hw₂ hc hratio f
  exact h1.trans ((mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hτ))
    hc2).trans_eq (by ring))
end WeightRatio

section RoughRelax
variable {lam w : Matrix (Fin n) (Fin n) ℝ} (hlam : ∀ i j, 0 < lam i j)
  (hw : IsRoughHoleWeight lam w)
include hlam hw
theorem holeRelaxationTime_le_of_isRoughHoleWeight :
    holeRelaxationTime lam w ≤ 16 * holeRelaxationTime lam (idealHoleWeight lam) := by
  let wStar : Matrix (Fin n) (Fin n) ℝ := idealHoleWeight lam
  change holeRelaxationTime lam w ≤ 16 * holeRelaxationTime lam wStar
  exact (holeRelaxationTime_le_of_weight_ratio (w₂ := wStar) hlam (idealHoleWeight_pos hlam)
    (by norm_num : (1 : ℝ) ≤ 2) hw).trans_eq (by norm_num)
theorem fullRelaxationTime_le_of_isRoughHoleWeight :
    fullRelaxationTime lam w ≤ 16 * fullRelaxationTime lam (idealHoleWeight lam) := by
  let wStar : Matrix (Fin n) (Fin n) ℝ := idealHoleWeight lam
  change fullRelaxationTime lam w ≤ 16 * fullRelaxationTime lam wStar
  exact (fullRelaxationTime_le_of_weight_ratio (w₂ := wStar) hlam (idealHoleWeight_pos hlam)
    (by norm_num : (1 : ℝ) ≤ 2) hw).trans_eq (by norm_num)
theorem fullRelaxationTime_scaledHoleWeight_le_of_isRoughHoleWeight :
    fullRelaxationTime lam (scaledHoleWeight w) ≤
      16 * fullRelaxationTime lam (scaledHoleWeight (idealHoleWeight lam)) := by
  let wStar : Matrix (Fin n) (Fin n) ℝ := idealHoleWeight lam
  have hsc : ∀ u z, scaledHoleWeight w u z / scaledHoleWeight wStar u z ∈ Set.Icc (1 / 2 : ℝ) 2 :=
    fun u z ↦ by
      have hn : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr u.pos.ne')
      rw [scaledHoleWeight_apply, scaledHoleWeight_apply, div_div_div_cancel_right₀ hn]
      exact hw u z
  change fullRelaxationTime lam (scaledHoleWeight w) ≤
    16 * fullRelaxationTime lam (scaledHoleWeight wStar)
  exact (fullRelaxationTime_le_of_weight_ratio (w₂ := scaledHoleWeight wStar) hlam
    (scaledHoleWeight_pos (idealHoleWeight_pos hlam)) (by norm_num : (1 : ℝ) ≤ 2) hsc).trans_eq
    (by norm_num)
end RoughRelax
end Papers.arxiv_2608_26599
