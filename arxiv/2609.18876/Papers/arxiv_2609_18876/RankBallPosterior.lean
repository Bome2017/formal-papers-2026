module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alejandro Cohen, Rafael G. L. D'Oliveira, and Alex Sprintson, "Low-Rank Masking for Single-Server
Matrix Multiplication", arXiv:2609.18876 (v1), https://arxiv.org/abs/2609.18876v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.LinearAlgebra.RankEnumeration

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Privacy Within Rank Balls and Posterior Distributions for Low-Rank Masking

This module formalizes Section 2.2 ("Privacy within Rank Balls", Definition 1, Low-Rank Ball and
Low-Rank Factors mask sampling laws, rank-ball volume counts, and Theorem 2) of Cohen, D'Oliveira,
and Sprintson, *"Low-Rank Masking for Single-Server Matrix Multiplication"* (`arXiv:2609.18876v1`,
`main.tex`).

## Main declarations

-  `Papers.arxiv_2609_18876.rankDist`, `Papers.arxiv_2609_18876.rankBall`,
  `Papers.arxiv_2609_18876.card_rankBall_eq`:
  matrix rank distance $\mathrm{rank}(x - a)$, rank ball $\mathrm{Ball}_r(x)$ of radius $r$
  centered at $x$, and translation invariance of rank-ball cardinality.
- `Papers.arxiv_2609_18876.rankBallCount`, `Papers.arxiv_2609_18876.rankBallVolume`,
  `Papers.arxiv_2609_18876.rankBallVolume_eq_sum`: count $C_{d,e}(t)$ of rank-$t$ matrices and
  rank-ball
  volume $V_{d,e}(r) = \sum_{t=0}^r C_{d,e}(t)$.
- `Papers.arxiv_2609_18876.MaskSamplingMethod`, `Papers.arxiv_2609_18876.lowRankBallPMF`,
  `Papers.arxiv_2609_18876.lowRankFactorsPMF`, `Papers.arxiv_2609_18876.maskPMF`: the Low-Rank
  Ball and Low-Rank
  Factors mask distributions over finite fields and their support/evaluation API.
- `Papers.arxiv_2609_18876.singleUploadJointPMF`, `Papers.arxiv_2609_18876.pairUploadJointPMF`,
  `Papers.arxiv_2609_18876.pairFullViewPMF`: joint distributions of secret inputs and masked
  server views
  $X = A + R$, $(X, Y) = (A + R, B + S)$, and $(X, Y, X Y)$.
-  `Papers.arxiv_2609_18876.posterior_lowRankBall_single`,
  `Papers.arxiv_2609_18876.posterior_lowRankBall_pair`,
  `Papers.arxiv_2609_18876.posterior_lowRankBall_pair_fullView`: exact Bayesian posterior
  characterization
  for uniform rank-ball masks under arbitrary input priors, showing that observing $(X, Y)$ or the
  full view $(X, Y, X Y)$ restricts the prior to $\mathrm{Ball}_r(x) \times \mathrm{Ball}_r(y)$
  and normalizes.
- `Papers.arxiv_2609_18876.witnessE00`, `Papers.arxiv_2609_18876.witnessPrior`,
  `Papers.arxiv_2609_18876.witness_posterior_zero`,
  `Papers.arxiv_2609_18876.witness_posterior_one`,
  `Papers.arxiv_2609_18876.witness_posterior_e00`: concrete non-uniform prior witness on
  `Matrix (Fin 2) (Fin 2) (ZMod 2)` with `r = 1` and upload `x = 1`.

## Source correspondence

All labels below refer to `main.tex` (`arXiv:2609.18876v1`):
- Section 2.2:
  -  `\label{def:rankball}` (lines 111–113): `Papers.arxiv_2609_18876.rankDist`,
  `Papers.arxiv_2609_18876.rankBall`,
    `Papers.arxiv_2609_18876.card_rankBall_eq`.
  - Low-Rank Ball & Low-Rank Factors sampling laws (lines 115–116):
    `Papers.arxiv_2609_18876.MaskSamplingMethod`, `Papers.arxiv_2609_18876.lowRankBallPMF`,
    `Papers.arxiv_2609_18876.lowRankFactorsPMF`, `Papers.arxiv_2609_18876.maskPMF`,
    `Papers.arxiv_2609_18876.rank_le_of_mem_support_lowRankFactorsPMF`.
  - `\label{thm:posterior}` (lines 119–125, proof lines 222–224):
    `Papers.arxiv_2609_18876.singleUploadJointPMF`,
    `Papers.arxiv_2609_18876.posterior_lowRankBall_single`,
    `Papers.arxiv_2609_18876.pairUploadJointPMF`,
    `Papers.arxiv_2609_18876.posterior_lowRankBall_pair`,
    `Papers.arxiv_2609_18876.pairFullViewPMF`,
    `Papers.arxiv_2609_18876.posterior_lowRankBall_pair_fullView`.
-  Section 3 (lines 227–228): `Papers.arxiv_2609_18876.rankBallCount`,
  `Papers.arxiv_2609_18876.rankBallVolume`,
  `Papers.arxiv_2609_18876.rankBallVolume_eq_sum`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_18876

@[expose] public section

open scoped BigOperators ENNReal

/-! ### Section 1: Rank Distance, Rank Balls, and Volume Counts -/

section RankBall

/-- The rank distance between matrices $a, x \in F^{d \times e}$ is $\mathrm{rank}(x - a)$. -/
noncomputable def rankDist {d e : ℕ} {F : Type*} [Field F]
    (a x : Matrix (Fin d) (Fin e) F) : ℕ :=
  (x - a).rank

/-- Definitional unfolding of `rankDist`. -/
theorem rankDist_def {d e : ℕ} {F : Type*} [Field F]
    (a x : Matrix (Fin d) (Fin e) F) :
    rankDist a x = (x - a).rank := rfl

/-- The rank distance from a matrix to itself is zero. -/
@[simp, grind =]
theorem rankDist_self {d e : ℕ} {F : Type*} [Field F]
    (x : Matrix (Fin d) (Fin e) F) :
    rankDist x x = 0 := by
  rw [rankDist_def, sub_self, Matrix.rank_zero]

/-- The rank distance between $a$ and $x$ vanishes if and only if $a = x$. -/
@[simp, grind =]
theorem rankDist_eq_zero_iff {d e : ℕ} {F : Type*} [Field F]
    (a x : Matrix (Fin d) (Fin e) F) :
    rankDist a x = 0 ↔ a = x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rankDist_self a⟩
  rw [rankDist_def] at h
  obtain ⟨L, R, hLR⟩ := (x - a).exists_eq_mul_fin_rank
  have hzero : x - a = 0 := by
    rw [hLR]
    ext i j
    simp [Matrix.mul_apply, h]
  exact (sub_eq_zero.mp hzero).symm

/-- Rank distance is symmetric: $\mathrm{rank}(x - a) = \mathrm{rank}(a - x)$. -/
theorem rankDist_comm {d e : ℕ} {F : Type*} [Field F]
    (a x : Matrix (Fin d) (Fin e) F) :
    rankDist a x = rankDist x a := by
  rw [rankDist_def, rankDist_def, ← neg_sub x a, Matrix.rank_neg]

/-- The rank ball $\mathrm{Ball}_r(x) = \{a \in F^{d \times e} : \mathrm{rank}(x - a) \le r\}$
of radius $r$ centered at $x$. -/
noncomputable def rankBall (d e : ℕ) (F : Type*) [Field F] [Fintype F] (r : ℕ)
    (x : Matrix (Fin d) (Fin e) F) : Finset (Matrix (Fin d) (Fin e) F) := by
  classical
  exact Finset.univ.filter (fun a ↦ (x - a).rank ≤ r)

/-- Definitional unfolding of `rankBall`. -/
theorem rankBall_def (d e : ℕ) (F : Type*) [Field F] [Fintype F] (r : ℕ)
    (x : Matrix (Fin d) (Fin e) F) :
    rankBall d e F r x = by classical exact Finset.univ.filter (fun a ↦ (x - a).rank ≤ r) :=
  rfl

/-- Membership in `rankBall d e F r x` holds if and only if `(x - a).rank ≤ r`. -/
@[simp, grind =]
theorem mem_rankBall {d e : ℕ} {F : Type*} [Field F] [Fintype F] {r : ℕ}
    {x a : Matrix (Fin d) (Fin e) F} :
    a ∈ rankBall d e F r x ↔ (x - a).rank ≤ r := by
  classical
  simp [rankBall_def]

/-- The zero matrix belongs to the origin-centered rank ball `rankBall d e F r 0` for any `r`. -/
theorem zero_mem_rankBall_zero (d e : ℕ) (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    (0 : Matrix (Fin d) (Fin e) F) ∈ rankBall d e F r 0 := by
  rw [mem_rankBall, sub_zero, Matrix.rank_zero]
  exact Nat.zero_le r

/-- Every origin-centered rank ball `rankBall d e F r 0` is nonempty. -/
theorem rankBall_zero_nonempty (d e : ℕ) (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    (rankBall d e F r 0).Nonempty :=
  ⟨0, zero_mem_rankBall_zero d e F r⟩

/-- Every rank ball of radius $r$ has the same cardinality as the origin-centered rank ball
`rankBall d e F r 0`. -/
theorem card_rankBall_eq (d e : ℕ) (F : Type*) [Field F] [Fintype F] (r : ℕ)
    (x : Matrix (Fin d) (Fin e) F) :
    (rankBall d e F r x).card = (rankBall d e F r 0).card := by
  refine Finset.card_bij (fun a _ ↦ x - a) (fun a ha ↦ ?_)
    (fun _ _ _ _ h ↦ sub_right_inj.mp h) (fun b hb ↦ ?_)
  · rw [mem_rankBall, zero_sub, Matrix.rank_neg]
    exact mem_rankBall.mp ha
  · refine ⟨x - b, mem_rankBall.mpr ?_, sub_sub_cancel x b⟩
    rw [sub_sub_cancel]
    have hb0 := mem_rankBall.mp hb
    rwa [zero_sub, Matrix.rank_neg] at hb0

/-- The number $C_{d,e}(t)$ of $d \times e$ matrices over $F$ having rank equal to $t$. -/
noncomputable def rankBallCount (d e : ℕ) (F : Type*) [Field F] [Fintype F] (t : ℕ) : ℕ :=
  (Matrix.rankFinset (Fin d) (Fin e) F t).card

/-- Definitional unfolding of `rankBallCount`. -/
theorem rankBallCount_def (d e : ℕ) (F : Type*) [Field F] [Fintype F] (t : ℕ) :
    rankBallCount d e F t = (Matrix.rankFinset (Fin d) (Fin e) F t).card := rfl

/-- Exact product formula $C_{d,e}(t) = \prod_{j=0}^{t-1} \frac{(q^d - q^j)(q^e - q^j)}{q^t - q^j}$
for the number of $d \times e$ matrices over $F$ of rank $t$, where $q = |F|$. -/
theorem rankBallCount_eq_prod_rat (d e : ℕ) (F : Type*) [Field F] [Fintype F] (t : ℕ) :
    ((rankBallCount d e F t : ℕ) : ℚ) =
      ∏ j ∈ Finset.range t,
        (((Fintype.card F : ℚ) ^ d - (Fintype.card F : ℚ) ^ j) *
          ((Fintype.card F : ℚ) ^ e - (Fintype.card F : ℚ) ^ j)) /
        ((Fintype.card F : ℚ) ^ t - (Fintype.card F : ℚ) ^ j) :=
  Matrix.card_rankFinset_fin_rect_eq_prod_rat d e t

/-- The volume $V_{d,e}(r) = |\mathrm{Ball}_r(0)|$ of the rank ball of radius $r$ in
$F^{d \times e}$. -/
noncomputable def rankBallVolume (d e : ℕ) (F : Type*) [Field F] [Fintype F] (r : ℕ) : ℕ :=
  (rankBall d e F r 0).card

/-- Definitional unfolding of `rankBallVolume`. -/
theorem rankBallVolume_def (d e : ℕ) (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    rankBallVolume d e F r = (rankBall d e F r 0).card := rfl

/-- The rank-ball volume $V_{d,e}(r)$ is strictly positive for all $r \ge 0$. -/
theorem rankBallVolume_pos (d e : ℕ) (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    0 < rankBallVolume d e F r := by
  rw [rankBallVolume_def, Finset.card_pos]
  exact rankBall_zero_nonempty d e F r

/-- The rank-ball volume decomposes by rank as $V_{d,e}(r) = \sum_{t=0}^r C_{d,e}(t)$. -/
theorem rankBallVolume_eq_sum (d e : ℕ) (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    rankBallVolume d e F r = ∑ t ∈ Finset.range (r + 1), rankBallCount d e F t := by
  classical
  rw [rankBallVolume_def]
  have hpart :
      (rankBall d e F r 0).card =
        ∑ t ∈ Finset.range (r + 1),
          ((rankBall d e F r 0).filter (fun A ↦ A.rank = t)).card := by
    refine Finset.card_eq_sum_card_fiberwise fun A hA ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    have hA0 := mem_rankBall.mp hA
    rwa [zero_sub, Matrix.rank_neg] at hA0
  refine hpart.trans (Finset.sum_congr rfl fun t ht ↦ ?_)
  rw [rankBallCount_def]
  congr 1
  ext A
  simp only [Finset.mem_filter, mem_rankBall, zero_sub, Matrix.rank_neg, Matrix.mem_rankFinset]
  have htr : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ htr, h⟩⟩

/-- For every $t \le r$, the rank-$t$ count satisfies $C_{d,e}(t) \le V_{d,e}(r)$. -/
theorem rankBallCount_le_rankBallVolume (d e : ℕ) (F : Type*) [Field F] [Fintype F]
    {t r : ℕ} (htr : t ≤ r) :
    rankBallCount d e F t ≤ rankBallVolume d e F r := by
  rw [rankBallVolume_eq_sum]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le htr))

end RankBall

/-! ### Section 2: Low-Rank Mask Sampling Laws -/

section MaskSampling

/-- Sampling method for additive low-rank masks: uniform over the rank ball (`lowRankBall`) or
product of independent uniform low-rank factors (`lowRankFactors`). -/
inductive MaskSamplingMethod : Type
  | lowRankBall
  | lowRankFactors
  deriving DecidableEq, Repr

/-- The Low-Rank Ball distribution: uniform probability mass function on `rankBall d e F r 0`. -/
noncomputable def lowRankBallPMF (d e : ℕ) (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    PMF (Matrix (Fin d) (Fin e) F) := by
  classical
  exact PMF.ofFinset
    (fun M ↦ if M ∈ rankBall d e F r 0 then ((rankBall d e F r 0).card : ℝ≥0∞)⁻¹ else 0)
    (rankBall d e F r 0)
    (by
      rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel
        (Nat.cast_ne_zero.mpr (rankBall_zero_nonempty d e F r).card_pos.ne')
        (ENNReal.natCast_ne_top _))
    (fun _ hM ↦ ite_eq_right hM)

/-- Definitional unfolding of `lowRankBallPMF`. -/
theorem lowRankBallPMF_def (d e : ℕ) (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    lowRankBallPMF d e F r =
      (by
        classical
        exact PMF.ofFinset
          (fun M ↦ if M ∈ rankBall d e F r 0 then ((rankBall d e F r 0).card : ℝ≥0∞)⁻¹ else 0)
          (rankBall d e F r 0)
          (by
            rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
            exact ENNReal.mul_inv_cancel
              (Nat.cast_ne_zero.mpr (rankBall_zero_nonempty d e F r).card_pos.ne')
              (ENNReal.natCast_ne_top _))
          (fun _ hM ↦ ite_eq_right hM)) := rfl

/-- Pointwise mass of `lowRankBallPMF d e F r`: equal to `(rankBallVolume d e F r)⁻¹` inside
`rankBall d e F r 0` and `0` outside. -/
@[simp, grind =]
theorem lowRankBallPMF_apply (d e : ℕ) (F : Type*) [Field F] [Fintype F] (r : ℕ)
    (M : Matrix (Fin d) (Fin e) F) :
    lowRankBallPMF d e F r M =
      (by
        classical
        exact if M ∈ rankBall d e F r 0 then (rankBallVolume d e F r : ℝ≥0∞)⁻¹ else 0) := by
  classical
  rw [lowRankBallPMF_def, PMF.ofFinset_apply, rankBallVolume_def]

/-- Evaluation of `lowRankBallPMF d e F r` on a difference `x - a`: constant
`(rankBallVolume d e F r)⁻¹` for `a ∈ rankBall d e F r x` and `0` otherwise. -/
theorem lowRankBallPMF_sub_eq (d e : ℕ) (F : Type*) [Field F] [Fintype F] (r : ℕ)
    (x a : Matrix (Fin d) (Fin e) F) :
    lowRankBallPMF d e F r (x - a) =
      (by
        classical
        exact if a ∈ rankBall d e F r x then (rankBallVolume d e F r : ℝ≥0∞)⁻¹ else 0) := by
  classical
  rw [lowRankBallPMF_apply]
  have hmem : x - a ∈ rankBall d e F r 0 ↔ a ∈ rankBall d e F r x := by
    rw [mem_rankBall, mem_rankBall, zero_sub, Matrix.rank_neg]
  by_cases ha : a ∈ rankBall d e F r x
  · rw [ite_eq_left (hmem.mpr ha), ite_eq_left ha]
  · rw [ite_eq_right (mt hmem.mp ha), ite_eq_right ha]

/-- The Low-Rank Factors distribution: distribution of `U * V` where
`U : Matrix (Fin d) (Fin r) F` and `V : Matrix (Fin r) (Fin e) F` are sampled independently and
uniformly. -/
noncomputable def lowRankFactorsPMF (d e : ℕ) (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    PMF (Matrix (Fin d) (Fin e) F) :=
  (PMF.uniformFintype (Matrix (Fin d) (Fin r) F × Matrix (Fin r) (Fin e) F)).map
    fun uv ↦ uv.1 * uv.2

/-- Definitional unfolding of `lowRankFactorsPMF`. -/
theorem lowRankFactorsPMF_def (d e : ℕ) (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    lowRankFactorsPMF d e F r =
      (PMF.uniformFintype (Matrix (Fin d) (Fin r) F × Matrix (Fin r) (Fin e) F)).map
        fun uv ↦ uv.1 * uv.2 := rfl

/-- Every matrix in the support of `lowRankFactorsPMF d e F r` has rank at most `r`. -/
theorem rank_le_of_mem_support_lowRankFactorsPMF (d e : ℕ) (F : Type*) [Field F] [Fintype F]
    (r : ℕ) {M : Matrix (Fin d) (Fin e) F} (hM : M ∈ (lowRankFactorsPMF d e F r).support) :
    M.rank ≤ r := by
  rw [lowRankFactorsPMF_def, PMF.mem_support_map_iff] at hM
  obtain ⟨⟨U, V⟩, _, rfl⟩ := hM
  exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_width U)

/-- Support characterization for `lowRankFactorsPMF d e F r`: every matrix of rank at most `r`
lies in the support, and conversely. -/
theorem mem_support_lowRankFactorsPMF_iff (d e : ℕ) (F : Type*) [Field F] [Fintype F]
    (r : ℕ) (M : Matrix (Fin d) (Fin e) F) :
    M ∈ (lowRankFactorsPMF d e F r).support ↔ M.rank ≤ r := by
  refine ⟨rank_le_of_mem_support_lowRankFactorsPMF d e F r, fun hM ↦ ?_⟩
  obtain ⟨U, V, rfl⟩ := M.exists_eq_mul_of_rank_le hM
  rw [lowRankFactorsPMF_def, PMF.mem_support_map_iff]
  exact ⟨(U, V), by simp, rfl⟩

/-- Mask probability mass function on `d × e` matrices over `F` with rank parameter `r` for a
given `MaskSamplingMethod`. -/
noncomputable def maskPMF (d e : ℕ) (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    MaskSamplingMethod → PMF (Matrix (Fin d) (Fin e) F)
  | .lowRankBall => lowRankBallPMF d e F r
  | .lowRankFactors => lowRankFactorsPMF d e F r

/-- Specialization of `maskPMF` to `.lowRankBall`. -/
@[simp, grind =]
theorem maskPMF_lowRankBall (d e : ℕ) (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    maskPMF d e F r .lowRankBall = lowRankBallPMF d e F r := rfl

/-- Specialization of `maskPMF` to `.lowRankFactors`. -/
@[simp, grind =]
theorem maskPMF_lowRankFactors (d e : ℕ) (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    maskPMF d e F r .lowRankFactors = lowRankFactorsPMF d e F r := rfl

end MaskSampling

/-! ### Section 3: Joint Upload Distributions and Bayesian Posterior Characterization -/

section Posterior

/-- Joint probability mass function of `(A, A + R)` for independent secret matrix `A ~ pA` and
additive mask `R ~ pR`. -/
noncomputable def singleUploadJointPMF {m n : ℕ} {F : Type*} [Add F]
    (pA pR : PMF (Matrix (Fin m) (Fin n) F)) :
    PMF (Matrix (Fin m) (Fin n) F × Matrix (Fin m) (Fin n) F) :=
  pA.bind fun a ↦ pR.map fun rMat ↦ (a, a + rMat)

/-- Definitional unfolding of `singleUploadJointPMF`. -/
theorem singleUploadJointPMF_def {m n : ℕ} {F : Type*} [Add F]
    (pA pR : PMF (Matrix (Fin m) (Fin n) F)) :
    singleUploadJointPMF pA pR = pA.bind fun a ↦ pR.map fun rMat ↦ (a, a + rMat) := rfl

/-- Pointwise mass of `singleUploadJointPMF pA pR` at `(a, x)` equals `pA a * pR (x - a)`. -/
@[simp, grind =]
theorem singleUploadJointPMF_apply {m n : ℕ} {F : Type*} [AddCommGroup F]
    (pA pR : PMF (Matrix (Fin m) (Fin n) F)) (a x : Matrix (Fin m) (Fin n) F) :
    singleUploadJointPMF pA pR (a, x) = pA a * pR (x - a) := by
  classical
  rw [singleUploadJointPMF_def, PMF.bind_apply]
  have hinner : ∀ a', (pR.map fun rMat ↦ (a', a' + rMat)) (a, x) =
      if a' = a then pR (x - a) else 0 := fun a' ↦ by
    rw [PMF.map_apply]
    by_cases ha' : a' = a
    · subst ha'
      rw [ite_eq_left rfl, tsum_eq_single (x - a')]
      · simp
      · intro rMat hrMat
        have hne : (a', x) ≠ (a', a' + rMat) := fun h ↦
          hrMat (eq_sub_iff_add_eq'.mpr (Prod.mk.inj h).2.symm)
        simp [hne]
    · rw [ite_eq_right ha']
      refine (tsum_congr fun rMat ↦ ?_).trans tsum_zero
      have hne : (a, x) ≠ (a', a' + rMat) := fun h ↦ ha' (Prod.mk.inj h).1.symm
      simp [hne]
  simp_rw [hinner]
  rw [tsum_eq_single a]
  · simp
  · intro a' ha'
    simp [ha']

/-- Joint probability mass function of `((A, B), (A + R, B + S))` for secret pair `(A, B) ~ pAB`
and independent additive masks `R ~ pR` and `S ~ pS`. -/
noncomputable def pairUploadJointPMF {m n p : ℕ} {F : Type*} [Add F]
    (pAB : PMF (Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin p) F))
    (pR : PMF (Matrix (Fin m) (Fin n) F))
    (pS : PMF (Matrix (Fin n) (Fin p) F)) :
    PMF ((Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin p) F) ×
      (Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin p) F)) :=
  pAB.bind fun ab ↦ pR.bind fun rMat ↦ pS.map fun sMat ↦
    (ab, (ab.1 + rMat, ab.2 + sMat))

/-- Definitional unfolding of `pairUploadJointPMF`. -/
theorem pairUploadJointPMF_def {m n p : ℕ} {F : Type*} [Add F]
    (pAB : PMF (Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin p) F))
    (pR : PMF (Matrix (Fin m) (Fin n) F))
    (pS : PMF (Matrix (Fin n) (Fin p) F)) :
    pairUploadJointPMF pAB pR pS =
      pAB.bind fun ab ↦ pR.bind fun rMat ↦ pS.map fun sMat ↦
        (ab, (ab.1 + rMat, ab.2 + sMat)) := rfl

/-- Pointwise mass of `pairUploadJointPMF pAB pR pS` at `((a, b), (x, y))` equals
`pAB (a, b) * pR (x - a) * pS (y - b)`. -/
@[simp, grind =]
theorem pairUploadJointPMF_apply {m n p : ℕ} {F : Type*} [AddCommGroup F]
    (pAB : PMF (Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin p) F))
    (pR : PMF (Matrix (Fin m) (Fin n) F))
    (pS : PMF (Matrix (Fin n) (Fin p) F))
    (a x : Matrix (Fin m) (Fin n) F) (b y : Matrix (Fin n) (Fin p) F) :
    pairUploadJointPMF pAB pR pS ((a, b), (x, y)) =
      pAB (a, b) * pR (x - a) * pS (y - b) := by
  classical
  rw [pairUploadJointPMF_def, PMF.bind_apply]
  have hmid : ∀ ab : Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin p) F,
      (pR.bind fun rMat ↦ pS.map fun sMat ↦ (ab, (ab.1 + rMat, ab.2 + sMat)))
        ((a, b), (x, y)) =
        if ab = (a, b) then pR (x - a) * pS (y - b) else 0 := fun ab ↦ by
    rw [PMF.bind_apply]
    by_cases hab : ab = (a, b)
    · subst hab
      rw [ite_eq_left rfl]
      have hinner : ∀ rMat,
          (pS.map fun sMat ↦ ((a, b), (a + rMat, b + sMat))) ((a, b), (x, y)) =
            if rMat = x - a then pS (y - b) else 0 := fun rMat ↦ by
        rw [PMF.map_apply]
        by_cases hr : rMat = x - a
        · subst hr
          rw [ite_eq_left rfl, tsum_eq_single (y - b)]
          · simp
          · intro sMat hsMat
            have hne : ((a, b), (x, y)) ≠ ((a, b), (x, b + sMat)) := fun h ↦
              hsMat (eq_sub_iff_add_eq'.mpr (Prod.mk.inj (Prod.mk.inj h).2).2.symm)
            rw [add_sub_cancel, ite_eq_right hne]
        · rw [ite_eq_right hr]
          refine (tsum_congr fun sMat ↦ ?_).trans tsum_zero
          have hne : ((a, b), (x, y)) ≠ ((a, b), (a + rMat, b + sMat)) := fun h ↦
            hr (eq_sub_iff_add_eq'.mpr (Prod.mk.inj (Prod.mk.inj h).2).1.symm)
          simp [hne]
      simp_rw [hinner]
      rw [tsum_eq_single (x - a)]
      · simp
      · intro rMat hrMat
        simp [hrMat]
    · rw [ite_eq_right hab]
      refine (tsum_congr fun rMat ↦ ?_).trans tsum_zero
      rw [PMF.map_apply, mul_eq_zero]
      right
      refine (tsum_congr fun sMat ↦ ?_).trans tsum_zero
      have hne : ((a, b), (x, y)) ≠ (ab, (ab.1 + rMat, ab.2 + sMat)) := fun h ↦
        hab (Prod.mk.inj h).1.symm
      simp [hne]
  simp_rw [hmid]
  rw [tsum_eq_single (a, b)]
  · simp [mul_assoc]
  · intro ab hab
    simp [hab]

/-- Joint probability mass function of `((A, B), (X, Y, X * Y))` for secret inputs `(A, B) ~ pAB`
and independent additive masks `R ~ pR`, `S ~ pS` with `X = A + R` and `Y = B + S`. -/
noncomputable def pairFullViewPMF {m n p : ℕ} {F : Type*} [AddCommMonoid F] [Mul F]
    (pAB : PMF (Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin p) F))
    (pR : PMF (Matrix (Fin m) (Fin n) F))
    (pS : PMF (Matrix (Fin n) (Fin p) F)) :
    PMF ((Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin p) F) ×
      (Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin p) F × Matrix (Fin m) (Fin p) F)) :=
  (pairUploadJointPMF pAB pR pS).map fun q ↦ (q.1, (q.2.1, q.2.2, q.2.1 * q.2.2))

/-- Definitional unfolding of `pairFullViewPMF`. -/
theorem pairFullViewPMF_def {m n p : ℕ} {F : Type*} [AddCommMonoid F] [Mul F]
    (pAB : PMF (Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin p) F))
    (pR : PMF (Matrix (Fin m) (Fin n) F))
    (pS : PMF (Matrix (Fin n) (Fin p) F)) :
    pairFullViewPMF pAB pR pS =
      (pairUploadJointPMF pAB pR pS).map fun q ↦ (q.1, (q.2.1, q.2.2, q.2.1 * q.2.2)) :=
  rfl

/-- Pointwise mass of `pairFullViewPMF pAB pR pS` at `((a, b), (x, y, z))`. -/
@[simp, grind =]
theorem pairFullViewPMF_apply {m n p : ℕ} {F : Type*} [Ring F]
    (pAB : PMF (Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin p) F))
    (pR : PMF (Matrix (Fin m) (Fin n) F))
    (pS : PMF (Matrix (Fin n) (Fin p) F))
    (a x : Matrix (Fin m) (Fin n) F) (b y : Matrix (Fin n) (Fin p) F)
    (z : Matrix (Fin m) (Fin p) F) :
    pairFullViewPMF pAB pR pS ((a, b), (x, y, z)) =
      (by
        classical
        exact if z = x * y then pAB (a, b) * pR (x - a) * pS (y - b) else 0) := by
  classical
  rw [pairFullViewPMF_def, PMF.map_apply]
  by_cases hz : z = x * y
  · subst hz
    rw [ite_eq_left rfl, tsum_eq_single ((a, b), (x, y))]
    · simp
    · intro q hq
      have hne : ((a, b), (x, y, x * y)) ≠ (q.1, (q.2.1, q.2.2, q.2.1 * q.2.2)) := by
        intro h
        apply hq
        have h1 := (Prod.mk.inj h).1
        have h21 := (Prod.mk.inj (Prod.mk.inj h).2).1
        have h22 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
        exact Prod.ext h1.symm (Prod.ext h21.symm h22.symm)
      simp [hne]
  · rw [ite_eq_right hz]
    refine (tsum_congr fun q ↦ ?_).trans tsum_zero
    have hne : ((a, b), (x, y, z)) ≠ (q.1, (q.2.1, q.2.2, q.2.1 * q.2.2)) := by
      intro h
      have h21 := (Prod.mk.inj (Prod.mk.inj h).2).1
      have h22 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
      have h23 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
      exact hz (h23.trans (congrArg₂ (· * ·) h21.symm h22.symm))
    simp [hne]

private lemma fiberCond_map_fst_apply_eq {α β : Type*} (π : PMF (α × β)) (y : β)
    (hy : π.map Prod.snd y ≠ 0) (a : α) :
    ((π.fiberCond Prod.snd y hy).map Prod.fst) a = π (a, y) / π.map Prod.snd y := by
  classical
  rw [PMF.map_apply, tsum_eq_single (a, y)]
  · rw [ite_eq_left rfl, PMF.fiberCond_apply, Set.indicator_of_mem (by simp),
      div_eq_mul_inv]
  · intro p hp
    by_cases hp1 : a = p.1
    · have hp2 : p.2 ≠ y := fun h ↦ hp (Prod.ext hp1.symm h)
      rw [ite_eq_left hp1, PMF.fiberCond_apply,
        Set.indicator_of_notMem (by simp [hp2]), zero_mul]
    · rw [ite_eq_right hp1]

private lemma map_snd_eq_sum_mul {α β : Type*} [Fintype α]
    (π : PMF (α × β)) (y : β) (w : α → ℝ≥0∞) (c : ℝ≥0∞)
    (hπ : ∀ a', π (a', y) = w a' * c) :
    π.map Prod.snd y = (∑ a', w a') * c := by
  classical
  rw [PMF.map_apply, _root_.tsum_prod', tsum_fintype]
  have hrow : ∀ a', (∑' b', if y = b' then π (a', b') else 0) = w a' * c := fun a' ↦ by
    rw [tsum_eq_single y]
    · rw [ite_eq_left rfl, hπ a']
    · intro b' hb'
      rw [ite_eq_right (Ne.symm hb')]
  simp_rw [hrow, Finset.sum_mul]

private lemma sum_toReal_pos_of_mul_ne_zero {α : Type*} [Fintype α]
    (w : α → ℝ≥0∞) (hw_top : ∀ a', w a' ≠ ⊤) (c : ℝ≥0∞)
    (hmul : (∑ a', w a') * c ≠ 0) :
    0 < ∑ a', (w a').toReal := by
  have hne : ∑ a', w a' ≠ 0 := left_ne_zero_of_mul hmul
  have htop : ∑ a', w a' ≠ ⊤ := ENNReal.sum_ne_top.mpr fun a' _ ↦ hw_top a'
  rw [← ENNReal.toReal_sum fun a' _ ↦ hw_top a']
  exact ENNReal.toReal_pos hne htop

private lemma fiberCond_map_fst_of_const_likelihood {α β : Type*} [Fintype α]
    (π : PMF (α × β)) (y : β) (hy : π.map Prod.snd y ≠ 0)
    (w : α → ℝ≥0∞) (c : ℝ≥0∞) (hc0 : c ≠ 0) (hc_top : c ≠ ⊤)
    (hπ : ∀ a', π (a', y) = w a' * c) (a : α) :
    ((π.fiberCond Prod.snd y hy).map Prod.fst) a = w a / ∑ a', w a' := by
  rw [fiberCond_map_fst_apply_eq π y hy a, hπ a, map_snd_eq_sum_mul π y w c hπ,
    ENNReal.mul_div_mul_right _ _ hc0 hc_top]

private lemma inv_rankBallVolume_ne_zero (d e : ℕ) (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    (rankBallVolume d e F r : ℝ≥0∞)⁻¹ ≠ 0 :=
  ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

private lemma inv_rankBallVolume_ne_top (d e : ℕ) (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    (rankBallVolume d e F r : ℝ≥0∞)⁻¹ ≠ ⊤ :=
  ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (rankBallVolume_pos d e F r).ne')

/-- **Theorem 2 (Single-matrix posterior in `ℝ≥0∞`)**: For any prior `pA` and independent
Low-Rank Ball mask `R`, and any upload `x` of positive probability, the posterior probability of
`A = a` given `X = x` equals `pA a / ∑ a' ∈ rankBall m n F r x, pA a'` for `a ∈ rankBall m n F r x`
and `0` otherwise. -/
theorem posterior_lowRankBall_single_ennreal {m n : ℕ} {F : Type*} [Field F] [Fintype F]
    (pA : PMF (Matrix (Fin m) (Fin n) F)) (r : ℕ) (x a : Matrix (Fin m) (Fin n) F)
    (hx : (singleUploadJointPMF pA (lowRankBallPMF m n F r)).map Prod.snd x ≠ 0) :
    ((singleUploadJointPMF pA (lowRankBallPMF m n F r)).fiberCond Prod.snd x hx).map
      Prod.fst a =
      (by
        classical
        exact (if a ∈ rankBall m n F r x then pA a else 0) /
          ∑ a' ∈ rankBall m n F r x, pA a') := by
  classical
  let w : Matrix (Fin m) (Fin n) F → ℝ≥0∞ := fun a' ↦
    if a' ∈ rankBall m n F r x then pA a' else 0
  have hπ : ∀ a', singleUploadJointPMF pA (lowRankBallPMF m n F r) (a', x) =
      w a' * (rankBallVolume m n F r : ℝ≥0∞)⁻¹ := fun a' ↦ by
    rw [singleUploadJointPMF_apply, lowRankBallPMF_sub_eq]
    dsimp only [w]
    split_ifs <;> simp
  have hcalc := fiberCond_map_fst_of_const_likelihood
    (singleUploadJointPMF pA (lowRankBallPMF m n F r)) x hx w
    (rankBallVolume m n F r : ℝ≥0∞)⁻¹
    (inv_rankBallVolume_ne_zero m n F r) (inv_rankBallVolume_ne_top m n F r) hπ a
  rw [hcalc]
  congr 1
  rw [← Finset.sum_filter, Finset.filter_univ_mem]

/-- **Theorem 2 (Single-matrix posterior in `ℝ`)**: For any prior `pA` and independent Low-Rank
Ball mask `R`, and any upload `x` of positive probability, the real-valued posterior probability of
`A = a` given `X = x` is `Pr[A = a] · 1{a ∈ Ball_r(x)} / Pr[A ∈ Ball_r(x)]`. -/
theorem posterior_lowRankBall_single {m n : ℕ} {F : Type*} [Field F] [Fintype F]
    (pA : PMF (Matrix (Fin m) (Fin n) F)) (r : ℕ) (x a : Matrix (Fin m) (Fin n) F)
    (hx : (singleUploadJointPMF pA (lowRankBallPMF m n F r)).map Prod.snd x ≠ 0) :
    (((singleUploadJointPMF pA (lowRankBallPMF m n F r)).fiberCond Prod.snd x hx).map
      Prod.fst a).toReal =
      (by
        classical
        exact (if a ∈ rankBall m n F r x then (pA a).toReal else 0) /
          ∑ a' ∈ rankBall m n F r x, (pA a').toReal) := by
  classical
  rw [posterior_lowRankBall_single_ennreal pA r x a hx, ENNReal.toReal_div,
    ENNReal.toReal_sum fun a' _ ↦ pA.apply_ne_top a']
  congr 1
  by_cases ha : a ∈ rankBall m n F r x
  · simp only [ite_eq_left ha]
  · simp only [ite_eq_right ha, ENNReal.toReal_zero]

/-- Whenever upload `x` has positive probability under `singleUploadJointPMF pA
(lowRankBallPMF m n F r)`, the prior mass `∑ a' ∈ rankBall m n F r x, (pA a').toReal` is
strictly positive. -/
theorem sum_toReal_rankBall_pos {m n : ℕ} {F : Type*} [Field F] [Fintype F]
    (pA : PMF (Matrix (Fin m) (Fin n) F)) (r : ℕ) (x : Matrix (Fin m) (Fin n) F)
    (hx : (singleUploadJointPMF pA (lowRankBallPMF m n F r)).map Prod.snd x ≠ 0) :
    0 < ∑ a' ∈ rankBall m n F r x, (pA a').toReal := by
  classical
  let w : Matrix (Fin m) (Fin n) F → ℝ≥0∞ := fun a' ↦
    if a' ∈ rankBall m n F r x then pA a' else 0
  have hπ : ∀ a', singleUploadJointPMF pA (lowRankBallPMF m n F r) (a', x) =
      w a' * (rankBallVolume m n F r : ℝ≥0∞)⁻¹ := fun a' ↦ by
    rw [singleUploadJointPMF_apply, lowRankBallPMF_sub_eq]
    dsimp only [w]
    split_ifs <;> simp
  have hpos := sum_toReal_pos_of_mul_ne_zero w
    (fun a' ↦ by
      dsimp only [w]
      split_ifs <;> [exact pA.apply_ne_top a'; exact ENNReal.zero_ne_top])
    (rankBallVolume m n F r : ℝ≥0∞)⁻¹
    (by rwa [← map_snd_eq_sum_mul _ x w _ hπ])
  have hsum : ∑ a', (w a').toReal = ∑ a' ∈ rankBall m n F r x, (pA a').toReal := by
    have hterm : ∀ a', (w a').toReal = if a' ∈ rankBall m n F r x then (pA a').toReal else 0 :=
      fun a' ↦ by dsimp only [w]; split_ifs <;> simp
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_univ_mem]
  rwa [← hsum]

/-- **Theorem 2 (Two-matrix upload posterior in `ℝ≥0∞`)**: For any joint prior `pAB` and
independent Low-Rank Ball masks `R, S`, and any upload pair `(x, y)` of positive joint probability,
the posterior of `(A, B)` given `(X, Y) = (x, y)` is the joint prior restricted to
`rankBall m n F r x × rankBall n p F r y` and normalized. -/
theorem posterior_lowRankBall_pair_ennreal {m n p : ℕ} {F : Type*} [Field F] [Fintype F]
    (pAB : PMF (Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin p) F)) (r : ℕ)
    (x a : Matrix (Fin m) (Fin n) F) (y b : Matrix (Fin n) (Fin p) F)
    (hxy : (pairUploadJointPMF pAB (lowRankBallPMF m n F r)
      (lowRankBallPMF n p F r)).map Prod.snd (x, y) ≠ 0) :
    ((pairUploadJointPMF pAB (lowRankBallPMF m n F r)
      (lowRankBallPMF n p F r)).fiberCond Prod.snd (x, y) hxy).map Prod.fst (a, b) =
      (by
        classical
        exact (if a ∈ rankBall m n F r x ∧ b ∈ rankBall n p F r y then pAB (a, b) else 0) /
          ∑ a' ∈ rankBall m n F r x, ∑ b' ∈ rankBall n p F r y, pAB (a', b')) := by
  classical
  let w : Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin p) F → ℝ≥0∞ := fun ab' ↦
    if ab'.1 ∈ rankBall m n F r x ∧ ab'.2 ∈ rankBall n p F r y then pAB ab' else 0
  let c : ℝ≥0∞ := (rankBallVolume m n F r : ℝ≥0∞)⁻¹ * (rankBallVolume n p F r : ℝ≥0∞)⁻¹
  have hc0 : c ≠ 0 :=
    mul_ne_zero (inv_rankBallVolume_ne_zero m n F r) (inv_rankBallVolume_ne_zero n p F r)
  have hc_top : c ≠ ⊤ :=
    ENNReal.mul_ne_top (inv_rankBallVolume_ne_top m n F r) (inv_rankBallVolume_ne_top n p F r)
  have hπ : ∀ ab',
      pairUploadJointPMF pAB (lowRankBallPMF m n F r) (lowRankBallPMF n p F r) (ab', (x, y)) =
        w ab' * c := fun ⟨a', b'⟩ ↦ by
    rw [pairUploadJointPMF_apply, lowRankBallPMF_sub_eq, lowRankBallPMF_sub_eq]
    dsimp only [w, c]
    split_ifs <;> first | tauto | simp [mul_assoc]
  have hcalc := fiberCond_map_fst_of_const_likelihood
    (pairUploadJointPMF pAB (lowRankBallPMF m n F r) (lowRankBallPMF n p F r))
    (x, y) hxy w c hc0 hc_top hπ (a, b)
  rw [hcalc]
  congr 1
  rw [Fintype.sum_prod_type]
  have hrow : ∀ a',
      (∑ b', w (a', b')) =
        if a' ∈ rankBall m n F r x then ∑ b' ∈ rankBall n p F r y, pAB (a', b') else 0 :=
    fun a' ↦ by
      by_cases ha' : a' ∈ rankBall m n F r x
      · rw [ite_eq_left ha']
        have hterm : ∀ b', w (a', b') = if b' ∈ rankBall n p F r y then pAB (a', b') else 0 :=
          fun b' ↦ by
            dsimp only [w]
            split_ifs <;> tauto
        simp_rw [hterm, ← Finset.sum_filter, Finset.filter_univ_mem]
      · rw [ite_eq_right ha']
        exact Finset.sum_eq_zero fun b' _ ↦ by
          dsimp only [w]
          split_ifs <;> tauto
  simp_rw [hrow, ← Finset.sum_filter, Finset.filter_univ_mem]

/-- **Theorem 2 (Two-matrix upload posterior in `ℝ`)**: For any joint prior `pAB` and
independent Low-Rank Ball masks `R, S`, and any upload pair `(x, y)` of positive joint probability,
the real-valued posterior probability of `(A, B) = (a, b)` given `(X, Y) = (x, y)` equals
`Pr[(A, B) = (a, b)] · 1{a ∈ Ball_r(x), b ∈ Ball_r(y)} / Pr[(A, B) ∈ Ball_r(x) × Ball_r(y)]`.
-/
theorem posterior_lowRankBall_pair {m n p : ℕ} {F : Type*} [Field F] [Fintype F]
    (pAB : PMF (Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin p) F)) (r : ℕ)
    (x a : Matrix (Fin m) (Fin n) F) (y b : Matrix (Fin n) (Fin p) F)
    (hxy : (pairUploadJointPMF pAB (lowRankBallPMF m n F r)
      (lowRankBallPMF n p F r)).map Prod.snd (x, y) ≠ 0) :
    (((pairUploadJointPMF pAB (lowRankBallPMF m n F r)
      (lowRankBallPMF n p F r)).fiberCond Prod.snd (x, y) hxy).map Prod.fst (a, b)).toReal =
      (by
        classical
        exact (if a ∈ rankBall m n F r x ∧ b ∈ rankBall n p F r y then
            (pAB (a, b)).toReal else 0) /
          ∑ a' ∈ rankBall m n F r x, ∑ b' ∈ rankBall n p F r y, (pAB (a', b')).toReal) := by
  classical
  rw [posterior_lowRankBall_pair_ennreal pAB r x a y b hxy, ENNReal.toReal_div,
    ENNReal.toReal_sum fun a' _ ↦ ENNReal.sum_ne_top.mpr fun b' _ ↦ pAB.apply_ne_top (a', b')]
  congr 1
  · by_cases hab : a ∈ rankBall m n F r x ∧ b ∈ rankBall n p F r y
    · simp only [ite_eq_left hab]
    · simp only [ite_eq_right hab, ENNReal.toReal_zero]
  · refine Finset.sum_congr rfl fun a' _ ↦ ?_
    exact ENNReal.toReal_sum fun b' _ ↦ pAB.apply_ne_top (a', b')

/-- The marginal probability of the full server view `(x, y, x * y)` equals the marginal joint
probability of the upload pair `(x, y)`. -/
theorem pairFullViewPMF_map_snd_apply {m n p : ℕ} {F : Type*} [Ring F]
    (pAB : PMF (Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin p) F))
    (pR : PMF (Matrix (Fin m) (Fin n) F))
    (pS : PMF (Matrix (Fin n) (Fin p) F))
    (x : Matrix (Fin m) (Fin n) F) (y : Matrix (Fin n) (Fin p) F) :
    (pairFullViewPMF pAB pR pS).map Prod.snd (x, y, x * y) =
      (pairUploadJointPMF pAB pR pS).map Prod.snd (x, y) := by
  classical
  rw [pairFullViewPMF_def, PMF.map_comp, PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun q ↦ ?_
  simp only [Function.comp_def]
  by_cases hq : (x, y) = q.2
  · rw [ite_eq_left hq]
    have hfull : (x, y, x * y) = (q.2.1, q.2.2, q.2.1 * q.2.2) := by
      have h1 : x = q.2.1 := (Prod.mk.inj hq).1
      have h2 : y = q.2.2 := (Prod.mk.inj hq).2
      rw [← h1, ← h2]
    rw [ite_eq_left hfull]
  · rw [ite_eq_right hq]
    have hfull : (x, y, x * y) ≠ (q.2.1, q.2.2, q.2.1 * q.2.2) := fun h ↦
      hq (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
    rw [ite_eq_right hfull]

/-- **Theorem 2 (Complete server view posterior in `ℝ≥0∞`)**: Observing the complete server view
`(X, Y, Z) = (x, y, x * y)` yields the exact same posterior on `(A, B)` as observing `(X, Y) =
(x, y)`. -/
theorem posterior_lowRankBall_pair_fullView_ennreal {m n p : ℕ} {F : Type*} [Field F] [Fintype F]
    (pAB : PMF (Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin p) F)) (r : ℕ)
    (x a : Matrix (Fin m) (Fin n) F) (y b : Matrix (Fin n) (Fin p) F)
    (hxyz : (pairFullViewPMF pAB (lowRankBallPMF m n F r)
      (lowRankBallPMF n p F r)).map Prod.snd (x, y, x * y) ≠ 0) :
    ((pairFullViewPMF pAB (lowRankBallPMF m n F r)
      (lowRankBallPMF n p F r)).fiberCond Prod.snd (x, y, x * y) hxyz).map Prod.fst (a, b) =
      (by
        classical
        exact (if a ∈ rankBall m n F r x ∧ b ∈ rankBall n p F r y then pAB (a, b) else 0) /
          ∑ a' ∈ rankBall m n F r x, ∑ b' ∈ rankBall n p F r y, pAB (a', b')) := by
  have hxy : (pairUploadJointPMF pAB (lowRankBallPMF m n F r)
      (lowRankBallPMF n p F r)).map Prod.snd (x, y) ≠ 0 := by
    rwa [← pairFullViewPMF_map_snd_apply]
  have heq :
      ((pairFullViewPMF pAB (lowRankBallPMF m n F r)
        (lowRankBallPMF n p F r)).fiberCond Prod.snd (x, y, x * y) hxyz).map Prod.fst (a, b) =
      ((pairUploadJointPMF pAB (lowRankBallPMF m n F r)
        (lowRankBallPMF n p F r)).fiberCond Prod.snd (x, y) hxy).map Prod.fst (a, b) := by
    rw [fiberCond_map_fst_apply_eq, fiberCond_map_fst_apply_eq, pairFullViewPMF_apply,
      ite_eq_left rfl, pairUploadJointPMF_apply, pairFullViewPMF_map_snd_apply]
  rw [heq]
  exact posterior_lowRankBall_pair_ennreal pAB r x a y b hxy

/-- **Theorem 2 (Complete server view posterior in `ℝ`)**: For any joint prior `pAB` and
independent Low-Rank Ball masks `R, S`, and any uploads `(x, y)` of positive joint probability, the
real-valued posterior probability of `(A, B) = (a, b)` given the complete server view
`(X, Y, Z) = (x, y, x * y)` equals
`Pr[(A, B) = (a, b)] · 1{a ∈ Ball_r(x), b ∈ Ball_r(y)} / Pr[(A, B) ∈ Ball_r(x) × Ball_r(y)]`.
-/
theorem posterior_lowRankBall_pair_fullView {m n p : ℕ} {F : Type*} [Field F] [Fintype F]
    (pAB : PMF (Matrix (Fin m) (Fin n) F × Matrix (Fin n) (Fin p) F)) (r : ℕ)
    (x a : Matrix (Fin m) (Fin n) F) (y b : Matrix (Fin n) (Fin p) F)
    (hxyz : (pairFullViewPMF pAB (lowRankBallPMF m n F r)
      (lowRankBallPMF n p F r)).map Prod.snd (x, y, x * y) ≠ 0) :
    (((pairFullViewPMF pAB (lowRankBallPMF m n F r)
      (lowRankBallPMF n p F r)).fiberCond Prod.snd (x, y, x * y) hxyz).map Prod.fst (a, b)).toReal =
      (by
        classical
        exact (if a ∈ rankBall m n F r x ∧ b ∈ rankBall n p F r y then
            (pAB (a, b)).toReal else 0) /
          ∑ a' ∈ rankBall m n F r x, ∑ b' ∈ rankBall n p F r y, (pAB (a', b')).toReal) := by
  have hxy : (pairUploadJointPMF pAB (lowRankBallPMF m n F r)
      (lowRankBallPMF n p F r)).map Prod.snd (x, y) ≠ 0 := by
    rwa [← pairFullViewPMF_map_snd_apply]
  have heq :
      ((pairFullViewPMF pAB (lowRankBallPMF m n F r)
        (lowRankBallPMF n p F r)).fiberCond Prod.snd (x, y, x * y) hxyz).map Prod.fst (a, b) =
      ((pairUploadJointPMF pAB (lowRankBallPMF m n F r)
        (lowRankBallPMF n p F r)).fiberCond Prod.snd (x, y) hxy).map Prod.fst (a, b) := by
    rw [fiberCond_map_fst_apply_eq, fiberCond_map_fst_apply_eq, pairFullViewPMF_apply,
      ite_eq_left rfl, pairUploadJointPMF_apply, pairFullViewPMF_map_snd_apply]
  rw [heq]
  exact posterior_lowRankBall_pair pAB r x a y b hxy

end Posterior

/-! ### Section 4: Concrete Non-Uniform Posterior Witness over `ZMod 2` -/

section Witness

/-- Rank-one matrix unit $E_{00} \in \mathbb{F}_2^{2 \times 2}$ with $(0, 0)$-entry `1` and all
other entries `0`. -/
def witnessE00 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

private lemma witness_zero_ne_one :
    (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ 1 := by decide

private lemma witness_zero_ne_e00 :
    (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ witnessE00 := by decide

private lemma witness_one_ne_e00 :
    (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ witnessE00 := by decide

/-- Explicit non-uniform prior `pA` on `Matrix (Fin 2) (Fin 2) (ZMod 2)` assigning mass `1 / 2` to
`0`, `1 / 3` to `1`, and `1 / 6` to the rank-one matrix unit `E₀₀`. -/
noncomputable def witnessPrior : PMF (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  PMF.ofFinset
    (fun A ↦ if A = 0 then (2 : ℝ≥0∞)⁻¹
      else if A = 1 then (3 : ℝ≥0∞)⁻¹
      else if A = witnessE00 then (6 : ℝ≥0∞)⁻¹
      else 0)
    {0, 1, witnessE00}
    (by
      rw [Finset.sum_insert (by simp [witness_zero_ne_e00]),
        Finset.sum_insert (by simp [witness_one_ne_e00]), Finset.sum_singleton]
      simp only [ite_eq_right witness_zero_ne_one.symm,
        ite_eq_right witness_zero_ne_e00.symm,
        ite_eq_right witness_one_ne_e00.symm]
      have h2 : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
      have h3 : (3 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
      have h6 : (6 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
      have hsum_real :
          ((2 : ℝ≥0∞)⁻¹ + ((3 : ℝ≥0∞)⁻¹ + (6 : ℝ≥0∞)⁻¹)).toReal = (1 : ℝ≥0∞).toReal := by
        rw [ENNReal.toReal_add h2 (ENNReal.add_ne_top.mpr ⟨h3, h6⟩),
          ENNReal.toReal_add h3 h6, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv]
        norm_num
      exact (ENNReal.toReal_eq_toReal_iff'
        (ENNReal.add_ne_top.mpr ⟨h2, ENNReal.add_ne_top.mpr ⟨h3, h6⟩⟩)
        ENNReal.one_ne_top).mp hsum_real)
    (fun _ hA ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hA
      simp [hA.1, hA.2.1, hA.2.2])

/-- Pointwise evaluation of `witnessPrior`. -/
@[simp]
theorem witnessPrior_apply (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    witnessPrior A =
      if A = 0 then (2 : ℝ≥0∞)⁻¹
      else if A = 1 then (3 : ℝ≥0∞)⁻¹
      else if A = witnessE00 then (6 : ℝ≥0∞)⁻¹
      else 0 := rfl

/-- `witnessPrior` assigns mass `1 / 2` to `0`. -/
theorem witnessPrior_apply_zero : witnessPrior 0 = (2 : ℝ≥0∞)⁻¹ := by
  simp

/-- `witnessPrior` assigns mass `1 / 3` to `1`. -/
theorem witnessPrior_apply_one : witnessPrior 1 = (3 : ℝ≥0∞)⁻¹ := by
  rw [witnessPrior_apply, ite_eq_right witness_zero_ne_one.symm, ite_eq_left rfl]

/-- `witnessPrior` assigns mass `1 / 6` to `E₀₀`. -/
theorem witnessPrior_apply_e00 : witnessPrior witnessE00 = (6 : ℝ≥0∞)⁻¹ := by
  rw [witnessPrior_apply, ite_eq_right witness_zero_ne_e00.symm,
    ite_eq_right witness_one_ne_e00.symm, ite_eq_left rfl]

/-- `witnessPrior` is non-uniform: `witnessPrior 0 ≠ witnessPrior 1`. -/
theorem witnessPrior_nonuniform : witnessPrior 0 ≠ witnessPrior 1 := by
  rw [witnessPrior_apply_zero, witnessPrior_apply_one]
  intro h
  have hreal := congrArg ENNReal.toReal h
  norm_num at hreal

private lemma witness_zero_notMem_ball :
    (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∉ rankBall 2 2 (ZMod 2) 1 1 := by
  rw [mem_rankBall, sub_zero, Matrix.rank_one, Fintype.card_fin]
  omega

private lemma witness_one_mem_ball :
    (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈ rankBall 2 2 (ZMod 2) 1 1 := by
  rw [mem_rankBall, sub_self, Matrix.rank_zero]
  omega

private lemma witness_e00_mem_ball :
    witnessE00 ∈ rankBall 2 2 (ZMod 2) 1 1 := by
  rw [mem_rankBall]
  have hvec : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) - witnessE00 =
      Matrix.vecMulVec ![0, 1] ![0, 1] := by
    decide
  rw [hvec]
  exact Matrix.rank_vecMulVec_le _ _

private lemma witness_prior_ball_sum :
    ∑ a' ∈ rankBall 2 2 (ZMod 2) 1 1, (witnessPrior a').toReal = (2 : ℝ)⁻¹ := by
  have hsub :
      ∑ a' ∈ ({1, witnessE00} : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2))),
          (witnessPrior a').toReal =
        ∑ a' ∈ rankBall 2 2 (ZMod 2) 1 1, (witnessPrior a').toReal := by
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ ↦ rfl)
    · intro a' ha'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
      rcases ha' with rfl | rfl
      · exact witness_one_mem_ball
      · exact witness_e00_mem_ball
    · intro a' ha'
      rw [Finset.mem_sdiff] at ha'
      rcases ha' with ⟨ha_ball, ha_not12⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha_not12
      rcases eq_or_ne a' 0 with rfl | ha0
      · exact absurd ha_ball witness_zero_notMem_ball
      · simp [ha0, ha_not12.1, ha_not12.2]
  rw [← hsub, Finset.sum_insert (by simp [witness_one_ne_e00]), Finset.sum_singleton,
    witnessPrior_apply_one, witnessPrior_apply_e00, ENNReal.toReal_inv, ENNReal.toReal_inv]
  norm_num

/-- Under `witnessPrior` and `r = 1`, the upload `x = 1` over `Matrix (Fin 2) (Fin 2) (ZMod 2)`
has strictly positive probability. -/
theorem witness_upload_ne_zero :
    (singleUploadJointPMF witnessPrior (lowRankBallPMF 2 2 (ZMod 2) 1)).map Prod.snd 1 ≠ 0 := by
  rw [← PMF.mem_support_iff, PMF.mem_support_map_iff]
  refine ⟨(1, 1), ?_, rfl⟩
  rw [PMF.mem_support_iff, singleUploadJointPMF_apply, witnessPrior_apply_one,
    lowRankBallPMF_sub_eq, ite_eq_left witness_one_mem_ball]
  exact mul_ne_zero (by simp) (inv_rankBallVolume_ne_zero 2 2 (ZMod 2) 1)

/-- Exact posterior evaluation for `witnessPrior` at `a = 0` (outside `rankBall 2 2 (ZMod 2) 1 1`):
the posterior vanishes. -/
theorem witness_posterior_zero :
    (((singleUploadJointPMF witnessPrior (lowRankBallPMF 2 2 (ZMod 2) 1)).fiberCond Prod.snd 1
      witness_upload_ne_zero).map Prod.fst 0).toReal = 0 := by
  rw [posterior_lowRankBall_single, ite_eq_right witness_zero_notMem_ball, zero_div]

/-- Exact posterior evaluation for `witnessPrior` at `a = 1` (inside `rankBall 2 2 (ZMod 2) 1 1`):
the posterior equals `(1 / 3) / (1 / 2) = 2 / 3`. -/
theorem witness_posterior_one :
    (((singleUploadJointPMF witnessPrior (lowRankBallPMF 2 2 (ZMod 2) 1)).fiberCond Prod.snd 1
      witness_upload_ne_zero).map Prod.fst 1).toReal = 2 / 3 := by
  rw [posterior_lowRankBall_single, ite_eq_left witness_one_mem_ball,
    witnessPrior_apply_one, witness_prior_ball_sum, ENNReal.toReal_inv]
  norm_num

/-- Exact posterior evaluation for `witnessPrior` at `a = E₀₀` (inside
`rankBall 2 2 (ZMod 2) 1 1`): the posterior equals `(1 / 6) / (1 / 2) = 1 / 3`. -/
theorem witness_posterior_e00 :
    (((singleUploadJointPMF witnessPrior (lowRankBallPMF 2 2 (ZMod 2) 1)).fiberCond Prod.snd 1
      witness_upload_ne_zero).map Prod.fst witnessE00).toReal = 1 / 3 := by
  rw [posterior_lowRankBall_single, ite_eq_left witness_e00_mem_ball,
    witnessPrior_apply_e00, witness_prior_ball_sum, ENNReal.toReal_inv]
  norm_num

end Witness

end

end Papers.arxiv_2609_18876
