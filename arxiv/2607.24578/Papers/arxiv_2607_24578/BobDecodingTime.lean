module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Abedi, Ahmed Badawy, Amr Mohamed,
   "Communication Security via Temporal Dependency", arXiv:2607.24578,
   https://arxiv.org/abs/2607.24578. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.24578/README.md.
-/

public import PaperLib.InformationTheory.Renyi.Entropy
public import Papers.arxiv_2607_24578.IntentionalInterference
public import Papers.arxiv_2607_24578.PacketInsertion
public import Papers.arxiv_2607_24578.RankFunctions
public import Papers.arxiv_2607_24578.RayleighOutage

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Factorization

/-!
# Bob's Full-Rank RLNC Decoding-Time Distribution and Matrix Rank Factorization

Formalizes the finite-field full-rank matrix factorization and gauge-fiber enumeration, the
genuine $T$-slot stochastic random linear network coding (RLNC) model for Bob's cumulative
decoding matrix, and the exact full-rank decoding-time probability identity
`toReal_bobSlotPMF_first_fullRank` for Mohsen Abedi, Ahmed Badawy, and Amr Mohamed,
*Communication Security via Temporal Dependency* (`arXiv:2607.24578v1`), proved under standard
Lean axioms. Infinite-series normalization, expectation additivity, and scaling-factor discrepancy
witnesses live in `Papers.arxiv-2607.24578.AsynchronizationSeries` and
`Papers.arxiv-2607.24578.AsynchronizationAnalysis`.

## Main declarations

* `exists_fullRank_factorization`, `natCard_fullColRank_matrix`, `natCard_fullRowRank_matrix`,
  `natCard_fullRank_sq_matrix`, `fullRankFactor_eq_mul_iff_existsUnique_unit`,
  `natCard_fullRank_factorization_fiber`, `toReal_uniformFintype_rank_eq`,
  `toReal_map_rank_uniformFintype`: full-rank matrix decomposition $B = C D$ over $\mathbb{F}_2$,
  exact factor counts, invertible $\mathrm{GL}_r(\mathbb{F}_2)$ gauge equivalence and fiber
  cardinality, and uniform matrix-rank probability $\Psi(m, N, r)$.
* `bernoulliBoolPMF`, `bobSlotPMF`, `bobReceivedSlots`, `bobRowSpaceUpTo`, `bobRankUpTo`,
  `bobRankUpTo_mono`, `bobRankUpTo_succ_le`, `first_fullRank_iff_prev_and_curr`: $T$-slot
  Bernoulli($P_{\mathrm{B}}$) packet reception and uniform $\mathbb{F}_2^N$ coding law,
  cumulative received row space and rank, monotonicity, unit-step rank increment bound, and
  first-passage characterization.
* `toReal_bobSlotPMF_rank_hit_and_count`, `toReal_bobSlotPMF_rank_hit`,
  `toReal_bobSlotPMF_first_fullRank`, `bobJointRankPmf_nonneg`, `bobAckTimePmf_nonneg`: exact
  joint and marginal finite-horizon decoding-time PMF identities and nonnegativity.

## Source correspondence

* Section IV, Theorem 1 (`\label{Lemma_Bob_Ack_time_pdf}`, `\label{eq:Bob_Ack_time_pdf}`,
  `\label{eq:defining_F1_F2}`, `\label{eq:Defining_F3}`) and Appendix A (`\label{Appendix_A}`,
  `\label{eq:Bob_Ack_fullrank_conditional}`, `\label{eq:rank_bob_N-1}`,
  `\label{eq:combination_M-1_from_T-1}`, `\label{eq:P_rank_r_in_matrix_m_by_N_appendix_A}`):
  `bobSlotPMF`, `bobRowSpaceUpTo`, `bobRankUpTo`, `first_fullRank_iff_prev_and_curr`,
  `toReal_bobSlotPMF_rank_hit_and_count`, `toReal_bobSlotPMF_rank_hit`,
  `toReal_bobSlotPMF_first_fullRank`.
* Appendix B (`\label{Appendix:rank_r_with_m_rows}`, `\label{eq:matrix_factorization}`,
  `\label{eq:number_of_full_rank_C}`, `\label{eq:number_of_full_rank_D}`,
  `\label{eq:matrix_factorization_duplications}`, `\label{eq:number_of_full_rank_Q}`,
  `\label{eq:P_rank_r_in_matrix_m_by_N}`): `exists_fullRank_factorization`,
  `natCard_fullColRank_matrix`, `natCard_fullRowRank_matrix`, `natCard_fullRank_sq_matrix`,
  `fullRankFactor_eq_mul_iff_existsUnique_unit`, `natCard_fullRank_factorization_fiber`,
  `toReal_uniformFintype_rank_eq`, `toReal_map_rank_uniformFintype`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_24578

open Finset Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Appendix B: Full-Rank Matrix Factorization, Gauge Fiber, and Uniform Rank PMF -/

section FullRankFactorization

/-- Every matrix $B \in \mathbb{F}_2^{m \times N}$ of rank $r$ factors as $B = C D$ where
$C \in \mathbb{F}_2^{m \times r}$ and $D \in \mathbb{F}_2^{r \times N}$ both have full rank $r$. -/
theorem exists_fullRank_factorization {m N r : ℕ} (B : Matrix (Fin m) (Fin N) (ZMod 2))
    (hB : B.rank = r) :
    ∃ (C : Matrix (Fin m) (Fin r) (ZMod 2)) (D : Matrix (Fin r) (Fin N) (ZMod 2)),
      C.rank = r ∧ D.rank = r ∧ B = C * D := by
  obtain ⟨L, R, hBLR⟩ := B.exists_eq_mul_fin_rank
  let e : Fin r ≃ Fin B.rank := finCongr hB.symm
  let C : Matrix (Fin m) (Fin r) (ZMod 2) := L.submatrix id e
  let D : Matrix (Fin r) (Fin N) (ZMod 2) := R.submatrix e id
  have hBCD : B = C * D := by simpa [C, D, Matrix.submatrix_mul_equiv] using hBLR
  have hCrank : C.rank = r := by
    simpa [Fintype.card_fin] using
      Matrix.rank_left_factor_eq (by simpa [Fintype.card_fin] using hB) hBCD
  have hDrank : D.rank = r := by
    rw [← Matrix.rank_mul_eq_right_of_rank_eq_card C D (by simpa [Fintype.card_fin] using hCrank),
      ← hBCD, hB]
  exact ⟨C, D, hCrank, hDrank, hBCD⟩

/-- Exact cardinality of full-row-rank matrices $D \in \mathbb{F}_2^{r \times N}$:
$\prod_{i=0}^{r-1} (2^N - 2^i)$ when $r \le N$, and $0$ when $N < r$. -/
theorem natCard_fullRowRank_matrix (r N : ℕ) :
    Nat.card { D : Matrix (Fin r) (Fin N) (ZMod 2) // D.rank = r } =
      if r ≤ N then ∏ i ∈ Finset.range r, (2 ^ N - 2 ^ i) else 0 := by
  rw [Matrix.natCard_rank_eq, ZMod.card, Fintype.card_fin, Fintype.card_fin]
  split_ifs with hr
  · rw [Matrix.rankCount_eq_qBinom_mul_prod, qBinom_self, one_mul]
  · rw [Matrix.rankCount_eq_zero_of_lt_right (Nat.lt_of_not_ge hr)]

/-- For $r \le N$, $|\{D \in \mathbb{F}_2^{r \times N} : \mathrm{rk}(D) = r\}| =
\prod_{i=0}^{r-1} (2^N - 2^i)$. -/
private lemma natCard_fullRowRank_matrix_of_le {r N : ℕ} (hr : r ≤ N) :
    Nat.card { D : Matrix (Fin r) (Fin N) (ZMod 2) // D.rank = r } =
      ∏ i ∈ Finset.range r, (2 ^ N - 2 ^ i) := by
  rw [natCard_fullRowRank_matrix, ite_eq_left hr]

/-- Exact cardinality of full-column-rank matrices $C \in \mathbb{F}_2^{m \times r}$:
$\prod_{i=0}^{r-1} (2^m - 2^i)$ when $r \le m$, and $0$ when $m < r$. -/
theorem natCard_fullColRank_matrix (m r : ℕ) :
    Nat.card { C : Matrix (Fin m) (Fin r) (ZMod 2) // C.rank = r } =
      if r ≤ m then ∏ i ∈ Finset.range r, (2 ^ m - 2 ^ i) else 0 := by
  let e : { C : Matrix (Fin m) (Fin r) (ZMod 2) // C.rank = r } ≃
      { D : Matrix (Fin r) (Fin m) (ZMod 2) // D.rank = r } :=
    { toFun := fun C ↦ ⟨C.1ᵀ, (Matrix.rank_transpose C.1).trans C.2⟩
      invFun := fun D ↦ ⟨D.1ᵀ, (Matrix.rank_transpose D.1).trans D.2⟩
      left_inv := fun C ↦ Subtype.ext (Matrix.transpose_transpose C.1)
      right_inv := fun D ↦ Subtype.ext (Matrix.transpose_transpose D.1) }
  rw [Nat.card_congr e, natCard_fullRowRank_matrix]

/-- For $r \le m$, $|\{C \in \mathbb{F}_2^{m \times r} : \mathrm{rk}(C) = r\}| =
\prod_{i=0}^{r-1} (2^m - 2^i)$. -/
private lemma natCard_fullColRank_matrix_of_le {m r : ℕ} (hr : r ≤ m) :
    Nat.card { C : Matrix (Fin m) (Fin r) (ZMod 2) // C.rank = r } =
      ∏ i ∈ Finset.range r, (2 ^ m - 2 ^ i) := by
  rw [natCard_fullColRank_matrix, ite_eq_left hr]

/-- For $m < r$, $|\{C \in \mathbb{F}_2^{m \times r} : \mathrm{rk}(C) = r\}| = 0$. -/
private lemma natCard_fullColRank_matrix_of_lt {m r : ℕ} (hm : m < r) :
    Nat.card { C : Matrix (Fin m) (Fin r) (ZMod 2) // C.rank = r } = 0 := by
  rw [natCard_fullColRank_matrix, ite_eq_right (Nat.not_le.mpr hm)]

/-- Exact cardinality of full-rank $r \times r$ binary matrices:
$|\{V \in \mathbb{F}_2^{r \times r} : \mathrm{rk}(V) = r\}| = \prod_{i=0}^{r-1} (2^r - 2^i)$. -/
theorem natCard_fullRank_sq_matrix (r : ℕ) :
    Nat.card { V : Matrix (Fin r) (Fin r) (ZMod 2) // V.rank = r } =
      ∏ i ∈ Finset.range r, (2 ^ r - 2 ^ i) :=
  natCard_fullRowRank_matrix_of_le le_rfl

private lemma rank_mul_unit_right {m r : ℕ} {C₀ : Matrix (Fin m) (Fin r) (ZMod 2)}
    (hC₀ : C₀.rank = r) (V : (Matrix (Fin r) (Fin r) (ZMod 2))ˣ) : (C₀ * V.1).rank = r := by
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnits_det_units V), hC₀]

private lemma rank_unit_mul_left {r N : ℕ} {D₀ : Matrix (Fin r) (Fin N) (ZMod 2)}
    (hD₀ : D₀.rank = r) (V : (Matrix (Fin r) (Fin r) (ZMod 2))ˣ) : (V.1 * D₀).rank = r := by
  rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnits_det_units V), hD₀]

/-- Gauge characterization of full-rank factorizations: for fixed $B = C_0 D_0$ with
$\mathrm{rk}(C_0) = \mathrm{rk}(D_0) = r$, a pair $(C, D)$ satisfies $C D = B$ iff
there exists a unique $V \in \mathrm{GL}_r(\mathbb{F}_2)$ with $C = C_0 V$ and $D = V^{-1} D_0$. -/
theorem fullRankFactor_eq_mul_iff_existsUnique_unit {m N r : ℕ}
    {B : Matrix (Fin m) (Fin N) (ZMod 2)}
    {C₀ C : Matrix (Fin m) (Fin r) (ZMod 2)} {D₀ D : Matrix (Fin r) (Fin N) (ZMod 2)}
    (hB : B = C₀ * D₀) (hC₀ : C₀.rank = r) (hD₀ : D₀.rank = r) :
    C * D = B ↔ ∃! V : (Matrix (Fin r) (Fin r) (ZMod 2))ˣ,
      C = C₀ * V.1 ∧ D = (V⁻¹).1 * D₀ := by
  have hBr : B.rank = Fintype.card (Fin r) := by
    rw [hB, Matrix.rank_mul_eq_right_of_rank_eq_card C₀ D₀
      (by simpa [Fintype.card_fin] using hC₀), hD₀, Fintype.card_fin]
  have hC₀inj : Function.Injective C₀.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective C₀).mp (by simpa [Fintype.card_fin] using hC₀)
  refine ⟨fun hCD ↦ ?_, fun ⟨V, ⟨hCV, hDV⟩, _⟩ ↦ ?_⟩
  · obtain ⟨V₀, hCV₀, hDV₀⟩ := Matrix.exists_unit_eq_mul_of_rank_factorization hBr hB hCD.symm
    exact ⟨V₀, ⟨hCV₀, hDV₀⟩, fun V ⟨hCV, _⟩ ↦ Units.ext
      (Matrix.mul_left_cancel_of_mulVec_injective hC₀inj (hCV.symm.trans hCV₀))⟩
  · rw [hCV, hDV, hB, Matrix.mul_assoc C₀, ← Matrix.mul_assoc V.1, Units.mul_inv, Matrix.one_mul]

/-- Every rank-$r$ matrix $B \in \mathbb{F}_2^{m \times N}$ has exactly
$\prod_{i=0}^{r-1} (2^r - 2^i)$ full-rank factorizations $B = C D$. -/
theorem natCard_fullRank_factorization_fiber {m N r : ℕ}
    {B : Matrix (Fin m) (Fin N) (ZMod 2)} (hB : B.rank = r) :
    Nat.card { p : { C : Matrix (Fin m) (Fin r) (ZMod 2) // C.rank = r } ×
        { D : Matrix (Fin r) (Fin N) (ZMod 2) // D.rank = r } // p.1.1 * p.2.1 = B } =
      ∏ i ∈ Finset.range r, (2 ^ r - 2 ^ i) := by
  obtain ⟨C₀, D₀, hC₀, hD₀, hBCD₀⟩ := exists_fullRank_factorization B hB
  have hC₀inj : Function.Injective C₀.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective C₀).mp (by simpa [Fintype.card_fin] using hC₀)
  let toFiber : (Matrix (Fin r) (Fin r) (ZMod 2))ˣ →
      { p : { C : Matrix (Fin m) (Fin r) (ZMod 2) // C.rank = r } ×
          { D : Matrix (Fin r) (Fin N) (ZMod 2) // D.rank = r } // p.1.1 * p.2.1 = B } :=
    fun V ↦ ⟨(⟨C₀ * V.1, rank_mul_unit_right hC₀ V⟩, ⟨(V⁻¹).1 * D₀, rank_unit_mul_left hD₀ V⁻¹⟩),
      by rw [hBCD₀, Matrix.mul_assoc C₀, ← Matrix.mul_assoc V.1, Units.mul_inv, Matrix.one_mul]⟩
  have hbij : Function.Bijective toFiber := by
    refine ⟨fun V₁ V₂ hEq ↦ Units.ext ?_, fun p ↦ ?_⟩
    · exact Matrix.mul_left_cancel_of_mulVec_injective hC₀inj (congrArg (fun q ↦ q.1.1.1) hEq)
    · obtain ⟨V, ⟨hCV, hDV⟩, _⟩ :=
        (fullRankFactor_eq_mul_iff_existsUnique_unit hBCD₀ hC₀ hD₀).mp p.2
      exact ⟨V, Subtype.ext (Prod.ext (Subtype.ext hCV.symm) (Subtype.ext hDV.symm))⟩
  let eUnit : (Matrix (Fin r) (Fin r) (ZMod 2))ˣ ≃
      { V : Matrix (Fin r) (Fin r) (ZMod 2) // V.rank = r } :=
    { toFun := fun V ↦ ⟨V.1, (rank_eq_iff_isUnit V.1).mpr V.isUnit⟩
      invFun := fun V ↦ ((rank_eq_iff_isUnit V.1).mp V.2).unit
      left_inv := fun _ ↦ Units.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Nat.card_congr (Equiv.ofBijective toFiber hbij), Nat.card_congr eUnit,
    natCard_fullRank_sq_matrix]

/-- Under `PMF.uniformFintype (Matrix (Fin m) (Fin N) (ZMod 2))`, the probability that a random
$m \times N$ binary matrix has rank $r$ equals `rankProbPsi m N r`. -/
theorem toReal_uniformFintype_rank_eq (m N r : ℕ) :
    ((PMF.uniformFintype (Matrix (Fin m) (Fin N) (ZMod 2))).toOuterMeasure
      { B | B.rank = r }).toReal = rankProbPsi m N r := by
  classical
  let X := Matrix (Fin m) (Fin N) (ZMod 2)
  have hcard : Fintype.card X = 2 ^ (m * N) := by
    change Fintype.card (Fin m → Fin N → ZMod 2) = 2 ^ (m * N)
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card,
      ← pow_mul, mul_comm]
  rw [PMF.toOuterMeasure_apply_fintype]
  have hsum : (∑ B : X, ({ B : X | B.rank = r } : Set X).indicator (PMF.uniformFintype X) B) =
      (Nat.card { B : X // B.rank = r } : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (m * N))⁻¹ := by
    simp_rw [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter,
      PMF.uniformFintype_apply, hcard, Nat.cast_pow, Nat.cast_ofNat, Finset.sum_const,
      nsmul_eq_mul]
    congr 1; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, ← rankCountPhi_eq_natCard_rank, rankProbPsi_def, mul_comm]

/-- Pushforward form of `toReal_uniformFintype_rank_eq`: mapping
`PMF.uniformFintype (Matrix (Fin m) (Fin N) (ZMod 2))` by `Matrix.rank` assigns probability
`rankProbPsi m N r` to `r`. -/
theorem toReal_map_rank_uniformFintype (m N r : ℕ) :
    (((PMF.uniformFintype (Matrix (Fin m) (Fin N) (ZMod 2))).map Matrix.rank) r).toReal =
      rankProbPsi m N r := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact toReal_uniformFintype_rank_eq m N r

end FullRankFactorization

/-! ### 2. Appendix A & Section IV Theorem 1: Genuine $T$-Slot Stochastic RLNC Model -/

section BobSlotModel

/-- Bernoulli($P_{\mathrm{B}}$) probability mass function on `Bool` for $P_{\mathrm{B}} \in [0, 1]$,
assigning mass $P_{\mathrm{B}}$ to `true` and $1 - P_{\mathrm{B}}$ to `false`. -/
def bernoulliBoolPMF (pB : ℝ) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal pB else ENNReal.ofReal (1 - pB)) (by
    simp [← ENNReal.ofReal_add hpB0 (sub_nonneg.mpr hpB1)])

/-- Definitional unfolding of `bernoulliBoolPMF`. -/
theorem bernoulliBoolPMF_def (pB : ℝ) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1) :
    bernoulliBoolPMF pB hpB0 hpB1 =
      PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal pB else ENNReal.ofReal (1 - pB)) (by
        simp [← ENNReal.ofReal_add hpB0 (sub_nonneg.mpr hpB1)]) := (rfl)

@[simp, grind =] theorem toReal_bernoulliBoolPMF_apply (pB : ℝ) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1)
    (b : Bool) : (bernoulliBoolPMF pB hpB0 hpB1 b).toReal = if b then pB else 1 - pB := by
  cases b <;> simp [bernoulliBoolPMF_def, hpB0, sub_nonneg.mpr hpB1]

/-- Finite $T$-slot joint probability mass function for Bob's packet receptions and uniform
$\mathbb{F}_2^N$ RLNC coding vectors: product of i.i.d. $\mathrm{Bern}(P_{\mathrm{B}})$ reception
indicators on `Fin T → Bool` and `PMF.uniformFintype (Matrix (Fin T) (Fin N) (ZMod 2))`. -/
def bobSlotPMF (N : ℕ) (pB : ℝ) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1) (T : ℕ) :
    PMF ((Fin T → Bool) × Matrix (Fin T) (Fin N) (ZMod 2)) :=
  (PMF.pi fun _ : Fin T ↦ bernoulliBoolPMF pB hpB0 hpB1).prod
    (PMF.uniformFintype (Matrix (Fin T) (Fin N) (ZMod 2)))

/-- Definitional unfolding of `bobSlotPMF`. -/
theorem bobSlotPMF_def (N : ℕ) (pB : ℝ) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1) (T : ℕ) :
    bobSlotPMF N pB hpB0 hpB1 T =
      (PMF.pi fun _ : Fin T ↦ bernoulliBoolPMF pB hpB0 hpB1).prod
        (PMF.uniformFintype (Matrix (Fin T) (Fin N) (ZMod 2))) := (rfl)

@[simp, grind =] theorem bobSlotPMF_apply (N : ℕ) (pB : ℝ) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1)
    (T : ℕ) (ω : (Fin T → Bool) × Matrix (Fin T) (Fin N) (ZMod 2)) :
    bobSlotPMF N pB hpB0 hpB1 T ω =
      (∏ s : Fin T, bernoulliBoolPMF pB hpB0 hpB1 (ω.1 s)) *
        PMF.uniformFintype (Matrix (Fin T) (Fin N) (ZMod 2)) ω.2 := by
  simp [bobSlotPMF_def, PMF.pi_apply]

/-- Subset of time slots in `{0, ..., t - 1}` successfully received by Bob (`ξ s = true`). -/
def bobReceivedSlots {T : ℕ} (ξ : Fin T → Bool) (t : ℕ) : Finset (Fin T) :=
  Finset.univ.filter fun s : Fin T ↦ (s : ℕ) < t ∧ ξ s = true

/-- Definitional unfolding of `bobReceivedSlots`. -/
theorem bobReceivedSlots_def {T : ℕ} (ξ : Fin T → Bool) (t : ℕ) :
    bobReceivedSlots ξ t = Finset.univ.filter fun s : Fin T ↦ (s : ℕ) < t ∧ ξ s = true := (rfl)

@[simp, grind =] theorem mem_bobReceivedSlots {T : ℕ} (ξ : Fin T → Bool) (t : ℕ) (s : Fin T) :
    s ∈ bobReceivedSlots ξ t ↔ (s : ℕ) < t ∧ ξ s = true := by
  simp [bobReceivedSlots_def]

/-- Bob's cumulative received coding-vector subspace up to `t` slots, spanned over $\mathbb{F}_2$
by `{ A s | (s : ℕ) < t ∧ ξ s = true }`. -/
def bobRowSpaceUpTo {T N : ℕ} (ξ : Fin T → Bool) (A : Matrix (Fin T) (Fin N) (ZMod 2))
    (t : ℕ) : Submodule (ZMod 2) (Fin N → ZMod 2) :=
  Submodule.span (ZMod 2) { v : Fin N → ZMod 2 | ∃ s : Fin T, (s : ℕ) < t ∧ ξ s = true ∧ A s = v }

/-- Definitional unfolding of `bobRowSpaceUpTo`. -/
theorem bobRowSpaceUpTo_def {T N : ℕ} (ξ : Fin T → Bool) (A : Matrix (Fin T) (Fin N) (ZMod 2))
    (t : ℕ) :
    bobRowSpaceUpTo ξ A t =
      Submodule.span (ZMod 2)
        { v : Fin N → ZMod 2 | ∃ s : Fin T, (s : ℕ) < t ∧ ξ s = true ∧ A s = v } := (rfl)

/-- Dimension `bobRankUpTo ξ A t` of Bob's received row space after `t` slots. -/
def bobRankUpTo {T N : ℕ} (ξ : Fin T → Bool) (A : Matrix (Fin T) (Fin N) (ZMod 2)) (t : ℕ) : ℕ :=
  Module.finrank (ZMod 2) (bobRowSpaceUpTo ξ A t)

/-- Definitional unfolding of `bobRankUpTo`. -/
theorem bobRankUpTo_def {T N : ℕ} (ξ : Fin T → Bool) (A : Matrix (Fin T) (Fin N) (ZMod 2))
    (t : ℕ) : bobRankUpTo ξ A t = Module.finrank (ZMod 2) (bobRowSpaceUpTo ξ A t) := (rfl)

/-- `bobRowSpaceUpTo ξ A t` coincides with the row space of the submatrix of received rows in
`bobReceivedSlots ξ t`. -/
theorem bobRowSpaceUpTo_eq_range_submatrix {T N : ℕ} (ξ : Fin T → Bool)
    (A : Matrix (Fin T) (Fin N) (ZMod 2)) (t : ℕ) :
    bobRowSpaceUpTo ξ A t = LinearMap.range
      ((A.submatrix (Subtype.val : bobReceivedSlots ξ t → Fin T) id).vecMulLinear) := by
  rw [bobRowSpaceUpTo_def]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨s, hs_lt, hs_xi, rfl⟩
    have hs : s ∈ bobReceivedSlots ξ t := (mem_bobReceivedSlots ξ t s).mpr ⟨hs_lt, hs_xi⟩
    exact ⟨Pi.single ⟨s, hs⟩ 1, by simp; rfl⟩
  · rintro _ ⟨u, rfl⟩
    have hsum : u ᵥ* A.submatrix (Subtype.val : bobReceivedSlots ξ t → Fin T) id =
        ∑ i : bobReceivedSlots ξ t, u i • A i.1 := by
      ext j; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [Matrix.vecMulLinear_apply, hsum]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ <| Submodule.subset_span <| by
      have hi := (mem_bobReceivedSlots ξ t i.1).mp i.2
      exact ⟨i.1, hi.1, hi.2, rfl⟩

/-- `bobRankUpTo ξ A t` equals the matrix rank of the submatrix of received rows up to slot `t`. -/
theorem bobRankUpTo_eq_submatrix_rank {T N : ℕ} (ξ : Fin T → Bool)
    (A : Matrix (Fin T) (Fin N) (ZMod 2)) (t : ℕ) :
    bobRankUpTo ξ A t =
      (A.submatrix (Subtype.val : bobReceivedSlots ξ t → Fin T) id).rank := by
  rw [bobRankUpTo_def, bobRowSpaceUpTo_eq_range_submatrix, Matrix.finrank_range_vecMulLinear]

@[simp, grind =] theorem bobRankUpTo_zero {T N : ℕ} (ξ : Fin T → Bool)
    (A : Matrix (Fin T) (Fin N) (ZMod 2)) : bobRankUpTo ξ A 0 = 0 := by
  have hempty : { v : Fin N → ZMod 2 | ∃ s : Fin T, (s : ℕ) < 0 ∧ ξ s = true ∧ A s = v } = ∅ := by
    ext v; simp
  rw [bobRankUpTo_def, bobRowSpaceUpTo_def, hempty, Submodule.span_empty, finrank_bot]

/-- `bobRankUpTo ξ A t` never exceeds the block width $N$. -/
theorem bobRankUpTo_le_width {T N : ℕ} (ξ : Fin T → Bool)
    (A : Matrix (Fin T) (Fin N) (ZMod 2)) (t : ℕ) : bobRankUpTo ξ A t ≤ N := by
  simpa [bobRankUpTo_def, Module.finrank_fin_fun] using
    Submodule.finrank_le (bobRowSpaceUpTo ξ A t)

/-- `bobRankUpTo ξ A t` never exceeds `(bobReceivedSlots ξ t).card`. -/
theorem bobRankUpTo_le_card_received {T N : ℕ} (ξ : Fin T → Bool)
    (A : Matrix (Fin T) (Fin N) (ZMod 2)) (t : ℕ) :
    bobRankUpTo ξ A t ≤ (bobReceivedSlots ξ t).card := by
  rw [bobRankUpTo_eq_submatrix_rank]
  exact (Matrix.rank_le_card_height _).trans_eq (Fintype.card_coe (bobReceivedSlots ξ t))

/-- Monotonicity of Bob's received row space in the slot horizon `s ≤ t`. -/
theorem bobRowSpaceUpTo_mono {T N : ℕ} (ξ : Fin T → Bool)
    (A : Matrix (Fin T) (Fin N) (ZMod 2)) {s t : ℕ} (hst : s ≤ t) :
    bobRowSpaceUpTo ξ A s ≤ bobRowSpaceUpTo ξ A t := by
  rw [bobRowSpaceUpTo_def, bobRowSpaceUpTo_def]
  exact Submodule.span_mono fun _ ⟨i, hi_lt, hi_xi, hA⟩ ↦ ⟨i, lt_of_lt_of_le hi_lt hst, hi_xi, hA⟩

/-- Monotonicity of Bob's cumulative rank `bobRankUpTo ξ A s ≤ bobRankUpTo ξ A t` for `s ≤ t`. -/
theorem bobRankUpTo_mono {T N : ℕ} (ξ : Fin T → Bool)
    (A : Matrix (Fin T) (Fin N) (ZMod 2)) {s t : ℕ} (hst : s ≤ t) :
    bobRankUpTo ξ A s ≤ bobRankUpTo ξ A t :=
  Submodule.finrank_mono (bobRowSpaceUpTo_mono ξ A hst)

private lemma finrank_sup_span_singleton_of_mem {N : ℕ}
    {U : Submodule (ZMod 2) (Fin N → ZMod 2)} {v : Fin N → ZMod 2} (hv : v ∈ U) :
    Module.finrank (ZMod 2)
      ((U ⊔ Submodule.span (ZMod 2) ({v} : Set (Fin N → ZMod 2))) :
        Submodule (ZMod 2) (Fin N → ZMod 2)) =
      Module.finrank (ZMod 2) U := by
  rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem v U).mpr hv)]

private lemma finrank_sup_span_singleton_of_notMem {N : ℕ}
    {U : Submodule (ZMod 2) (Fin N → ZMod 2)} {v : Fin N → ZMod 2} (hv : v ∉ U) :
    Module.finrank (ZMod 2)
      ((U ⊔ Submodule.span (ZMod 2) ({v} : Set (Fin N → ZMod 2))) :
        Submodule (ZMod 2) (Fin N → ZMod 2)) =
      Module.finrank (ZMod 2) U + 1 := by
  have hv0 : v ≠ 0 := fun h0 ↦ hv (h0 ▸ U.zero_mem)
  have hinf : U ⊓ Submodule.span (ZMod 2) ({v} : Set (Fin N → ZMod 2)) = ⊥ := by
    rw [eq_bot_iff]; intro w ⟨hwU, hwv⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwv
    rw [← hc] at hwU ⊢
    fin_cases c
    · change (0 : ZMod 2) • v = 0
      rw [zero_smul]
    · have hwU' : (1 : ZMod 2) • v ∈ U := hwU
      rw [one_smul] at hwU'
      exact False.elim (hv hwU')
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq U
    (Submodule.span (ZMod 2) ({v} : Set (Fin N → ZMod 2)))
  rwa [hinf, finrank_bot, add_zero, finrank_span_singleton hv0] at hmod

private lemma bobRowSpaceUpTo_succ_of_lt {T N : ℕ} (ξ : Fin T → Bool)
    (A : Matrix (Fin T) (Fin N) (ZMod 2)) {t : ℕ} (ht : t < T) :
    bobRowSpaceUpTo ξ A (t + 1) =
      if ξ ⟨t, ht⟩ = true then
        bobRowSpaceUpTo ξ A t ⊔ Submodule.span (ZMod 2) {A ⟨t, ht⟩}
      else bobRowSpaceUpTo ξ A t := by
  split_ifs with hxi
  · have hset : { v : Fin N → ZMod 2 | ∃ s : Fin T, (s : ℕ) < t + 1 ∧ ξ s = true ∧ A s = v } =
        { v : Fin N → ZMod 2 | ∃ s : Fin T, (s : ℕ) < t ∧ ξ s = true ∧ A s = v } ∪
          {A ⟨t, ht⟩} := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
      refine ⟨fun ⟨s, hs_lt, hs_xi, hA⟩ ↦ ?_, fun h ↦ h.elim
        (fun ⟨s, hs_lt, hs_xi, hA⟩ ↦ ⟨s, Nat.lt_succ_of_lt hs_lt, hs_xi, hA⟩)
        (fun hv ↦ ⟨⟨t, ht⟩, Nat.lt_succ_self t, hxi, hv.symm⟩)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs_lt with hlt | heq
      · exact .inl ⟨s, hlt, hs_xi, hA⟩
      · have hs_eq : s = ⟨t, ht⟩ := Fin.ext heq
        exact .inr (by rw [← hA, hs_eq])
    rw [bobRowSpaceUpTo_def, bobRowSpaceUpTo_def, hset, Submodule.span_union]
  · have hset : { v : Fin N → ZMod 2 | ∃ s : Fin T, (s : ℕ) < t + 1 ∧ ξ s = true ∧ A s = v } =
        { v : Fin N → ZMod 2 | ∃ s : Fin T, (s : ℕ) < t ∧ ξ s = true ∧ A s = v } := by
      ext v; simp only [Set.mem_ofPred_eq]
      refine ⟨fun ⟨s, hs_lt, hs_xi, hA⟩ ↦ ?_,
        fun ⟨s, hs_lt, hs_xi, hA⟩ ↦ ⟨s, Nat.lt_succ_of_lt hs_lt, hs_xi, hA⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs_lt with hlt | heq
      · exact ⟨s, hlt, hs_xi, hA⟩
      · have hs_eq : s = ⟨t, ht⟩ := Fin.ext heq
        exact False.elim (hxi (hs_eq ▸ hs_xi))
    rw [bobRowSpaceUpTo_def, bobRowSpaceUpTo_def, hset]

private lemma bobRankUpTo_succ_eq_add_one_or_self {T N : ℕ} (ξ : Fin T → Bool)
    (A : Matrix (Fin T) (Fin N) (ZMod 2)) {t : ℕ} (ht : t < T) :
    (ξ ⟨t, ht⟩ = true ∧ A ⟨t, ht⟩ ∉ bobRowSpaceUpTo ξ A t ∧
        bobRankUpTo ξ A (t + 1) = bobRankUpTo ξ A t + 1) ∨
      (¬ (ξ ⟨t, ht⟩ = true ∧ A ⟨t, ht⟩ ∉ bobRowSpaceUpTo ξ A t) ∧
        bobRankUpTo ξ A (t + 1) = bobRankUpTo ξ A t) := by
  by_cases hxi : ξ ⟨t, ht⟩ = true
  · by_cases hmem : A ⟨t, ht⟩ ∈ bobRowSpaceUpTo ξ A t
    · right
      refine ⟨fun h ↦ h.2 hmem, ?_⟩
      rw [bobRankUpTo_def, bobRankUpTo_def, bobRowSpaceUpTo_succ_of_lt ξ A ht, ite_eq_left hxi,
        finrank_sup_span_singleton_of_mem hmem]
    · left
      refine ⟨hxi, hmem, ?_⟩
      rw [bobRankUpTo_def, bobRankUpTo_def, bobRowSpaceUpTo_succ_of_lt ξ A ht, ite_eq_left hxi,
        finrank_sup_span_singleton_of_notMem hmem]
  · right
    refine ⟨fun h ↦ hxi h.1, ?_⟩
    rw [bobRankUpTo_def, bobRankUpTo_def, bobRowSpaceUpTo_succ_of_lt ξ A ht, ite_eq_right hxi]

/-- One-step increment bound: `bobRankUpTo ξ A (t + 1) ≤ bobRankUpTo ξ A t + 1` for all `t`. -/
theorem bobRankUpTo_succ_le {T N : ℕ} (ξ : Fin T → Bool)
    (A : Matrix (Fin T) (Fin N) (ZMod 2)) (t : ℕ) :
    bobRankUpTo ξ A (t + 1) ≤ bobRankUpTo ξ A t + 1 := by
  by_cases ht : t < T
  · rcases bobRankUpTo_succ_eq_add_one_or_self ξ A ht with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
  · have hsame : bobRowSpaceUpTo ξ A (t + 1) = bobRowSpaceUpTo ξ A t := by
      rw [bobRowSpaceUpTo_def, bobRowSpaceUpTo_def]; congr 1; ext v
      exact ⟨fun ⟨s, _, hs_xi, hA⟩ ↦ ⟨s, lt_of_lt_of_le s.2 (Nat.le_of_not_lt ht), hs_xi, hA⟩,
        fun ⟨s, hs_lt, hs_xi, hA⟩ ↦ ⟨s, Nat.lt_succ_of_lt hs_lt, hs_xi, hA⟩⟩
    rw [bobRankUpTo_def, bobRankUpTo_def, hsame]; omega

/-- First-passage characterization: for $1 \le N$ and $1 \le T$, Bob's cumulative rank first hits
$N$ at slot $T$ if and only if `bobRankUpTo ξ A (T - 1) = N - 1` and `bobRankUpTo ξ A T = N`. -/
theorem first_fullRank_iff_prev_and_curr {T N : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T)
    (ξ : Fin T → Bool) (A : Matrix (Fin T) (Fin N) (ZMod 2)) :
    ((∀ t < T, bobRankUpTo ξ A t < N) ∧ bobRankUpTo ξ A T = N) ↔
      (bobRankUpTo ξ A (T - 1) = N - 1 ∧ bobRankUpTo ξ A T = N) := by
  refine ⟨fun ⟨hprev, hcurr⟩ ↦ ⟨?_, hcurr⟩, fun ⟨hprev, hcurr⟩ ↦ ⟨fun t ht ↦ ?_, hcurr⟩⟩
  · have hlt : bobRankUpTo ξ A (T - 1) < N := hprev (T - 1) (Nat.sub_lt hT zero_lt_one)
    have hinc : bobRankUpTo ξ A T ≤ bobRankUpTo ξ A (T - 1) + 1 := by
      simpa [Nat.sub_add_cancel hT] using bobRankUpTo_succ_le ξ A (T - 1)
    omega
  · have hle : bobRankUpTo ξ A t ≤ bobRankUpTo ξ A (T - 1) :=
      bobRankUpTo_mono ξ A (Nat.le_sub_one_of_lt ht)
    omega

private lemma card_bobReceivedSlots_pred_eq {T : ℕ} (hT : 1 ≤ T) (ξ : Fin T → Bool) :
    (bobReceivedSlots ξ (T - 1)).card =
      (Finset.univ.filter fun i : Fin (T - 1) ↦ ξ ⟨i.1, by omega⟩ = true).card := by
  let emb : Fin (T - 1) ↪ Fin T :=
    ⟨fun i ↦ ⟨i.1, by omega⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hbij : (Finset.univ.filter fun i : Fin (T - 1) ↦ ξ ⟨i.1, by omega⟩ = true).map emb =
      bobReceivedSlots ξ (T - 1) := by
    ext s; simp only [emb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_bobReceivedSlots]
    exact ⟨fun ⟨i, hi, hEq⟩ ↦ ⟨hEq ▸ i.2, hEq ▸ hi⟩, fun ⟨hs, hxi⟩ ↦ ⟨⟨s.1, hs⟩, hxi, rfl⟩⟩
  rw [← hbij, Finset.card_map]

private lemma pmf_toOuterMeasure_le_one {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≤ 1 :=
  (p.toOuterMeasure_mono (Set.inter_subset_right.trans (Set.subset_univ _))).trans_eq
    ((p.toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _))

private lemma cond_uniformFintype_rank_hit {T N : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T)
    (ξ : Fin T → Bool) :
    ((PMF.uniformFintype (Matrix (Fin T) (Fin N) (ZMod 2))).toOuterMeasure
      { A | bobRankUpTo ξ A (T - 1) = N - 1 ∧ bobRankUpTo ξ A T = N }).toReal =
      if ξ ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩ = true then
        rankProbPsi (bobReceivedSlots ξ (T - 1)).card N (N - 1) / 2
      else 0 := by
  classical
  let last : Fin T := ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩
  have hlast_val : (last : ℕ) = T - 1 := rfl
  have hchar : ∀ A : Matrix (Fin T) (Fin N) (ZMod 2),
      (bobRankUpTo ξ A (T - 1) = N - 1 ∧ bobRankUpTo ξ A T = N) ↔
        (bobRankUpTo ξ A (T - 1) = N - 1 ∧ ξ last = true ∧
          A last ∉ bobRowSpaceUpTo ξ A (T - 1)) := by
    intro A
    rcases bobRankUpTo_succ_eq_add_one_or_self ξ A last.2 with
      ⟨hxi, hnot, hsucc⟩ | ⟨hnot, hsucc⟩
    · rw [hlast_val, Nat.sub_add_cancel hT] at hsucc
      exact ⟨fun ⟨h1, _⟩ ↦ ⟨h1, hxi, hnot⟩, fun ⟨h1, _, _⟩ ↦ ⟨h1, by omega⟩⟩
    · rw [hlast_val, Nat.sub_add_cancel hT] at hsucc
      exact ⟨fun ⟨h1, h2⟩ ↦ by omega, fun ⟨_, hxi, hmem⟩ ↦ False.elim (hnot ⟨hxi, hmem⟩)⟩
  split_ifs with hxi
  · let S : Finset (Fin T) := bobReceivedSlots ξ (T - 1)
    have hlast_notMem : last ∉ S := by simp [S, hlast_val]
    let Rest := { s : Fin T // s ∉ insert last S }
    let X₁ := Matrix S (Fin N) (ZMod 2)
    let X₂ := Rest → Fin N → ZMod 2
    let X₃ := Fin N → ZMod 2
    let splitEquiv : Matrix (Fin T) (Fin N) (ZMod 2) ≃ (X₁ × X₃) × X₂ :=
      { toFun := fun A ↦ ((Matrix.of fun i ↦ A i.1, A last), fun r ↦ A r.1)
        invFun := fun ⟨⟨B, v⟩, R⟩ ↦ Matrix.of fun s ↦
          if hsS : s ∈ S then B ⟨s, hsS⟩
          else if hsL : s = last then v
          else R ⟨s, by simp [hsS, hsL]⟩
        left_inv := fun A ↦ by
          ext s j; by_cases hsS : s ∈ S
          · simp [hsS]
          · by_cases hsL : s = last
            · subst hsL; simp [hsS]
            · simp [hsS, hsL]
        right_inv := fun ⟨⟨B, v⟩, R⟩ ↦ by
          refine Prod.ext (Prod.ext ?_ ?_) ?_
          · ext i j; simp [i.2]
          · ext j; simp [hlast_notMem]
          · ext r j
            have hrS : r.1 ∉ S := fun h ↦ r.2 (Finset.mem_insert_of_mem h)
            have hrL : r.1 ≠ last := by
              intro h; exact r.2 (by rw [h]; exact Finset.mem_insert_self last S)
            simp [hrS, hrL] }
    have htot_card : Fintype.card (Matrix (Fin T) (Fin N) (ZMod 2)) =
        (2 ^ (S.card * N) * 2 ^ N) * Fintype.card X₂ := by
      have hX₁ : Fintype.card X₁ = 2 ^ (S.card * N) := by
        change Fintype.card (S → Fin N → ZMod 2) = 2 ^ (S.card * N)
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
          Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card,
          ← pow_mul, mul_comm]
      have hX₃ : Fintype.card X₃ = 2 ^ N := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
      rw [Fintype.card_congr splitEquiv, Fintype.card_prod, Fintype.card_prod, hX₁, hX₃]
    have hgood_card :
        (Finset.univ.filter fun A : Matrix (Fin T) (Fin N) (ZMod 2) ↦
            bobRankUpTo ξ A (T - 1) = N - 1 ∧ bobRankUpTo ξ A T = N).card =
          (Nat.card { B : Matrix (Fin S.card) (Fin N) (ZMod 2) // B.rank = N - 1 } *
            2 ^ (N - 1)) * Fintype.card X₂ := by
      rw [← Fintype.card_subtype]
      have hev : ∀ A : Matrix (Fin T) (Fin N) (ZMod 2),
          (bobRankUpTo ξ A (T - 1) = N - 1 ∧ bobRankUpTo ξ A T = N) ↔
            ((splitEquiv A).1.1.rank = N - 1 ∧
              (splitEquiv A).1.2 ∉ LinearMap.range (splitEquiv A).1.1.vecMulLinear) := by
        intro A
        have hsubA : A.submatrix (Subtype.val : S → Fin T) id = (splitEquiv A).1.1 := rfl
        rw [hchar A, bobRankUpTo_eq_submatrix_rank, bobRowSpaceUpTo_eq_range_submatrix]
        change (A.submatrix (Subtype.val : S → Fin T) id).rank = N - 1 ∧ ξ last = true ∧
          A last ∉ LinearMap.range (A.submatrix (Subtype.val : S → Fin T) id).vecMulLinear ↔ _
        rw [hsubA]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hxi, h3⟩⟩
      let eSub : { A : Matrix (Fin T) (Fin N) (ZMod 2) //
          bobRankUpTo ξ A (T - 1) = N - 1 ∧ bobRankUpTo ξ A T = N } ≃
          { p : X₁ × X₃ // p.1.rank = N - 1 ∧ p.2 ∉ LinearMap.range p.1.vecMulLinear } × X₂ :=
        (Equiv.subtypeEquiv splitEquiv
          (p := fun A ↦ bobRankUpTo ξ A (T - 1) = N - 1 ∧ bobRankUpTo ξ A T = N)
          (q := fun q ↦ q.1.1.rank = N - 1 ∧ q.1.2 ∉ LinearMap.range q.1.1.vecMulLinear)
          hev).trans
          { toFun := fun ⟨⟨p, R⟩, hp⟩ ↦ (⟨p, hp⟩, R)
            invFun := fun ⟨⟨p, hp⟩, R⟩ ↦ ⟨(p, R), hp⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      let eSig : { p : X₁ × X₃ // p.1.rank = N - 1 ∧ p.2 ∉ LinearMap.range p.1.vecMulLinear } ≃
          (B : { B : X₁ // B.rank = N - 1 }) ×
            { v : X₃ // v ∉ LinearMap.range B.1.vecMulLinear } :=
        { toFun := fun ⟨⟨B, v⟩, hB, hv⟩ ↦ ⟨⟨B, hB⟩, ⟨v, hv⟩⟩
          invFun := fun ⟨⟨B, hB⟩, ⟨v, hv⟩⟩ ↦ ⟨(B, v), hB, hv⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr eSub, Fintype.card_prod, Fintype.card_congr eSig, Fintype.card_sigma]
      have hv_card : ∀ B : { B : X₁ // B.rank = N - 1 },
          Fintype.card { v : X₃ // v ∉ LinearMap.range B.1.vecMulLinear } = 2 ^ (N - 1) := by
        intro B; rw [Fintype.card_subtype_compl]
        have htot : Fintype.card X₃ = 2 ^ N := by
          rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
        have hfin : Module.finrank (ZMod 2) (LinearMap.range B.1.vecMulLinear) = N - 1 :=
          (Matrix.finrank_range_vecMulLinear B.1).trans B.2
        have hsub : Fintype.card (LinearMap.range B.1.vecMulLinear) = 2 ^ (N - 1) := by
          rw [Fintype.card_congr (Module.finBasisOfFinrankEq (ZMod 2) _ hfin).equivFun.toEquiv,
            Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
        have h2N : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ]
          omega
        rw [htot, hsub, h2N, Nat.add_sub_cancel]
      simp_rw [hv_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      congr 2
      let eS : Fin S.card ≃ S := (Finset.equivFin S).symm
      let eMat : { B : X₁ // B.rank = N - 1 } ≃
          { B : Matrix (Fin S.card) (Fin N) (ZMod 2) // B.rank = N - 1 } :=
        { toFun := fun B ↦ ⟨B.1.submatrix eS (Equiv.refl _),
            (Matrix.rank_submatrix B.1 eS (Equiv.refl _)).trans B.2⟩
          invFun := fun B ↦ ⟨B.1.submatrix eS.symm (Equiv.refl _),
            (Matrix.rank_submatrix B.1 eS.symm (Equiv.refl _)).trans B.2⟩
          left_inv := fun B ↦ by ext i j; simp
          right_inv := fun B ↦ by ext i j; simp }
      rw [Fintype.card_congr eMat, ← Nat.card_eq_fintype_card]
    rw [PMF.toOuterMeasure_apply_fintype]
    have hsum : (∑ A : Matrix (Fin T) (Fin N) (ZMod 2),
        ({ A | bobRankUpTo ξ A (T - 1) = N - 1 ∧ bobRankUpTo ξ A T = N } : Set _).indicator
          (PMF.uniformFintype _) A) =
        ((Finset.univ.filter fun A : Matrix (Fin T) (Fin N) (ZMod 2) ↦
            bobRankUpTo ξ A (T - 1) = N - 1 ∧ bobRankUpTo ξ A T = N).card : ℝ≥0∞) *
          (Fintype.card (Matrix (Fin T) (Fin N) (ZMod 2)) : ℝ≥0∞)⁻¹ := by
      simp_rw [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter,
        PMF.uniformFintype_apply, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, hgood_card, htot_card]
    have hX₂_ne : (Fintype.card X₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h2N : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ]
    push_cast
    rw [← rankCountPhi_eq_natCard_rank, rankProbPsi_def, h2N]
    field_simp [hX₂_ne]
    simp only [S]
    ring
  · have hempty : { A : Matrix (Fin T) (Fin N) (ZMod 2) |
        bobRankUpTo ξ A (T - 1) = N - 1 ∧ bobRankUpTo ξ A T = N } = ∅ := by
      ext A; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hA ↦ hxi ((hchar A).mp hA).2.1
    simp [hempty]

/-- Joint probability under `bobSlotPMF` that Bob's cumulative rank hits $N$ at slot $T$ with
`M - 1` prior received packets (`1 ≤ M`) equals `bobJointRankPmf N pB T M`. -/
theorem toReal_bobSlotPMF_rank_hit_and_count {N T M : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T) (hM : 1 ≤ M)
    {pB : ℝ} (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1) :
    ((bobSlotPMF N pB hpB0 hpB1 T).toOuterMeasure
      { ω | bobRankUpTo ω.1 ω.2 (T - 1) = N - 1 ∧ bobRankUpTo ω.1 ω.2 T = N ∧
        (bobReceivedSlots ω.1 (T - 1)).card + 1 = M }).toReal =
      bobJointRankPmf N pB T M := by
  classical
  let pXi := PMF.pi fun _ : Fin T ↦ bernoulliBoolPMF pB hpB0 hpB1
  let pMat := PMF.uniformFintype (Matrix (Fin T) (Fin N) (ZMod 2))
  let E : Set ((Fin T → Bool) × Matrix (Fin T) (Fin N) (ZMod 2)) :=
    { ω | bobRankUpTo ω.1 ω.2 (T - 1) = N - 1 ∧ bobRankUpTo ω.1 ω.2 T = N ∧
      (bobReceivedSlots ω.1 (T - 1)).card + 1 = M }
  have hprod : (bobSlotPMF N pB hpB0 hpB1 T).toOuterMeasure E =
      ∑ ξ : Fin T → Bool,
        if (bobReceivedSlots ξ (T - 1)).card + 1 = M then
          pXi ξ * pMat.toOuterMeasure
            { A | bobRankUpTo ξ A (T - 1) = N - 1 ∧ bobRankUpTo ξ A T = N }
        else 0 := by
    rw [bobSlotPMF_def, PMF.toOuterMeasure_apply_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    by_cases hcardM : (bobReceivedSlots ξ (T - 1)).card + 1 = M
    · rw [ite_eq_left hcardM, PMF.toOuterMeasure_apply_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      change E.indicator (pXi.prod pMat) (ξ, A) =
        pXi ξ * { A | bobRankUpTo ξ A (T - 1) = N - 1 ∧ bobRankUpTo ξ A T = N }.indicator pMat A
      by_cases hA : bobRankUpTo ξ A (T - 1) = N - 1 ∧ bobRankUpTo ξ A T = N
      · have hmem : (ξ, A) ∈ E := ⟨hA.1, hA.2, hcardM⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hA, PMF.prod_apply]
      · have hnot : (ξ, A) ∉ E := fun h ↦ hA ⟨h.1, h.2.1⟩
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hA, mul_zero]
    · rw [ite_eq_right hcardM]
      refine Finset.sum_eq_zero fun A _ ↦ ?_
      exact Set.indicator_of_notMem (fun (h : (ξ, A) ∈ E) ↦ hcardM h.2.2) _
  have hne_top : ∀ ξ : Fin T → Bool,
      (if (bobReceivedSlots ξ (T - 1)).card + 1 = M then
        pXi ξ * pMat.toOuterMeasure
          { A | bobRankUpTo ξ A (T - 1) = N - 1 ∧ bobRankUpTo ξ A T = N }
      else 0) ≠ ∞ := by
    intro ξ; split_ifs
    · exact ENNReal.mul_ne_top (pXi.apply_ne_top ξ)
        (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one pMat _))
    · exact ENNReal.zero_ne_top
  rw [hprod, ENNReal.toReal_sum fun ξ _ ↦ hne_top ξ]
  let last : Fin T := ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩
  have hlast_val : (last : ℕ) = T - 1 := rfl
  have hterm : ∀ ξ : Fin T → Bool,
      (if (bobReceivedSlots ξ (T - 1)).card + 1 = M then
        pXi ξ * pMat.toOuterMeasure
          { A | bobRankUpTo ξ A (T - 1) = N - 1 ∧ bobRankUpTo ξ A T = N }
      else 0).toReal =
      if ξ last = true ∧ (bobReceivedSlots ξ (T - 1)).card = M - 1 then
        (pXi ξ).toReal * (rankProbPsi (M - 1) N (N - 1) / 2)
      else 0 := by
    intro ξ
    have hm_iff : (bobReceivedSlots ξ (T - 1)).card + 1 = M ↔
        (bobReceivedSlots ξ (T - 1)).card = M - 1 := ⟨by omega, by omega⟩
    split_ifs with h1 h2 h2
    · rw [ENNReal.toReal_mul, cond_uniformFintype_rank_hit hN hT ξ, ite_eq_left h2.1, h2.2]
    · rw [ENNReal.toReal_mul, cond_uniformFintype_rank_hit hN hT ξ,
        ite_eq_right (fun hx ↦ h2 ⟨hx, hm_iff.mp h1⟩), mul_zero]
    · exact False.elim (h1 (hm_iff.mpr h2.2))
    · simp
  simp_rw [hterm, ← Finset.sum_filter]
  have hpXi_real : ∀ ξ : Fin T → Bool,
      ξ last = true ∧ (bobReceivedSlots ξ (T - 1)).card = M - 1 →
        (pXi ξ).toReal = pB ^ (M - 1) * (1 - pB) ^ ((T - 1) - (M - 1)) * pB := by
    intro ξ ⟨hlast, hcard⟩
    have hpi : (pXi ξ).toReal = ∏ s : Fin T, (bernoulliBoolPMF pB hpB0 hpB1 (ξ s)).toReal := by
      simp only [pXi, PMF.pi_apply]
      exact ENNReal.toReal_prod Finset.univ _
    let elast : Fin (T - 1) ⊕ Unit ≃ Fin T :=
      { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun _ ↦ last)
        invFun := fun s ↦ if hs : (s : ℕ) < T - 1 then Sum.inl ⟨s.1, hs⟩ else Sum.inr ()
        left_inv := fun x ↦ by cases x with | inl i => simp [i.2] | inr _ => simp [hlast_val]
        right_inv := fun s ↦ by
          by_cases hs : (s : ℕ) < T - 1
          · simp [hs]
          · have heq : s = last := Fin.ext (by omega)
            subst heq; simp [hlast_val] }
    rw [hpi, ← elast.prod_comp, Fintype.prod_sum_type, Finset.univ_unique (α := Unit),
      Finset.prod_singleton]
    have hlast_term :
        (bernoulliBoolPMF pB hpB0 hpB1 (ξ (elast (Sum.inr default)))).toReal = pB := by
      change (bernoulliBoolPMF pB hpB0 hpB1 (ξ last)).toReal = pB
      rw [hlast, toReal_bernoulliBoolPMF_apply, ite_eq_left rfl]
    rw [hlast_term]
    congr 1
    have hpre_eq : (∏ i : Fin (T - 1),
        (bernoulliBoolPMF pB hpB0 hpB1 (ξ (elast (Sum.inl i)))).toReal) =
        ∏ i : Fin (T - 1), if ξ ⟨i.1, by omega⟩ = true then pB else 1 - pB := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change (bernoulliBoolPMF pB hpB0 hpB1 (ξ ⟨i.1, by omega⟩)).toReal = _
      rw [toReal_bernoulliBoolPMF_apply]
    rw [hpre_eq, Finset.prod_ite]
    let Tset := Finset.univ.filter fun i : Fin (T - 1) ↦ ξ ⟨i.1, by omega⟩ = true
    let Fset := Finset.univ.filter fun i : Fin (T - 1) ↦ ¬ ξ ⟨i.1, by omega⟩ = true
    have hTcard : Tset.card = M - 1 :=
      (card_bobReceivedSlots_pred_eq hT ξ).symm.trans hcard
    have hFcard : Fset.card = (T - 1) - (M - 1) := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (T - 1)))) (fun i ↦ ξ ⟨i.1, by omega⟩ = true)
      rw [Finset.card_fin] at hpart
      change Tset.card + Fset.card = T - 1 at hpart
      omega
    simp only [Finset.prod_const]
    rw [hTcard, hFcard]
  have hcongr : ∀ ξ ∈ Finset.univ.filter
      (fun ξ : Fin T → Bool ↦ ξ last = true ∧ (bobReceivedSlots ξ (T - 1)).card = M - 1),
      (pXi ξ).toReal * (rankProbPsi (M - 1) N (N - 1) / 2) =
        pB ^ (M - 1) * (1 - pB) ^ ((T - 1) - (M - 1)) * pB *
          (rankProbPsi (M - 1) N (N - 1) / 2) :=
    fun ξ hξ ↦ by rw [hpXi_real ξ (Finset.mem_filter.mp hξ).2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hfilter_card :
      (Finset.univ.filter
        (fun ξ : Fin T → Bool ↦ ξ last = true ∧ (bobReceivedSlots ξ (T - 1)).card = M - 1)).card =
        (T - 1).choose (M - 1) := by
    let toSet :
        { ξ : Fin T → Bool // ξ last = true ∧ (bobReceivedSlots ξ (T - 1)).card = M - 1 } ≃
        ((Finset.univ : Finset (Fin (T - 1))).powersetCard (M - 1)) :=
      { toFun := fun ⟨ξ, _, hcard⟩ ↦
          ⟨Finset.univ.filter fun i : Fin (T - 1) ↦ ξ ⟨i.1, by omega⟩ = true,
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
              (card_bobReceivedSlots_pred_eq hT ξ).symm.trans hcard⟩⟩
        invFun := fun ⟨A, hA⟩ ↦
          let ξ : Fin T → Bool := fun s ↦
            if hs : (s : ℕ) < T - 1 then decide (⟨s.1, hs⟩ ∈ A) else true
          ⟨ξ, by simp [ξ, hlast_val], by
            rw [card_bobReceivedSlots_pred_eq hT ξ]
            have hA_eq :
                (Finset.univ.filter fun i : Fin (T - 1) ↦ ξ ⟨i.1, by omega⟩ = true) = A := by
              ext i; simp [ξ]
            rw [hA_eq, (Finset.mem_powersetCard.mp hA).2]⟩
        left_inv := fun ⟨ξ, hlast, _⟩ ↦ by
          ext s; by_cases hs : (s : ℕ) < T - 1
          · simp only [hs, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
            cases ξ s <;> simp
          · have heq : s = last := Fin.ext (by omega)
            subst heq; simp [hlast_val, hlast]
        right_inv := fun ⟨A, _⟩ ↦ by ext i; simp }
    rw [← Fintype.card_subtype, Fintype.card_congr toSet, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_fin]
  rw [hfilter_card, bobJointRankPmf_def]
  by_cases hMT : M ≤ T
  · have hsub : (T - 1) - (M - 1) = T - M := by omega
    rw [hsub]; ring
  · have hchoose : (T - 1).choose (M - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hchoose]

/-- Exact full-rank decoding-time PMF identity: for all $1 \le N$, $1 \le T$, and
$P_{\mathrm{B}} \in [0, 1]$, the probability under `bobSlotPMF N pB hpB0 hpB1 T` that Bob's
cumulative rank hits $N$ at slot $T$ from $N - 1$ at slot $T - 1$ equals `bobAckTimePmf N pB T`. -/
theorem toReal_bobSlotPMF_rank_hit {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T)
    {pB : ℝ} (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1) :
    ((bobSlotPMF N pB hpB0 hpB1 T).toOuterMeasure
      { ω | bobRankUpTo ω.1 ω.2 (T - 1) = N - 1 ∧ bobRankUpTo ω.1 ω.2 T = N }).toReal =
      bobAckTimePmf N pB T := by
  classical
  let μ := bobSlotPMF N pB hpB0 hpB1 T
  let E : Set ((Fin T → Bool) × Matrix (Fin T) (Fin N) (ZMod 2)) :=
    { ω | bobRankUpTo ω.1 ω.2 (T - 1) = N - 1 ∧ bobRankUpTo ω.1 ω.2 T = N }
  have hmem_Icc : ∀ ω ∈ E, (bobReceivedSlots ω.1 (T - 1)).card + 1 ∈ Finset.Icc N T := by
    intro ω hω
    rcases hω with ⟨hrk1, _⟩
    rw [Finset.mem_Icc]
    have h1 : N - 1 ≤ (bobReceivedSlots ω.1 (T - 1)).card :=
      hrk1 ▸ bobRankUpTo_le_card_received ω.1 ω.2 (T - 1)
    have h2 : (bobReceivedSlots ω.1 (T - 1)).card ≤ T - 1 := by
      rw [card_bobReceivedSlots_pred_eq hT ω.1]
      exact (Finset.card_le_univ _).trans_eq (Finset.card_fin _)
    omega
  let EM (M : ℕ) : Set ((Fin T → Bool) × Matrix (Fin T) (Fin N) (ZMod 2)) :=
    { ω | bobRankUpTo ω.1 ω.2 (T - 1) = N - 1 ∧ bobRankUpTo ω.1 ω.2 T = N ∧
      (bobReceivedSlots ω.1 (T - 1)).card + 1 = M }
  have hpart : μ.toOuterMeasure E = ∑ M ∈ Finset.Icc N T, μ.toOuterMeasure (EM M) := by
    simp_rw [PMF.toOuterMeasure_apply_fintype]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : ω ∈ E
    · have hM := hmem_Icc ω hω
      rw [Set.indicator_of_mem hω, Finset.sum_eq_single ((bobReceivedSlots ω.1 (T - 1)).card + 1)]
      · have hmemM : ω ∈ EM ((bobReceivedSlots ω.1 (T - 1)).card + 1) := ⟨hω.1, hω.2, rfl⟩
        exact (Set.indicator_of_mem hmemM (⇑μ)).symm
      · intro M _ hne
        exact Set.indicator_of_notMem (fun (hm : ω ∈ EM M) ↦ hne.symm hm.2.2) (⇑μ)
      · intro hnot; exact False.elim (hnot hM)
    · rw [Set.indicator_of_notMem hω]
      exact (Finset.sum_eq_zero fun M _ ↦
        Set.indicator_of_notMem (fun (hm : ω ∈ EM M) ↦ hω ⟨hm.1, hm.2.1⟩) (⇑μ)).symm
  have hne_top : ∀ M ∈ Finset.Icc N T, μ.toOuterMeasure (EM M) ≠ ∞ :=
    fun _ _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one μ _)
  rw [hpart, ENNReal.toReal_sum hne_top, bobAckTimePmf_def]
  by_cases hNT : N ≤ T
  · rw [ite_eq_left ⟨hN, hNT⟩]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    have hM1 : 1 ≤ M := le_trans hN (Finset.mem_Icc.mp hM).1
    rw [toReal_bobSlotPMF_rank_hit_and_count hN hT hM1 hpB0 hpB1,
      bobF1Exact_mul_bobF2_mul_bobF3 hM1]
  · rw [ite_eq_right (fun h ↦ hNT h.2), Finset.Icc_eq_empty hNT, Finset.sum_empty]

/-- First-passage form of `toReal_bobSlotPMF_rank_hit`: the probability under `bobSlotPMF` that
Bob's cumulative rank first reaches $N$ at slot $T$ equals `bobAckTimePmf N pB T`. -/
theorem toReal_bobSlotPMF_first_fullRank {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T)
    {pB : ℝ} (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1) :
    ((bobSlotPMF N pB hpB0 hpB1 T).toOuterMeasure
      { ω | (∀ t < T, bobRankUpTo ω.1 ω.2 t < N) ∧ bobRankUpTo ω.1 ω.2 T = N }).toReal =
      bobAckTimePmf N pB T := by
  have hset : { ω : (Fin T → Bool) × Matrix (Fin T) (Fin N) (ZMod 2) |
      (∀ t < T, bobRankUpTo ω.1 ω.2 t < N) ∧ bobRankUpTo ω.1 ω.2 T = N } =
      { ω | bobRankUpTo ω.1 ω.2 (T - 1) = N - 1 ∧ bobRankUpTo ω.1 ω.2 T = N } := by
    ext ω; exact first_fullRank_iff_prev_and_curr hN hT ω.1 ω.2
  rw [hset]
  exact toReal_bobSlotPMF_rank_hit hN hT hpB0 hpB1

/-- Nonnegativity of `bobJointRankPmf N pB T M` for $P_{\mathrm{B}} \in [0, 1]$. -/
theorem bobJointRankPmf_nonneg (N T M : ℕ) {pB : ℝ} (hpB : pB ∈ Set.Icc 0 1) :
    0 ≤ bobJointRankPmf N pB T M := by
  have h1pB : 0 ≤ 1 - pB := sub_nonneg.mpr hpB.2
  rw [bobJointRankPmf_def]
  exact mul_nonneg (mul_nonneg (rankProbPsi_nonneg _ _ _)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpB.1 _)) (pow_nonneg h1pB _)))
    (div_nonneg hpB.1 (by norm_num))

/-- Nonnegativity of `bobAckTimePmf N pB T` for $P_{\mathrm{B}} \in [0, 1]$. -/
theorem bobAckTimePmf_nonneg (N T : ℕ) {pB : ℝ} (hpB : pB ∈ Set.Icc 0 1) :
    0 ≤ bobAckTimePmf N pB T := by
  rw [bobAckTimePmf_def]
  split_ifs with h
  · refine Finset.sum_nonneg fun M hM ↦ ?_
    have hM1 : 1 ≤ M := le_trans h.1 (Finset.mem_Icc.mp hM).1
    rw [bobF1Exact_mul_bobF2_mul_bobF3 hM1]
    exact bobJointRankPmf_nonneg N T M hpB
  · exact le_rfl

end BobSlotModel

end Papers.arxiv_2607_24578

end
