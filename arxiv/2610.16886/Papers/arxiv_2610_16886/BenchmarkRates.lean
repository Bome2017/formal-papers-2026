module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ezra Greenberg, Nicolas Loizou,
   "Extragradient and Past Extragradient Methods for $(L_0,L_1)$-Lipschitz Variational
   Inequalities", arXiv:2610.16886, https://arxiv.org/abs/2610.16886v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16886.Examples
public import Papers.arxiv_2610_16886.LineSearch
public import Papers.arxiv_2610_16886.Monotone
public import Papers.arxiv_2610_16886.StronglyMonotone

/-!
# End-to-End Convergence Instantiations on Concrete Benchmark Variational Inequalities

End-to-end instantiations connecting the ergodic monotone convergence theorems, constrained linear
strongly monotone convergence theorems, unconstrained polynomial-in-distance complexity bounds, and
adaptive line-search guarantees (`EG-LS`, `PEG-LS`) to the concrete non-degenerate variational
inequality benchmark models of Section 4 and Appendix F under standard Lean axioms.

## Main declarations

- **Traffic equilibrium BPR network (`Figure 5`)**: `fig5_eg_monotone_convergence`,
  `fig5_peg_monotone_convergence`.
- **Planar quadratic disk problem**: `quadDisk_eg_stronglyMonotone_convergence`,
  `quadDisk_peg_stronglyMonotone_convergence`.
- **50-dimensional quartic min-max saddle-point problem**:
  `quartic_egLs_stronglyMonotone_convergence`, `quartic_pegLs_stronglyMonotone_convergence`.
- **Unconstrained shifted quartic-bilinear root-finding**:
  `unconstrained_quarticShift_eg_complexity`, `unconstrained_quarticShift_peg_complexity`.

## Source correspondence

Formalizes the end-to-end theoretical convergence guarantees invoked for the benchmark problems in
Section 4 (`\label{sec: Numerical Experiments}`, `main.tex:664-713`) and Appendix F
(`\label{app: experiment section}`, `main.tex:1925-2065`) of `arXiv:2610.16886v1`:
- BPR traffic network (`main.tex:688, 1925-2012`): `fig5_eg_monotone_convergence`,
  `fig5_peg_monotone_convergence`.
- Strongly monotone planar disk (`main.tex:693, 2014-2033`):
  `quadDisk_eg_stronglyMonotone_convergence`, `quadDisk_peg_stronglyMonotone_convergence`.
- Quartic min-max saddle-point problem (`main.tex:697-705, 2035-2065`):
  `quartic_egLs_stronglyMonotone_convergence`, `quartic_pegLs_stronglyMonotone_convergence`,
  `unconstrained_quarticShift_eg_complexity`, `unconstrained_quarticShift_peg_complexity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16886

open Finset GameTheory MonotoneOperator Set
open scoped RealInnerProductSpace

section BenchmarkInstantiations

private lemma nontrivial_quadDiskSet {c r : ℝ} (hr : 0 < r) :
    (quadDiskSet c r).Nontrivial := by
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c, c]
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c + r, c]
  refine ⟨p0, ?_, p1, ?_, ?_⟩
  · rw [mem_quadDiskSet_iff]; simp [p0, hr.le]
  · rw [mem_quadDiskSet_iff]
    have hsub : p1 - p0 = WithLp.toLp 2 ![r, 0] := by
      ext i; fin_cases i <;> simp [p0, p1]
    change ‖p1 - p0‖ ≤ r
    rw [hsub, PiLp.norm_eq_of_L2]
    simp [Fin.sum_univ_two, Real.sqrt_sq hr.le]
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [p0, p1] at h0
    linarith

/-- End-to-end $O(1/K)$ ergodic restricted-gap convergence of Extragradient on the 8-edge, 5-path
BPR traffic equilibrium network (`fig5BprOperator` on `fig5TrafficSet`, $\alpha = 3/4$,
$L_0 = 0$, $L_1 = 0.103$). -/
theorem fig5_eg_monotone_convergence {x0 : EuclideanSpace ℝ (Fin 8)} (hx0 : x0 ∈ fig5TrafficSet)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) {K : ℕ} (hK : 0 < K) :
    ∃ xStar, IsVariationalInequalitySol fig5TrafficSet fig5BprOperator xStar ∧
      ergodicAvg
          (egGamma fig5TrafficSet nonempty_fig5TrafficSet isCompact_fig5TrafficSet.isComplete
            convex_fig5TrafficSet (3 / 4) 0 (103 / 1000) ν fig5BprOperator x0)
          (egExtrap fig5TrafficSet nonempty_fig5TrafficSet isCompact_fig5TrafficSet.isComplete
            convex_fig5TrafficSet (3 / 4) 0 (103 / 1000) ν fig5BprOperator x0) K ∈
        egRestrictedSet fig5TrafficSet xStar x0 ν ∧
      restrictedGap fig5BprOperator (egRestrictedSet fig5TrafficSet xStar x0 ν)
          (ergodicAvg
            (egGamma fig5TrafficSet nonempty_fig5TrafficSet isCompact_fig5TrafficSet.isComplete
              convex_fig5TrafficSet (3 / 4) 0 (103 / 1000) ν fig5BprOperator x0)
            (egExtrap fig5TrafficSet nonempty_fig5TrafficSet isCompact_fig5TrafficSet.isComplete
              convex_fig5TrafficSet (3 / 4) 0 (103 / 1000) ν fig5BprOperator x0) K) ≤
        (2 + 1 / Real.sqrt (1 - ν ^ 2)) ^ 2 * ‖x0 - xStar‖ ^ 2 /
          (2 * egLowerGamma (3 / 4) 0 (103 / 1000) ν fig5BprOperator x0 xStar * (K : ℝ)) := by
  obtain ⟨xStar, hxStar⟩ := exists_isVariationalInequalitySol_fig5
  have hcNu : cNu (3 / 4) ν = ν := cNu_of_ne_one (by norm_num) ν
  have hconv := eg_monotone_convergence nonempty_fig5TrafficSet
    isCompact_fig5TrafficSet.isComplete convex_fig5TrafficSet isL0L1LipschitzOn_fig5BprOperator
    isMonotoneOperatorOn_fig5BprOperator hx0 hxStar (by norm_num)
    (Or.inr fun _ hx ↦ fig5BprOperator_ne_zero hx) hν0 (by rwa [hcNu]) hK
  rw [hcNu] at hconv
  exact ⟨xStar, hxStar, hconv⟩

/-- End-to-end $O(1/K)$ ergodic restricted-gap convergence of Past Extragradient on the 8-edge,
5-path BPR traffic equilibrium network (`fig5BprOperator` on `fig5TrafficSet`). -/
theorem fig5_peg_monotone_convergence {x0 : EuclideanSpace ℝ (Fin 8)} (hx0 : x0 ∈ fig5TrafficSet)
    {ν : ℝ} (hν0 : 0 < ν) (hν_half : ν ≤ 1 / 2) {K : ℕ} (hK : 0 < K) :
    ∃ xStar, IsVariationalInequalitySol fig5TrafficSet fig5BprOperator xStar ∧
      ergodicAvg
          (pegGamma fig5TrafficSet nonempty_fig5TrafficSet isCompact_fig5TrafficSet.isComplete
            convex_fig5TrafficSet (3 / 4) 0 (103 / 1000) ν fig5BprOperator x0)
          (pegExtrap fig5TrafficSet nonempty_fig5TrafficSet isCompact_fig5TrafficSet.isComplete
            convex_fig5TrafficSet (3 / 4) 0 (103 / 1000) ν fig5BprOperator x0) K ∈
        pegRestrictedSet fig5TrafficSet xStar x0 ∧
      restrictedGap fig5BprOperator (pegRestrictedSet fig5TrafficSet xStar x0)
          (ergodicAvg
            (pegGamma fig5TrafficSet nonempty_fig5TrafficSet isCompact_fig5TrafficSet.isComplete
              convex_fig5TrafficSet (3 / 4) 0 (103 / 1000) ν fig5BprOperator x0)
            (pegExtrap fig5TrafficSet nonempty_fig5TrafficSet isCompact_fig5TrafficSet.isComplete
              convex_fig5TrafficSet (3 / 4) 0 (103 / 1000) ν fig5BprOperator x0) K) ≤
        (3 + 2 * Real.sqrt 2) * ‖x0 - xStar‖ ^ 2 /
          (2 * pegLowerGamma (3 / 4) 0 (103 / 1000) ν fig5BprOperator x0 xStar * (K : ℝ)) := by
  obtain ⟨xStar, hxStar⟩ := exists_isVariationalInequalitySol_fig5
  have hcNu : cNu (3 / 4) ν = ν := cNu_of_ne_one (by norm_num) ν
  exact ⟨xStar, hxStar, peg_monotone_convergence nonempty_fig5TrafficSet
    isCompact_fig5TrafficSet.isComplete convex_fig5TrafficSet isL0L1LipschitzOn_fig5BprOperator
    isMonotoneOperatorOn_fig5BprOperator hx0 hxStar (by norm_num)
    (Or.inr fun _ hx ↦ fig5BprOperator_ne_zero hx) hν0 (by rwa [hcNu]) hK⟩

/-- End-to-end linear convergence of Extragradient with benchmark stepsize $\nu = 61 / 100$ on the
planar $(1/2)$-strongly monotone, $(1/2)$-symmetric $(0, 2)$-Lipschitz quadratic disk problem
`quadOperator` on `quadDiskSet (1 / 2) (1 / 4)`. -/
theorem quadDisk_eg_stronglyMonotone_convergence {x0 : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x0 ∈ quadDiskSet (1 / 2) (1 / 4)) (k : ℕ) :
    ‖egSeq (quadDiskSet (1 / 2) (1 / 4)) (nonempty_quadDiskSet (1 / 2) (by norm_num))
        (isComplete_quadDiskSet (1 / 2) (1 / 4)) (convex_quadDiskSet (1 / 2) (1 / 4))
        (1 / 2) 0 2 (61 / 100) quadOperator x0 k -
      quadDiskSol (1 / 2) (1 / 4)‖ ^ 2 ≤
      (1 - egLowerGamma (1 / 2) 0 2 (61 / 100) quadOperator x0
          (quadDiskSol (1 / 2) (1 / 4)) * (1 / 2)) ^ k *
        ‖x0 - quadDiskSol (1 / 2) (1 / 4)‖ ^ 2 :=
  eg_stronglyMonotone_convergence (nonempty_quadDiskSet (1 / 2) (by norm_num))
    (isComplete_quadDiskSet (1 / 2) (1 / 4)) (convex_quadDiskSet (1 / 2) (1 / 4))
    (nontrivial_quadDiskSet (by norm_num)) (isL0L1LipschitzOn_quadOperator (1 / 2) (1 / 4))
    isStronglyMonotoneOperatorOn_quadOperator_benchmark (by norm_num) hx0
    (isVariationalInequalitySol_quadDisk_benchmark_iff.mpr rfl) (by norm_num) (by norm_num) k

/-- End-to-end linear Lyapunov convergence of Past Extragradient with benchmark stepsize
$\nu = 3 / 10$ on the planar $(1/2)$-strongly monotone, $(1/2)$-symmetric $(0, 2)$-Lipschitz
quadratic disk problem `quadOperator` on `quadDiskSet (1 / 2) (1 / 4)`. -/
theorem quadDisk_peg_stronglyMonotone_convergence {x0 : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x0 ∈ quadDiskSet (1 / 2) (1 / 4)) (k : ℕ) :
    pegLyapunov (quadDiskSet (1 / 2) (1 / 4)) (nonempty_quadDiskSet (1 / 2) (by norm_num))
        (isComplete_quadDiskSet (1 / 2) (1 / 4)) (convex_quadDiskSet (1 / 2) (1 / 4))
        (1 / 2) 0 2 (3 / 10) quadOperator x0 (quadDiskSol (1 / 2) (1 / 4)) k ≤
      (1 - pegLowerGamma (1 / 2) 0 2 (3 / 10) quadOperator x0
          (quadDiskSol (1 / 2) (1 / 4)) * (1 / 2)) ^ k *
        pegLyapunov (quadDiskSet (1 / 2) (1 / 4)) (nonempty_quadDiskSet (1 / 2) (by norm_num))
          (isComplete_quadDiskSet (1 / 2) (1 / 4)) (convex_quadDiskSet (1 / 2) (1 / 4))
          (1 / 2) 0 2 (3 / 10) quadOperator x0 (quadDiskSol (1 / 2) (1 / 4)) 0 :=
  peg_stronglyMonotone_convergence (nonempty_quadDiskSet (1 / 2) (by norm_num))
    (isComplete_quadDiskSet (1 / 2) (1 / 4)) (convex_quadDiskSet (1 / 2) (1 / 4))
    (nontrivial_quadDiskSet (by norm_num)) (isL0L1LipschitzOn_quadOperator (1 / 2) (1 / 4))
    (by norm_num) isStronglyMonotoneOperatorOn_quadOperator_benchmark (by norm_num) hx0
    (isVariationalInequalitySol_quadDisk_benchmark_iff.mpr rfl) (by norm_num)
    (by rw [cNu_of_ne_one (by norm_num)]; norm_num) k

/-- End-to-end linear convergence of adaptive line-search Extragradient (`EG-LS`) on the 50D
quartic min-max benchmark `quarticMinMaxOp B` over `quarticBallProd 50 3` ($\mu = 16.57$). -/
theorem quartic_egLs_stronglyMonotone_convergence
    (B : EuclideanSpace ℝ (Fin 50) →L[ℝ] EuclideanSpace ℝ (Fin 50))
    {x0 : WithLp 2 (EuclideanSpace ℝ (Fin 50) × EuclideanSpace ℝ (Fin 50))}
    (hx0 : x0 ∈ quarticBallProd 50 3) {ρ ν lam0Init lam1Init : ℝ}
    (hρ : 2 < ρ) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init)
    (hν0 : 0 < ν) (hν1 : ν * Real.exp ν < 1) :
    ∃! wStar, IsVariationalInequalitySol (quarticBallProd 50 3) (quarticMinMaxOp B) wStar ∧
      ∀ k : ℕ,
        let ugamma := egLsLowerGamma ρ (8 + ‖skewBlockOp B‖) ((2 : ℝ) ^ (17 / 9 : ℝ)) ν
          lam0Init lam1Init (quarticMinMaxOp B) x0 wStar
        let D := 1 - ν ^ 2 * Real.exp (2 * ν)
        ‖egLsSeq (quarticBallProd 50 3) (nonempty_quarticBallProd 50 (by norm_num))
            (isCompact_quarticBallProd 50 3).isComplete (convex_quarticBallProd 50 3)
            ρ ν lam0Init lam1Init (quarticMinMaxOp B) x0 k - wStar‖ ^ 2 ≤
          (1 - 2 * ugamma * (1657 / 100) * D / (2 * ugamma * (1657 / 100) + D)) ^ k *
            ‖x0 - wStar‖ ^ 2 := by
  obtain ⟨wStar, hwStar, huniq⟩ :=
    existsUnique_isVariationalInequalitySol_quarticBallProd_fifty_three B
  have hlip : IsL0L1LipschitzOn (quarticBallProd 50 3) 1 (8 + ‖skewBlockOp B‖)
      ((2 : ℝ) ^ (17 / 9 : ℝ)) (quarticMinMaxOp B) := by
    convert isL0L1LipschitzOn_quarticMinMaxOp B (quarticBallProd 50 3) zero_lt_one using 2 <;>
      norm_num
  refine ⟨wStar, ⟨hwStar, egLs_stronglyMonotone_convergence
    (nonempty_quarticBallProd 50 (by norm_num)) (isCompact_quarticBallProd 50 3).isComplete
    (convex_quarticBallProd 50 3) hlip
    (isStronglyMonotoneOperatorOn_quarticBallProd_fifty_three_numeric B)
    (by norm_num) hx0 hwStar hρ hlam0 hlam1 hν0 hν1⟩, ?_⟩
  rintro y ⟨hy, -⟩
  exact huniq y hy

/-- End-to-end linear convergence of adaptive line-search Past Extragradient (`PEG-LS`) on the
50D quartic min-max benchmark `quarticMinMaxOp B` over `quarticBallProd 50 3` ($\mu = 16.57$). -/
theorem quartic_pegLs_stronglyMonotone_convergence
    (B : EuclideanSpace ℝ (Fin 50) →L[ℝ] EuclideanSpace ℝ (Fin 50))
    {x0 : WithLp 2 (EuclideanSpace ℝ (Fin 50) × EuclideanSpace ℝ (Fin 50))}
    (hx0 : x0 ∈ quarticBallProd 50 3) {ρ ν lam0Init lam1Init : ℝ}
    (hρ : 2 < ρ) (hlam0 : 0 < lam0Init) (hlam1 : 0 < lam1Init)
    (hν0 : 0 < ν) (hν_half : ν * Real.exp ν < 1 / 2) :
    ∃! wStar, IsVariationalInequalitySol (quarticBallProd 50 3) (quarticMinMaxOp B) wStar ∧
      ∀ k : ℕ,
        let ugamma := pegLsLowerGamma ρ (8 + ‖skewBlockOp B‖) ((2 : ℝ) ^ (17 / 9 : ℝ)) ν
          lam0Init lam1Init (quarticMinMaxOp B) x0 wStar
        let D := 1 - 4 * ν ^ 2 * Real.exp (2 * ν)
        pegLsLyapunov (quarticBallProd 50 3) (nonempty_quarticBallProd 50 (by norm_num))
            (isCompact_quarticBallProd 50 3).isComplete (convex_quarticBallProd 50 3)
            ρ ν lam0Init lam1Init (quarticMinMaxOp B) x0 wStar k ≤
          (1 - 2 * ugamma * (1657 / 100) * D / (2 * ugamma * (1657 / 100) + D)) ^ k *
            pegLsLyapunov (quarticBallProd 50 3) (nonempty_quarticBallProd 50 (by norm_num))
              (isCompact_quarticBallProd 50 3).isComplete (convex_quarticBallProd 50 3)
              ρ ν lam0Init lam1Init (quarticMinMaxOp B) x0 wStar 0 := by
  obtain ⟨wStar, hwStar, huniq⟩ :=
    existsUnique_isVariationalInequalitySol_quarticBallProd_fifty_three B
  have hlip : IsL0L1LipschitzOn (quarticBallProd 50 3) 1 (8 + ‖skewBlockOp B‖)
      ((2 : ℝ) ^ (17 / 9 : ℝ)) (quarticMinMaxOp B) := by
    convert isL0L1LipschitzOn_quarticMinMaxOp B (quarticBallProd 50 3) zero_lt_one using 2 <;>
      norm_num
  refine ⟨wStar, ⟨hwStar, pegLs_stronglyMonotone_convergence
    (nonempty_quarticBallProd 50 (by norm_num)) (isCompact_quarticBallProd 50 3).isComplete
    (convex_quarticBallProd 50 3) hlip
    (isStronglyMonotoneOperatorOn_quarticBallProd_fifty_three_numeric B)
    (by norm_num) hx0 hwStar hρ hlam0 hlam1 hν0 hν_half⟩, ?_⟩
  rintro y ⟨hy, -⟩
  exact huniq y hy

private lemma isL0L1_and_stronglyMonotone_quarticShift
    (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    let F : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →
        WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      fun x ↦ x + quarticMinMaxOp B x
    IsL0L1LipschitzOn Set.univ 1 (9 + ‖skewBlockOp B‖ + (2 : ℝ) ^ (17 / 9 : ℝ))
      ((2 : ℝ) ^ (17 / 9 : ℝ)) F ∧
    IsStronglyMonotoneOperatorOn Set.univ 1 F ∧
    IsVariationalInequalitySol Set.univ F 0 := by
  intro F
  let Lq0 := 8 + ‖skewBlockOp B‖
  let Lq1 := (2 : ℝ) ^ (17 / 9 : ℝ)
  have hLq1_pos : 0 < Lq1 := by dsimp only [Lq1]; positivity
  have hlip_q : IsL0L1LipschitzOn Set.univ 1 Lq0 Lq1 (quarticMinMaxOp B) := by
    dsimp only [Lq0, Lq1]
    convert isL0L1LipschitzOn_univ_quarticMinMaxOp B zero_lt_one using 2 <;> norm_num
  have hmono_q : IsMonotoneOperatorOn Set.univ (quarticMinMaxOp B) :=
    isMonotoneOperatorOn_univ_quarticMinMaxOp B
  have hinner_nonneg : ∀ u : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      0 ≤ ⟪u, quarticMinMaxOp B u⟫ := fun u ↦ by
    have h0 : quarticMinMaxOp B 0 = 0 := by
      apply (WithLp.equiv 2 _).injective
      ext <;> simp [quarticMinMaxOp_apply_fst, quarticMinMaxOp_apply_snd]
    have hm := isMonotoneOperatorOn_iff.mp hmono_q u (Set.mem_univ u) 0 (Set.mem_univ 0)
    rw [h0, sub_zero, sub_zero, real_inner_comm] at hm
    exact hm
  have hnorm_u_le_F : ∀ u : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      ‖quarticMinMaxOp B u‖ ≤ ‖F u‖ := fun u ↦ by
    have hsq : ‖F u‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, quarticMinMaxOp B u⟫ + ‖quarticMinMaxOp B u‖ ^ 2 := by
      dsimp only [F]; rw [norm_add_sq_real]
    have hin := hinner_nonneg u
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
      (by nlinarith [sq_nonneg ‖u‖])
  have hcont_F : Continuous F := continuous_id.add (continuousOn_univ.mp hlip_q.continuousOn)
  refine ⟨?_, ?_, ?_⟩
  · rw [isL0L1LipschitzOn_iff]
    refine ⟨zero_lt_one, le_rfl, by positivity, hLq1_pos.le,
      hcont_F.continuousOn, fun x _ y _ ↦ ?_⟩
    have hseg_F : BddAbove ((fun u ↦ ‖F u‖ ^ (1 : ℝ)) '' segment ℝ x y) := by
      have hcomp_s : IsCompact (segment ℝ x y) := by
        rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
      simp only [Real.rpow_one]
      exact (hcomp_s.image hcont_F.norm).bddAbove
    have hsup_le : sSup ((fun u ↦ ‖quarticMinMaxOp B u‖ ^ (1 : ℝ)) '' segment ℝ x y) ≤
        sSup ((fun u ↦ ‖F u‖ ^ (1 : ℝ)) '' segment ℝ x y) := by
      refine csSup_le (nonempty_norm_rpow_segment (quarticMinMaxOp B) 1 x y) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact le_csSup_of_le hseg_F ⟨u, hu, rfl⟩
        (by simp only [Real.rpow_one]; exact hnorm_u_le_F u)
    have hsub_F : F x - F y = (x - y) + (quarticMinMaxOp B x - quarticMinMaxOp B y) := by
      dsimp only [F]; abel
    have hq_xy := hlip_q.norm_sub_le (Set.mem_univ x) (Set.mem_univ y)
    calc
      ‖F x - F y‖ ≤ ‖x - y‖ + ‖quarticMinMaxOp B x - quarticMinMaxOp B y‖ := by
        rw [hsub_F]; exact norm_add_le _ _
      _ ≤ ‖x - y‖ + (Lq0 + Lq1 * sSup ((fun u ↦ ‖quarticMinMaxOp B u‖ ^ (1 : ℝ)) ''
          segment ℝ x y)) * ‖x - y‖ := by linarith [hq_xy]
      _ ≤ (1 + Lq0 + Lq1 * sSup ((fun u ↦ ‖F u‖ ^ (1 : ℝ)) '' segment ℝ x y)) * ‖x - y‖ := by
        have hm := mul_le_mul_of_nonneg_left hsup_le hLq1_pos.le
        nlinarith [norm_nonneg (x - y)]
      _ ≤ (9 + ‖skewBlockOp B‖ + Lq1 +
          Lq1 * sSup ((fun u ↦ ‖F u‖ ^ (1 : ℝ)) '' segment ℝ x y)) * ‖x - y‖ := by
        dsimp only [Lq0]; nlinarith [norm_nonneg (x - y), hLq1_pos.le]
  · rw [isStronglyMonotoneOperatorOn_iff]
    intro x _ y _
    have hsub_F : F x - F y = (x - y) + (quarticMinMaxOp B x - quarticMinMaxOp B y) := by
      dsimp only [F]; abel
    have hm := isMonotoneOperatorOn_iff.mp hmono_q x (Set.mem_univ x) y (Set.mem_univ y)
    rw [hsub_F, inner_add_left, real_inner_self_eq_norm_sq]
    linarith
  · rw [isVariationalInequalitySol_univ_iff]
    dsimp only [F]
    apply (WithLp.equiv 2 _).injective
    ext <;> simp [quarticMinMaxOp_apply_fst, quarticMinMaxOp_apply_snd]

/-- End-to-end unconstrained iteration complexity instantiation of Extragradient on the genuine
non-globally-Lipschitz $1$-strongly monotone cubic-bilinear operator
$F(x) = x + \mathrm{quarticMinMaxOp}\; B\; x$ on $\mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem unconstrained_quarticShift_eg_complexity
    (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    {x0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hx0 : x0 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃! ν : ℝ, (0 < ν ∧ 1 - 4 * ν - 2 * ν ^ 2 * Real.exp (2 * ν) = 0) ∧
      ∀ K : ℕ,
        let L₀ := 9 + ‖skewBlockOp B‖ + (2 : ℝ) ^ (17 / 9 : ℝ)
        let L₁ := (2 : ℝ) ^ (17 / 9 : ℝ)
        ⌊(8 * L₁ ^ 2 / ν ^ 2) * ‖x0‖ ^ 2⌋ +
          ⌈(2 * L₀ / ν) * Real.log (‖x0‖ ^ 2 / ε)⌉ ≤ (K : ℤ) →
        ‖egSeq Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ 1 L₀ L₁ ν
            (fun x ↦ x + quarticMinMaxOp B x) x0 K‖ ^ 2 ≤ ε := by
  obtain ⟨ν, ⟨hν_pos, hν_eq⟩, hν_uniq⟩ := existsUnique_nu_eg_stronglyMonotone_unconstrained
  obtain ⟨hlip, hsm, hsol⟩ := isL0L1_and_stronglyMonotone_quarticShift B
  refine ⟨ν, ⟨⟨hν_pos, hν_eq⟩, fun K hK ↦ ?_⟩, ?_⟩
  · have hc := eg_stronglyMonotone_unconstrained_complexity hlip hsm zero_lt_one hsol hν_pos
      hν_eq (by simpa using hx0) hε (by simpa using hK)
    simpa using hc.1
  · rintro ν' ⟨hν', -⟩
    exact hν_uniq ν' hν'

/-- End-to-end unconstrained Lyapunov iteration complexity instantiation of Past Extragradient on
the genuine non-globally-Lipschitz $1$-strongly monotone cubic-bilinear operator
$F(x) = x + \mathrm{quarticMinMaxOp}\; B\; x$ on $\mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem unconstrained_quarticShift_peg_complexity
    (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    {x0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hx0 : x0 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃! ν : ℝ, (0 < ν ∧ 1 - 4 * ν - 8 * ν ^ 2 * Real.exp (2 * ν) = 0) ∧
      ∀ K : ℕ,
        let L₀ := 9 + ‖skewBlockOp B‖ + (2 : ℝ) ^ (17 / 9 : ℝ)
        let L₁ := (2 : ℝ) ^ (17 / 9 : ℝ)
        ⌊(8 * L₁ ^ 2 / ν ^ 2) *
            Real.exp (2 * ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν)) * ‖x0‖ ^ 2⌋ +
          ⌈(2 * L₀ / ν) * Real.exp (ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν)) *
            Real.log (‖x0‖ ^ 2 / ε)⌉ ≤ (K : ℤ) →
        pegLyapunov Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ 1 L₀ L₁ ν
            (fun x ↦ x + quarticMinMaxOp B x) x0 0 K ≤ ε := by
  obtain ⟨ν, ⟨hν_pos, hν_eq⟩, hν_uniq⟩ := existsUnique_nu_peg_stronglyMonotone_unconstrained
  obtain ⟨hlip, hsm, hsol⟩ := isL0L1_and_stronglyMonotone_quarticShift B
  refine ⟨ν, ⟨⟨hν_pos, hν_eq⟩, fun K hK ↦ ?_⟩, ?_⟩
  · have hc := peg_stronglyMonotone_unconstrained_complexity hlip (by positivity) hsm zero_lt_one
      hsol hν_pos hν_eq (by simpa using hx0) hε (by simpa [pegLyapunov_zero] using hK)
    exact hc.1
  · rintro ν' ⟨hν', -⟩
    exact hν_uniq ν' hν'

end BenchmarkInstantiations

end Papers.arxiv_2610_16886
