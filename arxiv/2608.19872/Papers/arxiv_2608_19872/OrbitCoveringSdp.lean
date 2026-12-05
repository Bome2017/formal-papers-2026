module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márk Marosi, "New upper and lower bounds on
   covering codes K_q(n,R) for alphabets of size 5 <= q <= 21", arXiv:2608.19872 (v3),
   https://arxiv.org/abs/2608.19872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19872.OrbitTripleBlocks
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cubic Covering-Code SDP Relaxations, Moment-Block $S_q \wr S_n$-Orbit SDP, and Certified Bounds

Formalizes the cubic covering-code semidefinite relaxation interface and Lemma `\label{lem:cert}`
(`\label{sec:lb}`, `\label{sec:lb:cert}`, `\label{app:sdp}`) from Márk Marosi, *New upper and lower
bounds on covering codes $K_q(n,R)$ for alphabets of size $5 \le q \le 21$* (`arXiv:2608.19872v3`),
verified under standard Lean axioms.

Specifically:
- `CoveringSdp` (from `SdpCertificate`) together with `CoveringSdp.IsCubicCoveringRelaxation`
  formalize the block-diagonalized SDP `(\ref{eq:sdp})` and Lemma `\label{lem:cert}` ($K_q(n, R) \ge
  \lceil (-d_0)^{1/3} \rceil$) for arbitrary rational block and linear-constraint data (including
  programs generated via Gijswijt–Polak's Terwilliger block-diagonalization and Proposition 4.17
  matrix-cut inequalities, `arXiv:2504.01932`).
- `orbitCoveringSdp q n R` constructs an explicit unreduced $(1 + q^n) \times (1 + q^n)$
  moment-block $S_q \wr S_n$-orbit cubic covering relaxation on canonical word-triple orbits
  `TripleOrbit q n := MulAction.orbitRel.Quotient (HammingAut q n) (HammingTriple q n)` (without the
  external Terwilliger block-diagonalization or Proposition 4.17 matrix cuts of `arXiv:2504.01932`),
  combining the orbit-size objective $|C|^3$, global and orbit-localized Hamming-ball
  sphere-covering inequalities, and the cubic moment/localizing PSD blocks $M_1(r) \succeq 0$,
  $M_0(r) \succeq 0$, and instantiating `CoveringSdp.IsCubicCoveringRelaxation` unconditionally.

## Main declarations
- `CoveringSdp.IsCubicCoveringRelaxation`, `CoveringSdp.IsCubicCoveringRelaxation.ceil_cubeRoot_le`:
  general cube-root lower bound $K_q(n, R) \ge \lceil (-d_0)^{1/3} \rceil$ for any cubic covering
  SDP relaxation (`\label{lem:cert}`).
- `orbitCoveringSdp`, `orbitCoveringSdp_isPrimalFeasible_of_covering`,
  `orbitCoveringSdp_isCubicCoveringRelaxation`: explicit unreduced moment-block $S_q \wr S_n$-orbit
  cubic SDP relaxation and unconditional primal-feasibility theorem.
- `minCoveringCard_cube_ge_of_dual`, `ceil_cubeRoot_le_minCoveringCard`,
  `rat_cube_bound_le_minCoveringCard`, `orbitCoveringSdp_six_eight_four_bound`: dual-certificate and
  exact rational cube-comparison lower bounds on `TauCeti.minCoveringCard` (certifying the
  sphere-covering bound $33 \le K_6(8,4)$ via `orbitSphereDualCert`).

## Source correspondence
- `main.tex` (`\label{sec:lb}`, `\label{sec:lb:cert}`,
  `\label{app:sdp}`, `\label{eq:sdp}`, `\label{lem:cert}`).
-/

public section

namespace Papers.arxiv_2608_19872

open Finset Function Matrix Set TauCeti

/-! ### Cubic covering SDP relaxation interface and Lemma `lem:cert` -/

section GeneralCubicRelaxation

variable {N m B : ℕ} {s : Fin B → ℕ}

/-- A `CoveringSdp` is a valid cubic covering-code relaxation for `(q, n, R)` if every nonempty
covering code `C ⊆ Fin n → Fin q` of covering radius at most `R` admits a primal-feasible point
with objective value `Nat.card C ^ 3`. -/
def CoveringSdp.IsCubicCoveringRelaxation (P : CoveringSdp N m B s) (q n R : ℕ) : Prop :=
  ∀ C : Set (Fin n → Fin q), C.Nonempty → TauCeti.coveringRadius C ≤ R →
    ∃ x : Fin N → ℝ, P.IsPrimalFeasible x ∧ P.objective x = (Nat.card C : ℝ) ^ 3

/-- Definitional expansion of `CoveringSdp.IsCubicCoveringRelaxation`. -/
theorem CoveringSdp.isCubicCoveringRelaxation_def (P : CoveringSdp N m B s) (q n R : ℕ) :
    P.IsCubicCoveringRelaxation q n R ↔
      ∀ C : Set (Fin n → Fin q), C.Nonempty → TauCeti.coveringRadius C ≤ R →
        ∃ x : Fin N → ℝ, P.IsPrimalFeasible x ∧ P.objective x = (Nat.card C : ℝ) ^ 3 := by
  rfl

/-- For any cubic covering SDP relaxation `P`, a dual feasible certificate `(y, Y)` with
`d_v ≤ c_v` bounds `K_q(n, R)^3` from below by `-d_0`. -/
theorem CoveringSdp.IsCubicCoveringRelaxation.cube_ge_of_dual
    {P : CoveringSdp N m B s} {q n R : ℕ} (hP : P.IsCubicCoveringRelaxation q n R) (hq : 1 ≤ q)
    (cert : SdpDualCertificate N m B s) (hd : ∀ v, cert.dVec P v ≤ P.c v) :
    -cert.dZero P ≤ (TauCeti.minCoveringCard q n R : ℝ) ^ 3 := by
  obtain ⟨C, hCne, hCcard, hCcov⟩ := TauCeti.exists_code_of_minCoveringCard hq n R
  obtain ⟨x, hxfeas, hxobj⟩ := hP C hCne hCcov
  have hwd := sdp_weak_duality_bound P cert hd hxfeas
  rwa [hxobj, hCcard] at hwd

/-- Cube-root ceiling bound $K_q(n, R) \ge \lceil (-d_0)^{1/3} \rceil$ for any cubic covering SDP
relaxation `P` and dual certificate satisfying `d_v ≤ c_v`. -/
theorem CoveringSdp.IsCubicCoveringRelaxation.ceil_cubeRoot_le
    {P : CoveringSdp N m B s} {q n R : ℕ} (hP : P.IsCubicCoveringRelaxation q n R) (hq : 1 ≤ q)
    (cert : SdpDualCertificate N m B s) (hd : ∀ v, cert.dVec P v ≤ P.c v) :
    Nat.ceil ((max 0 (-cert.dZero P)) ^ (1 / 3 : ℝ)) ≤ TauCeti.minCoveringCard q n R := by
  rcases le_or_gt (-cert.dZero P) 0 with hd0 | hd0
  · rw [max_eq_left hd0, Real.zero_rpow (by norm_num), Nat.ceil_zero]; exact Nat.zero_le _
  · rw [max_eq_right hd0.le, Nat.ceil_le]
    have hcube := hP.cube_ge_of_dual hq cert hd
    have hK_nn : (0 : ℝ) ≤ TauCeti.minCoveringCard q n R := Nat.cast_nonneg _
    have hrpow :
        (-cert.dZero P) ^ (1 / 3 : ℝ) ≤
          ((TauCeti.minCoveringCard q n R : ℝ) ^ 3) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hd0.le hcube (by norm_num)
    have hsimp :
        ((TauCeti.minCoveringCard q n R : ℝ) ^ 3) ^ (1 / 3 : ℝ) =
          (TauCeti.minCoveringCard q n R : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK_nn]; norm_num
    rwa [hsimp] at hrpow

end GeneralCubicRelaxation

/-! ### Explicit unreduced moment-block $S_q \wr S_n$-orbit cubic SDP and primal feasibility -/

section PrimalFeasibility

/-- Number of linear constraints in `orbitCoveringSdp q n R`: 3 global sphere-covering
constraints, 1 complementary localizing sphere-covering constraint `(1 - 1_C(y))(cnt(y) - 1) ≥ 0`,
and `Fintype.card (TripleOrbit q n)` orbit-localized covering constraints
`∑_{(u,v,y) ∈ o} 1_C(u) 1_C(v) (cnt(y) - 1) ≥ 0`. -/
noncomputable abbrev orbitNumLin (q n : ℕ) : ℕ :=
  4 + Fintype.card (TripleOrbit q n)

/-- Explicit unreduced $(1 + q^n) \times (1 + q^n)$ moment-block $S_q \wr S_n$-orbit cubic
covering-code SDP relaxation on `TripleOrbit q n` (without external Terwilliger
block-diagonalization or Proposition 4.17 matrix cuts of `arXiv:2504.01932`), with orbit-size
objective, global and orbit-localized sphere-covering linear inequalities over
`TauCeti.hammingBall`, and `2 * q ^ n` symmetric `(1 + q ^ n) × (1 + q ^ n)` cubic moment and
localizing PSD blocks `M_1(r)` and `M_0(r)`. -/
noncomputable def orbitCoveringSdp (q n R : ℕ) :
    CoveringSdp (Fintype.card (TripleOrbit q n)) (orbitNumLin q n) (q ^ n + q ^ n)
      (fun _ ↦ 1 + q ^ n) where
  c v := (orbitCard q n v : ℝ)
  linCoeff k :=
    match finSumFinEquiv.symm k with
    | .inl ⟨0, _⟩ =>
      orbitLinCoeff q n fun t ↦
        if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then (TauCeti.hammingBallVolume q n R : ℝ) else 0
    | .inl ⟨1, _⟩ =>
      orbitLinCoeff q n fun t ↦
        (if t.1 = t.2.1 then (TauCeti.hammingBallVolume q n R : ℝ) else 0) -
          (if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then (q : ℝ) ^ n else 0)
    | .inl ⟨2, _⟩ =>
      orbitLinCoeff q n fun t ↦
        (TauCeti.hammingBallVolume q n R : ℝ) -
          (if t.1 = t.2.1 then (q : ℝ) ^ n else 0)
    | .inl ⟨3, _⟩ =>
      orbitLinCoeff q n fun t ↦
        (if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then
          (TauCeti.hammingBallVolume q n R : ℝ) + 1 else 0) -
          (if t.2.1 = t.2.2 ∧ t.2.1 ∈ TauCeti.hammingBall t.1 R then (1 : ℝ) else 0)
    | .inr o =>
      orbitLinCoeff q n fun t ↦
        ballTripleCount q n R o t -
          (if t.2.1 = t.2.2 then pairOrbitFiberCount q n o t.1 t.2.1 else 0)
  linConst k :=
    match finSumFinEquiv.symm k with
    | .inl ⟨0, _⟩ => -((q : ℝ) ^ n)
    | .inl ⟨1, _⟩ => 0
    | .inl ⟨2, _⟩ => 0
    | .inl ⟨3, _⟩ => -((q : ℝ) ^ n)
    | .inr _ => 0
  blockConst b :=
    match finSumFinEquiv.symm b with
    | .inl _ => 0
    | .inr _ => orbitBlockM0Const q n
  blockCoeff b :=
    match finSumFinEquiv.symm b with
    | .inl rIdx => orbitBlockM1Coeff q n (wordIndexEquiv q n rIdx)
    | .inr rIdx => orbitBlockM0Coeff q n (wordIndexEquiv q n rIdx)
  blockConst_isSymm b := by
    cases finSumFinEquiv.symm b with
    | inl _ => exact Matrix.isSymm_zero
    | inr _ => exact orbitBlockM0Const_isSymm q n
  blockCoeff_isSymm b v := by
    cases finSumFinEquiv.symm b with
    | inl rIdx => exact orbitBlockM1Coeff_isSymm q n (wordIndexEquiv q n rIdx) v
    | inr rIdx => exact orbitBlockM0Coeff_isSymm q n (wordIndexEquiv q n rIdx) v

private theorem indicator_one_nonneg {α : Type*} (C : Set α) (x : α) :
    (0 : ℝ) ≤ C.indicator (fun _ ↦ (1 : ℝ)) x := by
  classical dsimp only [Set.indicator]; split_ifs <;> norm_num

private theorem sum_ball_indicator_ge_one {q n R : ℕ} {C : Set (Fin n → Fin q)}
    (hC : C.Nonempty) (hcov : TauCeti.coveringRadius C ≤ R) (y : HammingWord q n) :
    1 ≤ ∑ w ∈ TauCeti.hammingBall y R, C.indicator (fun _ ↦ (1 : ℝ)) w := by
  classical
  obtain ⟨c, hcC, hball⟩ := (TauCeti.coveringRadius_le_iff hC).mp hcov y
  have hc_ball : c ∈ TauCeti.hammingBall y R := by
    simpa [TauCeti.mem_hammingBall, hammingDist_comm] using hball
  calc (1 : ℝ) = C.indicator (fun _ ↦ (1 : ℝ)) c :=
        (Set.indicator_of_mem hcC (fun _ ↦ (1 : ℝ))).symm
    _ ≤ ∑ w ∈ TauCeti.hammingBall y R, C.indicator (fun _ ↦ (1 : ℝ)) w :=
        Finset.single_le_sum (fun w _ ↦ indicator_one_nonneg C w) hc_ball

/-- Every nonempty covering code `C ⊆ Fin n → Fin q` of covering radius at most `R` yields a
primal-feasible orbit vector `orbitCodePoint q n C` for `orbitCoveringSdp q n R` with objective
value `Nat.card C ^ 3`. -/
theorem orbitCoveringSdp_isPrimalFeasible_of_covering {q n R : ℕ}
    {C : Set (Fin n → Fin q)} (hC : C.Nonempty) (hcov : TauCeti.coveringRadius C ≤ R) :
    (orbitCoveringSdp q n R).IsPrimalFeasible (orbitCodePoint q n C) ∧
      (orbitCoveringSdp q n R).objective (orbitCodePoint q n C) = (Nat.card C : ℝ) ^ 3 := by
  classical
  let P := orbitCoveringSdp q n R
  let x := orbitCodePoint q n C
  have hobj : P.objective x = (Nat.card C : ℝ) ^ 3 := by
    rw [CoveringSdp.objective_apply]
    have hc : ∀ v, P.c v = orbitLinCoeff q n (fun _ ↦ 1) v := fun v ↦
      (orbitLinCoeff_one q n v).symm
    simp_rw [hc]
    rw [sum_orbitLinCoeff_mul_orbitCodePoint q n C (fun _ ↦ 1) (fun _ _ ↦ rfl),
      sum_triple_cube_eq_natCard]
  refine ⟨?_, hobj⟩
  rw [CoveringSdp.isPrimalFeasible_iff]
  refine ⟨fun v ↦ orbitCodePoint_nonneg q n C v, fun k ↦ ?_, fun b ↦ ?_⟩
  · have hball_ge : (q : ℝ) ^ n ≤ (TauCeti.hammingBallVolume q n R : ℝ) * (Nat.card C : ℝ) := by
      have hcard_le := TauCeti.minCoveringCard_le_natCard hC hcov
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · rcases Nat.eq_zero_or_pos n with rfl | hn
        · have hC_pos : 1 ≤ Nat.card C :=
            Nat.card_pos_iff.mpr ⟨⟨hC.some, hC.some_mem⟩, Set.toFinite C⟩
          have hvol_pos : 1 ≤ TauCeti.hammingBallVolume 0 0 R := TauCeti.hammingBallVolume_pos 0 0 R
          exact_mod_cast (by simpa using Nat.mul_le_mul hvol_pos hC_pos :
            0 ^ 0 ≤ TauCeti.hammingBallVolume 0 0 R * Nat.card C)
        · obtain ⟨c, _⟩ := hC; exact (c ⟨0, hn⟩).elim0
      · have hvol := TauCeti.pow_le_minCoveringCard_mul_hammingBallVolume hq n R
        have hmul : q ^ n ≤ TauCeti.hammingBallVolume q n R * Nat.card C := by
          calc q ^ n ≤ TauCeti.minCoveringCard q n R * TauCeti.hammingBallVolume q n R := hvol
            _ ≤ Nat.card C * TauCeti.hammingBallVolume q n R := Nat.mul_le_mul_right _ hcard_le
            _ = TauCeti.hammingBallVolume q n R * Nat.card C := Nat.mul_comm _ _
        exact_mod_cast hmul
    have hC_nn : (0 : ℝ) ≤ (Nat.card C : ℝ) := Nat.cast_nonneg _
    obtain ⟨k', rfl⟩ := finSumFinEquiv.surjective k
    cases k' with
    | inl j =>
      fin_cases j
      · simp only [orbitCoveringSdp, Equiv.symm_apply_apply, Fin.zero_eta, Fin.isValue]
        rw [sum_orbitLinCoeff_mul_orbitCodePoint q n C _ (fun g t ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, (MulAction.injective g).eq_iff])]
        have hrew :
            (∑ t : HammingTriple q n,
                C.indicator (fun _ ↦ (1 : ℝ)) t.1 *
                  C.indicator (fun _ ↦ (1 : ℝ)) t.2.1 *
                  C.indicator (fun _ ↦ (1 : ℝ)) t.2.2 *
                  if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then
                    (TauCeti.hammingBallVolume q n R : ℝ) else 0) =
              (TauCeti.hammingBallVolume q n R : ℝ) *
                ∑ t : HammingTriple q n,
                  C.indicator (fun _ ↦ (1 : ℝ)) t.1 *
                    C.indicator (fun _ ↦ (1 : ℝ)) t.2.1 *
                    C.indicator (fun _ ↦ (1 : ℝ)) t.2.2 *
                    (if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
        rw [hrew, sum_triple_diag_eq_natCard]; linarith
      · simp only [orbitCoveringSdp, Equiv.symm_apply_apply, Fin.mk_one, Fin.isValue]
        rw [sum_orbitLinCoeff_mul_orbitCodePoint q n C _ (fun g t ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, (MulAction.injective g).eq_iff])]
        have hrew :
            (∑ t : HammingTriple q n,
                C.indicator (fun _ ↦ (1 : ℝ)) t.1 *
                  C.indicator (fun _ ↦ (1 : ℝ)) t.2.1 *
                  C.indicator (fun _ ↦ (1 : ℝ)) t.2.2 *
                  ((if t.1 = t.2.1 then (TauCeti.hammingBallVolume q n R : ℝ) else 0) -
                    (if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then (q : ℝ) ^ n else 0))) =
              (TauCeti.hammingBallVolume q n R : ℝ) *
                (∑ t : HammingTriple q n,
                  C.indicator (fun _ ↦ (1 : ℝ)) t.1 *
                    C.indicator (fun _ ↦ (1 : ℝ)) t.2.1 *
                    C.indicator (fun _ ↦ (1 : ℝ)) t.2.2 *
                    (if t.1 = t.2.1 then (1 : ℝ) else 0)) -
                (q : ℝ) ^ n *
                  (∑ t : HammingTriple q n,
                    C.indicator (fun _ ↦ (1 : ℝ)) t.1 *
                      C.indicator (fun _ ↦ (1 : ℝ)) t.2.1 *
                      C.indicator (fun _ ↦ (1 : ℝ)) t.2.2 *
                      (if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then (1 : ℝ) else 0)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
        rw [hrew, sum_triple_sq_eq_natCard, sum_triple_diag_eq_natCard]; nlinarith
      · simp only [orbitCoveringSdp, Equiv.symm_apply_apply]
        rw [sum_orbitLinCoeff_mul_orbitCodePoint q n C _ (fun g t ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, (MulAction.injective g).eq_iff])]
        have hrew :
            (∑ t : HammingTriple q n,
                C.indicator (fun _ ↦ (1 : ℝ)) t.1 *
                  C.indicator (fun _ ↦ (1 : ℝ)) t.2.1 *
                  C.indicator (fun _ ↦ (1 : ℝ)) t.2.2 *
                  ((TauCeti.hammingBallVolume q n R : ℝ) -
                    (if t.1 = t.2.1 then (q : ℝ) ^ n else 0))) =
              (TauCeti.hammingBallVolume q n R : ℝ) *
                (∑ t : HammingTriple q n,
                  C.indicator (fun _ ↦ (1 : ℝ)) t.1 *
                    C.indicator (fun _ ↦ (1 : ℝ)) t.2.1 *
                    C.indicator (fun _ ↦ (1 : ℝ)) t.2.2 * 1) -
                (q : ℝ) ^ n *
                  (∑ t : HammingTriple q n,
                    C.indicator (fun _ ↦ (1 : ℝ)) t.1 *
                      C.indicator (fun _ ↦ (1 : ℝ)) t.2.1 *
                      C.indicator (fun _ ↦ (1 : ℝ)) t.2.2 *
                      (if t.1 = t.2.1 then (1 : ℝ) else 0)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
        rw [hrew, sum_triple_cube_eq_natCard, sum_triple_sq_eq_natCard]; nlinarith
      · simp only [orbitCoveringSdp, Equiv.symm_apply_apply]
        rw [sum_orbitLinCoeff_mul_orbitCodePoint q n C _ (fun g t ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, (MulAction.injective g).eq_iff,
            mem_hammingBall_smul])]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hp1 := sum_triple_deg1 q n C
          (fun _ ↦ (TauCeti.hammingBallVolume q n R : ℝ) + 1)
        have hp2 := sum_triple_deg2_right q n C
          (fun y w ↦ if w ∈ TauCeti.hammingBall y R then (1 : ℝ) else 0)
        have hcond : ∀ t : HammingTriple q n,
            (if t.2.1 = t.2.2 ∧ t.2.1 ∈ TauCeti.hammingBall t.1 R then (1 : ℝ) else 0) =
              if t.2.1 = t.2.2 then
                (if t.2.1 ∈ TauCeti.hammingBall t.1 R then (1 : ℝ) else 0)
              else 0 := fun t ↦ by
          by_cases h1 : t.2.1 = t.2.2 <;> by_cases h2 : t.2.1 ∈ TauCeti.hammingBall t.1 R <;>
            simp [h1, h2]
        simp_rw [hcond]
        rw [hp1, hp2]
        have hvol_sum :
            (∑ u : HammingWord q n,
                C.indicator (fun _ ↦ (1 : ℝ)) u *
                  ((TauCeti.hammingBallVolume q n R : ℝ) + 1)) =
              ∑ y : HammingWord q n,
                ((∑ w ∈ TauCeti.hammingBall y R, C.indicator (fun _ ↦ (1 : ℝ)) w) +
                  C.indicator (fun _ ↦ (1 : ℝ)) y) := by
          have hswap_ball :
              (∑ y : HammingWord q n,
                  ∑ w ∈ TauCeti.hammingBall y R, C.indicator (fun _ ↦ (1 : ℝ)) w) =
                ∑ u : HammingWord q n,
                  C.indicator (fun _ ↦ (1 : ℝ)) u * (TauCeti.hammingBallVolume q n R : ℝ) := by
            have hexp : ∀ y : HammingWord q n,
                (∑ w ∈ TauCeti.hammingBall y R, C.indicator (fun _ ↦ (1 : ℝ)) w) =
                  ∑ u : HammingWord q n,
                    if u ∈ TauCeti.hammingBall y R then C.indicator (fun _ ↦ (1 : ℝ)) u
                    else 0 := fun y ↦ by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            simp_rw [hexp]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            have hsym : ∀ y : HammingWord q n,
                (if u ∈ TauCeti.hammingBall y R then C.indicator (fun _ ↦ (1 : ℝ)) u else 0) =
                  if y ∈ TauCeti.hammingBall u R then C.indicator (fun _ ↦ (1 : ℝ)) u else 0 :=
              fun y ↦ by simp [TauCeti.mem_hammingBall, hammingDist_comm]
            simp_rw [hsym, ← Finset.sum_filter]
            rw [Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
              TauCeti.card_hammingBall, nsmul_eq_mul]
            simp only [Fintype.card_fin]; ring
          rw [Finset.sum_add_distrib, hswap_ball, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ ↦ by ring
        have hp2_ball :
            (∑ u : HammingWord q n, ∑ v : HammingWord q n,
                C.indicator (fun _ ↦ (1 : ℝ)) u * C.indicator (fun _ ↦ (1 : ℝ)) v *
                  (if v ∈ TauCeti.hammingBall u R then (1 : ℝ) else 0)) =
              ∑ y : HammingWord q n,
                C.indicator (fun _ ↦ (1 : ℝ)) y *
                  ∑ w ∈ TauCeti.hammingBall y R, C.indicator (fun _ ↦ (1 : ℝ)) w := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp_rw [mul_ite, mul_one, mul_zero]
          rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hconst_one : ((q : ℝ) ^ n) = ∑ _y : HammingWord q n, (1 : ℝ) := by
          simp [Fintype.card_pi]
        rw [hvol_sum, hp2_ball, hconst_one]
        have hpointwise :
            (∑ y : HammingWord q n,
                ((∑ w ∈ TauCeti.hammingBall y R, C.indicator (fun _ ↦ (1 : ℝ)) w) +
                  C.indicator (fun _ ↦ (1 : ℝ)) y)) -
              (∑ y : HammingWord q n,
                C.indicator (fun _ ↦ (1 : ℝ)) y *
                  ∑ w ∈ TauCeti.hammingBall y R, C.indicator (fun _ ↦ (1 : ℝ)) w) +
              -(∑ _y : HammingWord q n, (1 : ℝ)) =
            ∑ y : HammingWord q n,
              (1 - C.indicator (fun _ ↦ (1 : ℝ)) y) *
                ((∑ w ∈ TauCeti.hammingBall y R, C.indicator (fun _ ↦ (1 : ℝ)) w) - 1) := by
          rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
        rw [hpointwise]
        refine Finset.sum_nonneg fun y _ ↦ mul_nonneg ?_ ?_
        · dsimp only [Set.indicator]; split_ifs <;> norm_num
        · linarith [sum_ball_indicator_ge_one hC hcov y]
    | inr o =>
      simp only [orbitCoveringSdp, Equiv.symm_apply_apply]
      rw [add_zero, sum_orbitLinCoeff_mul_orbitCodePoint q n C _ (fun g t ↦ by
        rw [ballTripleCount_smul]
        simp only [Prod.smul_fst, Prod.smul_snd, pairOrbitFiberCount_smul,
          (MulAction.injective g).eq_iff])]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [sum_triple_deg2_right q n C (pairOrbitFiberCount q n o)]
      have hdeg3 :
          (∑ t : HammingTriple q n,
              C.indicator (fun _ ↦ (1 : ℝ)) t.1 *
                C.indicator (fun _ ↦ (1 : ℝ)) t.2.1 *
                C.indicator (fun _ ↦ (1 : ℝ)) t.2.2 * ballTripleCount q n R o t) =
            ∑ u : HammingWord q n, ∑ v : HammingWord q n,
              C.indicator (fun _ ↦ (1 : ℝ)) u * C.indicator (fun _ ↦ (1 : ℝ)) v *
                ∑ y ∈ Finset.univ.filter (fun y ↦ orbitOf q n (u, v, y) = o),
                  ∑ w ∈ TauCeti.hammingBall y R, C.indicator (fun _ ↦ (1 : ℝ)) w := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 2
        have hinner : ∀ w : HammingWord q n,
            C.indicator (fun _ ↦ (1 : ℝ)) w * ballTripleCount q n R o (u, v, w) =
              ∑ y ∈ Finset.univ.filter (fun y ↦ orbitOf q n (u, v, y) = o),
                if w ∈ TauCeti.hammingBall y R then C.indicator (fun _ ↦ (1 : ℝ)) w
                else 0 := fun w ↦ by
          simp only [ballTripleCount_apply, ← Finset.sum_filter, Finset.filter_filter,
            Finset.sum_const, nsmul_eq_mul]
          ring
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hdeg3, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun u _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun v _ ↦ ?_
      have hfactor :
          C.indicator (fun _ ↦ (1 : ℝ)) u * C.indicator (fun _ ↦ (1 : ℝ)) v *
              (∑ y ∈ Finset.univ.filter (fun y ↦ orbitOf q n (u, v, y) = o),
                ∑ w ∈ TauCeti.hammingBall y R, C.indicator (fun _ ↦ (1 : ℝ)) w) -
            C.indicator (fun _ ↦ (1 : ℝ)) u * C.indicator (fun _ ↦ (1 : ℝ)) v *
              pairOrbitFiberCount q n o u v =
          (C.indicator (fun _ ↦ (1 : ℝ)) u * C.indicator (fun _ ↦ (1 : ℝ)) v) *
            ∑ y ∈ Finset.univ.filter (fun y ↦ orbitOf q n (u, v, y) = o),
              ((∑ w ∈ TauCeti.hammingBall y R, C.indicator (fun _ ↦ (1 : ℝ)) w) - 1) := by
        simp only [pairOrbitFiberCount_apply, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, mul_one]
        ring
      rw [hfactor]
      refine mul_nonneg (mul_nonneg ?_ ?_) (Finset.sum_nonneg fun y _ ↦ ?_)
      · exact indicator_one_nonneg C u
      · exact indicator_one_nonneg C v
      · linarith [sum_ball_indicator_ge_one hC hcov y]
  · dsimp only [P, orbitCoveringSdp]
    cases finSumFinEquiv.symm b with
    | inl rIdx => exact orbitBlockM1_posSemidef q n C (wordIndexEquiv q n rIdx)
    | inr rIdx => exact orbitBlockM0_posSemidef q n C (wordIndexEquiv q n rIdx)

/-- `orbitCoveringSdp q n R` satisfies `CoveringSdp.IsCubicCoveringRelaxation q n R`. -/
theorem orbitCoveringSdp_isCubicCoveringRelaxation (q n R : ℕ) :
    (orbitCoveringSdp q n R).IsCubicCoveringRelaxation q n R :=
  fun C hC hcov ↦ ⟨orbitCodePoint q n C, orbitCoveringSdp_isPrimalFeasible_of_covering hC hcov⟩

end PrimalFeasibility

/-! ### Dual-certificate covering-code lower bounds and $(6, 8, 4)$ instantiation -/

section DualCoveringBounds

/-- Lower bound on `minCoveringCard q n R ^ 3` from any dual certificate of
`orbitCoveringSdp q n R`. -/
theorem minCoveringCard_cube_ge_of_dual {q n R : ℕ} (hq : 1 ≤ q)
    (cert : SdpDualCertificate (Fintype.card (TripleOrbit q n)) (orbitNumLin q n)
      (q ^ n + q ^ n) (fun _ ↦ 1 + q ^ n))
    (hd : ∀ v, cert.dVec (orbitCoveringSdp q n R) v ≤ (orbitCoveringSdp q n R).c v) :
    -cert.dZero (orbitCoveringSdp q n R) ≤ (TauCeti.minCoveringCard q n R : ℝ) ^ 3 :=
  (orbitCoveringSdp_isCubicCoveringRelaxation q n R).cube_ge_of_dual hq cert hd

/-- Lower bound on `minCoveringCard q n R ^ 3` from a scaled dual certificate of
`orbitCoveringSdp q n R`. -/
theorem minCoveringCard_cube_ge_of_scaled_dual {q n R : ℕ} (hq : 1 ≤ q)
    (cert : SdpDualCertificate (Fintype.card (TripleOrbit q n)) (orbitNumLin q n)
      (q ^ n + q ^ n) (fun _ ↦ 1 + q ^ n))
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hd : ∀ v, θ * cert.dVec (orbitCoveringSdp q n R) v ≤ (orbitCoveringSdp q n R).c v) :
    -(θ * cert.dZero (orbitCoveringSdp q n R)) ≤ (TauCeti.minCoveringCard q n R : ℝ) ^ 3 := by
  have hd' : ∀ v, (cert.scale θ hθ).dVec (orbitCoveringSdp q n R) v ≤
      (orbitCoveringSdp q n R).c v := fun v ↦ by
    rw [SdpDualCertificate.dVec_scale]; exact hd v
  have hbound := minCoveringCard_cube_ge_of_dual hq (cert.scale θ hθ) hd'
  rwa [SdpDualCertificate.dZero_scale] at hbound

/-- Real-cube-root ceiling lower bound on `K_q(n, R)` from a dual certificate of
`orbitCoveringSdp q n R`, guarding principal-branch `Real.rpow` via `max 0 (-d_0)`. -/
theorem ceil_cubeRoot_le_minCoveringCard {q n R : ℕ} (hq : 1 ≤ q)
    (cert : SdpDualCertificate (Fintype.card (TripleOrbit q n)) (orbitNumLin q n)
      (q ^ n + q ^ n) (fun _ ↦ 1 + q ^ n))
    (hd : ∀ v, cert.dVec (orbitCoveringSdp q n R) v ≤ (orbitCoveringSdp q n R).c v) :
    Nat.ceil ((max 0 (-cert.dZero (orbitCoveringSdp q n R))) ^ (1 / 3 : ℝ)) ≤
      TauCeti.minCoveringCard q n R :=
  (orbitCoveringSdp_isCubicCoveringRelaxation q n R).ceil_cubeRoot_le hq cert hd

/-- Direct `Real.rpow` ceiling lower bound when `0 ≤ -cert.dZero (orbitCoveringSdp q n R)`. -/
theorem ceil_cubeRoot_le_minCoveringCard_of_nonneg {q n R : ℕ} (hq : 1 ≤ q)
    (cert : SdpDualCertificate (Fintype.card (TripleOrbit q n)) (orbitNumLin q n)
      (q ^ n + q ^ n) (fun _ ↦ 1 + q ^ n))
    (hd : ∀ v, cert.dVec (orbitCoveringSdp q n R) v ≤ (orbitCoveringSdp q n R).c v)
    (hd0 : 0 ≤ -cert.dZero (orbitCoveringSdp q n R)) :
    Nat.ceil ((-cert.dZero (orbitCoveringSdp q n R)) ^ (1 / 3 : ℝ)) ≤
      TauCeti.minCoveringCard q n R := by
  rw [← max_eq_right hd0]; exact ceil_cubeRoot_le_minCoveringCard hq cert hd

/-- Bundled dual-certificate covering lower bound combining the cubic inequality and the
cube-root ceiling bound. -/
theorem minCoveringCard_ge_ceil_cubeRoot_of_dual {q n R : ℕ} (hq : 1 ≤ q)
    (cert : SdpDualCertificate (Fintype.card (TripleOrbit q n)) (orbitNumLin q n)
      (q ^ n + q ^ n) (fun _ ↦ 1 + q ^ n))
    (hd : ∀ v, cert.dVec (orbitCoveringSdp q n R) v ≤ (orbitCoveringSdp q n R).c v) :
    -cert.dZero (orbitCoveringSdp q n R) ≤ (TauCeti.minCoveringCard q n R : ℝ) ^ 3 ∧
      Nat.ceil ((max 0 (-cert.dZero (orbitCoveringSdp q n R))) ^ (1 / 3 : ℝ)) ≤
        TauCeti.minCoveringCard q n R :=
  ⟨minCoveringCard_cube_ge_of_dual hq cert hd, ceil_cubeRoot_le_minCoveringCard hq cert hd⟩

/-- Exact rational cube-comparison integer bound: if `((M - 1 : ℕ) : ℚ) ^ 3 < -d0_rat` with
`(d0_rat : ℝ) = cert.dZero (orbitCoveringSdp q n R)`, then `M ≤ K_q(n, R)`. -/
theorem rat_cube_bound_le_minCoveringCard {q n R : ℕ} (hq : 1 ≤ q)
    (cert : SdpDualCertificate (Fintype.card (TripleOrbit q n)) (orbitNumLin q n)
      (q ^ n + q ^ n) (fun _ ↦ 1 + q ^ n))
    (hd : ∀ v, cert.dVec (orbitCoveringSdp q n R) v ≤ (orbitCoveringSdp q n R).c v)
    (M : ℕ) (d0_rat : ℚ) (hd0 : (d0_rat : ℝ) = cert.dZero (orbitCoveringSdp q n R))
    (hcube : ((M - 1 : ℕ) : ℚ) ^ 3 < -d0_rat) :
    M ≤ TauCeti.minCoveringCard q n R := by
  rcases Nat.eq_zero_or_pos M with rfl | _
  · exact Nat.zero_le _
  · have hcube_r : (((M - 1 : ℕ) : ℝ) ^ 3) < (TauCeti.minCoveringCard q n R : ℝ) ^ 3 := by
      have hcast : ((M - 1 : ℕ) : ℝ) ^ 3 < -(d0_rat : ℝ) := by exact_mod_cast hcube
      rw [hd0] at hcast; exact hcast.trans_le (minCoveringCard_cube_ge_of_dual hq cert hd)
    by_contra hnot; push Not at hnot
    have hle_nat : TauCeti.minCoveringCard q n R ≤ M - 1 := by omega
    have hle_real : (TauCeti.minCoveringCard q n R : ℝ) ^ 3 ≤ ((M - 1 : ℕ) : ℝ) ^ 3 := by gcongr
    linarith

/-- Scaled exact rational cube-comparison integer bound for rational scaling `0 ≤ θ`. -/
theorem rat_cube_bound_le_minCoveringCard_of_scaled {q n R : ℕ} (hq : 1 ≤ q)
    (cert : SdpDualCertificate (Fintype.card (TripleOrbit q n)) (orbitNumLin q n)
      (q ^ n + q ^ n) (fun _ ↦ 1 + q ^ n))
    {θ : ℚ} (hθ : 0 ≤ θ)
    (hd : ∀ v, (θ : ℝ) * cert.dVec (orbitCoveringSdp q n R) v ≤ (orbitCoveringSdp q n R).c v)
    (M : ℕ) (d0_rat : ℚ) (hd0 : (d0_rat : ℝ) = cert.dZero (orbitCoveringSdp q n R))
    (hcube : ((M - 1 : ℕ) : ℚ) ^ 3 < -(θ * d0_rat)) :
    M ≤ TauCeti.minCoveringCard q n R := by
  have hθr : (0 : ℝ) ≤ θ := Rat.cast_nonneg.mpr hθ
  have hd' : ∀ v, (cert.scale (θ : ℝ) hθr).dVec (orbitCoveringSdp q n R) v ≤
      (orbitCoveringSdp q n R).c v := fun v ↦ by
    rw [SdpDualCertificate.dVec_scale]; exact hd v
  refine rat_cube_bound_le_minCoveringCard hq (cert.scale (θ : ℝ) hθr) hd' M (θ * d0_rat) ?_ hcube
  rw [SdpDualCertificate.dZero_scale, ← hd0]; push_cast; rfl

/-- Telescoping dual certificate for `orbitCoveringSdp q n R` achieving `-d_0 = (q^n / |B_R|)^3`. -/
noncomputable def orbitSphereDualCert (q n R : ℕ) :
    SdpDualCertificate (Fintype.card (TripleOrbit q n)) (orbitNumLin q n)
      (q ^ n + q ^ n) (fun _ ↦ 1 + q ^ n) where
  y k :=
    match finSumFinEquiv.symm k with
    | .inl ⟨0, _⟩ => ((q : ℝ) ^ (2 * n)) / ((TauCeti.hammingBallVolume q n R : ℝ) ^ 3)
    | .inl ⟨1, _⟩ => ((q : ℝ) ^ n) / ((TauCeti.hammingBallVolume q n R : ℝ) ^ 2)
    | .inl ⟨2, _⟩ => ((TauCeti.hammingBallVolume q n R : ℝ))⁻¹
    | .inl ⟨3, _⟩ => 0
    | .inr _ => 0
  Y _ := 0
  y_nonneg k := by
    obtain ⟨k', rfl⟩ := finSumFinEquiv.surjective k
    cases k' with
    | inl j =>
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Equiv.symm_apply_apply]
      · positivity
      · positivity
      · positivity
      · exact le_rfl
    | inr _ => simp only [Equiv.symm_apply_apply, le_refl]
  Y_posSemidef _ := Matrix.PosSemidef.zero

/-- Dual feasibility `dVec ≤ c` and exact dual value `-d_0 = (q^n / |B_R|)^3` for
`orbitSphereDualCert q n R`. -/
theorem orbitSphereDualCert_feasible_and_dZero (q n R : ℕ) :
    (∀ v, (orbitSphereDualCert q n R).dVec (orbitCoveringSdp q n R) v ≤
      (orbitCoveringSdp q n R).c v) ∧
      (orbitSphereDualCert q n R).dZero (orbitCoveringSdp q n R) =
        -(((q : ℝ) ^ n / (TauCeti.hammingBallVolume q n R : ℝ)) ^ 3) := by
  let P := orbitCoveringSdp q n R
  let cert := orbitSphereDualCert q n R
  have hV_pos : (0 : ℝ) < TauCeti.hammingBallVolume q n R :=
    Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos q n R)
  have hpow : (q : ℝ) ^ (2 * n) = ((q : ℝ) ^ n) ^ 2 := by rw [mul_comm 2 n, pow_mul]
  have hy0 : cert.y (finSumFinEquiv (.inl 0)) =
      (q : ℝ) ^ (2 * n) / (TauCeti.hammingBallVolume q n R : ℝ) ^ 3 := by
    simp only [cert, orbitSphereDualCert, Equiv.symm_apply_apply, Fin.isValue]
  have hy1 : cert.y (finSumFinEquiv (.inl 1)) =
      (q : ℝ) ^ n / (TauCeti.hammingBallVolume q n R : ℝ) ^ 2 := by
    simp only [cert, orbitSphereDualCert, Equiv.symm_apply_apply, Fin.isValue]
  have hy2 : cert.y (finSumFinEquiv (.inl 2)) =
      ((TauCeti.hammingBallVolume q n R : ℝ))⁻¹ := by
    simp only [cert, orbitSphereDualCert, Equiv.symm_apply_apply, Fin.isValue]
  have hy3 : cert.y (finSumFinEquiv (.inl 3)) = 0 := by
    simp only [cert, orbitSphereDualCert, Equiv.symm_apply_apply, Fin.isValue]
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [SdpDualCertificate.dVec_apply,
      show ∑ b, Matrix.trace (cert.Y b * P.blockCoeff b v) = 0 by
        simp [cert, orbitSphereDualCert],
      add_zero, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have hright : (∑ o : Fin (Fintype.card (TripleOrbit q n)),
        cert.y (finSumFinEquiv (.inr o)) * P.linCoeff (finSumFinEquiv (.inr o)) v) = 0 := by
      simp [cert, orbitSphereDualCert]
    have hl0 : P.linCoeff (finSumFinEquiv (.inl 0)) v =
        orbitLinCoeff q n (fun t ↦
          if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then (TauCeti.hammingBallVolume q n R : ℝ) else 0) v := by
      simp only [P, orbitCoveringSdp, Equiv.symm_apply_apply, Fin.isValue]
    have hl1 : P.linCoeff (finSumFinEquiv (.inl 1)) v =
        orbitLinCoeff q n (fun t ↦
          (if t.1 = t.2.1 then (TauCeti.hammingBallVolume q n R : ℝ) else 0) -
            (if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then (q : ℝ) ^ n else 0)) v := by
      simp only [P, orbitCoveringSdp, Equiv.symm_apply_apply, Fin.isValue]
    have hl2 : P.linCoeff (finSumFinEquiv (.inl 2)) v =
        orbitLinCoeff q n (fun t ↦
          (TauCeti.hammingBallVolume q n R : ℝ) -
            (if t.1 = t.2.1 then (q : ℝ) ^ n else 0)) v := by
      simp only [P, orbitCoveringSdp, Equiv.symm_apply_apply, Fin.isValue]
    rw [hright, add_zero, Fin.sum_univ_four, hy0, hy1, hy2, hy3, hl0, hl1, hl2, zero_mul, add_zero,
      orbitLinCoeff_apply, orbitLinCoeff_apply, orbitLinCoeff_apply,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have htele : ∀ t : HammingTriple q n,
        ((q : ℝ) ^ (2 * n) / (TauCeti.hammingBallVolume q n R : ℝ) ^ 3 *
            (if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then (TauCeti.hammingBallVolume q n R : ℝ) else 0) +
          (q : ℝ) ^ n / (TauCeti.hammingBallVolume q n R : ℝ) ^ 2 *
            ((if t.1 = t.2.1 then (TauCeti.hammingBallVolume q n R : ℝ) else 0) -
               (if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then (q : ℝ) ^ n else 0))) +
          ((TauCeti.hammingBallVolume q n R : ℝ))⁻¹ *
            ((TauCeti.hammingBallVolume q n R : ℝ) -
              (if t.1 = t.2.1 then (q : ℝ) ^ n else 0)) = 1 := by
      intro t
      rw [hpow]
      split_ifs <;> field_simp [hV_pos.ne'] <;> ring
    simp_rw [htele, Finset.sum_const, nsmul_eq_mul, mul_one, ← orbitCard_def]
    exact le_rfl
  · rw [SdpDualCertificate.dZero_apply,
      show ∑ b, Matrix.trace (cert.Y b * P.blockConst b) = 0 by
        simp [cert, orbitSphereDualCert],
      add_zero, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have hright : (∑ o : Fin (Fintype.card (TripleOrbit q n)),
        cert.y (finSumFinEquiv (.inr o)) * P.linConst (finSumFinEquiv (.inr o))) = 0 := by
      simp [cert, orbitSphereDualCert]
    have hc0 : P.linConst (finSumFinEquiv (.inl 0)) = -((q : ℝ) ^ n) := by
      simp only [P, orbitCoveringSdp, Equiv.symm_apply_apply, Fin.isValue]
    have hc1 : P.linConst (finSumFinEquiv (.inl 1)) = 0 := by
      simp only [P, orbitCoveringSdp, Equiv.symm_apply_apply, Fin.isValue]
    have hc2 : P.linConst (finSumFinEquiv (.inl 2)) = 0 := by
      simp only [P, orbitCoveringSdp, Equiv.symm_apply_apply, Fin.isValue]
    rw [hright, add_zero, Fin.sum_univ_four, hy0, hy1, hy2, hy3, hc0, hc1, hc2, hpow, div_pow]
    ring

/-- End-to-end SDP dual certification on `orbitCoveringSdp 6 8 4` proving `33 ≤ K_6(8, 4)`. -/
theorem orbitCoveringSdp_six_eight_four_bound : 33 ≤ TauCeti.minCoveringCard 6 8 4 := by
  obtain ⟨hd, hd0⟩ := orbitSphereDualCert_feasible_and_dZero 6 8 4
  have hV : TauCeti.hammingBallVolume 6 8 4 = 51491 := by
    simp only [TauCeti.hammingBallVolume_succ, TauCeti.hammingBallVolume_zero_right,
      TauCeti.hammingSphereVolume_def]
    decide
  let d0_rat : ℚ := -(((6 : ℚ) ^ 8 / 51491) ^ 3)
  refine rat_cube_bound_le_minCoveringCard (q := 6) (n := 8) (R := 4) (by decide)
    (orbitSphereDualCert 6 8 4) hd 33 d0_rat ?_ (by norm_num)
  rw [hd0, hV]
  dsimp [d0_rat]
  push_cast
  rfl

end DualCoveringBounds

end Papers.arxiv_2608_19872
