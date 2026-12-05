module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "Quantitative universality for
   products of i.i.d. random matrices", arXiv:2609.10899, https://arxiv.org/abs/2609.10899.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.DiscreteRandomMatrix.FiniteLocalRing
public import Papers.arxiv_2609_10899.MatrixEnsembles

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Nat.Log
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Single-Matrix Universality Input Estimates and Constant Bounds

This module formalizes Section 2.1 of
`arXiv:2609.10899` on top of the canonical single-matrix estimate predicates
(`ProbabilityTheory.SingleMatrixLocalRingEst`, `ProbabilityTheory.SingleMatrixZModRectEst`,
`ProbabilityTheory.LvovLocalRingUniversalityHypothesis`, and
`ProbabilityTheory.kConstantUpperBound`).

## Main declarations

* `Papers.arxiv_2609_10899.residue_pmfLqNorm_le_one`,
  `Papers.arxiv_2609_10899.residue_pmfLqNorm_eq_one_iff`,
  `Papers.arxiv_2609_10899.residue_pmfLInfNorm_le_pmfL2Norm`,
  `Papers.arxiv_2609_10899.residue_pmfLqNorm_one_counterexample`: Remark 2.1.1 `ℓ^q` norm
  bounds modulo `𝔪` and `q = 1` boundary witness.
* `Papers.arxiv_2609_10899.singleMatrixLocalRingEst_of_subgroup`,
  `Papers.arxiv_2609_10899.singleMatrixLocalRingEst_of_sl`: Remark 2.1.2 subgroup enlargement
  from `E_n(R)` to any `H ≤ GL_n(R)` containing `E_n(R)` (such as `SL_n(R)` or `GL_n(R)`).
* `Papers.arxiv_2609_10899.SingleMatrixZModSquareEst`: equation (\ref{eqn: dtvsquare}) for
  square `N × N` matrices over `ZMod (p ^ a)`.
* `Papers.arxiv_2609_10899.singleMatrixZModRectEst_of_localRing`,
  `Papers.arxiv_2609_10899.singleMatrixZModSquareEst_of_rect`: Subsubsection 2.1.1 deductions of
  (\ref{eqn: Main Theorem Part 2}) and (\ref{eqn: dtvsquare}).
* `Papers.arxiv_2609_10899.kConstantDecayExponent`,
  `Papers.arxiv_2609_10899.HasZModFourierDecay`,
  `Papers.arxiv_2609_10899.cConstantUpperBound`: explicit constant bounds
  (\ref{eqn: kconstant bound}) and (\ref{eqn: cconstant bound}), existence of Fourier decay `T`,
  explicit `K` and `C` upper bounds under `LvovLocalRingUniversalityHypothesis`, and Observation
  2.5.1 monotonicity in `a`.

## Source correspondence

* Section 2.1 (`RandomMatrixProducts-FinalDraft.tex`, lines 197–334): equation
  (\ref{eqn: bound from arxivtwo}), Remarks 2.1.1 and 2.1.2, Subsubsections 2.1.1–2.1.3
  ((\ref{eqn: Main Theorem Part 2}), (\ref{eqn: dtvsquare}), (\ref{eqn: kconstant bound}),
  (\ref{eqn: cconstant bound})).
* Subsection 2.5 (lines 621–634): Observation on growth of `C(ξ, a, ε)` with `a`.

## Formalization Notes

* Remark 2.1.1 (`RandomMatrixProducts-FinalDraft.tex`, line 246) claims `‖ξ mod 𝔪‖_q = 1` if
  and only if `ξ mod 𝔪` is concentrated on a single value for all `q`; this holds for `1 < q`
  and `q = ∞` (`residue_pmfLqNorm_eq_one_iff`), whereas at `q = 1` every distribution satisfies
  `‖ξ mod 𝔪‖_1 = 1` (`residue_pmfLqNorm_one_counterexample`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_10899

open scoped BigOperators ENNReal MatrixGroups
open ProbabilityTheory

section Remark211

/-- Remark 2.1.1 (upper bound): for `1 ≤ q`, `‖ξ mod 𝔪‖_q ≤ 1`. -/
theorem residue_pmfLqNorm_le_one
    (R : Type*) [CommRing R] [IsLocalRing R] [Fintype (IsLocalRing.ResidueField R)]
    {q : ℝ} (hq : 1 ≤ q) (ξ : PMF R) :
    pmfLqNorm q (ξ.map (IsLocalRing.residue R)) ≤ 1 :=
  pmfLqNorm_le_one hq _

/-- Remark 2.1.1 (Dirac characterization for `1 < q`): `‖ξ mod 𝔪‖_q = 1` if and only if `ξ` is
concentrated on a single residue class modulo `𝔪`. -/
theorem residue_pmfLqNorm_eq_one_iff
    (R : Type*) [CommRing R] [IsLocalRing R] [Fintype (IsLocalRing.ResidueField R)]
    {q : ℝ} (hq : 1 < q) (ξ : PMF R) :
    pmfLqNorm q (ξ.map (IsLocalRing.residue R)) = 1 ↔ ¬ NotConcentratedModMaximalIdeal R ξ := by
  rw [pmfLqNorm_eq_one_iff hq, notConcentratedModMaximalIdeal_iff, not_forall]
  simp only [not_not]

/-- Remark 2.1.1 (`ℓ^∞` vs `ℓ^2`): `‖ξ mod 𝔪‖_∞ ≤ ‖ξ mod 𝔪‖_2`. -/
theorem residue_pmfLInfNorm_le_pmfL2Norm
    (R : Type*) [CommRing R] [IsLocalRing R] [Fintype (IsLocalRing.ResidueField R)]
    (ξ : PMF R) :
    pmfLInfNorm (ξ.map (IsLocalRing.residue R)) ≤ pmfL2Norm (ξ.map (IsLocalRing.residue R)) :=
  pmfLInfNorm_le_pmfL2Norm _

/-- Remark 2.1.1 (`q = ∞` Dirac characterization): `‖ξ mod 𝔪‖_∞ = 1` if and only if `ξ` is
concentrated on a single residue class modulo `𝔪`. -/
theorem residue_pmfLInfNorm_eq_one_iff
    (R : Type*) [CommRing R] [IsLocalRing R] [Fintype (IsLocalRing.ResidueField R)]
    (ξ : PMF R) :
    pmfLInfNorm (ξ.map (IsLocalRing.residue R)) = 1 ↔ ¬ NotConcentratedModMaximalIdeal R ξ := by
  rw [pmfLInfNorm_eq_one_iff, notConcentratedModMaximalIdeal_iff, not_forall]
  simp only [not_not]

/-- Remark 2.1.1 boundary witness at `q = 1`: over `R = ZMod 2`, the uniform distribution `ξ`
satisfies `‖ξ mod 𝔪‖_1 = 1` even though `ξ` is not concentrated modulo `𝔪`. -/
theorem residue_pmfLqNorm_one_counterexample :
    ∃ ξ : PMF (ZMod 2),
      let _ : Fintype (IsLocalRing.ResidueField (ZMod 2)) :=
        @Fintype.ofFinite _
          (Finite.of_surjective (IsLocalRing.residue (ZMod 2)) Ideal.Quotient.mk_surjective)
      pmfLqNorm 1 (ξ.map (IsLocalRing.residue (ZMod 2))) = 1 ∧
        NotConcentratedModMaximalIdeal (ZMod 2) ξ ∧
        NotAffineProperSubring (ZMod 2) ξ := by
  refine ⟨PMF.uniformFintype (ZMod 2), ?_⟩
  let _ : Fintype (IsLocalRing.ResidueField (ZMod 2)) :=
    @Fintype.ofFinite _
      (Finite.of_surjective (IsLocalRing.residue (ZMod 2)) Ideal.Quotient.mk_surjective)
  refine ⟨pmfLqNorm_one _, ?_, notAffineProperSubring_zmod 2 _⟩
  rw [notConcentratedModMaximalIdeal_iff_exists_unit_diff]
  refine ⟨1, by simp, 0, by simp, ?_⟩
  simp

end Remark211

section Remark212

/-- Remark 2.1.2: if `SingleMatrixLocalRingEst R ξ ε K` holds for the elementary subgroup
`E_n(R)`, then the exact same total variation bound holds when `𝒢_{n,n}` is Haar-distributed on
any subgroup `H : Subgroup (GL (Fin n) R)` containing `E_n(R)` (such as `SL_n(R)` or `GL_n(R)`).
-/
theorem singleMatrixLocalRingEst_of_subgroup
    {R : Type*} [CommRing R] [IsLocalRing R]
    [Fintype R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K)
    {n : ℕ} (hn : 0 < n) (H : Subgroup (GL (Fin n) R))
    (hEH : TauCeti.elementarySubgroup (Fin n) R ≤ H) (m : ℕ) :
    pmfTvDist
        ((iidMatrixPMF m n ξ).bind fun M =>
          (haarSubgroupPMF H).map fun g => M * g.val)
        (uniformMatrixPMF m n R) <
      K * Real.exp (ε * ((m : ℝ) + n)) *
        (Nat.card R : ℝ) ^ max ((m : ℤ) - n) 0 *
        (pmfL2Norm (ξ.map (IsLocalRing.residue R)) ^ m +
          pmfLInfNorm (ξ.map (IsLocalRing.residue R)) ^ n +
          (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ m) := by
  classical
  have hbase := (singleMatrixLocalRingEst_iff.mp hest) m n hn
  have hM : ∀ M : Matrix (Fin m) (Fin n) R,
      (haarSubgroupPMF H).map (fun g => M * g.val) =
        (haarSubgroupPMF H).bind fun h =>
          (haarElementaryPMF n R).map fun e => (M * e.val) * h.val := by
    intro M
    conv_lhs =>
      rw [← haarSubgroupPMF_bind_mul_left (n := n) (R := R) hEH, ← haarElementaryPMF_def,
        PMF.map_bind]
    change ((haarElementaryPMF n R).bind fun e =>
        ((haarSubgroupPMF H).map fun h => e * h).map fun g => M * g.val) =
      (haarSubgroupPMF H).bind fun h =>
        (haarElementaryPMF n R).bind fun e => PMF.pure ((M * e.val) * h.val)
    simp only [PMF.map_comp]
    change ((haarElementaryPMF n R).bind fun e =>
        (haarSubgroupPMF H).bind fun h => PMF.pure (M * (e * h).val)) =
      (haarSubgroupPMF H).bind fun h =>
        (haarElementaryPMF n R).bind fun e => PMF.pure ((M * e.val) * h.val)
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind (haarSubgroupPMF H)) (funext fun h => ?_)
    refine congrArg (PMF.bind (haarElementaryPMF n R)) (funext fun e => ?_)
    simp [Matrix.mul_assoc]
  have hdecomp :
      ((iidMatrixPMF m n ξ).bind fun M => (haarSubgroupPMF H).map fun g => M * g.val) =
        (haarSubgroupPMF H).bind fun h =>
          ((iidMatrixPMF m n ξ).bind fun M =>
            (haarElementaryPMF n R).map fun e => M * e.val).map
            fun Y => Y * h.val := by
    simp_rw [hM]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind (haarSubgroupPMF H)) (funext fun h => ?_)
    rw [PMF.map_bind]
    refine congrArg (PMF.bind (iidMatrixPMF m n ξ)) (funext fun M => ?_)
    rw [PMF.map_comp]
    rfl
  have hunif_decomp :
      uniformMatrixPMF m n R =
        (haarSubgroupPMF H).bind fun h =>
          (uniformMatrixPMF m n R).map fun Y => Y * h.val := by
    have hconst : (fun h : GL (Fin n) R =>
        (uniformMatrixPMF m n R).map fun Y => Y * h.val) =
        fun _ => uniformMatrixPMF m n R :=
      funext fun h => uniformMatrixPMF_map_mul_gl_right m n h
    rw [hconst, PMF.bind_const]
  rw [hdecomp, hunif_decomp]
  exact (pmfTvDist_bind_map_le (haarSubgroupPMF H) _ _ (fun h Y => Y * h.val)).trans_lt hbase

/-- Remark 2.1.2 specialized to `SL_n(R)` over a finite local commutative ring `R`. -/
theorem singleMatrixLocalRingEst_of_sl
    {R : Type*} [CommRing R] [IsLocalRing R]
    [Fintype R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K)
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    pmfTvDist
        ((iidMatrixPMF m n ξ).bind fun M =>
          (haarSLPMF n R).map fun g => M * (g : Matrix (Fin n) (Fin n) R))
        (uniformMatrixPMF m n R) <
      K * Real.exp (ε * ((m : ℝ) + n)) *
        (Nat.card R : ℝ) ^ max ((m : ℤ) - n) 0 *
        (pmfL2Norm (ξ.map (IsLocalRing.residue R)) ^ m +
          pmfLInfNorm (ξ.map (IsLocalRing.residue R)) ^ n +
          (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ m) := by
  classical
  have hpush :
      ((iidMatrixPMF m n ξ).bind fun M =>
        (haarSLPMF n R).map fun g => M * (g : Matrix (Fin n) (Fin n) R)) =
      (iidMatrixPMF m n ξ).bind fun M =>
        (haarSubgroupPMF (Matrix.specialLinearSubgroup n R)).map fun g => M * g.val := by
    refine congrArg (PMF.bind (iidMatrixPMF m n ξ)) (funext fun M => ?_)
    rw [← haarSLPMF_map_toGL, PMF.map_comp]
    change ((haarSLPMF n R).bind fun a => PMF.pure (a : Matrix (Fin n) (Fin n) R)).bind
        (fun g => PMF.pure (M * g)) =
      (haarSLPMF n R).bind fun a =>
        PMF.pure (((fun g => M * g.val) ∘ Matrix.SpecialLinearGroup.toGL) a)
    rw [PMF.bind_bind]
    refine congrArg (PMF.bind (haarSLPMF n R)) (funext fun a => ?_)
    simp [PMF.pure_bind]
  rw [hpush]
  exact singleMatrixLocalRingEst_of_subgroup hest hn
    (Matrix.specialLinearSubgroup n R) (Matrix.elementarySubgroup_le_specialLinearSubgroup n R) m

/-- Remark 2.1.2 specialized to `GL_n(R)` (`H = ⊤`) over a finite local commutative ring `R`. -/
theorem singleMatrixLocalRingEst_of_gl
    {R : Type*} [CommRing R] [IsLocalRing R]
    [Fintype R] [Fintype (IsLocalRing.ResidueField R)]
    {ξ : PMF R} {ε K : ℝ} (hest : SingleMatrixLocalRingEst R ξ ε K)
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    pmfTvDist
        ((iidMatrixPMF m n ξ).bind fun M =>
          (haarSubgroupPMF (⊤ : Subgroup (GL (Fin n) R))).map fun g => M * g.val)
        (uniformMatrixPMF m n R) <
      K * Real.exp (ε * ((m : ℝ) + n)) *
        (Nat.card R : ℝ) ^ max ((m : ℤ) - n) 0 *
        (pmfL2Norm (ξ.map (IsLocalRing.residue R)) ^ m +
          pmfLInfNorm (ξ.map (IsLocalRing.residue R)) ^ n +
          (1 / (ringChar (IsLocalRing.ResidueField R) : ℝ)) ^ m) :=
  singleMatrixLocalRingEst_of_subgroup hest hn ⊤ le_top m

end Remark212

section SpecialCases

/-- Quantitative single-matrix total variation bound specialized to square `N × N` matrices over
`R = ZMod (p ^ a)` and `SL_N(ZMod (p ^ a))`, corresponding to equation (\ref{eqn: dtvsquare}). -/
def SingleMatrixZModSquareEst
    (p a : ℕ) [Fact p.Prime] [NeZero a]
    (ξ : PMF (ZMod (p ^ a))) (ε C : ℝ) : Prop :=
  ∀ (N : ℕ), 0 < N →
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ a) := NeZero.pow
    pmfTvDist
        ((iidMatrixPMF N N ξ).bind fun M =>
          (haarSLPMF N (ZMod (p ^ a))).map fun g =>
            M * (g : Matrix (Fin N) (Fin N) (ZMod (p ^ a))))
        (uniformMatrixPMF N N (ZMod (p ^ a))) <
      C * Real.exp (ε * (N : ℝ)) *
        pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N

/-- Definitional unfolding of `SingleMatrixZModSquareEst`. -/
lemma singleMatrixZModSquareEst_def
    {p a : ℕ} [Fact p.Prime] [NeZero a] [NeZero p] [NeZero (p ^ a)]
    (ξ : PMF (ZMod (p ^ a))) (ε C : ℝ) :
    SingleMatrixZModSquareEst p a ξ ε C =
      (∀ (N : ℕ), 0 < N →
        pmfTvDist
            ((iidMatrixPMF N N ξ).bind fun M =>
              (haarSLPMF N (ZMod (p ^ a))).map fun g =>
                M * (g : Matrix (Fin N) (Fin N) (ZMod (p ^ a))))
            (uniformMatrixPMF N N (ZMod (p ^ a))) <
          C * Real.exp (ε * (N : ℝ)) *
            pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N) := by
  unfold SingleMatrixZModSquareEst
  convert rfl

/-- Unfolding `SingleMatrixZModSquareEst` as an equivalence. -/
@[simp, grind =]
lemma singleMatrixZModSquareEst_iff
    {p a : ℕ} [Fact p.Prime] [NeZero a] [NeZero p] [NeZero (p ^ a)]
    {ξ : PMF (ZMod (p ^ a))} {ε C : ℝ} :
    SingleMatrixZModSquareEst p a ξ ε C ↔
      ∀ (N : ℕ), 0 < N →
        pmfTvDist
            ((iidMatrixPMF N N ξ).bind fun M =>
              (haarSLPMF N (ZMod (p ^ a))).map fun g =>
                M * (g : Matrix (Fin N) (Fin N) (ZMod (p ^ a))))
            (uniformMatrixPMF N N (ZMod (p ^ a))) <
          C * Real.exp (ε * (N : ℝ)) *
            pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N := by
  rw [singleMatrixZModSquareEst_def]

/-- Subsubsection 2.1.1 (first special case): deducing the `ZMod (p ^ a)` rectangular estimate
(\ref{eqn: Main Theorem Part 2}) with `K' = 2 * K` from the general local-ring estimate
(\ref{eqn: bound from arxivtwo}) via Remark 2.1.2 and Cauchy–Schwarz `1 / p ≤ ‖ξ mod p‖_2`. -/
theorem singleMatrixZModRectEst_of_localRing
    {p a : ℕ} [Fact p.Prime] [NeZero a]
    {ξ : PMF (ZMod (p ^ a))} {ε K : ℝ} (hK : 0 ≤ K)
    (hest : SingleMatrixLocalRingEst (ZMod (p ^ a)) ξ ε K) :
    SingleMatrixZModRectEst p a ξ ε (2 * K) := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : NeZero (p ^ a) := NeZero.pow
  let _ : Fintype (IsLocalRing.ResidueField (ZMod (p ^ a))) :=
    @Fintype.ofFinite _
      (Finite.of_surjective (IsLocalRing.residue (ZMod (p ^ a))) Ideal.Quotient.mk_surjective)
  rw [singleMatrixZModRectEst_iff]
  intro m n hn
  have h1 := singleMatrixLocalRingEst_of_sl hest hn m
  let e := ZMod.residueFieldEquivPrime p a
  have hmap :
      ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p)) =
        (ξ.map (IsLocalRing.residue (ZMod (p ^ a)))).map e := by
    rw [PMF.map_comp]
    congr 1
    ext x
    simp [e]
  have heval : ∀ y : IsLocalRing.ResidueField (ZMod (p ^ a)),
      ((ξ.map (IsLocalRing.residue (ZMod (p ^ a)))).map e) (e y) =
        (ξ.map (IsLocalRing.residue (ZMod (p ^ a)))) y := by
    intro y
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single y]
    · simp
    · intro x _ hx
      have hne : e y ≠ e x := fun h => hx (e.injective h).symm
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hl2 :
      pmfL2Norm (ξ.map (IsLocalRing.residue (ZMod (p ^ a)))) =
        pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) := by
    rw [hmap, pmfL2Norm_def, pmfL2Norm_def]
    congr 1
    refine Eq.trans ?_ (e.toEquiv.sum_comp (fun z =>
      (((ξ.map (IsLocalRing.residue (ZMod (p ^ a)))).map e) z).toReal ^ 2))
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← heval y]
    rfl
  have hlinf :
      pmfLInfNorm (ξ.map (IsLocalRing.residue (ZMod (p ^ a)))) =
        pmfLInfNorm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) := by
    rw [hmap]
    refine le_antisymm ?_ ?_
    · rw [pmfLInfNorm_def, Finset.sup'_le_iff]
      intro y _
      rw [← heval y]
      exact pmf_toReal_le_pmfLInfNorm _ (e y)
    · rw [pmfLInfNorm_def, Finset.sup'_le_iff]
      intro z _
      have hev : ((ξ.map (IsLocalRing.residue (ZMod (p ^ a)))).map e) z =
          (ξ.map (IsLocalRing.residue (ZMod (p ^ a)))) (e.symm z) := by
        simpa using heval (e.symm z)
      rw [hev]
      exact pmf_toReal_le_pmfLInfNorm _ (e.symm z)
  have hp_char : ringChar (IsLocalRing.ResidueField (ZMod (p ^ a))) = p :=
    ZMod.ringChar_residueField_primePow p a
  have hcard : Nat.card (ZMod (p ^ a)) = p ^ a := Nat.card_zmod (p ^ a)
  have hcs :
      (1 / (p : ℝ)) ^ m ≤
        pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ m := by
    refine pow_le_pow_left₀ (by positivity) ?_ m
    have h1 : (1 / (Fintype.card (ZMod p) : ℝ)) ≤
        pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) :=
      one_div_card_le_pmfL2Norm _
    simpa [ZMod.card] using h1
  have hzpow :
      ((Nat.card (ZMod (p ^ a)) : ℝ) ^ max ((m : ℤ) - n) 0) =
        (p : ℝ) ^ max ((a : ℤ) * ((m : ℤ) - n)) 0 := by
    rw [hcard]
    push_cast
    rw [← zpow_natCast (p : ℝ) a, ← zpow_mul]
    congr 1
    by_cases hmn : 0 ≤ (m : ℤ) - n
    · have ha0 : (0 : ℤ) ≤ a := Int.natCast_nonneg a
      rw [max_eq_left hmn, max_eq_left (mul_nonneg ha0 hmn), mul_comm]
    · push Not at hmn
      have ha0 : (0 : ℤ) ≤ a := Int.natCast_nonneg a
      rw [max_eq_right hmn.le, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha0 hmn.le)]
      simp
  rw [hl2, hlinf, hp_char, hzpow] at h1
  refine h1.trans_le ?_
  have hexp_nn : 0 ≤ Real.exp (ε * ((m : ℝ) + n)) := Real.exp_nonneg _
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpz_nn : 0 ≤ (p : ℝ) ^ max ((a : ℤ) * ((m : ℤ) - n)) 0 := by positivity
  have hl2_nn : 0 ≤ pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ m :=
    pow_nonneg (pmfL2Norm_nonneg _) m
  have hlinf_nn :
      0 ≤ pmfLInfNorm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ n :=
    pow_nonneg (pmfLInfNorm_nonneg _) n
  let l2 : ℝ :=
    pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p)))
  let linf : ℝ :=
    pmfLInfNorm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p)))
  change K * Real.exp (ε * ((m : ℝ) + n)) * (p : ℝ) ^ max ((a : ℤ) * ((m : ℤ) - n)) 0 *
      (l2 ^ m + linf ^ n + (1 / (p : ℝ)) ^ m) ≤
    (2 * K) * Real.exp (ε * ((m : ℝ) + n)) * (p : ℝ) ^ max ((a : ℤ) * ((m : ℤ) - n)) 0 *
      (l2 ^ m + linf ^ n)
  have hsum_le : l2 ^ m + linf ^ n + l2 ^ m ≤ 2 * (l2 ^ m + linf ^ n) := by linarith
  calc
    K * Real.exp (ε * ((m : ℝ) + n)) * (p : ℝ) ^ max ((a : ℤ) * ((m : ℤ) - n)) 0 *
        (l2 ^ m + linf ^ n + (1 / (p : ℝ)) ^ m)
      ≤ K * Real.exp (ε * ((m : ℝ) + n)) * (p : ℝ) ^ max ((a : ℤ) * ((m : ℤ) - n)) 0 *
          (l2 ^ m + linf ^ n + l2 ^ m) := by gcongr
    _ ≤ K * Real.exp (ε * ((m : ℝ) + n)) * (p : ℝ) ^ max ((a : ℤ) * ((m : ℤ) - n)) 0 *
          (2 * (l2 ^ m + linf ^ n)) := by gcongr
    _ = (2 * K) * Real.exp (ε * ((m : ℝ) + n)) * (p : ℝ) ^ max ((a : ℤ) * ((m : ℤ) - n)) 0 *
          (l2 ^ m + linf ^ n) := by ring

/-- Subsubsection 2.1.1 (second special case): deducing the square-matrix bound
(\ref{eqn: dtvsquare}) with `C(a, ξ, ε) = 2 * K(a, ξ, ε / 2)` from the rectangular bound
(\ref{eqn: Main Theorem Part 2}) using Remark 2.1.1 (`‖ξ mod p‖_∞ ≤ ‖ξ mod p‖_2`). -/
theorem singleMatrixZModSquareEst_of_rect
    {p a : ℕ} [Fact p.Prime] [NeZero a]
    {ξ : PMF (ZMod (p ^ a))} {ε K : ℝ} (hK : 0 ≤ K)
    (hrect : SingleMatrixZModRectEst p a ξ (ε / 2) K) :
    SingleMatrixZModSquareEst p a ξ ε (2 * K) := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : NeZero (p ^ a) := NeZero.pow
  rw [singleMatrixZModSquareEst_iff]
  rw [singleMatrixZModRectEst_iff] at hrect
  intro N hN
  have h1 := hrect N N hN
  have hexp : (ε / 2) * ((N : ℝ) + (N : ℝ)) = ε * (N : ℝ) := by ring
  have hmax : max ((a : ℤ) * ((N : ℤ) - (N : ℤ))) 0 = 0 := by simp
  have hinf_le :
      pmfLInfNorm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N ≤
        pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N :=
    pow_le_pow_left₀ (pmfLInfNorm_nonneg _) (pmfLInfNorm_le_pmfL2Norm _) N
  refine h1.trans_le ?_
  rw [hexp, hmax, zpow_zero, mul_one]
  have hexp_nn : 0 ≤ Real.exp (ε * (N : ℝ)) := Real.exp_nonneg _
  calc
    K * Real.exp (ε * (N : ℝ)) *
        (pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N +
          pmfLInfNorm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N)
      ≤ K * Real.exp (ε * (N : ℝ)) *
          (pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N +
            pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N) := by
          gcongr
    _ = (2 * K) * Real.exp (ε * (N : ℝ)) *
          pmfL2Norm (ξ.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) ^ N := by
          ring

end SpecialCases

section ConstantEstimates

/-- The exponent `T` defined in equation (\ref{eqn: kconstant bound}) as the product of
`log_p(#R)` and `⌈log(ε / #R) / log(maxNonUnitFourierNorm ξ)⌉` for an `R`-valued random variable `ξ`
on a finite local ring `R` of residue characteristic `p`. -/
noncomputable def kConstantDecayExponent
    (R : Type*) [CommRing R] [IsLocalRing R] [Fintype R] (ξ : PMF R) (ε : ℝ) : ℝ :=
  (Real.log (Fintype.card R) / Real.log (ringChar (IsLocalRing.ResidueField R))) *
    (⌈Real.log (ε / Fintype.card R) / Real.log (maxNonUnitFourierNorm ξ)⌉₊ : ℝ)

/-- Definitional unfolding of `kConstantDecayExponent`. -/
lemma kConstantDecayExponent_def
    (R : Type*) [CommRing R] [IsLocalRing R] [Fintype R] (ξ : PMF R) (ε : ℝ) :
    kConstantDecayExponent R ξ ε =
      (Real.log (Fintype.card R) / Real.log (ringChar (IsLocalRing.ResidueField R))) *
        (⌈Real.log (ε / Fintype.card R) / Real.log (maxNonUnitFourierNorm ξ)⌉₊ : ℝ) := by
  unfold kConstantDecayExponent
  rfl

/-- Subsubsection 2.1.2 (equation (\ref{eqn: kconstant bound})): under
`LvovLocalRingUniversalityHypothesis` and `NotAffineProperSubring R ξ`, when
`0 < maxNonUnitFourierNorm ξ` (so the denominator `log(maxNonUnitFourierNorm ξ)` is nonzero), for
every `ε > 0` there exists `K > 0` satisfying `SingleMatrixLocalRingEst R ξ ε K` and
`K ≤ kConstantUpperBound R (kConstantDecayExponent R ξ ε) ε`. -/
theorem exists_kConstant_bound_of_lvov.{v}
    (hlvov : LvovLocalRingUniversalityHypothesis.{v})
    {R : Type v} [CommRing R] [IsLocalRing R] [Fintype R]
    {ξ : PMF R} (haff : NotAffineProperSubring R ξ)
    (hρ_pos : 0 < maxNonUnitFourierNorm ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ SingleMatrixLocalRingEst R ξ ε K ∧
      K ≤ kConstantUpperBound R (kConstantDecayExponent R ξ ε) ε := by
  obtain ⟨hgen, _⟩ := lvovLocalRingUniversalityHypothesis_iff.mp hlvov
  obtain ⟨K, hKpos, hest, hKbound⟩ := hgen ξ haff hε
  let m : ℕ := ⌈Real.log (ε / Fintype.card R) / Real.log (maxNonUnitFourierNorm ξ)⌉₊
  have hm_decay : ∀ χ : AddChar R ℂ, ‖pmfAddCharExpect ξ χ‖ < 1 →
      ‖pmfAddCharExpect ξ χ‖ ^ m ≤ ε / Nat.card R := by
    intro χ hχ
    have hcard_eq : (Nat.card R : ℝ) = Fintype.card R := by
      exact_mod_cast Nat.card_eq_fintype_card
    rw [hcard_eq]
    have hcard_pos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
    have hquot_pos : 0 < ε / Fintype.card R := div_pos hε hcard_pos
    have hρ := maxNonUnitFourierNorm_mem_Ico ξ
    have hle_ρ := norm_pmfAddCharExpect_le_maxNonUnitFourierNorm ξ hχ
    have hlogρ_neg : Real.log (maxNonUnitFourierNorm ξ) < 0 := Real.log_neg hρ_pos hρ.2
    have hm_ge : Real.log (ε / Fintype.card R) / Real.log (maxNonUnitFourierNorm ξ) ≤ m :=
      Nat.le_ceil _
    have hmul_le : (m : ℝ) * Real.log (maxNonUnitFourierNorm ξ) ≤
        Real.log (ε / Fintype.card R) := by
      have := mul_le_mul_of_nonpos_right hm_ge hlogρ_neg.le
      rwa [div_mul_cancel₀ _ hlogρ_neg.ne] at this
    have hpow_ρ : (maxNonUnitFourierNorm ξ) ^ m ≤ ε / Fintype.card R := by
      rw [← Real.rpow_natCast, ← Real.log_le_log_iff (Real.rpow_pos_of_pos hρ_pos _) hquot_pos,
        Real.log_rpow hρ_pos]
      exact hmul_le
    exact (pow_le_pow_left₀ (norm_nonneg _) hle_ρ m).trans hpow_ρ
  refine ⟨K, hKpos, hest, ?_⟩
  have hKb := hKbound m hm_decay
  have hcard_eq : (Nat.card R : ℝ) = Fintype.card R := by
    exact_mod_cast Nat.card_eq_fintype_card
  rw [kConstantDecayExponent_def]
  rw [hcard_eq] at hKb
  exact hKb

/-- Subsubsection 2.1.2 edge case (`maxNonUnitFourierNorm ξ = 0`, e.g. uniform distribution):
taking `m = 1` gives `T = log_p(#R)` without dividing by `log 0`. -/
theorem exists_kConstant_bound_of_lvov_of_maxNonUnitFourierNorm_eq_zero.{v}
    (hlvov : LvovLocalRingUniversalityHypothesis.{v})
    {R : Type v} [CommRing R] [IsLocalRing R] [Fintype R]
    {ξ : PMF R} (haff : NotAffineProperSubring R ξ)
    (hρ_zero : maxNonUnitFourierNorm ξ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ SingleMatrixLocalRingEst R ξ ε K ∧
      K ≤ kConstantUpperBound R
        (Real.log (Fintype.card R) / Real.log (ringChar (IsLocalRing.ResidueField R))) ε := by
  obtain ⟨hgen, _⟩ := lvovLocalRingUniversalityHypothesis_iff.mp hlvov
  obtain ⟨K, hKpos, hest, hKbound⟩ := hgen ξ haff hε
  have hm_decay : ∀ χ : AddChar R ℂ, ‖pmfAddCharExpect ξ χ‖ < 1 →
      ‖pmfAddCharExpect ξ χ‖ ^ 1 ≤ ε / Nat.card R := by
    intro χ hχ
    have hle0 : ‖pmfAddCharExpect ξ χ‖ ≤ 0 :=
      (norm_pmfAddCharExpect_le_maxNonUnitFourierNorm ξ hχ).trans_eq hρ_zero
    have hzero : ‖pmfAddCharExpect ξ χ‖ = 0 := le_antisymm hle0 (norm_nonneg _)
    rw [pow_one, hzero]
    positivity
  refine ⟨K, hKpos, hest, ?_⟩
  have hKb := hKbound 1 hm_decay
  have hcard_eq : (Nat.card R : ℝ) = Fintype.card R := by
    exact_mod_cast Nat.card_eq_fintype_card
  simpa [hcard_eq] using hKb

/-- The Fourier decay condition in Subsubsection 2.1.3 for `T : ℕ` over `ZMod (p ^ a)`:
for every integer `m` not divisible by `p ^ a`, `|𝔼[exp(2πi m ξ / p^a)]|^T ≤ ε / (2 p^a)`. -/
def HasZModFourierDecay (p a T : ℕ) [NeZero (p ^ a)]
    (ξ : PMF (ZMod (p ^ a))) (ε : ℝ) : Prop :=
  ∀ m : ℤ, ¬ ((p ^ a : ℤ) ∣ m) →
    ‖∑ x : ZMod (p ^ a),
      ((ξ x).toReal : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (m * (x.val : ℤ)) / (p ^ a : ℕ))‖ ^ T ≤
      ε / (2 * (p ^ a : ℕ))

/-- Definitional unfolding of `HasZModFourierDecay`. -/
lemma hasZModFourierDecay_def (p a T : ℕ) [NeZero (p ^ a)]
    (ξ : PMF (ZMod (p ^ a))) (ε : ℝ) :
    HasZModFourierDecay p a T ξ ε =
      (∀ m : ℤ, ¬ ((p ^ a : ℤ) ∣ m) →
        ‖∑ x : ZMod (p ^ a),
          ((ξ x).toReal : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (m * (x.val : ℤ)) / (p ^ a : ℕ))‖ ^ T ≤
          ε / (2 * (p ^ a : ℕ))) := by
  unfold HasZModFourierDecay
  rfl

/-- Unfolding `HasZModFourierDecay` as an equivalence. -/
@[simp, grind =]
lemma hasZModFourierDecay_iff (p a T : ℕ) [NeZero (p ^ a)]
    (ξ : PMF (ZMod (p ^ a))) (ε : ℝ) :
    HasZModFourierDecay p a T ξ ε ↔
      ∀ m : ℤ, ¬ ((p ^ a : ℤ) ∣ m) →
        ‖∑ x : ZMod (p ^ a),
          ((ξ x).toReal : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (m * (x.val : ℤ)) / (p ^ a : ℕ))‖ ^ T ≤
          ε / (2 * (p ^ a : ℕ)) := by
  rw [hasZModFourierDecay_def]

/-- Characterization of the explicit exponential sum in `HasZModFourierDecay` as
`pmfAddCharExpect ξ (ZMod.stdAddChar.mulShift m)`. -/
private lemma zmod_fourier_sum_eq_pmfAddCharExpect
    (p a : ℕ) [NeZero (p ^ a)] (ξ : PMF (ZMod (p ^ a))) (m : ℤ) :
    (∑ x : ZMod (p ^ a),
      ((ξ x).toReal : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (m * (x.val : ℤ)) / (p ^ a : ℕ))) =
      pmfAddCharExpect ξ (ZMod.stdAddChar.mulShift (m : ZMod (p ^ a))) := by
  rw [pmfAddCharExpect_def]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [AddChar.mulShift_apply]
  have hmul : (m : ZMod (p ^ a)) * x = ((m * (x.val : ℤ) : ℤ) : ZMod (p ^ a)) := by
    push_cast
    simp
  rw [hmul, ZMod.stdAddChar_coe]
  push_cast
  ring_nf

/-- Under `NotConcentratedModMaximalIdeal (ZMod (p ^ a)) ξ`, for every `ε > 0` there exists
`T : ℕ` satisfying `HasZModFourierDecay p a T ξ ε` as well as the character-norm bound for all
non-unit Fourier coefficients. -/
theorem exists_hasZModFourierDecay
    {p a : ℕ} [Fact p.Prime] [NeZero a] [NeZero (p ^ a)]
    {ξ : PMF (ZMod (p ^ a))} (hnc : NotConcentratedModMaximalIdeal (ZMod (p ^ a)) ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 0 < T ∧ HasZModFourierDecay p a T ξ ε ∧
      ∀ χ : AddChar (ZMod (p ^ a)) ℂ, ‖pmfAddCharExpect ξ χ‖ < 1 →
        ‖pmfAddCharExpect ξ χ‖ ^ T ≤ (ε / 2) / p ^ a := by
  have hρ := maxNonUnitFourierNorm_mem_Ico ξ
  have hp_pos : (0 : ℝ) < (p ^ a : ℕ) := Nat.cast_pos.mpr (pow_pos (Fact.out : p.Prime).pos a)
  have hδ : 0 < (ε / 2) / (p ^ a : ℕ) := by positivity
  have htend : Filter.Tendsto (fun n : ℕ => (maxNonUnitFourierNorm ξ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1 hρ.2
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (maxNonUnitFourierNorm ξ) ^ n ≤ (ε / 2) / (p ^ a : ℕ) :=
    htend.eventually (Iic_mem_nhds hδ)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N0, hN0⟩ := hev
  let T := max N0 1
  have hT_pos : 0 < T := lt_of_lt_of_le Nat.one_pos (le_max_right N0 1)
  have hT_bound : (maxNonUnitFourierNorm ξ) ^ T ≤ (ε / 2) / (p ^ a : ℕ) :=
    hN0 T (le_max_left N0 1)
  have hchar_bound : ∀ χ : AddChar (ZMod (p ^ a)) ℂ,
      ‖pmfAddCharExpect ξ χ‖ < 1 → ‖pmfAddCharExpect ξ χ‖ ^ T ≤ (ε / 2) / p ^ a := by
    intro χ hχ
    have h1 : ‖pmfAddCharExpect ξ χ‖ ≤ maxNonUnitFourierNorm ξ :=
      norm_pmfAddCharExpect_le_maxNonUnitFourierNorm ξ hχ
    have h2 : ‖pmfAddCharExpect ξ χ‖ ^ T ≤ (maxNonUnitFourierNorm ξ) ^ T :=
      pow_le_pow_left₀ (norm_nonneg _) h1 T
    simpa using h2.trans hT_bound
  refine ⟨T, hT_pos, ?_, hchar_bound⟩
  rw [hasZModFourierDecay_iff]
  intro m hm
  rw [zmod_fourier_sum_eq_pmfAddCharExpect]
  have hdiff : ∃ x₁ ∈ ξ.support, ∃ x₂ ∈ ξ.support, IsUnit (x₁ - x₂) :=
    (notConcentratedModMaximalIdeal_iff_exists_unit_diff (ZMod (p ^ a)) ξ).mp hnc
  have hm_ne : (m : ZMod (p ^ a)) ≠ 0 := by
    rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hχ_ne1 : ZMod.stdAddChar.mulShift (m : ZMod (p ^ a)) ≠ 1 :=
    (ZMod.isPrimitive_stdAddChar (p ^ a)) hm_ne
  have hχ_ne0 : ZMod.stdAddChar.mulShift (m : ZMod (p ^ a)) ≠ 0 := fun h => hχ_ne1 h
  have hlt1 := norm_pmfAddCharExpect_lt_one_of_isUnit_diff hdiff hχ_ne0
  have hle := hchar_bound _ hlt1
  have hrhs : (ε / 2) / (p : ℝ) ^ a = ε / (2 * ((p ^ a : ℕ) : ℝ)) := by
    push_cast
    ring
  rwa [← hrhs]

/-- The explicit upper bound `2 * (a + 1)^2 * p^{a^2 * T} * sup_{j>0} (j^{aT} + 1)/(1 + ε/2)^j`
on `C(ξ, a, ε)` from equation (\ref{eqn: cconstant bound}). -/
noncomputable def cConstantUpperBound (p a T : ℕ) (ε : ℝ) : ℝ :=
  2 * ((a + 1 : ℝ) ^ 2) * ((p : ℝ) ^ (a ^ 2 * T)) *
    polyOverExpSup ((a * T : ℕ) : ℝ) (ε / 2)

/-- Definitional unfolding of `cConstantUpperBound`. -/
lemma cConstantUpperBound_def (p a T : ℕ) (ε : ℝ) :
    cConstantUpperBound p a T ε =
      2 * ((a + 1 : ℝ) ^ 2) * ((p : ℝ) ^ (a ^ 2 * T)) *
        polyOverExpSup ((a * T : ℕ) : ℝ) (ε / 2) := by
  unfold cConstantUpperBound
  rfl

/-- Relating `cConstantUpperBound p a T ε` to
`2 * kConstantUpperBound (ZMod (p ^ a)) (a * T) (ε / 2)`. -/
theorem cConstantUpperBound_eq_two_mul_kConstantUpperBound
    (p a T : ℕ) [Fact p.Prime] (ε : ℝ) :
    cConstantUpperBound p a T ε =
      2 * kConstantUpperBound (ZMod (p ^ a)) ((a * T : ℕ) : ℝ) (ε / 2) := by
  rw [cConstantUpperBound_def, kConstantUpperBound_def, ZMod.card_addSubgroup_primePow p a,
    Nat.card_zmod (p ^ a)]
  have hpow : ((p ^ a : ℕ) : ℝ) ^ ((a * T : ℕ) : ℝ) = (p : ℝ) ^ (a ^ 2 * T) := by
    rw [Real.rpow_natCast, Nat.cast_pow, ← pow_mul, show a * (a * T) = a ^ 2 * T by ring]
  rw [hpow]
  push_cast
  ring

/-- Deduction of the explicit constant bound (\ref{eqn: cconstant bound}) on `C(ξ, a, ε)` from
`LvovLocalRingUniversalityHypothesis` and `HasZModFourierDecay p a T ξ ε`. -/
theorem exists_cConstant_bound_of_lvov
    (hlvov : LvovLocalRingUniversalityHypothesis)
    {p a T : ℕ} [Fact p.Prime] [NeZero a] [NeZero (p ^ a)]
    {ξ : PMF (ZMod (p ^ a))}
    {ε : ℝ} (hε : 0 < ε) (hdec : HasZModFourierDecay p a T ξ ε) :
    ∃ C : ℝ, 0 < C ∧ SingleMatrixZModSquareEst p a ξ ε C ∧ C ≤ cConstantUpperBound p a T ε := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨_, hzmod⟩ := lvovLocalRingUniversalityHypothesis_iff.mp hlvov
  obtain ⟨K, hKpos, hrect, hKbound⟩ := hzmod p a ξ (half_pos hε)
  have hdecay_chars : ∀ χ : AddChar (ZMod (p ^ a)) ℂ,
      ‖pmfAddCharExpect ξ χ‖ < 1 → ‖pmfAddCharExpect ξ χ‖ ^ T ≤ (ε / 2) / p ^ a := by
    intro χ hχ
    have hbij : Function.Bijective (ZMod.stdAddChar (N := p ^ a)).mulShift := by
      rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
      exact ⟨AddChar.to_mulShift_inj_of_isPrimitive (ZMod.isPrimitive_stdAddChar (p ^ a)), rfl⟩
    obtain ⟨z, hz⟩ := hbij.2 χ
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
    have hχ_ne0 : χ ≠ 0 := by
      intro hzero
      have hval : pmfAddCharExpect ξ (0 : AddChar (ZMod (p ^ a)) ℂ) = 1 := by
        rw [pmfAddCharExpect_def]
        have h1 : ∀ x : ZMod (p ^ a), ((ξ x).toReal : ℂ) * (0 : AddChar (ZMod (p ^ a)) ℂ) x =
            ((ξ x).toReal : ℂ) := fun x => by simp
        simp_rw [h1, ← Complex.ofReal_sum, ξ.sum_toReal_eq_one, Complex.ofReal_one]
      rw [hzero, hval, norm_one] at hχ
      exact lt_irrefl _ hχ
    have hm_ndvd : ¬ ((p ^ a : ℤ) ∣ m) := by
      intro hdvd
      have hm0 : (m : ZMod (p ^ a)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m (p ^ a)).mpr hdvd
      apply hχ_ne0
      rw [← hz, hm0, AddChar.mulShift_zero]
      rfl
    have hd := (hasZModFourierDecay_iff p a T ξ ε).mp hdec m hm_ndvd
    rw [zmod_fourier_sum_eq_pmfAddCharExpect, hz] at hd
    have hrhs : ε / (2 * ((p ^ a : ℕ) : ℝ)) = (ε / 2) / (p : ℝ) ^ a := by
      push_cast
      ring
    rwa [hrhs] at hd
  have hKle : K ≤ kConstantUpperBound (ZMod (p ^ a)) ((a * T : ℕ) : ℝ) (ε / 2) :=
    hKbound T hdecay_chars
  refine ⟨2 * K, by positivity, singleMatrixZModSquareEst_of_rect hKpos.le hrect, ?_⟩
  rw [cConstantUpperBound_eq_two_mul_kConstantUpperBound]
  linarith

/-- Observation 2.5.1: for fixed `p ≥ 1`, `T : ℕ`, and `ε > 0`, `cConstantUpperBound p a T ε` is
monotone nondecreasing in `a`. -/
theorem cConstantUpperBound_mono_a {p T : ℕ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε)
    {a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) :
    cConstantUpperBound p a₁ T ε ≤ cConstantUpperBound p a₂ T ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hsup_le : polyOverExpSup ((a₁ * T : ℕ) : ℝ) (ε / 2) ≤
      polyOverExpSup ((a₂ * T : ℕ) : ℝ) (ε / 2) := by
    refine polyOverExpSup_mono_exp ?_ hε2
    exact_mod_cast Nat.mul_le_mul_right T ha
  have h1 : ((a₁ + 1 : ℝ) ^ 2) ≤ ((a₂ + 1 : ℝ) ^ 2) := by
    have ha' : (a₁ : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast ha
    nlinarith
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h2 : (p : ℝ) ^ (a₁ ^ 2 * T) ≤ (p : ℝ) ^ (a₂ ^ 2 * T) :=
    pow_le_pow_right₀ hp1 (Nat.mul_le_mul_right T (Nat.pow_le_pow_left ha 2))
  have hsup_nonneg : 0 ≤ polyOverExpSup ((a₁ * T : ℕ) : ℝ) (ε / 2) :=
    polyOverExpSup_nonneg hε2
  rw [cConstantUpperBound_def, cConstantUpperBound_def]
  gcongr

/-- Observation 2.5.1 (exponential term invariance): for `1 ≤ a ≤ b` and a compatible reduction
`ξ_a = ξ_b.map (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)))`, the residue distribution modulo
`p` is identical at levels `a` and `b`, so `‖ξ_a mod p‖_2`, `‖ξ_a mod p‖_∞`, and
`NotConcentratedModMaximalIdeal` are independent of `a`. -/
theorem zmod_pow_residue_norms_invariant
    {p a b : ℕ} [Fact p.Prime] [NeZero a] [NeZero b] (hab : a ≤ b)
    (ξ_b : PMF (ZMod (p ^ b))) :
    let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ a) := NeZero.pow
    let _ : NeZero (p ^ b) := NeZero.pow
    let ξ_a : PMF (ZMod (p ^ a)) :=
      ξ_b.map (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)))
    pmfL2Norm (ξ_a.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) =
        pmfL2Norm (ξ_b.map (ZMod.castHom (dvd_pow_self p (NeZero.ne b)) (ZMod p))) ∧
      pmfLInfNorm (ξ_a.map (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p))) =
        pmfLInfNorm (ξ_b.map (ZMod.castHom (dvd_pow_self p (NeZero.ne b)) (ZMod p))) ∧
      (NotConcentratedModMaximalIdeal (ZMod (p ^ a)) ξ_a ↔
        NotConcentratedModMaximalIdeal (ZMod (p ^ b)) ξ_b) := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : NeZero (p ^ a) := NeZero.pow
  let _ : NeZero (p ^ b) := NeZero.pow
  have hcomp :
      ((ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p) : ZMod (p ^ a) → ZMod p) ∘
        ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a))) =
      (ZMod.castHom (dvd_pow_self p (NeZero.ne b)) (ZMod p) : ZMod (p ^ b) → ZMod p) := by
    ext x
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    simp
  have hmap :
      (ξ_b.map (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a)))).map
          (ZMod.castHom (dvd_pow_self p (NeZero.ne a)) (ZMod p)) =
        ξ_b.map (ZMod.castHom (dvd_pow_self p (NeZero.ne b)) (ZMod p)) := by
    rw [PMF.map_comp, hcomp]
  refine ⟨by rw [hmap], by rw [hmap], ?_⟩
  rw [notConcentratedModMaximalIdeal_zmod_iff, notConcentratedModMaximalIdeal_zmod_iff, hmap]

/-- Observation 2.5.1 (rapid growth of the constant bound): `cConstantUpperBound p a T ε`
is bounded below by `2 * (a + 1)^2 * p^{a^2 T} * (2 / (1 + ε / 2))`, showing `p^{a^2 T}` growth
with `a`. -/
theorem cConstantUpperBound_ge_base (p a T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    2 * ((a + 1 : ℝ) ^ 2) * ((p : ℝ) ^ (a ^ 2 * T)) * (2 / (1 + ε / 2)) ≤
      cConstantUpperBound p a T ε := by
  have hsup := two_div_le_polyOverExpSup (s := ((a * T : ℕ) : ℝ)) (half_pos hε)
  rw [cConstantUpperBound_def]
  gcongr

end ConstantEstimates

end Papers.arxiv_2609_10899
