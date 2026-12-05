module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Mokhtar, Noboru Inoue, Takashi
   Tsuchimochi, "Classically Driven Hybrid Quantum Algorithms with Sequential Givens Rotations
   for Reduced Measurement Cost", arXiv:2603.08025, https://arxiv.org/abs/2603.08025. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08025.FermionicRankTruncation
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Multiset.Sort
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cumulant Decomposition, Monte Carlo Sampling, Angle Merging, and Statistical Diagnostics

Formalizes Sections 2.5.2 (`main.tex:474-518`, Eqs. `Yanai_Chan_3bodyRDM`, `eq:39`), 2.6
(`main.tex:520-550`, Eqs. `eq:c_tilde`, `eq:proba_dist`), 2.7 (`main.tex:565-584`, Eq. `eq:merge`),
and 3.1.3 (`main.tex:727-768`, Eqs. `eq:shannon_entropy`, `eq:participation_ratio`, `eq:topk_mass`)
of Mokhtar–Inoue–Tsuchimochi (`arXiv:2603.08025`), together with joint non-vacuity witnesses on a
non-degenerate `4`-spin-orbital / `2`-electron system.

## Main definitions

* `hfRDM1`, `yanaiChan3Body`: HF 1-RDM Kronecker contraction and antisymmetrized 3-body Yanai–Chan
  cumulant operator (`Yanai_Chan_3bodyRDM`, `main.tex:481-492`).
* `spectatorOp`, `spectatorContract`, `restrictedCumulant`: occupied-spectator recursive
  contraction (`eq:39`) and three-case restricted cumulant decomposition (`main.tex:496-517`).
* `mcDomain`, `mcResidualMass`, `mcNormAmp`, `mcPseudoState`, `mcPMF`: reduced Monte Carlo domain,
  normalized pseudo-state, and virtual-measurement sampling distribution built via
  `Cslib.Quantum.measure` (`eq:c_tilde`, `eq:proba_dist`, `main.tex:530-546`).
* `normShannonEntropy`, `participationRatio`, `topKMass`: normalized Shannon entropy (built over
  `Cslib.Probability.PMF.entropy`), participation ratio, and Top-`K` probability mass
  (`eq:shannon_entropy`, `eq:participation_ratio`, `eq:topk_mass`, `main.tex:727-768`).

## Main results

* `yanaiChan3Body_eq_zero_of_disjoint`, `yanaiChan3Body_diag_mulVec_ket_ref`: full HF cumulant
  vanishes on pure 3-body excitations (`main.tex:492`) and matches 3-body spectator action on the
  HF state (`Yanai_Chan_3bodyRDM`).
* `spectatorContract_one`, `spectatorContract_two`, `spectatorContract_step`,
  `restrictedCumulant_mulVec_ket_ref`, `restrictedCumulant_mem_normalOrderedSpan`: exact `1/l` and
  `2/(l(l-1))` contraction factors, recursive step identity (`eq:39`), exact HF-state invariance,
  and rank reduction (`main.tex:497-517`).
* `deterministic_stagnation`, `norm_mcPseudoState`, `mcPMF_prev_eq_zero`, `mcPMF_mono`:
  deterministic stagnation under repeated generator selection (`main.tex:523-525`) and properties
  of Monte Carlo residual sampling (`main.tex:530-549`).
* `pauli_merge_error_exact`, `fermion_merge_commutator_exact`, `pauli_merge_isBigO_first_order`,
  `pauli_merge_bilinear_bound`, `angle_merge_not_second_order_counterexample`: exact commutator
  error formulas, `O(|θ|)` and bilinear `O(|θ||φ|)` bounds, and formalization-note counterexample
  to `O(θ^2)` for fixed non-commuting intervening unitaries (`main.tex:570-576`).
* `normShannonEntropy_nonneg`, `normShannonEntropy_le_one`, `one_le_participationRatio`,
  `participationRatio_le_card`, `log_participationRatio_le_entropy`, `topKMass_ge_div_card`,
  `one_le_topKMass_one_mul_participationRatio`: exact bounds and inter-diagnostic inequalities.
* `h2_minimal_basis_joint_witness`: non-degenerate joint non-vacuity witness on `4` spin-orbitals.
-/

public section

namespace Papers.arxiv_2603_08025

open Matrix Finset Cslib.Quantum Cslib.BitString Filter Topology

/-! ### Section 2.5.2: Cumulant Decomposition (`Yanai_Chan_3bodyRDM`, `eq:39`) -/

/-- One-body HF reduced density matrix contraction `⟨Φ₀ | a_p† a_q | Φ₀⟩` (`main.tex:489-491`). -/
noncomputable def hfRDM1 {n : ℕ} (z₀ : Fin n → Bool) (p q : Fin n) : ℂ :=
  matrixElem (jwCreate p * jwAnnihilate q) z₀ z₀

/-- On a Slater determinant `|Φ₀⟩`, the 1-RDM contraction reduces to the occupied Kronecker delta
(`main.tex:491`). -/
theorem hfRDM1_eq {n : ℕ} (z₀ : Fin n → Bool) (p q : Fin n) :
    hfRDM1 z₀ p q = if p = q ∧ z₀ p = true then 1 else 0 := by
  have hcol : hfRDM1 z₀ p q = ((jwCreate p * jwAnnihilate q) *ᵥ (ket z₀).ofLp) z₀ := by
    rw [hfRDM1, matrixElem_eq_entry, Matrix.mulVec, dotProduct, Finset.sum_eq_single z₀]
    · simp [ket_apply]
    · intro x _ hx; simp [ket_apply, hx]
    · intro hc; exact absurd (Finset.mem_univ z₀) hc
  rw [hcol, ← Matrix.mulVec_mulVec, jwAnnihilate_mulVec_ket]
  by_cases hzq : z₀ q = true
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hzq hc, Matrix.mulVec_smul, jwCreate_mulVec_ket]
    by_cases hpq : p = q
    · subst hpq
      have hfp : (z₀ + singleBit p) p = false := by rw [bit_add_singleBit]; simp [hzq]
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hfp hc, smul_smul, add_assoc,
        Cslib.BitString.add_self, add_zero]
      have hdot : jwPrefix p ⬝ᵥ (z₀ + singleBit p) = jwPrefix p ⬝ᵥ z₀ := by
        rw [dotProduct_add]
        have h0 : jwPrefix p ⬝ᵥ singleBit p = 0 := by
          rw [dotProduct, Finset.sum_eq_single p]
          · rw [jwPrefix_apply, singleBit_apply, decide_eq_false (lt_irrefl p)]
            exact zero_mul _
          · intro j _ hj
            rw [singleBit_apply, decide_eq_false hj]
            exact mul_zero _
          · intro hc; exact absurd (Finset.mem_univ p) hc
        rw [h0, add_zero]
      rw [hdot, Pi.smul_apply, ket_apply, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
        smul_eq_mul, mul_one]
      have hsq : (signVal (jwPrefix p ⬝ᵥ z₀) : ℂ) * (signVal (jwPrefix p ⬝ᵥ z₀) : ℂ) = 1 := by
        exact_mod_cast signVal_mul_self (jwPrefix p ⬝ᵥ z₀)
      rw [hsq, ite_eq_left_iff.mpr fun hc ↦ absurd ⟨rfl, hzq⟩ hc]
    · by_cases hfp : (z₀ + singleBit q) p = false
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hfp hc, smul_smul, Pi.smul_apply, smul_eq_mul]
        have hne : z₀ ≠ z₀ + singleBit q + singleBit p := by
          intro heq
          have h1 := congrFun heq p
          rw [bit_add_singleBit, bit_add_singleBit] at h1
          have hzp : z₀ p = false := by
            rw [bit_add_singleBit] at hfp
            simpa [hpq] using hfp
          simp [hzp, hpq] at h1
        rw [ket_apply, ite_eq_right (fun hc ↦ absurd hc hne), mul_zero,
          ite_eq_right (fun hc ↦ absurd hc.1 hpq)]
      · rw [ite_eq_right (fun hc ↦ absurd hc hfp), smul_zero, Pi.zero_apply,
          ite_eq_right (fun hc ↦ absurd hc.1 hpq)]
  · rw [ite_eq_right (fun hc ↦ absurd hc hzq), Matrix.mulVec_zero, Pi.zero_apply]
    by_cases hpq : p = q
    · subst hpq; rw [ite_eq_right (fun hc ↦ absurd hc.2 hzq)]
    · rw [ite_eq_right (fun hc ↦ absurd hc.1 hpq)]

/-- Antisymmetrized 3-body Yanai–Chan cumulant operator with Grassmann prefactor `1 / (3!)^2 = 1/36`
(`Yanai_Chan_3bodyRDM`, `main.tex:481-489`). -/
noncomputable def yanaiChan3Body {n : ℕ} (z₀ : Fin n → Bool) (p q : Fin 3 → Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (9 / 36 : ℂ) • (∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
    (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : ℂ) •
      hfRDM1 z₀ (p (σ 0)) (q (τ 0)) •
      fermionExcitation [p (σ 1), p (σ 2)] [q (τ 1), q (τ 2)]) -
  (12 / 36 : ℂ) • (∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
    (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : ℂ) •
      (hfRDM1 z₀ (p (σ 0)) (q (τ 0)) * hfRDM1 z₀ (p (σ 1)) (q (τ 1))) •
      fermionExcitation [p (σ 2)] [q (τ 2)])

/-- Full HF cumulant decomposition eliminates every pure 3-body excitation (`main.tex:491-492`):
if `{p 0, p 1, p 2}` and `{q 0, q 1, q 2}` are disjoint, `yanaiChan3Body z₀ p q = 0`. -/
theorem yanaiChan3Body_eq_zero_of_disjoint {n : ℕ} (z₀ : Fin n → Bool) (p q : Fin 3 → Fin n)
    (hdisj : ∀ i j : Fin 3, p i ≠ q j) :
    yanaiChan3Body z₀ p q = 0 := by
  have h0 : ∀ i j : Fin 3, hfRDM1 z₀ (p i) (q j) = 0 := fun i j ↦ by
    rw [hfRDM1_eq, ite_eq_right (fun hc ↦ absurd hc.1 (hdisj i j))]
  simp [yanaiChan3Body, h0]

private lemma fermionExcitation_pair_swap {n : ℕ} (a b : Fin n) :
    fermionExcitation [a, b] [b, a] = -fermionExcitation [a, b] [a, b] := by
  rw [fermionExcitation_eq_mul, fermionExcitation_eq_mul]
  have hanti : annihilateProd [b, a] = -annihilateProd [a, b] := by
    simp only [annihilateProd_cons, annihilateProd_nil, one_mul]
    exact eq_neg_of_add_eq_zero_left (jwAnnihilate_anticomm a b)
  rw [hanti, Matrix.mul_neg]

private lemma perm3_eq_zero_cases (σ τ : Equiv.Perm (Fin 3)) (h0 : σ 0 = τ 0) :
    (τ 1 = σ 1 ∧ τ 2 = σ 2 ∧ Equiv.Perm.sign σ = Equiv.Perm.sign τ) ∨
      (τ 1 = σ 2 ∧ τ 2 = σ 1 ∧
        (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) = -1) := by
  revert σ τ h0; decide

private lemma perm3_ne_witness (σ τ : Equiv.Perm (Fin 3)) (hne : σ ≠ τ) :
    σ 0 ≠ τ 0 ∨ σ 1 ≠ τ 1 := by
  revert σ τ hne; decide

private lemma int_units_mul_self (u : ℤˣ) : (u : ℤ) * (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

/-- On the HF reference `|Φ₀⟩`, the 3-body Yanai–Chan cumulant operator (`Yanai_Chan_3bodyRDM`)
reproduces the exact action of any 3-body spectator operator `Ê^{p₀ p₁ p₂}_{p₀ p₁ p₂}`
(`3 - 2 = 1` when all three orbitals are occupied, and `0` otherwise). -/
theorem yanaiChan3Body_diag_mulVec_ket_ref {n : ℕ} (z₀ : Fin n → Bool) {p : Fin 3 → Fin n}
    (hinj : Function.Injective p) :
    yanaiChan3Body z₀ p p *ᵥ (ket z₀).ofLp =
      fermionExcitation [p 0, p 1, p 2] [p 0, p 1, p 2] *ᵥ (ket z₀).ofLp := by
  have hnd3 : ([p 0, p 1, p 2] : List (Fin n)).Nodup := by
    simp [hinj.ne (by decide : (0 : Fin 3) ≠ 1), hinj.ne (by decide : (0 : Fin 3) ≠ 2),
      hinj.ne (by decide : (1 : Fin 3) ≠ 2)]
  have hrhs : fermionExcitation [p 0, p 1, p 2] [p 0, p 1, p 2] *ᵥ (ket z₀).ofLp =
      (if ∀ i : Fin 3, z₀ (p i) = true then (1 : ℂ) else 0) • (ket z₀).ofLp := by
    rw [fermionExcitation_spectator_mulVec_ket hnd3 z₀]
    congr 1
    by_cases hall : ∀ i : Fin 3, z₀ (p i) = true
    · have hl : ∀ r ∈ ([p 0, p 1, p 2] : List (Fin n)), z₀ r = true := by
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> exact hall _
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hl hc, ite_eq_left_iff.mpr fun hc ↦ absurd hall hc]
    · have hl : ¬ ∀ r ∈ ([p 0, p 1, p 2] : List (Fin n)), z₀ r = true := by
        intro h; apply hall; intro i; fin_cases i
        · exact h (p 0) (by simp)
        · exact h (p 1) (by simp)
        · exact h (p 2) (by simp)
      rw [ite_eq_right (fun hc ↦ absurd hc hl), ite_eq_right (fun hc ↦ absurd hc hall)]
  rw [hrhs, yanaiChan3Body, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  have hterm1 :
      (∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
        (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : ℂ) •
          hfRDM1 z₀ (p (σ 0)) (p (τ 0)) •
          fermionExcitation [p (σ 1), p (σ 2)] [p (τ 1), p (τ 2)]) *ᵥ (ket z₀).ofLp =
      (12 : ℂ) • ((if ∀ i : Fin 3, z₀ (p i) = true then (1 : ℂ) else 0) • (ket z₀).ofLp) := by
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
    have hpair : ∀ σ τ : Equiv.Perm (Fin 3),
        (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : ℂ) •
          hfRDM1 z₀ (p (σ 0)) (p (τ 0)) •
          (fermionExcitation [p (σ 1), p (σ 2)] [p (τ 1), p (τ 2)] *ᵥ (ket z₀).ofLp) =
        (if σ 0 = τ 0 then (1 : ℂ) else 0) •
          ((if ∀ i : Fin 3, z₀ (p i) = true then (1 : ℂ) else 0) • (ket z₀).ofLp) := by
      intro σ τ
      rw [hfRDM1_eq]
      by_cases h0 : σ 0 = τ 0
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h0 hc, one_smul]
        have hp0 : p (σ 0) = p (τ 0) := congrArg p h0
        have hnd2 : ([p (σ 1), p (σ 2)] : List (Fin n)).Nodup := by
          simp [hinj.ne (σ.injective.ne (by decide : (1 : Fin 3) ≠ 2))]
        have hcases := perm3_eq_zero_cases σ τ h0
        have hact2 : (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : ℂ) •
            (fermionExcitation [p (σ 1), p (σ 2)] [p (τ 1), p (τ 2)] *ᵥ (ket z₀).ofLp) =
            (if z₀ (p (σ 1)) = true ∧ z₀ (p (σ 2)) = true then (1 : ℂ) else 0) • (ket z₀).ofLp := by
          rcases hcases with ⟨h1, h2, hsgn⟩ | ⟨h1, h2, hsgn⟩
          · rw [h1, h2, fermionExcitation_spectator_mulVec_ket hnd2 z₀, hsgn, int_units_mul_self]
            simp
          · rw [h1, h2, fermionExcitation_pair_swap, Matrix.neg_mulVec,
              fermionExcitation_spectator_mulVec_ket hnd2 z₀, hsgn]
            simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, neg_neg]
            congr 1; simp
        rw [smul_comm, hact2, smul_smul, ← h0]
        congr 1
        by_cases hall : ∀ i : Fin 3, z₀ (p i) = true
        · have h1 : p (σ 0) = p (σ 0) ∧ z₀ (p (σ 0)) = true := ⟨rfl, hall (σ 0)⟩
          have h2 : z₀ (p (σ 1)) = true ∧ z₀ (p (σ 2)) = true := ⟨hall (σ 1), hall (σ 2)⟩
          simp [h1, h2, hall]
        · rw [ite_eq_right (fun hc ↦ absurd hc hall)]
          have hnot : ¬ (z₀ (p (σ 0)) = true ∧ z₀ (p (σ 1)) = true ∧ z₀ (p (σ 2)) = true) := by
            rintro ⟨a, b, c⟩; apply hall; intro i
            obtain ⟨j, rfl⟩ := σ.surjective i; fin_cases j <;> assumption
          by_cases hz0 : z₀ (p (σ 0)) = true <;>
            by_cases hz12 : z₀ (p (σ 1)) = true ∧ z₀ (p (σ 2)) = true
          · exact absurd ⟨hz0, hz12.1, hz12.2⟩ hnot
          · simp [hz12]
          · simp [hz0]
          · simp [hz0]
      · have hp0 : p (σ 0) ≠ p (τ 0) := hinj.ne h0
        rw [ite_eq_right (fun hc ↦ absurd hc.1 hp0), ite_eq_right (fun hc ↦ absurd hc h0),
          zero_smul, smul_zero, zero_smul]
    simp_rw [hpair, ← Finset.sum_smul]
    congr 1
    have hcnt : (∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
        if σ 0 = τ 0 then (1 : ℕ) else 0) = 12 := by decide
    exact_mod_cast hcnt
  have hterm2 :
      (∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
        (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : ℂ) •
          (hfRDM1 z₀ (p (σ 0)) (p (τ 0)) * hfRDM1 z₀ (p (σ 1)) (p (τ 1))) •
          fermionExcitation [p (σ 2)] [p (τ 2)]) *ᵥ (ket z₀).ofLp =
      (6 : ℂ) • ((if ∀ i : Fin 3, z₀ (p i) = true then (1 : ℂ) else 0) • (ket z₀).ofLp) := by
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
    have hpair : ∀ σ τ : Equiv.Perm (Fin 3),
        (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : ℂ) •
          (hfRDM1 z₀ (p (σ 0)) (p (τ 0)) * hfRDM1 z₀ (p (σ 1)) (p (τ 1))) •
          (fermionExcitation [p (σ 2)] [p (τ 2)] *ᵥ (ket z₀).ofLp) =
        (if σ = τ then (1 : ℂ) else 0) •
          ((if ∀ i : Fin 3, z₀ (p i) = true then (1 : ℂ) else 0) • (ket z₀).ofLp) := by
      intro σ τ
      by_cases hst : σ = τ
      · subst hst
        have hsingle : fermionExcitation [p (σ 2)] [p (σ 2)] = numberOpAt (p (σ 2)) := by
          simp [fermionExcitation_eq_mul, numberOpAt_eq_mul]
        rw [int_units_mul_self, hsingle, numberOpAt_mulVec_ket, hfRDM1_eq, hfRDM1_eq]
        simp only [Int.cast_one, ite_true, smul_smul]
        congr 1
        by_cases hall : ∀ i : Fin 3, z₀ (p i) = true
        · simp [hall]
        · rw [ite_eq_right (fun hc ↦ absurd hc hall)]
          have hnot : ¬ (z₀ (p (σ 0)) = true ∧ z₀ (p (σ 1)) = true ∧ z₀ (p (σ 2)) = true) := by
            rintro ⟨a, b, c⟩; apply hall; intro i
            obtain ⟨j, rfl⟩ := σ.surjective i; fin_cases j <;> assumption
          by_cases h0 : z₀ (p (σ 0)) = true <;>
            by_cases h1 : z₀ (p (σ 1)) = true <;>
            by_cases h2 : z₀ (p (σ 2)) = true
          · exact absurd ⟨h0, h1, h2⟩ hnot
          · simp [h0, h1, h2]
          · simp [h0, h1, h2]
          · simp [h0, h1, h2]
          · simp [h0, h1, h2]
          · simp [h0, h1, h2]
          · simp [h0, h1, h2]
          · simp [h0, h1, h2]
      · rw [ite_eq_right (fun hc ↦ absurd hc hst), zero_smul]
        rcases perm3_ne_witness σ τ hst with h0 | h1
        · have hzero : hfRDM1 z₀ (p (σ 0)) (p (τ 0)) = 0 := by
            rw [hfRDM1_eq, ite_eq_right (fun hc ↦ absurd hc.1 (hinj.ne h0))]
          rw [hzero, zero_mul, zero_smul, smul_zero]
        · have hzero : hfRDM1 z₀ (p (σ 1)) (p (τ 1)) = 0 := by
            rw [hfRDM1_eq, ite_eq_right (fun hc ↦ absurd hc.1 (hinj.ne h1))]
          rw [hzero, mul_zero, zero_smul, smul_zero]
    simp_rw [hpair, ← Finset.sum_smul]
    congr 1
    have hcnt : (∑ σ : Equiv.Perm (Fin 3), ∑ τ : Equiv.Perm (Fin 3),
        if σ = τ then (1 : ℕ) else 0) = 6 := by decide
    exact_mod_cast hcnt
  rw [hterm1, hterm2]
  simp only [smul_smul]
  rw [← sub_smul]
  congr 1
  ring

/-- Order-independent spectator operator `Ê^R_R` for a finite set of spectator orbitals `R`
(`eq:pure_and_spectator`, `eq:39`, `main.tex:404-516`). -/
noncomputable def spectatorOp {n : ℕ} (R : Finset (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fermionExcitation R.toList R.toList

/-- Diagonal Slater-determinant action of `spectatorOp R`: eigenvalue `1` iff all `r ∈ R` are
occupied (`main.tex:410`). -/
theorem spectatorOp_mulVec_ket {n : ℕ} (R : Finset (Fin n)) (z : Fin n → Bool) :
    spectatorOp R *ᵥ (ket z).ofLp =
      (if ∀ r ∈ R, z r = true then (1 : ℂ) else 0) • (ket z).ofLp := by
  rw [spectatorOp, fermionExcitation_spectator_mulVec_ket R.nodup_toList z]
  congr 1
  simp only [Finset.mem_toList]

/-- `spectatorOp ∅ = 1`. -/
@[simp] theorem spectatorOp_empty {n : ℕ} :
    spectatorOp (∅ : Finset (Fin n)) = 1 := by
  simp [spectatorOp, fermionExcitation_eq_mul]

/-- `spectatorOp {r} = numberOpAt r`. -/
@[simp] theorem spectatorOp_singleton {n : ℕ} (r : Fin n) :
    spectatorOp ({r} : Finset (Fin n)) = numberOpAt r := by
  refine matrix_eq_of_mulVec_ket fun z ↦ ?_
  rw [spectatorOp_mulVec_ket, numberOpAt_mulVec_ket]
  simp

/-- `k`-fold occupied-spectator contraction (`eq:39`, `main.tex:498-503`): averages `spectatorOp S`
over all `(R.card - k)`-element subsets `S ⊆ R` with normalization `(Nat.choose R.card k)⁻¹`. -/
noncomputable def spectatorContract {n : ℕ} (R : Finset (Fin n)) (k : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((Nat.choose R.card k : ℂ)⁻¹) • ∑ S ∈ R.powersetCard (R.card - k), spectatorOp S

/-- Zero contractions leaves `spectatorOp R` unchanged. -/
theorem spectatorContract_zero {n : ℕ} (R : Finset (Fin n)) :
    spectatorContract R 0 = spectatorOp R := by
  simp [spectatorContract]

/-- First contraction step (`eq:39`, `main.tex:500`): factor `1 / l` over `(l - 1)`-subsets. -/
theorem spectatorContract_one {n : ℕ} (R : Finset (Fin n)) :
    spectatorContract R 1 =
      ((R.card : ℂ)⁻¹) • ∑ S ∈ R.powersetCard (R.card - 1), spectatorOp S := by
  simp [spectatorContract]

/-- Second contraction step (`eq:39`, `main.tex:501`): factor `2 / (l (l - 1))` over
`(l - 2)`-subsets. -/
theorem spectatorContract_two {n : ℕ} (R : Finset (Fin n)) :
    spectatorContract R 2 =
      ((2 : ℂ) / ((R.card : ℂ) * ((R.card - 1 : ℕ) : ℂ))) •
        ∑ S ∈ R.powersetCard (R.card - 2), spectatorOp S := by
  rw [spectatorContract]
  congr 1
  have hch : (Nat.choose R.card 2 : ℂ) =
      (R.card : ℂ) * ((R.card - 1 : ℕ) : ℂ) / 2 := by
    have hnat : 2 * Nat.choose R.card 2 = R.card * (R.card - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self R.card).two_dvd]
    have hcast : (2 : ℂ) * (Nat.choose R.card 2 : ℂ) = (R.card : ℂ) * ((R.card - 1 : ℕ) : ℂ) := by
      exact_mod_cast hnat
    linear_combination hcast / 2
  rw [hch, inv_div]

/-- Full contraction (`k = R.card`) replaces the spectator product by `1` (`main.tex:516`). -/
theorem spectatorContract_self {n : ℕ} (R : Finset (Fin n)) :
    spectatorContract R R.card = 1 := by
  simp [spectatorContract]

/-- **Recursive contraction law (`eq:39`, `main.tex:498-504`)**: applying 1-step spectator
contraction to every term of `spectatorContract R k` yields `spectatorContract R (k + 1)`. -/
theorem spectatorContract_step {n : ℕ} (R : Finset (Fin n)) {k : ℕ} (hk : k + 1 ≤ R.card) :
    ((Nat.choose R.card k : ℂ)⁻¹) •
        ∑ S ∈ R.powersetCard (R.card - k), spectatorContract S 1 =
      spectatorContract R (k + 1) := by
  have hcard_eq : ∀ S ∈ R.powersetCard (R.card - k),
      spectatorContract S 1 =
        (((R.card - k : ℕ) : ℂ)⁻¹) • ∑ T ∈ S.powersetCard (R.card - (k + 1)), spectatorOp T := by
    intro S hS
    have hc : S.card = R.card - k := (Finset.mem_powersetCard.mp hS).2
    rw [spectatorContract_one, hc, Nat.sub_sub]
  rw [Finset.sum_congr rfl hcard_eq, ← Finset.smul_sum, smul_smul]
  -- Swap the double sum over `(S, T)` with `T ⊆ S ⊆ R`, `|S| = l - k`, `|T| = l - k - 1`.
  have hswap : ∑ S ∈ R.powersetCard (R.card - k),
        ∑ T ∈ S.powersetCard (R.card - (k + 1)), spectatorOp T =
      ((k + 1 : ℕ) : ℂ) • ∑ T ∈ R.powersetCard (R.card - (k + 1)), spectatorOp T := by
    have hinner : ∀ S ∈ R.powersetCard (R.card - k),
        ∑ T ∈ S.powersetCard (R.card - (k + 1)), spectatorOp T =
          ∑ T ∈ R.powersetCard (R.card - (k + 1)), if T ⊆ S then spectatorOp T else 0 := by
      intro S hS
      have hSR : S ⊆ R := (Finset.mem_powersetCard.mp hS).1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext T
      simp only [Finset.mem_powersetCard, Finset.mem_filter]
      exact ⟨fun ⟨hTS, hTc⟩ ↦ ⟨⟨hTS.trans hSR, hTc⟩, hTS⟩, fun ⟨⟨_, hTc⟩, hTS⟩ ↦ ⟨hTS, hTc⟩⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    congr 1
    norm_cast
    have hTR : T ⊆ R := (Finset.mem_powersetCard.mp hT).1
    have hTc : T.card = R.card - (k + 1) := (Finset.mem_powersetCard.mp hT).2
    have hbij : (R.powersetCard (R.card - k)).filter (fun S ↦ T ⊆ S) =
        (R \ T).image (fun x ↦ insert x T) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hSR, hSc⟩, hTS⟩
        have hne : (S \ T).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hST : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hemp
          have hle := Finset.card_le_card hST
          omega
        obtain ⟨x, hx⟩ := hne
        rw [Finset.mem_sdiff] at hx
        refine ⟨x, ⟨hSR hx.1, hx.2⟩, ?_⟩
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyT
          · exact hx.1
          · exact hTS hyT
        · rw [Finset.card_insert_of_notMem hx.2, hSc, hTc]; omega
      · rintro ⟨x, ⟨hxR, hxT⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, Finset.subset_insert x T⟩
        · exact Finset.insert_subset_iff.mpr ⟨hxR, hTR⟩
        · rw [Finset.card_insert_of_notMem hxT, hTc]; omega
    have hinj_ins : Set.InjOn (fun x : Fin n ↦ insert x T) ↑(R \ T) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hxT : x ∉ T := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).2
      have hmem : x ∈ insert y T := by rw [← hxy]; exact Finset.mem_insert_self x T
      rcases Finset.mem_insert.mp hmem with rfl | hxT'
      · rfl
      · exact absurd hxT' hxT
    rw [hbij, Finset.card_image_of_injOn hinj_ins, Finset.card_sdiff_of_subset hTR, hTc]
    omega
  rw [hswap, smul_smul, spectatorContract]
  congr 1
  have hrel : (k + 1) * Nat.choose R.card (k + 1) = (R.card - k) * Nat.choose R.card k := by
    have := Nat.choose_succ_right_eq R.card k
    linarith
  have hrelC : ((k + 1 : ℕ) : ℂ) * (Nat.choose R.card (k + 1) : ℂ) =
      ((R.card - k : ℕ) : ℂ) * (Nat.choose R.card k : ℂ) := by exact_mod_cast hrel
  have hne1 : (Nat.choose R.card k : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hne2 : (Nat.choose R.card (k + 1) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hk)
  have hne3 : ((R.card - k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : R.card - k ≠ 0)
  field_simp [hne1, hne2, hne3]
  linear_combination hrelC

/-- Occupied-spectator contraction preserves exact action on the HF determinant `|Φ₀⟩`. -/
theorem spectatorContract_mulVec_ket_ref {n : ℕ} {R : Finset (Fin n)} {z₀ : Fin n → Bool}
    (hocc : ∀ r ∈ R, z₀ r = true) {k : ℕ} (hk : k ≤ R.card) :
    spectatorContract R k *ᵥ (ket z₀).ofLp = spectatorOp R *ᵥ (ket z₀).ofLp := by
  rw [spectatorContract, Matrix.smul_mulVec, Matrix.sum_mulVec, spectatorOp_mulVec_ket,
    ite_eq_left_iff.mpr fun hc ↦ absurd hocc hc, one_smul]
  have hterm : ∀ S ∈ R.powersetCard (R.card - k),
      spectatorOp S *ᵥ (ket z₀).ofLp = (ket z₀).ofLp := by
    intro S hS
    have hSR : S ⊆ R := (Finset.mem_powersetCard.mp hS).1
    rw [spectatorOp_mulVec_ket, ite_eq_left_iff.mpr fun hc ↦ absurd (fun r hr ↦ hocc r (hSR hr)) hc,
      one_smul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Nat.choose_symm hk, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hne : (Nat.choose R.card k : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hk)
  rw [inv_mul_cancel₀ hne, one_smul]

/-- **Three-case HF-tailored restricted cumulant decomposition (`main.tex:496-517`)** of a
normal-ordered excitation `Ê^{ps}_{qs} * Ê^R_R`:
- if any spectator `r ∈ R` is unoccupied in `z₀`, discard (`0`);
- Case 1 (`m = 0`): reduce `R` to a uniform combination of `2`-body spectator operators;
- Case 2 (`m = 1`): reduce `R` with factor `1 / |R|` to `2`-body single-excitation + spectator
  terms;
- Case 3 (`m > 1`): fully contract `Ê^R_R` to `1`, leaving the pure excitation `Ê^{ps}_{qs}`. -/
noncomputable def restrictedCumulant {n : ℕ} (z₀ : Fin n → Bool)
    (ps qs : List (Fin n)) (R : Finset (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  if ∀ r ∈ R, z₀ r = true then
    if ps.length = 0 then
      if 2 ≤ R.card then spectatorContract R (R.card - 2) else spectatorOp R
    else if ps.length = 1 then
      if 1 ≤ R.card then fermionExcitation ps qs * spectatorContract R (R.card - 1)
      else fermionExcitation ps qs
    else
      fermionExcitation ps qs
  else 0

/-- **Exact HF-state preservation of restricted cumulant decomposition (`main.tex:496-517`)**:
in ALL three cases (and when discarding unoccupied spectators), `restrictedCumulant z₀ ps qs R`
has the EXACT same action on the HF determinant `|Φ₀⟩ = ket z₀` as `Ê^{ps}_{qs} Ê^R_R`. -/
theorem restrictedCumulant_mulVec_ket_ref {n : ℕ} (z₀ : Fin n → Bool)
    {ps qs : List (Fin n)} (hlen : ps.length = qs.length) (R : Finset (Fin n)) :
    restrictedCumulant z₀ ps qs R *ᵥ (ket z₀).ofLp =
      (fermionExcitation ps qs * spectatorOp R) *ᵥ (ket z₀).ofLp := by
  rw [restrictedCumulant]
  by_cases hocc : ∀ r ∈ R, z₀ r = true
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hocc hc]
    have hspec : spectatorOp R *ᵥ (ket z₀).ofLp = (ket z₀).ofLp := by
      rw [spectatorOp_mulVec_ket, ite_eq_left_iff.mpr fun hc ↦ absurd hocc hc, one_smul]
    by_cases hm0 : ps.length = 0
    · have hp0 : ps = [] := List.eq_nil_of_length_eq_zero hm0
      have hq0 : qs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hp0; subst hq0
      have hE1 : fermionExcitation ([] : List (Fin n)) [] = 1 := by simp [fermionExcitation_eq_mul]
      simp only [List.length_nil, ite_true, hE1, one_mul]
      by_cases h2 : 2 ≤ R.card
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc,
          spectatorContract_mulVec_ket_ref hocc (by omega)]
      · rw [ite_eq_right (fun hc ↦ absurd hc h2)]
    · rw [ite_eq_right (fun hc ↦ absurd hc hm0)]
      by_cases hm1 : ps.length = 1
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hm1 hc]
        by_cases h1 : 1 ≤ R.card
        · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, spectatorContract_mulVec_ket_ref hocc (by omega)]
        · rw [ite_eq_right (fun hc ↦ absurd hc h1), ← Matrix.mulVec_mulVec, hspec]
      · rw [ite_eq_right (fun hc ↦ absurd hc hm1), ← Matrix.mulVec_mulVec, hspec]
  · rw [ite_eq_right (fun hc ↦ absurd hc hocc), Matrix.zero_mulVec, ← Matrix.mulVec_mulVec,
      spectatorOp_mulVec_ket, ite_eq_right (fun hc ↦ absurd hc hocc), zero_smul, Matrix.mulVec_zero]

/-- **Rank reduction of restricted cumulant decomposition (`main.tex:504-517`)**:
for any pure excitation `(ps, qs)` (`ps.length = qs.length`) disjoint from `R`,
`restrictedCumulant z₀ ps qs R` lies in `normalOrderedSpan n 0 2` when `ps.length ≤ 2`, and in
`normalOrderedSpan n ps.length ps.length` when `2 < ps.length`. -/
theorem restrictedCumulant_mem_normalOrderedSpan {n : ℕ} (z₀ : Fin n → Bool)
    {ps qs : List (Fin n)} (hlen : ps.length = qs.length) {R : Finset (Fin n)}
    (hdisj : ∀ q ∈ qs, q ∉ R) :
    restrictedCumulant z₀ ps qs R ∈
      normalOrderedSpan n 0 (max 2 ps.length) := by
  rw [restrictedCumulant]
  by_cases hocc : ∀ r ∈ R, z₀ r = true
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hocc hc]
    by_cases hm0 : ps.length = 0
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hm0 hc]
      by_cases h2 : 2 ≤ R.card
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc, spectatorContract]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun S hS ↦ ?_)
        have hSc : S.card = 2 := by
          have := (Finset.mem_powersetCard.mp hS).2; omega
        refine fermionExcitation_mem_normalOrderedSpan rfl (Nat.zero_le _) ?_
        rw [Finset.length_toList, hSc]; exact le_max_left _ _
      · rw [ite_eq_right (fun hc ↦ absurd hc h2)]
        refine fermionExcitation_mem_normalOrderedSpan rfl (Nat.zero_le _) ?_
        rw [Finset.length_toList]; omega
    · rw [ite_eq_right (fun hc ↦ absurd hc hm0)]
      by_cases hm1 : ps.length = 1
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hm1 hc]
        by_cases h1 : 1 ≤ R.card
        · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc, spectatorContract, Matrix.mul_smul,
            Matrix.mul_sum]
          refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun S hS ↦ ?_)
          have hSR : S ⊆ R := (Finset.mem_powersetCard.mp hS).1
          have hSc : S.card = 1 := by
            have := (Finset.mem_powersetCard.mp hS).2; omega
          have hdisjS : ∀ q ∈ qs, q ∉ S.toList := fun q hq hqS ↦
            hdisj q hq (hSR (Finset.mem_toList.mp hqS))
          rw [spectatorOp, ← fermionExcitation_pure_spectator ps qs S.toList hdisjS]
          refine fermionExcitation_mem_normalOrderedSpan (by simp [hlen]) (Nat.zero_le _) ?_
          rw [List.length_append, Finset.length_toList, hm1, hSc]
          exact le_max_left _ _
        · rw [ite_eq_right (fun hc ↦ absurd hc h1)]
          exact fermionExcitation_mem_normalOrderedSpan hlen (Nat.zero_le _) (le_max_right _ _)
      · rw [ite_eq_right (fun hc ↦ absurd hc hm1)]
        exact fermionExcitation_mem_normalOrderedSpan hlen (Nat.zero_le _) (le_max_right _ _)
  · rw [ite_eq_right (fun hc ↦ absurd hc hocc)]
    exact Submodule.zero_mem _

/-! ### Section 2.6: Deterministic Stagnation and Monte Carlo Sampling (`main.tex:520-550`) -/

/-- `jacobiAngleOpt E₀ E₁ 0 = 0` whenever `E₀ < E₁`. -/
theorem jacobiAngleOpt_zero_of_lt {E₀ E₁ : ℝ} (h : E₀ < E₁) :
    jacobiAngleOpt E₀ E₁ 0 = 0 := by
  rw [jacobiAngleOpt_of_lt h, jacobiAngleArctan_eq]
  simp

/-- **Deterministic stagnation theorem (`main.tex:523-525`)**: when a previously optimized generator
`μ` (with `E₀ < E₁` and vanished coupling `c = 0`) is selected again, the optimal angle update is
`θ = 0`, the unitary product is unchanged (`u(θ₁) u(0) = u(θ₁)`), and the transformed Hamiltonian
remains completely fixed (`u(0)† H u(0) = H`). -/
theorem deterministic_stagnation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H μ : Matrix ι ι ℂ) {E₀ E₁ : ℝ} (hE : E₀ < E₁) (θ₁ : ℝ) :
    let θ₂ := jacobiAngleOpt E₀ E₁ 0
    θ₂ = 0 ∧
    givensUnitary μ θ₁ * givensUnitary μ θ₂ = givensUnitary μ θ₁ ∧
    (givensUnitary μ θ₂)ᴴ * H * givensUnitary μ θ₂ = H := by
  have h0 : jacobiAngleOpt E₀ E₁ 0 = 0 := jacobiAngleOpt_zero_of_lt hE
  refine ⟨h0, ?_, ?_⟩
  · rw [h0, givensUnitary_mul, add_zero]
  · rw [h0, givensUnitary_zero, Matrix.conjTranspose_one, one_mul, mul_one]

/-- Reduced Monte Carlo configuration space `𝒜_MC^(k)` excluding the reference state `φ₀` and the
previously selected excitation `μPrev` (`main.tex:530`). -/
def mcDomain {ι : Type*} [Fintype ι] [DecidableEq ι] (φ₀ μPrev : ι) : Finset ι :=
  Finset.univ.filter fun μ ↦ μ ≠ φ₀ ∧ μ ≠ μPrev

/-- Total squared residual amplitude mass `∑_{μ ∈ 𝒜_MC} |c̃_μ|^2` over `mcDomain φ₀ μPrev`. -/
noncomputable def mcResidualMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℂ) (φ₀ μPrev : ι) : ℝ :=
  ∑ μ ∈ mcDomain φ₀ μPrev, ‖c μ‖ ^ 2

/-- Normalized Monte Carlo residual amplitudes `c̄_μ` (`eq:c_tilde`, `main.tex:533-536`). -/
noncomputable def mcNormAmp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℂ) (φ₀ μPrev : ι) (μ : ι) : ℂ :=
  if μ ∈ mcDomain φ₀ μPrev then c μ / (Real.sqrt (mcResidualMass c φ₀ μPrev) : ℂ) else 0

/-- Virtual normalized pseudo-quantum state `|r̄^(k)⟩ = ∑_μ c̄_μ |Φ_μ⟩` (`main.tex:544`). -/
noncomputable def mcPseudoState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℂ) (φ₀ μPrev : ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (mcNormAmp c φ₀ μPrev)

/-- Expansion of `mcPseudoState` in the computational basis `ket μ` (`main.tex:544`). -/
theorem mcPseudoState_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℂ) (φ₀ μPrev : ι) :
    mcPseudoState c φ₀ μPrev = ∑ μ : ι, mcNormAmp c φ₀ μPrev μ • ket μ :=
  (Cslib.Quantum.sum_smul_ket (mcPseudoState c φ₀ μPrev)).symm

/-- `mcPseudoState` is normalized (`‖|r̄^(k)⟩‖ = 1`) whenever `mcResidualMass > 0`
(`main.tex:546`). -/
theorem norm_mcPseudoState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℂ) (φ₀ μPrev : ι) (hpos : 0 < mcResidualMass c φ₀ μPrev) :
    ‖mcPseudoState c φ₀ μPrev‖ = 1 := by
  have hsq : ‖mcPseudoState c φ₀ μPrev‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ μ : ι, ‖(mcPseudoState c φ₀ μPrev).ofLp μ‖ ^ 2 =
        if μ ∈ mcDomain φ₀ μPrev then ‖c μ‖ ^ 2 / mcResidualMass c φ₀ μPrev else 0 := by
      intro μ
      change ‖mcNormAmp c φ₀ μPrev μ‖ ^ 2 = _
      rw [mcNormAmp]
      by_cases hμ : μ ∈ mcDomain φ₀ μPrev
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hμ hc, ite_eq_left_iff.mpr fun hc ↦ absurd hμ hc,
          norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
          Real.sq_sqrt (le_of_lt hpos)]
      · rw [ite_eq_right (fun hc ↦ absurd hc hμ), ite_eq_right (fun hc ↦ absurd hc hμ),
          norm_zero, zero_pow two_ne_zero]
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.sum_div]
    exact div_self (ne_of_gt hpos)
  nlinarith [norm_nonneg (mcPseudoState c φ₀ μPrev)]

/-- Monte Carlo sampling distribution `p̄_μ = |c̄_μ|^2` defined directly as the computational-basis
virtual measurement `Cslib.Quantum.measure` of `mcPseudoState`
(`eq:proba_dist`, `main.tex:538-546`). -/
noncomputable def mcPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℂ) (φ₀ μPrev : ι) (hpos : 0 < mcResidualMass c φ₀ μPrev) : PMF ι :=
  Cslib.Quantum.measure (mcPseudoState c φ₀ μPrev) (norm_mcPseudoState c φ₀ μPrev hpos)

/-- Exact Born-rule probability formula `(mcPMF μ).toReal = |c̄_μ|^2` (`eq:proba_dist`). -/
theorem mcPMF_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℂ) (φ₀ μPrev : ι) (hpos : 0 < mcResidualMass c φ₀ μPrev) (μ : ι) :
    (mcPMF c φ₀ μPrev hpos μ).toReal = ‖mcNormAmp c φ₀ μPrev μ‖ ^ 2 := by
  rw [mcPMF, Cslib.Quantum.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

/-- The reference determinant `φ₀` has sampling probability `0`. -/
theorem mcPMF_ref_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℂ) (φ₀ μPrev : ι) (hpos : 0 < mcResidualMass c φ₀ μPrev) :
    mcPMF c φ₀ μPrev hpos φ₀ = 0 := by
  have hnot : φ₀ ∉ mcDomain φ₀ μPrev := by simp [mcDomain]
  rw [mcPMF, Cslib.Quantum.measure_apply]
  change ENNReal.ofReal (‖mcNormAmp c φ₀ μPrev φ₀‖ ^ 2) = 0
  rw [mcNormAmp, ite_eq_right (fun hc ↦ absurd hc hnot), norm_zero, zero_pow two_ne_zero,
    ENNReal.ofReal_zero]

/-- The previously selected generator `μPrev` is excluded from Monte Carlo sampling
(`p̄_{μPrev} = 0`, `main.tex:530`). -/
theorem mcPMF_prev_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℂ) (φ₀ μPrev : ι) (hpos : 0 < mcResidualMass c φ₀ μPrev) :
    mcPMF c φ₀ μPrev hpos μPrev = 0 := by
  have hnot : μPrev ∉ mcDomain φ₀ μPrev := by simp [mcDomain]
  rw [mcPMF, Cslib.Quantum.measure_apply]
  change ENNReal.ofReal (‖mcNormAmp c φ₀ μPrev μPrev‖ ^ 2) = 0
  rw [mcNormAmp, ite_eq_right (fun hc ↦ absurd hc hnot), norm_zero, zero_pow two_ne_zero,
    ENNReal.ofReal_zero]

/-- Monotonicity of Monte Carlo sampling probabilities in residual amplitude magnitude
(`main.tex:548`): within `mcDomain φ₀ μPrev`, larger `‖c μ‖` corresponds to larger `p̄_μ`. -/
theorem mcPMF_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℂ) (φ₀ μPrev : ι) (hpos : 0 < mcResidualMass c φ₀ μPrev)
    {μ ν : ι} (hμ : μ ∈ mcDomain φ₀ μPrev) (hν : ν ∈ mcDomain φ₀ μPrev) :
    ‖c μ‖ ≤ ‖c ν‖ ↔ (mcPMF c φ₀ μPrev hpos μ).toReal ≤ (mcPMF c φ₀ μPrev hpos ν).toReal := by
  rw [mcPMF_apply, mcPMF_apply, mcNormAmp, mcNormAmp,
    ite_eq_left_iff.mpr fun hc ↦ absurd hμ hc, ite_eq_left_iff.mpr fun hc ↦ absurd hν hc,
    norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, div_pow, Real.sq_sqrt (le_of_lt hpos), div_le_div_iff_of_pos_right hpos]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm

/-- Every nonzero-amplitude candidate in `mcDomain φ₀ μPrev` has strictly positive sampling
probability (`main.tex:548`). -/
theorem mcPMF_pos_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℂ) (φ₀ μPrev : ι) (hpos : 0 < mcResidualMass c φ₀ μPrev)
    {μ : ι} (hμ : μ ∈ mcDomain φ₀ μPrev) (hc : c μ ≠ 0) :
    0 < (mcPMF c φ₀ μPrev hpos μ).toReal := by
  rw [mcPMF_apply, mcNormAmp, ite_eq_left_iff.mpr fun h ↦ absurd hμ h, norm_div,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt (le_of_lt hpos)]
  exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hc)) hpos

/-! ### Section 2.7: Gate Reduction by Angle Merging (`eq:merge`, `main.tex:565-584`) -/

/-- Exact commutator identity for moving a Pauli rotation `exp(-i θ P)` (`P^2 = 1`) past an
intervening operator `V`: `[V, exp(-i θ P)] = (-i sin θ) • [V, P]`. -/
theorem pauli_merge_commutator_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP2 : P * P = 1) (V : Matrix ι ι ℂ) (θ : ℝ) :
    V * givensUnitary P (-θ) - givensUnitary P (-θ) * V =
      (-Complex.I * (Real.sin θ : ℂ)) • commutator V P := by
  rw [givensUnitary_of_mul_self hP2 (-θ), Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
    commutator_eq_sub, smul_sub]
  module

/-- Exact error identity for merging two Pauli rotations `exp(-i θ₁ P)` and `exp(-i θ₂ P)` across
an intervening unitary `V` (`main.tex:570-576`, `eq:merge`). -/
theorem pauli_merge_error_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP2 : P * P = 1) (V : Matrix ι ι ℂ) (θ₁ θ₂ : ℝ) :
    givensUnitary P (-θ₁) * V * givensUnitary P (-θ₂) -
        givensUnitary P (-(θ₁ + θ₂)) * V =
      givensUnitary P (-θ₁) * ((-Complex.I * (Real.sin θ₂ : ℂ)) • commutator V P) := by
  have hsum : -(θ₁ + θ₂) = -θ₁ + -θ₂ := by ring
  rw [hsum, ← givensUnitary_mul P (-θ₁) (-θ₂), ← pauli_merge_commutator_exact hP2 V θ₂,
    Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Exact commutator identity for moving a fermionic Givens rotation `exp(θ A)` (`A^3 = -A`) past
an intervening operator `V`. -/
theorem fermion_merge_commutator_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA3 : A * A * A = -A) (V : Matrix ι ι ℂ) (θ : ℝ) :
    V * NormedSpace.exp ((θ : ℂ) • A) - NormedSpace.exp ((θ : ℂ) • A) * V =
      (Real.sin θ : ℂ) • commutator V A + (1 - (Real.cos θ : ℂ)) • commutator V (A * A) := by
  rw [exp_smul_of_cube_eq_neg hA3 θ]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
    commutator_eq_sub, smul_sub]
  abel

/-- Zero-error Pauli angle merging whenever `V` commutes with `P`. -/
theorem pauli_merge_exact_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP2 : P * P = 1) {V : Matrix ι ι ℂ} (hcomm : commutator V P = 0)
    (θ₁ θ₂ : ℝ) :
    givensUnitary P (-θ₁) * V * givensUnitary P (-θ₂) = givensUnitary P (-(θ₁ + θ₂)) * V := by
  have h := pauli_merge_error_exact hP2 V θ₁ θ₂
  rw [hcomm, smul_zero, Matrix.mul_zero] at h
  exact sub_eq_zero.mp h

/-- Zero-error fermionic angle merging whenever `V` commutes with `A`. -/
theorem fermion_merge_exact_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA3 : A * A * A = -A) {V : Matrix ι ι ℂ} (hcomm : commutator V A = 0)
    (θ₁ θ₂ : ℝ) :
    NormedSpace.exp ((θ₁ : ℂ) • A) * V * NormedSpace.exp ((θ₂ : ℂ) • A) =
      NormedSpace.exp (((θ₁ + θ₂ : ℝ) : ℂ) • A) * V := by
  have hVA : V * A = A * V := sub_eq_zero.mp hcomm
  have hVA2 : commutator V (A * A) = 0 := by
    rw [commutator_eq_sub, ← Matrix.mul_assoc, hVA, Matrix.mul_assoc, hVA,
      ← Matrix.mul_assoc, sub_self]
  have hcomm_exp : V * NormedSpace.exp ((θ₂ : ℂ) • A) = NormedSpace.exp ((θ₂ : ℂ) • A) * V := by
    have h := fermion_merge_commutator_exact hA3 V θ₂
    rw [hcomm, hVA2, smul_zero, smul_zero, add_zero] at h
    exact sub_eq_zero.mp h
  have hexp_mul : NormedSpace.exp ((θ₁ : ℂ) • A) * NormedSpace.exp ((θ₂ : ℂ) • A) =
      NormedSpace.exp (((θ₁ + θ₂ : ℝ) : ℂ) • A) := by
    have hgu : ∀ θ : ℝ, NormedSpace.exp ((θ : ℂ) • A) = givensUnitary ((-Complex.I) • A) θ := by
      intro θ
      rw [givensUnitary_eq_exp, smul_smul]
      congr 2
      linear_combination (θ : ℂ) * Complex.I_sq
    rw [hgu θ₁, hgu θ₂, hgu (θ₁ + θ₂), givensUnitary_mul]
  rw [Matrix.mul_assoc, hcomm_exp, ← Matrix.mul_assoc, hexp_mul]

/-- Sharp first-order `O(|θ|)` operator-norm bound for merging a small Pauli rotation across a
fixed intervening operator `V` (`main.tex:570-581`). -/
theorem pauli_merge_isBigO_first_order {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP2 : P * P = 1) (V : Matrix ι ι ℂ) (θ₁ : ℝ) :
    (fun θ : ℝ ↦
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (givensUnitary P (-θ₁) * V * givensUnitary P (-θ) -
          givensUnitary P (-(θ₁ + θ)) * V)) =O[𝓝 (0 : ℝ)] (fun θ : ℝ ↦ θ) := by
  refine Asymptotics.IsBigO.of_bound
    (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (givensUnitary P (-θ₁))‖ *
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (commutator V P)‖) ?_
  filter_upwards with θ
  rw [pauli_merge_error_exact hP2 V θ₁ θ, map_mul, map_smul]
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (givensUnitary P (-θ₁)) *
          ((-Complex.I * (Real.sin θ : ℂ)) • Matrix.toEuclideanCLM (𝕜 := ℂ) (commutator V P))‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (givensUnitary P (-θ₁))‖ *
          ‖(-Complex.I * (Real.sin θ : ℂ)) • Matrix.toEuclideanCLM (𝕜 := ℂ) (commutator V P)‖ :=
        norm_mul_le _ _
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (givensUnitary P (-θ₁))‖ *
          (‖Real.sin θ‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (commutator V P)‖) := by
        rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (givensUnitary P (-θ₁))‖ *
          (‖θ‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (commutator V P)‖) := by
        gcongr
        exact Real.abs_sin_le_abs
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (givensUnitary P (-θ₁))‖ *
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (commutator V P)‖ * ‖θ‖ := by ring

/-- Bilinear `O(|θ| · |φ|)` bound when the intervening unitary `V(φ) = exp(-i φ Q)` (`Q^2 = 1`)
also has a small rotation angle `φ` (explaining the second-order regime in `main.tex:574`). -/
theorem pauli_merge_bilinear_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hP2 : P * P = 1) (hQ2 : Q * Q = 1) (θ φ : ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      (givensUnitary Q (-φ) * givensUnitary P (-θ) -
        givensUnitary P (-θ) * givensUnitary Q (-φ))‖ ≤
      |θ| * |φ| * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (commutator Q P)‖ := by
  have hcomm : commutator (givensUnitary Q (-φ)) P =
      (-Complex.I * (Real.sin φ : ℂ)) • commutator Q P := by
    rw [givensUnitary_of_mul_self hQ2 (-φ), Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    simp only [commutator_eq_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, smul_sub]
    module
  rw [pauli_merge_commutator_exact hP2 (givensUnitary Q (-φ)) θ, hcomm, smul_smul, map_smul,
    norm_smul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, one_mul,
    Complex.norm_real, Complex.norm_real]
  have h1 : ‖Real.sin θ‖ ≤ |θ| := Real.abs_sin_le_abs
  have h2 : ‖Real.sin φ‖ ≤ |φ| := Real.abs_sin_le_abs
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul h1 h2 (norm_nonneg _) (abs_nonneg _)) (norm_nonneg _)

/-- **Formalization-note counterexample to `O((θ^(k))^2)` merging error (`main.tex:570-576`)**:
on `1` qubit with fixed non-commuting intervening unitary `V = X` and generator `P = Z` (`θ₁ = 0`),
`V exp(-i θ Z) - exp(-i θ Z) V` has operator norm `≥ 2 |sin θ| = Θ(|θ|)` and is NOT `O(θ^2)` as
`θ → 0`. -/
theorem angle_merge_not_second_order_counterexample :
    let V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := pauliXPow (singleBit 0)
    let P : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := pauliZPow (singleBit 0)
    V ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ ∧
    P.IsHermitian ∧
    P * P = 1 ∧
    ¬ ((fun θ : ℝ ↦
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (givensUnitary P (-(0 : ℝ)) * V * givensUnitary P (-θ) -
          givensUnitary P (-((0 : ℝ) + θ)) * V)) =O[𝓝 (0 : ℝ)] (fun θ : ℝ ↦ θ ^ 2)) := by
  intro V P
  have hV_eq : V = hermPauliString (singleBit 0) 0 := by
    ext y z
    have hyc : pauliYCount (singleBit (0 : Fin 1)) 0 = 0 := by
      rw [pauliYCount_eq_card]
      have hemp : (Finset.univ.filter fun j : Fin 1 ↦
          singleBit 0 j = true ∧ (0 : Fin 1 → Bool) j = true) = ∅ := by
        ext j; simp
      rw [hemp, Finset.card_empty]
    simp only [V, hermPauliString_eq_smul, hyc, pow_zero, one_smul, pauliString_apply,
      pauliXPow_apply]
    change (if z = y + singleBit 0 then (1 : ℂ) else 0) =
      if z = y + singleBit 0 then (signVal false : ℂ) else 0
    simp
  have hP_eq : P = hermPauliString 0 (singleBit 0) := by
    ext y z
    have hyc : pauliYCount (0 : Fin 1 → Bool) (singleBit 0) = 0 := by
      rw [pauliYCount_eq_card]
      have hemp : (Finset.univ.filter fun j : Fin 1 ↦
          (0 : Fin 1 → Bool) j = true ∧ singleBit 0 j = true) = ∅ := by
        ext j; simp
      rw [hemp, Finset.card_empty]
    simp only [P, hermPauliString_eq_smul, hyc, pow_zero, one_smul, pauliString_apply,
      pauliZPow_apply, add_zero]
    by_cases hyz : y = z
    · subst hyz; simp
    · simp [hyz, Ne.symm hyz]
  have hVu : V ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
    rw [hV_eq]; exact hermPauliString_mem_unitaryGroup _ _
  have hPh : P.IsHermitian := by
    rw [hP_eq]; exact hermPauliString_isHermitian _ _
  have hP2 : P * P = 1 := by
    rw [hP_eq]; exact hermPauliString_mul_self _ _
  refine ⟨hVu, hPh, hP2, ?_⟩
  intro hbig
  rw [Asymptotics.isBigO_iff] at hbig
  obtain ⟨C, hC⟩ := hbig
  rw [Metric.eventually_nhds_iff] at hC
  obtain ⟨δ, hδ, hbound⟩ := hC
  set θ : ℝ := min (δ / 2) (min (1 / 2) (1 / (|C| + 1)))
  have hθ_pos : 0 < θ := by
    have h1 : 0 < δ / 2 := by linarith
    have h2 : 0 < (1 : ℝ) / (|C| + 1) := by positivity
    positivity
  have hθ_lt_δ : dist θ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hθ_le_half : θ ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hθ_le_inv : θ ≤ 1 / (|C| + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hle := hbound hθ_lt_δ
  simp only [neg_zero, givensUnitary_zero, one_mul, zero_add] at hle
  rw [pauli_merge_commutator_exact hP2 V θ] at hle
  let z1 : Fin 1 → Bool := fun _ ↦ true
  let z0 : Fin 1 → Bool := fun _ ↦ false
  have hcomm_apply : (commutator V P *ᵥ (ket z1).ofLp) z0 = -2 := by
    rw [commutator_eq_sub, Matrix.sub_mulVec]
    have hcol : ∀ M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ,
        (M *ᵥ (ket z1).ofLp) z0 = M z0 z1 := by
      intro M
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single z1]
      · simp [ket_apply]
      · intro x _ hx; simp [ket_apply, hx]
      · intro hc; exact absurd (Finset.mem_univ z1) hc
    rw [Pi.sub_apply, hcol (V * P), hcol (P * V), Matrix.mul_apply, Matrix.mul_apply]
    have hVP : (∑ x : Fin 1 → Bool, V z0 x * P x z1) = -1 := by
      rw [Finset.sum_eq_single z1]
      · have hz10 : z1 = z0 + singleBit 0 := by
          ext i; fin_cases i; rw [bit_add_singleBit]; rfl
        have hdot : singleBit (0 : Fin 1) ⬝ᵥ z1 = true := by
          rw [dotProduct, Finset.sum_eq_single 0]
          · simp only [singleBit_apply, decide_true, z1]; exact one_mul true
          · intro j _ hj; exact absurd (Subsingleton.elim j 0) hj
          · intro hc; exact absurd (Finset.mem_univ 0) hc
        rw [show V z0 z1 = 1 by simp [V, pauliXPow_apply, hz10],
          show P z1 z1 = -1 by simp [P, pauliZPow_apply, hdot]]
        ring
      · intro x _ hx; simp [P, pauliZPow_apply, hx]
      · intro hc; exact absurd (Finset.mem_univ z1) hc
    have hPV : (∑ x : Fin 1 → Bool, P z0 x * V x z1) = 1 := by
      rw [Finset.sum_eq_single z0]
      · have hz10 : z1 = z0 + singleBit 0 := by
          ext i; fin_cases i; rw [bit_add_singleBit]; rfl
        have hdot : singleBit (0 : Fin 1) ⬝ᵥ z0 = false := by
          rw [dotProduct, Finset.sum_eq_single 0]
          · simp only [singleBit_apply, decide_true, z0]; exact one_mul false
          · intro j _ hj; exact absurd (Subsingleton.elim j 0) hj
          · intro hc; exact absurd (Finset.mem_univ 0) hc
        rw [show P z0 z0 = 1 by simp [P, pauliZPow_apply, hdot],
          show V z0 z1 = 1 by simp [V, pauliXPow_apply, hz10]]
        ring
      · intro x _ hx; simp [P, pauliZPow_apply, Ne.symm hx]
      · intro hc; exact absurd (Finset.mem_univ z0) hc
    rw [hVP, hPV]; norm_num
  have hsin_lb : θ ≤ 2 * Real.sin θ := by
    have hsub := Real.sin_gt_sub_cube hθ_pos
    nlinarith
  have hsin_pos : 0 ≤ Real.sin θ := by linarith
  have hlower : 2 * Real.sin θ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((-Complex.I * (Real.sin θ : ℂ)) • commutator V P)‖ := by
    have h1 := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (𝕜 := ℂ) ((-Complex.I * (Real.sin θ : ℂ)) • commutator V P))
      (ket z1)
    rw [norm_ket, mul_one] at h1
    have h2 : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((-Complex.I * (Real.sin θ : ℂ)) • commutator V P) (ket z1)).ofLp z0‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((-Complex.I * (Real.sin θ : ℂ)) • commutator V P) (ket z1)‖ :=
      PiLp.norm_apply_le _ z0
    have hval : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((-Complex.I * (Real.sin θ : ℂ)) • commutator V P) (ket z1)).ofLp z0‖ =
        2 * Real.sin θ := by
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.smul_mulVec, Pi.smul_apply, hcomm_apply,
        smul_eq_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
      rw [Real.norm_of_nonneg hsin_pos, norm_neg, Complex.norm_ofNat]
      ring
    linarith
  have hC_bound : C * ‖θ ^ 2‖ ≤ |C| * θ ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg θ)]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg θ)
  have hcontra : θ ≤ |C| * θ ^ 2 := le_trans hsin_lb (le_trans hlower (le_trans hle hC_bound))
  have hdiv : 1 ≤ |C| * θ := by nlinarith
  have hlt1 : |C| * θ < 1 := by
    calc |C| * θ ≤ |C| * (1 / (|C| + 1)) := mul_le_mul_of_nonneg_left hθ_le_inv (abs_nonneg C)
      _ = |C| / (|C| + 1) := by ring
      _ < 1 := by rw [div_lt_one (by positivity)]; linarith
  linarith

/-! ### Section 3.1.3: Residual Statistical Diagnostics (`main.tex:727-768`) -/

/-- Normalized Shannon entropy `S = (-∑ p_μ ln p_μ) / ln N`, defined directly via
`Cslib.Probability.PMF.entropy` (`eq:shannon_entropy`, `main.tex:729-735`). -/
noncomputable def normShannonEntropy {ι : Type*} [Fintype ι] (p : PMF ι) : ℝ :=
  Cslib.Probability.PMF.entropy p / Real.logb 2 (Fintype.card ι)

/-- Change-of-base identity showing `normShannonEntropy` equals the natural-logarithm formula
`(-∑ p_μ ln p_μ) / ln N` in Eq. (`eq:shannon_entropy`). -/
theorem normShannonEntropy_eq_ln {ι : Type*} [Fintype ι] (p : PMF ι) :
    normShannonEntropy p =
      (∑ μ : ι, Real.negMulLog (p μ).toReal) / Real.log (Fintype.card ι) := by
  rw [normShannonEntropy, Cslib.Probability.PMF.entropy_eq_sum, Real.logb,
    div_div_div_cancel_right₀ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))]

/-- Normalized Shannon entropy is nonnegative (`0 ≤ S`). -/
theorem normShannonEntropy_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (p : PMF ι) :
    0 ≤ normShannonEntropy p := by
  rw [normShannonEntropy]
  have h1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  exact div_nonneg (Cslib.Probability.PMF.entropy_nonneg p)
    (Real.logb_nonneg (by norm_num) h1)

/-- Normalized Shannon entropy is at most `1` (`S ≤ 1`) whenever `2 ≤ Fintype.card ι`. -/
theorem normShannonEntropy_le_one {ι : Type*} [Fintype ι] (p : PMF ι)
    (hcard : 2 ≤ Fintype.card ι) :
    normShannonEntropy p ≤ 1 := by
  rw [normShannonEntropy]
  have hpos : 0 < Real.logb 2 (Fintype.card ι) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < Fintype.card ι))
  rw [div_le_one hpos]
  exact Cslib.Probability.PMF.entropy_le_log_card p

/-- A localized (pure) residual distribution has normalized Shannon entropy `0`. -/
@[simp] theorem normShannonEntropy_pure {ι : Type*} [Fintype ι] (a : ι) :
    normShannonEntropy (PMF.pure a) = 0 := by
  simp [normShannonEntropy]

/-- A uniform residual distribution attains maximum normalized Shannon entropy `1` (`N ≥ 2`). -/
theorem normShannonEntropy_uniform {ι : Type*} [Fintype ι] [Nonempty ι]
    (hcard : 2 ≤ Fintype.card ι) :
    normShannonEntropy (Cslib.Probability.PMF.uniformOfFintype ι) = 1 := by
  rw [normShannonEntropy, Cslib.Probability.PMF.entropy_uniform]
  have hpos : 0 < Real.logb 2 (Fintype.card ι) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < Fintype.card ι))
  exact div_self (ne_of_gt hpos)

/-- Participation ratio `PR = 1 / ∑_μ p_μ^2` (`eq:participation_ratio`, `main.tex:756-759`). -/
noncomputable def participationRatio {ι : Type*} [Fintype ι] (p : PMF ι) : ℝ :=
  (∑ μ : ι, ((p μ).toReal) ^ 2)⁻¹

private lemma pmf_sum_toReal {ι : Type*} [Fintype ι] (p : PMF ι) :
    ∑ μ : ι, (p μ).toReal = 1 := by
  have h1 : ∑ μ : ι, p μ = 1 := by
    have hts := p.tsum_coe
    rwa [tsum_fintype] at hts
  have hne : ∀ μ ∈ (Finset.univ : Finset ι), p μ ≠ ⊤ := fun μ _ ↦ PMF.apply_ne_top p μ
  rw [← ENNReal.toReal_sum hne, h1, ENNReal.toReal_one]

private lemma pmf_sum_sq_pos {ι : Type*} [Fintype ι] (p : PMF ι) :
    0 < ∑ μ : ι, ((p μ).toReal) ^ 2 := by
  obtain ⟨a, ha⟩ := p.support_nonempty
  have hapos : 0 < (p a).toReal := ENNReal.toReal_pos ha (PMF.apply_ne_top p a)
  exact lt_of_lt_of_le (sq_pos_of_pos hapos)
    (Finset.single_le_sum (f := fun μ : ι ↦ ((p μ).toReal) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a))

/-- Participation ratio is at least `1` (`1 ≤ PR`). -/
theorem one_le_participationRatio {ι : Type*} [Fintype ι] (p : PMF ι) :
    1 ≤ participationRatio p := by
  rw [participationRatio, one_le_inv₀ (pmf_sum_sq_pos p)]
  calc ∑ μ : ι, ((p μ).toReal) ^ 2
      ≤ ∑ μ : ι, (p μ).toReal := by
        refine Finset.sum_le_sum fun μ _ ↦ ?_
        have hle1 : (p μ).toReal ≤ 1 := by
          have hle : p μ ≤ 1 := PMF.coe_le_one p μ
          exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hle)
        nlinarith [ENNReal.toReal_nonneg (a := p μ)]
    _ = 1 := pmf_sum_toReal p

/-- Participation ratio is at most `Fintype.card ι` (`PR ≤ N`). -/
theorem participationRatio_le_card {ι : Type*} [Fintype ι] (p : PMF ι) :
    participationRatio p ≤ Fintype.card ι := by
  have hpos := pmf_sum_sq_pos p
  have hcs : (∑ μ : ι, (p μ).toReal) ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ μ : ι, ((p μ).toReal) ^ 2 := by
    have hnn : 0 ≤ ∑ μ : ι, ∑ ν : ι, ((p μ).toReal - (p ν).toReal) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ μ : ι, ∑ ν : ι, ((p μ).toReal - (p ν).toReal) ^ 2 =
        2 * ((Fintype.card ι : ℝ) * (∑ μ : ι, ((p μ).toReal) ^ 2) -
          (∑ μ : ι, (p μ).toReal) ^ 2) := by
      have hterm : ∀ μ ν : ι, ((p μ).toReal - (p ν).toReal) ^ 2 =
          ((p μ).toReal) ^ 2 - 2 * ((p μ).toReal * (p ν).toReal) + ((p ν).toReal) ^ 2 :=
        fun _ _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      ring
    linarith
  rw [pmf_sum_toReal, one_pow] at hcs
  rw [participationRatio, inv_le_iff_one_le_mul₀ hpos]
  linarith

/-- A pure (single-component) distribution has participation ratio `1`. -/
@[simp] theorem participationRatio_pure {ι : Type*} [Fintype ι] (a : ι) :
    participationRatio (PMF.pure a) = 1 := by
  classical
  rw [participationRatio]
  have hsum : ∑ μ : ι, ((PMF.pure a μ).toReal) ^ 2 = 1 := by
    rw [Finset.sum_eq_single a]
    · simp [PMF.pure_apply]
    · intro x _ hx; simp [PMF.pure_apply, hx]
    · intro hc; exact absurd (Finset.mem_univ a) hc
  rw [hsum, inv_one]

/-- A uniform distribution has participation ratio `N = Fintype.card ι`. -/
@[simp] theorem participationRatio_uniform {ι : Type*} [Fintype ι] [Nonempty ι] :
    participationRatio (Cslib.Probability.PMF.uniformOfFintype ι) = Fintype.card ι := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [participationRatio]
  have hsum : ∑ μ : ι, ((Cslib.Probability.PMF.uniformOfFintype ι μ).toReal) ^ 2 =
      (Fintype.card ι : ℝ)⁻¹ := by
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hne]
  rw [hsum, inv_inv]

/-- **Jensen entropy–participation-ratio inequality**: `ln(PR) ≤ S · ln N = H_nat(p)`
(relating Eqs. `eq:shannon_entropy` and `eq:participation_ratio`). -/
theorem log_participationRatio_le_entropy {ι : Type*} [Fintype ι] (p : PMF ι)
    (hcard : 2 ≤ Fintype.card ι) :
    Real.log (participationRatio p) ≤
      normShannonEntropy p * Real.log (Fintype.card ι) := by
  have hlogN : Real.log (Fintype.card ι) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card ι)))
  rw [normShannonEntropy_eq_ln, div_mul_cancel₀ _ hlogN, participationRatio, Real.log_inv]
  classical
  set supp := Finset.univ.filter fun μ : ι ↦ p μ ≠ 0
  have hsum_w : ∑ μ ∈ supp, (p μ).toReal = 1 := by
    rw [← pmf_sum_toReal p]
    refine Finset.sum_subset (Finset.subset_univ supp) fun μ _ hnot ↦ ?_
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    simp [hnot]
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := supp)
    (w := fun μ ↦ (p μ).toReal) (p := fun μ ↦ (p μ).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) hsum_w
    (fun μ hμ ↦ by
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hμ
      exact Set.mem_Ioi.mpr (ENNReal.toReal_pos hμ (PMF.apply_ne_top p μ)))
  have hsq_eq : ∑ μ ∈ supp, (p μ).toReal * (p μ).toReal = ∑ μ : ι, ((p μ).toReal) ^ 2 := by
    simp_rw [← sq]
    refine Finset.sum_subset (Finset.subset_univ supp) fun μ _ hnot ↦ ?_
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    simp [hnot]
  have hlog_eq : ∑ μ ∈ supp, (p μ).toReal * Real.log (p μ).toReal =
      -(∑ μ : ι, Real.negMulLog (p μ).toReal) := by
    rw [← Finset.sum_neg_distrib]
    have hterm : ∀ μ : ι, -Real.negMulLog (p μ).toReal = (p μ).toReal * Real.log (p μ).toReal := by
      intro μ; simp [Real.negMulLog]
    simp_rw [hterm]
    refine Finset.sum_subset (Finset.subset_univ supp) fun μ _ hnot ↦ ?_
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    simp [hnot]
  simp only [smul_eq_mul] at hjensen
  rw [hsq_eq, hlog_eq] at hjensen
  linarith

/-- Descending-sorted probability list `[p_(1), …, p_(N)]` of a finite `PMF`. -/
noncomputable def sortedWeights {ι : Type*} [Fintype ι] (p : PMF ι) : List ℝ :=
  (Finset.univ.val.map fun μ : ι ↦ (p μ).toReal).sort (· ≥ ·)

/-- Top-`K` probability mass `M_K = ∑_{i=1}^K p_(i)` (`eq:topk_mass`, `main.tex:763-767`). -/
noncomputable def topKMass {ι : Type*} [Fintype ι] (p : PMF ι) (K : ℕ) : ℝ :=
  ((sortedWeights p).take K).sum

private lemma sortedWeights_length {ι : Type*} [Fintype ι] (p : PMF ι) :
    (sortedWeights p).length = Fintype.card ι := by
  simp [sortedWeights, Finset.card_univ]

private lemma sortedWeights_sum {ι : Type*} [Fintype ι] (p : PMF ι) :
    (sortedWeights p).sum = 1 := by
  have h1 : ((sortedWeights p : Multiset ℝ).sum) = ∑ μ : ι, (p μ).toReal := by
    rw [sortedWeights, Multiset.sort_eq]; rfl
  simpa [pmf_sum_toReal] using h1

private lemma sortedWeights_nonneg {ι : Type*} [Fintype ι] (p : PMF ι) {x : ℝ}
    (hx : x ∈ sortedWeights p) : 0 ≤ x := by
  rw [sortedWeights, Multiset.mem_sort, Multiset.mem_map] at hx
  obtain ⟨μ, _, rfl⟩ := hx
  exact ENNReal.toReal_nonneg

private lemma sortedWeights_pairwise {ι : Type*} [Fintype ι] (p : PMF ι) :
    (sortedWeights p).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

/-- `M_0 = 0`. -/
@[simp] theorem topKMass_zero {ι : Type*} [Fintype ι] (p : PMF ι) :
    topKMass p 0 = 0 := by
  simp [topKMass]

/-- `0 ≤ M_K`. -/
theorem topKMass_nonneg {ι : Type*} [Fintype ι] (p : PMF ι) (K : ℕ) :
    0 ≤ topKMass p K := by
  rw [topKMass]
  exact List.sum_nonneg fun x hx ↦ sortedWeights_nonneg p (List.mem_of_mem_take hx)

/-- `M_K` is monotone in `K`. -/
theorem topKMass_mono {ι : Type*} [Fintype ι] (p : PMF ι) {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) :
    topKMass p K₁ ≤ topKMass p K₂ := by
  rw [topKMass, topKMass]
  have hsplit : (sortedWeights p).take K₂ =
      (sortedWeights p).take K₁ ++ ((sortedWeights p).take K₂).drop K₁ := by
    have h1 := (List.take_append_drop K₁ ((sortedWeights p).take K₂)).symm
    rwa [List.take_take, Nat.min_eq_left h] at h1
  rw [hsplit, List.sum_append]
  have hnonneg : 0 ≤ (((sortedWeights p).take K₂).drop K₁).sum :=
    List.sum_nonneg fun x hx ↦
      sortedWeights_nonneg p (List.mem_of_mem_take (List.mem_of_mem_drop hx))
  linarith

/-- `M_N = 1` whenever `Fintype.card ι ≤ K`. -/
theorem topKMass_card {ι : Type*} [Fintype ι] (p : PMF ι) {K : ℕ} (hK : Fintype.card ι ≤ K) :
    topKMass p K = 1 := by
  rw [topKMass, List.take_of_length_le (by rw [sortedWeights_length]; exact hK), sortedWeights_sum]

/-- `M_K ≤ 1` for every `K`. -/
theorem topKMass_le_one {ι : Type*} [Fintype ι] (p : PMF ι) (K : ℕ) :
    topKMass p K ≤ 1 := by
  by_cases hK : K ≤ Fintype.card ι
  · calc topKMass p K ≤ topKMass p (Fintype.card ι) := topKMass_mono p hK
      _ = 1 := topKMass_card p le_rfl
  · rw [topKMass_card p (le_of_not_ge hK)]

/-- **Uniform lower bound on Top-`K` mass**: `K / N ≤ M_K` for every `K ≤ N`. -/
theorem topKMass_ge_div_card {ι : Type*} [Fintype ι] [Nonempty ι] (p : PMF ι)
    {K : ℕ} (hK : K ≤ Fintype.card ι) :
    (K : ℝ) / (Fintype.card ι : ℝ) ≤ topKMass p K := by
  set l := sortedWeights p
  have hlen : l.length = Fintype.card ι := sortedWeights_length p
  have hsum : l.sum = 1 := sortedWeights_sum p
  have hpw : l.Pairwise (· ≥ ·) := sortedWeights_pairwise p
  have hsplit : l = l.take K ++ l.drop K := (List.take_append_drop K l).symm
  have hlen_t : (l.take K).length = K := by rw [List.length_take, hlen, Nat.min_eq_left hK]
  have hlen_d : (l.drop K).length = Fintype.card ι - K := by rw [List.length_drop, hlen]
  have hrel : ∀ a ∈ l.take K, ∀ b ∈ l.drop K, b ≤ a := by
    have hpw2 := hpw
    rw [hsplit, List.pairwise_append] at hpw2
    exact fun a ha b hb ↦ hpw2.2.2 a ha b hb
  -- Double-sum inequality: `|drop| * sum(take) ≥ |take| * sum(drop)`.
  have hcross : ((l.take K).length : ℝ) * (l.drop K).sum ≤
      ((l.drop K).length : ℝ) * (l.take K).sum := by
    have hgen : ∀ (xs ys : List ℝ), (∀ a ∈ xs, ∀ b ∈ ys, b ≤ a) →
        (xs.length : ℝ) * ys.sum ≤ (ys.length : ℝ) * xs.sum := by
      intro xs
      induction xs with
      | nil => intro ys _; simp
      | cons x xs ih =>
        intro ys hxy
        have hstep : ys.sum ≤ (ys.length : ℝ) * x := by
          clear ih
          induction ys with
          | nil => simp
          | cons y ys' ihy =>
            simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
              one_mul]
            have h1 : y ≤ x := hxy x (by simp) y (by simp)
            have h2 := ihy fun a ha b hb ↦ hxy a ha b (by simp [hb])
            linarith
        have hih := ih ys fun a ha b hb ↦ hxy a (by simp [ha]) b hb
        simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one, add_mul, mul_add,
          one_mul]
        linarith
    exact hgen (l.take K) (l.drop K) hrel
  have hsum_split : (l.take K).sum + (l.drop K).sum = 1 := by
    rw [← List.sum_append, ← hsplit, hsum]
  rw [hlen_t, hlen_d] at hcross
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hN_pos, topKMass]
  have hcast : ((Fintype.card ι - K : ℕ) : ℝ) = (Fintype.card ι : ℝ) - (K : ℝ) :=
    Nat.cast_sub hK
  rw [hcast] at hcross
  nlinarith

/-- **Localization inequality**: `1 ≤ M_1 · PR` (relating Eqs. `eq:participation_ratio` and
`eq:topk_mass`: a low participation ratio forces large top-`1` probability mass). -/
theorem one_le_topKMass_one_mul_participationRatio {ι : Type*} [Fintype ι] (p : PMF ι) :
    1 ≤ topKMass p 1 * participationRatio p := by
  have hpos := pmf_sum_sq_pos p
  have hmax : ∀ μ : ι, (p μ).toReal ≤ topKMass p 1 := by
    intro μ
    have hmem : (p μ).toReal ∈ sortedWeights p := by
      rw [sortedWeights, Multiset.mem_sort, Multiset.mem_map]
      exact ⟨μ, Finset.mem_univ μ, rfl⟩
    have hne : sortedWeights p ≠ [] := List.ne_nil_of_mem hmem
    cases hl : sortedWeights p with
    | nil => exact absurd hl hne
    | cons x xs =>
      have hpw := sortedWeights_pairwise p
      rw [hl, List.pairwise_cons] at hpw
      rw [topKMass, hl]
      simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
      rw [hl, List.mem_cons] at hmem
      rcases hmem with rfl | hxs
      · exact le_rfl
      · exact hpw.1 _ hxs
  have hsum_le : ∑ μ : ι, ((p μ).toReal) ^ 2 ≤ topKMass p 1 := by
    calc ∑ μ : ι, ((p μ).toReal) ^ 2
        ≤ ∑ μ : ι, topKMass p 1 * (p μ).toReal := by
          refine Finset.sum_le_sum fun μ _ ↦ ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hmax μ) ENNReal.toReal_nonneg
      _ = topKMass p 1 * ∑ μ : ι, (p μ).toReal := (Finset.mul_sum _ _ _).symm
      _ = topKMass p 1 := by rw [pmf_sum_toReal, mul_one]
  rw [participationRatio, ← div_eq_mul_inv, one_le_div hpos]
  exact hsum_le

/-! ### Joint non-vacuity witness on minimal-basis `H₂` (`4` spin-orbitals, `2` electrons) -/

/-- **Non-degenerate joint non-vacuity witness**: on `4` spin-orbitals (minimal-basis `H₂` with
`2` electrons occupying orbitals `2, 3`), simultaneously inhabits:
1. `IsPureExcitation [1, 0] [3, 2]` and `IsTransferGenerator` for `fermionGenerator`;
2. `IsTransferGenerator` for `singleYPauliGen`;
3. `restrictedCumulant` exact HF invariance on a single-excitation + spectator term;
4. `mcPMF` with `0 < mcResidualMass`, `mcPMF_prev_eq_zero`, and `0 < normShannonEntropy`,
   `1 ≤ participationRatio ≤ 16`, and `topKMass` strictly inside `(0, 1)`. -/
theorem h2_minimal_basis_joint_witness :
    let z₀ : Fin 4 → Bool := fun i ↦ decide (i = 2 ∨ i = 3)
    let z₁ : Fin 4 → Bool := fun i ↦ decide (i = 0 ∨ i = 1)
    let z₂ : Fin 4 → Bool := fun i ↦ decide (i = 0 ∨ i = 3)
    let ps : List (Fin 4) := [1, 0]
    let qs : List (Fin 4) := [3, 2]
    let c : (Fin 4 → Bool) → ℂ := fun z ↦
      if z = z₁ then (3 : ℂ) else if z = z₂ then (4 : ℂ) else 0
    IsPureExcitation ps qs ∧
    (∃ s : ℂ, (s = 1 ∨ s = -1) ∧ IsTransferGenerator (s • fermionGenerator ps qs) z₀ z₁) ∧
    IsTransferGenerator (singleYPauliGen z₀ z₁ 0) z₀ z₁ ∧
    (restrictedCumulant z₀ [0] [2] {3} *ᵥ (ket z₀).ofLp =
      (fermionExcitation [0] [2] * spectatorOp {3}) *ᵥ (ket z₀).ofLp) ∧
    (0 < mcResidualMass c z₀ (fun _ ↦ false)) ∧
    (∃ hpos : 0 < mcResidualMass c z₀ (fun _ ↦ false),
      let p := mcPMF c z₀ (fun _ ↦ false) hpos
      p (fun _ ↦ false) = 0 ∧
      0 < normShannonEntropy p ∧ normShannonEntropy p ≤ 1 ∧
      1 ≤ participationRatio p ∧ participationRatio p ≤ 16 ∧
      topKMass p 1 = 16 / 25) := by
  intro z₀ z₁ z₂ ps qs c
  have hpure : IsPureExcitation ps qs := ⟨rfl, by decide, by decide, by decide, by decide⟩
  have hz1_eq : z₀ + listMask qs + listMask ps = z₁ := by
    ext i
    simp only [Pi.add_apply, listMask_apply_of_nodup hpure.nodup_q,
      listMask_apply_of_nodup hpure.nodup_p]
    fin_cases i <;> decide
  have hferm : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      IsTransferGenerator (s • fermionGenerator ps qs) z₀ z₁ := by
    obtain ⟨s, hs, htg⟩ :=
      fermionGenerator_isTransferGenerator hpure (z₀ := z₀) (by decide) (by decide)
    exact ⟨s, hs, hz1_eq ▸ htg⟩
  have hpauli : IsTransferGenerator (singleYPauliGen z₀ z₁ 0) z₀ z₁ :=
    singleYPauliGen_isTransferGenerator (by decide : z₀ 0 ≠ z₁ 0)
  have hcum : restrictedCumulant z₀ [0] [2] {3} *ᵥ (ket z₀).ofLp =
      (fermionExcitation [0] [2] * spectatorOp {3}) *ᵥ (ket z₀).ofLp :=
    restrictedCumulant_mulVec_ket_ref z₀ (ps := [0]) (qs := [2]) rfl ({3} : Finset (Fin 4))
  let zPrev : Fin 4 → Bool := fun _ ↦ false
  have hc_z1 : c z₁ = 3 := by dsimp only [c]; rw [ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
  have hne12 : z₂ ≠ z₁ := by decide
  have hc_z2 : c z₂ = 4 := by
    dsimp only [c]
    rw [ite_eq_right (fun hc ↦ absurd hc hne12), ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
  have hc_other : ∀ μ : Fin 4 → Bool, μ ≠ z₁ → μ ≠ z₂ → c μ = 0 := by
    intro μ h1 h2; dsimp only [c]
    rw [ite_eq_right (fun hc ↦ absurd hc h1), ite_eq_right (fun hc ↦ absurd hc h2)]
  have hz1_dom : z₁ ∈ mcDomain z₀ zPrev := by
    rw [mcDomain, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by decide⟩
  have hz2_dom : z₂ ∈ mcDomain z₀ zPrev := by
    rw [mcDomain, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by decide⟩
  have hmass : mcResidualMass c z₀ zPrev = 25 := by
    rw [mcResidualMass]
    have hsub : {z₁, z₂} ⊆ mcDomain z₀ zPrev := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hz1_dom
      · exact hz2_dom
    have hsum : ∑ μ ∈ mcDomain z₀ zPrev, ‖c μ‖ ^ 2 = ∑ μ ∈ ({z₁, z₂} : Finset _), ‖c μ‖ ^ 2 := by
      refine (Finset.sum_subset hsub fun μ _ hnot ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [hc_other μ hnot.1 hnot.2, norm_zero, zero_pow two_ne_zero]
    rw [hsum, Finset.sum_pair hne12.symm, hc_z1, hc_z2]
    norm_num
  have hpos : 0 < mcResidualMass c z₀ zPrev := by rw [hmass]; norm_num
  have hsq25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hpure, hferm, hpauli, hcum, hpos, hpos, ?_⟩
  set p := mcPMF c z₀ zPrev hpos
  have hp_prev : p zPrev = 0 := mcPMF_prev_eq_zero c z₀ zPrev hpos
  have hp_z1 : (p z₁).toReal = 9 / 25 := by
    rw [mcPMF_apply, mcNormAmp, ite_eq_left_iff.mpr fun hc ↦ absurd hz1_dom hc,
      hmass, hsq25, hc_z1, norm_div]
    norm_num
  have hp_z2 : (p z₂).toReal = 16 / 25 := by
    rw [mcPMF_apply, mcNormAmp, ite_eq_left_iff.mpr fun hc ↦ absurd hz2_dom hc,
      hmass, hsq25, hc_z2, norm_div]
    norm_num
  have hp_other : ∀ μ : Fin 4 → Bool, μ ≠ z₁ → μ ≠ z₂ → (p μ).toReal = 0 := by
    intro μ h1 h2
    rw [mcPMF_apply, mcNormAmp]
    by_cases hμ : μ ∈ mcDomain z₀ zPrev
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hμ hc, hc_other μ h1 h2, zero_div, norm_zero,
        zero_pow two_ne_zero]
    · rw [ite_eq_right (fun hc ↦ absurd hc hμ), norm_zero, zero_pow two_ne_zero]
  have hcard : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hS_pos : 0 < normShannonEntropy p := by
    rw [normShannonEntropy_eq_ln, hcard]
    have hlog16 : 0 < Real.log (16 : ℝ) := Real.log_pos (by norm_num)
    refine div_pos ?_ hlog16
    have hsum : ∑ μ : Fin 4 → Bool, Real.negMulLog (p μ).toReal =
        Real.negMulLog (9 / 25 : ℝ) + Real.negMulLog (16 / 25 : ℝ) := by
      have hsub : ({z₁, z₂} : Finset (Fin 4 → Bool)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun μ _ hnot ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [hp_other μ hnot.1 hnot.2, Real.negMulLog_zero]),
        Finset.sum_pair hne12.symm, hp_z1, hp_z2]
    rw [hsum]
    have h1 : 0 < Real.negMulLog (9 / 25 : ℝ) := by
      rw [Real.negMulLog]
      exact mul_pos_of_neg_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
    have h2 : 0 < Real.negMulLog (16 / 25 : ℝ) := by
      rw [Real.negMulLog]
      exact mul_pos_of_neg_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
    linarith
  have hS_le : normShannonEntropy p ≤ 1 := normShannonEntropy_le_one p (by rw [hcard]; norm_num)
  have hPR_ge : 1 ≤ participationRatio p := one_le_participationRatio p
  have hPR_le : participationRatio p ≤ 16 := by
    simpa [hcard] using participationRatio_le_card p
  have htop1 : topKMass p 1 = 16 / 25 := by
    have hmem : (16 / 25 : ℝ) ∈ sortedWeights p := by
      rw [sortedWeights, Multiset.mem_sort, Multiset.mem_map]
      exact ⟨z₂, Finset.mem_univ z₂, hp_z2⟩
    have hall_le : ∀ x ∈ sortedWeights p, x ≤ 16 / 25 := by
      intro x hx
      rw [sortedWeights, Multiset.mem_sort, Multiset.mem_map] at hx
      obtain ⟨μ, _, rfl⟩ := hx
      by_cases h1 : μ = z₁
      · rw [h1, hp_z1]; norm_num
      · by_cases h2 : μ = z₂
        · rw [h2, hp_z2]
        · rw [hp_other μ h1 h2]; norm_num
    have hne : sortedWeights p ≠ [] := List.ne_nil_of_mem hmem
    cases hl : sortedWeights p with
    | nil => exact absurd hl hne
    | cons x xs =>
      have hpw := sortedWeights_pairwise p
      rw [hl, List.pairwise_cons] at hpw
      rw [topKMass, hl]
      simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
      have hle1 : x ≤ 16 / 25 := hall_le x (hl ▸ List.mem_cons_self)
      have hge1 : 16 / 25 ≤ x := by
        rw [hl, List.mem_cons] at hmem
        rcases hmem with rfl | hxs
        · exact le_rfl
        · exact hpw.1 _ hxs
      linarith
  exact ⟨hp_prev, hS_pos, hS_le, hPR_ge, hPR_le, htop1⟩

end Papers.arxiv_2603_08025
