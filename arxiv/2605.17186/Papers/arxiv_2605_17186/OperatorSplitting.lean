module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua C Chang, "Solving linear-rate ODE
   hierarchies (like master equations) using closures and operator splitting", arXiv:2605.17186,
   https://arxiv.org/abs/2605.17186. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17186/README.md.
-/

public import PaperLib.Analysis.ODE.MassAction
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting
public import PaperLib.NumericalAnalysis.TimeIntegration.Richardson
public import PaperLib.NumericalAnalysis.TimeIntegration.ShengSuzuki
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2605_17186.Defs
public import Papers.arxiv_2605_17186.MarkovAndSignedCases
public import Papers.arxiv_2605_17186.Models

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Operator Splitting, Richardson Extrapolation, and Finite-Window Error Bounds

Formalizes Sections 2.4–2.6 and Appendix J (`sec:splitting`, `sec:splitting_scope`,
`sec:richardson`, `alg:strang`, `app:strang_proof`) of Joshua C. Chang, *"Solving linear-rate ODE
hierarchies (like master equations) using closures and operator splitting"* (`arXiv:2605.17186`).

## Main declarations

- **CRNT drift splitting (`sec:splitting_scope`)**:
  `Papers.arxiv_2605_17186.schloglMassActionDrift_split`,
  `Papers.arxiv_2605_17186.coagulationBranchingMassActionDrift_split`,
  `Papers.arxiv_2605_17186.cyclicPredatorPreyMassActionDrift_split`.
- **Strang, Richardson, Kronecker factorization & dissipative barrier (`sec:splitting`,
  `sec:richardson`, `alg:strang`)**:
  `Papers.arxiv_2605_17186.strang_macro_error_bound`,
  `Papers.arxiv_2605_17186.richardson_macro_error_bound`,
  `Papers.arxiv_2605_17186.exp_smul_sum_of_commute`,
  `Papers.arxiv_2605_17186.exp_kroneckerSum_eq_kronecker`,
  `Papers.arxiv_2605_17186.dissipative_splitting_order_three_obstruction`,
  `Papers.arxiv_2605_17186.yoshidaForest_mmInf_amplification`.
- **Projected finite-window Strang error accounting (`app:strang_proof`)**:
  `Papers.arxiv_2605_17186.projected_strang_error_bound`,
  `Papers.arxiv_2605_17186.projected_strang_pureDeath_witness`,
  `Papers.arxiv_2605_17186.mmInf_backward_degree_one_invariance`,
  `Papers.arxiv_2605_17186.mmInf_pureDeath_compKernelRecover_of_gt`.
-/

public section

namespace Papers.arxiv_2605_17186

/-! ### 1. Chemical Reaction Network Drift Splittings (`sec:splitting_scope`) -/

section CRNTDriftSplitting

/-- Exact mass-action drift decomposition for `schloglNetwork` (`2X ⇌ 3X`, `∅ ⇌ X`) into
linear-rate affine drift `k₂ - k₋₂ x` plus non-affine cubic/quadratic drift `k₁ x² - k₋₁ x³`. -/
theorem schloglMassActionDrift_split (k1 km1 k2 km2 : ℝ) (x : Fin 1 → ℝ) :
    (schloglNetwork k1 km1 k2 km2).massActionDrift x 0 =
      (k2 - km2 * x 0) + (k1 * x 0 ^ 2 - km1 * x 0 ^ 3) := by
  rw [ODE.MassActionNetwork.massActionDrift_eq_sum_unitReactionDrift, schloglNetwork_def]
  simp only [Finset.sum_apply, Fin.sum_univ_four, ODE.MassActionNetwork.unitReactionDrift_eq_smul,
    Pi.smul_apply, smul_eq_mul, ODE.MassActionNetwork.complexMonomial_def,
    Fin.prod_univ_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  ring

/-- Exact mass-action drift decomposition for `coagulationBranchingNetwork`
(`∅ → X`, `X → ∅`, `X → 2X`, `2X → X`) into linear-rate drift `ν + (λ - μ) x` plus
non-affine coagulation drift `-γ x²`. -/
theorem coagulationBranchingMassActionDrift_split (nu mu lam gamma : ℝ) (x : Fin 1 → ℝ) :
    (coagulationBranchingNetwork nu mu lam gamma).massActionDrift x 0 =
      (nu + (lam - mu) * x 0) + (-gamma * x 0 ^ 2) := by
  rw [ODE.MassActionNetwork.massActionDrift_eq_sum_unitReactionDrift,
    coagulationBranchingNetwork_def]
  simp only [Finset.sum_apply, Fin.sum_univ_four, ODE.MassActionNetwork.unitReactionDrift_eq_smul,
    Pi.smul_apply, smul_eq_mul, ODE.MassActionNetwork.complexMonomial_def,
    Fin.prod_univ_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  ring

/-- Exact mass-action drift decomposition for `cyclicPredatorPreyNetwork` (`2 ≤ K`):
species `s` has linear birth-death drift `ν_s - μ_s x_s` plus bilinear cyclic predation drift
`γ x_{(s+K-1) mod K} x_s - γ x_s x_{(s+1) mod K}`. -/
theorem cyclicPredatorPreyMassActionDrift_split {K : ℕ} (hK : 2 ≤ K) (nu mu : Fin K → ℝ)
    (gamma : ℝ) (x : Fin K → ℝ) (s : Fin K) :
    (cyclicPredatorPreyNetwork (by omega : 0 < K) nu mu gamma).massActionDrift x s =
      (nu s - mu s * x s) +
        (gamma * x ⟨((s : ℕ) + K - 1) % K, Nat.mod_lt _ (by omega)⟩ * x s -
          gamma * x s * x ⟨((s : ℕ) + 1) % K, Nat.mod_lt _ (by omega)⟩) := by
  have hK0 : 0 < K := by omega
  let M := cyclicPredatorPreyNetwork hK0 nu mu gamma
  change M.massActionDrift x s = _
  rw [ODE.MassActionNetwork.massActionDrift_eq_sum_unitReactionDrift]
  simp only [Finset.sum_apply, ODE.MassActionNetwork.unitReactionDrift_eq_smul, Pi.smul_apply,
    smul_eq_mul]
  have hrange : ∀ f : ℕ → ℝ, ∑ r ∈ Finset.range (3 * K), f r =
      (∑ k ∈ Finset.range K, f k) + (∑ k ∈ Finset.range K, f (K + k)) +
        (∑ k ∈ Finset.range K, f (2 * K + k)) := fun f ↦ by
    rw [show 3 * K = 2 * K + K by omega, Finset.sum_range_add,
      show 2 * K = K + K by omega, Finset.sum_range_add]
  have hsum : (∑ j : Fin (3 * K), (M.stoichiometricVec j s : ℝ) * M.massActionFlux x j) =
      (∑ i : Fin K, (M.stoichiometricVec ⟨0 + (i : ℕ), by omega⟩ s : ℝ) *
        M.massActionFlux x ⟨0 + (i : ℕ), by omega⟩) +
      (∑ i : Fin K, (M.stoichiometricVec ⟨K + (i : ℕ), by omega⟩ s : ℝ) *
        M.massActionFlux x ⟨K + (i : ℕ), by omega⟩) +
      (∑ i : Fin K, (M.stoichiometricVec ⟨2 * K + (i : ℕ), by omega⟩ s : ℝ) *
        M.massActionFlux x ⟨2 * K + (i : ℕ), by omega⟩) := by
    have h1 : (∑ j : Fin (3 * K), (M.stoichiometricVec j s : ℝ) * M.massActionFlux x j) =
        ∑ r ∈ Finset.range (3 * K),
          if hr : r < 3 * K then
            (M.stoichiometricVec ⟨r, hr⟩ s : ℝ) * M.massActionFlux x ⟨r, hr⟩
          else 0 := by
      symm
      refine Finset.sum_bij' (fun r hr ↦ ⟨r, Finset.mem_range.mp hr⟩) (fun j _ ↦ (j : ℕ))
        (fun _ _ ↦ Finset.mem_univ _) (fun j _ ↦ Finset.mem_range.mpr j.isLt)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun r hr ↦ ?_
      simp [Finset.mem_range.mp hr]
    rw [h1, hrange]
    have hblk (off : ℕ) (hoff : off + K ≤ 3 * K) :
        (∑ k ∈ Finset.range K,
          if hr : off + k < 3 * K then
            (M.stoichiometricVec ⟨off + k, hr⟩ s : ℝ) * M.massActionFlux x ⟨off + k, hr⟩
          else 0) =
        ∑ i : Fin K, (M.stoichiometricVec ⟨off + (i : ℕ), by omega⟩ s : ℝ) *
          M.massActionFlux x ⟨off + (i : ℕ), by omega⟩ := by
      refine Finset.sum_bij' (fun k hk ↦ ⟨k, Finset.mem_range.mp hk⟩) (fun i _ ↦ (i : ℕ))
        (fun _ _ ↦ Finset.mem_univ _) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun k hk ↦ ?_
      have hk' : k < K := Finset.mem_range.mp hk
      simp [show off + k < 3 * K by omega]
    have hblk0 := hblk 0 (by omega)
    simp only [zero_add] at hblk0
    rw [hblk0, hblk K (by omega), hblk (2 * K) (by omega)]
    simp only [zero_add]
  have hgoal_eq : (∑ j : Fin (3 * K),
      M.rate j * (M.complexMonomial x (M.sourceComplex j) * M.stoichiometricMatrixRing ℝ s j)) =
      ∑ j : Fin (3 * K), (M.stoichiometricVec j s : ℝ) * M.massActionFlux x j :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [ODE.MassActionNetwork.massActionFlux_def,
        ODE.MassActionNetwork.stoichiometricMatrixRing_apply,
        ODE.MassActionNetwork.stoichiometricVec_apply, Int.cast_sub, Int.cast_natCast]
      ring
  rw [hgoal_eq, hsum]
  have hbirth : (∑ i : Fin K, (M.stoichiometricVec ⟨0 + (i : ℕ), by omega⟩ s : ℝ) *
      M.massActionFlux x ⟨0 + (i : ℕ), by omega⟩) = nu s := by
    rw [Finset.sum_eq_single s]
    · simp [M, ODE.MassActionNetwork.massActionFlux_def,
        ODE.MassActionNetwork.complexMonomial_def, s.isLt]
    · intro i _ his
      have hne : (s : ℕ) ≠ (i : ℕ) := fun h ↦ his (Fin.ext h.symm)
      simp [M, i.isLt, hne]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hdeath : (∑ i : Fin K, (M.stoichiometricVec ⟨K + (i : ℕ), by omega⟩ s : ℝ) *
      M.massActionFlux x ⟨K + (i : ℕ), by omega⟩) = -mu s * x s := by
    rw [Finset.sum_eq_single s]
    · have hlt1 : ¬(K + (s : ℕ) < K) := by omega
      have hlt2 : K + (s : ℕ) < 2 * K := by omega
      have hsub : K + (s : ℕ) - K = (s : ℕ) := by omega
      have hlt3 : ¬(1 + (s : ℕ) = 0) := by omega
      have hlt4 : 1 + (s : ℕ) < 1 + K := by omega
      simp only [M, ODE.MassActionNetwork.stoichiometricVec_def,
        ODE.MassActionNetwork.massActionFlux_def, ODE.MassActionNetwork.complexMonomial_def,
        cyclicPredatorPreyNetwork_complexMatrix, cyclicPredatorPreyNetwork_sourceComplex,
        cyclicPredatorPreyNetwork_targetComplex, cyclicPredatorPreyNetwork_rate,
        hlt1, hlt2, hsub, hlt3, hlt4, ↓reduceDIte, ↓reduceIte, Matrix.of_apply,
        Nat.add_sub_cancel_left, Int.ofNat_zero, Nat.cast_one, zero_sub,
        Int.cast_neg, Int.cast_one]
      have hprod : (∏ u : Fin K, x u ^ (if (u : ℕ) = (s : ℕ) then 1 else 0)) = x s := by
        rw [Finset.prod_eq_single s]
        · simp
        · intro u _ hus
          have hne : (u : ℕ) ≠ (s : ℕ) := fun h ↦ hus (Fin.ext h)
          simp [hne]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      rw [hprod]; ring
    · intro i _ his
      have hne : (s : ℕ) ≠ (i : ℕ) := fun h ↦ his (Fin.ext h.symm)
      have hlt1 : ¬(K + (i : ℕ) < K) := by omega
      have hlt2 : K + (i : ℕ) < 2 * K := by omega
      simp [M, hlt1, hlt2, hne]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hpred : (∑ i : Fin K, (M.stoichiometricVec ⟨2 * K + (i : ℕ), by omega⟩ s : ℝ) *
      M.massActionFlux x ⟨2 * K + (i : ℕ), by omega⟩) =
      gamma * x ⟨((s : ℕ) + K - 1) % K, Nat.mod_lt _ hK0⟩ * x s -
        gamma * x s * x ⟨((s : ℕ) + 1) % K, Nat.mod_lt _ hK0⟩ := by
    let prev : Fin K := ⟨((s : ℕ) + K - 1) % K, Nat.mod_lt _ hK0⟩
    have hprev_succ : ((prev : ℕ) + 1) % K = (s : ℕ) := by
      dsimp only [prev]
      rw [Nat.mod_add_mod]
      have h1 : (s : ℕ) + K - 1 + 1 = (s : ℕ) + 1 * K := by omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
    have hprev_ne : prev ≠ s := by
      intro h
      have h0 := congrArg Fin.val h
      rw [← hprev_succ] at h0
      rcases Nat.lt_or_ge ((prev : ℕ) + 1) K with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at h0; omega
      · have heq : (prev : ℕ) + 1 = K := by have := prev.isLt; omega
        rw [heq, Nat.mod_self] at h0
        have : (prev : ℕ) = 0 := h0
        omega
    have hterm (i : Fin K) :
        (M.stoichiometricVec ⟨2 * K + (i : ℕ), by omega⟩ s : ℝ) *
          M.massActionFlux x ⟨2 * K + (i : ℕ), by omega⟩ =
        if i = s then -gamma * x s * x ⟨((s : ℕ) + 1) % K, Nat.mod_lt _ hK0⟩
        else if i = prev then gamma * x prev * x s
        else 0 := by
      let j : Fin K := ⟨((i : ℕ) + 1) % K, Nat.mod_lt _ hK0⟩
      have hij : i ≠ j := by
        intro h
        have h0 := congrArg Fin.val h
        dsimp only [j] at h0
        rcases Nat.lt_or_ge ((i : ℕ) + 1) K with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at h0; omega
        · have heq : (i : ℕ) + 1 = K := by have := i.isLt; omega
          rw [heq, Nat.mod_self] at h0; omega
      have hflux : M.massActionFlux x ⟨2 * K + (i : ℕ), by omega⟩ = gamma * x i * x j := by
        have h1 : ¬(2 * K + (i : ℕ) < K) := by omega
        have h2 : ¬(2 * K + (i : ℕ) < 2 * K) := by omega
        have h3 : ¬(1 + K + (2 * K + (i : ℕ) - 2 * K) = 0) := by omega
        have h4 : ¬(1 + K + (2 * K + (i : ℕ) - 2 * K) < 1 + K) := by omega
        have h5 : 1 + K + (2 * K + (i : ℕ) - 2 * K) < 1 + 2 * K := by omega
        have h6 : 1 + K + (2 * K + (i : ℕ) - 2 * K) - (1 + K) = (i : ℕ) := by omega
        simp only [M, ODE.MassActionNetwork.massActionFlux_def,
          ODE.MassActionNetwork.complexMonomial_def,
          cyclicPredatorPreyNetwork_complexMatrix, cyclicPredatorPreyNetwork_sourceComplex,
          cyclicPredatorPreyNetwork_rate,
          h1, h2, h3, h4, h5, ↓reduceDIte, ↓reduceIte, h6, Matrix.of_apply]
        have hij_val : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
        have hprod : (∏ u : Fin K, x u ^ ((if (u : ℕ) = (i : ℕ) then 1 else 0) +
            if (u : ℕ) = (j : ℕ) then 1 else 0)) = x i * x j := by
          have hmul : ∀ u : Fin K, x u ^ ((if (u : ℕ) = (i : ℕ) then 1 else 0) +
              if (u : ℕ) = (j : ℕ) then 1 else 0) =
              x u ^ (if (u : ℕ) = (i : ℕ) then 1 else 0) *
                x u ^ (if (u : ℕ) = (j : ℕ) then 1 else 0) := fun u ↦ pow_add _ _ _
          simp_rw [hmul, Finset.prod_mul_distrib]
          congr 1
          · rw [Finset.prod_eq_single i]
            · simp
            · intro u _ hui; simp [show (u : ℕ) ≠ (i : ℕ) from fun h ↦ hui (Fin.ext h)]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · rw [Finset.prod_eq_single j]
            · simp
            · intro u _ huj; simp [show (u : ℕ) ≠ (j : ℕ) from fun h ↦ huj (Fin.ext h)]
            · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hprod]; ring
      have hstoich : (M.stoichiometricVec ⟨2 * K + (i : ℕ), by omega⟩ s : ℝ) =
          (if s = j then 1 else 0) - (if s = i then 1 else 0) := by
        have h1 : ¬(2 * K + (i : ℕ) < K) := by omega
        have h2 : ¬(2 * K + (i : ℕ) < 2 * K) := by omega
        have h3 : ¬(1 + 2 * K + (2 * K + (i : ℕ) - 2 * K) = 0) := by omega
        have h4 : ¬(1 + 2 * K + (2 * K + (i : ℕ) - 2 * K) < 1 + K) := by omega
        have h5 : ¬(1 + 2 * K + (2 * K + (i : ℕ) - 2 * K) < 1 + 2 * K) := by omega
        have h6 : 1 + 2 * K + (2 * K + (i : ℕ) - 2 * K) - (1 + 2 * K) = (i : ℕ) := by omega
        have h7 : ¬(1 + K + (2 * K + (i : ℕ) - 2 * K) = 0) := by omega
        have h8 : ¬(1 + K + (2 * K + (i : ℕ) - 2 * K) < 1 + K) := by omega
        have h9 : 1 + K + (2 * K + (i : ℕ) - 2 * K) < 1 + 2 * K := by omega
        have h10 : 1 + K + (2 * K + (i : ℕ) - 2 * K) - (1 + K) = (i : ℕ) := by omega
        simp only [M, ODE.MassActionNetwork.stoichiometricVec_def,
          cyclicPredatorPreyNetwork_complexMatrix, cyclicPredatorPreyNetwork_sourceComplex,
          cyclicPredatorPreyNetwork_targetComplex,
          h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ↓reduceIte, Matrix.of_apply]
        by_cases hsi : s = i
        · subst hsi
          have hsj : (s : ℕ) ≠ ((s : ℕ) + 1) % K := fun h ↦ hij (Fin.ext h)
          simp [hsj, hij]
        · by_cases hsj : s = j
          · subst hsj
            have hij' : ((i : ℕ) + 1) % K ≠ (i : ℕ) := fun h ↦ hij (Fin.ext h.symm)
            simp [j, hij', Ne.symm hij]
          · have hsj' : (s : ℕ) ≠ ((i : ℕ) + 1) % K := fun h ↦ hsj (Fin.ext h)
            have hsi' : (s : ℕ) ≠ (i : ℕ) := fun h ↦ hsi (Fin.ext h)
            simp [hsj', hsi', hsj, hsi]
      rw [hstoich, hflux]
      by_cases his : i = s
      · subst his
        simp [hij, j]
      · by_cases hip : i = prev
        · subst hip
          have hsj : s = j := Fin.ext hprev_succ.symm
          simp [hsj, hij, Ne.symm hij]
        · have hsj : s ≠ j := by
            intro h
            have h0 : ((i : ℕ) + 1) % K = (s : ℕ) := (congrArg Fin.val h).symm
            apply hip
            ext
            dsimp only [prev]
            have h1 :
                ((i : ℕ) + 1) % K + K - 1 = (i : ℕ) + 1 + K - 1 - (((i : ℕ) + 1) / K) * K := by
              have hdiv := Nat.div_add_mod ((i : ℕ) + 1) K
              have hmul : ((i : ℕ) + 1) / K * K = K * (((i : ℕ) + 1) / K) := Nat.mul_comm _ _
              omega
            have hdiv_le : ((i : ℕ) + 1) / K ≤ 1 := by
              rw [Nat.div_le_iff_le_mul_add_pred hK0]; have := i.isLt; omega
            rcases Nat.eq_zero_or_pos (((i : ℕ) + 1) / K) with hd0 | hd1
            · rw [← h0, h1, hd0, zero_mul, Nat.sub_zero,
                show (i : ℕ) + 1 + K - 1 = (i : ℕ) + 1 * K by omega,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
            · have hd_eq : ((i : ℕ) + 1) / K = 1 := by omega
              rw [← h0, h1, hd_eq, one_mul, show (i : ℕ) + 1 + K - 1 - K = (i : ℕ) by omega,
                Nat.mod_eq_of_lt i.isLt]
          simp [his, hip, hsj, Ne.symm his]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
    simp only [↓reduceIte]
    have hrest : (∑ i ∈ Finset.univ.erase s,
        if i = s then -gamma * x s * x ⟨((s : ℕ) + 1) % K, Nat.mod_lt _ hK0⟩
        else if i = prev then gamma * x prev * x s else 0) =
        gamma * x prev * x s := by
      rw [Finset.sum_eq_single prev]
      · simp [hprev_ne]
      · intro i hi hip
        have his : i ≠ s := (Finset.mem_erase.mp hi).1
        simp [his, hip]
      · intro hp
        exact absurd (Finset.mem_erase.mpr ⟨hprev_ne, Finset.mem_univ prev⟩) hp
    rw [hrest]; ring
  rw [hbirth, hdeath, hpred]; ring

end CRNTDriftSplitting

/-! ### 2. Strang Splitting, Richardson Extrapolation, and Kronecker Factorization -/

section StrangAndKronecker

/-- **Second-order global Strang splitting convergence** (`sec:splitting`): for bounded linear
generators `L_A, L_B : X →L[ℝ] X` on a real Banach space `X` and horizon `T ≥ 0`, `n` Strang steps
of size `h ≥ 0` (`n * h ≤ T`) approximate `exp((n * h) • (L_A + L_B))` within `O(h²)`. -/
theorem strang_macro_error_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (L_A L_B : X →L[ℝ] X) {ω_A ω_B ω_AB h T : ℝ}
    (hSA : (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded L_A).HasGrowthBound ω_A 1)
    (hSB : (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded L_B).HasGrowthBound ω_B 1)
    (hSAB : (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (L_A + L_B)).HasGrowthBound
      ω_AB 1)
    (hh : 0 ≤ h) {n : ℕ} (hnT : (n : ℝ) * h ≤ T) (u₀ : X) :
    ‖(((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded L_A).strangStep
        (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded L_B) h) ^ n) u₀ -
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (L_A + L_B)).realOperator
        ((n : ℝ) * h) u₀‖ ≤
      (‖TauCeti.Semigroups.clmCommutator L_A (TauCeti.Semigroups.clmCommutator L_A L_B)‖ / 24 +
          ‖TauCeti.Semigroups.clmCommutator L_B (TauCeti.Semigroups.clmCommutator L_A L_B)‖ / 12) *
        ((n : ℝ) * h) * h ^ 2 * Real.exp (2 * max (max ω_A ω_B) (max ω_AB 0) * T) * ‖u₀‖ :=
  TauCeti.Semigroups.StronglyContinuousSemigroup.norm_strangStep_ofBounded_pow_sub_le
    hSA hSB hSAB hh hnT u₀

/-- **Fourth-order Richardson–Strang convergence (`eq:richardson`)**: combining macro-step `Δt`
and half-step `Δt / 2` Strang propagators via `(4 S_{Δt/2}² - S_{Δt}) / 3` achieves `O((T/K)⁴)`
global accuracy. -/
theorem richardson_macro_error_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (L_A L_B : X →L[ℝ] X) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ K : ℕ, 1 ≤ K →
      ‖NumericalAnalysis.strangRichardsonStep L_A L_B K T -
        NormedSpace.exp (T • (L_A + L_B))‖ ≤ C * (T / K) ^ 4 :=
  NumericalAnalysis.norm_strangRichardsonStep_sub_exp_le L_A L_B hT

/-- **Kronecker-factored half-step exponential (`alg:strang`)**: if bounded operators
`L : Fin K → (X →L[ℝ] X)` commute pairwise, then `exp(t • ∑ i, L i)` factors as the ordered
product `(List.ofFn fun i : Fin K ↦ exp(t • L i)).prod`. -/
theorem exp_smul_sum_of_commute {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {K : ℕ} (L : Fin K → (X →L[ℝ] X))
    (hcomm : ∀ i j : Fin K, Commute (L i) (L j)) (t : ℝ) :
    NormedSpace.exp (t • ∑ i : Fin K, L i) =
      (List.ofFn fun i : Fin K ↦ NormedSpace.exp (t • L i)).prod := by
  have : NormedAlgebra ℚ (X →L[ℝ] X) := NormedAlgebra.restrictScalars ℚ ℝ (X →L[ℝ] X)
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_succ, smul_add, List.ofFn_succ, List.prod_cons,
      ← ih (fun i ↦ L i.succ) (fun i j ↦ hcomm i.succ j.succ)]
    refine NormedSpace.exp_add_of_commute ?_
    refine Commute.smul_left ?_ t
    refine Commute.smul_right ?_ t
    exact Commute.sum_right Finset.univ _ _ fun j _ ↦ hcomm 0 j.succ

open scoped Kronecker Matrix.Norms.Operator in
/-- **Matrix Kronecker-sum exponential factorization (`alg:strang`)**:
`exp(t • (A ⊗ₖ 1 + 1 ⊗ₖ B)) = exp(t • A) ⊗ₖ exp(t • B)`. -/
theorem exp_kroneckerSum_eq_kronecker {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    NormedSpace.exp (t • (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
      (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ B)) =
      NormedSpace.exp (t • A) ⊗ₖ NormedSpace.exp (t • B) := by
  have : NormedAlgebra ℚ (Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have hcomm : Commute (t • (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)))
      (t • ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ B)) := by
    refine (Commute.smul_left (Commute.smul_right ?_ t) t)
    dsimp only [Commute, SemiconjBy]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]
  have hpowL : ∀ k : ℕ, (t • (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))) ^ k =
      ((t • A) ^ k) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, ← Matrix.smul_kronecker, ← Matrix.mul_kronecker_mul, mul_one]
  have hpowR : ∀ k : ℕ, (t • ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ B)) ^ k =
      (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ ((t • B) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, ← Matrix.kronecker_smul, ← Matrix.mul_kronecker_mul, mul_one]
  let entryCLM (p q : Type) [Fintype p] [Fintype q] (r : p) (c : q) :
      Matrix p q ℝ →L[ℝ] ℝ :=
    ({ toFun := fun M ↦ M r c
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : Matrix p q ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hexpL : NormedSpace.exp (t • (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))) =
      NormedSpace.exp (t • A) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    have hA := ((entryCLM (Fin m) (Fin m) i i').hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A))).mul_right
      ((1 : Matrix (Fin n) (Fin n) ℝ) j j')
    have hL0 := (entryCLM (Fin m × Fin n) (Fin m × Fin n) ⟨i, j⟩ ⟨i', j'⟩).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ)
        (t • (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))))
    have hA' : HasSum (fun k : ℕ ↦
        (((k.factorial : ℝ)⁻¹) • ((t • (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))) ^ k))
          ⟨i, j⟩ ⟨i', j'⟩)
        (NormedSpace.exp (t • A) i i' * (1 : Matrix (Fin n) (Fin n) ℝ) j j') :=
      hA.congr_fun fun k ↦ by
        symm
        change (((k.factorial : ℝ)⁻¹) • ((t • A) ^ k)) i i' *
            (1 : Matrix (Fin n) (Fin n) ℝ) j j' = _
        rw [hpowL, Matrix.smul_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
          smul_eq_mul, smul_eq_mul, mul_assoc]
    exact hL0.unique hA'
  have hexpR : NormedSpace.exp (t • ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ B)) =
      (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ NormedSpace.exp (t • B) := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    have hB := ((entryCLM (Fin n) (Fin n) j j').hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • B))).mul_left
      ((1 : Matrix (Fin m) (Fin m) ℝ) i i')
    have hR0 := (entryCLM (Fin m × Fin n) (Fin m × Fin n) ⟨i, j⟩ ⟨i', j'⟩).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ)
        (t • ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ B)))
    have hB' : HasSum (fun k : ℕ ↦
        (((k.factorial : ℝ)⁻¹) • ((t • ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ B)) ^ k))
          ⟨i, j⟩ ⟨i', j'⟩)
        ((1 : Matrix (Fin m) (Fin m) ℝ) i i' * NormedSpace.exp (t • B) j j') :=
      hB.congr_fun fun k ↦ by
        symm
        change (1 : Matrix (Fin m) (Fin m) ℝ) i i' *
            (((k.factorial : ℝ)⁻¹) • ((t • B) ^ k)) j j' = _
        rw [hpowR, Matrix.smul_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
          smul_eq_mul, smul_eq_mul]
        ring
    exact hR0.unique hB'
  have hexp_add : NormedSpace.exp (t • (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) +
      t • ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ B)) =
      NormedSpace.exp (t • (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))) *
        NormedSpace.exp (t • ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ B)) :=
    NormedSpace.exp_add_of_commute hcomm
  rw [smul_add, hexp_add, hexpL, hexpR, ← Matrix.mul_kronecker_mul, mul_one, one_mul]

open scoped Matrix.Norms.Operator in
/-- **Dissipative Sheng–Suzuki order-3 barrier (`sec:splitting`)**: no operator splitting with
nonnegative sub-step weights can achieve order-3 accuracy across all matrix generators. -/
theorem dissipative_splitting_order_three_obstruction {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    ¬ ∃ C : ℝ, ∃ δ > 0, ∀ A B : Matrix (Fin 4) (Fin 4) ℝ, ∀ t ∈ Set.Icc 0 δ,
      ‖NumericalAnalysis.expSplitProduct A B a b t -
        NormedSpace.exp (t • (A + B))‖ ≤ C * t ^ 4 :=
  NumericalAnalysis.not_orderThree_of_nonneg_splittingWeights ha hb

/-- **Yoshida–Forest backward-substep amplification on dissipative M/M/∞ death (`sec:splitting`)**:
for any death rate `μ > 0` and step `dt > 0`, the negative Yoshida–Forest weight `w₂ < 0` gives
survival factor `exp(-μ * w₂ * dt) > 1` (violating `[0, 1]` binomial thinning). -/
theorem yoshidaForest_mmInf_amplification {mu dt : ℝ} (hmu : 0 < mu) (hdt : 0 < dt) :
    1 < Real.exp (-mu * NumericalAnalysis.yoshidaForestW2 * dt) :=
  NumericalAnalysis.one_lt_exp_neg_mul_yoshidaForestW2 hmu hdt

end StrangAndKronecker

/-! ### 3. Projected Finite-Window Strang Error Accounting (`app:strang_proof`) -/

section ProjectedWindowError

private lemma unprojected_telescoping_bound {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (lift : W →L[ℝ] X) (S : X →L[ℝ] X)
    (S_hat : W →L[ℝ] W) {δ_step : ℝ} (w₀ : W) (K : ℕ)
    (hstep : ∀ j < K, ‖S (lift (((S_hat ^ j) w₀))) - lift (S_hat (((S_hat ^ j) w₀)))‖ ≤ δ_step) :
    ‖(S ^ K) (lift w₀) - lift ((S_hat ^ K) w₀)‖ ≤
      (∑ j ∈ Finset.range K, ‖S‖ ^ j) * δ_step := by
  suffices hrec : ∀ k ≤ K,
      ‖(S ^ k) (lift w₀) - lift ((S_hat ^ k) w₀)‖ ≤
        (∑ j ∈ Finset.range k, ‖S‖ ^ j) * δ_step from hrec K le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hpowS : (S ^ (k + 1)) (lift w₀) = S ((S ^ k) (lift w₀)) := by rw [pow_succ']; rfl
    have hpowH : (S_hat ^ (k + 1)) w₀ = S_hat ((S_hat ^ k) w₀) := by rw [pow_succ']; rfl
    rw [hpowS, hpowH, Finset.sum_range_succ, add_mul]
    calc ‖S ((S ^ k) (lift w₀)) - lift (S_hat ((S_hat ^ k) w₀))‖
        ≤ ‖S ((S ^ k) (lift w₀)) - S (lift ((S_hat ^ k) w₀))‖ +
            ‖S (lift ((S_hat ^ k) w₀)) - lift (S_hat ((S_hat ^ k) w₀))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖S‖ * ‖(S ^ k) (lift w₀) - lift ((S_hat ^ k) w₀)‖ + δ_step := by
          refine add_le_add ?_ (hstep k (Nat.lt_of_succ_le hk))
          simpa only [map_sub] using S.le_opNorm ((S ^ k) (lift w₀) - lift ((S_hat ^ k) w₀))
      _ ≤ ‖S‖ * ((∑ j ∈ Finset.range k, ‖S‖ ^ j) * δ_step) + δ_step := by
          gcongr; exact ih (Nat.le_of_succ_le hk)
      _ = (∑ j ∈ Finset.range k, ‖S‖ ^ j) * δ_step + ‖S‖ ^ k * δ_step := by
          have hsum_shift : ‖S‖ * (∑ j ∈ Finset.range k, ‖S‖ ^ j) + 1 =
              (∑ j ∈ Finset.range k, ‖S‖ ^ j) + ‖S‖ ^ k := by
            clear ih hk hpowS hpowH
            induction k with
            | zero => simp
            | succ m ihm =>
              calc ‖S‖ * (∑ j ∈ Finset.range (m + 1), ‖S‖ ^ j) + 1
                  = (‖S‖ * (∑ j ∈ Finset.range m, ‖S‖ ^ j) + 1) + ‖S‖ * ‖S‖ ^ m := by
                    rw [Finset.sum_range_succ]; ring
                _ = ((∑ j ∈ Finset.range m, ‖S‖ ^ j) + ‖S‖ ^ m) + ‖S‖ * ‖S‖ ^ m := by rw [ihm]
                _ = (∑ j ∈ Finset.range (m + 1), ‖S‖ ^ j) + ‖S‖ ^ (m + 1) := by
                    rw [Finset.sum_range_succ, pow_succ']
          calc ‖S‖ * ((∑ j ∈ Finset.range k, ‖S‖ ^ j) * δ_step) + δ_step
              = (‖S‖ * (∑ j ∈ Finset.range k, ‖S‖ ^ j) + 1) * δ_step := by ring
            _ = ((∑ j ∈ Finset.range k, ‖S‖ ^ j) + ‖S‖ ^ k) * δ_step := by rw [hsum_shift]
            _ = (∑ j ∈ Finset.range k, ‖S‖ ^ j) * δ_step + ‖S‖ ^ k * δ_step := by ring

/-- **Projected finite-window Strang error accounting (`app:strang_proof`)**: on a real Banach space
`X` with bounded generators `L_A, L_B : X →L[ℝ] X` satisfying semigroup growth bounds, bounded
window projection `proj : X →L[ℝ] W`, zero-extension inclusion `lift : W →L[ℝ] X`
(`proj (lift w) = w`), in-window initial support `lift (proj u₀) = u₀`, and finite-window half-step
/ middle-step propagators `A_hat, B_hat : W →L[ℝ] W` forming `S_hat = A_hat * B_hat * A_hat` where
`A_hat` is exact on in-window inputs (`proj (e^{(h/2) L_A} (lift w)) = A_hat w`, Proposition
`prop:in_window`), telescoping in `X` along `y_j = (S_hat ^ j) (proj u₀)` bounds the projected
global error at `(K : ℝ) * h ≤ T` by (1) unprojected Strang splitting `‖proj‖ * C_split * (K*h)*h²`,
(2) middle-flow truncation `‖exp((h/2) • L_A)‖ * δ_B`, and (3) affine half-step out-of-window
transport `(‖exp((h/2) • L_A) * exp(h • L_B)‖ + 1) * δ_pre` (`δ_pre = 0` for pure-death halves). -/
theorem projected_strang_error_bound {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L_A L_B : X →L[ℝ] X) (proj : X →L[ℝ] W) (lift : W →L[ℝ] X) (A_hat B_hat : W →L[ℝ] W)
    {ω_A ω_B ω_AB h T δ_B δ_pre : ℝ}
    (hSA : (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded L_A).HasGrowthBound ω_A 1)
    (hSB : (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded L_B).HasGrowthBound ω_B 1)
    (hSAB : (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (L_A + L_B)).HasGrowthBound
      ω_AB 1)
    (hproj_lift : ∀ w : W, proj (lift w) = w)
    (hh : 0 ≤ h) {K : ℕ} (hKT : (K : ℝ) * h ≤ T) (u₀ : X) (hu₀ : lift (proj u₀) = u₀)
    (hA_in_window : ∀ w : W, proj (NormedSpace.exp ((h / 2) • L_A) (lift w)) = A_hat w)
    (hB_trunc : ∀ j < K,
      let y := ((A_hat * B_hat * A_hat) ^ j) (proj u₀)
      ‖NormedSpace.exp (h • L_B) (lift (A_hat y)) - lift (B_hat (A_hat y))‖ ≤ δ_B)
    (hA_pre : ∀ j < K,
      let y := ((A_hat * B_hat * A_hat) ^ j) (proj u₀)
      ‖NormedSpace.exp ((h / 2) • L_A) (lift y) -
          lift (proj (NormedSpace.exp ((h / 2) • L_A) (lift y)))‖ ≤ δ_pre ∧
        ‖NormedSpace.exp ((h / 2) • L_A) (lift (B_hat (A_hat y))) -
          lift (proj (NormedSpace.exp ((h / 2) • L_A) (lift (B_hat (A_hat y)))))‖ ≤ δ_pre) :
    let S := (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded L_A).strangStep
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded L_B) h
    ‖proj ((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (L_A + L_B)).realOperator
        ((K : ℝ) * h) u₀) -
      ((A_hat * B_hat * A_hat) ^ K) (proj u₀)‖ ≤
      ‖proj‖ * ((‖TauCeti.Semigroups.clmCommutator L_A
            (TauCeti.Semigroups.clmCommutator L_A L_B)‖ / 24 +
          ‖TauCeti.Semigroups.clmCommutator L_B
            (TauCeti.Semigroups.clmCommutator L_A L_B)‖ / 12) *
        ((K : ℝ) * h) * h ^ 2 * Real.exp (2 * max (max ω_A ω_B) (max ω_AB 0) * T) * ‖u₀‖) +
      ‖proj‖ * ((∑ j ∈ Finset.range K, ‖S‖ ^ j) *
        (‖NormedSpace.exp ((h / 2) • L_A)‖ * δ_B +
          (‖NormedSpace.exp ((h / 2) • L_A) * NormedSpace.exp (h • L_B)‖ + 1) * δ_pre)) := by
  intro S
  let S_hat := A_hat * B_hat * A_hat
  let exactT := (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (L_A + L_B)).realOperator
    ((K : ℝ) * h) u₀
  let E_A := NormedSpace.exp ((h / 2) • L_A)
  let E_B := NormedSpace.exp (h • L_B)
  have hsplit_raw := strang_macro_error_bound L_A L_B hSA hSB hSAB hh hKT u₀
  have hsplit : ‖proj exactT - proj ((S ^ K) u₀)‖ ≤
      ‖proj‖ * ((‖TauCeti.Semigroups.clmCommutator L_A
            (TauCeti.Semigroups.clmCommutator L_A L_B)‖ / 24 +
          ‖TauCeti.Semigroups.clmCommutator L_B
            (TauCeti.Semigroups.clmCommutator L_A L_B)‖ / 12) *
        ((K : ℝ) * h) * h ^ 2 * Real.exp (2 * max (max ω_A ω_B) (max ω_AB 0) * T) * ‖u₀‖) := by
    rw [norm_sub_rev, ← map_sub]
    exact (proj.le_opNorm ((S ^ K) u₀ - exactT)).trans
      (mul_le_mul_of_nonneg_left hsplit_raw (norm_nonneg proj))
  have hstep : ∀ j < K,
      ‖S (lift ((S_hat ^ j) (proj u₀))) - lift (S_hat ((S_hat ^ j) (proj u₀)))‖ ≤
        ‖E_A‖ * δ_B + (‖E_A * E_B‖ + 1) * δ_pre := by
    intro j hj
    let y := (S_hat ^ j) (proj u₀)
    have hSy : S (lift y) = (E_A * E_B) (E_A (lift y)) := by
      rw [show S = (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded L_A).strangStep
          (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded L_B) h from rfl,
        NumericalAnalysis.strangStep_ofBounded_eq_exp L_A L_B hh]
      rfl
    have hSh : lift (S_hat y) = lift (A_hat (B_hat (A_hat y))) := rfl
    have hid : (E_A * E_B) (E_A (lift y)) - lift (A_hat (B_hat (A_hat y))) =
        (E_A * E_B) (E_A (lift y) - lift (A_hat y)) +
          E_A (E_B (lift (A_hat y)) - lift (B_hat (A_hat y))) +
          (E_A (lift (B_hat (A_hat y))) - lift (A_hat (B_hat (A_hat y)))) := by
      simp only [mul_apply_eq_comp, map_sub]
      abel
    rw [hSy, hSh, hid]
    have hpre1 : ‖E_A (lift y) - lift (A_hat y)‖ ≤ δ_pre := by
      rw [← hA_in_window y]; exact (hA_pre j hj).1
    have h1 : ‖(E_A * E_B) (E_A (lift y) - lift (A_hat y))‖ ≤ ‖E_A * E_B‖ * δ_pre :=
      ((E_A * E_B).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hpre1 (norm_nonneg (E_A * E_B)))
    have h2 : ‖E_A (E_B (lift (A_hat y)) - lift (B_hat (A_hat y)))‖ ≤ ‖E_A‖ * δ_B :=
      (E_A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hB_trunc j hj) (norm_nonneg E_A))
    have h3 : ‖E_A (lift (B_hat (A_hat y))) - lift (A_hat (B_hat (A_hat y)))‖ ≤ δ_pre := by
      rw [← hA_in_window (B_hat (A_hat y))]; exact (hA_pre j hj).2
    have htri := (norm_add_le
        ((E_A * E_B) (E_A (lift y) - lift (A_hat y)) +
          E_A (E_B (lift (A_hat y)) - lift (B_hat (A_hat y))))
        (E_A (lift (B_hat (A_hat y))) - lift (A_hat (B_hat (A_hat y))))).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  have htel := unprojected_telescoping_bound lift S S_hat (proj u₀) K hstep
  rw [hu₀] at htel
  have hproj_tel : ‖proj ((S ^ K) u₀) - (S_hat ^ K) (proj u₀)‖ ≤
      ‖proj‖ * ((∑ j ∈ Finset.range K, ‖S‖ ^ j) *
        (‖E_A‖ * δ_B + (‖E_A * E_B‖ + 1) * δ_pre)) := by
    rw [← hproj_lift ((S_hat ^ K) (proj u₀)), ← map_sub]
    exact (proj.le_opNorm _).trans (mul_le_mul_of_nonneg_left htel (norm_nonneg proj))
  calc ‖proj exactT - (S_hat ^ K) (proj u₀)‖
      ≤ ‖proj exactT - proj ((S ^ K) u₀)‖ + ‖proj ((S ^ K) u₀) - (S_hat ^ K) (proj u₀)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add hsplit hproj_tel

/-- **Intended-domain hybrid pure-death + upward-birth witness (`app:strang_proof`)**: on the
two-state count space `X = Fin 2 → ℝ` (`{0, 1}`) with window `N = 0` (`W = ℝ`,
`proj x = x 0`, `lift w = fun i ↦ if i = 0 then w else 0`), pure death `1 → 0`
(`L_A = [[0, 1], [0, -1]]`, fixing `lift w` with `A_hat = id` and `δ_pre = 0`), and upward birth
`0 → 1` (`L_B = [[-1, 0], [1, 0]]`, transporting nonzero mass above `N = 0` for every `h > 0`), all
hypotheses of `projected_strang_error_bound` are jointly satisfied at `u₀ = ![1, 0]` with
`δ_pre = 0` for every `K : ℕ` and `h > 0`. -/
theorem projected_strang_pureDeath_witness {h : ℝ} (hh : 0 < h) (K : ℕ) :
    let L_A : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Matrix.of ![![0, 1], ![0, (-1 : ℝ)]]))
    let L_B : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Matrix.of ![![(-1 : ℝ), 0], ![1, 0]]))
    let proj : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let lift : ℝ →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi fun i ↦
      if i = 0 then ContinuousLinearMap.id ℝ ℝ else 0
    let A_hat : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let B_hat : ℝ →L[ℝ] ℝ := Real.exp (-h) • ContinuousLinearMap.id ℝ ℝ
    let u₀ : Fin 2 → ℝ := ![1, 0]
    let S := (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded L_A).strangStep
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded L_B) h
    let δ_B : ℝ := ‖NormedSpace.exp (h • L_B) (lift 1) - lift (Real.exp (-h))‖
    L_B u₀ 1 = 1 ∧
      (∀ w : ℝ, NormedSpace.exp ((h / 2) • L_A) (lift w) = lift (A_hat w)) ∧
      ‖proj ((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (L_A + L_B)).realOperator
          ((K : ℝ) * h) u₀) -
        ((A_hat * B_hat * A_hat) ^ K) (proj u₀)‖ ≤
        ‖proj‖ * ((‖TauCeti.Semigroups.clmCommutator L_A
              (TauCeti.Semigroups.clmCommutator L_A L_B)‖ / 24 +
            ‖TauCeti.Semigroups.clmCommutator L_B
              (TauCeti.Semigroups.clmCommutator L_A L_B)‖ / 12) *
          ((K : ℝ) * h) * h ^ 2 *
          Real.exp (2 * max (max ‖L_A‖ ‖L_B‖) (max ‖L_A + L_B‖ 0) * ((K : ℝ) * h)) * ‖u₀‖) +
        ‖proj‖ * ((∑ j ∈ Finset.range K, ‖S‖ ^ j) *
          (‖NormedSpace.exp ((h / 2) • L_A)‖ * δ_B +
            (‖NormedSpace.exp ((h / 2) • L_A) * NormedSpace.exp (h • L_B)‖ + 1) * 0)) := by
  intro L_A L_B proj lift A_hat B_hat u₀ S δ_B
  have hlift_eq : ∀ w : ℝ, lift w = ![w, 0] := fun w ↦ by
    ext i; fin_cases i <;> simp [lift]
  have hproj_lift : ∀ w : ℝ, proj (lift w) = w := fun w ↦ by simp [proj, lift]
  have hLA_lift : ∀ w : ℝ, L_A (lift w) = 0 := fun w ↦ by
    rw [hlift_eq w]; ext i; fin_cases i <;> simp [L_A, Matrix.mulVec, dotProduct]
  have hexpA_lift : ∀ w : ℝ, NormedSpace.exp ((h / 2) • L_A) (lift w) = lift w := fun w ↦ by
    have hpow : ∀ n : ℕ, (((h / 2) • L_A) ^ n) (lift w) = if n = 0 then lift w else 0 := by
      intro n; induction n with
      | zero => simp [ContinuousLinearMap.one_def]
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih]
        rcases n with _ | n <;> simp [hLA_lift]
    have hsum := (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) (lift w)).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((h / 2) • L_A))
    have hzero : HasSum (fun n : ℕ ↦
        (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) (lift w))
          (((n.factorial : ℝ)⁻¹) • ((h / 2) • L_A) ^ n)) (lift w) := by
      refine (hasSum_ite_eq (0 : ℕ) (lift w)).congr_fun fun n ↦ ?_
      simp only [ContinuousLinearMap.apply_apply, smul_apply, hpow n]
      rcases n with _ | n <;> simp
    exact hsum.unique hzero
  have hLBu0 : L_B u₀ 1 = 1 := by simp [L_B, u₀, Matrix.mulVec, dotProduct]
  have hu₀_eq : lift (proj u₀) = u₀ := by ext i; fin_cases i <;> simp [proj, lift, u₀]
  have hy_le : ∀ j : ℕ, |((A_hat * B_hat * A_hat) ^ j) (proj u₀)| ≤ 1 := fun j ↦ by
    have hShat_eq : A_hat * B_hat * A_hat = B_hat := by ext; simp [A_hat, B_hat]
    have hpow_B : ∀ m : ℕ, (B_hat ^ m) (proj u₀) = (Real.exp (-h)) ^ m := fun m ↦ by
      induction m with
      | zero => simp [proj, u₀, ContinuousLinearMap.one_def]
      | succ m ihm => rw [pow_succ', mul_apply_eq_comp, ihm]; simp [B_hat, pow_succ']
    rw [hShat_eq, hpow_B j, abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  have hbound := projected_strang_error_bound (δ_B := δ_B) (δ_pre := 0)
    L_A L_B proj lift A_hat B_hat
    (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_hasGrowthBound L_A)
    (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_hasGrowthBound L_B)
    (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_hasGrowthBound (L_A + L_B))
    hproj_lift hh.le (le_rfl : (K : ℝ) * h ≤ (K : ℝ) * h) u₀ hu₀_eq
    (fun w ↦ by rw [hexpA_lift w, hproj_lift w]; rfl)
    (fun j _ ↦ by
      dsimp only
      let y := ((A_hat * B_hat * A_hat) ^ j) (proj u₀)
      have hlin : NormedSpace.exp (h • L_B) (lift (A_hat y)) - lift (B_hat (A_hat y)) =
          y • (NormedSpace.exp (h • L_B) (lift 1) - lift (Real.exp (-h))) := by
        have hl1 : lift (A_hat y) = y • lift 1 := by simp [A_hat, ← map_smul]
        have hl2 : lift (B_hat (A_hat y)) = y • lift (Real.exp (-h)) := by
          have hb : B_hat (A_hat y) = y * Real.exp (-h) := by simp [A_hat, B_hat, mul_comm]
          rw [hb, ← smul_eq_mul, map_smul]
        rw [hl1, hl2, map_smul, smul_sub]
      change ‖NormedSpace.exp (h • L_B) (lift (A_hat y)) - lift (B_hat (A_hat y))‖ ≤ δ_B
      rw [hlin, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hy_le j))
    (fun j _ ↦ by
      dsimp only
      exact ⟨by rw [hexpA_lift, hproj_lift, sub_self, norm_zero],
        by rw [hexpA_lift, hproj_lift, sub_self, norm_zero]⟩)
  exact ⟨hLBu0, fun w ↦ by rw [hexpA_lift]; rfl, hbound⟩

/-- **Vanishing characteristic truncation residue for `mmInfPhiExact` (`app:strang_proof`)**:
for `mmInfPolyA mu` (`A(z) = μ (1 - z)`), the exact backward characteristic coefficients
`mmInfPhiExact mu t` vanish above degree `1`, so for any window cap `N ≥ 1`, truncating
`mmInfPhiExact mu t` to `{0, ..., N}` via `extendFin N` reproduces `mmInfPhiExact mu t` identically
at every `n : ℕ`. -/
theorem mmInf_backward_degree_one_invariance (mu t : ℝ) {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    extendFin N (fun k : Fin (N + 1) ↦ mmInfPhiExact mu t k) n = mmInfPhiExact mu t n := by
  by_cases hn : n ≤ N
  · rw [extendFin_of_le _ hn]
  · rw [extendFin_of_lt _ (by omega), mmInfPhiExact_apply]
    simp [show n ≠ 0 by omega, show n ≠ 1 by omega]

private lemma cauchyPowCoeff_mmInfPhiExact_of_gt (mu t : ℝ) :
    ∀ m n : ℕ, m < n → cauchyPowCoeff (mmInfPhiExact mu t) m n = 0 := by
  intro m
  induction m with
  | zero => intro n hn; simp [cauchyPowCoeff_zero, hn.ne']
  | succ m ih =>
    intro n hn
    rw [cauchyPowCoeff_succ]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkm : m < k
    · rw [ih k hkm, zero_mul]
    · have hgt : 2 ≤ n - k := by omega
      rw [mmInfPhiExact_apply]
      simp [show n - k ≠ 0 by omega, show n - k ≠ 1 by omega]

/-- **Zero out-of-window mass transport for pure-death `M/M/∞` affine half-steps
(`app:strang_proof`)**: for pure-death `mmInfPhiExact mu t` (`ν = 0`, `μ ≠ 0`) applied to any
in-window distribution `π₀` supported on `{0, ..., N}`, the exact recovered probability
`compKernelRecover (mmInfPhiExact mu t) (mmInfKappaExact mu 0 t) π₀ N m` vanishes identically for
every `m > N` (`δ_pre = 0`). -/
theorem mmInf_pureDeath_compKernelRecover_of_gt (mu t : ℝ) (π₀ : ℕ → ℝ) {N m : ℕ} (hm : N < m) :
    compKernelRecover (mmInfPhiExact mu t) (mmInfKappaExact mu 0 t) π₀ N m = 0 := by
  rw [compKernelRecover_def]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hr_le : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hmat : compKernelMatrix (mmInfPhiExact mu t) (mmInfKappaExact mu 0 t) m r = 0 := by
    rw [compKernelMatrix_def]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rcases j with _ | j
    · simp only [Nat.sub_zero]
      rw [cauchyPowCoeff_mmInfPhiExact_of_gt mu t r m (by omega), mul_zero]
    · have hκ : mmInfKappaExact mu 0 t (j + 1) = 0 := by
        simp [mmInfKappaExact_apply, zero_pow (Nat.succ_ne_zero j)]
      rw [hκ, zero_mul]
  rw [hmat, zero_mul]

end ProjectedWindowError

end Papers.arxiv_2605_17186

end
