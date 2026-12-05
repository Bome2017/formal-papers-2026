module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Fransson, A. P. Sowa,
   "Entanglement-Inducing Quantum Markov Processes", arXiv:2609.21438 (v1),
   https://arxiv.org/abs/2609.21438. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21438.TemperedEulerLagrange

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Single-Particle Finite-Support Localization and Erratum 4b

Formalization of the single-particle Remark in Section 5.5 (lines 1266--1289) of J. Fransson and
A. P. Sowa, *Entanglement-Inducing Quantum Markov Processes* (`arXiv:2609.21438v1`), together with
**Erratum 4b** establishing the missing factor of $1/2$ on the nonlinear term in eq..

## Main declarations

- `dirichletProd_singleParticle_prime_mul`, `temperedNonlinCoord_singleParticle_prime`:
  exact single-particle simplification of the Dirichlet square and tempered nonlinear operator.
- `singleParticle_temperedEL_finite_support`, `singleParticle_minimizer_finite_support`,
  `singleParticle_paperEL_finite_support`: every single-particle solution of the tempered
  Euler--Lagrange equation (repaired or unscaled) and every single-particle minimizer has finite
  support.
- `twoPrimeState`, `erratum4bState`, `erratum_tempered_EL_factor_two`,
  `erratum_tempered_EL_global_minimizer`: explicit unit-norm two-prime stationary state and
  Theorem-2 global-minimizer counterexamples showing that eq. requires
  coupling coefficient $-t/2$ rather than $-t$.
-/

public section

namespace Papers.arxiv_2609_21438

open Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Real Topology

private lemma boseHubbardDiagCoeff_prime (U μ : ℝ) (p : Nat.Primes) :
    boseHubbardDiagCoeff U μ (p : ℕ+) = -μ := by
  have hpval : ((p : ℕ+) : ℕ) = (p : ℕ) := rfl
  rw [boseHubbardDiagCoeff_eq_sum_primes, hpval, p.prop.primeFactors, Finset.sum_singleton,
    p.prop.factorization_self]
  push_cast; ring

/-! ### Section 1: Single-Particle Nonlinear Simplification and Finite-Support Localization -/

/-- Exact single-particle Dirichlet square on products of two primes (Section 5.5, lines
1269--1274): $(\psi \odot \psi)_{lp} = \psi_p^2$ if $l = p$ and $2\psi_l\psi_p$ if $l \neq p$. -/
theorem dirichletProd_singleParticle_prime_mul (ψ : singleParticleSubspace) (l p : Nat.Primes) :
    dirichletProd ψ.1 ψ.1 ((l : ℕ+) * (p : ℕ+)) =
      if l = p then ψ.1 (p : ℕ+) * ψ.1 (p : ℕ+) else 2 * (ψ.1 (l : ℕ+) * ψ.1 (p : ℕ+)) := by
  rw [dirichletProd_eq_tsum_fiber]
  have hcases : ∀ u : MulFiber ((l : ℕ+) * (p : ℕ+)), omegaTotal u.1.1 = 1 →
      u = ⟨((l : ℕ+), (p : ℕ+)), rfl⟩ ∨ u = ⟨((p : ℕ+), (l : ℕ+)), mul_comm _ _⟩ :=
    fun ⟨⟨a, b⟩, hab⟩ ha1 ↦ by
      have hap := (omegaTotal_eq_one_iff a).mp ha1
      have hmul : (a : ℕ) * (b : ℕ) = (l : ℕ) * (p : ℕ) := congrArg PNat.val hab
      rcases hap.dvd_mul.mp ⟨b, hmul.symm⟩ with h | h
      · have ha : a = (l : ℕ+) := PNat.eq ((Nat.prime_dvd_prime_iff_eq hap l.prop).mp h)
        subst ha
        exact Or.inl (Subtype.ext
          (Prod.ext rfl (PNat.eq (Nat.eq_of_mul_eq_mul_left l.prop.pos hmul))))
      · have ha : a = (p : ℕ+) := PNat.eq ((Nat.prime_dvd_prime_iff_eq hap p.prop).mp h)
        subst ha; rw [mul_comm (l : ℕ)] at hmul
        exact Or.inr (Subtype.ext
          (Prod.ext rfl (PNat.eq (Nat.eq_of_mul_eq_mul_left p.prop.pos hmul))))
  split_ifs with hlp
  · subst hlp
    rw [tsum_eq_single (⟨((l : ℕ+), (l : ℕ+)), rfl⟩ : MulFiber ((l : ℕ+) * (l : ℕ+)))]
    intro u hu
    by_cases h1 : omegaTotal u.1.1 = 1
    · rcases hcases u h1 with rfl | rfl <;> exact absurd rfl hu
    · rw [(mem_particleSubspace_iff 1 ψ.1).mp ψ.2 u.1.1 h1, zero_mul]
  · let a : MulFiber ((l : ℕ+) * (p : ℕ+)) := ⟨((l : ℕ+), (p : ℕ+)), rfl⟩
    let b : MulFiber ((l : ℕ+) * (p : ℕ+)) := ⟨((p : ℕ+), (l : ℕ+)), mul_comm _ _⟩
    have hab : a ≠ b := fun h ↦ hlp (Subtype.ext (congrArg (fun x : MulFiber _ ↦ (x.1.1 : ℕ)) h))
    rw [tsum_eq_sum (s := ({a, b} : Finset (MulFiber ((l : ℕ+) * (p : ℕ+))))) (fun u hu ↦ by
      by_cases h1 : omegaTotal u.1.1 = 1
      · rcases hcases u h1 with heq | heq
        · exact absurd (heq ▸ Finset.mem_insert_self a {b}) hu
        · exact absurd (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) hu
      · rw [(mem_particleSubspace_iff 1 ψ.1).mp ψ.2 u.1.1 h1, zero_mul]),
      Finset.sum_pair hab]
    change ψ.1 (l : ℕ+) * ψ.1 (p : ℕ+) + ψ.1 (p : ℕ+) * ψ.1 (l : ℕ+) = _
    ring

/-- Single-particle simplification of the tempered nonlinear operator (Section 5.5, line 1278):
for $\psi \in \mathbb{H}_{\mathrm{SP}}$ and prime $p$,
$(X_\sigma^\dagger (\psi \odot \psi))_p =
(2\|\psi\|_{-\sigma}^2 - |\psi_p|^2 p^{-2\sigma})\psi_p$. -/
theorem temperedNonlinCoord_singleParticle_prime {σ : ℝ} (hσ : 0 ≤ σ)
    (ψ : singleParticleSubspace) (p : Nat.Primes) :
    temperedNonlinCoord σ ψ.1 (p : ℕ+) =
      (((2 * ‖fockToWeightedNeg hσ ψ.1‖ ^ 2 -
          ‖ψ.1 (p : ℕ+)‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-2 * σ)) : ℝ) : ℂ) * ψ.1 (p : ℕ+) := by
  classical
  rw [temperedNonlinCoord_def]
  let f1 : ℕ+ → ℂ := fun l ↦
    (((2 * (‖ψ.1 l‖ ^ 2 * (l : ℝ) ^ (-2 * σ)) : ℝ) : ℂ)) * ψ.1 (p : ℕ+)
  let f2 : ℕ+ → ℂ := fun l ↦
    if l = (p : ℕ+) then
      (((‖ψ.1 (p : ℕ+)‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-2 * σ) : ℝ) : ℂ)) * ψ.1 (p : ℕ+)
    else 0
  have hpt : ∀ l : ℕ+,
      star (ψ.1 l) * dirichletProd ψ.1 ψ.1 (l * (p : ℕ+)) * (((l : ℝ) ^ (-2 * σ) : ℝ) : ℂ) =
        f1 l - f2 l := fun l ↦ by
    dsimp only [f1, f2]
    by_cases hl : omegaTotal l = 1
    · let lp' : Nat.Primes := ⟨(l : ℕ), (omegaTotal_eq_one_iff l).mp hl⟩
      have hl_eq : (lp' : ℕ+) = l := PNat.eq rfl
      have hdp := dirichletProd_singleParticle_prime_mul ψ lp' p
      rw [hl_eq] at hdp
      rw [hdp]
      by_cases hlp : lp' = p
      · have hlp' : l = (p : ℕ+) := by rw [← hl_eq, hlp]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlp h,
          ite_eq_left_iff.mpr fun h ↦ absurd hlp' h, hlp']
        have hmul : star (ψ.1 (p : ℕ+)) * ψ.1 (p : ℕ+) = ((‖ψ.1 (p : ℕ+)‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        have hpval : (((p : ℕ+) : ℝ)) = ((p : ℕ) : ℝ) := rfl
        rw [hpval]
        calc star (ψ.1 (p : ℕ+)) * (ψ.1 (p : ℕ+) * ψ.1 (p : ℕ+)) *
                ((((p : ℕ) : ℝ) ^ (-2 * σ) : ℝ) : ℂ)
            = (star (ψ.1 (p : ℕ+)) * ψ.1 (p : ℕ+)) *
                ((((p : ℕ) : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * ψ.1 (p : ℕ+) := by ring
          _ = ((‖ψ.1 (p : ℕ+)‖ ^ 2 : ℝ) : ℂ) *
                ((((p : ℕ) : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * ψ.1 (p : ℕ+) := by rw [hmul]
          _ = _ := by push_cast; ring
      · have hlp' : l ≠ (p : ℕ+) := fun h ↦ hlp (Subtype.ext (congrArg PNat.val (hl_eq.trans h)))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlp,
          ite_eq_right_iff.mpr fun h ↦ absurd h hlp', sub_zero]
        have hmul : star (ψ.1 l) * ψ.1 l = ((‖ψ.1 l‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        calc star (ψ.1 l) * (2 * (ψ.1 l * ψ.1 (p : ℕ+))) * (((l : ℝ) ^ (-2 * σ) : ℝ) : ℂ)
            = 2 * ((star (ψ.1 l) * ψ.1 l) * (((l : ℝ) ^ (-2 * σ) : ℝ) : ℂ)) *
                ψ.1 (p : ℕ+) := by ring
          _ = 2 * (((‖ψ.1 l‖ ^ 2 : ℝ) : ℂ) * (((l : ℝ) ^ (-2 * σ) : ℝ) : ℂ)) *
                ψ.1 (p : ℕ+) := by rw [hmul]
          _ = _ := by push_cast; ring
    · have hne : l ≠ (p : ℕ+) := fun h ↦ hl (h ▸ omegaTotal_prime p)
      rw [(mem_particleSubspace_iff 1 ψ.1).mp ψ.2 l hl,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      simp
  have hsum_real : Summable fun l : ℕ+ ↦ ‖ψ.1 l‖ ^ 2 * (l : ℝ) ^ (-2 * σ) :=
    (weightedSpace_summable_norm_sq (-σ) (fockToWeightedNeg hσ ψ.1)).congr fun l ↦ by
      rw [fockToWeightedNeg_apply, show 2 * -σ = -2 * σ by ring]
  have hf1_sum : Summable f1 := by
    have h1 : Summable fun l : ℕ+ ↦ ((2 * (‖ψ.1 l‖ ^ 2 * (l : ℝ) ^ (-2 * σ)) : ℝ) : ℂ) :=
      ((hsum_real.mul_left 2).hasSum.mapL Complex.ofRealCLM).summable
    exact h1.mul_right (ψ.1 (p : ℕ+))
  have hf2_sum : Summable f2 :=
    summable_of_ne_finset_zero (s := {(p : ℕ+)}) fun l hl ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mpr h) hl
  have hf1_tsum : ∑' l : ℕ+, f1 l =
      (((2 * ‖fockToWeightedNeg hσ ψ.1‖ ^ 2 : ℝ) : ℂ)) * ψ.1 (p : ℕ+) := by
    have hts : (∑' l : ℕ+, ((2 * (‖ψ.1 l‖ ^ 2 * (l : ℝ) ^ (-2 * σ)) : ℝ) : ℂ)) =
        (((∑' l : ℕ+, 2 * (‖ψ.1 l‖ ^ 2 * (l : ℝ) ^ (-2 * σ))) : ℝ) : ℂ) :=
      ((hsum_real.mul_left 2).hasSum.mapL Complex.ofRealCLM).tsum_eq
    dsimp only [f1]
    rw [tsum_mul_right, hts, tsum_mul_left, ← norm_fockToWeightedNeg_sq hσ ψ.1]
  have hf2_tsum : ∑' l : ℕ+, f2 l =
      (((‖ψ.1 (p : ℕ+)‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-2 * σ) : ℝ) : ℂ)) * ψ.1 (p : ℕ+) := by
    dsimp only [f2]
    rw [tsum_eq_single (p : ℕ+) (fun l hl ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hl),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rw [tsum_congr hpt, hf1_sum.tsum_sub hf2_sum, hf1_tsum, hf2_tsum, ← sub_mul, Complex.ofReal_sub]

private lemma singleParticle_generalEL_finite_support {U μ c σ lam : ℝ} (hμ : 0 ≤ μ) (hc : 0 < c)
    (hσ : 0 < σ) (ψ : singleParticleSubspace)
    (hEL : ∀ n : ℕ+,
      (boseHubbardDiagCoeff U μ n : ℂ) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * ψ.1 n -
        (c : ℂ) * (((n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) * temperedNonlinCoord σ ψ.1 n =
      (lam : ℂ) * ψ.1 n) :
    {n : ℕ+ | ψ.1 n ≠ 0}.Finite := by
  have hreal : ∀ n : ℕ+, ψ.1 n ≠ 0 →
      -μ * (n : ℝ) ^ (-2 * σ) -
        c * (n : ℝ) ^ (-2 * σ) *
          (2 * ‖fockToWeightedNeg hσ.le ψ.1‖ ^ 2 - ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) = lam := by
    intro n hn
    have hω : omegaTotal n = 1 := by
      by_contra hne; exact hn ((mem_particleSubspace_iff 1 ψ.1).mp ψ.2 n hne)
    let p : Nat.Primes := ⟨(n : ℕ), (omegaTotal_eq_one_iff n).mp hω⟩
    have hp_eq : (p : ℕ+) = n := PNat.eq rfl
    have hEq := hEL n
    have hbh : boseHubbardDiagCoeff U μ n = -μ := by
      rw [← hp_eq]; exact boseHubbardDiagCoeff_prime U μ p
    have hnc : temperedNonlinCoord σ ψ.1 n =
        (((2 * ‖fockToWeightedNeg hσ.le ψ.1‖ ^ 2 -
            ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) : ℝ) : ℂ) * ψ.1 n := by
      have h := temperedNonlinCoord_singleParticle_prime hσ.le ψ p
      rw [hp_eq] at h; exact h
    rw [hbh, hnc] at hEq
    have hfac : (((-μ * (n : ℝ) ^ (-2 * σ) -
        c * (n : ℝ) ^ (-2 * σ) *
          (2 * ‖fockToWeightedNeg hσ.le ψ.1‖ ^ 2 - ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ))) : ℝ) : ℂ) *
        ψ.1 n = (lam : ℂ) * ψ.1 n := by
      push_cast at hEq ⊢; linear_combination hEq
    exact Complex.ofReal_injective (mul_right_cancel₀ hn hfac)
  by_contra hinf
  have hex_gt : ∀ M : ℕ, ∃ n : ℕ+, ψ.1 n ≠ 0 ∧ M < (n : ℕ) := fun M ↦ by
    by_contra h; push Not at h
    have hsub : {n : ℕ+ | ψ.1 n ≠ 0} ⊆ (pnatIcc M : Set ℕ+) :=
      fun n hn ↦ Finset.mem_coe.mpr (mem_pnatIcc.mpr (h n hn))
    exact hinf ((pnatIcc M).finite_toSet.subset hsub)
  have hlam0 : lam = 0 := by
    suffices hle : |lam| ≤ 0 by exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let K : ℝ := μ + c * (2 * ‖fockToWeightedNeg hσ.le ψ.1‖ ^ 2 + ‖ψ.1‖ ^ 2)
    have hK0 : 0 ≤ K := by positivity
    have hlim : Tendsto (fun m : ℕ ↦ K * ((m : ℝ) + 1) ^ (-2 * σ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-2 * σ)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (show 0 < 2 * σ by linarith)).comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
          fun m ↦ by dsimp only [Function.comp_apply]; congr 1; ring
      simpa [mul_zero] using h0.const_mul K
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim ε hε
    have hM' : K * ((M : ℝ) + 1) ^ (-2 * σ) < ε := by
      have := hM M le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    obtain ⟨n, hn, hgt⟩ := hex_gt M
    have hge : (M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
    have hpow_le : (n : ℝ) ^ (-2 * σ) ≤ ((M : ℝ) + 1) ^ (-2 * σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)
    have hpow1 : (n : ℝ) ^ (-2 * σ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast n.pos) (by linarith)
    have hψn_sq : ‖ψ.1 n‖ ^ 2 ≤ ‖ψ.1‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm (by norm_num) ψ.1 n) 2
    have hinner : |2 * ‖fockToWeightedNeg hσ.le ψ.1‖ ^ 2 - ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)| ≤
        2 * ‖fockToWeightedNeg hσ.le ψ.1‖ ^ 2 + ‖ψ.1‖ ^ 2 := by
      have hprod_le : ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) ≤ ‖ψ.1‖ ^ 2 := by
        calc ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) ≤ ‖ψ.1‖ ^ 2 * 1 :=
              mul_le_mul hψn_sq hpow1 (by positivity) (sq_nonneg _)
          _ = ‖ψ.1‖ ^ 2 := mul_one _
      rw [abs_le]; constructor <;> linarith [sq_nonneg ‖fockToWeightedNeg hσ.le ψ.1‖,
        mul_nonneg (sq_nonneg ‖ψ.1 n‖) (Real.rpow_nonneg (Nat.cast_nonneg (n : ℕ)) (-2 * σ))]
    have habs_lam : |lam| ≤ K * (n : ℝ) ^ (-2 * σ) := by
      rw [← hreal n hn, show -μ * (n : ℝ) ^ (-2 * σ) -
          c * (n : ℝ) ^ (-2 * σ) *
            (2 * ‖fockToWeightedNeg hσ.le ψ.1‖ ^ 2 - ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)) =
          (-μ - c * (2 * ‖fockToWeightedNeg hσ.le ψ.1‖ ^ 2 -
            ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ))) * (n : ℝ) ^ (-2 * σ) by ring,
        abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (n : ℕ)) _)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have htri := abs_sub (-μ) (c * (2 * ‖fockToWeightedNeg hσ.le ψ.1‖ ^ 2 -
        ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)))
      rw [abs_neg, abs_of_nonneg hμ, abs_mul, abs_of_pos hc] at htri
      have hKdef : K = μ + c * (2 * ‖fockToWeightedNeg hσ.le ψ.1‖ ^ 2 + ‖ψ.1‖ ^ 2) := rfl
      nlinarith
    exact (habs_lam.trans (mul_le_mul_of_nonneg_left hpow_le hK0)).trans hM'.le
  obtain ⟨n₀, hn₀, _⟩ := hex_gt 0
  have hnorm_pos : 0 < ‖fockToWeightedNeg hσ.le ψ.1‖ ^ 2 := by
    have hsum : Summable fun m : ℕ+ ↦ ‖ψ.1 m‖ ^ 2 * (m : ℝ) ^ (-2 * σ) :=
      (weightedSpace_summable_norm_sq (-σ) (fockToWeightedNeg hσ.le ψ.1)).congr fun m ↦ by
        rw [fockToWeightedNeg_apply, show 2 * -σ = -2 * σ by ring]
    rw [norm_fockToWeightedNeg_sq]
    refine lt_of_lt_of_le ?_ (hsum.le_tsum n₀ fun _ _ ↦ by positivity)
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hn₀))
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr n₀.pos) _)
  let B : ℝ := μ + 2 * c * ‖fockToWeightedNeg hσ.le ψ.1‖ ^ 2
  have hB_pos : 0 < B := by positivity
  have htend : Tendsto (fun m : ℕ ↦ B * ((m : ℝ) + 1) ^ (2 * σ)) atTop atTop :=
    ((tendsto_rpow_atTop (show 0 < 2 * σ by linarith)).comp
      (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (1 : ℝ))))).const_mul_atTop hB_pos
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp htend (c * ‖ψ.1‖ ^ 2 + 1)
  have hM' : c * ‖ψ.1‖ ^ 2 + 1 ≤ B * ((M : ℝ) + 1) ^ (2 * σ) := hM M le_rfl
  obtain ⟨n, hn, hgt⟩ := hex_gt M
  have hge : (M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
  have hpow_ge : ((M : ℝ) + 1) ^ (2 * σ) ≤ (n : ℝ) ^ (2 * σ) :=
    Real.rpow_le_rpow (by positivity) hge (by linarith)
  have hEq := hreal n hn
  rw [hlam0] at hEq
  have hpow_pos : 0 < (n : ℝ) ^ (-2 * σ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr n.pos) _
  have hfac : (-μ - c * (2 * ‖fockToWeightedNeg hσ.le ψ.1‖ ^ 2 -
      ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ))) * (n : ℝ) ^ (-2 * σ) = 0 := by linarith
  have h0 := (mul_eq_zero.mp hfac).resolve_right hpow_pos.ne'
  have hcancel : (n : ℝ) ^ (-2 * σ) * (n : ℝ) ^ (2 * σ) = 1 := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr n.pos), show -2 * σ + 2 * σ = 0 by ring, Real.rpow_zero]
  have hBn : B * (n : ℝ) ^ (2 * σ) = c * ‖ψ.1 n‖ ^ 2 := by
    have h1 : c * ‖ψ.1 n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) = B := by dsimp only [B]; linarith
    calc B * (n : ℝ) ^ (2 * σ)
        = c * ‖ψ.1 n‖ ^ 2 * ((n : ℝ) ^ (-2 * σ) * (n : ℝ) ^ (2 * σ)) := by rw [← h1]; ring
      _ = c * ‖ψ.1 n‖ ^ 2 := by rw [hcancel, mul_one]
  have hψn_sq : ‖ψ.1 n‖ ^ 2 ≤ ‖ψ.1‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm (by norm_num) ψ.1 n) 2
  nlinarith

/-- **Single-particle finite-support localization theorem (Section 5.5 Remark, lines 1266--1289)**:
every single-particle solution of `SatisfiesTemperedEL U μ t σ lam` (with $\mu \ge 0$, $t > 0$,
$\sigma > 0$) has finite support. -/
theorem singleParticle_temperedEL_finite_support {U μ t σ lam : ℝ} (hμ : 0 ≤ μ) (ht : 0 < t)
    (hσ : 0 < σ) (ψ : singleParticleSubspace) (hEL : SatisfiesTemperedEL U μ t σ lam ψ.1) :
    {n : ℕ+ | ψ.1 n ≠ 0}.Finite :=
  singleParticle_generalEL_finite_support hμ (by linarith) hσ ψ
    ((satisfiesTemperedEL_iff U μ t σ lam ψ.1).mp hEL)

/-- **Corollary**: every unit-norm minimizer of the single-particle tempered energy functional
$\mathcal{E}_\sigma$ (in particular every minimizer from Theorem 2) has finite support. -/
theorem singleParticle_minimizer_finite_support {U μ t σ : ℝ} (hμ : 0 ≤ μ) (ht : 0 < t)
    (hσ : 0 < σ) (ψ : singleParticleSubspace) (hnorm : ‖ψ.1‖ = 1)
    (hmin : ∀ φ : singleParticleSubspace, ‖φ.1‖ = 1 →
      temperedEnergy U μ t σ hσ.le 1 ψ ≤ temperedEnergy U μ t σ hσ.le 1 φ) :
    {n : ℕ+ | ψ.1 n ≠ 0}.Finite :=
  singleParticle_temperedEL_finite_support hμ ht hσ ψ
    (satisfiesTemperedEL_of_isMinimizer hσ.le ψ hnorm hmin)

/-- The same single-particle finite-support localization theorem holds for the paper's unscaled
$-t$ equation. -/
theorem singleParticle_paperEL_finite_support {U μ t σ lam : ℝ} (hμ : 0 ≤ μ) (ht : 0 < t)
    (hσ : 0 < σ) (ψ : singleParticleSubspace) (hEL : SatisfiesPaperTemperedEL U μ t σ lam ψ.1) :
    {n : ℕ+ | ψ.1 n ≠ 0}.Finite :=
  singleParticle_generalEL_finite_support hμ ht hσ ψ
    ((satisfiesPaperTemperedEL_iff U μ t σ lam ψ.1).mp hEL)

/-! ### Section 2: Erratum 4b — Factor-of-Two Discrepancy in eq. -/

private def pnat2 : ℕ+ := ⟨2, by omega⟩
private def pnat3 : ℕ+ := ⟨3, by omega⟩
private def prime2 : Nat.Primes := ⟨2, Nat.prime_two⟩
private def prime3 : Nat.Primes := ⟨3, Nat.prime_three⟩

private lemma ket_pnat2_mem : ket pnat2 ∈ singleParticleSubspace :=
  (ket_mem_particleSubspace_iff pnat2 1).mpr (omegaTotal_prime prime2)

private lemma ket_pnat3_mem : ket pnat3 ∈ singleParticleSubspace :=
  (ket_mem_particleSubspace_iff pnat3 1).mpr (omegaTotal_prime prime3)

/-- Two-prime superposition $a|2\rangle + b|3\rangle \in \mathbb{H}_{\mathrm{SP}}$. -/
noncomputable def twoPrimeState (a b : ℂ) : singleParticleSubspace :=
  ⟨a • ket pnat2 + b • ket pnat3,
    singleParticleSubspace.add_mem
      (singleParticleSubspace.smul_mem a ket_pnat2_mem)
      (singleParticleSubspace.smul_mem b ket_pnat3_mem)⟩

/-- Explicit two-prime state $\psi = \frac{2}{\sqrt{5}}|2\rangle + \frac{1}{\sqrt{5}}|3\rangle
\in \mathbb{H}_{\mathrm{SP}}$ for Erratum 4b ($N = 1$, $\sigma = 1/2$, $U = \mu = 1$, $t = 15$). -/
noncomputable def erratum4bState : singleParticleSubspace :=
  twoPrimeState ((2 / Real.sqrt 5 : ℝ) : ℂ) ((1 / Real.sqrt 5 : ℝ) : ℂ)

private lemma twoSite_apply (a b : ℂ) (m : ℕ+) :
    (a • ket pnat2 + b • ket pnat3 : FockSpace) m =
      (if m = pnat2 then a else 0) + (if m = pnat3 then b else 0) := by
  rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, ket_apply, ket_apply]
  split_ifs <;> ring

private lemma pnat2_ne_pnat3 : pnat2 ≠ pnat3 := by decide

private lemma twoSite_norm_sq (a b : ℂ) :
    ‖(a • ket pnat2 + b • ket pnat3 : FockSpace)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [fock_norm_sq_eq_tsum (a • ket pnat2 + b • ket pnat3),
    tsum_eq_sum (s := ({pnat2, pnat3} : Finset ℕ+))]
  · rw [Finset.sum_pair pnat2_ne_pnat3, twoSite_apply, twoSite_apply]
    simp [pnat2_ne_pnat3, pnat2_ne_pnat3.symm]
  · intro m hm
    have h2 : m ≠ pnat2 := fun h ↦ hm (by simp [h])
    have h3 : m ≠ pnat3 := fun h ↦ hm (by simp [h])
    rw [twoSite_apply]; simp [h2, h3]

private lemma rpow_neg_one_val (n : ℕ+) : ((n : ℝ) ^ (-2 * (1 / 2 : ℝ))) = (n : ℝ)⁻¹ := by
  rw [show -2 * (1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]

private lemma twoSite_weightedNeg_norm_sq (a b : ℂ) :
    ‖fockToWeightedNeg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (a • ket pnat2 + b • ket pnat3 : FockSpace)‖ ^ 2 =
      ‖a‖ ^ 2 / 2 + ‖b‖ ^ 2 / 3 := by
  rw [norm_fockToWeightedNeg_sq, tsum_eq_sum (s := ({pnat2, pnat3} : Finset ℕ+))]
  · rw [Finset.sum_pair pnat2_ne_pnat3, twoSite_apply, twoSite_apply,
      rpow_neg_one_val, rpow_neg_one_val]
    simp only [↓reduceIte, pnat2_ne_pnat3, pnat2_ne_pnat3.symm, add_zero, zero_add]
    change ‖a‖ ^ 2 * (2 : ℝ)⁻¹ + ‖b‖ ^ 2 * (3 : ℝ)⁻¹ = _
    ring
  · intro m hm
    have h2 : m ≠ pnat2 := fun h ↦ hm (by simp [h])
    have h3 : m ≠ pnat3 := fun h ↦ hm (by simp [h])
    rw [twoSite_apply]; simp [h2, h3]

private lemma twoSite_temperedEnergy (a b : ℂ) (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    temperedEnergy 1 1 15 (1 / 2) (by norm_num) 1 (twoPrimeState a b) =
      -89 / 60 + (55 / 48) * (‖a‖ ^ 2 - 4 / 5) ^ 2 := by
  let φ := twoPrimeState a b
  have hH0 : temperedBoseHubbard 1 1 (1 / 2) (by norm_num) 1 φ = -(‖a‖ ^ 2 / 2 + ‖b‖ ^ 2 / 3) := by
    rw [temperedBoseHubbard_eq_tsum, tsum_eq_sum (s := ({pnat2, pnat3} : Finset ℕ+))]
    · rw [Finset.sum_pair pnat2_ne_pnat3,
        show boseHubbardDiagCoeff 1 1 pnat2 = -1 from boseHubbardDiagCoeff_prime 1 1 prime2,
        show boseHubbardDiagCoeff 1 1 pnat3 = -1 from boseHubbardDiagCoeff_prime 1 1 prime3,
        rpow_neg_one_val, rpow_neg_one_val]
      change (-1) * ‖(a • ket pnat2 + b • ket pnat3 : FockSpace) pnat2‖ ^ 2 * (2 : ℝ)⁻¹ +
        (-1) * ‖(a • ket pnat2 + b • ket pnat3 : FockSpace) pnat3‖ ^ 2 * (3 : ℝ)⁻¹ = _
      rw [twoSite_apply, twoSite_apply]
      simp only [↓reduceIte, pnat2_ne_pnat3, pnat2_ne_pnat3.symm, add_zero, zero_add]
      ring
    · intro m hm
      have h2 : m ≠ pnat2 := fun h ↦ hm (by simp [h])
      have h3 : m ≠ pnat3 := fun h ↦ hm (by simp [h])
      change boseHubbardDiagCoeff 1 1 m *
        ‖(a • ket pnat2 + b • ket pnat3 : FockSpace) m‖ ^ 2 * (m : ℝ) ^ (-2 * (1 / 2 : ℝ)) = 0
      rw [twoSite_apply]; simp [h2, h3]
  have hQ : ‖temperedSymMul (by norm_num : (0 : ℝ) ≤ 1 / 2) φ.2 φ.2‖ ^ 2 =
      ‖a‖ ^ 4 / 4 + 2 * ‖a‖ ^ 2 * ‖b‖ ^ 2 / 3 + ‖b‖ ^ 4 / 9 := by
    let p4 : ℕ+ := pnat2 * pnat2
    let p6 : ℕ+ := pnat2 * pnat3
    let p9 : ℕ+ := pnat3 * pnat3
    have h46 : p4 ≠ p6 := fun h ↦ absurd (congrArg PNat.val h) (by decide)
    have h49 : p4 ≠ p9 := fun h ↦ absurd (congrArg PNat.val h) (by decide)
    have h69 : p6 ≠ p9 := fun h ↦ absurd (congrArg PNat.val h) (by decide)
    have hp4 : ((p4 : ℕ) : ℝ) = 4 := by norm_num [p4, pnat2]
    have hp6 : ((p6 : ℕ) : ℝ) = 6 := by norm_num [p6, pnat2, pnat3]
    have hp9 : ((p9 : ℕ) : ℝ) = 9 := by norm_num [p9, pnat3]
    have hdp4 : dirichletProd φ.1 φ.1 p4 = a * a := by
      have h := dirichletProd_singleParticle_prime_mul φ prime2 prime2
      simp only [↓reduceIte] at h
      change dirichletProd φ.1 φ.1 ((prime2 : ℕ+) * (prime2 : ℕ+)) = _
      rw [h]; change (a • ket pnat2 + b • ket pnat3 : FockSpace) pnat2 *
        (a • ket pnat2 + b • ket pnat3 : FockSpace) pnat2 = _
      rw [twoSite_apply]; simp [pnat2_ne_pnat3]
    have hdp6 : dirichletProd φ.1 φ.1 p6 = 2 * (a * b) := by
      have h := dirichletProd_singleParticle_prime_mul φ prime2 prime3
      have h23 : prime2 ≠ prime3 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h23] at h
      change dirichletProd φ.1 φ.1 ((prime2 : ℕ+) * (prime3 : ℕ+)) = _
      rw [h]; change 2 * ((a • ket pnat2 + b • ket pnat3 : FockSpace) pnat2 *
        (a • ket pnat2 + b • ket pnat3 : FockSpace) pnat3) = _
      rw [twoSite_apply, twoSite_apply]; simp [pnat2_ne_pnat3, pnat2_ne_pnat3.symm]
    have hdp9 : dirichletProd φ.1 φ.1 p9 = b * b := by
      have h := dirichletProd_singleParticle_prime_mul φ prime3 prime3
      simp only [↓reduceIte] at h
      change dirichletProd φ.1 φ.1 ((prime3 : ℕ+) * (prime3 : ℕ+)) = _
      rw [h]; change (a • ket pnat2 + b • ket pnat3 : FockSpace) pnat3 *
        (a • ket pnat2 + b • ket pnat3 : FockSpace) pnat3 = _
      rw [twoSite_apply]; simp [pnat2_ne_pnat3.symm]
    rw [weightedSpace_norm_sq, tsum_eq_sum (s := ({p4, p6, p9} : Finset ℕ+))]
    · rw [Finset.sum_insert (by simp [h46, h49]), Finset.sum_pair h69]
      simp_rw [temperedSymMul_apply, show 2 * -(1 / 2 : ℝ) = -2 * (1 / 2 : ℝ) by ring,
        rpow_neg_one_val]
      rw [hdp4, hdp6, hdp9, hp4, hp6, hp9, norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, mul_pow, mul_pow, mul_pow, mul_pow]
      ring
    · intro m hm
      rw [temperedSymMul_apply, dirichletProd_eq_tsum_fiber]
      have h0 : (∑' u : MulFiber m, φ.1 u.1.1 * φ.1 u.1.2) = 0 :=
        (tsum_congr fun u ↦ by
          change (a • ket pnat2 + b • ket pnat3 : FockSpace) u.1.1 *
            (a • ket pnat2 + b • ket pnat3 : FockSpace) u.1.2 = 0
          by_cases hu1 : u.1.1 = pnat2 ∨ u.1.1 = pnat3
          · by_cases hu2 : u.1.2 = pnat2 ∨ u.1.2 = pnat3
            · exfalso; apply hm
              have hmul : u.1.1 * u.1.2 = m := u.2
              rcases hu1 with h1 | h1 <;> rcases hu2 with h2 | h2
              · rw [← hmul, h1, h2]; simp [p4]
              · rw [← hmul, h1, h2]; simp [p6]
              · rw [← hmul, h1, h2, mul_comm]; simp [p6]
              · rw [← hmul, h1, h2]; simp [p9]
            · push Not at hu2
              rw [twoSite_apply a b u.1.2,
                ite_eq_right_iff.mpr fun h ↦ absurd h hu2.1,
                ite_eq_right_iff.mpr fun h ↦ absurd h hu2.2, add_zero, mul_zero]
          · push Not at hu1
            rw [twoSite_apply a b u.1.1,
              ite_eq_right_iff.mpr fun h ↦ absurd h hu1.1,
              ite_eq_right_iff.mpr fun h ↦ absurd h hu1.2, add_zero, zero_mul]).trans tsum_zero
      rw [h0]; simp
  change temperedEnergy 1 1 15 (1 / 2) (by norm_num) 1 φ = _
  rw [temperedEnergy_def, hH0, hQ]
  have hb : ‖b‖ ^ 2 = 1 - ‖a‖ ^ 2 := by linarith
  have hpow4a : ‖a‖ ^ 4 = (‖a‖ ^ 2) ^ 2 := by ring
  have hpow4b : ‖b‖ ^ 4 = (‖b‖ ^ 2) ^ 2 := by ring
  rw [hpow4a, hpow4b, hb]; ring

theorem norm_erratum4bState : ‖erratum4bState.1‖ = 1 := by
  have hsq : ‖erratum4bState.1‖ ^ 2 = 1 := by
    change ‖(((2 / Real.sqrt 5 : ℝ) : ℂ) • ket pnat2 +
      ((1 / Real.sqrt 5 : ℝ) : ℂ) • ket pnat3 : FockSpace)‖ ^ 2 = 1
    rw [twoSite_norm_sq, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  nlinarith [norm_nonneg erratum4bState.1]

theorem temperedEnergy_erratum4bState :
    temperedEnergy 1 1 15 (1 / 2) (by norm_num) 1 erratum4bState = -89 / 60 := by
  have ha : ‖((2 / Real.sqrt 5 : ℝ) : ℂ)‖ ^ 2 = 4 / 5 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
  have hb : ‖((1 / Real.sqrt 5 : ℝ) : ℂ)‖ ^ 2 = 1 / 5 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
  unfold erratum4bState
  rw [twoSite_temperedEnergy _ _ (by linarith), ha]; norm_num

/-- **Erratum 4b (explicit rational counterexample to eq. `\label{tempered_EL}`)**:
for $N = 1$, $\sigma = 1/2$, $U = \mu = 1$, $t = 15$, the unit-norm state
$\psi = \frac{2}{\sqrt{5}}|2\rangle + \frac{1}{\sqrt{5}}|3\rangle \in \mathbb{H}_{\mathrm{SP}}$:
1. minimizes $\mathcal{E}_{1/2}$ over the unit sphere of
   $\mathrm{span}\{|2\rangle, |3\rangle\}$;
2. satisfies the repaired tempered Euler--Lagrange equation
   `SatisfiesTemperedEL 1 1 15 (1/2) (-5/2)` for every $n \in \mathbb{N}^+$ (with coupling $-t/2$);
3. fails the paper's stated eq. (`SatisfiesPaperTemperedEL`, coupling
   $-t$) for every $\lambda \in \mathbb{R}$ (which would force $\lambda = -9/2$ at $n = 2$ and
   $\lambda = -14/3$ at $n = 3$). -/
theorem erratum_tempered_EL_factor_two :
    ‖erratum4bState.1‖ = 1 ∧
    (∀ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 →
      temperedEnergy 1 1 15 (1 / 2) (by norm_num) 1 erratum4bState ≤
        temperedEnergy 1 1 15 (1 / 2) (by norm_num) 1 (twoPrimeState a b)) ∧
    SatisfiesTemperedEL 1 1 15 (1 / 2) (-5 / 2) erratum4bState.1 ∧
    ¬ ∃ lam : ℝ, SatisfiesPaperTemperedEL 1 1 15 (1 / 2) lam erratum4bState.1 := by
  have ha_sq : ‖((2 / Real.sqrt 5 : ℝ) : ℂ)‖ ^ 2 = 4 / 5 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
  have hb_sq : ‖((1 / Real.sqrt 5 : ℝ) : ℂ)‖ ^ 2 = 1 / 5 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
  have hwnorm :
      ‖fockToWeightedNeg (by norm_num : (0 : ℝ) ≤ 1 / 2) erratum4bState.1‖ ^ 2 = 7 / 15 := by
    change ‖fockToWeightedNeg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (((2 / Real.sqrt 5 : ℝ) : ℂ) • ket pnat2 +
        ((1 / Real.sqrt 5 : ℝ) : ℂ) • ket pnat3 : FockSpace)‖ ^ 2 = 7 / 15
    rw [twoSite_weightedNeg_norm_sq, ha_sq, hb_sq]; norm_num
  have hval2 : erratum4bState.1 pnat2 = ((2 / Real.sqrt 5 : ℝ) : ℂ) := by
    change (((2 / Real.sqrt 5 : ℝ) : ℂ) • ket pnat2 +
      ((1 / Real.sqrt 5 : ℝ) : ℂ) • ket pnat3 : FockSpace) pnat2 = _
    rw [twoSite_apply]; simp [pnat2_ne_pnat3]
  have hval3 : erratum4bState.1 pnat3 = ((1 / Real.sqrt 5 : ℝ) : ℂ) := by
    change (((2 / Real.sqrt 5 : ℝ) : ℂ) • ket pnat2 +
      ((1 / Real.sqrt 5 : ℝ) : ℂ) • ket pnat3 : FockSpace) pnat3 = _
    rw [twoSite_apply]; simp [pnat2_ne_pnat3.symm]
  have hval2_ne : erratum4bState.1 pnat2 ≠ 0 := by
    rw [hval2]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hval3_ne : erratum4bState.1 pnat3 ≠ 0 := by
    rw [hval3]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hp2_val : ((pnat2 : ℕ) : ℝ) = 2 := by norm_num [pnat2]
  have hp3_val : ((pnat3 : ℕ) : ℝ) = 3 := by norm_num [pnat3]
  have hnc2 : temperedNonlinCoord (1 / 2) erratum4bState.1 pnat2 =
      ((8 / 15 : ℝ) : ℂ) * erratum4bState.1 pnat2 := by
    have h := temperedNonlinCoord_singleParticle_prime (by norm_num : (0 : ℝ) ≤ 1 / 2)
      erratum4bState prime2
    change temperedNonlinCoord (1 / 2) erratum4bState.1 pnat2 = _
    rw [show pnat2 = (prime2 : ℕ+) from rfl, h, hwnorm,
      show (prime2 : ℕ+) = pnat2 from rfl, hval2, ha_sq]
    have hp2 : (((prime2 : ℕ) : ℝ) ^ (-2 * (1 / 2 : ℝ))) = 2⁻¹ := by
      change (2 : ℝ) ^ (-2 * (1 / 2 : ℝ)) = 2⁻¹
      rw [show -2 * (1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
    rw [hp2]; push_cast; ring
  have hnc3 : temperedNonlinCoord (1 / 2) erratum4bState.1 pnat3 =
      ((13 / 15 : ℝ) : ℂ) * erratum4bState.1 pnat3 := by
    have h := temperedNonlinCoord_singleParticle_prime (by norm_num : (0 : ℝ) ≤ 1 / 2)
      erratum4bState prime3
    change temperedNonlinCoord (1 / 2) erratum4bState.1 pnat3 = _
    rw [show pnat3 = (prime3 : ℕ+) from rfl, h, hwnorm,
      show (prime3 : ℕ+) = pnat3 from rfl, hval3, hb_sq]
    have hp3 : (((prime3 : ℕ) : ℝ) ^ (-2 * (1 / 2 : ℝ))) = 3⁻¹ := by
      change (3 : ℝ) ^ (-2 * (1 / 2 : ℝ)) = 3⁻¹
      rw [show -2 * (1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
    rw [hp3]; push_cast; ring
  refine ⟨norm_erratum4bState, ?_, ?_, ?_⟩
  · intro a b hab
    rw [temperedEnergy_erratum4bState, twoSite_temperedEnergy a b hab]
    nlinarith [sq_nonneg (‖a‖ ^ 2 - 4 / 5)]
  · rw [satisfiesTemperedEL_iff]; intro n
    by_cases h2 : n = pnat2
    · subst h2
      rw [show boseHubbardDiagCoeff 1 1 pnat2 = -1 from boseHubbardDiagCoeff_prime 1 1 prime2,
        hnc2, rpow_neg_one_val, hp2_val]
      push_cast; ring
    · by_cases h3 : n = pnat3
      · subst h3
        rw [show boseHubbardDiagCoeff 1 1 pnat3 = -1 from boseHubbardDiagCoeff_prime 1 1 prime3,
          hnc3, rpow_neg_one_val, hp3_val]
        push_cast; ring
      · have h0 : erratum4bState.1 n = 0 := by
          change (((2 / Real.sqrt 5 : ℝ) : ℂ) • ket pnat2 +
            ((1 / Real.sqrt 5 : ℝ) : ℂ) • ket pnat3 : FockSpace) n = 0
          rw [twoSite_apply]; simp [h2, h3]
        have hnc0 : temperedNonlinCoord (1 / 2) erratum4bState.1 n = 0 := by
          by_cases hω : omegaTotal n = 1
          · let q : Nat.Primes := ⟨(n : ℕ), (omegaTotal_eq_one_iff n).mp hω⟩
            have hq : (q : ℕ+) = n := PNat.eq rfl
            rw [← hq, temperedNonlinCoord_singleParticle_prime (by norm_num : (0 : ℝ) ≤ 1 / 2),
              hq, h0, mul_zero]
          · exact temperedNonlinCoord_eq_zero_of_ne erratum4bState.2 hω
        rw [h0, hnc0]; simp
  · rintro ⟨lam, hEL⟩
    have h2 := (satisfiesPaperTemperedEL_iff 1 1 15 (1 / 2) lam erratum4bState.1).mp hEL pnat2
    have h3 := (satisfiesPaperTemperedEL_iff 1 1 15 (1 / 2) lam erratum4bState.1).mp hEL pnat3
    rw [show boseHubbardDiagCoeff 1 1 pnat2 = -1 from boseHubbardDiagCoeff_prime 1 1 prime2,
      hnc2, rpow_neg_one_val, hp2_val] at h2
    rw [show boseHubbardDiagCoeff 1 1 pnat3 = -1 from boseHubbardDiagCoeff_prime 1 1 prime3,
      hnc3, rpow_neg_one_val, hp3_val] at h3
    have hlam2 : ((-9 / 2 : ℝ) : ℂ) * erratum4bState.1 pnat2 =
        (lam : ℂ) * erratum4bState.1 pnat2 := by
      push_cast at h2 ⊢; linear_combination h2
    have hlam3 : ((-14 / 3 : ℝ) : ℂ) * erratum4bState.1 pnat3 =
        (lam : ℂ) * erratum4bState.1 pnat3 := by
      push_cast at h3 ⊢; linear_combination h3
    have e2 : (-9 / 2 : ℝ) = lam := Complex.ofReal_injective (mul_right_cancel₀ hval2_ne hlam2)
    have e3 : (-14 / 3 : ℝ) = lam := Complex.ofReal_injective (mul_right_cancel₀ hval3_ne hlam3)
    linarith

/-- **Erratum 4b (global-minimizer form)**: every unit-norm global minimizer of
$\mathcal{E}_{1/2}$ on $\mathbb{H}_{\mathrm{SP}}$ at $U = \mu = 1, t = 15$ (whose existence is
guaranteed by `theorem_minimizer`) satisfies the repaired tempered Euler--Lagrange equation
(`-t/2`) and fails eq. (`-t`) for every $\lambda \in \mathbb{R}$. -/
theorem erratum_tempered_EL_global_minimizer (ψ : singleParticleSubspace) (hnorm : ‖ψ.1‖ = 1)
    (hmin : ∀ φ : singleParticleSubspace, ‖φ.1‖ = 1 →
      temperedEnergy 1 1 15 (1 / 2) (by norm_num) 1 ψ ≤
        temperedEnergy 1 1 15 (1 / 2) (by norm_num) 1 φ) :
    (∃ lam : ℝ, SatisfiesTemperedEL 1 1 15 (1 / 2) lam ψ.1) ∧
    ¬ ∃ lam : ℝ, SatisfiesPaperTemperedEL 1 1 15 (1 / 2) lam ψ.1 := by
  have hEL1 := satisfiesTemperedEL_of_isMinimizer (by norm_num : (0 : ℝ) ≤ 1 / 2) ψ hnorm hmin
  set lam1 : ℝ := temperedBoseHubbard 1 1 (1 / 2) (by norm_num) 1 ψ -
    (15 / 2) * ‖temperedSymMul (by norm_num : (0 : ℝ) ≤ 1 / 2) ψ.2 ψ.2‖ ^ 2
  refine ⟨⟨lam1, hEL1⟩, ?_⟩
  rintro ⟨lam2, hEL2⟩
  have hE_le : temperedEnergy 1 1 15 (1 / 2) (by norm_num) 1 ψ ≤ -89 / 60 := by
    rw [← temperedEnergy_erratum4bState]
    exact hmin erratum4bState norm_erratum4bState
  have hne0 : ∃ p : ℕ+, ψ.1 p ≠ 0 := by
    by_contra h0; push Not at h0
    have : ψ.1 = 0 := by ext n; exact h0 n
    rw [this, norm_zero] at hnorm; norm_num at hnorm
  obtain ⟨p, hp_ne⟩ := hne0
  have htwo : ∃ q : ℕ+, q ≠ p ∧ ψ.1 q ≠ 0 := by
    by_contra hone; push Not at hone
    have hωp : omegaTotal p = 1 := by
      by_contra hne; exact hp_ne ((mem_particleSubspace_iff 1 ψ.1).mp ψ.2 p hne)
    let pp : Nat.Primes := ⟨(p : ℕ), (omegaTotal_eq_one_iff p).mp hωp⟩
    have hpp : (pp : ℕ+) = p := PNat.eq rfl
    have hψ_eq : ψ = (ψ.1 p) • (⟨ket p, (ket_mem_particleSubspace_iff p 1).mpr hωp⟩ :
        singleParticleSubspace) := by
      apply Subtype.ext; ext m
      change ψ.1 m = ψ.1 p * ket p m
      rw [ket_apply]
      by_cases hmp : m = p
      · subst hmp; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmp, mul_zero, hone m hmp]
    have hnorm_p : ‖ψ.1 p‖ = 1 := by
      have h1 : ‖(ψ.1 p) • ket p‖ = 1 := by
        rw [← hnorm]; exact congrArg (fun u : singleParticleSubspace ↦ ‖u.1‖) hψ_eq.symm
      rwa [norm_smul, norm_ket, mul_one] at h1
    have hE_ket : temperedEnergy 1 1 15 (1 / 2) (by norm_num) 1
        ⟨ket p, (ket_mem_particleSubspace_iff p 1).mpr hωp⟩ =
        -(p : ℝ)⁻¹ - (15 / 4) * ((p : ℝ) ^ 2)⁻¹ := by
      rw [temperedEnergy_def, temperedBoseHubbard_eq_tsum, tsum_eq_single p]
      · have hbh : boseHubbardDiagCoeff 1 1 p = -1 := by
          rw [← hpp]; exact boseHubbardDiagCoeff_prime 1 1 pp
        have hsym : ‖temperedSymMul (by norm_num : (0 : ℝ) ≤ 1 / 2)
            ((ket_mem_particleSubspace_iff p 1).mpr hωp)
            ((ket_mem_particleSubspace_iff p 1).mpr hωp)‖ ^ 2 = ((p : ℝ) ^ 2)⁻¹ := by
          rw [weightedSpace_norm_sq, tsum_eq_single (p * p)]
          · rw [temperedSymMul_apply, congrFun (dirichletProd_ket p p) (p * p), ket_apply,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h, norm_one, one_pow, one_mul,
              show 2 * -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one, PNat.mul_coe, Nat.cast_mul,
              pow_two]
          · intro m hm
            rw [temperedSymMul_apply, congrFun (dirichletProd_ket p p) m, ket_apply,
              ite_eq_right_iff.mpr fun h ↦ absurd h hm, norm_zero, zero_pow two_ne_zero, zero_mul]
        rw [hbh, hsym]
        change (-1) * ‖ket p p‖ ^ 2 * ((p : ℝ) ^ (-2 * (1 / 2 : ℝ))) - _ = _
        rw [rpow_neg_one_val, ket_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, norm_one]; ring
      · intro m hm
        change boseHubbardDiagCoeff 1 1 m * ‖ket p m‖ ^ 2 * _ = 0
        rw [ket_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm]; simp
    have hE_psi : temperedEnergy 1 1 15 (1 / 2) (by norm_num) 1 ψ =
        -(p : ℝ)⁻¹ - (15 / 4) * ((p : ℝ) ^ 2)⁻¹ := by
      rw [hψ_eq, temperedEnergy_smul, hnorm_p, one_pow, one_pow, one_mul, mul_one,
        ← temperedEnergy_def, hE_ket]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast pp.prop.two_le
    have hinv1 : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
    have hinv2 : ((p : ℝ) ^ 2)⁻¹ ≤ (4 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by nlinarith : (4 : ℝ) ≤ (p : ℝ) ^ 2)
    linarith
  obtain ⟨q, hqp, hq_ne⟩ := htwo
  have helim : ∀ n : ℕ+, ψ.1 n ≠ 0 → -(n : ℝ)⁻¹ = 2 * lam1 - lam2 := fun n hn ↦ by
    have hωn : omegaTotal n = 1 := by
      by_contra hne; exact hn ((mem_particleSubspace_iff 1 ψ.1).mp ψ.2 n hne)
    let np : Nat.Primes := ⟨(n : ℕ), (omegaTotal_eq_one_iff n).mp hωn⟩
    have hnp : (np : ℕ+) = n := PNat.eq rfl
    have hbh : boseHubbardDiagCoeff 1 1 n = -1 := by
      rw [← hnp]; exact boseHubbardDiagCoeff_prime 1 1 np
    have e1 := (satisfiesTemperedEL_iff 1 1 15 (1 / 2) lam1 ψ.1).mp hEL1 n
    have e2 := (satisfiesPaperTemperedEL_iff 1 1 15 (1 / 2) lam2 ψ.1).mp hEL2 n
    rw [hbh, rpow_neg_one_val] at e1 e2
    have hcomb : ((-(n : ℝ)⁻¹ : ℝ) : ℂ) * ψ.1 n = ((2 * lam1 - lam2 : ℝ) : ℂ) * ψ.1 n := by
      push_cast at e1 e2 ⊢; linear_combination 2 * e1 - e2
    exact Complex.ofReal_injective (mul_right_cancel₀ hn hcomb)
  have hp_eq := helim p hp_ne
  have hq_eq := helim q hq_ne
  have hval : (p : ℝ) = (q : ℝ) := inv_injective (by linarith)
  exact hqp (PNat.eq (Nat.cast_injective (R := ℝ) hval.symm))

end Papers.arxiv_2609_21438
