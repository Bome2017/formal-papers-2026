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

public import Papers.arxiv_2609_21438.SymmetricEquality

import Mathlib.Data.Nat.Nth
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Energy Functional Bounds, Unboundedness, Erratum 6, and Single-Particle Non-Attainment

Formalization of the remaining analytical results in Section 5.1 of J. Fransson and A. P. Sowa,
*Entanglement-Inducing Quantum Markov Processes* (`arXiv:2609.21438v1`): unboundedness of
$\|\psi \odot \psi\|^2$ on the unit sphere along uniform cutoff states (together with Erratum 6),
microcanonical energy functional bounds, and
single-particle infimum non-attainment.
-/

public section

namespace Papers.arxiv_2609_21438

open Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Real Topology

private lemma boseHubbardDiagCoeff_eq (U μ : ℝ) (n : ℕ+) :
    boseHubbardDiagCoeff U μ n =
      (U / 2) * (factorSqSum n : ℝ) - (U / 2 + μ) * (omegaTotal n : ℝ) := by
  rw [boseHubbardDiagCoeff_eq_sum_primes, factorSqSum_eq_sum_primeFactors,
    omegaTotal_eq_sum_factorization, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring

private lemma memℓp_of_summable_norm_sq {x : ℕ+ → ℂ} (hx : Summable fun n : ℕ+ ↦ ‖x n‖ ^ 2) :
    Memℓp x 2 := by
  rw [memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)]; simpa using hx

private lemma omegaTotal_eq_cardFactors (n : ℕ+) :
    omegaTotal n = ArithmeticFunction.cardFactors (n : ℕ) := by
  rw [omegaTotal_eq_sum_factorization, ArithmeticFunction.cardFactors_eq_sum_factorization,
    Finsupp.sum, Nat.support_factorization]

/-! ### Section 1: Unboundedness on the Unit Sphere and Erratum 6 -/

/-- Uniform cutoff state $\psi_n = n^{-1/2} \sum_{k=1}^n |k\rangle \in \mathbb{H}^\odot$. -/
noncomputable def uniformCutoffState (n : ℕ) (_hn : 0 < n) : FockSpace :=
  ⟨fun m ↦ if (m : ℕ) ≤ n then (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) else 0,
    memℓp_of_summable_norm_sq <| summable_of_ne_finset_zero (s := pnatIcc n)
      fun _ hm ↦ by simp [mem_pnatIcc.not.mp hm]⟩

@[simp] theorem uniformCutoffState_apply (n : ℕ) (hn : 0 < n) (m : ℕ+) :
    uniformCutoffState n hn m =
      if (m : ℕ) ≤ n then (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by rfl

/-- The uniform cutoff state is normalized: $\|\psi_n\| = 1$. -/
theorem norm_uniformCutoffState (n : ℕ) (hn : 0 < n) : ‖uniformCutoffState n hn‖ = 1 := by
  have hsq : ‖uniformCutoffState n hn‖ ^ 2 = 1 := by
    rw [fock_norm_sq_eq_tsum,
      tsum_eq_sum (s := pnatIcc n) (fun _ hm ↦ by simp [mem_pnatIcc.not.mp hm])]
    calc ∑ m ∈ pnatIcc n, ‖uniformCutoffState n hn m‖ ^ 2 = ∑ _m ∈ pnatIcc n, (n : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun m hm ↦ by
            rw [uniformCutoffState_apply, ite_eq_left_iff.mpr fun h ↦ absurd (mem_pnatIcc.mp hm) h,
              Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
              inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, card_pnatIcc,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]
  nlinarith [norm_nonneg (uniformCutoffState n hn)]

/-- **Unboundedness on the unit sphere** (Section 5.1):
$\|\psi_n \odot \psi_n\|^2 \to \infty$ as $n \to \infty$ along the normalized uniform cutoff
states $\psi_n$. -/
theorem tendsto_symProdSqNorm_uniformCutoffState_atTop :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑' m : ℕ+,
        ‖dirichletProd (uniformCutoffState (n + 1) (Nat.succ_pos n))
          (uniformCutoffState (n + 1) (Nat.succ_pos n)) m‖ ^ 2)
      Filter.atTop Filter.atTop := by
  classical
  rw [Filter.tendsto_atTop_atTop]; intro B
  have hexS : ∃ S : Finset Nat.Primes, 8 * B ≤ ∑ p ∈ S, (1 / ((p : ℕ) : ℝ)) := by
    by_contra h; push Not at h
    exact Nat.Primes.not_summable_one_div
      (summable_of_sum_le (fun _ ↦ by positivity) fun S ↦ (h S).le)
  obtain ⟨S, hS⟩ := hexS
  refine ⟨2 * S.sup (fun p : Nat.Primes ↦ (p : ℕ)), fun n hn ↦ ?_⟩
  let m := n + 1; have hm : 0 < m := Nat.succ_pos n; let ψ := uniformCutoffState m hm
  have hψ_l1 : Summable fun r : ℕ+ ↦ ‖ψ r‖ := summable_of_ne_finset_zero (s := pnatIcc m)
    fun _ hr ↦ by simp [ψ, mem_pnatIcc.not.mp hr]
  obtain ⟨_, hsq, hEq⟩ := autoCorr_identity_l1 ψ ψ hψ_l1 hψ_l1
  let W : Finset ℚ := S.biUnion fun p ↦ (Finset.Ico 1 p.1).image fun u : ℕ ↦ (u : ℚ) / (p.1 : ℚ)
  have hdisj : (S : Set Nat.Primes).PairwiseDisjoint fun p ↦
      (Finset.Ico 1 p.1).image fun u : ℕ ↦ (u : ℚ) / (p.1 : ℚ) := fun p _ q _ hpq ↦
    Finset.disjoint_left.mpr fun _ hwp hwq ↦ by
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hwp
      obtain ⟨u₂, _, hqEq⟩ := Finset.mem_image.mp hwq
      have h1 := Finset.mem_Ico.mp hu₁
      have hcross : u₂ * p.1 = u₁ * q.1 := Nat.cast_injective (R := ℚ) <| by
        field_simp [Nat.cast_ne_zero.mpr p.2.ne_zero, Nat.cast_ne_zero.mpr q.2.ne_zero] at hqEq
        push_cast; linarith
      rcases p.2.dvd_mul.mp ⟨u₂, hcross.symm.trans (mul_comm _ _)⟩ with hpu | hpq'
      · exact absurd (Nat.le_of_dvd h1.1 hpu) (not_le.mpr h1.2)
      · exact hpq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).mp hpq'))
  have hterm : ∀ p ∈ S, ∀ u ∈ Finset.Ico 1 p.1,
      (1 : ℝ) / (4 * (p.1 : ℝ) ^ 2) ≤ ‖autoCorr ψ ψ ((u : ℚ) / (p.1 : ℚ))‖ ^ 2 :=
    fun p hp u hu ↦ by
      have hu1 := (Finset.mem_Ico.mp hu).1; have hup := (Finset.mem_Ico.mp hu).2
      have h2p : 2 * p.1 ≤ m := by
        have := Finset.le_sup (f := fun q : Nat.Primes ↦ q.1) hp; omega
      let mkK : ℕ+ → RatioPair ((u : ℚ) / (p.1 : ℚ)) := fun k ↦
        ⟨(toPNat (u * k.1) (Nat.mul_pos hu1 k.pos),
            toPNat (p.1 * k.1) (Nat.mul_pos p.2.pos k.pos)), by
          dsimp only; rw [toPNat_coe, toPNat_coe]
          push_cast; rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr k.ne_zero)]⟩
      let K := (pnatIcc (m / p.1)).image mkK
      have hsum_c : Summable fun v : RatioPair ((u : ℚ) / (p.1 : ℚ)) ↦
          star (ψ v.1.1) * ψ v.1.2 :=
        Summable.of_norm ((summable_autoCorr_norm ψ ψ _).congr fun _ ↦ by simp)
      have hre : (1 : ℝ) / (2 * (p.1 : ℝ)) ≤ (autoCorr ψ ψ ((u : ℚ) / (p.1 : ℚ))).re := by
        rw [autoCorr_eq_tsum, ← Complex.reCLM_apply, ← (hsum_c.hasSum.mapL Complex.reCLM).tsum_eq]
        have hK_eq : ∑ v ∈ K, Complex.reCLM (star (ψ v.1.1) * ψ v.1.2) =
            ((m / p.1 : ℕ) : ℝ) / (m : ℝ) := by
          have hinjK : Set.InjOn mkK (pnatIcc (m / p.1) : Set ℕ+) := fun a _ b _ h ↦ by
            have h1 := congrArg (fun x : RatioPair _ ↦ (x.1.1 : ℕ)) h
            dsimp only [mkK] at h1; rw [toPNat_coe, toPNat_coe] at h1
            exact PNat.eq (Nat.eq_of_mul_eq_mul_left hu1 h1)
          rw [Finset.sum_image hinjK]
          calc ∑ k ∈ pnatIcc (m / p.1), Complex.reCLM (star (ψ (mkK k).1.1) * ψ (mkK k).1.2)
              = ∑ _k ∈ pnatIcc (m / p.1), (m : ℝ)⁻¹ := Finset.sum_congr rfl fun k hk ↦ by
                have hpk : p.1 * k.1 ≤ m :=
                  (Nat.mul_le_mul_left _ (mem_pnatIcc.mp hk)).trans (Nat.mul_div_le m p.1)
                have huk : u * k.1 ≤ m := (Nat.mul_le_mul_right k.1 hup.le).trans hpk
                have hu1k : (mkK k).1.1 = toPNat (u * k.1) (Nat.mul_pos hu1 k.pos) := rfl
                have hpk1 : (mkK k).1.2 = toPNat (p.1 * k.1) (Nat.mul_pos p.2.pos k.pos) := rfl
                rw [Complex.reCLM_apply]
                change (star (ψ (mkK k).1.1) * ψ (mkK k).1.2).re = (m : ℝ)⁻¹
                rw [hu1k, hpk1]
                dsimp only [ψ]
                rw [uniformCutoffState_apply, uniformCutoffState_apply,
                  toPNat_coe, toPNat_coe,
                  ite_eq_left_iff.mpr fun h ↦ absurd huk h,
                  ite_eq_left_iff.mpr fun h ↦ absurd hpk h,
                  Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
                  Real.mul_self_sqrt (Nat.cast_nonneg m), Complex.ofReal_re]
            _ = ((m / p.1 : ℕ) : ℝ) / (m : ℝ) := by
                rw [Finset.sum_const, card_pnatIcc, nsmul_eq_mul, div_eq_mul_inv]
        have hdiv : (1 : ℝ) / (2 * (p.1 : ℝ)) ≤ ((m / p.1 : ℕ) : ℝ) / (m : ℝ) := by
          have hlt : m < p.1 * (m / p.1 + 1) := by
            have := Nat.lt_div_mul_add (a := m) p.2.pos; linarith [Nat.mul_comm (m / p.1) p.1]
          have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr p.2.pos
          rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hm)]
          exact_mod_cast (by nlinarith [Nat.div_pos (by omega : p.1 ≤ m) p.2.pos] :
            1 * m ≤ (m / p.1) * (2 * p.1))
        refine hdiv.trans
          (hK_eq ▸ (hsum_c.hasSum.mapL Complex.reCLM).summable.sum_le_tsum K fun v _ ↦ ?_)
        change 0 ≤ (star (uniformCutoffState m hm v.1.1) * uniformCutoffState m hm v.1.2).re
        rw [uniformCutoffState_apply, uniformCutoffState_apply]
        split_ifs
        · simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
          positivity
        · simp only [mul_zero, Complex.zero_re, le_refl]
        · simp only [star_zero, zero_mul, Complex.zero_re, le_refl]
        · simp only [mul_zero, Complex.zero_re, le_refl]
      have hsq' := pow_le_pow_left₀ (by positivity) (hre.trans (Complex.re_le_norm _)) 2
      linarith [show ((1 : ℝ) / (2 * (p.1 : ℝ))) ^ 2 = 1 / (4 * (p.1 : ℝ) ^ 2) by ring]
  have hsum_W : (1 / 8 : ℝ) * ∑ p ∈ S, (1 / ((p : ℕ) : ℝ)) ≤ ∑ w ∈ W, ‖autoCorr ψ ψ w‖ ^ 2 := by
    rw [Finset.sum_biUnion hdisj, Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
    rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.cast_injective
      ((div_left_inj₀ (Nat.cast_ne_zero.mpr p.2.ne_zero)).mp h)]
    have h2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2.two_le
    calc (1 / 8 : ℝ) * (1 / (p.1 : ℝ)) ≤ ((p.1 - 1 : ℕ) : ℝ) * (1 / (4 * (p.1 : ℝ) ^ 2)) := by
          rw [Nat.cast_sub p.2.pos, Nat.cast_one,
            show (1 / 8 : ℝ) * (1 / (p.1 : ℝ)) = (p.1 : ℝ) / (8 * (p.1 : ℝ) ^ 2) by field_simp,
            show ((p.1 : ℝ) - 1) * (1 / (4 * (p.1 : ℝ) ^ 2)) =
              (2 * ((p.1 : ℝ) - 1)) / (8 * (p.1 : ℝ) ^ 2) by field_simp; ring]
          gcongr; linarith
      _ = ∑ _u ∈ Finset.Ico 1 p.1, (1 : ℝ) / (4 * (p.1 : ℝ) ^ 2) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun u hu ↦ hterm p hp u hu
  linarith [hEq ▸ hsq.sum_le_tsum W fun _ _ ↦ sq_nonneg _]

/-- **Erratum 6**: the intermediate lower bound $\|\psi_n \odot \psi_n\|^2 \ge
\frac{1}{n} \sum_{k \le n} d(k)^2$ in Section 5.1 fails at $n = 2$,
where LHS $= 3/2 < 5/2 =$ RHS. -/
theorem erratum_divisor_sq_lower_bound_false :
    (∑' m : ℕ+, ‖dirichletProd (uniformCutoffState 2 (by omega))
      (uniformCutoffState 2 (by omega)) m‖ ^ 2) = 3 / 2 ∧
    (1 / (2 : ℝ)) * ∑ k ∈ Finset.Icc 1 2, ((ArithmeticFunction.sigma 0 k : ℝ) ^ 2) = 5 / 2 ∧
    (∑' m : ℕ+, ‖dirichletProd (uniformCutoffState 2 (by omega))
      (uniformCutoffState 2 (by omega)) m‖ ^ 2) <
      (1 / (2 : ℝ)) * ∑ k ∈ Finset.Icc 1 2, ((ArithmeticFunction.sigma 0 k : ℝ) ^ 2) := by
  let ψ := uniformCutoffState 2 (by omega)
  have hsq2 : (((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hsq2' : ((Real.sqrt (2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt (2 : ℝ) : ℂ)⁻¹) = 1 / 2 := by
    rw [← Complex.ofReal_inv, hsq2]
  have hval : ∀ k : ℕ+, ψ k = if (k : ℕ) ≤ 2 then (((Real.sqrt (2 : ℝ))⁻¹ : ℝ) : ℂ) else 0 :=
    fun _ ↦ rfl
  let p2 : ℕ+ := ⟨2, by omega⟩; let p4 : ℕ+ := ⟨4, by omega⟩
  have h1 : dirichletProd ψ ψ 1 = 1 / 2 := by
    rw [dirichletProd_fock_apply]
    simp only [PNat.val_ofNat, Nat.divisors_one, Finset.sum_singleton,
      Nat.one_pos, Nat.div_one, and_self, ↓reduceDIte, hval, toPNat_coe]
    exact hsq2
  have h2 : dirichletProd ψ ψ p2 = 1 := by
    rw [dirichletProd_fock_apply, show (p2 : ℕ).divisors = {1, 2} by decide,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [p2, hval, toPNat_coe]; norm_num; rw [hsq2']; ring
  have h4 : dirichletProd ψ ψ p4 = 1 / 2 := by
    rw [dirichletProd_fock_apply, show (p4 : ℕ).divisors = {1, 2, 4} by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
      Finset.sum_pair (by decide : (2 : ℕ) ≠ 4)]
    simp only [p4, hval, toPNat_coe]; norm_num; exact hsq2'
  have hlhs : (∑' m : ℕ+, ‖dirichletProd ψ ψ m‖ ^ 2) = 3 / 2 := by
    rw [tsum_eq_sum (s := ({1, p2, p4} : Finset ℕ+))]
    · rw [Finset.sum_insert (by simp [p2, p4]), Finset.sum_pair (by simp [p2, p4]), h1, h2, h4]
      norm_num
    · intro m hm
      rw [dirichletProd_eq_tsum_fiber, show (∑' p : MulFiber m, ψ p.1.1 * ψ p.1.2) = 0 from
        (tsum_congr fun p ↦ by
          rw [hval, hval]; split_ifs with h1 h2
          · exfalso; apply hm
            simp only [Finset.mem_insert, Finset.mem_singleton]
            have hmul : (m : ℕ) = (p.1.1 : ℕ) * (p.1.2 : ℕ) := (congrArg PNat.val p.2).symm
            have h1p := p.1.1.pos; have h2p := p.1.2.pos
            interval_cases h₁ : (p.1.1 : ℕ) <;> interval_cases h₂ : (p.1.2 : ℕ)
            · left; exact PNat.eq (by change (m : ℕ) = 1; omega)
            · right; left; exact PNat.eq (by change (m : ℕ) = 2; omega)
            · right; left; exact PNat.eq (by change (m : ℕ) = 2; omega)
            · right; right; exact PNat.eq (by change (m : ℕ) = 4; omega)
          · simp
          · simp
          · simp).trans tsum_zero]; simp
  have hrhs : (1 / (2 : ℝ)) * ∑ k ∈ Finset.Icc 1 2,
      ((ArithmeticFunction.sigma 0 k : ℝ) ^ 2) = 5 / 2 := by
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply,
      show (2 : ℕ).divisors = {1, 2} by decide]; norm_num
  exact ⟨hlhs, hrhs, by linarith⟩

/-! ### Section 2: Energy Functional Bounds and Single-Particle Non-Attainment -/

/-- Microcanonical energy functional on $\mathbb{H}_{\mathrm{SP}}^{\odot N}$:
$\mathcal{E}[\psi] = \langle \psi | \mathcal{H}_o | \psi \rangle - \frac{t}{4}
\|\psi \odot \psi\|^2$. -/
noncomputable def energyFunctional (U μ t : ℝ) (N : ℕ) (ψ : particleSubspace N) : ℝ :=
  (⟪ψ.1, (boseHubbardOnParticle U μ N ψ).1⟫_ℂ).re - (t / 4) * ‖symMulFock ψ.2 ψ.2‖ ^ 2

private lemma inner_boseHubbard_hasSum (U μ : ℝ) (N : ℕ) (ψ : particleSubspace N) :
    HasSum (fun n : ℕ+ ↦ boseHubbardDiagCoeff U μ n * ‖ψ.1 n‖ ^ 2)
      (⟪ψ.1, (boseHubbardOnParticle U μ N ψ).1⟫_ℂ).re := by
  refine ((lp.hasSum_inner ψ.1 (boseHubbardOnParticle U μ N ψ).1).mapL Complex.reCLM).congr_fun
    fun n ↦ ?_
  rw [Complex.reCLM_apply, boseHubbardOnParticle_apply, RCLike.inner_apply, Complex.mul_re,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Lower bound in `\label{E_below_first}`: for $U \ge 0$, $\mu \ge 0$, $t > 0$, and
$\|\psi\| = 1$, $-N(U/2 + \mu) - \frac{t}{4}\binom{2N}{N} \le \mathcal{E}[\psi]$. -/
theorem energyFunctional_ge {U μ t : ℝ} (hU : 0 ≤ U) (_hμ : 0 ≤ μ) (ht : 0 < t)
    {N : ℕ} (ψ : particleSubspace N) (hnorm : ‖ψ.1‖ = 1) :
    -(N : ℝ) * (U / 2 + μ) - (t / 4) * (Nat.choose (2 * N) N : ℝ) ≤
      energyFunctional U μ t N ψ := by
  have hh := inner_boseHubbard_hasSum U μ N ψ; rw [energyFunctional, ← hh.tsum_eq]
  have hH0 : -(N : ℝ) * (U / 2 + μ) ≤ ∑' n : ℕ+, boseHubbardDiagCoeff U μ n * ‖ψ.1 n‖ ^ 2 := by
    calc -(N : ℝ) * (U / 2 + μ) = ∑' n : ℕ+, (-(N : ℝ) * (U / 2 + μ)) * ‖ψ.1 n‖ ^ 2 := by
          rw [tsum_mul_left, ← fock_norm_sq_eq_tsum, hnorm]; ring
      _ ≤ _ := Summable.tsum_le_tsum (fun n ↦ by
          by_cases hn : omegaTotal n = N
          · rw [boseHubbardDiagCoeff_eq, hn]
            have h0 : 0 ≤ (U / 2) * (factorSqSum n : ℝ) := by positivity
            nlinarith [sq_nonneg ‖ψ.1 n‖]
          · simp [(mem_particleSubspace_iff N ψ.1).mp ψ.2 n hn])
          ((fock_summable_norm_sq ψ.1).mul_left _) hh.summable
  have hsym := norm_symMulFock_sq_le ψ.2 ψ.2; rw [hnorm] at hsym; nlinarith

/-- Upper bound in `\label{E_below_first}`: for $U \ge 0$, $\mu \ge 0$, $t > 0$, and
$\|\psi\| = 1$, $\mathcal{E}[\psi] \le N^2 U / 2$. -/
theorem energyFunctional_le {U μ t : ℝ} (hU : 0 ≤ U) (hμ : 0 ≤ μ) (ht : 0 < t)
    {N : ℕ} (ψ : particleSubspace N) (hnorm : ‖ψ.1‖ = 1) :
    energyFunctional U μ t N ψ ≤ (N : ℝ) ^ 2 * U / 2 := by
  have hh := inner_boseHubbard_hasSum U μ N ψ; rw [energyFunctional, ← hh.tsum_eq]
  have hH0 : ∑' n : ℕ+, boseHubbardDiagCoeff U μ n * ‖ψ.1 n‖ ^ 2 ≤ (N : ℝ) ^ 2 * U / 2 := by
    calc ∑' n : ℕ+, boseHubbardDiagCoeff U μ n * ‖ψ.1 n‖ ^ 2
        ≤ ∑' n : ℕ+, ((N : ℝ) ^ 2 * U / 2) * ‖ψ.1 n‖ ^ 2 := Summable.tsum_le_tsum (fun n ↦ by
          by_cases hn : omegaTotal n = N
          · rw [boseHubbardDiagCoeff_eq, hn]
            have hq : (factorSqSum n : ℝ) ≤ (N : ℝ) ^ 2 := by
              exact_mod_cast hn ▸ factorSqSum_le_sq_omegaTotal n
            have hneg : 0 ≤ (U / 2 + μ) * (N : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
          · simp [(mem_particleSubspace_iff N ψ.1).mp ψ.2 n hn])
          hh.summable ((fock_summable_norm_sq ψ.1).mul_left _)
      _ = (N : ℝ) ^ 2 * U / 2 := by rw [tsum_mul_left, ← fock_norm_sq_eq_tsum, hnorm]; ring
  nlinarith [sq_nonneg ‖symMulFock ψ.2 ψ.2‖]

private lemma singleParticle_tsum_fiber {β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {p q : ℕ+} (hp : (p : ℕ).Prime) (hq : (q : ℕ).Prime)
    (F : ℕ+ → ℕ+ → β) (hF : ∀ a b : ℕ+, omegaTotal a ≠ 1 → F a b = 0) :
    (∑' u : MulFiber (p * q), F u.1.1 u.1.2) = if p = q then F p p else F p q + F q p := by
  have hcases : ∀ u : MulFiber (p * q), omegaTotal u.1.1 = 1 →
      u = ⟨(p, q), rfl⟩ ∨ u = ⟨(q, p), mul_comm q p⟩ := fun ⟨⟨a, b⟩, hab⟩ ha1 ↦ by
    have hap := (omegaTotal_eq_one_iff a).mp ha1
    have hmul : (a : ℕ) * (b : ℕ) = (p : ℕ) * (q : ℕ) := congrArg PNat.val hab
    rcases hap.dvd_mul.mp ⟨b, hmul.symm⟩ with h | h
    · have ha : a = p := PNat.eq ((Nat.prime_dvd_prime_iff_eq hap hp).mp h)
      subst ha
      exact Or.inl (Subtype.ext (Prod.ext rfl (PNat.eq (Nat.eq_of_mul_eq_mul_left hp.pos hmul))))
    · have ha : a = q := PNat.eq ((Nat.prime_dvd_prime_iff_eq hap hq).mp h)
      subst ha; rw [mul_comm (p : ℕ)] at hmul
      exact Or.inr (Subtype.ext (Prod.ext rfl (PNat.eq (Nat.eq_of_mul_eq_mul_left hq.pos hmul))))
  split_ifs with hpq
  · subst hpq; rw [tsum_eq_single (⟨(p, p), rfl⟩ : MulFiber (p * p))]
    intro u hu; by_cases h1 : omegaTotal u.1.1 = 1
    · rcases hcases u h1 with rfl | rfl <;> exact absurd rfl hu
    · exact hF _ _ h1
  · let a : MulFiber (p * q) := ⟨(p, q), rfl⟩
    let b : MulFiber (p * q) := ⟨(q, p), mul_comm q p⟩
    have hab : a ≠ b := fun h ↦ hpq (congrArg (fun x : MulFiber (p * q) ↦ x.1.1) h)
    rw [tsum_eq_sum (s := ({a, b} : Finset (MulFiber (p * q)))) (fun u hu ↦ by
      by_cases h1 : omegaTotal u.1.1 = 1
      · rcases hcases u h1 with h_eq | h_eq <;> rw [h_eq] at hu <;> simp [a, b] at hu
      · exact hF _ _ h1), Finset.sum_pair hab]

/-- Exact single-particle symmetric-product norm identity: for every
$\psi \in \mathbb{H}_{\mathrm{SP}}$, $\|\psi \odot \psi\|^2 = 2\|\psi\|^4 - \sum_n |\psi_n|^4$. -/
theorem norm_symMulFock_singleParticle_sq (ψ : singleParticleSubspace) :
    ‖symMulFock ψ.2 ψ.2‖ ^ 2 = 2 * ‖ψ.1‖ ^ 4 - ∑' n : ℕ+, ‖ψ.1 n‖ ^ 4 := by
  classical
  have h4_sum : Summable fun n : ℕ+ ↦ ‖ψ.1 n‖ ^ 4 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
      have := pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm (by norm_num) ψ.1 n) 2
      nlinarith [sq_nonneg ‖ψ.1 n‖]) ((fock_summable_norm_sq ψ.1).mul_left (‖ψ.1‖ ^ 2))
  let sqMap : ℕ+ → ℕ+ := fun n ↦ n * n
  have hsq_inj : Function.Injective sqMap := fun a b h ↦ by
    have hval : (a : ℕ) * (a : ℕ) = (b : ℕ) * (b : ℕ) := congrArg PNat.val h
    exact PNat.eq (Nat.mul_self_inj.mp hval)
  let diag : ℕ+ → ℝ := fun m ↦ if h : ∃ p : ℕ+, p * p = m then ‖ψ.1 h.choose‖ ^ 4 else 0
  have hdiag_eq : ∀ n : ℕ+, diag (sqMap n) = ‖ψ.1 n‖ ^ 4 := fun n ↦ by
    have hex : ∃ p : ℕ+, p * p = sqMap n := ⟨n, rfl⟩
    simp only [diag, hex, ↓reduceDIte, hsq_inj hex.choose_spec]
  have hdiag_off : ∀ m, m ∉ Set.range sqMap → diag m = 0 := fun m hm ↦
    dite_eq_right_iff.mpr fun ⟨p, hp⟩ ↦ absurd ⟨p, hp⟩ hm
  have hdiag_tsum : ∑' m : ℕ+, diag m = ∑' n : ℕ+, ‖ψ.1 n‖ ^ 4 := by
    rw [← hsq_inj.tsum_eq fun m hm ↦ by by_contra h; exact hm (hdiag_off m h)]
    exact tsum_congr hdiag_eq
  have hdiag_sum : Summable diag :=
    (hsq_inj.summable_iff hdiag_off).mp (h4_sum.congr fun n ↦ (hdiag_eq n).symm)
  have hpt : ∀ m : ℕ+, ‖symMulFock ψ.2 ψ.2 m‖ ^ 2 + diag m =
      2 * ∑' u : MulFiber m, ‖ψ.1 u.1.1‖ ^ 2 * ‖ψ.1 u.1.2‖ ^ 2 := fun m ↦ by
    by_cases hm : omegaTotal m = 2
    · obtain ⟨p, q, hlist⟩ := List.length_eq_two.mp
        (by rw [omegaTotal_eq_cardFactors, ArithmeticFunction.cardFactors_apply] at hm; exact hm)
      have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
      have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
      let pp : ℕ+ := ⟨p, hp.pos⟩; let qp : ℕ+ := ⟨q, hq.pos⟩
      have hmpq : m = pp * qp := PNat.eq <| by
        have := Nat.prod_primeFactorsList m.ne_zero
        rw [hlist, List.prod_cons, List.prod_singleton] at this
        exact this.symm
      rw [hmpq, symMulFock_apply, dirichletProd_eq_tsum_fiber,
        singleParticle_tsum_fiber (p := pp) (q := qp) hp hq (fun a b ↦ ψ.1 a * ψ.1 b)
          (fun a _ ha ↦ by rw [(mem_particleSubspace_iff 1 ψ.1).mp ψ.2 a ha, zero_mul]),
        singleParticle_tsum_fiber (p := pp) (q := qp) hp hq (fun a b ↦ ‖ψ.1 a‖ ^ 2 * ‖ψ.1 b‖ ^ 2)
          (fun a _ ha ↦ by simp [(mem_particleSubspace_iff 1 ψ.1).mp ψ.2 a ha])]
      by_cases hpq : pp = qp
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpq h, ite_eq_left_iff.mpr fun h ↦ absurd hpq h,
          hpq, show qp * qp = sqMap qp from rfl, hdiag_eq, norm_mul, mul_pow]; ring
      · have hdiag : diag (pp * qp) = 0 := dite_eq_right_iff.mpr fun ⟨r, hr⟩ ↦ by
          exfalso
          have hrp := (omegaTotal_eq_one_iff r).mp (by
            have := congrArg omegaTotal hr; rw [omegaTotal_mul, ← hmpq, hm] at this; omega)
          have hrd : (r : ℕ) * (r : ℕ) = p * q := congrArg PNat.val hr
          rcases hrp.dvd_mul.mp ⟨r, hrd.symm⟩ with h | h
          · rw [(Nat.prime_dvd_prime_iff_eq hrp hp).mp h] at hrd
            exact hpq (PNat.eq (Nat.eq_of_mul_eq_mul_left hp.pos hrd))
          · rw [(Nat.prime_dvd_prime_iff_eq hrp hq).mp h] at hrd
            exact hpq (PNat.eq (Nat.eq_of_mul_eq_mul_right hq.pos hrd).symm)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq, ite_eq_right_iff.mpr fun h ↦ absurd h hpq,
          hdiag, show ψ.1 pp * ψ.1 qp + ψ.1 qp * ψ.1 pp = 2 * (ψ.1 pp * ψ.1 qp) by ring,
          norm_mul, norm_mul, Complex.norm_ofNat, mul_pow, mul_pow]; ring
    · have hdiag : diag m = 0 := by
        dsimp only [diag]; split_ifs with hex
        · simp [(mem_particleSubspace_iff 1 ψ.1).mp ψ.2 hex.choose fun h1 ↦ by
            have := congrArg omegaTotal hex.choose_spec; rw [omegaTotal_mul, h1] at this; omega]
        · rfl
      have hsum0 : (∑' u : MulFiber m, ‖ψ.1 u.1.1‖ ^ 2 * ‖ψ.1 u.1.2‖ ^ 2) = 0 :=
        (tsum_congr fun u ↦ by
          by_cases ha : omegaTotal u.1.1 = 1
          · have hb : omegaTotal u.1.2 ≠ 1 := fun h1 ↦ by
              have := congrArg omegaTotal u.2; rw [omegaTotal_mul, ha, h1] at this; omega
            simp [(mem_particleSubspace_iff 1 ψ.1).mp ψ.2 u.1.2 hb]
          · simp [(mem_particleSubspace_iff 1 ψ.1).mp ψ.2 u.1.1 ha]).trans tsum_zero
      rw [symMulFock_apply, dirichletProd_eq_zero_of_ne_two_mul ψ.2 ψ.2 hm, hdiag, hsum0]; simp
  have htsum_eq : (∑' m : ℕ+, ‖symMulFock ψ.2 ψ.2 m‖ ^ 2) + ∑' m : ℕ+, diag m =
      2 * (‖ψ.1‖ ^ 2 * ‖ψ.1‖ ^ 2) := by
    rw [← Summable.tsum_add (fock_summable_norm_sq _) hdiag_sum, tsum_congr hpt, tsum_mul_left,
      ← tsum_dirichletProd_norm_sq_eq_mul ψ.1 ψ.1]
    congr 1
    exact tsum_congr fun m ↦ tsum_mulFiber_eq_sum_divisors m
      fun a b ↦ ‖ψ.1 a‖ ^ 2 * ‖ψ.1 b‖ ^ 2
  rw [fock_norm_sq_eq_tsum, ← hdiag_tsum]; linarith

/-- Normalized uniform single-particle state
$\psi_m = m^{-1/2} \sum_{j=1}^m |p_j\rangle \in \mathbb{H}_{\mathrm{SP}}$ on $m$ distinct primes. -/
noncomputable def singleParticleUniformState {m : ℕ} (_hm : 0 < m)
    (p : Fin m → Nat.Primes) (_hp : Function.Injective p) : singleParticleSubspace :=
  ⟨(((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) • ∑ j : Fin m, ket (p j : ℕ+),
    (singleParticleSubspace).smul_mem _ (Submodule.sum_mem _ fun j _ ↦
      (ket_mem_particleSubspace_iff _ 1).mpr (omegaTotal_prime (p j)))⟩

private lemma tsum_norm_pow_singleParticleUniform {m : ℕ} (hm : 0 < m)
    (p : Fin m → Nat.Primes) (hp : Function.Injective p) (k : ℕ) (hk : k ≠ 0) :
    (∑' n : ℕ+, ‖(singleParticleUniformState hm p hp).1 n‖ ^ k) =
      (m : ℝ) * (Real.sqrt (m : ℝ) ^ k)⁻¹ := by
  classical
  have happly : ∀ n : ℕ+, (singleParticleUniformState hm p hp).1 n =
      if ∃ j : Fin m, (p j : ℕ+) = n then (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) else 0 := fun n ↦ by
    have hsum : (∑ j : Fin m, ket (p j : ℕ+)) n = ∑ j : Fin m, ket (p j : ℕ+) n :=
      map_sum (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 n) (fun j : Fin m ↦ ket (p j : ℕ+)) Finset.univ
    simp only [singleParticleUniformState, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hsum,
      ket_apply]
    split_ifs with hex
    · obtain ⟨j₀, rfl⟩ := hex
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by
          simp [show (p j₀ : ℕ+) ≠ (p j : ℕ+) from fun h ↦
            hj (hp (Subtype.ext (congrArg PNat.val h.symm)))])
        (fun h ↦ absurd (Finset.mem_univ j₀) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    · rw [Finset.sum_eq_zero fun j _ ↦ by
        simp [show n ≠ (p j : ℕ+) from fun h ↦ hex ⟨j, h.symm⟩], mul_zero]
  have hinj : Function.Injective fun j : Fin m ↦ (p j : ℕ+) :=
    fun _ _ h ↦ hp (Subtype.ext (congrArg PNat.val h))
  rw [tsum_eq_sum (s := Finset.univ.image fun j : Fin m ↦ (p j : ℕ+)) (fun n hn ↦ by
      rw [happly, ite_eq_right_iff.mpr fun ⟨j, hj⟩ ↦
        absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩) hn, norm_zero, zero_pow hk]),
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  calc ∑ j : Fin m, ‖(singleParticleUniformState hm p hp).1 (p j : ℕ+)‖ ^ k
      = ∑ _j : Fin m, (Real.sqrt (m : ℝ) ^ k)⁻¹ := Finset.sum_congr rfl fun j _ ↦ by
        rw [happly, ite_eq_left_iff.mpr fun h ↦ absurd ⟨j, rfl⟩ h, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow]
    _ = (m : ℝ) * (Real.sqrt (m : ℝ) ^ k)⁻¹ := by simp

/-- The uniform $m$-prime single-particle state has unit norm. -/
theorem norm_singleParticleUniformState {m : ℕ} (hm : 0 < m)
    (p : Fin m → Nat.Primes) (hp : Function.Injective p) :
    ‖(singleParticleUniformState hm p hp).1‖ = 1 := by
  have hsq : ‖(singleParticleUniformState hm p hp).1‖ ^ 2 = 1 := by
    rw [fock_norm_sq_eq_tsum, tsum_norm_pow_singleParticleUniform hm p hp 2 two_ne_zero,
      Real.sq_sqrt (Nat.cast_nonneg m), mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hm.ne')]
  nlinarith [norm_nonneg (singleParticleUniformState hm p hp).1]

/-- For the uniform $m$-prime single-particle state, $\|\psi_m \odot \psi_m\|^2 = 2 - 1/m$. -/
theorem norm_symMulFock_singleParticleUniformState_sq {m : ℕ} (hm : 0 < m)
    (p : Fin m → Nat.Primes) (hp : Function.Injective p) :
    ‖symMulFock (singleParticleUniformState hm p hp).2
        (singleParticleUniformState hm p hp).2‖ ^ 2 =
      2 - 1 / (m : ℝ) := by
  rw [norm_symMulFock_singleParticle_sq, norm_singleParticleUniformState,
    tsum_norm_pow_singleParticleUniform hm p hp 4 (by norm_num),
    show Real.sqrt (m : ℝ) ^ 4 = (Real.sqrt (m : ℝ) ^ 2) ^ 2 by ring,
    Real.sq_sqrt (Nat.cast_nonneg m)]
  field_simp [Nat.cast_ne_zero (R := ℝ).mpr hm.ne']

private lemma singleParticle_boseHubbard_re (U μ : ℝ) (ψ : singleParticleSubspace)
    (hnorm : ‖ψ.1‖ = 1) : (⟪ψ.1, (boseHubbardOnParticle U μ 1 ψ).1⟫_ℂ).re = -μ := by
  rw [← (inner_boseHubbard_hasSum U μ 1 ψ).tsum_eq]
  have hterm : ∀ n : ℕ+, boseHubbardDiagCoeff U μ n * ‖ψ.1 n‖ ^ 2 = (-μ) * ‖ψ.1 n‖ ^ 2 :=
    fun n ↦ by
      by_cases hn : omegaTotal n = 1
      · have hq := factorSqSum_prime ⟨(n : ℕ), (omegaTotal_eq_one_iff n).mp hn⟩
        rw [boseHubbardDiagCoeff_eq, hn, show factorSqSum n = 1 from hq]; ring
      · simp [(mem_particleSubspace_iff 1 ψ.1).mp ψ.2 n hn]
  simp_rw [hterm, tsum_mul_left, ← fock_norm_sq_eq_tsum, hnorm]; ring

/-- Energy of the uniform $m$-prime single-particle state:
$\mathcal{E}[\psi_m] = -\mu - \frac{t}{2} + \frac{t}{4m}$. -/
theorem energyFunctional_singleParticleUniformState (U μ t : ℝ) {m : ℕ} (hm : 0 < m)
    (p : Fin m → Nat.Primes) (hp : Function.Injective p) :
    energyFunctional U μ t 1 (singleParticleUniformState hm p hp) =
      -μ - t / 2 + t / (4 * (m : ℝ)) := by
  rw [energyFunctional,
    singleParticle_boseHubbard_re U μ _ (norm_singleParticleUniformState hm p hp),
    norm_symMulFock_singleParticleUniformState_sq]
  ring

private noncomputable def nthPrime (j : ℕ) : Nat.Primes :=
  ⟨Nat.nth Nat.Prime j, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j⟩

private lemma nthPrime_inj : Function.Injective nthPrime := fun _ _ h ↦
  Nat.nth_injective Nat.infinite_setOfPred_prime (congrArg Subtype.val h)

/-- Canonical minimizing sequence $\psi_{m+1} \in \mathbb{H}_{\mathrm{SP}}$ supported on the first
$m + 1$ primes. -/
noncomputable def singleParticleMinSeq (m : ℕ) : singleParticleSubspace :=
  singleParticleUniformState (Nat.succ_pos m) (fun j : Fin (m + 1) ↦ nthPrime j.1)
    (fun _ _ h ↦ Fin.ext (nthPrime_inj h))

theorem norm_singleParticleMinSeq (m : ℕ) : ‖(singleParticleMinSeq m).1‖ = 1 :=
  norm_singleParticleUniformState _ _ _

/-- The single-particle minimizing sequence satisfies
$\mathcal{E}[\psi_{m+1}] \to -\mu - t/2$ as $m \to \infty$. -/
theorem tendsto_energyFunctional_singleParticleMinSeq (U μ t : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ energyFunctional U μ t 1 (singleParticleMinSeq m))
      Filter.atTop (𝓝 (-μ - t / 2)) := by
  have heq : (fun m : ℕ ↦ energyFunctional U μ t 1 (singleParticleMinSeq m)) =
      fun m : ℕ ↦ (-μ - t / 2) + t / (4 * ((m : ℝ) + 1)) := by
    ext m
    have hst := energyFunctional_singleParticleUniformState U μ t (Nat.succ_pos m)
      (fun j : Fin (m + 1) ↦ nthPrime j.1) (fun _ _ h ↦ Fin.ext (nthPrime_inj h))
    simpa [singleParticleMinSeq, Nat.cast_add, Nat.cast_one] using hst
  rw [heq]
  simpa using tendsto_const_nhds.add <| tendsto_const_nhds.div_atTop
    (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

/-- **Non-attainment of the single-particle infimum**: for every normalized
$\psi \in \mathbb{H}_{\mathrm{SP}}$ and $t > 0$, $\mathcal{E}[\psi] > -\mu - t/2$. -/
theorem energyFunctional_singleParticle_gt (U μ : ℝ) {t : ℝ} (ht : 0 < t)
    (ψ : singleParticleSubspace) (hnorm : ‖ψ.1‖ = 1) :
    -μ - t / 2 < energyFunctional U μ t 1 ψ := by
  rw [energyFunctional, singleParticle_boseHubbard_re U μ ψ hnorm,
    norm_symMulFock_singleParticle_sq, hnorm]
  have h4_sum : Summable fun n : ℕ+ ↦ ‖ψ.1 n‖ ^ 4 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
      have hle : ‖ψ.1 n‖ ≤ 1 := hnorm ▸ lp.norm_apply_le_norm (by norm_num) ψ.1 n
      have : ‖ψ.1 n‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ψ.1 n)]
      nlinarith [sq_nonneg ‖ψ.1 n‖]) (fock_summable_norm_sq ψ.1)
  have hex : ∃ n₀ : ℕ+, ψ.1 n₀ ≠ 0 := by
    by_contra h0; push Not at h0
    have : ψ.1 = 0 := by ext n; exact h0 n
    rw [this, norm_zero] at hnorm; norm_num at hnorm
  obtain ⟨n₀, hn₀⟩ := hex
  have hpos : 0 < ∑' n : ℕ+, ‖ψ.1 n‖ ^ 4 :=
    lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hn₀) 4) (h4_sum.le_tsum n₀ fun _ _ ↦ by positivity)
  nlinarith

end Papers.arxiv_2609_21438
