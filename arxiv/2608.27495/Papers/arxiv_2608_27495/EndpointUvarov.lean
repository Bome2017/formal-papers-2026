module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anier Soria-Lorente and Junior Michel,
   "Mehler--Heine asymptotics for finite differences of mass-modified Charlier and Meixner
   polynomials", arXiv:2608.27495 (MHMP_full.tex), https://arxiv.org/abs/2608.27495.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2608_27495.GammaRatioAndConvolution
public import Papers.arxiv_2608_27495.OrthogonalityAndKernels

/-!
# Endpoint Uvarov Modification, Rank-One Connection Formula, and Perturbation Decay

This module formalizes Subsection 2.2 of `arXiv:2608.27495`: the endpoint Uvarov inner products
`⟨p, q⟩_A = ⟨p, q⟩ + A p(0) q(0)` (`A ≥ 0`), the perturbation coefficients `D_n` and `B_n`, the
rank-one backward-difference representation `P_n^A = P_n + C_n ∇ P_n`, kernel expansion at `y = 0`,
monicity, full Uvarov orthogonality of `{C_n^{μ,A}}` and `{M_n^{γ,μ,A}}`, and the factorial
(Charlier) and exponential-algebraic (Meixner) asymptotic decay of `D_n` and `B_n` (Lemma 2.6).

## Main declarations

* `Papers.arxiv_2608_27495.charlierUvarovInner`,
  `Papers.arxiv_2608_27495.meixnerUvarovInner`: endpoint Uvarov inner products on `ℝ[X]`.
* `Papers.arxiv_2608_27495.charlierUvarovCoeff`,
  `Papers.arxiv_2608_27495.meixnerUvarovCoeff`: perturbation coefficients `D_n` and `B_n`.
* `Papers.arxiv_2608_27495.uvarovCharlier`, `Papers.arxiv_2608_27495.uvarovCharlierC`,
  `Papers.arxiv_2608_27495.uvarovMeixner`, `Papers.arxiv_2608_27495.uvarovMeixnerC`:
  rank-one endpoint Uvarov-modified Charlier and Meixner polynomials.
* `Papers.arxiv_2608_27495.eval_zero_uvarovCharlier`,
  `Papers.arxiv_2608_27495.eval_zero_uvarovMeixner`,
  `Papers.arxiv_2608_27495.eval_uvarovCharlier_eq_sub_kernel`,
  `Papers.arxiv_2608_27495.eval_uvarovMeixner_eq_sub_kernel`: origin values and rank-one
  Christoffel--Darboux kernel formulas.
* `Papers.arxiv_2608_27495.charlierUvarovInner_uvarovCharlier_of_ne`,
  `Papers.arxiv_2608_27495.charlierUvarovInner_uvarovCharlier_self`,
  `Papers.arxiv_2608_27495.meixnerUvarovInner_uvarovMeixner_of_ne`,
  `Papers.arxiv_2608_27495.meixnerUvarovInner_uvarovMeixner_self`: Uvarov orthogonality.
* `Papers.arxiv_2608_27495.exists_abs_charlierUvarovCoeff_div_sub_one_le`,
  `Papers.arxiv_2608_27495.exists_abs_meixnerUvarovCoeff_div_sub_one_le`: asymptotic formulas
  for `D_n` and `B_n` (Lemma 2.6).
* `Papers.arxiv_2608_27495.tendsto_pow_mul_charlierUvarovCoeff`,
  `Papers.arxiv_2608_27495.tendsto_pow_mul_meixnerUvarovCoeff`,
  `Papers.arxiv_2608_27495.tendsto_natCast_mul_charlierUvarovCoeff`,
  `Papers.arxiv_2608_27495.tendsto_natCast_mul_meixnerUvarovCoeff`: super-algebraic decay of
  `D_n` and `B_n` and vanishing of `n D_n` and `n B_n`.

## Source correspondence

* `MHMP_full.tex`:
  - `\label{eq:functional}`: `charlierUvarovInner`, `meixnerUvarovInner`.
  - `\label{eq:fourier}`: `eval_zero_uvarovCharlier`, `eval_zero_uvarovMeixner`,
    `eval_uvarovCharlier_eq_sub_kernel`, `eval_uvarovMeixner_eq_sub_kernel`.
  - `\label{eq:perturb}`, `\label{eq:Bn}`: `uvarovCharlier`, `uvarovMeixner`,
    `charlierUvarovCoeff`, `meixnerUvarovCoeff`.
  - `\label{lem:coeff}`, `\label{eq:Bnasy}`:
    `exists_abs_charlierUvarovCoeff_div_sub_one_le`,
    `exists_abs_meixnerUvarovCoeff_div_sub_one_le`,
    `tendsto_pow_mul_charlierUvarovCoeff`, `tendsto_pow_mul_meixnerUvarovCoeff`.
  - `\label{eq:nDn}`, `\label{eq:nBn}`:
    `tendsto_natCast_mul_charlierUvarovCoeff`, `tendsto_natCast_mul_meixnerUvarovCoeff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27495

open Finset Filter Polynomial PaperLib.Polynomial Topology
open scoped Nat

/-! ### Private Helpers -/

private lemma add_C_mul_bwdDiffPoly_monic_and_natDegree {R : Type*} [CommRing R]
    [NoZeroDivisors R] [Nontrivial R] {P : R[X]} (hP : P.Monic) (c : R) :
    (P + C c * bwdDiffPoly P).Monic ∧ (P + C c * bwdDiffPoly P).natDegree = P.natDegree := by
  by_cases hdeg0 : P.natDegree = 0
  · have hP1 : P = 1 := by
      rw [eq_C_of_natDegree_eq_zero hdeg0, ← hdeg0, coeff_natDegree, hP.leadingCoeff, map_one]
    subst hP1
    rw [bwdDiffPoly_def, one_comp, sub_self, mul_zero, add_zero]
    exact ⟨monic_one, rfl⟩
  · have hcomp_monic : (P.comp (X - 1)).Monic :=
      hP.comp (monic_X_sub_C 1) (by rw [← C_1, natDegree_X_sub_C]; exact one_ne_zero)
    have hcomp_deg : (P.comp (X - 1)).natDegree = P.natDegree := by
      rw [natDegree_comp, ← C_1, natDegree_X_sub_C, mul_one]
    have hle_deg : (bwdDiffPoly P).natDegree ≤ P.natDegree := by
      rw [bwdDiffPoly_def]; exact (natDegree_sub_le _ _).trans (max_le le_rfl hcomp_deg.le)
    have hcoeff_top : (bwdDiffPoly P).coeff P.natDegree = 0 := by
      rw [bwdDiffPoly_def, coeff_sub, coeff_natDegree, hP.leadingCoeff]
      have hlc : (P.comp (X - 1)).coeff P.natDegree = 1 := by
        rw [← hcomp_deg]; exact hcomp_monic.leadingCoeff
      rw [hlc, sub_self]
    have hlt_nat : (bwdDiffPoly P).natDegree < P.natDegree := by
      refine lt_of_le_of_ne hle_deg fun heq ↦ ?_
      have hne : (bwdDiffPoly P).coeff (bwdDiffPoly P).natDegree ≠ 0 :=
        leadingCoeff_ne_zero.mpr fun hz ↦ by rw [hz, natDegree_zero] at heq; exact hdeg0 heq.symm
      rw [heq] at hne; exact hne hcoeff_top
    have hlt_mul_nat : (C c * bwdDiffPoly P).natDegree < P.natDegree :=
      (natDegree_C_mul_le c _).trans_lt hlt_nat
    exact ⟨hP.add_of_left (degree_lt_degree hlt_mul_nat),
      natDegree_add_eq_left_of_natDegree_lt hlt_mul_nat⟩

private lemma map_bwdDiffPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P : R[X]) :
    (bwdDiffPoly P).map f = bwdDiffPoly (P.map f) := by
  rw [bwdDiffPoly_def, bwdDiffPoly_def, Polynomial.map_sub, Polynomial.map_comp,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]

private lemma charlierCDKernel_zero_zero_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (n : ℕ) :
    0 ≤ christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n 0 0 := by
  rw [christoffelDarbouxKernel_def]
  refine sum_nonneg fun m _ ↦ div_nonneg (mul_self_nonneg _) ?_
  rw [charlierNormSq_def]; positivity

private lemma meixnerCDKernel_zero_zero_nonneg {γ μ : ℝ} (hγ : 0 < γ) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (n : ℕ) : 0 ≤ christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0 := by
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ1
  rw [christoffelDarbouxKernel_def]
  refine sum_nonneg fun m _ ↦ div_nonneg (mul_self_nonneg _) ?_
  rw [meixnerNormSq_def]
  have hpoch : 0 < (ascPochhammer ℝ m).eval γ := ascPochhammer_pos m γ hγ
  positivity

private lemma uvarov_orthog_of_inner (B : ℝ[X] → ℝ[X] → ℝ) (hSymm : ∀ p q, B p q = B q p)
    (hAdd : ∀ p₁ p₂ q, B (p₁ + p₂) q = B p₁ q + B p₂ q)
    (hMulC : ∀ c p q, B (C c * p) q = c * B p q) (A : ℝ) (P : ℕ → ℝ[X]) (d : ℕ → ℝ)
    (hd : ∀ k, d k ≠ 0) (hB : ∀ n m, B (P n) (P m) = if n = m then d n else 0)
    (PA : ℕ → ℝ[X])
    (hPA : ∀ n, PA n =
      P n - C (A * (PA n).eval 0) * ∑ k ∈ range n, C ((P k).eval 0 / d k) * P k) :
    (∀ n m, n ≠ m → B (PA n) (PA m) + A * (PA n).eval 0 * (PA m).eval 0 = 0) ∧
    (∀ n, B (PA n) (PA n) + A * (PA n).eval 0 * (PA n).eval 0 =
      d n + A * (PA n).eval 0 * (P n).eval 0) := by
  let U : ℝ[X] → ℝ[X] → ℝ := fun p q ↦ B p q + A * p.eval 0 * q.eval 0
  have hUSymm : ∀ p q, U p q = U q p := fun p q ↦ by simp only [U, hSymm p q]; ring
  have hUAdd : ∀ p₁ p₂ q, U (p₁ + p₂) q = U p₁ q + U p₂ q := fun p₁ p₂ q ↦ by
    simp only [U, hAdd, eval_add]; ring
  have hUMulC : ∀ c p q, U (C c * p) q = c * U p q := fun c p q ↦ by
    simp only [U, hMulC, eval_mul, eval_C]; ring
  have hUSubR : ∀ p q₁ q₂, U p (q₁ - q₂) = U p q₁ - U p q₂ := fun p q₁ q₂ ↦ by
    rw [hUSymm, sub_eq_add_neg, hUAdd, ← neg_one_mul q₂, ← C_1, ← C_neg, hUMulC, hUSymm q₁,
      hUSymm q₂]; ring
  have hUMulCR : ∀ c p q, U p (C c * q) = c * U p q := fun c p q ↦ by
    rw [hUSymm, hUMulC, hUSymm]
  have hULinR : ∀ (s : Finset ℕ) (p : ℝ[X]) (f : ℕ → ℝ[X]),
      U p (∑ k ∈ s, f k) = ∑ k ∈ s, U p (f k) := by
    intro s p f
    induction s using Finset.induction_on with
    | empty => simpa using (by simpa using hUMulCR 0 p 0 : U p (0 : ℝ[X]) = 0)
    | insert i s hi ih =>
      rw [sum_insert hi, hUSymm, hUAdd, hUSymm (f i), hUSymm (∑ k ∈ s, f k), ih]
      exact (Finset.sum_insert (f := fun k ↦ U p (f k)) hi).symm
  have hBSub : ∀ p₁ p₂ q, B (p₁ - p₂) q = B p₁ q - B p₂ q := fun p₁ p₂ q ↦ by
    rw [sub_eq_add_neg, hAdd, ← neg_one_mul p₂, ← C_1, ← C_neg, hMulC]; ring
  have hBLin : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]) (q : ℝ[X]),
      B (∑ k ∈ s, f k) q = ∑ k ∈ s, B (f k) q := by
    intro s f q
    induction s using Finset.induction_on with
    | empty => simpa using (by simpa using hMulC 0 0 q : B (0 : ℝ[X]) q = 0)
    | insert i s hi ih => simp [hi, hAdd, ih]
  have hB_PA_P : ∀ n m, B (PA n) (P m) =
      (if n = m then d n else 0) - if m < n then A * (PA n).eval 0 * (P m).eval 0 else 0 := by
    intro n m
    conv_lhs => rw [hPA n]
    rw [hBSub, hMulC, hB, hBLin]
    have hsum : ∑ k ∈ range n, B (C ((P k).eval 0 / d k) * P k) (P m) =
        if m < n then (P m).eval 0 else 0 := by
      have hterm : ∑ k ∈ range n, B (C ((P k).eval 0 / d k) * P k) (P m) =
          ∑ k ∈ range n, (if k = m then (P m).eval 0 else 0) := by
        refine sum_congr rfl fun k _ ↦ ?_
        rw [hMulC, hB]; split_ifs with hkm
        · subst hkm; exact div_mul_cancel₀ _ (hd k)
        · simp
      rw [hterm]; split_ifs with hmn
      · rw [sum_eq_single m]
        · simp
        · intro k _ hkm; simp [hkm]
        · intro hm; exact absurd (mem_range.mpr hmn) hm
      · refine sum_eq_zero fun k hk ↦ ?_
        have hkm : k ≠ m := fun hkm ↦ hmn (hkm ▸ mem_range.mp hk)
        simp [hkm]
    rw [hsum]; split_ifs <;> ring
  have hU_of_lt : ∀ n m, m < n → U (PA n) (P m) = 0 := fun n m hmn ↦ by
    have hne : n ≠ m := by omega
    simp [U, hB_PA_P n m, hne, hmn]
  have horth_lt : ∀ n m, m < n → U (PA n) (PA m) = 0 := fun n m hmn ↦ by
    rw [hPA m, hUSubR, hUMulCR, hU_of_lt n m hmn, hULinR]
    have hsum0 : ∑ k ∈ range m, U (PA n) (C ((P k).eval 0 / d k) * P k) = 0 := by
      refine sum_eq_zero fun k hk ↦ ?_
      rw [hUMulCR, hU_of_lt n k (lt_trans (mem_range.mp hk) hmn), mul_zero]
    rw [hsum0, mul_zero, sub_zero]
  refine ⟨fun n m hnm ↦ ?_, fun n ↦ ?_⟩
  · change U (PA n) (PA m) = 0
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · rw [hUSymm]; exact horth_lt m n hlt
    · exact horth_lt n m hgt
  · change U (PA n) (PA n) = d n + A * (PA n).eval 0 * (P n).eval 0
    have hself : U (PA n) (PA n) = U (PA n) (P n) := by
      conv_lhs => rhs; rw [hPA n]
      rw [hUSubR, hUMulCR, hULinR]
      have hsum0 : ∑ k ∈ range n, U (PA n) (C ((P k).eval 0 / d k) * P k) = 0 := by
        refine sum_eq_zero fun k hk ↦ ?_
        rw [hUMulCR, hU_of_lt n k (mem_range.mp hk), mul_zero]
      rw [hsum0, mul_zero, sub_zero]
    rw [hself]; simp [U, hB_PA_P n n]

private lemma natCast_pow_mul_factorial_le_add_factorial (n k : ℕ) :
    (n : ℝ) ^ k * (n.factorial : ℝ) ≤ ((n + k).factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast Nat.le_add_right n (k + 1)) ih
      (by positivity) (by positivity)

private lemma tendsto_natCast_pow_mul_pow_div_factorial (μ : ℝ) (p : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * (μ ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, ← tendsto_add_atTop_iff_nat (p + 1)]
  have hbase : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ p * |μ| ^ (p + 1) * (|μ| ^ n / (n.factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa using ((hasSum_charlier_origin_series |μ|).summable.tendsto_atTop_zero).const_mul
      ((2 : ℝ) ^ p * |μ| ^ (p + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbase
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨p + 1, fun n hn ↦ ?_⟩)
  set m := n + (p + 1)
  have hm_le : (m : ℝ) ≤ (2 : ℝ) * (n : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hmp_le : (m : ℝ) ^ p ≤ (2 : ℝ) ^ p * (n : ℝ) ^ (p + 1) := by
    have hp1 : (m : ℝ) ^ p ≤ ((2 : ℝ) * (n : ℝ)) ^ p := pow_le_pow_left₀ (by positivity) hm_le p
    have hp2 : (n : ℝ) ^ p ≤ (n : ℝ) ^ (p + 1) := pow_le_pow_right₀ hn_ge1 (Nat.le_succ p)
    calc
      (m : ℝ) ^ p ≤ ((2 : ℝ) * (n : ℝ)) ^ p := hp1
      _ = (2 : ℝ) ^ p * (n : ℝ) ^ p := by rw [mul_pow]
      _ ≤ (2 : ℝ) ^ p * (n : ℝ) ^ (p + 1) := by gcongr
  have hmul_le : (n : ℝ) ^ (p + 1) * (n.factorial : ℝ) ≤ (m.factorial : ℝ) :=
    natCast_pow_mul_factorial_le_add_factorial n (p + 1)
  have hmf_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hnorm : ‖(m : ℝ) ^ p * (μ ^ m / (m.factorial : ℝ))‖ =
      (m : ℝ) ^ p * (|μ| ^ m / (m.factorial : ℝ)) := by
    have h1 : |(m : ℝ)| = (m : ℝ) := abs_of_nonneg (Nat.cast_nonneg m)
    have h2 : |(m.factorial : ℝ)| = (m.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg m.factorial)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_pow, h1, h2]
  rw [hnorm, show |μ| ^ m = |μ| ^ (p + 1) * |μ| ^ n by simp only [m, add_comm n, pow_add],
    ← mul_div_assoc, div_le_iff₀ hmf_pos]
  calc
    (m : ℝ) ^ p * (|μ| ^ (p + 1) * |μ| ^ n)
        ≤ ((2 : ℝ) ^ p * (n : ℝ) ^ (p + 1)) * (|μ| ^ (p + 1) * |μ| ^ n) := by gcongr
    _ = (2 : ℝ) ^ p * |μ| ^ (p + 1) * |μ| ^ n * (n : ℝ) ^ (p + 1) := by ring
    _ ≤ (2 : ℝ) ^ p * |μ| ^ (p + 1) * |μ| ^ n * ((m.factorial : ℝ) / (n.factorial : ℝ)) := by
          gcongr; exact (le_div_iff₀ hnf_pos).mpr hmul_le
    _ = (2 : ℝ) ^ p * |μ| ^ (p + 1) * (|μ| ^ n / (n.factorial : ℝ)) * (m.factorial : ℝ) := by
          ring

private lemma natCast_mul_rpow_le_inv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {n : ℕ} (_hn : 1 ≤ n) :
    (n : ℝ) * r ^ n ≤ (r⁻¹ - 1)⁻¹ := by
  set δ : ℝ := r⁻¹ - 1
  have hδ : 0 < δ := sub_pos.mpr ((one_lt_inv₀ hr0).mpr hr1)
  have hbern : 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := one_add_mul_le_pow (by linarith) n
  have h1δ : (1 + δ) ^ n = (r ^ n)⁻¹ := by
    rw [show 1 + δ = r⁻¹ by simp only [δ]; ring, inv_pow]
  rw [h1δ] at hbern
  have hrn_pos : 0 < r ^ n := pow_pos hr0 n
  have hmul : (n : ℝ) * δ * r ^ n ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith) hrn_pos.le).trans_eq (inv_mul_cancel₀ hrn_pos.ne')
  rw [inv_eq_one_div, le_div_iff₀ hδ]
  linarith [show (n : ℝ) * r ^ n * δ = (n : ℝ) * δ * r ^ n by ring]

/-! ### Endpoint Uvarov Inner Products -/

section UvarovInnerProducts

/-- Endpoint Uvarov-modified Charlier inner product on `ℝ[X]`:
`⟨p, q⟩_{C,A} = Λ_μ(p * q) + A p(0) q(0)`. -/
noncomputable def charlierUvarovInner (μ A : ℝ) (p q : ℝ[X]) : ℝ :=
  poissonFunctional ℝ μ (p * q) + A * p.eval 0 * q.eval 0

/-- Definitional unfolding of `charlierUvarovInner`. -/
theorem charlierUvarovInner_def (μ A : ℝ) (p q : ℝ[X]) :
    charlierUvarovInner μ A p q = poissonFunctional ℝ μ (p * q) + A * p.eval 0 * q.eval 0 := by rfl

@[simp] theorem charlierUvarovInner_zero (μ : ℝ) (p q : ℝ[X]) :
    charlierUvarovInner μ 0 p q = poissonFunctional ℝ μ (p * q) := by
  simp [charlierUvarovInner_def]

theorem charlierUvarovInner_symm (μ A : ℝ) (p q : ℝ[X]) :
    charlierUvarovInner μ A p q = charlierUvarovInner μ A q p := by
  simp only [charlierUvarovInner_def, mul_comm p q]; ring

theorem charlierUvarovInner_add_left (μ A : ℝ) (p₁ p₂ q : ℝ[X]) :
    charlierUvarovInner μ A (p₁ + p₂) q =
      charlierUvarovInner μ A p₁ q + charlierUvarovInner μ A p₂ q := by
  simp only [charlierUvarovInner_def, add_mul, map_add, eval_add]; ring

theorem charlierUvarovInner_C_mul_left (μ A c : ℝ) (p q : ℝ[X]) :
    charlierUvarovInner μ A (C c * p) q = c * charlierUvarovInner μ A p q := by
  simp only [charlierUvarovInner_def, eval_mul, eval_C]
  rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul]
  ring

/-- Endpoint Uvarov-modified Meixner inner product on `ℝ[X]`:
`⟨p, q⟩_{M,A} = ⟨p, q⟩_M + A p(0) q(0)`. -/
noncomputable def meixnerUvarovInner (γ μ A : ℝ) (p q : ℝ[X]) : ℝ :=
  meixnerInner γ μ p q + A * p.eval 0 * q.eval 0

/-- Definitional unfolding of `meixnerUvarovInner`. -/
theorem meixnerUvarovInner_def (γ μ A : ℝ) (p q : ℝ[X]) :
    meixnerUvarovInner γ μ A p q = meixnerInner γ μ p q + A * p.eval 0 * q.eval 0 := by rfl

@[simp] theorem meixnerUvarovInner_zero (γ μ : ℝ) (p q : ℝ[X]) :
    meixnerUvarovInner γ μ 0 p q = meixnerInner γ μ p q := by simp [meixnerUvarovInner_def]

theorem meixnerUvarovInner_symm (γ μ A : ℝ) (p q : ℝ[X]) :
    meixnerUvarovInner γ μ A p q = meixnerUvarovInner γ μ A q p := by
  simp only [meixnerUvarovInner_def, meixnerInner_symm γ μ p q]; ring

theorem meixnerUvarovInner_add_left {γ μ : ℝ} (hγ : 0 < γ) (hμ : |μ| < 1) (A : ℝ)
    (p₁ p₂ q : ℝ[X]) :
    meixnerUvarovInner γ μ A (p₁ + p₂) q =
      meixnerUvarovInner γ μ A p₁ q + meixnerUvarovInner γ μ A p₂ q := by
  simp only [meixnerUvarovInner_def, meixnerInner_add_left hγ hμ, eval_add]; ring

theorem meixnerUvarovInner_C_mul_left (γ μ A c : ℝ) (p q : ℝ[X]) :
    meixnerUvarovInner γ μ A (C c * p) q = c * meixnerUvarovInner γ μ A p q := by
  simp only [meixnerUvarovInner_def, meixnerInner_C_mul_left, eval_mul, eval_C]; ring

end UvarovInnerProducts

/-! ### Perturbation Coefficients -/

section PerturbationCoefficients

/-- Charlier endpoint Uvarov perturbation coefficient:
`D_n = A μ^n / (n! (1 + A K_{n-1}^C(0, 0)))`. -/
noncomputable def charlierUvarovCoeff (μ A : ℝ) (n : ℕ) : ℝ :=
  A * (μ ^ n /
    ((n.factorial : ℝ) *
      (1 + A * christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n 0 0)))

/-- Definitional unfolding of `charlierUvarovCoeff`. -/
theorem charlierUvarovCoeff_def (μ A : ℝ) (n : ℕ) :
    charlierUvarovCoeff μ A n =
      A * (μ ^ n /
        ((n.factorial : ℝ) *
          (1 + A * christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n 0 0))) := by
  rfl

@[simp] theorem charlierUvarovCoeff_zero (μ A : ℝ) : charlierUvarovCoeff μ A 0 = A := by
  simp [charlierUvarovCoeff_def]

@[simp] theorem charlierUvarovCoeff_eq_zero_of_A_zero (μ : ℝ) (n : ℕ) :
    charlierUvarovCoeff μ 0 n = 0 := by simp [charlierUvarovCoeff_def]

theorem charlierUvarovCoeff_nonneg {μ A : ℝ} (hμ : 0 ≤ μ) (hA : 0 ≤ A) (n : ℕ) :
    0 ≤ charlierUvarovCoeff μ A n := by
  rw [charlierUvarovCoeff_def]; have hK := charlierCDKernel_zero_zero_nonneg hμ n; positivity

/-- Meixner endpoint Uvarov perturbation coefficient:
`B_n = A μ^n (1 - μ)^{γ - 1} (γ)_n / (n! (1 + A K_{n-1}^M(0, 0)))`. -/
noncomputable def meixnerUvarovCoeff (γ μ A : ℝ) (n : ℕ) : ℝ :=
  A * (μ ^ n * (1 - μ) ^ (γ - 1) * (ascPochhammer ℝ n).eval γ /
    ((n.factorial : ℝ) *
      (1 + A * christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0)))

/-- Definitional unfolding of `meixnerUvarovCoeff`. -/
theorem meixnerUvarovCoeff_def (γ μ A : ℝ) (n : ℕ) :
    meixnerUvarovCoeff γ μ A n =
      A * (μ ^ n * (1 - μ) ^ (γ - 1) * (ascPochhammer ℝ n).eval γ /
        ((n.factorial : ℝ) *
          (1 + A * christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0))) := by
  rfl

@[simp] theorem meixnerUvarovCoeff_zero (γ μ A : ℝ) :
    meixnerUvarovCoeff γ μ A 0 = A * (1 - μ) ^ (γ - 1) := by
  simp [meixnerUvarovCoeff_def]

@[simp] theorem meixnerUvarovCoeff_eq_zero_of_A_zero (γ μ : ℝ) (n : ℕ) :
    meixnerUvarovCoeff γ μ 0 n = 0 := by simp [meixnerUvarovCoeff_def]

theorem meixnerUvarovCoeff_nonneg {γ μ A : ℝ} (hγ : 0 < γ) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hA : 0 ≤ A) (n : ℕ) : 0 ≤ meixnerUvarovCoeff γ μ A n := by
  rw [meixnerUvarovCoeff_def]
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ1
  have hpoch : 0 < (ascPochhammer ℝ n).eval γ := ascPochhammer_pos n γ hγ
  have hK := meixnerCDKernel_zero_zero_nonneg hγ hμ0 hμ1 n
  positivity

end PerturbationCoefficients

/-! ### Endpoint Uvarov-Modified Polynomials -/

section UvarovPolynomials

/-- Endpoint Uvarov-modified monic Charlier polynomial on `ℝ`:
`C_n^{μ,A}(X) = C_n^μ(X) + D_n ∇ C_n^μ(X)`. -/
noncomputable def uvarovCharlier (μ A : ℝ) (n : ℕ) : ℝ[X] :=
  monicCharlier μ n + C (charlierUvarovCoeff μ A n) * bwdDiffPoly (monicCharlier μ n)

/-- Definitional unfolding of `uvarovCharlier`. -/
theorem uvarovCharlier_def (μ A : ℝ) (n : ℕ) :
    uvarovCharlier μ A n =
      monicCharlier μ n + C (charlierUvarovCoeff μ A n) * bwdDiffPoly (monicCharlier μ n) := by
  rfl

/-- Complex-coefficient endpoint Uvarov-modified monic Charlier polynomial. -/
noncomputable def uvarovCharlierC (μ A : ℝ) (n : ℕ) : ℂ[X] :=
  (uvarovCharlier μ A n).map (algebraMap ℝ ℂ)

/-- Definitional unfolding of `uvarovCharlierC`. -/
theorem uvarovCharlierC_def (μ A : ℝ) (n : ℕ) :
    uvarovCharlierC μ A n = (uvarovCharlier μ A n).map (algebraMap ℝ ℂ) := by rfl

/-- Endpoint Uvarov-modified monic Meixner polynomial on `ℝ`:
`M_n^{γ,μ,A}(X) = M_n^{γ,μ}(X) + B_n ∇ M_n^{γ,μ}(X)`. -/
noncomputable def uvarovMeixner (γ μ A : ℝ) (n : ℕ) : ℝ[X] :=
  monicMeixner ℝ γ μ n + C (meixnerUvarovCoeff γ μ A n) * bwdDiffPoly (monicMeixner ℝ γ μ n)

/-- Definitional unfolding of `uvarovMeixner`. -/
theorem uvarovMeixner_def (γ μ A : ℝ) (n : ℕ) :
    uvarovMeixner γ μ A n =
      monicMeixner ℝ γ μ n +
        C (meixnerUvarovCoeff γ μ A n) * bwdDiffPoly (monicMeixner ℝ γ μ n) := by rfl

/-- Complex-coefficient endpoint Uvarov-modified monic Meixner polynomial. -/
noncomputable def uvarovMeixnerC (γ μ A : ℝ) (n : ℕ) : ℂ[X] :=
  (uvarovMeixner γ μ A n).map (algebraMap ℝ ℂ)

/-- Definitional unfolding of `uvarovMeixnerC`. -/
theorem uvarovMeixnerC_def (γ μ A : ℝ) (n : ℕ) :
    uvarovMeixnerC γ μ A n = (uvarovMeixner γ μ A n).map (algebraMap ℝ ℂ) := by rfl

@[simp] theorem uvarovCharlier_zero (μ A : ℝ) : uvarovCharlier μ A 0 = 1 := by
  rw [uvarovCharlier_def, monicCharlier_zero, bwdDiffPoly_def, one_comp, sub_self,
    mul_zero, add_zero]

@[simp] theorem uvarovCharlierC_zero (μ A : ℝ) : uvarovCharlierC μ A 0 = 1 := by
  simp [uvarovCharlierC_def]

@[simp] theorem uvarovMeixner_zero (γ μ A : ℝ) : uvarovMeixner γ μ A 0 = 1 := by
  rw [uvarovMeixner_def, monicMeixner_zero, bwdDiffPoly_def, one_comp, sub_self,
    mul_zero, add_zero]

@[simp] theorem uvarovMeixnerC_zero (γ μ A : ℝ) : uvarovMeixnerC γ μ A 0 = 1 := by
  simp [uvarovMeixnerC_def]

@[simp] theorem uvarovCharlier_A_zero (μ : ℝ) (n : ℕ) :
    uvarovCharlier μ 0 n = monicCharlier μ n := by simp [uvarovCharlier_def]

@[simp] theorem uvarovCharlierC_A_zero (μ : ℝ) (n : ℕ) :
    uvarovCharlierC μ 0 n = monicCharlier (μ : ℂ) n := by simp [uvarovCharlierC_def]

@[simp] theorem uvarovMeixner_A_zero (γ μ : ℝ) (n : ℕ) :
    uvarovMeixner γ μ 0 n = monicMeixner ℝ γ μ n := by simp [uvarovMeixner_def]

@[simp] theorem uvarovMeixnerC_A_zero (γ μ : ℝ) (n : ℕ) :
    uvarovMeixnerC γ μ 0 n = monicMeixner ℂ (γ : ℂ) (μ : ℂ) n := by simp [uvarovMeixnerC_def]

theorem monic_uvarovCharlier (μ A : ℝ) (n : ℕ) : (uvarovCharlier μ A n).Monic :=
  (add_C_mul_bwdDiffPoly_monic_and_natDegree (monic_monicCharlier μ n) _).1

@[simp] theorem natDegree_uvarovCharlier (μ A : ℝ) (n : ℕ) :
    (uvarovCharlier μ A n).natDegree = n :=
  ((add_C_mul_bwdDiffPoly_monic_and_natDegree (monic_monicCharlier μ n) _).2).trans
    (natDegree_monicCharlier μ n)

theorem monic_uvarovMeixner (γ μ A : ℝ) (n : ℕ) : (uvarovMeixner γ μ A n).Monic :=
  (add_C_mul_bwdDiffPoly_monic_and_natDegree (monic_monicMeixner ℝ γ μ n) _).1

@[simp] theorem natDegree_uvarovMeixner (γ μ A : ℝ) (n : ℕ) :
    (uvarovMeixner γ μ A n).natDegree = n :=
  ((add_C_mul_bwdDiffPoly_monic_and_natDegree (monic_monicMeixner ℝ γ μ n) _).2).trans
    (natDegree_monicMeixner ℝ γ μ n)

theorem eval_uvarovCharlier_ofReal (μ A x : ℝ) (n : ℕ) :
    (((uvarovCharlier μ A n).eval x : ℝ) : ℂ) = (uvarovCharlierC μ A n).eval (x : ℂ) := by
  have h := congrArg (eval (x : ℂ)) (uvarovCharlierC_def μ A n)
  rw [show (x : ℂ) = algebraMap ℝ ℂ x from rfl, eval_map_apply, Complex.coe_algebraMap] at h
  exact h.symm

theorem eval_uvarovMeixner_ofReal (γ μ A x : ℝ) (n : ℕ) :
    (((uvarovMeixner γ μ A n).eval x : ℝ) : ℂ) = (uvarovMeixnerC γ μ A n).eval (x : ℂ) := by
  have h := congrArg (eval (x : ℂ)) (uvarovMeixnerC_def γ μ A n)
  rw [show (x : ℂ) = algebraMap ℝ ℂ x from rfl, eval_map_apply, Complex.coe_algebraMap] at h
  exact h.symm

theorem uvarovCharlierC_eq_add_bwdDiff (μ A : ℝ) (n : ℕ) :
    uvarovCharlierC μ A n =
      monicCharlier (μ : ℂ) n +
        C (charlierUvarovCoeff μ A n : ℂ) * bwdDiffPoly (monicCharlier (μ : ℂ) n) := by
  rw [uvarovCharlierC_def, uvarovCharlier_def, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_C, map_bwdDiffPoly, map_monicCharlier]; rfl

theorem uvarovMeixnerC_eq_add_bwdDiff (γ μ A : ℝ) (n : ℕ) :
    uvarovMeixnerC γ μ A n =
      monicMeixner ℂ (γ : ℂ) (μ : ℂ) n +
        C (meixnerUvarovCoeff γ μ A n : ℂ) * bwdDiffPoly (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n) := by
  rw [uvarovMeixnerC_def, uvarovMeixner_def, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_C, map_bwdDiffPoly, map_monicMeixner]; rfl

theorem eval_uvarovCharlierC_eq_add_bwdDiff (μ A : ℝ) (n : ℕ) (z : ℂ) :
    (uvarovCharlierC μ A n).eval z =
      (monicCharlier (μ : ℂ) n).eval z +
        (charlierUvarovCoeff μ A n : ℂ) *
          backwardDiff (1 : ℂ) (fun t ↦ (monicCharlier (μ : ℂ) n).eval t) z := by
  simp [uvarovCharlierC_eq_add_bwdDiff]

theorem eval_uvarovMeixnerC_eq_add_bwdDiff (γ μ A : ℝ) (n : ℕ) (z : ℂ) :
    (uvarovMeixnerC γ μ A n).eval z =
      (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n).eval z +
        (meixnerUvarovCoeff γ μ A n : ℂ) *
          backwardDiff (1 : ℂ) (fun t ↦ (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n).eval t) z := by
  simp [uvarovMeixnerC_eq_add_bwdDiff]

end UvarovPolynomials

/-! ### Rank-One Christoffel--Darboux Kernel Identities -/

section RankOneKernel

private lemma charlierUvarovCoeff_mul_backwardDiff {μ A : ℝ} (hμ : 0 < μ) (hA : 0 ≤ A) (n : ℕ)
    (x : ℝ) :
    charlierUvarovCoeff μ A n * backwardDiff (1 : ℝ) (fun t ↦ (monicCharlier μ n).eval t) x =
      -(A *
        ((monicCharlier μ n).eval 0 /
          (1 + A * christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n 0 0)) *
        christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n x 0) := by
  cases n with
  | zero => simp
  | succ N =>
    rw [christoffelDarbouxKernel_monicCharlier_zero_right hμ.ne' (Nat.succ_pos N) x,
      Nat.succ_sub_one, charlierUvarovCoeff_def, eval_monicCharlier_zero]
    have hK_nonneg := charlierCDKernel_zero_zero_nonneg hμ.le (N + 1)
    have hden :
        1 + A * christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) (N + 1) 0 0 ≠ 0 := by
      positivity
    have hfac : (((N + 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (N + 1).factorial_ne_zero
    have hsign : (-1 : ℝ) ^ N * (-1 : ℝ) ^ N = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [neg_eq_neg_one_mul μ, mul_pow, pow_succ (-1 : ℝ) N]
    rw [Nat.succ_eq_add_one]
    have hlhs :
        A * (μ ^ (N + 1) /
              (((N + 1).factorial : ℝ) *
                (1 + A *
                  christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) (N + 1) 0 0))) *
            backwardDiff (1 : ℝ) (fun t ↦ (monicCharlier μ (N + 1)).eval t) x =
          (-1 : ℝ) ^ N * (-1 : ℝ) ^ N *
            (A * (μ ^ (N + 1) /
                  (((N + 1).factorial : ℝ) *
                    (1 + A *
                      christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) (N + 1) 0 0))) *
                backwardDiff (1 : ℝ) (fun t ↦ (monicCharlier μ (N + 1)).eval t) x) := by
      rw [hsign, one_mul]
    rw [hlhs]
    field_simp [hden, hfac]

/-- Origin value of the endpoint Uvarov-modified Charlier polynomial:
`C_n^{μ,A}(0) = C_n^μ(0) / (1 + A K_{n-1}^C(0, 0))`. -/
theorem eval_zero_uvarovCharlier {μ A : ℝ} (hμ : 0 < μ) (hA : 0 ≤ A) (n : ℕ) :
    (uvarovCharlier μ A n).eval 0 =
      (monicCharlier μ n).eval 0 /
        (1 + A * christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n 0 0) := by
  have hK_nonneg := charlierCDKernel_zero_zero_nonneg hμ.le n
  have hden :
      1 + A * christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n 0 0 ≠ 0 := by
    positivity
  simp only [uvarovCharlier_def, eval_add, eval_mul, eval_C, eval_bwdDiffPoly]
  rw [charlierUvarovCoeff_mul_backwardDiff hμ hA n 0]
  field_simp [hden]; ring

/-- Rank-one Christoffel--Darboux connection formula for Charlier polynomials:
`C_n^{μ,A}(x) = C_n^μ(x) - A C_n^{μ,A}(0) K_{n-1}^C(x, 0)`. -/
theorem eval_uvarovCharlier_eq_sub_kernel {μ A : ℝ} (hμ : 0 < μ) (hA : 0 ≤ A) (n : ℕ) (x : ℝ) :
    (uvarovCharlier μ A n).eval x =
      (monicCharlier μ n).eval x -
        A * (uvarovCharlier μ A n).eval 0 *
          christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n x 0 := by
  rw [eval_zero_uvarovCharlier hμ hA n]
  simp only [uvarovCharlier_def, eval_add, eval_mul, eval_C, eval_bwdDiffPoly]
  rw [charlierUvarovCoeff_mul_backwardDiff hμ hA n x]; ring

private lemma meixnerUvarovCoeff_mul_backwardDiff {γ μ A : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hA : 0 ≤ A) (n : ℕ) (x : ℝ) :
    meixnerUvarovCoeff γ μ A n * backwardDiff (1 : ℝ) (fun t ↦ (monicMeixner ℝ γ μ n).eval t) x =
      -(A *
        ((monicMeixner ℝ γ μ n).eval 0 /
          (1 + A * christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0)) *
        christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n x 0) := by
  cases n with
  | zero => simp
  | succ N =>
    have h1m : 0 < 1 - μ := sub_pos.mpr hμ1
    have hm1_ne : μ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hμ1)
    rw [christoffelDarbouxKernel_monicMeixner_zero_right hγ hμ0 hμ1 (Nat.succ_pos N) x,
      Nat.succ_sub_one, meixnerUvarovCoeff_def, eval_zero_monicMeixner]
    have hK_nonneg := meixnerCDKernel_zero_zero_nonneg hγ hμ0.le hμ1 (N + 1)
    have hden :
        1 + A *
          christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) (N + 1) 0 0 ≠ 0 := by
      positivity
    have hfac : (((N + 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (N + 1).factorial_ne_zero
    have hsign : (-1 : ℝ) ^ N * (-1 : ℝ) ^ N = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hrpow_split : (1 - μ) ^ (((N + 1 : ℕ) : ℝ) + γ - 1) =
        (1 - μ) ^ (N + 1) * (1 - μ) ^ (γ - 1) := by
      rw [← Real.rpow_natCast (1 - μ) (N + 1), ← Real.rpow_add h1m]; congr 1; ring
    have hfrac_pow : (μ / (μ - 1)) ^ (N + 1) =
        (-1 : ℝ) ^ (N + 1) * μ ^ (N + 1) / (1 - μ) ^ (N + 1) := by
      rw [show μ / (μ - 1) = (-1 : ℝ) * μ / (1 - μ) by field_simp [hm1_ne, h1m.ne']; ring,
        div_pow, mul_pow]
    rw [hrpow_split, hfrac_pow, pow_succ (-1 : ℝ) N]
    have hp1 : (1 - μ) ^ (N + 1) ≠ 0 := pow_ne_zero _ h1m.ne'
    rw [Nat.succ_eq_add_one]
    have hlhs :
        A * (μ ^ (N + 1) * (1 - μ) ^ (γ - 1) * (ascPochhammer ℝ (N + 1)).eval γ /
              (((N + 1).factorial : ℝ) *
                (1 + A *
                  christoffelDarbouxKernel (monicMeixner ℝ γ μ)
                    (meixnerNormSq γ μ) (N + 1) 0 0))) *
            backwardDiff (1 : ℝ) (fun t ↦ (monicMeixner ℝ γ μ (N + 1)).eval t) x =
          (-1 : ℝ) ^ N * (-1 : ℝ) ^ N *
            (A * (μ ^ (N + 1) * (1 - μ) ^ (γ - 1) * (ascPochhammer ℝ (N + 1)).eval γ /
                  (((N + 1).factorial : ℝ) *
                    (1 + A *
                      christoffelDarbouxKernel (monicMeixner ℝ γ μ)
                        (meixnerNormSq γ μ) (N + 1) 0 0))) *
                backwardDiff (1 : ℝ) (fun t ↦ (monicMeixner ℝ γ μ (N + 1)).eval t) x) := by
      rw [hsign, one_mul]
    rw [hlhs]
    field_simp [hden, hfac, hp1]

/-- Origin value of the endpoint Uvarov-modified Meixner polynomial:
`M_n^{γ,μ,A}(0) = M_n^{γ,μ}(0) / (1 + A K_{n-1}^M(0, 0))`. -/
theorem eval_zero_uvarovMeixner {γ μ A : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hA : 0 ≤ A) (n : ℕ) :
    (uvarovMeixner γ μ A n).eval 0 =
      (monicMeixner ℝ γ μ n).eval 0 /
        (1 + A * christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0) := by
  have hK_nonneg := meixnerCDKernel_zero_zero_nonneg hγ hμ0.le hμ1 n
  have hden :
      1 + A * christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0 ≠ 0 := by
    positivity
  simp only [uvarovMeixner_def, eval_add, eval_mul, eval_C, eval_bwdDiffPoly]
  rw [meixnerUvarovCoeff_mul_backwardDiff hγ hμ0 hμ1 hA n 0]
  field_simp [hden]; ring

/-- Rank-one Christoffel--Darboux connection formula for Meixner polynomials:
`M_n^{γ,μ,A}(x) = M_n^{γ,μ}(x) - A M_n^{γ,μ,A}(0) K_{n-1}^M(x, 0)`. -/
theorem eval_uvarovMeixner_eq_sub_kernel {γ μ A : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hA : 0 ≤ A) (n : ℕ) (x : ℝ) :
    (uvarovMeixner γ μ A n).eval x =
      (monicMeixner ℝ γ μ n).eval x -
        A * (uvarovMeixner γ μ A n).eval 0 *
          christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n x 0 := by
  rw [eval_zero_uvarovMeixner hγ hμ0 hμ1 hA n]
  simp only [uvarovMeixner_def, eval_add, eval_mul, eval_C, eval_bwdDiffPoly]
  rw [meixnerUvarovCoeff_mul_backwardDiff hγ hμ0 hμ1 hA n x]; ring

end RankOneKernel

/-! ### Uvarov Orthogonality -/

section UvarovOrthogonality

private lemma uvarovCharlier_eq_sub_sum {μ A : ℝ} (hμ : 0 < μ) (hA : 0 ≤ A) (n : ℕ) :
    uvarovCharlier μ A n =
      monicCharlier μ n - C (A * (uvarovCharlier μ A n).eval 0) *
        ∑ k ∈ range n, C ((monicCharlier μ k).eval 0 / charlierNormSq μ k) *
          monicCharlier μ k := by
  refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
    (f := (Nat.cast : ℕ → ℝ)) Nat.cast_injective fun m ↦ ?_)
  simp only [Set.mem_ofPred_eq, eval_sub, eval_mul, eval_C, eval_finsetSum]
  rw [eval_uvarovCharlier_eq_sub_kernel hμ hA n (m : ℝ), christoffelDarbouxKernel_def,
    Finset.mul_sum, Finset.mul_sum]
  congr 1; exact sum_congr rfl fun k _ ↦ by ring

/-- Orthogonality of distinct endpoint Uvarov-modified Charlier polynomials under
`charlierUvarovInner`. -/
theorem charlierUvarovInner_uvarovCharlier_of_ne {μ A : ℝ} (hμ : 0 < μ) (hA : 0 ≤ A)
    {n m : ℕ} (hnm : n ≠ m) :
    charlierUvarovInner μ A (uvarovCharlier μ A n) (uvarovCharlier μ A m) = 0 :=
  (uvarov_orthog_of_inner (fun p q ↦ poissonFunctional ℝ μ (p * q))
    (fun p q ↦ by rw [mul_comm])
    (fun p₁ p₂ q ↦ by rw [add_mul, map_add])
    (fun c p q ↦ by rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul])
    A (monicCharlier μ) (charlierNormSq μ)
    (fun k ↦ (charlierNormSq_pos hμ k).ne') (poissonFunctional_monicCharlier_mul μ)
    (uvarovCharlier μ A) (uvarovCharlier_eq_sub_sum hμ hA)).1 n m hnm

/-- Squared Uvarov norm of `C_n^{μ,A}`:
`⟨C_n^{μ,A}, C_n^{μ,A}⟩_{C,A} = d_n^2 + A (C_n^μ(0))^2 / (1 + A K_{n-1}^C(0, 0))`. -/
theorem charlierUvarovInner_uvarovCharlier_self {μ A : ℝ} (hμ : 0 < μ) (hA : 0 ≤ A) (n : ℕ) :
    charlierUvarovInner μ A (uvarovCharlier μ A n) (uvarovCharlier μ A n) =
      charlierNormSq μ n + A * ((monicCharlier μ n).eval 0) ^ 2 /
        (1 + A * christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n 0 0) := by
  have h := (uvarov_orthog_of_inner (fun p q ↦ poissonFunctional ℝ μ (p * q))
    (fun p q ↦ by rw [mul_comm])
    (fun p₁ p₂ q ↦ by rw [add_mul, map_add])
    (fun c p q ↦ by rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul])
    A (monicCharlier μ) (charlierNormSq μ) (fun k ↦ (charlierNormSq_pos hμ k).ne')
    (poissonFunctional_monicCharlier_mul μ)
    (uvarovCharlier μ A) (uvarovCharlier_eq_sub_sum hμ hA)).2 n
  rw [charlierUvarovInner_def, h, eval_zero_uvarovCharlier hμ hA n]; ring

private lemma uvarovMeixner_eq_sub_sum {γ μ A : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hA : 0 ≤ A) (n : ℕ) :
    uvarovMeixner γ μ A n =
      monicMeixner ℝ γ μ n - C (A * (uvarovMeixner γ μ A n).eval 0) *
        ∑ k ∈ range n, C ((monicMeixner ℝ γ μ k).eval 0 / meixnerNormSq γ μ k) *
          monicMeixner ℝ γ μ k := by
  refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
    (f := (Nat.cast : ℕ → ℝ)) Nat.cast_injective fun m ↦ ?_)
  simp only [Set.mem_ofPred_eq, eval_sub, eval_mul, eval_C, eval_finsetSum]
  rw [eval_uvarovMeixner_eq_sub_kernel hγ hμ0 hμ1 hA n (m : ℝ), christoffelDarbouxKernel_def,
    Finset.mul_sum, Finset.mul_sum]
  congr 1; exact sum_congr rfl fun k _ ↦ by ring

/-- Orthogonality of distinct endpoint Uvarov-modified Meixner polynomials under
`meixnerUvarovInner`. -/
theorem meixnerUvarovInner_uvarovMeixner_of_ne {γ μ A : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hA : 0 ≤ A) {n m : ℕ} (hnm : n ≠ m) :
    meixnerUvarovInner γ μ A (uvarovMeixner γ μ A n) (uvarovMeixner γ μ A m) = 0 := by
  have hμabs : |μ| < 1 := abs_lt.mpr ⟨by linarith, hμ1⟩
  exact (uvarov_orthog_of_inner (meixnerInner γ μ) (meixnerInner_symm γ μ)
    (meixnerInner_add_left hγ hμabs) (meixnerInner_C_mul_left γ μ) A (monicMeixner ℝ γ μ)
    (meixnerNormSq γ μ) (fun k ↦ (meixnerNormSq_pos hγ hμ0 hμ1 k).ne')
    (meixnerInner_monicMeixner hγ hμabs) (uvarovMeixner γ μ A)
    (uvarovMeixner_eq_sub_sum hγ hμ0 hμ1 hA)).1 n m hnm

/-- Squared Uvarov norm of `M_n^{γ,μ,A}`:
`⟨M_n^{γ,μ,A}, M_n^{γ,μ,A}⟩_{M,A} = d_n^2 + A (M_n^{γ,μ}(0))^2 / (1 + A K_{n-1}^M(0, 0))`. -/
theorem meixnerUvarovInner_uvarovMeixner_self {γ μ A : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hA : 0 ≤ A) (n : ℕ) :
    meixnerUvarovInner γ μ A (uvarovMeixner γ μ A n) (uvarovMeixner γ μ A n) =
      meixnerNormSq γ μ n + A * ((monicMeixner ℝ γ μ n).eval 0) ^ 2 /
        (1 + A * christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0) := by
  have hμabs : |μ| < 1 := abs_lt.mpr ⟨by linarith, hμ1⟩
  have h := (uvarov_orthog_of_inner (meixnerInner γ μ) (meixnerInner_symm γ μ)
    (meixnerInner_add_left hγ hμabs) (meixnerInner_C_mul_left γ μ) A (monicMeixner ℝ γ μ)
    (meixnerNormSq γ μ) (fun k ↦ (meixnerNormSq_pos hγ hμ0 hμ1 k).ne')
    (meixnerInner_monicMeixner hγ hμabs) (uvarovMeixner γ μ A)
    (uvarovMeixner_eq_sub_sum hγ hμ0 hμ1 hA)).2 n
  rw [meixnerUvarovInner_def, h, eval_zero_uvarovMeixner hγ hμ0 hμ1 hA n]; ring

end UvarovOrthogonality

/-! ### Asymptotics and Super-Algebraic Decay of `D_n` and `B_n` (Lemma 2.6) -/

section CoefficientDecay

private lemma exists_pochhammer_div_factorial_le_two_mul {γ : ℝ} (hγ : 0 < γ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      1 ≤ n ∧
        (ascPochhammer ℝ n).eval γ / (n.factorial : ℝ) ≤
          2 * ((n : ℝ) ^ (γ - 1) / Real.Gamma γ) := by
  obtain ⟨N₁, C₁, _, hpoch⟩ := exists_abs_ascPochhammer_div_factorial_div_rpow_sub_one_le hγ
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (max 1 (max (N₁ : ℝ) C₁))
  refine ⟨N₂, fun n hn ↦ ?_⟩
  have hn_ge : max 1 (max (N₁ : ℝ) C₁) ≤ (n : ℝ) := hN₂.trans (Nat.cast_le.mpr hn)
  have hn1 : 1 ≤ n := by exact_mod_cast ((le_max_left _ _).trans hn_ge)
  have hnN₁ : N₁ ≤ n := by exact_mod_cast (((le_max_left _ _).trans (le_max_right _ _)).trans hn_ge)
  have hnC₁ : C₁ ≤ (n : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hqn_pos : 0 < (n : ℝ) ^ (γ - 1) / Real.Gamma γ :=
    div_pos (Real.rpow_pos_of_pos hn_pos _) (Real.Gamma_pos_of_pos hγ)
  have := (abs_le.mp (hpoch n hnN₁)).2
  have := (div_le_one hn_pos).mpr hnC₁
  exact ⟨hn1, (div_le_iff₀ hqn_pos).mp (by linarith)⟩

/-- **Lemma 2.6 (Charlier asymptotic)**: for `μ > 0` and `A > 0`,
`D_n = (A / (1 + A e^μ)) (μ^n / n!) (1 + O(μ^n / n!))`. -/
theorem exists_abs_charlierUvarovCoeff_div_sub_one_le {μ A : ℝ} (hμ : 0 < μ) (hA : 0 < A) :
    ∃ C > 0, ∀ n : ℕ,
      |charlierUvarovCoeff μ A n / (A / (1 + A * Real.exp μ) * (μ ^ n / (n.factorial : ℝ))) - 1| ≤
        C * (μ ^ n / (n.factorial : ℝ)) := by
  refine ⟨A * Real.exp μ, by positivity, fun n ↦ ?_⟩
  have hE : 0 < Real.exp μ := Real.exp_pos μ
  have ha : 0 < μ ^ n / (n.factorial : ℝ) := by positivity
  have hK_nonneg :
      0 ≤ christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n 0 0 :=
    charlierCDKernel_zero_zero_nonneg hμ.le n
  have h1AK :
      1 ≤ 1 + A * christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n 0 0 := by
    linarith [mul_nonneg hA.le hK_nonneg]
  have h1AK_pos :
      0 < 1 + A * christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n 0 0 := by
    linarith
  have htail : Real.exp μ - christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n 0 0 =
      ∑' k : ℕ, μ ^ (n + k) / ((n + k).factorial : ℝ) := by
    have hsum := hasSum_charlier_origin_series μ
    rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add n,
      christoffelDarbouxKernel_monicCharlier_zero_zero hμ.ne', add_sub_cancel_left]
    refine tsum_congr fun k ↦ ?_
    rw [add_comm k n]
  have htail_nonneg :
      0 ≤ Real.exp μ - christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n 0 0 := by
    rw [htail]; exact tsum_nonneg fun _ ↦ by positivity
  have htail_le :
      Real.exp μ - christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n 0 0 ≤
        (μ ^ n / (n.factorial : ℝ)) * Real.exp μ := by
    rw [htail, ← (hasSum_charlier_origin_series μ).tsum_eq, ← tsum_mul_left]
    have hbound : ∀ k : ℕ, μ ^ (n + k) / ((n + k).factorial : ℝ) ≤
        (μ ^ n / (n.factorial : ℝ)) * (μ ^ k / (k.factorial : ℝ)) := fun k ↦ by
      have hfacN : n.factorial * k.factorial ≤ (n + k).factorial := by
        have hpos : 1 ≤ (n + k).choose n := Nat.choose_pos (Nat.le_add_right n k)
        have hmul := Nat.mul_le_mul_right (n.factorial * k.factorial) hpos
        have hid : (n + k).choose n * (n.factorial * k.factorial) = (n + k).factorial := by
          simpa [Nat.add_sub_cancel_left, mul_assoc] using
            Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n k)
        simpa [one_mul] using hmul.trans_eq hid
      have hfac : (n.factorial : ℝ) * (k.factorial : ℝ) ≤ ((n + k).factorial : ℝ) := by
        exact_mod_cast hfacN
      rw [pow_add, div_mul_div_comm]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    have hg : Summable (fun k : ℕ ↦
        (μ ^ n / (n.factorial : ℝ)) * (μ ^ k / (k.factorial : ℝ))) :=
      (hasSum_charlier_origin_series μ).summable.mul_left _
    have hf : Summable (fun k : ℕ ↦ μ ^ (n + k) / ((n + k).factorial : ℝ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound hg
    exact hf.tsum_le_tsum hbound hg
  have hratio :
      charlierUvarovCoeff μ A n / (A / (1 + A * Real.exp μ) * (μ ^ n / (n.factorial : ℝ))) - 1 =
        A * (Real.exp μ - christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n 0 0) /
          (1 + A * christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n 0 0) := by
    rw [charlierUvarovCoeff_def]
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [hA.ne', (by positivity : 1 + A * Real.exp μ ≠ 0), h1AK_pos.ne', ha.ne', hnf]; ring
  rw [hratio, abs_of_nonneg (div_nonneg (mul_nonneg hA.le htail_nonneg) h1AK_pos.le)]
  calc
    A * (Real.exp μ - christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n 0 0) /
          (1 + A * christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n 0 0)
        ≤ A * (Real.exp μ -
            christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n 0 0) / 1 :=
          div_le_div_of_nonneg_left (mul_nonneg hA.le htail_nonneg) zero_lt_one h1AK
    _ ≤ A * ((μ ^ n / (n.factorial : ℝ)) * Real.exp μ) := by
          rw [div_one]; exact mul_le_mul_of_nonneg_left htail_le hA.le
    _ = A * Real.exp μ * (μ ^ n / (n.factorial : ℝ)) := by ring

/-- **Lemma 2.6 (Meixner asymptotic)**: for `γ > 0`, `0 < μ < 1`, and `A > 0`,
`B_n = (A (1 - μ)^{γ - 1} / ((1 + A) Γ(γ))) μ^n n^{γ - 1} (1 + O(n^{-1}))`. -/
theorem exists_abs_meixnerUvarovCoeff_div_sub_one_le {γ μ A : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hA : 0 < A) :
    ∃ N₀ : ℕ, ∃ C > 0, ∀ n ≥ N₀,
      |meixnerUvarovCoeff γ μ A n /
          (A * (1 - μ) ^ (γ - 1) / ((1 + A) * Real.Gamma γ) * (μ ^ n * (n : ℝ) ^ (γ - 1))) - 1| ≤
        C / (n : ℝ) := by
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ1
  have hμabs : |μ| < 1 := abs_lt.mpr ⟨by linarith, hμ1⟩
  obtain ⟨N₁, C₁, _, hpoch⟩ := exists_abs_ascPochhammer_div_factorial_div_rpow_sub_one_le hγ
  set r : ℝ := (1 + μ) / 2
  have hr0 : 0 < r := by simp only [r]; linarith
  have hr1 : r < 1 := by simp only [r]; linarith
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (γ / (r / μ - 1))
  let w : ℕ → ℝ := fun m ↦ (ascPochhammer ℝ m).eval γ * μ ^ m / (m.factorial : ℝ)
  have hw_step : ∀ m ≥ M₀, w (m + 1) ≤ r * w m := by
    intro m hm
    have hrm : 0 < r / μ - 1 := sub_pos.mpr ((one_lt_div hμ0).mpr (by simp only [r]; linarith))
    have h1 : γ ≤ (r / μ - 1) * (m : ℝ) := by
      rw [mul_comm]
      exact (div_le_iff₀ hrm).mp (hM₀.trans (Nat.cast_le.mpr hm))
    have h2 : γ + (m : ℝ) ≤ (r / μ) * ((m + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hratio_m : ((γ + (m : ℝ)) / ((m + 1 : ℕ) : ℝ)) * μ ≤ r :=
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 (by positivity)) hμ0.le).trans_eq
        (by field_simp [hm1, hμ0.ne'])
    simp only [w, ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast,
      Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have heq : (ascPochhammer ℝ m).eval γ * (γ + (m : ℝ)) * (μ ^ m * μ) /
        (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) =
        (((γ + (m : ℝ)) / ((m + 1 : ℕ) : ℝ)) * μ) *
          ((ascPochhammer ℝ m).eval γ * μ ^ m / (m.factorial : ℝ)) := by field_simp [hmf, hm1]
    rw [heq]
    exact mul_le_mul_of_nonneg_right hratio_m (by have := ascPochhammer_pos m γ hγ; positivity)
  have hw_geom : ∀ j : ℕ, w (M₀ + j) ≤ w M₀ * r ^ j := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, pow_succ']
      exact (hw_step (M₀ + j) (Nat.le_add_right M₀ j)).trans
        ((mul_le_mul_of_nonneg_left ih hr0.le).trans_eq (by ring))
  set C₂ : ℝ := A * (1 - μ) ^ γ * (w M₀ / (1 - r)) * (r⁻¹ ^ M₀ * (r⁻¹ - 1)⁻¹)
  have hC₂ : 0 ≤ C₂ := by
    have : 0 < 1 - r := sub_pos.mpr hr1
    have : 0 < r⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hr0).mpr hr1)
    have : 0 ≤ w M₀ := by have := ascPochhammer_pos M₀ γ hγ; simp only [w]; positivity
    positivity
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (max 1 (max (N₁ : ℝ) (max (M₀ : ℝ) C₁)))
  refine ⟨N₂, C₁ + 2 * C₂ + 1, by positivity, fun n hn ↦ ?_⟩
  have hn_ge : max 1 (max (N₁ : ℝ) (max (M₀ : ℝ) C₁)) ≤ (n : ℝ) := hN₂.trans (Nat.cast_le.mpr hn)
  have hn1 : 1 ≤ n := by exact_mod_cast ((le_max_left _ _).trans hn_ge)
  have hnN₁ : N₁ ≤ n := by exact_mod_cast (((le_max_left _ _).trans (le_max_right _ _)).trans hn_ge)
  have hnM₀ : M₀ ≤ n := by
    exact_mod_cast ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      hn_ge)
  have hnC₁ : C₁ ≤ (n : ℝ) :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set p_n : ℝ := (ascPochhammer ℝ n).eval γ / (n.factorial : ℝ)
  set q_n : ℝ := (n : ℝ) ^ (γ - 1) / Real.Gamma γ
  have hp_bound : |p_n / q_n - 1| ≤ C₁ / (n : ℝ) := hpoch n hnN₁
  have hp_le_two : |p_n / q_n| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (p_n / q_n) 1
    have := (div_le_one hn_pos).mpr hnC₁
    linarith
  have hK_nonneg :
      0 ≤ christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0 :=
    meixnerCDKernel_zero_zero_nonneg hγ hμ0.le hμ1 n
  have h1AK :
      1 ≤ 1 + A * christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0 := by
    linarith [mul_nonneg hA.le hK_nonneg]
  have h1AK_pos :
      0 < 1 + A * christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0 := by
    linarith
  have htail :
      1 - christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0 =
        (1 - μ) ^ γ * ∑' k : ℕ, w (n + k) := by
    have hsum := hasSum_meixner_origin_series (γ := γ) hμabs
    have htot : (1 - μ) ^ γ * ∑' m : ℕ, w m = 1 := by
      rw [hsum.tsum_eq, ← Real.rpow_add h1m, add_neg_cancel, Real.rpow_zero]
    have hsplit : ∑' m : ℕ, w m = (∑ m ∈ range n, w m) + ∑' k : ℕ, w (n + k) := by
      have h := (hsum.summable.sum_add_tsum_nat_add n).symm
      simpa only [w, add_comm n] using h
    have hker :
        christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0 =
          (1 - μ) ^ γ * ∑ m ∈ range n, w m :=
      christoffelDarbouxKernel_monicMeixner_zero_zero hγ hμ0 hμ1 n
    calc
      1 - christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0
          = (1 - μ) ^ γ * ∑' m : ℕ, w m - (1 - μ) ^ γ * ∑ m ∈ range n, w m := by
            rw [htot, hker]
      _ = (1 - μ) ^ γ * ((∑ m ∈ range n, w m) + ∑' k : ℕ, w (n + k)) -
            (1 - μ) ^ γ * ∑ m ∈ range n, w m := by rw [hsplit]
      _ = (1 - μ) ^ γ * ∑' k : ℕ, w (n + k) := by ring
  have htail_nonneg :
      0 ≤ 1 - christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0 := by
    rw [htail]; refine mul_nonneg (Real.rpow_nonneg h1m.le _) (tsum_nonneg fun k ↦ ?_)
    have := ascPochhammer_pos (n + k) γ hγ; simp only [w]; positivity
  have htail_le :
      1 - christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0 ≤
        (1 - μ) ^ γ * (w M₀ / (1 - r)) * r ^ (n - M₀) := by
    rw [htail]
    have hgeom : HasSum (fun k : ℕ ↦ (w M₀ * r ^ (n - M₀)) * r ^ k)
        ((w M₀ * r ^ (n - M₀)) * (1 - r)⁻¹) :=
      (hasSum_geometric_of_lt_one hr0.le hr1).mul_left _
    have hbound : ∀ k : ℕ, w (n + k) ≤ (w M₀ * r ^ (n - M₀)) * r ^ k := fun k ↦ by
      have hidx : n + k = M₀ + (n - M₀ + k) := by omega
      rw [hidx]; exact (hw_geom (n - M₀ + k)).trans_eq (by ring)
    have hf : Summable (fun k : ℕ ↦ w (n + k)) :=
      Summable.of_nonneg_of_le (fun k ↦ by
        have := ascPochhammer_pos (n + k) γ hγ; simp only [w]; positivity) hbound hgeom.summable
    have htsum_le : ∑' k : ℕ, w (n + k) ≤ (w M₀ * r ^ (n - M₀)) * (1 - r)⁻¹ := by
      rw [← hgeom.tsum_eq]
      exact hf.tsum_le_tsum hbound hgeom.summable
    exact (mul_le_mul_of_nonneg_left htsum_le (Real.rpow_nonneg h1m.le _)).trans_eq
      (by rw [div_eq_mul_inv]; ring)
  have hr_sub : r ^ (n - M₀) ≤ r⁻¹ ^ M₀ * (r⁻¹ - 1)⁻¹ / (n : ℝ) := by
    have hpow : r ^ n = r ^ (n - M₀) * r ^ M₀ := by rw [← pow_add, Nat.sub_add_cancel hnM₀]
    have h1 : r ^ (n - M₀) = r⁻¹ ^ M₀ * r ^ n := by
      rw [hpow, inv_pow]; field_simp [pow_ne_zero M₀ hr0.ne']
    rw [h1, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hn_pos).mpr
      ((mul_comm (n : ℝ) (r ^ n)).symm ▸ natCast_mul_rpow_le_inv hr0 hr1 hn1)) (by positivity)
  have hker_term :
      |A * (1 - christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0) /
          (1 + A * christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0)| ≤
        C₂ / (n : ℝ) := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hA.le htail_nonneg) h1AK_pos.le)]
    calc
      A * (1 - christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0) /
            (1 + A * christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0)
          ≤ A * (1 -
              christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0) / 1 :=
            div_le_div_of_nonneg_left (mul_nonneg hA.le htail_nonneg) zero_lt_one h1AK
      _ ≤ A * ((1 - μ) ^ γ * (w M₀ / (1 - r)) * (r⁻¹ ^ M₀ * (r⁻¹ - 1)⁻¹ / (n : ℝ))) := by
            rw [div_one]; refine mul_le_mul_of_nonneg_left (htail_le.trans ?_) hA.le
            exact mul_le_mul_of_nonneg_left hr_sub (by
              have := ascPochhammer_pos M₀ γ hγ; simp only [w]
              have : 0 < 1 - r := sub_pos.mpr hr1; positivity)
      _ = C₂ / (n : ℝ) := by simp only [C₂]; ring
  have hratio :
      meixnerUvarovCoeff γ μ A n /
          (A * (1 - μ) ^ (γ - 1) / ((1 + A) * Real.Gamma γ) * (μ ^ n * (n : ℝ) ^ (γ - 1))) - 1 =
        (p_n / q_n - 1) +
          (p_n / q_n) *
            (A * (1 - christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0) /
              (1 + A *
                christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0)) := by
    rw [meixnerUvarovCoeff_def]; simp only [p_n, q_n]
    have h1mγ : (1 - μ) ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos h1m _).ne'
    have hμn : μ ^ n ≠ 0 := pow_ne_zero n hμ0.ne'
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hG : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
    have hnr : (n : ℝ) ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [hA.ne', h1mγ, hμn, hnf, hG, hnr, (by linarith : 1 + A ≠ 0), h1AK_pos.ne']; ring
  rw [hratio]
  calc
    |(p_n / q_n - 1) +
        (p_n / q_n) *
          (A * (1 - christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0) /
            (1 + A * christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0))|
        ≤ |p_n / q_n - 1| +
            |p_n / q_n| *
              |A * (1 - christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0) /
                (1 + A *
                  christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0)| := by
          rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ C₁ / (n : ℝ) + 2 * (C₂ / (n : ℝ)) :=
          add_le_add hp_bound (mul_le_mul hp_le_two hker_term (abs_nonneg _) zero_le_two)
    _ ≤ (C₁ + 2 * C₂ + 1) / (n : ℝ) := by
          rw [← mul_div_assoc, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le

/-- **Lemma 2.6 (Charlier super-algebraic decay)**: for any fixed `p : ℕ` and `A ≥ 0`,
`n^p D_n → 0` as `n → ∞`. -/
theorem tendsto_pow_mul_charlierUvarovCoeff (μ : ℝ) {A : ℝ} (hA : 0 ≤ A) (p : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * charlierUvarovCoeff μ A n) atTop (𝓝 0) := by
  by_cases hμ : μ = 0
  · subst hμ
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
    simp [charlierUvarovCoeff_def, zero_pow (by omega : n ≠ 0)]
  · have hden :
        Tendsto
          (fun n : ℕ ↦ 1 + A * christoffelDarbouxKernel (monicCharlier μ) (charlierNormSq μ) n 0 0)
          atTop (𝓝 (1 + A * Real.exp μ)) :=
      tendsto_const_nhds.add
        ((tendsto_christoffelDarbouxKernel_monicCharlier_zero_zero hμ).const_mul A)
    have hden_pos : 0 < 1 + A * Real.exp μ := by have := Real.exp_pos μ; positivity
    have hnum : Tendsto (fun n : ℕ ↦ A * ((n : ℝ) ^ p * (μ ^ n / (n.factorial : ℝ))))
        atTop (𝓝 0) := by
      simpa using (tendsto_natCast_pow_mul_pow_div_factorial μ p).const_mul A
    have hquot := hnum.div hden hden_pos.ne'
    rw [zero_div] at hquot
    refine hquot.congr' ?_
    filter_upwards [hden.eventually (lt_mem_nhds hden_pos)] with n hn
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp only [Pi.div_apply, charlierUvarovCoeff_def]
    field_simp [hnf, hn.ne']

/-- **Lemma 2.6 (Meixner super-algebraic decay)**: for `γ > 0`, `0 < μ < 1`, `A ≥ 0`, and any
fixed `p : ℕ`, `n^p B_n → 0` as `n → ∞`. -/
theorem tendsto_pow_mul_meixnerUvarovCoeff {γ μ A : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hA : 0 ≤ A) (p : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * meixnerUvarovCoeff γ μ A n) atTop (𝓝 0) := by
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ1
  obtain ⟨N₀, hpoch⟩ := exists_pochhammer_div_factorial_le_two_mul hγ
  set q : ℕ := p + ⌈γ⌉₊
  have hgeom : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ q * μ ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one q (abs_lt.mpr ⟨by linarith, hμ1⟩)
  have hnum0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * ((ascPochhammer ℝ n).eval γ / (n.factorial : ℝ)) *
      μ ^ n) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ ↦ (2 / Real.Gamma γ) * ((n : ℝ) ^ q * μ ^ n)) atTop (𝓝 0) := by
      simpa using hgeom.const_mul (2 / Real.Gamma γ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun n ↦ by have := ascPochhammer_pos n γ hγ; positivity)
      (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
    obtain ⟨hn1, hp_le⟩ := hpoch n hn
    have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hG_pos : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
    have hrpow_le : (n : ℝ) ^ (γ - 1) ≤ (n : ℝ) ^ ⌈γ⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn1_real (by linarith [Nat.le_ceil γ])
    have h1 : (ascPochhammer ℝ n).eval γ / (n.factorial : ℝ) ≤
        2 * ((n : ℝ) ^ ⌈γ⌉₊ / Real.Gamma γ) :=
      hp_le.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hrpow_le hG_pos.le) zero_le_two)
    calc
      (n : ℝ) ^ p * ((ascPochhammer ℝ n).eval γ / (n.factorial : ℝ)) * μ ^ n
          ≤ (n : ℝ) ^ p * (2 * ((n : ℝ) ^ ⌈γ⌉₊ / Real.Gamma γ)) * μ ^ n := by gcongr
      _ = (2 / Real.Gamma γ) * ((n : ℝ) ^ q * μ ^ n) := by simp only [q, pow_add]; ring
  have hnum : Tendsto (fun n : ℕ ↦ A * (1 - μ) ^ (γ - 1) *
      ((n : ℝ) ^ p * ((ascPochhammer ℝ n).eval γ / (n.factorial : ℝ)) * μ ^ n))
      atTop (𝓝 0) := by simpa using hnum0.const_mul (A * (1 - μ) ^ (γ - 1))
  have hden :
      Tendsto
        (fun n : ℕ ↦
          1 + A * christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0)
        atTop (𝓝 (1 + A)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_christoffelDarbouxKernel_monicMeixner_zero_zero hγ hμ0 hμ1).const_mul A)
  have hquot := hnum.div hden (by linarith : 1 + A ≠ 0)
  rw [zero_div] at hquot
  refine hquot.congr fun n ↦ ?_
  have hK := meixnerCDKernel_zero_zero_nonneg hγ hμ0.le hμ1 n
  have hden_ne :
      1 + A * christoffelDarbouxKernel (monicMeixner ℝ γ μ) (meixnerNormSq γ μ) n 0 0 ≠ 0 := by
    positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simp only [Pi.div_apply, meixnerUvarovCoeff_def]
  field_simp [hnf, hden_ne]

/-- Vanishing of `n D_n` as `n → ∞`. -/
theorem tendsto_natCast_mul_charlierUvarovCoeff (μ : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * charlierUvarovCoeff μ A n) atTop (𝓝 0) := by
  simpa only [pow_one] using tendsto_pow_mul_charlierUvarovCoeff μ hA 1

/-- Vanishing of `n B_n` as `n → ∞`. -/
theorem tendsto_natCast_mul_meixnerUvarovCoeff {γ μ A : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hA : 0 ≤ A) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * meixnerUvarovCoeff γ μ A n) atTop (𝓝 0) := by
  simpa only [pow_one] using tendsto_pow_mul_meixnerUvarovCoeff hγ hμ0 hμ1 hA 1

end CoefficientDecay

end Papers.arxiv_2608_27495
