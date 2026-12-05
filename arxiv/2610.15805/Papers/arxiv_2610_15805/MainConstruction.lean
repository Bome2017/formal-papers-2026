module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingying Cai, Cole Jeznach, Xavier Tolsa,
   "Failure of dimension drop for harmonic measure on Ahlfors regular flat boundaries",
   arXiv:2610.15805, https://arxiv.org/abs/2610.15805. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15805.BasicConstruction
public import Papers.arxiv_2610_15805.Delta3Profiles
public import Papers.arxiv_2610_15805.DiscretePotentials

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Finite-Order Polynomial Renormalization and Main Construction for $0 < s < 1/2$

Formalization of Section 7 (`lem:polynomial-renormalization`, `lem:finite-order-induction`,
`thm:main-general-new`) and Theorem 1.1 (`thm:main`) of Cai--Jeznach--Tolsa. Given an order
$M \ge 2$ and uniform discrete-field bounds $|\Lambda_{n,d}(p)| \le C_\Lambda N \tau^d$
($1 \le d \le M$), `renormPoly` solves the triangular polynomial renormalization equations
$L P_{m,p} = -R_{m,p}$ inductively for $m = 1, \dots, M - 1$ using the right inverse
`chebCorrInv` and cancels all polynomial error terms up to $O(N \tau^M)$. Iterating this step
over generations with $M > s / (1 - 2 s)$ yields an $N$-adic tree construction whose discrete
logarithmic potentials stay within $N^{-n}\eta$ of $c_n + N^{-n} \beta_{j(x)}$ for every
$0 < s < 1/2$, proving that the resulting $s$-Ahlfors regular compact set $K \subset \mathbb{R}$
has exterior harmonic measure $\omega^\infty$ equivalent to $\mathcal{H}^s|_K$ and
$\dim_{\mathcal{H}} \omega^\infty = s$. All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_15805

open Complex Filter MeasureTheory Polynomial Real Set
open scoped MeasureTheory Topology

/-! ### Auxiliary Asymptotics and Polynomial Deformation Helpers -/

section RenormHelpers

private lemma exists_large_N_tau_pow {M : ℕ} {s ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2)
    (hMs : (s : ℝ) / (1 - 2 * s) < (M : ℝ)) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ {r : ℝ}, 0 < r → (N : ℝ) * r ^ s = 1 →
      (N : ℝ) * (tauParam N r) ^ M ≤ ε := by
  have h12s : 0 < 1 - 2 * s := by linarith
  have hexp_pos : 0 < (M : ℝ) * (1 / s - 2) - 1 := by
    have hM1 : s < (M : ℝ) * (1 - 2 * s) := (div_lt_iff₀ h12s).mp hMs
    have hdiv : 1 / s - 2 = (1 - 2 * s) / s := by field_simp [hs0.ne']
    rw [hdiv, sub_pos, show (M : ℝ) * ((1 - 2 * s) / s) = ((M : ℝ) * (1 - 2 * s)) / s by ring]
    exact (one_lt_div hs0).mpr hM1
  have htend : Tendsto (fun x : ℝ ↦ x ^ (-((M : ℝ) * (1 / s - 2) - 1))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hexp_pos
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  refine ⟨max 2 (Nat.ceil (max X 1)), le_max_left _ _, fun {N} hN {r} hr0 hr ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNX : X ≤ (N : ℝ) := (le_max_left X 1).trans
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hN)))
  have hr_eq : r = (N : ℝ) ^ (-(1 / s)) := by
    have h1 : r ^ s = (N : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right hr
    have h2 : (r ^ s) ^ (1 / s) = ((N : ℝ)⁻¹) ^ (1 / s) := congrArg (· ^ (1 / s)) h1
    rw [← Real.rpow_mul hr0.le, mul_one_div_cancel hs0.ne', Real.rpow_one,
      Real.inv_rpow hNpos.le, ← Real.rpow_neg hNpos.le] at h2
    exact h2
  have hval : (N : ℝ) * (tauParam N r) ^ M =
      (N : ℝ) ^ (-((M : ℝ) * (1 / s - 2) - 1)) := by
    rw [tauParam_def, hr_eq]
    have htau_eq : (N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 / s)) = (N : ℝ) ^ (2 - 1 / s) := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNpos, Nat.cast_ofNat, sub_eq_add_neg]
    rw [htau_eq, ← Real.rpow_natCast ((N : ℝ) ^ (2 - 1 / s)) M,
      ← Real.rpow_mul hNpos.le, ← Real.rpow_one_add' hNpos.le]
    · congr 1; ring
    · have : 1 + (2 - 1 / s) * (M : ℝ) = -((M : ℝ) * (1 / s - 2) - 1) := by ring
      rw [this]; linarith
  rw [hval]; exact (hX (N : ℝ) hNX).le

private lemma exists_large_N_tau {s ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ {r : ℝ}, 0 < r → (N : ℝ) * r ^ s = 1 →
      tauParam N r ≤ ε := by
  have hexp_pos : 0 < 1 / s - 2 := by
    rw [sub_pos]; exact (lt_div_iff₀ hs0).mpr (by linarith)
  have htend : Tendsto (fun x : ℝ ↦ x ^ (-(1 / s - 2))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hexp_pos
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  refine ⟨max 2 (Nat.ceil (max X 1)), le_max_left _ _, fun {N} hN {r} hr0 hr ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNX : X ≤ (N : ℝ) := (le_max_left X 1).trans
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hN)))
  have hr_eq : r = (N : ℝ) ^ (-(1 / s)) := by
    have h1 : r ^ s = (N : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right hr
    have h2 : (r ^ s) ^ (1 / s) = ((N : ℝ)⁻¹) ^ (1 / s) := congrArg (· ^ (1 / s)) h1
    rw [← Real.rpow_mul hr0.le, mul_one_div_cancel hs0.ne', Real.rpow_one,
      Real.inv_rpow hNpos.le, ← Real.rpow_neg hNpos.le] at h2
    exact h2
  have hval : tauParam N r = (N : ℝ) ^ (-(1 / s - 2)) := by
    rw [tauParam_def, hr_eq, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNpos]
    congr 1; push_cast; ring
  rw [hval]; exact (hX (N : ℝ) hNX).le

private lemma poly_deriv_sub_one_le {Q : ℝ[X]} {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |deriv (fun x ↦ Q.eval x) t - 1| ≤ polyC1IccNorm (Q - Polynomial.X) := by
  have hderiv : deriv (fun x ↦ Q.eval x) t = Q.derivative.eval t := Q.hasDerivAt t |>.deriv
  rw [hderiv, show Q.derivative.eval t - 1 = (Q - Polynomial.X).derivative.eval t by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.eval_sub, Polynomial.eval_one]]
  exact abs_deriv_eval_le_polyC1IccNorm ht

private lemma poly_eval_bdd_and_bilip {Q : ℝ[X]} (hQ : polyC1IccNorm (Q - Polynomial.X) ≤ 1 / 2) :
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, |Q.eval t| ≤ 2) ∧
    (∀ t₁ ∈ Set.Icc (-1 : ℝ) 1, ∀ t₂ ∈ Set.Icc (-1 : ℝ) 1,
      |t₁ - t₂| / 2 ≤ |Q.eval t₁ - Q.eval t₂| ∧
        |Q.eval t₁ - Q.eval t₂| ≤ 2 * |t₁ - t₂|) := by
  refine ⟨fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  · have h1 : Q.eval t = t + (Q - Polynomial.X).eval t := by
      rw [Polynomial.eval_sub, Polynomial.eval_X]; ring
    rw [h1]
    have h2 : |t| ≤ 1 := abs_le.mpr ht
    have h3 : |(Q - Polynomial.X).eval t| ≤ 1 / 2 := (abs_eval_le_polyC1IccNorm ht).trans hQ
    linarith [abs_add_le t ((Q - Polynomial.X).eval t)]
  · set R : ℝ[X] := Q - Polynomial.X
    have hR : ∀ {a b : ℝ}, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 →
        |R.eval a - R.eval b| ≤ (1 / 2) * |a - b| := fun {a b} ha hb ↦ by
      rcases lt_trichotomy a b with hab | rfl | hba
      · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun x ↦ R.eval x) hab
          (fun x _ ↦ R.differentiable.continuous.continuousWithinAt)
          (fun x _ ↦ (R.hasDerivAt x).differentiableAt.differentiableWithinAt)
        have hba' : 0 < b - a := sub_pos.mpr hab
        have hba_eq : R.eval b - R.eval a = R.derivative.eval c * (b - a) := by
          rw [← (R.hasDerivAt c).deriv]; exact ((eq_div_iff hba'.ne').mp hslope).symm
        have hc_mem : c ∈ Set.Icc (-1 : ℝ) 1 :=
          ⟨by linarith [ha.1, hc.1], by linarith [hb.2, hc.2]⟩
        rw [abs_sub_comm, hba_eq, abs_mul, abs_sub_comm a b, abs_of_pos hba']
        exact mul_le_mul_of_nonneg_right ((abs_deriv_eval_le_polyC1IccNorm hc_mem).trans hQ) hba'.le
      · simp
      · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun x ↦ R.eval x) hba
          (fun x _ ↦ R.differentiable.continuous.continuousWithinAt)
          (fun x _ ↦ (R.hasDerivAt x).differentiableAt.differentiableWithinAt)
        have hab' : 0 < a - b := sub_pos.mpr hba
        have hab_eq : R.eval a - R.eval b = R.derivative.eval c * (a - b) := by
          rw [← (R.hasDerivAt c).deriv]; exact ((eq_div_iff hab'.ne').mp hslope).symm
        have hc_mem : c ∈ Set.Icc (-1 : ℝ) 1 :=
          ⟨by linarith [hb.1, hc.1], by linarith [ha.2, hc.2]⟩
        rw [hab_eq, abs_mul, abs_of_pos hab']
        exact mul_le_mul_of_nonneg_right ((abs_deriv_eval_le_polyC1IccNorm hc_mem).trans hQ) hab'.le
    have hdiff : Q.eval t₁ - Q.eval t₂ = (t₁ - t₂) + (R.eval t₁ - R.eval t₂) := by
      dsimp only [R]; rw [Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_X]; ring
    have hR12 := hR ht₁ ht₂
    rw [hdiff]
    refine ⟨?_, ?_⟩
    · have htri := abs_sub_abs_le_abs_sub (t₁ - t₂) (-(R.eval t₁ - R.eval t₂))
      rw [sub_neg_eq_add, abs_neg] at htri; linarith
    · linarith [abs_add_le (t₁ - t₂) (R.eval t₁ - R.eval t₂), abs_nonneg (t₁ - t₂)]

end RenormHelpers

/-! ### Choice of Polynomial Corrections (`lem:polynomial-renormalization`) -/

section PolynomialRenormalization

/-- Inductive triangular polynomial renormalization step at generation `n`:
`renormPoly r a_sc Q p 0 = 0` and for `m ≥ 1`,
`renormPoly r a_sc Q m p = chebCorrInv N m (-combinedProfilePoly r a_sc Q p (renormPoly ...) m)`.
Because `combinedProfilePoly` at order `m` depends strictly on orders `< m`, this recursion is
well-founded on `m`. -/
noncomputable def renormPoly {N : ℕ} (r : ℝ)
    (a_sc : ∀ k, (Fin k → Fin N) → ℝ) (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ)
    {n : ℕ} : ℕ → (Fin n → Fin N) → ℝ[X]
  | 0, _ => 0
  | m + 1, p =>
      let prev : (Fin n → Fin N) → ℕ → ℝ[X] := fun z ν ↦
        if _ : ν < m + 1 then renormPoly r a_sc Q ν z else 0
      chebCorrInv N (m + 1) (-combinedProfilePoly r a_sc Q p prev (m + 1))

/-- Order-`0` value of `renormPoly`. -/
@[simp] theorem renormPoly_zero {N : ℕ} (r : ℝ)
    (a_sc : ∀ k, (Fin k → Fin N) → ℝ) (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ)
    {n : ℕ} (p : Fin n → Fin N) : renormPoly r a_sc Q 0 p = 0 := by
  simp [renormPoly]

/-- Order-`m + 1` recursive identity for `renormPoly`, stated directly in terms of the full family
`fun z ν ↦ renormPoly r a_sc Q ν z` via triangular congruence. -/
theorem renormPoly_succ {N : ℕ} (r : ℝ)
    (a_sc : ∀ k, (Fin k → Fin N) → ℝ) (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ)
    {n : ℕ} (m : ℕ) (p : Fin n → Fin N) :
    renormPoly r a_sc Q (m + 1) p =
      chebCorrInv N (m + 1)
        (-combinedProfilePoly r a_sc Q p (fun z ν ↦ renormPoly r a_sc Q ν z) (m + 1)) := by
  conv_lhs => rw [renormPoly]
  congr 2
  exact combinedProfilePoly_congr r a_sc Q p fun z ν _ hν ↦ by simp [hν]

/-- Degree bound `(renormPoly r a_sc Q m p).natDegree ≤ m + 1` for every `m ≥ 1`. -/
theorem natDegree_renormPoly_le {N : ℕ} (r : ℝ)
    (a_sc : ∀ k, (Fin k → Fin N) → ℝ) (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ)
    {n : ℕ} (m : ℕ) (p : Fin n → Fin N) :
    (renormPoly r a_sc Q m p).natDegree ≤ m + 1 := by
  cases m with
  | zero => simp
  | succ k =>
    rw [renormPoly_succ]
    exact natDegree_chebCorrInv_le N (k + 1) _

/-- Zero-barycenter normalization `∑ k, (renormPoly r a_sc Q m p).eval (q_k) = 0` for `1 ≤ N`. -/
theorem sum_eval_renormPoly_eq_zero {N : ℕ} (hN1 : 1 ≤ N) (r : ℝ)
    (a_sc : ∀ k, (Fin k → Fin N) → ℝ) (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ)
    {n : ℕ} (m : ℕ) (p : Fin n → Fin N) :
    ∑ k : Fin N, (renormPoly r a_sc Q m p).eval (chebNode N k) = 0 := by
  cases m with
  | zero => simp
  | succ k =>
    rw [renormPoly_succ]
    exact sum_eval_chebCorrInv_eq_zero hN1 (k + 1) _

/-- Exact cancellation `chebCorrOp N (renormPoly ... m p) = - combinedProfilePoly ... m` for
`1 ≤ m ≤ M - 1` and `2 * M + 1 ≤ N`. -/
theorem chebCorrOp_renormPoly {N M : ℕ} (hN2 : 2 ≤ N) (hN : 2 * M + 1 ≤ N) (r : ℝ)
    (a_sc : ∀ k, (Fin k → Fin N) → ℝ) (Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ)
    {n : ℕ} {m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) (p : Fin n → Fin N) :
    chebCorrOp N (renormPoly r a_sc Q m p) =
      -combinedProfilePoly r a_sc Q p (fun z ν ↦ renormPoly r a_sc Q ν z) m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [renormPoly_succ]
  refine chebCorrOp_chebCorrInv hN2 hN hmM ?_
  rw [Polynomial.natDegree_neg]
  exact natDegree_combinedProfilePoly_le r a_sc Q p fun ν _ _ ↦ natDegree_renormPoly_le r a_sc Q ν p

/-- `renormPoly r a_sc Q m p` depends only on `a_sc k w` for `k ≤ n` and `Q k w` for `k < n`. -/
theorem renormPoly_congr_lt {N : ℕ} (r : ℝ)
    {a₁ a₂ : ∀ k, (Fin k → Fin N) → ℝ} {Q₁ Q₂ : ∀ k, (Fin k → Fin N) → ℝ → ℝ}
    {n : ℕ} (ha : ∀ k ≤ n, ∀ w : Fin k → Fin N, a₁ k w = a₂ k w)
    (hQ : ∀ k < n, ∀ w : Fin k → Fin N, ∀ t : ℝ, Q₁ k w t = Q₂ k w t) :
    ∀ m (p : Fin n → Fin N), renormPoly r a₁ Q₁ m p = renormPoly r a₂ Q₂ m p := by
  have hpt : ∀ z : Fin n → Fin N, treePt r a₁ Q₁ n z = treePt r a₂ Q₂ n z := fun z ↦
    treePt_congr_lt r (fun k hk w ↦ ha k (by omega) w) hQ z
  have hsc : ∀ z : Fin n → Fin N, treeScale r a₁ n z = treeScale r a₂ n z := fun z ↦ by
    rw [treeScale_def, treeScale_def, ha n le_rfl z]
  have hsf : ∀ d (z : Fin n → Fin N),
      scaledDiscreteField r a₁ Q₁ n d z = scaledDiscreteField r a₂ Q₂ n d z := fun d z ↦ by
    rw [scaledDiscreteField_def, scaledDiscreteField_def, hsc z, discreteField_def,
      discreteField_def]
    congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [hpt z, hpt y]
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p
    cases m with
    | zero => rw [renormPoly_zero, renormPoly_zero]
    | succ k =>
      rw [renormPoly_succ, renormPoly_succ]
      congr 2
      rw [combinedProfilePoly_def, combinedProfilePoly_def]
      have h1 : delta1ProfilePoly N (fun ν ↦ renormPoly r a₁ Q₁ ν p) (k + 1) =
          delta1ProfilePoly N (fun ν ↦ renormPoly r a₂ Q₂ ν p) (k + 1) :=
        delta1ProfilePoly_congr N fun ν _ hν ↦ ih ν hν p
      have h2 : delta2ProfilePoly (fun d ↦ scaledDiscreteField r a₁ Q₁ n d p)
            (fun ν ↦ renormPoly r a₁ Q₁ ν p) (k + 1) =
          delta2ProfilePoly (fun d ↦ scaledDiscreteField r a₂ Q₂ n d p)
            (fun ν ↦ renormPoly r a₂ Q₂ ν p) (k + 1) := by
        rw [show (fun d ↦ scaledDiscreteField r a₁ Q₁ n d p) =
            (fun d ↦ scaledDiscreteField r a₂ Q₂ n d p) from funext fun d ↦ hsf d p]
        exact delta2ProfilePoly_congr _ fun ν _ hν ↦ ih ν hν p
      have h3 : delta3ProfilePoly r a₁ Q₁ p (fun z ν ↦ renormPoly r a₁ Q₁ ν z) (k + 1) =
          delta3ProfilePoly r a₂ Q₂ p (fun z ν ↦ renormPoly r a₂ Q₂ ν z) (k + 1) := by
        rw [delta3ProfilePoly_congr r a₁ Q₁ p fun z ν _ hν ↦ ih ν (by omega) z,
          delta3ProfilePoly_def, delta3ProfilePoly_def]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun k₁ _ ↦ ?_
        congr 1; congr 1
        exact Finset.sum_congr rfl fun y _ ↦ by rw [hsc y, hsc p, hpt p, hpt y]
      rw [h1, h2, h3]

/-- Non-circular inductive `C^1([-1, 1])` norm bound for `renormPoly r a_sc Q m p` up to order `K`.
The constant `B m` depends only on `M, C₁, C_Λ` and `m`. -/
private lemma renormPoly_C1_bounds (M : ℕ) {C₁ C_Λ : ℝ} (hC₁ : 0 < C₁) (hCΛ : 0 ≤ C_Λ) :
    ∀ K : ℕ, K ≤ M →
      ∃ B : ℕ → ℝ, (∀ ν, 0 < B ν) ∧
        ∀ {N : ℕ}, 2 ≤ N → 2 * M + 1 ≤ N →
          ∀ {s r : ℝ}, 0 < s → s < 1 / 2 → 0 < r → (N : ℝ) * r ^ s = 1 → tauParam N r ≤ 1 →
            ∀ {n : ℕ} {a_sc : ∀ k, (Fin k → Fin N) → ℝ} {Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ},
              (∀ w : Fin 0 → Fin N, a_sc 0 w = 1) →
              (∀ k ≤ n, ∀ w : Fin k → Fin N, 1 ≤ a_sc k w) →
              (∀ k, k + 1 ≤ n → ∀ w : Fin (k + 1) → Fin N,
                a_sc (k + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last k)))) →
              (∀ k < n, ∀ w : Fin k → Fin N, ∀ j : Fin N, |Q k w (chebNode N j)| ≤ 2) →
              (∀ k < n, ∀ w : Fin k → Fin N, ∀ j l : Fin N,
                |chebNode N j - chebNode N l| / 2 ≤
                  |Q k w (chebNode N j) - Q k w (chebNode N l)| ∧
                |Q k w (chebNode N j) - Q k w (chebNode N l)| ≤
                  2 * |chebNode N j - chebNode N l|) →
              48 * max C₁ 1 * (N : ℝ) ^ 2 * r ≤ chebGapConst →
              (∀ p : Fin n → Fin N, ∀ d ∈ Finset.Icc 1 M,
                |scaledDiscreteField r a_sc Q n d p| ≤ C_Λ * (N : ℝ) * (tauParam N r) ^ d) →
              ∀ p : Fin n → Fin N, ∀ m, 1 ≤ m → m ≤ K →
                polyC1IccNorm (renormPoly r a_sc Q m p) ≤ B m * (tauParam N r) ^ m
  | 0, _ => ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h0 ↦ by omega⟩
  | K + 1, hK1 => by
    obtain ⟨B_prev, hB_prev_pos, hprev⟩ := renormPoly_C1_bounds M hC₁ hCΛ K (by omega)
    obtain ⟨C_comb, hCcomb_pos, hcomb⟩ :=
      polyCoeffNorm_combinedProfilePoly_le (K + 1) hC₁ hCΛ B_prev fun ν ↦ (hB_prev_pos ν).le
    obtain ⟨C_inv, hCinv_pos, hinv⟩ := polyC1IccNorm_chebCorrInv_le M
    let B : ℕ → ℝ := fun ν ↦ if ν = K + 1 then C_inv * C_comb else B_prev ν
    refine ⟨B, fun ν ↦ by
        dsimp only [B]
        by_cases hν : ν = K + 1
        · rw [ite_eq_left hν]; positivity
        · rw [ite_eq_right hν]; exact hB_prev_pos ν,
      fun {N} hN2 hNM {s r} hs0 hs1 hr0 hr htau1 {n a_sc Q} ha0 ha_lo ha_hi hQ_bdd hQ_bilip
        hsmall hΛ p m hm1 hmK ↦ ?_⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rcases lt_or_eq_of_le hmK with hlt | rfl
    · have hne : m ≠ K + 1 := by omega
      dsimp only [B]; rw [ite_eq_right hne]
      exact hprev hN2 hNM hs0 hs1 hr0 hr htau1 ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall hΛ
        p m hm1 (by omega)
    · dsimp only [B]; rw [ite_eq_left rfl, renormPoly_succ]
      set R := combinedProfilePoly r a_sc Q p (fun z ν ↦ renormPoly r a_sc Q ν z) (K + 1)
      have hR_deg : (-R).natDegree ≤ K + 1 := by
        rw [Polynomial.natDegree_neg]
        exact natDegree_combinedProfilePoly_le r a_sc Q p fun ν _ _ ↦
          natDegree_renormPoly_le r a_sc Q ν p
      have hR_norm : polyCoeffNorm (-R) ≤ C_comb * (N : ℝ) * (tauParam N r) ^ (K + 1) := by
        rw [polyCoeffNorm_neg]
        exact hcomb hN2 hs0 hs1 hr0 hr htau1 ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall p
          (fun z ν ↦ renormPoly r a_sc Q ν z)
          (fun d hd ↦ hΛ p d (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hd).1, (Finset.mem_Icc.mp hd).2.trans hK1⟩))
          (fun z ν hν1 hνlt ↦ ⟨natDegree_renormPoly_le r a_sc Q ν z,
            hprev hN2 hNM hs0 hs1 hr0 hr htau1 ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall hΛ
              z ν hν1 (by omega)⟩)
      calc polyC1IccNorm (chebCorrInv N (K + 1) (-R))
          ≤ (C_inv / (N : ℝ)) * polyCoeffNorm (-R) := hinv hN2 hNM hK1 (-R) hR_deg
        _ ≤ (C_inv / (N : ℝ)) * (C_comb * (N : ℝ) * (tauParam N r) ^ (K + 1)) :=
            mul_le_mul_of_nonneg_left hR_norm (by positivity)
        _ = C_inv * C_comb * (tauParam N r) ^ (K + 1) := by field_simp [hNpos.ne']

/-- **Choice of polynomial corrections** (`lem:polynomial-renormalization`, Section 7):
given `M ≥ 2`, `0 < s < 1 / 2`, scale upper bound `C₁ > 0`, and discrete-field bound `C_Λ > 0`,
there exist constants `C_P, C_Q, C_E > 0` and a threshold `N₀ ≥ 2` (depending on `M, s, C₁, C_Λ`)
such that whenever `N ≥ N₀` and the previous generations `< n` satisfy the scale, boundedness,
bi-Lipschitz, and discrete-field bounds, the triangular renormalization polynomials
`P p m = renormPoly r a_sc Q m p` (`1 ≤ m ≤ M - 1`) and `Q_new p = polyDeform M (P p)` satisfy:
1. degree bound `(P p m).natDegree ≤ m + 1`, zero barycenter `∑_k P_{m,p}(q_k) = 0`, and
   `C^1([-1, 1])` bound `polyC1IccNorm (P p m) ≤ C_P * τ ^ m`;
2. `polyC1IccNorm (Q_new p - X) ≤ C_Q * τ` and `∑_k Q_new p (q_k) = 0`;
3. replacing generation `n`'s deformation by `Q_new` cancels every polynomial profile term up to
   order `M - 1`, leaving `|Δ₁ + Δ₂ + Δ₃ - ((N - 1) log ρ_p + b_* + β_k)| ≤ C_E * N * τ ^ M`. -/
theorem lemma_polynomial_renormalization {M : ℕ} (hM : 2 ≤ M) {s C₁ C_Λ : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1 / 2) (hC₁ : 0 < C₁) (hCΛ : 0 < C_Λ) :
    ∃ C_P > 0, ∃ C_Q > 0, ∃ C_E > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {N : ℕ}, N₀ ≤ N → ∀ {r : ℝ}, 0 < r → (N : ℝ) * r ^ s = 1 →
        ∀ {n : ℕ} {a_sc : ∀ k, (Fin k → Fin N) → ℝ} {Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ},
          (∀ w : Fin 0 → Fin N, a_sc 0 w = 1) →
          (∀ k ≤ n, ∀ w : Fin k → Fin N, 1 ≤ a_sc k w) →
          (∀ k, k + 1 ≤ n → ∀ w : Fin (k + 1) → Fin N,
            a_sc (k + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last k)))) →
          (∀ k < n, ∀ w : Fin k → Fin N, ∀ j : Fin N, |Q k w (chebNode N j)| ≤ 2) →
          (∀ k < n, ∀ w : Fin k → Fin N, ∀ j l : Fin N,
            |chebNode N j - chebNode N l| / 2 ≤ |Q k w (chebNode N j) - Q k w (chebNode N l)| ∧
            |Q k w (chebNode N j) - Q k w (chebNode N l)| ≤
              2 * |chebNode N j - chebNode N l|) →
          (∀ p : Fin n → Fin N, ∀ d ∈ Finset.Icc 1 M,
            |scaledDiscreteField r a_sc Q n d p| ≤ C_Λ * (N : ℝ) * (tauParam N r) ^ d) →
          let P : (Fin n → Fin N) → ℕ → ℝ[X] := fun p m ↦ renormPoly r a_sc Q m p
          let Q_poly : (Fin n → Fin N) → ℝ[X] := fun p ↦ polyDeform M (P p)
          let Q' : ∀ k, (Fin k → Fin N) → ℝ → ℝ := fun k w ↦
            if h : k = n then fun t ↦ (Q_poly (h ▸ w)).eval t else Q k w
          (∀ p : Fin n → Fin N, ∀ m ∈ Finset.Icc 1 (M - 1),
            (P p m).natDegree ≤ m + 1 ∧
            ∑ k : Fin N, (P p m).eval (chebNode N k) = 0 ∧
            polyC1IccNorm (P p m) ≤ C_P * (tauParam N r) ^ m) ∧
          (∀ p : Fin n → Fin N,
            polyC1IccNorm (Q_poly p - Polynomial.X) ≤ C_Q * tauParam N r ∧
            ∑ k : Fin N, (Q_poly p).eval (chebNode N k) = 0) ∧
          (∀ p : Fin n → Fin N, ∀ k : Fin N,
            |(djjDelta1 r a_sc Q' n p k + djjDelta2 r a_sc Q' n p k +
                djjDelta3 r a_sc Q' n p k) -
              (((N : ℝ) - 1) * Real.log (treeScale r a_sc n p) + chebInteractionMax N +
                chebProfile N k)| ≤ C_E * (N : ℝ) * (tauParam N r) ^ M) := by
  obtain ⟨B, hB_pos, hB⟩ := renormPoly_C1_bounds M hC₁ hCΛ.le (M - 1) (Nat.sub_le M 1)
  set C_P : ℝ := ∑ m ∈ Finset.Icc 1 (M - 1), B m
  have hCP_pos : 0 < C_P := by
    refine lt_of_lt_of_le (hB_pos 1) ?_
    exact Finset.single_le_sum (fun m _ ↦ (hB_pos m).le) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  set C_Q : ℝ := (M : ℝ) * C_P
  have hCQ_pos : 0 < C_Q := by positivity
  obtain ⟨ε₀, hε₀_pos, C_R, -, C_E, hCE_pos, hhigher⟩ :=
    lemma_higher_basic_error hM hs0 hs1 hC₁ hCΛ hCP_pos
  have hcpos := chebGapConst_pos
  have hM1 : 0 < max C₁ 1 := lt_of_lt_of_le hC₁ (le_max_left _ _)
  set ε_tau : ℝ := min (min 1 ε₀) (chebGapConst / (48 * max C₁ 1))
  have hεtau_pos : 0 < ε_tau := lt_min (lt_min one_pos hε₀_pos) (by positivity)
  obtain ⟨N_tau, hNtau_ge, hNtau⟩ := exists_large_N_tau hs0 hs1 hεtau_pos
  refine ⟨C_P, hCP_pos, C_Q, hCQ_pos, C_E, hCE_pos, max N_tau (2 * M + 1),
    hNtau_ge.trans (le_max_left _ _),
    fun {N} hN {r} hr0 hr {n a_sc Q} ha0 ha_lo ha_hi hQ_bdd hQ_bilip hΛ ↦ ?_⟩
  have hN2 : 2 ≤ N := hNtau_ge.trans ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := by omega
  have hNM : 2 * M + 1 ≤ N := (le_max_right _ _).trans hN
  have htau_le : tauParam N r ≤ ε_tau := hNtau ((le_max_left _ _).trans hN) hr0 hr
  have htau1 : tauParam N r ≤ 1 := htau_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htau_ε0 : tauParam N r ≤ ε₀ := htau_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htau0 : 0 ≤ tauParam N r := tauParam_nonneg N hr0.le
  have hsmall : 48 * max C₁ 1 * (N : ℝ) ^ 2 * r ≤ chebGapConst := by
    have h1 : (N : ℝ) ^ 2 * r ≤ chebGapConst / (48 * max C₁ 1) := by
      simpa only [tauParam_def] using htau_le.trans (min_le_right _ _)
    have h2 : (48 * max C₁ 1) * ((N : ℝ) ^ 2 * r) ≤ chebGapConst :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp [hM1.ne'])
    linarith
  intro P Q_poly Q'
  have hQ'_lt : ∀ k < n, ∀ w : Fin k → Fin N, Q' k w = Q k w := fun k hk w ↦ by
    dsimp only [Q']; rw [dite_eq_right (by omega)]
  have hQ'_n : ∀ z : Fin n → Fin N, Q' n z = fun t ↦ (Q_poly z).eval t := fun z ↦ by
    dsimp only [Q']; simp
  have hP_bd : ∀ p : Fin n → Fin N, ∀ m ∈ Finset.Icc 1 (M - 1),
      (P p m).natDegree ≤ m + 1 ∧
      ∑ k : Fin N, (P p m).eval (chebNode N k) = 0 ∧
      polyC1IccNorm (P p m) ≤ C_P * (tauParam N r) ^ m := fun p m hm ↦ by
    obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
    refine ⟨natDegree_renormPoly_le r a_sc Q m p,
      sum_eval_renormPoly_eq_zero hN1 r a_sc Q m p, ?_⟩
    have hBm := hB hN2 hNM hs0 hs1 hr0 hr htau1 ha0 ha_lo ha_hi hQ_bdd hQ_bilip hsmall hΛ
      p m hm1 hmM
    have hBm_le : B m ≤ C_P := Finset.single_le_sum (fun ν _ ↦ (hB_pos ν).le) hm
    exact hBm.trans (mul_le_mul_of_nonneg_right hBm_le (pow_nonneg htau0 m))
  have hQ_norm_bary : ∀ p : Fin n → Fin N,
      polyC1IccNorm (Q_poly p - Polynomial.X) ≤ C_Q * tauParam N r ∧
      ∑ k : Fin N, (Q_poly p).eval (chebNode N k) = 0 := fun p ↦ by
    refine ⟨?_, ?_⟩
    · calc polyC1IccNorm (Q_poly p - Polynomial.X)
          ≤ ∑ m ∈ Finset.Icc 1 (M - 1), polyC1IccNorm (P p m) :=
            polyC1IccNorm_polyDeform_sub_X_le M (P p)
        _ ≤ ∑ _m ∈ Finset.Icc 1 (M - 1), C_P * tauParam N r :=
            Finset.sum_le_sum fun m hm ↦ by
              have h1 := (hP_bd p m hm).2.2
              have hpow : (tauParam N r) ^ m ≤ tauParam N r := by
                simpa using pow_le_pow_of_le_one htau0 htau1 (Finset.mem_Icc.mp hm).1
              exact h1.trans (mul_le_mul_of_nonneg_left hpow hCP_pos.le)
        _ = ((Finset.Icc 1 (M - 1)).card : ℝ) * (C_P * tauParam N r) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * (C_P * tauParam N r) := by
            have hcard : (Finset.Icc 1 (M - 1)).card ≤ M := by simp
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
        _ = C_Q * tauParam N r := by dsimp only [C_Q]; ring
    · exact sum_eval_polyDeform_eq_zero hN1 M fun m hm ↦ (hP_bd p m hm).2.1
  refine ⟨hP_bd, hQ_norm_bary, fun p k ↦ ?_⟩
  have hpt_eq : ∀ z : Fin n → Fin N, treePt r a_sc Q' n z = treePt r a_sc Q n z := fun z ↦
    treePt_congr_lt r (fun _ _ _ ↦ rfl) (fun k hk w t ↦ by rw [hQ'_lt k hk w]) z
  have hΛ' : ∀ d ∈ Finset.Icc 1 M,
      |scaledDiscreteField r a_sc Q' n d p| ≤ C_Λ * (N : ℝ) * (tauParam N r) ^ d := fun d hd ↦ by
    have heq : scaledDiscreteField r a_sc Q' n d p = scaledDiscreteField r a_sc Q n d p := by
      rw [scaledDiscreteField_def, scaledDiscreteField_def, discreteField_def, discreteField_def]
      congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [hpt_eq p, hpt_eq y]
    rw [heq]; exact hΛ p d hd
  have hP_eq : ∀ z m, renormPoly r a_sc Q' m z = P z m := fun z m ↦
    renormPoly_congr_lt r (fun _ _ _ ↦ rfl) (fun k hk w t ↦ by rw [hQ'_lt k hk w]) m z
  have hcancel_poly : ∀ m ∈ Finset.Icc 1 (M - 1),
      chebCorrOp N (P p m) + combinedProfilePoly r a_sc Q' p P m = 0 := fun m hm ↦ by
    obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
    have hL := chebCorrOp_renormPoly hN2 hNM r a_sc Q' hm1 (by omega) p
    have hcomb_eq : combinedProfilePoly r a_sc Q' p (fun z ν ↦ renormPoly r a_sc Q' ν z) m =
        combinedProfilePoly r a_sc Q' p P m :=
      combinedProfilePoly_congr r a_sc Q' p fun z ν _ _ ↦ hP_eq z ν
    rw [hP_eq p m, hcomb_eq] at hL
    rw [hL, neg_add_cancel]
  have hsum_zero : ∑ m ∈ Finset.Icc 1 (M - 1),
      ((chebCorrOp N (P p m)).eval (chebNode N k) +
        (combinedProfilePoly r a_sc Q' p P m).eval (chebNode N k)) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [← Polynomial.eval_add, hcancel_poly m hm, Polynomial.eval_zero]
  have hQ'_bdd : ∀ j < n, ∀ w : Fin j → Fin N, ∀ l : Fin N, |Q' j w (chebNode N l)| ≤ 2 :=
    fun j hj w l ↦ by rw [hQ'_lt j hj w]; exact hQ_bdd j hj w l
  have hQ'_bilip : ∀ j < n, ∀ w : Fin j → Fin N, ∀ l₁ l₂ : Fin N,
      |chebNode N l₁ - chebNode N l₂| / 2 ≤ |Q' j w (chebNode N l₁) - Q' j w (chebNode N l₂)| ∧
      |Q' j w (chebNode N l₁) - Q' j w (chebNode N l₂)| ≤ 2 * |chebNode N l₁ - chebNode N l₂| :=
    fun j hj w l₁ l₂ ↦ by rw [hQ'_lt j hj w]; exact hQ_bilip j hj w l₁ l₂
  have hrem := (hhigher hN2 hr0 hr htau_ε0 ha0 ha_lo ha_hi hQ'_bdd hQ'_bilip hsmall
    (fun z l ↦ by rw [hQ'_n z]) (fun z ↦ by simp only [hQ'_n z]; exact (hQ_norm_bary z).2)
    (fun z ν hν ↦ ⟨(hP_bd z ν hν).1, (hP_bd z ν hν).2.2⟩) hΛ').2.1 k
  rw [hsum_zero, add_zero] at hrem
  exact hrem

end PolynomialRenormalization

/-! ### Key Induction Lemma for $0 < s < 1/2$ (`lem:finite-order-induction`) -/

section FiniteOrderInduction

/-- Simultaneous inductive prefix `(a, Q)` of scale factors and polynomial deformations for the
finite-order construction of order `M` up to generation `n`.
- At `n = 0`: `a 0 _ = 1`, `Q 0 _ = Polynomial.X` (identity).
- At `n + 1`: `a (n + 1) w = scaleChoice N η (w (Fin.last n)) e_n(w)` using the prefix up to `n`,
  and `Q (n + 1) w = polyDeform M (renormPoly ... · w)` using the newly updated `a` at generation
  `n + 1` and the prefix `Q` at generations `≤ n`. -/
noncomputable def mainPrefix (N M : ℕ) (r η : ℝ) :
    ℕ → (∀ k, (Fin k → Fin N) → ℝ) × (∀ k, (Fin k → Fin N) → ℝ[X])
  | 0 => (fun _ _ ↦ 1, fun _ _ ↦ Polynomial.X)
  | n + 1 =>
    let prev := mainPrefix N M r η n
    let a_prev := prev.1
    let Q_prev := prev.2
    let Q_prev_fn : ∀ k, (Fin k → Fin N) → ℝ → ℝ := fun k w t ↦ (Q_prev k w).eval t
    let a_new : ∀ k, (Fin k → Fin N) → ℝ := fun k w ↦
      if h : k = n + 1 then
        let w' : Fin (n + 1) → Fin N := h ▸ w
        let e := (N : ℝ) ^ (n + 1) *
          (treeDiscretePotential r a_prev Q_prev_fn (n + 1) w' - potConstSeq N r η (n + 1)) -
          chebProfile N (w' (Fin.last n))
        scaleChoice N η (w' (Fin.last n)) e
      else a_prev k w
    let Q_new : ∀ k, (Fin k → Fin N) → ℝ[X] := fun k w ↦
      if h : k = n + 1 then
        let w' : Fin (n + 1) → Fin N := h ▸ w
        polyDeform M (fun m ↦ renormPoly r a_new Q_prev_fn m w')
      else Q_prev k w
    (a_new, Q_new)

/-- Global scale factors for the finite-order $s < 1/2$ construction. -/
noncomputable def mainScale (N M : ℕ) (r η : ℝ) (k : ℕ) (w : Fin k → Fin N) : ℝ :=
  (mainPrefix N M r η k).1 k w

/-- Global deformation polynomials for the finite-order $s < 1/2$ construction. -/
noncomputable def mainDeformPoly (N M : ℕ) (r η : ℝ) (k : ℕ) (w : Fin k → Fin N) : ℝ[X] :=
  (mainPrefix N M r η k).2 k w

/-- Evaluation of the global deformation polynomials. -/
noncomputable def mainDeform (N M : ℕ) (r η : ℝ) (k : ℕ) (w : Fin k → Fin N) (t : ℝ) : ℝ :=
  (mainDeformPoly N M r η k w).eval t

private lemma mainPrefix_1_eq_of_le (N M : ℕ) (r η : ℝ) :
    ∀ {m n : ℕ}, m ≤ n → ∀ w : Fin m → Fin N,
      (mainPrefix N M r η n).1 m w = (mainPrefix N M r η m).1 m w
  | m, n, hmn, w => by
    induction n with
    | zero =>
      obtain rfl : m = 0 := by omega
      rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hne : m ≠ k + 1 := by omega
        change (if h : m = k + 1 then _ else (mainPrefix N M r η k).1 m w) = _
        rw [dite_eq_right hne]
        exact ih (by omega)

private lemma mainPrefix_2_eq_of_le (N M : ℕ) (r η : ℝ) :
    ∀ {m n : ℕ}, m ≤ n → ∀ w : Fin m → Fin N,
      (mainPrefix N M r η n).2 m w = (mainPrefix N M r η m).2 m w
  | m, n, hmn, w => by
    induction n with
    | zero =>
      obtain rfl : m = 0 := by omega
      rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hne : m ≠ k + 1 := by omega
        change (if h : m = k + 1 then _ else (mainPrefix N M r η k).2 m w) = _
        rw [dite_eq_right hne]
        exact ih (by omega)

private lemma mainScale_zero (N M : ℕ) (r η : ℝ) (w : Fin 0 → Fin N) :
    mainScale N M r η 0 w = 1 := rfl

private lemma mainDeformPoly_zero (N M : ℕ) (r η : ℝ) (w : Fin 0 → Fin N) :
    mainDeformPoly N M r η 0 w = Polynomial.X := rfl

private lemma mainDeform_zero (N M : ℕ) (r η : ℝ) (w : Fin 0 → Fin N) (t : ℝ) :
    mainDeform N M r η 0 w t = t := by
  simp [mainDeform, mainDeformPoly_zero]

private lemma mainScale_succ (N M : ℕ) (r η : ℝ) (n : ℕ) (w : Fin (n + 1) → Fin N) :
    mainScale N M r η (n + 1) w =
      scaleChoice N η (w (Fin.last n))
        ((N : ℝ) ^ (n + 1) *
          (treeDiscretePotential r (mainScale N M r η) (mainDeform N M r η) (n + 1) w -
            potConstSeq N r η (n + 1)) - chebProfile N (w (Fin.last n))) := by
  simp only [mainScale, mainPrefix, ↓reduceDIte]
  congr 1; congr 1; congr 1; congr 1
  exact treeDiscretePotential_congr_lt r
    (fun k hk u ↦ mainPrefix_1_eq_of_le N M r η (by omega) u)
    (fun k hk u t ↦ by
      dsimp only [mainDeform, mainDeformPoly]
      rw [mainPrefix_2_eq_of_le N M r η (by omega) u]) w

private lemma mainDeformPoly_succ (N M : ℕ) (r η : ℝ) (n : ℕ) (w : Fin (n + 1) → Fin N) :
    mainDeformPoly N M r η (n + 1) w =
      polyDeform M (fun m ↦ renormPoly r (mainScale N M r η) (mainDeform N M r η) m w) := by
  have hlhs : mainDeformPoly N M r η (n + 1) w =
      polyDeform M (fun m ↦ renormPoly r (mainPrefix N M r η (n + 1)).1
        (fun k u t ↦ ((mainPrefix N M r η n).2 k u).eval t) m w) := by
    simp only [mainDeformPoly, mainPrefix, ↓reduceDIte]
  rw [hlhs]
  congr 1; funext m
  exact renormPoly_congr_lt r
    (fun k hk u ↦ mainPrefix_1_eq_of_le N M r η hk u)
    (fun k hk u t ↦ by
      dsimp only [mainDeform, mainDeformPoly]
      rw [mainPrefix_2_eq_of_le N M r η (by omega) u]) m w

/-- **Key induction lemma for $0 < s < 1/2$** (`lem:finite-order-induction`, Section 7):
for every $0 < s < 1/2$ and $\eta > 0$, there exist $C_1, C_Q > 0$ and $N_0 \ge 2$ such that for
every $N \ge N_0$ and $r > 0$ with $N r^s = 1$, there exist scale factors `a`, deformation
polynomials `Q_poly`, and a convergent constant sequence `c : ℕ → ℝ` such that:
- `a 0 w = 1`, `1 ≤ a k w` for all `k`, and `a (k + 1) w ≤ C₁ * N * sin θ_{w_k}` for all `k`;
- `polyC1IccNorm (Q_poly k w - X) ≤ C_Q * N ^ 2 * r`, `polyC1IccNorm (Q_poly k w - X) ≤ 1 / 2`,
  and `∑_j (Q_poly k w).eval (q_j) = 0` for all `k` and `w`;
- the discrete logarithmic potential at every generation `k + 1` satisfies
  `|N^{k+1} * (g_{k+1}(w) - c_{k+1}) - β_{w_k}| ≤ η`. -/
theorem lemma_finite_order_induction {s η : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) (hη : 0 < η) :
    ∃ C₁ > 0, ∃ C_Q > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {N : ℕ}, N₀ ≤ N → ∀ {r : ℝ}, 0 < r → (N : ℝ) * r ^ s = 1 →
        ∃ (a : ∀ k, (Fin k → Fin N) → ℝ) (Q_poly : ∀ k, (Fin k → Fin N) → ℝ[X]) (c : ℕ → ℝ),
          (∀ w : Fin 0 → Fin N, a 0 w = 1) ∧
          (∀ k (w : Fin k → Fin N), 1 ≤ a k w) ∧
          (∀ k (w : Fin (k + 1) → Fin N),
            a (k + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last k)))) ∧
          (∀ k (w : Fin k → Fin N),
            polyC1IccNorm (Q_poly k w - Polynomial.X) ≤ C_Q * tauParam N r ∧
            polyC1IccNorm (Q_poly k w - Polynomial.X) ≤ 1 / 2 ∧
            ∑ j : Fin N, (Q_poly k w).eval (chebNode N j) = 0) ∧
          (∀ k (w : Fin (k + 1) → Fin N),
            |(N : ℝ) ^ (k + 1) *
              (treeDiscretePotential r a (fun m u t ↦ (Q_poly m u).eval t) (k + 1) w - c (k + 1)) -
              chebProfile N (w (Fin.last k))| ≤ η) ∧
          (∃ c_inf : ℝ, Tendsto c atTop (𝓝 c_inf)) := by
  have h12s : 0 < 1 - 2 * s := by linarith
  set M : ℕ := max 2 (Nat.floor (s / (1 - 2 * s)) + 1)
  have hM : 2 ≤ M := le_max_left _ _
  have hMs : s / (1 - 2 * s) < (M : ℝ) := by
    have h1 : s / (1 - 2 * s) < (Nat.floor (s / (1 - 2 * s)) + 1 : ℝ) :=
      Nat.lt_floor_add_one _
    have h2 : ((Nat.floor (s / (1 - 2 * s)) + 1 : ℕ) : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    push_cast at h2; linarith
  set C₁ : ℝ := 2 * Real.exp (4 * η)
  have hC₁ : 0 < C₁ := by positivity
  -- Non-circular constant selection:
  -- Step 1: `C_Λ` from `lemma_higher_potential` depends ONLY on `M` and `C₁` (never on `C_Q`).
  obtain ⟨C_Λ, hCΛ_pos, hpot_for_CQ⟩ := lemma_higher_potential hM hs0 hs1 hC₁
  -- Step 2: `C_Q`, `C_E`, `N_ren` from `lemma_polynomial_renormalization` (`M, s, C₁, C_Λ`).
  obtain ⟨C_P, hCP_pos, C_Q, hCQ_pos, C_E, hCE_pos, N_ren, hNren_ge, hren⟩ :=
    lemma_polynomial_renormalization hM hs0 hs1 hC₁ hCΛ_pos
  -- Step 3: `N_pot` from `lemma_higher_potential` instantiated at this `C_Q`.
  obtain ⟨N_pot, hNpot_ge, hpot⟩ := hpot_for_CQ hCQ_pos
  -- Step 4: large-`N` thresholds for `C_Q * τ ≤ 1 / 2` and `C_E * N * τ ^ M ≤ η`.
  obtain ⟨N_tau, hNtau_ge, hNtau⟩ := exists_large_N_tau hs0 hs1
    (show 0 < 1 / (2 * C_Q) by positivity)
  obtain ⟨N_err, hNerr_ge, hNerr⟩ := exists_large_N_tau_pow hs0 hs1 hMs
    (show 0 < η / C_E by positivity)
  set N₀ : ℕ := max (max N_ren N_pot) (max N_tau N_err)
  have hN₀_ge : 2 ≤ N₀ := hNren_ge.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C₁, hC₁, C_Q, hCQ_pos, N₀, hN₀_ge, fun {N} hN {r} hr0 hr ↦ ?_⟩
  have hN_ren : N_ren ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_pot : N_pot ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_tau : N_tau ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_err : N_err ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN2 : 2 ≤ N := hN₀_ge.trans hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hCQ_tau : C_Q * tauParam N r ≤ 1 / 2 := by
    have h1 := hNtau hN_tau hr0 hr
    exact (mul_le_mul_of_nonneg_left h1 hCQ_pos.le).trans_eq (by field_simp [hCQ_pos.ne'])
  have hCE_err : C_E * (N : ℝ) * (tauParam N r) ^ M ≤ η := by
    have h1 := hNerr hN_err hr0 hr
    calc C_E * (N : ℝ) * (tauParam N r) ^ M
        = C_E * ((N : ℝ) * (tauParam N r) ^ M) := by ring
      _ ≤ C_E * (η / C_E) := mul_le_mul_of_nonneg_left h1 hCE_pos.le
      _ = η := by field_simp [hCE_pos.ne']
  let a := mainScale N M r η
  let Q_poly := mainDeformPoly N M r η
  let Q := mainDeform N M r η
  let c := potConstSeq N r η
  let err : ∀ k, (Fin (k + 1) → Fin N) → ℝ := fun k w ↦
    (N : ℝ) ^ (k + 1) * (treeDiscretePotential r a Q (k + 1) w - c (k + 1)) -
      chebProfile N (w (Fin.last k))
  have ha0 : ∀ w : Fin 0 → Fin N, a 0 w = 1 := mainScale_zero N M r η
  -- Simultaneous induction on `k`: at stage `k`, we prove:
  -- (1) `|err m w| ≤ η` for all `m ≤ k` and `w : Fin (m + 1) → Fin N`;
  -- (2) `polyC1IccNorm (Q_poly m w - X) ≤ C_Q * τ` and `∑_j (Q_poly m w).eval q_j = 0`
  --     for all `m ≤ k` and `w : Fin m → Fin N`.
  have hind : ∀ k : ℕ,
      (∀ m ≤ k, ∀ w : Fin (m + 1) → Fin N, |err m w| ≤ η) ∧
      (∀ m ≤ k, ∀ w : Fin m → Fin N,
        polyC1IccNorm (Q_poly m w - Polynomial.X) ≤ C_Q * tauParam N r ∧
        ∑ j : Fin N, (Q_poly m w).eval (chebNode N j) = 0) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun m hm w ↦ ?_, fun m hm w ↦ ?_⟩
      · obtain rfl : m = 0 := by omega
        have hg1 : treeDiscretePotential r a Q 1 w = ((N : ℝ))⁻¹ * chebInteraction N (w 0) := by
          rw [treeDiscretePotential_def, pow_one]
          congr 1
          rw [chebInteraction_def]
          refine Finset.sum_bij (fun u _ ↦ u 0)
            (fun u hu ↦ Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp hu).1
              (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact heq), Finset.mem_univ _⟩)
            (fun u₁ _ u₂ _ h ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h)
            (fun l hl ↦ ⟨fun _ ↦ l, Finset.mem_erase.mpr ⟨fun heq ↦
              (Finset.mem_erase.mp hl).1 (congrFun heq 0), Finset.mem_univ _⟩, rfl⟩)
            (fun u _ ↦ ?_)
          have h1 : ∀ z : Fin 1 → Fin N, treePt r a Q 1 z = chebNode N (z 0) := fun z ↦ by
            conv_lhs => rw [← Fin.snoc_init_self z]
            rw [treePt_snoc_eq_add_treeScale, treePt_zero, treeScale_def, ha0, pow_zero,
              mul_one, one_mul, zero_add]
            exact mainDeform_zero N M r η (Fin.init z) (chebNode N (z (Fin.last 0)))
          rw [h1 w, h1 u]
        have herr0 : err 0 w = 0 := by
          dsimp only [err]
          rw [hg1, pow_one, show c 1 = chebInteractionMax N / (N : ℝ) from potConstSeq_one N r η,
            show w (Fin.last 0) = w 0 from rfl, chebProfile_def]
          field_simp [hNpos.ne']; ring
        rw [herr0, abs_zero]; exact hη.le
      · obtain rfl : m = 0 := by omega
        refine ⟨?_, ?_⟩
        · dsimp only [Q_poly]
          rw [mainDeformPoly_zero, sub_self, polyC1IccNorm_zero]
          exact mul_nonneg hCQ_pos.le (tauParam_nonneg N hr0.le)
        · dsimp only [Q_poly]
          simp only [mainDeformPoly_zero, Polynomial.eval_X]
          exact sum_chebNode_eq_zero hN1
    | succ k ih =>
      obtain ⟨ih_err, ih_Q⟩ := ih
      -- Scale bounds up to generation `k + 1` follow from `ih_err`.
      have ha_lo_k1 : ∀ m ≤ k + 1, ∀ w : Fin m → Fin N, 1 ≤ a m w := by
        rintro (_ | m') hm' w
        · rw [ha0]
        · rw [show a (m' + 1) w = scaleChoice N η (w (Fin.last m')) (err m' w) from
            mainScale_succ N M r η m' w]
          exact one_le_scaleChoice hN2 (ih_err m' (by omega) w) _
      have ha_hi_k1 : ∀ m', m' + 1 ≤ k + 1 → ∀ w : Fin (m' + 1) → Fin N,
          a (m' + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last m'))) :=
        fun m' hm' w ↦ by
        rw [show a (m' + 1) w = scaleChoice N η (w (Fin.last m')) (err m' w) from
          mainScale_succ N M r η m' w]
        exact scaleChoice_le hN2 (ih_err m' (by omega) w) _
      -- `Q` hypotheses for generations `< k + 1` (i.e. `≤ k`) follow from `ih_Q`.
      have hQ_C1_lt : ∀ m < k + 1, ∀ w : Fin m → Fin N,
          polyC1IccNorm (Q_poly m w - Polynomial.X) ≤ 1 / 2 := fun m hm w ↦
        (ih_Q m (by omega) w).1.trans hCQ_tau
      have hQ_bdd_lt : ∀ m < k + 1, ∀ w : Fin m → Fin N, ∀ j : Fin N,
          |Q m w (chebNode N j)| ≤ 2 := fun m hm w j ↦
        (poly_eval_bdd_and_bilip (hQ_C1_lt m hm w)).1 (chebNode N j)
          (abs_le.mp (abs_chebNode_le_one j))
      have hQ_bilip_lt : ∀ m < k + 1, ∀ w : Fin m → Fin N, ∀ j l : Fin N,
          |chebNode N j - chebNode N l| / 2 ≤ |Q m w (chebNode N j) - Q m w (chebNode N l)| ∧
          |Q m w (chebNode N j) - Q m w (chebNode N l)| ≤ 2 * |chebNode N j - chebNode N l| :=
        fun m hm w j l ↦ (poly_eval_bdd_and_bilip (hQ_C1_lt m hm w)).2
          (chebNode N j) (abs_le.mp (abs_chebNode_le_one j))
          (chebNode N l) (abs_le.mp (abs_chebNode_le_one l))
      -- Apply `lemma_higher_potential` at generation `k + 1` to bound `|Λ_{k+1, d}(p)|`.
      have hΛ_k1 : ∀ p : Fin (k + 1) → Fin N, ∀ d ∈ Finset.Icc 1 M,
          |scaledDiscreteField r a Q (k + 1) d p| ≤ C_Λ * (N : ℝ) * (tauParam N r) ^ d := by
        intro p d hd
        obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
        exact hpot hN_pot hr0 hr (k + 1) ha0 ha_lo_k1 ha_hi_k1
          (fun m _ w ↦ (Q_poly m w).differentiable.continuous.continuousOn)
          (fun m _ w ↦ (Q_poly m w).differentiable.differentiableOn)
          (fun m hm w t ht ↦ (poly_deriv_sub_one_le (Set.Ioo_subset_Icc_self ht)).trans
            (ih_Q m (by omega) w).1)
          (fun m hm w ↦ (ih_Q m (by omega) w).2)
          (k + 1) (Nat.succ_pos k) le_rfl d hd1 hdM p
      -- Apply `lemma_polynomial_renormalization` at generation `k + 1`.
      obtain ⟨_, hQ_k1_ren, herr_k1_ren⟩ :=
        hren hN_ren hr0 hr ha0 ha_lo_k1 ha_hi_k1 hQ_bdd_lt hQ_bilip_lt hΛ_k1
      have hQ_k1_eq : ∀ p : Fin (k + 1) → Fin N,
          Q_poly (k + 1) p = polyDeform M (fun m ↦ renormPoly r a Q m p) :=
        fun p ↦ mainDeformPoly_succ N M r η k p
      -- Generation `k + 1` deformation matches `Q'` from `lemma_polynomial_renormalization`.
      let Q' : ∀ j, (Fin j → Fin N) → ℝ → ℝ := fun j u ↦
        if h : j = k + 1 then fun t ↦
          (polyDeform M (fun m ↦ renormPoly r a Q m (h ▸ u))).eval t
        else Q j u
      have hQ'_eq : ∀ j, ∀ u : Fin j → Fin N, Q' j u = Q j u := fun j u ↦ by
        dsimp only [Q']
        split_ifs with hj
        · subst hj; funext t; change (polyDeform M (fun m ↦ renormPoly r a Q m u)).eval t =
            (Q_poly (k + 1) u).eval t
          rw [hQ_k1_eq u]
        · rfl
      have hQ'_fun : Q' = Q := by funext j u; exact hQ'_eq j u
      refine ⟨fun m hm w ↦ ?_, fun m hm w ↦ ?_⟩
      · rcases eq_or_lt_of_le hm with rfl | hlt
        · let p : Fin (k + 1) → Fin N := Fin.init w
          let l : Fin N := w (Fin.last (k + 1))
          have hw_eq : w = Fin.snoc p l := (Fin.snoc_init_self w).symm
          have hstep := treeDiscretePotential_sub_parent r a Q hN1 (k + 1) p l
          have hcancel : (N : ℝ) * (chebProfile N (p (Fin.last k)) + err k p) +
              ((N : ℝ) - 1) * Real.log (a (k + 1) p) = (N : ℝ) * η := by
            rw [show a (k + 1) p = scaleChoice N η (p (Fin.last k)) (err k p) from
              mainScale_succ N M r η k p]
            exact scaleChoice_cancel hN2 η (p (Fin.last k)) (err k p)
          have hgp : treeDiscretePotential r a Q (k + 1) p =
              c (k + 1) + ((N : ℝ) ^ (k + 1))⁻¹ * (chebProfile N (p (Fin.last k)) + err k p) := by
            dsimp only [err]
            have hne : (N : ℝ) ^ (k + 1) ≠ 0 := (pow_pos hNpos (k + 1)).ne'
            field_simp [hne]; ring
          have hρp_log : Real.log (treeScale r a (k + 1) p) =
              Real.log (a (k + 1) p) + ((k + 1 : ℕ) : ℝ) * Real.log r := by
            have ha_pos : 0 < a (k + 1) p := lt_of_lt_of_le one_pos (ha_lo_k1 (k + 1) le_rfl p)
            rw [treeScale_def, Real.log_mul ha_pos.ne' (pow_pos hr0 _).ne', Real.log_pow]
          set E_rem : ℝ := (djjDelta1 r a Q (k + 1) p l + djjDelta2 r a Q (k + 1) p l +
              djjDelta3 r a Q (k + 1) p l) -
            (((N : ℝ) - 1) * Real.log (treeScale r a (k + 1) p) + chebInteractionMax N +
              chebProfile N l)
          have hE_le : |E_rem| ≤ C_E * (N : ℝ) * (tauParam N r) ^ M := by
            have h : |(djjDelta1 r a Q' (k + 1) p l + djjDelta2 r a Q' (k + 1) p l +
                  djjDelta3 r a Q' (k + 1) p l) -
                (((N : ℝ) - 1) * Real.log (treeScale r a (k + 1) p) + chebInteractionMax N +
                  chebProfile N l)| ≤ C_E * (N : ℝ) * (tauParam N r) ^ M := herr_k1_ren p l
            rw [hQ'_fun] at h
            exact h
          have herr_eq : err (k + 1) w = E_rem := by
            have hlast : w (Fin.last (k + 1)) = l := rfl
            dsimp only [err]
            rw [hlast, hw_eq]
            have hgw : treeDiscretePotential r a Q (k + 2) (Fin.snoc p l) =
                treeDiscretePotential r a Q (k + 1) p +
                  ((N : ℝ) ^ (k + 2))⁻¹ * (djjDelta1 r a Q (k + 1) p l +
                    djjDelta2 r a Q (k + 1) p l + djjDelta3 r a Q (k + 1) p l) := by
              linarith [hstep]
            have hΔsum : djjDelta1 r a Q (k + 1) p l + djjDelta2 r a Q (k + 1) p l +
                djjDelta3 r a Q (k + 1) p l =
                ((N : ℝ) - 1) * (Real.log (a (k + 1) p) + ((k + 1 : ℕ) : ℝ) * Real.log r) +
                chebInteractionMax N + chebProfile N l + E_rem := by
              dsimp only [E_rem]; rw [hρp_log]; ring
            rw [hgw, hgp, hΔsum, show c (k + 2) = c (k + 1) + ((N : ℝ) ^ (k + 2))⁻¹ *
              (((N : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) * Real.log r + chebInteractionMax N +
                (N : ℝ) * η) from potConstSeq_succ_succ N r η k]
            have hne1 : (N : ℝ) ^ (k + 1) ≠ 0 := (pow_pos hNpos (k + 1)).ne'
            have hne2 : (N : ℝ) ^ (k + 2) ≠ 0 := (pow_pos hNpos (k + 2)).ne'
            have hpow : (N : ℝ) ^ (k + 2) = (N : ℝ) ^ (k + 1) * (N : ℝ) := pow_succ _ _
            have hdiff : (N : ℝ) ^ (k + 2) *
                (c (k + 1) + ((N : ℝ) ^ (k + 1))⁻¹ * (chebProfile N (p (Fin.last k)) + err k p) +
                  ((N : ℝ) ^ (k + 2))⁻¹ *
                    (((N : ℝ) - 1) * (Real.log (a (k + 1) p) + ((k + 1 : ℕ) : ℝ) * Real.log r) +
                      chebInteractionMax N + chebProfile N l + E_rem) -
                  (c (k + 1) + ((N : ℝ) ^ (k + 2))⁻¹ *
                    (((N : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) * Real.log r + chebInteractionMax N +
                      (N : ℝ) * η))) =
                ((N : ℝ) * (chebProfile N (p (Fin.last k)) + err k p) +
                  ((N : ℝ) - 1) * Real.log (a (k + 1) p) - (N : ℝ) * η) +
                chebProfile N l + E_rem := by
              field_simp [hne1, hne2]; rw [hpow]; ring
            rw [hdiff, hcancel]; ring
          rw [herr_eq]
          exact hE_le.trans hCE_err
        · exact ih_err m (by omega) w
      · rcases eq_or_lt_of_le hm with rfl | hlt
        · rw [hQ_k1_eq w]; exact hQ_k1_ren w
        · exact ih_Q m (by omega) w
  have herr_all : ∀ k (w : Fin (k + 1) → Fin N), |err k w| ≤ η := fun k w ↦ (hind k).1 k le_rfl w
  have hQ_all : ∀ k (w : Fin k → Fin N),
      polyC1IccNorm (Q_poly k w - Polynomial.X) ≤ C_Q * tauParam N r ∧
      ∑ j : Fin N, (Q_poly k w).eval (chebNode N j) = 0 := fun k w ↦ (hind k).2 k le_rfl w
  refine ⟨a, Q_poly, c, ha0, ?_, ?_, ?_, herr_all, exists_tendsto_potConstSeq hN2 r η⟩
  · rintro (_ | k) w
    · rw [ha0]
    · rw [show a (k + 1) w = scaleChoice N η (w (Fin.last k)) (err k w) from
        mainScale_succ N M r η k w]
      exact one_le_scaleChoice hN2 (herr_all k w) _
  · intro k w
    rw [show a (k + 1) w = scaleChoice N η (w (Fin.last k)) (err k w) from
      mainScale_succ N M r η k w]
    exact scaleChoice_le hN2 (herr_all k w) _
  · intro k w
    exact ⟨(hQ_all k w).1, (hQ_all k w).1.trans hCQ_tau, (hQ_all k w).2⟩

end FiniteOrderInduction

/-! ### Main Theorems (`thm:main-general-new` and `thm:main`) -/

section MainTheorems

/-- **Main theorem** (`thm:main-general-new`, Section 7): for every $0 < s < 1/2$, there exists a
nonempty compact $s$-Ahlfors regular subset $K \subset \mathbb{R} \subset \mathbb{C}$ (hence
Dirichlet-regular) such that the exterior harmonic measure $\omega^\infty$ of
$\mathbb{C} \setminus K$ with pole at infinity is equivalent on all Borel subsets of $K$ to
$\mathcal{H}^s|_K$, and in particular $\dim_{\mathcal{H}} \omega^\infty = s$. -/
theorem theorem_main_general {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    ∃ (K : Set ℂ) (hreg : IsDirichletRegularCompact K) (hKne : K.Nonempty),
      IsCompact K ∧ (∀ z ∈ K, z.im = 0) ∧ IsAhlforsDavidRegularSet s K ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∀ F : Set ℂ, MeasurableSet F → F ⊆ K →
        ENNReal.ofReal C⁻¹ * (μH[s].restrict K) F ≤ exteriorHarmonicMeasureInf K hreg hKne F ∧
        exteriorHarmonicMeasureInf K hreg hKne F ≤ ENNReal.ofReal C * (μH[s].restrict K) F) ∧
      HasMeasureHausdorffDim (exteriorHarmonicMeasureInf K hreg hKne) (ENNReal.ofReal s) ∧
      measureHausdorffDim (exteriorHarmonicMeasureInf K hreg hKne) = ENNReal.ofReal s := by
  obtain ⟨C₁, hC₁, _, _, N₁, hN₁_ge, hind⟩ := lemma_finite_order_induction hs0 hs1 one_pos
  obtain ⟨N₂, _, htree⟩ := exists_tree_large_N hs0 hs1 hC₁
  set N : ℕ := max N₁ N₂
  have hN1 : N₁ ≤ N := le_max_left _ _
  have hN2 : N₂ ≤ N := le_max_right _ _
  have hN_ge2 : 2 ≤ N := hN₁_ge.trans hN1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set r : ℝ := (N : ℝ) ^ (-(1 / s))
  have hr0 : 0 < r := Real.rpow_pos_of_pos hNpos _
  have hr : (N : ℝ) * r ^ s = 1 := by
    dsimp only [r]
    rw [← Real.rpow_mul hNpos.le, neg_mul, one_div_mul_cancel hs0.ne',
      Real.rpow_neg_one, mul_inv_cancel₀ hNpos.ne']
  obtain ⟨a, Q_poly, c, ha0, ha_lo, ha_hi, hQ_all, herr, ⟨c_inf, hc⟩⟩ := hind hN1 hr0 hr
  let Q : ∀ k, (Fin k → Fin N) → ℝ → ℝ := fun k w t ↦ (Q_poly k w).eval t
  have hQ_bdd : ∀ n (w : Fin n → Fin N) (j : Fin N), |Q n w (chebNode N j)| ≤ 2 :=
    fun n w j ↦ (poly_eval_bdd_and_bilip (hQ_all n w).2.1).1 (chebNode N j)
      (abs_le.mp (abs_chebNode_le_one j))
  have hQ_bilip : ∀ n (w : Fin n → Fin N) (j l : Fin N),
      |chebNode N j - chebNode N l| / 2 ≤ |Q n w (chebNode N j) - Q n w (chebNode N l)| ∧
        |Q n w (chebNode N j) - Q n w (chebNode N l)| ≤ 2 * |chebNode N j - chebNode N l| :=
    fun n w j l ↦ (poly_eval_bdd_and_bilip (hQ_all n w).2.1).2
      (chebNode N j) (abs_le.mp (abs_chebNode_le_one j))
      (chebNode N l) (abs_le.mp (abs_chebNode_le_one l))
  have hsmall := htree hN2 hr0 hr
  obtain ⟨hreg, hKne, hcomp, him, hadr, _, hequiv, hhas, hdim⟩ :=
    treeLimitSet_harmonicMeasure_equiv_and_dim hN_ge2 hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi
      hQ_bdd hsmall hQ_bilip hc herr
  exact ⟨treeLimitSetℂ r a Q, hreg, hKne, hcomp, him, hadr, hequiv, hhas, hdim⟩

/-- **Theorem 1.1** (`thm:main`, Section 1): for every $0 < s < 1/2$, there exists a nonempty
compact $s$-Ahlfors regular subset $K \subset \mathbb{R} \subset \mathbb{C}$ such that the
exterior harmonic measure $\omega^\infty$ of $\mathbb{C} \setminus K$ with pole at infinity
satisfies $\dim_{\mathcal{H}} \omega^\infty = s$ and is equivalent on all Borel subsets of $K$
to $\mathcal{H}^s|_K$. -/
theorem theorem_main {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    ∃ (K : Set ℂ) (hreg : IsDirichletRegularCompact K) (hKne : K.Nonempty),
      IsCompact K ∧ (∀ z ∈ K, z.im = 0) ∧ IsAhlforsDavidRegularSet s K ∧
      measureHausdorffDim (exteriorHarmonicMeasureInf K hreg hKne) = ENNReal.ofReal s ∧
      HasMeasureHausdorffDim (exteriorHarmonicMeasureInf K hreg hKne) (ENNReal.ofReal s) ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∀ F : Set ℂ, MeasurableSet F → F ⊆ K →
        ENNReal.ofReal C⁻¹ * (μH[s].restrict K) F ≤ exteriorHarmonicMeasureInf K hreg hKne F ∧
        exteriorHarmonicMeasureInf K hreg hKne F ≤ ENNReal.ofReal C * (μH[s].restrict K) F) := by
  obtain ⟨K, hreg, hKne, hcomp, him, hadr, hequiv, hhas, hdim⟩ := theorem_main_general hs0 hs1
  exact ⟨K, hreg, hKne, hcomp, him, hadr, hdim, hhas, hequiv⟩

end MainTheorems

end Papers.arxiv_2610_15805
