module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhan Chen, Tao Liu, Jie Huang,
   "Leader-following Consensus over Jointly Connected Switching Networks is Achievable for
   Exponentially Unstable Linear Systems", arXiv:2602.07975 (v1), https://arxiv.org/abs/2602.07975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07975.WeightedGramianControl

import PaperLib.Analysis.Matrix.HilbertCholesky
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Polynomial Gramian Condition-Number Bound and Switched Product Contraction

This module establishes the small-horizon polynomial lower bound for the unweighted
controllability Gramian, the resulting polynomial-in-$\alpha$ closed-loop transient bound for
arbitrary fixed Gramian horizon $t^* > 0$, the abstract switched matrix product contraction
theorem, and the counterexample refuting the exponential-in-$\alpha$ Appendix B upper bound when
$t^* > 2\tau$, all under standard Lean axioms:

1. **Hilbert quadratic form (`hilbertMatrix_quad_eq`)** and **matrix exponential Taylor remainder
   bound (`exp_sub_taylor_norm_le`)**.
2. **Small-horizon polynomial Gramian lower bound (`weightedGramian_zero_poly_lower_bound`)**: for
   any controllable pair $(A, B)$ with $n > 0$, there exist $c_{\mathrm{Gram}} > 0$ and
   $h_0 \in (0, 1)$ such that $x^\top W_c(0, h) x \ge c_{\mathrm{Gram}} h^{2n-1} \|x\|^2$ for all
   $h \in (0, h_0]$.
3. **Polynomial closed-loop transient bound (`exp_closedLoop_norm_poly_le`)**: for any fixed
   $t^* > 0$, restricting the Gramian quadratic lower bound to the sub-horizon $h = 1/\alpha \le
   \min(t^*, h_0)$ yields $\|\mathrm{e}^{t(A - \lambda B K)}\| \le C_{\mathrm{poly}} \alpha^n
   \mathrm{e}^{-\alpha t}$ for all $\alpha \ge \alpha_0$, $\lambda \ge \lambda_H$, and $t \ge 0$.
4. **Switched matrix product contraction (`abstract_switched_product_contraction`)**: combining
   nominal multi-epoch contraction $\|\prod \Psi_r\| \le \theta < 1$ with polynomial-in-$\alpha$
   perturbation decay $\|\Phi_r\| \le C_{\mathrm{poly}} \alpha^n \mathrm{e}^{-\alpha \tau_r}$
   proves $\|\prod (\Psi_r + \Phi_r)\| \le (1 + \theta)/2 < 1$ for sufficiently large $\alpha$.
5. **Appendix B transient-bound counterexample (`errata_appendix_B_C3_bound_gt_one`)**: on the
   controllable scalar unstable system $A = [1]$, $B = [1]$ with $T_c = \tau = 1$,
   $\delta = 1/10$, $\lambda^* = 3/2$, $C_1 = 1$, $\ell = 1$, and $t^* = 4 > 2\tau$, Appendix B's
   quantity $C_3(t^*) \mathrm{e}^{-(\alpha + \lambda^*)\tau}$ formed from
   $C_0(t^*) = \sqrt{\lambda_M/\lambda_m} \mathrm{e}^{\alpha t^*/2} = \mathrm{e}^{2\alpha}$ equals
   $\mathrm{e}^{\alpha} > 1$ for every $\alpha > 0$.

## Main declarations (`Papers.arxiv_2602_07975`)

- `exp_sub_taylor_norm_le`, `weightedGramian_zero_poly_lower_bound`, `exp_closedLoop_norm_poly_le`,
  `abstract_switched_product_contraction`, `errata_appendix_B_C3_bound_gt_one`.

## Source correspondence

- `Leader_Following_Consensus_Unstable_A_ArXiv_0319.tex`
  (`arXiv:2602.07975v1`):
  - Section IV-C: `exp_closedLoop_norm_poly_le`,
    `abstract_switched_product_contraction`.
  - Appendix B:
    `weightedGramian_zero_poly_lower_bound`, `exp_closedLoop_norm_poly_le`,
    `abstract_switched_product_contraction`, `errata_appendix_B_C3_bound_gt_one`.

## Formalization notes

- **Appendix B (proof of Lemma 6, Eqs. (60)–(61), lines 1650–1684 of `arXiv:2602.07975v1`)**:
  In the proof of Lemma 6, the intermediate constant
  $C_3(t^*) = \frac{C_0(t^*) \lceil T_c / \tau \rceil \ell}{C_0(t^*) + C_1}
  \big((C_0(t^*) + C_1)^{\lceil T_c / \tau \rceil} \mathrm{e}^{\lambda^* T_c}\big)^\ell$
  built from Lemma 5's bound $C_0(t^*) = \sqrt{\lambda_M / \lambda_m} \mathrm{e}^{\alpha t^* / 2}$
  grows at rate $\mathrm{e}^{\alpha N_{\max} t^* / 2}$ as $\alpha \to \infty$, where
  $N_{\max} = \lceil T_c / \tau \rceil \ell \ge 1$. Whenever $t^* \ge 2\tau / N_{\max}$ (for
  instance $t^* > 2\tau$ with $N_{\max} = 1$), $C_3(t^*) \mathrm{e}^{-(\alpha + \lambda^*)\tau}$
  does not tend to $0$ as $\alpha \to \infty$; `errata_appendix_B_C3_bound_gt_one` exhibits a
  concrete 1D controllable unstable system satisfying all standing assumptions on which
  $C_1 (\delta \mathrm{e}^{\lambda^* T_c})^\ell + C_3(t^*) \mathrm{e}^{-(\alpha + \lambda^*)\tau}
  > 1$ for every $\alpha > 0$. Lemma 6 and Theorem 1 themselves remain true as stated for every
  $t^* > 0$: restricting $W_c(\alpha, t^*) \succeq W_c(\alpha, 1/\alpha)$ for $\alpha \ge 1/t^*$
  replaces $\mathrm{e}^{\alpha t^* / 2}$ by the polynomial factor $C_{\mathrm{poly}} \alpha^n$
  (`exp_closedLoop_norm_poly_le`), and $\alpha^{n(K_{\max}+1)} \mathrm{e}^{-\alpha \tau} \to 0$
  restores contraction for all sufficiently large $\alpha$
  (`abstract_switched_product_contraction`).
-/

public section

open Filter MeasureTheory Topology
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2602_07975

/-! ### 1. Polynomial Gramian Lower Bound and Closed-Loop Transient Estimate -/

section PolynomialBoundAndContraction

private lemma dotProduct_self_nonneg' {d : ℕ} (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma continuous_dotProduct_self {m : ℕ} {f : ℝ → Fin m → ℝ} (hf : Continuous f) :
    Continuous fun s : ℝ ↦ f s ⬝ᵥ f s := by
  change Continuous fun s : ℝ ↦ ∑ i : Fin m, f s i * f s i; fun_prop

private lemma continuous_exp_smul_transpose_mulVec {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) :
    Continuous fun s : ℝ ↦ Bᵀ *ᵥ (NormedSpace.exp ((-s) • ((1 / 2 : ℝ) • A)ᵀ) *ᵥ x) := by
  let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  have hexp : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • ((1 / 2 : ℝ) • A)ᵀ) :=
    NormedSpace.exp_continuous.comp (continuous_id.neg.smul continuous_const)
  refine continuous_pi fun i ↦ ?_
  change Continuous fun s : ℝ ↦
    ∑ j : Fin n, Bᵀ i j * ∑ k : Fin n, NormedSpace.exp ((-s) • ((1 / 2 : ℝ) • A)ᵀ) j k * x k
  fun_prop

private lemma hilbertMatrix_quad_eq {n : ℕ} (c : Fin n → ℝ) :
    c ⬝ᵥ (Matrix.hilbertMatrix ℝ n *ᵥ c) =
      ∫ u in (0 : ℝ)..1, (∑ k : Fin n, c k * u ^ (k : ℕ)) ^ 2 := by
  have hint_jk (j k : Fin n) :
      IntervalIntegrable (fun u : ℝ ↦ (c j * u ^ (j : ℕ)) * (c k * u ^ (k : ℕ))) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦
      (c j * u ^ (j : ℕ)) * (c k * u ^ (k : ℕ))).intervalIntegrable 0 1
  have hint_k (j : Fin n) :
      IntervalIntegrable (fun u : ℝ ↦ ∑ k : Fin n, (c j * u ^ (j : ℕ)) * (c k * u ^ (k : ℕ)))
        volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦
      ∑ k : Fin n, (c j * u ^ (j : ℕ)) * (c k * u ^ (k : ℕ))).intervalIntegrable 0 1
  have hentry (j k : Fin n) :
      Matrix.hilbertMatrix ℝ n j k = ∫ u in (0 : ℝ)..1, u ^ ((j : ℕ) + (k : ℕ)) := by
    rw [Matrix.hilbertMatrix_apply, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero, one_div]
    congr 1; push_cast; ring
  have h1 : c ⬝ᵥ (Matrix.hilbertMatrix ℝ n *ᵥ c) =
      ∑ j : Fin n, ∑ k : Fin n,
        ∫ u in (0 : ℝ)..1, (c j * u ^ (j : ℕ)) * (c k * u ^ (k : ℕ)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hentry j k, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [pow_add]; ring
  rw [h1, Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_finsetSum fun k _ ↦
    hint_jk j k).symm, ← intervalIntegral.integral_finsetSum fun j _ ↦ hint_k j]
  exact intervalIntegral.integral_congr fun u _ ↦ by
    simp only [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

/-- Operator-norm remainder bound for the degree-$(n-1)$ Taylor truncation of $\mathrm{e}^{s M}$
on $s \in [0, 1]$. -/
theorem exp_sub_taylor_norm_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖NormedSpace.exp (s • M) -
        ∑ k ∈ Finset.range n, ((k.factorial : ℝ)⁻¹ * s ^ k) • M ^ k‖ ≤
      s ^ n * (‖M‖ ^ n / (n.factorial : ℝ) * Real.exp ‖M‖) := by
  let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  have hsum : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • (s • M) ^ k)
      (NormedSpace.exp (s • M)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact ((NormedSpace.expSeries_summable (𝕂 := ℝ) (s • M)).congr
      fun k ↦ NormedSpace.expSeries_apply_eq (s • M) k).hasSum
  have hsplit := hsum.summable.sum_add_tsum_nat_add n
  rw [hsum.tsum_eq, Finset.sum_congr rfl fun k _ ↦ by rw [smul_pow, smul_smul]] at hsplit
  rw [(eq_sub_iff_add_eq'.mpr hsplit).symm]
  have hbound : ∀ j : ℕ,
      ‖((j + n).factorial : ℝ)⁻¹ • (s • M) ^ (j + n)‖ ≤
        (s ^ n * (‖M‖ ^ n / (n.factorial : ℝ))) * (‖M‖ ^ j / (j.factorial : ℝ)) := by
    intro j
    have hpow_M : ∀ k : ℕ, ‖M ^ k‖ ≤ ‖M‖ ^ k := fun k ↦ by
      induction k with
      | zero => simpa only [pow_zero] using Matrix.l2_opNorm_one_le
      | succ k ih =>
        rw [pow_succ, pow_succ]
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
    have hfact_nat : j.factorial * n.factorial ≤ (j + n).factorial := by
      have hch : 1 ≤ (j + n).choose j := Nat.choose_pos (Nat.le_add_right j n)
      calc j.factorial * n.factorial = 1 * j.factorial * n.factorial := by ring
        _ ≤ (j + n).choose j * j.factorial * n.factorial := by gcongr
        _ = (j + n).factorial := by simpa only [Nat.add_sub_cancel_left] using
            Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j n)
    have hinv : ((j + n).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ * (j.factorial : ℝ)⁻¹ := by
      rw [← mul_inv, mul_comm (n.factorial : ℝ)]
      exact inv_anti₀ (by positivity) (by exact_mod_cast hfact_nat)
    have hpow_s : s ^ (j + n) ≤ s ^ n :=
      (pow_add s j n).symm ▸ mul_le_of_le_one_left (pow_nonneg hs0 n) (pow_le_one₀ hs0 hs1)
    rw [smul_pow, smul_smul, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg hs0 _))]
    calc ((j + n).factorial : ℝ)⁻¹ * s ^ (j + n) * ‖M ^ (j + n)‖
        ≤ ((n.factorial : ℝ)⁻¹ * (j.factorial : ℝ)⁻¹) * s ^ n * ‖M‖ ^ (j + n) :=
          mul_le_mul (mul_le_mul hinv hpow_s (pow_nonneg hs0 _) (by positivity))
            (hpow_M (j + n)) (norm_nonneg _) (by positivity)
      _ = (s ^ n * (‖M‖ ^ n / (n.factorial : ℝ))) * (‖M‖ ^ j / (j.factorial : ℝ)) := by
          rw [pow_add]; ring
  have hsum_rhs : Summable fun j : ℕ ↦
      (s ^ n * (‖M‖ ^ n / (n.factorial : ℝ))) * (‖M‖ ^ j / (j.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ‖M‖).mul_left _
  have hsum_lhs := hsum_rhs.of_nonneg_of_le (fun j ↦ norm_nonneg _) hbound
  refine (norm_tsum_le_tsum_norm hsum_lhs).trans
    ((hsum_lhs.tsum_le_tsum hbound hsum_rhs).trans_eq ?_)
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ, ← mul_assoc]
  congr 1; congr 1; funext j; rw [smul_eq_mul, div_eq_inv_mul, mul_comm]

private lemma rect_l2_opNorm_mulVec_dotProduct_le {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) ≤ ‖Q‖ ^ 2 * (x ⬝ᵥ x) := by
  let xlp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  rw [← show ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (Q *ᵥ x)‖ ^ 2 = (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) from by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq],
    ← show ‖xlp‖ ^ 2 = x ⬝ᵥ x from by
      rw [EuclideanSpace.norm_sq_eq]; simp [xlp, dotProduct, sq], ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Q.l2_opNorm_mulVec xlp) 2

/-- Small-horizon polynomial lower bound for `weightedGramian A B 0 h`: when `0 < n` and
`(A, B)` is controllable, there exist `cGram > 0` and `h₀ ∈ Set.Ioo 0 1` such that for all
`h ∈ Set.Ioc 0 h₀` and `x : Fin n → ℝ`,
`cGram * h ^ (2 * n - 1) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (weightedGramian A B 0 h *ᵥ x)`. -/
theorem weightedGramian_zero_poly_lower_bound {n m : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) :
    ∃ cGram > 0, ∃ h₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ x : Fin n → ℝ,
        cGram * h ^ (2 * n - 1) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (weightedGramian A B 0 h *ᵥ x) := by
  let M : Matrix (Fin n) (Fin n) ℝ := -(1 / 2 : ℝ) • Aᵀ
  have hMT_ctrl : Matrix.IsControllable Mᵀ B := by
    rw [show Mᵀ = -(1 / 2 : ℝ) • A by simp [M]]
    exact isControllable_smul_left (by norm_num) hctrl
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.controllabilityGramian Mᵀ B n
  have hG : G.PosDef := by
    simpa only [G, Fintype.card_fin] using
      Matrix.isControllable_iff_posDef_controllabilityGramian_card.mp hMT_ctrl
  obtain ⟨γ, hγ, hG_lo⟩ := exists_pos_forall_mul_dotProduct_le hn hG
  obtain ⟨η, hη, hH_lo⟩ := exists_pos_forall_mul_dotProduct_le hn (Matrix.posDef_hilbertMatrix n)
  let cP : ℝ := η * γ / (((n - 1).factorial : ℝ) ^ 2)
  have hcP : 0 < cP := by positivity
  let CR : ℝ := ‖Bᵀ‖ * (‖M‖ ^ n / (n.factorial : ℝ) * Real.exp ‖M‖)
  let h₀ : ℝ := min (1 / 2 : ℝ) (Real.sqrt ((2 * (n : ℝ) + 1) * cP / (4 * (CR ^ 2 + 1))))
  have hh₀_lt : h₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨cP / 4, by positivity, h₀, ⟨lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity)),
    hh₀_lt⟩, fun h ⟨hh_pos, hh_le_h₀⟩ x ↦ ?_⟩
  have hh_le_one : h ≤ 1 := hh_le_h₀.trans hh₀_lt.le
  rw [weightedGramian_def, Matrix.dotProduct_weightedControllabilityGramian_mulVec
    ((1 / 2 : ℝ) • A) B hh_pos.le (S := fun s ↦ Real.exp (-(0 : ℝ) * s)) (by fun_prop) x]
  let Pmat : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦
    ∑ k ∈ Finset.range n, ((k.factorial : ℝ)⁻¹ * s ^ k) • M ^ k
  let px : ℝ → Fin m → ℝ := fun s ↦ Bᵀ *ᵥ (Pmat s *ᵥ x)
  let rx : ℝ → Fin m → ℝ := fun s ↦ Bᵀ *ᵥ ((NormedSpace.exp (s • M) - Pmat s) *ᵥ x)
  have hexp_eq (s : ℝ) : (-s) • ((1 / 2 : ℝ) • A)ᵀ = s • M := by ext i j; simp [M]
  have hdecomp (s : ℝ) :
      Bᵀ *ᵥ (NormedSpace.exp ((-s) • ((1 / 2 : ℝ) • A)ᵀ) *ᵥ x) = px s + rx s := by
    rw [hexp_eq s]; dsimp only [px, rx]
    rw [← Matrix.mulVec_add, ← Matrix.add_mulVec, add_sub_cancel]
  have hpt_ineq (s : ℝ) :
      (1 / 2 : ℝ) * (px s ⬝ᵥ px s) - (rx s ⬝ᵥ rx s) ≤ (px s + rx s) ⬝ᵥ (px s + rx s) := by
    have hnonneg : 0 ≤ (px s + (2 : ℝ) • rx s) ⬝ᵥ (px s + (2 : ℝ) • rx s) :=
      dotProduct_self_nonneg' _
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (rx s) (px s)] at hnonneg ⊢; linarith
  have hpx_cont : Continuous px := continuous_pi fun i ↦ by
    change Continuous fun s : ℝ ↦ ∑ j : Fin n, Bᵀ i j *
      ((∑ k ∈ Finset.range n, (((k.factorial : ℝ)⁻¹ * s ^ k) • M ^ k)) *ᵥ x) j
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    fun_prop
  have hrx_cont : Continuous rx := by
    rw [show rx = fun s ↦ Bᵀ *ᵥ (NormedSpace.exp ((-s) • ((1 / 2 : ℝ) • A)ᵀ) *ᵥ x) - px s from
      funext fun s ↦ by rw [hdecomp s, add_sub_cancel_left]]
    exact (continuous_exp_smul_transpose_mulVec A B x).sub hpx_cont
  have hint_px : IntervalIntegrable (fun s : ℝ ↦ (1 / 2 : ℝ) * (px s ⬝ᵥ px s)) volume 0 h :=
    (continuous_const.mul (continuous_dotProduct_self hpx_cont)).intervalIntegrable 0 h
  have hint_rx : IntervalIntegrable (fun s : ℝ ↦ rx s ⬝ᵥ rx s) volume 0 h :=
    (continuous_dotProduct_self hrx_cont).intervalIntegrable 0 h
  have hint_tot : IntervalIntegrable
      (fun s : ℝ ↦ Real.exp (-(0 : ℝ) * s) * ((px s + rx s) ⬝ᵥ (px s + rx s))) volume 0 h :=
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(0 : ℝ) * s)).mul
      (continuous_dotProduct_self (hpx_cont.add hrx_cont))).intervalIntegrable 0 h
  have hint_mono :
      (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..h, px s ⬝ᵥ px s) - (∫ s in (0 : ℝ)..h, rx s ⬝ᵥ rx s) ≤
        ∫ s in (0 : ℝ)..h, Real.exp (-(0 : ℝ) * s) * ((px s + rx s) ⬝ᵥ (px s + rx s)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint_px hint_rx]
    exact intervalIntegral.integral_mono_on hh_pos.le (hint_px.sub hint_rx) hint_tot fun s _ ↦ by
      simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using hpt_ineq s
  have hrx_int_bound : (∫ s in (0 : ℝ)..h, rx s ⬝ᵥ rx s) ≤
      (CR ^ 2 / (2 * (n : ℝ) + 1)) * h ^ (2 * n + 1) * (x ⬝ᵥ x) := by
    have hpt_rx : ∀ s ∈ Set.Icc (0 : ℝ) h, rx s ⬝ᵥ rx s ≤ CR ^ 2 * (x ⬝ᵥ x) * s ^ (2 * n) := by
      intro s hs
      have h4 : ‖Bᵀ * (NormedSpace.exp (s • M) - Pmat s)‖ ≤ CR * s ^ n :=
        (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_left
          (exp_sub_taylor_norm_le M hs.1 (hs.2.trans hh_le_one)) (norm_nonneg _)).trans_eq
          (by dsimp only [CR]; ring))
      calc rx s ⬝ᵥ rx s
          ≤ ‖Bᵀ * (NormedSpace.exp (s • M) - Pmat s)‖ ^ 2 * (x ⬝ᵥ x) := by
            simpa only [rx, ← Matrix.mulVec_mulVec] using
              rect_l2_opNorm_mulVec_dotProduct_le (Bᵀ * (NormedSpace.exp (s • M) - Pmat s)) x
        _ ≤ (CR * s ^ n) ^ 2 * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) h4 2) (dotProduct_self_nonneg' x)
        _ = CR ^ 2 * (x ⬝ᵥ x) * s ^ (2 * n) := by rw [mul_pow, ← pow_mul, mul_comm n 2]; ring
    have himono := intervalIntegral.integral_mono_on hh_pos.le hint_rx
      ((by fun_prop : Continuous fun s : ℝ ↦ CR ^ 2 * (x ⬝ᵥ x) * s ^ (2 * n)).intervalIntegrable
        0 h) hpt_rx
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero (2 * n)),
      sub_zero] at himono
    push_cast at himono; exact himono.trans_eq (by ring)
  have hpx_int_bound : cP * h ^ (2 * n - 1) * (x ⬝ᵥ x) ≤ ∫ s in (0 : ℝ)..h, px s ⬝ᵥ px s := by
    have hscale : (∫ s in (0 : ℝ)..h, px s ⬝ᵥ px s) =
        h * ∫ u in (0 : ℝ)..1, px (h * u) ⬝ᵥ px (h * u) := by
      have hcomp := intervalIntegral.integral_comp_mul_left (fun s ↦ px s ⬝ᵥ px s) hh_pos.ne'
        (a := (0 : ℝ)) (b := 1)
      rw [mul_zero, mul_one, smul_eq_mul] at hcomp
      simpa only [← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul] using
        (congrArg (h * ·) hcomp).symm
    have hpx_coord (u : ℝ) (i : Fin m) : px (h * u) i = ∑ k : Fin n,
        (((k : ℕ).factorial : ℝ)⁻¹ * h ^ (k : ℕ) * (Bᵀ *ᵥ (M ^ (k : ℕ) *ᵥ x)) i) *
          u ^ (k : ℕ) := by
      rw [show px (h * u) = ∑ k : Fin n, (((k : ℕ).factorial : ℝ)⁻¹ * h ^ (k : ℕ) *
          u ^ (k : ℕ)) • (Bᵀ *ᵥ (M ^ (k : ℕ) *ᵥ x)) from by
        dsimp only [px, Pmat]
        rw [← Fin.sum_univ_eq_sum_range, Matrix.sum_mulVec, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.smul_mulVec, Matrix.mulVec_smul, mul_pow]; congr 1; ring]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum_int : (∫ u in (0 : ℝ)..1, px (h * u) ⬝ᵥ px (h * u)) =
        ∑ i : Fin m, ∫ u in (0 : ℝ)..1, (px (h * u) i) ^ 2 := by
      have hint_i (i : Fin m) :
          IntervalIntegrable (fun u : ℝ ↦ px (h * u) i * px (h * u) i) volume 0 1 := by
        have hc : Continuous fun u : ℝ ↦ px (h * u) i :=
          (continuous_apply i).comp (hpx_cont.comp (continuous_const.mul continuous_id))
        exact (hc.mul hc).intervalIntegrable 0 1
      have heq_sum : (∫ u in (0 : ℝ)..1, px (h * u) ⬝ᵥ px (h * u)) =
          ∫ u in (0 : ℝ)..1, ∑ i : Fin m, px (h * u) i * px (h * u) i :=
        intervalIntegral.integral_congr fun u _ ↦ by simp [dotProduct]
      rw [heq_sum, intervalIntegral.integral_finsetSum fun i _ ↦ hint_i i]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [sq]
    have hhilb_i (i : Fin m) :
        η * ∑ k : Fin n, (((k : ℕ).factorial : ℝ)⁻¹ * h ^ (k : ℕ) *
          (Bᵀ *ᵥ (M ^ (k : ℕ) *ᵥ x)) i) ^ 2 ≤ ∫ u in (0 : ℝ)..1, (px (h * u) i) ^ 2 := by
      let ci : Fin n → ℝ := fun k ↦
        ((k : ℕ).factorial : ℝ)⁻¹ * h ^ (k : ℕ) * (Bᵀ *ᵥ (M ^ (k : ℕ) *ᵥ x)) i
      have hci_quad : ci ⬝ᵥ (Matrix.hilbertMatrix ℝ n *ᵥ ci) =
          ∫ u in (0 : ℝ)..1, (px (h * u) i) ^ 2 := by
        rw [hilbertMatrix_quad_eq ci]
        exact intervalIntegral.integral_congr fun u _ ↦ by rw [hpx_coord u i]
      rw [← hci_quad, ← show ci ⬝ᵥ ci = ∑ k : Fin n, (ci k) ^ 2 by simp [dotProduct, sq]]
      exact hH_lo ci
    have hsum_ge : η * (((n - 1).factorial : ℝ) ^ 2)⁻¹ * h ^ (2 * (n - 1)) * (x ⬝ᵥ (G *ᵥ x)) ≤
        ∫ u in (0 : ℝ)..1, px (h * u) ⬝ᵥ px (h * u) := by
      have hsum_k : (∑ k : Fin n, η * (((k : ℕ).factorial : ℝ)⁻¹ * h ^ (k : ℕ)) ^ 2 *
            ((Bᵀ *ᵥ (M ^ (k : ℕ) *ᵥ x)) ⬝ᵥ (Bᵀ *ᵥ (M ^ (k : ℕ) *ᵥ x)))) ≤
            ∫ u in (0 : ℝ)..1, px (h * u) ⬝ᵥ px (h * u) := by
        rw [hsum_int, show (∑ k : Fin n, η * (((k : ℕ).factorial : ℝ)⁻¹ * h ^ (k : ℕ)) ^ 2 *
              ((Bᵀ *ᵥ (M ^ (k : ℕ) *ᵥ x)) ⬝ᵥ (Bᵀ *ᵥ (M ^ (k : ℕ) *ᵥ x)))) =
            ∑ i : Fin m, η * ∑ k : Fin n, (((k : ℕ).factorial : ℝ)⁻¹ * h ^ (k : ℕ) *
              (Bᵀ *ᵥ (M ^ (k : ℕ) *ᵥ x)) i) ^ 2 from by
            simp only [dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring]
        exact Finset.sum_le_sum fun i _ ↦ hhilb_i i
      rw [show x ⬝ᵥ (G *ᵥ x) =
          ∑ k : Fin n, (Bᵀ *ᵥ (M ^ (k : ℕ) *ᵥ x)) ⬝ᵥ (Bᵀ *ᵥ (M ^ (k : ℕ) *ᵥ x)) from by
        dsimp only [G]; rw [Matrix.dotProduct_controllabilityGramian_mulVec,
          Matrix.transpose_transpose, ← Fin.sum_univ_eq_sum_range], Finset.mul_sum]
      refine (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_
        (dotProduct_self_nonneg' _)).trans hsum_k
      have hinv_le : (((n - 1).factorial : ℝ) ^ 2)⁻¹ ≤ (((k : ℕ).factorial : ℝ) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_sub_one_of_lt k.isLt))) 2)
      rw [show η * (((k : ℕ).factorial : ℝ)⁻¹ * h ^ (k : ℕ)) ^ 2 =
        η * ((((k : ℕ).factorial : ℝ) ^ 2)⁻¹ * h ^ (2 * (k : ℕ))) from by
          rw [mul_pow, ← inv_pow, ← pow_mul, mul_comm (k : ℕ) 2], mul_assoc η]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hinv_le (pow_le_pow_of_le_one hh_pos.le
        hh_le_one (by omega)) (pow_nonneg hh_pos.le _) (by positivity)) hη.le
    rw [hscale]
    refine ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hG_lo x) (by positivity))
      hh_pos.le).trans' ?_).trans (mul_le_mul_of_nonneg_left hsum_ge hh_pos.le)
    rw [← show 2 * (n - 1) + 1 = 2 * n - 1 by omega, pow_succ]; dsimp only [cP]; ring_nf; rfl
  have hCR_h2 : (CR ^ 2 / (2 * (n : ℝ) + 1)) * h ^ (2 * n + 1) ≤ (cP / 4) * h ^ (2 * n - 1) := by
    have hsq_le : h ^ 2 ≤ (2 * (n : ℝ) + 1) * cP / (4 * (CR ^ 2 + 1)) :=
      (pow_le_pow_left₀ hh_pos.le (hh_le_h₀.trans (min_le_right _ _)) 2).trans_eq
        (Real.sq_sqrt (by positivity))
    have hCR_le : CR ^ 2 * h ^ 2 ≤ (2 * (n : ℝ) + 1) * cP / 4 := by
      have hne : CR ^ 2 + 1 ≠ 0 := by positivity
      exact ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg h)).trans
        (mul_le_mul_of_nonneg_left hsq_le (by positivity))).trans_eq (by field_simp [hne])
    rw [show h ^ (2 * n + 1) = h ^ 2 * h ^ (2 * n - 1) by
      rw [← pow_add, show 2 + (2 * n - 1) = 2 * n + 1 by omega]]
    have hdiv_le : CR ^ 2 * h ^ 2 / (2 * (n : ℝ) + 1) ≤ cP / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    exact (mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg hh_pos.le _)).trans_eq' (by ring)
  have htot : (∫ s in (0 : ℝ)..h, Real.exp (-(0 : ℝ) * s) * ((px s + rx s) ⬝ᵥ (px s + rx s))) =
      ∫ s in (0 : ℝ)..h, Real.exp (-(0 : ℝ) * s) *
        ((Bᵀ *ᵥ (NormedSpace.exp ((-s) • ((1 / 2 : ℝ) • A)ᵀ) *ᵥ x)) ⬝ᵥ
          (Bᵀ *ᵥ (NormedSpace.exp ((-s) • ((1 / 2 : ℝ) • A)ᵀ) *ᵥ x))) :=
    intervalIntegral.integral_congr fun s _ ↦ by rw [hdecomp s]
  change cP / 4 * h ^ (2 * n - 1) * (x ⬝ᵥ x) ≤
    ∫ s in (0 : ℝ)..h, Real.exp (-(0 : ℝ) * s) *
      ((Bᵀ *ᵥ (NormedSpace.exp ((-s) • ((1 / 2 : ℝ) • A)ᵀ) *ᵥ x)) ⬝ᵥ
        (Bᵀ *ᵥ (NormedSpace.exp ((-s) • ((1 / 2 : ℝ) • A)ᵀ) *ᵥ x)))
  rw [← htot]
  have hrx_scaled :=
    hrx_int_bound.trans (mul_le_mul_of_nonneg_right hCR_h2 (dotProduct_self_nonneg' x))
  linarith

private lemma weightedGramian_quad_mono_horizon {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {α h tStar : ℝ} (hh : 0 ≤ h) (hht : h ≤ tStar) (x : Fin n → ℝ) :
    x ⬝ᵥ (weightedGramian A B α h *ᵥ x) ≤ x ⬝ᵥ (weightedGramian A B α tStar *ᵥ x) := by
  simp_rw [weightedGramian_def]
  rw [Matrix.dotProduct_weightedControllabilityGramian_mulVec ((1 / 2 : ℝ) • A) B hh
      (S := fun s ↦ Real.exp (-α * s)) (by fun_prop) x,
    Matrix.dotProduct_weightedControllabilityGramian_mulVec ((1 / 2 : ℝ) • A) B (hh.trans hht)
      (S := fun s ↦ Real.exp (-α * s)) (by fun_prop) x]
  let u : ℝ → Fin m → ℝ := fun s ↦ Bᵀ *ᵥ (NormedSpace.exp ((-s) • ((1 / 2 : ℝ) • A)ᵀ) *ᵥ x)
  let g : ℝ → ℝ := fun s ↦ Real.exp (-α * s) * (u s ⬝ᵥ u s)
  have hg_cont : Continuous g := (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-α * s)).mul
    (continuous_dotProduct_self (continuous_exp_smul_transpose_mulVec A B x))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg_cont.intervalIntegrable 0 h) (hg_cont.intervalIntegrable h tStar)
  have hnonneg : 0 ≤ ∫ s in h..tStar, g s := by
    rw [intervalIntegral.integral_of_le (μ := volume) hht]
    exact MeasureTheory.integral_nonneg fun s ↦
      mul_nonneg (Real.exp_pos _).le (dotProduct_self_nonneg' (u s))
  change (∫ s in (0 : ℝ)..h, g s) ≤ ∫ s in (0 : ℝ)..tStar, g s
  linarith

/-- Polynomial transient bound for `feedbackGain A B α tStar μ` as $\alpha \to \infty$:
there exist `Cpoly > 0` and `α₀ ≥ 1` such that for all `α ≥ α₀`, `lam ≥ lamH`, and `t ≥ 0`,
`‖exp (t • (A - lam • (B * feedbackGain A B α tStar μ)))‖ ≤ Cpoly * α ^ n * exp (-α * t)`. -/
theorem exp_closedLoop_norm_poly_le {n m : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : Matrix.IsControllable A B) {tStar μ lamH : ℝ}
    (htStar : 0 < tStar) (hlam : 0 < lamH) (hμ : 1 / lamH ≤ μ) :
    ∃ Cpoly > 0, ∃ α₀ ≥ (1 : ℝ), ∀ α ≥ α₀, ∀ lam ≥ lamH, ∀ t ≥ (0 : ℝ),
      ‖NormedSpace.exp (t • (A - lam • (B * feedbackGain A B α tStar μ)))‖ ≤
        Cpoly * α ^ n * Real.exp (-α * t) := by
  have : NeZero (Fintype.card (Fin n)) := ⟨by simpa using hn.ne'⟩
  obtain ⟨cGram, hcGram, h₀, hh₀, hgram_lo⟩ := weightedGramian_zero_poly_lower_bound hn hctrl
  let hH₀ := Matrix.isHermitian_iff_isSymm.mpr (isSymm_weightedGramian A B 0 tStar)
  let lamMax : ℝ := hH₀.eigenvalues₀ (Fin.mk 0 (by simpa using hn))
  obtain ⟨hmin_pos, hmin_max, _, _⟩ := exp_closedLoop_norm_le hn hctrl le_rfl htStar hlam hμ
  have hmax_pos : 0 < lamMax := hmin_pos.trans_le hmin_max
  let Cpoly : ℝ := Real.sqrt (Real.exp 1 * lamMax / cGram)
  let α₀ : ℝ := max (1 : ℝ) (max (1 / tStar) (1 / h₀))
  refine ⟨Cpoly, Real.sqrt_pos.mpr (by positivity), α₀, le_max_left _ _,
    fun α hα lam hlam_le t ht ↦ ?_⟩
  have hα_ge1 : 1 ≤ α := (le_max_left _ _).trans hα
  have hα_pos : 0 < α := zero_lt_one.trans_le hα_ge1
  let h : ℝ := 1 / α
  have hh_pos : 0 < h := one_div_pos.mpr hα_pos
  have hh_le_tStar : h ≤ tStar :=
    (one_div_le htStar hα_pos).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hα))
  have hh_le_h₀ : h ≤ h₀ :=
    (one_div_le hh₀.1 hα_pos).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hα))
  have hWα : (weightedGramian A B α tStar).PosDef := posDef_weightedGramian hctrl hα_pos.le htStar
  let cLo : ℝ := Real.exp (-1) * cGram * h ^ (2 * n - 1)
  have hLo : ∀ u : Fin n → ℝ,
      cLo * (u ⬝ᵥ u) ≤ u ⬝ᵥ (weightedGramian A B α tStar *ᵥ u) := fun u ↦ by
    obtain ⟨hsand, _⟩ := weightedGramian_sandwich A B hα_pos.le hh_pos u
    rw [show -α * h = -1 by dsimp only [h]; field_simp [hα_pos.ne']] at hsand
    exact ((show cLo * (u ⬝ᵥ u) = Real.exp (-1) * (cGram * h ^ (2 * n - 1) * (u ⬝ᵥ u)) from by
        dsimp only [cLo]; ring).trans_le (mul_le_mul_of_nonneg_left
        (hgram_lo h ⟨hh_pos, hh_le_h₀⟩ u) (Real.exp_pos _).le)).trans
      (hsand.trans (weightedGramian_quad_mono_horizon A B hh_pos.le hh_le_tStar (α := α) u))
  have hHi : ∀ u : Fin n → ℝ,
      u ⬝ᵥ (weightedGramian A B α tStar *ᵥ u) ≤ lamMax * (u ⬝ᵥ u) := fun u ↦
    (weightedGramian_sandwich A B hα_pos.le htStar u).2.trans
      (le_eigenvalues₀_zero_dotProduct_mulVec hn (isSymm_weightedGramian A B 0 tStar) u)
  refine (exp_closedLoop_norm_le_of_quad_bounds hlam hμ (by positivity) hmax_pos hWα hLo hHi
    lam hlam_le t ht).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [show lamMax / cLo = (Real.exp 1 * lamMax / cGram) * α ^ (2 * n - 1) from by
      dsimp only [cLo, h]; rw [Real.exp_neg, one_div_pow]; field_simp [hcGram.ne', hα_pos.ne'],
    Real.sqrt_mul (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, pow_add, pow_one, mul_comm 2 (n - 1),
    pow_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hα_pos.le _)]
  have hsqrt_le : Real.sqrt α ≤ α := (sq_le_sq₀ (Real.sqrt_nonneg α) hα_pos.le).mp
    ((Real.sq_sqrt hα_pos.le).trans_le ((le_mul_of_one_le_left hα_pos.le hα_ge1).trans_eq
      (sq α).symm))
  exact (mul_le_mul_of_nonneg_left hsqrt_le (pow_nonneg hα_pos.le _)).trans_eq
    (by rw [← pow_succ, show (n - 1) + 1 = n by omega])

private lemma prod_ico_exp_bound {d : ℕ} (F : ℕ → Matrix (Fin d) (Fin d) ℝ) (dt : ℕ → ℝ)
    {Mα lamStar : ℝ} (u v : ℕ)
    (hF : ∀ r ∈ Finset.Ico u v, ‖F r‖ ≤ Mα * Real.exp (lamStar * dt r)) :
    (∏ r ∈ Finset.Ico u v, ‖F r‖) ≤
      Mα ^ (v - u) * Real.exp (lamStar * ∑ r ∈ Finset.Ico u v, dt r) :=
  (show (∏ r ∈ Finset.Ico u v, ‖F r‖) ≤ ∏ r ∈ Finset.Ico u v, Mα * Real.exp (lamStar * dt r) by
    gcongr with r hr; exact hF r hr).trans_eq (by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, ← Real.exp_sum,
      ← Finset.mul_sum])

/-- Abstract switched matrix product contraction lemma: if the nominal product `leftProd Ψ a b`
has norm at most `θ < 1` and the perturbation terms `Φ r` decay like
`Cpoly * α ^ n * exp (-α * dt r)` with uniform dwell-time lower bound `τ > 0` and horizon sum
bound `Tc * ℓ`, then for sufficiently large `α` the perturbed product has norm at most
`(1 + θ) / 2 < 1`. -/
theorem abstract_switched_product_contraction
    {C₁ Cpoly α₀ τ Tc lamStar θ ℓ : ℝ} {n Kmax : ℕ}
    (hC₁ : 1 ≤ C₁) (hCpoly : 0 < Cpoly) (hα₀ : 1 ≤ α₀)
    (hτ : 0 < τ) (_hTc : 0 < Tc) (hlamStar : 0 < lamStar)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (_hℓ : 1 ≤ ℓ) :
    ∃ αThresh > 0, ∀ α > αThresh, ∀ {d : ℕ}
      (Ψ Φ : ℕ → Matrix (Fin d) (Fin d) ℝ) (dt : ℕ → ℝ) (a b : ℕ),
      b - a ≤ Kmax →
      (∀ r ∈ Finset.Ico a b, τ ≤ dt r) →
      ∑ r ∈ Finset.Ico a b, dt r ≤ Tc * ℓ →
      ‖leftProd Ψ a b‖ ≤ θ →
      (∀ r ∈ Finset.Ico a b, ‖Ψ r‖ ≤ C₁ * Real.exp (lamStar * dt r)) →
      (∀ r ∈ Finset.Ico a b, ‖Φ r‖ ≤ Cpoly * α ^ n * Real.exp (-α * dt r)) →
      ‖leftProd (fun r ↦ Ψ r + Φ r) a b‖ ≤ (1 + θ) / 2 := by
  let N : ℕ := n * (Kmax + 1)
  let Kerr : ℝ := (Kmax : ℝ) * Cpoly * (C₁ + Cpoly) ^ Kmax * Real.exp (lamStar * (Tc * ℓ))
  have hKerr_nn : 0 ≤ Kerr := by positivity
  have hlim : Tendsto (fun α : ℝ ↦ Kerr * α ^ N * Real.exp (-α * τ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun α : ℝ ↦ α * τ) atTop atTop := tendsto_id.atTop_mul_const hτ
    have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp ht
    rw [show (fun α : ℝ ↦ Kerr * α ^ N * Real.exp (-α * τ)) =
        fun α : ℝ ↦ (Kerr * (τ ^ N)⁻¹) * ((α * τ) ^ N * Real.exp (-(α * τ))) from
      funext fun α ↦ by rw [mul_pow, neg_mul]; field_simp [hτ.ne']]
    simpa only [Function.comp_def, mul_zero] using hbase.const_mul (Kerr * (τ ^ N)⁻¹)
  have hgap : 0 < (1 - θ) / 2 := by linarith [hθ.2]
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (hlim.eventually_le_const hgap)
  let αThresh : ℝ := max α₀ M₁
  refine ⟨αThresh, zero_lt_one.trans_le (hα₀.trans (le_max_left α₀ M₁)),
    fun α hα {d} Ψ Φ dt a b hcard hdt_lo hdt_sum hΨ_prod hΨ_bd hΦ_bd ↦ ?_⟩
  have hα_ge1 : 1 ≤ α := hα₀.trans ((le_max_left α₀ M₁).trans hα.le)
  have hα_pos : 0 < α := zero_lt_one.trans_le hα_ge1
  have hα_geM₁ : M₁ ≤ α := (le_max_right α₀ M₁).trans hα.le
  let Mα : ℝ := C₁ + Cpoly * α ^ n
  have hMα_ge1 : 1 ≤ Mα := by
    have hnn : 0 ≤ Cpoly * α ^ n := by positivity
    linarith
  have hMα_le : Mα ≤ (C₁ + Cpoly) * α ^ n := by
    have h1 : 1 ≤ α ^ n := one_le_pow₀ hα_ge1
    calc Mα = C₁ * 1 + Cpoly * α ^ n := by dsimp only [Mα]; ring
      _ ≤ C₁ * α ^ n + Cpoly * α ^ n :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) le_rfl
      _ = (C₁ + Cpoly) * α ^ n := by ring
  have hΨ_Mα : ∀ r ∈ Finset.Ico a b, ‖Ψ r‖ ≤ Mα * Real.exp (lamStar * dt r) := fun r hr ↦ by
    have hnn : 0 ≤ Cpoly * α ^ n := by positivity
    exact (hΨ_bd r hr).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  have hΞ_Mα : ∀ r ∈ Finset.Ico a b, ‖Ψ r + Φ r‖ ≤ Mα * Real.exp (lamStar * dt r) := fun r hr ↦ by
    have hdtr : 0 ≤ dt r := hτ.le.trans (hdt_lo r hr)
    have hexp_le : Real.exp (-α * dt r) ≤ Real.exp (lamStar * dt r) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc ‖Ψ r + Φ r‖ ≤ ‖Ψ r‖ + ‖Φ r‖ := norm_add_le _ _
      _ ≤ C₁ * Real.exp (lamStar * dt r) + Cpoly * α ^ n * Real.exp (-α * dt r) :=
          add_le_add (hΨ_bd r hr) (hΦ_bd r hr)
      _ ≤ C₁ * Real.exp (lamStar * dt r) + Cpoly * α ^ n * Real.exp (lamStar * dt r) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      _ = Mα * Real.exp (lamStar * dt r) := by dsimp only [Mα]; ring
  have hterm_le : ∀ s ∈ Finset.Ico a b,
      (∏ r ∈ Finset.Ico (s + 1) b, ‖Ψ r + Φ r‖) * ‖Φ s‖ * (∏ r ∈ Finset.Ico a s, ‖Ψ r‖) ≤
        Cpoly * α ^ n * Mα ^ Kmax * Real.exp (lamStar * (Tc * ℓ)) * Real.exp (-α * τ) := by
    intro s hs
    obtain ⟨has, hsb⟩ := Finset.mem_Ico.mp hs
    have hprod1 := prod_ico_exp_bound (fun r ↦ Ψ r + Φ r) dt (s + 1) b
      fun r hr ↦ hΞ_Mα r (Finset.Ico_subset_Ico (by omega) le_rfl hr)
    have hprod2 := prod_ico_exp_bound Ψ dt a s
      fun r hr ↦ hΨ_Mα r (Finset.Ico_subset_Ico le_rfl hsb.le hr)
    have hΦs : ‖Φ s‖ ≤ Cpoly * α ^ n * Real.exp (-α * τ) :=
      (hΦ_bd s hs).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (hdt_lo s hs) (by linarith))) (by positivity))
    have hexp_sum : Real.exp (lamStar * ∑ r ∈ Finset.Ico (s + 1) b, dt r) *
        Real.exp (lamStar * ∑ r ∈ Finset.Ico a s, dt r) ≤ Real.exp (lamStar * (Tc * ℓ)) := by
      rw [← Real.exp_add, ← mul_add]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hlamStar.le)
      have hsplit_sum : (∑ r ∈ Finset.Ico a s, dt r) + (dt s + ∑ r ∈ Finset.Ico (s + 1) b, dt r) =
          ∑ r ∈ Finset.Ico a b, dt r := by
        rw [← Finset.sum_eq_sum_Ico_succ_bot hsb, Finset.sum_Ico_consecutive dt has hsb.le]
      have hdts_nn : 0 ≤ dt s := hτ.le.trans (hdt_lo s hs)
      linarith
    have hpow_Mα : Mα ^ (b - (s + 1)) * Mα ^ (s - a) ≤ Mα ^ Kmax :=
      (pow_add Mα _ _).symm ▸ pow_le_pow_right₀ hMα_ge1 (by omega)
    exact ((mul_le_mul (mul_le_mul hprod1 hΦs (norm_nonneg _) (by positivity)) hprod2
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hpow_Mα
        (by positivity)) hexp_sum (by positivity) (by positivity)) (Real.exp_pos _).le)
  have hsum_le : ‖leftProd (fun r ↦ Ψ r + Φ r) a b - leftProd Ψ a b‖ ≤ (1 - θ) / 2 := by
    calc ‖leftProd (fun r ↦ Ψ r + Φ r) a b - leftProd Ψ a b‖
        ≤ ∑ s ∈ Finset.Ico a b, (∏ r ∈ Finset.Ico (s + 1) b, ‖Ψ r + Φ r‖) * ‖Φ s‖ *
            (∏ r ∈ Finset.Ico a s, ‖Ψ r‖) := by
          simpa only [add_sub_cancel_left] using
            leftProd_sub_leftProd_norm_le (fun r ↦ Ψ r + Φ r) Ψ a b
      _ ≤ ∑ _s ∈ Finset.Ico a b, Cpoly * α ^ n * Mα ^ Kmax *
            Real.exp (lamStar * (Tc * ℓ)) * Real.exp (-α * τ) := Finset.sum_le_sum hterm_le
      _ = ((b - a : ℕ) : ℝ) * (Cpoly * α ^ n * Mα ^ Kmax *
            Real.exp (lamStar * (Tc * ℓ)) * Real.exp (-α * τ)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (Kmax : ℝ) * (Cpoly * α ^ n * ((C₁ + Cpoly) * α ^ n) ^ Kmax *
            Real.exp (lamStar * (Tc * ℓ)) * Real.exp (-α * τ)) :=
          mul_le_mul (Nat.cast_le.mpr hcard) (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hMα_le Kmax) (by positivity))
              (Real.exp_pos _).le) (Real.exp_pos _).le) (by positivity) (Nat.cast_nonneg _)
      _ = Kerr * α ^ N * Real.exp (-α * τ) := by
          rw [mul_pow, ← pow_mul, ← show α ^ n * α ^ (n * Kmax) = α ^ N by
            rw [← pow_add]; congr 1; dsimp only [N]; ring]
          dsimp only [Kerr]; ring
      _ ≤ (1 - θ) / 2 := hM₁ α hα_geM₁
  exact ((norm_add_le (leftProd Ψ a b) (leftProd (fun r ↦ Ψ r + Φ r) a b - leftProd Ψ a b)).trans
    (add_le_add hΨ_prod hsum_le)).trans' (by rw [add_sub_cancel]) |>.trans_eq (by ring)

end PolynomialBoundAndContraction

/-! ### 2. Concrete Counterexample to the Exponential Transient Bound at Large Gramian Horizon -/

section ErrataCounterexample

/-- Concrete 1D controllable exponentially unstable system witnessing that when the Gramian
horizon satisfies $t^* > 2\tau$ (here $t^* = 4$, $\tau = 1$), the exponential transient constant
$C_0(\alpha) = \sqrt{\lambda_{\max} / \lambda_{\min}} \mathrm{e}^{\alpha t^* / 2} =
\mathrm{e}^{2\alpha}$ causes the perturbation majorant $C_3(\alpha) \mathrm{e}^{-(\alpha +
\lambda^*)\tau}$ to equal $\mathrm{e}^{\alpha}$, so the combined upper bound exceeds $1$ for every
$\alpha > 0$. -/
theorem errata_appendix_B_C3_bound_gt_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let Tc : ℝ := 1
    let τ : ℝ := 1
    let δ : ℝ := 1 / 10
    let lamStar : ℝ := 3 / 2
    let C₁ : ℝ := 1
    let ℓ : ℕ := 1
    let tStar : ℝ := 4
    let hH₀ := Matrix.isHermitian_iff_isSymm.mpr (isSymm_weightedGramian A B 0 tStar)
    let lamMax : ℝ := hH₀.eigenvalues₀ (Fin.mk 0 (by decide))
    let lamMin : ℝ := hH₀.eigenvalues₀ (Fin.mk (1 - 1) (by decide))
    let C₀ : ℝ → ℝ := fun α ↦ Real.sqrt (lamMax / lamMin) * Real.exp (α * tStar / 2)
    let C₃ : ℝ → ℝ := fun α ↦
      (C₀ α * (Nat.ceil (Tc / τ) : ℝ) * (ℓ : ℝ) / (C₀ α + C₁)) *
        ((C₀ α + C₁) ^ Nat.ceil (Tc / τ) * Real.exp (lamStar * Tc)) ^ ℓ
    Matrix.IsControllable A B ∧
      A.spectralAbscissa = 1 ∧
      A.spectralAbscissa < lamStar ∧
      lamStar < -Real.log δ / Tc ∧
      (∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ C₁ * Real.exp (lamStar * t)) ∧
      C₁ * (δ * Real.exp (lamStar * Tc)) ^ ℓ < 1 ∧
      0 < lamMin ∧
      lamMax = lamMin ∧
      (∀ α : ℝ, C₀ α = Real.exp (2 * α)) ∧
      (∀ α : ℝ, C₃ α * Real.exp (-(α + lamStar) * τ) = Real.exp α) ∧
      ∀ α : ℝ, 0 < α →
        1 < C₁ * (δ * Real.exp (lamStar * Tc)) ^ ℓ + C₃ α * Real.exp (-(α + lamStar) * τ) := by
  intro A B Tc τ δ lamStar C₁ ℓ tStar hH₀ lamMax lamMin C₀ C₃
  have hB_one : B = 1 := by ext i j; fin_cases i; fin_cases j; rfl
  have hA_one : A = 1 := by ext i j; fin_cases i; fin_cases j; rfl
  have hctrl : Matrix.IsControllable A B := by
    rw [Matrix.isControllable_iff, eq_top_iff]
    intro x _
    simpa only [hB_one, Matrix.one_mulVec] using Matrix.mulVec_mem_reachableSubmodule A B x
  have hmax_re : A.spectralAbscissa = 1 := by
    rw [hA_one, Matrix.spectralAbscissa_one]
  have hexp_lt_ten : Real.exp (3 / 2) < 10 := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have height : (1 / 8 : ℝ) ≤ Real.exp (-3 / 2) := by
      calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp (-1 / 2)) ^ 3 := pow_le_pow_left₀ (by norm_num) hhalf 3
        _ = Real.exp (-3 / 2) := by rw [← Real.exp_nat_mul]; norm_num
    have hprod : Real.exp (-3 / 2) * Real.exp (3 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hmul := mul_le_mul_of_nonneg_right height (Real.exp_pos (3 / 2)).le
    rw [hprod] at hmul
    linarith
  have hlam_lt_log : lamStar < -Real.log δ / Tc := by
    dsimp only [lamStar, δ, Tc]
    rw [one_div, Real.log_inv, neg_neg, div_one, ← Real.log_exp (3 / 2)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt_ten
  have hexp_A : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ C₁ * Real.exp (lamStar * t) := by
    intro t ht
    have hexp1 : NormedSpace.exp (t • A) = Real.exp t • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hA_one, show t • (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal fun _ ↦ t from by
        ext i j; fin_cases i; fin_cases j; simp, Matrix.exp_diagonal]
      ext i j; fin_cases i; fin_cases j; simp [Real.exp_eq_exp_ℝ]
    rw [hexp1, norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le]
    calc Real.exp t * ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖
        ≤ Real.exp t * 1 := mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (Real.exp_pos t).le
      _ = Real.exp t := mul_one _
      _ ≤ C₁ * Real.exp (lamStar * t) := by
          dsimp only [C₁, lamStar]; rw [one_mul]; exact Real.exp_le_exp.mpr (by linarith)
  have hnom_lt_one : C₁ * (δ * Real.exp (lamStar * Tc)) ^ ℓ < 1 := by
    dsimp only [C₁, δ, lamStar, Tc, ℓ]; rw [one_mul, pow_one, mul_one]; linarith
  have hmin_pos : 0 < lamMin :=
    (exp_closedLoop_norm_le Nat.one_pos hctrl le_rfl (by norm_num : (0 : ℝ) < tStar)
      zero_lt_one (by norm_num : (1 : ℝ) / 1 ≤ 1)).1
  have hmax_eq_min : lamMax = lamMin := rfl
  have hC₀_eq : ∀ α : ℝ, C₀ α = Real.exp (2 * α) := fun α ↦ by
    dsimp only [C₀, tStar]
    rw [hmax_eq_min, div_self hmin_pos.ne', Real.sqrt_one, one_mul]
    congr 1; ring
  have hceil : Nat.ceil (Tc / τ) = 1 :=
    (Nat.ceil_eq_iff one_ne_zero).mpr ⟨by dsimp [Tc, τ]; norm_num, by dsimp [Tc, τ]; norm_num⟩
  have hC₃_exp : ∀ α : ℝ, C₃ α * Real.exp (-(α + lamStar) * τ) = Real.exp α := fun α ↦ by
    dsimp only [C₃]
    rw [hceil, hC₀_eq α]
    dsimp only [ℓ, Tc, τ, C₁, lamStar]
    have hden_ne : Real.exp (2 * α) + 1 ≠ 0 := by positivity
    calc (Real.exp (2 * α) * (1 : ℕ) * (1 : ℕ) / (Real.exp (2 * α) + 1)) *
          ((Real.exp (2 * α) + 1) ^ 1 * Real.exp (3 / 2 * 1)) ^ 1 *
          Real.exp (-(α + 3 / 2) * 1)
        = Real.exp (2 * α) * Real.exp (3 / 2) * Real.exp (-α - 3 / 2) := by
            push_cast; field_simp [hden_ne]; ring_nf
      _ = Real.exp α := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  refine ⟨hctrl, hmax_re, by rw [hmax_re]; dsimp [lamStar]; norm_num, hlam_lt_log, hexp_A,
    hnom_lt_one, hmin_pos, hmax_eq_min, hC₀_eq, hC₃_exp, fun α hα ↦ ?_⟩
  rw [hC₃_exp α]
  have hpos_nom : 0 < C₁ * (δ * Real.exp (lamStar * Tc)) ^ ℓ := by
    dsimp only [C₁, δ, lamStar, Tc, ℓ]; positivity
  have hexp_gt_one : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα
  linarith

end ErrataCounterexample

end Papers.arxiv_2602_07975
