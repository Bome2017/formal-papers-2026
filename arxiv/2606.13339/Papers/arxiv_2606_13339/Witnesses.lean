module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zirong Liu, Heping Wang, "A Note About
   Algebraic $(s, t)$-Weak Tractability Of Linear Tensor Product Problems In The Worst-Case
   Setting", arXiv:2606.13339, https://arxiv.org/abs/2606.13339. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13339.MainTheorem

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Concrete Compact Hilbert-Space Operator Witnesses and Sharpness Counterexamples

Explicit compact diagonal operators on $\ell^2(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) 2`):

1. `superExpDiagOp` ($\sigma_j = \exp(2 - j)$, $\lambda_1 = e^2 > 1$, $\lambda_2 = 1 > 0$):
   non-vacuity of Theorem 1.1 (`\label{thm1}`) for all $s > 0, t > 1$.
2. `geomDiagOp` ($\sigma_j = 2^{2 - j}$, $\lambda_1 = 4 > 1$, $\lambda_2 = 1 > 0$):
   sharpness of $t > 1$ in Theorem 1.1 (`¬ IsAlgWeaklyTractable .abs s t` for $0 < t \le 1$).
3. `slowLogDiagOp` ($\sigma_j = 4 \exp(-(\ln(j + 1))^{1/2})$, $\lambda_1 > 1$, $\lambda_2 > 0$):
   sharpness of `(1.3)` (`HasLogDecay`) at $t = 2 > 1$.
4. `tendsto_bRatio_nhdsLT_one_of_eq` and `superExpMult2DiagOp` ($\lambda_1 = \lambda_2 = e^2 > 1$):
   counterexample (`errata_wt8_line779_unbounded_on_Ioo`) showing $\lim_{x \to 1^-} b(x) = +\infty$
   when $m \ge 2$, refuting global boundedness of $b(x)$ on $(0, 1)$ at `wt8.tex` line 779.

## Source correspondence

* `wt8.tex`, lines 515–524 (`\label{thm1}`):
  `superExpDiagOp`, `geomDiagOp`, `slowLogDiagOp`.
* `wt8.tex`, line 779: `tendsto_bRatio_nhdsLT_one_of_eq`,
  `superExpMult2DiagOp`, `errata_wt8_line779_unbounded_on_Ioo` (see
  `README.md#formalization-notes`).
-/

public section

open Filter Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2606_13339

/-! ### Diagonal Operators on $\ell^2(\mathbb{N}, \mathbb{R})$ -/

section DiagonalOperator

private abbrev SeqSpace : Type := lp (fun _ : ℕ ↦ ℝ) 2

section
variable {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) {C : ℝ} (haC : ∀ n, a n ≤ C)
include ha0 haC

private lemma diag_memℓp (f : SeqSpace) : Memℓp (fun n ↦ a n * f n) 2 := by
  refine (f.2.const_mul C).mono' fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha0 n), Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right ((haC n).trans (le_abs_self C)) (abs_nonneg _)

private lemma norm_diag_le (hC : 0 ≤ C) (f : SeqSpace) :
    ‖(⟨fun n ↦ a n * f n, diag_memℓp ha0 haC f⟩ : SeqSpace)‖ ≤ C * ‖f‖ := by
  let g : SeqSpace := ⟨fun n ↦ a n * f n, diag_memℓp ha0 haC f⟩
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum_f : Summable fun n ↦ ‖f n‖ ^ (2 : ℝ≥0∞).toReal := f.2.summable hp
  have hsum_g : Summable fun n ↦ ‖g n‖ ^ (2 : ℝ≥0∞).toReal := g.2.summable hp
  have hsq : ‖g‖ ^ (2 : ℝ≥0∞).toReal ≤ (C * ‖f‖) ^ (2 : ℝ≥0∞).toReal := by
    rw [lp.norm_rpow_eq_tsum hp g]
    calc ∑' n, ‖g n‖ ^ (2 : ℝ≥0∞).toReal
        ≤ ∑' n, (C * ‖f n‖) ^ (2 : ℝ≥0∞).toReal := by
          refine hsum_g.tsum_le_tsum (fun n ↦ ?_) ?_
          · have h1 : ‖g n‖ ≤ C * ‖f n‖ := by
              change |a n * f n| ≤ C * ‖f n‖
              rw [abs_mul, abs_of_nonneg (ha0 n)]
              exact mul_le_mul_of_nonneg_right (haC n) (abs_nonneg _)
            exact Real.rpow_le_rpow (norm_nonneg _) h1 hp.le
          · simpa only [Real.mul_rpow hC (norm_nonneg _)] using
              hsum_f.mul_left (C ^ (2 : ℝ≥0∞).toReal)
      _ = C ^ (2 : ℝ≥0∞).toReal * ∑' n, ‖f n‖ ^ (2 : ℝ≥0∞).toReal := by
          simp_rw [Real.mul_rpow hC (norm_nonneg _)]
          exact hsum_f.tsum_mul_left (C ^ (2 : ℝ≥0∞).toReal)
      _ = (C * ‖f‖) ^ (2 : ℝ≥0∞).toReal := by
          rw [← lp.norm_rpow_eq_tsum hp f, Real.mul_rpow hC (norm_nonneg f)]
  exact (Real.rpow_le_rpow_iff (norm_nonneg g) (mul_nonneg hC (norm_nonneg f)) hp).mp hsq

end

/-- Bounded diagonal operator $x \mapsto (n \mapsto a_n x_n)$ on $\ell^2(\mathbb{N}, \mathbb{R})$
induced by a bounded nonnegative sequence $0 \le a_n \le C$. -/
noncomputable def diagOp (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) {C : ℝ} (hC : 0 ≤ C)
    (haC : ∀ n, a n ≤ C) : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun n ↦ a n * f n, diag_memℓp ha0 haC f⟩
      map_add' := fun f₁ f₂ ↦ by
        ext n; change a n * (f₁ n + f₂ n) = a n * f₁ n + a n * f₂ n; ring
      map_smul' := fun c f ↦ by
        ext n; change a n * (c * f n) = c * (a n * f n); ring }
    C (norm_diag_le ha0 haC hC)

/-- Coordinate evaluation of `diagOp`. -/
@[simp]
theorem diagOp_apply (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) {C : ℝ} (hC : 0 ≤ C) (haC : ∀ n, a n ≤ C)
    (f : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    diagOp a ha0 hC haC f n = a n * f n := by
  dsimp [diagOp]

private noncomputable abbrev stdBasis : HilbertBasis ℕ ℝ SeqSpace := default

private lemma decreasingRearrangement_eq_of_antitone {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (hanti : Antitone a) (n : ℕ) :
    TauCeti.decreasingRearrangement a n = a n := by
  refine le_antisymm ?_ ?_
  · exact TauCeti.decreasingRearrangement_le_of_card_le (ha0 n) (s := Finset.range n) (by simp)
      fun i hi ↦ hanti (Nat.not_lt.mp (Finset.mem_range.not.mp hi))
  · have hbdd : BddAbove (Set.range a) := ⟨a 0, by rintro _ ⟨k, rfl⟩; exact hanti (Nat.zero_le k)⟩
    exact TauCeti.le_decreasingRearrangement hbdd (s := Finset.range (n + 1)) (by simp)
      fun i hi ↦ hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

section
variable {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) {C : ℝ} (hC : 0 ≤ C) (haC : ∀ n, a n ≤ C)
include ha0 hC haC

private lemma diagOp_stdBasis (n : ℕ) : diagOp a ha0 hC haC (stdBasis n) = a n • stdBasis n := by
  ext k
  have hstd : (stdBasis n : SeqSpace) = lp.single 2 n (1 : ℝ) := stdBasis.repr_self n
  rw [diagOp_apply, lp.coeFn_smul, Pi.smul_apply, hstd, lp.single_apply, smul_eq_mul]
  by_cases h : k = n
  · subst h; rfl
  · rw [Pi.single_eq_of_ne h]; ring

private lemma norm_diagOp_stdBasis (n : ℕ) : ‖diagOp a ha0 hC haC (stdBasis n)‖ = a n := by
  rw [diagOp_stdBasis, norm_smul, Real.norm_of_nonneg (ha0 n), stdBasis.orthonormal.1 n, mul_one]

private lemma pairwise_inner_diagOp_stdBasis :
    Pairwise fun i j : ℕ ↦
      ⟪diagOp a ha0 hC haC (stdBasis i), diagOp a ha0 hC haC (stdBasis j)⟫_ℝ = 0 := by
  intro i j hij
  rw [diagOp_stdBasis, diagOp_stdBasis, inner_smul_left, inner_smul_right,
    stdBasis.orthonormal.2 hij]
  ring

private lemma singularValue_diagOp (hanti : Antitone a) (n : ℕ) :
    ((diagOp a ha0 hC haC).singularValue n : ℝ) = a n := by
  rw [stdBasis.singularValue_eq_decreasingRearrangement
    (pairwise_inner_diagOp_stdBasis ha0 hC haC)]
  simp_rw [norm_diagOp_stdBasis]
  exact decreasingRearrangement_eq_of_antitone ha0 hanti n

end

/-- When $a : \mathbb{N} \to \mathbb{R}$ is nonnegative, non-increasing, and tends to $0$, the
diagonal operator `diagOp` is compact. -/
theorem isCompactOperator_diagOp {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (hanti : Antitone a)
    (htend : Tendsto a atTop (𝓝 0)) {C : ℝ} (hC : 0 ≤ C) (haC : ∀ n, a n ≤ C) :
    IsCompactOperator (diagOp a ha0 hC haC) := by
  have hlim : Tendsto (fun n ↦ ((diagOp a ha0 hC haC).singularValue n : ℝ)) atTop (𝓝 0) := by
    simp_rw [singularValue_diagOp ha0 hC haC hanti]; exact htend
  exact ContinuousLinearMap.isCompactOperator_of_tendsto_singularValue (NNReal.tendsto_coe.mp hlim)

/-- For a nonnegative non-increasing sequence $a : \mathbb{N} \to \mathbb{R}$, the $j$-th ordered
squared singular value of `diagOp` equals $a_{j - 1}^2$. -/
theorem univariateEigenvalue_diagOp {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (hanti : Antitone a)
    {C : ℝ} (hC : 0 ≤ C) (haC : ∀ n, a n ≤ C) (j : ℕ+) :
    univariateEigenvalue (diagOp a ha0 hC haC) j = (a j.natPred) ^ 2 := by
  rw [univariateEigenvalue_def, singularValue_diagOp ha0 hC haC hanti]

private noncomputable def diagOpAntitone (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) (hanti : Antitone a) :
    SeqSpace →L[ℝ] SeqSpace :=
  diagOp a ha0 (ha0 0) fun n ↦ hanti (Nat.zero_le n)

private lemma isCompactOperator_diagOpAntitone {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (hanti : Antitone a) (htend : Tendsto a atTop (𝓝 0)) :
    IsCompactOperator (diagOpAntitone a ha0 hanti) :=
  isCompactOperator_diagOp ha0 hanti htend (ha0 0) fun n ↦ hanti (Nat.zero_le n)
private lemma univariateEigenvalue_diagOpAntitone {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (hanti : Antitone a) (j : ℕ+) :
    univariateEigenvalue (diagOpAntitone a ha0 hanti) j = (a j.natPred) ^ 2 :=
  univariateEigenvalue_diagOp ha0 hanti (ha0 0) (fun n ↦ hanti (Nat.zero_le n)) j
end DiagonalOperator

/-! ### Non-Vacuity Witness for Theorem 1.1 (`superExpDiagOp`) -/
section NonVacuityWitness

private noncomputable def superExpSeq (n : ℕ) : ℝ := Real.exp (1 - (n : ℝ))
private lemma superExpSeq_nonneg (n : ℕ) : 0 ≤ superExpSeq n := (Real.exp_pos _).le
private lemma superExpSeq_antitone : Antitone superExpSeq := fun _ _ hmn ↦
  Real.exp_le_exp.mpr (by linarith [Nat.cast_le (α := ℝ).mpr hmn])
private lemma tendsto_superExpSeq : Tendsto superExpSeq atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp <| tendsto_atTop_atBot.mpr fun b ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 - b)
    exact ⟨N, fun _ hn ↦ by linarith [(Nat.cast_le (α := ℝ).mpr hn)]⟩

/-- Compact diagonal operator on $\ell^2(\mathbb{N}, \mathbb{R})$ with singular values
$\sigma_j = \exp(2 - j)$, providing a concrete infinite-dimensional witness for Theorem 1.1. -/
noncomputable def superExpDiagOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  diagOpAntitone superExpSeq superExpSeq_nonneg superExpSeq_antitone
private lemma superExpDiagOp_eq :
    superExpDiagOp = diagOpAntitone superExpSeq superExpSeq_nonneg superExpSeq_antitone := by
  dsimp [superExpDiagOp]

/-- `superExpDiagOp` is a compact operator. -/
theorem isCompactOperator_superExpDiagOp : IsCompactOperator superExpDiagOp :=
  isCompactOperator_diagOpAntitone superExpSeq_nonneg superExpSeq_antitone tendsto_superExpSeq

/-- The top squared singular value of `superExpDiagOp` satisfies $\lambda_1 = e^2 > 1$. -/
theorem one_lt_univariateEigenvalue_superExpDiagOp_one :
    1 < univariateEigenvalue superExpDiagOp 1 := by
  rw [superExpDiagOp_eq, univariateEigenvalue_diagOpAntitone]
  have h1 : 1 < superExpSeq (1 : ℕ+).natPred := by
    simp only [PNat.natPred, PNat.val_ofNat, Nat.sub_self, superExpSeq, Nat.cast_zero, sub_zero,
      Real.one_lt_exp_iff]; norm_num
  nlinarith

/-- The second squared singular value of `superExpDiagOp` satisfies $\lambda_2 = 1 > 0$. -/
theorem zero_lt_univariateEigenvalue_superExpDiagOp_two :
    0 < univariateEigenvalue superExpDiagOp 2 := by
  rw [superExpDiagOp_eq, univariateEigenvalue_diagOpAntitone]; exact sq_pos_of_pos (Real.exp_pos _)

/-- `superExpDiagOp` satisfies the logarithmic decay condition `(1.3)` for every $t > 1$. -/
theorem hasLogDecay_superExpDiagOp {t : ℝ} (ht : 1 < t) :
    HasLogDecay (univariateEigenvalue superExpDiagOp) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hpos : ∀ j : ℕ+, 0 < univariateEigenvalue superExpDiagOp j := fun j ↦ by
    rw [superExpDiagOp_eq, univariateEigenvalue_diagOpAntitone]
    exact sq_pos_of_pos (Real.exp_pos _)
  rw [hasLogDecay_iff_tendsto_real hpos
    (tendsto_univariateEigenvalue_atTop_zero isCompactOperator_superExpDiagOp) ht0]
  have hj_real : Tendsto (fun j : ℕ+ ↦ (j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr fun N ↦
      eventually_atTop.mpr ⟨N.succPNat, fun _ hj ↦ le_trans (Nat.le_succ N) hj⟩)
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop (sub_pos.mpr ht)).comp hj_real)
  filter_upwards [eventually_ge_atTop (4 : ℕ+)] with j hj
  have hj4 : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show (4 : ℕ) ≤ (j : ℕ) from hj)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  have hlogj_pos : 0 < Real.log (j : ℝ) := Real.log_pos (by linarith)
  have hlogj_lt : Real.log (j : ℝ) < (j : ℝ) := by linarith [Real.log_le_sub_one_of_pos hj_pos]
  have hlam_eq : univariateEigenvalue superExpDiagOp j = Real.exp (2 * (2 - (j : ℝ))) := by
    rw [superExpDiagOp_eq, univariateEigenvalue_diagOpAntitone]; dsimp only [superExpSeq]
    rw [PNat.natPred, Nat.cast_sub j.pos, Nat.cast_one, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hlog_inv : Real.log (1 / univariateEigenvalue superExpDiagOp j) = 2 * ((j : ℝ) - 2) := by
    rw [one_div, Real.log_inv, hlam_eq, Real.log_exp]; ring
  calc (j : ℝ) ^ (t - 1)
      = (j : ℝ) ^ t / (j : ℝ) := by rw [Real.rpow_sub hj_pos, Real.rpow_one]
    _ ≤ (j : ℝ) ^ t / Real.log (j : ℝ) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hj_pos.le t) hlogj_pos hlogj_lt.le
    _ ≤ (Real.log (1 / univariateEigenvalue superExpDiagOp j)) ^ t / Real.log (j : ℝ) :=
        div_le_div_of_nonneg_right
          (Real.rpow_le_rpow hj_pos.le (by linarith [hlog_inv]) ht0.le) hlogj_pos.le

/-- **Non-vacuity of Theorem 1.1 (`\label{thm1}`).** For all $s > 0$ and $t > 1$, the compact
operator `superExpDiagOp` satisfies `IsAlgWeaklyTractable .abs s t superExpDiagOp`. -/
theorem isAlgWeaklyTractable_abs_superExpDiagOp {s t : ℝ} (hs : 0 < s) (ht : 1 < t) :
    IsAlgWeaklyTractable .abs s t superExpDiagOp :=
  (isAlgWeaklyTractable_abs_iff_of_one_lt isCompactOperator_superExpDiagOp
    one_lt_univariateEigenvalue_superExpDiagOp_one
    zero_lt_univariateEigenvalue_superExpDiagOp_two hs (zero_lt_one.trans ht)).mpr
    ⟨ht, hasLogDecay_superExpDiagOp ht⟩

end NonVacuityWitness

/-! ### Sharpness of $t > 1$ in Theorem 1.1 (`geomDiagOp`) -/
section SharpnessExponentWitness

private noncomputable def geomSeq (n : ℕ) : ℝ := 2 * (1 / 2 : ℝ) ^ n
private lemma geomSeq_nonneg (n : ℕ) : 0 ≤ geomSeq n :=
  mul_nonneg (by norm_num) (pow_nonneg (by norm_num) n)
private lemma geomSeq_antitone : Antitone geomSeq := fun _ _ hmn ↦
  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn) (by norm_num)
private lemma tendsto_geomSeq : Tendsto geomSeq atTop (𝓝 0) := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
  rwa [mul_zero] at hlim

/-- Compact diagonal operator on $\ell^2(\mathbb{N}, \mathbb{R})$ with geometric singular values
$\sigma_j = 2^{2 - j}$, demonstrating sharpness of $t > 1$ in Theorem 1.1. -/
noncomputable def geomDiagOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  diagOpAntitone geomSeq geomSeq_nonneg geomSeq_antitone
private lemma geomDiagOp_eq :
    geomDiagOp = diagOpAntitone geomSeq geomSeq_nonneg geomSeq_antitone := by dsimp [geomDiagOp]

/-- `geomDiagOp` is a compact operator. -/
theorem isCompactOperator_geomDiagOp : IsCompactOperator geomDiagOp :=
  isCompactOperator_diagOpAntitone geomSeq_nonneg geomSeq_antitone tendsto_geomSeq

/-- The top squared singular value of `geomDiagOp` satisfies $\lambda_1 = 4 > 1$. -/
theorem one_lt_univariateEigenvalue_geomDiagOp_one : 1 < univariateEigenvalue geomDiagOp 1 := by
  rw [geomDiagOp_eq, univariateEigenvalue_diagOpAntitone]
  simp only [PNat.natPred, PNat.val_ofNat, Nat.sub_self, geomSeq, pow_zero, mul_one]; norm_num

/-- The second squared singular value of `geomDiagOp` satisfies $\lambda_2 = 1 > 0$. -/
theorem zero_lt_univariateEigenvalue_geomDiagOp_two : 0 < univariateEigenvalue geomDiagOp 2 := by
  rw [geomDiagOp_eq, univariateEigenvalue_diagOpAntitone]
  simp only [PNat.natPred, PNat.val_ofNat, geomSeq]; norm_num

/-- **Sharpness of $t > 1$ in Theorem 1.1.** For any $s \in \mathbb{R}$ and $0 < t \le 1$,
`geomDiagOp` satisfies $\lambda_1 > 1$ and $\lambda_2 > 0$ yet fails
`IsAlgWeaklyTractable .abs s t`. -/
theorem not_isAlgWeaklyTractable_abs_geomDiagOp {s t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) : ¬ IsAlgWeaklyTractable .abs s t geomDiagOp := fun hWT ↦
  not_lt_of_ge ht1 (isAlgWeaklyTractable_abs_imp isCompactOperator_geomDiagOp
    one_lt_univariateEigenvalue_geomDiagOp_one zero_lt_univariateEigenvalue_geomDiagOp_two
    ht hWT).1
end SharpnessExponentWitness

/-! ### Sharpness of `(1.3)` (`HasLogDecay`) when $t > 1$ (`slowLogDiagOp`) -/
section SharpnessLogDecayWitness

private noncomputable def slowLogSeq (n : ℕ) : ℝ :=
  4 * Real.exp (-(Real.log ((n : ℝ) + 2)) ^ (1 / 2 : ℝ))
private lemma slowLogSeq_nonneg (n : ℕ) : 0 ≤ slowLogSeq n :=
  mul_nonneg (by norm_num) (Real.exp_pos _).le
private lemma slowLogSeq_antitone : Antitone slowLogSeq := fun m n hmn ↦ by
  dsimp only [slowLogSeq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact Real.rpow_le_rpow (Real.log_nonneg (by linarith))
    (Real.log_le_log (by linarith) (by linarith [Nat.cast_le (α := ℝ).mpr hmn])) (by norm_num)
private lemma tendsto_slowLogSeq : Tendsto slowLogSeq atTop (𝓝 0) := by
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hneg : Tendsto (fun n : ℕ ↦ -(Real.log ((n : ℝ) + 2)) ^ (1 / 2 : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      ((tendsto_rpow_atTop (by norm_num)).comp (Real.tendsto_log_atTop.comp h2))
  have hlim := (Real.tendsto_exp_atBot.comp hneg).const_mul 4
  rwa [mul_zero] at hlim

/-- Compact diagonal operator on $\ell^2(\mathbb{N}, \mathbb{R})$ with slow logarithmic singular
values $\sigma_j = 4 \exp(-(\ln(j + 1))^{1/2})$, showing necessity of `(1.3)` for $t = 2 > 1$. -/
noncomputable def slowLogDiagOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  diagOpAntitone slowLogSeq slowLogSeq_nonneg slowLogSeq_antitone
private lemma slowLogDiagOp_eq :
    slowLogDiagOp = diagOpAntitone slowLogSeq slowLogSeq_nonneg slowLogSeq_antitone := by
  dsimp [slowLogDiagOp]

/-- `slowLogDiagOp` is a compact operator. -/
theorem isCompactOperator_slowLogDiagOp : IsCompactOperator slowLogDiagOp :=
  isCompactOperator_diagOpAntitone slowLogSeq_nonneg slowLogSeq_antitone tendsto_slowLogSeq

/-- The top squared singular value of `slowLogDiagOp` satisfies $\lambda_1 > 1$. -/
theorem one_lt_univariateEigenvalue_slowLogDiagOp_one :
    1 < univariateEigenvalue slowLogDiagOp 1 := by
  rw [slowLogDiagOp_eq, univariateEigenvalue_diagOpAntitone]
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have he_lt4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hlog2_lt1 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr he_gt2
  have hrpow_le1 : (Real.log 2) ^ (1 / 2 : ℝ) ≤ 1 :=
    (Real.rpow_le_rpow (Real.log_nonneg (by norm_num)) hlog2_lt1.le (by norm_num)).trans_eq
      (Real.one_rpow _)
  have hexp_ge : Real.exp (-1) ≤ Real.exp (-(Real.log 2) ^ (1 / 2 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h1 : 1 < slowLogSeq (1 : ℕ+).natPred := by
    simp only [PNat.natPred, PNat.val_ofNat, Nat.sub_self, slowLogSeq, Nat.cast_zero, zero_add]
    have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-1)]
  nlinarith

/-- The second squared singular value of `slowLogDiagOp` satisfies $\lambda_2 > 0$. -/
theorem zero_lt_univariateEigenvalue_slowLogDiagOp_two :
    0 < univariateEigenvalue slowLogDiagOp 2 := by
  rw [slowLogDiagOp_eq, univariateEigenvalue_diagOpAntitone]
  exact sq_pos_of_pos (mul_pos (by norm_num) (Real.exp_pos _))

/-- `slowLogDiagOp` fails the logarithmic decay condition `(1.3)` at $t = 2$. -/
theorem not_hasLogDecay_slowLogDiagOp : ¬ HasLogDecay (univariateEigenvalue slowLogDiagOp) 2 := by
  have hpos : ∀ j : ℕ+, 0 < univariateEigenvalue slowLogDiagOp j := fun j ↦ by
    rw [slowLogDiagOp_eq, univariateEigenvalue_diagOpAntitone]
    exact sq_pos_of_pos (mul_pos (by norm_num) (Real.exp_pos _))
  rw [hasLogDecay_iff_tendsto_real hpos
    (tendsto_univariateEigenvalue_atTop_zero isCompactOperator_slowLogDiagOp)
    (by norm_num : (0 : ℝ) < 2)]
  intro hlim
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (tendsto_atTop.mp hlim 9)
  let j : ℕ+ := max J 16
  have hj16 : (16 : ℝ) ≤ (j : ℝ) := by
    exact_mod_cast (show (16 : ℕ) ≤ (j : ℕ) from le_max_right J 16)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  have hlogj_pos : 0 < Real.log (j : ℝ) := Real.log_pos (by linarith)
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog16_lt4 : Real.log 16 < 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h4 : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
      pow_lt_pow_left₀ he_gt2 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h4; norm_num at h4; exact h4
  have hlog16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hlogj1_gt : Real.log 16 < Real.log ((j : ℝ) + 1) :=
    Real.log_lt_log (by norm_num) (by linarith)
  have hlogj1_pos : 0 < Real.log ((j : ℝ) + 1) := hlog16_pos.trans hlogj1_gt
  have hsq_eq : (2 * (Real.log ((j : ℝ) + 1)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) =
      4 * Real.log ((j : ℝ) + 1) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hlogj1_pos.le _),
      ← Real.rpow_mul hlogj1_pos.le]
    norm_num
  have hlog16_le : Real.log 16 ≤ 2 * (Real.log ((j : ℝ) + 1)) ^ (1 / 2 : ℝ) := by
    have hsq :
        (Real.log 16) ^ (2 : ℝ) ≤ (2 * (Real.log ((j : ℝ) + 1)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
      rw [hsq_eq, Real.rpow_two]; nlinarith
    exact (Real.rpow_le_rpow_iff hlog16_pos.le
      (mul_nonneg (by norm_num) (Real.rpow_nonneg hlogj1_pos.le _))
      (by norm_num : (0 : ℝ) < 2)).mp hsq
  have hlam_eq : univariateEigenvalue slowLogDiagOp j =
      16 * Real.exp (-2 * (Real.log ((j : ℝ) + 1)) ^ (1 / 2 : ℝ)) := by
    rw [slowLogDiagOp_eq, univariateEigenvalue_diagOpAntitone]
    dsimp only [slowLogSeq]
    have hpred : ((j.natPred : ℕ) : ℝ) + 2 = (j : ℝ) + 1 := by
      rw [PNat.natPred, Nat.cast_sub j.pos, Nat.cast_one]; ring
    rw [hpred, mul_pow, ← Real.exp_nat_mul]
    congr 1
    · norm_num
    · congr 1; push_cast; ring
  have hlog_inv : Real.log (1 / univariateEigenvalue slowLogDiagOp j) =
      2 * (Real.log ((j : ℝ) + 1)) ^ (1 / 2 : ℝ) - Real.log 16 := by
    rw [one_div, Real.log_inv, hlam_eq, Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp]; ring
  have hsq_ub : (Real.log (1 / univariateEigenvalue slowLogDiagOp j)) ^ (2 : ℝ) ≤
      4 * Real.log ((j : ℝ) + 1) :=
    hsq_eq ▸ Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have hlogj1_le : Real.log ((j : ℝ) + 1) ≤ 2 * Real.log (j : ℝ) := by
    calc Real.log ((j : ℝ) + 1)
        ≤ Real.log ((j : ℝ) ^ (2 : ℕ)) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log (j : ℝ) := by rw [Real.log_pow]; norm_num
  have hratio_le :
      (Real.log (1 / univariateEigenvalue slowLogDiagOp j)) ^ (2 : ℝ) / Real.log (j : ℝ) ≤ 8 := by
    rw [div_le_iff₀ hlogj_pos]; nlinarith
  linarith [hJ j (le_max_left J 16)]

/-- **Sharpness of `(1.3)` when $t > 1$.** At $t = 2 > 1$, for every $s > 0$, `slowLogDiagOp`
satisfies $\lambda_1 > 1$ and $\lambda_2 > 0$ yet fails `IsAlgWeaklyTractable .abs s 2`. -/
theorem not_isAlgWeaklyTractable_abs_slowLogDiagOp {s : ℝ} (hs : 0 < s) :
    ¬ IsAlgWeaklyTractable .abs s 2 slowLogDiagOp := fun hWT ↦
  not_hasLogDecay_slowLogDiagOp ((isAlgWeaklyTractable_abs_iff_of_one_lt
    isCompactOperator_slowLogDiagOp one_lt_univariateEigenvalue_slowLogDiagOp_one
    zero_lt_univariateEigenvalue_slowLogDiagOp_two hs (by norm_num : (0 : ℝ) < 2)).mp hWT).2

end SharpnessLogDecayWitness

/-! ### Unboundedness of $b(x)$ on $(0, 1)$ when $m \ge 2$ (`wt8.tex` line 779) -/

section ErrataLine779Counterexample

/-- Whenever a compact operator $S_1$ has $\lambda_2 = \lambda_1 > 0$ (i.e. top multiplicity
$m \ge 2$), $j(x) \ge 2$ for every $x \in (0, 1)$, so $b(x) = \ln j(x) / (\ln x^{-1})^t \to +\infty$
as $x \to 1^-$ for every $t > 0$. -/
theorem tendsto_bRatio_nhdsLT_one_of_eq {H₁ G₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    {S₁ : H₁ →L[ℝ] G₁} (hS₁ : IsCompactOperator S₁) (hlam1 : 0 < univariateEigenvalue S₁ 1)
    (hlam2 : univariateEigenvalue S₁ 2 = univariateEigenvalue S₁ 1) {t : ℝ} (ht : 0 < t) :
    Tendsto (bRatio (univariateEigenvalue S₁) t) (𝓝[<] 1) atTop := by
  have hinv_lim : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[<] 1) (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
  have hlog_lim : Tendsto (fun x : ℝ ↦ Real.log x⁻¹) (𝓝[<] 1) (𝓝 0) := by
    have hcomp := (Real.continuousAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.comp hinv_lim
    rwa [Real.log_one] at hcomp
  have hrpow_gt : Tendsto (fun x : ℝ ↦ (Real.log x⁻¹) ^ t) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have h0 := (Real.continuousAt_rpow_const 0 t (Or.inr ht.le)).tendsto
      rw [Real.zero_rpow ht.ne'] at h0; exact h0.comp hlog_lim, by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      exact Real.rpow_pos_of_pos (Real.log_pos ((one_lt_inv₀ hx.1).mpr hx.2)) t⟩
  have hlb_lim : Tendsto (fun x : ℝ ↦ Real.log 2 / (Real.log x⁻¹) ^ t) (𝓝[<] 1) atTop :=
    ((tendsto_inv_nhdsGT_zero.comp hrpow_gt).const_mul_atTop (Real.log_pos one_lt_two)).congr
      fun _ ↦ (div_eq_mul_inv _ _).symm
  refine tendsto_atTop_mono' (𝓝[<] 1) ?_ hlb_lim
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  have hfin := finite_superlevel_lam (antitone_univariateEigenvalue S₁)
    (tendsto_univariateEigenvalue_atTop_zero hS₁) hx
  have hsub : ({1, 2} : Set ℕ+) ⊆
      {j : ℕ+ | x ^ 2 * univariateEigenvalue S₁ 1 < univariateEigenvalue S₁ j} := by
    have hxsq : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
    intro j hj
    rcases (by simpa using hj : j = 1 ∨ j = 2) with rfl | rfl
    · simp only [Set.mem_ofPred_eq]; nlinarith
    · simp only [Set.mem_ofPred_eq, hlam2]; nlinarith
  have htwo_le : 2 ≤ jCount (univariateEigenvalue S₁) x := by
    rw [jCount_of_mem_Ioo hx]
    calc 2 = ({1, 2} : Set ℕ+).ncard := (Set.ncard_pair (by decide : (1 : ℕ+) ≠ 2)).symm
      _ ≤ _ := Set.ncard_le_ncard hsub hfin
  have hden_pos : 0 < (Real.log x⁻¹) ^ t :=
    Real.rpow_pos_of_pos (Real.log_pos ((one_lt_inv₀ hx.1).mpr hx.2)) t
  rw [bRatio_eq_log_div]
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by norm_num) (by exact_mod_cast htwo_le)) hden_pos.le

private noncomputable def superExpMult2Seq (n : ℕ) : ℝ := superExpSeq (n / 2)
private lemma superExpMult2Seq_nonneg (n : ℕ) : 0 ≤ superExpMult2Seq n := superExpSeq_nonneg (n / 2)
private lemma superExpMult2Seq_antitone : Antitone superExpMult2Seq := fun _ _ hmn ↦
  superExpSeq_antitone (Nat.div_le_div_right hmn (c := 2))
private lemma tendsto_superExpMult2Seq : Tendsto superExpMult2Seq atTop (𝓝 0) :=
  tendsto_superExpSeq.comp <| tendsto_atTop_atTop.mpr fun N ↦
    ⟨2 * N, fun _ hn ↦ (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)⟩

/-- Compact diagonal operator on $\ell^2(\mathbb{N}, \mathbb{R})$ with top eigenvalue multiplicity
$m = 2$ ($\lambda_1 = \lambda_2 = e^2 > 1$). -/
noncomputable def superExpMult2DiagOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  diagOpAntitone superExpMult2Seq superExpMult2Seq_nonneg superExpMult2Seq_antitone
private lemma superExpMult2DiagOp_eq :
    superExpMult2DiagOp =
      diagOpAntitone superExpMult2Seq superExpMult2Seq_nonneg superExpMult2Seq_antitone := by
  dsimp [superExpMult2DiagOp]

/-- `superExpMult2DiagOp` is a compact operator. -/
theorem isCompactOperator_superExpMult2DiagOp : IsCompactOperator superExpMult2DiagOp :=
  isCompactOperator_diagOpAntitone superExpMult2Seq_nonneg superExpMult2Seq_antitone
    tendsto_superExpMult2Seq

/-- The top squared singular value of `superExpMult2DiagOp` satisfies $\lambda_1 = e^2 > 1$. -/
theorem one_lt_univariateEigenvalue_superExpMult2DiagOp_one :
    1 < univariateEigenvalue superExpMult2DiagOp 1 := by
  have heq :
      univariateEigenvalue superExpMult2DiagOp 1 = univariateEigenvalue superExpDiagOp 1 := by
    rw [superExpMult2DiagOp_eq, superExpDiagOp_eq, univariateEigenvalue_diagOpAntitone,
      univariateEigenvalue_diagOpAntitone]
    have h0 : (1 : ℕ+).natPred / 2 = (1 : ℕ+).natPred := by decide
    simp only [superExpMult2Seq, h0]
  rw [heq]; exact one_lt_univariateEigenvalue_superExpDiagOp_one

/-- `superExpMult2DiagOp` has top eigenvalue multiplicity $m \ge 2$ ($\lambda_2 = \lambda_1$). -/
theorem univariateEigenvalue_superExpMult2DiagOp_two_eq_one :
    univariateEigenvalue superExpMult2DiagOp 2 = univariateEigenvalue superExpMult2DiagOp 1 := by
  rw [superExpMult2DiagOp_eq, univariateEigenvalue_diagOpAntitone,
    univariateEigenvalue_diagOpAntitone]
  have h0 : (2 : ℕ+).natPred / 2 = (1 : ℕ+).natPred / 2 := by decide
  simp only [superExpMult2Seq, h0]

/-- **Counterexample to `wt8.tex` line 779.** For the compact operator `superExpMult2DiagOp`
with $\lambda_1 = \lambda_2 = e^2 > 1$ and any $t > 0$, $b(x) = \ln j(x) / (\ln x^{-1})^t$ is not
bounded above on $(0, 1)$. -/
theorem errata_wt8_line779_unbounded_on_Ioo {t : ℝ} (ht : 0 < t) :
    ¬ ∃ M : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ bRatio (univariateEigenvalue superExpMult2DiagOp) t x ∧
        bRatio (univariateEigenvalue superExpMult2DiagOp) t x ≤ M := by
  rintro ⟨M, hM⟩
  have hlim := tendsto_bRatio_nhdsLT_one_of_eq isCompactOperator_superExpMult2DiagOp
    (zero_lt_one.trans one_lt_univariateEigenvalue_superExpMult2DiagOp_one)
    univariateEigenvalue_superExpMult2DiagOp_two_eq_one ht
  obtain ⟨x, hx_gt, hx_mem⟩ :=
    ((tendsto_atTop.mp hlim (M + 1)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  linarith [(hM x hx_mem).2]

end ErrataLine779Counterexample

end Papers.arxiv_2606_13339
