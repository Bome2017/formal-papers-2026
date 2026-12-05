module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Abbas, Abdelhalim Azzouz, Gauhar
   Rahman, Khidir Shaib Mohamed, "A fractional variational problem on a continuous-discrete time
   scale: coercivity and weak solvability", arXiv:2603.14178v2, https://arxiv.org/abs/2603.14178.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».arxiv_2603_14178.NeumannKernel

/-!
# Global Poincaré Inequality and Mean-Zero Hilbert Space $\mathcal{H}_{\alpha,0}$

Formalizes Theorem 4.2 (`\label{thm:global-poincare}`, `\eqref{eq:global-poincare}`) and
Corollary 4.3 (`\label{cor:H0-hilbert}`) from Section 4 of Abbas, Azzouz, Rahman, and Mohamed,
*A fractional variational problem on a continuous-discrete time scale: coercivity and weak
solvability* (`arXiv:2603.14178v2`).

## Main declarations

- Theorem 4.2 (global Poincaré inequality): `global_poincare_interface_discrete`,
  `global_poincare`, `global_poincare_meanZero`.
- Corollary 4.3 (Hilbert space $\mathcal{H}_{\alpha,0}(\mathbb{T})$): `isClosed_meanZeroSubspace`,
  `instCompleteSpaceMeanZeroSubspace`, `meanZeroEnergyCore`, `meanZero_norm_sq_equiv`.

## Source correspondence

Section 4 (`\label{sec:neumann}`, Theorem 4.2 `\label{thm:global-poincare}`,
`\eqref{eq:global-poincare}`, lines 632–658; Corollary 4.3 `\label{cor:H0-hilbert}`,
lines 661–664) of `arXiv:2603.14178v2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14178

open MeasureTheory
open scoped InnerProductSpace

/-! ### 3. Global Poincaré inequality (Theorem 4.2) and $\mathcal{H}_{\alpha,0}$ (Corollary 4.3) -/

private lemma norm_sq_unitIntervalLp_eq_mean_add_osc
    (v : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) :
    ‖v‖ ^ 2 = |unitIntervalMean v| ^ 2 + ‖v - unitIntervalConstLp (unitIntervalMean v)‖ ^ 2 := by
  have h0 : unitIntervalConstLp (0 : ℝ) = 0 :=
    Lp.ext ((unitIntervalConstLp_coeFn 0).trans (Lp.coeFn_zero ℝ 2 _).symm)
  have hlhs : ‖v‖ ^ 2 = ∫ x in Set.Ioo (0 : ℝ) 1, |(0 : ℝ) - (v : ℝ → ℝ) x| ^ 2 := by
    conv_lhs => rw [← sub_zero v, ← h0, norm_sq_sub_unitIntervalConstLp]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [abs_sub_comm])
  rw [hlhs, integral_Ioo_abs_sub_sq_eq_unitIntervalMean v 0, zero_sub, abs_neg]

private lemma global_poincare_meanZero_interface_discrete {N : ℕ} (hN : 1 ≤ N) {α : ℝ}
    (hα : 0 < α) {w : HybridSpace N α} (hw : w ∈ meanZeroSubspace N α) :
    ‖w.toHybridL2‖ ^ 2 ≤ 4 * hybridPoincareConst N α * (2 * energyCD α w + energyDD α w.disc) := by
  set zbar : ℝ := unitIntervalMean w.cont.toLp
  set oscC : ℝ := ‖w.cont.toLp - unitIntervalConstLp zbar‖ ^ 2
  set oscD : ℝ := ∑ k ∈ hybridDiscreteNodes N, |w.coeff k - zbar| ^ 2
  have hw_ph := (mem_meanZeroSubspace_iff_phases w).mp hw
  have hmean_rel : ((N : ℝ) + 1) * zbar = -∑ k ∈ hybridDiscreteNodes N, (w.coeff k - zbar) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_hybridDiscreteNodes, nsmul_eq_mul]
    linarith only [hw_ph]
  have hcs_sum : ((N : ℝ) + 1) ^ 2 * |zbar| ^ 2 ≤ (N : ℝ) * oscD := by
    let xvec : EuclideanSpace ℝ (Fin N) :=
      WithLp.toLp 2 fun i : Fin N ↦ w.coeff (hybridNodeNat i) - zbar
    let ovec : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun _ : Fin N ↦ (1 : ℝ)
    have hcs := (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg (norm_nonneg xvec) (norm_nonneg ovec))).mpr (abs_real_inner_le_norm xvec ovec)
    rw [sq_abs, mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply] at hcs
    have hinner : (∑ i : Fin N, ⟪xvec i, ovec i⟫_ℝ) = -(((N : ℝ) + 1) * zbar) := by
      have hterm : ∀ i : Fin N, ⟪xvec i, ovec i⟫_ℝ = w.coeff (hybridNodeNat i) - zbar := by
        intro i
        have ho : ovec i = 1 := rfl
        have hx : xvec i = w.coeff (hybridNodeNat i) - zbar := rfl
        rw [RCLike.inner_apply, RCLike.conj_to_real, ho, hx, one_mul]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
        ← sum_hybridDiscreteNodes_eq_sum_fin N fun k ↦ w.coeff k - zbar, hmean_rel, neg_neg]
    have hxsq : (∑ i : Fin N, ⟪xvec i, xvec i⟫_ℝ) = oscD := by
      have hterm : ∀ i : Fin N, ⟪xvec i, xvec i⟫_ℝ = |w.coeff (hybridNodeNat i) - zbar| ^ 2 := by
        intro i
        have hx : xvec i = w.coeff (hybridNodeNat i) - zbar := rfl
        rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, hx]
      exact (Finset.sum_congr rfl fun i _ ↦ hterm i).trans
        (sum_hybridDiscreteNodes_eq_sum_fin N fun k ↦ |w.coeff k - zbar| ^ 2).symm
    have hosq : (∑ i : Fin N, ⟪ovec i, ovec i⟫_ℝ) = (N : ℝ) := by
      have hterm : ∀ i : Fin N, ⟪ovec i, ovec i⟫_ℝ = (1 : ℝ) := by
        intro i
        have ho : ovec i = 1 := rfl
        rw [RCLike.inner_apply, RCLike.conj_to_real, ho, one_mul]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hinner, hxsq, hosq, neg_sq, mul_pow, ← sq_abs zbar, mul_comm oscD (N : ℝ)] at hcs
    exact hcs
  have hzbar_bound : (2 * (N : ℝ) + 1) * |zbar| ^ 2 ≤ 2 * oscD := by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hcoef : (2 * (N : ℝ) + 1) * (N : ℝ) ≤ 2 * ((N : ℝ) + 1) ^ 2 := by nlinarith [hN0]
    have hosc0 : 0 ≤ oscD := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos (Nat.cast_add_one_pos N))
    calc ((N : ℝ) + 1) ^ 2 * ((2 * (N : ℝ) + 1) * |zbar| ^ 2)
        = (2 * (N : ℝ) + 1) * (((N : ℝ) + 1) ^ 2 * |zbar| ^ 2) := by ring
      _ ≤ (2 * (N : ℝ) + 1) * ((N : ℝ) * oscD) :=
          mul_le_mul_of_nonneg_left hcs_sum (by linarith only [hN0])
      _ = ((2 * (N : ℝ) + 1) * (N : ℝ)) * oscD := by ring
      _ ≤ (2 * ((N : ℝ) + 1) ^ 2) * oscD := mul_le_mul_of_nonneg_right hcoef hosc0
      _ = ((N : ℝ) + 1) ^ 2 * (2 * oscD) := by ring
  have hdisc_bound : (∑ k ∈ hybridDiscreteNodes N, |w.coeff k| ^ 2) ≤
      2 * oscD + 2 * (N : ℝ) * |zbar| ^ 2 := by
    have hs := Finset.sum_le_sum fun k (_ : k ∈ hybridDiscreteNodes N) ↦ (by
      rw [sq_abs, sq_abs, sq_abs]
      linarith only [sq_nonneg (w.coeff k - 2 * zbar), show 2 * (w.coeff k - zbar) ^ 2 +
        2 * zbar ^ 2 - w.coeff k ^ 2 = (w.coeff k - 2 * zbar) ^ 2 by ring] :
      |w.coeff k| ^ 2 ≤ 2 * |w.coeff k - zbar| ^ 2 + 2 * |zbar| ^ 2)
    rwa [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_hybridDiscreteNodes,
      nsmul_eq_mul, ← mul_assoc, mul_comm (N : ℝ) 2] at hs
  have hnorm_l2 : ‖w.toHybridL2‖ ^ 2 ≤ 4 * (oscC + oscD) := by
    rw [w.norm_sq_toHybridL2, ← w.sum_hybridDiscreteNodes_coeff_sq,
      norm_sq_unitIntervalLp_eq_mean_add_osc w.cont.toLp]
    linarith only [sq_nonneg (‖w.cont.toLp - unitIntervalConstLp zbar‖), hzbar_bound, hdisc_bound]
  exact hnorm_l2.trans ((mul_le_mul_of_nonneg_left (hybrid_poincare_interface_discrete hN hα w)
    zero_le_four).trans_eq (mul_assoc _ _ _).symm)

private lemma energyCD_sub_hybridConst (N : ℕ) (α c : ℝ) (u : HybridSpace N α) :
    energyCD α (u - hybridConst N α c) = energyCD α u := by
  rw [energyCD_eq_sum_nodes, energyCD_eq_sum_nodes]
  refine Finset.sum_congr rfl fun k _ ↦ integral_congr_ae ?_
  have hcoeff : (u - hybridConst N α c).coeff k = u.coeff k - c := by
    rw [HybridSpace.coeff_def, HybridSpace.coeff_def]; split_ifs
    simp only [HybridSpace.sub_disc, hybridConst_disc, PiLp.sub_apply]
  rw [HybridSpace.sub_cont, GagliardoH.toLp_sub, hybridConst_cont,
    gagliardoConst_toLp_eq_unitIntervalConstLp]
  filter_upwards [Lp.coeFn_sub u.cont.toLp (unitIntervalConstLp c),
    unitIntervalConstLp_coeFn c] with x hx hc; rw [hcoeff, hx, Pi.sub_apply, hc]; congr 3; ring

private lemma energyDD_sub_hybridConst (N : ℕ) (α c : ℝ) (u : HybridSpace N α) :
    energyDD α (u - hybridConst N α c).disc = energyDD α u.disc := by
  rw [energyDD_def, energyDD_def]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [HybridSpace.sub_disc, hybridConst_disc, PiLp.sub_apply, sub_sub_sub_cancel_right]

/-- Theorem 4.2 (`\label{thm:global-poincare}`, lines 640–658):
$\|u - \langle u \rangle_\mu\|_{L^2}^2 \le 4 C_P (2 \mathcal{E}_{\mathrm{cd}}(u) +
\mathcal{E}_{\mathrm{dd}}(a))$. -/
theorem global_poincare_interface_discrete {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    (u : HybridSpace N α) : ‖(u - hybridConst N α u.hybridMean).toHybridL2‖ ^ 2 ≤
      4 * hybridPoincareConst N α * (2 * energyCD α u + energyDD α u.disc) := by
  have h := global_poincare_meanZero_interface_discrete hN hα
    (sub_hybridConst_mean_mem_meanZeroSubspace u)
  rwa [energyCD_sub_hybridConst, energyDD_sub_hybridConst] at h

/-- Theorem 4.2 (`\label{thm:global-poincare}`, `\eqref{eq:global-poincare}`, lines 632–638):
$\|u - \langle u \rangle_\mu\|_{L^2(\mathbb{T}, \mu)}^2 \le 4 C_P \mathcal{E}_\alpha(u)$. -/
theorem global_poincare {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) (u : HybridSpace N α) :
    ‖(u - hybridConst N α u.hybridMean).toHybridL2‖ ^ 2 ≤
      4 * hybridPoincareConst N α * hybridEnergy α u := by
  refine (global_poincare_interface_discrete hN hα u).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_four (hybridPoincareConst_pos N α).le))
  rw [hybridEnergy_decomposition, energyCC_def]
  linarith only [gagliardoSeminormSq_nonneg α (Set.Ioo (0 : ℝ) 1) u.cont]

/-- Theorem 4.2 (`\label{thm:global-poincare}`, line 637):
$\|u\|_{L^2}^2 \le 4 C_P \mathcal{E}_\alpha(u)$ for $u \in \mathcal{H}_{\alpha,0}$. -/
theorem global_poincare_meanZero {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    {u : HybridSpace N α} (hu : u ∈ meanZeroSubspace N α) :
    ‖u.toHybridL2‖ ^ 2 ≤ 4 * hybridPoincareConst N α * hybridEnergy α u := by
  simpa only [(mem_meanZeroSubspace_iff_hybridMean u).mp hu, hybridConst_zero, sub_zero] using
    global_poincare hN hα u

/-- Corollary 4.3 (`\label{cor:H0-hilbert}`, line 661): $\mathcal{H}_{\alpha,0}$ is closed. -/
theorem isClosed_meanZeroSubspace (N : ℕ) (α : ℝ) :
    IsClosed (meanZeroSubspace N α : Set (HybridSpace N α)) := by
  rw [show (meanZeroSubspace N α : Set (HybridSpace N α)) = (hybridIntegralCLM N α) ⁻¹' {0} from
    Set.ext fun u ↦ by
      simp only [SetLike.mem_coe, mem_meanZeroSubspace_iff, Set.mem_preimage,
        Set.mem_singleton_iff, hybridIntegralCLM_apply]]
  exact isClosed_singleton.preimage (hybridIntegralCLM N α).continuous

/-- Corollary 4.3 (`\label{cor:H0-hilbert}`): completeness of $\mathcal{H}_{\alpha,0}$. -/
instance instCompleteSpaceMeanZeroSubspace (N : ℕ) (α : ℝ) :
    CompleteSpace (meanZeroSubspace N α) :=
  (isClosed_meanZeroSubspace N α).completeSpace_coe

/-- Corollary 4.3 (`\label{cor:H0-hilbert}`, lines 661–664): $\mathfrak{a}$ induces a real inner
product core on $\mathcal{H}_{\alpha,0}(\mathbb{T})$. -/
@[instance_reducible]
def meanZeroEnergyCore {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    InnerProductSpace.Core ℝ (meanZeroSubspace N α) where
  inner u φ := hybridBilin α u.1 φ.1
  conj_inner_symm u φ := by simp only [RCLike.conj_to_real, hybridBilin_comm]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real, hybridBilin_self]; exact hybridEnergy_nonneg α u.1
  definite u hu := by
    rw [hybridBilin_self] at hu; have hp :=
      global_poincare_meanZero hN hα u.2; rw [hu, mul_zero] at hp
    exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [u.1.norm_sq_eq,
      le_antisymm hp (sq_nonneg _), hu, add_zero])))
  add_left u₁ u₂ φ := hybridBilin_add_left α u₁.1 u₂.1 φ.1
  smul_left u φ c := by simp only [RCLike.conj_to_real]; exact hybridBilin_smul_left α c u.1 φ.1

/-- Corollary 4.3 (`\label{cor:H0-hilbert}`, line 663): norm equivalence on
$\mathcal{H}_{\alpha,0}$. -/
theorem meanZero_norm_sq_equiv {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    {u : HybridSpace N α} (hu : u ∈ meanZeroSubspace N α) :
    hybridEnergy α u ≤ ‖u‖ ^ 2 ∧
      ‖u‖ ^ 2 ≤ (1 + 4 * hybridPoincareConst N α) * hybridEnergy α u := by
  rw [u.norm_sq_eq]; exact ⟨le_add_of_nonneg_left (sq_nonneg _),
    by linarith only [global_poincare_meanZero hN hα hu]⟩

end Papers.arxiv_2603_14178
