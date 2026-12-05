module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, A. Habbal, M. Jahid, L.
   Maniar, A. Ratnani, "Backward problem for a degenerate viscous Hamilton-Jacobi equation:
   stability and numerical identification", arXiv:2603.09509v1, https://arxiv.org/abs/2603.09509v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09509.LandweberConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Section 4 Counterexamples to Literal Statements (`arXiv:2603.09509`)

Provides concrete, standard-Lean-axiom counterexamples showing the necessity of the sharp repairs
for Section 4 of `arXiv:2603.09509`:

1. `semigroup_poly_eigen` and `inputOutputOp_poly_eigen`: exact exponential decay of the
   degenerate heat semigroup `degenerateSemigroup` on `a(x) = x(1 - x)` for the eigenmode
   `u(x) = x(1 - x) ∈ H²_{1/a}(0,1)`.
2. `landweber_alpha_gt_two_diverges`: constant step size `α_* > 0` without an upper bound
   (`Identication_HJ.tex:821`) causes both `misfitFunctional` and `‖misfitGrad‖` to diverge
   exponentially on `inputOutputOp`.
3. `landweber_stepsize_gt_one_step_bound_counterexample`: even for `α_* ∈ (1, 2)` satisfying
   Remark `(ii)` (`Identication_HJ.tex:814`), the Lemma `L828` inequality
   `‖f_{n+1} - f_n‖² ≤ 2 (J(f_n) - J(f_{n+1}))` fails without `α_* ≤ 1`.
4. `landweber_unprojected_exits_W_counterexample`: unprojected Landweber iteration `\eqref{44}`
   from `f₀ ∈ W` with `α = 1` exits the admissible ball `W` at step `n = 1` and fails to converge
   weakly to any element of `W` (`Identication_HJ.tex:830`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09509

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped Topology InnerProductSpace

section Section4Counterexamples

/-- Exact eigenmode decay of `degenerateSemigroup` on `a(x) = x(1 - x)` when
`u.aSecondDeriv = (-2 : ℝ) • u.toL2Inv`. -/
theorem semigroup_poly_eigen
    (u : H2InvWeight (fun x : ℝ ↦ x * (1 - x)))
    (hu : u.aSecondDeriv = (-2 : ℝ) • u.toL2Inv) {t : ℝ} (ht : 0 ≤ t) :
    let S := (degenerateSemigroup H2InvWeight.nonvacuity_weight_poly).toStronglyContinuousSemigroup
    S.realOperator t u.toL2Inv = Real.exp (-2 * t) • u.toL2Inv := by
  let ha : IsDegenerateWeight (fun x : ℝ ↦ x * (1 - x)) := H2InvWeight.nonvacuity_weight_poly
  let S := (degenerateSemigroup ha).toStronglyContinuousSemigroup
  let y : ℝ → L2InvWeight (fun x : ℝ ↦ x * (1 - x)) := fun r ↦ S.realOperator r u.toL2Inv
  let z : ℝ → L2InvWeight (fun x : ℝ ↦ x * (1 - x)) := fun r ↦ Real.exp (-2 * r) • u.toL2Inv
  have hmem := u.toL2Inv_mem_degenerateOp_domain ha
  have hu_gen_dom : u.toL2Inv ∈ S.generator.domain := by
    rw [degenerateSemigroup_generator]
    exact hmem
  have hu_dom : u.toL2Inv ∈ S.domain := by
    rw [← S.generator_domain]
    exact hu_gen_dom
  have hgen_u : S.generator ⟨u.toL2Inv, hu_gen_dom⟩ = (-2 : ℝ) • u.toL2Inv := by
    have heq : S.generator ⟨u.toL2Inv, hu_gen_dom⟩ = degenerateOp ha ⟨u.toL2Inv, hmem⟩ :=
      (LinearPMap.ext_iff.mp (degenerateSemigroup_generator ha)).2
        (x := u.toL2Inv) (hf := hu_gen_dom) (hg := hmem)
    rw [heq, degenerateOp_apply ha u hmem, hu]
  have hys : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivWithinAt y ((-2 : ℝ) • y s) (Set.Icc 0 t) s := by
    intro s hs
    have hd := (S.realOperator_hasDerivWithinAt_Ici ⟨u.toL2Inv, hu_dom⟩ hs.1).mono
      (fun r (hr : r ∈ Set.Icc (0 : ℝ) t) ↦ hr.1)
    have hcomm :
        S.generator ⟨S.realOperator s u.toL2Inv,
          by rw [S.generator_domain]; exact S.realOperator_mem_domain hu_dom⟩ =
          (-2 : ℝ) • y s := by
      rw [S.realOperator_generator_map ⟨u.toL2Inv, hu_dom⟩, hgen_u, map_smul]
    exact hcomm ▸ hd
  have hzs : ∀ s : ℝ, HasDerivAt z ((-2 : ℝ) • z s) s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * r)) (-2 * Real.exp (-2 * s)) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ (-2 : ℝ) * r) (-2) s := by
        simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
      simpa [mul_comm] using hlin.exp
    have h2 : HasDerivAt z ((-2 * Real.exp (-2 * s)) • u.toL2Inv) s := h1.smul_const u.toL2Inv
    simpa [z, smul_smul] using h2
  let φ : ℝ → ℝ := fun r ↦ ‖y r - z r‖ ^ 2
  have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivWithinAt φ (-4 * φ s) (Set.Icc 0 t) s := by
    intro s hs
    have hsub : HasDerivWithinAt (fun r ↦ y r - z r) ((-2 : ℝ) • (y s - z s)) (Set.Icc 0 t) s := by
      convert (hys s hs).sub (hzs s).hasDerivWithinAt using 1
      rw [smul_sub]
    have hin := hsub.inner ℝ hsub
    have hnorm : (fun r ↦ ⟪y r - z r, y r - z r⟫_ℝ) = φ := by
      ext r; exact real_inner_self_eq_norm_sq _
    have hval : ⟪y s - z s, (-2 : ℝ) • (y s - z s)⟫_ℝ +
        ⟪(-2 : ℝ) • (y s - z s), y s - z s⟫_ℝ = -4 * φ s := by
      rw [real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
      dsimp only [φ]
      ring
    rw [hnorm, hval] at hin
    exact hin
  have hcont : ContinuousOn φ (Set.Icc 0 t) :=
    fun s hs ↦ (hφ_deriv s hs).continuousWithinAt
  have heq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcont
    (fun s hs ↦ ((hφ_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt)
    ((hcont.const_mul (-4 : ℝ)).intervalIntegrable_of_Icc ht)
  have hnonpos : ∫ s in (0 : ℝ)..t, -4 * φ s ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg ht fun s _ ↦ ?_
    have hφnn : 0 ≤ φ s := sq_nonneg _
    linarith
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ, y, z]
    rw [S.realOperator_zero_apply, mul_zero, Real.exp_zero, one_smul, sub_self, norm_zero,
      zero_pow two_ne_zero]
  have hφt : φ t = 0 := by
    have hnn : 0 ≤ φ t := sq_nonneg _
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hφt))

/-- Exact eigenmode formula for `inputOutputOp` on `a(x) = x(1 - x)` when
`u.aSecondDeriv = (-2 : ℝ) • u.toL2Inv`. -/
theorem inputOutputOp_poly_eigen
    (u : H2InvWeight (fun x : ℝ ↦ x * (1 - x)))
    (hu : u.aSecondDeriv = (-2 : ℝ) • u.toL2Inv) {T : ℝ} (hT : 0 ≤ T) :
    inputOutputOp H2InvWeight.nonvacuity_weight_poly T u.toL2Inv =
      Real.exp (-2 * T) • u.toL2Inv := by
  rw [inputOutputOp_apply]
  exact semigroup_poly_eigen u hu hT

private theorem landweberIter_eigen_zero_data {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ψ : H →L[ℝ] H} (hsa : IsSelfAdjoint Ψ)
    {f₀ : H} {lam : ℝ} (hΨf : Ψ f₀ = lam • f₀) (α : ℝ) (n : ℕ) :
    landweberIter Ψ 0 (fun _ ↦ α) f₀ n = ((1 - α * lam ^ 2) ^ n) • f₀ := by
  have hadj : Ψ.adjoint = Ψ := ContinuousLinearMap.isSelfAdjoint_iff'.mp hsa
  induction n with
  | zero => rw [landweberIter_zero, pow_zero, one_smul]
  | succ k ih =>
    rw [landweberIter_succ, ih, genMisfitGrad_apply, hadj, map_smul, hΨf, sub_zero,
      smul_smul, map_smul, hΨf, smul_smul, smul_smul, ← sub_smul]
    congr 1
    rw [pow_succ]
    ring

/-- Counterexample (`Identication_HJ.tex:821`): without an upper bound on the constant step size
`α > 0`, the Landweber iteration on `inputOutputOp` diverges exponentially in both `J(f_n)` and
`‖J'(f_n)‖`. -/
theorem landweber_alpha_gt_two_diverges :
    ∃ (a : ℝ → ℝ) (ha : IsDegenerateWeight a) (T α : ℝ) (uTδ f₀ : L2InvWeight a),
      0 < T ∧ 2 < α ∧
      let f := landweberIter (inputOutputOp ha T) uTδ (fun _ ↦ α) f₀
      (∀ n : ℕ, misfitFunctional a ha T uTδ (f n) < misfitFunctional a ha T uTδ (f (n + 1))) ∧
      ¬ Antitone (fun n ↦ misfitFunctional a ha T uTδ (f n)) ∧
      ¬ Tendsto (fun n ↦ ‖misfitGrad a ha T uTδ (f n)‖) atTop (𝓝 0) := by
  let a : ℝ → ℝ := fun x ↦ x * (1 - x)
  let ha : IsDegenerateWeight a := H2InvWeight.nonvacuity_weight_poly
  obtain ⟨u, hu_ne, hu_eig⟩ := H2InvWeight.exists_nonzero_h2InvWeight_poly
  let T : ℝ := 1 / 4
  let lam : ℝ := Real.exp (-2 * T)
  let α : ℝ := 2 / lam ^ 2 + 1
  have hT : 0 < T := by norm_num [T]
  have hlam_pos : 0 < lam := Real.exp_pos _
  have hlam_lt : lam < 1 := Real.exp_lt_one_iff.mpr (by norm_num [T])
  have hlam_sq_lt : lam ^ 2 < 1 := pow_lt_one₀ hlam_pos.le hlam_lt two_ne_zero
  have hα_gt : 2 < α := by
    have h1 : 2 < 2 / lam ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hlam_pos)).mpr (by nlinarith)
    linarith [h1]
  refine ⟨a, ha, T, α, 0, u.toL2Inv, hT, hα_gt, ?_⟩
  intro f
  have hΨf : inputOutputOp ha T u.toL2Inv = lam • u.toL2Inv :=
    inputOutputOp_poly_eigen u hu_eig hT.le
  have hsa := inputOutputOp_isSelfAdjoint ha hT.le
  let r : ℝ := 1 - α * lam ^ 2
  have hr_eq : r = -(1 + lam ^ 2) := by
    dsimp only [r, α]
    field_simp [hlam_pos.ne']
    ring
  have habs_r : 1 < |r| := by
    rw [hr_eq, abs_neg, abs_of_pos (by positivity)]
    linarith [sq_pos_of_pos hlam_pos]
  have hf_eq : ∀ n : ℕ, f n = (r ^ n) • u.toL2Inv :=
    landweberIter_eigen_zero_data hsa hΨf α
  have hu_pos : 0 < ‖u.toL2Inv‖ := norm_pos_iff.mpr hu_ne
  have hJ_formula : ∀ n : ℕ,
      misfitFunctional a ha T 0 (f n) = (1 / 2 : ℝ) * (r ^ 2) ^ n * lam ^ 2 * ‖u.toL2Inv‖ ^ 2 :=
    fun n ↦ by
      rw [misfitFunctional_apply, hf_eq n, map_smul, hΨf, sub_zero, smul_smul, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2]
      ring
  have hJ_inc : ∀ n : ℕ,
      misfitFunctional a ha T 0 (f n) < misfitFunctional a ha T 0 (f (n + 1)) := fun n ↦ by
    rw [hJ_formula n, hJ_formula (n + 1)]
    have hr2_gt : 1 < r ^ 2 := by
      have := pow_lt_pow_left₀ habs_r zero_le_one two_ne_zero
      simpa [sq_abs] using this
    have hcoeff_pos : 0 < (1 / 2 : ℝ) * (r ^ 2) ^ n * lam ^ 2 * ‖u.toL2Inv‖ ^ 2 := by positivity
    have hmul := mul_lt_mul_of_pos_left hr2_gt hcoeff_pos
    rw [mul_one] at hmul
    calc (1 / 2 : ℝ) * (r ^ 2) ^ n * lam ^ 2 * ‖u.toL2Inv‖ ^ 2
        < (1 / 2 : ℝ) * (r ^ 2) ^ n * lam ^ 2 * ‖u.toL2Inv‖ ^ 2 * r ^ 2 := hmul
      _ = (1 / 2 : ℝ) * (r ^ 2) ^ (n + 1) * lam ^ 2 * ‖u.toL2Inv‖ ^ 2 := by
          rw [pow_succ]; ring
  have hnot_anti : ¬ Antitone (fun n ↦ misfitFunctional a ha T 0 (f n)) := fun hanti ↦ by
    have h01 := hanti (Nat.zero_le 1)
    linarith [hJ_inc 0]
  have hgrad_formula : ∀ n : ℕ,
      ‖misfitGrad a ha T 0 (f n)‖ = |r| ^ n * (lam ^ 2 * ‖u.toL2Inv‖) := fun n ↦ by
    rw [misfitGrad_apply, hf_eq n, map_smul, hΨf, sub_zero, smul_smul, map_smul, hΨf,
      smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos hlam_pos]
    ring
  have hnot_tend : ¬ Tendsto (fun n ↦ ‖misfitGrad a ha T 0 (f n)‖) atTop (𝓝 0) := by
    intro htend
    have hpos_base : 0 < lam ^ 2 * ‖u.toL2Inv‖ := by positivity
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hpos_base)).exists
    have hN_ge := hN
    rw [hgrad_formula N] at hN_ge
    have hrN_ge : 1 ≤ |r| ^ N := one_le_pow₀ habs_r.le
    nlinarith
  exact ⟨hJ_inc, hnot_anti, hnot_tend⟩

/-- Counterexample (`Identication_HJ.tex:814, 821, 828`): even when `1 < α_* < 2` satisfies
Remark `(ii)` with `λ₀ = 1` and `λ₁ = 1/6`, the Lemma `L828` inequality
`‖f_{n+1} - f_n‖² ≤ 2 (J(f_n) - J(f_{n+1}))` fails without `α_* ≤ 1`. -/
theorem landweber_stepsize_gt_one_step_bound_counterexample :
    ∃ (a : ℝ → ℝ) (ha : IsDegenerateWeight a) (T α l₀ l₁ : ℝ) (uTδ f₀ : L2InvWeight a),
      0 < T ∧ 1 < α ∧ α < 2 ∧ 0 < l₀ ∧ 0 < l₁ ∧ l₀ ≤ α ∧ α ≤ 2 / (1 + 2 * l₁) ∧
      let f := landweberIter (inputOutputOp ha T) uTδ (fun _ ↦ α) f₀
      2 * (misfitFunctional a ha T uTδ (f 0) - misfitFunctional a ha T uTδ (f 1)) <
        ‖f 1 - f 0‖ ^ 2 := by
  let a : ℝ → ℝ := fun x ↦ x * (1 - x)
  let ha : IsDegenerateWeight a := H2InvWeight.nonvacuity_weight_poly
  obtain ⟨u, hu_ne, hu_eig⟩ := H2InvWeight.exists_nonzero_h2InvWeight_poly
  let T : ℝ := 1 / 8
  let α : ℝ := 3 / 2
  let l₀ : ℝ := 1
  let l₁ : ℝ := 1 / 6
  refine ⟨a, ha, T, α, l₀, l₁, 0, u.toL2Inv,
    by norm_num [T], by norm_num [α], by norm_num [α], by norm_num [l₀], by norm_num [l₁],
    by norm_num [l₀, α], by norm_num [α, l₁], ?_⟩
  intro f
  have hT : 0 < T := by norm_num [T]
  let lam : ℝ := Real.exp (-2 * T)
  have hΨf : inputOutputOp ha T u.toL2Inv = lam • u.toL2Inv :=
    inputOutputOp_poly_eigen u hu_eig hT.le
  have hsa := inputOutputOp_isSelfAdjoint ha hT.le
  have hf0 : f 0 = u.toL2Inv := landweberIter_zero _ _ _ _
  have hf1 : f 1 = (1 - α * lam ^ 2) • u.toL2Inv := by
    simpa [f] using landweberIter_eigen_zero_data hsa hΨf α 1
  have hdiff : f 1 - f 0 = (-(α * lam ^ 2)) • u.toL2Inv := by
    rw [hf1, hf0]
    nth_rw 2 [← one_smul ℝ u.toL2Inv]
    rw [← sub_smul]
    congr 1; ring
  have hlhs : 2 * (misfitFunctional a ha T 0 (f 0) - misfitFunctional a ha T 0 (f 1)) =
      α * lam ^ 4 * (2 - α * lam ^ 2) * ‖u.toL2Inv‖ ^ 2 := by
    rw [misfitFunctional_apply, misfitFunctional_apply, hf0, hf1, hΨf, map_smul, hΨf,
      sub_zero, sub_zero, smul_smul]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hrhs : ‖f 1 - f 0‖ ^ 2 = α ^ 2 * lam ^ 4 * ‖u.toL2Inv‖ ^ 2 := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hexp_ge : (1 / 2 : ℝ) ≤ lam ^ 2 := by
    have he := Real.add_one_le_exp (-1 / 2 : ℝ)
    have hsq : lam ^ 2 = Real.exp (-1 / 2 : ℝ) := by
      dsimp only [lam, T]
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [hsq]
    linarith
  have hgap : α * (2 - α * lam ^ 2) < α ^ 2 := by
    dsimp only [α]
    nlinarith
  have hlam4_pos : 0 < lam ^ 4 := pow_pos (Real.exp_pos _) 4
  have hu_sq_pos : 0 < ‖u.toL2Inv‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  rw [hlhs, hrhs]
  have h1 : α * lam ^ 4 * (2 - α * lam ^ 2) < α ^ 2 * lam ^ 4 := by nlinarith
  exact mul_lt_mul_of_pos_right h1 hu_sq_pos

/-- Counterexample (`Identication_HJ.tex:830`): even with optimal step size `α = 1` and
`f₀ ∈ admissibleSetW a M`, the unprojected Landweber iteration `\eqref{44}` exits the admissible
ball `W` at step `n = 1` and cannot converge weakly to any element of `W`. -/
theorem landweber_unprojected_exits_W_counterexample :
    ∃ (a : ℝ → ℝ) (ha : IsDegenerateWeight a) (T M : ℝ) (uTδ f₀ : L2InvWeight a),
      0 < T ∧ 0 < M ∧ f₀ ∈ admissibleSetW a M ∧
      let f := landweberIter (inputOutputOp ha T) uTδ (fun _ ↦ 1) f₀
      f 1 ∉ admissibleSetW a M ∧
      ¬ ∃ fstar ∈ admissibleSetW a M,
          Tendsto (fun n ↦ toWeakSpace ℝ (L2InvWeight a) (f n)) atTop
            (𝓝 (toWeakSpace ℝ (L2InvWeight a) fstar)) := by
  let a : ℝ → ℝ := fun x ↦ x * (1 - x)
  let ha : IsDegenerateWeight a := H2InvWeight.nonvacuity_weight_poly
  obtain ⟨u, hu_ne, hu_eig⟩ := H2InvWeight.exists_nonzero_h2InvWeight_poly
  let T : ℝ := 1 / 4
  let M : ℝ := ‖u.toL2Inv‖
  have hT : 0 < T := by norm_num [T]
  have hM : 0 < M := norm_pos_iff.mpr hu_ne
  refine ⟨a, ha, T, M, (2 : ℝ) • u.toL2Inv, u.toL2Inv, hT, hM,
    mem_admissibleSetW_iff.mpr le_rfl, ?_⟩
  intro f
  let lam : ℝ := Real.exp (-2 * T)
  have hlam_pos : 0 < lam := Real.exp_pos _
  have hlam_lt : lam < 1 := Real.exp_lt_one_iff.mpr (by norm_num [T])
  have hΨf : inputOutputOp ha T u.toL2Inv = lam • u.toL2Inv :=
    inputOutputOp_poly_eigen u hu_eig hT.le
  have hadj : (inputOutputOp ha T).adjoint = inputOutputOp ha T :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (inputOutputOp_isSelfAdjoint ha hT.le)
  let c : ℕ → ℝ := fun n ↦ 2 / lam - (2 / lam - 1) * (1 - lam ^ 2) ^ n
  have hf_eq : ∀ n : ℕ, f n = c n • u.toL2Inv := fun n ↦ by
    induction n with
    | zero =>
      dsimp only [f]
      rw [landweberIter_zero, show c 0 = 1 by dsimp only [c]; ring, one_smul]
    | succ k ih =>
      have hstep := landweberIter_succ (inputOutputOp ha T) ((2 : ℝ) • u.toL2Inv)
        (fun _ ↦ (1 : ℝ)) u.toL2Inv k
      change f (k + 1) =
        f k - (1 : ℝ) • genMisfitGrad (inputOutputOp ha T) ((2 : ℝ) • u.toL2Inv) (f k) at hstep
      rw [hstep, ih, one_smul, genMisfitGrad_apply, hadj, map_smul, hΨf, smul_smul, ← sub_smul,
        map_smul, hΨf, smul_smul, ← sub_smul]
      congr 1
      dsimp only [c]
      rw [pow_succ]
      field_simp [hlam_pos.ne']
      ring
  have hc1 : 1 < c 1 := by
    dsimp only [c]
    have hpow : (1 - lam ^ 2) ^ 1 = 1 - lam ^ 2 := pow_one _
    rw [hpow]
    have heq : 2 / lam - (2 / lam - 1) * (1 - lam ^ 2) = 1 + lam * (2 - lam) := by
      field_simp [hlam_pos.ne']; ring
    rw [heq]
    linarith [mul_pos hlam_pos (by linarith : 0 < 2 - lam)]
  have hexit : f 1 ∉ admissibleSetW a M := by
    rw [mem_admissibleSetW_iff, hf_eq 1, norm_smul, Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans hc1)]
    intro hle
    exact (lt_mul_of_one_lt_left hM hc1).not_ge hle
  refine ⟨hexit, ?_⟩
  rintro ⟨fstar, hfstar_mem, htend⟩
  have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto (𝕜 := ℝ) (E := L2InvWeight a)
    (l := atTop) (u := f) (x := fstar)).mp htend (innerSL ℝ u.toL2Inv)
  have hinner_fn : (fun n ↦ innerSL ℝ u.toL2Inv (f n)) =
      fun n ↦ c n * M ^ 2 := funext fun n ↦ by
    rw [innerSL_apply_apply, hf_eq n, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hq0 : 0 ≤ 1 - lam ^ 2 := sub_nonneg.mpr (pow_le_one₀ hlam_pos.le hlam_lt.le)
  have hq1 : 1 - lam ^ 2 < 1 := sub_lt_self 1 (sq_pos_of_pos hlam_pos)
  have hpow_lim : Tendsto (fun n : ℕ ↦ (1 - lam ^ 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hc_lim : Tendsto c atTop (𝓝 (2 / lam)) := by
    simpa [c] using tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow_lim)
  have hlim_val : Tendsto (fun n ↦ innerSL ℝ u.toL2Inv (f n)) atTop (𝓝 ((2 / lam) * M ^ 2)) := by
    rw [hinner_fn]
    exact hc_lim.mul_const (M ^ 2)
  have hinner_star : ⟪u.toL2Inv, fstar⟫_ℝ = (2 / lam) * M ^ 2 :=
    tendsto_nhds_unique (by simpa [Function.comp_def, innerSL_apply_apply] using heval) hlim_val
  have hcs : ⟪u.toL2Inv, fstar⟫_ℝ ≤ M ^ 2 := by
    have hfM : ‖fstar‖ ≤ M := mem_admissibleSetW_iff.mp hfstar_mem
    calc ⟪u.toL2Inv, fstar⟫_ℝ
        ≤ ‖u.toL2Inv‖ * ‖fstar‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ M * M := mul_le_mul_of_nonneg_left hfM hM.le
      _ = M ^ 2 := (sq M).symm
  have h2lam : 1 < 2 / lam := (one_lt_div hlam_pos).mpr (by linarith)
  have hlt : M ^ 2 < (2 / lam) * M ^ 2 := lt_mul_of_one_lt_left (sq_pos_of_pos hM) h2lam
  linarith

end Section4Counterexamples

end Papers.arxiv_2603_09509
