module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Hofgard, Asaf Cohen, Mathieu
   Laurière, "Operator Learning for Families of Finite-State Mean-Field Games",
   arXiv:2602.13169 (v1), https://arxiv.org/abs/2602.13169v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13169.WellPosedness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Uniform Parametric Regularity and Intermediate Stability Estimates

This module establishes uniform Lipschitz regularity of optimal rate selectors and parametrized
terminal costs under `IsParametricRegular family`, together with the backward HJB comparison bound
(Lemma E.2) and forward KFP intermediate Grönwall bound (Lemma E.3) across varying initial
distributions `η₁, η₂` and terminal-cost parameters `κ₁, κ₂`.

## Main declarations

- `Papers.arxiv_2602_13169.exists_lipschitzOnWith_rateSelector_of_parametricRegular`:
  uniform gradient-box inclusion and uniform Lipschitz regularity of `family.rateSelector`.
- `Papers.arxiv_2602_13169.integral_fderiv_seg`,
  `Papers.arxiv_2602_13169.ParametricMFGFamily.exists_lipschitzOnWith_terminalCost`:
  segment integral identity and uniform simplex Lipschitz bound for `family.paramTerminalCost κ`.
- `Papers.arxiv_2602_13169.ParametricMFGFamily.u_stability_term_condition`:
  backward HJB stability bound (Lemma E.2).
- `Papers.arxiv_2602_13169.discreteGrad_mem_box_of_sol`,
  `Papers.arxiv_2602_13169.ParametricMFGFamily.mu_intermediate_bound`:
  forward KFP intermediate stability bound (Lemma E.3).

## Source correspondence

- Appendix E.1:
  - Lemma E.2:
    `ParametricMFGFamily.u_stability_term_condition`.
  - Lemma E.3:
    `ParametricMFGFamily.mu_intermediate_bound`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for global scope notes.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped NNReal Topology RealInnerProductSpace intervalIntegral

namespace Papers.arxiv_2602_13169

/-- Uniform gradient-box oscillation bound, local Lipschitz constant for `family.rateSelector`, and
Hamiltonian strong concavity extracted from `IsParametricRegular family`. -/
theorem exists_lipschitzOnWith_rateSelector_of_parametricRegular {d k : ℕ}
    {family : ParametricMFGFamily d k} (hreg : IsParametricRegular family)
    (hne : family.paramSet.Nonempty) :
    ∃ W W' C2H : ℝ, ∃ r₀ ∈ family.rateSet, ∃ L_γ : ℝ≥0,
      0 < C2H ∧ W < W' ∧
      (∀ κ ∈ family.paramSet, (family.toMFG κ).oscBoundAt r₀ ≤ W) ∧
      (∀ x : Fin d, LipschitzOnWith L_γ (family.rateSelector x)
        (closedGradBox d W x ∩ gradSubspace x)) ∧
      (∀ κ ∈ family.paramSet, ∀ x : Fin d,
        ContDiffOn ℝ 2 ((family.toMFG κ).hamiltonian x) (openGradBox d W' x) ∧
        ∀ p ∈ closedGradBox d W x, ∀ v ∈ gradSubspace x,
          fderiv ℝ (fderiv ℝ ((family.toMFG κ).hamiltonian x)) p v v ≤ -2 * C2H * ‖v‖ ^ 2) := by
  obtain ⟨κ₀, hκ₀⟩ := hne
  obtain ⟨_, _, _, hA_comp, _, hf_cont, hγ, _, _, _, _, _,
    ⟨W, W', C2H, _, hC2H, hWW', ⟨r₀, hr₀, hr₀W⟩, hH_reg⟩, _⟩ := hreg
  let M₀ := family.toMFG κ₀
  have hcompact_box : ∀ x : Fin d, IsCompact (closedGradBox d W x ∩ gradSubspace x) := fun x ↦ by
    have hclosed : IsClosed (closedGradBox d W x ∩ gradSubspace x) := by
      refine IsClosed.inter ?_ (gradSubspace x).isClosed_of_finiteDimensional
      rw [show closedGradBox d W x = ⋂ y ∈ (Finset.univ.erase x : Finset (Fin d)),
          (fun p : EuclideanSpace ℝ (Fin d) ↦ |p.ofLp y|) ⁻¹' Iic W by
        ext p; simp [Finset.mem_erase]]
      exact isClosed_biInter fun y _ ↦ isClosed_Iic.preimage (EuclideanSpace.proj y).continuous.abs
    refine isCompact_of_isClosed_isBounded hclosed (isBounded_iff_forall_norm_le.mpr
      ⟨Real.sqrt (d : ℝ) * max W 0, fun p hp ↦ norm_le_sqrt_mul_of_abs_ofLp_le
        (le_max_right W 0) fun y ↦ by
          by_cases hy : y = x
          · subst hy; rw [show p.ofLp y = 0 from hp.2, abs_zero]; exact le_max_right W 0
          · exact (hp.1 y hy).trans (le_max_left W 0)⟩)
  have hbound_x : ∀ x : Fin d, ∃ L_x : ℝ≥0,
      LipschitzOnWith L_x (family.rateSelector x) (closedGradBox d W x ∩ gradSubspace x) := by
    intro x; obtain ⟨hH_c2, _, _⟩ := hH_reg κ₀ hκ₀ x
    have hK_sub : closedGradBox d W x ∩ gradSubspace x ⊆ openGradBox d W' x :=
      inter_subset_left.trans (closedGradBox_subset_openGradBox hWW' x)
    have hfderiv_c1 : ContDiffOn ℝ 1 (fderiv ℝ (M₀.hamiltonian x)) (openGradBox d W' x) :=
      hH_c2.fderiv_of_isOpen (isOpen_openGradBox d W' x) (by norm_num)
    obtain ⟨C, hC⟩ := (hcompact_box x).exists_bound_of_continuousOn
      ((hfderiv_c1.continuousOn_fderiv_of_isOpen (isOpen_openGradBox d W' x)
        (by norm_num)).mono hK_sub)
    have hlip_df : LipschitzOnWith (max C 0).toNNReal (fderiv ℝ (M₀.hamiltonian x))
        (closedGradBox d W x ∩ gradSubspace x) :=
      ((convex_closedGradBox d W x).inter
          (gradSubspace x).convex).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (f' := fderiv ℝ (fderiv ℝ (M₀.hamiltonian x)))
        (fun p hp ↦ ((hfderiv_c1.differentiableOn one_ne_zero p (hK_sub hp)).differentiableAt
          ((isOpen_openGradBox d W' x).mem_nhds (hK_sub hp))).hasFDerivAt.hasFDerivWithinAt)
        fun p hp ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
          exact (hC p hp).trans (le_max_left C 0)
    refine ⟨(2 * ((d : ℝ) + 1) * max C 0).toNNReal,
      LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    let dγ : EuclideanSpace ℝ (Fin d) := family.rateSelector x p - family.rateSelector x q
    have hdγ_sum : ∑ y : Fin d, dγ.ofLp y = 0 := by
      simp only [dγ, PiLp.sub_apply, Finset.sum_sub_distrib,
        sum_ofLp_eq_zero_of_mem_admissibleRateVec (hγ x p).1,
        sum_ofLp_eq_zero_of_mem_admissibleRateVec (hγ x q).1, sub_self]
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun y : Fin d ↦ dγ.ofLp y - dγ.ofLp x)
    have hv_mem : v ∈ gradSubspace x := by simp [v]
    have hv_inner : ⟪dγ, v⟫ = ‖dγ‖ ^ 2 := by
      rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq]
      calc ∑ y : Fin d, ⟪dγ.ofLp y, v.ofLp y⟫
        _ = ∑ y : Fin d, (dγ.ofLp y) ^ 2 - dγ.ofLp x * ∑ y : Fin d, dγ.ofLp y := by
            simp_rw [RCLike.inner_apply, conj_trivial, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun y _ ↦ by ring
        _ = ∑ y : Fin d, (dγ.ofLp y) ^ 2 := by rw [hdγ_sum, mul_zero, sub_zero]
    have hv_norm : ‖v‖ ≤ 2 * ((d : ℝ) + 1) * ‖dγ‖ := by
      have h1 := norm_le_sqrt_mul_of_abs_ofLp_le (v := v) (B := 2 * ‖dγ‖) (by positivity) fun y ↦ by
        have hy : |dγ.ofLp y| ≤ ‖dγ‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le dγ y
        have hx : |dγ.ofLp x| ≤ ‖dγ‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le dγ x
        exact (abs_sub _ _).trans (by linarith)
      have hsq : Real.sqrt (d : ℝ) ≤ (d : ℝ) + 1 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      exact h1.trans (by nlinarith [norm_nonneg dγ])
    have hdiff_at : ∀ z ∈ closedGradBox d W x ∩ gradSubspace x,
        DifferentiableAt ℝ (M₀.hamiltonian x) z := fun z hz ↦
      (hH_c2.differentiableOn (by norm_num) z (hK_sub hz)).differentiableAt
        ((isOpen_openGradBox d W' x).mem_nhds (hK_sub hz))
    have hinner_diff : ⟪dγ, v⟫ =
        (fderiv ℝ (M₀.hamiltonian x) p - fderiv ℝ (M₀.hamiltonian x) q) v := by
      simp only [dγ, sub_apply, inner_sub_left]
      rw [M₀.fderiv_hamiltonian_apply_eq_inner hA_comp hf_cont hp.2 hv_mem (hγ x p) (hdiff_at p hp),
        M₀.fderiv_hamiltonian_apply_eq_inner hA_comp hf_cont hq.2 hv_mem (hγ x q) (hdiff_at q hq)]
      rfl
    have hbound_sq : ‖dγ‖ ^ 2 ≤ max C 0 * ‖p - q‖ * (2 * ((d : ℝ) + 1) * ‖dγ‖) := by
      calc ‖dγ‖ ^ 2 = (fderiv ℝ (M₀.hamiltonian x) p - fderiv ℝ (M₀.hamiltonian x) q) v := by
            rw [← hinner_diff, hv_inner]
        _ ≤ ‖fderiv ℝ (M₀.hamiltonian x) p - fderiv ℝ (M₀.hamiltonian x) q‖ * ‖v‖ :=
            (le_abs_self _).trans
              (by rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _)
        _ ≤ (max C 0 * ‖p - q‖) * (2 * ((d : ℝ) + 1) * ‖dγ‖) := mul_le_mul
            (by simpa only [dist_eq_norm, Real.coe_toNNReal _ (le_max_right C 0)] using
              hlip_df.dist_le_mul p hp q hq) hv_norm (norm_nonneg _)
            (mul_nonneg (le_max_right C 0) (norm_nonneg _))
    by_cases hdγ0 : ‖dγ‖ = 0
    · rw [hdγ0]; positivity
    · have hpos : 0 < ‖dγ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdγ0)
      nlinarith
  choose L_x hL_x using hbound_x
  exact ⟨W, W', C2H, r₀, hr₀, Finset.univ.sup L_x, hC2H, hWW', hr₀W,
    fun x ↦ (hL_x x).weaken (Finset.le_sup (Finset.mem_univ x)),
    fun κ hκ x ↦ ⟨(hH_reg κ hκ x).1, (hH_reg κ hκ x).2.2⟩⟩

/-- Fundamental theorem of calculus along the line segment `η₀ + t • (η₁ - η₀)` inside
`probSimplexSet d`. -/
theorem integral_fderiv_seg {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_diff : ∀ η ∈ probSimplexSet d, DifferentiableAt ℝ g η)
    {L : ℝ≥0} (hL : LipschitzOnWith L (fderiv ℝ g) (probSimplexSet d))
    {η₀ η₁ : EuclideanSpace ℝ (Fin d)} (h₀ : η₀ ∈ probSimplexSet d) (h₁ : η₁ ∈ probSimplexSet d) :
    g η₁ - g η₀ = ∫ t in (0 : ℝ)..1, fderiv ℝ g (η₀ + t • (η₁ - η₀)) (η₁ - η₀) := by
  let v := η₁ - η₀
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, η₀ + t • v ∈ probSimplexSet d := fun t ht ↦ by
    rw [show η₀ + t • v = (1 - t) • η₀ + t • η₁ by dsimp only [v]; module]
    exact convex_probSimplexSet d h₀ h₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ g (η₀ + s • v)) (fderiv ℝ g (η₀ + t • v) v) t := fun t ht ↦
    (hg_diff (η₀ + t • v) (hseg t ht)).hasFDerivAt.comp_hasDerivAt t
      (by simpa [Pi.add_def] using (hasDerivAt_const t η₀).add ((hasDerivAt_id' t).smul_const v))
  have hint : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ g (η₀ + t • v) v) volume 0 1 :=
    ((hL.continuousOn.comp (by fun_prop) fun t ht ↦ hseg t ht).clm_apply
      continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  simpa only [zero_smul, add_zero, one_smul, v, add_sub_cancel] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hderiv t (by simpa using ht))
      hint).symm

/-- For a regular parametrized family (`IsParametricRegular family`), the terminal cost
`family.paramTerminalCost κ x` is Lipschitz on `probSimplexSet d` with a constant `C_g`
independent of `κ ∈ family.paramSet` and `x : Fin d`. -/
theorem ParametricMFGFamily.exists_lipschitzOnWith_terminalCost {d k : ℕ} [NeZero d]
    {family : ParametricMFGFamily d k} (hreg : IsParametricRegular family) :
    ∃ C_g : ℝ≥0, 0 < (C_g : ℝ) ∧ ∀ κ ∈ family.paramSet, ∀ x : Fin d,
      LipschitzOnWith C_g (family.paramTerminalCost κ x) (probSimplexSet d) := by
  by_cases hne : family.paramSet.Nonempty
  swap
  · exact ⟨1, zero_lt_one, fun κ hκ ↦ absurd ⟨κ, hκ⟩ hne⟩
  obtain ⟨κ₀, hκ₀⟩ := hne
  obtain ⟨hK_comp, _, _, _, _, _, _, _, _, _, ⟨L_g, hg⟩, _, _, ⟨C_κ, hCκ_pos, hκ_lip⟩⟩ :=
    hreg
  obtain ⟨R_κ, hRκ⟩ := hK_comp.isBounded.subset_closedBall κ₀
  choose M_x hMx using fun x : Fin d ↦
    (isCompact_probSimplexSet d).exists_bound_of_continuousOn
      fun η hη ↦ ((hg κ₀ hκ₀ x).1 η hη).continuousAt.continuousWithinAt
  let M_g : ℝ := max (Finset.univ.sup' Finset.univ_nonempty M_x) 0 + C_κ * max R_κ 0
  have hbound_g : ∀ κ ∈ family.paramSet, ∀ x : Fin d, ∀ η ∈ probSimplexSet d,
      |family.paramTerminalCost κ x η| ≤ M_g := fun κ hκ x η hη ↦ by
    have h1 := (hκ_lip κ hκ κ₀ hκ₀ x η hη).trans (mul_le_mul_of_nonneg_left
      ((show ‖κ - κ₀‖ ≤ R_κ from by simpa [dist_eq_norm] using hRκ hκ).trans
        (le_max_left R_κ 0)) hCκ_pos.le)
    have h2 : |family.paramTerminalCost κ₀ x η| ≤
        max (Finset.univ.sup' Finset.univ_nonempty M_x) 0 :=
      ((hMx x η hη).trans (Finset.le_sup' M_x (Finset.mem_univ x))).trans (le_max_left _ _)
    have htri : |family.paramTerminalCost κ x η| ≤
        |family.paramTerminalCost κ x η - family.paramTerminalCost κ₀ x η| +
          |family.paramTerminalCost κ₀ x η| := by
      simpa using
        abs_sub_le (family.paramTerminalCost κ x η) (family.paramTerminalCost κ₀ x η) 0
    linarith
  let η_mid : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ) / (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hη_mid : η_mid ∈ probSimplexSet d := (mem_probSimplexSet_iff).2 ⟨fun _ ↦ by positivity, by
    simp [η_mid, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_inv_cancel₀ hd_pos.ne']⟩
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun z ↦ (basisSimplex z : EuclideanSpace ℝ (Fin d))
  let B_basis : ℝ := (d : ℝ) * (2 * M_g + (L_g : ℝ) * (2 / (d : ℝ)) ^ 2)
  have hbasis_bound : ∀ κ ∈ family.paramSet, ∀ x y z : Fin d,
      |fderiv ℝ (family.paramTerminalCost κ x) η_mid (e z - e y)| ≤ B_basis := by
    intro κ hκ x y z
    let v : EuclideanSpace ℝ (Fin d) := ((1 : ℝ) / (d : ℝ)) • (e z - e y)
    have hv_simp : η_mid + v ∈ probSimplexSet d := (mem_probSimplexSet_iff).2 ⟨fun w ↦ by
      rw [show (η_mid + v).ofLp w = (1 : ℝ) / (d : ℝ) + ((1 : ℝ) / (d : ℝ)) *
          ((if w = z then (1 : ℝ) else 0) - (if w = y then (1 : ℝ) else 0)) by
        simp [η_mid, v, e, basisSimplex_ofLp]]
      have : -1 ≤ (if w = z then (1 : ℝ) else 0) - (if w = y then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      nlinarith [show (0 : ℝ) < 1 / (d : ℝ) by positivity], by
      simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [(mem_probSimplexSet_iff.mp hη_mid).2, (mem_probSimplexSet_iff.mp (basisSimplex z).2).2,
        (mem_probSimplexSet_iff.mp (basisSimplex y).2).2]; ring⟩
    have hv_norm : ‖v‖ ≤ 2 / (d : ℝ) := by
      have hz1 := norm_le_one_of_mem_probSimplexSet (basisSimplex z).2
      have hy1 := norm_le_one_of_mem_probSimplexSet (basisSimplex y).2
      dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right ((norm_sub_le (e z) (e y)).trans (by linarith)) hd_pos.le
    have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, η_mid + t • v ∈ probSimplexSet d := fun t ht ↦ by
      rw [show η_mid + t • v = (1 - t) • η_mid + t • (η_mid + v) by module]
      exact convex_probSimplexSet d hη_mid hv_simp (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hdiff_eq : fderiv ℝ (family.paramTerminalCost κ x) η_mid v -
        (family.paramTerminalCost κ x (η_mid + v) - family.paramTerminalCost κ x η_mid) =
        ∫ t in (0 : ℝ)..1, (fderiv ℝ (family.paramTerminalCost κ x) η_mid v -
          fderiv ℝ (family.paramTerminalCost κ x) (η_mid + t • v) v) := by
      rw [integral_fderiv_seg (hg κ hκ x).1 (hg κ hκ x).2 hη_mid hv_simp,
        intervalIntegral.integral_sub intervalIntegrable_const]
      · simp
      · exact (((hg κ hκ x).2.continuousOn.comp (by fun_prop)
          (fun t ht ↦ hseg_mem t ht)).clm_apply continuousOn_const).intervalIntegrable_of_Icc
          zero_le_one
    have hdiff_bd : |fderiv ℝ (family.paramTerminalCost κ x) η_mid v -
        (family.paramTerminalCost κ x (η_mid + v) - family.paramTerminalCost κ x η_mid)| ≤
        (L_g : ℝ) * (2 / (d : ℝ)) ^ 2 := by
      rw [hdiff_eq, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (L_g : ℝ) * (2 / (d : ℝ)) ^ 2) fun t ht ↦ ?_).trans_eq (by simp)
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, ← sub_apply]
      have hLg_lip : ‖fderiv ℝ (family.paramTerminalCost κ x) η_mid -
            fderiv ℝ (family.paramTerminalCost κ x) (η_mid + t • v)‖ ≤
          (L_g : ℝ) * (|t| * ‖v‖) := by
        have h := (hg κ hκ x).2.dist_le_mul η_mid hη_mid (η_mid + t • v) (hseg_mem t ht')
        simpa [dist_eq_norm, show η_mid - (η_mid + t • v) = (-t) • v by module, norm_smul,
          Real.norm_eq_abs, abs_neg] using h
      have h1 : ‖(fderiv ℝ (family.paramTerminalCost κ x) η_mid -
            fderiv ℝ (family.paramTerminalCost κ x) (η_mid + t • v)) v‖ ≤
          (L_g : ℝ) * (|t| * ‖v‖) * ‖v‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hLg_lip (norm_nonneg _))
      have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht'.1]; exact ht'.2
      exact h1.trans (by calc _ ≤ (L_g : ℝ) * (1 * (2 / (d : ℝ))) * (2 / (d : ℝ)) := by gcongr
        _ = _ := by ring)
    have hv_bd : |fderiv ℝ (family.paramTerminalCost κ x) η_mid v| ≤
        2 * M_g + (L_g : ℝ) * (2 / (d : ℝ)) ^ 2 := by
      have hvals : |family.paramTerminalCost κ x (η_mid + v) - family.paramTerminalCost κ x η_mid| ≤
          2 * M_g := (abs_sub _ _).trans
        (by linarith [hbound_g κ hκ x (η_mid + v) hv_simp, hbound_g κ hκ x η_mid hη_mid])
      linarith [(abs_sub_abs_le_abs_sub _ _).trans hdiff_bd]
    rw [show fderiv ℝ (family.paramTerminalCost κ x) η_mid v =
        (1 / (d : ℝ)) * fderiv ℝ (family.paramTerminalCost κ x) η_mid (e z - e y) by
      simp [v, map_smul, smul_eq_mul], abs_mul, abs_of_nonneg (by positivity), one_div,
      inv_mul_eq_div, div_le_iff₀ hd_pos] at hv_bd
    exact hv_bd.trans_eq (by dsimp only [B_basis]; ring)
  let C_g_raw : ℝ := (d : ℝ) * B_basis + 2 * (L_g : ℝ) + 1
  refine ⟨C_g_raw.toNNReal, by rw [Real.coe_toNNReal _ (by positivity)]; positivity,
    fun κ hκ x ↦ LipschitzOnWith.of_dist_le_mul fun η₁ hη₁ η₂ hη₂ ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity),
    integral_fderiv_seg (hg κ hκ x).1 (hg κ hκ x).2 hη₂ hη₁, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C_g_raw * ‖η₁ - η₂‖)
    fun t ht ↦ ?_).trans_eq (by simp)
  have ht' : t ∈ Icc (0 : ℝ) 1 := by rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
  let η_t := η₂ + t • (η₁ - η₂)
  have hηt : η_t ∈ probSimplexSet d := by
    rw [show η_t = (1 - t) • η₂ + t • η₁ by dsimp only [η_t]; module]
    exact convex_probSimplexSet d hη₂ hη₁ (sub_nonneg.mpr ht'.2) ht'.1 (by ring)
  have hη_sum : ∑ z : Fin d, (η₁.ofLp z - η₂.ofLp z) = 0 := by
    rw [Finset.sum_sub_distrib, (mem_probSimplexSet_iff.mp hη₁).2,
      (mem_probSimplexSet_iff.mp hη₂).2, sub_self]
  have hdecomp : η₁ - η₂ = ∑ z : Fin d, (η₁.ofLp z - η₂.ofLp z) • (e z - e 0) := by
    ext w
    rw [PiLp.sub_apply, show (∑ z : Fin d, (η₁.ofLp z - η₂.ofLp z) • (e z - e 0)).ofLp w =
        ∑ z : Fin d, ((η₁.ofLp z - η₂.ofLp z) * (e z).ofLp w -
          (η₁.ofLp z - η₂.ofLp z) * (e 0).ofLp w) by simp [Finset.sum_apply, mul_sub],
      Finset.sum_sub_distrib, ← Finset.sum_mul, hη_sum, zero_mul, sub_zero]
    exact (by simp : η₁.ofLp w - η₂.ofLp w =
        ∑ z : Fin d, (η₁.ofLp z - η₂.ofLp z) * (if w = z then (1 : ℝ) else 0)).trans
      (Finset.sum_congr rfl fun z _ ↦ by simp [e, basisSimplex_ofLp])
  have hmid_bd : |fderiv ℝ (family.paramTerminalCost κ x) η_mid (η₁ - η₂)| ≤
      (d : ℝ) * B_basis * ‖η₁ - η₂‖ := by
    conv_lhs => rw [hdecomp, map_sum]
    calc |∑ z : Fin d, fderiv ℝ (family.paramTerminalCost κ x) η_mid
          ((η₁.ofLp z - η₂.ofLp z) • (e z - e 0))|
      _ ≤ ∑ z : Fin d, |η₁.ofLp z - η₂.ofLp z| *
            |fderiv ℝ (family.paramTerminalCost κ x) η_mid (e z - e 0)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun z _ ↦ by
            rw [map_smul, smul_eq_mul, abs_mul]
      _ ≤ ∑ _z : Fin d, ‖η₁ - η₂‖ * B_basis := Finset.sum_le_sum fun z _ ↦ mul_le_mul
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (η₁ - η₂) z)
            (hbasis_bound κ hκ x 0 z) (abs_nonneg _) (norm_nonneg _)
      _ = (d : ℝ) * B_basis * ‖η₁ - η₂‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hdiff_t : ‖fderiv ℝ (family.paramTerminalCost κ x) η_t -
      fderiv ℝ (family.paramTerminalCost κ x) η_mid‖ ≤ 2 * (L_g : ℝ) := by
    have hL1 : ‖fderiv ℝ (family.paramTerminalCost κ x) η_t -
        fderiv ℝ (family.paramTerminalCost κ x) η_mid‖ ≤ (L_g : ℝ) * ‖η_t - η_mid‖ := by
      simpa [dist_eq_norm] using (hg κ hκ x).2.dist_le_mul η_t hηt η_mid hη_mid
    have h1 := norm_le_one_of_mem_probSimplexSet hηt
    have h2 := norm_le_one_of_mem_probSimplexSet hη_mid
    have hsub_le : ‖η_t - η_mid‖ ≤ 2 := (norm_sub_le η_t η_mid).trans (by linarith)
    exact hL1.trans ((mul_le_mul_of_nonneg_left hsub_le L_g.2).trans_eq (mul_comm _ _))
  rw [Real.norm_eq_abs]
  calc |fderiv ℝ (family.paramTerminalCost κ x) η_t (η₁ - η₂)|
    _ ≤ |fderiv ℝ (family.paramTerminalCost κ x) η_t (η₁ - η₂) -
          fderiv ℝ (family.paramTerminalCost κ x) η_mid (η₁ - η₂)| +
          |fderiv ℝ (family.paramTerminalCost κ x) η_mid (η₁ - η₂)| := by
        simpa using abs_sub_le (fderiv ℝ (family.paramTerminalCost κ x) η_t (η₁ - η₂))
          (fderiv ℝ (family.paramTerminalCost κ x) η_mid (η₁ - η₂)) 0
    _ ≤ ‖fderiv ℝ (family.paramTerminalCost κ x) η_t -
          fderiv ℝ (family.paramTerminalCost κ x) η_mid‖ * ‖η₁ - η₂‖ +
          (d : ℝ) * B_basis * ‖η₁ - η₂‖ := add_le_add
        (by rw [← sub_apply, ← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _) hmid_bd
    _ ≤ C_g_raw * ‖η₁ - η₂‖ := by dsimp only [C_g_raw]; nlinarith [norm_nonneg (η₁ - η₂)]

/-- **Backward HJB stability estimate**: for any two
solutions `(u₁, μ₁)` and `(u₂, μ₂)` corresponding to parameters `κ₁, κ₂ ∈ family.paramSet` and
initial data `(t₀, η₁)`, `(t₀, η₂)`, the value difference `u₁ t - u₂ t` is bounded uniformly by a
constant times `‖κ₁ - κ₂‖ + sup_{s ∈ [t₀, T]} ‖μ₁ s - μ₂ s‖`. -/
theorem ParametricMFGFamily.u_stability_term_condition {d k : ℕ} {family : ParametricMFGFamily d k}
    [NeZero d] (hreg : IsParametricRegular family) :
    ∃ C > 0,
      ∀ t₀ ∈ Icc 0 family.horizon, ∀ η₁ η₂ : ProbSimplex d,
      ∀ κ₁ ∈ family.paramSet, ∀ κ₂ ∈ family.paramSet,
      ∀ u₁ μ₁ u₂ μ₂ : ℝ → EuclideanSpace ℝ (Fin d),
      IsMFGSystemSolutionOn (family.toMFG κ₁) t₀ η₁ u₁ μ₁ →
      IsMFGSystemSolutionOn (family.toMFG κ₂) t₀ η₂ u₂ μ₂ →
      ∀ t ∈ Icc t₀ family.horizon,
        ‖u₁ t - u₂ t‖ ≤
          C * (‖κ₁ - κ₂‖ + sSup ((fun s ↦ ‖μ₁ s - μ₂ s‖) '' Icc t₀ family.horizon)) ∧
        ∀ x : Fin d,
          |(u₁ t - u₂ t).ofLp x| ≤
            C * (‖κ₁ - κ₂‖ + sSup ((fun s ↦ ‖μ₁ s - μ₂ s‖) '' Icc t₀ family.horizon)) := by
  by_cases hne : family.paramSet.Nonempty
  swap
  · exact ⟨1, zero_lt_one, fun _ _ _ _ κ₁ hκ₁ ↦ absurd ⟨κ₁, hκ₁⟩ hne⟩
  obtain ⟨κ₀, _⟩ := hne
  have hreg_copy := hreg
  obtain ⟨_, _, hA_ne, hA_comp, _, hf_cont, _, hF_diff, hF_lip, _, _, _, _,
    ⟨C_κ, hCκ_pos, hκ_lip⟩⟩ := hreg_copy
  obtain ⟨C_g, _, hCg⟩ := family.exists_lipschitzOnWith_terminalCost hreg
  obtain ⟨C_F, hCF⟩ := exists_lipschitzOnWith_of_fderiv_compact_convex hF_diff hF_lip
  obtain ⟨L_hjb, hLhjb_pos, hL_hjb⟩ := hjbFieldOfMeasure_lipschitzWith (family.toMFG κ₀)
    hA_ne hA_comp hf_cont
  let expT := Real.exp ((L_hjb : ℝ) * family.horizon)
  let A_κ := Real.sqrt (d : ℝ) * C_κ
  let A_μ := Real.sqrt (d : ℝ) * (C_g : ℝ) + Real.sqrt (d : ℝ) * (C_F : ℝ) / (L_hjb : ℝ)
  let C := max A_κ A_μ * expT + 1
  refine ⟨C, by positivity, fun t₀ ht₀ η₁ η₂ κ₁ hκ₁ κ₂ hκ₂ u₁ μ₁ u₂ μ₂ hsol₁ hsol₂ t ht ↦ ?_⟩
  obtain ⟨_, hu₁_cont, hμ₁_cont, hμ₁_simp, _, hu₁_T, hu₁_deriv, _⟩ := hsol₁
  obtain ⟨_, hu₂_cont, hμ₂_cont, hμ₂_simp, _, hu₂_T, hu₂_deriv, _⟩ := hsol₂
  let M_μ := sSup ((fun s ↦ ‖μ₁ s - μ₂ s‖) '' Icc t₀ family.horizon)
  have hbdd : BddAbove ((fun s ↦ ‖μ₁ s - μ₂ s‖) '' Icc t₀ family.horizon) :=
    (isCompact_Icc.image_of_continuousOn (hμ₁_cont.sub hμ₂_cont).norm).bddAbove
  have hMμ_nn : 0 ≤ M_μ := (norm_nonneg (μ₁ t - μ₂ t)).trans (le_csSup hbdd ⟨t, ht, rfl⟩)
  have hμ_bd : ∀ s ∈ Icc t₀ family.horizon, ‖μ₁ s - μ₂ s‖ ≤ M_μ :=
    fun s hs ↦ le_csSup hbdd ⟨s, hs, rfl⟩
  have huT_bd : ‖u₁ family.horizon - u₂ family.horizon‖ ≤
      A_κ * ‖κ₁ - κ₂‖ + Real.sqrt (d : ℝ) * (C_g : ℝ) * M_μ := by
    rw [show A_κ * ‖κ₁ - κ₂‖ + Real.sqrt (d : ℝ) * (C_g : ℝ) * M_μ =
      Real.sqrt (d : ℝ) * (C_κ * ‖κ₁ - κ₂‖ + (C_g : ℝ) * M_μ) by dsimp only [A_κ]; ring]
    refine norm_le_sqrt_mul_of_abs_ofLp_le (by positivity) fun x ↦ ?_
    have hT_mem : family.horizon ∈ Icc t₀ family.horizon := ⟨ht₀.2, le_rfl⟩
    change |(u₁ (family.toMFG κ₁).horizon).ofLp x - (u₂ (family.toMFG κ₂).horizon).ofLp x| ≤ _
    rw [hu₁_T x, hu₂_T x]
    have h1 := hκ_lip κ₁ hκ₁ κ₂ hκ₂ x (μ₁ family.horizon) (hμ₁_simp family.horizon hT_mem)
    have h2 : |(family.toMFG κ₂).terminalCost x (μ₁ family.horizon) -
        (family.toMFG κ₂).terminalCost x (μ₂ family.horizon)| ≤ (C_g : ℝ) * M_μ := by
      rw [← Real.dist_eq]
      exact ((hCg κ₂ hκ₂ x).dist_le_mul _ (hμ₁_simp _ hT_mem) _ (hμ₂_simp _ hT_mem)).trans
        (by simpa [dist_eq_norm] using mul_le_mul_of_nonneg_left (hμ_bd _ hT_mem) C_g.2)
    exact (abs_sub_le _ ((family.toMFG κ₂).terminalCost x (μ₁ family.horizon)) _).trans
      (add_le_add h1 h2)
  have hgr := hjb_backward_gronwall_bound (M₁ := family.toMFG κ₁) (M₂ := family.toMFG κ₂)
    rfl rfl rfl hLhjb_pos (fun μ s ↦ show LipschitzWith L_hjb
      (hjbFieldOfMeasure (family.toMFG κ₀) μ s) from hL_hjb μ s)
    hCF ht₀.1 hu₁_cont hμ₁_simp hu₁_deriv hu₂_cont hμ₂_simp hu₂_deriv (by positivity) hMμ_nn
    huT_bd hμ_bd t ht
  change ‖u₁ t - u₂ t‖ ≤ (A_κ * ‖κ₁ - κ₂‖ + Real.sqrt (d : ℝ) * (C_g : ℝ) * M_μ +
      Real.sqrt (d : ℝ) * (C_F : ℝ) * M_μ / (L_hjb : ℝ)) * expT at hgr
  have hnorm : ‖u₁ t - u₂ t‖ ≤ C * (‖κ₁ - κ₂‖ + M_μ) := by
    have h1 : ‖u₁ t - u₂ t‖ ≤ (A_κ * ‖κ₁ - κ₂‖ + A_μ * M_μ) * expT :=
      hgr.trans_eq (by dsimp only [A_μ]; ring)
    have h2 : (A_κ * ‖κ₁ - κ₂‖ + A_μ * M_μ) * expT ≤ (max A_κ A_μ * expT) * (‖κ₁ - κ₂‖ + M_μ) :=
      (mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hMμ_nn)) (Real.exp_pos _).le).trans_eq
        (by ring)
    exact h1.trans (h2.trans (by dsimp only [C]; nlinarith [norm_nonneg (κ₁ - κ₂), hMμ_nn]))
  exact ⟨hnorm, fun x ↦ (show |(u₁ t - u₂ t).ofLp x| ≤ ‖u₁ t - u₂ t‖ from by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u₁ t - u₂ t) x).trans hnorm⟩

/-- Along any MFG system solution `(u, μ)` in a regular parametrized family, the discrete
gradient `discreteGrad (u s) y` lies in the uniform domain `closedGradBox d W y ∩ gradSubspace y`.
-/
theorem discreteGrad_mem_box_of_sol {d k : ℕ} {family : ParametricMFGFamily d k}
    (hreg : IsParametricRegular family) {W r₀ : ℝ} (hr₀ : r₀ ∈ family.rateSet)
    (hr₀W : ∀ κ ∈ family.paramSet, (family.toMFG κ).oscBoundAt r₀ ≤ W)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {κ : EuclideanSpace ℝ (Fin k)} (hκ : κ ∈ family.paramSet)
    {η : ProbSimplex d} {u μ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsMFGSystemSolutionOn (family.toMFG κ) t₀ η u μ) {s : ℝ}
    (hs : s ∈ Icc t₀ family.horizon) (y : Fin d) :
    discreteGrad (u s) y ∈ closedGradBox d W y ∩ gradSubspace y :=
  let hr := hreg.isRegularMFG hκ
  ⟨fun z _ ↦ ((family.toMFG κ).abs_discreteGrad_le_oscBoundAt hr₀ hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1
    (fun x η₁ hη₁ ↦ (hr.2.2.2.2.2.2.1 x η₁ hη₁).continuousAt.continuousWithinAt)
    (fun x η₁ hη₁ ↦ (hr.2.2.2.2.2.2.2.1 x η₁ hη₁).continuousAt.continuousWithinAt)
    ht₀ hsol hs y z).trans (hr₀W κ hκ), discreteGrad_mem_gradSubspace _ y⟩

/-- **Forward KFP intermediate stability bound**: for any
two solutions `(u₁, μ₁)` and `(u₂, μ₂)` on `[t₀, family.horizon]`, `‖μ₁ t - μ₂ t‖` is bounded
uniformly by a constant times `‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖` plus the integrated
`μ₁`-weighted discrete-gradient discrepancy. -/
theorem ParametricMFGFamily.mu_intermediate_bound {d k : ℕ} {family : ParametricMFGFamily d k}
    [NeZero d] (hreg : IsParametricRegular family) :
    ∃ C > 0,
      ∀ t₀ ∈ Icc 0 family.horizon, ∀ η₁ η₂ : ProbSimplex d,
      ∀ κ₁ ∈ family.paramSet, ∀ κ₂ ∈ family.paramSet,
      ∀ u₁ μ₁ u₂ μ₂ : ℝ → EuclideanSpace ℝ (Fin d),
      IsMFGSystemSolutionOn (family.toMFG κ₁) t₀ η₁ u₁ μ₁ →
      IsMFGSystemSolutionOn (family.toMFG κ₂) t₀ η₂ u₂ μ₂ →
      ∀ t ∈ Icc t₀ family.horizon,
        ‖μ₁ t - μ₂ t‖ ≤
          C * (‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ +
            ∫ s in t₀..family.horizon,
              Real.sqrt (∑ y : Fin d, (μ₁ s).ofLp y *
                ‖discreteGrad (u₁ s) y - discreteGrad (u₂ s) y‖ ^ 2)) ∧
        ∀ x : Fin d,
          |(μ₁ t - μ₂ t).ofLp x| ≤
            C * (‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ +
              ∫ s in t₀..family.horizon,
                Real.sqrt (∑ y : Fin d, (μ₁ s).ofLp y *
                  ‖discreteGrad (u₁ s) y - discreteGrad (u₂ s) y‖ ^ 2)) := by
  by_cases hne : family.paramSet.Nonempty
  swap
  · exact ⟨1, zero_lt_one, fun _ _ _ _ κ₁ hκ₁ ↦ absurd ⟨κ₁, hκ₁⟩ hne⟩
  have hreg_c := hreg
  obtain ⟨_, _, hA_ne, hA_comp, _, hf_cont, hγ, _, _, _, _, _, _, _⟩ := hreg_c
  obtain ⟨W, _, _, r₀, hr₀, L_γ, _, _, hr₀W, hγ_lip, _⟩ :=
    exists_lipschitzOnWith_rateSelector_of_parametricRegular hreg hne
  obtain ⟨R_A, hRA_nn, hRA⟩ := exists_norm_bound_admissibleRateVec (d := d) family.rateSet hA_ne
    hA_comp
  have hγ_cont : ∀ y : Fin d, Continuous (family.rateSelector y) :=
    fun y ↦ continuous_of_isOptimalRateSelector hA_comp (hf_cont y) (hγ y)
  let K_m : ℝ := (d : ℝ) * R_A
  let C : ℝ := max 1 (L_γ : ℝ) * Real.exp (K_m * family.horizon) + 1
  refine ⟨C, by positivity, fun t₀ ht₀ η₁ η₂ κ₁ hκ₁ κ₂ hκ₂ u₁ μ₁ u₂ μ₂ hsol₁ hsol₂ t ht ↦ ?_⟩
  have hsol₁_c := hsol₁; have hsol₂_c := hsol₂
  obtain ⟨_, hu₁_cont, hμ₁_cont, hμ₁_simp, hμ₁_0, _, _, hμ₁_deriv⟩ := hsol₁_c
  obtain ⟨_, hu₂_cont, hμ₂_cont, _, hμ₂_0, _, _, hμ₂_deriv⟩ := hsol₂_c
  let α₁ : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun s y x ↦ (family.rateSelector y (discreteGrad (u₁ s) y)).ofLp x
  let α₂ : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun s y x ↦ (family.rateSelector y (discreteGrad (u₂ s) y)).ofLp x
  let gSq := fun s ↦ ∑ y : Fin d, (μ₁ s).ofLp y *
    ‖discreteGrad (u₁ s) y - discreteGrad (u₂ s) y‖ ^ 2
  let gSqrt := fun s ↦ Real.sqrt (gSq s)
  have hgSqrt_cont : ContinuousOn gSqrt (Icc t₀ family.horizon) :=
    (continuousOn_finsetSum _ fun y _ ↦
      ((EuclideanSpace.proj y).continuous.comp_continuousOn hμ₁_cont).mul
        ((((continuous_discreteGrad y).comp_continuousOn hu₁_cont).sub
          ((continuous_discreteGrad y).comp_continuousOn hu₂_cont)).norm.pow 2)).sqrt
  let φ := fun s ↦ ‖μ₁ s - μ₂ s‖ ^ 2
  let dφ := fun s ↦ 2 * ⟪μ₁ s - μ₂ s, kfpField α₁ s (μ₁ s) - kfpField α₂ s (μ₂ s)⟫
  have hφ_cont : ContinuousOn φ (Icc t₀ family.horizon) := (hμ₁_cont.sub hμ₂_cont).norm.pow 2
  have hdφ_cont : ContinuousOn dφ (Icc t₀ family.horizon) := by
    have hk : ∀ u μ, ContinuousOn u (Icc t₀ family.horizon) →
        ContinuousOn μ (Icc t₀ family.horizon) →
        ContinuousOn (fun s ↦ kfpField (fun r y x ↦ (family.rateSelector y
          (discreteGrad (u r) y)).ofLp x) s (μ s)) (Icc t₀ family.horizon) :=
      fun u μ hu hμ ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn
        (continuousOn_pi.2 fun x ↦ continuousOn_finsetSum _ fun y _ ↦
          ((EuclideanSpace.proj y).continuous.comp_continuousOn hμ).mul
            ((EuclideanSpace.proj x).continuous.comp_continuousOn ((hγ_cont y).comp_continuousOn
              ((continuous_discreteGrad y).comp_continuousOn hu))))
    exact continuousOn_const.mul ((hμ₁_cont.sub hμ₂_cont).inner
      ((hk u₁ μ₁ hu₁_cont hμ₁_cont).sub (hk u₂ μ₂ hu₂_cont hμ₂_cont)))
  have hφ_deriv : ∀ s ∈ Ioo t₀ family.horizon, HasDerivAt φ (dφ s) s := fun s hs ↦ by
    have hs_m := Ioo_subset_Icc_self hs
    rw [show φ = fun r ↦ ∑ x : Fin d, ((μ₁ r).ofLp x - (μ₂ r).ofLp x) ^ 2 by
      ext r; dsimp only [φ]; rw [EuclideanSpace.real_norm_sq_eq]; simp [PiLp.sub_apply]]
    have hd_x : ∀ x : Fin d, HasDerivAt (fun r ↦ ((μ₁ r).ofLp x - (μ₂ r).ofLp x) ^ 2)
        (2 * ((μ₁ s).ofLp x - (μ₂ s).ofLp x) *
          ((kfpField α₁ s (μ₁ s)).ofLp x - (kfpField α₂ s (μ₂ s)).ofLp x)) s := fun x ↦ by
      convert (((hμ₁_deriv s hs_m x).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).sub
        ((hμ₂_deriv s hs_m x).hasDerivAt (Icc_mem_nhds hs.1 hs.2))).pow 2 using 1
      rw [kfpField_ofLp, kfpField_ofLp]
      simp [Pi.sub_apply, α₁, α₂]
    convert HasDerivAt.fun_sum fun x _ ↦ hd_x x using 1
    simp only [dφ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum,
      PiLp.sub_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hkfp_diff_le : ∀ s ∈ Icc t₀ family.horizon,
      ‖kfpField α₁ s (μ₁ s) - kfpField α₂ s (μ₂ s)‖ ≤
        K_m * ‖μ₁ s - μ₂ s‖ + (L_γ : ℝ) * gSqrt s := fun s hs ↦ by
    have hμ₁_sim := hμ₁_simp s hs
    have hlip := norm_kfpField_sub_le (s := s) hRA_nn (fun y x ↦
      (show |α₂ s y x| ≤ ‖family.rateSelector y (discreteGrad (u₂ s) y)‖ from by
        simpa [α₂, Real.norm_eq_abs] using
          PiLp.norm_apply_le (family.rateSelector y (discreteGrad (u₂ s) y)) x).trans
        (hRA y _ (hγ y _).1)) (μ₁ s) (μ₂ s)
    have hpert_sq : ‖kfpField α₁ s (μ₁ s) - kfpField α₂ s (μ₁ s)‖ ^ 2 ≤
        ((L_γ : ℝ) * gSqrt s) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun y _ ↦
        mul_nonneg (hμ₁_sim.1 y) (sq_nonneg _)), EuclideanSpace.real_norm_sq_eq]
      calc ∑ x : Fin d, ((kfpField α₁ s (μ₁ s) - kfpField α₂ s (μ₁ s)).ofLp x) ^ 2
        _ ≤ ∑ x : Fin d, ∑ y : Fin d, (μ₁ s).ofLp y * (α₁ s y x - α₂ s y x) ^ 2 := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [PiLp.sub_apply, kfpField_ofLp, kfpField_ofLp, ← Finset.sum_sub_distrib]
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
              (fun y ↦ Real.sqrt ((μ₁ s).ofLp y))
              (fun y ↦ Real.sqrt ((μ₁ s).ofLp y) * (α₁ s y x - α₂ s y x))
            have h1' : ∑ y : Fin d, Real.sqrt ((μ₁ s).ofLp y) *
                (Real.sqrt ((μ₁ s).ofLp y) * (α₁ s y x - α₂ s y x)) =
                ∑ y : Fin d, ((μ₁ s).ofLp y * α₁ s y x - (μ₁ s).ofLp y * α₂ s y x) :=
              Finset.sum_congr rfl fun y _ ↦ by
                rw [← mul_assoc, Real.mul_self_sqrt (hμ₁_sim.1 y), mul_sub]
            have h2' : ∑ y : Fin d, (Real.sqrt ((μ₁ s).ofLp y)) ^ 2 = 1 := by
              simp_rw [Real.sq_sqrt (hμ₁_sim.1 _)]; exact hμ₁_sim.2
            have h3' : ∑ y : Fin d, (Real.sqrt ((μ₁ s).ofLp y) * (α₁ s y x - α₂ s y x)) ^ 2 =
                ∑ y : Fin d, (μ₁ s).ofLp y * (α₁ s y x - α₂ s y x) ^ 2 :=
              Finset.sum_congr rfl fun y _ ↦ by rw [mul_pow, Real.sq_sqrt (hμ₁_sim.1 y)]
            simpa only [h1', h2', h3', one_mul] using hcs
        _ = ∑ y : Fin d, (μ₁ s).ofLp y * ‖family.rateSelector y (discreteGrad (u₁ s) y) -
              family.rateSelector y (discreteGrad (u₂ s) y)‖ ^ 2 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]; rfl
        _ ≤ ∑ y : Fin d, (μ₁ s).ofLp y *
              ((L_γ : ℝ) ^ 2 * ‖discreteGrad (u₁ s) y - discreteGrad (u₂ s) y‖ ^ 2) :=
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) ((hγ_lip y).norm_sub_le
                (discreteGrad_mem_box_of_sol hreg hr₀ hr₀W ht₀.1 hκ₁ hsol₁ hs y)
                (discreteGrad_mem_box_of_sol hreg hr₀ hr₀W ht₀.1 hκ₂ hsol₂ hs y)) 2) (hμ₁_sim.1 y)
        _ = (L_γ : ℝ) ^ 2 * gSq s := by
            dsimp only [gSq]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hpert : ‖kfpField α₁ s (μ₁ s) - kfpField α₂ s (μ₁ s)‖ ≤ (L_γ : ℝ) * gSqrt s := by
      have hsq := Real.sqrt_le_sqrt hpert_sq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsq
    rw [show kfpField α₁ s (μ₁ s) - kfpField α₂ s (μ₂ s) =
      (kfpField α₂ s (μ₁ s) - kfpField α₂ s (μ₂ s)) +
        (kfpField α₁ s (μ₁ s) - kfpField α₂ s (μ₁ s)) by abel]
    exact (norm_add_le _ _).trans (add_le_add hlip hpert)
  let I_sqrt := ∫ s in t₀..family.horizon, gSqrt s
  have hgSqrt_int : IntervalIntegrable gSqrt volume t₀ family.horizon :=
    hgSqrt_cont.intervalIntegrable_of_Icc ht₀.2
  have hI_nn : 0 ≤ I_sqrt := intervalIntegral.integral_nonneg ht₀.2 fun _ _ ↦ Real.sqrt_nonneg _
  have hnorm_raw : ‖μ₁ t - μ₂ t‖ ≤
      (‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ + (L_γ : ℝ) * I_sqrt) *
        Real.exp (K_m * family.horizon) := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := δ / Real.exp (K_m * family.horizon)
    have hε : 0 < ε := by positivity
    let ψ := fun s ↦ Real.sqrt (φ s + ε ^ 2)
    let dψ := fun s ↦ dφ s / (2 * ψ s)
    have hψ_pos : ∀ s, 0 < ψ s := fun _ ↦ Real.sqrt_pos.mpr (by dsimp only [φ]; positivity)
    have hψ_cont : ContinuousOn ψ (Icc t₀ family.horizon) := (hφ_cont.add continuousOn_const).sqrt
    have hdψ_cont : ContinuousOn dψ (Icc t₀ family.horizon) :=
      hdφ_cont.div (continuousOn_const.mul hψ_cont) fun _ _ ↦ ne_of_gt (by positivity)
    have hψ_deriv : ∀ s ∈ Ioo t₀ family.horizon, HasDerivAt ψ (dψ s) s := fun s hs ↦ by
      convert ((hφ_deriv s hs).add (hasDerivAt_const s (ε ^ 2))).sqrt
        (by simp only [Pi.add_apply, φ]; positivity) using 1
      dsimp only [dψ, ψ]; simp only [Pi.add_apply, add_zero]
    have hdψ_le : ∀ s ∈ Icc t₀ family.horizon, dψ s ≤ K_m * ψ s + (L_γ : ℝ) * gSqrt s :=
      fun s hs ↦ by
        have hnorm_le_ψ : ‖μ₁ s - μ₂ s‖ ≤ ψ s := by
          rw [← Real.sqrt_sq (norm_nonneg (μ₁ s - μ₂ s))]
          exact Real.sqrt_le_sqrt (by dsimp only [φ]; linarith [sq_nonneg ε])
        have hdφ_bd : dφ s ≤ 2 * ψ s * (K_m * ψ s + (L_γ : ℝ) * gSqrt s) :=
          (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) zero_le_two).trans
            ((mul_le_mul_of_nonneg_left (mul_le_mul hnorm_le_ψ (hkfp_diff_le s hs)
              (norm_nonneg _) (hψ_pos s).le) zero_le_two).trans (by
                nlinarith [hψ_pos s, Real.sqrt_nonneg (gSq s), L_γ.2,
                  mul_le_mul_of_nonneg_left hnorm_le_ψ
                    (by dsimp only [K_m]; positivity : 0 ≤ K_m)]))
        exact (div_le_iff₀ (mul_pos two_pos (hψ_pos s))).mpr (by linarith)
    have hgr_hyp : ∀ r ∈ Icc t₀ family.horizon,
        ψ r ≤ (ψ t₀ + (L_γ : ℝ) * I_sqrt) + K_m * ∫ s in t₀..r, ψ s := fun r hr ↦ by
      have hsub : Icc t₀ r ⊆ Icc t₀ family.horizon := Icc_subset_Icc_right hr.2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 (hψ_cont.mono hsub)
        (fun s hs ↦ hψ_deriv s ⟨hs.1, hs.2.trans_le hr.2⟩)
        ((hdψ_cont.mono hsub).intervalIntegrable_of_Icc hr.1)
      have h_i1 := ((hψ_cont.mono hsub).const_mul K_m).intervalIntegrable_of_Icc (μ := volume) hr.1
      have h_i2 :=
        ((hgSqrt_cont.mono hsub).const_mul (L_γ : ℝ)).intervalIntegrable_of_Icc (μ := volume) hr.1
      have hmono := intervalIntegral.integral_mono_on hr.1
        ((hdψ_cont.mono hsub).intervalIntegrable_of_Icc hr.1) (h_i1.add h_i2)
        fun s hs ↦ hdψ_le s ⟨hs.1, hs.2.trans hr.2⟩
      rw [intervalIntegral.integral_add h_i1 h_i2] at hmono
      simp_rw [intervalIntegral.integral_const_mul] at hmono
      have hIm : (L_γ : ℝ) * ∫ s in t₀..r, gSqrt s ≤ (L_γ : ℝ) * I_sqrt :=
        mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
          (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hgSqrt_int) L_γ.2
      linarith [hftc, hmono, hIm]
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hψ_cont
      (by dsimp only [K_m]; positivity) hgr_hyp t ht
    have h_t_le : ‖μ₁ t - μ₂ t‖ ≤ ψ t := by
      rw [← Real.sqrt_sq (norm_nonneg (μ₁ t - μ₂ t))]
      exact Real.sqrt_le_sqrt (by dsimp only [φ]; linarith [sq_nonneg ε])
    have h0_le : ψ t₀ ≤ ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ + ε := by
      dsimp only [ψ, φ]; rw [hμ₁_0, hμ₂_0]
      exact Real.sqrt_le_iff.mpr ⟨by positivity,
        by nlinarith [norm_nonneg ((η₁ : EuclideanSpace ℝ (Fin d)) - η₂), hε]⟩
    have hexp_le : Real.exp (K_m * (t - t₀)) ≤ Real.exp (K_m * family.horizon) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2, ht₀.1])
        (by dsimp only [K_m]; positivity))
    calc ‖μ₁ t - μ₂ t‖ ≤ (ψ t₀ + (L_γ : ℝ) * I_sqrt) * Real.exp (K_m * family.horizon) :=
          h_t_le.trans (hgr.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity)))
      _ ≤ (‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ + ε + (L_γ : ℝ) * I_sqrt) *
            Real.exp (K_m * family.horizon) :=
          mul_le_mul_of_nonneg_right (add_le_add h0_le le_rfl) (Real.exp_pos _).le
      _ = (‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ + (L_γ : ℝ) * I_sqrt) *
            Real.exp (K_m * family.horizon) + δ := by
          dsimp only [ε]; rw [show ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ +
              δ / Real.exp (K_m * family.horizon) + (L_γ : ℝ) * I_sqrt =
            (‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ + (L_γ : ℝ) * I_sqrt) +
              δ / Real.exp (K_m * family.horizon) by ring, add_mul,
            div_mul_cancel₀ _ (Real.exp_pos _).ne']
  have hnorm : ‖μ₁ t - μ₂ t‖ ≤ C * (‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ + I_sqrt) := by
    have hmax : ‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ + (L_γ : ℝ) * I_sqrt ≤
        max 1 (L_γ : ℝ) * (‖(η₁ : EuclideanSpace ℝ (Fin d)) - η₂‖ + I_sqrt) := by
      nlinarith [le_max_left 1 (L_γ : ℝ), le_max_right 1 (L_γ : ℝ),
        norm_nonneg ((η₁ : EuclideanSpace ℝ (Fin d)) - η₂), hI_nn]
    exact hnorm_raw.trans ((mul_le_mul_of_nonneg_right hmax (Real.exp_pos _).le).trans
      (by dsimp only [C]; nlinarith [norm_nonneg ((η₁ : EuclideanSpace ℝ (Fin d)) - η₂), hI_nn]))
  exact ⟨hnorm, fun x ↦ (show |(μ₁ t - μ₂ t).ofLp x| ≤ ‖μ₁ t - μ₂ t‖ from by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (μ₁ t - μ₂ t) x).trans hnorm⟩

end Papers.arxiv_2602_13169
