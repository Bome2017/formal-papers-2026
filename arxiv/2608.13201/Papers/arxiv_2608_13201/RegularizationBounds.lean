module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Dong, Jiaming Li, Yongqiang Gong, Ruixi
   Li, Yin Liu, "Sinkhorn Linearization and the Spectral Proxy: Unifying the Statistical and
   Algorithmic Theory of Feature-Parameterized Inverse Optimal Transport via a Single Spectral
   Sandwich", arXiv:2608.13201 (v1), https://arxiv.org/abs/2608.13201. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13201.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Ultrafilter

/-!
# Regularization Scale Identifiability, Entropy-Selected Limits, and Entry Lower Bounds

Joint scale and quotient identifiability of the regularization parameter `ε`, zero-regularization
convergence of Sinkhorn plans to the entropy-selected optimal transport coupling, exponential
entrywise lower bounds, and `2 × 2` sharpness refuting polynomial lower bounds for
`arXiv:2608.13201v1` under standard Lean axioms.

## Main declarations
- `prop_eps_ident_scale_invariance`, `prop_eps_ident_iff`, `prop_eps_ident_of_gaugeKernel_bot`,
  `prop_eps_nonunique_of_gaugeKernel_ne_bot`, `prop_eps_nonunique_eps_of_gaugeKernel_ne_bot`,
  `prop_eps_ident_quotient`, `prop_eps_ident_quotient_unit_norm`.
- `strictConvexOn_negEntropy`, `unregOTFace`, `unregOTVal`, `entropySelectedPlan`,
  `rem_pimin_suboptimality_sandwich`, `tendsto_sinkhornPlan_zero_right`.
- `rem_pimin_entry_exp_lower_bound`, `rem_pimin_planMin_exp_lower_bound`,
  `rem_pimin_paramCost_exp_lower_bound`, `rem_pimin_paramCost_uniform_exp_lower_bound`.
- `unifTwo`, `symmTwoCost`, `symmTwoPlan`, `sinkhornPlan_symmTwoCost`,
  `planMin_sinkhornPlan_symmTwoCost`, `rem_pimin_no_uniform_poly_lower_bound`,
  `tendsto_planMin_symmTwoCost_div_eps`, `distinctTwoCost`,
  `rem_pimin_no_uniform_poly_lower_bound_distinctTwoCost`.

## Source correspondence
- Proposition 2.1 (`prop:eps_ident`, `sections/preliminaries.tex` lines 67–96).
- Remark 2.2 (`rem:pimin_bound`, `sections/preliminaries.tex` lines 98–209).
- Boundary degeneration (`sections/sinkhorn_linearization.tex` lines 317–328).
-/

public section
namespace Papers.arxiv_2608_13201
open Matrix Filter
open scoped InnerProductSpace Topology
local notation:max "Mat" K:max => Matrix (Fin K) (Fin K) ℝ
variable {F K : ℕ} {C : Mat K} {a b : Fin K → ℝ} {ε ε' c : ℝ} {π : Mat K}
  {Φ : Fin F → Mat K} {θ θ' : ParamSpace F}

private theorem IsPositiveMarginal.pos (ha : IsPositiveMarginal a) : ∀ i, 0 < a i :=
  (isPositiveMarginal_iff.mp ha).1
private theorem IsPositiveMarginal.sum_eq_one (ha : IsPositiveMarginal a) : ∑ i, a i = 1 :=
  (isPositiveMarginal_iff.mp ha).2
private theorem IsPositiveMarginalPair.left (h : IsPositiveMarginalPair a b) :
    IsPositiveMarginal a := (isPositiveMarginalPair_iff.mp h).1
private theorem IsPositiveMarginalPair.right (h : IsPositiveMarginalPair a b) :
    IsPositiveMarginal b := (isPositiveMarginalPair_iff.mp h).2

/-! ### Joint Scale Coupling and Regularization Identifiability -/
/-- Scalar homogeneity of the feature-parameterized cost matrix. -/
theorem paramCost_smul (Φ : Fin F → Mat K) (c : ℝ) (θ : ParamSpace F) :
    paramCost Φ (c • θ) = c • paramCost Φ θ := by
  rw [← paramCostCLM_apply, map_smul, paramCostCLM_apply]
/-- Subtraction linearity of the feature-parameterized cost matrix. -/
theorem paramCost_sub (Φ : Fin F → Mat K) (θ θ' : ParamSpace F) :
    paramCost Φ (θ - θ') = paramCost Φ θ - paramCost Φ θ' := by
  rw [← paramCostCLM_apply, map_sub, paramCostCLM_apply, paramCostCLM_apply]
/-- Joint positive rescaling `(θ, ε) ↦ (c • θ, c * ε)` preserves the Sinkhorn plan. -/
theorem sinkhornPlan_paramCost_scale_invariance (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : ParamSpace F) (hε : 0 < ε) (hc : 0 < c) :
    sinkhornPlan (paramCost Φ (c • θ)) a b (c * ε) = sinkhornPlan (paramCost Φ θ) a b ε := by
  by_cases hab : IsPositiveMarginalPair a b
  · rw [paramCost_smul]; exact sinkhornPlan_smul (paramCost Φ θ) hab hε hc
  · have hf₁ : ¬(IsPositiveMarginalPair a b ∧ 0 < c * ε) := fun h ↦ hab h.1
    have hf₂ : ¬(IsPositiveMarginalPair a b ∧ 0 < ε) := fun h ↦ hab h.1
    rw [sinkhornPlan_def, sinkhornPlan_def, dite_eq_right_of_eq_false (eq_false hf₁),
      dite_eq_right_of_eq_false (eq_false hf₂)]
/-- Joint positive rescaling `(θ, ε) ↦ (c • θ, c * ε)` preserves `paramCondOp`. -/
theorem prop_eps_ident_scale_invariance (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : ParamSpace F) (hε : 0 < ε) (hc : 0 < c) :
    paramCondOp Φ a b (c • θ) (c * ε) = paramCondOp Φ a b θ ε := by
  rw [paramCondOp_def, paramCondOp_def, sinkhornPlan_paramCost_scale_invariance Φ a b θ hε hc]
/-- Equivalence relation for equality of `paramCondOp` across `(θ, ε)` and `(θ', ε')`. -/
theorem prop_eps_ident_iff (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (hε' : 0 < ε') :
    paramCondOp Φ a b θ ε = paramCondOp Φ a b θ' ε' ↔
      ε⁻¹ • θ - ε'⁻¹ • θ' ∈ gaugeKernel Φ := by
  rw [paramCondOp_def, paramCondOp_def, (condOp_inj_on_pos hab.left.pos).eq_iff,
    sinkhornPlan_eq_sinkhornPlan_iff_inv_smul_sub hab hε hε', ← paramCost_smul,
    ← paramCost_smul, ← paramCost_sub, mem_gaugeKernel_iff]
/-- Under trivial gauge kernel `𝒩_Φ = ⊥` and unit norm, `(θ, ε)` is uniquely identifiable. -/
theorem prop_eps_ident_of_gaugeKernel_bot (hab : IsPositiveMarginalPair a b)
    (hker : gaugeKernel Φ = ⊥) (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1) (hε : 0 < ε) (hε' : 0 < ε') :
    paramCondOp Φ a b θ ε = paramCondOp Φ a b θ' ε' ↔ θ = θ' ∧ ε = ε' := by
  refine ⟨fun hQ ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  have hmem := (prop_eps_ident_iff hab hε hε').mp hQ
  rw [hker, Submodule.mem_bot, sub_eq_zero] at hmem
  have hnorm : ‖ε⁻¹ • θ‖ = ‖ε'⁻¹ • θ'‖ := congr_arg norm hmem
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le),
    Real.norm_of_nonneg (inv_nonneg.mpr hε'.le), hθ, hθ', mul_one, mul_one] at hnorm
  have hεeq : ε = ε' := inv_inj.mp hnorm
  subst hεeq; exact ⟨(smul_right_inj (inv_ne_zero hε.ne')).mp hmem, rfl⟩
/-- Off-gauge full-rank formulation of joint `(θ, ε)` identifiability under unit norm. -/
theorem prop_eps_ident_of_isFullRankOffGauge (hab : IsPositiveMarginalPair a b)
    (hfull : IsFullRankOffGauge Φ) (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1) (hε : 0 < ε) (hε' : 0 < ε') :
    paramCondOp Φ a b θ ε = paramCondOp Φ a b θ' ε' ↔ θ = θ' ∧ ε = ε' :=
  prop_eps_ident_of_gaugeKernel_bot hab (isFullRankOffGauge_iff.mp hfull) hθ hθ' hε hε'
private theorem exists_unit_mem_of_ne_bot {S : Submodule ℝ (ParamSpace F)} (hS : S ≠ ⊥) :
    ∃ u ∈ S, ‖u‖ = 1 := by
  obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  exact ⟨‖v‖⁻¹ • v, S.smul_mem ‖v‖⁻¹ hvS, by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]⟩
private theorem ne_neg_of_norm_eq_one {u : ParamSpace F} (hu : ‖u‖ = 1) : u ≠ -u := fun h ↦ by
  have h2 : ‖(2 : ℝ) • u‖ = 0 := by rw [two_smul, ← sub_neg_eq_add, sub_eq_zero.mpr h, norm_zero]
  rw [norm_smul, Real.norm_of_nonneg zero_le_two, hu, mul_one] at h2; norm_num at h2
/-- When `𝒩_Φ ≠ ⊥`, unit normalization on `ℝ^F` fails to identify `θ` even at fixed `ε > 0`. -/
theorem prop_eps_nonunique_of_gaugeKernel_ne_bot (hab : IsPositiveMarginalPair a b)
    (hker : gaugeKernel Φ ≠ ⊥) (hε : 0 < ε) :
    ∃ θ θ' : ParamSpace F, θ ≠ θ' ∧ ‖θ‖ = 1 ∧ ‖θ'‖ = 1 ∧
      ε⁻¹ • θ - ε⁻¹ • θ' ∈ gaugeKernel Φ ∧ paramCondOp Φ a b θ ε = paramCondOp Φ a b θ' ε := by
  obtain ⟨u, hu, hunorm⟩ := exists_unit_mem_of_ne_bot hker
  have hdiff := (gaugeKernel Φ).sub_mem ((gaugeKernel Φ).smul_mem ε⁻¹ hu)
    ((gaugeKernel Φ).smul_mem ε⁻¹ ((gaugeKernel Φ).neg_mem hu))
  exact ⟨u, -u, ne_neg_of_norm_eq_one hunorm, hunorm, by rw [norm_neg, hunorm], hdiff,
    (prop_eps_ident_iff hab hε hε).mpr hdiff⟩
/-- When `𝒩_Φ = ⊤`, `paramCondOp` is independent of `ε > 0` for every parameter vector `θ`. -/
theorem prop_eps_const_of_gaugeKernel_top (hab : IsPositiveMarginalPair a b)
    (htop : gaugeKernel Φ = ⊤) (θ : ParamSpace F) (hε : 0 < ε) (hε' : 0 < ε') :
    paramCondOp Φ a b θ ε = paramCondOp Φ a b θ ε' :=
  (prop_eps_ident_iff hab hε hε').mpr (htop ▸ Submodule.mem_top)
/-- When `𝒩_Φ ≠ ⊥`, unit normalization on `ℝ^F` fails to identify `ε`: there exist unit vectors
`θ ≠ θ'` and positive `ε ≠ ε'` producing the same conditional transition operator. -/
theorem prop_eps_nonunique_eps_of_gaugeKernel_ne_bot (hab : IsPositiveMarginalPair a b)
    (hker : gaugeKernel Φ ≠ ⊥) :
    ∃ (θ θ' : ParamSpace F) (ε ε' : ℝ), θ ≠ θ' ∧ ε ≠ ε' ∧ 0 < ε ∧ 0 < ε' ∧
      ‖θ‖ = 1 ∧ ‖θ'‖ = 1 ∧ ε⁻¹ • θ - ε'⁻¹ • θ' ∈ gaugeKernel Φ ∧
      paramCondOp Φ a b θ ε = paramCondOp Φ a b θ' ε' := by
  obtain ⟨u, hu, hunorm⟩ := exists_unit_mem_of_ne_bot hker
  by_cases htop : gaugeKernel Φ = ⊤
  · have hdiff : (1 : ℝ)⁻¹ • u - (2 : ℝ)⁻¹ • (-u) ∈ gaugeKernel Φ := htop ▸ Submodule.mem_top
    exact ⟨u, -u, 1, 2, ne_neg_of_norm_eq_one hunorm, by norm_num, zero_lt_one, zero_lt_two,
      hunorm, by rw [norm_neg, hunorm], hdiff,
      (prop_eps_ident_iff hab zero_lt_one zero_lt_two).mpr hdiff⟩
  · have horth_ne : (gaugeKernel Φ)ᗮ ≠ ⊥ := fun hbot ↦ htop <| by
      rw [← Submodule.orthogonal_orthogonal (gaugeKernel Φ), hbot]
      exact Submodule.bot_orthogonal_eq_top
    obtain ⟨w, hw, hwnorm⟩ := exists_unit_mem_of_ne_bot horth_ne
    have hwu : ⟪w, u⟫_ℝ = 0 :=
      real_inner_comm u w ▸ (Submodule.mem_orthogonal (gaugeKernel Φ) w).mp hw u hu
    let θ₁ : ParamSpace F := (3 / 5 : ℝ) • w + (4 / 5 : ℝ) • u
    let θ₂ : ParamSpace F := (4 / 5 : ℝ) • w + (3 / 5 : ℝ) • u
    have hnorm (a₁ b₁ : ℝ) (hab1 : a₁ ^ 2 + b₁ ^ 2 = 1) : ‖a₁ • w + b₁ • u‖ = 1 := by
      have hsq : ‖a₁ • w + b₁ • u‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
          hwu, hwnorm, hunorm, Real.norm_eq_abs, Real.norm_eq_abs]
        nlinarith [sq_abs a₁, sq_abs b₁]
      nlinarith [norm_nonneg (a₁ • w + b₁ • u)]
    have hne : θ₁ ≠ θ₂ := fun heq ↦ by
      have hinner : ⟪w, θ₁⟫_ℝ = ⟪w, θ₂⟫_ℝ := congr_arg (⟪w, ·⟫_ℝ) heq
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hwnorm, hwu]
        at hinner; norm_num at hinner
    have hsub_eq : (3 / 5 : ℝ)⁻¹ • θ₁ - (4 / 5 : ℝ)⁻¹ • θ₂ = (7 / 12 : ℝ) • u := by
      ext i
      simp only [θ₁, θ₂, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hdiff := hsub_eq ▸ (gaugeKernel Φ).smul_mem (7 / 12) hu
    have hε₁ : (0 : ℝ) < 3 / 5 := by norm_num
    have hε₂ : (0 : ℝ) < 4 / 5 := by norm_num
    exact ⟨θ₁, θ₂, 3 / 5, 4 / 5, hne, by norm_num, hε₁, hε₂, hnorm _ _ (by norm_num),
      hnorm _ _ (by norm_num), hdiff, (prop_eps_ident_iff hab hε₁ hε₂).mpr hdiff⟩
/-- Quotient characterization of equality of `paramCondOp` modulo `gaugeKernel Φ`. -/
theorem prop_eps_ident_quotient (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (hε' : 0 < ε') :
    paramCondOp Φ a b θ ε = paramCondOp Φ a b θ' ε' ↔
      (gaugeKernel Φ).mkQ (ε⁻¹ • θ) = (gaugeKernel Φ).mkQ (ε'⁻¹ • θ') := by
  rw [prop_eps_ident_iff hab hε hε', ← Submodule.Quotient.eq]; rfl
/-- Under unit off-gauge norm `‖P_{𝒩_Φ^⊥} θ‖ = 1`, both `[θ]` and `ε > 0` are identifiable. -/
theorem prop_eps_ident_quotient_unit_norm (hab : IsPositiveMarginalPair a b)
    (hθ : ‖(gaugeKernel Φ)ᗮ.starProjection θ‖ = 1)
    (hθ' : ‖(gaugeKernel Φ)ᗮ.starProjection θ'‖ = 1) (hε : 0 < ε) (hε' : 0 < ε') :
    paramCondOp Φ a b θ ε = paramCondOp Φ a b θ' ε' ↔
      (gaugeKernel Φ).mkQ θ = (gaugeKernel Φ).mkQ θ' ∧ ε = ε' := by
  refine ⟨fun hQ ↦ ?_, fun ⟨hmk, hεeq⟩ ↦ ?_⟩
  · have hmem := (prop_eps_ident_iff hab hε hε').mp hQ
    have hmem_orth : ε⁻¹ • θ - ε'⁻¹ • θ' ∈ (gaugeKernel Φ)ᗮᗮ := by
      rwa [Submodule.orthogonal_orthogonal]
    have hproj0 := (Submodule.starProjection_apply_eq_zero_iff (gaugeKernel Φ)ᗮ).mpr hmem_orth
    rw [map_sub, map_smul, map_smul, sub_eq_zero] at hproj0
    have hnorm := congr_arg norm hproj0
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hε'.le), hθ, hθ', mul_one, mul_one] at hnorm
    have hεeq : ε = ε' := inv_inj.mp hnorm
    subst hεeq; rw [← smul_sub] at hmem
    have hsub : θ - θ' ∈ gaugeKernel Φ := by
      simpa [smul_smul, mul_inv_cancel₀ hε.ne'] using (gaugeKernel Φ).smul_mem ε hmem
    exact ⟨(Submodule.Quotient.eq (gaugeKernel Φ)).mpr hsub, rfl⟩
  · subst hεeq; have hsub := (Submodule.Quotient.eq (gaugeKernel Φ)).mp hmk
    exact (prop_eps_ident_iff hab hε hε).mpr
      (smul_sub ε⁻¹ θ θ' ▸ (gaugeKernel Φ).smul_mem ε⁻¹ hsub)

/-! ### Negative Entropy Bounds, Strict Convexity, and the Entropy-Selected Limit -/
/-- Negative Shannon entropy is nonpositive on the transport polytope. -/
theorem negEntropy_le_zero (ha : IsPositiveMarginal a) (hπ : π ∈ Matrix.transportPolytope a b) :
    negEntropy π ≤ 0 := by
  rw [negEntropy_def]; refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
  have h0 := (Matrix.mem_transportPolytope.mp hπ).1 i j
  have h1 := (entry_le_left hπ i j).trans (ha.le_one i)
  rcases h0.eq_or_lt with heq | _
  exacts [by simp [← heq], mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos h0 h1)]
/-- Negative Shannon entropy is bounded below by `-log (K^2)` on the transport polytope. -/
theorem neg_log_sq_le_negEntropy (ha : IsPositiveMarginal a)
    (hπ : π ∈ Matrix.transportPolytope a b) : -Real.log ((K : ℝ) ^ 2) ≤ negEntropy π := by
  have hKpos : 0 < (K : ℝ) := Nat.cast_pos.mpr ha.pos_K
  let U : Mat K := fun _ _ ↦ ((K : ℝ) ^ 2)⁻¹
  have hπsum := (Matrix.mem_transportPolytope.mp hπ).2.sum_sum_eq.trans ha.sum_eq_one
  have hUsum : ∑ i : Fin K, ∑ j : Fin K, U i j = 1 := by
    have _ : (K : ℝ) ≠ 0 := hKpos.ne'
    simp only [U, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hrel := relEntropy_nonneg (Matrix.mem_transportPolytope.mp hπ).1
    (fun _ _ ↦ inv_pos.mpr (sq_pos_of_pos hKpos)) (hπsum.trans hUsum.symm)
  have hrel_eq : relEntropy π U = negEntropy π + Real.log ((K : ℝ) ^ 2) := by
    rw [relEntropy_def, negEntropy_def]
    simp only [U, Real.log_inv, mul_neg, sub_neg_eq_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      hπsum, one_mul]
  linarith
/-- Two-sided negative entropy bounds `-log (K^2) ≤ h(π) ≤ 0` on the transport polytope. -/
theorem rem_pimin_negEntropy_bounds (ha : IsPositiveMarginal a)
    (hπ : π ∈ Matrix.transportPolytope a b) :
    -Real.log ((K : ℝ) ^ 2) ≤ negEntropy π ∧ negEntropy π ≤ 0 :=
  ⟨neg_log_sq_le_negEntropy ha hπ, negEntropy_le_zero ha hπ⟩
/-- Strict convexity of negative Shannon entropy on entrywise nonnegative matrices. -/
theorem strictConvexOn_negEntropy :
    StrictConvexOn ℝ {π : Mat K | ∀ i j, 0 ≤ π i j} negEntropy := by
  refine ⟨fun x hx y hy u v hu hv _ i j ↦
    add_nonneg (mul_nonneg hu (hx i j)) (mul_nonneg hv (hy i j)),
    fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  have hex : ∃ p : Fin K × Fin K, x p.1 p.2 ≠ y p.1 p.2 := by
    by_contra! hall; exact hxy (ext fun i j ↦ hall (i, j))
  obtain ⟨p₀, hp₀⟩ := hex
  have hle := fun p : Fin K × Fin K ↦
    Real.strictConvexOn_mul_log.convexOn.2 (hx p.1 p.2) (hy p.1 p.2) hu.le hv.le huv
  have hlt := Real.strictConvexOn_mul_log.2 (hx p₀.1 p₀.2) (hy p₀.1 p₀.2) hp₀ hu hv huv
  simpa only [negEntropy_def, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, Fintype.sum_prod_type] using
    Finset.sum_lt_sum (fun p _ ↦ hle p) ⟨p₀, Finset.mem_univ p₀, hlt⟩
/-- Continuity of the Frobenius inner product in its right argument. -/
theorem continuous_frobInner (C : Mat K) : Continuous (frobInner C) := by
  have h : frobInner C = fun q : Mat K ↦ ∑ i, ∑ j, C i j * q i j :=
    funext fun q ↦ frobInner_eq_sum (A := C) (B := q)
  rw [h]; fun_prop
private theorem frobInner_affine_right (C x y : Mat K) (u v : ℝ) :
    frobInner C (u • x + v • y) = u * frobInner C x + v * frobInner C y := by
  rw [frobInner_def, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, ← frobInner_def, ← frobInner_def]
/-- Optimal face `𝒰 = argmin_{π ∈ ℳ(a, b)} ⟨C, π⟩_F` of unregularized optimal transport. -/
def unregOTFace (C : Mat K) (a b : Fin K → ℝ) : Set (Mat K) :=
  {π ∈ Matrix.transportPolytope a b | IsMinOn (frobInner C) (Matrix.transportPolytope a b) π}
theorem unregOTFace_def (C : Mat K) (a b : Fin K → ℝ) : unregOTFace C a b =
    {π ∈ Matrix.transportPolytope a b | IsMinOn (frobInner C) (Matrix.transportPolytope a b) π} :=
  by rfl
@[simp, grind =] theorem mem_unregOTFace_iff : π ∈ unregOTFace C a b ↔
    π ∈ Matrix.transportPolytope a b ∧ IsMinOn (frobInner C) (Matrix.transportPolytope a b) π :=
  by rfl
/-- Optimal value `C^⋆ = min_{π ∈ ℳ(a, b)} ⟨C, π⟩_F` of unregularized OT, guarded to `0`. -/
noncomputable def unregOTVal (C : Mat K) (a b : Fin K → ℝ) : ℝ :=
  @dite _ (Matrix.transportPolytope a b).Nonempty (Classical.propDecidable _)
    (fun h ↦ frobInner C ((isCompact_transportPolytope a b).exists_isMinOn h
      (continuous_frobInner C).continuousOn).choose) (fun _ ↦ 0)
theorem unregOTVal_def (C : Mat K) (a b : Fin K → ℝ) : unregOTVal C a b =
    @dite _ (Matrix.transportPolytope a b).Nonempty (Classical.propDecidable _)
      (fun h ↦ frobInner C ((isCompact_transportPolytope a b).exists_isMinOn h
        (continuous_frobInner C).continuousOn).choose) (fun _ ↦ 0) := by rfl
/-- Every coupling in `Matrix.transportPolytope a b` has objective at least `unregOTVal C a b`. -/
theorem unregOTVal_le_frobInner (hπ : π ∈ Matrix.transportPolytope a b) :
    unregOTVal C a b ≤ frobInner C π := by
  have hne : (Matrix.transportPolytope a b).Nonempty := ⟨π, hπ⟩
  rw [unregOTVal_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact ((isCompact_transportPolytope a b).exists_isMinOn hne
    (continuous_frobInner C).continuousOn).choose_spec.2 hπ
/-- Every optimal coupling on `unregOTFace C a b` attains `unregOTVal C a b`. -/
theorem frobInner_eq_unregOTVal_of_mem_unregOTFace (hπ : π ∈ unregOTFace C a b) :
    frobInner C π = unregOTVal C a b := by
  obtain ⟨hπmem, hπmin⟩ := mem_unregOTFace_iff.mp hπ
  have hne : (Matrix.transportPolytope a b).Nonempty := ⟨π, hπmem⟩
  rw [unregOTVal_def, dite_eq_left_of_eq_true (eq_true hne)]
  have hspec := ((isCompact_transportPolytope a b).exists_isMinOn hne
    (continuous_frobInner C).continuousOn).choose_spec
  exact le_antisymm (hπmin hspec.1) (hspec.2 hπmem)
/-- Value characterization of membership in the unregularized OT optimal face. -/
theorem mem_unregOTFace_iff_frobInner_eq (hπ : π ∈ Matrix.transportPolytope a b) :
    π ∈ unregOTFace C a b ↔ frobInner C π = unregOTVal C a b := by
  refine ⟨frobInner_eq_unregOTVal_of_mem_unregOTFace, fun heq ↦
    mem_unregOTFace_iff.mpr ⟨hπ, fun q hq ↦ ?_⟩⟩
  change frobInner C π ≤ frobInner C q; rw [heq]; exact unregOTVal_le_frobInner hq
/-- Nonemptiness of the unregularized OT optimal face for strictly positive marginals. -/
theorem nonempty_unregOTFace (C : Mat K) (hab : IsPositiveMarginalPair a b) :
    (unregOTFace C a b).Nonempty := by
  obtain ⟨π₀, hπ₀, hmin⟩ := (isCompact_transportPolytope a b).exists_isMinOn
    (nonempty_transportPolytope hab) (continuous_frobInner C).continuousOn
  exact ⟨π₀, mem_unregOTFace_iff.mpr ⟨hπ₀, hmin⟩⟩
/-- Compactness of the unregularized OT optimal face. -/
theorem isCompact_unregOTFace (C : Mat K) (a b : Fin K → ℝ) : IsCompact (unregOTFace C a b) := by
  by_cases hne : (Matrix.transportPolytope a b).Nonempty
  · have heq : unregOTFace C a b =
        Matrix.transportPolytope a b ∩ {π | frobInner C π = unregOTVal C a b} := by
      ext π; by_cases hπ : π ∈ Matrix.transportPolytope a b
      · simp [hπ, mem_unregOTFace_iff_frobInner_eq hπ]
      · simp [mem_unregOTFace_iff, hπ]
    rw [heq]; exact (isCompact_transportPolytope a b).inter_right
      (isClosed_eq (continuous_frobInner C) continuous_const)
  · convert isCompact_empty
    ext π; simp only [mem_unregOTFace_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hπ ↦ (hne ⟨π, hπ⟩).elim
/-- Convexity of the unregularized OT optimal face. -/
theorem convex_unregOTFace (C : Mat K) (a b : Fin K → ℝ) : Convex ℝ (unregOTFace C a b) := by
  intro x hx y hy u v hu hv huv
  obtain ⟨hxP, hxmin⟩ := mem_unregOTFace_iff.mp hx
  obtain ⟨hyP, hymin⟩ := mem_unregOTFace_iff.mp hy
  refine mem_unregOTFace_iff.mpr ⟨convex_transportPolytope a b hxP hyP hu hv huv, fun q hq ↦ ?_⟩
  change frobInner C (u • x + v • y) ≤ frobInner C q
  calc frobInner C (u • x + v • y) = u * frobInner C x + v * frobInner C y :=
        frobInner_affine_right C x y u v
    _ ≤ u * frobInner C q + v * frobInner C q :=
        add_le_add (mul_le_mul_of_nonneg_left (hxmin hq) hu)
          (mul_le_mul_of_nonneg_left (hymin hq) hv)
    _ = frobInner C q := by linear_combination frobInner C q * huv
private theorem eq_of_isMinOn_negEntropy_unregOTFace {π₁ π₂ : Mat K}
    (h₁ : π₁ ∈ unregOTFace C a b) (h₂ : π₂ ∈ unregOTFace C a b)
    (hmin₁ : IsMinOn negEntropy (unregOTFace C a b) π₁)
    (hmin₂ : IsMinOn negEntropy (unregOTFace C a b) π₂) : π₁ = π₂ := by
  by_contra hne
  let m : Mat K := (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂
  have hm : m ∈ unregOTFace C a b :=
    convex_unregOTFace C a b h₁ h₂ (by norm_num) (by norm_num) (by norm_num)
  have h₁0 := (Matrix.mem_transportPolytope.mp (mem_unregOTFace_iff.mp h₁).1).1
  have h₂0 := (Matrix.mem_transportPolytope.mp (mem_unregOTFace_iff.mp h₂).1).1
  have hstrict := strictConvexOn_negEntropy.2 h₁0 h₂0 hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle₁ : negEntropy π₁ ≤ negEntropy m := hmin₁ hm
  have hle₂ : negEntropy π₂ ≤ negEntropy m := hmin₂ hm
  dsimp only [smul_eq_mul] at hstrict; linarith
/-- Unique entropy-selected OT coupling `π^H = argmin_{π ∈ 𝒰} h(π)`, guarded to `prodCoupling`. -/
noncomputable def entropySelectedPlan (C : Mat K) (a b : Fin K → ℝ) : Mat K :=
  @dite _ (unregOTFace C a b).Nonempty (Classical.propDecidable _)
    (fun h ↦ ((isCompact_unregOTFace C a b).exists_isMinOn h
      continuous_negEntropy.continuousOn).choose) (fun _ ↦ prodCoupling a b)
theorem entropySelectedPlan_def (C : Mat K) (a b : Fin K → ℝ) : entropySelectedPlan C a b =
    @dite _ (unregOTFace C a b).Nonempty (Classical.propDecidable _)
      (fun h ↦ ((isCompact_unregOTFace C a b).exists_isMinOn h
        continuous_negEntropy.continuousOn).choose) (fun _ ↦ prodCoupling a b) := by rfl
/-- Membership of `entropySelectedPlan C a b` in `unregOTFace C a b`. -/
theorem entropySelectedPlan_mem_unregOTFace (C : Mat K) (hab : IsPositiveMarginalPair a b) :
    entropySelectedPlan C a b ∈ unregOTFace C a b := by
  have hne := nonempty_unregOTFace C hab
  rw [entropySelectedPlan_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact ((isCompact_unregOTFace C a b).exists_isMinOn hne
    continuous_negEntropy.continuousOn).choose_spec.1
/-- Membership of `entropySelectedPlan C a b` in `Matrix.transportPolytope a b`. -/
theorem entropySelectedPlan_mem_transportPolytope (C : Mat K) (hab : IsPositiveMarginalPair a b) :
    entropySelectedPlan C a b ∈ Matrix.transportPolytope a b :=
  (mem_unregOTFace_iff.mp (entropySelectedPlan_mem_unregOTFace C hab)).1
/-- `entropySelectedPlan C a b` minimizes `negEntropy` over `unregOTFace C a b`. -/
theorem isMinOn_negEntropy_entropySelectedPlan (C : Mat K) (hab : IsPositiveMarginalPair a b) :
    IsMinOn negEntropy (unregOTFace C a b) (entropySelectedPlan C a b) := by
  have hne := nonempty_unregOTFace C hab
  rw [entropySelectedPlan_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact ((isCompact_unregOTFace C a b).exists_isMinOn hne
    continuous_negEntropy.continuousOn).choose_spec.2
/-- Uniqueness characterization of `entropySelectedPlan C a b` on `unregOTFace C a b`. -/
theorem eq_entropySelectedPlan_of_isMinOn (hab : IsPositiveMarginalPair a b)
    (hπ : π ∈ unregOTFace C a b) (hmin : IsMinOn negEntropy (unregOTFace C a b) π) :
    π = entropySelectedPlan C a b :=
  eq_of_isMinOn_negEntropy_unregOTFace hπ (entropySelectedPlan_mem_unregOTFace C hab) hmin
    (isMinOn_negEntropy_entropySelectedPlan C hab)
/-- Existence and uniqueness of the entropy-selected OT coupling on `unregOTFace C a b`. -/
theorem existsUnique_entropySelectedPlan (C : Mat K) (hab : IsPositiveMarginalPair a b) :
    ∃! π, π ∈ unregOTFace C a b ∧ IsMinOn negEntropy (unregOTFace C a b) π :=
  ⟨entropySelectedPlan C a b,
    ⟨entropySelectedPlan_mem_unregOTFace C hab, isMinOn_negEntropy_entropySelectedPlan C hab⟩,
    fun _ ⟨hmem, hmin⟩ ↦ eq_entropySelectedPlan_of_isMinOn hab hmem hmin⟩
/-- When `unregOTFace C a b` is a singleton `{π₀}`, `entropySelectedPlan C a b = π₀`. -/
theorem entropySelectedPlan_eq_of_unregOTFace_singleton {π₀ : Mat K}
    (hsingle : unregOTFace C a b = {π₀}) : entropySelectedPlan C a b = π₀ := by
  have hne : (unregOTFace C a b).Nonempty := hsingle ▸ Set.singleton_nonempty π₀
  have hmem : entropySelectedPlan C a b ∈ unregOTFace C a b := by
    rw [entropySelectedPlan_def, dite_eq_left_of_eq_true (eq_true hne)]
    exact ((isCompact_unregOTFace C a b).exists_isMinOn hne
      continuous_negEntropy.continuousOn).choose_spec.1
  rwa [hsingle, Set.mem_singleton_iff] at hmem
/-- Suboptimality sandwich and entropy domination against any `π_bar ∈ unregOTFace C a b`. -/
theorem rem_pimin_suboptimality_sandwich (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    {π_bar : Mat K} (hbar : π_bar ∈ unregOTFace C a b) :
    0 ≤ frobInner C (sinkhornPlan C a b ε) - unregOTVal C a b ∧
      frobInner C (sinkhornPlan C a b ε) - unregOTVal C a b ≤
        ε * (negEntropy π_bar - negEntropy (sinkhornPlan C a b ε)) ∧
      ε * (negEntropy π_bar - negEntropy (sinkhornPlan C a b ε)) ≤ ε * Real.log ((K : ℝ) ^ 2) ∧
      negEntropy (sinkhornPlan C a b ε) ≤ negEntropy π_bar := by
  have hπmem := sinkhornPlan_mem_transportPolytope C hab ε
  have hbarmem := (mem_unregOTFace_iff.mp hbar).1
  have hopt : entropicOTObj C ε (sinkhornPlan C a b ε) ≤ entropicOTObj C ε π_bar :=
    isMinOn_entropicOTObj_sinkhornPlan C hab hε hbarmem
  rw [entropicOTObj_def, entropicOTObj_def, frobInner_eq_unregOTVal_of_mem_unregOTFace hbar]
    at hopt
  have hlow := sub_nonneg.mpr (unregOTVal_le_frobInner (C := C) hπmem)
  have hmid : frobInner C (sinkhornPlan C a b ε) - unregOTVal C a b ≤
      ε * (negEntropy π_bar - negEntropy (sinkhornPlan C a b ε)) := by linarith
  have _ := negEntropy_le_zero hab.left hbarmem; have _ := neg_log_sq_le_negEntropy hab.left hπmem
  exact ⟨hlow, hmid, mul_le_mul_of_nonneg_left (by linarith) hε.le, by nlinarith⟩
/-- Zero-regularization convergence of `sinkhornPlan C a b ε` to `entropySelectedPlan C a b`. -/
theorem tendsto_sinkhornPlan_zero_right (C : Mat K) (hab : IsPositiveMarginalPair a b) :
    Tendsto (fun ε : ℝ ↦ sinkhornPlan C a b ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (entropySelectedPlan C a b)) := by
  refine (isCompact_transportPolytope a b).tendsto_nhds_of_unique_mapClusterPt
    (Filter.Eventually.of_forall fun ε ↦ sinkhornPlan_mem_transportPolytope C hab ε)
    fun π₀ hπ₀ hcl ↦ ?_
  obtain ⟨U, hUF, hπ_lim⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  have hU0 := (tendsto_nhds_of_tendsto_nhdsWithin (a := (0 : ℝ)) tendsto_id).mono_left hUF
  have hUpos : ∀ᶠ ε in (↑U : Filter ℝ), 0 < ε := hUF self_mem_nhdsWithin
  have hπH := entropySelectedPlan_mem_unregOTFace C hab
  have hlow_ev : ∀ᶠ ε in (↑U : Filter ℝ), unregOTVal C a b ≤ frobInner C (sinkhornPlan C a b ε) :=
    Filter.Eventually.of_forall fun ε ↦
      unregOTVal_le_frobInner (sinkhornPlan_mem_transportPolytope C hab ε)
  have hup_ev : ∀ᶠ ε in (↑U : Filter ℝ), frobInner C (sinkhornPlan C a b ε) ≤
      unregOTVal C a b + ε * Real.log ((K : ℝ) ^ 2) := by
    filter_upwards [hUpos] with ε hε
    have hs := rem_pimin_suboptimality_sandwich (C := C) hab hε hπH
    linarith [hs.2.1, hs.2.2.1]
  have hup_lim : Tendsto (fun ε ↦ unregOTVal C a b + ε * Real.log ((K : ℝ) ^ 2))
      (↑U) (nhds (unregOTVal C a b)) := by
    simpa only [id_eq, zero_mul, add_zero] using
      tendsto_const_nhds.add (hU0.mul_const (Real.log ((K : ℝ) ^ 2)))
  have hπ₀_face := (mem_unregOTFace_iff_frobInner_eq hπ₀).mpr (tendsto_nhds_unique
    ((continuous_frobInner C).continuousAt.tendsto.comp hπ_lim)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim hlow_ev hup_ev))
  have hent_ev : ∀ᶠ ε in (↑U : Filter ℝ),
      negEntropy (sinkhornPlan C a b ε) ≤ negEntropy (entropySelectedPlan C a b) := by
    filter_upwards [hUpos] with ε hε
    exact (rem_pimin_suboptimality_sandwich (C := C) hab hε hπH).2.2.2
  have hent_le := le_of_tendsto (continuous_negEntropy.continuousAt.tendsto.comp hπ_lim) hent_ev
  exact eq_entropySelectedPlan_of_isMinOn hab hπ₀_face fun q hq ↦
    hent_le.trans (isMinOn_negEntropy_entropySelectedPlan C hab hq)

/-! ### Exponential Lower Bounds for Sinkhorn Plan Entries -/
/-- Entrywise exponential lower bound `a_i * b_j * exp(-2 * costOsc C / ε) ≤ π_{ε, i j}`. -/
theorem rem_pimin_entry_exp_lower_bound (C : Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (i j : Fin K) :
    a i * b j * Real.exp (-2 * costOsc C / ε) ≤ sinkhornPlan C a b ε i j := by
  obtain ⟨hmarg, u, v, hu, hv, hs⟩ :=
    (isSinkhornPlan_iff_isDiagonalScaling hε).mp (isSinkhornPlan_sinkhornPlan C hab hε)
  have hscale := (isDiagonalScaling_def _ _ _ _).mp hs
  obtain ⟨hrow, hcol⟩ := (hasMarginals_def _ _ _).mp hmarg
  let R := Real.exp (costOsc C / ε)
  have hK_ratio : ∀ i' j₁ j₂ : Fin K,
      gibbsKernel C ε i' j₁ ≤ R * gibbsKernel C ε i' j₂ := fun i' j₁ j₂ ↦ by
    rw [gibbsKernel_apply, gibbsKernel_apply]; dsimp only [R]; rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hdiff : C i' j₂ - C i' j₁ ≤ costOsc C := by
      rw [costOsc_def]; linarith [le_matMax C i' j₂, matMin_le C i' j₁]
    have hdiv := div_le_div_of_nonneg_right hdiff hε.le
    have hlin : -C i' j₁ / ε = (C i' j₂ - C i' j₁) / ε + (-C i' j₂ / ε) := by ring
    linarith
  have hcol_sum : ∀ j' : Fin K, b j' = (∑ i', u i' * gibbsKernel C ε i' j') * v j' := fun j' ↦ by
    rw [← hcol j', Finset.sum_mul]; exact Finset.sum_congr rfl fun i' _ ↦ hscale i' j'
  have hv_ratio : ∀ j' : Fin K, b j * v j' ≤ R * b j' * v j := fun j' ↦ by
    have hS : ∑ i', u i' * gibbsKernel C ε i' j ≤ R * ∑ i', u i' * gibbsKernel C ε i' j' := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i' _ ↦ ?_
      calc u i' * gibbsKernel C ε i' j ≤ u i' * (R * gibbsKernel C ε i' j') :=
            mul_le_mul_of_nonneg_left (hK_ratio i' j j') (hu i').le
        _ = R * (u i' * gibbsKernel C ε i' j') := by ring
    calc b j * v j' = (∑ i', u i' * gibbsKernel C ε i' j) * (v j * v j') := by
          rw [hcol_sum j]; ring
      _ ≤ (R * ∑ i', u i' * gibbsKernel C ε i' j') * (v j * v j') :=
          mul_le_mul_of_nonneg_right hS (mul_nonneg (hv j).le (hv j').le)
      _ = R * b j' * v j := by rw [hcol_sum j']; ring
  have hentry_ratio : ∀ j' : Fin K,
      b j * sinkhornPlan C a b ε i j' ≤ R ^ 2 * b j' * sinkhornPlan C a b ε i j := fun j' ↦ by
    calc b j * sinkhornPlan C a b ε i j'
        = u i * (gibbsKernel C ε i j' * (b j * v j')) := by rw [hscale i j']; ring
      _ ≤ u i * ((R * gibbsKernel C ε i j) * (R * b j' * v j)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hK_ratio i j' j) (hv_ratio j')
              (mul_nonneg (hab.right.pos j).le (hv j').le)
              (mul_nonneg (Real.exp_pos _).le (gibbsKernel_pos C ε i j).le)) (hu i).le
      _ = R ^ 2 * b j' * sinkhornPlan C a b ε i j := by rw [hscale i j]; ring
  have hsum := Finset.sum_le_sum fun j' (_ : j' ∈ Finset.univ) ↦ hentry_ratio j'
  have hlhs : ∑ j', b j * sinkhornPlan C a b ε i j' = a i * b j := by
    rw [← Finset.mul_sum, hrow i, mul_comm]
  have hrhs : ∑ j', R ^ 2 * b j' * sinkhornPlan C a b ε i j = R ^ 2 * sinkhornPlan C a b ε i j :=
    by simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hab.right.sum_eq_one, one_mul]
  rw [hlhs, hrhs] at hsum
  have hR2 : R ^ 2 * Real.exp (-2 * costOsc C / ε) = 1 := by
    dsimp only [R]; rw [sq, ← Real.exp_add, ← Real.exp_add]; convert Real.exp_zero using 2; ring
  calc a i * b j * Real.exp (-2 * costOsc C / ε)
      ≤ (R ^ 2 * sinkhornPlan C a b ε i j) * Real.exp (-2 * costOsc C / ε) :=
        mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le
    _ = sinkhornPlan C a b ε i j * (R ^ 2 * Real.exp (-2 * costOsc C / ε)) := by ring
    _ = sinkhornPlan C a b ε i j := by rw [hR2, mul_one]
/-- Exponential lower bound on the minimum Sinkhorn plan entry `π_min(ε)`. -/
theorem rem_pimin_planMin_exp_lower_bound (C : Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) :
    vecMin a * vecMin b * Real.exp (-2 * costOsc C / ε) ≤ planMin (sinkhornPlan C a b ε) := by
  have := hab.neZero_K; refine le_matMin_iff.mpr fun i j ↦ ?_
  have hab_le :=
    mul_le_mul (vecMin_le a i) (vecMin_le b j) hab.right.vecMin_pos.le (hab.left.pos i).le
  exact (mul_le_mul_of_nonneg_right hab_le (Real.exp_pos _).le).trans
    (rem_pimin_entry_exp_lower_bound C hab hε i j)
/-- Pointwise exponential lower bound on `planMin` for the feature-parameterized cost `C_θ`. -/
theorem rem_pimin_paramCost_exp_lower_bound (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (θ : ParamSpace F) (hε : 0 < ε) :
    vecMin a * vecMin b * Real.exp (-2 * costOsc (paramCost Φ θ) / ε) ≤
      planMin (sinkhornPlan (paramCost Φ θ) a b ε) :=
  rem_pimin_planMin_exp_lower_bound (paramCost Φ θ) hab hε
private theorem rem_pimin_paramCost_exp_lower_bound_of_costOsc_le (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) {M : ℝ} (hε : 0 < ε) (hM : costOsc (paramCost Φ θ) ≤ M) :
    vecMin a * vecMin b * Real.exp (-2 * M / ε) ≤
      planMin (sinkhornPlan (paramCost Φ θ) a b ε) := by
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg hab.left.vecMin_pos.le hab.right.vecMin_pos.le)).trans
    (rem_pimin_paramCost_exp_lower_bound Φ hab θ hε)
  exact div_le_div_of_nonneg_right (by linarith) hε.le
/-- Uniform exponential lower bound on `planMin` across `Θ` with `BddAbove (osc(C_θ))`. -/
theorem rem_pimin_paramCost_uniform_exp_lower_bound (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) {Θ : Set (ParamSpace F)}
    (hbdd : BddAbove ((costOsc ∘ paramCost Φ) '' Θ)) (hε : 0 < ε) (hθ : θ ∈ Θ) :
    vecMin a * vecMin b * Real.exp (-2 * sSup ((costOsc ∘ paramCost Φ) '' Θ) / ε) ≤
      planMin (sinkhornPlan (paramCost Φ θ) a b ε) :=
  rem_pimin_paramCost_exp_lower_bound_of_costOsc_le Φ hab hε (le_csSup hbdd ⟨θ, hθ, rfl⟩)

/-! ### Explicit `2 × 2` Cost Plans and Failure of Polynomial Lower Bounds -/
/-- Uniform probability marginal `(1/2, 1/2)` on `Fin 2`. -/
noncomputable def unifTwo : Fin 2 → ℝ := fun _ ↦ 1 / 2
theorem unifTwo_def : unifTwo = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by rfl
@[simp, grind =] theorem unifTwo_apply (i : Fin 2) : unifTwo i = 1 / 2 := by rfl
theorem isPositiveMarginal_unifTwo : IsPositiveMarginal unifTwo := by
  rw [isPositiveMarginal_iff]; exact ⟨fun _ ↦ by simp, by simp⟩
theorem isPositiveMarginalPair_unifTwo : IsPositiveMarginalPair unifTwo unifTwo :=
  isPositiveMarginalPair_iff.mpr ⟨isPositiveMarginal_unifTwo, isPositiveMarginal_unifTwo⟩
/-- Symmetric `2 × 2` cost matrix with `0` on the diagonal and `Δ` off the diagonal. -/
def symmTwoCost (Δ : ℝ) : Mat 2 := Matrix.of fun i j ↦ if i = j then 0 else Δ
theorem symmTwoCost_def (Δ : ℝ) :
    symmTwoCost Δ = Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else Δ := by rfl
@[simp, grind =] theorem symmTwoCost_apply (Δ : ℝ) (i j : Fin 2) :
    symmTwoCost Δ i j = if i = j then 0 else Δ := by rfl
/-- Closed-form Sinkhorn coupling for `symmTwoCost Δ` and uniform marginals `(1/2, 1/2)`. -/
noncomputable def symmTwoPlan (Δ ε : ℝ) : Mat 2 := Matrix.of fun i j ↦
    (if i = j then 1 else Real.exp (-Δ / ε)) / (2 * (1 + Real.exp (-Δ / ε)))
theorem symmTwoPlan_def (Δ ε : ℝ) : symmTwoPlan Δ ε = Matrix.of fun i j : Fin 2 ↦
    (if i = j then 1 else Real.exp (-Δ / ε)) / (2 * (1 + Real.exp (-Δ / ε))) := by rfl
@[simp, grind =] theorem symmTwoPlan_apply (Δ ε : ℝ) (i j : Fin 2) : symmTwoPlan Δ ε i j =
    (if i = j then 1 else Real.exp (-Δ / ε)) / (2 * (1 + Real.exp (-Δ / ε))) := by rfl
/-- Exact closed-form evaluation of `sinkhornPlan` on the `2 × 2` symmetric cost matrix. -/
theorem sinkhornPlan_symmTwoCost (Δ : ℝ) (hε : 0 < ε) :
    sinkhornPlan (symmTwoCost Δ) unifTwo unifTwo ε = symmTwoPlan Δ ε := by
  symm; refine eq_sinkhornPlan_of_isSinkhornPlan isPositiveMarginalPair_unifTwo hε ?_
  rw [isSinkhornPlan_iff_isDiagonalScaling hε]
  have hden : 0 < 2 * (1 + Real.exp (-Δ / ε)) := by positivity
  refine ⟨(hasMarginals_def _ _ _).mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩,
    fun _ ↦ 1 / (2 * (1 + Real.exp (-Δ / ε))), fun _ ↦ 1,
    fun _ ↦ div_pos one_pos hden, fun _ ↦ one_pos,
    (isDiagonalScaling_def _ _ _ _).mpr fun i j ↦ ?_⟩
  · fin_cases i <;> simp [Fin.sum_univ_two] <;> field_simp; ring
  · fin_cases j <;> simp [Fin.sum_univ_two] <;> field_simp; ring
  · by_cases hij : i = j <;> simp [hij, gibbsKernel_apply]; field_simp
/-- Exact minimum entry `planMin = 1 / (2 * (1 + exp(Δ / ε)))` for `0 ≤ Δ` and `0 < ε`. -/
theorem planMin_sinkhornPlan_symmTwoCost {Δ : ℝ} (hΔ : 0 ≤ Δ) (hε : 0 < ε) :
    planMin (sinkhornPlan (symmTwoCost Δ) unifTwo unifTwo ε) =
      1 / (2 * (1 + Real.exp (Δ / ε))) := by
  rw [sinkhornPlan_symmTwoCost Δ hε]
  have hexp_eq : Real.exp (-Δ / ε) / (2 * (1 + Real.exp (-Δ / ε))) =
      1 / (2 * (1 + Real.exp (Δ / ε))) := by
    have hmul : Real.exp (-Δ / ε) * Real.exp (Δ / ε) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
    have h1 : 0 < 2 * (1 + Real.exp (-Δ / ε)) := by positivity
    have h2 : 0 < 2 * (1 + Real.exp (Δ / ε)) := by positivity
    rw [div_eq_div_iff h1.ne' h2.ne']
    calc Real.exp (-Δ / ε) * (2 * (1 + Real.exp (Δ / ε)))
        = 2 * Real.exp (-Δ / ε) + 2 * (Real.exp (-Δ / ε) * Real.exp (Δ / ε)) := by ring
      _ = 1 * (2 * (1 + Real.exp (-Δ / ε))) := by rw [hmul]; ring
  have hle_diag : Real.exp (-Δ / ε) / (2 * (1 + Real.exp (-Δ / ε))) ≤
      1 / (2 * (1 + Real.exp (-Δ / ε))) :=
    div_le_div_of_nonneg_right
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hΔ) hε.le))
      (by positivity)
  refine le_antisymm ((matMin_le _ 0 1).trans (by simp [hexp_eq])) ?_
  refine le_matMin_iff.mpr fun i j ↦ ?_
  rw [← hexp_eq, symmTwoPlan_apply]; split_ifs
  exacts [hle_diag, le_rfl]
/-- Exponential upper bound `planMin ≤ (1 / 2) * exp(-Δ / ε)` for `0 ≤ Δ` and `0 < ε`. -/
theorem planMin_sinkhornPlan_symmTwoCost_le_half_exp {Δ : ℝ} (hΔ : 0 ≤ Δ) (hε : 0 < ε) :
    planMin (sinkhornPlan (symmTwoCost Δ) unifTwo unifTwo ε) ≤
      (1 / 2) * Real.exp (-Δ / ε) := by
  rw [planMin_sinkhornPlan_symmTwoCost hΔ hε, neg_div, Real.exp_neg]
  have hpos : 0 < 2 * Real.exp (Δ / ε) := by positivity
  calc 1 / (2 * (1 + Real.exp (Δ / ε))) ≤ 1 / (2 * Real.exp (Δ / ε)) :=
        one_div_le_one_div_of_le hpos (by linarith [Real.exp_pos (Δ / ε)])
    _ = 1 / 2 * (Real.exp (Δ / ε))⁻¹ := by field_simp
/-- Exponential decay `planMin(ε) / (c * ε^α) → 0` as `ε ↓ 0` for `c > 0`, `α : ℝ`, `Δ > 0`. -/
theorem tendsto_planMin_symmTwoCost_div_rpow {Δ c : ℝ} (hΔ : 0 < Δ) (hc : 0 < c) (α : ℝ) :
    Tendsto (fun ε : ℝ ↦
        planMin (sinkhornPlan (symmTwoCost Δ) unifTwo unifTwo ε) / (c * ε ^ α))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hexp := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α Δ hΔ
  have hupper_lim : Tendsto (fun ε : ℝ ↦ (2 * c)⁻¹ * ((ε⁻¹) ^ α * Real.exp (-Δ * ε⁻¹)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (hexp.comp tendsto_inv_nhdsGT_zero).const_mul (2 * c)⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact div_nonneg
      (planMin_sinkhornPlan_pos (symmTwoCost Δ) isPositiveMarginalPair_unifTwo hε).le
      (mul_pos hc (Real.rpow_pos_of_pos hε α)).le
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hden : 0 < c * ε ^ α := mul_pos hc (Real.rpow_pos_of_pos hε α)
    calc planMin (sinkhornPlan (symmTwoCost Δ) unifTwo unifTwo ε) / (c * ε ^ α)
        ≤ ((1 / 2) * Real.exp (-Δ / ε)) / (c * ε ^ α) :=
          div_le_div_of_nonneg_right
            (planMin_sinkhornPlan_symmTwoCost_le_half_exp hΔ.le hε) hden.le
      _ = (2 * c)⁻¹ * ((ε ^ α)⁻¹ * Real.exp (-Δ * ε⁻¹)) := by
          rw [div_eq_mul_inv (-Δ) ε]; field_simp
      _ = (2 * c)⁻¹ * ((ε⁻¹) ^ α * Real.exp (-Δ * ε⁻¹)) := by rw [Real.inv_rpow hε.le α]
/-- Refutation of uniform polynomial lower bounds `c * ε ^ α ≤ planMin(ε)` for `Δ > 0`. -/
theorem rem_pimin_no_uniform_poly_lower_bound {Δ : ℝ} (hΔ : 0 < Δ) :
    ∀ c > 0, ∀ α ≥ (0 : ℝ), ∃ ε > 0,
      planMin (sinkhornPlan (symmTwoCost Δ) unifTwo unifTwo ε) < c * ε ^ α := by
  intro c hc α _
  have hev := (tendsto_planMin_symmTwoCost_div_rpow hΔ hc α).eventually (gt_mem_nhds zero_lt_one)
  have _ : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨ε, hlt, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨ε, hε, (div_lt_one (mul_pos hc (Real.rpow_pos_of_pos hε α))).mp hlt⟩
/-- Exponential degeneration `planMin(ε) / ε → 0` as `ε ↓ 0` on `symmTwoCost Δ` for `Δ > 0`. -/
theorem tendsto_planMin_symmTwoCost_div_eps {Δ : ℝ} (hΔ : 0 < Δ) :
    Tendsto (fun ε : ℝ ↦ planMin (sinkhornPlan (symmTwoCost Δ) unifTwo unifTwo ε) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine (tendsto_planMin_symmTwoCost_div_rpow hΔ one_pos 1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (_ : 0 < ε)
  rw [one_mul, Real.rpow_one]
/-- Distinct-entry `2 × 2` cost matrix `[[0, 1], [2, 4]]` with `exp(-1 / (2 * ε))` decay. -/
def distinctTwoCost : Mat 2 :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 2 else 4)
theorem distinctTwoCost_def : distinctTwoCost = Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 2 else 4) := by rfl
@[simp, grind =] theorem distinctTwoCost_apply (i j : Fin 2) : distinctTwoCost i j =
    if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 2 else 4) := by rfl
/-- All four entries of `distinctTwoCost` are pairwise distinct. -/
theorem distinctTwoCost_injective : Function.Injective (Function.uncurry distinctTwoCost) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp [Function.uncurry] at h ⊢
/-- Exact evaluation `planMin = 1 / (2 * (1 + exp((1 / 2) / ε)))` on `distinctTwoCost`. -/
theorem planMin_sinkhornPlan_distinctTwoCost (hε : 0 < ε) :
    planMin (sinkhornPlan distinctTwoCost unifTwo unifTwo ε) =
      1 / (2 * (1 + Real.exp ((1 / 2 : ℝ) / ε))) := by
  let C₀ : Mat 2 := Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else 0
  let P : Mat 2 := Matrix.of fun i j ↦ symmTwoPlan (1 / 2) ε i (1 - j)
  have hG : distinctTwoCost - C₀ ∈ gaugeSubspace 2 := mem_gaugeSubspace_iff.mpr
    ⟨fun i ↦ if i = 0 then -1 / 2 else 2, fun j ↦ if j = 0 then 0 else 3 / 2, fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [C₀] <;> norm_num⟩
  have hplan_gauge : sinkhornPlan distinctTwoCost unifTwo unifTwo ε =
      sinkhornPlan C₀ unifTwo unifTwo ε := by
    simpa using sinkhornPlan_add_gauge C₀ hG isPositiveMarginalPair_unifTwo hε
  have hC₀_plan : sinkhornPlan C₀ unifTwo unifTwo ε = P := by
    symm; refine eq_sinkhornPlan_of_isSinkhornPlan isPositiveMarginalPair_unifTwo hε ?_
    rw [isSinkhornPlan_iff_isDiagonalScaling hε]
    have hden : 0 < 2 * (1 + Real.exp (-(1 / 2 : ℝ) / ε)) := by positivity
    refine ⟨(hasMarginals_def _ _ _).mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩,
      fun _ ↦ 1 / (2 * (1 + Real.exp (-(1 / 2 : ℝ) / ε))), fun _ ↦ 1,
      fun _ ↦ div_pos one_pos hden, fun _ ↦ one_pos,
      (isDiagonalScaling_def _ _ _ _).mpr fun i j ↦ ?_⟩
    · fin_cases i <;> simp [P, Fin.sum_univ_two] <;> field_simp; ring
    · fin_cases j <;> simp [P, Fin.sum_univ_two] <;> field_simp; ring
    · fin_cases i <;> fin_cases j <;> simp [P, C₀, gibbsKernel_apply] <;> field_simp
  have hmin_eq : planMin P = planMin (symmTwoPlan (1 / 2) ε) :=
    le_antisymm (le_matMin_iff.mpr fun i j ↦ by simpa [P] using matMin_le P i (1 - j))
      (le_matMin_iff.mpr fun i j ↦ matMin_le (symmTwoPlan (1 / 2) ε) i (1 - j))
  rw [hplan_gauge, hC₀_plan, hmin_eq, ← sinkhornPlan_symmTwoCost (1 / 2) hε,
    planMin_sinkhornPlan_symmTwoCost (by norm_num) hε]
/-- Failure of uniform polynomial lower bounds even when all cost entries are distinct. -/
theorem rem_pimin_no_uniform_poly_lower_bound_distinctTwoCost :
    ∀ c > 0, ∀ α ≥ (0 : ℝ), ∃ ε > 0,
      planMin (sinkhornPlan distinctTwoCost unifTwo unifTwo ε) < c * ε ^ α := by
  intro c hc α hα
  obtain ⟨ε, hε, hlt⟩ :=
    rem_pimin_no_uniform_poly_lower_bound (Δ := 1 / 2) (by norm_num) c hc α hα
  exact ⟨ε, hε, by rwa [planMin_sinkhornPlan_distinctTwoCost hε,
    ← planMin_sinkhornPlan_symmTwoCost (by norm_num) hε]⟩
end Papers.arxiv_2608_13201
