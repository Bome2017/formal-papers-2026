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

public import Papers.arxiv_2608_13201.SparsistencyConcentration
public import PaperLib.Statistics.Asymptotic.MEstimator
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Primal-Dual Witness Support Recovery, Debiased Refit, and Witness (Section 5)

Deterministic and probabilistic Primal-Dual Witness (`PDW`) support and sign recovery (`thm:T2`,
Assumptions A2.1–A2.3), debiased refit asymptotic normality, misspecified `ε' ≠ ε` support
stability, and a concrete `K = 3, F = 2, S = {0}` joint intended-domain witness for
`arXiv:2608.13201v1` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_13201

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace NNReal ENNReal

local notation:max "Mat" K:max => Matrix (Fin K) (Fin K) ℝ

section Helpers

private theorem strongConvexOn_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {κ : ℝ} {f : E → ℝ} (hconv : StrongConvexOn U κ f)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) {g : E →L[ℝ] ℝ} (hg : HasFDerivAt f g x) :
    g (y - x) + (κ / 2) * ‖y - x‖ ^ 2 ≤ f y - f x := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hg0 : HasFDerivAt f g (x + (0 : ℝ) • (y - x)) := by simpa using hg
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) (g (y - x)) 0 :=
    hg0.comp_hasDerivAt (0 : ℝ) hline
  have htend1 : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • (y - x)) - f x))
      (𝓝[>] (0 : ℝ)) (𝓝 (g (y - x))) := by
    simpa [slope_def_field] using hcomp.tendsto_slope_zero_right
  have htend2 : Tendsto (fun t : ℝ ↦ f y - f x - (κ / 2) * (1 - t) * ‖y - x‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (f y - f x - (κ / 2) * ‖y - x‖ ^ 2)) := by
    have hcont : Continuous (fun t : ℝ ↦ f y - f x - (κ / 2) * (1 - t) * ‖y - x‖ ^ 2) := by
      fun_prop
    simpa using (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ • (f (x + t • (y - x)) - f x) ≤ f y - f x - (κ / 2) * (1 - t) * ‖y - x‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hsc := hconv.2 hx hy ht1.le ht0.le (sub_add_cancel 1 t)
    have hpt : (1 - t) • x + t • y = x + t • (y - x) := by module
    rw [hpt] at hsc
    have hnorm : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
    rw [hnorm] at hsc
    dsimp only at hsc
    simp only [smul_eq_mul] at hsc
    rw [smul_eq_mul, inv_mul_le_iff₀ ht0]
    linarith
  have hlim := le_of_tendsto_of_tendsto htend1 htend2 hev
  linarith

private theorem sign_eq_of_abs_sub_lt_abs {a b : ℝ} (h : |a - b| < |b|) :
    Real.sign a = Real.sign b ∧ a ≠ 0 := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [abs_of_neg hb, abs_lt] at h
    have ha : a < 0 := by linarith
    exact ⟨by rw [Real.sign_of_neg ha, Real.sign_of_neg hb], ha.ne⟩
  · exfalso
    simp only [sub_zero, abs_zero] at h
    linarith [abs_nonneg a]
  · rw [abs_of_pos hb, abs_lt] at h
    have ha : 0 < a := by linarith
    exact ⟨by rw [Real.sign_of_pos ha, Real.sign_of_pos hb], ha.ne'⟩

end Helpers


/-! ### 4. Primal-Dual Witness (`PDW`) Support & Sign Recovery (`thm:T2`, A2.1–A2.3) -/

section PrimalDualWitness

/-- Coordinate restriction `v_S` of `v : Fin F → ℝ` onto the support `S`. -/
def restrictSupport {F : ℕ} (S : Finset (Fin F)) (v : Fin F → ℝ) : S → ℝ :=
  fun j ↦ v j.1

theorem restrictSupport_def {F : ℕ} (S : Finset (Fin F)) (v : Fin F → ℝ) :
    restrictSupport S v = fun j ↦ v j.1 := by
  rfl

@[simp, grind =] theorem restrictSupport_apply {F : ℕ} (S : Finset (Fin F))
    (v : Fin F → ℝ) (j : S) :
    restrictSupport S v j = v j.1 := by
  rfl

/-- Coordinate restriction `v_{Sᶜ}` of `v : Fin F → ℝ` onto the inactive set `Sᶜ`. -/
def restrictOffSupport {F : ℕ} (S : Finset (Fin F)) (v : Fin F → ℝ) : ↥Sᶜ → ℝ :=
  fun k ↦ v k.1

theorem restrictOffSupport_def {F : ℕ} (S : Finset (Fin F)) (v : Fin F → ℝ) :
    restrictOffSupport S v = fun k ↦ v k.1 := by
  rfl

@[simp, grind =] theorem restrictOffSupport_apply {F : ℕ} (S : Finset (Fin F))
    (v : Fin F → ℝ) (k : ↥Sᶜ) :
    restrictOffSupport S v k = v k.1 := by
  rfl

/-- Zero-padded embedding of an active-set vector `u : S → ℝ` into `ParamSpace F`. -/
noncomputable def embedSupport {F : ℕ} (S : Finset (Fin F)) (u : S → ℝ) : ParamSpace F :=
  WithLp.toLp 2 fun k : Fin F ↦ if hk : k ∈ S then u ⟨k, hk⟩ else 0

theorem embedSupport_def {F : ℕ} (S : Finset (Fin F)) (u : S → ℝ) :
    embedSupport S u = WithLp.toLp 2 fun k : Fin F ↦ if hk : k ∈ S then u ⟨k, hk⟩ else 0 := by
  rfl

@[simp, grind =] theorem embedSupport_apply_mem {F : ℕ} (S : Finset (Fin F))
    (u : S → ℝ) {k : Fin F} (hk : k ∈ S) :
    embedSupport S u k = u ⟨k, hk⟩ := by
  simp [embedSupport_def, hk]

@[simp, grind =] theorem embedSupport_apply_not_mem {F : ℕ} (S : Finset (Fin F))
    (u : S → ℝ) {k : Fin F} (hk : k ∉ S) :
    embedSupport S u k = 0 := by
  simp [embedSupport_def, hk]

/-- Active coordinate support `{k | θ k ≠ 0}` of a parameter vector `θ : Fin F → ℝ`. -/
def supportSet {F : ℕ} (θ : Fin F → ℝ) : Set (Fin F) :=
  {k | θ k ≠ 0}

theorem supportSet_def {F : ℕ} (θ : Fin F → ℝ) :
    supportSet θ = {k | θ k ≠ 0} := by
  rfl

@[simp, grind =] theorem mem_supportSet_iff {F : ℕ} {θ : Fin F → ℝ} {k : Fin F} :
    k ∈ supportSet θ ↔ θ k ≠ 0 :=
  Iff.rfl

/-- **Assumption A2.1 (Local strong convexity / RSC on `U` and global selection)**:
on a neighborhood `U` of `θStar` containing `θ_tilde`, `L_emp` is `κ`-strongly convex (`κ > 0`)
with gradient `gradEmp`, and either the penalized objective is convex on `Set.univ` or strictly
exceeds its value at `θ_tilde` outside `U`. -/
structure AssumptionA2_1 (F : ℕ) (L_emp : ParamSpace F → ℝ)
    (gradEmp : ParamSpace F → Fin F → ℝ) (lam κ : ℝ)
    (U : Set (ParamSpace F)) (θStar θ_tilde : ParamSpace F) : Prop where
  kappa_pos : 0 < κ
  thetaStar_mem : θStar ∈ U
  thetaTilde_mem : θ_tilde ∈ U
  U_nhds : U ∈ 𝓝 θ_tilde
  strongConvexOn_U : StrongConvexOn U κ L_emp
  hasFDerivAt_thetaTilde : HasFDerivAt L_emp
    (LinearMap.toContinuousLinearMap
      ({ toFun := fun v : ParamSpace F ↦ ∑ k : Fin F, gradEmp θ_tilde k * v k
         map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
         map_smul' := fun c v ↦ by
           simp [PiLp.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum] } :
        ParamSpace F →ₗ[ℝ] ℝ)) θ_tilde
  global_selection :
    ConvexOn ℝ Set.univ (fun θ : ParamSpace F ↦ L_emp θ + lam * ∑ k : Fin F, |θ k|) ∨
      ∀ θ ∉ U,
        L_emp θ_tilde + lam * ∑ k : Fin F, |θ_tilde k| <
          L_emp θ + lam * ∑ k : Fin F, |θ k|

/-- **Assumption A2.2 (Irrepresentability)**: `H_SS` is invertible and
`‖H_{Sᶜ S} H_{SS}⁻¹‖_∞ ≤ 1 - η` with `η ∈ (0, 1)`. -/
structure AssumptionA2_2 (F : ℕ) (S : Finset (Fin F))
    (H_SS : Matrix S S ℝ) (H_ScS : Matrix (↥Sᶜ) S ℝ) (η : ℝ) : Prop where
  eta_pos : 0 < η
  eta_lt_one : η < 1
  H_SS_isUnit : IsUnit H_SS.det
  irrepresentable : matInftyNorm (H_ScS * H_SS⁻¹) ≤ 1 - η

/-- **Assumption A2.3 (Neumann stability, beta-min, and dual-margin penalty window)**:
`‖H_tilde_SS - H_SS‖_∞ ≤ δ_S` with `‖H_SS⁻¹‖_∞ * δ_S ≤ 1 / 2`, restricted KKT and Taylor
expansions for `θ_tilde = embedSupport S θ_tilde_S`, beta-min `|θ*_k| > c_S * (lam + t)` on `S`,
and dual margin `(2 - η) * t + r_D < η * lam`. -/
structure AssumptionA2_3 (F : ℕ) (gradEmp : ParamSpace F → Fin F → ℝ)
    (S : Finset (Fin F)) (H_SS H_tilde_SS : Matrix S S ℝ) (H_ScS : Matrix (↥Sᶜ) S ℝ)
    (η lam t δ_S r_D : ℝ) (θStar : ParamSpace F) (θ_tilde_S z_S : S → ℝ) : Prop where
  lam_pos : 0 < lam
  t_nonneg : 0 ≤ t
  rD_nonneg : 0 ≤ r_D
  thetaStar_off_zero : ∀ k ∈ Sᶜ, θStar k = 0
  neumann_pert : matInftyNorm (H_tilde_SS - H_SS) ≤ δ_S
  neumann_half : matInftyNorm H_SS⁻¹ * δ_S ≤ 1 / 2
  active_kkt : restrictSupport S (gradEmp (embedSupport S θ_tilde_S)) + lam • z_S = 0
  subgrad_bound : ∀ j : S, |z_S j| ≤ 1 ∧ z_S j * θ_tilde_S j = |θ_tilde_S j|
  active_taylor :
    restrictSupport S (gradEmp (embedSupport S θ_tilde_S)) - restrictSupport S (gradEmp θStar) =
      H_tilde_SS *ᵥ (θ_tilde_S - restrictSupport S θStar)
  inactive_taylor :
    ∃ rem_Sc : ↥Sᶜ → ℝ,
      restrictOffSupport S (gradEmp (embedSupport S θ_tilde_S)) -
        restrictOffSupport S (gradEmp θStar) =
          H_ScS *ᵥ (θ_tilde_S - restrictSupport S θStar) + rem_Sc ∧
      vecInftyNorm (rem_Sc -
        (H_ScS * H_SS⁻¹) *ᵥ ((H_tilde_SS - H_SS) *ᵥ (θ_tilde_S - restrictSupport S θStar))) ≤ r_D
  beta_min : ∀ j : S, (2 * matInftyNorm H_SS⁻¹) * (lam + t) < |θStar j.1|
  dual_margin : (2 - η) * t + r_D < η * lam

/-- **Deterministic Primal-Dual Witness (`PDW`) Support & Sign Recovery (`thm:T2`)**:
on the all-coordinate concentration event `‖gradEmp θStar‖_∞ ≤ t`, under Assumptions A2.1–A2.3,
the restricted KKT candidate `θ_tilde = embedSupport S θ_tilde_S` satisfies:
1. Active estimation bound `‖θ_tilde_S - θ*_S‖_∞ ≤ 2 * ‖H_{SS}⁻¹‖_∞ * (lam + t)`;
2. Exact support and sign recovery (`∀ k ∈ S, sign(θ_tilde k) = sign(θ* k)` and
   `supportSet θ_tilde = S`);
3. Strict dual feasibility on `Sᶜ` (`∀ k ∈ Sᶜ, |gradEmp θ_tilde k| < lam`);
4. Local strong optimality on `U` and global optimality of `θ_tilde` for the `ℓ₁`-penalized
   objective under Assumption A2.1. -/
theorem thm_T2_pdw_deterministic {F : ℕ}
    {L_emp : ParamSpace F → ℝ} {gradEmp : ParamSpace F → Fin F → ℝ}
    {S : Finset (Fin F)} {H_SS H_tilde_SS : Matrix S S ℝ} {H_ScS : Matrix (↥Sᶜ) S ℝ}
    {η lam t δ_S r_D κ : ℝ} {U : Set (ParamSpace F)}
    {θStar : ParamSpace F} {θ_tilde_S z_S : S → ℝ}
    (h_event : vecInftyNorm (fun k ↦ gradEmp θStar k) ≤ t)
    (hA21 : AssumptionA2_1 F L_emp gradEmp lam κ U θStar (embedSupport S θ_tilde_S))
    (hA22 : AssumptionA2_2 F S H_SS H_ScS η)
    (hA23 : AssumptionA2_3 F gradEmp S H_SS H_tilde_SS H_ScS η lam t δ_S r_D θStar θ_tilde_S z_S) :
    let θ_tilde := embedSupport S θ_tilde_S
    let c_S := 2 * matInftyNorm H_SS⁻¹
    vecInftyNorm (θ_tilde_S - restrictSupport S θStar) ≤ c_S * (lam + t) ∧
      ((∀ k ∈ S, Real.sign (θ_tilde k) = Real.sign (θStar k)) ∧
        supportSet θ_tilde = (S : Set (Fin F))) ∧
      (∀ k ∈ Sᶜ, |gradEmp θ_tilde k| < lam) ∧
      (∀ θ ∈ U, L_emp θ_tilde + lam * ∑ k : Fin F, |θ_tilde k| + (κ / 2) * ‖θ - θ_tilde‖ ^ 2 ≤
        L_emp θ + lam * ∑ k : Fin F, |θ k|) ∧
      (∀ θ : ParamSpace F, L_emp θ_tilde + lam * ∑ k : Fin F, |θ_tilde k| ≤
        L_emp θ + lam * ∑ k : Fin F, |θ k|) := by
  intro θ_tilde c_S
  have ⟨hH_tilde_unit, hH_tilde_inv_1, hH_tilde_inv_le⟩ :=
    neumann_inv_matInftyNorm_le hA22.H_SS_isUnit hA23.neumann_pert hA23.neumann_half
  have h_act_eq : H_tilde_SS *ᵥ (θ_tilde_S - restrictSupport S θStar) =
      -(restrictSupport S (gradEmp θStar) + lam • z_S) := by
    have h1 := hA23.active_kkt
    have h2 := hA23.active_taylor
    ext j
    have h1j := congr_fun h1 j
    have h2j := congr_fun h2 j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Pi.neg_apply] at h1j h2j ⊢
    linarith
  have h_diff_S : θ_tilde_S - restrictSupport S θStar =
      -(H_tilde_SS⁻¹ *ᵥ (restrictSupport S (gradEmp θStar) + lam • z_S)) := by
    calc θ_tilde_S - restrictSupport S θStar
        = (1 : Matrix S S ℝ) *ᵥ (θ_tilde_S - restrictSupport S θStar) :=
            (Matrix.one_mulVec _).symm
      _ = (H_tilde_SS⁻¹ * H_tilde_SS) *ᵥ (θ_tilde_S - restrictSupport S θStar) := by
            rw [Matrix.nonsing_inv_mul H_tilde_SS hH_tilde_unit]
      _ = H_tilde_SS⁻¹ *ᵥ (H_tilde_SS *ᵥ (θ_tilde_S - restrictSupport S θStar)) := by
            rw [Matrix.mulVec_mulVec]
      _ = H_tilde_SS⁻¹ *ᵥ (-(restrictSupport S (gradEmp θStar) + lam • z_S)) := by
            rw [h_act_eq]
      _ = -(H_tilde_SS⁻¹ *ᵥ (restrictSupport S (gradEmp θStar) + lam • z_S)) := by
            rw [Matrix.mulVec_neg]
  have h_rhs_norm : vecInftyNorm (restrictSupport S (gradEmp θStar) + lam • z_S) ≤ lam + t := by
    by_cases hS : Nonempty S
    · rw [vecInftyNorm_le_iff]
      intro j
      have hg_j : |gradEmp θStar j.1| ≤ t :=
        (abs_apply_le_vecInftyNorm (fun k ↦ gradEmp θStar k) j.1).trans h_event
      have hz_j : |lam * z_S j| ≤ lam := by
        rw [abs_mul, abs_of_pos hA23.lam_pos]
        exact mul_le_of_le_one_right hA23.lam_pos.le (hA23.subgrad_bound j).1
      calc |(restrictSupport S (gradEmp θStar) + lam • z_S) j|
          = |gradEmp θStar j.1 + lam * z_S j| := rfl
        _ ≤ |gradEmp θStar j.1| + |lam * z_S j| := abs_add_le _ _
        _ ≤ t + lam := add_le_add hg_j hz_j
        _ = lam + t := add_comm t lam
    · have hemp : ¬ (Finset.univ : Finset S).Nonempty := fun ⟨j, _⟩ ↦ hS ⟨j⟩
      rw [vecInftyNorm_def, dite_eq_right_iff.mpr fun h ↦ absurd h hemp]
      linarith [hA23.lam_pos, hA23.t_nonneg]
  have h_err_S : vecInftyNorm (θ_tilde_S - restrictSupport S θStar) ≤ c_S * (lam + t) := by
    have h_neg_vec : vecInftyNorm
        (-(H_tilde_SS⁻¹ *ᵥ (restrictSupport S (gradEmp θStar) + lam • z_S))) =
        vecInftyNorm (H_tilde_SS⁻¹ *ᵥ (restrictSupport S (gradEmp θStar) + lam • z_S)) := by
      by_cases hS : Nonempty S
      · refine le_antisymm (vecInftyNorm_le_iff.mpr fun j ↦ ?_) (vecInftyNorm_le_iff.mpr fun j ↦ ?_)
        · simpa using abs_apply_le_vecInftyNorm
            (H_tilde_SS⁻¹ *ᵥ (restrictSupport S (gradEmp θStar) + lam • z_S)) j
        · have h_abs := abs_apply_le_vecInftyNorm
            (-(H_tilde_SS⁻¹ *ᵥ (restrictSupport S (gradEmp θStar) + lam • z_S))) j
          simpa using h_abs
      · have hemp : ¬ (Finset.univ : Finset S).Nonempty := fun ⟨j, _⟩ ↦ hS ⟨j⟩
        rw [vecInftyNorm_def, vecInftyNorm_def, dite_eq_right_iff.mpr fun h ↦ absurd h hemp,
          dite_eq_right_iff.mpr fun h ↦ absurd h hemp]
    calc vecInftyNorm (θ_tilde_S - restrictSupport S θStar)
        = vecInftyNorm (-(H_tilde_SS⁻¹ *ᵥ (restrictSupport S (gradEmp θStar) + lam • z_S))) := by
            rw [h_diff_S]
      _ = vecInftyNorm (H_tilde_SS⁻¹ *ᵥ (restrictSupport S (gradEmp θStar) + lam • z_S)) :=
            h_neg_vec
      _ ≤ matInftyNorm H_tilde_SS⁻¹ *
            vecInftyNorm (restrictSupport S (gradEmp θStar) + lam • z_S) :=
            vecInftyNorm_mulVec_le _ _
      _ ≤ c_S * (lam + t) :=
            mul_le_mul (hH_tilde_inv_1.trans hH_tilde_inv_le) h_rhs_norm (vecInftyNorm_nonneg _)
              (mul_nonneg (by norm_num) (matInftyNorm_nonneg _))
  -- 2. Sign and support recovery
  have h_sign_S : ∀ k ∈ S, Real.sign (θ_tilde k) = Real.sign (θStar k) ∧ θ_tilde k ≠ 0 := by
    intro k hk
    have hj : |θ_tilde k - θStar k| < |θStar k| := by
      have h1 : |θ_tilde k - θStar k| = |(θ_tilde_S - restrictSupport S θStar) ⟨k, hk⟩| := by
        simp [θ_tilde, embedSupport_apply_mem S θ_tilde_S hk]
      rw [h1]
      exact (abs_apply_le_vecInftyNorm _ ⟨k, hk⟩).trans_lt (h_err_S.trans_lt (hA23.beta_min ⟨k,
        hk⟩))
    exact sign_eq_of_abs_sub_lt_abs hj
  have h_supp : supportSet θ_tilde = (S : Set (Fin F)) := by
    ext k
    simp only [mem_supportSet_iff, Finset.mem_coe]
    refine ⟨fun hne ↦ ?_, fun hk ↦ (h_sign_S k hk).2⟩
    by_contra hk
    exact hne (embedSupport_apply_not_mem S θ_tilde_S hk)
  -- 3. Strict dual feasibility on Sᶜ
  obtain ⟨rem_Sc, h_inact_eq, h_rem_le⟩ := hA23.inactive_taylor
  have h_HSS_diff : H_SS *ᵥ (θ_tilde_S - restrictSupport S θStar) =
      -(restrictSupport S (gradEmp θStar) + lam • z_S) -
        (H_tilde_SS - H_SS) *ᵥ (θ_tilde_S - restrictSupport S θStar) := by
    have hsplit : H_tilde_SS = H_SS + (H_tilde_SS - H_SS) := (add_sub_cancel _ _).symm
    have hmul : H_tilde_SS *ᵥ (θ_tilde_S - restrictSupport S θStar) =
        H_SS *ᵥ (θ_tilde_S - restrictSupport S θStar) +
          (H_tilde_SS - H_SS) *ᵥ (θ_tilde_S - restrictSupport S θStar) := by
      conv_lhs => rw [hsplit]
      exact Matrix.add_mulVec _ _ _
    ext j
    have h1j := congr_fun h_act_eq j
    have h2j := congr_fun hmul j
    simp only [Pi.add_apply, Pi.sub_apply] at h1j h2j ⊢
    linarith
  have h_dual_Sc : ∀ k ∈ Sᶜ, |gradEmp θ_tilde k| < lam := by
    intro k hk
    let j_Sc : ↥Sᶜ := ⟨k, hk⟩
    let Q_IR : Matrix (↥Sᶜ) S ℝ := H_ScS * H_SS⁻¹
    have hQ_norm : matInftyNorm Q_IR ≤ 1 - η := hA22.irrepresentable
    have h_decomp : restrictOffSupport S (gradEmp θ_tilde) =
        restrictOffSupport S (gradEmp θStar) -
          Q_IR *ᵥ restrictSupport S (gradEmp θStar) -
          lam • (Q_IR *ᵥ z_S) +
          (rem_Sc - Q_IR *ᵥ ((H_tilde_SS - H_SS) *ᵥ (θ_tilde_S - restrictSupport S θStar))) := by
      have hH_mul : H_ScS *ᵥ (θ_tilde_S - restrictSupport S θStar) =
          Q_IR *ᵥ (H_SS *ᵥ (θ_tilde_S - restrictSupport S θStar)) := by
        calc H_ScS *ᵥ (θ_tilde_S - restrictSupport S θStar)
            = (H_ScS * (1 : Matrix S S ℝ)) *ᵥ (θ_tilde_S - restrictSupport S θStar) := by
                rw [Matrix.mul_one]
          _ = (H_ScS * (H_SS⁻¹ * H_SS)) *ᵥ (θ_tilde_S - restrictSupport S θStar) := by
                rw [Matrix.nonsing_inv_mul H_SS hA22.H_SS_isUnit]
          _ = (Q_IR * H_SS) *ᵥ (θ_tilde_S - restrictSupport S θStar) := by
                dsimp [Q_IR]; rw [Matrix.mul_assoc]
          _ = Q_IR *ᵥ (H_SS *ᵥ (θ_tilde_S - restrictSupport S θStar)) := by
                rw [Matrix.mulVec_mulVec]
      have hH_mul' : H_ScS *ᵥ (θ_tilde_S - restrictSupport S θStar) =
          Q_IR *ᵥ (-(restrictSupport S (gradEmp θStar) + lam • z_S)) -
            Q_IR *ᵥ ((H_tilde_SS - H_SS) *ᵥ (θ_tilde_S - restrictSupport S θStar)) := by
        rw [hH_mul, h_HSS_diff, Matrix.mulVec_sub]
      rw [Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_smul] at hH_mul'
      ext i
      have hi1 := congr_fun h_inact_eq i
      have hi2 := congr_fun hH_mul' i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2 ⊢
      linarith
    have h1 : |restrictOffSupport S (gradEmp θStar) j_Sc| ≤ t :=
      (abs_apply_le_vecInftyNorm (fun m ↦ gradEmp θStar m) k).trans h_event
    have h2 : |(Q_IR *ᵥ restrictSupport S (gradEmp θStar)) j_Sc| ≤ (1 - η) * t := by
      have h_le : vecInftyNorm (restrictSupport S (gradEmp θStar)) ≤ t := by
        by_cases hS : Nonempty S
        · rw [vecInftyNorm_le_iff]
          intro j
          exact (abs_apply_le_vecInftyNorm (fun m ↦ gradEmp θStar m) j.1).trans h_event
        · have hemp : ¬ (Finset.univ : Finset S).Nonempty := fun ⟨j, _⟩ ↦ hS ⟨j⟩
          rw [vecInftyNorm_def, dite_eq_right_iff.mpr fun h ↦ absurd h hemp]; exact hA23.t_nonneg
      exact ((abs_apply_le_vecInftyNorm _ j_Sc).trans (vecInftyNorm_mulVec_le _ _)).trans
        (mul_le_mul hQ_norm h_le (vecInftyNorm_nonneg _) (by linarith [hA22.eta_lt_one]))
    have h3 : |(lam • (Q_IR *ᵥ z_S)) j_Sc| ≤ (1 - η) * lam := by
      have hz_le : vecInftyNorm z_S ≤ 1 := by
        by_cases hS : Nonempty S
        · rw [vecInftyNorm_le_iff]; exact fun j ↦ (hA23.subgrad_bound j).1
        · have hemp : ¬ (Finset.univ : Finset S).Nonempty := fun ⟨j, _⟩ ↦ hS ⟨j⟩
          rw [vecInftyNorm_def, dite_eq_right_iff.mpr fun h ↦ absurd h hemp]; exact zero_le_one
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hA23.lam_pos]
      have hqz : |(Q_IR *ᵥ z_S) j_Sc| ≤ 1 - η := by
        calc |(Q_IR *ᵥ z_S) j_Sc| ≤ vecInftyNorm (Q_IR *ᵥ z_S) := abs_apply_le_vecInftyNorm _ j_Sc
          _ ≤ matInftyNorm Q_IR * vecInftyNorm z_S := vecInftyNorm_mulVec_le _ _
          _ ≤ (1 - η) * 1 := mul_le_mul hQ_norm hz_le (vecInftyNorm_nonneg _)
                (by linarith [hA22.eta_lt_one])
          _ = 1 - η := mul_one _
      exact (mul_le_mul_of_nonneg_left hqz hA23.lam_pos.le).trans_eq (mul_comm _ _)
    have h4 : |(rem_Sc - Q_IR *ᵥ ((H_tilde_SS - H_SS) *ᵥ (θ_tilde_S -
      restrictSupport S θStar))) j_Sc| ≤
        r_D :=
      (abs_apply_le_vecInftyNorm _ j_Sc).trans h_rem_le
    have h_tri : |gradEmp θ_tilde k| ≤ t + (1 - η) * t + (1 - η) * lam + r_D := by
      have hk_eq : gradEmp θ_tilde k = restrictOffSupport S (gradEmp θ_tilde) j_Sc := rfl
      rw [hk_eq, h_decomp]
      simp only [Pi.add_apply, Pi.sub_apply]
      set a1 := restrictOffSupport S (gradEmp θStar) j_Sc
      set a2 := (Q_IR *ᵥ restrictSupport S (gradEmp θStar)) j_Sc
      set a3 := (lam • (Q_IR *ᵥ z_S)) j_Sc
      set a4 := rem_Sc j_Sc - (Q_IR *ᵥ ((H_tilde_SS - H_SS) *ᵥ (θ_tilde_S -
        restrictSupport S θStar))) j_Sc
      have h4' : |a4| ≤ r_D := by simpa [a4, Pi.sub_apply] using h4
      have h_abs_comb : |a1 - a2 - a3 + a4| ≤ |a1| + |a2| + |a3| + |a4| := by
        calc |a1 - a2 - a3 + a4| ≤ |a1 - a2 - a3| + |a4| := abs_add_le _ _
          _ ≤ (|a1 - a2| + |a3|) + |a4| := add_le_add (abs_sub _ _) le_rfl
          _ ≤ ((|a1| + |a2|) + |a3|) + |a4| := add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
          _ = |a1| + |a2| + |a3| + |a4| := by ring
      linarith [h1, h2, h3, h4', h_abs_comb]
    linarith [hA23.dual_margin]
  -- 4 & 5. Local strong optimality on U and global optimality under A2.1
  let z_full : Fin F → ℝ := fun k ↦ -gradEmp θ_tilde k / lam
  have hz_full_eq : ∀ k : Fin F, gradEmp θ_tilde k + lam * z_full k = 0 := fun k ↦ by
    dsimp [z_full]; field_simp [hA23.lam_pos.ne']; ring
  have hz_full_bdd : ∀ k : Fin F, |z_full k| ≤ 1 := by
    intro k
    by_cases hk : k ∈ S
    · have hk_act := congr_fun hA23.active_kkt ⟨k, hk⟩
      simp only [restrictSupport_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hk_act
      have hzk : z_full k = z_S ⟨k, hk⟩ := by
        dsimp [z_full]; field_simp [hA23.lam_pos.ne']; linarith
      rw [hzk]; exact (hA23.subgrad_bound ⟨k, hk⟩).1
    · have hk_sc : k ∈ Sᶜ := Finset.mem_compl.mpr hk
      dsimp [z_full]
      rw [abs_div, abs_neg, abs_of_pos hA23.lam_pos, div_le_one hA23.lam_pos]
      exact (h_dual_Sc k hk_sc).le
  have hz_full_att : ∀ k : Fin F, z_full k * θ_tilde k = |θ_tilde k| := by
    intro k
    by_cases hk : k ∈ S
    · have hk_act := congr_fun hA23.active_kkt ⟨k, hk⟩
      simp only [restrictSupport_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hk_act
      have hzk : z_full k = z_S ⟨k, hk⟩ := by
        dsimp [z_full]; field_simp [hA23.lam_pos.ne']; linarith
      simp only [θ_tilde, embedSupport_apply_mem S θ_tilde_S hk, hzk]
      exact (hA23.subgrad_bound ⟨k, hk⟩).2
    · simp [θ_tilde, hk]
  have h_opt_U : ∀ θ ∈ U,
      L_emp θ_tilde + lam * ∑ k : Fin F, |θ_tilde k| + (κ / 2) * ‖θ - θ_tilde‖ ^ 2 ≤
        L_emp θ + lam * ∑ k : Fin F, |θ k| := by
    intro θ hθ
    have hsc := strongConvexOn_fderiv_le hA21.strongConvexOn_U hA21.thetaTilde_mem hθ
      hA21.hasFDerivAt_thetaTilde
    have hl1 : lam * ∑ k : Fin F, z_full k * (θ k - θ_tilde k) ≤
        lam * ∑ k : Fin F, |θ k| - lam * ∑ k : Fin F, |θ_tilde k| := by
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ hA23.lam_pos.le
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hzkθ : z_full k * θ k ≤ |θ k| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hz_full_bdd k)
      have hsub_eq : z_full k * (θ k - θ_tilde k) = z_full k * θ k - z_full k * θ_tilde k := by ring
      rw [hsub_eq, hz_full_att k]
      linarith
    have hkkt_sum : (∑ k : Fin F, gradEmp θ_tilde k * (θ k - θ_tilde k)) +
        lam * ∑ k : Fin F, z_full k * (θ k - θ_tilde k) = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have h0 := hz_full_eq k
      calc gradEmp θ_tilde k * (θ k - θ_tilde k) + lam * (z_full k * (θ k - θ_tilde k))
          = (gradEmp θ_tilde k + lam * z_full k) * (θ k - θ_tilde k) := by ring
        _ = 0 * (θ k - θ_tilde k) := by rw [h0]
        _ = 0 := zero_mul _
    change (∑ k : Fin F, gradEmp θ_tilde k * (θ k - θ_tilde k)) + (κ / 2) * ‖θ - θ_tilde‖ ^ 2 ≤
      L_emp θ - L_emp θ_tilde at hsc
    linarith
  have h_opt_global : ∀ θ : ParamSpace F,
      L_emp θ_tilde + lam * ∑ k : Fin F, |θ_tilde k| ≤
        L_emp θ + lam * ∑ k : Fin F, |θ k| := by
    intro θ
    by_cases hθU : θ ∈ U
    · have h1 := h_opt_U θ hθU
      have h2 : 0 ≤ (κ / 2) * ‖θ - θ_tilde‖ ^ 2 := by positivity [hA21.kappa_pos]
      linarith
    · rcases hA21.global_selection with hconv_all | hout
      · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hA21.U_nhds
        let d : ℝ := ‖θ - θ_tilde‖
        have hd_pos : 0 < d := norm_pos_iff.mpr fun h0 ↦ hθU (by
          have : θ = θ_tilde := sub_eq_zero.mp h0
          rw [this]; exact hA21.thetaTilde_mem)
        let s : ℝ := min (1 / 2 : ℝ) (r / (2 * d))
        have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
        have hs_lt_one : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
        let θ_s : ParamSpace F := (1 - s) • θ_tilde + s • θ
        have hθs_mem : θ_s ∈ U := by
          refine hr_sub ?_
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : θ_s - θ_tilde = s • (θ - θ_tilde) := by dsimp [θ_s]; module
          rw [hdiff, norm_smul, Real.norm_of_nonneg hs_pos.le]
          have hs_le : s ≤ r / (2 * d) := min_le_right _ _
          calc s * d ≤ (r / (2 * d)) * d := mul_le_mul_of_nonneg_right hs_le hd_pos.le
            _ = r / 2 := by field_simp [hd_pos.ne']
            _ < r := half_lt_self hr_pos
        have h_loc := h_opt_U θ_s hθs_mem
        have h_sec := hconv_all.2 (Set.mem_univ θ_tilde) (Set.mem_univ θ)
          (sub_nonneg.mpr hs_lt_one.le) hs_pos.le (sub_add_cancel 1 s)
        dsimp only at h_sec
        change L_emp θ_s + lam * ∑ k : Fin F, |θ_s k| ≤
          (1 - s) * (L_emp θ_tilde + lam * ∑ k : Fin F, |θ_tilde k|) +
            s * (L_emp θ + lam * ∑ k : Fin F, |θ k|) at h_sec
        have h_sq_nonneg : 0 ≤ (κ / 2) * ‖θ_s - θ_tilde‖ ^ 2 := by positivity [hA21.kappa_pos]
        set obj0 := L_emp θ_tilde + lam * ∑ k : Fin F, |θ_tilde k|
        set obj1 := L_emp θ + lam * ∑ k : Fin F, |θ k|
        have h_comb : obj0 ≤ (1 - s) * obj0 + s * obj1 := by linarith
        have h_s_mul : s * obj0 ≤ s * obj1 := by linarith
        exact le_of_mul_le_mul_left h_s_mul hs_pos
      · exact (hout θ hθU).le
  exact ⟨h_err_S, ⟨fun k hk ↦ (h_sign_S k hk).1, h_supp⟩, h_dual_Sc, h_opt_U, h_opt_global⟩

private theorem eq_pdw_of_isMin_l1_penalized {F : ℕ}
    {L_emp : ParamSpace F → ℝ} {gradEmp : ParamSpace F → Fin F → ℝ}
    {S : Finset (Fin F)} {H_SS H_tilde_SS : Matrix S S ℝ} {H_ScS : Matrix (↥Sᶜ) S ℝ}
    {η lam t δ_S r_D κ : ℝ} {U : Set (ParamSpace F)}
    {θStar θ_hat : ParamSpace F} {θ_tilde_S z_S : S → ℝ}
    (h_event : vecInftyNorm (fun k ↦ gradEmp θStar k) ≤ t)
    (hA21 : AssumptionA2_1 F L_emp gradEmp lam κ U θStar (embedSupport S θ_tilde_S))
    (hA22 : AssumptionA2_2 F S H_SS H_ScS η)
    (hA23 : AssumptionA2_3 F gradEmp S H_SS H_tilde_SS H_ScS η lam t δ_S r_D θStar θ_tilde_S z_S)
    (hmin : ∀ θ : ParamSpace F,
      L_emp θ_hat + lam * ∑ k : Fin F, |θ_hat k| ≤ L_emp θ + lam * ∑ k : Fin F, |θ k|) :
    θ_hat = embedSupport S θ_tilde_S := by
  let θ_tilde := embedSupport S θ_tilde_S
  have hpdw := thm_T2_pdw_deterministic h_event hA21 hA22 hA23
  have hopt_U := hpdw.2.2.2.1
  have hle_tilde : L_emp θ_hat + lam * ∑ k : Fin F, |θ_hat k| ≤
      L_emp θ_tilde + lam * ∑ k : Fin F, |θ_tilde k| := hmin θ_tilde
  have h_in_U : θ_hat ∈ U := by
    by_contra hnot
    rcases hA21.global_selection with hconv_all | hout
    · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hA21.U_nhds
      let d : ℝ := ‖θ_hat - θ_tilde‖
      have hd_pos : 0 < d := norm_pos_iff.mpr fun h0 ↦ hnot (by
        have heq : θ_hat = θ_tilde := sub_eq_zero.mp h0
        simpa [heq] using hA21.thetaTilde_mem)
      let s : ℝ := min (1 / 2 : ℝ) (r / (2 * d))
      have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
      have hs_lt_one : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let θ_s : ParamSpace F := (1 - s) • θ_tilde + s • θ_hat
      have hθs_mem : θ_s ∈ U := by
        refine hr_sub ?_
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : θ_s - θ_tilde = s • (θ_hat - θ_tilde) := by dsimp [θ_s]; module
        rw [hdiff, norm_smul, Real.norm_of_nonneg hs_pos.le]
        have hs_le : s ≤ r / (2 * d) := min_le_right _ _
        calc s * d ≤ (r / (2 * d)) * d := mul_le_mul_of_nonneg_right hs_le hd_pos.le
          _ = r / 2 := by field_simp [hd_pos.ne']
          _ < r := half_lt_self hr_pos
      have hdiff_s_ne : θ_s - θ_tilde ≠ 0 := by
        have hdiff : θ_s - θ_tilde = s • (θ_hat - θ_tilde) := by dsimp [θ_s]; module
        rw [hdiff]
        exact smul_ne_zero hs_pos.ne' (sub_ne_zero.mpr fun heq ↦ hnot (heq ▸ hA21.thetaTilde_mem))
      have hquad_pos : 0 < (κ / 2) * ‖θ_s - θ_tilde‖ ^ 2 :=
        mul_pos (half_pos hA21.kappa_pos) (sq_pos_of_pos (norm_pos_iff.mpr hdiff_s_ne))
      have h_loc := hopt_U θ_s hθs_mem
      have h_sec := hconv_all.2 (Set.mem_univ θ_tilde) (Set.mem_univ θ_hat)
        (sub_nonneg.mpr hs_lt_one.le) hs_pos.le (sub_add_cancel 1 s)
      dsimp only at h_sec
      change L_emp θ_s + lam * ∑ k : Fin F, |θ_s k| ≤
        (1 - s) * (L_emp θ_tilde + lam * ∑ k : Fin F, |θ_tilde k|) +
          s * (L_emp θ_hat + lam * ∑ k : Fin F, |θ_hat k|) at h_sec
      set obj0 := L_emp θ_tilde + lam * ∑ k : Fin F, |θ_tilde k|
      set obj1 := L_emp θ_hat + lam * ∑ k : Fin F, |θ_hat k|
      have h_lt : obj0 < (1 - s) * obj0 + s * obj1 := by linarith
      have h_s_lt : s * obj0 < s * obj1 := by linarith
      have : obj0 < obj1 := lt_of_mul_lt_mul_left h_s_lt hs_pos.le
      linarith
    · exact absurd hle_tilde (not_le.mpr (hout θ_hat hnot))
  have hloc := hopt_U θ_hat h_in_U
  have hsq_nonpos : (κ / 2) * ‖θ_hat - θ_tilde‖ ^ 2 ≤ 0 := by linarith
  have hnorm_sq_nonpos : ‖θ_hat - θ_tilde‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hsq_nonpos (half_pos hA21.kappa_pos)
  have hnorm0 : ‖θ_hat - θ_tilde‖ = 0 := by nlinarith [norm_nonneg (θ_hat - θ_tilde)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Relative-threshold support estimate `Ŝ(θ, τ) = {k | τ < |θ k|}`. -/
def thresholdSupport {F : ℕ} (θ : Fin F → ℝ) (tau : ℝ) : Set (Fin F) :=
  {k | tau < |θ k|}

theorem thresholdSupport_def {F : ℕ} (θ : Fin F → ℝ) (tau : ℝ) :
    thresholdSupport θ tau = {k | tau < |θ k|} := by rfl

@[simp, grind =] theorem mem_thresholdSupport_iff {F : ℕ} {θ : Fin F → ℝ} {tau : ℝ} {k : Fin F} :
    k ∈ thresholdSupport θ tau ↔ tau < |θ k| := Iff.rfl

theorem thresholdSupport_eq_supportSet_of_min_abs {F : ℕ} {θ : Fin F → ℝ} {S : Finset (Fin F)}
    {tau : ℝ} (hsupp : supportSet θ = (S : Set (Fin F))) (htau0 : 0 ≤ tau)
    (hmin : ∀ k ∈ S, tau < |θ k|) :
    thresholdSupport θ tau = (S : Set (Fin F)) := by
  ext k; simp only [mem_thresholdSupport_iff, Finset.mem_coe]
  refine ⟨fun hk ↦ ?_, fun hk ↦ hmin k hk⟩
  have hne : θ k ≠ 0 := by intro h0; rw [h0, abs_zero] at hk; linarith
  have hk_mem : k ∈ supportSet θ := mem_supportSet_iff.mpr hne
  simpa [hsupp] using hk_mem

/-- **Probabilistic Support Recovery (`thm:T2`)**: on the all-coordinate concentration event
`ℰ_t`, Assumptions A2.1–A2.3 identify any global `ℓ₁`-penalized estimator `θ_hat ω` with the PDW
candidate `embedSupport S (θ_tilde_S ω)`, yielding
`P.real {ω | supportSet (θ_hat ω) ≠ S} ≤ 2 * F * exp (-2 * n * t^2 / Δ_max^2)`. -/
theorem thm_T2_support_failure_prob_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F n : ℕ}
    {Z : Fin F → Fin n → Ω → ℝ} {L_emp : Ω → ParamSpace F → ℝ}
    {gradEmp : Ω → ParamSpace F → Fin F → ℝ} {a_k b_k : Fin F → ℝ}
    {S : Finset (Fin F)} {H_SS : Matrix S S ℝ} {H_tilde_SS : Ω → Matrix S S ℝ}
    {H_ScS : Matrix (↥Sᶜ) S ℝ}
    {η lam t δ_S r_D κ Δ_max : ℝ} {U : Ω → Set (ParamSpace F)}
    {θStar : ParamSpace F} {θ_hat : Ω → ParamSpace F} {θ_tilde_S z_S : Ω → S → ℝ}
    (h_indep : ∀ k : Fin F, iIndepFun (Z k) P)
    (h_meas : ∀ (k : Fin F) (m : Fin n), AEMeasurable (Z k m) P)
    (h_mem : ∀ (k : Fin F) (m : Fin n), ∀ᵐ ω ∂P, Z k m ω ∈ Set.Icc (a_k k) (b_k k))
    (hab : ∀ k : Fin F, a_k k ≤ b_k k)
    (hΔ : ∀ k : Fin F, b_k k - a_k k ≤ Δ_max)
    (hΔ_pos : 0 < Δ_max) (ht : 0 ≤ t)
    (h_emp : ∀ ω k, gradEmp ω θStar k = (n : ℝ)⁻¹ * ∑ m : Fin n, Z k m ω)
    (h_mean : ∀ k m, ∫ ω, Z k m ω ∂P = 0)
    (h_min : ∀ ω ∈ allCoordGradEvent (fun ω k ↦ gradEmp ω θStar k) 0 t,
      ∀ θ : ParamSpace F,
        L_emp ω (θ_hat ω) + lam * ∑ k : Fin F, |θ_hat ω k| ≤
          L_emp ω θ + lam * ∑ k : Fin F, |θ k|)
    (hA21 : ∀ ω ∈ allCoordGradEvent (fun ω k ↦ gradEmp ω θStar k) 0 t,
      AssumptionA2_1 F (L_emp ω) (gradEmp ω) lam κ (U ω) θStar (embedSupport S (θ_tilde_S ω)))
    (hA22 : AssumptionA2_2 F S H_SS H_ScS η)
    (hA23 : ∀ ω ∈ allCoordGradEvent (fun ω k ↦ gradEmp ω θStar k) 0 t,
      AssumptionA2_3 F (gradEmp ω) S H_SS (H_tilde_SS ω) H_ScS η lam t δ_S r_D
        θStar (θ_tilde_S ω) (z_S ω)) :
    P.real {ω | supportSet (θ_hat ω) ≠ (S : Set (Fin F))} ≤
      2 * (F : ℝ) * Real.exp (-2 * (n : ℝ) * t ^ 2 / Δ_max ^ 2) := by
  rcases Nat.eq_zero_or_pos F with rfl | hF
  · have hemp : {ω | supportSet (θ_hat ω) ≠ (S : Set (Fin 0))} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
      ext k
      exact Fin.elim0 k
    simp [hemp]
  have : IsProbabilityMeasure P := (h_indep ⟨0, hF⟩).isProbabilityMeasure
  have hsub : {ω | supportSet (θ_hat ω) ≠ (S : Set (Fin F))} ⊆
      (allCoordGradEvent (fun ω k ↦ gradEmp ω θStar k) 0 t)ᶜ := by
    intro ω hω hev
    have hev0 : vecInftyNorm (fun k ↦ gradEmp ω θStar k) ≤ t := by
      rw [mem_allCoordGradEvent_iff] at hev; simpa using hev
    have heq := eq_pdw_of_isMin_l1_penalized hev0 (hA21 ω hev) hA22 (hA23 ω hev) (h_min ω hev)
    have hpdw := thm_T2_pdw_deterministic hev0 (hA21 ω hev) hA22 (hA23 ω hev)
    exact hω (by rw [heq]; exact hpdw.2.1.2)
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (allCoordGradEvent_compl_measureReal_le_hoeffding h_indep h_meas h_mem hab hΔ
      hΔ_pos ht h_emp h_mean)

/-- **Relative-Threshold Probabilistic Support Recovery (`thm:T2`)**: under `0 ≤ tau` smaller than
the guaranteed active amplitude `|θ*_k| - c_S (lam + t)`, exact support recovery
`thresholdSupport (θ_hat ω) tau = S` fails with probability at most
`2 * F * exp (-2 * n * t^2 / Δ_max^2)`. -/
theorem thm_T2_threshold_support_failure_prob_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F n : ℕ}
    {Z : Fin F → Fin n → Ω → ℝ} {L_emp : Ω → ParamSpace F → ℝ}
    {gradEmp : Ω → ParamSpace F → Fin F → ℝ} {a_k b_k : Fin F → ℝ}
    {S : Finset (Fin F)} {H_SS : Matrix S S ℝ} {H_tilde_SS : Ω → Matrix S S ℝ}
    {H_ScS : Matrix (↥Sᶜ) S ℝ}
    {η lam t δ_S r_D κ Δ_max tau : ℝ} {U : Ω → Set (ParamSpace F)}
    {θStar : ParamSpace F} {θ_hat : Ω → ParamSpace F} {θ_tilde_S z_S : Ω → S → ℝ}
    (h_indep : ∀ k : Fin F, iIndepFun (Z k) P)
    (h_meas : ∀ (k : Fin F) (m : Fin n), AEMeasurable (Z k m) P)
    (h_mem : ∀ (k : Fin F) (m : Fin n), ∀ᵐ ω ∂P, Z k m ω ∈ Set.Icc (a_k k) (b_k k))
    (hab : ∀ k : Fin F, a_k k ≤ b_k k)
    (hΔ : ∀ k : Fin F, b_k k - a_k k ≤ Δ_max)
    (hΔ_pos : 0 < Δ_max) (ht : 0 ≤ t) (htau0 : 0 ≤ tau)
    (h_tau_lt : ∀ k ∈ S, tau + (2 * matInftyNorm H_SS⁻¹) * (lam + t) < |θStar k|)
    (h_emp : ∀ ω k, gradEmp ω θStar k = (n : ℝ)⁻¹ * ∑ m : Fin n, Z k m ω)
    (h_mean : ∀ k m, ∫ ω, Z k m ω ∂P = 0)
    (h_min : ∀ ω ∈ allCoordGradEvent (fun ω k ↦ gradEmp ω θStar k) 0 t,
      ∀ θ : ParamSpace F,
        L_emp ω (θ_hat ω) + lam * ∑ k : Fin F, |θ_hat ω k| ≤
          L_emp ω θ + lam * ∑ k : Fin F, |θ k|)
    (hA21 : ∀ ω ∈ allCoordGradEvent (fun ω k ↦ gradEmp ω θStar k) 0 t,
      AssumptionA2_1 F (L_emp ω) (gradEmp ω) lam κ (U ω) θStar (embedSupport S (θ_tilde_S ω)))
    (hA22 : AssumptionA2_2 F S H_SS H_ScS η)
    (hA23 : ∀ ω ∈ allCoordGradEvent (fun ω k ↦ gradEmp ω θStar k) 0 t,
      AssumptionA2_3 F (gradEmp ω) S H_SS (H_tilde_SS ω) H_ScS η lam t δ_S r_D
        θStar (θ_tilde_S ω) (z_S ω)) :
    P.real {ω | thresholdSupport (θ_hat ω) tau ≠ (S : Set (Fin F))} ≤
      2 * (F : ℝ) * Real.exp (-2 * (n : ℝ) * t ^ 2 / Δ_max ^ 2) := by
  rcases Nat.eq_zero_or_pos F with rfl | hF
  · have hemp : {ω | thresholdSupport (θ_hat ω) tau ≠ (S : Set (Fin 0))} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false,
        not_not]; ext k; exact Fin.elim0 k
    simp [hemp]
  have : IsProbabilityMeasure P := (h_indep ⟨0, hF⟩).isProbabilityMeasure
  have hsub : {ω | thresholdSupport (θ_hat ω) tau ≠ (S : Set (Fin F))} ⊆
      (allCoordGradEvent (fun ω k ↦ gradEmp ω θStar k) 0 t)ᶜ := by
    intro ω hω hev
    have hev0 : vecInftyNorm (fun k ↦ gradEmp ω θStar k) ≤ t := by
      rw [mem_allCoordGradEvent_iff] at hev; simpa using hev
    have heq := eq_pdw_of_isMin_l1_penalized hev0 (hA21 ω hev) hA22 (hA23 ω hev) (h_min ω hev)
    have hpdw := thm_T2_pdw_deterministic hev0 (hA21 ω hev) hA22 (hA23 ω hev)
    have hmin_abs : ∀ k ∈ S, tau < |θ_hat ω k| := by
      intro k hk
      have hdiff_k : |θ_hat ω k - θStar k| ≤ (2 * matInftyNorm H_SS⁻¹) * (lam + t) := by
        have hk_eq : θ_hat ω k - θStar k =
            (θ_tilde_S ω - restrictSupport S θStar) ⟨k, hk⟩ := by
          simp [heq, embedSupport_apply_mem S (θ_tilde_S ω) hk]
        rw [hk_eq]
        exact (abs_apply_le_vecInftyNorm _ ⟨k, hk⟩).trans hpdw.1
      have htri : |θStar k| ≤ |θ_hat ω k| + |θ_hat ω k - θStar k| := by
        have h1 : θStar k = θ_hat ω k - (θ_hat ω k - θStar k) := by ring
        calc |θStar k| = |θ_hat ω k - (θ_hat ω k - θStar k)| := congrArg abs h1
          _ ≤ |θ_hat ω k| + |θ_hat ω k - θStar k| := abs_sub _ _
      linarith [h_tau_lt k hk]
    exact hω (thresholdSupport_eq_supportSet_of_min_abs (by rw [heq]; exact hpdw.2.1.2) htau0
      hmin_abs)
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (allCoordGradEvent_compl_measureReal_le_hoeffding h_indep h_meas h_mem hab hΔ
      hΔ_pos ht h_emp h_mean)

/-- **Asymptotic Sparsistency (`thm:T2`: `ℙ(Ŝ_n = S) → 1`)**: when the penalty schedule
`lam n`, concentration threshold `t n`, and threshold `tau n` eventually satisfy the PDW recovery
conditions with `n * (t n)^2 → ∞`, the relative-thresholded estimator `S_hat n ω` recovers the
true support `S` with probability converging to `1` (and failure probability converging to `0`). -/
theorem thm_T2_asymptotic_support_recovery
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {F : ℕ}
    {Z : (n : ℕ) → Fin F → Fin n → Ω n → ℝ}
    {L_emp : (n : ℕ) → Ω n → ParamSpace F → ℝ}
    {gradEmp : (n : ℕ) → Ω n → ParamSpace F → Fin F → ℝ}
    {a_k b_k : (n : ℕ) → Fin F → ℝ}
    {S : Finset (Fin F)} {H_SS : Matrix S S ℝ} {H_tilde_SS : (n : ℕ) → Ω n → Matrix S S ℝ}
    {H_ScS : Matrix (↥Sᶜ) S ℝ}
    {η Δ_max κ : ℝ} {lam t δ_S r_D tau : ℕ → ℝ}
    {U : (n : ℕ) → Ω n → Set (ParamSpace F)}
    {θStar : ParamSpace F} {θ_hat : (n : ℕ) → Ω n → ParamSpace F}
    {θ_tilde_S z_S : (n : ℕ) → Ω n → S → ℝ}
    (hΔ_pos : 0 < Δ_max)
    (hA22 : AssumptionA2_2 F S H_SS H_ScS η)
    (h_scale : Tendsto (fun n : ℕ ↦ (n : ℝ) * (t n) ^ 2) atTop atTop)
    (h_ev : ∀ᶠ n : ℕ in atTop,
      (∀ k : Fin F, iIndepFun (Z n k) (P n)) ∧
      (∀ (k : Fin F) (m : Fin n), AEMeasurable (Z n k m) (P n)) ∧
      (∀ (k : Fin F) (m : Fin n), ∀ᵐ ω ∂(P n), Z n k m ω ∈ Set.Icc (a_k n k) (b_k n k)) ∧
      (∀ k : Fin F, a_k n k ≤ b_k n k) ∧
      (∀ k : Fin F, b_k n k - a_k n k ≤ Δ_max) ∧
      0 ≤ t n ∧ 0 ≤ tau n ∧
      (∀ k ∈ S, tau n + (2 * matInftyNorm H_SS⁻¹) * (lam n + t n) < |θStar k|) ∧
      (∀ ω k, gradEmp n ω θStar k = (n : ℝ)⁻¹ * ∑ m : Fin n, Z n k m ω) ∧
      (∀ k m, ∫ ω, Z n k m ω ∂(P n) = 0) ∧
      (∀ ω ∈ allCoordGradEvent (fun ω k ↦ gradEmp n ω θStar k) 0 (t n),
        ∀ θ : ParamSpace F,
          L_emp n ω (θ_hat n ω) + lam n * ∑ k : Fin F, |θ_hat n ω k| ≤
            L_emp n ω θ + lam n * ∑ k : Fin F, |θ k|) ∧
      (∀ ω ∈ allCoordGradEvent (fun ω k ↦ gradEmp n ω θStar k) 0 (t n),
        AssumptionA2_1 F (L_emp n ω) (gradEmp n ω) (lam n) κ (U n ω) θStar
          (embedSupport S (θ_tilde_S n ω))) ∧
      (∀ ω ∈ allCoordGradEvent (fun ω k ↦ gradEmp n ω θStar k) 0 (t n),
        AssumptionA2_3 F (gradEmp n ω) S H_SS (H_tilde_SS n ω) H_ScS η (lam n) (t n)
          (δ_S n) (r_D n) θStar (θ_tilde_S n ω) (z_S n ω)))
    (h_meas_set : ∀ᶠ n : ℕ in atTop,
      MeasurableSet {ω | thresholdSupport (θ_hat n ω) (tau n) = (S : Set (Fin F))}) :
    Tendsto (fun n : ℕ ↦
        (P n).real {ω | thresholdSupport (θ_hat n ω) (tau n) ≠ (S : Set (Fin F))})
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦
        (P n).real {ω | thresholdSupport (θ_hat n ω) (tau n) = (S : Set (Fin F))})
      atTop (𝓝 1) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      (P n).real {ω | thresholdSupport (θ_hat n ω) (tau n) ≠ (S : Set (Fin F))} ≤
        2 * (F : ℝ) * Real.exp (-2 * (n : ℝ) * (t n) ^ 2 / Δ_max ^ 2) := by
    filter_upwards [h_ev] with n hn
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hn
    exact thm_T2_threshold_support_failure_prob_le
      h1 h2 h3 h4 h5 hΔ_pos h6 h7 h8 h9 h10 h11 h12 hA22 h13
  have hexp_tend :
      Tendsto (fun n : ℕ ↦ 2 * (F : ℝ) * Real.exp (-2 * (n : ℝ) * (t n) ^ 2 / Δ_max ^ 2))
        atTop (𝓝 0) := by
    have hcoeff : 0 < 2 / Δ_max ^ 2 := by positivity
    have harg : Tendsto (fun n : ℕ ↦ -2 * (n : ℝ) * (t n) ^ 2 / Δ_max ^ 2) atTop atBot := by
      have hmul : Tendsto (fun n : ℕ ↦ (2 / Δ_max ^ 2) * ((n : ℝ) * (t n) ^ 2)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hcoeff h_scale
      have heq : (fun n : ℕ ↦ -2 * (n : ℝ) * (t n) ^ 2 / Δ_max ^ 2) =
          (fun n : ℕ ↦ -((2 / Δ_max ^ 2) * ((n : ℝ) * (t n) ^ 2))) := by
        ext n; ring
      rw [heq]; exact tendsto_neg_atTop_atBot.comp hmul
    simpa [mul_zero] using
      (tendsto_const_nhds (x := 2 * (F : ℝ))).mul (Real.tendsto_exp_atBot.comp harg)
  have hfail : Tendsto (fun n : ℕ ↦
      (P n).real {ω | thresholdSupport (θ_hat n ω) (tau n) ≠ (S : Set (Fin F))})
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound
  have hsucc : Tendsto (fun n : ℕ ↦
      (P n).real {ω | thresholdSupport (θ_hat n ω) (tau n) = (S : Set (Fin F))})
      atTop (𝓝 1) := by
    have hsub1 : Tendsto (fun n : ℕ ↦
        1 - (P n).real {ω | thresholdSupport (θ_hat n ω) (tau n) ≠ (S : Set (Fin F))})
        atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hfail
    rw [sub_zero] at hsub1
    refine hsub1.congr' ?_
    filter_upwards [h_meas_set] with n hms
    have hcompl : {ω | thresholdSupport (θ_hat n ω) (tau n) ≠ (S : Set (Fin F))} =
        {ω | thresholdSupport (θ_hat n ω) (tau n) = (S : Set (Fin F))}ᶜ := by
      ext ω; simp [Set.mem_compl_iff]
    rw [hcompl, measureReal_compl hms, probReal_univ, sub_sub_cancel]
  exact ⟨hfail, hsucc⟩

end PrimalDualWitness

/-! ### 5. Debiased Refit Asymptotic Normality & `ε' ≠ ε` Support Stability -/

section DebiasedRefitAndMisspecification

/-- **Debiased refit asymptotic normality (`lines 36–37, 145–150`)**:
on the active support `S`, the unpenalized refit `θ_tilde_{S,n}` satisfies
`√n (θ_tilde_{S,n} - θ*_S) →^d 𝒩(0, H_{SS}⁻¹ V_{SS} H_{SS}⁻¹ᵀ)` via
`ProbabilityTheory.tendstoInDistribution_huber_sandwich_multivariateGaussian`. -/
theorem debiased_refit_tendstoInDistribution_gaussian
    {F : ℕ} {S : Finset (Fin F)}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {H_SS V_SS : Matrix S S ℝ}
    {θStar_S : EuclideanSpace ℝ S}
    {Ψ_S : EuclideanSpace ℝ S → EuclideanSpace ℝ S}
    {Ψ_est : (n : ℕ) → Ω n → EuclideanSpace ℝ S → EuclideanSpace ℝ S}
    {θ_tilde_S : (n : ℕ) → Ω n → EuclideanSpace ℝ S}
    {Z : Ω' → EuclideanSpace ℝ S} {W : Ω'' → EuclideanSpace ℝ S}
    (hH : IsUnit H_SS.det) (hV : V_SS.PosSemidef)
    (hΨ0 : Ψ_S θStar_S = 0)
    (hΨ_deriv : HasFDerivAt Ψ_S (Matrix.toEuclideanCLM (𝕜 := ℝ) H_SS) θStar_S)
    (hθ_meas : ∀ n, AEMeasurable (θ_tilde_S n) (P n))
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θ_tilde_S n ω - θStar_S‖}) atTop (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖Real.sqrt (n : ℝ) • Ψ_est n ω (θ_tilde_S n ω)‖})
        atTop (𝓝 0))
    (hequicont : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real
        {ω | ε * ((Real.sqrt (n : ℝ))⁻¹ + ‖θ_tilde_S n ω - θStar_S‖) ≤
          ‖(Ψ_est n ω (θ_tilde_S n ω) - Ψ_S (θ_tilde_S n ω)) -
            (Ψ_est n ω θStar_S - Ψ_S θStar_S)‖}) atTop (𝓝 0))
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • Ψ_est n ω θStar_S)
      atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 V_SS) P')
    (hW : HasLaw W (multivariateGaussian 0 (H_SS⁻¹ * V_SS * H_SS⁻¹.transpose)) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • (θ_tilde_S n ω - θStar_S))
      atTop W P P'' := by
  have hr : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨⌈max 0 b ^ 2⌉₊, fun n hn ↦ by
      have hb : max 0 b ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
      exact (le_max_right 0 b).trans ((Real.le_sqrt_of_sq_le hb))⟩
  exact tendstoInDistribution_huber_sandwich_multivariateGaussian
    hH hV hr hΨ0 hΨ_deriv hθ_meas hθ_cons hZ_approx hequicont hCLT hZ hW

/-- **Bartlett information-equality specialization for the debiased refit**:
when `H_SS.PosDef` and `V_SS = H_SS`, `√n (θ_tilde_{S,n} - θ*_S) →^d 𝒩(0, H_{SS}⁻¹)`. -/
theorem debiased_refit_tendstoInDistribution_info_eq
    {F : ℕ} {S : Finset (Fin F)}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {H_SS : Matrix S S ℝ}
    {θStar_S : EuclideanSpace ℝ S}
    {Ψ_S : EuclideanSpace ℝ S → EuclideanSpace ℝ S}
    {Ψ_est : (n : ℕ) → Ω n → EuclideanSpace ℝ S → EuclideanSpace ℝ S}
    {θ_tilde_S : (n : ℕ) → Ω n → EuclideanSpace ℝ S}
    {Z : Ω' → EuclideanSpace ℝ S} {W : Ω'' → EuclideanSpace ℝ S}
    (hH : H_SS.PosDef)
    (hΨ0 : Ψ_S θStar_S = 0)
    (hΨ_deriv : HasFDerivAt Ψ_S (Matrix.toEuclideanCLM (𝕜 := ℝ) H_SS) θStar_S)
    (hθ_meas : ∀ n, AEMeasurable (θ_tilde_S n) (P n))
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θ_tilde_S n ω - θStar_S‖}) atTop (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖Real.sqrt (n : ℝ) • Ψ_est n ω (θ_tilde_S n ω)‖})
        atTop (𝓝 0))
    (hequicont : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real
        {ω | ε * ((Real.sqrt (n : ℝ))⁻¹ + ‖θ_tilde_S n ω - θStar_S‖) ≤
          ‖(Ψ_est n ω (θ_tilde_S n ω) - Ψ_S (θ_tilde_S n ω)) -
            (Ψ_est n ω θStar_S - Ψ_S θStar_S)‖}) atTop (𝓝 0))
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • Ψ_est n ω θStar_S)
      atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 H_SS) P')
    (hW : HasLaw W (multivariateGaussian 0 H_SS⁻¹) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) • (θ_tilde_S n ω - θStar_S))
      atTop W P P'' := by
  have hr : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨⌈max 0 b ^ 2⌉₊, fun n hn ↦ by
      have hb : max 0 b ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
      exact (le_max_right 0 b).trans ((Real.le_sqrt_of_sq_le hb))⟩
  exact tendstoInDistribution_information_equality_multivariateGaussian
    hH hr hΨ0 hΨ_deriv hθ_meas hθ_cons hZ_approx hequicont hCLT hZ hW

/-- **Support stability under `ℓ_∞` perturbation (`lines 38–39, 153–158`)**:
if `min_{k ∈ S} |θ*_k| > ‖θ† - θ*‖_∞`, then `supp(θ†) ⊇ S` and signs agree on `S`; if in addition
`θ†` is restricted to `S`, then `supp(θ†) = S`. -/
theorem support_subset_of_vecInftyNorm_lt_betaMin {F : ℕ}
    {S : Finset (Fin F)} {θStar θ_dag : Fin F → ℝ}
    (h_beta : ∀ k ∈ S, vecInftyNorm (fun j ↦ θ_dag j - θStar j) < |θStar k|) :
    ((∀ k ∈ S, Real.sign (θ_dag k) = Real.sign (θStar k) ∧ θ_dag k ≠ 0) ∧
      (S : Set (Fin F)) ⊆ supportSet θ_dag) ∧
      ((∀ k ∈ Sᶜ, θ_dag k = 0) → supportSet θ_dag = (S : Set (Fin F))) := by
  have hS : ∀ k ∈ S, Real.sign (θ_dag k) = Real.sign (θStar k) ∧ θ_dag k ≠ 0 := by
    intro k hk
    have hlt : |θ_dag k - θStar k| < |θStar k| :=
      (abs_apply_le_vecInftyNorm (fun j ↦ θ_dag j - θStar j) k).trans_lt (h_beta k hk)
    exact sign_eq_of_abs_sub_lt_abs hlt
  refine ⟨⟨hS, fun k hk ↦ (hS k hk).2⟩, fun hoff ↦ ?_⟩
  ext k
  simp only [mem_supportSet_iff, Finset.mem_coe]
  refine ⟨fun hne ↦ ?_, fun hk ↦ (hS k hk).2⟩
  by_contra hk
  exact hne (hoff k (Finset.mem_compl.mpr hk))

/-- **Misspecified `ε' ≠ ε` support stability**: combining the `O(|ε' - ε|)` parameter deviation
bound `‖θ†(ε') - θ*‖ ≤ C_ε * |ε' - ε|` with `min_{k ∈ S} |θ*_k| > C_ε * |ε' - ε|` guarantees
`supp(θ†(ε')) ⊇ S` (and `supp(θ†(ε')) = S` when `θ†(ε')` is restricted to `S`). -/
theorem support_stability_of_linear_misspec_bound {F : ℕ}
    {S : Finset (Fin F)} {θStar θ_dag : ParamSpace F} {C_ε ε ε' : ℝ}
    (h_lip : ‖θ_dag - θStar‖ ≤ C_ε * |ε' - ε|)
    (h_beta : ∀ k ∈ S, C_ε * |ε' - ε| < |θStar k|) :
    ((∀ k ∈ S, Real.sign (θ_dag k) = Real.sign (θStar k) ∧ θ_dag k ≠ 0) ∧
      (S : Set (Fin F)) ⊆ supportSet θ_dag) ∧
      ((∀ k ∈ Sᶜ, θ_dag k = 0) → supportSet θ_dag = (S : Set (Fin F))) := by
  apply support_subset_of_vecInftyNorm_lt_betaMin
  intro k hk
  by_cases hF : Nonempty (Fin F)
  · have hvec : vecInftyNorm (fun j ↦ θ_dag j - θStar j) ≤ ‖θ_dag - θStar‖ :=
      vecInftyNorm_le_iff.mpr fun j ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (θ_dag - θStar) j
    exact (hvec.trans h_lip).trans_lt (h_beta k hk)
  · exact False.elim (hF ⟨k⟩)

end DebiasedRefitAndMisspecification

/-! ### 6. Concrete `K = 3, F = 2, S = {0}` Non-Dirac Joint Intended-Domain Witness -/

section SparsistencyWitness

private noncomputable def witnessFairBoolProb : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.count

private theorem isProbabilityMeasure_witnessFairBoolProb :
    IsProbabilityMeasure witnessFairBoolProb := by
  refine ⟨?_⟩
  rw [witnessFairBoolProb, smul_apply, smul_eq_mul]
  have hcount : Measure.count (Set.univ : Set Bool) = 2 := by
    rw [Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool]; norm_num
  rw [hcount, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private def witnessFeatSparsistency : Fin 2 → Mat 3
  | 0 => ![![1, -1, 0], ![-1, 1, 0], ![0, 0, 0]]
  | 1 => ![![1, 1, -2], ![-1, -1, 2], ![0, 0, 0]]

private theorem witnessFeatSparsistency_mem_tangent (k : Fin 2) :
    witnessFeatSparsistency k ∈ tangentSubspace 3 := by
  rw [mem_tangentSubspace_iff, hasMarginals_def]
  fin_cases k
  · refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> simp [witnessFeatSparsistency, Fin.sum_univ_three]
    · fin_cases j <;> simp [witnessFeatSparsistency, Fin.sum_univ_three]
  · refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> simp [witnessFeatSparsistency, Fin.sum_univ_three] <;> norm_num
    · fin_cases j <;> simp [witnessFeatSparsistency, Fin.sum_univ_three]

private theorem cleanedFeature_witnessFeatSparsistency (k : Fin 2) :
    cleanedFeature witnessFeatSparsistency k = witnessFeatSparsistency k := by
  rw [cleanedFeature_def, tangentProj_eq_self_of_mem (witnessFeatSparsistency_mem_tangent k)]

private theorem cleanedGram_witnessFeatSparsistency :
    cleanedGram witnessFeatSparsistency = ![![4, 0], ![0, 12]] := by
  ext k j
  rw [cleanedGram_apply, cleanedFeature_witnessFeatSparsistency k,
    cleanedFeature_witnessFeatSparsistency j, frobInner_eq_sum]
  fin_cases k <;> fin_cases j <;>
    simp [witnessFeatSparsistency, Fin.sum_univ_three] <;> norm_num

/-- Concrete `K = 3, F = 2, S = {0}` non-Dirac joint intended-domain witness instantiating
`AssumptionA2_1`, `AssumptionA2_2`, `AssumptionA2_3`, `mutual_incoherence_lt_one_sub`,
`thm_T2_pdw_deterministic`, and `thm_T2_support_failure_prob_le` on a symmetric two-point
Bernoulli noise measure (`P {false} = P {true} = 1/2`, stochastic gradients differing at `false` vs
`true`) with a genuinely nonempty concentration event, centered Hoeffding noise bounds, and an
actual global `ℓ₁`-penalized minimizer `θ_hat` under standard Lean axioms. -/
theorem exists_sparsistency_joint_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (Φ : Fin 2 → Mat 3) (S : Finset (Fin 2)) (h0S : (0 : Fin 2) ∈ S)
      (Z : Fin 2 → Fin 1 → Bool → ℝ) (a_k b_k : Fin 2 → ℝ)
      (L_emp : Bool → ParamSpace 2 → ℝ) (gradEmp : Bool → ParamSpace 2 → Fin 2 → ℝ)
      (H_SS : Matrix S S ℝ) (H_tilde_SS : Bool → Matrix S S ℝ) (H_ScS : Matrix (↥Sᶜ) S ℝ)
      (η lam t δ_S r_D κ Δ_max : ℝ) (U : Bool → Set (ParamSpace 2))
      (θStar : ParamSpace 2) (θ_hat : Bool → ParamSpace 2) (θ_tilde_S z_S : Bool → S → ℝ),
      let _ : Nonempty S := ⟨⟨0, h0S⟩⟩
      let κ_S :=
        (Matrix.isHermitian_iff_isSymm.mpr (gramSupportBlock_isSymm Φ S)).minEigenvalue
      let ℰ_t := allCoordGradEvent (fun ω k ↦ gradEmp ω θStar k) 0 t
      (0 < P {false} ∧ 0 < P {true} ∧ ∃ k : Fin 2, Z k 0 true ≠ Z k 0 false) ∧
      ℰ_t.Nonempty ∧ 0 < Δ_max ∧ 0 ≤ t ∧
      S.card = 1 ∧ 0 < κ_S ∧
      mutualIncoherence Φ S < (1 - η) * κ_S / (S.card : ℝ) ^ (3 / 2 : ℝ) ∧
      matInftyNorm (gramOffSupportBlock Φ S * (gramSupportBlock Φ S)⁻¹) < 1 - η ∧
      (∀ ω ∈ ℰ_t,
        AssumptionA2_1 2 (L_emp ω) (gradEmp ω) lam κ (U ω) θStar
          (embedSupport S (θ_tilde_S ω))) ∧
      AssumptionA2_2 2 S H_SS H_ScS η ∧
      (∀ ω ∈ ℰ_t,
        AssumptionA2_3 2 (gradEmp ω) S H_SS (H_tilde_SS ω) H_ScS η lam t δ_S r_D
          θStar (θ_tilde_S ω) (z_S ω)) ∧
      (∀ ω ∈ ℰ_t, ∀ θ : ParamSpace 2,
        L_emp ω (θ_hat ω) + lam * ∑ k : Fin 2, |θ_hat ω k| ≤
          L_emp ω θ + lam * ∑ k : Fin 2, |θ k|) ∧
      (∀ ω ∈ ℰ_t,
        supportSet (θ_hat ω) = (S : Set (Fin 2)) ∧
          Real.sign (θ_hat ω 0) = Real.sign (θStar 0)) ∧
      (∀ k, iIndepFun (Z k) P) ∧
      (∀ (k : Fin 2) (m : Fin 1), ∀ᵐ ω ∂P, Z k m ω ∈ Set.Icc (a_k k) (b_k k)) ∧
      (∀ k : Fin 2, a_k k ≤ b_k k) ∧ (∀ k : Fin 2, b_k k - a_k k ≤ Δ_max) ∧
      (∀ (k : Fin 2) (m : Fin 1), ∫ ω, Z k m ω ∂P = 0) ∧
      (∀ ω k, gradEmp ω θStar k = (1 : ℝ)⁻¹ * ∑ m : Fin 1, Z k m ω) ∧
      P.real {ω | supportSet (θ_hat ω) ≠ (S : Set (Fin 2))} ≤
        2 * (2 : ℝ) * Real.exp (-2 * (1 : ℝ) * t ^ 2 / Δ_max ^ 2) ∧
      2 * (2 : ℝ) * Real.exp (-2 * (1 : ℝ) * t ^ 2 / Δ_max ^ 2) < 1 := by
  let P : Measure Bool := witnessFairBoolProb
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_witnessFairBoolProb
  let Φ := witnessFeatSparsistency; let S : Finset (Fin 2) := {0}
  have h0S : (0 : Fin 2) ∈ S := Finset.mem_singleton_self 0
  have hs : 0 < S.card := by simp [S]
  let _ : Nonempty S := Finset.Nonempty.to_subtype (Finset.card_pos.mp hs)
  let _ : Nonempty (↥Sᶜ) := ⟨⟨1, by simp [S]⟩⟩
  let Z : Fin 2 → Fin 1 → Bool → ℝ := fun k _ ω ↦
    if ω then (if k = 0 then (1 / 8 : ℝ) else (-1 / 8 : ℝ))
    else (if k = 0 then (-1 / 8 : ℝ) else (1 / 8 : ℝ))
  let a_k : Fin 2 → ℝ := fun _ ↦ -1 / 8
  let b_k : Fin 2 → ℝ := fun _ ↦ 1 / 8
  let L_emp : Bool → ParamSpace 2 → ℝ := fun ω θ ↦
    (1 / 2 : ℝ) * ‖θ‖ ^ 2 - 4 * θ 0 + ∑ k : Fin 2, Z k 0 ω * θ k
  let gradEmp : Bool → ParamSpace 2 → Fin 2 → ℝ := fun ω θ k ↦
    (if k = 0 then θ 0 - 4 else θ 1) + Z k 0 ω
  let H_SS : Matrix S S ℝ := 1; let H_tilde_SS : Bool → Matrix S S ℝ := fun _ ↦ 1
  let H_ScS : Matrix (↥Sᶜ) S ℝ := 0
  let η : ℝ := 1 / 2; let lam : ℝ := 1; let t : ℝ := 1 / 4; let δ_S : ℝ := 0
  let r_D : ℝ := 0; let κ : ℝ := 1; let Δ_max : ℝ := 1 / 4
  let U : Bool → Set (ParamSpace 2) := fun _ ↦ Set.univ
  let θStar : ParamSpace 2 := WithLp.toLp 2 ![4, 0]
  let θ_tilde_S : Bool → S → ℝ := fun ω _ ↦ if ω then (23 / 8 : ℝ) else (25 / 8 : ℝ)
  let z_S : Bool → S → ℝ := fun _ _ ↦ 1
  let θ_hat : Bool → ParamSpace 2 :=
    fun ω ↦ WithLp.toLp 2 ![if ω then (23 / 8 : ℝ) else (25 / 8 : ℝ), 0]
  have h_nondeg : 0 < P {false} ∧ 0 < P {true} ∧ ∃ k : Fin 2, Z k 0 true ≠ Z k 0 false := by
    have hfalse : P {false} = (2 : ℝ≥0∞)⁻¹ := by simp [P, witnessFairBoolProb]
    have htrue : P {true} = (2 : ℝ≥0∞)⁻¹ := by simp [P, witnessFairBoolProb]
    refine ⟨by rw [hfalse]; exact ENNReal.inv_pos.mpr (by norm_num),
      by rw [htrue]; exact ENNReal.inv_pos.mpr (by norm_num), 0, by norm_num [Z]⟩
  have h_ev_ne : (allCoordGradEvent (fun ω k ↦ gradEmp ω θStar k) 0 t).Nonempty := by
    refine ⟨true, ?_⟩
    rw [mem_allCoordGradEvent_iff, vecInftyNorm_le_iff]
    intro k
    fin_cases k <;> simp [gradEmp, θStar, Z, t] <;> norm_num
  have h_gram_block : gramSupportBlock Φ S = (4 : ℝ) • (1 : Matrix S S ℝ) := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Finset.mem_singleton] at hi hj
    subst hi hj
    rw [gramSupportBlock_apply]
    change cleanedGram witnessFeatSparsistency 0 0 =
      ((4 : ℝ) • (1 : Matrix S S ℝ)) ⟨0, h0S⟩ ⟨0, h0S⟩
    rw [cleanedGram_witnessFeatSparsistency]
    simp
  have h_κS :
      (Matrix.isHermitian_iff_isSymm.mpr (gramSupportBlock_isSymm Φ S)).minEigenvalue = 4 := by
    have hHerm := Matrix.isHermitian_iff_isSymm.mpr (gramSupportBlock_isSymm Φ S)
    obtain ⟨i, hi⟩ := hHerm.isLeast_range_eigenvalues_minEigenvalue.1
    let v : EuclideanSpace ℝ S := hHerm.eigenvectorBasis i
    have hv : gramSupportBlock Φ S *ᵥ v.ofLp = hHerm.eigenvalues i • v.ofLp :=
      hHerm.mulVec_eigenvectorBasis i
    have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ by
      have hn := hHerm.eigenvectorBasis.norm_eq_one i
      rw [show hHerm.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hn
      exact zero_ne_one hn
    have hv4 : gramSupportBlock Φ S *ᵥ v.ofLp = (4 : ℝ) • v.ofLp := by
      have hmul : gramSupportBlock Φ S *ᵥ v.ofLp = ((4 : ℝ) • (1 : Matrix S S ℝ)) *ᵥ v.ofLp :=
        congrArg (· *ᵥ v.ofLp) h_gram_block
      simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using hmul
    have heig : hHerm.eigenvalues i = 4 :=
      smul_left_injective ℝ hv_ne (hv.symm.trans hv4)
    exact hi.symm.trans heig
  have h_mu : mutualIncoherence Φ S = 0 := by
    rw [mutualIncoherence_def]
    split_ifs with hne
    · refine le_antisymm (Finset.sup'_le hne _ fun ⟨k, j⟩ hkj ↦ ?_) ?_
      · rw [Finset.mem_product, Finset.mem_compl, Finset.mem_singleton,
          Finset.mem_singleton] at hkj
        have hk1 : k = 1 := by fin_cases k <;> simp_all
        have hj0 : j = 0 := hkj.2
        subst hk1 hj0
        have h0 : frobInner (cleanedFeature Φ 1) (cleanedFeature Φ 0) = 0 := by
          rw [← cleanedGram_apply, cleanedGram_witnessFeatSparsistency]
          simp
        simp [h0]
      · obtain ⟨p, hp⟩ := hne
        exact (abs_nonneg _).trans (Finset.le_sup'
          (fun q : Fin 2 × Fin 2 ↦ |frobInner (cleanedFeature Φ q.1) (cleanedFeature Φ q.2)|) hp)
    · rfl
  have h_mu_lt :
      mutualIncoherence Φ S <
        (1 - η) *
          (Matrix.isHermitian_iff_isSymm.mpr (gramSupportBlock_isSymm Φ S)).minEigenvalue /
          (S.card : ℝ) ^ (3 / 2 : ℝ) := by
    have hcard : (S.card : ℝ) = 1 := by simp [S]
    rw [h_mu, h_κS, hcard]
    norm_num [η]
  have h_irrep_gram :
      matInftyNorm (gramOffSupportBlock Φ S * (gramSupportBlock Φ S)⁻¹) < 1 - η :=
    mutual_incoherence_lt_one_sub Φ S hs (by rw [h_κS]; norm_num) h_mu_lt
  have h_sc : ∀ ω : Bool, StrongConvexOn (Set.univ : Set (ParamSpace 2)) 1 (L_emp ω) := by
    intro ω
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hnorm : ‖a • x + b • y‖ ^ 2 =
        a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
      have ha_eq : a = 1 - b := by linarith
      have h1 : a • x + b • y = x + b • (y - x) := by rw [ha_eq]; module
      have h2 : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 =
          (1 - b) * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (1 - b) * b * ‖x - y‖ ^ 2 := by rw [ha_eq]
      rw [h1, h2, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm y x]
      ring
    simp only [L_emp, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, Fin.sum_univ_two]
    linarith
  have h_deriv : ∀ (ω : Bool) (θ : ParamSpace 2),
      HasFDerivAt (L_emp ω)
        (LinearMap.toContinuousLinearMap
          ({ toFun := fun v : ParamSpace 2 ↦ ∑ k : Fin 2, gradEmp ω θ k * v k
             map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
             map_smul' := fun c v ↦ by
               simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.sum_univ_two]
               ring } :
            ParamSpace 2 →ₗ[ℝ] ℝ)) θ := by
    intro ω θ
    refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
    refine Metric.eventually_nhds_iff.mpr ⟨2 * c, by positivity, fun h hh ↦ ?_⟩
    have hnorm_sq : ‖θ + h‖ ^ 2 = ‖θ‖ ^ 2 + 2 * ⟪θ, h⟫_ℝ + ‖h‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm h θ]
      ring
    have hinner : ⟪θ, h⟫_ℝ = θ 0 * h 0 + θ 1 * h 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    have hdiff : L_emp ω (θ + h) - L_emp ω θ - ∑ k : Fin 2, gradEmp ω θ k * h k =
        (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
      simp only [L_emp, gradEmp, Fin.sum_univ_two, ↓reduceIte, one_ne_zero, PiLp.add_apply]
      rw [hnorm_sq, hinner]
      ring
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Real.norm_eq_abs]
    rw [hdiff, abs_of_nonneg (by positivity)]
    have hh_lt : ‖h‖ < 2 * c := by simpa [dist_zero_right] using hh
    calc (1 / 2 : ℝ) * ‖h‖ ^ 2 = ((1 / 2 : ℝ) * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hA21 : ∀ ω ∈ allCoordGradEvent (fun ω k ↦ gradEmp ω θStar k) 0 t,
      AssumptionA2_1 2 (L_emp ω) (gradEmp ω) lam κ (U ω) θStar
        (embedSupport S (θ_tilde_S ω)) := fun ω _ ↦
    ⟨by norm_num, Set.mem_univ _, Set.mem_univ _, Filter.univ_mem, h_sc ω,
      h_deriv ω (embedSupport S (θ_tilde_S ω)),
      Or.inr fun θ hθU ↦ False.elim (hθU (Set.mem_univ θ))⟩
  have hH_unit : IsUnit H_SS.det := by simp [H_SS]
  have hH_inv : H_SS⁻¹ = 1 := inv_one
  have hA22 : AssumptionA2_2 2 S H_SS H_ScS η := by
    refine ⟨by norm_num, by norm_num, hH_unit, ?_⟩
    rw [hH_inv, Matrix.mul_one, matInftyNorm_le_iff]
    intro i
    simp [H_ScS, η]; norm_num
  have hθ_tilde_val_true :
      embedSupport S (θ_tilde_S true) = WithLp.toLp 2 ![23 / 8, 0] := by
    ext k; fin_cases k
    · simp [S, θ_tilde_S]
    · simp [embedSupport_apply_not_mem S (θ_tilde_S true) (by simp [S] : (1 : Fin 2) ∉ S)]
  have hθ_tilde_val_false :
      embedSupport S (θ_tilde_S false) = WithLp.toLp 2 ![25 / 8, 0] := by
    ext k; fin_cases k
    · simp [S, θ_tilde_S]
    · simp [embedSupport_apply_not_mem S (θ_tilde_S false) (by simp [S] : (1 : Fin 2) ∉ S)]
  have hθ_hat_eq_tilde : ∀ ω : Bool, θ_hat ω = embedSupport S (θ_tilde_S ω) := fun ω ↦ by
    cases ω
    · rw [hθ_tilde_val_false]; rfl
    · rw [hθ_tilde_val_true]; rfl
  have hA23 : ∀ ω ∈ allCoordGradEvent (fun ω k ↦ gradEmp ω θStar k) 0 t,
      AssumptionA2_3 2 (gradEmp ω) S H_SS (H_tilde_SS ω) H_ScS η lam t δ_S r_D
        θStar (θ_tilde_S ω) (z_S ω) := by
    intro ω _
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [Finset.mem_compl, Finset.mem_singleton] at hk
      have hk1 : k = 1 := by fin_cases k <;> simp_all
      subst hk1; simp [θStar]
    · rw [matInftyNorm_def]
      simp [H_tilde_SS, H_SS, δ_S]
    · simp [δ_S]
    · ext ⟨j, hj⟩; rw [Finset.mem_singleton] at hj; subst hj
      cases ω
      · rw [hθ_tilde_val_false]
        simp [restrictSupport, gradEmp, Z, lam, z_S]; norm_num
      · rw [hθ_tilde_val_true]
        simp [restrictSupport, gradEmp, Z, lam, z_S]; norm_num
    · intro ⟨j, hj⟩; rw [Finset.mem_singleton] at hj; subst hj
      cases ω <;> simp [z_S, θ_tilde_S] <;> norm_num
    · ext ⟨j, hj⟩; rw [Finset.mem_singleton] at hj; subst hj
      cases ω
      · rw [hθ_tilde_val_false]
        simp [H_tilde_SS, Matrix.one_mulVec, restrictSupport, gradEmp, Z, θStar, θ_tilde_S]
      · rw [hθ_tilde_val_true]
        simp [H_tilde_SS, Matrix.one_mulVec, restrictSupport, gradEmp, Z, θStar, θ_tilde_S]
    · refine ⟨0, ?_, ?_⟩
      · ext ⟨k, hk⟩; rw [Finset.mem_compl, Finset.mem_singleton] at hk
        have hk1 : k = 1 := by fin_cases k <;> simp_all
        subst hk1
        cases ω
        · rw [hθ_tilde_val_false]
          simp [H_ScS, restrictOffSupport, gradEmp, Z, θStar]
        · rw [hθ_tilde_val_true]
          simp [H_ScS, restrictOffSupport, gradEmp, Z, θStar]
      · rw [vecInftyNorm_def]
        simp [H_ScS, r_D]
    · intro ⟨j, hj⟩; rw [Finset.mem_singleton] at hj; subst hj
      have hS_univ : (Finset.univ : Finset S) = {⟨0, h0S⟩} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim x ⟨0, h0S⟩
      have hn : matInftyNorm H_SS⁻¹ = 1 := by
        rw [hH_inv]
        refine le_antisymm (matInftyNorm_le_iff.mpr fun ⟨i, hi⟩ ↦ ?_) ?_
        · rw [Finset.mem_singleton] at hi; subst hi
          rw [hS_univ, Finset.sum_singleton]
          simp
        · have hrow := row_sum_abs_le_matInftyNorm (1 : Matrix S S ℝ) ⟨0, h0S⟩
          rw [hS_univ, Finset.sum_singleton] at hrow
          simpa using hrow
      rw [hn]; simp [θStar, lam, t]; norm_num
    · norm_num [η, t, r_D, lam]
  have h_min : ∀ ω ∈ allCoordGradEvent (fun ω k ↦ gradEmp ω θStar k) 0 t,
      ∀ θ : ParamSpace 2,
        L_emp ω (θ_hat ω) + lam * ∑ k : Fin 2, |θ_hat ω k| ≤
          L_emp ω θ + lam * ∑ k : Fin 2, |θ k| := by
    intro ω hω θ
    have hev0 : vecInftyNorm (fun k ↦ gradEmp ω θStar k) ≤ t := by
      rw [mem_allCoordGradEvent_iff] at hω; simpa using hω
    rw [hθ_hat_eq_tilde ω]
    exact (thm_T2_pdw_deterministic hev0 (hA21 ω hω) hA22 (hA23 ω hω)).2.2.2.2 θ
  have h_pdw : ∀ ω ∈ allCoordGradEvent (fun ω k ↦ gradEmp ω θStar k) 0 t,
      supportSet (θ_hat ω) = (S : Set (Fin 2)) ∧
        Real.sign (θ_hat ω 0) = Real.sign (θStar 0) := by
    intro ω hω
    have hev0 : vecInftyNorm (fun k ↦ gradEmp ω θStar k) ≤ t := by
      rw [mem_allCoordGradEvent_iff] at hω; simpa using hω
    have hdet := thm_T2_pdw_deterministic hev0 (hA21 ω hω) hA22 (hA23 ω hω)
    rw [hθ_hat_eq_tilde ω]
    exact ⟨hdet.2.1.2, hdet.2.1.1 0 h0S⟩
  have h_indep : ∀ k : Fin 2, iIndepFun (Z k) P := fun k ↦ by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s f _
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨i, hi⟩
    · have hemp : (⋂ i ∈ (∅ : Finset (Fin 1)), Z k i ⁻¹' f i) = Set.univ := by ext ω; simp
      rw [hemp, measure_univ, Finset.prod_empty]
    · have hs_eq : s = {i} := by
        ext j; simp only [Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim j i, fun h ↦ h ▸ hi⟩
      subst hs_eq; simp
  have h_mean : ∀ (k : Fin 2) (m : Fin 1), ∫ ω, Z k m ω ∂P = 0 := by
    intro k m
    rw [integral_fintype Integrable.of_finite]
    have hP_real : ∀ b : Bool, P.real {b} = 1 / 2 := fun b ↦ by
      simp [P, witnessFairBoolProb, Measure.real]
    fin_cases k <;> simp [Z, hP_real] <;> norm_num
  have h_mem : ∀ (k : Fin 2) (m : Fin 1),
      ∀ᵐ ω ∂P, Z k m ω ∈ Set.Icc (a_k k) (b_k k) := by
    intro k m
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    cases ω <;> fin_cases k <;> simp [Z, a_k, b_k] <;> norm_num
  have h_ab : ∀ k : Fin 2, a_k k ≤ b_k k := fun _ ↦ by norm_num [a_k, b_k]
  have h_Δ : ∀ k : Fin 2, b_k k - a_k k ≤ Δ_max := fun _ ↦ by norm_num [a_k, b_k, Δ_max]
  have h_prob : P.real {ω | supportSet (θ_hat ω) ≠ (S : Set (Fin 2))} ≤
      2 * (2 : ℝ) * Real.exp (-2 * (1 : ℝ) * t ^ 2 / Δ_max ^ 2) := by
    have hthm := thm_T2_support_failure_prob_le (a_k := a_k) (b_k := b_k)
      (Δ_max := Δ_max) (t := t)
      h_indep (fun k m ↦ (measurable_of_finite (Z k m)).aemeasurable)
      h_mem h_ab h_Δ (by norm_num [Δ_max])
      (by norm_num [t]) (fun ω k ↦ by fin_cases k <;> simp [gradEmp, θStar, Z]) h_mean
      h_min hA21 hA22 hA23
    norm_num at hthm ⊢; exact hthm
  have h_lt_one : 2 * (2 : ℝ) * Real.exp (-2 * (1 : ℝ) * t ^ 2 / Δ_max ^ 2) < 1 := by
    rw [show -2 * (1 : ℝ) * t ^ 2 / Δ_max ^ 2 = -2 by norm_num [t, Δ_max], Real.exp_neg]
    have h2lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have h4lt : (4 : ℝ) < Real.exp 2 := by
      have hsq : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
      rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
    linarith [inv_strictAnti₀ (by norm_num) h4lt]
  exact ⟨P, hP, Φ, S, h0S, Z, a_k, b_k, L_emp, gradEmp, H_SS, H_tilde_SS, H_ScS, η, lam, t,
    δ_S, r_D, κ, Δ_max, U, θStar, θ_hat, θ_tilde_S, z_S, h_nondeg, h_ev_ne,
    by norm_num [Δ_max], by norm_num [t], by simp [S], by rw [h_κS]; norm_num,
    h_mu_lt, h_irrep_gram, hA21, hA22, hA23, h_min, h_pdw, h_indep, h_mem, h_ab, h_Δ, h_mean,
    fun ω k ↦ by fin_cases k <;> simp [gradEmp, θStar, Z], h_prob, h_lt_one⟩

end SparsistencyWitness
end Papers.arxiv_2608_13201
