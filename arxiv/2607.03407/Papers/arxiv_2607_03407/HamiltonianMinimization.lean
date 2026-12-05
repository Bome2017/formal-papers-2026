module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Valyou, Jeremy Brandman, Sanghyun
   Lee, "Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi
   approach", arXiv:2607.03407 (v1), https://arxiv.org/abs/2607.03407v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ExactLineSearch
public import Papers.arxiv_2607_03407.HamiltonJacobiSystem

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Reference-Index Symmetry, 1D Newton Hamiltonian Minimization, and Witnesses

Formalization of the deterministic single-model Hamilton-Jacobi reduction, reference-model index
scaling invariance and the printed numerator counterexample, smooth one-dimensional Newton
minimization with three-seed and warm-start initializers, and a two-member heterogeneous
opposing-current intended-domain joint witness for Jonathan Valyou, Jeremy Brandman, and Sanghyun
Lee, *Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi
approach* (`arXiv:2607.03407v1`), verified under standard Lean axioms.

## Main declarations

- **Deterministic single-model reduction**:
  `Papers.arxiv_2607_03407.hjObjective_deterministic_eq`,
  `Papers.arxiv_2607_03407.hjHamiltonian_deterministic_eq_zero_iff`.
- **Reference-model index symmetry and numerator counterexample**:
  `Papers.arxiv_2607_03407.hjObjective_index_scale`,
  `Papers.arxiv_2607_03407.isLeast_hjObjective_zero_iff_index`,
  `Papers.arxiv_2607_03407.hjRemark2PrintedObj`,
  `Papers.arxiv_2607_03407.remark2_numeratorTypo_witness`.
- **1D Newton minimization and multi-seed / warm-start initialization**:
  `Papers.arxiv_2607_03407.hjNewtonStep`, `Papers.arxiv_2607_03407.hjNewtonStep_of_isLocalMin`,
  `Papers.arxiv_2607_03407.hjNewtonStep_eq_self_iff`, `Papers.arxiv_2607_03407.hjInitialSeeds`,
  `Papers.arxiv_2607_03407.hjInitialSeeds_mem_Ico`,
  `Papers.arxiv_2607_03407.hjWarmStartSeeds`, `Papers.arxiv_2607_03407.hjWarmStartSeeds_pi`,
  `Papers.arxiv_2607_03407.hjWarmStartSeeds_mem_Ico`, `Papers.arxiv_2607_03407.selectBestSeed`,
  `Papers.arxiv_2607_03407.apply_selectBestSeed_le`,
  `Papers.arxiv_2607_03407.selectBestSeed_mem_range`.
- **Intended-domain joint witness**:
  `Papers.arxiv_2607_03407.witness_hamiltonJacobi_system_indep`.

## Source correspondence

Anchored to `SpringerJournal/revision_v1_nocolor_nocomments.tex`
(`arXiv:2607.03407v1`):
- Section 2.5 (`\eqref{eqn:det-hj}`, Remark 2): deterministic single-model eikonal reduction and
  reference-model index scaling invariance.
- Section 2.6 (`\eqref{eqn:HJ}`): analytical intended-domain opposing-current witness for the
  coupled Hamilton-Jacobi PDE system.
- Section 3.4: one-dimensional Newton Hamiltonian minimization and
  three-seed / warm-start angle initialization.

## Formalization Notes

- **Remark 2 numerator time argument (`arXiv:2607.03407v1`, Section 2.5, line 547)**: Choosing
  $dS = \Delta t \cdot s_{j,\max}(\theta, \mathbf{x}, T_j)\mathbf{e}_\theta$ yields the ratio sum
  $\sum_{i=1}^n p(i) s_{j,\max}(\theta, \mathbf{x}, T_j) / s_{i,\max}(\theta, \mathbf{x}, T_i)$,
  which is an exact positive multiple of the $j = 1$ objective (`hjObjective_index_scale`,
  `isLeast_hjObjective_zero_iff_index`). The printed $s_{j,\max}(\theta, \mathbf{x}, T_1)$
  numerator is refuted on genuine regular subcritical currents by `remark2_numeratorTypo_witness`.
-/

public section

open InnerProductSpace ProbabilityTheory

open Filter Set
open scoped InnerProductSpace

namespace Papers.arxiv_2607_03407

/-! ### 1. Deterministic single-model reduction -/

section DeterministicReduction

variable {n : ℕ}

/-- Deterministic single-model reduction when weight `1` is concentrated on model `i₀`. -/
theorem hjObjective_deterministic_eq {p : Fin n → ℝ}
    {vcAtX : Fin n → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ} (grad_u : EuclideanSpace ℝ (Fin 2))
    (i₀ : Fin n) (θ : ℝ) (hp_one : p i₀ = 1) (hp_zero : ∀ i, i ≠ i₀ → p i = 0)
    (hspd : 0 < maxGroundSpeed θ (vcAtX i₀) sMax) :
    hjObjective p vcAtX sMax grad_u i₀ θ =
      -⟪grad_u, maxGroundSpeed θ (vcAtX i₀) sMax • polarUnitVec θ⟫_ℝ + 1 := by
  rw [hjObjective_apply, Finset.sum_eq_single i₀
    (fun i _ hi ↦ by rw [hp_zero i hi, zero_mul]) (fun h ↦ absurd (Finset.mem_univ i₀) h),
    hp_one, one_mul, div_self hspd.ne']

/-- Under concentrated deterministic weights `p 0 = 1` and `p i = 0` for `i ≠ 0` with
`‖vcAtX 0‖ < sMax`, `IsLeast (hjObjective ... 0 '' Ico 0 (2 * Real.pi)) 0` holds iff `1` is the
greatest value of `θ ↦ ⟪grad_u, maxGroundSpeed θ (vcAtX 0) sMax • polarUnitVec θ⟫_ℝ` on
`Ico 0 (2 * Real.pi)`. -/
theorem hjHamiltonian_deterministic_eq_zero_iff [NeZero n] {p : Fin n → ℝ}
    {vcAtX : Fin n → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ} (grad_u : EuclideanSpace ℝ (Fin 2))
    (hp_one : p 0 = 1) (hp_zero : ∀ i, i ≠ 0 → p i = 0) (hvc : ‖vcAtX 0‖ < sMax) :
    IsLeast (hjObjective p vcAtX sMax grad_u 0 '' Ico 0 (2 * Real.pi)) 0 ↔
      IsGreatest ((fun θ ↦ ⟪grad_u, maxGroundSpeed θ (vcAtX 0) sMax • polarUnitVec θ⟫_ℝ) ''
        Ico 0 (2 * Real.pi)) 1 := by
  have hcongr : ∀ θ : ℝ, hjObjective p vcAtX sMax grad_u 0 θ =
      -⟪grad_u, maxGroundSpeed θ (vcAtX 0) sMax • polarUnitVec θ⟫_ℝ + 1 := fun θ ↦
    hjObjective_deterministic_eq grad_u 0 θ hp_one hp_zero (maxGroundSpeed_pos_of_norm_lt θ hvc)
  refine ⟨fun ⟨⟨θ_star, hθ_mem, hθ_eq⟩, hlb⟩ ↦
      ⟨⟨θ_star, hθ_mem, by rw [hcongr] at hθ_eq; linarith⟩, fun _ ⟨θ, hθ, h⟩ ↦ by
        subst h; have h0 := hlb ⟨θ, hθ, rfl⟩; rw [hcongr θ] at h0; linarith⟩,
    fun ⟨⟨θ_star, hθ_mem, hθ_eq⟩, hub⟩ ↦ ⟨⟨θ_star, hθ_mem, by rw [hcongr θ_star]; linarith⟩,
      fun _ ⟨θ, hθ, h⟩ ↦ by subst h; have h1 := hub ⟨θ, hθ, rfl⟩; rw [hcongr θ]; linarith⟩⟩

end DeterministicReduction

/-! ### 2. Reference-model index symmetry and printed numerator counterexample -/

section ReferenceIndexAndTypoWitness

variable {n : ℕ}

/-- Exact reference-model scaling law between indices `j` and `k` when `‖vcAtX k‖ < sMax`. -/
theorem hjObjective_index_scale (p : Fin n → ℝ) {vcAtX : Fin n → EuclideanSpace ℝ (Fin 2)}
    {sMax : ℝ} (grad_u : EuclideanSpace ℝ (Fin 2)) (j k : Fin n) (θ : ℝ)
    (hvc : ‖vcAtX k‖ < sMax) :
    hjObjective p vcAtX sMax grad_u j θ =
      (maxGroundSpeed θ (vcAtX j) sMax / maxGroundSpeed θ (vcAtX k) sMax) *
        hjObjective p vcAtX sMax grad_u k θ := by
  rw [hjObjective_eq_mul_inv_sum, hjObjective_eq_mul_inv_sum, ← mul_assoc,
    div_mul_cancel₀ _ (maxGroundSpeed_pos_of_norm_lt θ hvc).ne']

/-- Exact reference-model invariance of the Hamilton-Jacobi PDE and its minimizer set on
`Ico 0 (2 * Real.pi)` under `∀ i, ‖vcAtX i‖ < sMax`. -/
theorem isLeast_hjObjective_zero_iff_index (p : Fin n → ℝ)
    {vcAtX : Fin n → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ} (grad_u : EuclideanSpace ℝ (Fin 2))
    (j k : Fin n) (hvc : ∀ i, ‖vcAtX i‖ < sMax) :
    (IsLeast (hjObjective p vcAtX sMax grad_u j '' Ico 0 (2 * Real.pi)) 0 ↔
        IsLeast (hjObjective p vcAtX sMax grad_u k '' Ico 0 (2 * Real.pi)) 0) ∧
      {θ ∈ Ico 0 (2 * Real.pi) | hjObjective p vcAtX sMax grad_u j θ = 0} =
        {θ ∈ Ico 0 (2 * Real.pi) | hjObjective p vcAtX sMax grad_u k θ = 0} := by
  have hpos_scale : ∀ θ : ℝ,
      0 < maxGroundSpeed θ (vcAtX j) sMax / maxGroundSpeed θ (vcAtX k) sMax :=
    fun θ ↦ div_pos (maxGroundSpeed_pos_of_norm_lt θ (hvc j))
      (maxGroundSpeed_pos_of_norm_lt θ (hvc k))
  have hzero_iff : ∀ θ : ℝ,
      hjObjective p vcAtX sMax grad_u j θ = 0 ↔ hjObjective p vcAtX sMax grad_u k θ = 0 :=
    fun θ ↦ by
      rw [hjObjective_index_scale p grad_u j k θ (hvc k), mul_eq_zero]
      exact ⟨fun h ↦ h.resolve_left (hpos_scale θ).ne', Or.inr⟩
  have hnonneg_iff : ∀ θ : ℝ,
      0 ≤ hjObjective p vcAtX sMax grad_u j θ ↔ 0 ≤ hjObjective p vcAtX sMax grad_u k θ :=
    fun θ ↦ by
      rw [hjObjective_index_scale p grad_u j k θ (hvc k)]
      exact mul_nonneg_iff_of_pos_left (hpos_scale θ)
  refine ⟨?_, Set.ext fun θ ↦ and_congr_right fun _ ↦ hzero_iff θ⟩
  simp only [isLeast_hjObjective_Ico_zero_iff_forall]
  exact and_congr (forall_congr' hnonneg_iff)
    (exists_congr fun θ ↦ and_congr_right fun _ ↦ hzero_iff θ)

/-- Printed unindexed-numerator variant of the `j`-th reference-model objective, where the
gradient term uses `vcAtT j` while the ratio sum numerator uses `vc_j_at_T0`. -/
noncomputable def hjRemark2PrintedObj (p : Fin n → ℝ) (vcAtT : Fin n → EuclideanSpace ℝ (Fin 2))
    (vc_j_at_T0 : EuclideanSpace ℝ (Fin 2)) (sMax : ℝ) (grad_u : EuclideanSpace ℝ (Fin 2))
    (j : Fin n) (θ : ℝ) : ℝ :=
  -⟪grad_u, maxGroundSpeed θ (vcAtT j) sMax • polarUnitVec θ⟫_ℝ +
    ∑ i : Fin n, p i * (maxGroundSpeed θ vc_j_at_T0 sMax / maxGroundSpeed θ (vcAtT i) sMax)

/-- Definitional unfolding of `Papers.arxiv_2607_03407.hjRemark2PrintedObj`. -/
theorem hjRemark2PrintedObj_def (p : Fin n → ℝ) (vcAtT : Fin n → EuclideanSpace ℝ (Fin 2))
    (vc_j_at_T0 : EuclideanSpace ℝ (Fin 2)) (sMax : ℝ) (grad_u : EuclideanSpace ℝ (Fin 2))
    (j : Fin n) (θ : ℝ) :
    hjRemark2PrintedObj p vcAtT vc_j_at_T0 sMax grad_u j θ =
      -⟪grad_u, maxGroundSpeed θ (vcAtT j) sMax • polarUnitVec θ⟫_ℝ +
        ∑ i : Fin n,
          p i * (maxGroundSpeed θ vc_j_at_T0 sMax / maxGroundSpeed θ (vcAtT i) sMax) := by rfl

/-- Evaluation formula for `Papers.arxiv_2607_03407.hjRemark2PrintedObj`. -/
@[simp, grind =]
lemma hjRemark2PrintedObj_apply (p : Fin n → ℝ) (vcAtT : Fin n → EuclideanSpace ℝ (Fin 2))
    (vc_j_at_T0 : EuclideanSpace ℝ (Fin 2)) (sMax : ℝ) (grad_u : EuclideanSpace ℝ (Fin 2))
    (j : Fin n) (θ : ℝ) :
    hjRemark2PrintedObj p vcAtT vc_j_at_T0 sMax grad_u j θ =
      -⟪grad_u, maxGroundSpeed θ (vcAtT j) sMax • polarUnitVec θ⟫_ℝ +
        ∑ i : Fin n,
          p i * (maxGroundSpeed θ vc_j_at_T0 sMax / maxGroundSpeed θ (vcAtT i) sMax) := by rfl

private lemma abs_clamp_sub_le (a b : ℝ) :
    |max 0 (min (1 / 2) a) - max 0 (min (1 / 2) b)| ≤ |a - b| := by
  have hmin : |min (1 / 2) a - min (1 / 2) b| ≤ |a - b| := by
    rcases min_cases (1 / 2) a with ⟨ha1, _⟩ | ⟨ha1, _⟩ <;>
      rcases min_cases (1 / 2) b with ⟨hb1, _⟩ | ⟨hb1, _⟩ <;> rw [ha1, hb1] <;>
      exact abs_le.mpr ⟨by linarith [le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)],
        by linarith [le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)]⟩
  refine (?_ : |max 0 (min (1 / 2) a) - max 0 (min (1 / 2) b)| ≤
    |min (1 / 2) a - min (1 / 2) b|).trans hmin
  set u := min (1 / 2) a; set v := min (1 / 2) b
  rcases max_cases 0 u with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;>
    rcases max_cases 0 v with ⟨hv1, _⟩ | ⟨hv1, _⟩ <;> rw [hu1, hv1] <;>
    exact abs_le.mpr ⟨by linarith [le_abs_self (u - v), neg_le_abs (u - v), abs_nonneg (u - v)],
      by linarith [le_abs_self (u - v), neg_le_abs (u - v), abs_nonneg (u - v)]⟩

/-- Counterexample refuting the printed unindexed-numerator formula on genuine regular subcritical
time-dependent ensemble currents: for `n = 2`, `p = ![1 / 2, 1 / 2]`, `sMax = 2`, stationary first
current `(1, 0)`, and delayed second current `(max 0 (min (1 / 2) (t - 2 / 3)), 0)` along the
segment from `0` to `(2, 0)`, the exact arrival times satisfy `T 0 = 2 / 3 < T 1`, and `grad_u`
solving the index-`0` and repaired index-`1` Hamilton-Jacobi equations makes `hjRemark2PrintedObj`
strictly negative at `θ = 0`. -/
theorem remark2_numeratorTypo_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let sMax : ℝ := 2; let r : ℝ := 1; let K : ℝ := 1; let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let vc : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      ![fun _ _ ↦ WithLp.toLp 2 ![1, 0],
        fun _ t ↦ WithLp.toLp 2 ![max 0 (min (1 / 2) (t - 2 / 3)), 0]]
    let xS : EuclideanSpace ℝ (Fin 2) := 0
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let γ_star : UnitSpeedPath Ω := UnitSpeedPath.straight xS x (subset_univ _)
    let T : Fin 2 → ℝ := fun i ↦ timeDepTravelTime (vc i) sMax γ_star
    IsProbDist p ∧ IsEnsembleRegularOn Ω sMax r K vc ∧ T 0 < T 1 ∧
      ∃ grad_u : EuclideanSpace ℝ (Fin 2),
        IsLeast (hjObjective p (fun i ↦ vc i x (T i)) sMax grad_u 0 '' Ico 0 (2 * Real.pi)) 0 ∧
        IsLeast (hjObjective p (fun i ↦ vc i x (T i)) sMax grad_u 1 '' Ico 0 (2 * Real.pi)) 0 ∧
        hjRemark2PrintedObj p (fun i ↦ vc i x (T i)) (vc 1 x (T 0)) sMax grad_u 1 0 < 0 ∧
        ¬ IsLeast (hjRemark2PrintedObj p (fun i ↦ vc i x (T i)) (vc 1 x (T 0)) sMax grad_u 1 ''
            Ico 0 (2 * Real.pi)) 0 := by
  intro Ω sMax r K p vc xS x γ_star T
  have hp : IsProbDist p := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [p], by simp [p, Fin.sum_univ_two]; norm_num⟩
  have hclamp_bd : ∀ t : ℝ, 0 ≤ max 0 (min (1 / 2) (t - 2 / 3)) ∧
      max 0 (min (1 / 2) (t - 2 / 3)) ≤ 1 / 2 := fun t ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hreg1_half : IsCurrentRegularOn Ω sMax (1 / 2) K (vc 1) := isCurrentRegularOn_iff.mpr
    ⟨by norm_num [sMax], fun _ _ t ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), euclid2_norm_sq_eq]
        change (max 0 (min (1 / 2) (t - 2 / 3))) ^ 2 + 0 ^ 2 ≤ (1 / 2) ^ 2
        nlinarith [hclamp_bd t],
      fun _ ↦ continuousOn_const, fun y _ t₁ t₂ ↦ by
        have hnorm : ‖vc 1 y t₁ - vc 1 y t₂‖ =
            |max 0 (min (1 / 2) (t₁ - 2 / 3)) - max 0 (min (1 / 2) (t₂ - 2 / 3))| := by
          rw [← Real.norm_eq_abs, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), euclid2_norm_sq_eq]
          simp only [vc, Matrix.cons_val_one, PiLp.sub_apply, Matrix.cons_val_zero,
            Real.norm_eq_abs, sq_abs]; ring
        rw [hnorm, show K * |t₁ - t₂| = |(t₁ - 2 / 3) - (t₂ - 2 / 3)| by simp [K]]
        exact abs_clamp_sub_le _ _⟩
  have hreg0 : IsCurrentRegularOn Ω sMax r K (vc 0) := isCurrentRegularOn_iff.mpr
    ⟨by norm_num [r, sMax], fun _ _ _ ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num [r]), euclid2_norm_sq_eq]
        change (1 : ℝ) ^ 2 + 0 ^ 2 ≤ 1 ^ 2; norm_num,
      fun _ ↦ continuousOn_const, fun _ _ _ _ ↦ by
        simp only [vc, Matrix.cons_val_zero, sub_self, norm_zero]
        exact mul_nonneg (by norm_num [K]) (abs_nonneg _)⟩
  have hreg : IsEnsembleRegularOn Ω sMax r K vc := isEnsembleRegularOn_iff.mpr
    ⟨by norm_num [r, sMax], fun i ↦ by
      fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · exact hreg0
      · exact isCurrentRegularOn_iff.mpr ⟨by norm_num [r, sMax],
          fun y hy t ↦ (hreg1_half.norm_le hy t).trans (by norm_num [r]),
          hreg1_half.continuousOn, fun y hy t₁ t₂ ↦ hreg1_half.lipschitz hy t₁ t₂⟩⟩
  have hx_norm : ‖x - xS‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), euclid2_norm_sq_eq]
    change ((2 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2; norm_num
  have hdir_str : polarUnitVec (UnitSpeedPath.straightAngle xS x) = polarUnitVec 0 := by
    have hx_ne : x ≠ xS := fun h ↦ by rw [h, sub_self, norm_zero] at hx_norm; norm_num at hx_norm
    rw [UnitSpeedPath.polarUnitVec_straightAngle hx_ne, hx_norm]
    ext k; fin_cases k <;> simp [x, xS]
  have hspd_horiz : ∀ c : ℝ, 0 ≤ c → c < 2 →
      maxGroundSpeed 0 (WithLp.toLp 2 ![c, 0]) 2 = 2 + c ∧
        ∀ θ : ℝ, maxGroundSpeed θ (WithLp.toLp 2 ![c, 0]) 2 ≤ 2 + c := fun c hc0 hc2 ↦ by
    have hnorm_c : ‖WithLp.toLp 2 (![c, 0] : Fin 2 → ℝ)‖ = c := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hc0, euclid2_norm_sq_eq]; change c ^ 2 + 0 ^ 2 = c ^ 2; ring
    refine ⟨?_, fun θ ↦ by
      have hb := (maxGroundSpeed_bounds θ (sMax := 2) (by rwa [hnorm_c])).2; rwa [hnorm_c] at hb⟩
    rw [maxGroundSpeed_apply, euclid2_inner_eq, euclid2_inner_eq]
    simp only [polarUnitVec_apply, polarTanVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, neg_zero]
    rw [show (2 : ℝ) ^ 2 - 0 ^ 2 = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num)]; ring
  have hT0 : T 0 = 2 / 3 := by
    dsimp only [T]; rw [show vc 0 = fun _ _ ↦ WithLp.toLp 2 ![1, 0] from rfl,
      timeDepTravelTime_eq_indepTravelTime γ_star continuousOn_const (r := 1) (by norm_num [sMax])
        (fun y hy ↦ hreg0.norm_le hy 0), indepTravelTime_straight_eq, hx_norm,
      maxGroundSpeed_eq_of_polarUnitVec_eq _ _ hdir_str, (hspd_horiz 1 zero_le_one (by norm_num)).1]
    norm_num
  have hT1_ge : 4 / 5 ≤ T 1 := by
    have hbd := (timeDepTravelTime_bounds γ_star hreg1_half).1
    rw [UnitSpeedPath.straight_len, hx_norm] at hbd
    exact (by norm_num [sMax] : (4 / 5 : ℝ) ≤ 2 / (sMax + 1 / 2)).trans hbd
  set a : ℝ := max 0 (min (1 / 2) (T 1 - 2 / 3))
  have ha_pos : 0 < a := lt_max_of_lt_right (lt_min (by norm_num) (by linarith))
  have ha_le : a ≤ 1 / 2 := (hclamp_bd (T 1)).2
  set g₀ : ℝ := (1 / 2) * ((3 : ℝ)⁻¹ + (2 + a)⁻¹)
  let grad_u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![g₀, 0]
  have hvc_lt : ∀ i : Fin 2, ‖vc i x (T i)‖ < sMax :=
    fun i ↦ ((hreg.member i).norm_le (mem_univ x) (T i)).trans_lt hreg.lt
  have hvc0_T : vc 0 x (T 0) = WithLp.toLp 2 ![1, 0] := rfl
  have hvc1_T : vc 1 x (T 1) = WithLp.toLp 2 ![a, 0] := rfl
  have hvc1_T0 : vc 1 x (T 0) = WithLp.toLp 2 ![0, 0] := by simp [vc, hT0]
  have hleast0 : IsLeast
      (hjObjective p (fun i ↦ vc i x (T i)) sMax grad_u 0 '' Ico 0 (2 * Real.pi)) 0 := by
    rw [isLeast_hjObjective_Ico_zero_iff_forall]
    refine ⟨fun θ ↦ ?_, 0, ⟨le_rfl, by linarith [Real.pi_pos]⟩, ?_⟩
    · have hs0_pos := maxGroundSpeed_pos_of_norm_lt θ (hvc_lt 0)
      have hs0_le : maxGroundSpeed θ (vc 0 x (T 0)) sMax ≤ 3 := by
        have h := (hspd_horiz 1 zero_le_one (by norm_num)).2 θ; rw [hvc0_T]; linarith
      have hs1_pos := maxGroundSpeed_pos_of_norm_lt θ (hvc_lt 1)
      have hs1_le : maxGroundSpeed θ (vc 1 x (T 1)) sMax ≤ 2 + a := by
        rw [hvc1_T]; exact (hspd_horiz a ha_pos.le (by linarith)).2 θ
      have hcos : ⟪grad_u, polarUnitVec θ⟫_ℝ ≤ g₀ := by
        rw [euclid2_inner_eq]; simp only [grad_u, polarUnitVec_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, zero_mul, add_zero]
        nlinarith [Real.cos_le_one θ, show 0 < g₀ by positivity]
      have hinv0 := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 3) hs0_pos).mpr hs0_le
      have hinv1 := (inv_le_inv₀ (by positivity : 0 < 2 + a) hs1_pos).mpr hs1_le
      rw [hjObjective_eq_mul_inv_sum, Fin.sum_univ_two]
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact mul_nonneg hs0_pos.le (by dsimp only [g₀] at hcos; linarith)
    · rw [hjObjective_apply, Fin.sum_univ_two, hvc0_T, hvc1_T, inner_smul_right, euclid2_inner_eq]
      simp only [grad_u, polarUnitVec_apply, p, sMax, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_zero, Real.sin_zero, mul_one, zero_mul, add_zero,
        (hspd_horiz 1 zero_le_one (by norm_num)).1, (hspd_horiz a ha_pos.le (by linarith)).1]
      dsimp only [g₀]; field_simp [show (2 + a : ℝ) ≠ 0 by positivity]; ring
  have hprinted_neg :
      hjRemark2PrintedObj p (fun i ↦ vc i x (T i)) (vc 1 x (T 0)) sMax grad_u 1 0 < 0 := by
    have hval : hjRemark2PrintedObj p (fun i ↦ vc i x (T i)) (vc 1 x (T 0)) sMax grad_u 1 0 =
        -a * g₀ := by
      rw [hjRemark2PrintedObj_apply, Fin.sum_univ_two, hvc0_T, hvc1_T, hvc1_T0, inner_smul_right,
        euclid2_inner_eq]
      simp only [grad_u, polarUnitVec_apply, p, sMax, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_zero, Real.sin_zero, mul_one, zero_mul, add_zero,
        (hspd_horiz 0 le_rfl (by norm_num)).1, (hspd_horiz 1 zero_le_one (by norm_num)).1,
        (hspd_horiz a ha_pos.le (by linarith)).1]
      dsimp only [g₀]; field_simp [show (2 + a : ℝ) ≠ 0 by positivity]; ring
    rw [hval]; nlinarith [show 0 < g₀ by positivity]
  exact ⟨hp, hreg, by linarith, grad_u, hleast0,
    ((isLeast_hjObjective_zero_iff_index p grad_u 1 0 hvc_lt).1).mpr hleast0, hprinted_neg,
    fun hbad ↦ by linarith [hbad.2 ⟨0, ⟨le_rfl, by linarith [Real.pi_pos]⟩, rfl⟩]⟩

end ReferenceIndexAndTypoWitness

/-! ### 3. 1D Newton minimization and three-seed / warm-start initialization -/

section HamiltonianMinimization

variable {n : ℕ}

/-- One-dimensional Newton minimization update `θ - ψ'(θ) / ψ''(θ)` applied to
`ψ = hjObjective p vcAtX sMax grad_u j`. -/
noncomputable def hjNewtonStep (p : Fin n → ℝ) (vcAtX : Fin n → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (grad_u : EuclideanSpace ℝ (Fin 2)) (j : Fin n) (θ : ℝ) : ℝ :=
  Optimization.newtonLineSearchStep (hjObjective p vcAtX sMax grad_u j) θ

/-- Definitional unfolding of `Papers.arxiv_2607_03407.hjNewtonStep`. -/
theorem hjNewtonStep_def (p : Fin n → ℝ) (vcAtX : Fin n → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (grad_u : EuclideanSpace ℝ (Fin 2)) (j : Fin n) (θ : ℝ) :
    hjNewtonStep p vcAtX sMax grad_u j θ =
      Optimization.newtonLineSearchStep (hjObjective p vcAtX sMax grad_u j) θ := by rfl

/-- Evaluation formula for `Papers.arxiv_2607_03407.hjNewtonStep`. -/
@[simp, grind =]
lemma hjNewtonStep_apply (p : Fin n → ℝ) (vcAtX : Fin n → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (grad_u : EuclideanSpace ℝ (Fin 2)) (j : Fin n) (θ : ℝ) :
    hjNewtonStep p vcAtX sMax grad_u j θ =
      Optimization.newtonLineSearchStep (hjObjective p vcAtX sMax grad_u j) θ := by rfl

/-- Representation of `hjNewtonStep` via `Optimization.newtonStep1D`. -/
theorem hjNewtonStep_eq_newtonStep1D (p : Fin n → ℝ) (vcAtX : Fin n → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (grad_u : EuclideanSpace ℝ (Fin 2)) (j : Fin n) (θ : ℝ) :
    hjNewtonStep p vcAtX sMax grad_u j θ =
      Optimization.newtonStep1D (deriv (hjObjective p vcAtX sMax grad_u j))
        (deriv (deriv (hjObjective p vcAtX sMax grad_u j))) θ := by rfl

/-- Any local minimizer `θ_star` of `hjObjective` is a critical fixed point of `hjNewtonStep`. -/
theorem hjNewtonStep_of_isLocalMin {p : Fin n → ℝ} {vcAtX : Fin n → EuclideanSpace ℝ (Fin 2)}
    {sMax : ℝ} {grad_u : EuclideanSpace ℝ (Fin 2)} {j : Fin n} {θ_star : ℝ}
    (hmin : IsLocalMin (hjObjective p vcAtX sMax grad_u j) θ_star) :
    deriv (hjObjective p vcAtX sMax grad_u j) θ_star = 0 ∧
      hjNewtonStep p vcAtX sMax grad_u j θ_star = θ_star := by
  rw [hjNewtonStep_eq_newtonStep1D]
  exact ⟨hmin.deriv_eq_zero, Optimization.newtonStep1D_of_eq_zero hmin.deriv_eq_zero⟩

/-- Fixed-point characterization of `hjNewtonStep` under strict positive second derivative. -/
theorem hjNewtonStep_eq_self_iff {p : Fin n → ℝ} {vcAtX : Fin n → EuclideanSpace ℝ (Fin 2)}
    {sMax : ℝ} {grad_u : EuclideanSpace ℝ (Fin 2)} {j : Fin n} {θ : ℝ}
    (hcurv : 0 < deriv (deriv (hjObjective p vcAtX sMax grad_u j)) θ) :
    hjNewtonStep p vcAtX sMax grad_u j θ = θ ↔
      deriv (hjObjective p vcAtX sMax grad_u j) θ = 0 := by
  rw [hjNewtonStep_eq_newtonStep1D]; exact Optimization.newtonStep1D_eq_self_iff hcurv.ne'

/-- First-iteration three-seed angle tuple `![π / 2, π, 3 * π / 2]` on `[0, 2π)`. -/
noncomputable def hjInitialSeeds : Fin 3 → ℝ := ![Real.pi / 2, Real.pi, 3 * Real.pi / 2]

/-- Definitional unfolding of `Papers.arxiv_2607_03407.hjInitialSeeds`. -/
theorem hjInitialSeeds_def : hjInitialSeeds = ![Real.pi / 2, Real.pi, 3 * Real.pi / 2] := by rfl

/-- Coordinate evaluation of `Papers.arxiv_2607_03407.hjInitialSeeds`. -/
@[simp, grind =]
lemma hjInitialSeeds_apply (k : Fin 3) :
    hjInitialSeeds k = ![Real.pi / 2, Real.pi, 3 * Real.pi / 2] k := by rfl

/-- Warm-start three-seed angle tuple `![π / 2, θ_prev, 3 * π / 2]`. -/
noncomputable def hjWarmStartSeeds (θ_prev : ℝ) : Fin 3 → ℝ :=
  ![Real.pi / 2, θ_prev, 3 * Real.pi / 2]

/-- Definitional unfolding of `Papers.arxiv_2607_03407.hjWarmStartSeeds`. -/
theorem hjWarmStartSeeds_def (θ_prev : ℝ) :
    hjWarmStartSeeds θ_prev = ![Real.pi / 2, θ_prev, 3 * Real.pi / 2] := by rfl

/-- Coordinate evaluation of `Papers.arxiv_2607_03407.hjWarmStartSeeds`. -/
@[simp, grind =]
lemma hjWarmStartSeeds_apply (θ_prev : ℝ) (k : Fin 3) :
    hjWarmStartSeeds θ_prev k = ![Real.pi / 2, θ_prev, 3 * Real.pi / 2] k := by rfl

/-- Setting `θ_prev = Real.pi` in `hjWarmStartSeeds` recovers `hjInitialSeeds`. -/
@[simp, grind =]
theorem hjWarmStartSeeds_pi : hjWarmStartSeeds Real.pi = hjInitialSeeds := by rfl

/-- Every seed in `Papers.arxiv_2607_03407.hjInitialSeeds` belongs to `Ico 0 (2 * Real.pi)`. -/
theorem hjInitialSeeds_mem_Ico (k : Fin 3) : hjInitialSeeds k ∈ Ico 0 (2 * Real.pi) := by
  fin_cases k <;> simp only [hjInitialSeeds_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Nat.succ_eq_add_one,
    Nat.reduceAdd, Matrix.tail_cons, Matrix.head_cons, mem_Ico] <;>
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Whenever `θ_prev ∈ Ico 0 (2 * Real.pi)`, every seed in `hjWarmStartSeeds θ_prev` belongs to
`Ico 0 (2 * Real.pi)`. -/
theorem hjWarmStartSeeds_mem_Ico {θ_prev : ℝ} (hθ : θ_prev ∈ Ico 0 (2 * Real.pi)) (k : Fin 3) :
    hjWarmStartSeeds θ_prev k ∈ Ico 0 (2 * Real.pi) := by
  fin_cases k
  · exact hjInitialSeeds_mem_Ico 0
  · simpa only [hjWarmStartSeeds_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      using hθ
  · exact hjInitialSeeds_mem_Ico 2

/-- Selector returning a seed among `seeds 0`, `seeds 1`, `seeds 2` minimizing `ψ : ℝ → ℝ`. -/
noncomputable def selectBestSeed (ψ : ℝ → ℝ) (seeds : Fin 3 → ℝ) : ℝ :=
  let s01 := if ψ (seeds 0) ≤ ψ (seeds 1) then seeds 0 else seeds 1
  if ψ s01 ≤ ψ (seeds 2) then s01 else seeds 2

/-- Definitional unfolding of `Papers.arxiv_2607_03407.selectBestSeed`. -/
theorem selectBestSeed_def (ψ : ℝ → ℝ) (seeds : Fin 3 → ℝ) :
    selectBestSeed ψ seeds = (let s01 := if ψ (seeds 0) ≤ ψ (seeds 1) then seeds 0 else seeds 1
      if ψ s01 ≤ ψ (seeds 2) then s01 else seeds 2) := by rfl

/-- Evaluation formula for `Papers.arxiv_2607_03407.selectBestSeed`. -/
@[simp, grind =]
lemma selectBestSeed_apply (ψ : ℝ → ℝ) (seeds : Fin 3 → ℝ) :
    selectBestSeed ψ seeds = (let s01 := if ψ (seeds 0) ≤ ψ (seeds 1) then seeds 0 else seeds 1
      if ψ s01 ≤ ψ (seeds 2) then s01 else seeds 2) := by rfl

/-- `selectBestSeed ψ seeds` achieves an objective value at most `ψ (seeds k)` for every `k`. -/
theorem apply_selectBestSeed_le (ψ : ℝ → ℝ) (seeds : Fin 3 → ℝ) (k : Fin 3) :
    ψ (selectBestSeed ψ seeds) ≤ ψ (seeds k) := by
  rw [selectBestSeed_def]; dsimp only
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> split_ifs <;> linarith

/-- `selectBestSeed ψ seeds` always equals one of the three candidate seeds. -/
theorem selectBestSeed_mem_range (ψ : ℝ → ℝ) (seeds : Fin 3 → ℝ) :
    ∃ k : Fin 3, selectBestSeed ψ seeds = seeds k := by
  rw [selectBestSeed_def]; dsimp only
  split_ifs
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

end HamiltonianMinimization

/-! ### 4. Concrete intended-domain joint witness for the Hamilton-Jacobi system -/

section JointWitness

private lemma opposing_current_straight_travel (y : EuclideanSpace ℝ (Fin 2)) :
    indepTravelTime (fun _ ↦ WithLp.toLp 2 ![1, 0]) 2
        (UnitSpeedPath.straight 0 y (subset_univ _)) =
      (Real.sqrt (4 * y 0 ^ 2 + 3 * y 1 ^ 2) - y 0) / 3 ∧
    indepTravelTime (fun _ ↦ WithLp.toLp 2 ![-1, 0]) 2
        (UnitSpeedPath.straight 0 y (subset_univ _)) =
      (Real.sqrt (4 * y 0 ^ 2 + 3 * y 1 ^ 2) + y 0) / 3 := by
  by_cases hy : y = 0
  · subst hy; simp [indepTravelTime_straight_self]
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hy_sq : y 0 ^ 2 + y 1 ^ 2 = ‖y‖ ^ 2 := (euclid2_norm_sq_eq y).symm
    have hdir : polarUnitVec (UnitSpeedPath.straightAngle 0 y) = ‖y‖⁻¹ • y := by
      simpa using UnitSpeedPath.polarUnitVec_straightAngle (x₀ := 0) (x₁ := y) hy
    have hperp : polarTanVec (UnitSpeedPath.straightAngle 0 y) =
        WithLp.toLp 2 ![-(‖y‖⁻¹ * y 1), ‖y‖⁻¹ * y 0] := by
      have h0 : Real.cos (UnitSpeedPath.straightAngle 0 y) = ‖y‖⁻¹ * y 0 := by
        simpa [polarUnitVec_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hdir
      have h1 : Real.sin (UnitSpeedPath.straightAngle 0 y) = ‖y‖⁻¹ * y 1 := by
        simpa [polarUnitVec_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hdir
      ext k; fin_cases k <;> simp [polarTanVec_apply, h0, h1]
    set S : ℝ := Real.sqrt (4 * y 0 ^ 2 + 3 * y 1 ^ 2)
    have hS_sq : S ^ 2 = 4 * y 0 ^ 2 + 3 * y 1 ^ 2 := Real.sq_sqrt (by positivity)
    have hprod : (S + y 0) * (S - y 0) = 3 * ‖y‖ ^ 2 := by
      calc (S + y 0) * (S - y 0) = S ^ 2 - y 0 ^ 2 := by ring
        _ = 3 * (y 0 ^ 2 + y 1 ^ 2) := by rw [hS_sq]; ring
        _ = 3 * ‖y‖ ^ 2 := by rw [hy_sq]
    have hrad_eq : Real.sqrt (2 ^ 2 - (‖y‖⁻¹ * y 1) ^ 2) = S / ‖y‖ := by
      have h1 : (2 : ℝ) ^ 2 - (‖y‖⁻¹ * y 1) ^ 2 = (S / ‖y‖) ^ 2 := by
        rw [div_pow, hS_sq]; field_simp [hy_pos.ne']; linarith [hy_sq]
      rw [h1, Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hy_pos.le)]
    have hS_gt : |y 0| < S := by
      rw [← sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, hS_sq]
      have hpos3 : 0 < 3 * (y 0 ^ 2 + y 1 ^ 2) := by rw [hy_sq]; positivity
      linarith
    have hspd : ∀ c : ℝ, c ^ 2 = 1 →
        maxGroundSpeed (UnitSpeedPath.straightAngle 0 y) (WithLp.toLp 2 ![c, 0]) 2 =
          (S + c * y 0) / ‖y‖ := fun c hc ↦ by
      rw [maxGroundSpeed_apply, hdir, hperp, euclid2_inner_eq, euclid2_inner_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply, smul_eq_mul,
        zero_mul, add_zero]
      rw [show (c * -(‖y‖⁻¹ * y 1)) ^ 2 = (‖y‖⁻¹ * y 1) ^ 2 * c ^ 2 by ring, hc, mul_one, hrad_eq]
      field_simp [hy_pos.ne']; ring
    have hSp_pos : 0 < S + y 0 := by linarith [(abs_lt.mp hS_gt).1]
    have hSm_pos : 0 < S - y 0 := by linarith [(abs_lt.mp hS_gt).2]
    exact ⟨by rw [indepTravelTime_straight_eq, sub_zero, hspd 1 (by norm_num), one_mul]
              field_simp [hy_pos.ne', hSp_pos.ne']; linarith [hprod],
      by rw [indepTravelTime_straight_eq, sub_zero, hspd (-1) (by norm_num), neg_one_mul,
              ← sub_eq_add_neg]
         field_simp [hy_pos.ne', hSm_pos.ne']; linarith [hprod]⟩

/-- Intended-domain joint witness on the heterogeneous subcritical constant-current ensemble
`v₀ = ![(1, 0), (-1, 0)]` with `sMax = 2` and `p = ![1 / 2, 1 / 2]` on `ℝ²`: derives closed-form
formulas `T 0 y = (√(4 y_0^2 + 3 y_1^2) - y_0) / 3`, `T 1 y = (√(4 y_0^2 + 3 y_1^2) + y_0) / 3`,
and `minMeanReachabilityTimeIndep ℝ² p vc₀ 2 0 y = √(4 y_0^2 + 3 y_1^2) / 3`, proves their exact
gradients at `x = (2, 0)`, and instantiates every conclusion of `hamiltonJacobi_system_indep`. -/
theorem witness_hamiltonJacobi_system_indep :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let sMax : ℝ := 2
    let v₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]]
    let vc₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i _ ↦ v₀ i
    let xS : EuclideanSpace ℝ (Fin 2) := 0
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let T : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      ![fun y ↦ (Real.sqrt (4 * y 0 ^ 2 + 3 * y 1 ^ 2) - y 0) / 3,
        fun y ↦ (Real.sqrt (4 * y 0 ^ 2 + 3 * y 1 ^ 2) + y 0) / 3]
    let grad_u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 3, 0]
    let grad_T : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1 / 3, 0], WithLp.toLp 2 ![1, 0]]
    IsProbDist p ∧ v₀ 0 ≠ v₀ 1 ∧ T 0 x = 2 / 3 ∧ T 1 x = 2 ∧
      (∀ y : EuclideanSpace ℝ (Fin 2),
        minMeanReachabilityTimeIndep Ω p vc₀ sMax xS y =
          Real.sqrt (4 * y 0 ^ 2 + 3 * y 1 ^ 2) / 3) ∧
      HasGradientAt (minMeanReachabilityTimeIndep Ω p vc₀ sMax xS) grad_u x ∧
      (∀ i : Fin 2, HasGradientAt (T i) (grad_T i) x) ∧
      hjObjective p (fun i ↦ vc₀ i x) sMax grad_u 0 0 = 0 ∧
      IsLeast (hjObjective p (fun i ↦ vc₀ i x) sMax grad_u 0 '' Ico 0 (2 * Real.pi)) 0 ∧
      hjHamiltonian p (fun i ↦ vc₀ i x) sMax grad_u 0 = 0 ∧
      (∀ i : Fin 2, ⟪grad_T i, maxGroundSpeed 0 (vc₀ i x) sMax • polarUnitVec 0⟫_ℝ = 1) ∧
      minMeanReachabilityTimeIndep Ω p vc₀ sMax xS xS = 0 := by
  intro Ω p sMax v₀ vc₀ xS x T grad_u grad_T
  have hp : IsProbDist p := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [p], by simp [p, Fin.sum_univ_two]; norm_num⟩
  have hv_ne : v₀ 0 ≠ v₀ 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [v₀] at h0
  have hv_bound : ∀ i : Fin 2, ‖v₀ i‖ ≤ 1 := fun i ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, euclid2_norm_sq_eq]; fin_cases i <;> simp [v₀]
  have hv_lt : ∀ i : Fin 2, ‖v₀ i‖ < sMax := fun i ↦ (hv_bound i).trans_lt (by norm_num [sMax])
  have hT_straight : ∀ (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
      indepTravelTime (vc₀ i) sMax (UnitSpeedPath.straight xS y (subset_univ _)) = T i y :=
    fun i y ↦ by
      fin_cases i
      · exact (opposing_current_straight_travel y).1
      · exact (opposing_current_straight_travel y).2
  have hu_eq : ∀ y : EuclideanSpace ℝ (Fin 2), minMeanReachabilityTimeIndep Ω p vc₀ sMax xS y =
      Real.sqrt (4 * y 0 ^ 2 + 3 * y 1 ^ 2) / 3 := fun y ↦ by
    rw [minMeanReachabilityTimeIndep_constant_eq_straight hp hv_lt (subset_univ _),
      indepMeanReachabilityTime_def, Fin.sum_univ_two, hT_straight 0 y, hT_straight 1 y]
    simp only [p, T, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hsqrt16 : Real.sqrt (4 * (2 : ℝ) ^ 2 + 3 * (0 : ℝ) ^ 2) = 4 := by
    rw [show (4 : ℝ) * 2 ^ 2 + 3 * 0 ^ 2 = 4 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  have hT0_x : T 0 x = 2 / 3 := by
    change (Real.sqrt (4 * (2 : ℝ) ^ 2 + 3 * (0 : ℝ) ^ 2) - 2) / 3 = 2 / 3; rw [hsqrt16]; norm_num
  have hT1_x : T 1 x = 2 := by
    change (Real.sqrt (4 * (2 : ℝ) ^ 2 + 3 * (0 : ℝ) ^ 2) + 2) / 3 = 2; rw [hsqrt16]; norm_num
  let b₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hf0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (innerSL ℝ b₀) x :=
    (innerSL ℝ b₀).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      change y 0 = ⟪b₀, y⟫_ℝ; rw [euclid2_inner_eq]; simp [b₀])
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) (innerSL ℝ b₁) x :=
    (innerSL ℝ b₁).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      change y 1 = ⟪b₁, y⟫_ℝ; rw [euclid2_inner_eq]; simp [b₁])
  have hfQ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 4 * y 0 ^ 2 + 3 * y 1 ^ 2)
      ((16 : ℝ) • innerSL ℝ b₀) x :=
    (((hf0.pow 2).const_mul (4 : ℝ)).add ((hf1.pow 2).const_mul (3 : ℝ))).congr_fderiv
      (by ext w; simp [x, b₀, b₁, innerSL_apply_apply, euclid2_inner_eq]; ring)
  have hfS : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (4 * y 0 ^ 2 + 3 * y 1 ^ 2))
      ((2 : ℝ) • innerSL ℝ b₀) x :=
    (hfQ.sqrt (by simp [x])).congr_fderiv (by
      ext w
      change (1 / (2 * Real.sqrt (4 * (2 : ℝ) ^ 2 + 3 * (0 : ℝ) ^ 2))) * (16 * ⟪b₀, w⟫_ℝ) =
        2 * ⟪b₀, w⟫_ℝ; rw [hsqrt16]; ring)
  have hu_grad : HasGradientAt (minMeanReachabilityTimeIndep Ω p vc₀ sMax xS) grad_u x := by
    rw [hasGradientAt_iff_hasFDerivAt, show minMeanReachabilityTimeIndep Ω p vc₀ sMax xS =
        fun y ↦ (1 / 3 : ℝ) * Real.sqrt (4 * y 0 ^ 2 + 3 * y 1 ^ 2) from
      funext fun y ↦ by rw [hu_eq y]; ring]
    exact (hfS.const_mul (1 / 3 : ℝ)).congr_fderiv (by
      ext w; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, euclid2_inner_eq,
        grad_u, b₀]; ring)
  have hT_grad : ∀ i : Fin 2, HasGradientAt (T i) (grad_T i) x := fun i ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    fin_cases i
    · change HasFDerivAt (fun y ↦ (Real.sqrt (4 * y 0 ^ 2 + 3 * y 1 ^ 2) - y 0) / 3) _ x
      rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (Real.sqrt (4 * y 0 ^ 2 + 3 * y 1 ^ 2) - y 0) / 3) =
        fun y ↦ (1 / 3 : ℝ) * (Real.sqrt (4 * y 0 ^ 2 + 3 * y 1 ^ 2) - y 0) from
          funext fun _ ↦ by ring]
      exact ((hfS.sub hf0).const_mul (1 / 3 : ℝ)).congr_fderiv (by
        ext w; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, euclid2_inner_eq,
          grad_T, b₀]; ring)
    · change HasFDerivAt (fun y ↦ (Real.sqrt (4 * y 0 ^ 2 + 3 * y 1 ^ 2) + y 0) / 3) _ x
      rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (Real.sqrt (4 * y 0 ^ 2 + 3 * y 1 ^ 2) + y 0) / 3) =
        fun y ↦ (1 / 3 : ℝ) * (Real.sqrt (4 * y 0 ^ 2 + 3 * y 1 ^ 2) + y 0) from
          funext fun _ ↦ by ring]
      exact ((hfS.add hf0).const_mul (1 / 3 : ℝ)).congr_fderiv (by
        ext w; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, euclid2_inner_eq,
          grad_T, b₀]; ring)
  let γ_star : UnitSpeedPath Ω :=
    { len := 2, len_nonneg := by norm_num, curve := fun s ↦ s • polarUnitVec 0, angle := fun _ ↦ 0
      continuousOn_curve := (continuous_id.smul continuous_const).continuousOn
      mem_domain := fun _ _ ↦ mem_univ _, breaks := ∅
      hasDerivAt_off_breaks := fun s _ ↦ by
        simpa only [one_smul] using (hasDerivAt_id' s).smul_const (polarUnitVec 0)
      continuousAt_angle_off_breaks := fun _ _ ↦ continuousAt_const }
  have hspd_v0 : maxGroundSpeed 0 (v₀ 0) sMax = 3 ∧ maxGroundSpeed 0 (v₀ 1) sMax = 1 := by
    have h2sq : Real.sqrt (sMax ^ 2 - 0 ^ 2) = 2 := by
      rw [show sMax ^ 2 - (0 : ℝ) ^ 2 = 2 ^ 2 by norm_num [sMax], Real.sqrt_sq (by norm_num)]
    constructor <;>
      · rw [maxGroundSpeed_apply, euclid2_inner_eq, euclid2_inner_eq]
        simp only [v₀, polarUnitVec_apply, polarTanVec_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, neg_zero]
        rw [h2sq]; norm_num
  have hT_take : ∀ (i : Fin 2) (s : ℝ) (hs : s ∈ Icc 0 γ_star.len),
      indepTravelTime (vc₀ i) sMax (γ_star.take s hs.1 hs.2) = T i (γ_star.curve s) :=
    fun i s hs ↦ by
      rw [indepTravelTime_take]
      change (∫ _ in (0 : ℝ)..s, (maxGroundSpeed 0 (v₀ i) sMax)⁻¹) = T i (s • polarUnitVec 0)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      have hsq_s : Real.sqrt (4 * s ^ 2 + 3 * (0 : ℝ) ^ 2) = 2 * s := by
        rw [show 4 * s ^ 2 + 3 * (0 : ℝ) ^ 2 = (2 * s) ^ 2 by ring,
          Real.sqrt_sq (by linarith [hs.1])]
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, T, Matrix.cons_val_zero, Matrix.cons_val_one,
          PiLp.smul_apply, polarUnitVec_apply, smul_eq_mul, Real.cos_zero, Real.sin_zero,
          mul_one, mul_zero, hspd_v0.1, hspd_v0.2, hsq_s] <;> ring
  have hγ_end : γ_star.curve γ_star.len = x := by ext k; fin_cases k <;> simp [γ_star, x]
  have hT_end : ∀ i : Fin 2, T i x = indepTravelTime (vc₀ i) sMax γ_star := fun i ↦ by
    rw [← hγ_end, ← hT_take i γ_star.len ⟨by norm_num [γ_star], le_rfl⟩, indepTravelTime_take,
      indepTravelTime_def]
  have hγ_opt : indepMeanReachabilityTime p vc₀ sMax γ_star =
      minMeanReachabilityTimeIndep Ω p vc₀ sMax xS x := by
    rw [indepMeanReachabilityTime_def, Fin.sum_univ_two, ← hT_end 0, ← hT_end 1, hT0_x, hT1_x,
      hu_eq x]
    change (1 / 2 : ℝ) * (2 / 3) + (1 / 2) * 2 =
      Real.sqrt (4 * (2 : ℝ) ^ 2 + 3 * (0 : ℝ) ^ 2) / 3; rw [hsqrt16]; norm_num
  have hsys := hamiltonJacobi_system_indep (r := 1) hp (fun _ ↦ continuousOn_const)
    (by norm_num [sMax]) (fun i _ _ ↦ hv_bound i) (mem_univ xS) Filter.univ_mem hu_grad
    γ_star (by simp [γ_star, xS]) hγ_end (by norm_num [γ_star]) hγ_opt
    (θ_star := 0) ⟨le_rfl, by linarith [Real.pi_pos]⟩ tendsto_const_nhds hT_end
    (fun i ↦ Eventually.of_forall fun s hs ↦ (hT_take i s hs).symm) hT_grad
  exact ⟨hp, hv_ne, hT0_x, hT1_x, hu_eq, hu_grad, hT_grad,
    hsys.1, hsys.2.1, hsys.2.2.1, hsys.2.2.2.1, hsys.2.2.2.2.1⟩

end JointWitness

end Papers.arxiv_2607_03407
