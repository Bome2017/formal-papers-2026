module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2603_11092.NegativeRefraction.EllipsoidExistence
public import Papers.arxiv_2603_11092.NegativeRefraction.HemisphereChart
public import Papers.arxiv_2603_11092.NegativeRefraction.HyperboloidExistence

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Intended-Domain Spherical-Cap Benchmarks on `S² = UnitSphere 3`

Verifies joint satisfiability of all hypotheses of the weak-solution existence theorems on
non-degenerate spherical caps on `S² = UnitSphere 3`:

* `benchmark_hyperboloid_weakSolution_s2`: joint satisfiability and solutions for
  `exists_discrete_hyperboloid_weakSolution` (`l = 2`) and `exists_hyperboloid_weakSolution`.
* `benchmark_ellipsoid_weakSolution_s2`: joint satisfiability and solutions for
  `exists_discrete_ellipsoid_weakSolution` (`l = 2`) and `exists_ellipsoid_weakSolution`.

## Source correspondence

Supports Sections 3.4–3.5 and 4.4–4.5 of `manuscript.tex` (`arXiv:2603.11092v1`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Matrix Pointwise Topology

noncomputable section

namespace Papers.arxiv_2603_11092

/-! ### 1. Spherical-Cap Helpers on `UnitSphere n` -/

/-- Coordinates of the upper-hemisphere north pole `upperSphereUnit 0 : UnitSphere 3`. -/
lemma northPole_coe :
    (upperSphereUnit (0 : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 3)) = liftVec 0 1 := by
  rw [upperSphereUnit_coe_of_le (by simp [dotProduct])]; simp [upperSphereLift_def]

/-- Inner product with the north pole `upperSphereUnit 0` extracts the vertical coordinate. -/
lemma inner_northPole_eq (u : UnitSphere 3) :
    ⟪(u : EuclideanSpace ℝ (Fin 3)), (upperSphereUnit (0 : Fin 2 → ℝ) :
      EuclideanSpace ℝ (Fin 3))⟫_ℝ = (u : EuclideanSpace ℝ (Fin 3)) 2 := by
  rw [northPole_coe, PiLp.inner_apply, Fin.sum_univ_three]
  have h0 : (liftVec (0 : Fin 2 → ℝ) 1) 0 = 0 := liftVec_castSucc 0 1 0
  have h1 : (liftVec (0 : Fin 2 → ℝ) 1) 1 = 0 := liftVec_castSucc 0 1 1
  have h2 : (liftVec (0 : Fin 2 → ℝ) 1) 2 = 1 := liftVec_last 0 1
  change (liftVec (0 : Fin 2 → ℝ) 1).ofLp 0 * (u : EuclideanSpace ℝ (Fin 3)).ofLp 0 +
      (liftVec (0 : Fin 2 → ℝ) 1).ofLp 1 * (u : EuclideanSpace ℝ (Fin 3)).ofLp 1 +
      (liftVec (0 : Fin 2 → ℝ) 1).ofLp 2 * (u : EuclideanSpace ℝ (Fin 3)).ofLp 2 =
    (u : EuclideanSpace ℝ (Fin 3)) 2
  rw [show (liftVec (0 : Fin 2 → ℝ) 1).ofLp 0 = 0 from h0,
    show (liftVec (0 : Fin 2 → ℝ) 1).ofLp 1 = 0 from h1,
    show (liftVec (0 : Fin 2 → ℝ) 1).ofLp 2 = 1 from h2]
  ring

/-- Squared Euclidean coordinates sum to `1` on `UnitSphere 3`. -/
lemma sphere3_sq_sum (u : UnitSphere 3) :
    ((u : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 + ((u : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 +
      ((u : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 = 1 := by
  have h := real_inner_self_eq_norm_sq (u : EuclideanSpace ℝ (Fin 3))
  rw [norm_eq_of_mem_sphere u, one_pow, PiLp.inner_apply, Fin.sum_univ_three] at h
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] at h
  exact h

/-- Any point strictly inside a closed spherical cap lies in its topological interior. -/
lemma interior_cap_mem_of_lt {n : ℕ} {u₀ u : UnitSphere n} {c : ℝ}
    (hlt : c < ⟪(u : EuclideanSpace ℝ (Fin n)), (u₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ) :
    u ∈ interior {v : UnitSphere n | c ≤ ⟪(v : EuclideanSpace ℝ (Fin n)),
      (u₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ} :=
  interior_maximal (fun _ hv ↦ le_of_lt hv)
    (isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const))
    (show u ∈ {v : UnitSphere n | c < ⟪(v : EuclideanSpace ℝ (Fin n)),
      (u₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ} from hlt)

/-- The boundary of any closed spherical cap on `UnitSphere n` (`2 ≤ n`) has null measure. -/
lemma sphereMeasure_cap_diff_interior {n : ℕ} (hn : 2 ≤ n) (u₀ : UnitSphere n) (c : ℝ) :
    sphereMeasure n ({v : UnitSphere n | c ≤ ⟪(v : EuclideanSpace ℝ (Fin n)),
        (u₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ} \
      interior {v : UnitSphere n | c ≤ ⟪(v : EuclideanSpace ℝ (Fin n)),
        (u₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ}) = 0 := by
  refine measure_mono_null (fun u hu ↦ ?_) (sphereMeasure_inner_eq_zero hn u₀ c)
  exact le_antisymm (not_lt.mp fun hlt ↦ hu.2 (interior_cap_mem_of_lt hlt)) hu.1

/-- Any spherical cap `{v | c ≤ ⟪v, u₀⟫}` with `c < 1` has strictly positive measure. -/
lemma sphereMeasure_cap_pos {n : ℕ} (u₀ : UnitSphere n) {c : ℝ} (hc : c < 1) :
    0 < sphereMeasure n {v : UnitSphere n | c ≤ ⟪(v : EuclideanSpace ℝ (Fin n)),
        (u₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ} ∧
      0 < (sphereMeasure n).real {v : UnitSphere n | c ≤ ⟪(v : EuclideanSpace ℝ (Fin n)),
        (u₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ} := by
  have hu₀_int := interior_cap_mem_of_lt (u₀ := u₀) (u := u₀) (by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u₀, one_pow]; exact hc)
  have hpos : 0 < sphereMeasure n (interior {v : UnitSphere n |
      c ≤ ⟪(v : EuclideanSpace ℝ (Fin n)), (u₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ}) :=
    isOpen_interior.measure_pos (sphereMeasure n) ⟨u₀, hu₀_int⟩
  have hcap_pos : 0 < sphereMeasure n {v : UnitSphere n |
      c ≤ ⟪(v : EuclideanSpace ℝ (Fin n)), (u₀ : EuclideanSpace ℝ (Fin n))⟫_ℝ} :=
    hpos.trans_le (measure_mono interior_subset)
  exact ⟨hcap_pos, ENNReal.toReal_pos hcap_pos.ne' (measure_ne_top _ _)⟩

/-- Points in the `4 / 5`-polar cap on `UnitSphere 3` have pairwise inner product `≥ 7 / 25`. -/
lemma inner_ge_of_cap_4_5 {x m : UnitSphere 3}
    (hx : (4 / 5 : ℝ) ≤ ⟪(x : EuclideanSpace ℝ (Fin 3)),
      (upperSphereUnit (0 : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 3))⟫_ℝ)
    (hm : (4 / 5 : ℝ) ≤ ⟪(m : EuclideanSpace ℝ (Fin 3)),
      (upperSphereUnit (0 : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 3))⟫_ℝ) :
    (7 / 25 : ℝ) ≤ ⟪(x : EuclideanSpace ℝ (Fin 3)), (m : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin 3)
  rw [inner_northPole_eq] at hx hm
  have hxnorm := sphere3_sq_sum x; have hmnorm := sphere3_sq_sum m
  have hsq : 0 ≤ ((x : E) 0 + (m : E) 0) ^ 2 + ((x : E) 1 + (m : E) 1) ^ 2 := by positivity
  have hprod : (16 / 25 : ℝ) ≤ (m : E) 2 * (x : E) 2 := by nlinarith
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  change (7 / 25 : ℝ) ≤ (m : E) 0 * (x : E) 0 + (m : E) 1 * (x : E) 1 + (m : E) 2 * (x : E) 2
  nlinarith

/-- Points in the `3 / 5`- and `4 / 5`-polar caps on `UnitSphere 3` satisfy `0 ≤ ⟪x, m⟫`. -/
lemma inner_ge_of_cap_3_5_4_5 {x m : UnitSphere 3}
    (hx : (3 / 5 : ℝ) ≤ ⟪(x : EuclideanSpace ℝ (Fin 3)),
      (upperSphereUnit (0 : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 3))⟫_ℝ)
    (hm : (4 / 5 : ℝ) ≤ ⟪(m : EuclideanSpace ℝ (Fin 3)),
      (upperSphereUnit (0 : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 3))⟫_ℝ) :
    (0 : ℝ) ≤ ⟪(x : EuclideanSpace ℝ (Fin 3)), (m : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin 3)
  rw [inner_northPole_eq] at hx hm
  have hxnorm := sphere3_sq_sum x; have hmnorm := sphere3_sq_sum m
  have hsq : 0 ≤ (3 * (x : E) 0 + 4 * (m : E) 0) ^ 2 + (3 * (x : E) 1 + 4 * (m : E) 1) ^ 2 := by
    positivity
  have hprod : (12 / 25 : ℝ) ≤ (m : E) 2 * (x : E) 2 := by nlinarith
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  change (0 : ℝ) ≤ (m : E) 0 * (x : E) 0 + (m : E) 1 * (x : E) 1 + (m : E) 2 * (x : E) 2
  nlinarith

/-- Uniform inner-product perturbation bound on `(1 - 1 / 5000)`-spherical caps around `u₁, u₂`. -/
lemma inner_ge_of_cap_symm {u₁ u₂ x m : UnitSphere 3}
    (hx : (1 - 1 / 5000 : ℝ) ≤ ⟪(x : EuclideanSpace ℝ (Fin 3)),
      (u₁ : EuclideanSpace ℝ (Fin 3))⟫_ℝ)
    (hm : (1 - 1 / 5000 : ℝ) ≤ ⟪(m : EuclideanSpace ℝ (Fin 3)),
      (u₂ : EuclideanSpace ℝ (Fin 3))⟫_ℝ) :
    ⟪(u₁ : EuclideanSpace ℝ (Fin 3)), (u₂ : EuclideanSpace ℝ (Fin 3))⟫_ℝ - 1 / 25 ≤
      ⟪(x : EuclideanSpace ℝ (Fin 3)), (m : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin 3)
  have hdist_x : ‖(x : E) - (u₁ : E)‖ ≤ 1 / 50 := by
    have hsq : ‖(x : E) - (u₁ : E)‖ ^ 2 ≤ (1 / 50) ^ 2 := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere u₁]
      linarith
    nlinarith [norm_nonneg ((x : E) - (u₁ : E))]
  have hdist_m : ‖(m : E) - (u₂ : E)‖ ≤ 1 / 50 := by
    have hsq : ‖(m : E) - (u₂ : E)‖ ^ 2 ≤ (1 / 50) ^ 2 := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere m, norm_eq_of_mem_sphere u₂]
      linarith
    nlinarith [norm_nonneg ((m : E) - (u₂ : E))]
  have hid : ⟪(u₁ : E), (u₂ : E)⟫_ℝ - ⟪(x : E), (m : E)⟫_ℝ =
      ⟪(u₁ : E) - (x : E), (m : E)⟫_ℝ + ⟪(u₁ : E), (u₂ : E) - (m : E)⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right]; ring
  have h1 : ⟪(u₁ : E) - (x : E), (m : E)⟫_ℝ ≤ 1 / 50 := by
    have h := (real_inner_le_norm ((u₁ : E) - (x : E)) (m : E)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_eq_of_mem_sphere m).le)
    rw [norm_sub_rev] at h; exact h.trans hdist_x
  have h2 : ⟪(u₁ : E), (u₂ : E) - (m : E)⟫_ℝ ≤ 1 / 50 := by
    have h := (real_inner_le_norm (u₁ : E) ((u₂ : E) - (m : E))).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_eq_of_mem_sphere u₁).le)
    rw [norm_sub_rev] at h; exact h.trans hdist_m
  linarith

/-! ### 2. Spherical-Cap Weak-Solution Existence Benchmarks on `S² = UnitSphere 3` -/

private lemma cap_4_5_discrete_setup
    (e₀ : UnitSphere 3) (he₀ : e₀ = upperSphereUnit (0 : Fin 2 → ℝ))
    (S : Set (UnitSphere 3))
    (hS_def : S = {u : UnitSphere 3 | 4 / 5 ≤ ⟪(u : EuclideanSpace ℝ (Fin 3)),
      (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ})
    (f : UnitSphere 3 → ℝ) (hf_def : f = fun _ ↦ 2)
    (m : Fin 2 → UnitSphere 3) (hm0 : m 0 = e₀)
    (hm1 : (m 1 : EuclideanSpace ℝ (Fin 3)) = liftVec ![3 / 5, 0] (4 / 5))
    (g : Fin 2 → ℝ) (hg_def : g = fun _ ↦ (1 / 4) * (sphereMeasure 3).real S)
    (μ : Measure (UnitSphere 3)) (hμ_def : μ = (sphereMeasure 3).restrict S) :
    IsClosed S ∧ 0 < (sphereMeasure 3).real S ∧ sphereMeasure 3 (S \ interior S) = 0 ∧
      e₀ ∈ S ∧ (∀ i, m i ∈ S) ∧ m 0 ≠ m 1 ∧ Function.Injective m ∧ (∀ i, 0 < g i) ∧
      IntegrableOn f S (sphereMeasure 3) ∧ (∃ c_f > 0, ∀ x ∈ S, c_f ≤ f x) ∧
      (1 / (1 - (1 / 9 : ℝ))) * (∑ i : Fin 2, g i) ≤ ∫ x in S, f x ∂(sphereMeasure 3) ∧
      (1 / (1 - (1 / 9 : ℝ))) * μ.real S ≤ ∫ x in S, f x ∂(sphereMeasure 3) ∧
      μ Sᶜ = 0 := by
  subst he₀ hS_def hf_def hg_def hμ_def
  set S₀ : Set (UnitSphere 3) := {u : UnitSphere 3 | 4 / 5 ≤ ⟪(u : EuclideanSpace ℝ (Fin 3)),
    (upperSphereUnit (0 : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 3))⟫_ℝ}
  have hS_closed : IsClosed S₀ :=
    isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)
  have hS_pos := sphereMeasure_cap_pos (upperSphereUnit (0 : Fin 2 → ℝ))
    (by norm_num : (4 / 5 : ℝ) < 1)
  have hS_null := sphereMeasure_cap_diff_interior (by norm_num)
    (upperSphereUnit (0 : Fin 2 → ℝ)) (4 / 5)
  have he₀_mem : upperSphereUnit (0 : Fin 2 → ℝ) ∈ S₀ := by
    rw [Set.mem_ofPred_eq, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere (upperSphereUnit (0 : Fin 2 → ℝ)), one_pow]
    norm_num
  have hm1_mem : m 1 ∈ S₀ := by
    rw [Set.mem_ofPred_eq, inner_northPole_eq]
    change 4 / 5 ≤ (m 1 : EuclideanSpace ℝ (Fin 3)) (Fin.last 2)
    rw [hm1, liftVec_last]
  have hm_mem : ∀ i, m i ∈ S₀ := fun i ↦ by
    fin_cases i
    · exact hm0 ▸ he₀_mem
    · exact hm1_mem
  have hm01 : m 0 ≠ m 1 := fun heq ↦ by
    have h0 := congrArg (fun u : UnitSphere 3 ↦ (u : EuclideanSpace ℝ (Fin 3)) 0) heq
    have hL : (m 0 : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by
      rw [hm0, northPole_coe]; exact liftVec_castSucc 0 1 0
    have hR : (m 1 : EuclideanSpace ℝ (Fin 3)) 0 = 3 / 5 := by
      rw [hm1]; exact (liftVec_castSucc ![3 / 5, 0] (4 / 5) 0).trans rfl
    norm_num [hL, hR] at h0
  have hm_inj : Function.Injective m := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hm01 | exact absurd hij.symm hm01
  have hg_pos : ∀ i : Fin 2, 0 < (1 / 4 : ℝ) * (sphereMeasure 3).real S₀ := fun _ ↦
    mul_pos (by norm_num) hS_pos.2
  have hf_int : IntegrableOn (fun _ : UnitSphere 3 ↦ (2 : ℝ)) S₀ (sphereMeasure 3) :=
    integrableOn_const (measure_ne_top _ _)
  have hf_pos : ∃ c_f > 0, ∀ x ∈ S₀, c_f ≤ (2 : ℝ) := ⟨2, by norm_num, fun _ _ ↦ le_rfl⟩
  have hf_int_eq : ∫ _ in S₀, (2 : ℝ) ∂(sphereMeasure 3) = 2 * (sphereMeasure 3).real S₀ := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h98 : (1 : ℝ) / (1 - 1 / 9) = 9 / 8 := by norm_num
  have henergy_disc : (1 / (1 - (1 / 9 : ℝ))) *
      (∑ _ : Fin 2, (1 / 4 : ℝ) * (sphereMeasure 3).real S₀) ≤
      ∫ _ in S₀, (2 : ℝ) ∂(sphereMeasure 3) := by
    rw [h98, hf_int_eq, Fin.sum_univ_two]; linarith [hS_pos.2]
  have hμ_real : ((sphereMeasure 3).restrict S₀).real S₀ = (sphereMeasure 3).real S₀ := by
    rw [Measure.real_def, Measure.real_def, Measure.restrict_apply_self]
  have henergy_cont : (1 / (1 - (1 / 9 : ℝ))) * ((sphereMeasure 3).restrict S₀).real S₀ ≤
      ∫ _ in S₀, (2 : ℝ) ∂(sphereMeasure 3) := by
    rw [h98, hf_int_eq, hμ_real]; linarith [hS_pos.2]
  have hμ_compl : (sphereMeasure 3).restrict S₀ S₀ᶜ = 0 := by
    rw [Measure.restrict_apply hS_closed.measurableSet.compl, compl_inter_self, measure_empty]
  exact ⟨hS_closed, hS_pos.2, hS_null, he₀_mem, hm_mem, hm01, hm_inj, hg_pos, hf_int, hf_pos,
    henergy_disc, henergy_cont, hμ_compl⟩

/-- Intended-domain benchmark on `S² = UnitSphere 3` (`κ = -2`, spherical cap `⟪u, e₀⟫ ≥ 4 / 5`)
verifying joint satisfiability and applying both `exists_discrete_hyperboloid_weakSolution`
(`l = 2`) and `exists_hyperboloid_weakSolution` (for the surface measure restricted to `Sstar`). -/
theorem benchmark_hyperboloid_weakSolution_s2 :
    let e₀ : UnitSphere 3 := upperSphereUnit (0 : Fin 2 → ℝ)
    let S : Set (UnitSphere 3) := {u | 4 / 5 ≤ ⟪(u : EuclideanSpace ℝ (Fin 3)),
      (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ}
    let Sstar : Set (UnitSphere 3) := S
    let κ : ℝ := -2; let σ : ℝ := 1; let ε : ℝ := 1 / 2
    let α : ℝ := 1 / 2; let β : ℝ := 1 / 2
    let f : UnitSphere 3 → ℝ := fun _ ↦ 2
    let m : Fin 2 → UnitSphere 3 := fun i ↦ if i = 0 then e₀ else
      ⟨liftVec ![3 / 5, 0] (4 / 5), mem_sphere_zero_iff_norm.mpr (by
        have hsq : ‖liftVec ![3 / 5, 0] (4 / 5)‖ ^ 2 = 1 := by
          rw [liftVec_norm_sq]; norm_num [dotProduct]
        nlinarith [norm_nonneg (liftVec ![3 / 5, 0] (4 / 5))])⟩
    let g : Fin 2 → ℝ := fun _ ↦ (1 / 4) * (sphereMeasure 3).real S
    let μ : Measure (UnitSphere 3) := (sphereMeasure 3).restrict Sstar
    0 < (sphereMeasure 3).real S ∧ sphereMeasure 3 (S \ interior S) = 0 ∧
      (∀ x ∈ S, ∀ m' ∈ Sstar,
        1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin 3)), (m' : EuclideanSpace ℝ (Fin 3))⟫_ℝ) ∧
      m 0 ≠ m 1 ∧ (∀ i, m i ∈ Sstar) ∧ (∀ i, 0 < g i) ∧
      (∃ b₀ : Fin 2 → ℝ, b₀ 0 = 1 ∧ (∀ i, 0 < b₀ i) ∧
        (∀ i, i ≠ 0 → hyperboloidRefractorMeasureVal κ σ α β S Sstar
          (discreteHyperboloid κ m b₀) f {m i} = g i) ∧
        g 0 < hyperboloidRefractorMeasureVal κ σ α β S Sstar
          (discreteHyperboloid κ m b₀) f {m 0} ∧
        IsHyperboloidWeakSolution κ σ α β S Sstar f
          (∑ i : Fin 2, ENNReal.ofReal (g i) • Measure.dirac (m i))
          (discreteHyperboloid κ m b₀)) ∧
      (∃ ρ : UnitSphere 3 → ℝ, IsHyperboloidWeakSolution κ σ α β S Sstar f μ ρ) := by
  intro e₀ S Sstar κ σ ε α β f m g μ
  obtain ⟨hS_closed, hS_pos, hS_null, he₀_mem, hm_mem, hm01, hm_inj, hg_pos, hf_int, hf_pos,
      henergy_disc, henergy_cont, hμ_compl⟩ :=
    cap_4_5_discrete_setup e₀ rfl S rfl f rfl m rfl (by simp [m]) g rfl μ rfl
  have hsep : ∀ x ∈ S, ∀ m' ∈ Sstar,
      1 / κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin 3)), (m' : EuclideanSpace ℝ (Fin 3))⟫_ℝ :=
    fun x hx m' hm' ↦ by
      have h0 : 1 / κ + ε = 0 := by norm_num [κ, ε]
      linarith [inner_ge_of_cap_4_5 hx hm']
  have hbound : fresnelBoundLtNegOne κ σ ε = 1 / 9 := by
    rw [fresnelBoundLtNegOne_def, fresnelP_def, fresnelQ_def]; norm_num [κ, σ, ε]
  refine ⟨hS_pos, hS_null, hsep, hm01, hm_mem, hg_pos, ?_, ?_⟩
  · exact exists_discrete_hyperboloid_weakSolution (by norm_num) (by norm_num [κ]) (by norm_num [ε])
      (by norm_num [σ]) (by norm_num [α]) (by norm_num [β]) (by norm_num [α, β]) hS_closed
      hS_closed ⟨e₀, he₀_mem⟩ hS_null hsep hm_mem hm_inj hg_pos hf_int hf_pos
      (hbound ▸ henergy_disc)
  · exact exists_hyperboloid_weakSolution (by norm_num) (by norm_num [κ]) (by norm_num [ε])
      (by norm_num [σ]) (by norm_num [α]) (by norm_num [β]) (by norm_num [α, β]) hS_closed
      hS_closed ⟨e₀, he₀_mem⟩ ⟨e₀, he₀_mem⟩ hS_null hsep hf_int hf_pos hμ_compl
      (hbound ▸ henergy_cont)

/-- Intended-domain benchmark on `S² = UnitSphere 3` (`κ = -1 / 2`, cap `⟪u, e₀⟫ ≥ 4 / 5`)
verifying joint satisfiability and applying both `exists_discrete_ellipsoid_weakSolution`
(`l = 2`) and `exists_ellipsoid_weakSolution`. -/
theorem benchmark_ellipsoid_weakSolution_s2 :
    let e₀ : UnitSphere 3 := upperSphereUnit (0 : Fin 2 → ℝ)
    let S : Set (UnitSphere 3) := {u | 4 / 5 ≤ ⟪(u : EuclideanSpace ℝ (Fin 3)),
      (e₀ : EuclideanSpace ℝ (Fin 3))⟫_ℝ}
    let Sstar : Set (UnitSphere 3) := S
    let κ : ℝ := -1 / 2; let σ : ℝ := 1; let ε : ℝ := 1 / 2
    let α : ℝ := 1 / 2; let β : ℝ := 1 / 2
    let f : UnitSphere 3 → ℝ := fun _ ↦ 2
    let m : Fin 2 → UnitSphere 3 := fun i ↦ if i = 0 then e₀ else
      ⟨liftVec ![3 / 5, 0] (4 / 5), mem_sphere_zero_iff_norm.mpr (by
        have hsq : ‖liftVec ![3 / 5, 0] (4 / 5)‖ ^ 2 = 1 := by
          rw [liftVec_norm_sq]; norm_num [dotProduct]
        nlinarith [norm_nonneg (liftVec ![3 / 5, 0] (4 / 5))])⟩
    let g : Fin 2 → ℝ := fun _ ↦ (1 / 4) * (sphereMeasure 3).real S
    let μ : Measure (UnitSphere 3) := (sphereMeasure 3).restrict Sstar
    0 < (sphereMeasure 3).real S ∧ sphereMeasure 3 (S \ interior S) = 0 ∧
      (∀ x ∈ S, ∀ m' ∈ Sstar,
        κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin 3)), (m' : EuclideanSpace ℝ (Fin 3))⟫_ℝ) ∧
      m 0 ≠ m 1 ∧ (∀ i, m i ∈ Sstar) ∧ (∀ i, 0 < g i) ∧
      (∃ b₀ : Fin 2 → ℝ, b₀ 0 = 1 ∧ (∀ i, 0 < b₀ i) ∧
        (∀ i, i ≠ 0 → ellipsoidRefractorMeasureVal κ σ α β S Sstar
          (discreteEllipsoid κ m b₀) f {m i} = g i) ∧
        g 0 < ellipsoidRefractorMeasureVal κ σ α β S Sstar
          (discreteEllipsoid κ m b₀) f {m 0} ∧
        IsEllipsoidWeakSolution κ σ α β S Sstar f
          (∑ i : Fin 2, ENNReal.ofReal (g i) • Measure.dirac (m i))
          (discreteEllipsoid κ m b₀)) ∧
      (∃ ρ : UnitSphere 3 → ℝ, IsEllipsoidWeakSolution κ σ α β S Sstar f μ ρ) := by
  intro e₀ S Sstar κ σ ε α β f m g μ
  obtain ⟨hS_closed, hS_pos, hS_null, he₀_mem, hm_mem, hm01, hm_inj, hg_pos, hf_int, hf_pos,
      henergy_disc, henergy_cont, hμ_compl⟩ :=
    cap_4_5_discrete_setup e₀ rfl S rfl f rfl m rfl (by simp [m]) g rfl μ rfl
  have hsep : ∀ x ∈ S, ∀ m' ∈ Sstar,
      κ + ε ≤ ⟪(x : EuclideanSpace ℝ (Fin 3)), (m' : EuclideanSpace ℝ (Fin 3))⟫_ℝ :=
    fun x hx m' hm' ↦ by
      have h0 : κ + ε = 0 := by norm_num [κ, ε]
      linarith [inner_ge_of_cap_4_5 hx hm']
  have hbound : fresnelBoundNegOneLt κ σ ε = 1 / 9 := by
    rw [fresnelBoundNegOneLt_def, fresnelP_def, fresnelQ_def]; norm_num [κ, σ, ε]
  refine ⟨hS_pos, hS_null, hsep, hm01, hm_mem, hg_pos, ?_, ?_⟩
  · exact exists_discrete_ellipsoid_weakSolution (by norm_num) (by norm_num [κ]) (by norm_num [κ])
      (by norm_num [ε]) (by norm_num [σ]) (by norm_num [α]) (by norm_num [β])
      (by norm_num [α, β]) hS_closed hS_closed ⟨e₀, he₀_mem⟩ hS_null hsep hm_mem hm_inj hg_pos
      hf_int hf_pos (hbound ▸ henergy_disc)
  · exact exists_ellipsoid_weakSolution (by norm_num) (by norm_num [κ]) (by norm_num [κ])
      (by norm_num [ε]) (by norm_num [σ]) (by norm_num [α]) (by norm_num [β])
      (by norm_num [α, β]) hS_closed hS_closed ⟨e₀, he₀_mem⟩ ⟨e₀, he₀_mem⟩ hS_null hsep hf_int
      hf_pos hμ_compl (hbound ▸ henergy_cont)

end Papers.arxiv_2603_11092

end
