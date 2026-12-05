module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. H. Hai, V. S. T. Long, N. M. Nam, and
   N. D. Yen, "Stability Analysis of Generalized Multi-Source Weber Problems",
   arXiv:2609.16703 (v1), https://arxiv.org/abs/2609.16703v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16703.Preliminaries

/-!
# Lipschitz Stability for Generalized Multi-Source Weber Problems

Explicit global Lipschitz constants and continuity properties for the objective function and
optimal value function of the generalized multi-source Weber problem (GMWP), together with
closedness and nonemptiness of the global optimal solution set, from N. H. Hai, V. S. T. Long,
N. M. Nam, and N. D. Yen, *Stability Analysis of Generalized Multi-Source Weber Problems*
(`arXiv:2609.16703v1`).

## Main declarations

- `MultiSourceWeber.gmwpJointObj`, `MultiSourceWeber.gmwpJointObj_def`,
  `MultiSourceWeber.gmwpJointObj_toLp`: GMWP objective on the $\ell_2$ Euclidean product space
  $(\mathbb{R}^n)^k \times (\mathbb{R}^n)^m$.
- `MultiSourceWeber.abs_pairGauge_sub_le`, `MultiSourceWeber.lipschitzWith_pairGauge`,
  `MultiSourceWeber.lipschitzWith_finset_inf'`, `MultiSourceWeber.lipschitzWith_fin_inf'_euclidean`,
  `MultiSourceWeber.lipschitzWith_finset_sum`: Lipschitz bounds for pairwise Minkowski gauges,
  finite pointwise minima, and finite sums.
- `MultiSourceWeber.lipschitzWith_gmwpJointObj`, `MultiSourceWeber.abs_gmwpObj_sub_le`,
  `MultiSourceWeber.continuous_gmwpJointObj`, `MultiSourceWeber.continuous_uncurry_gmwpObj`,
  `MultiSourceWeber.continuous_gmwpObj_left`: $m\sqrt{2}\|F^\circ\|$-Lipschitz continuity and joint
  and partial continuity of the GMWP objective.
- `MultiSourceWeber.isClosed_gmwpGlobalSol`, `MultiSourceWeber.nonempty_gmwpGlobalSol`,
  `MultiSourceWeber.isLeast_range_gmwpObj`: closedness and nonemptiness of $S(a)$ and attainment of
  the optimal value $\mathcal{V}(a)$.
- `MultiSourceWeber.gmwpObj_le_add_sum_norm_sub`, `MultiSourceWeber.abs_gmwpObj_sub_right_le`,
  `MultiSourceWeber.gmwpOptVal_sub_le_gmwpObj_sub_add`, `MultiSourceWeber.abs_gmwpOptVal_sub_le`,
  `MultiSourceWeber.lipschitzWith_gmwpOptVal`, `MultiSourceWeber.continuous_gmwpOptVal`,
  `MultiSourceWeber.continuous_paramOptValEReal_gmwpObj`:
  $\sqrt{m}\|F^\circ\|$-Lipschitz continuity and continuity of the optimal value function.

## Source correspondence

Source preprint: `arXiv:2609.16703v1` (`HLNY-GMWP-260915.tex`, Section 3 and global solution
existence and closedness).

- `\label{proobjectivefuntion}`, `\label{psi_i}`: `gmwpJointObj`, `abs_pairGauge_sub_le`,
  `lipschitzWith_pairGauge`, `lipschitzWith_finset_inf'`, `lipschitzWith_fin_inf'_euclidean`,
  `lipschitzWith_finset_sum`, `lipschitzWith_gmwpJointObj`, `abs_gmwpObj_sub_le`,
  `continuous_gmwpJointObj`, `continuous_uncurry_gmwpObj`, `continuous_gmwpObj_left`.
- `\label{global_sols_W}`, `\label{defoptimalvaluefunctions}`, `\label{valuefunctionwp}`:
  `isClosed_gmwpGlobalSol`, `nonempty_gmwpGlobalSol`, `isLeast_range_gmwpObj`.
- `\label{thm:vkW_lipschitz}`, `\label{eq:value_diff}`, `\label{eq:gk_sum_diff}`:
  `gmwpObj_le_add_sum_norm_sub`, `abs_gmwpObj_sub_right_le`, `gmwpOptVal_sub_le_gmwpObj_sub_add`,
  `abs_gmwpOptVal_sub_le`, `lipschitzWith_gmwpOptVal`, `continuous_gmwpOptVal`,
  `continuous_paramOptValEReal_gmwpObj`.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2609_16703.MultiSourceWeber

/-! ### Lipschitz stability of the GMWP objective function -/

/-- Joint objective function $f(x, a)$ of GMWP viewed on the Euclidean product space
$(\mathbb{R}^n)^k \times (\mathbb{R}^n)^m$ equipped with the $\ell_2$ product norm. -/
noncomputable def gmwpJointObj {n k m : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (p : WithLp 2 (PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)))) : ℝ :=
  gmwpObj F p.ofLp.1 p.ofLp.2

theorem gmwpJointObj_def {n k m : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (p : WithLp 2 (PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)))) :
    gmwpJointObj F p = gmwpObj F p.ofLp.1 p.ofLp.2 := rfl

@[simp, grind =] theorem gmwpJointObj_toLp {n k m : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)))
    (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) :
    gmwpJointObj F (WithLp.toLp 2 (x, a)) = gmwpObj F x a := rfl

private lemma pair_coord_norm_add_le {n k m : ℕ} (i : Fin m) (j : Fin k)
    (x₀ x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)))
    (a₀ a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) :
    ‖x₀ j - x j‖ + ‖a i - a₀ i‖ ≤
      Real.sqrt 2 * ‖WithLp.toLp 2 (x₀, a₀) - WithLp.toLp 2 (x, a)‖ := by
  let p : WithLp 2 (PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ×
      PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) :=
    WithLp.toLp 2 (x₀, a₀) - WithLp.toLp 2 (x, a)
  have hj_sq : ‖x₀ j - x j‖ ^ 2 ≤ ‖x₀ - x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 _ (x₀ - x)]
    exact Finset.single_le_sum (fun s _ ↦ sq_nonneg ‖(x₀ - x) s‖) (Finset.mem_univ j)
  have hi_sq : ‖a i - a₀ i‖ ^ 2 ≤ ‖a₀ - a‖ ^ 2 := by
    rw [norm_sub_rev (a i) (a₀ i), PiLp.norm_sq_eq_of_L2 _ (a₀ - a)]
    exact Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖(a₀ - a) r‖) (Finset.mem_univ i)
  have hp_sq : ‖p‖ ^ 2 = ‖x₀ - x‖ ^ 2 + ‖a₀ - a‖ ^ 2 := by
    simpa only [p, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd] using
      WithLp.prod_norm_sq_eq_of_L2 p
  have htwo : (‖x₀ j - x j‖ + ‖a i - a₀ i‖) ^ 2 ≤
      2 * (‖x₀ j - x j‖ ^ 2 + ‖a i - a₀ i‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x₀ j - x j‖ - ‖a i - a₀ i‖)]
  have hsq : (‖x₀ j - x j‖ + ‖a i - a₀ i‖) ^ 2 ≤ (Real.sqrt 2 * ‖p‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, hp_sq]
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg p))

/-- Pointwise minimum over a nonempty finite index set of Lipschitz continuous real-valued
functions is Lipschitz continuous with constant equal to the maximum of the individual Lipschitz
constants. -/
theorem lipschitzWith_finset_inf' {Z ι : Type*} [PseudoMetricSpace Z] {s : Finset ι}
    (hs : s.Nonempty) {ℓ : ι → NNReal} {φ : ι → Z → ℝ}
    (hφ : ∀ p ∈ s, LipschitzWith (ℓ p) (φ p)) :
    LipschitzWith (s.sup' hs ℓ) (fun z ↦ s.inf' hs (fun p ↦ φ p z)) := by
  have hside : ∀ u v : Z,
      s.inf' hs (fun p ↦ φ p u) - s.inf' hs (fun p ↦ φ p v) ≤
        ↑(s.sup' hs ℓ) * dist u v := fun u v ↦ by
    obtain ⟨p₀, hp₀, hp₀_eq⟩ := Finset.exists_mem_eq_inf' hs (fun p ↦ φ p v)
    calc s.inf' hs (fun p ↦ φ p u) - s.inf' hs (fun p ↦ φ p v)
        ≤ φ p₀ u - φ p₀ v := sub_le_sub (Finset.inf'_le (fun p ↦ φ p u) hp₀) hp₀_eq.ge
      _ ≤ |φ p₀ u - φ p₀ v| := le_abs_self _
      _ = dist (φ p₀ u) (φ p₀ v) := (Real.dist_eq _ _).symm
      _ ≤ (ℓ p₀ : ℝ) * dist u v := (hφ p₀ hp₀).dist_le_mul u v
      _ ≤ ↑(s.sup' hs ℓ) * dist u v :=
          mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (Finset.le_sup' ℓ hp₀)) dist_nonneg
  refine LipschitzWith.of_dist_le_mul fun z₀ z ↦ ?_
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hside z₀ z, dist_comm z z₀ ▸ hside z z₀⟩

/-- Pointwise minimum of $s \ge 1$ Lipschitz continuous functions on $\mathbb{R}^r$ is Lipschitz
continuous with constant equal to the maximum of their Lipschitz constants. -/
theorem lipschitzWith_fin_inf'_euclidean {r s : ℕ} (hs : 1 ≤ s) {ℓ : Fin s → NNReal}
    {φ : Fin s → EuclideanSpace ℝ (Fin r) → ℝ}
    (hφ : ∀ p : Fin s, LipschitzWith (ℓ p) (φ p)) :
    LipschitzWith (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) ℓ)
      (fun z ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun p ↦ φ p z)) :=
  lipschitzWith_finset_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun p _ ↦ hφ p

/-- A finite sum of Lipschitz continuous real-valued functions is Lipschitz continuous with
constant equal to the sum of their individual Lipschitz constants. -/
theorem lipschitzWith_finset_sum {Z ι : Type*} [PseudoMetricSpace Z] (s : Finset ι)
    {ℓ : ι → NNReal} {ψ : ι → Z → ℝ} (hψ : ∀ i ∈ s, LipschitzWith (ℓ i) (ψ i)) :
    LipschitzWith (∑ i ∈ s, ℓ i) (fun z ↦ ∑ i ∈ s, ψ i z) := by
  refine LipschitzWith.of_dist_le_mul fun z₀ z ↦ ?_
  calc dist (∑ i ∈ s, ψ i z₀) (∑ i ∈ s, ψ i z)
      = |∑ i ∈ s, (ψ i z₀ - ψ i z)| := by rw [Real.dist_eq, ← Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ s, |ψ i z₀ - ψ i z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, (ℓ i : ℝ) * dist z₀ z := Finset.sum_le_sum fun i hi ↦ by
        rw [← Real.dist_eq]; exact (hψ i hi).dist_le_mul z₀ z
    _ = (↑(∑ i ∈ s, ℓ i) : ℝ) * dist z₀ z := by rw [← Finset.sum_mul, NNReal.coe_sum]

section ObjectiveLipschitz
variable {n k m : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
  (hF_cpt : IsCompact F) (hF_conv : Convex ℝ F)
  (hF_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior F)
include hF_cpt hF_conv hF_int

/-- Explicit Lipschitz bound $|\rho_F(x_0^j - a_0^i) - \rho_F(x^j - a^i)| \le \sqrt{2}\|F^\circ\|
\|(x_0, a_0) - (x, a)\|$ for a single demand-facility pair $(i, j)$. -/
theorem abs_pairGauge_sub_le (i : Fin m) (j : Fin k)
    (x₀ x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)))
    (a₀ a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) :
    |gauge F (x₀ j - a₀ i) - gauge F (x j - a i)| ≤
      Real.sqrt 2 * setNorm (InnerProductSpace.oneSidedPolar F) *
        ‖WithLp.toLp 2 (x₀, a₀) - WithLp.toLp 2 (x, a)‖ := by
  have hside : ∀ (u₀ u : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)))
      (b₀ b : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))),
      gauge F (u₀ j - b₀ i) - gauge F (u j - b i) ≤
        Real.sqrt 2 * setNorm (InnerProductSpace.oneSidedPolar F) *
          ‖WithLp.toLp 2 (u₀, b₀) - WithLp.toLp 2 (u, b)‖ := fun u₀ u b₀ b ↦ by
    calc gauge F (u₀ j - b₀ i) - gauge F (u j - b i)
        ≤ gauge F ((u₀ j - b₀ i) - (u j - b i)) :=
          gauge_sub_le_gauge_sub hF_conv hF_int _ _
      _ = gauge F ((u₀ j - u j) + (b i - b₀ i)) := by congr 1; abel
      _ ≤ gauge F (u₀ j - u j) + gauge F (b i - b₀ i) :=
          gauge_add_le_of_zero_mem_interior hF_conv hF_int _ _
      _ ≤ setNorm (InnerProductSpace.oneSidedPolar F) * ‖u₀ j - u j‖ +
            setNorm (InnerProductSpace.oneSidedPolar F) * ‖b i - b₀ i‖ :=
          add_le_add (gauge_le_setNorm_polar_mul_norm hF_cpt hF_conv hF_int _)
            (gauge_le_setNorm_polar_mul_norm hF_cpt hF_conv hF_int _)
      _ = setNorm (InnerProductSpace.oneSidedPolar F) * (‖u₀ j - u j‖ + ‖b i - b₀ i‖) := by ring
      _ ≤ setNorm (InnerProductSpace.oneSidedPolar F) *
            (Real.sqrt 2 * ‖WithLp.toLp 2 (u₀, b₀) - WithLp.toLp 2 (u, b)‖) :=
          mul_le_mul_of_nonneg_left (pair_coord_norm_add_le i j u₀ u b₀ b)
            (setNorm_oneSidedPolar_nonneg F)
      _ = Real.sqrt 2 * setNorm (InnerProductSpace.oneSidedPolar F) *
            ‖WithLp.toLp 2 (u₀, b₀) - WithLp.toLp 2 (u, b)‖ := by ring
  rw [abs_sub_le_iff]
  refine ⟨hside x₀ x a₀ a, ?_⟩
  simpa only [norm_sub_rev] using hside x x₀ a a₀

/-- Each pairwise gauge function $(x, a) \mapsto \rho_F(x^j - a^i)$ is
$\sqrt{2}\|F^\circ\|$-Lipschitz on $(\mathbb{R}^n)^k \times (\mathbb{R}^n)^m$. -/
theorem lipschitzWith_pairGauge (i : Fin m) (j : Fin k) :
    LipschitzWith
      (Real.toNNReal (Real.sqrt 2 * setNorm (InnerProductSpace.oneSidedPolar F)))
      (fun p : WithLp 2 (PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ×
        PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) ↦
          gauge F (p.ofLp.1 j - p.ofLp.2 i)) := by
  refine LipschitzWith.of_dist_le_mul fun p₀ p ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _
    (mul_nonneg (Real.sqrt_nonneg 2) (setNorm_oneSidedPolar_nonneg F))]
  simpa only [WithLp.toLp_ofLp] using
    abs_pairGauge_sub_le hF_cpt hF_conv hF_int i j p₀.ofLp.1 p.ofLp.1 p₀.ofLp.2 p.ofLp.2

/-- The GMWP objective $f$ is $m\sqrt{2}\|F^\circ\|$-Lipschitz continuous on the Euclidean product
space $(\mathbb{R}^n)^k \times (\mathbb{R}^n)^m$. -/
theorem lipschitzWith_gmwpJointObj :
    LipschitzWith
      (Real.toNNReal ((m : ℝ) * Real.sqrt 2 * setNorm (InnerProductSpace.oneSidedPolar F)))
      (gmwpJointObj (k := k) (m := m) F) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero : gmwpJointObj (k := 0) (m := m) F = fun _ ↦ 0 := by
      ext p
      simp [gmwpJointObj_def, gmwpObj_def, minFacilityGauge_def]
    rw [hzero]
    exact LipschitzWith.const' 0
  · let L₀ : NNReal := Real.toNNReal (Real.sqrt 2 * setNorm (InnerProductSpace.oneSidedPolar F))
    have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
    have hψ : ∀ i : Fin m, LipschitzWith L₀
        (fun p : WithLp 2 (PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ×
          PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) ↦
            minFacilityGauge F p.ofLp.1 (p.ofLp.2 i)) := fun i ↦ by
      have heq : (fun p : WithLp 2 (PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ×
          PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) ↦
            minFacilityGauge F p.ofLp.1 (p.ofLp.2 i)) =
          fun p ↦ Finset.univ.inf' hne (fun j ↦ gauge F (p.ofLp.1 j - p.ofLp.2 i)) :=
        funext fun p ↦ minFacilityGauge_eq_inf' F p.ofLp.1 (p.ofLp.2 i) hk
      rw [heq, ← Finset.sup'_const hne L₀]
      exact lipschitzWith_finset_inf' hne fun j _ ↦
        lipschitzWith_pairGauge hF_cpt hF_conv hF_int i j
    have hsum := lipschitzWith_finset_sum (Finset.univ : Finset (Fin m)) fun i _ ↦ hψ i
    have hconst : (∑ _i : Fin m, L₀) =
        Real.toNNReal ((m : ℝ) * Real.sqrt 2 * setNorm (InnerProductSpace.oneSidedPolar F)) := by
      apply NNReal.eq
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
        NNReal.coe_natCast, Real.coe_toNNReal _
          (mul_nonneg (Real.sqrt_nonneg 2) (setNorm_oneSidedPolar_nonneg F)),
        Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Real.sqrt_nonneg 2))
          (setNorm_oneSidedPolar_nonneg F))]
      ring
    have hobj : gmwpJointObj (k := k) (m := m) F =
        fun p ↦ ∑ i : Fin m, minFacilityGauge F p.ofLp.1 (p.ofLp.2 i) :=
      funext fun p ↦ by rw [gmwpJointObj_def, gmwpObj_def]
    rwa [hobj, ← hconst]

/-- Explicit joint Lipschitz inequality $|f(x_0, a_0) - f(x, a)| \le m\sqrt{2}\|F^\circ\|
\|(x_0, a_0) - (x, a)\|$ for the GMWP objective. -/
theorem abs_gmwpObj_sub_le
    (x₀ x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)))
    (a₀ a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) :
    |gmwpObj F x₀ a₀ - gmwpObj F x a| ≤
      (m : ℝ) * Real.sqrt 2 * setNorm (InnerProductSpace.oneSidedPolar F) *
        ‖WithLp.toLp 2 (x₀, a₀) - WithLp.toLp 2 (x, a)‖ := by
  have h := (lipschitzWith_gmwpJointObj (k := k) (m := m) hF_cpt hF_conv hF_int).dist_le_mul
    (WithLp.toLp 2 (x₀, a₀)) (WithLp.toLp 2 (x, a))
  rw [gmwpJointObj_toLp, gmwpJointObj_toLp, Real.dist_eq, dist_eq_norm,
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Real.sqrt_nonneg 2))
      (setNorm_oneSidedPolar_nonneg F))] at h
  exact h

/-- Joint continuity of `gmwpJointObj F` on the $\ell_2$ Euclidean product space. -/
theorem continuous_gmwpJointObj : Continuous (gmwpJointObj (k := k) (m := m) F) :=
  (lipschitzWith_gmwpJointObj (k := k) (m := m) hF_cpt hF_conv hF_int).continuous

/-- Joint continuity of `Function.uncurry (gmwpObj F)` on
$(\mathbb{R}^n)^k \times (\mathbb{R}^n)^m$. -/
theorem continuous_uncurry_gmwpObj :
    Continuous (Function.uncurry (gmwpObj (k := k) (m := m) F)) :=
  (continuous_gmwpJointObj (k := k) (m := m) hF_cpt hF_conv hF_int).comp
    (WithLp.prod_lipschitzWith_toLp 2 _ _).continuous

/-- Continuity of the facility map $x \mapsto f(x, a)$ on $(\mathbb{R}^n)^k$ for fixed data $a$. -/
theorem continuous_gmwpObj_left (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) :
    Continuous (fun x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ gmwpObj F x a) := by
  have heq : (fun x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ gmwpObj F x a) =
      Function.uncurry (gmwpObj (k := k) (m := m) F) ∘ fun x ↦ (x, a) := rfl
  rw [heq]
  exact (continuous_uncurry_gmwpObj (k := k) (m := m) hF_cpt hF_conv hF_int).comp
    (continuous_id.prodMk continuous_const)

/-! ### Closedness and nonemptiness of global optimal solutions -/

/-- For compact convex $F \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(F)$, the global optimal
solution set $S(a)$ of GMWP is closed in $(\mathbb{R}^n)^k$. -/
theorem isClosed_gmwpGlobalSol (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) :
    IsClosed (gmwpGlobalSol (k := k) F a) := by
  rw [gmwpGlobalSol_def]
  exact isClosed_eq (continuous_gmwpObj_left hF_cpt hF_conv hF_int a) continuous_const

/-- For compact convex $F \subseteq \mathbb{R}^n$ with $0 \in \mathrm{int}(F)$, the global optimal
solution set $S(a)$ of GMWP is nonempty for every data vector $a \in (\mathbb{R}^n)^m$. -/
theorem nonempty_gmwpGlobalSol (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) :
    (gmwpGlobalSol (k := k) F a).Nonempty := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, mem_gmwpGlobalSol_iff.mpr fun x ↦ ?_⟩
    have hx : (0 : PiLp 2 (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin n))) = x :=
      PiLp.ext fun j ↦ j.elim0
    rw [hx]
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨0, mem_gmwpGlobalSol_iff.mpr fun x ↦ ?_⟩
      simp [gmwpObj_def]
    · let i₀ : Fin m := ⟨0, hm⟩
      let a₁ : EuclideanSpace ℝ (Fin n) := a i₀
      let xConst : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) :=
        WithLp.toLp 2 (fun _ : Fin k ↦ a₁)
      let M : ℝ := gmwpObj F xConst a
      have hM_nonneg : 0 ≤ M := gmwpObj_nonneg F xConst a
      have hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
      let D : ℝ := Finset.univ.sup' hne_m (fun i : Fin m ↦ gauge F (a i - a₁))
      have hD_nonneg : 0 ≤ D := (gauge_nonneg _).trans
        (Finset.le_sup' (fun i : Fin m ↦ gauge F (a i - a₁)) (Finset.mem_univ i₀))
      let R : ℝ := M + D + 1
      have hR_nonneg : 0 ≤ R := by dsimp only [R]; linarith
      let K : Set (EuclideanSpace ℝ (Fin n)) := genClosedBall F a₁ R
      have ha₁_mem : a₁ ∈ K := self_mem_genClosedBall F a₁ hR_nonneg
      have hK_cpt : IsCompact (piLpSet k K) :=
        isCompact_piLpSet k (isCompact_genClosedBall hF_cpt hF_conv hF_int a₁ R)
      have hxConst_mem : xConst ∈ piLpSet k K := mem_piLpSet_iff.mpr fun _ ↦ ha₁_mem
      obtain ⟨x₀, _, hx₀_min⟩ := hK_cpt.exists_isMinOn ⟨xConst, hxConst_mem⟩
        (continuous_gmwpObj_left hF_cpt hF_conv hF_int a).continuousOn
      have hx₀_le_M : gmwpObj F x₀ a ≤ M := hx₀_min hxConst_mem
      refine ⟨x₀, mem_gmwpGlobalSol_iff.mpr fun x ↦ ?_⟩
      by_cases hxM : M < gmwpObj F x a
      · exact hx₀_le_M.trans hxM.le
      · push Not at hxM
        let xClip : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) :=
          WithLp.toLp 2 (fun j : Fin k ↦ if x j ∈ K then x j else a₁)
        have hxClip_mem : xClip ∈ piLpSet k K := mem_piLpSet_iff.mpr fun j ↦ by
          change (if x j ∈ K then x j else a₁) ∈ K
          split_ifs with hxj
          · exact hxj
          · exact ha₁_mem
        refine (hx₀_min hxClip_mem).trans ?_
        dsimp only
        rw [gmwpObj_def, gmwpObj_def]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        obtain ⟨s, hs⟩ := exists_eq_minFacilityGauge F x (a i) hk
        have hxs_mem : x s ∈ K := by
          by_contra hxs_not
          have hR_lt : M + D + 1 < gauge F (x s - a₁) :=
            lt_of_not_ge (mt mem_genClosedBall_iff.mpr hxs_not)
          have htri : gauge F (x s - a₁) ≤ gauge F (x s - a i) + gauge F (a i - a₁) := by
            have hsub : x s - a₁ = (x s - a i) + (a i - a₁) := by abel
            rw [hsub]
            exact gauge_add_le_of_zero_mem_interior hF_conv hF_int (x s - a i) (a i - a₁)
          have hDi : gauge F (a i - a₁) ≤ D :=
            Finset.le_sup' (fun r : Fin m ↦ gauge F (a r - a₁)) (Finset.mem_univ i)
          have hmin_le : minFacilityGauge F x (a i) ≤ M := by
            refine (Finset.single_le_sum (fun r _ ↦ minFacilityGauge_nonneg F x (a r))
              (Finset.mem_univ i)).trans ?_
            rw [← gmwpObj_def]
            exact hxM
          linarith
        have hxClip_s : xClip s = x s := by
          change (if x s ∈ K then x s else a₁) = x s
          exact ite_eq_left hxs_mem
        calc minFacilityGauge F xClip (a i)
            ≤ gauge F (xClip s - a i) := minFacilityGauge_le F xClip (a i) s
          _ = gauge F (x s - a i) := by rw [hxClip_s]
          _ = minFacilityGauge F x (a i) := hs

/-- Attainment of the GMWP optimal value: $\mathcal{V}(a) = \min_{x \in (\mathbb{R}^n)^k} f(x, a)$
is the least element of the range of $x \mapsto f(x, a)$. -/
theorem isLeast_range_gmwpObj (a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) :
    IsLeast (range fun x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) ↦ gmwpObj F x a)
      (gmwpOptVal (k := k) F a) := by
  obtain ⟨x₀, hx₀⟩ := nonempty_gmwpGlobalSol (k := k) hF_cpt hF_conv hF_int a
  refine ⟨⟨x₀, gmwpObj_eq_gmwpOptVal_of_mem hx₀⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact gmwpOptVal_le F x a

/-! ### Lipschitz stability of the optimal value function -/

/-- Perturbation upper bound $f(x, a_0) \le f(x, a) + \|F^\circ\| \sum_{i \in I} \|a^i - a_0^i\|$
for fixed facilities $x \in (\mathbb{R}^n)^k$ and data vectors $a_0, a \in (\mathbb{R}^n)^m$. -/
theorem gmwpObj_le_add_sum_norm_sub
    (x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)))
    (a₀ a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) :
    gmwpObj F x a₀ ≤
      gmwpObj F x a + setNorm (InnerProductSpace.oneSidedPolar F) * ∑ i : Fin m, ‖a i - a₀ i‖ := by
  rw [gmwpObj_def, gmwpObj_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa [minFacilityGauge_def] using
      mul_nonneg (setNorm_oneSidedPolar_nonneg F) (norm_nonneg (a i - a₀ i))
  · obtain ⟨j, hj⟩ := exists_eq_minFacilityGauge F x (a i) hk
    calc minFacilityGauge F x (a₀ i)
        ≤ gauge F (x j - a₀ i) := minFacilityGauge_le F x (a₀ i) j
      _ = gauge F ((x j - a i) + (a i - a₀ i)) := by congr 1; abel
      _ ≤ gauge F (x j - a i) + gauge F (a i - a₀ i) :=
          gauge_add_le_of_zero_mem_interior hF_conv hF_int _ _
      _ ≤ minFacilityGauge F x (a i) +
            setNorm (InnerProductSpace.oneSidedPolar F) * ‖a i - a₀ i‖ := by
          rw [hj]
          exact add_le_add le_rfl (gauge_le_setNorm_polar_mul_norm hF_cpt hF_conv hF_int _)

/-- Right-argument Lipschitz inequality $|f(x, a_0) - f(x, a)| \le \sqrt{m} \|F^\circ\| \|a_0 - a\|$
for fixed facilities $x \in (\mathbb{R}^n)^k$. -/
theorem abs_gmwpObj_sub_right_le
    (x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)))
    (a₀ a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) :
    |gmwpObj F x a₀ - gmwpObj F x a| ≤
      Real.sqrt (m : ℝ) * setNorm (InnerProductSpace.oneSidedPolar F) * ‖a₀ - a‖ := by
  have hside : ∀ b₀ b : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)),
      gmwpObj F x b₀ - gmwpObj F x b ≤
        Real.sqrt (m : ℝ) * setNorm (InnerProductSpace.oneSidedPolar F) * ‖b₀ - b‖ := fun b₀ b ↦ by
    have hcs_sq : (∑ i : Fin m, ‖b i - b₀ i‖) ^ 2 ≤ (Real.sqrt (m : ℝ) * ‖b₀ - b‖) ^ 2 := by
      have h1 : ∑ i : Fin m, ‖b i - b₀ i‖ = ∑ i : Fin m, (1 : ℝ) * ‖(b₀ - b) i‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [one_mul, PiLp.sub_apply, norm_sub_rev]
      rw [h1, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), PiLp.norm_sq_eq_of_L2]
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin m ↦ (1 : ℝ)) (fun i : Fin m ↦ ‖(b₀ - b) i‖)
    have hcs : ∑ i : Fin m, ‖b i - b₀ i‖ ≤ Real.sqrt (m : ℝ) * ‖b₀ - b‖ :=
      le_of_sq_le_sq hcs_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    have hsum := gmwpObj_le_add_sum_norm_sub hF_cpt hF_conv hF_int x b₀ b
    have hmul := mul_le_mul_of_nonneg_left hcs (setNorm_oneSidedPolar_nonneg F)
    linarith
  rw [abs_sub_le_iff]
  refine ⟨hside a₀ a, ?_⟩
  simpa only [norm_sub_rev] using hside a a₀

/-- Explicit Lipschitz inequality $|\mathcal{V}(a_0) - \mathcal{V}(a)| \le \sqrt{m} \|F^\circ\|
\|a_0 - a\|$ for the optimal value function of GMWP. -/
theorem abs_gmwpOptVal_sub_le
    (a₀ a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))) :
    |gmwpOptVal (k := k) F a₀ - gmwpOptVal (k := k) F a| ≤
      Real.sqrt (m : ℝ) * setNorm (InnerProductSpace.oneSidedPolar F) * ‖a₀ - a‖ := by
  have hside : ∀ b₀ b : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)),
      gmwpOptVal (k := k) F b₀ - gmwpOptVal (k := k) F b ≤
        Real.sqrt (m : ℝ) * setNorm (InnerProductSpace.oneSidedPolar F) * ‖b₀ - b‖ := fun b₀ b ↦ by
    obtain ⟨x, hx⟩ := nonempty_gmwpGlobalSol (k := k) hF_cpt hF_conv hF_int b
    calc gmwpOptVal (k := k) F b₀ - gmwpOptVal (k := k) F b
        ≤ gmwpObj F x b₀ - gmwpObj F x b :=
          sub_le_sub (gmwpOptVal_le F x b₀) (gmwpObj_eq_gmwpOptVal_of_mem hx).le
      _ ≤ |gmwpObj F x b₀ - gmwpObj F x b| := le_abs_self _
      _ ≤ Real.sqrt (m : ℝ) * setNorm (InnerProductSpace.oneSidedPolar F) * ‖b₀ - b‖ :=
          abs_gmwpObj_sub_right_le hF_cpt hF_conv hF_int x b₀ b
  rw [abs_sub_le_iff]
  refine ⟨hside a₀ a, ?_⟩
  simpa only [norm_sub_rev] using hside a a₀

/-- The optimal value function $\mathcal{V}$ of GMWP is $\sqrt{m} \|F^\circ\|$-Lipschitz continuous
on $(\mathbb{R}^n)^m$. -/
theorem lipschitzWith_gmwpOptVal :
    LipschitzWith
      (Real.toNNReal (Real.sqrt (m : ℝ) * setNorm (InnerProductSpace.oneSidedPolar F)))
      (gmwpOptVal (k := k) (m := m) F) := by
  refine LipschitzWith.of_dist_le_mul fun a₀ a ↦ ?_
  rw [Real.dist_eq, dist_eq_norm,
    Real.coe_toNNReal _ (mul_nonneg (Real.sqrt_nonneg _) (setNorm_oneSidedPolar_nonneg F))]
  exact abs_gmwpOptVal_sub_le hF_cpt hF_conv hF_int a₀ a

/-- Continuity of the real-valued optimal value function $\mathcal{V}$ of GMWP on
$(\mathbb{R}^n)^m$. -/
theorem continuous_gmwpOptVal : Continuous (gmwpOptVal (k := k) (m := m) F) :=
  (lipschitzWith_gmwpOptVal hF_cpt hF_conv hF_int).continuous

/-- Continuity of the extended-real optimal value function `paramOptValEReal (gmwpObj F)` on
$(\mathbb{R}^n)^m$. -/
theorem continuous_paramOptValEReal_gmwpObj :
    Continuous (paramOptValEReal (gmwpObj (k := k) (m := m) F)) := by
  have heq : paramOptValEReal (gmwpObj (k := k) (m := m) F) =
      fun a ↦ (gmwpOptVal (k := k) F a : EReal) :=
    funext fun a ↦ paramOptValEReal_gmwpObj F a
  rw [heq]
  exact continuous_coe_real_ereal.comp (continuous_gmwpOptVal hF_cpt hF_conv hF_int)

end ObjectiveLipschitz

/-- Epsilon-suboptimality value difference inequality
$\mathcal{V}(a_0) - \mathcal{V}(a) \le f(x, a_0) - f(x, a) + \varepsilon$ whenever
$f(x, a) \le \mathcal{V}(a) + \varepsilon$. -/
theorem gmwpOptVal_sub_le_gmwpObj_sub_add {n k m : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    {x : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n))}
    {a₀ a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hx : gmwpObj F x a ≤ gmwpOptVal (k := k) F a + ε) :
    gmwpOptVal (k := k) F a₀ - gmwpOptVal (k := k) F a ≤ gmwpObj F x a₀ - gmwpObj F x a + ε := by
  have hle := gmwpOptVal_le F x a₀
  linarith

end Papers.arxiv_2609_16703.MultiSourceWeber
