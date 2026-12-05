module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinyu Xie, Bin Zhou,
"Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear
Time-Varying Feedback", arXiv:2609.07281 (v1), https://arxiv.org/abs/2609.07281.
Original paper copyright (c) 2026 Qinyu Xie, Bin Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.07281/README.md.
-/

public import Papers.arxiv_2609_07281.ClosedLoopFlow
public import Papers.arxiv_2609_07281.TheoremOne

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Time-Varying Lyapunov Analysis and Gain Truncation for Saturated Prescribed-Time Control

This module formalizes the time-varying Lyapunov function $V(t, x) = 2 n \gamma(t) x^{\mathrm{T}}
P(\gamma(t)) x$, the certified ellipsoid $\mathscr{E}(\gamma)$, the exact Lie derivative identity
along saturated closed-loop trajectories, the global lower and sublevel upper differential bounds,
and the post-$T_{\mathrm{c}}$ gain-truncation exponential stabilization analysis (Remark 2) from
Section III.B of Xie–Zhou (*Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by
Bounded Linear Time-Varying Feedback*, `arXiv:2609.07281v1`) under standard Lean axioms:

1. **Time-varying Lyapunov candidate `lyapV` and certified ellipsoid `ellipsoid`**:
   Defines `lyapV` and `ellipsoid`, establishes semi-global inclusion
   (`exists_pos_subset_ellipsoid`) from $\lim_{\gamma \downarrow 0} P(\gamma) = 0$, and gives the
   spectral norm-ball characterization `closedBall_subset_ellipsoid_iff`.
2. **Differentiability, exact Lie derivative identity, and sandwich bounds**:
   Proves `differentiableAt_lyapV`, evaluates `systemLieDeriv_lyapV_eq` along the saturated
   closed-loop field, and establishes the two-sided Rayleigh and high-gain polynomial bounds
   `lyapV_sandwich`.
3. **Global lower and sublevel upper Lie derivative estimates**:
   Proves the global lower bound `systemLieDeriv_lyapV_lower` (with `eps1_pos`), verifies the
   linear saturation region inside the level set $\{V \le 4\}$
   (`abs_half_mul_transpose_mulVec_nestedP_le_one`), and derives the pointwise and uniform upper
   bounds `systemLieDeriv_lyapV_upper_pointwise` and `systemLieDeriv_lyapV_upper_uniform`.
4. **Gain truncation on $[0, \infty)$ (Remark 2)**:
   Defines `truncatedGamma`, proves continuity on $[0, \infty)$ (`continuousOn_truncatedGamma_Ici`),
   proves constant-gain exponential decay (`lyapV_const_decay_on_Ici`), and establishes the
   complete post-truncation global trajectory, exponential decay, origin convergence, and global
   actuator-saturation property in `remark_two_truncated_gain`.

## Main declarations

- `lyapV`, `lyapV_def`, `lyapV_apply`, `lyapV_zero`, `lyapV_nonneg`.
- `ellipsoid`, `ellipsoid_def`, `mem_ellipsoid_iff`, `lyapV_le_four_iff_mem_ellipsoid`,
  `exists_pos_subset_ellipsoid`, `closedBall_subset_ellipsoid_iff`.
- `differentiableAt_lyapV`, `systemLieDeriv_lyapV_eq`, `lyapV_sandwich`.
- `eps1_pos`, `systemLieDeriv_lyapV_lower`, `abs_half_mul_transpose_mulVec_nestedP_le_one`,
  `systemLieDeriv_lyapV_upper_pointwise`, `systemLieDeriv_lyapV_upper_uniform`.
- `truncatedGamma`, `truncatedGamma_def`, `truncatedGamma_of_lt`, `truncatedGamma_of_ge`,
  `continuousOn_truncatedGamma_Ici`, `lyapV_const_decay_on_Ici`, `remark_two_truncated_gain`.

## Source correspondence

Anchored to compiled `tac0906article.tex` (`arXiv:2609.07281v1`):
- Certified ellipsoid `\eqref{defEs}` (line 408) and Section IV closed-ball characterization
  (line 694): `ellipsoid`, `exists_pos_subset_ellipsoid`, `closedBall_subset_ellipsoid_iff`.
- Proof of Theorem 2 (`\label{theostate}`, lines 435–502): `lyapV`, `differentiableAt_lyapV`,
  `systemLieDeriv_lyapV_eq`, `lyapV_sandwich`, `eps1_pos`, `systemLieDeriv_lyapV_lower`,
  `abs_half_mul_transpose_mulVec_nestedP_le_one`, `systemLieDeriv_lyapV_upper_uniform`,
  together with the pointwise refinement from Remark 1 (`\label{remarkgama}`, lines 551–574) in
  `systemLieDeriv_lyapV_upper_pointwise`.
- Remark 2 gain truncation (lines 581–596): `truncatedGamma`, `continuousOn_truncatedGamma_Ici`,
  `lyapV_const_decay_on_Ici`, `remark_two_truncated_gain`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2609_07281

/-! ### 1. Time-Varying Lyapunov Candidate `lyapV` and Certified Ellipsoid `ellipsoid` -/

section LyapunovAndEllipsoid

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- The time-varying quadratic Lyapunov candidate
$V(t, x) = 2 n \gamma(t) x^{\mathrm{T}} P(\gamma(t)) x$ associated with the nested PLE solution
`nestedP A B`. -/
noncomputable def lyapV (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  2 * (Fintype.card n : ℝ) * γ t * (x.ofLp ⬝ᵥ (nestedP A B (γ t) *ᵥ x.ofLp))

/-- Definitional expansion of `lyapV`. -/
theorem lyapV_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ → ℝ) :
    lyapV A B γ =
      fun t x ↦ 2 * (Fintype.card n : ℝ) * γ t * (x.ofLp ⬝ᵥ (nestedP A B (γ t) *ᵥ x.ofLp)) := by
  rfl

/-- Pointwise evaluation of `lyapV`. -/
@[simp, grind =]
theorem lyapV_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ n) :
    lyapV A B γ t x =
      2 * (Fintype.card n : ℝ) * γ t * (x.ofLp ⬝ᵥ (nestedP A B (γ t) *ᵥ x.ofLp)) := by
  rfl

/-- `lyapV` vanishes at the origin `x = 0`. -/
@[grind =]
theorem lyapV_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ → ℝ) (t : ℝ) :
    lyapV A B γ t 0 = 0 := by
  simp [lyapV_apply]

/-- Nonnegativity of `lyapV` under `IsControllableClosedLHP A B` whenever `0 < γ t`. -/
theorem lyapV_nonneg {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ : ℝ → ℝ} {t : ℝ} (hγ : 0 < γ t)
    (x : EuclideanSpace ℝ n) :
    0 ≤ lyapV A B γ t x := by
  rw [lyapV_apply]
  rcases isEmpty_or_nonempty n with h_empty | h_ne
  · simp [dotProduct]
  · have hquad : 0 ≤ x.ofLp ⬝ᵥ (nestedP A B (γ t) *ᵥ x.ofLp) :=
      (posDef_nestedP hAB hγ).posSemidef.dotProduct_mulVec_nonneg x.ofLp
    exact mul_nonneg (by positivity) hquad

/-- The certified invariant ellipsoid
$\mathscr{E}(\gamma) = \{x \in \mathbb{R}^n \mid 2 n \gamma x^{\mathrm{T}} P(\gamma) x \le 4\}$. -/
noncomputable def ellipsoid (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    Set (EuclideanSpace ℝ n) :=
  {x | 2 * (Fintype.card n : ℝ) * γ * (x.ofLp ⬝ᵥ (nestedP A B γ *ᵥ x.ofLp)) ≤ 4}

/-- Definitional expansion of `ellipsoid`. -/
theorem ellipsoid_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    ellipsoid A B γ =
      {x | 2 * (Fintype.card n : ℝ) * γ * (x.ofLp ⬝ᵥ (nestedP A B γ *ᵥ x.ofLp)) ≤ 4} := by
  rfl

/-- Membership characterization for `ellipsoid`. -/
@[simp, grind =]
theorem mem_ellipsoid_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    {x : EuclideanSpace ℝ n} :
    x ∈ ellipsoid A B γ ↔
      2 * (Fintype.card n : ℝ) * γ * (x.ofLp ⬝ᵥ (nestedP A B γ *ᵥ x.ofLp)) ≤ 4 := by
  rfl

/-- Equivalence between `lyapV A B γ t x ≤ 4` and `x ∈ ellipsoid A B γ₀` when `γ t = γ₀`. -/
theorem lyapV_le_four_iff_mem_ellipsoid (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {γ : ℝ → ℝ} {t γ₀ : ℝ} (hγ : γ t = γ₀) (x : EuclideanSpace ℝ n) :
    lyapV A B γ t x ≤ 4 ↔ x ∈ ellipsoid A B γ₀ := by
  rw [lyapV_apply, mem_ellipsoid_iff, hγ]

omit [DecidableEq n] in
private lemma abs_dotProduct_mulVec_le_sum_abs_mul_norm_sq
    (M : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    |x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)| ≤ (∑ i : n, ∑ j : n, |M i j|) * ‖x‖ ^ 2 := by
  calc |x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)|
      = |∑ i : n, x.ofLp i * ∑ j : n, M i j * x.ofLp j| := rfl
    _ ≤ ∑ i : n, |x.ofLp i * ∑ j : n, M i j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : n, ∑ j : n, |M i j| * ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        calc |x.ofLp i| * |∑ j : n, M i j * x.ofLp j|
            ≤ |x.ofLp i| * ∑ j : n, |M i j * x.ofLp j| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
          _ = ∑ j : n, |M i j| * (|x.ofLp i| * |x.ofLp j|) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [abs_mul]
              ring
          _ ≤ ∑ j : n, |M i j| * ‖x‖ ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hi : |x.ofLp i| ≤ ‖x‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
              have hj : |x.ofLp j| ≤ ‖x‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
              calc |x.ofLp i| * |x.ofLp j| ≤ ‖x‖ * ‖x‖ :=
                    mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
                _ = ‖x‖ ^ 2 := (sq ‖x‖).symm
    _ = (∑ i : n, ∑ j : n, |M i j|) * ‖x‖ ^ 2 := by
        simp_rw [← Finset.sum_mul]

private lemma tendsto_finset_sum_nhds {α β ι : Type*}
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    {s : Finset ι} {f : ι → α → β} {l : Filter α} {a : ι → β}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

section NonemptyEllipsoid

variable [Nonempty n]

/-- **Semi-global ellipsoidal inclusion**: for any bounded set `Ω` in `EuclideanSpace ℝ n`, there
exists `γ₀ > 0` such that `Ω ⊆ ellipsoid A B γ₀`. -/
theorem exists_pos_subset_ellipsoid {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {Ω : Set (EuclideanSpace ℝ n)}
    (hΩ : Bornology.IsBounded Ω) :
    ∃ γ₀ > 0, Ω ⊆ ellipsoid A B γ₀ := by
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall 0
  set R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hlimP : Filter.Tendsto (nestedP A B) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nestedP_nhdsGT_zero hAB
  have hlim_abs :
      Filter.Tendsto (fun γ ↦ ∑ i : n, ∑ j : n, |nestedP A B γ i j|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hlim_sum :
        Filter.Tendsto (fun γ ↦ ∑ i : n, ∑ j : n, |nestedP A B γ i j|)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ _i : n, ∑ _j : n, (0 : ℝ))) := by
      refine tendsto_finset_sum_nhds fun i _ ↦ tendsto_finset_sum_nhds fun j _ ↦ ?_
      have hij := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlimP i) j
      have habs0 : Filter.Tendsto (fun γ ↦ |nestedP A B γ i j|)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds |(0 : ℝ)|) :=
        (continuous_abs.tendsto (0 : ℝ)).comp hij
      rwa [abs_zero] at habs0
    have h0 : (∑ _i : n, ∑ _j : n, (0 : ℝ)) = 0 := by simp
    rwa [h0] at hlim_sum
  have hlim_id : Filter.Tendsto (fun γ : ℝ ↦ γ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hlim_bound :
      Filter.Tendsto
        (fun γ ↦ 2 * (Fintype.card n : ℝ) * γ *
          (∑ i : n, ∑ j : n, |nestedP A B γ i j|) * R' ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hmul :
        Filter.Tendsto
          (fun γ ↦ 2 * (Fintype.card n : ℝ) * γ *
            (∑ i : n, ∑ j : n, |nestedP A B γ i j|) * R' ^ 2)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (2 * (Fintype.card n : ℝ) * 0 * 0 * R' ^ 2)) :=
      (((tendsto_const_nhds.mul hlim_id).mul hlim_abs).mul tendsto_const_nhds)
    simpa using hmul
  have hev : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      2 * (Fintype.card n : ℝ) * γ * (∑ i : n, ∑ j : n, |nestedP A B γ i j|) * R' ^ 2 < 4 :=
    hlim_bound.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨γ₀, hlt4, hγ₀_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨γ₀, hγ₀_pos, fun x hx ↦ ?_⟩
  rw [mem_ellipsoid_iff]
  have hx_norm : ‖x‖ ≤ R' := by
    have hxball : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    exact hxball.trans (le_max_left R 1)
  have hquad_le :
      x.ofLp ⬝ᵥ (nestedP A B γ₀ *ᵥ x.ofLp) ≤
        (∑ i : n, ∑ j : n, |nestedP A B γ₀ i j|) * R' ^ 2 := by
    refine (le_abs_self _).trans ((abs_dotProduct_mulVec_le_sum_abs_mul_norm_sq _ x).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg x) hx_norm 2
  have hpref : 0 ≤ 2 * (Fintype.card n : ℝ) * γ₀ := by positivity
  calc 2 * (Fintype.card n : ℝ) * γ₀ * (x.ofLp ⬝ᵥ (nestedP A B γ₀ *ᵥ x.ofLp))
      ≤ 2 * (Fintype.card n : ℝ) * γ₀ *
          ((∑ i : n, ∑ j : n, |nestedP A B γ₀ i j|) * R' ^ 2) :=
        mul_le_mul_of_nonneg_left hquad_le hpref
    _ = 2 * (Fintype.card n : ℝ) * γ₀ *
          (∑ i : n, ∑ j : n, |nestedP A B γ₀ i j|) * R' ^ 2 := by ring
    _ ≤ 4 := hlt4.le

/-- **Closed-ball characterization of `ellipsoid`**: for `γ₀ > 0` and `D ≥ 0`,
`Metric.closedBall 0 D ⊆ ellipsoid A B γ₀` holds iff
`2 * Fintype.card n * γ₀ * lambdaMax (nestedP A B γ₀) * D ^ 2 ≤ 4`. -/
theorem closedBall_subset_ellipsoid_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ₀ D : ℝ} (hγ₀ : 0 < γ₀) (hD : 0 ≤ D) :
    Metric.closedBall (0 : EuclideanSpace ℝ n) D ⊆ ellipsoid A B γ₀ ↔
      2 * (Fintype.card n : ℝ) * γ₀ * lambdaMax (nestedP A B γ₀) * D ^ 2 ≤ 4 := by
  constructor
  · intro hsub
    have hsymm := isSymm_nestedP A B γ₀
    let hH := Matrix.isHermitian_iff_isSymm.mpr hsymm
    have hmem : lambdaMax (nestedP A B γ₀) ∈ spectrum ℝ (nestedP A B γ₀) :=
      (isGreatest_lambdaMax_of_isSymm hsymm).1
    rw [hH.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨j, hj⟩ := hmem
    let v : EuclideanSpace ℝ n := hH.eigenvectorBasis j
    have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.norm_eq_one j
    let x : EuclideanSpace ℝ n := D • v
    have hx_norm : ‖x‖ = D := by
      rw [norm_smul, Real.norm_of_nonneg hD, hv_norm, mul_one]
    have hx_mem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ n) D := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx_norm.le
    have hx_ell := mem_ellipsoid_iff.mp (hsub hx_mem)
    have hv_eig : nestedP A B γ₀ *ᵥ v.ofLp = lambdaMax (nestedP A B γ₀) • v.ofLp := by
      rw [← hj]
      exact hH.mulVec_eigenvectorBasis j
    have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      simp only [dotProduct, ← sq]
      exact hsq
    have hx_quad : x.ofLp ⬝ᵥ (nestedP A B γ₀ *ᵥ x.ofLp) = lambdaMax (nestedP A B γ₀) * D ^ 2 := by
      have hx_ofLp : x.ofLp = D • v.ofLp := rfl
      rw [hx_ofLp, Matrix.mulVec_smul, hv_eig, smul_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, hv_dot]
      ring
    rw [hx_quad] at hx_ell
    linarith
  · intro hle x hx
    rw [mem_ellipsoid_iff]
    have hx_norm : ‖x‖ ≤ D := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hquad : x.ofLp ⬝ᵥ (nestedP A B γ₀ *ᵥ x.ofLp) ≤ lambdaMax (nestedP A B γ₀) * ‖x‖ ^ 2 :=
      quadForm_le_lambdaMax_mul_norm_sq (isSymm_nestedP A B γ₀) x
    have hlmax_nn : 0 ≤ lambdaMax (nestedP A B γ₀) :=
      (lambdaMin_pos_of_posDef (posDef_nestedP hAB hγ₀)).le.trans
        (lambdaMin_le_lambdaMax_of_isSymm (isSymm_nestedP A B γ₀))
    have hquad_D : x.ofLp ⬝ᵥ (nestedP A B γ₀ *ᵥ x.ofLp) ≤ lambdaMax (nestedP A B γ₀) * D ^ 2 :=
      hquad.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx_norm 2) hlmax_nn)
    have hmul :=
      mul_le_mul_of_nonneg_left hquad_D (by positivity : 0 ≤ 2 * (Fintype.card n : ℝ) * γ₀)
    linarith

end NonemptyEllipsoid

end LyapunovAndEllipsoid

/-! ### 2. Differentiability, Exact Lie Derivative Identity, and Sandwich Bounds -/

section DifferentiabilityLieDerivAndSandwich

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]

private lemma hasDerivAt_nestedP_comp {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ : ℝ → ℝ} {t dγ : ℝ}
    (hγ_pos : 0 < γ t) (hγ_deriv : HasDerivAt γ dγ t) :
    HasDerivAt (fun s ↦ nestedP A B (γ s)) (dγ • nestedPDeriv A B (γ t)) t := by
  open scoped Matrix.Norms.Elementwise in
  exact (hasDerivAt_nestedP hAB hγ_pos).scomp t hγ_deriv

/-- Total differentiability of `Function.uncurry (lyapV A B γ)` at `(t, x)` whenever `γ` is
positive and differentiable at `t`. -/
theorem differentiableAt_lyapV {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ : ℝ → ℝ} {t dγ : ℝ}
    (hγ_pos : 0 < γ t) (hγ_deriv : HasDerivAt γ dγ t) (x : EuclideanSpace ℝ n) :
    DifferentiableAt ℝ (Function.uncurry (lyapV A B γ)) (t, x) := by
  have hg : HasDerivAt (fun s ↦ 2 * (Fintype.card n : ℝ) * γ s)
      (2 * (Fintype.card n : ℝ) * dγ) t := hγ_deriv.const_mul _
  have hP := hasDerivAt_nestedP_comp hAB hγ_pos hγ_deriv
  rw [lyapV_def]
  exact differentiableAt_quadForm x (isSymm_nestedP A B (γ t)) hg hP

omit [Nonempty n] in
private lemma sum_sq_transpose_mulVec_nestedP {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (γ : ℝ) (w : n → ℝ) :
    ∑ i : m, ((Bᵀ *ᵥ (nestedP A B γ *ᵥ w)) i) ^ 2 =
      w ⬝ᵥ ((nestedP A B γ * B * Bᵀ * nestedP A B γ) *ᵥ w) := by
  set P := nestedP A B γ
  set v : m → ℝ := Bᵀ *ᵥ (P *ᵥ w)
  have hdot : (∑ i : m, (v i) ^ 2) = v ⬝ᵥ v := by
    simp only [dotProduct, sq]
  rw [hdot]
  symm
  calc w ⬝ᵥ ((P * B * Bᵀ * P) *ᵥ w)
      = w ⬝ᵥ (P *ᵥ (B *ᵥ (Bᵀ *ᵥ (P *ᵥ w)))) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (w ᵥ* P) ⬝ᵥ (B *ᵥ v) := Matrix.dotProduct_mulVec _ _ _
    _ = (Pᵀ *ᵥ w) ⬝ᵥ (B *ᵥ v) := by rw [Matrix.mulVec_transpose]
    _ = (P *ᵥ w) ⬝ᵥ (B *ᵥ v) := by rw [(isSymm_nestedP A B γ).eq]
    _ = ((P *ᵥ w) ᵥ* B) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
    _ = v ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]

/-- **Exact Lie derivative identity** for `lyapV A B γ` along the saturated closed-loop vector
field `closedLoopField A B (saturatedFeedback A B γ η)` on `[0, T)`. -/
theorem systemLieDeriv_lyapV_eq {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ : ℝ → ℝ} {η T t dγ : ℝ}
    (ht : t ∈ Set.Ico 0 T) (hγ_pos : 0 < γ t) (hγ_deriv : HasDerivAt γ dγ t)
    (x : EuclideanSpace ℝ n) :
    systemLieDeriv (lyapV A B γ) (closedLoopField A B (saturatedFeedback A B γ η)) T t x =
      2 * (Fintype.card n : ℝ) * dγ * (x.ofLp ⬝ᵥ (nestedP A B (γ t) *ᵥ x.ofLp)) +
      2 * (Fintype.card n : ℝ) * γ t * dγ *
        (x.ofLp ⬝ᵥ (nestedPDeriv A B (γ t) *ᵥ x.ofLp)) +
      2 * (Fintype.card n : ℝ) * γ t *
        (x.ofLp ⬝ᵥ ((Aᵀ * nestedP A B (γ t) + nestedP A B (γ t) * A) *ᵥ x.ofLp)) -
      4 * (Fintype.card n : ℝ) * γ t *
        ∑ i : m, (Bᵀ *ᵥ (nestedP A B (γ t) *ᵥ x.ofLp)) i *
          scalarSat ((1 / 2 + η) * (Bᵀ *ᵥ (nestedP A B (γ t) *ᵥ x.ofLp)) i) := by
  set P := nestedP A B (γ t)
  set P' := nestedPDeriv A B (γ t)
  set N : ℝ := (Fintype.card n : ℝ)
  have hg : HasDerivAt (fun s ↦ 2 * N * γ s) (2 * N * dγ) t := hγ_deriv.const_mul _
  have hP := hasDerivAt_nestedP_comp hAB hγ_pos hγ_deriv
  have hquad := systemLieDeriv_eq_of_quadForm (closedLoopField A B (saturatedFeedback A B γ η))
    ht x (isSymm_nestedP A B (γ t)) hg hP
  change systemLieDeriv (fun s y ↦ 2 * N * γ s * (y.ofLp ⬝ᵥ (nestedP A B (γ s) *ᵥ y.ofLp)))
      (closedLoopField A B (saturatedFeedback A B γ η)) T t x = _ at hquad
  rw [lyapV_def, hquad]
  have hdP_smul : x.ofLp ⬝ᵥ ((dγ • P') *ᵥ x.ofLp) = dγ * (x.ofLp ⬝ᵥ (P' *ᵥ x.ofLp)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hA_symm : 2 * ((A *ᵥ x.ofLp) ⬝ᵥ (P *ᵥ x.ofLp)) =
      x.ofLp ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x.ofLp) := by
    have h1 : (A *ᵥ x.ofLp) ⬝ᵥ (P *ᵥ x.ofLp) = x.ofLp ⬝ᵥ ((Aᵀ * P) *ᵥ x.ofLp) := by
      calc (A *ᵥ x.ofLp) ⬝ᵥ (P *ᵥ x.ofLp)
          = (x.ofLp ᵥ* Aᵀ) ⬝ᵥ (P *ᵥ x.ofLp) := by rw [← Matrix.vecMul_transpose]
        _ = x.ofLp ⬝ᵥ (Aᵀ *ᵥ (P *ᵥ x.ofLp)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = x.ofLp ⬝ᵥ ((Aᵀ * P) *ᵥ x.ofLp) := by rw [Matrix.mulVec_mulVec]
    have h2 : (A *ᵥ x.ofLp) ⬝ᵥ (P *ᵥ x.ofLp) = x.ofLp ⬝ᵥ ((P * A) *ᵥ x.ofLp) := by
      calc (A *ᵥ x.ofLp) ⬝ᵥ (P *ᵥ x.ofLp)
          = (P *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) := dotProduct_comm _ _
        _ = (x.ofLp ᵥ* Pᵀ) ⬝ᵥ (A *ᵥ x.ofLp) := by rw [← Matrix.vecMul_transpose]
        _ = (x.ofLp ᵥ* P) ⬝ᵥ (A *ᵥ x.ofLp) := by rw [(isSymm_nestedP A B (γ t)).eq]
        _ = x.ofLp ⬝ᵥ (P *ᵥ (A *ᵥ x.ofLp)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = x.ofLp ⬝ᵥ ((P * A) *ᵥ x.ofLp) := by rw [Matrix.mulVec_mulVec]
    rw [Matrix.add_mulVec, dotProduct_add, ← h1, ← h2]
    ring
  have hB_sat :
      (B *ᵥ (stdSaturation (saturatedFeedback A B γ η t x)).ofLp) ⬝ᵥ (P *ᵥ x.ofLp) =
        -∑ i : m, (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i *
          scalarSat ((1 / 2 + η) * (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i) := by
    calc (B *ᵥ (stdSaturation (saturatedFeedback A B γ η t x)).ofLp) ⬝ᵥ (P *ᵥ x.ofLp)
        = ((stdSaturation (saturatedFeedback A B γ η t x)).ofLp ᵥ* Bᵀ) ⬝ᵥ (P *ᵥ x.ofLp) := by
          rw [← Matrix.vecMul_transpose]
      _ = (stdSaturation (saturatedFeedback A B γ η t x)).ofLp ⬝ᵥ (Bᵀ *ᵥ (P *ᵥ x.ofLp)) :=
          (Matrix.dotProduct_mulVec _ _ _).symm
      _ = ∑ i : m,
            scalarSat (-(1 / 2 + η) * (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i) * (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i := by
          simp only [dotProduct, stdSaturation_ofLp_apply, saturatedFeedback_apply,
            PiLp.smul_apply, smul_eq_mul, neg_mul]
          rfl
      _ = -∑ i : m, (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i *
            scalarSat ((1 / 2 + η) * (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [neg_mul, scalarSat_neg, neg_mul, mul_comm]
  have hf_dot :
      2 * ((closedLoopField A B (saturatedFeedback A B γ η) t x).ofLp ⬝ᵥ (P *ᵥ x.ofLp)) =
        x.ofLp ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x.ofLp) -
          2 * ∑ i : m, (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i *
            scalarSat ((1 / 2 + η) * (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i) := by
    simp only [closedLoopField_apply, WithLp.ofLp_add, add_dotProduct]
    change 2 * ((A *ᵥ x.ofLp) ⬝ᵥ (P *ᵥ x.ofLp) +
        (B *ᵥ (stdSaturation (saturatedFeedback A B γ η t x)).ofLp) ⬝ᵥ (P *ᵥ x.ofLp)) = _
    rw [mul_add, hA_symm, hB_sat]
    ring
  rw [hdP_smul, show 2 * (2 * N * γ t) *
      ((closedLoopField A B (saturatedFeedback A B γ η) t x).ofLp ⬝ᵥ (P *ᵥ x.ofLp)) =
      (2 * N * γ t) *
        (2 * ((closedLoopField A B (saturatedFeedback A B γ η) t x).ofLp ⬝ᵥ (P *ᵥ x.ofLp))) by
      ring,
    hf_dot]
  ring

open scoped Matrix.Norms.L2Operator in
/-- **Two-sided quadratic sandwich bounds** for `lyapV A B γ t x` using Loewner monotonicity at
`γ₀ ≤ γ t` and the high-gain polynomial norm bound on `nestedP`. -/
theorem lyapV_sandwich {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ : ℝ → ℝ} {γ₀ φ t : ℝ}
    (hγ₀ : 0 < γ₀) (hγ_ge : γ₀ ≤ γ t)
    (hφ : ∀ s ≥ γ₀, ‖nestedP A B s‖ ≤ φ * s ^ (2 * controllabilityIndex A B - 1))
    (x : EuclideanSpace ℝ n) :
    (2 * (Fintype.card n : ℝ) * γ₀ * lambdaMin (nestedP A B γ₀)) * ‖x‖ ^ 2 ≤
        lyapV A B γ t x ∧
      lyapV A B γ t x ≤
        (2 * (Fintype.card n : ℝ) * φ * (γ t) ^ (2 * controllabilityIndex A B)) * ‖x‖ ^ 2 := by
  have hγt_pos : 0 < γ t := lt_of_lt_of_le hγ₀ hγ_ge
  have hN_nn : 0 ≤ (Fintype.card n : ℝ) := Nat.cast_nonneg _
  rw [lyapV_apply]
  constructor
  · have hray := lambdaMin_nestedP_mul_norm_sq_le_of_le hAB hγ₀ hγ_ge x
    have hlmin_nn : 0 ≤ lambdaMin (nestedP A B γ₀) :=
      (lambdaMin_pos_of_posDef (posDef_nestedP hAB hγ₀)).le
    have hstep1 :
        2 * (Fintype.card n : ℝ) * γ₀ * (lambdaMin (nestedP A B γ₀) * ‖x‖ ^ 2) ≤
          2 * (Fintype.card n : ℝ) * γ t * (lambdaMin (nestedP A B γ₀) * ‖x‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hlmin_nn (sq_nonneg ‖x‖))
      exact mul_le_mul_of_nonneg_left hγ_ge (by positivity)
    have hstep2 :
        2 * (Fintype.card n : ℝ) * γ t * (lambdaMin (nestedP A B γ₀) * ‖x‖ ^ 2) ≤
          2 * (Fintype.card n : ℝ) * γ t * (x.ofLp ⬝ᵥ (nestedP A B (γ t) *ᵥ x.ofLp)) :=
      mul_le_mul_of_nonneg_left hray (by positivity)
    calc (2 * (Fintype.card n : ℝ) * γ₀ * lambdaMin (nestedP A B γ₀)) * ‖x‖ ^ 2
        = 2 * (Fintype.card n : ℝ) * γ₀ * (lambdaMin (nestedP A B γ₀) * ‖x‖ ^ 2) := by ring
      _ ≤ 2 * (Fintype.card n : ℝ) * γ t * (x.ofLp ⬝ᵥ (nestedP A B (γ t) *ᵥ x.ofLp)) :=
          hstep1.trans hstep2
  · have hμc : 1 ≤ controllabilityIndex A B :=
      one_le_controllabilityIndex_of_isControllable (isControllableClosedLHP_iff.mp hAB).1
    have hexp : 2 * controllabilityIndex A B - 1 + 1 = 2 * controllabilityIndex A B := by omega
    have hquad : x.ofLp ⬝ᵥ (nestedP A B (γ t) *ᵥ x.ofLp) ≤
        lambdaMax (nestedP A B (γ t)) * ‖x‖ ^ 2 :=
      quadForm_le_lambdaMax_mul_norm_sq (isSymm_nestedP A B (γ t)) x
    have hlmax :
        lambdaMax (nestedP A B (γ t)) ≤ φ * (γ t) ^ (2 * controllabilityIndex A B - 1) := by
      rw [lambdaMax_eq_l2_opNorm_of_posSemidef (posDef_nestedP hAB hγt_pos).posSemidef]
      exact hφ (γ t) hγ_ge
    have hquad_le : x.ofLp ⬝ᵥ (nestedP A B (γ t) *ᵥ x.ofLp) ≤
        φ * (γ t) ^ (2 * controllabilityIndex A B - 1) * ‖x‖ ^ 2 :=
      hquad.trans (mul_le_mul_of_nonneg_right hlmax (sq_nonneg ‖x‖))
    calc 2 * (Fintype.card n : ℝ) * γ t * (x.ofLp ⬝ᵥ (nestedP A B (γ t) *ᵥ x.ofLp))
        ≤ 2 * (Fintype.card n : ℝ) * γ t *
            (φ * (γ t) ^ (2 * controllabilityIndex A B - 1) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hquad_le (by positivity)
      _ = 2 * (Fintype.card n : ℝ) * φ *
            ((γ t) ^ (2 * controllabilityIndex A B - 1) * γ t) * ‖x‖ ^ 2 := by ring
      _ = (2 * (Fintype.card n : ℝ) * φ * (γ t) ^ (2 * controllabilityIndex A B)) * ‖x‖ ^ 2 := by
          rw [← pow_succ, hexp]

end DifferentiabilityLieDerivAndSandwich

/-! ### 3. Global Lower and Sublevel Upper Lie Derivative Bounds -/

section LieDerivativeBounds

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]

/-- Positivity of the global lower-bound rate constant
`ε₁ = 4 * η * Fintype.card n + k - k * minEigenvalueRe A / γ₀`. -/
theorem eps1_pos {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {η γ₀ k : ℝ}
    (hη : 0 ≤ η) (hγ₀ : 0 < γ₀) (hk : 0 < k) :
    0 < 4 * η * (Fintype.card n : ℝ) + k - k * minEigenvalueRe A / γ₀ := by
  have hmin : minEigenvalueRe A ≤ 0 := hAB.minEigenvalueRe_nonpos
  have h1 : 0 ≤ 4 * η * (Fintype.card n : ℝ) := by positivity
  have h2 : k * minEigenvalueRe A / γ₀ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk.le hmin) hγ₀.le
  linarith

/-- **Global Lie derivative lower bound**: for any nondecreasing differentiable schedule `γ` with
`γ₀ ≤ γ t`, `systemLieDeriv (lyapV A B γ) ... ≥ -ε₁ * γ t * lyapV A B γ t x` holds globally on
`EuclideanSpace ℝ n`. -/
theorem systemLieDeriv_lyapV_lower {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ : ℝ → ℝ} {η γ₀ k T t dγ : ℝ}
    (hη : 0 ≤ η) (hγ₀ : 0 < γ₀) (hk_pos : 0 < k)
    (hk_ric : ∀ s > 0,
      ((Aᵀ * nestedP A B s + nestedP A B s * A - nestedP A B s * B * Bᵀ * nestedP A B s) -
        (-(k * (s - minEigenvalueRe A))) • nestedP A B s).PosSemidef)
    (ht : t ∈ Set.Ico 0 T) (hγ_pos : 0 < γ t) (hγ_ge : γ₀ ≤ γ t)
    (hγ_deriv : HasDerivAt γ dγ t) (hdγ : 0 ≤ dγ) (x : EuclideanSpace ℝ n) :
    -((4 * η * (Fintype.card n : ℝ) + k - k * minEigenvalueRe A / γ₀) * γ t) *
        lyapV A B γ t x ≤
      systemLieDeriv (lyapV A B γ) (closedLoopField A B (saturatedFeedback A B γ η)) T t x := by
  set P := nestedP A B (γ t)
  set P' := nestedPDeriv A B (γ t)
  set N : ℝ := (Fintype.card n : ℝ)
  set qP : ℝ := x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)
  set qP' : ℝ := x.ofLp ⬝ᵥ (P' *ᵥ x.ofLp)
  set qPBBP : ℝ := x.ofLp ⬝ᵥ ((P * B * Bᵀ * P) *ᵥ x.ofLp)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hqP_nn : 0 ≤ qP := (posDef_nestedP hAB hγ_pos).posSemidef.dotProduct_mulVec_nonneg x.ofLp
  have hqP'_nn : 0 ≤ qP' :=
    (posDef_nestedPDeriv hAB hγ_pos).posSemidef.dotProduct_mulVec_nonneg x.ofLp
  have h1 : 0 ≤ 2 * N * dγ * qP := by positivity
  have h2 : 0 ≤ 2 * N * γ t * dγ * qP' := by positivity
  have hsat_sum :
      ∑ i : m, (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i * scalarSat ((1 / 2 + η) * (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i) ≤
        (1 / 2 + η) * qPBBP := by
    have hpt :
        ∑ i : m, (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i * scalarSat ((1 / 2 + η) * (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i) ≤
          ∑ i : m, (1 / 2 + η) * ((Bᵀ *ᵥ (P *ᵥ x.ofLp)) i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_scalarSat_le_mul_sq (by linarith) _
    refine hpt.trans_eq ?_
    rw [← Finset.mul_sum, sum_sq_transpose_mulVec_nestedP]
  have hric_psd := (hk_ric (γ t) hγ_pos).dotProduct_mulVec_nonneg x.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at hric_psd
  change -(k * (γ t - minEigenvalueRe A)) * qP ≤
    x.ofLp ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x.ofLp) - qPBBP at hric_psd
  have htrace_psd :=
    (posSemidef_two_card_smul_nestedP_sub_mul hAB hγ_pos).dotProduct_mulVec_nonneg x.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at htrace_psd
  change qPBBP ≤ 2 * N * γ t * qP at htrace_psd
  have hmin : minEigenvalueRe A ≤ 0 := hAB.minEigenvalueRe_nonpos
  have hinv_le : (γ t)⁻¹ ≤ γ₀⁻¹ := inv_anti₀ hγ₀ hγ_ge
  have hkmin_nn : 0 ≤ -(k * minEigenvalueRe A) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hk_pos.le hmin)
  have hdiv_le : -(k * minEigenvalueRe A) / γ t ≤ -(k * minEigenvalueRe A) / γ₀ := by
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_le hkmin_nn
  have hsat_scaled :
      -(4 * N * γ t * ((1 / 2 + η) * qPBBP)) ≤
        -(4 * N * γ t * ∑ i : m, (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i *
          scalarSat ((1 / 2 + η) * (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i)) :=
    neg_le_neg (mul_le_mul_of_nonneg_left hsat_sum (by positivity))
  have hric_scaled :
      2 * N * γ t * (-(k * (γ t - minEigenvalueRe A)) * qP) ≤
        2 * N * γ t * (x.ofLp ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x.ofLp) - qPBBP) :=
    mul_le_mul_of_nonneg_left hric_psd (by positivity)
  have hPBBP_scaled : -(4 * η * N * γ t * (2 * N * γ t * qP)) ≤ -(4 * η * N * γ t * qPBBP) :=
    neg_le_neg (mul_le_mul_of_nonneg_left htrace_psd (by positivity))
  have hk_term_le :
      -((k - k * minEigenvalueRe A / γ₀) * γ t) * (2 * N * γ t * qP) ≤
        2 * N * γ t * (-(k * (γ t - minEigenvalueRe A)) * qP) := by
    have hdiff_cancel : -(k * minEigenvalueRe A) / γ t * γ t = -(k * minEigenvalueRe A) := by
      field_simp [hγ_pos.ne']
    have hmul_div : -(k * minEigenvalueRe A) / γ t * γ t ≤ -(k * minEigenvalueRe A) / γ₀ * γ t :=
      mul_le_mul_of_nonneg_right hdiv_le hγ_pos.le
    have hcoeff : k * (γ t - minEigenvalueRe A) ≤ (k - k * minEigenvalueRe A / γ₀) * γ t := by
      have h1 : (k - k * minEigenvalueRe A / γ₀) * γ t =
          k * γ t + (-(k * minEigenvalueRe A) / γ₀) * γ t := by ring
      have h2 : k * (γ t - minEigenvalueRe A) = k * γ t + -(k * minEigenvalueRe A) := by ring
      rw [h1, h2]
      linarith [hdiff_cancel, hmul_div]
    have hprod : k * (γ t - minEigenvalueRe A) * (2 * N * γ t * qP) ≤
        (k - k * minEigenvalueRe A / γ₀) * γ t * (2 * N * γ t * qP) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    linarith
  rw [systemLieDeriv_lyapV_eq hAB ht hγ_pos hγ_deriv x, lyapV_apply]
  have hmain :
      -(4 * η * N * γ t * (2 * N * γ t * qP)) +
          -((k - k * minEigenvalueRe A / γ₀) * γ t) * (2 * N * γ t * qP) ≤
        2 * N * γ t * (x.ofLp ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x.ofLp)) -
          4 * N * γ t * ∑ i : m, (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i *
            scalarSat ((1 / 2 + η) * (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i) := by
    calc -(4 * η * N * γ t * (2 * N * γ t * qP)) +
            -((k - k * minEigenvalueRe A / γ₀) * γ t) * (2 * N * γ t * qP)
        ≤ -(4 * η * N * γ t * qPBBP) +
            2 * N * γ t * (-(k * (γ t - minEigenvalueRe A)) * qP) :=
          add_le_add hPBBP_scaled hk_term_le
      _ ≤ -(4 * η * N * γ t * qPBBP) +
            2 * N * γ t * (x.ofLp ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x.ofLp) - qPBBP) :=
          add_le_add le_rfl hric_scaled
      _ = 2 * N * γ t * (x.ofLp ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x.ofLp)) -
            4 * N * γ t * ((1 / 2 + η) * qPBBP) := by ring
      _ ≤ 2 * N * γ t * (x.ofLp ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x.ofLp)) -
            4 * N * γ t * ∑ i : m, (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i *
              scalarSat ((1 / 2 + η) * (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i) := by
          linarith [hsat_scaled]
  change -((4 * η * N + k - k * minEigenvalueRe A / γ₀) * γ t) * (2 * N * γ t * qP) ≤
    2 * N * dγ * qP + 2 * N * γ t * dγ * qP' +
      2 * N * γ t * (x.ofLp ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x.ofLp)) -
      4 * N * γ t * ∑ i : m, (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i *
        scalarSat ((1 / 2 + η) * (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i)
  linarith [h1, h2, hmain]

/-- **Unsaturated control certification inside `{V ≤ 4}`**: if
`2 * Fintype.card n * γ * (x.ofLp ⬝ᵥ (nestedP A B γ *ᵥ x.ofLp)) ≤ 4`, then
`|(1 / 2) * (Bᵀ *ᵥ (nestedP A B γ *ᵥ x.ofLp)) i| ≤ 1` for every input channel `i : m`. -/
theorem abs_half_mul_transpose_mulVec_nestedP_le_one
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : IsControllableClosedLHP A B)
    {γ : ℝ} (hγ : 0 < γ) {x : EuclideanSpace ℝ n}
    (hV4 : 2 * (Fintype.card n : ℝ) * γ * (x.ofLp ⬝ᵥ (nestedP A B γ *ᵥ x.ofLp)) ≤ 4) :
    ∀ i : m, |(1 / 2 : ℝ) * (Bᵀ *ᵥ (nestedP A B γ *ᵥ x.ofLp)) i| ≤ 1 := by
  intro i
  rw [← sq_le_one_iff_abs_le_one]
  have hsq_le : ((Bᵀ *ᵥ (nestedP A B γ *ᵥ x.ofLp)) i) ^ 2 ≤
      ∑ j : m, ((Bᵀ *ᵥ (nestedP A B γ *ᵥ x.ofLp)) j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [sum_sq_transpose_mulVec_nestedP] at hsq_le
  have htrace_psd :=
    (posSemidef_two_card_smul_nestedP_sub_mul hAB hγ).dotProduct_mulVec_nonneg x.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at htrace_psd
  calc ((1 / 2 : ℝ) * (Bᵀ *ᵥ (nestedP A B γ *ᵥ x.ofLp)) i) ^ 2
      = (1 / 4 : ℝ) * ((Bᵀ *ᵥ (nestedP A B γ *ᵥ x.ofLp)) i) ^ 2 := by ring
    _ ≤ (1 / 4 : ℝ) * (x.ofLp ⬝ᵥ ((nestedP A B γ * B * Bᵀ * nestedP A B γ) *ᵥ x.ofLp)) :=
        mul_le_mul_of_nonneg_left hsq_le (by norm_num)
    _ ≤ (1 / 4 : ℝ) *
          (2 * (Fintype.card n : ℝ) * γ * (x.ofLp ⬝ᵥ (nestedP A B γ *ᵥ x.ofLp))) :=
        mul_le_mul_of_nonneg_left htrace_psd (by norm_num)
    _ ≤ (1 / 4 : ℝ) * 4 := mul_le_mul_of_nonneg_left hV4 (by norm_num)
    _ = 1 := by norm_num

/-- **Pointwise sublevel Lie derivative upper bound** inside `{x | lyapV A B γ t x ≤ 4}` using
the pointwise derivative factor `nestedPFactor A B (γ t)`. -/
theorem systemLieDeriv_lyapV_upper_pointwise {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ : ℝ → ℝ} {η T t dγ : ℝ} {x : EuclideanSpace ℝ n}
    (hη : 0 ≤ η) (ht : t ∈ Set.Ico 0 T) (hγ_pos : 0 < γ t)
    (hγ_deriv : HasDerivAt γ dγ t) (hdγ : 0 ≤ dγ) (hV4 : lyapV A B γ t x ≤ 4) :
    systemLieDeriv (lyapV A B γ) (closedLoopField A B (saturatedFeedback A B γ η)) T t x ≤
      (((1 + nestedPFactor A B (γ t) / (2 * (Fintype.card n : ℝ))) / γ t) * dγ - γ t) *
        lyapV A B γ t x := by
  set P := nestedP A B (γ t)
  set P' := nestedPDeriv A B (γ t)
  set N : ℝ := (Fintype.card n : ℝ)
  set qP : ℝ := x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)
  set qP' : ℝ := x.ofLp ⬝ᵥ (P' *ᵥ x.ofLp)
  set qPBBP : ℝ := x.ofLp ⬝ᵥ ((P * B * Bᵀ * P) *ᵥ x.ofLp)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have habs_le := abs_half_mul_transpose_mulVec_nestedP_le_one hAB hγ_pos
    (by simpa [lyapV_apply] using hV4)
  have hsat_sum :
      (1 / 2 : ℝ) * qPBBP ≤
        ∑ i : m, (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i *
          scalarSat ((1 / 2 + η) * (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i) := by
    have hpt :
        ∑ i : m, (1 / 2 : ℝ) * ((Bᵀ *ᵥ (P *ᵥ x.ofLp)) i) ^ 2 ≤
          ∑ i : m, (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i *
            scalarSat ((1 / 2 + η) * (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hmono := mul_scalarSat_mono_gain (a := 1 / 2) (b := 1 / 2 + η)
        (by norm_num) (by linarith) ((Bᵀ *ᵥ (P *ᵥ x.ofLp)) i)
      rwa [scalarSat_of_abs_le_one (habs_le i), show (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i *
          ((1 / 2 : ℝ) * (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i) =
          (1 / 2 : ℝ) * ((Bᵀ *ᵥ (P *ᵥ x.ofLp)) i) ^ 2 by ring] at hmono
    refine le_trans ?_ hpt
    rw [← Finset.mul_sum, sum_sq_transpose_mulVec_nestedP]
  have hric_psd :=
    (posSemidef_neg_smul_nestedP_sub_riccati hAB hγ_pos).dotProduct_mulVec_nonneg x.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_neg, dotProduct_smul, smul_eq_mul, sub_nonneg] at hric_psd
  change x.ofLp ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x.ofLp) - qPBBP ≤ -(γ t * qP) at hric_psd
  have hdP_psd :=
    (posSemidef_div_nestedPFactor_smul_nestedP_sub_nestedPDeriv hAB hγ_pos).dotProduct_mulVec_nonneg
      x.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at hdP_psd
  change qP' ≤ nestedPFactor A B (γ t) / (2 * N * γ t) * qP at hdP_psd
  have hsat_scaled :
      -(4 * N * γ t * ∑ i : m, (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i *
          scalarSat ((1 / 2 + η) * (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i)) ≤
        -(2 * N * γ t * qPBBP) := by
    have hmul := mul_le_mul_of_nonneg_left hsat_sum (by positivity : 0 ≤ 4 * N * γ t)
    linarith
  have hric_scaled :
      2 * N * γ t * (x.ofLp ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x.ofLp) - qPBBP) ≤
        -(γ t * (2 * N * γ t * qP)) := by
    have hmul := mul_le_mul_of_nonneg_left hric_psd (by positivity : 0 ≤ 2 * N * γ t)
    exact hmul.trans_eq (by ring)
  have hdP_scaled :
      2 * N * γ t * dγ * qP' ≤
        nestedPFactor A B (γ t) / (2 * N) / γ t * dγ * (2 * N * γ t * qP) := by
    have hmul := mul_le_mul_of_nonneg_left hdP_psd (by positivity : 0 ≤ 2 * N * γ t * dγ)
    have hid :
        2 * N * γ t * dγ * (nestedPFactor A B (γ t) / (2 * N * γ t) * qP) =
          nestedPFactor A B (γ t) / (2 * N) / γ t * dγ * (2 * N * γ t * qP) := by
      field_simp [hN_pos.ne', hγ_pos.ne']
    exact hmul.trans_eq hid
  have hfirst : 2 * N * dγ * qP = (1 / γ t) * dγ * (2 * N * γ t * qP) := by
    field_simp [hγ_pos.ne']
  rw [systemLieDeriv_lyapV_eq hAB ht hγ_pos hγ_deriv x, lyapV_apply]
  change 2 * N * dγ * qP + 2 * N * γ t * dγ * qP' +
      2 * N * γ t * (x.ofLp ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x.ofLp)) -
      4 * N * γ t * ∑ i : m, (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i *
        scalarSat ((1 / 2 + η) * (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i) ≤
    (((1 + nestedPFactor A B (γ t) / (2 * N)) / γ t) * dγ - γ t) * (2 * N * γ t * qP)
  have hric_combined :
      2 * N * γ t * (x.ofLp ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x.ofLp)) -
          4 * N * γ t * ∑ i : m, (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i *
            scalarSat ((1 / 2 + η) * (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i) ≤
        -(γ t * (2 * N * γ t * qP)) := by
    have h1 :
        2 * N * γ t * (x.ofLp ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x.ofLp)) -
            4 * N * γ t * ∑ i : m, (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i *
              scalarSat ((1 / 2 + η) * (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i) ≤
          2 * N * γ t * (x.ofLp ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x.ofLp) - qPBBP) := by
      linarith [hsat_scaled]
    exact h1.trans hric_scaled
  have htot :
      2 * N * dγ * qP + 2 * N * γ t * dγ * qP' +
          2 * N * γ t * (x.ofLp ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x.ofLp)) -
          4 * N * γ t * ∑ i : m, (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i *
            scalarSat ((1 / 2 + η) * (Bᵀ *ᵥ (P *ᵥ x.ofLp)) i) ≤
        (1 / γ t) * dγ * (2 * N * γ t * qP) +
          nestedPFactor A B (γ t) / (2 * N) / γ t * dγ * (2 * N * γ t * qP) -
          γ t * (2 * N * γ t * qP) := by
    linarith [hfirst, hdP_scaled, hric_combined]
  refine htot.trans_eq ?_
  ring

/-- **Uniform sublevel Lie derivative upper bound** inside `{x | lyapV A B γ t x ≤ 4}` using the
uniform constant `nestedPDeltaC A B`. -/
theorem systemLieDeriv_lyapV_upper_uniform {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) {γ : ℝ → ℝ} {η T t dγ : ℝ} {x : EuclideanSpace ℝ n}
    (hη : 0 ≤ η) (ht : t ∈ Set.Ico 0 T) (hγ_pos : 0 < γ t)
    (hγ_deriv : HasDerivAt γ dγ t) (hdγ : 0 ≤ dγ) (hV4 : lyapV A B γ t x ≤ 4) :
    systemLieDeriv (lyapV A B γ) (closedLoopField A B (saturatedFeedback A B γ η)) T t x ≤
      (((2 * (Fintype.card n : ℝ) + nestedPDeltaC A B) /
          (2 * (Fintype.card n : ℝ) * γ t)) * dγ - γ t) *
        lyapV A B γ t x := by
  have hpt := systemLieDeriv_lyapV_upper_pointwise hAB hη ht hγ_pos hγ_deriv hdγ hV4
  have hN_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hf_le := nestedPFactor_le_nestedPDeltaC A B (γ t)
  have hV_nn : 0 ≤ lyapV A B γ t x := lyapV_nonneg hAB hγ_pos x
  have hcoeff :
      ((1 + nestedPFactor A B (γ t) / (2 * (Fintype.card n : ℝ))) / γ t) * dγ - γ t ≤
        ((2 * (Fintype.card n : ℝ) + nestedPDeltaC A B) /
          (2 * (Fintype.card n : ℝ) * γ t)) * dγ - γ t := by
    have hdiv : (1 + nestedPFactor A B (γ t) / (2 * (Fintype.card n : ℝ))) / γ t ≤
        (2 * (Fintype.card n : ℝ) + nestedPDeltaC A B) / (2 * (Fintype.card n : ℝ) * γ t) := by
      have hid : (2 * (Fintype.card n : ℝ) + nestedPDeltaC A B) /
            (2 * (Fintype.card n : ℝ) * γ t) =
          (1 + nestedPDeltaC A B / (2 * (Fintype.card n : ℝ))) / γ t := by
        field_simp [hN_pos.ne', hγ_pos.ne']
      rw [hid]
      exact div_le_div_of_nonneg_right
        (add_le_add le_rfl
          (div_le_div_of_nonneg_right hf_le (by positivity : 0 ≤ 2 * (Fintype.card n : ℝ))))
        hγ_pos.le
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right hdiv hdγ) (γ t)
  exact hpt.trans (mul_le_mul_of_nonneg_right hcoeff hV_nn)

end LieDerivativeBounds

/-! ### 4. Gain Truncation Infrastructure (Remark 2) -/

section GainTruncation

/-- Truncated gain schedule $\bar{\gamma}(t)$ agreeing with `γ t` for `t < T_c` and frozen at the
constant value `γ T_c` for `t ≥ T_c`. -/
noncomputable def truncatedGamma (γ : ℝ → ℝ) (T_c t : ℝ) : ℝ :=
  if t < T_c then γ t else γ T_c

/-- Definitional expansion of `truncatedGamma`. -/
theorem truncatedGamma_def (γ : ℝ → ℝ) (T_c : ℝ) :
    truncatedGamma γ T_c = fun t ↦ if t < T_c then γ t else γ T_c := by
  rfl

/-- Evaluation of `truncatedGamma` before the switching time `T_c`. -/
theorem truncatedGamma_of_lt (γ : ℝ → ℝ) {T_c t : ℝ} (ht : t < T_c) :
    truncatedGamma γ T_c t = γ t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `truncatedGamma` at or after the switching time `T_c`. -/
theorem truncatedGamma_of_ge (γ : ℝ → ℝ) {T_c t : ℝ} (ht : T_c ≤ t) :
    truncatedGamma γ T_c t = γ T_c :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

/-- Continuity of `truncatedGamma γ T_c` on `[0, ∞)` whenever `0 ≤ T_c < T` and `γ` is continuous
on `[0, T)`. -/
theorem continuousOn_truncatedGamma_Ici {γ : ℝ → ℝ} {T_c T : ℝ}
    (hTc_nn : 0 ≤ T_c) (hTc_lt : T_c < T) (hγ : ContinuousOn γ (Set.Ico 0 T)) :
    ContinuousOn (truncatedGamma γ T_c) (Set.Ici 0) := by
  have hsub : Set.Icc 0 T_c ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hTc_lt⟩
  have hcont_left : ContinuousOn (truncatedGamma γ T_c) (Set.Icc 0 T_c) := by
    refine (hγ.mono hsub).congr fun s hs ↦ ?_
    rcases lt_or_eq_of_le hs.2 with hlt | rfl
    · exact truncatedGamma_of_lt γ hlt
    · exact truncatedGamma_of_ge γ le_rfl
  have hcont_right : ContinuousOn (truncatedGamma γ T_c) (Set.Ici T_c) :=
    continuousOn_const.congr fun s hs ↦ truncatedGamma_of_ge γ hs
  have hunion : Set.Ici (0 : ℝ) = Set.Icc 0 T_c ∪ Set.Ici T_c := by
    ext s
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
    constructor
    · intro hs0
      rcases le_or_gt s T_c with hsTc | hTcs
      · exact Or.inl ⟨hs0, hsTc⟩
      · exact Or.inr hTcs.le
    · rintro (⟨hs0, _⟩ | hsTc)
      · exact hs0
      · exact hTc_nn.trans hsTc
  rw [hunion]
  exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Ici

/-- **Exponential decay under constant-gain truncation**: any solution `y` of the constant-gain
saturated closed-loop ODE on `[T_c, ∞)` starting in `{V ≤ 4}` at `t = T_c` stays in `{V ≤ 4}` and
decays exponentially at rate `γ_c` in Lyapunov value and `γ_c / 2` in state norm. -/
theorem lyapV_const_decay_on_Ici {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : IsControllableClosedLHP A B)
    {γ_c η T_c : ℝ} (hγ_c : 0 < γ_c) (hη : 0 ≤ η)
    {y : ℝ → EuclideanSpace ℝ n}
    (hy : ∀ t ∈ Set.Ici T_c,
      HasDerivWithinAt y
        (closedLoopField A B (saturatedFeedback A B (fun _ ↦ γ_c) η) t (y t))
        (Set.Ici T_c) t)
    (hyTc : 2 * (Fintype.card n : ℝ) * γ_c *
        ((y T_c).ofLp ⬝ᵥ (nestedP A B γ_c *ᵥ (y T_c).ofLp)) ≤ 4) :
    ∀ t ∈ Set.Ici T_c,
      2 * (Fintype.card n : ℝ) * γ_c * ((y t).ofLp ⬝ᵥ (nestedP A B γ_c *ᵥ (y t).ofLp)) ≤ 4 ∧
      2 * (Fintype.card n : ℝ) * γ_c * ((y t).ofLp ⬝ᵥ (nestedP A B γ_c *ᵥ (y t).ofLp)) ≤
        Real.exp (-γ_c * (t - T_c)) *
          (2 * (Fintype.card n : ℝ) * γ_c *
            ((y T_c).ofLp ⬝ᵥ (nestedP A B γ_c *ᵥ (y T_c).ofLp))) ∧
      ‖y t‖ ≤
        Real.sqrt (4 / (2 * (Fintype.card n : ℝ) * γ_c * lambdaMin (nestedP A B γ_c))) *
          Real.exp (-(γ_c / 2) * (t - T_c)) := by
  intro t ht
  set T_shift : ℝ := (t - T_c) + 1
  have ht_sub : 0 ≤ t - T_c := sub_nonneg.mpr ht
  have hT_shift_pos : 0 < T_shift := by dsimp only [T_shift]; linarith
  let z : ℝ → EuclideanSpace ℝ n := fun s ↦ y (T_c + s)
  have hz_traj :
      IsTrajectoryOn (closedLoopField A B (saturatedFeedback A B (fun _ ↦ γ_c) η))
        T_shift z := by
    rw [isTrajectoryOn_iff]
    intro s hs
    have hs_mem : T_c + s ∈ Set.Ici T_c := by change T_c ≤ T_c + s; linarith [hs.1]
    have hadd : HasDerivWithinAt (fun u : ℝ ↦ T_c + u) 1 (Set.Ico 0 T_shift) s := by
      simpa using (hasDerivWithinAt_id s (Set.Ico 0 T_shift)).const_add T_c
    have hmaps : Set.MapsTo (fun u : ℝ ↦ T_c + u) (Set.Ico 0 T_shift) (Set.Ici T_c) :=
      fun u hu ↦ by change T_c ≤ T_c + u; linarith [hu.1]
    have hcomp := (hy (T_c + s) hs_mem).scomp s hadd hmaps
    have hfeq :
        closedLoopField A B (saturatedFeedback A B (fun _ ↦ γ_c) η) (T_c + s) (y (T_c + s)) =
          closedLoopField A B (saturatedFeedback A B (fun _ ↦ γ_c) η) s (z s) := by
      simp only [z, closedLoopField_apply, saturatedFeedback_apply]
    rw [hfeq] at hcomp
    simpa only [z, Function.comp_def, one_smul] using hcomp
  let w : ℝ → ℝ := fun s ↦ lyapV A B (fun _ ↦ γ_c) s (z s)
  let dw : ℝ → ℝ := fun s ↦
    systemLieDeriv (lyapV A B (fun _ ↦ γ_c))
      (closedLoopField A B (saturatedFeedback A B (fun _ ↦ γ_c) η)) T_shift s (z s)
  have hw_deriv : ∀ s ∈ Set.Ico 0 T_shift, HasDerivWithinAt w (dw s) (Set.Ico 0 T_shift) s := by
    intro s hs
    refine hasDerivWithinAt_comp_trajectory hz_traj (fun u _ ↦ ?_) hs
    exact (differentiableAt_lyapV hAB hγ_c (hasDerivAt_const u γ_c) (z u)).differentiableWithinAt
  have hle_cond : ∀ s ∈ Set.Ico 0 T_shift, w s ≤ 4 → dw s ≤ (-γ_c) * w s := by
    intro s hs hws4
    have hup := systemLieDeriv_lyapV_upper_uniform hAB hη hs hγ_c (hasDerivAt_const s γ_c)
      le_rfl hws4
    simpa only [dw, w, mul_zero, zero_sub] using hup
  have hw0 : w 0 ≤ 4 := by
    simpa only [w, z, add_zero, lyapV_apply] using hyTc
  have hw_le4 : ∀ s ∈ Set.Ico 0 T_shift, w s ≤ 4 := fun s hs ↦
    le_of_hasDerivWithinAt_le_mul_of_neg (by norm_num) hw_deriv
      (fun _ _ ↦ neg_lt_zero.mpr hγ_c) hle_cond hw0 hs
  have hs_t : t - T_c ∈ Set.Ico 0 T_shift := ⟨ht_sub, by dsimp only [T_shift]; linarith⟩
  have hz_t : z (t - T_c) = y t := by simp only [z, add_sub_cancel]
  have hw_t_eq : w (t - T_c) =
      2 * (Fintype.card n : ℝ) * γ_c * ((y t).ofLp ⬝ᵥ (nestedP A B γ_c *ᵥ (y t).ofLp)) := by
    simp only [w, lyapV_apply, hz_t]
  have hw_0_eq : w 0 =
      2 * (Fintype.card n : ℝ) * γ_c * ((y T_c).ofLp ⬝ᵥ (nestedP A B γ_c *ᵥ (y T_c).ofLp)) := by
    simp only [w, z, add_zero, lyapV_apply]
  have hμ_pc : IsPiecewiseContinuousInto (fun _ : ℝ ↦ -γ_c) T_shift Set.univ :=
    ContinuousOn.isPiecewiseContinuousInto continuousOn_const fun _ _ ↦ Set.mem_univ _
  have hgron := le_exp_integral_mul_of_hasDerivWithinAt_le hμ_pc hw_deriv
    (fun s hs ↦ hle_cond s hs (hw_le4 s hs)) hs_t
  have hint : (∫ _s in (0 : ℝ)..(t - T_c), -γ_c) = -γ_c * (t - T_c) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rw [hint, hw_t_eq, hw_0_eq] at hgron
  have hbound1 : 2 * (Fintype.card n : ℝ) * γ_c * ((y t).ofLp ⬝ᵥ (nestedP A B γ_c *ᵥ (y t).ofLp)) ≤
      4 := by
    rw [← hw_t_eq]
    exact hw_le4 (t - T_c) hs_t
  refine ⟨hbound1, hgron, ?_⟩
  set c₁ : ℝ := 2 * (Fintype.card n : ℝ) * γ_c * lambdaMin (nestedP A B γ_c)
  have hN_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hc₁_pos : 0 < c₁ := by
    have hlmin_pos := lambdaMin_pos_of_posDef (posDef_nestedP hAB hγ_c)
    dsimp only [c₁]
    positivity
  have hray := lambdaMin_mul_norm_sq_le_quadForm (isSymm_nestedP A B γ_c) (y t)
  have hc₁_norm :
      c₁ * ‖y t‖ ^ 2 ≤
        2 * (Fintype.card n : ℝ) * γ_c * ((y t).ofLp ⬝ᵥ (nestedP A B γ_c *ᵥ (y t).ofLp)) := by
    have hmul := mul_le_mul_of_nonneg_left hray (by positivity : 0 ≤ 2 * (Fintype.card n : ℝ) * γ_c)
    simpa only [c₁, mul_assoc] using hmul
  have hV_exp4 :
      2 * (Fintype.card n : ℝ) * γ_c * ((y t).ofLp ⬝ᵥ (nestedP A B γ_c *ᵥ (y t).ofLp)) ≤
        Real.exp (-γ_c * (t - T_c)) * 4 :=
    hgron.trans (mul_le_mul_of_nonneg_left hyTc (Real.exp_pos _).le)
  have hnorm_sq : ‖y t‖ ^ 2 ≤ (4 / c₁) * Real.exp (-γ_c * (t - T_c)) := by
    have h1 := hc₁_norm.trans hV_exp4
    rw [← le_div_iff₀' hc₁_pos] at h1
    refine h1.trans_eq ?_
    ring
  have hexp_sq : Real.exp (-γ_c * (t - T_c)) = (Real.exp (-(γ_c / 2) * (t - T_c))) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hrhs_sq :
      (4 / c₁) * Real.exp (-γ_c * (t - T_c)) =
        (Real.sqrt (4 / c₁) * Real.exp (-(γ_c / 2) * (t - T_c))) ^ 2 := by
    rw [hexp_sq, mul_pow, Real.sq_sqrt (div_nonneg (by norm_num) hc₁_pos.le)]
  rw [hrhs_sq] at hnorm_sq
  have hsqrt := Real.sqrt_le_sqrt hnorm_sq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)] at hsqrt

/-- **Remark 2 (`\label{remarkgama}` gain truncation)**: extending a trajectory `x` on `[0, T)`
satisfying `lyapV A B γ T_c (x T_c) ≤ 4` at `T_c ∈ (0, T)` via `truncatedGamma γ T_c` produces a
unique forward global trajectory `x_bar` on `[0, ∞)` agreeing with `x` on `[0, T_c]`, decaying
exponentially for `t ≥ T_c`, converging to `0` as `t → ∞`, and respecting the unit actuator
saturation bound globally. -/
theorem remark_two_truncated_gain {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hAB : IsControllableClosedLHP A B)
    {γ : ℝ → ℝ} {η T T_c : ℝ} (_hT : 0 < T) (hTc : T_c ∈ Set.Ioo 0 T)
    (hγ_cont : ContinuousOn γ (Set.Ico 0 T)) (hγ_pos : ∀ t ∈ Set.Ico 0 T, 0 < γ t)
    (hη : 0 ≤ η) {x : ℝ → EuclideanSpace ℝ n}
    (hx : IsTrajectoryOn (closedLoopField A B (saturatedFeedback A B γ η)) T x)
    (hxTc : lyapV A B γ T_c (x T_c) ≤ 4) :
    ∃ x_bar : ℝ → EuclideanSpace ℝ n,
      (x_bar 0 = x 0 ∧
        ∀ t ∈ Set.Ici 0,
          HasDerivWithinAt x_bar
            (closedLoopField A B (saturatedFeedback A B (truncatedGamma γ T_c) η) t (x_bar t))
            (Set.Ici 0) t) ∧
      (∀ y : ℝ → EuclideanSpace ℝ n, y 0 = x 0 →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt y
            (closedLoopField A B (saturatedFeedback A B (truncatedGamma γ T_c) η) t (y t))
            (Set.Ici 0) t) →
        Set.EqOn y x_bar (Set.Ici 0)) ∧
      Set.EqOn x_bar x (Set.Icc 0 T_c) ∧
      (∀ t ≥ T_c,
        lyapV A B (fun _ ↦ γ T_c) t (x_bar t) ≤
          Real.exp (-(γ T_c) * (t - T_c)) * lyapV A B γ T_c (x T_c) ∧
        ‖x_bar t‖ ≤
          Real.sqrt
              (4 / (2 * (Fintype.card n : ℝ) * γ T_c * lambdaMin (nestedP A B (γ T_c)))) *
            Real.exp (-(γ T_c / 2) * (t - T_c))) ∧
      Filter.Tendsto (fun t ↦ ‖x_bar t‖) Filter.atTop (nhds 0) ∧
      (∀ t ≥ 0, ∀ i : m,
        |(stdSaturation (saturatedFeedback A B (truncatedGamma γ T_c) η t (x_bar t))).ofLp i| ≤
          1) := by
  have hγ_bar_cont : ContinuousOn (truncatedGamma γ T_c) (Set.Ici 0) :=
    continuousOn_truncatedGamma_Ici hTc.1.le hTc.2 hγ_cont
  have hγ_bar_pos : ∀ t ∈ Set.Ici 0, 0 < truncatedGamma γ T_c t := by
    intro t ht
    rcases lt_or_ge t T_c with hlt | hge
    · rw [truncatedGamma_of_lt γ hlt]
      exact hγ_pos t ⟨ht, hlt.trans hTc.2⟩
    · rw [truncatedGamma_of_ge γ hge]
      exact hγ_pos T_c ⟨hTc.1.le, hTc.2⟩
  obtain ⟨x_bar, hx_bar0, hx_bar_deriv⟩ :=
    exists_global_trajectory_saturatedFeedback hAB (η := η) hγ_bar_cont hγ_bar_pos (x 0)
  have huniq :
      ∀ y : ℝ → EuclideanSpace ℝ n, y 0 = x 0 →
        (∀ t ∈ Set.Ici 0,
          HasDerivWithinAt y
            (closedLoopField A B (saturatedFeedback A B (truncatedGamma γ T_c) η) t (y t))
            (Set.Ici 0) t) →
        Set.EqOn y x_bar (Set.Ici 0) :=
    fun y hy0 hy_deriv ↦ eqOn_Ici_of_hasDerivWithinAt_saturatedFeedback hAB hγ_bar_cont hγ_bar_pos
      hy_deriv hx_bar_deriv (hy0.trans hx_bar0.symm)
  have hIcc_Ico : Set.Icc 0 T_c ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hTc.2⟩
  have hIcc_Ici : Set.Icc 0 T_c ⊆ Set.Ici 0 := fun s hs ↦ hs.1
  have hx_bar_Icc :
      ∀ s ∈ Set.Icc 0 T_c,
        HasDerivWithinAt x_bar
          (closedLoopField A B (saturatedFeedback A B γ η) s (x_bar s))
          (Set.Icc 0 T_c) s := by
    intro s hs
    have hγ_eq : truncatedGamma γ T_c s = γ s := by
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · exact truncatedGamma_of_lt γ hlt
      · exact truncatedGamma_of_ge γ le_rfl
    have hfield_eq :
        closedLoopField A B (saturatedFeedback A B (truncatedGamma γ T_c) η) s (x_bar s) =
          closedLoopField A B (saturatedFeedback A B γ η) s (x_bar s) := by
      simp only [closedLoopField_apply, saturatedFeedback_apply, hγ_eq]
    rw [← hfield_eq]
    exact (hx_bar_deriv s (hIcc_Ici hs)).mono hIcc_Ici
  have hx_Icc :
      ∀ s ∈ Set.Icc 0 T_c,
        HasDerivWithinAt x
          (closedLoopField A B (saturatedFeedback A B γ η) s (x s))
          (Set.Icc 0 T_c) s :=
    fun s hs ↦ (hx s (hIcc_Ico hs)).mono hIcc_Ico
  have heq_Icc : Set.EqOn x_bar x (Set.Icc 0 T_c) :=
    eqOn_Icc_of_hasDerivWithinAt_saturatedFeedback hAB hTc.1.le (hγ_cont.mono hIcc_Ico)
      (fun s hs ↦ hγ_pos s (hIcc_Ico hs)) hx_bar_Icc hx_Icc hx_bar0
  have hx_bar_Tc : x_bar T_c = x T_c := heq_Icc ⟨hTc.1.le, le_rfl⟩
  have hγ_Tc_pos : 0 < γ T_c := hγ_pos T_c ⟨hTc.1.le, hTc.2⟩
  have hx_bar_Ici_Tc :
      ∀ s ∈ Set.Ici T_c,
        HasDerivWithinAt x_bar
          (closedLoopField A B (saturatedFeedback A B (fun _ ↦ γ T_c) η) s (x_bar s))
          (Set.Ici T_c) s := by
    intro s hs
    have hsub : Set.Ici T_c ⊆ Set.Ici 0 := fun r hr ↦ hTc.1.le.trans hr
    have hfield_eq :
        closedLoopField A B (saturatedFeedback A B (truncatedGamma γ T_c) η) s (x_bar s) =
          closedLoopField A B (saturatedFeedback A B (fun _ ↦ γ T_c) η) s (x_bar s) := by
      simp only [closedLoopField_apply, saturatedFeedback_apply, truncatedGamma_of_ge γ hs]
    rw [← hfield_eq]
    exact (hx_bar_deriv s (hsub hs)).mono hsub
  have hdecay := lyapV_const_decay_on_Ici hAB hγ_Tc_pos hη hx_bar_Ici_Tc (by
    rw [hx_bar_Tc]
    simpa only [lyapV_apply] using hxTc)
  have hdecay_out :
      ∀ t ≥ T_c,
        lyapV A B (fun _ ↦ γ T_c) t (x_bar t) ≤
          Real.exp (-(γ T_c) * (t - T_c)) * lyapV A B γ T_c (x T_c) ∧
        ‖x_bar t‖ ≤
          Real.sqrt
              (4 / (2 * (Fintype.card n : ℝ) * γ T_c * lambdaMin (nestedP A B (γ T_c)))) *
            Real.exp (-(γ T_c / 2) * (t - T_c)) := by
    intro t ht
    obtain ⟨_, hexpV, hnorm⟩ := hdecay t ht
    refine ⟨?_, hnorm⟩
    simpa only [lyapV_apply, hx_bar_Tc, neg_mul] using hexpV
  have htend : Filter.Tendsto (fun t ↦ ‖x_bar t‖) Filter.atTop (nhds 0) := by
    set C : ℝ :=
      Real.sqrt (4 / (2 * (Fintype.card n : ℝ) * γ T_c * lambdaMin (nestedP A B (γ T_c))))
    have hexp_zero :
        Filter.Tendsto (fun t : ℝ ↦ C * Real.exp (-(γ T_c / 2) * (t - T_c)))
          Filter.atTop (nhds 0) := by
      have harg : Filter.Tendsto (fun t : ℝ ↦ -(γ T_c / 2) * (t - T_c))
          Filter.atTop Filter.atBot := by
        have hsub : Filter.Tendsto (fun t : ℝ ↦ t - T_c) Filter.atTop Filter.atTop :=
          tendsto_id.atTop_add tendsto_const_nhds
        exact hsub.const_mul_atTop_of_neg (by linarith)
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp harg)
    refine squeeze_zero' (Filter.Eventually.of_forall fun t ↦ norm_nonneg (x_bar t)) ?_ hexp_zero
    filter_upwards [eventually_ge_atTop T_c] with t ht
    exact (hdecay_out t ht).2
  have hact :
      ∀ t ≥ 0, ∀ i : m,
        |(stdSaturation (saturatedFeedback A B (truncatedGamma γ T_c) η t (x_bar t))).ofLp i| ≤
          1 := fun t _ i ↦ by
    rw [stdSaturation_ofLp_apply]
    exact abs_scalarSat_le_one _
  exact ⟨x_bar, ⟨hx_bar0, hx_bar_deriv⟩, huniq, heq_Icc, hdecay_out, htend, hact⟩

end GainTruncation

end Papers.arxiv_2609_07281
