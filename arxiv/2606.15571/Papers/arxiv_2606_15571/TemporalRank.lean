module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Linghu, Yangshuai Wang, "Liquid
   Random Feature Methods for Time-Dependent Partial Differential Equations", arXiv:2606.15571
   (v1), https://arxiv.org/abs/2606.15571v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_15571/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2606_15571.Defs

import PaperLib.Analysis.Approximation.ChebyshevSystem
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-!
# Finite-Feature Temporal Rank and Multi-Scale Separation (`arXiv:2606.15571v1`)

Finite-feature temporal rank analysis and multi-scale single-rate error separation from Jiale Linghu
and Yangshuai Wang, *Liquid Random Feature Methods for Time-Dependent Partial Differential
Equations* (`arXiv:2606.15571v1`), formalized under standard Lean axioms:

- **Chebyshev-system zero bound and full column rank**: exponential zero count bound
  `card_zeros_exp_sum_lt`, full column rank $\mathrm{rank}(V) = J$ (`rank_temporalFeatureMatrix`,
  `linearIndependent_cols_temporalFeatureMatrix`), unique multi-rate representation
  (`existsUnique_mulVec_temporalFeatureMatrix`), and separable-slice reduction
  (`globalReadout_eq_temporalFeatureMatrix`).
- **Euclidean $\ell^2$ single-rate orthogonal projection and multi-scale separation**:
  `singleRateVec`, `singleRateError`, `singleRateOptCoeff`, Pythagorean decomposition
  `norm_sub_smul_singleRateVec_sq`, exact attainment `singleRateError_eq_norm_sub_optCoeff`, sharp
  positivity `singleRateError_pos_iff` and `scale_identifiability`, two-active-mode lower positivity
  `singleRateError_pos_of_two_active_modes`, and the three-decade benchmark separation
  `mms_three_scale_identifiability`.

## Main declarations

- `Papers.arxiv_2606_15571.temporalFeatureMatrix`
- `Papers.arxiv_2606_15571.linearIndependent_cols_temporalFeatureMatrix`,
  `Papers.arxiv_2606_15571.rank_temporalFeatureMatrix`
- `Papers.arxiv_2606_15571.singleRateVec`, `Papers.arxiv_2606_15571.singleRateError`,
  `Papers.arxiv_2606_15571.singleRateOptCoeff`,
  `Papers.arxiv_2606_15571.singleRateError_pos_iff`
- `Papers.arxiv_2606_15571.scale_identifiability`,
  `Papers.arxiv_2606_15571.singleRateError_pos_of_two_active_modes`
- `Papers.arxiv_2606_15571.mmsTau`, `Papers.arxiv_2606_15571.mmsAlpha`,
  `Papers.arxiv_2606_15571.mms_three_scale_identifiability`

## Source correspondence

- `sections/04_theory.tex`, `sections/08_appendix.tex`: `temporalFeatureMatrix`,
  `globalReadout_eq_temporalFeatureMatrix`,
  `card_zeros_exp_sum_lt`, `temporalFeatureMatrix_mulVec_injective`,
  `linearIndependent_cols_temporalFeatureMatrix`, `rank_temporalFeatureMatrix`,
  `existsUnique_mulVec_temporalFeatureMatrix`, `singleRateVec`, `singleRateError`,
  `singleRateOptCoeff`, `norm_sub_smul_singleRateVec_sq`, `singleRateError_eq_norm_sub_optCoeff`,
  `singleRateError_pos_iff`, `scale_identifiability`.
- `sections/05_experiments.tex`:
  `singleRateError_pos_of_two_active_modes`, `mmsTau`, `mmsAlpha`, `mmsTau_pos_and_inj`,
  `mms_three_scale_identifiability`, `mms_three_scale_nonvacuous`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_15571

open scoped BigOperators RealInnerProductSpace Matrix

/-! ### 1. Sampled Temporal Relaxation Matrix and Chebyshev Zero Bound -/

/-- Sampled temporal relaxation feature matrix $V \in \mathbb{R}^{N \times J}$ with entries
$V_{nj} = e^{-\lambda_j t_n}$ for collocation times $t_n$ and relaxation rates $\lambda_j$. -/
noncomputable def temporalFeatureMatrix {N J : ℕ} (t : Fin N → ℝ) (lam : Fin J → ℝ) :
    Matrix (Fin N) (Fin J) ℝ := Matrix.of fun n j ↦ Real.exp (-lam j * t n)
lemma temporalFeatureMatrix_def {N J : ℕ} (t : Fin N → ℝ) (lam : Fin J → ℝ) :
    temporalFeatureMatrix t lam = Matrix.of fun n j ↦ Real.exp (-lam j * t n) := rfl
@[simp, grind =] lemma temporalFeatureMatrix_apply {N J : ℕ} (t : Fin N → ℝ) (lam : Fin J → ℝ)
    (n : Fin N) (j : Fin J) : temporalFeatureMatrix t lam n j = Real.exp (-lam j * t n) := rfl
@[simp, grind =] lemma temporalFeatureMatrix_mulVec_apply {N J : ℕ} (t : Fin N → ℝ)
    (lam : Fin J → ℝ) (c : Fin J → ℝ) (n : Fin N) :
    (temporalFeatureMatrix t lam).mulVec c n = ∑ j : Fin J, c j * Real.exp (-lam j * t n) := by
  simp only [Matrix.mulVec, dotProduct, temporalFeatureMatrix_apply, mul_comm]

/-- On the separable slice $\mathbf{w} = \mathbf{0}, b = 0$, evaluating `globalReadout` on `t`
reduces to multiplying `temporalFeatureMatrix` by $j \mapsto c_j h^0_{\theta_j}(\mathbf{x})$. -/
theorem globalReadout_eq_temporalFeatureMatrix {d N J : ℕ}
    (zGlob : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (θ : Fin J → LiquidParam d)
    (hslice : ∀ j, (θ j).w = 0 ∧ (θ j).b = 0) (c : Fin J → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (t : Fin N → ℝ) (n : Fin N) :
    globalReadout zGlob θ c x (t n) = (temporalFeatureMatrix t (fun j ↦ 1 / (θ j).tau)).mulVec
      (fun j ↦ c j * ridgeH0 (θ j) zGlob x) n := by
  rw [globalReadout_def, temporalFeatureMatrix_mulVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [liquidFeature_eq_of_slice (hslice j).1 (hslice j).2, ← ridgeH0_def,
    show -t n / (θ j).tau = -(1 / (θ j).tau) * t n by ring]; ring

/-- Any nontrivial real linear combination $\sum_{j=1}^J c_j e^{-\lambda_j s}$ of exponentials
with distinct real rates $\lambda_j$ has strictly fewer than $J$ zeros in $\mathbb{R}$. -/
theorem card_zeros_exp_sum_lt {J : ℕ} {lam c : Fin J → ℝ} (hlam : Function.Injective lam)
    (hc : c ≠ 0) (Z : Finset ℝ) (hZ : ∀ s ∈ Z, ∑ j : Fin J, c j * Real.exp (-lam j * s) = 0) :
    Z.card < J := by
  let negLam : Fin J → ℝ := fun j ↦ -lam j
  let σ : Equiv.Perm (Fin J) := Tuple.sort negLam
  have hμ : StrictMono (negLam ∘ σ) := (Tuple.monotone_sort negLam).strictMono_of_injective
    ((neg_injective.comp hlam).comp σ.injective)
  have hc' : c ∘ σ ≠ 0 := fun h0 ↦
    hc (funext fun j ↦ by simpa [Function.comp] using congrFun h0 (σ.symm j))
  obtain ⟨a, b, hZ_sub⟩ : ∃ a b : ℝ, (Z : Set ℝ) ⊆ Set.Ioo a b := by
    by_cases hne : Z.Nonempty
    · exact ⟨Z.min' hne - 1, Z.max' hne + 1, fun s hs ↦
        ⟨by linarith [Z.min'_le s hs], by linarith [Z.le_max' s hs]⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; exact ⟨0, 1, by simp⟩
  refine (Real.isECTSystemOn_exp hμ (Set.Ioo a b)).hasNonvanishingWronskiansOn.card_zeros_lt
    hc' hZ_sub fun s hs ↦ ?_
  simpa [Function.comp, negLam] using
    (Equiv.sum_comp σ (fun j ↦ c j * Real.exp (-lam j * s))).trans (hZ s hs)

private lemma mulVec_injective_of_card_zeros {N J : ℕ} {t : Fin N → ℝ} {lam : Fin J → ℝ}
    (ht : StrictMono t) (hJN : J ≤ N) (hcard : ∀ {c : Fin J → ℝ}, c ≠ 0 →
      (∀ n : Fin N, ∑ j : Fin J, c j * Real.exp (-lam j * t n) = 0) →
      (Finset.univ.image t).card < J) :
    Function.Injective (temporalFeatureMatrix t lam).mulVec := by
  intro c₁ c₂ h_eq; by_contra hc_ne
  have hlt := hcard (sub_ne_zero.mpr hc_ne) fun n ↦ by
    have hn := congrFun h_eq n; simp only [temporalFeatureMatrix_mulVec_apply] at hn
    rw [show (∑ j : Fin J, (c₁ - c₂) j * Real.exp (-lam j * t n)) =
      (∑ j : Fin J, c₁ j * Real.exp (-lam j * t n)) -
        ∑ j : Fin J, c₂ j * Real.exp (-lam j * t n) by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Pi.sub_apply, sub_mul]]
    exact sub_eq_zero.mpr hn
  rw [Finset.card_image_of_injective _ ht.injective, Finset.card_fin] at hlt; omega

/-- Multiplication by `temporalFeatureMatrix t lam` is injective whenever `t` is strictly
monotone, `lam` has pairwise distinct entries, and `J ≤ N`. -/
theorem temporalFeatureMatrix_mulVec_injective {N J : ℕ} {t : Fin N → ℝ} {lam : Fin J → ℝ}
    (ht : StrictMono t) (hlam : Function.Injective lam) (hJN : J ≤ N) :
    Function.Injective (temporalFeatureMatrix t lam).mulVec :=
  mulVec_injective_of_card_zeros ht hJN fun hc hz ↦ card_zeros_exp_sum_lt hlam hc _ fun s hs ↦ by
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hs; exact hz n

private lemma linearIndependent_cols_of_mulVec_inj {N J : ℕ} {t : Fin N → ℝ} {lam : Fin J → ℝ}
    (hinj : Function.Injective (temporalFeatureMatrix t lam).mulVec) :
    LinearIndependent ℝ (temporalFeatureMatrix t lam).col :=
  Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    have hc0 : c = 0 := hinj <| funext fun n ↦ by
      simpa [temporalFeatureMatrix_mulVec_apply, smul_eq_mul] using congrFun hc n
    intro j; simp [hc0]

/-- The $J$ columns of `temporalFeatureMatrix t lam` are $\mathbb{R}$-linearly independent
whenever `t` is strictly monotone, `lam` is injective, and `J ≤ N`. -/
theorem linearIndependent_cols_temporalFeatureMatrix {N J : ℕ} {t : Fin N → ℝ} {lam : Fin J → ℝ}
    (ht : StrictMono t) (hlam : Function.Injective lam) (hJN : J ≤ N) :
    LinearIndependent ℝ (temporalFeatureMatrix t lam).col :=
  linearIndependent_cols_of_mulVec_inj (temporalFeatureMatrix_mulVec_injective ht hlam hJN)

/-- `temporalFeatureMatrix t lam` has full column rank `J` whenever `t` is strictly monotone,
`lam` is injective, and `J ≤ N`. -/
theorem rank_temporalFeatureMatrix {N J : ℕ} {t : Fin N → ℝ} {lam : Fin J → ℝ}
    (ht : StrictMono t) (hlam : Function.Injective lam) (hJN : J ≤ N) :
    (temporalFeatureMatrix t lam).rank = J := by
  have hli : LinearIndependent ℝ (temporalFeatureMatrix t lam).col :=
    linearIndependent_cols_temporalFeatureMatrix ht hlam hJN
  rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_fin]

/-- Every multi-rate exponential grid signal $y_n = \sum_{j=1}^J a_j e^{-\lambda_j t_n}$ on
$N \ge J$ strictly increasing collocation times admits a unique coefficient vector $c$ satisfying
$V c = y$, namely $c = a$. -/
theorem existsUnique_mulVec_temporalFeatureMatrix {N J : ℕ} {t : Fin N → ℝ} {lam : Fin J → ℝ}
    (ht : StrictMono t) (hlam : Function.Injective lam) (hJN : J ≤ N) (a : Fin J → ℝ) :
    ∃! c : Fin J → ℝ, (temporalFeatureMatrix t lam).mulVec c =
      fun n ↦ ∑ j : Fin J, a j * Real.exp (-lam j * t n) :=
  ⟨a, funext fun n ↦ temporalFeatureMatrix_mulVec_apply t lam a n, fun _ hc ↦
    temporalFeatureMatrix_mulVec_injective ht hlam hJN <|
      hc.trans (funext fun n ↦ (temporalFeatureMatrix_mulVec_apply t lam a n).symm)⟩

/-! ### 2. Single-Rate Euclidean Projection and Multi-Scale Separation -/

/-- Sampled single-rate exponential vector $\mathbf{v}_{\lambda_0} \in \mathbb{R}^N$ in Euclidean
$\ell^2$ with components $(v_{\lambda_0})_n = e^{-\lambda_0 t_n}$. -/
noncomputable def singleRateVec {N : ℕ} (t : Fin N → ℝ) (lam0 : ℝ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun n ↦ Real.exp (-lam0 * t n)
lemma singleRateVec_def {N : ℕ} (t : Fin N → ℝ) (lam0 : ℝ) :
    singleRateVec t lam0 = WithLp.toLp 2 fun n ↦ Real.exp (-lam0 * t n) := rfl
@[simp, grind =] lemma singleRateVec_ofLp {N : ℕ} (t : Fin N → ℝ) (lam0 : ℝ) (n : Fin N) :
    (singleRateVec t lam0).ofLp n = Real.exp (-lam0 * t n) := rfl

/-- Best single-rate Euclidean $\ell^2$ approximation error
$\inf_{c \in \mathbb{R}} \|\mathbf{y} - c \mathbf{v}_{\lambda_0}\|_2$. -/
noncomputable def singleRateError {N : ℕ} (t : Fin N → ℝ) (lam0 : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : ℝ := ⨅ c : ℝ, ‖y - c • singleRateVec t lam0‖
lemma singleRateError_def {N : ℕ} (t : Fin N → ℝ) (lam0 : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    singleRateError t lam0 y = ⨅ c : ℝ, ‖y - c • singleRateVec t lam0‖ := rfl

/-- Orthogonal-projection scalar coefficient
$c_\star = \langle \mathbf{v}_{\lambda_0}, \mathbf{y} \rangle / \|\mathbf{v}_{\lambda_0}\|_2^2$
in Euclidean $\ell^2$. -/
noncomputable def singleRateOptCoeff {N : ℕ} (t : Fin N → ℝ) (lam0 : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : ℝ := ⟪singleRateVec t lam0, y⟫ / ‖singleRateVec t lam0‖ ^ 2
lemma singleRateOptCoeff_def {N : ℕ} (t : Fin N → ℝ) (lam0 : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    singleRateOptCoeff t lam0 y = ⟪singleRateVec t lam0, y⟫ / ‖singleRateVec t lam0‖ ^ 2 := rfl

/-- On any nonempty collocation grid (`0 < N`), `singleRateVec t lam0` is nonzero. -/
theorem singleRateVec_ne_zero {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (lam0 : ℝ) :
    singleRateVec t lam0 ≠ 0 := fun h0 ↦ by
  have h_at := congrFun (congrArg WithLp.ofLp h0) ⟨0, hN⟩
  simp only [singleRateVec_ofLp, WithLp.ofLp_zero, Pi.zero_apply] at h_at
  exact (Real.exp_pos _).ne' h_at

private lemma singleRateError_le {N : ℕ} (t : Fin N → ℝ) (lam0 : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (c : ℝ) :
    singleRateError t lam0 y ≤ ‖y - c • singleRateVec t lam0‖ :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ c

private lemma inner_singleRateVec_residual_eq_zero {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ)
    (lam0 : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    ⟪singleRateVec t lam0, y - singleRateOptCoeff t lam0 y • singleRateVec t lam0⟫ = 0 := by
  have hv := pow_ne_zero 2 (norm_ne_zero_iff.mpr (singleRateVec_ne_zero hN t lam0))
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, singleRateOptCoeff_def,
    div_mul_cancel₀ _ hv, sub_self]

/-- Pythagorean orthogonal decomposition of the squared single-rate residual norm (`0 < N`). -/
theorem norm_sub_smul_singleRateVec_sq {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (lam0 : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (c : ℝ) :
    ‖y - c • singleRateVec t lam0‖ ^ 2 =
      ‖y - singleRateOptCoeff t lam0 y • singleRateVec t lam0‖ ^ 2 +
        (c - singleRateOptCoeff t lam0 y) ^ 2 * ‖singleRateVec t lam0‖ ^ 2 := by
  let v := singleRateVec t lam0; let c₀ := singleRateOptCoeff t lam0 y; let r := y - c₀ • v
  have hdecomp : y - c • v = r - (c - c₀) • v := by simp only [r, sub_smul]; abel
  have horth : ⟪r, (c - c₀) • v⟫ = 0 := by
    rw [inner_smul_right, real_inner_comm, inner_singleRateVec_residual_eq_zero hN, mul_zero]
  rw [hdecomp, norm_sub_sq_real, horth, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- Exact attainment of `singleRateError t lam0 y` at `singleRateOptCoeff t lam0 y` (`0 < N`). -/
theorem singleRateError_eq_norm_sub_optCoeff {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (lam0 : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    singleRateError t lam0 y = ‖y - singleRateOptCoeff t lam0 y • singleRateVec t lam0‖ := by
  refine le_antisymm (singleRateError_le t lam0 y _) (le_ciInf fun c ↦ ?_)
  have hsq : ‖y - singleRateOptCoeff t lam0 y • singleRateVec t lam0‖ ^ 2 ≤
      ‖y - c • singleRateVec t lam0‖ ^ 2 := by
    rw [norm_sub_smul_singleRateVec_sq hN t lam0 y c]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  simpa [abs_of_nonneg (norm_nonneg _)] using sq_le_sq.mp hsq

/-- Sharp positivity criterion for best single-rate $\ell^2$ approximation: for all `N : ℕ`,
`0 < singleRateError t lam0 y` holds iff `y` is not proportional to `singleRateVec t lam0`. -/
theorem singleRateError_pos_iff {N : ℕ} (t : Fin N → ℝ) (lam0 : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    0 < singleRateError t lam0 y ↔ ¬ ∃ c : ℝ, y = c • singleRateVec t lam0 := by
  have hzero_iff : singleRateError t lam0 y = 0 ↔ ∃ c : ℝ, y = c • singleRateVec t lam0 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · refine ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ ?_⟩
      have hz : ∀ c : ℝ, ‖y - c • singleRateVec t lam0‖ = 0 := fun c ↦ by
        rw [Subsingleton.elim (y - c • singleRateVec t lam0) 0, norm_zero]
      simp [singleRateError_def, hz]
    · rw [singleRateError_eq_norm_sub_optCoeff hN, norm_eq_zero, sub_eq_zero]
      refine ⟨fun h ↦ ⟨singleRateOptCoeff t lam0 y, h⟩, fun ⟨c, hc⟩ ↦ ?_⟩; subst hc
      have hle := singleRateError_le t lam0 (c • singleRateVec t lam0) c
      rw [sub_self, norm_zero, singleRateError_eq_norm_sub_optCoeff hN] at hle
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  rw [← hzero_iff]
  exact ⟨fun h ↦ h.ne',
    fun h ↦ lt_of_le_of_ne (Real.iInf_nonneg fun _ ↦ norm_nonneg _) (Ne.symm h)⟩

/-- Linear independence of sampled relaxation columns, exact unique multi-rate representation,
and sharp single-rate approximation positivity on a grid $0 \le t_1 < \dots < t_N \le T$ with
positive relaxation times $\tau_j > 0$ and $J \le N$ distinct rates $\lambda_j = 1 / \tau_j$. -/
theorem scale_identifiability {N J : ℕ} {T : ℝ} {t : Fin N → ℝ} {τ : Fin J → ℝ}
    (ht_mono : StrictMono t) (ht_mem : ∀ n, t n ∈ Set.Icc 0 T) (hJN : J ≤ N)
    (hτ_pos : ∀ j, 0 < τ j) (hlam_inj : Function.Injective (fun j ↦ 1 / τ j)) :
    (temporalFeatureMatrix t (fun j ↦ 1 / τ j)).rank = J ∧
      LinearIndependent ℝ (temporalFeatureMatrix t (fun j ↦ 1 / τ j)).col ∧
      (∀ a : Fin J → ℝ, ∃! c : Fin J → ℝ,
        (temporalFeatureMatrix t (fun j ↦ 1 / τ j)).mulVec c =
          fun n ↦ ∑ j : Fin J, a j * Real.exp (-(1 / τ j) * t n)) ∧
      ∀ (lam0 : ℝ) (y : EuclideanSpace ℝ (Fin N)),
        0 < singleRateError t lam0 y ↔ ¬ ∃ c : ℝ, y = c • singleRateVec t lam0 := by
  have hτ_inj : Function.Injective τ := fun i j hij ↦ hlam_inj (congrArg (1 / ·) hij)
  let σ : Equiv.Perm (Fin J) := Tuple.sort τ
  have hτ_sort : StrictMono (τ ∘ σ) :=
    (Tuple.monotone_sort τ).strictMono_of_injective (hτ_inj.comp σ.injective)
  have hμ : StrictMono (fun i : Fin J ↦ -(1 / τ (σ i))) := fun i k hik ↦
    neg_lt_neg (one_div_lt_one_div_of_lt (hτ_pos (σ i)) (hτ_sort hik))
  have hinj : Function.Injective (temporalFeatureMatrix t (fun j ↦ 1 / τ j)).mulVec :=
    mulVec_injective_of_card_zeros ht_mono hJN fun {c} hc hzero ↦ by
      have hc' : c ∘ σ ≠ 0 := fun h0 ↦
        hc (funext fun j ↦ by simpa [Function.comp] using congrFun h0 (σ.symm j))
      have hsub : (Finset.univ.image t : Set ℝ) ⊆ Set.Ioo (-1) (T + 1) := fun s hs ↦ by
        obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hs
        exact ⟨by linarith [(ht_mem n).1], by linarith [(ht_mem n).2]⟩
      refine (Real.isECTSystemOn_exp hμ
        (Set.Ioo (-1) (T + 1))).hasNonvanishingWronskiansOn.card_zeros_lt hc' hsub fun s hs ↦ ?_
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hs
      simpa [Function.comp] using
        (Equiv.sum_comp σ (fun j ↦ c j * Real.exp (-(1 / τ j) * t n))).trans (hzero n)
  have hli : LinearIndependent ℝ (temporalFeatureMatrix t (fun j ↦ 1 / τ j)).col :=
    linearIndependent_cols_of_mulVec_inj hinj
  refine ⟨?_, hli, fun a ↦ ⟨a, funext fun n ↦ temporalFeatureMatrix_mulVec_apply _ _ a n,
    fun _ hc ↦ hinj <| hc.trans (funext fun n ↦
      (temporalFeatureMatrix_mulVec_apply _ _ a n).symm)⟩,
    fun lam0 y ↦ singleRateError_pos_iff t lam0 y⟩
  rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_fin]

/-- Whenever at least two distinct relaxation modes carry nonzero amplitudes and `J + 1 ≤ N`
strictly increasing collocation points are sampled, **every** single candidate rate `lam0 : ℝ`
incurs strictly positive Euclidean $\ell^2$ approximation error. -/
theorem singleRateError_pos_of_two_active_modes {N J : ℕ} {t : Fin N → ℝ} {lam : Fin J → ℝ}
    (ht : StrictMono t) (hlam : Function.Injective lam) (hJN : J + 1 ≤ N) {a : Fin J → ℝ}
    (ha : ∃ j₁ j₂ : Fin J, j₁ ≠ j₂ ∧ a j₁ ≠ 0 ∧ a j₂ ≠ 0) (lam0 : ℝ) :
    0 < singleRateError t lam0
      (WithLp.toLp 2 fun n ↦ ∑ j : Fin J, a j * Real.exp (-lam j * t n)) := by
  rw [singleRateError_pos_iff]; rintro ⟨c, hc⟩; obtain ⟨j₁, j₂, hj₁₂, haj₁, haj₂⟩ := ha
  have hpt : ∀ n : Fin N,
      ∑ j : Fin J, a j * Real.exp (-lam j * t n) = c * Real.exp (-lam0 * t n) := fun n ↦ by
    simpa using congrFun (congrArg WithLp.ofLp hc) n
  by_cases hmem : ∃ j₀ : Fin J, lam j₀ = lam0
  · obtain ⟨j₀, rfl⟩ := hmem; classical
    let b : Fin J → ℝ := fun j ↦ if j = j₀ then c else 0
    have hab : a = b := temporalFeatureMatrix_mulVec_injective ht hlam (by omega) <|
      funext fun n ↦ by
        rw [temporalFeatureMatrix_mulVec_apply, temporalFeatureMatrix_mulVec_apply, hpt n]
        simp [b]
    by_cases hj₁₀ : j₁ = j₀
    · subst hj₁₀; exact haj₂ (by simpa [b, hj₁₂.symm] using congrFun hab j₂)
    · exact haj₁ (by simpa [b, hj₁₀] using congrFun hab j₁)
  · push Not at hmem; let lam' : Fin (J + 1) → ℝ := Fin.snoc lam lam0
    have hlam' : Function.Injective lam' := by
      intro i₁ i₂
      refine Fin.lastCases ?_ (fun k₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun k₂ ↦ ?_) i₂ <;>
        intro heq
      · rfl
      · simp only [lam', Fin.snoc_last, Fin.snoc_castSucc] at heq; exact (hmem k₂ heq.symm).elim
      · simp only [lam', Fin.snoc_last, Fin.snoc_castSucc] at heq; exact (hmem k₁ heq).elim
      · simp only [lam', Fin.snoc_castSucc] at heq; exact congrArg Fin.castSucc (hlam heq)
    let a' : Fin (J + 1) → ℝ := Fin.snoc a (-c)
    have hmul0 : (temporalFeatureMatrix t lam').mulVec a' =
        (temporalFeatureMatrix t lam').mulVec 0 := funext fun n ↦ by
      rw [temporalFeatureMatrix_mulVec_apply, temporalFeatureMatrix_mulVec_apply,
        Fin.sum_univ_castSucc]
      simp only [a', lam', Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, hpt n]; ring
    have ha'0 := temporalFeatureMatrix_mulVec_injective ht hlam' hJN hmul0
    exact haj₁ (by simpa [a'] using congrFun ha'0 (Fin.castSucc j₁))

/-! ### 3. Concrete Three-Scale Separation Benchmark -/

/-- Three-decade relaxation time tuple $(\tau_1, \tau_2, \tau_3) = (1, 10^{-2}, 10^{-4})$ from
the multi-scale temporal benchmark. -/
noncomputable def mmsTau : Fin 3 → ℝ := ![1, 10⁻¹ ^ 2, 10⁻¹ ^ 4]
lemma mmsTau_def : mmsTau = ![1, 10⁻¹ ^ 2, 10⁻¹ ^ 4] := rfl
@[simp, grind =] lemma mmsTau_zero : mmsTau 0 = 1 := rfl
@[simp, grind =] lemma mmsTau_one : mmsTau 1 = 10⁻¹ ^ 2 := rfl
@[simp, grind =] lemma mmsTau_two : mmsTau 2 = 10⁻¹ ^ 4 := rfl

/-- Equal three-mode weights $\alpha_j = 1 / 3$ for $j \in \{0, 1, 2\}$. -/
noncomputable def mmsAlpha : Fin 3 → ℝ := fun _ ↦ 1 / 3
lemma mmsAlpha_def : mmsAlpha = fun _ ↦ 1 / 3 := rfl
@[simp, grind =] lemma mmsAlpha_apply (j : Fin 3) : mmsAlpha j = 1 / 3 := rfl

/-- Positivity of `mmsTau` and distinctness of $1 / \tau_j \in \{1, 10^2, 10^4\}$. -/
theorem mmsTau_pos_and_inj :
    (∀ j : Fin 3, 0 < mmsTau j) ∧ Function.Injective (fun j : Fin 3 ↦ 1 / mmsTau j) :=
  ⟨fun j ↦ by fin_cases j <;> norm_num [mmsTau_def], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [mmsTau_def] <;> norm_num at hij⟩

/-- On any grid `t : Fin N → ℝ` in `[0, 1 / 10]` with `4 ≤ N` and `StrictMono t`, the 3-column
matrix for `mmsTau` has rank `3`, represents `y_n = ∑ j, mmsAlpha j * exp (-(1 / mmsTau j) * t n)`
uniquely, and yields `0 < singleRateError` for every single relaxation rate `lam0 : ℝ`. -/
theorem mms_three_scale_identifiability {N : ℕ} {t : Fin N → ℝ} (hN : 4 ≤ N)
    (ht_mono : StrictMono t) (ht_mem : ∀ n, t n ∈ Set.Icc 0 (1 / 10)) :
    (temporalFeatureMatrix t (fun j ↦ 1 / mmsTau j)).rank = 3 ∧
      LinearIndependent ℝ (temporalFeatureMatrix t (fun j ↦ 1 / mmsTau j)).col ∧
      (∃! c : Fin 3 → ℝ, (temporalFeatureMatrix t (fun j ↦ 1 / mmsTau j)).mulVec c =
        fun n ↦ ∑ j : Fin 3, mmsAlpha j * Real.exp (-(1 / mmsTau j) * t n)) ∧
      ∀ lam0 : ℝ, 0 < singleRateError t lam0
        (WithLp.toLp 2 fun n ↦ ∑ j : Fin 3, mmsAlpha j * Real.exp (-(1 / mmsTau j) * t n)) := by
  obtain ⟨hrank, hli, hex, _⟩ := scale_identifiability ht_mono ht_mem (by omega : 3 ≤ N)
    mmsTau_pos_and_inj.1 mmsTau_pos_and_inj.2
  exact ⟨hrank, hli, hex mmsAlpha, fun lam0 ↦ singleRateError_pos_of_two_active_modes ht_mono
    mmsTau_pos_and_inj.2 hN ⟨0, 1, by decide, by norm_num, by norm_num⟩ lam0⟩

/-- Concrete non-vacuity check on the four-point grid `(0, 1/30, 2/30, 1/10)` in `[0, 1/10]`. -/
theorem mms_three_scale_nonvacuous :
    let t : Fin 4 → ℝ := ![0, 1 / 30, 2 / 30, 1 / 10]
    (temporalFeatureMatrix t (fun j ↦ 1 / mmsTau j)).rank = 3 ∧
      ∀ lam0 : ℝ, 0 < singleRateError t lam0
        (WithLp.toLp 2 fun n ↦ ∑ j : Fin 3, mmsAlpha j * Real.exp (-(1 / mmsTau j) * t n)) := by
  intro t
  have hmono : StrictMono t := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [t] <;> norm_num
  have hmem : ∀ n : Fin 4, t n ∈ Set.Icc 0 (1 / 10) := fun n ↦ by
    fin_cases n <;> simp [t] <;> norm_num
  exact ⟨(mms_three_scale_identifiability (t := t) le_rfl hmono hmem).1,
    (mms_three_scale_identifiability (t := t) le_rfl hmono hmem).2.2.2⟩

end Papers.arxiv_2606_15571
