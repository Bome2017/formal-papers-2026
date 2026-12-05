module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchuan Yang, Selim Esedoglu, "A
   Phase-Field Method for Curvature Flow of Networks with Triple Junction Drag",
   arXiv:2608.00293, https://arxiv.org/abs/2608.00293. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00293.Mobility
public import Papers.arxiv_2608_00293.PeriodicBox
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# De Giorgi Minimizing-Movement Variational Derivation

Formalizes under standard Lean axioms Section 6 (`6-variational.tex`) of `arXiv:2608.00293`:
Gâteaux first variation of the Allen–Cahn minimizing-movement objective built from
`minimizingMovementStep` and `modicaMortolaEnergy`, algebraic quadratic-form rewrite of
`tripleJunctionPenalty`, and full variational derivation of the triple-junction-drag phase-field
equation `\eqref{eq:dragphasefield}` using `Mobility.mobilityMatrix_mul_invMobilityMatrix` and
the periodic du Bois-Reymond lemma `periodic_weak_eq_zero`.

## Main declarations

- `minimizingMovementStep_self`, `allenCahn_minMov_euler_lagrange`: Gâteaux first variation and
  weak Euler–Lagrange equation for `\eqref{eq:acminmov}`.
- `tripleJunctionPenalty_integrand_eq`, `tripleJunctionPenalty_eq_quad_integral`,
  `drag_minMov_first_variation`, `drag_minMov_euler_lagrange`: weak first variation and pointwise
  Euler–Lagrange equation `(u_next - u_n)/dt = M(∇u_n)(Δu_next - ε⁻²∇W(u_next))` for
  `\eqref{min_mvmt_drag}`.

## Source correspondence

- `6-variational.tex` (`\eqref{minimizingmovement}`,
  `\eqref{eq:acminmov}`, `\eqref{min_mvmt_drag}`, `\eqref{eq:tjperturbation}`, lines 78--87).
-/

public section

namespace Papers.arxiv_2608_00293

open scoped BigOperators Matrix Gradient Matrix.Norms.Frobenius

/-- Evaluating `minimizingMovementStep` at $x = x_n$ returns $E(x_n)$ when $d^2(x_n, x_n) = 0$. -/
theorem minimizingMovementStep_self {X : Type*} (E : X → ℝ) (distSq : X → X → ℝ) (dt : ℝ)
    (x_n : X) (hzero : distSq x_n x_n = 0) :
    minimizingMovementStep E distSq dt x_n x_n = E x_n := by
  simp [minimizingMovementStep_def, hzero]

private lemma periodic_modica_variation_hasDerivAt {d : ℕ} (L eps : ℝ)
    (W : EuclideanSpace ℝ (Fin d) → ℝ) (hW : ContDiff ℝ 1 W)
    (u_next φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (hu : ContDiff ℝ 2 u_next) (hφ : ContDiff ℝ 1 φ) :
    let Ω := (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
      (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)
    HasDerivAt
      (fun τ : ℝ ↦ modicaMortolaEnergy MeasureTheory.volume eps Ω W
        (fun x ↦ u_next x + τ • φ x)
        (fun x ↦ spatialGradMatrix (fun y ↦ u_next y + τ • φ y) x))
      (eps * (∫ x in Ω, ∑ a : Fin d, ∑ b : Fin 2,
          spatialGradMatrix u_next x a b * spatialGradMatrix φ x a b ∂MeasureTheory.volume) +
        (1 / eps) * (∫ x in Ω, fderiv ℝ W (u_next x) (φ x) ∂MeasureTheory.volume)) 0 := by
  intro Ω
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun b ↦ EuclideanSpace.single b 1
  have hu_diff : Differentiable ℝ u_next := hu.differentiable (by norm_num)
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hgrad_lin : ∀ τ : ℝ, ∀ x a b,
      spatialGradMatrix (fun y ↦ u_next y + τ • φ y) x a b =
        spatialGradMatrix u_next x a b + τ * spatialGradMatrix φ x a b := by
    intro τ x a b
    have hf := (hu_diff x).hasFDerivAt.add ((hφ_diff x).hasFDerivAt.const_smul τ)
    have hf' : fderiv ℝ (fun y ↦ u_next y + τ • φ y) x =
        fderiv ℝ u_next x + τ • fderiv ℝ φ x := hf.fderiv
    simp only [spatialGradMatrix_apply, hf', add_apply, smul_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  let F : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun τ x ↦
    (eps / 2) * (∑ a : Fin d, ∑ b : Fin 2,
      (spatialGradMatrix u_next x a b + τ * spatialGradMatrix φ x a b) ^ 2) +
      (1 / eps) * W (u_next x + τ • φ x)
  let F' : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun τ x ↦
    eps * (∑ a : Fin d, ∑ b : Fin 2,
      (spatialGradMatrix u_next x a b + τ * spatialGradMatrix φ x a b) *
        spatialGradMatrix φ x a b) +
      (1 / eps) * fderiv ℝ W (u_next x + τ • φ x) (φ x)
  have hF_eq : ∀ τ : ℝ, modicaMortolaEnergy MeasureTheory.volume eps Ω W
      (fun x ↦ u_next x + τ • φ x)
      (fun x ↦ spatialGradMatrix (fun y ↦ u_next y + τ • φ y) x) =
      ∫ x in Ω, F τ x ∂MeasureTheory.volume := by
    intro τ
    rw [modicaMortolaEnergy_def]
    refine MeasureTheory.setIntegral_congr_fun (box_measurableSet L) fun x _ ↦ ?_
    simp only [F, frobenius_norm_sq_eq_sum]
    congr 2
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hgrad_lin τ x a b]
  have hpt : ∀ x τ, HasDerivAt (fun s : ℝ ↦ F s x) (F' τ x) τ := by
    intro x τ
    have hlin : HasDerivAt (fun s : ℝ ↦ u_next x + s • φ x) (φ x) τ := by
      simpa using ((hasDerivAt_id τ).smul_const (φ x)).const_add (u_next x)
    have hW_d : HasDerivAt (fun s : ℝ ↦ W (u_next x + s • φ x))
        (fderiv ℝ W (u_next x + τ • φ x) (φ x)) τ :=
      (hW.differentiable (by norm_num) (u_next x + τ • φ x)).hasFDerivAt.comp_hasDerivAt τ hlin
    have hgrad_d : HasDerivAt (fun s : ℝ ↦ ∑ a : Fin d, ∑ b : Fin 2,
        (spatialGradMatrix u_next x a b + s * spatialGradMatrix φ x a b) ^ 2)
        (2 * ∑ a : Fin d, ∑ b : Fin 2,
          (spatialGradMatrix u_next x a b + τ * spatialGradMatrix φ x a b) *
            spatialGradMatrix φ x a b) τ := by
      have hsq : ∀ a b, HasDerivAt
          (fun s : ℝ ↦ (spatialGradMatrix u_next x a b + s * spatialGradMatrix φ x a b) ^ 2)
          (2 * ((spatialGradMatrix u_next x a b + τ * spatialGradMatrix φ x a b) *
            spatialGradMatrix φ x a b)) τ := by
        intro a b
        have hi :
            HasDerivAt (fun s : ℝ ↦ spatialGradMatrix u_next x a b + s * spatialGradMatrix φ x a b)
              (spatialGradMatrix φ x a b) τ := by
          simpa using ((hasDerivAt_id τ).mul_const (spatialGradMatrix φ x a b)).const_add
            (spatialGradMatrix u_next x a b)
        have hp := (hi.mul hi).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ pow_two _)
        convert hp using 1
        ring
      have hsum : HasDerivAt (fun s : ℝ ↦ ∑ a : Fin d, ∑ b : Fin 2,
          (spatialGradMatrix u_next x a b + s * spatialGradMatrix φ x a b) ^ 2)
          (∑ a : Fin d, ∑ b : Fin 2,
            2 * ((spatialGradMatrix u_next x a b + τ * spatialGradMatrix φ x a b) *
              spatialGradMatrix φ x a b)) τ :=
        HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦ hsq a b
      have hmul_sum : 2 * ∑ a : Fin d, ∑ b : Fin 2,
          (spatialGradMatrix u_next x a b + τ * spatialGradMatrix φ x a b) *
            spatialGradMatrix φ x a b =
          ∑ a : Fin d, ∑ b : Fin 2,
            2 * ((spatialGradMatrix u_next x a b + τ * spatialGradMatrix φ x a b) *
              spatialGradMatrix φ x a b) := by
        simp_rw [Finset.mul_sum]
      rwa [hmul_sum]
    have hc := (hgrad_d.const_mul (eps / 2)).add (hW_d.const_mul (1 / eps))
    convert hc using 1
    simp [F']
    ring
  have hdu_c : ∀ b, Continuous (fun x ↦ fderiv ℝ u_next x (e b)) := fun b ↦
    (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdφ_c : ∀ b, Continuous (fun x ↦ fderiv ℝ φ x (e b)) := fun b ↦
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hF_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ F p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ∑ a : Fin d, ∑ b : Fin 2,
        (spatialGradMatrix u_next p.2 a b + p.1 * spatialGradMatrix φ p.2 a b) ^ 2) :=
      continuous_sum_univ _ fun a ↦ continuous_sum_univ _ fun b ↦
        (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp ((hdu_c b).comp continuous_snd)).add
          (continuous_fst.mul ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
            ((hdφ_c b).comp continuous_snd)))).pow 2
    have h2 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        W (u_next p.2 + p.1 • φ p.2)) :=
      (hW.continuous (n := 1)).comp
        ((hu.continuous.comp continuous_snd).add
          (continuous_fst.smul (hφ.continuous.comp continuous_snd)))
    exact (continuous_const.mul h1).add (continuous_const.mul h2)
  have hF'_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ F' p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ∑ a : Fin d, ∑ b : Fin 2,
        (spatialGradMatrix u_next p.2 a b + p.1 * spatialGradMatrix φ p.2 a b) *
          spatialGradMatrix φ p.2 a b) :=
      continuous_sum_univ _ fun a ↦ continuous_sum_univ _ fun b ↦
        (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp ((hdu_c b).comp continuous_snd)).add
          (continuous_fst.mul ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
            ((hdφ_c b).comp continuous_snd)))).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp ((hdφ_c b).comp continuous_snd))
    have h2 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ W (u_next p.2 + p.1 • φ p.2) (φ p.2)) :=
      ((hW.continuous_fderiv (by norm_num)).comp
        ((hu.continuous.comp continuous_snd).add
          (continuous_fst.smul (hφ.continuous.comp continuous_snd)))).clm_apply
            (hφ.continuous.comp continuous_snd)
    exact (continuous_const.mul h1).add (continuous_const.mul h2)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (box_isCompact L)).image hF'_c.abs |>.bddAbove
  let bound : ℝ := max C 0
  have hs : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hF_m : ∀ᶠ τ in nhds (0 : ℝ), MeasureTheory.AEStronglyMeasurable (F τ)
      (MeasureTheory.volume.restrict Ω) := by
    filter_upwards [hs] with τ _
    exact (hF_c.comp (continuous_const.prodMk continuous_id)).continuousOn.aestronglyMeasurable
      (box_measurableSet L)
  have hF_i : MeasureTheory.Integrable (F 0) (MeasureTheory.volume.restrict Ω) :=
    (hF_c.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (box_isCompact L)
  have hF'_m : MeasureTheory.AEStronglyMeasurable (F' 0) (MeasureTheory.volume.restrict Ω) :=
    (hF'_c.comp (continuous_const.prodMk continuous_id)).continuousOn.aestronglyMeasurable
      (box_measurableSet L)
  have h_bnd : ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω),
      ∀ τ ∈ Set.Ioo (-1 : ℝ) 1, ‖F' τ x‖ ≤ bound := by
    refine (MeasureTheory.ae_restrict_mem (box_measurableSet L)).mono fun x hx τ hτ ↦ ?_
    exact le_trans (hC ⟨(τ, x), ⟨⟨hτ.1.le, hτ.2.le⟩, hx⟩, rfl⟩) (le_max_left _ _)
  have h_bnd_int : MeasureTheory.Integrable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ bound)
      (MeasureTheory.volume.restrict Ω) :=
    MeasureTheory.integrableOn_const (box_volume_ne_top L) (by norm_num)
  have hParam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_m hF_i hF'_m h_bnd
    h_bnd_int (Filter.Eventually.of_forall fun x τ _ ↦ hpt x τ)).2
  have h1_i : MeasureTheory.IntegrableOn (fun x ↦ eps * ∑ a : Fin d, ∑ b : Fin 2,
      spatialGradMatrix u_next x a b * spatialGradMatrix φ x a b) Ω MeasureTheory.volume := by
    have hcont : Continuous (fun x ↦ eps * ∑ a : Fin d, ∑ b : Fin 2,
        spatialGradMatrix u_next x a b * spatialGradMatrix φ x a b) :=
      continuous_const.mul (continuous_sum_univ _ fun a ↦ continuous_sum_univ _ fun b ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp (hdu_c b)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp (hdφ_c b)))
    exact hcont.continuousOn.integrableOn_compact (box_isCompact L)
  have h2_i : MeasureTheory.IntegrableOn (fun x ↦ (1 / eps) * fderiv ℝ W (u_next x) (φ x))
      Ω MeasureTheory.volume := by
    have hcont : Continuous (fun x ↦ (1 / eps) * fderiv ℝ W (u_next x) (φ x)) :=
      continuous_const.mul
        (((hW.continuous_fderiv (by norm_num)).comp hu.continuous).clm_apply hφ.continuous)
    exact hcont.continuousOn.integrableOn_compact (box_isCompact L)
  have hsplit : (∫ x in Ω, F' 0 x ∂MeasureTheory.volume) =
      eps * (∫ x in Ω, ∑ a : Fin d, ∑ b : Fin 2,
          spatialGradMatrix u_next x a b * spatialGradMatrix φ x a b ∂MeasureTheory.volume) +
        (1 / eps) * (∫ x in Ω, fderiv ℝ W (u_next x) (φ x) ∂MeasureTheory.volume) := by
    have hfun : F' 0 = fun x ↦ eps * (∑ a : Fin d, ∑ b : Fin 2,
        spatialGradMatrix u_next x a b * spatialGradMatrix φ x a b) +
        (1 / eps) * fderiv ℝ W (u_next x) (φ x) := by
      ext x
      simp [F']
    rw [hfun, MeasureTheory.integral_add h1_i h2_i]
    have ha1 : (∫ x in Ω, eps * ∑ a : Fin d, ∑ b : Fin 2,
        spatialGradMatrix u_next x a b * spatialGradMatrix φ x a b ∂MeasureTheory.volume) =
        eps * ∫ x in Ω, ∑ a : Fin d, ∑ b : Fin 2,
          spatialGradMatrix u_next x a b * spatialGradMatrix φ x a b ∂MeasureTheory.volume :=
      MeasureTheory.integral_const_mul eps _
    have ha2 : (∫ x in Ω, (1 / eps) * fderiv ℝ W (u_next x) (φ x) ∂MeasureTheory.volume) =
        (1 / eps) * ∫ x in Ω, fderiv ℝ W (u_next x) (φ x) ∂MeasureTheory.volume :=
      MeasureTheory.integral_const_mul (1 / eps) _
    rw [ha1, ha2]
  rw [hsplit] at hParam
  have hcongr : (fun τ : ℝ ↦ ∫ x in Ω, F τ x ∂MeasureTheory.volume) =
      fun τ : ℝ ↦ modicaMortolaEnergy MeasureTheory.volume eps Ω W
        (fun x ↦ u_next x + τ • φ x)
        (fun x ↦ spatialGradMatrix (fun y ↦ u_next y + τ • φ y) x) :=
    funext fun τ ↦ (hF_eq τ).symm
  rwa [hcongr] at hParam

private lemma quadratic_variation_hasDerivAt {d : ℕ} (L : ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → Matrix (Fin d) (Fin d) ℝ)
    (hK_cont : Continuous K)
    (hK_symm : ∀ x, (K x).IsSymm)
    (w φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (hw : Continuous w) (hφ : Continuous φ) :
    let Ω := (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
      (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)
    HasDerivAt
      (fun τ : ℝ ↦ ∫ x in Ω,
        ∑ a : Fin d, ∑ b : Fin d, (w x + τ • φ x) a * K x a b * (w x + τ • φ x) b
          ∂MeasureTheory.volume)
      (2 * ∫ x in Ω, inner ℝ ((K x).toEuclideanLin (w x)) (φ x) ∂MeasureTheory.volume) 0 := by
  intro Ω
  let Q : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun τ x ↦
    ∑ a : Fin d, ∑ b : Fin d, (w x + τ • φ x) a * K x a b * (w x + τ • φ x) b
  have hQ_eq : ∀ τ x, Q τ x =
      (∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * w x b) +
        τ * (2 * ∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * φ x b) +
        τ ^ 2 * (∑ a : Fin d, ∑ b : Fin d, φ x a * K x a b * φ x b) := by
    intro τ x
    have hsymm : ∑ a : Fin d, ∑ b : Fin d, φ x a * K x a b * w x b =
        ∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * φ x b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      have hab : K x b a = K x a b := congrFun (congrFun (hK_symm x) a) b
      rw [hab]
      ring
    simp only [Q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib]
    have h1 : ∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * (τ * φ x b) =
        τ * ∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * φ x b := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have h2 : ∑ a : Fin d, ∑ b : Fin d, τ * φ x a * K x a b * w x b =
        τ * ∑ a : Fin d, ∑ b : Fin d, φ x a * K x a b * w x b := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have h3 : ∑ a : Fin d, ∑ b : Fin d, τ * φ x a * K x a b * (τ * φ x b) =
        τ ^ 2 * ∑ a : Fin d, ∑ b : Fin d, φ x a * K x a b * φ x b := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [h1, h2, h3, hsymm]
    ring
  have hQ'_0 : ∀ x,
      2 * (∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * φ x b) =
        2 * inner ℝ ((K x).toEuclideanLin (w x)) (φ x) := by
    intro x
    congr 1
    rw [real_inner_comm, inner_toEuclideanLin_eq_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hab : K x a b = K x b a := congrFun (congrFun (hK_symm x) b) a
    rw [hab]
    ring
  have hK_ab : ∀ a b, Continuous (fun x ↦ K x a b) := fun a b ↦
    (continuous_apply b).comp ((continuous_apply a).comp hK_cont)
  have hcont0 : Continuous (fun x ↦ ∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * w x b) :=
    continuous_sum_univ _ fun a ↦ continuous_sum_univ _ fun b ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp hw).mul (hK_ab a b)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.comp hw)
  have hcont1 : Continuous (fun x ↦ 2 * ∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * φ x b) :=
    continuous_const.mul (continuous_sum_univ _ fun a ↦ continuous_sum_univ _ fun b ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp hw).mul (hK_ab a b)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.comp hφ))
  have hcont2 : Continuous (fun x ↦ ∑ a : Fin d, ∑ b : Fin d, φ x a * K x a b * φ x b) :=
    continuous_sum_univ _ fun a ↦ continuous_sum_univ _ fun b ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp hφ).mul (hK_ab a b)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.comp hφ)
  have hi0 : MeasureTheory.IntegrableOn
      (fun x ↦ ∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * w x b) Ω MeasureTheory.volume :=
    hcont0.continuousOn.integrableOn_compact (box_isCompact L)
  have hi1 : MeasureTheory.IntegrableOn
      (fun x ↦ 2 * ∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * φ x b) Ω MeasureTheory.volume :=
    hcont1.continuousOn.integrableOn_compact (box_isCompact L)
  have hi2 : MeasureTheory.IntegrableOn
      (fun x ↦ ∑ a : Fin d, ∑ b : Fin d, φ x a * K x a b * φ x b) Ω MeasureTheory.volume :=
    hcont2.continuousOn.integrableOn_compact (box_isCompact L)
  have hpoly : ∀ τ, (∫ x in Ω, Q τ x ∂MeasureTheory.volume) =
      (∫ x in Ω, ∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * w x b ∂MeasureTheory.volume) +
        τ * (∫ x in Ω, 2 * ∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * φ x b
          ∂MeasureTheory.volume) +
        τ ^ 2 * (∫ x in Ω, ∑ a : Fin d, ∑ b : Fin d, φ x a * K x a b * φ x b
          ∂MeasureTheory.volume) := by
    intro τ
    have hfun : Q τ = fun x ↦
        (∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * w x b) +
          τ * (2 * ∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * φ x b) +
          τ ^ 2 * (∑ a : Fin d, ∑ b : Fin d, φ x a * K x a b * φ x b) :=
      funext (hQ_eq τ)
    have hfun_add1 : MeasureTheory.IntegrableOn (fun x ↦
        (∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * w x b) +
          τ * (2 * ∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * φ x b)) Ω
        MeasureTheory.volume := hi0.add (hi1.const_mul τ)
    have h1 := MeasureTheory.integral_add hfun_add1 (hi2.const_mul (τ ^ 2))
    have h2 := MeasureTheory.integral_add hi0 (hi1.const_mul τ)
    change ∫ x in Ω, Q τ x ∂MeasureTheory.volume = _
    rw [hfun]
    change (∫ x in Ω, ((∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * w x b +
        τ * (2 * ∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * φ x b)) +
        τ ^ 2 * ∑ a : Fin d, ∑ b : Fin d, φ x a * K x a b * φ x b) ∂MeasureTheory.volume) = _
    rw [h1, h2, MeasureTheory.integral_const_mul τ, MeasureTheory.integral_const_mul (τ ^ 2)]
  let c0 := ∫ x in Ω, ∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * w x b ∂MeasureTheory.volume
  let c1 := ∫ x in Ω, 2 * ∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * φ x b ∂MeasureTheory.volume
  let c2 := ∫ x in Ω, ∑ a : Fin d, ∑ b : Fin d, φ x a * K x a b * φ x b ∂MeasureTheory.volume
  have hd : HasDerivAt (fun τ : ℝ ↦ c0 + τ * c1 + τ ^ 2 * c2) c1 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const c1).const_add c0
    have h2 := ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const c2
    have ha := h1.add h2
    convert ha using 1
    · funext τ; simp [pow_two]
    · simp
  have hc1_eq : c1 = 2 * ∫ x in Ω, inner ℝ ((K x).toEuclideanLin (w x)) (φ x)
      ∂MeasureTheory.volume := by
    have hcongr : (fun x ↦ 2 * ∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * φ x b) =
        fun x ↦ 2 * inner ℝ ((K x).toEuclideanLin (w x)) (φ x) := funext hQ'_0
    change (∫ x in Ω, 2 * ∑ a : Fin d, ∑ b : Fin d, w x a * K x a b * φ x b
        ∂MeasureTheory.volume) = _
    rw [hcongr, MeasureTheory.integral_const_mul]
  rw [hc1_eq] at hd
  have hfun : (fun τ : ℝ ↦ c0 + τ * (2 * ∫ x in Ω, inner ℝ ((K x).toEuclideanLin (w x)) (φ x)
        ∂MeasureTheory.volume) + τ ^ 2 * c2) =
      fun τ : ℝ ↦ ∫ x in Ω, ∑ a : Fin d, ∑ b : Fin d,
        (w x + τ • φ x) a * K x a b * (w x + τ • φ x) b ∂MeasureTheory.volume :=
    funext fun τ ↦ by rw [← hc1_eq, ← hpoly τ]
  rwa [hfun] at hd

/-- First-order Euler–Lagrange equation (`\eqref{eq:acminmov}` $\to$ `\eqref{allencahn}`)
derived directly by taking the Gâteaux first variation of the Allen–Cahn minimizing-movement
objective `minimizingMovementStep E distSq dt u_n u` built from `modicaMortolaEnergy` on a
periodic square $\Omega = [-L, L]^2$:
$$\int_\Omega \left\langle \frac{u_{n+1} - u_n}{\delta t} -
  \left(\Delta u_{n+1} - \varepsilon^{-2} \nabla W(u_{n+1})\right),\, \varphi \right\rangle dx
  = 0.$$ -/
theorem allenCahn_minMov_euler_lagrange {d : ℕ}
    (L eps dt : ℝ) (heps : eps ≠ 0) (hdt : dt ≠ 0)
    (W : EuclideanSpace ℝ (Fin d) → ℝ) (hW : ContDiff ℝ 1 W)
    (u_n u_next φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (hun : Continuous u_n) (hu_next : ContDiff ℝ 2 u_next) (hφ : ContDiff ℝ 1 φ)
    (hper_u : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ b : Fin 2,
      u_next (x + (2 * L) • EuclideanSpace.single b 1) = u_next x)
    (hper_φ : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ b : Fin 2,
      φ (x + (2 * L) • EuclideanSpace.single b 1) = φ x)
    (hMin : ∀ τ : ℝ,
      let Ω := (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
        (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)
      let E : (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)) → ℝ := fun u ↦
        modicaMortolaEnergy MeasureTheory.volume eps Ω W u (spatialGradMatrix u)
      let distSq : (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)) →
          (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)) → ℝ := fun u v ↦
        eps * ∫ x in Ω, ‖u x - v x‖ ^ 2 ∂MeasureTheory.volume
      minimizingMovementStep E distSq dt u_n u_next ≤
        minimizingMovementStep E distSq dt u_n (fun x ↦ u_next x + τ • φ x)) :
    let Ω := (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
      (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)
    let gradW_next : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ gradient W (u_next x)
    ∫ x in Ω,
      inner ℝ ((1 / dt) • (u_next x - u_n x) -
        (spatialLaplacian u_next x - (1 / eps ^ 2) • gradW_next x)) (φ x)
      ∂MeasureTheory.volume = 0 := by
  intro Ω gradW_next
  by_cases hL : 0 ≤ L
  swap
  · have hΩ_empty : Ω = ∅ := by
      ext x
      simp only [Ω, Set.mem_image, Set.mem_prod, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_exists, not_and]
      intro p hp
      linarith [hp.1.1, hp.1.2]
    rw [hΩ_empty, MeasureTheory.setIntegral_empty]
  let E : (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)) → ℝ := fun u ↦
    modicaMortolaEnergy MeasureTheory.volume eps Ω W u (spatialGradMatrix u)
  let distSq : (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)) → ℝ := fun u v ↦
    eps * ∫ x in Ω, ‖u x - v x‖ ^ 2 ∂MeasureTheory.volume
  have hModica := periodic_modica_variation_hasDerivAt L eps W hW u_next φ hu_next hφ
  have hL2 := quadratic_variation_hasDerivAt L (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
    continuous_const (fun _ ↦ Matrix.isSymm_one) (fun x ↦ u_next x - u_n x) φ
    (hu_next.continuous.sub hun) hφ.continuous
  have hL2_eq : ∀ τ : ℝ, distSq (fun x ↦ u_next x + τ • φ x) u_n =
      eps * ∫ x in Ω, ∑ a : Fin d, ∑ b : Fin d,
        ((u_next x - u_n x) + τ • φ x) a * (1 : Matrix (Fin d) (Fin d) ℝ) a b *
          ((u_next x - u_n x) + τ • φ x) b ∂MeasureTheory.volume := by
    intro τ
    dsimp [distSq]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun (box_measurableSet L) fun x _ ↦ ?_
    have heq : (u_next x + τ • φ x) - u_n x = (u_next x - u_n x) + τ • φ x := by abel
    rw [heq, EuclideanSpace.real_norm_sq_eq]
    simp [Matrix.one_apply, sq]
  have hDist : HasDerivAt (fun τ : ℝ ↦ (1 / (2 * dt)) * distSq (fun x ↦ u_next x + τ • φ x) u_n)
      ((eps / dt) * ∫ x in Ω, inner ℝ (u_next x - u_n x) (φ x) ∂MeasureTheory.volume) 0 := by
    have hs := hL2.const_mul ((1 / (2 * dt)) * eps)
    have hcongr : (fun τ : ℝ ↦
        ((1 / (2 * dt)) * eps) * ∫ x in Ω, ∑ a : Fin d, ∑ b : Fin d,
          ((u_next x - u_n x) + τ • φ x) a * (1 : Matrix (Fin d) (Fin d) ℝ) a b *
            ((u_next x - u_n x) + τ • φ x) b ∂MeasureTheory.volume) =
        fun τ : ℝ ↦ (1 / (2 * dt)) * distSq (fun x ↦ u_next x + τ • φ x) u_n := by
      funext τ
      rw [hL2_eq τ, mul_assoc]
    have hsm : HasDerivAt (fun τ : ℝ ↦ (1 / (2 * dt)) * distSq (fun x ↦ u_next x + τ • φ x) u_n)
        (((1 / (2 * dt)) * eps) * (2 * ∫ x in Ω,
          inner ℝ ((1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (u_next x - u_n x)) (φ x)
          ∂MeasureTheory.volume)) 0 := by
      simpa only [← hcongr] using hs
    convert hsm using 1
    simp_rw [toEuclideanLin_one_apply]
    field_simp [hdt]
  have hTot := hModica.add hDist
  have hLocal : IsLocalMin (fun τ : ℝ ↦ minimizingMovementStep E distSq dt u_n
      (fun x ↦ u_next x + τ • φ x)) 0 := by
    refine Filter.Eventually.of_forall fun τ ↦ ?_
    have hz : (fun x ↦ u_next x + (0 : ℝ) • φ x) = u_next := by
      funext x
      simp
    dsimp only
    rw [hz]
    exact hMin τ
  have hZero : eps * (∫ x in Ω, ∑ a : Fin d, ∑ b : Fin 2,
      spatialGradMatrix u_next x a b * spatialGradMatrix φ x a b ∂MeasureTheory.volume) +
      (1 / eps) * (∫ x in Ω, fderiv ℝ W (u_next x) (φ x) ∂MeasureTheory.volume) +
      (eps / dt) * ∫ x in Ω, inner ℝ (u_next x - u_n x) (φ x) ∂MeasureTheory.volume = 0 := by
    have h0 := hLocal.hasDerivAt_eq_zero hTot
    convert h0 using 1
  have hibp := periodic_box_ibp_component hL u_next φ hu_next hφ hper_u hper_φ
  have hW_inner : ∀ x, fderiv ℝ W (u_next x) (φ x) = inner ℝ (gradW_next x) (φ x) := fun x ↦ by
    have hfd := ((hW.differentiable (by norm_num) (u_next x)).hasGradientAt).hasFDerivAt
    have h1 := ((hW.differentiable (by norm_num) (u_next x)).hasFDerivAt).unique hfd
    have h2 : fderiv ℝ W (u_next x) (φ x) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient W (u_next x))) (φ x) := by
      rw [h1]
    simp [gradW_next, h2]
  have hW_i : MeasureTheory.IntegrableOn (fun x ↦ inner ℝ (gradW_next x) (φ x)) Ω
      MeasureTheory.volume := by
    have hc : Continuous (fun x ↦ fderiv ℝ W (u_next x) (φ x)) :=
      ((hW.continuous_fderiv (by norm_num)).comp hu_next.continuous).clm_apply hφ.continuous
    have hcg : (fun x ↦ inner ℝ (gradW_next x) (φ x)) = fun x ↦ fderiv ℝ W (u_next x) (φ x) :=
      funext fun x ↦ (hW_inner x).symm
    rw [hcg]
    exact hc.continuousOn.integrableOn_compact (box_isCompact L)
  have hlap_u_c : Continuous (spatialLaplacian u_next) :=
    continuous_sum_univ _ fun b ↦
      continuous_snd_dir_deriv u_next hu_next (EuclideanSpace.single b 1)
  have hlap_i : MeasureTheory.IntegrableOn (fun x ↦ inner ℝ (spatialLaplacian u_next x) (φ x))
      Ω MeasureTheory.volume :=
    (hlap_u_c.inner hφ.continuous).continuousOn.integrableOn_compact (box_isCompact L)
  have hdiff_i : MeasureTheory.IntegrableOn (fun x ↦ inner ℝ (u_next x - u_n x) (φ x)) Ω
      MeasureTheory.volume :=
    ((hu_next.continuous.sub hun).inner hφ.continuous).continuousOn.integrableOn_compact
      (box_isCompact L)
  have hcomb :
      ∫ x in Ω,
          inner ℝ ((1 / dt) • (u_next x - u_n x) -
            (spatialLaplacian u_next x - (1 / eps ^ 2) • gradW_next x)) (φ x)
          ∂MeasureTheory.volume =
        (1 / dt) * ∫ x in Ω, inner ℝ (u_next x - u_n x) (φ x) ∂MeasureTheory.volume -
          (∫ x in Ω, inner ℝ (spatialLaplacian u_next x) (φ x) ∂MeasureTheory.volume -
            (1 / eps ^ 2) * ∫ x in Ω, inner ℝ (gradW_next x) (φ x) ∂MeasureTheory.volume) := by
    have hpt : (fun x ↦
        inner ℝ ((1 / dt) • (u_next x - u_n x) -
          (spatialLaplacian u_next x - (1 / eps ^ 2) • gradW_next x)) (φ x)) =
        fun x ↦ (1 / dt) * inner ℝ (u_next x - u_n x) (φ x) -
          (inner ℝ (spatialLaplacian u_next x) (φ x) -
            (1 / eps ^ 2) * inner ℝ (gradW_next x) (φ x)) := by
      ext x
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    have hsub2 :
        ∫ x in Ω, (inner ℝ (spatialLaplacian u_next x) (φ x) -
            (1 / eps ^ 2) * inner ℝ (gradW_next x) (φ x)) ∂MeasureTheory.volume =
          (∫ x in Ω, inner ℝ (spatialLaplacian u_next x) (φ x) ∂MeasureTheory.volume) -
            (1 / eps ^ 2) * ∫ x in Ω, inner ℝ (gradW_next x) (φ x) ∂MeasureTheory.volume := by
      rw [MeasureTheory.integral_sub
        (f := fun x ↦ inner ℝ (spatialLaplacian u_next x) (φ x))
        (g := fun x ↦ (1 / eps ^ 2) * inner ℝ (gradW_next x) (φ x))
        hlap_i (hW_i.const_mul _),
        MeasureTheory.integral_const_mul (1 / eps ^ 2)]
    have hsub1 :
        ∫ x in Ω, ((1 / dt) * inner ℝ (u_next x - u_n x) (φ x) -
            (inner ℝ (spatialLaplacian u_next x) (φ x) -
              (1 / eps ^ 2) * inner ℝ (gradW_next x) (φ x))) ∂MeasureTheory.volume =
          (1 / dt) * (∫ x in Ω, inner ℝ (u_next x - u_n x) (φ x) ∂MeasureTheory.volume) -
            ∫ x in Ω, (inner ℝ (spatialLaplacian u_next x) (φ x) -
              (1 / eps ^ 2) * inner ℝ (gradW_next x) (φ x)) ∂MeasureTheory.volume := by
      have hsub_i : MeasureTheory.Integrable
          (fun x ↦ inner ℝ (spatialLaplacian u_next x) (φ x) -
            (1 / eps ^ 2) * inner ℝ (gradW_next x) (φ x))
          (MeasureTheory.volume.restrict Ω) :=
        hlap_i.sub (hW_i.const_mul _)
      rw [MeasureTheory.integral_sub (hdiff_i.const_mul _) hsub_i,
        MeasureTheory.integral_const_mul (1 / dt)]
    rw [hpt, hsub1, hsub2]
  rw [hibp] at hZero
  simp_rw [hW_inner] at hZero
  have hmul : eps * ((1 / dt) * ∫ x in Ω, inner ℝ (u_next x - u_n x) (φ x)
        ∂MeasureTheory.volume -
      (∫ x in Ω, inner ℝ (spatialLaplacian u_next x) (φ x) ∂MeasureTheory.volume -
        (1 / eps ^ 2) * ∫ x in Ω, inner ℝ (gradW_next x) (φ x) ∂MeasureTheory.volume)) = 0 := by
    calc
      eps * ((1 / dt) * ∫ x in Ω, inner ℝ (u_next x - u_n x) (φ x) ∂MeasureTheory.volume -
          (∫ x in Ω, inner ℝ (spatialLaplacian u_next x) (φ x) ∂MeasureTheory.volume -
            (1 / eps ^ 2) * ∫ x in Ω, inner ℝ (gradW_next x) (φ x) ∂MeasureTheory.volume))
        = eps * (-∫ x in Ω, inner ℝ (spatialLaplacian u_next x) (φ x) ∂MeasureTheory.volume) +
            (1 / eps) * ∫ x in Ω, inner ℝ (gradW_next x) (φ x) ∂MeasureTheory.volume +
            (eps / dt) * ∫ x in Ω, inner ℝ (u_next x - u_n x) (φ x) ∂MeasureTheory.volume := by
          field_simp [heps, hdt]
          ring
      _ = 0 := hZero
  rw [hcomb]
  exact (mul_eq_zero.mp hmul).resolve_left heps

private lemma sum_sq_symm_mulVec {d : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.IsSymm)
    (G : Matrix (Fin d) (Fin 2) ℝ) (v : Fin d → ℝ) :
    ∑ j : Fin 2, ((S * Gᵀ).mulVec v j) ^ 2 =
      ∑ a : Fin d, ∑ b : Fin d, v a * (G * (S * S) * Gᵀ) a b * v b := by
  have hS01 : S 0 1 = S 1 0 := congrFun (congrFun hS 1) 0
  have expand1 (a b : Fin d) :
      v a * (G * (S * S) * Gᵀ) a b * v b =
        (v a * (S 0 0 * G a 0 + S 0 1 * G a 1)) * (v b * (S 0 0 * G b 0 + S 0 1 * G b 1)) +
        (v a * (S 1 0 * G a 0 + S 1 1 * G a 1)) * (v b * (S 1 0 * G b 0 + S 1 1 * G b 1)) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    rw [hS01]
    ring
  simp_rw [expand1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [sq, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, Finset.mul_sum, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Pointwise quadratic form identity equating the integrand of `Defs.tripleJunctionPenalty` with
$\frac{J_{u_n}(x)}{A_W} (u(x) - u_n(x))^\top G_n (G_n^\top G_n + I_2)^{-2} G_n^\top
(u(x) - u_n(x))$. -/
theorem tripleJunctionPenalty_integrand_eq {d : ℕ} (A_W : ℝ)
    (G : Matrix (Fin d) (Fin 2) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    (jacobianDet G / A_W) *
      ∑ j : Fin 2,
        ((((gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * Gᵀ).mulVec w.ofLp) j) ^ 2 =
    (jacobianDet G / A_W) *
      ∑ a : Fin d, ∑ b : Fin d,
        w a * (G * ((gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * Gᵀ) a b * w b := by
  congr 1
  set S : Matrix (Fin 2) (Fin 2) ℝ := (gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹
  have hS_symm : S.IsSymm := by
    refine Matrix.IsSymm.inv ?_
    ext i j
    simp [gramMatrix_def, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, eq_comm, mul_comm]
  have hS2 : ((gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ = S * S := by
    simp only [S, sq, Matrix.mul_inv_rev]
  rw [hS2]
  exact sum_sq_symm_mulVec S hS_symm G w.ofLp

/-- Integral identity rewriting `Defs.tripleJunctionPenalty` as the symmetric quadratic form
associated with $\frac{J_{u_n}}{A_W} G_n (G_n^\top G_n + I_2)^{-2} G_n^\top$. -/
theorem tripleJunctionPenalty_eq_quad_integral {d : ℕ}
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))) (A_W : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u_n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (gradU_n : EuclideanSpace ℝ (Fin 2) → Matrix (Fin d) (Fin 2) ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)) :
    tripleJunctionPenalty μ A_W Ω u_n gradU_n u =
      ∫ x in Ω,
        (jacobianDet (gradU_n x) / A_W) *
          ∑ a : Fin d, ∑ b : Fin d,
            (u x - u_n x) a *
              (gradU_n x * ((gramMatrix (gradU_n x) + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
                (gradU_n x)ᵀ) a b *
              (u x - u_n x) b ∂μ := by
  rw [tripleJunctionPenalty_def]
  congr 1
  ext x
  exact tripleJunctionPenalty_integrand_eq A_W (gradU_n x) (u x - u_n x)

/-- First-variation identity combining the $L^2$ movement penalty and `Defs.tripleJunctionPenalty`
into the inverse mobility inner product $\frac{\varepsilon}{\delta t} \int_\Omega
\langle M(\nabla u_n)^{-1}(u - u_n), \varphi \rangle d\mu$. -/
theorem drag_minMov_first_variation {d : ℕ}
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)))
    (A_W eps m_TJ dt : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hΩ : MeasurableSet Ω)
    (u_n u φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (gradU_n : EuclideanSpace ℝ (Fin 2) → Matrix (Fin d) (Fin 2) ℝ)
    (heps : eps ≠ 0) (hm : m_TJ ≠ 0) (hdt : dt ≠ 0)
    (hInt1 : MeasureTheory.IntegrableOn (fun x ↦ inner ℝ (u x - u_n x) (φ x)) Ω μ)
    (hInt2 : MeasureTheory.IntegrableOn
      (fun x ↦
        (jacobianDet (gradU_n x) / A_W) *
          inner ℝ
            (((gradU_n x) * ((gramMatrix (gradU_n x) + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
              (gradU_n x)ᵀ).toEuclideanLin (u x - u_n x))
            (φ x)) Ω μ) :
    (eps / dt) * ∫ x in Ω, inner ℝ (u x - u_n x) (φ x) ∂μ +
      (1 / (m_TJ * dt)) *
        ∫ x in Ω,
          (jacobianDet (gradU_n x) / A_W) *
            inner ℝ
              (((gradU_n x) * ((gramMatrix (gradU_n x) + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
                (gradU_n x)ᵀ).toEuclideanLin (u x - u_n x))
              (φ x) ∂μ =
      (eps / dt) *
        ∫ x in Ω,
          inner ℝ ((invMobilityMatrix A_W eps m_TJ (gradU_n x)).toEuclideanLin (u x - u_n x))
            (φ x) ∂μ := by
  have hpt : ∀ x,
      (eps / dt) * inner ℝ (u x - u_n x) (φ x) +
        (1 / (m_TJ * dt)) *
          ((jacobianDet (gradU_n x) / A_W) *
            inner ℝ
              (((gradU_n x) * ((gramMatrix (gradU_n x) + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
                (gradU_n x)ᵀ).toEuclideanLin (u x - u_n x))
              (φ x)) =
      (eps / dt) *
        inner ℝ ((invMobilityMatrix A_W eps m_TJ (gradU_n x)).toEuclideanLin (u x - u_n x))
          (φ x) := by
    intro x
    have hvec :
        (invMobilityMatrix A_W eps m_TJ (gradU_n x)).toEuclideanLin (u x - u_n x) =
          (u x - u_n x) +
            (jacobianDet (gradU_n x) / (eps * m_TJ * A_W)) •
              ((gradU_n x) * ((gramMatrix (gradU_n x) + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
                (gradU_n x)ᵀ).toEuclideanLin (u x - u_n x) := by
      ext a
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, invMobilityMatrix_def,
        toEuclideanLin_apply_eq_mulVec, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hvec, inner_add_left, real_inner_smul_left]
    field_simp [heps, hm, hdt]
  calc
    (eps / dt) * ∫ x in Ω, inner ℝ (u x - u_n x) (φ x) ∂μ +
        (1 / (m_TJ * dt)) *
          ∫ x in Ω,
            (jacobianDet (gradU_n x) / A_W) *
              inner ℝ
                (((gradU_n x) *
                  ((gramMatrix (gradU_n x) + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
                  (gradU_n x)ᵀ).toEuclideanLin (u x - u_n x))
                (φ x) ∂μ
      = ∫ x in Ω,
          ((eps / dt) * inner ℝ (u x - u_n x) (φ x) +
            (1 / (m_TJ * dt)) *
              ((jacobianDet (gradU_n x) / A_W) *
                inner ℝ
                  (((gradU_n x) *
                    ((gramMatrix (gradU_n x) + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
                    (gradU_n x)ᵀ).toEuclideanLin (u x - u_n x))
                  (φ x))) ∂μ := by
          rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
            ← MeasureTheory.integral_add (hInt1.const_mul _) (hInt2.const_mul _)]
    _ = ∫ x in Ω,
          (eps / dt) *
            inner ℝ ((invMobilityMatrix A_W eps m_TJ (gradU_n x)).toEuclideanLin (u x - u_n x))
              (φ x) ∂μ :=
          MeasureTheory.setIntegral_congr_fun hΩ fun x _ ↦ hpt x
    _ = (eps / dt) *
          ∫ x in Ω,
            inner ℝ ((invMobilityMatrix A_W eps m_TJ (gradU_n x)).toEuclideanLin (u x - u_n x))
              (φ x) ∂μ := by
          rw [MeasureTheory.integral_const_mul]

private lemma continuous_matrix_inv_of_isUnit {X : Type*} [TopologicalSpace X] {n : ℕ}
    (M : X → Matrix (Fin n) (Fin n) ℝ) (hM : Continuous M) (hU : ∀ x, IsUnit (M x)) :
    Continuous (fun x ↦ (M x)⁻¹) := by
  have hdet : ∀ x, (M x).det ≠ 0 := fun x ↦ ((Matrix.isUnit_iff_isUnit_det _).mp (hU x)).ne_zero
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (hM.matrix_det.inv₀ hdet).smul hM.matrix_adjugate

/-- Full Euler–Lagrange derivation (`6-variational.tex:78-87`) of the time-discrete
triple-junction-drag phase-field equation `\eqref{eq:dragphasefield}` from minimality of the
coupled minimizing-movement functional built from `minimizingMovementStep`, `modicaMortolaEnergy`,
and `tripleJunctionPenalty`. Multiplying the derived weak stationarity identity
$$M(\nabla u_n)^{-1}\frac{u_{n+1} - u_n}{\delta t} =
  \Delta u_{n+1} - \varepsilon^{-2}\nabla W(u_{n+1})$$
pointwise by $M(\nabla u_n)$ via `Mobility.mobilityMatrix_mul_invMobilityMatrix` yields the
time-discrete evolution law `(u_next x - u_n x) / dt = M(∇u_n x)(Δ u_next x - ε⁻² ∇W(u_next x))`. -/
theorem drag_minMov_euler_lagrange {d : ℕ}
    (A_W eps m_TJ L dt : ℝ) (hL : 0 < L)
    (hA : 0 < A_W) (heps : 0 < eps) (hm : 0 < m_TJ) (hdt : 0 < dt)
    (W : EuclideanSpace ℝ (Fin d) → ℝ) (hW : ContDiff ℝ 1 W)
    (u_n u_next : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (hun : ContDiff ℝ 1 u_n) (hu_next : ContDiff ℝ 2 u_next)
    (hper_un : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ b : Fin 2,
      u_n (x + (2 * L) • EuclideanSpace.single b 1) = u_n x)
    (hper_next : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ b : Fin 2,
      u_next (x + (2 * L) • EuclideanSpace.single b 1) = u_next x)
    (hMin : ∀ φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ 1 φ →
      (∀ x : EuclideanSpace ℝ (Fin 2), ∀ b : Fin 2,
        φ (x + (2 * L) • EuclideanSpace.single b 1) = φ x) →
      ∀ τ : ℝ,
      let Ω := (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
        (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)
      let E : (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)) → ℝ := fun u ↦
        modicaMortolaEnergy MeasureTheory.volume eps Ω W u (spatialGradMatrix u)
      let distSq : (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)) →
          (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)) → ℝ := fun u v ↦
        eps * (∫ x in Ω, ‖u x - v x‖ ^ 2 ∂MeasureTheory.volume) +
          (1 / m_TJ) * tripleJunctionPenalty MeasureTheory.volume A_W Ω v (spatialGradMatrix v) u
      minimizingMovementStep E distSq dt u_n u_next ≤
        minimizingMovementStep E distSq dt u_n (fun x ↦ u_next x + τ • φ x)) :
    let Ω := (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ''
      (Set.Icc (-L) L ×ˢ Set.Icc (-L) L)
    let gradW_next : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ gradient W (u_next x)
    (∀ φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ 1 φ →
      (∀ x : EuclideanSpace ℝ (Fin 2), ∀ b : Fin 2,
        φ (x + (2 * L) • EuclideanSpace.single b 1) = φ x) →
      ∫ x in Ω,
        inner ℝ ((1 / dt) •
            (invMobilityMatrix A_W eps m_TJ (spatialGradMatrix u_n x)).toEuclideanLin
              (u_next x - u_n x) -
          (spatialLaplacian u_next x - (1 / eps ^ 2) • gradW_next x)) (φ x)
        ∂MeasureTheory.volume = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        (1 / dt) • (u_next x - u_n x) =
          (mobilityMatrix A_W eps m_TJ (spatialGradMatrix u_n x)).toEuclideanLin
            (spatialLaplacian u_next x - (1 / eps ^ 2) • gradW_next x)) := by
  intro Ω gradW_next
  have hgrad_un_cont : Continuous (spatialGradMatrix u_n) := by
    change Continuous (fun x a b ↦ spatialGradMatrix u_n x a b)
    rw [continuous_pi_iff]
    intro a
    rw [continuous_pi_iff]
    intro b
    exact (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp
      ((hun.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hG_norm : Continuous (fun x ↦ gramMatrix (spatialGradMatrix u_n x)) := by
    change Continuous (fun x i j ↦ gramMatrix (spatialGradMatrix u_n x) i j)
    rw [continuous_pi_iff]
    intro i
    rw [continuous_pi_iff]
    intro j
    simp only [gramMatrix_def, Matrix.mul_apply, Matrix.transpose_apply]
    exact continuous_sum_univ _ fun a ↦
      ((continuous_apply i).comp ((continuous_apply a).comp hgrad_un_cont)).mul
        ((continuous_apply j).comp ((continuous_apply a).comp hgrad_un_cont))
  have hJ_cont : Continuous (fun x ↦ jacobianDet (spatialGradMatrix u_n x)) :=
    (hG_norm.matrix_det).sqrt
  have hS_cont : Continuous
      (fun x ↦ ((gramMatrix (spatialGradMatrix u_n x) + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹) :=
    continuous_matrix_inv_of_isUnit _ ((hG_norm.add continuous_const).pow 2) fun x ↦
      (gramMatrix_add_one_sq_posDef (spatialGradMatrix u_n x)).isUnit
  let P : EuclideanSpace ℝ (Fin 2) → Matrix (Fin d) (Fin d) ℝ := fun x ↦
    (jacobianDet (spatialGradMatrix u_n x) / A_W) •
      ((spatialGradMatrix u_n x *
        ((gramMatrix (spatialGradMatrix u_n x) + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹) *
        (spatialGradMatrix u_n x)ᵀ)
  have hP_cont : Continuous P :=
    (hJ_cont.div_const A_W).smul
      ((hgrad_un_cont.matrix_mul hS_cont).matrix_mul hgrad_un_cont.matrix_transpose)
  have hP_symm : ∀ x, (P x).IsSymm := by
    intro x
    refine Matrix.IsSymm.smul ?_ _
    have hS_symm :
        ((gramMatrix (spatialGradMatrix u_n x) + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹.IsSymm :=
      Matrix.IsSymm.inv
        (Matrix.IsSymm.pow
          (Matrix.IsSymm.add (gramMatrix_isHermitian _).isSymm Matrix.isSymm_one) 2)
    ext i j
    rw [Matrix.transpose_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    set Sx := ((gramMatrix (spatialGradMatrix u_n x) + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹
    have hs : ∀ a b, Sx b a = Sx a b := fun a b ↦ congrFun (congrFun hS_symm a) b
    have hsum1 :
        ∑ k : Fin 2, (∑ l : Fin 2, spatialGradMatrix u_n x j l * Sx l k) *
            spatialGradMatrix u_n x i k =
          ∑ k : Fin 2, ∑ l : Fin 2,
            spatialGradMatrix u_n x j l * Sx l k * spatialGradMatrix u_n x i k :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul _ _ _
    have hsum2 :
        ∑ k : Fin 2, (∑ l : Fin 2, spatialGradMatrix u_n x i l * Sx l k) *
            spatialGradMatrix u_n x j k =
          ∑ k : Fin 2, ∑ l : Fin 2,
            spatialGradMatrix u_n x i l * Sx l k * spatialGradMatrix u_n x j k :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul _ _ _
    rw [hsum1, hsum2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← hs l k]
    ring
  have hInvM_cont :
      Continuous (fun x ↦ invMobilityMatrix A_W eps m_TJ (spatialGradMatrix u_n x)) := by
    change Continuous (fun x a b ↦ invMobilityMatrix A_W eps m_TJ (spatialGradMatrix u_n x) a b)
    rw [continuous_pi_iff]
    intro a
    rw [continuous_pi_iff]
    intro b
    simp_rw [invMobilityMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    refine continuous_const.add ?_
    have hM_mul : Continuous (fun x ↦
        spatialGradMatrix u_n x *
          ((gramMatrix (spatialGradMatrix u_n x) + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
          (spatialGradMatrix u_n x)ᵀ) :=
      (hgrad_un_cont.matrix_mul hS_cont).matrix_mul hgrad_un_cont.matrix_transpose
    exact (hJ_cont.div_const (eps * m_TJ * A_W)).mul
      ((continuous_apply b).comp ((continuous_apply a).comp hM_mul))
  have hInv_c : Continuous (fun x ↦
      (invMobilityMatrix A_W eps m_TJ (spatialGradMatrix u_n x)).toEuclideanLin
        (u_next x - u_n x)) := by
    have hvec : Continuous (fun x (a : Fin d) ↦
        (invMobilityMatrix A_W eps m_TJ (spatialGradMatrix u_n x)).toEuclideanLin
          (u_next x - u_n x) a) := by
      rw [continuous_pi_iff]
      intro a
      simp_rw [toEuclideanLin_apply_eq_mulVec]
      exact continuous_sum_univ _ fun b ↦
        ((continuous_apply b).comp ((continuous_apply a).comp hInvM_cont)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.comp
            (hu_next.continuous.sub hun.continuous))
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp hvec
  have hweak : ∀ φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ 1 φ →
      (∀ x : EuclideanSpace ℝ (Fin 2), ∀ b : Fin 2,
        φ (x + (2 * L) • EuclideanSpace.single b 1) = φ x) →
      ∫ x in Ω,
        inner ℝ ((1 / dt) •
            (invMobilityMatrix A_W eps m_TJ (spatialGradMatrix u_n x)).toEuclideanLin
              (u_next x - u_n x) -
          (spatialLaplacian u_next x - (1 / eps ^ 2) • gradW_next x)) (φ x)
        ∂MeasureTheory.volume = 0 := by
    intro φ hφ hper_φ
    let E : (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)) → ℝ := fun u ↦
      modicaMortolaEnergy MeasureTheory.volume eps Ω W u (spatialGradMatrix u)
    let distSq : (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)) →
        (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)) → ℝ := fun u v ↦
      eps * (∫ x in Ω, ‖u x - v x‖ ^ 2 ∂MeasureTheory.volume) +
        (1 / m_TJ) * tripleJunctionPenalty MeasureTheory.volume A_W Ω v (spatialGradMatrix v) u
    have hModica := periodic_modica_variation_hasDerivAt L eps W hW u_next φ hu_next hφ
    have hL2 := quadratic_variation_hasDerivAt L (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
      continuous_const (fun _ ↦ Matrix.isSymm_one) (fun x ↦ u_next x - u_n x) φ
      (hu_next.continuous.sub hun.continuous) hφ.continuous
    have hTJ := quadratic_variation_hasDerivAt L P hP_cont hP_symm (fun x ↦ u_next x - u_n x) φ
      (hu_next.continuous.sub hun.continuous) hφ.continuous
    have hDist_eq : ∀ τ : ℝ, distSq (fun x ↦ u_next x + τ • φ x) u_n =
        eps * (∫ x in Ω, ∑ a : Fin d, ∑ b : Fin d,
            ((u_next x - u_n x) + τ • φ x) a * (1 : Matrix (Fin d) (Fin d) ℝ) a b *
              ((u_next x - u_n x) + τ • φ x) b ∂MeasureTheory.volume) +
          (1 / m_TJ) * (∫ x in Ω, ∑ a : Fin d, ∑ b : Fin d,
            ((u_next x - u_n x) + τ • φ x) a * P x a b *
              ((u_next x - u_n x) + τ • φ x) b ∂MeasureTheory.volume) := by
      intro τ
      dsimp [distSq]
      rw [tripleJunctionPenalty_eq_quad_integral]
      congr 1
      · congr 1
        refine MeasureTheory.setIntegral_congr_fun (box_measurableSet L) fun x _ ↦ ?_
        have heq : (u_next x + τ • φ x) - u_n x = (u_next x - u_n x) + τ • φ x := by abel
        rw [heq, EuclideanSpace.real_norm_sq_eq]
        simp [Matrix.one_apply, sq]
      · congr 1
        refine MeasureTheory.setIntegral_congr_fun (box_measurableSet L) fun x _ ↦ ?_
        have heq : (u_next x + τ • φ x) - u_n x = (u_next x - u_n x) + τ • φ x := by abel
        rw [heq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        dsimp only [P]
        simp only [Matrix.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, div_eq_mul_inv]
        ring
    have hDist_d :
        HasDerivAt (fun τ : ℝ ↦ (1 / (2 * dt)) * distSq (fun x ↦ u_next x + τ • φ x) u_n)
          ((eps / dt) * ∫ x in Ω, inner ℝ (u_next x - u_n x) (φ x) ∂MeasureTheory.volume +
            (1 / (m_TJ * dt)) * ∫ x in Ω,
              (jacobianDet (spatialGradMatrix u_n x) / A_W) *
                inner ℝ
                  ((spatialGradMatrix u_n x *
                    ((gramMatrix (spatialGradMatrix u_n x) +
                      (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
                    (spatialGradMatrix u_n x)ᵀ).toEuclideanLin (u_next x - u_n x))
                  (φ x) ∂MeasureTheory.volume) 0 := by
      have h1 := hL2.const_mul ((1 / (2 * dt)) * eps)
      have h2 := hTJ.const_mul ((1 / (2 * dt)) * (1 / m_TJ))
      have h12 := h1.add h2
      have hcongr1 :
          (fun τ : ℝ ↦ ((1 / (2 * dt)) * eps) * (∫ x in Ω, ∑ a : Fin d, ∑ b : Fin d,
              ((u_next x - u_n x) + τ • φ x) a * (1 : Matrix (Fin d) (Fin d) ℝ) a b *
                ((u_next x - u_n x) + τ • φ x) b ∂MeasureTheory.volume) +
            ((1 / (2 * dt)) * (1 / m_TJ)) * (∫ x in Ω, ∑ a : Fin d, ∑ b : Fin d,
              ((u_next x - u_n x) + τ • φ x) a * P x a b *
                ((u_next x - u_n x) + τ • φ x) b ∂MeasureTheory.volume)) =
          fun τ : ℝ ↦ (1 / (2 * dt)) * distSq (fun x ↦ u_next x + τ • φ x) u_n := by
        funext τ
        rw [hDist_eq τ]
        ring
      have h12' :
          HasDerivAt (fun τ : ℝ ↦ (1 / (2 * dt)) * distSq (fun x ↦ u_next x + τ • φ x) u_n)
            (((1 / (2 * dt)) * eps) *
                (2 * ∫ x in Ω, inner ℝ ((1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin
                  (u_next x - u_n x)) (φ x) ∂MeasureTheory.volume) +
              ((1 / (2 * dt)) * (1 / m_TJ)) *
                (2 * ∫ x in Ω, inner ℝ ((P x).toEuclideanLin (u_next x - u_n x)) (φ x)
                  ∂MeasureTheory.volume)) 0 := by
        convert h12 using 1
        exact hcongr1.symm
      convert h12' using 1
      have ha_eq : ((1 / (2 * dt)) * eps) *
          (2 * ∫ x in Ω, inner ℝ ((1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (u_next x - u_n x))
            (φ x) ∂MeasureTheory.volume) =
          (eps / dt) * ∫ x in Ω, inner ℝ (u_next x - u_n x) (φ x) ∂MeasureTheory.volume := by
        simp_rw [toEuclideanLin_one_apply]
        field_simp [hdt.ne']
      have hb_eq : ((1 / (2 * dt)) * (1 / m_TJ)) *
          (2 * ∫ x in Ω, inner ℝ ((P x).toEuclideanLin (u_next x - u_n x)) (φ x)
            ∂MeasureTheory.volume) =
          (1 / (m_TJ * dt)) * ∫ x in Ω,
            (jacobianDet (spatialGradMatrix u_n x) / A_W) *
              inner ℝ
                ((spatialGradMatrix u_n x *
                  ((gramMatrix (spatialGradMatrix u_n x) + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
                  (spatialGradMatrix u_n x)ᵀ).toEuclideanLin (u_next x - u_n x))
                (φ x) ∂MeasureTheory.volume := by
        have hP_int : (∫ x in Ω, inner ℝ ((P x).toEuclideanLin (u_next x - u_n x)) (φ x)
            ∂MeasureTheory.volume) =
            ∫ x in Ω, (jacobianDet (spatialGradMatrix u_n x) / A_W) *
              inner ℝ
                ((spatialGradMatrix u_n x *
                  ((gramMatrix (spatialGradMatrix u_n x) + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
                  (spatialGradMatrix u_n x)ᵀ).toEuclideanLin (u_next x - u_n x))
                (φ x) ∂MeasureTheory.volume := by
          refine MeasureTheory.setIntegral_congr_fun (box_measurableSet L) fun x _ ↦ ?_
          have hlin : (P x).toEuclideanLin (u_next x - u_n x) =
              (jacobianDet (spatialGradMatrix u_n x) / A_W) •
                ((spatialGradMatrix u_n x *
                  ((gramMatrix (spatialGradMatrix u_n x) + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
                  (spatialGradMatrix u_n x)ᵀ).toEuclideanLin (u_next x - u_n x)) := by
            simp only [P, map_smul, LinearMap.smul_apply]
          rw [hlin, real_inner_smul_left]
        rw [hP_int]
        field_simp [hdt.ne', hm.ne']
      rw [ha_eq, hb_eq]
    have hTot := hModica.add hDist_d
    have hLocal : IsLocalMin (fun τ : ℝ ↦ minimizingMovementStep E distSq dt u_n
        (fun x ↦ u_next x + τ • φ x)) 0 := by
      refine Filter.Eventually.of_forall fun τ ↦ ?_
      have hz : (fun x ↦ u_next x + (0 : ℝ) • φ x) = u_next := by
        funext x
        simp
      dsimp only
      rw [hz]
      exact hMin φ hφ hper_φ τ
    have hZero := hLocal.hasDerivAt_eq_zero hTot
    have hInt1 : MeasureTheory.IntegrableOn (fun x ↦ inner ℝ (u_next x - u_n x) (φ x)) Ω
        MeasureTheory.volume :=
      ((hu_next.continuous.sub hun.continuous).inner
        hφ.continuous).continuousOn.integrableOn_compact (box_isCompact L)
    have hInt2 : MeasureTheory.IntegrableOn
        (fun x ↦ (jacobianDet (spatialGradMatrix u_n x) / A_W) *
          inner ℝ
            ((spatialGradMatrix u_n x *
              ((gramMatrix (spatialGradMatrix u_n x) + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
              (spatialGradMatrix u_n x)ᵀ).toEuclideanLin (u_next x - u_n x))
            (φ x)) Ω MeasureTheory.volume := by
      have hc : Continuous (fun x ↦ (jacobianDet (spatialGradMatrix u_n x) / A_W) *
          inner ℝ
            ((spatialGradMatrix u_n x *
              ((gramMatrix (spatialGradMatrix u_n x) + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
              (spatialGradMatrix u_n x)ᵀ).toEuclideanLin (u_next x - u_n x))
            (φ x)) := by
        have hlin : (fun x ↦ (jacobianDet (spatialGradMatrix u_n x) / A_W) *
            inner ℝ
              ((spatialGradMatrix u_n x *
                ((gramMatrix (spatialGradMatrix u_n x) + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
                (spatialGradMatrix u_n x)ᵀ).toEuclideanLin (u_next x - u_n x))
              (φ x)) = fun x ↦ inner ℝ ((P x).toEuclideanLin (u_next x - u_n x)) (φ x) := by
          ext x
          have hl : (P x).toEuclideanLin (u_next x - u_n x) =
              (jacobianDet (spatialGradMatrix u_n x) / A_W) •
                ((spatialGradMatrix u_n x *
                  ((gramMatrix (spatialGradMatrix u_n x) + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ *
                  (spatialGradMatrix u_n x)ᵀ).toEuclideanLin (u_next x - u_n x)) := by
            simp only [P, map_smul, LinearMap.smul_apply]
          rw [hl, real_inner_smul_left]
        rw [hlin]
        have hPv : Continuous (fun x ↦ (P x).toEuclideanLin (u_next x - u_n x)) := by
          have hvec :
              Continuous (fun x (a : Fin d) ↦ (P x).toEuclideanLin (u_next x - u_n x) a) := by
            rw [continuous_pi_iff]
            intro a
            simp_rw [toEuclideanLin_apply_eq_mulVec]
            exact continuous_sum_univ _ fun b ↦
              ((continuous_apply b).comp ((continuous_apply a).comp hP_cont)).mul
                ((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.comp
                  (hu_next.continuous.sub hun.continuous))
          exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp hvec
        exact hPv.inner hφ.continuous
      exact hc.continuousOn.integrableOn_compact (box_isCompact L)
    have hcomb_fv := drag_minMov_first_variation MeasureTheory.volume A_W eps m_TJ dt Ω
      (box_measurableSet L) u_n u_next φ (spatialGradMatrix u_n) heps.ne' hm.ne' hdt.ne' hInt1
      hInt2
    have hibp := periodic_box_ibp_component hL.le u_next φ hu_next hφ hper_next hper_φ
    have hW_inner : ∀ x, fderiv ℝ W (u_next x) (φ x) = inner ℝ (gradW_next x) (φ x) := fun x ↦ by
      have hfd := ((hW.differentiable (by norm_num) (u_next x)).hasGradientAt).hasFDerivAt
      have h1 := ((hW.differentiable (by norm_num) (u_next x)).hasFDerivAt).unique hfd
      have h2 : fderiv ℝ W (u_next x) (φ x) =
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient W (u_next x)))
            (φ x) := by
        rw [h1]
      simp [gradW_next, h2]
    have hW_i : MeasureTheory.IntegrableOn (fun x ↦ inner ℝ (gradW_next x) (φ x)) Ω
        MeasureTheory.volume := by
      have hc : Continuous (fun x ↦ fderiv ℝ W (u_next x) (φ x)) :=
        ((hW.continuous_fderiv (by norm_num)).comp hu_next.continuous).clm_apply hφ.continuous
      have hcg : (fun x ↦ inner ℝ (gradW_next x) (φ x)) = fun x ↦ fderiv ℝ W (u_next x) (φ x) :=
        funext fun x ↦ (hW_inner x).symm
      rw [hcg]
      exact hc.continuousOn.integrableOn_compact (box_isCompact L)
    have hlap_next_c : Continuous (spatialLaplacian u_next) :=
      continuous_sum_univ _ fun b ↦
        continuous_snd_dir_deriv u_next hu_next (EuclideanSpace.single b 1)
    have hlap_i : MeasureTheory.IntegrableOn (fun x ↦ inner ℝ (spatialLaplacian u_next x) (φ x))
        Ω MeasureTheory.volume :=
      (hlap_next_c.inner hφ.continuous).continuousOn.integrableOn_compact (box_isCompact L)
    have hInv_i : MeasureTheory.IntegrableOn (fun x ↦
        inner ℝ ((invMobilityMatrix A_W eps m_TJ (spatialGradMatrix u_n x)).toEuclideanLin
          (u_next x - u_n x)) (φ x)) Ω MeasureTheory.volume :=
      (hInv_c.inner hφ.continuous).continuousOn.integrableOn_compact (box_isCompact L)
    have hcomb_weak :
        ∫ x in Ω,
            inner ℝ ((1 / dt) •
                (invMobilityMatrix A_W eps m_TJ (spatialGradMatrix u_n x)).toEuclideanLin
                  (u_next x - u_n x) -
              (spatialLaplacian u_next x - (1 / eps ^ 2) • gradW_next x)) (φ x)
            ∂MeasureTheory.volume =
          (1 / dt) * ∫ x in Ω,
              inner ℝ ((invMobilityMatrix A_W eps m_TJ (spatialGradMatrix u_n x)).toEuclideanLin
                (u_next x - u_n x)) (φ x) ∂MeasureTheory.volume -
            (∫ x in Ω, inner ℝ (spatialLaplacian u_next x) (φ x) ∂MeasureTheory.volume -
              (1 / eps ^ 2) * ∫ x in Ω, inner ℝ (gradW_next x) (φ x) ∂MeasureTheory.volume) := by
      have hpt : (fun x ↦
          inner ℝ ((1 / dt) •
              (invMobilityMatrix A_W eps m_TJ (spatialGradMatrix u_n x)).toEuclideanLin
                (u_next x - u_n x) -
            (spatialLaplacian u_next x - (1 / eps ^ 2) • gradW_next x)) (φ x)) =
          fun x ↦ (1 / dt) * inner ℝ
              ((invMobilityMatrix A_W eps m_TJ (spatialGradMatrix u_n x)).toEuclideanLin
                (u_next x - u_n x)) (φ x) -
            (inner ℝ (spatialLaplacian u_next x) (φ x) -
              (1 / eps ^ 2) * inner ℝ (gradW_next x) (φ x)) := by
        ext x
        rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
      have hsub2 :
          ∫ x in Ω, (inner ℝ (spatialLaplacian u_next x) (φ x) -
              (1 / eps ^ 2) * inner ℝ (gradW_next x) (φ x)) ∂MeasureTheory.volume =
            (∫ x in Ω, inner ℝ (spatialLaplacian u_next x) (φ x) ∂MeasureTheory.volume) -
              (1 / eps ^ 2) * ∫ x in Ω, inner ℝ (gradW_next x) (φ x) ∂MeasureTheory.volume := by
        rw [MeasureTheory.integral_sub
          (f := fun x ↦ inner ℝ (spatialLaplacian u_next x) (φ x))
          (g := fun x ↦ (1 / eps ^ 2) * inner ℝ (gradW_next x) (φ x))
          hlap_i (hW_i.const_mul _),
          MeasureTheory.integral_const_mul (1 / eps ^ 2)]
      have hsub1 :
          ∫ x in Ω, ((1 / dt) * inner ℝ
                ((invMobilityMatrix A_W eps m_TJ (spatialGradMatrix u_n x)).toEuclideanLin
                  (u_next x - u_n x)) (φ x) -
              (inner ℝ (spatialLaplacian u_next x) (φ x) -
                (1 / eps ^ 2) * inner ℝ (gradW_next x) (φ x))) ∂MeasureTheory.volume =
            (1 / dt) * (∫ x in Ω, inner ℝ
                ((invMobilityMatrix A_W eps m_TJ (spatialGradMatrix u_n x)).toEuclideanLin
                  (u_next x - u_n x)) (φ x) ∂MeasureTheory.volume) -
              ∫ x in Ω, (inner ℝ (spatialLaplacian u_next x) (φ x) -
                (1 / eps ^ 2) * inner ℝ (gradW_next x) (φ x)) ∂MeasureTheory.volume := by
        have hsub_i : MeasureTheory.Integrable
            (fun x ↦ inner ℝ (spatialLaplacian u_next x) (φ x) -
              (1 / eps ^ 2) * inner ℝ (gradW_next x) (φ x))
            (MeasureTheory.volume.restrict Ω) :=
          hlap_i.sub (hW_i.const_mul _)
        rw [MeasureTheory.integral_sub (hInv_i.const_mul _) hsub_i,
          MeasureTheory.integral_const_mul (1 / dt)]
      rw [hpt, hsub1, hsub2]
    rw [add_assoc, hcomb_fv, hibp] at hZero
    simp_rw [hW_inner] at hZero
    have hmul : eps * ((1 / dt) * ∫ x in Ω,
          inner ℝ ((invMobilityMatrix A_W eps m_TJ (spatialGradMatrix u_n x)).toEuclideanLin
            (u_next x - u_n x)) (φ x) ∂MeasureTheory.volume -
        (∫ x in Ω, inner ℝ (spatialLaplacian u_next x) (φ x) ∂MeasureTheory.volume -
          (1 / eps ^ 2) * ∫ x in Ω, inner ℝ (gradW_next x) (φ x) ∂MeasureTheory.volume)) = 0 := by
      calc
        eps * ((1 / dt) * ∫ x in Ω,
              inner ℝ ((invMobilityMatrix A_W eps m_TJ (spatialGradMatrix u_n x)).toEuclideanLin
                (u_next x - u_n x)) (φ x) ∂MeasureTheory.volume -
            (∫ x in Ω, inner ℝ (spatialLaplacian u_next x) (φ x) ∂MeasureTheory.volume -
              (1 / eps ^ 2) * ∫ x in Ω, inner ℝ (gradW_next x) (φ x) ∂MeasureTheory.volume))
          = eps * (-∫ x in Ω, inner ℝ (spatialLaplacian u_next x) (φ x) ∂MeasureTheory.volume) +
              ((1 / eps) * ∫ x in Ω, inner ℝ (gradW_next x) (φ x) ∂MeasureTheory.volume +
              (eps / dt) * ∫ x in Ω,
                inner ℝ ((invMobilityMatrix A_W eps m_TJ (spatialGradMatrix u_n x)).toEuclideanLin
                  (u_next x - u_n x)) (φ x) ∂MeasureTheory.volume) := by
            field_simp [heps.ne', hdt.ne']
            ring
        _ = 0 := hZero
    rw [hcomb_weak]
    exact (mul_eq_zero.mp hmul).resolve_left heps.ne'
  refine ⟨hweak, ?_⟩
  let R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d) := fun x ↦
    (1 / dt) • (invMobilityMatrix A_W eps m_TJ (spatialGradMatrix u_n x)).toEuclideanLin
        (u_next x - u_n x) -
      (spatialLaplacian u_next x - (1 / eps ^ 2) • gradW_next x)
  have hR_cont : Continuous R := by
    have hlap_c : Continuous (spatialLaplacian u_next) :=
      continuous_sum_univ _ fun b ↦
        continuous_snd_dir_deriv u_next hu_next (EuclideanSpace.single b 1)
    have hgradW_c : Continuous gradW_next :=
      continuous_gradient_comp W hW u_next hu_next.continuous
    have hterm1 : Continuous (fun x ↦ (1 / dt) •
        (invMobilityMatrix A_W eps m_TJ (spatialGradMatrix u_n x)).toEuclideanLin
          (u_next x - u_n x)) := (continuous_const (y := 1 / dt)).smul hInv_c
    have hterm2 : Continuous (fun x ↦ (1 / eps ^ 2) • gradW_next x) :=
      (continuous_const (y := 1 / eps ^ 2)).smul hgradW_c
    exact hterm1.sub (hlap_c.sub hterm2)
  have hR_per : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ b : Fin 2,
      R (x + (2 * L) • EuclideanSpace.single b 1) = R x := by
    intro x b
    have h1 := periodic_first_order_shift u_n (hun.of_le (by norm_num)) hper_un x b
    have h2 := periodic_second_order_shift u_next hu_next hper_next x b
    have hgrad_un_per : spatialGradMatrix u_n (x + (2 * L) • EuclideanSpace.single b 1) =
        spatialGradMatrix u_n x := by
      ext a k
      simp [spatialGradMatrix_apply, h1]
    simp only [R, gradW_next, hper_un x b, hper_next x b, hgrad_un_per, h2.2]
  have hR_all := periodic_weak_eq_zero hL R hR_cont hR_per hweak
  intro x
  have hRx : (1 / dt) • (invMobilityMatrix A_W eps m_TJ (spatialGradMatrix u_n x)).toEuclideanLin
      (u_next x - u_n x) =
      spatialLaplacian u_next x - (1 / eps ^ 2) • gradW_next x :=
    sub_eq_zero.mp (hR_all x)
  have hmul := congrArg
    ((mobilityMatrix A_W eps m_TJ (spatialGradMatrix u_n x)).toEuclideanLin) hRx
  rw [map_smul, ← toEuclideanLin_mul_apply,
    mobilityMatrix_mul_invMobilityMatrix hA heps hm (spatialGradMatrix u_n x),
    toEuclideanLin_one_apply] at hmul
  exact hmul

end Papers.arxiv_2608_00293
