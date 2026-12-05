module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Kishore Nori, "Adaptive
   anisotropic composite quadratures for residual minimisation in neural PDE approximations",
   arXiv:2605.00308, https://arxiv.org/abs/2605.00308. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00308.AdaptiveQuadrature
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Sobolev Regularity Counterexamples for Box Quadrature Bounds

Formalization clarifying the regularity gap in `quad-error.tex`
(lines 25–33), which states `\label{lem:anisotropic-box-quad-error}` for $f \in H^{p+1}(K)$ while
evaluating $Q_K(f)$ pointwise at Gauss–Legendre nodes and bounding the error in terms of
$\|D^\alpha f\|_{L^\infty(K)}$:

* `h1_not_bdd_coordDeriv_unitSquare`: on the 2D open unit square $(0, 1)^2$ ($d = 2$, $p = 0$),
  $f(x) = x_0^{3/4}$ belongs to $W^{1,2}((0, 1)^2)$ and is $C^1$ on $(0, 1)^2$, yet
  $D^{(1, 0)} f(x) = \frac{3}{4} x_0^{-1/4}$ is unbounded in $L^\infty((0, 1)^2)$ and on the open
  square, so $\|D^\alpha f\|_{L^\infty(K)}$ cannot be finite under $H^{p+1}(K)$ alone.
* `h1_unbounded_unitCube`: on the 3D open unit cube $(0, 1)^3$ ($d = 3$, $p = 0$),
  $g(x) = (x_0^2 + x_1^2 + x_2^2)^{-1/8}$ belongs to $W^{1,2}((0, 1)^3)$ (via the AM–GM bound
  $(x_0^2 + x_1^2 + x_2^2)^{-5/4} \le (x_0 x_1 x_2)^{-5/6}$), yet is essentially unbounded in
  $L^\infty((0, 1)^3)$ and admits no continuous representative on $[0, 1]^3$, while single-node
  modification preserves the $W^{1,2}$ class and alters $Q_K$ arbitrarily.

## Source correspondence

* `quad-error.tex`, lines 25–33: `h1_not_bdd_coordDeriv_unitSquare`,
  `h1_unbounded_unitCube`, `quad_not_invariant_on_h1_ae_class_unitCube`.

## Formalization Notes

* `quad-error.tex:26, 29, 32` (`arXiv:2605.00308`): states
  `\label{lem:anisotropic-box-quad-error}` under $f \in H^{p+1}(K)$ while forming pointwise
  quadrature $Q_K(f)$ and the $L^\infty(K)$ derivative norm $\|D^\alpha f\|_{L^\infty(K)}$;
  `h1_not_bdd_coordDeriv_unitSquare` and `h1_unbounded_unitCube` show why $H^{p+1}(K)$ alone is
  insufficient in $d \ge 2$ and justify the $C^0(\overline{K}) \cap C^{p+1}(K^\circ)$ bounded
  derivative hypotheses in `anisotropic_box_quad_error_gaussLegendre_paper`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_00308

open MeasureTheory Set TauCeti TopologicalSpace
open scoped Gradient InnerProductSpace

private lemma openBox_prod_integrableOn {d : ℕ} {g : Fin d → ℝ → ℝ}
    (hg : ∀ i : Fin d, IntegrableOn (g i) (Ioo (0 : ℝ) 1) volume) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, g i (x i))
      (FiniteElement.openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d))) volume := by
  let Q₀ := (FiniteElement.openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d)))
  have hpi : Integrable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, (Ioo (0 : ℝ) 1).indicator (g i) (x i))
      volume :=
    Integrable.fin_nat_prod fun i ↦ (integrable_indicator_iff measurableSet_Ioo).mpr (hg i)
  have hind : (univ.pi (fun _ : Fin d ↦ Ioo (0 : ℝ) 1)).indicator
      (fun x : Fin d → ℝ ↦ ∏ i : Fin d, g i (x i)) =
      fun x : Fin d → ℝ ↦ ∏ i : Fin d, (Ioo (0 : ℝ) 1).indicator (g i) (x i) := by
    ext x; by_cases hx : x ∈ univ.pi (fun _ : Fin d ↦ Ioo (0 : ℝ) 1)
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦ (indicator_of_mem (hx i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hx]
      simp only [mem_pi, mem_univ, forall_true_left, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (indicator_of_notMem hi₀ _)).symm
  have hpi_on : IntegrableOn (fun x : Fin d → ℝ ↦ ∏ i : Fin d, g i (x i))
      (univ.pi fun _ : Fin d ↦ Ioo (0 : ℝ) 1) volume :=
    (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)).mp
      (hind ▸ hpi)
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' Q₀ =
      univ.pi fun _ : Fin d ↦ Ioo (0 : ℝ) 1 := by
    ext x; simp [Q₀, FiniteElement.mem_openBox_iff, mem_pi, mem_Ioo]
  rw [← hpre] at hpi_on
  exact ((PiLp.volume_preserving_toLp (Fin d)).integrableOn_comp_preimage
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding).mp hpi_on

private lemma rpow_Ioo_integrableOn {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ r) (Ioo (0 : ℝ) 1) volume := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
  exact (intervalIntegral.intervalIntegrable_rpow' hr).1

private lemma hasFDerivAt_pow_three_quarters {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ (3 / 4 : ℝ))
      (((3 / 4 : ℝ) * (x 0) ^ (-(1 / 4 : ℝ))) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)) x := by
  have hr := (Real.hasDerivAt_rpow_const (p := (3 / 4 : ℝ)) (Or.inl hx0.ne')).comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  rw [show (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) by norm_num] at hr
  exact hr

/-- **Counterexample (`d = 2`, `p = 0`) showing `f ∈ H¹((0, 1)²)` need not have `D^α f ∈ L^∞`**:
on the 2D unit square `(0, 1)²`, `f(x) = x₀^{3/4}` is `C^1` on `(0, 1)²` and lies in
`W^{1,2}((0, 1)²)`, yet both `|Quadrature.coordDeriv f ![1, 0]|` and the weak derivative
component `|W1p.gradient U · 0|` are unbounded above on `(0, 1)²` (`quad-error.tex:26, 32`). -/
theorem h1_not_bdd_coordDeriv_unitSquare :
    let Ω := FiniteElement.openBox (0 : Fin 2 → ℝ) 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ (3 / 4 : ℝ)
    ContDiffOn ℝ 1 f (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∃ U : W1p volume Ω 2,
        W1p.value U =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] f ∧
        W1p.gradient U =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] ∇ f ∧
        ¬ ∃ M : ℝ, ∀ᵐ y ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          |W1p.gradient U y 0| ≤ M) ∧
      ¬ BddAbove ((fun y ↦ |Quadrature.coordDeriv f ![1, 0] y|) ''
        (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro Ω f
  let S := (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  let μ := volume.restrict S
  have hfin : volume S < ⊤ := FiniteElement.volume_openBox_ne_top 0 1 |>.lt_top
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hx0_pos : ∀ x ∈ S, 0 < x 0 := fun x hx ↦ by
    rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hx; exact (hx 0).1
  have hf_cd : ContDiffOn ℝ 1 f S := fun x hx ↦
    ContDiffWithinAt.comp (f := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x
      ((Real.contDiffAt_rpow_const (x := x 0) (p := (3 / 4 : ℝ)) (n := 1)
        (Or.inl (hx0_pos x hx).ne')).contDiffWithinAt)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
        (n := (1 : ℕ))).contDiffAt.contDiffWithinAt
      (Set.mapsTo_univ _ _)
  have hf_grad : ∀ x ∈ S, ∇ f x =
      ((3 / 4 : ℝ) * (x 0) ^ (-(1 / 4 : ℝ))) • EuclideanSpace.basisFun (Fin 2) ℝ 0 := fun x hx ↦ by
    have hfd := (hasFDerivAt_pow_three_quarters (hx0_pos x hx)).fderiv
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    rw [toDual_gradient, hfd]
    ext v
    simp only [smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      EuclideanSpace.basisFun_inner, mul_assoc]
    rfl
  have hf_memLp : MemLp f 2 μ := by
    refine MemLp.of_bound (hf_cd.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet) 1 ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hx
    have h0 := hx 0
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0.1.le _)]
    exact (Real.rpow_le_rpow h0.1.le h0.2.le (by norm_num)).trans_eq (Real.one_rpow _)
  have hgrad_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖∇ f x‖ ^ 2) S volume := by
    let g : Fin 2 → ℝ → ℝ := fun i t ↦ if i = 0 then (9 / 16 : ℝ) * t ^ (-(1 / 2 : ℝ)) else 1
    have hg_prod : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∏ i : Fin 2, g i (x i)) S
        volume := openBox_prod_integrableOn fun i ↦ by
      fin_cases i
      · simp only [g]
        exact (rpow_Ioo_integrableOn (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul (9 / 16 : ℝ)
      · simp only [g]
        exact integrableOn_const (by simp)
    refine hg_prod.congr_fun (fun x hx ↦ ?_) Ω.isOpen.measurableSet
    dsimp only
    rw [Fin.prod_univ_two, hf_grad x hx, norm_smul, Real.norm_eq_abs,
      (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0, mul_one, sq_abs, mul_pow,
      ← Real.rpow_natCast ((x 0) ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul (hx0_pos x hx).le]
    simp only [g, ↓reduceIte, one_ne_zero, mul_one]; norm_num
  have hgrad_cont : ContinuousOn (∇ f) S :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp_continuousOn
      (hf_cd.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
  have hgrad_memLp : MemLp (∇ f) 2 μ :=
    (memLp_two_iff_integrable_sq_norm
      (hgrad_cont.aestronglyMeasurable Ω.isOpen.measurableSet)).mpr hgrad_int
  obtain ⟨U, hU_val, hU_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn hf_cd hf_memLp hgrad_memLp
  have hb0_eq : (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 = (1 : ℝ) := by
    rw [← EuclideanSpace.basisFun_inner, real_inner_self_eq_norm_sq,
      (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0, one_pow]
  have hcoord : ∀ y ∈ S, Quadrature.coordDeriv f ![1, 0] y =
      (3 / 4 : ℝ) * (y 0) ^ (-(1 / 4 : ℝ)) := fun y hy ↦ by
    rw [Quadrature.coordDeriv_apply]
    have hsum : ∑ i : Fin 2, ![1, 0] i = 1 := by simp
    have h0 : ∀ j : Fin (∑ i : Fin 2, ![1, 0] i),
        Quadrature.coordBasisTuple ![1, 0] j = 0 := fun j ↦ by
      rw [Quadrature.coordBasisTuple_apply]
      rcases finSigmaFinEquiv.symm j with ⟨i, hi⟩
      fin_cases i
      · rfl
      · exact Fin.elim0 hi
    have h1 : ∀ (n : ℕ) (hn : n = 1) (v : Fin n → EuclideanSpace ℝ (Fin 2)),
        iteratedFDeriv ℝ n f y v = fderiv ℝ f y (v ⟨0, by omega⟩) := by
      rintro _ rfl v; rw [iteratedFDeriv_one_apply]; rfl
    rw [h1 (∑ i : Fin 2, ![1, 0] i) hsum _, h0,
      (hasFDerivAt_pow_three_quarters (hx0_pos y hy)).fderiv]
    simp only [smul_apply, smul_eq_mul]
    change (3 / 4 : ℝ) * (y 0) ^ (-(1 / 4 : ℝ)) * (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 =
      (3 / 4 : ℝ) * (y 0) ^ (-(1 / 4 : ℝ))
    rw [hb0_eq, mul_one]
  have hdelta : ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ y ∈ (FiniteElement.openBox (0 : Fin 2 → ℝ) ![δ, 1] : Set (EuclideanSpace ℝ (Fin 2))),
        y ∈ S ∧ M < (3 / 4 : ℝ) * (y 0) ^ (-(1 / 4 : ℝ)) := by
    intro M
    let c : ℝ := max ((4 / 3 : ℝ) * (max M 0 + 1)) 2
    have hc2 : 2 ≤ c := le_max_right _ _
    have hc_pos : 0 < c := by linarith
    let δ : ℝ := (c ^ (4 : ℕ))⁻¹
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith : 1 < c) (by norm_num))
    refine ⟨δ, hδ_pos, hδ_lt, fun y hy ↦ ?_⟩
    rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hy
    have hy0 := hy 0; have hy1 := hy 1
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      at hy0 hy1
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff]
      intro i; fin_cases i
      · exact ⟨hy0.1, hy0.2.trans hδ_lt⟩
      · exact hy1
    · have hrpow : c < (y 0) ^ (-(1 / 4 : ℝ)) := by
        have hlt := Real.rpow_lt_rpow_of_neg hy0.1 hy0.2 (by norm_num : (-(1 / 4 : ℝ)) < 0)
        have hδeq : δ ^ (-(1 / 4 : ℝ)) = c := by
          dsimp only [δ]
          rw [← Real.rpow_natCast c 4, ← Real.rpow_neg hc_pos.le,
            ← Real.rpow_mul hc_pos.le]; norm_num
        rwa [hδeq] at hlt
      have hcM : M < (3 / 4 : ℝ) * c := by
        have := le_max_left ((4 / 3 : ℝ) * (max M 0 + 1)) 2
        linarith [le_max_left M 0]
      linarith
  refine ⟨hf_cd, ⟨U, hU_val, hU_grad, ?_⟩, ?_⟩
  · rintro ⟨M, hM⟩
    obtain ⟨δ, hδ_pos, hδ_lt, hy_prop⟩ := hdelta M
    let B := (FiniteElement.openBox (0 : Fin 2 → ℝ) ![δ, 1] : Set (EuclideanSpace ℝ (Fin 2)))
    have hB_meas : 0 < volume B := by
      have hle : ∀ i : Fin 2, (0 : Fin 2 → ℝ) i ≤ ![δ, 1] i := fun i ↦ by
        fin_cases i <;> [exact hδ_pos.le; exact zero_le_one]
      rw [show B = _ from rfl, FiniteElement.volume_openBox_of_le hle, Fin.prod_univ_two]
      simp only [Pi.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_one, ENNReal.ofReal_pos]
      exact hδ_pos
    have hsub : B ⊆ S := fun y hy ↦ (hy_prop y hy).1
    have hB_pos : (ae (volume.restrict B)).NeBot := ae_restrict_neBot.mpr hB_meas.ne'
    have hbad : ∀ᵐ y ∂volume.restrict B, |W1p.gradient U y 0| ≤ M ∧ M < |W1p.gradient U y 0| := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hM,
        ae_restrict_of_ae_restrict_of_subset hsub hU_grad,
        ae_restrict_mem (FiniteElement.openBox (0 : Fin 2 → ℝ) ![δ, 1]).isOpen.measurableSet]
        with y hyM hyg hyB
      refine ⟨hyM, ?_⟩
      obtain ⟨hyS, hyval⟩ := hy_prop y hyB
      rw [hyg, hf_grad y hyS, PiLp.smul_apply, smul_eq_mul, hb0_eq, mul_one]
      exact hyval.trans_le (le_abs_self _)
    obtain ⟨y, hy1, hy2⟩ := hbad.exists
    linarith
  · rintro ⟨M, hM⟩
    obtain ⟨δ, hδ_pos, _, hy_prop⟩ := hdelta M
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![δ / 2, 1 / 2]
    have hyB : y ∈ (FiniteElement.openBox (0 : Fin 2 → ℝ) ![δ, 1] :
        Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff]
      intro i; fin_cases i <;> simp [y] <;> linarith
    obtain ⟨hyS, hyval⟩ := hy_prop y hyB
    have hle := hM ⟨y, hyS, rfl⟩
    dsimp only at hle
    rw [hcoord y hyS] at hle
    linarith [le_abs_self ((3 / 4 : ℝ) * (y 0) ^ (-(1 / 4 : ℝ)))]

private lemma am_gm_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  have hid : 2 * (a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c)) =
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by ring
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma prod_rpow_le_inner_self {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ i : Fin 3, 0 ≤ x i) :
    (x 0 * x 1 * x 2) ^ (2 / 3 : ℝ) ≤ ⟪x, x⟫_ℝ := by
  have hinner : ⟪x, x⟫_ℝ = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp_rw [RCLike.inner_apply, conj_trivial]; ring
  let a := (x 0) ^ (2 / 3 : ℝ)
  let b := (x 1) ^ (2 / 3 : ℝ)
  let c := (x 2) ^ (2 / 3 : ℝ)
  have ha : a ^ 3 = x 0 ^ 2 := by
    dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hx 0)]; norm_num
  have hb : b ^ 3 = x 1 ^ 2 := by
    dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hx 1)]; norm_num
  have hc : c ^ 3 = x 2 ^ 2 := by
    dsimp only [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hx 2)]; norm_num
  have habc : a * b * c = (x 0 * x 1 * x 2) ^ (2 / 3 : ℝ) := by
    dsimp only [a, b, c]
    rw [← Real.mul_rpow (hx 0) (hx 1), ← Real.mul_rpow (mul_nonneg (hx 0) (hx 1)) (hx 2)]
  have ham := am_gm_three (Real.rpow_nonneg (hx 0) (2 / 3 : ℝ))
    (Real.rpow_nonneg (hx 1) (2 / 3 : ℝ)) (Real.rpow_nonneg (hx 2) (2 / 3 : ℝ))
  rw [ha, hb, hc, habc, ← hinner] at ham
  linarith [Real.rpow_nonneg (mul_nonneg (mul_nonneg (hx 0) (hx 1)) (hx 2)) (2 / 3 : ℝ)]

private lemma rpow_inner_self_le_prod {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ i : Fin 3, 0 < x i)
    {q : ℝ} (hq : q ≤ 0) :
    ⟪x, x⟫_ℝ ^ q ≤ ∏ i : Fin 3, (x i) ^ ((2 / 3 : ℝ) * q) := by
  have hp_pos : 0 < (x 0 * x 1 * x 2) ^ (2 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)) _
  have hle := prod_rpow_le_inner_self fun i ↦ (hx i).le
  have hr := Real.rpow_le_rpow_of_nonpos hp_pos hle hq
  rw [← Real.rpow_mul (mul_nonneg (mul_nonneg (hx 0).le (hx 1).le) (hx 2).le)] at hr
  have hprod : (x 0 * x 1 * x 2) ^ ((2 / 3 : ℝ) * q) =
      ∏ i : Fin 3, (x i) ^ ((2 / 3 : ℝ) * q) := by
    rw [Fin.prod_univ_three, Real.mul_rpow (mul_nonneg (hx 0).le (hx 1).le) (hx 2).le,
      Real.mul_rpow (hx 0).le (hx 1).le]
  exact hprod ▸ hr

private lemma hasFDerivAt_unitCube_singular {x : EuclideanSpace ℝ (Fin 3)} (hx : 0 < ⟪x, x⟫_ℝ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪y, y⟫_ℝ ^ (-(1 / 8 : ℝ)))
      ((-(1 / 4 : ℝ) * ⟪x, x⟫_ℝ ^ (-(9 / 8 : ℝ))) • innerSL ℝ x) x := by
  have hid : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪y, y⟫_ℝ)
      ((2 : ℝ) • innerSL ℝ x) x := by
    refine ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
    ext v; simp [ContinuousLinearMap.comp_apply, two_smul, real_inner_comm]
  have hr := (Real.hasDerivAt_rpow_const (p := -(1 / 8 : ℝ))
    (Or.inl hx.ne')).comp_hasFDerivAt
    (f := fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪y, y⟫_ℝ) x hid
  rw [show (-(1 / 8 : ℝ)) - 1 = -(9 / 8 : ℝ) by norm_num] at hr
  refine hr.congr_fderiv ?_
  ext v; simp [smul_eq_mul]; ring

private lemma unitCube_singular_mem_w1p :
    let Ω := FiniteElement.openBox (0 : Fin 3 → ℝ) 1
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ (-(1 / 8 : ℝ))
    ∃ U : W1p volume Ω 2,
      W1p.value U =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))] g ∧
      W1p.gradient U =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))] ∇ g := by
  intro Ω g
  let S := (Ω : Set (EuclideanSpace ℝ (Fin 3)))
  let μ := volume.restrict S
  have hfin : volume S < ⊤ := (FiniteElement.volume_openBox_ne_top 0 1).lt_top
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hx_pos : ∀ x ∈ S, ∀ i : Fin 3, 0 < x i := fun x hx i ↦ by
    rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hx; exact (hx i).1
  have hinner_eq : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ⟪x, x⟫_ℝ :=
    fun x ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp_rw [RCLike.inner_apply, conj_trivial]; ring
  have hg_eq : g = fun x ↦ ⟪x, x⟫_ℝ ^ (-(1 / 8 : ℝ)) := funext fun x ↦ by
    dsimp only [g]; rw [hinner_eq x]
  have hinner_pos : ∀ x ∈ S, 0 < ⟪x, x⟫_ℝ := fun x hx ↦ by
    rw [← hinner_eq x]; positivity [hx_pos x hx 0]
  have hg_cd : ContDiffOn ℝ 1 g S := by
    rw [hg_eq]
    intro x hx
    exact ContDiffWithinAt.comp (f := fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪y, y⟫_ℝ) x
      ((Real.contDiffAt_rpow_const (p := -(1 / 8 : ℝ)) (n := (1 : ℕ))
        (Or.inl (hinner_pos x hx).ne')).contDiffWithinAt)
      (((contDiff_id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (n := (1 : ℕ))).inner ℝ
        (contDiff_id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
          (n := (1 : ℕ)))).contDiffAt.contDiffWithinAt)
      (Set.mapsTo_univ _ _)
  have hg_grad : ∀ x ∈ S, ∇ g x = (-(1 / 4 : ℝ) * ⟪x, x⟫_ℝ ^ (-(9 / 8 : ℝ))) • x := fun x hx ↦ by
    have hfd : fderiv ℝ g x = (-(1 / 4 : ℝ) * ⟪x, x⟫_ℝ ^ (-(9 / 8 : ℝ))) • innerSL ℝ x := by
      rw [hg_eq]; exact (hasFDerivAt_unitCube_singular (hinner_pos x hx)).fderiv
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective
    rw [toDual_gradient, hfd]
    ext v; simp [smul_eq_mul]
  have hg_sq_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖g x‖ ^ 2) S volume := by
    have hdom : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ∏ i : Fin 3, (x i) ^ (-(1 / 6 : ℝ))) S volume :=
      openBox_prod_integrableOn fun _ ↦ rpow_Ioo_integrableOn (by norm_num)
    refine hdom.mono' (hg_cd.continuousOn.norm.pow 2 |>.aestronglyMeasurable
      Ω.isOpen.measurableSet) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hpos := hinner_pos x hx
    have hnn := Real.rpow_nonneg hpos.le (-(1 / 8 : ℝ))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hg_eq, Real.norm_eq_abs, abs_of_nonneg hnn,
      ← Real.rpow_natCast (⟪x, x⟫_ℝ ^ (-(1 / 8 : ℝ))) 2, ← Real.rpow_mul hpos.le,
      show (-(1 / 8 : ℝ)) * (2 : ℕ) = -(1 / 4 : ℝ) by norm_num]
    refine (rpow_inner_self_le_prod (hx_pos x hx) (by norm_num : -(1 / 4 : ℝ) ≤ 0)).trans_eq ?_
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1; norm_num
  have hgrad_cont : ContinuousOn (∇ g) S :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp_continuousOn
      (hg_cd.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
  have hgrad_sq_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖∇ g x‖ ^ 2) S volume := by
    have hdom : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (1 / 16 : ℝ) * ∏ i : Fin 3, (x i) ^ (-(5 / 6 : ℝ))) S volume :=
      (openBox_prod_integrableOn fun _ ↦ rpow_Ioo_integrableOn (by norm_num)).const_mul _
    refine hdom.mono' (hgrad_cont.norm.pow 2 |>.aestronglyMeasurable
      Ω.isOpen.measurableSet) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hpos := hinner_pos x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hg_grad x hx, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, mul_pow, mul_assoc, ← Real.rpow_natCast (⟪x, x⟫_ℝ ^ (-(9 / 8 : ℝ))) 2,
      ← Real.rpow_mul hpos.le, ← real_inner_self_eq_norm_sq,
      show ⟪x, x⟫_ℝ ^ (-(9 / 8 : ℝ) * (2 : ℕ)) * ⟪x, x⟫_ℝ =
        ⟪x, x⟫_ℝ ^ (-(9 / 4 : ℝ)) * ⟪x, x⟫_ℝ ^ (1 : ℝ) by rw [Real.rpow_one]; norm_num,
      ← Real.rpow_add hpos, show (-(9 / 4 : ℝ)) + 1 = -(5 / 4 : ℝ) by norm_num,
      show (-(1 / 4 : ℝ)) ^ 2 = (1 / 16 : ℝ) by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (rpow_inner_self_le_prod (hx_pos x hx) (by norm_num : -(5 / 4 : ℝ) ≤ 0)).trans_eq ?_
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1; norm_num
  have hg_memLp : MemLp g 2 μ :=
    (memLp_two_iff_integrable_sq_norm
      (hg_cd.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet)).mpr hg_sq_int
  have hgrad_memLp : MemLp (∇ g) 2 μ :=
    (memLp_two_iff_integrable_sq_norm
      (hgrad_cont.aestronglyMeasurable Ω.isOpen.measurableSet)).mpr hgrad_sq_int
  exact W1p.exists_value_gradient_ae_eq_of_contDiffOn hg_cd hg_memLp hgrad_memLp

/-- **Counterexample (`d = 3`, `p = 0`) showing `g ∈ H¹((0, 1)³)` need not lie in `L^∞` or
admit a continuous representative on `[0, 1]³`**: `g(x) = (x₀² + x₁² + x₂²)^(-1/8)` lies in
`W^{1,2}((0, 1)³)` yet exceeds every bound `M` on a positive-measure corner `(0, δ)³ ⊆ (0, 1)³`. -/
theorem h1_unbounded_unitCube :
    let Ω := FiniteElement.openBox (0 : Fin 3 → ℝ) 1
    let g : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ (-(1 / 8 : ℝ))
    ∃ U : W1p volume Ω 2,
      W1p.value U =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))] g ∧
      (∀ M : ℝ, ¬ ∀ᵐ y ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        |W1p.value U y| ≤ M) ∧
      (¬ ∃ f_c : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContinuousOn f_c (TauCeti.PDE.closedBox (0 : Fin 3 → ℝ) 1) ∧
        (W1p.value U : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict
          (Ω : Set (EuclideanSpace ℝ (Fin 3)))] f_c) := by
  intro Ω g
  let S := (Ω : Set (EuclideanSpace ℝ (Fin 3)))
  obtain ⟨U, hU_val, _⟩ := unitCube_singular_mem_w1p
  have hunb : ∀ M : ℝ, ¬ ∀ᵐ y ∂volume.restrict S, |W1p.value U y| ≤ M := by
    intro M hM
    let c : ℝ := max M 1 + 1
    have hc1 : 1 < c := by linarith [le_max_right M 1]
    have hc_pos : 0 < c := by linarith
    let δ : ℝ := min (1 / 2 : ℝ) (c ^ (-(4 : ℝ)) / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_lt : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have h3δ : 3 * δ ^ 2 < c ^ (-(8 : ℝ)) := by
      have h1 : δ ≤ c ^ (-(4 : ℝ)) / 2 := min_le_right _ _
      have h2 : δ ^ 2 ≤ (c ^ (-(4 : ℝ)) / 2) ^ 2 :=
        sq_le_sq' (by linarith [hδ_pos]) h1
      have hsq : (c ^ (-(4 : ℝ))) ^ 2 = c ^ (-(8 : ℝ)) := by
        rw [← Real.rpow_natCast (c ^ (-(4 : ℝ))) 2, ← Real.rpow_mul hc_pos.le]; norm_num
      linarith [Real.rpow_pos_of_pos hc_pos (-(8 : ℝ))]
    let B := (FiniteElement.openBox (0 : Fin 3 → ℝ) (fun _ ↦ δ) : Set (EuclideanSpace ℝ (Fin 3)))
    have hB_meas : 0 < volume B := FiniteElement.volume_openBox_pos fun _ ↦ hδ_pos
    have hsub : B ⊆ S := fun y hy ↦ by
      rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hy ⊢
      intro i; exact ⟨(hy i).1, (hy i).2.trans hδ_lt⟩
    have hB_pos : (ae (volume.restrict B)).NeBot := ae_restrict_neBot.mpr hB_meas.ne'
    have hbad : ∀ᵐ y ∂volume.restrict B, |W1p.value U y| ≤ M ∧ M < |W1p.value U y| := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hM,
        ae_restrict_of_ae_restrict_of_subset hsub hU_val,
        ae_restrict_mem (FiniteElement.openBox (0 : Fin 3 → ℝ) (fun _ ↦ δ)).isOpen.measurableSet]
        with y hyM hyU hyB
      refine ⟨hyM, ?_⟩
      rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hyB
      have hy_pos : ∀ i : Fin 3, 0 < y i ∧ y i < δ := fun i ↦ hyB i
      have hs_pos : 0 < y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by positivity [(hy_pos 0).1]
      have hs_lt : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 < c ^ (-(8 : ℝ)) := by
        have h0 : y 0 ^ 2 < δ ^ 2 := sq_lt_sq' (by linarith [(hy_pos 0).1]) (hy_pos 0).2
        have h1 : y 1 ^ 2 < δ ^ 2 := sq_lt_sq' (by linarith [(hy_pos 1).1]) (hy_pos 1).2
        have h2 : y 2 ^ 2 < δ ^ 2 := sq_lt_sq' (by linarith [(hy_pos 2).1]) (hy_pos 2).2
        linarith
      have hgt : c < g y := by
        have hpow := Real.rpow_lt_rpow_of_neg hs_pos hs_lt (by norm_num : -(1 / 8 : ℝ) < 0)
        have hceq : (c ^ (-(8 : ℝ))) ^ (-(1 / 8 : ℝ)) = c := by
          rw [← Real.rpow_mul hc_pos.le]; norm_num
        rwa [hceq] at hpow
      rw [hyU]
      have hcM : M < c := by linarith [le_max_left M 1]
      exact hcM.trans (hgt.trans_le (le_abs_self _))
    obtain ⟨y, hy1, hy2⟩ := hbad.exists
    linarith
  refine ⟨U, hU_val, hunb, ?_⟩
  rintro ⟨f_c, hf_cont, hUf⟩
  have hbdd : BddAbove ((fun x ↦ |f_c x|) '' TauCeti.PDE.closedBox (0 : Fin 3 → ℝ) 1) :=
    (Quadrature.isCompact_closedBox 0 1).bddAbove_image hf_cont.norm
  obtain ⟨M, hM⟩ := hbdd
  refine hunb M ?_
  filter_upwards [hUf, ae_restrict_mem Ω.isOpen.measurableSet] with y hyU hyS
  rw [hyU]
  exact hM ⟨y, Quadrature.openBox_subset_closedBox 0 1 hyS, rfl⟩

/-- **Pointwise quadrature fails to respect `H¹((0, 1)³)` equivalence classes**: for every
Gauss–Legendre order `k` and shift `c`, modifying `g` at a single Gauss–Legendre node yields a
function `g₁` representing the exact same `W^{1,2}((0, 1)³)` Sobolev element `U` while shifting
`Quadrature.boxGaussLegendreEval 3 k 0 1` by `c`. -/
theorem quad_not_invariant_on_h1_ae_class_unitCube (k : ℕ) (c : ℝ) :
    let Ω := FiniteElement.openBox (0 : Fin 3 → ℝ) 1
    let g : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ (-(1 / 8 : ℝ))
    ∃ U : W1p volume Ω 2, ∃ g₁ : EuclideanSpace ℝ (Fin 3) → ℝ,
      W1p.value U =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))] g ∧
      W1p.value U =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))] g₁ ∧
      Quadrature.boxGaussLegendreEval 3 k 0 1 g₁ =
        Quadrature.boxGaussLegendreEval 3 k 0 1 g + c := by
  intro Ω g
  obtain ⟨U, hU_val, _⟩ := unitCube_singular_mem_w1p
  let r := Quadrature.gaussLegendreUnitRule k
  let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ ↦ r.nodes ⟨0, Nat.succ_pos k⟩)
  let δ_y : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ if x = y₀ then 1 else 0
  let W_tot : ℝ := Quadrature.boxGaussLegendreEval 3 k 0 1 δ_y
  have hW_pos : 0 < W_tot := by
    dsimp only [W_tot]
    rw [Quadrature.boxGaussLegendreEval_apply, Quadrature.boxEval_apply]
    have hJ : (∏ i : Fin 3, ((1 : Fin 3 → ℝ) i - (0 : Fin 3 → ℝ) i)) = 1 := by simp
    rw [hJ, one_smul, Quadrature.tensorProdEval_apply]
    let idx₀ : (i : Fin 3) → Fin (k + 1) := fun _ ↦ ⟨0, Nat.succ_pos k⟩
    let g_sum : ((i : Fin 3) → Fin (k + 1)) → ℝ := fun idx ↦
      (∏ i : Fin 3, (Quadrature.gaussLegendreUnitRule k).weights (idx i)) *
        δ_y (FiniteElement.boxAffineMap (0 : Fin 3 → ℝ) 1
          (WithLp.toLp 2 fun i ↦ (Quadrature.gaussLegendreUnitRule k).nodes (idx i)))
    have hsum_eq : (∑ idx : (i : Fin 3) → Fin (k + 1),
        (∏ i : Fin 3, (Quadrature.gaussLegendreUnitRule k).weights (idx i)) •
          δ_y (FiniteElement.boxAffineMap (0 : Fin 3 → ℝ) 1
            (WithLp.toLp 2 fun i ↦ (Quadrature.gaussLegendreUnitRule k).nodes (idx i)))) =
        ∑ idx : (i : Fin 3) → Fin (k + 1), g_sum idx :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hsum_eq]
    have hterm : 0 < g_sum idx₀ := by
      have hbox0 : FiniteElement.boxAffineMap (0 : Fin 3 → ℝ) 1
          (WithLp.toLp 2 fun i ↦ (Quadrature.gaussLegendreUnitRule k).nodes (idx₀ i)) = y₀ := by
        ext i; simp [FiniteElement.boxAffineMap_apply, y₀, idx₀, r]
      dsimp only [g_sum]
      rw [hbox0]
      simp only [δ_y, ↓reduceIte, mul_one]
      exact Finset.prod_pos fun i _ ↦ Quadrature.isPositive_gaussLegendreUnitRule k (idx₀ i)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun idx _ ↦ by
      dsimp only [g_sum]
      refine mul_nonneg (Finset.prod_nonneg fun i _ ↦
        (Quadrature.isPositive_gaussLegendreUnitRule k (idx i)).le) ?_
      dsimp only [δ_y]; split_ifs <;> norm_num) (Finset.mem_univ idx₀))
  let g₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ g x + (c / W_tot) * δ_y x
  have hae : g =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))] g₁ := by
    have hnull : volume ({y₀} : Set (EuclideanSpace ℝ (Fin 3))) = 0 := measure_singleton y₀
    have hcompl : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))), x ∉ ({y₀} : Set _) :=
      ae_restrict_of_ae (ae_iff.mpr (by simp [hnull]))
    filter_upwards [hcompl] with x hx
    have hne : x ≠ y₀ := by simpa using hx
    simp [g₁, δ_y, hne]
  refine ⟨U, g₁, hU_val, hU_val.trans hae, ?_⟩
  have hfun : g₁ = fun x ↦ g x + (c / W_tot) • δ_y x := funext fun _ ↦ by simp [g₁, smul_eq_mul]
  rw [hfun, Quadrature.boxGaussLegendreEval_apply, Quadrature.boxEval_add,
    Quadrature.boxEval_smul, ← Quadrature.boxGaussLegendreEval_apply,
    ← Quadrature.boxGaussLegendreEval_apply, smul_eq_mul, div_mul_cancel₀ _ hW_pos.ne']

end Papers.arxiv_2605_00308
