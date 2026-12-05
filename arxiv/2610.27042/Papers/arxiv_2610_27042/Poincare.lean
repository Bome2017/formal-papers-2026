module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2610_27042.Algebra
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import TauCeti.Analysis.Calculus.ContDiff.Approximation
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Contour.Curve.Concat
import TauCeti.Analysis.Contour.Winding.UnboundedComponent
import TauCeti.Analysis.Green.AbsolutelyContinuous
import TauCeti.Analysis.Green.Winding

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalii Shpakivskyi, "Hypercomplex Method
   for Solving Nonlinear PDEs", arXiv:2610.27042, https://arxiv.org/abs/2610.27042. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_27042/README.md.
-/

/-!
# Planar Poincaré Lemma on Simply Connected Open Domains in $\mathbb{R}^2$

Theorem 5 of Vitalii Shpakivskyi's paper *Hypercomplex Method for Solving Nonlinear PDEs*
(`arXiv:2610.27042`) integrates the compatible linear hodograph system $x_u = P$, $x_v = Q$ on a
simply connected planar open set $\Omega \subseteq \mathbb{R}^2$ to obtain a $C^2$ potential
$x : \Omega \to \mathbb{R}$.

This module proves that planar Poincaré lemma directly from `TauCeti`'s Green's theorem for
absolutely continuous curves (`TauCeti.Green.green_ac_winding`) and `TauCeti`'s topological
characterization of planar simply connected open domains (`IsSimplyConnected.filledHull_subset`):
1. Pull $P, Q : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ back to $\mathbb{C}$ via
   `Complex.equivRealProdCLM`.
2. Since `IsSimplyConnected` in $\mathbb{C}$ implies `filledHull U ⊆ U`, every closed
   piecewise-$C^1$ curve in $U$ is null-homologous (`isNullHomologous_of_filledHull_subset`), so
   Green's theorem gives vanishing circulation when $\partial_u Q = \partial_v P$.
3. Path independence on `IsPathConnected` $U$ produces a potential $F : \mathbb{C} \to \mathbb{R}$
   whose real Fréchet derivative at every $z \in U$ equals `TauCeti.Green.oneForm P' Q' z`
   (differentiated near $z$ using `HasFDerivAt.curveIntegral_segment_source'`).
4. Upgrading `fderiv ℝ x q` via `contDiffOn_succ_iff_fderiv_of_isOpen` yields `ContDiffOn ℝ 2 x Ω`.

## Main declarations

- `Papers.arxiv_2610_27042.exists_contDiffOn_partial_eq_of_isSimplyConnected`: every closed
  $C^1$ planar vector field $(P, Q)$ on a simply connected open domain $\Omega \subseteq
  \mathbb{R}^2$ admits a $C^2$ potential $x$ on $\Omega$ with $\partial_u x = P$ and
  $\partial_v x = Q$.

## Source correspondence

- Supports Theorem 5, existence of $x \in C^2(\Omega)$ from
  compatibility $x_{uv} = x_{vu}$ on a simply connected domain $\Omega \subset \mathbb{R}^2$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_27042

open Filter MeasureTheory Set
open scoped Topology

private lemma partialX_comp_equivRealProd_eq {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (f ∘ Complex.equivRealProdCLM) (Complex.equivRealProdCLM.symm p) (1 : ℂ) =
      partialX f p := by
  have hcomp : HasFDerivAt (f ∘ Complex.equivRealProdCLM)
      ((fderiv ℝ f p).comp (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
      (Complex.equivRealProdCLM.symm p) := by
    have hp : Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm p) = p :=
      Complex.equivRealProdCLM.apply_symm_apply p
    exact (hp ▸ hf.hasFDerivAt).comp _ Complex.equivRealProdCLM.toContinuousLinearMap.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, partialX_def]
  simp

private lemma partialY_comp_equivRealProd_eq {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (f ∘ Complex.equivRealProdCLM) (Complex.equivRealProdCLM.symm p) Complex.I =
      partialY f p := by
  have hcomp : HasFDerivAt (f ∘ Complex.equivRealProdCLM)
      ((fderiv ℝ f p).comp (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
      (Complex.equivRealProdCLM.symm p) := by
    have hp : Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm p) = p :=
      Complex.equivRealProdCLM.apply_symm_apply p
    exact (hp ▸ hf.hasFDerivAt).comp _ Complex.equivRealProdCLM.toContinuousLinearMap.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, partialY_def]
  simp

private lemma closed_integral_circulationFun_eq_zero {U : Set ℂ} {P Q : ℂ → ℝ}
    (hU : IsOpen U) (hUf : TauCeti.filledHull U ⊆ U)
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    (hcurl : ∀ z ∈ U, TauCeti.Green.curl P Q z = 0)
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : MapsTo γ (uIcc a b) U)
    (hclosed : γ a = γ b) :
    ∫ t in a..b, TauCeti.Green.circulationFun P Q γ t = 0 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hnull : TauCeti.Contour.IsNullHomologous γ a b U :=
    hγ.isNullHomologous_of_filledHull_subset hclosed hγU hUf
  have hindex : ∀ z ∉ U, TauCeti.Contour.windingNumber γ a b z = 0 :=
    TauCeti.Contour.isNullHomologous_iff.mp hnull
  have htrace : γ '' uIcc a b ⊆ U := image_subset_iff.mpr hγU
  have hgreen := TauCeti.Green.green_ac_winding hlt hγ.absolutelyContinuousOnInterval hclosed
    hU htrace hP hQ hindex
  rw [hgreen.2.2]
  exact setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by rw [hcurl z hz, mul_zero]

private lemma intervalIntegrable_circulationFun_of_pc1 {U : Set ℂ} {P Q : ℂ → ℝ}
    (hP : ContinuousOn P U) (hQ : ContinuousOn Q U)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : MapsTo γ (uIcc a b) U) :
    IntervalIntegrable (TauCeti.Green.circulationFun P Q γ) volume a b := by
  have htr : γ '' uIcc a b ⊆ U := image_subset_iff.mpr hγU
  exact hγ.absolutelyContinuousOnInterval.intervalIntegrable_circulationFun
    (hP.mono htr) (hQ.mono htr)

private lemma circulationFun_congr_uIoo {P Q : ℂ → ℝ} {γ₁ γ₂ : ℝ → ℂ} {a b : ℝ}
    (h : EqOn γ₁ γ₂ (uIoo a b)) :
    EqOn (TauCeti.Green.circulationFun P Q γ₁)
      (TauCeti.Green.circulationFun P Q γ₂) (uIoo a b) := by
  intro t ht
  rw [TauCeti.Green.circulationFun_eq_oneForm, TauCeti.Green.circulationFun_eq_oneForm,
    h ht, h.deriv isOpen_Ioo ht]

private lemma integral_circulationFun_eq_add_of_eqOn {U : Set ℂ} {P Q : ℂ → ℝ}
    (hP : ContinuousOn P U) (hQ : ContinuousOn Q U)
    {γ δ η : ℝ → ℂ} {a b c : ℝ}
    (hγpc : TauCeti.IsPiecewiseC1On γ a b) (hγU : MapsTo γ (uIcc a b) U)
    (hδpc : TauCeti.IsPiecewiseC1On δ b c) (hδU : MapsTo δ (uIcc b c) U)
    (hηγ : EqOn η γ (uIoo a b)) (hηδ : EqOn η δ (uIoo b c)) :
    ∫ t in a..c, TauCeti.Green.circulationFun P Q η t =
      (∫ t in a..b, TauCeti.Green.circulationFun P Q γ t) +
        ∫ t in b..c, TauCeti.Green.circulationFun P Q δ t := by
  have hγi := intervalIntegrable_circulationFun_of_pc1 hP hQ hγpc hγU
  have hδi := intervalIntegrable_circulationFun_of_pc1 hP hQ hδpc hδU
  have hηi₁ : IntervalIntegrable (TauCeti.Green.circulationFun P Q η) volume a b :=
    hγi.congr_uIoo (circulationFun_congr_uIoo hηγ).symm
  have hηi₂ : IntervalIntegrable (TauCeti.Green.circulationFun P Q η) volume b c :=
    hδi.congr_uIoo (circulationFun_congr_uIoo hηδ).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hηi₁ hηi₂,
    intervalIntegral.integral_congr_uIoo (circulationFun_congr_uIoo hηγ),
    intervalIntegral.integral_congr_uIoo (circulationFun_congr_uIoo hηδ)]

private lemma integral_circulationFun_const_sub {P Q : ℂ → ℝ} (γ : ℝ → ℂ) (a b c : ℝ) :
    ∫ t in a..b, TauCeti.Green.circulationFun P Q (fun s ↦ γ (c - s)) t =
      ∫ t in (c - a)..(c - b), TauCeti.Green.circulationFun P Q γ t := by
  have hfun : (fun t : ℝ ↦ TauCeti.Green.circulationFun P Q (fun s ↦ γ (c - s)) t) =
      fun t : ℝ ↦ -TauCeti.Green.circulationFun P Q γ (c - t) := by
    ext t
    rw [TauCeti.Green.circulationFun_eq_oneForm, TauCeti.Green.circulationFun_eq_oneForm,
      deriv_comp_const_sub, map_neg]
  rw [hfun, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left (TauCeti.Green.circulationFun P Q γ) c,
    intervalIntegral.integral_symm (c - b) (c - a)]

private lemma integral_circulationFun_eq_of_endpoints {U : Set ℂ} {P Q : ℂ → ℝ}
    (hU : IsOpen U) (hUf : TauCeti.filledHull U ⊆ U)
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    (hcurl : ∀ z ∈ U, TauCeti.Green.curl P Q z = 0)
    {γ δ : ℝ → ℂ} {a b c d : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hδ : TauCeti.IsPiecewiseC1On δ c d)
    (hab : a ≤ b) (hcd : c ≤ d) (hγU : MapsTo γ (uIcc a b) U) (hδU : MapsTo δ (uIcc c d) U)
    (hstart : γ a = δ c) (hend : γ b = δ d) :
    ∫ t in a..b, TauCeti.Green.circulationFun P Q γ t =
      ∫ t in c..d, TauCeti.Green.circulationFun P Q δ t := by
  have hbe : b ≤ b + d - c := by linarith
  have hρ : TauCeti.IsPiecewiseC1On (fun t ↦ δ (b + d - t)) b (b + d - c) := by
    simpa using (hδ.comp_const_sub (b + d)).symm
  have hρU : MapsTo (fun t ↦ δ (b + d - t)) (uIcc b (b + d - c)) U := fun t ht ↦ hδU <| by
    rw [uIcc_of_le hbe] at ht
    rw [uIcc_of_le hcd]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let σ : ℝ → ℂ := fun t ↦ if t ≤ b then γ t else δ (b + d - t)
  have hσγ : EqOn σ γ (Icc a b) := fun t ht ↦ ite_eq_left ht.2
  have hσρ : EqOn σ (fun t ↦ δ (b + d - t)) (Icc b (b + d - c)) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp [σ, hend]
    · exact ite_eq_right (not_le.2 hlt)
  have hσpc : TauCeti.IsPiecewiseC1On σ a (b + d - c) :=
    hγ.if_le hρ hab hbe (by simpa using hend)
  have hσU : MapsTo σ (uIcc a (b + d - c)) U := by
    intro t ht
    rw [uIcc_of_le (hab.trans hbe)] at ht
    rcases le_total t b with htb | hbt
    · rw [hσγ ⟨ht.1, htb⟩]
      exact hγU (by rw [uIcc_of_le hab]; exact ⟨ht.1, htb⟩)
    · rw [hσρ ⟨hbt, ht.2⟩]
      exact hρU (by rw [uIcc_of_le hbe]; exact ⟨hbt, ht.2⟩)
  have hσclosed : σ a = σ (b + d - c) := by
    rw [hσγ ⟨le_rfl, hab⟩, hσρ ⟨hbe, le_rfl⟩]
    simpa using hstart
  have hzero := closed_integral_circulationFun_eq_zero hU hUf hP hQ hcurl
    (hab.trans hbe) hσpc hσU hσclosed
  have hadd := integral_circulationFun_eq_add_of_eqOn hP.continuousOn hQ.continuousOn
    hγ hγU hρ hρU
    (fun t ht ↦ hσγ (Ioo_subset_Icc_self (by rwa [uIoo_of_le hab] at ht)))
    (fun t ht ↦ hσρ (Ioo_subset_Icc_self (by rwa [uIoo_of_le hbe] at ht)))
  rw [hadd, integral_circulationFun_const_sub, add_sub_cancel_left, sub_sub_cancel,
    intervalIntegral.integral_symm c d, ← sub_eq_add_neg, sub_eq_zero] at hzero
  exact hzero

private lemma intervalIntegral_circulationFun_segment_eq_curveIntegral
    (P Q : ℂ → ℝ) (z w : ℂ) :
    ∫ t in (1 : ℝ)..2,
        TauCeti.Green.circulationFun P Q (fun t : ℝ ↦ (t - 1) • (w - z) + z) t =
      ∫ᶜ x in Path.segment z w, TauCeti.Green.oneForm P Q x := by
  have hderiv : ∀ t : ℝ, deriv (fun t : ℝ ↦ (t - 1) • (w - z) + z) t = w - z := fun t ↦ by
    simpa using ((((hasDerivAt_id t).sub_const 1).smul_const (w - z)).add_const z).deriv
  simp only [TauCeti.Green.circulationFun_eq_oneForm, hderiv, curveIntegral_segment,
    AffineMap.lineMap_apply_module']
  rw [intervalIntegral.integral_comp_sub_right
    (fun t : ℝ ↦ TauCeti.Green.oneForm P Q (t • (w - z) + z) (w - z))]
  norm_num

private lemma exists_circulationFun_eq_add_curveIntegral_segment
    {U : Set ℂ} {P Q : ℂ → ℝ} (hP : ContinuousOn P U) (hQ : ContinuousOn Q U)
    {γ : ℝ → ℂ} (hγ : TauCeti.IsPiecewiseC1On γ 0 1) (hγU : MapsTo γ (uIcc 0 1) U)
    {z w : ℂ} (hz : γ 1 = z) (hseg : segment ℝ z w ⊆ U) :
    ∃ η : ℝ → ℂ, TauCeti.IsPiecewiseC1On η 0 2 ∧ MapsTo η (uIcc 0 2) U ∧ η 0 = γ 0 ∧
      η 2 = w ∧
      ∫ t in (0 : ℝ)..2, TauCeti.Green.circulationFun P Q η t =
        (∫ t in (0 : ℝ)..1, TauCeti.Green.circulationFun P Q γ t) +
          ∫ᶜ x in Path.segment z w, TauCeti.Green.oneForm P Q x := by
  let σ : ℝ → ℂ := fun t ↦ (t - 1) • (w - z) + z
  have hσU : MapsTo σ (uIcc 1 2) U := fun t ht ↦ hseg <| by
    rw [uIcc_of_le one_le_two] at ht
    rw [segment_eq_image_lineMap]
    exact ⟨t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, AffineMap.lineMap_apply_module' _ _ _⟩
  let η : ℝ → ℂ := fun t ↦ if t ≤ 1 then γ t else σ t
  have hηγ : EqOn η γ (Icc 0 1) := fun t ht ↦ ite_eq_left ht.2
  have hησ : EqOn η σ (Icc 1 2) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp [η, σ, hz]
    · exact ite_eq_right (not_le.2 hlt)
  have hσcd : ContDiff ℝ 1 σ :=
    ((contDiff_id.sub contDiff_const).smul contDiff_const).add contDiff_const
  have hσpc : TauCeti.IsPiecewiseC1On σ 1 2 := .of_contDiffOn hσcd.contDiffOn
  have hηpc : TauCeti.IsPiecewiseC1On η 0 2 :=
    hγ.if_le hσpc zero_le_one one_le_two (by simp [σ, hz])
  have hηU : MapsTo η (uIcc 0 2) U := by
    intro t ht
    rw [uIcc_of_le zero_le_two] at ht
    rcases le_total t 1 with ht1 | ht1
    · rw [hηγ ⟨ht.1, ht1⟩]
      exact hγU (by rw [uIcc_of_le zero_le_one]; exact ⟨ht.1, ht1⟩)
    · rw [hησ ⟨ht1, ht.2⟩]
      exact hσU (by rw [uIcc_of_le one_le_two]; exact ⟨ht1, ht.2⟩)
  refine ⟨η, hηpc, hηU, hηγ ⟨le_rfl, zero_le_one⟩,
    by rw [hησ ⟨one_le_two, le_rfl⟩]; norm_num [σ], ?_⟩
  rw [integral_circulationFun_eq_add_of_eqOn hP hQ hγ hγU hσpc hσU
    (fun t ht ↦ hηγ (Ioo_subset_Icc_self (by rwa [uIoo_of_le zero_le_one] at ht)))
    (fun t ht ↦ hησ (Ioo_subset_Icc_self (by rwa [uIoo_of_le one_le_two] at ht))),
    intervalIntegral_circulationFun_segment_eq_curveIntegral P Q z w]

private lemma exists_hasFDerivAt_oneForm_of_filledHull_subset {U : Set ℂ} {P Q : ℂ → ℝ}
    (hU : IsOpen U) (hUf : TauCeti.filledHull U ⊆ U)
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    (hcurl : ∀ z ∈ U, TauCeti.Green.curl P Q z = 0) :
    ∃ F : ℂ → ℝ, ∀ z ∈ U, HasFDerivAt F (TauCeti.Green.oneForm P Q z) z := by
  classical
  let base : ℂ → ℂ := fun z ↦ Classical.epsilon fun x ↦ JoinedIn U x z
  have hbase : ∀ z ∈ U, JoinedIn U (base z) z := fun z hz ↦
    Classical.epsilon_spec (p := fun x ↦ JoinedIn U x z) ⟨z, JoinedIn.refl hz⟩
  have hbase_eq : ∀ {z w : ℂ}, JoinedIn U z w → base w = base z := fun hzw ↦ by
    simp only [base]
    congr 1
    ext x
    exact ⟨fun hx ↦ hx.trans hzw.symm, fun hx ↦ hx.trans hzw⟩
  let IsCurveTo : ℂ → (ℝ → ℂ) → Prop := fun z γ ↦
    TauCeti.IsPiecewiseC1On γ 0 1 ∧ MapsTo γ (uIcc 0 1) U ∧ γ 0 = base z ∧ γ 1 = z
  let curve : ℂ → ℝ → ℂ := fun z ↦ Classical.epsilon (IsCurveTo z)
  have hcurve : ∀ z ∈ U, IsCurveTo z (curve z) := fun z hz ↦ by
    obtain ⟨γ, hγ, hγ0, hγ1, hγU⟩ := (hbase z hz).exists_contDiff_mapsTo hU
    refine Classical.epsilon_spec (p := IsCurveTo z) ⟨γ, ?_, ?_, hγ0, hγ1⟩
    · exact .of_contDiffOn (hγ.of_le le_top).contDiffOn
    · rwa [uIcc_of_le zero_le_one]
  refine ⟨fun z ↦ ∫ t in (0 : ℝ)..1, TauCeti.Green.circulationFun P Q (curve z) t, fun z hz ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU z hz
  have hloc : ∀ w ∈ Metric.ball z r,
      (∫ t in (0 : ℝ)..1, TauCeti.Green.circulationFun P Q (curve w) t) =
        (∫ t in (0 : ℝ)..1, TauCeti.Green.circulationFun P Q (curve z) t) +
          ∫ᶜ x in Path.segment z w, TauCeti.Green.oneForm P Q x := by
    intro w hw
    obtain ⟨hzpc, hzU, hz0, hz1⟩ := hcurve z hz
    obtain ⟨hwpc, hwU, hw0, hw1⟩ := hcurve w (hball hw)
    have hzw : JoinedIn U z w :=
      (((convex_ball z r).isPathConnected ⟨z, Metric.mem_ball_self hr⟩).joinedIn z
        (Metric.mem_ball_self hr) w hw).mono hball
    obtain ⟨η, hηpc, hηU, hη0, hη2, hηint⟩ :=
      exists_circulationFun_eq_add_curveIntegral_segment hP.continuousOn hQ.continuousOn
        hzpc hzU hz1
        (((convex_ball z r).segment_subset (Metric.mem_ball_self hr) hw).trans hball)
    rw [← hηint]
    exact integral_circulationFun_eq_of_endpoints hU hUf hP hQ hcurl hwpc hηpc
      zero_le_one zero_le_two hwU hηU (by rw [hw0, hη0, hz0, hbase_eq hzw]) (by rw [hw1, hη2])
  have hbz : Metric.ball z r ∈ 𝓝 z := Metric.ball_mem_nhds z hr
  have hω : ∀ᶠ x in 𝓝 z, ContinuousAt (TauCeti.Green.oneForm P Q) x :=
    eventually_of_mem hbz fun x hx ↦ by
      have hω_cont : ContinuousOn (TauCeti.Green.oneForm P Q) U := by
        rw [TauCeti.Green.oneForm_eq_clm]
        exact (hP.continuousOn.smul continuousOn_const).add
          (hQ.continuousOn.smul continuousOn_const)
      exact hω_cont.continuousAt (hU.mem_nhds (hball hx))
  have hder := HasFDerivAt.curveIntegral_segment_source' hω
  exact (hder.const_add _).congr_of_eventuallyEq (eventually_of_mem hbz hloc)

/-- Planar Poincaré lemma on simply connected open domains in `ℝ × ℝ`.
If $\Omega \subseteq \mathbb{R}^2$ is an open domain whose complex preimage under
`Complex.equivRealProdCLM` is simply connected, and $P, Q : \mathbb{R}^2 \to \mathbb{R}$ are $C^1$
on $\Omega$ satisfying the compatibility condition $\partial_u Q = \partial_v P$ on $\Omega$, then
there exists $x \in C^2(\Omega)$ such that $x_u = P$ and $x_v = Q$ everywhere on $\Omega$. -/
theorem exists_contDiffOn_partial_eq_of_isSimplyConnected
    {Ω : Set (ℝ × ℝ)} {P Q : ℝ × ℝ → ℝ}
    (hΩ : IsOpen Ω)
    (hsc : IsSimplyConnected (Complex.equivRealProdCLM ⁻¹' Ω))
    (hP : ContDiffOn ℝ 1 P Ω) (hQ : ContDiffOn ℝ 1 Q Ω)
    (hcompat : ∀ q ∈ Ω, partialX Q q = partialY P q) :
    ∃ x : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 x Ω ∧
      ∀ q ∈ Ω, partialX x q = P q ∧ partialY x q = Q q := by
  let U : Set ℂ := Complex.equivRealProdCLM ⁻¹' Ω
  have hU : IsOpen U := hΩ.preimage Complex.equivRealProdCLM.continuous
  have hUf : TauCeti.filledHull U ⊆ U := hsc.filledHull_subset hU
  let P' : ℂ → ℝ := P ∘ Complex.equivRealProdCLM
  let Q' : ℂ → ℝ := Q ∘ Complex.equivRealProdCLM
  have hP' : ContDiffOn ℝ 1 P' U :=
    hP.comp Complex.equivRealProdCLM.toContinuousLinearMap.contDiff.contDiffOn
      fun z hz ↦ hz
  have hQ' : ContDiffOn ℝ 1 Q' U :=
    hQ.comp Complex.equivRealProdCLM.toContinuousLinearMap.contDiff.contDiffOn
      fun z hz ↦ hz
  have hcurl : ∀ z ∈ U, TauCeti.Green.curl P' Q' z = 0 := by
    intro z hz
    have hp : Complex.equivRealProdCLM z ∈ Ω := hz
    have hPz : DifferentiableAt ℝ P (Complex.equivRealProdCLM z) :=
      ((hP _ hp).contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero
    have hQz : DifferentiableAt ℝ Q (Complex.equivRealProdCLM z) :=
      ((hQ _ hp).contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero
    have heqz : Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z) = z :=
      Complex.equivRealProdCLM.symm_apply_apply z
    change fderiv ℝ Q' z (1 : ℂ) - fderiv ℝ P' z Complex.I = 0
    have hQ1 : fderiv ℝ Q' z (1 : ℂ) = partialX Q (Complex.equivRealProdCLM z) := by
      have htmp := partialX_comp_equivRealProd_eq hQz
      rwa [heqz] at htmp
    have hPI : fderiv ℝ P' z Complex.I = partialY P (Complex.equivRealProdCLM z) := by
      have htmp := partialY_comp_equivRealProd_eq hPz
      rwa [heqz] at htmp
    rw [hQ1, hPI, hcompat _ hp, sub_self]
  obtain ⟨F, hF⟩ := exists_hasFDerivAt_oneForm_of_filledHull_subset hU hUf hP' hQ' hcurl
  let x : ℝ × ℝ → ℝ := F ∘ Complex.equivRealProdCLM.symm
  have hx_fderiv : ∀ q ∈ Ω,
      HasFDerivAt x
        (P q • ContinuousLinearMap.fst ℝ ℝ ℝ + Q q • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    intro q hq
    let z := Complex.equivRealProdCLM.symm q
    have hz : z ∈ U := by simpa [U, z] using hq
    have hFz : HasFDerivAt F (TauCeti.Green.oneForm P' Q' z) z := hF z hz
    have hcomp := hFz.comp q Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt
    have hform : P q • ContinuousLinearMap.fst ℝ ℝ ℝ + Q q • ContinuousLinearMap.snd ℝ ℝ ℝ =
        (TauCeti.Green.oneForm P' Q' z).comp
          (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [P', Q', z]
    rw [hform]
    exact hcomp
  have hx_diff : DifferentiableOn ℝ x Ω := fun q hq ↦
    (hx_fderiv q hq).differentiableAt.differentiableWithinAt
  have hx_cd1 : ContDiffOn ℝ 1 (fderiv ℝ x) Ω := by
    have hlin : ContDiffOn ℝ 1
        (fun q : ℝ × ℝ ↦
          P q • ContinuousLinearMap.fst ℝ ℝ ℝ + Q q • ContinuousLinearMap.snd ℝ ℝ ℝ) Ω :=
      (hP.smul contDiffOn_const).add (hQ.smul contDiffOn_const)
    exact hlin.congr fun q hq ↦ (hx_fderiv q hq).fderiv
  have hx_cd2 : ContDiffOn ℝ 2 x Ω := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    exact ⟨hx_diff, fun hbot ↦ by simp at hbot, hx_cd1⟩
  refine ⟨x, hx_cd2, fun q hq ↦ ?_⟩
  rw [partialX_def, partialY_def, (hx_fderiv q hq).fderiv]
  simp

end Papers.arxiv_2610_27042

end
