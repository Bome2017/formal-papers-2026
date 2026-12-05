module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Kunisch, Donato Vásquez-Varas,
   "Structure Preserving Approximation of Semiconcave Functions", arXiv:2602.07770 (v2),
   https://arxiv.org/abs/2602.07770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07770.Approximation

import PaperLib.Analysis.Convex.PointwiseInterpolation
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Basic

/-!
# Finite-Dimensional Structure-Preserving Smooth Semiconcave Approximation (`Theorem 4.2`)

Formalization in Lean with standard Lean axioms of Theorem 4.2 (`theo:ConvFiniteApprox`) from
Section 4 of *Structure Preserving Approximation of Semiconcave Functions* (`arXiv:2602.07770v2`),
together with explicit counterexamples for the two proof/statement discrepancies:

1. **Prop 2.1 Lipschitz subclaim counterexample**: any finite subcollection of quadratic
   minorants `φ_i(x) = y_i + p_i (x - y_i) + (1 / 2) (x - y_i)^2` (`y_i ∈ [-1, 1]`, `|p_i| ≤ 1`)
   approximating `v(x) = x` (`L = 1, C = 1`) on `(-1, 1)` within `< 1 / 2` fails to be
   `1`-Lipschitz on `(-1, 1)` (`not_lipschitzOnWith_one_finite_quadRep_approx`).
2. **Smooth structure-preserving mollification**: inward dilation and normalized bump convolution
   produce `C^∞(ℝ^d)` approximations `w_k` preserving `L`-Lipschitzness on `closure Ω` and
   `(1 - α_k)^2 * C`-semiconcavity on `Ω`, converging to `v` in `C(closure Ω)` and `W^{1,p}(Ω)`
   (`exists_smooth_preserving_approx`).
3. **Repaired Theorem 4.2 (`theo:ConvFiniteApprox`)**: for any universal `C²(closure Ω)` setting
   `S`, `L`-Lipschitz `C`-semiconcave function `v`, `p ∈ [1, ∞)`, and `δ > 0`, there exist
   `ε > 0`, `m`, `n = 2`, and `θ_m` such that `paramApproxSeq S (g ε) m 2 θ_m` is `C¹(closure Ω)`,
   `(L + δ)`-Lipschitz on `closure Ω`, `(C + δ)`-semiconcave on `Ω`, and within `δ` of `v` in
   `C(closure Ω) + L^p(Ω)` (`exists_paramApprox_close_preserving`,
   `exists_paramApprox_close_preserving_unit`), together with `4 / ε` second-derivative blowup
   documenting the `C¹(closure Ω)` vs `C(closure Ω)` gradient-norm typo at line 1169
   (`not_secondDeriv_moreau_bounded_uniform`).

## Main declarations

* `Papers.«arxiv-2602.07770».not_lipschitzOnWith_one_finite_quadRep_approx`
* `Papers.«arxiv-2602.07770».not_secondDeriv_moreau_bounded_uniform`
* `Papers.«arxiv-2602.07770».exists_smooth_preserving_approx`
* `Papers.«arxiv-2602.07770».exists_paramApprox_close_preserving`
* `Papers.«arxiv-2602.07770».exists_paramApprox_close_preserving_unit`

## Source correspondence

Corresponds to Theorem 4.2 (`theo:ConvFiniteApprox`, lines 1143–1170) of
`main.tex` (`arXiv:2602.07770v2`).

## Formalization notes

* Proof lines 1153 and 1158 claim each finite truncation `v_n = min_{i ≤ n} φ_i` from Prop. 2.1
  is `L`-Lipschitz; this fails even for `v(x) = x` on `(-1, 1)`
  (`not_lipschitzOnWith_one_finite_quadRep_approx`). Theorem 4.2 is proved instead by inward
  dilation plus smooth bump mollification followed by `IsUniversalSettingSeq` on `C²(closure Ω)`.
* Proof line 1169 writes `‖∇ v_{n,m,ε}(θ_m)‖_{C¹(closure Ω)} ≤ L + δ`, a typo for `C(closure Ω)`:
  second derivatives of `smoothMinEnvelope (moreauPosPart ε)` scale as `4 / ε` and diverge on
  `v_2(x) = -|x₀|` as `ε → 0⁺` (`not_secondDeriv_moreau_bounded_uniform`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_07770

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Counterexamples for proof/statement discrepancies in Theorem 4.2 -/

section Theorem42Notes

/-- **Counterexample for `main.tex` lines 1153 & 1158 (`theo:ConvFiniteApprox`,
`arXiv:2602.07770v2`)**: for `Ω = (-1, 1) ⊂ ℝ¹` and `v(x) = x₀` (`L = 1, C = 1`), any finite
nonempty collection of discrete-representation (`prop:discreteRep`) quadratic majorants
`φ_i(x) = y_i + p_i * (x₀ - y_i) + (1 / 2) * (x₀ - y_i)^2 ≥ x₀` with `y_i ∈ [-1, 1]` and
`|p_i| ≤ 1` whose pointwise minimum `v_n` approximates `v(0) = 0` within `< 1 / 2` fails to be
`1`-Lipschitz on `Ω` (and hence on `closure Ω`). -/
theorem not_lipschitzOnWith_one_finite_quadRep_approx {n : ℕ} (hn : 1 ≤ n)
    (y p : Fin n → ℝ) (hy : ∀ i, y i ∈ Icc (-1 : ℝ) 1) (hp : ∀ i, |p i| ≤ 1)
    (hmaj : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, t ≤ y i + p i * (t - y i) + (1 / 2 : ℝ) * (t - y i) ^ 2)
    (h0 : Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
      (fun i ↦ y i + p i * (0 - y i) + (1 / 2 : ℝ) * (0 - y i) ^ 2) < 1 / 2) :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (-1 : ℝ) 1}
    let φ : Fin n → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i x ↦ y i + p i * (x 0 - y i) + (1 / 2 : ℝ) * (x 0 - y i) ^ 2
    ¬ LipschitzOnWith 1 (minEnvelope φ) Ω := by
  intro Ω φ hlip
  have hp_le1 : ∀ i, p i ≤ 1 := fun i ↦ (abs_le.1 (hp i)).2
  have hex_lt1 : ∃ i : Fin n, y i < 1 := by
    by_contra hno; push Not at hno
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
      (fun i : Fin n ↦ y i + p i * (0 - y i) + (1 / 2 : ℝ) * (0 - y i) ^ 2)
    have hy1 : y i₀ = 1 := le_antisymm (hy i₀).2 (hno i₀)
    have hval : y i₀ + p i₀ * (0 - y i₀) + (1 / 2 : ℝ) * (0 - y i₀) ^ 2 = 3 / 2 - p i₀ := by
      rw [hy1]; ring
    linarith [hp_le1 i₀]
  let Slt : Finset (Fin n) := Finset.univ.filter fun i ↦ y i < 1
  obtain ⟨i₀, hi₀_mem⟩ := hex_lt1
  have hSlt_ne : Slt.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀_mem⟩⟩
  obtain ⟨j, hj_mem, hj_max⟩ := Slt.exists_max_image y hSlt_ne
  have hj_lt1 : y j < 1 := (Finset.mem_filter.1 hj_mem).2
  have hp_eq_one : ∀ i : Fin n, y i < 1 → p i = 1 := fun i hi_lt ↦ by
    refine le_antisymm (hp_le1 i) ?_
    by_contra hlt; push Not at hlt
    set δ : ℝ := 1 - p i
    have hδ_pos : 0 < δ := sub_pos.2 hlt
    set s : ℝ := min ((1 - y i) / 2) δ
    have hs_pos : 0 < s := lt_min (by linarith) hδ_pos
    have hs_mem : y i + s ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [(hy i).1], by linarith [min_le_left ((1 - y i) / 2) δ]⟩
    have hm := hmaj i (y i + s) hs_mem
    have hs_le : s ≤ δ := min_le_right _ _
    nlinarith
  have hpj : p j = 1 := hp_eq_one j hj_lt1
  set t : ℝ := (1 - y j) / 4 with ht_def
  have ht_pos : 0 < t := by rw [ht_def]; linarith
  set a : ℝ := y j + t / 2 with ha_def
  set b : ℝ := y j + t with hb_def
  have ha_mem : a ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by rw [ha_def]; linarith [(hy j).1], by rw [ha_def, ht_def]; linarith⟩
  have hb_mem : b ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by rw [hb_def]; linarith [(hy j).1], by rw [hb_def, ht_def]; linarith⟩
  let xa : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ a
  let xb : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ b
  have hact_j : ∀ r ∈ Icc a b, ∀ i : Fin n, φ j (WithLp.toLp 2 fun _ ↦ r) ≤
      φ i (WithLp.toLp 2 fun _ ↦ r) := fun r hr i ↦ by
    have hj_eq : φ j (WithLp.toLp 2 fun _ ↦ r) = r + (1 / 2 : ℝ) * (r - y j) ^ 2 := by
      simp only [φ, hpj]; ring
    rw [hj_eq]
    by_cases hi1 : y i < 1
    · have hyi_le : y i ≤ y j := hj_max i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1⟩)
      have hpi : p i = 1 := hp_eq_one i hi1
      have hi_eq : φ i (WithLp.toLp 2 fun _ ↦ r) = r + (1 / 2 : ℝ) * (r - y i) ^ 2 := by
        simp only [φ, hpi]; ring
      rw [hi_eq]
      have hdiff1 : 0 ≤ r - y j := by have := hr.1; rw [ha_def] at this; linarith
      have hdiff2 : r - y j ≤ r - y i := by linarith
      nlinarith
    · push Not at hi1
      have hyi_eq : y i = 1 := le_antisymm (hy i).2 hi1
      have hi_eq : φ i (WithLp.toLp 2 fun _ ↦ r) =
          r + (1 - p i) * (1 - r) + (1 / 2 : ℝ) * (1 - r) ^ 2 := by
        simp only [φ, hyi_eq]; ring
      rw [hi_eq]
      have h1r : 0 ≤ 1 - r := by have := hr.2; rw [hb_def, ht_def] at this; linarith
      have hp_nn : 0 ≤ (1 - p i) * (1 - r) := mul_nonneg (sub_nonneg.2 (hp_le1 i)) h1r
      have hgap : r - y j ≤ 1 - r := by have := hr.2; rw [hb_def, ht_def] at this; linarith
      have hrj_nn : 0 ≤ r - y j := by have := hr.1; rw [ha_def] at this; linarith
      nlinarith
  have hva : minEnvelope φ xa = a + (1 / 2 : ℝ) * (a - y j) ^ 2 := by
    refine le_antisymm ((minEnvelope_le φ xa j).trans_eq (by
      simp only [φ, xa, hpj]; ring))
      (le_minEnvelope hn fun i ↦
        (hact_j a ⟨le_rfl, by rw [ha_def, hb_def]; linarith⟩ i).trans_eq' (by
          simp only [φ, hpj]; ring))
  have hvb : minEnvelope φ xb = b + (1 / 2 : ℝ) * (b - y j) ^ 2 := by
    refine le_antisymm ((minEnvelope_le φ xb j).trans_eq (by
      simp only [φ, xb, hpj]; ring))
      (le_minEnvelope hn fun i ↦
        (hact_j b ⟨by rw [ha_def, hb_def]; linarith, le_rfl⟩ i).trans_eq' (by
          simp only [φ, hpj]; ring))
  have hdist_x : dist xb xa = t / 2 := by
    rw [dist_eq_norm, show ‖xb - xa‖ = |b - a| from by
      have hsq : ‖xb - xa‖ ^ 2 = (b - a) ^ 2 := by
        simp [xb, xa, EuclideanSpace.norm_sq_eq]
      have := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at this]
    rw [abs_of_pos (by rw [ha_def, hb_def]; linarith)]
    rw [ha_def, hb_def]; ring
  have hdist_v := hlip.dist_le_mul xb hb_mem xa ha_mem
  rw [NNReal.coe_one, one_mul, hdist_x, Real.dist_eq, hvb, hva] at hdist_v
  have hdiff : b + (1 / 2 : ℝ) * (b - y j) ^ 2 - (a + (1 / 2 : ℝ) * (a - y j) ^ 2) =
      t / 2 + (3 / 8 : ℝ) * t ^ 2 := by
    rw [ha_def, hb_def]; ring
  rw [hdiff, abs_of_pos (by positivity)] at hdist_v
  nlinarith [sq_pos_of_pos ht_pos]

/-- **Discrepancy note for `main.tex` line 1169 (`theo:ConvFiniteApprox`,
`arXiv:2602.07770v2`)**: for `v_2(x) = -|x₀|` on `Ω = (-1, 1) ⊂ ℝ¹` with `moreauPosPart ε`,
there exists `x₀ ∈ Ω` where `‖fderiv ℝ (∇ v_{2,ε}) x₀‖ > M`, refuting any `ε`-uniform
`C¹(closure Ω)` bound on `∇ v_{n,m,ε}` (line 1169 intends
`‖∇ v_{n,m,ε}(θ_m)‖_{C(closure Ω)} ≤ L + δ`). -/
theorem not_secondDeriv_moreau_bounded_uniform (M : ℝ) :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (-1 : ℝ) 1}
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := ![fun x ↦ x 0, fun x ↦ -x 0]
    ∃ ε > 0, ∃ x₀ ∈ Ω, (∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) ∧
      (∀ i, ⨆ x : ↥(closure Ω), ‖fderivWithin ℝ (φ i) (closure Ω) x.1‖ ≤ 1) ∧
      M < ‖fderiv ℝ (∇ (smoothMinEnvelope (moreauPosPart ε) φ)) x₀‖ := by
  intro Ω φ
  set ε : ℝ := 1 / (max M 0 + 1)
  have hε : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := div_le_one_of_le₀ (by linarith [le_max_right M 0]) (by positivity)
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he0 : e 0 = 1 := by simp [e, EuclideanSpace.single]
  have he_norm : ‖e‖ = 1 := by simp [e]
  let x₀ : EuclideanSpace ℝ (Fin 1) := (-ε / 4) • e
  have hx₀_coord : x₀ 0 = -ε / 4 := by simp [x₀, PiLp.smul_apply, he0]
  have hx₀_Ω : x₀ ∈ Ω := by
    change x₀ 0 ∈ Ioo (-1 : ℝ) 1
    rw [hx₀_coord]; constructor <;> linarith
  have hΩ : IsPaperDomain Ω := isPaperDomain_Ioo (by norm_num : (-1 : ℝ) < 1)
  have hφ_c2 : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω) := fun i ↦ by
    fin_cases i <;> dsimp
    · exact (EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.contDiffOn
    · exact (EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.neg.contDiffOn
  refine ⟨ε, hε, x₀, hx₀_Ω, hφ_c2, fun i ↦ ?_, ?_⟩
  · have : Nonempty ↥(closure Ω) := hΩ.closure_nonempty.to_subtype
    refine ciSup_le fun x ↦ ?_
    let p0' : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    fin_cases i <;> dsimp
    · have hp0 : φ 0 = p0' := rfl
      rw [hp0, p0'.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hΩ.uniqueDiffOn_closure x.1 x.2)]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simpa [p0'] using PiLp.norm_apply_le v 0
    · have hp1 : φ 1 = -⇑p0' := rfl
      rw [hp1, p0'.hasFDerivAt.neg.hasFDerivWithinAt.fderivWithin
        (hΩ.uniqueDiffOn_closure x.1 x.2), norm_neg]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simpa [p0'] using PiLp.norm_apply_le v 0
  · let lin : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun y ↦ (-(4 / ε) * y 0 - 1) • e
    have hev_grad : ∇ (smoothMinEnvelope (moreauPosPart ε) φ) =ᶠ[𝓝 x₀] lin := by
      have hc0 : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous
      have hopen : IsOpen (Ω ∩ {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Ioo (-ε / 2) 0}) :=
        hΩ.isOpen.inter (isOpen_Ioo.preimage hc0)
      refine eventually_of_mem (hopen.mem_nhds ⟨hx₀_Ω, by rw [hx₀_coord]; linarith,
        by rw [hx₀_coord]; linarith⟩) fun y hy ↦ ?_
      have hgrad_ev := gradient_smoothMinEnvelope_eq hΩ hφ_c2
        (isPositivePartReg_moreauPosPart hε) hy.1
      have h0 : ∇ (φ 0) y = e := by
        have hp : φ 0 = innerSL ℝ e := funext fun z ↦ by
          simp [φ, e, EuclideanSpace.inner_single_left]
        rw [hp, gradient, (innerSL ℝ e).hasFDerivAt.fderiv]
        have heq : innerSL ℝ e = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e :=
          ContinuousLinearMap.ext fun w ↦ by simp [InnerProductSpace.toDual_apply_apply]
        rw [heq, LinearIsometryEquiv.symm_apply_apply]
      have h1 : ∇ (φ 1) y = -e := by
        have hp : φ 1 = -innerSL ℝ e := funext fun z ↦ by
          simp [φ, e, EuclideanSpace.inner_single_left]
        rw [hp, gradient, (innerSL ℝ e).hasFDerivAt.neg.fderiv, map_neg]
        have heq : innerSL ℝ e = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e :=
          ContinuousLinearMap.ext fun w ↦ by simp [InnerProductSpace.toDual_apply_apply]
        rw [heq, LinearIsometryEquiv.symm_apply_apply]
      have hsum1 : probWeight (moreauPosPart ε) 2 0 (WithLp.toLp 2 fun k ↦ φ k y) +
          probWeight (moreauPosPart ε) 2 1 (WithLp.toLp 2 fun k ↦ φ k y) = 1 := by
        simpa [Fin.sum_univ_two] using
          sum_probWeight_eq_one (isPositivePartReg_moreauPosPart hε)
            (by norm_num : 1 ≤ 2) (WithLp.toLp 2 fun k ↦ φ k y)
      have hp1_eq : probWeight (moreauPosPart ε) 2 1 (WithLp.toLp 2 fun k ↦ φ k y) =
          1 - deriv (moreauPosPart ε) (-2 * y 0) := by
        have h := probWeight_succ_last (isPositivePartReg_moreauPosPart hε).contDiff
          (by norm_num : 1 ≤ 1) (WithLp.toLp 2 fun k ↦ φ k y)
        simpa [smoothMin_one, φ, show (-y 0 - y 0 : ℝ) = -2 * y 0 by ring] using h
      have hderiv_val : deriv (moreauPosPart ε) (-2 * y 0) = (-2 * y 0) / ε := by
        rw [deriv_moreauPosPart hε, max_eq_right (div_nonneg (by linarith [hy.2.2]) hε.le),
          min_eq_right (div_le_one_of_le₀ (by linarith [hy.2.1]) hε.le)]
      have hp1_val : probWeight (moreauPosPart ε) 2 1 (WithLp.toLp 2 fun k ↦ φ k y) =
          1 - (-2 * y 0) / ε := by rw [hp1_eq, hderiv_val]
      have hp0_val : probWeight (moreauPosPart ε) 2 0 (WithLp.toLp 2 fun k ↦ φ k y) =
          (-2 * y 0) / ε := by linarith
      rw [hgrad_ev, Fin.sum_univ_two, h0, h1, hp0_val, hp1_val]
      simp only [lin, smul_neg, ← neg_smul, ← add_smul]
      congr 1; field_simp [hε.ne']; ring
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ((-(4 / ε)) • p0).smulRight e
    have hlin_deriv : HasFDerivAt lin L x₀ := by
      have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ -(4 / ε) * y 0 - 1)
          ((-(4 / ε)) • p0) x₀ :=
        ((p0.hasFDerivAt (x := x₀)).const_mul (-(4 / ε))).sub_const 1
      exact hs.smul_const e
    rw [hev_grad.fderiv_eq, hlin_deriv.fderiv]
    have hnorm_ge : 4 / ε ≤ ‖L‖ := by
      have h1 := L.le_opNorm e
      have hLe : ‖L e‖ = 4 / ε := by
        simp only [L, ContinuousLinearMap.smulRight_apply, smul_apply, p0, PiLp.proj_apply,
          smul_eq_mul, he0, mul_one, norm_smul, Real.norm_eq_abs, norm_neg, he_norm, mul_one]
        rw [abs_of_nonneg (by positivity)]
      rw [hLe, he_norm, mul_one] at h1
      exact h1
    have hlt : M < 4 / ε := by
      rw [show 4 / ε = 4 * (max M 0 + 1) by simp only [ε]; field_simp]
      linarith [le_max_left M 0, le_max_right M 0]
    exact hlt.trans_le hnorm_ge

end Theorem42Notes

/-! ### Smooth structure-preserving mollification and Theorem 4.2 -/

section SmoothApproxAndTheorem42

open ContinuousLinearMap (lsmul lsmul_apply)

private lemma dilated_sub_mem_of_mem_closure {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : ball x₀ r₀ ⊆ Ω) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x t : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω)
    (ht : t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (α * r₀ / 2)) :
    (1 - α) • (x - t) + α • x₀ ∈ Ω := by
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have hgap : 0 < α * r₀ / (2 * (1 - α)) := by positivity
  obtain ⟨y, hy_Ω, hy_dist⟩ := Metric.mem_closure_iff.1 hx (α * r₀ / (2 * (1 - α))) hgap
  let z : EuclideanSpace ℝ (Fin d) := x₀ + ((1 - α) / α) • ((x - y) - t)
  have hz_ball : z ∈ ball x₀ r₀ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have hxy : ‖x - y‖ < α * r₀ / (2 * (1 - α)) := by
      simpa [dist_eq_norm, norm_sub_rev] using hy_dist
    have ht' : ‖t‖ < α * r₀ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using ht
    have hsub : ‖(x - y) - t‖ < α * r₀ / (2 * (1 - α)) + α * r₀ / 2 :=
      (norm_sub_le _ _).trans_lt (add_lt_add hxy ht')
    have hmul : ((1 - α) / α) * ‖(x - y) - t‖ <
        ((1 - α) / α) * (α * r₀ / (2 * (1 - α)) + α * r₀ / 2) :=
      mul_lt_mul_of_pos_left hsub (by positivity)
    have hid : ((1 - α) / α) * (α * r₀ / (2 * (1 - α)) + α * r₀ / 2) =
        r₀ / 2 + (1 - α) * r₀ / 2 := by
      field_simp [hα0.ne', h1α.ne']
    rw [hid] at hmul
    linarith [mul_lt_mul_of_pos_right hα0 hr₀]
  have hcomb : (1 - α) • (x - t) + α • x₀ = (1 - α) • y + α • z := by
    simp only [z, smul_add, smul_sub, smul_smul]
    have hcoef : α * ((1 - α) / α) = 1 - α := mul_div_cancel₀ _ hα0.ne'
    rw [hcoef]
    abel
  rw [hcomb]
  exact hΩ.convex hy_Ω (hball hz_ball) h1α.le hα0.le (by ring)

private lemma support_dilated_indicator_isCompact {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) {x₀ : EuclideanSpace ℝ (Fin d)} (v : EuclideanSpace ℝ (Fin d) → ℝ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ (1 - α) • y + α • x₀
    HasCompactSupport (Set.indicator (T ⁻¹' Ω) fun y ↦ v (T y)) := by
  intro T
  obtain ⟨R, hR⟩ := hΩ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ((R + α * ‖x₀‖) / (1 - α)))
    fun y hy ↦ ?_
  have hyT : T y ∈ Ω := by
    by_contra hnot
    exact hy (Set.indicator_of_notMem hnot _)
  have hTR : ‖T y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hyT
  have h1 : (1 - α) * ‖y‖ = ‖(1 - α) • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg h1α.le]
  have h2 : ‖(1 - α) • y‖ ≤ ‖T y‖ + α * ‖x₀‖ := by
    have : (1 - α) • y = T y - α • x₀ := by simp [T]
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hα0.le]
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ h1α]
  linarith

private lemma locallyIntegrable_dilated_indicator {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) {x₀ : EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_cont : ContinuousOn v (closure Ω))
    {α : ℝ} :
    let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ (1 - α) • y + α • x₀
    LocallyIntegrable (Set.indicator (T ⁻¹' Ω) fun y ↦ v (T y)) volume := by
  intro T
  obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hv_cont
  have hT_cont : Continuous T := by
    dsimp only [T]
    exact (continuous_id.const_smul (1 - α)).add continuous_const
  have hmeas_set : MeasurableSet (T ⁻¹' Ω) := (hΩ.isOpen.preimage hT_cont).measurableSet
  have hmeas_fn : AEStronglyMeasurable (Set.indicator (T ⁻¹' Ω) fun y ↦ v (T y)) volume :=
    (aestronglyMeasurable_indicator_iff hmeas_set).2
      ((hv_cont.comp hT_cont.continuousOn fun _ hy ↦ subset_closure hy).aestronglyMeasurable
        hmeas_set)
  refine locallyIntegrable_iff.2 fun K hK ↦ ?_
  have hbd : ∀ y, ‖Set.indicator (T ⁻¹' Ω) (fun z ↦ v (T z)) y‖ ≤ max M 0 := fun y ↦ by
    by_cases hy : y ∈ T ⁻¹' Ω
    · rw [Set.indicator_of_mem hy, Real.norm_eq_abs]
      exact (hM (T y) (subset_closure hy)).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact le_max_right _ _
  exact ⟨hmeas_fn.restrict, (integrableOn_const (C := max M 0)
    (hs := hK.measure_lt_top.ne)).mono' hmeas_fn.restrict (Eventually.of_forall hbd) |>.2⟩

private lemma inner_convex_comb_sq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {a b : ℝ} (hab : a + b = 1) :
    a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
  have hx : a * ‖x‖ ^ 2 = a * (a + b) * ‖x‖ ^ 2 := by rw [hab, mul_one]
  have hy : b * ‖y‖ ^ 2 = b * (a + b) * ‖y‖ ^ 2 := by rw [hab, mul_one]
  have hsum : ‖a • x + b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have hdiff : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
  rw [hsum, hdiff, hx, hy]; ring

/-- **Structure-preserving smooth mollification**: any `L`-Lipschitz (`closure Ω`) and
`C`-semiconcave (`Ω`) function on an admissible domain `Ω` can be approximated in `C(closure Ω)`
and `W^{1,p}(Ω)` (`1 ≤ p < ∞`) by `C^∞(ℝ^d)` functions preserving the Lipschitz constant `L` on
`closure Ω` and `(C + ε)`-semiconcavity on `Ω` (in fact `C`-semiconcavity when `0 ≤ C`). -/
theorem exists_smooth_preserving_approx {d : ℕ} {C : ℝ} {L : ℝ≥0} {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsPaperDomain Ω) (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hv_lip : LipschitzOnWith L v (closure Ω)) (hv_sc : TauCeti.IsSemiConcaveOn C Ω v)
    {η : ℝ} (hη : 0 < η) :
    ∃ w : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧
      LipschitzOnWith L w (closure Ω) ∧
      TauCeti.IsSemiConcaveOn (max C 0) Ω w ∧
      TauCeti.IsSemiConcaveOn (C + η) Ω w ∧
      (∀ x ∈ closure Ω, |w x - v x| ≤ η) ∧
      (eLpNorm (fun x ↦ ∇ w x - ∇ v x) p (volume.restrict Ω)).toReal ≤ η ∧
      eLpNorm (fun x ↦ ∇ w x - ∇ v x) p (volume.restrict Ω) < ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hΩ.isOpen x₀ hx₀
  obtain ⟨R, hR⟩ := hΩ.isCompact_closure.isBounded.subset_closedBall x₀
  let αseq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hα_pos : ∀ k, 0 < αseq k := fun k ↦ by positivity
  have hα_lt1 : ∀ k, αseq k < 1 := fun k ↦ by
    dsimp only [αseq]; rw [one_div, inv_lt_one_iff₀]; right; linarith
  let Tseq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun k y ↦ (1 - αseq k) • y + αseq k • x₀
  let hseq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun k ↦ Set.indicator (Tseq k ⁻¹' Ω) fun y ↦ v (Tseq k y)
  let ρseq : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ ⟨αseq k * r₀ / 8, αseq k * r₀ / 4, by positivity, by
      have : 0 < αseq k * r₀ := by positivity
      linarith⟩
  let wseq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun k ↦ (ρseq k).normed volume ⋆[lsmul ℝ ℝ, volume] hseq k
  have hh_loc : ∀ k, LocallyIntegrable (hseq k) volume := fun k ↦
    locallyIntegrable_dilated_indicator hΩ hv_lip.continuousOn
  have hw_cd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (wseq k) := fun k ↦
    (ρseq k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρseq k).contDiff_normed (hh_loc k)
  have hconv_ex : ∀ k, ConvolutionExists ((ρseq k).normed volume) (hseq k) (lsmul ℝ ℝ) volume :=
    fun k ↦ (ρseq k).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      (ρseq k).continuous_normed (hh_loc k)
  have hmem_T : ∀ k, ∀ x ∈ closure Ω, ∀ t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (ρseq k).rOut,
      Tseq k (x - t) ∈ Ω := fun k x hx t ht ↦
    dilated_sub_mem_of_mem_closure hΩ hr₀ hball (hα_pos k) (hα_lt1 k) hx
      (ball_subset_ball (by
        dsimp only [ρseq]
        have : 0 < αseq k * r₀ := by positivity
        linarith) ht)
  have hw_lip : ∀ k, LipschitzOnWith L (wseq k) (closure Ω) := fun k ↦ by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    dsimp only [wseq]
    rw [Real.dist_eq, dist_eq_norm, convolution_def, convolution_def,
      ← integral_sub ((hconv_ex k x).integrable) ((hconv_ex k y).integrable)]
    calc ‖∫ t, lsmul ℝ ℝ ((ρseq k).normed volume t) (hseq k (x - t)) -
            lsmul ℝ ℝ ((ρseq k).normed volume t) (hseq k (y - t)) ∂volume‖
        ≤ ∫ t, (ρseq k).normed volume t * ((L : ℝ) * ‖x - y‖) ∂volume := by
          refine norm_integral_le_of_norm_le ((ρseq k).integrable_normed.mul_const _)
            (Eventually.of_forall fun t ↦ ?_)
          by_cases ht : t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (ρseq k).rOut
          · have hTx := hmem_T k x hx t ht
            have hTy := hmem_T k y hy t ht
            have hx_val : hseq k (x - t) = v (Tseq k (x - t)) := Set.indicator_of_mem hTx _
            have hy_val : hseq k (y - t) = v (Tseq k (y - t)) := Set.indicator_of_mem hTy _
            simp only [lsmul_apply, smul_eq_mul, ← mul_sub, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg ((ρseq k).nonneg_normed t)]
            refine mul_le_mul_of_nonneg_left ?_ ((ρseq k).nonneg_normed t)
            rw [hx_val, hy_val, ← Real.dist_eq]
            refine (hv_lip.dist_le_mul _ (subset_closure hTx) _ (subset_closure hTy)).trans ?_
            have hT_sub : Tseq k (x - t) - Tseq k (y - t) = (1 - αseq k) • (x - y) := by
              simp only [Tseq]; module
            rw [dist_eq_norm, hT_sub, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hα_lt1 k).le)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hα_pos k])) L.2
          · have h0 : (ρseq k).normed volume t = 0 :=
              Function.notMem_support.1 (by rwa [(ρseq k).support_normed_eq])
            simp [h0]
      _ = (L : ℝ) * ‖x - y‖ := by
          rw [integral_mul_const, (ρseq k).integral_normed, one_mul]
  have hw_sc_exact : ∀ k, TauCeti.IsSemiConcaveOn ((1 - αseq k) ^ 2 * C) Ω (wseq k) := fun k ↦ by
    rw [TauCeti.isSemiConcaveOn_iff_convexOn hΩ.isOpen hΩ.convex]
    refine ⟨hΩ.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
    set m : EuclideanSpace ℝ (Fin d) := a • x + b • y
    have hm : m ∈ Ω := hΩ.convex hx hy ha hb hab
    have hconv_v := (TauCeti.isSemiConcaveOn_iff_convexOn hΩ.isOpen hΩ.convex).1 hv_sc
    have hnn : 0 ≤ ∫ t, (ρseq k).normed volume t *
        (((1 - αseq k) ^ 2 * C / 2) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖m‖ ^ 2) -
          (a * hseq k (x - t) + b * hseq k (y - t) - hseq k (m - t))) ∂volume := by
      refine integral_nonneg fun t ↦ ?_
      by_cases ht : t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (ρseq k).rOut
      · refine mul_nonneg ((ρseq k).nonneg_normed t) ?_
        have hTx := hmem_T k x (subset_closure hx) t ht
        have hTy := hmem_T k y (subset_closure hy) t ht
        have hTm := hmem_T k m (subset_closure hm) t ht
        have hx_val : hseq k (x - t) = v (Tseq k (x - t)) := Set.indicator_of_mem hTx _
        have hy_val : hseq k (y - t) = v (Tseq k (y - t)) := Set.indicator_of_mem hTy _
        have hm_val : hseq k (m - t) = v (Tseq k (m - t)) := Set.indicator_of_mem hTm _
        have hTm_eq : Tseq k (m - t) = a • Tseq k (x - t) + b • Tseq k (y - t) := by
          calc Tseq k (m - t)
              = (1 - αseq k) • ((a • x + b • y) - (a + b) • t) + (a + b) • (αseq k • x₀) := by
                simp only [m, hab, one_smul, Tseq]
            _ = a • Tseq k (x - t) + b • Tseq k (y - t) := by simp only [Tseq]; module
        have hcv := hconv_v.2 hTx hTy ha hb hab
        simp only [smul_eq_mul] at hcv
        rw [← hTm_eq] at hcv
        have hquad_T : a * ‖Tseq k (x - t)‖ ^ 2 + b * ‖Tseq k (y - t)‖ ^ 2 - ‖Tseq k (m - t)‖ ^ 2 =
            (1 - αseq k) ^ 2 * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖m‖ ^ 2) := by
          rw [hTm_eq, inner_convex_comb_sq_sub _ _ hab, inner_convex_comb_sq_sub x y hab,
            show Tseq k (x - t) - Tseq k (y - t) = (1 - αseq k) • (x - y) by simp [Tseq]; module,
            norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hα_lt1 k).le), mul_pow]
          ring
        rw [hx_val, hy_val, hm_val]
        have hmul_q : (1 - αseq k) ^ 2 * C / 2 * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖m‖ ^ 2) =
            C / 2 * (a * ‖Tseq k (x - t)‖ ^ 2 + b * ‖Tseq k (y - t)‖ ^ 2 -
              ‖Tseq k (m - t)‖ ^ 2) := by
          rw [hquad_T]; ring
        linarith
      · have h0 : (ρseq k).normed volume t = 0 :=
          Function.notMem_support.1 (by rwa [(ρseq k).support_normed_eq])
        simp [h0]
    let Q : ℝ := ((1 - αseq k) ^ 2 * C / 2) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖m‖ ^ 2)
    have hconv_int : ∀ z, Integrable (fun t ↦ (ρseq k).normed volume t * hseq k (z - t)) volume :=
      fun z ↦ by simpa [lsmul_apply, smul_eq_mul] using (hconv_ex k z).integrable
    have hI1 : Integrable (fun t ↦ (ρseq k).normed volume t * Q) volume :=
      (ρseq k).integrable_normed.mul_const Q
    have hI2 : Integrable (fun t ↦ a * ((ρseq k).normed volume t * hseq k (x - t)) +
        b * ((ρseq k).normed volume t * hseq k (y - t)) -
        (ρseq k).normed volume t * hseq k (m - t)) volume :=
      (((hconv_int x).const_mul a).add ((hconv_int y).const_mul b)).sub (hconv_int m)
    have heq_fn : (fun t ↦ (ρseq k).normed volume t *
        (((1 - αseq k) ^ 2 * C / 2) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖m‖ ^ 2) -
          (a * hseq k (x - t) + b * hseq k (y - t) - hseq k (m - t)))) =
        fun t ↦ (ρseq k).normed volume t * Q -
          (a * ((ρseq k).normed volume t * hseq k (x - t)) +
            b * ((ρseq k).normed volume t * hseq k (y - t)) -
            (ρseq k).normed volume t * hseq k (m - t)) := by
      ext t; dsimp only [Q]; ring
    rw [heq_fn, integral_sub hI1 hI2, integral_mul_const, (ρseq k).integral_normed, one_mul] at hnn
    have hI2_eq : ∫ t, (a * ((ρseq k).normed volume t * hseq k (x - t)) +
        b * ((ρseq k).normed volume t * hseq k (y - t)) -
        (ρseq k).normed volume t * hseq k (m - t)) ∂volume =
        a * (∫ t, (ρseq k).normed volume t * hseq k (x - t) ∂volume) +
          b * (∫ t, (ρseq k).normed volume t * hseq k (y - t) ∂volume) -
          (∫ t, (ρseq k).normed volume t * hseq k (m - t) ∂volume) := by
      calc ∫ t, ((a * ((ρseq k).normed volume t * hseq k (x - t)) +
            b * ((ρseq k).normed volume t * hseq k (y - t))) -
            (ρseq k).normed volume t * hseq k (m - t)) ∂volume
          = (∫ t, (a * ((ρseq k).normed volume t * hseq k (x - t)) +
              b * ((ρseq k).normed volume t * hseq k (y - t))) ∂volume) -
            (∫ t, (ρseq k).normed volume t * hseq k (m - t) ∂volume) :=
            integral_sub (((hconv_int x).const_mul a).add ((hconv_int y).const_mul b)) (hconv_int m)
        _ = ((∫ t, a * ((ρseq k).normed volume t * hseq k (x - t)) ∂volume) +
              (∫ t, b * ((ρseq k).normed volume t * hseq k (y - t)) ∂volume)) -
            (∫ t, (ρseq k).normed volume t * hseq k (m - t) ∂volume) := by
            rw [integral_add ((hconv_int x).const_mul a) ((hconv_int y).const_mul b)]
        _ = a * (∫ t, (ρseq k).normed volume t * hseq k (x - t) ∂volume) +
              b * (∫ t, (ρseq k).normed volume t * hseq k (y - t) ∂volume) -
              (∫ t, (ρseq k).normed volume t * hseq k (m - t) ∂volume) := by
            rw [integral_const_mul, integral_const_mul]
    rw [hI2_eq] at hnn
    have hwx : ∫ t, (ρseq k).normed volume t * hseq k (x - t) ∂volume = wseq k x := by
      simp [wseq, convolution_def, lsmul_apply, smul_eq_mul]
    have hwy : ∫ t, (ρseq k).normed volume t * hseq k (y - t) ∂volume = wseq k y := by
      simp [wseq, convolution_def, lsmul_apply, smul_eq_mul]
    have hwm : ∫ t, (ρseq k).normed volume t * hseq k (m - t) ∂volume = wseq k m := by
      simp [wseq, convolution_def, lsmul_apply, smul_eq_mul]
    rw [hwx, hwy, hwm] at hnn
    change ((1 - αseq k) ^ 2 * C / 2) * ‖m‖ ^ 2 - wseq k m ≤
      a * (((1 - αseq k) ^ 2 * C / 2) * ‖x‖ ^ 2 - wseq k x) +
        b * (((1 - αseq k) ^ 2 * C / 2) * ‖y‖ ^ 2 - wseq k y)
    dsimp only [Q] at hnn
    linarith
  have hw_unif_bound : ∀ k, ∀ x ∈ closure Ω,
      |wseq k x - v x| ≤ (L : ℝ) * αseq k * (R + r₀ / 4) := fun k x hx ↦ by
    have hvx : v x = ∫ t, (ρseq k).normed volume t * v x ∂volume := by
      rw [integral_mul_const, (ρseq k).integral_normed, one_mul]
    have hsub_eq : wseq k x - v x =
        ∫ t, (ρseq k).normed volume t * (hseq k (x - t) - v x) ∂volume := by
      have hconv_int : Integrable (fun t ↦ (ρseq k).normed volume t * hseq k (x - t)) volume := by
        simpa [lsmul_apply, smul_eq_mul] using (hconv_ex k x).integrable
      calc wseq k x - v x
          = (∫ t, (ρseq k).normed volume t * hseq k (x - t) ∂volume) -
              (∫ t, (ρseq k).normed volume t * v x ∂volume) := by
            simp [wseq, convolution_def, lsmul_apply, smul_eq_mul, hvx.symm]
        _ = ∫ t, (ρseq k).normed volume t * (hseq k (x - t) - v x) ∂volume := by
            rw [← integral_sub hconv_int ((ρseq k).integrable_normed.mul_const (v x))]
            refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); ring
    rw [← Real.norm_eq_abs, hsub_eq]
    calc ‖∫ t, (ρseq k).normed volume t * (hseq k (x - t) - v x) ∂volume‖
        ≤ ∫ t, (ρseq k).normed volume t * ((L : ℝ) * αseq k * (R + r₀ / 4)) ∂volume := by
          refine norm_integral_le_of_norm_le
            ((ρseq k).integrable_normed.mul_const ((L : ℝ) * αseq k * (R + r₀ / 4)))
            (Eventually.of_forall fun t ↦ ?_)
          by_cases ht : t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (ρseq k).rOut
          · have hTx := hmem_T k x hx t ht
            have hx_val : hseq k (x - t) = v (Tseq k (x - t)) := Set.indicator_of_mem hTx _
            rw [hx_val, Real.norm_eq_abs, abs_mul, abs_of_nonneg ((ρseq k).nonneg_normed t)]
            refine mul_le_mul_of_nonneg_left ?_ ((ρseq k).nonneg_normed t)
            rw [← Real.dist_eq]
            refine (hv_lip.dist_le_mul _ (subset_closure hTx) x hx).trans ?_
            rw [dist_eq_norm, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ L.2
            have hT_sub : Tseq k (x - t) - x = αseq k • (x₀ - x) - (1 - αseq k) • t := by
              simp only [Tseq]; module
            have hxR : ‖x₀ - x‖ ≤ R := by
              simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hR hx
            have ht_lt : ‖t‖ < αseq k * r₀ / 4 := by
              simpa [ρseq, Metric.mem_ball, dist_zero_right] using ht
            have h1α_nn : 0 ≤ 1 - αseq k := sub_nonneg.2 (hα_lt1 k).le
            have h1α_le : 1 - αseq k ≤ 1 := by linarith [hα_pos k]
            calc ‖Tseq k (x - t) - x‖
                = ‖αseq k • (x₀ - x) - (1 - αseq k) • t‖ := by rw [hT_sub]
              _ ≤ ‖αseq k • (x₀ - x)‖ + ‖(1 - αseq k) • t‖ := norm_sub_le _ _
              _ = αseq k * ‖x₀ - x‖ + (1 - αseq k) * ‖t‖ := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg (hα_pos k).le,
                    Real.norm_of_nonneg h1α_nn]
              _ ≤ αseq k * R + 1 * (αseq k * r₀ / 4) :=
                  add_le_add (mul_le_mul_of_nonneg_left hxR (hα_pos k).le)
                    (mul_le_mul h1α_le ht_lt.le (norm_nonneg _) zero_le_one)
              _ = αseq k * (R + r₀ / 4) := by ring
          · have h0 : (ρseq k).normed volume t = 0 :=
              Function.notMem_support.1 (by rwa [(ρseq k).support_normed_eq])
            simp [h0]
      _ = (L : ℝ) * αseq k * (R + r₀ / 4) := by
          rw [integral_mul_const, (ρseq k).integral_normed, one_mul]
  have hα_lim : Tendsto αseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hbound_lim : Tendsto (fun k ↦ (L : ℝ) * αseq k * (R + r₀ / 4)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul hα_lim).mul_const (R + r₀ / 4))
  have hw_unif : TendstoUniformlyOn wseq v atTop (closure Ω) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hbound_lim.eventually (Iio_mem_nhds hε)] with k hk x hx
    rw [Real.dist_eq, abs_sub_comm]
    exact (hw_unif_bound k x hx).trans_lt hk
  have hev_val : ∀ᶠ k in atTop, ∀ x ∈ closure Ω, |wseq k x - v x| ≤ η :=
    (hbound_lim.eventually (Iic_mem_nhds hη)).mono fun k hk x hx ↦
      (hw_unif_bound k x hx).trans hk
  have hw_sc_max : ∀ k, TauCeti.IsSemiConcaveOn (max C 0) Ω (wseq k) := fun k ↦ by
    refine (hw_sc_exact k).mono ?_
    have hsq_nn : 0 ≤ (1 - αseq k) ^ 2 := sq_nonneg _
    have hsq_le1 : (1 - αseq k) ^ 2 ≤ 1 := by nlinarith [hα_pos k, hα_lt1 k]
    by_cases hC0 : 0 ≤ C
    · exact ((mul_le_of_le_one_left hC0 hsq_le1).trans (le_max_left C 0))
    · have hneg : C ≤ 0 := le_of_not_ge hC0
      exact ((mul_nonpos_of_nonneg_of_nonpos hsq_nn hneg).trans (le_max_right C 0))
  have hev_sc : ∀ᶠ k in atTop, TauCeti.IsSemiConcaveOn (C + η) Ω (wseq k) := by
    have hC_lim : Tendsto (fun k ↦ (1 - αseq k) ^ 2 * C) atTop (𝓝 C) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hα_lim).pow 2).mul_const C
    exact (hC_lim.eventually (Iic_mem_nhds (by linarith : C < C + η))).mono fun k hk ↦
      (hw_sc_exact k).mono hk
  have hev_grad : ∀ᶠ k in atTop,
      eLpNorm (fun x ↦ ∇ (wseq k) x - ∇ v x) p (volume.restrict Ω) ≤ ENNReal.ofReal η := by
    have hlim_lp := tendsto_eLpNorm_gradient_of_tendstoUniformlyOn_isSemiConcaveOn
      hΩ hp1 hp_top (hv_sc.mono (le_max_left C 0)) hw_sc_max
      (fun k ↦ (hw_lip k).mono subset_closure) (hw_unif.mono subset_closure)
    exact (hlim_lp.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 hη)))
  obtain ⟨k, hk_sc, hk_val, hk_grad⟩ := (hev_sc.and (hev_val.and hev_grad)).exists
  exact ⟨wseq k, hw_cd k, hw_lip k, hw_sc_max k, hk_sc, hk_val,
    ENNReal.toReal_le_of_le_ofReal hη.le hk_grad,
    hk_grad.trans_lt ENNReal.ofReal_lt_top⟩

private lemma smoothMinEnvelope_fin_two_const {d : ℕ} (g : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    smoothMinEnvelope g (fun _ : Fin 2 ↦ u) x = u x - g 0 := by
  rw [smoothMinEnvelope_def, smoothMin_succ g (by decide : 1 ≤ 1)]
  simp [smoothMin_one, dropLast_def]

/-- **Finite-dimensional structure-preserving approximation (`theo:ConvFiniteApprox`, `main.tex`
lines 1143–1170, `arXiv:2602.07770v2`)**: for any universal `C²(closure Ω)` setting `S`,
positive-part regularization `g`, `L`-Lipschitz (`closure Ω`) and `C`-semiconcave (`Ω`) function
`v`, `p ∈ [1, ∞)`, and `δ > 0`, there exist `ε > 0`, `m`, `n`, and parameters
`θ_m : Fin n → (S m).Θ` such that `paramApproxSeq S (g ε) m n θ_m` is `C¹(closure Ω)`,
`(L + δ)`-Lipschitz on `closure Ω`, `(C + δ)`-semiconcave on `Ω`, and approximates `v` in
`C(closure Ω) + L^p(Ω)` within `δ`. -/
theorem exists_paramApprox_close_preserving {d : ℕ} {C : ℝ} {L : ℝ≥0} {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : ℕ → ParamSetting d Ω} {g : ℝ → ℝ → ℝ}
    (hΩ : IsPaperDomain Ω) (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hS : IsUniversalSettingSeq S) (hg : ∀ ε > 0, IsPositivePartReg ε (g ε))
    (hv_lip : LipschitzOnWith L v (closure Ω)) (hv_sc : TauCeti.IsSemiConcaveOn C Ω v)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε : ℝ) (m n : ℕ) (θ_m : Fin n → (S m).Θ),
      0 < ε ∧ 1 ≤ n ∧
      ContDiffOn ℝ 1 (paramApproxSeq S (g ε) m n θ_m) (closure Ω) ∧
      LipschitzOnWith (L + δ.toNNReal) (paramApproxSeq S (g ε) m n θ_m) (closure Ω) ∧
      TauCeti.IsSemiConcaveOn (C + δ) Ω (paramApproxSeq S (g ε) m n θ_m) ∧
      (⨆ x : ↥(closure Ω), |paramApproxSeq S (g ε) m n θ_m x.1 - v x.1|) +
        (eLpNorm (fun x ↦ ∇ (paramApproxSeq S (g ε) m n θ_m) x - ∇ v x) p
          (volume.restrict Ω)).toReal ≤ δ ∧
      eLpNorm (fun x ↦ ∇ (paramApproxSeq S (g ε) m n θ_m) x - ∇ v x) p
        (volume.restrict Ω) < ⊤ := by
  obtain ⟨w, hw_cd, hw_lip, _, hw_sc, hw_val, hw_grad, hw_grad_lt⟩ :=
    exists_smooth_preserving_approx hΩ hp1 hp_top hv_lip hv_sc (η := δ / 4) (by positivity)
  have hw_c2 : ContDiffOn ℝ 2 w (closure Ω) := (hw_cd.of_le (by simp)).contDiffOn
  obtain ⟨θ₀, ht0, ht1, _, ht2⟩ := hS.exists_tendstoUniformlyOn_c2 hΩ hw_c2
  set ε : ℝ := δ / 12
  have hε : 0 < ε := by positivity
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top
  set M_vol : ℝ := (volume Ω).toReal ^ (1 / p.toReal)
  have hM_vol_nn : 0 ≤ M_vol := Real.rpow_nonneg ENNReal.toReal_nonneg _
  set η_grad : ℝ := (δ / 4) / (M_vol + 1)
  have hη_grad_pos : 0 < η_grad := by positivity
  have hev0 := Metric.tendstoUniformlyOn_iff.1 ht0 (δ / 12) (by positivity)
  have hev1 := Metric.tendstoUniformlyOn_iff.1 ht1 (min (δ / 2) η_grad)
    (lt_min (by positivity) hη_grad_pos)
  have hev2 := Metric.tendstoUniformlyOn_iff.1 ht2 (δ / 4) (by positivity)
  obtain ⟨m, hm0, hm1, hm2⟩ := (hev0.and (hev1.and hev2)).exists
  let u : EuclideanSpace ℝ (Fin d) → ℝ := (S m).ξ (θ₀ m)
  have hu_c2 : ContDiffOn ℝ 2 u (closure Ω) := (S m).contDiffOn_two (θ₀ m)
  let θ_m : Fin 2 → (S m).Θ := fun _ ↦ θ₀ m
  let v_approx : EuclideanSpace ℝ (Fin d) → ℝ := paramApproxSeq S (g ε) m 2 θ_m
  have hv_approx_eq : ∀ x, v_approx x = u x - g ε 0 := fun x ↦ by
    simpa [v_approx, paramApproxSeq_def, θ_m] using smoothMinEnvelope_fin_two_const (g ε) u x
  refine ⟨ε, m, 2, θ_m, hε, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiffOn_one_smoothMinEnvelope (fun _ ↦ hu_c2) (hg ε hε)
  · have hu_diff_lip : LipschitzOnWith (δ / 2).toNNReal (u - w) (closure Ω) := by
      refine hΩ.convex_closure.lipschitzOnWith_of_nnNorm_fderivWithin_le
        ((hu_c2.sub hw_c2).differentiableOn (by norm_num)) fun x hx ↦ ?_
      have hfd_sub : fderivWithin ℝ (u - w) (closure Ω) x =
          fderivWithin ℝ u (closure Ω) x - fderivWithin ℝ w (closure Ω) x :=
        fderivWithin_sub (hΩ.uniqueDiffOn_closure x hx)
          (hu_c2.differentiableOn (by norm_num) x hx) (hw_c2.differentiableOn (by norm_num) x hx)
      have hbd := (hm1 x hx).le
      rw [dist_eq_norm, norm_sub_rev] at hbd
      rw [← NNReal.coe_le_coe, coe_nnNorm, hfd_sub, Real.coe_toNNReal _ (by positivity)]
      exact hbd.trans (min_le_left _ _)
    have hu_lip : LipschitzOnWith (L + (δ / 2).toNNReal) u (closure Ω) := by
      have heq : u = w + (u - w) := by ext x; simp
      rw [heq]
      exact hw_lip.add hu_diff_lip
    have hv_lip_approx : LipschitzOnWith (L + (δ / 2).toNNReal) v_approx (closure Ω) :=
      LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
        rw [hv_approx_eq x, hv_approx_eq y, dist_sub_right]
        exact hu_lip.dist_le_mul x hx y hy
    refine hv_lip_approx.weaken ?_
    exact add_le_add le_rfl (Real.toNNReal_le_toNNReal (by linarith))
  · have hdiff_hess : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 (u - w) x‖ ≤ δ / 4 := fun x hx ↦ by
      have hx_cl := subset_closure hx
      have hnhds := mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure
      have hu_at : ContDiffAt ℝ 2 u x := (hu_c2 x hx_cl).contDiffAt hnhds
      have hw_at : ContDiffAt ℝ 2 w x := (hw_cd.of_le (by simp)).contDiffAt
      have heq_u : iteratedFDeriv ℝ 2 u x = iteratedFDerivWithin ℝ 2 u (closure Ω) x :=
        (iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn_closure hu_at hx_cl).symm
      have heq_w : iteratedFDeriv ℝ 2 w x = iteratedFDerivWithin ℝ 2 w (closure Ω) x :=
        (iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn_closure hw_at hx_cl).symm
      have hsub : iteratedFDeriv ℝ 2 (u - w) x =
          iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 w x :=
        iteratedFDeriv_sub_apply hu_at hw_at
      rw [hsub, heq_u, heq_w]
      have hbd := (hm2 x hx_cl).le
      rwa [dist_eq_norm, norm_sub_rev] at hbd
    have hdiff_sc : TauCeti.IsSemiConcaveOn (δ / 4) Ω (u - w) :=
      TauCeti.isSemiConcaveOn_of_norm_iteratedFDeriv_two_le hΩ.isOpen hΩ.convex
        ((hu_c2.sub hw_c2).mono subset_closure) hdiff_hess
    have hu_sc : TauCeti.IsSemiConcaveOn (C + δ / 4 + δ / 4) Ω u := by
      have heq : u = w + (u - w) := by ext x; simp
      rw [heq]
      exact hw_sc.add hdiff_sc
    have hv_sc_approx : TauCeti.IsSemiConcaveOn (C + δ / 2) Ω v_approx := by
      have heq : v_approx = fun x ↦ (-g ε 0) + u x := by
        ext x; rw [hv_approx_eq x]; ring
      rw [heq]
      exact (hu_sc.const_add (-g ε 0)).mono (by linarith)
    exact hv_sc_approx.mono (by linarith)
  · have : Nonempty ↥(closure Ω) := hΩ.closure_nonempty.to_subtype
    have hg0 : |g ε 0| ≤ ε := by
      simpa [abs_sub_comm] using (hg ε hε).abs_posPart_sub_le 0
    have hsup_le : (⨆ x : ↥(closure Ω), |v_approx x.1 - v x.1|) ≤ δ / 2 := by
      refine ciSup_le fun x ↦ ?_
      have h0 : |u x.1 - w x.1| ≤ δ / 12 := by
        have := (hm0 x.1 x.2).le; rwa [Real.dist_eq, abs_sub_comm] at this
      have h1 := hw_val x.1 x.2
      calc |v_approx x.1 - v x.1|
          = |(u x.1 - w x.1) + (w x.1 - v x.1) - g ε 0| := by rw [hv_approx_eq]; ring_nf
        _ ≤ |(u x.1 - w x.1) + (w x.1 - v x.1)| + |g ε 0| := abs_sub _ _
        _ ≤ |u x.1 - w x.1| + |w x.1 - v x.1| + |g ε 0| := by gcongr; exact abs_add_le _ _
        _ ≤ δ / 12 + δ / 4 + ε := by linarith
        _ ≤ δ / 2 := by simp only [ε]; linarith
    have hgrad_uw_bound : ∀ x ∈ Ω, ‖∇ u x - ∇ w x‖ ≤ η_grad := fun x hx ↦ by
      have hx_cl := subset_closure hx
      have hnhds := mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure
      have hfd_u : fderiv ℝ u x = fderivWithin ℝ u (closure Ω) x :=
        (fderivWithin_of_mem_nhds hnhds).symm
      have hfd_w : fderiv ℝ w x = fderivWithin ℝ w (closure Ω) x :=
        (fderivWithin_of_mem_nhds hnhds).symm
      rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map, hfd_u, hfd_w]
      have hbd := (hm1 x hx_cl).le
      rw [dist_eq_norm, norm_sub_rev] at hbd
      exact hbd.trans (min_le_right _ _)
    have hgrad_uw_lp :
        eLpNorm (fun x ↦ ∇ u x - ∇ w x) p (volume.restrict Ω) ≤ ENNReal.ofReal (δ / 4) := by
      have hmeas : AEStronglyMeasurable (fun x ↦ ∇ u x - ∇ w x) (volume.restrict Ω) :=
        ((TauCeti.measurable_gradient u).sub (TauCeti.measurable_gradient w)).aestronglyMeasurable
      have hae : ∀ᵐ x ∂(volume.restrict Ω), ‖∇ u x - ∇ w x‖ ≤ η_grad :=
        (ae_restrict_mem hΩ.isOpen.measurableSet).mono hgrad_uw_bound
      have h1 := eLpNorm_le_of_ae_bound hmeas hae (p := p)
      have hvol_eq : (volume.restrict Ω Set.univ) ^ p.toReal⁻¹ =
          ENNReal.ofReal M_vol := by
        rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal hΩ.measure_lt_top.ne,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (inv_nonneg.2 hp_pos.le)]
        simp only [M_vol, one_div]
      refine h1.trans ?_
      rw [hvol_eq, ← ENNReal.ofReal_mul hM_vol_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show M_vol * η_grad = (M_vol / (M_vol + 1)) * (δ / 4) by simp only [η_grad]; ring]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    have hgrad_eq : (fun x ↦ ∇ v_approx x - ∇ v x) =
        fun x ↦ (∇ u x - ∇ w x) + (∇ w x - ∇ v x) := by
      ext x
      have hv_grad : ∇ v_approx x = ∇ u x := by
        have heq : v_approx = fun y ↦ u y - g ε 0 := funext hv_approx_eq
        rw [gradient, gradient, heq, fderiv_sub_const]
      rw [hv_grad, sub_add_sub_cancel]
    have htri : eLpNorm (fun x ↦ ∇ v_approx x - ∇ v x) p (volume.restrict Ω) ≤
        eLpNorm (fun x ↦ ∇ u x - ∇ w x) p (volume.restrict Ω) +
          eLpNorm (fun x ↦ ∇ w x - ∇ v x) p (volume.restrict Ω) := by
      rw [hgrad_eq]
      exact eLpNorm_add_le hp1
    have hgrad_uw_real :
        (eLpNorm (fun x ↦ ∇ u x - ∇ w x) p (volume.restrict Ω)).toReal ≤ δ / 4 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hgrad_uw_lp
    have hgrad_real :
        (eLpNorm (fun x ↦ ∇ v_approx x - ∇ v x) p (volume.restrict Ω)).toReal ≤ δ / 2 := by
      have hne1 : eLpNorm (fun x ↦ ∇ u x - ∇ w x) p (volume.restrict Ω) ≠ ⊤ :=
        (hgrad_uw_lp.trans_lt ENNReal.ofReal_lt_top).ne
      have hne2 : eLpNorm (fun x ↦ ∇ w x - ∇ v x) p (volume.restrict Ω) ≠ ⊤ := hw_grad_lt.ne
      have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne1, hne2⟩) htri
      rw [ENNReal.toReal_add hne1 hne2] at hle
      linarith
    linarith
  · have hgrad_uw_bound : ∀ x ∈ Ω, ‖∇ u x - ∇ w x‖ ≤ η_grad := fun x hx ↦ by
      have hx_cl := subset_closure hx
      have hnhds := mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure
      have hfd_u : fderiv ℝ u x = fderivWithin ℝ u (closure Ω) x :=
        (fderivWithin_of_mem_nhds hnhds).symm
      have hfd_w : fderiv ℝ w x = fderivWithin ℝ w (closure Ω) x :=
        (fderivWithin_of_mem_nhds hnhds).symm
      rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map, hfd_u, hfd_w]
      have hbd := (hm1 x hx_cl).le
      rw [dist_eq_norm, norm_sub_rev] at hbd
      exact hbd.trans (min_le_right _ _)
    have hmeas : AEStronglyMeasurable (fun x ↦ ∇ u x - ∇ w x) (volume.restrict Ω) :=
      ((TauCeti.measurable_gradient u).sub (TauCeti.measurable_gradient w)).aestronglyMeasurable
    have hgrad_uw_lt : eLpNorm (fun x ↦ ∇ u x - ∇ w x) p (volume.restrict Ω) < ⊤ :=
      (eLpNorm_le_of_ae_bound hmeas ((ae_restrict_mem hΩ.isOpen.measurableSet).mono
        hgrad_uw_bound)).trans_lt (ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 hp_pos.le)
            (by simpa [Measure.restrict_apply_univ] using hΩ.measure_lt_top.ne))
          ENNReal.ofReal_lt_top)
    have hgrad_eq : (fun x ↦ ∇ v_approx x - ∇ v x) =
        fun x ↦ (∇ u x - ∇ w x) + (∇ w x - ∇ v x) := by
      ext x
      have hv_grad : ∇ v_approx x = ∇ u x := by
        have heq : v_approx = fun y ↦ u y - g ε 0 := funext hv_approx_eq
        rw [gradient, gradient, heq, fderiv_sub_const]
      rw [hv_grad, sub_add_sub_cancel]
    rw [hgrad_eq]
    exact (eLpNorm_add_le hp1).trans_lt (ENNReal.add_lt_top.2 ⟨hgrad_uw_lt, hw_grad_lt⟩)

/-- **Unit-quadratic finite-dimensional structure-preserving approximation (`theo:ConvFiniteApprox`,
`main.tex` lines 1143–1170, `arXiv:2602.07770v2`)**: corresponding statement using
`IsSemiConcaveUnitOn` (`v x - C * ‖x‖ ^ 2` concave). -/
theorem exists_paramApprox_close_preserving_unit {d : ℕ} {C : ℝ} {L : ℝ≥0} {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : ℕ → ParamSetting d Ω} {g : ℝ → ℝ → ℝ}
    (hΩ : IsPaperDomain Ω) (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hS : IsUniversalSettingSeq S) (hg : ∀ ε > 0, IsPositivePartReg ε (g ε))
    (hv_lip : LipschitzOnWith L v (closure Ω)) (hv_sc : IsSemiConcaveUnitOn C Ω v)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε : ℝ) (m n : ℕ) (θ_m : Fin n → (S m).Θ),
      0 < ε ∧ 1 ≤ n ∧
      ContDiffOn ℝ 1 (paramApproxSeq S (g ε) m n θ_m) (closure Ω) ∧
      LipschitzOnWith (L + δ.toNNReal) (paramApproxSeq S (g ε) m n θ_m) (closure Ω) ∧
      IsSemiConcaveUnitOn (C + δ) Ω (paramApproxSeq S (g ε) m n θ_m) ∧
      (⨆ x : ↥(closure Ω), |paramApproxSeq S (g ε) m n θ_m x.1 - v x.1|) +
        (eLpNorm (fun x ↦ ∇ (paramApproxSeq S (g ε) m n θ_m) x - ∇ v x) p
          (volume.restrict Ω)).toReal ≤ δ ∧
      eLpNorm (fun x ↦ ∇ (paramApproxSeq S (g ε) m n θ_m) x - ∇ v x) p
        (volume.restrict Ω) < ⊤ := by
  rw [isSemiConcaveUnitOn_iff_isSemiConcaveOn hΩ.isOpen hΩ.convex] at hv_sc
  obtain ⟨ε, m, n, θ_m, hε, hn, hcd, hlip, hsc, hdist, hlt⟩ :=
    exists_paramApprox_close_preserving hΩ hp1 hp_top hS hg hv_lip hv_sc hδ
  refine ⟨ε, m, n, θ_m, hε, hn, hcd, hlip, ?_, hdist, hlt⟩
  rw [isSemiConcaveUnitOn_iff_isSemiConcaveOn hΩ.isOpen hΩ.convex]
  exact hsc.mono (by linarith)

end SmoothApproxAndTheorem42

end Papers.arxiv_2602_07770
