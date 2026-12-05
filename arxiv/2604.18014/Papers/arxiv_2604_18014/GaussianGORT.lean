module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijun Feng, Yongzhen Xu, Lvzhou Li, Gongde
   Guo, Song Lin, "Exponential quantum space advantage for Shannon entropy estimation in data
   streams", arXiv:2604.18014, https://arxiv.org/abs/2604.18014. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.Communication.Rectangle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2604_18014.Defs
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_18014.GaussianAntiConc

/-!
# Gaussian Orthogonality Lower Bound and GHD Amplification (`arXiv:2604.18014`)

This module proves the deterministic Gaussian Orthogonality (`GORT`) communication lower bound from
Sherstov's Gaussian rectangle anti-concentration theorem, together with majority amplification for
`PublicCoin` protocols solving `ghdRel m` and protocol-measurability closure lemmas:

## Main results

- `gort_protocol_depth_ge`: any deterministic Borel protocol deciding Gaussian orthogonality
  (`gortZ0 n` vs `gortZ1 n`) with Gaussian error at most `1 / 40000000` has depth at least `n / 40`.
- `ghd_publicCoin_amplify`: majority amplification for `PublicCoin` protocols solving `ghdRel m`
  with error `δ < 1 / 2` to error at most `10⁻⁸`.
- `ProtocolMeasurable`: closure of measurable-test protocols under `comap`, `bind`, and `map`,
  yielding measurable leaf rectangles.
-/

public section

namespace Papers.arxiv_2604_18014

open MeasureTheory ProbabilityTheory Real Cslib.Communication InnerProductSpace
open scoped RealInnerProductSpace NNReal ENNReal

/-! ### Gaussian Orthogonality (`GORT`) Corruption Lower Bound -/

/-- The well-conditioned norm shell `{x ∈ ℝⁿ | n / 4 ≤ ‖x‖² ≤ 4n}`. -/
@[expose] def goodNormSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (n : ℝ) / 4 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ 4 * (n : ℝ)}

/-- The "near-orthogonal" region `Z₀` of Gaussian orthogonality (`GORT`). -/
@[expose] def gortZ0 (n : ℕ) : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p | p.1 ∈ goodNormSet n ∧ p.2 ∈ goodNormSet n ∧ |⟪p.1, p.2⟫_ℝ| ≤ Real.sqrt n / 2048}

/-- The "correlated" region `Z₁` of Gaussian orthogonality (`GORT`). -/
@[expose] def gortZ1 (n : ℕ) : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p | p.1 ∈ goodNormSet n ∧ p.2 ∈ goodNormSet n ∧ Real.sqrt n / 16 ≤ |⟪p.1, p.2⟫_ℝ|}

theorem measurableSet_goodNormSet (n : ℕ) : MeasurableSet (goodNormSet n) :=
  (measurableSet_le measurable_const (measurable_norm.pow_const 2)).inter
    (measurableSet_le (measurable_norm.pow_const 2) measurable_const)

theorem measurableSet_gortZ0 (n : ℕ) : MeasurableSet (gortZ0 n) :=
  ((measurableSet_goodNormSet n).preimage measurable_fst).inter
    (((measurableSet_goodNormSet n).preimage measurable_snd).inter
      (measurableSet_le ((continuous_abs.comp (continuous_inner (𝕜 := ℝ))).measurable)
        measurable_const))

theorem measurableSet_gortZ1 (n : ℕ) : MeasurableSet (gortZ1 n) :=
  ((measurableSet_goodNormSet n).preimage measurable_fst).inter
    (((measurableSet_goodNormSet n).preimage measurable_snd).inter
      (measurableSet_le measurable_const
        ((continuous_abs.comp (continuous_inner (𝕜 := ℝ))).measurable)))

theorem disjoint_gortZ0_gortZ1 {n : ℕ} (hn : 0 < n) : Disjoint (gortZ0 n) (gortZ1 n) := by
  rw [Set.disjoint_left]
  intro p h0 h1
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  linarith [h0.2.2, h1.2.2]

private theorem measureReal_goodNormSet_compl_le {n : ℕ} (hn : 1000 ≤ n) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real (goodNormSet n)ᶜ ≤ 1 / 300000 := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ := stdGaussian E
  have hsub : (goodNormSet n)ᶜ ⊆
      {x : E | ‖x‖ ^ 2 ≤ (n : ℝ) / 4} ∪ {x : E | 4 * (n : ℝ) ≤ ‖x‖ ^ 2} := by
    intro x hx
    simp only [goodNormSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hx
    rcases hx with h1 | h2
    · exact Or.inl h1.le
    · exact Or.inr h2.le
  have h1 : γ.real (goodNormSet n)ᶜ ≤ (4 / 5 : ℝ) ^ n + (3 / 5 : ℝ) ^ n := by
    calc γ.real (goodNormSet n)ᶜ
        ≤ γ.real ({x : E | ‖x‖ ^ 2 ≤ (n : ℝ) / 4} ∪ {x : E | 4 * (n : ℝ) ≤ ‖x‖ ^ 2}) :=
          measureReal_mono hsub (measure_ne_top γ _)
      _ ≤ γ.real {x : E | ‖x‖ ^ 2 ≤ (n : ℝ) / 4} + γ.real {x : E | 4 * (n : ℝ) ≤ ‖x‖ ^ 2} :=
          measureReal_union_le _ _
      _ ≤ (4 / 5 : ℝ) ^ n + (3 / 5 : ℝ) ^ n :=
          add_le_add (stdGaussian_norm_sq_le n) (stdGaussian_norm_sq_ge n)
  have h34 : (3 / 5 : ℝ) ^ n ≤ (4 / 5 : ℝ) ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h60 : (4 / 5 : ℝ) ^ n ≤ (4 / 5 : ℝ) ^ 60 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hnum : 2 * (4 / 5 : ℝ) ^ 60 ≤ 1 / 300000 := by norm_num
  linarith

private theorem measureReal_gortZ0_ge {n : ℕ} (hn : 1000 ≤ n) :
    (1 / 100000 : ℝ) ≤
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))).real (gortZ0 n) := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ := stdGaussian E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hcompl := measureReal_goodNormSet_compl_le hn
  have hgood_ge : (1 / 2 : ℝ) ≤ γ.real (goodNormSet n) := by
    have h1 : γ.real (goodNormSet n) + γ.real (goodNormSet n)ᶜ = 1 := by
      rw [measureReal_compl (measurableSet_goodNormSet n)]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one]; ring
    linarith
  have hfiber : ∀ x ∈ goodNormSet n,
      (1 / 20000 : ℝ) ≤ γ.real {y : E | y ∈ goodNormSet n ∧ |⟪x, y⟫_ℝ| ≤ Real.sqrt n / 2048} := by
    intro x hx
    have hnorm_lo : (n : ℝ) / 4 ≤ ‖x‖ ^ 2 := hx.1
    have hnorm_hi : ‖x‖ ^ 2 ≤ 4 * (n : ℝ) := hx.2
    have hnorm_pos : 0 < ‖x‖ := by nlinarith [norm_nonneg x]
    set v : ℝ≥0 := ‖x‖₊ ^ 2
    have hv_coe : (v : ℝ) = ‖x‖ ^ 2 := by simp [v]
    have hv_ne0 : v ≠ 0 := by
      intro h0
      have : (v : ℝ) = 0 := by simp [h0]
      linarith [hv_coe]
    set r : ℝ := Real.sqrt n / 2048
    have hr_pos : 0 < r := by positivity
    have hslab_ge : (1 / 18432 : ℝ) ≤ γ.real {y : E | |⟪x, y⟫_ℝ| ≤ r} := by
      have hpre : {y : E | |⟪x, y⟫_ℝ| ≤ r} = (fun y => ⟪x, y⟫_ℝ) ⁻¹' Set.Icc (-r) r := by
        ext y; simp [abs_le]
      have hmap :
          γ ((fun y => ⟪x, y⟫_ℝ) ⁻¹' Set.Icc (-r) r) = gaussianReal 0 v (Set.Icc (-r) r) := by
        rw [← stdGaussian_map_inner x, Measure.map_apply (by fun_prop) measurableSet_Icc]
      rw [Measure.real, hpre, hmap, gaussianReal_of_var_ne_zero 0 hv_ne0,
        withDensity_apply _ measurableSet_Icc]
      have hpdf_lb : ∀ t ∈ Set.Icc (-r) r,
          ENNReal.ofReal (1 / (18 * Real.sqrt n)) ≤ gaussianPDF 0 v t := by
        intro t ht
        rw [gaussianPDF]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [gaussianPDFReal, sub_zero]
        have hsqrt_le : Real.sqrt (2 * Real.pi * (v : ℝ)) ≤ 6 * Real.sqrt n := by
          have hpi : Real.pi < 4 := Real.pi_lt_four
          have hsq : 2 * Real.pi * (v : ℝ) ≤ (6 * Real.sqrt n) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hn_pos.le, hv_coe]
            nlinarith
          have h1 := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (by positivity)] at h1
        have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
          have ht2 : t ^ 2 ≤ r ^ 2 := by
            have habs : |t| ≤ r := abs_le.mpr ht
            exact sq_le_sq.mpr (by rwa [abs_of_pos hr_pos])
          have hratio : t ^ 2 / (2 * (v : ℝ)) ≤ 1 := by
            rw [div_le_one (by rw [hv_coe]; positivity)]
            have hr2 : r ^ 2 = (n : ℝ) / 2048 ^ 2 := by
              simp only [r, div_pow, Real.sq_sqrt hn_pos.le]
            rw [hv_coe]
            linarith
          have he : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
          calc (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ :=
                one_div_le_one_div_of_le (Real.exp_pos 1) he |>.trans (by rw [one_div])
            _ = Real.exp (-1) := (Real.exp_neg 1).symm
            _ ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
        have hinv_ge : (6 * Real.sqrt n)⁻¹ ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr (by rw [hv_coe]; positivity)) hsqrt_le
        calc 1 / (18 * Real.sqrt n) = (6 * Real.sqrt n)⁻¹ * (1 / 3) := by ring
          _ ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-t ^ 2 / (2 * (v : ℝ))) :=
              mul_le_mul hinv_ge hexp_ge (by positivity) (by positivity)
      have hlint :
          ENNReal.ofReal (1 / 18432) ≤ ∫⁻ t in Set.Icc (-r) r, gaussianPDF 0 v t ∂volume := by
        calc ENNReal.ofReal (1 / 18432)
            = ENNReal.ofReal (1 / (18 * Real.sqrt n)) * ENNReal.ofReal (2 * r) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              simp only [r]
              field_simp [hsqrt_pos.ne']
              norm_num
          _ = ∫⁻ _ in Set.Icc (-r) r, ENNReal.ofReal (1 / (18 * Real.sqrt n)) ∂volume := by
              rw [setLIntegral_const, Real.volume_Icc]
              congr 2; ring
          _ ≤ ∫⁻ t in Set.Icc (-r) r, gaussianPDF 0 v t ∂volume :=
              setLIntegral_mono' measurableSet_Icc hpdf_lb
      have hto := ENNReal.toReal_mono (by
        rw [← withDensity_apply _ measurableSet_Icc, ← gaussianReal_of_var_ne_zero 0 hv_ne0]
        exact measure_ne_top _ _) hlint
      rwa [ENNReal.toReal_ofReal (by norm_num)] at hto
    have hsub :
        {y : E | |⟪x, y⟫_ℝ| ≤ r} ⊆
          {y : E | y ∈ goodNormSet n ∧ |⟪x, y⟫_ℝ| ≤ r} ∪ (goodNormSet n)ᶜ := by
      intro y hy
      by_cases hyG : y ∈ goodNormSet n
      · exact Or.inl ⟨hyG, hy⟩
      · exact Or.inr hyG
    have hunion :
        γ.real {y : E | |⟪x, y⟫_ℝ| ≤ r} ≤
          γ.real {y : E | y ∈ goodNormSet n ∧ |⟪x, y⟫_ℝ| ≤ r} + γ.real (goodNormSet n)ᶜ :=
      (measureReal_mono hsub (measure_ne_top γ _)).trans (measureReal_union_le _ _)
    linarith
  have hprod :
      ENNReal.ofReal (1 / 100000) ≤ (γ.prod γ) (gortZ0 n) := by
    rw [Measure.prod_apply (measurableSet_gortZ0 n)]
    have hlow : ∀ x ∈ goodNormSet n,
        ENNReal.ofReal (1 / 20000) ≤ γ (Prod.mk x ⁻¹' gortZ0 n) := by
      intro x hx
      have hpre : Prod.mk x ⁻¹' gortZ0 n =
          {y : E | y ∈ goodNormSet n ∧ |⟪x, y⟫_ℝ| ≤ Real.sqrt n / 2048} := by
        ext y; simp only [Set.mem_preimage, gortZ0, Set.mem_ofPred_eq, hx, true_and]; rfl
      rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top γ _)]
      exact ENNReal.ofReal_le_ofReal (hfiber x hx)
    calc ENNReal.ofReal (1 / 100000)
        ≤ ENNReal.ofReal (1 / 20000) * ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
      _ ≤ ENNReal.ofReal (1 / 20000) * γ (goodNormSet n) := by
          gcongr
          rw [← ENNReal.ofReal_toReal (measure_ne_top γ _)]
          exact ENNReal.ofReal_le_ofReal hgood_ge
      _ = ∫⁻ _ in goodNormSet n, ENNReal.ofReal (1 / 20000) ∂γ := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in goodNormSet n, γ (Prod.mk x ⁻¹' gortZ0 n) ∂γ :=
          setLIntegral_mono' (measurableSet_goodNormSet n) hlow
      _ ≤ ∫⁻ x, γ (Prod.mk x ⁻¹' gortZ0 n) ∂γ := setLIntegral_le_lintegral _ _
  have hto := ENNReal.toReal_mono (measure_ne_top (γ.prod γ) _) hprod
  rwa [ENNReal.toReal_ofReal (by norm_num)] at hto

private theorem gort_rect_corruption {n : ℕ} (hn : 100 ≤ n)
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
    (1 / 100 : ℝ) * (γ.prod γ).real ((A ×ˢ B) ∩ gortZ0 n) ≤
      (γ.prod γ).real ((A ×ˢ B) ∩ gortZ1 n) + Real.exp (-(n : ℝ) / 20) := by
  intro γ
  let A' := A ∩ goodNormSet n
  let B' := B ∩ goodNormSet n
  have hA' : MeasurableSet A' := hA.inter (measurableSet_goodNormSet n)
  have hB' : MeasurableSet B' := hB.inter (measurableSet_goodNormSet n)
  have hZ0_sub : (A ×ˢ B) ∩ gortZ0 n ⊆ A' ×ˢ B' := by
    rintro ⟨x, y⟩ ⟨⟨hxA, hyB⟩, ⟨hxG, hyG, _⟩⟩
    exact ⟨⟨hxA, hxG⟩, ⟨hyB, hyG⟩⟩
  have hZ0_le : (γ.prod γ).real ((A ×ˢ B) ∩ gortZ0 n) ≤ γ.real A' * γ.real B' := by
    calc (γ.prod γ).real ((A ×ˢ B) ∩ gortZ0 n)
        ≤ (γ.prod γ).real (A' ×ˢ B') := measureReal_mono hZ0_sub (measure_ne_top _ _)
      _ = γ.real A' * γ.real B' := by
          rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]; rfl
  by_cases hbig : Real.exp (-(n : ℝ) / 20) ≤ γ.real A' ∧ Real.exp (-(n : ℝ) / 20) ≤ γ.real B'
  · have hac := sherstov_gaussian_rect_anticonc hn hA' hB' hbig.1 hbig.2
    have hZ1_eq : (A ×ˢ B) ∩ gortZ1 n =
        {p | p.1 ∈ A' ∧ p.2 ∈ B' ∧ Real.sqrt n / 16 ≤ |⟪p.1, p.2⟫_ℝ|} := by
      ext ⟨x, y⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, gortZ1, Set.mem_ofPred_eq, A', B']
      tauto
    rw [hZ1_eq]
    have hexp_nn : 0 ≤ Real.exp (-(n : ℝ) / 20) := (Real.exp_pos _).le
    nlinarith
  · rw [not_and_or, not_le, not_le] at hbig
    have hprod_le : γ.real A' * γ.real B' ≤ Real.exp (-(n : ℝ) / 20) := by
      have hA1 : γ.real A' ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
      have hB1 : γ.real B' ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
      rcases hbig with h1 | h2
      · calc γ.real A' * γ.real B' ≤ γ.real A' * 1 := by gcongr
          _ ≤ Real.exp (-(n : ℝ) / 20) := by linarith
      · calc γ.real A' * γ.real B' ≤ 1 * γ.real B' := by gcongr
          _ ≤ Real.exp (-(n : ℝ) / 20) := by linarith
    have hZ0_nn : 0 ≤ (γ.prod γ).real ((A ×ˢ B) ∩ gortZ0 n) := measureReal_nonneg
    have hZ1_nn : 0 ≤ (γ.prod γ).real ((A ×ˢ B) ∩ gortZ1 n) := measureReal_nonneg
    linarith

/-- **Gaussian Orthogonality (`GORT`) deterministic protocol lower bound**: any deterministic
communication protocol on `EuclideanSpace ℝ (Fin n)` with measurable leaf rectangles and Gaussian
error at most `1 / 40000000` on `gortZ0 n ∪ gortZ1 n` has depth at least `n / 40`. -/
theorem gort_protocol_depth_ge {n : ℕ} (hn : 1000 ≤ n)
    (P : Protocol (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) Bool)
    (hmeas : ∀ i : Fin P.leafCount,
      MeasurableSet (P.leafAlice i) ∧ MeasurableSet (P.leafBob i))
    (herr :
      let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
      (γ.prod γ).real {p | p ∈ gortZ0 n ∧ P.run p.1 p.2 = true} +
        (γ.prod γ).real {p | p ∈ gortZ1 n ∧ P.run p.1 p.2 = false} ≤ 1 / 40000000) :
    n / 40 ≤ P.depth := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ := stdGaussian E
  let μ := γ.prod γ
  let F : Finset (Fin P.leafCount) := Finset.univ.filter fun i => P.leafOutput i = false
  let rect : Fin P.leafCount → Set (E × E) := fun i => P.leafAlice i ×ˢ P.leafBob i
  have hrect_meas : ∀ i, MeasurableSet (rect i) := fun i => (hmeas i).1.prod (hmeas i).2
  have hrect_disj : Pairwise fun i j : Fin P.leafCount => Disjoint (rect i) (rect j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
    have hi : P.leaf x y = i := Protocol.leaf_eq_iff.mpr ⟨hx1, hy1⟩
    have hj : P.leaf x y = j := Protocol.leaf_eq_iff.mpr ⟨hx2, hy2⟩
    exact hij (hi.symm.trans hj)
  have hfalse_eq :
      {p : E × E | P.run p.1 p.2 = false} = ⋃ i ∈ F, rect i := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, F, Finset.mem_filter, Finset.mem_univ, true_and,
      rect, Set.mem_prod]
    constructor
    · intro h
      refine ⟨P.leaf x y, ?_, P.mem_leafAlice_leaf, P.mem_leafBob_leaf⟩
      rw [← Protocol.run_eq_leafOutput_leaf, h]
    · rintro ⟨i, hout, hx, hy⟩
      rw [Protocol.run_eq_leafOutput hx hy, hout]
  have hsum_meas : ∀ (Z : Set (E × E)), MeasurableSet Z →
      μ.real {p | p ∈ Z ∧ P.run p.1 p.2 = false} = ∑ i ∈ F, μ.real (rect i ∩ Z) := by
    intro Z hZ
    have heq : {p : E × E | p ∈ Z ∧ P.run p.1 p.2 = false} = ⋃ i ∈ F, (rect i ∩ Z) := by
      ext p
      have h1 : P.run p.1 p.2 = false ↔ p ∈ ⋃ i ∈ F, rect i := by
        rw [← hfalse_eq]; rfl
      simp only [Set.mem_ofPred_eq, h1, Set.mem_iUnion, Set.mem_inter_iff]
      tauto
    rw [heq, Measure.real, measure_biUnion_finset
      (fun i _ j _ hij => (hrect_disj hij).mono Set.inter_subset_left Set.inter_subset_left)
      (fun i _ => (hrect_meas i).inter hZ),
      ENNReal.toReal_sum (fun i _ => measure_ne_top μ _)]
    rfl
  have hZ0_false_ge :
      (1 / 100000 : ℝ) - 1 / 40000000 ≤ μ.real {p | p ∈ gortZ0 n ∧ P.run p.1 p.2 = false} := by
    have hZ0_split :
        gortZ0 n ⊆ {p | p ∈ gortZ0 n ∧ P.run p.1 p.2 = false} ∪
          {p | p ∈ gortZ0 n ∧ P.run p.1 p.2 = true} := by
      intro p hp
      cases h : P.run p.1 p.2
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    have hunion :
        μ.real (gortZ0 n) ≤
          μ.real {p | p ∈ gortZ0 n ∧ P.run p.1 p.2 = false} +
            μ.real {p | p ∈ gortZ0 n ∧ P.run p.1 p.2 = true} :=
      (measureReal_mono hZ0_split (measure_ne_top μ _)).trans (measureReal_union_le _ _)
    have hZ0_ge := measureReal_gortZ0_ge hn
    have h1_nn : 0 ≤ μ.real {p | p ∈ gortZ1 n ∧ P.run p.1 p.2 = false} := measureReal_nonneg
    linarith
  have hcor_sum :
      (1 / 100 : ℝ) * ∑ i ∈ F, μ.real (rect i ∩ gortZ0 n) ≤
        (∑ i ∈ F, μ.real (rect i ∩ gortZ1 n)) + (F.card : ℝ) * Real.exp (-(n : ℝ) / 20) := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => gort_rect_corruption (by omega) (hmeas i).1 (hmeas i).2
  rw [← hsum_meas (gortZ0 n) (measurableSet_gortZ0 n),
    ← hsum_meas (gortZ1 n) (measurableSet_gortZ1 n)] at hcor_sum
  have hF_le : (F.card : ℝ) ≤ (2 : ℝ) ^ P.depth := by
    have h1 : F.card ≤ P.leafCount := by
      calc F.card ≤ (Finset.univ : Finset (Fin P.leafCount)).card := Finset.card_filter_le _ _
        _ = P.leafCount := by simp
    have h2 : F.card ≤ 2 ^ P.depth := h1.trans P.leafCount_le_two_pow_depth
    exact_mod_cast h2
  have hZ0_true_nn : 0 ≤ μ.real {p | p ∈ gortZ0 n ∧ P.run p.1 p.2 = true} := measureReal_nonneg
  have hbound : (1 / 40000000 : ℝ) ≤ (2 : ℝ) ^ P.depth * Real.exp (-(n : ℝ) / 20) := by
    have hF_exp : (F.card : ℝ) * Real.exp (-(n : ℝ) / 20) ≤
        (2 : ℝ) ^ P.depth * Real.exp (-(n : ℝ) / 20) :=
      mul_le_mul_of_nonneg_right hF_le (Real.exp_pos _).le
    linarith
  by_contra hlt
  push Not at hlt
  set q : ℕ := n / 40
  have hq25 : 25 ≤ q := by omega
  have h2le : (2 : ℝ) ^ P.depth ≤ (2 : ℝ) ^ q :=
    pow_le_pow_right₀ (by norm_num) hlt.le
  have hexp_ge : (7 : ℝ) ^ q ≤ Real.exp ((n : ℝ) / 20) := by
    have h2q : (2 : ℝ) * (q : ℝ) ≤ (n : ℝ) / 20 := by
      have : 40 * q ≤ n := by omega
      have : (40 : ℝ) * (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have he1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he2 : (7 : ℝ) ≤ Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; nlinarith
    calc (7 : ℝ) ^ q ≤ (Real.exp 2) ^ q := pow_le_pow_left₀ (by norm_num) he2 q
      _ = Real.exp ((q : ℝ) * 2) := (Real.exp_nat_mul 2 q).symm
      _ ≤ Real.exp ((n : ℝ) / 20) := Real.exp_le_exp.mpr (by linarith)
  have hrat : (40000000 : ℝ) < (7 / 2 : ℝ) ^ q := by
    calc (40000000 : ℝ) < (7 / 2 : ℝ) ^ 15 := by norm_num
      _ ≤ (7 / 2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
  have hcontra : (2 : ℝ) ^ P.depth * Real.exp (-(n : ℝ) / 20) < 1 / 40000000 := by
    rw [show -(n : ℝ) / 20 = -((n : ℝ) / 20) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_lt_iff₀ (Real.exp_pos _)]
    have h1 : (40000000 : ℝ) * (2 : ℝ) ^ q < (7 : ℝ) ^ q := by
      rw [div_pow, lt_div_iff₀ (by positivity)] at hrat
      linarith
    nlinarith
  linarith

/-! ### Majority Amplification for `PublicCoin` Protocols Solving `ghdRel m` -/

/-- Number of pairs `r(δ)` for majority amplification of a `δ`-error (`δ < 1 / 2`) GHD protocol
to error at most `10⁻⁸`. -/
noncomputable def ghdAmpPairs (δ : ℝ) : ℕ :=
  if δ ≤ 0 then 1
  else max 1 (Nat.ceil (Real.log (10 ^ 8 : ℝ) / Real.log (1 / (4 * δ * (1 - δ)))))

theorem ghdAmpPairs_pos (δ : ℝ) : 0 < ghdAmpPairs δ := by
  unfold ghdAmpPairs
  split_ifs
  · exact Nat.zero_lt_one
  · exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

private theorem ghd_amp_pow_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    (4 * δ * (1 - δ)) ^ ghdAmpPairs δ ≤ 1 / (10 ^ 8 : ℝ) := by
  unfold ghdAmpPairs
  split_ifs with h0
  · have hδeq : δ = 0 := le_antisymm h0 hδ0
    subst hδeq; norm_num
  · push Not at h0
    set p : ℝ := 4 * δ * (1 - δ)
    have hp0 : 0 < p := by nlinarith
    have hp1 : p < 1 := by
      have : (1 - 2 * δ) ^ 2 > 0 := sq_pos_of_pos (by linarith)
      nlinarith
    have hinv1 : 1 < 1 / p := (one_lt_div hp0).mpr hp1
    have hlog_pos : 0 < Real.log (1 / p) := Real.log_pos hinv1
    set r : ℕ := max 1 (Nat.ceil (Real.log (10 ^ 8 : ℝ) / Real.log (1 / p)))
    have hr_ge : Real.log (10 ^ 8 : ℝ) / Real.log (1 / p) ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have h1 : Real.log (10 ^ 8 : ℝ) ≤ (r : ℝ) * Real.log (1 / p) :=
      (div_le_iff₀ hlog_pos).mp hr_ge
    have h2 : (r : ℝ) * Real.log p ≤ Real.log (1 / (10 ^ 8 : ℝ)) := by
      have hl1 : Real.log (1 / p) = -Real.log p := by simp [Real.log_inv]
      have hl2 : Real.log (1 / (10 ^ 8 : ℝ)) = -Real.log (10 ^ 8 : ℝ) := by simp [Real.log_inv]
      rw [hl1] at h1; rw [hl2]; linarith
    calc p ^ r = Real.exp ((r : ℝ) * Real.log p) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hp0, mul_comm]
      _ ≤ Real.exp (Real.log (1 / (10 ^ 8 : ℝ))) := Real.exp_le_exp.mpr h2
      _ = 1 / (10 ^ 8 : ℝ) := Real.exp_log (by positivity)

/-- **Majority amplification for `ghdRel m`**: any `PublicCoin` protocol solving `ghdRel m` with
error `δ < 1 / 2` and depth `≤ d` amplifies to a `PublicCoin` protocol solving `ghdRel m` with
error `≤ 10⁻⁸` and depth `≤ 2 * ghdAmpPairs δ * d`. -/
theorem ghd_publicCoin_amplify {m d : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (μ : PublicCoin (Cslib.BitString m) (Cslib.BitString m) Bool)
    (hsol : μ.Solves δ (ghdRel m) Set.univ Set.univ) (hdepth : μ.depth ≤ (d : ℕ∞)) :
    ∃ μ' : PublicCoin (Cslib.BitString m) (Cslib.BitString m) Bool,
      μ'.Solves (1 / (10 ^ 8 : ℝ)) (ghdRel m) Set.univ Set.univ ∧
        μ'.depth ≤ ((2 * ghdAmpPairs δ * d : ℕ) : ℕ∞) := by
  classical
  set r : ℕ := ghdAmpPairs δ
  let maj : (Fin (2 * r) → Bool) → Bool := fun bs =>
    decide (r ≤ (Finset.univ.filter fun i : Fin (2 * r) => bs i = true).card)
  let combine : (Fin (2 * r) → Protocol (Cslib.BitString m) (Cslib.BitString m) Bool) →
      Protocol (Cslib.BitString m) (Cslib.BitString m) Bool := fun ps =>
    Protocol.runAll ps maj
  let μ' : PublicCoin (Cslib.BitString m) (Cslib.BitString m) Bool :=
    (Cslib.Probability.PMF.iid μ (2 * r)).map combine
  refine ⟨μ', ?_, ?_⟩
  · intro x _ y _
    by_cases hnear : ghdNear m x y
    · by_cases hfar : ghdFar m x y
      · have h1 : μ.errorProb (ghdRel m) x y = 1 := by
          unfold PublicCoin.errorProb Cslib.Probability.PMF.errorProb
          have hall : {p : Protocol (Cslib.BitString m) (Cslib.BitString m) Bool |
              ¬ ghdRel m x y (p.run x y)} = Set.univ := by
            ext p
            simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, ghdRel_iff, not_and]
            intro h1 h2
            have hf := h1 hnear
            have ht := h2 hfar
            rw [hf] at ht
            exact Bool.false_ne_true ht
          rw [hall, PMF.toOuterMeasure_apply, Set.indicator_univ, μ.tsum_coe, ENNReal.toReal_one]
        have := hsol x (Set.mem_univ _) y (Set.mem_univ _)
        linarith
      · let bad : Protocol (Cslib.BitString m) (Cslib.BitString m) Bool → Bool :=
          fun p => p.run x y
        have hq : ((μ.map bad) true).toReal ≤ δ := by
          have hpre : bad ⁻¹' {true} = {p | ¬ ghdRel m x y (p.run x y)} := by
            ext p
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, ghdRel_iff, bad]
            cases p.run x y <;> simp [hnear, hfar]
          have h1 : (μ.map bad) true = μ.toOuterMeasure {p | ¬ ghdRel m x y (p.run x y)} := by
            rw [← hpre, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton]
          rw [h1]
          exact hsol x (Set.mem_univ _) y (Set.mem_univ _)
        have hiid := Cslib.Probability.PMF.iid_card_ge_le hq hδ1.le r
        rw [Cslib.Probability.PMF.iid_map, PMF.toOuterMeasure_map_apply] at hiid
        unfold PublicCoin.errorProb Cslib.Probability.PMF.errorProb
        rw [PMF.toOuterMeasure_map_apply]
        refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (PMF.toOuterMeasure_mono _ ?_)).trans (hiid.trans (ghd_amp_pow_le hδ0 hδ1))
        rintro ps ⟨hps, _⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, combine, Protocol.run_runAll,
          ghdRel_iff] at hps
        have htrue : maj (fun i => (ps i).run x y) = true := by
          cases h : maj (fun i => (ps i).run x y)
          · exfalso; exact hps ⟨fun _ => h, fun hf => absurd hf hfar⟩
          · rfl
        simp only [maj, decide_eq_true_eq] at htrue
        exact htrue
    · by_cases hfar : ghdFar m x y
      · let bad : Protocol (Cslib.BitString m) (Cslib.BitString m) Bool → Bool :=
          fun p => !(p.run x y)
        have hq : ((μ.map bad) true).toReal ≤ δ := by
          have hpre : bad ⁻¹' {true} = {p | ¬ ghdRel m x y (p.run x y)} := by
            ext p
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, ghdRel_iff, bad]
            cases p.run x y <;> simp [hnear, hfar]
          have h1 : (μ.map bad) true = μ.toOuterMeasure {p | ¬ ghdRel m x y (p.run x y)} := by
            rw [← hpre, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton]
          rw [h1]
          exact hsol x (Set.mem_univ _) y (Set.mem_univ _)
        have hiid := Cslib.Probability.PMF.iid_card_ge_le hq hδ1.le r
        rw [Cslib.Probability.PMF.iid_map, PMF.toOuterMeasure_map_apply] at hiid
        unfold PublicCoin.errorProb Cslib.Probability.PMF.errorProb
        rw [PMF.toOuterMeasure_map_apply]
        refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (PMF.toOuterMeasure_mono _ ?_)).trans (hiid.trans (ghd_amp_pow_le hδ0 hδ1))
        rintro ps ⟨hps, _⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, combine, Protocol.run_runAll,
          ghdRel_iff] at hps
        have hfalse : maj (fun i => (ps i).run x y) = false := by
          cases h : maj (fun i => (ps i).run x y)
          · rfl
          · exfalso; exact hps ⟨fun hn => absurd hn hnear, fun _ => h⟩
        simp only [maj, decide_eq_false_iff_not, not_le] at hfalse
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (2 * r)))) (fun i => (ps i).run x y = true)
        rw [Finset.card_univ, Fintype.card_fin] at hsum
        have hcompl :
            (Finset.univ.filter fun i : Fin (2 * r) => ¬ (ps i).run x y = true) =
              (Finset.univ.filter fun i : Fin (2 * r) => bad (ps i) = true) := by
          ext i; simp [bad]
        rw [hcompl] at hsum
        change r ≤ (Finset.univ.filter fun i : Fin (2 * r) => bad (ps i) = true).card
        omega
      · have h0 : μ'.errorProb (ghdRel m) x y = 0 := by
          unfold PublicCoin.errorProb Cslib.Probability.PMF.errorProb
          have hemp : {p : Protocol (Cslib.BitString m) (Cslib.BitString m) Bool |
              ¬ ghdRel m x y (p.run x y)} = ∅ := by
            ext p; simp [ghdRel_iff, hnear, hfar]
          simp only [hemp, measure_empty, ENNReal.toReal_zero]
        rw [h0]; positivity
  · rw [PublicCoin.depth_le_iff]
    intro q hq
    rw [PMF.mem_support_map_iff] at hq
    rcases hq with ⟨ps, hps_supp, rfl⟩
    have hps_each : ∀ i : Fin (2 * r), (ps i).depth ≤ d := by
      intro i
      have hi : ps i ∈ μ.support := (Cslib.Probability.PMF.mem_support_iid_iff μ ps).mp hps_supp i
      exact Nat.cast_le.mp ((PublicCoin.depth_le_iff.mp hdepth) (ps i) hi)
    exact_mod_cast Protocol.depth_runAll_le hps_each

/-! ### Measurable Communication Protocols -/

/-- Predicate that every internal node of a protocol on `E × E` makes a measurable binary test. -/
def ProtocolMeasurable {E Z : Type*} [MeasurableSpace E] : Protocol E E Z → Prop
  | .output _ => True
  | .alice send p₀ p₁ =>
      MeasurableSet {x : E | send x = true} ∧ ProtocolMeasurable p₀ ∧ ProtocolMeasurable p₁
  | .bob send p₀ p₁ =>
      MeasurableSet {y : E | send y = true} ∧ ProtocolMeasurable p₀ ∧ ProtocolMeasurable p₁

theorem ProtocolMeasurable.leaf_measurable {E Z : Type*} [MeasurableSpace E] :
    ∀ {P : Protocol E E Z}, ProtocolMeasurable P →
      ∀ i : Fin P.leafCount, MeasurableSet (P.leafAlice i) ∧ MeasurableSet (P.leafBob i)
  | .output _, _, i => by
    simp [Protocol.leafAlice_output, Protocol.leafBob_output]
  | .alice send p₀ p₁, ⟨hs, h0, h1⟩, i => by
    have hsf : MeasurableSet {x : E | send x = false} := by
      have : {x : E | send x = false} = {x : E | send x = true}ᶜ := by
        ext x; cases send x <;> simp
      rw [this]; exact hs.compl
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Protocol.leafAlice_alice_castAdd, Protocol.leafBob_alice_castAdd]
      exact ⟨hsf.inter (h0.leaf_measurable j).1, (h0.leaf_measurable j).2⟩
    · rw [Protocol.leafAlice_alice_natAdd, Protocol.leafBob_alice_natAdd]
      exact ⟨hs.inter (h1.leaf_measurable j).1, (h1.leaf_measurable j).2⟩
  | .bob send p₀ p₁, ⟨hs, h0, h1⟩, i => by
    have hsf : MeasurableSet {y : E | send y = false} := by
      have : {y : E | send y = false} = {y : E | send y = true}ᶜ := by
        ext y; cases send y <;> simp
      rw [this]; exact hs.compl
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Protocol.leafAlice_bob_castAdd, Protocol.leafBob_bob_castAdd]
      exact ⟨(h0.leaf_measurable j).1, hsf.inter (h0.leaf_measurable j).2⟩
    · rw [Protocol.leafAlice_bob_natAdd, Protocol.leafBob_bob_natAdd]
      exact ⟨(h1.leaf_measurable j).1, hs.inter (h1.leaf_measurable j).2⟩

theorem ProtocolMeasurable.comap {E X Y Z : Type*} [MeasurableSpace E]
    {f : E → X} {g : E → Y}
    (hf : ∀ s : Set X, MeasurableSet (f ⁻¹' s))
    (hg : ∀ s : Set Y, MeasurableSet (g ⁻¹' s)) :
    ∀ P : Protocol X Y Z, ProtocolMeasurable (P.comap f g)
  | .output _ => trivial
  | .alice send p₀ p₁ =>
      ⟨hf {x | send x = true}, ProtocolMeasurable.comap hf hg p₀,
        ProtocolMeasurable.comap hf hg p₁⟩
  | .bob send p₀ p₁ =>
      ⟨hg {y | send y = true}, ProtocolMeasurable.comap hf hg p₀,
        ProtocolMeasurable.comap hf hg p₁⟩

theorem ProtocolMeasurable.bind {E Z Z' : Type*} [MeasurableSpace E] :
    ∀ {P : Protocol E E Z} {Q : Z → Protocol E E Z'},
      ProtocolMeasurable P → (∀ z, ProtocolMeasurable (Q z)) →
      ProtocolMeasurable (P.bind Q)
  | .output z, _, _, hQ => hQ z
  | .alice _ _ _, _, ⟨hs, h0, h1⟩, hQ =>
      ⟨hs, h0.bind hQ, h1.bind hQ⟩
  | .bob _ _ _, _, ⟨hs, h0, h1⟩, hQ =>
      ⟨hs, h0.bind hQ, h1.bind hQ⟩

theorem ProtocolMeasurable.map {E Z Z' : Type*} [MeasurableSpace E]
    {P : Protocol E E Z} (hP : ProtocolMeasurable P) (g : Z → Z') :
    ProtocolMeasurable (P.map g) := by
  rw [Protocol.map_eq_bind]
  exact hP.bind fun _ => trivial

end Papers.arxiv_2604_18014
