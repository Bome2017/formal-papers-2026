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

public import CslibFrontier.Computability.Communication.Randomized
public import Papers.arxiv_2604_18014.Defs
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Sheppard
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_18014.GaussianGORT

/-!
# Unconditional `Ω(m)` Gap Hamming Distance Lower Bound (`arXiv:2604.18014`)

This module completes the unconditional Chakrabarti–Regev (2012) / Sherstov (2012) `Ω(m)`
public-coin randomized communication lower bound for the Gap Hamming Distance promise problem
`ghdRel m` under standard Lean axioms, reducing Gaussian orthogonality (`GaussianGORT.lean`) to
`ghdRel m` via random hyperplane rounding and padding:

## Main results

- `ghd_publicCoin_depth_lower_bound`: for any `0 ≤ δ < 1 / 2`, there exist `c > 0` and `m₀` such
  that every public-coin protocol solving `ghdRel m` (`m ≥ m₀`) with error at most `δ` has depth
  at least `c * m`.
-/

public section

namespace Papers.arxiv_2604_18014

open MeasureTheory ProbabilityTheory Real Cslib.Communication InnerProductSpace
open scoped RealInnerProductSpace NNReal ENNReal

/-! ### Random Hyperplane Rounding & Padding Reduction (`GORT → GHD`) -/

private def padAlice {N m : ℕ} (a : Cslib.BitString N) : Cslib.BitString m :=
  fun j => if h : j.val < N then a ⟨j.val, h⟩ else false

private def padBob {N m : ℕ} (k : ℕ) (b : Cslib.BitString N) : Cslib.BitString m :=
  fun j => if h : j.val < N then b ⟨j.val, h⟩ else decide (j.val < N + k)

private theorem hammingDist_padAlice_padBob {N m k : ℕ} (hk : N + k ≤ m)
    (a b : Cslib.BitString N) :
    hammingDist (padAlice (m := m) a) (padBob (m := m) k b) = hammingDist a b + k := by
  classical
  simp only [hammingDist]
  let sLo : Finset (Fin m) := Finset.univ.filter fun j : Fin m => j.val < N
  let sHi : Finset (Fin m) := Finset.univ.filter fun j : Fin m => ¬ (j.val < N)
  have hpart :
      (Finset.univ.filter fun j : Fin m => padAlice (m := m) a j ≠ padBob (m := m) k b j) =
      (sLo.filter fun j => padAlice (m := m) a j ≠ padBob (m := m) k b j) ∪
      (sHi.filter fun j => padAlice (m := m) a j ≠ padBob (m := m) k b j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, sLo, sHi]
    tauto
  have hdisj : Disjoint
      (sLo.filter fun j => padAlice (m := m) a j ≠ padBob (m := m) k b j)
      (sHi.filter fun j => padAlice (m := m) a j ≠ padBob (m := m) k b j) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj1).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj2).1).2
    exact h2 h1
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun (j : Fin m) hj =>
      ⟨j.val, (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2⟩) ?_ ?_ ?_
    · intro j hj
      have hlt : j.val < N := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have hne := (Finset.mem_filter.mp hj).2
      simp only [padAlice, padBob, hlt, ↓reduceDIte] at hne
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext (congrArg (Fin.val (n := N)) h)
    · intro i hi
      have hne := (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.val, by omega⟩, ?_, Fin.ext rfl⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, i.isLt⟩, ?_⟩
      simpa [padAlice, padBob, i.isLt] using hne
  · rw [← Fintype.card_fin k, ← Finset.card_univ]
    refine Finset.card_bij (fun (j : Fin m) hj =>
      ⟨j.val - N, by
        have h2 := (Finset.mem_filter.mp hj).2
        have hge : ¬ j.val < N := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        simp [padAlice, padBob, hge] at h2
        omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ h
      have hge1 : ¬ j₁.val < N := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₁).1).2
      have hge2 : ¬ j₂.val < N := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₂).1).2
      have hv := congrArg (Fin.val (n := k)) h
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro i _
      refine ⟨⟨N + i.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      have hge : ¬ (N + i.val < N) := by omega
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, hge⟩, ?_⟩
      simp [padAlice, padBob, hge]

private noncomputable def hSign {n N : ℕ} (G : Fin N → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) : Cslib.BitString N :=
  fun j => decide (0 ≤ ⟪u, G j⟫_ℝ)

private theorem angle_div_pi_bounds {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    let ρ := ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)
    let q := InnerProductGeometry.angle x y / Real.pi
    |ρ| / Real.pi ≤ |q - 1 / 2| ∧ |q - 1 / 2| ≤ |ρ| / 2 := by
  intro ρ q
  have hangle : InnerProductGeometry.angle x y = Real.arccos ρ := rfl
  have hsub : q - 1 / 2 = -Real.arcsin ρ / Real.pi := by
    simp only [q, hangle, Real.arccos_eq_pi_div_two_sub_arcsin]
    field_simp [Real.pi_ne_zero]
    ring
  have habs_q : |q - 1 / 2| = |Real.arcsin ρ| / Real.pi := by
    rw [hsub, abs_div, abs_neg, abs_of_pos Real.pi_pos]
  have hρ_le : |ρ| ≤ 1 := by
    rw [abs_div, abs_of_pos (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)),
      div_le_one (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))]
    exact abs_real_inner_le_norm x y
  have hsin_arcsin : Real.sin (Real.arcsin ρ) = ρ :=
    Real.sin_arcsin (neg_le_of_abs_le hρ_le) (le_of_abs_le hρ_le)
  rw [habs_q]
  constructor
  · refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
    calc |ρ| = |Real.sin (Real.arcsin ρ)| := by rw [hsin_arcsin]
      _ ≤ |Real.arcsin ρ| := Real.abs_sin_le_abs
  · have hmul := Real.mul_le_sin (abs_nonneg (Real.arcsin ρ))
      (abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin ρ, Real.arcsin_le_pi_div_two ρ⟩)
    have hsin_abs : Real.sin |Real.arcsin ρ| = |ρ| := by
      rcases le_total 0 (Real.arcsin ρ) with h | h
      · rw [abs_of_nonneg h, hsin_arcsin, abs_of_nonneg (Real.arcsin_nonneg.mp h)]
      · rw [abs_of_nonpos h, Real.sin_neg, hsin_arcsin, abs_of_nonpos (Real.arcsin_nonpos.mp h)]
    rw [hsin_abs] at hmul
    rw [div_le_iff₀ Real.pi_pos]
    have : 2 * |Real.arcsin ρ| ≤ Real.pi * |ρ| := by
      rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at hmul
      linarith
    linarith

private theorem sheppard_sign_disagree {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {g | decide (0 ≤ ⟪x, g⟫_ℝ) ≠ decide (0 ≤ ⟪y, g⟫_ℝ)} =
      InnerProductGeometry.angle x y / Real.pi := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ := stdGaussian E
  have hzero_x : γ {g : E | ⟪x, g⟫_ℝ = 0} = 0 := by
    have h := stdGaussian_inner_mem_le hx (measurableSet_singleton (0 : ℝ))
    simp only [Real.volume_singleton, mul_zero, nonpos_iff_eq_zero] at h
    exact h
  have hzero_y : γ {g : E | ⟪y, g⟫_ℝ = 0} = 0 := by
    have h := stdGaussian_inner_mem_le hy (measurableSet_singleton (0 : ℝ))
    simp only [Real.volume_singleton, mul_zero, nonpos_iff_eq_zero] at h
    exact h
  have hae : ∀ᵐ g ∂γ,
      (decide (0 ≤ ⟪x, g⟫_ℝ) ≠ decide (0 ≤ ⟪y, g⟫_ℝ)) ↔ (0 : ℝ) ∈ Set.uIoc ⟪x, g⟫_ℝ ⟪y, g⟫_ℝ := by
    have hax : ∀ᵐ g ∂γ, ⟪x, g⟫_ℝ ≠ 0 := by
      rw [ae_iff]; simpa using hzero_x
    have hay : ∀ᵐ g ∂γ, ⟪y, g⟫_ℝ ≠ 0 := by
      rw [ae_iff]; simpa using hzero_y
    filter_upwards [hax, hay] with g hgx hgy
    simp only [Set.mem_uIoc, ne_eq, decide_eq_decide]
    constructor
    · intro h
      by_cases h1 : 0 ≤ ⟪x, g⟫_ℝ
      · have h2 : ¬ (0 ≤ ⟪y, g⟫_ℝ) := fun h2 => h (iff_of_true h1 h2)
        exact Or.inr ⟨lt_of_not_ge h2, h1⟩
      · have h2 : 0 ≤ ⟪y, g⟫_ℝ := by
          by_contra h2; exact h (iff_of_false h1 h2)
        exact Or.inl ⟨lt_of_not_ge h1, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · intro hiff; exact not_le_of_gt h1 (hiff.mpr h2)
      · intro hiff; exact not_le_of_gt h1 (hiff.mp h2)
  have heq : γ {g : E | decide (0 ≤ ⟪x, g⟫_ℝ) ≠ decide (0 ≤ ⟪y, g⟫_ℝ)} =
      γ {g : E | (0 : ℝ) ∈ Set.uIoc ⟪x, g⟫_ℝ ⟪y, g⟫_ℝ} :=
    measure_congr (by filter_upwards [hae] with g hg; exact hg)
  rw [Measure.real, heq, ← Measure.real]
  exact measureReal_stdGaussian_zero_mem_uIoc_eq_angle hx hy

private theorem hyperplane_hoeffding {n : ℕ} (hn : 1000 ≤ n)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) :
    let E := EuclideanSpace ℝ (Fin n)
    let N := 10 ^ 8 * n
    let πG : Measure (Fin N → E) := Measure.pi fun _ => stdGaussian E
    let q := InnerProductGeometry.angle x y / Real.pi
    πG.real {G | 1 / (1024 * Real.sqrt n) ≤
        |q - (hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ)|} ≤ 1 / (10 ^ 9 : ℝ) := by
  intro E N πG q
  have hNpos : 0 < N := by omega
  let S : Set E := {g | decide (0 ≤ ⟪x, g⟫_ℝ) ≠ decide (0 ≤ ⟪y, g⟫_ℝ)}
  have hS_meas : MeasurableSet S := by
    have hmx : MeasurableSet {g : E | 0 ≤ ⟪x, g⟫_ℝ} :=
      measurableSet_le measurable_const (by fun_prop)
    have hmy : MeasurableSet {g : E | 0 ≤ ⟪y, g⟫_ℝ} :=
      measurableSet_le measurable_const (by fun_prop)
    have heq : S = ({g : E | 0 ≤ ⟪x, g⟫_ℝ} ∩ {g : E | 0 ≤ ⟪y, g⟫_ℝ}ᶜ) ∪
        ({g : E | 0 ≤ ⟪x, g⟫_ℝ}ᶜ ∩ {g : E | 0 ≤ ⟪y, g⟫_ℝ}) := by
      ext g
      simp only [S, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        ne_eq, decide_eq_decide]
      tauto
    rw [heq]
    exact (hmx.inter hmy.compl).union (hmx.compl.inter hmy)
  let f : E → ℝ := S.indicator fun _ => (1 : ℝ)
  have hf_meas : Measurable f := measurable_const.indicator hS_meas
  have hf01 : ∀ g, f g ∈ Set.Icc (0 : ℝ) 1 := fun g => by
    simp only [f, Set.indicator, Set.mem_Icc]
    split_ifs <;> norm_num
  have hint_eq : ∫ g, f g ∂(stdGaussian E) = q := by
    dsimp only [f]
    rw [show (fun _ : E => (1 : ℝ)) = 1 from rfl, integral_indicator_one hS_meas]
    exact sheppard_sign_disagree hx hy
  have hsum_eq : ∀ G : Fin N → E,
      (∑ j : Fin N, f (G j)) = (hammingDist (hSign G x) (hSign G y) : ℝ) := by
    intro G
    rw [hammingDist, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : hSign G x j ≠ hSign G y j <;> simp [f, S, hSign, Set.indicator]
  have hsubg := Cslib.Probability.hasSubgaussianMGF_integral_sub_sum_div (stdGaussian E)
    hf_meas hf01 hNpos
  set t : ℝ := 1 / (1024 * Real.sqrt n)
  have ht_pos : 0 < t := by
    have : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    positivity
  have hpos_tail := hsubg.measure_ge_le ht_pos.le
  have hneg_tail := hsubg.neg.measure_ge_le ht_pos.le
  have hsub_union :
      {G : Fin N → E | t ≤ |q - (hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ)|} ⊆
      {G : Fin N → E | t ≤ ∫ g, f g ∂(stdGaussian E) - (∑ j, f (G j)) / (N : ℝ)} ∪
      {G : Fin N → E | t ≤ -(∫ g, f g ∂(stdGaussian E) - (∑ j, f (G j)) / (N : ℝ))} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, Set.mem_union, hint_eq, hsum_eq] at hG ⊢
    exact le_abs.mp hG
  have htwo :
      πG.real {G | t ≤ |q - (hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ)|} ≤
        2 * Real.exp (-t ^ 2 / (2 * ((4 * N : ℝ≥0)⁻¹ : ℝ))) := by
    calc πG.real {G | t ≤ |q - (hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ)|}
        ≤ πG.real ({G | t ≤ ∫ g, f g ∂(stdGaussian E) - (∑ j, f (G j)) / (N : ℝ)} ∪
            {G | t ≤ -(∫ g, f g ∂(stdGaussian E) - (∑ j, f (G j)) / (N : ℝ))}) :=
          measureReal_mono hsub_union (measure_ne_top πG _)
      _ ≤ πG.real {G | t ≤ ∫ g, f g ∂(stdGaussian E) - (∑ j, f (G j)) / (N : ℝ)} +
          πG.real {G | t ≤ -(∫ g, f g ∂(stdGaussian E) - (∑ j, f (G j)) / (N : ℝ))} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-t ^ 2 / (2 * ((4 * N : ℝ≥0)⁻¹ : ℝ))) +
          Real.exp (-t ^ 2 / (2 * ((4 * N : ℝ≥0)⁻¹ : ℝ))) :=
          add_le_add hpos_tail (by simpa [Pi.neg_apply] using hneg_tail)
      _ = 2 * Real.exp (-t ^ 2 / (2 * ((4 * N : ℝ≥0)⁻¹ : ℝ))) := by ring
  refine htwo.trans ?_
  have hexp_arg : -t ^ 2 / (2 * ((4 * N : ℝ≥0)⁻¹ : ℝ)) ≤ -100 := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hval : -t ^ 2 / (2 * ((4 * N : ℝ≥0)⁻¹ : ℝ)) = -(2 * (10 ^ 8 : ℝ) / (1024 ^ 2)) := by
      simp only [t, N, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat,
        div_pow, one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      push_cast
      field_simp [hn_ne]
      ring
    rw [hval]; norm_num
  have h100 : 2 * Real.exp (-100 : ℝ) ≤ 1 / (10 ^ 9 : ℝ) := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
    have hpow : (2 : ℝ) ^ 100 ≤ Real.exp 100 := by
      calc (2 : ℝ) ^ 100 ≤ (Real.exp 1) ^ 100 := pow_le_pow_left₀ (by norm_num) he2 100
        _ = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 100)]
    have hnum : (2 : ℝ) * (10 ^ 9 : ℝ) ≤ (2 : ℝ) ^ 100 := by norm_num
    linarith
  calc 2 * Real.exp (-t ^ 2 / (2 * ((4 * N : ℝ≥0)⁻¹ : ℝ)))
      ≤ 2 * Real.exp (-100 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by norm_num)
    _ ≤ 1 / (10 ^ 9 : ℝ) := h100

private theorem measurableSet_hSign_preimage {n N : ℕ}
    (G : Fin N → EuclideanSpace ℝ (Fin n)) (s : Set (Cslib.BitString N)) :
    MeasurableSet (hSign G ⁻¹' s) := by
  classical
  have hsingle : ∀ a : Cslib.BitString N, MeasurableSet (hSign G ⁻¹' {a}) := by
    intro a
    have heq : hSign G ⁻¹' {a} = ⋂ j : Fin N, {u | decide (0 ≤ ⟪u, G j⟫_ℝ) = a j} := by
      ext u; simp [hSign, funext_iff]
    rw [heq]
    refine MeasurableSet.iInter fun j => ?_
    have hpos : MeasurableSet {u : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪u, G j⟫_ℝ} :=
      measurableSet_le measurable_const (by fun_prop)
    cases haj : a j
    · have : {u : EuclideanSpace ℝ (Fin n) | decide (0 ≤ ⟪u, G j⟫_ℝ) = false} =
          {u | 0 ≤ ⟪u, G j⟫_ℝ}ᶜ := by ext u; simp
      rw [this]; exact hpos.compl
    · have : {u : EuclideanSpace ℝ (Fin n) | decide (0 ≤ ⟪u, G j⟫_ℝ) = true} =
          {u | 0 ≤ ⟪u, G j⟫_ℝ} := by ext u; simp
      rw [this]; exact hpos
  have hunion : hSign G ⁻¹' s = ⋃ a ∈ s.toFinset, hSign G ⁻¹' {a} := by
    ext u; simp
  rw [hunion]
  exact Finset.measurableSet_biUnion _ fun a _ => hsingle a

private theorem rounding_gap_Z0 {m : ℕ} (hm : 4 * 10 ^ 11 ≤ m)
    {x y : EuclideanSpace ℝ (Fin (m / (4 * 10 ^ 8)))}
    (G : Fin (10 ^ 8 * (m / (4 * 10 ^ 8))) → EuclideanSpace ℝ (Fin (m / (4 * 10 ^ 8))))
    (hxy : (x, y) ∈ gortZ0 (m / (4 * 10 ^ 8)))
    (hhoef : |InnerProductGeometry.angle x y / Real.pi -
      (hammingDist (hSign G x) (hSign G y) : ℝ) / ((10 ^ 8 * (m / (4 * 10 ^ 8)) : ℕ) : ℝ)| <
      1 / (1024 * Real.sqrt ((m / (4 * 10 ^ 8) : ℕ) : ℝ))) :
    let N : ℕ := 10 ^ 8 * (m / (4 * 10 ^ 8))
    let s : ℕ := 24 * Nat.floor (Real.sqrt N)
    let rPlus : ℕ := (m - N) / 2 + s
    let rMinus : ℕ := (m - N) / 2 - s
    ghdFar m (padAlice (m := m) (hSign G x)) (padBob (m := m) rPlus (hSign G y)) ∧
    ghdNear m (padAlice (m := m) (hSign G x)) (padBob (m := m) rMinus (hSign G y)) := by
  intro N s rPlus rMinus
  let n : ℕ := m / (4 * 10 ^ 8)
  have hn1000 : 1000 ≤ n := by omega
  have h4N_le : 4 * N ≤ m := by omega
  have hm_le_5N : m ≤ 5 * N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrtn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrtN_ge : (300000 : ℝ) ≤ Real.sqrt N := by
    have h1 : (300000 : ℝ) ^ 2 ≤ (N : ℝ) := by
      have : 9 * 10 ^ 10 ≤ N := by omega
      have hR : (9 * 10 ^ 10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
      linarith
    calc (300000 : ℝ) = Real.sqrt (300000 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt h1
  have hs_le_real : (s : ℝ) ≤ 24 * Real.sqrt N := by
    have hfl : (Nat.floor (Real.sqrt N) : ℝ) ≤ Real.sqrt N := Nat.floor_le (Real.sqrt_nonneg _)
    simp only [s, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hs_ge_real : 24 * Real.sqrt N - 24 ≤ (s : ℝ) := by
    have hfl : Real.sqrt N - 1 < (Nat.floor (Real.sqrt N) : ℝ) := by
      linarith [Nat.lt_floor_add_one (Real.sqrt N)]
    simp only [s, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hs_lt_N : s < N := by
    have hsqrt_lt : 24 * Real.sqrt N < (N : ℝ) := by
      have : (24 : ℝ) < Real.sqrt N := by linarith
      nlinarith [Real.sq_sqrt hN_pos.le]
    have : (s : ℝ) < (N : ℝ) := lt_of_le_of_lt hs_le_real hsqrt_lt
    exact_mod_cast this
  have hrPlus_le : N + rPlus ≤ m := by omega
  have hrMinus_le : N + rMinus ≤ m := by omega
  have hs_le_half : s ≤ (m - N) / 2 := by omega
  have hsqrtm_le : Real.sqrt m ≤ 3 * Real.sqrt N := by
    have h1 : (m : ℝ) ≤ (3 * Real.sqrt N) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hN_pos.le]
      have hm5 : (m : ℝ) ≤ 5 * (N : ℝ) := by exact_mod_cast hm_le_5N
      linarith
    calc Real.sqrt m ≤ Real.sqrt ((3 * Real.sqrt N) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 3 * Real.sqrt N := Real.sqrt_sq (by positivity)
  have hhalf_diff : ((m - N : ℕ) : ℝ) / 2 - 1 ≤ (((m - N) / 2 : ℕ) : ℝ) ∧
      (((m - N) / 2 : ℕ) : ℝ) ≤ ((m - N : ℕ) : ℝ) / 2 := by
    have h1 : 2 * ((m - N) / 2) ≤ m - N := Nat.mul_div_le (m - N) 2
    have h2 : m - N ≤ 2 * ((m - N) / 2) + 1 := by omega
    have h1R : (2 : ℝ) * (((m - N) / 2 : ℕ) : ℝ) ≤ ((m - N : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : ((m - N : ℕ) : ℝ) ≤ 2 * (((m - N) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
    constructor <;> linarith
  have hsqrtN_eq : Real.sqrt N = 10000 * Real.sqrt n := by
    have : (N : ℝ) = (10000 : ℝ) ^ 2 * (n : ℝ) := by
      simp only [N, n]; push_cast; ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hx_lo : (n : ℝ) / 4 ≤ ‖x‖ ^ 2 := hxy.1.1
  have hy_lo : (n : ℝ) / 4 ≤ ‖y‖ ^ 2 := hxy.2.1.1
  have hxy_ub : |⟪x, y⟫_ℝ| ≤ Real.sqrt n / 2048 := hxy.2.2
  have hhoef' : |InnerProductGeometry.angle x y / Real.pi -
      (hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ)| < 1 / (1024 * Real.sqrt n) := hhoef
  have hx_ne : x ≠ 0 := by intro h0; simp [h0] at hx_lo; linarith
  have hy_ne : y ≠ 0 := by intro h0; simp [h0] at hy_lo; linarith
  have hnorm_prod : (n : ℝ) / 4 ≤ ‖x‖ * ‖y‖ := by
    have hx2 : Real.sqrt n / 2 ≤ ‖x‖ := by
      have : (Real.sqrt n / 2) ^ 2 = (n : ℝ) / 4 := by
        rw [div_pow, Real.sq_sqrt hn_pos.le]; norm_num
      nlinarith [norm_nonneg x]
    have hy2 : Real.sqrt n / 2 ≤ ‖y‖ := by
      have : (Real.sqrt n / 2) ^ 2 = (n : ℝ) / 4 := by
        rw [div_pow, Real.sq_sqrt hn_pos.le]; norm_num
      nlinarith [norm_nonneg y]
    calc (n : ℝ) / 4 = (Real.sqrt n / 2) * (Real.sqrt n / 2) := by
          nlinarith [Real.sq_sqrt hn_pos.le]
      _ ≤ ‖x‖ * ‖y‖ := mul_le_mul hx2 hy2 (by positivity) (norm_nonneg x)
  have hρ_le : |⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)| ≤ 1 / (512 * Real.sqrt n) := by
    rw [abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) hnorm_prod),
      div_le_iff₀ (lt_of_lt_of_le (by positivity) hnorm_prod)]
    calc |⟪x, y⟫_ℝ| ≤ Real.sqrt n / 2048 := hxy_ub
      _ = (1 / (512 * Real.sqrt n)) * ((n : ℝ) / 4) := by
          field_simp [hsqrtn_pos.ne']
          nlinarith [Real.sq_sqrt hn_pos.le]
      _ ≤ (1 / (512 * Real.sqrt n)) * (‖x‖ * ‖y‖) := by gcongr
  have hq_le : |InnerProductGeometry.angle x y / Real.pi - 1 / 2| ≤ 1 / (1024 * Real.sqrt n) := by
    calc |InnerProductGeometry.angle x y / Real.pi - 1 / 2|
        ≤ |⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)| / 2 := (angle_div_pi_bounds hx_ne hy_ne).2
      _ ≤ (1 / (512 * Real.sqrt n)) / 2 := by gcongr
      _ = 1 / (1024 * Real.sqrt n) := by ring
  have hd_dev : |(hammingDist (hSign G x) (hSign G y) : ℝ) - (N : ℝ) / 2| ≤ 20 * Real.sqrt N := by
    have htri : |(hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ) - 1 / 2| ≤
        2 / (1024 * Real.sqrt n) := by
      have h1 : (hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ) - 1 / 2 =
          (InnerProductGeometry.angle x y / Real.pi - 1 / 2) -
            (InnerProductGeometry.angle x y / Real.pi -
              (hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ)) := by ring
      rw [h1]
      have h2_eq : 1 / (1024 * Real.sqrt n) + 1 / (1024 * Real.sqrt n) =
          2 / (1024 * Real.sqrt n) := by ring
      calc |(InnerProductGeometry.angle x y / Real.pi - 1 / 2) -
            (InnerProductGeometry.angle x y / Real.pi -
              (hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ))|
          ≤ |InnerProductGeometry.angle x y / Real.pi - 1 / 2| +
            |InnerProductGeometry.angle x y / Real.pi -
              (hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ)| := abs_sub _ _
        _ ≤ 2 / (1024 * Real.sqrt n) := by linarith
    have hmul : |(hammingDist (hSign G x) (hSign G y) : ℝ) - (N : ℝ) / 2| =
        (N : ℝ) * |(hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ) - 1 / 2| := by
      calc |(hammingDist (hSign G x) (hSign G y) : ℝ) - (N : ℝ) / 2|
          = |(N : ℝ) * ((hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ) - 1 / 2)| := by
            congr 1; field_simp [hN_pos.ne']
        _ = |(N : ℝ)| * |(hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ) - 1 / 2| := abs_mul _ _
        _ = (N : ℝ) * |(hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ) - 1 / 2| := by
            rw [abs_of_pos hN_pos]
    rw [hmul]
    calc (N : ℝ) * |(hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ) - 1 / 2|
        ≤ (N : ℝ) * (2 / (1024 * Real.sqrt n)) := mul_le_mul_of_nonneg_left htri hN_pos.le
      _ ≤ 20 * Real.sqrt N := by
          have hNsq : (N : ℝ) = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN_pos.le).symm
          conv_lhs => rw [hNsq]
          rw [hsqrtN_eq]
          have : (10000 * Real.sqrt n) * (10000 * Real.sqrt n) * (2 / (1024 * Real.sqrt n)) =
              (20000 / 1024) * (10000 * Real.sqrt n) := by
            field_simp [hsqrtn_pos.ne']; ring
          rw [this]
          nlinarith
  have hmN : ((m - N : ℕ) : ℝ) = (m : ℝ) - (N : ℝ) := Nat.cast_sub (by omega)
  rw [ghdFar_iff, ghdNear_iff, hammingDist_padAlice_padBob hrPlus_le,
    hammingDist_padAlice_padBob hrMinus_le]
  push_cast [rPlus, rMinus]
  rw [Nat.cast_sub hs_le_half]
  have hd_lo := (abs_le.mp hd_dev).1
  have hd_hi := (abs_le.mp hd_dev).2
  constructor <;> linarith [hmN, hhalf_diff.1, hhalf_diff.2, hs_ge_real, hs_le_real, hsqrtm_le,
    hsqrtN_ge]

private theorem rounding_gap_Z1 {m : ℕ} (hm : 4 * 10 ^ 11 ≤ m)
    {x y : EuclideanSpace ℝ (Fin (m / (4 * 10 ^ 8)))}
    (G : Fin (10 ^ 8 * (m / (4 * 10 ^ 8))) → EuclideanSpace ℝ (Fin (m / (4 * 10 ^ 8))))
    (hxy : (x, y) ∈ gortZ1 (m / (4 * 10 ^ 8)))
    (hhoef : |InnerProductGeometry.angle x y / Real.pi -
      (hammingDist (hSign G x) (hSign G y) : ℝ) / ((10 ^ 8 * (m / (4 * 10 ^ 8)) : ℕ) : ℝ)| <
      1 / (1024 * Real.sqrt ((m / (4 * 10 ^ 8) : ℕ) : ℝ))) :
    let N : ℕ := 10 ^ 8 * (m / (4 * 10 ^ 8))
    let s : ℕ := 24 * Nat.floor (Real.sqrt N)
    let rPlus : ℕ := (m - N) / 2 + s
    let rMinus : ℕ := (m - N) / 2 - s
    ghdNear m (padAlice (m := m) (hSign G x)) (padBob (m := m) rPlus (hSign G y)) ∨
    ghdFar m (padAlice (m := m) (hSign G x)) (padBob (m := m) rMinus (hSign G y)) := by
  intro N s rPlus rMinus
  let n : ℕ := m / (4 * 10 ^ 8)
  have hn1000 : 1000 ≤ n := by omega
  have h4N_le : 4 * N ≤ m := by omega
  have hm_le_5N : m ≤ 5 * N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrtn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrtN_ge : (300000 : ℝ) ≤ Real.sqrt N := by
    have h1 : (300000 : ℝ) ^ 2 ≤ (N : ℝ) := by
      have : 9 * 10 ^ 10 ≤ N := by omega
      have hR : (9 * 10 ^ 10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
      linarith
    calc (300000 : ℝ) = Real.sqrt (300000 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt h1
  have hs_le_real : (s : ℝ) ≤ 24 * Real.sqrt N := by
    have hfl : (Nat.floor (Real.sqrt N) : ℝ) ≤ Real.sqrt N := Nat.floor_le (Real.sqrt_nonneg _)
    simp only [s, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hs_ge_real : 24 * Real.sqrt N - 24 ≤ (s : ℝ) := by
    have hfl : Real.sqrt N - 1 < (Nat.floor (Real.sqrt N) : ℝ) := by
      linarith [Nat.lt_floor_add_one (Real.sqrt N)]
    simp only [s, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hs_lt_N : s < N := by
    have hsqrt_lt : 24 * Real.sqrt N < (N : ℝ) := by
      have : (24 : ℝ) < Real.sqrt N := by linarith
      nlinarith [Real.sq_sqrt hN_pos.le]
    have : (s : ℝ) < (N : ℝ) := lt_of_le_of_lt hs_le_real hsqrt_lt
    exact_mod_cast this
  have hrPlus_le : N + rPlus ≤ m := by omega
  have hrMinus_le : N + rMinus ≤ m := by omega
  have hs_le_half : s ≤ (m - N) / 2 := by omega
  have hsqrtm_le : Real.sqrt m ≤ 3 * Real.sqrt N := by
    have h1 : (m : ℝ) ≤ (3 * Real.sqrt N) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hN_pos.le]
      have hm5 : (m : ℝ) ≤ 5 * (N : ℝ) := by exact_mod_cast hm_le_5N
      linarith
    calc Real.sqrt m ≤ Real.sqrt ((3 * Real.sqrt N) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 3 * Real.sqrt N := Real.sqrt_sq (by positivity)
  have hhalf_diff : ((m - N : ℕ) : ℝ) / 2 - 1 ≤ (((m - N) / 2 : ℕ) : ℝ) ∧
      (((m - N) / 2 : ℕ) : ℝ) ≤ ((m - N : ℕ) : ℝ) / 2 := by
    have h1 : 2 * ((m - N) / 2) ≤ m - N := Nat.mul_div_le (m - N) 2
    have h2 : m - N ≤ 2 * ((m - N) / 2) + 1 := by omega
    have h1R : (2 : ℝ) * (((m - N) / 2 : ℕ) : ℝ) ≤ ((m - N : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : ((m - N : ℕ) : ℝ) ≤ 2 * (((m - N) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
    constructor <;> linarith
  have hsqrtN_eq : Real.sqrt N = 10000 * Real.sqrt n := by
    have : (N : ℝ) = (10000 : ℝ) ^ 2 * (n : ℝ) := by
      simp only [N, n]; push_cast; ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hx_lo : (n : ℝ) / 4 ≤ ‖x‖ ^ 2 := hxy.1.1
  have hy_lo : (n : ℝ) / 4 ≤ ‖y‖ ^ 2 := hxy.2.1.1
  have hx_hi : ‖x‖ ^ 2 ≤ 4 * (n : ℝ) := hxy.1.2
  have hy_hi : ‖y‖ ^ 2 ≤ 4 * (n : ℝ) := hxy.2.1.2
  have hxy_lb : Real.sqrt n / 16 ≤ |⟪x, y⟫_ℝ| := hxy.2.2
  have hhoef' : |InnerProductGeometry.angle x y / Real.pi -
      (hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ)| < 1 / (1024 * Real.sqrt n) := hhoef
  have hx_ne : x ≠ 0 := by intro h0; simp [h0] at hx_lo; linarith
  have hy_ne : y ≠ 0 := by intro h0; simp [h0] at hy_lo; linarith
  have hnorm_prod : ‖x‖ * ‖y‖ ≤ 4 * (n : ℝ) := by
    have hx2 : ‖x‖ ≤ 2 * Real.sqrt n := by
      have : (2 * Real.sqrt n) ^ 2 = 4 * (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]; norm_num
      nlinarith [norm_nonneg x]
    have hy2 : ‖y‖ ≤ 2 * Real.sqrt n := by
      have : (2 * Real.sqrt n) ^ 2 = 4 * (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]; norm_num
      nlinarith [norm_nonneg y]
    calc ‖x‖ * ‖y‖ ≤ (2 * Real.sqrt n) * (2 * Real.sqrt n) :=
          mul_le_mul hx2 hy2 (norm_nonneg y) (by positivity)
      _ = 4 * (n : ℝ) := by nlinarith [Real.sq_sqrt hn_pos.le]
  have hρ_ge : 1 / (64 * Real.sqrt n) ≤ |⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)| := by
    have hprod_pos : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.mpr hx_ne) (norm_pos_iff.mpr hy_ne)
    rw [abs_div, abs_of_pos hprod_pos, le_div_iff₀ hprod_pos]
    calc (1 / (64 * Real.sqrt n)) * (‖x‖ * ‖y‖)
        ≤ (1 / (64 * Real.sqrt n)) * (4 * (n : ℝ)) := by gcongr
      _ = Real.sqrt n / 16 := by
          field_simp [hsqrtn_pos.ne']
          nlinarith [Real.sq_sqrt hn_pos.le]
      _ ≤ |⟪x, y⟫_ℝ| := hxy_lb
  have hq_ge : 1 / (256 * Real.sqrt n) ≤ |InnerProductGeometry.angle x y / Real.pi - 1 / 2| := by
    have h := (angle_div_pi_bounds hx_ne hy_ne).1
    have hpi : Real.pi < 4 := Real.pi_lt_four
    calc 1 / (256 * Real.sqrt n)
        ≤ (1 / (64 * Real.sqrt n)) / Real.pi := by
          rw [le_div_iff₀ Real.pi_pos]
          have h1 : 1 / (256 * Real.sqrt n) * Real.pi = Real.pi / (256 * Real.sqrt n) := by ring
          have h2 : Real.pi / (256 * Real.sqrt n) ≤ 4 / (256 * Real.sqrt n) :=
            div_le_div_of_nonneg_right hpi.le (by positivity)
          have h3 : (4 : ℝ) / (256 * Real.sqrt n) = 1 / (64 * Real.sqrt n) := by ring
          linarith
      _ ≤ |⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)| / Real.pi := div_le_div_of_nonneg_right hρ_ge Real.pi_pos.le
      _ ≤ |InnerProductGeometry.angle x y / Real.pi - 1 / 2| := h
  have hd_dev : 29 * Real.sqrt N ≤ |(hammingDist (hSign G x) (hSign G y) : ℝ) - (N : ℝ) / 2| := by
    have htri : 3 / (1024 * Real.sqrt n) ≤
        |(hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ) - 1 / 2| := by
      have h1 : InnerProductGeometry.angle x y / Real.pi - 1 / 2 =
          ((hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ) - 1 / 2) +
            (InnerProductGeometry.angle x y / Real.pi -
              (hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ)) := by ring
      have h2 := abs_add_le
        ((hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ) - 1 / 2)
        (InnerProductGeometry.angle x y / Real.pi -
          (hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ))
      rw [← h1] at h2
      have h4 : 1 / (256 * Real.sqrt n) - 1 / (1024 * Real.sqrt n) =
          3 / (1024 * Real.sqrt n) := by ring
      linarith
    have hmul : |(hammingDist (hSign G x) (hSign G y) : ℝ) - (N : ℝ) / 2| =
        (N : ℝ) * |(hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ) - 1 / 2| := by
      calc |(hammingDist (hSign G x) (hSign G y) : ℝ) - (N : ℝ) / 2|
          = |(N : ℝ) * ((hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ) - 1 / 2)| := by
            congr 1; field_simp [hN_pos.ne']
        _ = |(N : ℝ)| * |(hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ) - 1 / 2| := abs_mul _ _
        _ = (N : ℝ) * |(hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ) - 1 / 2| := by
            rw [abs_of_pos hN_pos]
    rw [hmul]
    calc 29 * Real.sqrt N
        ≤ (N : ℝ) * (3 / (1024 * Real.sqrt n)) := by
          have hNsq : (N : ℝ) = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN_pos.le).symm
          conv_rhs => rw [hNsq]
          rw [hsqrtN_eq]
          have : (10000 * Real.sqrt n) * (10000 * Real.sqrt n) * (3 / (1024 * Real.sqrt n)) =
              (30000 / 1024) * (10000 * Real.sqrt n) := by
            field_simp [hsqrtn_pos.ne']; ring
          rw [this]
          nlinarith
      _ ≤ (N : ℝ) * |(hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ) - 1 / 2| :=
          mul_le_mul_of_nonneg_left htri hN_pos.le
  have hmN : ((m - N : ℕ) : ℝ) = (m : ℝ) - (N : ℝ) := Nat.cast_sub (by omega)
  rcases le_abs.mp hd_dev with hhi | hlo
  · refine Or.inr ?_
    rw [ghdFar_iff, hammingDist_padAlice_padBob hrMinus_le]
    push_cast [rMinus]
    rw [Nat.cast_sub hs_le_half]
    linarith [hmN, hhalf_diff.1, hhalf_diff.2, hs_ge_real, hs_le_real, hsqrtm_le, hsqrtN_ge]
  · refine Or.inl ?_
    rw [ghdNear_iff, hammingDist_padAlice_padBob hrPlus_le]
    push_cast [rPlus]
    linarith [hmN, hhalf_diff.1, hhalf_diff.2, hs_ge_real, hs_le_real, hsqrtm_le, hsqrtN_ge]

/-- **Unconditional Chakrabarti–Regev (2012) / Sherstov (2012) `Ω(m)` Gap Hamming Distance Lower
Bound**: for any error threshold `0 ≤ δ < 1 / 2`, there exist explicit constants `c > 0` and
`m₀ = 4 * 10¹¹` such that every public-coin randomized protocol solving `ghdRel m` (`m ≥ m₀`) with
error at most `δ` has communication depth at least `c * m`. -/
theorem ghd_publicCoin_depth_lower_bound {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    ∃ (c : ℝ) (m₀ : ℕ), 0 < c ∧ ∀ m ≥ m₀,
      ∀ μ : PublicCoin (Cslib.BitString m) (Cslib.BitString m) Bool,
        μ.Solves δ (ghdRel m) Set.univ Set.univ →
          ∀ d : ℕ, μ.depth ≤ (d : ℕ∞) → c * (m : ℝ) ≤ (d : ℝ) := by
  classical
  let r : ℕ := ghdAmpPairs δ
  have hr_pos : 0 < r := ghdAmpPairs_pos δ
  refine ⟨1 / (10 ^ 11 * (r : ℝ)), 4 * 10 ^ 11, by positivity, ?_⟩
  intro m hm μ hsol d hdepth
  obtain ⟨μ', hsol', hdepth'⟩ := ghd_publicCoin_amplify hδ0 hδ1 μ hsol hdepth
  let n : ℕ := m / (4 * 10 ^ 8)
  have hn1000 : 1000 ≤ n := by omega
  let N : ℕ := 10 ^ 8 * n
  let s : ℕ := 24 * Nat.floor (Real.sqrt N)
  let rPlus : ℕ := (m - N) / 2 + s
  let rMinus : ℕ := (m - N) / 2 - s
  let E := EuclideanSpace ℝ (Fin n)
  let γ : Measure E := stdGaussian E
  let πG : Measure (Fin N → E) := Measure.pi fun _ : Fin N => γ
  let Q : (Fin N → E) → Protocol (Cslib.BitString m) (Cslib.BitString m) Bool →
      Protocol (Cslib.BitString m) (Cslib.BitString m) Bool → Protocol E E Bool :=
    fun G p₁ p₂ =>
      (p₁.comap (fun x => padAlice (m := m) (hSign G x))
                (fun y => padBob (m := m) rPlus (hSign G y))).bind fun o₁ =>
      (p₂.comap (fun x => padAlice (m := m) (hSign G x))
                (fun y => padBob (m := m) rMinus (hSign G y))).map fun o₂ =>
        (!o₁) || o₂
  have hQ_run : ∀ G p₁ p₂ x y,
      (Q G p₁ p₂).run x y =
        ((!(p₁.run (padAlice (m := m) (hSign G x)) (padBob (m := m) rPlus (hSign G y)))) ||
          p₂.run (padAlice (m := m) (hSign G x)) (padBob (m := m) rMinus (hSign G y))) := by
    intro G p₁ p₂ x y
    simp only [Q, Protocol.run_bind, Protocol.run_map, Protocol.run_comap]
  have hQ_depth : ∀ G (p₁ p₂ : Protocol (Cslib.BitString m) (Cslib.BitString m) Bool),
      p₁ ∈ μ'.support → p₂ ∈ μ'.support → (Q G p₁ p₂).depth ≤ 4 * r * d := by
    intro G p₁ p₂ hp₁ hp₂
    have hd1 : p₁.depth ≤ 2 * r * d :=
      Nat.cast_le.mp ((PublicCoin.depth_le_iff.mp hdepth') p₁ hp₁)
    have hd2 : p₂.depth ≤ 2 * r * d :=
      Nat.cast_le.mp ((PublicCoin.depth_le_iff.mp hdepth') p₂ hp₂)
    have h1 := Protocol.depth_bind_le (p := p₁.comap (fun x => padAlice (m := m) (hSign G x))
        (fun y => padBob (m := m) rPlus (hSign G y)))
      (q := fun o₁ => (p₂.comap (fun x => padAlice (m := m) (hSign G x))
        (fun y => padBob (m := m) rMinus (hSign G y))).map fun o₂ => (!o₁) || o₂)
      (d := p₂.depth) (fun _ => by simp [Protocol.depth_map, Protocol.depth_comap])
    simp only [Protocol.depth_comap] at h1
    calc (Q G p₁ p₂).depth ≤ p₁.depth + p₂.depth := h1
      _ ≤ 2 * r * d + 2 * r * d := add_le_add hd1 hd2
      _ = 4 * r * d := by ring
  have hQ_meas : ∀ G p₁ p₂, ProtocolMeasurable (Q G p₁ p₂) := by
    intro G p₁ p₂
    have hfA : ∀ s : Set (Cslib.BitString m),
        MeasurableSet ((fun x => padAlice (m := m) (hSign G x)) ⁻¹' s) := fun s =>
      measurableSet_hSign_preimage G (padAlice (m := m) ⁻¹' s)
    have hfBp : ∀ s : Set (Cslib.BitString m),
        MeasurableSet ((fun y => padBob (m := m) rPlus (hSign G y)) ⁻¹' s) := fun s =>
      measurableSet_hSign_preimage G (padBob (m := m) rPlus ⁻¹' s)
    have hfBm : ∀ s : Set (Cslib.BitString m),
        MeasurableSet ((fun y => padBob (m := m) rMinus (hSign G y)) ⁻¹' s) := fun s =>
      measurableSet_hSign_preimage G (padBob (m := m) rMinus ⁻¹' s)
    exact (ProtocolMeasurable.comap hfA hfBp p₁).bind fun _ =>
      (ProtocolMeasurable.comap hfA hfBm p₂).map _
  let errSet : Protocol (Cslib.BitString m) (Cslib.BitString m) Bool →
      Protocol (Cslib.BitString m) (Cslib.BitString m) Bool →
      Set ((Fin N → E) × (E × E)) := fun p₁ p₂ =>
    {w | (w.2 ∈ gortZ0 n ∧ (Q w.1 p₁ p₂).run w.2.1 w.2.2 = true) ∨
         (w.2 ∈ gortZ1 n ∧ (Q w.1 p₁ p₂).run w.2.1 w.2.2 = false)}
  have herrSet_meas : ∀ p₁ p₂, MeasurableSet (errSet p₁ p₂) := by
    intro p₁ p₂
    have hsign_joint : ∀ a b : Cslib.BitString N,
        MeasurableSet
          {w : (Fin N → E) × (E × E) | hSign w.1 w.2.1 = a ∧ hSign w.1 w.2.2 = b} := by
      intro a b
      have heq :
          {w : (Fin N → E) × (E × E) | hSign w.1 w.2.1 = a ∧ hSign w.1 w.2.2 = b} =
          (⋂ j : Fin N, {w : (Fin N → E) × (E × E) | decide (0 ≤ ⟪w.2.1, w.1 j⟫_ℝ) = a j}) ∩
          (⋂ j : Fin N, {w : (Fin N → E) × (E × E) | decide (0 ≤ ⟪w.2.2, w.1 j⟫_ℝ) = b j}) := by
        ext ⟨G, x, y⟩; simp [hSign, funext_iff]
      rw [heq]
      refine (MeasurableSet.iInter fun j => ?_).inter (MeasurableSet.iInter fun j => ?_)
      · have hm : MeasurableSet {w : (Fin N → E) × (E × E) | 0 ≤ ⟪w.2.1, w.1 j⟫_ℝ} :=
          measurableSet_le measurable_const (continuous_inner.measurable.comp
            ((measurable_fst.comp measurable_snd).prodMk
              ((measurable_pi_apply j).comp measurable_fst)))
        cases haj : a j
        · convert hm.compl using 1; ext w; simp
        · convert hm using 1; ext w; simp
      · have hm : MeasurableSet {w : (Fin N → E) × (E × E) | 0 ≤ ⟪w.2.2, w.1 j⟫_ℝ} :=
          measurableSet_le measurable_const (continuous_inner.measurable.comp
            ((measurable_snd.comp measurable_snd).prodMk
              ((measurable_pi_apply j).comp measurable_fst)))
        cases hbj : b j
        · convert hm.compl using 1; ext w; simp
        · convert hm using 1; ext w; simp
    let outVal : Cslib.BitString N × Cslib.BitString N → Bool := fun ab =>
      (!(p₁.run (padAlice (m := m) ab.1) (padBob (m := m) rPlus ab.2))) ||
        p₂.run (padAlice (m := m) ab.1) (padBob (m := m) rMinus ab.2)
    have hrun_meas : ∀ b0 : Bool,
        MeasurableSet {w : (Fin N → E) × (E × E) | (Q w.1 p₁ p₂).run w.2.1 w.2.2 = b0} := by
      intro b0
      have heq :
          {w : (Fin N → E) × (E × E) | (Q w.1 p₁ p₂).run w.2.1 w.2.2 = b0} =
          ⋃ ab ∈ (Finset.univ.filter fun ab => outVal ab = b0),
            {w : (Fin N → E) × (E × E) | hSign w.1 w.2.1 = ab.1 ∧ hSign w.1 w.2.2 = ab.2} := by
        ext ⟨G, x, y⟩
        simp only [Set.mem_ofPred_eq, hQ_run, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, outVal]
        constructor
        · intro h; exact ⟨(hSign G x, hSign G y), h, rfl, rfl⟩
        · rintro ⟨⟨a, b⟩, h, rfl, rfl⟩; exact h
      rw [heq]
      exact Finset.measurableSet_biUnion _ fun ab _ => hsign_joint ab.1 ab.2
    exact (((measurableSet_gortZ0 n).preimage measurable_snd).inter (hrun_meas true)).union
      (((measurableSet_gortZ1 n).preimage measurable_snd).inter (hrun_meas false))
  have : Countable μ'.support := PMF.support_countable μ'
  have htsum1 : ∑' p : μ'.support, μ' p = 1 := by
    rw [tsum_subtype_eq_of_support_subset (f := fun p => μ' p) (by simp), PMF.tsum_coe]
  have hpointwise : ∀ (q : E × E),
      ∫⁻ G, ∑' p₁ : μ'.support, ∑' p₂ : μ'.support,
          (μ' p₁ * μ' p₂) * (errSet p₁ p₂).indicator (fun _ => (1 : ℝ≥0∞)) (G, q) ∂πG ≤
        ENNReal.ofReal (21 / 10 ^ 9 : ℝ) := by
    intro ⟨x, y⟩
    by_cases hmem : (x, y) ∈ gortZ0 n ∨ (x, y) ∈ gortZ1 n
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hx_ne : x ≠ 0 := by
        rcases hmem with h | h <;> (
          intro h0
          have h1 : (n : ℝ) / 4 ≤ ‖x‖ ^ 2 := h.1.1
          simp [h0] at h1; linarith)
      have hy_ne : y ≠ 0 := by
        rcases hmem with h | h <;> (
          intro h0
          have h1 : (n : ℝ) / 4 ≤ ‖y‖ ^ 2 := h.2.1.1
          simp [h0] at h1; linarith)
      let badG : Set (Fin N → E) :=
        {G | 1 / (1024 * Real.sqrt n) ≤
          |InnerProductGeometry.angle x y / Real.pi -
            (hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ)|}
      have hbadG_meas : MeasurableSet badG := by
        have hhd_meas : Measurable fun G : Fin N → E =>
            (hammingDist (hSign G x) (hSign G y) : ℝ) := by
          have heq : (fun G : Fin N → E => (hammingDist (hSign G x) (hSign G y) : ℝ)) =
              fun G => ∑ j : Fin N,
                ({g : E | decide (0 ≤ ⟪x, g⟫_ℝ) ≠ decide (0 ≤ ⟪y, g⟫_ℝ)}.indicator
                  (fun _ => (1 : ℝ)) (G j)) := by
            funext G
            rw [hammingDist, ← Finset.sum_boole]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases h : hSign G x j ≠ hSign G y j <;> simp [hSign, Set.indicator]
          rw [heq]
          refine Finset.measurable_sum _ fun j _ => ?_
          have hS : MeasurableSet {g : E | decide (0 ≤ ⟪x, g⟫_ℝ) ≠ decide (0 ≤ ⟪y, g⟫_ℝ)} := by
            have hmx : MeasurableSet {g : E | 0 ≤ ⟪x, g⟫_ℝ} :=
              measurableSet_le measurable_const (by fun_prop)
            have hmy : MeasurableSet {g : E | 0 ≤ ⟪y, g⟫_ℝ} :=
              measurableSet_le measurable_const (by fun_prop)
            have : {g : E | decide (0 ≤ ⟪x, g⟫_ℝ) ≠ decide (0 ≤ ⟪y, g⟫_ℝ)} =
                ({g : E | 0 ≤ ⟪x, g⟫_ℝ} ∩ {g : E | 0 ≤ ⟪y, g⟫_ℝ}ᶜ) ∪
                ({g : E | 0 ≤ ⟪x, g⟫_ℝ}ᶜ ∩ {g : E | 0 ≤ ⟪y, g⟫_ℝ}) := by
              ext g
              simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
                ne_eq, decide_eq_decide]
              tauto
            rw [this]; exact (hmx.inter hmy.compl).union (hmx.compl.inter hmy)
          exact (measurable_const.indicator hS).comp (measurable_pi_apply j)
        exact measurableSet_le measurable_const
          (continuous_abs.measurable.comp (measurable_const.sub (hhd_meas.div_const _)))
      have hsum_le1 : ∀ G : Fin N → E,
          ∑' p₁ : μ'.support, ∑' p₂ : μ'.support,
            (μ' p₁ * μ' p₂) * (errSet p₁ p₂).indicator (fun _ => (1 : ℝ≥0∞)) (G, (x, y)) ≤ 1 := by
        intro G
        have h1 : ∀ p₁ : μ'.support,
            ∑' p₂ : μ'.support,
              (μ' p₁ * μ' p₂) * (errSet p₁ p₂).indicator (fun _ => (1 : ℝ≥0∞)) (G, (x, y)) ≤
            μ' p₁ := by
          intro p₁
          calc ∑' p₂ : μ'.support,
                (μ' p₁ * μ' p₂) * (errSet p₁ p₂).indicator (fun _ => (1 : ℝ≥0∞)) (G, (x, y))
              ≤ ∑' p₂ : μ'.support, μ' p₁ * μ' p₂ := by
                refine tsum_le_tsum fun p₂ => ?_
                by_cases h : (G, (x, y)) ∈ errSet p₁ p₂ <;> simp [h]
            _ = μ' p₁ * ∑' p₂ : μ'.support, μ' p₂ := ENNReal.tsum_mul_left
            _ = μ' p₁ * 1 := by rw [htsum1]
            _ = μ' p₁ := mul_one _
        calc ∑' p₁ : μ'.support, ∑' p₂ : μ'.support,
              (μ' p₁ * μ' p₂) * (errSet p₁ p₂).indicator (fun _ => (1 : ℝ≥0∞)) (G, (x, y))
            ≤ ∑' p₁ : μ'.support, μ' p₁ := tsum_le_tsum h1
          _ = 1 := htsum1
      have hsum_good : ∀ G : Fin N → E, G ∉ badG →
          ∑' p₁ : μ'.support, ∑' p₂ : μ'.support,
            (μ' p₁ * μ' p₂) * (errSet p₁ p₂).indicator (fun _ => (1 : ℝ≥0∞)) (G, (x, y)) ≤
          ENNReal.ofReal (2 / 10 ^ 8 : ℝ) := by
        intro G hG
        have hhoef : |InnerProductGeometry.angle x y / Real.pi -
            (hammingDist (hSign G x) (hSign G y) : ℝ) / (N : ℝ)| < 1 / (1024 * Real.sqrt n) :=
          lt_of_not_ge hG
        let a₁ := padAlice (m := m) (hSign G x)
        let b₁ := padBob (m := m) rPlus (hSign G y)
        let b₂ := padBob (m := m) rMinus (hSign G y)
        have herr_le : ∀ a b : Cslib.BitString m,
            ∑' p : μ'.support, μ' p *
                {p | ¬ ghdRel m a b (p.run a b)}.indicator (fun _ => (1 : ℝ≥0∞)) p.1 ≤
              ENNReal.ofReal (1 / 10 ^ 8 : ℝ) := by
          intro a b
          have hsub : ∑' p : μ'.support, μ' p *
                {p | ¬ ghdRel m a b (p.run a b)}.indicator (fun _ => (1 : ℝ≥0∞)) p.1 =
              μ'.toOuterMeasure {p | ¬ ghdRel m a b (p.run a b)} := by
            rw [PMF.toOuterMeasure_apply]
            have h1 := tsum_subtype_eq_of_support_subset
              (f := fun p => {p | ¬ ghdRel m a b (p.run a b)}.indicator (fun p => μ' p) p)
              (s := μ'.support) (by
                intro p hp
                simp only [Function.mem_support, Set.indicator_apply_ne_zero] at hp
                exact (PMF.mem_support_iff _ _).mpr hp.2)
            rw [← h1]
            refine tsum_congr fun p => ?_
            by_cases h : ¬ ghdRel m a b (p.1.run a b) <;> simp [h]
          rw [hsub]
          have hsol_ab := hsol' a (Set.mem_univ _) b (Set.mem_univ _)
          unfold PublicCoin.errorProb Cslib.Probability.PMF.errorProb at hsol_ab
          rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal hsol_ab
        have hsplit : ∀ p₁ p₂ : μ'.support,
            (errSet p₁ p₂).indicator (fun _ => (1 : ℝ≥0∞)) (G, (x, y)) ≤
              {p | ¬ ghdRel m a₁ b₁ (p.run a₁ b₁)}.indicator (fun _ => (1 : ℝ≥0∞)) p₁.1 +
              {p | ¬ ghdRel m a₁ b₂ (p.run a₁ b₂)}.indicator (fun _ => (1 : ℝ≥0∞)) p₂.1 := by
          intro p₁ p₂
          by_cases h : (G, (x, y)) ∈ errSet p₁ p₂
          · rw [Set.indicator_of_mem h]
            rcases hmem with hZ0 | hZ1
            · obtain ⟨hfar1, hnear2⟩ := rounding_gap_Z0 hm G hZ0 hhoef
              have htrue : (Q G p₁ p₂).run x y = true := by
                rcases h with ⟨_, ht⟩ | ⟨hZ1, _⟩
                · exact ht
                · exact absurd hZ1 (Set.disjoint_left.mp (disjoint_gortZ0_gortZ1 (by omega)) hZ0)
              rw [hQ_run] at htrue
              by_cases ho1 : p₁.1.run a₁ b₁ = true
              · have ho2 : p₂.1.run a₁ b₂ = true := by
                  simpa [a₁, b₁, ho1] using htrue
                have hbad2 : ¬ ghdRel m a₁ b₂ (p₂.1.run a₁ b₂) := by
                  intro hr; have := (ghdRel_iff.mp hr).1 hnear2; rw [ho2] at this; cases this
                conv_rhs => rhs; rw [Set.indicator_of_mem hbad2]
                exact le_add_self
              · have hbad1 : ¬ ghdRel m a₁ b₁ (p₁.1.run a₁ b₁) := by
                  intro hr; exact ho1 ((ghdRel_iff.mp hr).2 hfar1)
                rw [Set.indicator_of_mem hbad1]; exact le_self_add
            · have hfalse : (Q G p₁ p₂).run x y = false := by
                rcases h with ⟨hZ0, _⟩ | ⟨_, hf⟩
                · exact absurd hZ1 (Set.disjoint_left.mp (disjoint_gortZ0_gortZ1 (by omega)) hZ0)
                · exact hf
              rw [hQ_run] at hfalse
              have ho1 : p₁.1.run a₁ b₁ = true := by
                cases h1 : p₁.1.run a₁ b₁ <;> simp [a₁, b₁, h1] at hfalse ⊢
              have ho2 : p₂.1.run a₁ b₂ = false := by
                cases h2 : p₂.1.run a₁ b₂ <;> simp [a₁, b₁, b₂, ho1, h2] at hfalse ⊢
              rcases rounding_gap_Z1 hm G hZ1 hhoef with hnear1 | hfar2
              · have hbad1 : ¬ ghdRel m a₁ b₁ (p₁.1.run a₁ b₁) := by
                  intro hr; have := (ghdRel_iff.mp hr).1 hnear1; rw [ho1] at this; cases this
                rw [Set.indicator_of_mem hbad1]; exact le_self_add
              · have hbad2 : ¬ ghdRel m a₁ b₂ (p₂.1.run a₁ b₂) := by
                  intro hr; have := (ghdRel_iff.mp hr).2 hfar2; rw [ho2] at this; cases this
                conv_rhs => rhs; rw [Set.indicator_of_mem hbad2]
                exact le_add_self
          · rw [Set.indicator_of_notMem h]; exact bot_le
        calc ∑' p₁ : μ'.support, ∑' p₂ : μ'.support,
              (μ' p₁ * μ' p₂) * (errSet p₁ p₂).indicator (fun _ => (1 : ℝ≥0∞)) (G, (x, y))
            ≤ ∑' p₁ : μ'.support, ∑' p₂ : μ'.support,
                (μ' p₁ * μ' p₂) *
                  ({p | ¬ ghdRel m a₁ b₁ (p.run a₁ b₁)}.indicator (fun _ => (1 : ℝ≥0∞)) p₁.1 +
                   {p | ¬ ghdRel m a₁ b₂ (p.run a₁ b₂)}.indicator (fun _ => (1 : ℝ≥0∞)) p₂.1) :=
              tsum_le_tsum fun p₁ => tsum_le_tsum fun p₂ => by
                gcongr; exact hsplit p₁ p₂
          _ = (∑' p₁ : μ'.support, μ' p₁ *
                {p | ¬ ghdRel m a₁ b₁ (p.run a₁ b₁)}.indicator (fun _ => (1 : ℝ≥0∞)) p₁.1) +
              (∑' p₂ : μ'.support, μ' p₂ *
                {p | ¬ ghdRel m a₁ b₂ (p.run a₁ b₂)}.indicator (fun _ => (1 : ℝ≥0∞)) p₂.1) := by
              simp_rw [mul_add, tsum_add]
              congr 1
              · refine tsum_congr fun p₁ => ?_
                have : ∀ p₂ : μ'.support,
                    μ' p₁ * μ' p₂ *
                      {p | ¬ ghdRel m a₁ b₁ (p.run a₁ b₁)}.indicator (fun _ => (1 : ℝ≥0∞)) p₁.1 =
                    (μ' p₁ *
                      {p | ¬ ghdRel m a₁ b₁ (p.run a₁ b₁)}.indicator (fun _ => (1 : ℝ≥0∞)) p₁.1) *
                      μ' p₂ := fun p₂ => by ring
                simp_rw [this, ENNReal.tsum_mul_left, htsum1, mul_one]
              · have : ∀ p₁ : μ'.support,
                    ∑' p₂ : μ'.support, μ' p₁ * μ' p₂ *
                      {p | ¬ ghdRel m a₁ b₂ (p.run a₁ b₂)}.indicator (fun _ => (1 : ℝ≥0∞)) p₂.1 =
                    μ' p₁ * ∑' p₂ : μ'.support, μ' p₂ *
                      {p | ¬ ghdRel m a₁ b₂ (p.run a₁ b₂)}.indicator
                        (fun _ => (1 : ℝ≥0∞)) p₂.1 := by
                  intro p₁
                  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
                simp_rw [this, ENNReal.tsum_mul_right, htsum1, one_mul]
          _ ≤ ENNReal.ofReal (1 / 10 ^ 8 : ℝ) + ENNReal.ofReal (1 / 10 ^ 8 : ℝ) :=
              add_le_add (herr_le a₁ b₁) (herr_le a₁ b₂)
          _ = ENNReal.ofReal (2 / 10 ^ 8 : ℝ) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      have hbad_le : πG badG ≤ ENNReal.ofReal (1 / 10 ^ 9 : ℝ) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top πG _)]
        exact ENNReal.ofReal_le_ofReal (hyperplane_hoeffding hn1000 hx_ne hy_ne)
      calc ∫⁻ G, ∑' p₁ : μ'.support, ∑' p₂ : μ'.support,
              (μ' p₁ * μ' p₂) * (errSet p₁ p₂).indicator (fun _ => (1 : ℝ≥0∞)) (G, (x, y)) ∂πG
          ≤ ∫⁻ G, (ENNReal.ofReal (2 / 10 ^ 8 : ℝ) + badG.indicator 1 G) ∂πG := by
            refine lintegral_mono fun G => ?_
            by_cases hG : G ∈ badG
            · rw [Set.indicator_of_mem hG]; exact (hsum_le1 G).trans le_add_self
            · rw [Set.indicator_of_notMem hG, add_zero]; exact hsum_good G hG
        _ = ENNReal.ofReal (2 / 10 ^ 8 : ℝ) + πG badG := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_indicator_one hbadG_meas]
        _ ≤ ENNReal.ofReal (2 / 10 ^ 8 : ℝ) + ENNReal.ofReal (1 / 10 ^ 9 : ℝ) :=
            add_le_add le_rfl hbad_le
        _ = ENNReal.ofReal (21 / 10 ^ 9 : ℝ) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; norm_num
    · have hzero : ∀ G (p₁ p₂ : μ'.support),
          (errSet p₁ p₂).indicator (fun _ => (1 : ℝ≥0∞)) (G, (x, y)) = 0 := by
        intro G p₁ p₂
        apply Set.indicator_of_notMem
        rintro (⟨h0, _⟩ | ⟨h1, _⟩)
        · exact hmem (Or.inl h0)
        · exact hmem (Or.inr h1)
      simp [hzero]
  have htonelli :
      ∑' p₁ : μ'.support, ∑' p₂ : μ'.support,
        (μ' p₁ * μ' p₂) * ∫⁻ G, (γ.prod γ) (Prod.mk G ⁻¹' errSet p₁ p₂) ∂πG ≤
      ENNReal.ofReal (21 / 10 ^ 9 : ℝ) := by
    have hinner_eq : ∀ p₁ p₂ : μ'.support,
        ∫⁻ G, (γ.prod γ) (Prod.mk G ⁻¹' errSet p₁ p₂) ∂πG =
        ∫⁻ q, ∫⁻ G, (errSet p₁ p₂).indicator (fun _ => (1 : ℝ≥0∞)) (G, q) ∂πG ∂(γ.prod γ) := by
      intro p₁ p₂
      have hm := herrSet_meas p₁ p₂
      calc ∫⁻ G, (γ.prod γ) (Prod.mk G ⁻¹' errSet p₁ p₂) ∂πG
          = (πG.prod (γ.prod γ)) (errSet p₁ p₂) := (Measure.prod_apply hm).symm
        _ = ∫⁻ q, πG ((fun G => (G, q)) ⁻¹' errSet p₁ p₂) ∂(γ.prod γ) :=
            Measure.prod_apply_symm hm
        _ = ∫⁻ q, ∫⁻ G, (errSet p₁ p₂).indicator (fun _ => (1 : ℝ≥0∞)) (G, q) ∂πG ∂(γ.prod γ) := by
            refine lintegral_congr fun q => ?_
            have hmq : MeasurableSet ((fun G => (G, q)) ⁻¹' errSet p₁ p₂) :=
              hm.preimage (measurable_id.prodMk measurable_const)
            rw [← lintegral_indicator_one hmq]
            rfl
    have hswap :
        ∑' p₁ : μ'.support, ∑' p₂ : μ'.support,
          (μ' p₁ * μ' p₂) * ∫⁻ G, (γ.prod γ) (Prod.mk G ⁻¹' errSet p₁ p₂) ∂πG =
        ∫⁻ q, ∫⁻ G, ∑' p₁ : μ'.support, ∑' p₂ : μ'.support,
          (μ' p₁ * μ' p₂) * (errSet p₁ p₂).indicator (fun _ => (1 : ℝ≥0∞)) (G, q)
          ∂πG ∂(γ.prod γ) := by
      simp_rw [hinner_eq]
      have hswap_gen : ∀ {ι α β : Type} [Countable ι] [MeasurableSpace α] [MeasurableSpace β]
          (μα : Measure α) (μβ : Measure β) [SFinite μα] [SFinite μβ]
          (F : ι → ι → α × β → ℝ≥0∞), (∀ i j, Measurable (F i j)) →
          ∑' i, ∑' j, ∫⁻ b, ∫⁻ a, F i j (a, b) ∂μα ∂μβ =
            ∫⁻ b, ∫⁻ a, ∑' i, ∑' j, F i j (a, b) ∂μα ∂μβ := by
        intro ι α β _ _ _ μα μβ _ _ F hFm
        have htsum_m : ∀ {γ : Type} [MeasurableSpace γ] (g : ι → γ → ℝ≥0∞),
            (∀ k, Measurable (g k)) → Measurable (fun x => ∑' k, g k x) := fun g hg => by
          simp_rw [tsum_eq_iSup_sum]
          exact Measurable.iSup fun s => Finset.measurable_sum s fun k _ => hg k
        have hinner : ∀ i : ι,
            ∑' j, ∫⁻ b, ∫⁻ a, F i j (a, b) ∂μα ∂μβ =
              ∫⁻ b, ∫⁻ a, ∑' j, F i j (a, b) ∂μα ∂μβ := by
          intro i
          rw [← lintegral_tsum fun j => (Measurable.lintegral_prod_left' (hFm i j)).aemeasurable]
          refine lintegral_congr fun b => ?_
          have hFm_b : ∀ j : ι, Measurable (fun a => F i j (a, b)) := fun j =>
            (hFm i j).comp (measurable_id.prodMk measurable_const)
          rw [← lintegral_tsum fun j => (hFm_b j).aemeasurable]
        simp_rw [hinner]
        rw [← lintegral_tsum fun i => (Measurable.lintegral_prod_left'
          (htsum_m (F i) (hFm i))).aemeasurable]
        refine lintegral_congr fun b => ?_
        have hsum_b : ∀ i : ι, Measurable (fun a => ∑' j, F i j (a, b)) := fun i =>
          htsum_m (fun j a => F i j (a, b))
            fun j => (hFm i j).comp (measurable_id.prodMk measurable_const)
        rw [← lintegral_tsum fun i => (hsum_b i).aemeasurable]
      have h1 : ∀ p₁ p₂ : μ'.support,
          (μ' p₁ * μ' p₂) *
            ∫⁻ q, ∫⁻ G, (errSet p₁ p₂).indicator (fun _ => (1 : ℝ≥0∞)) (G, q) ∂πG ∂(γ.prod γ) =
          ∫⁻ q, ∫⁻ G, (μ' p₁ * μ' p₂) *
            (errSet p₁ p₂).indicator (fun _ => (1 : ℝ≥0∞)) (G, q) ∂πG ∂(γ.prod γ) := by
        intro p₁ p₂
        rw [← lintegral_const_mul (μ' p₁ * μ' p₂) (Measurable.lintegral_prod_left'
          (measurable_const.indicator (herrSet_meas p₁ p₂)))]
        refine lintegral_congr fun q => ?_
        have hmq : Measurable fun G : Fin N → E =>
            (errSet p₁ p₂).indicator (fun _ => (1 : ℝ≥0∞)) (G, q) :=
          (measurable_const.indicator (herrSet_meas p₁ p₂)).comp
            (measurable_id.prodMk measurable_const)
        rw [← lintegral_const_mul (μ' p₁ * μ' p₂) hmq]
      simp_rw [h1]
      exact hswap_gen πG (γ.prod γ)
        (fun (p₁ p₂ : μ'.support) w =>
          (μ' p₁ * μ' p₂) * (errSet p₁ p₂).indicator (fun _ => (1 : ℝ≥0∞)) w)
        (fun p₁ p₂ => measurable_const.mul (measurable_const.indicator (herrSet_meas p₁ p₂)))
    rw [hswap]
    calc ∫⁻ q, ∫⁻ G, ∑' p₁ : μ'.support, ∑' p₂ : μ'.support,
            (μ' p₁ * μ' p₂) * (errSet p₁ p₂).indicator (fun _ => (1 : ℝ≥0∞)) (G, q)
            ∂πG ∂(γ.prod γ)
        ≤ ∫⁻ _q, ENNReal.ofReal (21 / 10 ^ 9 : ℝ) ∂(γ.prod γ) := lintegral_mono hpointwise
      _ = ENNReal.ofReal (21 / 10 ^ 9 : ℝ) := by rw [lintegral_const, measure_univ, mul_one]
  have hexists_p : ∃ (p₁ p₂ : μ'.support),
      ∫⁻ G, (γ.prod γ) (Prod.mk G ⁻¹' errSet p₁ p₂) ∂πG ≤ ENNReal.ofReal (21 / 10 ^ 9 : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hgt : ENNReal.ofReal (21 / 10 ^ 9 : ℝ) <
        ∑' p₁ : μ'.support, ∑' p₂ : μ'.support,
          (μ' p₁ * μ' p₂) * ∫⁻ G, (γ.prod γ) (Prod.mk G ⁻¹' errSet p₁ p₂) ∂πG := by
      have hnonempty : Nonempty μ'.support := by
        obtain ⟨p, hp⟩ := μ'.support_nonempty
        exact ⟨⟨p, hp⟩⟩
      obtain ⟨p₀⟩ := hnonempty
      have hterm_lt :
          (μ' p₀ * μ' p₀) * ENNReal.ofReal (21 / 10 ^ 9 : ℝ) <
            (μ' p₀ * μ' p₀) * ∫⁻ G, (γ.prod γ) (Prod.mk G ⁻¹' errSet p₀ p₀) ∂πG := by
        have hpos : μ' p₀ * μ' p₀ ≠ 0 :=
          mul_ne_zero ((PMF.mem_support_iff _ _).mp p₀.2) ((PMF.mem_support_iff _ _).mp p₀.2)
        have htop : μ' p₀ * μ' p₀ ≠ ⊤ :=
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
        simpa only [mul_comm] using ENNReal.mul_lt_mul_left hpos htop (hnone p₀ p₀)
      have hinner_const : ∀ p₁ : μ'.support,
          ∑' p₂ : μ'.support, (μ' p₁ * μ' p₂) * ENNReal.ofReal (21 / 10 ^ 9 : ℝ) =
            μ' p₁ * ENNReal.ofReal (21 / 10 ^ 9 : ℝ) := by
        intro p₁
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, htsum1, mul_one]
      have hsum_eq :
          ENNReal.ofReal (21 / 10 ^ 9 : ℝ) =
          ∑' p₁ : μ'.support, ∑' p₂ : μ'.support,
            (μ' p₁ * μ' p₂) * ENNReal.ofReal (21 / 10 ^ 9 : ℝ) := by
        simp_rw [hinner_const, ENNReal.tsum_mul_right, htsum1, one_mul]
      rw [hsum_eq]
      refine ENNReal.tsum_lt_tsum (i := p₀) (by
        have : ∑' p₁ : μ'.support, ∑' p₂ : μ'.support,
            (μ' p₁ * μ' p₂) * ENNReal.ofReal (21 / 10 ^ 9 : ℝ) =
            ENNReal.ofReal (21 / 10 ^ 9 : ℝ) := hsum_eq.symm
        rw [this]; exact ENNReal.ofReal_ne_top)
        (fun p₁ => tsum_le_tsum fun p₂ => by gcongr; exact (hnone p₁ p₂).le)
        (ENNReal.tsum_lt_tsum (i := p₀) (by
          rw [hinner_const]
          exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top)
          (fun p₂ => by gcongr; exact (hnone p₀ p₂).le) hterm_lt)
    exact not_lt_of_ge htonelli hgt
  rcases hexists_p with ⟨p₁, p₂, hp_le⟩
  have hexists_G : ∃ G : Fin N → E,
      (γ.prod γ) (Prod.mk G ⁻¹' errSet p₁ p₂) ≤ ENNReal.ofReal (21 / 10 ^ 9 : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hgt : ENNReal.ofReal (21 / 10 ^ 9 : ℝ) <
        ∫⁻ G, (γ.prod γ) (Prod.mk G ⁻¹' errSet p₁ p₂) ∂πG := by
      have hg_meas : Measurable fun G : Fin N → E => (γ.prod γ) (Prod.mk G ⁻¹' errSet p₁ p₂) := by
        have heq : (fun G : Fin N → E => (γ.prod γ) (Prod.mk G ⁻¹' errSet p₁ p₂)) =
            fun G => ∫⁻ q, (errSet p₁ p₂).indicator (fun _ => (1 : ℝ≥0∞)) (G, q) ∂(γ.prod γ) := by
          funext G
          have hmg : MeasurableSet (Prod.mk G ⁻¹' errSet p₁ p₂) :=
            (herrSet_meas p₁ p₂).preimage (measurable_const.prodMk measurable_id)
          rw [← lintegral_indicator_one hmg]
          rfl
        rw [heq]
        exact Measurable.lintegral_prod_right' (measurable_const.indicator (herrSet_meas p₁ p₂))
      calc ENNReal.ofReal (21 / 10 ^ 9 : ℝ)
          = ∫⁻ _G, ENNReal.ofReal (21 / 10 ^ 9 : ℝ) ∂πG := by
            rw [lintegral_const, measure_univ, mul_one]
        _ < ∫⁻ G, (γ.prod γ) (Prod.mk G ⁻¹' errSet p₁ p₂) ∂πG :=
            lintegral_strict_mono (IsProbabilityMeasure.ne_zero πG) hg_meas.aemeasurable
              (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top)
              (ae_of_all _ fun G => hnone G)
    exact not_lt_of_ge hp_le hgt
  rcases hexists_G with ⟨G, hG_le⟩
  have herr_Q :
      (γ.prod γ).real {p | p ∈ gortZ0 n ∧ (Q G p₁ p₂).run p.1 p.2 = true} +
        (γ.prod γ).real {p | p ∈ gortZ1 n ∧ (Q G p₁ p₂).run p.1 p.2 = false} ≤ 1 / 40000000 := by
    have hpre : Prod.mk G ⁻¹' errSet p₁ p₂ =
        {p | p ∈ gortZ0 n ∧ (Q G p₁ p₂).run p.1 p.2 = true} ∪
        {p | p ∈ gortZ1 n ∧ (Q G p₁ p₂).run p.1 p.2 = false} := by
      ext p; rfl
    have hdisj : Disjoint
        {p | p ∈ gortZ0 n ∧ (Q G p₁ p₂).run p.1 p.2 = true}
        {p | p ∈ gortZ1 n ∧ (Q G p₁ p₂).run p.1 p.2 = false} :=
      (disjoint_gortZ0_gortZ1 (by omega)).mono (fun _ h => h.1) (fun _ h => h.1)
    have hmeas1 : MeasurableSet {p | p ∈ gortZ1 n ∧ (Q G p₁ p₂).run p.1 p.2 = false} := by
      have h1 : MeasurableSet (Prod.mk G ⁻¹' errSet p₁ p₂) :=
        (herrSet_meas p₁ p₂).preimage (measurable_const.prodMk measurable_id)
      rw [hpre] at h1
      have : {p | p ∈ gortZ1 n ∧ (Q G p₁ p₂).run p.1 p.2 = false} =
          ({p | p ∈ gortZ0 n ∧ (Q G p₁ p₂).run p.1 p.2 = true} ∪
            {p | p ∈ gortZ1 n ∧ (Q G p₁ p₂).run p.1 p.2 = false}) ∩ gortZ1 n := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
        constructor
        · intro h; exact ⟨Or.inr h, h.1⟩
        · rintro ⟨⟨h0, _⟩ | h, h1⟩
          · exact absurd h1 (Set.disjoint_left.mp (disjoint_gortZ0_gortZ1 (by omega)) h0)
          · exact h
      rw [this]
      exact h1.inter (measurableSet_gortZ1 n)
    have hsum_enn :
        (γ.prod γ) {p | p ∈ gortZ0 n ∧ (Q G p₁ p₂).run p.1 p.2 = true} +
          (γ.prod γ) {p | p ∈ gortZ1 n ∧ (Q G p₁ p₂).run p.1 p.2 = false} ≤
        ENNReal.ofReal (21 / 10 ^ 9 : ℝ) := by
      rw [← measure_union hdisj hmeas1, ← hpre]
      exact hG_le
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_enn
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_ofReal (by norm_num)] at hto
    have hnum : (21 / 10 ^ 9 : ℝ) ≤ 1 / 40000000 := by norm_num
    exact hto.trans hnum
  have hdepth_ge : n / 40 ≤ (Q G p₁ p₂).depth :=
    gort_protocol_depth_ge hn1000 (Q G p₁ p₂) (hQ_meas G p₁ p₂).leaf_measurable herr_Q
  have hdepth_le : (Q G p₁ p₂).depth ≤ 4 * r * d := hQ_depth G p₁ p₂ p₁.2 p₂.2
  have hchain : m ≤ 2 * 10 ^ 10 * (4 * r * d) := by
    have : n / 40 ≤ 4 * r * d := hdepth_ge.trans hdepth_le
    omega
  have hchainR : (m : ℝ) ≤ (8 * 10 ^ 10 : ℝ) * (r : ℝ) * (d : ℝ) := by
    have : m ≤ (8 * 10 ^ 10) * r * d := by
      calc m ≤ 2 * 10 ^ 10 * (4 * r * d) := hchain
        _ = (8 * 10 ^ 10) * r * d := by ring
    exact_mod_cast this
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  nlinarith

end Papers.arxiv_2604_18014
