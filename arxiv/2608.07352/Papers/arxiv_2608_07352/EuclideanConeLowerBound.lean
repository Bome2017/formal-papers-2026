module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadley Black, Geelon So, "Learning
   Nearest-Neighbor Maps from Adaptive Queries", arXiv:2608.07352,
   https://arxiv.org/abs/2608.07352. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07352.EuclideanConeHelper

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Multiplicative Lower Bound in the Euclidean Cone (`thm:lower-bound-cone`)

This module formalizes the Pascal direct-sum lower bound in the Euclidean cone from Section 3.2
(`sec:LB-cone`) and Theorem `thm:lower-bound-nice-domains` of arXiv:2608.07352:

* `lower_bound_cone` (Theorem `thm:lower-bound-cone`): holds unconditionally for all $d \ge 2$,
  $0 < h \le \infty$, and $n \ge 4$, yielding $c_1 n \exp(c_2 d)$ queries (via Pascal direct-sum
  over $k = \lfloor n / 4 \rfloor$ scaled truncated cones for $d \ge 3$ and the 1D sentinel-block
  bound `segment_lower_bound_inner` on $[0, h_0] \times \{0\}$ for $d = 2$).
* `lower_bound_nice_cone` (Theorem `thm:lower-bound-nice-domains`, bullet 2) and
  `lower_bound_nice_domains` (Theorem `thm:lower-bound-nice-domains`, combined): for all $d \ge 2$
  and $n \ge 2$ on the closed unit ball and unit-height cone $C_d = C_d^1$.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2608_07352

/-! ### Theorem `thm:lower-bound-cone` and Theorem `thm:lower-bound-nice-domains` -/

section ConeDirectSum

/-- Measurability of a multi-block `blockOracle` over `Fin k` blocks. -/
private theorem measurable_blockOracle_fin {K A Y : Type*} [MeasurableSpace K]
    [MeasurableSpace A] [MeasurableSpace Y] {k : ℕ}
    {baseOracle : K → Y} {blockOf : K → Option (Fin k)}
    {Hits : Fin k → K → A → Prop} [∀ i q a, Decidable (Hits i q a)]
    {hitAns : Fin k → A → Y}
    (hbase : Measurable baseOracle)
    (hblk : ∀ i : Fin k, MeasurableSet {q : K | blockOf q = some i})
    (hHits : ∀ i : Fin k, MeasurableSet {z : K × A | Hits i z.1 z.2})
    (hhitAns : ∀ i : Fin k, Measurable (hitAns i)) :
    Measurable (Function.uncurry (blockOracle baseOracle blockOf Hits hitAns)) := by
  classical
  have hfin_ite : ∀ s : Finset (Fin k),
      Measurable fun z : (Fin k → A) × K ↦
        match blockOf z.2 with
        | none => baseOracle z.2
        | some i =>
          if i ∈ s then (if Hits i z.2 (z.1 i) then hitAns i (z.1 i) else baseOracle z.2)
          else baseOracle z.2 := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have : (fun z : (Fin k → A) × K ↦ match blockOf z.2 with
          | none => baseOracle z.2
          | some i => if i ∈ (∅ : Finset (Fin k)) then
              (if Hits i z.2 (z.1 i) then hitAns i (z.1 i) else baseOracle z.2)
            else baseOracle z.2) = fun z ↦ baseOracle z.2 := by
        funext z; cases blockOf z.2 <;> simp
      rw [this]
      exact hbase.comp measurable_snd
    | insert a s ha ih =>
      have hset : MeasurableSet {z : (Fin k → A) × K | blockOf z.2 = some a} :=
        (hblk a).preimage measurable_snd
      have hhit_a : MeasurableSet {z : (Fin k → A) × K | Hits a z.2 (z.1 a)} :=
        (hHits a).preimage (measurable_snd.prodMk ((measurable_pi_apply a).comp measurable_fst))
      have hbr_a : Measurable fun z : (Fin k → A) × K ↦
          if Hits a z.2 (z.1 a) then hitAns a (z.1 a) else baseOracle z.2 :=
        Measurable.ite hhit_a
          ((hhitAns a).comp ((measurable_pi_apply a).comp measurable_fst))
          (hbase.comp measurable_snd)
      have hpiece :
          (fun z : (Fin k → A) × K ↦ match blockOf z.2 with
            | none => baseOracle z.2
            | some i => if i ∈ insert a s then
                (if Hits i z.2 (z.1 i) then hitAns i (z.1 i) else baseOracle z.2)
              else baseOracle z.2) =
          Set.piecewise {z : (Fin k → A) × K | blockOf z.2 = some a}
            (fun z ↦ if Hits a z.2 (z.1 a) then hitAns a (z.1 a) else baseOracle z.2)
            (fun z ↦ match blockOf z.2 with
              | none => baseOracle z.2
              | some i => if i ∈ s then
                  (if Hits i z.2 (z.1 i) then hitAns i (z.1 i) else baseOracle z.2)
                else baseOracle z.2) := by
        funext z
        by_cases hza : blockOf z.2 = some a
        · simp [Set.piecewise, hza]
        · simp only [Set.piecewise, mem_ofPred_eq, hza, ite_false]
          cases hbz : blockOf z.2 with
          | none => rfl
          | some i =>
            have hia : i ≠ a := fun h ↦ hza (hbz.trans (congrArg some h))
            simp [Finset.mem_insert, hia]
      rw [hpiece]
      exact Measurable.piecewise hset hbr_a ih
  have heq : Function.uncurry (blockOracle baseOracle blockOf Hits hitAns) = fun z ↦
      match blockOf z.2 with
      | none => baseOracle z.2
      | some i => if i ∈ (Finset.univ : Finset (Fin k)) then
          (if Hits i z.2 (z.1 i) then hitAns i (z.1 i) else baseOracle z.2)
        else baseOracle z.2 := by
    funext ⟨u, q⟩
    cases hq : blockOf q <;> simp [Function.uncurry, blockOracle_eq, hq]
  rw [heq]
  exact hfin_ite Finset.univ

/-- Arithmetic deduction from the Pascal-binomial direct-sum bound to the multiplicative
`n * c₀ ^ (d / 2)` lower bound. -/
private theorem cone_direct_sum_arith {d n M : ℕ} (hd1 : 1 ≤ d) (hn : 4 ≤ n)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hp_le : (1 / 10 : ℝ) ≤ (Nat.choose M (n / 4) : ℝ) *
      (sphericalCapConst τ * (1 - τ ^ 2) ^ (((d - 1 : ℕ) : ℝ) / 2)) ^ (n / 4)) :
    (1 / (210 * sphericalCapConst τ * (1 - τ ^ 2)⁻¹)) * (n : ℝ) *
        (1 - τ ^ 2)⁻¹ ^ ((d : ℝ) / 2) ≤ (M : ℝ) := by
  let k : ℕ := n / 4
  have hk_pos : 1 ≤ k := by omega
  have h1τ2_pos : 0 < 1 - τ ^ 2 := by nlinarith
  have hsc_pos : 0 < sphericalCapConst τ := sphericalCapConst_pos hτ0
  set pCap : ℝ := sphericalCapConst τ * (1 - τ ^ 2) ^ (((d - 1 : ℕ) : ℝ) / 2)
  have hpCap_pos : 0 < pCap := mul_pos hsc_pos (by positivity)
  have hexp_le := choose_mul_pow_le_exp_pow (M := M) (k := k) (p := pCap) hk_pos hpCap_pos.le
  have hpow_le : (1 / 10 : ℝ) ≤ (Real.exp 1 * (M : ℝ) * pCap / (k : ℝ)) ^ k :=
    hp_le.trans hexp_le
  have hbase_le : (1 / 10 : ℝ) ≤ Real.exp 1 * (M : ℝ) * pCap / (k : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hx1 : Real.exp 1 * (M : ℝ) * pCap / (k : ℝ) ≤ 1 := by linarith
    have hpow := pow_le_pow_of_le_one (by positivity) hx1 hk_pos
    rw [pow_one] at hpow
    linarith
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have h1 : (k : ℝ) ≤ 30 * (M : ℝ) * pCap := by
    have hmul := (le_div_iff₀ hkposR).mp hbase_le
    have h2 : Real.exp 1 * (M : ℝ) * pCap ≤ 3 * (M : ℝ) * pCap := by
      have : Real.exp 1 * ((M : ℝ) * pCap) ≤ 3 * ((M : ℝ) * pCap) :=
        mul_le_mul_of_nonneg_right he3.le (by positivity)
      linarith
    linarith
  have hn7k : (n : ℝ) ≤ 7 * (k : ℝ) := by
    have : n ≤ 7 * k := by dsimp only [k]; omega
    exact_mod_cast this
  set c₀ : ℝ := (1 - τ ^ 2)⁻¹
  have hc₀_gt1 : 1 < c₀ := one_lt_inv₀ h1τ2_pos |>.mpr (by nlinarith)
  have hc₀_pos : 0 < c₀ := by linarith
  have hpow_rel : (1 - τ ^ 2) ^ (((d - 1 : ℕ) : ℝ) / 2) * c₀ ^ ((d : ℝ) / 2) ≤ c₀ := by
    have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
    rw [hd_sub]
    have h1' : (1 - τ ^ 2) ^ (((d : ℝ) - 1) / 2) = c₀ ^ (-(((d : ℝ) - 1) / 2)) := by
      dsimp only [c₀]
      rw [Real.inv_rpow h1τ2_pos.le, Real.rpow_neg h1τ2_pos.le, inv_inv]
    rw [h1', ← Real.rpow_add hc₀_pos]
    have hexp_half : -(((d : ℝ) - 1) / 2) + (d : ℝ) / 2 = 1 / 2 := by ring
    rw [hexp_half]
    calc
      c₀ ^ ((1 : ℝ) / 2) ≤ c₀ ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hc₀_gt1.le (by norm_num)
      _ = c₀ := Real.rpow_one c₀
  have hfinal : (n : ℝ) * c₀ ^ ((d : ℝ) / 2) ≤ 210 * sphericalCapConst τ * c₀ * (M : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right
      (hn7k.trans (by linarith : 7 * (k : ℝ) ≤ 210 * (M : ℝ) * pCap))
      (by positivity : (0 : ℝ) ≤ c₀ ^ ((d : ℝ) / 2))
    calc
      (n : ℝ) * c₀ ^ ((d : ℝ) / 2)
          ≤ (210 * (M : ℝ) * pCap) * c₀ ^ ((d : ℝ) / 2) := hmul
      _ = (210 * (M : ℝ) * sphericalCapConst τ) *
            ((1 - τ ^ 2) ^ (((d - 1 : ℕ) : ℝ) / 2) * c₀ ^ ((d : ℝ) / 2)) := by
            dsimp only [pCap]; ring
      _ ≤ (210 * (M : ℝ) * sphericalCapConst τ) * c₀ :=
            mul_le_mul_of_nonneg_left hpow_rel (by positivity)
      _ = 210 * sphericalCapConst τ * c₀ * (M : ℝ) := by ring
  have hden_pos : 0 < 210 * sphericalCapConst τ * c₀ :=
    mul_pos (mul_pos (by norm_num) hsc_pos) hc₀_pos
  rw [mul_assoc, one_div_mul_eq_div, div_le_iff₀ hden_pos]
  linarith

/-- Basic positivity and `< 1` bounds for the cone spherical-cap threshold
`τ = 1 / (2 * (1 + coneGamma))`. -/
private theorem coneTau_bounds :
    let τ : ℝ := 1 / (2 * (1 + coneGamma))
    0 < τ ∧ τ < 1 ∧ 0 < 1 - τ ^ 2 := by
  intro τ
  have hτ0 : 0 < τ := by
    have := coneGamma_pos; dsimp only [τ]; positivity
  have hτ1 : τ < 1 := by
    have := coneGamma_pos; dsimp only [τ]
    rw [div_lt_one (by positivity)]; linarith
  exact ⟨hτ0, hτ1, by nlinarith⟩

/-- Helper: base-`c₀` multiplicative lower bound on any cone `C_d^h` (`d ≥ 3`, `0 < h ≤ ∞`,
`n ≥ 4`), via Pascal direct sum over `k = ⌊n / 4⌋` disjoint scaled truncated cones `α_i T_d`. -/
private theorem lower_bound_cone_dim_ge_three {d n : ℕ} (hd : 3 ≤ d) (hn : 4 ≤ n)
    {h : WithTop ℝ} (hh : (0 : WithTop ℝ) < h)
    {Ω : Type*} [MeasurableSpace Ω]
    (R : RandomizedQueryAlg Ω (euclideanCone d h) (EuclideanSpace ℝ (Fin d))
      (FinSeq (EuclideanSpace ℝ (Fin d))))
    (M : ℕ) (hR : R.IsMeasurable)
    (hrec : ∀ (H : Set (EuclideanSpace ℝ (Fin d)))
      (o : euclideanCone d h → EuclideanSpace ℝ (Fin d)),
      H ⊆ euclideanCone d h → H.Finite → H.ncard = n →
      IsNearestNeighborMap (euclideanCone d h) H o →
      R.QueryBound o M ∧
      ENNReal.ofReal (1 / 10 : ℝ) ≤ R.prob {ω | ∃ out : FinSeq (EuclideanSpace ℝ (Fin d)),
        (R.alg ω).Outputs o out ∧ out.toSet = H}) :
    let τ : ℝ := 1 / (2 * (1 + coneGamma))
    (1 / (210 * sphericalCapConst τ * (1 - τ ^ 2)⁻¹)) * (n : ℝ) *
        (1 - τ ^ 2)⁻¹ ^ ((d : ℝ) / 2) ≤ (M : ℝ) := by
  classical
  intro τ
  let E := EuclideanSpace ℝ (Fin d)
  let E' := EuclideanSpace ℝ (Fin (d - 1))
  let K : Set E := euclideanCone d h
  have _ : IsProbabilityMeasure R.prob := R.isProbabilityMeasure
  have hd1 : 1 ≤ d := by omega
  have hd' : 2 ≤ d - 1 := by omega
  have _ : Nontrivial E' := by
    have : Nontrivial (Fin (d - 1)) := Fin.nontrivial_iff_two_le.mpr hd'
    exact inferInstance
  let ν : Measure (Metric.sphere (0 : E') 1) := TauCeti.Probability.uniformSphereMeasure E'
  have _ : IsProbabilityMeasure ν := TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  have hAtomless : ∀ a : Metric.sphere (0 : E') 1, ν {a} = 0 := fun a ↦
    uniformSphereMeasure_singleton_eq_zero (by rw [finrank_euclideanSpace_fin]; exact hd') a
  -- Extract a finite positive height `h₀ ≤ h`.
  have hex_h₀ : ∃ h₀ : ℝ, 0 < h₀ ∧ (h₀ : WithTop ℝ) ≤ h := by
    cases h with
    | top => exact ⟨1, zero_lt_one, le_top⟩
    | coe r =>
      have hr : 0 < r := WithTop.coe_lt_coe.mp hh
      exact ⟨r, hr, le_rfl⟩
  obtain ⟨h₀, hh₀_pos, hh₀_le⟩ := hex_h₀
  -- Define `k = n / 4 ≥ 1` geometrically spaced scales `α_i` with ratio `7`
  -- (`7 * (1 - γ⁻¹) > 1 + γ`), plus `r = n - 4 * k` axis padding points below `α_0 * (1 - γ⁻¹)`.
  let k : ℕ := n / 4
  have hk_pos : 1 ≤ k := by omega
  let r : ℕ := n - 4 * k
  have h4kr : 4 * k + r = n := by omega
  have hratio : 1 + coneGamma < 7 * (1 - coneGamma⁻¹) := by
    rw [coneGamma_inv, coneGamma_eq_one_add_sqrt_two]
    have hsq : Real.sqrt 2 < 3 / 2 := by
      have := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)
      rwa [Real.sqrt_sq (by norm_num)] at this
    linarith
  have h1g_pos : 0 < 1 + coneGamma := by linarith [coneGamma_pos]
  let α : Fin k → ℝ := fun i ↦ (h₀ / (2 * (1 + coneGamma))) * ((1 : ℝ) / 7) ^ (k - 1 - i.val)
  have hα_pos : ∀ i : Fin k, 0 < α i := fun i ↦ by dsimp only [α]; positivity
  have hα_top : ∀ i : Fin k, α i * (1 + coneGamma) ≤ h₀ / 2 := fun i ↦ by
    have hpow_le : ((1 : ℝ) / 7) ^ (k - 1 - i.val) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [α]
    have h1 : (h₀ / (2 * (1 + coneGamma))) * ((1 : ℝ) / 7) ^ (k - 1 - i.val) * (1 + coneGamma) =
        (h₀ / 2) * ((1 : ℝ) / 7) ^ (k - 1 - i.val) := by
      field_simp [h1g_pos.ne']
    rw [h1]
    nlinarith
  have hα_sep : ∀ {i j : Fin k}, i.val < j.val →
      α i * (1 + coneGamma) < α j * (1 - coneGamma⁻¹) := by
    intro i j hij
    have hexp : k - 1 - i.val = (k - 1 - j.val) + (j.val - i.val) := by omega
    have hpow : ((1 : ℝ) / 7) ^ (k - 1 - i.val) ≤
        ((1 : ℝ) / 7) * ((1 : ℝ) / 7) ^ (k - 1 - j.val) := by
      rw [hexp, pow_add, mul_comm]
      have hge1 : 1 ≤ j.val - i.val := by omega
      have h1 : ((1 : ℝ) / 7) ^ (j.val - i.val) ≤ ((1 : ℝ) / 7) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hge1
      rw [pow_one] at h1
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hα_le : 7 * α i ≤ α j := by
      dsimp only [α]
      have hmul := mul_le_mul_of_nonneg_left hpow
        (by positivity : 0 ≤ h₀ / (2 * (1 + coneGamma)))
      linarith
    have hpos_i := hα_pos i
    have hpos_lo := one_sub_coneGamma_inv_pos
    nlinarith
  -- Fixed points: `3 * k` cone sentinels (`α_i • x_L`, `α_i • x_R`, `α_i • x_O`) + `r` padding pts.
  let mFix : ℕ := 3 * k + r
  have hmFix_pos : 0 < mFix := by omega
  let α0 : ℝ := α ⟨0, by omega⟩
  have hα0_pos : 0 < α0 := hα_pos ⟨0, by omega⟩
  let padPt : Fin r → E := fun j ↦
    coneVec (((j.val : ℝ) / 4) * (α0 * (1 - coneGamma⁻¹))) 0
  let sentPt : Fin k → Fin 3 → E := fun i t ↦
    match t.val with
    | 0 => α i • coneXL d
    | 1 => α i • coneXR d
    | _ => α i • coneXO d
  let fixPts : Fin mFix → E := fun idx ↦
    if h1 : idx.val < 3 * k then
      sentPt ⟨idx.val / 3, by omega⟩ ⟨idx.val % 3, Nat.mod_lt _ (by omega)⟩
    else padPt ⟨idx.val - 3 * k, by omega⟩
  have hfix_sent : ∀ (i : Fin k) (t : Fin 3),
      fixPts ⟨3 * i.val + t.val, by omega⟩ = sentPt i t := fun i t ↦ by
    have hlt : 3 * i.val + t.val < 3 * k := by omega
    dsimp only [fixPts]
    simp only [hlt, ↓reduceDIte]
    have hdiv : (3 * i.val + t.val) / 3 = i.val := by omega
    have hmod : (3 * i.val + t.val) % 3 = t.val := by omega
    congr 1
    · exact Fin.ext hdiv
    · exact Fin.ext hmod
  have hfix_pad : ∀ j : Fin r, fixPts ⟨3 * k + j.val, by omega⟩ = padPt j := fun j ↦ by
    have hge : ¬ 3 * k + j.val < 3 * k := by omega
    dsimp only [fixPts]
    simp only [hge, ↓reduceDIte]
    exact congrArg padPt (Fin.ext (by dsimp; omega))
  have hfix_height_pad : ∀ j : Fin r,
      0 ≤ coneHeight (padPt j) ∧ coneHeight (padPt j) < α0 * (1 - coneGamma⁻¹) := fun j ↦ by
    dsimp only [padPt]
    rw [coneHeight_coneVec hd1]
    have hj : (j.val : ℝ) < 4 := by exact_mod_cast (by omega : j.val < 4)
    have hlo := one_sub_coneGamma_inv_pos
    have hprod_pos : 0 < α0 * (1 - coneGamma⁻¹) := mul_pos hα0_pos hlo
    have hdiv_lt : (j.val : ℝ) / 4 < 1 := by linarith
    refine ⟨by positivity, ?_⟩
    nlinarith
  have hfix_tail_zero : ∀ idx : Fin mFix, coneTail (fixPts idx) = 0 := fun idx ↦ by
    dsimp only [fixPts]
    split_ifs with hlt
    · generalize (⟨idx.val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = t
      fin_cases t <;>
        simp [sentPt, coneTail_smul, coneTail_coneXL, coneTail_coneXR, coneTail_coneXO]
    · simp [padPt, coneTail_coneVec]
  -- Hidden set `Hseq u = fixPts ++ [α_i • coneXU (u i)]`, size `mFix + k = 4k + r = n`.
  let Hseq : (Fin k → Metric.sphere (0 : E') 1) → FinSeq E := fun u ↦
    FinSeq.append ⟨mFix, fixPts⟩ ⟨k, fun i ↦ α i • coneXU (u i)⟩
  have hH_toSet : ∀ u, (Hseq u).toSet =
      Set.range fixPts ∪ Set.range (fun i : Fin k ↦ α i • coneXU (u i)) := fun u ↦ by
    ext x
    rw [show (Hseq u).toSet =
      (FinSeq.append ⟨mFix, fixPts⟩ ⟨k, fun i ↦ α i • coneXU (u i)⟩).toSet from rfl,
      FinSeq.mem_toSet_append]
    simp only [FinSeq.mem_toSet_iff, mem_union, mem_range]
  have hfix_inj : Function.Injective fixPts := by
    -- All `3 * k + r` fixed points have strictly distinct `coneHeight`!
    have hsent_h : ∀ (i : Fin k) (t : Fin 3),
        coneHeight (sentPt i t) = ![α i * (1 - coneGamma⁻¹), α i * (1 + coneGamma), α i] t :=
      fun i t ↦ by
        fin_cases t <;>
          simp [sentPt, coneHeight_smul, coneHeight_coneXL hd1, coneHeight_coneXR hd1,
            coneHeight_coneXO hd1]
    have hsent_in : ∀ (i : Fin k) (t : Fin 3),
        α i * (1 - coneGamma⁻¹) ≤ coneHeight (sentPt i t) ∧
          coneHeight (sentPt i t) ≤ α i * (1 + coneGamma) := fun i t ↦ by
      rw [hsent_h]
      have hαi := hα_pos i
      have h1 : 1 - coneGamma⁻¹ < 1 := by linarith [inv_pos.mpr coneGamma_pos]
      have h2 : (1 : ℝ) < 1 + coneGamma := by linarith [coneGamma_pos]
      fin_cases t
      · exact ⟨le_rfl, by simp; nlinarith⟩
      · exact ⟨by simp; nlinarith, le_rfl⟩
      · exact ⟨by simp; nlinarith, by simp; nlinarith⟩
    have hsent_inj : ∀ (i : Fin k) (t₁ t₂ : Fin 3),
        coneHeight (sentPt i t₁) = coneHeight (sentPt i t₂) → t₁ = t₂ := by
      intro i t₁ t₂ h
      rw [hsent_h, hsent_h] at h
      have hαi := hα_pos i
      have h1 : 1 - coneGamma⁻¹ < 1 := by linarith [inv_pos.mpr coneGamma_pos]
      have h2 : (1 : ℝ) < 1 + coneGamma := by linarith [coneGamma_pos]
      fin_cases t₁ <;> fin_cases t₂ <;> first | rfl | (exfalso; simp [hαi.ne'] at h; linarith)
    intro a b heq
    have hh_eq := congrArg coneHeight heq
    by_cases ha : a.val < 3 * k
    · by_cases hb : b.val < 3 * k
      · dsimp only [fixPts] at hh_eq
        simp only [ha, hb, ↓reduceDIte] at hh_eq
        set ia : Fin k := ⟨a.val / 3, by omega⟩
        set ta : Fin 3 := ⟨a.val % 3, Nat.mod_lt _ (by omega)⟩
        set ib : Fin k := ⟨b.val / 3, by omega⟩
        set tb : Fin 3 := ⟨b.val % 3, Nat.mod_lt _ (by omega)⟩
        have hia_ib : ia = ib := by
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · linarith [(hsent_in ia ta).2, (hsent_in ib tb).1, hα_sep hlt]
          · linarith [(hsent_in ib tb).2, (hsent_in ia ta).1, hα_sep hgt]
        have hta_tb : ta = tb := by
          rw [hia_ib] at hh_eq
          exact hsent_inj ib ta tb hh_eq
        have hdiv : a.val / 3 = b.val / 3 := congrArg Fin.val hia_ib
        have hmod : a.val % 3 = b.val % 3 := congrArg Fin.val hta_tb
        exact Fin.ext (by omega)
      · exfalso
        dsimp only [fixPts] at hh_eq
        simp only [ha, hb, ↓reduceDIte] at hh_eq
        set ia : Fin k := ⟨a.val / 3, by omega⟩
        have hge0 : α0 * (1 - coneGamma⁻¹) ≤ α ia * (1 - coneGamma⁻¹) := by
          rcases Nat.eq_zero_or_pos ia.val with h0 | hpos
          · have : ia = ⟨0, by omega⟩ := Fin.ext h0; rw [this]
          · have h1 := hα_sep (i := ⟨0, by omega⟩) (j := ia) hpos
            have h2 : 1 - coneGamma⁻¹ < 1 + coneGamma := by
              have := inv_pos.mpr coneGamma_pos; have := coneGamma_pos; linarith
            nlinarith [hα0_pos]
        linarith [(hsent_in ia ⟨a.val % 3, Nat.mod_lt _ (by omega)⟩).1,
          (hfix_height_pad ⟨b.val - 3 * k, by omega⟩).2]
    · by_cases hb : b.val < 3 * k
      · exfalso
        dsimp only [fixPts] at hh_eq
        simp only [ha, hb, ↓reduceDIte] at hh_eq
        set ib : Fin k := ⟨b.val / 3, by omega⟩
        have hge0 : α0 * (1 - coneGamma⁻¹) ≤ α ib * (1 - coneGamma⁻¹) := by
          rcases Nat.eq_zero_or_pos ib.val with h0 | hpos
          · have : ib = ⟨0, by omega⟩ := Fin.ext h0; rw [this]
          · have h1 := hα_sep (i := ⟨0, by omega⟩) (j := ib) hpos
            have h2 : 1 - coneGamma⁻¹ < 1 + coneGamma := by
              have := inv_pos.mpr coneGamma_pos; have := coneGamma_pos; linarith
            nlinarith [hα0_pos]
        linarith [(hsent_in ib ⟨b.val % 3, Nat.mod_lt _ (by omega)⟩).1,
          (hfix_height_pad ⟨a.val - 3 * k, by omega⟩).2]
      · dsimp only [fixPts, padPt] at hh_eq
        simp only [ha, hb, ↓reduceDIte, coneHeight_coneVec hd1] at hh_eq
        have hpos : 0 < α0 * (1 - coneGamma⁻¹) := mul_pos hα0_pos one_sub_coneGamma_inv_pos
        have h1 := mul_right_cancel₀ hpos.ne' hh_eq
        have h2 : ((a.val - 3 * k : ℕ) : ℝ) = ((b.val - 3 * k : ℕ) : ℝ) := by linarith
        have h3 : a.val - 3 * k = b.val - 3 * k := by exact_mod_cast h2
        exact Fin.ext (by omega)
  have hH_sub : ∀ u, (Hseq u).toSet ⊆ K := by
    intro u x hx
    rw [hH_toSet] at hx
    rcases hx with ⟨idx, rfl⟩ | ⟨i, rfl⟩
    · dsimp only [K, fixPts]
      rw [mem_euclideanCone]
      split_ifs with hlt
      · set i : Fin k := ⟨idx.val / 3, by omega⟩
        have hmem_T :
            ∃ y ∈ truncatedCone d, α i • y = sentPt i ⟨idx.val % 3, Nat.mod_lt _ (by omega)⟩ := by
          generalize (⟨idx.val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = t
          fin_cases t
          · exact ⟨coneXL d, coneXL_mem_truncatedCone hd1, rfl⟩
          · exact ⟨coneXR d, coneXR_mem_truncatedCone hd1, rfl⟩
          · exact ⟨coneXO d, coneXO_mem_truncatedCone hd1, rfl⟩
        obtain ⟨y, hy, hy_eq⟩ := hmem_T
        rw [mem_truncatedCone] at hy
        rw [← hy_eq, coneHeight_smul, coneTail_smul, norm_smul,
          Real.norm_of_nonneg (hα_pos i).le]
        have hy0 : 0 ≤ coneHeight y := one_sub_coneGamma_inv_pos.le.trans hy.1
        refine ⟨mul_nonneg (hα_pos i).le hy0, ?_, mul_le_mul_of_nonneg_left hy.2.2 (hα_pos i).le⟩
        have hle_h0 : α i * coneHeight y ≤ h₀ := by
          have := mul_le_mul_of_nonneg_left hy.2.1 (hα_pos i).le
          linarith [hα_top i]
        exact (WithTop.coe_le_coe.mpr hle_h0).trans hh₀_le
      · set j : Fin r := ⟨idx.val - 3 * k, by omega⟩
        obtain ⟨hlo, hhi⟩ := hfix_height_pad j
        refine ⟨hlo, ?_, by simp [padPt, coneTail_coneVec, hlo]⟩
        have hα0_top := hα_top ⟨0, by omega⟩
        have hlt_h0 : coneHeight (padPt j) ≤ h₀ := by
          have h1 : 1 - coneGamma⁻¹ < 1 + coneGamma := by
            have := inv_pos.mpr coneGamma_pos; have := coneGamma_pos; linarith
          nlinarith [hα0_pos]
        exact (WithTop.coe_le_coe.mpr hlt_h0).trans hh₀_le
    · have hy := mem_truncatedCone.mp (coneXU_mem_truncatedCone hd1 (u i))
      dsimp only [K]
      rw [mem_euclideanCone]
      refine ⟨?_, ?_, ?_⟩
      · rw [coneHeight_smul]
        exact mul_nonneg (hα_pos i).le (one_sub_coneGamma_inv_pos.le.trans hy.1)
      · rw [coneHeight_smul]
        have hle_h0 : α i * coneHeight (coneXU (u i)) ≤ h₀ := by
          have := mul_le_mul_of_nonneg_left hy.2.1 (hα_pos i).le
          linarith [hα_top i]
        exact (WithTop.coe_le_coe.mpr hle_h0).trans hh₀_le
      · rw [coneTail_smul, coneHeight_smul, norm_smul, Real.norm_of_nonneg (hα_pos i).le]
        exact mul_le_mul_of_nonneg_left hy.2.2 (hα_pos i).le
  have hH_card : ∀ u, (Hseq u).toSet.ncard = n := fun u ↦ by
    rw [hH_toSet]
    have hinj_u : Function.Injective (fun i : Fin k ↦ α i • coneXU (u i)) := fun i j h ↦ by
      have hh_eq := congrArg coneHeight h
      simp only [coneHeight_smul, coneHeight_coneXU hd1, mul_one] at hh_eq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hsep := hα_sep hlt
        have h1 : 1 - coneGamma⁻¹ < 1 + coneGamma := by
          have := inv_pos.mpr coneGamma_pos; have := coneGamma_pos; linarith
        nlinarith [hα_pos i, hα_pos j]
      · have hsep := hα_sep hgt
        have h1 : 1 - coneGamma⁻¹ < 1 + coneGamma := by
          have := inv_pos.mpr coneGamma_pos; have := coneGamma_pos; linarith
        nlinarith [hα_pos i, hα_pos j]
    have hdisj : Disjoint (Set.range fixPts) (Set.range fun i : Fin k ↦ α i • coneXU (u i)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨idx, rfl⟩ ⟨i, hi⟩
      have ht := congrArg coneTail hi
      rw [hfix_tail_zero idx, coneTail_smul, coneTail_coneXU] at ht
      have hnorm := congrArg (‖·‖) ht
      rw [norm_smul, Real.norm_of_nonneg (hα_pos i).le,
        mem_sphere_zero_iff_norm.mp (u i).property, mul_one, norm_zero] at hnorm
      linarith [hα_pos i]
    rw [Set.ncard_union_eq hdisj (Set.finite_range _) (Set.finite_range _),
      Set.ncard_range_of_injective hfix_inj, Set.ncard_range_of_injective hinj_u,
      Nat.card_fin, Nat.card_fin]
    omega
  -- Block oracle on `K = euclideanCone d h`:
  let baseOracle : K → E := fun q ↦ nearestOfFin hmFix_pos fixPts (q : E)
  let blockOf : K → Option (Fin k) := fun q ↦
    if hex : ∃ i : Fin k, α i * (1 - coneGamma⁻¹) ≤ coneHeight (q : E) ∧
        coneHeight (q : E) ≤ α i * (1 + coneGamma) then
      some (Classical.choose hex)
    else none
  have hblockOf_some : ∀ (q : K) (i : Fin k),
      blockOf q = some i ↔
        α i * (1 - coneGamma⁻¹) ≤ coneHeight (q : E) ∧
          coneHeight (q : E) ≤ α i * (1 + coneGamma) := by
    intro q i
    constructor
    · intro h
      dsimp only [blockOf] at h
      split_ifs at h with hex
      · rw [← Option.some.inj h]
        exact Classical.choose_spec hex
    · intro hi
      have hex : ∃ j : Fin k, α j * (1 - coneGamma⁻¹) ≤ coneHeight (q : E) ∧
          coneHeight (q : E) ≤ α j * (1 + coneGamma) := ⟨i, hi⟩
      dsimp only [blockOf]
      simp only [hex, ↓reduceDIte]
      congr 1
      have hj := Classical.choose_spec hex
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · linarith [hα_sep hlt, hj.2, hi.1]
      · linarith [hα_sep hgt, hi.2, hj.1]
  let Hits : Fin k → K → Metric.sphere (0 : E') 1 → Prop := fun i q a ↦
    ‖(q : E) - α i • coneXU a‖ < ‖(q : E) - baseOracle q‖
  let hitAns : Fin k → Metric.sphere (0 : E') 1 → E := fun i a ↦ α i • coneXU a
  let o : (Fin k → Metric.sphere (0 : E') 1) → K → E := blockOracle baseOracle blockOf Hits hitAns
  have ho_nn : ∀ u : Fin k → Metric.sphere (0 : E') 1,
      IsNearestNeighborMap K (Hseq u).toSet (o u) := fun u ↦ by
    refine isNearestNeighborMap_iff_norm.mpr fun q ↦ ?_
    -- For any block `j` with `blockOf q ≠ some j`, `baseOracle q` is closer than `α_j x_U^j`!
    have hother : ∀ j : Fin k, blockOf q ≠ some j →
        ‖(q : E) - baseOracle q‖ ≤ ‖(q : E) - α j • coneXU (u j)‖ := by
      intro j hne
      have hnot : ¬ (α j * (1 - coneGamma⁻¹) ≤ coneHeight (q : E) ∧
          coneHeight (q : E) ≤ α j * (1 + coneGamma)) :=
        fun h ↦ hne ((hblockOf_some q j).mpr h)
      have hq_cone : ‖coneTail (q : E)‖ ≤ coneHeight (q : E) :=
        (mem_euclideanCone.mp q.property).2.2
      by_cases hlt : coneHeight (q : E) < α j * (1 - coneGamma⁻¹)
      · have h1 : ‖(q : E) - baseOracle q‖ ≤ ‖(q : E) - α j • coneXL d‖ := by
          have := nearestOfFin_le hmFix_pos fixPts (q : E) ⟨3 * j.val + (0 : Fin 3).val, by omega⟩
          rwa [hfix_sent j 0] at this
        exact h1.trans (cone_scaled_left_closer hd1 (hα_pos j) hq_cone hlt (u j)).le
      · push Not at hlt
        have hgt : α j * (1 + coneGamma) < coneHeight (q : E) := by
          by_contra hle; push Not at hle; exact hnot ⟨hlt, hle⟩
        have h1 : ‖(q : E) - baseOracle q‖ ≤ ‖(q : E) - α j • coneXR d‖ := by
          have := nearestOfFin_le hmFix_pos fixPts (q : E) ⟨3 * j.val + (1 : Fin 3).val, by omega⟩
          rwa [hfix_sent j 1] at this
        exact h1.trans (cone_scaled_right_closer hd1 (hα_pos j) hq_cone hgt (u j)).le
    cases hbq : blockOf q with
    | none =>
      have hoq : o u q = baseOracle q := by simp [o, blockOracle_eq, hbq]
      rw [hoq]
      refine ⟨by rw [hH_toSet]; exact Or.inl (nearestOfFin_mem hmFix_pos fixPts (q : E)),
        fun h hh ↦ ?_⟩
      rw [hH_toSet] at hh
      rcases hh with ⟨idx, rfl⟩ | ⟨j, rfl⟩
      · exact nearestOfFin_le hmFix_pos fixPts (q : E) idx
      · exact hother j (by simp [hbq])
    | some i =>
      by_cases hhit : Hits i q (u i)
      · have hoq : o u q = α i • coneXU (u i) := by simp [o, blockOracle_eq, hbq, hhit, hitAns]
        rw [hoq]
        refine ⟨by rw [hH_toSet]; exact Or.inr ⟨i, rfl⟩, fun h hh ↦ ?_⟩
        rw [hH_toSet] at hh
        rcases hh with ⟨idx, rfl⟩ | ⟨j, rfl⟩
        · exact hhit.le.trans (nearestOfFin_le hmFix_pos fixPts (q : E) idx)
        · by_cases hji : j = i
          · subst hji; exact le_rfl
          · exact hhit.le.trans (hother j (by simp [hbq, Ne.symm hji]))
      · have hoq : o u q = baseOracle q := by simp [o, blockOracle_eq, hbq, hhit]
        rw [hoq]
        refine ⟨by rw [hH_toSet]; exact Or.inl (nearestOfFin_mem hmFix_pos fixPts (q : E)),
          fun h hh ↦ ?_⟩
        rw [hH_toSet] at hh
        rcases hh with ⟨idx, rfl⟩ | ⟨j, rfl⟩
        · exact nearestOfFin_le hmFix_pos fixPts (q : E) idx
        · by_cases hji : j = i
          · subst hji; exact le_of_not_gt hhit
          · exact hother j (by simp [hbq, Ne.symm hji])
  -- Measurability of `baseOracle`, `blockOf`, `Hits`, `hitAns`, `o`, and `Hseq`.
  have hbase_meas : Measurable baseOracle :=
    (measurable_nearestOfFin hmFix_pos fixPts).comp measurable_subtype_coe
  have hconeXU_meas : Measurable (coneXU (d := d)) := continuous_coneXU.measurable
  have hhitAns_meas : ∀ i : Fin k, Measurable (hitAns i) := fun i ↦
    hconeXU_meas.const_smul (α i)
  have hblk_meas : ∀ i : Fin k, MeasurableSet {q : K | blockOf q = some i} := fun i ↦ by
    have heq : {q : K | blockOf q = some i} =
        (fun q : K ↦ coneHeight (q : E)) ⁻¹'
          Set.Icc (α i * (1 - coneGamma⁻¹)) (α i * (1 + coneGamma)) := by
      ext q; exact hblockOf_some q i
    rw [heq]
    exact (continuous_coneHeight.measurable.comp measurable_subtype_coe) measurableSet_Icc
  have hHits_meas : ∀ i : Fin k,
      MeasurableSet {z : K × Metric.sphere (0 : E') 1 | Hits i z.1 z.2} := fun i ↦
    measurableSet_lt
      (((measurable_subtype_coe.comp measurable_fst).sub
        ((hhitAns_meas i).comp measurable_snd)).norm)
      (((measurable_subtype_coe.comp measurable_fst).sub (hbase_meas.comp measurable_fst)).norm)
  have hHit_slice_meas : ∀ (i : Fin k) (q : K), blockOf q = some i →
      MeasurableSet {a : Metric.sphere (0 : E') 1 | Hits i q a} := fun i q _ ↦
    measurableSet_lt ((measurable_const.sub (hhitAns_meas i)).norm) measurable_const
  have ho_meas : Measurable (Function.uncurry o) :=
    measurable_blockOracle_fin hbase_meas hblk_meas hHits_meas hhitAns_meas
  have hHseq_meas : Measurable Hseq := by
    have hmk : Measurable fun f : Fin k → E ↦ (⟨k, f⟩ : FinSeq E) :=
      fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mp hs k
    have htail : Measurable fun u : Fin k → Metric.sphere (0 : E') 1 ↦
        (⟨k, fun i ↦ α i • coneXU (u i)⟩ : FinSeq E) :=
      hmk.comp (Measurable.of_eval fun i ↦ (hhitAns_meas i).comp (measurable_pi_apply i))
    exact FinSeq.measurable_append.comp (measurable_const.prodMk htail)
  -- Per-query spherical cap probability bound `pCap`.
  obtain ⟨hτ0, hτ1, h1τ2_pos⟩ := coneTau_bounds
  set pCap : ℝ := sphericalCapConst τ * (1 - τ ^ 2) ^ (((d - 1 : ℕ) : ℝ) / 2)
  have hpCap_pos : 0 < pCap := mul_pos (sphericalCapConst_pos hτ0) (by positivity)
  have hHitProb : ∀ (i : Fin k) (q : K), blockOf q = some i →
      ν {a : Metric.sphere (0 : E') 1 | Hits i q a} ≤ ENNReal.ofReal pCap := by
    intro i q hbq
    obtain ⟨hlo, hhi⟩ := (hblockOf_some q i).mp hbq
    have hq_cone : ‖coneTail (q : E)‖ ≤ coneHeight (q : E) := (mem_euclideanCone.mp q.property).2.2
    by_cases hv0 : coneTail (q : E) = 0
    · have hemp : {a : Metric.sphere (0 : E') 1 | Hits i q a} = ∅ := by
        ext a
        simp only [mem_ofPred_eq, Hits, mem_empty_iff_false, iff_false]
        intro hlt
        have hle_O : ‖(q : E) - baseOracle q‖ ≤ ‖(q : E) - α i • coneXO d‖ := by
          have := nearestOfFin_le hmFix_pos fixPts (q : E) ⟨3 * i.val + (2 : Fin 3).val, by omega⟩
          rwa [hfix_sent i 2] at this
        exact (cone_scaled_cap hd1 (hα_pos i) hq_cone hlo hhi a
          (lt_of_lt_of_le hlt hle_O).le).1 hv0
      rw [hemp, measure_empty]
      exact zero_le
    · have hsub : {a : Metric.sphere (0 : E') 1 | Hits i q a} ⊆
          {a : Metric.sphere (0 : E') 1 |
            τ ≤ ⟪(a : E'), coneTail (q : E)⟫ / ‖coneTail (q : E)‖} := by
        intro a ha
        have hle_O : ‖(q : E) - baseOracle q‖ ≤ ‖(q : E) - α i • coneXO d‖ := by
          have := nearestOfFin_le hmFix_pos fixPts (q : E) ⟨3 * i.val + (2 : Fin 3).val, by omega⟩
          rwa [hfix_sent i 2] at this
        exact (cone_scaled_cap hd1 (hα_pos i) hq_cone hlo hhi a
          (lt_of_lt_of_le ha hle_O).le).2
      have hcap := spherical_cap_uniform_bound hd' hτ0 hτ1.le hv0
      have hsqrt_le : Real.sqrt (1 / ((d - 1 : ℕ) : ℝ)) ≤ 1 := by
        have hd1' : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
        calc
          Real.sqrt (1 / ((d - 1 : ℕ) : ℝ)) ≤ Real.sqrt 1 :=
            Real.sqrt_le_sqrt ((div_le_one (by linarith)).mpr hd1')
          _ = 1 := Real.sqrt_one
      have hcap' : (ν {a : Metric.sphere (0 : E') 1 |
          τ ≤ ⟪(a : E'), coneTail (q : E)⟫ / ‖coneTail (q : E)‖}).toReal ≤ pCap := by
        have hc_nonneg : 0 ≤ sphericalCapConst τ := (sphericalCapConst_pos hτ0).le
        calc
          (ν {a : Metric.sphere (0 : E') 1 |
              τ ≤ ⟪(a : E'), coneTail (q : E)⟫ / ‖coneTail (q : E)‖}).toReal
              ≤ sphericalCapConst τ * Real.sqrt (1 / ((d - 1 : ℕ) : ℝ)) *
                  (1 - τ ^ 2) ^ (((d - 1 : ℕ) : ℝ) / 2) := hcap
          _ ≤ sphericalCapConst τ * 1 * (1 - τ ^ 2) ^ (((d - 1 : ℕ) : ℝ) / 2) := by gcongr
          _ = pCap := by dsimp only [pCap]; ring
      calc
        ν {a : Metric.sphere (0 : E') 1 | Hits i q a}
            ≤ ν {a : Metric.sphere (0 : E') 1 |
                τ ≤ ⟪(a : E'), coneTail (q : E)⟫ / ‖coneTail (q : E)‖} := measure_mono hsub
        _ = ENNReal.ofReal (ν {a : Metric.sphere (0 : E') 1 |
              τ ≤ ⟪(a : E'), coneTail (q : E)⟫ / ‖coneTail (q : E)‖}).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal pCap := ENNReal.ofReal_le_ofReal hcap'
  -- Apply Yao's minimax principle + `pascal_hitAll_bound` + `neverHit_recovery_measure_zero`.
  have hrec_u : ∀ u : Fin k → Metric.sphere (0 : E') 1, R.QueryBound (o u) M ∧
      ENNReal.ofReal (1 / 10 : ℝ) ≤ R.prob {ω | ∃ out : FinSeq E,
        (R.alg ω).Outputs (o u) out ∧ out.toSet = (Hseq u).toSet} := fun u ↦
    hrec (Hseq u).toSet (o u) (hH_sub u) (Hseq u).toSet_finite (hH_card u) (ho_nn u)
  let S : Set (Ω × (Fin k → Metric.sphere (0 : E') 1)) := {z | ∃ out : FinSeq E,
    (R.alg z.1).Outputs (o z.2) out ∧ out.toSet = (Hseq z.2).toSet}
  have hS_meas : MeasurableSet S :=
    measurableSet_recovery_param R hR ho_meas hHseq_meas (fun u ↦ (hrec_u u).1)
  have hdet : ∀ ω : Ω,
      Measure.pi (fun _ : Fin k ↦ ν) {u : Fin k → Metric.sphere (0 : E') 1 | (ω, u) ∈ S} ≤
        ENNReal.ofReal ((Nat.choose M k : ℝ) * pCap ^ k) := by
    intro ω
    have hstep_meas : Measurable (R.alg ω).step := by
      rw [RandomizedQueryAlg.alg_step]
      exact (RandomizedQueryAlg.isMeasurable_iff.mp hR).comp
        (measurable_const.prodMk measurable_id)
    obtain ⟨hHitAll_meas, hNotMem_meas⟩ :=
      measurable_hitAll_and_notMem hstep_meas hbase_meas hblk_meas hHits_meas hhitAns_meas
    let Eω := {u : Fin k → Metric.sphere (0 : E') 1 | (ω, u) ∈ S}
    let HitAll := {u : Fin k → Metric.sphere (0 : E') 1 |
      Finset.univ ⊆ simHitSet (R.alg ω) baseOracle blockOf Hits hitAns u M initSimState}
    have hEω_meas : MeasurableSet Eω := hS_meas.preimage (measurable_const.prodMk measurable_id)
    let u₀ : Metric.sphere (0 : E') 1 :=
      ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by
        rw [mem_sphere_zero_iff_norm]
        exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (d - 1))).1 ⟨0, by omega⟩⟩
    have hHitAll_m : MeasurableSet HitAll := by
      have h := hHitAll_meas M ∅ (fun _ ↦ u₀) initSimState
      simpa only [Finset.compl_empty, mergeBlocks_empty] using h
    have hpin_inj : ∀ i : Fin k, Function.Injective (hitAns i) := fun i a₁ a₂ h ↦ by
      have h1 : coneXU a₁ = coneXU a₂ := smul_right_injective E (hα_pos i).ne' h
      have ht := congrArg coneTail h1
      rw [coneTail_coneXU, coneTail_coneXU] at ht
      exact Subtype.ext ht
    have hnever : Measure.pi (fun _ : Fin k ↦ ν) (Eω \ HitAll) = 0 := by
      refine neverHit_recovery_measure_zero ν hAtomless (R.alg ω) baseOracle blockOf Hits hitAns
        hitAns hpin_inj M (hEω_meas.diff hHitAll_m) ?_ (hNotMem_meas M)
      intro u ⟨huE, huNot⟩
      obtain ⟨out, hout, hset⟩ := huE
      have hqb := (RandomizedQueryAlg.queryBound_iff.mp (hrec_u u).1) ω
      have hfin := finalOutput_simRun_eq_some_of_outputs hqb hout
      refine ⟨⟨out, hfin, fun i ↦ ?_⟩, huNot⟩
      rw [hset, hH_toSet]
      exact Or.inr ⟨i, rfl⟩
    have hpascal := pascal_hitAll_bound ν (R.alg ω) baseOracle blockOf Hits hitAns hpCap_pos.le
      hHit_slice_meas hHitProb hHitAll_meas M ∅ (fun _ ↦ u₀) initSimState
    simp only [Finset.compl_empty, Finset.card_empty, Nat.sub_zero, mergeBlocks_empty] at hpascal
    have hsub : Eω ⊆ HitAll ∪ (Eω \ HitAll) := fun u hu ↦ by
      by_cases h : u ∈ HitAll
      · exact Or.inl h
      · exact Or.inr ⟨hu, h⟩
    calc
      Measure.pi (fun _ : Fin k ↦ ν) Eω
          ≤ Measure.pi (fun _ : Fin k ↦ ν) (HitAll ∪ (Eω \ HitAll)) := measure_mono hsub
      _ ≤ Measure.pi (fun _ : Fin k ↦ ν) HitAll +
            Measure.pi (fun _ : Fin k ↦ ν) (Eω \ HitAll) := measure_union_le _ _
      _ = Measure.pi (fun _ : Fin k ↦ ν) HitAll := by rw [hnever, add_zero]
      _ ≤ ENNReal.ofReal ((Nat.choose M k : ℝ) * pCap ^ k) := hpascal
  have hyao := yao_lower_bound (P := R.prob) (μ := Measure.pi fun _ : Fin k ↦ ν)
    hS_meas (fun u ↦ (hrec_u u).2) hdet
  have hp_le : (1 / 10 : ℝ) ≤ (Nat.choose M k : ℝ) * pCap ^ k :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hyao
  exact cone_direct_sum_arith hd1 hn hτ0 hτ1 hp_le

/-- Unified base-`c₀` lower bound on `C_d^h` for ALL `d ≥ 2`, `0 < h ≤ ∞`, `n ≥ 4`. -/
private theorem lower_bound_cone_base :
    let τ : ℝ := 1 / (2 * (1 + coneGamma))
    ∃ c > (0 : ℝ), ∀ (d : ℕ) (h : WithTop ℝ) (n : ℕ),
      2 ≤ d → (0 : WithTop ℝ) < h → 4 ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω]
        (R : RandomizedQueryAlg Ω (euclideanCone d h) (EuclideanSpace ℝ (Fin d))
          (FinSeq (EuclideanSpace ℝ (Fin d))))
        (M : ℕ),
        R.IsMeasurable →
        (∀ (H : Set (EuclideanSpace ℝ (Fin d)))
          (o : euclideanCone d h → EuclideanSpace ℝ (Fin d)),
          H ⊆ euclideanCone d h → H.Finite → H.ncard = n →
          IsNearestNeighborMap (euclideanCone d h) H o →
          R.QueryBound o M ∧
          ENNReal.ofReal (1 / 10 : ℝ) ≤ R.prob {ω | ∃ out : FinSeq (EuclideanSpace ℝ (Fin d)),
            (R.alg ω).Outputs o out ∧ out.toSet = H}) →
        c * (n : ℝ) * (1 - τ ^ 2)⁻¹ ^ ((d : ℝ) / 2) ≤ (M : ℝ) := by
  intro τ
  obtain ⟨hτ0, hτ1, h1τ2_pos⟩ := coneTau_bounds
  set c₀ : ℝ := (1 - τ ^ 2)⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr h1τ2_pos
  set cA : ℝ := 1 / (210 * sphericalCapConst τ * c₀)
  set cB : ℝ := 1 / (4 * c₀)
  have hcA_pos : 0 < cA := by have := sphericalCapConst_pos hτ0; positivity
  have hcB_pos : 0 < cB := by positivity
  refine ⟨min cA cB, lt_min hcA_pos hcB_pos, fun d h n hd hh hn Ω _ R M hR hrec ↦ ?_⟩
  by_cases hd3 : 3 ≤ d
  · have h3 := lower_bound_cone_dim_ge_three hd3 hn hh R M hR hrec
    have hle : min cA cB ≤ cA := min_le_left _ _
    calc
      min cA cB * (n : ℝ) * c₀ ^ ((d : ℝ) / 2)
          ≤ cA * (n : ℝ) * c₀ ^ ((d : ℝ) / 2) := by gcongr
      _ ≤ (M : ℝ) := h3
  · -- Case `d = 2`: embed the axis segment `[0, h₀] × {0} ⊆ C_2^h` and apply
    -- `segment_lower_bound_inner`!
    have hd2 : d = 2 := by omega
    subst hd2
    have hex_h₀ : ∃ h₀ : ℝ, 0 < h₀ ∧ (h₀ : WithTop ℝ) ≤ h := by
      cases h with
      | top => exact ⟨1, zero_lt_one, le_top⟩
      | coe r => exact ⟨r, WithTop.coe_lt_coe.mp hh, le_rfl⟩
    obtain ⟨h₀, hh₀_pos, hh₀_le⟩ := hex_h₀
    let e₀ : EuclideanSpace ℝ (Fin 2) := coneVec 1 0
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
      have := congrArg coneHeight h0
      simp [e₀, coneHeight_coneVec (by omega : 1 ≤ 2), coneHeight_zero] at this
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) h₀,
        (0 : EuclideanSpace ℝ (Fin 2)) + t • e₀ ∈ euclideanCone 2 h := fun t ht ↦ by
      rw [zero_add, mem_euclideanCone]
      refine ⟨?_, ?_, ?_⟩
      · simp [e₀, coneHeight_smul, coneHeight_coneVec (by omega : 1 ≤ 2), ht.1]
      · simp only [e₀, coneHeight_smul, coneHeight_coneVec (by omega : 1 ≤ 2), mul_one]
        exact (WithTop.coe_le_coe.mpr ht.2).trans hh₀_le
      · simp [e₀, coneTail_smul, coneTail_coneVec, coneHeight_smul,
          coneHeight_coneVec (by omega : 1 ≤ 2), ht.1]
    have hlin := segment_lower_bound_inner he₀_ne hh₀_pos hseg
      (by norm_num : (0 : ℝ) < 1 / 10) (by omega : 2 ≤ n) R M hR hrec
    have hle : min cA cB ≤ cB := min_le_right _ _
    have h2 : c₀ ^ (((2 : ℕ) : ℝ) / 2) = c₀ := by norm_num
    rw [h2]
    calc
      min cA cB * (n : ℝ) * c₀ ≤ cB * (n : ℝ) * c₀ := by gcongr
      _ = (n : ℝ) / 4 := by dsimp only [cB]; field_simp [hc₀_pos.ne']
      _ ≤ (M : ℝ) := hlin

/-- **Theorem `thm:lower-bound-cone` (Multiplicative Lower Bound in the Cone, Section 3.2)**:
There exist constants `c₁, c₂ > 0` such that for every dimension `d ≥ 2`, height `0 < h ≤ ∞`, and
`n ≥ 4`, every measurable randomized adaptive algorithm that recovers every `n`-point hidden set
in the cone `C_d^h` with probability at least `1 / 10` in `M` queries satisfies
`c₁ * n * exp(c₂ * d) ≤ M`. -/
theorem lower_bound_cone :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      ∀ (d : ℕ) (h : WithTop ℝ) (n : ℕ),
        2 ≤ d → (0 : WithTop ℝ) < h → 4 ≤ n →
        ∀ {Ω : Type*} [MeasurableSpace Ω]
          (R : RandomizedQueryAlg Ω (euclideanCone d h) (EuclideanSpace ℝ (Fin d))
            (FinSeq (EuclideanSpace ℝ (Fin d))))
          (M : ℕ),
          R.IsMeasurable →
          (∀ (H : Set (EuclideanSpace ℝ (Fin d)))
            (o : euclideanCone d h → EuclideanSpace ℝ (Fin d)),
            H ⊆ euclideanCone d h → H.Finite → H.ncard = n →
            IsNearestNeighborMap (euclideanCone d h) H o →
            R.QueryBound o M ∧
            ENNReal.ofReal (1 / 10 : ℝ) ≤ R.prob {ω | ∃ out : FinSeq (EuclideanSpace ℝ (Fin d)),
              (R.alg ω).Outputs o out ∧ out.toSet = H}) →
          c₁ * (n : ℝ) * Real.exp (c₂ * (d : ℝ)) ≤ (M : ℝ) := by
  set τ : ℝ := 1 / (2 * (1 + coneGamma))
  obtain ⟨hτ0, hτ1, h1τ2_pos⟩ := coneTau_bounds
  set c₀ : ℝ := (1 - τ ^ 2)⁻¹
  have hc₀_gt1 : 1 < c₀ := one_lt_inv₀ h1τ2_pos |>.mpr (by nlinarith)
  obtain ⟨c, hc_pos, hbase⟩ := lower_bound_cone_base
  refine ⟨c, hc_pos, (1 / 2 : ℝ) * Real.log c₀, mul_pos (by norm_num) (Real.log_pos hc₀_gt1),
    fun d h n hd hh hn Ω _ R M hR hrec ↦ ?_⟩
  have hexp : Real.exp (((1 / 2 : ℝ) * Real.log c₀) * (d : ℝ)) = c₀ ^ ((d : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    congr 1; ring
  rw [hexp]
  exact hbase d h n hd hh hn R M hR hrec

/-- Helper for `n ∈ {2, 3}`, `d ≥ 3` on the unit-height cone `C_d = euclideanCone d 1`:
embedding `H = {(1/2, 0), (1/2, (1/2) • u)}` (plus `(0, 0)` when `n = 3`) yields an exponential
cap bound with threshold `1/4 > τ`. -/
private theorem lower_bound_unit_cone_small_n {d n : ℕ} (hd : 3 ≤ d) (hn2 : 2 ≤ n) (hn3 : n ≤ 3)
    {Ω : Type*} [MeasurableSpace Ω]
    (R : RandomizedQueryAlg Ω (euclideanCone d (1 : ℝ)) (EuclideanSpace ℝ (Fin d))
      (FinSeq (EuclideanSpace ℝ (Fin d))))
    (M : ℕ) (hR : R.IsMeasurable)
    (hrec : ∀ (H : Set (EuclideanSpace ℝ (Fin d)))
      (o : euclideanCone d (1 : ℝ) → EuclideanSpace ℝ (Fin d)),
      H ⊆ euclideanCone d (1 : ℝ) → H.Finite → H.ncard = n →
      IsNearestNeighborMap (euclideanCone d (1 : ℝ)) H o →
      R.QueryBound o M ∧
      ENNReal.ofReal (1 / 10 : ℝ) ≤ R.prob {ω | ∃ out : FinSeq (EuclideanSpace ℝ (Fin d)),
        (R.alg ω).Outputs o out ∧ out.toSet = H}) :
    (1 / (10 * sphericalCapConst (1 / 4) * ((16 : ℝ) / 15))) *
        ((16 : ℝ) / 15) ^ ((d : ℝ) / 2) ≤ (M : ℝ) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let E' := EuclideanSpace ℝ (Fin (d - 1))
  let K : Set E := euclideanCone d (1 : ℝ)
  have _ : IsProbabilityMeasure R.prob := R.isProbabilityMeasure
  have hd1 : 1 ≤ d := by omega
  have hd' : 2 ≤ d - 1 := by omega
  have _ : Nontrivial E' := by
    have : Nontrivial (Fin (d - 1)) := Fin.nontrivial_iff_two_le.mpr hd'
    exact inferInstance
  let ν : Measure (Metric.sphere (0 : E') 1) := TauCeti.Probability.uniformSphereMeasure E'
  have _ : IsProbabilityMeasure ν := TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  have hAtomless : ∀ a : Metric.sphere (0 : E') 1, ν {a} = 0 := fun a ↦
    uniformSphereMeasure_singleton_eq_zero (by rw [finrank_euclideanSpace_fin]; exact hd') a
  let mFix : ℕ := n - 1
  have hmFix_pos : 0 < mFix := by omega
  let fixPts : Fin mFix → E := fun j ↦
    if j.val = 0 then coneVec (1 / 2) 0 else coneVec 0 0
  let xUOf : Metric.sphere (0 : E') 1 → E := fun a ↦
    coneVec (1 / 2) ((1 / 2 : ℝ) • (a : E'))
  let Hseq : (Fin 1 → Metric.sphere (0 : E') 1) → FinSeq E := fun u ↦
    FinSeq.append ⟨mFix, fixPts⟩ (FinSeq.singleton (xUOf (u 0)))
  have hH_toSet : ∀ u, (Hseq u).toSet = Set.range fixPts ∪ {xUOf (u 0)} := fun u ↦ by
    ext x
    rw [show (Hseq u).toSet =
      (FinSeq.append ⟨mFix, fixPts⟩ (FinSeq.singleton (xUOf (u 0)))).toSet from rfl,
      FinSeq.mem_toSet_append, FinSeq.toSet_singleton]
    simp only [FinSeq.mem_toSet_iff, mem_union, mem_range, mem_singleton_iff]
  have hH_sub : ∀ u, (Hseq u).toSet ⊆ K := fun u x hx ↦ by
    rw [hH_toSet] at hx
    dsimp only [K]
    rw [mem_euclideanCone]
    rcases hx with ⟨j, rfl⟩ | rfl
    · dsimp only [fixPts]
      split_ifs
      · refine ⟨by simp [coneHeight_coneVec hd1], ?_,
          by simp [coneTail_coneVec, coneHeight_coneVec hd1]⟩
        simp only [coneHeight_coneVec hd1]
        exact WithTop.coe_le_coe.mpr (by norm_num)
      · refine ⟨by simp [coneHeight_coneVec hd1], ?_,
          by simp [coneTail_coneVec, coneHeight_coneVec hd1]⟩
        simp only [coneHeight_coneVec hd1]
        exact WithTop.coe_le_coe.mpr (by norm_num)
    · refine ⟨by simp [xUOf, coneHeight_coneVec hd1], ?_, ?_⟩
      · simp only [xUOf, coneHeight_coneVec hd1]
        exact WithTop.coe_le_coe.mpr (by norm_num)
      · simp only [xUOf, coneTail_coneVec, coneHeight_coneVec hd1, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          mem_sphere_zero_iff_norm.mp (u 0).property, mul_one, le_refl]
  have hH_card : ∀ u, (Hseq u).toSet.ncard = n := fun u ↦ by
    rw [hH_toSet]
    have hfix_inj : Function.Injective fixPts := fun j₁ j₂ h ↦ by
      have hh := congrArg coneHeight h
      by_cases h1 : j₁.val = 0 <;> by_cases h2 : j₂.val = 0
      · exact Fin.ext (by omega)
      · simp [fixPts, h1, h2, coneHeight_coneVec hd1] at hh
      · simp [fixPts, h1, h2, coneHeight_coneVec hd1] at hh
      · exact Fin.ext (by omega)
    have hnot : xUOf (u 0) ∉ Set.range fixPts := by
      rintro ⟨j, hj⟩
      have ht := congrArg coneTail hj
      dsimp only [fixPts, xUOf] at ht
      split_ifs at ht <;>
        · simp only [coneTail_coneVec] at ht
          have hnorm := congrArg (‖·‖) ht
          simp only [norm_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            mem_sphere_zero_iff_norm.mp (u 0).property, mul_one] at hnorm
          norm_num at hnorm
    rw [Set.union_singleton, Set.ncard_insert_of_notMem hnot (Set.finite_range _),
      Set.ncard_range_of_injective hfix_inj, Nat.card_fin]
    omega
  let baseOracle : K → E := fun q ↦ nearestOfFin hmFix_pos fixPts (q : E)
  let blockOf : K → Option (Fin 1) := fun _ ↦ some 0
  let Hits : Fin 1 → K → Metric.sphere (0 : E') 1 → Prop := fun _ q a ↦
    ‖(q : E) - xUOf a‖ < ‖(q : E) - baseOracle q‖
  let hitAns : Fin 1 → Metric.sphere (0 : E') 1 → E := fun _ a ↦ xUOf a
  let o : (Fin 1 → Metric.sphere (0 : E') 1) → K → E := blockOracle baseOracle blockOf Hits hitAns
  have ho_nn : ∀ u, IsNearestNeighborMap K (Hseq u).toSet (o u) := fun u ↦ by
    refine isNearestNeighborMap_iff_norm.mpr fun q ↦ ?_
    by_cases hhit : Hits 0 q (u 0)
    · have hoq : o u q = xUOf (u 0) := by simp [o, blockOracle_eq, blockOf, hhit, hitAns]
      rw [hoq]
      refine ⟨by rw [hH_toSet]; exact Or.inr rfl, fun h hh ↦ ?_⟩
      rw [hH_toSet] at hh
      rcases hh with ⟨j, rfl⟩ | rfl
      · exact hhit.le.trans (nearestOfFin_le hmFix_pos fixPts (q : E) j)
      · exact le_rfl
    · have hoq : o u q = baseOracle q := by simp [o, blockOracle_eq, blockOf, hhit]
      rw [hoq]
      refine ⟨by rw [hH_toSet]; exact Or.inl (nearestOfFin_mem hmFix_pos fixPts (q : E)),
        fun h hh ↦ ?_⟩
      rw [hH_toSet] at hh
      rcases hh with ⟨j, rfl⟩ | rfl
      · exact nearestOfFin_le hmFix_pos fixPts (q : E) j
      · exact le_of_not_gt hhit
  have hbase_meas : Measurable baseOracle :=
    (measurable_nearestOfFin hmFix_pos fixPts).comp measurable_subtype_coe
  have hxU_meas : Measurable xUOf :=
    (continuous_coneVec.comp
      (continuous_const.prodMk (continuous_subtype_val.const_smul (1 / 2 : ℝ)))).measurable
  have hHits_meas : ∀ i : Fin 1,
      MeasurableSet {z : K × Metric.sphere (0 : E') 1 | Hits i z.1 z.2} := fun _ ↦
    measurableSet_lt
      (((measurable_subtype_coe.comp measurable_fst).sub (hxU_meas.comp measurable_snd)).norm)
      (((measurable_subtype_coe.comp measurable_fst).sub (hbase_meas.comp measurable_fst)).norm)
  have hHit_slice_meas : ∀ (i : Fin 1) (q : K), blockOf q = some i →
      MeasurableSet {a : Metric.sphere (0 : E') 1 | Hits i q a} := fun _ q _ ↦
    measurableSet_lt ((measurable_const.sub hxU_meas).norm) measurable_const
  have ho_meas : Measurable (Function.uncurry o) := by
    have hcond : MeasurableSet {z : (Fin 1 → Metric.sphere (0 : E') 1) × K | Hits 0 z.2 (z.1 0)} :=
      measurableSet_lt
        (((measurable_subtype_coe.comp measurable_snd).sub
          (hxU_meas.comp ((measurable_pi_apply 0).comp measurable_fst))).norm)
        (((measurable_subtype_coe.comp measurable_snd).sub (hbase_meas.comp measurable_snd)).norm)
    have heq : Function.uncurry o = fun z ↦
        if Hits 0 z.2 (z.1 0) then xUOf (z.1 0) else baseOracle z.2 := by
      funext ⟨u, q⟩; simp [Function.uncurry, o, blockOracle_eq, blockOf, hitAns]
    rw [heq]
    exact Measurable.ite hcond (hxU_meas.comp ((measurable_pi_apply 0).comp measurable_fst))
      (hbase_meas.comp measurable_snd)
  have hHseq_meas : Measurable Hseq := by
    have hmk : Measurable fun f : Fin 1 → E ↦ (⟨1, f⟩ : FinSeq E) :=
      fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mp hs 1
    exact FinSeq.measurable_append.comp (measurable_const.prodMk
      (hmk.comp (Measurable.of_eval fun _ ↦ hxU_meas.comp (measurable_pi_apply 0))))
  set pCap : ℝ := sphericalCapConst (1 / 4) * ((15 : ℝ) / 16) ^ (((d - 1 : ℕ) : ℝ) / 2)
  have hpCap_pos : 0 < pCap :=
    mul_pos (sphericalCapConst_pos (by norm_num)) (by positivity)
  have hHitProb : ∀ (i : Fin 1) (q : K), blockOf q = some i →
      ν {a : Metric.sphere (0 : E') 1 | Hits i q a} ≤ ENNReal.ofReal pCap := by
    intro _ q _
    have hcap_imp : ∀ a : Metric.sphere (0 : E') 1, Hits 0 q a →
        coneTail (q : E) ≠ 0 ∧
          (1 / 4 : ℝ) ≤ ⟪(a : E'), coneTail (q : E)⟫ / ‖coneTail (q : E)‖ := by
      intro a ha
      have hle0 : ‖(q : E) - baseOracle q‖ ≤ ‖(q : E) - coneVec (1 / 2) 0‖ := by
        have h0 : fixPts ⟨0, hmFix_pos⟩ = coneVec (1 / 2) 0 := by simp [fixPts]
        rw [← h0]
        exact nearestOfFin_le hmFix_pos fixPts (q : E) ⟨0, hmFix_pos⟩
      have hlt : ‖(q : E) - xUOf a‖ < ‖(q : E) - coneVec (1 / 2) 0‖ := lt_of_lt_of_le ha hle0
      have hsq : ‖(q : E) - xUOf a‖ ^ 2 < ‖(q : E) - coneVec (1 / 2) 0‖ ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg ((q : E) - xUOf a)]) hlt
      rw [← coneVec_coneHeight_coneTail hd1 (q : E)] at hsq
      dsimp only [xUOf] at hsq
      rw [norm_sq_coneVec_sub hd1, norm_sq_coneVec_sub hd1, sub_zero, norm_sub_sq_real,
        real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        mem_sphere_zero_iff_norm.mp a.property, mul_one] at hsq
      have hinner : (1 / 4 : ℝ) < ⟪(a : E'), coneTail (q : E)⟫ := by
        rw [real_inner_comm]; linarith
      have hv_pos : 0 < ‖coneTail (q : E)‖ := by
        have hcs := real_inner_le_norm (a : E') (coneTail (q : E))
        rw [mem_sphere_zero_iff_norm.mp a.property, one_mul] at hcs
        linarith
      have hv_le1 : ‖coneTail (q : E)‖ ≤ 1 := by
        have hq_mem := mem_euclideanCone.mp q.property
        have h1 : coneHeight (q : E) ≤ 1 := WithTop.coe_le_coe.mp hq_mem.2.1
        exact hq_mem.2.2.trans h1
      refine ⟨norm_pos_iff.mp hv_pos, ?_⟩
      rw [le_div_iff₀ hv_pos]
      nlinarith
    by_cases hv0 : coneTail (q : E) = 0
    · have hemp : {a : Metric.sphere (0 : E') 1 | Hits 0 q a} = ∅ := by
        ext a; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro ha; exact (hcap_imp a ha).1 hv0
      rw [hemp, measure_empty]; exact zero_le
    · have hsub : {a : Metric.sphere (0 : E') 1 | Hits 0 q a} ⊆
          {a : Metric.sphere (0 : E') 1 |
            (1 / 4 : ℝ) ≤ ⟪(a : E'), coneTail (q : E)⟫ / ‖coneTail (q : E)‖} :=
        fun a ha ↦ (hcap_imp a ha).2
      have hcap := spherical_cap_uniform_bound hd' (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (1 / 4 : ℝ) ≤ 1) hv0
      have h15 : (1 : ℝ) - (1 / 4 : ℝ) ^ 2 = 15 / 16 := by norm_num
      rw [h15] at hcap
      have hsqrt_le : Real.sqrt (1 / ((d - 1 : ℕ) : ℝ)) ≤ 1 := by
        have hd1' : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
        calc
          Real.sqrt (1 / ((d - 1 : ℕ) : ℝ)) ≤ Real.sqrt 1 :=
            Real.sqrt_le_sqrt ((div_le_one (by linarith)).mpr hd1')
          _ = 1 := Real.sqrt_one
      have hcap' : (ν {a : Metric.sphere (0 : E') 1 |
          (1 / 4 : ℝ) ≤ ⟪(a : E'), coneTail (q : E)⟫ / ‖coneTail (q : E)‖}).toReal ≤ pCap := by
        have hc_nonneg : 0 ≤ sphericalCapConst (1 / 4) := (sphericalCapConst_pos (by norm_num)).le
        calc
          (ν {a : Metric.sphere (0 : E') 1 |
              (1 / 4 : ℝ) ≤ ⟪(a : E'), coneTail (q : E)⟫ / ‖coneTail (q : E)‖}).toReal
              ≤ sphericalCapConst (1 / 4) * Real.sqrt (1 / ((d - 1 : ℕ) : ℝ)) *
                  ((15 : ℝ) / 16) ^ (((d - 1 : ℕ) : ℝ) / 2) := hcap
          _ ≤ sphericalCapConst (1 / 4) * 1 *
                ((15 : ℝ) / 16) ^ (((d - 1 : ℕ) : ℝ) / 2) := by gcongr
          _ = pCap := by dsimp only [pCap]; ring
      calc
        ν {a : Metric.sphere (0 : E') 1 | Hits 0 q a}
            ≤ ν {a : Metric.sphere (0 : E') 1 |
                (1 / 4 : ℝ) ≤ ⟪(a : E'), coneTail (q : E)⟫ / ‖coneTail (q : E)‖} :=
              measure_mono hsub
        _ = ENNReal.ofReal (ν {a : Metric.sphere (0 : E') 1 |
              (1 / 4 : ℝ) ≤ ⟪(a : E'), coneTail (q : E)⟫ / ‖coneTail (q : E)‖}).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal pCap := ENNReal.ofReal_le_ofReal hcap'
  have hrec_u : ∀ u : Fin 1 → Metric.sphere (0 : E') 1, R.QueryBound (o u) M ∧
      ENNReal.ofReal (1 / 10 : ℝ) ≤ R.prob {ω | ∃ out : FinSeq E,
        (R.alg ω).Outputs (o u) out ∧ out.toSet = (Hseq u).toSet} := fun u ↦
    hrec (Hseq u).toSet (o u) (hH_sub u) (Hseq u).toSet_finite (hH_card u) (ho_nn u)
  let S : Set (Ω × (Fin 1 → Metric.sphere (0 : E') 1)) := {z | ∃ out : FinSeq E,
    (R.alg z.1).Outputs (o z.2) out ∧ out.toSet = (Hseq z.2).toSet}
  have hS_meas : MeasurableSet S :=
    measurableSet_recovery_param R hR ho_meas hHseq_meas (fun u ↦ (hrec_u u).1)
  have hdet : ∀ ω : Ω,
      Measure.pi (fun _ : Fin 1 ↦ ν) {u : Fin 1 → Metric.sphere (0 : E') 1 | (ω, u) ∈ S} ≤
        ENNReal.ofReal ((M : ℝ) * pCap) := by
    intro ω
    have hstep_meas : Measurable (R.alg ω).step := by
      rw [RandomizedQueryAlg.alg_step]
      exact (RandomizedQueryAlg.isMeasurable_iff.mp hR).comp
        (measurable_const.prodMk measurable_id)
    have hblk_meas : ∀ i : Fin 1, MeasurableSet {q : K | blockOf q = some i} := fun i ↦ by
      fin_cases i; simp [blockOf]
    obtain ⟨hHitAll_meas, hNotMem_meas⟩ :=
      measurable_hitAll_and_notMem hstep_meas hbase_meas hblk_meas hHits_meas (fun _ ↦ hxU_meas)
    let Eω := {u : Fin 1 → Metric.sphere (0 : E') 1 | (ω, u) ∈ S}
    let HitAll := {u : Fin 1 → Metric.sphere (0 : E') 1 |
      Finset.univ ⊆ simHitSet (R.alg ω) baseOracle blockOf Hits hitAns u M initSimState}
    have hEω_meas : MeasurableSet Eω := hS_meas.preimage (measurable_const.prodMk measurable_id)
    let u₀ : Metric.sphere (0 : E') 1 :=
      ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by
        rw [mem_sphere_zero_iff_norm]
        exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (d - 1))).1 ⟨0, by omega⟩⟩
    have hHitAll_m : MeasurableSet HitAll := by
      have h := hHitAll_meas M ∅ (fun _ ↦ u₀) initSimState
      simpa only [Finset.compl_empty, mergeBlocks_empty] using h
    have hpin_inj : Function.Injective xUOf := fun a₁ a₂ h ↦ by
      have ht := congrArg coneTail h
      simp only [xUOf, coneTail_coneVec] at ht
      exact Subtype.ext (smul_right_injective E' (by norm_num : (1 / 2 : ℝ) ≠ 0) ht)
    have hnever : Measure.pi (fun _ : Fin 1 ↦ ν) (Eω \ HitAll) = 0 := by
      refine neverHit_recovery_measure_zero ν hAtomless (R.alg ω) baseOracle blockOf Hits hitAns
        (fun _ a ↦ xUOf a) (fun _ ↦ hpin_inj) M (hEω_meas.diff hHitAll_m) ?_ (hNotMem_meas M)
      intro u ⟨huE, huNot⟩
      obtain ⟨out, hout, hset⟩ := huE
      have hqb := (RandomizedQueryAlg.queryBound_iff.mp (hrec_u u).1) ω
      have hfin := finalOutput_simRun_eq_some_of_outputs hqb hout
      refine ⟨⟨out, hfin, fun i ↦ ?_⟩, huNot⟩
      fin_cases i
      rw [hset, hH_toSet]; exact Or.inr rfl
    have hpascal := pascal_hitAll_bound ν (R.alg ω) baseOracle blockOf Hits hitAns hpCap_pos.le
      hHit_slice_meas hHitProb hHitAll_meas M ∅ (fun _ ↦ u₀) initSimState
    simp only [Finset.compl_empty, Finset.card_empty, Nat.sub_zero, mergeBlocks_empty,
      Nat.choose_one_right, pow_one] at hpascal
    have hsub : Eω ⊆ HitAll ∪ (Eω \ HitAll) := fun u hu ↦ by
      by_cases h : u ∈ HitAll
      · exact Or.inl h
      · exact Or.inr ⟨hu, h⟩
    calc
      Measure.pi (fun _ : Fin 1 ↦ ν) Eω
          ≤ Measure.pi (fun _ : Fin 1 ↦ ν) (HitAll ∪ (Eω \ HitAll)) := measure_mono hsub
      _ ≤ Measure.pi (fun _ : Fin 1 ↦ ν) HitAll +
            Measure.pi (fun _ : Fin 1 ↦ ν) (Eω \ HitAll) := measure_union_le _ _
      _ = Measure.pi (fun _ : Fin 1 ↦ ν) HitAll := by rw [hnever, add_zero]
      _ ≤ ENNReal.ofReal ((M : ℝ) * pCap) := hpascal
  have hyao := yao_lower_bound (P := R.prob) (μ := Measure.pi fun _ : Fin 1 ↦ ν)
    hS_meas (fun u ↦ (hrec_u u).2) hdet
  have hp_le : (1 / 10 : ℝ) ≤ (M : ℝ) * pCap :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hyao
  have hpow_rel : ((15 : ℝ) / 16) ^ (((d - 1 : ℕ) : ℝ) / 2) *
      ((16 : ℝ) / 15) ^ ((d : ℝ) / 2) ≤ (16 : ℝ) / 15 := by
    have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
    rw [hd_sub]
    have h1 : ((15 : ℝ) / 16) ^ (((d : ℝ) - 1) / 2) =
        ((16 : ℝ) / 15) ^ (-(((d : ℝ) - 1) / 2)) := by
      have hinv : ((15 : ℝ) / 16) = ((16 : ℝ) / 15)⁻¹ := by norm_num
      rw [hinv, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
    rw [h1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 16 / 15)]
    have hexp : -(((d : ℝ) - 1) / 2) + (d : ℝ) / 2 = 1 / 2 := by ring
    rw [hexp]
    calc
      ((16 : ℝ) / 15) ^ ((1 : ℝ) / 2) ≤ ((16 : ℝ) / 15) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = (16 : ℝ) / 15 := Real.rpow_one _
  have hsc4_pos : 0 < sphericalCapConst (1 / 4) := sphericalCapConst_pos (by norm_num)
  have h1 : (1 / 10 : ℝ) * ((16 : ℝ) / 15) ^ ((d : ℝ) / 2) ≤
      (M : ℝ) * (sphericalCapConst (1 / 4) * ((16 : ℝ) / 15)) := by
    calc
      (1 / 10 : ℝ) * ((16 : ℝ) / 15) ^ ((d : ℝ) / 2)
          ≤ ((M : ℝ) * pCap) * ((16 : ℝ) / 15) ^ ((d : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hp_le (by positivity)
      _ = (M : ℝ) * sphericalCapConst (1 / 4) *
            (((15 : ℝ) / 16) ^ (((d - 1 : ℕ) : ℝ) / 2) * ((16 : ℝ) / 15) ^ ((d : ℝ) / 2)) := by
            dsimp only [pCap]; ring
      _ ≤ (M : ℝ) * sphericalCapConst (1 / 4) * ((16 : ℝ) / 15) :=
            mul_le_mul_of_nonneg_left hpow_rel (by positivity)
      _ = (M : ℝ) * (sphericalCapConst (1 / 4) * ((16 : ℝ) / 15)) := by ring
  have hden_pos : 0 < 10 * sphericalCapConst (1 / 4) * ((16 : ℝ) / 15) := by positivity
  rw [one_div_mul_eq_div, div_le_iff₀ hden_pos]
  linarith

/-- **Theorem `thm:lower-bound-nice-domains` (Bullet 2 — Unit-Height Euclidean Cone `C_d`)**:
There exists a universal constant `c > 0` such that for every `d ≥ 2` and `n ≥ 2`, every measurable
randomized adaptive algorithm that recovers every `n`-point hidden set in `C_d = euclideanCone d 1`
with probability at least `1 / 10` in `M` queries satisfies
`c * n * 2 ^ (0.0156 * d) ≤ M`. -/
theorem lower_bound_nice_cone :
    ∃ c > (0 : ℝ), ∀ (d n : ℕ), 2 ≤ d → 2 ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω]
        (R : RandomizedQueryAlg Ω (euclideanCone d (1 : ℝ)) (EuclideanSpace ℝ (Fin d))
          (FinSeq (EuclideanSpace ℝ (Fin d))))
        (M : ℕ),
        R.IsMeasurable →
        (∀ (H : Set (EuclideanSpace ℝ (Fin d)))
          (o : euclideanCone d (1 : ℝ) → EuclideanSpace ℝ (Fin d)),
          H ⊆ euclideanCone d (1 : ℝ) → H.Finite → H.ncard = n →
          IsNearestNeighborMap (euclideanCone d (1 : ℝ)) H o →
          R.QueryBound o M ∧
          ENNReal.ofReal (1 / 10 : ℝ) ≤ R.prob {ω | ∃ out : FinSeq (EuclideanSpace ℝ (Fin d)),
            (R.alg ω).Outputs o out ∧ out.toSet = H}) →
        c * (n : ℝ) * (2 : ℝ) ^ ((0.0156 : ℝ) * (d : ℝ)) ≤ (M : ℝ) := by
  obtain ⟨c₄, hc₄_pos, hcone4⟩ := lower_bound_cone_base
  set cSmall : ℝ := (1 / (30 * sphericalCapConst (1 / 4) * ((16 : ℝ) / 15)))
  have hcSmall_pos : 0 < cSmall := by
    have := sphericalCapConst_pos (by norm_num : (0 : ℝ) < 1 / 4); positivity
  set cDim2 : ℝ := 1 / (4 * (2 : ℝ) ^ ((0.0156 : ℝ) * 2))
  have hcDim2_pos : 0 < cDim2 := by positivity
  set c : ℝ := min c₄ (min cSmall cDim2)
  have hc_pos : 0 < c := lt_min hc₄_pos (lt_min hcSmall_pos hcDim2_pos)
  refine ⟨c, hc_pos, fun d n hd hn Ω _ R M hR hrec ↦ ?_⟩
  by_cases hn4 : 4 ≤ n
  · have h1 := hcone4 d (1 : ℝ) n hd (WithTop.coe_lt_coe.mpr zero_lt_one) hn4 R M hR hrec
    have hnum := two_rpow_00156_le_cone_base_rpow d
    have hτ_eq : (1 : ℝ) / (2 * (1 + coneGamma)) = 1 / (2 * (2 + Real.sqrt 2)) := by
      rw [coneGamma_eq_one_add_sqrt_two]; ring
    rw [← hτ_eq] at hnum
    have hcle : c ≤ c₄ := min_le_left _ _
    calc
      c * (n : ℝ) * (2 : ℝ) ^ ((0.0156 : ℝ) * (d : ℝ))
          ≤ c₄ * (n : ℝ) * (1 - (1 / (2 * (1 + coneGamma))) ^ 2)⁻¹ ^ ((d : ℝ) / 2) := by
            gcongr
      _ ≤ (M : ℝ) := h1
  · by_cases hd3 : 3 ≤ d
    · have hsm := lower_bound_unit_cone_small_n hd3 hn (by omega) R M hR hrec
      have hτ_lt : (1 : ℝ) / (2 * (2 + Real.sqrt 2)) < 1 / 4 := by
        have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hτ_pos : 0 < (1 : ℝ) / (2 * (2 + Real.sqrt 2)) := by positivity
      have h1 : (15 : ℝ) / 16 ≤ 1 - ((1 : ℝ) / (2 * (2 + Real.sqrt 2))) ^ 2 := by nlinarith
      have hbase_le : (1 - ((1 : ℝ) / (2 * (2 + Real.sqrt 2))) ^ 2)⁻¹ ≤ (16 : ℝ) / 15 := by
        calc
          (1 - ((1 : ℝ) / (2 * (2 + Real.sqrt 2))) ^ 2)⁻¹ ≤ ((15 : ℝ) / 16)⁻¹ :=
            inv_anti₀ (by norm_num) h1
          _ = (16 : ℝ) / 15 := by norm_num
      have hbase_nonneg : 0 ≤ (1 - ((1 : ℝ) / (2 * (2 + Real.sqrt 2))) ^ 2)⁻¹ :=
        inv_nonneg.mpr (by linarith)
      have hpow_le : (2 : ℝ) ^ ((0.0156 : ℝ) * (d : ℝ)) ≤ ((16 : ℝ) / 15) ^ ((d : ℝ) / 2) :=
        (two_rpow_00156_le_cone_base_rpow d).trans
          (Real.rpow_le_rpow hbase_nonneg hbase_le (by positivity))
      have hn3R : (n : ℝ) ≤ 3 := by exact_mod_cast (by omega : n ≤ 3)
      have hcle : c ≤ cSmall := (min_le_right _ _).trans (min_le_left _ _)
      calc
        c * (n : ℝ) * (2 : ℝ) ^ ((0.0156 : ℝ) * (d : ℝ))
            ≤ cSmall * 3 * ((16 : ℝ) / 15) ^ ((d : ℝ) / 2) := by gcongr
        _ = (1 / (10 * sphericalCapConst (1 / 4) * ((16 : ℝ) / 15))) *
              ((16 : ℝ) / 15) ^ ((d : ℝ) / 2) := by dsimp only [cSmall]; ring
        _ ≤ (M : ℝ) := hsm
    · have hd2 : d = 2 := by omega
      subst hd2
      let e₀ : EuclideanSpace ℝ (Fin 2) := coneVec 1 0
      have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
        have := congrArg coneHeight h0
        simp [e₀, coneHeight_coneVec (by omega : 1 ≤ 2), coneHeight_zero] at this
      have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (0 : EuclideanSpace ℝ (Fin 2)) + t • e₀ ∈ euclideanCone 2 (1 : ℝ) := fun t ht ↦ by
        rw [zero_add, mem_euclideanCone]
        refine ⟨by simp [e₀, coneHeight_smul, coneHeight_coneVec (by omega : 1 ≤ 2), ht.1], ?_,
          by simp [e₀, coneTail_smul, coneTail_coneVec, coneHeight_smul,
            coneHeight_coneVec (by omega : 1 ≤ 2), ht.1]⟩
        simp only [e₀, coneHeight_smul, coneHeight_coneVec (by omega : 1 ≤ 2), mul_one]
        exact WithTop.coe_le_coe.mpr ht.2
      have hlin := segment_lower_bound_inner he₀_ne zero_lt_one hseg
        (by norm_num : (0 : ℝ) < 1 / 10) hn R M hR hrec
      have hcle : c ≤ cDim2 := (min_le_right _ _).trans (min_le_right _ _)
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((0.0156 : ℝ) * 2) := by positivity
      calc
        c * (n : ℝ) * (2 : ℝ) ^ ((0.0156 : ℝ) * ((2 : ℕ) : ℝ))
            ≤ cDim2 * (n : ℝ) * (2 : ℝ) ^ ((0.0156 : ℝ) * 2) := by
              norm_num; gcongr
        _ = (n : ℝ) / 4 := by dsimp only [cDim2]; field_simp [hpow_pos.ne']
        _ ≤ (M : ℝ) := hlin

/-- **Theorem `thm:lower-bound-nice-domains` (Lower Bounds in Nice Domains, Section 1.1)**:
Combines both bullets of Theorem 1.3 for all `d ≥ 2` and `n ≥ 2`:
* On the closed unit $\ell_2$-ball $\overline{B}_2^d$, recovering any $n$-point hidden set with
  probability at least $1/10$ requires $\Omega(n + 2^{0.2075 d})$ queries.
* On the unit-height $\ell_2$-cone $C_d = C_d^1$, recovering any $n$-point hidden set with
  probability at least $1/10$ requires $\Omega(n \cdot 2^{0.0156 d})$ queries. -/
theorem lower_bound_nice_domains :
    (∃ c > (0 : ℝ), ∀ (d n : ℕ), 2 ≤ d → 2 ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω]
        (R : RandomizedQueryAlg Ω (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
          (EuclideanSpace ℝ (Fin d)) (FinSeq (EuclideanSpace ℝ (Fin d))))
        (M : ℕ),
        R.IsMeasurable →
        (∀ (H : Set (EuclideanSpace ℝ (Fin d)))
          (o : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)),
          H ⊆ closedBall 0 1 → H.Finite → H.ncard = n →
          IsNearestNeighborMap (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) H o →
          R.QueryBound o M ∧
          ENNReal.ofReal (1 / 10 : ℝ) ≤ R.prob {ω | ∃ out : FinSeq (EuclideanSpace ℝ (Fin d)),
            (R.alg ω).Outputs o out ∧ out.toSet = H}) →
        c * ((n : ℝ) + (2 : ℝ) ^ ((0.2075 : ℝ) * (d : ℝ))) ≤ (M : ℝ)) ∧
    (∃ c > (0 : ℝ), ∀ (d n : ℕ), 2 ≤ d → 2 ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω]
        (R : RandomizedQueryAlg Ω (euclideanCone d (1 : ℝ)) (EuclideanSpace ℝ (Fin d))
          (FinSeq (EuclideanSpace ℝ (Fin d))))
        (M : ℕ),
        R.IsMeasurable →
        (∀ (H : Set (EuclideanSpace ℝ (Fin d)))
          (o : euclideanCone d (1 : ℝ) → EuclideanSpace ℝ (Fin d)),
          H ⊆ euclideanCone d (1 : ℝ) → H.Finite → H.ncard = n →
          IsNearestNeighborMap (euclideanCone d (1 : ℝ)) H o →
          R.QueryBound o M ∧
          ENNReal.ofReal (1 / 10 : ℝ) ≤ R.prob {ω | ∃ out : FinSeq (EuclideanSpace ℝ (Fin d)),
            (R.alg ω).Outputs o out ∧ out.toSet = H}) →
        c * (n : ℝ) * (2 : ℝ) ^ ((0.0156 : ℝ) * (d : ℝ)) ≤ (M : ℝ)) :=
  ⟨lower_bound_nice_ball, lower_bound_nice_cone⟩

end ConeDirectSum

end Papers.arxiv_2608_07352
