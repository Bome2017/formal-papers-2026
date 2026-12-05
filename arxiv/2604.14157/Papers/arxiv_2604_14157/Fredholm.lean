module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clement Boateng Ampadu, "Derivative Type
   Mapping Theorem for the Interpolative Berinde Weak Contraction in Metric Spaces with
   Application", arXiv:2604.14157 (v1), https://arxiv.org/abs/2604.14157. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2604_14157.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 3: Application to Nonlinear Fredholm Integral Equations (arXiv:2604.14157v1)

Formalizes Section 3 (`L183-L211`) on the canonical Banach space `C(I, ℝ)` (`I = [0, 1]`,
equipped with the supremum metric `ContinuousMap.dist_eq_iSup`):
- Defines `fredholmOp v₀ K u` representing the Fredholm integral operator (equation (3.2)):
  $$Fu(t) = v_0(t) + \int_0^1 K(t, s, u(s))\,ds$$
  for continuous `v₀ : C(I, ℝ)` and continuous `K : I × I × ℝ → ℝ` (note the typo
  `K : [0,1] × [0,1] × Y → ℝ` in `L190`, which should be `ℝ` as the third argument receives
  `u(s) ∈ ℝ`).
- Proves `not_boundedSpace_continuousMap_Icc`: `C(I, ℝ)` is **not** `d`-bounded (`¬ BoundedSpace`),
  so the final step of the paper's proof of Theorem 3.1 (`L210`), which invokes Theorem 2.3,
  fails independently of Theorem 2.3 itself.
- Proves the literal statement of Theorem 3.1 (`thm_3_1_fredholm_unique`): under the universal
  pointwise hypothesis for all `u, v : C(I, ℝ)` and `s, t ∈ I` with `IsDerivativeKernel φ`,
  constructing continuous bump/tent test functions forcing `u_s(s) = F(u_s)(s)` yields
  `derivWithin φ (Ici 0) 0 = 0` and `K(t, s, r) = K(t, s, 0)` for all `t, s, r`, so `fredholmOp`
  is constant and admits a unique fixed point in `C(I, ℝ)`.

## Main declarations

- `Papers.«arxiv-2604.14157».fredholmOp`: continuous Fredholm operator `(3.2)` on `C(I, ℝ)`.
- `Papers.«arxiv-2604.14157».intervalIntegrable_fredholmOp`: interval integrability of the
  Fredholm integrand on `[0, 1]`.
- `Papers.«arxiv-2604.14157».dist_continuousMap_Icc_eq_max`: attainment of the supremum metric
  on `C(I, ℝ)`.
- `Papers.«arxiv-2604.14157».not_boundedSpace_continuousMap_Icc`: `¬ BoundedSpace C(I, ℝ)`.
- `Papers.«arxiv-2604.14157».thm_3_1_fredholm_unique`: literal Theorem 3.1.
- `Papers.«arxiv-2604.14157».thm_3_1_hypotheses_nonvacuous`: joint-hypothesis non-vacuity
  witness for Theorem 3.1.

## Source correspondence

- Equation (3.1)-(3.2) (`L186-L196`): `fredholmOp`, `intervalIntegrable_fredholmOp`.
- Supremum norm on `C[0, 1]`: `dist_continuousMap_Icc_eq_max`.
- Proof gap at `L210` (`C[0,1]` is unbounded): `not_boundedSpace_continuousMap_Icc`.
- Theorem 3.1 (`L192-L211`): `thm_3_1_fredholm_unique`, `thm_3_1_hypotheses_nonvacuous`.

## Formalization notes

- `L190` prints `K : [0,1] × [0,1] × Y → ℝ`; the third domain factor is ℝ since `K` is evaluated
  at `(t, s, u(s))` in (3.1)-(3.2).
- `L205` pulls `dφ/dq` inside the `s`-integral, which fails for nonlinear kernels such as
  `φ(t) = t^2` unless `φ'` is concave/subadditive, and `L210` relies on the refuted Theorem 2.3 on
  `C[0, 1]`, which is not `d`-bounded. Nevertheless, the literal statement of Theorem 3.1 holds
  because its universal pointwise hypothesis forces `φ'(0) = 0` and `K(t, s, r) = K(t, s, 0)`.
-/

public section

namespace Papers.arxiv_2604_14157

open Filter Function Metric MeasureTheory Set
open scoped Topology unitInterval Interval

private noncomputable def fredholmEval (v₀ : C(I, ℝ)) (K : I × I × ℝ → ℝ)
    (u : C(I, ℝ)) (t : I) : ℝ :=
  v₀ t + ∫ s in (0 : ℝ)..1, K (t, Set.projIcc 0 1 zero_le_one s, u (Set.projIcc 0 1 zero_le_one s))

private lemma continuous_fredholmEval_integrand (K : I × I × ℝ → ℝ) (hK : Continuous K)
    (u : C(I, ℝ)) :
    Continuous (fun p : I × ℝ ↦
      K (p.1, Set.projIcc 0 1 zero_le_one p.2, u (Set.projIcc 0 1 zero_le_one p.2))) := by
  have hp : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  exact hK.comp (continuous_fst.prodMk
    ((hp.comp continuous_snd).prodMk (u.continuous.comp (hp.comp continuous_snd))))

/-- Continuous Fredholm integral operator on `C(I, ℝ)` (`I = [0, 1]`):
`Fu(t) = v₀(t) + ∫ s in 0..1, K(t, s, u(s))`. -/
noncomputable def fredholmOp (v₀ : C(I, ℝ)) {K : I × I × ℝ → ℝ} (hK : Continuous K)
    (u : C(I, ℝ)) : C(I, ℝ) where
  toFun := fredholmEval v₀ K u
  continuous_toFun := by
    have hint : Continuous (fun t : I ↦
        ∫ s in (0 : ℝ)..1,
          K (t, Set.projIcc 0 1 zero_le_one s, u (Set.projIcc 0 1 zero_le_one s))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (continuous_fredholmEval_integrand K hK u) 0 1
    exact v₀.continuous.add hint

lemma fredholmOp_def (v₀ : C(I, ℝ)) {K : I × I × ℝ → ℝ} (hK : Continuous K)
    (u : C(I, ℝ)) (t : I) :
    fredholmOp v₀ hK u t =
      v₀ t + ∫ s in (0 : ℝ)..1,
        K (t, Set.projIcc 0 1 zero_le_one s, u (Set.projIcc 0 1 zero_le_one s)) := by
  unfold fredholmOp fredholmEval
  rfl

@[simp, grind =]
lemma fredholmOp_apply (v₀ : C(I, ℝ)) {K : I × I × ℝ → ℝ} (hK : Continuous K)
    (u : C(I, ℝ)) (t : I) :
    fredholmOp v₀ hK u t =
      v₀ t + ∫ s in (0 : ℝ)..1,
        K (t, Set.projIcc 0 1 zero_le_one s, u (Set.projIcc 0 1 zero_le_one s)) := by
  rw [fredholmOp_def]

/-- Continuity of the Fredholm integrand guarantees interval integrability on `[0, 1]`. -/
theorem intervalIntegrable_fredholmOp {K : I × I × ℝ → ℝ} (hK : Continuous K)
    (u : C(I, ℝ)) (t : I) :
    IntervalIntegrable
      (fun s : ℝ ↦
        K (t, Set.projIcc 0 1 zero_le_one s, u (Set.projIcc 0 1 zero_le_one s)))
      volume 0 1 :=
  ((continuous_fredholmEval_integrand K hK u).comp
    (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1

/-- On `C(I, ℝ)`, Mathlib's supremum metric `dist u v` bounds every pointwise difference
`|u t - v t|` and is attained at some point `t ∈ I`. -/
theorem dist_continuousMap_Icc_eq_max (u v : C(I, ℝ)) :
    (∀ t : I, |u t - v t| ≤ dist u v) ∧ ∃ t : I, dist u v = |u t - v t| := by
  refine ⟨fun t ↦ ?_, ?_⟩
  · simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := u) (g := v) (x := t)
  · have hcont : Continuous (fun t : I ↦ |u t - v t|) := (u.continuous.sub v.continuous).abs
    obtain ⟨t, _, ht_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
    refine ⟨t, le_antisymm ?_ ?_⟩
    · rw [ContinuousMap.dist_le (abs_nonneg _)]
      intro y
      rw [Real.dist_eq]
      exact ht_max (mem_univ y)
    · simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := u) (g := v) (x := t)

/-- `C(I, ℝ)` equipped with the supremum metric is not `d`-bounded (`¬ BoundedSpace C(I, ℝ)`).
-/
theorem not_boundedSpace_continuousMap_Icc : ¬ BoundedSpace C(I, ℝ) := by
  intro hb
  rw [Metric.boundedSpace_iff] at hb
  obtain ⟨C, hC⟩ := hb
  obtain ⟨n, hn⟩ := exists_nat_gt C
  let f0 : C(I, ℝ) := ContinuousMap.const I (0 : ℝ)
  let fn : C(I, ℝ) := ContinuousMap.const I (n : ℝ)
  have hle : dist fn f0 ≤ C := hC fn f0
  have hd : dist fn f0 = (n : ℝ) := by
    have hpt : (n : ℝ) ≤ dist fn f0 := by
      have h1 := ContinuousMap.dist_apply_le_dist (f := fn) (g := f0) (x := (0 : I))
      simpa [fn, f0, Real.dist_eq] using h1
    have h2 : dist fn f0 ≤ (n : ℝ) := by
      rw [ContinuousMap.dist_le (by positivity)]
      intro x
      simp [fn, f0]
    linarith
  linarith

private noncomputable def tentFun (s : I) (δ : ℝ) (R : ℝ) : C(I, ℝ) where
  toFun τ := R * max 0 (1 - |(τ : ℝ) - (s : ℝ)| / δ)
  continuous_toFun := by fun_prop

private lemma tentFun_self (s : I) (δ R : ℝ) :
    tentFun s δ R s = R := by
  simp [tentFun]

private lemma abs_tentFun_le (s : I) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) (τ : I) :
    |tentFun s δ R τ| ≤ |R| := by
  dsimp [tentFun]
  have h0 : 0 ≤ max (0 : ℝ) (1 - |(τ : ℝ) - (s : ℝ)| / δ) := le_max_left _ _
  have h1 : max (0 : ℝ) (1 - |(τ : ℝ) - (s : ℝ)| / δ) ≤ 1 := by
    refine max_le (by norm_num) ?_
    have hdiv : 0 ≤ |(τ : ℝ) - (s : ℝ)| / δ := div_nonneg (abs_nonneg _) hδ.le
    linarith
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg R) h1

private lemma tentFun_eq_zero_of_abs_ge (s : I) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) (τ : I)
    (hτ : δ ≤ |(τ : ℝ) - (s : ℝ)|) : tentFun s δ R τ = 0 := by
  dsimp [tentFun]
  have h1 : 1 ≤ |(τ : ℝ) - (s : ℝ)| / δ := (one_le_div hδ).mpr hτ
  have hmax : max (0 : ℝ) (1 - |(τ : ℝ) - (s : ℝ)| / δ) = 0 := max_eq_left (by linarith)
  rw [hmax, mul_zero]

private lemma continuous_fredholm_param (v₀ : C(I, ℝ)) {K : I × I × ℝ → ℝ} (hK : Continuous K)
    (s : I) {δ : ℝ} :
    Continuous (fun R : ℝ ↦ R - fredholmOp v₀ hK (tentFun s δ R) s) := by
  have hf : Continuous (fun p : ℝ × ℝ ↦
      K (s, Set.projIcc 0 1 zero_le_one p.2,
        tentFun s δ p.1 (Set.projIcc 0 1 zero_le_one p.2))) := by
    have hp : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
    have ht : Continuous (fun p : ℝ × ℝ ↦
        tentFun s δ p.1 (Set.projIcc 0 1 zero_le_one p.2)) := by
      dsimp [tentFun]
      fun_prop
    exact hK.comp (continuous_const.prodMk ((hp.comp continuous_snd).prodMk ht))
  have hint : Continuous (fun R : ℝ ↦
      ∫ x in (0 : ℝ)..1,
        K (s, Set.projIcc 0 1 zero_le_one x,
          tentFun s δ R (Set.projIcc 0 1 zero_le_one x))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1
  have heq : (fun R : ℝ ↦ R - fredholmOp v₀ hK (tentFun s δ R) s) =
      fun R : ℝ ↦ R - (v₀ s + ∫ x in (0 : ℝ)..1,
        K (s, Set.projIcc 0 1 zero_le_one x,
          tentFun s δ R (Set.projIcc 0 1 zero_le_one x))) := by
    ext R
    rw [fredholmOp_apply]
  rw [heq]
  exact continuous_id.sub (continuous_const.add hint)

private lemma exists_fixed_value_at (v₀ : C(I, ℝ)) {K : I × I × ℝ → ℝ} (hK : Continuous K)
    (s : I) : ∃ u : C(I, ℝ), u s = fredholmOp v₀ hK u s := by
  let B0 : ℝ := ‖∫ x in (0 : ℝ)..1, K (s, Set.projIcc 0 1 zero_le_one x, 0)‖
  let R : ℝ := |v₀ s| + B0 + 1
  have hR_pos : 0 < R := by positivity
  let S : Set (I × I × ℝ) := univ ×ˢ univ ×ˢ Icc (-R) R
  have hcomp : IsCompact S :=
    (isCompact_univ.prod (isCompact_univ.prod isCompact_Icc))
  have hne : S.Nonempty := ⟨(0, 0, 0), mem_univ _, mem_univ _, ⟨by linarith, by linarith⟩⟩
  obtain ⟨p, _, hp_max⟩ := hcomp.exists_isMaxOn hne (hK.abs.continuousOn)
  let M : ℝ := |K p| + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := 1 / (8 * M)
  have hδ_pos : 0 < δ := by positivity
  have hbound : ∀ (r : ℝ) (hr : |r| ≤ R),
      |fredholmOp v₀ hK (tentFun s δ r) s -
        (v₀ s + ∫ x in (0 : ℝ)..1, K (s, Set.projIcc 0 1 zero_le_one x, 0))| ≤ 1 / 2 := by
    intro r hr
    let g1 : ℝ → ℝ := fun x ↦
      K (s, Set.projIcc 0 1 zero_le_one x, tentFun s δ r (Set.projIcc 0 1 zero_le_one x))
    let g0 : ℝ → ℝ := fun x ↦ K (s, Set.projIcc 0 1 zero_le_one x, 0)
    have hg1_cont : Continuous g1 := by
      have hp : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
      exact hK.comp (continuous_const.prodMk (hp.prodMk (by dsimp [tentFun]; fun_prop)))
    have hg0_cont : Continuous g0 := by
      have hp : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
      exact hK.comp (continuous_const.prodMk (hp.prodMk continuous_const))
    have hi1 : IntervalIntegrable g1 volume 0 1 := hg1_cont.intervalIntegrable 0 1
    have hi0 : IntervalIntegrable g0 volume 0 1 := hg0_cont.intervalIntegrable 0 1
    have hsub : fredholmOp v₀ hK (tentFun s δ r) s -
        (v₀ s + ∫ x in (0 : ℝ)..1, g0 x) = ∫ x in (0 : ℝ)..1, (g1 x - g0 x) := by
      rw [fredholmOp_apply, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi0]
    rw [hsub]
    let a : ℝ := max 0 ((s : ℝ) - δ)
    let b : ℝ := min 1 ((s : ℝ) + δ)
    have ha0 : 0 ≤ a := le_max_left _ _
    have hb1 : b ≤ 1 := min_le_left _ _
    have hab : a ≤ b := by
      dsimp [a, b]
      exact max_le (le_min zero_le_one (by linarith [s.2.1]))
        (le_min (by linarith [s.2.2]) (by linarith))
    have hsplit1 : ∫ x in (0 : ℝ)..1, (g1 x - g0 x) =
        (∫ x in (0 : ℝ)..a, (g1 x - g0 x)) +
        ((∫ x in a..b, (g1 x - g0 x)) + ∫ x in b..1, (g1 x - g0 x)) := by
      have hid := hi1.sub hi0
      have h0a : IntervalIntegrable (fun x ↦ g1 x - g0 x) volume 0 a :=
        hid.mono_set (by rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le ha0]; exact fun x hx ↦
          ⟨hx.1, hx.2.trans (le_trans hab hb1)⟩)
      have hab_i : IntervalIntegrable (fun x ↦ g1 x - g0 x) volume a b :=
        hid.mono_set (by rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hab]; exact fun x hx ↦
          ⟨le_trans ha0 hx.1, hx.2.trans hb1⟩)
      have hb1_i : IntervalIntegrable (fun x ↦ g1 x - g0 x) volume b 1 :=
        hid.mono_set (by rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hb1]; exact fun x hx ↦
          ⟨le_trans (le_trans ha0 hab) hx.1, hx.2⟩)
      have h1 := intervalIntegral.integral_add_adjacent_intervals hab_i hb1_i
      have h0b : IntervalIntegrable (fun x ↦ g1 x - g0 x) volume 0 b :=
        h0a.trans hab_i
      have h2 := intervalIntegral.integral_add_adjacent_intervals h0b hb1_i
      have h3 := intervalIntegral.integral_add_adjacent_intervals h0a hab_i
      linarith
    have hleft : ∫ x in (0 : ℝ)..a, (g1 x - g0 x) = 0 := by
      by_cases ha : a = 0
      · rw [ha, intervalIntegral.integral_same]
      · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
        have ha_eq : a = (s : ℝ) - δ := by
          rcases le_or_gt ((s : ℝ) - δ) 0 with hle | hlt
          · exact absurd (max_eq_left hle : a = 0) ha
          · exact max_eq_right hlt.le
        have hcongr : ∫ x in (0 : ℝ)..a, (g1 x - g0 x) = ∫ _ in (0 : ℝ)..a, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [Set.uIcc_of_le ha0] at hx
          have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (le_trans hab hb1)⟩
          have hge : δ ≤ |(Set.projIcc 0 1 zero_le_one x : ℝ) - (s : ℝ)| := by
            rw [Set.projIcc_of_mem zero_le_one hx_mem]
            have hle_a : x ≤ (s : ℝ) - δ := ha_eq ▸ hx.2
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]
            linarith
          have ht0 := tentFun_eq_zero_of_abs_ge s hδ_pos r (Set.projIcc 0 1 zero_le_one x) hge
          dsimp [g1, g0]
          rw [ht0, sub_self]
        rw [hcongr, intervalIntegral.integral_zero]
    have hright : ∫ x in b..1, (g1 x - g0 x) = 0 := by
      by_cases hb : b = 1
      · rw [hb, intervalIntegral.integral_same]
      · have hb_lt : b < 1 := lt_of_le_of_ne hb1 hb
        have hb_eq : b = (s : ℝ) + δ := by
          rcases le_or_gt 1 ((s : ℝ) + δ) with hle | hlt
          · exact absurd (min_eq_left hle : b = 1) hb
          · exact min_eq_right hlt.le
        have hcongr : ∫ x in b..1, (g1 x - g0 x) = ∫ _ in b..1, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [Set.uIcc_of_le hb1] at hx
          have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨(le_trans ha0 hab).trans hx.1, hx.2⟩
          have hge : δ ≤ |(Set.projIcc 0 1 zero_le_one x : ℝ) - (s : ℝ)| := by
            rw [Set.projIcc_of_mem zero_le_one hx_mem]
            have hle_b : (s : ℝ) + δ ≤ x := hb_eq ▸ hx.1
            rw [abs_of_nonneg (by linarith)]
            linarith
          have ht0 := tentFun_eq_zero_of_abs_ge s hδ_pos r (Set.projIcc 0 1 zero_le_one x) hge
          dsimp [g1, g0]
          rw [ht0, sub_self]
        rw [hcongr, intervalIntegral.integral_zero]
    rw [hsplit1, hleft, hright, zero_add, add_zero]
    have hpt : ∀ x ∈ Ι a b, ‖g1 x - g0 x‖ ≤ 2 * M := by
      intro x _
      dsimp [g1, g0]
      have hp1 : (s, Set.projIcc 0 1 zero_le_one x,
          tentFun s δ r (Set.projIcc 0 1 zero_le_one x)) ∈ S := by
        refine ⟨mem_univ _, mem_univ _, abs_le.mp ?_⟩
        exact (abs_tentFun_le s hδ_pos r _).trans hr
      have hp0 : (s, Set.projIcc 0 1 zero_le_one x, (0 : ℝ)) ∈ S :=
        ⟨mem_univ _, mem_univ _, ⟨by linarith, by linarith⟩⟩
      have h1 : |K (s, Set.projIcc 0 1 zero_le_one x,
          tentFun s δ r (Set.projIcc 0 1 zero_le_one x))| ≤ |K p| := hp_max hp1
      have h0 : |K (s, Set.projIcc 0 1 zero_le_one x, 0)| ≤ |K p| := hp_max hp0
      change |K (s, Set.projIcc 0 1 zero_le_one x,
              tentFun s δ r (Set.projIcc 0 1 zero_le_one x)) -
            K (s, Set.projIcc 0 1 zero_le_one x, 0)| ≤ 2 * M
      calc |K (s, Set.projIcc 0 1 zero_le_one x,
              tentFun s δ r (Set.projIcc 0 1 zero_le_one x)) -
            K (s, Set.projIcc 0 1 zero_le_one x, 0)|
          ≤ |K (s, Set.projIcc 0 1 zero_le_one x,
              tentFun s δ r (Set.projIcc 0 1 zero_le_one x))| +
            |K (s, Set.projIcc 0 1 zero_le_one x, 0)| := abs_sub _ _
        _ ≤ |K p| + |K p| := add_le_add h1 h0
        _ ≤ 2 * M := by dsimp [M]; linarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs] at hnorm
    have hlen : |b - a| ≤ 2 * δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      have h1 : b ≤ (s : ℝ) + δ := min_le_right _ _
      have h2 : (s : ℝ) - δ ≤ a := le_max_right _ _
      linarith
    calc |∫ x in a..b, (g1 x - g0 x)|
        ≤ (2 * M) * |b - a| := hnorm
      _ ≤ (2 * M) * (2 * δ) := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 1 / 2 := by dsimp [δ]; field_simp [hM_pos.ne']; norm_num
  let g : ℝ → ℝ := fun r ↦ r - fredholmOp v₀ hK (tentFun s δ r) s
  have hg_cont : ContinuousOn g (Icc (-R) R) :=
    (continuous_fredholm_param v₀ hK s).continuousOn
  have hg_lo : g (-R) ≤ 0 := by
    have hb := (abs_le.mp (hbound (-R) (by simp [abs_of_pos hR_pos]))).1
    have hv : |v₀ s + ∫ x in (0 : ℝ)..1, K (s, Set.projIcc 0 1 zero_le_one x, 0)| ≤
        |v₀ s| + B0 := abs_add_le _ _
    have hv' := (abs_le.mp hv).1
    dsimp [g]
    linarith
  have hg_hi : 0 ≤ g R := by
    have hb := (abs_le.mp (hbound R (by simp [abs_of_pos hR_pos]))).2
    have hv : |v₀ s + ∫ x in (0 : ℝ)..1, K (s, Set.projIcc 0 1 zero_le_one x, 0)| ≤
        |v₀ s| + B0 := abs_add_le _ _
    have hv' := (abs_le.mp hv).2
    dsimp [g]
    linarith
  have hmem : (0 : ℝ) ∈ Icc (g (-R)) (g R) := ⟨hg_lo, hg_hi⟩
  obtain ⟨r0, _, hr0_eq⟩ :=
    intermediate_value_Icc (by linarith : -R ≤ R) hg_cont hmem
  refine ⟨tentFun s δ r0, ?_⟩
  rw [tentFun_self s δ r0]
  dsimp [g] at hr0_eq
  linarith

/-- Unconditional uniqueness and existence of a fixed point for `fredholmOp v₀ hK` under the
universal pointwise derivative-type Berinde condition on `C(I, ℝ)`: for continuous `v₀ : C(I, ℝ)`,
continuous `K : I × I × ℝ → ℝ`, a derivative kernel `φ`, and constants `lam ∈ [0, 1)`,
`alpha ∈ (0, 1)` satisfying the pointwise contraction bound for all `u, v : C(I, ℝ)` and
`s, t ∈ I`, `fredholmOp v₀ hK` admits a unique fixed point in `C(I, ℝ)` (indeed, the hypothesis
forces `derivWithin φ (Ici 0) 0 = 0` and `K(t, s, r) = K(t, s, 0)` everywhere, making the
operator constant). -/
theorem thm_3_1_fredholm_unique (v₀ : C(I, ℝ)) {K : I × I × ℝ → ℝ} (hK : Continuous K)
    {φ : ℝ → ℝ} (hφ : IsDerivativeKernel φ) (lam alpha : ℝ)
    (hlam : lam ∈ Ico (0 : ℝ) 1) (halpha : alpha ∈ Ioo (0 : ℝ) 1)
    (hineq : ∀ (u v : C(I, ℝ)) (s t : I),
      derivWithin φ (Ici 0) |K (t, s, u s) - K (t, s, v s)| ≤
        lam * (derivWithin φ (Ici 0) |u s - v s|) ^ alpha *
          (derivWithin φ (Ici 0) |u s - fredholmOp v₀ hK u s|) ^ (1 - alpha)) :
    ∃! u : C(I, ℝ), IsFixedPt (fredholmOp v₀ hK) u := by
  have hzero : derivWithin φ (Ici 0) 0 = 0 := by
    obtain ⟨u0, hu0⟩ := exists_fixed_value_at v₀ hK 0
    have h0 := hineq u0 u0 0 0
    rw [sub_self, abs_zero, hu0, sub_self, abs_zero] at h0
    set d0 : ℝ := derivWithin φ (Ici 0) 0
    have hd0_nn : 0 ≤ d0 := hφ.derivWithin_zero_nonneg
    have hpow : d0 ^ alpha * d0 ^ (1 - alpha) = d0 := by
      rw [← Real.rpow_add' hd0_nn (by linarith : alpha + (1 - alpha) ≠ 0)]
      simp
    rw [mul_assoc, hpow] at h0
    nlinarith [hlam.2]
  have hK_const : ∀ t s : I, ∀ r : ℝ, K (t, s, r) = K (t, s, 0) := by
    have hK_eq_u : ∀ (u : C(I, ℝ)) (s t : I) (r : ℝ),
        u s = fredholmOp v₀ hK u s → K (t, s, r) = K (t, s, u s) := by
      intro u s t r hu
      have h := hineq u (ContinuousMap.const I r) s t
      rw [← hu, sub_self, abs_zero, hzero] at h
      have h1a : 1 - alpha ≠ 0 := by linarith [halpha.2]
      rw [Real.zero_rpow h1a, mul_zero] at h
      simp only [ContinuousMap.const_apply] at h
      by_contra hne
      have hpos : 0 < |K (t, s, u s) - K (t, s, r)| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
      have hφ' := hφ
      rw [isDerivativeKernel_iff] at hφ'
      have hdpos : 0 < derivWithin φ (Ici 0) |K (t, s, u s) - K (t, s, r)| := hφ'.2.2 _ hpos
      linarith
    intro t s r
    obtain ⟨us, hus⟩ := exists_fixed_value_at v₀ hK s
    have h1 := hK_eq_u us s t r hus
    have h2 := hK_eq_u us s t 0 hus
    exact h1.trans h2.symm
  let c₀ : C(I, ℝ) := fredholmOp v₀ hK (ContinuousMap.const I 0)
  have hOp_const : ∀ u : C(I, ℝ), fredholmOp v₀ hK u = c₀ := by
    intro u
    ext t
    rw [fredholmOp_apply, fredholmOp_apply]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    exact hK_const t (Set.projIcc 0 1 zero_le_one x) _
  refine ⟨c₀, ?_, fun u hu ↦ ?_⟩
  · dsimp [IsFixedPt]
    exact hOp_const c₀
  · dsimp [IsFixedPt] at hu
    rw [hOp_const u] at hu
    exact hu.symm

/-- Joint-hypothesis non-vacuity witness for `thm_3_1_fredholm_unique`: there exist non-constant
`v₀ : C(I, ℝ)`, non-constant continuous `K : I × I × ℝ → ℝ`, a derivative kernel `φ`, and
constants `lam ∈ [0, 1)`, `alpha ∈ (0, 1)` satisfying all hypotheses of `thm_3_1_fredholm_unique`.
-/
theorem thm_3_1_hypotheses_nonvacuous :
    ∃ (v₀ : C(I, ℝ)) (K : I × I × ℝ → ℝ) (hK : Continuous K) (φ : ℝ → ℝ),
      (∃ t₁ t₂ : I, v₀ t₁ ≠ v₀ t₂) ∧
        (∃ p₁ p₂ : I × I × ℝ, K p₁ ≠ K p₂) ∧
        IsDerivativeKernel φ ∧
        ∃ lam ∈ Ico (0 : ℝ) 1, ∃ alpha ∈ Ioo (0 : ℝ) 1,
          ∀ (u v : C(I, ℝ)) (s t : I),
            derivWithin φ (Ici 0) |K (t, s, u s) - K (t, s, v s)| ≤
              lam * (derivWithin φ (Ici 0) |u s - v s|) ^ alpha *
                (derivWithin φ (Ici 0) |u s - fredholmOp v₀ hK u s|) ^ (1 - alpha) := by
  let v₀ : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let K : I × I × ℝ → ℝ := fun p ↦ (p.1 : ℝ) * (p.2.1 : ℝ)
  have hK : Continuous K := by fun_prop
  refine ⟨v₀, K, hK, halfSqKernel, ?_, ?_, isDerivativeKernel_halfSqKernel,
    1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, fun u v s t ↦ ?_⟩
  · refine ⟨0, 1, ?_⟩
    simp [v₀]
  · refine ⟨(0, 0, 0), (1, 1, 0), ?_⟩
    simp [K]
  · have hK0 : |K (t, s, u s) - K (t, s, v s)| = 0 := by
      simp [K]
    rw [hK0, derivWithin_halfSqKernel le_rfl]
    rw [derivWithin_halfSqKernel (abs_nonneg _), derivWithin_halfSqKernel (abs_nonneg _)]
    have h1 : (0 : ℝ) ≤ |u s - v s| ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (abs_nonneg _) _
    have h2 : (0 : ℝ) ≤ |u s - fredholmOp v₀ hK u s| ^ (1 - (1 : ℝ) / 2) :=
      Real.rpow_nonneg (abs_nonneg _) _
    positivity

end Papers.arxiv_2604_14157
