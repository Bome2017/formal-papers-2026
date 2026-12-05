module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Hindov, Evgeniy Lokharu, "On a class
   of sharp Sobolev type estimates with weights", arXiv:2605.25637,
   https://arxiv.org/abs/2605.25637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25637.Defs
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Forward Sobolev Identification: `TauCeti.Wkp0 → InH1k0`

This module establishes the isometric identification `evalIteratedGradient` between
`TauCeti.IteratedGradient ℝ j` and `ℝ`, and proves the forward direction of the Sobolev space
equivalence: every `U : TauCeti.Wkp0 volume unitIntervalOpen 2 k` (`k ≥ 1`) admits a canonical
`C^{k-1}([0, 1])` representative `u` satisfying `InH1k0 k u`, `Wkp.value k U =ᵐ u`, and
`u^{(k)} =ᵐ fun x => evalIteratedGradient (k - 1) (Wkp.iteratedGradient (k - 1) U x)` on `(0, 1)`.

## Main declarations

* `Papers.arxiv_2605_25637.evalIteratedGradient`: canonical linear isometry equivalence
  `TauCeti.IteratedGradient ℝ j ≃ₗᵢ[ℝ] ℝ`.
* `Papers.arxiv_2605_25637.inH1k0_of_wkp0`: extraction of a canonical `InH1k0 k u`
  representative from any `U : TauCeti.Wkp0 volume unitIntervalOpen 2 k`.

## Source correspondence

* `Final_arxiv_valid.tex` (`arXiv:2605.25637`):
  - Section 1 (line 122) and Section 2 (line 253), identifying `H^k_0(0, 1)` (`\eqref{eq:bc}`)
    with the canonical Sobolev space `TauCeti.Wkp0 volume unitIntervalOpen 2 k`.

## Formalization Notes

* Line 122 of `Final_arxiv_valid.tex` slips writing `H^k_0(-1, 1)` while defining functions on
  `(0, 1)` with boundary conditions at `0` and `1`; `(0, 1)` is used consistently here.
-/

@[expose] public section

namespace Papers.arxiv_2605_25637

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology

local instance instIsFiniteMeasureUnitIntervalOpenForward :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) := by
  change IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1))
  exact ⟨by simp⟩

private lemma zero_le_one_f : (0 : ℝ) ≤ 1 := zero_le_one

private lemma zero_mem_uIcc_f : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le zero_le_one_f]
  exact left_mem_Icc.mpr zero_le_one_f

private lemma mem_uIcc_of_Icc_f {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : x ∈ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le zero_le_one_f]
  exact hx

/-! ### Isometric identification `IteratedGradient ℝ j ≃ₗᵢ[ℝ] ℝ` -/

/-- Canonical linear isometry equivalence identifying `TauCeti.IteratedGradient ℝ j` with `ℝ`
by repeated evaluation at `1 : ℝ`. -/
noncomputable def evalIteratedGradient : (j : ℕ) → TauCeti.IteratedGradient ℝ j ≃ₗᵢ[ℝ] ℝ
  | 0 => LinearIsometryEquiv.refl ℝ ℝ
  | j + 1 =>
    { toFun := fun L => evalIteratedGradient j (L 1)
      invFun := fun r =>
        (ContinuousLinearMap.id ℝ ℝ).smulRight ((evalIteratedGradient j).symm r)
      map_add' := fun L₁ L₂ => by simp [map_add]
      map_smul' := fun c L => by simp [map_smul]
      left_inv := fun L => by
        refine ContinuousLinearMap.ext fun x => ?_
        simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
          LinearIsometryEquiv.symm_apply_apply]
        have hx : L x = x • L 1 := by
          rw [← L.map_smul]
          congr 1
          simp
        rw [hx]
      right_inv := fun r => by
        change evalIteratedGradient j
          (((ContinuousLinearMap.id ℝ ℝ).smulRight ((evalIteratedGradient j).symm r)) 1) = r
        rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
          LinearIsometryEquiv.apply_symm_apply]
      norm_map' := fun L => by
        change ‖evalIteratedGradient j (L 1)‖ = ‖L‖
        rw [(evalIteratedGradient j).norm_map]
        refine le_antisymm ?_ ?_
        · simpa using L.le_opNorm (1 : ℝ)
        · refine L.opNorm_le_bound (norm_nonneg _) fun x => ?_
          have hx : L x = x • L 1 := by
            rw [← L.map_smul]
            congr 1
            simp
          rw [hx, norm_smul, Real.norm_eq_abs, mul_comm] }

/-- At order `0`, `evalIteratedGradient 0` acts as the identity on `ℝ`. -/
theorem evalIteratedGradient_zero (x : ℝ) : evalIteratedGradient 0 x = x := rfl

/-- Evaluation of `evalIteratedGradient (j + 1)` reduces to applying `evalIteratedGradient j` to
`L 1`. -/
theorem evalIteratedGradient_succ (j : ℕ) (L : TauCeti.IteratedGradient ℝ (j + 1)) :
    evalIteratedGradient (j + 1) L = evalIteratedGradient j (L 1) := rfl

private lemma deriv_eq_gradient (f : ℝ → ℝ) (x : ℝ) : deriv f x = gradient f x := by
  have h : (InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ f x) = fderiv ℝ f x 1 := by
    refine (InnerProductSpace.toDual ℝ ℝ).injective ?_
    refine ContinuousLinearMap.ext fun y => ?_
    have hy : y = y • (1 : ℝ) := by simp
    rw [LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply,
      RCLike.inner_apply, conj_trivial]
    conv_lhs => rw [hy, ContinuousLinearMap.map_smul]
    simp [smul_eq_mul]
  rw [deriv, gradient, h]

private lemma evalIteratedGradient_chain {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : ℝ) :
    evalIteratedGradient j (TauCeti.iteratedGradientChain f j x) =
      iteratedDeriv (j + 1) f x := by
  induction j generalizing x with
  | zero =>
    rw [evalIteratedGradient_zero, TauCeti.iteratedGradientChain_zero, iteratedDeriv_one,
      deriv_eq_gradient]
  | succ j ih =>
    rw [evalIteratedGradient_succ, TauCeti.iteratedGradientChain_succ, iteratedDeriv_succ']
    have heq : (fun y => evalIteratedGradient j (TauCeti.iteratedGradientChain f j y)) =
        iteratedDeriv (j + 1) f := funext fun y => ih y
    have hdiff : DifferentiableAt ℝ (TauCeti.iteratedGradientChain f j) x :=
      (TauCeti.contDiffAt_iteratedGradientChain hf.contDiffAt j
        (m := (1 : ℕ∞ω)) (by simp)).differentiableAt one_ne_zero
    let L := (evalIteratedGradient j).toContinuousLinearEquiv.toContinuousLinearMap
    have hfd : HasFDerivAt (fun y => L (TauCeti.iteratedGradientChain f j y))
        (L.comp (fderiv ℝ (TauCeti.iteratedGradientChain f j) x)) x :=
      L.hasFDerivAt.comp x hdiff.hasFDerivAt
    have hL1 : L (fderiv ℝ (TauCeti.iteratedGradientChain f j) x 1) =
        fderiv ℝ (fun y => evalIteratedGradient j (TauCeti.iteratedGradientChain f j y)) x 1 := by
      have := congrArg (fun M : ℝ →L[ℝ] ℝ => M 1) hfd.fderiv
      exact this.symm
    change L (fderiv ℝ (TauCeti.iteratedGradientChain f j) x 1) = _
    rw [hL1, heq]
    change deriv (iteratedDeriv (j + 1) f) x = iteratedDeriv (j + 1) (deriv f) x
    rw [← iteratedDeriv_succ, iteratedDeriv_succ']

private lemma evalIteratedGradient_testFunction (φ : 𝓓(unitIntervalOpen, ℝ)) (j : ℕ) (x : ℝ) :
    evalIteratedGradient j (TauCeti.iteratedGradientTestFunction φ j x) =
      iteratedDeriv (j + 1) (φ : ℝ → ℝ) x := by
  rw [TauCeti.iteratedGradientTestFunction_def]
  exact evalIteratedGradient_chain φ.contDiff j x

/-! ### Forward direction: `TauCeti.Wkp0 → InH1k0` -/

private lemma testFunction_inH1k0 (k : ℕ) (hk : 1 ≤ k) (φ : 𝓓(unitIntervalOpen, ℝ)) :
    InH1k0 k (φ : ℝ → ℝ) := by
  refine inH1k0_of_contDiffOn hk (φ.contDiff.of_le (by simp)).contDiffOn fun j _ => ?_
  have hts : tsupport (φ : ℝ → ℝ) ⊆ Ioo (0 : ℝ) 1 := φ.tsupport_subset
  have h0_not : (0 : ℝ) ∉ tsupport (φ : ℝ → ℝ) := fun h => (hts h).1.ne rfl
  have h1_not : (1 : ℝ) ∉ tsupport (φ : ℝ → ℝ) := fun h => (hts h).2.ne rfl
  have h0_ev : (φ : ℝ → ℝ) =ᶠ[𝓝[Icc (0 : ℝ) 1] 0] 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp h0_not).filter_mono nhdsWithin_le_nhds
  have h1_ev : (φ : ℝ → ℝ) =ᶠ[𝓝[Icc (0 : ℝ) 1] 1] 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp h1_not).filter_mono nhdsWithin_le_nhds
  have h0_eq : iteratedDerivWithin j (φ : ℝ → ℝ) (Icc (0 : ℝ) 1) 0 = 0 := by
    have h_ev := h0_ev.iteratedDerivWithin j
    simpa only [iteratedDerivWithin_const_zero] using
      h_ev.eq_of_nhdsWithin (left_mem_Icc.mpr zero_le_one_f)
  have h1_eq : iteratedDerivWithin j (φ : ℝ → ℝ) (Icc (0 : ℝ) 1) 1 = 0 := by
    have h_ev := h1_ev.iteratedDerivWithin j
    simpa only [iteratedDerivWithin_const_zero] using
      h_ev.eq_of_nhdsWithin (right_mem_Icc.mpr zero_le_one_f)
  exact ⟨h0_eq, h1_eq⟩

private lemma tower_step_error {g h : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hh : IntervalIntegrable h volume 0 1) {C : ℝ}
    (hgh : ∀ x ∈ Icc (0 : ℝ) 1, |g x - h x| ≤ C) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |(∫ t in (0 : ℝ)..x, g t) - ∫ t in (0 : ℝ)..x, h t| ≤ C := by
  have hgx := hg.mono_set (uIcc_subset_uIcc zero_mem_uIcc_f (mem_uIcc_of_Icc_f hx))
  have hhx := hh.mono_set (uIcc_subset_uIcc zero_mem_uIcc_f (mem_uIcc_of_Icc_f hx))
  have hC : 0 ≤ C := (abs_nonneg _).trans (hgh 0 (left_mem_Icc.mpr zero_le_one_f))
  calc
    |(∫ t in (0 : ℝ)..x, g t) - ∫ t in (0 : ℝ)..x, h t|
      = |∫ t in (0 : ℝ)..x, (g t - h t)| := by
        rw [intervalIntegral.integral_sub hgx hhx]
    _ ≤ ∫ t in (0 : ℝ)..x, |g t - h t| := intervalIntegral.abs_integral_le_integral_abs hx.1
    _ ≤ ∫ _t in (0 : ℝ)..x, C := by
        refine intervalIntegral.integral_mono_on hx.1 (hgx.sub hhx).abs intervalIntegrable_const ?_
        intro t ht
        exact hgh t ⟨ht.1, ht.2.trans hx.2⟩
    _ = (x - 0) * C := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ 1 * C := mul_le_mul_of_nonneg_right (by linarith [hx.2]) hC
    _ = C := one_mul C

private lemma sqrt_l2_integral_bound {g : ℝ → ℝ}
    (hg_memLp : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hg_int : IntervalIntegrable g volume 0 1) {v : ℝ → ℝ} {k : ℕ} (hv : InH1k0 k v)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |(∫ t in (0 : ℝ)..x, iteratedDerivWithin k v (Icc (0 : ℝ) 1) t) -
        ∫ t in (0 : ℝ)..x, g t| ≤
      Real.sqrt (∫ t in (0 : ℝ)..1,
        (iteratedDerivWithin k v (Icc (0 : ℝ) 1) t - g t) ^ 2) := by
  have h_vx := hv.intervalIntegrable_top.mono_set
    (uIcc_subset_uIcc zero_mem_uIcc_f (mem_uIcc_of_Icc_f hx))
  have h_gx := hg_int.mono_set (uIcc_subset_uIcc zero_mem_uIcc_f (mem_uIcc_of_Icc_f hx))
  have hdiff_mem : MemLp (fun t => iteratedDerivWithin k v (Icc (0 : ℝ) 1) t - g t) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := hv.memLp_top.sub hg_memLp
  have hsq_int : IntervalIntegrable (fun t =>
      (iteratedDerivWithin k v (Icc (0 : ℝ) 1) t - g t) ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_f]
    have hi := (memLp_two_iff_integrable_sq_norm hdiff_mem.aestronglyMeasurable).mp hdiff_mem
    refine hi.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Real.norm_eq_abs, sq_abs]
  have hsq_x := hsq_int.mono_set (uIcc_subset_uIcc zero_mem_uIcc_f (mem_uIcc_of_Icc_f hx))
  have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq
    (g := fun t => |iteratedDerivWithin k v (Icc (0 : ℝ) 1) t - g t|)
    hx.1 (by simpa only [sq_abs] using hsq_x)
  have habs :
      |∫ t in (0 : ℝ)..x, (iteratedDerivWithin k v (Icc (0 : ℝ) 1) t - g t)| ≤
        ∫ t in (0 : ℝ)..x, |iteratedDerivWithin k v (Icc (0 : ℝ) 1) t - g t| :=
    intervalIntegral.abs_integral_le_integral_abs hx.1
  have h_int_mono :
      ∫ t in (0 : ℝ)..x, (iteratedDerivWithin k v (Icc (0 : ℝ) 1) t - g t) ^ 2 ≤
        ∫ t in (0 : ℝ)..1, (iteratedDerivWithin k v (Icc (0 : ℝ) 1) t - g t) ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hsq_int
  calc
    |(∫ t in (0 : ℝ)..x, iteratedDerivWithin k v (Icc (0 : ℝ) 1) t) - ∫ t in (0 : ℝ)..x, g t|
      = |∫ t in (0 : ℝ)..x, (iteratedDerivWithin k v (Icc (0 : ℝ) 1) t - g t)| := by
        rw [intervalIntegral.integral_sub h_vx h_gx]
    _ ≤ ∫ t in (0 : ℝ)..x, |iteratedDerivWithin k v (Icc (0 : ℝ) 1) t - g t| := habs
    _ ≤ Real.sqrt (x - 0) * Real.sqrt (∫ t in (0 : ℝ)..x,
          (iteratedDerivWithin k v (Icc (0 : ℝ) 1) t - g t) ^ 2) := by
        simpa only [sq_abs] using hcs
    _ ≤ 1 * Real.sqrt (∫ t in (0 : ℝ)..1,
          (iteratedDerivWithin k v (Icc (0 : ℝ) 1) t - g t) ^ 2) :=
        mul_le_mul (by rw [sub_zero]; exact Real.sqrt_le_one.mpr hx.2)
          (Real.sqrt_le_sqrt h_int_mono) (Real.sqrt_nonneg _) zero_le_one
    _ = _ := one_mul _

private noncomputable def intTower (G : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => G x
  | d + 1, x => ∫ t in (0 : ℝ)..x, intTower G d t

private lemma inH1k0_of_wkp0_succ {m : ℕ}
    (U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)) :
    ∃ u : ℝ → ℝ, InH1k0 (m + 1) u ∧
      (TauCeti.Wkp.value (m + 1) (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) : ℝ → ℝ)
          =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u ∧
      iteratedDerivWithin (m + 1) u (Icc (0 : ℝ) 1)
          =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x => evalIteratedGradient m
          (TauCeti.Wkp.iteratedGradient m
            (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) x) := by
  have hdense := TauCeti.Wkp0.denseRange_ofTestFunctionₗ
    (mu := volume) (Omega := unitIntervalOpen) (p := 2) (m + 1)
  obtain ⟨ψ, hψ_mem, hψ_lim⟩ := mem_closure_iff_seq_limit.mp (hdense U)
  choose φ hφ using fun n => hψ_mem n
  have h_lim_W :
      Tendsto (fun n => (TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := unitIntervalOpen)
        (p := 2) (m + 1) (φ n) : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)))
        atTop (𝓝 (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1))) := by
    have h1 := (continuous_subtype_val.tendsto U).comp hψ_lim
    exact h1.congr fun n => by simp only [Function.comp_apply, hφ n]
  let L := (evalIteratedGradient m).toContinuousLinearEquiv.toContinuousLinearMap
  let G : ℝ → ℝ := fun x =>
    evalIteratedGradient m
      (TauCeti.Wkp.iteratedGradient m (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) x)
  have hG_memLp : MemLp G 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    change MemLp (fun x => L (TauCeti.Wkp.iteratedGradient m
      (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) x)) 2 (volume.restrict (Ioo (0 : ℝ) 1))
    exact L.comp_memLp' (Lp.memLp (TauCeti.Wkp.iteratedGradient m
      (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1))))
  have hG_int : IntervalIntegrable G volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_f]
    exact memLp_one_iff_integrable.mp (hG_memLp.mono_exponent one_le_two)
  have htower_cont : ∀ d, 1 ≤ d → d ≤ m + 1 → ContinuousOn (intTower G d) (Icc (0 : ℝ) 1) := by
    intro d hd1 hd
    induction d with
    | zero => omega
    | succ d ih =>
      have h_prev_int : IntervalIntegrable (intTower G d) volume 0 1 := by
        cases d with
        | zero => exact hG_int
        | succ r =>
          exact (ih (Nat.succ_pos _) (Nat.le_of_succ_le hd)).intervalIntegrable_of_Icc
            zero_le_one_f
      have hc := intervalIntegral.continuousOn_primitive_interval' h_prev_int zero_mem_uIcc_f
      rwa [uIcc_of_le zero_le_one_f] at hc
  have htower_int : ∀ d ≤ m + 1, IntervalIntegrable (intTower G d) volume 0 1 := by
    intro d hd
    cases d with
    | zero => exact hG_int
    | succ r =>
      exact (htower_cont (r + 1) (Nat.succ_pos _) hd).intervalIntegrable_of_Icc zero_le_one_f
  let u : ℝ → ℝ := intTower G (m + 1)
  have hgrad_U :
      Tendsto (fun n => TauCeti.Wkp.iteratedGradient m
        (TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := unitIntervalOpen) (p := 2) (m + 1)
          (φ n) : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)))
        atTop (𝓝 (TauCeti.Wkp.iteratedGradient m
          (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)))) :=
    ((TauCeti.Wkp.tendsto_iff_lowerOrder_iteratedGradient m).mp h_lim_W).2
  let GLp : Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ)) :=
    L.compLp (TauCeti.Wkp.iteratedGradient m (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)))
  have hGLp_ae : (GLp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] G :=
    L.coeFn_compLp _
  let φLp : ℕ → Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ)) := fun n =>
    L.compLp (TauCeti.Wkp.iteratedGradient m
      (TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := unitIntervalOpen) (p := 2) (m + 1)
        (φ n) : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)))
  have hφLp_ae : ∀ n, (φLp n : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      iteratedDerivWithin (m + 1) (φ n : ℝ → ℝ) (Icc (0 : ℝ) 1) := fun n => by
    have hcoe := L.coeFn_compLp (TauCeti.Wkp.iteratedGradient m
      (TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := unitIntervalOpen) (p := 2) (m + 1)
        (φ n) : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)))
    have hgrad_tf : TauCeti.Wkp.iteratedGradient m
        (TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := unitIntervalOpen) (p := 2) (m + 1)
          (φ n) : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) =
        TauCeti.iteratedGradientTestFunctionLp (mu := volume) 2 m (φ n) := by
      rw [TauCeti.Wkp0.coe_ofTestFunctionₗ, TauCeti.Wkp.iteratedGradient_ofTestFunctionₗ]
    have htf := TauCeti.iteratedGradientTestFunctionLp_apply_ae
      (mu := volume) (Omega := unitIntervalOpen) 2 m (φ n)
    have htf' : (TauCeti.iteratedGradientTestFunctionLp (mu := volume) 2 m (φ n) :
          ℝ → TauCeti.IteratedGradient ℝ m)
        =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)]
        TauCeti.iteratedGradientTestFunction (φ n) m := htf
    have hmem_oo : ∀ᵐ x ∂(volume.restrict (unitIntervalOpen : Set ℝ)), x ∈ Ioo (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioo
    filter_upwards [hcoe, htf', hmem_oo] with x hx1 hx2 hxoo
    change (L.compLp (TauCeti.Wkp.iteratedGradient m
      (TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := unitIntervalOpen) (p := 2) (m + 1)
        (φ n) : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)))) x = _
    rw [hx1, hgrad_tf, hx2]
    change evalIteratedGradient m (TauCeti.iteratedGradientTestFunction (φ n) m x) = _
    rw [evalIteratedGradient_testFunction, iteratedDerivWithin_Icc_eq_iteratedDeriv hxoo]
  have hgrad_Lp_lim : Tendsto φLp atTop (𝓝 GLp) :=
    ((L.compLpL 2 (volume.restrict (unitIntervalOpen : Set ℝ))).continuous.tendsto _).comp hgrad_U
  let err : ℕ → ℝ := fun n =>
    Real.sqrt (∫ t in (0 : ℝ)..1,
      (iteratedDerivWithin (m + 1) (φ n : ℝ → ℝ) (Icc (0 : ℝ) 1) t - G t) ^ 2)
  have herr_eq : ∀ n, err n = ‖φLp n - GLp‖ := fun n => by
    have hsub_ae : ((φLp n - GLp : Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ))) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun t => iteratedDerivWithin (m + 1) (φ n : ℝ → ℝ) (Icc (0 : ℝ) 1) t - G t := by
      filter_upwards [Lp.coeFn_sub (φLp n) GLp, hφLp_ae n, hGLp_ae] with t ht h1 h2
      rw [ht, Pi.sub_apply, h1, h2]
    have hsq : ‖φLp n - GLp‖ ^ 2 = ∫ t in (0 : ℝ)..1,
        (iteratedDerivWithin (m + 1) (φ n : ℝ → ℝ) (Icc (0 : ℝ) 1) t - G t) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, intervalIntegral.integral_of_le zero_le_one_f,
        integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hsub_ae] with t ht
      rw [ht, Real.norm_eq_abs, sq_abs]
    rw [show err n = Real.sqrt (∫ t in (0 : ℝ)..1,
      (iteratedDerivWithin (m + 1) (φ n : ℝ → ℝ) (Icc (0 : ℝ) 1) t - G t) ^ 2) from rfl,
      ← hsq, Real.sqrt_sq (norm_nonneg _)]
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    refine (tendsto_iff_norm_sub_tendsto_zero.mp hgrad_Lp_lim).congr fun n => ?_
    exact (herr_eq n).symm
  have hφ_inH1 : ∀ n, InH1k0 (m + 1) (φ n : ℝ → ℝ) :=
    fun n => testFunction_inH1k0 (m + 1) (Nat.succ_pos m) (φ n)
  have h_unif : ∀ d, 1 ≤ d → d ≤ m + 1 → ∀ n, ∀ x ∈ Icc (0 : ℝ) 1,
      |iteratedDerivWithin (m + 1 - d) (φ n : ℝ → ℝ) (Icc (0 : ℝ) 1) x - intTower G d x| ≤
        err n := by
    intro d hd1 hd
    induction d with
    | zero => omega
    | succ r ih =>
      intro n x hx
      have h_id_r :
          iteratedDerivWithin (m + 1 - (r + 1)) (φ n : ℝ → ℝ) (Icc (0 : ℝ) 1) x =
            ∫ t in (0 : ℝ)..x,
              iteratedDerivWithin (m + 1 - (r + 1) + 1) (φ n : ℝ → ℝ) (Icc (0 : ℝ) 1) t :=
        (hφ_inH1 n).integral_iteratedDeriv (m + 1 - (r + 1)) (by omega) x hx
      have h_succ_idx : m + 1 - (r + 1) + 1 = m + 1 - r := by omega
      have h_tw_succ : intTower G (r + 1) x = ∫ t in (0 : ℝ)..x, intTower G r t := rfl
      rw [h_id_r, h_succ_idx, h_tw_succ]
      cases r with
      | zero =>
        rw [Nat.sub_zero]
        exact sqrt_l2_integral_bound hG_memLp hG_int (hφ_inH1 n) hx
      | succ q =>
        have h_int_φ :=
          (hφ_inH1 n).intervalIntegrable_iteratedDeriv (by omega : m + 1 - (q + 1) ≤ m + 1)
        have h_int_tw := htower_int (q + 1) (Nat.le_of_succ_le hd)
        exact tower_step_error h_int_φ h_int_tw
          (ih (Nat.succ_pos q) (Nat.le_of_succ_le hd) n) hx
  have htower_one : ∀ d, 1 ≤ d → d ≤ m + 1 → intTower G d 1 = 0 := by
    intro d hd1 hd
    have h0_seq : ∀ n,
        iteratedDerivWithin (m + 1 - d) (φ n : ℝ → ℝ) (Icc (0 : ℝ) 1) 1 = 0 := fun n =>
      (hφ_inH1 n).right_zero (m + 1 - d) (by omega)
    have h_bd : ∀ n, |intTower G d 1| ≤ err n := fun n => by
      have h := h_unif d hd1 hd n 1 (right_mem_Icc.mpr zero_le_one_f)
      simpa [h0_seq n, zero_sub, abs_neg] using h
    have hle0 : |intTower G d 1| ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds herr_lim (Filter.Eventually.of_forall h_bd)
    exact abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))
  have hu_deriv : ∀ j ≤ m, ∀ x ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin j u (Icc (0 : ℝ) 1) x = intTower G (m + 1 - j) x := by
    intro j hj
    induction j with
    | zero =>
      intro x _
      rw [iteratedDerivWithin_zero, Nat.sub_zero]
    | succ r ih =>
      intro x hx
      have hr : r ≤ m := Nat.le_of_succ_le hj
      have h_eqOn : EqOn (iteratedDerivWithin r u (Icc (0 : ℝ) 1))
          (intTower G (m + 1 - r)) (Icc (0 : ℝ) 1) := fun y hy => ih hr y hy
      have h_next_cont : ContinuousOn (intTower G (m + 1 - (r + 1))) (Icc (0 : ℝ) 1) := by
        cases hrem : m + 1 - (r + 1) with
        | zero => omega
        | succ q => exact htower_cont (q + 1) (Nat.succ_pos q) (by omega)
      have h_next_int : IntervalIntegrable (intTower G (m + 1 - (r + 1))) volume 0 1 :=
        htower_int (m + 1 - (r + 1)) (by omega)
      have hmeas : StronglyMeasurableAtFilter (intTower G (m + 1 - (r + 1)))
          (𝓝[Icc (0 : ℝ) 1] x) volume :=
        ⟨Icc (0 : ℝ) 1, self_mem_nhdsWithin, h_next_cont.aestronglyMeasurable measurableSet_Icc⟩
      have hd_prim : HasDerivWithinAt
          (fun y => ∫ t in (0 : ℝ)..y, intTower G (m + 1 - (r + 1)) t)
          (intTower G (m + 1 - (r + 1)) x) (Icc (0 : ℝ) 1) x := by
        have : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
        exact intervalIntegral.integral_hasDerivWithinAt_right
          (h_next_int.mono_set (uIcc_subset_uIcc zero_mem_uIcc_f (mem_uIcc_of_Icc_f hx)))
          hmeas (h_next_cont x hx)
      have h_tw_eq : (fun y => ∫ t in (0 : ℝ)..y, intTower G (m + 1 - (r + 1)) t) =
          intTower G (m + 1 - r) := by
        ext y
        rw [show m + 1 - r = (m + 1 - (r + 1)) + 1 by omega]
        rfl
      rw [h_tw_eq] at hd_prim
      have hd_u := hd_prim.congr (fun y hy => h_eqOn hy) (h_eqOn hx)
      rw [iteratedDerivWithin_succ]
      exact hd_u.derivWithin (uniqueDiffOn_Icc_zero_one x hx)
  have hu_top_ae : iteratedDerivWithin (m + 1) u (Icc (0 : ℝ) 1)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] G := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hG_int] with x hx_deriv hxoo
    have hmem_uIcc : x ∈ uIcc (0 : ℝ) 1 := mem_uIcc_of_Icc_f (Ioo_subset_Icc_self hxoo)
    have hd_G := hx_deriv hmem_uIcc 0 zero_mem_uIcc_f
    have h_tw_one : (fun y => ∫ t in (0 : ℝ)..y, G t) = intTower G 1 := rfl
    rw [h_tw_one] at hd_G
    have h_eqOn_m : EqOn (iteratedDerivWithin m u (Icc (0 : ℝ) 1))
        (intTower G 1) (Icc (0 : ℝ) 1) :=
      fun y hy => by simpa [show m + 1 - m = 1 by omega] using hu_deriv m le_rfl y hy
    have h_nhds : iteratedDerivWithin m u (Icc (0 : ℝ) 1) =ᶠ[𝓝 x] intTower G 1 :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhds hxoo.1 hxoo.2) h_eqOn_m
    have hd_m : HasDerivWithinAt (iteratedDerivWithin m u (Icc (0 : ℝ) 1)) (G x)
        (Icc (0 : ℝ) 1) x := (hd_G.congr_of_eventuallyEq h_nhds).hasDerivWithinAt
    rw [show m + 1 = m.succ from rfl, iteratedDerivWithin_succ]
    exact hd_m.derivWithin (uniqueDiffOn_Icc_zero_one x (Ioo_subset_Icc_self hxoo))
  have hu_inH1 : InH1k0 (m + 1) u :=
    { hk := Nat.succ_pos m
      memLp_top := hG_memLp.ae_eq hu_top_ae.symm
      integral_iteratedDeriv := fun j hj x hx => by
        rw [hu_deriv j (Nat.lt_succ_iff.mp hj) x hx]
        have h_tw_step :
            intTower G (m + 1 - j) x = ∫ t in (0 : ℝ)..x, intTower G (m + 1 - (j + 1)) t := by
          rw [show m + 1 - j = (m + 1 - (j + 1)) + 1 by omega]
          rfl
        rw [h_tw_step]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with hjk | hjk
        · have hjm : j = m := by omega
          subst hjm
          rw [Nat.sub_self]
          refine intervalIntegral.integral_congr_ae ?_
          have htop := (ae_restrict_iff' measurableSet_Ioo).mp hu_top_ae
          filter_upwards [htop, volume.ae_ne 0, volume.ae_ne 1] with t ht ht0 ht1 hmem
          rw [uIoc_of_le hx.1] at hmem
          have ht_oo : t ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne (le_of_lt hmem.1) ht0.symm, lt_of_le_of_ne (hmem.2.trans hx.2) ht1⟩
          exact (ht ht_oo).symm
        · refine intervalIntegral.integral_congr fun t ht => ?_
          rw [uIcc_of_le hx.1] at ht
          exact (hu_deriv (j + 1) (Nat.lt_succ_iff.mp hjk) t ⟨ht.1, ht.2.trans hx.2⟩).symm
      right_zero := fun j hj => by
        rw [hu_deriv j (Nat.lt_succ_iff.mp hj) 1 (right_mem_Icc.mpr zero_le_one_f)]
        exact htower_one (m + 1 - j) (by omega) (by omega) }
  have hu_val_ae :
      (TauCeti.Wkp.value (m + 1) (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u := by
    have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) :=
      htower_cont (m + 1) (Nat.succ_pos m) le_rfl
    have hu_memLp : MemLp u 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (memLp_two_iff_integrable_sq
        ((hu_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).2
        ((hu_cont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    have hval_lim : Tendsto (fun n => TauCeti.Wkp.value (m + 1)
        (TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := unitIntervalOpen) (p := 2) (m + 1)
          (φ n) : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)))
        atTop (𝓝 (TauCeti.Wkp.value (m + 1)
          (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)))) := by
      simp_rw [← TauCeti.Wkp.valueL_apply]
      exact ((TauCeti.Wkp.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2)
        (m + 1)).continuous.tendsto _).comp h_lim_W
    let uLp : Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ)) := hu_memLp.toLp u
    have hφ_to_u : Tendsto (fun n => TauCeti.Wkp.value (m + 1)
        (TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := unitIntervalOpen) (p := 2) (m + 1)
          (φ n) : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)))
        atTop (𝓝 uLp) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) herr_lim
      have h_sub_ae : ((TauCeti.Wkp.value (m + 1)
            (TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := unitIntervalOpen) (p := 2)
              (m + 1) (φ n) : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) -
            uLp : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) : ℝ → ℝ)
          =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x => (φ n : ℝ → ℝ) x - u x := by
        rw [TauCeti.Wkp0.coe_ofTestFunctionₗ, TauCeti.Wkp.value_ofTestFunctionₗ]
        have h2' : (uLp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u := hu_memLp.coeFn_toLp
        filter_upwards [Lp.coeFn_sub (TauCeti.testFunctionLp 2 (φ n)) uLp,
          TauCeti.testFunctionLp_apply_ae (mu := volume) 2 (φ n), h2'] with x hx h1 h2
        rw [hx, Pi.sub_apply, h1, h2]
      have h_pt : ∀ x ∈ Ioo (0 : ℝ) 1, |(φ n : ℝ → ℝ) x - u x| ≤ err n := fun x hx => by
        simpa only [Nat.sub_self, iteratedDerivWithin_zero] using
          h_unif (m + 1) (Nat.succ_pos m) le_rfl n x (Ioo_subset_Icc_self hx)
      have herr_nonneg : 0 ≤ err n := Real.sqrt_nonneg _
      have h_bound := Lp.norm_le_of_ae_bound herr_nonneg (f :=
        TauCeti.Wkp.value (m + 1)
          (TauCeti.Wkp0.ofTestFunctionₗ (mu := volume) (Omega := unitIntervalOpen) (p := 2)
            (m + 1) (φ n) : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) - uLp) ?_
      · have hmeas_one :
            (measureUnivNNReal (volume.restrict (unitIntervalOpen : Set ℝ)) : ℝ) = 1 := by
          change ((volume.restrict (Ioo (0 : ℝ) 1)) univ).toReal = 1
          simp
        simpa only [hmeas_one, Real.one_rpow, one_mul] using h_bound
      · have hmem_oo : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), x ∈ Ioo (0 : ℝ) 1 :=
          ae_restrict_mem measurableSet_Ioo
        filter_upwards [h_sub_ae, hmem_oo] with x hx hxoo
        rw [hx, Real.norm_eq_abs]
        exact h_pt x hxoo
    have hEqLp : TauCeti.Wkp.value (m + 1)
        (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) = uLp :=
      tendsto_nhds_unique hval_lim hφ_to_u
    rw [hEqLp]
    exact hu_memLp.coeFn_toLp
  exact ⟨u, hu_inH1, hu_val_ae, hu_top_ae⟩

/-- Every `U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)` has a canonical representative `u`
satisfying `InH1k0 (m + 1) u`, `Wkp.value (m + 1) U =ᵐ[volume.restrict (Ioo 0 1)] u`, and
`iteratedDerivWithin (m + 1) u (Icc 0 1) =ᵐ[volume.restrict (Ioo 0 1)]
  fun x => evalIteratedGradient m (Wkp.iteratedGradient m U x)`. -/
theorem inH1k0_of_wkp0 {m : ℕ}
    (U : TauCeti.Wkp0 volume unitIntervalOpen 2 (m + 1)) :
    ∃ u : ℝ → ℝ, InH1k0 (m + 1) u ∧
      (TauCeti.Wkp.value (m + 1) (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) : ℝ → ℝ)
          =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u ∧
      iteratedDerivWithin (m + 1) u (Icc (0 : ℝ) 1)
          =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x => evalIteratedGradient m
          (TauCeti.Wkp.iteratedGradient m
            (U : TauCeti.Wkp volume unitIntervalOpen 2 (m + 1)) x) :=
  inH1k0_of_wkp0_succ U

end Papers.arxiv_2605_25637
