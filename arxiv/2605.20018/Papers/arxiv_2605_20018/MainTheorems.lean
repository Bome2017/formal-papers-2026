module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José G. Llorente, Artur Nicolau, "The Law
   of the iterated logaritm for smooth functions", arXiv:2605.20018,
   https://arxiv.org/abs/2605.20018. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20018.DyadicMartingale
public import Papers.arxiv_2605_20018.Threshold

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main LIL Theorems in $\mathcal{B}_{\psi, \varepsilon}$ and Bloch Spaces

This module proves the core full-space Law of the Iterated Logarithm results of Llorente and
Nicolau (*The Law of the Iterated Logarithm for smooth functions*, `arXiv:2605.20018`, Sections 1
and 4.2, `main.tex`, lines 191–282 and 653–694) under standard Lean axioms:

* Translation invariance (`laplacianHalfSpace_translate`, `inBClass_translate`,
  `inBEClass_translate`, `inKClass_translate`) and full-space almost-everywhere lifting from
  `unitCubeRd d` to `EuclideanSpace ℝ (Fin d)` via integer translates
  (`ae_of_ae_unitCubeRd_translate`).
* Shared `EReal` limsup and iterated-logarithm asymptotic helpers
  (`eventually_lt_of_ereal_limsup_le`, `ereal_limsup_le_of_eventually_lt`,
  `ereal_limsup_mul_tendsto`, `tendsto_log_one_div_atTop`,
  `tendsto_sqrt_squareFunctionPsi_log_log_atTop`).
* **Theorem 1.1** (`theorem_main_lil`, `\label{maintheorem}`, `\label{mainlil}`): full-space LIL
  for `u ∈ B_{ψ, ε}` with constant independent of `u`.
* **Corollary 1.1** (`corollary_lil_of_eps_integral`, `\label{corlil1}`, `\label{epsilon1}`):
  absorption of the Laplacian integral term when `∫_y^1 ε(t)/t dt` is controlled by
  `√(Ψ(y) log log Ψ(y))`.
* **Corollary 1.2** (`corollary_lil_bloch`, `\label{corlil2}`, `\label{epsilon2}`): LIL for
  smooth Bloch functions `u ∈ B_{B, ε}` under the pointwise growth condition on `ε`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_20018

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped InnerProductSpace Laplacian Interval

/-! ### 1. Translation Invariance and Full-Space Lifting -/

private lemma halfSpaceEquiv_symm_add_shift {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin (d + 1))) :
    (halfSpaceEquiv d).symm (w + halfSpaceEquiv d (a, 0)) =
      (((halfSpaceEquiv d).symm w).1 + a, ((halfSpaceEquiv d).symm w).2) := by
  rw [map_add, ContinuousLinearEquiv.symm_apply_apply]
  ext <;> simp

private lemma liftHalfSpace_translate {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    liftHalfSpace (fun p ↦ u (p.1 + a, p.2)) =
      fun w ↦ liftHalfSpace u (w + halfSpaceEquiv d (a, 0)) := by
  funext w
  rw [liftHalfSpace_apply, liftHalfSpace_apply, halfSpaceEquiv_symm_add_shift]

private lemma gradNormHalfSpace_translate {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    gradNormHalfSpace (fun p ↦ u (p.1 + a, p.2)) x y = gradNormHalfSpace u (x + a) y := by
  rw [gradNormHalfSpace_def, gradNormHalfSpace_def, liftHalfSpace_translate,
    fderiv_comp_add_right, ← map_add]
  simp

/-- Horizontal translation invariance of `laplacianHalfSpace`. -/
theorem laplacianHalfSpace_translate {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    laplacianHalfSpace (fun p ↦ u (p.1 + a, p.2)) x y = laplacianHalfSpace u (x + a) y := by
  rw [laplacianHalfSpace_def, laplacianHalfSpace_def, liftHalfSpace_translate,
    TauCeti.laplacian_comp_add_right]
  dsimp only
  rw [← map_add]
  simp

private lemma gradLaplacianNormHalfSpace_translate {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    gradLaplacianNormHalfSpace (fun p ↦ u (p.1 + a, p.2)) x y =
      gradLaplacianNormHalfSpace u (x + a) y := by
  rw [gradLaplacianNormHalfSpace_def, gradLaplacianNormHalfSpace_def, liftHalfSpace_translate,
    TauCeti.laplacian_comp_add_right, fderiv_comp_add_right, ← map_add]
  simp

private lemma contDiffOn_translate_upperHalfSpace {d : ℕ} {n : WithTop ℕ∞}
    (a : EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : ContDiffOn ℝ n u (UpperHalfSpaceRd d)) :
    ContDiffOn ℝ n (fun p ↦ u (p.1 + a, p.2)) (UpperHalfSpaceRd d) := by
  have hshift : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1 + a, p.2)) :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  exact hu.comp hshift.contDiffOn fun p hp ↦ by simpa [mem_upperHalfSpaceRd] using hp

/-- Horizontal translation invariance of `InBClass`. -/
theorem inBClass_translate {d : ℕ} {ψ : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : InBClass ψ u) (a : EuclideanSpace ℝ (Fin d)) :
    InBClass ψ (fun p ↦ u (p.1 + a, p.2)) := by
  obtain ⟨h1, hB⟩ := (inBClass_iff ψ u).mp hu
  refine (inBClass_iff ψ _).mpr ⟨contDiffOn_translate_upperHalfSpace a h1, fun x y hy ↦ ?_⟩
  rw [gradNormHalfSpace_translate]
  exact hB (x + a) hy

/-- Horizontal translation invariance of `InBEClass`. -/
theorem inBEClass_translate {d : ℕ} {ψ ε : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : InBEClass ψ ε u) (a : EuclideanSpace ℝ (Fin d)) :
    InBEClass ψ ε (fun p ↦ u (p.1 + a, p.2)) := by
  obtain ⟨h3, huB, hE⟩ := (inBEClass_iff ψ ε u).mp hu
  refine (inBEClass_iff ψ ε _).mpr
    ⟨contDiffOn_translate_upperHalfSpace a h3, inBClass_translate huB a, fun x y hy ↦ ?_⟩
  rw [gradLaplacianNormHalfSpace_translate]
  exact hE (x + a) hy

/-- Horizontal translation invariance of `InKClass`. -/
theorem inKClass_translate {d : ℕ} {ψ η : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : InKClass ψ η u) (a : EuclideanSpace ℝ (Fin d)) :
    InKClass ψ η (fun p ↦ u (p.1 + a, p.2)) := by
  obtain ⟨h2, huB, hK⟩ := (inKClass_iff ψ η u).mp hu
  refine (inKClass_iff ψ η _).mpr
    ⟨contDiffOn_translate_upperHalfSpace a h2, inBClass_translate huB a, fun x y hy ↦ ?_⟩
  rw [laplacianHalfSpace_translate]
  exact hK (x + a) hy

private def intVec {d : ℕ} (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ (k j : ℝ))

/-- Lifting an almost-everywhere predicate from the unit cube `unitCubeRd d` to all of
`EuclideanSpace ℝ (Fin d)` via countable integer translates. -/
theorem ae_of_ae_unitCubeRd_translate {d : ℕ} {P : EuclideanSpace ℝ (Fin d) → Prop}
    (h : ∀ a : EuclideanSpace ℝ (Fin d), ∀ᵐ x ∂volume, x ∈ unitCubeRd d → P (x + a)) :
    ∀ᵐ x ∂volume, P x := by
  have hall : ∀ k : Fin d → ℤ,
      ∀ᵐ x ∂volume, x - intVec k ∈ unitCubeRd d → P x := by
    intro k
    have hshift : ∀ᵐ x ∂volume, x + (-intVec k) ∈ unitCubeRd d → P ((x + (-intVec k)) + intVec k) :=
      (MeasureTheory.measurePreserving_add_right volume (-intVec k)).quasiMeasurePreserving.ae
        (h (intVec k))
    filter_upwards [hshift] with x hx hmem
    rw [sub_eq_add_neg] at hmem
    simpa [add_assoc] using hx hmem
  filter_upwards [ae_all_iff.mpr hall] with x hx
  let k : Fin d → ℤ := fun j ↦ ⌊x j⌋
  refine hx k ?_
  rw [unitCubeRd_def, dyadicCubeRd_def, mem_halfOpenCubeRd]
  intro j
  simp only [intVec, PiLp.sub_apply, pow_zero, mul_one, Pi.zero_apply, Int.cast_zero, zero_add,
    mem_Ico, k]
  exact ⟨sub_nonneg.mpr (Int.floor_le (x j)), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x j))⟩

/-! ### 2. Shared `EReal` Limsup and Iterated-Logarithm Helpers -/

/-- If the `EReal` limsup of a real-valued function `f` is at most `a`, then `f` is eventually
strictly less than any `b > a`. -/
theorem eventually_lt_of_ereal_limsup_le {α : Type*} {l : Filter α} {f : α → ℝ} {a b : ℝ}
    (h : Filter.limsup (fun x ↦ ((f x : ℝ) : EReal)) l ≤ (a : EReal)) (hab : a < b) :
    ∀ᶠ x in l, f x < b := by
  have hlt : Filter.limsup (fun x ↦ ((f x : ℝ) : EReal)) l < (b : EReal) :=
    lt_of_le_of_lt h (EReal.coe_lt_coe_iff.mpr hab)
  filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with x hx
  exact EReal.coe_lt_coe_iff.mp hx

/-- To bound the `EReal` limsup of a real-valued function `f` by `c`, it suffices to show `f < r`
eventually for every real `r > c`. -/
theorem ereal_limsup_le_of_eventually_lt {α : Type*} {l : Filter α} {f : α → ℝ} {c : ℝ}
    (h : ∀ r : ℝ, c < r → ∀ᶠ x in l, f x < r) :
    Filter.limsup (fun x ↦ ((f x : ℝ) : EReal)) l ≤ (c : EReal) := by
  rw [Filter.limsup_le_iff (by isBoundedDefault) (by isBoundedDefault)]
  intro z hz
  obtain ⟨r, hcr, hrz⟩ := EReal.exists_between_coe_real hz
  filter_upwards [h r (EReal.coe_lt_coe_iff.mp hcr)] with x hx
  exact (EReal.coe_lt_coe_iff.mpr hx).trans hrz

/-- Submultiplicativity of the `EReal` limsup when multiplying an eventually nonnegative function
by an eventually positive function tending to a positive limit `b`. -/
theorem ereal_limsup_mul_tendsto {α : Type*} {l : Filter α} {f g : α → ℝ} {a b : ℝ}
    (hf_nn : ∀ᶠ x in l, 0 ≤ f x) (hg_pos : ∀ᶠ x in l, 0 < g x)
    (ha : 0 ≤ a) (hb : 0 < b)
    (hlim : Filter.limsup (fun x ↦ ((f x : ℝ) : EReal)) l ≤ (a : EReal))
    (hg : Tendsto g l (𝓝 b)) :
    Filter.limsup (fun x ↦ ((f x * g x : ℝ) : EReal)) l ≤ ((a * b : ℝ) : EReal) := by
  refine ereal_limsup_le_of_eventually_lt fun r hr ↦ ?_
  let ε : ℝ := min 1 ((r - a * b) / (2 * (a + b + 1)))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos (sub_pos.mpr hr) (by positivity))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le2 : ε ≤ (r - a * b) / (2 * (a + b + 1)) := min_le_right _ _
  have hε_lt : (a + ε) * (b + ε) < r := by
    have h1 : (a + b + ε) * ε ≤ (a + b + 1) * ((r - a * b) / (2 * (a + b + 1))) :=
      mul_le_mul (by linarith) hε_le2 hε.le (by positivity)
    have h2 : (a + b + 1) * ((r - a * b) / (2 * (a + b + 1))) = (r - a * b) / 2 := by
      have hpos : a + b + 1 ≠ 0 := by positivity
      field_simp [hpos]
    nlinarith
  filter_upwards [hf_nn, hg_pos, eventually_lt_of_ereal_limsup_le hlim (by linarith : a < a + ε),
    hg.eventually (gt_mem_nhds (by linarith : b < b + ε))] with x hfx _ hfx_lt hgx_lt
  exact (mul_lt_mul'' hfx_lt hgx_lt hfx (by linarith)).trans hε_lt

/-- Divergence of `log (1 / y)` to `+∞` as `y → 0⁺`. -/
theorem tendsto_log_one_div_atTop :
    Tendsto (fun y : ℝ ↦ Real.log (1 / y)) (𝓝[>] (0 : ℝ)) atTop := by
  simpa only [Function.comp_def, one_div] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

/-- Divergence of `√(Ψ(y) log log Ψ(y))` to `+∞` as `y → 0⁺` for any nonincreasing gauge `ψ`. -/
theorem tendsto_sqrt_squareFunctionPsi_log_log_atTop {ψ : ℝ → ℝ}
    (hψ : IsNonincreasingGauge ψ) :
    Tendsto (fun y ↦ Real.sqrt (squareFunctionPsi ψ y *
      Real.log (Real.log (squareFunctionPsi ψ y)))) (𝓝[>] (0 : ℝ)) atTop := by
  have hPsi := tendsto_squareFunctionPsi_atTop hψ
  have hll : Tendsto (fun y ↦ Real.log (Real.log (squareFunctionPsi ψ y))) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hPsi)
  exact Real.tendsto_sqrt_atTop.comp (hPsi.atTop_mul_atTop₀ hll)

/-- Every constant gauge satisfies `HasIntegralAverageBound` with constant `1`. -/
theorem hasIntegralAverageBound_const (B : ℝ) :
    HasIntegralAverageBound (fun _ : ℝ ↦ B) 1 := by
  refine (hasIntegralAverageBound_iff _ _).mpr ⟨zero_lt_one, fun y hy ↦ ⟨intervalIntegrable_const,
    ?_⟩⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_div,
    inv_mul_cancel_left₀ hy.1.ne',
    one_mul]

/-- Every positive constant function is a nonincreasing gauge. -/
theorem isNonincreasingGauge_const {B : ℝ} (hB : 0 < B) :
    IsNonincreasingGauge (fun _ : ℝ ↦ B) :=
  (isNonincreasingGauge_iff _).mpr ⟨fun _ _ ↦ hB, fun _ _ _ _ _ ↦ le_rfl⟩

/-! ### 3. Theorem 1.1: Main LIL in $\mathcal{B}_{\psi, \varepsilon}$ -/

/-- **Theorem 1.1 (`maintheorem`, `(1.7)`)**: if `ψ, ε` satisfy `(1.2)`–`(1.4)`, then there exists
`C > 0` depending only on `d` and `A` (independent of `u`) such that for every
`u ∈ B_{ψ, ε}` and almost every `x ∈ ℝ^d`,
`limsup_{y → 0⁺} |u(x, y) - ∫_y^1 t Δ u(x, t) dt| / √(Ψ(y) log log Ψ(y)) ≤ C` in `EReal`. -/
theorem theorem_main_lil {d : ℕ} {ψ ε : ℝ → ℝ} {A : ℝ}
    (hψ : IsNonincreasingGauge ψ) (hε : IsGaugeDominated ε ψ)
    (hA : HasIntegralAverageBound ψ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ, InBEClass ψ ε u →
      ∀ᵐ x ∂volume,
        Filter.limsup (fun y ↦
          ((|u (x, y) - ∫ t in y..1, t * laplacianHalfSpace u x t| /
            Real.sqrt (squareFunctionPsi ψ y *
              Real.log (Real.log (squareFunctionPsi ψ y))) : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
          (C : EReal) := by
  obtain ⟨C, hC, hcube⟩ := ae_limsup_main_on_unitCubeRd (d := d) hψ hε hA
  refine ⟨C, hC, fun u hu ↦ ae_of_ae_unitCubeRd_translate fun a ↦ ?_⟩
  filter_upwards [hcube (fun p ↦ u (p.1 + a, p.2)) (inBEClass_translate hu a)] with x hx hxQ
  have hlap : ∀ t : ℝ, laplacianHalfSpace (fun p ↦ u (p.1 + a, p.2)) x t =
      laplacianHalfSpace u (x + a) t :=
    fun t ↦ laplacianHalfSpace_translate a u x t
  simpa only [hlap] using hx hxQ

/-! ### 4. Corollary 1.1: Integral Condition on $\varepsilon$ -/

private lemma abs_integral_mul_laplacian_le_of_inBEClass {d : ℕ} {ψ ε : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : InBEClass ψ ε u)
    (hε_int : ∀ y ∈ Ioc (0 : ℝ) 1, IntervalIntegrable (fun t ↦ ε t / t) volume y 1)
    (x : EuclideanSpace ℝ (Fin d)) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    |∫ h in y..1, h * laplacianHalfSpace u x h| ≤
      (1 / 2) * (∫ t in y..1, ε t / t) + (1 / 2) * |laplacianHalfSpace u x 1| := by
  obtain ⟨h3, _, hE_all⟩ := (inBEClass_iff ψ ε u).mp hu
  have hy0 : 0 < y := hy.1
  have hy1 : y ≤ 1 := hy.2
  let e := halfSpaceEquiv d
  have hopen : IsOpen (UpperHalfSpaceRd d) := isOpen_upperHalfSpaceRd d
  have he_open : IsOpen (e '' UpperHalfSpaceRd d) := e.toHomeomorph.isOpenMap _ hopen
  have hlift3 : ContDiffOn ℝ 3 (liftHalfSpace u) (e '' UpperHalfSpaceRd d) := by
    rw [liftHalfSpace_def]
    exact h3.comp e.symm.contDiff.contDiffOn fun z hz ↦ by
      rcases hz with ⟨p, hp, rfl⟩; simpa [e] using hp
  have hΔ_cd : ContDiffOn ℝ 1 (Δ (liftHalfSpace u)) (e '' UpperHalfSpaceRd d) := by
    have hf2 : ContDiffOn ℝ 2 (fderiv ℝ (liftHalfSpace u)) (e '' UpperHalfSpaceRd d) :=
      hlift3.fderiv_of_isOpen he_open (by norm_num)
    have hf1 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ (liftHalfSpace u)))
        (e '' UpperHalfSpaceRd d) :=
      hf2.fderiv_of_isOpen he_open (by norm_num)
    have hL : Δ (liftHalfSpace u) = TauCeti.traceL ∘ fderiv ℝ (fderiv ℝ (liftHalfSpace u)) :=
      funext (TauCeti.laplacian_eq_traceL _)
    rw [hL]
    exact (TauCeti.traceL.contDiff.of_le le_top).contDiffOn.comp hf1 (mapsTo_univ _ _)
  let g : ℝ → ℝ := fun t ↦ laplacianHalfSpace u x t
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ (Δ (liftHalfSpace u)) (e (x, t)) (e (0, 1))
  have hmap : MapsTo (fun t : ℝ ↦ e (x, t)) (Icc y 1) (e '' UpperHalfSpaceRd d) := fun t ht ↦
    mem_image_of_mem e (mem_upperHalfSpaceRd.mpr (hy0.trans_le ht.1))
  have hline_cont : ContinuousOn (fun t : ℝ ↦ e (x, t)) (Icc y 1) :=
    (e.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hg_cont : ContinuousOn g (Icc y 1) :=
    (hΔ_cd.continuousOn.comp hline_cont hmap).congr fun t _ ↦ laplacianHalfSpace_def u x t
  have hg'_cont : ContinuousOn g' (Icc y 1) :=
    ((hΔ_cd.continuousOn_fderiv_of_isOpen he_open le_rfl).comp hline_cont hmap).clm_apply
      continuousOn_const
  have hg_deriv : ∀ t ∈ uIcc y 1, HasDerivAt g (g' t) t := by
    intro t ht
    rw [uIcc_of_le hy1] at ht
    have hΔ_diff : DifferentiableAt ℝ (Δ (liftHalfSpace u)) (e (x, t)) :=
      (hΔ_cd.contDiffAt (he_open.mem_nhds (hmap ht))).differentiableAt one_ne_zero
    have hline : HasDerivAt (fun s : ℝ ↦ e (x, s)) (e (0, 1)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) t :=
        (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      exact e.hasFDerivAt.comp_hasDerivAt t h1
    simpa [g, g', laplacianHalfSpace_def, e, Function.comp_def] using
      hΔ_diff.hasFDerivAt.comp_hasDerivAt t hline
  have hF_deriv : ∀ t ∈ uIcc y 1,
      HasDerivAt (fun s : ℝ ↦ ((s ^ 2 - y ^ 2) / 2) * (g s - g 1))
        (t * (g t - g 1) + ((t ^ 2 - y ^ 2) / 2) * g' t) t := by
    intro t ht
    have hpoly : HasDerivAt (fun s : ℝ ↦ (s ^ 2 - y ^ 2) / 2) t t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 - y ^ 2) / 2)
          ((↑(2 : ℕ) * t ^ (2 - 1)) / 2) t :=
        ((hasDerivAt_pow 2 t).sub_const (y ^ 2)).div_const 2
      exact h1.congr_deriv (by norm_num)
    exact hpoly.mul ((hg_deriv t ht).sub_const (g 1))
  have hint_sub : IntervalIntegrable (fun t : ℝ ↦ t * (g t - g 1)) volume y 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy1]
    exact (continuousOn_id.mul (hg_cont.sub continuousOn_const)).integrableOn_Icc
  have hint_rem : IntervalIntegrable (fun t : ℝ ↦ ((t ^ 2 - y ^ 2) / 2) * g' t) volume y 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy1]
    exact ((((continuousOn_id.pow 2).sub continuousOn_const).div_const 2).mul
      hg'_cont).integrableOn_Icc
  have hibp : ∫ t in y..1, t * (g t - g 1) = -∫ t in y..1, ((t ^ 2 - y ^ 2) / 2) * g' t := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hint_sub.add hint_rem)
    rw [intervalIntegral.integral_add hint_sub hint_rem] at hftc
    simp only [sub_self, mul_zero, zero_div, zero_mul] at hftc
    linarith
  have he01_norm : ‖e (0, 1)‖ = 1 := by
    have h1 : e (0, 1) = EuclideanSpace.single (Fin.last d) (1 : ℝ) := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [e, halfSpaceEquiv_apply_last]
      · intro j; simp [e, halfSpaceEquiv_apply_castSucc]
    rw [h1]
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hrem_le : |∫ t in y..1, ((t ^ 2 - y ^ 2) / 2) * g' t| ≤ (1 / 2) * ∫ t in y..1, ε t / t := by
    calc
      |∫ t in y..1, ((t ^ 2 - y ^ 2) / 2) * g' t|
          ≤ ∫ t in y..1, |((t ^ 2 - y ^ 2) / 2) * g' t| :=
            intervalIntegral.abs_integral_le_integral_abs hy1
      _ ≤ ∫ t in y..1, (1 / 2) * (ε t / t) := by
            refine intervalIntegral.integral_mono_on hy1 hint_rem.abs
              ((hε_int y hy).const_mul (1 / 2)) fun t ht ↦ ?_
            have ht0 : 0 < t := hy0.trans_le ht.1
            have hsq_nn : 0 ≤ (t ^ 2 - y ^ 2) / 2 := by nlinarith [ht.1]
            have hg'_le : |g' t| ≤ ε t / t ^ 3 := by
              have h1 : |g' t| ≤ gradLaplacianNormHalfSpace u x t := by
                rw [← Real.norm_eq_abs, gradLaplacianNormHalfSpace_def]
                simpa [g', he01_norm] using
                  (fderiv ℝ (Δ (liftHalfSpace u)) (e (x, t))).le_opNorm (e (0, 1))
              have h2 := hE_all x ⟨ht0, ht.2⟩
              exact h1.trans (by rwa [le_div_iff₀ (by positivity : (0 : ℝ) < t ^ 3), mul_comm])
            calc
              |((t ^ 2 - y ^ 2) / 2) * g' t|
                  = ((t ^ 2 - y ^ 2) / 2) * |g' t| := by rw [abs_mul, abs_of_nonneg hsq_nn]
              _ ≤ (t ^ 2 / 2) * (ε t / t ^ 3) :=
                    mul_le_mul (by nlinarith) hg'_le (abs_nonneg _) (by positivity)
              _ = (1 / 2) * (ε t / t) := by field_simp [ht0.ne']
      _ = (1 / 2) * ∫ t in y..1, ε t / t := intervalIntegral.integral_const_mul _ _
  have hint_const : IntervalIntegrable (fun t : ℝ ↦ t * g 1) volume y 1 :=
    (continuousOn_id.mul continuousOn_const).intervalIntegrable
  have hconst_eval : ∫ t in y..1, t * g 1 = ((1 - y ^ 2) / 2) * g 1 := by
    have h1 : ∫ t in y..1, t = (1 - y ^ 2) / 2 := by
      rw [integral_id]; ring
    rw [intervalIntegral.integral_mul_const, h1]
  have hsplit : ∫ t in y..1, t * g t =
      (∫ t in y..1, t * (g t - g 1)) + ∫ t in y..1, t * g 1 := by
    rw [← intervalIntegral.integral_add hint_sub hint_const]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
  have h1y_nn : 0 ≤ (1 - y ^ 2) / 2 := by nlinarith [hy0, hy1]
  calc
    |∫ h in y..1, h * laplacianHalfSpace u x h|
        = |(∫ t in y..1, t * (g t - g 1)) + ((1 - y ^ 2) / 2) * g 1| := by
          rw [← hconst_eval, ← hsplit]
    _ ≤ |∫ t in y..1, t * (g t - g 1)| + |((1 - y ^ 2) / 2) * g 1| := abs_add_le _ _
    _ = |∫ t in y..1, ((t ^ 2 - y ^ 2) / 2) * g' t| + ((1 - y ^ 2) / 2) * |g 1| := by
          rw [hibp, abs_neg, abs_mul, abs_of_nonneg h1y_nn]
    _ ≤ (1 / 2) * (∫ t in y..1, ε t / t) + (1 / 2) * |g 1| := by
          refine add_le_add hrem_le ?_
          exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)

/-- **Corollary 1.1 (`corlil1`, `(1.8)`)**: under the hypotheses of Theorem 1.1 together with
`limsup_{y → 0⁺} (∫_y^1 ε(t)/t dt) / √(Ψ(y) log log Ψ(y)) ≤ M`, the Laplacian integral in
Theorem 1.1 is absorbed and `limsup_{y → 0⁺} |u(x, y)| / √(Ψ(y) log log Ψ(y)) ≤ C` for a.e.
`x ∈ ℝ^d`. -/
theorem corollary_lil_of_eps_integral {d : ℕ} {ψ : ℝ → ℝ} {A M : ℝ}
    (hψ : IsNonincreasingGauge ψ) (hA : HasIntegralAverageBound ψ A) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ → ℝ,
      IsGaugeDominated ε ψ →
      (∀ y ∈ Ioc (0 : ℝ) 1, IntervalIntegrable (fun t ↦ ε t / t) volume y 1) →
      Filter.limsup (fun y ↦
        (((∫ t in y..1, ε t / t) /
          Real.sqrt (squareFunctionPsi ψ y *
            Real.log (Real.log (squareFunctionPsi ψ y))) : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
          (M : EReal) →
      ∀ u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ, InBEClass ψ ε u →
        ∀ᵐ x ∂volume,
          Filter.limsup (fun y ↦
            ((|u (x, y)| /
              Real.sqrt (squareFunctionPsi ψ y *
                Real.log (Real.log (squareFunctionPsi ψ y))) : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
            (C : EReal) := by
  obtain ⟨C₀, hC₀, hmain⟩ := theorem_main_lil (d := d) (ε := ψ) hψ
    ((isGaugeDominated_iff ψ ψ).mpr fun _ _ ↦ le_rfl) hA
  refine ⟨C₀ + M / 2, by linarith, fun ε hε hε_int hlim u hu ↦ ?_⟩
  have hu_ψ : InBEClass ψ ψ u := by
    obtain ⟨h3, huB, hE⟩ := (inBEClass_iff ψ ε u).mp hu
    exact (inBEClass_iff ψ ψ u).mpr ⟨h3, huB, fun x y hy ↦
      (hE x hy).trans (((isGaugeDominated_iff ε ψ).mp hε) y hy)⟩
  let D : ℝ → ℝ := fun y ↦
    Real.sqrt (squareFunctionPsi ψ y * Real.log (Real.log (squareFunctionPsi ψ y)))
  have hD_top : Tendsto D (𝓝[>] (0 : ℝ)) atTop := tendsto_sqrt_squareFunctionPsi_log_log_atTop hψ
  filter_upwards [hmain u hu_ψ] with x hx
  refine ereal_limsup_le_of_eventually_lt fun r hr ↦ ?_
  let δ : ℝ := (r - (C₀ + M / 2)) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have h1 := eventually_lt_of_ereal_limsup_le hx (by linarith : C₀ < C₀ + δ)
  have h2 := eventually_lt_of_ereal_limsup_le hlim (by linarith : M < M + 2 * δ)
  have h3 : ∀ᶠ y in 𝓝[>] (0 : ℝ), (1 / 2) * |laplacianHalfSpace u x 1| / D y < δ :=
    (tendsto_const_nhds.div_atTop hD_top).eventually (gt_mem_nhds hδ)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hD_top.eventually_gt_atTop 0, h1, h2, h3]
    with y hy hD_pos h1y h2y h3y
  have htri : |u (x, y)| ≤
      |u (x, y) - ∫ t in y..1, t * laplacianHalfSpace u x t| +
        |∫ t in y..1, t * laplacianHalfSpace u x t| := by
    simpa using abs_add_le (u (x, y) - ∫ t in y..1, t * laplacianHalfSpace u x t)
      (∫ t in y..1, t * laplacianHalfSpace u x t)
  have hlap := abs_integral_mul_laplacian_le_of_inBEClass hu hε_int x hy
  have hdiv : |u (x, y)| / D y ≤
      |u (x, y) - ∫ t in y..1, t * laplacianHalfSpace u x t| / D y +
        (1 / 2) * ((∫ t in y..1, ε t / t) / D y) +
        (1 / 2) * |laplacianHalfSpace u x 1| / D y := by
    rw [div_le_iff₀ hD_pos]
    have hmul : (|u (x, y) - ∫ t in y..1, t * laplacianHalfSpace u x t| / D y +
        (1 / 2) * ((∫ t in y..1, ε t / t) / D y) +
        (1 / 2) * |laplacianHalfSpace u x 1| / D y) * D y =
        |u (x, y) - ∫ t in y..1, t * laplacianHalfSpace u x t| +
          (1 / 2) * (∫ t in y..1, ε t / t) + (1 / 2) * |laplacianHalfSpace u x 1| := by
      field_simp [hD_pos.ne']
    linarith
  dsimp only [D, δ] at h1y h2y h3y hdiv ⊢
  linarith

/-! ### 5. Corollary 1.2: Bloch Functions -/

private lemma squareFunctionPsi_const {B : ℝ} {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    squareFunctionPsi (fun _ ↦ B) y = B ^ 2 * Real.log (1 / y) := by
  rw [squareFunctionPsi_def,
    show (fun t : ℝ ↦ B ^ 2 / t) = fun t ↦ B ^ 2 * t⁻¹ from funext fun t ↦ div_eq_mul_inv _ _,
    intervalIntegral.integral_const_mul, integral_inv_of_pos hy.1 zero_lt_one]

private lemma tendsto_log_log_const_mul_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun X : ℝ ↦ Real.log (Real.log (c * X)) / Real.log (Real.log X)) atTop (𝓝 1) := by
  have hlog_top : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hll_top : Tendsto (fun X : ℝ ↦ Real.log (Real.log X)) atTop atTop :=
    hlog_top.comp hlog_top
  have hratio : Tendsto (fun X : ℝ ↦ Real.log c / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have h1p : Tendsto (fun X : ℝ ↦ Real.log (1 + Real.log c / Real.log X)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp
      (by simpa using tendsto_const_nhds.add hratio :
        Tendsto (fun X : ℝ ↦ 1 + Real.log c / Real.log X) atTop (𝓝 1))
    simpa only [Function.comp_def, Real.log_one] using h
  have hadd : Tendsto (fun X : ℝ ↦ 1 + Real.log (1 + Real.log c / Real.log X) /
      Real.log (Real.log X)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (h1p.div_atTop hll_top)
  refine hadd.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 (Real.exp (|Real.log c| + 2))),
    hll_top.eventually_gt_atTop 0] with X hX hll_pos
  have hX1 : 1 < X := (le_max_left _ _).trans_lt hX
  have hX0 : 0 < X := zero_lt_one.trans hX1
  have hlogX_big : |Real.log c| + 2 < Real.log X := by
    rw [← Real.log_exp (|Real.log c| + 2)]
    exact Real.log_lt_log (Real.exp_pos _) ((le_max_right _ _).trans_lt hX)
  have hlogX_pos : 0 < Real.log X := by linarith [abs_nonneg (Real.log c)]
  have h1p_pos : 0 < 1 + Real.log c / Real.log X := by
    have hle : -(Real.log c / Real.log X) < 1 := by
      rw [← neg_div, div_lt_one hlogX_pos]
      linarith [neg_le_abs (Real.log c), le_abs_self (Real.log c)]
    linarith
  have hrew : Real.log (c * X) = Real.log X * (1 + Real.log c / Real.log X) := by
    rw [Real.log_mul hc.ne' hX0.ne']
    field_simp [hlogX_pos.ne']; ring
  rw [hrew, Real.log_mul hlogX_pos.ne' h1p_pos.ne', add_div, div_self hll_pos.ne']

private lemma tendsto_sqrt_squareFunctionPsi_const_div {B : ℝ} (hB : 0 < B) :
    Tendsto (fun y : ℝ ↦
      Real.sqrt (squareFunctionPsi (fun _ ↦ B) y *
        Real.log (Real.log (squareFunctionPsi (fun _ ↦ B) y))) /
      Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))))
      (𝓝[>] (0 : ℝ)) (𝓝 B) := by
  have hlog_top := tendsto_log_one_div_atTop
  have hll_top : Tendsto (fun y : ℝ ↦ Real.log (Real.log (1 / y))) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hlll_top : Tendsto (fun y : ℝ ↦ Real.log (Real.log (Real.log (1 / y)))) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hll_top
  have hratio : Tendsto (fun y : ℝ ↦
      B * Real.sqrt (Real.log (Real.log (B ^ 2 * Real.log (1 / y))) /
        Real.log (Real.log (Real.log (1 / y))))) (𝓝[>] 0) (𝓝 B) := by
    have h1 := ((Real.continuous_sqrt.tendsto 1).comp
      ((tendsto_log_log_const_mul_div (sq_pos_of_pos hB)).comp hlog_top)).const_mul B
    simpa [Real.sqrt_one, mul_one] using h1
  have hll_B_top : Tendsto (fun y : ℝ ↦ Real.log (Real.log (B ^ 2 * Real.log (1 / y))))
      (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (hlog_top.const_mul_atTop (sq_pos_of_pos hB)))
  refine hratio.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hlog_top.eventually_gt_atTop 0,
    hlll_top.eventually_gt_atTop 0, hll_B_top.eventually_gt_atTop 0]
    with y hy hlog_pos hlll_pos hll_B_pos
  rw [squareFunctionPsi_const hy]
  rw [show B ^ 2 * Real.log (1 / y) * Real.log (Real.log (B ^ 2 * Real.log (1 / y))) =
      B ^ 2 * (Real.log (1 / y) * Real.log (Real.log (B ^ 2 * Real.log (1 / y)))) by ring,
    Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB.le, mul_div_assoc,
    ← Real.sqrt_div (mul_nonneg hlog_pos.le hll_B_pos.le), mul_div_mul_left _ _ hlog_pos.ne']

/-- **Corollary 1.2 (`corlil2`, `(1.9)`)**: for Bloch functions `u ∈ B_{B, ε}` satisfying
`limsup_{y → 0⁺} ε(y) √(log(1/y) / log log log(1/y)) ≤ D`, there exists `C > 0` depending only on
`d, B, D` such that Makarov's LIL `(1.1)` holds for a.e. `x ∈ ℝ^d`. -/
theorem corollary_lil_bloch {d : ℕ} {B D : ℝ} (hB : 0 < B) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ → ℝ,
      (∀ y ∈ Ioc (0 : ℝ) 1, ε y ≤ B) →
      Filter.limsup (fun y ↦
        ((ε y * Real.sqrt (Real.log (1 / y) / Real.log (Real.log (Real.log (1 / y)))) : ℝ) :
          EReal)) (𝓝[>] (0 : ℝ)) ≤ (D : EReal) →
      ∀ u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
        InBEClass (fun _ ↦ B) ε u →
        ∀ᵐ x ∂volume,
          Filter.limsup (fun y ↦
            ((|u (x, y)| /
              Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))) : ℝ) :
              EReal)) (𝓝[>] (0 : ℝ)) ≤ (C : EReal) := by
  obtain ⟨C₁, hC₁, hcor⟩ := corollary_lil_of_eps_integral (d := d)
    (isNonincreasingGauge_const hB) (hasIntegralAverageBound_const B)
    (M := 2 * (D + 1) / B) (by positivity)
  refine ⟨C₁ * B, mul_pos hC₁ hB, fun ε hε_le hlim u hu ↦ ?_⟩
  have hev_dom : ∀ᶠ y in 𝓝[>] (0 : ℝ),
      ε y * Real.sqrt (Real.log (1 / y) / Real.log (Real.log (Real.log (1 / y)))) < D + 1 :=
    eventually_lt_of_ereal_limsup_le hlim (by linarith)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev_dom
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := hev_dom
  let δ : ℝ := min (δ₀ / 2) (Real.exp (-Real.exp (Real.exp 2)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (Real.exp_pos _)
  have hδ_lt1 : δ < 1 :=
    (min_le_right _ _).trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _)))
  have hlog_ge : ∀ {t : ℝ}, 0 < t → t ≤ δ →
      Real.exp (Real.exp 2) ≤ Real.log (1 / t) ∧
        Real.exp 2 ≤ Real.log (Real.log (1 / t)) ∧
        2 ≤ Real.log (Real.log (Real.log (1 / t))) := by
    intro t ht0 htδ
    have ht_exp : t ≤ Real.exp (-Real.exp (Real.exp 2)) := htδ.trans (min_le_right _ _)
    have h1t : Real.exp (Real.exp (Real.exp 2)) ≤ 1 / t := by
      rw [le_div_iff₀ ht0]
      calc Real.exp (Real.exp (Real.exp 2)) * t
            ≤ Real.exp (Real.exp (Real.exp 2)) * Real.exp (-Real.exp (Real.exp 2)) :=
              mul_le_mul_of_nonneg_left ht_exp (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 : Real.exp (Real.exp 2) ≤ Real.log (1 / t) := by
      rw [← Real.log_exp (Real.exp (Real.exp 2))]; exact Real.log_le_log (Real.exp_pos _) h1t
    have h2 : Real.exp 2 ≤ Real.log (Real.log (1 / t)) := by
      rw [← Real.log_exp (Real.exp 2)]; exact Real.log_le_log (Real.exp_pos _) h1
    have h3 : 2 ≤ Real.log (Real.log (Real.log (1 / t))) := by
      rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos _) h2
    exact ⟨h1, h2, h3⟩
  let g_dom : ℝ → ℝ := fun t ↦
    (D + 1) * Real.sqrt (Real.log (Real.log (Real.log (1 / t))) / Real.log (1 / t))
  let ε' : ℝ → ℝ := fun t ↦ if t ≤ δ then min B (g_dom t) else B
  have hε'_dom : IsGaugeDominated ε' (fun _ ↦ B) :=
    (isGaugeDominated_iff _ _).mpr fun y _ ↦ by
      dsimp only [ε']; split_ifs; exacts [min_le_left _ _, le_rfl]
  have hε_le_ε' : ∀ y ∈ Ioc (0 : ℝ) 1, ε y ≤ ε' y := fun y hy ↦ by
    dsimp only [ε']
    split_ifs with hyδ
    · refine le_min (hε_le y hy) ?_
      have hdist : dist y 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]; linarith [hyδ.trans (min_le_left _ _)]
      have hlt : ε y * Real.sqrt (Real.log (1 / y) / Real.log (Real.log (Real.log (1 / y)))) <
          D + 1 :=
        hδ₀_prop ⟨Metric.mem_ball.mpr hdist, hy.1⟩
      obtain ⟨h1, _, h3⟩ := hlog_ge hy.1 hyδ
      have hsqrt_pos : 0 < Real.sqrt (Real.log (1 / y) / Real.log (Real.log (Real.log (1 / y)))) :=
        Real.sqrt_pos.mpr (div_pos ((Real.exp_pos _).trans_le h1) (by linarith))
      have hinv : (Real.sqrt (Real.log (1 / y) / Real.log (Real.log (Real.log (1 / y)))))⁻¹ =
          Real.sqrt (Real.log (Real.log (Real.log (1 / y))) / Real.log (1 / y)) := by
        rw [← Real.sqrt_inv, inv_div]
      rw [show g_dom y = (D + 1) * (Real.sqrt (Real.log (1 / y) /
          Real.log (Real.log (Real.log (1 / y)))))⁻¹ by rw [hinv], ← div_eq_mul_inv]
      exact (le_div_iff₀ hsqrt_pos).mpr hlt.le
    · exact hε_le y hy
  have hg_cont : ∀ {a : ℝ}, 0 < a → a ≤ δ →
      ContinuousOn (fun t ↦ min B (g_dom t) / t) (Icc a δ) := by
    intro a ha haδ
    have hinv : ContinuousOn (fun t : ℝ ↦ 1 / t) (Icc a δ) :=
      continuousOn_const.div continuousOn_id fun t ht ↦ (ha.trans_le ht.1).ne'
    have hlog1 : ContinuousOn (fun t : ℝ ↦ Real.log (1 / t)) (Icc a δ) :=
      hinv.log fun t ht ↦ (div_pos one_pos (ha.trans_le ht.1)).ne'
    have hlog2 : ContinuousOn (fun t : ℝ ↦ Real.log (Real.log (1 / t))) (Icc a δ) :=
      hlog1.log fun t ht ↦ ((Real.exp_pos _).trans_le (hlog_ge (ha.trans_le ht.1) ht.2).1).ne'
    have hlog3 : ContinuousOn (fun t : ℝ ↦ Real.log (Real.log (Real.log (1 / t)))) (Icc a δ) :=
      hlog2.log fun t ht ↦ ((Real.exp_pos _).trans_le (hlog_ge (ha.trans_le ht.1) ht.2).2.1).ne'
    have hquot : ContinuousOn (fun t : ℝ ↦ Real.log (Real.log (Real.log (1 / t))) /
        Real.log (1 / t)) (Icc a δ) :=
      hlog3.div hlog1 fun t ht ↦
        ((Real.exp_pos _).trans_le (hlog_ge (ha.trans_le ht.1) ht.2).1).ne'
    have hg : ContinuousOn g_dom (Icc a δ) := continuousOn_const.mul hquot.sqrt
    exact (continuousOn_const.inf hg).div continuousOn_id fun t ht ↦
      (ha.trans_le ht.1).ne'
  have hε'_int_right : ∀ {a : ℝ}, δ ≤ a → a ≤ 1 →
      IntervalIntegrable (fun t ↦ ε' t / t) volume a 1 := by
    intro a haδ ha1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha1]
    have hB_int : IntegrableOn (fun t : ℝ ↦ B / t) (Ioc a 1) volume := by
      have hc : ContinuousOn (fun t : ℝ ↦ B / t) (Icc a 1) :=
        continuousOn_const.div continuousOn_id fun t ht ↦ ((hδ_pos.trans_le haδ).trans_le ht.1).ne'
      exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine hB_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    simp [ε', not_le.mpr (haδ.trans_lt ht.1)]
  have hε'_int : ∀ y ∈ Ioc (0 : ℝ) 1, IntervalIntegrable (fun t ↦ ε' t / t) volume y 1 := by
    intro y hy
    by_cases hyδ : y ≤ δ
    · have hleft : IntervalIntegrable (fun t ↦ ε' t / t) volume y δ := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hyδ]
        exact ((hg_cont hy.1 hyδ).integrableOn_Icc).congr_fun
          (fun t ht ↦ by simp [ε', ht.2]) measurableSet_Icc
      exact hleft.trans (hε'_int_right le_rfl hδ_lt1.le)
    · exact hε'_int_right (le_of_not_ge hyδ) hy.2
  have hint_bound : ∀ y ∈ Ioo (0 : ℝ) δ,
      ∫ t in y..1, ε' t / t ≤
        2 * (D + 1) * Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))) +
          B * Real.log (1 / δ) := by
    intro y hy
    have hleft_int : IntervalIntegrable (fun t ↦ ε' t / t) volume y δ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy.2.le]
      exact ((hg_cont hy.1 hy.2.le).integrableOn_Icc).congr_fun
        (fun t ht ↦ by simp [ε', ht.2]) measurableSet_Icc
    have hright_int : IntervalIntegrable (fun t ↦ ε' t / t) volume δ 1 :=
      hε'_int_right le_rfl hδ_lt1.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hleft_int hright_int]
    have hright_eq : ∫ t in δ..1, ε' t / t = B * Real.log (1 / δ) := by
      rw [intervalIntegral.integral_of_le hδ_lt1.le]
      have hcongr : ∫ t in Ioc δ 1, ε' t / t = ∫ t in Ioc δ 1, B * t⁻¹ :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
          simp [ε', not_le.mpr ht.1, div_eq_mul_inv]
      rw [hcongr, ← intervalIntegral.integral_of_le hδ_lt1.le,
        intervalIntegral.integral_const_mul, integral_inv_of_pos hδ_pos zero_lt_one]
    rw [hright_eq]
    gcongr
    let C_y : ℝ := (D + 1) * Real.sqrt (Real.log (Real.log (Real.log (1 / y))))
    have hprim_deriv : ∀ t ∈ uIcc y δ,
        HasDerivAt (fun s : ℝ ↦ -2 * Real.sqrt (Real.log (1 / s)))
          (1 / (t * Real.sqrt (Real.log (1 / t)))) t := by
      intro t ht
      rw [uIcc_of_le hy.2.le] at ht
      have ht0 : 0 < t := hy.1.trans_le ht.1
      have hlog_pos : 0 < Real.log (1 / t) := (Real.exp_pos _).trans_le (hlog_ge ht0 ht.2).1
      have hlog_d : HasDerivAt (fun s : ℝ ↦ Real.log (1 / s)) (-t⁻¹) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(t ^ 2)⁻¹) t := by
          simpa [one_div] using hasDerivAt_inv ht0.ne'
        have h2 := (Real.hasDerivAt_log (div_pos one_pos ht0).ne').comp t h1
        refine h2.congr_deriv ?_
        field_simp [ht0.ne']
      have hsqrt_d : HasDerivAt (fun s : ℝ ↦ Real.sqrt (Real.log (1 / s)))
          ((2 * Real.sqrt (Real.log (1 / t)))⁻¹ * (-t⁻¹)) t := by
        simpa [Function.comp_def, div_eq_inv_mul] using
          (Real.hasDerivAt_sqrt hlog_pos.ne').comp t hlog_d
      refine (hsqrt_d.const_mul (-2)).congr_deriv ?_
      have hspos : Real.sqrt (Real.log (1 / t)) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
      field_simp [ht0.ne', hspos]
    have hkern_cont : ContinuousOn (fun t : ℝ ↦ 1 / (t * Real.sqrt (Real.log (1 / t))))
        (Icc y δ) := by
      have hinv1 : ContinuousOn (fun t : ℝ ↦ 1 / t) (Icc y δ) :=
        continuousOn_const.div continuousOn_id fun t ht ↦ (hy.1.trans_le ht.1).ne'
      have hlog1 : ContinuousOn (fun t : ℝ ↦ Real.log (1 / t)) (Icc y δ) :=
        hinv1.log fun t ht ↦ (div_pos one_pos (hy.1.trans_le ht.1)).ne'
      exact continuousOn_const.div (continuousOn_id.mul hlog1.sqrt) fun t ht ↦
        (mul_pos (hy.1.trans_le ht.1)
          (Real.sqrt_pos.mpr ((Real.exp_pos _).trans_le (hlog_ge (hy.1.trans_le ht.1) ht.2).1))).ne'
    have hkern_int : IntervalIntegrable (fun t : ℝ ↦ 1 / (t * Real.sqrt (Real.log (1 / t))))
        volume y δ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hy.2.le).mpr hkern_cont.integrableOn_Icc
    have hkern_eval : ∫ t in y..δ, 1 / (t * Real.sqrt (Real.log (1 / t))) ≤
        2 * Real.sqrt (Real.log (1 / y)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim_deriv hkern_int]
      linarith [Real.sqrt_nonneg (Real.log (1 / δ))]
    have hmono : ∫ t in y..δ, ε' t / t ≤
        ∫ t in y..δ, C_y * (1 / (t * Real.sqrt (Real.log (1 / t)))) := by
      refine intervalIntegral.integral_mono_on hy.2.le hleft_int (hkern_int.const_mul C_y)
        fun t ht ↦ ?_
      have ht0 : 0 < t := hy.1.trans_le ht.1
      obtain ⟨ht1, ht2, ht3⟩ := hlog_ge ht0 ht.2
      have hlog_mono : Real.log (1 / t) ≤ Real.log (1 / y) :=
        Real.log_le_log (div_pos one_pos ht0) (one_div_le_one_div_of_le hy.1 ht.1)
      have hll_mono : Real.log (Real.log (1 / t)) ≤ Real.log (Real.log (1 / y)) :=
        Real.log_le_log ((Real.exp_pos _).trans_le ht1) hlog_mono
      have hlll_mono : Real.log (Real.log (Real.log (1 / t))) ≤
          Real.log (Real.log (Real.log (1 / y))) :=
        Real.log_le_log ((Real.exp_pos _).trans_le ht2) hll_mono
      have hε'_le : ε' t ≤ g_dom t := by
        dsimp only [ε']
        rw [ite_eq_left_iff.mpr fun h ↦ (h ht.2).elim]
        exact min_le_right _ _
      calc
        ε' t / t ≤ g_dom t / t := div_le_div_of_nonneg_right hε'_le ht0.le
        _ = (D + 1) * Real.sqrt (Real.log (Real.log (Real.log (1 / t)))) *
              (1 / (t * Real.sqrt (Real.log (1 / t)))) := by
              simp only [g_dom, Real.sqrt_div (by linarith : 0 ≤
                Real.log (Real.log (Real.log (1 / t))))]
              ring
        _ ≤ C_y * (1 / (t * Real.sqrt (Real.log (1 / t)))) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlll_mono) (by linarith))
                (by positivity)
    calc
      ∫ t in y..δ, ε' t / t
          ≤ C_y * ∫ t in y..δ, 1 / (t * Real.sqrt (Real.log (1 / t))) := by
            simpa [intervalIntegral.integral_const_mul] using hmono
      _ ≤ C_y * (2 * Real.sqrt (Real.log (1 / y))) :=
            mul_le_mul_of_nonneg_left hkern_eval (by positivity)
      _ = 2 * (D + 1) * Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))) := by
            have hlog_nn : 0 ≤ Real.log (1 / y) :=
              ((Real.exp_pos _).trans_le (hlog_ge hy.1 hy.2.le).1).le
            simp only [C_y, Real.sqrt_mul hlog_nn]; ring
  have hlim' : Filter.limsup (fun y ↦
      (((∫ t in y..1, ε' t / t) /
        Real.sqrt (squareFunctionPsi (fun _ ↦ B) y *
          Real.log (Real.log (squareFunctionPsi (fun _ ↦ B) y))) : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
      ((2 * (D + 1) / B : ℝ) : EReal) := by
    have hPsi_top : Tendsto (fun y : ℝ ↦
        Real.sqrt (squareFunctionPsi (fun _ ↦ B) y *
          Real.log (Real.log (squareFunctionPsi (fun _ ↦ B) y)))) (𝓝[>] 0) atTop :=
      tendsto_sqrt_squareFunctionPsi_log_log_atTop (isNonincreasingGauge_const hB)
    have hratio_inv : Tendsto (fun y : ℝ ↦
        Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))) /
        Real.sqrt (squareFunctionPsi (fun _ ↦ B) y *
          Real.log (Real.log (squareFunctionPsi (fun _ ↦ B) y)))) (𝓝[>] 0) (𝓝 B⁻¹) := by
      have h := (tendsto_sqrt_squareFunctionPsi_const_div hB).inv₀ hB.ne'
      simpa only [inv_div] using h
    have hupper : Tendsto (fun y : ℝ ↦
        2 * (D + 1) * (Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))) /
          Real.sqrt (squareFunctionPsi (fun _ ↦ B) y *
            Real.log (Real.log (squareFunctionPsi (fun _ ↦ B) y)))) +
        B * Real.log (1 / δ) /
          Real.sqrt (squareFunctionPsi (fun _ ↦ B) y *
            Real.log (Real.log (squareFunctionPsi (fun _ ↦ B) y))))
        (𝓝[>] 0) (𝓝 (2 * (D + 1) / B)) := by
      have h1 := hratio_inv.const_mul (2 * (D + 1))
      have h2 := tendsto_const_nhds (x := B * Real.log (1 / δ)).div_atTop hPsi_top
      simpa [div_eq_mul_inv] using h1.add h2
    refine ereal_limsup_le_of_eventually_lt fun r hr ↦ ?_
    filter_upwards [Ioo_mem_nhdsGT hδ_pos, hPsi_top.eventually_gt_atTop 0,
      hupper.eventually (gt_mem_nhds hr)] with y hy hP_pos hup
    have hle := div_le_div_of_nonneg_right (hint_bound y hy) hP_pos.le
    rw [add_div, mul_div_assoc] at hle
    exact hle.trans_lt hup
  have hu' : InBEClass (fun _ ↦ B) ε' u := by
    obtain ⟨h3, huB, hE⟩ := (inBEClass_iff _ _ _).mp hu
    exact (inBEClass_iff _ _ _).mpr ⟨h3, huB, fun x y hy ↦ (hE x hy).trans (hε_le_ε' y hy)⟩
  filter_upwards [hcor ε' hε'_dom hε'_int hlim' u hu'] with x hx
  have hlog_top := tendsto_log_one_div_atTop
  have hlll_top : Tendsto (fun y : ℝ ↦ Real.log (Real.log (Real.log (1 / y)))) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hlog_top)
  have hPsi_top : Tendsto (fun y : ℝ ↦
      Real.sqrt (squareFunctionPsi (fun _ ↦ B) y *
        Real.log (Real.log (squareFunctionPsi (fun _ ↦ B) y)))) (𝓝[>] 0) atTop :=
    tendsto_sqrt_squareFunctionPsi_log_log_atTop (isNonincreasingGauge_const hB)
  have hmul := ereal_limsup_mul_tendsto
    (f := fun y ↦ |u (x, y)| /
      Real.sqrt (squareFunctionPsi (fun _ ↦ B) y *
        Real.log (Real.log (squareFunctionPsi (fun _ ↦ B) y))))
    (g := fun y ↦ Real.sqrt (squareFunctionPsi (fun _ ↦ B) y *
        Real.log (Real.log (squareFunctionPsi (fun _ ↦ B) y))) /
      Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))))
    (by
      filter_upwards [hPsi_top.eventually_gt_atTop 0] with y hP
      exact div_nonneg (abs_nonneg _) hP.le)
    (by
      filter_upwards [hPsi_top.eventually_gt_atTop 0, hlog_top.eventually_gt_atTop 0,
        hlll_top.eventually_gt_atTop 0] with y hP h1 h3
      exact div_pos hP (Real.sqrt_pos.mpr (mul_pos h1 h3)))
    hC₁.le hB hx (tendsto_sqrt_squareFunctionPsi_const_div hB)
  have hcongr : (fun y ↦ ((|u (x, y)| /
        Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))) : ℝ) : EReal)) =ᶠ[
      𝓝[>] (0 : ℝ)]
      fun y ↦ (((|u (x, y)| /
          Real.sqrt (squareFunctionPsi (fun _ ↦ B) y *
            Real.log (Real.log (squareFunctionPsi (fun _ ↦ B) y)))) *
        (Real.sqrt (squareFunctionPsi (fun _ ↦ B) y *
            Real.log (Real.log (squareFunctionPsi (fun _ ↦ B) y))) /
          Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y))))) : ℝ) : EReal) := by
    filter_upwards [hPsi_top.eventually_gt_atTop 0] with y hP
    rw [div_mul_div_cancel₀ hP.ne']
  exact (Filter.limsup_congr hcongr).le.trans hmul

end Papers.arxiv_2605_20018

end
