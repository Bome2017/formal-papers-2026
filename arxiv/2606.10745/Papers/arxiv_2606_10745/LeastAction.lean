/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Rubinstein, Gershon Wolansky,
   "Weighted least action principle for Maxwell equations", arXiv:2606.10745 (v1),
   https://arxiv.org/abs/2606.10745v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.StrictlyConvexCost
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_10745.Defs
public import TauCeti.Analysis.Convex.Conjugate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted Least Action Principle and Homogeneous Phase Recovery

Formalization of the Legendre transform `D*`, the variational orbit action `Q`, the Weighted Least
Action Main Theorem (`T*` minimizes `M`), the homogeneous medium reduction via Jensen's
inequality, existence and a.e. uniqueness of the homogeneous Monge minimizer, and phase gradient
recovery from the dual Fresnel surface under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_10745.legendreDualEReal`, `Papers.arxiv_2606_10745.legendreDual`: concave
  Legendre transform `D*(v, x) = sup_p (D(p, x) + p · v)` defined via `TauCeti.fenchelConjugate`,
  with the Fenchel–Young bound (`add_inner_le_legendreDual`), attainment at gradients of concave
  `D` (`legendreDual_eq_of_concaveOn_hasGradientAt`), and convexity (`convexOn_legendreDual`).
* `Papers.arxiv_2606_10745.IsAdmissibleOrbit`, `Papers.arxiv_2606_10745.orbitAction`,
  `Papers.arxiv_2606_10745.leastActionCost`: admissible `C¹` orbits connecting `x₁` to `x₂`
  over `[0, h]` and the infimal action `Q(x₁, x₂)`.
* `Papers.arxiv_2606_10745.phase_deriv_along_orbit_le`,
  `Papers.arxiv_2606_10745.rayOrbit_leastAction_minimizer`: the Weighted Least Action Main
  Theorem proving `T*` minimizes `mongeFunctional Ω₁ I₁ (leastActionCost Dstar h)` over
  `TransformClass Ω₁ Ω₂ I₁ I₂`.
* `Papers.arxiv_2606_10745.leastActionCost_homogeneous_eq`: Jensen reduction
  `Q(x₁, x₂) = h * D*₀((1 / h) • (x₂ - x₁))` for homogeneous convex `D*₀`.
* `Papers.arxiv_2606_10745.exists_unique_homogeneous_monge_minimizer`: existence and
  `intensityMeasure Ω₁ I₁`-a.e. uniqueness of the Monge minimizer for strictly convex homogeneous
  `D*₀`, preserving the `h` and `1 / h` scaling factors.
* `Papers.arxiv_2606_10745.phaseGradient_unique_of_ray_dual`: uniqueness of the ray vector `q`
  and transverse phase gradient `∇_x s` on the dual Fresnel surface `H*(q) = 0`.

## Source correspondence

* `monge_maxwell_k.tex`, Section 3 (lines 186–252):
  equations `(16)`–`(23)`, the Main Theorem, and equations
  `(24)`–`(25)` together with `(7)`.

## Formalization Notes

* Equation `(25)` (`\label{p46}`, `monge_maxwell_k.tex` line 247) writes
  `∫ I₁(x) D*(T(x) - x) dx`, omitting the factor `h` outside and `1 / h` inside `D*` implied by
  `v = (T(x) - x) / h` and integration over `[0, h]`; formalized with `h * D*₀((T x - x)/h)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace Papers.arxiv_2606_10745

/-! ### Concave Legendre Transform `D*(v, x)` -/

section LegendreDual

/-- Extended-real concave Legendre transform `D*(v, x) = sup_p (D(p, x) + p · v)`, realized via
`TauCeti.fenchelConjugate` on `p ↦ (-D p x : EReal)`. -/
def legendreDualEReal (D : Vec2 → Vec3 → ℝ) (v : Vec2) (x : Vec3) : EReal :=
  TauCeti.fenchelConjugate (innerₗ Vec2) (fun p ↦ (-D p x : EReal)) v

theorem legendreDualEReal_def : legendreDualEReal =
    fun D v x ↦ TauCeti.fenchelConjugate (innerₗ Vec2) (fun p ↦ (-D p x : EReal)) v := by
  unfold legendreDualEReal; rfl

@[simp]
theorem legendreDualEReal_apply (D : Vec2 → Vec3 → ℝ) (v : Vec2) (x : Vec3) :
    legendreDualEReal D v x =
      TauCeti.fenchelConjugate (innerₗ Vec2) (fun p ↦ (-D p x : EReal)) v := by
  unfold legendreDualEReal; rfl

/-- Real-valued concave Legendre transform `D*(v, x)` obtained by `EReal.toReal`. -/
def legendreDual (D : Vec2 → Vec3 → ℝ) (v : Vec2) (x : Vec3) : ℝ :=
  (legendreDualEReal D v x).toReal

theorem legendreDual_def : legendreDual = fun D v x ↦ (legendreDualEReal D v x).toReal := by
  unfold legendreDual; rfl

@[simp]
theorem legendreDual_apply (D : Vec2 → Vec3 → ℝ) (v : Vec2) (x : Vec3) :
    legendreDual D v x = (legendreDualEReal D v x).toReal := by
  unfold legendreDual; rfl

private lemma ereal_sub_neg_coe (a b : ℝ) :
    (a : EReal) - (-(b : EReal)) = ((b + a : ℝ) : EReal) := by
  rw [sub_eq_add_neg, neg_neg, ← EReal.coe_add, add_comm]

theorem legendreDualEReal_ne_bot (D : Vec2 → Vec3 → ℝ) (v : Vec2) (x : Vec3) :
    legendreDualEReal D v x ≠ ⊥ := by
  rw [legendreDualEReal_apply]
  exact TauCeti.fenchelConjugate_ne_bot (innerₗ Vec2) (x := 0) (EReal.coe_ne_top _) v

theorem legendreDualEReal_ne_top_of_bddAbove {D : Vec2 → Vec3 → ℝ} {v : Vec2} {x : Vec3}
    (hbdd : BddAbove (Set.range fun p ↦ D p x + inner ℝ p v)) :
    legendreDualEReal D v x ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hbdd
  have hle : legendreDualEReal D v x ≤ (M : EReal) := by
    rw [legendreDualEReal_apply]
    refine TauCeti.fenchelConjugate_le (innerₗ Vec2) fun p ↦ ?_
    rw [innerₗ_apply_apply, ereal_sub_neg_coe, EReal.coe_le_coe_iff]
    exact hM ⟨p, rfl⟩
  exact ne_of_lt (hle.trans_lt (EReal.coe_lt_top M))

theorem coe_legendreDual_eq_legendreDualEReal {D : Vec2 → Vec3 → ℝ} {v : Vec2} {x : Vec3}
    (hbdd : BddAbove (Set.range fun p ↦ D p x + inner ℝ p v)) :
    (legendreDual D v x : EReal) = legendreDualEReal D v x := by
  rw [legendreDual_apply]
  exact EReal.coe_toReal (legendreDualEReal_ne_top_of_bddAbove hbdd)
    (legendreDualEReal_ne_bot D v x)

/-- **Legendre–Fenchel inequality `(16)`**: `D(p, x) + p · v ≤ D*(v, x)` whenever
`p ↦ D(p, x) + p · v` is bounded above. -/
theorem add_inner_le_legendreDual {D : Vec2 → Vec3 → ℝ} {v : Vec2} {x : Vec3}
    (hbdd : BddAbove (Set.range fun p ↦ D p x + inner ℝ p v)) (p : Vec2) :
    D p x + inner ℝ p v ≤ legendreDual D v x := by
  have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ Vec2) (fun q ↦ (-D q x : EReal)) p v
  rw [innerₗ_apply_apply, ereal_sub_neg_coe, ← legendreDualEReal_apply,
    ← coe_legendreDual_eq_legendreDualEReal hbdd, EReal.coe_le_coe_iff] at hsub
  exact hsub

theorem legendreDual_le {D : Vec2 → Vec3 → ℝ} {v : Vec2} {x : Vec3} {M : ℝ}
    (hM : ∀ p : Vec2, D p x + inner ℝ p v ≤ M) :
    legendreDual D v x ≤ M := by
  have hbdd : BddAbove (Set.range fun p ↦ D p x + inner ℝ p v) := ⟨M, forall_mem_range.2 hM⟩
  have hle : legendreDualEReal D v x ≤ (M : EReal) := by
    rw [legendreDualEReal_apply]
    refine TauCeti.fenchelConjugate_le (innerₗ Vec2) fun p ↦ ?_
    rw [innerₗ_apply_apply, ereal_sub_neg_coe, EReal.coe_le_coe_iff]
    exact hM p
  rwa [← coe_legendreDual_eq_legendreDualEReal hbdd, EReal.coe_le_coe_iff] at hle

/-- Supremum characterization `D*(v, x) = sup_p (D(p, x) + p · v)` of equation `(16)`. -/
theorem legendreDual_eq_sSup {D : Vec2 → Vec3 → ℝ} {v : Vec2} {x : Vec3}
    (hbdd : BddAbove (Set.range fun p ↦ D p x + inner ℝ p v)) :
    legendreDual D v x = sSup (Set.range fun p ↦ D p x + inner ℝ p v) := by
  refine le_antisymm (legendreDual_le fun p ↦ le_csSup hbdd ⟨p, rfl⟩) ?_
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  exact add_inner_le_legendreDual hbdd p

private lemma convexOn_add_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) {z₀ : E} (hd : DifferentiableAt ℝ g z₀) (z : E) :
    g z₀ + fderiv ℝ g z₀ (z - z₀) ≤ g z := by
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (g (z₀ + t • (z - z₀)) - g z₀))
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ g z₀ (z - z₀))) := by
    have hd_line : HasDerivAt (fun t : ℝ ↦ g (z₀ + t • (z - z₀)))
        (fderiv ℝ g z₀ (z - z₀)) 0 := by
      have h0 : z₀ + (0 : ℝ) • (z - z₀) = z₀ := by simp
      have h1 : HasFDerivAt g (fderiv ℝ g z₀) (z₀ + (0 : ℝ) • (z - z₀)) := by
        simpa [h0] using hd.hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ ↦ z₀ + t • (z - z₀)) (z - z₀) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - z₀)).const_add z₀
      exact h1.comp_hasDerivAt 0 h2
    simpa [slope_def_field] using hd_line.tendsto_slope_zero_right
  suffices hle : fderiv ℝ g z₀ (z - z₀) ≤ g z - g z₀ by linarith
  refine le_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2.le
  have hconv := hg.2 (mem_univ z₀) (mem_univ z) ht1 ht0.le (by ring)
  have heq : (1 - t) • z₀ + t • z = z₀ + t • (z - z₀) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [heq, smul_eq_mul, smul_eq_mul] at hconv
  rw [inv_mul_le_iff₀ ht0]
  linarith

/-- **Legendre equality `(17)`**: when `p ↦ D(p, x)` is concave on `Vec2` and has gradient `-v`
at `p₀`, the supremum in `D*(v, x)` is attained at `p₀`. -/
theorem legendreDual_eq_of_concaveOn_hasGradientAt {D : Vec2 → Vec3 → ℝ} {v p₀ : Vec2} {x : Vec3}
    (hD : ConcaveOn ℝ Set.univ (fun p ↦ D p x))
    (hgrad : HasGradientAt (fun p ↦ D p x) (-v) p₀) :
    legendreDual D v x = D p₀ x + inner ℝ p₀ v := by
  have hconv : ConvexOn ℝ Set.univ (fun p ↦ -D p x) := hD.neg
  have hgrad_neg : HasGradientAt (fun p ↦ -D p x) v p₀ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hneg := hgrad.hasFDerivAt.neg
    rwa [map_neg, neg_neg] at hneg
  have hfderiv : fderiv ℝ (fun p ↦ -D p x) p₀ = InnerProductSpace.toDual ℝ Vec2 v :=
    hgrad_neg.hasFDerivAt.fderiv
  have hbound : ∀ p : Vec2, D p x + inner ℝ p v ≤ D p₀ x + inner ℝ p₀ v := by
    intro p
    have hle := convexOn_add_fderiv_le hconv hgrad_neg.differentiableAt p
    rw [hfderiv, InnerProductSpace.toDual_apply_apply, real_inner_comm, inner_sub_left] at hle
    linarith
  have hbdd : BddAbove (Set.range fun p ↦ D p x + inner ℝ p v) :=
    ⟨D p₀ x + inner ℝ p₀ v, forall_mem_range.2 hbound⟩
  exact le_antisymm (legendreDual_le hbound) (add_inner_le_legendreDual hbdd p₀)

theorem legendreDual_eq_of_concaveOn_differentiableAt {D : Vec2 → Vec3 → ℝ} {p₀ : Vec2} {x : Vec3}
    (hD : ConcaveOn ℝ Set.univ (fun p ↦ D p x))
    (hdiff : DifferentiableAt ℝ (fun p ↦ D p x) p₀) :
    legendreDual D (-gradient (fun p ↦ D p x) p₀) x =
      D p₀ x + inner ℝ p₀ (-gradient (fun p ↦ D p x) p₀) :=
  legendreDual_eq_of_concaveOn_hasGradientAt hD (by simpa using hdiff.hasGradientAt)

/-- **Convexity of `D*(·, x)`**: when `p ↦ D(p, x) + p · v` is bounded above for every `v`,
`v ↦ D*(v, x)` is convex on `Vec2`. -/
theorem convexOn_legendreDual {D : Vec2 → Vec3 → ℝ} {x : Vec3}
    (hbdd : ∀ v : Vec2, BddAbove (Set.range fun p ↦ D p x + inner ℝ p v)) :
    ConvexOn ℝ Set.univ (fun v ↦ legendreDual D v x) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
  have hepi := TauCeti.convex_epigraph_fenchelConjugate (innerₗ Vec2) (fun p ↦ (-D p x : EReal))
  have hv₁ : (v₁, legendreDual D v₁ x) ∈
      {p : Vec2 × ℝ | TauCeti.fenchelConjugate (innerₗ Vec2) (fun q ↦ (-D q x : EReal)) p.1 ≤
        (p.2 : EReal)} := by
    rw [Set.mem_ofPred_eq, ← legendreDualEReal_apply,
      coe_legendreDual_eq_legendreDualEReal (hbdd v₁)]
  have hv₂ : (v₂, legendreDual D v₂ x) ∈
      {p : Vec2 × ℝ | TauCeti.fenchelConjugate (innerₗ Vec2) (fun q ↦ (-D q x : EReal)) p.1 ≤
        (p.2 : EReal)} := by
    rw [Set.mem_ofPred_eq, ← legendreDualEReal_apply,
      coe_legendreDual_eq_legendreDualEReal (hbdd v₂)]
  have hmem := hepi hv₁ hv₂ ha hb hab
  rw [Set.mem_ofPred_eq] at hmem
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hmem
  rwa [← legendreDualEReal_apply,
    ← coe_legendreDual_eq_legendreDualEReal (hbdd (a • v₁ + b • v₂)),
    EReal.coe_le_coe_iff] at hmem

end LegendreDual

/-! ### Admissible Orbits, Orbit Action `Q`, and Least-Action Cost -/

section Orbits

/-- An admissible `C¹` orbit on `[0, h]` connecting `x₁` at `z = 0` to `x₂` at `z = h`. -/
def IsAdmissibleOrbit (h : ℝ) (x₁ x₂ : Vec2) (γ : ℝ → Vec2) : Prop :=
  (∀ z ∈ Set.Icc 0 h, DifferentiableAt ℝ γ z) ∧
    ContinuousOn (deriv γ) (Set.Icc 0 h) ∧ γ 0 = x₁ ∧ γ h = x₂

theorem isAdmissibleOrbit_def : IsAdmissibleOrbit = fun h x₁ x₂ γ ↦
    (∀ z ∈ Set.Icc 0 h, DifferentiableAt ℝ γ z) ∧
      ContinuousOn (deriv γ) (Set.Icc 0 h) ∧ γ 0 = x₁ ∧ γ h = x₂ := by
  unfold IsAdmissibleOrbit; rfl

@[simp]
theorem isAdmissibleOrbit_iff {h : ℝ} {x₁ x₂ : Vec2} {γ : ℝ → Vec2} :
    IsAdmissibleOrbit h x₁ x₂ γ ↔ (∀ z ∈ Set.Icc 0 h, DifferentiableAt ℝ γ z) ∧
      ContinuousOn (deriv γ) (Set.Icc 0 h) ∧ γ 0 = x₁ ∧ γ h = x₂ := by
  unfold IsAdmissibleOrbit; rfl

theorem IsAdmissibleOrbit.continuousOn {h : ℝ} {x₁ x₂ : Vec2} {γ : ℝ → Vec2}
    (hγ : IsAdmissibleOrbit h x₁ x₂ γ) : ContinuousOn γ (Set.Icc 0 h) := by
  rw [isAdmissibleOrbit_iff] at hγ
  exact fun z hz ↦ (hγ.1 z hz).continuousAt.continuousWithinAt

/-- Straight-line orbit `z ↦ x₁ + (z / h) • (x₂ - x₁)` connecting `x₁` to `x₂` over `[0, h]`. -/
def lineOrbit (h : ℝ) (x₁ x₂ : Vec2) (z : ℝ) : Vec2 := x₁ + (z / h) • (x₂ - x₁)

theorem lineOrbit_def : lineOrbit = fun h x₁ x₂ z ↦ x₁ + (z / h) • (x₂ - x₁) := by
  unfold lineOrbit; rfl

@[simp]
theorem lineOrbit_apply (h : ℝ) (x₁ x₂ : Vec2) (z : ℝ) :
    lineOrbit h x₁ x₂ z = x₁ + (z / h) • (x₂ - x₁) := by
  unfold lineOrbit; rfl

theorem hasDerivAt_lineOrbit (h : ℝ) (x₁ x₂ : Vec2) (z : ℝ) :
    HasDerivAt (lineOrbit h x₁ x₂) ((1 / h) • (x₂ - x₁)) z := by
  have hz : HasDerivAt (fun t : ℝ ↦ t / h) (1 / h) z := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id z).div_const h
  rw [lineOrbit_def]
  exact (hz.smul_const (x₂ - x₁)).const_add x₁

theorem deriv_lineOrbit (h : ℝ) (x₁ x₂ : Vec2) (z : ℝ) :
    deriv (lineOrbit h x₁ x₂) z = (1 / h) • (x₂ - x₁) :=
  (hasDerivAt_lineOrbit h x₁ x₂ z).deriv

theorem isAdmissibleOrbit_lineOrbit {h : ℝ} (hh : h ≠ 0) (x₁ x₂ : Vec2) :
    IsAdmissibleOrbit h x₁ x₂ (lineOrbit h x₁ x₂) := by
  rw [isAdmissibleOrbit_iff]
  refine ⟨fun z _ ↦ (hasDerivAt_lineOrbit h x₁ x₂ z).differentiableAt, ?_, ?_, ?_⟩
  · have hconst : EqOn (deriv (lineOrbit h x₁ x₂)) (fun _ ↦ (1 / h) • (x₂ - x₁)) (Set.Icc 0 h) :=
      fun z _ ↦ deriv_lineOrbit h x₁ x₂ z
    exact continuousOn_const.congr hconst
  · simp [lineOrbit_apply]
  · simp [lineOrbit_apply, div_self hh]

/-- Action `∫ z in 0..h, D*(γ'(z), (γ(z), z))` along a curve `γ`. -/
def orbitAction (Dstar : Vec2 → Vec3 → ℝ) (h : ℝ) (γ : ℝ → Vec2) : ℝ :=
  ∫ z in (0 : ℝ)..h, Dstar (deriv γ z) (pack3 (γ z) z)

theorem orbitAction_def :
    orbitAction = fun Dstar h γ ↦ ∫ z in (0 : ℝ)..h, Dstar (deriv γ z) (pack3 (γ z) z) := by
  unfold orbitAction; rfl

@[simp]
theorem orbitAction_apply (Dstar : Vec2 → Vec3 → ℝ) (h : ℝ) (γ : ℝ → Vec2) :
    orbitAction Dstar h γ = ∫ z in (0 : ℝ)..h, Dstar (deriv γ z) (pack3 (γ z) z) := by
  unfold orbitAction; rfl

theorem orbitAction_intervalIntegrable_of_continuous {Dstar : Vec2 → Vec3 → ℝ}
    (hD : Continuous (fun p : Vec2 × Vec3 ↦ Dstar p.1 p.2))
    {h : ℝ} (hh : 0 ≤ h) {x₁ x₂ : Vec2} {γ : ℝ → Vec2} (hγ : IsAdmissibleOrbit h x₁ x₂ γ) :
    IntervalIntegrable (fun z ↦ Dstar (deriv γ z) (pack3 (γ z) z)) volume 0 h := by
  have hcont_γ : ContinuousOn γ (Set.Icc 0 h) := hγ.continuousOn
  rw [isAdmissibleOrbit_iff] at hγ
  have hpack : ContinuousOn (fun z ↦ pack3 (γ z) z) (Set.Icc 0 h) := by
    have hpair := hcont_γ.prodMk continuousOn_id
    simpa [Function.comp_def] using pack3CLM.continuous.comp_continuousOn hpair
  have hcont := hD.comp_continuousOn (hγ.2.1.prodMk hpack)
  rw [← uIcc_of_le hh] at hcont; exact hcont.intervalIntegrable

/-- **Least action cost `(18)`**: infimum `Q(x₁, x₂)` of `orbitAction Dstar h γ` over all
admissible orbits connecting `x₁` to `x₂`. Callers must verify nonemptiness and `BddBelow` to
guard Mathlib's `sInf ∅ = 0` totalization. -/
def leastActionCost (Dstar : Vec2 → Vec3 → ℝ) (h : ℝ) (x₁ x₂ : Vec2) : ℝ :=
  sInf { A : ℝ | ∃ γ, IsAdmissibleOrbit h x₁ x₂ γ ∧ orbitAction Dstar h γ = A }

theorem leastActionCost_def : leastActionCost = fun Dstar h x₁ x₂ ↦
    sInf { A : ℝ | ∃ γ, IsAdmissibleOrbit h x₁ x₂ γ ∧ orbitAction Dstar h γ = A } := by
  unfold leastActionCost; rfl

@[simp]
theorem leastActionCost_apply (Dstar : Vec2 → Vec3 → ℝ) (h : ℝ) (x₁ x₂ : Vec2) :
    leastActionCost Dstar h x₁ x₂ =
      sInf { A : ℝ | ∃ γ, IsAdmissibleOrbit h x₁ x₂ γ ∧ orbitAction Dstar h γ = A } := by
  unfold leastActionCost; rfl

theorem leastActionCost_le_orbitAction {Dstar : Vec2 → Vec3 → ℝ} {h : ℝ} {x₁ x₂ : Vec2}
    {γ : ℝ → Vec2} (hγ : IsAdmissibleOrbit h x₁ x₂ γ)
    (hbdd : BddBelow
      { A : ℝ | ∃ γ', IsAdmissibleOrbit h x₁ x₂ γ' ∧ orbitAction Dstar h γ' = A }) :
    leastActionCost Dstar h x₁ x₂ ≤ orbitAction Dstar h γ := by
  rw [leastActionCost_apply]; exact csInf_le hbdd ⟨γ, hγ, rfl⟩

theorem le_leastActionCost {Dstar : Vec2 → Vec3 → ℝ} {h : ℝ} (hh : 0 < h) {x₁ x₂ : Vec2}
    {m : ℝ} (hm : ∀ γ, IsAdmissibleOrbit h x₁ x₂ γ → m ≤ orbitAction Dstar h γ) :
    m ≤ leastActionCost Dstar h x₁ x₂ := by
  rw [leastActionCost_apply]
  refine le_csInf ⟨orbitAction Dstar h (lineOrbit h x₁ x₂), lineOrbit h x₁ x₂,
    isAdmissibleOrbit_lineOrbit hh.ne' x₁ x₂, rfl⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact hm γ hγ

theorem bddBelow_orbitAction_of_lowerBound {Dstar : Vec2 → Vec3 → ℝ} {h : ℝ} {x₁ x₂ : Vec2}
    {m : ℝ} (hm : ∀ γ, IsAdmissibleOrbit h x₁ x₂ γ → m ≤ orbitAction Dstar h γ) :
    BddBelow { A : ℝ | ∃ γ, IsAdmissibleOrbit h x₁ x₂ γ ∧ orbitAction Dstar h γ = A } := by
  refine ⟨m, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact hm γ hγ

end Orbits

/-! ### Weighted Least Action Main Theorem -/

section MainTheorem

theorem hasDerivAt_phase_along_orbit {s : Vec2 → ℝ → ℝ} {γ : ℝ → Vec2} {z : ℝ}
    (hs : DifferentiableAt ℝ (Function.uncurry s) (γ z, z)) (hγ : DifferentiableAt ℝ γ z) :
    HasDerivAt (fun t ↦ s (γ t) t)
      (deriv (fun t ↦ s (γ z) t) z + inner ℝ (gradient (fun y ↦ s y z) (γ z)) (deriv γ z)) z := by
  set L := fderiv ℝ (Function.uncurry s) (γ z, z)
  have hS : HasFDerivAt (Function.uncurry s) L (γ z, z) := hs.hasFDerivAt
  have hcurve : HasDerivAt (fun t ↦ (γ t, t)) (deriv γ z, (1 : ℝ)) z :=
    hγ.hasDerivAt.prodMk (hasDerivAt_id z)
  have hcomp0 := hS.comp (f := fun t ↦ (γ t, t)) z hcurve.hasFDerivAt
  have hcomp : HasDerivAt (Function.uncurry s ∘ fun t ↦ (γ t, t)) (L (deriv γ z, (1 : ℝ))) z := by
    simpa using hcomp0.hasDerivAt
  have hx_fderiv : HasFDerivAt (Function.uncurry s ∘ fun y ↦ (y, z))
      (L.comp ((ContinuousLinearMap.id ℝ Vec2).prod 0)) (γ z) :=
    hS.comp (γ z) ((hasFDerivAt_id (γ z)).prodMk (hasFDerivAt_const z (γ z)))
  have hz_deriv : HasDerivAt (fun t ↦ s (γ z) t) (L (0, (1 : ℝ))) z :=
    hS.comp_hasDerivAt z ((hasDerivAt_const z (γ z)).prodMk (hasDerivAt_id z))
  have hgrad : HasGradientAt (fun y ↦ s y z) (gradient (fun y ↦ s y z) (γ z)) (γ z) :=
    hx_fderiv.differentiableAt.hasGradientAt
  have hL_x : inner ℝ (gradient (fun y ↦ s y z) (γ z)) (deriv γ z) = L (deriv γ z, 0) := by
    have heq := congrArg (fun f : StrongDual ℝ Vec2 ↦ f (deriv γ z))
      (hx_fderiv.unique hgrad.hasFDerivAt).symm
    simpa [InnerProductSpace.toDual_apply_apply] using heq
  have hsplit : L (deriv γ z, (1 : ℝ)) = L (0, (1 : ℝ)) + L (deriv γ z, 0) := by
    rw [← L.map_add]; congr 1; ext <;> simp
  change HasDerivAt (Function.uncurry s ∘ fun t ↦ (γ t, t)) _ z
  rwa [hsplit, ← hz_deriv.deriv, ← hL_x] at hcomp

theorem deriv_phase_along_orbit {s : Vec2 → ℝ → ℝ} {γ : ℝ → Vec2} {z : ℝ}
    (hs : DifferentiableAt ℝ (Function.uncurry s) (γ z, z)) (hγ : DifferentiableAt ℝ γ z) :
    deriv (fun t ↦ s (γ t) t) z =
      deriv (fun t ↦ s (γ z) t) z + inner ℝ (gradient (fun y ↦ s y z) (γ z)) (deriv γ z) :=
  (hasDerivAt_phase_along_orbit hs hγ).deriv

/-- **Equation `(20)`**: along any admissible orbit `γ` on `[0, h]`, the total
`z`-derivative of `s(γ(z), z)` is bounded above by `D*(γ'(z), (γ(z), z))`. -/
theorem phase_deriv_along_orbit_le {s : Vec2 → ℝ → ℝ} {D Dstar : Vec2 → Vec3 → ℝ}
    {h : ℝ} {x₁ x₂ : Vec2} {γ : ℝ → Vec2} {z : ℝ}
    (hγ : IsAdmissibleOrbit h x₁ x₂ γ) (hz : z ∈ Set.Icc 0 h)
    (hs : DifferentiableAt ℝ (Function.uncurry s) (γ z, z))
    (hpde : deriv (fun t ↦ s (γ z) t) z = D (gradient (fun y ↦ s y z) (γ z)) (pack3 (γ z) z))
    (hdual : ∀ p w : Vec2, D p (pack3 (γ z) z) + inner ℝ p w ≤ Dstar w (pack3 (γ z) z)) :
    deriv (fun t ↦ s (γ t) t) z ≤ Dstar (deriv γ z) (pack3 (γ z) z) := by
  rw [isAdmissibleOrbit_iff] at hγ
  rw [deriv_phase_along_orbit hs (hγ.1 z hz), hpde]
  exact hdual (gradient (fun y ↦ s y z) (γ z)) (deriv γ z)

private lemma integral_deriv_phase_along_orbit {s : Vec2 → ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    {x₁ x₂ : Vec2} {γ : ℝ → Vec2} (hγ : IsAdmissibleOrbit h x₁ x₂ γ)
    (hs : ∀ z ∈ Set.Icc 0 h, DifferentiableAt ℝ (Function.uncurry s) (γ z, z))
    (hs_int : IntervalIntegrable (fun z ↦ deriv (fun t ↦ s (γ t) t) z) volume 0 h) :
    ∫ z in (0 : ℝ)..h, deriv (fun t ↦ s (γ t) t) z = s x₂ h - s x₁ 0 := by
  rw [isAdmissibleOrbit_iff] at hγ
  have hftc : ∫ z in (0 : ℝ)..h, deriv (fun t ↦ s (γ t) t) z = s (γ h) h - s (γ 0) 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ s (γ t) t) (fun z hz ↦ by
      rw [uIcc_of_le hh] at hz
      have hda := hasDerivAt_phase_along_orbit (hs z hz) (hγ.1 z hz)
      rwa [← hda.deriv] at hda) hs_int
  rwa [hγ.2.2.1, hγ.2.2.2] at hftc

theorem sub_le_orbitAction {s : Vec2 → ℝ → ℝ} {D Dstar : Vec2 → Vec3 → ℝ}
    {h : ℝ} (hh : 0 ≤ h) {x₁ x₂ : Vec2} {γ : ℝ → Vec2}
    (hγ : IsAdmissibleOrbit h x₁ x₂ γ)
    (hs : ∀ z ∈ Set.Icc 0 h, DifferentiableAt ℝ (Function.uncurry s) (γ z, z))
    (hpde : ∀ z ∈ Set.Icc 0 h,
      deriv (fun t ↦ s (γ z) t) z = D (gradient (fun y ↦ s y z) (γ z)) (pack3 (γ z) z))
    (hdual : ∀ z ∈ Set.Icc 0 h, ∀ p w : Vec2,
      D p (pack3 (γ z) z) + inner ℝ p w ≤ Dstar w (pack3 (γ z) z))
    (hs_int : IntervalIntegrable (fun z ↦ deriv (fun t ↦ s (γ t) t) z) volume 0 h)
    (hD_int : IntervalIntegrable (fun z ↦ Dstar (deriv γ z) (pack3 (γ z) z)) volume 0 h) :
    s x₂ h - s x₁ 0 ≤ orbitAction Dstar h γ := by
  rw [← integral_deriv_phase_along_orbit hh hγ hs hs_int, orbitAction_apply]
  exact intervalIntegral.integral_mono_on hh hs_int hD_int fun z hz ↦
    phase_deriv_along_orbit_le hγ hz (hs z hz) (hpde z hz) (hdual z hz)

private lemma intervalIntegrable_phase_along_orbit {s : Vec2 → ℝ → ℝ}
    (hs : ContDiff ℝ 1 (Function.uncurry s))
    {h : ℝ} (hh : 0 ≤ h) {x₁ x₂ : Vec2} {γ : ℝ → Vec2} (hγ : IsAdmissibleOrbit h x₁ x₂ γ) :
    IntervalIntegrable (fun z ↦ deriv (fun t ↦ s (γ t) t) z) volume 0 h := by
  have hcont_γ : ContinuousOn γ (Set.Icc 0 h) := hγ.continuousOn
  rw [isAdmissibleOrbit_iff] at hγ
  have hs_diff := hs.differentiable_one
  have hfderiv_cont := hs.continuous_fderiv one_ne_zero
  have heq : EqOn (fun z ↦ deriv (fun t ↦ s (γ t) t) z)
      (fun z ↦ fderiv ℝ (Function.uncurry s) (γ z, z) (deriv γ z, (1 : ℝ))) (Set.Icc 0 h) := by
    intro z hz
    have hcurve : HasDerivAt (fun t ↦ (γ t, t)) (deriv γ z, (1 : ℝ)) z :=
      (hγ.1 z hz).hasDerivAt.prodMk (hasDerivAt_id z)
    have hda0 := (hs_diff (γ z, z)).hasFDerivAt.comp
      (f := fun t ↦ (γ t, t)) z hcurve.hasFDerivAt
    have hda : HasDerivAt (Function.uncurry s ∘ fun t ↦ (γ t, t))
        (fderiv ℝ (Function.uncurry s) (γ z, z) (deriv γ z, (1 : ℝ))) z := by
      simpa using hda0.hasDerivAt
    exact hda.deriv
  have hcont : ContinuousOn (fun z ↦ deriv (fun t ↦ s (γ t) t) z) (Set.Icc 0 h) :=
    ((isBoundedBilinearMap_apply.continuous).comp_continuousOn
      ((hfderiv_cont.comp_continuousOn (hcont_γ.prodMk continuousOn_id)).prodMk
        (hγ.2.1.prodMk continuousOn_const))).congr heq
  rw [← uIcc_of_le hh] at hcont; exact hcont.intervalIntegrable

/-- Pointwise lower bound `s(x₂, h) - s(x₁, 0) ≤ Q(x₁, x₂)` (equation `(22)` pointwise) for
a `C¹` phase `s` and continuous `D*`. -/
theorem sub_le_leastActionCost {s : Vec2 → ℝ → ℝ} {D Dstar : Vec2 → Vec3 → ℝ}
    {h : ℝ} (hh : 0 < h) (hs : ContDiff ℝ 1 (Function.uncurry s))
    (hDstar_cont : Continuous (fun p : Vec2 × Vec3 ↦ Dstar p.1 p.2))
    (hpde : ∀ x : Vec2, ∀ z ∈ Set.Icc 0 h,
      deriv (fun t ↦ s x t) z = D (gradient (fun y ↦ s y z) x) (pack3 x z))
    (hdual : ∀ x : Vec2, ∀ z ∈ Set.Icc 0 h, ∀ p w : Vec2,
      D p (pack3 x z) + inner ℝ p w ≤ Dstar w (pack3 x z))
    (x₁ x₂ : Vec2) :
    s x₂ h - s x₁ 0 ≤ leastActionCost Dstar h x₁ x₂ ∧
      BddBelow { A : ℝ | ∃ γ, IsAdmissibleOrbit h x₁ x₂ γ ∧ orbitAction Dstar h γ = A } := by
  have hs_diff : Differentiable ℝ (Function.uncurry s) := hs.differentiable_one
  have hbound : ∀ γ, IsAdmissibleOrbit h x₁ x₂ γ → s x₂ h - s x₁ 0 ≤ orbitAction Dstar h γ :=
    fun γ hγ ↦ sub_le_orbitAction hh.le hγ (fun z _ ↦ hs_diff (γ z, z))
      (fun z hz ↦ hpde (γ z) z hz) (fun z hz ↦ hdual (γ z) z hz)
      (intervalIntegrable_phase_along_orbit hs hh.le hγ)
      (orbitAction_intervalIntegrable_of_continuous hDstar_cont hh.le hγ)
  exact ⟨le_leastActionCost hh hbound, bddBelow_orbitAction_of_lowerBound hbound⟩

/-- **Equation `(21)`**: along the ray orbit `x*(z)` where equality `(17)` holds,
`s(T*(x), h) - s(x, 0) = orbitAction D* h (x*(·))`. -/
theorem orbitAction_rayOrbit_eq_sub {s : Vec2 → ℝ → ℝ} {D Dstar : Vec2 → Vec3 → ℝ}
    {h : ℝ} (hh : 0 ≤ h) (hs : ContDiff ℝ 1 (Function.uncurry s))
    (hpde : ∀ x : Vec2, ∀ z ∈ Set.Icc 0 h,
      deriv (fun t ↦ s x t) z = D (gradient (fun y ↦ s y z) x) (pack3 x z))
    {x y : Vec2} {γ : ℝ → Vec2} (hγ : IsAdmissibleOrbit h x y γ)
    (heq : ∀ z ∈ Set.Icc 0 h,
      D (gradient (fun w ↦ s w z) (γ z)) (pack3 (γ z) z) +
        inner ℝ (gradient (fun w ↦ s w z) (γ z)) (deriv γ z) =
      Dstar (deriv γ z) (pack3 (γ z) z)) :
    s y h - s x 0 = orbitAction Dstar h γ := by
  have hγ_orig := hγ
  rw [isAdmissibleOrbit_iff] at hγ
  have hs_diff : Differentiable ℝ (Function.uncurry s) := hs.differentiable_one
  have hderiv_eq : EqOn (fun z ↦ deriv (fun t ↦ s (γ t) t) z)
      (fun z ↦ Dstar (deriv γ z) (pack3 (γ z) z)) (Set.Icc 0 h) := by
    intro z hz; dsimp only
    rw [deriv_phase_along_orbit (hs_diff (γ z, z)) (hγ.1 z hz), hpde (γ z) z hz, heq z hz]
  have hftc := integral_deriv_phase_along_orbit hh hγ_orig (fun z _ ↦ hs_diff (γ z, z))
    (intervalIntegrable_phase_along_orbit hs hh hγ_orig)
  have hint_eq : ∫ z in (0 : ℝ)..h, deriv (fun t ↦ s (γ t) t) z =
      ∫ z in (0 : ℝ)..h, Dstar (deriv γ z) (pack3 (γ z) z) :=
    intervalIntegral.integral_congr fun z hz ↦ hderiv_eq (by rwa [uIcc_of_le hh] at hz)
  rw [orbitAction_apply, ← hint_eq, hftc]

private lemma setIntegral_pushforward_eq {Ω₁ Ω₂ : Set Vec2} (hΩ₁ : MeasurableSet Ω₁)
    (hΩ₂ : MeasurableSet Ω₂) {I₁ I₂ : Vec2 → ℝ}
    (hI₁_nonneg : ∀ x ∈ Ω₁, 0 ≤ I₁ x) (hI₂_nonneg : ∀ y ∈ Ω₂, 0 ≤ I₂ y)
    (hI₁_int : IntegrableOn I₁ Ω₁) (hI₂_int : IntegrableOn I₂ Ω₂)
    {T : Vec2 → Vec2} (hT : TransformClass Ω₁ Ω₂ I₁ I₂ T)
    {g : Vec2 → ℝ} (hg_cont : Continuous g)
    (hg_int : IntegrableOn (fun y ↦ I₂ y * g y) Ω₂) :
    IntegrableOn (fun x ↦ I₁ x * g (T x)) Ω₁ ∧
      ∫ x in Ω₁, I₁ x * g (T x) = ∫ y in Ω₂, I₂ y * g y := by
  have hlaw := mem_transformClass_hasLaw hΩ₁ hΩ₂ hI₁_nonneg hI₂_nonneg hI₁_int hI₂_int hT
  have hg_int_μ₂ : Integrable g (intensityMeasure Ω₂ I₂) := by
    rw [intensityMeasure_def, integrable_withDensity_iff_integrable_smul₀'
      hI₂_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine Integrable.congr hg_int ?_
    filter_upwards [ae_restrict_mem hΩ₂] with y hy
    simp [ENNReal.toReal_ofReal (hI₂_nonneg y hy), smul_eq_mul]
  have hg_int_μ₁ : Integrable (fun x ↦ g (T x)) (intensityMeasure Ω₁ I₁) :=
    (integrable_map_measure hg_cont.aestronglyMeasurable hlaw.aemeasurable).1
      (hlaw.map_eq.symm ▸ hg_int_μ₂)
  have hint₁ : IntegrableOn (fun x ↦ I₁ x * g (T x)) Ω₁ := by
    rw [intensityMeasure_def, integrable_withDensity_iff_integrable_smul₀'
      hI₁_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hg_int_μ₁
    refine Integrable.congr hg_int_μ₁ ?_
    filter_upwards [ae_restrict_mem hΩ₁] with x hx
    simp [ENNReal.toReal_ofReal (hI₁_nonneg x hx), smul_eq_mul]
  refine ⟨hint₁, ?_⟩
  rw [← integral_intensityMeasure hΩ₁ hI₁_nonneg hI₁_int.aestronglyMeasurable (fun x ↦ g (T x)),
    ← integral_intensityMeasure hΩ₂ hI₂_nonneg hI₂_int.aestronglyMeasurable g,
    ← hlaw.map_eq, integral_map hlaw.aemeasurable hg_cont.aestronglyMeasurable]

/-- **Weighted Least Action Main Theorem (`lines 207–239`, equations `(21)`–`(22)`)**:
under the ray-orbit conditions for `s`, `D`, `D*`, the ray map `T* ∈ TransformClass Ω₁ Ω₂ I₁ I₂`
satisfies `M(T*) = ∫_{Ω₂} I₂(y) s(y, h) - ∫_{Ω₁} I₁(x) s(x, 0) ≤ M(T)` for every competing
`T ∈ TransformClass Ω₁ Ω₂ I₁ I₂`. -/
theorem rayOrbit_leastAction_minimizer {Ω₁ Ω₂ : Set Vec2} (hΩ₁ : MeasurableSet Ω₁)
    (hΩ₂ : MeasurableSet Ω₂) {I₁ I₂ : Vec2 → ℝ}
    (hI₁_nonneg : ∀ x ∈ Ω₁, 0 ≤ I₁ x) (hI₂_nonneg : ∀ y ∈ Ω₂, 0 ≤ I₂ y)
    (hI₁_int : IntegrableOn I₁ Ω₁) (hI₂_int : IntegrableOn I₂ Ω₂)
    {h : ℝ} (hh : 0 < h) {s : Vec2 → ℝ → ℝ} (hs : ContDiff ℝ 1 (Function.uncurry s))
    {D Dstar : Vec2 → Vec3 → ℝ} (hDstar_cont : Continuous (fun p : Vec2 × Vec3 ↦ Dstar p.1 p.2))
    (hpde : ∀ x : Vec2, ∀ z ∈ Set.Icc 0 h,
      deriv (fun t ↦ s x t) z = D (gradient (fun y ↦ s y z) x) (pack3 x z))
    (hdual : ∀ x : Vec2, ∀ z ∈ Set.Icc 0 h, ∀ p w : Vec2,
      D p (pack3 x z) + inner ℝ p w ≤ Dstar w (pack3 x z))
    (hs₀_int : IntegrableOn (fun x ↦ I₁ x * s x 0) Ω₁)
    (hs_h_int : IntegrableOn (fun y ↦ I₂ y * s y h) Ω₂)
    {TStar : Vec2 → Vec2} (hTStar : TransformClass Ω₁ Ω₂ I₁ I₂ TStar)
    {xStar : Vec2 → ℝ → Vec2}
    (hxStar_adm : ∀ x ∈ Ω₁, IsAdmissibleOrbit h x (TStar x) (xStar x))
    (hxStar_eq : ∀ x ∈ Ω₁, ∀ z ∈ Set.Icc 0 h,
      D (gradient (fun w ↦ s w z) (xStar x z)) (pack3 (xStar x z) z) +
        inner ℝ (gradient (fun w ↦ s w z) (xStar x z)) (deriv (xStar x) z) =
      Dstar (deriv (xStar x) z) (pack3 (xStar x z) z)) :
    mongeFunctional Ω₁ I₁ (leastActionCost Dstar h) TStar ≤
        (∫ y in Ω₂, I₂ y * s y h) - (∫ x in Ω₁, I₁ x * s x 0) ∧
      mongeFunctional Ω₁ I₁ (leastActionCost Dstar h) TStar =
        (∫ y in Ω₂, I₂ y * s y h) - (∫ x in Ω₁, I₁ x * s x 0) ∧
      ∀ T : Vec2 → Vec2, TransformClass Ω₁ Ω₂ I₁ I₂ T →
        IntegrableOn (fun x ↦ I₁ x * leastActionCost Dstar h x (T x)) Ω₁ →
        (∫ y in Ω₂, I₂ y * s y h) - (∫ x in Ω₁, I₁ x * s x 0) ≤
            mongeFunctional Ω₁ I₁ (leastActionCost Dstar h) T ∧
          mongeFunctional Ω₁ I₁ (leastActionCost Dstar h) TStar ≤
            mongeFunctional Ω₁ I₁ (leastActionCost Dstar h) T := by
  have hs_h_cont : Continuous (fun y ↦ s y h) :=
    (hs.continuous).comp (continuous_id.prodMk continuous_const)
  have hQ_eq : ∀ x ∈ Ω₁, leastActionCost Dstar h x (TStar x) = s (TStar x) h - s x 0 := by
    intro x hx
    have hlow := sub_le_leastActionCost hh hs hDstar_cont hpde hdual x (TStar x)
    have hup := leastActionCost_le_orbitAction (hxStar_adm x hx) hlow.2
    have hact := orbitAction_rayOrbit_eq_sub hh.le hs hpde (hxStar_adm x hx) (hxStar_eq x hx)
    linarith
  obtain ⟨hTStar_int_h, hTStar_push⟩ := setIntegral_pushforward_eq hΩ₁ hΩ₂ hI₁_nonneg hI₂_nonneg
    hI₁_int hI₂_int hTStar hs_h_cont hs_h_int
  have hTStar_eq : mongeFunctional Ω₁ I₁ (leastActionCost Dstar h) TStar =
      (∫ y in Ω₂, I₂ y * s y h) - (∫ x in Ω₁, I₁ x * s x 0) := by
    rw [mongeFunctional_def]
    have hcongr : ∫ x in Ω₁, I₁ x * leastActionCost Dstar h x (TStar x) =
        ∫ x in Ω₁, (I₁ x * s (TStar x) h - I₁ x * s x 0) :=
      setIntegral_congr_fun hΩ₁ fun x hx ↦ by rw [hQ_eq x hx]; ring
    rw [hcongr, integral_sub hTStar_int_h hs₀_int, hTStar_push]
  refine ⟨hTStar_eq.le, hTStar_eq, fun T hT hT_int ↦ ?_⟩
  obtain ⟨hT_int_h, hT_push⟩ := setIntegral_pushforward_eq hΩ₁ hΩ₂ hI₁_nonneg hI₂_nonneg
    hI₁_int hI₂_int hT hs_h_cont hs_h_int
  have hsub_le : (∫ y in Ω₂, I₂ y * s y h) - (∫ x in Ω₁, I₁ x * s x 0) ≤
      mongeFunctional Ω₁ I₁ (leastActionCost Dstar h) T := by
    rw [← hT_push, ← integral_sub hT_int_h hs₀_int, mongeFunctional_def]
    refine setIntegral_mono_on (hT_int_h.sub hs₀_int) hT_int hΩ₁ fun x hx ↦ ?_
    have hpt := (sub_le_leastActionCost hh hs hDstar_cont hpde hdual x (T x)).1
    have hmul := mul_le_mul_of_nonneg_left hpt (hI₁_nonneg x hx)
    linarith
  exact ⟨hsub_le, hTStar_eq.le.trans hsub_le⟩

/-- Companion to `rayOrbit_leastAction_minimizer` matching `monge_maxwell_k.tex` lines 233–239:
if a competing `Tbar ∈ TransformClass Ω₁ Ω₂ I₁ I₂` has attaining orbits `xbar` realizing
`orbitAction D* h (xbar x) = leastActionCost D* h x (Tbar x)`, then `M(T*) ≤ M(Tbar)`. -/
theorem rayOrbit_le_mongeFunctional_of_attaining_orbits {Ω₁ Ω₂ : Set Vec2}
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) {I₁ I₂ : Vec2 → ℝ}
    (hI₁_nonneg : ∀ x ∈ Ω₁, 0 ≤ I₁ x) (hI₂_nonneg : ∀ y ∈ Ω₂, 0 ≤ I₂ y)
    (hI₁_int : IntegrableOn I₁ Ω₁) (hI₂_int : IntegrableOn I₂ Ω₂)
    {h : ℝ} (hh : 0 < h) {s : Vec2 → ℝ → ℝ} (hs : ContDiff ℝ 1 (Function.uncurry s))
    {D Dstar : Vec2 → Vec3 → ℝ} (hDstar_cont : Continuous (fun p : Vec2 × Vec3 ↦ Dstar p.1 p.2))
    (hpde : ∀ x : Vec2, ∀ z ∈ Set.Icc 0 h,
      deriv (fun t ↦ s x t) z = D (gradient (fun y ↦ s y z) x) (pack3 x z))
    (hdual : ∀ x : Vec2, ∀ z ∈ Set.Icc 0 h, ∀ p w : Vec2,
      D p (pack3 x z) + inner ℝ p w ≤ Dstar w (pack3 x z))
    (hs₀_int : IntegrableOn (fun x ↦ I₁ x * s x 0) Ω₁)
    (hs_h_int : IntegrableOn (fun y ↦ I₂ y * s y h) Ω₂)
    {TStar Tbar : Vec2 → Vec2}
    (hTStar : TransformClass Ω₁ Ω₂ I₁ I₂ TStar) (hTbar : TransformClass Ω₁ Ω₂ I₁ I₂ Tbar)
    {xStar xbar : Vec2 → ℝ → Vec2}
    (hxStar_adm : ∀ x ∈ Ω₁, IsAdmissibleOrbit h x (TStar x) (xStar x))
    (hxStar_eq : ∀ x ∈ Ω₁, ∀ z ∈ Set.Icc 0 h,
      D (gradient (fun w ↦ s w z) (xStar x z)) (pack3 (xStar x z) z) +
        inner ℝ (gradient (fun w ↦ s w z) (xStar x z)) (deriv (xStar x) z) =
      Dstar (deriv (xStar x) z) (pack3 (xStar x z) z))
    (hxbar_opt : ∀ x ∈ Ω₁, orbitAction Dstar h (xbar x) = leastActionCost Dstar h x (Tbar x))
    (hxbar_int : IntegrableOn (fun x ↦ I₁ x * orbitAction Dstar h (xbar x)) Ω₁) :
    mongeFunctional Ω₁ I₁ (leastActionCost Dstar h) TStar ≤
      mongeFunctional Ω₁ I₁ (leastActionCost Dstar h) Tbar := by
  have hQ_int : IntegrableOn (fun x ↦ I₁ x * leastActionCost Dstar h x (Tbar x)) Ω₁ :=
    IntegrableOn.congr_fun hxbar_int (fun x hx ↦ by rw [hxbar_opt x hx]) hΩ₁
  exact ((rayOrbit_leastAction_minimizer hΩ₁ hΩ₂ hI₁_nonneg hI₂_nonneg hI₁_int hI₂_int hh hs
    hDstar_cont hpde hdual hs₀_int hs_h_int hTStar hxStar_adm hxStar_eq).2.2
    Tbar hTbar hQ_int).2

end MainTheorem

/-! ### Homogeneous Reduction, Monge Uniqueness, and Phase Recovery -/

section Homogeneous

theorem orbitAction_lineOrbit_homogeneous (Dstar₀ : Vec2 → ℝ) (h : ℝ) (x₁ x₂ : Vec2) :
    orbitAction (fun v _ ↦ Dstar₀ v) h (lineOrbit h x₁ x₂) =
      h * Dstar₀ ((1 / h) • (x₂ - x₁)) := by
  rw [orbitAction_apply]
  have hcongr : ∫ z in (0 : ℝ)..h, Dstar₀ (deriv (lineOrbit h x₁ x₂) z) =
      ∫ _ in (0 : ℝ)..h, Dstar₀ ((1 / h) • (x₂ - x₁)) :=
    intervalIntegral.integral_congr fun z _ ↦ by rw [deriv_lineOrbit h x₁ x₂ z]
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- **Jensen lower bound for homogeneous `D*₀`**: for `0 < h` and convex `D*₀`, every admissible
orbit satisfies `h * D*₀((x₂ - x₁) / h) ≤ ∫_0^h D*₀(γ'(z)) dz`. -/
theorem homogeneous_jensen_le_orbitAction {Dstar₀ : Vec2 → ℝ} (hconv : ConvexOn ℝ Set.univ Dstar₀)
    {h : ℝ} (hh : 0 < h) {x₁ x₂ : Vec2} {γ : ℝ → Vec2} (hγ : IsAdmissibleOrbit h x₁ x₂ γ) :
    h * Dstar₀ ((1 / h) • (x₂ - x₁)) ≤ ∫ z in (0 : ℝ)..h, Dstar₀ (deriv γ z) := by
  rw [isAdmissibleOrbit_iff] at hγ
  have hcont : Continuous Dstar₀ := hconv.locallyLipschitz.continuous
  let μ : Measure ℝ := (ENNReal.ofReal h)⁻¹ • volume.restrict (Set.Icc 0 h)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Icc, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hh).ne' ENNReal.ofReal_ne_top⟩
  have hγ'_int : Integrable (deriv γ) μ := hγ.2.1.integrableOn_Icc.integrable.smul_measure
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hh).ne')
  have hDγ'_int : Integrable (fun z ↦ Dstar₀ (deriv γ z)) μ :=
    (hcont.comp_continuousOn hγ.2.1).integrableOn_Icc.integrable.smul_measure
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hh).ne')
  have hint : IntervalIntegrable (deriv γ) volume 0 h :=
    (by rw [uIcc_of_le hh.le]; exact hγ.2.1 :
      ContinuousOn (deriv γ) (uIcc 0 h)).intervalIntegrable
  have hftc : ∫ z in (0 : ℝ)..h, deriv γ z = x₂ - x₁ := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz ↦ by
      rw [uIcc_of_le hh.le] at hz; exact (hγ.1 z hz).hasDerivAt) hint
    rwa [hγ.2.2.1, hγ.2.2.2] at hsub
  have hint_deriv : ∫ z, deriv γ z ∂μ = (1 / h) • (x₂ - x₁) := by
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hh.le,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh.le, hftc, one_div]
  have hjensen := hconv.map_integral_le hcont.continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ Set.mem_univ _) hγ'_int hDγ'_int
  rw [hint_deriv, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hh.le,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh.le, smul_eq_mul]
    at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hh.le
  rwa [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at hmul

/-- **Homogeneous least action cost**: when `D*(v, x) = D*₀(v)` is independent of `x` and convex
on `Vec2`, `Q(x₁, x₂) = h * D*₀((x₂ - x₁) / h)`. -/
theorem leastActionCost_homogeneous_eq {Dstar₀ : Vec2 → ℝ} (hconv : ConvexOn ℝ Set.univ Dstar₀)
    {h : ℝ} (hh : 0 < h) (x₁ x₂ : Vec2) :
    leastActionCost (fun v _ ↦ Dstar₀ v) h x₁ x₂ = h * Dstar₀ ((1 / h) • (x₂ - x₁)) := by
  have hlow : ∀ γ, IsAdmissibleOrbit h x₁ x₂ γ →
      h * Dstar₀ ((1 / h) • (x₂ - x₁)) ≤ orbitAction (fun v _ ↦ Dstar₀ v) h γ :=
    fun γ hγ ↦ homogeneous_jensen_le_orbitAction hconv hh hγ
  refine le_antisymm ?_ (le_leastActionCost hh hlow)
  calc leastActionCost (fun v _ ↦ Dstar₀ v) h x₁ x₂
      ≤ orbitAction (fun v _ ↦ Dstar₀ v) h (lineOrbit h x₁ x₂) :=
        leastActionCost_le_orbitAction (isAdmissibleOrbit_lineOrbit hh.ne' x₁ x₂)
          (bddBelow_orbitAction_of_lowerBound hlow)
    _ = h * Dstar₀ ((1 / h) • (x₂ - x₁)) := orbitAction_lineOrbit_homogeneous Dstar₀ h x₁ x₂

theorem mongeFunctional_homogeneous_eq {Dstar₀ : Vec2 → ℝ} (hconv : ConvexOn ℝ Set.univ Dstar₀)
    {h : ℝ} (hh : 0 < h) (Ω₁ : Set Vec2) (I₁ : Vec2 → ℝ) (S : Vec2 → Vec2) :
    mongeFunctional Ω₁ I₁ (leastActionCost (fun v _ ↦ Dstar₀ v) h) S =
      h * ∫ x in Ω₁, I₁ x * Dstar₀ ((1 / h) • (S x - x)) := by
  rw [mongeFunctional_def]
  have hcongr : (fun x ↦ I₁ x * leastActionCost (fun v _ ↦ Dstar₀ v) h x (S x)) =
      fun x ↦ h * (I₁ x * Dstar₀ ((1 / h) • (S x - x))) := by
    ext x; rw [leastActionCost_homogeneous_eq hconv hh x (S x)]; ring
  rw [hcongr, integral_const_mul]

private lemma intensityMeasure_univ_eq {Ω : Set Vec2} (hΩ : MeasurableSet Ω) {I : Vec2 → ℝ}
    (hI_nonneg : ∀ x ∈ Ω, 0 ≤ I x) (hI_int : IntegrableOn I Ω) :
    intensityMeasure Ω I univ = ENNReal.ofReal (∫ x in Ω, I x) := by
  rw [intensityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hI_int]
  filter_upwards [ae_restrict_mem hΩ] with x hx; exact hI_nonneg x hx

private lemma intensityMeasure_compl_eq_zero {Ω K : Set Vec2} (hΩ : MeasurableSet Ω)
    (hK : IsCompact K) {I : Vec2 → ℝ} (hI_int : IntegrableOn I Ω)
    (hI_supp : ∀ x ∈ Ω, x ∉ K → I x = 0) :
    intensityMeasure Ω I Kᶜ = 0 := by
  rw [intensityMeasure_def, withDensity_apply _ hK.isClosed.measurableSet.compl,
    setLIntegral_eq_zero_iff' hK.isClosed.measurableSet.compl
      ((hI_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal).mono_measure
        Measure.restrict_le_self)]
  filter_upwards [ae_restrict_mem hΩ] with x hx hxc
  rw [hI_supp x hx hxc, ENNReal.ofReal_zero]

/-- **Existence and uniqueness of the homogeneous Monge minimizer** (`monge_maxwell_k.tex`
lines 245–250; repaired scaling `h * D*₀((S(x) - x) / h)` for equation `(25)` / `\label{p46}`):
for `0 < h₀`, strictly convex `D*₀`, and compactly supported nonnegative integrable intensities
`I₁` on `Ω₁` and `I₂` on `Ω₂` of equal total mass, there exists a measurable map `Tbar` with
`HasLaw Tbar (intensityMeasure Ω₂ I₂) (intensityMeasure Ω₁ I₁)` minimizing the homogeneous Monge
functional, and every minimizer agrees with `Tbar` `intensityMeasure Ω₁ I₁`-almost everywhere. -/
theorem exists_unique_homogeneous_monge_minimizer {h₀ : ℝ} (hh₀ : 0 < h₀)
    {Dstar₀ : Vec2 → ℝ} (hstrict : StrictConvexOn ℝ Set.univ Dstar₀)
    {Ω₁ Ω₂ : Set Vec2} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    {K₁ K₂ : Set Vec2} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    {I₁ I₂ : Vec2 → ℝ} (hI₁_nonneg : ∀ x ∈ Ω₁, 0 ≤ I₁ x) (hI₂_nonneg : ∀ y ∈ Ω₂, 0 ≤ I₂ y)
    (hI₁_int : IntegrableOn I₁ Ω₁) (hI₂_int : IntegrableOn I₂ Ω₂)
    (hI₁_supp : ∀ x ∈ Ω₁, x ∉ K₁ → I₁ x = 0) (hI₂_supp : ∀ y ∈ Ω₂, y ∉ K₂ → I₂ y = 0)
    (hmass : ∫ x in Ω₁, I₁ x = ∫ y in Ω₂, I₂ y) :
    ∃ Tbar : Vec2 → Vec2,
      Measurable Tbar ∧
      HasLaw Tbar (intensityMeasure Ω₂ I₂) (intensityMeasure Ω₁ I₁) ∧
      (∀ S : Vec2 → Vec2, HasLaw S (intensityMeasure Ω₂ I₂) (intensityMeasure Ω₁ I₁) →
        h₀ * ∫ x in Ω₁, I₁ x * Dstar₀ ((1 / h₀) • (Tbar x - x)) ≤
          h₀ * ∫ x in Ω₁, I₁ x * Dstar₀ ((1 / h₀) • (S x - x))) ∧
      (∀ S : Vec2 → Vec2, HasLaw S (intensityMeasure Ω₂ I₂) (intensityMeasure Ω₁ I₁) →
        h₀ * ∫ x in Ω₁, I₁ x * Dstar₀ ((1 / h₀) • (S x - x)) ≤
          h₀ * ∫ x in Ω₁, I₁ x * Dstar₀ ((1 / h₀) • (Tbar x - x)) →
        S =ᵐ[intensityMeasure Ω₁ I₁] Tbar) := by
  let μ₁ := intensityMeasure Ω₁ I₁
  let μ₂ := intensityMeasure Ω₂ I₂
  have hfin₁ : IsFiniteMeasure μ₁ := isFiniteMeasure_intensityMeasure hI₁_int
  have hfin₂ : IsFiniteMeasure μ₂ := isFiniteMeasure_intensityMeasure hI₂_int
  have hμ₁_ac : μ₁ ≪ volume := by
    dsimp only [μ₁]; rw [intensityMeasure_def]
    exact (withDensity_absolutelyContinuous _ _).trans
      Measure.restrict_le_self.absolutelyContinuous
  have hmass_meas : μ₁ univ = μ₂ univ := by
    change intensityMeasure Ω₁ I₁ univ = intensityMeasure Ω₂ I₂ univ
    rw [intensityMeasure_univ_eq hΩ₁ hI₁_nonneg hI₁_int,
      intensityMeasure_univ_eq hΩ₂ hI₂_nonneg hI₂_int, hmass]
  have hμ₁K : μ₁ K₁ᶜ = 0 := intensityMeasure_compl_eq_zero hΩ₁ hK₁ hI₁_int hI₁_supp
  have hμ₂K : μ₂ K₂ᶜ = 0 := intensityMeasure_compl_eq_zero hΩ₂ hK₂ hI₂_int hI₂_supp
  let cost : Vec2 → ℝ := fun z ↦ h₀ * Dstar₀ ((-h₀⁻¹) • z)
  have hcost_strict : StrictConvexOn ℝ Set.univ cost := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hsmul_ne : (-h₀⁻¹) • x ≠ (-h₀⁻¹) • y := fun heq ↦
      hxy (smul_right_injective Vec2 (neg_ne_zero.mpr (inv_ne_zero hh₀.ne')) heq)
    have hlin : (-h₀⁻¹) • (a • x + b • y) = a • ((-h₀⁻¹) • x) + b • ((-h₀⁻¹) • y) := by
      rw [smul_add, smul_comm (-h₀⁻¹) a x, smul_comm (-h₀⁻¹) b y]
    have hs := hstrict.2 (mem_univ _) (mem_univ _) hsmul_ne ha hb hab
    simp only [cost, hlin, smul_eq_mul] at hs ⊢; nlinarith
  obtain ⟨Tbar, hTbar_meas, hTbar_law, hmin, huniq⟩ :=
    MeasureTheory.exists_unique_real_monge_minimizer_of_strictConvexOn (ρ := volume)
      hmass_meas hμ₁_ac hK₁ hK₂ hμ₁K hμ₂K hcost_strict
  have hcost_eq : ∀ S : Vec2 → Vec2,
      ∫ x, cost (x - S x) ∂μ₁ = h₀ * ∫ x in Ω₁, I₁ x * Dstar₀ ((1 / h₀) • (S x - x)) := by
    intro S
    rw [integral_intensityMeasure hΩ₁ hI₁_nonneg hI₁_int.aestronglyMeasurable]
    have hcongr : ∫ x in Ω₁, I₁ x * cost (x - S x) =
        ∫ x in Ω₁, h₀ * (I₁ x * Dstar₀ ((1 / h₀) • (S x - x))) := by
      refine setIntegral_congr_fun hΩ₁ fun x _ ↦ ?_
      have harg : (-h₀⁻¹) • (x - S x) = (1 / h₀) • (S x - x) := by
        rw [one_div, neg_smul, ← smul_neg, neg_sub]
      simp only [cost, harg]; ring
    rw [hcongr, integral_const_mul]
  refine ⟨Tbar, hTbar_meas, hTbar_law, ?_, ?_⟩
  · intro S hS; simpa only [hcost_eq] using hmin S hS
  · intro S hS hle; exact huniq S hS (by simpa only [hcost_eq] using hle)

/-- Any ray vector `q` with `q₂ ≠ 0` and transverse velocity `(q₂)⁻¹ • proj2 q = v` lies on the
ray spanned by `pack3 v 1`. -/
theorem ray_eq_smul_pack3_of_transverseVel {q : Vec3} {v : Vec2}
    (hq3 : q 2 ≠ 0) (hv : (q 2)⁻¹ • proj2 q = v) : q = (q 2) • pack3 v 1 := by
  have hproj : proj2 q = (q 2) • v := by rw [← hv, smul_smul, mul_inv_cancel₀ hq3, one_smul]
  have h0 : q 0 = q 2 * v 0 := by
    simpa [proj2_zero_coord, smul_eq_mul] using congrArg (fun w : Vec2 ↦ w 0) hproj
  have h1 : q 1 = q 2 * v 1 := by
    simpa [proj2_one_coord, smul_eq_mul] using congrArg (fun w : Vec2 ↦ w 1) hproj
  ext i; fin_cases i
  · simpa using h0
  · simpa using h1
  · simp

/-- Existence/realizability witness for a ray solving `(q₂)⁻¹ • proj2 q = v` and `H*(q) = 0` from
a positive zero of `t ↦ H*(t • pack3 v 1)`. -/
theorem ray_of_transverseVel_root {Hstar : Vec3 → ℝ} {v : Vec2} {t : ℝ} (ht : 0 < t)
    (hH : Hstar (t • pack3 v 1) = 0) :
    let q := t • pack3 v 1
    0 < q 2 ∧ (q 2)⁻¹ • proj2 q = v ∧ Hstar q = 0 := by
  intro q; refine ⟨by simpa [q] using ht, ?_, hH⟩
  ext i; fin_cases i <;> simp [q, ← mul_assoc, inv_mul_cancel₀ ht.ne']

/-- **Phase gradient uniqueness via dual Fresnel surface** (`lines 242–250`, `(7)` /
`\label{p18b}`): given `0 < h`, velocity `v = (Tbar x - x) / h`, and injectivity of
`t ↦ H*(t • pack3 v 1)` along a positive ray sheet `t > 0`, any two forward rays `q₁, q₂` solving
`(qᵢ)₂⁻¹ • proj2 qᵢ = v` and `H*(qᵢ) = 0` coincide (`q₁ = q₂`), so the dual formula `(7)`
uniquely determines the transverse phase gradient `∇_x s(x)` at `x`. -/
theorem phaseGradient_unique_of_ray_dual {h : ℝ} (hh : 0 < h)
    {Tbar : Vec2 → Vec2} {Hstar : Vec3 → ℝ} {x : Vec2}
    (hinj : InjOn (fun t : ℝ ↦ Hstar (t • pack3 ((1 / h) • (Tbar x - x)) 1)) (Set.Ioi 0))
    {q₁ q₂ : Vec3} (hq₁_pos : 0 < q₁ 2) (hq₂_pos : 0 < q₂ 2)
    (hq₁_vel : (q₁ 2)⁻¹ • proj2 q₁ = (1 / h) • (Tbar x - x))
    (hq₂_vel : (q₂ 2)⁻¹ • proj2 q₂ = (1 / h) • (Tbar x - x))
    (hq₁_surf : Hstar q₁ = 0) (hq₂_surf : Hstar q₂ = 0)
    {s₁ s₂ : Vec2 → ℝ}
    (hp₁ : gradient s₁ x = proj2 ((inner ℝ q₁ (gradient Hstar q₁))⁻¹ • gradient Hstar q₁))
    (hp₂ : gradient s₂ x = proj2 ((inner ℝ q₂ (gradient Hstar q₂))⁻¹ • gradient Hstar q₂)) :
    q₁ = q₂ ∧ gradient s₁ x = gradient s₂ x ∧
      Tbar x = x + h • ((q₁ 2)⁻¹ • proj2 q₁) := by
  have hq₁_ray : q₁ = (q₁ 2) • pack3 ((1 / h) • (Tbar x - x)) 1 :=
    ray_eq_smul_pack3_of_transverseVel hq₁_pos.ne' hq₁_vel
  have hq₂_ray : q₂ = (q₂ 2) • pack3 ((1 / h) • (Tbar x - x)) 1 :=
    ray_eq_smul_pack3_of_transverseVel hq₂_pos.ne' hq₂_vel
  have ht_eq : q₁ 2 = q₂ 2 := hinj hq₁_pos hq₂_pos (by
    dsimp only; rw [← hq₁_ray, ← hq₂_ray, hq₁_surf, hq₂_surf])
  have hq_eq : q₁ = q₂ := by rw [hq₁_ray, hq₂_ray, ht_eq]
  refine ⟨hq_eq, by rw [hp₁, hp₂, hq_eq], ?_⟩
  rw [hq₁_vel, one_div, smul_smul, mul_inv_cancel₀ hh.ne', one_smul, add_sub_cancel]

/-- On an open connected domain `Ω₁`, any two differentiable phases `s₁, s₂` whose gradients are
determined via `(7)` from the optimal map `Tbar` and `H* = 0` differ at most by a constant. -/
theorem phase_unique_up_to_const_of_ray_dual {h : ℝ} (hh : 0 < h)
    {Ω₁ : Set Vec2} (hΩ₁_open : IsOpen Ω₁) (hΩ₁_conn : IsPreconnected Ω₁)
    {Tbar : Vec2 → Vec2} {Hstar : Vec3 → ℝ}
    (hinj : ∀ x ∈ Ω₁, InjOn (fun t : ℝ ↦ Hstar (t • pack3 ((1 / h) • (Tbar x - x)) 1))
      (Set.Ioi 0))
    {q₁ q₂ : Vec2 → Vec3}
    (hq₁_pos : ∀ x ∈ Ω₁, 0 < q₁ x 2) (hq₂_pos : ∀ x ∈ Ω₁, 0 < q₂ x 2)
    (hq₁_vel : ∀ x ∈ Ω₁, (q₁ x 2)⁻¹ • proj2 (q₁ x) = (1 / h) • (Tbar x - x))
    (hq₂_vel : ∀ x ∈ Ω₁, (q₂ x 2)⁻¹ • proj2 (q₂ x) = (1 / h) • (Tbar x - x))
    (hq₁_surf : ∀ x ∈ Ω₁, Hstar (q₁ x) = 0) (hq₂_surf : ∀ x ∈ Ω₁, Hstar (q₂ x) = 0)
    {s₁ s₂ : Vec2 → ℝ} (hs₁_diff : DifferentiableOn ℝ s₁ Ω₁) (hs₂_diff : DifferentiableOn ℝ s₂ Ω₁)
    (hp₁ : ∀ x ∈ Ω₁, gradient s₁ x =
      proj2 ((inner ℝ (q₁ x) (gradient Hstar (q₁ x)))⁻¹ • gradient Hstar (q₁ x)))
    (hp₂ : ∀ x ∈ Ω₁, gradient s₂ x =
      proj2 ((inner ℝ (q₂ x) (gradient Hstar (q₂ x)))⁻¹ • gradient Hstar (q₂ x))) :
    ∃ c : ℝ, ∀ x ∈ Ω₁, s₁ x = s₂ x + c := by
  have hdiff : DifferentiableOn ℝ (fun x ↦ s₁ x - s₂ x) Ω₁ := hs₁_diff.sub hs₂_diff
  have hfderiv_zero : Ω₁.EqOn (fderiv ℝ (fun x ↦ s₁ x - s₂ x)) 0 := by
    intro x hx
    have hgrad_eq : gradient s₁ x = gradient s₂ x :=
      (phaseGradient_unique_of_ray_dual hh (hinj x hx) (hq₁_pos x hx) (hq₂_pos x hx)
        (hq₁_vel x hx) (hq₂_vel x hx) (hq₁_surf x hx) (hq₂_surf x hx)
        (hp₁ x hx) (hp₂ x hx)).2.1
    have hd₁ : DifferentiableAt ℝ s₁ x := hs₁_diff.differentiableAt (hΩ₁_open.mem_nhds hx)
    have hd₂ : DifferentiableAt ℝ s₂ x := hs₂_diff.differentiableAt (hΩ₁_open.mem_nhds hx)
    have hf : HasFDerivAt (fun y ↦ s₁ y - s₂ y) (fderiv ℝ s₁ x - fderiv ℝ s₂ x) x :=
      hd₁.hasFDerivAt.sub hd₂.hasFDerivAt
    have hgrad_fderiv : fderiv ℝ s₁ x = fderiv ℝ s₂ x := by
      rw [hd₁.hasGradientAt.hasFDerivAt.fderiv, hd₂.hasGradientAt.hasFDerivAt.fderiv, hgrad_eq]
    rw [hf.fderiv, hgrad_fderiv, sub_self]; rfl
  obtain ⟨c, hc⟩ := hΩ₁_open.exists_is_const_of_fderiv_eq_zero hΩ₁_conn hdiff hfderiv_zero
  exact ⟨c, fun x hx ↦ (eq_add_of_sub_eq (hc x hx)).trans (add_comm _ _)⟩

end Homogeneous

end Papers.arxiv_2606_10745
