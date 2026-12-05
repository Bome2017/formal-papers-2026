module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Thomas Beale, "The Lagrange Inversion
   Theorem with Limited Smoothness", arXiv:2606.15329, https://arxiv.org/abs/2606.15329.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.TaylorSeries

import PaperLib.Combinatorics.Analytic.LagrangeInversion
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Complex Analytic Lagrange Inversion Theorem

This module proves the complex analytic Lagrange inversion theorem (paraphrased from Krantz and
Parks in Beale's note), expressing the local inverse $g$ of a holomorphic function $f$ near $a$ with
$f(a) = b$ and $f'(a) \neq 0$ as the power series
$$g(w) = a + \sum_{n=1}^{\infty} \frac{(w - b)^n}{n!} D^{n-1}\bigl[\phi(z)^n\bigr]_{z=a}, \qquad
\phi(z) = \begin{cases} \dfrac{z - a}{f(z) - b}, & z \neq a, \\[4pt] \dfrac{1}{f'(a)}, & z = a,
\end{cases}$$
convergent on an open disk around $b$, together with a concrete specialization to $f(z) = z e^{-z}$
(the Lambert $W$ branch).

## Main declarations

- `Papers.arxiv_2606_15329.Complex.lagrange_inversion_coeff`
- `Papers.arxiv_2606_15329.Complex.lagrange_inversion`
- `Papers.arxiv_2606_15329.Complex.lagrange_inversion_tsum`
- `Papers.arxiv_2606_15329.Complex.lagrange_inversion_lambert_witness`

## Source correspondence

Formalizes the complex analytic Lagrange inversion theorem (`Theorem`, lines 49–57) from
`laginv2.tex` (`arXiv:2606.15329`), together with the series
form and Lambert `W` specialization.
-/

public section

open Filter Metric PowerSeries Set
open scoped Nat Topology

namespace Papers.arxiv_2606_15329

namespace Complex

private theorem coeff_pow_eq_sum_composition {R : Type*} [CommRing R] {q : R⟦X⟧}
    (hq0 : PowerSeries.constantCoeff q = 0) (d n : ℕ) :
    PowerSeries.coeff n (q ^ d) =
      ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = d),
        ∏ i : Fin c.length, PowerSeries.coeff (c.blocksFun i) q := by
  induction d generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp only [pow_zero, PowerSeries.coeff_one, ↓reduceIte]
      have hu : Finset.univ.filter (fun c : Composition 0 ↦ c.length = 0) =
          {⟨[], by simp, by simp⟩} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ Composition.ext (List.eq_nil_of_length_eq_zero h),
          fun h ↦ by subst h; rfl⟩
      rw [hu, Finset.sum_singleton]
      simp
    | succ n =>
      simp only [pow_zero, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
      refine (Finset.sum_eq_zero fun c hc ↦ ?_).symm
      have hs := c.blocks_sum
      rw [List.eq_nil_of_length_eq_zero (Finset.mem_filter.mp hc).2] at hs
      simp at hs
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hterm : ∑ x ∈ Finset.antidiagonal n,
        PowerSeries.coeff x.1 (q ^ d) * PowerSeries.coeff x.2 q =
        ∑ x ∈ (Finset.antidiagonal n).filter (fun x ↦ 0 < x.2),
          PowerSeries.coeff x.1 (q ^ d) * PowerSeries.coeff x.2 q := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_).symm
      have hx0 : x.2 = 0 := by
        simpa only [Finset.mem_filter, hx, true_and, not_lt, Nat.le_zero] using hnot
      rw [hx0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hq0, mul_zero]
    rw [hterm]
    simp_rw [ih, Finset.sum_mul, Finset.sum_sigma']
    refine Finset.sum_bij
      (fun s hs ↦
        { blocks := s.2.blocks ++ [s.1.2]
          blocks_pos := fun {i} hi ↦ by
            rcases List.mem_append.mp hi with h1 | h2
            · exact s.2.blocks_pos h1
            · rw [List.mem_singleton.mp h2]
              exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).2
          blocks_sum := by
            rw [List.sum_append, List.sum_singleton, s.2.blocks_sum]
            exact Finset.mem_antidiagonal.mp
              (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).1 })
      (fun s hs ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (s.2.blocks ++ [s.1.2]).length = d + 1
        rw [List.length_append, List.length_singleton]
        exact congrArg (· + 1) (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        have hb : s₁.2.blocks ++ [s₁.1.2] = s₂.2.blocks ++ [s₂.1.2] :=
          congrArg Composition.blocks heq
        have hb1 : s₁.2.blocks = s₂.2.blocks := List.append_inj_left' hb rfl
        have hs12 : s₁.1.2 = s₂.1.2 := List.singleton_inj.mp (List.append_inj_right' hb rfl)
        have hsum1 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp
          (Finset.mem_sigma.mp hs₁).1).1
        have hsum2 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp
          (Finset.mem_sigma.mp hs₂).1).1
        have hfst : s₁.1 = s₂.1 := Prod.ext (by omega) hs12
        cases s₁
        cases s₂
        dsimp only at hfst hb1
        subst hfst
        exact congrArg _ (Composition.ext hb1)) ?_ ?_
    · intro c hc
      have hlen : c.length = d + 1 := (Finset.mem_filter.mp hc).2
      have hne : c.blocks ≠ [] := fun hnil ↦ by simp [Composition.length, hnil] at hlen
      let a := c.blocks.dropLast
      let b := c.blocks.getLast hne
      have hblocks : c.blocks = a ++ [b] := (List.dropLast_append_getLast hne).symm
      have hasum : a.sum + b = n := by simpa [hblocks, List.sum_append] using c.blocks_sum
      refine ⟨⟨(a.sum, b),
          ⟨a, fun hi ↦ c.blocks_pos (hblocks ▸ List.mem_append_left _ hi), rfl⟩⟩, ?_,
        Composition.ext hblocks.symm⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr hasum,
        c.blocks_pos (List.getLast_mem hne)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hl := congrArg List.length hblocks
      simp only [List.length_append, List.length_singleton] at hl
      change a.length = d
      change c.blocks.length = d + 1 at hlen
      omega
    · intro s _
      have h1 (m : List ℕ) : (∏ i : Fin m.length, PowerSeries.coeff (m.get i) q) =
          (m.map fun k ↦ PowerSeries.coeff k q).prod := by
        rw [← List.prod_ofFn]
        congr 1
        exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      have hprod : (∏ i : Fin (s.2.blocks ++ [s.1.2]).length,
            PowerSeries.coeff ((s.2.blocks ++ [s.1.2]).get i) q) =
          (∏ i : Fin s.2.blocks.length, PowerSeries.coeff (s.2.blocks.get i) q) *
            PowerSeries.coeff s.1.2 q := by
        rw [h1, h1, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      simpa [Composition.blocksFun, Composition.length] using hprod.symm

private theorem hasFPowerSeriesAt_taylorSeries {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ
      fun n ↦ PowerSeries.coeff n (TauCeti.taylorSeries f 0)) 0 := by
  convert hf.hasFPowerSeriesAt using 2
  ext n
  rw [hf.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]

private theorem taylorSeries_comp_zero {g u : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0 = 0) :
    TauCeti.taylorSeries (g ∘ u) 0 =
      (TauCeti.taylorSeries g 0).subst (TauCeti.taylorSeries u 0) := by
  let p := TauCeti.taylorSeries g 0
  let q := TauCeti.taylorSeries u 0
  have hq := hasFPowerSeriesAt_taylorSeries hu
  have hq0 : PowerSeries.constantCoeff q = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hq.coeff_taylorSeries,
      FormalMultilinearSeries.coeff, hq.coeff_zero, hu0]
  have hp : HasFPowerSeriesAt g
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n p) (u 0) :=
    hu0.symm ▸ hasFPowerSeriesAt_taylorSeries hg
  have hcomp := hp.comp hq
  rw [FormalMultilinearSeries.ofScalars_comp_ofScalars] at hcomp
  ext n
  rw [hcomp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]
  change ∑ c : Composition n, PowerSeries.coeff c.length p *
      ∏ i : Fin c.length, PowerSeries.coeff (c.blocksFun i) q = PowerSeries.coeff n (p.subst q)
  rw [PowerSeries.coeff_subst_eq_sum_range p hq0 n,
    ← Finset.sum_fiberwise_of_maps_to (g := fun c : Composition n ↦ c.length)
      (t := Finset.range (n + 1))
      (fun c _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le c.length_le))]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hcongr : ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = d),
      PowerSeries.coeff c.length p * ∏ i : Fin c.length, PowerSeries.coeff (c.blocksFun i) q =
      ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = d),
        PowerSeries.coeff d p * ∏ i : Fin c.length, PowerSeries.coeff (c.blocksFun i) q :=
    Finset.sum_congr rfl fun c hc ↦ congrArg (fun k ↦ PowerSeries.coeff k p * _)
      (Finset.mem_filter.mp hc).2
  rw [hcongr, ← Finset.mul_sum, coeff_pow_eq_sum_composition hq0 d n, smul_eq_mul]

private theorem dslope_inv_eq_ite_c {f : ℂ → ℂ} {a b : ℂ} (hfab : f a = b) (z : ℂ) :
    (dslope f a z)⁻¹ = if z = a then (deriv f a)⁻¹ else (z - a) / (f z - b) := by
  rcases eq_or_ne z a with rfl | hz
  · simp [dslope_same]
  · simp [hz, dslope_of_ne f hz, slope_def_field, hfab, div_eq_mul_inv]

/-- **Complex Lagrange inversion coefficient identity.** If `f` is analytic at `a` with `f a = b`
and `deriv f a ≠ 0`, and `g` is analytic at `b` with `g b = a` and `f (g w) = w` near `b`, then
for every `n : ℕ` the `(n + 1)`-st derivative of `g` at `b` equals the `n`-th derivative of
`(dslope f a ·)⁻¹ ^ (n + 1)` at `a`. -/
theorem lagrange_inversion_coeff {f g : ℂ → ℂ} {a b : ℂ}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g b) (hfab : f a = b) (hgba : g b = a)
    (hf' : deriv f a ≠ 0) (hfg : ∀ᶠ w in 𝓝 b, f (g w) = w) (n : ℕ) :
    iteratedDeriv (n + 1) g b =
      iteratedDeriv n (fun z ↦ (dslope f a z)⁻¹ ^ (n + 1)) a := by
  let F : ℂ → ℂ := fun u ↦ f (a + u) - b
  let G : ℂ → ℂ := fun v ↦ g (b + v) - a
  have hF_an : AnalyticAt ℂ F 0 :=
    ((hf.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp))).sub analyticAt_const
  have hG_an : AnalyticAt ℂ G 0 :=
    ((hg.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp))).sub analyticAt_const
  have hF0 : F 0 = 0 := by simp [F, hfab]
  have hG0 : G 0 = 0 := by simp [G, hgba]
  have hF'_eq : deriv F 0 = deriv f a := by
    change deriv (fun u ↦ f (a + u) - b) 0 = deriv f a
    rw [deriv_sub_const, deriv_comp_const_add, add_zero]
  have hdF_an : AnalyticAt ℂ (dslope F 0) 0 := hF_an.dslope 0
  have hdF0 : dslope F 0 0 ≠ 0 := by
    rw [dslope_same, hF'_eq]
    exact hf'
  let Φ : ℂ → ℂ := fun u ↦ (dslope F 0 u)⁻¹
  have hΦ_an : AnalyticAt ℂ Φ 0 := hdF_an.inv hdF0
  have hdF_ev : ∀ᶠ v in 𝓝 (0 : ℂ), dslope F 0 (G v) ≠ 0 := by
    have hcont : ContinuousAt (fun v ↦ dslope F 0 (G v)) 0 :=
      hdF_an.continuousAt.comp_of_eq hG_an.continuousAt hG0
    exact hcont.eventually_ne (by simpa [hG0] using hdF0)
  have hFG_ev : ∀ᶠ v in 𝓝 (0 : ℂ), F (G v) = v := by
    have hadd_cont : ContinuousAt (fun v : ℂ ↦ b + v) 0 := continuousAt_const.add continuousAt_id
    have hadd : Tendsto (fun v : ℂ ↦ b + v) (𝓝 (0 : ℂ)) (𝓝 b) := by
      simpa only [add_zero] using hadd_cont.tendsto
    have hshift : ∀ᶠ v in 𝓝 (0 : ℂ), f (g (b + v)) = b + v := hadd.eventually hfg
    filter_upwards [hshift] with v hv
    simp only [F, G, add_sub_cancel]
    rw [hv, add_sub_cancel_left]
  have h_imp : ∀ᶠ v in 𝓝 (0 : ℂ), G v = v * Φ (G v) := by
    filter_upwards [hdF_ev, hFG_ev] with v hdv hfgv
    have hmul : G v * dslope F 0 (G v) = v := by
      have hs := sub_smul_dslope F 0 (G v)
      rwa [sub_zero, hF0, sub_zero, smul_eq_mul, hfgv] at hs
    calc
      G v = G v * (dslope F 0 (G v) * Φ (G v)) := by
        simp [Φ, mul_inv_cancel₀ hdv]
      _ = v * Φ (G v) := by rw [← mul_assoc, hmul]
  let φ_ps : ℂ⟦X⟧ := TauCeti.taylorSeries Φ 0
  let g_ps : ℂ⟦X⟧ := TauCeti.taylorSeries G 0
  have hφ_unit : IsUnit (PowerSeries.constantCoeff φ_ps) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hΦ_an.hasFPowerSeriesAt.coeff_taylorSeries,
      FormalMultilinearSeries.coeff_ofScalars, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
      div_one]
    exact isUnit_iff_ne_zero.mpr (by simp [Φ, dslope_same, hF'_eq, hf'])
  have hg0_coeff : PowerSeries.constantCoeff g_ps = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hG_an.hasFPowerSeriesAt.coeff_taylorSeries,
      FormalMultilinearSeries.coeff_ofScalars, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, hG0]
  have hX : TauCeti.taylorSeries (fun v : ℂ ↦ v) 0 = PowerSeries.X := by
    simpa only [sub_zero] using TauCeti.taylorSeries_sub_const (𝕜 := ℂ) (a := (0 : ℂ))
  have hg_lag : g_ps = PowerSeries.lagrangeSeries φ_ps hφ_unit :=
    (PowerSeries.eq_lagrangeSeries_iff φ_ps hφ_unit).mpr ⟨hg0_coeff, by
      calc
        g_ps = TauCeti.taylorSeries ((fun v : ℂ ↦ v) * (Φ ∘ G)) 0 :=
          TauCeti.taylorSeries_congr h_imp
        _ = TauCeti.taylorSeries (fun v : ℂ ↦ v) 0 * TauCeti.taylorSeries (Φ ∘ G) 0 :=
          TauCeti.taylorSeries_mul analyticAt_id ((hG0.symm ▸ hΦ_an).comp hG_an)
        _ = PowerSeries.X * φ_ps.subst g_ps := by
          rw [hX, taylorSeries_comp_zero hΦ_an hG_an hG0]⟩
  have hcoeff := congrArg (PowerSeries.coeff (n + 1)) hg_lag
  rw [PowerSeries.coeff_succ_lagrangeSeries φ_ps hφ_unit n] at hcoeff
  have hG_coeff : PowerSeries.coeff (n + 1) g_ps =
      iteratedDeriv (n + 1) G 0 / ((n + 1)! : ℂ) := by
    rw [hG_an.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]
  have hΦ_pow_an : AnalyticAt ℂ (fun u ↦ Φ u ^ (n + 1)) 0 := hΦ_an.pow (n + 1)
  have hΦ_coeff : PowerSeries.coeff n (φ_ps ^ (n + 1)) =
      iteratedDeriv n (fun u ↦ Φ u ^ (n + 1)) 0 / (n ! : ℂ) := by
    have hpow_eq : (φ_ps ^ (n + 1)) = TauCeti.taylorSeries (fun u ↦ Φ u ^ (n + 1)) 0 :=
      (TauCeti.taylorSeries_pow hΦ_an (n + 1)).symm
    rw [hpow_eq, hΦ_pow_an.hasFPowerSeriesAt.coeff_taylorSeries,
      FormalMultilinearSeries.coeff_ofScalars]
  rw [hG_coeff, hΦ_coeff] at hcoeff
  have h_num : iteratedDeriv (n + 1) G 0 = iteratedDeriv n (fun u ↦ Φ u ^ (n + 1)) 0 := by
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1f : ((n + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    have halg : (algebraMap ℚ ℂ (1 / (n + 1 : ℚ))) = ((n : ℂ) + 1)⁻¹ := by
      simp [one_div]
    rw [halg] at hcoeff
    have hmul := congrArg (· * ((n + 1)! : ℂ)) hcoeff
    rw [div_mul_cancel₀ _ hn1f] at hmul
    rw [hmul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hinv : ((n : ℂ) + 1)⁻¹ * (iteratedDeriv n (fun u ↦ Φ u ^ (n + 1)) 0 / (n ! : ℂ)) *
        (((n : ℂ) + 1) * (n ! : ℂ)) = iteratedDeriv n (fun u ↦ Φ u ^ (n + 1)) 0 := by
      field_simp [hn1, hnf]
    exact hinv
  have hG_deriv : iteratedDeriv (n + 1) G 0 = iteratedDeriv (n + 1) g b := by
    have hgb_cd : ContDiffAt ℂ (n + 1) (fun v ↦ g (b + v)) 0 :=
      (hg.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)).contDiffAt.of_le le_top
    have hsub : G = (fun v ↦ g (b + v)) - fun _ ↦ a := rfl
    rw [hsub, iteratedDeriv_sub hgb_cd contDiffAt_const, iteratedDeriv_const,
      ite_eq_right (Nat.add_one_ne_zero n), sub_zero,
      congrFun (iteratedDeriv_comp_const_add (n + 1) g b) 0, add_zero]
  have hΦ_eq : ∀ u : ℂ, Φ u = (dslope f a (a + u))⁻¹ := by
    intro u
    rcases eq_or_ne u 0 with rfl | hu
    · simp [Φ, dslope_same, hF'_eq]
    · have hau : a + u ≠ a := by simp [hu]
      simp [Φ, dslope_of_ne F hu, dslope_of_ne f hau, slope_def_field, F, hfab]
  have hΦ_deriv : iteratedDeriv n (fun u ↦ Φ u ^ (n + 1)) 0 =
      iteratedDeriv n (fun z ↦ (dslope f a z)⁻¹ ^ (n + 1)) a := by
    simp_rw [hΦ_eq]
    rw [congrFun (iteratedDeriv_comp_const_add n (fun z ↦ (dslope f a z)⁻¹ ^ (n + 1)) a) 0,
      add_zero]
  rw [← hG_deriv, h_num, hΦ_deriv]

/-- **Complex Lagrange inversion theorem.**
Let `f : ℂ → ℂ` be analytic at `a` with `f a = b` and `deriv f a ≠ 0`. Then there exist open
disks `B₁ = Metric.ball a r₁` and `B₂ = Metric.ball b r₂` (`r₁, r₂ > 0`) such that for each
`w ∈ B₂` there exists a unique `z ∈ B₁` solving `f z = w`, and setting `g w = z`, the local
inverse `g` is analytic on `B₂`, `f z ≠ b` on `B₁ \ {a}`, the function
`φ z = if z = a then (deriv f a)⁻¹ else (z - a) / (f z - b)` is analytic on `B₁`, and for every
`w ∈ B₂`, the Lagrange series
`(w - b) ^ (n + 1) / ((n + 1)! : ℂ) * iteratedDeriv n (φ ^ (n + 1)) a`
sums (`HasSum`) to `g w - a`. -/
theorem lagrange_inversion {f : ℂ → ℂ} {a b : ℂ}
    (hf : AnalyticAt ℂ f a) (hfab : f a = b) (hf' : deriv f a ≠ 0) :
    ∃ r₁ > (0 : ℝ), ∃ r₂ > (0 : ℝ), ∃ g : ℂ → ℂ,
      (∀ w ∈ Metric.ball b r₂, ∃! z ∈ Metric.ball a r₁, f z = w) ∧
      (∀ w ∈ Metric.ball b r₂, g w ∈ Metric.ball a r₁ ∧ f (g w) = w) ∧
      AnalyticOnNhd ℂ g (Metric.ball b r₂) ∧
      (∀ z ∈ Metric.ball a r₁, z ≠ a → f z ≠ b) ∧
      AnalyticOnNhd ℂ
        (fun z ↦ if z = a then (deriv f a)⁻¹ else (z - a) / (f z - b))
        (Metric.ball a r₁) ∧
      ∀ w ∈ Metric.ball b r₂,
        HasSum
          (fun n : ℕ ↦
            (w - b) ^ (n + 1) / ((n + 1)! : ℂ) *
              iteratedDeriv n
                (fun z ↦ (if z = a then (deriv f a)⁻¹ else (z - a) / (f z - b)) ^ (n + 1)) a)
          (g w - a) := by
  let L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (.mk0 (deriv f a) hf')
  have hL : fderiv ℂ f a = L := by
    ext
    simp [L, ContinuousLinearEquiv.unitsEquivAut]
  obtain ⟨Θ, hΘ, haΘ, _, hf_an, hsymm_an⟩ :=
    hf.exists_openPartialHomeomorph hL Filter.univ_mem
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp Θ.open_source a haΘ
  have hbΘ : b ∈ Θ.target := hfab ▸ hΘ ▸ Θ.map_source haΘ
  have hsymm_b : Θ.symm b = a := by
    simpa [hΘ, hfab] using Θ.left_inv haΘ
  have hsymm_cont : ContinuousAt Θ.symm b :=
    (hsymm_an b hbΘ).continuousAt
  have hpre : Θ.symm ⁻¹' Metric.ball a r₁ ∈ 𝓝 b :=
    hsymm_cont.preimage_mem_nhds (by simpa [hsymm_b] using Metric.ball_mem_nhds a hr₁)
  obtain ⟨r₂, hr₂, hr₂_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (Θ.open_target.mem_nhds hbΘ) hpre)
  have hg_an : AnalyticOnNhd ℂ Θ.symm (Metric.ball b r₂) :=
    hsymm_an.mono fun w hw ↦ (hr₂_sub hw).1
  have hf_ne_b : ∀ z ∈ Metric.ball a r₁, z ≠ a → f z ≠ b := by
    intro z hz hne hfb
    have hEq : Θ z = Θ a := by simpa [hΘ, hfab] using hfb
    have hinv := congrArg Θ.symm hEq
    rw [Θ.left_inv (hr₁_sub hz), Θ.left_inv haΘ] at hinv
    exact hne hinv
  have hφ_eq : (fun z ↦ if z = a then (deriv f a)⁻¹ else (z - a) / (f z - b)) =
      fun z ↦ (dslope f a z)⁻¹ :=
    funext fun z ↦ (dslope_inv_eq_ite_c hfab z).symm
  have hφ_an : AnalyticOnNhd ℂ
      (fun z ↦ if z = a then (deriv f a)⁻¹ else (z - a) / (f z - b)) (Metric.ball a r₁) := by
    rw [hφ_eq]
    intro z hz
    have hd_an : AnalyticAt ℂ (dslope f a) z := (hf_an z (hr₁_sub hz)).dslope a
    have hd_ne : dslope f a z ≠ 0 := by
      rcases eq_or_ne z a with rfl | hne
      · simpa [dslope_same] using hf'
      · rw [dslope_of_ne f hne, slope_def_field, hfab]
        exact div_ne_zero (sub_ne_zero.mpr (hf_ne_b z hz hne)) (sub_ne_zero.mpr hne)
    exact hd_an.inv hd_ne
  refine ⟨r₁, hr₁, r₂, hr₂, Θ.symm, ?_, ?_, hg_an, hf_ne_b, hφ_an, ?_⟩
  · intro w hw
    refine ⟨Θ.symm w, ⟨(hr₂_sub hw).2, ?_⟩, fun z ⟨hz, hfz⟩ ↦ ?_⟩
    · simpa [hΘ] using Θ.right_inv (hr₂_sub hw).1
    · calc
        z = Θ.symm (Θ z) := (Θ.left_inv (hr₁_sub hz)).symm
        _ = Θ.symm w := by rw [hΘ, hfz]
  · intro w hw
    exact ⟨(hr₂_sub hw).2, by simpa [hΘ] using Θ.right_inv (hr₂_sub hw).1⟩
  · intro w hw
    have hcoeff : ∀ n : ℕ, iteratedDeriv (n + 1) Θ.symm b =
        iteratedDeriv n (fun z ↦ (dslope f a z)⁻¹ ^ (n + 1)) a :=
      lagrange_inversion_coeff hf (hsymm_an b hbΘ) hfab hsymm_b hf'
        (Filter.eventually_of_mem (Θ.open_target.mem_nhds hbΘ) fun u hu ↦ by
          simpa [hΘ] using Θ.right_inv hu)
    have htay := Complex.hasSum_taylorSeries_on_ball hg_an.differentiableOn hw
    have htay_tail := (hasSum_nat_add_iff' 1).mpr htay
    simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
      iteratedDeriv_zero, one_smul, hsymm_b] at htay_tail
    refine htay_tail.congr_fun fun n ↦ ?_
    have hφ_pow : (fun z ↦ (if z = a then (deriv f a)⁻¹ else (z - a) / (f z - b)) ^ (n + 1)) =
        fun z ↦ (dslope f a z)⁻¹ ^ (n + 1) := by
      ext z
      rw [congrFun hφ_eq z]
    simp only [smul_eq_mul]
    rw [hcoeff n, hφ_pow]
    ring

/-- **Complex Lagrange inversion series equality (`tsum` form).** Under the hypotheses of
`Papers.arxiv_2606_15329.Complex.lagrange_inversion`, the local inverse `g` satisfies
`g w = a + ∑' n : ℕ, (w - b) ^ (n + 1) / ((n + 1)! : ℂ) * iteratedDeriv n (fun z ↦ φ z ^ (n + 1)) a`
on the open disk `Metric.ball b r₂`. -/
theorem lagrange_inversion_tsum {f : ℂ → ℂ} {a b : ℂ}
    (hf : AnalyticAt ℂ f a) (hfab : f a = b) (hf' : deriv f a ≠ 0) :
    ∃ r₁ > (0 : ℝ), ∃ r₂ > (0 : ℝ), ∃ g : ℂ → ℂ,
      (∀ w ∈ Metric.ball b r₂, ∃! z ∈ Metric.ball a r₁, f z = w) ∧
      (∀ w ∈ Metric.ball b r₂, g w ∈ Metric.ball a r₁ ∧ f (g w) = w) ∧
      AnalyticOnNhd ℂ g (Metric.ball b r₂) ∧
      ∀ w ∈ Metric.ball b r₂,
        g w = a + ∑' n : ℕ,
          (w - b) ^ (n + 1) / ((n + 1)! : ℂ) *
            iteratedDeriv n
              (fun z ↦ (if z = a then (deriv f a)⁻¹ else (z - a) / (f z - b)) ^ (n + 1))
              a := by
  obtain ⟨r₁, hr₁, r₂, hr₂, g, huniq, hinv, hg_an, _, _, hsum⟩ :=
    lagrange_inversion hf hfab hf'
  exact ⟨r₁, hr₁, r₂, hr₂, g, huniq, hinv, hg_an, fun w hw ↦
    eq_add_of_sub_eq' ((hsum w hw).tsum_eq.symm)⟩

/-- **Lambert $W$ witness for complex Lagrange inversion.** Applying
`Papers.arxiv_2606_15329.Complex.lagrange_inversion` to `f z = z * Complex.exp (-z)` at
`a = 0, b = 0` yields the classical tree-series expansion
`HasSum (fun n : ℕ ↦ w ^ (n + 1) / ((n + 1)! : ℂ) * (n + 1 : ℂ) ^ n) (g w)`
on `Metric.ball 0 r₂`. -/
theorem lagrange_inversion_lambert_witness :
    ∃ r₁ > (0 : ℝ), ∃ r₂ > (0 : ℝ), ∃ g : ℂ → ℂ,
      (∀ w ∈ Metric.ball (0 : ℂ) r₂, g w ∈ Metric.ball (0 : ℂ) r₁ ∧
        g w * Complex.exp (-(g w)) = w) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) r₂,
        HasSum (fun n : ℕ ↦ w ^ (n + 1) / ((n + 1)! : ℂ) * ((n + 1 : ℂ) ^ n)) (g w) := by
  let f : ℂ → ℂ := fun z ↦ z * Complex.exp (-z)
  have hf : AnalyticAt ℂ f 0 := analyticAt_id.mul analyticAt_id.neg.cexp
  have hfab : f 0 = 0 := by simp [f]
  have hd : HasDerivAt f 1 0 := by
    have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (-z)) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).neg.cexp
    simpa [f] using (hasDerivAt_id (0 : ℂ)).fun_mul h1
  have hf' : deriv f 0 ≠ 0 := by simp [hd.deriv]
  obtain ⟨r₁, hr₁, r₂, hr₂, g, _, hinv, _, _, _, hsum⟩ := lagrange_inversion hf hfab hf'
  refine ⟨r₁, hr₁, r₂, hr₂, g, hinv, fun w hw ↦ ?_⟩
  have hφ_eq : (fun z : ℂ ↦ if z = 0 then (deriv f 0)⁻¹ else z / f z) = Complex.exp := by
    ext z
    rcases eq_or_ne z 0 with rfl | hz
    · simp [hd.deriv]
    · simp only [hz, ↓reduceIte, f]
      rw [Complex.exp_neg]
      field_simp
  have hφ_pow : ∀ n : ℕ,
      (fun z : ℂ ↦ (if z = 0 then (deriv f 0)⁻¹ else z / f z) ^ (n + 1)) =
        fun z : ℂ ↦ Complex.exp z ^ (n + 1) :=
    fun n ↦ by ext z; rw [congrFun hφ_eq z]
  have hpow : ∀ n : ℕ,
      iteratedDeriv n (fun z : ℂ ↦ Complex.exp z ^ (n + 1)) 0 = ((n + 1 : ℂ) ^ n) := by
    intro n
    have hexp_pow : (fun z : ℂ ↦ Complex.exp z ^ (n + 1)) =
        fun z : ℂ ↦ Complex.exp (((n + 1 : ℕ) : ℂ) * z) := by
      ext z
      rw [← Complex.exp_nat_mul]
    rw [hexp_pow]
    have hdiff : Differentiable ℂ (Complex.exp : ℂ → ℂ) := Complex.differentiable_exp
    rw [congrFun (iteratedDeriv_comp_const_mul hdiff.contDiff ((n + 1 : ℕ) : ℂ)) 0, mul_zero]
    have hiter : ∀ k : ℕ, iteratedDeriv k Complex.exp 0 = 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [iteratedDeriv_succ', Complex.deriv_exp]; exact ih
    rw [hiter n, mul_one, Nat.cast_add, Nat.cast_one]
  have hs := hsum w hw
  simp only [sub_zero] at hs
  simp only [hφ_pow, hpow] at hs
  exact hs

end Complex

end Papers.arxiv_2606_15329
