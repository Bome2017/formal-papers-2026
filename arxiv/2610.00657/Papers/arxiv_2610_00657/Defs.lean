module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumadhu Rubaiyat, Jorge I. Poveda,
   "Fixed-Time ISS for Interconnected Discrete-Time Systems, Part I: Extinction-Based Lyapunov
   Functions", arXiv:2610.00657, https://arxiv.org/abs/2610.00657. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Dynamics.HybridSystem.Stability
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions for Extinction-Based Fixed-Time ISS

This module defines the comparison-function classes, fixed-time extinction dissipation operators,
discrete-time trajectories, fixed-time input-to-state stability (FxT-ISS), and extinction-based
FxT-ISS Lyapunov functions, building on the canonical upstream classes `ODE.IsClassK`,
`ODE.IsClassKInf`, `Dynamics.invClassKInf`, and `Dynamics.HybridInclusion.IsPosDefScalar`.

## Main declarations

- `IsClassKLFxT`: discrete-time generalized class $\mathcal{KL}_{\mathrm{FxT}}$ comparison
  functions with uniform finite extinction horizon.
- `posPartGap`, `monotoneEnvelope`: the gap function $g(r) = [r - \psi(r)]_+$ and its monotone
  envelope $h_\psi(s) = \max_{0 \le r \le s} g(r)$.
- `MemFxTExtinction`, `HasFxTExtinction`: the fixed-time extinction classes
  $\mathcal{E}_{\mathrm{FxT}}^M$ and $\bigcup_{M \ge 1} \mathcal{E}_{\mathrm{FxT}}^M$.
- `discreteTraj`, `inputSupNorm`: trajectories of $x^+ = g(x, u)$ and finite-window input
  sup-norms $|u|_{[0, j-1], \infty}$.
- `IsFxTISS`, `IsFxTISSLyapunov`: fixed-time input-to-state stability and extinction-based
  FxT-ISS Lyapunov functions relative to a closed set.
- `exists_isClassKInf_ge`, `continuousOn_sSup_Icc_param`: comparison-function domination and
  parametric compact-maximum continuity lemmas.

## Source correspondence

Formalizes `arXiv:2610.00657` (`ACC2026.tex`):
- Section II.A (Notation): `IsClassKLFxT`, `ODE.IsClassK`, `ODE.IsClassKInf`,
  `Dynamics.HybridInclusion.IsPosDefScalar`.
- Section II.B, Definition 1: `posPartGap`, `monotoneEnvelope`,
  `MemFxTExtinction`, `HasFxTExtinction`.
- Section III:
  `discreteTraj`, `inputSupNorm`, `IsFxTISS`.
- Section III.A, Definition 3:
  `IsFxTISSLyapunov`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2610_00657

/-! ## Elementary Scalar Identities and Comparison-Function Closures -/

/-- Algebraic identity $s - \min(\psi, s) = [s - \psi]_+$ for real scalars. -/
theorem sub_min_eq_posPart (s ψ : ℝ) : s - min ψ s = max (s - ψ) 0 := by
  rcases le_total ψ s with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
  · rw [min_eq_right h, sub_self, max_eq_right (sub_nonpos.mpr h)]

/-- Pointwise maximum of two class-$\mathcal{K}$ functions belongs to class $\mathcal{K}$. -/
theorem isClassK_max {γ₁ γ₂ : ℝ → ℝ} (h₁ : ODE.IsClassK γ₁) (h₂ : ODE.IsClassK γ₂) :
    ODE.IsClassK (fun r ↦ max (γ₁ r) (γ₂ r)) := by
  refine ⟨h₁.continuousOn.sup h₂.continuousOn, by simp [h₁.map_zero, h₂.map_zero], ?_⟩
  intro a ha b hb hab
  exact max_lt_max (h₁.strictMonoOn ha hb hab) (h₂.strictMonoOn ha hb hab)

/-- Pointwise minimum of two class-$\mathcal{K}$ functions belongs to class $\mathcal{K}$. -/
theorem isClassK_min {γ₁ γ₂ : ℝ → ℝ} (h₁ : ODE.IsClassK γ₁) (h₂ : ODE.IsClassK γ₂) :
    ODE.IsClassK (fun r ↦ min (γ₁ r) (γ₂ r)) := by
  refine ⟨h₁.continuousOn.inf h₂.continuousOn, by simp [h₁.map_zero, h₂.map_zero], ?_⟩
  intro a ha b hb hab
  exact min_lt_min (h₁.strictMonoOn ha hb hab) (h₂.strictMonoOn ha hb hab)

/-- Pointwise maximum of two class-$\mathcal{K}_\infty$ functions belongs to
class $\mathcal{K}_\infty$. -/
theorem isClassKInf_max {γ₁ γ₂ : ℝ → ℝ} (h₁ : ODE.IsClassKInf γ₁) (h₂ : ODE.IsClassKInf γ₂) :
    ODE.IsClassKInf (fun r ↦ max (γ₁ r) (γ₂ r)) := by
  refine ⟨isClassK_max h₁.isClassK h₂.isClassK, Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_⟩
  obtain ⟨R, hR⟩ := Filter.tendsto_atTop_atTop.mp h₁.tendsto_atTop b
  exact ⟨R, fun r hr ↦ (hR r hr).trans (le_max_left _ _)⟩

/-- Pointwise minimum of two class-$\mathcal{K}_\infty$ functions belongs to
class $\mathcal{K}_\infty$. -/
theorem isClassKInf_min {γ₁ γ₂ : ℝ → ℝ} (h₁ : ODE.IsClassKInf γ₁) (h₂ : ODE.IsClassKInf γ₂) :
    ODE.IsClassKInf (fun r ↦ min (γ₁ r) (γ₂ r)) := by
  refine ⟨isClassK_min h₁.isClassK h₂.isClassK, Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_⟩
  obtain ⟨R₁, hR₁⟩ := Filter.tendsto_atTop_atTop.mp h₁.tendsto_atTop b
  obtain ⟨R₂, hR₂⟩ := Filter.tendsto_atTop_atTop.mp h₂.tendsto_atTop b
  exact ⟨max R₁ R₂, fun r hr ↦
    le_min (hR₁ r ((le_max_left _ _).trans hr)) (hR₂ r ((le_max_right _ _).trans hr))⟩

/-- Every nonnegative, nondecreasing function $f$ on $[0, \infty)$ with $\lim_{r \to 0^+} f(r) = 0$
is dominated on $[0, \infty)$ by a class-$\mathcal{K}_\infty$ function. -/
theorem exists_isClassKInf_ge {f : ℝ → ℝ} (hf_nonneg : ∀ r, 0 ≤ r → 0 ≤ f r)
    (hf_mono : MonotoneOn f (Ici 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ∃ α : ℝ → ℝ, ODE.IsClassKInf α ∧ ∀ r, 0 ≤ r → f r ≤ α r := by
  let F : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, f u
  let α : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else (F (2 * r) - F r) / r + r
  have hα0 : α 0 = 0 := by simp [α]
  have hα_pos : ∀ {r : ℝ}, 0 < r → α r = (F (2 * r) - F r) / r + r := fun hr ↦ by
    simp [α, not_le.mpr hr]
  have hint : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable f MeasureTheory.volume a b :=
    fun ha hab ↦ (hf_mono.mono fun _ hx ↦ ha.trans (uIcc_of_le hab ▸ hx).1).intervalIntegrable
  have hF_sub : ∀ {r : ℝ}, 0 < r → F (2 * r) - F r = ∫ u in r..(2 * r), f u := fun hr ↦
    sub_eq_iff_eq_add'.mpr ((intervalIntegral.integral_add_adjacent_intervals
      (hint le_rfl hr.le) (hint hr.le (by linarith))).symm)
  have hα_eq_avg : ∀ {r : ℝ}, 0 < r →
      (F (2 * r) - F r) / r = ∫ s in (0 : ℝ)..1, f ((1 + s) * r) := fun {r} hr ↦ by
    rw [hF_sub hr, div_eq_inv_mul]
    have hcomp := intervalIntegral.integral_comp_mul_right f hr.ne' (a := (1 : ℝ)) (b := 2)
    have hadd := intervalIntegral.integral_comp_add_left
      (fun x ↦ f (x * r)) (1 : ℝ) (a := 0) (b := 1)
    simp only [one_mul, smul_eq_mul, add_zero] at hcomp hadd
    norm_num at hadd
    rw [← hcomp, ← hadd]
  have hF_cont : ContinuousOn F (Ici 0) := fun x₀ hx₀ ↦ by
    have h0x : (0 : ℝ) ≤ x₀ + 1 := by change (0 : ℝ) ≤ x₀ at hx₀; linarith
    have hint_uIcc : MeasureTheory.IntegrableOn f (uIcc 0 (x₀ + 1)) MeasureTheory.volume :=
      (hf_mono.mono fun _ hx ↦ le_rfl.trans (uIcc_of_le h0x ▸ hx).1).integrableOn_isCompact
        isCompact_uIcc
    have hcont : ContinuousOn F (Icc 0 (x₀ + 1)) := by
      simpa [uIcc_of_le h0x] using intervalIntegral.continuousOn_primitive_interval hint_uIcc
    have hmem : Icc 0 (x₀ + 1) ∈ 𝓝[Ici 0] x₀ :=
      mem_nhdsWithin.mpr ⟨Iio (x₀ + 1), isOpen_Iio, by change x₀ < x₀ + 1; linarith,
        fun _ hy ↦ ⟨hy.2, (mem_Iio.mp hy.1).le⟩⟩
    exact (hcont x₀ ⟨hx₀, by linarith⟩).mono_of_mem_nhdsWithin hmem
  have hα_pos_bounds : ∀ {r : ℝ}, 0 < r → f r ≤ (F (2 * r) - F r) / r ∧
      (F (2 * r) - F r) / r ≤ f (2 * r) := fun {r} hr ↦ by
    rw [hF_sub hr, le_div_iff₀ hr, div_le_iff₀ hr]
    have hi : IntervalIntegrable f MeasureTheory.volume r (2 * r) := hint hr.le (by linarith)
    constructor
    · calc f r * r = ∫ _ in r..(2 * r), f r := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ u in r..(2 * r), f u := intervalIntegral.integral_mono_on (by linarith)
            intervalIntegrable_const hi fun _ hu ↦ hf_mono hr.le (hr.le.trans hu.1) hu.1
    · calc ∫ u in r..(2 * r), f u ≤ ∫ _ in r..(2 * r), f (2 * r) :=
            intervalIntegral.integral_mono_on (by linarith) hi intervalIntegrable_const
              fun _ hu ↦ hf_mono (hr.le.trans hu.1) (by change 0 ≤ 2 * r; linarith) hu.2
        _ = f (2 * r) * r := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hα_strict : StrictMonoOn α (Ici 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
    · have hnonneg := (hf_nonneg r₂ hlt.le).trans (hα_pos_bounds hlt).1
      rw [hα0, hα_pos hlt]
      linarith
    · have hr₂_pos : 0 < r₂ := hr₁_pos.trans hlt
      rw [hα_pos hr₁_pos, hα_pos hr₂_pos, hα_eq_avg hr₁_pos, hα_eq_avg hr₂_pos]
      have hmono : ∀ r ≥ (0 : ℝ), MonotoneOn (fun s ↦ f ((1 + s) * r)) (uIcc 0 1) :=
        fun r hr a ha b hb hab ↦ by
          rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ha hb
          exact hf_mono (by change 0 ≤ _; nlinarith [ha.1])
            (by change 0 ≤ _; nlinarith [hb.1]) (by nlinarith)
      have hle_int := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
        (hmono r₁ hr₁_pos.le).intervalIntegrable (hmono r₂ hr₂_pos.le).intervalIntegrable
        fun _ hs ↦ hf_mono (by change 0 ≤ _; nlinarith [hs.1])
          (by change 0 ≤ _; nlinarith [hs.1]) (by nlinarith [hs.1])
      linarith
  have hα_cont : ContinuousOn α (Ici 0) := fun r₀ hr₀ ↦ by
    rcases eq_or_lt_of_le hr₀ with rfl | hr₀_pos
    · rw [ContinuousWithinAt, hα0]
      have h20 : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_const_mul (2 : ℝ)).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      have h2 : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h20
          (eventually_nhdsWithin_of_forall fun _ hr ↦ by
            change 0 < 2 * _; linarith [mem_Ioi.mp hr])
      have hf2 : Tendsto (fun r ↦ f (2 * r) + r) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hf_zero.comp h2).add (tendsto_id.mono_left nhdsWithin_le_nhds)
      have hlim_pos : Tendsto α (𝓝[>] 0) (𝓝 0) := squeeze_zero'
        (eventually_nhdsWithin_of_forall fun r hr ↦ by
          have hr0 : 0 < r := mem_Ioi.mp hr
          rw [hα_pos hr0]; linarith [(hf_nonneg r hr0.le).trans (hα_pos_bounds hr0).1])
        (eventually_nhdsWithin_of_forall fun r hr ↦ by
          have hr0 : 0 < r := mem_Ioi.mp hr
          rw [hα_pos hr0]; linarith [(hα_pos_bounds hr0).2]) hf2
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim_pos ⊢
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := hlim_pos ε hε
      refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simpa [hα0] using hε
      · exact hball hr_pos hdist
    · have hnbhd : Ioi 0 ∈ 𝓝[Ici 0] r₀ := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr₀_pos)
      have hF2 : ContinuousWithinAt (fun r ↦ F (2 * r)) (Ioi 0) r₀ :=
        (hF_cont (2 * r₀) (by change 0 ≤ 2 * r₀; linarith)).comp
          (continuous_const_mul 2).continuousWithinAt
          fun _ hx ↦ by change 0 ≤ 2 * _; linarith [mem_Ioi.mp hx]
      have hcont_pos : ContinuousWithinAt (fun r ↦ (F (2 * r) - F r) / r + r) (Ioi 0) r₀ :=
        ((hF2.sub ((hF_cont r₀ hr₀).mono Ioi_subset_Ici_self)).div
          continuousWithinAt_id hr₀_pos.ne').add continuousWithinAt_id
      have heq : α =ᶠ[𝓝[Ici 0] r₀] fun r ↦ (F (2 * r) - F r) / r + r :=
        Filter.mem_of_superset hnbhd fun r hr ↦ hα_pos (mem_Ioi.mp hr)
      exact (hcont_pos.mono_of_mem_nhdsWithin hnbhd).congr_of_eventuallyEq heq (hα_pos hr₀_pos)
  have hα_top : Tendsto α atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ ⟨max M 1, fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans hr)
    have hnonneg : 0 ≤ (F (2 * r) - F r) / r :=
      (hf_nonneg r hr_pos.le).trans (hα_pos_bounds hr_pos).1
    rw [hα_pos hr_pos]
    linarith [le_max_left M 1]⟩
  refine ⟨α, ⟨⟨hα_cont, hα0, hα_strict⟩, hα_top⟩, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [hα0]
    by_contra hlt
    have hf0 : 0 < f 0 := not_le.mp hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf_zero (f 0 / 2) (half_pos hf0)
    have hmem : δ / 2 ∈ Ioi (0 : ℝ) := half_pos hδ
    have hdist : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hmem]; linarith
    have hval := hball hmem hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nonneg _ hmem.le)] at hval
    have hle : f 0 ≤ f (δ / 2) := hf_mono le_rfl hmem.le hmem.le
    linarith
  · rw [hα_pos hr_pos]
    linarith [(hα_pos_bounds hr_pos).1]

/-- Continuity on $[0, \infty)$ of the parametric maximum $r \mapsto \sup_{t \in [0, B]} F(t, r)$
for a jointly continuous function $F$ on $[0, B] \times [0, \infty)$. -/
theorem continuousOn_sSup_Icc_param {B : ℝ} (hB : 0 ≤ B) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc 0 B ×ˢ Ici 0)) :
    ContinuousOn (fun r ↦ sSup ((fun t ↦ F t r) '' Icc 0 B)) (Ici 0) := by
  have hne : (Icc (0 : ℝ) B).Nonempty := ⟨0, le_rfl, hB⟩
  intro r₀ hr₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hK : IsCompact (Icc (0 : ℝ) B ×ˢ Icc (0 : ℝ) (r₀ + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  have hF_sub : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) B ×ˢ Icc (0 : ℝ) (r₀ + 1)) :=
    hF.mono (Set.prod_mono_right fun _ hx ↦ hx.1)
  have huc := hK.uniformContinuousOn_of_continuous hF_sub
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_prop⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun r hr hdist ↦ ?_⟩
  have hdist_δ : dist r r₀ < δ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist_1 : dist r r₀ < 1 := lt_of_lt_of_le hdist (min_le_right _ _)
  have hr_le : r ≤ r₀ + 1 := by
    rw [Real.dist_eq, abs_lt] at hdist_1; linarith
  have hbdd : ∀ s ∈ Icc (0 : ℝ) (r₀ + 1), BddAbove ((fun t ↦ F t s) '' Icc 0 B) := fun s hs ↦ by
    have hcont_t : ContinuousOn (fun t ↦ F t s) (Icc 0 B) :=
      hF_sub.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hs⟩
    exact (isCompact_Icc.image_of_continuousOn hcont_t).bddAbove
  have hpoint : ∀ t ∈ Icc (0 : ℝ) B, |F t r - F t r₀| < ε / 2 := fun t ht ↦ by
    have hp := hδ_prop (t, r) ⟨ht, ⟨hr, hr_le⟩⟩ (t, r₀) ⟨ht, ⟨hr₀, by linarith⟩⟩
    have hd : dist (t, r) (t, r₀) < δ := by
      simpa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hdist_δ
    simpa [Function.uncurry, Real.dist_eq] using hp hd
  have hle₁ : sSup ((fun t ↦ F t r) '' Icc 0 B) ≤
      sSup ((fun t ↦ F t r₀) '' Icc 0 B) + ε / 2 := by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have h1 := (abs_lt.mp (hpoint t ht)).2
    have h2 : F t r₀ ≤ sSup ((fun t ↦ F t r₀) '' Icc 0 B) :=
      le_csSup (hbdd r₀ ⟨hr₀, by linarith⟩) ⟨t, ht, rfl⟩
    linarith
  have hle₂ : sSup ((fun t ↦ F t r₀) '' Icc 0 B) ≤
      sSup ((fun t ↦ F t r) '' Icc 0 B) + ε / 2 := by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have h1 := (abs_lt.mp (hpoint t ht)).1
    have h2 : F t r ≤ sSup ((fun t ↦ F t r) '' Icc 0 B) :=
      le_csSup (hbdd r ⟨hr, hr_le⟩) ⟨t, ht, rfl⟩
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ## Class $\mathcal{KL}_{\mathrm{FxT}}$ Functions -/

/-- Generalized discrete-time class $\mathcal{KL}_{\mathrm{FxT}}$ function: there exists a uniform
extinction horizon $M \ge 1$ such that $\beta(\cdot, k)$ is continuous, nondecreasing, and vanishes
at zero for all $k$, belongs to class $\mathcal{K}$ for $k < M$, is nonincreasing in $k$, and
vanishes identically for $k \ge M$. -/
def IsClassKLFxT (β : ℝ → ℕ → ℝ) : Prop :=
  ∃ M : ℕ, 1 ≤ M ∧
    (∀ k : ℕ, ContinuousOn (fun r ↦ β r k) (Ici 0) ∧
      MonotoneOn (fun r ↦ β r k) (Ici 0) ∧ β 0 k = 0) ∧
    (∀ k : ℕ, k < M → ODE.IsClassK (fun r ↦ β r k)) ∧
    (∀ r : ℝ, 0 ≤ r → Antitone (fun k : ℕ ↦ β r k)) ∧
    (∀ r : ℝ, 0 ≤ r → ∀ k : ℕ, M ≤ k → β r k = 0)

theorem isClassKLFxT_def (β : ℝ → ℕ → ℝ) :
    IsClassKLFxT β =
      (∃ M : ℕ, 1 ≤ M ∧
        (∀ k : ℕ, ContinuousOn (fun r ↦ β r k) (Ici 0) ∧
          MonotoneOn (fun r ↦ β r k) (Ici 0) ∧ β 0 k = 0) ∧
        (∀ k : ℕ, k < M → ODE.IsClassK (fun r ↦ β r k)) ∧
        (∀ r : ℝ, 0 ≤ r → Antitone (fun k : ℕ ↦ β r k)) ∧
        (∀ r : ℝ, 0 ≤ r → ∀ k : ℕ, M ≤ k → β r k = 0)) := by
  rfl

@[simp]
theorem isClassKLFxT_iff {β : ℝ → ℕ → ℝ} :
    IsClassKLFxT β ↔
      ∃ M : ℕ, 1 ≤ M ∧
        (∀ k : ℕ, ContinuousOn (fun r ↦ β r k) (Ici 0) ∧
          MonotoneOn (fun r ↦ β r k) (Ici 0) ∧ β 0 k = 0) ∧
        (∀ k : ℕ, k < M → ODE.IsClassK (fun r ↦ β r k)) ∧
        (∀ r : ℝ, 0 ≤ r → Antitone (fun k : ℕ ↦ β r k)) ∧
        (∀ r : ℝ, 0 ≤ r → ∀ k : ℕ, M ≤ k → β r k = 0) := by
  rfl

/-- Positive outer and inner scaling preserves class $\mathcal{KL}_{\mathrm{FxT}}$. -/
theorem IsClassKLFxT.scale {β : ℝ → ℕ → ℝ} (hβ : IsClassKLFxT β) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IsClassKLFxT (fun r k ↦ c₁ * β (c₂ * r) k) := by
  obtain ⟨M, hM, hreg, hK, hanti, hzero⟩ := hβ
  refine ⟨M, hM, fun k ↦ ?_, fun k hk ↦ ?_, fun r hr j₁ j₂ hj ↦ ?_, fun r hr k hk ↦ ?_⟩
  · have hmul : ContinuousOn (fun r : ℝ ↦ c₂ * r) (Ici 0) :=
      continuousOn_const.mul continuousOn_id
    have hmap : MapsTo (fun r : ℝ ↦ c₂ * r) (Ici 0) (Ici 0) := fun r hr ↦
      mul_nonneg hc₂.le hr
    refine ⟨continuousOn_const.mul ((hreg k).1.comp hmul hmap), ?_, by simp [(hreg k).2.2]⟩
    intro a ha b hb hab
    exact mul_le_mul_of_nonneg_left
      ((hreg k).2.1 (mul_nonneg hc₂.le ha) (mul_nonneg hc₂.le hb)
        (mul_le_mul_of_nonneg_left hab hc₂.le)) hc₁.le
  · have hcomp := (hK k hk).comp (ODE.isClassK_mul_left hc₂)
    simpa [Function.comp_def] using hcomp.const_mul hc₁
  · exact mul_le_mul_of_nonneg_left (hanti (c₂ * r) (mul_nonneg hc₂.le hr) hj) hc₁.le
  · dsimp only
    rw [hzero (c₂ * r) (mul_nonneg hc₂.le hr) k hk, mul_zero]

/-! ## Gap Function, Monotone Envelope, and Fixed-Time Extinction Class -/

/-- The nonnegative excess gap $g(r) = [r - \psi(r)]_+ = \max(r - \psi(r), 0)$. -/
def posPartGap (ψ : ℝ → ℝ) (r : ℝ) : ℝ := max (r - ψ r) 0

theorem posPartGap_def (ψ : ℝ → ℝ) (r : ℝ) : posPartGap ψ r = max (r - ψ r) 0 := by rfl

@[simp]
theorem posPartGap_apply (ψ : ℝ → ℝ) (r : ℝ) : posPartGap ψ r = max (r - ψ r) 0 := by rfl

theorem posPartGap_nonneg (ψ : ℝ → ℝ) (r : ℝ) : 0 ≤ posPartGap ψ r := le_max_right _ _

theorem posPartGap_zero {ψ : ℝ → ℝ} (h0 : ψ 0 = 0) : posPartGap ψ 0 = 0 := by
  simp [posPartGap, h0]

theorem posPartGap_continuousOn {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Ici 0)) :
    ContinuousOn (posPartGap ψ) (Ici 0) :=
  (continuousOn_id.sub hψ).sup continuousOn_const

theorem posPartGap_lt_self {ψ : ℝ → ℝ} (hψ : Dynamics.HybridInclusion.IsPosDefScalar ψ)
    {r : ℝ} (hr : 0 < r) : posPartGap ψ r < r := by
  have hpos : 0 < ψ r := hψ.2.2 r hr
  exact max_lt (by linarith) hr

/-- The monotone envelope $h_\psi(s) = \max_{0 \le r \le s} [r - \psi(r)]_+$ on $[0, \infty)$,
extended by $0$ on $(-\infty, 0)$. -/
noncomputable def monotoneEnvelope (ψ : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 0 ≤ s then sSup ((posPartGap ψ) '' Icc 0 s) else 0

theorem monotoneEnvelope_def (ψ : ℝ → ℝ) (s : ℝ) :
    monotoneEnvelope ψ s = if 0 ≤ s then sSup ((posPartGap ψ) '' Icc 0 s) else 0 := by rfl

theorem monotoneEnvelope_of_nonneg (ψ : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    monotoneEnvelope ψ s = sSup ((posPartGap ψ) '' Icc 0 s) := by
  simp [monotoneEnvelope, hs]

theorem monotoneEnvelope_of_neg (ψ : ℝ → ℝ) {s : ℝ} (hs : s < 0) :
    monotoneEnvelope ψ s = 0 := by
  simp [monotoneEnvelope, not_le.mpr hs]

theorem monotoneEnvelope_zero {ψ : ℝ → ℝ} (h0 : ψ 0 = 0) : monotoneEnvelope ψ 0 = 0 := by
  rw [monotoneEnvelope_of_nonneg _ le_rfl]
  simp [Icc_self, h0]

theorem bddAbove_posPartGap_Icc {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Ici 0)) (s : ℝ) :
    BddAbove ((posPartGap ψ) '' Icc 0 s) := by
  have hcont : ContinuousOn (posPartGap ψ) (Icc 0 s) :=
    (posPartGap_continuousOn hψ).mono Icc_subset_Ici_self
  exact (isCompact_Icc.image_of_continuousOn hcont).bddAbove

theorem posPartGap_le_monotoneEnvelope {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Ici 0))
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    posPartGap ψ r ≤ monotoneEnvelope ψ s := by
  have hs : 0 ≤ s := hr.trans hrs
  rw [monotoneEnvelope_of_nonneg _ hs]
  exact le_csSup (bddAbove_posPartGap_Icc hψ s) ⟨r, ⟨hr, hrs⟩, rfl⟩

theorem monotoneEnvelope_nonneg {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Ici 0)) (s : ℝ) :
    0 ≤ monotoneEnvelope ψ s := by
  by_cases hs : 0 ≤ s
  · exact (posPartGap_nonneg ψ 0).trans (posPartGap_le_monotoneEnvelope hψ le_rfl hs)
  · rw [monotoneEnvelope_of_neg _ (not_le.mp hs)]

theorem monotoneEnvelope_le_of_forall_le {ψ : ℝ → ℝ} {s M : ℝ} (hs : 0 ≤ s)
    (hM : ∀ r ∈ Icc 0 s, posPartGap ψ r ≤ M) :
    monotoneEnvelope ψ s ≤ M := by
  rw [monotoneEnvelope_of_nonneg _ hs]
  refine csSup_le ⟨posPartGap ψ 0, ⟨0, ⟨le_rfl, hs⟩, rfl⟩⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  exact hM r hr

theorem exists_eq_monotoneEnvelope {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Ici 0))
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ r ∈ Icc 0 s, posPartGap ψ r = monotoneEnvelope ψ s := by
  have hne : (Icc (0 : ℝ) s).Nonempty := ⟨0, le_rfl, hs⟩
  have hcont : ContinuousOn (posPartGap ψ) (Icc 0 s) :=
    (posPartGap_continuousOn hψ).mono Icc_subset_Ici_self
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  refine ⟨r, hr, le_antisymm (posPartGap_le_monotoneEnvelope hψ hr.1 hr.2) ?_⟩
  exact monotoneEnvelope_le_of_forall_le hs fun t ht ↦ hmax ht

theorem monotoneEnvelope_monotoneOn {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Ici 0)) :
    MonotoneOn (monotoneEnvelope ψ) (Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hle
  exact monotoneEnvelope_le_of_forall_le hs₁ fun r hr ↦
    posPartGap_le_monotoneEnvelope hψ hr.1 (hr.2.trans hle)

theorem monotoneEnvelope_continuousOn {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Ici 0)) :
    ContinuousOn (monotoneEnvelope ψ) (Ici 0) := by
  intro s₀ hs₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hg := posPartGap_continuousOn hψ s₀ hs₀
  rw [Metric.continuousWithinAt_iff] at hg
  obtain ⟨δ, hδ, hball⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  rcases le_total s₀ s with hle | hle
  · have h1 : monotoneEnvelope ψ s₀ ≤ monotoneEnvelope ψ s :=
      monotoneEnvelope_monotoneOn hψ hs₀ hs hle
    have h2 : monotoneEnvelope ψ s ≤ monotoneEnvelope ψ s₀ + ε / 2 := by
      refine monotoneEnvelope_le_of_forall_le hs fun r hr ↦ ?_
      rcases le_total r s₀ with hrs | hrs
      · exact (posPartGap_le_monotoneEnvelope hψ hr.1 hrs).trans (by linarith)
      · have hr_dist : dist r s₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrs)]
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
          linarith [hr.2]
        have hg_lt := hball hr.1 hr_dist
        rw [Real.dist_eq, abs_lt] at hg_lt
        have hg0 := posPartGap_le_monotoneEnvelope hψ hs₀ le_rfl
        linarith
    constructor <;> linarith
  · have h1 : monotoneEnvelope ψ s ≤ monotoneEnvelope ψ s₀ :=
      monotoneEnvelope_monotoneOn hψ hs hs₀ hle
    have h2 : monotoneEnvelope ψ s₀ ≤ monotoneEnvelope ψ s + ε := by
      have hgs_lt := hball hs hdist
      rw [Real.dist_eq, abs_lt] at hgs_lt
      have hgs_le := posPartGap_le_monotoneEnvelope hψ hs le_rfl
      refine monotoneEnvelope_le_of_forall_le hs₀ fun r hr ↦ ?_
      rcases le_total r s with hrs | hrs
      · exact (posPartGap_le_monotoneEnvelope hψ hr.1 hrs).trans (by linarith)
      · have hr_dist : dist r s₀ < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2)]
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)] at hdist
          linarith
        have hgr_lt := hball hr.1 hr_dist
        rw [Real.dist_eq, abs_lt] at hgr_lt
        linarith
    have h2' : monotoneEnvelope ψ s₀ < monotoneEnvelope ψ s + ε := by
      obtain ⟨r, hr, hreq⟩ := exists_eq_monotoneEnvelope hψ hs₀
      rw [← hreq]
      rcases le_total r s with hrs | hrs
      · exact lt_of_le_of_lt (posPartGap_le_monotoneEnvelope hψ hr.1 hrs) (by linarith)
      · have hgs_lt := hball hs hdist
        rw [Real.dist_eq, abs_lt] at hgs_lt
        have hgs_le := posPartGap_le_monotoneEnvelope hψ hs le_rfl
        have hr_dist : dist r s₀ < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2)]
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)] at hdist
          linarith
        have hgr_lt := hball hr.1 hr_dist
        rw [Real.dist_eq, abs_lt] at hgr_lt
        linarith
    constructor <;> linarith

theorem monotoneEnvelope_lt_self {ψ : ℝ → ℝ}
    (hψ : Dynamics.HybridInclusion.IsPosDefScalar ψ) {s : ℝ} (hs : 0 < s) :
    monotoneEnvelope ψ s < s := by
  obtain ⟨r, hr, hreq⟩ := exists_eq_monotoneEnvelope hψ.1 hs.le
  rw [← hreq]
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · rwa [posPartGap_zero hψ.2.1]
  · exact (posPartGap_lt_self hψ hr_pos).trans_le hr.2

theorem monotoneEnvelope_eq_posPartGap_of_monotoneOn {ψ : ℝ → ℝ}
    (hmono : MonotoneOn (posPartGap ψ) (Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    monotoneEnvelope ψ s = posPartGap ψ s := by
  refine le_antisymm (monotoneEnvelope_le_of_forall_le hs fun r hr ↦ hmono hr.1 hs hr.2) ?_
  rw [monotoneEnvelope_of_nonneg _ hs]
  refine le_csSup ?_ ⟨s, ⟨hs, le_rfl⟩, rfl⟩
  exact ⟨posPartGap ψ s, by rintro _ ⟨r, hr, rfl⟩; exact hmono hr.1 hs hr.2⟩

theorem iterate_monotoneEnvelope_nonneg {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Ici 0))
    (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ (monotoneEnvelope ψ)^[k] s := by
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact monotoneEnvelope_nonneg hψ _

theorem iterate_monotoneEnvelope_zero {ψ : ℝ → ℝ} (h0 : ψ 0 = 0) (k : ℕ) :
    (monotoneEnvelope ψ)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, monotoneEnvelope_zero h0]

theorem iterate_monotoneEnvelope_monotoneOn {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Ici 0)) (k : ℕ) :
    MonotoneOn ((monotoneEnvelope ψ)^[k]) (Ici 0) := by
  induction k with
  | zero => intro _ _ _ _ h; exact h
  | succ k ih =>
    intro a ha b hb hab
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact monotoneEnvelope_monotoneOn hψ
      (iterate_monotoneEnvelope_nonneg hψ k ha)
      (iterate_monotoneEnvelope_nonneg hψ k hb)
      (ih ha hb hab)

theorem iterate_monotoneEnvelope_continuousOn {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Ici 0)) (k : ℕ) :
    ContinuousOn ((monotoneEnvelope ψ)^[k]) (Ici 0) := by
  induction k with
  | zero => exact continuousOn_id
  | succ k ih =>
    have hcomp : (monotoneEnvelope ψ)^[k + 1] = monotoneEnvelope ψ ∘ (monotoneEnvelope ψ)^[k] := by
      ext s; exact Function.iterate_succ_apply' _ _ _
    rw [hcomp]
    exact (monotoneEnvelope_continuousOn hψ).comp ih fun _ hs ↦
      iterate_monotoneEnvelope_nonneg hψ k hs

/-- Membership $\psi \in \mathcal{E}_{\mathrm{FxT}}^M$: $\psi \in \mathcal{PD}$, $M \ge 1$, and
the $M$-fold iterate of the monotone envelope $h_\psi$ vanishes identically on $[0, \infty)$. -/
def MemFxTExtinction (M : ℕ) (ψ : ℝ → ℝ) : Prop :=
  1 ≤ M ∧ Dynamics.HybridInclusion.IsPosDefScalar ψ ∧
    ∀ s : ℝ, 0 ≤ s → (monotoneEnvelope ψ)^[M] s = 0

theorem memFxTExtinction_def (M : ℕ) (ψ : ℝ → ℝ) :
    MemFxTExtinction M ψ =
      (1 ≤ M ∧ Dynamics.HybridInclusion.IsPosDefScalar ψ ∧
        ∀ s : ℝ, 0 ≤ s → (monotoneEnvelope ψ)^[M] s = 0) := by rfl

@[simp]
theorem memFxTExtinction_iff {M : ℕ} {ψ : ℝ → ℝ} :
    MemFxTExtinction M ψ ↔
      1 ≤ M ∧ Dynamics.HybridInclusion.IsPosDefScalar ψ ∧
        ∀ s : ℝ, 0 ≤ s → (monotoneEnvelope ψ)^[M] s = 0 := by rfl

/-- Fixed-time extinction property: there exists $M \ge 1$ such that
$\psi \in \mathcal{E}_{\mathrm{FxT}}^M$. -/
def HasFxTExtinction (ψ : ℝ → ℝ) : Prop :=
  ∃ M : ℕ, MemFxTExtinction M ψ

theorem hasFxTExtinction_def (ψ : ℝ → ℝ) :
    HasFxTExtinction ψ = (∃ M : ℕ, MemFxTExtinction M ψ) := by rfl

@[simp]
theorem hasFxTExtinction_iff {ψ : ℝ → ℝ} :
    HasFxTExtinction ψ ↔ ∃ M : ℕ, MemFxTExtinction M ψ := by rfl

/-! ## Discrete-Time Systems, FxT-ISS, and Extinction-Based Lyapunov Functions -/

/-- Trajectory of the time-invariant discrete-time system $x^+ = g(x, u)$ starting at $x_0$
under input sequence $u$. -/
def discreteTraj {X U : Type*} (g : X → U → X) (x₀ : X) (u : ℕ → U) : ℕ → X
  | 0 => x₀
  | k + 1 => g (discreteTraj g x₀ u k) (u k)

@[simp]
theorem discreteTraj_zero {X U : Type*} (g : X → U → X) (x₀ : X) (u : ℕ → U) :
    discreteTraj g x₀ u 0 = x₀ := by rfl

@[simp]
theorem discreteTraj_succ {X U : Type*} (g : X → U → X) (x₀ : X) (u : ℕ → U) (k : ℕ) :
    discreteTraj g x₀ u (k + 1) = g (discreteTraj g x₀ u k) (u k) := by rfl

theorem discreteTraj_congr_lt {X U : Type*} {g : X → U → X} {x₀ : X} {u₁ u₂ : ℕ → U}
    {j : ℕ} (h : ∀ k < j, u₁ k = u₂ k) :
    discreteTraj g x₀ u₁ j = discreteTraj g x₀ u₂ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [discreteTraj_succ, discreteTraj_succ,
      ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h j (Nat.lt_succ_self j)]

/-- Finite-window input supremum norm $|u|_{[0, j-1], \infty} = \max_{0 \le k < j} \|u(k)\|$,
defined as $0$ when $j = 0$. -/
def inputSupNorm {U : Type*} [SeminormedAddCommGroup U] (u : ℕ → U) : ℕ → ℝ
  | 0 => 0
  | j + 1 => max (inputSupNorm u j) ‖u j‖

@[simp]
theorem inputSupNorm_zero {U : Type*} [SeminormedAddCommGroup U] (u : ℕ → U) :
    inputSupNorm u 0 = 0 := by rfl

@[simp]
theorem inputSupNorm_succ {U : Type*} [SeminormedAddCommGroup U] (u : ℕ → U) (j : ℕ) :
    inputSupNorm u (j + 1) = max (inputSupNorm u j) ‖u j‖ := by rfl

theorem inputSupNorm_nonneg {U : Type*} [SeminormedAddCommGroup U] (u : ℕ → U) (j : ℕ) :
    0 ≤ inputSupNorm u j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (le_max_left _ _)

theorem norm_le_inputSupNorm {U : Type*} [SeminormedAddCommGroup U] (u : ℕ → U)
    {k j : ℕ} (hk : k < j) : ‖u k‖ ≤ inputSupNorm u j := by
  induction j with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ j ih =>
    rw [inputSupNorm_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact (ih hlt).trans (le_max_left _ _)
    · exact le_max_right _ _

theorem inputSupNorm_le_of_forall_le {U : Type*} [SeminormedAddCommGroup U] {u : ℕ → U}
    {j : ℕ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ k < j, ‖u k‖ ≤ C) :
    inputSupNorm u j ≤ C := by
  induction j with
  | zero => exact hC
  | succ j ih =>
    rw [inputSupNorm_succ]
    exact max_le (ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)) (h j (Nat.lt_succ_self j))

theorem inputSupNorm_congr_lt {U : Type*} [SeminormedAddCommGroup U] {u₁ u₂ : ℕ → U}
    {j : ℕ} (h : ∀ k < j, u₁ k = u₂ k) :
    inputSupNorm u₁ j = inputSupNorm u₂ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [inputSupNorm_succ, inputSupNorm_succ,
      ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h j (Nat.lt_succ_self j)]

/-- Fixed-time input-to-state stability (FxT-ISS) of a closed set `A` for the discrete-time system
$x^+ = g(x, u)$ over bounded ($\ell^\infty$) input sequences. -/
def IsFxTISS {X U : Type*} [MetricSpace X] [SeminormedAddCommGroup U]
    (g : X → U → X) (A : Set X) : Prop :=
  ∃ β : ℝ → ℕ → ℝ, ∃ γ : ℝ → ℝ,
    IsClassKLFxT β ∧ ODE.IsClassK γ ∧
    ∀ x₀ : X, ∀ u : ℕ → U, Bornology.IsBounded (range u) →
      ∀ j : ℕ,
        infDist (discreteTraj g x₀ u j) A ≤
          max (β (infDist x₀ A) j) (γ (inputSupNorm u j))

theorem isFxTISS_def {X U : Type*} [MetricSpace X] [SeminormedAddCommGroup U]
    (g : X → U → X) (A : Set X) :
    IsFxTISS g A =
      (∃ β : ℝ → ℕ → ℝ, ∃ γ : ℝ → ℝ,
        IsClassKLFxT β ∧ ODE.IsClassK γ ∧
        ∀ x₀ : X, ∀ u : ℕ → U, Bornology.IsBounded (range u) →
          ∀ j : ℕ,
            infDist (discreteTraj g x₀ u j) A ≤
              max (β (infDist x₀ A) j) (γ (inputSupNorm u j))) := by rfl

@[simp]
theorem isFxTISS_iff {X U : Type*} [MetricSpace X] [SeminormedAddCommGroup U]
    {g : X → U → X} {A : Set X} :
    IsFxTISS g A ↔
      ∃ β : ℝ → ℕ → ℝ, ∃ γ : ℝ → ℝ,
        IsClassKLFxT β ∧ ODE.IsClassK γ ∧
        ∀ x₀ : X, ∀ u : ℕ → U, Bornology.IsBounded (range u) →
          ∀ j : ℕ,
            infDist (discreteTraj g x₀ u j) A ≤
              max (β (infDist x₀ A) j) (γ (inputSupNorm u j)) := by rfl

/-- Because the FxT-ISS bound at step $j$ depends only on the finite input prefix $u(0),\dots,
u(j-1)$, quantifying over bounded ($\ell^\infty$) inputs is equivalent to quantifying over all
input sequences. -/
theorem isFxTISS_iff_forall_input {X U : Type*} [MetricSpace X] [SeminormedAddCommGroup U]
    {g : X → U → X} {A : Set X} :
    IsFxTISS g A ↔
      ∃ β : ℝ → ℕ → ℝ, ∃ γ : ℝ → ℝ,
        IsClassKLFxT β ∧ ODE.IsClassK γ ∧
        ∀ x₀ : X, ∀ u : ℕ → U, ∀ j : ℕ,
          infDist (discreteTraj g x₀ u j) A ≤
            max (β (infDist x₀ A) j) (γ (inputSupNorm u j)) := by
  constructor
  · rintro ⟨β, γ, hβ, hγ, hbound⟩
    refine ⟨β, γ, hβ, hγ, fun x₀ u j ↦ ?_⟩
    let u' : ℕ → U := fun k ↦ if k < j then u k else 0
    have hbdd : Bornology.IsBounded (range u') := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : U)]
      refine ⟨inputSupNorm u j, ?_⟩
      rintro _ ⟨k, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hk : k < j
      · simpa [u', hk] using norm_le_inputSupNorm u hk
      · simpa [u', hk] using inputSupNorm_nonneg u j
    have hcongr : ∀ k < j, u k = u' k := fun k hk ↦ by simp [u', hk]
    rw [discreteTraj_congr_lt hcongr, inputSupNorm_congr_lt hcongr]
    exact hbound x₀ u' hbdd j
  · rintro ⟨β, γ, hβ, hγ, hbound⟩
    exact ⟨β, γ, hβ, hγ, fun x₀ u _ j ↦ hbound x₀ u j⟩

/-- Extinction-based FxT-ISS Lyapunov function for the discrete-time system $x^+ = g(x, u)$
relative to a set `A`: $V$ is continuous and nonnegative, sandwiched by class-$\mathcal{K}_\infty$
comparison functions of $|x|_A$, and satisfies the additive dissipation inequality with a
fixed-time extinction function $\psi \in \mathcal{E}_{\mathrm{FxT}}^M$ and gain
$\rho \in \mathcal{K}_\infty$. -/
def IsFxTISSLyapunov {X U : Type*} [MetricSpace X] [SeminormedAddCommGroup U]
    (g : X → U → X) (A : Set X) (V : X → ℝ) : Prop :=
  Continuous V ∧ (∀ x : X, 0 ≤ V x) ∧
    ∃ M : ℕ, ∃ α₁ α₂ ρ ψ : ℝ → ℝ,
      ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf ρ ∧
      MemFxTExtinction M ψ ∧
      (∀ x : X, α₁ (infDist x A) ≤ V x ∧ V x ≤ α₂ (infDist x A)) ∧
      (∀ x : X, ∀ u : U,
        V (g x u) - V x ≤ -min (ψ (V x)) (V x) + ρ ‖u‖)

theorem isFxTISSLyapunov_def {X U : Type*} [MetricSpace X] [SeminormedAddCommGroup U]
    (g : X → U → X) (A : Set X) (V : X → ℝ) :
    IsFxTISSLyapunov g A V =
      (Continuous V ∧ (∀ x : X, 0 ≤ V x) ∧
        ∃ M : ℕ, ∃ α₁ α₂ ρ ψ : ℝ → ℝ,
          ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf ρ ∧
          MemFxTExtinction M ψ ∧
          (∀ x : X, α₁ (infDist x A) ≤ V x ∧ V x ≤ α₂ (infDist x A)) ∧
          (∀ x : X, ∀ u : U,
            V (g x u) - V x ≤ -min (ψ (V x)) (V x) + ρ ‖u‖)) := by rfl

@[simp]
theorem isFxTISSLyapunov_iff {X U : Type*} [MetricSpace X] [SeminormedAddCommGroup U]
    {g : X → U → X} {A : Set X} {V : X → ℝ} :
    IsFxTISSLyapunov g A V ↔
      Continuous V ∧ (∀ x : X, 0 ≤ V x) ∧
        ∃ M : ℕ, ∃ α₁ α₂ ρ ψ : ℝ → ℝ,
          ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf ρ ∧
          MemFxTExtinction M ψ ∧
          (∀ x : X, α₁ (infDist x A) ≤ V x ∧ V x ≤ α₂ (infDist x A)) ∧
          (∀ x : X, ∀ u : U,
            V (g x u) - V x ≤ -min (ψ (V x)) (V x) + ρ ‖u‖) := by rfl

end Papers.arxiv_2610_00657
