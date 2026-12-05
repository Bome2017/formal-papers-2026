module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenye Li, Ke Wei, "On the Policy
   Convergence of Policy Mirror Descent Methods", arXiv:2607.11626v1,
   https://arxiv.org/abs/2607.11626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import PaperLib.Optimization.VariationalAnalysis.EssentialSmoothness

import PaperLib.Analysis.Convex.ConvexConvergence
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# One-Dimensional Admissible Legendre Potentials and Boundary Cases

Sections 1.2 and 3 of Li & Wei (*On the Policy Convergence of Policy Mirror Descent Methods*,
`arXiv:2607.11626v1`): Assumption 1.1 (`IsAdmissiblePotential`) on 1D extended-real Legendre
potentials `ψ : ℝ → EReal`, automatic `[0, 1]` continuity, $C^1$ strict monotonicity of `ψ'`,
equivalence with `VariationalAnalysis.IsRockafellarEssentiallySmooth` and
`VariationalAnalysis.IsLegendre`, and the four-case boundary classification at `0` and `1`.

## Main declarations

- `IsAdmissiblePotential`, `inGamma0_ite_of_isClosed_convexOn`: Assumption 1.1 and closed-domain
  `InGamma0` constructor.
- `IsAdmissiblePotential.continuousOn_deriv_interior`, `convex_dom`, `convexOn_toReal_dom`,
  `frontier_interior_dom_eq`, `IsAdmissiblePotential.continuousOn_toReal_Icc`,
  `IsAdmissiblePotential.strictMonoOn_deriv_interior`, `IsAdmissiblePotential.strictConvexOn_dom`,
  `IsAdmissiblePotential.isRockafellarEssentiallySmooth`, `IsAdmissiblePotential.isLegendre`:
  analytic and Legendre consequences.
- `derivLimitZero`, `derivLimitOne`, `IsCase1`, `IsCase2`, `IsCase3`, `IsCase4`,
  `exhaustive_cases`, `tendsto_deriv_nhdsGT_zero_atBot`, `tendsto_deriv_nhdsLT_one_atTop`:
  four-case boundary differentiability classification at `0` and `1`.

## Source correspondence

- `main.tex`:
  - `\label{ass:psi-Legendre}` (lines 176–184): `IsAdmissiblePotential`.
  - Section 2.2 (lines 454–456): `continuousOn_deriv_interior`, `strictMonoOn_deriv_interior`.
  - Section 3 (lines 574–585): `IsCase1`–`IsCase4`, `derivLimitZero`, `derivLimitOne`.
  - Section 5.1 (line 1691): `isRockafellarEssentiallySmooth`, `isLegendre`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology VariationalAnalysis

namespace Papers.arxiv_2607_11626

/-! ### Assumption 1.1 and Basic Analytic Consequences -/

section Assumption1

/-- A proper, closed, convex extended-real potential $\psi : \mathbb{R} \to \overline{\mathbb{R}}$
with $[0, 1] \subseteq \mathrm{dom}\,\psi$, differentiable and strictly convex on
$\mathrm{int}(\mathrm{dom}\,\psi)$, such that $|\psi'(u_k)| \to \infty$ whenever
$u_k \in \mathrm{int}(\mathrm{dom}\,\psi)$ converges to a boundary point of $\mathrm{dom}\,\psi$.
-/
structure IsAdmissiblePotential (ψ : ℝ → EReal) : Prop where
  /-- The effective domain contains $[0, 1]$. -/
  Icc_subset_dom : Set.Icc (0 : ℝ) 1 ⊆ {x : ℝ | ψ x ≠ ⊤}
  /-- The potential is proper, lower semicontinuous, and convex. -/
  inGamma0 : InGamma0 ψ
  /-- The real representative is differentiable on $\mathrm{int}(\mathrm{dom}\,\psi)$. -/
  differentiableOn_interior :
    DifferentiableOn ℝ (fun x ↦ (ψ x).toReal) (interior {x : ℝ | ψ x ≠ ⊤})
  /-- Boundary steepness: $|\psi'(u_k)| \to \infty$ along interior sequences converging to
  $\mathrm{bd}(\mathrm{dom}\,\psi)$. -/
  tendsto_abs_deriv_frontier :
    ∀ x ∈ frontier {x : ℝ | ψ x ≠ ⊤}, ∀ u : ℕ → ℝ,
      (∀ k, u k ∈ interior {x : ℝ | ψ x ≠ ⊤}) → Tendsto u atTop (𝓝 x) →
      Tendsto (fun k ↦ |deriv (fun z ↦ (ψ z).toReal) (u k)|) atTop atTop
  /-- The real representative is strictly convex on $\mathrm{int}(\mathrm{dom}\,\psi)$. -/
  strictConvexOn_interior :
    StrictConvexOn ℝ (interior {x : ℝ | ψ x ≠ ⊤}) (fun x ↦ (ψ x).toReal)

lemma isAdmissiblePotential_iff (ψ : ℝ → EReal) :
    IsAdmissiblePotential ψ ↔
      Set.Icc (0 : ℝ) 1 ⊆ {x : ℝ | ψ x ≠ ⊤} ∧
      InGamma0 ψ ∧
      DifferentiableOn ℝ (fun x ↦ (ψ x).toReal) (interior {x : ℝ | ψ x ≠ ⊤}) ∧
      (∀ x ∈ frontier {x : ℝ | ψ x ≠ ⊤}, ∀ u : ℕ → ℝ,
        (∀ k, u k ∈ interior {x : ℝ | ψ x ≠ ⊤}) → Tendsto u atTop (𝓝 x) →
        Tendsto (fun k ↦ |deriv (fun z ↦ (ψ z).toReal) (u k)|) atTop atTop) ∧
      StrictConvexOn ℝ (interior {x : ℝ | ψ x ≠ ⊤}) (fun x ↦ (ψ x).toReal) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- Certifies `InGamma0` for a real convex continuous function on a closed domain extended by `⊤`
outside `Ω`. -/
theorem inGamma0_ite_of_isClosed_convexOn {Ω : Set ℝ} {u : ℝ → ℝ} [DecidablePred (· ∈ Ω)]
    (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hcont : ContinuousOn u Ω)
    (hconv : ConvexOn ℝ Ω u) :
    InGamma0 (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) := by
  let ψ : ℝ → EReal := fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤
  refine ⟨⟨fun x ↦ TauCeti.ite_ne_bot x, ?_⟩, ?_, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨x₀, by simp [hx₀]⟩
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    induction c with
    | bot =>
      have hemp : ψ ⁻¹' Set.Iic (⊥ : EReal) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff, Set.mem_empty_iff_false, iff_false]
        exact TauCeti.ite_ne_bot x
      rw [hemp]
      exact isClosed_empty
    | top =>
      have huniv : ψ ⁻¹' Set.Iic (⊤ : EReal) = Set.univ := by ext x; simp
      rw [huniv]
      exact isClosed_univ
    | coe r =>
      have heq : ψ ⁻¹' Set.Iic (r : EReal) = Ω ∩ u ⁻¹' Set.Iic r := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, ψ]
        by_cases hx : x ∈ Ω <;> simp [hx]
      rw [heq]
      exact hcont.preimage_isClosed_of_isClosed hclosed isClosed_Iic
  · exact TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv

private lemma strictConvexOn_mono_subset {s t : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ t f) (hst : s ⊆ t) (hs : Convex ℝ s) : StrictConvexOn ℝ s f :=
  ⟨hs, fun _ hx _ hy hne _ _ ha hb hab ↦ hf.2 (hst hx) (hst hy) hne ha hb hab⟩

namespace IsAdmissiblePotential

variable {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ)
include hψ

theorem ne_bot (x : ℝ) : ψ x ≠ ⊥ := hψ.inGamma0.ne_bot x

theorem convex_dom : Convex ℝ {x : ℝ | ψ x ≠ ⊤} :=
  TauCeti.convex_setOf_ne_top hψ.inGamma0.convex_epigraph

theorem convex_interior_dom : Convex ℝ (interior {x : ℝ | ψ x ≠ ⊤}) :=
  hψ.convex_dom.interior

theorem Ioo_subset_interior_dom : Set.Ioo (0 : ℝ) 1 ⊆ interior {x : ℝ | ψ x ≠ ⊤} := by
  rw [← interior_Icc]
  exact interior_mono hψ.Icc_subset_dom

theorem nonempty_interior_dom : (interior {x : ℝ | ψ x ≠ ⊤}).Nonempty :=
  ⟨1 / 2, hψ.Ioo_subset_interior_dom (by norm_num)⟩

theorem convexOn_toReal_dom :
    ConvexOn ℝ {x : ℝ | ψ x ≠ ⊤} (fun x ↦ (ψ x).toReal) :=
  TauCeti.convexOn_toReal hψ.inGamma0.convex_epigraph hψ.ne_bot

theorem differentiableAt_toReal {x : ℝ} (hx : x ∈ interior {z : ℝ | ψ z ≠ ⊤}) :
    DifferentiableAt ℝ (fun z ↦ (ψ z).toReal) x :=
  (hψ.differentiableOn_interior x hx).differentiableAt (isOpen_interior.mem_nhds hx)

/-- Continuous derivative on $\mathrm{int}(\mathrm{dom}\,\psi)$. -/
theorem continuousOn_deriv_interior :
    ContinuousOn (deriv (fun z ↦ (ψ z).toReal)) (interior {x : ℝ | ψ x ≠ ⊤}) :=
  Convex.continuousOn_deriv_of_convexOn isOpen_interior
    (hψ.convexOn_toReal_dom.subset interior_subset hψ.convex_interior_dom)
    hψ.differentiableOn_interior

/-- Continuity of the real representative on any closed interval
$[a, b] \subseteq \mathrm{dom}\,\psi$ with $a < b$. -/
theorem continuousOn_toReal_Icc_of_subset {a b : ℝ} (hab : a < b)
    (hsub : Set.Icc a b ⊆ {x : ℝ | ψ x ≠ ⊤}) :
    ContinuousOn (fun z ↦ (ψ z).toReal) (Set.Icc a b) := by
  let g : ℝ → ℝ := fun z ↦ (ψ z).toReal
  have hconv : ConvexOn ℝ (Set.Icc a b) g := hψ.convexOn_toReal_dom.subset hsub (convex_Icc a b)
  have hlsc : LowerSemicontinuous ψ := hψ.inGamma0.lowerSemicontinuous
  have hopen : ContinuousOn g (Set.Ioo a b) :=
    hconv.continuousOn_interior.mono (by rw [interior_Icc])
  have hc_a : ContinuousWithinAt g (Set.Icc a b) a := by
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hlsc_a := hlsc a ((g a - ε : ℝ) : EReal) (by
      change ((g a - ε : ℝ) : EReal) < ψ a
      have hcoe : ψ a = ((g a : ℝ) : EReal) :=
        (EReal.coe_toReal (hsub (Set.left_mem_Icc.mpr hab.le)) (hψ.ne_bot a)).symm
      rw [hcoe, EReal.coe_lt_coe_iff]
      linarith)
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.mp hlsc_a
    have hba : 0 < b - a := sub_pos.mpr hab
    let δ₂ : ℝ := ε * (b - a) / (|g b - g a| + 1)
    have hδ₂ : 0 < δ₂ := by positivity
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx hdist ↦ ?_⟩
    have hlow : g a - ε < g x := by
      have hlt : ((g a - ε : ℝ) : EReal) < ψ x :=
        hball (lt_of_lt_of_le hdist (min_le_left _ _))
      have hcoe : ψ x = ((g x : ℝ) : EReal) :=
        (EReal.coe_toReal (hsub hx) (hψ.ne_bot x)).symm
      rwa [hcoe, EReal.coe_lt_coe_iff] at hlt
    have hupp : g x < g a + ε := by
      set t : ℝ := (x - a) / (b - a)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hba.le
      have ht1 : t ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hx.2 a)
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have hxcomb : (1 - t) * a + t * b = x := by
        simp only [t]; field_simp [hba.ne']; ring
      have hcx := hconv.2 (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
        h1t ht0 (by ring)
      simp only [smul_eq_mul] at hcx
      rw [hxcomb] at hcx
      have hxt : t * (g b - g a) ≤ t * |g b - g a| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) ht0
      have hxt2 : t * |g b - g a| < ε := by
        have hlt_dist : x - a < δ₂ := by
          have := lt_of_lt_of_le hdist (min_le_right _ _)
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)] at this
          exact this
        have ht_lt : t < ε / (|g b - g a| + 1) := by
          dsimp only [t]
          refine (div_lt_div_of_pos_right hlt_dist hba).trans_eq ?_
          dsimp only [δ₂]
          field_simp [hba.ne']
        have hmul := mul_lt_mul_of_pos_right ht_lt (by positivity : 0 < |g b - g a| + 1)
        rw [div_mul_cancel₀ _ (by positivity)] at hmul
        nlinarith [ht0]
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hc_b : ContinuousWithinAt g (Set.Icc a b) b := by
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hlsc_b := hlsc b ((g b - ε : ℝ) : EReal) (by
      change ((g b - ε : ℝ) : EReal) < ψ b
      have hcoe : ψ b = ((g b : ℝ) : EReal) :=
        (EReal.coe_toReal (hsub (Set.right_mem_Icc.mpr hab.le)) (hψ.ne_bot b)).symm
      rw [hcoe, EReal.coe_lt_coe_iff]
      linarith)
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.mp hlsc_b
    have hba : 0 < b - a := sub_pos.mpr hab
    let δ₂ : ℝ := ε * (b - a) / (|g a - g b| + 1)
    have hδ₂ : 0 < δ₂ := by positivity
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx hdist ↦ ?_⟩
    have hlow : g b - ε < g x := by
      have hlt : ((g b - ε : ℝ) : EReal) < ψ x :=
        hball (lt_of_lt_of_le hdist (min_le_left _ _))
      have hcoe : ψ x = ((g x : ℝ) : EReal) :=
        (EReal.coe_toReal (hsub hx) (hψ.ne_bot x)).symm
      rwa [hcoe, EReal.coe_lt_coe_iff] at hlt
    have hupp : g x < g b + ε := by
      set t : ℝ := (b - x) / (b - a)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.2) hba.le
      have ht1 : t ≤ 1 := (div_le_one hba).mpr (sub_le_sub_left hx.1 b)
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have hxcomb : t * a + (1 - t) * b = x := by
        simp only [t]; field_simp [hba.ne']; ring
      have hcx := hconv.2 (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
        ht0 h1t (by ring)
      simp only [smul_eq_mul] at hcx
      rw [hxcomb] at hcx
      have hxt : t * (g a - g b) ≤ t * |g a - g b| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) ht0
      have hxt2 : t * |g a - g b| < ε := by
        have hlt_dist : b - x < δ₂ := by
          have := lt_of_lt_of_le hdist (min_le_right _ _)
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2)] at this
          exact this
        have ht_lt : t < ε / (|g a - g b| + 1) := by
          dsimp only [t]
          refine (div_lt_div_of_pos_right hlt_dist hba).trans_eq ?_
          dsimp only [δ₂]
          field_simp [hba.ne']
        have hmul := mul_lt_mul_of_pos_right ht_lt (by positivity : 0 < |g a - g b| + 1)
        rw [div_mul_cancel₀ _ (by positivity)] at hmul
        nlinarith [ht0]
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact hc_a
  · rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · exact hc_b
    · exact ((hopen x ⟨hax, hxb⟩).continuousAt (Ioo_mem_nhds hax hxb)).continuousWithinAt

theorem continuousOn_toReal_Icc :
    ContinuousOn (fun z ↦ (ψ z).toReal) (Set.Icc (0 : ℝ) 1) :=
  hψ.continuousOn_toReal_Icc_of_subset zero_lt_one hψ.Icc_subset_dom

/-- $\psi'$ is strictly increasing on $\mathrm{int}(\mathrm{dom}\,\psi)$. -/
theorem strictMonoOn_deriv_interior :
    StrictMonoOn (deriv (fun z ↦ (ψ z).toReal)) (interior {x : ℝ | ψ x ≠ ⊤}) := by
  let g : ℝ → ℝ := fun z ↦ (ψ z).toReal
  have hconv : ConvexOn ℝ (interior {x : ℝ | ψ x ≠ ⊤}) g :=
    hψ.convexOn_toReal_dom.subset interior_subset hψ.convex_interior_dom
  intro x hx y hy hxy
  set m : ℝ := (x + y) / 2
  have hm : m ∈ interior {x : ℝ | ψ x ≠ ⊤} := by
    have hmem := hψ.convex_interior_dom hx hy (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    simpa only [smul_eq_mul, show (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = m by dsimp only [m]; ring]
      using hmem
  have hxm : x < m := by dsimp only [m]; linarith
  have hmy : m < y := by dsimp only [m]; linarith
  have hstrict : g m < (1 / 2 : ℝ) * g x + (1 / 2 : ℝ) * g y := by
    have := hψ.strictConvexOn_interior.2 hx hy hxy.ne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simpa only [smul_eq_mul, show (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = m by dsimp only [m]; ring]
      using this
  have hsec1 : deriv g x ≤ (g m - g x) / (m - x) := by
    have h := hconv.le_slope_of_hasDerivAt hx hm hxm (hψ.differentiableAt_toReal hx).hasDerivAt
    rwa [slope_def_field] at h
  have hsec2 : (g y - g m) / (y - m) ≤ deriv g y := by
    have h := hconv.slope_le_of_hasDerivAt hm hy hmy (hψ.differentiableAt_toReal hy).hasDerivAt
    rwa [slope_def_field] at h
  have hlt_sec : (g m - g x) / (m - x) < (g y - g m) / (y - m) := by
    have hdx : 0 < m - x := sub_pos.mpr hxm
    have hdy : m - x = y - m := by dsimp only [m]; ring
    rw [← hdy, div_lt_div_iff_of_pos_right hdx]
    linarith
  exact hsec1.trans_lt (hlt_sec.trans_le hsec2)

theorem closure_interior_dom_eq :
    closure (interior {x : ℝ | ψ x ≠ ⊤}) = closure {x : ℝ | ψ x ≠ ⊤} := by
  refine subset_antisymm (closure_mono interior_subset) ?_
  intro x hx
  rw [Metric.mem_closure_iff] at hx ⊢
  intro ε hε
  obtain ⟨x₁, hx₁, _⟩ := hx (ε / 2) (by positivity)
  obtain ⟨x₀, hx₀⟩ := hψ.nonempty_interior_dom
  let t : ℝ := min (1 / 2) (ε / (4 * (|x₀ - x₁| + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let z : ℝ := x₁ + t • (x₀ - x₁)
  have hz : z ∈ interior {x : ℝ | ψ x ≠ ⊤} :=
    hψ.convex_dom.add_smul_sub_mem_interior hx₁ hx₀ ⟨ht0, ht1⟩
  refine ⟨z, hz, ?_⟩
  have hzx₁ : dist x₁ z < ε / 2 := by
    rw [Real.dist_eq, show x₁ - z = -(t * (x₀ - x₁)) by dsimp only [z, smul_eq_mul]; ring,
      abs_neg, abs_mul, abs_of_nonneg ht0.le]
    have ht2 : t ≤ ε / (4 * (|x₀ - x₁| + 1)) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right ht2 (abs_nonneg (x₀ - x₁))
    have hlt : ε / (4 * (|x₀ - x₁| + 1)) * |x₀ - x₁| < ε / 2 := by
      have hpos : 0 < |x₀ - x₁| + 1 := by positivity
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact hmul.trans_lt hlt
  exact (dist_triangle x x₁ z).trans_lt (by linarith)

theorem frontier_interior_dom_eq :
    frontier (interior {x : ℝ | ψ x ≠ ⊤}) = frontier {x : ℝ | ψ x ≠ ⊤} := by
  rw [frontier, frontier, interior_interior, hψ.closure_interior_dom_eq]

/-- Admissible potentials satisfy `VariationalAnalysis.IsRockafellarEssentiallySmooth`. -/
theorem isRockafellarEssentiallySmooth : IsRockafellarEssentiallySmooth ψ := by
  refine ⟨hψ.nonempty_interior_dom, fun x hx ↦ hψ.differentiableAt_toReal hx,
    fun x hx u hu hlim ↦ ?_⟩
  rw [hψ.frontier_interior_dom_eq] at hx
  have htend := hψ.tendsto_abs_deriv_frontier x hx u hu hlim
  refine htend.congr fun k ↦ ?_
  simp only [gradient_eq_deriv', Real.norm_eq_abs]

/-- Admissible potentials satisfy `VariationalAnalysis.IsLegendre`. -/
theorem isLegendre : IsLegendre ψ := by
  have hr : IsRockafellarEssentiallySmooth ψ := hψ.isRockafellarEssentiallySmooth
  have hes : IsEssentiallySmooth ψ := hr.isEssentiallySmooth hψ.inGamma0
  have hesc : IsEssentiallyStrictlyConvex ψ := by
    rw [hψ.inGamma0.isEssentiallyStrictlyConvex_iff_isSetStrictlyMonotone_subdifferential,
      hψ.inGamma0.isSetStrictlyMonotone_subdifferential_iff_forall_strictConvexOn]
    intro s hs hsub
    have hs_int : s ⊆ interior {x : ℝ | ψ x ≠ ⊤} := fun x hx ↦ by
      obtain ⟨y, hy⟩ := hsub hx
      by_contra hnot
      rw [hr.subdifferential_eq_empty_of_notMem_interior hψ.inGamma0 hnot] at hy
      exact hy
    exact strictConvexOn_mono_subset hψ.strictConvexOn_interior hs_int hs
  exact ⟨hes, hesc⟩

theorem add_smul_sub_mem_interior {x y : ℝ} (hx : ψ x ≠ ⊤)
    (hy : y ∈ interior {z : ℝ | ψ z ≠ ⊤}) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    x + t * (y - x) ∈ interior {z : ℝ | ψ z ≠ ⊤} :=
  hψ.convex_dom.add_smul_sub_mem_interior hx hy ⟨ht0, ht1⟩

theorem Ioo_subset_interior_of_mem_dom {a b : ℝ} (ha : ψ a ≠ ⊤) (hb : ψ b ≠ ⊤) :
    Set.Ioo a b ⊆ interior {x : ℝ | ψ x ≠ ⊤} := by
  intro x hx
  have hsub : Set.Icc a b ⊆ {z : ℝ | ψ z ≠ ⊤} := fun z hz ↦
    hψ.convex_dom.ordConnected.out ha hb hz
  exact interior_mono hsub (by rw [interior_Icc]; exact hx)

/-- Strict convexity holds on the entire effective domain $\mathrm{dom}\,\psi$. -/
theorem strictConvexOn_dom : StrictConvexOn ℝ {x : ℝ | ψ x ≠ ⊤} (fun z ↦ (ψ z).toReal) := by
  refine ⟨hψ.convex_dom, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  wlog hxy : x < y generalizing x y a b
  · have hyx : y < x := lt_of_le_of_ne (not_lt.mp hxy) hne.symm
    have := this y hy x hx hne.symm b a hb ha (by linarith) hyx
    simpa only [smul_eq_mul, add_comm (a * _) (b * _), add_comm (a * x) (b * y)] using this
  let g : ℝ → ℝ := fun z ↦ (ψ z).toReal
  have hconv : ConvexOn ℝ {z : ℝ | ψ z ≠ ⊤} g := hψ.convexOn_toReal_dom
  set δ : ℝ := (1 / 2 : ℝ) * min a b
  have hδ : 0 < δ := by positivity
  have hδa : δ < a := by dsimp only [δ]; linarith [min_le_left a b]
  have hδb : δ < b := by dsimp only [δ]; linarith [min_le_right a b]
  have hδ2 : 2 * δ < 1 := by
    have h1 : min a b ≤ 1 / 2 := by linarith [min_le_left a b, min_le_right a b]
    dsimp only [δ]
    linarith
  have h1m2δ : 0 < 1 - 2 * δ := sub_pos.mpr hδ2
  let x' : ℝ := (1 - δ) * x + δ * y
  let y' : ℝ := δ * x + (1 - δ) * y
  have hx'y' : x' < y' := by dsimp only [x', y']; nlinarith
  have hx'_int : x' ∈ interior {z : ℝ | ψ z ≠ ⊤} := hψ.Ioo_subset_interior_of_mem_dom hx hy
    ⟨by dsimp only [x']; nlinarith, by dsimp only [x']; nlinarith⟩
  have hy'_int : y' ∈ interior {z : ℝ | ψ z ≠ ⊤} := hψ.Ioo_subset_interior_of_mem_dom hx hy
    ⟨by dsimp only [y']; nlinarith, by dsimp only [y']; nlinarith⟩
  set c : ℝ := (a - δ) / (1 - 2 * δ)
  set d : ℝ := (b - δ) / (1 - 2 * δ)
  have hc : 0 < c := div_pos (sub_pos.mpr hδa) h1m2δ
  have hd : 0 < d := div_pos (sub_pos.mpr hδb) h1m2δ
  have hb_eq : b = 1 - a := by linarith
  have hcd : c + d = 1 := by
    dsimp only [c, d]
    rw [← add_div, div_eq_one_iff_eq h1m2δ.ne']
    linarith
  have hpt : c * x' + d * y' = a * x + b * y := by
    dsimp only [c, d, x', y']
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h1m2δ.ne', hb_eq]
    ring
  have hstrict := hψ.strictConvexOn_interior.2 hx'_int hy'_int hx'y'.ne hc hd hcd
  simp only [smul_eq_mul, hpt] at hstrict
  have hx'le : g x' ≤ (1 - δ) * g x + δ * g y := by
    simpa only [smul_eq_mul] using hconv.2 hx hy (by linarith) hδ.le (by ring)
  have hy'le : g y' ≤ δ * g x + (1 - δ) * g y := by
    simpa only [smul_eq_mul] using hconv.2 hx hy hδ.le (by linarith) (by ring)
  have hrhs : c * g x' + d * g y' ≤ a * g x + b * g y := by
    calc c * g x' + d * g y'
        ≤ c * ((1 - δ) * g x + δ * g y) + d * (δ * g x + (1 - δ) * g y) := by gcongr
      _ = (c * (1 - δ) + d * δ) * g x + (c * δ + d * (1 - δ)) * g y := by ring
      _ = a * g x + b * g y := by
          have hc1 : c * (1 - δ) + d * δ = a := by
            dsimp only [c, d]
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h1m2δ.ne', hb_eq]
            ring
          have hd1 : c * δ + d * (1 - δ) = b := by
            dsimp only [c, d]
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h1m2δ.ne', hb_eq]
            ring
          rw [hc1, hd1]
  simpa only [smul_eq_mul] using hstrict.trans_le hrhs

theorem strictConvexOn_Icc : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ (ψ z).toReal) :=
  strictConvexOn_mono_subset hψ.strictConvexOn_dom hψ.Icc_subset_dom (convex_Icc 0 1)

end IsAdmissiblePotential

end Assumption1

/-! ### Four-Case Boundary Classification of `ψ'` at `0` and `1` -/

section BoundaryCases

private lemma tendsto_one_div_add_two_zero :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
  refine (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.comp
    (tendsto_add_atTop_nat 1)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [one_div]
  push_cast
  ring_nf

variable {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ)

/-- Extended-real one-sided limit $\psi'(0^+)$ at $0$. -/
def derivLimitZero (ψ : ℝ → EReal) : EReal := by
  classical
  exact if (0 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤} then
    ((deriv (fun z ↦ (ψ z).toReal) 0 : ℝ) : EReal)
  else ⊥

/-- Extended-real one-sided limit $\psi'(1^-)$ at $1$. -/
def derivLimitOne (ψ : ℝ → EReal) : EReal := by
  classical
  exact if (1 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤} then
    ((deriv (fun z ↦ (ψ z).toReal) 1 : ℝ) : EReal)
  else ⊤

/-- Case 1: $\psi$ is differentiable at both $0$ and $1$ ($\psi'(0^+) > -\infty$ and
$\psi'(1^-) < +\infty$). -/
def IsCase1 (ψ : ℝ → EReal) : Prop :=
  (0 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤} ∧ (1 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤}

/-- Case 2: $\psi$ is non-differentiable at $0$ and differentiable at $1$
($\psi'(0^+) = -\infty$ and $\psi'(1^-) < +\infty$). -/
def IsCase2 (ψ : ℝ → EReal) : Prop :=
  (0 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤} ∧ (1 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤}

/-- Case 3: $\psi$ is differentiable at $0$ and non-differentiable at $1$
($\psi'(0^+) > -\infty$ and $\psi'(1^-) = +\infty$). -/
def IsCase3 (ψ : ℝ → EReal) : Prop :=
  (0 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤} ∧ (1 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤}

/-- Case 4: $\psi$ is non-differentiable at both $0$ and $1$ ($\psi'(0^+) = -\infty$ and
$\psi'(1^-) = +\infty$). -/
def IsCase4 (ψ : ℝ → EReal) : Prop :=
  (0 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤} ∧ (1 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤}

lemma isCase1_iff (ψ : ℝ → EReal) : IsCase1 ψ ↔
    (0 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤} ∧ (1 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤} := Iff.rfl
lemma isCase2_iff (ψ : ℝ → EReal) : IsCase2 ψ ↔
    (0 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤} ∧ (1 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤} := Iff.rfl
lemma isCase3_iff (ψ : ℝ → EReal) : IsCase3 ψ ↔
    (0 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤} ∧ (1 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤} := Iff.rfl
lemma isCase4_iff (ψ : ℝ → EReal) : IsCase4 ψ ↔
    (0 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤} ∧ (1 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤} := Iff.rfl

theorem exhaustive_cases (ψ : ℝ → EReal) :
    IsCase1 ψ ∨ IsCase2 ψ ∨ IsCase3 ψ ∨ IsCase4 ψ := by
  by_cases h0 : (0 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤} <;>
    by_cases h1 : (1 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤}
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h0, h1⟩))
  · exact Or.inr (Or.inl ⟨h0, h1⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨h0, h1⟩))

include hψ

theorem zero_mem_frontier_iff :
    (0 : ℝ) ∈ frontier {x : ℝ | ψ x ≠ ⊤} ↔ (0 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤} := by
  have hcl : (0 : ℝ) ∈ closure {x : ℝ | ψ x ≠ ⊤} :=
    subset_closure (hψ.Icc_subset_dom (by norm_num))
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcl, h⟩⟩

theorem one_mem_frontier_iff :
    (1 : ℝ) ∈ frontier {x : ℝ | ψ x ≠ ⊤} ↔ (1 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤} := by
  have hcl : (1 : ℝ) ∈ closure {x : ℝ | ψ x ≠ ⊤} :=
    subset_closure (hψ.Icc_subset_dom (by norm_num))
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcl, h⟩⟩

/-- When $0 \in \mathrm{int}(\mathrm{dom}\,\psi)$, $\psi'(x) \to \psi'(0)$ as $x \downarrow 0$. -/
theorem tendsto_deriv_nhdsGT_zero_of_mem_interior (h0 : (0 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤}) :
    Tendsto (deriv (fun z ↦ (ψ z).toReal)) (𝓝[>] 0)
      (𝓝 (deriv (fun z ↦ (ψ z).toReal) 0)) :=
  ((hψ.continuousOn_deriv_interior 0 h0).continuousAt
    (isOpen_interior.mem_nhds h0)).tendsto.mono_left nhdsWithin_le_nhds

/-- When $1 \in \mathrm{int}(\mathrm{dom}\,\psi)$, $\psi'(x) \to \psi'(1)$ as $x \uparrow 1$. -/
theorem tendsto_deriv_nhdsLT_one_of_mem_interior (h1 : (1 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤}) :
    Tendsto (deriv (fun z ↦ (ψ z).toReal)) (𝓝[<] 1)
      (𝓝 (deriv (fun z ↦ (ψ z).toReal) 1)) :=
  ((hψ.continuousOn_deriv_interior 1 h1).continuousAt
    (isOpen_interior.mem_nhds h1)).tendsto.mono_left nhdsWithin_le_nhds

/-- When $0 \notin \mathrm{int}(\mathrm{dom}\,\psi)$, $\psi'(x) \to -\infty$ as $x \downarrow 0$. -/
theorem tendsto_deriv_nhdsGT_zero_atBot (h0 : (0 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤}) :
    Tendsto (deriv (fun z ↦ (ψ z).toReal)) (𝓝[>] 0) atBot := by
  let g' : ℝ → ℝ := deriv (fun z ↦ (ψ z).toReal)
  have h0_fr : (0 : ℝ) ∈ frontier {x : ℝ | ψ x ≠ ⊤} :=
    (zero_mem_frontier_iff hψ).mpr h0
  rw [Filter.tendsto_atBot]
  intro M
  by_contra hnot
  have hseq : ∀ n : ℕ, ∃ x ∈ Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 2)), M < g' x := by
    intro n
    have hnhds := Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2))
    by_contra hnone
    push Not at hnone
    apply hnot
    exact Filter.mem_of_superset hnhds hnone
  choose u hu_mem hu_gt using hseq
  have hu_int (k : ℕ) : u k ∈ interior {x : ℝ | ψ x ≠ ⊤} :=
    hψ.Ioo_subset_interior_dom ⟨(hu_mem k).1, (hu_mem k).2.trans_le (by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  have hu_lim : Tendsto u atTop (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_two_zero
      (fun k ↦ (hu_mem k).1.le) (fun k ↦ (hu_mem k).2.le)
  have habs := hψ.tendsto_abs_deriv_frontier 0 h0_fr u hu_int hu_lim
  have hupper (k : ℕ) : g' (u k) < g' (1 / 2) := by
    have hlt : u k < 1 / 2 := by
      have h3 : (1 / ((k : ℝ) + 2) : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith [(hu_mem k).2]
    exact hψ.strictMonoOn_deriv_interior (hu_int k)
      (hψ.Ioo_subset_interior_dom (by norm_num)) hlt
  obtain ⟨K, hK⟩ := (habs.eventually_gt_atTop (max |M| |g' (1 / 2)|)).exists
  have hbdd : |g' (u K)| ≤ max |M| |g' (1 / 2)| := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 := (neg_le_abs M).trans (le_max_left |M| |g' (1 / 2)|)
      linarith [hu_gt K]
    · exact (hupper K).le.trans ((le_abs_self _).trans (le_max_right _ _))
  linarith [hK]

/-- When $1 \notin \mathrm{int}(\mathrm{dom}\,\psi)$, $\psi'(x) \to +\infty$ as $x \uparrow 1$. -/
theorem tendsto_deriv_nhdsLT_one_atTop (h1 : (1 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤}) :
    Tendsto (deriv (fun z ↦ (ψ z).toReal)) (𝓝[<] 1) atTop := by
  let g' : ℝ → ℝ := deriv (fun z ↦ (ψ z).toReal)
  have h1_fr : (1 : ℝ) ∈ frontier {x : ℝ | ψ x ≠ ⊤} :=
    (one_mem_frontier_iff hψ).mpr h1
  rw [Filter.tendsto_atTop]
  intro M
  by_contra hnot
  have hseq : ∀ n : ℕ, ∃ x ∈ Set.Ioo (1 - 1 / ((n : ℝ) + 2)) (1 : ℝ), g' x < M := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hnhds := Ioo_mem_nhdsLT (by linarith : 1 - 1 / ((n : ℝ) + 2) < 1)
    by_contra hnone
    push Not at hnone
    apply hnot
    exact Filter.mem_of_superset hnhds hnone
  choose u hu_mem hu_lt using hseq
  have hu_int (k : ℕ) : u k ∈ interior {x : ℝ | ψ x ≠ ⊤} :=
    hψ.Ioo_subset_interior_dom ⟨by
      have hle : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith [(hu_mem k).1], (hu_mem k).2⟩
  have hu_lim : Tendsto u atTop (𝓝 (1 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun k ↦ (hu_mem k).1.le) (fun k ↦ (hu_mem k).2.le)
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_two_zero
  have habs := hψ.tendsto_abs_deriv_frontier 1 h1_fr u hu_int hu_lim
  have hlower (k : ℕ) : g' (1 / 2) < g' (u k) := by
    have hlt : (1 / 2 : ℝ) < u k := by
      have hle : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith [(hu_mem k).1]
    exact hψ.strictMonoOn_deriv_interior (hψ.Ioo_subset_interior_dom (by norm_num)) (hu_int k) hlt
  obtain ⟨K, hK⟩ := (habs.eventually_gt_atTop (max |M| |g' (1 / 2)|)).exists
  have hbdd : |g' (u K)| ≤ max |M| |g' (1 / 2)| := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 := (neg_le_abs (g' (1 / 2))).trans (le_max_right |M| |g' (1 / 2)|)
      linarith [hlower K]
    · exact (hu_lt K).le.trans ((le_abs_self M).trans (le_max_left |M| |g' (1 / 2)|))
  linarith [hK]

theorem deriv_le_deriv_of_mem_interior {x y : ℝ} (hx_dom : x ∈ interior {z : ℝ | ψ z ≠ ⊤})
    (hy_dom : y ∈ interior {z : ℝ | ψ z ≠ ⊤}) (hxy : x ≤ y) :
    deriv (fun z ↦ (ψ z).toReal) x ≤ deriv (fun z ↦ (ψ z).toReal) y :=
  (hψ.strictMonoOn_deriv_interior.monotoneOn) hx_dom hy_dom hxy

theorem exists_pos_Ioo_one_add_subset_interior_dom
    (h1 : (1 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤}) :
    ∃ ε > 0, Set.Ioo (0 : ℝ) (1 + ε) ⊆ interior {x : ℝ | ψ x ≠ ⊤} := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 1 h1
  refine ⟨δ / 2, by positivity, fun x hx ↦ ?_⟩
  rcases le_or_gt x (1 / 2) with hx_le | hx_gt
  · exact hψ.Ioo_subset_interior_dom ⟨hx.1, hx_le.trans_lt (by norm_num)⟩
  · have hm : (1 / 2 : ℝ) ∈ interior {z : ℝ | ψ z ≠ ⊤} :=
      hψ.Ioo_subset_interior_dom (by norm_num)
    have h1d : (1 + δ / 2 : ℝ) ∈ interior {z : ℝ | ψ z ≠ ⊤} := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    exact hψ.convex_interior_dom.ordConnected.out hm h1d ⟨hx_gt.le, hx.2.le⟩

theorem exists_pos_Ioo_neg_subset_interior_dom
    (h0 : (0 : ℝ) ∈ interior {x : ℝ | ψ x ≠ ⊤}) :
    ∃ ε > 0, Set.Ioo (-ε) (1 : ℝ) ⊆ interior {x : ℝ | ψ x ≠ ⊤} := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  refine ⟨δ / 2, by positivity, fun x hx ↦ ?_⟩
  rcases le_or_gt (1 / 2) x with hx_ge | hx_lt
  · exact hψ.Ioo_subset_interior_dom ⟨lt_of_lt_of_le (by norm_num) hx_ge, hx.2⟩
  · have hm : (1 / 2 : ℝ) ∈ interior {z : ℝ | ψ z ≠ ⊤} :=
      hψ.Ioo_subset_interior_dom (by norm_num)
    have h0d : -(δ / 2 : ℝ) ∈ interior {z : ℝ | ψ z ≠ ⊤} := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
      linarith
    exact hψ.convex_interior_dom.ordConnected.out h0d hm ⟨hx.1.le, hx_lt.le⟩

end BoundaryCases

end Papers.arxiv_2607_11626
