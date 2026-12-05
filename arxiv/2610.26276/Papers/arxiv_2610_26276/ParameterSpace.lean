module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommi Heikkilä, Tapio Helin, Sean Holman,
   Shubham R. Jathar, Jesse Railo, "Singular Stability Estimates for Passive Gamma Emission
   Tomography of Spent Nuclear Fuel", arXiv:2610.26276, https://arxiv.org/abs/2610.26276.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.AttenuatedXRay
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2610_26276.Geometry

import Mathlib.Topology.Compactness.Compact

/-!
# Piecewise Constant Parameter Space

Formalizes the piecewise constant rod-and-moderator attenuation and source fields (`def:parameter
space`), compactness of the admissible coefficient box (`rm:X_compact`), almost-everywhere
identifiability of rod coefficients on $\Omega$, exact equality between $\ell^\infty$ coefficient
distances and $L^\infty(\Omega)$ norms, and a concrete non-vacuity parameter witness from Section 2
of `arXiv:2610.26276` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_26276.RodGeometry.attenuationFn`
- `Papers.arxiv_2610_26276.RodGeometry.sourceFn`
- `Papers.arxiv_2610_26276.ParameterBox`
- `Papers.arxiv_2610_26276.ParameterBox.isCompact_coeffSet`
- `Papers.arxiv_2610_26276.RodGeometry.eLpNorm_attenuationFn_sub`
- `Papers.arxiv_2610_26276.RodGeometry.eLpNorm_sourceFn_sub`

## Source correspondence

- `Article.tex:482-519`: `attenuationFn`,
  `sourceFn`, `ParameterBox`, `ParameterBox.coeffSet`, `ParameterBox.funSet`,
  `ParameterBox.isCompact_coeffSet`, `eLpNorm_attenuationFn_sub`, `eLpNorm_sourceFn_sub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26276

open MeasureTheory

section ParameterSpace

namespace RodGeometry
variable (G : RodGeometry)

/-- Open rod ball $B_j$ is contained in $\Omega = B(0, r_{\mathrm{out}})$. -/
theorem rodBall_subset_omegaBall (j : Fin G.K) : G.rodBall j ⊆ G.omegaBall :=
  (G.rodBall_subset_rodClosedBall j).trans (G.rodClosedBall_subset_omegaBall j)

/-- A point in $\overline{B_j}$ cannot lie in a distinct open rod ball $B_k$ ($k \ne j$). -/
theorem notMem_rodBall_of_mem_rodClosedBall_ne {j k : Fin G.K} (hkj : k ≠ j)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ G.rodClosedBall j) : x ∉ G.rodBall k :=
  fun hxk ↦ Set.disjoint_left.mp (G.disjoint_rodClosedBall hkj)
    (G.rodBall_subset_rodClosedBall k hxk) hx

/-- Piecewise constant attenuation field $a = a_0 \chi_{\Omega_0} + \sum_{j=1}^K a_j \chi_{B_j}$,
extended by zero outside $\Omega$. -/
noncomputable def attenuationFn (a₀ : ℝ) (aVec : Fin G.K → ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  G.moderatorRegion.indicator (fun _ ↦ a₀) +
    ∑ j : Fin G.K, (G.rodBall j).indicator (fun _ ↦ aVec j)

/-- Function-level unfolding of `RodGeometry.attenuationFn`. -/
theorem attenuationFn_def (a₀ : ℝ) (aVec : Fin G.K → ℝ) :
    G.attenuationFn a₀ aVec =
      G.moderatorRegion.indicator (fun _ ↦ a₀) +
        ∑ j : Fin G.K, (G.rodBall j).indicator (fun _ ↦ aVec j) := by rfl

/-- Pointwise evaluation of `RodGeometry.attenuationFn`. -/
@[simp, grind =]
theorem attenuationFn_apply (a₀ : ℝ) (aVec : Fin G.K → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    G.attenuationFn a₀ aVec x =
      G.moderatorRegion.indicator (fun _ ↦ a₀) x +
        ∑ j : Fin G.K, (G.rodBall j).indicator (fun _ ↦ aVec j) x := by
  simp [attenuationFn_def]

/-- Piecewise constant source field $f = \sum_{j=1}^K f_j \chi_{B_j}$, extended by zero outside
the open rods. -/
noncomputable def sourceFn (fVec : Fin G.K → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  ∑ j : Fin G.K, (G.rodBall j).indicator (fun _ ↦ fVec j)

/-- Function-level unfolding of `RodGeometry.sourceFn`. -/
theorem sourceFn_def (fVec : Fin G.K → ℝ) :
    G.sourceFn fVec = ∑ j : Fin G.K, (G.rodBall j).indicator (fun _ ↦ fVec j) := by rfl

/-- Pointwise evaluation of `RodGeometry.sourceFn`. -/
@[simp, grind =]
theorem sourceFn_apply (fVec : Fin G.K → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    G.sourceFn fVec x = ∑ j : Fin G.K, (G.rodBall j).indicator (fun _ ↦ fVec j) x := by
  simp [sourceFn_def]

/-- On the open rod $B_j$, `sourceFn` takes the constant value $f_j$. -/
theorem sourceFn_of_mem_rodBall (fVec : Fin G.K → ℝ) {j : Fin G.K}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ G.rodBall j) :
    G.sourceFn fVec x = fVec j := by
  rw [sourceFn_apply, Finset.sum_eq_single j]
  · exact Set.indicator_of_mem hx _
  · intro k _ hkj
    exact Set.indicator_of_notMem
      (G.notMem_rodBall_of_mem_rodClosedBall_ne hkj (G.rodBall_subset_rodClosedBall j hx)) _
  · exact fun h ↦ (h (Finset.mem_univ j)).elim

/-- Outside all open rods, `sourceFn` vanishes. -/
theorem sourceFn_of_notMem_rodBall (fVec : Fin G.K → ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ j : Fin G.K, x ∉ G.rodBall j) : G.sourceFn fVec x = 0 := by
  rw [sourceFn_apply]
  exact Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hx j) _

/-- Outside $\Omega$, `sourceFn` vanishes. -/
theorem sourceFn_of_notMem_omegaBall (fVec : Fin G.K → ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ G.omegaBall) : G.sourceFn fVec x = 0 :=
  G.sourceFn_of_notMem_rodBall fVec fun j hxj ↦
    hx (G.mem_omegaBall_of_mem_rodClosedBall j (G.rodBall_subset_rodClosedBall j hxj))

/-- On the moderator region $\Omega_0$, `attenuationFn` takes the value $a_0$. -/
theorem attenuationFn_of_mem_moderatorRegion (a₀ : ℝ) (aVec : Fin G.K → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ G.moderatorRegion) :
    G.attenuationFn a₀ aVec x = a₀ := by
  have hx' := (G.mem_moderatorRegion_iff x).mp hx
  rw [attenuationFn_apply, Set.indicator_of_mem hx, Finset.sum_eq_zero fun j _ ↦
    Set.indicator_of_notMem (fun hxj ↦ hx'.2 j (G.rodBall_subset_rodClosedBall j hxj)) _,
    add_zero]

/-- On the open rod $B_j$, `attenuationFn` takes the constant value $a_j$. -/
theorem attenuationFn_of_mem_rodBall (a₀ : ℝ) (aVec : Fin G.K → ℝ) {j : Fin G.K}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ G.rodBall j) :
    G.attenuationFn a₀ aVec x = aVec j := by
  have hnot_mod : x ∉ G.moderatorRegion := fun hm ↦
    ((G.mem_moderatorRegion_iff x).mp hm).2 j (G.rodBall_subset_rodClosedBall j hx)
  rw [attenuationFn_apply, Set.indicator_of_notMem hnot_mod, zero_add,
    ← G.sourceFn_apply, G.sourceFn_of_mem_rodBall aVec hx]

/-- Outside $\Omega$, `attenuationFn` vanishes. -/
theorem attenuationFn_of_notMem_omegaBall (a₀ : ℝ) (aVec : Fin G.K → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ G.omegaBall) :
    G.attenuationFn a₀ aVec x = 0 := by
  have hnot_mod : x ∉ G.moderatorRegion := fun hm ↦ hx ((G.mem_moderatorRegion_iff x).mp hm).1
  rw [attenuationFn_apply, Set.indicator_of_notMem hnot_mod, zero_add,
    ← G.sourceFn_apply, G.sourceFn_of_notMem_omegaBall aVec hx]

/-- On any rod boundary circle $\partial B_j$, `attenuationFn` vanishes. -/
theorem attenuationFn_of_mem_sphere (a₀ : ℝ) (aVec : Fin G.K → ℝ) {j : Fin G.K}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.sphere (G.centers j) G.r) :
    G.attenuationFn a₀ aVec x = 0 := by
  have hclosed : x ∈ G.rodClosedBall j := by
    rw [G.mem_rodClosedBall_iff]; rw [Metric.mem_sphere, dist_eq_norm] at hx; exact hx.le
  have hnot_mod : x ∉ G.moderatorRegion := fun hm ↦
    ((G.mem_moderatorRegion_iff x).mp hm).2 j hclosed
  have hnot_rod : ∀ k : Fin G.K, x ∉ G.rodBall k := fun k hxk ↦ by
    by_cases hkj : k = j
    · subst hkj; rw [G.mem_rodBall_iff] at hxk
      rw [Metric.mem_sphere, dist_eq_norm] at hx; exact hxk.ne hx
    · exact G.notMem_rodBall_of_mem_rodClosedBall_ne hkj hclosed hxk
  rw [attenuationFn_apply, Set.indicator_of_notMem hnot_mod, zero_add,
    ← G.sourceFn_apply, G.sourceFn_of_notMem_rodBall aVec hnot_rod]

/-- Measurability of `RodGeometry.sourceFn`. -/
theorem measurable_sourceFn (fVec : Fin G.K → ℝ) : Measurable (G.sourceFn fVec) := by
  rw [sourceFn_def, show (∑ j : Fin G.K, (G.rodBall j).indicator (fun _ ↦ fVec j)) =
      fun x ↦ ∑ j : Fin G.K, (G.rodBall j).indicator (fun _ ↦ fVec j) x from
    funext fun x ↦ Finset.sum_apply x _ _]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_const (a := fVec j)).indicator (G.measurableSet_rodBall j)

/-- Measurability of `RodGeometry.attenuationFn`. -/
theorem measurable_attenuationFn (a₀ : ℝ) (aVec : Fin G.K → ℝ) :
    Measurable (G.attenuationFn a₀ aVec) := by
  rw [attenuationFn_def]
  exact ((measurable_const (a := a₀)).indicator G.measurableSet_moderatorRegion).add
    (G.measurable_sourceFn aVec)

/-- Pointwise $\ell^\infty$ bound $\|f(x)\| \le \|f_{\mathrm{vec}}\|$ for `sourceFn`. -/
theorem norm_sourceFn_le (fVec : Fin G.K → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖G.sourceFn fVec x‖ ≤ ‖fVec‖ := by
  by_cases hex : ∃ j : Fin G.K, x ∈ G.rodBall j
  · obtain ⟨j, hj⟩ := hex; rw [G.sourceFn_of_mem_rodBall fVec hj]; exact norm_le_pi_norm fVec j
  · push Not at hex; rw [G.sourceFn_of_notMem_rodBall fVec hex, norm_zero]; exact norm_nonneg _

/-- Pointwise $\ell^\infty$ bound $\|a(x)\| \le \max(\|a_0\|, \|a_{\mathrm{vec}}\|)$ for
`attenuationFn`. -/
theorem norm_attenuationFn_le (a₀ : ℝ) (aVec : Fin G.K → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖G.attenuationFn a₀ aVec x‖ ≤ max ‖a₀‖ ‖aVec‖ := by
  by_cases hm : x ∈ G.moderatorRegion
  · rw [G.attenuationFn_of_mem_moderatorRegion a₀ aVec hm]; exact le_max_left _ _
  · rw [attenuationFn_apply, Set.indicator_of_notMem hm, zero_add, ← G.sourceFn_apply]
    exact (G.norm_sourceFn_le aVec x).trans (le_max_right _ _)

/-- Membership $f \in L^\infty(\Omega)$ for `RodGeometry.sourceFn`. -/
theorem memLp_top_sourceFn (fVec : Fin G.K → ℝ) :
    MemLp (G.sourceFn fVec) ⊤ (volume.restrict G.omegaBall) :=
  memLp_top_of_bound (G.measurable_sourceFn fVec).aestronglyMeasurable ‖fVec‖
    (Filter.Eventually.of_forall (G.norm_sourceFn_le fVec))

/-- Membership $a \in L^\infty(\Omega)$ for `RodGeometry.attenuationFn`. -/
theorem memLp_top_attenuationFn (a₀ : ℝ) (aVec : Fin G.K → ℝ) :
    MemLp (G.attenuationFn a₀ aVec) ⊤ (volume.restrict G.omegaBall) :=
  memLp_top_of_bound (G.measurable_attenuationFn a₀ aVec).aestronglyMeasurable
    (max ‖a₀‖ ‖aVec‖) (Filter.Eventually.of_forall (G.norm_attenuationFn_le a₀ aVec))

end RodGeometry

/-- Admissible box parameters $(a_0, a_{\min}, a_{\max}, f_{\min}, f_{\max})$ defining the
compact piecewise constant parameter space $X$ on a rod geometry $\mathcal{G}$. -/
@[ext]
structure ParameterBox (G : RodGeometry) where
  /-- Known moderator attenuation $a_0 > 0$. -/
  a₀ : ℝ
  /-- Lower bound $a_{\min} > 0$ on rod attenuations. -/
  aMin : ℝ
  /-- Upper bound $a_{\max} \ge a_{\min}$ on rod attenuations. -/
  aMax : ℝ
  /-- Lower bound $f_{\min} \ge 0$ on rod source strengths. -/
  fMin : ℝ
  /-- Upper bound $f_{\max} \ge f_{\min}$ on rod source strengths. -/
  fMax : ℝ
  /-- Strict positivity of moderator attenuation. -/
  a₀_pos : 0 < a₀
  /-- Strict positivity of minimum rod attenuation. -/
  aMin_pos : 0 < aMin
  /-- Ordering $a_{\min} \le a_{\max}$. -/
  aMin_le_aMax : aMin ≤ aMax
  /-- Nonnegativity of minimum rod source strength. -/
  fMin_nonneg : 0 ≤ fMin
  /-- Ordering $f_{\min} \le f_{\max}$. -/
  fMin_le_fMax : fMin ≤ fMax

namespace ParameterBox
variable {G : RodGeometry}

/-- Compact box $[a_{\min}, a_{\max}]^K \times [f_{\min}, f_{\max}]^K$ of admissible rod
attenuation and source coefficient vectors. -/
def coeffSet (X : ParameterBox G) : Set ((Fin G.K → ℝ) × (Fin G.K → ℝ)) :=
  {p | ∀ j : Fin G.K, p.1 j ∈ Set.Icc X.aMin X.aMax ∧ p.2 j ∈ Set.Icc X.fMin X.fMax}

/-- Unfolding of `ParameterBox.coeffSet`. -/
theorem coeffSet_def (X : ParameterBox G) :
    X.coeffSet =
      {p | ∀ j : Fin G.K, p.1 j ∈ Set.Icc X.aMin X.aMax ∧ p.2 j ∈ Set.Icc X.fMin X.fMax} := by
  rfl

/-- Membership characterization for `ParameterBox.coeffSet`. -/
@[simp, grind =]
theorem mem_coeffSet_iff (X : ParameterBox G) (p : (Fin G.K → ℝ) × (Fin G.K → ℝ)) :
    p ∈ X.coeffSet ↔
      ∀ j : Fin G.K, p.1 j ∈ Set.Icc X.aMin X.aMax ∧ p.2 j ∈ Set.Icc X.fMin X.fMax := by
  rw [coeffSet_def, Set.mem_ofPred_eq]

/-- Every admissible rod attenuation coefficient is strictly positive. -/
theorem aVec_pos (X : ParameterBox G) {p : (Fin G.K → ℝ) × (Fin G.K → ℝ)}
    (hp : p ∈ X.coeffSet) (j : Fin G.K) : 0 < p.1 j :=
  X.aMin_pos.trans_le (((X.mem_coeffSet_iff p).mp hp j).1.1)

/-- Every admissible rod attenuation coefficient is nonzero. -/
theorem aVec_ne_zero (X : ParameterBox G) {p : (Fin G.K → ℝ) × (Fin G.K → ℝ)}
    (hp : p ∈ X.coeffSet) (j : Fin G.K) : p.1 j ≠ 0 :=
  (X.aVec_pos hp j).ne'

/-- Every admissible rod source coefficient is nonnegative. -/
theorem fVec_nonneg (X : ParameterBox G) {p : (Fin G.K → ℝ) × (Fin G.K → ℝ)}
    (hp : p ∈ X.coeffSet) (j : Fin G.K) : 0 ≤ p.2 j :=
  X.fMin_nonneg.trans (((X.mem_coeffSet_iff p).mp hp j).2.1)

/-- Compactness of the coefficient box $[a_{\min}, a_{\max}]^K \times [f_{\min}, f_{\max}]^K$. -/
theorem isCompact_coeffSet (X : ParameterBox G) : IsCompact X.coeffSet := by
  have heq : X.coeffSet =
      (Set.pi Set.univ fun _ : Fin G.K ↦ Set.Icc X.aMin X.aMax) ×ˢ
        (Set.pi Set.univ fun _ : Fin G.K ↦ Set.Icc X.fMin X.fMax) := by
    ext p
    simp only [mem_coeffSet_iff, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const,
      forall_and]
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- Nonemptiness of the coefficient box `ParameterBox.coeffSet`. -/
theorem coeffSet_nonempty (X : ParameterBox G) : X.coeffSet.Nonempty :=
  ⟨(fun _ ↦ X.aMin, fun _ ↦ X.fMin), fun _ ↦
    ⟨⟨le_rfl, X.aMin_le_aMax⟩, ⟨le_rfl, X.fMin_le_fMax⟩⟩⟩

/-- The zero pair $(0, 0)$ does not belong to `ParameterBox.coeffSet`, witnessing that $X$ is not
a vector subspace. -/
theorem zero_notMem_coeffSet (X : ParameterBox G) : (0, 0) ∉ X.coeffSet := fun h0 ↦
  (X.aVec_pos h0 ⟨0, G.K_pos⟩).ne' rfl

/-- Function-pair set $\{(a, f) : (a_1, \dots, a_K, f_1, \dots, f_K) \in X\}$ of piecewise
constant attenuation and source fields. -/
noncomputable def funSet (X : ParameterBox G) :
    Set ((EuclideanSpace ℝ (Fin 2) → ℝ) × (EuclideanSpace ℝ (Fin 2) → ℝ)) :=
  (fun p ↦ (G.attenuationFn X.a₀ p.1, G.sourceFn p.2)) '' X.coeffSet

/-- Unfolding of `ParameterBox.funSet`. -/
theorem funSet_def (X : ParameterBox G) :
    X.funSet = (fun p ↦ (G.attenuationFn X.a₀ p.1, G.sourceFn p.2)) '' X.coeffSet := by rfl

/-- Membership characterization for `ParameterBox.funSet`. -/
@[simp, grind =]
theorem mem_funSet_iff (X : ParameterBox G)
    (af : (EuclideanSpace ℝ (Fin 2) → ℝ) × (EuclideanSpace ℝ (Fin 2) → ℝ)) :
    af ∈ X.funSet ↔
      ∃ p ∈ X.coeffSet, (G.attenuationFn X.a₀ p.1, G.sourceFn p.2) = af := by
  rw [funSet_def, Set.mem_image]

end ParameterBox

/-- Sum-of-suprema metric $d_X((a, f), (\tilde{a}, \tilde{f})) = \|a - \tilde{a}\|_{\ell^\infty}
+ \|f - \tilde{f}\|_{\ell^\infty}$ on rod coefficient pairs. -/
def coeffDist {K : ℕ} (p q : (Fin K → ℝ) × (Fin K → ℝ)) : ℝ :=
  ‖p.1 - q.1‖ + ‖p.2 - q.2‖

/-- Function-level unfolding of `coeffDist`. -/
theorem coeffDist_def {K : ℕ} :
    coeffDist (K := K) = fun p q : (Fin K → ℝ) × (Fin K → ℝ) ↦ ‖p.1 - q.1‖ + ‖p.2 - q.2‖ := by
  rfl

/-- Pointwise evaluation of `coeffDist`. -/
@[simp, grind =]
theorem coeffDist_apply {K : ℕ} (p q : (Fin K → ℝ) × (Fin K → ℝ)) :
    coeffDist p q = ‖p.1 - q.1‖ + ‖p.2 - q.2‖ := by rfl

namespace RodGeometry
variable (G : RodGeometry)

/-- Difference of two `sourceFn` fields is `sourceFn` of the coefficient difference. -/
theorem sourceFn_sub_eq (f₁ f₂ : Fin G.K → ℝ) :
    G.sourceFn f₁ - G.sourceFn f₂ = G.sourceFn (f₁ - f₂) := by
  ext x; simp only [Pi.sub_apply, sourceFn_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hx : x ∈ G.rodBall j <;> simp [hx]

/-- Difference of two `attenuationFn` fields with the same moderator attenuation $a_0$ is
`sourceFn` of the coefficient difference. -/
theorem attenuationFn_sub_eq (a₀ : ℝ) (a₁ a₂ : Fin G.K → ℝ) :
    G.attenuationFn a₀ a₁ - G.attenuationFn a₀ a₂ = G.sourceFn (a₁ - a₂) := by
  ext x; simp only [Pi.sub_apply, attenuationFn_apply, add_sub_add_left_eq_sub, ← sourceFn_apply]
  exact congrFun (G.sourceFn_sub_eq a₁ a₂) x

/-- Almost-everywhere equality of `sourceFn` on $\Omega$ uniquely determines the rod source
coefficients. -/
theorem sourceFn_ae_eq_iff (f₁ f₂ : Fin G.K → ℝ) :
    (G.sourceFn f₁ =ᵐ[volume.restrict G.omegaBall] G.sourceFn f₂) ↔ f₁ = f₂ := by
  refine ⟨fun hae ↦ funext fun j ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ Filter.EventuallyEq.rfl⟩
  have hae_j : G.sourceFn f₁ =ᵐ[volume.restrict (G.rodBall j)] G.sourceFn f₂ :=
    ae_mono (Measure.restrict_mono (G.rodBall_subset_omegaBall j) le_rfl) hae
  have hfalse : ∀ᵐ x ∂volume.restrict (G.rodBall j), False := by
    filter_upwards [hae_j, ae_restrict_mem (G.measurableSet_rodBall j)] with x hx hmem
    rw [G.sourceFn_of_mem_rodBall f₁ hmem, G.sourceFn_of_mem_rodBall f₂ hmem] at hx
    exact hne hx
  have hne_zero : (volume.restrict (G.rodBall j)) Set.univ ≠ 0 := by
    rw [Measure.restrict_apply_univ]; exact (G.volume_rodBall_pos j).ne'
  rw [ae_iff] at hfalse
  have hle : (volume.restrict (G.rodBall j)) Set.univ ≤
      (volume.restrict (G.rodBall j)) {x | ¬False} :=
    measure_mono fun _ _ ↦ not_false
  rw [hfalse] at hle
  exact hne_zero (le_zero_iff.mp hle)

/-- Almost-everywhere equality of `attenuationFn` on $\Omega$ with fixed moderator attenuation
$a_0$ uniquely determines the rod attenuation coefficients. -/
theorem attenuationFn_ae_eq_iff (a₀ : ℝ) (a₁ a₂ : Fin G.K → ℝ) :
    (G.attenuationFn a₀ a₁ =ᵐ[volume.restrict G.omegaBall] G.attenuationFn a₀ a₂) ↔ a₁ = a₂ := by
  refine ⟨fun hae ↦ sub_eq_zero.mp ((G.sourceFn_ae_eq_iff (a₁ - a₂) 0).mp ?_),
    fun h ↦ h ▸ Filter.EventuallyEq.rfl⟩
  filter_upwards [hae] with x hx
  have hsub := congrFun (G.attenuationFn_sub_eq a₀ a₁ a₂) x
  have hz : G.sourceFn (0 : Fin G.K → ℝ) x = 0 := by
    rw [sourceFn_apply]; exact Finset.sum_eq_zero fun j _ ↦ by simp
  simp only [Pi.sub_apply, hx, sub_self] at hsub
  rw [← hsub, hz]

private lemma eLpNorm_sourceFn (g : Fin G.K → ℝ) :
    eLpNorm (G.sourceFn g) ⊤ (volume.restrict G.omegaBall) = ENNReal.ofReal ‖g‖ := by
  refine le_antisymm ?_ ?_
  · simpa using eLpNorm_le_of_ae_bound (p := ⊤)
      (G.measurable_sourceFn g).aestronglyMeasurable
      (Filter.Eventually.of_forall (G.norm_sourceFn_le g))
  · obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image Finset.univ (fun j : Fin G.K ↦ ‖g j‖)
      (Finset.univ_nonempty_iff.mpr G.nonempty_fin_K)
    have hnorm_eq : ‖g‖ = ‖g j‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg (g j))).mpr fun k ↦ hj_max k (Finset.mem_univ k))
      (norm_le_pi_norm g j)
    have hμ_ne : volume.restrict (G.rodBall j) ≠ 0 := by
      intro h0
      have hv : volume (G.rodBall j) = 0 := by
        simpa [Measure.restrict_apply_univ] using congrArg (fun μ ↦ μ Set.univ) h0
      exact (G.volume_rodBall_pos j).ne' hv
    have hae_const : G.sourceFn g =ᵐ[volume.restrict (G.rodBall j)] fun _ ↦ g j := by
      filter_upwards [ae_restrict_mem (G.measurableSet_rodBall j)] with x hx
      exact G.sourceFn_of_mem_rodBall g hx
    calc ENNReal.ofReal ‖g‖
        = ENNReal.ofReal ‖g j‖ := by rw [hnorm_eq]
      _ = eLpNorm (fun _ : EuclideanSpace ℝ (Fin 2) ↦ g j) ⊤
            (volume.restrict (G.rodBall j)) := by
          rw [eLpNorm_const (g j) ENNReal.top_ne_zero hμ_ne]
          simp [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
      _ = eLpNorm (G.sourceFn g) ⊤ (volume.restrict (G.rodBall j)) :=
          (eLpNorm_congr_ae hae_const).symm
      _ ≤ eLpNorm (G.sourceFn g) ⊤ (volume.restrict G.omegaBall) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono (G.rodBall_subset_omegaBall j) le_rfl)

/-- Exact $L^\infty(\Omega) = \ell^\infty$ norm identity for differences of `sourceFn`. -/
theorem eLpNorm_sourceFn_sub (f₁ f₂ : Fin G.K → ℝ) :
    eLpNorm (G.sourceFn f₁ - G.sourceFn f₂) ⊤ (volume.restrict G.omegaBall) =
      ENNReal.ofReal ‖f₁ - f₂‖ := by
  rw [G.sourceFn_sub_eq, G.eLpNorm_sourceFn]

/-- Exact $L^\infty(\Omega) = \ell^\infty$ norm identity for differences of `attenuationFn`
sharing the moderator attenuation $a_0$. -/
theorem eLpNorm_attenuationFn_sub (a₀ : ℝ) (a₁ a₂ : Fin G.K → ℝ) :
    eLpNorm (G.attenuationFn a₀ a₁ - G.attenuationFn a₀ a₂) ⊤ (volume.restrict G.omegaBall) =
      ENNReal.ofReal ‖a₁ - a₂‖ := by
  rw [G.attenuationFn_sub_eq, G.eLpNorm_sourceFn]

/-- Exact `ENNReal` identity equating `coeffDist` with the sum of $L^\infty(\Omega)$ distances of
`attenuationFn` and `sourceFn`. -/
theorem ofReal_coeffDist_eq_eLpNorm_add (a₀ : ℝ) (p q : (Fin G.K → ℝ) × (Fin G.K → ℝ)) :
    ENNReal.ofReal (coeffDist p q) =
      eLpNorm (G.attenuationFn a₀ p.1 - G.attenuationFn a₀ q.1) ⊤ (volume.restrict G.omegaBall) +
        eLpNorm (G.sourceFn p.2 - G.sourceFn q.2) ⊤ (volume.restrict G.omegaBall) := by
  rw [coeffDist_apply, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    G.eLpNorm_attenuationFn_sub, G.eLpNorm_sourceFn_sub]

/-- Real-valued identity equating `coeffDist` with the sum of `.toReal` $L^\infty(\Omega)$
distances of `attenuationFn` and `sourceFn`. -/
theorem coeffDist_eq_toReal_eLpNorm_add (a₀ : ℝ) (p q : (Fin G.K → ℝ) × (Fin G.K → ℝ)) :
    coeffDist p q =
      (eLpNorm (G.attenuationFn a₀ p.1 - G.attenuationFn a₀ q.1) ⊤
        (volume.restrict G.omegaBall)).toReal +
      (eLpNorm (G.sourceFn p.2 - G.sourceFn q.2) ⊤ (volume.restrict G.omegaBall)).toReal := by
  rw [G.eLpNorm_attenuationFn_sub, G.eLpNorm_sourceFn_sub,
    ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal (norm_nonneg _), coeffDist_apply]

end RodGeometry

section NonVacuity

/-- Concrete admissible parameter box on `sampleRodGeometry`
($a_0 = 1, a_{\min} = 1, a_{\max} = 3, f_{\min} = 0, f_{\max} = 2$). -/
noncomputable def sampleParameterBox : ParameterBox sampleRodGeometry where
  a₀ := 1
  aMin := 1
  aMax := 3
  fMin := 0
  fMax := 2
  a₀_pos := by norm_num
  aMin_pos := by norm_num
  aMin_le_aMax := by norm_num
  fMin_nonneg := by norm_num
  fMin_le_fMax := by norm_num

@[simp, grind =] theorem sampleParameterBox_a₀ : sampleParameterBox.a₀ = 1 := by rfl
@[simp, grind =] theorem sampleParameterBox_aMin : sampleParameterBox.aMin = 1 := by rfl
@[simp, grind =] theorem sampleParameterBox_aMax : sampleParameterBox.aMax = 3 := by rfl
@[simp, grind =] theorem sampleParameterBox_fMin : sampleParameterBox.fMin = 0 := by rfl
@[simp, grind =] theorem sampleParameterBox_fMax : sampleParameterBox.fMax = 2 := by rfl

/-- Concrete non-constant rod attenuation and source coefficient pair for `sampleRodGeometry`. -/
noncomputable def sampleCoeffs :
    (Fin sampleRodGeometry.K → ℝ) × (Fin sampleRodGeometry.K → ℝ) :=
  (fun j ↦ if j.val = 0 then 2 else 3, fun j ↦ if j.val = 0 then 1 else 2)

@[simp, grind =] theorem sampleCoeffs_fst_zero : sampleCoeffs.1 sampleRod₀ = 2 := by
  simp [sampleCoeffs]
@[simp, grind =] theorem sampleCoeffs_fst_one : sampleCoeffs.1 sampleRod₁ = 3 := by
  simp [sampleCoeffs]
@[simp, grind =] theorem sampleCoeffs_snd_zero : sampleCoeffs.2 sampleRod₀ = 1 := by
  simp [sampleCoeffs]
@[simp, grind =] theorem sampleCoeffs_snd_one : sampleCoeffs.2 sampleRod₁ = 2 := by
  simp [sampleCoeffs]

/-- Concrete membership verification `sampleCoeffs ∈ sampleParameterBox.coeffSet`. -/
theorem sampleCoeffs_mem_coeffSet : sampleCoeffs ∈ sampleParameterBox.coeffSet := by
  rw [ParameterBox.mem_coeffSet_iff]
  intro j
  dsimp [sampleCoeffs, sampleParameterBox]
  split_ifs <;> norm_num

end NonVacuity

end ParameterSpace

end Papers.arxiv_2610_26276
