module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Potthink, Jasmin Raissy, "Non-bulging
   Fatou components for transcendental skew-products", arXiv:2603.26202,
   https://arxiv.org/abs/2603.26202v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.FatouJulia
public import PaperLib.Dynamics.Complex.Multiplier.Basin

import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import PaperLib.Analysis.SeveralComplexVariables.Zalcman
import PaperLib.Dynamics.Complex.ClassK
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# One-Dimensional Fatou Components and Periodic Perturbation Wandering Domains

This module formalizes the choice-free one-dimensional Fatou component API, dynamical
classifications of Fatou components, immediate attracting basin containment, and Herman--Baker
wandering domains for periodic translation perturbations $f(z) = z + p(z) + T$, in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2603_26202.fatouComponentAt`,
  `Papers.arxiv_2603_26202.IsFatouComponent`,
  `Papers.arxiv_2603_26202.iterateFatouComponent`,
  `Papers.arxiv_2603_26202.IsPeriodicFatouComponent`,
  `Papers.arxiv_2603_26202.IsInvariantFatouComponent`,
  `Papers.arxiv_2603_26202.IsPreperiodicFatouComponent`,
  `Papers.arxiv_2603_26202.IsWanderingFatouComponent`: choice-free 1D Fatou component API and
  dynamical component classification predicates.
- `Papers.arxiv_2603_26202.fatouComponentAt_subset_attractingBasin`,
  `Papers.arxiv_2603_26202.fatouSet_add_periodic_shift`,
  `Papers.arxiv_2603_26202.wanderingDomains_of_periodic_perturbation`: immediate attracting basin
  containment, Fatou-set invariance under periodic translation perturbations, and Herman--Baker
  wandering domains for $f(z) = z + p(z) + T$.

## Source correspondence

Corresponds to Section 2 of
`main_wd-final.tex` (arXiv:2603.26202v1):
- Lines 225--231: `fatouComponentAt`, `IsFatouComponent`, `iterateFatouComponent`,
  `IsPeriodicFatouComponent`, `IsInvariantFatouComponent`, `IsPreperiodicFatouComponent`,
  `IsWanderingFatouComponent`.
- Lemma 2.1: `fatouSet_add_periodic_shift`,
  `wanderingDomains_of_periodic_perturbation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_26202

open Filter Function Metric Set Topology
open scoped ContDiff

/-! ### Part 1: One-Dimensional Fatou Components and Periodic Perturbations -/

section OneDimFatouComponents

/-- The connected component of the Fatou set $\mathcal{F}(f)$ containing $z \in \mathbb{C}$ (empty
when $z \notin \mathcal{F}(f)$). -/
noncomputable def fatouComponentAt (f : ℂ → ℂ) (z : ℂ) : Set ℂ :=
  connectedComponentIn (Dynamics.fatouSet f) z

/-- Definitional unfolding of `fatouComponentAt`. -/
theorem fatouComponentAt_def (f : ℂ → ℂ) (z : ℂ) :
    fatouComponentAt f z = connectedComponentIn (Dynamics.fatouSet f) z := rfl

/-- Membership characterization for `fatouComponentAt`. -/
@[simp, grind =]
theorem mem_fatouComponentAt_iff {f : ℂ → ℂ} {z w : ℂ} :
    w ∈ fatouComponentAt f z ↔ w ∈ connectedComponentIn (Dynamics.fatouSet f) z := Iff.rfl

/-- A subset $U \subseteq \mathbb{C}$ is a Fatou component of $f : \mathbb{C} \to \mathbb{C}$ if
$U$ is the connected component of $\mathcal{F}(f)$ around some point $z \in \mathcal{F}(f)$. -/
def IsFatouComponent (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ z ∈ Dynamics.fatouSet f, U = fatouComponentAt f z

/-- Definitional unfolding of `IsFatouComponent`. -/
theorem isFatouComponent_def (f : ℂ → ℂ) (U : Set ℂ) :
    IsFatouComponent f U = ∃ z ∈ Dynamics.fatouSet f, U = fatouComponentAt f z := rfl

/-- Unfolding characterization of `IsFatouComponent`. -/
@[simp, grind =]
theorem isFatouComponent_iff {f : ℂ → ℂ} {U : Set ℂ} :
    IsFatouComponent f U ↔ ∃ z ∈ Dynamics.fatouSet f, U = fatouComponentAt f z := Iff.rfl

/-- Choice-free $n$-th target Fatou component
$U_n = \bigcup_{z \in U} \mathrm{comp}_{\mathcal{F}(f)}(f^{[n]}(z))$ associated with
$U \subseteq \mathbb{C}$ and $n \in \mathbb{N}$. -/
noncomputable def iterateFatouComponent (f : ℂ → ℂ) (U : Set ℂ) (n : ℕ) : Set ℂ :=
  ⋃ z ∈ U, fatouComponentAt f (f^[n] z)

/-- Definitional unfolding of `iterateFatouComponent`. -/
theorem iterateFatouComponent_def (f : ℂ → ℂ) (U : Set ℂ) (n : ℕ) :
    iterateFatouComponent f U n = ⋃ z ∈ U, fatouComponentAt f (f^[n] z) := rfl

/-- Membership characterization for `iterateFatouComponent`. -/
@[simp, grind =]
theorem mem_iterateFatouComponent_iff {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ} {w : ℂ} :
    w ∈ iterateFatouComponent f U n ↔ ∃ z ∈ U, w ∈ fatouComponentAt f (f^[n] z) := by
  simp [iterateFatouComponent_def]

/-- A Fatou component $U$ of $f$ is periodic if $U_n = U$ for some positive integer $n \ge 1$. -/
def IsPeriodicFatouComponent (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsFatouComponent f U ∧ ∃ n : ℕ, 0 < n ∧ iterateFatouComponent f U n = U

/-- Definitional unfolding of `IsPeriodicFatouComponent`. -/
theorem isPeriodicFatouComponent_def (f : ℂ → ℂ) (U : Set ℂ) :
    IsPeriodicFatouComponent f U =
      (IsFatouComponent f U ∧ ∃ n : ℕ, 0 < n ∧ iterateFatouComponent f U n = U) := rfl

/-- Unfolding characterization of `IsPeriodicFatouComponent`. -/
@[simp, grind =]
theorem isPeriodicFatouComponent_iff {f : ℂ → ℂ} {U : Set ℂ} :
    IsPeriodicFatouComponent f U ↔
      IsFatouComponent f U ∧ ∃ n : ℕ, 0 < n ∧ iterateFatouComponent f U n = U := Iff.rfl

/-- A Fatou component $U$ of $f$ is invariant if $U_1 = U$. -/
def IsInvariantFatouComponent (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsFatouComponent f U ∧ iterateFatouComponent f U 1 = U

/-- Definitional unfolding of `IsInvariantFatouComponent`. -/
theorem isInvariantFatouComponent_def (f : ℂ → ℂ) (U : Set ℂ) :
    IsInvariantFatouComponent f U =
      (IsFatouComponent f U ∧ iterateFatouComponent f U 1 = U) := rfl

/-- Unfolding characterization of `IsInvariantFatouComponent`. -/
@[simp, grind =]
theorem isInvariantFatouComponent_iff {f : ℂ → ℂ} {U : Set ℂ} :
    IsInvariantFatouComponent f U ↔
      IsFatouComponent f U ∧ iterateFatouComponent f U 1 = U := Iff.rfl

/-- Every invariant Fatou component is a periodic Fatou component (of period $1$). -/
theorem IsInvariantFatouComponent.isPeriodicFatouComponent {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsInvariantFatouComponent f U) : IsPeriodicFatouComponent f U :=
  ⟨hU.1, 1, Nat.one_pos, hU.2⟩

/-- A Fatou component $U$ of $f$ is preperiodic if $U_n = U_m$ for some $n \ne m$. -/
def IsPreperiodicFatouComponent (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsFatouComponent f U ∧
    ∃ n m : ℕ, n ≠ m ∧ iterateFatouComponent f U n = iterateFatouComponent f U m

/-- Definitional unfolding of `IsPreperiodicFatouComponent`. -/
theorem isPreperiodicFatouComponent_def (f : ℂ → ℂ) (U : Set ℂ) :
    IsPreperiodicFatouComponent f U =
      (IsFatouComponent f U ∧
        ∃ n m : ℕ, n ≠ m ∧ iterateFatouComponent f U n = iterateFatouComponent f U m) := rfl

/-- Unfolding characterization of `IsPreperiodicFatouComponent`. -/
@[simp, grind =]
theorem isPreperiodicFatouComponent_iff {f : ℂ → ℂ} {U : Set ℂ} :
    IsPreperiodicFatouComponent f U ↔
      IsFatouComponent f U ∧
        ∃ n m : ℕ, n ≠ m ∧ iterateFatouComponent f U n = iterateFatouComponent f U m := Iff.rfl

/-- A Fatou component $U$ of $f$ is a wandering domain if $U_n \ne U_m$ for all $n \ne m$. -/
def IsWanderingFatouComponent (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsFatouComponent f U ∧
    ∀ n m : ℕ, n ≠ m → iterateFatouComponent f U n ≠ iterateFatouComponent f U m

/-- Definitional unfolding of `IsWanderingFatouComponent`. -/
theorem isWanderingFatouComponent_def (f : ℂ → ℂ) (U : Set ℂ) :
    IsWanderingFatouComponent f U =
      (IsFatouComponent f U ∧
        ∀ n m : ℕ, n ≠ m → iterateFatouComponent f U n ≠ iterateFatouComponent f U m) := rfl

/-- Unfolding characterization of `IsWanderingFatouComponent`. -/
@[simp, grind =]
theorem isWanderingFatouComponent_iff {f : ℂ → ℂ} {U : Set ℂ} :
    IsWanderingFatouComponent f U ↔
      IsFatouComponent f U ∧
        ∀ n m : ℕ, n ≠ m → iterateFatouComponent f U n ≠ iterateFatouComponent f U m := Iff.rfl

private lemma isOpen_connectedComponentIn_normed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) (x : E) :
    IsOpen (connectedComponentIn U x) := by
  rw [Metric.isOpen_iff]
  intro y hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y (connectedComponentIn_subset U x hy)
  refine ⟨r, hr, ?_⟩
  rw [connectedComponentIn_eq hy]
  exact (convex_ball y r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr) hball

/-- Every `fatouComponentAt f z` is an open subset of $\mathbb{C}$. -/
theorem isOpen_fatouComponentAt (f : ℂ → ℂ) (z : ℂ) : IsOpen (fatouComponentAt f z) :=
  isOpen_connectedComponentIn_normed (Dynamics.isOpen_fatouSet f) z

/-- Every `fatouComponentAt f z` is contained in `Dynamics.fatouSet f`. -/
theorem fatouComponentAt_subset_fatouSet (f : ℂ → ℂ) (z : ℂ) :
    fatouComponentAt f z ⊆ Dynamics.fatouSet f :=
  connectedComponentIn_subset (Dynamics.fatouSet f) z

/-- For $z \in \mathcal{F}(f)$, $z$ belongs to `fatouComponentAt f z`. -/
theorem mem_fatouComponentAt_self {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ Dynamics.fatouSet f) :
    z ∈ fatouComponentAt f z :=
  mem_connectedComponentIn hz

/-- For $z \in \mathcal{F}(f)$, `fatouComponentAt f z` is a Fatou component of $f$. -/
theorem isFatouComponent_fatouComponentAt {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ Dynamics.fatouSet f) :
    IsFatouComponent f (fatouComponentAt f z) :=
  ⟨z, hz, rfl⟩

/-- If $w \in \mathrm{fatouComponentAt}(f, z)$, then $\mathrm{fatouComponentAt}(f, w) =
\mathrm{fatouComponentAt}(f, z)$. -/
theorem fatouComponentAt_eq_of_mem {f : ℂ → ℂ} {z w : ℂ} (hw : w ∈ fatouComponentAt f z) :
    fatouComponentAt f w = fatouComponentAt f z :=
  (connectedComponentIn_eq hw).symm

/-- Every Fatou component is contained in the Fatou set. -/
theorem IsFatouComponent.subset_fatouSet {f : ℂ → ℂ} {U : Set ℂ} (hU : IsFatouComponent f U) :
    U ⊆ Dynamics.fatouSet f := by
  rcases hU with ⟨z, _, rfl⟩
  exact fatouComponentAt_subset_fatouSet f z

/-- Every Fatou component is open in $\mathbb{C}$. -/
theorem IsFatouComponent.isOpen {f : ℂ → ℂ} {U : Set ℂ} (hU : IsFatouComponent f U) : IsOpen U := by
  rcases hU with ⟨z, _, rfl⟩
  exact isOpen_fatouComponentAt f z

/-- Every Fatou component is nonempty. -/
theorem IsFatouComponent.nonempty {f : ℂ → ℂ} {U : Set ℂ} (hU : IsFatouComponent f U) :
    U.Nonempty := by
  rcases hU with ⟨z, hz, rfl⟩
  exact ⟨z, mem_fatouComponentAt_self hz⟩

/-- Every Fatou component is connected. -/
theorem IsFatouComponent.isConnected {f : ℂ → ℂ} {U : Set ℂ} (hU : IsFatouComponent f U) :
    IsConnected U := by
  rcases hU with ⟨z, hz, rfl⟩
  exact isConnected_connectedComponentIn_iff.mpr hz

/-- If $w$ lies in a Fatou component $U$ of $f$, then $U = \mathrm{fatouComponentAt}(f, w)$. -/
theorem IsFatouComponent.eq_fatouComponentAt {f : ℂ → ℂ} {U : Set ℂ} (hU : IsFatouComponent f U)
    {w : ℂ} (hw : w ∈ U) : U = fatouComponentAt f w := by
  rcases hU with ⟨_, _, rfl⟩
  exact (fatouComponentAt_eq_of_mem hw).symm

/-- Distinct Fatou components of $f$ are disjoint. -/
theorem IsFatouComponent.disjoint_of_ne {f : ℂ → ℂ} {U V : Set ℂ} (hU : IsFatouComponent f U)
    (hV : IsFatouComponent f V) (hne : U ≠ V) : Disjoint U V :=
  Set.disjoint_left.mpr fun _ hwU hwV ↦
    hne ((hU.eq_fatouComponentAt hwU).trans (hV.eq_fatouComponentAt hwV).symm)

/-- At $n = 0$, `iterateFatouComponent f U 0` recovers the Fatou component $U$. -/
theorem IsFatouComponent.iterateFatouComponent_zero {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsFatouComponent f U) : iterateFatouComponent f U 0 = U := by
  ext w
  simp only [mem_iterateFatouComponent_iff, Function.iterate_zero, id_eq]
  refine ⟨fun ⟨z, hzU, hw⟩ ↦ ?_,
    fun hwU ↦ ⟨w, hwU, mem_fatouComponentAt_self (hU.subset_fatouSet hwU)⟩⟩
  rwa [← hU.eq_fatouComponentAt hzU] at hw

/-- Every periodic Fatou component is preperiodic. -/
theorem IsPeriodicFatouComponent.isPreperiodicFatouComponent {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsPeriodicFatouComponent f U) : IsPreperiodicFatouComponent f U := by
  rcases hU with ⟨hUf, n, hn, hper⟩
  exact ⟨hUf, n, 0, hn.ne', hper.trans hUf.iterateFatouComponent_zero.symm⟩

/-- For a nonconstant entire function $f$, `iterateFatouComponent f U n` coincides with
`fatouComponentAt f (f^[n] z)` for any representative $z \in U$. -/
theorem iterateFatouComponent_eq_fatouComponentAt {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂) {U : Set ℂ} (hU : IsFatouComponent f U) (n : ℕ)
    {z : ℂ} (hz : z ∈ U) :
    iterateFatouComponent f U n = fatouComponentAt f (f^[n] z) := by
  have hmaps_n : MapsTo (f^[n]) (Dynamics.fatouSet f) (Dynamics.fatouSet f) :=
    (Dynamics.mapsTo_fatouSet_of_nonconstant hf hnc).iterate n
  have himg_sub : f^[n] '' U ⊆ fatouComponentAt f (f^[n] z) :=
    (hU.isConnected.isPreconnected.image (f^[n])
      (hf.iterate n).continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem (f^[n]) hz)
      (image_subset_iff.mpr (hU.subset_fatouSet.trans hmaps_n))
  ext w
  simp only [mem_iterateFatouComponent_iff]
  refine ⟨fun ⟨u, huU, hwu⟩ ↦ ?_, fun hw ↦ ⟨z, hz, hw⟩⟩
  rwa [fatouComponentAt_eq_of_mem (himg_sub (mem_image_of_mem (f^[n]) huU))] at hwu

/-- For a nonconstant entire function $f$ and a Fatou component $U$, `iterateFatouComponent f U n`
is a Fatou component of $f$ for every $n \in \mathbb{N}$. -/
theorem isFatouComponent_iterateFatouComponent {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂) {U : Set ℂ} (hU : IsFatouComponent f U) (n : ℕ) :
    IsFatouComponent f (iterateFatouComponent f U n) := by
  obtain ⟨z, hzU⟩ := hU.nonempty
  rw [iterateFatouComponent_eq_fatouComponentAt hf hnc hU n hzU]
  exact isFatouComponent_fatouComponentAt
    (((Dynamics.mapsTo_fatouSet_of_nonconstant hf hnc).iterate n) (hU.subset_fatouSet hzU))

/-- For a nonconstant entire function $f$ and a Fatou component $U$, $f^{[n]}(U)$ is contained in
`iterateFatouComponent f U n`. -/
theorem image_iterate_subset_iterateFatouComponent {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂) {U : Set ℂ} (hU : IsFatouComponent f U) (n : ℕ) :
    f^[n] '' U ⊆ iterateFatouComponent f U n := by
  rintro _ ⟨z, hzU, rfl⟩
  exact mem_iterateFatouComponent_iff.mpr ⟨z, hzU, mem_fatouComponentAt_self
    (((Dynamics.mapsTo_fatouSet_of_nonconstant hf hnc).iterate n) (hU.subset_fatouSet hzU))⟩

end OneDimFatouComponents

/-! ### Great Montel, Immediate Attracting Basins, and Herman–Baker Wandering Domains -/

section PeriodicPerturbationWanderingDomains

private lemma complexIsNormalFamilyOn_of_extendedNormalOn {ℱ : Set (ℂ → ℂ)} {U : Set ℂ}
    (hℱ : Dynamics.IsExtendedNormalOn ℱ U) {g : ℕ → ℂ → ℂ} (hg : ∀ n, g n ∈ ℱ) :
    Complex.IsNormalFamilyOn g U := by
  rw [Complex.isNormalFamilyOn_iff]
  intro ψ _
  obtain ⟨φ, hφ, ⟨h, hh_diff, hh_conv⟩ | hesc⟩ := hℱ (fun n ↦ g (ψ n)) fun n ↦ hg (ψ n)
  · exact ⟨φ, hφ, Or.inl ⟨h, hh_diff, hh_conv⟩⟩
  · exact ⟨φ, hφ, Or.inr fun M K hKU hK ↦ hesc K hKU hK M⟩

private lemma isExtendedNormalOn_of_subset_fatouSet {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {U : Set ℂ} (hUo : IsOpen U) (hUconn : IsPreconnected U) (hUf : U ⊆ Dynamics.fatouSet f) :
    Dynamics.IsExtendedNormalOn (Set.range fun n : ℕ ↦ f^[n]) U := by
  intro g hg
  have hg_diff : ∀ n, DifferentiableOn ℂ (g n) U := fun n ↦ by
    obtain ⟨k, hk⟩ := hg n
    exact hk ▸ (hf.iterate k).differentiableOn
  have hnorm : Complex.IsNormalFamilyOn g U := by
    rw [Complex.isNormalFamilyOn_iff_forall_isNormalFamilyAt hUo hUconn hg_diff]
    intro ζ₀ hζ₀
    obtain ⟨V, hVo, _, hζ₀V, hVext⟩ := Dynamics.mem_fatouSet_iff.mp (hUf hζ₀)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hUo.inter hVo) ζ₀ ⟨hζ₀, hζ₀V⟩
    exact ⟨r, hr, hball.trans inter_subset_left,
      complexIsNormalFamilyOn_of_extendedNormalOn (hVext.mono (hball.trans inter_subset_right)) hg⟩
  obtain ⟨φ, hφ, ⟨h, hh_diff, hh_conv⟩ | hdiv⟩ :=
    (Complex.isNormalFamilyOn_iff g U).mp hnorm id strictMono_id
  · exact ⟨φ, hφ, Or.inl ⟨h, hh_diff, hh_conv⟩⟩
  · exact ⟨φ, hφ, Or.inr fun K hKU hK M ↦ hdiv M K hKU hK⟩

private lemma isExtendedNormalOn_of_omits_two {U : Set ℂ} (hUo : IsOpen U)
    (hUconn : IsPreconnected U) {ℱ : Set (ℂ → ℂ)} {a b : ℂ} (hab : a ≠ b)
    (hℱ_diff : ∀ g ∈ ℱ, DifferentiableOn ℂ g U)
    (hℱ_omits : ∀ g ∈ ℱ, ∀ z ∈ U, g z ≠ a ∧ g z ≠ b) :
    Dynamics.IsExtendedNormalOn ℱ U := by
  intro g hg
  have hg_diff : ∀ n, DifferentiableOn ℂ (g n) U := fun n ↦ hℱ_diff (g n) (hg n)
  by_cases hnorm : Complex.IsNormalFamilyOn g U
  · obtain ⟨φ, hφ, ⟨h, hh_diff, hh_conv⟩ | hdiv⟩ :=
      (Complex.isNormalFamilyOn_iff g U).mp hnorm id strictMono_id
    · exact ⟨φ, hφ, Or.inl ⟨h, hh_diff, hh_conv⟩⟩
    · exact ⟨φ, hφ, Or.inr fun K hKU hK M ↦ hdiv M K hKU hK⟩
  · exfalso
    obtain ⟨_, φ, ζ, ρ, lim, _, _, _, _, _, hev_U, hlim_diff, hlim_nc, hlim_conv, _, _⟩ :=
      Complex.zalcman_lemma hUo hUconn hg_diff hnorm
    have hnc_pair : ∃ z w : ℂ, lim z ≠ lim w := by
      by_contra hall
      push Not at hall
      exact hlim_nc ⟨lim 0, fun z ↦ hall z 0⟩
    have hsub := Complex.subsingleton_compl_range_of_differentiable hlim_diff hnc_pair
    have hnot_both : ¬ (a ∈ (Set.range lim)ᶜ ∧ b ∈ (Set.range lim)ᶜ) :=
      fun ⟨ha, hb⟩ ↦ hab (hsub ha hb)
    have homit_lim : ∀ c : ℂ, (∀ n, ∀ z ∈ U, g n z ≠ c) → c ∈ (Set.range lim)ᶜ := by
      rintro c hc ⟨z₀, hz₀⟩
      have hnc_c : ¬ ∀ z : ℂ, lim z = c := by
        intro hall
        obtain ⟨z, w, hzw⟩ := hnc_pair
        exact hzw ((hall z).trans (hall w).symm)
      let R : ℝ := ‖z₀‖ + 2
      have hR : 0 < R := by positivity
      have hz₀B : z₀ ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff]
        linarith [norm_nonneg z₀]
      have hG_diff : ∀ᶠ k in atTop,
          DifferentiableOn ℂ (fun z ↦ g (φ k) (ζ k + (ρ k : ℂ) • z)) (ball (0 : ℂ) R) := by
        filter_upwards [hev_U R hR] with k hk z hz
        have hmem : ζ k + (ρ k : ℂ) • z ∈ U := hk z hz
        have hfat : DifferentiableAt ℂ (g (φ k)) (ζ k + (ρ k : ℂ) • z) :=
          (hg_diff (φ k) _ hmem).differentiableAt (hUo.mem_nhds hmem)
        have haff : DifferentiableAt ℂ (fun w : ℂ ↦ ζ k + (ρ k : ℂ) • w) z :=
          (differentiableAt_id.const_smul (ρ k : ℂ)).const_add (ζ k)
        exact (hfat.comp z haff).differentiableWithinAt
      have hev_eq := Complex.hurwitz_eventually_exists_eq isOpen_ball
        (convex_ball (0 : ℂ) R).isPreconnected hG_diff (hlim_conv.mono (subset_univ _))
        hz₀B hz₀ (fun hall ↦ hnc_c fun z ↦
          Complex.forall_eq_of_eventuallyEq_nhds_of_differentiableOn isOpen_univ
            isPreconnected_univ hlim_diff.differentiableOn (mem_univ (0 : ℂ))
            (Filter.mem_of_superset (ball_mem_nhds 0 hR) fun w hw ↦ hall w hw)
            z (mem_univ z)) one_pos
      obtain ⟨k, hkU, ⟨w, ⟨hwB, _⟩, hgw⟩⟩ := (hev_U R hR |>.and hev_eq).exists
      exact hc (φ k) (ζ k + (ρ k : ℂ) • w) (hkU w hwB) hgw
    exact hnot_both ⟨homit_lim a fun n z hz ↦ (hℱ_omits (g n) (hg n) z hz).1,
      homit_lim b fun n z hz ↦ (hℱ_omits (g n) (hg n) z hz).2⟩

/-- An attracting fixed point $z_0$ of an entire function $b : \mathbb{C} \to \mathbb{C}$ lies in
$\mathcal{F}(b)$, its Fatou component `fatouComponentAt b z₀` is contained in the attracting basin
`Dynamics.attractingBasin b z₀`, and $b$ maps `fatouComponentAt b z₀` into itself. -/
theorem fatouComponentAt_subset_attractingBasin {b : ℂ → ℂ} (hb : Differentiable ℂ b)
    {z₀ : ℂ} (hz₀ : Dynamics.IsAttractingFixedPt b z₀) :
    z₀ ∈ Dynamics.fatouSet b ∧
      IsFatouComponent b (fatouComponentAt b z₀) ∧
      fatouComponentAt b z₀ ⊆ Dynamics.attractingBasin b z₀ ∧
      b '' fatouComponentAt b z₀ ⊆ fatouComponentAt b z₀ := by
  have hmid1 : ‖deriv b z₀‖ < (‖deriv b z₀‖ + 1) / 2 := by linarith [hz₀.norm_deriv_lt_one]
  have hmid2 : (‖deriv b z₀‖ + 1) / 2 < 1 := by linarith [hz₀.norm_deriv_lt_one]
  obtain ⟨r, hr, hmaps_ball, _, _, hball_basin⟩ :=
    hz₀.exists_ball_mapsTo_and_norm_iterate_le hmid1 hmid2
  have hball_fatou : ball z₀ r ⊆ Dynamics.fatouSet b :=
    Dynamics.subset_fatouSet_of_mapsTo_bounded hb isOpen_ball isBounded_ball
      fun n ↦ hmaps_ball.iterate n
  have hz₀_fatou : z₀ ∈ Dynamics.fatouSet b := hball_fatou (mem_ball_self hr)
  have hU₀_comp : IsFatouComponent b (fatouComponentAt b z₀) :=
    isFatouComponent_fatouComponentAt hz₀_fatou
  let U₀ : Set ℂ := fatouComponentAt b z₀
  have hball_U₀ : ball z₀ r ⊆ U₀ :=
    (convex_ball z₀ r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr) hball_fatou
  have hU₀_basin : U₀ ⊆ Dynamics.attractingBasin b z₀ := by
    intro w hw
    rw [Dynamics.mem_attractingBasin_iff, Metric.tendsto_nhds]
    intro ε hε
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    obtain ⟨ψ, hψ, hψ_mem⟩ :=
      Filter.extraction_of_frequently_atTop (hnot.mono fun _ hn ↦ not_lt.mp hn)
    have hext : Dynamics.IsExtendedNormalOn (Set.range fun n : ℕ ↦ b^[n]) U₀ :=
      isExtendedNormalOn_of_subset_fatouSet hb hU₀_comp.isOpen
        hU₀_comp.isConnected.isPreconnected hU₀_comp.subset_fatouSet
    obtain ⟨φ, hφ, ⟨h, hh_diff, hh_conv⟩ | hesc⟩ :=
      hext (fun j ↦ b^[ψ j]) (fun j ↦ ⟨ψ j, rfl⟩)
    · have hconst_ball : ∀ z ∈ ball z₀ r, h z = z₀ := fun z hz ↦
        tendsto_nhds_unique (hh_conv.tendsto_at (hball_U₀ hz))
          ((Dynamics.mem_attractingBasin_iff.mp (hball_basin hz)).comp
            (hψ.comp hφ).tendsto_atTop)
      have hconst_U₀ : ∀ z ∈ U₀, h z = z₀ :=
        Complex.forall_eq_of_eventuallyEq_nhds_of_differentiableOn hU₀_comp.isOpen
          hU₀_comp.isConnected.isPreconnected hh_diff (mem_fatouComponentAt_self hz₀_fatou)
          (Filter.mem_of_superset (ball_mem_nhds z₀ hr) hconst_ball)
      have hw_lim : Tendsto (fun k ↦ b^[ψ (φ k)] w) atTop (𝓝 z₀) := by
        rw [← hconst_U₀ w hw]
        exact hh_conv.tendsto_at hw
      obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hw_lim) ε hε).exists
      exact (not_le_of_gt hk) (hψ_mem (φ k))
    · obtain ⟨k, hk⟩ := (hesc {z₀}
        (singleton_subset_iff.mpr (mem_fatouComponentAt_self hz₀_fatou))
        isCompact_singleton (‖z₀‖ + 1)).exists
      have hle : ‖z₀‖ + 1 ≤ ‖b^[ψ (φ k)] z₀‖ := hk z₀ (mem_singleton z₀)
      rw [hz₀.isFixedPt.iterate (ψ (φ k))] at hle
      linarith
  have himg_U₀ : b '' U₀ ⊆ U₀ := by
    by_cases hnc : ∃ z₁ z₂ : ℂ, b z₁ ≠ b z₂
    · have hmaps_f := Dynamics.mapsTo_fatouSet_of_nonconstant hb hnc
      have hsub_f : b '' U₀ ⊆ Dynamics.fatouSet b := by
        rintro _ ⟨w, hw, rfl⟩
        exact hmaps_f (hU₀_comp.subset_fatouSet hw)
      have himg := (hU₀_comp.isConnected.isPreconnected.image b
        hb.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem b (mem_fatouComponentAt_self hz₀_fatou)) hsub_f
      rwa [hz₀.isFixedPt.eq] at himg
    · push Not at hnc
      rintro _ ⟨w, _, rfl⟩
      rw [hnc w z₀, hz₀.isFixedPt.eq]
      exact mem_fatouComponentAt_self hz₀_fatou
  exact ⟨hz₀_fatou, hU₀_comp, hU₀_basin, himg_U₀⟩

/-- Iterate formula for a periodic perturbation shifted by its period: if $p$ is $T$-periodic, then
$(z \mapsto z + p(z) + T)^{[k]}(z) = (z \mapsto z + p(z))^{[k]}(z) + k T$ for all $k \in \mathbb{N}$
and $z \in \mathbb{C}$. -/
theorem iterate_add_periodic_shift {T : ℂ} {p : ℂ → ℂ} (hp_per : Function.Periodic p T)
    (k : ℕ) (z : ℂ) :
    (fun w ↦ w + p w + T)^[k] z = (fun w ↦ w + p w)^[k] z + (k : ℂ) * T := by
  have hp_nat : ∀ n : ℕ, ∀ w : ℂ, p (w + (n : ℂ) * T) = p w := fun n ↦ by
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      have heq : w + ((n + 1 : ℕ) : ℂ) * T = (w + (n : ℂ) * T) + T := by push_cast; ring
      rw [heq, hp_per, ih w]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hp_nat k]
    push_cast
    ring

private lemma periodic_int_mul {T : ℂ} {p : ℂ → ℂ} (hp_per : Function.Periodic p T)
    (n : ℤ) (z : ℂ) : p (z + (n : ℂ) * T) = p z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have heq : z + (((k : ℤ) + 1 : ℤ) : ℂ) * T = (z + ((k : ℤ) : ℂ) * T) + T := by
      push_cast; ring
    rw [heq, hp_per, ih]
  | pred k ih =>
    have heq : z + ((-(k : ℤ) : ℤ) : ℂ) * T = (z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * T) + T := by
      push_cast; ring
    rw [← ih, heq, hp_per]

private lemma nonempty_juliaSet_add_periodic_shift {T : ℂ} (hT : T ≠ 0) {p : ℂ → ℂ}
    (hp : Differentiable ℂ p) (hp_per : Function.Periodic p T) {z₀ : ℂ}
    (hz₀ : Dynamics.IsAttractingFixedPt (fun z ↦ z + p z) z₀) :
    (Dynamics.juliaSet (fun z ↦ z + p z + T)).Nonempty := by
  let b : ℂ → ℂ := fun z ↦ z + p z
  let f : ℂ → ℂ := fun z ↦ z + p z + T
  let g : ℂ → ℂ := fun z ↦ p z + T
  have hg_diff : Differentiable ℂ g := hp.add_const T
  have hderiv_p : deriv p z₀ ≠ 0 := by
    intro hd0
    have hdb : deriv b z₀ = 1 := by
      have hd : deriv b z₀ = deriv (fun w : ℂ ↦ w) z₀ + deriv p z₀ :=
        deriv_add differentiableAt_id (hp z₀)
      rw [hd, deriv_id'', hd0, add_zero]
    have hlt := hz₀.norm_deriv_lt_one
    rw [hdb, norm_one] at hlt
    linarith
  have hg_nc : ∃ z₁ z₂ : ℂ, g z₁ ≠ g z₂ := by
    by_contra hconst
    push Not at hconst
    have hp_const : p = fun _ ↦ p 0 := funext fun z ↦ by linear_combination hconst z 0
    rw [hp_const, deriv_const] at hderiv_p
    exact hderiv_p rfl
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hfatou_univ : Dynamics.fatouSet f = Set.univ :=
    compl_empty_iff.mp (by rw [Dynamics.compl_fatouSet, hemp])
  have hf_diff : Differentiable ℂ f := (differentiable_id.add hp).add_const T
  have hext_univ : Dynamics.IsExtendedNormalOn (Set.range fun n : ℕ ↦ f^[n]) Set.univ :=
    isExtendedNormalOn_of_subset_fatouSet hf_diff isOpen_univ isPreconnected_univ
      (by simp [hfatou_univ])
  have hz₀_iter : ∀ n : ℕ, f^[n] z₀ = z₀ + (n : ℂ) * T := fun n ↦ by
    rw [iterate_add_periodic_shift hp_per n z₀, hz₀.isFixedPt.iterate n]
  have hz₀_esc : Tendsto (fun n : ℕ ↦ ‖f^[n] z₀‖) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT
    obtain ⟨N, hN⟩ := exists_nat_gt ((max M 0 + ‖z₀‖) / ‖T‖)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hn_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hmul : max M 0 + ‖z₀‖ < (n : ℝ) * ‖T‖ :=
      (div_lt_iff₀ hT_pos).mp (hN.trans_le hn_le)
    have htri : ‖(n : ℂ) * T‖ ≤ ‖z₀ + (n : ℂ) * T‖ + ‖z₀‖ := by
      simpa [add_comm] using norm_add_le (z₀ + (n : ℂ) * T) (-z₀)
    rw [hz₀_iter n]
    rw [norm_mul, Complex.norm_natCast] at htri
    linarith [le_max_left M 0]
  have hno_periodic : ∀ (m : ℕ) (w : ℂ), 0 < m → f^[m] w ≠ w := by
    intro m w hm hper
    have hiter_m : ∀ k : ℕ, f^[m * k] w = w := fun k ↦ by
      rw [mul_comm, Function.iterate_mul]
      exact Function.IsPeriodicPt.iterate hper k
    obtain ⟨φ, hφ, ⟨h, _, hh_conv⟩ | hesc⟩ :=
      hext_univ (fun k ↦ f^[m * k]) (fun k ↦ ⟨m * k, rfl⟩)
    · have hsub_top : Tendsto (fun k ↦ ‖f^[m * φ k] z₀‖) atTop atTop :=
        hz₀_esc.comp ((tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hm) tendsto_id).comp
          hφ.tendsto_atTop)
      exact not_tendsto_nhds_of_tendsto_atTop hsub_top ‖h z₀‖
        (hh_conv.tendsto_at (mem_univ z₀)).norm
    · obtain ⟨k, hk⟩ :=
        (hesc {w} (subset_univ _) isCompact_singleton (‖w‖ + 1)).exists
      have hle : ‖w‖ + 1 ≤ ‖f^[m * φ k] w‖ := hk w (mem_singleton w)
      rw [hiter_m (φ k)] at hle
      linarith
  have hg_ne_zero : ∀ z : ℂ, g z ≠ 0 := fun z hz ↦
    hno_periodic 1 z Nat.one_pos (by simp [f, g, add_assoc, hz])
  have hg2_ne_zero : ∀ z : ℂ, g z + g (z + g z) ≠ 0 := fun z hz ↦
    hno_periodic 2 z (by norm_num) (by
      have hf2 : f^[2] z = (z + g z) + g (z + g z) := by
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f, g, add_assoc]
      rw [hf2]
      linear_combination hz)
  let q : ℂ → ℂ := fun z ↦ g (z + g z) / g z
  have hq_diff : Differentiable ℂ q :=
    (hg_diff.comp (differentiable_id.add hg_diff)).div hg_diff hg_ne_zero
  have hq_ne_zero : ∀ z : ℂ, q z ≠ 0 := fun z ↦
    div_ne_zero (hg_ne_zero (z + g z)) (hg_ne_zero z)
  have hq_ne_neg_one : ∀ z : ℂ, q z ≠ -1 := fun z hz ↦
    hg2_ne_zero z (by
      have hmul := (div_eq_iff (hg_ne_zero z)).mp hz
      linear_combination hmul)
  have hq_const : ∀ z w : ℂ, q z = q w := by
    by_contra hq_nc
    push Not at hq_nc
    have hsub := Complex.subsingleton_compl_range_of_differentiable hq_diff hq_nc
    have h0 : (0 : ℂ) ∈ (Set.range q)ᶜ := fun ⟨z, hz⟩ ↦ hq_ne_zero z hz
    have hm1 : (-1 : ℂ) ∈ (Set.range q)ᶜ := fun ⟨z, hz⟩ ↦ hq_ne_neg_one z hz
    exact absurd (hsub h0 hm1) (by norm_num)
  have hrange_g : Set.range g = {(0 : ℂ)}ᶜ := by
    rcases Complex.range_eq_univ_or_exists_eq_compl_singleton hg_diff hg_nc with huniv | ⟨c, hc⟩
    · exfalso
      have h0 : (0 : ℂ) ∈ Set.range g := by rw [huniv]; trivial
      obtain ⟨z, hz⟩ := h0
      exact hg_ne_zero z hz
    · have hc0 : c = 0 := by
        by_contra hc_ne
        have h0 : (0 : ℂ) ∈ Set.range g := by rw [hc]; exact Ne.symm hc_ne
        obtain ⟨z, hz⟩ := h0
        exact hg_ne_zero z hz
      rwa [hc0] at hc
  have hT_mem : T ∈ Set.range g := by rw [hrange_g]; exact hT
  obtain ⟨z_star, hz_star⟩ := hT_mem
  have hq_zstar : q z_star = 1 := by
    dsimp [q]
    rw [hz_star, show g (z_star + T) = g z_star from by simp [g, hp_per z_star], hz_star,
      div_self hT]
  have hg_feq : ∀ z : ℂ, g (z + g z) = g z := fun z ↦ by
    have hqz : q z = 1 := (hq_const z z_star).trans hq_zstar
    simpa [q, one_mul] using (div_eq_iff (hg_ne_zero z)).mp hqz
  have hderiv_feq : ∀ z : ℂ, deriv g (z + g z) * (1 + deriv g z) = deriv g z := fun z ↦ by
    have hin : HasDerivAt (fun w ↦ w + g w) (1 + deriv g z) z :=
      (hasDerivAt_id z).add (hg_diff z).hasDerivAt
    have hcomp := deriv_comp z (hg_diff (z + g z)) hin.differentiableAt
    rw [hin.deriv] at hcomp
    have heq_fn : g ∘ (fun w ↦ w + g w) = g := funext hg_feq
    rwa [heq_fn, eq_comm] at hcomp
  have hdg_ne_m1 : ∀ z : ℂ, deriv g z ≠ -1 := fun z hz ↦ by
    have h := hderiv_feq z
    rw [hz] at h
    norm_num at h
  have hdg_ne_mhalf : ∀ z : ℂ, deriv g z ≠ -(1 / 2 : ℂ) := fun z hz ↦ by
    have h := hderiv_feq z
    rw [hz] at h
    have h2 : deriv g (z + g z) = -1 := by linear_combination 2 * h
    exact hdg_ne_m1 (z + g z) h2
  have hdg_diff : Differentiable ℂ (deriv g) := hg_diff.deriv
  have hdg_const : ∀ z w : ℂ, deriv g z = deriv g w := by
    by_contra hdg_nc
    push Not at hdg_nc
    have hsub := Complex.subsingleton_compl_range_of_differentiable hdg_diff hdg_nc
    have hm1 : (-1 : ℂ) ∈ (Set.range (deriv g))ᶜ := fun ⟨z, hz⟩ ↦ hdg_ne_m1 z hz
    have hmh : (-(1 / 2 : ℂ)) ∈ (Set.range (deriv g))ᶜ := fun ⟨z, hz⟩ ↦ hdg_ne_mhalf z hz
    exact absurd (hsub hm1 hmh) (by norm_num)
  let c : ℂ := deriv g 0
  have hlin_zero : ∀ z : ℂ, deriv (fun w ↦ g w - c * w) z = 0 := fun z ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ c * w) (c * 1) z := (hasDerivAt_id z).const_mul c
    have hd : HasDerivAt (fun w ↦ g w - c * w) (deriv g z - c * 1) z :=
      (hg_diff z).hasDerivAt.sub h1
    rw [hd.deriv, mul_one, hdg_const z 0, sub_self]
  have hconst_sub := is_const_of_deriv_eq_zero (hg_diff.sub (differentiable_id.const_mul c))
    hlin_zero
  have hg_aff : ∀ z : ℂ, g z = c * z + g 0 := fun z ↦ by
    have h : g z - c * z = g 0 - c * 0 := hconst_sub z 0
    linear_combination h
  by_cases hc : c = 0
  · obtain ⟨z₁, z₂, hne⟩ := hg_nc
    exact hne (by rw [hg_aff z₁, hg_aff z₂, hc, zero_mul, zero_mul])
  · exact hg_ne_zero (-g 0 / c) (by
      rw [hg_aff]
      field_simp [hc]
      ring)

/-- **Fatou-set equality under periodic translation perturbation**: if $T \ne 0$, $p$ is an entire
$T$-periodic function, and $b(z) = z + p(z)$ has an attracting fixed point $z_0$, then
$f(z) = z + p(z) + T$ has the exact same Fatou set as $b$: $\mathcal{F}(f) = \mathcal{F}(b)$. -/
theorem fatouSet_add_periodic_shift {T : ℂ} (hT : T ≠ 0) {p : ℂ → ℂ}
    (hp : Differentiable ℂ p) (hp_per : Function.Periodic p T) {z₀ : ℂ}
    (hz₀ : Dynamics.IsAttractingFixedPt (fun z ↦ z + p z) z₀) :
    Dynamics.fatouSet (fun z ↦ z + p z + T) = Dynamics.fatouSet (fun z ↦ z + p z) := by
  let b : ℂ → ℂ := fun z ↦ z + p z
  let f : ℂ → ℂ := fun z ↦ z + p z + T
  have hb_diff : Differentiable ℂ b := differentiable_id.add hp
  have hf_diff : Differentiable ℂ f := hb_diff.add_const T
  have hb_conj : ∀ z : ℂ, 1 * b z + T = b (1 * z + T) := fun z ↦ by
    simp only [b, one_mul, hp_per z]; ring
  have hf_conj : ∀ z : ℂ, 1 * f z + T = f (1 * z + T) := fun z ↦ by
    simp only [f, one_mul, hp_per z]; ring
  have hb_nc : ∃ z₁ z₂ : ℂ, b z₁ ≠ b z₂ := ⟨z₀, z₀ + T, fun h ↦ hT (by
    have h1 := hb_conj z₀
    simp only [one_mul] at h1
    linear_combination h1 - h)⟩
  have hf_nc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂ := ⟨z₀, z₀ + T, fun h ↦ hT (by
    have h1 := hf_conj z₀
    simp only [one_mul] at h1
    linear_combination h1 - h)⟩
  have hb_per_J : ∀ (k : ℤ) (q : ℂ),
      q ∈ Dynamics.juliaSet b ↔ q + (k : ℂ) * T ∈ Dynamics.juliaSet b := by
    have hstep : ∀ q : ℂ, q ∈ Dynamics.juliaSet b ↔ q + T ∈ Dynamics.juliaSet b := fun q ↦ by
      have hpre := Dynamics.juliaSet_affine_conj (f := b) (g := b) (a := 1) (b := T)
        one_ne_zero hb_conj
      simpa [one_mul] using (Set.ext_iff.mp hpre q).symm
    intro k
    induction k using Int.induction_on with
    | zero => intro q; simp
    | succ n ih =>
      intro q
      have heq : q + (((n : ℤ) + 1 : ℤ) : ℂ) * T = (q + ((n : ℤ) : ℂ) * T) + T := by
        push_cast; ring
      rw [heq, ← hstep, ih]
    | pred n ih =>
      intro q
      have heq : q + ((-(n : ℤ) - 1 : ℤ) : ℂ) * T + T = q + ((-(n : ℤ) : ℤ) : ℂ) * T := by
        push_cast; ring
      rw [ih, hstep (q + ((-(n : ℤ) - 1 : ℤ) : ℂ) * T), heq]
  have hf_per_J : ∀ (k : ℤ) (q : ℂ),
      q ∈ Dynamics.juliaSet f ↔ q + (k : ℂ) * T ∈ Dynamics.juliaSet f := by
    have hstep : ∀ q : ℂ, q ∈ Dynamics.juliaSet f ↔ q + T ∈ Dynamics.juliaSet f := fun q ↦ by
      have hpre := Dynamics.juliaSet_affine_conj (f := f) (g := f) (a := 1) (b := T)
        one_ne_zero hf_conj
      simpa [one_mul] using (Set.ext_iff.mp hpre q).symm
    intro k
    induction k using Int.induction_on with
    | zero => intro q; simp
    | succ n ih =>
      intro q
      have heq : q + (((n : ℤ) + 1 : ℤ) : ℂ) * T = (q + ((n : ℤ) : ℂ) * T) + T := by
        push_cast; ring
      rw [heq, ← hstep, ih]
    | pred n ih =>
      intro q
      have heq : q + ((-(n : ℤ) - 1 : ℤ) : ℂ) * T + T = q + ((-(n : ℤ) : ℤ) : ℂ) * T := by
        push_cast; ring
      rw [ih, hstep (q + ((-(n : ℤ) - 1 : ℤ) : ℂ) * T), heq]
  have hz₀T_attr : Dynamics.IsAttractingFixedPt b (z₀ + T) := by
    refine ⟨?_, hb_diff (z₀ + T), ?_⟩
    · simp only [Function.IsFixedPt, b, hp_per z₀]
      linear_combination hz₀.isFixedPt.eq
    · have hdb : deriv b (z₀ + T) = deriv b z₀ := by
        have hcomp : b ∘ (fun z ↦ z + T) = (fun z ↦ z + T) ∘ b := funext fun z ↦ by
          simp only [Function.comp_apply, b, hp_per z]; ring
        have hd1 : HasDerivAt (b ∘ fun z ↦ z + T) (deriv b (z₀ + T)) z₀ := by
          simpa [mul_one] using ((hb_diff (z₀ + T)).hasDerivAt.comp z₀
            ((hasDerivAt_id z₀).add_const T))
        have hd2 : HasDerivAt ((fun z ↦ z + T) ∘ b) (deriv b z₀) z₀ := by
          simpa [one_mul] using (((hasDerivAt_id (b z₀)).add_const T).comp z₀
            (hb_diff z₀).hasDerivAt)
        rw [hcomp] at hd1
        exact hd1.unique hd2
      rw [hdb]
      exact hz₀.norm_deriv_lt_one
  have hJb_ne : (Dynamics.juliaSet b).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hFb_univ : Dynamics.fatouSet b = Set.univ :=
      compl_empty_iff.mp (by rw [Dynamics.compl_fatouSet, hemp])
    have hcomp_univ : fatouComponentAt b z₀ = Set.univ := by
      rw [fatouComponentAt_def, hFb_univ, connectedComponentIn_univ]
      exact PreconnectedSpace.connectedComponent_eq_univ z₀
    have hsub := (fatouComponentAt_subset_attractingBasin hb_diff hz₀).2.2.1
    rw [hcomp_univ] at hsub
    have hmem1 : z₀ + T ∈ Dynamics.attractingBasin b z₀ := hsub (mem_univ (z₀ + T))
    have hmem2 : z₀ + T ∈ Dynamics.attractingBasin b (z₀ + T) :=
      hz₀T_attr.isFixedPt.mem_attractingBasin
    exact Set.disjoint_left.mp
      (Dynamics.disjoint_attractingBasin (f := b)
        (show z₀ ≠ z₀ + T from fun h ↦ hT (by linear_combination -h)))
      hmem1 hmem2
  obtain ⟨q_b, hq_b⟩ := hJb_ne
  obtain ⟨q_f, hq_f⟩ := nonempty_juliaSet_add_periodic_shift hT hp hp_per hz₀
  change Dynamics.fatouSet f = Dynamics.fatouSet b
  refine Subset.antisymm ?_ ?_
  · intro w hw
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (Dynamics.isOpen_fatouSet f) w hw
    refine ⟨ball w r, isOpen_ball, (convex_ball w r).isConnected ⟨w, mem_ball_self hr⟩,
      mem_ball_self hr, isExtendedNormalOn_of_omits_two isOpen_ball (convex_ball w r).isPreconnected
        (a := q_f) (b := q_f + T) (fun h ↦ hT (by linear_combination -h)) ?_ ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact (hb_diff.iterate k).differentiableOn
    · rintro _ ⟨k, rfl⟩ z hz
      change b^[k] z ≠ q_f ∧ b^[k] z ≠ q_f + T
      have hzf : f^[k] z ∈ Dynamics.fatouSet f :=
        ((Dynamics.mapsTo_fatouSet_of_nonconstant hf_diff hf_nc).iterate k) (hball hz)
      have hrel : f^[k] z = b^[k] z + (k : ℂ) * T := iterate_add_periodic_shift hp_per k z
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · have hmemJ : f^[k] z ∈ Dynamics.juliaSet f := by
          have h := (hf_per_J (k : ℤ) q_f).mp hq_f
          have heq : q_f + ((k : ℤ) : ℂ) * T = f^[k] z := by
            rw [← h1, hrel]
            push_cast
            ring
          rwa [heq] at h
        exact Dynamics.mem_juliaSet_iff.mp hmemJ hzf
      · have hmemJ : f^[k] z ∈ Dynamics.juliaSet f := by
          have h := (hf_per_J ((k : ℤ) + 1) q_f).mp hq_f
          have heq : q_f + (((k : ℤ) + 1 : ℤ) : ℂ) * T = f^[k] z := by
            calc q_f + (((k : ℤ) + 1 : ℤ) : ℂ) * T = (q_f + T) + (k : ℂ) * T := by
                  push_cast; ring
              _ = b^[k] z + (k : ℂ) * T := by rw [← h2]
              _ = f^[k] z := hrel.symm
          rwa [heq] at h
        exact Dynamics.mem_juliaSet_iff.mp hmemJ hzf
  · intro w hw
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (Dynamics.isOpen_fatouSet b) w hw
    refine ⟨ball w r, isOpen_ball, (convex_ball w r).isConnected ⟨w, mem_ball_self hr⟩,
      mem_ball_self hr, isExtendedNormalOn_of_omits_two isOpen_ball (convex_ball w r).isPreconnected
        (a := q_b) (b := q_b + T) (fun h ↦ hT (by linear_combination -h)) ?_ ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact (hf_diff.iterate k).differentiableOn
    · rintro _ ⟨k, rfl⟩ z hz
      change f^[k] z ≠ q_b ∧ f^[k] z ≠ q_b + T
      have hzb : b^[k] z ∈ Dynamics.fatouSet b :=
        ((Dynamics.mapsTo_fatouSet_of_nonconstant hb_diff hb_nc).iterate k) (hball hz)
      have hrel : f^[k] z = b^[k] z + (k : ℂ) * T := iterate_add_periodic_shift hp_per k z
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · have hmemJ : b^[k] z ∈ Dynamics.juliaSet b := by
          have h := (hb_per_J (-(k : ℤ)) q_b).mp hq_b
          have heq : q_b + ((-(k : ℤ) : ℤ) : ℂ) * T = b^[k] z := by
            rw [← h1, hrel]
            push_cast
            ring
          rwa [heq] at h
        exact Dynamics.mem_juliaSet_iff.mp hmemJ hzb
      · have hmemJ : b^[k] z ∈ Dynamics.juliaSet b := by
          have h := (hb_per_J (1 - (k : ℤ)) q_b).mp hq_b
          have heq : q_b + ((1 - (k : ℤ) : ℤ) : ℂ) * T = b^[k] z := by
            calc q_b + ((1 - (k : ℤ) : ℤ) : ℂ) * T = (q_b + T) - (k : ℂ) * T := by
                  push_cast; ring
              _ = f^[k] z - (k : ℂ) * T := by rw [← h2]
              _ = b^[k] z := by rw [hrel]; ring
          rwa [heq] at h
        exact Dynamics.mem_juliaSet_iff.mp hmemJ hzb

/-- **Herman–Baker wandering domains of periodic perturbations**: let $T \in \mathbb{C} \setminus
\{0\}$, let $p : \mathbb{C} \to \mathbb{C}$ be a $T$-periodic entire function, and let
$f(z) = z + p(z) + T$. If $b(z) = z + p(z)$ has an attracting fixed point $z_0$ and
$U_0 = \mathrm{fatouComponentAt}(b, z_0)$ is its immediate basin of attraction, then the translates
$U_n = \{z + n T \mid z \in U_0\}$ ($n \in \mathbb{Z}$) are pairwise disjoint Fatou components of
$f$ satisfying $U_n = \mathrm{fatouComponentAt}(f, z_0 + n T)$, $f(U_n) \subseteq U_{n+1}$, and each
$U_n$ is a wandering Fatou component of $f$. -/
theorem wanderingDomains_of_periodic_perturbation {T : ℂ} (hT : T ≠ 0) {p : ℂ → ℂ}
    (hp : Differentiable ℂ p) (hp_per : Function.Periodic p T) {z₀ : ℂ}
    (hz₀ : Dynamics.IsAttractingFixedPt (fun z ↦ z + p z) z₀) :
    let b : ℂ → ℂ := fun z ↦ z + p z
    let f : ℂ → ℂ := fun z ↦ z + p z + T
    let U₀ : Set ℂ := fatouComponentAt b z₀
    let U : ℤ → Set ℂ := fun n ↦ (fun z ↦ z + (n : ℂ) * T) '' U₀
    (U₀ ⊆ Dynamics.attractingBasin b z₀) ∧
      (∀ n : ℤ, U n = fatouComponentAt f (z₀ + (n : ℂ) * T)) ∧
      (∀ n : ℤ, IsFatouComponent f (U n)) ∧
      Pairwise (fun n m : ℤ ↦ Disjoint (U n) (U m)) ∧
      (∀ n : ℤ, f '' U n ⊆ U (n + 1)) ∧
      (∀ (n : ℤ) (k : ℕ), iterateFatouComponent f (U n) k = U (n + k)) ∧
      (∀ n : ℤ, IsWanderingFatouComponent f (U n)) := by
  intro b f U₀ U
  have hb_diff : Differentiable ℂ b := differentiable_id.add hp
  have hf_diff : Differentiable ℂ f := hb_diff.add_const T
  obtain ⟨hz₀_Fb, _, hU₀_basin, hb_U₀⟩ := fatouComponentAt_subset_attractingBasin hb_diff hz₀
  have hfatou_eq : Dynamics.fatouSet f = Dynamics.fatouSet b :=
    fatouSet_add_periodic_shift hT hp hp_per hz₀
  have hf_conj_int : ∀ (n : ℤ) (z : ℂ), 1 * f z + (n : ℂ) * T = f (1 * z + (n : ℂ) * T) :=
    fun n z ↦ by simp only [f, one_mul, periodic_int_mul hp_per n z]; ring
  have hf_nc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂ := ⟨z₀, z₀ + T, fun h ↦ hT (by
    have h1 := hf_conj_int 1 z₀
    simp only [one_mul, Int.cast_one] at h1
    linear_combination h1 - h)⟩
  have hU₀_f : U₀ = fatouComponentAt f z₀ := by
    simp only [U₀, fatouComponentAt_def, hfatou_eq]
  have hUn_eq : ∀ n : ℤ, U n = fatouComponentAt f (z₀ + (n : ℂ) * T) := fun n ↦ by
    let τ : ℂ → ℂ := fun z ↦ z + (n : ℂ) * T
    let τ_inv : ℂ → ℂ := fun z ↦ z - (n : ℂ) * T
    have hτ_cont : Continuous τ := continuous_id.add continuous_const
    have hτ_inv_cont : Continuous τ_inv := continuous_id.sub continuous_const
    have hτ_Ff : τ '' Dynamics.fatouSet f = Dynamics.fatouSet f := by
      simpa [τ, one_mul] using
        Dynamics.image_fatouSet_affine_conj (f := f) (g := f) (a := 1) (b := (n : ℂ) * T)
          one_ne_zero (hf_conj_int n)
    have hτ_inv_Ff : τ_inv '' Dynamics.fatouSet f = Dynamics.fatouSet f := by
      have h := Dynamics.image_fatouSet_affine_conj (f := f) (g := f) (a := 1)
        (b := ((-n : ℤ) : ℂ) * T) one_ne_zero (hf_conj_int (-n))
      simpa [τ_inv, sub_eq_add_neg, neg_mul, one_mul] using h
    have hz₀_Ff : z₀ ∈ Dynamics.fatouSet f := hfatou_eq.symm ▸ hz₀_Fb
    have hsub1 : U n ⊆ fatouComponentAt f (z₀ + (n : ℂ) * T) := by
      have himg := hτ_cont.continuousOn.image_connectedComponentIn_subset hz₀_Ff
      rw [hτ_Ff] at himg
      simpa [U, τ, hU₀_f, fatouComponentAt_def] using himg
    have hsub2 : fatouComponentAt f (z₀ + (n : ℂ) * T) ⊆ U n := by
      have hz₀n_Ff : z₀ + (n : ℂ) * T ∈ Dynamics.fatouSet f := by
        rw [← hτ_Ff]
        exact ⟨z₀, hz₀_Ff, rfl⟩
      have himg := hτ_inv_cont.continuousOn.image_connectedComponentIn_subset hz₀n_Ff
      rw [hτ_inv_Ff] at himg
      intro w hw
      have hw' : τ_inv w ∈ fatouComponentAt f z₀ := by
        have hmem := himg (mem_image_of_mem τ_inv hw)
        simpa [τ_inv, fatouComponentAt_def] using hmem
      exact ⟨τ_inv w, hU₀_f.symm ▸ hw', by simp [τ_inv]⟩
    exact Subset.antisymm hsub1 hsub2
  have hUn_comp : ∀ n : ℤ, IsFatouComponent f (U n) := fun n ↦ by
    rw [hUn_eq n]
    refine isFatouComponent_fatouComponentAt ?_
    have hτ_Ff : (fun z ↦ 1 * z + (n : ℂ) * T) '' Dynamics.fatouSet f = Dynamics.fatouSet f :=
      Dynamics.image_fatouSet_affine_conj one_ne_zero (hf_conj_int n)
    rw [← hτ_Ff]
    exact ⟨z₀, hfatou_eq.symm ▸ hz₀_Fb, by simp⟩
  have hUn_basin : ∀ n : ℤ, U n ⊆ Dynamics.attractingBasin b (z₀ + (n : ℂ) * T) := by
    have hb_iter_shift : ∀ (k : ℕ) (n : ℤ) (z : ℂ),
        b^[k] (z + (n : ℂ) * T) = b^[k] z + (n : ℂ) * T := fun k n ↦ by
      have hb_shift : ∀ z : ℂ, b (z + (n : ℂ) * T) = b z + (n : ℂ) * T := fun z ↦ by
        simp only [b, periodic_int_mul hp_per n z]
        ring
      induction k with
      | zero => intro z; simp
      | succ k ih => intro z; rw [Function.iterate_succ_apply', ih, hb_shift,
          Function.iterate_succ_apply']
    rintro n _ ⟨z, hz, rfl⟩
    rw [Dynamics.mem_attractingBasin_iff]
    simpa [hb_iter_shift _ n z] using
      (Dynamics.mem_attractingBasin_iff.mp (hU₀_basin hz)).add_const ((n : ℂ) * T)
  have hdisj : Pairwise (fun n m : ℤ ↦ Disjoint (U n) (U m)) := fun n m hnm ↦ by
    have hpt_ne : z₀ + (n : ℂ) * T ≠ z₀ + (m : ℂ) * T := fun h ↦ hnm (by
      have hmul : ((n : ℂ) - (m : ℂ)) * T = 0 := by linear_combination h
      have hsub0 : (n : ℂ) - (m : ℂ) = 0 := (mul_eq_zero.mp hmul).resolve_right hT
      exact Int.cast_injective (sub_eq_zero.mp hsub0))
    exact (Dynamics.disjoint_attractingBasin (f := b) hpt_ne).mono (hUn_basin n) (hUn_basin m)
  have hmaps_succ : ∀ n : ℤ, f '' U n ⊆ U (n + 1) := by
    rintro n _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hfz : f (z + (n : ℂ) * T) = b z + ((n + 1 : ℤ) : ℂ) * T := by
      simp only [f, b, periodic_int_mul hp_per n z]
      push_cast
      ring
    rw [hfz]
    exact ⟨b z, hb_U₀ (mem_image_of_mem b hz), rfl⟩
  have hiter_eq : ∀ (n : ℤ) (k : ℕ), iterateFatouComponent f (U n) k = U (n + k) := fun n k ↦ by
    have hz₀n_mem : z₀ + (n : ℂ) * T ∈ U n := ⟨z₀, mem_fatouComponentAt_self hz₀_Fb, rfl⟩
    rw [iterateFatouComponent_eq_fatouComponentAt hf_diff hf_nc (hUn_comp n) k hz₀n_mem]
    have hfk : f^[k] (z₀ + (n : ℂ) * T) = z₀ + ((n + k : ℤ) : ℂ) * T := by
      rw [iterate_add_periodic_shift hp_per k (z₀ + (n : ℂ) * T)]
      have hb_fix : b (z₀ + (n : ℂ) * T) = z₀ + (n : ℂ) * T := by
        simp only [b, periodic_int_mul hp_per n z₀]
        linear_combination hz₀.isFixedPt.eq
      rw [Function.IsFixedPt.iterate hb_fix k]
      push_cast
      ring
    rw [hfk, ← hUn_eq (n + k)]
  have hwand : ∀ n : ℤ, IsWanderingFatouComponent f (U n) := fun n ↦ by
    refine ⟨hUn_comp n, fun k m hkm heq ↦ ?_⟩
    rw [hiter_eq n k, hiter_eq n m] at heq
    have hdisj_km : Disjoint (U (n + k)) (U (n + m)) :=
      hdisj (by omega)
    rw [heq, disjoint_self] at hdisj_km
    exact (hUn_comp (n + m)).nonempty.ne_empty hdisj_km
  exact ⟨hU₀_basin, hUn_eq, hUn_comp, hdisj, hmaps_succ, hiter_eq, hwand⟩

end PeriodicPerturbationWanderingDomains

end Papers.arxiv_2603_26202
