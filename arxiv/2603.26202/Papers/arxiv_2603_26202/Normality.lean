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

public import Mathlib.Geometry.Manifold.HasGroupoid
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Manifold.IsManifold.Pi

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.MFDeriv.Pi

/-!
# Compactification Embeddings and Higher-Dimensional Normal Families

This module formalizes compact-uniform convergence into topological spaces, locally uniform
divergence to $\infty$, canonical embeddings of $\mathbb{C}^n$ into $\mathbf{P}_n\mathbb{C}$
and $(\widehat{\mathbb{C}})^n$, $\widehat{\mathbb{C}^n}$-, $\mathbf{P}_n\mathbb{C}$-, and
$(\widehat{\mathbb{C}})^n$-normality on complex manifolds, and the limit dichotomy and inclusion
relations on connected complex manifolds, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_26202.TendstoUniformlyOnCompacts`,
  `Papers.arxiv_2603_26202.TendstoLocallyUniformlyCobounded`,
  `Papers.arxiv_2603_26202.toProjectiveSpace`,
  `Papers.arxiv_2603_26202.toProductSphere`,
  `Papers.arxiv_2603_26202.IsOnePointNormal`,
  `Papers.arxiv_2603_26202.IsProjectiveNormal`,
  `Papers.arxiv_2603_26202.IsProductSphereNormal`: compact-uniform convergence, escape to
  $\infty$, compactification embeddings, and higher-dimensional normal family definitions.
- `Papers.arxiv_2603_26202.projective_limit_dichotomy`,
  `Papers.arxiv_2603_26202.productSphere_limit_dichotomy`,
  `Papers.arxiv_2603_26202.IsProjectiveNormal.isOnePointNormal`,
  `Papers.arxiv_2603_26202.IsProductSphereNormal.isOnePointNormal`: limit dichotomies and
  normality inclusion relations on connected complex manifolds.

## Source correspondence

Corresponds to Section 2 of
`main_wd-final.tex` (arXiv:2603.26202v1):
- Definitions 2.2--2.4 (lines 256--277): `IsOnePointNormal`, `IsProjectiveNormal`,
  `IsProductSphereNormal`.
- Lemma 2.7: `projective_limit_dichotomy`,
  `productSphere_limit_dichotomy`, `IsProjectiveNormal.isOnePointNormal`,
  `IsProductSphereNormal.isOnePointNormal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_26202

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

/-! ### Part 2: Compactification Embeddings and Higher-Dimensional Normality -/

section HigherDimNormality

/-- Compact-uniform convergence of a sequence $g : \mathbb{N} \to X \to Y$ to $\Phi : X \to Y$ into
any topological space $Y$, formulated uniformly via neighborhoods of the diagonal
$\Delta_Y \subseteq Y \times Y$: on every compact $K \subseteq X$ and for every neighborhood
$W \in \mathcal{N}_s(\Delta_Y)$, eventually $(\Phi(x), g_k(x)) \in W$ for all $x \in K$. When $Y$
carries a uniform structure (or is compact Hausdorff), this coincides with standard uniform
convergence on compact subsets. -/
def TendstoUniformlyOnCompacts {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : ℕ → X → Y) (Φ : X → Y) : Prop :=
  ∀ K : Set X, IsCompact K → ∀ W ∈ 𝓝ˢ (diagonal Y), ∀ᶠ k in atTop, ∀ x ∈ K, (Φ x, g k x) ∈ W

/-- Definitional unfolding of `TendstoUniformlyOnCompacts`. -/
theorem tendstoUniformlyOnCompacts_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : ℕ → X → Y) (Φ : X → Y) :
    TendstoUniformlyOnCompacts g Φ =
      ∀ K : Set X, IsCompact K →
        ∀ W ∈ 𝓝ˢ (diagonal Y), ∀ᶠ k in atTop, ∀ x ∈ K, (Φ x, g k x) ∈ W := rfl

/-- Unfolding characterization of `TendstoUniformlyOnCompacts`. -/
@[simp, grind =]
theorem tendstoUniformlyOnCompacts_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : ℕ → X → Y} {Φ : X → Y} :
    TendstoUniformlyOnCompacts g Φ ↔
      ∀ K : Set X, IsCompact K →
        ∀ W ∈ 𝓝ˢ (diagonal Y), ∀ᶠ k in atTop, ∀ x ∈ K, (Φ x, g k x) ∈ W := Iff.rfl

/-- `TendstoUniformlyOnCompacts` passes to subsequences along any strictly monotone index map. -/
theorem TendstoUniformlyOnCompacts.comp_strictMono {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {g : ℕ → X → Y} {Φ : X → Y} (hg : TendstoUniformlyOnCompacts g Φ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoUniformlyOnCompacts (fun k ↦ g (φ k)) Φ :=
  fun K hK W hW ↦ hφ.tendsto_atTop.eventually (hg K hK W hW)

/-- Precomposing with a continuous map $f : Z \to X$ preserves `TendstoUniformlyOnCompacts`. -/
theorem TendstoUniformlyOnCompacts.comp_continuous {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {g : ℕ → X → Y} {Φ : X → Y}
    (hg : TendstoUniformlyOnCompacts g Φ) {f : Z → X} (hf : Continuous f) :
    TendstoUniformlyOnCompacts (fun k ↦ g k ∘ f) (Φ ∘ f) := by
  intro K hK W hW
  filter_upwards [hg (f '' K) (hK.image hf) W hW] with k hk z hz
  exact hk (f z) (mem_image_of_mem f hz)

/-- Postcomposing with a continuous map $h : Y \to W'$ preserves `TendstoUniformlyOnCompacts`. -/
theorem TendstoUniformlyOnCompacts.postcomp_continuous {X Y W' : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace W'] {g : ℕ → X → Y} {Φ : X → Y}
    (hg : TendstoUniformlyOnCompacts g Φ) {h : Y → W'} (hh : Continuous h) :
    TendstoUniformlyOnCompacts (fun k ↦ h ∘ g k) (h ∘ Φ) := by
  intro K hK U hU
  have hpre : Prod.map h h ⁻¹' U ∈ 𝓝ˢ (diagonal Y) :=
    (hh.prodMap hh).tendsto_nhdsSet (fun _ hy ↦ congrArg h hy) hU
  filter_upwards [hg K hK _ hpre] with k hk x hx
  exact hk x hx

/-- `TendstoUniformlyOnCompacts` implies pointwise convergence at every $x \in X$. -/
theorem TendstoUniformlyOnCompacts.tendsto_at {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T1Space Y] {g : ℕ → X → Y} {Φ : X → Y}
    (hg : TendstoUniformlyOnCompacts g Φ) (x : X) :
    Tendsto (fun k ↦ g k x) atTop (𝓝 (Φ x)) := by
  rw [_root_.tendsto_nhds]
  intro U hUo hxU
  have hdiag : (Set.univ : Set Y) ×ˢ U ∪ ({Φ x}ᶜ ×ˢ Set.univ) ∈ 𝓝ˢ (diagonal Y) := by
    rw [mem_nhdsSet_iff_forall]
    rintro ⟨y₁, y₂⟩ (rfl : y₁ = y₂)
    refine IsOpen.mem_nhds
      ((isOpen_univ.prod hUo).union (isOpen_compl_singleton.prod isOpen_univ)) ?_
    by_cases hy : y₁ = Φ x
    · exact Or.inl ⟨trivial, hy ▸ hxU⟩
    · exact Or.inr ⟨hy, trivial⟩
  filter_upwards [hg {x} isCompact_singleton _ hdiag] with k hk
  rcases hk x (mem_singleton x) with ⟨_, hmem⟩ | ⟨hne, _⟩
  · exact hmem
  · exact (hne rfl).elim

/-- For any compact uniform space $Y$, `TendstoUniformlyOnCompacts` is equivalent to uniform
convergence on every compact subset $K \subseteq X$. -/
theorem tendstoUniformlyOnCompacts_iff_compact_uniform {X Y : Type*} [TopologicalSpace X]
    [UniformSpace Y] [CompactSpace Y] {g : ℕ → X → Y} {Φ : X → Y} :
    TendstoUniformlyOnCompacts g Φ ↔
      ∀ K : Set X, IsCompact K → TendstoUniformlyOn g Φ atTop K := by
  simp only [tendstoUniformlyOnCompacts_iff, nhdsSet_diagonal_eq_uniformity, TendstoUniformlyOn]

/-- For a uniform target $Y$, `TendstoUniformlyOnCompacts` implies uniform convergence on every
compact subset $K \subseteq X$. -/
theorem TendstoUniformlyOnCompacts.tendstoUniformlyOn {X Y : Type*} [TopologicalSpace X]
    [UniformSpace Y] {g : ℕ → X → Y} {Φ : X → Y} (h : TendstoUniformlyOnCompacts g Φ) :
    ∀ K : Set X, IsCompact K → TendstoUniformlyOn g Φ atTop K :=
  fun K hK W hW ↦ h K hK W (nhdsSet_diagonal_le_uniformity hW)

/-- For a metric target $Y$ and a continuous limit $\Phi : X \to Y$, uniform convergence on every
compact subset $K \subseteq X$ implies `TendstoUniformlyOnCompacts`. -/
theorem tendstoUniformlyOnCompacts_of_tendstoUniformlyOn {X Y : Type*} [TopologicalSpace X]
    [MetricSpace Y] {g : ℕ → X → Y} {Φ : X → Y} (hΦ : Continuous Φ)
    (h : ∀ K : Set X, IsCompact K → TendstoUniformlyOn g Φ atTop K) :
    TendstoUniformlyOnCompacts g Φ := by
  intro K hK W hW
  have hcomp : IsCompact (Φ '' K) := hK.image hΦ
  let φ : Y → ℝ := fun y ↦ 1
  have hpts : ∀ q ∈ Φ '' K, ∃ ε > 0, ball q ε ×ˢ ball q ε ⊆ W := fun q _ ↦ by
    have hqW : W ∈ 𝓝 (q, q) := nhds_le_nhdsSet (mem_diagonal q) hW
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hqW
    obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := hqW
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.mem_nhds_iff.mp hU₁
    obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.mem_nhds_iff.mp hU₂
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ hsub ?_⟩
    exact ⟨hb₁ (ball_subset_ball (min_le_left _ _) ha),
      hb₂ (ball_subset_ball (min_le_right _ _) hb)⟩
  choose δ hδ_pos hδ_sub using hpts
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun q : Φ '' K ↦ ball q.1 (δ q.1 q.2 / 2))
    (fun _ ↦ isOpen_ball)
    (fun q hq ↦ mem_iUnion.mpr ⟨⟨q, hq⟩, mem_ball_self (half_pos (hδ_pos q hq))⟩)
  by_cases ht_emp : t.Nonempty
  · let ε₀ : ℝ := t.inf' ht_emp (fun q ↦ δ q.1 q.2 / 2)
    have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff ht_emp).mpr fun q _ ↦ half_pos (hδ_pos q.1 q.2)
    have hunif := Metric.tendstoUniformlyOn_iff.mp (h K hK) ε₀ hε₀_pos
    filter_upwards [hunif] with k hk x hx
    obtain ⟨q, hqt, hxq⟩ := mem_iUnion₂.mp (ht (mem_image_of_mem Φ hx))
    have hx_ball : Φ x ∈ ball q.1 (δ q.1 q.2) :=
      ball_subset_ball (half_le_self (hδ_pos q.1 q.2).le) hxq
    have hgk_dist : g k x ∈ ball q.1 (δ q.1 q.2) := by
      rw [Metric.mem_ball, dist_comm]
      have h1 : dist (Φ x) (g k x) < ε₀ := hk x hx
      have h2 : ε₀ ≤ δ q.1 q.2 / 2 := Finset.inf'_le (fun p ↦ δ p.1 p.2 / 2) hqt
      have h3 : dist q.1 (Φ x) < δ q.1 q.2 / 2 := by simpa [dist_comm] using hxq
      calc dist q.1 (g k x) ≤ dist q.1 (Φ x) + dist (Φ x) (g k x) := dist_triangle _ _ _
        _ < δ q.1 q.2 / 2 + δ q.1 q.2 / 2 := add_lt_add_of_lt_of_le h3 (h1.le.trans h2)
        _ = δ q.1 q.2 := add_halves _
    exact hδ_sub q.1 q.2 ⟨hx_ball, hgk_dist⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at ht_emp
    have hK_emp : K = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hmem := ht (mem_image_of_mem Φ hx)
      simp [ht_emp] at hmem
    subst hK_emp
    simp

/-- On a locally compact space $X$, `TendstoLocallyUniformly g Φ atTop` into a metric space $Y$
coincides with `TendstoUniformlyOnCompacts g Φ` when the limit $\Phi$ is continuous. -/
theorem tendstoUniformlyOnCompacts_iff_tendstoLocallyUniformly {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [MetricSpace Y] {g : ℕ → X → Y} {Φ : X → Y} (hΦ : Continuous Φ) :
    TendstoUniformlyOnCompacts g Φ ↔ TendstoLocallyUniformly g Φ atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  refine ⟨fun h K hK ↦ ?_, fun h ↦ tendstoUniformlyOnCompacts_of_tendstoUniformlyOn hΦ h⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let W : Set (Y × Y) := {p | dist p.1 p.2 < ε}
  have hW : W ∈ 𝓝ˢ (diagonal Y) := by
    rw [mem_nhdsSet_iff_forall]
    rintro ⟨y₁, y₂⟩ (rfl : y₁ = y₂)
    exact (isOpen_lt continuous_dist continuous_const).mem_nhds (by simp [hε])
  exact h K hK W hW

/-- Locally uniform divergence to $\infty$ on compact subsets of $X$ for maps into
$\mathbb{C}^n = \mathrm{EuclideanSpace}\;\mathbb{C}\;(\mathrm{Fin}\;n)$. -/
def TendstoLocallyUniformlyCobounded {X : Type*} [TopologicalSpace X] {n : ℕ}
    (g : ℕ → X → EuclideanSpace ℂ (Fin n)) : Prop :=
  ∀ K : Set X, IsCompact K → ∀ M : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K, M ≤ ‖g k x‖

/-- Definitional unfolding of `TendstoLocallyUniformlyCobounded`. -/
theorem tendstoLocallyUniformlyCobounded_def {X : Type*} [TopologicalSpace X] {n : ℕ}
    (g : ℕ → X → EuclideanSpace ℂ (Fin n)) :
    TendstoLocallyUniformlyCobounded g =
      ∀ K : Set X, IsCompact K → ∀ M : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K, M ≤ ‖g k x‖ := rfl

/-- Unfolding characterization of `TendstoLocallyUniformlyCobounded`. -/
@[simp, grind =]
theorem tendstoLocallyUniformlyCobounded_iff {X : Type*} [TopologicalSpace X] {n : ℕ}
    {g : ℕ → X → EuclideanSpace ℂ (Fin n)} :
    TendstoLocallyUniformlyCobounded g ↔
      ∀ K : Set X, IsCompact K → ∀ M : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K, M ≤ ‖g k x‖ := Iff.rfl

/-- `TendstoLocallyUniformlyCobounded` passes to subsequences along strictly monotone maps. -/
theorem TendstoLocallyUniformlyCobounded.comp_strictMono {X : Type*} [TopologicalSpace X] {n : ℕ}
    {g : ℕ → X → EuclideanSpace ℂ (Fin n)} (hg : TendstoLocallyUniformlyCobounded g)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoLocallyUniformlyCobounded (fun k ↦ g (φ k)) :=
  fun K hK M ↦ hφ.tendsto_atTop.eventually (hg K hK M)

/-- Precomposing with a continuous map $f : Z \to X$ preserves
`TendstoLocallyUniformlyCobounded`. -/
theorem TendstoLocallyUniformlyCobounded.comp_continuous {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {n : ℕ} {g : ℕ → X → EuclideanSpace ℂ (Fin n)}
    (hg : TendstoLocallyUniformlyCobounded g) {f : Z → X} (hf : Continuous f) :
    TendstoLocallyUniformlyCobounded (fun k ↦ g k ∘ f) := by
  intro K hK M
  filter_upwards [hg (f '' K) (hK.image hf) M] with k hk z hz
  exact hk (f z) (mem_image_of_mem f hz)

/-- Locally uniform divergence to $\infty$ on compacts is equivalent to compact-uniform convergence
to $\infty \in \mathrm{OnePoint}(\mathrm{EuclideanSpace}\;\mathbb{C}\;(\mathrm{Fin}\;n))$. -/
theorem tendstoLocallyUniformlyCobounded_iff_tendstoOnePointInfty {X : Type*}
    [TopologicalSpace X] {n : ℕ} {g : ℕ → X → EuclideanSpace ℂ (Fin n)} :
    TendstoLocallyUniformlyCobounded g ↔
      TendstoUniformlyOnCompacts
        (fun k x ↦ (g k x : OnePoint (EuclideanSpace ℂ (Fin n))))
        (fun _ ↦ (OnePoint.infty : OnePoint (EuclideanSpace ℂ (Fin n)))) := by
  let E := EuclideanSpace ℂ (Fin n)
  constructor
  · intro hdiv K hK W hW
    obtain ⟨U, hU_sub, hUo, hinftyU⟩ := mem_nhds_iff.mp
      (nhds_le_nhdsSet (mem_diagonal (OnePoint.infty : OnePoint E)) hW)
    obtain ⟨V₁, V₂, hV₁o, hV₂o, h₁, h₂, hprod⟩ :=
      isOpen_prod_iff.mp hUo (OnePoint.infty : OnePoint E) (OnePoint.infty : OnePoint E)
        hinftyU
    have hV₂_nhds : V₂ ∈ 𝓝 (OnePoint.infty : OnePoint E) := hV₂o.mem_nhds h₂
    obtain ⟨C, ⟨_, hCcpt⟩, hCsub⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hV₂_nhds
    obtain ⟨R, hR⟩ := hCcpt.isBounded.subset_closedBall (0 : E)
    filter_upwards [hdiv K hK (max R 0 + 1)] with k hk x hx
    have hnotC : g k x ∉ C := fun hmem ↦ by
      have hle : ‖g k x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hmem
      have hge := hk x hx
      linarith [le_max_left R 0]
    have hmemV₂ : (g k x : OnePoint E) ∈ V₂ :=
      hCsub (Or.inl (mem_image_of_mem _ hnotC))
    exact hU_sub (hprod ⟨h₁, hmemV₂⟩)
  · intro hconv K hK M
    let B : Set E := closedBall (0 : E) (max M 0)
    let U_inf : Set (OnePoint E) := (((↑) : E → OnePoint E) '' B)ᶜ
    have hU_open : IsOpen U_inf := by
      rw [OnePoint.isOpen_iff_of_mem (by simp [U_inf])]
      have hpre : ((↑) : E → OnePoint E) ⁻¹' U_inf = Bᶜ := by
        ext z; simp [U_inf]
      have hpre_c : (((↑) : E → OnePoint E) ⁻¹' U_inf)ᶜ = B := by
        rw [hpre, compl_compl]
      rw [hpre_c]
      exact ⟨isClosed_closedBall, isCompact_closedBall (0 : E) (max M 0)⟩
    let W : Set (OnePoint E × OnePoint E) :=
      (U_inf ×ˢ U_inf) ∪ (({(OnePoint.infty : OnePoint E)}ᶜ : Set (OnePoint E)) ×ˢ Set.univ)
    have hW : W ∈ 𝓝ˢ (diagonal (OnePoint E)) := by
      rw [mem_nhdsSet_iff_forall]
      rintro ⟨y₁, y₂⟩ (rfl : y₁ = y₂)
      refine IsOpen.mem_nhds
        ((hU_open.prod hU_open).union
          (OnePoint.isClosed_infty.isOpen_compl.prod isOpen_univ)) ?_
      induction y₁ using OnePoint.rec with
      | infty =>
        have hmem : (OnePoint.infty : OnePoint E) ∈ U_inf := by simp [U_inf]
        exact Or.inl ⟨hmem, hmem⟩
      | coe z => exact Or.inr ⟨OnePoint.coe_ne_infty z, trivial⟩
    filter_upwards [hconv K hK W hW] with k hk x hx
    rcases hk x hx with ⟨_, hgk⟩ | ⟨habs, _⟩
    · have hnotB : g k x ∉ B := fun hmemB ↦ hgk ⟨g k x, hmemB, rfl⟩
      have hlt : max M 0 < ‖g k x‖ := by
        simpa [B, mem_closedBall, dist_zero_right, not_le] using hnotB
      exact (le_max_left M 0).trans hlt.le
    · exact False.elim (habs rfl)

/-- Standard affine chart embedding $\iota_{\mathbf{P}_n} : \mathbb{C}^n \to \mathbf{P}_n\mathbb{C}$
sending $z \in \mathrm{EuclideanSpace}\;\mathbb{C}\;(\mathrm{Fin}\;n)$ to
$[z_0 : \dots : z_{n-1} : 1]$ via the homogeneous chart `affineChart (Fin.last n)`. -/
noncomputable def toProjectiveSpace (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    TauCeti.ComplexProjectiveSpace n :=
  (TauCeti.ComplexProjectiveSpace.affineChart (Fin.last n)).symm z.ofLp

/-- Definitional unfolding of `toProjectiveSpace`. -/
theorem toProjectiveSpace_def (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    toProjectiveSpace n z =
      (TauCeti.ComplexProjectiveSpace.affineChart (Fin.last n)).symm z.ofLp := rfl

/-- Pointwise evaluation of `toProjectiveSpace` as `affineParam (Fin.last n) z.ofLp`. -/
@[simp, grind =]
theorem toProjectiveSpace_apply (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    toProjectiveSpace n z =
      TauCeti.ComplexProjectiveSpace.affineParam (Fin.last n) z.ofLp :=
  TauCeti.ComplexProjectiveSpace.affineChart_symm_apply (Fin.last n) z.ofLp

/-- Image of `toProjectiveSpace n` lies in the standard affine open `affineOpen (Fin.last n)`. -/
theorem toProjectiveSpace_mem_affineOpen (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    toProjectiveSpace n z ∈ TauCeti.ComplexProjectiveSpace.affineOpen (Fin.last n) := by
  simp [toProjectiveSpace_apply]

/-- Reading `toProjectiveSpace n z` in `affineChart (Fin.last n)` recovers `z.ofLp`. -/
@[simp]
theorem affineChart_last_toProjectiveSpace (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    TauCeti.ComplexProjectiveSpace.affineChart (Fin.last n)
        (TauCeti.ComplexProjectiveSpace.affineParam (Fin.last n) z.ofLp) = z.ofLp := by
  rw [← toProjectiveSpace_apply]
  exact (TauCeti.ComplexProjectiveSpace.affineChart (Fin.last n)).right_inv
    (TauCeti.ComplexProjectiveSpace.affineChart_target (Fin.last n) ▸ mem_univ z.ofLp)

/-- `toProjectiveSpace n` is injective. -/
theorem toProjectiveSpace_injective (n : ℕ) : Function.Injective (toProjectiveSpace n) := by
  intro z w h
  have hchart := congrArg (TauCeti.ComplexProjectiveSpace.affineChart (Fin.last n)) h
  simp only [toProjectiveSpace_apply, affineChart_last_toProjectiveSpace] at hchart
  exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).injective hchart

/-- `toProjectiveSpace n` is holomorphic (`MDifferentiable`). -/
theorem mdifferentiable_toProjectiveSpace (n : ℕ) :
    MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ, Fin n → ℂ) (toProjectiveSpace n) := by
  have hchart : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
      (TauCeti.ComplexProjectiveSpace.affineChart (Fin.last n)).symm :=
    (TauCeti.ComplexProjectiveSpace.contMDiff_affineChart_symm (Fin.last n) 1).mdifferentiable
      one_ne_zero
  have hcle : MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ, Fin n → ℂ)
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).differentiable.mdifferentiable
  exact hchart.comp hcle

/-- `toProjectiveSpace n` is continuous. -/
theorem continuous_toProjectiveSpace (n : ℕ) : Continuous (toProjectiveSpace n) :=
  (mdifferentiable_toProjectiveSpace n).continuous

/-- Coordinatewise embedding $\iota_{(\widehat{\mathbb{C}})^n} : \mathbb{C}^n \to
(\widehat{\mathbb{C}})^n$ sending $z \in \mathrm{EuclideanSpace}\;\mathbb{C}\;(\mathrm{Fin}\;n)$ to
$i \mapsto (z_i : \mathrm{OnePoint}\;\mathbb{C})$. -/
def toProductSphere (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) : Fin n → OnePoint ℂ :=
  fun i ↦ (z i : OnePoint ℂ)

/-- Definitional unfolding of `toProductSphere`. -/
theorem toProductSphere_def (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    toProductSphere n z = fun i ↦ (z i : OnePoint ℂ) := rfl

/-- Coordinatewise evaluation of `toProductSphere`. -/
@[simp, grind =]
theorem toProductSphere_apply (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    toProductSphere n z i = (z i : OnePoint ℂ) := rfl

/-- `toProductSphere n` is injective. -/
theorem toProductSphere_injective (n : ℕ) : Function.Injective (toProductSphere n) := by
  intro z w h
  ext i
  exact OnePoint.coe_injective (congrFun h i)

/-- `toProductSphere n` is holomorphic (`MDifferentiable`) into the product complex manifold
$(\widehat{\mathbb{C}})^n$. -/
theorem mdifferentiable_toProductSphere (n : ℕ) :
    MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin n))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℂ)) (toProductSphere n) := by
  rw [mdifferentiable_pi_iff]
  intro i z
  change MDifferentiableAt 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ)
    (fun x ↦ ((fun w : EuclideanSpace ℂ (Fin n) ↦ w i) x : OnePoint ℂ)) z
  rw [OnePoint.mdifferentiableAt_coe_comp_iff, mdifferentiableAt_iff_differentiableAt]
  exact (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).differentiableAt

/-- `toProductSphere n` is continuous. -/
theorem continuous_toProductSphere (n : ℕ) : Continuous (toProductSphere n) :=
  continuous_pi fun i ↦ OnePoint.continuous_coe.comp (PiLp.continuous_apply 2 _ i)

/-- **$\widehat{\mathbb{C}^n}$-normality** on a complex manifold $X$ modelled on $E$: a family
$\mathcal{F} \subseteq \mathrm{Hol}(X, \mathbb{C}^n)$ is $\widehat{\mathbb{C}^n}$-normal if every
sequence in $\mathcal{F}$ either diverges locally uniformly to $\infty$ on compact subsets of $X$ or
admits a strictly monotone subsequence converging uniformly on compact subsets to a holomorphic map
$\Phi : X \to \mathbb{C}^n$. Note that passing to a subsequence in the escape branch is equivalent
by quantifying over all sequences in $\mathcal{F}$; we include both equivalent formulations via
`isOnePointNormal_iff_subseq`. -/
def IsOnePointNormal (E : Type*) {X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] (n : ℕ)
    (ℱ : Set (X → EuclideanSpace ℂ (Fin n))) : Prop :=
  ∀ g : ℕ → X → EuclideanSpace ℂ (Fin n), (∀ k, g k ∈ ℱ) →
    TendstoLocallyUniformlyCobounded g ∨
      ∃ (φ : ℕ → ℕ) (Φ : X → EuclideanSpace ℂ (Fin n)),
        StrictMono φ ∧
        MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) Φ ∧
        TendstoUniformlyOnCompacts (fun k ↦ g (φ k)) Φ

/-- Definitional unfolding of `IsOnePointNormal`. -/
theorem isOnePointNormal_def (E : Type*) {X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] (n : ℕ)
    (ℱ : Set (X → EuclideanSpace ℂ (Fin n))) :
    IsOnePointNormal E n ℱ =
      ∀ g : ℕ → X → EuclideanSpace ℂ (Fin n), (∀ k, g k ∈ ℱ) →
        TendstoLocallyUniformlyCobounded g ∨
          ∃ (φ : ℕ → ℕ) (Φ : X → EuclideanSpace ℂ (Fin n)),
            StrictMono φ ∧
            MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) Φ ∧
            TendstoUniformlyOnCompacts (fun k ↦ g (φ k)) Φ := rfl

/-- Unfolding characterization of `IsOnePointNormal`. -/
@[simp, grind =]
theorem isOnePointNormal_iff (E : Type*) {X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ}
    {ℱ : Set (X → EuclideanSpace ℂ (Fin n))} :
    IsOnePointNormal E n ℱ ↔
      ∀ g : ℕ → X → EuclideanSpace ℂ (Fin n), (∀ k, g k ∈ ℱ) →
        TendstoLocallyUniformlyCobounded g ∨
          ∃ (φ : ℕ → ℕ) (Φ : X → EuclideanSpace ℂ (Fin n)),
            StrictMono φ ∧
            MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) Φ ∧
            TendstoUniformlyOnCompacts (fun k ↦ g (φ k)) Φ := Iff.rfl

/-- Subsequence characterization of `IsOnePointNormal`: a family $\mathcal{F}$ is
$\widehat{\mathbb{C}^n}$-normal (in Wu's sense) if and only if every sequence in $\mathcal{F}$ has a
strictly monotone subsequence that either converges uniformly on compact subsets to a holomorphic
map $X \to \mathbb{C}^n$ or diverges uniformly to $\infty$ on compact subsets. -/
theorem isOnePointNormal_iff_subseq (E : Type*) {X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X] {n : ℕ}
    {ℱ : Set (X → EuclideanSpace ℂ (Fin n))} :
    IsOnePointNormal E n ℱ ↔
      ∀ g : ℕ → X → EuclideanSpace ℂ (Fin n), (∀ k, g k ∈ ℱ) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ((∃ Φ : X → EuclideanSpace ℂ (Fin n),
              MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) Φ ∧
              TendstoUniformlyOnCompacts (fun k ↦ g (φ k)) Φ) ∨
            TendstoLocallyUniformlyCobounded (fun k ↦ g (φ k))) := by
  constructor
  · intro hℱ g hg
    rcases hℱ g hg with hdiv | ⟨φ, Φ, hφ, hΦ, hconv⟩
    · exact ⟨id, strictMono_id, Or.inr hdiv⟩
    · exact ⟨φ, hφ, Or.inl ⟨Φ, hΦ, hconv⟩⟩
  · intro hsub g hg
    by_cases hdiv : TendstoLocallyUniformlyCobounded g
    · exact Or.inl hdiv
    · right
      rw [tendstoLocallyUniformlyCobounded_iff] at hdiv
      push Not at hdiv
      obtain ⟨K, hK, M, hfreq⟩ := hdiv
      have hfreq' : ∃ᶠ k in atTop, ¬ ∀ x ∈ K, M ≤ ‖g k x‖ := by
        simpa [not_forall] using hfreq
      obtain ⟨ψ, hψ, hψ_not⟩ := Filter.extraction_of_frequently_atTop hfreq'
      obtain ⟨φ, hφ, ⟨Φ, hΦ, hconv⟩ | hesc⟩ := hsub (fun k ↦ g (ψ k)) fun k ↦ hg (ψ k)
      · exact ⟨ψ ∘ φ, Φ, hψ.comp hφ, hΦ, hconv⟩
      · exfalso
        obtain ⟨k, hk⟩ := (hesc K hK M).exists
        exact hψ_not (φ k) hk

/-- **$\mathbf{P}_n\mathbb{C}$-normality** on a complex manifold $X$ modelled on $E$: a family
$\mathcal{F} \subseteq \mathrm{Hol}(X, \mathbb{C}^n)$ is $\mathbf{P}_n\mathbb{C}$-normal if every
sequence in $\mathcal{F}$ admits a strictly monotone subsequence whose projective embeddings
converge uniformly on compact subsets of $X$ to a holomorphic map
$\Phi : X \to \mathbf{P}_n\mathbb{C}$. -/
def IsProjectiveNormal (E : Type*) {X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] (n : ℕ)
    (ℱ : Set (X → EuclideanSpace ℂ (Fin n))) : Prop :=
  ∀ g : ℕ → X → EuclideanSpace ℂ (Fin n), (∀ k, g k ∈ ℱ) →
    ∃ (φ : ℕ → ℕ) (Φ : X → TauCeti.ComplexProjectiveSpace n),
      StrictMono φ ∧
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) Φ ∧
      TendstoUniformlyOnCompacts (fun k ↦ toProjectiveSpace n ∘ g (φ k)) Φ

/-- Definitional unfolding of `IsProjectiveNormal`. -/
theorem isProjectiveNormal_def (E : Type*) {X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] (n : ℕ)
    (ℱ : Set (X → EuclideanSpace ℂ (Fin n))) :
    IsProjectiveNormal E n ℱ =
      ∀ g : ℕ → X → EuclideanSpace ℂ (Fin n), (∀ k, g k ∈ ℱ) →
        ∃ (φ : ℕ → ℕ) (Φ : X → TauCeti.ComplexProjectiveSpace n),
          StrictMono φ ∧
          MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) Φ ∧
          TendstoUniformlyOnCompacts (fun k ↦ toProjectiveSpace n ∘ g (φ k)) Φ := rfl

/-- Unfolding characterization of `IsProjectiveNormal`. -/
@[simp, grind =]
theorem isProjectiveNormal_iff (E : Type*) {X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ}
    {ℱ : Set (X → EuclideanSpace ℂ (Fin n))} :
    IsProjectiveNormal E n ℱ ↔
      ∀ g : ℕ → X → EuclideanSpace ℂ (Fin n), (∀ k, g k ∈ ℱ) →
        ∃ (φ : ℕ → ℕ) (Φ : X → TauCeti.ComplexProjectiveSpace n),
          StrictMono φ ∧
          MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) Φ ∧
          TendstoUniformlyOnCompacts (fun k ↦ toProjectiveSpace n ∘ g (φ k)) Φ := Iff.rfl

/-- **$(\widehat{\mathbb{C}})^n$-normality** on a complex manifold $X$ modelled on $E$: a family
$\mathcal{F} \subseteq \mathrm{Hol}(X, \mathbb{C}^n)$ is $(\widehat{\mathbb{C}})^n$-normal if every
sequence in $\mathcal{F}$ admits a strictly monotone subsequence whose coordinatewise Riemann-sphere
embeddings converge uniformly on compact subsets of $X$ to a holomorphic map
$\Phi : X \to (\widehat{\mathbb{C}})^n$. -/
def IsProductSphereNormal (E : Type*) {X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] (n : ℕ)
    (ℱ : Set (X → EuclideanSpace ℂ (Fin n))) : Prop :=
  ∀ g : ℕ → X → EuclideanSpace ℂ (Fin n), (∀ k, g k ∈ ℱ) →
    ∃ (φ : ℕ → ℕ) (Φ : X → Fin n → OnePoint ℂ),
      StrictMono φ ∧
      MDifferentiable 𝓘(ℂ, E) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℂ)) Φ ∧
      TendstoUniformlyOnCompacts (fun k ↦ toProductSphere n ∘ g (φ k)) Φ

/-- Definitional unfolding of `IsProductSphereNormal`. -/
theorem isProductSphereNormal_def (E : Type*) {X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X] (n : ℕ)
    (ℱ : Set (X → EuclideanSpace ℂ (Fin n))) :
    IsProductSphereNormal E n ℱ =
      ∀ g : ℕ → X → EuclideanSpace ℂ (Fin n), (∀ k, g k ∈ ℱ) →
        ∃ (φ : ℕ → ℕ) (Φ : X → Fin n → OnePoint ℂ),
          StrictMono φ ∧
          MDifferentiable 𝓘(ℂ, E) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℂ)) Φ ∧
          TendstoUniformlyOnCompacts (fun k ↦ toProductSphere n ∘ g (φ k)) Φ := rfl

/-- Unfolding characterization of `IsProductSphereNormal`. -/
@[simp, grind =]
theorem isProductSphereNormal_iff (E : Type*) {X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X] {n : ℕ}
    {ℱ : Set (X → EuclideanSpace ℂ (Fin n))} :
    IsProductSphereNormal E n ℱ ↔
      ∀ g : ℕ → X → EuclideanSpace ℂ (Fin n), (∀ k, g k ∈ ℱ) →
        ∃ (φ : ℕ → ℕ) (Φ : X → Fin n → OnePoint ℂ),
          StrictMono φ ∧
          MDifferentiable 𝓘(ℂ, E) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℂ)) Φ ∧
          TendstoUniformlyOnCompacts (fun k ↦ toProductSphere n ∘ g (φ k)) Φ := Iff.rfl

/-- Subfamily monotonicity of `IsOnePointNormal`. -/
theorem IsOnePointNormal.mono_family {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ}
    {ℱ 𝒢 : Set (X → EuclideanSpace ℂ (Fin n))} (hℱ : IsOnePointNormal E n ℱ) (h𝒢ℱ : 𝒢 ⊆ ℱ) :
    IsOnePointNormal E n 𝒢 :=
  fun g hg ↦ hℱ g fun k ↦ h𝒢ℱ (hg k)

/-- Subfamily monotonicity of `IsProjectiveNormal`. -/
theorem IsProjectiveNormal.mono_family {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ}
    {ℱ 𝒢 : Set (X → EuclideanSpace ℂ (Fin n))} (hℱ : IsProjectiveNormal E n ℱ) (h𝒢ℱ : 𝒢 ⊆ ℱ) :
    IsProjectiveNormal E n 𝒢 :=
  fun g hg ↦ hℱ g fun k ↦ h𝒢ℱ (hg k)

/-- Subfamily monotonicity of `IsProductSphereNormal`. -/
theorem IsProductSphereNormal.mono_family {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ}
    {ℱ 𝒢 : Set (X → EuclideanSpace ℂ (Fin n))} (hℱ : IsProductSphereNormal E n ℱ) (h𝒢ℱ : 𝒢 ⊆ ℱ) :
    IsProductSphereNormal E n 𝒢 :=
  fun g hg ↦ hℱ g fun k ↦ h𝒢ℱ (hg k)

end HigherDimNormality

/-! ### Part 3: Normality Inclusion Relations and Limit Dichotomy on Complex Manifolds -/

section NormalityRelations

private lemma tendstoUniformlyOn_postcomp_continuousOn {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [UniformSpace Z]
    {g : ℕ → X → Y} {Φ : X → Y} (hconv : TendstoUniformlyOnCompacts g Φ)
    {U : Set Y} (hUo : IsOpen U) {φ : Y → Z} (hφ : ContinuousOn φ U)
    {K : Set X} (hK : IsCompact K) (hΦK : MapsTo Φ K U) (hΦ_cont : Continuous Φ) :
    (∀ᶠ k in atTop, ∀ x ∈ K, g k x ∈ U) ∧
      TendstoUniformlyOn (fun k ↦ φ ∘ g k) (φ ∘ Φ) atTop K := by
  classical
  have hL : IsCompact (Φ '' K) := hK.image hΦ_cont
  have hL_cl : IsClosed (Φ '' K) := hL.isClosed
  have hLU : Φ '' K ⊆ U := image_subset_iff.mpr hΦK
  have hmem_U : ∀ᶠ k in atTop, ∀ x ∈ K, g k x ∈ U := by
    let W₀ : Set (Y × Y) := (U ×ˢ U) ∪ ((Φ '' K)ᶜ ×ˢ Set.univ)
    have hW₀ : W₀ ∈ 𝓝ˢ (diagonal Y) := by
      rw [mem_nhdsSet_iff_forall]
      rintro ⟨y₁, y₂⟩ (rfl : y₁ = y₂)
      refine IsOpen.mem_nhds ((hUo.prod hUo).union (hL_cl.isOpen_compl.prod isOpen_univ)) ?_
      by_cases hy : y₁ ∈ Φ '' K
      · exact Or.inl ⟨hLU hy, hLU hy⟩
      · exact Or.inr ⟨hy, trivial⟩
    filter_upwards [hconv K hK W₀ hW₀] with k hk x hx
    rcases hk x hx with ⟨_, hgk⟩ | ⟨hnot, _⟩
    · exact hgk
    · exact False.elim (hnot (mem_image_of_mem Φ hx))
  refine ⟨hmem_U, ?_⟩
  rw [TendstoUniformlyOn]
  intro V hV
  obtain ⟨V₀, hV₀_ent, hV₀_op, hV₀_sub⟩ := comp_open_symm_mem_uniformity_sets hV
  have hpt : ∀ q ∈ Φ '' K, ∃ B : Set Y, IsOpen B ∧ q ∈ B ∧ B ⊆ U ∧
      ∀ y ∈ B, (φ q, φ y) ∈ V₀ := by
    intro q hq
    have hcont : ContinuousAt φ q := hφ.continuousAt (hUo.mem_nhds (hLU hq))
    have hpre : φ ⁻¹' {z | (φ q, z) ∈ V₀} ∈ 𝓝 q :=
      hcont.preimage_mem_nhds
        ((hV₀_op.preimage (continuous_const.prodMk continuous_id)).mem_nhds
          (refl_mem_uniformity hV₀_ent))
    obtain ⟨B, hB_sub, hBo, hqB⟩ :=
      mem_nhds_iff.mp (Filter.inter_mem (hUo.mem_nhds (hLU hq)) hpre)
    exact ⟨B, hBo, hqB, hB_sub.trans inter_subset_left, fun y hy ↦ (hB_sub hy).2⟩
  choose B hBo hqB hBU hBV₀ using hpt
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover (fun q : Φ '' K ↦ B q.1 q.2)
    (fun q ↦ hBo q.1 q.2) (fun q hq ↦ mem_iUnion.mpr ⟨⟨q, hq⟩, hqB q hq⟩)
  let W_cov : Set (Y × Y) :=
    (⋃ q ∈ t, B q.1 q.2 ×ˢ B q.1 q.2) ∪ ((Φ '' K)ᶜ ×ˢ Set.univ)
  have hW_cov : W_cov ∈ 𝓝ˢ (diagonal Y) := by
    rw [mem_nhdsSet_iff_forall]
    rintro ⟨y₁, y₂⟩ (rfl : y₁ = y₂)
    refine IsOpen.mem_nhds
      ((isOpen_biUnion fun q _ ↦ (hBo q.1 q.2).prod (hBo q.1 q.2)).union
        (hL_cl.isOpen_compl.prod isOpen_univ)) ?_
    by_cases hy : y₁ ∈ Φ '' K
    · obtain ⟨q, hqt, hyB⟩ := mem_iUnion₂.mp (ht hy)
      exact Or.inl (mem_biUnion hqt ⟨hyB, hyB⟩)
    · exact Or.inr ⟨hy, trivial⟩
  filter_upwards [hconv K hK W_cov hW_cov] with k hk x hx
  rcases hk x hx with hcov | ⟨hnot, _⟩
  · obtain ⟨q, _, hΦB, hgB⟩ := mem_iUnion₂.mp hcov
    have d1 : (φ (Φ x), φ q.1) ∈ V₀ :=
      let : SetRel.IsSymm V₀ := hV₀_sub.1
      SetRel.symm V₀ (hBV₀ q.1 q.2 (Φ x) hΦB)
    have d2 : (φ q.1, φ (g k x)) ∈ V₀ := hBV₀ q.1 q.2 (g k x) hgB
    exact hV₀_sub.2 (SetRel.mem_comp.mpr ⟨φ q.1, d1, d2⟩)
  · exact False.elim (hnot (mem_image_of_mem Φ hx))

private lemma exists_ball_in_chart_of_open (E : Type*) {X : Type*} [NormedAddCommGroup E]
    [TopologicalSpace X] [ChartedSpace E X]
    (x₀ : X) {W : Set X} (hWo : IsOpen W) (hx₀W : x₀ ∈ W) :
    ∃ r > 0, closedBall (chartAt E x₀ x₀) r ⊆
      (chartAt E x₀).target ∩ (chartAt E x₀).symm ⁻¹' W := by
  let c := chartAt E x₀
  have hx₀c : x₀ ∈ c.source := mem_chart_source E x₀
  have hopen_t : IsOpen (c.target ∩ c.symm ⁻¹' W) :=
    c.continuousOn_symm.isOpen_inter_preimage c.open_target hWo
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_t (c x₀)
    ⟨c.map_source hx₀c, by simp [c, c.left_inv hx₀c, hx₀W]⟩
  exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hball⟩

private lemma isClopen_preimage_projective_affineOpen_last {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) 1 X] {n : ℕ} {g : ℕ → X → EuclideanSpace ℂ (Fin n)}
    (hg : ∀ k, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) (g k))
    {Φ : X → TauCeti.ComplexProjectiveSpace n}
    (hΦ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) Φ)
    (hconv : TendstoUniformlyOnCompacts (fun k ↦ toProjectiveSpace n ∘ g k) Φ) :
    IsClopen (Φ ⁻¹' TauCeti.ComplexProjectiveSpace.affineOpen (Fin.last n)) := by
  refine ⟨?_,
    (TauCeti.ComplexProjectiveSpace.isOpen_affineOpen (Fin.last n)).preimage hΦ.continuous⟩
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x₀ hx₀
  obtain ⟨j₀, hj₀⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen (Φ x₀)
  have hj₀_ne : j₀ ≠ Fin.last n := fun heq ↦ hx₀ (heq ▸ hj₀)
  let U_j : Set (TauCeti.ComplexProjectiveSpace n) :=
    TauCeti.ComplexProjectiveSpace.affineOpen j₀
  have hW_open : IsOpen (Φ ⁻¹' U_j) :=
    (TauCeti.ComplexProjectiveSpace.isOpen_affineOpen j₀).preimage hΦ.continuous
  obtain ⟨r, hr, hcb⟩ := exists_ball_in_chart_of_open E x₀ hW_open hj₀
  let c := chartAt E x₀
  have hx₀c : x₀ ∈ c.source := mem_chart_source E x₀
  let B : Set E := ball (c x₀) r
  have hB_t : B ⊆ c.target := fun y hy ↦ (hcb (ball_subset_closedBall hy)).1
  have hB_W : ∀ y ∈ B, Φ (c.symm y) ∈ U_j := fun y hy ↦ (hcb (ball_subset_closedBall hy)).2
  let i_idx : Fin n := j₀.castPred hj₀_ne
  have hi_cast : i_idx.castSucc = j₀ := Fin.castSucc_castPred j₀ hj₀_ne
  have hinsert_eq : ∀ z : EuclideanSpace ℂ (Fin n),
      (Fin.last n).insertNth (α := fun _ ↦ ℂ) 1 z.ofLp j₀ = z.ofLp i_idx := fun z ↦ by
    rw [← hi_cast, ← Fin.succAbove_last, Fin.insertNth_apply_succAbove]
  let K_x : Set X := c.symm '' closedBall (c x₀) r
  have hK_x : IsCompact K_x :=
    (isCompact_closedBall (c x₀) r).image_of_continuousOn
      (c.continuousOn_symm.mono fun y hy ↦ (hcb hy).1)
  have hΦK_x : MapsTo Φ K_x U_j := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hcb hy).2
  let ratio_fn : TauCeti.ComplexProjectiveSpace n → ℂ :=
    TauCeti.ComplexProjectiveSpace.ratio j₀ (Fin.last n)
  have hratio_cont : ContinuousOn ratio_fn U_j :=
    TauCeti.ComplexProjectiveSpace.continuousOn_ratio j₀ (Fin.last n)
  obtain ⟨hev_U, hunif_K⟩ := tendstoUniformlyOn_postcomp_continuousOn hconv
    (TauCeti.ComplexProjectiveSpace.isOpen_affineOpen j₀) hratio_cont hK_x hΦK_x hΦ.continuous
  have hgk_nz : ∀ᶠ k in atTop, ∀ y ∈ closedBall (c x₀) r, g k (c.symm y) i_idx ≠ 0 := by
    filter_upwards [hev_U] with k hk y hy
    have hmem : toProjectiveSpace n (g k (c.symm y)) ∈ U_j :=
      hk (c.symm y) (mem_image_of_mem c.symm hy)
    rw [toProjectiveSpace_apply, TauCeti.ComplexProjectiveSpace.affineParam_mem_affineOpen_iff]
      at hmem
    have hmem' : (Fin.last n).insertNth (α := fun _ ↦ ℂ) 1 (g k (c.symm y)).ofLp j₀ ≠ 0 := hmem
    rwa [hinsert_eq] at hmem'
  have hF_diff : ∀ᶠ k in atTop,
      DifferentiableOn ℂ (fun y ↦ ratio_fn (toProjectiveSpace n (g k (c.symm y)))) B := by
    filter_upwards [hgk_nz] with k hk y hy
    have hnz := hk y (ball_subset_closedBall hy)
    have hgk_comp : DifferentiableAt ℂ (fun w ↦ (g k (c.symm w) i_idx)⁻¹) y := by
      have hgk_diff :
          MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) (g k) (c.symm y) :=
        hg k (c.symm y)
      have hsymm_at : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) c.symm y :=
        mdifferentiableAt_atlas_symm (ChartedSpace.chart_mem_atlas x₀) (hB_t hy)
      have hproj : MDifferentiableAt 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ)
          (fun v : EuclideanSpace ℂ (Fin n) ↦ v i_idx) (g k (c.symm y)) :=
        (EuclideanSpace.proj i_idx :
          EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).differentiableAt.mdifferentiableAt
      have hcomp_d : DifferentiableAt ℂ (fun w ↦ g k (c.symm w) i_idx) y :=
        mdifferentiableAt_iff_differentiableAt.mp ((hproj.comp (c.symm y) hgk_diff).comp y hsymm_at)
      exact hcomp_d.inv hnz
    have hrat_eq : ∀ w, ratio_fn (toProjectiveSpace n (g k (c.symm w))) =
        (g k (c.symm w) i_idx)⁻¹ := fun w ↦ by
      dsimp [ratio_fn]
      rw [toProjectiveSpace_apply, TauCeti.ComplexProjectiveSpace.ratio_affineParam,
        Fin.insertNth_apply_same, hinsert_eq, one_div]
    refine hgk_comp.differentiableWithinAt.congr (fun w _ ↦ hrat_eq w) (hrat_eq y)
  have hF_conv : TendstoLocallyUniformlyOn
      (fun k y ↦ ratio_fn (toProjectiveSpace n (g k (c.symm y))))
      (fun y ↦ ratio_fn (Φ (c.symm y))) atTop B := by
    refine ((hunif_K.comp c.symm).mono fun y hy ↦ mem_image_of_mem c.symm
      (ball_subset_closedBall hy)).tendstoLocallyUniformlyOn
  have hF_nz : ∃ᶠ k in atTop, ∀ y ∈ B,
      ratio_fn (toProjectiveSpace n (g k (c.symm y))) ≠ 0 := by
    refine hgk_nz.frequently.mono fun k hk y hy ↦ ?_
    have hnw : g k (c.symm y) i_idx ≠ 0 := hk y (ball_subset_closedBall hy)
    dsimp [ratio_fn]
    rw [toProjectiveSpace_apply, TauCeti.ComplexProjectiveSpace.ratio_affineParam,
      Fin.insertNth_apply_same, hinsert_eq, one_div]
    exact inv_ne_zero hnw
  have hψ_x₀ : ratio_fn (Φ (c.symm (c x₀))) = 0 := by
    rw [c.left_inv hx₀c]
    by_contra hnz
    have hmem : Φ x₀ ∈ TauCeti.ComplexProjectiveSpace.affineOpen (Fin.last n) := by
      rw [TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff]
      obtain ⟨v, hv⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective n (Φ x₀)
      rw [← hv] at hnz ⊢
      dsimp [ratio_fn] at hnz
      rw [TauCeti.ComplexProjectiveSpace.ratio_mk] at hnz ⊢
      have hv_last : v.1 (Fin.last n) ≠ 0 := fun h0 ↦ by simp [h0] at hnz
      exact div_ne_zero hv_last hv_last
    exact hx₀ hmem
  have hzero_B : ∀ y ∈ B, ratio_fn (Φ (c.symm y)) = 0 := by
    rcases Complex.hurwitz_forall_ne_or_forall_eq_zero isOpen_ball
      (convex_ball (c x₀) r).isPreconnected hF_diff hF_conv hF_nz with havoid | hconst
    · exact False.elim (havoid (c x₀) (mem_ball_self hr) hψ_x₀)
    · exact hconst
  refine ⟨c.source ∩ c ⁻¹' B, fun x hx hmem_last ↦ ?_,
    c.continuousOn_toFun.isOpen_inter_preimage c.open_source isOpen_ball,
    ⟨hx₀c, mem_ball_self hr⟩⟩
  have hrat_zero : ratio_fn (Φ x) = 0 := by
    have h := hzero_B (c x) hx.2
    rwa [c.left_inv hx.1] at h
  obtain ⟨v, hv⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective n (Φ x)
  have hv_mem_j : Φ x ∈ U_j := by
    have h := hB_W (c x) hx.2
    rwa [c.left_inv hx.1] at h
  have hmem_last' : Φ x ∈ TauCeti.ComplexProjectiveSpace.affineOpen (Fin.last n) := hmem_last
  rw [← hv] at hrat_zero hmem_last' hv_mem_j
  rw [TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff] at hmem_last' hv_mem_j
  have hv_j₀ : v.1 j₀ ≠ 0 :=
    fun h0 ↦ hv_mem_j (by simp [TauCeti.ComplexProjectiveSpace.ratio_mk, h0])
  have hv_last : v.1 (Fin.last n) ≠ 0 :=
    fun h0 ↦ hmem_last' (by simp [TauCeti.ComplexProjectiveSpace.ratio_mk, h0])
  dsimp [ratio_fn] at hrat_zero
  rw [TauCeti.ComplexProjectiveSpace.ratio_mk] at hrat_zero
  exact (div_ne_zero hv_last hv_j₀) hrat_zero

private lemma tendstoLocallyUniformlyCobounded_of_forall_avoid_projective_affineOpen
    {X : Type*} [TopologicalSpace X] {n : ℕ} {g : ℕ → X → EuclideanSpace ℂ (Fin n)}
    {Φ : X → TauCeti.ComplexProjectiveSpace n} (hΦ_cont : Continuous Φ)
    (hconv : TendstoUniformlyOnCompacts (fun k ↦ toProjectiveSpace n ∘ g k) Φ)
    (havoid : ∀ x : X, Φ x ∉ TauCeti.ComplexProjectiveSpace.affineOpen (Fin.last n)) :
    TendstoLocallyUniformlyCobounded g := by
  intro K hK M
  let δ_fn : TauCeti.ComplexProjectiveSpace n → ℝ :=
    TauCeti.ComplexProjectiveSpace.lift n
      (fun v ↦ ‖(v : EuclideanSpace ℂ (Fin (n + 1))) (Fin.last n)‖)
      (fun c v ↦ by
        change ‖((c : ℂ) • (v : EuclideanSpace ℂ (Fin (n + 1)))) (Fin.last n)‖ =
          ‖(v : EuclideanSpace ℂ (Fin (n + 1))) (Fin.last n)‖
        simp only [PiLp.smul_apply, smul_eq_mul, norm_mul, norm_eq_of_mem_sphere, one_mul])
  have hnorm_cont : Continuous δ_fn := by
    rw [continuous_iff_continuousAt]
    intro p
    induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h v => ?_
    refine TauCeti.ComplexProjectiveSpace.continuousAt_lift _ _ ?_
    exact (continuous_norm.comp ((PiLp.continuous_apply 2 _ (Fin.last n)).comp
      continuous_subtype_val)).continuousAt
  have hδ_zero : ∀ x : X, δ_fn (Φ x) = 0 := fun x ↦ by
    obtain ⟨v, hv⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective n (Φ x)
    rw [← hv]
    have hlift : δ_fn (TauCeti.ComplexProjectiveSpace.mk n v) =
        ‖(v : EuclideanSpace ℂ (Fin (n + 1))) (Fin.last n)‖ :=
      TauCeti.ComplexProjectiveSpace.lift_mk n _ _ v
    rw [hlift, norm_eq_zero]
    by_contra hnz
    refine havoid x ?_
    rw [← hv, TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff,
      TauCeti.ComplexProjectiveSpace.ratio_mk, div_self hnz]
    exact one_ne_zero
  have hδ_pos : ∀ z : EuclideanSpace ℂ (Fin n),
      δ_fn (toProjectiveSpace n z) = (Real.sqrt (‖z‖ ^ 2 + 1))⁻¹ := fun z ↦ by
    let z' : EuclideanSpace ℂ (Fin (n + 1)) :=
      WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) (Fin.last n) 1 z.ofLp)
    have hz'_sq : ‖z'‖ ^ 2 = ‖z‖ ^ 2 + 1 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      have hlast : ‖z' (Fin.last n)‖ ^ 2 = 1 := by
        simp [z', Fin.insertNth_apply_same]
      have hcast : ∑ i : Fin n, ‖z' i.castSucc‖ ^ 2 = ∑ i : Fin n, ‖z i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hval : z' i.castSucc = z i := by
          change (Fin.last n).insertNth (α := fun _ ↦ ℂ) 1 z.ofLp i.castSucc = z i
          rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove]
        rw [hval]
      rw [hlast, hcast]
    have hz'_pos : 0 < ‖z'‖ := by
      have hsq_pos : 0 < ‖z'‖ ^ 2 := by
        rw [hz'_sq]
        positivity
      exact norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hsq_pos
    have hunit : (‖z'‖⁻¹ : ℂ) • z' ∈ sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hz'_pos.le, inv_mul_cancel₀ hz'_pos.ne']
    have hmk : TauCeti.ComplexProjectiveSpace.mk n ⟨(‖z'‖⁻¹ : ℂ) • z', hunit⟩ =
        toProjectiveSpace n z := by
      rw [toProjectiveSpace_apply, ← TauCeti.ComplexProjectiveSpace.affineChart_symm_apply]
      apply (TauCeti.ComplexProjectiveSpace.affineChart (Fin.last n)).injOn
      · rw [TauCeti.ComplexProjectiveSpace.affineChart_source,
          TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff,
          TauCeti.ComplexProjectiveSpace.ratio_mk]
        have hnz : ((‖z'‖⁻¹ : ℂ) • z') (Fin.last n) ≠ 0 := by
          have hlast_z' : z'.ofLp (Fin.last n) = 1 := by
            simp [z', Fin.insertNth_apply_same]
          simp [PiLp.smul_apply, hlast_z', hz'_pos.ne']
        exact div_ne_zero hnz hnz
      · rw [TauCeti.ComplexProjectiveSpace.affineChart_source]
        exact toProjectiveSpace_mem_affineOpen n z
      · ext i
        rw [TauCeti.ComplexProjectiveSpace.affineChart_apply,
          TauCeti.ComplexProjectiveSpace.ratio_mk, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
          smul_eq_mul]
        have hinv_c : (↑‖z'‖⁻¹ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hz'_pos.ne')
        have hdiv : ((↑‖z'‖⁻¹ : ℂ) * z'.ofLp ((Fin.last n).succAbove i)) /
            ((↑‖z'‖⁻¹ : ℂ) * z'.ofLp (Fin.last n)) =
            z'.ofLp ((Fin.last n).succAbove i) / z'.ofLp (Fin.last n) :=
          mul_div_mul_left _ _ hinv_c
        have hlast_eq : z'.ofLp (Fin.last n) = 1 := by
          simp [z', Fin.insertNth_apply_same]
        have hsucc_eq : z'.ofLp ((Fin.last n).succAbove i) = z.ofLp i := by
          change (Fin.last n).insertNth (α := fun _ ↦ ℂ) 1 z.ofLp ((Fin.last n).succAbove i) =
            z.ofLp i
          rw [Fin.insertNth_apply_succAbove]
        have hrhs : (TauCeti.ComplexProjectiveSpace.affineChart (Fin.last n))
            (TauCeti.ComplexProjectiveSpace.affineParam (Fin.last n) z.ofLp) i = z.ofLp i :=
          congrFun (affineChart_last_toProjectiveSpace n z) i
        have hsymm_eq : ((TauCeti.ComplexProjectiveSpace.affineChart (Fin.last n)).symm z.ofLp) =
            TauCeti.ComplexProjectiveSpace.affineParam (Fin.last n) z.ofLp :=
          TauCeti.ComplexProjectiveSpace.affineChart_symm_apply (Fin.last n) z.ofLp
        rw [hsymm_eq]
        change (↑‖z'‖)⁻¹ * z'.ofLp ((Fin.last n).succAbove i) /
            ((↑‖z'‖)⁻¹ * z'.ofLp (Fin.last n)) =
            (TauCeti.ComplexProjectiveSpace.affineChart (Fin.last n))
              (TauCeti.ComplexProjectiveSpace.affineParam (Fin.last n) z.ofLp) i
        have hdiv' : ((↑‖z'‖ : ℂ)⁻¹ * z'.ofLp ((Fin.last n).succAbove i)) /
            ((↑‖z'‖ : ℂ)⁻¹ * z'.ofLp (Fin.last n)) =
            z'.ofLp ((Fin.last n).succAbove i) / z'.ofLp (Fin.last n) :=
          mul_div_mul_left _ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hz'_pos.ne'))
        rw [hdiv', hlast_eq, div_one, hsucc_eq, hrhs]
    rw [← hmk]
    have hδ_mk : δ_fn (TauCeti.ComplexProjectiveSpace.mk n ⟨(‖z'‖⁻¹ : ℂ) • z', hunit⟩) =
        ‖((‖z'‖⁻¹ : ℂ) • z') (Fin.last n)‖ :=
      TauCeti.ComplexProjectiveSpace.lift_mk n _ _ ⟨(‖z'‖⁻¹ : ℂ) • z', hunit⟩
    rw [hδ_mk]
    simp only [PiLp.smul_apply, smul_eq_mul, z', Fin.insertNth_apply_same, mul_one]
    have hsqrt : ‖z'‖ = Real.sqrt (‖z‖ ^ 2 + 1) := by
      rw [← hz'_sq, Real.sqrt_sq (norm_nonneg z')]
    rw [hsqrt, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  let ε : ℝ := (Real.sqrt ((max M 0 + 1) ^ 2 + 1))⁻¹
  have hε_pos : 0 < ε := by positivity
  have hunif_δ := (tendstoUniformlyOn_postcomp_continuousOn hconv isOpen_univ
    hnorm_cont.continuousOn hK (fun _ _ ↦ trivial) hΦ_cont).2
  rw [Metric.tendstoUniformlyOn_iff] at hunif_δ
  filter_upwards [hunif_δ ε hε_pos] with k hk x hx
  have hdist : dist (δ_fn (Φ x)) (δ_fn (toProjectiveSpace n (g k x))) < ε := hk x hx
  rw [hδ_zero x, dist_zero_left, Real.norm_of_nonneg (by rw [hδ_pos]; positivity), hδ_pos] at hdist
  have hsqrt_pos : 0 < Real.sqrt (‖g k x‖ ^ 2 + 1) := by positivity
  have hsqrt_M : 0 < Real.sqrt ((max M 0 + 1) ^ 2 + 1) := by positivity
  have hlt : Real.sqrt ((max M 0 + 1) ^ 2 + 1) < Real.sqrt (‖g k x‖ ^ 2 + 1) :=
    (inv_lt_inv₀ hsqrt_pos hsqrt_M).mp hdist
  have hsq : (max M 0 + 1) ^ 2 + 1 < ‖g k x‖ ^ 2 + 1 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (max M 0 + 1) ^ 2 + 1 by positivity),
      Real.sq_sqrt (show 0 ≤ ‖g k x‖ ^ 2 + 1 by positivity)]
  have hlt_norm : max M 0 + 1 < ‖g k x‖ := by
    nlinarith [norm_nonneg (g k x), le_max_right M 0]
  exact (le_max_left M 0).trans (by linarith)

/-- **Projective limit dichotomy** (Arosio–Benini–Fornæss–Peters, Lemma 2.4): on a connected complex
manifold $X$, if $g : \mathbb{N} \to \mathrm{Hol}(X, \mathbb{C}^n)$ converges uniformly on compact
subsets of $X$ into $\mathbf{P}_n\mathbb{C}$ to a holomorphic limit $\Phi : X \to
\mathbf{P}_n\mathbb{C}$, then either $\Phi = \iota_{\mathbf{P}_n} \circ \Psi$ for a holomorphic map
$\Psi : X \to \mathbb{C}^n$ with $g \to \Psi$ uniformly on compact subsets of $X$, or $g$ diverges
locally uniformly to $\infty$ on compact subsets of $X$. -/
theorem projective_limit_dichotomy {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) 1 X]
    [PreconnectedSpace X] {n : ℕ} {g : ℕ → X → EuclideanSpace ℂ (Fin n)}
    (hg : ∀ k, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) (g k))
    {Φ : X → TauCeti.ComplexProjectiveSpace n}
    (hΦ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) Φ)
    (hconv : TendstoUniformlyOnCompacts (fun k ↦ toProjectiveSpace n ∘ g k) Φ) :
    (∃ Ψ : X → EuclideanSpace ℂ (Fin n),
        MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) Ψ ∧
        (∀ x, Φ x = toProjectiveSpace n (Ψ x)) ∧
        TendstoUniformlyOnCompacts g Ψ) ∨
      TendstoLocallyUniformlyCobounded g := by
  let A : Set X := Φ ⁻¹' TauCeti.ComplexProjectiveSpace.affineOpen (Fin.last n)
  have hA_clopen : IsClopen A :=
    isClopen_preimage_projective_affineOpen_last hg hΦ hconv
  rcases isClopen_iff.mp hA_clopen with hA_empty | hA_univ
  · have havoid : ∀ x : X, Φ x ∉ TauCeti.ComplexProjectiveSpace.affineOpen (Fin.last n) :=
      fun x hx ↦ by
        have hmem : x ∈ A := hx
        rw [hA_empty] at hmem
        exact hmem
    exact Or.inr (tendstoLocallyUniformlyCobounded_of_forall_avoid_projective_affineOpen
      hΦ.continuous hconv havoid)
  · have hΦ_mem : ∀ x : X, Φ x ∈ TauCeti.ComplexProjectiveSpace.affineOpen (Fin.last n) :=
      fun x ↦ by
        have hmem : x ∈ A := hA_univ ▸ mem_univ x
        exact hmem
    let Ψ : X → EuclideanSpace ℂ (Fin n) := fun x ↦
      WithLp.toLp 2 (TauCeti.ComplexProjectiveSpace.affineChart (Fin.last n) (Φ x))
    have hΨ_eq : ∀ x, Φ x = toProjectiveSpace n (Ψ x) := fun x ↦ by
      rw [toProjectiveSpace_def]
      change Φ x = (TauCeti.ComplexProjectiveSpace.affineChart (Fin.last n)).symm
        (TauCeti.ComplexProjectiveSpace.affineChart (Fin.last n) (Φ x))
      rw [(TauCeti.ComplexProjectiveSpace.affineChart (Fin.last n)).left_inv]
      rw [TauCeti.ComplexProjectiveSpace.affineChart_source]
      exact hΦ_mem x
    have hΨ_diff : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) Ψ := by
      have hchart : MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
          (TauCeti.ComplexProjectiveSpace.affineChart (Fin.last n))
          (TauCeti.ComplexProjectiveSpace.affineOpen (Fin.last n)) :=
        (TauCeti.ComplexProjectiveSpace.contMDiffOn_affineChart (Fin.last n) 1).mdifferentiableOn
          one_ne_zero
      have hcle : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin n))
          (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm :=
        (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm.differentiable.mdifferentiable
      intro x
      exact (hcle _).comp x ((hchart _ (hΦ_mem x)).mdifferentiableAt
        ((TauCeti.ComplexProjectiveSpace.isOpen_affineOpen (Fin.last n)).mem_nhds
          (hΦ_mem x)) |>.comp x (hΦ x))
    have hΨ_conv : TendstoUniformlyOnCompacts g Ψ := by
      apply tendstoUniformlyOnCompacts_of_tendstoUniformlyOn hΨ_diff.continuous
      intro K hK
      let φ : TauCeti.ComplexProjectiveSpace n → EuclideanSpace ℂ (Fin n) :=
        fun p ↦ WithLp.toLp 2 (TauCeti.ComplexProjectiveSpace.affineChart (Fin.last n) p)
      have hφ_cont : ContinuousOn φ (TauCeti.ComplexProjectiveSpace.affineOpen (Fin.last n)) :=
        (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm.continuous.comp_continuousOn
          ((TauCeti.ComplexProjectiveSpace.contMDiffOn_affineChart (Fin.last n) 1).continuousOn)
      have hunif := (tendstoUniformlyOn_postcomp_continuousOn hconv
        (TauCeti.ComplexProjectiveSpace.isOpen_affineOpen (Fin.last n)) hφ_cont hK
        (fun x _ ↦ hΦ_mem x) hΦ.continuous).2
      have h_eq1 : ∀ x, φ (Φ x) = Ψ x := fun _ ↦ rfl
      have h_eq2 : ∀ k x, φ ((toProjectiveSpace n ∘ g k) x) = g k x := fun k x ↦ by
        dsimp [φ]
        change WithLp.toLp 2 (TauCeti.ComplexProjectiveSpace.affineChart (Fin.last n)
          (toProjectiveSpace n (g k x))) = g k x
        rw [toProjectiveSpace_apply, affineChart_last_toProjectiveSpace]
      rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
      intro ε hε
      filter_upwards [hunif ε hε] with k hk x hx
      have hdist := hk x hx
      rw [Function.comp_apply, h_eq1, Function.comp_apply, h_eq2] at hdist
      exact hdist
    exact Or.inl ⟨Ψ, hΨ_diff, hΨ_eq, hΨ_conv⟩

private lemma isClopen_preimage_productSphere_coord_ne_infty {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) 1 X] {n : ℕ} {g : ℕ → X → EuclideanSpace ℂ (Fin n)}
    (hg : ∀ k, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) (g k))
    {Φ : X → Fin n → OnePoint ℂ}
    (hΦ : MDifferentiable 𝓘(ℂ, E) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℂ)) Φ)
    (hconv : TendstoUniformlyOnCompacts (fun k ↦ toProductSphere n ∘ g k) Φ) (i : Fin n) :
    IsClopen {x : X | Φ x i ≠ (OnePoint.infty : OnePoint ℂ)} := by
  have hΦi : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (fun x ↦ Φ x i) := fun x ↦
    (mdifferentiableAt_pi_iff.mp (hΦ x)) i
  have hconv_i : TendstoUniformlyOnCompacts
      (fun k x ↦ (g k x i : OnePoint ℂ)) (fun x ↦ Φ x i) := by
    have hproj : Continuous (fun p : Fin n → OnePoint ℂ ↦ p i) := continuous_apply i
    simpa [Function.comp_def] using hconv.postcomp_continuous hproj
  refine ⟨?_, OnePoint.isClosed_infty.isOpen_compl.preimage hΦi.continuous⟩
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x₀ hx₀
  have hΦx₀_inf : Φ x₀ i = (OnePoint.infty : OnePoint ℂ) := not_not.mp hx₀
  let U_inf : Set (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ)}ᶜ
  have hU_inf_open : IsOpen U_inf := isClosed_singleton.isOpen_compl
  have hΦx₀_U : Φ x₀ i ∈ U_inf := by
    rw [hΦx₀_inf]
    exact (OnePoint.coe_ne_infty (0 : ℂ)).symm
  obtain ⟨r, hr, hcb⟩ :=
    exists_ball_in_chart_of_open E x₀ (hU_inf_open.preimage hΦi.continuous) hΦx₀_U
  let c := chartAt E x₀
  have hx₀c : x₀ ∈ c.source := mem_chart_source E x₀
  let B : Set E := ball (c x₀) r
  have hB_t : B ⊆ c.target := fun y hy ↦ (hcb (ball_subset_closedBall hy)).1
  have hB_W : ∀ y ∈ B, Φ (c.symm y) i ∈ U_inf := fun y hy ↦ (hcb (ball_subset_closedBall hy)).2
  let K_x : Set X := c.symm '' closedBall (c x₀) r
  have hK_x : IsCompact K_x :=
    (isCompact_closedBall (c x₀) r).image_of_continuousOn
      (c.continuousOn_symm.mono fun y hy ↦ (hcb hy).1)
  have hinv_cont : ContinuousOn (OnePoint.invChart : OnePoint ℂ → ℂ) U_inf := by
    simpa [OnePoint.invChart_source, U_inf] using
      (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).continuousOn_toFun
  obtain ⟨hev_U, hunif_K⟩ := tendstoUniformlyOn_postcomp_continuousOn hconv_i hU_inf_open
    hinv_cont hK_x (fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := hx
      exact (hcb hy).2) hΦi.continuous
  have hgk_nz : ∀ᶠ k in atTop, ∀ y ∈ closedBall (c x₀) r, g k (c.symm y) i ≠ 0 := by
    filter_upwards [hev_U] with k hk y hy
    have hmem : (g k (c.symm y) i : OnePoint ℂ) ∈ U_inf :=
      hk (c.symm y) (mem_image_of_mem c.symm hy)
    intro h0
    apply hmem
    simp [h0]
  have hF_diff : ∀ᶠ k in atTop,
      DifferentiableOn ℂ (fun y ↦ OnePoint.invChart (g k (c.symm y) i : OnePoint ℂ)) B := by
    filter_upwards [hgk_nz] with k hk y hy
    have hnz := hk y (ball_subset_closedBall hy)
    have hgk_comp : DifferentiableAt ℂ (fun w ↦ (g k (c.symm w) i)⁻¹) y := by
      have hgk_diff :
          MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) (g k) (c.symm y) :=
        hg k (c.symm y)
      have hsymm_at : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) c.symm y :=
        mdifferentiableAt_atlas_symm (ChartedSpace.chart_mem_atlas x₀) (hB_t hy)
      have hproj : MDifferentiableAt 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ)
          (fun v : EuclideanSpace ℂ (Fin n) ↦ v i) (g k (c.symm y)) :=
        (EuclideanSpace.proj i :
          EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).differentiableAt.mdifferentiableAt
      exact (mdifferentiableAt_iff_differentiableAt.mp
        ((hproj.comp (c.symm y) hgk_diff).comp y hsymm_at)).inv hnz
    refine hgk_comp.differentiableWithinAt.congr (fun w _ ↦ ?_) ?_
    · exact OnePoint.invChart_coe (g k (c.symm w) i)
    · exact OnePoint.invChart_coe (g k (c.symm y) i)
  have hF_conv : TendstoLocallyUniformlyOn
      (fun k y ↦ OnePoint.invChart (g k (c.symm y) i : OnePoint ℂ))
      (fun y ↦ OnePoint.invChart (Φ (c.symm y) i)) atTop B :=
    ((hunif_K.comp c.symm).mono fun y hy ↦ mem_image_of_mem c.symm
      (ball_subset_closedBall hy)).tendstoLocallyUniformlyOn
  have hF_nz : ∃ᶠ k in atTop, ∀ y ∈ B,
      OnePoint.invChart (g k (c.symm y) i : OnePoint ℂ) ≠ 0 := by
    refine hgk_nz.frequently.mono fun k hk y hy ↦ ?_
    rw [OnePoint.invChart_coe]
    exact inv_ne_zero (hk y (ball_subset_closedBall hy))
  have hψ_x₀ : OnePoint.invChart (Φ (c.symm (c x₀)) i) = 0 := by
    rw [c.left_inv hx₀c, hΦx₀_inf, OnePoint.invChart_infty]
  have hzero_B : ∀ y ∈ B, OnePoint.invChart (Φ (c.symm y) i) = 0 := by
    rcases Complex.hurwitz_forall_ne_or_forall_eq_zero isOpen_ball
      (convex_ball (c x₀) r).isPreconnected hF_diff hF_conv hF_nz with havoid | hconst
    · exact False.elim (havoid (c x₀) (mem_ball_self hr) hψ_x₀)
    · exact hconst
  refine ⟨c.source ∩ c ⁻¹' B, fun x hx hne ↦ ?_,
    c.continuousOn_toFun.isOpen_inter_preimage c.open_source isOpen_ball,
    ⟨hx₀c, mem_ball_self hr⟩⟩
  have hinv0 : OnePoint.invChart (Φ x i) = 0 := by
    have h := hzero_B (c x) hx.2
    rwa [c.left_inv hx.1] at h
  have hne' : Φ x i ≠ (OnePoint.infty : OnePoint ℂ) := by simpa using hne
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hne'
  have hmemU : Φ x i ∈ U_inf := by
    have h := hB_W (c x) hx.2
    rwa [c.left_inv hx.1] at h
  rw [← hz] at hinv0 hmemU
  have hz0 : z ≠ 0 := fun heq ↦ hmemU (by simp [heq])
  rw [OnePoint.invChart_coe] at hinv0
  exact (inv_ne_zero hz0) hinv0

/-- **Product-sphere limit dichotomy**: on a connected complex manifold $X$, if
$g : \mathbb{N} \to \mathrm{Hol}(X, \mathbb{C}^n)$ converges uniformly on compact subsets of $X$
into $(\widehat{\mathbb{C}})^n$ to a holomorphic limit $\Phi : X \to (\widehat{\mathbb{C}})^n$,
then either $\Phi = \iota_{(\widehat{\mathbb{C}})^n} \circ \Psi$ for a holomorphic map
$\Psi : X \to \mathbb{C}^n$ with $g \to \Psi$ uniformly on compact subsets of $X$, or some
coordinate $i \in \mathrm{Fin}\;n$ satisfies $\Phi_i \equiv \infty$ identically and $g$ diverges
locally uniformly to $\infty$ on compact subsets of $X$. -/
theorem productSphere_limit_dichotomy {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) 1 X]
    [PreconnectedSpace X] {n : ℕ} {g : ℕ → X → EuclideanSpace ℂ (Fin n)}
    (hg : ∀ k, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) (g k))
    {Φ : X → Fin n → OnePoint ℂ}
    (hΦ : MDifferentiable 𝓘(ℂ, E) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℂ)) Φ)
    (hconv : TendstoUniformlyOnCompacts (fun k ↦ toProductSphere n ∘ g k) Φ) :
    (∃ Ψ : X → EuclideanSpace ℂ (Fin n),
        MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) Ψ ∧
        (∀ x, Φ x = toProductSphere n (Ψ x)) ∧
        TendstoUniformlyOnCompacts g Ψ) ∨
      TendstoLocallyUniformlyCobounded g := by
  by_cases hall_fin : ∀ (i : Fin n) (x : X), Φ x i ≠ (OnePoint.infty : OnePoint ℂ)
  · choose! ψ hψ_eq using fun i x ↦ OnePoint.ne_infty_iff_exists.mp (hall_fin i x)
    let Ψ : X → EuclideanSpace ℂ (Fin n) := fun x ↦ WithLp.toLp 2 fun i ↦ ψ i x
    have hΨ_eq : ∀ x, Φ x = toProductSphere n (Ψ x) := fun x ↦ by
      funext i
      exact (hψ_eq i x).symm
    have hΨ_coord : ∀ i (x : X), ψ i x = OnePoint.affineChart (Φ x i) := fun i x ↦ by
      rw [← hψ_eq i x, OnePoint.affineChart_coe]
    have hΨ_diff : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) Ψ := by
      have hcle : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin n))
          (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm :=
        (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm.differentiable.mdifferentiable
      intro x
      refine (hcle _).comp x ?_
      have hcoord : ∀ i : Fin n, MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) (fun y ↦ ψ i y) x := fun i ↦ by
        have hΦi : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) (fun y ↦ Φ y i) x :=
          (mdifferentiableAt_pi_iff.mp (hΦ x)) i
        have hcomp := (OnePoint.mdifferentiableAt_iff_of_ne_infty
          (f := fun y ↦ Φ y i) (hall_fin i x)).mp hΦi
        refine hcomp.2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
        simp [Function.comp_apply, hΨ_coord]
      exact mdifferentiableAt_pi_space.mpr hcoord
    have hΨ_conv : TendstoUniformlyOnCompacts g Ψ := by
      apply tendstoUniformlyOnCompacts_of_tendstoUniformlyOn hΨ_diff.continuous
      intro K hK
      let U_prod : Set (Fin n → OnePoint ℂ) :=
        {p | ∀ i : Fin n, p i ≠ (OnePoint.infty : OnePoint ℂ)}
      have hU_open : IsOpen U_prod := by
        have hEq : U_prod =
            ⋂ i : Fin n,
              (fun p : Fin n → OnePoint ℂ ↦ p i) ⁻¹' {(OnePoint.infty : OnePoint ℂ)}ᶜ := by
          ext p; simp [U_prod]
        rw [hEq]
        exact isOpen_iInter_of_finite fun i ↦
          OnePoint.isClosed_infty.isOpen_compl.preimage (continuous_apply i)
      let φ : (Fin n → OnePoint ℂ) → EuclideanSpace ℂ (Fin n) :=
        fun p ↦ WithLp.toLp 2 fun i ↦ OnePoint.affineChart (p i)
      have hφ_cont : ContinuousOn φ U_prod := by
        have hcle_cont :
            Continuous (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm :=
          (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm.continuous
        refine hcle_cont.comp_continuousOn (continuousOn_pi.mpr fun i p hp ↦ ?_)
        have hne : p i ≠ (OnePoint.infty : OnePoint ℂ) := hp i
        have haff : ContinuousAt (OnePoint.affineChart : OnePoint ℂ → ℂ) (p i) := by
          obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hne
          rw [← hz]
          exact ((chartAt ℂ (z : OnePoint ℂ)).continuousAt
            (by simp [OnePoint.chartAt_coe])).congr
            (Eventually.of_forall fun w ↦ by simp [OnePoint.chartAt_coe])
        have hcomp_c :
            ContinuousAt (fun q : Fin n → OnePoint ℂ ↦ OnePoint.affineChart (q i)) p :=
          ContinuousAt.comp (g := OnePoint.affineChart)
            haff ((continuous_apply i).continuousAt (x := p))
        exact hcomp_c.continuousWithinAt
      have hunif := (tendstoUniformlyOn_postcomp_continuousOn hconv hU_open hφ_cont hK
        (fun x _ i ↦ hall_fin i x) hΦ.continuous).2
      have h_eq1 : ∀ x, φ (Φ x) = Ψ x := fun x ↦ by
        dsimp [φ, Ψ]
        ext i
        simp [hΨ_coord]
      have h_eq2 : ∀ k x, φ ((toProductSphere n ∘ g k) x) = g k x := fun k x ↦ by
        dsimp [φ, toProductSphere]
        ext i
        simp [OnePoint.affineChart_coe]
      rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
      intro ε hε
      filter_upwards [hunif ε hε] with k hk x hx
      have hdist := hk x hx
      rw [Function.comp_apply, h_eq1, Function.comp_apply, h_eq2] at hdist
      exact hdist
    exact Or.inl ⟨Ψ, hΨ_diff, hΨ_eq, hΨ_conv⟩
  · push Not at hall_fin
    obtain ⟨i, x₀, hx₀⟩ := hall_fin
    have hclopen := isClopen_preimage_productSphere_coord_ne_infty hg hΦ hconv i
    rcases isClopen_iff.mp hclopen with h_empty | h_univ
    · have hΦi_inf : ∀ x : X, Φ x i = (OnePoint.infty : OnePoint ℂ) := fun x ↦ by
        by_contra hne
        have hmem : x ∈ {y : X | Φ y i ≠ (OnePoint.infty : OnePoint ℂ)} := hne
        rw [h_empty] at hmem
        exact hmem
      have hconv_i : TendstoUniformlyOnCompacts
          (fun k x ↦ (g k x i : OnePoint ℂ)) (fun _ ↦ (OnePoint.infty : OnePoint ℂ)) := by
        have h1 := hconv.postcomp_continuous (continuous_apply i)
        simpa [Function.comp_def, hΦi_inf] using h1
      have hdiv_i : ∀ K : Set X, IsCompact K → ∀ M : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K, M ≤ ‖g k x i‖ := by
        intro K hK M
        let B : Set ℂ := closedBall (0 : ℂ) (max M 0)
        let U_inf : Set (OnePoint ℂ) := (((↑) : ℂ → OnePoint ℂ) '' B)ᶜ
        have hU_open : IsOpen U_inf := by
          rw [OnePoint.isOpen_iff_of_mem (by simp [U_inf])]
          have hpre : ((↑) : ℂ → OnePoint ℂ) ⁻¹' U_inf = Bᶜ := by
            ext z; simp [U_inf]
          have hpre_c : (((↑) : ℂ → OnePoint ℂ) ⁻¹' U_inf)ᶜ = B := by
            rw [hpre, compl_compl]
          rw [hpre_c]
          exact ⟨isClosed_closedBall, isCompact_closedBall (0 : ℂ) (max M 0)⟩
        let W : Set (OnePoint ℂ × OnePoint ℂ) :=
          (U_inf ×ˢ U_inf) ∪ (({(OnePoint.infty : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) ×ˢ Set.univ)
        have hW : W ∈ 𝓝ˢ (diagonal (OnePoint ℂ)) := by
          rw [mem_nhdsSet_iff_forall]
          rintro ⟨y₁, y₂⟩ (rfl : y₁ = y₂)
          refine IsOpen.mem_nhds
            ((hU_open.prod hU_open).union
              (OnePoint.isClosed_infty.isOpen_compl.prod isOpen_univ)) ?_
          induction y₁ using OnePoint.rec with
          | infty =>
            have hmem : (OnePoint.infty : OnePoint ℂ) ∈ U_inf := by simp [U_inf]
            exact Or.inl ⟨hmem, hmem⟩
          | coe z => exact Or.inr ⟨OnePoint.coe_ne_infty z, trivial⟩
        filter_upwards [hconv_i K hK W hW] with k hk x hx
        rcases hk x hx with ⟨_, hgk⟩ | ⟨habs, _⟩
        · have hnotB : g k x i ∉ B := by
            intro hmemB
            exact hgk ⟨g k x i, hmemB, rfl⟩
          have hlt : max M 0 < ‖g k x i‖ := by
            simpa [B, mem_closedBall, dist_zero_right, not_le] using hnotB
          exact (le_max_left M 0).trans hlt.le
        · exact False.elim (habs rfl)
      right
      intro K hK M
      filter_upwards [hdiv_i K hK M] with k hk x hx
      exact (hk x hx).trans (PiLp.norm_apply_le (g k x) i)
    · exfalso
      have hmem : x₀ ∈ {x : X | Φ x i ≠ (OnePoint.infty : OnePoint ℂ)} := h_univ ▸ mem_univ x₀
      exact hmem hx₀

/-- Every $\mathbf{P}_n\mathbb{C}$-normal family of holomorphic maps on a connected complex manifold
$X$ is $\widehat{\mathbb{C}^n}$-normal. -/
theorem IsProjectiveNormal.isOnePointNormal {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) 1 X]
    [PreconnectedSpace X] {n : ℕ} {ℱ : Set (X → EuclideanSpace ℂ (Fin n))}
    (hℱ : IsProjectiveNormal E n ℱ)
    (hℱ_hol : ∀ g ∈ ℱ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) g) :
    IsOnePointNormal E n ℱ := by
  rw [isOnePointNormal_iff_subseq E]
  intro g hg
  obtain ⟨φ, Φ, hφ, hΦ, hconv⟩ := hℱ g hg
  rcases projective_limit_dichotomy (fun k ↦ hℱ_hol (g (φ k)) (hg (φ k))) hΦ hconv with
    ⟨Ψ, hΨ, _, hΨ_conv⟩ | hdiv
  · exact ⟨φ, hφ, Or.inl ⟨Ψ, hΨ, hΨ_conv⟩⟩
  · exact ⟨φ, hφ, Or.inr hdiv⟩

/-- Every $(\widehat{\mathbb{C}})^n$-normal family of holomorphic maps on a connected complex
manifold $X$ is $\widehat{\mathbb{C}^n}$-normal. -/
theorem IsProductSphereNormal.isOnePointNormal {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) 1 X] [PreconnectedSpace X] {n : ℕ}
    {ℱ : Set (X → EuclideanSpace ℂ (Fin n))} (hℱ : IsProductSphereNormal E n ℱ)
    (hℱ_hol : ∀ g ∈ ℱ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) g) :
    IsOnePointNormal E n ℱ := by
  rw [isOnePointNormal_iff_subseq E]
  intro g hg
  obtain ⟨φ, Φ, hφ, hΦ, hconv⟩ := hℱ g hg
  rcases productSphere_limit_dichotomy (fun k ↦ hℱ_hol (g (φ k)) (hg (φ k))) hΦ hconv with
    ⟨Ψ, hΨ, _, hΨ_conv⟩ | hdiv
  · exact ⟨φ, hφ, Or.inl ⟨Ψ, hΨ, hΨ_conv⟩⟩
  · exact ⟨φ, hφ, Or.inr hdiv⟩

end NormalityRelations

end Papers.arxiv_2603_26202
