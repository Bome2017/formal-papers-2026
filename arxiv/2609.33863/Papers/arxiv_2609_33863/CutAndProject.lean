module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykhailo Koreshkov, Maryna Nesterenko,
   "Interactive Torus Parametrization of the One-Dimensional Fibonacci Quasicrystal",
   arXiv:2609.33863, https://arxiv.org/abs/2609.33863. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import Papers.arxiv_2609_33863.DeloneHull
public import Papers.arxiv_2609_33863.FibonacciGeometry

/-!
# Cut-and-Project Schemes, Regular Model Sets, and Shifted Realizations

This module formalizes the cut-and-project construction, regular model sets, lattice invariants
(difference sets, Dirac combs, dual lattices, and lattice density), shifted model sets
`Λ_{(a,b)} = a + Λ(-b + W)`, and the proof that every regular model set (and every shifted
realization) is uniformly discrete and relatively dense, hence a Delone set. Finally, it
instantiates the general framework on the one-dimensional Fibonacci quasicrystal.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `diffSet`, `diffSet_addSubgroup_eq`, `diracComb`,
  `isLocallyFiniteMeasure_diracComb_of_isUniformlyDiscrete`, `dualLattice`, `latticeDensity`,
  `latticeDensity_eq_inv_abs_det`: difference sets, Dirac combs, dual lattices, and density.
- `CutAndProjectScheme`, `IsRegularWindow`, `modelSet`, `modelSet_eq_image`, `shiftedModelSet`,
  `shiftedModelSet_eq`, `shiftedModelSet_eq_of_sub_mem`: Euclidean cut-and-project schemes and
  lattice-periodic shifted model sets.
- `exists_isUniformlyDiscrete_shiftedModelSet`, `exists_isRelativelyDense_shiftedModelSet`,
  `exists_isDeloneWith_shiftedModelSet`, `isDeloneSet_modelSet`: uniform Delone bounds for all
  shifted realizations of regular model sets.
- `fibCutAndProject`, `fibWindow1D`, `isRegularWindow_fibWindow1D`: instantiation on the 1D
  Fibonacci quasicrystal.

## Source correspondence

- `main.tex`, Section 1 (`sec:intro`, lines 102–173):
  `CutAndProjectScheme`, `IsRegularWindow`, `modelSet`, `modelSet_eq_image`, `diffSet`,
  `diffSet_addSubgroup_eq`, `diracComb`, `dualLattice`, `latticeDensity`, `isDeloneSet_modelSet`.
- `main.tex`, Section 3 (`sec:hull`, lines 322–335):
  `shiftedModelSet`, `shiftedModelSet_eq`, `shiftedModelSet_eq_of_sub_mem`.
-/

@[expose] public section

open Filter MeasureTheory Module Set Submodule TopologicalSpace
open scoped InnerProductSpace Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2609_33863

/-! ### Difference sets, Dirac combs, dual lattices, and lattice density -/

section LatticeInvariants

/-- The difference set `Δ_X = {x - y | x, y ∈ X}`. -/
def diffSet {E : Type*} [Sub E] (X : Set E) : Set E :=
  {z | ∃ x ∈ X, ∃ y ∈ X, z = x - y}

lemma diffSet_def {E : Type*} [Sub E] (X : Set E) :
    diffSet X = {z | ∃ x ∈ X, ∃ y ∈ X, z = x - y} := rfl

@[simp] theorem mem_diffSet_iff {E : Type*} [Sub E] {X : Set E} {z : E} :
    z ∈ diffSet X ↔ ∃ x ∈ X, ∃ y ∈ X, z = x - y := Iff.rfl

/-- For any additive subgroup `Γ`, its difference set equals `Γ` itself. -/
theorem diffSet_addSubgroup_eq {E : Type*} [AddGroup E] (Γ : AddSubgroup E) :
    diffSet (Γ : Set E) = (Γ : Set E) := by
  ext z; simp only [mem_diffSet_iff, SetLike.mem_coe]
  exact ⟨fun ⟨x, hx, y, hy, hz⟩ ↦ hz ▸ Γ.sub_mem hx hy,
    fun hz ↦ ⟨z, hz, 0, Γ.zero_mem, (sub_zero z).symm⟩⟩

/-- The Dirac comb `ω_X = ∑_{x ∈ X} δ_x` associated to a point set `X`. -/
noncomputable def diracComb {E : Type*} [MeasurableSpace E] (X : Set E) : Measure E :=
  Measure.sum fun x : X ↦ Measure.dirac (x : E)

/-- The Dirac comb of a uniformly discrete set in Euclidean space is a locally finite measure. -/
theorem isLocallyFiniteMeasure_diracComb_of_isUniformlyDiscrete {d : ℕ} {r : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsUniformlyDiscrete r X) :
    IsLocallyFiniteMeasure (diracComb X) := by
  classical
  refine ⟨fun x ↦ ⟨Metric.ball x (r / 2), Metric.ball_mem_nhds x (half_pos hX.1), ?_⟩⟩
  rw [diracComb, Measure.sum_apply _ measurableSet_ball]
  have hsub : (X ∩ Metric.ball x (r / 2)).Subsingleton := by
    intro y₁ hy₁ y₂ hy₂
    by_contra hne
    have hd1 : dist y₁ x < r / 2 := Metric.mem_ball.mp hy₁.2
    have hd2 : dist x y₂ < r / 2 := Metric.mem_ball'.mp hy₂.2
    linarith [hX.2 y₁ hy₁.1 y₂ hy₂.1 hne, dist_triangle y₁ x y₂]
  by_cases hex : ∃ y : X, (y : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball x (r / 2)
  · obtain ⟨y₀, hy₀⟩ := hex
    have htsum : (∑' y : X, Measure.dirac (y : EuclideanSpace ℝ (Fin d)) (Metric.ball x (r / 2))) =
        Measure.dirac (y₀ : EuclideanSpace ℝ (Fin d)) (Metric.ball x (r / 2)) := by
      refine tsum_eq_single y₀ fun y hy ↦ ?_
      have hnot : (y : EuclideanSpace ℝ (Fin d)) ∉ Metric.ball x (r / 2) := fun hmem ↦
        hy (Subtype.ext (hsub ⟨y.2, hmem⟩ ⟨y₀.2, hy₀⟩))
      simp [Measure.dirac_apply' _ measurableSet_ball, hnot]
    rw [htsum, Measure.dirac_apply' _ measurableSet_ball, Set.indicator_of_mem hy₀]
    exact ENNReal.one_lt_top
  · push Not at hex
    have htsum : (∑' y : X, Measure.dirac (y : EuclideanSpace ℝ (Fin d)) (Metric.ball x (r / 2))) =
        0 := tsum_eq_zero_iff.mpr fun y ↦ by
      simp [Measure.dirac_apply' _ measurableSet_ball, hex y]
    rw [htsum]; exact ENNReal.zero_lt_top

/-- The dual lattice `Γ^* = {y ∈ ℝ^d | ∀ x ∈ Γ, ⟪y, x⟫ ∈ ℤ}` of a `ℤ`-submodule `Γ`. -/
def dualLattice {d : ℕ} (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin d)) where
  carrier := {y | ∀ x ∈ Γ, ∃ k : ℤ, ⟪y, x⟫_ℝ = (k : ℝ)}
  zero_mem' _ _ := ⟨0, by simp⟩
  add_mem' {y₁ y₂} hy₁ hy₂ x hx := by
    obtain ⟨k₁, hk₁⟩ := hy₁ x hx; obtain ⟨k₂, hk₂⟩ := hy₂ x hx
    exact ⟨k₁ + k₂, by rw [inner_add_left, hk₁, hk₂]; push_cast; ring⟩
  smul_mem' c {y} hy x hx := by
    obtain ⟨k, hk⟩ := hy x hx
    refine ⟨c * k, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_left, RCLike.conj_to_real, hk]
    push_cast; ring

/-- The point density `dens(Γ) = covolume(Γ)⁻¹` of a `ℤ`-lattice `Γ` in `EuclideanSpace ℝ (Fin d)`.
-/
noncomputable def latticeDensity {d : ℕ} (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (ZLattice.covolume Γ)⁻¹

/-- For a `ℤ`-basis `b` of `Γ` in `Fin d → ℝ`, `latticeDensity` equals `|det(b₁, …, b_d)|⁻¹`. -/
theorem latticeDensity_eq_inv_abs_det {d : ℕ} (Γ : Submodule ℤ (Fin d → ℝ))
    [DiscreteTopology Γ] [IsZLattice ℝ Γ] (b : Basis (Fin d) ℤ Γ) :
    (ZLattice.covolume Γ)⁻¹ = |(Matrix.of ((↑) ∘ b)).det|⁻¹ := by
  rw [ZLattice.covolume_eq_det Γ b]

end LatticeInvariants

/-! ### Cut-and-project schemes, regular windows, and shifted model sets -/

section CutAndProjectDefs

/-- An orthogonal Euclidean cut-and-project scheme `(ℝ^d, ℝ^p, L̃)` where `L̃ ⊂ ℝ^d × ℝ^p` is a
full `ℤ`-lattice whose physical projection is injective and whose internal projection is dense. -/
structure CutAndProjectScheme (d p : ℕ) where
  /-- The higher-dimensional lattice `L̃ ⊂ ℝ^d × ℝ^p`. -/
  lattice : Submodule ℤ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p))
  /-- Discreteness of `L̃`. -/
  discrete : DiscreteTopology lattice
  /-- Full-rank lattice condition on `L̃`. -/
  zlattice : IsZLattice ℝ lattice
  /-- Injectivity of the physical projection restricted to `L̃`. -/
  injPhys : Function.Injective (fun z : lattice ↦ z.1.1)
  /-- Density of the internal projection of `L̃` in `ℝ^p`. -/
  denseInt : DenseRange (fun z : lattice ↦ z.1.2)

attribute [instance] CutAndProjectScheme.discrete CutAndProjectScheme.zlattice

/-- A regular acceptance window `W ⊂ ℝ^p`: bounded Borel with nonempty interior and measure-zero
boundary. -/
structure IsRegularWindow {p : ℕ} (W : Set (EuclideanSpace ℝ (Fin p))) : Prop where
  /-- `W` is Borel measurable. -/
  measurableSet : MeasurableSet W
  /-- `W` is bounded. -/
  isBounded : Bornology.IsBounded W
  /-- `W` has nonempty interior. -/
  nonemptyInterior : (interior W).Nonempty
  /-- The topological boundary `∂W` has Lebesgue measure zero. -/
  measureFrontier : MeasureTheory.volume (frontier W) = 0

variable {d p : ℕ}

/-- The model set `Λ(W) = π_phys(L̃ ∩ π_int⁻¹(W))` associated to a cut-and-project scheme `C` and
window `W`. -/
def modelSet (C : CutAndProjectScheme d p) (W : Set (EuclideanSpace ℝ (Fin p))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ z ∈ C.lattice, z.1 = x ∧ z.2 ∈ W}

lemma modelSet_def (C : CutAndProjectScheme d p) (W : Set (EuclideanSpace ℝ (Fin p))) :
    modelSet C W = {x | ∃ z ∈ C.lattice, z.1 = x ∧ z.2 ∈ W} := rfl

@[simp] theorem mem_modelSet_iff {C : CutAndProjectScheme d p}
    {W : Set (EuclideanSpace ℝ (Fin p))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ modelSet C W ↔ ∃ z ∈ C.lattice, z.1 = x ∧ z.2 ∈ W := Iff.rfl

/-- Equivalent image expression `Λ(W) = π_phys(L̃ ∩ π_int⁻¹(W))`. -/
theorem modelSet_eq_image (C : CutAndProjectScheme d p) (W : Set (EuclideanSpace ℝ (Fin p))) :
    modelSet C W = Prod.fst '' ((C.lattice : Set _) ∩ Prod.snd ⁻¹' W) := by
  ext x; simp [modelSet]

/-- The shifted model set `Λ_{(a,b)} = a + Λ(-b + W)` for `(a, b) ∈ ℝ^d × ℝ^p`. -/
def shiftedModelSet (C : CutAndProjectScheme d p) (W : Set (EuclideanSpace ℝ (Fin p)))
    (a : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  a +ᵥ modelSet C ((-b) +ᵥ W)

lemma shiftedModelSet_def (C : CutAndProjectScheme d p) (W : Set (EuclideanSpace ℝ (Fin p)))
    (a : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin p)) :
    shiftedModelSet C W a b = a +ᵥ modelSet C ((-b) +ᵥ W) := rfl

/-- Explicit point membership `Λ_{(a,b)} = {x + a | (x, x') ∈ L̃, x' + b ∈ W}`. -/
theorem shiftedModelSet_eq (C : CutAndProjectScheme d p) (W : Set (EuclideanSpace ℝ (Fin p)))
    (a : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin p)) :
    shiftedModelSet C W a b =
      {y | ∃ z ∈ C.lattice, z.1 + a = y ∧ z.2 + b ∈ W} := by
  ext y
  simp only [shiftedModelSet, Set.mem_vadd_set, vadd_eq_add, mem_modelSet_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨z, hzL, rfl, hzW⟩, rfl⟩
    obtain ⟨w, hwW, hzw⟩ := hzW
    refine ⟨z, hzL, (add_comm a z.1).symm, ?_⟩
    have hsum : z.2 + b = w := by
      have h1 : -b + w = z.2 := hzw
      calc z.2 + b = (-b + w) + b := by rw [h1]
        _ = w := neg_add_cancel_comm b w
    rwa [hsum]
  · rintro ⟨z, hzL, rfl, hzW⟩
    refine ⟨z.1, ⟨z, hzL, rfl, ⟨z.2 + b, hzW, ?_⟩⟩, add_comm a z.1⟩
    simp

@[simp] theorem mem_shiftedModelSet_iff {C : CutAndProjectScheme d p}
    {W : Set (EuclideanSpace ℝ (Fin p))} {a : EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin p)} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ shiftedModelSet C W a b ↔ ∃ z ∈ C.lattice, z.1 + a = y ∧ z.2 + b ∈ W := by
  rw [shiftedModelSet_eq]; rfl

@[simp] theorem shiftedModelSet_zero (C : CutAndProjectScheme d p)
    (W : Set (EuclideanSpace ℝ (Fin p))) :
    shiftedModelSet C W 0 0 = modelSet C W := by
  ext x; simp [shiftedModelSet]

theorem vadd_shiftedModelSet (C : CutAndProjectScheme d p) (W : Set (EuclideanSpace ℝ (Fin p)))
    (t a : EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin p)) :
    t +ᵥ shiftedModelSet C W a b = shiftedModelSet C W (t + a) b := by
  ext y
  simp only [Set.mem_vadd_set, vadd_eq_add, mem_shiftedModelSet_iff]
  constructor
  · rintro ⟨u, ⟨z, hzL, rfl, hzW⟩, rfl⟩
    exact ⟨z, hzL, by abel, hzW⟩
  · rintro ⟨z, hzL, rfl, hzW⟩
    exact ⟨z.1 + a, ⟨z, hzL, rfl, hzW⟩, by abel⟩

/-- Lattice periodicity: if `(a, b) - (a', b') ∈ L̃`, then `Λ_{(a,b)} = Λ_{(a',b')}`. -/
theorem shiftedModelSet_eq_of_sub_mem (C : CutAndProjectScheme d p)
    (W : Set (EuclideanSpace ℝ (Fin p))) {a a' : EuclideanSpace ℝ (Fin d)}
    {b b' : EuclideanSpace ℝ (Fin p)} (h : (a, b) - (a', b') ∈ C.lattice) :
    shiftedModelSet C W a b = shiftedModelSet C W a' b' := by
  ext y
  simp only [mem_shiftedModelSet_iff]
  constructor
  · rintro ⟨z, hzL, rfl, hzW⟩
    refine ⟨z + ((a, b) - (a', b')), C.lattice.add_mem hzL h, ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.fst_sub]; abel
    · have hsum : (z + ((a, b) - (a', b'))).2 + b' = z.2 + b := by
        simp only [Prod.snd_add, Prod.snd_sub]; abel
      rwa [hsum]
  · rintro ⟨z, hzL, rfl, hzW⟩
    refine ⟨z - ((a, b) - (a', b')), C.lattice.sub_mem hzL h, ?_, ?_⟩
    · simp only [Prod.fst_sub]; abel
    · have hsum : (z - ((a, b) - (a', b'))).2 + b = z.2 + b' := by
        simp only [Prod.snd_sub]; abel
      rwa [hsum]

end CutAndProjectDefs

/-! ### Uniform Delone bounds for shifted model sets -/

section ModelSetDelone

variable {d p : ℕ}

/-- Every bounded window `W` yields a uniform separation radius `r > 0` for all shifted model sets
`Λ_{(a,b)}`. -/
theorem exists_isUniformlyDiscrete_shiftedModelSet (C : CutAndProjectScheme d p)
    {W : Set (EuclideanSpace ℝ (Fin p))} (hW : Bornology.IsBounded W) :
    ∃ r > 0, ∀ a b, IsUniformlyDiscrete r (shiftedModelSet C W a b) := by
  classical
  obtain ⟨M₀, hM₀⟩ := hW.subset_closedBall 0
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hWM : W ⊆ Metric.closedBall 0 M :=
    hM₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let K : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) :=
    Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 (2 * M)
  have hK_cpt : IsCompact K := (isCompact_closedBall 0 1).prod (isCompact_closedBall 0 (2 * M))
  have hL_closed : IsClosed
      (C.lattice.toAddSubgroup : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p))) := by
    have : DiscreteTopology C.lattice.toAddSubgroup := C.discrete
    exact C.lattice.toAddSubgroup.isClosed_of_discreteTopology
  have hFK_cpt : IsCompact ((C.lattice.toAddSubgroup : Set _) ∩ K) := hK_cpt.inter_left hL_closed
  have hFK_fin : ((C.lattice : Set _) ∩ K).Finite := by
    have : DiscreteTopology C.lattice := C.discrete
    have hpre : IsCompact ((Subtype.val : C.lattice → _) ⁻¹' K) :=
      (hL_closed.isClosedEmbedding_subtypeVal).isCompact_preimage hK_cpt
    exact (hpre.finite_of_discrete.image Subtype.val).subset
      (by rintro x ⟨hxL, hxK⟩; exact ⟨⟨x, hxL⟩, hxK, rfl⟩)
  let F₀ : Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) :=
    hFK_fin.toFinset.filter (fun z ↦ z ≠ 0)
  have hF₀_pos : ∀ z ∈ F₀, 0 < ‖z.1‖ := by
    intro z hz
    have hz_mem := Finset.mem_filter.mp hz
    have hzL : z ∈ C.lattice := (hFK_fin.mem_toFinset.mp hz_mem.1).1
    rw [norm_pos_iff]
    intro hz1
    have heq : (⟨z, hzL⟩ : C.lattice) = 0 := C.injPhys hz1
    exact hz_mem.2 (congrArg Subtype.val heq)
  by_cases hF₀ : F₀.Nonempty
  · let r : ℝ := min 1 (F₀.inf' hF₀ (fun z ↦ ‖z.1‖))
    have hr : 0 < r := lt_min zero_lt_one ((Finset.lt_inf'_iff hF₀).mpr hF₀_pos)
    refine ⟨r, hr, fun a b ↦ ⟨hr, fun x hx y hy hne ↦ ?_⟩⟩
    obtain ⟨z₁, hz₁L, rfl, hz₁W⟩ := mem_shiftedModelSet_iff.mp hx
    obtain ⟨z₂, hz₂L, rfl, hz₂W⟩ := mem_shiftedModelSet_iff.mp hy
    let z := z₁ - z₂
    have hzL : z ∈ C.lattice := C.lattice.sub_mem hz₁L hz₂L
    have hz0 : z ≠ 0 := fun h0 ↦ hne (by
      have h1 : z₁.1 = z₂.1 := sub_eq_zero.mp (congrArg Prod.fst h0)
      rw [h1])
    have hz2_norm : ‖z.2‖ ≤ 2 * M := by
      have h1 : ‖z₁.2 + b‖ ≤ M := by simpa [Metric.mem_closedBall] using hWM hz₁W
      have h2 : ‖z₂.2 + b‖ ≤ M := by simpa [Metric.mem_closedBall] using hWM hz₂W
      have heq : z.2 = (z₁.2 + b) - (z₂.2 + b) := by simp [z]
      rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
    by_cases h1 : 1 ≤ dist (z₁.1 + a) (z₂.1 + a)
    · exact (min_le_left _ _).trans h1
    · push Not at h1
      have hzK : z ∈ K := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right]
          have hd : ‖z.1‖ = dist (z₁.1 + a) (z₂.1 + a) := by
            rw [dist_eq_norm, show z₁.1 + a - (z₂.1 + a) = z.1 by simp [z]]
          linarith
        · rw [Metric.mem_closedBall, dist_zero_right]; exact hz2_norm
      have hzF₀ : z ∈ F₀ := Finset.mem_filter.mpr ⟨hFK_fin.mem_toFinset.mpr ⟨hzL, hzK⟩, hz0⟩
      have hle : r ≤ ‖z.1‖ := (min_le_right _ _).trans (Finset.inf'_le _ hzF₀)
      have hd : ‖z.1‖ = dist (z₁.1 + a) (z₂.1 + a) := by
        rw [dist_eq_norm, show z₁.1 + a - (z₂.1 + a) = z.1 by simp [z]]
      rwa [← hd]
  · rw [Finset.not_nonempty_iff_eq_empty] at hF₀
    refine ⟨1, zero_lt_one, fun a b ↦ ⟨zero_lt_one, fun x hx y hy hne ↦ ?_⟩⟩
    obtain ⟨z₁, hz₁L, rfl, hz₁W⟩ := mem_shiftedModelSet_iff.mp hx
    obtain ⟨z₂, hz₂L, rfl, hz₂W⟩ := mem_shiftedModelSet_iff.mp hy
    let z := z₁ - z₂
    have hzL : z ∈ C.lattice := C.lattice.sub_mem hz₁L hz₂L
    have hz0 : z ≠ 0 := fun h0 ↦ hne (by
      have h1 : z₁.1 = z₂.1 := sub_eq_zero.mp (congrArg Prod.fst h0)
      rw [h1])
    have hz2_norm : ‖z.2‖ ≤ 2 * M := by
      have h1 : ‖z₁.2 + b‖ ≤ M := by simpa [Metric.mem_closedBall] using hWM hz₁W
      have h2 : ‖z₂.2 + b‖ ≤ M := by simpa [Metric.mem_closedBall] using hWM hz₂W
      have heq : z.2 = (z₁.2 + b) - (z₂.2 + b) := by simp [z]
      rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
    by_contra hlt; push Not at hlt
    have hzK : z ∈ K := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        have hd : ‖z.1‖ = dist (z₁.1 + a) (z₂.1 + a) := by
          rw [dist_eq_norm, show z₁.1 + a - (z₂.1 + a) = z.1 by simp [z]]
        linarith
      · rw [Metric.mem_closedBall, dist_zero_right]; exact hz2_norm
    have hzF₀ : z ∈ F₀ := Finset.mem_filter.mpr ⟨hFK_fin.mem_toFinset.mpr ⟨hzL, hzK⟩, hz0⟩
    rw [hF₀] at hzF₀; exact Finset.notMem_empty _ hzF₀

/-- Every window `W` with nonempty interior yields a uniform covering radius `R > 0` for all
shifted model sets `Λ_{(a,b)}`. -/
theorem exists_isRelativelyDense_shiftedModelSet (C : CutAndProjectScheme d p)
    {W : Set (EuclideanSpace ℝ (Fin p))} (hW : (interior W).Nonempty) :
    ∃ R > 0, ∀ a b, IsRelativelyDense R (shiftedModelSet C W a b) := by
  classical
  obtain ⟨w₀, hw₀⟩ := hW
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior w₀ hw₀
  let bL := Module.Free.chooseBasis ℤ C.lattice
  let bR := bL.ofZLatticeBasis ℝ C.lattice
  have hspan : Submodule.span ℤ (Set.range bR) = C.lattice := bL.ofZLatticeBasis_span ℝ
  have h𝓕_bdd : Bornology.IsBounded (ZSpan.fundamentalDomain bR) :=
    ZSpan.fundamentalDomain_isBounded bR
  obtain ⟨C₀, hC₀⟩ := h𝓕_bdd.subset_closedBall 0
  let C₁ : ℝ := max C₀ 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h𝓕_sub : ZSpan.fundamentalDomain bR ⊆ Metric.closedBall 0 C₁ :=
    hC₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hcov : Metric.closedBall (-w₀) C₁ ⊆
      ⋃ z : C.lattice, Metric.ball z.1.2 (δ / 2) := fun u _ ↦ by
    obtain ⟨z, hz⟩ := Metric.denseRange_iff.mp C.denseInt u (δ / 2) (half_pos hδ_pos)
    exact Set.mem_iUnion.mpr ⟨z, by simpa [Metric.mem_ball, dist_comm] using hz⟩
  obtain ⟨I, hI⟩ := (isCompact_closedBall (-w₀) C₁).elim_finite_subcover
    (fun z : C.lattice ↦ Metric.ball z.1.2 (δ / 2)) (fun _ ↦ Metric.isOpen_ball) hcov
  let M₁ : ℝ := ∑ z ∈ I, ‖z.1.1‖
  have hM₁_nonneg : 0 ≤ M₁ := Finset.sum_nonneg fun z _ ↦ norm_nonneg _
  let R : ℝ := C₁ + M₁ + 1
  have hR : 0 < R := by linarith
  refine ⟨R, hR, fun a b ↦ ⟨hR, fun x ↦ ?_⟩⟩
  obtain ⟨z₀, hz₀_mem, _⟩ :=
    ZSpan.exist_unique_vadd_mem_fundamentalDomain bR (x - a, 2 • w₀ - b)
  have hz₀L : (z₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) ∈ C.lattice :=
    (SetLike.ext_iff.mp hspan z₀.1).mp z₀.2
  let f := z₀ +ᵥ (x - a, 2 • w₀ - b)
  have hf_norm : ‖f‖ ≤ C₁ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using h𝓕_sub hz₀_mem
  have hf2_ball : -w₀ + f.2 ∈ Metric.closedBall (-w₀) C₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm, show -w₀ + f.2 - -w₀ = f.2 by abel]
    exact (norm_snd_le f).trans hf_norm
  obtain ⟨zi, hziI, hzi_ball⟩ := Set.mem_iUnion₂.mp (hI hf2_ball)
  let z := -(z₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) + zi.1
  have hzL : z ∈ C.lattice := C.lattice.add_mem (C.lattice.neg_mem hz₀L) zi.2
  have hf_eq : f =
      (z₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin p)) + (x - a, 2 • w₀ - b) := rfl
  have h1 : f.1 = z₀.1.1 + (x - a) := congrArg Prod.fst hf_eq
  have h2 : f.2 = z₀.1.2 + (2 • w₀ - b) := congrArg Prod.snd hf_eq
  have hz2_W : z.2 + b ∈ W := by
    apply interior_subset
    apply hδ_sub
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : z.2 + b - w₀ = zi.1.2 - (-w₀ + f.2) := by
      have hzs : z.2 = -z₀.1.2 + zi.1.2 := rfl
      rw [hzs, h2]; abel
    rw [heq, ← dist_eq_norm]
    have hzi_dist : dist (-w₀ + f.2) zi.1.2 < δ / 2 := Metric.mem_ball.mp hzi_ball
    rw [dist_comm] at hzi_dist
    exact lt_trans hzi_dist (half_lt_self hδ_pos)
  refine ⟨z.1 + a, mem_shiftedModelSet_iff.mpr ⟨z, hzL, rfl, hz2_W⟩, ?_⟩
  have hdiff : x - (z.1 + a) = f.1 - zi.1.1 := by
    have hzf : z.1 = -z₀.1.1 + zi.1.1 := rfl
    rw [hzf, h1]; abel
  rw [dist_eq_norm, hdiff]
  have hf1 : ‖f.1‖ ≤ C₁ := (norm_fst_le f).trans hf_norm
  have hzi1 : ‖zi.1.1‖ ≤ M₁ :=
    Finset.single_le_sum (f := fun u : C.lattice ↦ ‖u.1.1‖) (fun u _ ↦ norm_nonneg _) hziI
  exact (norm_sub_le _ _).trans (by linarith)

/-- Every regular window `W` admits uniform Delone parameters `(r, R)` for all shifted model sets
`Λ_{(a,b)}`. -/
theorem exists_isDeloneWith_shiftedModelSet (C : CutAndProjectScheme d p)
    {W : Set (EuclideanSpace ℝ (Fin p))} (hW : IsRegularWindow W) :
    ∃ r R : ℝ, ∀ a b, IsDeloneWith r R (shiftedModelSet C W a b) := by
  obtain ⟨r, hr, hud⟩ := exists_isUniformlyDiscrete_shiftedModelSet C hW.isBounded
  obtain ⟨R, hR, hrd⟩ := exists_isRelativelyDense_shiftedModelSet C hW.nonemptyInterior
  exact ⟨r, R, fun a b ↦ ⟨hud a b, hrd a b⟩⟩

/-- Every regular model set `Λ(W)` is a Delone set. -/
theorem isDeloneSet_modelSet (C : CutAndProjectScheme d p)
    {W : Set (EuclideanSpace ℝ (Fin p))} (hW : IsRegularWindow W) :
    IsDeloneSet (modelSet C W) := by
  obtain ⟨r, R, hdel⟩ := exists_isDeloneWith_shiftedModelSet C hW
  exact ⟨r, R, shiftedModelSet_zero C W ▸ hdel 0 0⟩

end ModelSetDelone

/-! ### Instantiation on the 1D Fibonacci quasicrystal -/

section FibonacciCutAndProject

/-- Continuous linear equivalence `(EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
EuclideanSpace ℝ (Fin 2)` mapping `(u, v)` to `uvToXY (u 0) (v 0)`. -/
noncomputable def fibAmbEquiv :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ({ toFun := fun p ↦ uvToXY (p.1.ofLp 0) (p.2.ofLp 0)
     invFun := fun x ↦
       (WithLp.toLp 2 ![(xyToUV x).1], WithLp.toLp 2 ![(xyToUV x).2])
     left_inv := fun p ↦ by
       ext i <;> fin_cases i <;> simp [xyToUV_uvToXY]
     right_inv := fun x ↦ by
       simp [uvToXY_xyToUV]
     map_add' := fun p q ↦ by
       change fibCoordEquiv (p.1.ofLp 0 + q.1.ofLp 0, p.2.ofLp 0 + q.2.ofLp 0) =
         fibCoordEquiv (p.1.ofLp 0, p.2.ofLp 0) + fibCoordEquiv (q.1.ofLp 0, q.2.ofLp 0)
       rw [← Prod.mk_add_mk, map_add]
     map_smul' := fun c p ↦ by
       change fibCoordEquiv (c * p.1.ofLp 0, c * p.2.ofLp 0) =
         c • fibCoordEquiv (p.1.ofLp 0, p.2.ofLp 0)
       have hsm : (c * p.1.ofLp 0, c * p.2.ofLp 0) = c • (p.1.ofLp 0, p.2.ofLp 0) := rfl
       rw [hsm, map_smul] } :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)).toContinuousLinearEquiv

@[simp] theorem fibAmbEquiv_apply (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    fibAmbEquiv p = uvToXY (p.1.ofLp 0) (p.2.ofLp 0) := rfl

/-- The square lattice `ℤ²` pulled back to physical/internal coordinates `(u, v)`. -/
noncomputable def fibProdLattice :
    Submodule ℤ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  ZLattice.comap ℝ fibLattice fibAmbEquiv.toLinearMap

/-- Discreteness of `fibProdLattice`. -/
instance instDiscreteTopologyFibProdLattice : DiscreteTopology fibProdLattice := by
  let f : fibProdLattice → fibLattice := fun z ↦ ⟨fibAmbEquiv z.1, z.2⟩
  have hf_cont : Continuous f :=
    (fibAmbEquiv.continuous.comp continuous_subtype_val).subtype_mk _
  have hf_inj : Function.Injective f :=
    fun z₁ z₂ h ↦ Subtype.ext (fibAmbEquiv.injective (congrArg Subtype.val h))
  rw [discreteTopology_iff_isOpen_singleton]
  intro z
  have hpre : f ⁻¹' {f z} = {z} := by
    ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact hf_inj.eq_iff
  rw [← hpre]
  exact (isOpen_discrete {f z}).preimage hf_cont

/-- `fibProdLattice` is a full `ℤ`-lattice in `EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)`.
-/
instance instIsZLatticeFibProdLattice : IsZLattice ℝ fibProdLattice where
  span_top := by
    rw [eq_top_iff]
    intro p _
    have hmem : fibAmbEquiv p ∈ Submodule.span ℝ (fibLattice : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [instIsZLatticeFibLattice.span_top]; exact Submodule.mem_top
    have hmap : fibAmbEquiv.symm (fibAmbEquiv p) ∈
        Submodule.map fibAmbEquiv.symm.toLinearMap
          (Submodule.span ℝ (fibLattice : Set (EuclideanSpace ℝ (Fin 2)))) :=
      Submodule.mem_map_of_mem hmem
    rw [fibAmbEquiv.symm_apply_apply, Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨x, hxL, rfl⟩
    change fibAmbEquiv (fibAmbEquiv.symm x) ∈ fibLattice
    rwa [fibAmbEquiv.apply_symm_apply]

/-- Homeomorphism between `EuclideanSpace ℝ (Fin 1)` and `ℝ` via coordinate `0`. -/
noncomputable def euclidOneHomeomorph : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ where
  toFun v := v.ofLp 0
  invFun t := WithLp.toLp 2 ![t]
  left_inv v := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_apply (0 : Fin 1)).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous
  continuous_invFun :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i; exact continuous_id)

@[simp] theorem euclidOneHomeomorph_apply (v : EuclideanSpace ℝ (Fin 1)) :
    euclidOneHomeomorph v = v.ofLp 0 := rfl

@[simp] theorem euclidOneHomeomorph_symm_apply (t : ℝ) :
    euclidOneHomeomorph.symm t = WithLp.toLp 2 ![t] := rfl

/-- The 1D Fibonacci cut-and-project scheme in `CutAndProjectScheme 1 1`. -/
noncomputable def fibCutAndProject : CutAndProjectScheme 1 1 where
  lattice := fibProdLattice
  discrete := inferInstance
  zlattice := inferInstance
  injPhys := by
    intro z₁ z₂ h1
    have hproj : fibPhysSubspace.starProjection (fibAmbEquiv z₁.1) =
        fibPhysSubspace.starProjection (fibAmbEquiv z₂.1) := by
      have hu : z₁.1.1.ofLp 0 = z₂.1.1.ofLp 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h1
      rw [starProjection_fibPhysSubspace_apply, starProjection_fibPhysSubspace_apply]
      have hi1 : ⟪fibAmbEquiv z₁.1, fibPhysVec⟫_ℝ = z₁.1.1.ofLp 0 := by
        rw [fibAmbEquiv_apply]
        exact congrArg Prod.fst (xyToUV_uvToXY (z₁.1.1.ofLp 0) (z₁.1.2.ofLp 0))
      have hi2 : ⟪fibAmbEquiv z₂.1, fibPhysVec⟫_ℝ = z₂.1.1.ofLp 0 := by
        rw [fibAmbEquiv_apply]
        exact congrArg Prod.fst (xyToUV_uvToXY (z₂.1.1.ofLp 0) (z₂.1.2.ofLp 0))
      rw [hi1, hi2, hu]
    have hlat := injective_starProjection_fibPhysSubspace_fibLattice
      (a₁ := ⟨fibAmbEquiv z₁.1, z₁.2⟩) (a₂ := ⟨fibAmbEquiv z₂.1, z₂.2⟩) hproj
    exact Subtype.ext (fibAmbEquiv.injective (congrArg Subtype.val hlat))
  denseInt := by
    let ψ : fibIntSubspace → EuclideanSpace ℝ (Fin 1) :=
      fun w ↦ euclidOneHomeomorph.symm ⟪(w : EuclideanSpace ℝ (Fin 2)), fibIntVec⟫_ℝ
    have hψ_cont : Continuous ψ :=
      euclidOneHomeomorph.symm.continuous.comp (continuous_subtype_val.inner continuous_const)
    have hψ_surj : Function.Surjective ψ := fun v ↦ by
      let t := v.ofLp 0
      refine ⟨⟨(t / ‖fibIntVec‖ ^ 2) • fibIntVec,
        Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩, ?_⟩
      ext i; fin_cases i
      simp only [ψ, euclidOneHomeomorph_symm_apply, inner_smul_left,
        real_inner_self_eq_norm_sq, RCLike.conj_to_real]
      exact div_mul_cancel₀ t norm_sq_fibIntVec_pos.ne'
    let bij : fibProdLattice → fibLattice := fun z ↦ ⟨fibAmbEquiv z.1, z.2⟩
    let proj : fibLattice → fibIntSubspace :=
      fun x ↦ fibIntSubspace.orthogonalProjectionOnto (x : EuclideanSpace ℝ (Fin 2))
    have hcomp : ψ ∘ (proj ∘ bij) = (fun z : fibProdLattice ↦ z.1.2) := by
      ext z i; fin_cases i
      simp only [Function.comp_apply, ψ, proj, bij, euclidOneHomeomorph_symm_apply,
        inner_orthogonalProjectionOnto_fibIntSubspace]
      exact congrArg Prod.snd (xyToUV_uvToXY (z.1.1.ofLp 0) (z.1.2.ofLp 0))
    have hbij : Function.Bijective bij :=
      ⟨fun z₁ z₂ h ↦ Subtype.ext (fibAmbEquiv.injective (congrArg Subtype.val h)),
       fun x ↦ ⟨⟨fibAmbEquiv.symm x.1, by
         change fibAmbEquiv (fibAmbEquiv.symm x.1) ∈ fibLattice
         rw [fibAmbEquiv.apply_symm_apply]; exact x.2⟩,
         Subtype.ext (fibAmbEquiv.apply_symm_apply x.1)⟩⟩
    have hproj_cont : Continuous proj :=
      fibIntSubspace.orthogonalProjectionOnto.continuous.comp continuous_subtype_val
    have hdense1 : DenseRange (proj ∘ bij) :=
      denseRange_starProjection_fibIntSubspace_fibLattice.comp hbij.surjective.denseRange hproj_cont
    rw [← hcomp]
    exact hψ_surj.denseRange.comp hdense1 hψ_cont

/-- The 1D Fibonacci Voronoi window `(- (1 + τ⁻¹)/2, (1 + τ⁻¹)/2)` in `EuclideanSpace ℝ (Fin 1)`.
-/
noncomputable def fibWindow1D : Set (EuclideanSpace ℝ (Fin 1)) :=
  {v | |v.ofLp 0| < (1 + Real.goldenRatio⁻¹) / 2}

@[simp]
theorem mem_fibWindow1D_iff (v : EuclideanSpace ℝ (Fin 1)) :
    v ∈ fibWindow1D ↔ |v.ofLp 0| < (1 + Real.goldenRatio⁻¹) / 2 :=
  Iff.rfl

private lemma fibWindow1D_eq_preimage :
    fibWindow1D = euclidOneHomeomorph ⁻¹'
      Set.Ioo (-((1 + Real.goldenRatio⁻¹) / 2)) ((1 + Real.goldenRatio⁻¹) / 2) := by
  ext v; simp [abs_lt]

/-- `fibWindow1D` is a regular acceptance window. -/
theorem isRegularWindow_fibWindow1D : IsRegularWindow fibWindow1D where
  measurableSet := by
    rw [fibWindow1D_eq_preimage]
    exact measurableSet_Ioo.preimage euclidOneHomeomorph.continuous.measurable
  isBounded := by
    refine isBounded_iff_forall_norm_le.mpr ⟨(1 + Real.goldenRatio⁻¹) / 2, fun v hv ↦ ?_⟩
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
    exact hv.le
  nonemptyInterior := by
    have hopen : IsOpen fibWindow1D := by
      rw [fibWindow1D_eq_preimage]; exact isOpen_Ioo.preimage euclidOneHomeomorph.continuous
    rw [hopen.interior_eq]
    refine ⟨0, ?_⟩
    simp only [fibWindow1D, mem_ofPred_eq, PiLp.zero_apply, abs_zero]
    linarith [inv_goldenRatio_pos]
  measureFrontier := by
    have hfr : frontier fibWindow1D = euclidOneHomeomorph ⁻¹'
        {-((1 + Real.goldenRatio⁻¹) / 2), (1 + Real.goldenRatio⁻¹) / 2} := by
      rw [fibWindow1D_eq_preimage, ← euclidOneHomeomorph.preimage_frontier,
        frontier_Ioo (by linarith [inv_goldenRatio_pos])]
    have hfin : (frontier fibWindow1D).Finite := by
      rw [hfr]
      exact (by simp : ({-((1 + Real.goldenRatio⁻¹) / 2),
        (1 + Real.goldenRatio⁻¹) / 2} : Set ℝ).Finite).preimage euclidOneHomeomorph.injective.injOn
    exact hfin.measure_zero MeasureTheory.volume

end FibonacciCutAndProject

end Papers.arxiv_2609_33863
