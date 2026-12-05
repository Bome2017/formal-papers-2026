module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyuan Qu, Chengliang Tian, Guangwu Xu,
   "A Note on Banaszczyk's Inequality", arXiv:2605.10461 (v1), https://arxiv.org/abs/2605.10461.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SpherePacking.DensestLattice
public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.Algebra.Module.ZLattice.Summable
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.Fourier.PoissonSummation

/-!
# Section 2: Preliminaries and the Poisson Summation Formula

This module formalizes Section 2 (`\label{section_preliminaries}`) of Hongyuan Qu, Chengliang Tian,
and Guangwu Xu, *"A Note on Banaszczyk's Inequality"* (`arXiv:2605.10461v1`), on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`,
`Submodule ℤ (EuclideanSpace ℝ (Fin n))`, `ZLattice.successiveMin`, `ZLattice.dual`,
`ZLattice.covolume`, `Metric.infDist`, and `SchwartzMap.gaussian`):

1. **Discreteness and $\mathbb{Z}$-bases** (lines 110–117):
   `exists_pos_ball_inter_eq_singleton_zero`, `exists_int_basis_eq_range`.
2. **Successive minima $\lambda_i(L)$** (lines 117–120):
   `successiveMinimum`, `successiveMinimumNat`, `successiveMinimumNat_eq_successiveMinimum`,
   `isLeast_successiveMinimum`, `successiveMinimum_pos`, `successiveMinimum_nonneg`,
   `monotone_successiveMinimum`, `exists_norm_eq_successiveMinimum_zero`,
   `successiveMinimum_zero_le_norm`, `successiveMinimum_zero_eq_minNorm`,
   `inter_ball_eq_singleton_zero_of_le_successiveMinimum_zero`,
   `diff_ball_eq_diff_singleton_zero_of_le_successiveMinimum_zero`.
3. **Dual lattice $L^*$ and biduality $(L^*)^* = L$** (lines 121–125):
   `mem_dual_iff_mem_span_and_inner_int`, `dual_dual_eq`.
4. **Distance to a lattice $\mathrm{dist}(\bm{x}, L) = \min_{\bm{v} \in L} \|\bm{x} - \bm{v}\|$**
   (lines 125–128): `latticeDist`, `exists_mem_norm_sub_eq_latticeDist`,
   `isLeast_norm_sub_latticeDist`, `latticeDist_le_norm_sub`, `latticeDist_le_norm_add`,
   `latticeDist_nonneg`, `latticeDist_zero`.
5. **Gaussian $\rho_s$, discrete sum $\rho_s(S)$, Fourier transform $\hat{\rho}_s$, and Lemma 1
   (Poisson summation)** (lines 136–146): `gaussianVec`, `gaussianScalar`, `gaussianSetSum`,
   `latticeCoset`, `summable_gaussianVec_add`, `gaussianSetSum_latticeCoset_eq_tsum`,
   `gaussianSetSum_lattice_eq_tsum`, `gaussianSetSum_lattice_pos`,
   `one_le_gaussianSetSum_lattice`, `one_lt_gaussianSetSum_lattice`, `fourier_gaussianVec`,
   `poisson_summation_coset_complex`, `poisson_summation_coset_real`, `poisson_summation_lattice`,
   `gaussianSetSum_latticeCoset_le`, `gaussianVec_inv_mul_le`, `gaussianSetSum_latticeCoset_mul_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_10461

open Complex MeasureTheory Metric Module Set Submodule
open scoped FourierTransform Pointwise Real RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Discreteness and full-rank $\mathbb{Z}$-basis of a lattice -/

/-- Discreteness characterization of a lattice $L \subset \mathbb{R}^n$ (Section 2, line 113). -/
theorem exists_pos_ball_inter_eq_singleton_zero {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] :
    ∃ δ > 0, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ ∩
      (L : Set (EuclideanSpace ℝ (Fin n))) = {0} := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (isOpen_discrete {(0 : L)}) 0 (Set.mem_singleton 0)
  refine ⟨δ, hδ, Set.Subset.antisymm (fun x ⟨hxball, hxL⟩ ↦ ?_) ?_⟩
  · have hx0 : (⟨x, hxL⟩ : L) ∈ ({(0 : L)} : Set L) :=
      hsub (by simpa [Metric.mem_ball, Subtype.dist_eq] using hxball)
    exact Set.mem_singleton_iff.mpr (congrArg Subtype.val (Set.mem_singleton_iff.mp hx0))
  · rintro x rfl; exact ⟨Metric.mem_ball_self hδ, L.zero_mem⟩

/-- Full equivalence characterizing discreteness of an additive subgroup
$L \subset \mathbb{R}^n$ (Section 2, line 113): $L$ is discrete iff there exists $\delta > 0$
such that $\mathcal{B}(\bm{0}, \delta) \cap L = \{\bm{0}\}$. -/
theorem discreteTopology_iff_exists_pos_ball_inter_eq_singleton_zero {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    DiscreteTopology L ↔
      ∃ δ > 0, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ ∩
        (L : Set (EuclideanSpace ℝ (Fin n))) = {0} := by
  refine ⟨fun _ ↦ exists_pos_ball_inter_eq_singleton_zero L, fun ⟨δ, hδ, hball⟩ ↦ ?_⟩
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  rw [Metric.isOpen_iff]
  rintro y rfl
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  have hdiff : (z : EuclideanSpace ℝ (Fin n)) - (y : EuclideanSpace ℝ (Fin n)) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ ∩ (L : Set (EuclideanSpace ℝ (Fin n))) := by
    refine ⟨?_, L.sub_mem z.2 y.2⟩
    simpa [Metric.mem_ball, dist_eq_norm, Subtype.dist_eq] using hz
  rw [hball, Set.mem_singleton_iff, sub_eq_zero] at hdiff
  exact Set.mem_singleton_iff.mpr (Subtype.ext hdiff)

/-- General rank-$r$ $\mathbb{Z}$-basis characterization of any discrete lattice
$L \subset \mathbb{R}^n$ (Section 2, lines 113–117): every discrete subgroup
$L \subset \mathbb{R}^n$ admits $r = \dim(\mathrm{span}_{\mathbb{R}} L) \le n$ vectors
$\bm{b}_1, \dots, \bm{b}_r \in L$ linearly independent over $\mathbb{R}$ generating $L$ over
$\mathbb{Z}$. -/
theorem exists_int_basis_eq_range_of_discrete {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] :
    let r := Module.finrank ℝ (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin n))))
    r ≤ n ∧ ∃ b : Module.Basis (Fin r) ℤ L,
      LinearIndependent ℝ (fun i : Fin r ↦ (b i : EuclideanSpace ℝ (Fin n))) ∧
      (L : Set (EuclideanSpace ℝ (Fin n))) =
        {x | ∃ u : Fin r → ℤ, x = ∑ i : Fin r, u i • (b i : EuclideanSpace ℝ (Fin n))} := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin n)))
  let L' : Submodule ℤ V := L.comap (V.subtype.restrictScalars ℤ)
  have hL'_disc : DiscreteTopology L' := by
    refine DiscreteTopology.of_continuous_injective
      (f := fun x : L' ↦ (⟨x.1.1, x.2⟩ : L)) ?_ ?_
    · exact Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    · intro x y hxy
      exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : L → EuclideanSpace ℝ (Fin n)) hxy))
  have hL'_span : Submodule.span ℝ (L' : Set V) = ⊤ := by
    have hmap : Submodule.map V.subtype (Submodule.span ℝ (L' : Set V)) = V := by
      rw [Submodule.map_span]
      have himg : V.subtype '' (L' : Set V) = (L : Set (EuclideanSpace ℝ (Fin n))) := by
        ext x
        refine ⟨?_, fun hx ↦ ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩⟩
        rintro ⟨y, hy, rfl⟩
        exact hy
      rw [himg]
    have htop : Submodule.map V.subtype (⊤ : Submodule ℝ V) = V := by
      rw [Submodule.map_top, Submodule.range_subtype]
    exact Submodule.map_injective_of_injective V.injective_subtype (hmap.trans htop.symm)
  have : IsZLattice ℝ L' := ⟨hL'_span⟩
  let e : L' ≃ₗ[ℤ] L :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun x ↦ ⟨⟨x.1, Submodule.subset_span x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let b₀ := Module.Free.chooseBasis ℤ L'
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L') = Module.finrank ℝ V :=
    (Module.finrank_eq_card_basis (b₀.ofZLatticeBasis ℝ L')).symm
  let b' : Module.Basis (Fin (Module.finrank ℝ V)) ℤ L' :=
    b₀.reindex (Fintype.equivFinOfCardEq hcard)
  let b : Module.Basis (Fin (Module.finrank ℝ V)) ℤ L := b'.map e
  refine ⟨by simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le V, b, ?_, ?_⟩
  · have hfn : (fun i : Fin (Module.finrank ℝ V) ↦ (b i : EuclideanSpace ℝ (Fin n))) =
        V.subtype ∘ ⇑(b'.ofZLatticeBasis ℝ L') := by
      ext i; simp [b, e]
    rw [hfn]
    exact (b'.ofZLatticeBasis ℝ L').linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  · ext x; simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ⟨fun i ↦ b.repr ⟨x, hx⟩ i, ?_⟩, ?_⟩
    · have hrepr := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      rw [Submodule.coe_sum] at hrepr
      simpa only [Submodule.coe_smul_of_tower] using hrepr.symm
    · rintro ⟨u, rfl⟩; exact Submodule.sum_mem L fun i _ ↦ Submodule.smul_mem L (u i) (b i).2

/-- Full-rank $\mathbb{Z}$-basis characterization of an $n$-dimensional lattice
$L \subset \mathbb{R}^n$ (Section 2, lines 113–117). -/
theorem exists_int_basis_eq_range {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ b : Module.Basis (Fin n) ℤ L,
      LinearIndependent ℝ (fun i : Fin n ↦ (b i : EuclideanSpace ℝ (Fin n))) ∧
      (L : Set (EuclideanSpace ℝ (Fin n))) =
        {x | ∃ u : Fin n → ℤ, x = ∑ i : Fin n, u i • (b i : EuclideanSpace ℝ (Fin n))} := by
  let b₀ := Module.Free.chooseBasis ℤ L
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = n := by
    have hfr := Module.finrank_eq_card_basis (b₀.ofZLatticeBasis ℝ L)
    rw [finrank_euclideanSpace_fin] at hfr; exact hfr.symm
  let b : Module.Basis (Fin n) ℤ L := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  refine ⟨b, ?_, ?_⟩
  · have hfn : (fun i : Fin n ↦ (b i : EuclideanSpace ℝ (Fin n))) = ⇑(b.ofZLatticeBasis ℝ L) :=
      funext fun i ↦ (b.ofZLatticeBasis_apply ℝ L i).symm
    exact hfn ▸ (b.ofZLatticeBasis ℝ L).linearIndependent
  · ext x; simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ⟨fun i ↦ b.repr ⟨x, hx⟩ i, ?_⟩, ?_⟩
    · have hrepr := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      rw [Submodule.coe_sum] at hrepr
      simpa only [Submodule.coe_smul_of_tower] using hrepr.symm
    · rintro ⟨u, rfl⟩; exact Submodule.sum_mem L fun i _ ↦ Submodule.smul_mem L (u i) (b i).2

/-! ### 2. Successive minima $\lambda_i(L)$ -/

/-- The $0$-indexed Euclidean successive minima $\lambda_i(L)$ ($i \in \mathrm{Fin}\,n$). -/
def successiveMinimum {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (i : Fin n) : ℝ :=
  ZLattice.successiveMin L (ConvexBody.euclideanUnitBall n)
    (i.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)

/-- Unfolding identity for `successiveMinimum`. -/
theorem successiveMinimum_def {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    successiveMinimum L i = ZLattice.successiveMin L (ConvexBody.euclideanUnitBall n)
      (i.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm) := by rfl

/-- The $1$-indexed Euclidean successive minima $\lambda_i(L)$ ($i \in \mathbb{N}$). -/
def successiveMinimumNat {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (i : ℕ) : ℝ :=
  ZLattice.successiveMinNat L (ConvexBody.euclideanUnitBall n) (i - 1)

/-- Unfolding identity for `successiveMinimumNat`. -/
theorem successiveMinimumNat_def {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (i : ℕ) :
    successiveMinimumNat L i =
      ZLattice.successiveMinNat L (ConvexBody.euclideanUnitBall n) (i - 1) := by rfl

/-- Bridge between $1$-indexed `successiveMinimumNat` and $0$-indexed `successiveMinimum`. -/
theorem successiveMinimumNat_eq_successiveMinimum {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    successiveMinimumNat L (i.1 + 1) = successiveMinimum L i := by
  have hi : i.1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm ▸ i.isLt
  rw [successiveMinimumNat_def, Nat.add_sub_cancel, ZLattice.successiveMinNat_of_lt _ _ hi,
    successiveMinimum_def]; rfl

/-- Every successive minimum of a full discrete lattice in $\mathbb{R}^n$ is strictly positive. -/
theorem successiveMinimum_pos {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] [IsZLattice ℝ L] (i : Fin n) : 0 < successiveMinimum L i :=
  ZLattice.successiveMin_pos L (ConvexBody.zero_mem_interior_euclideanUnitBall n) _

/-- Every successive minimum of a lattice in $\mathbb{R}^n$ is nonnegative. -/
theorem successiveMinimum_nonneg {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (i : Fin n) : 0 ≤ successiveMinimum L i :=
  ZLattice.successiveMin_nonneg L (ConvexBody.euclideanUnitBall n) _

/-- The successive minima $\lambda_1(L) \le \dots \le \lambda_n(L)$ are monotone nondecreasing. -/
theorem monotone_successiveMinimum {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] [IsZLattice ℝ L] : Monotone (successiveMinimum L) := fun _ _ hij ↦
  ZLattice.monotone_successiveMin L (ConvexBody.zero_mem_interior_euclideanUnitBall n)
    ((Fin.cast_le_cast _).mpr hij)

/-- Characterization of $\lambda_i(L)$ matching the paper's definition (Section 2, line 119). -/
theorem isLeast_successiveMinimum {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    (i : Fin n) :
    IsLeast {t : ℝ | 0 < t ∧ i.1 + 1 ≤ Module.finrank ℝ
      (Submodule.span ℝ {v : EuclideanSpace ℝ (Fin n) | v ∈ L ∧ ‖v‖ ≤ t})}
      (successiveMinimum L i) := by
  have hleast := ZLattice.successiveMin_isLeast_gauge L
    (ConvexBody.zero_mem_interior_euclideanUnitBall n)
    (i.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)
  have hset (t : ℝ) :
      {v : EuclideanSpace ℝ (Fin n) | v ∈ L ∧
        gauge (ConvexBody.euclideanUnitBall n : Set (EuclideanSpace ℝ (Fin n))) v ≤ t} =
      {v : EuclideanSpace ℝ (Fin n) | v ∈ L ∧ ‖v‖ ≤ t} := by
    ext v; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ConvexBody.gauge_euclideanUnitBall]
  refine ⟨⟨successiveMinimum_pos L i, ?_⟩, fun t ht ↦ ?_⟩
  · have h1 := hleast.1.2; rw [Fin.val_cast, hset, ← successiveMinimum_def] at h1; exact h1
  · rw [successiveMinimum_def]; refine hleast.2 ⟨ht.1.le, ?_⟩; rw [Fin.val_cast, hset]; exact ht.2

/-- Attainment of the first successive minimum $\lambda_1(L)$. -/
theorem exists_norm_eq_successiveMinimum_zero {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ = successiveMinimum L ⟨0, hn⟩ :=
  ZLattice.exists_norm_eq_successiveMin_zero_euclideanUnitBall L hn

/-- Every nonzero vector $\bm{v} \in L$ has Euclidean norm at least $\lambda_1(L)$. -/
theorem successiveMinimum_zero_le_norm {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {v : EuclideanSpace ℝ (Fin n)} (hvL : v ∈ L) (hv0 : v ≠ 0) :
    successiveMinimum L ⟨0, hn⟩ ≤ ‖v‖ :=
  ZLattice.successiveMin_zero_euclideanUnitBall_le_norm L hn hvL hv0

/-- The first successive minimum $\lambda_1(L)$ coincides with `ZLattice.minNorm L`. -/
theorem successiveMinimum_zero_eq_minNorm {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    successiveMinimum L ⟨0, hn⟩ = ZLattice.minNorm L := by
  obtain ⟨v, hvL, hv0, hnorm⟩ := exists_norm_eq_successiveMinimum_zero hn L
  refine le_antisymm ?_ (hnorm ▸ ZLattice.minNorm_le_norm hvL hv0)
  rw [ZLattice.minNorm_def]
  refine le_csInf ⟨‖v‖, v, ⟨hvL, hv0⟩, rfl⟩ ?_
  rintro _ ⟨w, ⟨hwL, hw0⟩, rfl⟩
  exact successiveMinimum_zero_le_norm hn L hwL hw0

/-- Any open ball $\mathcal{B}(\bm{0}, r)$ of radius $0 < r \le \lambda_1(L)$ intersects $L$
strictly at $\{\bm{0}\}$ (Section 3, line 213). -/
theorem inter_ball_eq_singleton_zero_of_le_successiveMinimum_zero {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {r : ℝ} (hr : 0 < r) (hle : r ≤ successiveMinimum L ⟨0, hn⟩) :
    (L : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball 0 r = {0} := by
  ext v; simp only [Set.mem_inter_iff, SetLike.mem_coe, Metric.mem_ball, dist_zero_right,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hvL, hvr⟩ ↦ ?_, fun h ↦ h ▸ ⟨L.zero_mem, by simpa using hr⟩⟩
  by_contra hv0
  exact (hvr.trans_le hle).not_ge (successiveMinimum_zero_le_norm hn L hvL hv0)

/-- Removing an open ball $\mathcal{B}(\bm{0}, r)$ of radius $0 < r \le \lambda_1(L)$ from $L$
removes only the origin: $L \setminus \mathcal{B}(\bm{0}, r) = L \setminus \{\bm{0}\}$. -/
theorem diff_ball_eq_diff_singleton_zero_of_le_successiveMinimum_zero {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {r : ℝ} (hr : 0 < r) (hle : r ≤ successiveMinimum L ⟨0, hn⟩) :
    (L : Set (EuclideanSpace ℝ (Fin n))) \ Metric.ball 0 r =
      (L : Set (EuclideanSpace ℝ (Fin n))) \ {0} := by
  rw [← Set.sdiff_inter_self_eq_sdiff, Set.inter_comm,
    inter_ball_eq_singleton_zero_of_le_successiveMinimum_zero hn L hr hle]

/-! ### 3. Dual lattice $L^*$ and biduality $(L^*)^* = L$ -/

/-- The dual lattice $L^* = \{\bm{u} \in \mathrm{span}_{\mathbb{R}}(L) \mid
\langle \bm{u}, \bm{v} \rangle \in \mathbb{Z}\ \forall \bm{v} \in L\}$ for an arbitrary-rank
lattice $L \subset \mathbb{R}^n$ (Section 2, line 123). -/
def spanDual {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  ZLattice.dual L ⊓ (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin n)))).restrictScalars ℤ

/-- Unfolding identity for `spanDual`. -/
theorem spanDual_def {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    spanDual L =
      ZLattice.dual L ⊓
        (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin n)))).restrictScalars ℤ := by rfl

/-- Membership characterization of the general rank-$r$ dual lattice $L^*$
(Section 2, line 123). -/
theorem mem_spanDual_iff {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ spanDual L ↔
      u ∈ Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin n))) ∧
        ∀ v ∈ L, ∃ m : ℤ, ⟪u, v⟫ = m := by
  rw [spanDual_def, Submodule.mem_inf, ZLattice.mem_dual, Submodule.restrictScalars_mem, and_comm]

/-- For a full-rank lattice $L \subset \mathbb{R}^n$, `spanDual L` coincides with
`ZLattice.dual L`. -/
theorem spanDual_eq_dual {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    spanDual L = ZLattice.dual L := by
  ext u
  rw [mem_spanDual_iff, IsZLattice.span_top (K := ℝ) (L := L), ZLattice.mem_dual]
  simp

/-- Biduality $(L^*)^* = L$ for any discrete lattice $L \subset \mathbb{R}^n$ of arbitrary rank
$r \le n$ (Section 2, line 125). -/
theorem spanDual_spanDual_eq {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] :
    spanDual (spanDual L) = L := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin n)))
  let L' : Submodule ℤ V := L.comap (V.subtype.restrictScalars ℤ)
  have hL'_disc : DiscreteTopology L' := by
    refine DiscreteTopology.of_continuous_injective
      (f := fun x : L' ↦ (⟨x.1.1, x.2⟩ : L)) ?_ ?_
    · exact Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    · intro x y hxy
      exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : L → EuclideanSpace ℝ (Fin n)) hxy))
  have hL'_span : Submodule.span ℝ (L' : Set V) = ⊤ := by
    have hmap : Submodule.map V.subtype (Submodule.span ℝ (L' : Set V)) = V := by
      rw [Submodule.map_span]
      have himg : V.subtype '' (L' : Set V) = (L : Set (EuclideanSpace ℝ (Fin n))) := by
        ext x
        refine ⟨?_, fun hx ↦ ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩⟩
        rintro ⟨y, hy, rfl⟩
        exact hy
      rw [himg]
    have htop : Submodule.map V.subtype (⊤ : Submodule ℝ V) = V := by
      rw [Submodule.map_top, Submodule.range_subtype]
    exact Submodule.map_injective_of_injective V.injective_subtype (hmap.trans htop.symm)
  have : IsZLattice ℝ L' := ⟨hL'_span⟩
  have hmem_dual (u : EuclideanSpace ℝ (Fin n)) :
      u ∈ spanDual L ↔ ∃ hu : u ∈ V, (⟨u, hu⟩ : V) ∈ ZLattice.dual L' := by
    rw [mem_spanDual_iff]
    refine ⟨fun ⟨huV, hint⟩ ↦ ⟨huV, ZLattice.mem_dual.mpr fun v hv ↦ hint v.1 hv⟩, ?_⟩
    rintro ⟨huV, hdu⟩
    refine ⟨huV, fun v hv ↦ ?_⟩
    exact ZLattice.mem_dual.mp hdu ⟨v, Submodule.subset_span hv⟩ hv
  have hspan_dual : Submodule.span ℝ (spanDual L : Set (EuclideanSpace ℝ (Fin n))) = V := by
    have himg : V.subtype '' (ZLattice.dual L' : Set V) =
        (spanDual L : Set (EuclideanSpace ℝ (Fin n))) := by
      ext u
      rw [SetLike.mem_coe, hmem_dual]
      refine ⟨?_, fun ⟨huV, hdu⟩ ↦ ⟨⟨u, huV⟩, hdu, rfl⟩⟩
      rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    rw [← himg, ← Submodule.map_span, IsZLattice.span_top (K := ℝ) (L := ZLattice.dual L'),
      Submodule.map_top, Submodule.range_subtype]
  ext x
  rw [mem_spanDual_iff, hspan_dual]
  refine ⟨fun ⟨hxV, hint⟩ ↦ ?_, fun hxL ↦ ⟨Submodule.subset_span hxL, fun w hw ↦ ?_⟩⟩
  · have hx_bidual : (⟨x, hxV⟩ : V) ∈ ZLattice.dual (ZLattice.dual L') := by
      rw [ZLattice.mem_dual]
      intro w hw
      exact hint w.1 ((hmem_dual w.1).mpr ⟨w.2, hw⟩)
    rw [ZLattice.dual_dual L'] at hx_bidual
    exact hx_bidual
  · obtain ⟨m, hm⟩ := ((mem_spanDual_iff L w).mp hw).2 x hxL
    exact ⟨m, by rw [real_inner_comm, hm]⟩

/-- Characterization of the dual lattice $L^*$ matching Section 2, line 123. -/
theorem mem_dual_iff_mem_span_and_inner_int {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ ZLattice.dual L ↔
      u ∈ Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin n))) ∧
        ∀ v ∈ L, ∃ m : ℤ, ⟪u, v⟫ = m := by
  rw [IsZLattice.span_top (K := ℝ) (L := L), ZLattice.mem_dual]; simp

/-- Biduality $(L^*)^* = L$ for a full discrete lattice in $\mathbb{R}^n$ (Section 2, line 125). -/
theorem dual_dual_eq {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.dual (ZLattice.dual L) = L :=
  ZLattice.dual_dual L

/-! ### 4. Distance to a lattice $\mathrm{dist}(\bm{x}, L)$ -/

/-- The Euclidean distance $\mathrm{dist}(\bm{x}, L)$ from $\bm{x} \in \mathbb{R}^n$ to $L$. -/
def latticeDist {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin n)))

/-- Unfolding identity for `latticeDist`. -/
theorem latticeDist_def {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    latticeDist L x = Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin n))) := by rfl

/-- Every $\bm{x} \in \mathbb{R}^n$ has a closest lattice point $\bm{v} \in L$ attaining
$\|\bm{x} - \bm{v}\| = \mathrm{dist}(\bm{x}, L)$ (Section 2, line 127). -/
theorem exists_mem_norm_sub_eq_latticeDist {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    (x : EuclideanSpace ℝ (Fin n)) : ∃ v ∈ L, ‖x - v‖ = latticeDist L x := by
  obtain ⟨v, hvL, hdist⟩ := L.toAddSubgroup.isClosed_of_discreteTopology.exists_infDist_eq_dist
    ⟨0, L.zero_mem⟩ (x := x)
  exact ⟨v, hvL, by rw [← dist_eq_norm, ← hdist, latticeDist_def]; rfl⟩

/-- For every $\bm{v} \in L$, $\mathrm{dist}(\bm{x}, L) \le \|\bm{x} - \bm{v}\|$. -/
theorem latticeDist_le_norm_sub {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    {x v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ L) : latticeDist L x ≤ ‖x - v‖ := by
  rw [latticeDist_def, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hv

/-- For every $\bm{v} \in L$, $\mathrm{dist}(\bm{x}, L) \le \|\bm{v} + \bm{x}\|$. -/
theorem latticeDist_le_norm_add {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    {x v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ L) : latticeDist L x ≤ ‖v + x‖ := by
  have h := latticeDist_le_norm_sub L (x := x) (L.neg_mem hv)
  rwa [sub_neg_eq_add, add_comm] at h

/-- $\mathrm{dist}(\bm{x}, L) = \min_{\bm{v} \in L} \|\bm{x} - \bm{v}\|$ as an attained minimum. -/
theorem isLeast_norm_sub_latticeDist {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    (x : EuclideanSpace ℝ (Fin n)) :
    IsLeast ((fun v : EuclideanSpace ℝ (Fin n) ↦ ‖x - v‖) ''
      (L : Set (EuclideanSpace ℝ (Fin n)))) (latticeDist L x) :=
  ⟨exists_mem_norm_sub_eq_latticeDist L x,
    by rintro _ ⟨v, hvL, rfl⟩; exact latticeDist_le_norm_sub L hvL⟩

/-- Distance to a lattice is always nonnegative. -/
theorem latticeDist_nonneg {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ latticeDist L x := Metric.infDist_nonneg

/-- The distance from the origin to a lattice is $0$. -/
@[simp] theorem latticeDist_zero {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    latticeDist L 0 = 0 := Metric.infDist_zero_of_mem L.zero_mem

/-! ### 5. Gaussian functions, discrete Gaussian sums, and Fourier transform -/

/-- The Gaussian function $\rho_s(\bm{x}) = e^{-\pi \|\bm{x}\|^2 / s^2}$ on $\mathbb{R}^n$. -/
def gaussianVec {n : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-Real.pi * ‖x‖ ^ 2 / s ^ 2)

/-- Unfolding identity for `gaussianVec`. -/
theorem gaussianVec_def {n : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianVec s x = Real.exp (-Real.pi * ‖x‖ ^ 2 / s ^ 2) := by rfl

/-- $\rho_s(\bm{x}) > 0$ for all $s \in \mathbb{R}$ and $\bm{x} \in \mathbb{R}^n$. -/
theorem gaussianVec_pos {n : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 < gaussianVec s x := Real.exp_pos _

/-- $\rho_s(\bm{x}) \ge 0$ for all $s \in \mathbb{R}$ and $\bm{x} \in \mathbb{R}^n$. -/
theorem gaussianVec_nonneg {n : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ gaussianVec s x := (gaussianVec_pos s x).le

/-- $\rho_s(\bm{0}) = 1$. -/
@[simp] theorem gaussianVec_zero {n : ℕ} (s : ℝ) :
    gaussianVec s (0 : EuclideanSpace ℝ (Fin n)) = 1 := by simp [gaussianVec]

/-- $\rho_s(-\bm{x}) = \rho_s(\bm{x})$. -/
@[simp] theorem gaussianVec_neg {n : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianVec s (-x) = gaussianVec s x := by simp [gaussianVec]

/-- $\rho_s(\bm{x}) \le 1$ for all $s \in \mathbb{R}$ and $\bm{x} \in \mathbb{R}^n$. -/
theorem gaussianVec_le_one {n : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianVec s x ≤ 1 := by
  rw [gaussianVec_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, sq_nonneg ‖x‖]) (sq_nonneg s)

/-- The radial scalar Gaussian function $\rho_s(r) = e^{-\pi r^2 / s^2}$. -/
def gaussianScalar (s r : ℝ) : ℝ := Real.exp (-Real.pi * r ^ 2 / s ^ 2)

/-- Unfolding identity for `gaussianScalar`. -/
theorem gaussianScalar_def (s r : ℝ) :
    gaussianScalar s r = Real.exp (-Real.pi * r ^ 2 / s ^ 2) := by rfl

/-- $\rho_s(r) > 0$ for all $s, r \in \mathbb{R}$. -/
theorem gaussianScalar_pos (s r : ℝ) : 0 < gaussianScalar s r := Real.exp_pos _

/-- $\rho_s(r) \ge 0$ for all $s, r \in \mathbb{R}$. -/
theorem gaussianScalar_nonneg (s r : ℝ) : 0 ≤ gaussianScalar s r := (gaussianScalar_pos s r).le

/-- $\rho_s(0) = 1$. -/
@[simp] theorem gaussianScalar_zero (s : ℝ) : gaussianScalar s 0 = 1 := by simp [gaussianScalar]

/-- $\rho_s(-r) = \rho_s(r)$. -/
@[simp] theorem gaussianScalar_neg (s r : ℝ) : gaussianScalar s (-r) = gaussianScalar s r := by
  simp [gaussianScalar]

/-- $\rho_s(\bm{x}) = \rho_s(\|\bm{x}\|)$. -/
theorem gaussianVec_eq_gaussianScalar_norm {n : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianVec s x = gaussianScalar s ‖x‖ := by rfl

/-- Discrete Gaussian sum $\rho_s(S) = \sum_{\bm{v} \in S} \rho_s(\bm{v})$ (Section 2, line 137). -/
def gaussianSetSum {n : ℕ} (s : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∑' v : S, gaussianVec s (v : EuclideanSpace ℝ (Fin n))

/-- Unfolding identity for `gaussianSetSum`. -/
theorem gaussianSetSum_def {n : ℕ} (s : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    gaussianSetSum s S = ∑' v : S, gaussianVec s (v : EuclideanSpace ℝ (Fin n)) := by rfl

/-- $\rho_s(S) \ge 0$ for every set $S \subseteq \mathbb{R}^n$. -/
theorem gaussianSetSum_nonneg {n : ℕ} (s : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ gaussianSetSum s S :=
  tsum_nonneg fun v ↦ gaussianVec_nonneg s (v : EuclideanSpace ℝ (Fin n))

/-- The lattice coset $L + \bm{t} = \{\bm{v} + \bm{t} \mid \bm{v} \in L\}$. -/
def latticeCoset {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (t : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  (· + t) '' (L : Set (EuclideanSpace ℝ (Fin n)))

/-- Unfolding identity for `latticeCoset`. -/
theorem latticeCoset_def {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (t : EuclideanSpace ℝ (Fin n)) :
    latticeCoset L t = (· + t) '' (L : Set (EuclideanSpace ℝ (Fin n))) := by rfl

/-- Membership in $L + \bm{t}$. -/
theorem mem_latticeCoset_iff {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (t u : EuclideanSpace ℝ (Fin n)) :
    u ∈ latticeCoset L t ↔ ∃ v ∈ L, v + t = u := Iff.rfl

/-- At $\bm{t} = \bm{0}$, the lattice coset $L + \bm{0}$ is $L$. -/
@[simp] theorem latticeCoset_zero {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    latticeCoset L 0 = (L : Set (EuclideanSpace ℝ (Fin n))) := by simp [latticeCoset]

/-- Translating a coset $L + \bm{t}$ by a lattice vector $\bm{v} \in L$ leaves it invariant. -/
theorem latticeCoset_add_mem {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (t : EuclideanSpace ℝ (Fin n)) {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ L) :
    latticeCoset L (t + v) = latticeCoset L t := by
  ext u; simp only [mem_latticeCoset_iff]
  refine ⟨fun ⟨w, hw, hwu⟩ ↦ ⟨w + v, L.add_mem hw hv, by rw [← hwu]; abel⟩,
    fun ⟨w, hw, hwu⟩ ↦ ⟨w - v, L.sub_mem hw hv, by rw [← hwu]; abel⟩⟩

/-- For any discrete lattice $L \subset \mathbb{R}^n$, $s > 0$, and $\bm{t} \in \mathbb{R}^n$,
the shifted Gaussian family $\bm{v} \mapsto \rho_s(\bm{v} + \bm{t})$ is summable over $L$. -/
theorem summable_gaussianVec_add {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    [DiscreteTopology L] {s : ℝ} (hs : 0 < s) (t : EuclideanSpace ℝ (Fin n)) :
    Summable (fun v : L ↦ gaussianVec s ((v : EuclideanSpace ℝ (Fin n)) + t)) := by
  have hc : 0 < Real.pi / s ^ 2 := by positivity
  refine (ZLattice.summable_exp_neg_mul_norm_add_sq L hc t).congr fun v ↦ ?_
  rw [gaussianVec_def, add_comm t (v : EuclideanSpace ℝ (Fin n))]; congr 1; ring

/-- Rewriting $\rho_s(L + \bm{t})$ as an indexed sum over $\bm{v} \in L$. -/
theorem gaussianSetSum_latticeCoset_eq_tsum {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (s : ℝ) (t : EuclideanSpace ℝ (Fin n)) :
    gaussianSetSum s (latticeCoset L t) =
      ∑' v : L, gaussianVec s ((v : EuclideanSpace ℝ (Fin n)) + t) := by
  rw [gaussianSetSum_def, latticeCoset_def]
  exact ((Equiv.Set.image (· + t) (L : Set (EuclideanSpace ℝ (Fin n)))
    (add_left_injective t)).tsum_eq
      (fun u : (· + t) '' (L : Set (EuclideanSpace ℝ (Fin n))) ↦
        gaussianVec s (u : EuclideanSpace ℝ (Fin n)))).symm

/-- Rewriting $\rho_s(L)$ as an indexed sum over $\bm{v} \in L$. -/
theorem gaussianSetSum_lattice_eq_tsum {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (s : ℝ) :
    gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) =
      ∑' v : L, gaussianVec s (v : EuclideanSpace ℝ (Fin n)) := by rfl

/-- For any discrete lattice $L \subset \mathbb{R}^n$ and $s > 0$, $\rho_s(L) \ge 1$. -/
theorem one_le_gaussianSetSum_lattice {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] {s : ℝ} (hs : 0 < s) :
    1 ≤ gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) := by
  have hsum : Summable (fun v : L ↦ gaussianVec s (v : EuclideanSpace ℝ (Fin n))) := by
    simpa using summable_gaussianVec_add L hs 0
  rw [gaussianSetSum_lattice_eq_tsum]
  calc (1 : ℝ) = gaussianVec s ((0 : L) : EuclideanSpace ℝ (Fin n)) := by simp
    _ ≤ ∑' v : L, gaussianVec s (v : EuclideanSpace ℝ (Fin n)) :=
      hsum.le_tsum (0 : L) fun v _ ↦ gaussianVec_nonneg s (v : EuclideanSpace ℝ (Fin n))

/-- For any discrete lattice $L \subset \mathbb{R}^n$ and $s > 0$, $\rho_s(L) > 0$. -/
theorem gaussianSetSum_lattice_pos {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] {s : ℝ} (hs : 0 < s) :
    0 < gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) :=
  lt_of_lt_of_le zero_lt_one (one_le_gaussianSetSum_lattice L hs)

/-- For any full discrete lattice $L \subset \mathbb{R}^n$ in dimension $n > 0$ and $s > 0$,
$\rho_s(L) > 1$ (Section 3, line 226). -/
theorem one_lt_gaussianSetSum_lattice {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s : ℝ} (hs : 0 < s) :
    1 < gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  obtain ⟨v, hvL, hv0, -⟩ := exists_norm_eq_successiveMinimum_zero hn L
  have hsum : Summable (fun w : L ↦ gaussianVec s (w : EuclideanSpace ℝ (Fin n))) := by
    simpa using summable_gaussianVec_add L hs 0
  let vL : L := ⟨v, hvL⟩
  have hvL0 : (0 : L) ≠ vL := fun h ↦ hv0 (congrArg Subtype.val h).symm
  have hle := hsum.sum_le_tsum ({(0 : L), vL} : Finset L)
    (fun w _ ↦ gaussianVec_nonneg s (w : EuclideanSpace ℝ (Fin n)))
  rw [Finset.sum_pair hvL0, Submodule.coe_zero, gaussianVec_zero] at hle
  have hpos : 0 < gaussianVec s (vL : EuclideanSpace ℝ (Fin n)) := gaussianVec_pos s v
  rw [gaussianSetSum_lattice_eq_tsum]; linarith

/-- The Fourier transform of $\rho_s(\bm{x}) = e^{-\pi \|\bm{x}\|^2 / s^2}$ on $\mathbb{R}^n$
(Section 2, line 136): $\hat{\rho}_s(\bm{y}) = s^n \rho_{1/s}(\bm{y})$. -/
theorem fourier_gaussianVec {n : ℕ} {s : ℝ} (hs : 0 < s) (y : EuclideanSpace ℝ (Fin n)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦ (gaussianVec s x : ℂ)) y =
      ((s ^ n * gaussianVec (1 / s) y : ℝ) : ℂ) := by
  set b : ℂ := ((Real.pi / s ^ 2 : ℝ) : ℂ)
  have hb : 0 < b.re := by simp only [b, ofReal_re]; positivity
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ (gaussianVec s x : ℂ)) =
      fun x : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (-b * (‖x‖ : ℂ) ^ 2) := by
    ext x; rw [gaussianVec_def, Complex.ofReal_exp]; congr 1; simp only [b]; push_cast; ring
  rw [hfun, fourier_gaussian_innerProductSpace hb y, finrank_euclideanSpace_fin]
  have hs0 : s ≠ 0 := hs.ne'
  have hpi0 : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hdiv : (Real.pi : ℂ) / b = ((s ^ 2 : ℝ) : ℂ) := by
    simp only [b]; norm_cast; field_simp [hpi0, hs0]
  have hpow : ((s ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2) = ((s ^ n : ℝ) : ℂ) := by
    have h1 : ((s ^ 2 : ℝ) : ℂ) ^ ((n : ℂ) / 2) = (((s ^ 2) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
      rw [show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (sq_nonneg s)]
    rw [h1]; congr 1
    have h2 : ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) := by push_cast; ring
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le, h2, Real.rpow_natCast]
  have hexp : Complex.exp (-Real.pi ^ 2 * (‖y‖ : ℂ) ^ 2 / b) =
      (gaussianVec (1 / s) y : ℂ) := by
    rw [gaussianVec_def, Complex.ofReal_exp]; congr 1; simp only [b]
    have hreal : -Real.pi ^ 2 * ‖y‖ ^ 2 / (Real.pi / s ^ 2) =
        -Real.pi * ‖y‖ ^ 2 / (1 / s) ^ 2 := by field_simp [hpi0, hs0]
    exact_mod_cast hreal
  rw [hdiv, hpow, hexp, Complex.ofReal_mul]

/-! ### 6. Lemma 1: Poisson summation formula for $\rho_s$ -/

/-- **Lemma 1, Part 2 (Complex form, `\label{poisson_summation_formula}`)**:
$\rho_s(L + \bm{t}) = \frac{s^n}{\det(L)} \sum_{\bm{w} \in L^*}
  e^{2\pi i \langle \bm{t}, \bm{w} \rangle} \rho_{1/s}(\bm{w})$. -/
theorem poisson_summation_coset_complex {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s : ℝ} (hs : 0 < s) (t : EuclideanSpace ℝ (Fin n)) :
    (gaussianSetSum s (latticeCoset L t) : ℂ) =
      (s : ℂ) ^ n / (ZLattice.covolume L : ℂ) *
        ∑' w : ZLattice.dual L,
          Complex.exp (2 * Real.pi * Complex.I * (⟪t, (w : EuclideanSpace ℝ (Fin n))⟫ : ℂ)) *
            (gaussianVec (1 / s) (w : EuclideanSpace ℝ (Fin n)) : ℂ) := by
  set b : ℂ := ((Real.pi / s ^ 2 : ℝ) : ℂ)
  have hb : 0 < b.re := by simp only [b, ofReal_re]; positivity
  let f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := SchwartzMap.gaussian hb
  have hf_val (x : EuclideanSpace ℝ (Fin n)) : f x = (gaussianVec s x : ℂ) := by
    rw [show f x = Complex.exp (-b * (‖x‖ : ℂ) ^ 2) from SchwartzMap.gaussian_apply hb x,
      gaussianVec_def, Complex.ofReal_exp]; congr 1; simp only [b]; push_cast; ring
  have hf_coe : (f : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun x : EuclideanSpace ℝ (Fin n) ↦ (gaussianVec s x : ℂ) := funext hf_val
  have hps := SchwartzMap.tsum_eq_tsum_dual_fourier f L t
  have hlhs : (gaussianSetSum s (latticeCoset L t) : ℂ) = ∑' ℓ : L, f (t + ℓ) := by
    rw [gaussianSetSum_latticeCoset_eq_tsum, Complex.ofReal_tsum]
    exact tsum_congr fun ℓ ↦ by rw [hf_val, add_comm]
  rw [hlhs, hps]
  have hrhs : (∑' w : ZLattice.dual L,
      𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) w *
        Complex.exp (2 * Real.pi * Complex.I * (⟪t, (w : EuclideanSpace ℝ (Fin n))⟫ : ℂ))) =
      (s : ℂ) ^ n * ∑' w : ZLattice.dual L,
        Complex.exp (2 * Real.pi * Complex.I * (⟪t, (w : EuclideanSpace ℝ (Fin n))⟫ : ℂ)) *
          (gaussianVec (1 / s) (w : EuclideanSpace ℝ (Fin n)) : ℂ) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun w ↦ ?_
    rw [hf_coe, fourier_gaussianVec hs]; push_cast; ring
  rw [hrhs]; ring

/-- **Lemma 1, Part 2 (Real cosine form, `\label{poisson_summation_formula}`)**:
$\rho_s(L + \bm{t}) = \frac{s^n}{\det(L)} \sum_{\bm{w} \in L^*}
  \cos(2\pi \langle \bm{t}, \bm{w} \rangle) \rho_{1/s}(\bm{w})$. -/
theorem poisson_summation_coset_real {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s : ℝ} (hs : 0 < s) (t : EuclideanSpace ℝ (Fin n)) :
    gaussianSetSum s (latticeCoset L t) =
      s ^ n / ZLattice.covolume L *
        ∑' w : ZLattice.dual L,
          Real.cos (2 * Real.pi * ⟪t, (w : EuclideanSpace ℝ (Fin n))⟫) *
            gaussianVec (1 / s) (w : EuclideanSpace ℝ (Fin n)) := by
  have hcomplex := congrArg Complex.re (poisson_summation_coset_complex L hs t)
  rw [Complex.ofReal_re] at hcomplex
  have hsum_real : Summable (fun w : ZLattice.dual L ↦
      gaussianVec (1 / s) (w : EuclideanSpace ℝ (Fin n))) := by
    simpa using summable_gaussianVec_add (ZLattice.dual L) (one_div_pos.mpr hs) 0
  have hsum_c : Summable (fun w : ZLattice.dual L ↦
      Complex.exp (2 * Real.pi * Complex.I * (⟪t, (w : EuclideanSpace ℝ (Fin n))⟫ : ℂ)) *
        (gaussianVec (1 / s) (w : EuclideanSpace ℝ (Fin n)) : ℂ)) := by
    refine Summable.of_norm (hsum_real.congr fun w ↦ ?_)
    have hphase : ‖Complex.exp
        (2 * Real.pi * Complex.I * (⟪t, (w : EuclideanSpace ℝ (Fin n))⟫ : ℂ))‖ = 1 := by
      have hexp : 2 * (Real.pi : ℂ) * Complex.I * (⟪t, (w : EuclideanSpace ℝ (Fin n))⟫ : ℂ) =
          ((2 * Real.pi * ⟪t, (w : EuclideanSpace ℝ (Fin n))⟫ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hphase, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (gaussianVec_nonneg _ _)]
  have hcoeff : ((s : ℂ) ^ n / (ZLattice.covolume L : ℂ)) =
      ((s ^ n / ZLattice.covolume L : ℝ) : ℂ) := by push_cast; rfl
  rw [hcoeff, Complex.re_ofReal_mul, Complex.re_tsum hsum_c] at hcomplex
  rw [hcomplex]; congr 1; refine tsum_congr fun w ↦ ?_
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (⟪t, (w : EuclideanSpace ℝ (Fin n))⟫ : ℂ) =
      ((2 * Real.pi * ⟪t, (w : EuclideanSpace ℝ (Fin n))⟫ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_comm]

/-- **Lemma 1, Part 1 (`\label{poisson_summation_formula}`)**:
$\rho_s(L) = \frac{s^n}{\det(L)} \rho_{1/s}(L^*)$. -/
theorem poisson_summation_lattice {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s : ℝ} (hs : 0 < s) :
    gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) =
      s ^ n / ZLattice.covolume L *
        gaussianSetSum (1 / s) (ZLattice.dual L : Set (EuclideanSpace ℝ (Fin n))) := by
  have h0 := poisson_summation_coset_real L hs 0
  rw [latticeCoset_zero] at h0
  rw [h0, gaussianSetSum_lattice_eq_tsum]; congr 1; refine tsum_congr fun w ↦ ?_
  rw [inner_zero_left, mul_zero, Real.cos_zero, one_mul]

/-- Coset upper bound from Lemma 1 (used in Lemma 2 line 165 and Lemma 3 line 215):
$\rho_s(L + \bm{t}) \le \rho_s(L)$. -/
theorem gaussianSetSum_latticeCoset_le {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s : ℝ} (hs : 0 < s) (t : EuclideanSpace ℝ (Fin n)) :
    gaussianSetSum s (latticeCoset L t) ≤
      gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [poisson_summation_coset_real L hs t, poisson_summation_lattice L hs,
    gaussianSetSum_lattice_eq_tsum]
  have hcov : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum_r : Summable (fun w : ZLattice.dual L ↦
      gaussianVec (1 / s) (w : EuclideanSpace ℝ (Fin n))) := by
    simpa using summable_gaussianVec_add (ZLattice.dual L) (one_div_pos.mpr hs) 0
  have hsum_l : Summable (fun w : ZLattice.dual L ↦
      Real.cos (2 * Real.pi * ⟪t, (w : EuclideanSpace ℝ (Fin n))⟫) *
        gaussianVec (1 / s) (w : EuclideanSpace ℝ (Fin n))) := by
    refine Summable.of_norm_bounded hsum_r fun w ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (gaussianVec_nonneg _ _)]
    exact mul_le_of_le_one_left (gaussianVec_nonneg _ _) (Real.abs_cos_le_one _)
  exact hsum_l.tsum_le_tsum
    (fun w ↦ mul_le_of_le_one_left (gaussianVec_nonneg _ _) (Real.cos_le_one _)) hsum_r

/-- Pointwise dual-Gaussian monotonicity: for $s > 0$ and $c \ge 1$,
$\rho_{1/(sc)}(\bm{w}) \le \rho_{1/s}(\bm{w})$. -/
theorem gaussianVec_inv_mul_le {n : ℕ} {s c : ℝ} (hs : 0 < s) (hc : 1 ≤ c)
    (w : EuclideanSpace ℝ (Fin n)) :
    gaussianVec (1 / (s * c)) w ≤ gaussianVec (1 / s) w := by
  rw [gaussianVec_def, gaussianVec_def, Real.exp_le_exp]
  have hsq : s ^ 2 ≤ (s * c) ^ 2 := pow_le_pow_left₀ hs.le (le_mul_of_one_le_right hs.le hc) 2
  rw [one_div, inv_pow, div_inv_eq_mul, one_div, inv_pow, div_inv_eq_mul]
  have hnonneg : 0 ≤ Real.pi * ‖w‖ ^ 2 := by positivity
  nlinarith

/-- Scaled coset Gaussian bound from Lemma 1 (used in Lemma 2, line 165):
$\rho_{sc}(L + \bm{t}) \le c^n \rho_s(L)$. -/
theorem gaussianSetSum_latticeCoset_mul_le {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s c : ℝ} (hs : 0 < s) (hc : 1 ≤ c) (t : EuclideanSpace ℝ (Fin n)) :
    gaussianSetSum (s * c) (latticeCoset L t) ≤
      c ^ n * gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) := by
  have hsc : 0 < s * c := mul_pos hs (zero_lt_one.trans_le hc)
  have hcov : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  have hsum1 : Summable (fun w : ZLattice.dual L ↦
      gaussianVec (1 / (s * c)) (w : EuclideanSpace ℝ (Fin n))) := by
    simpa using summable_gaussianVec_add (ZLattice.dual L) (one_div_pos.mpr hsc) 0
  have hsum2 : Summable (fun w : ZLattice.dual L ↦
      gaussianVec (1 / s) (w : EuclideanSpace ℝ (Fin n))) := by
    simpa using summable_gaussianVec_add (ZLattice.dual L) (one_div_pos.mpr hs) 0
  calc gaussianSetSum (s * c) (latticeCoset L t)
      ≤ gaussianSetSum (s * c) (L : Set (EuclideanSpace ℝ (Fin n))) :=
        gaussianSetSum_latticeCoset_le L hsc t
    _ = (s * c) ^ n / ZLattice.covolume L *
          ∑' w : ZLattice.dual L, gaussianVec (1 / (s * c)) (w : EuclideanSpace ℝ (Fin n)) := by
        rw [poisson_summation_lattice L hsc, gaussianSetSum_lattice_eq_tsum]
    _ ≤ (s * c) ^ n / ZLattice.covolume L *
          ∑' w : ZLattice.dual L, gaussianVec (1 / s) (w : EuclideanSpace ℝ (Fin n)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hsum1.tsum_le_tsum (fun w ↦ gaussianVec_inv_mul_le hs hc _) hsum2
    _ = c ^ n * (s ^ n / ZLattice.covolume L *
          gaussianSetSum (1 / s) (ZLattice.dual L : Set (EuclideanSpace ℝ (Fin n)))) := by
        rw [gaussianSetSum_lattice_eq_tsum, mul_pow]; ring
    _ = c ^ n * gaussianSetSum s (L : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [← poisson_summation_lattice L hs]

end Papers.arxiv_2605_10461
