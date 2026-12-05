module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aled Williams, "Mixed Minkowski-Covering
   Inequalities for Convex Bodies and Lattices", arXiv:2606.06291,
   https://arxiv.org/abs/2606.06291. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Preliminaries on Covering Density, Successive Minima, and Lattice Projections

Foundational geometry-of-numbers inequalities and subspace section/projection constructions for
`arXiv:2606.06291` ("Mixed Minkowski-Covering Inequalities for Convex Bodies and Lattices" by
Aled Williams, Section 1 and Section 3):

- **Covering-density lower bound (`covolume_le_coveringRadius_pow_mul_volumeReal`)**: for an
  origin-symmetric convex body `K` with nonempty interior and a full-rank discrete lattice `L` in
  an `n`-dimensional real inner product space `E`,
  $$\det(L) \le \mu(K, L)^n \mathrm{vol}_n(K).$$
- **Minkowski's second theorem lower bound (`prod_successiveMin_ge_minkowski_lower`)**:
  $$\prod_{i=0}^{n-1} \lambda_i(K, L) \ge \frac{2^n}{n!} \frac{\det(L)}{\mathrm{vol}_n(K)}.$$
- **Subspace section and orthogonal projection (`sectionLattice`, `projectedLattice`,
  `sectionBody`, `projectedBody`)**: for a subspace `V ≤ E` spanned by `r` linearly independent
  lattice vectors, `Γ = L ∩ V` and `L_V = π_{Vᗮ}(L)` are discrete full-rank lattices in `V` and
  `Vᗮ` satisfying the determinant factorization $\det(L) = \det(\Gamma)\det(L_V)$ and the
  restricted successive-minima bound $\lambda_i(K \cap V, \Gamma) \le \lambda_i(K, L)$.

## Main declarations

- `Papers.«arxiv-2606.06291».covolume_le_coveringRadius_pow_mul_volumeReal`
- `Papers.«arxiv-2606.06291».prod_successiveMin_ge_minkowski_lower`
- `Papers.«arxiv-2606.06291».sectionLattice`, `Papers.«arxiv-2606.06291».projectedLattice`
- `Papers.«arxiv-2606.06291».sectionBody`, `Papers.«arxiv-2606.06291».projectedBody`
- `Papers.«arxiv-2606.06291».covolume_eq_covolume_sectionLattice_mul_covolume_projectedLattice`
- `Papers.«arxiv-2606.06291».successiveMin_sectionBody_le`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.06291`):
- Equation `\eqref{cover_density_lower}`: `covolume_le_coveringRadius_pow_mul_volumeReal`.
- Equation `\eqref{minkowski_lower}`: `prod_successiveMin_ge_minkowski_lower`.
- Equation `\eqref{successive_minima_restrictive_ordering}`: `successiveMin_sectionBody_le`.
- Equation `\eqref{eq:det-factorisation}`:
  `covolume_eq_covolume_sectionLattice_mul_covolume_projectedLattice`.
-/

public section

open Filter MeasureTheory Module Set Submodule
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2606_06291

section BasicBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Any origin-symmetric convex body with nonempty interior contains `0` in its interior. -/
lemma zero_mem_interior_of_symm {K : ConvexBody E} (hsymm : ∀ x ∈ K, -x ∈ K)
    (hint : (interior (K : Set E)).Nonempty) : (0 : E) ∈ interior (K : Set E) := by
  obtain ⟨y, hy⟩ := hint
  have hneg_y : -y ∈ interior (K : Set E) := by
    refine mem_interior.2 ⟨Neg.neg ⁻¹' interior (K : Set E), fun z hz ↦ ?_,
      isOpen_interior.preimage continuous_neg, by simpa using hy⟩
    exact neg_neg z ▸ hsymm (-z) (interior_subset hz)
  have hcomb := K.convex.interior hy hneg_y (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hzero : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (-y) = 0 := by module
  rwa [hzero] at hcomb

/-- Any origin-symmetric convex body with nonempty interior has strictly positive real volume. -/
lemma volumeReal_pos_of_symm [MeasurableSpace E] [BorelSpace E] {K : ConvexBody E}
    (hsymm : ∀ x ∈ K, -x ∈ K) (hint : (interior (K : Set E)).Nonempty) :
    0 < volume.real (K : Set E) := by
  have h0 := zero_mem_interior_of_symm hsymm hint
  have hpos : 0 < volume (K : Set E) :=
    (isOpen_interior.measure_pos volume ⟨0, h0⟩).trans_le (measure_mono interior_subset)
  exact ENNReal.toReal_pos hpos.ne' K.isCompact.measure_lt_top.ne

/-- **Covering-density lower bound** (`\eqref{cover_density_lower}`): for an origin-symmetric
convex body `K` with nonempty interior and a full-rank discrete lattice `L` in `E`,
$$\det(L) \le \mu(K, L)^n \mathrm{vol}_n(K).$$ -/
theorem covolume_le_coveringRadius_pow_mul_volumeReal [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {K : ConvexBody E}
    (hsymm : ∀ x ∈ K, -x ∈ K) (hint : (interior (K : Set E)).Nonempty) :
    ZLattice.covolume L volume ≤
      ZLattice.coveringRadius L K ^ Module.finrank ℝ E * volume.real (K : Set E) := by
  have h0K := zero_mem_interior_of_symm hsymm hint
  set μ := ZLattice.coveringRadius L K
  have hμ_nn : 0 ≤ μ := ZLattice.coveringRadius_nonneg L K
  let b := (Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  let F := ZSpan.fundamentalDomain b
  have hFD : IsAddFundamentalDomain L F volume :=
    ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L) volume
  have hF_meas : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet b
  have hF_lt_top : volume F ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  have hK_meas : MeasurableSet (μ • (K : Set E)) :=
    (K.isCompact.smul μ).isClosed.measurableSet
  have hK_lt_top : volume (μ • (K : Set E)) ≠ ⊤ := (K.isCompact.smul μ).measure_lt_top.ne
  have hcov : F ⊆ ⋃ y : L, F ∩ ((y : E) +ᵥ (μ • (K : Set E))) := by
    intro x hxF
    obtain ⟨y, hyL, hxy⟩ := ZLattice.exists_mem_sub_mem_coveringRadius_smul L h0K x
    refine mem_iUnion.2 ⟨⟨y, hyL⟩, hxF, mem_vadd_set.2 ⟨x - y, hxy, ?_⟩⟩
    simp only [vadd_eq_add]; abel
  have hterm (y : L) :
      volume (F ∩ ((y : E) +ᵥ (μ • (K : Set E)))) =
        volume (((-y : L) +ᵥ F) ∩ (μ • (K : Set E))) := by
    have hpre : (-(y : E)) +ᵥ (F ∩ ((y : E) +ᵥ (μ • (K : Set E)))) =
        ((-y : L) +ᵥ F) ∩ (μ • (K : Set E)) := by
      ext z
      simp only [mem_vadd_set, mem_inter_iff, vadd_eq_add]
      constructor
      · rintro ⟨w, ⟨hwF, u, huK, hw_eq⟩, rfl⟩
        exact ⟨⟨w, hwF, rfl⟩, by convert huK using 1; rw [← hw_eq]; abel⟩
      · rintro ⟨⟨w, hwF, hw_eq⟩, hzK⟩
        subst hw_eq
        refine ⟨w, ⟨hwF, -(y : E) + w, hzK, ?_⟩, rfl⟩
        abel
    rw [← hpre, MeasureTheory.measure_vadd]
  have hdisj :
      Pairwise (Function.onFun (AEDisjoint volume)
        fun y : L ↦ ((-y : L) +ᵥ F) ∩ (μ • (K : Set E))) := by
    intro y₁ y₂ hne
    have hne' : -y₁ ≠ -y₂ := neg_injective.ne hne
    exact (hFD.aedisjoint hne').mono inter_subset_left inter_subset_left
  have hmeas_piece (y : L) : NullMeasurableSet (((-y : L) +ᵥ F) ∩ (μ • (K : Set E))) volume :=
    ((hF_meas.const_vadd _).inter hK_meas).nullMeasurableSet
  have hsum_le : ∑' y : L, volume (((-y : L) +ᵥ F) ∩ (μ • (K : Set E))) ≤
      volume (μ • (K : Set E)) := by
    rw [← measure_iUnion₀ hdisj hmeas_piece]
    exact measure_mono (iUnion_subset fun _ ↦ inter_subset_right)
  have hvol_le : volume F ≤ volume (μ • (K : Set E)) := by
    calc volume F ≤ volume (⋃ y : L, F ∩ ((y : E) +ᵥ (μ • (K : Set E)))) := measure_mono hcov
      _ ≤ ∑' y : L, volume (F ∩ ((y : E) +ᵥ (μ • (K : Set E)))) := measure_iUnion_le _
      _ = ∑' y : L, volume (((-y : L) +ᵥ F) ∩ (μ • (K : Set E))) := by simp_rw [hterm]
      _ ≤ volume (μ • (K : Set E)) := hsum_le
  have hreal := ENNReal.toReal_mono hK_lt_top hvol_le
  rw [← measureReal_def, ← measureReal_def,
    ← ZLattice.covolume_eq_measure_fundamentalDomain L volume hFD,
    measureReal_def, Measure.addHaar_smul_of_nonneg volume hμ_nn (K : Set E),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hμ_nn _), ← measureReal_def] at hreal
  exact hreal

/-- **Minkowski's second theorem lower bound** (`\eqref{minkowski_lower}`): for an
origin-symmetric convex body `K` with nonempty interior and a full-rank discrete lattice `L` in
`E`,
$$\prod_{i=0}^{n-1} \lambda_i(K, L) \ge \frac{2^n}{n!} \frac{\det(L)}{\mathrm{vol}_n(K)}.$$ -/
theorem prod_successiveMin_ge_minkowski_lower [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {K : ConvexBody E}
    (hsymm : ∀ x ∈ K, -x ∈ K) (hint : (interior (K : Set E)).Nonempty) :
    ((2 : ℝ) ^ Module.finrank ℝ E / (Module.finrank ℝ E).factorial) *
        (ZLattice.covolume L volume / volume.real (K : Set E)) ≤
      ∏ i : Fin (Module.finrank ℝ E), ZLattice.successiveMin L K i := by
  have h0K := zero_mem_interior_of_symm hsymm hint
  have hvol_pos := volumeReal_pos_of_symm hsymm hint
  have hm := ZLattice.two_pow_div_factorial_mul_covolume_le_prod_successiveMin_mul_measureReal
    L volume h0K hsymm
  rw [mul_div_assoc', div_le_iff₀ hvol_pos]
  exact hm

end BasicBounds

section SubspaceSectionProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The section lattice `L ∩ V` inside a subspace `V ≤ E`. -/
def sectionLattice (L : Submodule ℤ E) (V : Submodule ℝ E) : Submodule ℤ V :=
  L.comap (V.subtype.restrictScalars ℤ)

omit [FiniteDimensional ℝ E] in
/-- Membership in `sectionLattice L V`: `x : V` lies in `sectionLattice L V` iff `(x : E) ∈ L`. -/
@[simp, grind =]
lemma mem_sectionLattice_iff {L : Submodule ℤ E} {V : Submodule ℝ E} {x : V} :
    x ∈ sectionLattice L V ↔ (x : E) ∈ L := Iff.rfl

/-- `sectionLattice L V` inherits a discrete topology whenever `L` is discrete. -/
instance instDiscreteTopologySectionLattice (L : Submodule ℤ E) [DiscreteTopology L]
    (V : Submodule ℝ E) : DiscreteTopology (sectionLattice L V) :=
  ZLattice.comap_discreteTopology ℝ L V.subtypeL.continuous Subtype.val_injective

/-- The projected (quotient) lattice `π_{Vᗮ}(L)` inside `Vᗮ`. -/
noncomputable def projectedLattice (L : Submodule ℤ E) (V : Submodule ℝ E) : Submodule ℤ Vᗮ :=
  L.map (Vᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)

/-- Membership in `projectedLattice L V`: `y : Vᗮ` lies in `projectedLattice L V` iff `y` is the
orthogonal projection onto `Vᗮ` of some vector in `L`. -/
@[simp, grind =]
lemma mem_projectedLattice_iff {L : Submodule ℤ E} {V : Submodule ℝ E} {y : Vᗮ} :
    y ∈ projectedLattice L V ↔ ∃ x ∈ L, Vᗮ.orthogonalProjectionOnto x = y := Iff.rfl

/-- The section convex body `K ∩ V` bundled as a `ConvexBody V`. -/
def sectionBody (K : ConvexBody E) (V : Submodule ℝ E) (h0K : (0 : E) ∈ K) : ConvexBody V where
  carrier := V.subtype ⁻¹' (K : Set E)
  convex' := K.convex.linear_preimage V.subtype
  isCompact' := by
    obtain ⟨R, hR⟩ := K.isBounded.subset_closedBall (0 : E)
    refine Metric.isCompact_of_isClosed_isBounded (K.isClosed.preimage continuous_subtype_val)
      ((Metric.isBounded_closedBall (x := (0 : V)) (r := R)).subset fun x hx ↦ ?_)
    simpa [Metric.mem_closedBall, Subtype.dist_eq] using hR hx
  nonempty' := ⟨0, by simp [h0K]⟩

/-- Membership in `sectionBody K V h0K`: `x : V` lies in `sectionBody K V h0K` iff `(x : E) ∈ K`. -/
@[simp, grind =]
lemma mem_sectionBody_iff {K : ConvexBody E} {V : Submodule ℝ E} {h0K : (0 : E) ∈ K} {x : V} :
    x ∈ sectionBody K V h0K ↔ (x : E) ∈ K := Iff.rfl

/-- `sectionBody K V h0K` is origin-symmetric when `K` is origin-symmetric. -/
lemma sectionBody_symm {K : ConvexBody E} (hsymm : ∀ x ∈ K, -x ∈ K) (V : Submodule ℝ E)
    (h0K : (0 : E) ∈ K) : ∀ x ∈ sectionBody K V h0K, -x ∈ sectionBody K V h0K := fun x hx ↦ by
  rw [mem_sectionBody_iff, Submodule.coe_neg]
  exact hsymm (x : E) hx

/-- `0` lies in the interior of `sectionBody K V h0K` whenever `0 ∈ interior K`. -/
lemma zero_mem_interior_sectionBody {K : ConvexBody E} (h0K : (0 : E) ∈ interior (K : Set E))
    (V : Submodule ℝ E) :
    (0 : V) ∈ interior (sectionBody K V (interior_subset h0K) : Set V) :=
  preimage_interior_subset_interior_preimage continuous_subtype_val h0K

/-- The orthogonal projection `K_V = π_{Vᗮ}(K)` bundled as a `ConvexBody Vᗮ`. -/
noncomputable def projectedBody (K : ConvexBody E) (V : Submodule ℝ E) : ConvexBody Vᗮ where
  carrier := Vᗮ.orthogonalProjectionOnto '' (K : Set E)
  convex' := K.convex.linear_image Vᗮ.orthogonalProjectionOnto.toLinearMap
  isCompact' := K.isCompact.image Vᗮ.orthogonalProjectionOnto.continuous
  nonempty' := K.nonempty.image _

/-- Membership in `projectedBody K V`. -/
@[simp, grind =]
lemma mem_projectedBody_iff {K : ConvexBody E} {V : Submodule ℝ E} {y : Vᗮ} :
    y ∈ projectedBody K V ↔ ∃ x ∈ K, Vᗮ.orthogonalProjectionOnto x = y := Iff.rfl

/-- `projectedBody K V` is origin-symmetric when `K` is origin-symmetric. -/
lemma projectedBody_symm {K : ConvexBody E} (hsymm : ∀ x ∈ K, -x ∈ K) (V : Submodule ℝ E) :
    ∀ y ∈ projectedBody K V, -y ∈ projectedBody K V := by
  rintro y ⟨x, hxK, rfl⟩
  exact ⟨-x, hsymm x hxK, map_neg _ x⟩

/-- `0` lies in the interior of `projectedBody K V` whenever `0 ∈ interior K`. -/
lemma zero_mem_interior_projectedBody {K : ConvexBody E} (h0K : (0 : E) ∈ interior (K : Set E))
    (V : Submodule ℝ E) : (0 : Vᗮ) ∈ interior (projectedBody K V : Set Vᗮ) := by
  have hsurj : Function.Surjective Vᗮ.orthogonalProjectionOnto := fun y ↦ ⟨(y : E), by simp⟩
  have hopen := Vᗮ.orthogonalProjectionOnto.isOpenMap hsurj (interior (K : Set E)) isOpen_interior
  refine mem_interior.2 ⟨Vᗮ.orthogonalProjectionOnto '' interior (K : Set E),
    Set.image_mono interior_subset, hopen, ⟨0, h0K, map_zero _⟩⟩

/-- **Restricted successive minima bound** (`\eqref{successive_minima_restrictive_ordering}`):
if `v : Fin r → E` are linearly independent lattice vectors in `V` with
`v j ∈ λ_{⟨j, _⟩}(K, L) • K`, then `λ_j(K ∩ V, L ∩ V) ≤ λ_{⟨j, _⟩}(K, L)` for each `j : Fin r`. -/
theorem successiveMin_sectionBody_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hsymm : ∀ x ∈ K, -x ∈ K) (hint : (interior (K : Set E)).Nonempty)
    {r : ℕ} (hr : r ≤ Module.finrank ℝ E) {v : Fin r → E}
    (hv_li : LinearIndependent ℝ v) (hvL : ∀ j, v j ∈ L)
    (hvK : ∀ j : Fin r,
      v j ∈ ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt hr⟩ • (K : Set E))
    {V : Submodule ℝ E} (hvV : ∀ j, v j ∈ V) (hV_dim : Module.finrank ℝ V = r)
    (j : Fin r) :
    ZLattice.successiveMin (sectionLattice L V)
      (sectionBody K V (interior_subset (zero_mem_interior_of_symm hsymm hint)))
      ⟨j, hV_dim.symm ▸ j.isLt⟩ ≤
      ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt hr⟩ := by
  have h0K := zero_mem_interior_of_symm hsymm hint
  set jE : Fin (Module.finrank ℝ E) := ⟨j, lt_of_lt_of_le j.isLt hr⟩
  set jV : Fin (Module.finrank ℝ V) := ⟨j, hV_dim.symm ▸ j.isLt⟩
  let w : Fin (jV.val + 1) → V := fun k ↦ ⟨v ⟨k, by omega⟩, hvV ⟨k, by omega⟩⟩
  have hw_li : LinearIndependent ℝ w := by
    have hcomp : ((V.subtype : V →ₗ[ℝ] E) ∘ w) = fun k : Fin (jV.val + 1) ↦ v ⟨k, by omega⟩ := rfl
    refine LinearIndependent.of_comp V.subtype ?_
    rw [hcomp]
    exact hv_li.comp (fun k : Fin (jV.val + 1) ↦ (⟨k, by omega⟩ : Fin r))
      fun k₁ k₂ h ↦ Fin.ext (Fin.mk.inj h)
  have hwL : ∀ k, w k ∈ sectionLattice L V := fun k ↦ hvL ⟨k, by omega⟩
  have hwK : ∀ k : Fin (jV.val + 1),
      w k ∈ ZLattice.successiveMin L K jE •
        (sectionBody K V (interior_subset h0K) : Set V) := by
    intro k
    set kE : Fin (Module.finrank ℝ E) := ⟨k, by omega⟩
    have hk_le : (k : ℕ) ≤ j := Nat.lt_succ_iff.1 k.isLt
    have hmono : ZLattice.successiveMin L K kE ≤ ZLattice.successiveMin L K jE :=
      ZLattice.monotone_successiveMin L h0K (Fin.mk_le_mk.2 hk_le)
    obtain ⟨u, huK, hu_eq⟩ := mem_smul_set.1 (hvK ⟨k, by omega⟩)
    rcases (ZLattice.successiveMin_nonneg L K jE).eq_or_lt with hj0 | hj_pos
    · have hk0 : ZLattice.successiveMin L K kE = 0 :=
        le_antisymm (hj0 ▸ hmono) (ZLattice.successiveMin_nonneg L K kE)
      rw [hk0, zero_smul] at hu_eq
      rw [← hj0, zero_smul_set (sectionBody K V (interior_subset h0K)).nonempty]
      exact Subtype.ext (by simp [w, hu_eq])
    · have huV : ((ZLattice.successiveMin L K jE)⁻¹ * ZLattice.successiveMin L K kE) • u ∈ V := by
        rcases (ZLattice.successiveMin_nonneg L K kE).eq_or_lt with hk0 | hk_pos
        · rw [← hk0, mul_zero, zero_smul]
          exact V.zero_mem
        · have h1 : u = (ZLattice.successiveMin L K kE)⁻¹ • v ⟨k, by omega⟩ := by
            rw [← hu_eq, inv_smul_smul₀ hk_pos.ne']
          rw [h1]
          exact V.smul_mem _ (V.smul_mem _ (hvV ⟨k, by omega⟩))
      refine mem_smul_set.2 ⟨⟨_, huV⟩, ?_, ?_⟩
      · exact (K.convex.starConvex (interior_subset h0K)).smul_mem huK
          (mul_nonneg (inv_nonneg.2 hj_pos.le) (ZLattice.successiveMin_nonneg L K kE))
          ((inv_mul_le_one₀ hj_pos).2 hmono)
      · ext
        change ((ZLattice.successiveMin L K jE) •
          (((ZLattice.successiveMin L K jE)⁻¹ * ZLattice.successiveMin L K kE) • u)) =
            v ⟨k, by omega⟩
        rw [smul_smul, mul_inv_cancel_left₀ hj_pos.ne', hu_eq]
  exact ZLattice.successiveMin_le (ZLattice.successiveMin_nonneg L K jE) hw_li hwL hwK

/-- **Splitting basis and determinant factorization** (`\eqref{eq:det-factorisation}`): if
`sectionLattice L V` is a full lattice in `V`, then `projectedLattice L V` is a discrete full
lattice in `Vᗮ` and
$$\det(L) = \det(L \cap V)\,\det(\pi_{Vᗮ}(L)).$$ -/
theorem covolume_eq_covolume_sectionLattice_mul_covolume_projectedLattice
    [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (V : Submodule ℝ E) [IsZLattice ℝ (sectionLattice L V)] :
    ∃ (_ : DiscreteTopology (projectedLattice L V)) (_ : IsZLattice ℝ (projectedLattice L V)),
      ZLattice.covolume L volume =
        ZLattice.covolume (sectionLattice L V) volume *
          ZLattice.covolume (projectedLattice L V) volume := by
  classical
  have hL_fg : L.FG := ZLattice.FG (K := ℝ) (L := L)
  have hproj_fg : (projectedLattice L V).FG := hL_fg.map _
  have hfin_proj : Module.Finite ℤ (projectedLattice L V) := Module.Finite.iff_fg.2 hproj_fg
  have : IsTorsionFree ℤ (projectedLattice L V) :=
    ⟨fun {c} hc {x y} hxy ↦ by
      have hE : (c • (x : Vᗮ) : E) = (c • (y : Vᗮ) : E) :=
        congrArg Subtype.val (congrArg Subtype.val hxy)
      rw [← Int.cast_smul_eq_zsmul ℝ c, ← Int.cast_smul_eq_zsmul ℝ c] at hE
      exact Subtype.ext (Subtype.ext (smul_right_injective E (Int.cast_ne_zero.2 hc.ne_zero) hE))⟩
  have hfree_proj : Module.Free ℤ (projectedLattice L V) := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := projectedLattice L V)
    have hs' : Submodule.span ℤ (Set.range ((↑) : s → projectedLattice L V)) = ⊤ := by
      simpa only [Subtype.range_coe_subtype, Finset.setOfPred_mem] using hs
    exact Module.free_of_finite_type_torsion_free hs'
  let κ := Module.Free.ChooseBasisIndex ℤ (projectedLattice L V)
  let bΛ0 : Basis κ ℤ (projectedLattice L V) := Module.Free.chooseBasis ℤ (projectedLattice L V)
  let πL : L →ₗ[ℤ] projectedLattice L V := {
    toFun := fun x ↦ ⟨Vᗮ.orthogonalProjectionOnto (x : E),
      Submodule.mem_map.2 ⟨(x : E), x.2, rfl⟩⟩
    map_add' := fun x y ↦ Subtype.ext (map_add _ _ _)
    map_smul' := fun c x ↦ Subtype.ext (by simp)
  }
  have hπ_surj : Function.Surjective πL := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hxL, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨⟨x, hxL⟩, rfl⟩
  choose u0 hu0 using fun j : κ ↦ hπ_surj (bΛ0 j)
  let bΓ : Basis (Free.ChooseBasisIndex ℤ (sectionLattice L V)) ℤ (sectionLattice L V) :=
    Free.chooseBasis ℤ (sectionLattice L V)
  let ψ0 : Free.ChooseBasisIndex ℤ (sectionLattice L V) ⊕ κ → L :=
    Sum.elim (fun i ↦ ⟨((bΓ i : V) : E), (bΓ i).2⟩) u0
  have hψ0_li : LinearIndependent ℤ ψ0 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hπg := congrArg πL hg
    rw [map_sum, Fintype.sum_sum_type] at hπg
    have hleft0 : ∀ i, πL ⟨((bΓ i : V) : E), (bΓ i).2⟩ = 0 := by
      intro i
      have hv : ((bΓ i : V) : E) ∈ Vᗮᗮ := Submodule.le_orthogonal_orthogonal V (bΓ i : V).2
      exact Subtype.ext (Vᗮ.orthogonalProjectionOnto_eq_zero_iff.2 hv)
    have hπg' : ∑ j : κ, g (.inr j) • bΛ0 j = 0 := by
      simpa only [ψ0, Sum.elim_inl, Sum.elim_inr, map_zsmul, hleft0, smul_zero,
        Finset.sum_const_zero, zero_add, map_zero, hu0] using hπg
    have hr : ∀ j, g (.inr j) = 0 := Fintype.linearIndependent_iff.1 bΛ0.linearIndependent _ hπg'
    rw [Fintype.sum_sum_type] at hg
    simp only [hr, zero_smul, Finset.sum_const_zero, add_zero, ψ0, Sum.elim_inl] at hg
    have hsub : (∑ i, g (.inl i) • bΓ i) = 0 := by
      ext
      have h1 := congrArg Subtype.val hg
      rw [Submodule.coe_sum] at h1
      simpa using h1
    have hl : ∀ i, g (.inl i) = 0 := Fintype.linearIndependent_iff.1 bΓ.linearIndependent _ hsub
    rintro (i | j)
    · exact hl i
    · exact hr j
  have hψ0_span : ⊤ ≤ Submodule.span ℤ (Set.range ψ0) := by
    intro x _
    have hπx := bΛ0.sum_repr (πL x)
    set y : L := x - ∑ j, bΛ0.repr (πL x) j • u0 j
    have hyV : (y : E) ∈ V := by
      have hπy : πL y = 0 := by
        simp only [y, map_sub, map_sum, map_zsmul, hu0, hπx, sub_self]
      have h0 : Vᗮ.orthogonalProjectionOnto (y : E) = 0 := congrArg Subtype.val hπy
      rwa [Vᗮ.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal] at h0
    let yΓ : sectionLattice L V := ⟨⟨(y : E), hyV⟩, y.2⟩
    have hyΓ := bΓ.sum_repr yΓ
    have hy_eq : y = ∑ i, bΓ.repr yΓ i • ψ0 (.inl i) := by
      ext
      have hval : (yΓ : V) = ∑ i, bΓ.repr yΓ i • (bΓ i : V) := by
        have h1 := congrArg Subtype.val hyΓ.symm
        rwa [Submodule.coe_sum] at h1
      change ((yΓ : V) : E) = ((∑ i, bΓ.repr yΓ i • ψ0 (.inl i) : L) : E)
      rw [hval, Submodule.coe_sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [ψ0]
    rw [show x = y + ∑ j, bΛ0.repr (πL x) j • u0 j from (sub_add_cancel x _).symm, hy_eq]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr j, rfl⟩))
  let bL0 : Basis (Free.ChooseBasisIndex ℤ (sectionLattice L V) ⊕ κ) ℤ L :=
    Basis.mk hψ0_li hψ0_span
  let bL0_R := bL0.ofZLatticeBasis ℝ L
  let bΓ_R := bΓ.ofZLatticeBasis ℝ (sectionLattice L V)
  have hcard : Fintype.card κ = Module.finrank ℝ Vᗮ := by
    have hdimE : Module.finrank ℝ E = Fintype.card (Free.ChooseBasisIndex ℤ (sectionLattice L V)) +
        Fintype.card κ := by
      rw [← Fintype.card_sum, ← Module.finrank_eq_card_basis bL0_R]
    have hdimV : Module.finrank ℝ V = Fintype.card (Free.ChooseBasisIndex ℤ (sectionLattice L V)) :=
      Module.finrank_eq_card_basis bΓ_R
    have hdimSum := Submodule.finrank_add_finrank_orthogonal V
    omega
  let eΛ : κ ≃ Fin (Module.finrank ℝ Vᗮ) := Fintype.equivFinOfCardEq hcard
  let bΛ : Basis (Fin (Module.finrank ℝ Vᗮ)) ℤ (projectedLattice L V) := bΛ0.reindex eΛ
  let u : Fin (Module.finrank ℝ Vᗮ) → L := fun j ↦ u0 (eΛ.symm j)
  have hu : ∀ j, πL (u j) = bΛ j := fun j ↦ by simp [u, bΛ, hu0]
  have hbΛ_li_R : LinearIndependent ℝ (fun j : Fin (Module.finrank ℝ Vᗮ) ↦ (bΛ j : Vᗮ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsumV : (∑ j, c j • (u j : E)) ∈ V := by
      have hproj0 : Vᗮ.orthogonalProjectionOnto (∑ j, c j • (u j : E)) = 0 := by
        rw [map_sum]
        have hu' : ∀ j, Vᗮ.orthogonalProjectionOnto (u j : E) = (bΛ j : Vᗮ) := fun j ↦
          congrArg Subtype.val (hu j)
        exact (Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hu' j]).trans hc
      rwa [Vᗮ.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal] at hproj0
    have hrep := bΓ_R.sum_repr ⟨∑ j, c j • (u j : E), hsumV⟩
    have hval : ∑ i, bΓ_R.repr ⟨∑ j, c j • (u j : E), hsumV⟩ i • ((bΓ_R i : V) : E) =
        ∑ j, c j • (u j : E) := by
      have hsub : ((∑ i, bΓ_R.repr ⟨∑ j, c j • (u j : E), hsumV⟩ i • bΓ_R i : V) : E) =
          ∑ j, c j • (u j : E) := congrArg Subtype.val hrep
      rw [Submodule.coe_sum] at hsub
      simpa using hsub
    have hrel : (∑ i, bΓ_R.repr ⟨∑ j, c j • (u j : E), hsumV⟩ i • bL0_R (.inl i)) +
        ∑ j, (-c (eΛ j)) • bL0_R (.inr j) = 0 := by
      have h1 : ∀ i, (bL0_R (.inl i) : E) = ((bΓ_R i : V) : E) := fun i ↦ by
        simp [bL0_R, bΓ_R, Basis.ofZLatticeBasis_apply, bL0, ψ0]
      have h2 : ∀ j, (bL0_R (.inr j) : E) = (u0 j : E) := fun j ↦ by
        simp [bL0_R, Basis.ofZLatticeBasis_apply, bL0, ψ0]
      simp_rw [h1, h2]
      have hsum_reindex : ∑ j : κ, (-c (eΛ j)) • (u0 j : E) = -∑ k, c k • (u k : E) := by
        rw [← Finset.sum_neg_distrib]
        have hcomp := Equiv.sum_comp eΛ (fun k ↦ (-c k) • (u k : E))
        simpa [u, neg_smul] using hcomp
      rw [hval, hsum_reindex, add_neg_cancel]
    have hzero := Fintype.linearIndependent_iff.1 bL0_R.linearIndependent
      (Sum.elim (fun i ↦ bΓ_R.repr ⟨∑ j, c j • (u j : E), hsumV⟩ i) (fun j ↦ -c (eΛ j)))
      (by simpa [Fintype.sum_sum_type] using hrel)
    intro k
    have hk := hzero (.inr (eΛ.symm k))
    simp only [Sum.elim_inr, Equiv.apply_symm_apply, neg_eq_zero] at hk
    exact hk
  have hbΛ_span_R :
      ⊤ ≤ Submodule.span ℝ (Set.range (fun j : Fin (Module.finrank ℝ Vᗮ) ↦ (bΛ j : Vᗮ))) := by
    have hfin := finrank_span_eq_card hbΛ_li_R
    rw [Fintype.card_fin] at hfin
    exact (Submodule.eq_top_of_finrank_eq hfin).ge
  let bΛ_R : Basis (Fin (Module.finrank ℝ Vᗮ)) ℝ Vᗮ :=
    Basis.mk hbΛ_li_R hbΛ_span_R
  have hbΛ_span_Z : Submodule.span ℤ (Set.range (bΛ_R : Fin (Module.finrank ℝ Vᗮ) → Vᗮ)) =
      projectedLattice L V := by
    have hrange : Set.range (bΛ_R : Fin (Module.finrank ℝ Vᗮ) → Vᗮ) =
        Set.range (fun j ↦ (bΛ j : Vᗮ)) := by
      ext y; simp [bΛ_R]
    rw [hrange]
    refine le_antisymm (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (bΛ j).2)) ?_
    rintro y hy
    have hrep := bΛ.sum_repr ⟨y, hy⟩
    have hval : y = ∑ j, bΛ.repr ⟨y, hy⟩ j • (bΛ j : Vᗮ) := by
      have h1 := congrArg Subtype.val hrep.symm
      rwa [Submodule.coe_sum] at h1
    rw [hval]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hdisc_proj : DiscreteTopology (projectedLattice L V) := by
    rw [← hbΛ_span_Z]
    infer_instance
  have hfull_proj : IsZLattice ℝ (projectedLattice L V) := ⟨by
    have hrange : (projectedLattice L V : Set Vᗮ) ⊇
        Set.range (bΛ_R : Fin (Module.finrank ℝ Vᗮ) → Vᗮ) := by
      rw [← hbΛ_span_Z]
      exact Submodule.subset_span
    exact top_le_iff.1 (bΛ_R.span_eq ▸ Submodule.span_mono hrange)⟩
  refine ⟨hdisc_proj, hfull_proj, ?_⟩
  let bL : Basis (Free.ChooseBasisIndex ℤ (sectionLattice L V) ⊕
      Fin (Module.finrank ℝ Vᗮ)) ℤ L :=
    bL0.reindex (Equiv.sumCongr (Equiv.refl _) eΛ)
  let bL_R := bL.ofZLatticeBasis ℝ L
  let bΛ_R' := bΛ.ofZLatticeBasis ℝ (projectedLattice L V)
  let eV : Free.ChooseBasisIndex ℤ (sectionLattice L V) ≃ Fin (Module.finrank ℝ V) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis bΓ_R).symm
  let oV : OrthonormalBasis (Free.ChooseBasisIndex ℤ (sectionLattice L V)) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex eV.symm
  let oVort : OrthonormalBasis (Fin (Module.finrank ℝ Vᗮ)) ℝ Vᗮ := stdOrthonormalBasis ℝ Vᗮ
  let oE : OrthonormalBasis (Free.ChooseBasisIndex ℤ (sectionLattice L V) ⊕
      Fin (Module.finrank ℝ Vᗮ)) ℝ E :=
    (oV.prod oVort).map V.orthogonalDecomposition.symm
  have hoE_inl (i : Free.ChooseBasisIndex ℤ (sectionLattice L V)) :
      (oE (.inl i) : E) = (oV i : V) := by
    simp [oE, OrthonormalBasis.map_apply, OrthonormalBasis.prod_apply]
  have hoE_inr (j : Fin (Module.finrank ℝ Vᗮ)) : (oE (.inr j) : E) = (oVort j : Vᗮ) := by
    simp [oE, OrthonormalBasis.map_apply, OrthonormalBasis.prod_apply]
  have hcovL : ZLattice.covolume L volume = |oE.toBasis.det bL_R| := by
    rw [ZLattice.covolume_eq_det_mul_measureReal L volume bL oE.toBasis, Basis.det_apply]
    have ho_vol : volume.real (ZSpan.fundamentalDomain oE.toBasis) = 1 := by
      rw [measureReal_def,
        measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped oE.toBasis volume),
        oE.coe_toBasis, oE.volume_parallelepiped, ENNReal.toReal_one]
    have hb_eq : (Subtype.val ∘ ⇑bL) = ⇑bL_R :=
      funext fun i ↦ (Basis.ofZLatticeBasis_apply ℝ L bL i).symm
    rw [ho_vol, mul_one, hb_eq, Basis.det_apply]
  have hcovΓ : ZLattice.covolume (sectionLattice L V) volume = |oV.toBasis.det bΓ_R| := by
    rw [ZLattice.covolume_eq_det_mul_measureReal (sectionLattice L V) volume bΓ oV.toBasis,
      Basis.det_apply]
    have ho_vol : volume.real (ZSpan.fundamentalDomain oV.toBasis) = 1 := by
      rw [measureReal_def,
        measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped oV.toBasis volume),
        oV.coe_toBasis, oV.volume_parallelepiped, ENNReal.toReal_one]
    have hb_eq : (Subtype.val ∘ ⇑bΓ) = ⇑bΓ_R :=
      funext fun i ↦ (Basis.ofZLatticeBasis_apply ℝ (sectionLattice L V) bΓ i).symm
    rw [ho_vol, mul_one, hb_eq, Basis.det_apply]
  have hcovΛ : ZLattice.covolume (projectedLattice L V) volume = |oVort.toBasis.det bΛ_R'| := by
    rw [ZLattice.covolume_eq_det_mul_measureReal (projectedLattice L V) volume bΛ oVort.toBasis,
      Basis.det_apply]
    have ho_vol : volume.real (ZSpan.fundamentalDomain oVort.toBasis) = 1 := by
      rw [measureReal_def,
        measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped oVort.toBasis volume),
        oVort.coe_toBasis, oVort.volume_parallelepiped, ENNReal.toReal_one]
    have hb_eq : (Subtype.val ∘ ⇑bΛ) = ⇑bΛ_R' :=
      funext fun i ↦ (Basis.ofZLatticeBasis_apply ℝ (projectedLattice L V) bΛ i).symm
    rw [ho_vol, mul_one, hb_eq, Basis.det_apply]
  have hmat_eq : oE.toBasis.toMatrix bL_R =
      Matrix.fromBlocks (oV.toBasis.toMatrix bΓ_R)
        (Matrix.of fun k i ↦ (⟪((oV k : V) : E), (u i : E)⟫ : ℝ)) 0
        (oVort.toBasis.toMatrix bΛ_R') := by
    ext r c
    rw [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    rcases r with r | r <;> rcases c with c | c
    · simp only [Matrix.fromBlocks_apply₁₁, Basis.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, hoE_inl]
      have h1 : (bL_R (.inl c) : E) = ((bΓ_R c : V) : E) := by
        simp [bL_R, bΓ_R, Basis.ofZLatticeBasis_apply, bL, bL0, ψ0]
      rw [h1, Submodule.coe_inner]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, hoE_inl]
      have h2 : (bL_R (.inr c) : E) = (u c : E) := by
        simp [bL_R, Basis.ofZLatticeBasis_apply, bL, bL0, ψ0, u]
      rw [h2]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hoE_inr]
      have h1 : (bL_R (.inl c) : E) = ((bΓ_R c : V) : E) := by
        simp [bL_R, bΓ_R, Basis.ofZLatticeBasis_apply, bL, bL0, ψ0]
      rw [h1]
      exact Submodule.inner_left_of_mem_orthogonal (K := V) (bΓ_R c).2 (oVort r).2
    · simp only [Matrix.fromBlocks_apply₂₂, Basis.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, hoE_inr]
      have h2 : (bL_R (.inr c) : E) = (u c : E) := by
        simp [bL_R, Basis.ofZLatticeBasis_apply, bL, bL0, ψ0, u]
      have h3 : (Vᗮ.orthogonalProjectionOnto (u c : E) : Vᗮ) = bΛ_R' c :=
        (congrArg Subtype.val (hu c)).trans
          (Basis.ofZLatticeBasis_apply ℝ (projectedLattice L V) bΛ c).symm
      have horth : (u c : E) - (Vᗮ.orthogonalProjectionOnto (u c : E) : E) ∈ V := by
        have h' := Submodule.sub_starProjection_mem_orthogonal (K := Vᗮ) (u c : E)
        rwa [Submodule.orthogonal_orthogonal] at h'
      have h0 : (⟪((oVort r : Vᗮ) : E),
          (u c : E) - (Vᗮ.orthogonalProjectionOnto (u c : E) : E)⟫ : ℝ) = 0 :=
        Submodule.inner_left_of_mem_orthogonal (K := V) horth (oVort r).2
      rw [inner_sub_right, sub_eq_zero] at h0
      rw [h2, h0, h3, Submodule.coe_inner]
  rw [hcovL, hcovΓ, hcovΛ, Basis.det_apply, Basis.det_apply, Basis.det_apply, hmat_eq,
    Matrix.det_fromBlocks_zero₂₁, abs_mul]

end SubspaceSectionProjection

end Papers.arxiv_2606_06291

end
