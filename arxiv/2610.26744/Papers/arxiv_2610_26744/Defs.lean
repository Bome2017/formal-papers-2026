module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Meyer, "Finite convexification by
   Minkowski summation", arXiv:2610.26744, https://arxiv.org/abs/2610.26744. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.OrthogonalGroup
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Core Definitions for Finite Convexification by Minkowski Summation

Canonical definitions and foundational API for Mark Meyer's paper
"Finite convexification by Minkowski summation" (`arXiv:2610.26744`):

- **Generalized Schneider convexification index**: `convexificationIndex` $c^{(K)}(A)$.
- **Covering radii**: `coveringRadius` $\rho^{(G)}(B)$, `universalCoveringRadius`
  $\Delta^{(G)}(B)$, and `faceConvexificationSup` $\Lambda^{(K)}(A)$.
- **Exposed and iterated exposed sets**: `supportFun` $h_S(u)$, `exposedSet` $S_u$,
  `OrthoFrame` $O_j$, and `iteratedExposedSet` $S_{\mathbf{u}}$, together with the convex-hull
  identities $\mathrm{conv}(A_{\mathbf{u}}) = (\mathrm{conv}(A))_{\mathbf{u}}$ and
  $A_{\mathbf{u}} = A \cap (\mathrm{conv}(A))_{\mathbf{u}}$.
- **Relative centroid and centered translate**: `relativeCentroid` $g(G)$ and `centeredSet`
  $G^* := (-g(G)) +ᵥ G$, proving $g(G) \in \mathrm{ri}(G)$, $0 \in \mathrm{ri}(G^*)$, and
  translation invariance $(v +ᵥ G)^* = G^*$.
- **Geometric regularity predicates**: `HasStrictlyConvexBoundary` and `IsStronglyIsomorphic`.

## Main declarations

- `Papers.arxiv_2610_26744.convexificationIndex`
- `Papers.arxiv_2610_26744.coveringRadius`
- `Papers.arxiv_2610_26744.universalCoveringRadius`
- `Papers.arxiv_2610_26744.faceConvexificationSup`
- `Papers.arxiv_2610_26744.supportFun`
- `Papers.arxiv_2610_26744.exposedSet`
- `Papers.arxiv_2610_26744.OrthoFrame`
- `Papers.arxiv_2610_26744.iteratedExposedSet`
- `Papers.arxiv_2610_26744.relativeCentroid`
- `Papers.arxiv_2610_26744.centeredSet`
- `Papers.arxiv_2610_26744.HasStrictlyConvexBoundary`
- `Papers.arxiv_2610_26744.IsStronglyIsomorphic`

## Source correspondence

Compiled source:
`generalized_schneider_index/2_MEYER_generalized_index.tex`
(`arXiv:2610.26744`).

- Section 1 (Introduction): `convexificationIndex`, `coveringRadius`, `supportFun`, `exposedSet`,
  `universalCoveringRadius`, `OrthoFrame`, `iteratedExposedSet`, `relativeCentroid`, `centeredSet`.
- Section 2 (Special cases): `convexHull_iteratedExposedSet`,
  `iteratedExposedSet_eq_inter_convexHull`, `HasStrictlyConvexBoundary`.
- Section 3: `faceConvexificationSup`.
- Section 5: `IsStronglyIsomorphic`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Papers.arxiv_2610_26744

/-! ### 1. Generalized Schneider convexification index and covering radii -/

section IndexAndCovering

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma convex_vadd_set_iff (v : E) (S : Set E) :
    Convex ℝ (v +ᵥ S) ↔ Convex ℝ S := by
  constructor
  · intro h x hx y hy a b ha hb hab
    have hmem := h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ha hb hab
    rcases hmem with ⟨z, hz, hzeq⟩
    have hvz : z = a • x + b • y := by
      have h1 : v + z = v + (a • x + b • y) := by
        calc v + z = a • (v + x) + b • (v + y) := hzeq
          _ = (a + b) • v + (a • x + b • y) := by rw [smul_add, smul_add, add_smul]; abel
          _ = v + (a • x + b • y) := by rw [hab, one_smul]
      exact add_left_cancel h1
    exact hvz ▸ hz
  · intro h
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, h hx hy ha hb hab, ?_⟩
    calc v + (a • x + b • y) = (a + b) • v + (a • x + b • y) := by rw [hab, one_smul]
      _ = a • (v + x) + b • (v + y) := by rw [smul_add, smul_add, add_smul]; abel

/-- The generalized Schneider convexification index
$c^{(K)}(A) := \inf\{\lambda > 0 : A + \lambda K \text{ is convex}\}$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def convexificationIndex (K A : Set E) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ lam : ℝ, 0 < lam ∧ r = ENNReal.ofReal lam ∧ Convex ℝ (A + lam • K)}

/-- Definitional unfolding of `convexificationIndex`. -/
theorem convexificationIndex_def (K A : Set E) :
    convexificationIndex K A =
      sInf {r : ℝ≥0∞ | ∃ lam : ℝ, 0 < lam ∧ r = ENNReal.ofReal lam ∧ Convex ℝ (A + lam • K)} := by
  unfold convexificationIndex
  rfl

/-- Upper bound on `convexificationIndex K A` from an explicit positive convexifying scalar. -/
theorem convexificationIndex_le_of_convex {K A : Set E} {lam : ℝ} (hlam : 0 < lam)
    (hconv : Convex ℝ (A + lam • K)) :
    convexificationIndex K A ≤ ENNReal.ofReal lam :=
  sInf_le ⟨lam, hlam, rfl, hconv⟩

/-- Extraction of a positive convexifying scalar below any strict upper bound on
`convexificationIndex K A`. -/
theorem exists_convex_add_smul_of_convexificationIndex_lt {K A : Set E} {r : ℝ≥0∞}
    (hr : convexificationIndex K A < r) :
    ∃ lam : ℝ, 0 < lam ∧ ENNReal.ofReal lam < r ∧ Convex ℝ (A + lam • K) := by
  obtain ⟨s, ⟨lam, hlam, rfl, hconv⟩, hsr⟩ := sInf_lt_iff.mp hr
  exact ⟨lam, hlam, hsr, hconv⟩

/-- Finiteness of `convexificationIndex K A` is equivalent to the existence of `λ > 0` such that
`A + λ • K` is convex. -/
theorem convexificationIndex_lt_top_iff {K A : Set E} :
    convexificationIndex K A < ⊤ ↔ ∃ lam : ℝ, 0 < lam ∧ Convex ℝ (A + lam • K) := by
  constructor
  · intro h
    obtain ⟨lam, hlam, _, hconv⟩ := exists_convex_add_smul_of_convexificationIndex_lt h
    exact ⟨lam, hlam, hconv⟩
  · rintro ⟨lam, hlam, hconv⟩
    exact (convexificationIndex_le_of_convex hlam hconv).trans_lt ENNReal.ofReal_lt_top

/-- Threshold monotonicity: if `K` is convex and `c^{(K)}(A) < λ` with `0 < λ`, then `A + λ • K`
is convex. -/
theorem convex_add_smul_of_convexificationIndex_lt {K A : Set E} (hK : Convex ℝ K) {lam : ℝ}
    (hlam : 0 < lam) (hlt : convexificationIndex K A < ENNReal.ofReal lam) :
    Convex ℝ (A + lam • K) := by
  obtain ⟨r, hr_pos, hr_lt, hconv_r⟩ := exists_convex_add_smul_of_convexificationIndex_lt hlt
  have hrlam : r < lam := (ENNReal.ofReal_lt_ofReal_iff hlam).mp hr_lt
  have hsplit : lam • K = r • K + (lam - r) • K := by
    rw [← hK.add_smul hr_pos.le (sub_nonneg.mpr hrlam.le), add_sub_cancel]
  rw [hsplit, ← add_assoc]
  exact hconv_r.add (hK.smul (lam - r))

/-- If `A` and `K` are both convex, then `c^{(K)}(A) = 0`. -/
theorem convexificationIndex_eq_zero_of_convex {K A : Set E} (hK : Convex ℝ K) (hA : Convex ℝ A) :
    convexificationIndex K A = 0 := by
  rw [← le_zero_iff]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  have hpos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  calc convexificationIndex K A
    _ ≤ ENNReal.ofReal (ε : ℝ) := convexificationIndex_le_of_convex hpos (hA.add (hK.smul _))
    _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

/-- Translating `K` does not change `c^{(K)}(A)`. -/
@[simp]
theorem convexificationIndex_vadd_left (v : E) (K A : Set E) :
    convexificationIndex (v +ᵥ K) A = convexificationIndex K A := by
  have heq : ∀ lam : ℝ, Convex ℝ (A + lam • (v +ᵥ K)) ↔ Convex ℝ (A + lam • K) := fun lam ↦ by
    have hset : A + lam • (v +ᵥ K) = (lam • v) +ᵥ (A + lam • K) := by
      ext z
      simp only [Set.mem_add, mem_smul_set, mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨a, ha, _, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
        exact ⟨a + lam • k, ⟨a, ha, lam • k, ⟨k, hk, rfl⟩, rfl⟩, by rw [smul_add]; abel⟩
      · rintro ⟨_, ⟨a, ha, _, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
        exact ⟨a, ha, lam • (v + k), ⟨v + k, ⟨k, hk, rfl⟩, rfl⟩, by rw [smul_add]; abel⟩
    rw [hset, convex_vadd_set_iff (lam • v) (A + lam • K)]
  simp only [convexificationIndex_def, heq]

/-- Translating `A` does not change `c^{(K)}(A)`. -/
@[simp]
theorem convexificationIndex_vadd_right (v : E) (K A : Set E) :
    convexificationIndex K (v +ᵥ A) = convexificationIndex K A := by
  have heq : ∀ lam : ℝ, Convex ℝ ((v +ᵥ A) + lam • K) ↔ Convex ℝ (A + lam • K) := fun lam ↦ by
    have hset : (v +ᵥ A) + lam • K = v +ᵥ (A + lam • K) := by
      ext z
      simp only [Set.mem_add, mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
        exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, (add_assoc v a b).symm⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨v + a, ⟨a, ha, rfl⟩, b, hb, add_assoc v a b⟩
    rw [hset, convex_vadd_set_iff v (A + lam • K)]
  simp only [convexificationIndex_def, heq]

/-- The `G`-covering radius of `B`, defined as
$\rho^{(G)}(B) := \inf\{r > 0 : \mathrm{conv}(B) \subseteq B + r G\}$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def coveringRadius (G B : Set E) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ t : ℝ, 0 < t ∧ r = ENNReal.ofReal t ∧ convexHull ℝ B ⊆ B + t • G}

/-- Definitional unfolding of `coveringRadius`. -/
theorem coveringRadius_def (G B : Set E) :
    coveringRadius G B =
      sInf {r : ℝ≥0∞ | ∃ t : ℝ, 0 < t ∧ r = ENNReal.ofReal t ∧ convexHull ℝ B ⊆ B + t • G} := by
  unfold coveringRadius
  rfl

/-- Upper bound on `coveringRadius G B` from an explicit positive covering radius. -/
theorem coveringRadius_le_of_subset {G B : Set E} {t : ℝ} (ht : 0 < t)
    (hsub : convexHull ℝ B ⊆ B + t • G) :
    coveringRadius G B ≤ ENNReal.ofReal t :=
  sInf_le ⟨t, ht, rfl, hsub⟩

/-- Extraction of a positive covering scalar below any strict upper bound on
`coveringRadius G B`. -/
theorem exists_subset_add_smul_of_coveringRadius_lt {G B : Set E} {r : ℝ≥0∞}
    (hr : coveringRadius G B < r) :
    ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t < r ∧ convexHull ℝ B ⊆ B + t • G := by
  obtain ⟨s, ⟨t, ht, rfl, hsub⟩, hsr⟩ := sInf_lt_iff.mp hr
  exact ⟨t, ht, hsr, hsub⟩

/-- Finiteness of `coveringRadius G B` is equivalent to the existence of `r > 0` such that
`convexHull ℝ B ⊆ B + r • G`. -/
theorem coveringRadius_lt_top_iff {G B : Set E} :
    coveringRadius G B < ⊤ ↔ ∃ r : ℝ, 0 < r ∧ convexHull ℝ B ⊆ B + r • G := by
  constructor
  · intro h
    obtain ⟨t, ht, _, hsub⟩ := exists_subset_add_smul_of_coveringRadius_lt h
    exact ⟨t, ht, hsub⟩
  · rintro ⟨t, ht, hsub⟩
    exact (coveringRadius_le_of_subset ht hsub).trans_lt ENNReal.ofReal_lt_top

/-- Monotonicity of covering inclusion: if `G` is convex with `0 ∈ G` and
`ρ^{(G)}(B) < r` with `0 < r`, then `convexHull ℝ B ⊆ B + r • G`. -/
theorem subset_add_smul_of_coveringRadius_lt {G B : Set E} (hG : Convex ℝ G) (h0 : (0 : E) ∈ G)
    {r : ℝ} (hr_pos : 0 < r) (hlt : coveringRadius G B < ENNReal.ofReal r) :
    convexHull ℝ B ⊆ B + r • G := by
  obtain ⟨t, ht_pos, ht_lt, hsub⟩ := exists_subset_add_smul_of_coveringRadius_lt hlt
  have htr : t < r := (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp ht_lt
  intro x hx
  obtain ⟨b, hb, _, ⟨g, hg, rfl⟩, rfl⟩ := hsub hx
  refine ⟨b, hb, t • g, ⟨(t / r) • g, ?_, ?_⟩, rfl⟩
  · have h1 : 0 ≤ t / r := div_nonneg ht_pos.le hr_pos.le
    have h2 : 0 ≤ 1 - t / r := sub_nonneg.mpr ((div_le_one hr_pos).mpr htr.le)
    simpa using hG hg h0 h1 h2 (add_sub_cancel _ _)
  · dsimp only
    rw [smul_smul, mul_div_cancel₀ _ hr_pos.ne']

/-- If `B` is convex and `0 ∈ G`, then `ρ^{(G)}(B) = 0`. -/
theorem coveringRadius_eq_zero_of_convex {G B : Set E} (hB : Convex ℝ B) (h0 : (0 : E) ∈ G) :
    coveringRadius G B = 0 := by
  rw [← le_zero_iff]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  have hpos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hsub : convexHull ℝ B ⊆ B + (ε : ℝ) • G := by
    rw [hB.convexHull_eq]
    intro x hx
    exact ⟨x, hx, 0, ⟨0, h0, smul_zero _⟩, add_zero x⟩
  calc coveringRadius G B
    _ ≤ ENNReal.ofReal (ε : ℝ) := coveringRadius_le_of_subset hpos hsub
    _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

/-- For the singleton `{0}`, `ρ^{({0})}(B) < ⊤` if and only if `B` is convex. -/
theorem coveringRadius_singleton_zero_lt_top_iff {B : Set E} :
    coveringRadius ({0} : Set E) B < ⊤ ↔ Convex ℝ B := by
  rw [coveringRadius_lt_top_iff]
  simp only [smul_set_singleton, smul_zero, add_singleton, add_zero, image_id']
  exact ⟨fun ⟨_, _, hsub⟩ ↦ (subset_antisymm hsub (subset_convexHull ℝ B)) ▸ convex_convexHull ℝ B,
    fun hB ↦ ⟨1, one_pos, hB.convexHull_eq.subset⟩⟩

/-- For the singleton `{0}`, `ρ^{({0})}(B) = 0` if and only if `B` is convex. -/
theorem coveringRadius_singleton_zero_eq_zero_iff {B : Set E} :
    coveringRadius ({0} : Set E) B = 0 ↔ Convex ℝ B :=
  ⟨fun h ↦ coveringRadius_singleton_zero_lt_top_iff.mp (h ▸ ENNReal.zero_lt_top),
    fun hB ↦ coveringRadius_eq_zero_of_convex hB rfl⟩

end IndexAndCovering

section UniversalCovering

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The universal covering radius
$\Delta^{(G)}(B) := \sup_{p \in \mathrm{relint}(G)} \rho^{(G - p)}(B)$. -/
noncomputable def universalCoveringRadius (G B : Set E) : ℝ≥0∞ :=
  ⨆ p : intrinsicInterior ℝ G, coveringRadius ((-p.1) +ᵥ G) B

/-- Definitional unfolding of `universalCoveringRadius`. -/
theorem universalCoveringRadius_def (G B : Set E) :
    universalCoveringRadius G B =
      ⨆ p : intrinsicInterior ℝ G, coveringRadius ((-p.1) +ᵥ G) B := by
  unfold universalCoveringRadius
  rfl

end UniversalCovering

/-! ### 2. Support function, exposed sets, and iterated exposed sets -/

section ExposedSets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The support function $h_S(u) := \sup_{x \in S} \langle x, u \rangle$. -/
noncomputable def supportFun (S : Set E) (u : E) : ℝ :=
  sSup ((fun x : E ↦ ⟪x, u⟫) '' S)

/-- Definitional unfolding of `supportFun`. -/
theorem supportFun_def (S : Set E) (u : E) :
    supportFun S u = sSup ((fun x : E ↦ ⟪x, u⟫) '' S) := by
  unfold supportFun
  rfl

/-- The exposed set $S_u := \{x \in S : \langle x, u \rangle = h_S(u)\}$ in direction `u`. -/
noncomputable def exposedSet (S : Set E) (u : E) : Set E :=
  {x ∈ S | ⟪x, u⟫ = supportFun S u}

/-- Definitional unfolding of `exposedSet`. -/
theorem exposedSet_def (S : Set E) (u : E) :
    exposedSet S u = {x ∈ S | ⟪x, u⟫ = supportFun S u} := by
  unfold exposedSet
  rfl

/-- Every exposed set is contained in the ambient set. -/
theorem exposedSet_subset (S : Set E) (u : E) : exposedSet S u ⊆ S :=
  fun _ hx ↦ hx.1

/-- For a nonempty compact set `S`, `exposedSet S u` coincides with `Convex.supportFaceSet S u`. -/
theorem exposedSet_eq_supportFaceSet {S : Set E} (hS : IsCompact S) (hSne : S.Nonempty) (u : E) :
    exposedSet S u = Convex.supportFaceSet S u := by
  have hcont : Continuous fun x : E ↦ ⟪x, u⟫ := continuous_id.inner continuous_const
  have himg_comp : IsCompact ((fun x : E ↦ ⟪x, u⟫) '' S) := hS.image hcont
  have himg_ne : ((fun x : E ↦ ⟪x, u⟫) '' S).Nonempty := hSne.image _
  ext x
  simp only [exposedSet_def, supportFun_def, Convex.mem_supportFaceSet_iff, mem_ofPred_eq]
  refine and_congr_right fun hxS ↦ ⟨fun heq y hyS ↦ ?_, fun hmax ↦ ?_⟩
  · rw [heq]
    exact le_csSup himg_comp.bddAbove ⟨y, hyS, rfl⟩
  · refine le_antisymm (le_csSup himg_comp.bddAbove ⟨x, hxS, rfl⟩) ?_
    refine csSup_le himg_ne ?_
    rintro _ ⟨y, hyS, rfl⟩
    exact hmax y hyS

/-- Membership characterization for `exposedSet` on a nonempty compact set. -/
theorem mem_exposedSet_iff {S : Set E} (hS : IsCompact S) (hSne : S.Nonempty) {u x : E} :
    x ∈ exposedSet S u ↔ x ∈ S ∧ ∀ y ∈ S, ⟪y, u⟫ ≤ ⟪x, u⟫ := by
  rw [exposedSet_eq_supportFaceSet hS hSne u, Convex.mem_supportFaceSet_iff]

/-- The exposed set of a nonempty compact set is nonempty. -/
theorem exposedSet_nonempty {S : Set E} (hS : IsCompact S) (hSne : S.Nonempty) (u : E) :
    (exposedSet S u).Nonempty := by
  rw [exposedSet_eq_supportFaceSet hS hSne u]
  exact Convex.supportFaceSet_nonempty hS hSne u

/-- The exposed set of a nonempty compact set is compact. -/
theorem isCompact_exposedSet {S : Set E} (hS : IsCompact S) (hSne : S.Nonempty) (u : E) :
    IsCompact (exposedSet S u) := by
  rw [exposedSet_eq_supportFaceSet hS hSne u]
  exact Convex.isCompact_supportFaceSet hS u

/-- The exposed set of a nonempty compact convex set is convex. -/
theorem convex_exposedSet {S : Set E} (hS : IsCompact S) (hSne : S.Nonempty)
    (hSconv : Convex ℝ S) (u : E) :
    Convex ℝ (exposedSet S u) := by
  rw [exposedSet_eq_supportFaceSet hS hSne u]
  exact Convex.convex_supportFaceSet hSconv u

/-- Minkowski additivity of exposed sets for nonempty compact sets. -/
theorem exposedSet_add {K L : Set E} (hK : IsCompact K) (hKne : K.Nonempty)
    (hL : IsCompact L) (hLne : L.Nonempty) (u : E) :
    exposedSet (K + L) u = exposedSet K u + exposedSet L u := by
  rw [exposedSet_eq_supportFaceSet (hK.add hL) (hKne.add hLne) u,
    exposedSet_eq_supportFaceSet hK hKne u,
    exposedSet_eq_supportFaceSet hL hLne u]
  exact Convex.supportFaceSet_add hK hKne hL hLne u

/-- Positive scaling of a nonempty compact set commutes with taking exposed sets. -/
theorem exposedSet_smul_pos {S : Set E} (hS : IsCompact S) (hSne : S.Nonempty)
    (u : E) {r : ℝ} (hr : 0 < r) :
    exposedSet (r • S) u = r • exposedSet S u := by
  rw [exposedSet_eq_supportFaceSet (hS.smul r) (hSne.smul_set) u,
    exposedSet_eq_supportFaceSet hS hSne u]
  exact Convex.supportFaceSet_smul_pos S u hr

/-- Translation of a nonempty compact set commutes with taking exposed sets. -/
theorem exposedSet_vadd {S : Set E} (hS : IsCompact S) (hSne : S.Nonempty) (v u : E) :
    exposedSet (v +ᵥ S) u = v +ᵥ exposedSet S u := by
  rw [exposedSet_eq_supportFaceSet (hS.vadd v) (hSne.vadd_set) u,
    exposedSet_eq_supportFaceSet hS hSne u]
  exact Convex.supportFaceSet_vadd S v u

/-- Scaling the direction by a positive scalar leaves the exposed set unchanged. -/
theorem exposedSet_smul_dir_pos {S : Set E} (hS : IsCompact S) (hSne : S.Nonempty)
    (u : E) {r : ℝ} (hr : 0 < r) :
    exposedSet S (r • u) = exposedSet S u := by
  rw [exposedSet_eq_supportFaceSet hS hSne (r • u),
    exposedSet_eq_supportFaceSet hS hSne u]
  exact Convex.supportFaceSet_smul_dir_of_pos S u hr

/-- For a nonempty compact set `A` in a finite-dimensional real inner product space,
`A_u = A ∩ (conv A)_u`. -/
theorem exposedSet_eq_inter_convexHull [FiniteDimensional ℝ E] {A : Set E}
    (hA : IsCompact A) (hAne : A.Nonempty) (u : E) :
    exposedSet A u = A ∩ exposedSet (convexHull ℝ A) u := by
  have hcA : IsCompact (convexHull ℝ A) := IsCompact.convexHull hA
  have hcAne : (convexHull ℝ A).Nonempty := hAne.convexHull
  rw [exposedSet_eq_supportFaceSet hA hAne u, exposedSet_eq_supportFaceSet hcA hcAne u]
  ext x
  simp only [Convex.mem_supportFaceSet_iff, mem_inter_iff]
  refine ⟨fun ⟨hxA, hmax⟩ ↦ ⟨hxA, subset_convexHull ℝ A hxA, fun y hy ↦ ?_⟩,
    fun ⟨hxA, _, hmax⟩ ↦ ⟨hxA, fun y hy ↦ hmax y (subset_convexHull ℝ A hy)⟩⟩
  have hsub : convexHull ℝ A ⊆ {z : E | ⟪z, u⟫ ≤ ⟪x, u⟫} := by
    refine convexHull_min (fun a ha ↦ hmax a ha) ?_
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    simp only [mem_ofPred_eq] at hz₁ hz₂ ⊢
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 := mul_le_mul_of_nonneg_left hz₁ ha
    have h2 := mul_le_mul_of_nonneg_left hz₂ hb
    have h3 : a * ⟪x, u⟫ + b * ⟪x, u⟫ = ⟪x, u⟫ := by rw [← add_mul, hab, one_mul]
    linarith
  exact hsub hy

/-- For a nonempty compact set `A` in a finite-dimensional real inner product space,
`conv(A_u) = (conv A)_u`. -/
theorem convexHull_exposedSet [FiniteDimensional ℝ E] {A : Set E}
    (hA : IsCompact A) (hAne : A.Nonempty) (u : E) :
    convexHull ℝ (exposedSet A u) = exposedSet (convexHull ℝ A) u := by
  have hcA : IsCompact (convexHull ℝ A) := IsCompact.convexHull hA
  have hcAne : (convexHull ℝ A).Nonempty := hAne.convexHull
  apply subset_antisymm
  · refine convexHull_min ?_ (convex_exposedSet hcA hcAne (convex_convexHull ℝ A) u)
    rw [exposedSet_eq_inter_convexHull hA hAne u]
    exact inter_subset_right
  · intro x hx
    rw [exposedSet_eq_supportFaceSet hcA hcAne u, Convex.mem_supportFaceSet_iff] at hx
    obtain ⟨hx_hull, hmax⟩ := hx
    rw [mem_convexHull_iff_exists_fintype] at hx_hull
    obtain ⟨ι, _, w, z, hw_nn, hw_sum, hz_mem, rfl⟩ := hx_hull
    have hle : ∀ i : ι, w i * ⟪z i, u⟫ ≤ w i * ⟪∑ j, w j • z j, u⟫ := fun i ↦
      mul_le_mul_of_nonneg_left (hmax (z i) (subset_convexHull ℝ A (hz_mem i))) (hw_nn i)
    have hsum_eq : ∑ i : ι, w i * ⟪z i, u⟫ = ∑ i : ι, w i * ⟪∑ j, w j • z j, u⟫ := by
      rw [← Finset.sum_mul, hw_sum, one_mul, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left]
    have heq_i : ∀ i : ι, w i * ⟪z i, u⟫ = w i * ⟪∑ j, w j • z j, u⟫ := by
      intro i
      by_contra hne
      have hlt : w i * ⟪z i, u⟫ < w i * ⟪∑ j, w j • z j, u⟫ := lt_of_le_of_ne (hle i) hne
      have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt⟩
      linarith
    have h_in_face : ∀ i : ι, w i ≠ 0 → z i ∈ exposedSet A u := by
      intro i hwi
      rw [mem_exposedSet_iff hA hAne]
      refine ⟨hz_mem i, fun y hyA ↦ ?_⟩
      have hzi : ⟪z i, u⟫ = ⟪∑ j, w j • z j, u⟫ := mul_left_cancel₀ hwi (heq_i i)
      rw [hzi]
      exact hmax y (subset_convexHull ℝ A hyA)
    set s : Finset ι := Finset.univ.filter (fun i ↦ w i ≠ 0)
    have hs_sum : ∑ i ∈ s, w i = 1 := by
      rw [← hw_sum]
      refine Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ ?_
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      exact hi
    have hs_comb : ∑ i ∈ s, w i • z i = ∑ i, w i • z i := by
      refine Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ ?_
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [hi]
    rw [← hs_comb]
    exact (convex_convexHull ℝ (exposedSet A u)).sum_mem
      (fun i _ ↦ hw_nn i) hs_sum fun i hi ↦
        subset_convexHull ℝ (exposedSet A u)
          (h_in_face i (Finset.mem_filter.mp hi).2)

/-- The supremum $\Lambda^{(K)}(A) := \sup_{u \in \mathbb{S}^{n-1}} c^{(K_u)}(A_u)$. -/
noncomputable def faceConvexificationSup (n : ℕ) (K A : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    convexificationIndex (exposedSet K u.1) (exposedSet A u.1)

/-- Definitional unfolding of `faceConvexificationSup`. -/
theorem faceConvexificationSup_def (n : ℕ) (K A : Set (EuclideanSpace ℝ (Fin n))) :
    faceConvexificationSup n K A =
      ⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        convexificationIndex (exposedSet K u.1) (exposedSet A u.1) := by
  unfold faceConvexificationSup
  rfl

/-- Translating a nonempty compact set `K` preserves `Λ^{(K)}(A)`. -/
theorem faceConvexificationSup_vadd_left {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hKne : K.Nonempty) (v : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    faceConvexificationSup n (v +ᵥ K) A = faceConvexificationSup n K A := by
  simp only [faceConvexificationSup_def, exposedSet_vadd hK hKne v,
    convexificationIndex_vadd_left]

end ExposedSets

/-! ### 3. Orthogonal j-frames and iterated exposed sets -/

section IteratedExposed

/-- The collection $O_j$ of orthonormal $j$-frames in $\mathbb{R}^n$: $j$-tuples of unit vectors
that are pairwise orthogonal. -/
@[expose] def OrthoFrame (n j : ℕ) : Type :=
  {u : Fin j → EuclideanSpace ℝ (Fin n) //
    (∀ i : Fin j, u i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
    ∀ i₁ i₂ : Fin j, i₁ ≠ i₂ → ⟪u i₁, u i₂⟫ = 0}

/-- Iterated exposed set $S_{(u_1, \dots, u_j)}$ defined recursively from left to right. -/
noncomputable def iteratedExposedSet {n : ℕ} :
    ∀ {j : ℕ}, Set (EuclideanSpace ℝ (Fin n)) →
      (Fin j → EuclideanSpace ℝ (Fin n)) → Set (EuclideanSpace ℝ (Fin n))
  | 0, S, _ => S
  | j + 1, S, u => exposedSet (iteratedExposedSet S (Fin.init u)) (u (Fin.last j))

@[simp]
theorem iteratedExposedSet_zero {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin 0 → EuclideanSpace ℝ (Fin n)) :
    iteratedExposedSet S u = S := by
  simp only [iteratedExposedSet]

theorem iteratedExposedSet_succ {n j : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin (j + 1) → EuclideanSpace ℝ (Fin n)) :
    iteratedExposedSet S u = exposedSet (iteratedExposedSet S (Fin.init u)) (u (Fin.last j)) := by
  simp only [iteratedExposedSet]

theorem iteratedExposedSet_one {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (u : Fin 1 → EuclideanSpace ℝ (Fin n)) :
    iteratedExposedSet S u = exposedSet S (u 0) := by
  rw [iteratedExposedSet_succ, iteratedExposedSet_zero]
  rfl

/-- Every iterated exposed set is contained in the original set. -/
theorem iteratedExposedSet_subset {n : ℕ} :
    ∀ {j : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (u : Fin j → EuclideanSpace ℝ (Fin n)),
      iteratedExposedSet S u ⊆ S
  | 0, _, _ => Subset.rfl
  | _ + 1, S, u =>
      (exposedSet_subset _ _).trans (iteratedExposedSet_subset S (Fin.init u))

/-- Iterated exposed sets of a nonempty compact set are nonempty and compact. -/
theorem iteratedExposedSet_props {n : ℕ} :
    ∀ {j : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))},
      IsCompact S → S.Nonempty → ∀ (u : Fin j → EuclideanSpace ℝ (Fin n)),
        IsCompact (iteratedExposedSet S u) ∧ (iteratedExposedSet S u).Nonempty
  | 0, _, hS, hSne, _ => ⟨hS, hSne⟩
  | _ + 1, _, hS, hSne, u => by
      obtain ⟨hcomp, hne⟩ := iteratedExposedSet_props hS hSne (Fin.init u)
      exact ⟨isCompact_exposedSet hcomp hne _, exposedSet_nonempty hcomp hne _⟩

theorem isCompact_iteratedExposedSet {n j : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsCompact S) (hSne : S.Nonempty) (u : Fin j → EuclideanSpace ℝ (Fin n)) :
    IsCompact (iteratedExposedSet S u) :=
  (iteratedExposedSet_props hS hSne u).1

theorem iteratedExposedSet_nonempty {n j : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsCompact S) (hSne : S.Nonempty) (u : Fin j → EuclideanSpace ℝ (Fin n)) :
    (iteratedExposedSet S u).Nonempty :=
  (iteratedExposedSet_props hS hSne u).2

theorem convex_iteratedExposedSet {n : ℕ} :
    ∀ {j : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))},
      IsCompact S → S.Nonempty → Convex ℝ S →
        ∀ (u : Fin j → EuclideanSpace ℝ (Fin n)), Convex ℝ (iteratedExposedSet S u)
  | 0, _, _, _, hSconv, _ => hSconv
  | _ + 1, _, hS, hSne, hSconv, u =>
      convex_exposedSet
        (isCompact_iteratedExposedSet hS hSne (Fin.init u))
        (iteratedExposedSet_nonempty hS hSne (Fin.init u))
        (convex_iteratedExposedSet hS hSne hSconv (Fin.init u))
        (u (Fin.last _))

/-- Identity (6) first part: `conv(A_u) = (conv A)_u` for any iterated direction tuple `u`. -/
theorem convexHull_iteratedExposedSet {n : ℕ} :
    ∀ {j : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))},
      IsCompact A → A.Nonempty → ∀ (u : Fin j → EuclideanSpace ℝ (Fin n)),
        convexHull ℝ (iteratedExposedSet A u) = iteratedExposedSet (convexHull ℝ A) u
  | 0, _, _, _, _ => rfl
  | _ + 1, A, hA, hAne, u => by
      rw [iteratedExposedSet_succ, iteratedExposedSet_succ,
        convexHull_exposedSet
          (isCompact_iteratedExposedSet hA hAne (Fin.init u))
          (iteratedExposedSet_nonempty hA hAne (Fin.init u)),
        convexHull_iteratedExposedSet hA hAne (Fin.init u)]

/-- Identity (6) second part: `A_u = A ∩ (conv A)_u` for any iterated direction tuple `u`. -/
theorem iteratedExposedSet_eq_inter_convexHull {n : ℕ} :
    ∀ {j : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))},
      IsCompact A → A.Nonempty → ∀ (u : Fin j → EuclideanSpace ℝ (Fin n)),
        iteratedExposedSet A u = A ∩ iteratedExposedSet (convexHull ℝ A) u
  | 0, A, _, _, _ => (inter_eq_left.mpr (subset_convexHull ℝ A)).symm
  | _ + 1, A, hA, hAne, u => by
      rw [iteratedExposedSet_succ, iteratedExposedSet_succ,
        exposedSet_eq_inter_convexHull
          (isCompact_iteratedExposedSet hA hAne (Fin.init u))
          (iteratedExposedSet_nonempty hA hAne (Fin.init u)),
        convexHull_iteratedExposedSet hA hAne (Fin.init u),
        iteratedExposedSet_eq_inter_convexHull hA hAne (Fin.init u)]
      ext x
      simp only [mem_inter_iff]
      exact ⟨fun ⟨⟨hxA, _⟩, h2⟩ ↦ ⟨hxA, h2⟩,
        fun ⟨hxA, h2⟩ ↦ ⟨⟨hxA, exposedSet_subset _ _ h2⟩, h2⟩⟩

end IteratedExposed

/-! ### 4. Relative centroid, centered translate, and regularity predicates -/

section RelativeCentroid

/-- The relative centroid $g(G) := \frac{1}{|G|_k} \int_G x \, dx$ ($k = \dim G$) of a subset
`G` in a finite-dimensional real inner product space, computed via an orthonormal basis of
`vectorSpan ℝ G` and shifted by the unique normal offset of `G`. -/
noncomputable def relativeCentroid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (G : Set E) : E := by
  classical
  exact if hG : G.Nonempty then
    let F := vectorSpan ℝ G
    let b := stdOrthonormalBasis ℝ F
    let p₀ : E := hG.some - (F.subtypeL (F.orthogonalProjectionOnto hG.some))
    p₀ + F.subtypeL (b.repr.symm (Convex.centroid (b.repr '' (F.orthogonalProjectionOnto '' G))))
  else
    0

/-- The centered translate $G^* := G - g(G)$ whose relative centroid is `0`. -/
noncomputable def centeredSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (G : Set E) : Set E :=
  (-relativeCentroid G) +ᵥ G

/-- Definitional unfolding of `centeredSet`. -/
theorem centeredSet_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (G : Set E) :
    centeredSet G = (-relativeCentroid G) +ᵥ G := by
  unfold centeredSet
  rfl

private lemma vsub_mem_vectorSpan {E : Type*} [AddCommGroup E] [Module ℝ E]
    {G : Set E} {x y : E} (hx : x ∈ G) (hy : y ∈ G) :
    x - y ∈ vectorSpan ℝ G := by
  rw [vectorSpan_def]
  exact Submodule.subset_span (vsub_mem_vsub hx hy)

private lemma sub_eq_sub_iff_add_comm {M : Type*} [AddCommGroup M] {a b c d : M} :
    a - b = c - d ↔ a + d = c + b := by
  constructor
  · intro h
    have h0 : a - b - (c - d) = 0 := sub_eq_zero.mpr h
    have hid : a + d - (c + b) = a - b - (c - d) := by abel
    exact sub_eq_zero.mp (hid.trans h0)
  · intro h
    have h0 : a + d - (c + b) = 0 := sub_eq_zero.mpr h
    have hid : a - b - (c - d) = a + d - (c + b) := by abel
    exact sub_eq_zero.mp (hid.trans h0)

private lemma orthogonalProjection_sub_eq_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : Set E} {x y : E}
    (hx : x ∈ G) (hy : y ∈ G) :
    x - (vectorSpan ℝ G).subtypeL ((vectorSpan ℝ G).orthogonalProjectionOnto x) =
      y - (vectorSpan ℝ G).subtypeL ((vectorSpan ℝ G).orthogonalProjectionOnto y) := by
  set F := vectorSpan ℝ G
  have hxy : x - y ∈ F := vsub_mem_vectorSpan hx hy
  have hproj : F.orthogonalProjectionOnto (x - y) = ⟨x - y, hxy⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x - y, hxy⟩
  have hsub : (F.orthogonalProjectionOnto x : E) - (F.orthogonalProjectionOnto y : E) = x - y := by
    have h1 : F.orthogonalProjectionOnto x - F.orthogonalProjectionOnto y = ⟨x - y, hxy⟩ := by
      rw [← map_sub]
      exact hproj
    exact congr_arg Subtype.val h1
  simp only [Submodule.subtypeL_apply]
  exact sub_eq_sub_iff_add_comm.mpr
    ((sub_eq_sub_iff_add_comm.mp hsub).symm.trans (add_comm _ _))

/-- For any basepoint `x₀ ∈ G`, `relativeCentroid G` differs from `x₀` by the pulled-back
centroid of `G` in `vectorSpan ℝ G`. -/
theorem relativeCentroid_eq_add_centroid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Set E} {x₀ : E} (hx₀ : x₀ ∈ G) :
    relativeCentroid G =
      x₀ + (vectorSpan ℝ G).subtypeL
        ((stdOrthonormalBasis ℝ (vectorSpan ℝ G)).repr.symm
          (Convex.centroid ((stdOrthonormalBasis ℝ (vectorSpan ℝ G)).repr ''
            ((vectorSpan ℝ G).orthogonalProjectionOnto '' G))) -
          (vectorSpan ℝ G).orthogonalProjectionOnto x₀) := by
  have hne : G.Nonempty := ⟨x₀, hx₀⟩
  have hdef : relativeCentroid G =
      (hne.some - ((vectorSpan ℝ G).subtypeL
        ((vectorSpan ℝ G).orthogonalProjectionOnto hne.some))) +
      (vectorSpan ℝ G).subtypeL
        ((stdOrthonormalBasis ℝ (vectorSpan ℝ G)).repr.symm
          (Convex.centroid ((stdOrthonormalBasis ℝ (vectorSpan ℝ G)).repr ''
            ((vectorSpan ℝ G).orthogonalProjectionOnto '' G)))) := by
    unfold relativeCentroid
    split_ifs
    rfl
  rw [hdef, orthogonalProjection_sub_eq_of_mem hne.some_mem hx₀, map_sub]
  simp only [Submodule.subtypeL_apply]
  abel

private lemma affineSpan_orthogonalProjection_image_eq_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : Set E} {x₀ : E} (hx₀ : x₀ ∈ G) :
    affineSpan ℝ ((vectorSpan ℝ G).orthogonalProjectionOnto '' G) = ⊤ := by
  set F := vectorSpan ℝ G
  let projG : Set F := F.orthogonalProjectionOnto '' G
  rw [eq_top_iff]
  rintro w -
  have hw : (w : E) ∈ vectorSpan ℝ G := w.2
  rw [vectorSpan_def, Submodule.mem_span_set] at hw
  obtain ⟨c, hc_supp, hcw⟩ := hw
  have hdir_top : (affineSpan ℝ projG).direction = ⊤ := by
    rw [eq_top_iff]
    rintro u -
    have hu : (u : E) ∈ vectorSpan ℝ G := u.2
    rw [vectorSpan_def, Submodule.mem_span_set] at hu
    obtain ⟨c, hc_supp, hcu⟩ := hu
    have hcomb : (c.sum fun mi r ↦ r • mi) =
        ∑ i ∈ c.support, c i • ((F.orthogonalProjectionOnto (x₀ + i) : E) -
          (F.orthogonalProjectionOnto x₀ : E)) := by
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_mem : i ∈ G -ᵥ G := hc_supp hi
      rw [Set.mem_vsub] at hi_mem
      obtain ⟨a, ha, b, hb, rfl⟩ := hi_mem
      have hab : a -ᵥ b ∈ F := vsub_mem_vectorSpan ha hb
      have h1 : (F.orthogonalProjectionOnto (x₀ + (a -ᵥ b)) : E) -
          (F.orthogonalProjectionOnto x₀ : E) = a -ᵥ b := by
        rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨a -ᵥ b, hab⟩]
        simp
      rw [h1]
    have hu_eq : u = ∑ i ∈ c.support, c i • (F.orthogonalProjectionOnto (x₀ + i) -
        F.orthogonalProjectionOnto x₀) := by
      ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_sub]
      rw [← hcomb, hcu]
    rw [hu_eq, direction_affineSpan, vectorSpan_def]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
    have hi_mem : i ∈ G -ᵥ G := hc_supp hi
    rw [Set.mem_vsub] at hi_mem
    obtain ⟨a, ha, b, hb, rfl⟩ := hi_mem
    have heq_ab : F.orthogonalProjectionOnto (x₀ + (a -ᵥ b)) - F.orthogonalProjectionOnto x₀ =
        F.orthogonalProjectionOnto a -ᵥ F.orthogonalProjectionOnto b := by
      ext
      have h1 : (F.orthogonalProjectionOnto (x₀ + (a -ᵥ b)) : E) -
          (F.orthogonalProjectionOnto x₀ : E) = a - b := by
        rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
          ⟨a -ᵥ b, vsub_mem_vectorSpan ha hb⟩]
        simp
      have h2 := orthogonalProjection_sub_eq_of_mem ha hb
      simp only [Submodule.subtypeL_apply] at h2
      change (F.orthogonalProjectionOnto (x₀ + (a -ᵥ b)) : E) -
        (F.orthogonalProjectionOnto x₀ : E) =
        (F.orthogonalProjectionOnto a : E) - (F.orthogonalProjectionOnto b : E)
      rw [h1]
      exact sub_eq_sub_iff_add_comm.mpr
        ((sub_eq_sub_iff_add_comm.mp h2).trans (add_comm _ _))
    rw [heq_ab]
    exact Submodule.subset_span (vsub_mem_vsub
      (show F.orthogonalProjectionOnto a ∈ projG from ⟨a, ha, rfl⟩)
      (show F.orthogonalProjectionOnto b ∈ projG from ⟨b, hb, rfl⟩))
  have hbase : F.orthogonalProjectionOnto x₀ ∈ affineSpan ℝ projG :=
    subset_affineSpan ℝ projG (show F.orthogonalProjectionOnto x₀ ∈ projG from ⟨x₀, hx₀, rfl⟩)
  have hmem_dir : w -ᵥ F.orthogonalProjectionOnto x₀ ∈ (affineSpan ℝ projG).direction := by
    rw [hdir_top]
    trivial
  simpa using AffineSubspace.vadd_mem_of_mem_direction hmem_dir hbase

/-- The relative centroid of a nonempty compact convex set lies in its relative interior. -/
theorem relativeCentroid_mem_intrinsicInterior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : Set E}
    (hG_comp : IsCompact G) (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G) :
    relativeCentroid G ∈ intrinsicInterior ℝ G := by
  obtain ⟨x₀, hx₀⟩ := hG_ne
  set F := vectorSpan ℝ G
  let b := stdOrthonormalBasis ℝ F
  let projG : Set F := F.orthogonalProjectionOnto '' G
  let coordG : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) := b.repr '' projG
  have hproj_comp : IsCompact projG := hG_comp.image F.orthogonalProjectionOnto.continuous
  have hproj_conv : Convex ℝ projG := hG_conv.linear_image F.orthogonalProjectionOnto.toLinearMap
  have hcoord_comp : IsCompact coordG := hproj_comp.image b.repr.continuous
  have hcoord_conv : Convex ℝ coordG := hproj_conv.linear_image b.repr.toLinearMap
  have hcoord_span : affineSpan ℝ coordG = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    have hmem_span : b.repr.symm z ∈ affineSpan ℝ projG := by
      rw [affineSpan_orthogonalProjection_image_eq_top hx₀]
      trivial
    have hmap := AffineSubspace.map_span b.repr.toAffineEquiv.toAffineMap projG
    have hz_in : b.repr (b.repr.symm z) ∈
        (affineSpan ℝ projG).map b.repr.toAffineEquiv.toAffineMap :=
      AffineSubspace.mem_map.mpr ⟨b.repr.symm z, hmem_span, rfl⟩
    rw [b.repr.apply_symm_apply, hmap] at hz_in
    exact hz_in
  have hcoord_int : (_root_.interior coordG).Nonempty :=
    (hcoord_conv.interior_nonempty_iff_affineSpan_eq_top).mpr hcoord_span
  have hcent_int : Convex.centroid coordG ∈ _root_.interior coordG :=
    Convex.centroid_mem_interior hcoord_conv hcoord_comp hcoord_int
  have hcent_F_int : b.repr.symm (Convex.centroid coordG) ∈ _root_.interior projG := by
    have hpre : b.repr ⁻¹' _root_.interior coordG ⊆ _root_.interior projG := by
      refine interior_maximal ?_ (isOpen_interior.preimage b.repr.continuous)
      intro y hy
      obtain ⟨w, hwG, hwy⟩ := interior_subset hy
      have hy_eq : b.repr y = b.repr w := hwy.symm
      exact b.repr.injective hy_eq ▸ hwG
    exact hpre (by simpa [b.repr.apply_symm_apply] using hcent_int)
  have hcent_aff : relativeCentroid G ∈ affineSpan ℝ G := by
    let y : vectorSpan ℝ G :=
      (stdOrthonormalBasis ℝ (vectorSpan ℝ G)).repr.symm
        (Convex.centroid ((stdOrthonormalBasis ℝ (vectorSpan ℝ G)).repr ''
          ((vectorSpan ℝ G).orthogonalProjectionOnto '' G))) -
        (vectorSpan ℝ G).orthogonalProjectionOnto x₀
    let v : E := (vectorSpan ℝ G).subtypeL y
    have hdir : v ∈ (affineSpan ℝ G).direction := by
      rw [direction_affineSpan]
      exact y.2
    have hv : v + x₀ ∈ affineSpan ℝ G :=
      AffineSubspace.vadd_mem_of_mem_direction (v := v) hdir (subset_affineSpan ℝ G hx₀)
    have hv2 : x₀ + v ∈ affineSpan ℝ G := add_comm x₀ v ▸ hv
    rw [relativeCentroid_eq_add_centroid hx₀]
    exact hv2
  rw [mem_intrinsicInterior]
  refine ⟨⟨relativeCentroid G, hcent_aff⟩, ?_, rfl⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hcent_F_int ⊢
  obtain ⟨ε, hε, hball⟩ := hcent_F_int
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  have hy_sub : (y : E) - x₀ ∈ F := by
    have : (y : E) -ᵥ x₀ ∈ (affineSpan ℝ G).direction :=
      AffineSubspace.vsub_mem_direction y.2 (subset_affineSpan ℝ G hx₀)
    rwa [direction_affineSpan] at this
  let w : F := F.orthogonalProjectionOnto x₀ + ⟨(y : E) - x₀, hy_sub⟩
  have hw_dist : dist w (b.repr.symm (Convex.centroid coordG)) < ε := by
    have hnorm : dist w (b.repr.symm (Convex.centroid coordG)) =
        dist y ⟨relativeCentroid G, hcent_aff⟩ := by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      dsimp only
      rw [relativeCentroid_eq_add_centroid hx₀]
      change ‖(w : E) - (b.repr.symm (Convex.centroid coordG) : E)‖ =
        ‖(y : E) - (x₀ + ((b.repr.symm (Convex.centroid coordG) : E) -
          (F.orthogonalProjectionOnto x₀ : E)))‖
      have hw_coe : (w : E) = (F.orthogonalProjectionOnto x₀ : E) + ((y : E) - x₀) := rfl
      rw [hw_coe]
      congr 1
      abel
    rw [hnorm]
    exact hy
  have hw_mem : w ∈ projG := hball hw_dist
  obtain ⟨z, hzG, hzw⟩ := hw_mem
  have hy_eq_z : (y : E) = z := by
    have h1 := orthogonalProjection_sub_eq_of_mem hzG hx₀
    simp only [Submodule.subtypeL_apply] at h1
    have h2 : (F.orthogonalProjectionOnto z : E) = (w : E) := congr_arg Subtype.val hzw
    have hw_coe : (w : E) = (F.orthogonalProjectionOnto x₀ : E) + ((y : E) - x₀) := rfl
    change z - (F.orthogonalProjectionOnto z : E) = x₀ - (F.orthogonalProjectionOnto x₀ : E) at h1
    rw [h2, hw_coe] at h1
    have h3 := sub_eq_sub_iff_add_comm.mp h1
    have h4 : (y : E) + (F.orthogonalProjectionOnto x₀ : E) =
        z + (F.orthogonalProjectionOnto x₀ : E) := by
      have hid : (y : E) + (F.orthogonalProjectionOnto x₀ : E) =
          x₀ + ((F.orthogonalProjectionOnto x₀ : E) + ((y : E) - x₀)) := by abel
      rw [hid, ← h3]
    exact add_right_cancel h4
  change (y : E) ∈ G
  rw [hy_eq_z]
  exact hzG

/-- The relative centroid of a nonempty compact convex set belongs to the set itself. -/
theorem relativeCentroid_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Set E}
    (hG_comp : IsCompact G) (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G) :
    relativeCentroid G ∈ G :=
  intrinsicInterior_subset (relativeCentroid_mem_intrinsicInterior hG_comp hG_ne hG_conv)

/-- `0` belongs to the relative interior of `G^* = centeredSet G`. -/
theorem zero_mem_intrinsicInterior_centeredSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : Set E}
    (hG_comp : IsCompact G) (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G) :
    (0 : E) ∈ intrinsicInterior ℝ (centeredSet G) := by
  have hmem := relativeCentroid_mem_intrinsicInterior hG_comp hG_ne hG_conv
  let φ := (AffineIsometryEquiv.constVAdd ℝ E (-relativeCentroid G)).toAffineIsometry
  have himg_set : φ '' G = centeredSet G := by
    rw [centeredSet_def]
    ext z
    simp only [φ, AffineIsometryEquiv.coe_toAffineIsometry, mem_image, mem_vadd_set]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨x, hx, hxz⟩, fun ⟨x, hx, hxz⟩ ↦ ⟨x, hx, hxz⟩⟩
  rw [← himg_set, AffineIsometry.intrinsicInterior_image]
  refine ⟨relativeCentroid G, hmem, ?_⟩
  simp [φ, vadd_eq_add]

/-- `0` belongs to `G^* = centeredSet G`. -/
theorem zero_mem_centeredSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Set E}
    (hG_comp : IsCompact G) (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G) :
    (0 : E) ∈ centeredSet G :=
  intrinsicInterior_subset (zero_mem_intrinsicInterior_centeredSet hG_comp hG_ne hG_conv)

private lemma vectorSpan_vadd_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E) (G : Set E) :
    vectorSpan ℝ (v +ᵥ G) = vectorSpan ℝ G := by
  simp only [vectorSpan_def]
  congr 1
  ext z
  simp only [Set.mem_vsub, mem_vadd_set, vadd_eq_add, vsub_eq_sub]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, by abel⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨v + x, ⟨x, hx, rfl⟩, v + y, ⟨y, hy, rfl⟩, by abel⟩

private lemma centroid_vadd_of_isCompact {k : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin k))} (hS : IsCompact S)
    (hint : (_root_.interior S).Nonempty) (a : EuclideanSpace ℝ (Fin k)) :
    Convex.centroid (a +ᵥ S) = a + Convex.centroid S := by
  have hvol_int : 0 < volume (_root_.interior S) := isOpen_interior.measure_pos volume hint
  have hvol_pos : 0 < volume.real S :=
    ENNReal.toReal_pos (hvol_int.trans_le (measure_mono interior_subset)).ne'
      hS.measure_lt_top.ne
  have hint_id : IntegrableOn (fun x : EuclideanSpace ℝ (Fin k) ↦ x) S volume :=
    continuous_id.continuousOn.integrableOn_compact hS
  have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin k) ↦ a) S volume :=
    integrableOn_const hS.measure_lt_top.ne
  have hvol_vadd : volume.real (a +ᵥ S) = volume.real S := by
    simp only [Measure.real, measure_vadd]
  have himg_eq : (fun x : EuclideanSpace ℝ (Fin k) ↦ a + x) '' S = a +ᵥ S := by
    ext z
    simp only [mem_image, mem_vadd_set, vadd_eq_add]
  have hint_eq : ∫ x in a +ᵥ S, x = (volume.real S) • a + ∫ x in S, x := by
    rw [← himg_eq, (measurePreserving_add_left volume a).setIntegral_image_emb
      (measurableEmbedding_addLeft a) (fun x ↦ x) S]
    simp only [integral_add hint_const hint_id, setIntegral_const]
  rw [Convex.centroid_def, Convex.centroid_def, hvol_vadd, hint_eq, smul_add, smul_smul,
    inv_mul_cancel₀ hvol_pos.ne', one_smul]

/-- Translation equivariance of `relativeCentroid`: `g(v +ᵥ G) = v + g(G)`. -/
theorem relativeCentroid_vadd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Set E} (hG_comp : IsCompact G) (hG_ne : G.Nonempty)
    (hG_conv : Convex ℝ G) (v : E) :
    relativeCentroid (v +ᵥ G) = v + relativeCentroid G := by
  obtain ⟨x₀, hx₀⟩ := hG_ne
  have hvx₀ : v + x₀ ∈ v +ᵥ G := ⟨x₀, hx₀, rfl⟩
  have hvspan : vectorSpan ℝ (v +ᵥ G) = vectorSpan ℝ G := vectorSpan_vadd_eq v G
  set F := vectorSpan ℝ G
  let b := stdOrthonormalBasis ℝ F
  let projG : Set F := F.orthogonalProjectionOnto '' G
  let coordG : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) := b.repr '' projG
  have hproj_comp : IsCompact projG := hG_comp.image F.orthogonalProjectionOnto.continuous
  have hproj_conv : Convex ℝ projG := hG_conv.linear_image F.orthogonalProjectionOnto.toLinearMap
  have hcoord_comp : IsCompact coordG := hproj_comp.image b.repr.continuous
  have hcoord_conv : Convex ℝ coordG := hproj_conv.linear_image b.repr.toLinearMap
  have hcoord_span : affineSpan ℝ coordG = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    have hmem_span : b.repr.symm z ∈ affineSpan ℝ projG := by
      rw [affineSpan_orthogonalProjection_image_eq_top hx₀]
      trivial
    have hmap := AffineSubspace.map_span b.repr.toAffineEquiv.toAffineMap projG
    have hz_in : b.repr (b.repr.symm z) ∈
        (affineSpan ℝ projG).map b.repr.toAffineEquiv.toAffineMap :=
      AffineSubspace.mem_map.mpr ⟨b.repr.symm z, hmem_span, rfl⟩
    rw [b.repr.apply_symm_apply, hmap] at hz_in
    exact hz_in
  have hcoord_int : (_root_.interior coordG).Nonempty :=
    (hcoord_conv.interior_nonempty_iff_affineSpan_eq_top).mpr hcoord_span
  have himg_vadd : b.repr '' (F.orthogonalProjectionOnto '' (v +ᵥ G)) =
      b.repr (F.orthogonalProjectionOnto v) +ᵥ coordG := by
    ext w
    simp only [coordG, projG, mem_image, mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨b.repr (F.orthogonalProjectionOnto x),
        ⟨F.orthogonalProjectionOnto x, ⟨x, hx, rfl⟩, rfl⟩,
        by rw [map_add, map_add, add_comm]⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨F.orthogonalProjectionOnto (v + x), ⟨v + x, ⟨x, hx, rfl⟩, rfl⟩,
        by rw [map_add, map_add, add_comm]⟩
  rw [relativeCentroid_eq_add_centroid hvx₀, relativeCentroid_eq_add_centroid hx₀]
  have hcent_eq :
      (vectorSpan ℝ (v +ᵥ G)).subtypeL
        ((stdOrthonormalBasis ℝ (vectorSpan ℝ (v +ᵥ G))).repr.symm
          (Convex.centroid ((stdOrthonormalBasis ℝ (vectorSpan ℝ (v +ᵥ G))).repr ''
            ((vectorSpan ℝ (v +ᵥ G)).orthogonalProjectionOnto '' (v +ᵥ G)))) -
          (vectorSpan ℝ (v +ᵥ G)).orthogonalProjectionOnto (v + x₀)) =
      F.subtypeL (b.repr.symm (Convex.centroid coordG) - F.orthogonalProjectionOnto x₀) := by
    have hgen : ∀ (F' : Submodule ℝ E) (hF' : F' = F),
        F'.subtypeL
          ((stdOrthonormalBasis ℝ F').repr.symm
            (Convex.centroid ((stdOrthonormalBasis ℝ F').repr ''
              (F'.orthogonalProjectionOnto '' (v +ᵥ G)))) -
            F'.orthogonalProjectionOnto (v + x₀)) =
        F.subtypeL (b.repr.symm (Convex.centroid coordG) - F.orthogonalProjectionOnto x₀) := by
      rintro F' rfl
      rw [himg_vadd, centroid_vadd_of_isCompact hcoord_comp hcoord_int
        (b.repr (F.orthogonalProjectionOnto v)), map_add, b.repr.symm_apply_apply, map_add]
      congr 1
      abel
    exact hgen (vectorSpan ℝ (v +ᵥ G)) hvspan
  rw [hcent_eq]
  abel

/-- `centeredSet` is invariant under translation: `(v +ᵥ G)^* = G^*`. -/
theorem centeredSet_vadd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Set E} (hG_comp : IsCompact G) (hG_ne : G.Nonempty)
    (hG_conv : Convex ℝ G) (v : E) :
    centeredSet (v +ᵥ G) = centeredSet G := by
  rw [centeredSet_def, centeredSet_def, relativeCentroid_vadd hG_comp hG_ne hG_conv v,
    neg_add, vadd_vadd]
  congr 1
  abel

/-- If `dim G = 0` (`finrank ℝ (vectorSpan ℝ G) = 0`), then `G^* = {0}`. -/
theorem centeredSet_eq_singleton_zero_of_finrank_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : Set E}
    (hG_comp : IsCompact G) (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G)
    (hdim : Module.finrank ℝ (vectorSpan ℝ G) = 0) :
    centeredSet G = {0} := by
  have hbot : vectorSpan ℝ G = ⊥ := Submodule.finrank_eq_zero.mp hdim
  have hsub : G ⊆ {relativeCentroid G} := by
    intro x hx
    rw [mem_singleton_iff]
    have hx_sub : x - relativeCentroid G ∈ vectorSpan ℝ G :=
      vsub_mem_vectorSpan hx (relativeCentroid_mem hG_comp hG_ne hG_conv)
    rw [hbot, Submodule.mem_bot] at hx_sub
    exact sub_eq_zero.mp hx_sub
  ext y
  simp only [centeredSet_def, mem_vadd_set, vadd_eq_add, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_singleton_iff.mp (hsub hx), neg_add_cancel]
  · rintro rfl
    exact ⟨relativeCentroid G, relativeCentroid_mem hG_comp hG_ne hG_conv, neg_add_cancel _⟩

/-- A convex body has strictly convex boundary if its topological frontier contains no
nondegenerate closed line segment. -/
@[expose] def HasStrictlyConvexBoundary {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (K : Set E) : Prop :=
  ∀ x ∈ frontier K, ∀ y ∈ frontier K, x ≠ y → ¬ segment ℝ x y ⊆ frontier K

/-- Definitional characterization of `HasStrictlyConvexBoundary`. -/
theorem hasStrictlyConvexBoundary_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} :
    HasStrictlyConvexBoundary K ↔
      ∀ x ∈ frontier K, ∀ y ∈ frontier K, x ≠ y → ¬ segment ℝ x y ⊆ frontier K :=
  Iff.rfl

/-- Two sets $K, L \subset \mathbb{R}^n$ are strongly isomorphic if for every direction
$u \in \mathbb{S}^{n-1}$, their exposed faces $K_u$ and $L_u$ have the same affine dimension. -/
@[expose] def IsStronglyIsomorphic (n : ℕ) (K L : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    Module.finrank ℝ (vectorSpan ℝ (exposedSet K u.1)) =
      Module.finrank ℝ (vectorSpan ℝ (exposedSet L u.1))

/-- Definitional characterization of `IsStronglyIsomorphic`. -/
theorem isStronglyIsomorphic_iff {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))} :
    IsStronglyIsomorphic n K L ↔
      ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Module.finrank ℝ (vectorSpan ℝ (exposedSet K u.1)) =
          Module.finrank ℝ (vectorSpan ℝ (exposedSet L u.1)) :=
  Iff.rfl

end RelativeCentroid

end Papers.arxiv_2610_26744
