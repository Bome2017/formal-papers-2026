module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Constructive Notes
   on Locally Convex Spaces", arXiv:2606.12746, https://arxiv.org/abs/2606.12746. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12746.Topology
import Mathlib.Analysis.Real.Cardinality

/-!
# Total Boundedness in Locally Convex Spaces

Formalizes Section 3 of Douglas S. Bridges, *Constructive Notes on Locally Convex Spaces*
(`arXiv:2606.12746`), including `(F, ε)`-approximations, `F`-total boundedness, total
boundedness, `F`-diameter, and all Section 3 propositions, theorems, and corollaries.

## Main declarations

- **Approximations and total boundedness**: `LocallyConvex.IsFApprox`,
  `LocallyConvex.IsFTotallyBounded`, `LocallyConvex.IsLCTotallyBounded`,
  `LocallyConvex.isLCTotallyBounded_iff_totallyBounded`,
  `LocallyConvex.isLCTotallyBounded_unitNormFamily_iff_totallyBounded`,
  `LocallyConvex.IsFBounded`, `LocallyConvex.fDiam`.
- **Bounding, mapping, extrema, and locatedness**: `LocallyConvex.IsFTotallyBounded.isFBounded`
  (Proposition `feb02p1`), `LocallyConvex.IsLCTotallyBounded.image_isUniformlyContinuousOn`
  (Proposition `jan20p2`), `LocallyConvex.IsLCTotallyBounded.image_linearMap` (Corollary `jan22c1`),
  `LocallyConvex.IsLCTotallyBounded.exists_isLUB_isGLB_of_isUniformlyContinuousOn`
  (Corollary `jan20c2`), `LocallyConvex.IsLCTotallyBounded.isLocated` (Proposition `jan22p1`),
  `LocallyConvex.IsLCTotallyBounded.of_subset_isLocatedOn` (Proposition `jan23p1`).
- **Closed `F`-ball approximations, sublevel sets, and hyperplane sections**:
  `LocallyConvex.fBallClosure`, `LocallyConvex.isClosed_fBallClosure`,
  `LocallyConvex.exists_closed_isFTotallyBounded_subset_between` (repaired Proposition `p11`),
  `LocallyConvex.exists_isClosed_isFTotallyBounded_of_isClosed`,
  `LocallyConvex.exists_fin_cover_fDiam_le` (Corollary `c11`),
  `LocallyConvex.countable_complement_isFTotallyBounded_sublevel` (Theorem `t11`),
  `LocallyConvex.countable_complement_isLCTotallyBounded_sublevel` (Corollary `c22`),
  `LocallyConvex.IsLCTotallyBounded.inter_ker` (Proposition `p22`).

## Source correspondence

- `locally_convex_spaces_110626.tex`, Section 3:
  - `(F, ε)`-approximations, `F`-total boundedness, total boundedness (lines 479–498).
  - Proposition `\ref{feb02p1}` (lines 500–527): `LocallyConvex.IsFTotallyBounded.isFBounded`.
  - Proposition `\ref{jan20p2}` (lines 529–545):
    `LocallyConvex.IsLCTotallyBounded.image_isUniformlyContinuousOn` (with `f(S)` in place of
    `f(X)`).
  - Corollary `\ref{jan22c1}` (lines 547–558): `LocallyConvex.IsLCTotallyBounded.image_linearMap`.
  - Corollary `\ref{jan20c2}` (lines 560–570):
    `LocallyConvex.IsLCTotallyBounded.exists_isLUB_isGLB_of_isUniformlyContinuousOn`.
  - Proposition `\ref{jan22p1}` (lines 572–579): `LocallyConvex.IsLCTotallyBounded.isLocated`.
  - Proposition `\ref{jan23p1}` (lines 581–605):
    `LocallyConvex.IsLCTotallyBounded.of_subset_isLocatedOn`.
  - Diameter `\mathsf{diam}^F(K)` (lines 615–620): `LocallyConvex.fDiam`.
  - Proposition `\ref{p11}` (lines 638–733):
    `LocallyConvex.exists_closed_isFTotallyBounded_subset_between` (sharp repair: closed in `S`;
    closed in `X` when `IsClosed S`).
  - Corollary `\ref{c11}` (lines 735–770): `LocallyConvex.exists_fin_cover_fDiam_le`.
  - Theorem `\ref{t11}` (lines 772–818):
    `LocallyConvex.countable_complement_isFTotallyBounded_sublevel`.
  - Corollary `\ref{c22}` (lines 820–842):
    `LocallyConvex.countable_complement_isLCTotallyBounded_sublevel`.
  - Proposition `\ref{p22}` (lines 859–929): `LocallyConvex.IsLCTotallyBounded.inter_ker`.

## Formalization notes

- Proposition `\ref{jan20p2}` (line 532) writes `f(X)` instead of `f(S)` in the statement.
- Proposition `\ref{p11}` (lines 642, 691) asserts that `K ⊆ S` is closed in `X` without
  assuming `S` is closed in `X`, and in the proof takes the `τ_X`-closure of `⋃ S_n` rather than
  the `F`-ball closure inside `S`. The repaired theorems here produce `K` closed in `S` (and
  closed in `X` when `IsClosed S`).
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped Pointwise Uniformity

namespace Papers.arxiv_2606_12746.LocallyConvex

section TotalBoundedDefs

variable {𝕜 X ι : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
variable (p : SeminormFamily 𝕜 X ι)

/-- `T` is an `(F, ε)`-approximation to `S` if `T ⊆ S` and every `x ∈ S` satisfies
`∑ i ∈ F, p i (x - y) < ε` for some `y ∈ T`. -/
def IsFApprox (F : Finset ι) (ε : ℝ) (S T : Set X) : Prop :=
  T ⊆ S ∧ ∀ x ∈ S, ∃ y ∈ T, ∑ i ∈ F, p i (x - y) < ε

/-- Definitional unfolding of `LocallyConvex.IsFApprox`. -/
theorem isFApprox_def (F : Finset ι) (ε : ℝ) (S T : Set X) :
    IsFApprox p F ε S T = (T ⊆ S ∧ ∀ x ∈ S, ∃ y ∈ T, ∑ i ∈ F, p i (x - y) < ε) := rfl

/-- Characterization of `LocallyConvex.IsFApprox`. -/
@[simp, grind =]
theorem isFApprox_iff (F : Finset ι) (ε : ℝ) (S T : Set X) :
    IsFApprox p F ε S T ↔ T ⊆ S ∧ ∀ x ∈ S, ∃ y ∈ T, ∑ i ∈ F, p i (x - y) < ε := Iff.rfl

/-- `S` is `F`-totally bounded if for every `ε > 0` there is a nonempty finite
`(F, ε)`-approximation `T ⊆ S`. -/
def IsFTotallyBounded (F : Finset ι) (S : Set X) : Prop :=
  ∀ ε > (0 : ℝ), ∃ T : Finset X, T.Nonempty ∧ IsFApprox p F ε S (T : Set X)

/-- Definitional unfolding of `LocallyConvex.IsFTotallyBounded`. -/
theorem isFTotallyBounded_def (F : Finset ι) (S : Set X) :
    IsFTotallyBounded p F S =
      ∀ ε > (0 : ℝ), ∃ T : Finset X, T.Nonempty ∧ IsFApprox p F ε S (T : Set X) := rfl

/-- Characterization of `LocallyConvex.IsFTotallyBounded`. -/
@[simp, grind =]
theorem isFTotallyBounded_iff (F : Finset ι) (S : Set X) :
    IsFTotallyBounded p F S ↔
      ∀ ε > (0 : ℝ), ∃ T : Finset X, T.Nonempty ∧ (T : Set X) ⊆ S ∧
        ∀ x ∈ S, ∃ y ∈ T, ∑ i ∈ F, p i (x - y) < ε :=
  Iff.rfl

/-- `S` is totally bounded in `(X, p)` if it is `F`-totally bounded for every nonempty finite
`F ⊆ ι`. -/
def IsLCTotallyBounded (S : Set X) : Prop :=
  ∀ F : Finset ι, F.Nonempty → IsFTotallyBounded p F S

/-- Definitional unfolding of `LocallyConvex.IsLCTotallyBounded`. -/
theorem isLCTotallyBounded_def (S : Set X) :
    IsLCTotallyBounded p S = ∀ F : Finset ι, F.Nonempty → IsFTotallyBounded p F S := rfl

/-- Characterization of `LocallyConvex.IsLCTotallyBounded`. -/
@[simp, grind =]
theorem isLCTotallyBounded_iff (S : Set X) :
    IsLCTotallyBounded p S ↔ ∀ F : Finset ι, F.Nonempty → IsFTotallyBounded p F S := Iff.rfl

/-- Every `F`-totally bounded set is nonempty. -/
theorem IsFTotallyBounded.nonempty {p : SeminormFamily 𝕜 X ι} {F : Finset ι} {S : Set X}
    (hS : IsFTotallyBounded p F S) : S.Nonempty := by
  obtain ⟨T, hT, hTS, _⟩ := hS 1 one_pos
  exact hT.to_set.mono hTS

/-- `S` is `F`-bounded if `∃ c > 0, ∀ x ∈ S, ∑ i ∈ F, p i x ≤ c`. -/
def IsFBounded (F : Finset ι) (S : Set X) : Prop :=
  ∃ c > (0 : ℝ), ∀ x ∈ S, ∑ i ∈ F, p i x ≤ c

/-- Definitional unfolding of `LocallyConvex.IsFBounded`. -/
theorem isFBounded_def (F : Finset ι) (S : Set X) :
    IsFBounded p F S = ∃ c > (0 : ℝ), ∀ x ∈ S, ∑ i ∈ F, p i x ≤ c := rfl

/-- Characterization of `LocallyConvex.IsFBounded`. -/
@[simp, grind =]
theorem isFBounded_iff (F : Finset ι) (S : Set X) :
    IsFBounded p F S ↔ ∃ c > (0 : ℝ), ∀ x ∈ S, ∑ i ∈ F, p i x ≤ c := Iff.rfl

/-- The `F`-diameter `sup { ∑ i ∈ F, p i (x - y) | x, y ∈ K }` of `K`. -/
noncomputable def fDiam (F : Finset ι) (K : Set X) : ℝ :=
  sSup ((fun xy : X × X ↦ ∑ i ∈ F, p i (xy.1 - xy.2)) '' (K ×ˢ K))

/-- Definitional unfolding of `LocallyConvex.fDiam`. -/
theorem fDiam_def (F : Finset ι) (K : Set X) :
    fDiam p F K = sSup ((fun xy : X × X ↦ ∑ i ∈ F, p i (xy.1 - xy.2)) '' (K ×ˢ K)) := rfl

/-- The `F`-diameter `fDiam p F K` is always nonnegative. -/
theorem fDiam_nonneg (F : Finset ι) (K : Set X) : 0 ≤ fDiam p F K := by
  rw [fDiam_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _

end TotalBoundedDefs

section UniformEquivalence

private lemma uniformity_hasBasis_openFBall {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] [Nonempty ι]
    {p : SeminormFamily 𝕜 X ι} (hp : WithSeminorms p) :
    (𝓤 X).HasBasis (fun sr : Finset ι × ℝ ↦ sr.1.Nonempty ∧ 0 < sr.2)
      (fun sr ↦ (fun xy : X × X ↦ xy.2 - xy.1) ⁻¹' openFBall p sr.1 0 sr.2) := by
  have h0 : (𝓝 (0 : X)).HasBasis (fun sr : Finset ι × ℝ ↦ sr.1.Nonempty ∧ 0 < sr.2)
      (fun sr ↦ openFBall p sr.1 0 sr.2) := by
    refine ⟨fun U ↦ ?_⟩
    rw [mem_nhds_iff_openFBall hp 0 U]
    exact ⟨fun ⟨F, hF, r, hr, h⟩ ↦ ⟨⟨F, r⟩, ⟨hF, hr⟩, h⟩,
      fun ⟨⟨F, r⟩, ⟨hF, hr⟩, h⟩ ↦ ⟨F, hF, r, hr, h⟩⟩
  rw [uniformity_eq_comap_nhds_zero X]
  exact h0.comap (fun xy : X × X ↦ xy.2 - xy.1)

/-- A nonempty subset `S ⊆ X` is totally bounded in the `F`-ball sense if and only if it is
totally bounded in the uniform topology induced by `p`. -/
theorem isLCTotallyBounded_iff_totallyBounded {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [IsUniformAddGroup X] [Nonempty ι]
    {p : SeminormFamily 𝕜 X ι} (hp : WithSeminorms p) {S : Set X} (hS : S.Nonempty) :
    IsLCTotallyBounded p S ↔ TotallyBounded S := by
  classical
  have hbas := uniformity_hasBasis_openFBall hp
  rw [totallyBounded_iff_subset]
  refine ⟨fun h d hd ↦ ?_, fun h F hF ε hε ↦ ?_⟩
  · obtain ⟨⟨F, ε⟩, ⟨hF, hε⟩, hsub⟩ := hbas.mem_iff.mp hd
    obtain ⟨T, _, hTS, happrox⟩ := h F hF ε hε
    refine ⟨(T : Set X), hTS, T.finite_toSet, fun x hx ↦ ?_⟩
    obtain ⟨y, hyT, hxy⟩ := happrox x hx
    refine Set.mem_iUnion₂.mpr ⟨y, hyT, ?_⟩
    exact hsub (by simpa [mem_openFBall_iff, sub_zero, map_sub_rev] using hxy)
  · obtain ⟨t, hts, htfin, htcov⟩ := h _ (hbas.mem_of_mem (i := (F, ε)) ⟨hF, hε⟩)
    have ht_ne : t.Nonempty := by
      obtain ⟨x, hx⟩ := hS
      obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp (htcov hx)
      exact ⟨y, hy⟩
    refine ⟨htfin.toFinset, by simpa using ht_ne, by simpa using hts, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (htcov hx)
    refine ⟨y, by simpa using hy, ?_⟩
    simpa [mem_openFBall_iff, sub_zero, map_sub_rev] using hxy

/-- In a seminormed space `X`, a nonempty subset `S ⊆ X` is totally bounded relative to
`unitNormFamily 𝕜 X` if and only if it is totally bounded in the metric uniformity. -/
theorem isLCTotallyBounded_unitNormFamily_iff_totallyBounded {𝕜 X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {S : Set X} (hS : S.Nonempty) :
    IsLCTotallyBounded (unitNormFamily 𝕜 X) S ↔ TotallyBounded S :=
  isLCTotallyBounded_iff_totallyBounded (withSeminorms_unitNormFamily 𝕜 X) hS

end UniformEquivalence

section Section3Core

private lemma sum_seminorm_sub_comm {𝕜 X ι : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (p : SeminormFamily 𝕜 X ι) (F : Finset ι) (x y : X) :
    ∑ i ∈ F, p i (x - y) = ∑ i ∈ F, p i (y - x) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← neg_sub y x, map_neg_eq_map]

/-- Every `F`-totally bounded set `S` is `F`-bounded. -/
theorem IsFTotallyBounded.isFBounded {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {p : SeminormFamily 𝕜 X ι} {F : Finset ι} {S : Set X}
    (hS : IsFTotallyBounded p F S) : IsFBounded p F S := by
  obtain ⟨T, _, _, happrox⟩ := hS 1 one_pos
  have hnonneg : 0 ≤ ∑ y ∈ T, ∑ i ∈ F, p i y :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  refine ⟨1 + ∑ y ∈ T, ∑ i ∈ F, p i y, add_pos_of_pos_of_nonneg one_pos hnonneg, fun x hx ↦ ?_⟩
  obtain ⟨y, hyT, hxy⟩ := happrox x hx
  calc ∑ i ∈ F, p i x
      = ∑ i ∈ F, p i ((x - y) + y) := by simp
    _ ≤ ∑ i ∈ F, (p i (x - y) + p i y) := Finset.sum_le_sum fun i _ ↦ map_add_le_add _ _ _
    _ = ∑ i ∈ F, p i (x - y) + ∑ i ∈ F, p i y := Finset.sum_add_distrib
    _ ≤ 1 + ∑ z ∈ T, ∑ i ∈ F, p i z := by
        gcongr
        exact Finset.single_le_sum (f := fun z ↦ ∑ i ∈ F, p i z)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _) hyT

/-- The uniformly continuous image `f '' S` of a totally bounded set `S` is totally bounded. -/
theorem IsLCTotallyBounded.image_isUniformlyContinuousOn {𝕜₁ 𝕜₂ X Y ι ι' : Type*}
    [RCLike 𝕜₁] [RCLike 𝕜₂] [AddCommGroup X] [Module 𝕜₁ X] [AddCommGroup Y] [Module 𝕜₂ Y]
    {p : SeminormFamily 𝕜₁ X ι} {q : SeminormFamily 𝕜₂ Y ι'} {f : X → Y} {S : Set X}
    (hS : IsLCTotallyBounded p S) (hf : IsUniformlyContinuousOn p q f S) :
    IsLCTotallyBounded q (f '' S) := by
  classical
  intro G hG ε hε
  obtain ⟨F, hF, δ, hδ, hFG⟩ := hf G hG ε hε
  obtain ⟨T, hT, hTS, happrox⟩ := hS F hF δ hδ
  refine ⟨T.image f, hT.image f, ?_, ?_⟩
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    rcases hz with ⟨y, hy, rfl⟩
    exact ⟨y, hTS hy, rfl⟩
  · rintro _ ⟨x, hxS, rfl⟩
    obtain ⟨y, hyT, hxy⟩ := happrox x hxS
    exact ⟨f y, Finset.mem_image_of_mem f hyT, hFG x hxS y (hTS hyT) hxy⟩

/-- Continuous linear images of totally bounded sets are totally bounded. -/
theorem IsLCTotallyBounded.image_linearMap {𝕜 X Y ι ι' : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty ι]
    {p : SeminormFamily 𝕜 X ι} {q : SeminormFamily 𝕜 Y ι'} (hp : WithSeminorms p)
    (hq : WithSeminorms q) {u : X →ₗ[𝕜] Y} (hu : Continuous u) {S : Set X}
    (hS : IsLCTotallyBounded p S) : IsLCTotallyBounded q (u '' S) := by
  have huc : IsUniformlyContinuousOn p q u Set.univ :=
    (linearMap_continuous_tfae hp hq u).out 2 3 |>.mp hu
  have hucS : IsUniformlyContinuousOn p q u S := by
    intro G hG ε hε
    obtain ⟨F, hF, δ, hδ, hFG⟩ := huc G hG ε hε
    exact ⟨F, hF, δ, hδ, fun x _ y _ hxy ↦ hFG x (Set.mem_univ x) y (Set.mem_univ y) hxy⟩
  exact hS.image_isUniformlyContinuousOn hucS

/-- A real-valued uniformly continuous function on a totally bounded set attains a least upper
bound and a greatest lower bound. -/
theorem IsLCTotallyBounded.exists_isLUB_isGLB_of_isUniformlyContinuousOn {𝕜 X ι : Type*}
    [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {p : SeminormFamily 𝕜 X ι} {f : X → ℝ} {S : Set X} (hS : IsLCTotallyBounded p S)
    (hf : IsUniformlyContinuousOn p (unitNormFamily ℝ ℝ) f S) :
    (∃ M : ℝ, IsLUB (f '' S) M) ∧ (∃ m : ℝ, IsGLB (f '' S) m) := by
  have him : IsLCTotallyBounded (unitNormFamily ℝ ℝ) (f '' S) :=
    hS.image_isUniformlyContinuousOn hf
  have hFb : IsFBounded (unitNormFamily ℝ ℝ) {()} (f '' S) :=
    (him {()} (Finset.singleton_nonempty ())).isFBounded
  obtain ⟨c, _, hc⟩ := hFb
  have hne : (f '' S).Nonempty := (him {()} (Finset.singleton_nonempty ())).nonempty
  have hbdd_above : BddAbove (f '' S) := ⟨c, fun r hr ↦ by
    have hr' := hc r hr
    simp only [Finset.sum_singleton, unitNormFamily_apply, Real.norm_eq_abs] at hr'
    exact (le_abs_self r).trans hr'⟩
  have hbdd_below : BddBelow (f '' S) := ⟨-c, fun r hr ↦ by
    have hr' := hc r hr
    simp only [Finset.sum_singleton, unitNormFamily_apply, Real.norm_eq_abs] at hr'
    exact (neg_le_of_abs_le hr').trans (le_refl r)⟩
  exact ⟨⟨_, isLUB_csSup hne hbdd_above⟩, ⟨_, isGLB_csInf hne hbdd_below⟩⟩

/-- Every totally bounded subset is located. -/
theorem IsLCTotallyBounded.isLocated {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {p : SeminormFamily 𝕜 X ι} {K : Set X} (hK : IsLCTotallyBounded p K) : IsLocated p K := by
  intro F hF x
  have huc : IsUniformlyContinuousOn p (unitNormFamily ℝ ℝ) (fun y ↦ ∑ i ∈ F, p i (x - y)) K := by
    have h0 := uniformContinuous_sum_seminorm_sub p F hF x
    intro G hG ε hε
    obtain ⟨F', hF', δ, hδ, hFG⟩ := h0 G hG ε hε
    refine ⟨F', hF', δ, hδ, fun y _ z _ hyz ↦ ?_⟩
    have heq : (fun w ↦ ∑ i ∈ F, p i (x - w)) = (fun w ↦ ∑ i ∈ F, p i (w - x)) := by
      ext w
      exact sum_seminorm_sub_comm p F x w
    rw [heq]
    exact hFG y (Set.mem_univ y) z (Set.mem_univ z) hyz
  exact (hK.exists_isLUB_isGLB_of_isUniformlyContinuousOn huc).2

/-- A subset `S ⊆ K` of a totally bounded set `K` that is located in `K` is totally bounded. -/
theorem IsLCTotallyBounded.of_subset_isLocatedOn {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] {p : SeminormFamily 𝕜 X ι} {K S : Set X}
    (hK : IsLCTotallyBounded p K) (hSK : S ⊆ K) (hloc : IsLocatedOn p S K) :
    IsLCTotallyBounded p S := by
  classical
  intro F hF ε hε
  obtain ⟨T, _, hTK, happrox⟩ := hK F hF (ε / 3) (by positivity)
  have hglb : ∀ x ∈ K, IsGLB ((fun y ↦ ∑ i ∈ F, p i (x - y)) '' S) (fDist p F x S) :=
    (isLocatedOn_iff p S K).mp hloc F hF
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := (hK F hF).nonempty
    obtain ⟨d, hd⟩ := hloc F hF x₀ hx₀
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    subst hE
    simp only [Set.image_empty, isGLB_empty_iff] at hd
    exact (lt_add_one d).not_ge (hd (d + 1))
  let P : Finset X := T.filter fun x ↦ fDist p F x S < 2 * ε / 3
  have hP_pick : ∀ x ∈ P, ∃ s ∈ S, ∑ i ∈ F, p i (x - s) < 2 * ε / 3 := by
    intro x hxP
    have hxT : x ∈ T := (Finset.mem_filter.mp hxP).1
    have hxlt : fDist p F x S < 2 * ε / 3 := (Finset.mem_filter.mp hxP).2
    have hglb_x := hglb x (hTK hxT)
    obtain ⟨_, ⟨s, hs, rfl⟩, hs_lt⟩ := (csInf_lt_iff hglb_x.bddBelow (hS_ne.image _)).mp
      (by rwa [← fDist_def])
    exact ⟨s, hs, hs_lt⟩
  choose s_of hs_mem hs_dist using fun x (hx : x ∈ P) ↦ hP_pick x hx
  let T' : Finset X := P.attach.image fun x ↦ s_of x.1 x.2
  have hT'_sub : (T' : Set X) ⊆ S := by
    intro y hy
    rw [Finset.mem_coe, Finset.mem_image] at hy
    rcases hy with ⟨x, -, rfl⟩
    exact hs_mem x.1 x.2
  have hcov : ∀ s ∈ S, ∃ y ∈ T', ∑ i ∈ F, p i (s - y) < ε := by
    intro s hsS
    obtain ⟨x, hxT, hsx⟩ := happrox s (hSK hsS)
    have hx_dist : fDist p F x S < 2 * ε / 3 := by
      have h1 : fDist p F x S ≤ ∑ i ∈ F, p i (x - s) := fDist_le_of_mem p hsS
      have h2 : ∑ i ∈ F, p i (x - s) = ∑ i ∈ F, p i (s - x) := sum_seminorm_sub_comm p F x s
      linarith
    have hxP : x ∈ P := Finset.mem_filter.mpr ⟨hxT, hx_dist⟩
    refine ⟨s_of x hxP, Finset.mem_image_of_mem _ (Finset.mem_attach P ⟨x, hxP⟩), ?_⟩
    calc ∑ i ∈ F, p i (s - s_of x hxP)
        = ∑ i ∈ F, p i ((s - x) + (x - s_of x hxP)) := by simp [sub_add_sub_cancel]
      _ ≤ ∑ i ∈ F, (p i (s - x) + p i (x - s_of x hxP)) :=
          Finset.sum_le_sum fun i _ ↦ map_add_le_add _ _ _
      _ = ∑ i ∈ F, p i (s - x) + ∑ i ∈ F, p i (x - s_of x hxP) := Finset.sum_add_distrib
      _ < ε / 3 + 2 * ε / 3 := add_lt_add hsx (hs_dist x hxP)
      _ = ε := by ring
  have hT'_ne : T'.Nonempty := by
    obtain ⟨s₀, hs₀⟩ := hS_ne
    obtain ⟨y, hy, _⟩ := hcov s₀ hs₀
    exact ⟨y, hy⟩
  exact ⟨T', hT'_ne, hT'_sub, hcov⟩

end Section3Core

section DiamAndClosedBalls

variable {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
variable (p : SeminormFamily 𝕜 X ι)

/-- For an `F`-totally bounded set `K`, `fDiam p F K` is the least upper bound of
`{ ∑ i ∈ F, p i (x - y) | x, y ∈ K }`. -/
theorem isLUB_fDiam_of_isFTotallyBounded {F : Finset ι} {K : Set X}
    (hK : IsFTotallyBounded p F K) :
    IsLUB ((fun xy : X × X ↦ ∑ i ∈ F, p i (xy.1 - xy.2)) '' (K ×ˢ K)) (fDiam p F K) := by
  obtain ⟨c, _, hc⟩ := hK.isFBounded
  have hne : K.Nonempty := hK.nonempty
  have hne_im : ((fun xy : X × X ↦ ∑ i ∈ F, p i (xy.1 - xy.2)) '' (K ×ˢ K)).Nonempty :=
    (hne.prod hne).image _
  have hbdd : BddAbove ((fun xy : X × X ↦ ∑ i ∈ F, p i (xy.1 - xy.2)) '' (K ×ˢ K)) := by
    refine ⟨2 * c, ?_⟩
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    calc ∑ i ∈ F, p i (x - y)
        = ∑ i ∈ F, p i (x + (-y)) := by simp [sub_eq_add_neg]
      _ ≤ ∑ i ∈ F, (p i x + p i (-y)) := Finset.sum_le_sum fun i _ ↦ map_add_le_add _ _ _
      _ = ∑ i ∈ F, p i x + ∑ i ∈ F, p i y := by
          simp [Finset.sum_add_distrib, map_neg_eq_map]
      _ ≤ c + c := add_le_add (hc x hx) (hc y hy)
      _ = 2 * c := by ring
  rw [fDiam_def]
  exact isLUB_csSup hne_im hbdd

/-- Pairwise `F`-distance between elements of an `F`-totally bounded set `K` is bounded above
by `fDiam p F K`. -/
theorem sum_sub_le_fDiam_of_mem {F : Finset ι} {K : Set X}
    (hK : IsFTotallyBounded p F K) {x y : X} (hx : x ∈ K) (hy : y ∈ K) :
    ∑ i ∈ F, p i (x - y) ≤ fDiam p F K :=
  (isLUB_fDiam_of_isFTotallyBounded p hK).1 ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- If `K` is nonempty and all pairwise `F`-distances in `K` are at most `d`, then
`fDiam p F K ≤ d`. -/
theorem fDiam_le_of_forall_le {F : Finset ι} {K : Set X} (hK : K.Nonempty) {d : ℝ}
    (hd : ∀ x ∈ K, ∀ y ∈ K, ∑ i ∈ F, p i (x - y) ≤ d) : fDiam p F K ≤ d := by
  rw [fDiam_def]
  refine csSup_le ((hK.prod hK).image _) ?_
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  exact hd x hx y hy

/-- The `F`-ball closure `{ x : X | ∀ δ > 0, (U ∩ openFBall p F x δ).Nonempty }`. -/
def fBallClosure (F : Finset ι) (U : Set X) : Set X :=
  { x : X | ∀ δ > (0 : ℝ), (U ∩ openFBall p F x δ).Nonempty }

/-- Definitional unfolding of `LocallyConvex.fBallClosure`. -/
theorem fBallClosure_def (F : Finset ι) (U : Set X) :
    fBallClosure p F U = { x : X | ∀ δ > (0 : ℝ), (U ∩ openFBall p F x δ).Nonempty } := rfl

/-- Membership characterization for `LocallyConvex.fBallClosure`. -/
@[simp, grind =]
theorem mem_fBallClosure_iff (F : Finset ι) (U : Set X) (x : X) :
    x ∈ fBallClosure p F U ↔ ∀ δ > (0 : ℝ), (U ∩ openFBall p F x δ).Nonempty := Iff.rfl

/-- Every set `U` is contained in its `F`-ball closure `fBallClosure p F U`. -/
theorem subset_fBallClosure (F : Finset ι) (U : Set X) : U ⊆ fBallClosure p F U :=
  fun x hx _ hδ ↦ ⟨x, hx, mem_openFBall_self p F x hδ⟩

/-- Under `WithSeminorms p`, `fBallClosure p F U` is topologically closed whenever `F` is
nonempty. -/
theorem isClosed_fBallClosure [TopologicalSpace X] {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) {F : Finset ι} (hF : F.Nonempty) (U : Set X) :
    IsClosed (fBallClosure p F U) := by
  have : Nonempty ι := ⟨hF.choose⟩
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  rw [Set.mem_compl_iff, mem_fBallClosure_iff] at hx
  push Not at hx
  obtain ⟨δ, hδ, hdisj⟩ := hx
  refine Filter.mem_of_superset ((mem_nhds_iff_openFBall hp x _).mpr
    ⟨F, hF, δ / 2, half_pos hδ, Subset.rfl⟩) ?_
  intro x' hx' hx'_mem
  rw [mem_openFBall_iff] at hx'
  obtain ⟨y, hyU, hyx'⟩ := (mem_fBallClosure_iff p F U x').mp hx'_mem (δ / 2) (half_pos hδ)
  rw [mem_openFBall_iff] at hyx'
  have hyx : y ∈ openFBall p F x δ := by
    rw [mem_openFBall_iff]
    calc ∑ i ∈ F, p i (y - x)
        = ∑ i ∈ F, p i ((y - x') + (x' - x)) := by simp [sub_add_sub_cancel]
      _ ≤ ∑ i ∈ F, (p i (y - x') + p i (x' - x)) :=
          Finset.sum_le_sum fun i _ ↦ map_add_le_add _ _ _
      _ = ∑ i ∈ F, p i (y - x') + ∑ i ∈ F, p i (x' - x) := Finset.sum_add_distrib
      _ < δ / 2 + δ / 2 := add_lt_add hyx' hx'
      _ = δ := add_halves δ
  exact Set.notMem_empty y (hdisj ▸ ⟨hyU, hyx⟩)

/-- If `U ⊆ openFBall p F x₀ R`, then `fBallClosure p F U ⊆ closedFBall p F x₀ R`. -/
theorem fBallClosure_subset_closedFBall {F : Finset ι} {U : Set X} {x₀ : X} {R : ℝ}
    (hU : U ⊆ openFBall p F x₀ R) : fBallClosure p F U ⊆ closedFBall p F x₀ R := by
  intro x hx
  rw [mem_closedFBall_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨y, hyU, hyx⟩ := (mem_fBallClosure_iff p F U x).mp hx ε hε
  rw [mem_openFBall_iff] at hyx
  have hy0 := (mem_openFBall_iff p F x₀ y R).mp (hU hyU)
  have hxy : ∑ i ∈ F, p i (x - y) < ε := by
    have heq : ∑ i ∈ F, p i (x - y) = ∑ i ∈ F, p i (y - x) := sum_seminorm_sub_comm p F x y
    rwa [heq]
  calc ∑ i ∈ F, p i (x - x₀)
      = ∑ i ∈ F, p i ((x - y) + (y - x₀)) := by simp [sub_add_sub_cancel]
    _ ≤ ∑ i ∈ F, (p i (x - y) + p i (y - x₀)) :=
        Finset.sum_le_sum fun i _ ↦ map_add_le_add _ _ _
    _ = ∑ i ∈ F, p i (x - y) + ∑ i ∈ F, p i (y - x₀) := Finset.sum_add_distrib
    _ ≤ ε + R := add_le_add hxy.le hy0.le
    _ = R + ε := add_comm ε R

end DiamAndClosedBalls

section PropositionP11ToP22

variable {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]

private noncomputable def dr (r : ℝ) (n : ℕ) : ℝ := r / (2 : ℝ) ^ n

private lemma dr_zero (r : ℝ) : dr r 0 = r := by simp [dr]

private lemma dr_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < dr r n := by
  dsimp [dr]
  positivity

private lemma dr_succ (r : ℝ) (n : ℕ) : dr r (n + 1) = dr r n / 2 := by
  dsimp [dr]
  rw [pow_succ]
  ring

private lemma p11Step_exists (p : SeminormFamily 𝕜 X ι) (F : Finset ι) (S : Set X)
    (hS : IsFTotallyBounded p F S) (x₀ : X) (hx₀ : x₀ ∈ S) (r : ℝ) (hr : 0 < r) (n : ℕ)
    (Tn : Finset X) (hTn_ne : Tn.Nonempty) (_hTn_sub : (Tn : Set X) ⊆ S)
    (hTn_cov : ∀ x ∈ S ∩ openFBall p F x₀ r, fDist p F x (Tn : Set X) < dr r n) :
    ∃ Tn1 : Finset X, Tn1.Nonempty ∧ (Tn1 : Set X) ⊆ S ∧
      (∀ x ∈ S ∩ openFBall p F x₀ r, fDist p F x (Tn1 : Set X) < dr r (n + 1)) ∧
      (∀ z ∈ Tn1, ∃ y ∈ Tn, ∑ i ∈ F, p i (z - y) < 2 * dr r n) := by
  classical
  have hrn1 : 0 < dr r (n + 1) := dr_pos hr (n + 1)
  obtain ⟨A, _, hAS, hA_approx⟩ := hS (dr r (n + 1)) hrn1
  let Tn1 : Finset X := A.filter fun z ↦ fDist p F z (Tn : Set X) < 4 * dr r (n + 1)
  have hTn1_sub : (Tn1 : Set X) ⊆ S := fun z hz ↦ hAS (Finset.mem_filter.mp hz).1
  have hTn1_b : ∀ z ∈ Tn1, ∃ y ∈ Tn, ∑ i ∈ F, p i (z - y) < 2 * dr r n := by
    intro z hz
    have hlt : fDist p F z (Tn : Set X) < 4 * dr r (n + 1) := (Finset.mem_filter.mp hz).2
    have h4 : 4 * dr r (n + 1) = 2 * dr r n := by rw [dr_succ]; ring
    rw [h4] at hlt
    have hbdd : BddBelow ((fun y ↦ ∑ i ∈ F, p i (z - y)) '' (Tn : Set X)) :=
      bddBelow_image_sum_sub p F z (Tn : Set X)
    obtain ⟨_, ⟨y, hyTn, rfl⟩, hy_lt⟩ := (csInf_lt_iff hbdd (hTn_ne.to_set.image _)).mp
      (by rwa [← fDist_def])
    exact ⟨y, hyTn, hy_lt⟩
  have hTn1_a : ∀ x ∈ S ∩ openFBall p F x₀ r,
      ∃ z ∈ Tn1, ∑ i ∈ F, p i (x - z) < dr r (n + 1) := by
    intro x ⟨hxS, hxr⟩
    have hdist_lt : fDist p F x (Tn : Set X) < dr r n := hTn_cov x ⟨hxS, hxr⟩
    have hbdd : BddBelow ((fun y ↦ ∑ i ∈ F, p i (x - y)) '' (Tn : Set X)) :=
      bddBelow_image_sum_sub p F x (Tn : Set X)
    obtain ⟨_, ⟨y, hyTn, rfl⟩, hxy_lt⟩ := (csInf_lt_iff hbdd (hTn_ne.to_set.image _)).mp
      (by rwa [← fDist_def])
    obtain ⟨z, hzA, hxz_lt⟩ := hA_approx x hxS
    have hzx_lt : ∑ i ∈ F, p i (z - x) < dr r (n + 1) := by
      rwa [sum_seminorm_sub_comm p F z x]
    have hzy_lt : ∑ i ∈ F, p i (z - y) < 3 * dr r (n + 1) := by
      have h2rn1 : dr r n = 2 * dr r (n + 1) := by rw [dr_succ]; ring
      calc ∑ i ∈ F, p i (z - y)
          = ∑ i ∈ F, p i ((z - x) + (x - y)) := by simp [sub_add_sub_cancel]
        _ ≤ ∑ i ∈ F, (p i (z - x) + p i (x - y)) :=
            Finset.sum_le_sum fun i _ ↦ map_add_le_add _ _ _
        _ = ∑ i ∈ F, p i (z - x) + ∑ i ∈ F, p i (x - y) := Finset.sum_add_distrib
        _ < dr r (n + 1) + 2 * dr r (n + 1) := add_lt_add hzx_lt (h2rn1 ▸ hxy_lt)
        _ = 3 * dr r (n + 1) := by ring
    have hz_dist : fDist p F z (Tn : Set X) < 4 * dr r (n + 1) := by
      calc fDist p F z (Tn : Set X) ≤ ∑ i ∈ F, p i (z - y) := fDist_le_of_mem p hyTn
        _ < 3 * dr r (n + 1) := hzy_lt
        _ < 4 * dr r (n + 1) := by linarith
    exact ⟨z, Finset.mem_filter.mpr ⟨hzA, hz_dist⟩, hxz_lt⟩
  have hTn1_cov : ∀ x ∈ S ∩ openFBall p F x₀ r, fDist p F x (Tn1 : Set X) < dr r (n + 1) := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := hTn1_a x hx
    exact (fDist_le_of_mem p hz).trans_lt hxz
  have hTn1_ne : Tn1.Nonempty := by
    obtain ⟨z, hz, _⟩ := hTn1_a x₀ ⟨hx₀, mem_openFBall_self p F x₀ hr⟩
    exact ⟨z, hz⟩
  exact ⟨Tn1, hTn1_ne, hTn1_sub, hTn1_cov, hTn1_b⟩

private noncomputable def p11Chain (p : SeminormFamily 𝕜 X ι) (F : Finset ι) (S : Set X)
    (hS : IsFTotallyBounded p F S) (x₀ : X) (hx₀ : x₀ ∈ S) (r : ℝ) (hr : 0 < r) :
    (n : ℕ) → { T : Finset X //
      T.Nonempty ∧ (T : Set X) ⊆ S ∧
      (∀ x ∈ S ∩ openFBall p F x₀ r, fDist p F x (T : Set X) < dr r n) }
  | 0 => ⟨{x₀}, Finset.singleton_nonempty x₀, by simpa using hx₀, fun x ⟨_, hxr⟩ ↦ by
      rw [mem_openFBall_iff] at hxr
      rw [dr_zero]
      calc fDist p F x (({x₀} : Finset X) : Set X)
          ≤ ∑ i ∈ F, p i (x - x₀) := fDist_le_of_mem p (by simp)
        _ < r := hxr⟩
  | n + 1 =>
    let prev := p11Chain p F S hS x₀ hx₀ r hr n
    let hex := p11Step_exists p F S hS x₀ hx₀ r hr n prev.1 prev.2.1 prev.2.2.1 prev.2.2.2
    ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1, hex.choose_spec.2.2.1⟩

private lemma p11Chain_step (p : SeminormFamily 𝕜 X ι) (F : Finset ι) (S : Set X)
    (hS : IsFTotallyBounded p F S) (x₀ : X) (hx₀ : x₀ ∈ S) (r : ℝ) (hr : 0 < r) (n : ℕ)
    {z : X} (hz : z ∈ (p11Chain p F S hS x₀ hx₀ r hr (n + 1)).1) :
    ∃ y ∈ (p11Chain p F S hS x₀ hx₀ r hr n).1, ∑ i ∈ F, p i (z - y) < 2 * dr r n := by
  let prev := p11Chain p F S hS x₀ hx₀ r hr n
  let hex := p11Step_exists p F S hS x₀ hx₀ r hr n prev.1 prev.2.1 prev.2.2.1 prev.2.2.2
  exact hex.choose_spec.2.2.2 z hz

private lemma p11Chain_star_diff (p : SeminormFamily 𝕜 X ι) (F : Finset ι) (S : Set X)
    (hS : IsFTotallyBounded p F S) (x₀ : X) (hx₀ : x₀ ∈ S) (r : ℝ) (hr : 0 < r) (n d : ℕ) :
    ∀ y ∈ (p11Chain p F S hS x₀ hx₀ r hr (n + d)).1,
      ∃ z ∈ (p11Chain p F S hS x₀ hx₀ r hr n).1,
        ∑ i ∈ F, p i (y - z) ≤ 4 * dr r n - 4 * dr r (n + d) := by
  induction d with
  | zero =>
    intro y hy
    exact ⟨y, hy, by simp⟩
  | succ d ih =>
    intro y hy
    obtain ⟨w, hw, hyw⟩ := p11Chain_step p F S hS x₀ hx₀ r hr (n + d) hy
    obtain ⟨z, hz, hwz⟩ := ih w hw
    refine ⟨z, hz, ?_⟩
    have hrec : 4 * dr r (n + d + 1) = 2 * dr r (n + d) := by rw [dr_succ]; ring
    calc ∑ i ∈ F, p i (y - z)
        = ∑ i ∈ F, p i ((y - w) + (w - z)) := by simp [sub_add_sub_cancel]
      _ ≤ ∑ i ∈ F, (p i (y - w) + p i (w - z)) :=
          Finset.sum_le_sum fun i _ ↦ map_add_le_add _ _ _
      _ = ∑ i ∈ F, p i (y - w) + ∑ i ∈ F, p i (w - z) := Finset.sum_add_distrib
      _ ≤ 2 * dr r (n + d) + (4 * dr r n - 4 * dr r (n + d)) := add_le_add hyw.le hwz
      _ = 4 * dr r n - 4 * dr r (n + d + 1) := by linarith

private lemma p11Chain_star (p : SeminormFamily 𝕜 X ι) (F : Finset ι) (S : Set X)
    (hS : IsFTotallyBounded p F S) (x₀ : X) (hx₀ : x₀ ∈ S) (r : ℝ) (hr : 0 < r)
    {n m : ℕ} (hnm : n ≤ m) {y : X} (hy : y ∈ (p11Chain p F S hS x₀ hx₀ r hr m).1) :
    ∃ z ∈ (p11Chain p F S hS x₀ hx₀ r hr n).1, ∑ i ∈ F, p i (y - z) < 4 * dr r n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  obtain ⟨z, hz, hle⟩ := p11Chain_star_diff p F S hS x₀ hx₀ r hr n d y hy
  have hpos : 0 < 4 * dr r (n + d) := by have := dr_pos hr (n + d); linarith
  exact ⟨z, hz, hle.trans_lt (by linarith)⟩

private lemma exists_fBallClosure_isFTotallyBounded_subset_between (p : SeminormFamily 𝕜 X ι)
    {F : Finset ι} {S : Set X} (hS : IsFTotallyBounded p F S) {x₀ : X} (hx₀ : x₀ ∈ S)
    {r : ℝ} (hr : 0 < r) :
    ∃ U : Set X,
      let K := S ∩ fBallClosure p F U
      K ⊆ S ∧ IsFTotallyBounded p F K ∧
        S ∩ openFBall p F x₀ r ⊆ K ∧ K ⊆ S ∩ closedFBall p F x₀ (8 * r) := by
  classical
  let T : ℕ → Finset X := fun n ↦ (p11Chain p F S hS x₀ hx₀ r hr n).1
  let U : Set X := ⋃ n : ℕ, (T n : Set X)
  let K : Set X := S ∩ fBallClosure p F U
  refine ⟨U, Set.inter_subset_left, ?_, ?_, ?_⟩
  · intro ε hε
    have htwo : ∃ n : ℕ, 16 * r < ε * (2 : ℝ) ^ n := by
      obtain ⟨n, hn⟩ := exists_nat_gt (16 * r / ε)
      refine ⟨n, ?_⟩
      have hn2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      calc 16 * r = ε * (16 * r / ε) := by field_simp [hε.ne']
        _ < ε * (n : ℝ) := mul_lt_mul_of_pos_left hn hε
        _ < ε * (2 : ℝ) ^ n := mul_lt_mul_of_pos_left hn2 hε
    obtain ⟨n, hn⟩ := htwo
    have h16rn : 16 * dr r n < ε := by
      dsimp [dr]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      calc 16 * (r / (2 : ℝ) ^ n) = (16 * r) / (2 : ℝ) ^ n := by ring
        _ < ε := (div_lt_iff₀ hpow_pos).mpr hn
    have hrn_pos : 0 < dr r n := dr_pos hr n
    let T' : Finset X := (Finset.range (n + 1)).biUnion T
    have hT'_ne : T'.Nonempty := by
      have hx0 : x₀ ∈ T 0 := by
        change x₀ ∈ (p11Chain p F S hS x₀ hx₀ r hr 0).1
        simp [p11Chain]
      exact ⟨x₀, Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n), hx0⟩⟩
    have hT'_sub : (T' : Set X) ⊆ K := by
      intro y hy
      rw [Finset.mem_coe, Finset.mem_biUnion] at hy
      rcases hy with ⟨m, _, hyTm⟩
      have hyS : y ∈ S := (p11Chain p F S hS x₀ hx₀ r hr m).2.2.1 hyTm
      have hyU : y ∈ U := Set.mem_iUnion.mpr ⟨m, hyTm⟩
      exact ⟨hyS, subset_fBallClosure p F U hyU⟩
    refine ⟨T', hT'_ne, hT'_sub, fun x ⟨_, hxU⟩ ↦ ?_⟩
    obtain ⟨y, hyU, hyx_lt⟩ := (mem_fBallClosure_iff p F U x).mp hxU (8 * dr r n) (by linarith)
    rw [mem_openFBall_iff] at hyx_lt
    have hxy_lt : ∑ i ∈ F, p i (x - y) < 8 * dr r n := by rwa [sum_seminorm_sub_comm p F x y]
    obtain ⟨m, hyTm⟩ := Set.mem_iUnion.mp hyU
    rcases lt_or_ge m n with hm_lt | hm_ge
    · have hyT' : y ∈ T' := Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega), hyTm⟩
      exact ⟨y, hyT', hxy_lt.trans (by linarith)⟩
    · obtain ⟨z, hzTn, hyz_lt⟩ := p11Chain_star p F S hS x₀ hx₀ r hr hm_ge hyTm
      have hzT' : z ∈ T' := Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n),
        hzTn⟩
      refine ⟨z, hzT', ?_⟩
      calc ∑ i ∈ F, p i (x - z)
          = ∑ i ∈ F, p i ((x - y) + (y - z)) := by simp [sub_add_sub_cancel]
        _ ≤ ∑ i ∈ F, (p i (x - y) + p i (y - z)) :=
            Finset.sum_le_sum fun i _ ↦ map_add_le_add _ _ _
        _ = ∑ i ∈ F, p i (x - y) + ∑ i ∈ F, p i (y - z) := Finset.sum_add_distrib
        _ < 8 * dr r n + 4 * dr r n := add_lt_add hxy_lt hyz_lt
        _ < 16 * dr r n := by linarith
        _ < ε := h16rn
  · intro x ⟨hxS, hxr⟩
    refine ⟨hxS, (mem_fBallClosure_iff p F U x).mpr fun δ hδ ↦ ?_⟩
    have htwo : ∃ n : ℕ, r < δ * (2 : ℝ) ^ n := by
      obtain ⟨n, hn⟩ := exists_nat_gt (r / δ)
      refine ⟨n, ?_⟩
      have hn2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      calc r = δ * (r / δ) := by field_simp [hδ.ne']
        _ < δ * (n : ℝ) := mul_lt_mul_of_pos_left hn hδ
        _ < δ * (2 : ℝ) ^ n := mul_lt_mul_of_pos_left hn2 hδ
    obtain ⟨n, hn⟩ := htwo
    have hlt_dist : fDist p F x (T n : Set X) < dr r n :=
      (p11Chain p F S hS x₀ hx₀ r hr n).2.2.2 x ⟨hxS, hxr⟩
    have hlt_δ : dr r n < δ := by
      dsimp [dr]
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr hn
    have hne : (T n : Set X).Nonempty := (p11Chain p F S hS x₀ hx₀ r hr n).2.1.to_set
    have hbdd : BddBelow ((fun y ↦ ∑ i ∈ F, p i (x - y)) '' (T n : Set X)) :=
      bddBelow_image_sum_sub p F x (T n : Set X)
    obtain ⟨_, ⟨y, hyTn, rfl⟩, hy_lt⟩ := (csInf_lt_iff hbdd (hne.image _)).mp
      (by rw [← fDist_def]; exact hlt_dist.trans hlt_δ)
    refine ⟨y, Set.mem_iUnion.mpr ⟨n, hyTn⟩, ?_⟩
    rw [mem_openFBall_iff, sum_seminorm_sub_comm p F y x]
    exact hy_lt
  · intro x ⟨hxS, hxU⟩
    refine ⟨hxS, fBallClosure_subset_closedFBall p (U := U) (R := 8 * r) ?_ hxU⟩
    intro y hyU
    obtain ⟨m, hyTm⟩ := Set.mem_iUnion.mp hyU
    obtain ⟨z, hzT0, hyz⟩ := p11Chain_star p F S hS x₀ hx₀ r hr (Nat.zero_le m) hyTm
    have hz_eq : z = x₀ := by
      change z ∈ (p11Chain p F S hS x₀ hx₀ r hr 0).1 at hzT0
      simpa [p11Chain] using hzT0
    rw [hz_eq] at hyz
    rw [mem_openFBall_iff]
    calc ∑ i ∈ F, p i (y - x₀) < 4 * dr r 0 := hyz
      _ = 4 * r := by rw [dr_zero]
      _ < 8 * r := by linarith

/-- For an `F`-totally bounded subset `S ⊆ X`, `x₀ ∈ S`, nonempty finite `F ⊆ ι`, and `r > 0`,
there exists a subset `K ⊆ S` closed in `S`, `F`-totally bounded, and satisfying
`S ∩ openFBall p F x₀ r ⊆ K ⊆ S ∩ closedFBall p F x₀ (8 * r)`. -/
theorem exists_closed_isFTotallyBounded_subset_between [TopologicalSpace X]
    {p : SeminormFamily 𝕜 X ι} (hp : WithSeminorms p) {F : Finset ι} (hF : F.Nonempty)
    {S : Set X} (hS : IsFTotallyBounded p F S) {x₀ : X} (hx₀ : x₀ ∈ S) {r : ℝ} (hr : 0 < r) :
    ∃ K : Set X,
      IsClosed ((Subtype.val : S → X) ⁻¹' K) ∧
      IsFTotallyBounded p F K ∧
      S ∩ openFBall p F x₀ r ⊆ K ∧
      K ⊆ S ∩ closedFBall p F x₀ (8 * r) := by
  obtain ⟨U, _, hK_tb, hsub1, hsub2⟩ :=
    exists_fBallClosure_isFTotallyBounded_subset_between p hS hx₀ hr
  refine ⟨S ∩ fBallClosure p F U, ?_, hK_tb, hsub1, hsub2⟩
  have hcl : IsClosed (fBallClosure p F U) := isClosed_fBallClosure hp hF U
  have hpre : (Subtype.val : S → X) ⁻¹' (S ∩ fBallClosure p F U) =
      (Subtype.val : S → X) ⁻¹' fBallClosure p F U := by
    ext ⟨x, hx⟩
    simp
  rw [hpre]
  exact hcl.preimage continuous_subtype_val

/-- When `S` is closed in `X`, `x₀ ∈ S`, `F ⊆ ι` is nonempty and finite, `r > 0`, and `S` is
`F`-totally bounded, there exists a subset `K ⊆ S` closed in `X`, `F`-totally bounded, and
satisfying `S ∩ openFBall p F x₀ r ⊆ K ⊆ S ∩ closedFBall p F x₀ (8 * r)`. -/
theorem exists_isClosed_isFTotallyBounded_of_isClosed [TopologicalSpace X]
    {p : SeminormFamily 𝕜 X ι} (hp : WithSeminorms p) {F : Finset ι} (hF : F.Nonempty)
    {S : Set X} (hS_closed : IsClosed S) (hS : IsFTotallyBounded p F S) {x₀ : X} (hx₀ : x₀ ∈ S)
    {r : ℝ} (hr : 0 < r) :
    ∃ K : Set X,
      IsClosed K ∧
      IsFTotallyBounded p F K ∧
      S ∩ openFBall p F x₀ r ⊆ K ∧
      K ⊆ S ∩ closedFBall p F x₀ (8 * r) := by
  obtain ⟨U, _, hK_tb, hsub1, hsub2⟩ :=
    exists_fBallClosure_isFTotallyBounded_subset_between p hS hx₀ hr
  exact ⟨S ∩ fBallClosure p F U, hS_closed.inter (isClosed_fBallClosure hp hF U),
    hK_tb, hsub1, hsub2⟩

/-- Every `F`-totally bounded set `S` is covered by finitely many nonempty `F`-totally bounded
subsets `Kₙ ⊆ S` of `F`-diameter at most `ε`. -/
theorem exists_fin_cover_fDiam_le (p : SeminormFamily 𝕜 X ι) {F : Finset ι} {S : Set X}
    (hS : IsFTotallyBounded p F S) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∃ K : Fin N → Set X,
      (∀ n : Fin N, IsFTotallyBounded p F (K n) ∧ fDiam p F (K n) ≤ ε) ∧
      S = ⋃ n : Fin N, K n := by
  classical
  obtain ⟨T, hT_ne, hTS, happrox⟩ := hS (ε / 16) (by positivity)
  let pts : List X := T.toList
  have hpts_len : 0 < pts.length := by simpa [pts] using hT_ne.card_pos
  have hmem_pts : ∀ n : Fin pts.length, pts.get n ∈ S :=
    fun n ↦ hTS (Finset.mem_toList.mp (List.get_mem pts n))
  have hstep : ∀ n : Fin pts.length,
      ∃ Kn : Set X, Kn ⊆ S ∧ IsFTotallyBounded p F Kn ∧
        S ∩ openFBall p F (pts.get n) (ε / 16) ⊆ Kn ∧
        Kn ⊆ S ∩ closedFBall p F (pts.get n) (ε / 2) := by
    intro n
    obtain ⟨U, hK_sub, hK_tb, h1, h2⟩ :=
      exists_fBallClosure_isFTotallyBounded_subset_between p hS (hmem_pts n) (r := ε / 16)
        (by positivity)
    refine ⟨S ∩ fBallClosure p F U, hK_sub, hK_tb, h1, ?_⟩
    have h8 : 8 * (ε / 16) = ε / 2 := by ring
    rwa [h8] at h2
  choose K hK_sub hK_tb hK_sup hK_sub_ball using hstep
  refine ⟨pts.length, hpts_len, K, fun n ↦ ⟨hK_tb n, ?_⟩, ?_⟩
  · refine fDiam_le_of_forall_le p (hK_tb n).nonempty fun x hx y hy ↦ ?_
    have hx_ball := (mem_closedFBall_iff ..).mp (hK_sub_ball n hx).2
    have hy_ball := (mem_closedFBall_iff ..).mp (hK_sub_ball n hy).2
    have hny : ∑ i ∈ F, p i (pts.get n - y) ≤ ε / 2 := by
      rwa [sum_seminorm_sub_comm p F (pts.get n) y]
    calc ∑ i ∈ F, p i (x - y)
        = ∑ i ∈ F, p i ((x - pts.get n) + (pts.get n - y)) := by simp [sub_add_sub_cancel]
      _ ≤ ∑ i ∈ F, (p i (x - pts.get n) + p i (pts.get n - y)) :=
          Finset.sum_le_sum fun i _ ↦ map_add_le_add _ _ _
      _ = ∑ i ∈ F, p i (x - pts.get n) + ∑ i ∈ F, p i (pts.get n - y) := Finset.sum_add_distrib
      _ ≤ ε / 2 + ε / 2 := add_le_add hx_ball hny
      _ = ε := add_halves ε
  · refine Set.Subset.antisymm ?_ ?_
    · intro x hxS
      obtain ⟨y, hyT, hxy⟩ := happrox x hxS
      obtain ⟨n, hn⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hyT)
      refine Set.mem_iUnion.mpr ⟨n, hK_sup n ⟨hxS, ?_⟩⟩
      rw [mem_openFBall_iff, hn]
      exact hxy
    · exact Set.iUnion_subset hK_sub

/-- For a totally bounded set `S ⊆ X`, a uniformly continuous map `f : X → ℝ` on `S`, and
nonempty finite `F ⊆ ι`, `{ x ∈ S | f x ≤ r }` is `F`-totally bounded or empty for all but
countably many `r : ℝ`. -/
theorem countable_complement_isFTotallyBounded_sublevel (p : SeminormFamily 𝕜 X ι) {S : Set X}
    (hS : IsLCTotallyBounded p S) {f : X → ℝ}
    (hf : IsUniformlyContinuousOn p (unitNormFamily ℝ ℝ) f S) {F : Finset ι} (hF : F.Nonempty) :
    ({ r : ℝ | ¬ (IsFTotallyBounded p F { x ∈ S | f x ≤ r } ∨
      { x ∈ S | f x ≤ r } = ∅) }).Countable := by
  classical
  have hS_F : IsFTotallyBounded p F S := hS F hF
  have hcov : ∀ k : ℕ, ∃ n : ℕ, 0 < n ∧ ∃ K : Fin n → Set X,
      (∀ j : Fin n, IsFTotallyBounded p F (K j) ∧ fDiam p F (K j) ≤ 1 / (2 * ((k : ℝ) + 1))) ∧
      S = ⋃ j : Fin n, K j :=
    fun k ↦ exists_fin_cover_fDiam_le p hS_F (by positivity)
  choose nk hnk_pos Sk hSk_prop hSk_cov using hcov
  have hbdd_below : BddBelow (f '' S) :=
    (hS.exists_isLUB_isGLB_of_isUniformlyContinuousOn hf).2.choose_spec.bddBelow
  let bad : Set ℝ := ⋃ k : ℕ, ⋃ j : Fin (nk k), { sInf (f '' Sk k j) }
  have hbad_countable : bad.Countable :=
    Set.countable_iUnion fun k ↦ Set.countable_iUnion fun j ↦ Set.countable_singleton _
  refine hbad_countable.mono ?_
  intro r hr
  rw [Set.mem_ofPred_eq] at hr
  by_contra hr_not_bad
  apply hr
  rcases Set.eq_empty_or_nonempty { x ∈ S | f x ≤ r } with hE | hne
  · exact Or.inr hE
  · refine Or.inl fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have hk_lt : 1 / (2 * ((k : ℝ) + 1)) < ε := by
      have h1 : 1 / (2 * ((k : ℝ) + 1)) < 1 / ((k : ℝ) + 1) := by
        gcongr
        linarith
      exact h1.trans hk
    let P : Finset (Fin (nk k)) :=
      Finset.univ.filter fun j ↦ sInf (f '' Sk k j) < r
    have hSk_sub : ∀ j : Fin (nk k), Sk k j ⊆ S := fun j x hx ↦ by
      rw [hSk_cov k]
      exact Set.mem_iUnion.mpr ⟨j, hx⟩
    have hSk_ne : ∀ j : Fin (nk k), (Sk k j).Nonempty :=
      fun j ↦ (hSk_prop k j).1.nonempty
    have hP_pick : ∀ j ∈ P, ∃ x ∈ Sk k j, f x < r := by
      intro j hjP
      have hlt : sInf (f '' Sk k j) < r := (Finset.mem_filter.mp hjP).2
      have hbdd_j : BddBelow (f '' Sk k j) := hbdd_below.mono (Set.image_mono (hSk_sub j))
      obtain ⟨_, ⟨x, hx, rfl⟩, hfx⟩ := (csInf_lt_iff hbdd_j ((hSk_ne j).image f)).mp hlt
      exact ⟨x, hx, hfx⟩
    choose x_of hx_mem hfx_lt using fun j (hj : j ∈ P) ↦ hP_pick j hj
    let T : Finset X := P.attach.image fun j ↦ x_of j.1 j.2
    have hT_sub : (T : Set X) ⊆ { x ∈ S | f x ≤ r } := by
      intro y hy
      rw [Finset.mem_coe, Finset.mem_image] at hy
      rcases hy with ⟨j, -, rfl⟩
      exact ⟨hSk_sub j.1 (hx_mem j.1 j.2), (hfx_lt j.1 j.2).le⟩
    have happrox : ∀ x ∈ { x ∈ S | f x ≤ r }, ∃ y ∈ T, ∑ i ∈ F, p i (x - y) < ε := by
      intro x ⟨hxS, hfx⟩
      have hxU : x ∈ ⋃ j : Fin (nk k), Sk k j := by rwa [← hSk_cov k]
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxU
      have hbdd_j : BddBelow (f '' Sk k j) := hbdd_below.mono (Set.image_mono (hSk_sub j))
      have hinf_le : sInf (f '' Sk k j) ≤ r := (csInf_le hbdd_j ⟨x, hj, rfl⟩).trans hfx
      have hinf_ne : sInf (f '' Sk k j) ≠ r := by
        intro heq
        apply hr_not_bad
        exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨j, heq.symm⟩⟩
      have hjP : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_le_of_ne hinf_le hinf_ne⟩
      refine ⟨x_of j hjP, Finset.mem_image_of_mem _ (Finset.mem_attach P ⟨j, hjP⟩), ?_⟩
      calc ∑ i ∈ F, p i (x - x_of j hjP)
          ≤ fDiam p F (Sk k j) := sum_sub_le_fDiam_of_mem p (hSk_prop k j).1 hj (hx_mem j hjP)
        _ ≤ 1 / (2 * ((k : ℝ) + 1)) := (hSk_prop k j).2
        _ < ε := hk_lt
    have hT_ne : T.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hne
      obtain ⟨y, hy, _⟩ := happrox x₀ hx₀
      exact ⟨y, hy⟩
    exact ⟨T, hT_ne, hT_sub, happrox⟩

/-- When `ι` is countable, for a totally bounded set `S ⊆ X` and uniformly continuous `f : X → ℝ`
on `S`, `{ x ∈ S | f x ≤ r }` is totally bounded or empty for all but countably many `r : ℝ`. -/
theorem countable_complement_isLCTotallyBounded_sublevel [Countable ι] (p : SeminormFamily 𝕜 X ι)
    {S : Set X} (hS : IsLCTotallyBounded p S) {f : X → ℝ}
    (hf : IsUniformlyContinuousOn p (unitNormFamily ℝ ℝ) f S) :
    ({ r : ℝ | ¬ (IsLCTotallyBounded p { x ∈ S | f x ≤ r } ∨
      { x ∈ S | f x ≤ r } = ∅) }).Countable := by
  let bad : Set ℝ := ⋃ (F : Finset ι) (_ : F.Nonempty),
    { r : ℝ | ¬ (IsFTotallyBounded p F { x ∈ S | f x ≤ r } ∨ { x ∈ S | f x ≤ r } = ∅) }
  have hbad : bad.Countable := Set.countable_iUnion fun F ↦ Set.countable_iUnion fun hF ↦
    countable_complement_isFTotallyBounded_sublevel p hS hf hF
  refine hbad.mono ?_
  intro r hr
  rw [Set.mem_ofPred_eq] at hr
  push Not at hr
  obtain ⟨hr1, hr2⟩ := hr
  simp only [isLCTotallyBounded_iff] at hr1
  push Not at hr1
  obtain ⟨F, hF, hnot⟩ := hr1
  exact Set.mem_iUnion.mpr ⟨F, Set.mem_iUnion.mpr ⟨hF, fun h ↦ h.elim hnot hr2.ne_empty⟩⟩

private lemma norm_comp_isUniformlyContinuousOn {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p) (hι : Nonempty ι)
    (u : E →L[𝕜] 𝕜) (K : Set E) :
    IsUniformlyContinuousOn p (unitNormFamily ℝ ℝ) (fun x ↦ ‖u x‖) K := by
  have huc : IsUniformlyContinuousOn p (unitNormFamily 𝕜 𝕜) (u : E →ₗ[𝕜] 𝕜) Set.univ :=
    (linearMap_continuous_tfae hp (withSeminorms_unitNormFamily 𝕜 𝕜) (u : E →ₗ[𝕜] 𝕜)).out 2 3 |>.mp
      u.continuous
  intro G hG ε hε
  obtain ⟨F, hF, δ, hδ, hFG⟩ := huc {()} (Finset.singleton_nonempty ()) (ε / (G.card : ℝ))
    (div_pos hε (Nat.cast_pos.mpr hG.card_pos))
  refine ⟨F, hF, δ, hδ, fun x _ y _ hxy ↦ ?_⟩
  have hu_lt : ‖u x - u y‖ < ε / (G.card : ℝ) := by
    simpa using hFG x (Set.mem_univ x) y (Set.mem_univ y) hxy
  have hnorm_lt : |‖u x‖ - ‖u y‖| < ε / (G.card : ℝ) :=
    (abs_norm_sub_norm_le (u x) (u y)).trans_lt hu_lt
  calc ∑ j ∈ G, unitNormFamily ℝ ℝ j (‖u x‖ - ‖u y‖)
      = (G.card : ℝ) * |‖u x‖ - ‖u y‖| := by simp [Finset.sum_const, nsmul_eq_mul]
    _ < (G.card : ℝ) * (ε / (G.card : ℝ)) :=
        mul_lt_mul_of_pos_left hnorm_lt (Nat.cast_pos.mpr hG.card_pos)
    _ = ε := mul_div_cancel₀ ε (Nat.cast_pos.mpr hG.card_pos).ne'

private noncomputable def interKerProj [TopologicalSpace X] (u : X →L[𝕜] 𝕜)
    (C t : ℝ) (y₀ s : X) : X :=
  ((C / (C + 2 * t) : ℝ) : 𝕜) • s - ((2 / (C + 2 * t) : ℝ) : 𝕜) • (u s • y₀)

private lemma interKerProj_mem_ker [TopologicalSpace X] (u : X →L[𝕜] 𝕜) {C t : ℝ}
    (hdenom : C + 2 * t ≠ 0) {y₀ : X} (huy₀ : u y₀ = ((C / 2 : ℝ) : 𝕜)) (s : X) :
    interKerProj u C t y₀ s ∈ (LinearMap.ker (u : X →ₗ[𝕜] 𝕜) : Set X) := by
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  dsimp [interKerProj]
  have hdk : (C : 𝕜) + 2 * (t : 𝕜) ≠ 0 := by exact_mod_cast hdenom
  rw [map_sub, map_smul, map_smul, map_smul, huy₀, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  push_cast
  field_simp [hdk]
  ring

private lemma interKerProj_mem_K [TopologicalSpace X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    (u : X →L[𝕜] 𝕜) {K : Set X} (hK_bal : Balanced 𝕜 K) (hK_conv : Convex ℝ K) {C t : ℝ}
    (hC : 0 ≤ C) (ht : 0 < t) {y₀ s : X} (hy₀K : y₀ ∈ K) (hsK : s ∈ K) (hus : ‖u s‖ ≤ t) :
    interKerProj u C t y₀ s ∈ K := by
  have hdenom_pos : 0 < C + 2 * t := by positivity
  have hdk : (C : 𝕜) + 2 * (t : 𝕜) ≠ 0 := by exact_mod_cast hdenom_pos.ne'
  have htk : (t : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr ht.ne'
  set β : 𝕜 := -u s / (t : 𝕜)
  have hβ_norm : ‖β‖ ≤ 1 := by
    dsimp [β]
    rw [norm_div, norm_neg, RCLike.norm_ofReal, abs_of_pos ht, div_le_one ht]
    exact hus
  have hwK : β • y₀ ∈ K := hK_bal.smul_mem hβ_norm hy₀K
  have ha0 : 0 ≤ C / (C + 2 * t) := by positivity
  have hb0 : 0 ≤ 2 * t / (C + 2 * t) := by positivity
  have hab : C / (C + 2 * t) + 2 * t / (C + 2 * t) = 1 := by field_simp [hdenom_pos.ne']
  have hcomb :
      interKerProj u C t y₀ s = (C / (C + 2 * t)) • s + (2 * t / (C + 2 * t)) • (β • y₀) := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    dsimp [interKerProj]
    calc ((C / (C + 2 * t) : ℝ) : 𝕜) • s - ((2 / (C + 2 * t) : ℝ) : 𝕜) • (u s • y₀)
        = ((C / (C + 2 * t) : ℝ) : 𝕜) • s +
            (-(((2 / (C + 2 * t) : ℝ) : 𝕜) * u s)) • y₀ := by
          rw [sub_eq_add_neg, smul_smul, neg_smul]
      _ = ((C / (C + 2 * t) : ℝ) : 𝕜) • s +
            (((2 * t / (C + 2 * t) : ℝ) : 𝕜) * β) • y₀ := by
          congr 2
          dsimp [β]
          push_cast
          field_simp [htk, hdk]
      _ = ((C / (C + 2 * t) : ℝ) : 𝕜) • s +
            ((2 * t / (C + 2 * t) : ℝ) : 𝕜) • (β • y₀) := by
          rw [← smul_smul ((2 * t / (C + 2 * t) : ℝ) : 𝕜) β y₀]
  rw [hcomb]
  exact hK_conv hsK hwK ha0 hb0 hab

private lemma sum_seminorm_sub_interKerProj_le [TopologicalSpace X] (p : SeminormFamily 𝕜 X ι)
    (F : Finset ι) (u : X →L[𝕜] 𝕜) {C t b : ℝ} (hC : 0 < C) (ht : 0 < t) {y₀ s : X}
    (hus : ‖u s‖ ≤ t) (hsb : ∑ i ∈ F, p i s ≤ b) (hyb : ∑ i ∈ F, p i y₀ ≤ b) :
    ∑ i ∈ F, p i (s - interKerProj u C t y₀ s) ≤ 4 * t * b / C := by
  have hdenom_pos : 0 < C + 2 * t := by positivity
  have hdk : (C : 𝕜) + 2 * (t : 𝕜) ≠ 0 := by exact_mod_cast hdenom_pos.ne'
  have htk : (t : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr ht.ne'
  have hdiff_eq : s - interKerProj u C t y₀ s =
      ((2 * t / (C + 2 * t) : ℝ) : 𝕜) • (s + (u s / (t : 𝕜)) • y₀) := by
    dsimp [interKerProj]
    apply eq_of_sub_eq_zero
    calc s - (((C / (C + 2 * t) : ℝ) : 𝕜) • s - ((2 / (C + 2 * t) : ℝ) : 𝕜) • (u s • y₀)) -
          ((2 * t / (C + 2 * t) : ℝ) : 𝕜) • (s + (u s / (t : 𝕜)) • y₀)
        = (1 - ((C / (C + 2 * t) : ℝ) : 𝕜) - ((2 * t / (C + 2 * t) : ℝ) : 𝕜)) • s +
          (((2 / (C + 2 * t) : ℝ) : 𝕜) * u s -
            ((2 * t / (C + 2 * t) : ℝ) : 𝕜) * (u s / (t : 𝕜))) • y₀ := by
            simp only [smul_add, smul_smul, sub_smul, one_smul]
            abel
      _ = (0 : 𝕜) • s + (0 : 𝕜) • y₀ := by
            congr 1
            · congr 1
              push_cast
              field_simp [hdk]
              ring
            · congr 1
              push_cast
              field_simp [htk, hdk]
              ring
      _ = 0 := by simp
  rw [hdiff_eq]
  have hcoef_pos : 0 ≤ 2 * t / (C + 2 * t) := by positivity
  have hsum_smul : ∑ i ∈ F, p i (((2 * t / (C + 2 * t) : ℝ) : 𝕜) •
        (s + (u s / (t : 𝕜)) • y₀)) =
      (2 * t / (C + 2 * t)) * ∑ i ∈ F, p i (s + (u s / (t : 𝕜)) • y₀) := by
    calc ∑ i ∈ F, p i (((2 * t / (C + 2 * t) : ℝ) : 𝕜) • (s + (u s / (t : 𝕜)) • y₀))
        = ∑ i ∈ F, (2 * t / (C + 2 * t)) * p i (s + (u s / (t : 𝕜)) • y₀) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_nonneg hcoef_pos]
      _ = (2 * t / (C + 2 * t)) * ∑ i ∈ F, p i (s + (u s / (t : 𝕜)) • y₀) :=
          (Finset.mul_sum ..).symm
  rw [hsum_smul]
  have hus_div_le : ‖u s / (t : 𝕜)‖ ≤ 1 := by
    rw [norm_div, RCLike.norm_ofReal, abs_of_pos ht, div_le_one ht]
    exact hus
  have htri : ∑ i ∈ F, p i (s + (u s / (t : 𝕜)) • y₀) ≤ 2 * b := by
    calc ∑ i ∈ F, p i (s + (u s / (t : 𝕜)) • y₀)
        ≤ ∑ i ∈ F, (p i s + p i ((u s / (t : 𝕜)) • y₀)) :=
          Finset.sum_le_sum fun i _ ↦ map_add_le_add _ _ _
      _ = ∑ i ∈ F, p i s + ∑ i ∈ F, ‖u s / (t : 𝕜)‖ * p i y₀ := by
          rw [Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ map_smul_eq_mul _ _ _
      _ = ∑ i ∈ F, p i s + ‖u s / (t : 𝕜)‖ * ∑ i ∈ F, p i y₀ := by rw [← Finset.mul_sum]
      _ ≤ b + 1 * b := add_le_add hsb (mul_le_mul hus_div_le hyb
          (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _) zero_le_one)
      _ = 2 * b := by ring
  have hdiv_le : 2 * t / (C + 2 * t) ≤ 2 * t / C := by
    gcongr
    linarith
  calc (2 * t / (C + 2 * t)) * ∑ i ∈ F, p i (s + (u s / (t : 𝕜)) • y₀)
      ≤ (2 * t / C) * (2 * b) := mul_le_mul hdiv_le htri
        (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _) (by positivity)
    _ = 4 * t * b / C := by ring

/-- If `K` is balanced, convex, and totally bounded in `(X, p)` and `u : X →L[𝕜] 𝕜`, then
`K ∩ ker u` is totally bounded. -/
theorem IsLCTotallyBounded.inter_ker [TopologicalSpace X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    {p : SeminormFamily 𝕜 X ι} (hp : WithSeminorms p) {K : Set X} (hK_bal : Balanced 𝕜 K)
    (hK_conv : Convex ℝ K) (hK_tb : IsLCTotallyBounded p K) (u : X →L[𝕜] 𝕜) :
    IsLCTotallyBounded p (K ∩ (LinearMap.ker (u : X →ₗ[𝕜] 𝕜) : Set X)) := by
  classical
  intro F hF ε hε
  have : Nonempty ι := ⟨hF.choose⟩
  have huc : IsUniformlyContinuousOn p (unitNormFamily ℝ ℝ) (fun x ↦ ‖u x‖) K :=
    norm_comp_isUniformlyContinuousOn hp ⟨hF.choose⟩ u K
  obtain ⟨⟨C, hC_lub⟩, _⟩ := hK_tb.exists_isLUB_isGLB_of_isUniformlyContinuousOn huc
  have hK_ne : K.Nonempty := (hK_tb F hF).nonempty
  have h0K : (0 : X) ∈ K := hK_bal.zero_mem hK_ne
  have hC_nonneg : 0 ≤ C := hC_lub.1 ⟨0, h0K, by simp⟩
  rcases eq_or_lt_of_le hC_nonneg with hC0 | hC_pos
  · have hsub : K ⊆ (LinearMap.ker (u : X →ₗ[𝕜] 𝕜) : Set X) := by
      intro x hx
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hle : ‖u x‖ ≤ C := hC_lub.1 ⟨x, hx, rfl⟩
      rw [← hC0] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    rw [Set.inter_eq_left.mpr hsub]
    exact hK_tb F hF ε hε
  · have hC_lt : C / 2 < sSup ((fun x ↦ ‖u x‖) '' K) := by
      rw [hC_lub.csSup_eq (hK_ne.image _)]
      exact half_lt_self hC_pos
    obtain ⟨_, ⟨y₁, hy₁K, rfl⟩, hy₁_gt⟩ := (lt_csSup_iff hC_lub.bddAbove (hK_ne.image _)).mp hC_lt
    dsimp only at hy₁_gt
    have hy₁_ne : u y₁ ≠ 0 := norm_pos_iff.mp (by linarith)
    set α₀ : 𝕜 := ((C / 2 : ℝ) : 𝕜) / u y₁
    have hα₀_norm : ‖α₀‖ ≤ 1 := by
      dsimp [α₀]
      rw [norm_div, RCLike.norm_ofReal, abs_of_pos (half_pos hC_pos),
        div_le_one (norm_pos_iff.mpr hy₁_ne)]
      exact hy₁_gt.le
    set y₀ : X := α₀ • y₁
    have hy₀K : y₀ ∈ K := hK_bal.smul_mem hα₀_norm hy₁K
    have huy₀ : u y₀ = ((C / 2 : ℝ) : 𝕜) := by
      dsimp [y₀, α₀]
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy₁_ne]
    obtain ⟨b, hb_pos, hb⟩ := (hK_tb F hF).isFBounded
    let bad := { r : ℝ | ¬ (IsFTotallyBounded p F { x ∈ K | ‖u x‖ ≤ r } ∨
      { x ∈ K | ‖u x‖ ≤ r } = ∅) }
    have hbad_count : bad.Countable :=
      countable_complement_isFTotallyBounded_sublevel p hK_tb huc hF
    set bound : ℝ := C * ε / (C + 4 * b)
    have hbound_pos : 0 < bound := by positivity
    have hIoo_uncount : ¬ (Set.Ioo (0 : ℝ) bound).Countable := by
      intro hcnt
      rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real hbound_pos] at hcnt
      exact Cardinal.aleph0_lt_continuum.not_ge hcnt
    have hne_good : ((Set.Ioo (0 : ℝ) bound) \ bad).Nonempty := by
      by_contra hE
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hE
      exact hIoo_uncount (hbad_count.mono hE)
    obtain ⟨t, ht_Ioo, ht_good⟩ := hne_good
    have ht_pos : 0 < t := ht_Ioo.1
    have ht_lt : t < bound := ht_Ioo.2
    have ht_not_bad : IsFTotallyBounded p F { x ∈ K | ‖u x‖ ≤ t } ∨
        { x ∈ K | ‖u x‖ ≤ t } = ∅ := by
      by_contra h
      exact ht_good h
    have hSt_ne : { x ∈ K | ‖u x‖ ≤ t }.Nonempty := ⟨0, h0K, by simpa using ht_pos.le⟩
    have hSt_tb : IsFTotallyBounded p F { x ∈ K | ‖u x‖ ≤ t } :=
      ht_not_bad.resolve_right hSt_ne.ne_empty
    obtain ⟨T, hT_ne, hT_sub, hT_approx⟩ := hSt_tb t ht_pos
    let mkY : X → X := interKerProj u C t y₀
    have hdenom_ne : C + 2 * t ≠ 0 := by positivity
    refine ⟨T.image mkY, hT_ne.image mkY, ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_image] at hy
      rcases hy with ⟨s, hsT, rfl⟩
      exact ⟨interKerProj_mem_K u hK_bal hK_conv hC_pos.le ht_pos hy₀K (hT_sub hsT).1
        (hT_sub hsT).2, interKerProj_mem_ker u hdenom_ne huy₀ s⟩
    · intro y ⟨hyK, hyker⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hyker
      have hySt : y ∈ { x ∈ K | ‖u x‖ ≤ t } := ⟨hyK, by simpa [hyker] using ht_pos.le⟩
      obtain ⟨s, hsT, hys⟩ := hT_approx y hySt
      have hdiff := sum_seminorm_sub_interKerProj_le p F u hC_pos ht_pos (hT_sub hsT).2
        (hb s (hT_sub hsT).1) (hb y₀ hy₀K)
      refine ⟨mkY s, Finset.mem_image_of_mem mkY hsT, ?_⟩
      calc ∑ i ∈ F, p i (y - mkY s)
          = ∑ i ∈ F, p i ((y - s) + (s - mkY s)) := by simp [sub_add_sub_cancel]
        _ ≤ ∑ i ∈ F, (p i (y - s) + p i (s - mkY s)) :=
            Finset.sum_le_sum fun i _ ↦ map_add_le_add _ _ _
        _ = ∑ i ∈ F, p i (y - s) + ∑ i ∈ F, p i (s - mkY s) := Finset.sum_add_distrib
        _ < t + 4 * t * b / C := add_lt_add_of_lt_of_le hys hdiff
        _ = t * (C + 4 * b) / C := by field_simp [hC_pos.ne']
        _ < bound * (C + 4 * b) / C := by gcongr
        _ = ε := by
            dsimp [bound]
            have hC4 : C + 4 * b ≠ 0 := by positivity
            field_simp [hC_pos.ne', hC4]

end PropositionP11ToP22

end Papers.arxiv_2606_12746.LocallyConvex
