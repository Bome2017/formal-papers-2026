module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Notes on q-normed
   Spaces in Constructive Analysis", arXiv:2606.25236, https://arxiv.org/abs/2606.25236.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25236.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total Boundedness in q-Normed Spaces

Approximations, boundedness, total boundedness, preservation under uniformly continuous and bounded
linear mappings, constructive attainment of suprema and infima, the normability-locatedness
equivalence, and total boundedness of located subsets of totally bounded sets, formalized from the
"Total boundedness" section of Douglas S. Bridges, *Notes on q-normed Spaces in Constructive
Analysis* (`arXiv:2606.25236v1`), proved under standard Lean axioms.

## Main declarations

* `IsEpsApprox`, `IsQBounded`, `IsQTotallyBounded`: `ε`-approximations, q-boundedness, and q-total
  boundedness, together with `IsQTotallyBounded.isQBounded` and the normed-space equivalence
  `isQTotallyBounded_normQNormFamily_iff`.
* `IsQTotallyBounded.range_of_isQUniformContinuousOn`,
  `IsQTotallyBounded.image_of_isQUniformContinuousUniv`, `IsQBoundedLinear.isQTotallyBounded_image`:
  preservation of total boundedness under uniformly q-continuous maps and bounded linear operators.
* `IsQTotallyBounded.exists_isLUB_and_exists_isGLB_real`,
  `IsQTotallyBounded.exists_isLUB_and_exists_isGLB_range`: constructive existence of `sup` and
  `inf` for totally bounded subsets of `ℝ` and ranges of uniformly q-continuous real functions.
* `forall_isNormable_iff_forall_isQTotallyBounded_isQLocated_of_bddAbove`,
  `forall_isNormable_iff_forall_isQTotallyBounded_isQLocated`: equivalence between normability of
  all elements and locatedness of all totally bounded subsets.
* `IsQTotallyBounded.of_isQLocatedIn`: total boundedness of any subset located in a totally
  bounded set.

## Source correspondence

* Definitions (`arXiv:2606.25236v1`, lines 714–735): `IsEpsApprox`, `IsQBounded`,
  `IsQTotallyBounded`, `IsQTotallyBounded.isQBounded`.
* Proposition 10 (`\label{feb28p3}`, lines 736–753):
  `IsQTotallyBounded.range_of_isQUniformContinuousOn`,
  `IsQTotallyBounded.image_of_isQUniformContinuousUniv`.
* Corollary 11 (`\label{feb28c1}`, lines 755–764): `IsQBoundedLinear.isQTotallyBounded_image`.
* Corollary 12 (`\label{feb28c2}`, lines 766–775, citing `BVtech` 2.2.5):
  `IsQTotallyBounded.exists_isLUB_and_exists_isGLB_real`,
  `IsQTotallyBounded.exists_isLUB_and_exists_isGLB_range`.
* Proposition 13 (`\label{mar0326}`, lines 777–808):
  `forall_isNormable_iff_forall_isQTotallyBounded_isQLocated_of_bddAbove`,
  `forall_isNormable_iff_forall_isQTotallyBounded_isQLocated`.
* Proposition 14 (`\label{feb28p4}`, lines 810–844): `IsQTotallyBounded.of_isQLocatedIn`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2606_25236

/-! ### 1. Approximations, Boundedness & Total Boundedness -/

section DefinitionsAndBasic

variable {I X : Type*} [AddCommGroup X] [Module ℝ X] {p : SeminormFamily ℝ X I}

/-- `A ⊆ S` is an `ε`-approximation to `S` with respect to `p` if every `x ∈ S` lies within
`p i (x - x') < ε` (simultaneously for all `i : I`) of some `x' ∈ A`. -/
def IsEpsApprox (p : SeminormFamily ℝ X I) (S A : Set X) (ε : ℝ) : Prop :=
  A ⊆ S ∧ ∀ x ∈ S, ∃ x' ∈ A, ∀ i : I, p i (x - x') < ε

theorem isEpsApprox_def (p : SeminormFamily ℝ X I) (S A : Set X) (ε : ℝ) :
    IsEpsApprox p S A ε = (A ⊆ S ∧ ∀ x ∈ S, ∃ x' ∈ A, ∀ i : I, p i (x - x') < ε) := by rfl

@[simp, grind =] theorem isEpsApprox_iff {S A : Set X} {ε : ℝ} :
    IsEpsApprox p S A ε ↔ A ⊆ S ∧ ∀ x ∈ S, ∃ x' ∈ A, ∀ i : I, p i (x - x') < ε := by rfl

/-- Monotonicity of `ε`-approximations in the radius parameter `ε`. -/
theorem IsEpsApprox.mono {S A : Set X} {ε₁ ε₂ : ℝ} (h : IsEpsApprox p S A ε₁) (hε : ε₁ ≤ ε₂) :
    IsEpsApprox p S A ε₂ :=
  ⟨h.1, fun x hx ↦ let ⟨x', hx'A, hx'⟩ := h.2 x hx; ⟨x', hx'A, fun i ↦ (hx' i).trans_le hε⟩⟩

/-- Every set `S` is an `ε`-approximation to itself whenever `0 < ε`. -/
theorem isEpsApprox_self {S : Set X} {ε : ℝ} (hε : 0 < ε) : IsEpsApprox p S S ε :=
  ⟨Set.Subset.rfl, fun x hx ↦ ⟨x, hx, fun i ↦ by simpa only [sub_self, map_zero] using hε⟩⟩

/-- If `A` is an `ε`-approximation to a nonempty set `S`, then `A` is nonempty. -/
theorem IsEpsApprox.nonempty_of_nonempty {S A : Set X} {ε : ℝ} (h : IsEpsApprox p S A ε)
    (hS : S.Nonempty) : A.Nonempty :=
  let ⟨x, hx⟩ := hS
  let ⟨x', hx'A, _⟩ := h.2 x hx
  ⟨x', hx'A⟩

/-- A subset `S ⊆ X` is bounded with respect to `p` if there exists `r > 0` such that `p i x < r`
for all `x ∈ S` and all `i : I`. -/
def IsQBounded (p : SeminormFamily ℝ X I) (S : Set X) : Prop :=
  ∃ r > 0, ∀ x ∈ S, ∀ i : I, p i x < r

theorem isQBounded_def (p : SeminormFamily ℝ X I) (S : Set X) :
    IsQBounded p S = ∃ r > 0, ∀ x ∈ S, ∀ i : I, p i x < r := by rfl

@[simp, grind =] theorem isQBounded_iff {S : Set X} :
    IsQBounded p S ↔ ∃ r > 0, ∀ x ∈ S, ∀ i : I, p i x < r := by rfl

/-- Any subset of a q-bounded set is q-bounded. -/
theorem IsQBounded.mono {S T : Set X} (hT : IsQBounded p T) (hST : S ⊆ T) : IsQBounded p S :=
  let ⟨r, hr, h⟩ := hT
  ⟨r, hr, fun x hx ↦ h x (hST hx)⟩

/-- The empty set is q-bounded. -/
theorem isQBounded_empty (p : SeminormFamily ℝ X I) : IsQBounded p ∅ :=
  ⟨1, one_pos, fun _ hx ↦ False.elim hx⟩

/-- Every singleton in a q-normed space is q-bounded. -/
theorem isQBounded_singleton [IsQNorm p] (a : X) : IsQBounded p {a} := by
  refine ⟨qnorm p a + 1, by linarith [qnorm_nonneg p a], fun x hx i ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hx]
  exact (apply_le_qnorm (p := p) a i).trans_lt (lt_add_one _)

/-- Every closed ball centered at `0` of nonnegative radius is q-bounded. -/
theorem isQBounded_closedBall_zero (p : SeminormFamily ℝ X I) {r : ℝ} (hr : 0 ≤ r) :
    IsQBounded p (closedBall p 0 r) := by
  refine ⟨r + 1, by linarith, fun x hx i ↦ ?_⟩
  have hle := (mem_closedBall_iff.mp hx) i
  rw [sub_zero] at hle
  linarith

/-- The closed unit ball `unitBall p` is q-bounded. -/
theorem isQBounded_unitBall (p : SeminormFamily ℝ X I) : IsQBounded p (unitBall p) := by
  rw [unitBall_def]
  exact isQBounded_closedBall_zero p zero_le_one

/-- Every closed ball of nonnegative radius in a q-normed space is q-bounded. -/
theorem isQBounded_closedBall [IsQNorm p] (a : X) {r : ℝ} (hr : 0 ≤ r) :
    IsQBounded p (closedBall p a r) := by
  refine ⟨r + qnorm p a + 1, by linarith [qnorm_nonneg p a], fun x hx i ↦ ?_⟩
  have hle := (mem_closedBall_iff.mp hx) i
  calc p i x = p i ((x - a) + a) := by rw [sub_add_cancel]
    _ ≤ p i (x - a) + p i a := map_add_le_add (p i) (x - a) a
    _ ≤ r + qnorm p a := add_le_add hle (apply_le_qnorm (p := p) a i)
    _ < r + qnorm p a + 1 := lt_add_one _

/-- Every finitely enumerable subset of a q-normed space is q-bounded. -/
theorem IsFinitelyEnumerable.isQBounded [IsQNorm p] {S : Set X} (hS : IsFinitelyEnumerable S) :
    IsQBounded p S := by
  refine hS.induction_on (fun a ↦ isQBounded_singleton a) (fun a T _ ⟨r, hr, hT⟩ ↦ ?_)
  refine ⟨max r (qnorm p a + 1), lt_max_of_lt_left hr, fun x hx i ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hx with rfl | hxT
  · exact ((apply_le_qnorm (p := p) x i).trans_lt (lt_add_one _)).trans_le (le_max_right _ _)
  · exact (hT x hxT i).trans_le (le_max_left _ _)

/-- A subset `S ⊆ X` is totally bounded with respect to `p` if every `ε > 0` admits a finitely
enumerable `ε`-approximation to `S`. -/
def IsQTotallyBounded (p : SeminormFamily ℝ X I) (S : Set X) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∃ A : Set X, IsFinitelyEnumerable A ∧ IsEpsApprox p S A ε

theorem isQTotallyBounded_def (p : SeminormFamily ℝ X I) (S : Set X) :
    IsQTotallyBounded p S =
      ∀ {ε : ℝ}, 0 < ε → ∃ A : Set X, IsFinitelyEnumerable A ∧ IsEpsApprox p S A ε := by rfl

@[simp, grind =] theorem isQTotallyBounded_iff {S : Set X} :
    IsQTotallyBounded p S ↔
      ∀ {ε : ℝ}, 0 < ε → ∃ A : Set X, IsFinitelyEnumerable A ∧ IsEpsApprox p S A ε := by rfl

/-- Any q-totally bounded subset is nonempty. -/
theorem IsQTotallyBounded.nonempty {S : Set X} (hS : IsQTotallyBounded p S) : S.Nonempty :=
  let ⟨_, hA, hAS, _⟩ := hS one_pos
  (isFinitelyEnumerable_iff.mp hA).1.mono hAS

/-- The empty set is not q-totally bounded (since approximations must be finitely enumerable, hence
nonempty). -/
theorem not_isQTotallyBounded_empty (p : SeminormFamily ℝ X I) : ¬ IsQTotallyBounded p ∅ :=
  fun h ↦ by obtain ⟨_, hx⟩ := h.nonempty; exact hx

/-- Every finitely enumerable set is q-totally bounded. -/
theorem IsFinitelyEnumerable.isQTotallyBounded {S : Set X} (hS : IsFinitelyEnumerable S) :
    IsQTotallyBounded p S :=
  fun hε ↦ ⟨S, hS, isEpsApprox_self hε⟩

/-- Every singleton `{a}` is q-totally bounded. -/
theorem isQTotallyBounded_singleton (p : SeminormFamily ℝ X I) (a : X) :
    IsQTotallyBounded p {a} :=
  (isFinitelyEnumerable_singleton a).isQTotallyBounded

/-- Every q-totally bounded subset of a q-normed space is q-bounded. -/
theorem IsQTotallyBounded.isQBounded [IsQNorm p] {S : Set X} (hS : IsQTotallyBounded p S) :
    IsQBounded p S := by
  obtain ⟨A, hA, _, happrox⟩ := hS one_pos
  obtain ⟨r₀, hr₀, hAbdd⟩ := hA.isQBounded (p := p)
  refine ⟨1 + r₀, by positivity, fun x hxS i ↦ ?_⟩
  obtain ⟨x', hx'A, hx'⟩ := happrox x hxS
  calc p i x = p i ((x - x') + x') := by rw [sub_add_cancel]
    _ ≤ p i (x - x') + p i x' := map_add_le_add (p i) (x - x') x'
    _ < 1 + r₀ := add_lt_add (hx' i) (hAbdd x' hx'A i)

/-- Negating a q-totally bounded set yields a q-totally bounded set. -/
theorem IsQTotallyBounded.neg {S : Set X} (hS : IsQTotallyBounded p S) :
    IsQTotallyBounded p (-S) := by
  intro ε hε
  obtain ⟨A, hA, hAS, happrox⟩ := hS hε
  refine ⟨-A, ?_, Set.neg_subset_neg.mpr hAS, fun x hx ↦ ?_⟩
  · simpa only [Set.image_neg_eq_neg] using hA.image (-·)
  · obtain ⟨x', hx'A, hx'⟩ := happrox (-x) (Set.mem_neg.mp hx)
    refine ⟨-x', Set.neg_mem_neg.mpr hx'A, fun i ↦ ?_⟩
    have heq : x - -x' = -((-x) - x') := by abel
    rw [heq, map_neg_eq_map]
    exact hx' i

/-- On a real seminormed space `(E, ‖·‖)`, q-total boundedness with respect to `normQNormFamily E`
is equivalent to being nonempty and `TotallyBounded` in the metric sense. -/
theorem isQTotallyBounded_normQNormFamily_iff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} :
    IsQTotallyBounded (normQNormFamily E) S ↔ S.Nonempty ∧ TotallyBounded S := by
  constructor
  · intro hS
    refine ⟨hS.nonempty, Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_⟩
    obtain ⟨A, hA, _, happrox⟩ := hS hε
    refine ⟨A, (isFinitelyEnumerable_iff.mp hA).2, fun x hxS ↦ ?_⟩
    obtain ⟨x', hx'A, hx'⟩ := happrox x hxS
    refine Set.mem_iUnion₂.mpr ⟨x', hx'A, ?_⟩
    simpa [Metric.mem_ball, dist_eq_norm, normQNormFamily_apply] using hx' ()
  · rintro ⟨hSne, htb⟩ ε hε
    obtain ⟨A, hAS, hAfin, hcov⟩ := Metric.finite_approx_of_totallyBounded htb ε hε
    have hAne : A.Nonempty := by
      obtain ⟨x₀, hx₀S⟩ := hSne
      obtain ⟨x₀', hx₀'A, _⟩ := Set.mem_iUnion₂.mp (hcov hx₀S)
      exact ⟨x₀', hx₀'A⟩
    refine ⟨A, isFinitelyEnumerable_iff.mpr ⟨hAne, hAfin⟩, hAS, fun x hxS ↦ ?_⟩
    obtain ⟨x', hx'A, hx'⟩ := Set.mem_iUnion₂.mp (hcov hxS)
    refine ⟨x', hx'A, fun _ ↦ ?_⟩
    simpa [Metric.mem_ball, dist_eq_norm, normQNormFamily_apply] using hx'

end DefinitionsAndBasic

/-! ### 2. Uniform Continuity, Bounded Linear Maps & Real Suprema/Infima -/

section UniformContinuityAndExtrema

variable {I J X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {pX : SeminormFamily ℝ X I} {pY : SeminormFamily ℝ Y J}

/-- Whole-space uniform q-continuity restricts to uniform q-continuity on every subset `S ⊆ X`. -/
theorem IsQUniformContinuousUniv.isQUniformContinuousOn {g : X → Y}
    (hg : IsQUniformContinuousUniv pX pY g) (S : Set X) :
    IsQUniformContinuousOn pX pY (S.domRestrict g) := by
  rw [isQUniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := (isQUniformContinuousUniv_iff.mp hg) ε hε
  exact ⟨δ, isContinuityAssociate_iff.mpr ⟨hδ, fun x x' hx ↦ huc x.1 x'.1 hx⟩⟩

/-- Uniformly q-continuous images of q-totally bounded sets are q-totally bounded. -/
theorem IsQTotallyBounded.range_of_isQUniformContinuousOn {S : Set X}
    (hS : IsQTotallyBounded pX S) {f : S → Y} (hf : IsQUniformContinuousOn pX pY f) :
    IsQTotallyBounded pY (Set.range f) := by
  intro ε hε
  obtain ⟨δ, hca⟩ := (isQUniformContinuousOn_iff.mp hf) (ε / 2) (half_pos hε)
  obtain ⟨hδ, huc⟩ := isContinuityAssociate_iff.mp hca
  obtain ⟨A, hA, hAS, happrox⟩ := hS hδ
  obtain ⟨hAne, hAfin⟩ := isFinitelyEnumerable_iff.mp hA
  let A' : Set S := Subtype.val ⁻¹' A
  have hA'ne : A'.Nonempty := by
    obtain ⟨a, ha⟩ := hAne
    exact ⟨⟨a, hAS ha⟩, ha⟩
  have hA'fin : A'.Finite := hAfin.preimage Subtype.val_injective.injOn
  refine ⟨f '' A', (isFinitelyEnumerable_iff.mpr ⟨hA'ne, hA'fin⟩).image f,
    Set.image_subset_range f A', ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨x', hx'A, hx'⟩ := happrox x.1 x.2
  refine ⟨f ⟨x', hAS hx'A⟩, ⟨⟨x', hAS hx'A⟩, hx'A, rfl⟩, fun j ↦ ?_⟩
  have hle : pY j (f x - f ⟨x', hAS hx'A⟩) ≤ ε / 2 := by
    by_contra! hgt
    obtain ⟨i, hi⟩ := huc x ⟨x', hAS hx'A⟩ ⟨j, hgt⟩
    exact hi.not_gt (hx' i)
  exact hle.trans_lt (half_lt_self hε)

/-- Image form of uniform q-continuity preservation for whole-space uniformly q-continuous maps
`g : X → Y`. -/
theorem IsQTotallyBounded.image_of_isQUniformContinuousUniv {S : Set X}
    (hS : IsQTotallyBounded pX S) {g : X → Y} (hg : IsQUniformContinuousUniv pX pY g) :
    IsQTotallyBounded pY (g '' S) := by
  rw [← Set.range_domRestrict]
  exact hS.range_of_isQUniformContinuousOn (hg.isQUniformContinuousOn S)

/-- Every q-bounded linear mapping sends q-totally bounded subsets to q-totally bounded subsets. -/
theorem IsQBoundedLinear.isQTotallyBounded_image [IsQNorm pX] {u : X →ₗ[ℝ] Y}
    (hu : IsQBoundedLinear pX pY u) {S : Set X} (hS : IsQTotallyBounded pX S) :
    IsQTotallyBounded pY (u '' S) :=
  hS.image_of_isQUniformContinuousUniv (isQUniformContinuousUniv_iff_isQBoundedLinear.mpr hu)

private lemma isOrderLocatedAbove_of_isQTotallyBounded_real {T : Set ℝ}
    (hT : IsQTotallyBounded (normQNormFamily ℝ) T) : IsOrderLocatedAbove T := by
  rw [isOrderLocatedAbove_iff]
  intro α β hαβ
  obtain ⟨A, hA, hAT, happrox⟩ := hT (half_pos (sub_pos.mpr hαβ))
  have hsplit : (∀ a ∈ A, a < (α + β) / 2) ∨ (∃ a ∈ A, α < a) := by
    refine IsFinitelyEnumerable.induction_on
      (P := fun S ↦ (∀ a ∈ S, a < (α + β) / 2) ∨ (∃ a ∈ S, α < a))
      hA (fun a ↦ ?_) (fun a U _ ih ↦ ?_)
    · rcases lt_or_ge a ((α + β) / 2) with ha | ha
      · exact Or.inl fun _ h ↦ h ▸ ha
      · exact Or.inr ⟨a, rfl, by linarith⟩
    · rcases lt_or_ge a ((α + β) / 2) with ha | ha
      · rcases ih with hU | ⟨u, hu, hαu⟩
        · refine Or.inl ?_
          rintro u (rfl | hu)
          exacts [ha, hU u hu]
        · exact Or.inr ⟨u, Set.mem_insert_of_mem a hu, hαu⟩
      · exact Or.inr ⟨a, Set.mem_insert a U, by linarith⟩
  rcases hsplit with hlt | ⟨a, haA, hαa⟩
  · refine Or.inl fun t ht ↦ ?_
    obtain ⟨a, haA, ha⟩ := happrox t ht
    have hlt_norm := ha ()
    simp only [normQNormFamily_apply, Real.norm_eq_abs, abs_lt] at hlt_norm
    linarith [hlt a haA]
  · exact Or.inr ⟨a, hAT haA, hαa⟩

private lemma exists_isLUB_of_isQTotallyBounded_real {T : Set ℝ}
    (hT : IsQTotallyBounded (normQNormFamily ℝ) T) : ∃ M : ℝ, IsLUB T M := by
  have hbdd : BddAbove T := by
    obtain ⟨r, _, hr⟩ := hT.isQBounded
    refine ⟨r, fun t ht ↦ ?_⟩
    have htr := hr t ht ()
    simp only [normQNormFamily_apply, Real.norm_eq_abs, abs_lt] at htr
    linarith
  exact exists_isLUB_of_isOrderLocatedAbove hT.nonempty hbdd
    (isOrderLocatedAbove_of_isQTotallyBounded_real hT)

/-- Every q-totally bounded subset `T ⊆ ℝ` admits both a supremum and an infimum, proved
constructively via order-locatedness above (`exists_isLUB_of_isOrderLocatedAbove`). -/
theorem IsQTotallyBounded.exists_isLUB_and_exists_isGLB_real {T : Set ℝ}
    (hT : IsQTotallyBounded (normQNormFamily ℝ) T) :
    (∃ M : ℝ, IsLUB T M) ∧ (∃ m : ℝ, IsGLB T m) := by
  refine ⟨exists_isLUB_of_isQTotallyBounded_real hT, ?_⟩
  obtain ⟨M, hM⟩ := exists_isLUB_of_isQTotallyBounded_real hT.neg
  refine ⟨-M, fun t ht ↦ by linarith [hM.1 (Set.neg_mem_neg.mpr ht)], fun c hc ↦ ?_⟩
  have hle : M ≤ -c := hM.2 fun u hu ↦ by linarith [hc (Set.mem_neg.mp hu)]
  linarith

/-- Any uniformly q-continuous real-valued function on a q-totally bounded subset attains a least
upper bound and greatest lower bound on its range. -/
theorem IsQTotallyBounded.exists_isLUB_and_exists_isGLB_range {S : Set X}
    (hS : IsQTotallyBounded pX S) {f : S → ℝ}
    (hf : IsQUniformContinuousOn pX (normQNormFamily ℝ) f) :
    (∃ M : ℝ, IsLUB (Set.range f) M) ∧ (∃ m : ℝ, IsGLB (Set.range f) m) :=
  IsQTotallyBounded.exists_isLUB_and_exists_isGLB_real
    (hS.range_of_isQUniformContinuousOn hf)

/-- Image form of supremum and infimum existence for whole-space uniformly q-continuous real
functions on a q-totally bounded subset. -/
theorem IsQTotallyBounded.exists_isLUB_and_exists_isGLB_image {S : Set X}
    (hS : IsQTotallyBounded pX S) {g : X → ℝ}
    (hg : IsQUniformContinuousUniv pX (normQNormFamily ℝ) g) :
    (∃ M : ℝ, IsLUB (g '' S) M) ∧ (∃ m : ℝ, IsGLB (g '' S) m) := by
  rw [← Set.range_domRestrict]
  exact hS.exists_isLUB_and_exists_isGLB_range (hg.isQUniformContinuousOn S)

end UniformContinuityAndExtrema

/-! ### 3. Normability Equivalence & Located Subsets of Totally Bounded Sets -/

section NormabilityAndLocatedness

variable {I X : Type*} [AddCommGroup X] [Module ℝ X] {pX : SeminormFamily ℝ X I}

/-- Constructive equivalence on any nonempty pointwise bounded seminorm family: every element of
`X` is normable iff every q-totally bounded subset of `X` is located in `X`. -/
theorem forall_isNormable_iff_forall_isQTotallyBounded_isQLocated_of_bddAbove [Nonempty I]
    (hbdd : ∀ z : X, BddAbove (Set.range fun i ↦ pX i z)) :
    (∀ x : X, IsNormable pX x) ↔
      (∀ K : Set X, IsQTotallyBounded pX K → IsQLocated pX K) := by
  constructor
  · intro hnorm K hK
    rw [isQLocated_iff]
    refine ⟨hK.nonempty, fun x α β hαβ ↦ ?_⟩
    obtain ⟨S, hS, hSK, happrox⟩ := hK (half_pos (sub_pos.mpr hαβ))
    have hSloc : IsQLocated pX S :=
      isQLocated_of_isFinitelyEnumerable (isQLocated_singleton_of_forall_isNormable hnorm) hS
    rcases (isQLocated_iff.mp hSloc).2 x ((α + β) / 2) β (by linarith) with
      hgt | ⟨s, hsS, hlt⟩
    · refine Or.inl fun y hyK ↦ ?_
      obtain ⟨s, hsS, hs⟩ := happrox y hyK
      obtain ⟨i, hi⟩ := hgt s hsS
      refine ⟨i, ?_⟩
      have htri := map_add_le_add (pX i) (x - y) (y - s)
      rw [sub_add_sub_cancel] at htri
      linarith [hs i]
    · exact Or.inr ⟨s, hSK hsS, hlt⟩
  · intro hloc
    have hsing : ∀ a : X, IsQLocated pX {a} :=
      fun a ↦ hloc {a} (isQTotallyBounded_singleton pX a)
    exact ((located_zero_normable_tfae_of_bddAbove hbdd).out 3 2).mp hsing

/-- On a q-normed space, every element is normable iff every q-totally bounded subset is located. -/
theorem forall_isNormable_iff_forall_isQTotallyBounded_isQLocated [IsQNorm pX] :
    (∀ x : X, IsNormable pX x) ↔
      (∀ K : Set X, IsQTotallyBounded pX K → IsQLocated pX K) := by
  have : Nonempty I := IsQNorm.index_nonempty pX
  exact forall_isNormable_iff_forall_isQTotallyBounded_isQLocated_of_bddAbove
    IsQNorm.bddAbove_range

/-- Every q-totally bounded subset of a q-normed space is located under standard Lean axioms. -/
theorem IsQTotallyBounded.isQLocated [IsQNorm pX] {K : Set X} (hK : IsQTotallyBounded pX K) :
    IsQLocated pX K :=
  forall_isNormable_iff_forall_isQTotallyBounded_isQLocated.mp isNormable_of_isQNorm K hK

/-- Any subset `S ⊆ K` that is located in a q-totally bounded set `K` is itself q-totally
bounded. -/
theorem IsQTotallyBounded.of_isQLocatedIn {K S : Set X} (hK : IsQTotallyBounded pX K)
    (hSK : S ⊆ K) (hloc : IsQLocatedIn pX K S) : IsQTotallyBounded pX S := by
  classical
  intro ε hε
  obtain ⟨A, hA, hAK, happrox⟩ := hK (by positivity : 0 < ε / 3)
  obtain ⟨_, hAfin⟩ := isFinitelyEnumerable_iff.mp hA
  obtain ⟨hSne, hKloc⟩ := isQLocatedIn_iff.mp hloc
  let P : Set X := {x ∈ A | ∃ s ∈ S, ∀ i : I, pX i (x - s) < 2 * ε / 3}
  let Q : Set X := {x ∈ A | ∀ s ∈ S, ∃ i : I, ε / 3 < pX i (x - s)}
  have hPQ : ∀ x ∈ A, x ∈ P ∨ x ∈ Q := by
    intro x hxA
    rcases hKloc x (hAK hxA) (ε / 3) (2 * ε / 3) (by linarith) with hQ | hP
    · exact Or.inr ⟨hxA, hQ⟩
    · exact Or.inl ⟨hxA, hP⟩
  let sChoice : P → X := fun x ↦ Classical.choose x.2.2
  have hsChoice_mem : ∀ x : P, sChoice x ∈ S := fun x ↦ (Classical.choose_spec x.2.2).1
  have hsChoice_lt : ∀ (x : P) (i : I), pX i (x.1 - sChoice x) < 2 * ε / 3 :=
    fun x i ↦ (Classical.choose_spec x.2.2).2 i
  let B : Set X := Set.range sChoice
  have hPfin : P.Finite := hAfin.subset fun _ hx ↦ hx.1
  let _ : Finite P := hPfin.to_subtype
  have hBfin : B.Finite := Set.finite_range sChoice
  have hBS : B ⊆ S := by
    rintro _ ⟨x, rfl⟩
    exact hsChoice_mem x
  have happroxS : ∀ s ∈ S, ∃ s' ∈ B, ∀ i : I, pX i (s - s') < ε := by
    intro s hsS
    obtain ⟨x, hxA, hx_lt⟩ := happrox s (hSK hsS)
    have hxNotQ : x ∉ Q := by
      intro hxQ
      obtain ⟨i, hi⟩ := hxQ.2 s hsS
      rw [map_sub_rev] at hi
      exact hi.not_gt (hx_lt i)
    have hxP : x ∈ P := (hPQ x hxA).resolve_right hxNotQ
    refine ⟨sChoice ⟨x, hxP⟩, ⟨⟨x, hxP⟩, rfl⟩, fun i ↦ ?_⟩
    calc pX i (s - sChoice ⟨x, hxP⟩)
        = pX i ((s - x) + (x - sChoice ⟨x, hxP⟩)) := by rw [sub_add_sub_cancel]
      _ ≤ pX i (s - x) + pX i (x - sChoice ⟨x, hxP⟩) := map_add_le_add (pX i) _ _
      _ < ε / 3 + 2 * ε / 3 := add_lt_add (hx_lt i) (hsChoice_lt ⟨x, hxP⟩ i)
      _ = ε := by ring
  have hBne : B.Nonempty := by
    obtain ⟨s₀, hs₀⟩ := hSne
    obtain ⟨s', hs'B, _⟩ := happroxS s₀ hs₀
    exact ⟨s', hs'B⟩
  exact ⟨B, isFinitelyEnumerable_iff.mpr ⟨hBne, hBfin⟩, hBS, happroxS⟩

end NormabilityAndLocatedness

end Papers.arxiv_2606_25236
