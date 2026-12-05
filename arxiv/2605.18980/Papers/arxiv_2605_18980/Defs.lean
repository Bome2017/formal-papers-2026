module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Abel Castellanos-Joo, Deepak Kapur,
   "Computing Certificates in Archimedean Univariate Saturated Quadratic Modules",
   arXiv:2605.18980 (v1), https://arxiv.org/abs/2605.18980. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.QuadraticModule.Basic
public import PaperLib.FieldTheory.IsRealClosed.Basic
public import PaperLib.FieldTheory.IsRealClosed.RealClosure
public import PaperLib.Optimization.SumOfSquares.UnivariateBasicLemma
public import TauCeti.Algebra.Polynomial.Eval.OneSided

import PaperLib.FieldTheory.IsRealClosed.Polynomial
import PaperLib.ModelTheory.Geometric.OMinimal.IntervalAlgebra
import TauCeti.Algebra.Order.Ring.Ordering.Map
import TauCeti.Algebra.Polynomial.Eval.Infinity
import TauCeti.Algebra.Polynomial.RealClosed.Map
import TauCeti.Algebra.Polynomial.RealClosed.Sign
import TauCeti.FieldTheory.RealClosure.AbstractRolle
import TauCeti.FieldTheory.RealClosure.Hom

/-!
# Shared Definitions, Saturation, Natural Generators, and Interval Decompositions

Foundational definitions and structural lemmas for `arXiv:2605.18980v1`:

1. `posSet` ($\mathrm{Pos}(S)$) and `posPlusSet` ($\mathrm{Pos}^+(S)$).
2. Quadratic module saturation `quadraticModuleSaturation`, `IsSaturatedQuadraticModule`, and
   Marshall's semantic characterization (Proposition 2.6.1, `main.tex:550-559`). Note that
   `main.tex:546` colloquially describes saturation as the smallest intersection of all quadratic
   modules containing $Q$; we use Marshall's canonical ordering-intersection definition
   (`⋂ P ordering, Q ≤ P`) so Proposition 2.6.1 holds faithfully without trivializing to `Q`.
3. Natural generators `naturalGenerators` ($\mathrm{Nat}(S)$) and endpoint predicates
   `IsLeftEndpoint`, `IsRightEndpoint`, `IsGapEndpoints` (`main.tex:568-587`).
4. Ordered disjoint closed-interval decompositions `unionIcc`, `IsOrderedIntervalFamily`, and
   extraction from bounded finite-generator `uniBasicClosedSet G` (`main.tex:478-481`).
5. Quadratic-module / preordering explicit finite-sum bridges, `compNeg` ($X \mapsto -X$), and
   one-sided derivative sign / root-multiplicity helpers.
-/

public section

namespace Papers.arxiv_2605_18980

open Polynomial Set

/-! ### Positivity Cones and Quadratic Module Saturation -/

section PositivityAndSaturation

/-- The cone `Pos(S)` of univariate polynomials over `K` nonnegative on `S : Set K`. -/
def posSet {K : Type*} [CommSemiring K] [Preorder K] (S : Set K) : Set K[X] :=
  {f : K[X] | ∀ x ∈ S, 0 ≤ f.eval x}

/-- Definitional formula for `posSet`. -/
theorem posSet_def {K : Type*} [CommSemiring K] [Preorder K] (S : Set K) :
    posSet S = {f : K[X] | ∀ x ∈ S, 0 ≤ f.eval x} := by rfl

/-- Membership characterization for `posSet`. -/
@[simp, grind =]
theorem mem_posSet_iff {K : Type*} [CommSemiring K] [Preorder K] {S : Set K} {f : K[X]} :
    f ∈ posSet S ↔ ∀ x ∈ S, 0 ≤ f.eval x := by rfl

/-- The set `Pos⁺(S)` of univariate polynomials over `K` strictly positive on `S : Set K`. -/
def posPlusSet {K : Type*} [CommSemiring K] [Preorder K] (S : Set K) : Set K[X] :=
  {f : K[X] | ∀ x ∈ S, 0 < f.eval x}

/-- Definitional formula for `posPlusSet`. -/
theorem posPlusSet_def {K : Type*} [CommSemiring K] [Preorder K] (S : Set K) :
    posPlusSet S = {f : K[X] | ∀ x ∈ S, 0 < f.eval x} := by rfl

/-- Membership characterization for `posPlusSet`. -/
@[simp, grind =]
theorem mem_posPlusSet_iff {K : Type*} [CommSemiring K] [Preorder K] {S : Set K} {f : K[X]} :
    f ∈ posPlusSet S ↔ ∀ x ∈ S, 0 < f.eval x := by rfl

/-- Every polynomial in `posPlusSet S` belongs to `posSet S`. -/
theorem posPlusSet_subset_posSet {K : Type*} [CommSemiring K] [Preorder K] (S : Set K) :
    posPlusSet S ⊆ posSet S := fun _ hf x hx ↦ (hf x hx).le

/-- The saturation `M̃` of an additive submonoid (quadratic module) `M` in a commutative ring `A`,
defined as the intersection of all ring orderings containing `M` (Marshall 2008, §2.6). -/
def quadraticModuleSaturation {A : Type*} [CommRing A] (M : AddSubmonoid A) : AddSubmonoid A :=
  ⨅ (P : Subsemiring A) (_ : P.IsOrdering) (_ : (M : Set A) ⊆ P), P.toAddSubmonoid

/-- Definitional formula for `quadraticModuleSaturation`. -/
theorem quadraticModuleSaturation_def {A : Type*} [CommRing A] (M : AddSubmonoid A) :
    quadraticModuleSaturation M =
      ⨅ (P : Subsemiring A) (_ : P.IsOrdering) (_ : (M : Set A) ⊆ P), P.toAddSubmonoid := by rfl

/-- Membership characterization for `quadraticModuleSaturation`. -/
@[simp, grind =]
theorem mem_quadraticModuleSaturation_iff {A : Type*} [CommRing A] {M : AddSubmonoid A}
    {x : A} :
    x ∈ quadraticModuleSaturation M ↔
      ∀ P : Subsemiring A, P.IsOrdering → (M : Set A) ⊆ P → x ∈ P := by
  simp [quadraticModuleSaturation_def, AddSubmonoid.mem_iInf]

/-- Every submonoid is contained in its saturation. -/
theorem le_quadraticModuleSaturation {A : Type*} [CommRing A] (M : AddSubmonoid A) :
    M ≤ quadraticModuleSaturation M := by
  intro x hx
  rw [mem_quadraticModuleSaturation_iff]
  intro P _ hMP
  exact hMP hx

/-- A quadratic module `M` is saturated (`IsSaturatedQuadraticModule M`) if `M̃ = M`. -/
def IsSaturatedQuadraticModule {A : Type*} [CommRing A] (M : AddSubmonoid A) : Prop :=
  quadraticModuleSaturation M = M

/-- Definitional formula for `IsSaturatedQuadraticModule`. -/
theorem isSaturatedQuadraticModule_def {A : Type*} [CommRing A] (M : AddSubmonoid A) :
    IsSaturatedQuadraticModule M = (quadraticModuleSaturation M = M) := by rfl

/-- Characterization of `IsSaturatedQuadraticModule` by reverse inclusion. -/
theorem isSaturatedQuadraticModule_iff {A : Type*} [CommRing A] {M : AddSubmonoid A} :
    IsSaturatedQuadraticModule M ↔ quadraticModuleSaturation M ≤ M := by
  rw [isSaturatedQuadraticModule_def]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (le_quadraticModuleSaturation M)⟩

private lemma isOrdering_nonneg (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (Subsemiring.nonneg K).IsOrdering := by
  refine Subsemiring.IsPreordering.isOrdering_of_isSpanning ?_ ?_
  · refine ⟨?_, ?_⟩
    · rintro x ⟨y, rfl⟩
      change 0 ≤ y * y
      exact mul_self_nonneg y
    · intro h
      change 0 ≤ (-1 : K) at h; linarith [zero_lt_one' K]
  · rw [Subsemiring.isSpanning_def]
    intro x
    change 0 ≤ x ∨ 0 ≤ -x
    rcases le_total 0 x with h | h
    · exact Or.inl h
    · exact Or.inr (neg_nonneg.mpr h)

private lemma exists_sign_agree_finite {K L : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    [IsRealClosed L] (ι : K →+* L) (P : Finset K[X]) (y : L) :
    ∃ x : K, ∀ p ∈ P, SignType.sign ((p.map ι).eval y) = SignType.sign (p.eval x) := by
  classical
  have hι : StrictMono ι := ι.strictMono_of_isRealClosed
  let Q : K[X] := ∏ p ∈ P.filter (· ≠ 0), p
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (Finset.mem_filter.mp hp).2
  let S : Finset K := Q.roots.toFinset
  have hQ_roots_L : ∀ z : L, (Q.map ι).eval z = 0 → ∃ r ∈ S, z = ι r := by
    intro z hz
    have hz' : z ∈ (Q.map ι).roots := (mem_roots (Polynomial.map_ne_zero hQ0)).mpr hz
    rw [roots_map_of_isRealClosed, Multiset.mem_map] at hz'
    obtain ⟨r, hr, rfl⟩ := hz'
    exact ⟨r, Multiset.mem_toFinset.mpr hr, rfl⟩
  by_cases hyS : ∃ r ∈ S, y = ι r
  · obtain ⟨r, _, rfl⟩ := hyS
    refine ⟨r, fun p _ ↦ ?_⟩
    rw [eval_map_apply]
    exact hι.sign_comp (p.eval r)
  · push Not at hyS
    let L_set := S.filter fun r ↦ ι r < y
    let R_set := S.filter fun r ↦ y < ι r
    let x : K :=
      if hL : L_set.Nonempty then
        if hR : R_set.Nonempty then (L_set.max' hL + R_set.min' hR) / 2 else L_set.max' hL + 1
      else if hR : R_set.Nonempty then R_set.min' hR - 1 else 0
    have hx_L : ∀ hL : L_set.Nonempty, ι (L_set.max' hL) < ι x := fun hL ↦ by
      apply hι
      by_cases hR : R_set.Nonempty <;> simp only [x, hL, hR, ↓reduceDIte]
      · exact left_lt_add_div_two.mpr (hι.lt_iff_lt.mp
          ((Finset.mem_filter.mp (L_set.max'_mem hL)).2.trans
            (Finset.mem_filter.mp (R_set.min'_mem hR)).2))
      · exact lt_add_one _
    have hx_R : ∀ hR : R_set.Nonempty, ι x < ι (R_set.min' hR) := fun hR ↦ by
      apply hι
      by_cases hL : L_set.Nonempty <;> simp only [x, hL, hR, ↓reduceDIte]
      · exact add_div_two_lt_right.mpr (hι.lt_iff_lt.mp
          ((Finset.mem_filter.mp (L_set.max'_mem hL)).2.trans
            (Finset.mem_filter.mp (R_set.min'_mem hR)).2))
      · exact sub_one_lt _
    have hx_no : ∀ z ∈ Set.uIcc y (ι x), (Q.map ι).eval z ≠ 0 := fun z hz hz0 ↦ by
      obtain ⟨r, hr, rfl⟩ := hQ_roots_L z hz0
      rcases lt_trichotomy (ι r) y with hlt | heq | hgt
      · have hrL : r ∈ L_set := Finset.mem_filter.mpr ⟨hr, hlt⟩
        have h1 := hι.monotone (L_set.le_max' r hrL)
        have h2 := hx_L ⟨r, hrL⟩
        rcases Set.mem_uIcc.mp hz with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      · exact hyS r hr heq.symm
      · have hrR : r ∈ R_set := Finset.mem_filter.mpr ⟨hr, hgt⟩
        have h1 := hι.monotone (R_set.min'_le r hrR)
        have h2 := hx_R ⟨r, hrR⟩
        rcases Set.mem_uIcc.mp hz with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    refine ⟨x, fun p hp ↦ ?_⟩
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hp_no : ∀ z ∈ Set.uIcc y (ι x), (p.map ι).eval z ≠ 0 := fun z hz hzp ↦
        hx_no z hz (by
          have hp_mem : p ∈ P.filter (· ≠ 0) := Finset.mem_filter.mpr ⟨hp, hp0⟩
          obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun a : K[X] ↦ a) hp_mem
          dsimp only [Q]
          rw [hq, Polynomial.map_mul, eval_mul, hzp, zero_mul])
      have hconst : SignType.sign ((p.map ι).eval y) = SignType.sign ((p.map ι).eval (ι x)) := by
        rcases le_total y (ι x) with hyx | hxy
        · exact (p.map ι).sign_eval_const hyx fun z hz ↦ hp_no z (Set.uIcc_of_le hyx ▸ hz)
        · exact ((p.map ι).sign_eval_const hxy fun z hz ↦ hp_no z (Set.uIcc_of_ge hxy ▸ hz)).symm
      rw [hconst, eval_map_apply]
      exact hι.sign_comp (p.eval x)

/-- **Marshall (2008), Proposition 2.6.1 (1)** (`sec:preliminaries-1`, `main.tex:550-559`):
for a finite `G : Finset K[X]` over an ordered real closed field `K`, the saturation of
`QM(G)` equals `{f ∈ K[X] | f ≥ 0 on uniBasicClosedSet G}`. -/
theorem quadraticModuleSaturation_quadraticModuleClosure_eq {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] (G : Finset K[X]) :
    (quadraticModuleSaturation (AddSubmonoid.quadraticModuleClosure (G : Set K[X])) : Set K[X]) =
      posSet (uniBasicClosedSet (G : Set K[X])) := by
  ext f
  rw [SetLike.mem_coe, mem_quadraticModuleSaturation_iff, mem_posSet_iff]
  constructor
  · intro hf x hx
    let Px : Subsemiring K[X] := (Subsemiring.nonneg K).comap (Polynomial.evalRingHom x)
    have hPx_ord : Px.IsOrdering := (isOrdering_nonneg K).comap (Polynomial.evalRingHom x)
    have hQM_le : (AddSubmonoid.quadraticModuleClosure (G : Set K[X]) : Set K[X]) ⊆ Px := by
      intro q hq
      change 0 ≤ q.eval x
      exact eval_nonneg_of_mem_quadraticModuleClosure hq hx
    exact hf Px hPx_ord hQM_le
  · intro hf P hP hQP
    obtain ⟨F, _, order, hoF, hrF, φ, _, hmem⟩ := hP.exists_realClosed_ringHom
    let _ := order
    have _ := hoF
    have _ := hrF
    let ι : K →+* F := φ.comp Polynomial.C
    let y : F := φ X
    have hφ_eval (p : K[X]) : φ p = (p.map ι).eval y := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, Polynomial.map_add, eval_add, hp, hq]
      | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
          map_mul, map_pow, eval_mul, eval_C, eval_pow, eval_X]
        rfl
    obtain ⟨x, hx⟩ := exists_sign_agree_finite ι (insert f G) y
    have hxG : x ∈ uniBasicClosedSet (G : Set K[X]) := fun g hg ↦ by
      have hgP : g ∈ P := hQP (AddSubmonoid.subset_quadraticModuleClosure _ hg)
      have h0 : 0 ≤ φ g := (hmem g).mp hgP
      rw [hφ_eval] at h0
      have hs := hx g (Finset.mem_insert_of_mem hg)
      rcases h0.eq_or_lt with h0' | hpos
      · rw [← h0', sign_zero] at hs
        exact (sign_eq_zero_iff.mp hs.symm).ge
      · rw [sign_pos hpos] at hs
        exact (sign_eq_one_iff.mp hs.symm).le
    have hfx : 0 ≤ f.eval x := hf x hxG
    have hs := hx f (Finset.mem_insert_self f G)
    have hfy : 0 ≤ (f.map ι).eval y := by
      rcases hfx.eq_or_lt with h0' | hpos
      · rw [← h0', sign_zero] at hs; exact (sign_eq_zero_iff.mp hs).ge
      · rw [sign_pos hpos] at hs; exact (sign_eq_one_iff.mp hs).le
    rw [hmem, hφ_eval]
    exact hfy

/-- **Marshall (2008), Proposition 2.6.1 (2)** (`sec:preliminaries-1`, `main.tex:550-559`):
for a finite `G : Finset K[X]`, `QM(G)` is saturated if and only if every polynomial nonnegative
on `uniBasicClosedSet G` lies in `QM(G)`. -/
theorem isSaturatedQuadraticModule_quadraticModuleClosure_iff {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] (G : Finset K[X]) :
    IsSaturatedQuadraticModule (AddSubmonoid.quadraticModuleClosure (G : Set K[X])) ↔
      ∀ f : K[X], f ∈ posSet (uniBasicClosedSet (G : Set K[X])) →
        f ∈ AddSubmonoid.quadraticModuleClosure (G : Set K[X]) := by
  rw [isSaturatedQuadraticModule_iff]
  constructor
  · intro h f hf
    apply h
    rw [← SetLike.mem_coe, quadraticModuleSaturation_quadraticModuleClosure_eq G]
    exact hf
  · intro h f hf
    apply h
    rw [← quadraticModuleSaturation_quadraticModuleClosure_eq G, SetLike.mem_coe]
    exact hf

end PositivityAndSaturation

/-! ### Natural Generators of a Semialgebraic Set -/

section NaturalGenerators

/-- `a ∈ S` is a left endpoint of `S : Set K` if `S ∩ (-∞, a) = ∅`. -/
def IsLeftEndpoint {K : Type*} [Preorder K] (S : Set K) (a : K) : Prop :=
  a ∈ S ∧ Disjoint (Set.Iio a) S

/-- Definitional formula for `IsLeftEndpoint`. -/
theorem isLeftEndpoint_def {K : Type*} [Preorder K] (S : Set K) (a : K) :
    IsLeftEndpoint S a = (a ∈ S ∧ Disjoint (Set.Iio a) S) := by rfl

/-- Characterization of `IsLeftEndpoint`. -/
@[simp, grind =]
theorem isLeftEndpoint_iff {K : Type*} [Preorder K] {S : Set K} {a : K} :
    IsLeftEndpoint S a ↔ a ∈ S ∧ Disjoint (Set.Iio a) S := by rfl

/-- Over a linear order, `a` is a left endpoint of `S` iff `a ∈ S` and `a ≤ x` for all `x ∈ S`. -/
theorem isLeftEndpoint_iff_forall_le {K : Type*} [LinearOrder K] {S : Set K} {a : K} :
    IsLeftEndpoint S a ↔ a ∈ S ∧ ∀ x ∈ S, a ≤ x := by
  rw [isLeftEndpoint_iff, Set.disjoint_left]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ not_lt.mp fun hlt ↦ h hlt hx,
    fun h x hlt hx ↦ not_le.mpr hlt (h x hx)⟩

/-- `d ∈ S` is a right endpoint of `S : Set K` if `S ∩ (d, ∞) = ∅`. -/
def IsRightEndpoint {K : Type*} [Preorder K] (S : Set K) (d : K) : Prop :=
  d ∈ S ∧ Disjoint (Set.Ioi d) S

/-- Definitional formula for `IsRightEndpoint`. -/
theorem isRightEndpoint_def {K : Type*} [Preorder K] (S : Set K) (d : K) :
    IsRightEndpoint S d = (d ∈ S ∧ Disjoint (Set.Ioi d) S) := by rfl

/-- Characterization of `IsRightEndpoint`. -/
@[simp, grind =]
theorem isRightEndpoint_iff {K : Type*} [Preorder K] {S : Set K} {d : K} :
    IsRightEndpoint S d ↔ d ∈ S ∧ Disjoint (Set.Ioi d) S := by rfl

/-- Over a linear order, `d` is a right endpoint of `S` iff `d ∈ S` and `x ≤ d` for all `x ∈ S`. -/
theorem isRightEndpoint_iff_forall_le {K : Type*} [LinearOrder K] {S : Set K} {d : K} :
    IsRightEndpoint S d ↔ d ∈ S ∧ ∀ x ∈ S, x ≤ d := by
  rw [isRightEndpoint_iff, Set.disjoint_left]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ not_lt.mp fun hlt ↦ h hlt hx,
    fun h x hlt hx ↦ not_le.mpr hlt (h x hx)⟩

/-- `(b, c)` is a gap pair of `S : Set K` if `b, c ∈ S`, `b < c`, and `(b, c) ∩ S = ∅`. -/
def IsGapEndpoints {K : Type*} [Preorder K] (S : Set K) (b c : K) : Prop :=
  b ∈ S ∧ c ∈ S ∧ b < c ∧ Disjoint (Set.Ioo b c) S

/-- Definitional formula for `IsGapEndpoints`. -/
theorem isGapEndpoints_def {K : Type*} [Preorder K] (S : Set K) (b c : K) :
    IsGapEndpoints S b c = (b ∈ S ∧ c ∈ S ∧ b < c ∧ Disjoint (Set.Ioo b c) S) := by rfl

/-- Characterization of `IsGapEndpoints`. -/
@[simp, grind =]
theorem isGapEndpoints_iff {K : Type*} [Preorder K] {S : Set K} {b c : K} :
    IsGapEndpoints S b c ↔ b ∈ S ∧ c ∈ S ∧ b < c ∧ Disjoint (Set.Ioo b c) S := by rfl

/-- Over a linear order, `(b, c)` is a gap pair iff `b < c` in `S` and every `x ∈ S` satisfies
`x ≤ b ∨ c ≤ x`. -/
theorem isGapEndpoints_iff_forall_mem {K : Type*} [LinearOrder K] {S : Set K} {b c : K} :
    IsGapEndpoints S b c ↔ b ∈ S ∧ c ∈ S ∧ b < c ∧ ∀ x ∈ S, x ≤ b ∨ c ≤ x := by
  rw [isGapEndpoints_iff, Set.disjoint_left]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h x hx
    by_contra! hnot
    exact h hnot hx
  · intro h x hx hxs
    obtain ⟨h1, h2⟩ := Set.mem_Ioo.mp hx
    rcases h x hxs with hxb | hcx
    · exact absurd hxb h1.not_ge
    · exact absurd hcx h2.not_ge

/-- The natural generators `Nat(S)` of `S : Set K` (`sec:preliminaries`, `main.tex:568-587`):
`{-1}` when `S = ∅`; otherwise `{X - a | IsLeftEndpoint S a} ∪
{(X - b)(X - c) | IsGapEndpoints S b c} ∪ {-(X - d) | IsRightEndpoint S d}`. -/
def naturalGenerators {K : Type*} [CommRing K] [LinearOrder K] (S : Set K) : Set K[X] :=
  {g : K[X] | (S = ∅ ∧ g = -1) ∨
    (∃ a, IsLeftEndpoint S a ∧ g = X - C a) ∨
    (∃ b c, IsGapEndpoints S b c ∧ g = (X - C b) * (X - C c)) ∨
    (∃ d, IsRightEndpoint S d ∧ g = -(X - C d))}

/-- Definitional formula for `naturalGenerators`. -/
theorem naturalGenerators_def {K : Type*} [CommRing K] [LinearOrder K] (S : Set K) :
    naturalGenerators S = {g : K[X] | (S = ∅ ∧ g = -1) ∨
      (∃ a, IsLeftEndpoint S a ∧ g = X - C a) ∨
      (∃ b c, IsGapEndpoints S b c ∧ g = (X - C b) * (X - C c)) ∨
      (∃ d, IsRightEndpoint S d ∧ g = -(X - C d))} := by rfl

/-- Membership characterization for `naturalGenerators`. -/
theorem mem_naturalGenerators_iff {K : Type*} [CommRing K] [LinearOrder K] {S : Set K}
    {g : K[X]} :
    g ∈ naturalGenerators S ↔ (S = ∅ ∧ g = -1) ∨
      (∃ a, IsLeftEndpoint S a ∧ g = X - C a) ∨
      (∃ b c, IsGapEndpoints S b c ∧ g = (X - C b) * (X - C c)) ∨
      (∃ d, IsRightEndpoint S d ∧ g = -(X - C d)) := by rfl

/-- The natural generators of the empty set are `{-1}`. -/
@[simp]
theorem naturalGenerators_empty {K : Type*} [CommRing K] [LinearOrder K] :
    naturalGenerators (∅ : Set K) = {-1} := by
  ext g
  simp [mem_naturalGenerators_iff]

/-- Every natural generator of `S` is nonnegative on `S`. -/
theorem eval_nonneg_of_mem_naturalGenerators {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {S : Set K} {g : K[X]} (hg : g ∈ naturalGenerators S) {x : K}
    (hx : x ∈ S) : 0 ≤ g.eval x := by
  rcases mem_naturalGenerators_iff.mp hg with ⟨rfl, _⟩ | ⟨a, ha, rfl⟩ |
      ⟨b, c, hbc, rfl⟩ | ⟨d, hd, rfl⟩
  · cases hx
  · simp only [eval_sub, eval_X, eval_C, sub_nonneg]
    exact (isLeftEndpoint_iff_forall_le.mp ha).2 x hx
  · simp only [eval_mul, eval_sub, eval_X, eval_C]
    rcases (isGapEndpoints_iff_forall_mem.mp hbc).2.2.2 x hx with hxb | hcx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxb)
        (sub_nonpos.mpr (hxb.trans hbc.2.2.1.le))
    · exact mul_nonneg (sub_nonneg.mpr (hbc.2.2.1.le.trans hcx)) (sub_nonneg.mpr hcx)
  · simp only [eval_neg, eval_sub, eval_X, eval_C, neg_nonneg, sub_nonpos]
    exact (isRightEndpoint_iff_forall_le.mp hd).2 x hx

end NaturalGenerators

/-! ### Ordered Disjoint Closed-Interval Decomposition -/

section OrderedIntervalFamily

/-- The finite union `⋃ i : Fin n, [a i, b i]` of closed intervals. -/
def unionIcc {K : Type*} [Preorder K] {n : ℕ} (a b : Fin n → K) : Set K :=
  ⋃ i : Fin n, Set.Icc (a i) (b i)

/-- Definitional formula for `unionIcc`. -/
theorem unionIcc_def {K : Type*} [Preorder K] {n : ℕ} (a b : Fin n → K) :
    unionIcc a b = ⋃ i : Fin n, Set.Icc (a i) (b i) := by rfl

/-- Membership characterization for `unionIcc`. -/
@[simp, grind =]
theorem mem_unionIcc_iff {K : Type*} [Preorder K] {n : ℕ} {a b : Fin n → K} {x : K} :
    x ∈ unionIcc a b ↔ ∃ i : Fin n, a i ≤ x ∧ x ≤ b i := by
  simp [unionIcc_def, Set.mem_Icc]

/-- `unionIcc` of zero intervals is `∅`. -/
@[simp]
theorem unionIcc_zero {K : Type*} [Preorder K] (a b : Fin 0 → K) :
    unionIcc a b = ∅ := by
  ext x; simp

/-- Predicate that `(a, b)` forms an ordered family of nonempty, separated closed intervals:
`a i ≤ b i` for every `i`, and `b i < a j` whenever `i < j`. -/
def IsOrderedIntervalFamily {K : Type*} [Preorder K] {n : ℕ} (a b : Fin n → K) : Prop :=
  (∀ i : Fin n, a i ≤ b i) ∧ ∀ i j : Fin n, i < j → b i < a j

/-- Definitional formula for `IsOrderedIntervalFamily`. -/
theorem isOrderedIntervalFamily_def {K : Type*} [Preorder K] {n : ℕ} (a b : Fin n → K) :
    IsOrderedIntervalFamily a b =
      ((∀ i : Fin n, a i ≤ b i) ∧ ∀ i j : Fin n, i < j → b i < a j) := by rfl

/-- Unfolding characterization for `IsOrderedIntervalFamily`. -/
@[simp, grind =]
theorem isOrderedIntervalFamily_iff {K : Type*} [Preorder K] {n : ℕ} {a b : Fin n → K} :
    IsOrderedIntervalFamily a b ↔
      (∀ i : Fin n, a i ≤ b i) ∧ ∀ i j : Fin n, i < j → b i < a j := by rfl

/-- Successor characterization of `IsOrderedIntervalFamily` matching `main.tex:480-481`. -/
theorem isOrderedIntervalFamily_iff_succ {K : Type*} [Preorder K] {n : ℕ} {a b : Fin n → K} :
    IsOrderedIntervalFamily a b ↔
      (∀ i : Fin n, a i ≤ b i) ∧
        ∀ (i : ℕ) (hi : i + 1 < n), b ⟨i, by omega⟩ < a ⟨i + 1, hi⟩ := by
  constructor
  · rintro ⟨hab, hlt⟩
    exact ⟨hab, fun i hi ↦ hlt ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp [Fin.lt_def])⟩
  · rintro ⟨hab, hsucc⟩
    refine ⟨hab, fun i j hij ↦ ?_⟩
    have hstep : ∀ d : ℕ, ∀ (k : ℕ) (hk : k + d + 1 < n),
        b ⟨k, by omega⟩ < a ⟨k + d + 1, hk⟩ := by
      intro d
      induction d with
      | zero => intro k hk; simpa using hsucc k hk
      | succ d ih =>
        intro k hk
        have h1 := ih k (by omega)
        have h2 := hab ⟨k + d + 1, by omega⟩
        have h3 := hsucc (k + d + 1) (by omega)
        exact lt_trans (lt_of_lt_of_le h1 h2) h3
    obtain ⟨i_val, hi⟩ := i
    obtain ⟨j_val, hj⟩ := j
    have hij' : i_val < j_val := hij
    have hrew : j_val = i_val + (j_val - i_val - 1) + 1 := by omega
    convert hstep (j_val - i_val - 1) i_val (hrew ▸ hj) using 2
    ext; omega

/-- Every ordered family of intervals is strictly increasing in both endpoints. -/
theorem IsOrderedIntervalFamily.a_lt_a {K : Type*} [Preorder K] {n : ℕ} {a b : Fin n → K}
    (ho : IsOrderedIntervalFamily a b) {i j : Fin n} (hij : i < j) : a i < a j :=
  lt_of_le_of_lt (ho.1 i) (ho.2 i j hij)

/-- Every ordered family of intervals has bounded union. -/
theorem IsOrderedIntervalFamily.bounded {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} {a b : Fin n → K} (ho : IsOrderedIntervalFamily a b) :
    ∃ B : K, ∀ x ∈ unionIcc a b, |x| ≤ B := by
  cases n with
  | zero => exact ⟨0, by simp⟩
  | succ m =>
    refine ⟨max |a 0| |b (Fin.last m)|, fun x hx ↦ ?_⟩
    obtain ⟨i, hax, hxb⟩ := mem_unionIcc_iff.mp hx
    have ha0 : a 0 ≤ a i := by
      rcases eq_or_ne (0 : Fin (m + 1)) i with rfl | hne
      · rfl
      · exact (ho.a_lt_a (Fin.pos_iff_ne_zero.mpr hne.symm)).le
    have hbm : b i ≤ b (Fin.last m) := by
      rcases eq_or_ne i (Fin.last m) with rfl | hne
      · rfl
      · have hlt : i < Fin.last m := lt_of_le_of_ne (Fin.le_last i) hne
        exact ((ho.2 i (Fin.last m) hlt).trans_le (ho.1 _)).le
    rw [abs_le]
    have hl := neg_le_of_abs_le (le_max_left |a 0| |b (Fin.last m)|)
    have hr := (le_abs_self (b (Fin.last m))).trans (le_max_right |a 0| |b (Fin.last m)|)
    exact ⟨by linarith, by linarith⟩

/-- In a nonempty ordered interval family, `a 0` is the unique left endpoint of `unionIcc a b`. -/
theorem isLeftEndpoint_unionIcc_iff {K : Type*} [LinearOrder K] {m : ℕ}
    {a b : Fin (m + 1) → K} (ho : IsOrderedIntervalFamily a b) {x : K} :
    IsLeftEndpoint (unionIcc a b) x ↔ x = a 0 := by
  rw [isLeftEndpoint_iff_forall_le]
  constructor
  · rintro ⟨hx, hmin⟩
    have ha0 : a 0 ∈ unionIcc a b := mem_unionIcc_iff.mpr ⟨0, le_rfl, ho.1 0⟩
    obtain ⟨i, hax, _⟩ := mem_unionIcc_iff.mp hx
    have hle : a 0 ≤ a i := by
      rcases eq_or_ne (0 : Fin (m + 1)) i with rfl | hne
      · rfl
      · exact (ho.a_lt_a (Fin.pos_iff_ne_zero.mpr hne.symm)).le
    exact le_antisymm (hmin (a 0) ha0) (hle.trans hax)
  · rintro rfl
    refine ⟨mem_unionIcc_iff.mpr ⟨0, le_rfl, ho.1 0⟩, fun y hy ↦ ?_⟩
    obtain ⟨i, hay, _⟩ := mem_unionIcc_iff.mp hy
    rcases eq_or_ne (0 : Fin (m + 1)) i with rfl | hne
    · exact hay
    · exact (ho.a_lt_a (Fin.pos_iff_ne_zero.mpr hne.symm)).le.trans hay

/-- In a nonempty ordered interval family, `b (Fin.last m)` is the unique right endpoint of
`unionIcc a b`. -/
theorem isRightEndpoint_unionIcc_iff {K : Type*} [LinearOrder K] {m : ℕ}
    {a b : Fin (m + 1) → K} (ho : IsOrderedIntervalFamily a b) {x : K} :
    IsRightEndpoint (unionIcc a b) x ↔ x = b (Fin.last m) := by
  rw [isRightEndpoint_iff_forall_le]
  constructor
  · rintro ⟨hx, hmax⟩
    have hbm : b (Fin.last m) ∈ unionIcc a b :=
      mem_unionIcc_iff.mpr ⟨Fin.last m, ho.1 _, le_rfl⟩
    obtain ⟨i, _, hxb⟩ := mem_unionIcc_iff.mp hx
    have hle : b i ≤ b (Fin.last m) := by
      rcases eq_or_ne i (Fin.last m) with rfl | hne
      · rfl
      · exact ((ho.2 i (Fin.last m) (lt_of_le_of_ne (Fin.le_last i) hne)).trans_le (ho.1 _)).le
    exact le_antisymm (hxb.trans hle) (hmax (b (Fin.last m)) hbm)
  · rintro rfl
    refine ⟨mem_unionIcc_iff.mpr ⟨Fin.last m, ho.1 _, le_rfl⟩, fun y hy ↦ ?_⟩
    obtain ⟨i, _, hyb⟩ := mem_unionIcc_iff.mp hy
    rcases eq_or_ne i (Fin.last m) with rfl | hne
    · exact hyb
    · exact hyb.trans ((ho.2 i (Fin.last m) (lt_of_le_of_ne (Fin.le_last i) hne)).trans_le
        (ho.1 _)).le

/-- Over a densely ordered linear order, the gap pairs of `unionIcc a b` are precisely the
consecutive pairs `(b i, a (i + 1))`. -/
theorem isGapEndpoints_unionIcc_iff {K : Type*} [LinearOrder K] [DenselyOrdered K] {n : ℕ}
    {a b : Fin n → K} (ho : IsOrderedIntervalFamily a b) {x y : K} :
    IsGapEndpoints (unionIcc a b) x y ↔
      ∃ (i : ℕ) (hi : i + 1 < n), x = b ⟨i, by omega⟩ ∧ y = a ⟨i + 1, hi⟩ := by
  rw [isGapEndpoints_iff_forall_mem]
  constructor
  · rintro ⟨hx, hy, hxy, hgap⟩
    obtain ⟨i, hax, hxb⟩ := mem_unionIcc_iff.mp hx
    obtain ⟨j, hay, hyb⟩ := mem_unionIcc_iff.mp hy
    have hij : i < j := by
      by_contra! hji
      obtain ⟨z, hxz, hzy⟩ := exists_between hxy
      rcases eq_or_ne j i with rfl | hne
      · have hzS : z ∈ unionIcc a b :=
          mem_unionIcc_iff.mpr ⟨j, hax.trans hxz.le, hzy.le.trans hyb⟩
        rcases hgap z hzS with h1 | h2
        · exact absurd h1 hxz.not_ge
        · exact absurd h2 hzy.not_ge
      · have hbi_aj : b j < a i := ho.2 j i (lt_of_le_of_ne hji hne)
        have : y < x := (hyb.trans_lt hbi_aj).trans_le hax
        exact absurd hxy this.not_gt
    have hi_succ : (i : ℕ) + 1 < n := by omega
    let i1 : Fin n := ⟨(i : ℕ) + 1, hi_succ⟩
    have hi1_le_j : i1 ≤ j := by simp [i1, Fin.le_def]; omega
    have hbi_mem : b i ∈ unionIcc a b := mem_unionIcc_iff.mpr ⟨i, ho.1 i, le_rfl⟩
    have hai1_mem : a i1 ∈ unionIcc a b := mem_unionIcc_iff.mpr ⟨i1, le_rfl, ho.1 i1⟩
    have hbi_aj : b i < a j := ho.2 i j hij
    have hx_eq : x = b i := by
      rcases hgap (b i) hbi_mem with h1 | h2
      · exact le_antisymm hxb h1
      · exfalso
        have hlt : b i < y := (ho.2 i j hij).trans_le hay
        exact absurd (hlt.trans_le h2) (lt_irrefl _)
    have hy_eq : y = a i1 := by
      rcases hgap (a i1) hai1_mem with h1 | h2
      · exfalso
        have hlt : b i < a i1 := ho.2 i i1 (by simp [i1, Fin.lt_def])
        exact absurd ((h1.trans hxb).trans_lt hlt) (lt_irrefl _)
      · have ha_le : a i1 ≤ y := by
          rcases eq_or_ne i1 j with rfl | hne
          · exact hay
          · exact (ho.a_lt_a (lt_of_le_of_ne hi1_le_j hne)).le.trans hay
        exact le_antisymm h2 ha_le
    exact ⟨i.1, hi_succ, hx_eq, hy_eq⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    let i0 : Fin n := ⟨i, by omega⟩
    let i1 : Fin n := ⟨i + 1, hi⟩
    refine ⟨mem_unionIcc_iff.mpr ⟨i0, ho.1 i0, le_rfl⟩,
      mem_unionIcc_iff.mpr ⟨i1, le_rfl, ho.1 i1⟩, ho.2 i0 i1 (by simp [i0, i1, Fin.lt_def]), ?_⟩
    intro z hz
    obtain ⟨j, haj, hjb⟩ := mem_unionIcc_iff.mp hz
    rcases le_or_gt (j : ℕ) i with hjle | hjgt
    · refine Or.inl (hjb.trans ?_)
      rcases eq_or_ne j i0 with rfl | hne
      · rfl
      · exact ((ho.2 j i0 (lt_of_le_of_ne (Fin.le_def.mpr hjle) hne)).trans_le (ho.1 i0)).le
    · refine Or.inr (le_trans ?_ haj)
      rcases eq_or_ne i1 j with rfl | hne
      · rfl
      · have hle : i1 ≤ j := Fin.le_def.mpr (show i + 1 ≤ (j : ℕ) by omega)
        exact (ho.a_lt_a (lt_of_le_of_ne hle hne)).le

/-- Exact description of `naturalGenerators (unionIcc a b)` for a nonempty ordered interval
family. -/
theorem mem_naturalGenerators_unionIcc_iff {K : Type*} [CommRing K] [LinearOrder K]
    [DenselyOrdered K] {m : ℕ} {a b : Fin (m + 1) → K} (ho : IsOrderedIntervalFamily a b)
    {g : K[X]} :
    g ∈ naturalGenerators (unionIcc a b) ↔
      g = X - C (a 0) ∨
      g = -(X - C (b (Fin.last m))) ∨
      ∃ (i : ℕ) (hi : i + 1 < m + 1),
        g = (X - C (b ⟨i, by omega⟩)) * (X - C (a ⟨i + 1, hi⟩)) := by
  have hne : unionIcc a b ≠ ∅ :=
    Set.nonempty_iff_ne_empty.mp ⟨a 0, mem_unionIcc_iff.mpr ⟨0, le_rfl, ho.1 0⟩⟩
  rw [mem_naturalGenerators_iff]
  simp only [hne, false_and, false_or, isLeftEndpoint_unionIcc_iff ho,
    isRightEndpoint_unionIcc_iff ho, isGapEndpoints_unionIcc_iff ho]
  constructor
  · rintro (⟨a', rfl, rfl⟩ | ⟨x, y, ⟨i, hi, rfl, rfl⟩, rfl⟩ | ⟨d, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨a 0, rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨b (Fin.last m), rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨_, _, ⟨i, hi, rfl, rfl⟩, rfl⟩)

/-- `naturalGenerators` of an ordered interval family is finite. -/
theorem finite_naturalGenerators_unionIcc {K : Type*} [CommRing K] [LinearOrder K]
    [DenselyOrdered K] {n : ℕ} {a b : Fin n → K} (ho : IsOrderedIntervalFamily a b) :
    (naturalGenerators (unionIcc a b)).Finite := by
  cases n with
  | zero => simp
  | succ m =>
    have hsub : naturalGenerators (unionIcc a b) ⊆
        insert (X - C (a 0)) (insert (-(X - C (b (Fin.last m))))
          ((fun i : Fin m ↦ (X - C (b i.castSucc)) * (X - C (a i.succ))) '' Set.univ)) := by
      intro g hg
      rw [mem_naturalGenerators_unionIcc_iff ho] at hg
      rcases hg with rfl | rfl | ⟨i, hi, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          ⟨⟨i, by omega⟩, Set.mem_univ _, rfl⟩)
    exact ((Set.finite_univ.image _).insert _).insert _ |>.subset hsub

/-! #### Extraction of `IsOrderedIntervalFamily` from Bounded `uniBasicClosedSet G` -/

private def IsOrderedPairList {K : Type*} [Preorder K] : List (K × K) → Prop
  | [] => True
  | p :: rest => p.1 ≤ p.2 ∧ (∀ q ∈ rest, p.2 < q.1) ∧ IsOrderedPairList rest

private def unionPairListIcc {K : Type*} [Preorder K] (L : List (K × K)) : Set K :=
  ⋃ p ∈ L, Set.Icc p.1 p.2

private def insertPairInterval {K : Type*} [LinearOrder K] (u v : K) :
    List (K × K) → List (K × K)
  | [] => [(u, v)]
  | (a, b) :: rest =>
    if v < a then (u, v) :: (a, b) :: rest
    else if b < u then (a, b) :: insertPairInterval u v rest
    else insertPairInterval (min u a) (max v b) rest

private lemma mem_insertPairInterval_gt {K : Type*} [LinearOrder K] {w u v : K}
    (L : List (K × K)) (hwu : w < u) (hwL : ∀ q ∈ L, w < q.1) :
    ∀ q ∈ insertPairInterval u v L, w < q.1 := by
  induction L generalizing u v with
  | nil =>
    intro q hq
    simp only [insertPairInterval, List.mem_singleton] at hq
    rcases hq with rfl
    exact hwu
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    dsimp [insertPairInterval]
    split_ifs with h1 h2
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hwu
      · exact hwL q hq
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hwL (a, b) (List.mem_cons_self ..)
      · exact ih hwu (fun r hr ↦ hwL r (List.mem_cons_of_mem _ hr)) q hq
    · exact ih (lt_min hwu (hwL (a, b) (List.mem_cons_self ..)))
        (fun r hr ↦ hwL r (List.mem_cons_of_mem _ hr))

private lemma isOrderedPairList_insertPairInterval {K : Type*} [LinearOrder K] {u v : K}
    (L : List (K × K)) (huv : u ≤ v) (hL : IsOrderedPairList L) :
    IsOrderedPairList (insertPairInterval u v L) := by
  induction L generalizing u v with
  | nil => exact ⟨huv, fun _ h ↦ by simp at h, trivial⟩
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    rcases hL with ⟨hab, hrest, hord⟩
    dsimp [insertPairInterval]
    split_ifs with h1 h2
    · refine ⟨huv, fun q hq ↦ ?_, hab, hrest, hord⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h1
      · exact (lt_of_lt_of_le h1 hab).trans (hrest q hq)
    · exact ⟨hab, mem_insertPairInterval_gt rest h2 hrest, ih huv hord⟩
    · have hmin : min u a ≤ max v b := min_le_of_left_le (huv.trans (le_max_left v b))
      exact ih hmin hord

private lemma Icc_union_Icc_of_not_disjoint {K : Type*} [LinearOrder K] {u v a b : K}
    (_huv : u ≤ v) (_hab : a ≤ b) (h1 : a ≤ v) (h2 : u ≤ b) :
    Set.Icc u v ∪ Set.Icc a b = Set.Icc (min u a) (max v b) := by
  ext x
  simp only [Set.mem_union, Set.mem_Icc, min_le_iff, le_max_iff]
  constructor
  · rintro (⟨hux, hxv⟩ | ⟨hax, hxb⟩)
    · exact ⟨Or.inl hux, Or.inl hxv⟩
    · exact ⟨Or.inr hax, Or.inr hxb⟩
  · rintro ⟨hux | hax, hxv | hxb⟩
    · exact Or.inl ⟨hux, hxv⟩
    · by_cases hv : x ≤ v
      · exact Or.inl ⟨hux, hv⟩
      · exact Or.inr ⟨h1.trans (not_le.mp hv).le, hxb⟩
    · by_cases hb : x ≤ b
      · exact Or.inr ⟨hax, hb⟩
      · exact Or.inl ⟨h2.trans (not_le.mp hb).le, hxv⟩
    · exact Or.inr ⟨hax, hxb⟩

private lemma unionPairListIcc_insertPairInterval {K : Type*} [LinearOrder K] {u v : K}
    (L : List (K × K)) (huv : u ≤ v) (hL : IsOrderedPairList L) :
    unionPairListIcc (insertPairInterval u v L) = Set.Icc u v ∪ unionPairListIcc L := by
  induction L generalizing u v with
  | nil => simp [insertPairInterval, unionPairListIcc]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    rcases hL with ⟨hab, _, hord⟩
    dsimp [insertPairInterval]
    split_ifs with h1 h2
    · simp only [unionPairListIcc, List.mem_cons, Set.iUnion_iUnion_eq_or_left]
    · simp only [unionPairListIcc, List.mem_cons, Set.iUnion_iUnion_eq_or_left] at ih ⊢
      rw [ih huv hord]; ext x; simp only [Set.mem_union]; tauto
    · have hmin : min u a ≤ max v b := min_le_of_left_le (huv.trans (le_max_left v b))
      rw [ih hmin hord, ← Icc_union_Icc_of_not_disjoint huv hab (not_lt.mp h1) (not_lt.mp h2)]
      simp only [unionPairListIcc, List.mem_cons, Set.iUnion_iUnion_eq_or_left]
      rw [Set.union_assoc]

private lemma exists_orderedIntervalFamily_of_list {K : Type*} [LinearOrder K]
    (L : List (K × K)) (hL : ∀ p ∈ L, p.1 ≤ p.2) :
    ∃ (n : ℕ) (a b : Fin n → K), IsOrderedIntervalFamily a b ∧
      unionPairListIcc L = unionIcc a b := by
  have fold_aux : ∀ L₀ : List (K × K), (∀ p ∈ L₀, p.1 ≤ p.2) →
      ∃ L₁ : List (K × K), IsOrderedPairList L₁ ∧ unionPairListIcc L₀ = unionPairListIcc L₁ := by
    intro L₀ hL₀
    induction L₀ with
    | nil => exact ⟨[], trivial, rfl⟩
    | cons p rest ih =>
      obtain ⟨L₁, hL₁_ord, hL₁_eq⟩ := ih fun q hq ↦ hL₀ q (List.mem_cons_of_mem _ hq)
      refine ⟨insertPairInterval p.1 p.2 L₁,
        isOrderedPairList_insertPairInterval L₁ (hL₀ p (List.mem_cons_self ..)) hL₁_ord, ?_⟩
      rw [unionPairListIcc_insertPairInterval L₁ (hL₀ p (List.mem_cons_self ..)) hL₁_ord,
        ← hL₁_eq]
      simp only [unionPairListIcc, List.mem_cons, Set.iUnion_iUnion_eq_or_left]
  obtain ⟨L₁, hord, heq⟩ := fold_aux L hL
  refine ⟨L₁.length, fun i ↦ L₁[i].1, fun i ↦ L₁[i].2, ?_, ?_⟩
  · have h_get : ∀ M : List (K × K), IsOrderedPairList M →
        (∀ i : Fin M.length, M[i].1 ≤ M[i].2) ∧
        ∀ i j : Fin M.length, i < j → M[i].2 < M[j].1 := by
      intro M hM
      induction M with
      | nil => exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
      | cons p rest ih =>
        rcases hM with ⟨hp, hrest, hord_rest⟩
        obtain ⟨ih1, ih2⟩ := ih hord_rest
        refine ⟨Fin.cases hp ih1, Fin.cases (fun j hj ↦ ?_) (fun i j hij ↦ ?_)⟩
        · obtain ⟨j_val, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp hj)
          exact hrest _ (List.getElem_mem _)
        · cases j using Fin.cases with
          | zero => simp at hij
          | succ j => exact ih2 i j (Fin.succ_lt_succ_iff.mp hij)
    exact h_get L₁ hord
  · rw [heq]
    ext x
    simp only [unionPairListIcc, unionIcc_def, Set.mem_iUnion, Set.mem_Icc]
    constructor
    · rintro ⟨p, hp, hx⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      exact ⟨⟨i, hi⟩, hx⟩
    · rintro ⟨i, hx⟩
      exact ⟨L₁[i], List.getElem_mem _, hx⟩

private lemma Icc_subset_uniBasicClosedSet_of_Ioo {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {G : Set K[X]} {c d : K} (hcd : c < d)
    (hsub : Set.Ioo c d ⊆ uniBasicClosedSet G) :
    Set.Icc c d ⊆ uniBasicClosedSet G := by
  intro x hx g hg
  rcases hx.1.eq_or_lt with hcx_eq | hcx
  · rw [← hcx_eq]
    by_contra! hg0
    obtain ⟨_, u, _, hcu, _, hR⟩ := g.exists_derivSignLeft_derivSignRight c
    have hRneg : g.derivSignRight c = -1 := by
      rw [derivSignRight_eq_sign_eval _ hg0.ne, sign_neg hg0]
    obtain ⟨m, hcm, hmu⟩ := exists_between (lt_min hcd hcu)
    have hm_nn : 0 ≤ g.eval m := hsub ⟨hcm, hmu.trans_le (min_le_left _ _)⟩ g hg
    have hm_neg : SignType.sign (g.eval m) = -1 := by
      rw [hR m ⟨hcm, hmu.trans_le (min_le_right _ _)⟩, hRneg]
    linarith [sign_eq_neg_one_iff.mp hm_neg]
  · rcases hx.2.eq_or_lt with hxd_eq | hxd
    · rw [hxd_eq]
      by_contra! hg0
      obtain ⟨l, _, hld, _, hL, _⟩ := g.exists_derivSignLeft_derivSignRight d
      have hLneg : g.derivSignLeft d = -1 := by
        rw [derivSignLeft_eq_sign_eval _ hg0.ne, sign_neg hg0]
      obtain ⟨m, hlm, hmd⟩ := exists_between (max_lt hcd hld)
      have hm_nn : 0 ≤ g.eval m := hsub ⟨(le_max_left _ _).trans_lt hlm, hmd⟩ g hg
      have hm_neg : SignType.sign (g.eval m) = -1 := by
        rw [hL m ⟨(le_max_right _ _).trans_lt hlm, hmd⟩, hLneg]
      linarith [sign_eq_neg_one_iff.mp hm_neg]
    · exact hsub ⟨hcx, hxd⟩ g hg

/-- Over any ordered real closed field `K`, every bounded basic closed semialgebraic set cut out by
a finite set `G` equals `unionIcc a b` for an ordered family of disjoint closed intervals
(`main.tex:478-481`). -/
theorem exists_orderedIntervalFamily_uniBasicClosedSet {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {G : Set K[X]} (hG : G.Finite)
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet G, |x| ≤ B) :
    ∃ (n : ℕ) (a b : Fin n → K),
      IsOrderedIntervalFamily a b ∧ uniBasicClosedSet G = unionIcc a b := by
  classical
  obtain ⟨B, hB⟩ := hbd
  obtain ⟨P, ℐ, hP, hℐ, hI, hS⟩ := isFiniteUnionOfPointsAndIntervals_uniBasicClosedSet hG
  have hL_I : ∃ L₁ : List (K × K), (∀ p ∈ L₁, p.1 ≤ p.2) ∧
      (∀ I ∈ ℐ, I ⊆ unionPairListIcc L₁) ∧ unionPairListIcc L₁ ⊆ uniBasicClosedSet G := by
    have hfin : ∀ ℱ : Finset (Set K), (∀ I ∈ ℱ, I.IsOpenIntervalOrRay ∧ I ⊆ uniBasicClosedSet G) →
        ∃ L₁ : List (K × K), (∀ p ∈ L₁, p.1 ≤ p.2) ∧
          (∀ I ∈ ℱ, I ⊆ unionPairListIcc L₁) ∧ unionPairListIcc L₁ ⊆ uniBasicClosedSet G := by
      intro ℱ
      induction ℱ using Finset.induction with
      | empty => exact fun _ ↦ ⟨[], by simp, fun _ h ↦ by simp at h, by simp [unionPairListIcc]⟩
      | insert I ℱ _ ih =>
        intro hℱ
        obtain ⟨L₁, hL1, hsub1, hS1⟩ := ih fun J hJ ↦ hℱ J (Finset.mem_insert_of_mem hJ)
        obtain ⟨hI_or, hIS⟩ := hℱ I (Finset.mem_insert_self I ℱ)
        have hone : ∃ L₂ : List (K × K), (∀ p ∈ L₂, p.1 ≤ p.2) ∧
            I ⊆ unionPairListIcc L₂ ∧ unionPairListIcc L₂ ⊆ uniBasicClosedSet G := by
          rcases hI_or with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨c, d, rfl⟩
          · exact ⟨[], by simp, by simp, by simp [unionPairListIcc]⟩
          · exfalso
            have h1 := hB (|B| + 1) (hIS (Set.mem_univ _))
            linarith [le_abs_self (|B| + 1), le_abs_self B]
          · exfalso
            let z := min b (-|B|) - 1
            have h1 := hB z (hIS (show z < b by dsimp [z]; linarith [min_le_left b (-|B|)]))
            have hz_neg : z < -|B| := by dsimp [z]; linarith [min_le_right b (-|B|)]
            have h2 := (abs_le.mp h1).1
            linarith [le_abs_self B, neg_le_neg (le_abs_self B)]
          · exfalso
            let z := max a |B| + 1
            have h1 := hB z (hIS (show a < z by dsimp [z]; linarith [le_max_left a |B|]))
            have hz_pos : |B| < z := by dsimp [z]; linarith [le_max_right a |B|]
            have h2 := (abs_le.mp h1).2
            linarith [le_abs_self B]
          · by_cases hcd : c < d
            · refine ⟨[(c, d)], by simp [hcd.le], ?_, ?_⟩
              · intro x hx
                simp only [unionPairListIcc, List.mem_singleton, Set.iUnion_iUnion_eq_left]
                exact Set.Ioo_subset_Icc_self hx
              · simp only [unionPairListIcc, List.mem_singleton, Set.iUnion_iUnion_eq_left]
                exact Icc_subset_uniBasicClosedSet_of_Ioo hcd hIS
            · refine ⟨[], by simp, fun x hx ↦ False.elim (hcd (hx.1.trans hx.2)),
                by simp [unionPairListIcc]⟩
        obtain ⟨L₂, hL2, hsub2, hS2⟩ := hone
        refine ⟨L₂ ++ L₁, fun q hq ↦ ?_, fun J hJ ↦ ?_, ?_⟩
        · rcases List.mem_append.mp hq with hq2 | hq1
          · exact hL2 q hq2
          · exact hL1 q hq1
        · rcases Finset.mem_insert.mp hJ with rfl | hJ
          · refine hsub2.trans fun x hx ↦ ?_
            obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hx
            exact Set.mem_iUnion₂.mpr ⟨q, List.mem_append_left L₁ hq, hxq⟩
          · refine (hsub1 J hJ).trans fun x hx ↦ ?_
            obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hx
            exact Set.mem_iUnion₂.mpr ⟨q, List.mem_append_right L₂ hq, hxq⟩
        · intro x hx
          obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hx
          rcases List.mem_append.mp hq with hq2 | hq1
          · exact hS2 (Set.mem_iUnion₂.mpr ⟨q, hq2, hxq⟩)
          · exact hS1 (Set.mem_iUnion₂.mpr ⟨q, hq1, hxq⟩)
    obtain ⟨L₁, hL1, hsub1, hS1⟩ := hfin hℐ.toFinset fun I hImem ↦
      ⟨hI I (hℐ.mem_toFinset.mp hImem), fun x hx ↦ hS.symm ▸ Or.inr (Set.mem_sUnion_of_mem hx
        (hℐ.mem_toFinset.mp hImem))⟩
    exact ⟨L₁, hL1, fun I hImem ↦ hsub1 I (hℐ.mem_toFinset.mpr hImem), hS1⟩
  obtain ⟨L₁, hL1, hI_sub, hL1_sub⟩ := hL_I
  let L_P : List (K × K) := hP.toFinset.toList.map fun p ↦ (p, p)
  let L : List (K × K) := L_P ++ L₁
  have hL_ord : ∀ p ∈ L, p.1 ≤ p.2 := by
    intro q hq
    rcases List.mem_append.mp hq with hqP | hq1
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hqP; rfl
    · exact hL1 q hq1
  have hS_eq : uniBasicClosedSet G = unionPairListIcc L := by
    apply Set.Subset.antisymm
    · intro x hx
      rcases (hS ▸ hx : x ∈ P ∪ ⋃₀ ℐ) with hxP | ⟨I, hImem, hxI⟩
      · have hxmem : (x, x) ∈ L := List.mem_append_left L₁
          (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr (hP.mem_toFinset.mpr hxP), rfl⟩)
        exact Set.mem_iUnion₂.mpr ⟨(x, x), hxmem, le_rfl, le_rfl⟩
      · obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp (hI_sub I hImem hxI)
        exact Set.mem_iUnion₂.mpr ⟨q, List.mem_append_right L_P hq, hxq⟩
    · intro x hx
      obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hx
      rcases List.mem_append.mp hq with hqP | hq1
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hqP
        have hyP : y ∈ P := hP.mem_toFinset.mp (Finset.mem_toList.mp hy)
        have hxy : x = y := le_antisymm hxq.2 hxq.1
        exact hxy ▸ hS.symm ▸ Or.inl hyP
      · exact hL1_sub (Set.mem_iUnion₂.mpr ⟨q, hq1, hxq⟩)
  obtain ⟨n, a, b, ho, heq⟩ := exists_orderedIntervalFamily_of_list L hL_ord
  exact ⟨n, a, b, ho, hS_eq.trans heq⟩

/-- Nonempty variant of `exists_orderedIntervalFamily_uniBasicClosedSet`, producing `k + 1`
intervals (`main.tex:480-481`). -/
theorem exists_orderedIntervalFamily_pos_of_nonempty {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] {G : Set K[X]} (hG : G.Finite)
    (hbd : ∃ B : K, ∀ x ∈ uniBasicClosedSet G, |x| ≤ B) (hne : (uniBasicClosedSet G).Nonempty) :
    ∃ (k : ℕ) (a b : Fin (k + 1) → K),
      IsOrderedIntervalFamily a b ∧ uniBasicClosedSet G = unionIcc a b := by
  obtain ⟨n, a, b, ho, heq⟩ := exists_orderedIntervalFamily_uniBasicClosedSet hG hbd
  cases n with
  | zero =>
    rw [heq, unionIcc_zero] at hne
    exact False.elim (Set.not_nonempty_empty hne)
  | succ k => exact ⟨k, a, b, ho, heq⟩

end OrderedIntervalFamily

/-! ### Finite-Sum Quadratic Module and Preordering Bridges, `X ↦ -X`, and Sign Helpers -/

section Helpers

/-- Finite-sum characterization of membership in `AddSubmonoid.quadraticModuleClosure (G : Set R)`
for `G : Finset R`. -/
theorem mem_quadraticModuleClosure_finset_iff {R : Type*} [CommRing R] (G : Finset R) (f : R) :
    f ∈ AddSubmonoid.quadraticModuleClosure (G : Set R) ↔
      ∃ (σ₀ : R) (σ : R → R), IsSumSq σ₀ ∧ (∀ g ∈ G, IsSumSq (σ g)) ∧
        f = σ₀ + ∑ g ∈ G, σ g * g := by
  classical
  constructor
  · intro hf
    let Q : AddSubmonoid R :=
      { carrier := {p | ∃ (σ₀ : R) (σ : R → R), IsSumSq σ₀ ∧ (∀ g ∈ G, IsSumSq (σ g)) ∧
          p = σ₀ + ∑ g ∈ G, σ g * g}
        zero_mem' := ⟨0, fun _ ↦ 0, .zero, fun _ _ ↦ .zero, by simp⟩
        add_mem' := by
          rintro _ _ ⟨σ₀₁, σ₁, h01, h1, rfl⟩ ⟨σ₀₂, σ₂, h02, h2, rfl⟩
          exact ⟨σ₀₁ + σ₀₂, fun g ↦ σ₁ g + σ₂ g, h01.add h02,
            fun g hg ↦ (h1 g hg).add (h2 g hg), by
              rw [add_add_add_comm, ← Finset.sum_add_distrib]
              congr 1
              exact Finset.sum_congr rfl fun g _ ↦ (add_mul _ _ _).symm⟩ }
    have hQ : Q.IsQuadraticModule := AddSubmonoid.isQuadraticModule_iff.mpr
      ⟨⟨1, fun _ ↦ 0, .one, fun _ _ ↦ .zero, by simp⟩, by
        rintro a _ ⟨σ₀, σ, h0, hg, rfl⟩
        exact ⟨a ^ 2 * σ₀, fun g ↦ a ^ 2 * σ g, (IsSquare.sq a).isSumSq.mul h0,
          fun g hm ↦ (IsSquare.sq a).isSumSq.mul (hg g hm), by
          rw [mul_add, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun g _ ↦ by ring⟩⟩
    refine (AddSubmonoid.quadraticModuleClosure_le_iff hQ).mpr ?_ hf
    intro g hg
    refine ⟨0, fun h ↦ if h = g then 1 else 0, .zero, fun h _ ↦ ?_, ?_⟩
    · dsimp only; split_ifs <;> [exact .one; exact .zero]
    · rw [Finset.sum_eq_single g]
      · simp
      · intro h _ hne; simp [hne]
      · intro hbad; exact False.elim (hbad hg)
  · rintro ⟨σ₀, σ, h0, hσ, rfl⟩
    have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (G : Set R)
    exact (AddSubmonoid.quadraticModuleClosure _).add_mem (hqm.mem_of_isSumSq h0)
      (AddSubmonoid.sum_mem _ fun g hg ↦
        hqm.isSumSq_mul_mem (hσ g hg) (AddSubmonoid.subset_quadraticModuleClosure _ hg))

/-- Any monogenic quadratic module `AddSubmonoid.quadraticModuleClosure {f}` is closed under
multiplication. -/
theorem mul_mem_quadraticModuleClosure_singleton {R : Type*} [CommRing R] {f p q : R}
    (hp : p ∈ AddSubmonoid.quadraticModuleClosure ({f} : Set R))
    (hq : q ∈ AddSubmonoid.quadraticModuleClosure ({f} : Set R)) :
    p * q ∈ AddSubmonoid.quadraticModuleClosure ({f} : Set R) := by
  classical
  rw [← Finset.coe_singleton f] at hp hq ⊢
  obtain ⟨σ₀, σ, h0, hσ, rfl⟩ := (mem_quadraticModuleClosure_finset_iff {f} p).mp hp
  obtain ⟨τ₀, τ, k0, hτ, rfl⟩ := (mem_quadraticModuleClosure_finset_iff {f} q).mp hq
  simp only [Finset.sum_singleton]
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (({f} : Finset R) : Set R)
  have h1 : σ₀ * τ₀ + (σ f * τ f) * f ^ 2 ∈
      AddSubmonoid.quadraticModuleClosure (({f} : Finset R) : Set R) :=
    hqm.mem_of_isSumSq ((h0.mul k0).add (((hσ f (by simp)).mul (hτ f (by simp))).mul
      (IsSquare.sq f).isSumSq))
  have h2 : (σ₀ * τ f + σ f * τ₀) * f ∈
      AddSubmonoid.quadraticModuleClosure (({f} : Finset R) : Set R) :=
    hqm.isSumSq_mul_mem ((h0.mul (hτ f (by simp))).add ((hσ f (by simp)).mul k0))
      (AddSubmonoid.subset_quadraticModuleClosure _ (by simp))
  rw [show (σ₀ + σ f * f) * (τ₀ + τ f * f) =
      (σ₀ * τ₀ + σ f * τ f * f ^ 2) + (σ₀ * τ f + σ f * τ₀) * f by ring]
  exact (AddSubmonoid.quadraticModuleClosure _).add_mem h1 h2

/-- Finite-subset-product characterization of `Subsemiring.preorderingClosure (G : Set R)`
for `G : Finset R`. -/
theorem mem_preorderingClosure_finset_iff {R : Type*} [CommRing R] (G : Finset R) (f : R) :
    f ∈ Subsemiring.preorderingClosure (G : Set R) ↔
      ∃ σ : Finset R → R, (∀ I ∈ G.powerset, IsSumSq (σ I)) ∧
        f = ∑ I ∈ G.powerset, σ I * ∏ g ∈ I, g := by
  classical
  constructor
  · intro hf
    let Q : Subsemiring R :=
      { carrier := {p | ∃ σ : Finset R → R, (∀ I ∈ G.powerset, IsSumSq (σ I)) ∧
          p = ∑ I ∈ G.powerset, σ I * ∏ g ∈ I, g}
        zero_mem' := ⟨fun _ ↦ 0, fun _ _ ↦ .zero, by simp⟩
        one_mem' := ⟨fun I ↦ if I = ∅ then 1 else 0, fun I _ ↦ by
            dsimp only; split_ifs <;> [exact .one; exact .zero], by
          rw [Finset.sum_eq_single ∅]
          · simp
          · intro I _ hI; simp [hI]
          · simp⟩
        add_mem' := by
          rintro _ _ ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩
          refine ⟨fun I ↦ σ I + τ I, fun I hI ↦ (hσ I hI).add (hτ I hI), ?_⟩
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ ↦ by ring
        mul_mem' := by
          rintro _ _ ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩
          have hset : ∀ I J : Finset R,
              (∏ g ∈ I, g) * (∏ g ∈ J, g) = (∏ g ∈ I ∩ J, g) ^ 2 * ∏ g ∈ symmDiff I J, g := by
            intro I J
            have hI : I = (I ∩ J) ∪ (I \ J) := by
              ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
            have hJ : J = (I ∩ J) ∪ (J \ I) := by
              ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
            have hd1 : Disjoint (I ∩ J) (I \ J) := Finset.disjoint_left.mpr fun x h1 h2 ↦
              (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
            have hd2 : Disjoint (I ∩ J) (J \ I) := Finset.disjoint_left.mpr fun x h1 h2 ↦
              (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
            have hd3 : Disjoint (I \ J) (J \ I) := disjoint_sdiff_sdiff
            have hpI : ∏ g ∈ I, g = (∏ g ∈ I ∩ J, g) * ∏ g ∈ I \ J, g := by
              conv_lhs => rw [hI]; rw [Finset.prod_union hd1]
            have hpJ : ∏ g ∈ J, g = (∏ g ∈ I ∩ J, g) * ∏ g ∈ J \ I, g := by
              conv_lhs => rw [hJ]; rw [Finset.prod_union hd2]
            rw [hpI, hpJ, show symmDiff I J = (I \ J) ∪ (J \ I) from Finset.symmDiff_def I J,
              Finset.prod_union hd3]
            ring
          have hmul_sum : (∑ I ∈ G.powerset, σ I * ∏ g ∈ I, g) *
              (∑ J ∈ G.powerset, τ J * ∏ g ∈ J, g) =
              ∑ K ∈ G.powerset, (∑ I ∈ G.powerset, ∑ J ∈ G.powerset,
                if symmDiff I J = K then σ I * τ J * (∏ g ∈ I ∩ J, g) ^ 2 else 0) *
                ∏ g ∈ K, g := by
            rw [Finset.sum_mul_sum]
            calc ∑ I ∈ G.powerset, ∑ J ∈ G.powerset,
                    (σ I * ∏ g ∈ I, g) * (τ J * ∏ g ∈ J, g)
                = ∑ I ∈ G.powerset, ∑ J ∈ G.powerset,
                    (σ I * τ J * (∏ g ∈ I ∩ J, g) ^ 2) * ∏ g ∈ symmDiff I J, g := by
                  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
                  rw [mul_mul_mul_comm, hset I J]; ring
              _ = ∑ I ∈ G.powerset, ∑ J ∈ G.powerset, ∑ K ∈ G.powerset,
                    (if symmDiff I J = K then σ I * τ J * (∏ g ∈ I ∩ J, g) ^ 2 else 0) *
                      ∏ g ∈ K, g := by
                  refine Finset.sum_congr rfl fun I hI ↦ Finset.sum_congr rfl fun J hJ ↦ ?_
                  have hsymm : symmDiff I J ∈ G.powerset := by
                    rw [Finset.mem_powerset] at hI hJ ⊢
                    exact Finset.symmDiff_subset_union.trans (Finset.union_subset hI hJ)
                  rw [Finset.sum_eq_single (symmDiff I J)]
                  · simp
                  · intro K _ hK; simp [hK.symm]
                  · intro hbad; exact False.elim (hbad hsymm)
              _ = ∑ K ∈ G.powerset, (∑ I ∈ G.powerset, ∑ J ∈ G.powerset,
                    if symmDiff I J = K then σ I * τ J * (∏ g ∈ I ∩ J, g) ^ 2 else 0) *
                      ∏ g ∈ K, g := by
                  calc ∑ I ∈ G.powerset, ∑ J ∈ G.powerset, ∑ K ∈ G.powerset,
                          (if symmDiff I J = K then σ I * τ J * (∏ g ∈ I ∩ J, g) ^ 2 else 0) *
                            ∏ g ∈ K, g
                      = ∑ I ∈ G.powerset, ∑ K ∈ G.powerset, ∑ J ∈ G.powerset,
                          (if symmDiff I J = K then σ I * τ J * (∏ g ∈ I ∩ J, g) ^ 2 else 0) *
                            ∏ g ∈ K, g :=
                        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                    _ = ∑ K ∈ G.powerset, ∑ I ∈ G.powerset, ∑ J ∈ G.powerset,
                          (if symmDiff I J = K then σ I * τ J * (∏ g ∈ I ∩ J, g) ^ 2 else 0) *
                            ∏ g ∈ K, g := Finset.sum_comm
                    _ = _ := by
                        refine Finset.sum_congr rfl fun K _ ↦ ?_
                        simp only [Finset.sum_mul]
          refine ⟨fun K ↦ ∑ I ∈ G.powerset, ∑ J ∈ G.powerset,
              if symmDiff I J = K then σ I * τ J * (∏ g ∈ I ∩ J, g) ^ 2 else 0,
            fun K _ ↦ IsSumSq.sum fun I hI ↦ IsSumSq.sum fun J hJ ↦ ?_, hmul_sum⟩
          split_ifs
          · exact ((hσ I hI).mul (hτ J hJ)).mul (IsSquare.sq _).isSumSq
          · exact .zero }
    refine (Subsemiring.preorderingClosure_le_iff (S := Q)).mpr ⟨?_, ?_⟩ hf
    · rw [← Subsemiring.closure_isSquare, Subsemiring.closure_le]
      rintro _ ⟨a, rfl⟩
      refine ⟨fun I ↦ if I = ∅ then a * a else 0, fun I _ ↦ ?_, by
        rw [Finset.sum_eq_single ∅]
        · simp
        · intro I _ hI; simp [hI]
        · simp⟩
      dsimp only; split_ifs <;> [exact .mul_self a; exact .zero]
    · intro g hg
      refine ⟨fun I ↦ if I = {g} then 1 else 0, fun I _ ↦ ?_, by
        rw [Finset.sum_eq_single {g}]
        · simp
        · intro I _ hI; simp [hI]
        · intro hbad; exact False.elim (hbad (Finset.mem_powerset.mpr
            (Finset.singleton_subset_iff.mpr hg)))⟩
      dsimp only; split_ifs <;> [exact .one; exact .zero]
  · rintro ⟨σ, hσ, rfl⟩
    refine Subsemiring.sum_mem _ fun I hI ↦ Subsemiring.mul_mem _
      (Subsemiring.sumSq_le_preorderingClosure _ (Subsemiring.mem_sumSq.mpr (hσ I hI))) ?_
    exact Subsemiring.prod_mem _ fun g hg ↦
      Subsemiring.subset_preorderingClosure _ (Finset.mem_powerset.mp hI hg)

/-- `compNeg p := p.comp (-X)` substitutes `-X` for `X` (`main.tex:710, 1090`). -/
noncomputable def compNeg {R : Type*} [CommRing R] (p : R[X]) : R[X] := p.comp (-X)

/-- Definitional formula for `compNeg`. -/
theorem compNeg_def {R : Type*} [CommRing R] (p : R[X]) : compNeg p = p.comp (-X) := by rfl

/-- Evaluation of `compNeg p` at `x` is `p.eval (-x)`. -/
@[simp, grind =]
theorem eval_compNeg {R : Type*} [CommRing R] (p : R[X]) (x : R) :
    (compNeg p).eval x = p.eval (-x) := by
  simp [compNeg_def]

/-- `compNeg` is an involution. -/
@[simp]
theorem compNeg_compNeg {R : Type*} [CommRing R] (p : R[X]) :
    compNeg (compNeg p) = p := by
  simp [compNeg_def, comp_assoc]

/-- `compNeg` as a ring endomorphism of `R[X]`. -/
noncomputable def compNegRingHom {R : Type*} [CommRing R] : R[X] →+* R[X] :=
  Polynomial.eval₂RingHom C (-X)

/-- Evaluation of `compNegRingHom` equals `compNeg`. -/
@[simp]
theorem compNegRingHom_apply {R : Type*} [CommRing R] (p : R[X]) :
    compNegRingHom p = compNeg p := by
  simp [compNegRingHom, compNeg_def, comp_eq_aeval, aeval_def]

/-- `compNeg` preserves sums of squares. -/
theorem IsSumSq.compNeg {R : Type*} [CommRing R] {p : R[X]} (hp : IsSumSq p) :
    IsSumSq (compNeg p) := by
  rw [← compNegRingHom_apply]
  induction hp with
  | zero => rw [map_zero]; exact .zero
  | sq_add a _ ih => rw [map_add, map_mul]; exact (IsSquare.mul_self _).isSumSq.add ih

/-- `compNeg` preserves membership in `quadraticModuleClosure` after mapping `G`. -/
theorem compNeg_mem_quadraticModuleClosure_image {R : Type*} [CommRing R] {G : Set R[X]}
    {p : R[X]} (hp : p ∈ AddSubmonoid.quadraticModuleClosure G) :
    compNeg p ∈ AddSubmonoid.quadraticModuleClosure (compNeg '' G) := by
  let S := AddSubmonoid.quadraticModuleClosure (compNeg '' G)
  let M : AddSubmonoid R[X] :=
    { carrier := {q : R[X] | compNeg q ∈ S}
      zero_mem' := by
        change compNeg 0 ∈ S
        rw [compNeg_def, zero_comp]
        exact S.zero_mem
      add_mem' := by
        intro a b (ha : compNeg a ∈ S) (hb : compNeg b ∈ S)
        change compNeg (a + b) ∈ S
        rw [compNeg_def, add_comp]
        exact S.add_mem ha hb }
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (compNeg '' G)
  have hM : M.IsQuadraticModule := AddSubmonoid.isQuadraticModule_iff.mpr
    ⟨by change compNeg 1 ∈ S
        rw [compNeg_def, one_comp]
        exact hqm.one_mem,
     fun a x (hx : compNeg x ∈ S) ↦ by
        change compNeg (a ^ 2 * x) ∈ S
        rw [compNeg_def, mul_comp, pow_comp]
        exact hqm.sq_mul_mem (a.comp (-X)) hx⟩
  exact (AddSubmonoid.quadraticModuleClosure_le_iff hM).mpr
    (fun g hg ↦ AddSubmonoid.subset_quadraticModuleClosure _ ⟨g, hg, rfl⟩) hp

/-- A linear factor `X - C a` is coprime to `q` iff `q.eval a ≠ 0`. -/
theorem isCoprime_X_sub_C_left_iff {K : Type*} [Field K] {a : K} {q : K[X]} :
    IsCoprime (X - C a) q ↔ q.eval a ≠ 0 := by
  constructor
  · intro ⟨u, v, huv⟩ h0
    have h := congrArg (Polynomial.eval a) huv
    simp [h0] at h
  · intro h0
    have hirr : Irreducible (X - C a) := Polynomial.irreducible_X_sub_C a
    exact hirr.coprime_iff_not_dvd.mpr fun hdvd ↦ h0 (eval_eq_zero_of_dvd_of_eval_eq_zero hdvd
      (by simp))

/-- Removing the full multiplicity `(X - C a) ^ (p.rootMultiplicity a)` leaves a cofactor
coprime to `(X - C a) ^ k`. -/
theorem isCoprime_pow_divByMonic_rootMultiplicity {K : Type*} [Field K] {p : K[X]} (hp : p ≠ 0)
    (a : K) (k : ℕ) :
    IsCoprime ((X - C a) ^ k) (p /ₘ (X - C a) ^ p.rootMultiplicity a) := by
  refine IsCoprime.pow_left ?_
  rw [isCoprime_X_sub_C_left_iff]
  exact eval_divByMonic_pow_rootMultiplicity_ne_zero a hp

/-- If `g.eval a = 0` and `0 < g.derivative.eval a`, then `a` is a simple root of `g`,
`g.derivSignRight a = 1`, `g.derivSignLeft a = -1`, and `g` is negative just left of `a` and
positive just right of `a`. -/
theorem simple_root_of_derivative_pos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {g : K[X]} {a : K} (ha0 : g.eval a = 0)
    (ha_pos : 0 < g.derivative.eval a) :
    g ≠ 0 ∧ g.rootMultiplicity a = 1 ∧ g.derivSignRight a = 1 ∧ g.derivSignLeft a = -1 ∧
      ∃ l u : K, l < a ∧ a < u ∧ (∀ x ∈ Set.Ioo l a, g.eval x < 0) ∧
        (∀ x ∈ Set.Ioo a u, 0 < g.eval x) := by
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at ha_pos
  have hmul : g.rootMultiplicity a = 1 := by
    refine le_antisymm ?_ ((rootMultiplicity_pos hg0).mpr ha0)
    by_contra! hge
    have hdiv : (X - C a) ^ 2 ∣ g := (le_rootMultiplicity_iff hg0).mp hge
    obtain ⟨q, hq⟩ := hdiv
    have hd : g.derivative.eval a = 0 := by
      rw [hq, derivative_mul, eval_add, eval_mul, eval_mul, derivative_pow,
        eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, pow_one]
      simp [pow_two]
    exact ha_pos.ne' hd
  have hR : g.derivSignRight a = 1 := by
    rw [derivSignRight_def, hmul, Function.iterate_one, sign_pos ha_pos]
  have hL : g.derivSignLeft a = -1 := by
    rw [derivSignLeft_def, hmul, pow_one, hR, mul_one]
  obtain ⟨l, u, hla, hau, hL', hR'⟩ := g.exists_derivSignLeft_derivSignRight a
  refine ⟨hg0, hmul, hR, hL, l, u, hla, hau, ?_, ?_⟩
  · intro x hx
    exact sign_eq_neg_one_iff.mp ((hL' x hx).trans hL)
  · intro x hx
    exact sign_eq_one_iff.mp ((hR' x hx).trans hR)

/-- Symmetric counterpart of `simple_root_of_derivative_pos` for `g.derivative.eval b < 0`. -/
theorem simple_root_of_derivative_neg {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {g : K[X]} {b : K} (hb0 : g.eval b = 0)
    (hb_neg : g.derivative.eval b < 0) :
    g ≠ 0 ∧ g.rootMultiplicity b = 1 ∧ g.derivSignRight b = -1 ∧ g.derivSignLeft b = 1 ∧
      ∃ l u : K, l < b ∧ b < u ∧ (∀ x ∈ Set.Ioo l b, 0 < g.eval x) ∧
        (∀ x ∈ Set.Ioo b u, g.eval x < 0) := by
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hb_neg
  have h1 := simple_root_of_derivative_pos (g := -g) (a := b) (by simp [hb0])
    (by simp [hb_neg])
  obtain ⟨_, hmul, hR, hL, l, u, hlb, hbu, hL', hR'⟩ := h1
  refine ⟨hg0, by simpa using hmul, ?_, ?_, l, u, hlb, hbu, ?_, ?_⟩
  · rw [derivSignRight_neg] at hR
    exact neg_eq_iff_eq_neg.mp hR
  · rw [derivSignLeft_neg] at hL
    exact neg_inj.mp hL
  · intro x hx; have := hL' x hx; simp only [eval_neg, neg_lt_zero] at this; exact this
  · intro x hx; have := hR' x hx; simp only [eval_neg, neg_pos] at this; exact this

end Helpers

end Papers.arxiv_2605_18980
