module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassie Grace and José Felipe Voloch,
   "Algebraic capsets", arXiv:2602.05254 (2026-03-09), https://arxiv.org/abs/2602.05254.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2602_05254.TwoConics

/-!
# Multi-Parabola Unions, Discriminant Conditions, and Frobenius-Orbit Capsets

This module formalizes planar unions of scaled parabolas, the quadratic-discriminant condition for
zero-sum triples across three parabolas, odd-degree impossibility of three-parabola capsets, the
Frobenius-orbit construction and `⌈((m : ℚ) ^ 2 + 2) / 6⌉₊` bound on independent quadratic
conditions in even degree, and concrete realizations and optimality in degrees `m = 2` and `m = 4`.

## Main declarations

* `Set.puncturedParabolaUnion`, `Set.parabolaUnion`, `Set.ncard_puncturedParabolaUnion`,
  `Set.ncard_parabolaUnion`, `Set.isCapset_parabolaUnion_iff`,
  `GaloisField.puncturedParabolaUnion_one_neg_one`, `GaloisField.ncard_puncturedParabolaUnion`,
  `GaloisField.ncard_parabolaUnion`: punctured and unpunctured multi-parabola unions.
* `Set.isSquare_neg_symm_of_parabola_add_eq_zero`,
  `GaloisField.isSquare_neg_symm_of_parabola_add_eq_zero`,
  `Set.isCapset_puncturedParabolaUnion_of_forall_not_isSquare`,
  `GaloisField.not_isCapset_puncturedParabolaUnion_of_zero_mem`,
  `GaloisField.isCapset_puncturedParabolaUnion_zero_one`,
  `Set.not_isCapset_puncturedParabolaUnion_of_neg_mem_of_third`,
  `Set.not_isCapset_puncturedParabolaUnion_of_isSquare_sub_sq`: discriminant condition and
  converse capset obstructions.
* `GaloisField.not_isCapset_puncturedParabolaUnion_triple_of_odd`,
  `GaloisField.ncard_le_two_of_isCapset_puncturedParabolaUnion_of_odd`: odd-`m` impossibility.
* `GaloisField.frobeniusOrbit`, `GaloisField.frobeniusTripleDisc`, `GaloisField.nonDiagTriples`,
  `GaloisField.exists_repFinset_frobeniusTripleDisc`, `GaloisField.frobeniusConditionVec`,
  `GaloisField.ncard_frobeniusConditionVec_le`, `GaloisField.finrank_frobeniusConditionSpan_le`,
  `GaloisField.isCapset_puncturedParabolaUnion_frobeniusOrbit_of_forall_rep`: Frobenius-orbit
  parabola unions and `⌈((m : ℚ) ^ 2 + 2) / 6⌉₊` bound on independent conditions.
* `GaloisField.ncard_biUnion_frobeniusOrbit`,
  `GaloisField.ncard_puncturedParabolaUnion_biUnion_frobeniusOrbit`,
  `GaloisField.exists_frobeniusOrbit_capset_two`, `GaloisField.finrank_frobeniusConditionSpan_two`,
  `GaloisField.ncard_le_two_and_sixteen_of_isCapset_puncturedParabolaUnion`,
  `GaloisField.ncard_le_two_and_seventeen_of_isCapset_parabolaUnion`,
  `GaloisField.exists_root_pow_four_add_self_add_two`,
  `GaloisField.exists_frobeniusOrbit_capset_four`,
  `GaloisField.finrank_frobeniusConditionSpan_four`: multi-orbit cardinalities, `m = 2` and
  `m = 4` Frobenius capsets and tightness, and exhaustive `m = 2` optimality.

## Source correspondence

Section 2 of Grace and Voloch, *Algebraic capsets*, `arXiv:2602.05254`
(`merged.tex`, lines 532–708: , odd-`m`
triple impossibility, , ,
, and ).

## Formalization Notes

* Punctured vs. unpunctured domain in multi-parabola unions (`merged.tex`, lines 580, 590, 627,
  660, , ): Lines 580, 590, 627, and 660 write
  `x ∈ 𝔽_{3^m}` in `{(x, c_i x^2) | ...}`, whereas  and
   report cardinalities `K * (3 ^ m - 1)` (`16` at `m = 2, K = 2`, `320`
  at `m = 4, K = 4`), corresponding to the punctured domain `x ∈ 𝔽_{3^m}^*` used in
   and line 563. Under `x ∈ 𝔽_{3^m}`, `(0, 0)` is included once
  (`Set.parabolaUnion_eq_insert_zero`) and the union is a capset iff the punctured union is a
  capset and no two coefficients in `S` sum to `0` (`Set.isCapset_parabolaUnion_iff`), yielding
  capsets of sizes `17` (`m = 2`) and `321` (`m = 4`). Both variants are formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2602_05254

/-! ### 1. Punctured and Unpunctured Multi-Parabola Unions -/

namespace Set
open _root_.Set

section Semiring

variable {K : Type*} [Semiring K]

/-- Union of punctured scaled parabolas `{(x, c * x ^ 2) | c ∈ S, x ≠ 0}` in `K × K`. -/
def puncturedParabolaUnion (S : Set K) : Set (K × K) :=
  {(x, c * x ^ 2) | (c ∈ S) (x : K) (_ : x ≠ 0)}

theorem puncturedParabolaUnion_def (S : Set K) :
    puncturedParabolaUnion S = {(x, c * x ^ 2) | (c ∈ S) (x : K) (_ : x ≠ 0)} := rfl

@[simp, grind =] theorem mem_puncturedParabolaUnion {S : Set K} {p : K × K} :
    p ∈ puncturedParabolaUnion S ↔ p.1 ≠ 0 ∧ ∃ c ∈ S, p.2 = c * p.1 ^ 2 := by
  rw [puncturedParabolaUnion_def]; refine ⟨fun ⟨c, hc, x, hx, hp⟩ ↦ hp ▸ ⟨hx, c, hc, rfl⟩, ?_⟩
  rcases p with ⟨x, y⟩; dsimp only; rintro ⟨hx, c, hc, rfl⟩; exact ⟨c, hc, x, hx, rfl⟩
/-- Union of unpunctured scaled parabolas `{(x, c * x ^ 2) | c ∈ S, x : K}` in `K × K`. -/
def parabolaUnion (S : Set K) : Set (K × K) := {(x, c * x ^ 2) | (c ∈ S) (x : K)}
theorem parabolaUnion_def (S : Set K) :
    parabolaUnion S = {(x, c * x ^ 2) | (c ∈ S) (x : K)} := rfl
@[simp, grind =] theorem mem_parabolaUnion {S : Set K} {p : K × K} :
    p ∈ parabolaUnion S ↔ ∃ c ∈ S, p.2 = c * p.1 ^ 2 := by
  rw [parabolaUnion_def]; refine ⟨fun ⟨c, hc, x, hp⟩ ↦ hp ▸ ⟨c, hc, rfl⟩, ?_⟩
  rcases p with ⟨x, y⟩; dsimp only; rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, x, rfl⟩
/-- The origin `(0, 0)` does not belong to `Set.puncturedParabolaUnion S`. -/
theorem zero_notMem_puncturedParabolaUnion (S : Set K) :
    ((0 : K), (0 : K)) ∉ puncturedParabolaUnion S := by simp
@[simp] theorem puncturedParabolaUnion_empty : puncturedParabolaUnion (∅ : Set K) = ∅ := by
  ext; simp
@[simp] theorem parabolaUnion_empty : parabolaUnion (∅ : Set K) = ∅ := by ext; simp
/-- `Set.puncturedParabolaUnion` is monotone in `S`. -/
theorem puncturedParabolaUnion_mono {S T : Set K} (h : S ⊆ T) :
    puncturedParabolaUnion S ⊆ puncturedParabolaUnion T := fun _ hp ↦
  let ⟨hp1, c, hc, hp2⟩ := mem_puncturedParabolaUnion.mp hp
  mem_puncturedParabolaUnion.mpr ⟨hp1, c, h hc, hp2⟩
/-- `Set.parabolaUnion` is monotone in `S`. -/
theorem parabolaUnion_mono {S T : Set K} (h : S ⊆ T) : parabolaUnion S ⊆ parabolaUnion T :=
  fun _ hp ↦ let ⟨c, hc, hp2⟩ := mem_parabolaUnion.mp hp; mem_parabolaUnion.mpr ⟨c, h hc, hp2⟩
/-- Every punctured parabola union is contained in the corresponding unpunctured parabola union. -/
theorem puncturedParabolaUnion_subset_parabolaUnion (S : Set K) :
    puncturedParabolaUnion S ⊆ parabolaUnion S :=
  fun _ hp ↦ mem_parabolaUnion.mpr (mem_puncturedParabolaUnion.mp hp).2
/-- For nonempty `S`, `Set.parabolaUnion S` adjoins `(0, 0)` to `Set.puncturedParabolaUnion S`. -/
theorem parabolaUnion_eq_insert_zero {S : Set K} (hS : S.Nonempty) :
    parabolaUnion S = insert ((0 : K), (0 : K)) (puncturedParabolaUnion S) := by
  ext ⟨x, y⟩; simp only [mem_parabolaUnion, mem_insert_iff, Prod.mk.injEq,
    mem_puncturedParabolaUnion]
  by_cases hx : x = 0
  · subst hx; rcases hS with ⟨c₀, hc₀⟩
    refine ⟨fun ⟨c, _, hy⟩ ↦ Or.inl ⟨rfl, hy.trans (by rw [zero_pow two_ne_zero, mul_zero])⟩, ?_⟩
    rintro (⟨_, rfl⟩ | ⟨hne, _⟩)
    exacts [⟨c₀, hc₀, by rw [zero_pow two_ne_zero, mul_zero]⟩, False.elim (hne rfl)]
  · exact ⟨fun h ↦ Or.inr ⟨hx, h⟩, fun h ↦ h.elim (fun ⟨h0, _⟩ ↦ False.elim (hx h0)) And.right⟩
end Semiring
section Field
variable {K : Type*} [Field K]
/-- Over a field `K`, `p ∈ Set.puncturedParabolaUnion S ↔ p.1 ≠ 0 ∧ p.2 / p.1 ^ 2 ∈ S`. -/
theorem mem_puncturedParabolaUnion_iff_div {S : Set K} {p : K × K} :
    p ∈ puncturedParabolaUnion S ↔ p.1 ≠ 0 ∧ p.2 / p.1 ^ 2 ∈ S := by
  rw [mem_puncturedParabolaUnion]; refine and_congr_right fun hp1 ↦ ?_
  have hx2 : p.1 ^ 2 ≠ 0 := pow_ne_zero 2 hp1
  exact ⟨fun ⟨c, hc, hp2⟩ ↦ by rwa [hp2, mul_div_cancel_right₀ c hx2],
    fun hdiv ↦ ⟨p.2 / p.1 ^ 2, hdiv, (div_mul_cancel₀ p.2 hx2).symm⟩⟩
/-- Over a finite field `K`, `(Set.puncturedParabolaUnion S).ncard = S.ncard * (Nat.card K - 1)`. -/
theorem ncard_puncturedParabolaUnion [Finite K] (S : Set K) :
    (puncturedParabolaUnion S).ncard = S.ncard * (Nat.card K - 1) := by
  let U : Set K := {x : K | x ≠ 0}; let φ : K × K → K × K := fun q ↦ (q.2, q.1 * q.2 ^ 2)
  have himg : φ '' (S ×ˢ U) = puncturedParabolaUnion S := by
    ext ⟨x, y⟩; simp only [mem_image, Prod.exists, mem_prod, mem_ofPred_eq, Prod.mk.injEq,
      mem_puncturedParabolaUnion, U, φ]
    exact ⟨fun ⟨c, _, ⟨hc, hx⟩, h1, h2⟩ ↦ ⟨h1 ▸ hx, c, hc, by rw [← h1, ← h2]⟩,
      fun ⟨hx, c, hc, hy⟩ ↦ ⟨c, x, ⟨hc, hx⟩, rfl, hy.symm⟩⟩
  have hinj : InjOn φ (S ×ˢ U) := by
    rintro ⟨c₁, x₁⟩ ⟨_, hx₁⟩ ⟨c₂, x₂⟩ ⟨_, _⟩ heq; obtain rfl : x₁ = x₂ := congrArg Prod.fst heq
    exact Prod.ext (mul_right_cancel₀ (pow_ne_zero 2 hx₁) (congrArg Prod.snd heq)) rfl
  have hU : U.ncard = Nat.card K - 1 := by
    have hunion : ({(0 : K)} : Set K) ∪ U = univ := eq_univ_iff_forall.mpr fun x ↦ em (x = 0)
    have hdisj : Disjoint ({(0 : K)} : Set K) U := disjoint_singleton_left.mpr fun h ↦ h rfl
    have huniv : (univ : Set K).ncard = 1 + U.ncard := by
      rw [← hunion, ncard_union_eq hdisj, ncard_singleton]
    rw [ncard_univ] at huniv; omega
  rw [← himg, hinj.ncard_image, ncard_prod, hU]
/-- Over a finite field `K`, `(Set.parabolaUnion S).ncard = S.ncard * (Nat.card K - 1) + 1` for
nonempty `S`. -/
theorem ncard_parabolaUnion [Finite K] {S : Set K} (hS : S.Nonempty) :
    (parabolaUnion S).ncard = S.ncard * (Nat.card K - 1) + 1 := by
  rw [parabolaUnion_eq_insert_zero hS,
    ncard_insert_of_notMem (zero_notMem_puncturedParabolaUnion S) (toFinite _),
    ncard_puncturedParabolaUnion]
private lemma three_eq_zero_of_algebra_zmod3 [Algebra (ZMod 3) K] : (3 : K) = 0 :=
  ((map_natCast (algebraMap (ZMod 3) K) 3).symm.trans rfl).trans (map_zero _)
/-- Over an extension `K` of `ZMod 3` and nonempty `S : Set K`, `Set.parabolaUnion S` is a capset
iff `Set.puncturedParabolaUnion S` is a capset and no two elements of `S` sum to `0`. -/
theorem isCapset_parabolaUnion_iff [Algebra (ZMod 3) K] {S : Set K} (hS : S.Nonempty) :
    Set.IsCapset (parabolaUnion S) ↔
      Set.IsCapset (puncturedParabolaUnion S) ∧ ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ + c₂ ≠ 0 := by
  refine ⟨fun hcap ↦ ⟨hcap.mono (puncturedParabolaUnion_subset_parabolaUnion S),
    fun c₁ hc₁ c₂ hc₂ hsum ↦ ?_⟩, ?_⟩
  · rcases hS with ⟨c₀, hc₀⟩
    have hp₀ : ((0 : K), (0 : K)) ∈ parabolaUnion S := mem_parabolaUnion.mpr ⟨c₀, hc₀, by simp⟩
    have hp₁ : ((1 : K), c₁) ∈ parabolaUnion S := mem_parabolaUnion.mpr ⟨c₁, hc₁, by simp⟩
    have hp₂ : ((-1 : K), c₂) ∈ parabolaUnion S := mem_parabolaUnion.mpr ⟨c₂, hc₂, by simp⟩
    have hzero : ((0 : K), (0 : K)) + (1, c₁) + (-1, c₂) = 0 := Prod.ext (by simp) (by simpa)
    exact zero_ne_one (congrArg Prod.fst
      ((isCapset_iff_add_eq_zero (parabolaUnion S)).mp hcap hp₀ hp₁ hp₂ hzero).1)
  · rintro ⟨hpunc, hno_neg⟩; rw [parabolaUnion_eq_insert_zero hS, isCapset_iff_add_eq_zero]
    have h0_axis : ∀ {q r : K × K}, q ∈ puncturedParabolaUnion S →
        r ∈ puncturedParabolaUnion S → ((0 : K), (0 : K)) + q + r = 0 → False := by
      rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hq hr hsum
      have hq' := mem_puncturedParabolaUnion.mp hq; have hr' := mem_puncturedParabolaUnion.mp hr
      dsimp only at hq' hr'; rcases hq' with ⟨hx₁, c₁, hc₁, rfl⟩; rcases hr' with ⟨_, c₂, hc₂, rfl⟩
      have hx₂ : x₂ = -x₁ := eq_neg_of_add_eq_zero_right (by simpa using congrArg Prod.fst hsum)
      have hsnd : c₁ * x₁ ^ 2 + c₂ * x₂ ^ 2 = 0 := by simpa using congrArg Prod.snd hsum
      rw [hx₂, neg_sq] at hsnd
      exact hno_neg c₁ hc₁ c₂ hc₂ ((mul_eq_zero.mp
        (by linear_combination hsnd : (c₁ + c₂) * x₁ ^ 2 = 0)).resolve_right (pow_ne_zero 2 hx₁))
    intro p hp q hq r hr hsum; have hfst0 : p.1 + q.1 + r.1 = 0 := congrArg Prod.fst hsum
    rcases mem_insert_iff.mp hp with rfl | hpP <;> rcases mem_insert_iff.mp hq with rfl | hqP <;>
      rcases mem_insert_iff.mp hr with rfl | hrP
    exacts [⟨rfl, rfl⟩, False.elim ((mem_puncturedParabolaUnion.mp hrP).1 (by simpa using hfst0)),
      False.elim ((mem_puncturedParabolaUnion.mp hqP).1 (by simpa using hfst0)),
      False.elim (h0_axis hqP hrP hsum),
      False.elim ((mem_puncturedParabolaUnion.mp hpP).1 (by simpa using hfst0)),
      False.elim (h0_axis hpP hrP (by linear_combination hsum)),
      False.elim (h0_axis hpP hqP (by linear_combination hsum)),
      (isCapset_iff_add_eq_zero (puncturedParabolaUnion S)).mp hpunc hpP hqP hrP hsum]
end Field
end Set
namespace GaloisField
open _root_.GaloisField
@[simp] theorem puncturedParabolaUnion_one_neg_one (m : ℕ) :
    Set.puncturedParabolaUnion ({1, -1} : Set (GaloisField 3 m)) = twoConicsCapset m := by
  ext p; rw [Set.mem_puncturedParabolaUnion, mem_twoConicsCapset]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨c, rfl | rfl, hp2⟩; exacts [Or.inl (by simpa using hp2), Or.inr (by simpa using hp2)]
  · rintro (hp2 | hp2)
    exacts [⟨1, Or.inl rfl, by simpa using hp2⟩, ⟨-1, Or.inr rfl, by simpa using hp2⟩]
/-- Cardinality `S.ncard * (3 ^ m - 1)` of `Set.puncturedParabolaUnion S` over `GaloisField 3 m`. -/
theorem ncard_puncturedParabolaUnion {m : ℕ} (hm : m ≠ 0) (S : Set (GaloisField 3 m)) :
    (Set.puncturedParabolaUnion S).ncard = S.ncard * (3 ^ m - 1) := by
  rw [Set.ncard_puncturedParabolaUnion, GaloisField.card 3 m hm]
/-- Cardinality `S.ncard * (3 ^ m - 1) + 1` of `Set.parabolaUnion S` over `GaloisField 3 m`. -/
theorem ncard_parabolaUnion {m : ℕ} (hm : m ≠ 0) {S : Set (GaloisField 3 m)} (hS : S.Nonempty) :
    (Set.parabolaUnion S).ncard = S.ncard * (3 ^ m - 1) + 1 := by
  rw [Set.ncard_parabolaUnion hS, GaloisField.card 3 m hm]
end GaloisField

/-! ### 2. Discriminant Condition and Converse Capset Obstructions -/

namespace Set
open _root_.Set

section Discriminant
variable {K : Type*} [Field K]
/-- Over any field `K`, if `(x₁, c₁ * x₁ ^ 2) + (x₂, c₂ * x₂ ^ 2) + (x₃, c₃ * x₃ ^ 2) = 0` with
`x₂ ≠ 0`, then `-(c₁ * c₂ + c₁ * c₃ + c₂ * c₃)` is a square in `K`. -/
theorem isSquare_neg_symm_of_parabola_add_eq_zero {x₁ x₂ x₃ c₁ c₂ c₃ : K} (hx₂ : x₂ ≠ 0)
    (hsum : (x₁, c₁ * x₁ ^ 2) + (x₂, c₂ * x₂ ^ 2) + (x₃, c₃ * x₃ ^ 2) = 0) :
    IsSquare (-(c₁ * c₂ + c₁ * c₃ + c₂ * c₃)) := by
  have hx₃ : x₃ = -(x₁ + x₂) := eq_neg_of_add_eq_zero_right (congrArg Prod.fst hsum)
  have hy : c₁ * x₁ ^ 2 + c₂ * x₂ ^ 2 + c₃ * (-(x₁ + x₂)) ^ 2 = 0 := hx₃ ▸ congrArg Prod.snd hsum
  have hident : ((c₁ + c₃) * x₁ + c₃ * x₂) ^ 2 = -(c₁ * c₂ + c₁ * c₃ + c₂ * c₃) * x₂ ^ 2 := by
    calc ((c₁ + c₃) * x₁ + c₃ * x₂) ^ 2
        = (c₁ + c₃) * (c₁ * x₁ ^ 2 + c₂ * x₂ ^ 2 + c₃ * (-(x₁ + x₂)) ^ 2) -
            (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) * x₂ ^ 2 := by ring
      _ = -(c₁ * c₂ + c₁ * c₃ + c₂ * c₃) * x₂ ^ 2 := by rw [hy, mul_zero, zero_sub, neg_mul]
  refine ⟨((c₁ + c₃) * x₁ + c₃ * x₂) / x₂, ?_⟩; field_simp [hx₂]; linear_combination -hident
/-- Over an extension `K` of `ZMod 3`, if `0 ∉ S` and `-(c₁ * c₂ + c₁ * c₃ + c₂ * c₃)` is a
non-square for every non-diagonal triple in `S`, then `Set.puncturedParabolaUnion S` is a capset. -/
theorem isCapset_puncturedParabolaUnion_of_forall_not_isSquare [Algebra (ZMod 3) K] {S : Set K}
    (h0 : 0 ∉ S) (hnsq : ∀ c₁ ∈ S, ∀ c₂ ∈ S, ∀ c₃ ∈ S,
      ¬ (c₁ = c₂ ∧ c₂ = c₃) → ¬ IsSquare (-(c₁ * c₂ + c₁ * c₃ + c₂ * c₃))) :
    Set.IsCapset (puncturedParabolaUnion S) := by
  rw [isCapset_iff_add_eq_zero]; rintro ⟨x₁, y₁⟩ hp ⟨x₂, y₂⟩ hq ⟨x₃, y₃⟩ hr hsum
  have hp' := mem_puncturedParabolaUnion.mp hp; have hq' := mem_puncturedParabolaUnion.mp hq
  have hr' := mem_puncturedParabolaUnion.mp hr; dsimp only at hp' hq' hr'
  rcases hp' with ⟨_, c₁, hc₁, rfl⟩; rcases hq' with ⟨hx₂, c₂, hc₂, rfl⟩
  rcases hr' with ⟨_, c₃, hc₃, rfl⟩
  by_cases hdiag : c₁ = c₂ ∧ c₂ = c₃
  · rcases hdiag with ⟨rfl, rfl⟩
    exact (isCapset_iff_add_eq_zero _).mp
      (isAffineCap_scaledParabola (fun h ↦ h0 (h ▸ hc₁))).isCapset
      ⟨x₁, rfl⟩ ⟨x₂, rfl⟩ ⟨x₃, rfl⟩ hsum
  · exact False.elim (hnsq c₁ hc₁ c₂ hc₂ c₃ hc₃ hdiag
      (isSquare_neg_symm_of_parabola_add_eq_zero hx₂ hsum))
/-- Over an extension `K` of `ZMod 3`, if `S` contains `{c, -c}` (`c ≠ 0`) and `d ∉ {c, -c}`, then
`Set.puncturedParabolaUnion S` is not a capset. -/
theorem not_isCapset_puncturedParabolaUnion_of_neg_mem_of_third [Algebra (ZMod 3) K]
    {S : Set K} {c d : K} (hc : c ∈ S) (hnc : -c ∈ S) (hd : d ∈ S)
    (hc0 : c ≠ 0) (hdc : d ≠ c) (hdnc : d ≠ -c) : ¬ Set.IsCapset (puncturedParabolaUnion S) := by
  intro hcap; have h3 : (3 : K) = 0 := three_eq_zero_of_algebra_zmod3
  have hp₁ : (c - d, c * (c - d) ^ 2) ∈ puncturedParabolaUnion S :=
    mem_puncturedParabolaUnion.mpr ⟨sub_ne_zero.mpr hdc.symm, c, hc, rfl⟩
  have hp₂ : (c + d, (-c) * (c + d) ^ 2) ∈ puncturedParabolaUnion S :=
    mem_puncturedParabolaUnion.mpr ⟨fun h ↦ hdnc (eq_neg_of_add_eq_zero_right h), -c, hnc, rfl⟩
  have hp₃ : (c, d * c ^ 2) ∈ puncturedParabolaUnion S :=
    mem_puncturedParabolaUnion.mpr ⟨hc0, d, hd, rfl⟩
  have hsum : (c - d, c * (c - d) ^ 2) + (c + d, (-c) * (c + d) ^ 2) + (c, d * c ^ 2) = 0 :=
    Prod.ext
      (by simp only [Prod.mk_add_mk, Prod.fst_zero]
          calc (c - d) + (c + d) + c = (3 : K) * c := by ring
            _ = 0 := by rw [h3, zero_mul])
      (by simp only [Prod.mk_add_mk, Prod.snd_zero]
          calc c * (c - d) ^ 2 + (-c) * (c + d) ^ 2 + d * c ^ 2
              = -((3 : K) * (c ^ 2 * d)) := by ring
            _ = 0 := by rw [h3, zero_mul, neg_zero])
  have hp13 := ((isCapset_iff_add_eq_zero _).mp hcap hp₁ hp₂ hp₃ hsum).1.trans
    ((isCapset_iff_add_eq_zero _).mp hcap hp₁ hp₂ hp₃ hsum).2
  have hd0 : d = 0 := by linear_combination -(congrArg Prod.fst hp13)
  have hsnd := congrArg Prod.snd hp13; rw [hd0, sub_zero, zero_mul] at hsnd
  exact pow_ne_zero 3 hc0 (by linear_combination hsnd)
/-- Over an extension `K` of `ZMod 3`, if `a, b ∈ S` satisfy `a ≠ 0`, `a ≠ b`, `a + b ≠ 0`, and
`IsSquare (a * b - a ^ 2)`, then `Set.puncturedParabolaUnion S` is not a capset. -/
theorem not_isCapset_puncturedParabolaUnion_of_isSquare_sub_sq [Algebra (ZMod 3) K]
    {S : Set K} {a b : K} (ha : a ∈ S) (hb : b ∈ S)
    (ha0 : a ≠ 0) (hab : a ≠ b) (hab_sum : a + b ≠ 0) (hsq : IsSquare (a * b - a ^ 2)) :
    ¬ Set.IsCapset (puncturedParabolaUnion S) := by
  rcases hsq with ⟨s, hs⟩; intro hcap; have h3 : (3 : K) = 0 := three_eq_zero_of_algebra_zmod3
  have hss : s ^ 2 = a * b - a ^ 2 := by rw [sq, ← hs]
  have hx₁ : s - b ≠ 0 := fun h0 ↦ hab_sum <| sq_eq_zero_iff.mp <| by
    calc (a + b) ^ 2 = (s ^ 2 - (a * b - a ^ 2)) - (s - b) * (s + b) + (3 : K) * (a * b) := by ring
      _ = 0 := by rw [hss, h0, h3]; ring
  have hx₃ : -(s + a) ≠ 0 := fun h0 ↦ mul_ne_zero ha0 hab_sum <| by
    calc a * (a + b) = ((a * b - a ^ 2) - s ^ 2) + (s + a) * (s - a) + (3 : K) * a ^ 2 := by ring
      _ = 0 := by rw [hss, neg_eq_zero.mp h0, h3]; ring
  have hp₁ : (s - b, a * (s - b) ^ 2) ∈ puncturedParabolaUnion S :=
    mem_puncturedParabolaUnion.mpr ⟨hx₁, a, ha, rfl⟩
  have hp₂ : (a + b, a * (a + b) ^ 2) ∈ puncturedParabolaUnion S :=
    mem_puncturedParabolaUnion.mpr ⟨hab_sum, a, ha, rfl⟩
  have hp₃ : (-(s + a), b * (-(s + a)) ^ 2) ∈ puncturedParabolaUnion S :=
    mem_puncturedParabolaUnion.mpr ⟨hx₃, b, hb, rfl⟩
  have hsum : (s - b, a * (s - b) ^ 2) + (a + b, a * (a + b) ^ 2) +
      (-(s + a), b * (-(s + a)) ^ 2) = 0 :=
    Prod.ext (by simp only [Prod.mk_add_mk, Prod.fst_zero]; ring) <| by
      simp only [Prod.mk_add_mk, Prod.snd_zero]
      calc a * (s - b) ^ 2 + a * (a + b) ^ 2 + b * (-(s + a)) ^ 2
          = (a + b) * (s ^ 2 - (a * b - a ^ 2)) + (3 : K) * (a * b * (a + b)) := by ring
        _ = 0 := by rw [hss, sub_self, mul_zero, h3, zero_mul, add_zero]
  have heq := (isCapset_iff_add_eq_zero _).mp hcap hp₁ hp₂ hp₃ hsum
  have hx23 : a + b = -(s + a) := congrArg Prod.fst heq.2
  have hsnd : a * (a + b) ^ 2 = b * (-(s + a)) ^ 2 := congrArg Prod.snd heq.2
  rw [← hx23] at hsnd; exact hab (mul_right_cancel₀ (pow_ne_zero 2 hab_sum) hsnd)
end Discriminant
end Set
namespace GaloisField
open _root_.GaloisField
/-- In `GaloisField 3 m`, if `(x₁, c₁ * x₁ ^ 2) + (x₂, c₂ * x₂ ^ 2) + (x₃, c₃ * x₃ ^ 2) = 0` with
`x₂ ≠ 0`, then `-(c₁ * c₂ + c₁ * c₃ + c₂ * c₃)` is a square in `GaloisField 3 m`. -/
theorem isSquare_neg_symm_of_parabola_add_eq_zero {m : ℕ}
    {x₁ x₂ x₃ c₁ c₂ c₃ : GaloisField 3 m} (hx₂ : x₂ ≠ 0)
    (hsum : (x₁, c₁ * x₁ ^ 2) + (x₂, c₂ * x₂ ^ 2) + (x₃, c₃ * x₃ ^ 2) = 0) :
    IsSquare (-(c₁ * c₂ + c₁ * c₃ + c₂ * c₃)) :=
  Set.isSquare_neg_symm_of_parabola_add_eq_zero hx₂ hsum
/-- For `2 ≤ m`, if `0 ∈ S`, then `Set.puncturedParabolaUnion S` is not a capset. -/
theorem not_isCapset_puncturedParabolaUnion_of_zero_mem {m : ℕ} (hm : 2 ≤ m)
    {S : Set (GaloisField 3 m)} (h0 : 0 ∈ S) : ¬ Set.IsCapset (Set.puncturedParabolaUnion S) := by
  let K := GaloisField 3 m; intro hcap; have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  obtain ⟨α, hα⟩ : ∃ α : K, α ∉ Set.range (algebraMap (ZMod 3) K) := by
    by_contra hall; push Not at hall
    have huniv : Set.range (algebraMap (ZMod 3) K) = Set.univ := Set.eq_univ_iff_forall.mpr hall
    have hcard_univ : (Set.univ : Set K).ncard = 3 ^ m := by
      rw [Set.ncard_univ, GaloisField.card 3 m (by omega)]
    have hcard_range : (Set.range (algebraMap (ZMod 3) K)).ncard ≤ 3 := by
      rw [← Set.image_univ]; exact (Set.ncard_image_le (Set.toFinite Set.univ)).trans_eq
        ((Set.ncard_univ (ZMod 3)).trans (Nat.card_eq_fintype_card.trans (ZMod.card 3)))
    have h9 : 3 ^ 2 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide : 0 < 3) hm
    rw [huniv, hcard_univ] at hcard_range; omega
  have hp₁ : (α, (0 : K)) ∈ Set.puncturedParabolaUnion S := Set.mem_puncturedParabolaUnion.mpr
    ⟨fun h ↦ hα ⟨0, (map_zero _).trans h.symm⟩, 0, h0, (zero_mul _).symm⟩
  have hp₂ : (α + 1, (0 : K)) ∈ Set.puncturedParabolaUnion S := Set.mem_puncturedParabolaUnion.mpr
    ⟨fun h ↦ hα ⟨-1, by rw [map_neg, map_one, eq_neg_of_add_eq_zero_left h]⟩,
      0, h0, (zero_mul _).symm⟩
  have hp₃ : (α - 1, (0 : K)) ∈ Set.puncturedParabolaUnion S := Set.mem_puncturedParabolaUnion.mpr
    ⟨fun h ↦ hα ⟨1, by rw [map_one, sub_eq_zero.mp h]⟩, 0, h0, (zero_mul _).symm⟩
  have hsum : (α, (0 : K)) + (α + 1, 0) + (α - 1, 0) = 0 := Prod.ext
    (by simp only [Prod.mk_add_mk, Prod.fst_zero]
        calc α + (α + 1) + (α - 1) = (3 : K) * α := by ring
          _ = 0 := by rw [h3, zero_mul]) (by simp)
  have heq := (Set.isCapset_iff_add_eq_zero _).mp hcap hp₁ hp₂ hp₃ hsum
  exact one_ne_zero (by linear_combination -(congrArg Prod.fst heq.1) : (1 : K) = 0)
/-- At `m = 1`, `Set.puncturedParabolaUnion ({0} : Set (GaloisField 3 1))` has size `2` and is a
capset. -/
theorem isCapset_puncturedParabolaUnion_zero_one :
    Set.IsCapset (Set.puncturedParabolaUnion ({0} : Set (GaloisField 3 1))) := by
  have hcard : (Set.puncturedParabolaUnion ({0} : Set (GaloisField 3 1))).ncard = 2 := by
    rw [ncard_puncturedParabolaUnion (by decide), Set.ncard_singleton]; decide
  rcases Set.ncard_eq_two.mp hcard with ⟨p, q, _, heq⟩; exact heq ▸ Set.isCapset_pair p q
/-! ### 3. Impossibility of Three Punctured Parabolas for Odd `m` -/
private lemma isSquare_of_isSquare_mul_sq {F : Type*} [Field F] {u r : F}
    (hr : r ≠ 0) (h : IsSquare (u * r ^ 2)) : IsSquare u := by
  rcases h with ⟨s, hs⟩; refine ⟨s / r, ?_⟩; field_simp [hr]; linear_combination hs
private lemma triple_add_ne_zero_of_isCapset {K : Type*} [Field K] [Algebra (ZMod 3) K]
    {a b c : K} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hcap : Set.IsCapset (Set.puncturedParabolaUnion ({a, b, c} : Set K))) :
    a + b ≠ 0 ∧ a + c ≠ 0 ∧ b + c ≠ 0 := by
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_⟩
  · have hb_eq := eq_neg_of_add_eq_zero_right hs
    exact Set.not_isCapset_puncturedParabolaUnion_of_neg_mem_of_third (S := {a, b, c})
      (c := a) (d := c) (Or.inl rfl) (Or.inr (Or.inl hb_eq.symm)) (Or.inr (Or.inr rfl))
      ha0 hac.symm (hb_eq ▸ hbc.symm) hcap
  · have hc_eq := eq_neg_of_add_eq_zero_right hs
    exact Set.not_isCapset_puncturedParabolaUnion_of_neg_mem_of_third (S := {a, b, c})
      (c := a) (d := b) (Or.inl rfl) (Or.inr (Or.inr hc_eq.symm)) (Or.inr (Or.inl rfl))
      ha0 hab.symm (hc_eq ▸ hbc) hcap
  · have hc_eq := eq_neg_of_add_eq_zero_right hs
    exact Set.not_isCapset_puncturedParabolaUnion_of_neg_mem_of_third (S := {a, b, c})
      (c := b) (d := a) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr hc_eq.symm)) (Or.inl rfl)
      hb0 hab (hc_eq ▸ hac) hcap
private lemma isSquare_neg_mul_of_isCapset {m : ℕ}
    {S : Set (GaloisField 3 m)} (hcap : Set.IsCapset (Set.puncturedParabolaUnion S))
    {u v : GaloisField 3 m} (hu : u ∈ S) (hv : v ∈ S)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v) (huv_sum : u + v ≠ 0) : IsSquare (-(u * v)) := by
  have hns1 : ¬ IsSquare (u * v - u ^ 2) := fun hsq ↦
    Set.not_isCapset_puncturedParabolaUnion_of_isSquare_sub_sq hu hv hu0 huv huv_sum hsq hcap
  have hns2 : ¬ IsSquare (u * v - v ^ 2) := fun hsq ↦
    Set.not_isCapset_puncturedParabolaUnion_of_isSquare_sub_sq hv hu hv0 huv.symm
      (by rwa [add_comm]) (mul_comm u v ▸ hsq) hcap
  have hp := FiniteField.isSquare_mul_of_not_isSquare hns1 hns2
  rw [show (u * v - u ^ 2) * (u * v - v ^ 2) = (-(u * v)) * (v - u) ^ 2 by ring] at hp
  exact isSquare_of_isSquare_mul_sq (sub_ne_zero.mpr huv.symm) hp
private lemma not_isSquare_mul_of_isCapset_odd {m : ℕ} (hm : Odd m)
    {S : Set (GaloisField 3 m)} (hcap : Set.IsCapset (Set.puncturedParabolaUnion S))
    {u v : GaloisField 3 m} (hu : u ∈ S) (hv : v ∈ S)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v) (huv_sum : u + v ≠ 0) : ¬ IsSquare (u * v) := by
  have hsq_neg := isSquare_neg_mul_of_isCapset hcap hu hv hu0 hv0 huv huv_sum
  rintro ⟨r, hr⟩; have hr0 : r ≠ 0 := fun h ↦ mul_ne_zero hu0 hv0 (by rw [hr, h, mul_zero])
  rw [show -(u * v) = (-1) * r ^ 2 by rw [hr, sq]; ring] at hsq_neg
  exact not_isSquare_neg_one_of_odd hm (isSquare_of_isSquare_mul_sq hr0 hsq_neg)
/-- For odd `m` and pairwise distinct `a, b, c : GaloisField 3 m`,
`Set.puncturedParabolaUnion {a, b, c}` is not a capset. -/
theorem not_isCapset_puncturedParabolaUnion_triple_of_odd {m : ℕ} (hm : Odd m)
    {a b c : GaloisField 3 m} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ¬ Set.IsCapset (Set.puncturedParabolaUnion ({a, b, c} : Set (GaloisField 3 m))) := by
  let S : Set (GaloisField 3 m) := {a, b, c}; intro hcap; have hm_pos : 0 < m := hm.pos
  by_cases h0 : (0 : GaloisField 3 m) ∈ S
  · by_cases hm1 : m = 1
    · subst hm1
      have hS_card : S.ncard = 3 := by
        change ({a, b, c} : Set (GaloisField 3 1)).ncard = 3
        rw [Set.ncard_insert_of_notMem (by simp [hab, hac]),
          Set.ncard_insert_of_notMem (by simp [hbc]), Set.ncard_singleton]
      have huniv_card : (Set.univ : Set (GaloisField 3 1)).ncard = 3 := by
        rw [Set.ncard_univ, GaloisField.card 3 1 (by decide), pow_one]
      have hS_univ : S = Set.univ :=
        Set.eq_of_subset_of_ncard_le (Set.subset_univ S) (by omega) (Set.toFinite _)
      have hmem : ∀ x : GaloisField 3 1, x ∈ S := fun x ↦ hS_univ ▸ trivial
      exact Set.not_isCapset_puncturedParabolaUnion_of_neg_mem_of_third
        (S := S) (c := 1) (d := 0) (hmem 1) (hmem (-1)) (hmem 0)
        one_ne_zero zero_ne_one (neg_ne_zero.mpr one_ne_zero).symm hcap
    · exact not_isCapset_puncturedParabolaUnion_of_zero_mem (by omega) h0 hcap
  · simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h0
    rcases h0 with ⟨ha0, hb0, hc0⟩
    have ha0' : a ≠ 0 := Ne.symm ha0; have hb0' : b ≠ 0 := Ne.symm hb0
    have hc0' : c ≠ 0 := Ne.symm hc0
    rcases triple_add_ne_zero_of_isCapset ha0' hb0' hab hbc hac hcap with ⟨hab_s, hac_s, hbc_s⟩
    have hns_ab := not_isSquare_mul_of_isCapset_odd hm hcap
      (Or.inl rfl) (Or.inr (Or.inl rfl)) ha0' hb0' hab hab_s
    have hns_ac := not_isSquare_mul_of_isCapset_odd hm hcap
      (Or.inl rfl) (Or.inr (Or.inr rfl)) ha0' hc0' hac hac_s
    have hns_bc := not_isSquare_mul_of_isCapset_odd hm hcap
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hb0' hc0' hbc hbc_s
    have hsq_prod := FiniteField.isSquare_mul_of_not_isSquare hns_ab hns_ac
    rw [show (a * b) * (a * c) = (b * c) * a ^ 2 by ring] at hsq_prod
    exact hns_bc (isSquare_of_isSquare_mul_sq ha0' hsq_prod)
/-- For odd `m`, any capset `Set.puncturedParabolaUnion S` over `GaloisField 3 m` satisfies
`S.ncard ≤ 2`. -/
theorem ncard_le_two_of_isCapset_puncturedParabolaUnion_of_odd {m : ℕ} (hm : Odd m)
    {S : Set (GaloisField 3 m)} (hcap : Set.IsCapset (Set.puncturedParabolaUnion S)) :
    S.ncard ≤ 2 := by
  by_contra hlt
  obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_card_eq (s := S) (n := 3) (by omega)
  rcases Set.ncard_eq_three.mp hTcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  exact not_isCapset_puncturedParabolaUnion_triple_of_odd hm hab hbc hac
    (hcap.mono (Set.puncturedParabolaUnion_mono hTS))

/-! ### 4. Frobenius-Orbit Parabola Unions and Bound on Independent Conditions -/
/-- The Frobenius orbit `{a ^ (3 ^ i) | i : Fin m}` of `a : GaloisField 3 m`. -/
def frobeniusOrbit {m : ℕ} (a : GaloisField 3 m) : Set (GaloisField 3 m) :=
  {a ^ (3 ^ (i : ℕ)) | i : Fin m}
theorem frobeniusOrbit_def {m : ℕ} (a : GaloisField 3 m) :
    frobeniusOrbit a = {a ^ (3 ^ (i : ℕ)) | i : Fin m} := rfl
@[simp, grind =] theorem mem_frobeniusOrbit {m : ℕ} {a x : GaloisField 3 m} :
    x ∈ frobeniusOrbit a ↔ ∃ i : Fin m, a ^ (3 ^ (i : ℕ)) = x := Iff.rfl
/-- When `i ↦ a ^ (3 ^ i)` is injective on `Fin m`, `(frobeniusOrbit a).ncard = m`. -/
theorem ncard_frobeniusOrbit_of_injective {m : ℕ} {a : GaloisField 3 m}
    (hinj : Function.Injective (fun i : Fin m ↦ a ^ (3 ^ (i : ℕ)))) :
    (frobeniusOrbit a).ncard = m := by
  change (Set.range (fun i : Fin m ↦ a ^ (3 ^ (i : ℕ)))).ncard = m
  rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
/-- Symmetric discriminant `-(c₁ * c₂ + c₁ * c₃ + c₂ * c₃)` of the Frobenius triple
`(a ^ (3 ^ i), a ^ (3 ^ j), a ^ (3 ^ k))` indexed by `t = (i, j, k)`. -/
noncomputable def frobeniusTripleDisc {m : ℕ} (a : GaloisField 3 m)
    (t : Fin m × Fin m × Fin m) : GaloisField 3 m :=
  -(a ^ (3 ^ (t.1 : ℕ)) * a ^ (3 ^ (t.2.1 : ℕ)) +
    a ^ (3 ^ (t.1 : ℕ)) * a ^ (3 ^ (t.2.2 : ℕ)) +
    a ^ (3 ^ (t.2.1 : ℕ)) * a ^ (3 ^ (t.2.2 : ℕ)))
theorem frobeniusTripleDisc_def {m : ℕ} (a : GaloisField 3 m) (t : Fin m × Fin m × Fin m) :
    frobeniusTripleDisc a t = -(a ^ (3 ^ (t.1 : ℕ)) * a ^ (3 ^ (t.2.1 : ℕ)) +
      a ^ (3 ^ (t.1 : ℕ)) * a ^ (3 ^ (t.2.2 : ℕ)) +
      a ^ (3 ^ (t.2.1 : ℕ)) * a ^ (3 ^ (t.2.2 : ℕ))) := rfl
/-- Finset of non-diagonal index triples `(i, j, k) ∈ Fin m × Fin m × Fin m`. -/
def nonDiagTriples (m : ℕ) : Finset (Fin m × Fin m × Fin m) :=
  Finset.univ.filter (fun t ↦ ¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2))
theorem nonDiagTriples_def (m : ℕ) :
    nonDiagTriples m = Finset.univ.filter (fun t ↦ ¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2)) := rfl
@[simp, grind =] theorem mem_nonDiagTriples {m : ℕ} {t : Fin m × Fin m × Fin m} :
    t ∈ nonDiagTriples m ↔ ¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2) := by simp [nonDiagTriples_def]
/-- In `GaloisField 3 m` with `m ≠ 0`, every element satisfies `a ^ (3 ^ m) = a`. -/
theorem pow_three_pow_self {m : ℕ} (hm : m ≠ 0) (a : GaloisField 3 m) : a ^ (3 ^ m) = a := by
  let _ : Fintype (GaloisField 3 m) := Fintype.ofFinite (GaloisField 3 m)
  have hcard : Fintype.card (GaloisField 3 m) = 3 ^ m :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 3 m hm)
  rw [← hcard, FiniteField.pow_card]
/-- In `GaloisField 3 m` (`m ≠ 0`), Frobenius exponents reduce mod `m`:
`a ^ (3 ^ k) = a ^ (3 ^ (k % m))`. -/
theorem pow_three_pow_mod {m : ℕ} (hm : m ≠ 0) (a : GaloisField 3 m) (k : ℕ) :
    a ^ (3 ^ k) = a ^ (3 ^ (k % m)) := by
  have hstep : ∀ q r : ℕ, a ^ (3 ^ (m * q + r)) = a ^ (3 ^ r) := fun q r ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show m * (q + 1) + r = m + (m * q + r) by ring,
        pow_add, pow_mul, pow_three_pow_self hm, ih]
  conv_lhs => rw [← Nat.div_add_mod k m]; exact hstep (k / m) (k % m)
private lemma ne_zero_of_frobenius_inj {m : ℕ} (hm2 : 2 ≤ m) {a : GaloisField 3 m}
    (hinj : Function.Injective (fun i : Fin m ↦ a ^ (3 ^ (i : ℕ)))) : a ≠ 0 := fun h0 ↦ by
  have h01 : (⟨0, by omega⟩ : Fin m) = ⟨1, by omega⟩ := hinj <| by
    dsimp only; rw [h0, zero_pow (by decide), zero_pow (by decide)]
  have hv : (0 : ℕ) = 1 := congrArg Fin.val h01; omega
private def SqMul {F : Type*} [Field F] (x y : F) : Prop := ∃ u : Fˣ, x = (u : F) ^ 2 * y
private lemma sqMul_symm {F : Type*} [Field F] {x y : F} (h : SqMul x y) : SqMul y x := by
  rcases h with ⟨u, rfl⟩; refine ⟨u⁻¹, ?_⟩
  have hu0 : (u : F) ≠ 0 := Units.ne_zero u; rw [Units.val_inv_eq_inv_val]; field_simp [hu0]
private lemma sqMul_trans {F : Type*} [Field F] {x y z : F}
    (h₁ : SqMul x y) (h₂ : SqMul y z) : SqMul x z := by
  rcases h₁ with ⟨u₁, rfl⟩; rcases h₂ with ⟨u₂, rfl⟩; exact ⟨u₁ * u₂, by push_cast; ring⟩
private lemma isSquare_iff_of_sqMul {F : Type*} [Field F] {x y : F} (h : SqMul x y) :
    IsSquare x ↔ IsSquare y := by
  have himp : ∀ {a b : F}, SqMul a b → IsSquare b → IsSquare a := by
    rintro a b ⟨u, rfl⟩ ⟨s, rfl⟩; exact ⟨(u : F) * s, by ring⟩
  exact ⟨himp (sqMul_symm h), himp h⟩
private lemma add_pow_three_pow {m : ℕ} (x y : GaloisField 3 m) (n : ℕ) :
    (x + y) ^ (3 ^ n) = x ^ (3 ^ n) + y ^ (3 ^ n) := by
  have h3 : (3 : GaloisField 3 m) = 0 := CharP.cast_eq_zero (GaloisField 3 m) 3
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ih]
    calc (x ^ (3 ^ n) + y ^ (3 ^ n)) ^ 3 = (x ^ (3 ^ n)) ^ 3 + (y ^ (3 ^ n)) ^ 3 +
          (3 : GaloisField 3 m) * (x ^ (3 ^ n) * y ^ (3 ^ n) * (x ^ (3 ^ n) + y ^ (3 ^ n))) := by
          ring
      _ = x ^ (3 ^ n * 3) + y ^ (3 ^ n * 3) := by rw [h3, zero_mul, add_zero, ← pow_mul, ← pow_mul]
private lemma sqMul_pow_three_pow {F : Type*} [Field F] (x : F) (n : ℕ) :
    SqMul (x ^ (3 ^ n)) x := by
  by_cases hx : x = 0
  · subst hx; exact ⟨1, by rw [zero_pow (pow_ne_zero n (by decide)), mul_zero]⟩
  · obtain ⟨k, hk⟩ : Odd (3 ^ n) := Odd.pow (by decide : Odd 3)
    refine ⟨Units.mk0 (x ^ k) (pow_ne_zero k hx), ?_⟩
    rw [Units.val_mk0, hk, pow_add, pow_one, ← pow_mul, mul_comm 2 k, pow_mul]
private lemma frobeniusTripleDisc_shift {m : ℕ} [NeZero m] (a : GaloisField 3 m)
    (i j k s : Fin m) :
    SqMul (frobeniusTripleDisc a (i, j, k)) (frobeniusTripleDisc a (i + s, j + s, k + s)) := by
  have hm : m ≠ 0 := NeZero.ne m
  have hpow : ∀ u : Fin m, (a ^ (3 ^ (u : ℕ))) ^ (3 ^ (s : ℕ)) = a ^ (3 ^ ((u + s : Fin m) : ℕ)) :=
    fun u ↦ by rw [← pow_mul, ← pow_add, pow_three_pow_mod hm, Fin.val_add]
  have hdisc : (frobeniusTripleDisc a (i, j, k)) ^ (3 ^ (s : ℕ)) =
      frobeniusTripleDisc a (i + s, j + s, k + s) := by
    simp only [frobeniusTripleDisc_def]
    rw [(Odd.pow (by decide : Odd 3)).neg_pow, add_pow_three_pow, add_pow_three_pow,
      mul_pow, mul_pow, mul_pow, hpow i, hpow j, hpow k]
  exact sqMul_symm (hdisc ▸ sqMul_pow_three_pow (frobeniusTripleDisc a (i, j, k)) (s : ℕ))
private lemma frobeniusTripleDisc_eq_of_finset_eq {m : ℕ} (a : GaloisField 3 m)
    {i₁ j₁ k₁ i₂ j₂ k₂ : Fin m} (hd₂ : i₂ ≠ j₂ ∧ j₂ ≠ k₂ ∧ i₂ ≠ k₂)
    (hset : ({i₁, j₁, k₁} : Finset (Fin m)) = {i₂, j₂, k₂}) :
    frobeniusTripleDisc a (i₁, j₁, k₁) = frobeniusTripleDisc a (i₂, j₂, k₂) := by
  have hmem : ∀ x, x ∈ ({i₂, j₂, k₂} : Finset (Fin m)) ↔ x = i₁ ∨ x = j₁ ∨ x = k₁ := fun x ↦ by
    rw [← hset]; simp
  rcases (hmem i₂).mp (by simp) with rfl | rfl | rfl <;>
    rcases (hmem j₂).mp (by simp) with rfl | rfl | rfl <;>
    rcases (hmem k₂).mp (by simp) with rfl | rfl | rfl
  all_goals first | rfl | exact False.elim (hd₂.1 rfl) | exact False.elim (hd₂.2.1 rfl) |
    exact False.elim (hd₂.2.2 rfl) | (simp only [frobeniusTripleDisc_def]; ring)
private lemma frobeniusTripleDisc_reflect_two_eq {m : ℕ} (hm : m ≠ 0) (hme : Even m)
    {a : GaloisField 3 m} (hinj : Function.Injective (fun i : Fin m ↦ a ^ (3 ^ (i : ℕ))))
    (r : Fin m) : let _ : NeZero m := ⟨hm⟩
    SqMul (frobeniusTripleDisc a (r, r, 0)) (frobeniusTripleDisc a (0, 0, r)) := by
  let _ : NeZero m := ⟨hm⟩
  have ha0 : a ≠ 0 := ne_zero_of_frobenius_inj (by rcases hme with ⟨k, rfl⟩; omega) hinj
  have h3 : (3 : GaloisField 3 m) = 0 := CharP.cast_eq_zero (GaloisField 3 m) 3
  obtain ⟨ι, hι⟩ := (isSquare_neg_one_iff_even hm).mpr hme
  have hι2 : ι ^ 2 = -1 := by rw [sq, ← hι]
  have hι0 : ι ≠ 0 := fun h0 ↦
    one_ne_zero (α := GaloisField 3 m) (neg_eq_zero.mp (hι.trans (by rw [h0, mul_zero])))
  obtain ⟨k, hk⟩ : Odd (3 ^ (r : ℕ)) := Odd.pow (by decide : Odd 3)
  let w : GaloisField 3 m := a ^ k
  have hwa : w ^ 2 * a = a ^ (3 ^ (r : ℕ)) := by
    rw [hk, pow_add, pow_one, ← pow_mul, mul_comm 2 k, pow_mul]
  refine ⟨Units.mk0 (ι * w) (mul_ne_zero hι0 (pow_ne_zero k ha0)), ?_⟩
  rw [Units.val_mk0]; simp only [frobeniusTripleDisc_def, Fin.val_zero, pow_zero, pow_one]
  calc -(a ^ (3 ^ (r : ℕ)) * a ^ (3 ^ (r : ℕ)) + a ^ (3 ^ (r : ℕ)) * a + a ^ (3 ^ (r : ℕ)) * a)
      = a * a ^ (3 ^ (r : ℕ)) - (a ^ (3 ^ (r : ℕ))) ^ 2 -
          (3 : GaloisField 3 m) * (a * a ^ (3 ^ (r : ℕ))) := by ring
    _ = (-1 : GaloisField 3 m) * w ^ 2 * (a * (w ^ 2 * a) - a ^ 2) := by rw [h3, ← hwa]; ring
    _ = ι ^ 2 * w ^ 2 * (a * a ^ (3 ^ (r : ℕ)) - a ^ 2 -
          (3 : GaloisField 3 m) * (a * a ^ (3 ^ (r : ℕ)))) := by rw [← hι2, hwa, h3]; ring
    _ = (ι * w) ^ 2 * -(a * a + a * a ^ (3 ^ (r : ℕ)) + a * a ^ (3 ^ (r : ℕ))) := by ring
private lemma exists_two_eq_rep {m : ℕ} (hm0 : m ≠ 0) (hme : Even m)
    {i j k : Fin m} (hnd : ¬ (i = j ∧ j = k)) (hnot_dist : ¬ (i ≠ j ∧ j ≠ k ∧ i ≠ k)) :
    let _ : NeZero m := ⟨hm0⟩
    ∃ j₀ ∈ Finset.Icc 1 (m / 2),
      ∀ a : GaloisField 3 m, Function.Injective (fun u : Fin m ↦ a ^ (3 ^ (u : ℕ))) →
        SqMul (frobeniusTripleDisc a (i, j, k))
          (frobeniusTripleDisc a (0, 0, ⟨j₀ % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)⟩)) := by
  let _ : NeZero m := ⟨hm0⟩
  have hex2 : ∃ x y : Fin m, x ≠ y ∧ ∀ a : GaloisField 3 m,
      frobeniusTripleDisc a (i, j, k) = frobeniusTripleDisc a (x, x, y) := by
    by_cases hij : i = j
    · subst hij; exact ⟨i, k, fun hik ↦ hnd ⟨rfl, hik⟩, fun _ ↦ rfl⟩
    · by_cases hjk : j = k
      · subst hjk; exact ⟨j, i, Ne.symm hij, fun _ ↦ by simp only [frobeniusTripleDisc_def]; ring⟩
      · obtain rfl : i = k := by tauto
        exact ⟨i, j, hij, fun _ ↦ by simp only [frobeniusTripleDisc_def]; ring⟩
  rcases hex2 with ⟨x, y, hxy, hperm2⟩; let d : Fin m := y - x
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hd_pos : 1 ≤ (d : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hd0 (Fin.ext h))
  have hs1 : ∀ a, SqMul (frobeniusTripleDisc a (x, x, y)) (frobeniusTripleDisc a (0, 0, d)) :=
    fun a ↦ by
      have hs := frobeniusTripleDisc_shift a x x y (-x)
      rwa [add_neg_cancel, ← sub_eq_add_neg] at hs
  by_cases hd_le : (d : ℕ) ≤ m / 2
  · refine ⟨(d : ℕ), Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, fun a _ ↦ ?_⟩
    rw [hperm2 a, show (⟨(d : ℕ) % m, _⟩ : Fin m) = d from Fin.ext (Nat.mod_eq_of_lt d.isLt)]
    exact hs1 a
  · let d' : Fin m := -d
    have hd'_val : (d' : ℕ) = m - (d : ℕ) := by
      have hd_lt : (d : ℕ) < m := d.isLt; let v : Fin m := ⟨m - (d : ℕ), by omega⟩
      have hsum : d + v = 0 := Fin.ext (by
        rw [Fin.val_add, Fin.val_zero]; dsimp [v]
        rw [show (d : ℕ) + (m - (d : ℕ)) = m by omega, Nat.mod_self])
      exact congrArg Fin.val ((eq_neg_of_add_eq_zero_right hsum).symm : d' = v)
    have hd'_mem : (d' : ℕ) ∈ Finset.Icc 1 (m / 2) := by
      rw [Finset.mem_Icc, hd'_val]; have := d.isLt; rcases hme with ⟨q, rfl⟩; omega
    refine ⟨(d' : ℕ), hd'_mem, fun a hinj ↦ ?_⟩
    rw [hperm2 a, show (⟨(d' : ℕ) % m, _⟩ : Fin m) = d' from Fin.ext (Nat.mod_eq_of_lt d'.isLt)]
    have hs2 : SqMul (frobeniusTripleDisc a (0, 0, d)) (frobeniusTripleDisc a (d', d', 0)) := by
      simpa [d', add_neg_cancel] using frobeniusTripleDisc_shift a 0 0 d d'
    exact sqMul_trans (sqMul_trans (hs1 a) hs2) (frobeniusTripleDisc_reflect_two_eq hm0 hme hinj d')
private def gapPairs (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (m / 3)).biUnion fun u ↦
    (Finset.Icc u (if 3 * u = m then u else m - 2 * u - 1)).image fun v ↦ (u, v)
private lemma mem_gapPairs {m u v : ℕ} :
    (u, v) ∈ gapPairs m ↔ u ∈ Finset.Icc 1 (m / 3) ∧
      v ∈ Finset.Icc u (if 3 * u = m then u else m - 2 * u - 1) := by simp [gapPairs]
private def frobeniusRepFinset (m : ℕ) [NeZero m] : Finset (Fin m × Fin m × Fin m) :=
  let hm_pos := Nat.pos_of_ne_zero (NeZero.ne m)
  (Finset.Icc 1 (m / 2)).image (fun j ↦ (0, 0, ⟨j % m, Nat.mod_lt _ hm_pos⟩)) ∪
    (gapPairs m).image
      (fun p ↦ (0, ⟨p.1 % m, Nat.mod_lt _ hm_pos⟩, ⟨(p.1 + p.2) % m, Nat.mod_lt _ hm_pos⟩))
private lemma card_gapPairs_even {m : ℕ} (hm0 : m ≠ 0) (hme : Even m) :
    m / 2 + (gapPairs m).card = ⌈((m : ℚ) ^ 2 + 2) / 6⌉₊ := by
  have hdisj : ((Finset.Icc 1 (m / 3) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun u ↦ (Finset.Icc u (if 3 * u = m then u else m - 2 * u - 1)).image fun v ↦ (u, v)) := by
    intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro p hp₁ hp₂; rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩; exact hne (congrArg Prod.fst heq).symm
  rw [gapPairs, Finset.card_biUnion hdisj, show
    ∑ u ∈ Finset.Icc 1 (m / 3), ((Finset.Icc u (if 3 * u = m then u else m - 2 * u - 1)).image
      fun v ↦ (u, v)).card = ∑ u ∈ Finset.Icc 1 (m / 3), (if 3 * u = m then 1 else m - 3 * u) from
    Finset.sum_congr rfl fun u hu ↦ by
      rw [Finset.mem_Icc] at hu
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h), Nat.card_Icc]
      split_ifs <;> omega]
  have hsum_arith : ∀ N t : ℕ, 3 * t ≤ N →
      2 * ∑ u ∈ Finset.Icc 1 t, (N - 3 * u) + 3 * t * (t + 1) = 2 * N * t := fun N t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      intro hle; rw [Finset.sum_Icc_succ_top (by omega), mul_add]
      have : 2 * (N - 3 * (t + 1)) + 6 * (t + 1) = 2 * N := by omega
      have := ih (by omega); nlinarith
  have hceil_eq : ∀ N A : ℕ, 6 * A < N ^ 2 + 2 → N ^ 2 + 2 ≤ 6 * (A + 1) →
      A + 1 = ⌈((N : ℚ) ^ 2 + 2) / 6⌉₊ := fun N A hlt hle ↦ by
    symm; rw [Nat.ceil_eq_iff (by positivity), Nat.add_sub_cancel]
    have hlt' : (6 * A : ℚ) < (N : ℚ) ^ 2 + 2 := by exact_mod_cast hlt
    have hle' : (N : ℚ) ^ 2 + 2 ≤ 6 * ((A : ℚ) + 1) := by exact_mod_cast hle
    push_cast; constructor <;> linarith
  rcases hme with ⟨k, rfl⟩; have hk_pos : 0 < k := by omega
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with hr0 | hr1 | hr2
  · obtain ⟨q, rfl⟩ : ∃ q, k = 3 * q := ⟨k / 3, by omega⟩; have hq_pos : 0 < q := by omega
    rw [show 3 * q + 3 * q = 6 * q by ring, show 6 * q / 2 = 3 * q by omega,
      show 6 * q / 3 = (2 * q - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
      show (if 3 * (2 * q - 1 + 1) = 6 * q then 1 else 6 * q - 3 * (2 * q - 1 + 1)) = 1 by
        split_ifs <;> omega,
      show ∑ u ∈ Finset.Icc 1 (2 * q - 1), (if 3 * u = 6 * q then 1 else 6 * q - 3 * u) =
        ∑ u ∈ Finset.Icc 1 (2 * q - 1), (6 * q - 3 * u) from Finset.sum_congr rfl fun u hu ↦ by
          rw [Finset.mem_Icc] at hu; split_ifs <;> omega]
    have h2 := hsum_arith (6 * q) (2 * q - 1) (by omega)
    have hval : 3 * q + (∑ u ∈ Finset.Icc 1 (2 * q - 1), (6 * q - 3 * u) + 1) = 6 * q ^ 2 + 1 := by
      obtain ⟨w, rfl⟩ : ∃ w, q = w + 1 := ⟨q - 1, by omega⟩
      rw [show 2 * (w + 1) - 1 = 2 * w + 1 by omega] at h2 ⊢; nlinarith
    exact hval.trans (hceil_eq (6 * q) (6 * q ^ 2) (by nlinarith) (by nlinarith))
  · obtain ⟨q, rfl⟩ : ∃ q, k = 3 * q + 1 := ⟨k / 3, by omega⟩
    rw [show (3 * q + 1) + (3 * q + 1) = 6 * q + 2 by ring,
      show (6 * q + 2) / 2 = 3 * q + 1 by omega, show (6 * q + 2) / 3 = 2 * q by omega,
      show ∑ u ∈ Finset.Icc 1 (2 * q), (if 3 * u = 6 * q + 2 then 1 else 6 * q + 2 - 3 * u) =
        ∑ u ∈ Finset.Icc 1 (2 * q), (6 * q + 2 - 3 * u) from
        Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> omega]
    have h2 := hsum_arith (6 * q + 2) (2 * q) (by omega)
    exact (show 3 * q + 1 + ∑ u ∈ Finset.Icc 1 (2 * q), (6 * q + 2 - 3 * u) =
        (6 * q ^ 2 + 4 * q) + 1 by nlinarith).trans
      (hceil_eq (6 * q + 2) (6 * q ^ 2 + 4 * q) (by nlinarith) (by nlinarith))
  · obtain ⟨q, rfl⟩ : ∃ q, k = 3 * q + 2 := ⟨k / 3, by omega⟩
    rw [show (3 * q + 2) + (3 * q + 2) = 6 * q + 4 by ring,
      show (6 * q + 4) / 2 = 3 * q + 2 by omega, show (6 * q + 4) / 3 = 2 * q + 1 by omega,
      show ∑ u ∈ Finset.Icc 1 (2 * q + 1), (if 3 * u = 6 * q + 4 then 1 else 6 * q + 4 - 3 * u) =
        ∑ u ∈ Finset.Icc 1 (2 * q + 1), (6 * q + 4 - 3 * u) from
        Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> omega]
    have h2 := hsum_arith (6 * q + 4) (2 * q + 1) (by omega)
    exact (show 3 * q + 2 + ∑ u ∈ Finset.Icc 1 (2 * q + 1), (6 * q + 4 - 3 * u) =
        (6 * q ^ 2 + 8 * q + 2) + 1 by nlinarith).trans
      (hceil_eq (6 * q + 4) (6 * q ^ 2 + 8 * q + 2) (by nlinarith) (by nlinarith))
private lemma mkF_add_eq {m : ℕ} [NeZero m] {d : ℕ} {x y : Fin m} (hd : d < m)
    (hxy : d + (x : ℕ) = (y : ℕ) ∨ d + (x : ℕ) = m + (y : ℕ)) :
    (⟨d % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩ : Fin m) + x = y := by
  apply Fin.ext; rw [Fin.val_add]; dsimp only; rw [Nat.mod_eq_of_lt hd]
  rcases hxy with h | h
  · rw [h, Nat.mod_eq_of_lt y.isLt]
  · rw [h, Nat.add_mod_left, Nat.mod_eq_of_lt y.isLt]
private lemma exists_three_dist_gap_rep {m : ℕ} [NeZero m] {i j k : Fin m}
    (hdist : i ≠ j ∧ j ≠ k ∧ i ≠ k) :
    let hm_pos := Nat.pos_of_ne_zero (NeZero.ne m)
    ∃ p ∈ gapPairs m, ∃ s : Fin m, ({i, j, k} : Finset (Fin m)) =
      {0 + s, ⟨p.1 % m, Nat.mod_lt _ hm_pos⟩ + s,
        ⟨(p.1 + p.2) % m, Nat.mod_lt _ hm_pos⟩ + s} := by
  intro hm_pos
  obtain ⟨a, b, hab_lt, hab_set⟩ :
      ∃ a b : Fin m, (a : ℕ) < (b : ℕ) ∧ ({i, j} : Finset (Fin m)) = {a, b} := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hdist.1) with hlt | hgt
    · exact ⟨i, j, hlt, rfl⟩
    · exact ⟨j, i, hgt, Finset.pair_comm i j⟩
  have hk_not : k ∉ ({a, b} : Finset (Fin m)) := fun hk_ab ↦ by
    rcases Finset.mem_insert.mp (hab_set ▸ hk_ab) with rfl | hkj
    · exact hdist.2.2 rfl
    · exact hdist.2.1 (Finset.mem_singleton.mp hkj).symm
  obtain ⟨x₀, x₁, x₂, hx01, hx12, hset⟩ : ∃ x₀ x₁ x₂ : Fin m,
      (x₀ : ℕ) < (x₁ : ℕ) ∧ (x₁ : ℕ) < (x₂ : ℕ) ∧ ({i, j, k} : Finset (Fin m)) = {x₀, x₁, x₂} := by
    have hset_ijk : ({i, j, k} : Finset (Fin m)) = insert k {a, b} := by
      ext z; rw [← hab_set]; simp [or_left_comm, or_comm]
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne (fun h : k = a ↦ hk_not (by simp [h]))) with
      hka_lt | hka_gt
    · exact ⟨k, a, b, hka_lt, hab_lt, hset_ijk⟩
    · rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne (fun h : k = b ↦ hk_not (by simp [h]))) with
        hkb_lt | hkb_gt
      · exact ⟨a, k, b, hka_gt, hkb_lt, hset_ijk.trans (by ext z; simp [or_left_comm])⟩
      · exact ⟨a, b, k, hab_lt, hkb_gt, hset_ijk.trans (by ext z; simp [or_comm, or_left_comm])⟩
  have hx2_lt : (x₂ : ℕ) < m := x₂.isLt
  have hmem_min : ∀ u v w : ℕ, 1 ≤ u → 1 ≤ v → 1 ≤ w → u + v + w = m →
      m * u + v ≤ m * v + w → m * u + v ≤ m * w + u → (u, v) ∈ gapPairs m := by
    intro u v w hu _ _ _ hle1 hle2
    have huv : u ≤ v := by by_contra h; nlinarith
    have huw : u ≤ w := by by_contra h; nlinarith
    rw [mem_gapPairs, Finset.mem_Icc, Finset.mem_Icc]; refine ⟨⟨hu, by omega⟩, huv, ?_⟩
    split_ifs with h3u
    · omega
    · have : u < w := by
        by_contra h; obtain rfl : u = w := by omega
        have : v = u := by nlinarith
        omega
      omega
  set d₀ := (x₁ : ℕ) - (x₀ : ℕ); set d₁ := (x₂ : ℕ) - (x₁ : ℕ); set d₂ := m + (x₀ : ℕ) - (x₂ : ℕ)
  rcases (by omega :
      m * d₀ + d₁ ≤ m * d₁ + d₂ ∧ m * d₀ + d₁ ≤ m * d₂ + d₀ ∨
      m * d₁ + d₂ ≤ m * d₀ + d₁ ∧ m * d₁ + d₂ ≤ m * d₂ + d₀ ∨
      m * d₂ + d₀ ≤ m * d₀ + d₁ ∧ m * d₂ + d₀ ≤ m * d₁ + d₂) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨(d₀, d₁), hmem_min d₀ d₁ d₂ (by omega) (by omega) (by omega) (by omega) h1 h2,
      x₀, hset.trans ?_⟩
    rw [zero_add, mkF_add_eq (by omega) (Or.inl (by omega) : d₀ + (x₀ : ℕ) = (x₁ : ℕ) ∨ _),
      mkF_add_eq (by omega) (Or.inl (by omega) : d₀ + d₁ + (x₀ : ℕ) = (x₂ : ℕ) ∨ _)]
  · refine ⟨(d₁, d₂), hmem_min d₁ d₂ d₀ (by omega) (by omega) (by omega) (by omega) h2 h1,
      x₁, hset.trans ?_⟩
    rw [zero_add, mkF_add_eq (by omega) (Or.inl (by omega) : d₁ + (x₁ : ℕ) = (x₂ : ℕ) ∨ _),
      mkF_add_eq (by omega) (Or.inr (by omega) : d₁ + d₂ + (x₁ : ℕ) = _ ∨ _ + _ = m + (x₀ : ℕ))]
    ext z; simp [or_comm, or_left_comm]
  · refine ⟨(d₂, d₀), hmem_min d₂ d₀ d₁ (by omega) (by omega) (by omega) (by omega) h1 h2,
      x₂, hset.trans ?_⟩
    rw [zero_add, mkF_add_eq (by omega) (Or.inr (by omega) : d₂ + (x₂ : ℕ) = _ ∨ _ = m + (x₀ : ℕ)),
      mkF_add_eq (by omega) (Or.inr (by omega) : d₂ + d₀ + (x₂ : ℕ) = _ ∨ _ = m + (x₁ : ℕ))]
    ext z; simp [or_comm, or_left_comm]
private lemma frobeniusRepFinset_spec {m : ℕ} [NeZero m] (hme : Even m) :
    frobeniusRepFinset m ⊆ nonDiagTriples m ∧
      (frobeniusRepFinset m).card = ⌈((m : ℚ) ^ 2 + 2) / 6⌉₊ ∧
      ∀ t ∈ nonDiagTriples m, ∃ r ∈ frobeniusRepFinset m,
        ∀ a : GaloisField 3 m, Function.Injective (fun i : Fin m ↦ a ^ (3 ^ (i : ℕ))) →
          ∃ u : (GaloisField 3 m)ˣ,
            frobeniusTripleDisc a t = (u : GaloisField 3 m) ^ 2 * frobeniusTripleDisc a r := by
  have hm0 : m ≠ 0 := NeZero.ne m; have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm2 : 2 ≤ m := by rcases hme with ⟨k, rfl⟩; omega
  let mkF : ℕ → Fin m := fun n ↦ ⟨n % m, Nat.mod_lt _ hm_pos⟩
  let mkTwo : ℕ → Fin m × Fin m × Fin m := fun j ↦ (0, 0, mkF j)
  let mkThree : ℕ × ℕ → Fin m × Fin m × Fin m := fun p ↦ (0, mkF p.1, mkF (p.1 + p.2))
  let R₂ := (Finset.Icc 1 (m / 2)).image mkTwo; let R₃ := (gapPairs m).image mkThree
  have hgap_bounds : ∀ {p : ℕ × ℕ}, p ∈ gapPairs m → 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 < m := by
    rintro ⟨u, v⟩ hp; rw [mem_gapPairs, Finset.mem_Icc, Finset.mem_Icc] at hp
    split_ifs at hp <;> omega
  have hR₂_card : R₂.card = m / 2 := by
    rw [Finset.card_image_of_injOn, Nat.card_Icc]; · omega
    intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
    have hv : j₁ % m = j₂ % m := congrArg (fun t ↦ (t.2.2 : ℕ)) heq
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
  have hR₃_card : R₃.card = (gapPairs m).card :=
    Finset.card_image_of_injOn fun p₁ h₁ p₂ h₂ heq ↦ by
      rw [Finset.mem_coe] at h₁ h₂
      obtain ⟨_, _, lt₁⟩ := hgap_bounds h₁; obtain ⟨_, _, lt₂⟩ := hgap_bounds h₂
      have hu : p₁.1 % m = p₂.1 % m := congrArg (fun t ↦ (t.2.1 : ℕ)) heq
      have huv : (p₁.1 + p₁.2) % m = (p₂.1 + p₂.2) % m := congrArg (fun t ↦ (t.2.2 : ℕ)) heq
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hu
      rw [Nat.mod_eq_of_lt lt₁, Nat.mod_eq_of_lt lt₂] at huv; exact Prod.ext hu (by omega)
  have hR₂_sub : R₂ ⊆ nonDiagTriples m := fun _ ht ↦ by
    rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩; rw [Finset.mem_Icc] at hj
    rw [mem_nonDiagTriples]; rintro ⟨_, h0j⟩
    have hv : 0 = j % m := congrArg Fin.val h0j; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hR₃_dist : ∀ {p : ℕ × ℕ}, p ∈ gapPairs m →
      (0 : Fin m) ≠ mkF p.1 ∧ mkF p.1 ≠ mkF (p.1 + p.2) ∧ (0 : Fin m) ≠ mkF (p.1 + p.2) := by
    intro p hp; obtain ⟨_, _, hlt⟩ := hgap_bounds hp; refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have hv := congrArg Fin.val h; dsimp [mkF] at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have hv := congrArg Fin.val h; dsimp [mkF] at hv
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt] at hv; omega
    · have hv := congrArg Fin.val h; dsimp [mkF] at hv; rw [Nat.mod_eq_of_lt hlt] at hv; omega
  have hR₃_sub : R₃ ⊆ nonDiagTriples m := fun _ ht ↦ by
    rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
    exact mem_nonDiagTriples.mpr fun h ↦ (hR₃_dist hp).1 h.1
  have hdisj : Disjoint R₂ R₃ := Finset.disjoint_left.mpr fun _ ht₂ ht₃ ↦ by
    rcases Finset.mem_image.mp ht₂ with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp ht₃ with ⟨p, hp, heq⟩
    exact (hR₃_dist hp).1 (congrArg (Prod.fst ∘ Prod.snd) heq).symm
  have hR_card : (R₂ ∪ R₃).card = ⌈((m : ℚ) ^ 2 + 2) / 6⌉₊ := by
    rw [Finset.card_union_of_disjoint hdisj, hR₂_card, hR₃_card]; exact card_gapPairs_even hm0 hme
  have hR_def : frobeniusRepFinset m = R₂ ∪ R₃ := rfl
  rw [hR_def]; refine ⟨Finset.union_subset hR₂_sub hR₃_sub, hR_card, ?_⟩
  rintro ⟨i, j, k⟩ ht; have hnd : ¬ (i = j ∧ j = k) := mem_nonDiagTriples.mp ht
  by_cases hdist : i ≠ j ∧ j ≠ k ∧ i ≠ k
  · rcases exists_three_dist_gap_rep hdist with ⟨p, hp, s, hset⟩; have hd_r := hR₃_dist hp
    have hd_rs : (0 : Fin m) + s ≠ mkF p.1 + s ∧ mkF p.1 + s ≠ mkF (p.1 + p.2) + s ∧
        (0 : Fin m) + s ≠ mkF (p.1 + p.2) + s :=
      ⟨fun h ↦ hd_r.1 (add_right_cancel h), fun h ↦ hd_r.2.1 (add_right_cancel h),
        fun h ↦ hd_r.2.2 (add_right_cancel h)⟩
    refine ⟨mkThree p, Finset.mem_union_right _ (Finset.mem_image_of_mem mkThree hp), ?_⟩
    intro a _; rw [frobeniusTripleDisc_eq_of_finset_eq a hd_rs hset]
    exact sqMul_symm (frobeniusTripleDisc_shift a 0 (mkF p.1) (mkF (p.1 + p.2)) s)
  · rcases exists_two_eq_rep hm0 hme hnd hdist with ⟨j₀, hj₀, hsq2⟩
    exact ⟨mkTwo j₀, Finset.mem_union_left _ (Finset.mem_image_of_mem mkTwo hj₀), hsq2⟩
/-- For even `m`, there exists `R ⊆ nonDiagTriples m` of cardinality at most
`⌈((m : ℚ) ^ 2 + 2) / 6⌉₊` (with equality when `m ≠ 0`) such that every `t ∈ nonDiagTriples m`
differs from a uniform representative `r ∈ R` by a nonzero square factor in `GaloisField 3 m` for
every `a` with distinct Frobenius conjugates. -/
theorem exists_repFinset_frobeniusTripleDisc {m : ℕ} (hme : Even m) :
    ∃ R : Finset (Fin m × Fin m × Fin m),
      R ⊆ nonDiagTriples m ∧ R.card ≤ ⌈((m : ℚ) ^ 2 + 2) / 6⌉₊ ∧
      (m ≠ 0 → R.card = ⌈((m : ℚ) ^ 2 + 2) / 6⌉₊) ∧
      ∀ t ∈ nonDiagTriples m, ∃ r ∈ R,
        ∀ a : GaloisField 3 m, Function.Injective (fun i : Fin m ↦ a ^ (3 ^ (i : ℕ))) →
          ∃ u : (GaloisField 3 m)ˣ,
            frobeniusTripleDisc a t = (u : GaloisField 3 m) ^ 2 * frobeniusTripleDisc a r := by
  by_cases hm0 : m = 0
  · subst hm0; exact ⟨∅, Finset.empty_subset _, Nat.zero_le _, fun h ↦ False.elim (h rfl),
      fun t _ ↦ Fin.elim0 t.1⟩
  · let _ : NeZero m := ⟨hm0⟩
    rcases frobeniusRepFinset_spec hme with ⟨hsub, hcard, hrep⟩
    exact ⟨frobeniusRepFinset m, hsub, hcard.le, fun _ ↦ hcard, hrep⟩
/-- `ZMod 2`-indicator vector of `¬ IsSquare (frobeniusTripleDisc a t)` across all
`a : GaloisField 3 m` with `m` distinct Frobenius conjugates. -/
noncomputable def frobeniusConditionVec (m : ℕ) (t : Fin m × Fin m × Fin m) :
    {a : GaloisField 3 m // Function.Injective (fun i : Fin m ↦ a ^ (3 ^ (i : ℕ)))} → ZMod 2 :=
  fun a ↦ @ite _ (IsSquare (frobeniusTripleDisc a.1 t)) (Classical.propDecidable _) 0 1
theorem frobeniusConditionVec_def (m : ℕ) (t : Fin m × Fin m × Fin m) :
    frobeniusConditionVec m t =
      fun a ↦ @ite _ (IsSquare (frobeniusTripleDisc a.1 t)) (Classical.propDecidable _) 0 1 := rfl
@[simp] theorem frobeniusConditionVec_of_isSquare {m : ℕ} {t : Fin m × Fin m × Fin m}
    {a : {a : GaloisField 3 m // Function.Injective (fun i : Fin m ↦ a ^ (3 ^ (i : ℕ)))}}
    (h : IsSquare (frobeniusTripleDisc a.1 t)) :
    frobeniusConditionVec m t a = 0 := by simp [frobeniusConditionVec_def, h]
@[simp] theorem frobeniusConditionVec_of_not_isSquare {m : ℕ} {t : Fin m × Fin m × Fin m}
    {a : {a : GaloisField 3 m // Function.Injective (fun i : Fin m ↦ a ^ (3 ^ (i : ℕ)))}}
    (h : ¬ IsSquare (frobeniusTripleDisc a.1 t)) :
    frobeniusConditionVec m t a = 1 := by simp [frobeniusConditionVec_def, h]
@[simp, grind =] theorem frobeniusConditionVec_eq_zero_iff {m : ℕ} {t : Fin m × Fin m × Fin m}
    {a : {a : GaloisField 3 m // Function.Injective (fun i : Fin m ↦ a ^ (3 ^ (i : ℕ)))}} :
    frobeniusConditionVec m t a = 0 ↔ IsSquare (frobeniusTripleDisc a.1 t) := by
  by_cases h : IsSquare (frobeniusTripleDisc a.1 t) <;> simp [h]
@[simp, grind =] theorem frobeniusConditionVec_eq_one_iff {m : ℕ} {t : Fin m × Fin m × Fin m}
    {a : {a : GaloisField 3 m // Function.Injective (fun i : Fin m ↦ a ^ (3 ^ (i : ℕ)))}} :
    frobeniusConditionVec m t a = 1 ↔ ¬ IsSquare (frobeniusTripleDisc a.1 t) := by
  by_cases h : IsSquare (frobeniusTripleDisc a.1 t) <;> simp [h]
private lemma finite_frobeniusConditionVec_set (m : ℕ) :
    {frobeniusConditionVec m t | t ∈ nonDiagTriples m}.Finite :=
  ((nonDiagTriples m).finite_toSet.image (frobeniusConditionVec m)).subset
    (by rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩)
/-- For even `m`, the set of quadratic condition vectors `frobeniusConditionVec m t` across all
`t ∈ nonDiagTriples m` has cardinality at most `⌈((m : ℚ) ^ 2 + 2) / 6⌉₊`. -/
theorem ncard_frobeniusConditionVec_le {m : ℕ} (hme : Even m) :
    ({frobeniusConditionVec m t | t ∈ nonDiagTriples m}).ncard ≤ ⌈((m : ℚ) ^ 2 + 2) / 6⌉₊ := by
  classical
  obtain ⟨R, _, hR_le, _, hrep⟩ := exists_repFinset_frobeniusTripleDisc hme
  have hsub : {frobeniusConditionVec m t | t ∈ nonDiagTriples m} ⊆
      ((R.image (frobeniusConditionVec m) : Finset _) : Set _) := by
    rintro _ ⟨t, ht, rfl⟩; rcases hrep t ht with ⟨r, hr, hu⟩
    rw [Finset.mem_coe, Finset.mem_image]; refine ⟨r, hr, funext fun a ↦ ?_⟩
    have hsq := isSquare_iff_of_sqMul (hu a.1 a.2)
    by_cases hs : IsSquare (frobeniusTripleDisc a.1 r)
    · rw [frobeniusConditionVec_of_isSquare hs, frobeniusConditionVec_of_isSquare (hsq.mpr hs)]
    · rw [frobeniusConditionVec_of_not_isSquare hs,
        frobeniusConditionVec_of_not_isSquare (hsq.not.mpr hs)]
  exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
    ((Set.ncard_coe_finset _).le.trans (Finset.card_image_le.trans hR_le))
/-- For even `m`, the `ZMod 2`-span of all non-diagonal Frobenius discriminant condition vectors
has `Module.finrank` at most `⌈((m : ℚ) ^ 2 + 2) / 6⌉₊`. -/
theorem finrank_frobeniusConditionSpan_le {m : ℕ} (hme : Even m) :
    Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) {frobeniusConditionVec m t | t ∈ nonDiagTriples m}) ≤
      ⌈((m : ℚ) ^ 2 + 2) / 6⌉₊ :=
  (finrank_span_le_ncard _ (finite_frobeniusConditionVec_set m)).trans
    (ncard_frobeniusConditionVec_le hme)
/-- If `a : GaloisField 3 m` (`Even m`) has `m` distinct Frobenius conjugates and `R` is a
representative finset of non-diagonal triples whose Frobenius discriminants are non-squares at `a`,
then `Set.puncturedParabolaUnion (frobeniusOrbit a)` is a capset. -/
theorem isCapset_puncturedParabolaUnion_frobeniusOrbit_of_forall_rep {m : ℕ} (hme : Even m)
    {a : GaloisField 3 m} (hinj : Function.Injective (fun i : Fin m ↦ a ^ (3 ^ (i : ℕ))))
    {R : Finset (Fin m × Fin m × Fin m)}
    (hrep : ∀ t ∈ nonDiagTriples m, ∃ r ∈ R, ∃ u : (GaloisField 3 m)ˣ,
      frobeniusTripleDisc a t = (u : GaloisField 3 m) ^ 2 * frobeniusTripleDisc a r)
    (hnsq : ∀ r ∈ R, ¬ IsSquare (frobeniusTripleDisc a r)) :
    Set.IsCapset (Set.puncturedParabolaUnion (frobeniusOrbit a)) := by
  have h0_notMem : (0 : GaloisField 3 m) ∉ frobeniusOrbit a := by
    rintro ⟨i, hi⟩; by_cases hm0 : m = 0
    · subst hm0; exact Fin.elim0 i
    · exact ne_zero_of_frobenius_inj (by rcases hme with ⟨k, rfl⟩; omega) hinj
        (eq_zero_of_pow_eq_zero hi)
  refine Set.isCapset_puncturedParabolaUnion_of_forall_not_isSquare h0_notMem ?_
  rintro c₁ ⟨i, rfl⟩ c₂ ⟨j, rfl⟩ c₃ ⟨k, rfl⟩ hnot_diag
  have ht : (i, j, k) ∈ nonDiagTriples m := mem_nonDiagTriples.mpr fun ⟨hij, hjk⟩ ↦ by
    dsimp only at hij hjk; exact hnot_diag ⟨by rw [hij], by rw [hjk]⟩
  rcases hrep (i, j, k) ht with ⟨r, hr, u, hu⟩
  exact (isSquare_iff_of_sqMul ⟨u, hu⟩).not.mpr (hnsq r hr)

/-! ### 5. Multi-Orbit Unions and Concrete Verifications & Optimality for `m = 2` and `m = 4` -/
/-- Pairwise disjoint size-`m` Frobenius orbits indexed by `A` have union of size `A.ncard * m`. -/
theorem ncard_biUnion_frobeniusOrbit {m : ℕ} {A : Set (GaloisField 3 m)}
    (hinj : ∀ a ∈ A, Function.Injective (fun j : Fin m ↦ a ^ (3 ^ (j : ℕ))))
    (hdisj : A.PairwiseDisjoint frobeniusOrbit) :
    (⋃ a ∈ A, frobeniusOrbit a).ncard = A.ncard * m := by
  let φ : GaloisField 3 m × Fin m → GaloisField 3 m := fun q ↦ q.1 ^ (3 ^ (q.2 : ℕ))
  have himg : φ '' (A ×ˢ (Set.univ : Set (Fin m))) = ⋃ a ∈ A, frobeniusOrbit a := by
    ext x; simp [φ, frobeniusOrbit_def]
  have hinj_φ : Set.InjOn φ (A ×ˢ (Set.univ : Set (Fin m))) := by
    rintro ⟨a₁, j₁⟩ ⟨ha₁, _⟩ ⟨a₂, j₂⟩ ⟨ha₂, _⟩ heq; dsimp only [φ] at heq
    have ha_eq : a₁ = a₂ := by
      by_contra hne; exact Set.disjoint_left.mp (hdisj ha₁ ha₂ hne) ⟨j₁, rfl⟩ ⟨j₂, heq.symm⟩
    subst ha_eq; exact Prod.ext rfl (hinj a₁ ha₁ heq)
  rw [← himg, hinj_φ.ncard_image, Set.ncard_prod, Set.ncard_univ, Nat.card_fin]
/-- For `m ≠ 0` and representatives `A` of pairwise disjoint size-`m` Frobenius orbits,
`Set.puncturedParabolaUnion (⋃ a ∈ A, frobeniusOrbit a)` has cardinality
`A.ncard * m * (3 ^ m - 1)`. -/
theorem ncard_puncturedParabolaUnion_biUnion_frobeniusOrbit {m : ℕ} (hm : m ≠ 0)
    {A : Set (GaloisField 3 m)}
    (hinj : ∀ a ∈ A, Function.Injective (fun j : Fin m ↦ a ^ (3 ^ (j : ℕ))))
    (hdisj : A.PairwiseDisjoint frobeniusOrbit) :
    (Set.puncturedParabolaUnion (⋃ a ∈ A, frobeniusOrbit a)).ncard =
      A.ncard * m * (3 ^ m - 1) := by
  rw [ncard_puncturedParabolaUnion hm, ncard_biUnion_frobeniusOrbit hinj hdisj]
private lemma m_two_witness_props {ι : GaloisField 3 2} (hι : -1 = ι * ι) :
    let a : GaloisField 3 2 := 1 - ι
    Function.Injective (fun j : Fin 2 ↦ a ^ (3 ^ (j : ℕ))) ∧
      ¬ IsSquare (frobeniusTripleDisc a (0, 0, 1)) ∧
      Set.IsCapset (Set.puncturedParabolaUnion (frobeniusOrbit a)) ∧
      Set.IsCapset (Set.parabolaUnion (frobeniusOrbit a)) := by
  intro a; let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  have h3 : (3 : GaloisField 3 2) = 0 := CharP.cast_eq_zero (GaloisField 3 2) 3
  have hchar2 : ringChar (GaloisField 3 2) ≠ 2 := by rw [ringChar.eq (GaloisField 3 2) 3]; decide
  have hcard : Fintype.card (GaloisField 3 2) = 9 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 3 2 (by decide))
  have hι2 : ι ^ 2 = -1 := by rw [sq, ← hι]
  have hι0 : ι ≠ 0 := fun h0 ↦
    one_ne_zero (α := GaloisField 3 2) (neg_eq_zero.mp (hι.trans (by rw [h0, mul_zero])))
  have ha2 : a ^ 2 = ι := by
    calc (1 - ι) ^ 2 = (1 + ι ^ 2) - (3 : GaloisField 3 2) * ι + ι := by ring
      _ = ι := by rw [hι2, h3]; ring
  have ha3 : a ^ 3 = 1 + ι := by
    rw [show a ^ 3 = a ^ 2 * a by ring, ha2]; dsimp [a]; linear_combination -hι2
  have ha4 : a ^ 4 = -1 := by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha2, hι2]
  have ha_ne_a3 : a ^ 1 ≠ a ^ 3 := fun heq ↦ hι0 <| by
    rw [pow_one, ha3] at heq; calc ι = (3 : GaloisField 3 2) * ι - ((1 + ι) - (1 - ι)) := by ring
      _ = 0 := by rw [h3, zero_mul, ← heq]; ring
  have hinj : Function.Injective (fun j : Fin 2 ↦ a ^ (3 ^ (j : ℕ))) := fun j₁ j₂ heq ↦ by
    fin_cases j₁ <;> fin_cases j₂
    exacts [rfl, False.elim (ha_ne_a3 heq), False.elim (ha_ne_a3 heq.symm), rfl]
  have hd_eq : frobeniusTripleDisc a (0, 0, 1) = -1 - ι := by
    simp only [frobeniusTripleDisc_def, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    calc -(a * a + a * a ^ 3 + a * a ^ 3) = -a ^ 2 + a ^ 4 - (3 : GaloisField 3 2) * a ^ 4 := by
          ring
      _ = -1 - ι := by rw [ha2, ha4, h3]; ring
  have hnsq_neg1_sub : ¬ IsSquare (-1 - ι) := by
    have hpow4 : (-1 - ι) ^ 4 = -1 := by
      have hsq : (-1 - ι) ^ 2 = -ι := by
        calc (-1 - ι) ^ 2 = (1 + ι ^ 2) + (3 : GaloisField 3 2) * ι - ι := by ring
          _ = -ι := by rw [hι2, h3]; ring
      rw [show (-1 - ι) ^ 4 = ((-1 - ι) ^ 2) ^ 2 by ring, hsq, neg_sq, hι2]
    have hne0 : -1 - ι ≠ 0 := fun h0 ↦
      one_ne_zero (α := GaloisField 3 2) (neg_eq_zero.mp (hpow4.symm.trans (by rw [h0]; ring)))
    rw [FiniteField.isSquare_iff hchar2 hne0, hcard]; change (-1 - ι) ^ 4 ≠ 1
    rw [hpow4]; exact Ring.neg_one_ne_one_of_char_ne_two hchar2
  have hnsq001 : ¬ IsSquare (frobeniusTripleDisc a (0, 0, 1)) := hd_eq ▸ hnsq_neg1_sub
  have hcap_punc : Set.IsCapset (Set.puncturedParabolaUnion (frobeniusOrbit a)) := by
    have hrep2 := (frobeniusRepFinset_spec (m := 2) ⟨1, rfl⟩).2.2
    have hR2 : frobeniusRepFinset 2 = {(0, 0, 1)} := by decide
    refine isCapset_puncturedParabolaUnion_frobeniusOrbit_of_forall_rep
      (R := frobeniusRepFinset 2) ⟨1, rfl⟩ hinj
      (fun t ht ↦ let ⟨r, hr, hu⟩ := hrep2 t ht; ⟨r, hr, hu a hinj⟩) ?_
    rw [hR2]; simp [hnsq001]
  have horb_eq : frobeniusOrbit a = {1 - ι, 1 + ι} := by
    ext x; simp only [mem_frobeniusOrbit, Fin.exists_fin_two, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, ha3, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
  have hcap_unpunc : Set.IsCapset (Set.parabolaUnion (frobeniusOrbit a)) := by
    rw [Set.isCapset_parabolaUnion_iff ⟨a, mem_frobeniusOrbit.mpr ⟨0, by simp⟩⟩]
    refine ⟨hcap_punc, ?_⟩; rw [horb_eq]
    have h1_ne : (-1 : GaloisField 3 2) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have ha_ne0 : 1 - ι ≠ 0 := fun h0 ↦ h1_ne (ha4.symm.trans (by dsimp [a]; rw [h0]; ring))
    have ha3_ne0 : 1 + ι ≠ 0 := fun h0 ↦
      hnsq_neg1_sub ((by linear_combination -h0 : -1 - ι = 0) ▸ IsSquare.zero)
    have h2z : ∀ {u : GaloisField 3 2}, u + u = 0 → u = 0 := fun {u} h ↦ by
      calc u = (3 : GaloisField 3 2) * u - (u + u) := by ring
        _ = 0 := by rw [h3, zero_mul, h, sub_self]
    have hopp : (1 - ι) + (1 + ι) ≠ 0 := fun h ↦ h1_ne <| by
      calc (-1 : GaloisField 3 2) = ((1 - ι) + (1 + ι)) - (3 : GaloisField 3 2) := by ring
        _ = 0 := by rw [h, h3, sub_self]
    rintro c₁ (rfl | rfl) c₂ (rfl | rfl) hsum
    exacts [ha_ne0 (h2z hsum), hopp hsum, hopp (add_comm (1 - ι) (1 + ι) ▸ hsum),
      ha3_ne0 (h2z hsum)]
  exact ⟨hinj, hnsq001, hcap_punc, hcap_unpunc⟩
/-- Concrete `m = 2` Frobenius-orbit capset verification: there exists `a : GaloisField 3 2` with
distinct conjugates `a ≠ a ^ 3` yielding a punctured capset of size `16` (and cap set of size `16`
in `Fin (2 * 2) → ZMod 3`) and an unpunctured capset of size `17`. -/
theorem exists_frobeniusOrbit_capset_two :
    ∃ a : GaloisField 3 2, Function.Injective (fun j : Fin 2 ↦ a ^ (3 ^ (j : ℕ))) ∧
      Set.IsCapset (Set.puncturedParabolaUnion (frobeniusOrbit a)) ∧
      (Set.puncturedParabolaUnion (frobeniusOrbit a)).ncard = 16 ∧
      (prodToFinset (by decide : (2 : ℕ) ≠ 0)
        (Set.puncturedParabolaUnion (frobeniusOrbit a))).IsCapSet ∧
      (prodToFinset (by decide : (2 : ℕ) ≠ 0)
        (Set.puncturedParabolaUnion (frobeniusOrbit a))).card = 16 ∧
      Set.IsCapset (Set.parabolaUnion (frobeniusOrbit a)) ∧
      (Set.parabolaUnion (frobeniusOrbit a)).ncard = 17 := by
  obtain ⟨ι, hι⟩ := (isSquare_neg_one_iff_even (m := 2) (by decide)).mpr ⟨1, rfl⟩
  rcases m_two_witness_props hι with ⟨hinj, _, hpunc, hunpunc⟩
  have hc2 : (frobeniusOrbit (1 - ι)).ncard = 2 := ncard_frobeniusOrbit_of_injective hinj
  have hc16 : (Set.puncturedParabolaUnion (frobeniusOrbit (1 - ι))).ncard = 16 := by
    rw [ncard_puncturedParabolaUnion (by decide), hc2]; decide
  have hne : (frobeniusOrbit (1 - ι)).Nonempty := ⟨1 - ι, mem_frobeniusOrbit.mpr ⟨0, by simp⟩⟩
  have hc17 : (Set.parabolaUnion (frobeniusOrbit (1 - ι))).ncard = 17 := by
    rw [ncard_parabolaUnion (by decide) hne, hc2]; decide
  exact ⟨1 - ι, hinj, hpunc, hc16, (isCapSet_prodToFinset_iff (by decide) _).mpr hpunc,
    (card_prodToFinset (by decide) _).trans hc16, hunpunc, hc17⟩
/-- Tightness of the Frobenius condition bound at `m = 2`: the `ZMod 2`-span of all non-diagonal
Frobenius discriminant condition vectors has dimension `1` (`= ⌈((2 : ℚ) ^ 2 + 2) / 6⌉₊`). -/
theorem finrank_frobeniusConditionSpan_two :
    Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) {frobeniusConditionVec 2 t | t ∈ nonDiagTriples 2}) = 1 := by
  have hle : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) {frobeniusConditionVec 2 t | t ∈ nonDiagTriples 2}) ≤ 1 := by
    have hceil : ⌈((2 : ℚ) ^ 2 + 2) / 6⌉₊ = 1 := by rw [Nat.ceil_eq_iff (by decide)]; norm_num
    exact (finrank_frobeniusConditionSpan_le ⟨1, rfl⟩).trans_eq hceil
  obtain ⟨ι, hι⟩ := (isSquare_neg_one_iff_even (m := 2) (by decide)).mpr ⟨1, rfl⟩
  rcases m_two_witness_props hι with ⟨hinj, hnsq, _, _⟩
  have hv₀_val : frobeniusConditionVec 2 (0, 0, 1) ⟨1 - ι, hinj⟩ = 1 :=
    frobeniusConditionVec_of_not_isSquare hnsq
  have hv₀_ne : frobeniusConditionVec 2 (0, 0, 1) ≠ 0 := fun h0 ↦
    one_ne_zero (hv₀_val.symm.trans (congrFun h0 ⟨1 - ι, hinj⟩))
  have hv₀_mem : frobeniusConditionVec 2 (0, 0, 1) ∈
      {frobeniusConditionVec 2 t | t ∈ nonDiagTriples 2} :=
    ⟨(0, 0, 1), mem_nonDiagTriples.mpr (by decide), Eq.refl _⟩
  have hspan_le : Submodule.span (ZMod 2) {frobeniusConditionVec 2 (0, 0, 1)} ≤
      Submodule.span (ZMod 2) {frobeniusConditionVec 2 t | t ∈ nonDiagTriples 2} :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span hv₀_mem)
  have hfin : Module.Finite (ZMod 2)
      (Submodule.span (ZMod 2) {frobeniusConditionVec 2 t | t ∈ nonDiagTriples 2}) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (finite_frobeniusConditionVec_set 2))
  refine le_antisymm hle ?_
  rw [← finrank_span_singleton (K := ZMod 2) hv₀_ne]; exact Submodule.finrank_mono hspan_le
private lemma isSquare_mul_of_isCapset_even {m : ℕ} (hm0 : m ≠ 0) (hme : Even m)
    {S : Set (GaloisField 3 m)} (hcap : Set.IsCapset (Set.puncturedParabolaUnion S))
    {u v : GaloisField 3 m} (hu : u ∈ S) (hv : v ∈ S)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v) (huv_sum : u + v ≠ 0) : IsSquare (u * v) := by
  simpa only [neg_one_mul, neg_neg] using
    ((isSquare_neg_one_iff_even hm0).mpr hme).mul
      (isSquare_neg_mul_of_isCapset hcap hu hv hu0 hv0 huv huv_sum)
/-- Exhaustive optimality for punctured parabola unions at `m = 2`: every
`S : Set (GaloisField 3 2)` whose punctured parabola union is a capset satisfies `S.ncard ≤ 2` and
`(Set.puncturedParabolaUnion S).ncard ≤ 16`. -/
theorem ncard_le_two_and_sixteen_of_isCapset_puncturedParabolaUnion
    {S : Set (GaloisField 3 2)} (hcap : Set.IsCapset (Set.puncturedParabolaUnion S)) :
    S.ncard ≤ 2 ∧ (Set.puncturedParabolaUnion S).ncard ≤ 16 := by
  classical
  let K := GaloisField 3 2
  have hle2 : S.ncard ≤ 2 := by
    by_contra hlt
    obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_card_eq (s := S) (n := 3) (by omega)
    rcases Set.ncard_eq_three.mp hTcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hTcap := hcap.mono (Set.puncturedParabolaUnion_mono hTS)
    have h0 : (0 : K) ∉ ({a, b, c} : Set K) := fun h0_mem ↦
      not_isCapset_puncturedParabolaUnion_of_zero_mem (by decide) h0_mem hTcap
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h0
    rcases h0 with ⟨ha0, hb0, hc0⟩
    have ha0' : a ≠ 0 := Ne.symm ha0; have hb0' : b ≠ 0 := Ne.symm hb0
    have hc0' : c ≠ 0 := Ne.symm hc0
    rcases triple_add_ne_zero_of_isCapset ha0' hb0' hab hbc hac hTcap with ⟨hab_s, hac_s, hbc_s⟩
    have hsq_ab := isSquare_mul_of_isCapset_even (by decide) ⟨1, rfl⟩ hTcap
      (Or.inl rfl) (Or.inr (Or.inl rfl)) ha0' hb0' hab hab_s
    have hsq_ac := isSquare_mul_of_isCapset_even (by decide) ⟨1, rfl⟩ hTcap
      (Or.inl rfl) (Or.inr (Or.inr rfl)) ha0' hc0' hac hac_s
    have hpow8 : ∀ {u : K}, u ≠ 0 → u ^ 8 = 1 := fun {u} hu0 ↦ mul_right_cancel₀ hu0 <| by
      rw [← pow_succ, show (8 : ℕ) + 1 = 3 ^ 2 by rfl, pow_three_pow_self (by decide), one_mul]
    have hpow4_eq : ∀ {u : K}, u ≠ 0 → IsSquare (a * u) → u ^ 4 = a ^ 4 := fun {u} hu0 ⟨r, hr⟩ ↦ by
      have hr0 : r ≠ 0 := fun h ↦ mul_ne_zero ha0' hu0 (by rw [hr, h, mul_zero])
      refine mul_left_cancel₀ (pow_ne_zero 4 ha0') ?_
      calc a ^ 4 * u ^ 4 = (a * u) ^ 4 := by ring
        _ = r ^ 8 := by rw [hr]; ring
        _ = a ^ 4 * a ^ 4 := by rw [hpow8 hr0, ← hpow8 ha0']; ring
    have hb4 : b ^ 4 = a ^ 4 := hpow4_eq hb0' hsq_ab
    have hc4 : c ^ 4 = a ^ 4 := hpow4_eq hc0' hsq_ac
    have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
    have hne_neg : ∀ {u : K}, u ≠ 0 → u ≠ -u := fun {u} hu0 heq ↦ hu0 <| by
      calc u = (3 : K) * u - (u - (-u)) := by ring
        _ = 0 := by rw [h3, zero_mul, ← heq, sub_self, sub_self]
    let W : Finset K := {a, -a, b, -b, c}
    have hW_card : W.card = 5 := by
      have ha_n : a ∉ ({-a, b, -b, c} : Finset K) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_neg ha0', hab, fun h ↦ hab_s (by rw [h]; ring), hac⟩
      have hna_n : -a ∉ ({b, -b, c} : Finset K) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hab_s (by rw [← h]; ring), neg_inj.not.mpr hab,
          fun h ↦ hac_s (by rw [← h]; ring)⟩
      have hb_n : b ∉ ({-b, c} : Finset K) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne_neg hb0', hbc⟩
      have hnb_n : -b ∉ ({c} : Finset K) :=
        Finset.notMem_singleton.mpr fun h ↦ hbc_s (by rw [← h]; ring)
      change ({a, -a, b, -b, c} : Finset K).card = 5
      rw [Finset.card_insert_of_notMem ha_n, Finset.card_insert_of_notMem hna_n,
        Finset.card_insert_of_notMem hb_n, Finset.card_insert_of_notMem hnb_n,
        Finset.card_singleton]
    let P : Polynomial K := Polynomial.X ^ 4 - Polynomial.C (a ^ 4)
    have hW_sub : W ⊆ P.roots.toFinset := fun x hx ↦ by
      rw [Multiset.mem_toFinset,
        Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (by decide) (a ^ 4)),
        Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero]
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      exacts [rfl, by ring, hb4, by rw [neg_pow, Even.neg_one_pow ⟨2, rfl⟩, one_mul, hb4], hc4]
    have := (Finset.card_le_card hW_sub).trans ((Multiset.toFinset_card_le P.roots).trans
      (Polynomial.card_roots_X_pow_sub_C (by decide) (a ^ 4)))
    omega
  refine ⟨hle2, ?_⟩; rw [ncard_puncturedParabolaUnion (by decide)]; omega
/-- Exhaustive optimality for unpunctured parabola unions at `m = 2`: every
`S : Set (GaloisField 3 2)` whose unpunctured parabola union is a capset satisfies `S.ncard ≤ 2`
and `(Set.parabolaUnion S).ncard ≤ 17`. -/
theorem ncard_le_two_and_seventeen_of_isCapset_parabolaUnion
    {S : Set (GaloisField 3 2)} (hcap : Set.IsCapset (Set.parabolaUnion S)) :
    S.ncard ≤ 2 ∧ (Set.parabolaUnion S).ncard ≤ 17 := by
  by_cases hS : S.Nonempty
  · have hle2 := (ncard_le_two_and_sixteen_of_isCapset_puncturedParabolaUnion
      ((Set.isCapset_parabolaUnion_iff hS).mp hcap).1).1
    refine ⟨hle2, ?_⟩; rw [ncard_parabolaUnion (by decide) hS]; omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty, Set.parabolaUnion_empty,
      Set.ncard_empty]; decide
/-- Existence of a primitive root `x : GaloisField 3 4` of `X ^ 4 + X + 2 = 0`. -/
theorem exists_root_pow_four_add_self_add_two : ∃ x : GaloisField 3 4, x ^ 4 + x + 2 = 0 := by
  classical
  let K := GaloisField 3 4; let _ : Fintype K := Fintype.ofFinite K
  have h3P : (3 : Polynomial K) = 0 := CharP.cast_eq_zero (Polynomial K) 3
  let f : Polynomial K := Polynomial.X ^ 4 + Polynomial.X + 2
  have hfdvd : ∀ {a b q m : Polynomial K}, a - b = f * q + (3 : Polynomial K) * m → f ∣ a - b :=
    fun {a b q m} h ↦ ⟨q, by rw [h, h3P, zero_mul, add_zero]⟩
  have hf6 : f ∣ Polynomial.X ^ 6 - (-Polynomial.X ^ 3 + Polynomial.X ^ 2) :=
    hfdvd (q := Polynomial.X ^ 2) (m := -Polynomial.X ^ 2) (by dsimp [f]; ring)
  have hf9 : f ∣ Polynomial.X ^ 9 - (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X) :=
    hfdvd (q := Polynomial.X ^ 5 - Polynomial.X ^ 2 + Polynomial.X)
      (m := -(Polynomial.X ^ 5 + Polynomial.X)) (by dsimp [f]; ring)
  have hcube_dvd : ∀ {p q : Polynomial K}, f ∣ p - q → f ∣ p ^ 3 - q ^ 3 := fun {p q} hpq ↦ by
    rw [show p ^ 3 - q ^ 3 = (p - q) * (p ^ 2 + p * q + q ^ 2) by ring]
    exact dvd_mul_of_dvd_left hpq _
  have htrinom : ∀ a b c : Polynomial K, (a + b + c) ^ 3 = a ^ 3 + b ^ 3 + c ^ 3 := fun a b c ↦ by
    calc (a + b + c) ^ 3 = a ^ 3 + b ^ 3 + c ^ 3 +
          (3 : Polynomial K) * ((a + b) * (a + c) * (b + c)) := by ring
      _ = a ^ 3 + b ^ 3 + c ^ 3 := by rw [h3P, zero_mul, add_zero]
  have hf27 : f ∣ Polynomial.X ^ 27 - (Polynomial.X ^ 3 - Polynomial.X ^ 2 + Polynomial.X) := by
    have hc := hcube_dvd hf9
    rw [show (Polynomial.X ^ 9 : Polynomial K) ^ 3 = Polynomial.X ^ 27 by ring,
      show (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X : Polynomial K) ^ 3 =
        Polynomial.X ^ 9 + Polynomial.X ^ 6 + Polynomial.X ^ 3 by rw [htrinom]; ring] at hc
    exact (show (Polynomial.X ^ 27 - (Polynomial.X ^ 9 + Polynomial.X ^ 6 + Polynomial.X ^ 3)) +
        ((Polynomial.X ^ 9 - (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X)) +
          (Polynomial.X ^ 6 - (-Polynomial.X ^ 3 + Polynomial.X ^ 2)) +
          (3 : Polynomial K) * Polynomial.X ^ 2) =
        Polynomial.X ^ 27 - (Polynomial.X ^ 3 - Polynomial.X ^ 2 + Polynomial.X) by ring) ▸
      dvd_add hc (by rw [h3P, zero_mul, add_zero]; exact dvd_add hf9 hf6)
  have hf81 : f ∣ Polynomial.X ^ 81 - Polynomial.X := by
    have hc := hcube_dvd hf27
    rw [show (Polynomial.X ^ 27 : Polynomial K) ^ 3 = Polynomial.X ^ 81 by ring,
      show (Polynomial.X ^ 3 - Polynomial.X ^ 2 + Polynomial.X : Polynomial K) ^ 3 =
        Polynomial.X ^ 9 - Polynomial.X ^ 6 + Polynomial.X ^ 3 by
          rw [sub_eq_add_neg, htrinom]; ring] at hc
    exact (show (Polynomial.X ^ 81 - (Polynomial.X ^ 9 - Polynomial.X ^ 6 + Polynomial.X ^ 3)) +
        ((Polynomial.X ^ 9 - (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X)) -
          (Polynomial.X ^ 6 - (-Polynomial.X ^ 3 + Polynomial.X ^ 2)) +
          (3 : Polynomial K) * Polynomial.X ^ 3) = Polynomial.X ^ 81 - Polynomial.X by ring) ▸
      dvd_add hc (by rw [h3P, zero_mul, add_zero]; exact dvd_sub hf9 hf6)
  rcases hf81 with ⟨g, hfg⟩; let P : Polynomial K := Polynomial.X ^ 81 - Polynomial.X
  change P = f * g at hfg
  have hP_deg : P.natDegree = 81 := by
    dsimp [P]; rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; decide
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
  have hf0 : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ hP0)
  have hg0 : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hP0)
  have hf_deg : f.natDegree = 4 := by
    rw [show f = Polynomial.X ^ 4 + (Polynomial.X + Polynomial.C 2) by
      dsimp [f]; rw [Polynomial.C_ofNat]; ring]
    have hlt : (Polynomial.X + Polynomial.C (2 : K)).natDegree <
        (Polynomial.X ^ 4 : Polynomial K).natDegree := by
      have h1 : (Polynomial.X + Polynomial.C (2 : K)).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans
          (by rw [Polynomial.natDegree_X, Polynomial.natDegree_C]; decide)
      rw [Polynomial.natDegree_X_pow]; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hg_deg : g.natDegree = 77 := by
    have hmul := Polynomial.natDegree_mul hf0 hg0; rw [← hfg, hP_deg, hf_deg] at hmul; omega
  by_contra hno_root; push Not at hno_root
  have huniv_sub : (Finset.univ : Finset K) ⊆ g.roots.toFinset := fun x _ ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg0, Polynomial.IsRoot.def]
    have hP_eval : P.eval x = 0 := by
      dsimp [P]; rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        show (81 : ℕ) = 3 ^ 4 by rfl, pow_three_pow_self (m := 4) (by decide) x, sub_self]
    have hf_eval : f.eval x ≠ 0 := by
      dsimp [f]
      simpa [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X] using hno_root x
    exact (mul_eq_zero.mp (by rw [← Polynomial.eval_mul, ← hfg, hP_eval])).resolve_left hf_eval
  have hcard_univ : (Finset.univ : Finset K).card = 81 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, GaloisField.card 3 4 (by decide)]; decide
  have := (Finset.card_le_card huniv_sub).trans
    ((Multiset.toFinset_card_le g.roots).trans ((Polynomial.card_roots' g).trans_eq hg_deg))
  omega
private lemma pow_gcd_eq_one {G : Type*} [Monoid G] (u : G) :
    ∀ b a : ℕ, u ^ b = 1 → u ^ a = 1 → u ^ (Nat.gcd b a) = 1 := fun b ↦ by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro a hb ha; by_cases hb0 : b = 0
    · subst hb0; simpa using ha
    · rw [Nat.gcd_rec b a]; refine ih (a % b) (Nat.mod_lt a (Nat.pos_of_ne_zero hb0)) b ?_ hb
      have hdiv : (u ^ b) ^ (a / b) * u ^ (a % b) = u ^ a := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      rwa [ha, hb, one_pow, one_mul] at hdiv
private lemma gf81_eq {x a b q m : GaloisField 3 4} (hx4 : x ^ 4 = 1 - x)
    (h : a - b = q * (x ^ 4 - (1 - x)) + (3 : GaloisField 3 4) * m) : a = b := by
  have h3 : (3 : GaloisField 3 4) = 0 := CharP.cast_eq_zero (GaloisField 3 4) 3
  rw [hx4, sub_self, mul_zero, h3, zero_mul, add_zero] at h; exact sub_eq_zero.mp h
private lemma m_four_root_arith {x : GaloisField 3 4} (hx : x ^ 4 + x + 2 = 0) :
    x ≠ 0 ∧ x ^ 4 = 1 - x ∧ x ^ 8 = 1 + x + x ^ 2 ∧ x ^ 16 = -1 + x - x ^ 3 ∧
      x ^ 32 = -1 - x ^ 2 + x ^ 3 ∧ x ^ 40 = -1 ∧ x ^ 80 = 1 ∧
      (∀ {i j : ℕ}, i < 80 → j < 80 → i ≠ j → x ^ i ≠ x ^ j) ∧
      (∀ k : ℕ, IsSquare (x ^ k) ↔ Even k) := by
  let K := GaloisField 3 4; let _ : Fintype K := Fintype.ofFinite K
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hchar2 : ringChar K ≠ 2 := by rw [ringChar.eq K 3]; decide
  have hcard : Fintype.card K = 81 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 3 4 (by decide))
  have hx4 : x ^ 4 = 1 - x := by
    calc x ^ 4 = (x ^ 4 + x + 2) + (1 - x) - (3 : K) := by ring
      _ = 1 - x := by rw [hx, h3]; ring
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx4
  have hx8 : x ^ 8 = 1 + x + x ^ 2 := by
    rw [show x ^ 8 = (x ^ 4) ^ 2 by ring, hx4]; exact gf81_eq hx4 (q := 0) (m := -x) (by ring)
  have hx16 : x ^ 16 = -1 + x - x ^ 3 := by
    rw [show x ^ 16 = (x ^ 8) ^ 2 by ring, hx8]
    exact gf81_eq hx4 (q := 1) (m := 1 + x ^ 2 + x ^ 3) (by ring)
  have hx32 : x ^ 32 = -1 - x ^ 2 + x ^ 3 := by
    rw [show x ^ 32 = (x ^ 16) ^ 2 by ring, hx16]
    exact gf81_eq hx4 (q := -2 + x ^ 2) (m := x ^ 2) (by ring)
  have hx40 : x ^ 40 = -1 := by
    rw [show x ^ 40 = x ^ 32 * x ^ 8 by ring, hx32, hx8]
    exact gf81_eq hx4 (q := x) (m := -x ^ 2) (by ring)
  have hx80 : x ^ 80 = 1 := by rw [show x ^ 80 = (x ^ 40) ^ 2 by ring, hx40]; ring
  have hx16_ne : x ^ 16 ≠ 1 := fun h16 ↦ hx0 <| by
    have h16' : -1 + x - x ^ 3 = 1 := hx16.symm.trans h16
    calc x = -(x + 1) * (x ^ 4 - (1 - x)) + (x ^ 2 + x + 1) * (1 - (-1 + x - x ^ 3)) - (3 : K) :=
          by ring
      _ = 0 := by rw [hx4, h16', h3]; ring
  have hx40_ne : x ^ 40 ≠ 1 := hx40 ▸ Ring.neg_one_ne_one_of_char_ne_two hchar2
  have hpow_ne_one : ∀ {d : ℕ}, 0 < d → d < 80 → x ^ d ≠ 1 := fun {d} hd_pos hd_lt hd1 ↦ by
    let g := Nat.gcd d 80; have hg1 : x ^ g = 1 := pow_gcd_eq_one x d 80 hd1 hx80
    have hg_lt : g < 80 := (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left d 80)).trans_lt hd_lt
    rcases (by decide : ∀ u : Fin 80, (u : ℕ) ∣ 80 → 40 % (u : ℕ) = 0 ∨ 16 % (u : ℕ) = 0)
        ⟨g, hg_lt⟩ (Nat.gcd_dvd_right d 80) with h40 | h16
    · rcases Nat.dvd_of_mod_eq_zero h40 with ⟨q, hq⟩
      exact hx40_ne (by rw [hq, pow_mul, hg1, one_pow])
    · rcases Nat.dvd_of_mod_eq_zero h16 with ⟨q, hq⟩
      exact hx16_ne (by rw [hq, pow_mul, hg1, one_pow])
  have hpow_inj : ∀ {i j : ℕ}, i < 80 → j < 80 → i ≠ j → x ^ i ≠ x ^ j := by
    intro i j hi hj hne heq; wlog hlt : i < j generalizing i j
    · exact this hj hi hne.symm heq.symm (by omega)
    have hsub : 0 < j - i ∧ j - i < 80 := by omega
    exact hpow_ne_one hsub.1 hsub.2 (mul_left_cancel₀ (pow_ne_zero i hx0)
      (by rw [← pow_add, Nat.add_sub_of_le hlt.le, heq, mul_one]))
  have hx_nonsq : ¬ IsSquare x := by rw [FiniteField.isSquare_iff hchar2 hx0, hcard]; exact hx40_ne
  have hsq_pow : ∀ k : ℕ, IsSquare (x ^ k) ↔ Even k := fun k ↦ by
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨fun _ ↦ ⟨r, rfl⟩, fun _ ↦ ⟨x ^ r, by rw [← pow_add]⟩⟩
    · refine ⟨fun hsq ↦ ?_, fun hev ↦ False.elim ((Nat.not_even_iff_odd.mpr ⟨r, rfl⟩) hev)⟩
      rw [show x ^ (2 * r + 1) = x * (x ^ r) ^ 2 by ring] at hsq
      exact False.elim (hx_nonsq (isSquare_of_isSquare_mul_sq (pow_ne_zero r hx0) hsq))
  exact ⟨hx0, hx4, hx8, hx16, hx32, hx40, hx80, hpow_inj, hsq_pow⟩
private lemma m_four_orbit_inj {x : GaloisField 3 4} (hx80 : x ^ 80 = 1)
    (hpow_inj : ∀ {i j : ℕ}, i < 80 → j < 80 → i ≠ j → x ^ i ≠ x ^ j) {e : ℕ}
    (he : Function.Injective (fun j : Fin 4 ↦ (e * 3 ^ (j : ℕ)) % 80)) :
    Function.Injective (fun j : Fin 4 ↦ (x ^ e) ^ (3 ^ (j : ℕ))) := by
  have hmod80 : ∀ n : ℕ, x ^ n = x ^ (n % 80) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 80]; rw [pow_add, pow_mul, hx80, one_pow, one_mul]
  intro j₁ j₂ heq; by_contra hne
  exact hpow_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (he.ne hne)
    (by rw [← hmod80, ← hmod80, pow_mul, pow_mul]; exact heq)
private lemma m_four_eval_x_sq {x : GaloisField 3 4} (hx : x ^ 4 + x + 2 = 0) :
    Function.Injective (fun j : Fin 4 ↦ (x ^ 2) ^ (3 ^ (j : ℕ))) ∧
      ¬ IsSquare (frobeniusTripleDisc (x ^ 2) (0, 0, 1)) ∧
      ¬ IsSquare (frobeniusTripleDisc (x ^ 2) (0, 0, 2)) ∧
      ¬ IsSquare (frobeniusTripleDisc (x ^ 2) (0, 1, 2)) ∧
      (∀ c₁ ∈ frobeniusOrbit (x ^ 2), ∀ c₂ ∈ frobeniusOrbit (x ^ 2), c₁ + c₂ ≠ 0) := by
  rcases m_four_root_arith hx with ⟨_, hx4, hx8, hx16, hx32, hx40, hx80, hpow_inj, hsq_pow⟩
  have hinj := m_four_orbit_inj hx80 hpow_inj (e := 2) (by decide)
  have hc1 : (x ^ 2) ^ (3 ^ 1) = x ^ 2 - x ^ 3 := by
    rw [show (x ^ 2) ^ (3 ^ 1) = x ^ 4 * x ^ 2 by ring, hx4]; ring
  have hc2 : (x ^ 2) ^ (3 ^ 2) = -x + x ^ 3 := by
    rw [show (x ^ 2) ^ (3 ^ 2) = x ^ 16 * x ^ 2 by ring, hx16]
    exact gf81_eq hx4 (q := -x) (m := 0) (by ring)
  have hd001 : frobeniusTripleDisc (x ^ 2) (0, 0, 1) = x ^ 45 := by
    simp only [frobeniusTripleDisc_def, Fin.val_zero, Fin.val_one]
    rw [hc1, show (x ^ 2) ^ (3 ^ 0) = x ^ 2 by ring,
      show x ^ 45 = x ^ 40 * x ^ 4 * x by ring, hx40, hx4]
    exact gf81_eq hx4 (q := -3 + 2 * x) (m := -1 + 2 * x - x ^ 2) (by ring)
  have hd002 : frobeniusTripleDisc (x ^ 2) (0, 0, 2) = x ^ 37 := by
    simp only [frobeniusTripleDisc_def, Fin.val_zero, Fin.val_two]
    rw [hc2, show (x ^ 2) ^ (3 ^ 0) = x ^ 2 by ring,
      show x ^ 37 = x ^ 32 * x ^ 4 * x by ring, hx32, hx4]
    exact gf81_eq hx4 (q := -3 - x) (m := -1 + x + x ^ 3) (by ring)
  have hd012 : frobeniusTripleDisc (x ^ 2) (0, 1, 2) = x ^ 71 := by
    simp only [frobeniusTripleDisc_def, Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [hc1, hc2, show (x ^ 2) ^ (3 ^ 0) = x ^ 2 by ring,
      show x ^ 71 = x ^ 40 * x ^ 16 * x ^ 8 * x ^ 4 * x ^ 3 by ring, hx40, hx16, hx8, hx4]
    exact gf81_eq hx4 (q := -x ^ 3 + x ^ 5) (m := 0) (by ring)
  have hno_sum : ∀ c₁ ∈ frobeniusOrbit (x ^ 2), ∀ c₂ ∈ frobeniusOrbit (x ^ 2), c₁ + c₂ ≠ 0 := by
    have hmod80 : ∀ n : ℕ, x ^ n = x ^ (n % 80) := fun n ↦ by
      conv_lhs => rw [← Nat.div_add_mod n 80]; rw [pow_add, pow_mul, hx80, one_pow, one_mul]
    rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hsum; have hneg_eq := eq_neg_of_add_eq_zero_left hsum
    have hrhs : -((x ^ 2) ^ (3 ^ (j₂ : ℕ))) = x ^ ((2 * 3 ^ (j₂ : ℕ) + 40) % 80) := by
      calc -((x ^ 2) ^ (3 ^ (j₂ : ℕ))) = (-1) * x ^ (2 * 3 ^ (j₂ : ℕ)) := by ring
        _ = x ^ (2 * 3 ^ (j₂ : ℕ) + 40) := by rw [← hx40]; ring
        _ = x ^ ((2 * 3 ^ (j₂ : ℕ) + 40) % 80) := hmod80 _
    rw [show (x ^ 2) ^ (3 ^ (j₁ : ℕ)) = x ^ ((2 * 3 ^ (j₁ : ℕ)) % 80) by rw [← pow_mul, hmod80],
      hrhs] at hneg_eq
    exact hpow_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      ((by decide : ∀ u v : Fin 4, (2 * 3 ^ (u : ℕ)) % 80 ≠ (2 * 3 ^ (v : ℕ) + 40) % 80) j₁ j₂)
      hneg_eq
  exact ⟨hinj, hd001 ▸ (hsq_pow 45).not.mpr (by decide),
    hd002 ▸ (hsq_pow 37).not.mpr (by decide), hd012 ▸ (hsq_pow 71).not.mpr (by decide), hno_sum⟩
/-- Concrete `m = 4` Frobenius-orbit capset verification: there exists `a : GaloisField 3 4` with
`4` distinct Frobenius conjugates (`a = x ^ 2` for `x ^ 4 + x + 2 = 0`) yielding a punctured capset
of size `320` (and cap set of size `320` in `Fin (2 * 4) → ZMod 3`) and an unpunctured capset of
size `321`. -/
theorem exists_frobeniusOrbit_capset_four :
    ∃ a : GaloisField 3 4, Function.Injective (fun j : Fin 4 ↦ a ^ (3 ^ (j : ℕ))) ∧
      Set.IsCapset (Set.puncturedParabolaUnion (frobeniusOrbit a)) ∧
      (Set.puncturedParabolaUnion (frobeniusOrbit a)).ncard = 320 ∧
      (prodToFinset (by decide : (4 : ℕ) ≠ 0)
        (Set.puncturedParabolaUnion (frobeniusOrbit a))).IsCapSet ∧
      (prodToFinset (by decide : (4 : ℕ) ≠ 0)
        (Set.puncturedParabolaUnion (frobeniusOrbit a))).card = 320 ∧
      Set.IsCapset (Set.parabolaUnion (frobeniusOrbit a)) ∧
      (Set.parabolaUnion (frobeniusOrbit a)).ncard = 321 := by
  obtain ⟨x, hx⟩ := exists_root_pow_four_add_self_add_two
  rcases m_four_eval_x_sq hx with ⟨hinj, hns1, hns2, hns3, hno_sum⟩
  have hpunc : Set.IsCapset (Set.puncturedParabolaUnion (frobeniusOrbit (x ^ 2))) := by
    have hrep4 := (frobeniusRepFinset_spec (m := 4) ⟨2, rfl⟩).2.2
    have hR4 : frobeniusRepFinset 4 = {(0, 0, 1), (0, 0, 2), (0, 1, 2)} := by decide
    refine isCapset_puncturedParabolaUnion_frobeniusOrbit_of_forall_rep
      (R := frobeniusRepFinset 4) ⟨2, rfl⟩ hinj
      (fun t ht ↦ let ⟨r, hr, hu⟩ := hrep4 t ht; ⟨r, hr, hu (x ^ 2) hinj⟩) ?_
    rw [hR4]; rintro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl; exacts [hns1, hns2, hns3]
  have hc4 : (frobeniusOrbit (x ^ 2)).ncard = 4 := ncard_frobeniusOrbit_of_injective hinj
  have hc320 : (Set.puncturedParabolaUnion (frobeniusOrbit (x ^ 2))).ncard = 320 := by
    rw [ncard_puncturedParabolaUnion (by decide), hc4]; decide
  have hne : (frobeniusOrbit (x ^ 2)).Nonempty := ⟨x ^ 2, mem_frobeniusOrbit.mpr ⟨0, by simp⟩⟩
  have hunpunc := (Set.isCapset_parabolaUnion_iff hne).mpr ⟨hpunc, hno_sum⟩
  have hc321 : (Set.parabolaUnion (frobeniusOrbit (x ^ 2))).ncard = 321 := by
    rw [ncard_parabolaUnion (by decide) hne, hc4]; decide
  exact ⟨x ^ 2, hinj, hpunc, hc320, (isCapSet_prodToFinset_iff (by decide) _).mpr hpunc,
    (card_prodToFinset (by decide) _).trans hc320, hunpunc, hc321⟩
private lemma m_four_eval_x_and_x_pow_seven {x : GaloisField 3 4} (hx : x ^ 4 + x + 2 = 0) :
    (Function.Injective (fun j : Fin 4 ↦ x ^ (3 ^ (j : ℕ))) ∧
      ¬ IsSquare (frobeniusTripleDisc x (0, 0, 1)) ∧ IsSquare (frobeniusTripleDisc x (0, 0, 2)) ∧
      IsSquare (frobeniusTripleDisc x (0, 1, 2))) ∧
    (Function.Injective (fun j : Fin 4 ↦ (x ^ 7) ^ (3 ^ (j : ℕ))) ∧
      IsSquare (frobeniusTripleDisc (x ^ 7) (0, 0, 1)) ∧
      IsSquare (frobeniusTripleDisc (x ^ 7) (0, 0, 2)) ∧
      ¬ IsSquare (frobeniusTripleDisc (x ^ 7) (0, 1, 2))) := by
  rcases m_four_root_arith hx with ⟨_, hx4, hx8, hx16, hx32, hx40, hx80, hpow_inj, hsq_pow⟩
  have hinj1 : Function.Injective (fun j : Fin 4 ↦ x ^ (3 ^ (j : ℕ))) := by
    simpa only [pow_one] using m_four_orbit_inj hx80 hpow_inj (e := 1) (by decide)
  have hinj7 := m_four_orbit_inj hx80 hpow_inj (e := 7) (by decide)
  have hx9 : x ^ 9 = x + x ^ 2 + x ^ 3 := by rw [show x ^ 9 = x ^ 8 * x by ring, hx8]; ring
  have h1_001 : frobeniusTripleDisc x (0, 0, 1) = x ^ 19 := by
    simp only [frobeniusTripleDisc_def, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    rw [show x ^ 19 = x ^ 16 * x ^ 3 by ring, hx16]
    exact gf81_eq hx4 (q := -3 + x ^ 2) (m := -1 + x) (by ring)
  have h1_002 : frobeniusTripleDisc x (0, 0, 2) = x ^ 56 := by
    simp only [frobeniusTripleDisc_def, Fin.val_zero, Fin.val_two, pow_zero, pow_one]
    rw [show (3 : ℕ) ^ 2 = 9 by rfl, hx9, show x ^ 56 = x ^ 40 * x ^ 16 by ring, hx40, hx16]
    exact gf81_eq hx4 (q := -2) (m := -1 + x - x ^ 2 - x ^ 3) (by ring)
  have h1_012 : frobeniusTripleDisc x (0, 1, 2) = x ^ 14 := by
    simp only [frobeniusTripleDisc_def, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
    rw [show (3 : ℕ) ^ 2 = 9 by rfl, hx9, show x ^ 14 = x ^ 8 * x ^ 4 * x ^ 2 by ring, hx8, hx4]
    exact gf81_eq hx4 (q := -3 - x ^ 2) (m := -1 + x - x ^ 2) (by ring)
  have hx7 : x ^ 7 = -1 + x + x ^ 3 := by
    rw [show x ^ 7 = x ^ 4 * x ^ 3 by ring, hx4]; exact gf81_eq hx4 (q := -1) (m := 0) (by ring)
  have hx21 : (x ^ 7) ^ (3 ^ 1) = -1 + x + x ^ 2 - x ^ 3 := by
    rw [show (x ^ 7) ^ (3 ^ 1) = x ^ 16 * x ^ 4 * x by ring, hx16, hx4]
    exact gf81_eq hx4 (q := -1 + x) (m := 0) (by ring)
  have hx63 : (x ^ 7) ^ (3 ^ 2) = -1 - x - x ^ 3 := by
    rw [show (x ^ 7) ^ (3 ^ 2) = x ^ 40 * x ^ 16 * x ^ 4 * x ^ 3 by ring, hx40, hx16, hx4]
    exact gf81_eq hx4 (q := -1 + x + x ^ 2 - x ^ 3) (m := x) (by ring)
  have h7_001 : frobeniusTripleDisc (x ^ 7) (0, 0, 1) = x ^ 62 := by
    simp only [frobeniusTripleDisc_def, Fin.val_zero, Fin.val_one]
    rw [hx21, show (x ^ 7) ^ (3 ^ 0) = -1 + x + x ^ 3 by rw [pow_zero, pow_one, hx7],
      show x ^ 62 = x ^ 40 * x ^ 16 * x ^ 4 * x ^ 2 by ring, hx40, hx16, hx4]
    exact gf81_eq hx4 (q := -3 - 3 * x + 2 * x ^ 2) (m := -2 + 2 * x + x ^ 2) (by ring)
  have h7_002 : frobeniusTripleDisc (x ^ 7) (0, 0, 2) = x ^ 32 := by
    simp only [frobeniusTripleDisc_def, Fin.val_zero, Fin.val_two]
    rw [hx63, show (x ^ 7) ^ (3 ^ 0) = -1 + x + x ^ 3 by rw [pow_zero, pow_one, hx7], hx32]
    exact gf81_eq hx4 (q := 2 + x ^ 2) (m := x ^ 2) (by ring)
  have h7_012 : frobeniusTripleDisc (x ^ 7) (0, 1, 2) = x ^ 17 := by
    simp only [frobeniusTripleDisc_def, Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [hx21, hx63, show (x ^ 7) ^ (3 ^ 0) = -1 + x + x ^ 3 by rw [pow_zero, pow_one, hx7],
      show x ^ 17 = x ^ 16 * x by ring, hx16]
    exact gf81_eq hx4 (q := 3 + x ^ 2) (m := x ^ 2 - x ^ 3) (by ring)
  exact ⟨⟨hinj1, h1_001 ▸ (hsq_pow 19).not.mpr (by decide),
      h1_002 ▸ (hsq_pow 56).mpr (by decide), h1_012 ▸ (hsq_pow 14).mpr (by decide)⟩,
    ⟨hinj7, h7_001 ▸ (hsq_pow 62).mpr (by decide),
      h7_002 ▸ (hsq_pow 32).mpr (by decide), h7_012 ▸ (hsq_pow 17).not.mpr (by decide)⟩⟩
/-- Tightness of the Frobenius condition bound at `m = 4`: the `ZMod 2`-span of all non-diagonal
Frobenius discriminant condition vectors has dimension `3` (`= ⌈((4 : ℚ) ^ 2 + 2) / 6⌉₊`). -/
theorem finrank_frobeniusConditionSpan_four :
    Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) {frobeniusConditionVec 4 t | t ∈ nonDiagTriples 4}) = 3 := by
  have hle : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) {frobeniusConditionVec 4 t | t ∈ nonDiagTriples 4}) ≤ 3 :=
    (finrank_frobeniusConditionSpan_le ⟨2, rfl⟩).trans_eq
      (by rw [Nat.ceil_eq_iff (by decide)]; norm_num)
  obtain ⟨x, hx⟩ := exists_root_pow_four_add_self_add_two
  rcases m_four_eval_x_sq hx with ⟨hinj2, h2_1, h2_2, h2_3, _⟩
  rcases m_four_eval_x_and_x_pow_seven hx with
    ⟨⟨hinj1, h1_1, h1_2, h1_3⟩, ⟨hinj7, h7_1, h7_2, h7_3⟩⟩
  let tFun : Fin 3 → Fin 4 × Fin 4 × Fin 4 := ![(0, 0, 1), (0, 0, 2), (0, 1, 2)]
  let b := fun i : Fin 3 ↦ frobeniusConditionVec 4 (tFun i)
  have hli : LinearIndependent (ZMod 2) b := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have heval : ∀ p, c 0 * b 0 p + c 1 * b 1 p + c 2 * b 2 p = 0 := fun p ↦ by
      simpa [Fin.sum_univ_three, smul_eq_mul, add_assoc] using congrFun hc p
    have hp1 : c 0 = 0 := by
      have h := heval ⟨x, hinj1⟩
      rw [show b 0 ⟨x, hinj1⟩ = 1 from frobeniusConditionVec_of_not_isSquare h1_1,
        show b 1 ⟨x, hinj1⟩ = 0 from frobeniusConditionVec_of_isSquare h1_2,
        show b 2 ⟨x, hinj1⟩ = 0 from frobeniusConditionVec_of_isSquare h1_3] at h; simpa using h
    have hp7 : c 2 = 0 := by
      have h := heval ⟨x ^ 7, hinj7⟩
      rw [show b 0 ⟨x ^ 7, hinj7⟩ = 0 from frobeniusConditionVec_of_isSquare h7_1,
        show b 1 ⟨x ^ 7, hinj7⟩ = 0 from frobeniusConditionVec_of_isSquare h7_2,
        show b 2 ⟨x ^ 7, hinj7⟩ = 1 from frobeniusConditionVec_of_not_isSquare h7_3] at h
      simpa using h
    have hp2 : c 1 = 0 := by
      have h := heval ⟨x ^ 2, hinj2⟩
      rw [show b 0 ⟨x ^ 2, hinj2⟩ = 1 from frobeniusConditionVec_of_not_isSquare h2_1,
        show b 1 ⟨x ^ 2, hinj2⟩ = 1 from frobeniusConditionVec_of_not_isSquare h2_2,
        show b 2 ⟨x ^ 2, hinj2⟩ = 1 from frobeniusConditionVec_of_not_isSquare h2_3,
        hp1, hp7] at h; simpa using h
    intro i; fin_cases i; exacts [hp1, hp2, hp7]
  have hfin : Module.Finite (ZMod 2)
      (Submodule.span (ZMod 2) {frobeniusConditionVec 4 t | t ∈ nonDiagTriples 4}) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (finite_frobeniusConditionVec_set 4))
  refine le_antisymm hle ?_
  calc 3 = Fintype.card (Fin 3) := rfl
    _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range b)) :=
        (finrank_span_eq_card hli).symm
    _ ≤ Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) {frobeniusConditionVec 4 t | t ∈ nonDiagTriples 4}) :=
        Submodule.finrank_mono (Submodule.span_mono (by
          rintro _ ⟨i, rfl⟩
          refine ⟨tFun i, mem_nonDiagTriples.mpr ?_, rfl⟩
          fin_cases i <;> decide))
end GaloisField

end Papers.arxiv_2602_05254
