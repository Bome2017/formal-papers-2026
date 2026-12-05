module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Lobsenz, "Density one for lattice
   point visibility along polynomials with at least two distinct roots", arXiv:2609.06309,
   https://arxiv.org/abs/2609.06309. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Algebra.Polynomial.Splits

/-!
# Polynomial Lattice Point Visibility and Sharpness Bounds

Defines visibility and invisibility of positive lattice points `(a, h) ∈ ℤ_{>0}²` along rational
curves `y = t F(x)` for `F ∈ ℤ[X]`, finite-box counting sets `Visible_F(N)` and `Invisible_F(N)`,
and asymptotic visibility density `D(F)`. Establishes partition identities, sign invariance
`F ↦ -F`, density-one equivalence `#Invisible_F(N) = o(N²)`, and sharpness results for zero,
constant, and single-root integer polynomials.

## Main declarations

* `Papers.arxiv_2609_06309.IsVisible`: visibility of `(a, h)` along `F ∈ ℤ[X]`.
* `Papers.arxiv_2609_06309.IsInvisible`: invisibility of `(a, h)` along `F ∈ ℤ[X]`.
* `Papers.arxiv_2609_06309.Blocks`: blocking relation `(b, k)` blocks `(a, h)` along `F`.
* `Papers.arxiv_2609_06309.visibleSet`, `Papers.arxiv_2609_06309.invisibleSet`: finite-box
  subsets of `[1, N]²`.
* `Papers.arxiv_2609_06309.HasVisibilityDensity`, `Papers.arxiv_2609_06309.visibilityDensity`:
  asymptotic natural density of visible lattice points along `F`.
* `Papers.arxiv_2609_06309.hasVisibilityDensity_zero_of_zero`,
  `Papers.arxiv_2609_06309.hasVisibilityDensity_zero_of_C`,
  `Papers.arxiv_2609_06309.eq_C_mul_linear_pow_of_card_roots_le_one`,
  `Papers.arxiv_2609_06309.tprod_eulerFactor_lt_one`: sharpness results for zero, constant, and
  single-root polynomials.

## Source correspondence

* `main_XIV.tex`, Section 1 (`\label{sec:intro}`,
  `\label{eq:visible-invisible}`, `\label{eq:density}`, Remark 2) and Section 2
  (`\label{sec:reduction}` sign invariance).
-/

@[expose] public section

open Filter Polynomial
open scoped Topology

namespace Papers.arxiv_2609_06309

/-- A positive lattice point `(a, h)` is *visible along `F ∈ ℤ[X]`* if `0 < a`, `0 < h`, and
there exists `t : ℚ` such that `(h : ℚ) = t * ((F.eval (a : ℤ) : ℤ) : ℚ)` and `a` is the least
positive integer `u` for which `t * ((F.eval (u : ℤ) : ℤ) : ℚ)` is a positive integer. -/
def IsVisible (F : ℤ[X]) (a h : ℕ) : Prop :=
  0 < a ∧ 0 < h ∧ ∃ t : ℚ,
    (h : ℚ) = t * ((F.eval (a : ℤ) : ℤ) : ℚ) ∧
    ∀ u : ℕ, 0 < u →
      (∃ k : ℕ, 0 < k ∧ t * ((F.eval (u : ℤ) : ℤ) : ℚ) = (k : ℚ)) → a ≤ u

/-- A positive lattice point `(a, h)` is *invisible along `F ∈ ℤ[X]`* if `0 < a`, `0 < h`, and
`(a, h)` is not visible along `F`. -/
def IsInvisible (F : ℤ[X]) (a h : ℕ) : Prop :=
  0 < a ∧ 0 < h ∧ ¬ IsVisible F a h

/-- A positive lattice point `(b, k)` *blocks* `(a, h)` along `F ∈ ℤ[X]` if `0 < b`, `0 < k`,
`b < a`, and there exists `t : ℚ` with `(h : ℚ) = t * ((F.eval (a : ℤ) : ℤ) : ℚ)` and
`(k : ℚ) = t * ((F.eval (b : ℤ) : ℤ) : ℚ)`. -/
def Blocks (F : ℤ[X]) (b k a h : ℕ) : Prop :=
  0 < b ∧ 0 < k ∧ b < a ∧ ∃ t : ℚ,
    (h : ℚ) = t * ((F.eval (a : ℤ) : ℤ) : ℚ) ∧
    (k : ℚ) = t * ((F.eval (b : ℤ) : ℤ) : ℚ)

/-- Unfolding lemma for `IsVisible`. -/
lemma isVisible_def (F : ℤ[X]) (a h : ℕ) :
    IsVisible F a h ↔ 0 < a ∧ 0 < h ∧ ∃ t : ℚ,
      (h : ℚ) = t * ((F.eval (a : ℤ) : ℤ) : ℚ) ∧
      ∀ u : ℕ, 0 < u →
        (∃ k : ℕ, 0 < k ∧ t * ((F.eval (u : ℤ) : ℤ) : ℚ) = (k : ℚ)) → a ≤ u :=
  Iff.rfl

/-- Unfolding lemma for `IsInvisible`. -/
lemma isInvisible_def (F : ℤ[X]) (a h : ℕ) :
    IsInvisible F a h ↔ 0 < a ∧ 0 < h ∧ ¬ IsVisible F a h :=
  Iff.rfl

/-- Unfolding lemma for `Blocks`. -/
lemma blocks_def (F : ℤ[X]) (b k a h : ℕ) :
    Blocks F b k a h ↔ 0 < b ∧ 0 < k ∧ b < a ∧ ∃ t : ℚ,
      (h : ℚ) = t * ((F.eval (a : ℤ) : ℤ) : ℚ) ∧
      (k : ℚ) = t * ((F.eval (b : ℤ) : ℤ) : ℚ) :=
  Iff.rfl

/-- A positive lattice point at a root of `F` is never visible along `F`. -/
theorem not_isVisible_of_eval_eq_zero {F : ℤ[X]} {a h : ℕ}
    (hF : F.eval (a : ℤ) = 0) : ¬ IsVisible F a h := by
  rintro ⟨_, hh, t, ht, _⟩
  rw [hF, Int.cast_zero, mul_zero] at ht
  have : (h : ℚ) = 0 := ht
  have : h = 0 := Nat.cast_eq_zero.mp this
  omega

/-- At a non-root `F(a) ≠ 0`, a positive lattice point `(a, h)` is invisible along `F` if and only
if some positive lattice point `(b, k)` blocks `(a, h)`. -/
theorem isInvisible_iff_exists_blocks {F : ℤ[X]} {a h : ℕ}
    (ha : 0 < a) (hh : 0 < h) (hFa : F.eval (a : ℤ) ≠ 0) :
    IsInvisible F a h ↔ ∃ b k : ℕ, Blocks F b k a h := by
  have hFaQ : ((F.eval (a : ℤ) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hFa
  constructor
  · rintro ⟨_, _, hvis⟩
    let t : ℚ := (h : ℚ) / ((F.eval (a : ℤ) : ℤ) : ℚ)
    have ht : (h : ℚ) = t * ((F.eval (a : ℤ) : ℤ) : ℚ) := by simp [t, hFaQ]
    have hnot : ¬ ∀ u : ℕ, 0 < u →
        (∃ k : ℕ, 0 < k ∧ t * ((F.eval (u : ℤ) : ℤ) : ℚ) = (k : ℚ)) → a ≤ u :=
      fun hall ↦ hvis ⟨ha, hh, t, ht, hall⟩
    push Not at hnot
    obtain ⟨u, hu, ⟨k, hk, hku⟩, hua⟩ := hnot
    exact ⟨u, k, hu, hk, hua, t, ht, hku.symm⟩
  · rintro ⟨b, k, hb, hk, hba, t, hta, htb⟩
    refine ⟨ha, hh, fun ⟨_, _, t', ht'a, hmin⟩ ↦ ?_⟩
    have htt' : t' = t := mul_right_cancel₀ hFaQ (ht'a.symm.trans hta)
    have hle := hmin b hb ⟨k, hk, htt' ▸ htb.symm⟩
    omega

/-- Replacing `F` by `-F` preserves visibility along `F`. -/
theorem isVisible_neg_iff (F : ℤ[X]) (a h : ℕ) :
    IsVisible (-F) a h ↔ IsVisible F a h := by
  constructor <;>
  · rintro ⟨ha, hh, t, ht, hmin⟩
    refine ⟨ha, hh, -t, ?_, fun u hu ⟨k, hk, hku⟩ ↦ hmin u hu ⟨k, hk, ?_⟩⟩
    · simpa [eval_neg, mul_neg, neg_mul] using ht
    · simpa [eval_neg, mul_neg, neg_mul] using hku

/-- Replacing `F` by `-F` preserves invisibility along `F`. -/
theorem isInvisible_neg_iff (F : ℤ[X]) (a h : ℕ) :
    IsInvisible (-F) a h ↔ IsInvisible F a h := by
  simp only [isInvisible_def, isVisible_neg_iff]

/-- The set `Visible_F(N) = {(a, h) ∈ [1, N]² : (a, h) is visible along F}`. -/
noncomputable def visibleSet (F : ℤ[X]) (N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ IsVisible F p.1 p.2

/-- The set `Invisible_F(N) = {(a, h) ∈ [1, N]² : (a, h) is invisible along F}`. -/
noncomputable def invisibleSet (F : ℤ[X]) (N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ IsInvisible F p.1 p.2

/-- Membership characterization for `visibleSet`. -/
@[simp]
lemma mem_visibleSet {F : ℤ[X]} {N : ℕ} {p : ℕ × ℕ} :
    p ∈ visibleSet F N ↔ p.1 ∈ Finset.Icc 1 N ∧ p.2 ∈ Finset.Icc 1 N ∧ IsVisible F p.1 p.2 := by
  classical
  simp [visibleSet, Finset.mem_product, and_assoc]

/-- Membership characterization for `invisibleSet`. -/
@[simp]
lemma mem_invisibleSet {F : ℤ[X]} {N : ℕ} {p : ℕ × ℕ} :
    p ∈ invisibleSet F N ↔
      p.1 ∈ Finset.Icc 1 N ∧ p.2 ∈ Finset.Icc 1 N ∧ IsInvisible F p.1 p.2 := by
  classical
  simp [invisibleSet, Finset.mem_product, and_assoc]

/-- `visibleSet F N` and `invisibleSet F N` are disjoint. -/
theorem disjoint_visibleSet_invisibleSet (F : ℤ[X]) (N : ℕ) :
    Disjoint (visibleSet F N) (invisibleSet F N) := by
  rw [Finset.disjoint_left]
  intro p hpv hpi
  exact (mem_invisibleSet.mp hpi).2.2.2.2 (mem_visibleSet.mp hpv).2.2

/-- `visibleSet F N` and `invisibleSet F N` partition `[1, N]²`. -/
theorem visibleSet_union_invisibleSet (F : ℤ[X]) (N : ℕ) :
    visibleSet F N ∪ invisibleSet F N = Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
  ext p
  simp only [Finset.mem_union, mem_visibleSet, mem_invisibleSet, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
  · rintro ⟨⟨ha1, haN⟩, ⟨hh1, hhN⟩⟩
    by_cases hvis : IsVisible F p.1 p.2
    · exact Or.inl ⟨⟨ha1, haN⟩, ⟨hh1, hhN⟩, hvis⟩
    · exact Or.inr ⟨⟨ha1, haN⟩, ⟨hh1, hhN⟩, by omega, by omega, hvis⟩

/-- Cardinality partition identity `#Visible_F(N) + #Invisible_F(N) = N²`. -/
theorem card_visibleSet_add_card_invisibleSet (F : ℤ[X]) (N : ℕ) :
    (visibleSet F N).card + (invisibleSet F N).card = N ^ 2 := by
  rw [← Finset.card_union_of_disjoint (disjoint_visibleSet_invisibleSet F N),
    visibleSet_union_invisibleSet, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, sq]

/-- `visibleSet (-F) N = visibleSet F N`. -/
@[simp]
lemma visibleSet_neg (F : ℤ[X]) (N : ℕ) : visibleSet (-F) N = visibleSet F N := by
  ext p
  simp [isVisible_neg_iff]

/-- `invisibleSet (-F) N = invisibleSet F N`. -/
@[simp]
lemma invisibleSet_neg (F : ℤ[X]) (N : ℕ) : invisibleSet (-F) N = invisibleSet F N := by
  ext p
  simp [isInvisible_neg_iff]

/-- `HasVisibilityDensity F d` holds when `lim_{N → ∞} #Visible_F(N) / N² = d`. -/
def HasVisibilityDensity (F : ℤ[X]) (d : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦ ((visibleSet F N).card : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 d)

/-- Unfolding lemma for `HasVisibilityDensity`. -/
lemma hasVisibilityDensity_def (F : ℤ[X]) (d : ℝ) :
    HasVisibilityDensity F d ↔
      Tendsto (fun N : ℕ ↦ ((visibleSet F N).card : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 d) :=
  Iff.rfl

/-- Totalized visibility density `D(F)`, equal to the unique limit `d` when
`HasVisibilityDensity F d` holds and `0` otherwise. -/
noncomputable def visibilityDensity (F : ℤ[X]) : ℝ := by
  classical
  exact if h : ∃ d : ℝ, HasVisibilityDensity F d then h.choose else 0

/-- Uniqueness of visibility density. -/
theorem HasVisibilityDensity.unique {F : ℤ[X]} {d₁ d₂ : ℝ}
    (h₁ : HasVisibilityDensity F d₁) (h₂ : HasVisibilityDensity F d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- When `HasVisibilityDensity F d` holds, `visibilityDensity F = d`. -/
theorem HasVisibilityDensity.visibilityDensity_eq {F : ℤ[X]} {d : ℝ}
    (h : HasVisibilityDensity F d) : visibilityDensity F = d := by
  classical
  have hex : ∃ d' : ℝ, HasVisibilityDensity F d' := ⟨d, h⟩
  rw [visibilityDensity, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.unique h

/-- Invariance of `HasVisibilityDensity` under negation `F ↦ -F`. -/
theorem hasVisibilityDensity_neg_iff (F : ℤ[X]) (d : ℝ) :
    HasVisibilityDensity (-F) d ↔ HasVisibilityDensity F d := by
  simp [HasVisibilityDensity]

/-- Visibility density `1` is equivalent to `#Invisible_F(N) / N² → 0` as `N → ∞`. -/
theorem hasVisibilityDensity_one_iff_invisible_tendsto_zero (F : ℤ[X]) :
    HasVisibilityDensity F 1 ↔
      Tendsto (fun N : ℕ ↦ ((invisibleSet F N).card : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
  have hev : ∀ᶠ N : ℕ in atTop,
      ((visibleSet F N).card : ℝ) / (N : ℝ) ^ 2 =
        1 - ((invisibleSet F N).card : ℝ) / (N : ℝ) ^ 2 := by
    refine (eventually_ge_atTop 1).mono fun N hN ↦ ?_
    have hN0 : (N : ℝ) ^ 2 ≠ 0 := by positivity
    have hpart : ((visibleSet F N).card : ℝ) + ((invisibleSet F N).card : ℝ) = (N : ℝ) ^ 2 := by
      exact_mod_cast card_visibleSet_add_card_invisibleSet F N
    rw [eq_sub_iff_add_eq, ← add_div, hpart, div_self hN0]
  rw [hasVisibilityDensity_def, tendsto_congr' hev]
  constructor
  · intro h
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    simpa only [sub_sub_cancel, sub_self] using hsub
  · intro h
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    simpa only [sub_zero] using hsub

/-! ### Sharpness for zero, constant, and single-root polynomials -/

/-- The zero polynomial has no visible positive lattice points and hence visibility density `0`. -/
theorem hasVisibilityDensity_zero_of_zero : HasVisibilityDensity 0 0 := by
  have hemp : ∀ N : ℕ, visibleSet 0 N = ∅ := by
    intro N
    ext p
    simp only [mem_visibleSet, Finset.notMem_empty, iff_false, not_and]
    intro _ _ hvis
    exact not_isVisible_of_eval_eq_zero eval_zero hvis
  simp [HasVisibilityDensity, hemp]

/-- Every constant integer polynomial has visibility density `0`. -/
theorem hasVisibilityDensity_zero_of_C (c : ℤ) :
    HasVisibilityDensity (C c) 0 := by
  have hsub : ∀ N : ℕ, visibleSet (C c) N ⊆ ({1} : Finset ℕ) ×ˢ Finset.Icc 1 N := by
    intro N p hp
    rcases mem_visibleSet.mp hp with ⟨hp1, hp2, _, hh, t, ht, hmin⟩
    simp only [eval_C] at ht
    have ha1 : p.1 ≤ 1 := hmin 1 Nat.one_pos ⟨p.2, hh, by simpa [eval_C] using ht.symm⟩
    have ha_pos := (Finset.mem_Icc.mp hp1).1
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr (by omega), hp2⟩
  refine squeeze_zero
    (fun N ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (fun N ↦ ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hcard : (visibleSet (C c) N).card ≤ N := by
      calc (visibleSet (C c) N).card ≤ (({1} : Finset ℕ) ×ˢ Finset.Icc 1 N).card :=
            Finset.card_le_card (hsub N)
        _ = N := by simp
    calc ((visibleSet (C c) N).card : ℝ) / (N : ℝ) ^ 2
        ≤ (N : ℝ) / (N : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)
      _ = 1 / (N : ℝ) := by field_simp

/-- Every nonconstant integer polynomial with at most one distinct complex root has the form
`c (u X + v)^d` with `c ≠ 0`, `0 < u`, `0 < d`, and `Int.gcd u v = 1`. -/
theorem eq_C_mul_linear_pow_of_card_roots_le_one {F : ℤ[X]} (hdeg : 0 < F.natDegree)
    (hroots : (F.map (Int.castRingHom ℂ)).roots.toFinset.card ≤ 1) :
    ∃ (c u : ℤ) (v : ℤ) (d : ℕ),
      c ≠ 0 ∧ 0 < u ∧ 0 < d ∧ Int.gcd u v = 1 ∧
      F = C c * (C u * X + C v) ^ d := by
  let FC : ℂ[X] := F.map (Int.castRingHom ℂ)
  have hF0 : F ≠ 0 := by rintro rfl; simp at hdeg
  have hFC0 : FC ≠ 0 := fun h0 ↦
    hF0 (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa [FC] using h0))
  have hFCdeg : FC.natDegree = F.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective F
  have hsplit : FC.Splits := IsAlgClosed.splits (k := ℂ) FC
  have hFC_prod : FC = C FC.leadingCoeff * (FC.roots.map (X - C ·)).prod := hsplit.eq_prod_roots
  have hcard_roots : FC.roots.card = F.natDegree := by
    have hdeg_prod : FC.natDegree = FC.roots.card := by
      conv_lhs => rw [hFC_prod]
      rw [Polynomial.natDegree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hFC0),
        Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
    omega
  have hroots_ne : FC.roots ≠ 0 := by
    intro hemp
    rw [hemp, Multiset.card_zero] at hcard_roots
    omega
  obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  have hsubsingleton : (FC.roots.toFinset : Set ℂ).Subsingleton :=
    Finset.card_le_one.mp hroots
  have hroots_eq : FC.roots = Multiset.replicate F.natDegree α := by
    rw [Multiset.eq_replicate]
    refine ⟨hcard_roots, fun β hβ ↦ ?_⟩
    exact hsubsingleton (Multiset.mem_toFinset.mpr hβ) (Multiset.mem_toFinset.mpr hα)
  have hFC_form : FC = C (F.leadingCoeff : ℂ) * (X - C α) ^ F.natDegree := by
    have hlead : FC.leadingCoeff = (F.leadingCoeff : ℂ) := by
      rw [Polynomial.leadingCoeff, hFCdeg, Polynomial.coeff_map, Int.coe_castRingHom]
      rfl
    calc FC = C FC.leadingCoeff * (FC.roots.map (X - C ·)).prod := hFC_prod
      _ = C (F.leadingCoeff : ℂ) * (X - C α) ^ F.natDegree := by
          rw [hlead, hroots_eq, Multiset.map_replicate, Multiset.prod_replicate]
  let d := F.natDegree
  have hd_pos : 0 < d := hdeg
  have hcoeff_sub : (F.coeff (d - 1) : ℂ) =
      -(F.leadingCoeff : ℂ) * (d : ℂ) * α := by
    have h1 : FC.coeff (d - 1) = (F.coeff (d - 1) : ℂ) := by simp [FC]
    have hF_form_d : FC = C (F.leadingCoeff : ℂ) * (X - C α) ^ d := hFC_form
    rw [← h1, hF_form_d, Polynomial.coeff_C_mul, sub_eq_add_neg, add_pow]
    have hsum_coeff : ∀ s : Finset ℕ,
        (∑ m ∈ s, (X : ℂ[X]) ^ m * (-C α) ^ (d - m) * (Nat.choose d m : ℂ[X])).coeff (d - 1) =
          ∑ m ∈ s, ((X : ℂ[X]) ^ m * (-C α) ^ (d - m) * (Nat.choose d m : ℂ[X])).coeff (d - 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha _ => simp [Finset.sum_insert ha]
    rw [hsum_coeff]
    rw [Finset.sum_eq_single_of_mem (d - 1) (Finset.mem_range.mpr (by omega))]
    · have hchoose : Nat.choose d (d - 1) = d := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        rw [hm]
        simp
      have hsub1 : d - (d - 1) = 1 := by omega
      rw [hchoose, hsub1, pow_one, mul_comm ((X : ℂ[X]) ^ (d - 1)) (-C α), ← C_neg,
        mul_assoc, Polynomial.coeff_C_mul, mul_comm ((X : ℂ[X]) ^ (d - 1)),
        ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self]
      ring
    · intro i hi hid
      rw [Finset.mem_range] at hi
      by_cases hilt : i < d - 1
      · have hdeg_lt : ((X : ℂ[X]) ^ i * (-C α) ^ (d - i) * (Nat.choose d i : ℂ[X])).natDegree <
            d - 1 := by
          have hC1 : ((-C α) ^ (d - i)).natDegree = 0 := by
            rw [← C_neg, ← C_pow, Polynomial.natDegree_C]
          have hC2 : (Nat.choose d i : ℂ[X]).natDegree = 0 := Polynomial.natDegree_natCast _
          calc ((X : ℂ[X]) ^ i * (-C α) ^ (d - i) * (Nat.choose d i : ℂ[X])).natDegree
              ≤ ((X : ℂ[X]) ^ i * (-C α) ^ (d - i)).natDegree +
                  (Nat.choose d i : ℂ[X]).natDegree := Polynomial.natDegree_mul_le
            _ ≤ ((X : ℂ[X]) ^ i).natDegree + ((-C α) ^ (d - i)).natDegree + 0 := by
                  rw [hC2]
                  exact Nat.add_le_add_right Polynomial.natDegree_mul_le 0
            _ ≤ i := by
                  have hpowX : ((X : ℂ[X]) ^ i).natDegree ≤ i := by simp
                  omega
            _ < d - 1 := hilt
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt
      · have hid' : i = d := by omega
        subst hid'
        simp [show d - 1 ≠ d by omega]
  let q : ℚ := -(F.coeff (d - 1) : ℚ) / ((d : ℚ) * (F.leadingCoeff : ℚ))
  have hlc0 : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF0
  have hdQ0 : (d : ℚ) * (F.leadingCoeff : ℚ) ≠ 0 := by
    positivity [show (0 : ℚ) < d from Nat.cast_pos.mpr hd_pos,
      show (F.leadingCoeff : ℚ) ≠ 0 from Int.cast_ne_zero.mpr hlc0]
  have hα_eq : α = (q : ℂ) := by
    have hdC0 : (d : ℂ) * (F.leadingCoeff : ℂ) ≠ 0 := by
      exact_mod_cast hdQ0
    apply mul_left_cancel₀ hdC0
    have hqC : (q : ℂ) = -(F.coeff (d - 1) : ℂ) / ((d : ℂ) * (F.leadingCoeff : ℂ)) := by
      simp [q]
    rw [hqC, mul_div_cancel₀ _ hdC0]
    linear_combination hcoeff_sub
  let u : ℤ := (q.den : ℤ)
  let v : ℤ := -q.num
  have hu_pos : 0 < u := Nat.cast_pos.mpr q.pos
  have hg : Int.gcd u v = 1 := by
    have hred : q.num.natAbs.Coprime q.den := q.reduced
    have hgcd_nat : Nat.gcd q.den q.num.natAbs = 1 :=
      Nat.coprime_iff_gcd_eq_one.mp hred.symm
    simpa [u, v, Int.gcd] using hgcd_nat
  have hrelC : (F.map (Int.castRingHom ℂ)) * C (u : ℂ) ^ d =
      C (F.leadingCoeff : ℂ) * (C (u : ℂ) * X + C (v : ℂ)) ^ d := by
    have hF_form_d : FC = C (F.leadingCoeff : ℂ) * (X - C α) ^ d := hFC_form
    change FC * C (u : ℂ) ^ d = _
    rw [hF_form_d, hα_eq]
    have huv' : C (u : ℂ) * X + C (v : ℂ) = C (u : ℂ) * (X - C (q : ℂ)) := by
      have hq_rel : (q : ℂ) * (u : ℂ) = (q.num : ℂ) := by
        exact_mod_cast q.mul_den_eq_num
      calc C (u : ℂ) * X + C (v : ℂ)
          = C (u : ℂ) * X - C (q.num : ℂ) := by simp [v, sub_eq_add_neg]
        _ = C (u : ℂ) * X - C ((q : ℂ) * (u : ℂ)) := by rw [← hq_rel]
        _ = C (u : ℂ) * (X - C (q : ℂ)) := by rw [map_mul]; ring
    rw [huv', mul_pow]
    ring
  have hrelZ : F * C u ^ d = C F.leadingCoeff * (C u * X + C v) ^ d := by
    apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    simpa [FC] using hrelC
  have hprim_lin : (C u * X + C v).IsPrimitive := by
    intro r hr
    rcases hr with ⟨P, hP⟩
    have h0 : r ∣ v := by
      have := congrArg (fun Q : ℤ[X] ↦ Q.coeff 0) hP
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
        mul_zero, zero_add, Polynomial.coeff_C_zero] at this
      exact ⟨P.coeff 0, this⟩
    have h1 : r ∣ u := by
      have := congrArg (fun Q : ℤ[X] ↦ Q.coeff 1) hP
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
        mul_one, Polynomial.coeff_C_succ, add_zero] at this
      exact ⟨P.coeff 1, this⟩
    have hdvd_nat : r.natAbs ∣ Int.gcd u v :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr h1) (Int.natAbs_dvd_natAbs.mpr h0)
    rw [hg] at hdvd_nat
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp hdvd_nat)
  have hprim_pow : ((C u * X + C v) ^ d).IsPrimitive := by
    induction d with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact Polynomial.IsPrimitive.mul ih hprim_lin
  have hdvd_lc : u ^ d ∣ F.leadingCoeff := by
    have hcont := congrArg Polynomial.content hrelZ
    rw [← C_pow, Polynomial.content_mul, Polynomial.content_C,
      Polynomial.content_mul, Polynomial.content_C,
      hprim_pow.content_eq_one, mul_one] at hcont
    have h1 : u ^ d ∣ normalize F.leadingCoeff :=
      hcont ▸ dvd_mul_of_dvd_right (dvd_normalize_iff.mpr dvd_rfl) _
    exact dvd_normalize_iff.mp h1
  obtain ⟨c, hc_eq⟩ := hdvd_lc
  rw [hc_eq] at hlc0 hrelZ
  have hc0 : c ≠ 0 := right_ne_zero_of_mul hlc0
  refine ⟨c, u, v, d, hc0, hu_pos, hd_pos, hg, ?_⟩
  have hud0 : C u ^ d ≠ 0 := pow_ne_zero d (Polynomial.C_ne_zero.mpr (by omega))
  apply mul_right_cancel₀ hud0
  calc F * C u ^ d = C (u ^ d * c) * (C u * X + C v) ^ d := hrelZ
    _ = C c * (C u * X + C v) ^ d * C u ^ d := by
          rw [map_mul, C_pow]
          ring

/-- Euler product factor `1 - p^{-(d+1)}` at primes `p ∤ u` and `1` otherwise. -/
noncomputable def eulerFactor (u d p : ℕ) : ℝ :=
  if Nat.Prime p ∧ ¬ p ∣ u then 1 - 1 / (p : ℝ) ^ (d + 1) else 1

/-- The Euler product `∏_{p prime, p ∤ u} (1 - p^{-(d+1)})` converges and is strictly less than
`1` for every `u ≥ 1` and `d ≥ 1`. -/
theorem tprod_eulerFactor_lt_one {u d : ℕ} (hu : 1 ≤ u) (hd : 1 ≤ d) :
    Multipliable (eulerFactor u d) ∧ ∏' p : ℕ, eulerFactor u d p < 1 := by
  let g : ℕ → ℝ := fun p ↦ if Nat.Prime p ∧ ¬ p ∣ u then 1 / (p : ℝ) ^ (d + 1) else 0
  have hg_nonneg : ∀ p : ℕ, 0 ≤ g p := fun p ↦ by
    dsimp [g]
    split_ifs <;> positivity
  have hsum : Summable g := by
    have hsum2 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
    refine Summable.of_nonneg_of_le hg_nonneg (fun n ↦ ?_) hsum2
    dsimp [g]
    split_ifs with h
    · rcases h with ⟨hp, _⟩
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp.one_lt.le
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ hn1 (by omega : 2 ≤ d + 1))
    · positivity
  have hmult : Multipliable (eulerFactor u d) := by
    have h1 : (eulerFactor u d) = fun p ↦ 1 - g p := by
      ext p
      dsimp [eulerFactor, g]
      split_ifs <;> ring
    rw [h1]
    exact multipliable_one_sub_of_summable (by simpa [Real.norm_of_nonneg (hg_nonneg _)] using hsum)
  have hpos : ∀ p : ℕ, 0 < eulerFactor u d p := by
    intro p
    dsimp [eulerFactor]
    split_ifs with h
    · rcases h with ⟨hp, _⟩
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hpow : (2 : ℝ) ≤ (p : ℝ) ^ (d + 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
          _ ≤ (2 : ℝ) ^ (d + 1) :=
              pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          _ ≤ (p : ℝ) ^ (d + 1) :=
              pow_le_pow_left₀ (by norm_num) hp2 (d + 1)
      have hdiv : 1 / (p : ℝ) ^ (d + 1) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hpow
      linarith
    · exact zero_lt_one
  have hle1 : ∀ p : ℕ, eulerFactor u d p ≤ 1 := by
    intro p
    dsimp [eulerFactor]
    split_ifs with h
    · linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) ^ (d + 1) by positivity]
    · exact le_rfl
  obtain ⟨p₀, hp₀_ge, hp₀_prime⟩ := Nat.exists_infinite_primes (u + 1)
  have hp₀_ndvd : ¬ p₀ ∣ u := fun hdvd ↦ by
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hlt1 : eulerFactor u d p₀ < 1 := by
    simp only [eulerFactor, hp₀_prime, hp₀_ndvd, not_false_eq_true, and_self, ↓reduceIte]
    have hp₀_pos : (0 : ℝ) < (p₀ : ℝ) ^ (d + 1) := by
      exact pow_pos (Nat.cast_pos.mpr hp₀_prime.pos) _
    linarith [one_div_pos.mpr hp₀_pos]
  refine ⟨hmult, ?_⟩
  have hprod_le : ∏' p : ℕ, eulerFactor u d p ≤ eulerFactor u d p₀ := by
    refine le_of_tendsto hmult.hasProd ?_
    filter_upwards [eventually_ge_atTop ({p₀} : Finset ℕ)] with s hs
    have hp₀_mem : p₀ ∈ s := hs (Finset.mem_singleton_self p₀)
    have hrest_le : ∏ p ∈ s.erase p₀, eulerFactor u d p ≤ 1 := by
      induction (s.erase p₀) using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha]
        nlinarith [hpos a, hle1 a]
    calc ∏ p ∈ s, eulerFactor u d p
        = eulerFactor u d p₀ * ∏ p ∈ s.erase p₀, eulerFactor u d p :=
          (Finset.mul_prod_erase s (eulerFactor u d) hp₀_mem).symm
      _ ≤ eulerFactor u d p₀ * 1 :=
          mul_le_mul_of_nonneg_left hrest_le (hpos p₀).le
      _ = eulerFactor u d p₀ := mul_one _
  exact lt_of_le_of_lt hprod_le hlt1

end Papers.arxiv_2609_06309
