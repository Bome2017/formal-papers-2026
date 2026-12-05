module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Andrews, Manosij Ghosh Dastidar,
   "The Partition Pairing Theorems I", arXiv:2608.22291, https://arxiv.org/abs/2608.22291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Young.SelfConjugate
public import Papers.arxiv_2608_22291.OverpartitionQuotient

import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Combinatorics.Young.BoxGeneratingSeries
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.PowerSeries.CoeffProd
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Even Principal Hooks and Overpartition Frobenius Representations

This module formalizes the Young-diagram and Frobenius-representation realization of the
overpartition quotient in Section 5 of Andrews--Dastidar ("The overpartition quotient and even
principal hooks"):

- **Predicates and counts**: `HasEvenPrincipalHooksYD`, `HasEvenPrincipalHooks`,
  `even_of_hasEvenPrincipalHooks`, `evenPrincipalHookPartitions m`, `evenPrincipalHookCount d m`,
  and `evenPrincipalHookGF R d`.
- **Theorem (`thm:even-principal-hooks`)**: `evenPrincipalHookGF R 0 = 1`, cleared-denominator and
  inverse forms of `eq:Hd-gf` for `d ≥ 1` via the Frobenius binary-word parity split, plus
  `OverpartitionFrobeniusRep d` and `overpartitionFrobeniusGF_eq_evenPrincipalHookGF`.
- **Corollaries (`cor:even-hooks-overpartitions`, `cor:even-hooks-convolution`)**:
  `card_evenPrincipalHookPartitions` (via terminating $q$-Chu--Vandermonde summation) and
  `card_partition_eq_sum_selfConjugate_mul_evenPrincipalHooks`.

## Source correspondence

Formalizes Equation `(eq:Hd-gf)`, Theorem `thm:even-principal-hooks`, Corollary
`cor:even-hooks-overpartitions`, and Corollary `cor:even-hooks-convolution` of
`main.tex` under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2608_22291

@[simp]
private theorem constantCoeff_qPochhammer_X_X {R : Type*} [CommRing R] (d : ℕ) :
    PowerSeries.constantCoeff
      (TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X d) = 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [TauCeti.qPochhammer_succ, map_mul, ih, map_sub, map_one, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, sub_zero, mul_one]

/-! ### Even Principal-Hook Predicates and Parity Properties -/

/-- A Young diagram `μ` has **even principal hooks** if every main-diagonal hook length
`μ.mainDiagHook i` (`i < μ.durfee`) is even. -/
def HasEvenPrincipalHooksYD (μ : YoungDiagram) : Prop := ∀ i < μ.durfee, Even (μ.mainDiagHook i)

/-- Definitional unfolding of `HasEvenPrincipalHooksYD`. -/
theorem hasEvenPrincipalHooksYD_def (μ : YoungDiagram) :
    HasEvenPrincipalHooksYD μ ↔ ∀ i < μ.durfee, Even (μ.mainDiagHook i) := by rfl

/-- Characterization of `HasEvenPrincipalHooksYD`. -/
@[simp, grind =]
theorem hasEvenPrincipalHooksYD_iff {μ : YoungDiagram} :
    HasEvenPrincipalHooksYD μ ↔ ∀ i < μ.durfee, Even (μ.mainDiagHook i) := by rfl

/-- Constructive decidability of `HasEvenPrincipalHooksYD`. -/
instance instDecidableHasEvenPrincipalHooksYD (μ : YoungDiagram) :
    Decidable (HasEvenPrincipalHooksYD μ) :=
  decidable_of_iff (∀ i : Fin μ.durfee, Even (μ.mainDiagHook i)) <| by
    rw [hasEvenPrincipalHooksYD_iff]; exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.1 i.2⟩

/-- The empty Young diagram has even principal hooks vacuously. -/
theorem hasEvenPrincipalHooksYD_bot : HasEvenPrincipalHooksYD ⊥ := by simp

/-- Transposition preserves the even principal-hook property. -/
theorem hasEvenPrincipalHooksYD_transpose_iff {μ : YoungDiagram} :
    HasEvenPrincipalHooksYD μ.transpose ↔ HasEvenPrincipalHooksYD μ := by simp

/-- Equivalence between `HasEvenPrincipalHooksYD μ` and opposite parity of Frobenius arm and leg
lengths `(μ.frobeniusArm i + μ.frobeniusLeg i) % 2 = 1` for all `i < μ.durfee`. -/
theorem hasEvenPrincipalHooksYD_iff_frobenius {μ : YoungDiagram} :
    HasEvenPrincipalHooksYD μ ↔ ∀ i < μ.durfee, (μ.frobeniusArm i + μ.frobeniusLeg i) % 2 = 1 := by
  simp only [hasEvenPrincipalHooksYD_iff,
    YoungDiagram.mainDiagHook_eq_frobeniusArm_add_frobeniusLeg_add_one]
  refine forall₂_congr fun i _ ↦ ⟨fun ⟨k, hk⟩ ↦ by omega,
    fun h ↦ ⟨(μ.frobeniusArm i + μ.frobeniusLeg i + 1) / 2, by omega⟩⟩

/-- Every Young diagram with even principal hooks has even cell count `μ.card`. -/
theorem even_card_of_hasEvenPrincipalHooksYD {μ : YoungDiagram}
    (hμ : HasEvenPrincipalHooksYD μ) : Even μ.card := by
  rw [μ.card_eq_sum_mainDiagHooks, YoungDiagram.mainDiagHooks_def,
    Finset.sum_image fun _ hi _ hj ↦
      μ.strictAntiOn_mainDiagHook.injOn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)]
  exact Finset.even_sum _ fun i hi ↦ hμ i (Finset.mem_range.mp hi)

/-- An integer partition `p : Nat.Partition n` has **even principal hooks** if its Young diagram
`YoungDiagram.ofPartition p` satisfies `HasEvenPrincipalHooksYD`. -/
def HasEvenPrincipalHooks {n : ℕ} (p : Nat.Partition n) : Prop :=
  HasEvenPrincipalHooksYD (YoungDiagram.ofPartition p)

/-- Definitional unfolding of `HasEvenPrincipalHooks`. -/
theorem hasEvenPrincipalHooks_def {n : ℕ} (p : Nat.Partition n) :
    HasEvenPrincipalHooks p ↔ HasEvenPrincipalHooksYD (YoungDiagram.ofPartition p) := by rfl

/-- Characterization of `HasEvenPrincipalHooks`. -/
@[simp, grind =]
theorem hasEvenPrincipalHooks_iff {n : ℕ} {p : Nat.Partition n} :
    HasEvenPrincipalHooks p ↔ HasEvenPrincipalHooksYD (YoungDiagram.ofPartition p) := by rfl

/-- Constructive decidability of `HasEvenPrincipalHooks`. -/
instance instDecidableHasEvenPrincipalHooks {n : ℕ} (p : Nat.Partition n) :
    Decidable (HasEvenPrincipalHooks p) :=
  decidable_of_iff _ hasEvenPrincipalHooks_iff.symm

/-- The unique partition of `0` has even principal hooks. -/
theorem hasEvenPrincipalHooks_zero (p : Nat.Partition 0) : HasEvenPrincipalHooks p := by
  rw [hasEvenPrincipalHooks_iff, hasEvenPrincipalHooksYD_iff]; intro i hi
  have hsq := (YoungDiagram.ofPartition p).durfee_sq_le_card
  rw [YoungDiagram.card_ofPartition] at hsq; nlinarith

/-- Conjugation preserves `HasEvenPrincipalHooks`. -/
theorem hasEvenPrincipalHooks_conjugate_iff {n : ℕ} {p : Nat.Partition n} :
    HasEvenPrincipalHooks p.conjugate ↔ HasEvenPrincipalHooks p := by
  rw [hasEvenPrincipalHooks_iff, hasEvenPrincipalHooks_iff, YoungDiagram.ofPartition_conjugate,
    hasEvenPrincipalHooksYD_transpose_iff]

/-- Every partition with even principal hooks partitions an even integer `n`. -/
theorem even_of_hasEvenPrincipalHooks {n : ℕ} {p : Nat.Partition n}
    (hp : HasEvenPrincipalHooks p) : Even n := by
  have h := even_card_of_hasEvenPrincipalHooksYD (hasEvenPrincipalHooks_iff.mp hp)
  rwa [YoungDiagram.card_ofPartition] at h

/-! ### Sets `\mathcal{H}_{\mathrm{even}}(2m)`, Counts `H_d(m)`, and Generating Series -/

/-- The finite set `\mathcal{H}_{\mathrm{even}}(2m)` of partitions of `2 * m` whose principal
hooks are all even. -/
def evenPrincipalHookPartitions (m : ℕ) : Finset (Nat.Partition (2 * m)) :=
  Finset.univ.filter HasEvenPrincipalHooks

/-- Definitional unfolding of `evenPrincipalHookPartitions`. -/
theorem evenPrincipalHookPartitions_def (m : ℕ) :
    evenPrincipalHookPartitions m = Finset.univ.filter HasEvenPrincipalHooks := by rfl

/-- Membership characterization for `evenPrincipalHookPartitions`. -/
@[simp, grind =]
theorem mem_evenPrincipalHookPartitions {m : ℕ} {p : Nat.Partition (2 * m)} :
    p ∈ evenPrincipalHookPartitions m ↔ HasEvenPrincipalHooks p := by
  simp [evenPrincipalHookPartitions_def]

/-- Count `H_d(m)` of partitions in `\mathcal{H}_{\mathrm{even}}(2m)` with Durfee size `d`. -/
def evenPrincipalHookCount (d m : ℕ) : ℕ :=
  #{p ∈ evenPrincipalHookPartitions m | (YoungDiagram.ofPartition p).durfee = d}

/-- Definitional unfolding of `evenPrincipalHookCount`. -/
theorem evenPrincipalHookCount_def (d m : ℕ) :
    evenPrincipalHookCount d m =
      #{p ∈ evenPrincipalHookPartitions m | (YoungDiagram.ofPartition p).durfee = d} := by rfl

/-- `H_0(m)` is `1` when `m = 0` and `0` when `m > 0`. -/
theorem evenPrincipalHookCount_zero_left (m : ℕ) :
    evenPrincipalHookCount 0 m = if m = 0 then 1 else 0 := by
  rw [evenPrincipalHookCount_def]; cases m with
  | zero =>
    let p₀ : Nat.Partition (2 * 0) := ⟨∅, by simp, rfl⟩
    have h0 : {p ∈ evenPrincipalHookPartitions 0 | (YoungDiagram.ofPartition p).durfee = 0} =
        {p₀} := by
      ext p; simp only [Finset.mem_filter, mem_evenPrincipalHookPartitions, Finset.mem_singleton]
      refine ⟨fun _ ↦ Nat.Partition.ext (Multiset.eq_zero_of_forall_notMem fun x hx ↦ ?_),
        fun h ↦ h ▸ ⟨hasEvenPrincipalHooks_zero p₀, ?_⟩⟩
      · have hle := Multiset.le_sum_of_mem hx; have hpos := p.parts_pos hx
        rw [p.parts_sum] at hle; omega
      · have hsq := (YoungDiagram.ofPartition p₀).durfee_sq_le_card
        rw [YoungDiagram.card_ofPartition] at hsq; nlinarith
    rw [h0, Finset.card_singleton]; rfl
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hd; have hcard := (YoungDiagram.ofPartition p).card_eq_durfee_add_sum_frobenius
    rw [YoungDiagram.card_ofPartition, hd] at hcard; simp at hcard

/-- `H_d(0)` is `1` when `d = 0` and `0` when `d > 0`. -/
theorem evenPrincipalHookCount_zero_right (d : ℕ) :
    evenPrincipalHookCount d 0 = if d = 0 then 1 else 0 := by
  cases d with
  | zero => exact evenPrincipalHookCount_zero_left 0
  | succ d =>
    simp only [evenPrincipalHookCount_def, Nat.succ_ne_zero, ↓reduceIte, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]; intro p _ hd
    have hsq := (YoungDiagram.ofPartition p).durfee_sq_le_card
    rw [YoungDiagram.card_ofPartition, hd] at hsq; nlinarith

/-- `H_d(m) = 0` whenever `2 * m < d ^ 2`. -/
theorem evenPrincipalHookCount_eq_zero_of_lt {d m : ℕ} (h : 2 * m < d ^ 2) :
    evenPrincipalHookCount d m = 0 := by
  rw [evenPrincipalHookCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p _ hd
  have hsq := (YoungDiagram.ofPartition p).durfee_sq_le_card
  rw [YoungDiagram.card_ofPartition, hd] at hsq; omega

/-- Summing `H_d(m)` over `0 ≤ d ≤ 2 * m` recovers `#\mathcal{H}_{\mathrm{even}}(2m)`. -/
theorem sum_evenPrincipalHookCount_eq_card (m : ℕ) :
    ∑ d ∈ Finset.range (2 * m + 1), evenPrincipalHookCount d m =
      (evenPrincipalHookPartitions m).card := by
  simp_rw [evenPrincipalHookCount_def]; rw [← Finset.card_eq_sum_card_fiberwise]
  intro p _; simp only [Finset.coe_range, Set.mem_Iio]
  have hsq := (YoungDiagram.ofPartition p).durfee_sq_le_card
  rw [YoungDiagram.card_ofPartition] at hsq; nlinarith

/-- Ordinary generating series `∑_{m ≥ 0} H_d(m) X^m ∈ R⟦X⟧` of even-principal-hook partitions
with Durfee size `d`. -/
noncomputable def evenPrincipalHookGF (R : Type*) [Semiring R] (d : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ (evenPrincipalHookCount d m : R)

/-- Definitional unfolding of `evenPrincipalHookGF`. -/
theorem evenPrincipalHookGF_def (R : Type*) [Semiring R] (d : ℕ) :
    evenPrincipalHookGF R d = PowerSeries.mk fun m ↦ (evenPrincipalHookCount d m : R) := by rfl

/-- Coefficient extraction for `evenPrincipalHookGF`. -/
@[simp, grind =]
theorem coeff_evenPrincipalHookGF (R : Type*) [Semiring R] (d m : ℕ) :
    (evenPrincipalHookGF R d).coeff m = (evenPrincipalHookCount d m : R) := by
  exact PowerSeries.coeff_mk m _

/-- Constant coefficient of `evenPrincipalHookGF R d` is `1` if `d = 0` and `0` otherwise. -/
@[simp]
theorem constantCoeff_evenPrincipalHookGF (R : Type*) [Semiring R] (d : ℕ) :
    (evenPrincipalHookGF R d).constantCoeff = if d = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_evenPrincipalHookGF,
    evenPrincipalHookCount_zero_right]; split_ifs <;> simp

/-- Ring homomorphisms commute coefficientwise with `evenPrincipalHookGF`. -/
@[simp]
theorem map_evenPrincipalHookGF {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (d : ℕ) :
    PowerSeries.map φ (evenPrincipalHookGF R d) = evenPrincipalHookGF S d := by ext m; simp

/-- For `d = 0`, `evenPrincipalHookGF R 0 = 1`. -/
@[simp]
theorem evenPrincipalHookGF_zero (R : Type*) [Semiring R] :
    evenPrincipalHookGF R 0 = 1 := by
  ext m; rw [coeff_evenPrincipalHookGF, evenPrincipalHookCount_zero_left, PowerSeries.coeff_one]
  split_ifs <;> simp

/-! ### Frobenius Binary-Word Parity Split and `thm:even-principal-hooks` (`eq:Hd-gf`) -/

private structure EvenHookFrob (d : ℕ) where
  arm : Fin d → ℕ
  leg : Fin d → ℕ
  strictAnti_arm : StrictAnti arm
  strictAnti_leg : StrictAnti leg
  opp_parity : ∀ i : Fin d, (arm i + leg i) % 2 = 1

private def EvenHookFrob.halfWeight {d : ℕ} (x : EvenHookFrob d) : ℕ :=
  d + ∑ i : Fin d, (x.arm i + x.leg i) / 2

private theorem eq_of_strictAnti_of_range_eq {d : ℕ} {f g : Fin d → ℕ}
    (hf : StrictAnti f) (hg : StrictAnti g) (hr : Set.range f = Set.range g) : f = g := by
  ext ⟨k, hk⟩; induction k using Nat.strongRecOn with
  | ind k ih =>
    obtain ⟨⟨m, hm⟩, hgm⟩ := hr ▸ Set.mem_range_self (⟨k, hk⟩ : Fin d)
    rcases lt_trichotomy m k with hmk | rfl | hkm
    · have h1 := ih m hmk hm
      have h2 := hf (Fin.mk_lt_mk.mpr hmk : (⟨m, hm⟩ : Fin d) < ⟨k, hk⟩); omega
    · exact hgm.symm
    · obtain ⟨⟨r, hr'⟩, hfr⟩ := hr.symm ▸ Set.mem_range_self (⟨k, hk⟩ : Fin d)
      have hgk := hg (Fin.mk_lt_mk.mpr hkm : (⟨k, hk⟩ : Fin d) < ⟨m, hm⟩)
      have hrk : r < k := Fin.mk_lt_mk.mp (hf.lt_iff_gt.mp (by omega))
      have hkr : k = r := congrArg Fin.val (hg.injective (hfr.symm.trans (ih r hrk hr'))); omega

private theorem ofPartition_rowLens_eq {n : ℕ} (μ : YoungDiagram) (hc : μ.card = n) :
    YoungDiagram.ofPartition
      ({ parts := μ.rowLens
         parts_pos := fun ha ↦ μ.pos_of_mem_rowLens _ (Multiset.mem_coe.mp ha)
         parts_sum := by rw [Multiset.sum_coe, μ.sum_rowLens_eq_card, hc] } :
        Nat.Partition n) = μ := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_); rw [YoungDiagram.rowLen_ofPartition]
  have hsort : ((μ.rowLens : Multiset ℕ).sort (· ≥ ·)) = μ.rowLens :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ _ _ ↦ by omega) (Multiset.pairwise_sort _ _)
      μ.rowLens_sorted.pairwise (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _))
  rw [hsort, YoungDiagram.getD_rowLens]

private theorem frobeniusArm_ofFrobeniusSets_image {d : ℕ} {a b : Fin d → ℕ}
    (ha : StrictAnti a) (hb : StrictAnti b) :
    (fun i : Fin d ↦ (YoungDiagram.ofFrobeniusSets (Finset.univ.image a) (Finset.univ.image b) (by
      rw [Finset.card_image_of_injective _ ha.injective,
        Finset.card_image_of_injective _ hb.injective])).frobeniusArm i.1) = a := by
  have hcardA : (Finset.univ.image a).card = d := by
    rw [Finset.card_image_of_injective _ ha.injective, Finset.card_univ, Fintype.card_fin]
  have hcardB : (Finset.univ.image b).card = d := by
    rw [Finset.card_image_of_injective _ hb.injective, Finset.card_univ, Fintype.card_fin]
  set μ := YoungDiagram.ofFrobeniusSets (Finset.univ.image a) (Finset.univ.image b)
    (by rw [hcardA, hcardB])
  have hdur : μ.durfee = d := by rw [YoungDiagram.durfee_ofFrobeniusSets, hcardA]
  refine eq_of_strictAnti_of_range_eq
    (fun i j hij ↦ μ.frobeniusArm_lt_frobeniusArm hij (by have := j.2; omega)) ha ?_
  ext x; simp only [Set.mem_range]; constructor
  · rintro ⟨i, rfl⟩
    have hm : μ.frobeniusArm i.1 ∈ μ.frobeniusTop :=
      YoungDiagram.mem_frobeniusTop_iff.mpr ⟨i.1, by have := i.2; omega, rfl⟩
    dsimp only [μ] at hm; rw [YoungDiagram.frobeniusTop_ofFrobeniusSets] at hm; simpa using hm
  · rintro ⟨i, rfl⟩
    have hm : a i ∈ μ.frobeniusTop := by
      dsimp only [μ]; rw [YoungDiagram.frobeniusTop_ofFrobeniusSets]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨k, hk, hka⟩ := YoungDiagram.mem_frobeniusTop_iff.mp hm; exact ⟨⟨k, by omega⟩, hka⟩

private theorem frobeniusLeg_ofFrobeniusSets_image {d : ℕ} {a b : Fin d → ℕ}
    (ha : StrictAnti a) (hb : StrictAnti b) :
    (fun i : Fin d ↦ (YoungDiagram.ofFrobeniusSets (Finset.univ.image a) (Finset.univ.image b) (by
      rw [Finset.card_image_of_injective _ ha.injective,
        Finset.card_image_of_injective _ hb.injective])).frobeniusLeg i.1) = b := by
  have htr : (YoungDiagram.ofFrobeniusSets (Finset.univ.image a) (Finset.univ.image b) (by
      rw [Finset.card_image_of_injective _ ha.injective,
        Finset.card_image_of_injective _ hb.injective])).transpose =
    YoungDiagram.ofFrobeniusSets (Finset.univ.image b) (Finset.univ.image a) (by
      rw [Finset.card_image_of_injective _ hb.injective,
        Finset.card_image_of_injective _ ha.injective]) :=
    YoungDiagram.eq_of_frobeniusTop_eq_and_frobeniusBot_eq (by simp) (by simp)
  simpa [← YoungDiagram.frobeniusArm_transpose, htr] using frobeniusArm_ofFrobeniusSets_image hb ha

private theorem sum_arm_add_leg_of_opp_parity {d : ℕ} (a b : Fin d → ℕ)
    (hopp : ∀ i : Fin d, (a i + b i) % 2 = 1) :
    (∑ i : Fin d, (a i + b i)) = d + 2 * ∑ i : Fin d, (a i + b i) / 2 := by
  have hd : d = ∑ _ : Fin d, 1 := by simp
  conv_rhs => arg 1; rw [hd]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; have h := hopp i; omega

private theorem card_ofFrobeniusSets_evenHook {d m : ℕ}
    (x : {x : EvenHookFrob d // x.halfWeight = m}) :
    (YoungDiagram.ofFrobeniusSets (Finset.univ.image x.1.arm) (Finset.univ.image x.1.leg) (by
      rw [Finset.card_image_of_injective _ x.1.strictAnti_arm.injective,
        Finset.card_image_of_injective _ x.1.strictAnti_leg.injective])).card = 2 * m := by
  set μ := YoungDiagram.ofFrobeniusSets (Finset.univ.image x.1.arm) (Finset.univ.image x.1.leg)
    (by rw [Finset.card_image_of_injective _ x.1.strictAnti_arm.injective,
      Finset.card_image_of_injective _ x.1.strictAnti_leg.injective])
  have hdur : μ.durfee = d := by
    rw [YoungDiagram.durfee_ofFrobeniusSets,
      Finset.card_image_of_injective _ x.1.strictAnti_arm.injective, Finset.card_univ,
      Fintype.card_fin]
  have harm := congrFun (frobeniusArm_ofFrobeniusSets_image x.1.strictAnti_arm x.1.strictAnti_leg)
  have hleg := congrFun (frobeniusLeg_ofFrobeniusSets_image x.1.strictAnti_arm x.1.strictAnti_leg)
  rw [μ.card_eq_durfee_add_sum_frobenius, hdur,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ μ.frobeniusArm i + μ.frobeniusLeg i) d]
  have h1 : ∀ i : Fin d, μ.frobeniusArm i.1 + μ.frobeniusLeg i.1 = x.1.arm i + x.1.leg i :=
    fun i ↦ by rw [harm i, hleg i]
  simp_rw [h1]; rw [sum_arm_add_leg_of_opp_parity _ _ x.1.opp_parity]
  have hw := x.2; dsimp only [EvenHookFrob.halfWeight] at hw; omega

private def evenHookPartitionEquivFrob (d m : ℕ) :
    {p : Nat.Partition (2 * m) //
        HasEvenPrincipalHooks p ∧ (YoungDiagram.ofPartition p).durfee = d} ≃
      {x : EvenHookFrob d // x.halfWeight = m} where
  toFun p :=
    let μ := YoungDiagram.ofPartition p.1
    have hd : μ.durfee = d := p.2.2
    have hopp : ∀ i : Fin d, (μ.frobeniusArm i.1 + μ.frobeniusLeg i.1) % 2 = 1 :=
      fun i ↦ hasEvenPrincipalHooksYD_iff_frobenius.mp
        (hasEvenPrincipalHooks_iff.mp p.2.1) i.1 (by have := i.2; omega)
    ⟨{ arm := fun i ↦ μ.frobeniusArm i.1, leg := fun i ↦ μ.frobeniusLeg i.1
       strictAnti_arm := fun _ j hij ↦ μ.frobeniusArm_lt_frobeniusArm hij (by have := j.2; omega)
       strictAnti_leg := fun _ j hij ↦ μ.frobeniusLeg_lt_frobeniusLeg hij (by have := j.2; omega)
       opp_parity := hopp }, by
      have hcard := μ.card_eq_durfee_add_sum_frobenius
      rw [YoungDiagram.card_ofPartition, hd,
        ← Fin.sum_univ_eq_sum_range (fun i ↦ μ.frobeniusArm i + μ.frobeniusLeg i) d,
        sum_arm_add_leg_of_opp_parity _ _ hopp] at hcard
      dsimp only [EvenHookFrob.halfWeight]; omega⟩
  invFun x :=
    let μ := YoungDiagram.ofFrobeniusSets (Finset.univ.image x.1.arm) (Finset.univ.image x.1.leg)
      (by rw [Finset.card_image_of_injective _ x.1.strictAnti_arm.injective,
        Finset.card_image_of_injective _ x.1.strictAnti_leg.injective])
    have hdur : μ.durfee = d := by
      rw [YoungDiagram.durfee_ofFrobeniusSets,
        Finset.card_image_of_injective _ x.1.strictAnti_arm.injective, Finset.card_univ,
        Fintype.card_fin]
    have harm := congrFun (frobeniusArm_ofFrobeniusSets_image x.1.strictAnti_arm x.1.strictAnti_leg)
    have hleg := congrFun (frobeniusLeg_ofFrobeniusSets_image x.1.strictAnti_arm x.1.strictAnti_leg)
    have hcard : μ.card = 2 * m := card_ofFrobeniusSets_evenHook x
    ⟨{ parts := μ.rowLens
       parts_pos := fun ha ↦ μ.pos_of_mem_rowLens _ (Multiset.mem_coe.mp ha)
       parts_sum := by rw [Multiset.sum_coe, μ.sum_rowLens_eq_card, hcard] },
      ⟨by rw [hasEvenPrincipalHooks_iff, ofPartition_rowLens_eq μ hcard,
            hasEvenPrincipalHooksYD_iff_frobenius, hdur]
          intro i hi; rw [harm ⟨i, hi⟩, hleg ⟨i, hi⟩]; exact x.1.opp_parity ⟨i, hi⟩,
       by rw [ofPartition_rowLens_eq μ hcard, hdur]⟩⟩
  left_inv p := by
    apply Subtype.ext; apply YoungDiagram.ofPartition_injective; dsimp only
    set μ := YoungDiagram.ofPartition p.1
    have hd : μ.durfee = d := p.2.2
    have hopp : ∀ i : Fin d, (μ.frobeniusArm i.1 + μ.frobeniusLeg i.1) % 2 = 1 :=
      fun i ↦ hasEvenPrincipalHooksYD_iff_frobenius.mp
        (hasEvenPrincipalHooks_iff.mp p.2.1) i.1 (by have := i.2; omega)
    let aFn : Fin d → ℕ := fun i ↦ μ.frobeniusArm i.1
    let lFn : Fin d → ℕ := fun i ↦ μ.frobeniusLeg i.1
    have haFn : StrictAnti aFn :=
      fun _ j hij ↦ μ.frobeniusArm_lt_frobeniusArm hij (by have := j.2; omega)
    have hlFn : StrictAnti lFn :=
      fun _ j hij ↦ μ.frobeniusLeg_lt_frobeniusLeg hij (by have := j.2; omega)
    have hcard : (YoungDiagram.ofFrobeniusSets (Finset.univ.image aFn) (Finset.univ.image lFn) (by
        rw [Finset.card_image_of_injective _ haFn.injective,
          Finset.card_image_of_injective _ hlFn.injective])).card = 2 * m := by
      have hc := μ.card_eq_durfee_add_sum_frobenius
      rw [YoungDiagram.card_ofPartition, hd,
        ← Fin.sum_univ_eq_sum_range (fun i ↦ μ.frobeniusArm i + μ.frobeniusLeg i) d,
        sum_arm_add_leg_of_opp_parity _ _ hopp] at hc
      exact card_ofFrobeniusSets_evenHook
        ⟨⟨aFn, lFn, haFn, hlFn, hopp⟩, by dsimp only [EvenHookFrob.halfWeight, aFn, lFn]; omega⟩
    rw [ofPartition_rowLens_eq _ hcard]
    refine YoungDiagram.eq_of_frobeniusTop_eq_and_frobeniusBot_eq ?_ ?_
    · rw [YoungDiagram.frobeniusTop_ofFrobeniusSets, YoungDiagram.frobeniusTop_def, p.2.2]
      ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨i, hi, hia⟩ ↦ ⟨⟨i, hi⟩, hia⟩⟩
    · rw [YoungDiagram.frobeniusBot_ofFrobeniusSets, YoungDiagram.frobeniusBot_def, p.2.2]
      ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨i, hi, hib⟩ ↦ ⟨⟨i, hi⟩, hib⟩⟩
  right_inv x := by
    apply Subtype.ext; dsimp only
    have hμ := ofPartition_rowLens_eq _ (card_ofFrobeniusSets_evenHook x)
    have harm := frobeniusArm_ofFrobeniusSets_image x.1.strictAnti_arm x.1.strictAnti_leg
    have hleg := frobeniusLeg_ofFrobeniusSets_image x.1.strictAnti_arm x.1.strictAnti_leg
    rcases x with ⟨⟨arm, leg, _, _, _⟩, _⟩; congr 1 <;> rw [hμ] <;> assumption

/-! #### Binary-Word Parity Split and Forced-Descent Removal -/

private def stepA {d : ℕ} (ε : Fin d → Bool) (k : ℕ) : ℕ :=
  if h : k + 1 < d then if ε ⟨k, by omega⟩ = true ∧ ε ⟨k + 1, h⟩ = false then 0 else 1 else 0

private def stepB {d : ℕ} (ε : Fin d → Bool) (k : ℕ) : ℕ :=
  if h : k + 1 < d then if ε ⟨k, by omega⟩ = false ∧ ε ⟨k + 1, h⟩ = true then 0 else 1 else 0

private theorem stepA_add_stepB {d : ℕ} (ε : Fin d → Bool) {k : ℕ} (hk : k + 1 < d) :
    stepA ε k + stepB ε k = 1 + if ε ⟨k, by omega⟩ = ε ⟨k + 1, hk⟩ then 1 else 0 := by
  simp only [stepA, stepB, hk, ↓reduceDIte]
  cases ε ⟨k, by omega⟩ <;> cases ε ⟨k + 1, hk⟩ <;> simp

private def tailA {d : ℕ} (ε : Fin d → Bool) (i : Fin d) : ℕ :=
  ∑ k ∈ Finset.Ico i.1 (d - 1), stepA ε k

private def tailB {d : ℕ} (ε : Fin d → Bool) (i : Fin d) : ℕ :=
  ∑ k ∈ Finset.Ico i.1 (d - 1), stepB ε k

private theorem tailA_succ {d : ℕ} (ε : Fin d → Bool) {k : ℕ} (hk : k + 1 < d) :
    tailA ε ⟨k, by omega⟩ = stepA ε k + tailA ε ⟨k + 1, hk⟩ :=
  Finset.sum_eq_sum_Ico_succ_bot (by omega : k < d - 1) (stepA ε)

private theorem tailB_succ {d : ℕ} (ε : Fin d → Bool) {k : ℕ} (hk : k + 1 < d) :
    tailB ε ⟨k, by omega⟩ = stepB ε k + tailB ε ⟨k + 1, hk⟩ :=
  Finset.sum_eq_sum_Ico_succ_bot (by omega : k < d - 1) (stepB ε)

private def agreeWeight {d : ℕ} (ε : Fin d → Bool) : ℕ :=
  ∑ k : Fin (d - 1), if ε ⟨k.1, by omega⟩ = ε ⟨k.1 + 1, by omega⟩ then k.1 + 1 else 0

private theorem sum_tailA_add_tailB {d : ℕ} (hd : 1 ≤ d) (ε : Fin d → Bool) :
    d + ∑ i : Fin d, (tailA ε i + tailB ε i) = (d + 1).choose 2 + agreeWeight ε := by
  have hsum_eq : ∑ i : Fin d, (tailA ε i + tailB ε i) = ∑ k ∈ Finset.range (d - 1),
      (k + 1) * (1 + if h : k + 1 < d then
        if ε ⟨k, by omega⟩ = ε ⟨k + 1, h⟩ then 1 else 0 else 0) := by
    dsimp only [tailA, tailB]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦
      (∑ k ∈ Finset.Ico i (d - 1), stepA ε k) + ∑ k ∈ Finset.Ico i (d - 1), stepB ε k) d]
    simp_rw [← Finset.sum_add_distrib]
    have hstep : ∀ i ∈ Finset.range d, ∑ k ∈ Finset.Ico i (d - 1), (stepA ε k + stepB ε k) =
        ∑ k ∈ Finset.Ico i (d - 1), (1 + if h : k + 1 < d then
          if ε ⟨k, by omega⟩ = ε ⟨k + 1, h⟩ then 1 else 0 else 0) := fun i _ ↦
      Finset.sum_congr rfl fun k hk ↦ by
        have hk1 : k + 1 < d := by have := (Finset.mem_Ico.mp hk).2; omega
        simp only [hk1, ↓reduceDIte]; exact stepA_add_stepB ε hk1
    rw [Finset.sum_congr rfl hstep]
    trans ∑ x ∈ (Finset.range d).sigma (fun i ↦ Finset.Ico i (d - 1)),
        (1 + if h : x.2 + 1 < d then if ε ⟨x.2, by omega⟩ = ε ⟨x.2 + 1, h⟩ then 1 else 0 else 0)
    · rw [Finset.sum_sigma]
    · symm; trans ∑ x ∈ (Finset.range (d - 1)).sigma (fun k ↦ Finset.range (k + 1)),
          (1 + if h : x.1 + 1 < d then if ε ⟨x.1, by omega⟩ = ε ⟨x.1 + 1, h⟩ then 1 else 0 else 0)
      · rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hconst : (∑ _x ∈ Finset.range (k + 1),
            (1 + if h : k + 1 < d then if ε ⟨k, by omega⟩ = ε ⟨k + 1, h⟩ then 1 else 0 else 0)) =
            (k + 1) * (1 + if h : k + 1 < d then
              if ε ⟨k, by omega⟩ = ε ⟨k + 1, h⟩ then 1 else 0 else 0) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        exact hconst.symm
      · refine Finset.sum_bij (fun x _ ↦ (⟨x.2, x.1⟩ : Σ _ : ℕ, ℕ))
          (fun x hx ↦ ?_) (fun x _ y _ hxy ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hx ⊢
          exact ⟨by omega, Nat.lt_succ_iff.mp hx.2, hx.1⟩
        · exact Sigma.ext (eq_of_heq (Sigma.mk.inj hxy).2) (heq_of_eq (Sigma.mk.inj hxy).1)
        · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hy ⊢
          exact ⟨⟨y.2, y.1⟩, ⟨hy.2.2, Nat.lt_succ_of_le hy.2.1⟩, rfl⟩
  rw [hsum_eq]; simp_rw [mul_add, mul_one]; rw [Finset.sum_add_distrib]
  have htri : d + ∑ k ∈ Finset.range (d - 1), (k + 1) = (d + 1).choose 2 := by
    conv_lhs => arg 1; rw [show d = (d - 1) + 1 by omega]
    rw [add_comm ((d - 1) + 1), ← Finset.sum_range_succ (fun k ↦ k + 1) (d - 1),
      show d + 1 = (d - 1) + 2 by omega]
    clear hsum_eq; generalize d - 1 = r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, show r + 1 + 2 = (r + 2) + 1 by omega,
        Nat.choose_succ_succ' (r + 2) 1, Nat.choose_one_right, add_comm ((r + 2).choose 2)]
  rw [← add_assoc, htri]; congr 1; dsimp only [agreeWeight]
  rw [← Fin.sum_univ_eq_sum_range _ (d - 1)]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk1 : k.1 + 1 < d := by omega
  simp only [hk1, ↓reduceDIte]; by_cases h1 : ε ⟨k.1, by omega⟩ = ε ⟨k.1 + 1, hk1⟩ <;> simp [h1]

private theorem div_two_antitone_step {d : ℕ} (x : EvenHookFrob d) {k : ℕ} (hk : k + 1 < d) :
    x.arm ⟨k + 1, hk⟩ / 2 + stepA (fun i ↦ decide (x.arm i % 2 = 1)) k ≤ x.arm ⟨k, by omega⟩ / 2 ∧
    x.leg ⟨k + 1, hk⟩ / 2 + stepB (fun i ↦ decide (x.arm i % 2 = 1)) k ≤
      x.leg ⟨k, by omega⟩ / 2 := by
  have ha := x.strictAnti_arm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k) :
    (⟨k, by omega⟩ : Fin d) < ⟨k + 1, hk⟩)
  have hb := x.strictAnti_leg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k) :
    (⟨k, by omega⟩ : Fin d) < ⟨k + 1, hk⟩)
  have hp1 := x.opp_parity ⟨k, by omega⟩; have hp2 := x.opp_parity ⟨k + 1, hk⟩
  simp only [stepA, stepB, hk, ↓reduceDIte]; split_ifs <;> simp_all <;> omega

private theorem strictAnti_of_succ_lt {d : ℕ} (f : Fin d → ℕ)
    (h : ∀ k (hk : k + 1 < d), f ⟨k + 1, hk⟩ < f ⟨k, by omega⟩) : StrictAnti f := by
  cases d with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ r =>
    exact Fin.strictMono_iff_lt_succ (f := fun i ↦ OrderDual.toDual (f i)).mpr
      fun k ↦ h k.1 k.succ.2

private theorem antitone_of_succ_le {d : ℕ} (f : Fin d → ℕ)
    (h : ∀ k (hk : k + 1 < d), f ⟨k + 1, hk⟩ ≤ f ⟨k, by omega⟩) : Antitone f := by
  cases d with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ r => exact Fin.antitone_iff_succ_le.mpr fun k ↦ h k.1 k.succ.2

private theorem sub_le_sub_of_add_step {a b s t : ℕ} (h : b + s ≤ a) : b - t ≤ a - (s + t) :=
  Nat.sub_le_of_le_add <| by
    rcases le_or_gt (s + t) a with hle | _; · have := Nat.sub_add_cancel hle; omega
    · omega

private theorem tail_le_div_two_and_antitone {d : ℕ} (x : EvenHookFrob d) :
    (∀ i : Fin d, tailA (fun j ↦ decide (x.arm j % 2 = 1)) i ≤ x.arm i / 2) ∧
    (∀ i : Fin d, tailB (fun j ↦ decide (x.arm j % 2 = 1)) i ≤ x.leg i / 2) ∧
    Antitone (fun i : Fin d ↦ x.arm i / 2 - tailA (fun j ↦ decide (x.arm j % 2 = 1)) i) ∧
    Antitone (fun i : Fin d ↦ x.leg i / 2 - tailB (fun j ↦ decide (x.arm j % 2 = 1)) i) := by
  let ε : Fin d → Bool := fun j ↦ decide (x.arm j % 2 = 1)
  have hle : ∀ r (i : Fin d), d - 1 - i.1 = r →
      tailA ε i ≤ x.arm i / 2 ∧ tailB ε i ≤ x.leg i / 2 := by
    intro r; induction r with
    | zero =>
      intro i hr
      have hta : tailA ε i = 0 := by
        dsimp only [tailA]; rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      have htb : tailB ε i = 0 := by
        dsimp only [tailB]; rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      rw [hta, htb]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | succ r ih =>
      intro i hr; have hk : i.1 + 1 < d := by omega
      obtain ⟨iha, ihb⟩ := ih ⟨i.1 + 1, hk⟩ (by change d - 1 - (i.1 + 1) = r; omega)
      obtain ⟨hsa, hsb⟩ := div_two_antitone_step x hk
      rw [tailA_succ ε hk, tailB_succ ε hk, add_comm (stepA ε i.1), add_comm (stepB ε i.1)]
      exact ⟨le_trans (Nat.add_le_add_right iha _) hsa, le_trans (Nat.add_le_add_right ihb _) hsb⟩
  refine ⟨fun i ↦ (hle _ i rfl).1, fun i ↦ (hle _ i rfl).2,
    antitone_of_succ_le _ (fun k hk ↦ ?_), antitone_of_succ_le _ (fun k hk ↦ ?_)⟩
  · change x.arm ⟨k + 1, hk⟩ / 2 - tailA ε ⟨k + 1, hk⟩ ≤ x.arm ⟨k, _⟩ / 2 - tailA ε ⟨k, _⟩
    rw [tailA_succ ε hk]; exact sub_le_sub_of_add_step (div_two_antitone_step x hk).1
  · change x.leg ⟨k + 1, hk⟩ / 2 - tailB ε ⟨k + 1, hk⟩ ≤ x.leg ⟨k, _⟩ / 2 - tailB ε ⟨k, _⟩
    rw [tailB_succ ε hk]; exact sub_le_sub_of_add_step (div_two_antitone_step x hk).2

private def evenHookFrobEquiv (d : ℕ) :
    EvenHookFrob d ≃
      (Fin d → Bool) × {u : Fin d → ℕ // Antitone u} × {v : Fin d → ℕ // Antitone v} where
  toFun x :=
    let ε : Fin d → Bool := fun i ↦ decide (x.arm i % 2 = 1)
    let h := tail_le_div_two_and_antitone x
    ⟨ε, ⟨fun i ↦ x.arm i / 2 - tailA ε i, h.2.2.1⟩, ⟨fun i ↦ x.leg i / 2 - tailB ε i, h.2.2.2⟩⟩
  invFun y :=
    { arm := fun i ↦ 2 * (y.2.1.1 i + tailA y.1 i) + if y.1 i then 1 else 0
      leg := fun i ↦ 2 * (y.2.2.1 i + tailB y.1 i) + if y.1 i then 0 else 1
      strictAnti_arm := strictAnti_of_succ_lt _ fun k hk ↦ by
        have hu := y.2.1.2 (Fin.le_iff_val_le_val.mpr (Nat.le_succ k) :
          (⟨k, by omega⟩ : Fin d) ≤ ⟨k + 1, hk⟩)
        have hti := tailA_succ y.1 hk; simp only [stepA, hk, ↓reduceDIte] at hti
        cases h1 : y.1 ⟨k, by omega⟩ <;> cases h2 : y.1 ⟨k + 1, hk⟩ <;>
          simp [h1, h2] at hti ⊢ <;> omega
      strictAnti_leg := strictAnti_of_succ_lt _ fun k hk ↦ by
        have hv := y.2.2.2 (Fin.le_iff_val_le_val.mpr (Nat.le_succ k) :
          (⟨k, by omega⟩ : Fin d) ≤ ⟨k + 1, hk⟩)
        have hti := tailB_succ y.1 hk; simp only [stepB, hk, ↓reduceDIte] at hti
        cases h1 : y.1 ⟨k, by omega⟩ <;> cases h2 : y.1 ⟨k + 1, hk⟩ <;>
          simp [h1, h2] at hti ⊢ <;> omega
      opp_parity := fun i ↦ by cases y.1 i <;> simp }
  left_inv x := by
    have h := tail_le_div_two_and_antitone x
    cases x with | mk arm leg ha hb hopp =>
    dsimp only at h ⊢; congr 1
    · ext i; have hta := h.1 i; by_cases hpar : arm i % 2 = 1 <;> simp [hpar] <;> omega
    · ext i; have htb := h.2.1 i; have ho := hopp i
      by_cases hpar : arm i % 2 = 1 <;> simp [hpar] <;> omega
  right_inv := fun ⟨ε, ⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ by
    have hpar : (fun i : Fin d ↦
        decide ((2 * (u i + tailA ε i) + if ε i = true then 1 else 0) % 2 = 1)) = ε := by
      ext j; cases ε j <;> simp
    refine Prod.ext hpar (Prod.ext (Subtype.ext (funext fun i ↦ ?_))
      (Subtype.ext (funext fun i ↦ ?_)))
    · change (2 * (u i + tailA ε i) + if ε i = true then 1 else 0) / 2 - tailA _ i = u i
      rw [hpar]; rcases Bool.eq_false_or_eq_true (ε i) with hε | hε <;> simp [hε]; omega
    · change (2 * (v i + tailB ε i) + if ε i = true then 0 else 1) / 2 - tailB _ i = v i
      rw [hpar]; rcases Bool.eq_false_or_eq_true (ε i) with hε | hε <;> simp [hε]; omega

private theorem halfWeight_evenHookFrobEquiv_symm {d : ℕ} (hd : 1 ≤ d)
    (y : (Fin d → Bool) × {u : Fin d → ℕ // Antitone u} × {v : Fin d → ℕ // Antitone v}) :
    ((evenHookFrobEquiv d).symm y).halfWeight =
      (d + 1).choose 2 + agreeWeight y.1 + (∑ i : Fin d, y.2.1.1 i) + ∑ i : Fin d, y.2.2.1 i := by
  dsimp only [EvenHookFrob.halfWeight, evenHookFrobEquiv, Equiv.coe_fn_symm_mk]
  have hsum : ∑ i : Fin d, ((2 * (y.2.1.1 i + tailA y.1 i) + if y.1 i then 1 else 0) +
        (2 * (y.2.2.1 i + tailB y.1 i) + if y.1 i then 0 else 1)) / 2 =
      (∑ i : Fin d, (tailA y.1 i + tailB y.1 i)) + (∑ i : Fin d, y.2.1.1 i) +
        ∑ i : Fin d, y.2.2.1 i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; cases y.1 i <;> simp <;> omega
  rw [hsum, ← add_assoc, ← add_assoc, sum_tailA_add_tailB hd y.1]

private instance instFiniteColLenLeCard (d c : ℕ) :
    Finite {μ : YoungDiagram // μ.colLen 0 ≤ d ∧ μ.card = c} := by
  have : Finite {μ : YoungDiagram // μ.card = c} :=
    Finite.of_equiv c.Partition YoungDiagram.equivPartition.symm
  exact Finite.of_injective
    (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ d ∧ μ.card = c} ↦
      (⟨μ.1, μ.2.2⟩ : {μ : YoungDiagram // μ.card = c}))
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

private noncomputable def boundedColSeries (R : Type*) [Semiring R] (d : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ (Nat.card {μ : YoungDiagram // μ.colLen 0 ≤ d ∧ μ.card = k} : R)

private theorem boundedColSeries_mul_qPochhammer (R : Type*) [CommRing R] (d : ℕ) :
    boundedColSeries R d * TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X d = 1 := by
  simpa [boundedColSeries] using PowerSeries.powerSeriesMk_colLen_le_nat_mul_qPochhammer R le_rfl d

private theorem antitone_ofRowLens_equiv {R : Type*} [CommRing R] {α : Type*} [Fintype α]
    (d m : ℕ) (w : α → ℕ) :
    (Nat.card {y : α × {u : Fin d → ℕ // Antitone u} × {v : Fin d → ℕ // Antitone v} //
        w y.1 + (∑ i : Fin d, y.2.1.1 i) + (∑ i : Fin d, y.2.2.1 i) = m} : R) =
      ((∑ a : α, (PowerSeries.X : R⟦X⟧) ^ w a) *
        (boundedColSeries R d * boundedColSeries R d)).coeff m := by
  let antEquiv : {u : Fin d → ℕ // Antitone u} ≃ {μ : YoungDiagram // μ.colLen 0 ≤ d} :=
    { toFun := fun u ↦ ⟨YoungDiagram.ofRowLensFin u.1 u.2,
        YoungDiagram.colLen_zero_ofRowLensFin_le u.1 u.2⟩
      invFun := fun μ ↦ ⟨fun i : Fin d ↦ μ.1.rowLen i, fun _ _ hij ↦ μ.1.rowLen_anti _ _ hij⟩
      left_inv := fun u ↦ Subtype.ext (funext fun i ↦ YoungDiagram.rowLen_ofRowLensFin u.1 u.2 i)
      right_inv := fun μ ↦ Subtype.ext (YoungDiagram.ofRowLensFin_rowLen μ.1 μ.2) }
  let cB : {μ : YoungDiagram // μ.colLen 0 ≤ d} → ℕ := fun b ↦ b.1.card
  let subEq (k : ℕ) : {b : {μ : YoungDiagram // μ.colLen 0 ≤ d} // cB b = k} ≃
      {μ : YoungDiagram // μ.colLen 0 ≤ d ∧ μ.card = k} :=
    ⟨fun ⟨⟨μ, h1⟩, h2⟩ ↦ ⟨μ, h1, h2⟩, fun ⟨μ, h1, h2⟩ ↦ ⟨⟨μ, h1⟩, h2⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  have _ (k : ℕ) : Finite {b : {μ : YoungDiagram // μ.colLen 0 ≤ d} // cB b = k} :=
    Finite.of_equiv _ (subEq k).symm
  have heq1 : Nat.card {y : α × {u : Fin d → ℕ // Antitone u} × {v : Fin d → ℕ // Antitone v} //
        w y.1 + (∑ i : Fin d, y.2.1.1 i) + (∑ i : Fin d, y.2.2.1 i) = m} =
      Nat.card {z : α × {μ : YoungDiagram // μ.colLen 0 ≤ d} ×
        {μ : YoungDiagram // μ.colLen 0 ≤ d} // w z.1 + cB z.2.1 + cB z.2.2 = m} := by
    refine Nat.card_congr (Equiv.subtypeEquiv
      ((Equiv.refl α).prodCongr (antEquiv.prodCongr antEquiv)) fun ⟨a, u, v⟩ ↦ ?_)
    have hu : cB (antEquiv u) = ∑ i : Fin d, u.1 i := YoungDiagram.card_ofRowLensFin u.1 u.2
    have hv : cB (antEquiv v) = ∑ i : Fin d, v.1 i := YoungDiagram.card_ofRowLensFin v.1 v.2
    change w a + (∑ i : Fin d, u.1 i) + (∑ i : Fin d, v.1 i) = m ↔
      w a + cB (antEquiv u) + cB (antEquiv v) = m; rw [hu, hv]
  let sigEq : {z : α × {μ : YoungDiagram // μ.colLen 0 ≤ d} ×
        {μ : YoungDiagram // μ.colLen 0 ≤ d} // w z.1 + cB z.2.1 + cB z.2.2 = m} ≃
      Σ p : α × Fin (m + 1) × Fin (m + 1), { _x : Unit // w p.1 + p.2.1.1 + p.2.2.1 = m } ×
        {b₁ : _ // cB b₁ = p.2.1.1} × {b₂ : _ // cB b₂ = p.2.2.1} :=
    { toFun := fun ⟨⟨a, b₁, b₂⟩, hw⟩ ↦
        have hw' : w a + cB b₁ + cB b₂ = m := hw
        ⟨(a, ⟨cB b₁, by omega⟩, ⟨cB b₂, by omega⟩), ⟨(), hw'⟩, ⟨b₁, rfl⟩, ⟨b₂, rfl⟩⟩
      invFun := fun ⟨⟨a, _, _⟩, ⟨(), hw⟩, ⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ ↦
        ⟨(a, b₁, b₂), by change w a + cB b₁ + cB b₂ = m; rw [hb₁, hb₂]; exact hw⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, ⟨_, _⟩, ⟨_, _⟩⟩, ⟨(), _⟩, ⟨_, hb₁⟩, ⟨_, hb₂⟩⟩ ↦ by
        dsimp only at hb₁ hb₂; subst hb₁; subst hb₂; rfl }
  rw [heq1, Nat.card_congr sigEq, Nat.card_sigma, Fintype.sum_prod_type, Finset.sum_mul, map_sum,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [Fintype.sum_prod_type, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (boundedColSeries R d).coeff i * (boundedColSeries R d).coeff j) (m - w a)]
    have hinner : ∀ a1 : Fin (m + 1),
        (∑ b1 : Fin (m + 1), Nat.card ({ _x : Unit // w a + a1.1 + b1.1 = m } ×
          {b : _ // cB b = a1.1} × {b : _ // cB b = b1.1})) =
        if a1.1 ≤ m - w a then Nat.card {μ : YoungDiagram // μ.colLen 0 ≤ d ∧ μ.card = a1.1} *
          Nat.card {ν : YoungDiagram // ν.colLen 0 ≤ d ∧ ν.card = m - w a - a1.1} else 0 := by
      intro a1; split_ifs with ha
      · let b₀ : Fin (m + 1) := ⟨m - w a - a1.1, by omega⟩
        rw [Finset.sum_eq_single b₀]
        · have _ : Unique { _x : Unit // w a + a1.1 + b₀.1 = m } :=
            { default := ⟨(), by dsimp [b₀]; omega⟩, uniq := fun ⟨(), _⟩ ↦ rfl }
          rw [Nat.card_prod, Nat.card_unique, one_mul, Nat.card_prod, Nat.card_congr (subEq _),
            Nat.card_congr (subEq _)]
        · intro b1 _ hne
          have hemp : IsEmpty { _x : Unit // w a + a1.1 + b1.1 = m } :=
            ⟨fun ⟨_, h⟩ ↦ hne (Fin.ext (by dsimp [b₀]; omega))⟩
          rw [Nat.card_prod, Nat.card_eq_zero.mpr (Or.inl hemp), zero_mul]
        · exact fun hnot ↦ absurd (Finset.mem_univ b₀) hnot
      · refine Finset.sum_eq_zero fun b1 _ ↦ ?_
        have hemp : IsEmpty { _x : Unit // w a + a1.1 + b1.1 = m } := ⟨fun ⟨_, h⟩ ↦ ha (by omega)⟩
        rw [Nat.card_prod, Nat.card_eq_zero.mpr (Or.inl hemp), zero_mul]
    simp_rw [hinner]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k ≤ m - w a then
      Nat.card {μ : YoungDiagram // μ.colLen 0 ≤ d ∧ μ.card = k} *
        Nat.card {ν : YoungDiagram // ν.colLen 0 ≤ d ∧ ν.card = m - w a - k} else 0) (m + 1),
      ← Finset.sum_filter]
    have hflt : (Finset.range (m + 1)).filter (fun k ↦ k ≤ m - w a) = Finset.range (m - w a + 1) :=
      by ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hflt, Nat.cast_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.cast_mul, boundedColSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  · have hzero : (∑ b1 : Fin (m + 1) × Fin (m + 1),
        Nat.card ({ _x : Unit // w a + b1.1.1 + b1.2.1 = m } ×
          {b₁ : _ // cB b₁ = b1.1.1} × {b₂ : _ // cB b₂ = b1.2.1})) = 0 := by
      refine Finset.sum_eq_zero fun b1 _ ↦ ?_
      have hemp : IsEmpty { _x : Unit // w a + b1.1.1 + b1.2.1 = m } :=
        ⟨fun ⟨_, h⟩ ↦ hle (by omega)⟩
      rw [Nat.card_prod, Nat.card_eq_zero.mpr (Or.inl hemp), zero_mul]
    exact (congrArg Nat.cast hzero).trans Nat.cast_zero

private def finBoolBuild {r : ℕ} (b₀ : Bool) (δ : Fin r → Bool) : (i : ℕ) → i < r + 1 → Bool
  | 0, _ => b₀
  | i + 1, hi =>
    let prev := finBoolBuild b₀ δ i (by omega)
    if δ ⟨i, Nat.lt_of_succ_lt_succ hi⟩ then prev else !prev

private def finBoolSuccEquiv (r : ℕ) : (Fin (r + 1) → Bool) ≃ Bool × (Fin r → Bool) where
  toFun ε := (ε 0, fun k : Fin r ↦ decide (ε k.castSucc = ε k.succ))
  invFun p i := finBoolBuild p.1 p.2 i.1 i.2
  left_inv ε := by
    ext ⟨i, hi⟩; induction i with
    | zero => rfl
    | succ i ih =>
      have hi' : i < r := Nat.lt_of_succ_lt_succ hi
      have hih := ih (Nat.lt_succ_of_lt hi')
      dsimp only [Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, finBoolBuild] at hih ⊢; rw [hih]
      cases h1 : ε ⟨i, Nat.lt_succ_of_lt hi'⟩ <;>
        cases h2 : ε ⟨i + 1, hi⟩ <;> simp [Fin.castSucc, Fin.succ, h1, h2]
  right_inv := fun ⟨b₀, δ⟩ ↦ by
    ext1; · rfl
    ext ⟨k, hk⟩
    change decide (finBoolBuild b₀ δ k (Nat.lt_succ_of_lt hk) =
      if δ ⟨k, hk⟩ then finBoolBuild b₀ δ k (Nat.lt_succ_of_lt hk)
      else !finBoolBuild b₀ δ k (Nat.lt_succ_of_lt hk)) = δ ⟨k, hk⟩
    generalize finBoolBuild b₀ δ k (Nat.lt_succ_of_lt hk) = b
    cases b <;> cases δ ⟨k, hk⟩ <;> rfl

private def finBoolConsEquiv (m : ℕ) : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) where
  toFun δ := (δ 0, fun k ↦ δ k.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv _ := funext (Fin.cases rfl fun _ ↦ rfl)
  right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)

private theorem sum_pow_shift_finBool {R : Type*} [CommRing R] (q : R) (m s : ℕ) :
    (∑ δ : Fin m → Bool, q ^ (∑ k : Fin m, if δ k then k.1 + s else 0)) =
      TauCeti.qPochhammer (-q ^ s) q m := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [Fintype.sum_equiv (finBoolConsEquiv m) _ (fun p : Bool × (Fin m → Bool) ↦
        q ^ ((if p.1 then s else 0) + ∑ k : Fin m, if p.2 k then k.1 + (s + 1) else 0)) ?_,
      Fintype.sum_prod_type]
    · simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, pow_zero, one_mul, pow_add,
        ← Finset.mul_sum]
      rw [ih (s + 1), TauCeti.qPochhammer_succ_left (-q ^ s) q m, pow_succ q s]; ring_nf
    · intro δ; congr 1; rw [Fin.sum_univ_succ]
      refine congrArg₂ (· + ·)
        (by change (if δ 0 = true then (0 : ℕ) + s else 0) = if δ 0 = true then s else 0; simp)
        (Finset.sum_congr rfl fun k _ ↦ ?_)
      change (if δ k.succ = true then (k.1 + 1) + s else 0) =
        if δ k.succ = true then k.1 + (s + 1) else 0
      cases δ k.succ <;> simp; omega

private theorem sum_pow_agreeWeight {R : Type*} [CommRing R] (q : R) (r : ℕ) :
    ∑ ε : Fin (r + 1) → Bool, q ^ agreeWeight ε = 2 * TauCeti.qPochhammer (-q) q r := by
  rw [Fintype.sum_equiv (finBoolSuccEquiv r) _
    (fun p : Bool × (Fin r → Bool) ↦ (q : R) ^ (∑ k : Fin r, if p.2 k then k.1 + 1 else 0)) ?_,
    Fintype.sum_prod_type, Fintype.sum_bool, ← two_mul, sum_pow_shift_finBool]
  · simp
  · intro ε; congr 1; dsimp only [agreeWeight, finBoolSuccEquiv]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : ε ⟨k.1, by omega⟩ = ε k.castSucc := rfl
    have h2 : ε ⟨k.1 + 1, by omega⟩ = ε k.succ := rfl
    rw [h1, h2]; by_cases heq : ε k.castSucc = ε k.succ <;> simp [heq]

private theorem coeff_evenPrincipalHookGF_eq_coeff_mul {R : Type*} [CommRing R] (r m : ℕ) :
    (evenPrincipalHookGF R (r + 1)).coeff m =
      ((∑ ε : Fin (r + 1) → Bool, (PowerSeries.X : R⟦X⟧) ^ ((r + 2).choose 2 + agreeWeight ε)) *
        (boundedColSeries R (r + 1) * boundedColSeries R (r + 1))).coeff m := by
  rw [coeff_evenPrincipalHookGF, evenPrincipalHookCount_def, ← Fintype.card_coe,
    ← Nat.card_eq_fintype_card]
  have h1 : Nat.card {p ∈ evenPrincipalHookPartitions m |
        (YoungDiagram.ofPartition p).durfee = r + 1} =
      Nat.card {y : (Fin (r + 1) → Bool) × {u : Fin (r + 1) → ℕ // Antitone u} ×
        {v : Fin (r + 1) → ℕ // Antitone v} // ((r + 2).choose 2 + agreeWeight y.1) +
          (∑ i : Fin (r + 1), y.2.1.1 i) + (∑ i : Fin (r + 1), y.2.2.1 i) = m} := by
    refine Nat.card_congr (((Equiv.subtypeEquivRight fun p ↦ ?_).trans
      (evenHookPartitionEquivFrob (r + 1) m)).trans
      (Equiv.subtypeEquiv (evenHookFrobEquiv (r + 1)) fun x ↦ ?_))
    · simp only [Finset.mem_filter, mem_evenPrincipalHookPartitions, and_comm]
    · have hy := halfWeight_evenHookFrobEquiv_symm (by omega : 1 ≤ r + 1)
        (evenHookFrobEquiv (r + 1) x)
      rw [Equiv.symm_apply_apply] at hy; rw [hy]
  rw [h1]; exact antitone_ofRowLens_equiv (r + 1) m (fun ε ↦ (r + 2).choose 2 + agreeWeight ε)

/-- Identity `2 * (-X; X)_{d - 1} = (-1; X)_d` for `1 ≤ d` in `R⟦X⟧`. -/
theorem two_mul_qPochhammer_neg_X_eq (R : Type*) [CommRing R] {d : ℕ} (hd : 1 ≤ d) :
    2 * TauCeti.qPochhammer (-PowerSeries.X : R⟦X⟧) PowerSeries.X (d - 1) =
      TauCeti.qPochhammer (-1 : R⟦X⟧) PowerSeries.X d := by
  conv_rhs => rw [show d = (d - 1) + 1 by omega, TauCeti.qPochhammer_succ_left]
  ring_nf

private theorem two_mul_qPochhammer_mul_boundedColSeries_sq (R : Type*) [CommRing R] (r : ℕ) :
    (2 * PowerSeries.X ^ ((r + 2).choose 2) *
        TauCeti.qPochhammer (-PowerSeries.X : R⟦X⟧) PowerSeries.X r *
        (boundedColSeries R (r + 1) * boundedColSeries R (r + 1))) *
      TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (r + 1) ^ 2 =
    2 * PowerSeries.X ^ ((r + 2).choose 2) *
      TauCeti.qPochhammer (-PowerSeries.X : R⟦X⟧) PowerSeries.X r := by
  have hb := boundedColSeries_mul_qPochhammer R (r + 1)
  have h1 : (boundedColSeries R (r + 1) * boundedColSeries R (r + 1)) *
      TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (r + 1) ^ 2 = 1 := by
    calc (boundedColSeries R (r + 1) * boundedColSeries R (r + 1)) *
            TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (r + 1) ^ 2
        = (boundedColSeries R (r + 1) * TauCeti.qPochhammer PowerSeries.X PowerSeries.X (r + 1)) *
          (boundedColSeries R (r + 1) * TauCeti.qPochhammer PowerSeries.X PowerSeries.X (r + 1)) :=
            by rw [sq]; ring
      _ = 1 := by rw [hb, mul_one]
  rw [mul_assoc, h1, mul_one]

/-- **Even principal-hook generating function** (cleared-denominator form): over any commutative
ring `R` and for every `1 ≤ d`,
`evenPrincipalHookGF R d * (X; X)_d ^ 2 = 2 * X ^ (d + 1).choose 2 * (-X; X)_{d - 1}`. -/
theorem evenPrincipalHookGF_mul_qPochhammer (R : Type*) [CommRing R] {d : ℕ} (hd : 1 ≤ d) :
    evenPrincipalHookGF R d * TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X d ^ 2 =
      2 * PowerSeries.X ^ ((d + 1).choose 2) *
        TauCeti.qPochhammer (-PowerSeries.X : R⟦X⟧) PowerSeries.X (d - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 := ⟨d - 1, by omega⟩
  have hgf : evenPrincipalHookGF R (r + 1) =
      (∑ ε : Fin (r + 1) → Bool, (PowerSeries.X : R⟦X⟧) ^ ((r + 2).choose 2 + agreeWeight ε)) *
        (boundedColSeries R (r + 1) * boundedColSeries R (r + 1)) := by
    ext m; exact coeff_evenPrincipalHookGF_eq_coeff_mul r m
  have hsum : (∑ ε : Fin (r + 1) → Bool,
        (PowerSeries.X : R⟦X⟧) ^ ((r + 2).choose 2 + agreeWeight ε)) =
      2 * PowerSeries.X ^ ((r + 2).choose 2) *
        TauCeti.qPochhammer (-PowerSeries.X : R⟦X⟧) PowerSeries.X r := by
    simp_rw [pow_add]
    rw [← Finset.mul_sum, sum_pow_agreeWeight, ← mul_assoc, mul_comm _ (2 : R⟦X⟧)]
  rw [hgf, hsum, Nat.add_sub_cancel]; exact two_mul_qPochhammer_mul_boundedColSeries_sq R r

/-- Unified cleared-denominator identity for `evenPrincipalHookGF R d` valid for all `d : ℕ`:
`evenPrincipalHookGF R d * (X; X)_d ^ 2 = X ^ ((d + 1).choose 2) * (-1; X)_d`. -/
theorem evenPrincipalHookGF_mul_qPochhammer_all (R : Type*) [CommRing R] (d : ℕ) :
    evenPrincipalHookGF R d * TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X d ^ 2 =
      PowerSeries.X ^ ((d + 1).choose 2) * TauCeti.qPochhammer (-1 : R⟦X⟧) PowerSeries.X d := by
  cases d with
  | zero => simp
  | succ r =>
    rw [evenPrincipalHookGF_mul_qPochhammer R (Nat.succ_pos r),
      ← two_mul_qPochhammer_neg_X_eq R (Nat.succ_pos r)]; simp only [Nat.succ_sub_one]; ring

/-- **Even principal-hook generating function** (`Ring.inverse` quotient form): over any
commutative ring `R` and for `1 ≤ d`, `evenPrincipalHookGF R d` equals
`2 * X ^ (d + 1).choose 2 * (-X; X)_{d - 1} * Ring.inverse ((X; X)_d ^ 2)`. -/
theorem evenPrincipalHookGF_eq_mul_ringInverse (R : Type*) [CommRing R] {d : ℕ} (hd : 1 ≤ d) :
    evenPrincipalHookGF R d = 2 * PowerSeries.X ^ ((d + 1).choose 2) *
      TauCeti.qPochhammer (-PowerSeries.X : R⟦X⟧) PowerSeries.X (d - 1) *
      Ring.inverse (TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X d ^ 2) := by
  have hu : IsUnit (TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X d ^ 2) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  rw [← evenPrincipalHookGF_mul_qPochhammer R hd, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

/-- **Even principal-hook generating function** (field inverse form): over any field `K` and for
`1 ≤ d`, `evenPrincipalHookGF K d = 2 * X ^ (d + 1).choose 2 * (-X; X)_{d - 1} * ((X; X)_d ^ 2)⁻¹`.
-/
theorem evenPrincipalHookGF_eq_mul_inv (K : Type*) [Field K] {d : ℕ} (hd : 1 ≤ d) :
    evenPrincipalHookGF K d = 2 * PowerSeries.X ^ ((d + 1).choose 2) *
      TauCeti.qPochhammer (-PowerSeries.X : K⟦X⟧) PowerSeries.X (d - 1) *
      (TauCeti.qPochhammer (PowerSeries.X : K⟦X⟧) PowerSeries.X d ^ 2)⁻¹ := by
  have hc : PowerSeries.constantCoeff
      (TauCeti.qPochhammer (PowerSeries.X : K⟦X⟧) PowerSeries.X d ^ 2) ≠ 0 := by simp
  rw [← evenPrincipalHookGF_mul_qPochhammer K hd, mul_assoc, PowerSeries.mul_inv_cancel _ hc,
    mul_one]

/-! ### Overpartition Frobenius Representations (`thm:even-principal-hooks`, Part 2) -/

/-- Standard `d`-column Frobenius representation of an overpartition (Lovejoy 2005). -/
@[ext]
structure OverpartitionFrobeniusRep (d : ℕ) where
  /-- Strictly decreasing top row of `d` distinct nonnegative integers. -/
  top : Fin d → ℕ
  /-- Weakly decreasing bottom row of `d` nonnegative parts. -/
  bot : Fin d → ℕ
  /-- Subset of distinct bottom-row part values whose first occurrence is overlined. -/
  overlined : Finset ℕ
  /-- Strict decrease of `top`. -/
  strictAnti_top : StrictAnti top
  /-- Weak decrease of `bot`. -/
  antitone_bot : Antitone bot
  /-- Every overlined value occurs in `bot`. -/
  overlined_subset : overlined ⊆ Finset.univ.image bot
  deriving DecidableEq

/-- Weight `d + ∑ i, rep.top i + ∑ i, rep.bot i` of an `OverpartitionFrobeniusRep d`. -/
def OverpartitionFrobeniusRep.weight {d : ℕ} (rep : OverpartitionFrobeniusRep d) : ℕ :=
  d + (∑ i : Fin d, rep.top i) + ∑ i : Fin d, rep.bot i

/-- Definitional unfolding of `OverpartitionFrobeniusRep.weight`. -/
theorem OverpartitionFrobeniusRep.weight_def {d : ℕ} (rep : OverpartitionFrobeniusRep d) :
    rep.weight = d + (∑ i : Fin d, rep.top i) + ∑ i : Fin d, rep.bot i := by rfl

private instance instFiniteOverpartitionFrobeniusRepWeight (d m : ℕ) :
    Finite {rep : OverpartitionFrobeniusRep d // rep.weight = m} := by
  let emb : {rep : OverpartitionFrobeniusRep d // rep.weight = m} →
      (Fin d → Fin (m + 1)) × (Fin d → Fin (m + 1)) × Finset (Fin (m + 1)) := fun r ↦
    (fun i ↦ ⟨r.1.top i, Nat.lt_succ_of_le (by
      have := Finset.single_le_sum (f := r.1.top) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hw := r.2; rw [OverpartitionFrobeniusRep.weight_def] at hw; omega)⟩,
     fun i ↦ ⟨r.1.bot i, Nat.lt_succ_of_le (by
      have := Finset.single_le_sum (f := r.1.bot) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hw := r.2; rw [OverpartitionFrobeniusRep.weight_def] at hw; omega)⟩,
     r.1.overlined.attach.image fun x ↦ ⟨x.1, Nat.lt_succ_of_le (by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (r.1.overlined_subset x.2)
      have := Finset.single_le_sum (f := r.1.bot) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hw := r.2; rw [OverpartitionFrobeniusRep.weight_def] at hw; omega)⟩)
  refine Finite.of_injective emb fun r₁ r₂ h ↦ Subtype.ext <| by
    have hmem : ∀ (r : {rep : OverpartitionFrobeniusRep d // rep.weight = m}) (y : ℕ),
        y ∈ (emb r).2.2.image Fin.val ↔ y ∈ r.1.overlined := fun r y ↦ by simp [emb]
    ext1
    · ext i; exact congrArg Fin.val (congrFun (Prod.mk.inj h).1 i)
    · ext i; exact congrArg Fin.val (congrFun (Prod.mk.inj (Prod.mk.inj h).2).1 i)
    · ext y; rw [← hmem r₁ y, ← hmem r₂ y, h]

/-- Number of `d`-column overpartition Frobenius representations of weight `m`. -/
noncomputable def overpartitionFrobeniusCount (d m : ℕ) : ℕ :=
  Nat.card {rep : OverpartitionFrobeniusRep d // rep.weight = m}

/-- Definitional unfolding of `overpartitionFrobeniusCount`. -/
theorem overpartitionFrobeniusCount_def (d m : ℕ) :
    overpartitionFrobeniusCount d m =
      Nat.card {rep : OverpartitionFrobeniusRep d // rep.weight = m} := by rfl

/-- Generating series `∑_{m ≥ 0} overpartitionFrobeniusCount d m X^m ∈ R⟦X⟧` of `d`-column
overpartition Frobenius representations. -/
noncomputable def overpartitionFrobeniusGF (R : Type*) [Semiring R] (d : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ (overpartitionFrobeniusCount d m : R)

/-- Definitional unfolding of `overpartitionFrobeniusGF`. -/
theorem overpartitionFrobeniusGF_def (R : Type*) [Semiring R] (d : ℕ) :
    overpartitionFrobeniusGF R d =
      PowerSeries.mk fun m ↦ (overpartitionFrobeniusCount d m : R) := by rfl

/-- Coefficient extraction for `overpartitionFrobeniusGF`. -/
@[simp, grind =]
theorem coeff_overpartitionFrobeniusGF (R : Type*) [Semiring R] (d m : ℕ) :
    (overpartitionFrobeniusGF R d).coeff m = (overpartitionFrobeniusCount d m : R) := by
  exact PowerSeries.coeff_mk m _

private def strictAntiEquivAntitone (d : ℕ) :
    {top : Fin d → ℕ // StrictAnti top} ≃ {u : Fin d → ℕ // Antitone u} where
  toFun top := ⟨fun i ↦ top.1 i - (d - 1 - i.1), antitone_of_succ_le _ fun k hk ↦ by
    have htop : top.1 ⟨k + 1, hk⟩ + 1 ≤ top.1 ⟨k, by omega⟩ :=
      top.2 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k) : (⟨k, by omega⟩ : Fin d) < ⟨k + 1, hk⟩)
    change top.1 ⟨k + 1, hk⟩ - (d - 1 - (k + 1)) ≤ top.1 ⟨k, _⟩ - (d - 1 - k)
    rw [show d - 1 - k = 1 + (d - 1 - (k + 1)) by omega]; exact sub_le_sub_of_add_step htop⟩
  invFun u := ⟨fun i ↦ u.1 i + (d - 1 - i.1), strictAnti_of_succ_lt _ fun k hk ↦ by
    have hu : u.1 ⟨k + 1, hk⟩ ≤ u.1 ⟨k, by omega⟩ :=
      u.2 (Fin.le_iff_val_le_val.mpr (Nat.le_succ k))
    change u.1 ⟨k + 1, hk⟩ + (d - 1 - (k + 1)) < u.1 ⟨k, _⟩ + (d - 1 - k); omega⟩
  left_inv top := by
    apply Subtype.ext; ext ⟨i, hi⟩
    have hbound : ∀ t (j : Fin d), d - 1 - j.1 = t → d - 1 - j.1 ≤ top.1 j := by
      intro t; induction t with
      | zero => intro _ _; omega
      | succ t ih =>
        intro j hj; have hj1 : j.1 + 1 < d := by omega
        have hlt : top.1 ⟨j.1 + 1, hj1⟩ < top.1 j :=
          top.2 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1) : j < ⟨j.1 + 1, hj1⟩)
        have hih := ih ⟨j.1 + 1, hj1⟩ (by change d - 1 - (j.1 + 1) = t; omega)
        dsimp only at hih; omega
    have hb : d - 1 - i ≤ top.1 ⟨i, hi⟩ := hbound (d - 1 - i) ⟨i, hi⟩ rfl
    change top.1 ⟨i, hi⟩ - (d - 1 - i) + (d - 1 - i) = top.1 ⟨i, hi⟩; omega
  right_inv u := by
    apply Subtype.ext; ext i; change u.1 i + (d - 1 - i.1) - (d - 1 - i.1) = u.1 i; omega

private theorem sum_strictAntiEquivAntitone_symm (d : ℕ) (u : {u : Fin d → ℕ // Antitone u}) :
    (∑ i : Fin d, ((strictAntiEquivAntitone d).symm u).1 i) =
      d.choose 2 + ∑ i : Fin d, u.1 i := by
  change (∑ i : Fin d, (u.1 i + (d - 1 - i.1))) = d.choose 2 + ∑ i : Fin d, u.1 i
  rw [Finset.sum_add_distrib, add_comm]; congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ d - 1 - i) d]; clear u
  induction d with
  | zero => simp
  | succ d ih =>
    have hc : (d + 1).choose 2 = d.choose 2 + d := by
      rw [Nat.choose_succ_succ' d 1, Nat.choose_one_right, add_comm]
    have hsum : ∑ x ∈ Finset.range d, (d - (x + 1)) = ∑ i ∈ Finset.range d, (d - 1 - i) :=
      Finset.sum_congr rfl fun _ _ ↦ by omega
    rw [Finset.sum_range_succ', Nat.add_sub_cancel, Nat.sub_zero, hsum, ih, hc]

private theorem card_filter_ge_succ {r : ℕ} (S : Finset (Fin r)) (k : Fin r) :
    #{j ∈ S | k.castSucc.1 ≤ j.1} = #{j ∈ S | k.succ.1 ≤ j.1} + if k ∈ S then 1 else 0 := by
  simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs with hk
  · have hins : {j ∈ S | k.1 ≤ j.1} = insert k {j ∈ S | k.1 + 1 ≤ j.1} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert]
      refine ⟨fun ⟨hj1, hj2⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases eq_or_lt_of_le hj2 with heq | hlt
        · exact Or.inl (Fin.ext heq.symm)
        · exact Or.inr ⟨hj1, hlt⟩
      · rcases h with rfl | ⟨hj1, hj2⟩
        · exact ⟨hk, le_rfl⟩
        · exact ⟨hj1, Nat.le_of_succ_le hj2⟩
    rw [hins, Finset.card_insert_of_notMem (by simp), add_comm]
  · rw [add_zero]; congr 1; ext j; simp only [Finset.mem_filter]
    refine ⟨fun ⟨hj1, hj2⟩ ↦ ⟨hj1, ?_⟩, fun ⟨hj1, hj2⟩ ↦ ⟨hj1, Nat.le_of_succ_le hj2⟩⟩
    by_contra hlt; exact hk (Fin.ext (Nat.eq_of_le_of_lt_succ hj2 (not_le.mp hlt)).symm ▸ hj1)

private def botDropSet {r : ℕ} (bot : Fin (r + 1) → ℕ) (overlined : Finset ℕ) : Finset (Fin r) :=
  Finset.univ.filter fun k : Fin r ↦ bot k.castSucc ∈ overlined ∧ bot k.succ < bot k.castSucc

private def botOverlineEquiv (r : ℕ) :
    {p : (Fin (r + 1) → ℕ) × Finset ℕ // Antitone p.1 ∧ p.2 ⊆ Finset.univ.image p.1} ≃
      Bool × Finset (Fin r) × {u : Fin (r + 1) → ℕ // Antitone u} where
  toFun p :=
    let S := botDropSet p.1.1 p.1.2
    (decide (p.1.1 (Fin.last r) ∈ p.1.2), S, ⟨fun i ↦ p.1.1 i - #{k ∈ S | i.1 ≤ k.1},
      Fin.antitone_iff_succ_le.mpr fun k ↦ by
        have hanti := p.2.1 (Fin.castSucc_le_succ k); have hcard := card_filter_ge_succ S k
        by_cases hkS : k ∈ S
        · have hlt := (Finset.mem_filter.mp hkS).2.2; simp only [hkS, ↓reduceIte] at hcard; omega
        · simp only [hkS, ↓reduceIte, add_zero] at hcard; omega⟩)
  invFun q :=
    let bot : Fin (r + 1) → ℕ := fun i ↦ q.2.2.1 i + #{k ∈ q.2.1 | i.1 ≤ k.1}
    have hbot : Antitone bot := Fin.antitone_iff_succ_le.mpr fun k ↦ by
      have hu := q.2.2.2 (Fin.castSucc_le_succ k); have hcard := card_filter_ge_succ q.2.1 k
      dsimp only [bot]; split_ifs at hcard <;> omega
    ⟨(bot, (if q.1 then {bot (Fin.last r)} else ∅) ∪ q.2.1.image fun k : Fin r ↦ bot k.castSucc),
      hbot, fun a ha ↦ by
        simp only [Finset.mem_union, Finset.mem_image] at ha; rcases ha with h1 | ⟨k, _, rfl⟩
        · split_ifs at h1 with hb
          · rw [Finset.mem_singleton.mp h1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          · simp at h1
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  left_inv p := by
    have hbot_eq : ∀ i : Fin (r + 1), p.1.1 i - #{k ∈ botDropSet p.1.1 p.1.2 | i.1 ≤ k.1} +
        #{k ∈ botDropSet p.1.1 p.1.2 | i.1 ≤ k.1} = p.1.1 i := fun i ↦ by
      suffices hle : ∀ t (j : Fin (r + 1)), r - j.1 = t →
          #{k ∈ botDropSet p.1.1 p.1.2 | j.1 ≤ k.1} ≤ p.1.1 j from
        Nat.sub_add_cancel (hle (r - i.1) i rfl)
      intro t; induction t with
      | zero =>
        intro j hj
        have hemp : {k ∈ botDropSet p.1.1 p.1.2 | j.1 ≤ k.1} = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
            simp only [Finset.mem_filter] at hk; have := k.2; omega
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      | succ t ih =>
        intro j hj; let j₀ : Fin r := ⟨j.1, by omega⟩
        have hih := ih j₀.succ (by dsimp [j₀]; omega)
        have hanti := p.2.1 (Fin.castSucc_le_succ j₀)
        have hcard := card_filter_ge_succ (botDropSet p.1.1 p.1.2) j₀
        change #{k ∈ botDropSet p.1.1 p.1.2 | j₀.castSucc.1 ≤ k.1} ≤ p.1.1 j₀.castSucc
        by_cases hjS : j₀ ∈ botDropSet p.1.1 p.1.2
        · have hlt := (Finset.mem_filter.mp hjS).2.2; simp only [hjS, ↓reduceIte] at hcard; omega
        · simp only [hjS, ↓reduceIte, add_zero] at hcard; omega
    apply Subtype.ext; dsimp only; ext1
    · ext i; exact hbot_eq i
    · ext a; simp only [Finset.mem_union, Finset.mem_image, hbot_eq]; constructor
      · rintro (h1 | ⟨k, hk, rfl⟩)
        · split_ifs at h1 with hb
          · rw [Finset.mem_singleton.mp h1]; exact of_decide_eq_true hb
          · simp at h1
        · exact (Finset.mem_filter.mp hk).2.1
      · intro ha; by_cases hlast : a = p.1.1 (Fin.last r)
        · left; subst hlast; simp [ha]
        · right; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (p.2.2 ha)
          let idx := Finset.univ.filter fun j : Fin (r + 1) ↦ p.1.1 j = p.1.1 i
          have hne : idx.Nonempty := ⟨i, by simp [idx]⟩
          let m := idx.max' hne
          have hm := Finset.mem_filter.mp (Finset.max'_mem idx hne)
          have hmr : m.1 < r := by
            by_contra hge
            exact hlast (hm.2.symm.trans (congrArg p.1.1
              (Fin.ext (by have := m.2; simp; omega) : m = Fin.last r)))
          let k : Fin r := ⟨m.1, hmr⟩; have hkm : k.castSucc = m := Fin.ext rfl
          refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hkm, hm.2], ?_⟩,
            by rw [hkm, hm.2]⟩
          by_contra hge
          have hanti := p.2.1 (Fin.castSucc_le_succ k); rw [hkm] at hanti hge
          have heq : p.1.1 k.succ = p.1.1 i := (le_antisymm hanti (not_lt.mp hge)).trans hm.2
          have hle := Finset.le_max' idx k.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
          have hkval : (k : ℕ) = (m : ℕ) := rfl
          rw [Fin.le_iff_val_le_val, Fin.val_succ, hkval] at hle
          exact Nat.not_succ_le_self _ hle
  right_inv := fun ⟨bLast, S, ⟨u, hu⟩⟩ ↦ by
    set bot : Fin (r + 1) → ℕ := fun i ↦ u i + #{k ∈ S | i.1 ≤ k.1}
    have hbot : Antitone bot := Fin.antitone_iff_succ_le.mpr fun k ↦ by
      have hu' := hu (Fin.castSucc_le_succ k); have hcard := card_filter_ge_succ S k
      dsimp only [bot]; split_ifs at hcard <;> omega
    have hlt_of_mem : ∀ j ∈ S, bot j.succ < bot j.castSucc := fun j hj ↦ by
      have hu' := hu (Fin.castSucc_le_succ j); have hcard := card_filter_ge_succ S j
      simp only [hj, ↓reduceIte] at hcard; dsimp only [bot]; omega
    have hS_eq : botDropSet bot ((if bLast then {bot (Fin.last r)} else ∅) ∪
        S.image (fun j : Fin r ↦ bot j.castSucc)) = S := by
      ext k; simp only [botDropSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image]
      refine ⟨fun ⟨hmem, hlt⟩ ↦ ?_, fun hk ↦ ⟨Or.inr ⟨k, hk, rfl⟩, hlt_of_mem k hk⟩⟩
      rcases hmem with h1 | ⟨j, hj, hjeq⟩
      · split_ifs at h1 with hb
        · rw [Finset.mem_singleton.mp h1] at hlt; have hle := hbot (Fin.le_last k.succ); omega
        · simp at h1
      · have hjk : j.1 = k.1 := by
          by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
          · have hle := hbot (Fin.le_iff_val_le_val.mpr
              (by simp only [Fin.val_succ, Fin.val_castSucc]; omega) : j.succ ≤ k.castSucc)
            have hjlt := hlt_of_mem j hj; omega
          · have hle := hbot (Fin.le_iff_val_le_val.mpr
              (by simp only [Fin.val_succ, Fin.val_castSucc]; omega) : k.succ ≤ j.castSucc)
            omega
        exact Fin.ext hjk ▸ hj
    have hb_eq : decide (bot (Fin.last r) ∈ (if bLast then {bot (Fin.last r)} else ∅) ∪
        S.image (fun j : Fin r ↦ bot j.castSucc)) = bLast := by
      have hnot : bot (Fin.last r) ∉ S.image (fun j : Fin r ↦ bot j.castSucc) := by
        simp only [Finset.mem_image, not_exists, not_and]; intro j hj _
        have hle := hbot (Fin.le_last j.succ); have hjlt := hlt_of_mem j hj; omega
      cases bLast <;> simp [hnot]
    refine Prod.ext hb_eq (Prod.ext hS_eq (Subtype.ext (funext fun i ↦ ?_)))
    change bot i - #{k ∈ botDropSet bot ((if bLast then {bot (Fin.last r)} else ∅) ∪
      S.image (fun j : Fin r ↦ bot j.castSucc)) | i.1 ≤ k.1} = u i
    rw [hS_eq]; exact Nat.add_sub_cancel (u i) _

private theorem sum_card_le_finset {r : ℕ} (S : Finset (Fin r)) :
    (∑ i : Fin (r + 1), #{k ∈ S | i.1 ≤ k.1}) = ∑ k ∈ S, (k.1 + 1) := by
  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.card_filter]
  have heq : (Finset.univ.filter fun i : Fin (r + 1) ↦ i.1 ≤ k.1) =
      (Finset.range (k.1 + 1)).attach.image fun x ↦
        ⟨x.1, by have hx := Finset.mem_range.mp x.2; have hk := k.2; omega⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Finset.mem_range, Subtype.exists, Fin.ext_iff]
    exact ⟨fun hi ↦ ⟨i.1, by omega, rfl⟩, fun ⟨x, hx, hxeq⟩ ↦ by omega⟩
  rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Fin.mk.inj h)),
    Finset.card_attach, Finset.card_range]

private def overpartitionFrobEquiv (r : ℕ) :
    OverpartitionFrobeniusRep (r + 1) ≃ (Bool × Finset (Fin r)) ×
      {u : Fin (r + 1) → ℕ // Antitone u} × {v : Fin (r + 1) → ℕ // Antitone v} where
  toFun rep :=
    let q := botOverlineEquiv r ⟨(rep.bot, rep.overlined), rep.antitone_bot, rep.overlined_subset⟩
    ((q.1, q.2.1), strictAntiEquivAntitone (r + 1) ⟨rep.top, rep.strictAnti_top⟩, q.2.2)
  invFun y :=
    let top := (strictAntiEquivAntitone (r + 1)).symm y.2.1
    let botOver := (botOverlineEquiv r).symm (y.1.1, y.1.2, y.2.2)
    ⟨top.1, botOver.1.1, botOver.1.2, top.2, botOver.2.1, botOver.2.2⟩
  left_inv := fun ⟨top, bot, overlined, hta, htb, hsub⟩ ↦ by
    dsimp only
    have h1 := (strictAntiEquivAntitone (r + 1)).symm_apply_apply ⟨top, hta⟩
    have h2 := (botOverlineEquiv r).symm_apply_apply ⟨(bot, overlined), htb, hsub⟩
    ext1; · exact congrArg Subtype.val h1
    · exact congrArg (fun x ↦ x.1.1) h2
    · exact congrArg (fun x ↦ x.1.2) h2
  right_inv := fun ⟨⟨bLast, S⟩, u, v⟩ ↦ by
    let t := (strictAntiEquivAntitone (r + 1)).symm u
    let b := (botOverlineEquiv r).symm (bLast, S, v)
    have ht_eq : (⟨t.1, t.2⟩ : {top : Fin (r + 1) → ℕ // StrictAnti top}) = t := rfl
    have hb_eq : (⟨(b.1.1, b.1.2), b.2.1, b.2.2⟩ :
        {p : (Fin (r + 1) → ℕ) × Finset ℕ // Antitone p.1 ∧ p.2 ⊆ Finset.univ.image p.1}) = b :=
      Subtype.ext (Prod.ext rfl rfl)
    change (((botOverlineEquiv r ⟨(b.1.1, b.1.2), b.2.1, b.2.2⟩).1,
        (botOverlineEquiv r ⟨(b.1.1, b.1.2), b.2.1, b.2.2⟩).2.1),
      strictAntiEquivAntitone (r + 1) ⟨t.1, t.2⟩,
      (botOverlineEquiv r ⟨(b.1.1, b.1.2), b.2.1, b.2.2⟩).2.2) = ((bLast, S), u, v)
    rw [hb_eq, ht_eq, (strictAntiEquivAntitone (r + 1)).apply_symm_apply u,
      (botOverlineEquiv r).apply_symm_apply (bLast, S, v)]

private theorem weight_overpartitionFrobEquiv_symm (r : ℕ)
    (y : (Bool × Finset (Fin r)) ×
      {u : Fin (r + 1) → ℕ // Antitone u} × {v : Fin (r + 1) → ℕ // Antitone v}) :
    ((overpartitionFrobEquiv r).symm y).weight =
      ((r + 2).choose 2 + ∑ k ∈ y.1.2, (k.1 + 1)) +
        (∑ i : Fin (r + 1), y.2.1.1 i) + ∑ i : Fin (r + 1), y.2.2.1 i := by
  rw [OverpartitionFrobeniusRep.weight_def]
  dsimp only [overpartitionFrobEquiv, Equiv.coe_fn_symm_mk]; rw [sum_strictAntiEquivAntitone_symm]
  have hbot : (∑ i : Fin (r + 1), ((botOverlineEquiv r).symm (y.1.1, y.1.2, y.2.2)).1.1 i) =
      (∑ i : Fin (r + 1), y.2.2.1 i) + ∑ k ∈ y.1.2, (k.1 + 1) := by
    change (∑ i : Fin (r + 1), (y.2.2.1 i + #{k ∈ y.1.2 | i.1 ≤ k.1})) = _
    rw [Finset.sum_add_distrib, sum_card_le_finset]
  have hchoose : (r + 1) + (r + 1).choose 2 = (r + 2).choose 2 := by
    rw [show r + 2 = (r + 1) + 1 by omega, Nat.choose_succ_succ' (r + 1) 1,
      Nat.choose_one_right, add_comm]
  omega

private def finBoolEquivFinset (r : ℕ) : (Fin r → Bool) ≃ Finset (Fin r) where
  toFun δ := Finset.univ.filter fun k ↦ δ k = true
  invFun S k := decide (k ∈ S)
  left_inv δ := by ext k; simp
  right_inv S := by ext k; simp

private theorem coeff_overpartitionFrobeniusGF_eq_coeff_mul {R : Type*} [CommRing R] (r m : ℕ) :
    (overpartitionFrobeniusGF R (r + 1)).coeff m =
      ((∑ _bLast : Bool, ∑ S : Finset (Fin r),
          (PowerSeries.X : R⟦X⟧) ^ ((r + 2).choose 2 + ∑ k ∈ S, (k.1 + 1))) *
        (boundedColSeries R (r + 1) * boundedColSeries R (r + 1))).coeff m := by
  rw [coeff_overpartitionFrobeniusGF, overpartitionFrobeniusCount_def]
  have h1 : Nat.card {rep : OverpartitionFrobeniusRep (r + 1) // rep.weight = m} =
      Nat.card {y : (Bool × Finset (Fin r)) ×
        {u : Fin (r + 1) → ℕ // Antitone u} × {v : Fin (r + 1) → ℕ // Antitone v} //
          ((r + 2).choose 2 + ∑ k ∈ y.1.2, (k.1 + 1)) +
            (∑ i : Fin (r + 1), y.2.1.1 i) + (∑ i : Fin (r + 1), y.2.2.1 i) = m} := by
    refine Nat.card_congr (Equiv.subtypeEquiv (overpartitionFrobEquiv r) fun rep ↦ ?_)
    have hy := weight_overpartitionFrobEquiv_symm r (overpartitionFrobEquiv r rep)
    rw [Equiv.symm_apply_apply] at hy; rw [hy]
  rw [h1, antitone_ofRowLens_equiv (r + 1) m
    (fun p : Bool × Finset (Fin r) ↦ (r + 2).choose 2 + ∑ k ∈ p.2, (k.1 + 1)),
    Fintype.sum_prod_type]

/-- **Overpartition Frobenius refinement**: over any commutative ring `R` and for every `d : ℕ`,
the generating function of `d`-column overpartition Frobenius representations coincides with
`evenPrincipalHookGF R d`. -/
theorem overpartitionFrobeniusGF_eq_evenPrincipalHookGF (R : Type*) [CommRing R] (d : ℕ) :
    overpartitionFrobeniusGF R d = evenPrincipalHookGF R d := by
  cases d with
  | zero =>
    rw [evenPrincipalHookGF_zero]; ext m
    rw [coeff_overpartitionFrobeniusGF, overpartitionFrobeniusCount_def]; cases m with
    | zero =>
      have _ : Unique {rep : OverpartitionFrobeniusRep 0 // rep.weight = 0} :=
        { default := ⟨⟨Fin.elim0, Fin.elim0, ∅, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
            Finset.empty_subset _⟩, by rw [OverpartitionFrobeniusRep.weight_def]; simp⟩
          uniq := fun rep ↦ Subtype.ext <| by
            ext1; · ext i; exact Fin.elim0 i
            · ext i; exact Fin.elim0 i
            · ext a; simp only [Finset.notMem_empty, iff_false]; intro ha
              obtain ⟨i, _⟩ := Finset.mem_image.mp (rep.1.overlined_subset ha); exact Fin.elim0 i }
      simp
    | succ m =>
      have hemp : IsEmpty {rep : OverpartitionFrobeniusRep 0 // rep.weight = m + 1} :=
        ⟨fun rep ↦ by have hw := rep.2; rw [OverpartitionFrobeniusRep.weight_def] at hw; simp at hw⟩
      rw [Nat.card_eq_zero.mpr (Or.inl hemp), Nat.cast_zero, PowerSeries.coeff_one]; simp
  | succ r =>
    have hgf : overpartitionFrobeniusGF R (r + 1) =
        (∑ _bLast : Bool, ∑ S : Finset (Fin r),
            (PowerSeries.X : R⟦X⟧) ^ ((r + 2).choose 2 + ∑ k ∈ S, (k.1 + 1))) *
          (boundedColSeries R (r + 1) * boundedColSeries R (r + 1)) := by
      ext m; exact coeff_overpartitionFrobeniusGF_eq_coeff_mul r m
    have hsum : (∑ _bLast : Bool, ∑ S : Finset (Fin r),
          (PowerSeries.X : R⟦X⟧) ^ ((r + 2).choose 2 + ∑ k ∈ S, (k.1 + 1))) =
        2 * PowerSeries.X ^ ((r + 2).choose 2) *
          TauCeti.qPochhammer (-PowerSeries.X : R⟦X⟧) PowerSeries.X r := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
      simp_rw [pow_add]; rw [← Finset.mul_sum, ← mul_assoc]; congr 1
      rw [← Fintype.sum_equiv (finBoolEquivFinset r)
        (fun δ : Fin r → Bool ↦ (PowerSeries.X : R⟦X⟧) ^ (∑ k : Fin r, if δ k then k.1 + 1 else 0))
        (fun S : Finset (Fin r) ↦ (PowerSeries.X : R⟦X⟧) ^ (∑ k ∈ S, (k.1 + 1))) ?_]
      · have hs := sum_pow_shift_finBool (PowerSeries.X : R⟦X⟧) r 1; rwa [pow_one] at hs
      · intro δ; congr 1; simp [finBoolEquivFinset, Finset.sum_filter]
    have hmul : overpartitionFrobeniusGF R (r + 1) *
          TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (r + 1) ^ 2 =
        evenPrincipalHookGF R (r + 1) *
          TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (r + 1) ^ 2 := by
      rw [evenPrincipalHookGF_mul_qPochhammer R (Nat.succ_pos r), Nat.succ_sub_one, hgf, hsum]
      exact two_mul_qPochhammer_mul_boundedColSeries_sq R r
    have hu : IsUnit (TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (r + 1) ^ 2) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    rw [← mul_one (overpartitionFrobeniusGF R (r + 1)), ← Ring.mul_inverse_cancel _ hu,
      ← mul_assoc, hmul, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

private theorem dvd_prod_one_sub_X_pow_sub_one {R : Type*} [CommRing R]
    (m k : ℕ) (f : ℕ → ℕ) (hf : ∀ j < k, m + 1 ≤ f j) :
    PowerSeries.X ^ (m + 1) ∣ (∏ j ∈ Finset.range k, (1 - (PowerSeries.X : R⟦X⟧) ^ f j)) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have ha := ih (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))
    have hb : PowerSeries.X ^ (m + 1) ∣ (1 - (PowerSeries.X : R⟦X⟧) ^ f k) - 1 :=
      sub_sub_cancel_left (1 : R⟦X⟧) _ ▸
        dvd_neg.mpr (pow_dvd_pow PowerSeries.X (hf k (Nat.lt_succ_self k)))
    rw [show (∏ j ∈ Finset.range k, (1 - (PowerSeries.X : R⟦X⟧) ^ f j)) *
      (1 - PowerSeries.X ^ f k) - 1 =
      ((∏ j ∈ Finset.range k, (1 - PowerSeries.X ^ f j)) - 1) * (1 - PowerSeries.X ^ f k) +
      ((1 - PowerSeries.X ^ f k) - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ha _) hb

private theorem coeff_qPochhammer_eq_coeff_tprod (c : ℤ) {N n : ℕ} (hn : n < N) (f : ℤ⟦X⟧)
    (hf : HasProd (fun i : ℕ ↦ 1 - (c : ℤ⟦X⟧) * PowerSeries.X ^ (i + 1)) f) :
    (TauCeti.qPochhammer ((c : ℤ⟦X⟧) * PowerSeries.X) PowerSeries.X N).coeff n = f.coeff n := by
  let _ : TopologicalSpace ℤ := ⊥; have _ : DiscreteTopology ℤ := ⟨rfl⟩
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at hf
  set P := TauCeti.qPochhammer ((c : ℤ⟦X⟧) * PowerSeries.X) PowerSeries.X N
  refine tendsto_nhds_unique tendsto_const_nhds ((hf n).congr' ?_)
  refine Filter.eventually_atTop.mpr ⟨Finset.range N, fun s hs ↦ ?_⟩
  have hprod : (∏ i ∈ Finset.range N, (1 - (c : ℤ⟦X⟧) * PowerSeries.X ^ (i + 1))) = P := by
    simp only [P, TauCeti.qPochhammer_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [mul_assoc, ← pow_succ']
  rw [← hprod]; refine PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one hs fun i hi ↦ ?_
  rw [Finset.mem_sdiff, Finset.mem_range, not_lt] at hi; rw [sub_sub_cancel_left]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (by omega)) _)

/-- **Equinumerosity of even-principal-hook partitions and overpartitions**: for every nonnegative
integer `m`, the number of partitions of `2 * m` whose principal hooks are all even equals
`Nat.Partition.overpartitionCount m`. -/
theorem card_evenPrincipalHookPartitions (m : ℕ) :
    (evenPrincipalHookPartitions m).card = Nat.Partition.overpartitionCount m := by
  cases m with
  | zero =>
    have h0 : evenPrincipalHookPartitions 0 = {⟨∅, by simp, rfl⟩} := by
      ext p; simp only [Finset.mem_singleton, mem_evenPrincipalHookPartitions]
      refine ⟨fun _ ↦ Nat.Partition.ext (Multiset.eq_zero_of_forall_notMem fun x hx ↦ ?_),
        fun h ↦ h ▸ hasEvenPrincipalHooks_zero _⟩
      have hle := Multiset.le_sum_of_mem hx; have hpos := p.parts_pos hx
      rw [p.parts_sum] at hle; omega
    rw [h0, Finset.card_singleton, Nat.Partition.overpartitionCount_zero]
  | succ m =>
    set M := m + 1
    suffices hZ : ((evenPrincipalHookPartitions M).card : ℤ) =
        (Nat.Partition.overpartitionCount M : ℤ) from Int.ofNat.inj hZ
    let K := FractionRing (ℤ⟦X⟧); let ι : ℤ⟦X⟧ →+* K := algebraMap (ℤ⟦X⟧) K
    have hinj : Function.Injective ι := IsFractionRing.injective (ℤ⟦X⟧) K
    let q : K := ι PowerSeries.X
    have hq : q ≠ 0 := fun h ↦ PowerSeries.X_ne_zero (hinj (h.trans (map_zero ι).symm))
    have hpoch_int : ∀ n : ℕ, TauCeti.qPochhammer (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X n ≠ 0 :=
      fun n h0 ↦ by have hc := congrArg PowerSeries.constantCoeff h0; simp at hc
    have hpoch : ∀ n : ℕ, TauCeti.qPochhammer q q n ≠ 0 := fun n h0 ↦
      hpoch_int n (hinj (by rw [TauCeti.map_qPochhammer, map_zero]; exact h0))
    have hdiv_neg1 : ∀ x : K, x / (-1 : K) = -x := fun x ↦ by
      rw [div_eq_mul_inv, inv_neg, inv_one, mul_neg_one]
    have hcv := congrArg (· * TauCeti.qPochhammer q q (2 * M))
      (QCalculus.sum_qChuVandermonde (K := K) hq (by norm_num : (-1 : K) ≠ 0)
        (hpoch (2 * M)) (hpoch (2 * M)))
    rw [div_mul_cancel₀ _ (hpoch (2 * M)), hdiv_neg1, Finset.sum_mul] at hcv
    have hterm : ∀ k ∈ Finset.range (2 * M + 1),
        (TauCeti.qPochhammer ((q ^ (2 * M))⁻¹) q k * TauCeti.qPochhammer (-1) q k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q k) * (-(q * q ^ (2 * M))) ^ k) *
          TauCeti.qPochhammer q q (2 * M) =
        ι (evenPrincipalHookGF ℤ k *
          (∏ j ∈ Finset.range k, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * M - k + 1 + j))) *
          TauCeti.qPochhammer PowerSeries.X PowerSeries.X (2 * M)) := fun k hk ↦ by
      have hk_le : k ≤ 2 * M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hinv := QCalculus.qPochhammer_inv_pow_eq (K := K) hq hk_le (hpoch (2 * M - k))
      have hpow_neg : (-(q * q ^ (2 * M))) ^ k = (-1 : K) ^ k * q ^ (2 * M * k + k) := by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_succ', ← pow_mul, add_mul, one_mul]
      have hneg_one_sq : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by rw [← mul_pow]; norm_num
      have hq_cancel : (q ^ (2 * M * k))⁻¹ * q ^ (2 * M * k + k) = q ^ k := by
        rw [pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq), one_mul]
      have hchoose_k : k.choose 2 + k = (k + 1).choose 2 := by
        rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]; ring
      have hhook_k : ι (evenPrincipalHookGF ℤ k) =
          q ^ ((k + 1).choose 2) * TauCeti.qPochhammer (-1) q k /
            TauCeti.qPochhammer q q k ^ 2 := by
        have h1 := congrArg ι (evenPrincipalHookGF_mul_qPochhammer_all ℤ k)
        simp only [map_mul, map_pow, map_neg, map_one, TauCeti.map_qPochhammer] at h1
        exact (eq_div_iff (pow_ne_zero 2 (hpoch k))).mpr h1
      have htail_k : TauCeti.qPochhammer q q (2 * M) / TauCeti.qPochhammer q q (2 * M - k) =
          ι (∏ j ∈ Finset.range k, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * M - k + 1 + j))) := by
        have hadd : TauCeti.qPochhammer q q (2 * M) = TauCeti.qPochhammer q q (2 * M - k) *
            TauCeti.qPochhammer (q * q ^ (2 * M - k)) q k := by
          conv_lhs => rw [show 2 * M = (2 * M - k) + k by omega, TauCeti.qPochhammer_add]
        rw [hadd, mul_div_cancel_left₀ _ (hpoch (2 * M - k)), TauCeti.qPochhammer_def, map_prod]
        refine Finset.prod_congr rfl fun j _ ↦ ?_; simp only [map_sub, map_one, map_pow, q]
        congr 1; rw [← pow_succ', ← pow_add, show 2 * M - k + 1 + j = 2 * M - k + j + 1 by omega]
      rw [hinv, hpow_neg]
      calc ((-1 : K) ^ k * q ^ (k.choose 2) * (q ^ (2 * M * k))⁻¹ *
              (TauCeti.qPochhammer q q (2 * M) / TauCeti.qPochhammer q q (2 * M - k)) *
              TauCeti.qPochhammer (-1) q k /
              (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q k) *
              ((-1 : K) ^ k * q ^ (2 * M * k + k))) * TauCeti.qPochhammer q q (2 * M)
          = (((-1 : K) ^ k * (-1 : K) ^ k) *
              (q ^ (k.choose 2) * ((q ^ (2 * M * k))⁻¹ * q ^ (2 * M * k + k))) *
              TauCeti.qPochhammer (-1) q k / TauCeti.qPochhammer q q k ^ 2) *
            (TauCeti.qPochhammer q q (2 * M) / TauCeti.qPochhammer q q (2 * M - k)) *
            TauCeti.qPochhammer q q (2 * M) := by rw [sq]; ring
        _ = (q ^ ((k + 1).choose 2) * TauCeti.qPochhammer (-1) q k /
              TauCeti.qPochhammer q q k ^ 2) *
            (TauCeti.qPochhammer q q (2 * M) / TauCeti.qPochhammer q q (2 * M - k)) *
            TauCeti.qPochhammer q q (2 * M) := by
            rw [hneg_one_sq, one_mul, hq_cancel, ← pow_add, hchoose_k]
        _ = _ := by rw [map_mul, map_mul, ← hhook_k, ← htail_k, TauCeti.map_qPochhammer]
    have hrhs : TauCeti.qPochhammer (-q) q (2 * M) =
        ι (TauCeti.qPochhammer (-PowerSeries.X : ℤ⟦X⟧) PowerSeries.X (2 * M)) := by
      simp [TauCeti.map_qPochhammer, q]
    rw [Finset.sum_congr rfl hterm, ← map_sum, ← Finset.sum_mul, hdiv_neg1, hrhs] at hcv
    set F : ℤ⟦X⟧ := ∑ k ∈ Finset.range (2 * M + 1), evenPrincipalHookGF ℤ k *
      (∏ j ∈ Finset.range k, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * M - k + 1 + j)))
    set P₂ : ℤ⟦X⟧ := TauCeti.qPochhammer PowerSeries.X PowerSeries.X (2 * M)
    have hFP₂ : F * P₂ = TauCeti.qPochhammer (-PowerSeries.X : ℤ⟦X⟧) PowerSeries.X (2 * M) :=
      hinj hcv
    have hP₂_pent : ∀ n ≤ M, P₂.coeff n = (PowerSeries.pentagonalSeries ℤ).coeff n := fun n hn ↦ by
      simpa [P₂] using coeff_qPochhammer_eq_coeff_tprod 1 (by dsimp [M]; omega : n < 2 * M)
        (PowerSeries.pentagonalSeries ℤ)
        (by simpa using PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ)
    have hQ₂_dist : ∀ n ≤ M,
        (TauCeti.qPochhammer (-PowerSeries.X : ℤ⟦X⟧) PowerSeries.X (2 * M)).coeff n =
          (Nat.Partition.distinctsSeries ℤ).coeff n := fun n hn ↦ by
      simpa using coeff_qPochhammer_eq_coeff_tprod (-1) (by dsimp [M]; omega : n < 2 * M)
        (Nat.Partition.distinctsSeries ℤ)
        (by simpa [sub_neg_eq_add] using Nat.Partition.hasProd_distinctsSeries ℤ)
    have hmul_eq : ∀ n ≤ M, (F * P₂).coeff n =
        (Nat.Partition.overpartitionSeries ℤ * P₂).coeff n := fun n hn ↦ by
      rw [hFP₂, hQ₂_dist n hn, ← Nat.Partition.overpartitionSeries_mul_pentagonalSeries ℤ,
        PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      exact Finset.sum_congr rfl fun ab hab ↦ by
        rw [hP₂_pent ab.2 (le_trans ((Finset.mem_antidiagonal.mp hab) ▸ Nat.le_add_left _ _) hn)]
    have hcoeff_eq : ∀ n ≤ M, F.coeff n = (Nat.Partition.overpartitionSeries ℤ).coeff n := by
      intro n; induction n using Nat.strongRecOn with
      | ind n ih =>
        intro hn; have h1 := hmul_eq n hn
        rw [PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ F.coeff x * P₂.coeff y) n,
          Finset.sum_range_succ, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun x y ↦ (Nat.Partition.overpartitionSeries ℤ).coeff x * P₂.coeff y) n,
          Finset.sum_range_succ, show P₂.coeff (n - n) = 1 by simp [P₂], mul_one, mul_one] at h1
        rw [Finset.sum_congr rfl fun x hx ↦ by
          have hlt := Finset.mem_range.mp hx
          rw [ih x hlt (le_trans (le_of_lt hlt) hn)]] at h1
        exact add_left_cancel h1
    have hm_eq := hcoeff_eq M le_rfl; rw [Nat.Partition.coeff_overpartitionSeries] at hm_eq
    rw [← hm_eq, map_sum, ← sum_evenPrincipalHookCount_eq_card, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkm : k ≤ M
    · obtain ⟨G, hG⟩ := dvd_prod_one_sub_X_pow_sub_one (R := ℤ) M k
        (fun j ↦ 2 * M - k + 1 + j) (fun _ _ ↦ by omega)
      have hprod_eq : (∏ j ∈ Finset.range k, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * M - k + 1 + j))) =
          1 + PowerSeries.X ^ (M + 1) * G := by
        rw [← sub_add_cancel
          (∏ j ∈ Finset.range k, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * M - k + 1 + j))) 1, hG,
          add_comm]
      rw [hprod_eq, mul_add, mul_one, map_add, ← mul_assoc, mul_comm (evenPrincipalHookGF ℤ k),
        mul_assoc, PowerSeries.coeff_X_pow_mul']
      simp [coeff_evenPrincipalHookGF]
    · have hchoose_ge : M + 1 ≤ (k + 1).choose 2 := by
        have hmono : (M + 2).choose 2 ≤ (k + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
        have hlin : M + 1 ≤ (M + 2).choose 2 := by
          rw [Nat.choose_succ_succ' (M + 1) 1, Nat.choose_one_right]; omega
        omega
      have hu : IsUnit (TauCeti.qPochhammer (PowerSeries.X : ℤ⟦X⟧) PowerSeries.X k ^ 2) :=
        PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
      have hgf_eq : evenPrincipalHookGF ℤ k = PowerSeries.X ^ ((k + 1).choose 2) *
          (TauCeti.qPochhammer (-1 : ℤ⟦X⟧) PowerSeries.X k *
            Ring.inverse (TauCeti.qPochhammer PowerSeries.X PowerSeries.X k ^ 2)) := by
        calc evenPrincipalHookGF ℤ k
            = (evenPrincipalHookGF ℤ k * TauCeti.qPochhammer PowerSeries.X PowerSeries.X k ^ 2) *
              Ring.inverse (TauCeti.qPochhammer PowerSeries.X PowerSeries.X k ^ 2) := by
                rw [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
          _ = _ := by rw [evenPrincipalHookGF_mul_qPochhammer_all ℤ k]; ring
      rw [hgf_eq, mul_assoc, mul_assoc, PowerSeries.coeff_X_pow_mul']
      split_ifs with hle
      · omega
      · rw [evenPrincipalHookCount_eq_zero_of_lt (by nlinarith), Nat.cast_zero]

/-- Sum of `overpartitionFrobeniusCount d m` over `0 ≤ d ≤ 2 * m` equals
`Nat.Partition.overpartitionCount m`. -/
theorem sum_overpartitionFrobeniusCount_eq_overpartitionCount (m : ℕ) :
    ∑ d ∈ Finset.range (2 * m + 1), overpartitionFrobeniusCount d m =
      Nat.Partition.overpartitionCount m := by
  have h1 : ∑ d ∈ Finset.range (2 * m + 1), (overpartitionFrobeniusCount d m : ℤ) =
      ∑ d ∈ Finset.range (2 * m + 1), (evenPrincipalHookCount d m : ℤ) :=
    Finset.sum_congr rfl fun d _ ↦ by
      simpa using congrArg (PowerSeries.coeff m)
        (overpartitionFrobeniusGF_eq_evenPrincipalHookGF ℤ d)
  norm_cast at h1; rw [h1, sum_evenPrincipalHookCount_eq_card, card_evenPrincipalHookPartitions]

/-- **Signed self-conjugate convolution for `p(n)`**: for every `n : ℕ`,
`p(n) = ∑_{j = 0}^n (-1)^j \mathrm{sc}(j) \#\mathcal{H}_{\mathrm{even}}(2(n - j))`. -/
theorem card_partition_eq_sum_selfConjugate_mul_evenPrincipalHooks (n : ℕ) :
    (Fintype.card (Nat.Partition n) : ℤ) = ∑ j ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ j * (selfConjugateCount j : ℤ) *
        ((evenPrincipalHookPartitions (n - j)).card : ℤ) := by
  have h := congrArg (PowerSeries.coeff n) (overpartitionSeries_mul_signedSelfConjugateSeries ℤ)
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (signedSelfConjugateSeries ℤ).coeff i *
      (Nat.Partition.overpartitionSeries ℤ).coeff j) n, Nat.Partition.coeff_partitionSeries] at h
  rw [← h]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_signedSelfConjugateSeries, Nat.Partition.coeff_overpartitionSeries,
    card_evenPrincipalHookPartitions]

end Papers.arxiv_2608_22291
