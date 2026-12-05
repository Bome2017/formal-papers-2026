module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoxi Chen, Qingguo Li, Longchun Wang,
   "$PF$-well-filtered spaces", arXiv:2610.21578v1, https://arxiv.org/abs/2610.21578v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.DomainTopology.WellFilterification
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import PaperLib.Topology.DomainTopology.OpenWellFiltered
import PaperLib.Topology.DomainTopology.RelCompact
import PaperLib.Topology.DomainTopology.Rudin
import PaperLib.Topology.DomainTopology.UpperVietoris
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.ScottTopology

/-!
# The Hofmann--Lawson Space and Open Well-Filteredness of Smyth Power Spaces

This module formalizes Lemma 3.1 and Theorem 3.2 of Ruoxi Chen, Qingguo Li, and Longchun Wang,
"$PF$-well-filtered spaces" (`arXiv:2610.21578v1`), resolving the open problem of Shen, Xi, and
Zhao on whether a topological space must be open well-filtered whenever its Smyth power space
$Q(X)$ is open well-filtered.

## Main declarations

- `Papers.arxiv_2610_21578.isOpenWellFilteredSpace_smythPowerSpace_of_empty_interior`: if every
  compact saturated subset of $X$ has empty interior, then the Smyth power space $Q(X)$ is open
  well-filtered (Lemma 3.1).
- `Papers.arxiv_2610_21578.hofmannLawsonDenseSet`,
  `Papers.arxiv_2610_21578.hofmannLawsonDenseSet_subset_Ico`,
  `Papers.arxiv_2610_21578.closure_hofmannLawsonDenseSet`,
  `Papers.arxiv_2610_21578.not_measurableSet_hofmannLawsonDenseSet_inter`: Vitali-type
  construction of a dense subset $A \subseteq [0, 1)$ whose intersection with every open set
  meeting $[0, 1)$ is non-Borel.
- `Papers.arxiv_2610_21578.HLUnitInterval`, `Papers.arxiv_2610_21578.HLHalfOpenScott`,
  `Papers.arxiv_2610_21578.HLAmbientSpace`, `Papers.arxiv_2610_21578.hofmannLawsonCarrier`,
  `Papers.arxiv_2610_21578.HofmannLawsonSpace`,
  `Papers.arxiv_2610_21578.opensOrderIso_hofmannLawson`,
  `Papers.arxiv_2610_21578.isEmpty_interior_of_isCompact_hofmannLawson`: construction of the
  Hofmann--Lawson space $E \subseteq [0, 1] \times [0, 1)_{\mathrm{Scott}^{\mathrm{op}}}$, the
  lattice order-isomorphism $\mathcal{O}(Y) \simeq_o \mathcal{O}(E)$, and the proof that every
  compact subset of $E$ has empty interior.
- `Papers.arxiv_2610_21578.not_isOpenWellFilteredSpace_hofmannLawson`,
  `Papers.arxiv_2610_21578.isOpenWellFilteredSpace_smythPowerSpace_hofmannLawson`: $E$ is not
  open well-filtered whereas its Smyth power space $Q(E)$ is open well-filtered (Theorem 3.2).

## Source correspondence

Cites `PF-well-filtered_spaces.tex` (`arXiv:2610.21578v1`):

- Section 2, line 158 (Hofmann--Lawson space $E$ and dense non-Borel subset $A \subseteq [0, 1)$):
  `Papers.arxiv_2610_21578.hofmannLawsonDenseSet`,
  `Papers.arxiv_2610_21578.hofmannLawsonDenseSet_subset_Ico`,
  `Papers.arxiv_2610_21578.closure_hofmannLawsonDenseSet`,
  `Papers.arxiv_2610_21578.not_measurableSet_hofmannLawsonDenseSet_inter`,
  `Papers.arxiv_2610_21578.HLUnitInterval`, `Papers.arxiv_2610_21578.HLHalfOpenScott`,
  `Papers.arxiv_2610_21578.HLAmbientSpace`, `Papers.arxiv_2610_21578.hofmannLawsonCarrier`,
  `Papers.arxiv_2610_21578.HofmannLawsonSpace`,
  `Papers.arxiv_2610_21578.isEmpty_interior_of_isCompact_hofmannLawson`.
- Section 3, Lemma 3.1 (lines 164--182):
  `Papers.arxiv_2610_21578.isOpenWellFilteredSpace_smythPowerSpace_of_empty_interior`.
- Section 3, Theorem 3.2 (lines 184--206):
  `Papers.arxiv_2610_21578.opensOrderIso_hofmannLawson`,
  `Papers.arxiv_2610_21578.not_isOpenWellFilteredSpace_hofmannLawson`,
  `Papers.arxiv_2610_21578.isOpenWellFilteredSpace_smythPowerSpace_hofmannLawson`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2610_21578

/-! ### Part 1: Lemma 3.1 — Smyth power space of a space whose compact saturated sets have empty
interior -/

section SmythEmptyInterior

private lemma smythPower_relCompact_iff_eq_empty {X : Type*} [TopologicalSpace X]
    (hInt : ∀ K : Set X, IsCompactSaturated K → interior K = ∅)
    {𝒰 𝒱 : Set (SmythPowerSpace X)} (h𝒰 : IsOpen 𝒰) :
    RelCompact 𝒰 𝒱 ↔ 𝒰 = ∅ := by
  refine ⟨fun hrel ↦ ?_, fun h ↦ h ▸ relCompact_empty⟩
  by_contra h𝒰emp
  have h𝒰ne : 𝒰.Nonempty := nonempty_iff_ne_empty.mpr h𝒰emp
  obtain ⟨𝒮, h𝒮open, rfl⟩ := UpperVietorisSpace.isOpen_iff_exists_sUnion_upperBox.mp h𝒰
  obtain ⟨K₀, hK₀⟩ := h𝒰ne
  obtain ⟨W, hW𝒮, hK₀W⟩ := mem_iUnion₂.mp hK₀
  have hWopen : IsOpen W := h𝒮open W hW𝒮
  have hWsub : (UpperVietorisSpace.upperBox W : Set (SmythPowerSpace X)) ⊆
      ⋃ U ∈ 𝒮, UpperVietorisSpace.upperBox U :=
    subset_biUnion_of_mem hW𝒮
  have hWuniv :
      RelCompact (UpperVietorisSpace.upperBox W : Set (SmythPowerSpace X)) Set.univ :=
    hrel.mono hWsub (subset_univ 𝒱)
  let Φ : Set (Set (SmythPowerSpace X)) :=
    {B | ∃ O : Set X, IsOpen O ∧ ¬ W ⊆ O ∧ B = UpperVietorisSpace.upperBox O}
  have hΦopen : ∀ B ∈ Φ, IsOpen B := by
    rintro _ ⟨O, hO, _, rfl⟩
    exact UpperVietorisSpace.isOpen_upperBox hO
  have hΦcov : (Set.univ : Set (SmythPowerSpace X)) ⊆ ⋃₀ Φ := by
    intro K _
    have hKint : interior K.carrier = ∅ := hInt K.carrier K.mem_family.2
    have hnotW : ¬ W ⊆ K.carrier := by
      intro hWK
      have hWemp : W = ∅ := subset_empty_iff.mp (hKint ▸ interior_maximal hWK hWopen)
      have hK₀emp : K₀.carrier = ∅ := subset_empty_iff.mp (hWemp ▸ hK₀W)
      exact K₀.mem_family.1.ne_empty hK₀emp
    obtain ⟨w, hwW, hwK⟩ := not_subset.mp hnotW
    have hwnotker : w ∉ nhdsKer K.carrier := by
      intro hwker
      rw [mem_nhdsKer] at hwker
      have hsub : K.carrier ⊆ (closure {w})ᶜ := fun y hy hycl ↦
        hwK (K.mem_family.2.stableUnderGeneralization
          (specializes_iff_mem_closure.mpr hycl) hy)
      exact hwker (closure {w})ᶜ isClosed_closure.isOpen_compl hsub (subset_closure rfl)
    rw [mem_nhdsKer, not_forall] at hwnotker
    obtain ⟨O, hO⟩ := hwnotker
    rw [not_imp, not_imp] at hO
    obtain ⟨hOopen, hKO, hwO⟩ := hO
    refine mem_sUnion.mpr ⟨UpperVietorisSpace.upperBox O, ?_, hKO⟩
    exact ⟨O, hOopen, fun hWO ↦ hwO (hWO hwW), rfl⟩
  obtain ⟨ℱ, hℱsub, hℱfin, hWℱ⟩ := hWuniv.exists_finite_subcover hΦopen hΦcov
  classical
  have hOex : ∀ B : ℱ, ∃ O : Set X, IsOpen O ∧ ¬ W ⊆ O ∧ B.1 = UpperVietorisSpace.upperBox O :=
    fun B ↦ hℱsub B.2
  choose O hOopen hnotWO hBeq using hOex
  choose w hwW hwO using fun B : ℱ ↦ not_subset.mp (hnotWO B)
  have hℱne : ℱ.Nonempty := by
    by_contra hℱemp
    rw [not_nonempty_iff_eq_empty] at hℱemp
    have hK₀ℱ : K₀ ∈ ⋃₀ ℱ := hWℱ hK₀W
    rw [hℱemp, sUnion_empty] at hK₀ℱ
    exact hK₀ℱ
  let S : Set X := Set.range w
  have hSfin : S.Finite := by
    have : Finite ℱ := hℱfin.to_subtype
    exact finite_range w
  have hSne : S.Nonempty := by
    obtain ⟨B₀, hB₀⟩ := hℱne
    exact ⟨w ⟨B₀, hB₀⟩, mem_range_self _⟩
  let L : SmythPowerSpace X :=
    ⟨nhdsKer S, ⟨hSne.mono subset_nhdsKer, hSfin.isCompact.isCompactSaturated_nhdsKer⟩⟩
  have hLW : L ∈ (UpperVietorisSpace.upperBox W : Set (SmythPowerSpace X)) := by
    rw [UpperVietorisSpace.mem_upperBox_iff]
    intro x hx
    rw [mem_nhdsKer] at hx
    refine hx W hWopen ?_
    rintro _ ⟨B, rfl⟩
    exact hwW B
  obtain ⟨B, hBℱ, hLB⟩ := mem_sUnion.mp (hWℱ hLW)
  have hBeq' : B = UpperVietorisSpace.upperBox (O ⟨B, hBℱ⟩) := hBeq ⟨B, hBℱ⟩
  rw [hBeq', UpperVietorisSpace.mem_upperBox_iff] at hLB
  exact hwO ⟨B, hBℱ⟩ (hLB (subset_nhdsKer (mem_range_self (⟨B, hBℱ⟩ : ℱ))))

/-- **Lemma 3.1**: If $X$ is a topological space in which every compact saturated subset has
empty interior, then the Smyth power space $Q(X)$ (`TopologicalSpace.SmythPowerSpace X`) is open
well-filtered. -/
theorem isOpenWellFilteredSpace_smythPowerSpace_of_empty_interior {X : Type*} [TopologicalSpace X]
    (hInt : ∀ K : Set X, IsCompactSaturated K → interior K = ∅) :
    IsOpenWellFilteredSpace (SmythPowerSpace X) := by
  rw [isOpenWellFilteredSpace_iff]
  intro 𝒰 h𝒰 h𝒰open 𝒱 _ _
  obtain ⟨U₀, hU₀⟩ := h𝒰.nonempty
  obtain ⟨U₁, hU₁, hrel⟩ := h𝒰.exists_relCompact hU₀
  have hU₁emp : U₁ = ∅ := (smythPower_relCompact_iff_eq_empty hInt (h𝒰open U₁ hU₁)).mp hrel
  exact ⟨U₁, hU₁, hU₁emp ▸ empty_subset 𝒱⟩

end SmythEmptyInterior

/-! ### Part 2: Dense non-Borel subset $A \subseteq [0, 1)$ (Gierz et al. Ex. V-5.25) -/

section DenseNonBorelSet

/-- The equivalence relation on `ℝ` identifying numbers that differ by a rational. -/
def ratShiftSetoid : Setoid ℝ where
  r x y := ∃ q : ℚ, x - y = (q : ℝ)
  iseqv :=
    { refl := fun _ ↦ ⟨0, by simp⟩
      symm := by
        rintro x y ⟨q, hq⟩
        exact ⟨-q, by push_cast; linarith⟩
      trans := by
        rintro x y z ⟨q₁, h₁⟩ ⟨q₂, h₂⟩
        exact ⟨q₁ + q₂, by push_cast; linarith⟩ }

/-- Canonical representative of each $\mathbb{R} / \mathbb{Q}$ coset. -/
noncomputable def ratCosetRep (x : ℝ) : ℝ :=
  Quotient.out (Quotient.mk ratShiftSetoid x)

/-- The set of dyadic rationals $k / 2^n$ ($k \in \mathbb{Z}$, $n \in \mathbb{N}$). -/
def dyadicRationals : Set ℚ :=
  {q : ℚ | ∃ (k : ℤ) (n : ℕ), q = (k : ℚ) / (2 : ℚ) ^ n}

private lemma sub_ratCosetRep_mem_rat (x : ℝ) : ∃ q : ℚ, x - ratCosetRep x = (q : ℝ) := by
  obtain ⟨q, hq⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk ratShiftSetoid x))
  change ratCosetRep x - x = (q : ℝ) at hq
  exact ⟨-q, by push_cast; linarith⟩

private lemma ratCosetRep_eq_of_rat_sub {x y : ℝ} (h : ∃ q : ℚ, x - y = (q : ℝ)) :
    ratCosetRep x = ratCosetRep y :=
  congrArg Quotient.out (Quotient.sound h)

private lemma zero_mem_dyadicRationals : (0 : ℚ) ∈ dyadicRationals :=
  ⟨0, 0, by simp⟩

private lemma sub_mem_dyadicRationals {q₁ q₂ : ℚ}
    (hq₁ : q₁ ∈ dyadicRationals) (hq₂ : q₂ ∈ dyadicRationals) :
    q₁ - q₂ ∈ dyadicRationals := by
  obtain ⟨k₁, n₁, rfl⟩ := hq₁
  obtain ⟨k₂, n₂, rfl⟩ := hq₂
  refine ⟨k₁ * (2 : ℤ) ^ n₂ - k₂ * (2 : ℤ) ^ n₁, n₁ + n₂, ?_⟩
  rw [pow_add]
  push_cast
  have h1 : (2 : ℚ) ^ n₁ ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2 : (2 : ℚ) ^ n₂ ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

private lemma exists_dyadic_between_right (r : ℚ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q ∈ dyadicRationals, (r : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < (r : ℝ) + δ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  let k : ℤ := ⌈(r : ℝ) * (2 : ℝ) ^ n⌉
  refine ⟨(k : ℚ) / (2 : ℚ) ^ n, ⟨k, n, rfl⟩, ?_, ?_⟩
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
    have hk : (r : ℝ) * (2 : ℝ) ^ n ≤ (k : ℝ) := Int.le_ceil _
    push_cast
    exact (le_div_iff₀ hpos).mpr hk
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
    have hk : (k : ℝ) < (r : ℝ) * (2 : ℝ) ^ n + 1 := Int.ceil_lt_add_one _
    have hdiv : ((k : ℝ) / (2 : ℝ) ^ n) < (r : ℝ) + 1 / (2 : ℝ) ^ n := by
      rw [div_lt_iff₀ hpos]
      calc
        (k : ℝ) < (r : ℝ) * (2 : ℝ) ^ n + 1 := hk
        _ = ((r : ℝ) + 1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n := by
          field_simp [ne_of_gt hpos]
    have hpow : (1 : ℝ) / (2 : ℝ) ^ n < δ := by
      simpa [one_div, inv_pow] using hn
    push_cast
    linarith

private lemma exists_dyadic_in_Ioo {a b : ℝ} (hab : a < b) :
    ∃ q ∈ dyadicRationals, a < (q : ℝ) ∧ (q : ℝ) < b := by
  obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
  obtain ⟨q, hqD, hrq, hqb⟩ := exists_dyadic_between_right r (sub_pos.mpr hrb)
  exact ⟨q, hqD, lt_of_lt_of_le har hrq, by linarith⟩

/-- A dense subset $A \subseteq [0, 1)$ constructed via coset representatives of $\mathbb{R} /
\mathbb{Q}$ and dyadic rationals, whose intersection with every open set meeting $[0, 1)$ is
non-Borel. -/
@[expose] noncomputable def hofmannLawsonDenseSet : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | ∃ q ∈ dyadicRationals, x - ratCosetRep x = (q : ℝ)}

/-- Unfolding formula for `hofmannLawsonDenseSet`. -/
theorem hofmannLawsonDenseSet_def :
    hofmannLawsonDenseSet =
      {x ∈ Set.Ico (0 : ℝ) 1 | ∃ q ∈ dyadicRationals, x - ratCosetRep x = (q : ℝ)} :=
  rfl

/-- Membership characterization for `hofmannLawsonDenseSet`. -/
@[simp, grind =]
theorem mem_hofmannLawsonDenseSet_iff {x : ℝ} :
    x ∈ hofmannLawsonDenseSet ↔
      x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ q ∈ dyadicRationals, x - ratCosetRep x = (q : ℝ) :=
  Iff.rfl

/-- `hofmannLawsonDenseSet` is contained in `[0, 1)`. -/
theorem hofmannLawsonDenseSet_subset_Ico :
    hofmannLawsonDenseSet ⊆ Set.Ico (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- The topological closure of `hofmannLawsonDenseSet` in `ℝ` is `[0, 1]`. -/
theorem closure_hofmannLawsonDenseSet :
    closure hofmannLawsonDenseSet = Set.Icc (0 : ℝ) 1 := by
  refine Subset.antisymm
    (closure_minimal (hofmannLawsonDenseSet_subset_Ico.trans Ico_subset_Icc_self) isClosed_Icc) ?_
  rw [← closure_Ico (zero_ne_one : (0 : ℝ) ≠ 1)]
  refine closure_minimal (fun x hx ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_) isClosed_closure
  obtain ⟨r, hr⟩ := sub_ratCosetRep_mem_rat x
  have hδ : 0 < min ε (1 - x) := lt_min hε (sub_pos.mpr hx.2)
  obtain ⟨q, hqD, hrq, hqδ⟩ := exists_dyadic_between_right r hδ
  let a : ℝ := x + ((q - r : ℚ) : ℝ)
  have hax : a - x = ((q - r : ℚ) : ℝ) := by simp [a]
  have ha0 : 0 ≤ a := by
    have : 0 ≤ ((q - r : ℚ) : ℝ) := by push_cast; linarith
    linarith [hx.1]
  have ha1 : a < 1 := by
    have hlt : ((q - r : ℚ) : ℝ) < min ε (1 - x) := by push_cast; linarith
    have : ((q - r : ℚ) : ℝ) < 1 - x := lt_of_lt_of_le hlt (min_le_right _ _)
    linarith
  have haA : a ∈ hofmannLawsonDenseSet := by
    refine ⟨⟨ha0, ha1⟩, q, hqD, ?_⟩
    rw [ratCosetRep_eq_of_rat_sub ⟨q - r, hax⟩]
    have : a - ratCosetRep x = (x - ratCosetRep x) + ((q - r : ℚ) : ℝ) := by simp [a]; ring
    rw [this, hr]
    push_cast
    ring
  refine ⟨a, haA, ?_⟩
  rw [Real.dist_eq, abs_sub_comm, hax, abs_of_nonneg (by push_cast; linarith)]
  have hlt : ((q - r : ℚ) : ℝ) < min ε (1 - x) := by push_cast; linarith
  exact lt_of_lt_of_le hlt (min_le_left _ _)

private lemma three_pow_sub_not_mem_dyadic {p q : ℕ} (hp : 1 ≤ p) (hpq : p < q) :
    (1 : ℚ) / (3 : ℚ) ^ p - (1 : ℚ) / (3 : ℚ) ^ q ∉ dyadicRationals := by
  rintro ⟨z, n, hEq⟩
  have h3p : (3 : ℚ) ^ p ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2n : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have hq_split : (3 : ℚ) ^ q = (3 : ℚ) ^ p * (3 : ℚ) ^ (q - p) := by
    rw [← pow_add, Nat.add_sub_of_le hpq.le]
  have hrat : (2 : ℚ) ^ n * ((3 : ℚ) ^ (q - p) - 1) = (z : ℚ) * (3 : ℚ) ^ q := by
    have hmul := congrArg (fun t : ℚ ↦ t * ((2 : ℚ) ^ n * (3 : ℚ) ^ q)) hEq
    rw [hq_split] at hmul ⊢
    field_simp [h3p, h2n] at hmul ⊢
    linarith
  have hint : (2 : ℤ) ^ n * ((3 : ℤ) ^ (q - p) - 1) = z * (3 : ℤ) ^ q := by
    exact_mod_cast hrat
  have hdvd_rhs : (3 : ℤ) ∣ z * (3 : ℤ) ^ q :=
    dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : q ≠ 0)) z
  have hdvd_lhs : (3 : ℤ) ∣ (2 : ℤ) ^ n * ((3 : ℤ) ^ (q - p) - 1) := hint ▸ hdvd_rhs
  have hcop : IsCoprime (3 : ℤ) ((2 : ℤ) ^ n) :=
    (by decide : IsCoprime (3 : ℤ) 2).pow_right
  have hdvd_sub : (3 : ℤ) ∣ (3 : ℤ) ^ (q - p) - 1 := hcop.dvd_of_dvd_mul_left hdvd_lhs
  have hdvd_pow : (3 : ℤ) ∣ (3 : ℤ) ^ (q - p) := dvd_pow_self _ (by omega : q - p ≠ 0)
  have hdvd_one : (3 : ℤ) ∣ (1 : ℤ) := by
    have := dvd_sub hdvd_pow hdvd_sub
    simp at this
  omega

private lemma disjoint_translate_hofmannLawsonDenseSet {r₁ r₂ : ℚ}
    (hr : r₁ - r₂ ∉ dyadicRationals) :
    Disjoint ((fun x : ℝ ↦ x + (r₁ : ℝ)) '' hofmannLawsonDenseSet)
      ((fun x : ℝ ↦ x + (r₂ : ℝ)) '' hofmannLawsonDenseSet) := by
  rw [disjoint_left]
  rintro _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, hEq⟩
  obtain ⟨_, q₁, hq₁D, hq₁⟩ := ha₁
  obtain ⟨_, q₂, hq₂D, hq₂⟩ := ha₂
  have ha_diff : a₂ - a₁ = ((r₁ - r₂ : ℚ) : ℝ) := by
    push_cast
    linarith
  have hrep : ratCosetRep a₂ = ratCosetRep a₁ := ratCosetRep_eq_of_rat_sub ⟨r₁ - r₂, ha_diff⟩
  have hq_eq : ((r₁ - r₂ : ℚ) : ℝ) = ((q₂ - q₁ : ℚ) : ℝ) := by
    push_cast
    linarith [hq₁, hq₂, hrep]
  have hq_rat : r₁ - r₂ = q₂ - q₁ := by exact_mod_cast hq_eq
  exact hr (hq_rat ▸ sub_mem_dyadicRationals hq₂D hq₁D)

/-- For every open set $U \subseteq \mathbb{R}$ meeting $[0, 1)$, the intersection
`hofmannLawsonDenseSet ∩ U` is not Lebesgue measurable (hence not Borel). -/
theorem not_measurableSet_hofmannLawsonDenseSet_inter {U : Set ℝ} (hU : IsOpen U)
    (hne : (U ∩ Set.Ico (0 : ℝ) 1).Nonempty) :
    ¬ MeasurableSet (hofmannLawsonDenseSet ∩ U) := by
  intro hmeas
  obtain ⟨x₀, hx₀U, hx₀0, hx₀1⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  let a₀ : ℝ := x₀ + min (ε / 4) ((1 - x₀) / 4)
  let b₀ : ℝ := x₀ + min (ε / 2) ((1 - x₀) / 2)
  have hab : a₀ < b₀ := by
    have h1 : min (ε / 4) ((1 - x₀) / 4) < min (ε / 2) ((1 - x₀) / 2) :=
      min_lt_min (by linarith) (by linarith [sub_pos.mpr hx₀1])
    linarith
  have hIoo_sub : Set.Ioo a₀ b₀ ⊆ U ∩ Set.Ico (0 : ℝ) 1 := by
    intro x ⟨hax, hxb⟩
    have hm1 : 0 < min (ε / 4) ((1 - x₀) / 4) :=
      lt_min (by linarith) (by linarith [sub_pos.mpr hx₀1])
    refine ⟨hball (Metric.mem_ball.mpr ?_), ?_, ?_⟩
    · rw [Real.dist_eq, abs_of_pos (by linarith)]
      have hle : min (ε / 2) ((1 - x₀) / 2) ≤ ε / 2 := min_le_left _ _
      linarith
    · linarith
    · have hle : min (ε / 2) ((1 - x₀) / 2) ≤ (1 - x₀) / 2 := min_le_right _ _
      linarith [sub_pos.mpr hx₀1]
  let B : Set ℝ := hofmannLawsonDenseSet ∩ Set.Ioo a₀ b₀
  have hBeq : B = (hofmannLawsonDenseSet ∩ U) ∩ Set.Ioo a₀ b₀ := by
    ext x
    exact ⟨fun ⟨hxA, hxI⟩ ↦ ⟨⟨hxA, (hIoo_sub hxI).1⟩, hxI⟩, fun ⟨⟨hxA, _⟩, hxI⟩ ↦ ⟨hxA, hxI⟩⟩
  have hBmeas : MeasurableSet B := hBeq ▸ hmeas.inter measurableSet_Ioo
  let r : ℕ → ℚ := fun m ↦ (1 : ℚ) / (3 : ℚ) ^ (m + 1)
  let T : ℕ → Set ℝ := fun m ↦ (fun x : ℝ ↦ x + (r m : ℝ)) '' B
  have hTeq : ∀ m : ℕ, T m = (fun x : ℝ ↦ x + (-(r m : ℝ))) ⁻¹' B := by
    intro m
    ext y
    simp only [T, mem_image, mem_preimage]
    exact ⟨fun ⟨x, hxB, hxy⟩ ↦ by convert hxB using 1; linarith,
      fun hyB ↦ ⟨y + -(r m : ℝ), hyB, by ring⟩⟩
  have hTmeas : ∀ m : ℕ, MeasurableSet (T m) := fun m ↦
    hTeq m ▸ hBmeas.preimage (measurable_add_const _)
  have hTvol : ∀ m : ℕ, volume (T m) = volume B := fun m ↦
    hTeq m ▸ MeasureTheory.measure_preimage_add_right volume _ B
  have hTdisj : Pairwise (Function.onFun Disjoint T) := by
    intro m k hmk
    refine Disjoint.mono (image_mono inter_subset_left) (image_mono inter_subset_left) ?_
    refine disjoint_translate_hofmannLawsonDenseSet ?_
    rcases lt_or_gt_of_ne hmk with hlt | hgt
    · exact three_pow_sub_not_mem_dyadic (by omega) (by omega)
    · intro hmem
      have hneg : r k - r m ∈ dyadicRationals := by
        simpa using sub_mem_dyadicRationals zero_mem_dyadicRationals hmem
      exact three_pow_sub_not_mem_dyadic (by omega) (by omega) hneg
  have hTsub : (⋃ m : ℕ, T m) ⊆ Set.Ioo a₀ (b₀ + 1) := by
    refine iUnion_subset fun m ↦ ?_
    rintro _ ⟨x, ⟨_, hxa, hxb⟩, rfl⟩
    have hr0 : (0 : ℝ) < (r m : ℝ) := by
      simp only [r, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
      positivity
    have hr1 : (r m : ℝ) ≤ 1 := by
      simp only [r, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
      have : (1 : ℝ) ≤ (3 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
      exact div_le_one_of_le₀ this (by positivity)
    exact ⟨by linarith, by linarith⟩
  have hvol_sum : (∑' m : ℕ, volume B) < ⊤ := by
    calc
      (∑' m : ℕ, volume B) = ∑' m : ℕ, volume (T m) := by simp [hTvol]
      _ = volume (⋃ m : ℕ, T m) := (measure_iUnion hTdisj hTmeas).symm
      _ ≤ volume (Set.Ioo a₀ (b₀ + 1)) := measure_mono hTsub
      _ = ENNReal.ofReal (b₀ + 1 - a₀) := Real.volume_Ioo
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hBzero : volume B = 0 := by
    by_contra hBne
    have htop : (∑' _ : ℕ, volume B) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hBne
    exact not_lt_of_ge htop.ge hvol_sum
  let I' : Set ℝ := Set.Ioo ((a₀ + b₀) / 2) b₀
  have hI'cov : I' ⊆ ⋃ q : ℚ, (fun x : ℝ ↦ x + (q : ℝ)) '' B := by
    intro y ⟨hy1, hy2⟩
    obtain ⟨s, hs⟩ := sub_ratCosetRep_mem_rat y
    obtain ⟨d, hdD, hda, hds⟩ := exists_dyadic_in_Ioo (a := (s : ℝ) - (y - a₀)) (b := (s : ℝ))
      (by linarith)
    let q : ℚ := s - d
    let x : ℝ := y - (q : ℝ)
    have hq_eq : (q : ℝ) = (s : ℝ) - (d : ℝ) := by simp [q]
    have hxI : x ∈ Set.Ioo a₀ b₀ := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    have hxA : x ∈ hofmannLawsonDenseSet := by
      refine ⟨(hIoo_sub hxI).2, d, hdD, ?_⟩
      have hxy : x - y = ((-q : ℚ) : ℝ) := by dsimp [x]; push_cast; ring
      rw [ratCosetRep_eq_of_rat_sub ⟨-q, hxy⟩]
      have : x - ratCosetRep y = (y - ratCosetRep y) - (q : ℝ) := by dsimp [x]; ring
      rw [this, hs]
      linarith
    exact mem_iUnion.mpr ⟨q, x, ⟨hxA, hxI⟩, by dsimp [x]; ring⟩
  have hQzero : ∀ q : ℚ, volume ((fun x : ℝ ↦ x + (q : ℝ)) '' B) = 0 := by
    intro q
    have heq : (fun x : ℝ ↦ x + (q : ℝ)) '' B = (fun x : ℝ ↦ x + (-(q : ℝ))) ⁻¹' B := by
      ext y
      simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨x, hxB, hxy⟩ ↦ by convert hxB using 1; linarith,
        fun hyB ↦ ⟨y + -(q : ℝ), hyB, by ring⟩⟩
    rw [heq, MeasureTheory.measure_preimage_add_right volume _ B, hBzero]
  have hI'zero : volume I' = 0 :=
    measure_mono_null hI'cov (measure_iUnion_null hQzero)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hI'zero
  linarith

end DenseNonBorelSet

/-! ### Part 3: The Hofmann--Lawson space and empty interior of compact subsets -/

section HofmannLawsonDefinition

/-- The closed unit interval $[0, 1]$ with its standard Euclidean subspace topology. -/
abbrev HLUnitInterval := Set.Icc (0 : ℝ) 1

/-- The half-open interval $[0, 1)$ equipped with the Scott topology under the reverse order. -/
abbrev HLHalfOpenScott := Topology.WithScott (Set.Ico (0 : ℝ) 1)ᵒᵈ

/-- The ambient product space $[0, 1] \times [0, 1)_{\mathrm{Scott}^{\mathrm{op}}}$. -/
abbrev HLAmbientSpace := HLUnitInterval × HLHalfOpenScott

private def hlDualUnwrap (a : (Set.Ico (0 : ℝ) 1)ᵒᵈ) : Set.Ico (0 : ℝ) 1 :=
  OrderDual.ofDual a

private def hlScottVal (s : HLHalfOpenScott) : ℝ :=
  (hlDualUnwrap (Topology.WithScott.ofScott s)).1

private lemma hlScottVal_nonneg (s : HLHalfOpenScott) : 0 ≤ hlScottVal s :=
  (hlDualUnwrap (Topology.WithScott.ofScott s)).2.1

private lemma hlScottVal_lt_one (s : HLHalfOpenScott) : hlScottVal s < 1 :=
  (hlDualUnwrap (Topology.WithScott.ofScott s)).2.2

private def mkHLScott (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : HLHalfOpenScott :=
  Topology.WithScott.toScott (OrderDual.toDual ⟨r, hr0, hr1⟩)

private lemma hlScottVal_mkHLScott {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    hlScottVal (mkHLScott r hr0 hr1) = r :=
  rfl

private lemma isOpen_hlScott_lt (r : ℝ) :
    IsOpen {s : HLHalfOpenScott | hlScottVal s < r} := by
  let u : Set (Set.Ico (0 : ℝ) 1)ᵒᵈ := {a | (hlDualUnwrap a).1 < r}
  change IsOpen (Topology.WithScott.ofScott ⁻¹' u)
  rw [Topology.WithScott.isOpen_iff_isUpperSet_and_scottHausdorff_open']
  refine ⟨fun a b hab ha ↦ ?_, ?_⟩
  · have hle : (hlDualUnwrap b).1 ≤ (hlDualUnwrap a).1 := hab
    exact lt_of_le_of_lt hle ha
  · intro d _ hne _ a hlub ha
    have ha' : (hlDualUnwrap a).1 < r := ha
    by_contra hnot
    have hrbnd : ∀ b ∈ d, r ≤ (hlDualUnwrap b).1 := by
      intro b hbd
      by_contra hbr
      push Not at hbr
      refine hnot ⟨b, hbd, fun e ⟨hbe, _⟩ ↦ ?_⟩
      have heb : (hlDualUnwrap e).1 ≤ (hlDualUnwrap b).1 := hbe
      exact lt_of_le_of_lt heb hbr
    obtain ⟨b₀, hb₀⟩ := hne
    have hr_lt_one : r < 1 := lt_of_le_of_lt (hrbnd b₀ hb₀) (hlDualUnwrap b₀).2.2
    have ha_nonneg : 0 ≤ (hlDualUnwrap a).1 := (hlDualUnwrap a).2.1
    let r₀ : Set.Ico (0 : ℝ) 1 := ⟨r, le_trans ha_nonneg ha'.le, hr_lt_one⟩
    have hr₀_ub : OrderDual.toDual r₀ ∈ upperBounds d := fun b hbd ↦ hrbnd b hbd
    have hle : a ≤ OrderDual.toDual r₀ := hlub.2 hr₀_ub
    have hle' : r ≤ (hlDualUnwrap a).1 := hle
    exact not_lt_of_ge hle' ha'

private lemma isOpen_hlHalfOpenScott_iff {U : Set HLHalfOpenScott} :
    IsOpen U ↔ ∃ r : ℝ, U = {s : HLHalfOpenScott | hlScottVal s < r} := by
  refine ⟨fun hU ↦ ?_, ?_⟩
  · by_cases hUniv : U = Set.univ
    · refine ⟨2, hUniv ▸ ?_⟩
      ext s
      simp only [mem_univ, mem_ofPred_eq, true_iff]
      linarith [hlScottVal_lt_one s]
    · have hUc_ne : Uᶜ.Nonempty := nonempty_compl.mpr hUniv
      let S : Set ℝ := hlScottVal '' Uᶜ
      have hSne : S.Nonempty := hUc_ne.image _
      have hSbdd : BddBelow S :=
        ⟨0, fun _ hy ↦ by obtain ⟨s, _, rfl⟩ := hy; exact hlScottVal_nonneg s⟩
      let r : ℝ := sInf S
      have hr0 : 0 ≤ r :=
        le_csInf hSne fun _ hy ↦ by obtain ⟨s, _, rfl⟩ := hy; exact hlScottVal_nonneg s
      obtain ⟨s₀, hs₀⟩ := hUc_ne
      have hr1 : r < 1 :=
        lt_of_le_of_lt (csInf_le hSbdd (mem_image_of_mem hlScottVal hs₀)) (hlScottVal_lt_one s₀)
      have hUc_lower : ∀ s₁ s₂ : HLHalfOpenScott, s₁ ∈ Uᶜ → hlScottVal s₁ ≤ hlScottVal s₂ →
          s₂ ∈ Uᶜ := by
        intro s₁ s₂ hs₁ hle hs₂
        have hup := Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) hU
        have hle' : s₂ ≤ s₁ := hle
        exact hs₁ (hup hle' hs₂)
      have hr_mem_Uc : mkHLScott r hr0 hr1 ∈ Uᶜ := by
        let d : Set (Set.Ico (0 : ℝ) 1)ᵒᵈ := {a | r < (hlDualUnwrap a).1}
        have hd_ne : d.Nonempty := by
          refine ⟨OrderDual.toDual ⟨(r + 1) / 2, by linarith, by linarith⟩, ?_⟩
          change r < (r + 1) / 2
          linarith
        have hd_dir : DirectedOn (· ≤ ·) d := (isChain_of_trichotomous d).directedOn
        have hd_lub : IsLUB d (OrderDual.toDual ⟨r, hr0, hr1⟩) := by
          refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
          · change r ≤ (hlDualUnwrap a).1
            exact le_of_lt ha
          · change (hlDualUnwrap b).1 ≤ r
            by_contra hgt
            push Not at hgt
            let mid : (Set.Ico (0 : ℝ) 1)ᵒᵈ :=
              OrderDual.toDual ⟨(r + (hlDualUnwrap b).1) / 2,
                by linarith, by linarith [(hlDualUnwrap b).2.2]⟩
            have hmid_d : mid ∈ d := by
              change r < (r + (hlDualUnwrap b).1) / 2
              linarith
            have hmid_le : mid ≤ b := hb hmid_d
            have hmid_ge : (hlDualUnwrap b).1 ≤ (r + (hlDualUnwrap b).1) / 2 := hmid_le
            linarith
        have hd_sub : d ⊆ Topology.WithScott.ofScott ⁻¹' Uᶜ := by
          intro a ha
          have hlt : sInf S < (hlDualUnwrap a).1 := ha
          obtain ⟨_, ⟨s₁, hs₁Uc, rfl⟩, hs₁a⟩ := (csInf_lt_iff hSbdd hSne).mp hlt
          exact hUc_lower s₁ (Topology.WithScott.toScott a) hs₁Uc hs₁a.le
        have hcl : IsClosed (Topology.WithScott.ofScott ⁻¹' Uᶜ) := hU.isClosed_compl
        exact Topology.IsScott.dirSupClosed_of_isClosed hcl hd_sub hd_ne hd_dir hd_lub
      refine ⟨r, ?_⟩
      ext s
      simp only [mem_ofPred_eq]
      refine ⟨fun hsU ↦ ?_, fun hsr ↦ ?_⟩
      · by_contra hge
        push Not at hge
        have hge' : hlScottVal (mkHLScott r hr0 hr1) ≤ hlScottVal s := hge
        exact hUc_lower (mkHLScott r hr0 hr1) s hr_mem_Uc hge' hsU
      · by_contra hsUc
        exact not_lt_of_ge (csInf_le hSbdd ⟨s, hsUc, rfl⟩) hsr
  · rintro ⟨r, rfl⟩
    exact isOpen_hlScott_lt r

/-- The subset of $[0, 1] \times [0, 1)_{\mathrm{Scott}^{\mathrm{op}}}$ defining the
Hofmann--Lawson space:
$E = (A \times (J \cap \mathbb{Q})) \cup ((I \setminus A) \times (J \setminus \mathbb{Q}))$. -/
@[expose] def hofmannLawsonCarrier : Set HLAmbientSpace :=
  {p | ((p.1 : ℝ) ∈ hofmannLawsonDenseSet ∧
          ((OrderDual.ofDual (Topology.WithScott.ofScott p.2) : Set.Ico (0 : ℝ) 1) : ℝ) ∈
            Set.range ((↑) : ℚ → ℝ)) ∨
       ((p.1 : ℝ) ∉ hofmannLawsonDenseSet ∧
          ((OrderDual.ofDual (Topology.WithScott.ofScott p.2) : Set.Ico (0 : ℝ) 1) : ℝ) ∉
            Set.range ((↑) : ℚ → ℝ))}

/-- Unfolding formula for `hofmannLawsonCarrier`. -/
theorem hofmannLawsonCarrier_def :
    hofmannLawsonCarrier =
      {p : HLAmbientSpace |
        ((p.1 : ℝ) ∈ hofmannLawsonDenseSet ∧
          ((OrderDual.ofDual (Topology.WithScott.ofScott p.2) : Set.Ico (0 : ℝ) 1) : ℝ) ∈
            Set.range ((↑) : ℚ → ℝ)) ∨
        ((p.1 : ℝ) ∉ hofmannLawsonDenseSet ∧
          ((OrderDual.ofDual (Topology.WithScott.ofScott p.2) : Set.Ico (0 : ℝ) 1) : ℝ) ∉
            Set.range ((↑) : ℚ → ℝ))} :=
  rfl

/-- Membership characterization for `hofmannLawsonCarrier`. -/
@[simp, grind =]
theorem mem_hofmannLawsonCarrier_iff {p : HLAmbientSpace} :
    p ∈ hofmannLawsonCarrier ↔
      ((p.1 : ℝ) ∈ hofmannLawsonDenseSet ∧
          ((OrderDual.ofDual (Topology.WithScott.ofScott p.2) : Set.Ico (0 : ℝ) 1) : ℝ) ∈
            Set.range ((↑) : ℚ → ℝ)) ∨
       ((p.1 : ℝ) ∉ hofmannLawsonDenseSet ∧
          ((OrderDual.ofDual (Topology.WithScott.ofScott p.2) : Set.Ico (0 : ℝ) 1) : ℝ) ∉
            Set.range ((↑) : ℚ → ℝ)) :=
  Iff.rfl

/-- The Hofmann--Lawson space $E$ equipped with the subspace topology from
$[0, 1] \times [0, 1)_{\mathrm{Scott}^{\mathrm{op}}}$. -/
abbrev HofmannLawsonSpace := {p : HLAmbientSpace // p ∈ hofmannLawsonCarrier}

private lemma hlAmbient_subset_of_inter_carrier_subset {G H : Set HLAmbientSpace}
    (hG : IsOpen G) (hH : IsOpen H)
    (hsub : (Subtype.val ⁻¹' G : Set HofmannLawsonSpace) ⊆ Subtype.val ⁻¹' H) :
    G ⊆ H := by
  intro ⟨x, s⟩ hxG
  by_contra hxH
  let f : HLHalfOpenScott → HLAmbientSpace := Prod.mk x
  have hf : Continuous f := continuous_const.prodMk continuous_id
  obtain ⟨g, hg⟩ := isOpen_hlHalfOpenScott_iff.mp (hG.preimage hf)
  obtain ⟨h, hh⟩ := isOpen_hlHalfOpenScott_iff.mp (hH.preimage hf)
  have hsg : hlScottVal s < g := by
    have : s ∈ f ⁻¹' G := hxG
    rw [hg] at this
    exact this
  have hsh : h ≤ hlScottVal s := by
    by_contra hlt
    push Not at hlt
    apply hxH
    change s ∈ f ⁻¹' H
    rw [hh]
    exact hlt
  let a : ℝ := max h 0
  let b : ℝ := min g 1
  have hab : a < b := by
    refine lt_min (max_lt (lt_of_le_of_lt hsh hsg) (lt_of_le_of_lt (hlScottVal_nonneg s) hsg)) ?_
    exact max_lt (lt_of_le_of_lt hsh (hlScottVal_lt_one s)) zero_lt_one
  by_cases hxA : (x : ℝ) ∈ hofmannLawsonDenseSet
  · obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
    let t₀ : HLHalfOpenScott := mkHLScott (q : ℝ)
      (le_trans (le_max_right h 0) haq.le) (lt_of_lt_of_le hqb (min_le_right g 1))
    have ht₀E : (x, t₀) ∈ hofmannLawsonCarrier := Or.inl ⟨hxA, ⟨q, rfl⟩⟩
    have ht₀G : (x, t₀) ∈ G := by
      change t₀ ∈ f ⁻¹' G
      rw [hg]
      change (q : ℝ) < g
      exact lt_of_lt_of_le hqb (min_le_left g 1)
    have ht₀H : (x, t₀) ∈ H := hsub (a := ⟨(x, t₀), ht₀E⟩) ht₀G
    have hq_lt : (q : ℝ) < h := by
      have : t₀ ∈ f ⁻¹' H := ht₀H
      rw [hh] at this
      exact this
    exact not_lt_of_ge (le_trans (le_max_left h 0) haq.le) hq_lt
  · obtain ⟨y, hyirr, hay, hyb⟩ := exists_irrational_btwn hab
    let t₀ : HLHalfOpenScott := mkHLScott y
      (le_trans (le_max_right h 0) hay.le) (lt_of_lt_of_le hyb (min_le_right g 1))
    have ht₀E : (x, t₀) ∈ hofmannLawsonCarrier := Or.inr ⟨hxA, hyirr⟩
    have ht₀G : (x, t₀) ∈ G := by
      change t₀ ∈ f ⁻¹' G
      rw [hg]
      change y < g
      exact lt_of_lt_of_le hyb (min_le_left g 1)
    have ht₀H : (x, t₀) ∈ H := hsub (a := ⟨(x, t₀), ht₀E⟩) ht₀G
    have hy_lt : y < h := by
      have : t₀ ∈ f ⁻¹' H := ht₀H
      rw [hh] at this
      exact this
    exact not_lt_of_ge (le_trans (le_max_left h 0) hay.le) hy_lt

/-- **Claim 1 (Theorem 3.2)**: Restriction $G \mapsto G \cap E$ induces an order-isomorphism
between the open-set lattices of $Y = [0, 1] \times [0, 1)_{\mathrm{Scott}^{\mathrm{op}}}$ and
the Hofmann--Lawson space $E$. -/
noncomputable def opensOrderIso_hofmannLawson :
    TopologicalSpace.Opens HLAmbientSpace ≃o TopologicalSpace.Opens HofmannLawsonSpace where
  toFun G := ⟨Subtype.val ⁻¹' (G : Set HLAmbientSpace), G.isOpen.preimage continuous_subtype_val⟩
  invFun U :=
    ⟨⋃₀ {G : Set HLAmbientSpace | IsOpen G ∧ Subtype.val ⁻¹' G ⊆ (U : Set HofmannLawsonSpace)},
      isOpen_sUnion fun _ hG ↦ hG.1⟩
  left_inv G := by
    apply TopologicalSpace.Opens.ext
    refine Subset.antisymm
      (sUnion_subset fun H ⟨hHopen, hHsub⟩ ↦
        hlAmbient_subset_of_inter_carrier_subset hHopen G.isOpen hHsub)
      (subset_sUnion_of_mem ⟨G.isOpen, Subset.rfl⟩)
  right_inv U := by
    apply TopologicalSpace.Opens.ext
    ext p
    simp only [TopologicalSpace.Opens.coe_mk, mem_preimage, mem_sUnion, mem_ofPred_eq]
    refine ⟨fun ⟨G, ⟨_, hGU⟩, hpG⟩ ↦ hGU hpG, fun hpU ↦ ?_⟩
    obtain ⟨G, hGopen, hGU⟩ := isOpen_induced_iff.mp U.isOpen
    exact ⟨G, ⟨hGopen, hGU.subset⟩, hGU.symm.subset hpU⟩
  map_rel_iff' {G₁ G₂} :=
    ⟨fun hsub ↦ hlAmbient_subset_of_inter_carrier_subset G₁.isOpen G₂.isOpen hsub,
      fun hle _ hp ↦ hle hp⟩

private lemma exists_max_hlScottVal_of_isCompact {C : Set HLHalfOpenScott} (hC : IsCompact C)
    (hCne : C.Nonempty) :
    ∃ s₀ ∈ C, ∀ s ∈ C, hlScottVal s ≤ hlScottVal s₀ := by
  by_contra hnot
  push Not at hnot
  let 𝒰 : C → Set HLHalfOpenScott := fun c ↦ {s | hlScottVal s < hlScottVal (hnot c.1 c.2).choose}
  have h𝒰open : ∀ c : C, IsOpen (𝒰 c) := fun _ ↦ isOpen_hlScott_lt _
  have h𝒰cov : C ⊆ ⋃ c : C, 𝒰 c := fun s hs ↦
    mem_iUnion.mpr ⟨⟨s, hs⟩, (hnot s hs).choose_spec.2⟩
  obtain ⟨F, hF⟩ := hC.elim_finite_subcover 𝒰 h𝒰open h𝒰cov
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · obtain ⟨s₀, hs₀⟩ := hCne
    have hmem := hF hs₀
    simp at hmem
  · let g : C → ℝ := fun c ↦ hlScottVal (hnot c.1 c.2).choose
    obtain ⟨c_max, hc_max_F, hc_max⟩ := Finset.exists_max_image F g hFne
    let s_max : HLHalfOpenScott := (hnot c_max.1 c_max.2).choose
    have hs_max_C : s_max ∈ C := (hnot c_max.1 c_max.2).choose_spec.1
    obtain ⟨c, hcF, hsc⟩ := mem_iUnion₂.mp (hF hs_max_C)
    exact not_lt_of_ge (hc_max c hcF) hsc

/-- Every compact subset of the Hofmann--Lawson space has empty interior. -/
theorem isEmpty_interior_of_isCompact_hofmannLawson {K : Set HofmannLawsonSpace}
    (hK : IsCompact K) :
    interior K = ∅ := by
  by_contra hemp
  have hne : (interior K).Nonempty := nonempty_iff_ne_empty.mpr hemp
  obtain ⟨W, hWopen, hWint⟩ := isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior K))
  rw [← hWint] at hne
  obtain ⟨p₀, hp₀W⟩ := hne
  obtain ⟨U₁, U₂, hU₁open, hU₂open, hp₀U₁, hp₀U₂, hUprod⟩ :=
    (isOpen_prod_iff (s := W)).mp hWopen p₀.1.1 p₀.1.2 hp₀W
  obtain ⟨r₂, rfl⟩ := isOpen_hlHalfOpenScott_iff.mp hU₂open
  have hr₂_pos : 0 < r₂ := lt_of_le_of_lt (hlScottVal_nonneg p₀.1.2) hp₀U₂
  obtain ⟨U_real, hU_real_open, hU₁_eq⟩ := isOpen_induced_iff.mp hU₁open
  let K_amb : Set HLAmbientSpace := Subtype.val '' K
  have hK_amb_comp : IsCompact K_amb := hK.image continuous_subtype_val
  let P : ℝ → Set ℝ := fun t ↦
    (fun x : HLUnitInterval ↦ (x : ℝ)) ''
      (Prod.fst '' (K_amb ∩ (Set.univ ×ˢ {s : HLHalfOpenScott | t ≤ hlScottVal s})))
  have hP_closed : ∀ t : ℝ, IsClosed (P t) := by
    intro t
    have hF_closed :
        IsClosed ((Set.univ : Set HLUnitInterval) ×ˢ {s : HLHalfOpenScott | t ≤ hlScottVal s}) := by
      refine isClosed_univ.prod ?_
      rw [← isOpen_compl_iff]
      convert isOpen_hlScott_lt t using 1
      ext s
      simp
    have hcomp : IsCompact (K_amb ∩ (Set.univ ×ˢ {s : HLHalfOpenScott | t ≤ hlScottVal s})) :=
      hK_amb_comp.inter_right hF_closed
    exact ((hcomp.image continuous_fst).image continuous_subtype_val).isClosed
  let Q_rat : ℚ → Set ℝ := fun q ↦
    P (q : ℝ) \ ⋃ n : ℕ, P ((q : ℝ) + 1 / ((n + 1 : ℕ) : ℝ))
  have hQ_meas : ∀ q : ℚ, MeasurableSet (Q_rat q) := fun q ↦
    (hP_closed _).measurableSet.diff
      (MeasurableSet.iUnion fun n ↦ (hP_closed _).measurableSet)
  let M_set : Set ℝ := ⋃ q : ℚ, Q_rat q
  have hM_meas : MeasurableSet M_set := MeasurableSet.iUnion hQ_meas
  have hAU_eq : hofmannLawsonDenseSet ∩ U_real = M_set ∩ U_real := by
    ext x
    simp only [mem_inter_iff]
    refine ⟨fun ⟨hxA, hxU⟩ ↦ ⟨?_, hxU⟩, fun ⟨hxM, hxU⟩ ↦ ⟨?_, hxU⟩⟩
    · have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Ico_subset_Icc_self hxA.1
      let x' : HLUnitInterval := ⟨x, hxIcc⟩
      have hx'U₁ : x' ∈ U₁ := hU₁_eq ▸ hxU
      let s₀ : HLHalfOpenScott := mkHLScott 0 le_rfl zero_lt_one
      have hs₀U₂ : hlScottVal s₀ < r₂ := hr₂_pos
      have hpE : (x', s₀) ∈ hofmannLawsonCarrier := Or.inl ⟨hxA, ⟨0, by simp [s₀, mkHLScott]⟩⟩
      have hpK : ⟨(x', s₀), hpE⟩ ∈ K :=
        interior_subset (hWint ▸ hUprod ⟨hx'U₁, hs₀U₂⟩)
      let C_x : Set HLHalfOpenScott :=
        Prod.snd '' (K_amb ∩ ({x'} ×ˢ Set.univ))
      have hCx_comp : IsCompact C_x :=
        (hK_amb_comp.inter_right (isClosed_singleton.prod isClosed_univ)).image continuous_snd
      have hCx_ne : C_x.Nonempty := ⟨s₀, (x', s₀), ⟨⟨⟨(x', s₀), hpE⟩, hpK, rfl⟩, rfl, trivial⟩, rfl⟩
      obtain ⟨s_max, hs_max_mem, hs_max_ge⟩ := exists_max_hlScottVal_of_isCompact hCx_comp hCx_ne
      obtain ⟨p_max, ⟨⟨p_sub, hp_sub_K, hp_sub_val⟩, hp_fst, _⟩, hp_snd⟩ := hs_max_mem
      have hp_max_eq : p_max = (x', s_max) := Prod.ext hp_fst hp_snd
      have hp_max_E : (x', s_max) ∈ hofmannLawsonCarrier := by
        rw [← hp_max_eq, ← hp_sub_val]
        exact p_sub.2
      obtain ⟨q, hq⟩ : hlScottVal s_max ∈ Set.range ((↑) : ℚ → ℝ) := by
        rcases hp_max_E with ⟨_, hq⟩ | ⟨hnotA, _⟩
        · exact hq
        · exact False.elim (hnotA hxA)
      refine mem_iUnion.mpr ⟨q, ?_, ?_⟩
      · refine ⟨x', ⟨(x', s_max), ⟨⟨p_sub, hp_sub_K, hp_sub_val.trans hp_max_eq⟩, trivial, ?_⟩,
          rfl⟩, rfl⟩
        change (q : ℝ) ≤ hlScottVal s_max
        exact hq.le
      · rw [mem_iUnion]
        rintro ⟨n, y', ⟨p', ⟨hp'K, _, hp'_ge⟩, hp'_fst⟩, hy'_val⟩
        have hy'_eq : y' = x' := Subtype.ext hy'_val
        have hp'2_Cx : p'.2 ∈ C_x := ⟨p', ⟨hp'K, hp'_fst.trans hy'_eq, trivial⟩, rfl⟩
        have hle := hs_max_ge p'.2 hp'2_Cx
        have hge' : (q : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) ≤ hlScottVal p'.2 := hp'_ge
        have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
        linarith
    · obtain ⟨q, hxPq, hnot_gt⟩ := mem_iUnion.mp hxM
      obtain ⟨x', ⟨p_max, ⟨⟨p_sub, hp_sub_K, hp_sub_val⟩, _, hp_ge⟩, hp_fst⟩, hx'_val⟩ := hxPq
      let C_x : Set HLHalfOpenScott := Prod.snd '' (K_amb ∩ ({x'} ×ˢ Set.univ))
      have hCx_comp : IsCompact C_x :=
        (hK_amb_comp.inter_right (isClosed_singleton.prod isClosed_univ)).image continuous_snd
      have hCx_ne : C_x.Nonempty :=
        ⟨p_max.2, p_max, ⟨⟨p_sub, hp_sub_K, hp_sub_val⟩, hp_fst, trivial⟩, rfl⟩
      obtain ⟨s_max, hs_max_mem, hs_max_ge⟩ := exists_max_hlScottVal_of_isCompact hCx_comp hCx_ne
      obtain ⟨p_top, ⟨⟨p_top_sub, hp_top_K, hp_top_val⟩, hp_top_fst, _⟩, hp_top_snd⟩ := hs_max_mem
      have hp_top_eq : p_top = (x', s_max) := Prod.ext hp_top_fst hp_top_snd
      have hs_max_ge_q : (q : ℝ) ≤ hlScottVal s_max := by
        have hp_max_snd : p_max.2 ∈ C_x :=
          ⟨p_max, ⟨⟨p_sub, hp_sub_K, hp_sub_val⟩, hp_fst, trivial⟩, rfl⟩
        exact le_trans hp_ge (hs_max_ge p_max.2 hp_max_snd)
      have hs_max_le_q : hlScottVal s_max ≤ (q : ℝ) := by
        by_contra hgt
        push Not at hgt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
        apply hnot_gt
        refine mem_iUnion.mpr ⟨n, x', ⟨p_top, ⟨⟨p_top_sub, hp_top_K, hp_top_val⟩, trivial, ?_⟩,
          hp_top_fst⟩, hx'_val⟩
        change (q : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) ≤ hlScottVal p_top.2
        rw [hp_top_snd]
        push_cast at hn ⊢
        linarith
      have hs_max_eq : hlScottVal s_max = (q : ℝ) := le_antisymm hs_max_le_q hs_max_ge_q
      have hp_top_E : (x', s_max) ∈ hofmannLawsonCarrier := by
        rw [← hp_top_eq, ← hp_top_val]
        exact p_top_sub.2
      rw [← hx'_val]
      rcases hp_top_E with ⟨hx'A, _⟩ | ⟨_, hnot_rat⟩
      · exact hx'A
      · exact False.elim (hnot_rat ⟨q, hs_max_eq.symm⟩)
  have hU_meet : (U_real ∩ Set.Ico (0 : ℝ) 1).Nonempty := by
    have hp₀_Ureal : (p₀.1.1 : ℝ) ∈ U_real := hU₁_eq.symm.subset hp₀U₁
    by_cases hp₀_lt1 : (p₀.1.1 : ℝ) < 1
    · exact ⟨p₀.1.1, hp₀_Ureal, p₀.1.1.2.1, hp₀_lt1⟩
    · have hp₀_eq1 : (p₀.1.1 : ℝ) = 1 := le_antisymm p₀.1.1.2.2 (not_lt.mp hp₀_lt1)
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_real_open 1 (hp₀_eq1 ▸ hp₀_Ureal)
      let y : ℝ := 1 - min (δ / 2) (1 / 2)
      have hm_pos : 0 < min (δ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
      refine ⟨y, hball (Metric.mem_ball.mpr ?_), ?_, ?_⟩
      · rw [Real.dist_eq, abs_of_neg (by dsimp [y]; linarith)]
        have hle : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
        dsimp [y]
        linarith
      · have hle : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
        dsimp [y]
        linarith
      · dsimp [y]
        linarith
  exact not_measurableSet_hofmannLawsonDenseSet_inter hU_real_open hU_meet
    (hAU_eq ▸ hM_meas.inter hU_real_open.measurableSet)

end HofmannLawsonDefinition

/-! ### Part 4: Theorem 3.2 — $E$ is not open well-filtered, whereas $Q(E)$ is open well-filtered -/

section Theorem32

private def hlSeqAmbient (n : ℕ) : Set HLAmbientSpace :=
  {x : HLUnitInterval | 1 - 1 / ((n + 3 : ℕ) : ℝ) < (x : ℝ)} ×ˢ
    {s : HLHalfOpenScott | hlScottVal s < 1 / 2 + 1 / ((n + 3 : ℕ) : ℝ)}

private lemma isOpen_hlSeqAmbient (n : ℕ) : IsOpen (hlSeqAmbient n) :=
  (isOpen_lt continuous_const continuous_subtype_val).prod (isOpen_hlScott_lt _)

private lemma isCompact_hlScott_le {r : ℝ} (hr1 : r < 1) :
    IsCompact {s : HLHalfOpenScott | hlScottVal s ≤ r} := by
  by_cases hr0 : r < 0
  · have hemp : {s : HLHalfOpenScott | hlScottVal s ≤ r} = ∅ := by
      ext s
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hr0 (hlScottVal_nonneg s)
    rw [hemp]
    exact isCompact_empty
  · push Not at hr0
    refine isCompact_of_finite_subcover fun U hUopen hUcov ↦ ?_
    let s_r : HLHalfOpenScott := mkHLScott r hr0 hr1
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hUcov (show hlScottVal s_r ≤ r from le_rfl))
    obtain ⟨r', hr'⟩ := isOpen_hlHalfOpenScott_iff.mp (hUopen i₀)
    have hrr' : r < r' := by
      rw [hr'] at hi₀
      exact hi₀
    refine ⟨{i₀}, fun s hs ↦ mem_iUnion₂.mpr ⟨i₀, Finset.mem_singleton_self i₀, ?_⟩⟩
    rw [hr']
    exact lt_of_le_of_lt hs hrr'

private lemma relCompact_hlSeqAmbient_succ (n : ℕ) :
    RelCompact (hlSeqAmbient (n + 1)) (hlSeqAmbient n) := by
  let K : Set HLAmbientSpace :=
    {x : HLUnitInterval | 1 - 1 / ((n + 4 : ℕ) : ℝ) ≤ (x : ℝ)} ×ˢ
      {s : HLHalfOpenScott | hlScottVal s ≤ 1 / 2 + 1 / ((n + 4 : ℕ) : ℝ)}
  have hr1 : 1 / 2 + 1 / ((n + 4 : ℕ) : ℝ) < 1 := by
    have hle : 1 / ((n + 4 : ℕ) : ℝ) ≤ 1 / 4 := by
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast (by omega : 4 ≤ n + 4)
    linarith
  have hKcomp : IsCompact K := by
    have : CompactSpace HLUnitInterval := isCompact_iff_compactSpace.mp isCompact_Icc
    exact (isClosed_le continuous_const continuous_subtype_val).isCompact.prod
      (isCompact_hlScott_le hr1)
  have hsub₁ : hlSeqAmbient (n + 1) ⊆ K := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    have hx' : 1 - 1 / ((n + 4 : ℕ) : ℝ) < (x : ℝ) := hx
    have hs' : hlScottVal s < 1 / 2 + 1 / ((n + 4 : ℕ) : ℝ) := hs
    exact ⟨le_of_lt hx', le_of_lt hs'⟩
  have hsub₂ : K ⊆ hlSeqAmbient n := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    have hx' : 1 - 1 / ((n + 4 : ℕ) : ℝ) ≤ (x : ℝ) := hx
    have hs' : hlScottVal s ≤ 1 / 2 + 1 / ((n + 4 : ℕ) : ℝ) := hs
    have hstep : 1 / ((n + 4 : ℕ) : ℝ) < 1 / ((n + 3 : ℕ) : ℝ) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      exact_mod_cast (by omega : n + 3 < n + 4)
    refine ⟨?_, ?_⟩
    · change 1 - 1 / ((n + 3 : ℕ) : ℝ) < (x : ℝ)
      linarith
    · change hlScottVal s < 1 / 2 + 1 / ((n + 3 : ℕ) : ℝ)
      linarith
  exact (relCompact_of_isCompact hsub₂ hKcomp).mono hsub₁ Subset.rfl

/-- **Theorem 3.2 (first part)**: The Hofmann--Lawson space is not open well-filtered. -/
theorem not_isOpenWellFilteredSpace_hofmannLawson :
    ¬ IsOpenWellFilteredSpace HofmannLawsonSpace := by
  intro hOWF
  let U : ℕ → Set HofmannLawsonSpace := fun n ↦ Subtype.val ⁻¹' hlSeqAmbient n
  have hUopen : ∀ n : ℕ, IsOpen (U n) := fun n ↦
    (isOpen_hlSeqAmbient n).preimage continuous_subtype_val
  have hUchain : IsRelCompactChain U := by
    intro n
    let O₁ : TopologicalSpace.Opens HLAmbientSpace :=
      ⟨hlSeqAmbient (n + 1), isOpen_hlSeqAmbient (n + 1)⟩
    let O₂ : TopologicalSpace.Opens HLAmbientSpace :=
      ⟨hlSeqAmbient n, isOpen_hlSeqAmbient n⟩
    have hway_amb : Order.WayBelow O₁ O₂ :=
      Opens.wayBelow_iff_relCompact.mpr (relCompact_hlSeqAmbient_succ n)
    have hway_sub : Order.WayBelow (opensOrderIso_hofmannLawson O₁)
        (opensOrderIso_hofmannLawson O₂) :=
      (PaperLib.OrderIso.wayBelow_iff opensOrderIso_hofmannLawson).mpr hway_amb
    exact Opens.wayBelow_iff_relCompact.mp hway_sub
  let G : Set HofmannLawsonSpace :=
    Subtype.val ⁻¹' (Set.univ ×ˢ {s : HLHalfOpenScott | hlScottVal s < 1 / 2})
  have hGopen : IsOpen G :=
    (isOpen_univ.prod (isOpen_hlScott_lt (1 / 2))).preimage continuous_subtype_val
  have hInter_sub : ⋂₀ Set.range U ⊆ G := by
    intro p hp
    have hp_all : ∀ n : ℕ, p ∈ U n := fun n ↦ hp (U n) (mem_range_self n)
    have hx_eq1 : (p.1.1 : ℝ) = 1 := by
      refine le_antisymm p.1.1.2.2 ?_
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have h1 : 1 / ((n + 3 : ℕ) : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (by omega : n + 1 ≤ n + 3)
      have hx_gt : 1 - 1 / ((n + 3 : ℕ) : ℝ) < (p.1.1 : ℝ) := (hp_all n).1
      push_cast at hn h1 hx_gt
      linarith
    have hs_le : hlScottVal p.1.2 ≤ 1 / 2 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      have h1 : 1 / ((n + 3 : ℕ) : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (by omega : n + 1 ≤ n + 3)
      have hs_lt : hlScottVal p.1.2 < 1 / 2 + 1 / ((n + 3 : ℕ) : ℝ) := (hp_all n).2
      push_cast at hn h1 hs_lt
      linarith
    have hx_notA : (p.1.1 : ℝ) ∉ hofmannLawsonDenseSet := by
      intro hxA
      have : (p.1.1 : ℝ) < 1 := hxA.1.2
      linarith
    have hs_not_rat : hlScottVal p.1.2 ∉ Set.range ((↑) : ℚ → ℝ) := by
      rcases p.2 with ⟨hxA, _⟩ | ⟨_, hnot_rat⟩
      · exact False.elim (hx_notA hxA)
      · exact hnot_rat
    have hs_ne_half : hlScottVal p.1.2 ≠ 1 / 2 := by
      intro heq
      exact hs_not_rat ⟨(1 : ℚ) / 2, by push_cast; exact heq.symm⟩
    exact ⟨trivial, lt_of_le_of_ne hs_le hs_ne_half⟩
  obtain ⟨_, ⟨n, rfl⟩, hUnG⟩ :=
    IsOpenWellFilteredSpace.exists_subset_of_sInter_subset
      hUchain.isRelCompactFilteredFamily_range (forall_mem_range.mpr hUopen) hGopen hInter_sub
  have h1_mem : (1 : ℝ) ∈ closure hofmannLawsonDenseSet := by
    rw [closure_hofmannLawsonDenseSet]
    exact ⟨zero_le_one, le_rfl⟩
  have hpos3 : (0 : ℝ) < 1 / ((n + 3 : ℕ) : ℝ) := by positivity
  have hnbhd : Set.Ioo (1 - 1 / ((n + 3 : ℕ) : ℝ)) 2 ∈ 𝓝 (1 : ℝ) :=
    Ioo_mem_nhds (by linarith) one_lt_two
  obtain ⟨a, ha_nbhd, haA⟩ := mem_closure_iff_nhds.mp h1_mem _ hnbhd
  let s_half : HLHalfOpenScott := mkHLScott (1 / 2) (by norm_num) (by norm_num)
  have hpE : (⟨a, Ico_subset_Icc_self haA.1⟩, s_half) ∈ hofmannLawsonCarrier :=
    Or.inl ⟨haA, ⟨(1 : ℚ) / 2, by push_cast; rfl⟩⟩
  let p : HofmannLawsonSpace := ⟨(⟨a, Ico_subset_Icc_self haA.1⟩, s_half), hpE⟩
  have hpUn : p ∈ U n := by
    refine ⟨ha_nbhd.1, ?_⟩
    change (1 / 2 : ℝ) < 1 / 2 + 1 / ((n + 3 : ℕ) : ℝ)
    linarith
  have hpG := hUnG hpUn
  have : (1 / 2 : ℝ) < 1 / 2 := hpG.2
  exact lt_irrefl _ this

/-- **Theorem 3.2 (second part)**: The Smyth power space $Q(E)$ of the Hofmann--Lawson space is
open well-filtered. -/
theorem isOpenWellFilteredSpace_smythPowerSpace_hofmannLawson :
    IsOpenWellFilteredSpace (SmythPowerSpace HofmannLawsonSpace) :=
  isOpenWellFilteredSpace_smythPowerSpace_of_empty_interior fun _ hK ↦
    isEmpty_interior_of_isCompact_hofmannLawson hK.isCompact

end Theorem32

end Papers.arxiv_2610_21578
