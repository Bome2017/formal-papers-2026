module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Lenzen, Lena Weis, "Tropical
   $k$-means clustering for phylogenetic trees", arXiv:2602.24095,
   https://arxiv.org/abs/2602.24095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24095.CoarseType
public import Papers.arxiv_2602_24095.TropicalKMeans
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-!
# Epsilon-Ultrametric Thickening, Rooted Triplets, and Combinatorial-Type Outlook

Formalizes Section 4.1 (`\epsilon`-ultrametrics, `epsBergmanThickening`, and open question
`q:epsilon_ultra_metric`), Section 4.2 (Pareto and co-Pareto properties for rooted triplets under
tropical convex hulls and the tropical median consensus tree), and Section 5 (`sec:outlook`,
max-tropical convexity of combinatorial-type cones and open `\zeta`-binary recovery question) of
Fabian Lenzen and Lena Weis, "Tropical $k$-means clustering for phylogenetic trees"
(`arXiv:2602.24095`, 2026).

## Main declarations

- Epsilon-ultrametrics and thickening (`q:epsilon_ultra_metric`):
  `Papers.arxiv_2602_24095.midThree`,
  `Papers.arxiv_2602_24095.isThreePoint_iff_le_midThree`,
  `Papers.arxiv_2602_24095.IsRawEpsUltrametric`,
  `Papers.arxiv_2602_24095.minZeroRep`,
  `Papers.arxiv_2602_24095.epsBergmanThickening`,
  `Papers.arxiv_2602_24095.epsBergmanThickening_zero`,
  `Papers.arxiv_2602_24095.bergmanFanKN_subset_epsBergmanThickening`,
  `Papers.arxiv_2602_24095.exists_mem_epsBergmanThickening_not_mem_bergmanFanKN`,
  `Papers.arxiv_2602_24095.not_mem_epsBergmanThickening_witness`,
  `Papers.arxiv_2602_24095.EpsBergmanThickeningQuestion`.
- Rooted triplets (Pareto and co-Pareto):
  `Papers.arxiv_2602_24095.HasRootedTriplet`,
  `Papers.arxiv_2602_24095.treeVec_hasRootedTriplet_iff`,
  `Papers.arxiv_2602_24095.hasRootedTriplet_tropConvexHull`,
  `Papers.arxiv_2602_24095.hasRootedTriplet_tropicalMedian`,
  `Papers.arxiv_2602_24095.exists_hasRootedTriplet_of_tropConvexHull`,
  `Papers.arxiv_2602_24095.exists_hasRootedTriplet_of_tropicalMedian`.
- Outlook (combinatorial-type cones and `\zeta`-binary trees):
  `Papers.arxiv_2602_24095.combinatorialTypeCone`,
  `Papers.arxiv_2602_24095.isMaxTropConvex_combinatorialTypeCone`,
  `Papers.arxiv_2602_24095.tropicalMedian_mem_combinatorialTypeCone`,
  `Papers.arxiv_2602_24095.IsZetaBinary`,
  `Papers.arxiv_2602_24095.CombinatorialTypeRecoveryQuestion`.

## Source correspondence

- `notes.tex` (`arXiv:2602.24095`): Section 4.1 (`L1420–1438`, `q:epsilon_ultra_metric`),
  Section 4.2 (`L1576–1581`), and Section 5 (`L1621–1626`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2602_24095

open PhylogeneticTree Tropical Tropical.TropicalTorus ProbabilityTheory

/-! ### Epsilon-Ultrametrics and the Thickening Question -/

section EpsUltrametrics

/-- Middle value `mid(x, y, z) := x + y + z - max(x, max(y, z)) - min(x, min(y, z))`. -/
def midThree (x y z : ℝ) : ℝ := x + y + z - max x (max y z) - min x (min y z)

theorem midThree_def (x y z : ℝ) :
    midThree x y z = x + y + z - max x (max y z) - min x (min y z) := by rfl

@[simp, grind =] theorem midThree_apply (x y z : ℝ) :
    midThree x y z = x + y + z - max x (max y z) - min x (min y z) := by rfl

private lemma midThree_le_and_iff (x y z : ℝ) :
    midThree x y z ≤ max x (max y z) ∧
      (midThree x y z = max x (max y z) ↔
        let m := max x (max y z)
        (x = m ∧ y = m) ∨ (x = m ∧ z = m) ∨ (y = m ∧ z = m)) := by
  have hord : ∀ a b c : ℝ, a ≤ b → b ≤ c →
      midThree a b c ≤ max a (max b c) ∧
        (midThree a b c = max a (max b c) ↔
          let m := max a (max b c)
          (a = m ∧ b = m) ∨ (a = m ∧ c = m) ∨ (b = m ∧ c = m)) := fun a b c hab hbc ↦ by
    rw [midThree_def, max_eq_right hbc, max_eq_right (hab.trans hbc), min_eq_left hbc,
      min_eq_left hab, show a + b + c - c - a = b by ring]
    exact ⟨hbc, ⟨fun h ↦ Or.inr (Or.inr ⟨h, rfl⟩), fun h ↦ by
      rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩⟩
  have h12 : ∀ a b c : ℝ, midThree a b c = midThree b a c ∧ max a (max b c) = max b (max a c) :=
    fun a b c ↦ ⟨by rw [midThree_def, midThree_def, max_left_comm a b c, min_left_comm a b c]; ring,
      max_left_comm a b c⟩
  have h23 : ∀ a b c : ℝ, midThree a b c = midThree a c b ∧ max a (max b c) = max a (max c b) :=
    fun a b c ↦ ⟨by rw [midThree_def, midThree_def, max_comm b c, min_comm b c]; ring,
      by rw [max_comm b c]⟩
  wlog hxy : x ≤ y generalizing x y
  · have h := this y x (le_of_not_ge hxy)
    rw [← (h12 x y z).1, ← (h12 x y z).2] at h
    exact ⟨h.1, h.2.trans (by tauto)⟩
  rcases le_total y z with hyz | hzy
  · exact hord x y z hxy hyz
  rcases le_total x z with hxz | hzx
  · have h := hord x z y hxz hzy
    rw [← (h23 x y z).1, ← (h23 x y z).2] at h
    exact ⟨h.1, h.2.trans (by tauto)⟩
  have h := hord z x y hzx hxy
  rw [← (h12 x z y).1, ← (h23 x y z).1, ← (h12 x z y).2, ← (h23 x y z).2] at h
  exact ⟨h.1, h.2.trans (by tauto)⟩

theorem midThree_le_max (x y z : ℝ) : midThree x y z ≤ max x (max y z) :=
  (midThree_le_and_iff x y z).1

theorem midThree_eq_max_iff (x y z : ℝ) :
    midThree x y z = max x (max y z) ↔
      let m := max x (max y z)
      (x = m ∧ y = m) ∨ (x = m ∧ z = m) ∨ (y = m ∧ z = m) :=
  (midThree_le_and_iff x y z).2

/-- A symmetric zero-diagonal `d` satisfies `IsThreePoint d` iff `max ≤ midThree` on every triple
of distinct taxa. -/
theorem isThreePoint_iff_le_midThree {X : Type*} (d : X → X → ℝ) :
    IsThreePoint d ↔ (∀ a b, d a b = d b a) ∧ (∀ a, d a a = 0) ∧
      ∀ a b c : X, a ≠ b → a ≠ c → b ≠ c →
        max (d a b) (max (d a c) (d b c)) ≤ midThree (d a b) (d a c) (d b c) := by
  rw [isThreePoint_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h a b c hab hac hbc ↦ by
      have hm := h a b c hab hac hbc
      rw [← midThree_eq_max_iff (d a b) (d a c) (d b c)] at hm; exact hm.symm.le,
     fun h a b c hab hac hbc ↦ (midThree_eq_max_iff _ _ _).mp
      (le_antisymm (midThree_le_max _ _ _) (h a b c hab hac hbc))⟩

/-- Raw `ε`-ultrametric inequality
`(1 - ε) * max {x_{ab}, x_{ac}, x_{bc}} ≤ mid(x_{ab}, x_{ac}, x_{bc})` on triples of taxa. -/
def IsRawEpsUltrametric {X : Type*} [DecidableEq X] (ε : ℝ) (x : TaxonPair X → ℝ) : Prop :=
  ∀ a b c : X, ∀ (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
    (1 - ε) * max (x (TaxonPair.mkPair hab))
        (max (x (TaxonPair.mkPair hac)) (x (TaxonPair.mkPair hbc))) ≤
      midThree (x (TaxonPair.mkPair hab)) (x (TaxonPair.mkPair hac)) (x (TaxonPair.mkPair hbc))

theorem isRawEpsUltrametric_def {X : Type*} [DecidableEq X] (ε : ℝ) (x : TaxonPair X → ℝ) :
    IsRawEpsUltrametric ε x =
      (∀ a b c : X, ∀ (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
        (1 - ε) * max (x (TaxonPair.mkPair hab))
            (max (x (TaxonPair.mkPair hac)) (x (TaxonPair.mkPair hbc))) ≤
          midThree (x (TaxonPair.mkPair hab)) (x (TaxonPair.mkPair hac))
            (x (TaxonPair.mkPair hbc))) := by rfl

@[simp, grind =] theorem isRawEpsUltrametric_iff {X : Type*} [DecidableEq X]
    (ε : ℝ) (x : TaxonPair X → ℝ) :
    IsRawEpsUltrametric ε x ↔
      ∀ a b c : X, ∀ (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
        (1 - ε) * max (x (TaxonPair.mkPair hab))
            (max (x (TaxonPair.mkPair hac)) (x (TaxonPair.mkPair hbc))) ≤
          midThree (x (TaxonPair.mkPair hab)) (x (TaxonPair.mkPair hac))
            (x (TaxonPair.mkPair hbc)) := Iff.rfl

theorem isRawEpsUltrametric_zero_iff {X : Type*} [DecidableEq X] (x : TaxonPair X → ℝ) :
    IsRawEpsUltrametric 0 x ↔ IsThreePoint (pairDist x) := by
  rw [isRawEpsUltrametric_iff, isThreePoint_iff_le_midThree]
  refine ⟨fun h ↦ ⟨pairDist_comm x, pairDist_self x, fun a b c hab hac hbc ↦ ?_⟩,
    fun ⟨_, _, h⟩ a b c hab hac hbc ↦ ?_⟩
  · simpa only [pairDist_of_ne x hab, pairDist_of_ne x hac, pairDist_of_ne x hbc] using
      by simpa using h a b c hab hac hbc
  · have h' := h a b c hab hac hbc
    rw [pairDist_of_ne x hab, pairDist_of_ne x hac, pairDist_of_ne x hbc] at h'
    simpa only [sub_zero, one_mul]

/-- Gauge-normalized representative `minZeroRep q` of `q : TropicalTorus ι` satisfying
`0 ≤ minZeroRep q i` for all `i` and `∃ i₀, minZeroRep q i₀ = 0`. -/
noncomputable def minZeroRep {ι : Type*} [Fintype ι] [Nonempty ι] (q : TropicalTorus ι) :
    ι → ℝ :=
  let x := Classical.choose (TropicalTorus.exists_mk q)
  fun i ↦ x i - Finset.univ.inf' Finset.univ_nonempty x

theorem minZeroRep_def {ι : Type*} [Fintype ι] [Nonempty ι] (q : TropicalTorus ι) :
    minZeroRep q = let x := Classical.choose (TropicalTorus.exists_mk q)
      fun i ↦ x i - Finset.univ.inf' Finset.univ_nonempty x := by rfl

@[simp] theorem mk_minZeroRep {ι : Type*} [Fintype ι] [Nonempty ι] (q : TropicalTorus ι) :
    TropicalTorus.mk (minZeroRep q) = q := by
  rw [minZeroRep_def]; dsimp only
  rw [TropicalTorus.mk_sub_const, Classical.choose_spec (TropicalTorus.exists_mk q)]

theorem minZeroRep_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (q : TropicalTorus ι) (i : ι) :
    0 ≤ minZeroRep q i := by
  rw [minZeroRep_def]; dsimp only
  linarith [Finset.inf'_le (Classical.choose (TropicalTorus.exists_mk q)) (Finset.mem_univ i)]

theorem exists_minZeroRep_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι] (q : TropicalTorus ι) :
    ∃ i₀ : ι, minZeroRep q i₀ = 0 := by
  rw [minZeroRep_def]; dsimp only
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (Classical.choose (TropicalTorus.exists_mk q))
  exact ⟨i₀, by linarith⟩

theorem minZeroRep_eq_of_nonneg_of_exists_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → ℝ} (hx_nn : ∀ i, 0 ≤ x i) (hx_zero : ∃ i₀, x i₀ = 0) :
    minZeroRep (TropicalTorus.mk x) = x := by
  obtain ⟨i₀, hi₀⟩ := hx_zero
  obtain ⟨c, hc⟩ := TropicalTorus.mk_eq_mk_iff.mp (mk_minZeroRep (TropicalTorus.mk x))
  obtain ⟨j₀, hj₀⟩ := exists_minZeroRep_eq_zero (TropicalTorus.mk x)
  have hc0 : c = 0 := le_antisymm (by linarith [hc j₀, hx_nn j₀])
    (by linarith [hc i₀, minZeroRep_nonneg (TropicalTorus.mk x) i₀])
  ext i; linarith [hc i]

/-- Gauge-normalized `ε`-thickening of `bergmanFanKN X`: points `q : TropicalTorus (TaxonPair X)`
whose canonical nonnegative zero-minimum representative satisfies `IsRawEpsUltrametric ε`.
At `ε = 0`, this coincides with `bergmanFanKN X`. -/
noncomputable def epsBergmanThickening (X : Type*) [Fintype X] [DecidableEq X] (ε : ℝ) :
    Set (TropicalTorus (TaxonPair X)) :=
  {q | ∃ (_ : Nonempty (TaxonPair X)), IsRawEpsUltrametric ε (minZeroRep q)}

theorem epsBergmanThickening_def (X : Type*) [Fintype X] [DecidableEq X] (ε : ℝ) :
    epsBergmanThickening X ε =
      {q | ∃ (_ : Nonempty (TaxonPair X)), IsRawEpsUltrametric ε (minZeroRep q)} := by rfl

@[simp, grind =] theorem mem_epsBergmanThickening_iff {X : Type*} [Fintype X] [DecidableEq X]
    {ε : ℝ} {q : TropicalTorus (TaxonPair X)} :
    q ∈ epsBergmanThickening X ε ↔
      ∃ (_ : Nonempty (TaxonPair X)), IsRawEpsUltrametric ε (minZeroRep q) := Iff.rfl

/-- At `ε = 0` and `2 ≤ Fintype.card X`, `epsBergmanThickening X 0 = bergmanFanKN X`. -/
theorem epsBergmanThickening_zero (X : Type*) [Fintype X] [DecidableEq X]
    (hcard : 2 ≤ Fintype.card X) : epsBergmanThickening X 0 = bergmanFanKN X := by
  have hnePair : Nonempty (TaxonPair X) := TaxonPair.nonempty_iff.mpr hcard
  have hneX : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  ext q; rw [mem_epsBergmanThickening_iff, mem_bergmanFanKN_iff]
  refine ⟨fun ⟨_, hraw⟩ ↦ ⟨hneX, minZeroRep q, mk_minZeroRep q,
    (isRawEpsUltrametric_zero_iff _).mp hraw⟩, ?_⟩
  rintro ⟨_, x, hmk, hx⟩; subst hmk
  refine ⟨hnePair, (isRawEpsUltrametric_zero_iff _).mpr ?_⟩
  obtain ⟨c, hc⟩ := TropicalTorus.mk_eq_mk_iff.mp (mk_minZeroRep (TropicalTorus.mk x))
  have hpd : pairDist (minZeroRep (TropicalTorus.mk x)) = shiftDist (pairDist x) c := by
    ext a b; by_cases hab : a = b
    · subst hab; simp
    · simp only [pairDist_of_ne _ hab, shiftDist_of_ne _ _ hab]
      linarith [hc (TaxonPair.mkPair hab)]
  rw [hpd]; exact hx.shiftDist c

/-- For `2 ≤ Fintype.card X` and `0 ≤ ε`, `bergmanFanKN X ⊆ epsBergmanThickening X ε`. -/
theorem bergmanFanKN_subset_epsBergmanThickening {X : Type*} [Fintype X] [DecidableEq X]
    (hcard : 2 ≤ Fintype.card X) {ε : ℝ} (hε : 0 ≤ ε) :
    bergmanFanKN X ⊆ epsBergmanThickening X ε := fun q hq ↦ by
  rw [← epsBergmanThickening_zero X hcard, mem_epsBergmanThickening_iff] at hq
  obtain ⟨hnePair, hraw0⟩ := hq
  refine ⟨hnePair, fun a b c hab hac hbc ↦ ?_⟩
  have h0 := hraw0 a b c hab hac hbc
  have hmax_nn : 0 ≤ max (minZeroRep q (TaxonPair.mkPair hab))
      (max (minZeroRep q (TaxonPair.mkPair hac)) (minZeroRep q (TaxonPair.mkPair hbc))) :=
    le_max_of_le_left (minZeroRep_nonneg q _)
  nlinarith

private lemma mkPair_ne_of_ne {X : Type*} [DecidableEq X] {a b u v : X}
    (hab : a ≠ b) (huv : u ≠ v) (hmem : (u ≠ a ∧ u ≠ b) ∨ (v ≠ a ∧ v ≠ b)) :
    TaxonPair.mkPair huv ≠ TaxonPair.mkPair hab := fun h ↦ by
  have heq : ({u, v} : Finset X) = {a, b} := by
    simpa only [TaxonPair.mkPair_coe] using congrArg Subtype.val h
  rcases hmem with ⟨hua, hub⟩ | ⟨hva, hvb⟩
  · have hu : u ∈ ({a, b} : Finset X) := heq ▸ Finset.mem_insert_self u {v}
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    exact hu.elim hua hub
  · have hv : v ∈ ({a, b} : Finset X) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    exact hv.elim hva hvb

/-- For `3 ≤ Fintype.card X` and `0 < ε`, `epsBergmanThickening X ε` strictly contains
`bergmanFanKN X`. -/
theorem exists_mem_epsBergmanThickening_not_mem_bergmanFanKN {X : Type*} [Fintype X] [DecidableEq X]
    (hcard : 3 ≤ Fintype.card X) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : TropicalTorus (TaxonPair X), q ∈ epsBergmanThickening X ε ∧ q ∉ bergmanFanKN X := by
  classical
  have hnePair : Nonempty (TaxonPair X) := TaxonPair.nonempty_iff.mpr (by omega)
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp hcard
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le_ε : δ ≤ ε := (min_le_left _ _).trans (by linarith)
  have hδ_lt_one : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let p_ab := TaxonPair.mkPair hab; let p_ac := TaxonPair.mkPair hac
  let x : TaxonPair X → ℝ := fun p ↦ if p = p_ab then 0 else if p = p_ac then 1 - δ else 1
  have hx_nn : ∀ p, 0 ≤ x p := fun p ↦ by dsimp [x]; split_ifs <;> linarith
  have hrep : minZeroRep (TropicalTorus.mk x) = x :=
    minZeroRep_eq_of_nonneg_of_exists_zero hx_nn ⟨p_ab, by simp [x]⟩
  have hp_ab_ac : p_ab ≠ p_ac :=
    (mkPair_ne_of_ne hab hac (Or.inr ⟨hac.symm, hbc.symm⟩)).symm
  refine ⟨TropicalTorus.mk x, ⟨hnePair, fun u v w huv huw hvw ↦ ?_⟩, fun hmem ↦ ?_⟩
  · rw [hrep]
    let p₁ := TaxonPair.mkPair huv; let p₂ := TaxonPair.mkPair huw; let p₃ := TaxonPair.mkPair hvw
    have hle1 : ∀ p, x p ≤ 1 := fun p ↦ by dsimp [x]; split_ifs <;> linarith
    have hmax_le : max (x p₁) (max (x p₂) (x p₃)) ≤ 1 :=
      max_le (hle1 p₁) (max_le (hle1 p₂) (hle1 p₃))
    have hmax_nn : 0 ≤ max (x p₁) (max (x p₂) (x p₃)) := (hx_nn _).trans (le_max_left _ _)
    have hp12 : p₁ ≠ p₂ := (mkPair_ne_of_ne huv huw (Or.inr ⟨huw.symm, hvw.symm⟩)).symm
    have hp13 : p₁ ≠ p₃ := (mkPair_ne_of_ne huv hvw (Or.inr ⟨huw.symm, hvw.symm⟩)).symm
    have hp23 : p₂ ≠ p₃ := (mkPair_ne_of_ne huw hvw (Or.inl ⟨huv.symm, hvw⟩)).symm
    have hge : ∀ p, 1 - δ ≤ x p ∨ p = p_ab := fun p ↦ by
      by_cases h1 : p = p_ab
      · exact Or.inr h1
      · left; dsimp [x]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]; split_ifs <;> linarith
    have hmid_ge : ∀ A B C : ℝ, 1 - δ ≤ A → 1 - δ ≤ B → 0 ≤ C → 1 - δ ≤ midThree A B C :=
      fun A B C hA hB hC ↦ by
        rw [midThree_def]
        rcases max_choice A (max B C) with hM | hM
        · rw [hM]; linarith [hB, (min_le_right A (min B C)).trans (min_le_right B C)]
        · rcases max_choice B C with hM' | hM'
          · rw [hM, hM']; linarith [hA, (min_le_right A (min B C)).trans (min_le_right B C)]
          · rw [hM, hM']; linarith [hA, (min_le_right A (min B C)).trans (min_le_left B C)]
    have hmid_lb : 1 - δ ≤ midThree (x p₁) (x p₂) (x p₃) := by
      by_cases h1 : p₁ = p_ab
      · have h2 : p₂ ≠ p_ab := fun h ↦ hp12 (h1.trans h.symm)
        have h3 : p₃ ≠ p_ab := fun h ↦ hp13 (h1.trans h.symm)
        have hmid' : midThree (x p₁) (x p₂) (x p₃) = midThree (x p₂) (x p₃) (x p₁) := by
          rw [midThree_def, midThree_def, max_left_comm (x p₁) (x p₂) (x p₃),
            min_left_comm (x p₁) (x p₂) (x p₃), max_comm (x p₁) (x p₃),
            min_comm (x p₁) (x p₃)]; ring
        rw [hmid']
        exact hmid_ge _ _ _ ((hge p₂).resolve_right h2) ((hge p₃).resolve_right h3) (hx_nn p₁)
      · by_cases h2 : p₂ = p_ab
        · have h3 : p₃ ≠ p_ab := fun h ↦ hp23 (h2.trans h.symm)
          have hmid' : midThree (x p₁) (x p₂) (x p₃) = midThree (x p₁) (x p₃) (x p₂) := by
            rw [midThree_def, midThree_def, max_comm (x p₂) (x p₃), min_comm (x p₂) (x p₃)]; ring
          rw [hmid']
          exact hmid_ge _ _ _ ((hge p₁).resolve_right h1) ((hge p₃).resolve_right h3)
            (hx_nn p₂)
        · exact hmid_ge _ _ _ ((hge p₁).resolve_right h1) ((hge p₂).resolve_right h2) (hx_nn p₃)
    calc (1 - ε) * max (x p₁) (max (x p₂) (x p₃))
        ≤ (1 - δ) * max (x p₁) (max (x p₂) (x p₃)) :=
            mul_le_mul_of_nonneg_right (by linarith) hmax_nn
      _ ≤ (1 - δ) * 1 := mul_le_mul_of_nonneg_left hmax_le (by linarith)
      _ ≤ midThree (x p₁) (x p₂) (x p₃) := by linarith
  · rw [← epsBergmanThickening_zero X (by omega : 2 ≤ Fintype.card X),
      mem_epsBergmanThickening_iff] at hmem
    obtain ⟨_, hraw0⟩ := hmem
    have hineq := hraw0 a b c hab hac hbc
    rw [hrep] at hineq
    have hxab : x (TaxonPair.mkPair hab) = 0 := by
      dsimp [x]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hxac : x (TaxonPair.mkPair hac) = 1 - δ := by
      dsimp [x]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp_ab_ac.symm]
      exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hxbc : x (TaxonPair.mkPair hbc) = 1 := by
      have h1 : TaxonPair.mkPair hbc ≠ p_ab :=
        mkPair_ne_of_ne hab hbc (Or.inr ⟨hac.symm, hbc.symm⟩)
      have h2 : TaxonPair.mkPair hbc ≠ p_ac :=
        mkPair_ne_of_ne hac hbc (Or.inl ⟨hab.symm, hbc⟩)
      dsimp [x]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
    rw [hxab, hxac, hxbc, midThree_apply] at hineq
    have hm1 : max (1 - δ) (1 : ℝ) = 1 := max_eq_right (by linarith)
    have hm2 : max (0 : ℝ) 1 = 1 := by norm_num
    have hmin1 : min (1 - δ) (1 : ℝ) = 1 - δ := min_eq_left (by linarith)
    have hmin2 : min (0 : ℝ) (1 - δ) = 0 := min_eq_left (by linarith)
    rw [hm1, hm2, hmin1, hmin2] at hineq; linarith

/-- For `3 ≤ Fintype.card X` and `ε < 1`, `epsBergmanThickening X ε ≠ Set.univ`: a vector with
`0` on two pairs of a triple and `1` on the third fails `IsRawEpsUltrametric ε`. -/
theorem not_mem_epsBergmanThickening_witness {X : Type*} [Fintype X] [DecidableEq X]
    (hcard : 3 ≤ Fintype.card X) {ε : ℝ} (hε : ε < 1) :
    epsBergmanThickening X ε ≠ Set.univ := by
  have hnePair : Nonempty (TaxonPair X) := TaxonPair.nonempty_iff.mpr (by omega)
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp hcard
  let p_ac : TaxonPair X := TaxonPair.mkPair hac
  let x : TaxonPair X → ℝ := fun p ↦ if p = p_ac then 1 else 0
  have mk_ne : ∀ {u v : X} (huv : u ≠ v), u = b ∨ v = b → TaxonPair.mkPair huv ≠ p_ac :=
    fun {u v} huv hmem heq ↦ by
      have hb : b ∈ (TaxonPair.mkPair huv : Finset X) := by rcases hmem with rfl | rfl <;> simp
      rw [heq, TaxonPair.mkPair_coe] at hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> contradiction
  have hp_ab_ne := mk_ne hab (Or.inr rfl); have hp_bc_ne := mk_ne hbc (Or.inl rfl)
  have hrep : minZeroRep (TropicalTorus.mk x) = x := minZeroRep_eq_of_nonneg_of_exists_zero
    (fun p ↦ by dsimp [x]; split_ifs <;> norm_num) ⟨TaxonPair.mkPair hab, by simp [x, hp_ab_ne]⟩
  intro huniv
  obtain ⟨_, hraw⟩ := mem_epsBergmanThickening_iff.mp (huniv ▸ Set.mem_univ (TropicalTorus.mk x))
  have hineq := hraw a b c hab hac hbc; rw [hrep] at hineq
  have hxab : x (TaxonPair.mkPair hab) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hp_ab_ne
  have hxac : x (TaxonPair.mkPair hac) = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hxbc : x (TaxonPair.mkPair hbc) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hp_bc_ne
  rw [hxab, hxac, hxbc, midThree_apply] at hineq; norm_num at hineq; linarith

/-- **Open Question** (`q:epsilon_ultra_metric`):
(1) Does there exist `0 < ε < 1` such that `epsBergmanThickening X ε` is max-tropically convex?
(2) If not, does there exist `0 < ε < 1` such that `epsBergmanThickening X ε` contains
`tropConvexHull (T : Set _)` whenever `(T : Set _) ⊆ epsBergmanThickening X ε` and
`Module.finrank ℝ (vectorSpan ℝ (tropConvexHull T)) ≤ Fintype.card X - 2`? -/
def EpsBergmanThickeningQuestion (X : Type*) [Fintype X] [DecidableEq X] : Prop :=
  (∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ IsMaxTropConvex (epsBergmanThickening X ε)) ∨
    (¬ (∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ IsMaxTropConvex (epsBergmanThickening X ε)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ T : Finset (TropicalTorus (TaxonPair X)),
        (T : Set (TropicalTorus (TaxonPair X))) ⊆ epsBergmanThickening X ε →
        Module.finrank ℝ (vectorSpan ℝ (tropConvexHull (T : Set (TropicalTorus (TaxonPair X))))) ≤
          Fintype.card X - 2 →
        tropConvexHull (T : Set (TropicalTorus (TaxonPair X))) ⊆ epsBergmanThickening X ε)

theorem epsBergmanThickeningQuestion_def (X : Type*) [Fintype X] [DecidableEq X] :
    EpsBergmanThickeningQuestion X =
      ((∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ IsMaxTropConvex (epsBergmanThickening X ε)) ∨
        (¬ (∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ IsMaxTropConvex (epsBergmanThickening X ε)) ∧
          ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ T : Finset (TropicalTorus (TaxonPair X)),
            (T : Set (TropicalTorus (TaxonPair X))) ⊆ epsBergmanThickening X ε →
            Module.finrank ℝ
                (vectorSpan ℝ (tropConvexHull (T : Set (TropicalTorus (TaxonPair X))))) ≤
              Fintype.card X - 2 →
            tropConvexHull (T : Set (TropicalTorus (TaxonPair X))) ⊆
              epsBergmanThickening X ε)) := by rfl

end EpsUltrametrics

/-! ### Rooted Triplets — Pareto and Co-Pareto Properties -/

section RootedTriplets

/-- Rooted triplet `ab | c`: `a, b, c` are distinct and every representative `x` of `q` satisfies
`x_{ab} < x_{ac} = x_{bc}`. -/
def HasRootedTriplet {X : Type*} [DecidableEq X] (a b c : X)
    (q : TropicalTorus (TaxonPair X)) : Prop :=
  ∃ (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
    ∀ x : TaxonPair X → ℝ, TropicalTorus.mk x = q →
      x (TaxonPair.mkPair hab) < x (TaxonPair.mkPair hac) ∧
        x (TaxonPair.mkPair hac) = x (TaxonPair.mkPair hbc)

theorem hasRootedTriplet_def {X : Type*} [DecidableEq X] (a b c : X)
    (q : TropicalTorus (TaxonPair X)) :
    HasRootedTriplet a b c q =
      (∃ (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
        ∀ x : TaxonPair X → ℝ, TropicalTorus.mk x = q →
          x (TaxonPair.mkPair hab) < x (TaxonPair.mkPair hac) ∧
            x (TaxonPair.mkPair hac) = x (TaxonPair.mkPair hbc)) := by rfl

@[simp, grind =] theorem hasRootedTriplet_iff_exists_rep {X : Type*} [DecidableEq X] (a b c : X)
    (q : TropicalTorus (TaxonPair X)) :
    HasRootedTriplet a b c q ↔
      ∃ (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : TaxonPair X → ℝ),
        TropicalTorus.mk x = q ∧
          x (TaxonPair.mkPair hab) < x (TaxonPair.mkPair hac) ∧
          x (TaxonPair.mkPair hac) = x (TaxonPair.mkPair hbc) := by
  rw [hasRootedTriplet_def]
  refine ⟨fun ⟨hab, hac, hbc, hx⟩ ↦ let ⟨x, hxq⟩ := TropicalTorus.exists_mk q
      ⟨hab, hac, hbc, x, hxq, (hx x hxq).1, (hx x hxq).2⟩,
    fun ⟨hab, hac, hbc, x, hxq, hlt, heq⟩ ↦ ⟨hab, hac, hbc, fun y hy ↦ by
      obtain ⟨d, hd⟩ := TropicalTorus.mk_eq_mk_iff.mp (hy.trans hxq.symm)
      have h1 := hd (TaxonPair.mkPair hab); have h2 := hd (TaxonPair.mkPair hac)
      have h3 := hd (TaxonPair.mkPair hbc); exact ⟨by linarith, by linarith⟩⟩⟩

/-- Combinatorial characterization of `HasRootedTriplet a b c (treeVec t)` on an equidistant
tree `t`: `a, b, c` are distinct and `t.lca a b ⊂ t.lca a c = t.lca b c`. -/
theorem treeVec_hasRootedTriplet_iff {X : Type*} [Fintype X] [DecidableEq X]
    (t : CladeEquidistantTree X) (a b c : X) :
    HasRootedTriplet a b c (treeVec t) ↔
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ t.lca a b ⊂ t.lca a c ∧ t.lca a c = t.lca b c := by
  rw [hasRootedTriplet_iff_exists_rep]; constructor
  · rintro ⟨hab, hac, hbc, x, hx, hlt, heq⟩
    obtain ⟨d, hd⟩ := TropicalTorus.mk_eq_mk_iff.mp (treeVec_def t ▸ hx.symm)
    have h1 := hd (TaxonPair.mkPair hab); have h2 := hd (TaxonPair.mkPair hac)
    have h3 := hd (TaxonPair.mkPair hbc)
    rw [treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint hab,
      t.treeDist_of_ne hab] at h1
    rw [treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint hac,
      t.treeDist_of_ne hac] at h2
    rw [treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint hbc,
      t.treeDist_of_ne hbc] at h3
    have hd_lt : t.innerDepth (t.lca a c) < t.innerDepth (t.lca a b) := by linarith
    have hlca_eq : t.lca a c = t.lca b c := by
      rcases t.laminar _ (t.lca_mem_clades a c) _ (t.lca_mem_clades b c) with hsub | hsub | hdisj
      · refine Finset.Subset.antisymm hsub ?_; by_contra hnsub
        linarith [t.depth_strict_mono _ (t.lca_mem_clades a c) _ (t.lca_mem_clades b c)
          (t.one_lt_card_lca_of_ne hac)
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun e ↦ hnsub e.symm.subset⟩)]
      · refine Finset.Subset.antisymm ?_ hsub; by_contra hnsub
        linarith [t.depth_strict_mono _ (t.lca_mem_clades b c) _ (t.lca_mem_clades a c)
          (t.one_lt_card_lca_of_ne hbc)
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun e ↦ hnsub e.symm.subset⟩)]
      · exact False.elim
          (Finset.disjoint_left.mp hdisj (t.right_mem_lca a c) (t.right_mem_lca b c))
    have hlca_ss : t.lca a b ⊂ t.lca a c := by
      rcases t.laminar _ (t.lca_mem_clades a b) _ (t.lca_mem_clades a c) with hsub | hsub | hdisj
      · exact Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun e ↦ by rw [e] at hd_lt; exact lt_irrefl _ hd_lt⟩
      · linarith [t.innerDepth_le_of_subset (t.lca_mem_clades a c) (t.lca_mem_clades a b)
          (t.one_lt_card_lca_of_ne hac) hsub]
      · exact False.elim
          (Finset.disjoint_left.mp hdisj (t.left_mem_lca a b) (t.left_mem_lca a c))
    exact ⟨hab, hac, hbc, hlca_ss, hlca_eq⟩
  · rintro ⟨hab, hac, hbc, hlca_ss, hlca_eq⟩
    refine ⟨hab, hac, hbc, treePairDist t.treeDist, (treeVec_def t).symm, ?_, ?_⟩
    · rw [treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint hab,
        treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint hac,
        t.treeDist_of_ne hab, t.treeDist_of_ne hac]
      linarith [t.depth_strict_mono _ (t.lca_mem_clades a b) _ (t.lca_mem_clades a c)
        (t.one_lt_card_lca_of_ne hab) hlca_ss]
    · rw [treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint hac,
        treePairDist_mkPair_of_isThreePoint t.treeDist_isThreePoint hbc,
        t.treeDist_of_ne hac, t.treeDist_of_ne hbc, hlca_eq]

/-- **Pareto property for rooted triplets**: if every point in `S` satisfies
`HasRootedTriplet a b c` (with `S.Nonempty`), so does every point in `tropConvexHull S`. -/
theorem hasRootedTriplet_tropConvexHull {X : Type*} [DecidableEq X] {a b c : X}
    {S : Set (TropicalTorus (TaxonPair X))} (hS : S.Nonempty)
    (hall : ∀ s ∈ S, HasRootedTriplet a b c s) {q : TropicalTorus (TaxonPair X)}
    (hq : q ∈ tropConvexHull S) : HasRootedTriplet a b c q := by
  obtain ⟨s₀, hs₀⟩ := hS; obtain ⟨hab, hac, hbc, _⟩ := hall s₀ hs₀
  obtain ⟨T, hT, rep, shift, hrep, rfl⟩ := mem_tropConvexHull_iff.mp hq
  let hT_sub : (Finset.univ : Finset T).Nonempty := Finset.univ_nonempty_iff.mpr hT.to_subtype
  refine (hasRootedTriplet_iff_exists_rep a b c _).mpr ⟨hab, hac, hbc, _, rfl, ?_, ?_⟩
  · exact (Finset.sup'_lt_iff hT_sub).mpr fun t _ ↦ by
      obtain ⟨_, _, _, ht_all⟩ := hall t.1 (hrep t).1
      have hlt : rep t (TaxonPair.mkPair hab) + shift t <
          rep t (TaxonPair.mkPair hac) + shift t := by linarith [(ht_all (rep t) (hrep t).2).1]
      exact hlt.trans_le
        (Finset.le_sup' (fun u : T ↦ rep u (TaxonPair.mkPair hac) + shift u) (Finset.mem_univ t))
  · exact congrArg (Finset.univ.sup' hT_sub) (funext fun t ↦ by
      obtain ⟨_, _, _, ht_all⟩ := hall t.1 (hrep t).1; rw [(ht_all (rep t) (hrep t).2).2])

/-- **Pareto property for the tropical median**: if every point in a nonempty finite set `S`
satisfies `HasRootedTriplet a b c`, so does `tropicalMedian S`. -/
theorem hasRootedTriplet_tropicalMedian {X : Type*} [Fintype X] [DecidableEq X] {a b c : X}
    {S : Finset (TropicalTorus (TaxonPair X))} (hS : S.Nonempty)
    (hall : ∀ s ∈ S, HasRootedTriplet a b c s) :
    HasRootedTriplet a b c (tropicalMedian S) :=
  hasRootedTriplet_tropConvexHull hS (fun s hs ↦ hall s (Finset.mem_coe.mp hs))
    (tropicalMedian_mem_tropConvexHull hS)

/-- **Co-Pareto property for rooted triplets**: if `S ⊆ bergmanFanKN X` and
`q ∈ tropConvexHull S` satisfies `HasRootedTriplet a b c q`, then some `s ∈ S` does too. -/
theorem exists_hasRootedTriplet_of_tropConvexHull {X : Type*} [Fintype X] [DecidableEq X]
    {a b c : X} {S : Set (TropicalTorus (TaxonPair X))}
    (hSub : S ⊆ bergmanFanKN X) {q : TropicalTorus (TaxonPair X)}
    (hq : q ∈ tropConvexHull S) (htrip : HasRootedTriplet a b c q) :
    ∃ s ∈ S, HasRootedTriplet a b c s := by
  obtain ⟨T, hT, rep, shift, hrep, rfl⟩ := mem_tropConvexHull_iff.mp hq
  let hT_sub : (Finset.univ : Finset T).Nonempty := Finset.univ_nonempty_iff.mpr hT.to_subtype
  obtain ⟨hab, hac, hbc, hq_all⟩ := htrip; obtain ⟨_, heq⟩ := hq_all _ rfl
  obtain ⟨t₀, _, ht₀⟩ := Finset.exists_mem_eq_sup' hT_sub
    (fun u : T ↦ rep u (TaxonPair.mkPair hac) + shift u)
  have ht₀_3pt : IsThreePoint (pairDist (rep t₀)) :=
    ((mem_bergmanFanKN_mk_iff (rep t₀)).mp ((hrep t₀).2.symm ▸ hSub (hrep t₀).1)).2
  have h1 : rep t₀ (TaxonPair.mkPair hab) < rep t₀ (TaxonPair.mkPair hac) := by
    have := Finset.le_sup' (fun u : T ↦ rep u (TaxonPair.mkPair hab) + shift u)
      (Finset.mem_univ t₀)
    linarith [(hq_all _ rfl).1]
  have h2 : rep t₀ (TaxonPair.mkPair hbc) ≤ rep t₀ (TaxonPair.mkPair hac) := by
    have := Finset.le_sup' (fun u : T ↦ rep u (TaxonPair.mkPair hbc) + shift u)
      (Finset.mem_univ t₀)
    linarith
  have hmax := ((isThreePoint_iff (pairDist (rep t₀))).mp ht₀_3pt).2.2 a b c hab hac hbc
  simp only [pairDist_of_ne _ hab, pairDist_of_ne _ hac, pairDist_of_ne _ hbc] at hmax
  have hm_le : rep t₀ (TaxonPair.mkPair hac) ≤ max (rep t₀ (TaxonPair.mkPair hab))
      (max (rep t₀ (TaxonPair.mkPair hac)) (rep t₀ (TaxonPair.mkPair hbc))) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h23 : rep t₀ (TaxonPair.mkPair hac) = rep t₀ (TaxonPair.mkPair hbc) := by
    rcases hmax with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exfalso; linarith
    · exact le_antisymm (by linarith) h2
    · exact e1.trans e2.symm
  exact ⟨t₀.1, (hrep t₀).1, (hasRootedTriplet_iff_exists_rep a b c t₀.1).mpr
    ⟨hab, hac, hbc, rep t₀, (hrep t₀).2, h1, h23⟩⟩

/-- **Co-Pareto property for the tropical median**: if `S : Finset _` is nonempty with
`S ⊆ bergmanFanKN X` and `HasRootedTriplet a b c (tropicalMedian S)`, then some `s ∈ S` satisfies
`HasRootedTriplet a b c s`. -/
theorem exists_hasRootedTriplet_of_tropicalMedian {X : Type*} [Fintype X] [DecidableEq X]
    {a b c : X} {S : Finset (TropicalTorus (TaxonPair X))} (hS : S.Nonempty)
    (hSub : (S : Set (TropicalTorus (TaxonPair X))) ⊆ bergmanFanKN X)
    (htrip : HasRootedTriplet a b c (tropicalMedian S)) :
    ∃ s ∈ S, HasRootedTriplet a b c s :=
  exists_hasRootedTriplet_of_tropConvexHull hSub (tropicalMedian_mem_tropConvexHull hS) htrip

end RootedTriplets

/-! ### Outlook — Combinatorial-Type Cones and $\zeta$-Binary Recovery -/

section Outlook

/-- The combinatorial-type cone of all tropical torus classes `treeVec t` of equidistant trees
having clade hierarchy `t.clades = C`. -/
noncomputable def combinatorialTypeCone {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (Finset X)) : Set (TropicalTorus (TaxonPair X)) :=
  {q | ∃ t : CladeEquidistantTree X, treeVec t = q ∧ t.clades = C}

theorem combinatorialTypeCone_def {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (Finset X)) :
    combinatorialTypeCone C =
      {q | ∃ t : CladeEquidistantTree X, treeVec t = q ∧ t.clades = C} := by rfl

@[simp, grind =] theorem mem_combinatorialTypeCone_iff {X : Type*} [Fintype X] [DecidableEq X]
    {C : Finset (Finset X)} {q : TropicalTorus (TaxonPair X)} :
    q ∈ combinatorialTypeCone C ↔ ∃ t : CladeEquidistantTree X, treeVec t = q ∧ t.clades = C :=
      Iff.rfl

private lemma lca_eq_of_clades_eq {X : Type*} [Fintype X] [DecidableEq X]
    {t₁ t₂ : CladeEquidistantTree X} (h : t₁.clades = t₂.clades) (u v : X) :
    t₁.lca u v = t₂.lca u v :=
  Finset.Subset.antisymm
    (t₁.lca_subset_of_mem (h ▸ t₂.lca_mem_clades u v)
      (t₂.left_mem_lca u v) (t₂.right_mem_lca u v))
    (t₂.lca_subset_of_mem (h.symm ▸ t₁.lca_mem_clades u v)
      (t₁.left_mem_lca u v) (t₁.right_mem_lca u v))

/-- Every combinatorial-type cone `combinatorialTypeCone C` (in particular every maximal cone
of the coarse subdivision of `bergmanFanKN X`) is max-tropically convex. -/
theorem isMaxTropConvex_combinatorialTypeCone {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (Finset X)) :
    IsMaxTropConvex (combinatorialTypeCone (X := X) C) := by
  rw [isMaxTropConvex_iff]; intro x y hx hy a b
  obtain ⟨tx, htx_vec, htx_cl⟩ := mem_combinatorialTypeCone_iff.mp hx
  obtain ⟨ty, hty_vec, hty_cl⟩ := mem_combinatorialTypeCone_iff.mp hy
  obtain ⟨cx, hcx⟩ := TropicalTorus.mk_eq_mk_iff.mp (treeVec_def tx ▸ htx_vec)
  obtain ⟨cy, hcy⟩ := TropicalTorus.mk_eq_mk_iff.mp (treeVec_def ty ▸ hty_vec)
  let fx : Finset X → ℝ := fun D ↦ 2 * (tx.height - tx.innerDepth D) - cx + a
  let fy : Finset X → ℝ := fun D ↦ 2 * (ty.height - ty.innerDepth D) - cy + b
  let fz : Finset X → ℝ := fun D ↦ max (fx D) (fy D)
  let h := fz Finset.univ / 2
  have hf_mono : ∀ D₁ ∈ C, ∀ D₂ ∈ C, 1 < D₁.card → D₁ ⊂ D₂ → fz D₁ < fz D₂ :=
    fun D₁ h₁ D₂ h₂ hc hss ↦ max_lt
      (lt_max_of_lt_left (by
        have := tx.depth_strict_mono D₁ (htx_cl ▸ h₁) D₂ (htx_cl ▸ h₂) hc hss
        dsimp [fx]; linarith))
      (lt_max_of_lt_right (by
        have := ty.depth_strict_mono D₁ (hty_cl ▸ h₁) D₂ (hty_cl ▸ h₂) hc hss
        dsimp [fy]; linarith))
  let tz : CladeEquidistantTree X :=
    { height := h, clades := C
      innerDepth := fun D ↦ if D ∈ C ∧ 1 < D.card then h - fz D / 2 else 0
      univ_mem := htx_cl ▸ tx.univ_mem, singleton_mem := fun u ↦ htx_cl ▸ tx.singleton_mem u
      nonempty_of_mem := fun D hD ↦ tx.nonempty_of_mem D (htx_cl ▸ hD)
      laminar := fun D₁ h₁ D₂ h₂ ↦ tx.laminar D₁ (htx_cl ▸ h₁) D₂ (htx_cl ▸ h₂)
      non_unary := fun D hD hDc ↦ by
        obtain ⟨C₁, h₁, C₂, h₂, hs₁, hs₂, hne⟩ := tx.non_unary D (htx_cl ▸ hD) hDc
        exact ⟨C₁, htx_cl ▸ h₁, C₂, htx_cl ▸ h₂, hs₁, hs₂, hne⟩
      depth_univ := by
        by_cases h1 : 1 < (Finset.univ : Finset X).card
        · have hu : Finset.univ ∈ C := htx_cl ▸ tx.univ_mem
          simp only [hu, h1, and_self, ↓reduceIte, h]; ring
        · have hnf : ¬ 1 < Fintype.card X := by simpa [Finset.card_univ] using h1
          simp [hnf]
      depth_strict_mono := fun D₁ h₁ D₂ h₂ hDc hss ↦ by
        have hDc₂ : 1 < D₂.card := hDc.trans (Finset.card_lt_card hss)
        simp only [h₁, h₂, hDc, hDc₂, and_self, ↓reduceIte]
        linarith [hf_mono D₁ h₁ D₂ h₂ hDc hss]
      depth_default := fun D hD ↦ by
        rcases hD with hm | hc; · simp [hm]
        · have : ¬ 1 < D.card := Nat.not_lt.mpr hc; simp [this] }
  refine ⟨tz, ?_, rfl⟩
  rw [treeVec_def]; congr 1; ext p; obtain ⟨u, v, huv, rfl⟩ := TaxonPair.exists_eq_mkPair p
  rw [treePairDist_mkPair_of_isThreePoint tz.treeDist_isThreePoint huv, tz.treeDist_of_ne huv]
  have hl1 : tz.lca u v = tx.lca u v := lca_eq_of_clades_eq htx_cl.symm u v
  have hl2 : tz.lca u v = ty.lca u v := lca_eq_of_clades_eq hty_cl.symm u v
  have htz_depth : tz.innerDepth (tz.lca u v) = h - fz (tz.lca u v) / 2 := by
    have hmemC : tz.lca u v ∈ C := tz.lca_mem_clades u v
    have hcard1 : 1 < (tz.lca u v).card := tz.one_lt_card_lca_of_ne huv
    change (if tz.lca u v ∈ C ∧ 1 < (tz.lca u v).card then h - fz (tz.lca u v) / 2 else 0) = _
    rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hmemC, hcard1⟩)]
  have hx_eq : x (TaxonPair.mkPair huv) + a = fx (tz.lca u v) := by
    have hp := hcx (TaxonPair.mkPair huv)
    rw [treePairDist_mkPair_of_isThreePoint tx.treeDist_isThreePoint huv,
      tx.treeDist_of_ne huv, ← hl1] at hp; dsimp [fx]; linarith
  have hy_eq : y (TaxonPair.mkPair huv) + b = fy (tz.lca u v) := by
    have hp := hcy (TaxonPair.mkPair huv)
    rw [treePairDist_mkPair_of_isThreePoint ty.treeDist_isThreePoint huv,
      ty.treeDist_of_ne huv, ← hl2] at hp; dsimp [fy]; linarith
  change 2 * (h - tz.innerDepth (tz.lca u v)) = max (x (TaxonPair.mkPair huv) + a)
    (y (TaxonPair.mkPair huv) + b)
  rw [htz_depth]; dsimp only [fz]; rw [← hx_eq, ← hy_eq]; ring

/-- If a nonempty finite set `S` of equidistant trees all share the same combinatorial clade
hierarchy `C`, then `tropicalMedian S` also lies in `combinatorialTypeCone C`. -/
theorem tropicalMedian_mem_combinatorialTypeCone {X : Type*} [Fintype X] [DecidableEq X]
    {C : Finset (Finset X)} {S : Finset (TropicalTorus (TaxonPair X))} (hS : S.Nonempty)
    (hSub : (S : Set (TropicalTorus (TaxonPair X))) ⊆ combinatorialTypeCone C) :
    tropicalMedian S ∈ combinatorialTypeCone C :=
  tropConvexHull_subset_of_isMaxTropConvex hSub (isMaxTropConvex_combinatorialTypeCone C)
    (tropicalMedian_mem_tropConvexHull hS)

/-- A point `q : TropicalTorus (TaxonPair X)` is `ζ`-binary if for every triple of distinct taxa
`a, b, c` and every representative `x` of `q`,
`ζ < max {x_{ab}, x_{ac}, x_{bc}} - min {x_{ab}, x_{ac}, x_{bc}}`. -/
def IsZetaBinary {X : Type*} [DecidableEq X] (ζ : ℝ) (q : TropicalTorus (TaxonPair X)) : Prop :=
  ∀ x : TaxonPair X → ℝ, TropicalTorus.mk x = q →
    ∀ a b c : X, ∀ (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      ζ < max (x (TaxonPair.mkPair hab))
            (max (x (TaxonPair.mkPair hac)) (x (TaxonPair.mkPair hbc))) -
          min (x (TaxonPair.mkPair hab))
            (min (x (TaxonPair.mkPair hac)) (x (TaxonPair.mkPair hbc)))

theorem isZetaBinary_def {X : Type*} [DecidableEq X] (ζ : ℝ) (q : TropicalTorus (TaxonPair X)) :
    IsZetaBinary ζ q =
      (∀ x : TaxonPair X → ℝ, TropicalTorus.mk x = q →
        ∀ a b c : X, ∀ (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
          ζ < max (x (TaxonPair.mkPair hab))
                (max (x (TaxonPair.mkPair hac)) (x (TaxonPair.mkPair hbc))) -
              min (x (TaxonPair.mkPair hab))
                (min (x (TaxonPair.mkPair hac)) (x (TaxonPair.mkPair hbc)))) := by rfl

@[simp, grind =] theorem isZetaBinary_iff_exists_rep {X : Type*} [DecidableEq X] (ζ : ℝ)
    (q : TropicalTorus (TaxonPair X)) :
    IsZetaBinary ζ q ↔
      ∃ x : TaxonPair X → ℝ, TropicalTorus.mk x = q ∧
        ∀ a b c : X, ∀ (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
          ζ < max (x (TaxonPair.mkPair hab))
                (max (x (TaxonPair.mkPair hac)) (x (TaxonPair.mkPair hbc))) -
              min (x (TaxonPair.mkPair hab))
                (min (x (TaxonPair.mkPair hac)) (x (TaxonPair.mkPair hbc))) := by
  rw [isZetaBinary_def]
  refine ⟨fun h ↦ let ⟨x, hx⟩ := TropicalTorus.exists_mk q; ⟨x, hx, h x hx⟩,
    fun ⟨x, hxq, hx⟩ y hy a b c hab hac hbc ↦ ?_⟩
  obtain ⟨d, hd⟩ := TropicalTorus.mk_eq_mk_iff.mp (hy.trans hxq.symm)
  have heq : ∀ u v : TaxonPair X → ℝ, (∀ p, u p = v p + d) →
      max (u (TaxonPair.mkPair hab)) (max (u (TaxonPair.mkPair hac)) (u (TaxonPair.mkPair hbc))) -
        min (u (TaxonPair.mkPair hab))
          (min (u (TaxonPair.mkPair hac)) (u (TaxonPair.mkPair hbc))) =
      max (v (TaxonPair.mkPair hab)) (max (v (TaxonPair.mkPair hac)) (v (TaxonPair.mkPair hbc))) -
        min (v (TaxonPair.mkPair hab))
          (min (v (TaxonPair.mkPair hac)) (v (TaxonPair.mkPair hbc))) := fun u v huv ↦ by
    rw [huv, huv, huv]; simp only [max_add_add_right, min_add_add_right]; ring
  rw [heq y x (fun p ↦ by linarith [hd p])]; exact hx a b c hab hac hbc

/-- **Open Outlook Question** (`sec:outlook`): for `N ≥ 3` and finite combinatorial-type datasets
`S` of equidistant trees, do there exist non-vacuous bounds `ζBound` and `ηBound` (with
`0 < ζBound k m` and `((N - 2) * (ζBound k m / 2)) < ηBound k m` whenever `1 ≤ k ≤ m`) ensuring
that whenever all trees in `S` are `(ζBound k |S|)`-binary with `maxInnerDepth ≤ ηBound k |S|`,
tropical `k`-means++ recovers the combinatorial-type clustering of `S` with positive Markov
probability? -/
def CombinatorialTypeRecoveryQuestion (X : Type*) [Fintype X] [DecidableEq X] : Prop :=
  3 ≤ Fintype.card X →
    ∃ (ζBound ηBound : ℕ → ℕ → ℝ),
      (∀ k m : ℕ, 1 ≤ k → k ≤ m →
        0 < ζBound k m ∧ ((Fintype.card X : ℝ) - 2) * (ζBound k m / 2) < ηBound k m) ∧
      ∀ (𝓣 : Finset (CladeEquidistantTree X)) (h𝓣 : 𝓣.Nonempty) (k : ℕ) [NeZero k],
        let S : Finset (TropicalTorus (TaxonPair X)) := by classical exact 𝓣.image treeVec
        let C_comb : Finset (Finset (TropicalTorus (TaxonPair X))) := by
          classical
          exact (𝓣.image fun t ↦ t.clades).image fun cl ↦
            (𝓣.filter fun t ↦ t.clades = cl).image treeVec
        C_comb.card = k →
        (∀ t ∈ 𝓣, IsZetaBinary (ζBound k S.card) (treeVec t) ∧
          t.maxInnerDepth ≤ ηBound k S.card) →
        0 < (kmeansPPCentersPMF S (by classical exact h𝓣.image treeVec) tropicalAsymDist
          (k - 1)).map (fun c₀ ↦ tropLloydClusters S (tropKMeansPPFinalAssign S c₀)) C_comb

theorem combinatorialTypeRecoveryQuestion_def (X : Type*) [Fintype X] [DecidableEq X] :
    CombinatorialTypeRecoveryQuestion X =
      (3 ≤ Fintype.card X →
        ∃ (ζBound ηBound : ℕ → ℕ → ℝ),
          (∀ k m : ℕ, 1 ≤ k → k ≤ m →
            0 < ζBound k m ∧ ((Fintype.card X : ℝ) - 2) * (ζBound k m / 2) < ηBound k m) ∧
          ∀ (𝓣 : Finset (CladeEquidistantTree X)) (h𝓣 : 𝓣.Nonempty) (k : ℕ) [NeZero k],
            let S : Finset (TropicalTorus (TaxonPair X)) := by classical exact 𝓣.image treeVec
            let C_comb : Finset (Finset (TropicalTorus (TaxonPair X))) := by
              classical
              exact (𝓣.image fun t ↦ t.clades).image fun cl ↦
                (𝓣.filter fun t ↦ t.clades = cl).image treeVec
            C_comb.card = k →
            (∀ t ∈ 𝓣, IsZetaBinary (ζBound k S.card) (treeVec t) ∧
              t.maxInnerDepth ≤ ηBound k S.card) →
            0 < (kmeansPPCentersPMF S (by classical exact h𝓣.image treeVec) tropicalAsymDist
              (k - 1)).map (fun c₀ ↦ tropLloydClusters S (tropKMeansPPFinalAssign S c₀))
              C_comb) := by rfl

end Outlook

end Papers.arxiv_2602_24095

end
