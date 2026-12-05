module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Pabbaraju, "Optimal Unambiguous DNFs
   and Alon-Saks-Seymour", arXiv:2608.02533, https://arxiv.org/abs/2608.02533. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02533.UnambiguousDNF

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial Functions, Intersecting Hypergraphs, and Matching Upper Bounds

Formalization of Corollaries 1.1 and 1.2 (`corollary:partial-functions`,
`corollary:intersecting-hypergraphs`, `intro.tex:63-76`), the partial function `H` of Section 5
(`approx-degree.tex:11-48`), and the matching quadratic upper bounds of Appendix A
(`claim:partial-functions-separation-optimality`,
`claim:intersecting-hypergraphs-separation-optimality`, `appendix.tex:6-101`) from
Chirag Pabbaraju, *Optimal Unambiguous DNFs and Alon-Saks-Seymour* (`arXiv:2608.02533`).

## Main definitions

* `partialSplitX`, `partialSplitY`: projections of `{0,1}^{2n²}` into `x, y ∈ {0,1}^{n²}`.
* `pabbarajuPartialFun`: the partial Boolean function `H : {0,1}^{2n²} → {0,1,*}` built from the
  unambiguous DNF `pabbarajuFun`.

## Main results

* `corollary_partial_functions` (`corollary:partial-functions`): partial function on `2n²` bits
  with `C(H) ≤ 12 * n` and `min(C_{0̄}(H, 0), C_{1̄}(H, 0)) ≥ n * (n - ⌊n/2⌋ + 1)`.
* `corollary_intersecting_hypergraphs` (`corollary:intersecting-hypergraphs`): intersecting
  hypergraph on `4n² + 2` vertices of rank `≤ 12 * n + 1` with 2-coloring whose monochromatic
  hitting sets all have size `≥ n * (n - ⌊n/2⌋ + 1)`.
* `claim_partial_functions_optimality` (`claim:partial-functions-separation-optimality`):
  `min(C_{0̄}(f, x), C_{1̄}(f, x)) ≤ C(f)²` for every partial function `f` and `x ∈ f⁻¹(*)`.
* `claim_intersecting_hypergraphs_optimality`
  (`claim:intersecting-hypergraphs-separation-optimality`): every 2-colored intersecting hypergraph
  admits a monochromatic hitting set of size at most `r(G)²`.
-/

public section

open Finset Cslib Cslib.QueryComplexity

namespace Papers.arxiv_2608_02533

/-! ### Partial function `H` and Corollary 1.1 -/

section PartialFunctionH

/-- Extract the `x`-half of an input `z ∈ {0,1}^{2m}`. -/
@[expose] def partialSplitX {m : ℕ} (z : BitString (2 * m)) : BitString m :=
  fun u => z (finProdFinEquiv (⟨0, by decide⟩, u))

/-- Coordinate evaluation of `partialSplitX`. -/
theorem partialSplitX_apply {m : ℕ} (z : BitString (2 * m)) (u : Fin m) :
    partialSplitX z u = z (finProdFinEquiv (⟨0, by decide⟩, u)) :=
  rfl

/-- Extract the `y`-half of an input `z ∈ {0,1}^{2m}`. -/
@[expose] def partialSplitY {m : ℕ} (z : BitString (2 * m)) : BitString m :=
  fun u => z (finProdFinEquiv (⟨1, by decide⟩, u))

/-- Combine `x, y ∈ {0,1}^m` into a single input in `{0,1}^{2m}`. -/
@[expose] def partialJoin {m : ℕ} (x y : BitString m) : BitString (2 * m) :=
  fun p =>
    let q := finProdFinEquiv.symm p
    if q.1 = ⟨0, by decide⟩ then x q.2 else y q.2

@[simp] theorem partialSplitX_partialJoin {m : ℕ} (x y : BitString m) :
    partialSplitX (partialJoin x y) = x := by
  funext u
  simp [partialSplitX, partialJoin]

@[simp] theorem partialSplitY_partialJoin {m : ℕ} (x y : BitString m) :
    partialSplitY (partialJoin x y) = y := by
  funext u
  simp [partialSplitY, partialJoin]

/-- The unique term `(i, S)` of `pabbarajuFun n hn` satisfied by `x`, if one exists. -/
theorem unique_term_pabbarajuFun {n : ℕ} (hn : 2 ≤ n) {x : BitString (n * n)}
    {i j : Fin n} {S S' : Finset (Fin n)} (hS : S.card = n / 2) (hS' : S'.card = n / 2)
    (hP : ∀ u ∈ pabbarajuPosSet n i S, x u = true)
    (hN : ∀ v ∈ pabbarajuNegSet n (goodPermFamily n hn) i S, x v = false)
    (hP' : ∀ u ∈ pabbarajuPosSet n j S', x u = true)
    (hN' : ∀ v ∈ pabbarajuNegSet n (goodPermFamily n hn) j S', x v = false) :
    (i, S) = (j, S') := by
  by_contra hne
  rcases pairwise_incompatible (by omega : 1 ≤ n / 2) (goodPermFamily n hn) hS hS' hne with
    ⟨u, hu⟩ | ⟨u, hu⟩
  · rw [Finset.mem_inter] at hu
    have h1 := hP u hu.1
    have h2 := hN' u hu.2
    rw [h1] at h2
    cases h2
  · rw [Finset.mem_inter] at hu
    have h1 := hP' u hu.1
    have h2 := hN u hu.2
    rw [h1] at h2
    cases h2

/-- The partial function `H : {0,1}^{2n²} → {0,1,*}` from Corollary 1.1 and Section 5:
`H(x, y) = ⋁_{u ∈ P_T} y_u` if `x` satisfies the unique term `T = (i, S)` of `pabbarajuFun`, and
`*` (`none`) otherwise. -/
noncomputable def pabbarajuPartialFun (n : ℕ) (hn : 2 ≤ n) : PartialBoolFun (2 * (n * n)) := by
  classical
  exact fun z =>
    if h : ∃ p : Fin n × Finset (Fin n), p.2.card = n / 2 ∧
        (∀ u ∈ pabbarajuPosSet n p.1 p.2, partialSplitX z u = true) ∧
        (∀ v ∈ pabbarajuNegSet n (goodPermFamily n hn) p.1 p.2, partialSplitX z v = false) then
      some (decide (∃ u ∈ pabbarajuPosSet n h.choose.1 h.choose.2, partialSplitY z u = true))
    else
      none

/-- Evaluation of `pabbarajuPartialFun` whenever `x` satisfies term `(i, S)`. -/
theorem pabbarajuPartialFun_of_term {n : ℕ} (hn : 2 ≤ n) {z : BitString (2 * (n * n))}
    {i : Fin n} {S : Finset (Fin n)} (hS : S.card = n / 2)
    (hP : ∀ u ∈ pabbarajuPosSet n i S, partialSplitX z u = true)
    (hN : ∀ v ∈ pabbarajuNegSet n (goodPermFamily n hn) i S, partialSplitX z v = false) :
    pabbarajuPartialFun n hn z =
      some (decide (∃ u ∈ pabbarajuPosSet n i S, partialSplitY z u = true)) := by
  classical
  have hex : ∃ p : Fin n × Finset (Fin n), p.2.card = n / 2 ∧
      (∀ u ∈ pabbarajuPosSet n p.1 p.2, partialSplitX z u = true) ∧
      (∀ v ∈ pabbarajuNegSet n (goodPermFamily n hn) p.1 p.2, partialSplitX z v = false) :=
    ⟨(i, S), hS, hP, hN⟩
  simp only [pabbarajuPartialFun, hex, ↓reduceDIte]
  have hspec := hex.choose_spec
  have heq : hex.choose = (i, S) :=
    unique_term_pabbarajuFun hn hspec.1 hS hspec.2.1 hspec.2.2 hP hN
  rw [heq]

/-- Characterization of `pabbarajuPartialFun n hn z = some b`. -/
theorem pabbarajuPartialFun_eq_some_iff {n : ℕ} (hn : 2 ≤ n) {z : BitString (2 * (n * n))}
    {b : Bool} :
    pabbarajuPartialFun n hn z = some b ↔
      ∃ (i : Fin n) (S : Finset (Fin n)), S.card = n / 2 ∧
        (∀ u ∈ pabbarajuPosSet n i S, partialSplitX z u = true) ∧
        (∀ v ∈ pabbarajuNegSet n (goodPermFamily n hn) i S, partialSplitX z v = false) ∧
        decide (∃ u ∈ pabbarajuPosSet n i S, partialSplitY z u = true) = b := by
  classical
  constructor
  · intro h
    by_cases hex : ∃ p : Fin n × Finset (Fin n), p.2.card = n / 2 ∧
        (∀ u ∈ pabbarajuPosSet n p.1 p.2, partialSplitX z u = true) ∧
        (∀ v ∈ pabbarajuNegSet n (goodPermFamily n hn) p.1 p.2, partialSplitX z v = false)
    · obtain ⟨⟨i, S⟩, hS, hP, hN⟩ := hex
      rw [pabbarajuPartialFun_of_term hn hS hP hN] at h
      exact ⟨i, S, hS, hP, hN, Option.some.inj h⟩
    · simp only [pabbarajuPartialFun, hex, ↓reduceDIte] at h
      cases h
  · rintro ⟨i, S, hS, hP, hN, hb⟩
    rw [pabbarajuPartialFun_of_term hn hS hP hN, hb]

/-- At the all-zeros input, `pabbarajuPartialFun` evaluates to `*` (`none`). -/
theorem pabbarajuPartialFun_zero {n : ℕ} (hn : 2 ≤ n) :
    pabbarajuPartialFun n hn (fun _ => false) = none := by
  classical
  have hno : ¬ ∃ p : Fin n × Finset (Fin n), p.2.card = n / 2 ∧
      (∀ u ∈ pabbarajuPosSet n p.1 p.2, partialSplitX (fun _ => false) u = true) ∧
      (∀ v ∈ pabbarajuNegSet n (goodPermFamily n hn) p.1 p.2,
        partialSplitX (fun _ => false) v = false) := by
    rintro ⟨⟨i, S⟩, hS, hP, _⟩
    have hne : S.Nonempty := Finset.card_pos.mp (by rw [hS]; omega)
    obtain ⟨u, hu⟩ := hne
    have := hP (bucketEmb n i u) (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
    simp [partialSplitX] at this
  simp only [pabbarajuPartialFun, hno, ↓reduceDIte]

/-- Certificate complexity upper bound `C(H) ≤ 12 * n` for `pabbarajuPartialFun`. -/
theorem partialCertComplexity_pabbarajuPartialFun_le {n : ℕ} (hn : 2 ≤ n) :
    partialCertComplexity (pabbarajuPartialFun n hn) ≤ 12 * n := by
  classical
  refine partialCertComplexity_le (fun z hz0 => ?_) (fun z hz1 => ?_)
  · -- 0-certificate of size at most `|P| + |N| + |P| ≤ 11n + n = 12n`
    obtain ⟨i, S, hS, hP, hN, hy0⟩ := (pabbarajuPartialFun_eq_some_iff hn).mp hz0
    have hy_all : ∀ u ∈ pabbarajuPosSet n i S, partialSplitY z u = false := by
      intro u hu
      rw [← Bool.not_eq_true]
      intro hut
      have : decide (∃ v ∈ pabbarajuPosSet n i S, partialSplitY z v = true) = true :=
        decide_eq_true ⟨u, hu, hut⟩
      rw [this] at hy0
      cases hy0
    let xCoords : Finset (Fin (2 * (n * n))) :=
      (pabbarajuPosSet n i S ∪ pabbarajuNegSet n (goodPermFamily n hn) i S).image
        fun u => finProdFinEquiv (⟨0, by decide⟩, u)
    let yCoords : Finset (Fin (2 * (n * n))) :=
      (pabbarajuPosSet n i S).image fun u => finProdFinEquiv (⟨1, by decide⟩, u)
    let dom := xCoords ∪ yCoords
    let ρ := restrict z dom
    have hA : Agrees ρ z := agrees_restrict_iff.mpr fun _ _ => rfl
    have hF : PartialForces (pabbarajuPartialFun n hn) ρ false := by
      intro z' hz'
      have hag := agrees_restrict_iff.mp hz'
      have hP' : ∀ u ∈ pabbarajuPosSet n i S, partialSplitX z' u = true := fun u hu => by
        have hmem : finProdFinEquiv (⟨0, by decide⟩, u) ∈ dom :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_union_left _ hu, rfl⟩)
        exact (hag _ hmem).trans (hP u hu)
      have hN' : ∀ v ∈ pabbarajuNegSet n (goodPermFamily n hn) i S,
          partialSplitX z' v = false := fun v hv => by
        have hmem : finProdFinEquiv (⟨0, by decide⟩, v) ∈ dom :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_union_right _ hv, rfl⟩)
        exact (hag _ hmem).trans (hN v hv)
      rw [pabbarajuPartialFun_of_term hn hS hP' hN']
      congr 1
      rw [decide_eq_false_iff_not]
      rintro ⟨u, hu, hut⟩
      have hmem : finProdFinEquiv (⟨1, by decide⟩, u) ∈ dom :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
      have := (hag _ hmem).trans (hy_all u hu)
      change partialSplitY z' u = false at this
      rw [hut] at this
      cases this
    have hsz : size ρ ≤ 12 * n := by
      rw [size, support_restrict]
      have h1 : dom.card ≤ xCoords.card + yCoords.card := Finset.card_union_le _ _
      have h2 : xCoords.card ≤
          (pabbarajuPosSet n i S).card + (pabbarajuNegSet n (goodPermFamily n hn) i S).card :=
        Finset.card_image_le.trans (Finset.card_union_le _ _)
      have h3 : yCoords.card ≤ (pabbarajuPosSet n i S).card := Finset.card_image_le
      have h4 := card_pabbarajuPosSet_add_negSet hn i hS
      have h5 : (pabbarajuPosSet n i S).card ≤ n := by
        rw [card_pabbarajuPosSet, hS]; omega
      omega
    exact (partialCertComplexityAt_le hA hF).trans hsz
  · -- 1-certificate of size at most `|P| + |N| + 1 ≤ 11n + 1 ≤ 12n`
    obtain ⟨i, S, hS, hP, hN, hy1⟩ := (pabbarajuPartialFun_eq_some_iff hn).mp hz1
    obtain ⟨u₀, hu₀, hyu₀⟩ := of_decide_eq_true hy1
    let xCoords : Finset (Fin (2 * (n * n))) :=
      (pabbarajuPosSet n i S ∪ pabbarajuNegSet n (goodPermFamily n hn) i S).image
        fun u => finProdFinEquiv (⟨0, by decide⟩, u)
    let dom := insert (finProdFinEquiv (⟨1, by decide⟩, u₀)) xCoords
    let ρ := restrict z dom
    have hA : Agrees ρ z := agrees_restrict_iff.mpr fun _ _ => rfl
    have hF : PartialForces (pabbarajuPartialFun n hn) ρ true := by
      intro z' hz'
      have hag := agrees_restrict_iff.mp hz'
      have hP' : ∀ u ∈ pabbarajuPosSet n i S, partialSplitX z' u = true := fun u hu => by
        have hmem : finProdFinEquiv (⟨0, by decide⟩, u) ∈ dom :=
          Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨u, Finset.mem_union_left _ hu, rfl⟩)
        exact (hag _ hmem).trans (hP u hu)
      have hN' : ∀ v ∈ pabbarajuNegSet n (goodPermFamily n hn) i S,
          partialSplitX z' v = false := fun v hv => by
        have hmem : finProdFinEquiv (⟨0, by decide⟩, v) ∈ dom :=
          Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨v, Finset.mem_union_right _ hv, rfl⟩)
        exact (hag _ hmem).trans (hN v hv)
      rw [pabbarajuPartialFun_of_term hn hS hP' hN']
      congr 1
      refine decide_eq_true ⟨u₀, hu₀, ?_⟩
      exact (hag _ (Finset.mem_insert_self _ _)).trans hyu₀
    have hsz : size ρ ≤ 12 * n := by
      rw [size, support_restrict]
      have h1 : dom.card ≤ xCoords.card + 1 := Finset.card_insert_le _ _
      have h2 : xCoords.card ≤
          (pabbarajuPosSet n i S).card + (pabbarajuNegSet n (goodPermFamily n hn) i S).card :=
        Finset.card_image_le.trans (Finset.card_union_le _ _)
      have h4 := card_pabbarajuPosSet_add_negSet hn i hS
      omega
    exact (partialCertComplexityAt_le hA hF).trans hsz

/-- Lower bound `C_{0̄}(H, 0) ≥ n * (n - ⌊n/2⌋ + 1)` (`approx-degree.tex:25-34`). -/
theorem notZeroCertComplexityAt_pabbarajuPartialFun_ge {n : ℕ} (hn : 2 ≤ n) :
    n * (n - n / 2 + 1) ≤
      notZeroCertComplexityAt (pabbarajuPartialFun n hn) (fun _ => false) := by
  classical
  refine le_notZeroCertComplexityAt (by rw [pabbarajuPartialFun_zero hn]; simp) fun ρ hA hF => ?_
  let Rx : Finset (Fin (n * n)) :=
    Finset.univ.filter fun u => finProdFinEquiv ((0 : Fin 2), u) ∈ support ρ
  have hRx_le : Rx.card ≤ size ρ := by
    have hinj : Function.Injective (fun u : Fin (n * n) =>
        finProdFinEquiv ((0 : Fin 2), u)) := fun _ _ h =>
      (Prod.mk.inj (finProdFinEquiv.injective h)).2
    rw [← Finset.card_image_of_injective Rx hinj, size]
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hu).2
  refine (card_ge_of_hits_pabbarajuPosSet hn fun i S hS => ?_).trans hRx_le
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hdisj : Disjoint Rx (pabbarajuPosSet n i S) := Finset.disjoint_iff_inter_eq_empty.mpr hemp
  let z' : BitString (2 * (n * n)) :=
    partialJoin (fun u => decide (u ∈ pabbarajuPosSet n i S)) (fun _ => false)
  have hAz' : Agrees ρ z' := by
    rw [eq_restrict_support hA, agrees_restrict_iff]
    intro p hp
    obtain ⟨⟨a, u⟩, rfl⟩ := finProdFinEquiv.surjective p
    fin_cases a
    · have huRx : u ∈ Rx := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hp⟩
      have hnot : u ∉ pabbarajuPosSet n i S := Finset.disjoint_left.mp hdisj huRx
      simp [z', partialJoin, hnot]
    · simp [z', partialJoin]
  have hval : pabbarajuPartialFun n hn z' = some false := by
    rw [pabbarajuPartialFun_of_term hn (i := i) (S := S) hS]
    · simp [z']
    · intro u hu; simp [z', hu]
    · intro v hv
      have hnot : v ∉ pabbarajuPosSet n i S :=
        Finset.disjoint_right.mp (disjoint_pabbarajuPosSet_negSet _ i S) hv
      simp [z', hnot]
  exact hF z' hAz' hval

/-- Lower bound `C_{1̄}(H, 0) ≥ n * (n - ⌊n/2⌋ + 1)` (`approx-degree.tex:35-44`). -/
theorem notOneCertComplexityAt_pabbarajuPartialFun_ge {n : ℕ} (hn : 2 ≤ n) :
    n * (n - n / 2 + 1) ≤
      notOneCertComplexityAt (pabbarajuPartialFun n hn) (fun _ => false) := by
  classical
  refine le_notOneCertComplexityAt (by rw [pabbarajuPartialFun_zero hn]; simp) fun ρ hA hF => ?_
  let Rx : Finset (Fin (n * n)) :=
    Finset.univ.filter fun u => finProdFinEquiv ((0 : Fin 2), u) ∈ support ρ
  let Ry : Finset (Fin (n * n)) :=
    Finset.univ.filter fun u => finProdFinEquiv ((1 : Fin 2), u) ∈ support ρ
  have hRxy_le : (Rx ∪ Ry).card ≤ size ρ := by
    have hinj0 : Function.Injective (fun u : Fin (n * n) =>
        finProdFinEquiv ((0 : Fin 2), u)) := fun _ _ h =>
      (Prod.mk.inj (finProdFinEquiv.injective h)).2
    have hinj1 : Function.Injective (fun u : Fin (n * n) =>
        finProdFinEquiv ((1 : Fin 2), u)) := fun _ _ h =>
      (Prod.mk.inj (finProdFinEquiv.injective h)).2
    let img0 := Rx.image fun u => finProdFinEquiv ((0 : Fin 2), u)
    let img1 := Ry.image fun u => finProdFinEquiv ((1 : Fin 2), u)
    have hdisj01 : Disjoint img0 img1 := by
      rw [Finset.disjoint_left]
      intro p hp0 hp1
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp0
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hp1
      have h01 := (Prod.mk.inj (finProdFinEquiv.injective hv)).1
      exact absurd h01 (by decide)
    have hsub : img0 ∪ img1 ⊆ support ρ := by
      rw [Finset.union_subset_iff]
      constructor
      · intro p hp
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
        exact (Finset.mem_filter.mp hu).2
      · intro p hp
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
        exact (Finset.mem_filter.mp hu).2
    calc (Rx ∪ Ry).card
        ≤ Rx.card + Ry.card := Finset.card_union_le _ _
      _ = img0.card + img1.card := by
          rw [Finset.card_image_of_injective Rx hinj0, Finset.card_image_of_injective Ry hinj1]
      _ = (img0 ∪ img1).card := (Finset.card_union_of_disjoint hdisj01).symm
      _ ≤ (support ρ).card := Finset.card_le_card hsub
  refine (card_ge_of_hits_pabbarajuPosSet hn fun i S hS => ?_).trans hRxy_le
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hdisj : Disjoint (Rx ∪ Ry) (pabbarajuPosSet n i S) :=
    Finset.disjoint_iff_inter_eq_empty.mpr hemp
  have hSne : (pabbarajuPosSet n i S).Nonempty := by
    rw [← Finset.card_pos, card_pabbarajuPosSet, hS]; omega
  obtain ⟨u₀, hu₀⟩ := hSne
  let z' : BitString (2 * (n * n)) :=
    partialJoin (fun u => decide (u ∈ pabbarajuPosSet n i S)) (fun u => decide (u = u₀))
  have hAz' : Agrees ρ z' := by
    rw [eq_restrict_support hA, agrees_restrict_iff]
    intro p hp
    obtain ⟨⟨a, u⟩, rfl⟩ := finProdFinEquiv.surjective p
    fin_cases a
    · have huR : u ∈ Rx ∪ Ry :=
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hp⟩)
      have hnot : u ∉ pabbarajuPosSet n i S := Finset.disjoint_left.mp hdisj huR
      simp [z', partialJoin, hnot]
    · have huR : u ∈ Rx ∪ Ry :=
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hp⟩)
      have hnot : u ≠ u₀ := fun h => Finset.disjoint_left.mp hdisj huR (h ▸ hu₀)
      simp [z', partialJoin, hnot]
  have hval : pabbarajuPartialFun n hn z' = some true := by
    rw [pabbarajuPartialFun_of_term hn (i := i) (S := S) hS]
    · congr 1
      refine decide_eq_true ⟨u₀, hu₀, ?_⟩
      simp [z']
    · intro u hu; simp [z', hu]
    · intro v hv
      have hnot : v ∉ pabbarajuPosSet n i S :=
        Finset.disjoint_right.mp (disjoint_pabbarajuPosSet_negSet _ i S) hv
      simp [z', hnot]
  exact hF z' hAz' hval

/-- **Corollary 1.1 (`corollary:partial-functions`, `intro.tex:63-69`)**: For any `n ≥ 2`, there
exists a partial function `H : {0,1}^{2n²} → {0,1,*}` and an input `z ∈ H⁻¹(*)` such that
`min(C_{0̄}(H, z), C_{1̄}(H, z)) ≥ n * (n - ⌊n/2⌋ + 1)` and `C(H) ≤ 12 * n`. -/
theorem corollary_partial_functions (n : ℕ) (hn : 2 ≤ n) :
    ∃ (H : PartialBoolFun (2 * (n * n))) (z : BitString (2 * (n * n))),
      H z = none ∧
        n * (n - n / 2 + 1) ≤
          min (notZeroCertComplexityAt H z) (notOneCertComplexityAt H z) ∧
        partialCertComplexity H ≤ 12 * n :=
  ⟨pabbarajuPartialFun n hn, fun _ => false, pabbarajuPartialFun_zero hn,
    le_min (notZeroCertComplexityAt_pabbarajuPartialFun_ge hn)
      (notOneCertComplexityAt_pabbarajuPartialFun_ge hn),
    partialCertComplexity_pabbarajuPartialFun_le hn⟩

end PartialFunctionH

/-! ### Puzzle II → Puzzle III reduction and Corollary 1.2 -/

section IntersectingHypergraphs

/-- Puzzle II → Puzzle III reduction (Balodis et al. 2023, Section 5.3): given any partial
function `f : {0,1}^m → {0,1,*}` and input `x₀ : {0,1}^m`, construct an intersecting hypergraph on
`2m + 2` vertices of rank at most `C(f) + 1` and a 2-coloring whose monochromatic hitting sets all
have size at least `min(C_{0̄}(f, x₀), C_{1̄}(f, x₀))`. -/
theorem intersectingHypergraph_of_partialFun {m : ℕ} (f : PartialBoolFun m) (x₀ : BitString m) :
    ∃ (G : FinHypergraph ((Fin m × Bool) ⊕ Bool)) (c : (Fin m × Bool) ⊕ Bool → Bool),
      G.IsIntersecting ∧
      G.rank ≤ partialCertComplexity f + 1 ∧
      ∀ S : Finset ((Fin m × Bool) ⊕ Bool), IsMonochromatic c S → G.IsHittingSet S →
        min (notZeroCertComplexityAt f x₀) (notOneCertComplexityAt f x₀) ≤ S.card := by
  classical
  let V := (Fin m × Bool) ⊕ Bool
  let c : V → Bool := fun v => match v with
    | Sum.inl (_, b) => b
    | Sum.inr b => !b
  let edge0 (ρ : PartialAssignment m) : Finset V :=
    insert (Sum.inr false) ((support ρ).image fun i =>
      Sum.inl (i, (ρ i).getD false == x₀ i))
  let edge1 (σ : PartialAssignment m) : Finset V :=
    insert (Sum.inr true) ((support σ).image fun i =>
      Sum.inl (i, (σ i).getD false != x₀ i))
  let certs0 : Finset (PartialAssignment m) :=
    (Finset.univ.filter fun x : BitString m => f x = some false).image fun x =>
      if h : f x = some false then (exists_partialCert_of_eq h).choose else ofBitString x
  let certs1 : Finset (PartialAssignment m) :=
    (Finset.univ.filter fun x : BitString m => f x = some true).image fun x =>
      if h : f x = some true then (exists_partialCert_of_eq h).choose else ofBitString x
  have hcert0_spec : ∀ ρ ∈ certs0,
      PartialForces f ρ false ∧ size ρ ≤ partialCertComplexity f := by
    intro ρ hρ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hρ
    have hfx : f x = some false := (Finset.mem_filter.mp hx).2
    simp only [hfx, ↓reduceDIte]
    have hsp := (exists_partialCert_of_eq hfx).choose_spec
    exact ⟨hsp.2.1, hsp.2.2.trans (partialCertComplexityAt_false_le hfx)⟩
  have hcert1_spec : ∀ σ ∈ certs1,
      PartialForces f σ true ∧ size σ ≤ partialCertComplexity f := by
    intro σ hσ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hσ
    have hfx : f x = some true := (Finset.mem_filter.mp hx).2
    simp only [hfx, ↓reduceDIte]
    have hsp := (exists_partialCert_of_eq hfx).choose_spec
    exact ⟨hsp.2.1, hsp.2.2.trans (partialCertComplexityAt_true_le hfx)⟩
  let G : FinHypergraph V := ⟨certs0.image edge0 ∪ certs1.image edge1⟩
  refine ⟨G, c, ?_, ?_, ?_⟩
  · -- Intersecting
    intro e₁ he₁ e₂ he₂
    simp only [G, Finset.mem_union, Finset.mem_image] at he₁ he₂
    have hcross : ∀ (ρ σ : PartialAssignment m),
        PartialForces f ρ false → PartialForces f σ true →
        ∃ v, v ∈ edge0 ρ ∧ v ∈ edge1 σ := by
      intro ρ σ hFρ hFσ
      have hdis : ∃ i : Fin m, ∃ b₁ b₂ : Bool, ρ i = some b₁ ∧ σ i = some b₂ ∧ b₁ ≠ b₂ := by
        by_contra hcons
        push Not at hcons
        let y : BitString m := fun i =>
          match ρ i, σ i with
          | some b, _ => b
          | none, some b => b
          | none, none => false
        have hAρ : Agrees ρ y := fun i b hb => by simp [y, hb]
        have hAσ : Agrees σ y := fun i b hb => by
          cases hρi : ρ i with
          | none => simp [y, hρi, hb]
          | some b₁ =>
            have heq : b₁ = b := hcons i b₁ b hρi hb
            simp [y, hρi, heq]
        have h0 := hFρ y hAρ
        have h1 := hFσ y hAσ
        rw [h0] at h1
        cases h1
      obtain ⟨i, b₁, b₂, hρi, hσi, hne⟩ := hdis
      have hb2 : b₂ = !b₁ := by cases b₁ <;> cases b₂ <;> simp_all
      have hbit : (b₁ == x₀ i) = (b₂ != x₀ i) := by
        rw [hb2]; cases b₁ <;> cases x₀ i <;> decide
      have hiρ : i ∈ support ρ := mem_support.mpr (by simp [hρi])
      have hiσ : i ∈ support σ := mem_support.mpr (by simp [hσi])
      refine ⟨Sum.inl (i, b₁ == x₀ i), ?_, ?_⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hiρ, by simp [hρi]⟩)
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hiσ, by simp [hσi, hbit]⟩)
    rcases he₁ with ⟨ρ₁, hρ₁, rfl⟩ | ⟨σ₁, hσ₁, rfl⟩ <;>
      rcases he₂ with ⟨ρ₂, hρ₂, rfl⟩ | ⟨σ₂, hσ₂, rfl⟩
    · exact ⟨Sum.inr false, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
    · exact hcross ρ₁ σ₂ (hcert0_spec ρ₁ hρ₁).1 (hcert1_spec σ₂ hσ₂).1
    · obtain ⟨v, hv2, hv1⟩ := hcross ρ₂ σ₁ (hcert0_spec ρ₂ hρ₂).1 (hcert1_spec σ₁ hσ₁).1
      exact ⟨v, hv1, hv2⟩
    · exact ⟨Sum.inr true, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
  · -- Rank ≤ C(f) + 1
    refine Finset.sup_le fun e he => ?_
    simp only [G, Finset.mem_union, Finset.mem_image] at he
    rcases he with ⟨ρ, hρ, rfl⟩ | ⟨σ, hσ, rfl⟩
    · have h1 := Finset.card_insert_le (Sum.inr false : V)
        ((support ρ).image fun i => Sum.inl (i, (ρ i).getD false == x₀ i))
      have h2 : ((support ρ).image fun i => (Sum.inl (i, (ρ i).getD false == x₀ i) : V)).card ≤
          size ρ := Finset.card_image_le
      have h3 := (hcert0_spec ρ hρ).2
      dsimp only [edge0]
      omega
    · have h1 := Finset.card_insert_le (Sum.inr true : V)
        ((support σ).image fun i => Sum.inl (i, (σ i).getD false != x₀ i))
      have h2 : ((support σ).image fun i => (Sum.inl (i, (σ i).getD false != x₀ i) : V)).card ≤
          size σ := Finset.card_image_le
      have h3 := (hcert1_spec σ hσ).2
      dsimp only [edge1]
      omega
  · -- Monochromatic hitting set lower bound
    intro S ⟨b, hb⟩ hhit
    cases b
    · -- Color `false`: `Sum.inr false ∉ S`, so `S` hits every `edge0` on a disagreement with `x₀`
      let I : Finset (Fin m) := Finset.univ.filter fun i => Sum.inl (i, false) ∈ S
      have hI_le : I.card ≤ S.card := by
        have hinj : Function.Injective (fun i : Fin m => (Sum.inl (i, false) : V)) :=
          fun _ _ h => by injection h with h'; exact (Prod.mk.inj h').1
        rw [← Finset.card_image_of_injective I hinj]
        refine Finset.card_le_card fun v hv => ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp hi).2
      have hF : PartialForcesNot f (restrict x₀ I) false := by
        intro y hy hfy
        let ρ := (exists_partialCert_of_eq hfy).choose
        have hρ_sp := (exists_partialCert_of_eq hfy).choose_spec
        have hρ_mem : ρ ∈ certs0 := by
          refine Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hfy⟩, ?_⟩
          simp [hfy, ρ]
        have he_mem : edge0 ρ ∈ G.edges :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ρ, hρ_mem, rfl⟩)
        obtain ⟨v, hvS, hve⟩ := hhit (edge0 ρ) he_mem
        rcases Finset.mem_insert.mp hve with rfl | hvimg
        · have hcf := hb (Sum.inr false) hvS
          simp [c] at hcf
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvimg
          have hcv : ((ρ i).getD false == x₀ i) = false := hb _ hvS
          have hdis : (ρ i).getD false ≠ x₀ i := by
            cases h1 : (ρ i).getD false <;> cases h2 : x₀ i <;> simp_all
          have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcv ▸ hvS⟩
          have hyi : y i = x₀ i := agrees_restrict_iff.mp hy i hiI
          obtain ⟨bi, hbi⟩ := Option.isSome_iff_exists.mp (mem_support.mp hi)
          have hρy : y i = bi := hρ_sp.1 i bi hbi
          rw [hbi] at hdis
          exact hdis (hρy.symm.trans hyi)
      have hle : notZeroCertComplexityAt f x₀ ≤ I.card := by
        have := notZeroCertComplexityAt_le (agrees_restrict_iff.mpr fun _ _ => rfl) hF
        simpa [size, support_restrict] using this
      exact (min_le_left _ _).trans (hle.trans hI_le)
    · -- Color `true`: `Sum.inr true ∉ S`, so `S` hits every `edge1` on a disagreement with `x₀`
      let I : Finset (Fin m) := Finset.univ.filter fun i => Sum.inl (i, true) ∈ S
      have hI_le : I.card ≤ S.card := by
        have hinj : Function.Injective (fun i : Fin m => (Sum.inl (i, true) : V)) :=
          fun _ _ h => by injection h with h'; exact (Prod.mk.inj h').1
        rw [← Finset.card_image_of_injective I hinj]
        refine Finset.card_le_card fun v hv => ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp hi).2
      have hF : PartialForcesNot f (restrict x₀ I) true := by
        intro y hy hfy
        let σ := (exists_partialCert_of_eq hfy).choose
        have hσ_sp := (exists_partialCert_of_eq hfy).choose_spec
        have hσ_mem : σ ∈ certs1 := by
          refine Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hfy⟩, ?_⟩
          simp [hfy, σ]
        have he_mem : edge1 σ ∈ G.edges :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨σ, hσ_mem, rfl⟩)
        obtain ⟨v, hvS, hve⟩ := hhit (edge1 σ) he_mem
        rcases Finset.mem_insert.mp hve with rfl | hvimg
        · have hcf := hb (Sum.inr true) hvS
          simp [c] at hcf
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvimg
          have hcv : ((σ i).getD false != x₀ i) = true := hb _ hvS
          have hdis : (σ i).getD false ≠ x₀ i := by
            cases h1 : (σ i).getD false <;> cases h2 : x₀ i <;> simp_all
          have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcv ▸ hvS⟩
          have hyi : y i = x₀ i := agrees_restrict_iff.mp hy i hiI
          obtain ⟨bi, hbi⟩ := Option.isSome_iff_exists.mp (mem_support.mp hi)
          have hσy : y i = bi := hσ_sp.1 i bi hbi
          rw [hbi] at hdis
          exact hdis (hσy.symm.trans hyi)
      have hle : notOneCertComplexityAt f x₀ ≤ I.card := by
        have := notOneCertComplexityAt_le (agrees_restrict_iff.mpr fun _ _ => rfl) hF
        simpa [size, support_restrict] using this
      exact (min_le_right _ _).trans (hle.trans hI_le)

/-- **Corollary 1.2 (`corollary:intersecting-hypergraphs`, `intro.tex:73-76`)**: For any `n ≥ 2`,
there exists an intersecting hypergraph `G` on `4n² + 2` vertices with rank `r(G) ≤ 12 * n + 1`
and a 2-coloring `c` such that every `c`-monochromatic hitting set has size at least
`n * (n - ⌊n/2⌋ + 1)`. -/
theorem corollary_intersecting_hypergraphs (n : ℕ) (hn : 2 ≤ n) :
    ∃ (G : FinHypergraph (Fin (4 * n * n + 2))) (c : Fin (4 * n * n + 2) → Bool),
      G.IsIntersecting ∧
      G.rank ≤ 12 * n + 1 ∧
      ∀ S : Finset (Fin (4 * n * n + 2)), IsMonochromatic c S → G.IsHittingSet S →
        n * (n - n / 2 + 1) ≤ S.card := by
  classical
  obtain ⟨H, z, _, hmin, hCH⟩ := corollary_partial_functions n hn
  obtain ⟨G₀, c₀, hint, hrank, hhit⟩ := intersectingHypergraph_of_partialFun H z
  have hcard : Fintype.card ((Fin (2 * (n * n)) × Bool) ⊕ Bool) = 4 * n * n + 2 := by
    simp; ring
  let e : ((Fin (2 * (n * n)) × Bool) ⊕ Bool) ≃ Fin (4 * n * n + 2) :=
    Fintype.equivFinOfCardEq hcard
  let G : FinHypergraph (Fin (4 * n * n + 2)) := ⟨G₀.edges.image fun f => f.map e.toEmbedding⟩
  let c : Fin (4 * n * n + 2) → Bool := c₀ ∘ e.symm
  refine ⟨G, c, ?_, ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂
    obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp he₂
    obtain ⟨v, hv₁, hv₂⟩ := hint f₁ hf₁ f₂ hf₂
    exact ⟨e v, Finset.mem_map.mpr ⟨v, hv₁, rfl⟩, Finset.mem_map.mpr ⟨v, hv₂, rfl⟩⟩
  · refine (Finset.sup_le fun f hf => ?_).trans (hrank.trans (by omega))
    obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_image.mp hf
    rw [Finset.card_map]
    exact Finset.le_sup (f := Finset.card) hf₀
  · intro S ⟨b, hb⟩ hS
    let S₀ := S.map e.symm.toEmbedding
    have hmono₀ : IsMonochromatic c₀ S₀ := ⟨b, fun v hv => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
      exact hb w hw⟩
    have hhit₀ : G₀.IsHittingSet S₀ := by
      intro f hf
      obtain ⟨w, hwS, hwf⟩ := hS (f.map e.toEmbedding) (Finset.mem_image.mpr ⟨f, hf, rfl⟩)
      obtain ⟨v, hvf, rfl⟩ := Finset.mem_map.mp hwf
      exact ⟨v, Finset.mem_map.mpr ⟨e v, hwS, by simp⟩, hvf⟩
    have hle := hmin.trans (hhit S₀ hmono₀ hhit₀)
    simpa [S₀] using hle

end IntersectingHypergraphs

/-! ### Appendix A: Matching quadratic upper bounds (Claims A.1 and A.2) -/

section MatchingUpperBounds

/-- **Claim A.1 (`claim:partial-functions-separation-optimality`, `appendix.tex:6-65`)**:
For any partial Boolean function `f : {0,1}^m → {0,1,*}` and any `x ∈ f⁻¹(*)`,
`min(C_{0̄}(f, x), C_{1̄}(f, x)) ≤ C(f)²`. -/
theorem claim_partial_functions_optimality {m : ℕ} (f : PartialBoolFun m) (x : BitString m)
    (hx : f x = none) :
    min (notZeroCertComplexityAt f x) (notOneCertComplexityAt f x) ≤
      partialCertComplexity f ^ 2 := by
  classical
  set k := partialCertComplexity f
  let C0 : Finset (PartialAssignment m) :=
    (Finset.univ.filter fun y : BitString m => f y = some false).image fun y =>
      if h : f y = some false then (exists_partialCert_of_eq h).choose else ofBitString y
  let C1 : Finset (PartialAssignment m) :=
    (Finset.univ.filter fun y : BitString m => f y = some true).image fun y =>
      if h : f y = some true then (exists_partialCert_of_eq h).choose else ofBitString y
  have hC0 : ∀ ρ ∈ C0, PartialForces f ρ false ∧ size ρ ≤ k := by
    intro ρ hρ
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hρ
    have hfy : f y = some false := (Finset.mem_filter.mp hy).2
    simp only [hfy, ↓reduceDIte]
    have hsp := (exists_partialCert_of_eq hfy).choose_spec
    exact ⟨hsp.2.1, hsp.2.2.trans (partialCertComplexityAt_false_le hfy)⟩
  have hC1 : ∀ σ ∈ C1, PartialForces f σ true ∧ size σ ≤ k := by
    intro σ hσ
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hσ
    have hfy : f y = some true := (Finset.mem_filter.mp hy).2
    simp only [hfy, ↓reduceDIte]
    have hsp := (exists_partialCert_of_eq hfy).choose_spec
    exact ⟨hsp.2.1, hsp.2.2.trans (partialCertComplexityAt_true_le hfy)⟩
  -- Disagreement set `D_x(ρ) = {i ∈ support ρ | ρ i ≠ some (x i)}`.
  let D (ρ : PartialAssignment m) : Finset (Fin m) :=
    (support ρ).filter fun i => ρ i ≠ some (x i)
  have hD_ne : ∀ ρ, (PartialForces f ρ false ∨ PartialForces f ρ true) → (D ρ).Nonempty := by
    intro ρ hF
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hemp
    have hAx : Agrees ρ x := fun i b hb => by
      have hi : i ∈ support ρ := mem_support.mpr (by simp [hb])
      have hnot := hemp i
      simp only [D, Finset.mem_filter, hi, true_and, ne_eq, not_not] at hnot
      rw [hb] at hnot
      exact (Option.some.inj hnot).symm
    rcases hF with h0 | h1
    · have := h0 x hAx; rw [hx] at this; cases this
    · have := h1 x hAx; rw [hx] at this; cases this
  have hC0_hit : ∀ T : Finset (Fin m), (∀ ρ ∈ C0, (T ∩ D ρ).Nonempty) →
      notZeroCertComplexityAt f x ≤ T.card := by
    intro T hhit
    have hF : PartialForcesNot f (restrict x T) false := by
      intro y hy hfy
      let ρ := (exists_partialCert_of_eq hfy).choose
      have hsp := (exists_partialCert_of_eq hfy).choose_spec
      have hρC0 : ρ ∈ C0 := Finset.mem_image.mpr
        ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hfy⟩, by simp [hfy, ρ]⟩
      obtain ⟨i, hi⟩ := hhit ρ hρC0
      rw [Finset.mem_inter] at hi
      have hiD := Finset.mem_filter.mp hi.2
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (mem_support.mp hiD.1)
      have hyb : y i = b := hsp.1 i b hb
      have hyx : y i = x i := agrees_restrict_iff.mp hy i hi.1
      rw [hb] at hiD
      exact hiD.2 (congrArg some (hyb.symm.trans hyx))
    simpa [size, support_restrict] using
      notZeroCertComplexityAt_le (agrees_restrict_iff.mpr fun _ _ => rfl) hF
  have hC1_hit : ∀ T : Finset (Fin m), (∀ σ ∈ C1, (T ∩ D σ).Nonempty) →
      notOneCertComplexityAt f x ≤ T.card := by
    intro T hhit
    have hF : PartialForcesNot f (restrict x T) true := by
      intro y hy hfy
      let σ := (exists_partialCert_of_eq hfy).choose
      have hsp := (exists_partialCert_of_eq hfy).choose_spec
      have hσC1 : σ ∈ C1 := Finset.mem_image.mpr
        ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hfy⟩, by simp [hfy, σ]⟩
      obtain ⟨i, hi⟩ := hhit σ hσC1
      rw [Finset.mem_inter] at hi
      have hiD := Finset.mem_filter.mp hi.2
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (mem_support.mp hiD.1)
      have hyb : y i = b := hsp.1 i b hb
      have hyx : y i = x i := agrees_restrict_iff.mp hy i hi.1
      rw [hb] at hiD
      exact hiD.2 (congrArg some (hyb.symm.trans hyx))
    simpa [size, support_restrict] using
      notOneCertComplexityAt_le (agrees_restrict_iff.mpr fun _ _ => rfl) hF
  -- Maximal subfamily `M ⊆ C0` with pairwise disjoint disagreement sets `D ρ`.
  let matchings : Finset (Finset (PartialAssignment m)) :=
    C0.powerset.filter fun M => (M : Set (PartialAssignment m)).PairwiseDisjoint D
  have hne : matchings.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image matchings Finset.card hne
  have hMsub : M ⊆ C0 := Finset.mem_powerset.mp (Finset.mem_filter.mp hMmem).1
  have hMdisj : (M : Set (PartialAssignment m)).PairwiseDisjoint D :=
    (Finset.mem_filter.mp hMmem).2
  rcases le_or_gt M.card k with hMk | hMk
  · -- Case 1: `|M| ≤ k`. Then `⋃_{ρ ∈ M} D ρ` hits every `D ρ'` (`ρ' ∈ C0`) and has size `≤ k²`.
    let U := M.biUnion D
    have hhit : ∀ ρ ∈ C0, (U ∩ D ρ).Nonempty := by
      intro ρ hρ
      by_cases hρM : ρ ∈ M
      · obtain ⟨i, hi⟩ := hD_ne ρ (Or.inl (hC0 ρ hρ).1)
        exact ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨ρ, hρM, hi⟩, hi⟩⟩
      · by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hdisj : Disjoint U (D ρ) := Finset.disjoint_iff_inter_eq_empty.mpr hemp
        have hins : insert ρ M ∈ matchings := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.insert_subset hρ hMsub, ?_⟩
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | haM <;>
            rcases Finset.mem_insert.mp hb with rfl | hbM
          · exact absurd rfl hab
          · exact (hdisj.mono_left (Finset.subset_biUnion_of_mem D hbM)).symm
          · exact hdisj.mono_left (Finset.subset_biUnion_of_mem D haM)
          · exact hMdisj haM hbM hab
        have hle := hMmax (insert ρ M) hins
        rw [Finset.card_insert_of_notMem hρM] at hle
        omega
    have hUcard : U.card ≤ k ^ 2 := by
      calc U.card
          ≤ ∑ ρ ∈ M, (D ρ).card := Finset.card_biUnion_le
        _ ≤ ∑ _ρ ∈ M, k := Finset.sum_le_sum fun ρ hρ =>
            (Finset.card_filter_le _ _).trans (hC0 ρ (hMsub hρ)).2
        _ = M.card * k := by simp
        _ ≤ k * k := Nat.mul_le_mul_right k hMk
        _ = k ^ 2 := (sq k).symm
    exact (min_le_left _ _).trans ((hC0_hit U hhit).trans hUcard)
  · -- Case 2: `|M| ≥ k + 1`. Pick `M' ⊆ M` of size `k + 1` and
    -- take `T = ⋃_{ρ ∈ M'} (supp ρ \ D ρ)`.
    obtain ⟨M', hM'sub, hM'card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hMk)
    have hk_pos : 1 ≤ k := by
      have hM'ne : M'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨ρ, hρ⟩ := hM'ne
      have h1 : 1 ≤ (D ρ).card :=
        Finset.card_pos.mpr (hD_ne ρ (Or.inl (hC0 ρ (hMsub (hM'sub hρ))).1))
      have h2 : (D ρ).card ≤ size ρ := Finset.card_filter_le _ _
      have h3 := (hC0 ρ (hMsub (hM'sub hρ))).2
      omega
    let T : Finset (Fin m) := M'.biUnion fun ρ => support ρ \ D ρ
    have hTcard : T.card ≤ k ^ 2 := by
      calc T.card
          ≤ ∑ ρ ∈ M', (support ρ \ D ρ).card := Finset.card_biUnion_le
        _ ≤ ∑ _ρ ∈ M', (k - 1) := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            have hDsub : D ρ ⊆ support ρ := Finset.filter_subset _ _
            have hDpos : 1 ≤ (D ρ).card :=
              Finset.card_pos.mpr (hD_ne ρ (Or.inl (hC0 ρ (hMsub (hM'sub hρ))).1))
            have hsz := (hC0 ρ (hMsub (hM'sub hρ))).2
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hDsub]
            change size ρ - (D ρ).card ≤ k - 1
            omega
        _ = (k + 1) * (k - 1) := by simp [hM'card]
        _ ≤ k ^ 2 := by
            obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            have heq : (k + 1) * (k - 1) + 1 = k * k := by rw [ht]; simp; ring
            calc (k + 1) * (k - 1) ≤ (k + 1) * (k - 1) + 1 := Nat.le_succ _
              _ = k * k := heq
              _ = k ^ 2 := (sq k).symm
    have hhit : ∀ σ ∈ C1, (T ∩ D σ).Nonempty := by
      intro σ hσ
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hTdisj : Disjoint T (D σ) := Finset.disjoint_iff_inter_eq_empty.mpr hemp
      -- Every `ρ ∈ M'` must disagree with `σ` at some coordinate in `D ρ ∩ support σ`.
      have hmeet : ∀ ρ ∈ M', (D ρ ∩ support σ).Nonempty := by
        intro ρ hρ
        have hFρ := (hC0 ρ (hMsub (hM'sub hρ))).1
        have hFσ := (hC1 σ hσ).1
        -- `ρ` and `σ` cannot be consistent.
        have hdis : ∃ i : Fin m, ∃ b₁ b₂ : Bool, ρ i = some b₁ ∧ σ i = some b₂ ∧ b₁ ≠ b₂ := by
          by_contra hcons
          push Not at hcons
          let y : BitString m := fun i =>
            match ρ i, σ i with
            | some b, _ => b
            | none, some b => b
            | none, none => false
          have hAρ : Agrees ρ y := fun i b hb => by simp [y, hb]
          have hAσ : Agrees σ y := fun i b hb => by
            cases hρi : ρ i with
            | none => simp [y, hρi, hb]
            | some b₁ => simp [y, hρi, hcons i b₁ b hρi hb]
          have h0 := hFρ y hAρ
          have h1 := hFσ y hAσ
          rw [h0] at h1
          cases h1
        obtain ⟨i, b₁, b₂, hρi, hσi, hne⟩ := hdis
        have hiρ : i ∈ support ρ := mem_support.mpr (by simp [hρi])
        have hiσ : i ∈ support σ := mem_support.mpr (by simp [hσi])
        by_cases hiD : i ∈ D ρ
        · exact ⟨i, Finset.mem_inter.mpr ⟨hiD, hiσ⟩⟩
        · -- `i ∈ support ρ \ D ρ ⊆ T`, so `ρ i = some (x i)`, hence `σ i ≠ some (x i)`,
          -- so `i ∈ T ∩ D σ`, contradicting `hTdisj`!
          have hiT : i ∈ T := Finset.mem_biUnion.mpr ⟨ρ, hρ, Finset.mem_sdiff.mpr ⟨hiρ, hiD⟩⟩
          have hρx : ρ i = some (x i) := by
            simp only [D, Finset.mem_filter, hiρ, true_and, ne_eq, not_not] at hiD
            exact hiD
          have hiDσ : i ∈ D σ := Finset.mem_filter.mpr ⟨hiσ, fun hσx => by
            rw [hρi] at hρx
            rw [hσi] at hσx
            exact hne ((Option.some.inj hρx).trans (Option.some.inj hσx).symm)⟩
          exact absurd hiDσ (Finset.disjoint_left.mp hTdisj hiT)
      have hM'disj :
          (M' : Set (PartialAssignment m)).PairwiseDisjoint (fun ρ => D ρ ∩ support σ) :=
        fun a ha b hb hab =>
          (hMdisj (hM'sub ha) (hM'sub hb) hab).mono
            Finset.inter_subset_left Finset.inter_subset_left
      have hcard_ge : k + 1 ≤ size σ := by
        calc k + 1
            = ∑ _ρ ∈ M', 1 := by simp [hM'card]
          _ ≤ ∑ ρ ∈ M', (D ρ ∩ support σ).card :=
              Finset.sum_le_sum fun ρ hρ => Finset.card_pos.mpr (hmeet ρ hρ)
          _ = (M'.biUnion fun ρ => D ρ ∩ support σ).card := (Finset.card_biUnion hM'disj).symm
          _ ≤ (support σ).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ =>
              Finset.inter_subset_right)
      have hσle := (hC1 σ hσ).2
      omega
    exact (min_le_right _ _).trans ((hC1_hit T hhit).trans hTcard)

/-- **Claim A.2 (`claim:intersecting-hypergraphs-separation-optimality`, `appendix.tex:67-101`)**:
For any intersecting finite hypergraph `G = (V, E)` and any 2-coloring `c : V → Bool`, there
exists a `c`-monochromatic hitting set of size at most `r(G)²`. -/
theorem claim_intersecting_hypergraphs_optimality {V : Type*}
    (G : FinHypergraph V) (hG : G.IsIntersecting) (c : V → Bool) :
    ∃ S : Finset V, IsMonochromatic c S ∧ G.IsHittingSet S ∧ S.card ≤ G.rank ^ 2 := by
  classical
  set r := G.rank
  -- If any edge is monochromatic, it is already a monochromatic hitting set of size `≤ r ≤ r²`.
  by_cases hmono : ∃ e ∈ G.edges, IsMonochromatic c e
  · obtain ⟨e, he, hme⟩ := hmono
    refine ⟨e, hme, fun f hf => hG e he f hf, ?_⟩
    have her : e.card ≤ r := Finset.le_sup (f := Finset.card) he
    have hrr : r ≤ r ^ 2 := by rw [sq]; exact Nat.le_mul_self r
    exact her.trans hrr
  · push Not at hmono
    -- Every edge has at least one `false`-vertex and at least one `true`-vertex.
    let A (e : Finset V) : Finset V := e.filter fun v => c v = false
    let B (e : Finset V) : Finset V := e.filter fun v => c v = true
    have hA_ne : ∀ e ∈ G.edges, (A e).Nonempty := by
      intro e he
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hemp
      refine hmono e he ⟨true, fun v hv => ?_⟩
      cases hcv : c v
      · exact absurd (Finset.mem_filter.mpr ⟨hv, hcv⟩) (hemp v)
      · rfl
    have hB_ne : ∀ e ∈ G.edges, (B e).Nonempty := by
      intro e he
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hemp
      refine hmono e he ⟨false, fun v hv => ?_⟩
      cases hcv : c v
      · rfl
      · exact absurd (Finset.mem_filter.mpr ⟨hv, hcv⟩) (hemp v)
    have hAB_card : ∀ e ∈ G.edges, (A e).card + (B e).card = e.card := by
      intro e _
      have hdisj : Disjoint (A e) (B e) := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by
        rw [h1] at h2; cases h2
      have hunion : A e ∪ B e = e := by
        ext v
        simp only [A, B, Finset.mem_union, Finset.mem_filter]
        cases c v <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    -- Maximal subfamily `M ⊆ G.edges` whose `A`-parts are pairwise disjoint.
    let matchings : Finset (Finset (Finset V)) :=
      G.edges.powerset.filter fun M => (M : Set (Finset V)).PairwiseDisjoint A
    have hne : matchings.Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
    obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image matchings Finset.card hne
    have hMsub : M ⊆ G.edges := Finset.mem_powerset.mp (Finset.mem_filter.mp hMmem).1
    have hMdisj : (M : Set (Finset V)).PairwiseDisjoint A := (Finset.mem_filter.mp hMmem).2
    rcases le_or_gt M.card r with hMr | hMr
    · -- Case 1: `|M| ≤ r`. Take `U₀ = ⋃_{e ∈ M} A e`.
      let U₀ := M.biUnion A
      refine ⟨U₀, ⟨false, fun v hv => ?_⟩, ?_, ?_⟩
      · obtain ⟨e, _, hve⟩ := Finset.mem_biUnion.mp hv
        exact (Finset.mem_filter.mp hve).2
      · intro f hf
        by_cases hfM : f ∈ M
        · obtain ⟨v, hv⟩ := hA_ne f hf
          exact ⟨v, Finset.mem_biUnion.mpr ⟨f, hfM, hv⟩, (Finset.mem_filter.mp hv).1⟩
        · by_contra hno
          push Not at hno
          have hdisj : Disjoint U₀ (A f) := by
            rw [Finset.disjoint_left]
            intro v hvU hvAf
            exact hno v hvU (Finset.mem_filter.mp hvAf).1
          have hins : insert f M ∈ matchings := by
            rw [Finset.mem_filter, Finset.mem_powerset]
            refine ⟨Finset.insert_subset hf hMsub, ?_⟩
            intro e₁ he₁ e₂ he₂ hne'
            rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
              rcases Finset.mem_insert.mp he₂ with rfl | h2
            · exact absurd rfl hne'
            · exact (hdisj.mono_left (Finset.subset_biUnion_of_mem A h2)).symm
            · exact hdisj.mono_left (Finset.subset_biUnion_of_mem A h1)
            · exact hMdisj h1 h2 hne'
          have hle := hMmax (insert f M) hins
          rw [Finset.card_insert_of_notMem hfM] at hle
          omega
      · calc U₀.card
            ≤ ∑ e ∈ M, (A e).card := Finset.card_biUnion_le
          _ ≤ ∑ _e ∈ M, r := Finset.sum_le_sum fun e he =>
              (Finset.card_filter_le _ _).trans (Finset.le_sup (f := Finset.card) (hMsub he))
          _ = M.card * r := by simp
          _ ≤ r * r := Nat.mul_le_mul_right r hMr
          _ = r ^ 2 := (sq r).symm
    · -- Case 2: `|M| ≥ r + 1`. Pick `M' ⊆ M` of size `r + 1` and take `U₁ = ⋃_{e ∈ M'} B e`.
      obtain ⟨M', hM'sub, hM'card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hMr)
      have hr_pos : 1 ≤ r := by
        obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < M'.card by omega)
        have h1 : 1 ≤ (A e).card := Finset.card_pos.mpr (hA_ne e (hMsub (hM'sub he)))
        have h2 : (A e).card ≤ e.card := Finset.card_filter_le _ _
        have h3 : e.card ≤ r := Finset.le_sup (f := Finset.card) (hMsub (hM'sub he))
        omega
      let U₁ := M'.biUnion B
      refine ⟨U₁, ⟨true, fun v hv => ?_⟩, ?_, ?_⟩
      · obtain ⟨e, _, hve⟩ := Finset.mem_biUnion.mp hv
        exact (Finset.mem_filter.mp hve).2
      · intro f hf
        by_contra hno
        push Not at hno
        have hmeet : ∀ e ∈ M', (A e ∩ f).Nonempty := by
          intro e he
          obtain ⟨v, hve, hvf⟩ := hG e (hMsub (hM'sub he)) f hf
          cases hcv : c v
          · exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hve, hcv⟩, hvf⟩⟩
          · have hvU : v ∈ U₁ := Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨hve, hcv⟩⟩
            exact absurd hvf (hno v hvU)
        have hM'disj : (M' : Set (Finset V)).PairwiseDisjoint (fun e => A e ∩ f) :=
          fun e₁ h1 e₂ h2 hne' =>
            (hMdisj (hM'sub h1) (hM'sub h2) hne').mono Finset.inter_subset_left
              Finset.inter_subset_left
        have hcard_ge : r + 1 ≤ f.card := by
          calc r + 1
              = ∑ _e ∈ M', 1 := by simp [hM'card]
            _ ≤ ∑ e ∈ M', (A e ∩ f).card :=
                Finset.sum_le_sum fun e he => Finset.card_pos.mpr (hmeet e he)
            _ = (M'.biUnion fun e => A e ∩ f).card := (Finset.card_biUnion hM'disj).symm
            _ ≤ f.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ =>
                Finset.inter_subset_right)
        have hfr : f.card ≤ r := Finset.le_sup (f := Finset.card) hf
        omega
      · calc U₁.card
            ≤ ∑ e ∈ M', (B e).card := Finset.card_biUnion_le
          _ ≤ ∑ _e ∈ M', (r - 1) := by
              refine Finset.sum_le_sum fun e he => ?_
              have hApos : 1 ≤ (A e).card := Finset.card_pos.mpr (hA_ne e (hMsub (hM'sub he)))
              have hsum := hAB_card e (hMsub (hM'sub he))
              have her : e.card ≤ r := Finset.le_sup (f := Finset.card) (hMsub (hM'sub he))
              omega
          _ = (r + 1) * (r - 1) := by simp [hM'card]
          _ ≤ r ^ 2 := by
              obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
              have heq : (r + 1) * (r - 1) + 1 = r * r := by rw [ht]; simp; ring
              calc (r + 1) * (r - 1) ≤ (r + 1) * (r - 1) + 1 := Nat.le_succ _
                _ = r * r := heq
                _ = r ^ 2 := (sq r).symm

end MatchingUpperBounds

end Papers.arxiv_2608_02533
