module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Bašić, "On uniquely colorable
   Cayley graphs", arXiv:2609.03184 (v1), https://arxiv.org/abs/2609.03184. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03184.IndependenceNumber
import Mathlib.Data.Nat.Nth

/-!
# Unique 3-Colorability, Clique Number 2, and Infinite Circulant Counterexamples

Formalizes Theorem 3.4 (`\label{thm:infinite-counterexamples}`) of Milan Bašić, *"On uniquely
colorable Cayley graphs"*, `arXiv:2609.03184v1` (`arXiv:2609.03184`), under standard Lean axioms:

1. **Unique `3`-colorability of `G_p` (`isUniquelyKColorable_gpGraph`,
   `isUniquelyColorable_gpGraph`)**: for every prime `p ≥ 5`, `gpGraph p` has chromatic number `3`
   and every proper `3`-coloring has color classes `{C_0, C_1, C_2}` (`colorClasses_gpGraph_eq`),
   proved from `gpGraph_indep_card_le_four_mul` and `gpGraph_indep_card_eq_four_mul_iff`.
2. **Clique number `ω(G_p) = 2` (`cliqueNum_gpGraph`)**: computed via
   `SimpleGraph.cliqueNum_icgGraph_pair_of_not_dvd` on `{2, p}` since `(12p / 2).minFac = 2` and
   `(12p / p).minFac = 12.minFac = 2`, hence `χ(G_p) ≠ ω(G_p)`.
3. **Infinite pairwise non-isomorphic circulant family
   (`infinite_uniquelyColorable_circulant_chromaticNumber_ne_cliqueNum`)**: resolves Problem 3.6
   of Klotz and Sander (2017) negatively by indexing `{G_p | p prime, p ≥ 5}` via `Nat.nth` on
   strictly increasing orders `12 * p_k`, together with the concrete `p = 5` (`ZMod 60`) witness
   `gpGraph_five_summary`.

## Main declarations

* `Papers.«arxiv-2609.03184».isUniquelyKColorable_gpGraph`
* `Papers.«arxiv-2609.03184».isUniquelyColorable_gpGraph`
* `Papers.«arxiv-2609.03184».colorClasses_gpGraph_eq`
* `Papers.«arxiv-2609.03184».cliqueNum_gpGraph`
* `Papers.«arxiv-2609.03184».chromaticNumber_ne_cliqueNum_gpGraph`
* `Papers.«arxiv-2609.03184».gpGraph_uniquelyThreeColorable_and_cliqueNum_eq_two`
* `Papers.«arxiv-2609.03184».infinite_primes_ge_five`
* `Papers.«arxiv-2609.03184».infinite_uniquelyColorable_circulant_chromaticNumber_ne_cliqueNum`
* `Papers.«arxiv-2609.03184».infinite_uniquelyThreeColorable_circulant_cliqueNum_two`
* `Papers.«arxiv-2609.03184».gpGraph_five_summary`

## Source correspondence

Corresponds to `DML-Template.tex:415-432` (Theorem 3.4,
`\label{thm:infinite-counterexamples}`) of `arXiv:2609.03184v1`.

## Formalization notes

None for Theorem 3.4 (all steps hold verbatim under `p.Prime` and `5 ≤ p`; see
`Papers/arxiv-2609.03184/README.md` under `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2609_03184

open scoped Pointwise
open SimpleGraph

/-! ### 1. Unique `3`-Colorability and Clique Number of `G_p` -/

/-- For every prime `p ≥ 5`, `gpGraph p` is uniquely `3`-colorable. -/
theorem isUniquelyKColorable_gpGraph {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gpGraph p).IsUniquelyKColorable 3 :=
  SimpleGraph.isUniquelyKColorable_of_indep_card_le (k := 3) (m := 4 * p) (by omega)
    (by rw [ZMod.card]; ring) ⟨gpPrincipalColoring hp hp5⟩
    (fun _ hs ↦ gpGraph_indep_card_le_four_mul hp hp5 hs) (principalClass p)
    fun _ hs hcard ↦ gpGraph_indep_mem_range_principalClass hp hp5 hs hcard

/-- For every prime `p ≥ 5`, `gpGraph p` is uniquely colorable. -/
theorem isUniquelyColorable_gpGraph {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gpGraph p).IsUniquelyColorable :=
  (isUniquelyKColorable_gpGraph hp hp5).isUniquelyColorable

/-- Every proper `3`-coloring of `gpGraph p` (`p ≥ 5` prime) has color classes
`Set.range (principalClass p)`. -/
theorem colorClasses_gpGraph_eq {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p)
    (C : (gpGraph p).Coloring (Fin 3)) :
    C.colorClasses = Set.range (principalClass p) := by
  rw [(isUniquelyKColorable_gpGraph hp hp5).colorClasses_eq C (gpPrincipalColoring hp hp5),
    colorClasses_gpPrincipalColoring hp hp5]

/-- For every prime `p ≥ 5`, the clique number of `gpGraph p` is `2`. -/
theorem cliqueNum_gpGraph {p : ℕ} [NeZero (12 * p)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gpGraph p).cliqueNum = 2 := by
  have hd2_dvd : 2 ∣ 12 * p := ⟨6 * p, by ring⟩
  have hdp_dvd : p ∣ 12 * p := ⟨12, by ring⟩
  have hd2_lt : 2 < 12 * p := by omega
  have hdp_lt : p < 12 * p := by omega
  have hnot_2p : ¬ 2 ∣ p := by
    intro h2p
    have h2eq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
    omega
  have hnot_p2 : ¬ p ∣ 2 := fun hp2 ↦ by
    have hle := Nat.le_of_dvd (by decide) hp2
    omega
  have hm1 : (12 * p / 2).minFac = 2 := by
    have hdiv : 12 * p / 2 = 2 * (3 * p) := by
      have : 12 * p = 2 * (6 * p) := by ring
      rw [this, Nat.mul_div_right _ (by decide)]
      ring
    rw [hdiv]
    exact le_antisymm (Nat.minFac_le_of_dvd (by decide) ⟨3 * p, rfl⟩)
      (Nat.minFac_prime (by omega)).two_le
  have hm2 : (12 * p / p).minFac = 2 := by
    have hdiv : 12 * p / p = 12 := Nat.mul_div_left 12 hp.pos
    rw [hdiv]
    decide
  rw [gpGraph_def, SimpleGraph.cliqueNum_icgGraph_pair_of_not_dvd hd2_dvd hd2_lt hdp_dvd hdp_lt
    hnot_2p hnot_p2, hm1, hm2, max_self]

/-- For every prime `p ≥ 5`, `χ(G_p) ≠ ω(G_p)` (`3 ≠ 2`). -/
theorem chromaticNumber_ne_cliqueNum_gpGraph {p : ℕ} [NeZero (12 * p)] (hp : p.Prime)
    (hp5 : 5 ≤ p) :
    (gpGraph p).chromaticNumber ≠ ((gpGraph p).cliqueNum : ℕ∞) := by
  rw [chromaticNumber_gpGraph hp hp5, cliqueNum_gpGraph hp hp5]
  decide

/-- Combined structural property for each prime `p ≥ 5`: `gpGraph p` is uniquely `3`-colorable
with clique number `2` and `χ(gpGraph p) ≠ ω(gpGraph p)`. -/
theorem gpGraph_uniquelyThreeColorable_and_cliqueNum_eq_two {p : ℕ} [NeZero (12 * p)]
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gpGraph p).IsUniquelyKColorable 3 ∧ (gpGraph p).cliqueNum = 2 ∧
      (gpGraph p).chromaticNumber ≠ ((gpGraph p).cliqueNum : ℕ∞) :=
  ⟨isUniquelyKColorable_gpGraph hp hp5, cliqueNum_gpGraph hp hp5,
    chromaticNumber_ne_cliqueNum_gpGraph hp hp5⟩

/-! ### 2. Infinite Circulant Family and `p = 5` Witness -/

/-- There are infinitely many primes `p ≥ 5`. -/
theorem infinite_primes_ge_five : {p : ℕ | p.Prime ∧ 5 ≤ p}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes (max n 5 + 1)
  exact ⟨p, ⟨hp, by omega⟩, by omega⟩

private theorem gpGraph_circulant_symm {p : ℕ} [NeZero (12 * p)] (hp5 : 5 ≤ p) :
    let s : Set (ZMod (12 * p)) := {z : ZMod (12 * p) | Nat.gcd z.val (12 * p) ∈ ({2, p} : Set ℕ)}
    (0 : ZMod (12 * p)) ∉ s ∧ -s = s := by
  intro s
  have hgcd_neg : ∀ z : ZMod (12 * p), Nat.gcd (-z).val (12 * p) = Nat.gcd z.val (12 * p) :=
    fun z ↦ by
      by_cases hz : z = 0
      · simp [hz]
      · rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
        have hz_lt : z.val < 12 * p := ZMod.val_lt z
        have hd1 : Nat.gcd (12 * p - z.val) (12 * p) ∣ z.val := by
          have hdsub := Nat.dvd_sub (Nat.gcd_dvd_right (12 * p - z.val) (12 * p))
            (Nat.gcd_dvd_left (12 * p - z.val) (12 * p))
          rwa [show 12 * p - (12 * p - z.val) = z.val by omega] at hdsub
        exact Nat.dvd_antisymm (Nat.dvd_gcd hd1 (Nat.gcd_dvd_right _ _))
          (Nat.dvd_gcd (Nat.dvd_sub (Nat.gcd_dvd_right z.val (12 * p))
            (Nat.gcd_dvd_left z.val (12 * p))) (Nat.gcd_dvd_right _ _))
  refine ⟨fun h0 ↦ ?_, Set.ext fun z ↦ ?_⟩
  · have hmem : Nat.gcd (0 : ZMod (12 * p)).val (12 * p) ∈ ({2, p} : Set ℕ) := h0
    rw [ZMod.val_zero, Nat.gcd_zero_left] at hmem
    rcases (Set.mem_insert_iff.mp hmem) with h2 | hp_eq
    · omega
    · rw [Set.mem_singleton_iff] at hp_eq; omega
  · simp only [Set.mem_neg, Set.mem_ofPred_eq, s, hgcd_neg]

/-- Negative resolution of Klotz–Sander (2017) Problem 3.6: there exists an infinite family of
pairwise non-isomorphic finite loopless symmetric circulant graphs
`SimpleGraph.circulantGraph (s k)` on `ZMod (n k)` that are uniquely colorable with `χ ≠ ω`. -/
theorem infinite_uniquelyColorable_circulant_chromaticNumber_ne_cliqueNum :
    ∃ (n : ℕ → ℕ) (s : ∀ k, Set (ZMod (n k))),
      StrictMono n ∧ (∀ k, 0 < n k) ∧
      (∀ k, (0 : ZMod (n k)) ∉ s k ∧ -s k = s k) ∧
      (∀ k, (SimpleGraph.circulantGraph (s k)).IsUniquelyColorable) ∧
      (∀ k, (SimpleGraph.circulantGraph (s k)).chromaticNumber ≠
        ((SimpleGraph.circulantGraph (s k)).cliqueNum : ℕ∞)) ∧
      (∀ {j k}, j ≠ k →
        IsEmpty (SimpleGraph.circulantGraph (s j) ≃g SimpleGraph.circulantGraph (s k))) := by
  let P : ℕ → Prop := fun q ↦ q.Prime ∧ 5 ≤ q
  have hP_inf : {q : ℕ | P q}.Infinite := infinite_primes_ge_five
  let p : ℕ → ℕ := Nat.nth P
  have hp_mem : ∀ k, P (p k) := fun k ↦ Nat.nth_mem_of_infinite hP_inf k
  have hp_strict : StrictMono p := Nat.nth_strictMono hP_inf
  have hn_pos : ∀ k, 0 < 12 * p k := fun k ↦ Nat.mul_pos (by decide) (hp_mem k).1.pos
  have : ∀ k, NeZero (12 * p k) := fun k ↦ ⟨(hn_pos k).ne'⟩
  refine ⟨fun k ↦ 12 * p k,
    fun k ↦ {z : ZMod (12 * p k) | Nat.gcd z.val (12 * p k) ∈ ({2, p k} : Set ℕ)},
    fun j k hjk ↦ Nat.mul_lt_mul_of_pos_left (hp_strict hjk) (by decide), hn_pos,
    fun k ↦ gpGraph_circulant_symm (hp_mem k).2, ?_, ?_, ?_⟩
  · intro k
    rw [← gpGraph_eq_circulantGraph (p k)]
    exact isUniquelyColorable_gpGraph (hp_mem k).1 (hp_mem k).2
  · intro k
    rw [← gpGraph_eq_circulantGraph (p k)]
    exact chromaticNumber_ne_cliqueNum_gpGraph (hp_mem k).1 (hp_mem k).2
  · intro j k hjk
    refine ⟨fun e ↦ ?_⟩
    have hcard : Fintype.card (ZMod (12 * p j)) = Fintype.card (ZMod (12 * p k)) :=
      Fintype.card_congr e.toEquiv
    rw [ZMod.card, ZMod.card] at hcard
    exact hjk (hp_strict.injective (by omega))

/-- Strengthened negative resolution of Klotz–Sander Problem 3.6: there exists an infinite family
of pairwise non-isomorphic finite loopless symmetric circulant graphs
`SimpleGraph.circulantGraph (s k)` on `ZMod (n k)` that are uniquely `3`-colorable with
`χ = 3`, `ω = 2`, and `χ ≠ ω`. -/
theorem infinite_uniquelyThreeColorable_circulant_cliqueNum_two :
    ∃ (n : ℕ → ℕ) (s : ∀ k, Set (ZMod (n k))),
      StrictMono n ∧ (∀ k, 0 < n k) ∧
      (∀ k, (0 : ZMod (n k)) ∉ s k ∧ -s k = s k) ∧
      (∀ k, (SimpleGraph.circulantGraph (s k)).IsUniquelyKColorable 3) ∧
      (∀ k, (SimpleGraph.circulantGraph (s k)).chromaticNumber = 3) ∧
      (∀ k, (SimpleGraph.circulantGraph (s k)).cliqueNum = 2) ∧
      (∀ k, (SimpleGraph.circulantGraph (s k)).chromaticNumber ≠
        ((SimpleGraph.circulantGraph (s k)).cliqueNum : ℕ∞)) ∧
      (∀ {j k}, j ≠ k →
        IsEmpty (SimpleGraph.circulantGraph (s j) ≃g SimpleGraph.circulantGraph (s k))) := by
  let P : ℕ → Prop := fun q ↦ q.Prime ∧ 5 ≤ q
  have hP_inf : {q : ℕ | P q}.Infinite := infinite_primes_ge_five
  let p : ℕ → ℕ := Nat.nth P
  have hp_mem : ∀ k, P (p k) := fun k ↦ Nat.nth_mem_of_infinite hP_inf k
  have hp_strict : StrictMono p := Nat.nth_strictMono hP_inf
  have hn_pos : ∀ k, 0 < 12 * p k := fun k ↦ Nat.mul_pos (by decide) (hp_mem k).1.pos
  have : ∀ k, NeZero (12 * p k) := fun k ↦ ⟨(hn_pos k).ne'⟩
  refine ⟨fun k ↦ 12 * p k,
    fun k ↦ {z : ZMod (12 * p k) | Nat.gcd z.val (12 * p k) ∈ ({2, p k} : Set ℕ)},
    fun j k hjk ↦ Nat.mul_lt_mul_of_pos_left (hp_strict hjk) (by decide), hn_pos,
    fun k ↦ gpGraph_circulant_symm (hp_mem k).2, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [← gpGraph_eq_circulantGraph (p k)]
    exact isUniquelyKColorable_gpGraph (hp_mem k).1 (hp_mem k).2
  · intro k
    rw [← gpGraph_eq_circulantGraph (p k)]
    exact chromaticNumber_gpGraph (hp_mem k).1 (hp_mem k).2
  · intro k
    rw [← gpGraph_eq_circulantGraph (p k)]
    exact cliqueNum_gpGraph (hp_mem k).1 (hp_mem k).2
  · intro k
    rw [← gpGraph_eq_circulantGraph (p k)]
    exact chromaticNumber_ne_cliqueNum_gpGraph (hp_mem k).1 (hp_mem k).2
  · intro j k hjk
    refine ⟨fun e ↦ ?_⟩
    have hcard : Fintype.card (ZMod (12 * p j)) = Fintype.card (ZMod (12 * p k)) :=
      Fintype.card_congr e.toEquiv
    rw [ZMod.card, ZMod.card] at hcard
    exact hjk (hp_strict.injective (by omega))

/-- Concrete intended-domain witness on `gpGraph 5` (`ZMod 60`): uniquely `3`-colorable with
`α(G_5) = 20`, `ω(G_5) = 2`, and `χ(G_5) = 3`. -/
theorem gpGraph_five_summary :
    (gpGraph 5).IsUniquelyKColorable 3 ∧ (gpGraph 5).indepNum = 20 ∧
      (gpGraph 5).cliqueNum = 2 ∧ (gpGraph 5).chromaticNumber = 3 := by
  have hp5_prime : Nat.Prime 5 := by decide
  exact ⟨isUniquelyKColorable_gpGraph hp5_prime le_rfl,
    by simpa using gpGraph_indepNum hp5_prime le_rfl,
    cliqueNum_gpGraph hp5_prime le_rfl,
    chromaticNumber_gpGraph hp5_prime le_rfl⟩

end Papers.arxiv_2609_03184
