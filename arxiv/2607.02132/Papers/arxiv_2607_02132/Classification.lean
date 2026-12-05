module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqing Wang, "The universal zero-sum
   invariant and weighted zero-sum for infinite abelian groups II", arXiv:2607.02132 (v1),
   https://arxiv.org/abs/2607.02132v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02132.MinimalSets

import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Papers.arxiv_2607_02132.ElemAbelianThree
import Papers.arxiv_2607_02132.TheoremA
import Papers.arxiv_2607_02132.VAtom

/-!
# Classification of Finite Abelian Groups with Minimal $\mathcal{A}(G)$

Completes Section 3 of Guoqing Wang, *The universal zero-sum invariant and weighted zero-sum for
infinite abelian groups II* (`arXiv:2607.02132v1`), classifying all finite nonzero additive abelian
groups $G$ for which the set $\mathcal{A}(G)$ of minimal zero-sum sequences is a minimal set with
respect to Davenport's constant $\mathrm{D}(G)$:

* For elementary abelian $3$-groups $G \simeq_+ (\mathbb{Z}/3\mathbb{Z})^r$ with $r \ge 1$,
  $\mathcal{A}(G)$ is minimal with respect to $\mathrm{D}(G)$ if and only if $1 \le r \le 4$.
* Combining the $\exp(G) = 3$ classification with the $\exp(G) \neq 3$ classification (`TheoremA`),
  a finite nonzero additive abelian group $G$ has minimal $\mathcal{A}(G)$ if and only if
  $G \simeq_+ (\mathbb{Z}/2\mathbb{Z})^r$ ($r \ge 1$),
  $G \simeq_+ (\mathbb{Z}/3\mathbb{Z})^r$ ($1 \le r \le 4$),
  $G \simeq_+ \mathbb{Z}/4\mathbb{Z}$, or $G \simeq_+ \mathbb{Z}/5\mathbb{Z}$.

All declarations live strictly inside `namespace Papers.arxiv_2607_02132` under standard Lean
axioms.

## Main declarations

* `isMinimalDavenportSet_pi_zmod_three_iff`: for $r \ge 1$,
  $\mathcal{A}((\mathbb{Z}/3\mathbb{Z})^r)$ is minimal with respect to
  $\mathrm{D}((\mathbb{Z}/3\mathbb{Z})^r)$ if and only if $r \le 4$.
* `isMinimalDavenportSet_iff_of_addEquiv_pi_zmod_three`: isomorphism-invariant form for any finite
  additive abelian group $G \simeq_+ (\mathbb{Z}/3\mathbb{Z})^r$ ($r \ge 1$).
* `isMinimalDavenportSet_iff_classification`: complete classification of finite nonzero additive
  abelian groups $G$ for which $\mathcal{A}(G)$ is minimal with respect to $\mathrm{D}(G)$.
* `isMinimalDavenportSet_fin_four_zmod_three`,
  `not_isMinimalDavenportSet_fin_five_zmod_three`,
  `not_isMinimalDavenportSet_zmod_six`: concrete boundary and non-vacuity checks on finite abelian
  groups.

## Source correspondence

`UniversalZeroSumInvariantII.tex` (`arXiv:2607.02132v1`, Section 3):
* First theorem with `\label{theorem in group exp(G)geq 6}` (elementary abelian $3$-groups) —
  `isMinimalDavenportSet_pi_zmod_three_iff`,
  `isMinimalDavenportSet_iff_of_addEquiv_pi_zmod_three`.
* Second theorem with `\label{theorem in group exp(G)geq 6}` (all finite nonzero abelian groups) —
  `isMinimalDavenportSet_iff_classification`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02132

open AddCommGroup

section Classification

private lemma exponent_pi_zmod {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    AddMonoid.exponent (Fin r → ZMod n) = n := by
  rw [AddMonoid.exponent_pi]
  apply Nat.dvd_antisymm
  · refine Finset.lcm_dvd fun _ _ ↦ ?_
    rw [ZMod.exponent]
  · have hmem : (⟨0, hr⟩ : Fin r) ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
    simpa [ZMod.exponent] using Finset.dvd_lcm hmem

private lemma exists_addEquiv_pi_zmod_three_of_exponent_eq_three
    {G : Type*} [AddCommGroup G] [Finite G] [Nontrivial G]
    (hexp : AddMonoid.exponent G = 3) :
    ∃ r : ℕ, 1 ≤ r ∧ Nonempty (G ≃+ (Fin r → ZMod 3)) := by
  let d := invariantFactors G
  have hd_ne : d ≠ [] := mt invariantFactors_eq_nil_iff.mp (not_subsingleton G)
  have hd_chain := isInvariantFactorChain_invariantFactors G
  have hlast : d.getLast hd_ne = AddMonoid.exponent G :=
    getLast_invariantFactors_eq_exponent hd_ne
  obtain ⟨e₀⟩ := nonempty_addEquiv_invariantFactors G
  have hd3 : ∀ i : Fin d.length, d[i] = 3 := fun i ↦ by
    have h1 : 1 < d[i] := hd_chain.one_lt (List.getElem_mem i.2)
    have hdvd : d[i] ∣ 3 := hexp ▸ hlast ▸ hd_chain.dvd_getLast hd_ne (List.getElem_mem i.2)
    exact (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd).resolve_left (by omega)
  let e : G ≃+ (Fin d.length → ZMod 3) :=
    e₀.trans (AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (hd3 i)).toAddEquiv)
  exact ⟨d.length, List.length_pos_iff.mpr hd_ne, ⟨e⟩⟩

/-- For every rank $r \ge 1$, the set $\mathcal{A}((\mathbb{Z}/3\mathbb{Z})^r)$ of minimal zero-sum
sequences is a minimal set representing $\mathrm{D}((\mathbb{Z}/3\mathbb{Z})^r)$ if and only if
$r \le 4$. -/
theorem isMinimalDavenportSet_pi_zmod_three_iff {r : ℕ} (hr : 1 ≤ r) :
    IsMinimalDavenportSet (Fin r → ZMod 3)
      (minimalZeroSumSequences (Fin r → ZMod 3)) ↔ r ≤ 4 := by
  refine ⟨fun hmin ↦ ?_, fun hr4 ↦ isMinimalDavenportSet_pi_zmod_three_of_le_four r hr hr4⟩
  by_contra! hr5
  exact not_isMinimalDavenportSet_pi_zmod_three_of_five_le r (by omega) hmin

/-- For every finite additive abelian group $G \simeq_+ (\mathbb{Z}/3\mathbb{Z})^r$ with $r \ge 1$,
$\mathcal{A}(G)$ is a minimal set representing $\mathrm{D}(G)$ if and only if $r \le 4$. -/
theorem isMinimalDavenportSet_iff_of_addEquiv_pi_zmod_three
    {G : Type*} [AddCommGroup G] [Finite G] {r : ℕ} (hr : 1 ≤ r)
    (e : G ≃+ (Fin r → ZMod 3)) :
    IsMinimalDavenportSet G (minimalZeroSumSequences G) ↔ r ≤ 4 := by
  rw [isMinimalDavenportSet_minimalZeroSumSequences_iff_of_addEquiv e]
  exact isMinimalDavenportSet_pi_zmod_three_iff hr

/-- For every finite nontrivial additive abelian group $G$, the set $\mathcal{A}(G)$ of minimal
zero-sum sequences is a minimal set representing Davenport's constant $\mathrm{D}(G)$ if and only if
$G \simeq_+ (\mathbb{Z}/2\mathbb{Z})^r$ ($r \ge 1$),
$G \simeq_+ (\mathbb{Z}/3\mathbb{Z})^r$ ($1 \le r \le 4$),
$G \simeq_+ \mathbb{Z}/4\mathbb{Z}$, or $G \simeq_+ \mathbb{Z}/5\mathbb{Z}$. -/
theorem isMinimalDavenportSet_iff_classification
    (G : Type*) [AddCommGroup G] [Finite G] [Nontrivial G] :
    IsMinimalDavenportSet G (minimalZeroSumSequences G) ↔
      (∃ r : ℕ, 1 ≤ r ∧ Nonempty (G ≃+ (Fin r → ZMod 2))) ∨
        (∃ r : ℕ, 1 ≤ r ∧ r ≤ 4 ∧ Nonempty (G ≃+ (Fin r → ZMod 3))) ∨
        Nonempty (G ≃+ ZMod 4) ∨
        Nonempty (G ≃+ ZMod 5) := by
  by_cases hexp : AddMonoid.exponent G = 3
  · obtain ⟨r, hr1, ⟨e⟩⟩ := exists_addEquiv_pi_zmod_three_of_exponent_eq_three hexp
    rw [isMinimalDavenportSet_iff_of_addEquiv_pi_zmod_three hr1 e]
    refine ⟨fun hr4 ↦ Or.inr (Or.inl ⟨r, hr1, hr4, ⟨e⟩⟩), ?_⟩
    rintro (⟨s, hs1, ⟨es⟩⟩ | ⟨s, _, hs4, ⟨es⟩⟩ | h4 | h5)
    · have h2 : AddMonoid.exponent G = 2 := by
        rw [AddMonoid.exponent_eq_of_addEquiv es, exponent_pi_zmod hs1 2]
      omega
    · have hcard : 3 ^ r = 3 ^ s := by
        have hc := Nat.card_congr (e.symm.trans es).toEquiv
        simpa [Nat.card_fun, Nat.card_zmod, Nat.card_fin] using hc
      have hrs : r = s := Nat.pow_right_injective (by decide : 2 ≤ 3) hcard
      omega
    · obtain ⟨e4⟩ := h4
      have h4' : AddMonoid.exponent G = 4 := by
        rw [AddMonoid.exponent_eq_of_addEquiv e4, ZMod.exponent]
      omega
    · obtain ⟨e5⟩ := h5
      have h5' : AddMonoid.exponent G = 5 := by
        rw [AddMonoid.exponent_eq_of_addEquiv e5, ZMod.exponent]
      omega
  · rw [isMinimalDavenportSet_iff_of_exponent_ne_three hexp]
    refine ⟨?_, ?_⟩
    · rintro (h4 | h5 | h2)
      · exact Or.inr (Or.inr (Or.inl h4))
      · exact Or.inr (Or.inr (Or.inr h5))
      · exact Or.inl h2
    · rintro (h2 | ⟨s, hs1, _, ⟨es⟩⟩ | h4 | h5)
      · exact Or.inr (Or.inr h2)
      · exfalso
        apply hexp
        rw [AddMonoid.exponent_eq_of_addEquiv es, exponent_pi_zmod hs1 3]
      · exact Or.inl h4
      · exact Or.inr (Or.inl h5)

/-- At the rank-$4$ boundary, $\mathcal{A}((\mathbb{Z}/3\mathbb{Z})^4)$ is minimal with respect to
$\mathrm{D}((\mathbb{Z}/3\mathbb{Z})^4) = 9$. -/
theorem isMinimalDavenportSet_fin_four_zmod_three :
    IsMinimalDavenportSet (Fin 4 → ZMod 3) (minimalZeroSumSequences (Fin 4 → ZMod 3)) :=
  (isMinimalDavenportSet_pi_zmod_three_iff (by decide : 1 ≤ 4)).mpr (by decide)

/-- At rank $r = 5$, $\mathcal{A}((\mathbb{Z}/3\mathbb{Z})^5)$ is not minimal with respect to
$\mathrm{D}((\mathbb{Z}/3\mathbb{Z})^5) = 11$. -/
theorem not_isMinimalDavenportSet_fin_five_zmod_three :
    ¬ IsMinimalDavenportSet (Fin 5 → ZMod 3) (minimalZeroSumSequences (Fin 5 → ZMod 3)) :=
  not_isMinimalDavenportSet_pi_zmod_three_of_five_le 5 (by decide)

/-- $\mathcal{A}(\mathbb{Z}/6\mathbb{Z})$ is not minimal with respect to
$\mathrm{D}(\mathbb{Z}/6\mathbb{Z}) = 6$. -/
theorem not_isMinimalDavenportSet_zmod_six :
    ¬ IsMinimalDavenportSet (ZMod 6) (minimalZeroSumSequences (ZMod 6)) := by
  have : Fact (1 < 6) := ⟨by decide⟩
  rw [isMinimalDavenportSet_iff_classification (ZMod 6)]
  have hexp6 : AddMonoid.exponent (ZMod 6) = 6 := ZMod.exponent 6
  rintro (⟨r, hr1, ⟨e⟩⟩ | ⟨r, hr1, _, ⟨e⟩⟩ | h4 | h5)
  · rw [AddMonoid.exponent_eq_of_addEquiv e, exponent_pi_zmod hr1 2] at hexp6; omega
  · rw [AddMonoid.exponent_eq_of_addEquiv e, exponent_pi_zmod hr1 3] at hexp6; omega
  · obtain ⟨e⟩ := h4
    rw [AddMonoid.exponent_eq_of_addEquiv e, ZMod.exponent] at hexp6; omega
  · obtain ⟨e⟩ := h5
    rw [AddMonoid.exponent_eq_of_addEquiv e, ZMod.exponent] at hexp6; omega

end Classification

end Papers.arxiv_2607_02132
