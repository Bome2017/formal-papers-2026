module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob A. Siehler, "Some Central Digraphs
   and their Automorphisms", arXiv:2607.24962, https://arxiv.org/abs/2607.24962. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2607_24962.PrimeSquaredImage
public import Papers.arxiv_2607_24962.PrimeSquaredKernel
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Automorphism Group Structure of $G(p^2, p, 1 + p)$ and the $p = 2$ Dihedral Example

This module synthesizes the kernel and image analyses of the truncation homomorphism
$T : \mathrm{Aut}(G(p^2, p, 1 + p)) \to \mathrm{Perm}(\mathbb{Z}/p\mathbb{Z})$ for any prime $p$
under standard Lean axioms:

- $\mathrm{Aut}(G(p^2, p, 1 + p))$ is a nonabelian finite group of order $p^{p + 1} \cdot (p - 1)$.
- The kernel $K = \ker T$ is a normal elementary abelian $p$-subgroup of order $p^p$, and the
  subgroup $A$ of complementary quotient/remainder automorphisms is a subgroup of order
  $p \cdot (p - 1)$ isomorphic to $\mathrm{Aff}(\mathbb{F}_p)$ (`TauCeti.AffineGroup (ZMod p)`).
- $K$ and $A$ have trivial intersection and form exact subgroup complements in
  $\mathrm{Aut}(G(p^2, p, 1 + p))$, giving a canonical internal semidirect product isomorphism
  $K \rtimes A \cong \mathrm{Aut}(G(p^2, p, 1 + p))$.
- Specializing to $p = 2$, $G(4, 2, 3)$ has $16$ vertices and its automorphism group is isomorphic
  to the $8$-element dihedral group `DihedralGroup 4`.

## Main declarations

- `Papers.arxiv_2607_24962.disjoint_ker_complementaryAutSubgroup`,
  `Papers.arxiv_2607_24962.isComplement'_ker_complementaryAutSubgroup`: trivial intersection and
  complementarity of $\ker T$ and $A$ in $\mathrm{Aut}(G(p^2, p, 1 + p))$.
- `Papers.arxiv_2607_24962.semidirectProductMulEquivAutPrimeSquared`: internal semidirect product
  isomorphism $(\ker T) \rtimes A \cong \mathrm{Aut}(G(p^2, p, 1 + p))$.
- `Papers.arxiv_2607_24962.card_aut_primeSquared`:
  $|\mathrm{Aut}(G(p^2, p, 1 + p))| = p^{p + 1} \cdot (p - 1)$.
- `Papers.arxiv_2607_24962.not_isMulCommutative_aut_primeSquared`: noncommutativity of
  $\mathrm{Aut}(G(p^2, p, 1 + p))$.
- `Papers.arxiv_2607_24962.aut_primeSquared_structure`: combined statement of the full structure
  theorem for $\mathrm{Aut}(G(p^2, p, 1 + p))$.
- `Papers.arxiv_2607_24962.dihedralFourMulEquivAutFour`,
  `Papers.arxiv_2607_24962.autFourMulEquivDihedralFour`: explicit isomorphism
  $\mathrm{Aut}(G(4, 2, 3)) \cong D_4$ (`DihedralGroup 4`).

## Source correspondence

- `plain-central-digraphs.tex` (`arXiv:2607.24962`):
  - Theorem `\label{thm:AutoGroup3}` (lines 144–150, proof lines 600–612):
    `disjoint_ker_complementaryAutSubgroup`, `isComplement'_ker_complementaryAutSubgroup`,
    `semidirectProductMulEquivAutPrimeSquared`, `card_aut_primeSquared`,
    `not_isMulCommutative_aut_primeSquared`, `aut_primeSquared_structure`.
  - Dihedral $p = 2$ example on $G(4, 2, 3)$ (lines 152–153):
    `card_vertices_four`, `card_aut_four`, `dihedralFourMulEquivAutFour`,
    `autFourMulEquivDihedralFour`.

## Formalization Notes

In line 601 of the proof of Theorem `\label{thm:AutoGroup3}`, the summary formula for $A$ has a
minor typographical slip $(q, r) \mapsto (m^2 q, m q + r)$ for the automorphisms
$(q, r) \mapsto (m^2 q, m r + b)$ established in Proposition
`\label{prop:ComplementaryAutomorphisms}` (`complementaryAutSubgroup`).
-/

public section

namespace Papers.arxiv_2607_24962

section PrimeSquaredStructure

private lemma finite_autMetacyclic {k : ℕ} [NeZero k] (w : (ZMod k)ˣ) :
    Finite ((metacyclicCentralDigraph k w).Iso (metacyclicCentralDigraph k w)) :=
  Finite.of_injective (idempotentPermHom k w) (idempotentPermHom_injective k w)

/-- The kernel of `primeSqTruncationHom hp` and `complementaryAutSubgroup hp` intersect trivially
in `Aut(G(p^2, p, 1 + p))`. -/
theorem disjoint_ker_complementaryAutSubgroup {p : ℕ} (hp : p.Prime) :
    Disjoint (primeSqTruncationHom hp).ker (complementaryAutSubgroup hp) := by
  rw [Subgroup.disjoint_def]
  intro φ hker hcomp
  rw [mem_complementaryAutSubgroup_iff] at hcomp
  obtain ⟨g, rfl⟩ := hcomp
  rw [MonoidHom.mem_ker] at hker
  have hg1 : g = 1 := by
    apply truncationHom_comp_complementaryAutHom_injective hp
    rw [MonoidHom.comp_apply, map_one]
    exact hker
  rw [hg1, map_one]

/-- The automorphism group of `G(p^2, p, 1 + p)` has cardinality `p ^ (p + 1) * (p - 1)`. -/
theorem card_aut_primeSquared {p : ℕ} (hp : p.Prime) :
    Nat.card ((metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)).Iso
      (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p))) =
      p ^ (p + 1) * (p - 1) := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let T := primeSqTruncationHom hp
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup T.ker
  have hquot : Nat.card (_ ⧸ T.ker) = Nat.card T.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange T).toEquiv
  rw [hquot, card_range_truncationHom hp, card_ker_primeSqTruncationHom hp] at hlag
  calc
    Nat.card ((metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)).Iso
        (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p))) =
        p * (p - 1) * p ^ p := hlag
    _ = (p ^ p * p) * (p - 1) := by ring
    _ = p ^ (p + 1) * (p - 1) := by rw [← pow_succ]

/-- The normal subgroup `(primeSqTruncationHom hp).ker` and `complementaryAutSubgroup hp` are
complementary subgroups of `Aut(G(p^2, p, 1 + p))`. -/
theorem isComplement'_ker_complementaryAutSubgroup {p : ℕ} (hp : p.Prime) :
    (primeSqTruncationHom hp).ker.IsComplement' (complementaryAutSubgroup hp) := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Finite ((metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)).Iso
      (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p))) :=
    finite_autMetacyclic (onePlusPUnit p)
  refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_
    (disjoint_ker_complementaryAutSubgroup hp)
  rw [card_ker_primeSqTruncationHom hp, card_complementaryAutSubgroup hp,
    card_aut_primeSquared hp, pow_succ]
  ring

/-- Canonical semidirect product isomorphism between `(ker T) ⋊ A` and
`Aut(G(p^2, p, 1 + p))` for any prime `p`. -/
noncomputable def semidirectProductMulEquivAutPrimeSquared {p : ℕ} (hp : p.Prime) :
    (primeSqTruncationHom hp).ker ⋊[(primeSqTruncationHom hp).ker.normalizerMonoidHom.comp
      (Subgroup.inclusion ((primeSqTruncationHom hp).ker.normalizer_eq_top ▸ le_top))]
      complementaryAutSubgroup hp ≃*
    ((metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)).Iso
      (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p))) :=
  SemidirectProduct.mulEquivSubgroup (isComplement'_ker_complementaryAutSubgroup hp)

/-- For any prime `p`, the automorphism group of `G(p^2, p, 1 + p)` is nonabelian. -/
theorem not_isMulCommutative_aut_primeSquared {p : ℕ} (hp : p.Prime) :
    ¬ IsMulCommutative ((metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)).Iso
      (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p))) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  intro hcomm
  let f₀ : ZMod p → ZMod p := fun r ↦ if r = 0 then 1 else 0
  let κ := ((kerPrimeSqTruncationMulEquiv hp).symm (Multiplicative.ofAdd f₀) :
    (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)).Iso
      (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)))
  let τ := @autOfInducesAut (p ^ 2) ⟨pow_ne_zero 2 hp.ne_zero⟩ (onePlusPUnit p)
    (affinePerm 1 1) (inducesAut_affinePerm_one (onePlusPUnit p) 1)
  have hmul : κ * τ = τ * κ := mul_comm' κ τ
  have hperm := Equiv.Perm.ext_iff.mp (congrArg idempotentPerm hmul) 0
  simp only [idempotentPerm_mul, Equiv.Perm.mul_apply, τ, idempotentPerm_autOfInducesAut,
    affinePerm_apply, Units.val_one, one_mul, zero_add, κ,
    idempotentPerm_kerPrimeSqTruncationMulEquiv_symm_apply] at hperm
  have hc0 : ZMod.castHom (dvd_sq_self p) (ZMod p) (0 : ZMod (p ^ 2)) = 0 := map_zero _
  have hc1 : ZMod.castHom (dvd_sq_self p) (ZMod p) (1 : ZMod (p ^ 2)) = 1 := map_one _
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  simp only [hc0, hc1, f₀, ↓reduceIte, h10, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero]
    at hperm
  have hval1 : (1 : ZMod p).val = 1 := ZMod.val_one'' hp.ne_one
  rw [hval1, Nat.cast_one, mul_one] at hperm
  have hp0 : ((p : ℕ) : ZMod (p ^ 2)) = 0 := by linear_combination -hperm
  have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hp0
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
  nlinarith [hp.two_le]

/-- **Full structure theorem for $\mathrm{Aut}(G(p^2, p, 1 + p))$**: for any prime `p`, the
automorphism group of `metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)` is a nonabelian group of
order `p ^ (p + 1) * (p - 1)` decomposing as a semidirect product of a normal elementary abelian
`p`-subgroup `K` of order `p ^ p` and a complementary subgroup `A` of order `p * (p - 1)`
isomorphic to `TauCeti.AffineGroup (ZMod p)`. -/
theorem aut_primeSquared_structure {p : ℕ} (hp : p.Prime) :
    let AutG := (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p)).Iso
      (metacyclicCentralDigraph (p ^ 2) (onePlusPUnit p))
    ¬ IsMulCommutative AutG ∧
      Nat.card AutG = p ^ (p + 1) * (p - 1) ∧
      ∃ (K A : Subgroup AutG) (hN : K.Normal),
        K.IsElemAbelian p ∧
        Nat.card K = p ^ p ∧
        Nat.card A = p * (p - 1) ∧
        Nonempty (A ≃* TauCeti.AffineGroup (ZMod p)) ∧
        K.IsComplement' A ∧
        Nonempty (K ⋊[let _ := hN; K.normalizerMonoidHom.comp
          (Subgroup.inclusion (K.normalizer_eq_top ▸ le_top))] A ≃* AutG) :=
  ⟨not_isMulCommutative_aut_primeSquared hp,
    card_aut_primeSquared hp,
    (primeSqTruncationHom hp).ker,
    complementaryAutSubgroup hp,
    inferInstance,
    isElemAbelian_ker_primeSqTruncationHom hp,
    card_ker_primeSqTruncationHom hp,
    card_complementaryAutSubgroup hp,
    ⟨complementaryAutSubgroupMulEquivAffine hp⟩,
    isComplement'_ker_complementaryAutSubgroup hp,
    ⟨semidirectProductMulEquivAutPrimeSquared hp⟩⟩

end PrimeSquaredStructure

section DihedralFourExample

/-- The prime-squared central digraph $G(4, 2, 3)$ (`p = 2`) has $16$ vertices. -/
theorem card_vertices_four : Fintype.card (ZMod (2 ^ 2) × ZMod (2 ^ 2)) = 16 := by
  decide

/-- The automorphism group of $G(4, 2, 3)$ has order $8$. -/
theorem card_aut_four :
    Nat.card ((metacyclicCentralDigraph (2 ^ 2) (onePlusPUnit 2)).Iso
      (metacyclicCentralDigraph (2 ^ 2) (onePlusPUnit 2))) = 8 := by
  simpa using card_aut_primeSquared Nat.prime_two

private def swapPairsFourPerm : Equiv.Perm (ZMod (2 ^ 2)) :=
  Equiv.swap 0 1 * Equiv.swap 2 3

private def negFourPerm : Equiv.Perm (ZMod (2 ^ 2)) where
  toFun x := -x
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg

private lemma inducesAut_swapPairsFourPerm :
    InducesAut (onePlusPUnit 2) swapPairsFourPerm := by
  rw [inducesAut_iff]
  intro a i j
  rw [isoEq_iff, unitZModPow_onePlusPUnit (p := 2), unitZModPow_onePlusPUnit (p := 2)]
  revert a i j
  decide

private lemma inducesAut_negFourPerm :
    InducesAut (onePlusPUnit 2) negFourPerm := by
  rw [inducesAut_iff]
  intro a i j
  rw [isoEq_iff, unitZModPow_onePlusPUnit (p := 2), unitZModPow_onePlusPUnit (p := 2)]
  revert a i j
  decide

private def reflSFour :
    (metacyclicCentralDigraph (2 ^ 2) (onePlusPUnit 2)).Iso
      (metacyclicCentralDigraph (2 ^ 2) (onePlusPUnit 2)) :=
  autOfInducesAut inducesAut_swapPairsFourPerm

private def reflTFour :
    (metacyclicCentralDigraph (2 ^ 2) (onePlusPUnit 2)).Iso
      (metacyclicCentralDigraph (2 ^ 2) (onePlusPUnit 2)) :=
  autOfInducesAut inducesAut_negFourPerm

private lemma reflSFour_mul_self : reflSFour * reflSFour = 1 := by
  apply idempotentPerm_injective
  rw [idempotentPerm_mul, idempotentPerm_one, reflSFour, idempotentPerm_autOfInducesAut]
  decide

private lemma reflTFour_mul_self : reflTFour * reflTFour = 1 := by
  apply idempotentPerm_injective
  rw [idempotentPerm_mul, idempotentPerm_one, reflTFour, idempotentPerm_autOfInducesAut]
  decide

private lemma reflSFour_ne_one : reflSFour ≠ 1 := by
  intro h
  have hx := congrArg idempotentPerm h
  rw [reflSFour, idempotentPerm_autOfInducesAut, idempotentPerm_one] at hx
  revert hx
  decide

private lemma reflTFour_ne_one : reflTFour ≠ 1 := by
  intro h
  have hx := congrArg idempotentPerm h
  rw [reflTFour, idempotentPerm_autOfInducesAut, idempotentPerm_one] at hx
  revert hx
  decide

private lemma orderOf_reflSFour_mul_reflTFour : orderOf (reflSFour * reflTFour) = 4 := by
  have h1 : orderOf (reflSFour * reflTFour) =
      orderOf (idempotentPerm (reflSFour * reflTFour)) := by
    have := orderOf_injective (idempotentPermHom (2 ^ 2) (onePlusPUnit 2))
      (idempotentPermHom_injective (2 ^ 2) (onePlusPUnit 2)) (reflSFour * reflTFour)
    rw [idempotentPermHom_apply] at this
    exact this.symm
  rw [h1]
  have hperm : idempotentPerm (reflSFour * reflTFour) = Equiv.addRight (1 : ZMod (2 ^ 2)) := by
    rw [idempotentPerm_mul, reflSFour, reflTFour, idempotentPerm_autOfInducesAut,
      idempotentPerm_autOfInducesAut]
    decide
  rw [hperm]
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hdiv ↦ ?_
  have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hdiv
  have hge : 2 ≤ p := hp.two_le
  revert hdiv
  interval_cases p <;> decide

private lemma closure_reflSFour_reflTFour :
    Subgroup.closure ({reflSFour, reflTFour} :
      Set ((metacyclicCentralDigraph (2 ^ 2) (onePlusPUnit 2)).Iso
        (metacyclicCentralDigraph (2 ^ 2) (onePlusPUnit 2)))) = ⊤ := by
  have : Finite ((metacyclicCentralDigraph (2 ^ 2) (onePlusPUnit 2)).Iso
      (metacyclicCentralDigraph (2 ^ 2) (onePlusPUnit 2))) :=
    finite_autMetacyclic (onePlusPUnit 2)
  let H := Subgroup.closure ({reflSFour, reflTFour} :
    Set ((metacyclicCentralDigraph (2 ^ 2) (onePlusPUnit 2)).Iso
      (metacyclicCentralDigraph (2 ^ 2) (onePlusPUnit 2))))
  have hpow : (reflSFour * reflTFour) ^ 4 = 1 :=
    orderOf_reflSFour_mul_reflTFour ▸ pow_orderOf_eq_one (reflSFour * reflTFour)
  have hinj : Function.Injective
      (TauCeti.dihedralHom reflSFour_mul_self reflTFour_mul_self hpow) :=
    TauCeti.dihedralHom_injective reflSFour_mul_self reflTFour_mul_self
      reflSFour_ne_one reflTFour_ne_one orderOf_reflSFour_mul_reflTFour
  have hrange : (TauCeti.dihedralHom reflSFour_mul_self reflTFour_mul_self hpow).range = H :=
    TauCeti.range_dihedralHom reflSFour_mul_self reflTFour_mul_self hpow
  have hcardH : Nat.card H = 8 := by
    rw [← hrange, ← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv,
      DihedralGroup.nat_card]
  exact Subgroup.eq_top_of_card_eq H (hcardH.trans card_aut_four.symm)

/-- Explicit isomorphism from the $8$-element dihedral group `DihedralGroup 4` to the automorphism
group of $G(4, 2, 3)$. -/
noncomputable def dihedralFourMulEquivAutFour :
    DihedralGroup 4 ≃*
      ((metacyclicCentralDigraph (2 ^ 2) (onePlusPUnit 2)).Iso
        (metacyclicCentralDigraph (2 ^ 2) (onePlusPUnit 2))) :=
  TauCeti.dihedralGroupMulEquiv reflSFour_mul_self reflTFour_mul_self
    reflSFour_ne_one reflTFour_ne_one orderOf_reflSFour_mul_reflTFour
    closure_reflSFour_reflTFour

/-- Explicit isomorphism from the automorphism group of $G(4, 2, 3)$ to the $8$-element dihedral
group `DihedralGroup 4`. -/
noncomputable def autFourMulEquivDihedralFour :
    ((metacyclicCentralDigraph (2 ^ 2) (onePlusPUnit 2)).Iso
      (metacyclicCentralDigraph (2 ^ 2) (onePlusPUnit 2))) ≃*
      DihedralGroup 4 :=
  dihedralFourMulEquivAutFour.symm

end DihedralFourExample

end Papers.arxiv_2607_24962
