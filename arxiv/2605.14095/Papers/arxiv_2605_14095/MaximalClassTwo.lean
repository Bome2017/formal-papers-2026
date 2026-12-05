module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Cocke, Mark L. Lewis, and
   Ryan McCulloch, "The category of centralizer lattices of groups", arXiv:2605.14095 (v1),
   https://arxiv.org/abs/2605.14095. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_14095.Categories
public import Papers.arxiv_2605_14095.Covers

/-!
# Centralizer Lattices of Maximal-Class $2$-Groups

This module formalizes Corollary 1.2 (`\label{cor: iff}`) of William Cocke, Mark L. Lewis, and
Ryan McCulloch, *"The category of centralizer lattices of groups"* (`arXiv:2605.14095v1`), over
arbitrary groups under standard Lean axioms:

- **Same-order maximal-class $2$-groups (`\label{cor: iff}`)**: combining the dihedral–quaternion
  and repaired quaternion–semidihedral centralizer-respecting quotient spans from
  `Papers.«arxiv-2605.14095».Covers` with the Burnside–Blackburn–Taussky classification
  (`IsMaximalClassPGroup.nonempty_mulEquiv_two`), any two maximal-class $2$-groups $G$ and $H$ of
  the same order $2^n$ ($n > 2$) have isomorphic centralizer lattices
  (`IsMaximalClassPGroup.nonempty_centralizerLatticeIso_of_natCard_eq_two_pow`,
  `IsMaximalClassPGroup.nonempty_centralizerLatticeIso_of_natCard_eq`, and the categorical
  isomorphism `IsMaximalClassPGroup.nonempty_centralizerLatticeCat_iso_of_natCard_eq_two_pow`).
- **Order-$16$ three-family benchmark ($n = 4$)**: `DihedralGroup 8` ($D_{16}$),
  `QuaternionGroup 4` ($Q_{16}$), and `SemidihedralGroup 0` ($SD_{16}$) are pairwise
  non-isomorphic maximal-class $2$-groups of order $16$ whose centralizer lattices are pairwise
  isomorphic (`IsMaximalClassPGroup.order_sixteen_three_nonisomorphic_benchmark`).

## Main declarations

- `IsMaximalClassPGroup.nonempty_centralizerLatticeIso_dihedralGroup`,
  `IsMaximalClassPGroup.nonempty_centralizerLatticeIso_of_natCard_eq_two_pow`,
  `IsMaximalClassPGroup.centralizerLatticeIsoOfNatCardEqTwoPow`,
  `IsMaximalClassPGroup.nonempty_centralizerLatticeIso_of_natCard_eq`,
  `IsMaximalClassPGroup.nonempty_centralizerLatticeCat_iso_of_natCard_eq_two_pow`.
- `IsMaximalClassPGroup.order_sixteen_three_nonisomorphic_benchmark`.

## Source correspondence

- `main.tex` (`\label{cor: iff}`, Corollary 1.2):
  `IsMaximalClassPGroup.nonempty_centralizerLatticeIso_dihedralGroup`,
  `IsMaximalClassPGroup.nonempty_centralizerLatticeIso_of_natCard_eq_two_pow`,
  `IsMaximalClassPGroup.centralizerLatticeIsoOfNatCardEqTwoPow`,
  `IsMaximalClassPGroup.nonempty_centralizerLatticeIso_of_natCard_eq`,
  `IsMaximalClassPGroup.nonempty_centralizerLatticeCat_iso_of_natCard_eq_two_pow`,
  `IsMaximalClassPGroup.order_sixteen_three_nonisomorphic_benchmark`.
-/

@[expose] public section

namespace Papers.arxiv_2605_14095

open CategoryTheory

namespace IsMaximalClassPGroup

/-- Every maximal-class $2$-group $G$ of order $2^n$ ($n > 2$) has centralizer lattice isomorphic
to that of `DihedralGroup (2 ^ (n - 1))`. -/
theorem nonempty_centralizerLatticeIso_dihedralGroup
    {G : Type*} [Group G] {n : ℕ} (hn : 2 < n)
    (hG : IsMaximalClassPGroup 2 G) (hcard : Nat.card G = 2 ^ n) :
    Nonempty (CentralizerLatticeIso G (DihedralGroup (2 ^ (n - 1)))) := by
  rcases hG.nonempty_mulEquiv_two hcard with hD | hQ | ⟨hn4, ⟨e⟩⟩
  · obtain ⟨e⟩ := hD; exact ⟨centralizerLatticeIsoOfMulEquiv e⟩
  · obtain ⟨e⟩ := hQ
    exact ⟨(centralizerLatticeIsoOfMulEquiv e).trans
      (dihedralQuaternionCentralizerLatticeIso hn).symm⟩
  · exact ⟨(centralizerLatticeIsoOfMulEquiv e).trans
      ((quaternionSemidihedralCentralizerLatticeIso (by omega : 3 < n)).symm.trans
        (dihedralQuaternionCentralizerLatticeIso hn).symm)⟩

/-- **Maximal-class $2$-groups of the same order have isomorphic centralizer lattices**: for
$n > 2$, any two maximal-class $2$-groups $G, H$ with $|G| = 2^n$ and $|H| = 2^n$ satisfy
`Nonempty (CentralizerLatticeIso G H)`. -/
theorem nonempty_centralizerLatticeIso_of_natCard_eq_two_pow
    {G H : Type*} [Group G] [Group H] {n : ℕ} (hn : 2 < n)
    (hG : IsMaximalClassPGroup 2 G) (hH : IsMaximalClassPGroup 2 H)
    (hcardG : Nat.card G = 2 ^ n) (hcardH : Nat.card H = 2 ^ n) :
    Nonempty (CentralizerLatticeIso G H) := by
  obtain ⟨eG⟩ := nonempty_centralizerLatticeIso_dihedralGroup hn hG hcardG
  obtain ⟨eH⟩ := nonempty_centralizerLatticeIso_dihedralGroup hn hH hcardH
  exact ⟨eG.trans eH.symm⟩

/-- Chosen centralizer lattice isomorphism $\mathcal{C}(G) \simeq \mathcal{C}(H)$ between two
maximal-class $2$-groups $G$ and $H$ of order $2^n$ ($n > 2$). -/
noncomputable def centralizerLatticeIsoOfNatCardEqTwoPow
    {G H : Type*} [Group G] [Group H] {n : ℕ} (hn : 2 < n)
    (hG : IsMaximalClassPGroup 2 G) (hH : IsMaximalClassPGroup 2 H)
    (hcardG : Nat.card G = 2 ^ n) (hcardH : Nat.card H = 2 ^ n) :
    CentralizerLatticeIso G H :=
  Classical.choice (nonempty_centralizerLatticeIso_of_natCard_eq_two_pow hn hG hH hcardG hcardH)

/-- Order-equality form: any two maximal-class $2$-groups $G$ and $H$ with $|G| = |H|$ have
isomorphic centralizer lattices. -/
theorem nonempty_centralizerLatticeIso_of_natCard_eq
    {G H : Type*} [Group G] [Group H]
    (hG : IsMaximalClassPGroup 2 G) (hH : IsMaximalClassPGroup 2 H)
    (hcard : Nat.card G = Nat.card H) : Nonempty (CentralizerLatticeIso G H) := by
  obtain ⟨n, hn3, hcardG, -⟩ := isMaximalClassPGroup_iff.mp hG
  exact nonempty_centralizerLatticeIso_of_natCard_eq_two_pow (by omega) hG hH hcardG
    (hcard.symm.trans hcardG)

/-- Categorical form in `CentralizerLatticeCat`: for $n > 2$, any two maximal-class $2$-groups $G$
and $H$ in the same universe of order $2^n$ yield isomorphic objects
`CentralizerLatticeCat.of G ≅ CentralizerLatticeCat.of H`. -/
theorem nonempty_centralizerLatticeCat_iso_of_natCard_eq_two_pow.{u}
    {G H : Type u} [Group G] [Group H] {n : ℕ} (hn : 2 < n)
    (hG : IsMaximalClassPGroup 2 G) (hH : IsMaximalClassPGroup 2 H)
    (hcardG : Nat.card G = 2 ^ n) (hcardH : Nat.card H = 2 ^ n) :
    Nonempty (CentralizerLatticeCat.of G ≅ CentralizerLatticeCat.of H) := by
  obtain ⟨e⟩ := nonempty_centralizerLatticeIso_of_natCard_eq_two_pow hn hG hH hcardG hcardH
  exact ⟨e.toCentralizerLatticeCatIso⟩

/-- **Order-$16$ joint non-vacuity benchmark ($n = 4$)**: the three canonical groups
`DihedralGroup 8` ($D_{16}$), `QuaternionGroup 4` ($Q_{16}$), and `SemidihedralGroup 0` ($SD_{16}$)
all have maximal nilpotency class and order $16 = 2^4$, are pairwise non-isomorphic as groups, and
have pairwise isomorphic centralizer lattices. -/
theorem order_sixteen_three_nonisomorphic_benchmark :
    IsMaximalClassPGroup 2 (DihedralGroup 8) ∧
      IsMaximalClassPGroup 2 (QuaternionGroup 4) ∧
      IsMaximalClassPGroup 2 (SemidihedralGroup 0) ∧
      Nat.card (DihedralGroup 8) = 2 ^ 4 ∧ Nat.card (QuaternionGroup 4) = 2 ^ 4 ∧
      Nat.card (SemidihedralGroup 0) = 2 ^ 4 ∧
      ¬ Nonempty (DihedralGroup 8 ≃* QuaternionGroup 4) ∧
      ¬ Nonempty (DihedralGroup 8 ≃* SemidihedralGroup 0) ∧
      ¬ Nonempty (QuaternionGroup 4 ≃* SemidihedralGroup 0) ∧
      Nonempty (CentralizerLatticeIso (DihedralGroup 8) (QuaternionGroup 4)) ∧
      Nonempty (CentralizerLatticeIso (DihedralGroup 8) (SemidihedralGroup 0)) ∧
      Nonempty (CentralizerLatticeIso (QuaternionGroup 4) (SemidihedralGroup 0)) := by
  have hD := isMaximalClassPGroup_two_dihedralGroup_two_pow (m := 3) (by decide)
  have hQ := QuaternionGroup.isMaximalClassPGroup_two_pow (k := 2) (by decide)
  have hSD := SemidihedralGroup.isMaximalClassPGroup 0
  have hcD : Nat.card (DihedralGroup 8) = 2 ^ 4 := by rw [DihedralGroup.nat_card]; decide
  have hcQ : Nat.card (QuaternionGroup 4) = 2 ^ 4 := by rw [QuaternionGroup.nat_card]; decide
  have hcSD : Nat.card (SemidihedralGroup 0) = 2 ^ 4 := SemidihedralGroup.nat_card 0
  exact ⟨hD, hQ, hSD, hcD, hcQ, hcSD,
    SemidihedralGroup.not_nonempty_mulEquiv_dihedral_quaternion 0,
    SemidihedralGroup.not_nonempty_mulEquiv_dihedral_semidihedral 0,
    SemidihedralGroup.not_nonempty_mulEquiv_quaternion_semidihedral 0,
    nonempty_centralizerLatticeIso_of_natCard_eq_two_pow (by decide) hD hQ hcD hcQ,
    nonempty_centralizerLatticeIso_of_natCard_eq_two_pow (by decide) hD hSD hcD hcSD,
    nonempty_centralizerLatticeIso_of_natCard_eq_two_pow (by decide) hQ hSD hcQ hcSD⟩

end IsMaximalClassPGroup

end Papers.arxiv_2605_14095

end
