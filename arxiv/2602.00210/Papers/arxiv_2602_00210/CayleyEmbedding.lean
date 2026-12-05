module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "A Cayley
   theorem for posets", arXiv:2602.00210 (v1), https://arxiv.org/abs/2602.00210. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.Hom.Set
public import Papers.arxiv_2602_00210.AntichainOrder

/-!
# Cayley's Theorem for Posets with the Ascending Chain Condition

This module formalizes the main embedding theorem and lattice remarks from Ivan Chajda and
Helmut Länger, "A Cayley theorem for posets" (`arXiv:2602.00210v1`):

1. **Cayley theorem for posets (`Theorem \ref{th1}`)**:
   - Under the Ascending Chain Condition (`[WellFoundedGT P]`), $a \le b$ holds in $P$ if and
     only if $f_a \le f_b$ in $P \to \mathrm{Order.Antichain}\ P$ (`le_iff_cayleyMap_le`).
   - Consequently, $a \mapsto f_a$ defines a canonical order embedding
     `cayleyEmbedding : P ↪o (P → Order.Antichain P)` and an order isomorphism
     `cayleyRangeIso : P ≃o Set.range (cayleyMap (P := P))` onto its image subposet.
2. **Lattice behavior (`Remark 4`)**:
   - When $P$ is a lattice, $L(a, x) = \mathrm{Set.Iic}\ (a \wedge x)$ (`lowerCone_eq_Iic_inf`)
     and $f_a(x) = \mathrm{Order.Antichain.singleton}\ (a \wedge x)$
     (`cayleyMap_eq_singleton_inf`).
   - Under `[WellFoundedGT P]`, the image subposet `Set.range (cayleyMap (P := P))` inherits a
     lattice structure order-isomorphic to $P$ (`rangeCayleyMapLattice`).
   - On any poset $P$, `Order.Antichain P` admits a lattice structure if and only if
     `P → Order.Antichain P` admits a lattice structure (`exists_lattice_antichain_iff_pi`),
     and both are complete lattices whenever `[WellFoundedGT P]` holds.

## Main declarations

- `Papers.arxiv_2602_00210.le_iff_cayleyMap_le`,
  `Papers.arxiv_2602_00210.cayleyMap_injective`,
  `Papers.arxiv_2602_00210.cayleyEmbedding`,
  `Papers.arxiv_2602_00210.cayleyRangeIso`
- `Papers.arxiv_2602_00210.lowerCone_eq_Iic_inf`,
  `Papers.arxiv_2602_00210.cayleyMap_eq_singleton_inf`,
  `Papers.arxiv_2602_00210.rangeCayleyMapLattice`,
  `Papers.arxiv_2602_00210.exists_lattice_antichain_iff_pi`

## Source correspondence

- `Cha_Lae_Cayley.tex` (`arXiv:2602.00210v1`):
  - Theorem 1 (, lines 114–120, Cayley theorem for posets): `le_iff_cayleyMap_le`,
    `cayleyMap_injective`, `monotone_cayleyMap`, `cayleyEmbedding`, `cayleyRangeIso`
  - Remark 4 (lines 247–249, specialization to lattices and equivalence of lattice structures on
    $A(\mathbf P)$ and $(A(\mathbf P))^P$): `lowerCone_eq_Iic_inf`, `cayleyMap_eq_singleton_inf`,
    `rangeCayleyMapLattice`, `exists_lattice_antichain_iff_pi`

## Formalization Notes

None.
-/

@[expose] public section

open Order Set

namespace Papers.arxiv_2602_00210

section CayleyTheorem

variable {P : Type*} [PartialOrder P] [WellFoundedGT P]

/-- **Key equivalence for Theorem 1**: in a poset satisfying the Ascending Chain
Condition (`[WellFoundedGT P]`), $a \le b$ holds if and only if $f_a \le f_b$ pointwise in
$P \to \mathrm{Order.Antichain}\ P$. -/
theorem le_iff_cayleyMap_le {a b : P} :
    a ≤ b ↔ cayleyMap a ≤ cayleyMap b := by
  refine ⟨fun hab c d hd ↦ ?_, fun hfab ↦ ?_⟩
  · have hd_mem : d ∈ lowerCone b c :=
      lowerCone_subset_of_le_left hab (maxElements_subset _ hd)
    obtain ⟨e, he, hde⟩ := exists_mem_maxElements_ge hd_mem
    exact ⟨e, he, hde⟩
  · have ha : a ∈ cayleyMap a a := by
      rw [cayleyMap_self]
      exact Antichain.mem_singleton_iff.mpr rfl
    obtain ⟨g, hg, hag⟩ := hfab a a ha
    have hgb : g ≤ b := (maxElements_subset _ hg).1
    exact hag.trans hgb

/-- Injectivity of the Cayley mapping $a \mapsto f_a$ on any poset satisfying the Ascending Chain
Condition. -/
theorem cayleyMap_injective :
    Function.Injective (cayleyMap (P := P)) :=
  fun _ _ h ↦ le_antisymm
    (le_iff_cayleyMap_le.mpr h.le)
    (le_iff_cayleyMap_le.mpr h.ge)

/-- Monotonicity of the Cayley mapping $a \mapsto f_a$ under the Ascending Chain Condition. -/
theorem monotone_cayleyMap :
    Monotone (cayleyMap (P := P)) :=
  fun _ _ hab ↦ le_iff_cayleyMap_le.mp hab

/-- **Theorem 1 (, Cayley theorem for posets)**: Every poset $\mathbf P$ satisfying
the Ascending Chain Condition embeds order-isomorphically into $((A(\mathbf P))^P, \le)$ via
$a \mapsto f_a$. -/
def cayleyEmbedding : P ↪o (P → Antichain P) where
  toFun := cayleyMap
  inj' := cayleyMap_injective
  map_rel_iff' := le_iff_cayleyMap_le.symm

/-- Definitional unfolding of `cayleyEmbedding`. -/
lemma cayleyEmbedding_def :
    (cayleyEmbedding : P ↪o (P → Antichain P)) =
      ⟨⟨cayleyMap, cayleyMap_injective⟩, le_iff_cayleyMap_le.symm⟩ :=
  rfl

/-- Evaluation of `cayleyEmbedding` at $a \in P$ is `cayleyMap a`. -/
@[simp, grind =]
lemma cayleyEmbedding_apply (a : P) :
    cayleyEmbedding a = cayleyMap a :=
  rfl

/-- Canonical order isomorphism $P \simeq_o \{f_a \mid a \in P\}$ identifying $\mathbf P$ with the
image subposet of `cayleyEmbedding` in $(A(\mathbf P))^P$. -/
noncomputable def cayleyRangeIso : P ≃o Set.range (cayleyMap (P := P)) :=
  cayleyEmbedding.orderIso

/-- Evaluation of `cayleyRangeIso` at $a \in P$. -/
@[simp, grind =]
lemma cayleyRangeIso_apply (a : P) :
    cayleyRangeIso a = ⟨cayleyMap a, ⟨a, rfl⟩⟩ :=
  rfl

end CayleyTheorem

section LatticeRemarks

/-- **Remark 4 (`arXiv:2602.00210v1`)**: In any lattice $P$, the lower cone $L(a, x)$ coincides
with the principal lower interval $\mathrm{Set.Iic}\ (a \wedge x)$. -/
theorem lowerCone_eq_Iic_inf {P : Type*} [Lattice P] (a x : P) :
    lowerCone a x = Set.Iic (a ⊓ x) := by
  ext y
  simp [mem_lowerCone_iff, le_inf_iff]

/-- **Remark 4 (`arXiv:2602.00210v1`)**: In any lattice $P$, $f_a(x) = \Max L(a, x)$ is the
singleton antichain $\{a \wedge x\}$. -/
@[simp]
theorem cayleyMap_eq_singleton_inf {P : Type*} [Lattice P] (a x : P) :
    cayleyMap a x = Antichain.singleton (a ⊓ x) := by
  rw [cayleyMap_apply, lowerCone_eq_Iic_inf, ← lowerCone_self, ← cayleyMap_apply, cayleyMap_self]

/-- **Remark 4 (`arXiv:2602.00210v1`)**: When a lattice $P$ satisfies the Ascending Chain
Condition (`[WellFoundedGT P]`), the image subposet $\{f_a \mid a \in P\}$ in $(A(\mathbf P))^P$
inherits a `Lattice` structure order-isomorphic to $P$. -/
@[instance_reducible]
noncomputable def rangeCayleyMapLattice
    {P : Type*} [Lattice P] [WellFoundedGT P] :
    Lattice (Set.range (cayleyMap (P := P))) where
  sup u v := cayleyRangeIso (cayleyRangeIso.symm u ⊔ cayleyRangeIso.symm v)
  le_sup_left u v := by
    rw [← cayleyRangeIso.symm.le_iff_le, OrderIso.symm_apply_apply]
    exact le_sup_left
  le_sup_right u v := by
    rw [← cayleyRangeIso.symm.le_iff_le, OrderIso.symm_apply_apply]
    exact le_sup_right
  sup_le u v w hu hw := by
    rw [← cayleyRangeIso.symm.le_iff_le, OrderIso.symm_apply_apply]
    exact sup_le (cayleyRangeIso.symm.monotone hu) (cayleyRangeIso.symm.monotone hw)
  inf u v := cayleyRangeIso (cayleyRangeIso.symm u ⊓ cayleyRangeIso.symm v)
  inf_le_left u v := by
    rw [← cayleyRangeIso.symm.le_iff_le, OrderIso.symm_apply_apply]
    exact inf_le_left
  inf_le_right u v := by
    rw [← cayleyRangeIso.symm.le_iff_le, OrderIso.symm_apply_apply]
    exact inf_le_right
  le_inf u v w hu hw := by
    rw [← cayleyRangeIso.symm.le_iff_le, OrderIso.symm_apply_apply]
    exact le_inf (cayleyRangeIso.symm.monotone hu) (cayleyRangeIso.symm.monotone hw)

/-- **Remark 4 (`arXiv:2602.00210v1`)**: For any poset $\mathbf P$, $(A(\mathbf P), \le)$ is a
lattice if and only if $((A(\mathbf P))^P, \le)$ is a lattice. -/
theorem exists_lattice_antichain_iff_pi (P : Type*) [PartialOrder P] :
    (∃ L : Lattice (Antichain P),
        L.toPartialOrder = (inferInstance : PartialOrder (Antichain P))) ↔
      (∃ L : Lattice (P → Antichain P),
        L.toPartialOrder = (inferInstance : PartialOrder (P → Antichain P))) := by
  refine ⟨fun ⟨hL, hLEq⟩ ↦ ?_, fun ⟨hPi, hPiEq⟩ ↦ ?_⟩
  · exact ⟨@Pi.instLattice P (fun _ ↦ Antichain P) (fun _ ↦ hL),
      congrArg (fun po : PartialOrder (Antichain P) ↦
        @Pi.partialOrder P (fun _ ↦ Antichain P) (fun _ ↦ po)) hLEq⟩
  · rcases isEmpty_or_nonempty P with hEmpty | ⟨⟨p₀⟩⟩
    · have hSub : Subsingleton (Antichain P) := ⟨fun A B ↦ by
        ext x
        exact hEmpty.elim x⟩
      exact ⟨{
        sup := fun _ _ ↦ ⊥
        le_sup_left := fun _ _ ↦ (hSub.elim _ _).le
        le_sup_right := fun _ _ ↦ (hSub.elim _ _).le
        sup_le := fun _ _ _ _ _ ↦ (hSub.elim _ _).le
        inf := fun _ _ ↦ ⊥
        inf_le_left := fun _ _ ↦ (hSub.elim _ _).le
        inf_le_right := fun _ _ ↦ (hSub.elim _ _).le
        le_inf := fun _ _ _ _ _ ↦ (hSub.elim _ _).le }, rfl⟩
    · have hle : ∀ f g : P → Antichain P, hPi.le f g ↔ f ≤ g := fun f g ↦ by
        rw [hPiEq]
      refine ⟨{
        sup := fun A B ↦ hPi.sup (fun _ ↦ A) (fun _ ↦ B) p₀
        le_sup_left := fun A B ↦
          ((hle _ _).mp (hPi.le_sup_left (fun _ ↦ A) (fun _ ↦ B))) p₀
        le_sup_right := fun A B ↦
          ((hle _ _).mp (hPi.le_sup_right (fun _ ↦ A) (fun _ ↦ B))) p₀
        sup_le := fun A B C hAC hBC ↦
          ((hle _ _).mp (hPi.sup_le (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ C)
            ((hle _ _).mpr fun _ ↦ hAC) ((hle _ _).mpr fun _ ↦ hBC))) p₀
        inf := fun A B ↦ hPi.inf (fun _ ↦ A) (fun _ ↦ B) p₀
        inf_le_left := fun A B ↦
          ((hle _ _).mp (hPi.inf_le_left (fun _ ↦ A) (fun _ ↦ B))) p₀
        inf_le_right := fun A B ↦
          ((hle _ _).mp (hPi.inf_le_right (fun _ ↦ A) (fun _ ↦ B))) p₀
        le_inf := fun A B C hCA hCB ↦
          ((hle _ _).mp (hPi.le_inf (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ C)
            ((hle _ _).mpr fun _ ↦ hCA) ((hle _ _).mpr fun _ ↦ hCB))) p₀ }, rfl⟩

end LatticeRemarks

end Papers.arxiv_2602_00210
