module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis, "On a theorem of Artin and
   the dimension of the space spanned by the rational valued characters of a group",
   arXiv:2601.12185 (v3), https://arxiv.org/abs/2601.12185. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
public import TauCeti.RepresentationTheory.Induction.ClassFunction
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.Cyclotomic.Basic
import TauCeti.GroupTheory.AlmostConjugate
import TauCeti.LinearAlgebra.End.FiniteOrder
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Characters, Rational-Valued Class Functions, and Cyclic Orbit Types

Basic definitions and foundational lemmas for the formalization of Mark L. Lewis's paper on
Artin's theorem and the dimension of the space spanned by the rational-valued characters of a
finite group (`arXiv:2601.12185v3`).

## Main declarations

- `Papers.arxiv_2601_12185.IsCharacter`: predicate for complex characters of a finite group,
  defined as nonzero $\mathbb{N}$-linear combinations of irreducible characters, with equivalence
  `isCharacter_iff_exists_fdRep` to positive-dimensional finite-dimensional complex representations.
- `Papers.arxiv_2601_12185.trivialClassFunction`: the trivial class function $1_G$.
- `Papers.arxiv_2601_12185.IsRationalValued` and
  `Papers.arxiv_2601_12185.rationalCharacterSpan`: rational-valued class functions and the
  $\mathbb{C}$-subspace of `TauCeti.ClassFunction ℂ G` spanned by rational-valued characters.
- `Papers.arxiv_2601_12185.indTrivial`: the permutation character $(1_H)^G$ induced from the
  trivial character of a subgroup $H \le G$, with conjugacy invariance and cyclic uniqueness
  `indTrivial_eq_iff_isConjugate_of_isCyclic`.
- `Papers.arxiv_2601_12185.CyclicOrbitType`, `Papers.arxiv_2601_12185.conjZPowersClass`, and
  `Papers.arxiv_2601_12185.conjZPowersIndicator`: conjugacy classes of cyclic subgroups, the
  corresponding equivalence classes $\mathcal{C}_o$ of group elements, their indicator class
  functions $\Phi_o$, and the cardinality formula
  $|\mathcal{C}_{[H]}| = |G : N_G(H)| \varphi(|H|)$ (`card_conjZPowersClass_eq`).
- `Papers.arxiv_2601_12185.exists_intCast_of_mem_virtualCharacters_isRationalValued`,
  `Papers.arxiv_2601_12185.apply_eq_of_isConjugate_zpowers_of_isRationalValued`, and
  `Papers.arxiv_2601_12185.exists_int_comb_conjZPowersIndicator`: integrality of rational-valued
  virtual characters, invariance on elements generating conjugate cyclic subgroups, and expansion
  in the indicator functions $\Phi_o$.

## Source correspondence

- `artinandncc_2026_Oct_2026.tex` (`arXiv:2601.12185v3`):
  - Section 1: `IsCharacter`, `isCharacter_iff_exists_fdRep`, `IsRationalValued`,
    `rationalCharacterSpan`, `indTrivial`.
  - Section 2: `CyclicOrbitType`, `conjZPowersClass`, `conjZPowersIndicator`,
    `card_conjZPowersClass_eq`, `exists_int_comb_conjZPowersIndicator`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2601_12185

open TauCeti

section TrivialClassFunction

variable (G : Type*) [Group G]

/-- The trivial (constant $1$) class function on a group $G$. -/
@[expose] noncomputable def trivialClassFunction : ClassFunction ℂ G :=
  ClassFunction.ofConjClasses (fun _ ↦ 1)

/-- Unfolding lemma for `trivialClassFunction`. -/
lemma trivialClassFunction_def :
    trivialClassFunction G = ClassFunction.ofConjClasses (fun _ ↦ 1) :=
  rfl

/-- Evaluating `trivialClassFunction G` gives $1$. -/
@[simp, grind =]
lemma trivialClassFunction_apply (g : G) :
    (trivialClassFunction G).1 g = 1 :=
  ClassFunction.ofConjClasses_apply (fun _ ↦ 1) g

end TrivialClassFunction

section Characters

open CategoryTheory.Limits

private noncomputable def sumFDRepFin {G : Type*} [Group G] :
    (n : ℕ) → (Fin n → FDRep ℂ G) → FDRep ℂ G
  | 0, _ => FDRep.of (Representation.trivial ℂ G (Fin 0 → ℂ))
  | k + 1, F => F 0 ⊞ sumFDRepFin k (fun i ↦ F i.succ)

private lemma sumFDRepFin_character {G : Type*} [Group G] :
    ∀ (n : ℕ) (F : Fin n → FDRep ℂ G),
      (sumFDRepFin n F).character = ∑ i : Fin n, (F i).character
  | 0, _ => by
    ext g
    simp [sumFDRepFin, FDRep.character_of, Representation.char_trivial]
  | k + 1, F => by
    rw [sumFDRepFin, FDRep.char_biprod, sumFDRepFin_character k (fun i ↦ F i.succ),
      Fin.sum_univ_succ]

private noncomputable def nsmulFDRep {G : Type*} [Group G] (n : ℕ) (V : FDRep ℂ G) :
    FDRep ℂ G :=
  sumFDRepFin n (fun _ ↦ V)

private lemma nsmulFDRep_character {G : Type*} [Group G] (n : ℕ) (V : FDRep ℂ G) :
    (nsmulFDRep n V).character = (n : ℂ) • V.character := by
  rw [nsmulFDRep, sumFDRepFin_character, Finset.sum_const, Finset.card_fin]
  ext g
  simp [nsmul_eq_mul]

variable {G : Type*} [Group G] [Finite G]

/-- A class function $\chi$ of a finite group $G$ is a (genuine) character if it is a linear
combination of the irreducible characters of $G$ with nonnegative integer coefficients that are
not all $0$. -/
def IsCharacter (f : ClassFunction ℂ G) : Prop :=
  ∃ m : Fin (Nat.card (ConjClasses G)) → ℕ,
    m ≠ 0 ∧ (f : G → ℂ) = ∑ i, (m i : ℂ) • irreducibleCharacter ℂ i

/-- Unfolding lemma for `IsCharacter`. -/
lemma isCharacter_iff {f : ClassFunction ℂ G} :
    IsCharacter f ↔ ∃ m : Fin (Nat.card (ConjClasses G)) → ℕ,
      m ≠ 0 ∧ (f : G → ℂ) = ∑ i, (m i : ℂ) • irreducibleCharacter ℂ i :=
  Iff.rfl

/-- Every character lies in the virtual-character lattice. -/
theorem IsCharacter.mem_virtualCharacters {f : ClassFunction ℂ G} (hf : IsCharacter f) :
    (f : G → ℂ) ∈ virtualCharacters ℂ G := by
  obtain ⟨m, -, hm⟩ := hf
  rw [mem_virtualCharacters_iff]
  refine ⟨fun i ↦ (m i : ℤ), ?_⟩
  simpa only [Int.cast_natCast] using hm

/-- The sum of two characters is a character. -/
theorem IsCharacter.add {f₁ f₂ : ClassFunction ℂ G} (h₁ : IsCharacter f₁)
    (h₂ : IsCharacter f₂) : IsCharacter (f₁ + f₂) := by
  obtain ⟨m₁, hm₁, hf₁⟩ := h₁
  obtain ⟨m₂, -, hf₂⟩ := h₂
  refine ⟨m₁ + m₂, ?_, ?_⟩
  · intro hsum
    apply hm₁
    funext i
    have hi := congrFun hsum i
    rw [Pi.add_apply, Pi.zero_apply] at hi
    exact (Nat.add_eq_zero_iff.mp hi).1
  · rw [Submodule.coe_add, hf₁, hf₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [add_smul]

/-- A positive natural-number multiple of a character is a character. -/
theorem IsCharacter.nsmul {f : ClassFunction ℂ G} (hf : IsCharacter f) {k : ℕ} (hk : 0 < k) :
    IsCharacter (k • f) := by
  obtain ⟨m, hm, hfm⟩ := hf
  refine ⟨fun i ↦ k * m i, ?_, ?_⟩
  · intro hzero
    apply hm
    funext i
    have hi := congrFun hzero i
    rw [Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hk.ne'
  · have hcoe : ((k • f : ClassFunction ℂ G) : G → ℂ) = k • (f : G → ℂ) := rfl
    rw [hcoe, hfm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext g
    simp [nsmul_eq_mul, mul_assoc]

/-- Every irreducible character is a character. -/
theorem irreducibleCharacter_isCharacter (i : Fin (Nat.card (ConjClasses G))) :
    IsCharacter (ClassFunction.ofCharacter (irreducibleRepresentation ℂ i)) := by
  classical
  refine ⟨Pi.single i 1, ?_, ?_⟩
  · intro h
    have hi := congrFun h i
    simp at hi
  · ext g
    rw [ClassFunction.ofCharacter_apply, character_irreducibleRepresentation, Finset.sum_apply,
      Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- The trivial (principal) character of $G$ is a character. -/
theorem trivialClassFunction_isCharacter : IsCharacter (trivialClassFunction G) := by
  obtain ⟨i, hi⟩ := exists_irreducibleCharacter_eq_one ℂ G
  have hmem := irreducibleCharacter_isCharacter (G := G) i
  have h1 : ClassFunction.ofCharacter (irreducibleRepresentation ℂ i) =
      trivialClassFunction G := by
    ext g
    rw [ClassFunction.ofCharacter_apply, character_irreducibleRepresentation, hi,
      trivialClassFunction_apply]
  rwa [h1] at hmem

/-- The character of a positive-dimensional finite-dimensional complex representation is a
character. -/
theorem isCharacter_of_fdRep {V : FDRep ℂ G} (hV : 0 < Module.finrank ℂ V) :
    IsCharacter (ClassFunction.ofFDRep V) := by
  let _ : Fintype G := Fintype.ofFinite G
  let m : Fin (Nat.card (ConjClasses G)) → ℕ :=
    fun i ↦ Module.finrank ℂ (Representation.IntertwiningMap V.ρ (irreducibleRepresentation ℂ i))
  refine ⟨m, ?_, ?_⟩
  · intro hm
    have hdeg := congrFun (character_eq_sum_nsmul_irreducibleCharacter V) 1
    simp only [FDRep.char_one] at hdeg
    have hsum : (∑ i, m i • irreducibleCharacter ℂ i) 1 = 0 := by
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := congrFun hm i
      simp [m, hi]
    rw [hsum] at hdeg
    exact hV.ne' (Nat.cast_eq_zero.mp hdeg)
  · ext g
    rw [ClassFunction.ofFDRep_apply, character_eq_sum_nsmul_irreducibleCharacter V,
      Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [m, nsmul_eq_mul]

/-- A class function is a character if and only if it is the character of a positive-dimensional
finite-dimensional complex representation. -/
theorem isCharacter_iff_exists_fdRep {f : ClassFunction ℂ G} :
    IsCharacter f ↔
      ∃ V : FDRep ℂ G, 0 < Module.finrank ℂ V ∧ ClassFunction.ofFDRep V = f := by
  constructor
  · rintro ⟨m, hm, hf⟩
    let V : FDRep ℂ G :=
      sumFDRepFin (Nat.card (ConjClasses G))
        (fun i ↦ nsmulFDRep (m i) (FDRep.of (irreducibleRepresentation ℂ i)))
    have hVchar : V.character = ∑ i, (m i : ℂ) • irreducibleCharacter ℂ i := by
      rw [sumFDRepFin_character]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [nsmulFDRep_character]
      congr 1
      ext g
      rw [FDRep.character_of, character_irreducibleRepresentation]
    have hpos : 0 < Module.finrank ℂ V := by
      have hi : ∃ i, m i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hm (funext hcon)
      obtain ⟨i, hi⟩ := hi
      have hdeg := congrFun hVchar 1
      rw [FDRep.char_one] at hdeg
      have hsum_pos : 0 < ∑ j, m j * characterDegree ℂ j := by
        refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, Finset.mem_univ i, ?_⟩
        exact Nat.mul_pos (Nat.pos_of_ne_zero hi) (characterDegree_pos ℂ i)
      have hcast : (Module.finrank ℂ V : ℂ) = ((∑ j, m j * characterDegree ℂ j : ℕ) : ℂ) := by
        rw [hdeg, Finset.sum_apply]
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [irreducibleCharacter_one]
      rw [Nat.cast_injective (R := ℂ) hcast]
      exact hsum_pos
    refine ⟨V, hpos, ?_⟩
    ext g
    rw [ClassFunction.ofFDRep_apply, hVchar, hf]
  · rintro ⟨V, hV, rfl⟩
    exact isCharacter_of_fdRep hV

/-- Inducing a character from a subgroup $H \le G$ produces a character of $G$. -/
theorem IsCharacter.indClassFunction {H : Subgroup G} {f : ClassFunction ℂ H}
    (hf : IsCharacter f) : IsCharacter (H.indClassFunction f) := by
  obtain ⟨V, hV, rfl⟩ := isCharacter_iff_exists_fdRep.mp hf
  have hind : H.indClassFunction (ClassFunction.ofFDRep V) =
      ClassFunction.ofFDRep (indFDRep (k := ℂ) (G := G) V) :=
    Subgroup.indClassFunction_ofFDRep H V
  rw [hind]
  refine isCharacter_of_fdRep ?_
  have hnat : Module.finrank ℂ (indFDRep (k := ℂ) (G := G) V) = H.index * Module.finrank ℂ V :=
    Nat.cast_injective (R := ℂ) (by simp)
  rw [hnat]
  exact Nat.mul_pos (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hV

end Characters

section RationalValued

/-- A function $f : G \to \mathbb{C}$ is rational-valued if every value lies in the range of
$\mathbb{Q} \hookrightarrow \mathbb{C}$. -/
@[expose] def IsRationalValued {G : Type*} (f : G → ℂ) : Prop :=
  ∀ g : G, f g ∈ Set.range (algebraMap ℚ ℂ)

/-- Unfolding lemma for `IsRationalValued`. -/
@[simp, grind =]
lemma isRationalValued_iff {G : Type*} {f : G → ℂ} :
    IsRationalValued f ↔ ∀ g : G, f g ∈ Set.range (algebraMap ℚ ℂ) :=
  Iff.rfl

/-- The constant function $1$ is rational-valued. -/
lemma one_isRationalValued {G : Type*} : IsRationalValued (1 : G → ℂ) :=
  fun _ ↦ ⟨1, by simp⟩

/-- The zero function is rational-valued. -/
lemma zero_isRationalValued {G : Type*} : IsRationalValued (0 : G → ℂ) :=
  fun _ ↦ ⟨0, by simp⟩

/-- Sums of rational-valued functions are rational-valued. -/
lemma IsRationalValued.add {G : Type*} {f₁ f₂ : G → ℂ} (h₁ : IsRationalValued f₁)
    (h₂ : IsRationalValued f₂) : IsRationalValued (f₁ + f₂) := fun g ↦ by
  obtain ⟨q₁, hq₁⟩ := h₁ g
  obtain ⟨q₂, hq₂⟩ := h₂ g
  exact ⟨q₁ + q₂, by rw [map_add, hq₁, hq₂]; rfl⟩

/-- Negatives of rational-valued functions are rational-valued. -/
lemma IsRationalValued.neg {G : Type*} {f : G → ℂ} (h : IsRationalValued f) :
    IsRationalValued (-f) := fun g ↦ by
  obtain ⟨q, hq⟩ := h g
  exact ⟨-q, by rw [map_neg, hq]; rfl⟩

/-- Integer scalar multiples of rational-valued functions are rational-valued. -/
lemma IsRationalValued.zsmul {G : Type*} {f : G → ℂ} (h : IsRationalValued f) (n : ℤ) :
    IsRationalValued (n • f) := fun g ↦ by
  obtain ⟨q, hq⟩ := h g
  exact ⟨n * q, by rw [map_mul, hq]; simp [zsmul_eq_mul]⟩

/-- Rational scalar multiples of rational-valued functions are rational-valued. -/
lemma IsRationalValued.qsmul {G : Type*} {f : G → ℂ} (h : IsRationalValued f) (c : ℚ) :
    IsRationalValued ((c : ℂ) • f) := fun g ↦ by
  obtain ⟨q, hq⟩ := h g
  refine ⟨c * q, ?_⟩
  rw [map_mul, hq]
  rfl

section RationalSpan

variable (G : Type*) [Group G] [Finite G]

/-- The $\mathbb{C}$-subspace of complex-valued class functions of $G$ spanned by the
rational-valued characters of $G$. -/
@[expose] noncomputable def rationalCharacterSpan : Submodule ℂ (ClassFunction ℂ G) :=
  Submodule.span ℂ {χ : ClassFunction ℂ G | IsCharacter χ ∧ IsRationalValued χ.1}

variable {G}

/-- Unfolding lemma for `rationalCharacterSpan`. -/
lemma rationalCharacterSpan_def :
    rationalCharacterSpan G =
      Submodule.span ℂ {χ : ClassFunction ℂ G | IsCharacter χ ∧ IsRationalValued χ.1} :=
  rfl

/-- Every rational-valued character lies in `rationalCharacterSpan G`. -/
lemma mem_rationalCharacterSpan_of_isCharacter {χ : ClassFunction ℂ G}
    (hchar : IsCharacter χ) (hrat : IsRationalValued χ.1) :
    χ ∈ rationalCharacterSpan G :=
  Submodule.subset_span ⟨hchar, hrat⟩

end RationalSpan

end RationalValued

section InducedTrivial

variable {G : Type*} [Group G] [Finite G]

/-- The permutation character $(1_H)^G$ obtained by inducing the trivial character $1_H$ of a
subgroup $H \le G$ to $G$. -/
@[expose] noncomputable def indTrivial (H : Subgroup G) : ClassFunction ℂ G :=
  H.indClassFunction (trivialClassFunction H)

/-- Unfolding lemma for `indTrivial`. -/
lemma indTrivial_def (H : Subgroup G) :
    indTrivial H = H.indClassFunction (trivialClassFunction H) :=
  rfl

/-- Evaluating `indTrivial H` at $g \in G$ yields the number of left cosets $q \in G / H$ fixed
by $g$, cast to $\mathbb{C}$. -/
@[simp, grind =]
theorem indTrivial_apply (H : Subgroup G) (g : G) :
    (indTrivial H).1 g = (Nat.card {q : G ⧸ H // g • q = q} : ℂ) := by
  have h1 : trivialClassFunction H =
      ClassFunction.ofFDRep (FDRep.of (Representation.trivial ℂ H ℂ)) := by
    ext x
    simp
  rw [indTrivial, h1, Subgroup.indClassFunction_ofFDRep, ClassFunction.ofFDRep_apply,
    character_indFDRep]
  exact TauCeti.char_ind_trivial ℂ H g

/-- Every induced trivial character $(1_H)^G$ is a genuine character of $G$. -/
theorem indTrivial_isCharacter (H : Subgroup G) : IsCharacter (indTrivial H) :=
  (trivialClassFunction_isCharacter (G := H)).indClassFunction

/-- Every induced trivial character $(1_H)^G$ is rational-valued. -/
theorem indTrivial_isRationalValued (H : Subgroup G) :
    IsRationalValued (indTrivial H).1 := fun g ↦
  ⟨(Nat.card {q : G ⧸ H // g • q = q} : ℚ), by simp⟩

/-- Every induced trivial character $(1_H)^G$ belongs to `rationalCharacterSpan G`. -/
theorem indTrivial_mem_rationalCharacterSpan (H : Subgroup G) :
    indTrivial H ∈ rationalCharacterSpan G :=
  mem_rationalCharacterSpan_of_isCharacter (indTrivial_isCharacter H)
    (indTrivial_isRationalValued H)

/-- Conjugate subgroups induce the same trivial permutation character $(1_H)^G$. -/
theorem indTrivial_eq_of_isConjugate {H₁ H₂ : Subgroup G} (h : Subgroup.IsConjugate H₁ H₂) :
    indTrivial H₁ = indTrivial H₂ := by
  obtain ⟨x, rfl⟩ := Subgroup.isConjugate_iff.mp h
  have halm : H₁.AlmostConjugate (MulAut.conj x • H₁) :=
    Subgroup.almostConjugate_conj_smul x H₁
  rw [Subgroup.almostConjugate_iff_forall_natCard_fixedBy_eq] at halm
  ext g
  simp only [indTrivial_apply]
  exact congrArg (Nat.cast (R := ℂ)) (halm g)

/-- A cyclic subgroup and another subgroup induce the same trivial permutation character
$(1_{H_1})^G = (1_{H_2})^G$ if and only if they are conjugate in $G$. -/
theorem indTrivial_eq_iff_isConjugate_of_isCyclic {H₁ H₂ : Subgroup G}
    (h₁ : IsCyclic H₁) :
    indTrivial H₁ = indTrivial H₂ ↔ Subgroup.IsConjugate H₁ H₂ := by
  refine ⟨fun heq ↦ ?_, indTrivial_eq_of_isConjugate⟩
  have hfixed : ∀ g : G,
      Nat.card (MulAction.fixedBy (G ⧸ H₁) g) = Nat.card (MulAction.fixedBy (G ⧸ H₂) g) := by
    intro g
    have hg := congrFun (congrArg Subtype.val heq) g
    simp only [indTrivial_apply] at hg
    exact Nat.cast_injective (R := ℂ) hg
  have halm : H₁.AlmostConjugate H₂ :=
    Subgroup.almostConjugate_iff_forall_natCard_fixedBy_eq.mpr hfixed
  have hcard : Nat.card H₁ = Nat.card H₂ := halm.natCard_eq
  obtain ⟨x₁, hx₁⟩ := isCyclic_iff_exists_zpowers_eq_top.mp h₁
  have hmem₁ : (x₁ : G) ∈ (ConjClasses.mk (x₁ : G)).carrier ∧ (x₁ : G) ∈ H₁ :=
    ⟨ConjClasses.mem_carrier_mk, x₁.2⟩
  have hnonempty : Nonempty {y : G // y ∈ (ConjClasses.mk (x₁ : G)).carrier ∧ y ∈ H₂} := by
    have hpos : 0 < Nat.card {y : G // y ∈ (ConjClasses.mk (x₁ : G)).carrier ∧ y ∈ H₂} := by
      rw [← (Subgroup.almostConjugate_iff.mp halm) (ConjClasses.mk (x₁ : G))]
      exact Nat.card_pos_iff.mpr ⟨⟨(x₁ : G), hmem₁⟩, inferInstance⟩
    exact (Nat.card_pos_iff.mp hpos).1
  obtain ⟨y, hy_conj, hy_mem⟩ := hnonempty
  obtain ⟨g, hg⟩ := isConj_iff.mp
    (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hy_conj)).symm
  have hconj_mem : (g * (x₁ : G) * g⁻¹) ∈ H₂ := hg ▸ hy_mem
  have hle : MulAut.conj g • H₁ ≤ H₂ := by
    intro z hz
    have hinv : (MulAut.conj g)⁻¹ • z ∈ H₁ :=
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hz
    let w : H₁ := ⟨(MulAut.conj g)⁻¹ • z, hinv⟩
    have hwz : MulAut.conj g (w : G) = z := by
      change (MulAut.conj g) ((MulAut.conj g)⁻¹ • z) = z
      simp [MulAut.smul_def]
      group
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hx₁ ▸ Subgroup.mem_top w)
    have hwk : (w : G) = (x₁ : G) ^ k := by
      have hsub := congrArg Subtype.val hk
      simpa using hsub.symm
    have hmul : MulAut.conj g (w : G) = (g * (x₁ : G) * g⁻¹) ^ k := by
      rw [hwk, map_zpow]
      rfl
    rw [← hwz, hmul]
    exact H₂.zpow_mem hconj_mem k
  have hcard_conj : Nat.card (MulAut.conj g • H₁ : Subgroup G) = Nat.card H₂ := by
    rw [← Subgroup.IsConjugate.card_eq ⟨g, rfl⟩, hcard]
  exact Subgroup.isConjugate_iff.mpr ⟨g, Subgroup.eq_of_le_of_card_ge hle hcard_conj.ge⟩

end InducedTrivial

section CyclicOrbitTypes

variable {G : Type*} [Group G]

/-- An orbit type $o \in \Phi(G)$ is cyclic if its representative subgroups are cyclic. -/
@[expose] def IsCyclicOrbitType (o : OrbitType G) : Prop :=
  Quotient.lift (s := Subgroup.conjSetoid G) (fun H : Subgroup G ↦ IsCyclic H)
    (fun H₁ H₂ h ↦ propext <| by
      obtain ⟨g, rfl⟩ := Subgroup.isConjugate_iff.mp h
      exact ⟨fun h₁ ↦ isCyclic_of_surjective _ (Subgroup.equivSMul (MulAut.conj g) H₁).surjective,
        fun h₂ ↦ isCyclic_of_surjective _
          (Subgroup.equivSMul (MulAut.conj g) H₁).symm.surjective⟩) o

/-- An orbit type `[H]` is cyclic if and only if $H$ is cyclic. -/
@[simp, grind =]
lemma isCyclicOrbitType_mk_iff {H : Subgroup G} :
    IsCyclicOrbitType (OrbitType.mk H) ↔ IsCyclic H :=
  Iff.rfl

variable (G)

/-- The type of conjugacy classes of cyclic subgroups of $G$. -/
@[expose] def CyclicOrbitType : Type _ :=
  {o : OrbitType G // IsCyclicOrbitType o}

variable {G}

/-- Canonical injection from `CyclicOrbitType G` to `OrbitType G`. -/
instance instCoeCyclicOrbitType : Coe (CyclicOrbitType G) (OrbitType G) :=
  ⟨Subtype.val⟩

/-- Fintype instance on `CyclicOrbitType G` for finite $G$. -/
noncomputable instance instFintypeCyclicOrbitType [Finite G] : Fintype (CyclicOrbitType G) := by
  classical
  exact Subtype.fintype (fun o : OrbitType G ↦ IsCyclicOrbitType o)

/-- Construct a `CyclicOrbitType G` from a cyclic subgroup $H \le G$. -/
@[expose] def cyclicOrbitTypeMk (H : Subgroup G) (hH : IsCyclic H) : CyclicOrbitType G :=
  ⟨OrbitType.mk H, isCyclicOrbitType_mk_iff.mpr hH⟩

/-- Unfolding lemma for `cyclicOrbitTypeMk`. -/
lemma cyclicOrbitTypeMk_def (H : Subgroup G) (hH : IsCyclic H) :
    cyclicOrbitTypeMk H hH = ⟨OrbitType.mk H, isCyclicOrbitType_mk_iff.mpr hH⟩ :=
  rfl

/-- Two cyclic subgroups determine the same element of `CyclicOrbitType G` if and only if they
are conjugate in $G$. -/
@[simp, grind =]
lemma cyclicOrbitTypeMk_eq_iff {H₁ H₂ : Subgroup G} (h₁ : IsCyclic H₁) (h₂ : IsCyclic H₂) :
    cyclicOrbitTypeMk H₁ h₁ = cyclicOrbitTypeMk H₂ h₂ ↔ Subgroup.IsConjugate H₁ H₂ := by
  rw [cyclicOrbitTypeMk_def, cyclicOrbitTypeMk_def]
  exact Subtype.ext_iff.trans OrbitType.mk_eq_mk_iff

/-- Every element of `CyclicOrbitType G` is of the form `cyclicOrbitTypeMk H hH`. -/
lemma exists_rep_cyclicOrbitType (o : CyclicOrbitType G) :
    ∃ (H : Subgroup G) (hH : IsCyclic H), cyclicOrbitTypeMk H hH = o := by
  refine ⟨o.1.out, isCyclicOrbitType_mk_iff.mp (by rw [OrbitType.mk_out]; exact o.2), ?_⟩
  exact Subtype.ext (OrbitType.mk_out o.1)

/-- Map sending $g \in G$ to the conjugacy class of the cyclic subgroup $\langle g \rangle$. -/
@[expose] def cyclicOrbitOf (g : G) : CyclicOrbitType G :=
  cyclicOrbitTypeMk (Subgroup.zpowers g) (Subgroup.isCyclic_zpowers g)

/-- Unfolding lemma for `cyclicOrbitOf`. -/
lemma cyclicOrbitOf_def (g : G) :
    cyclicOrbitOf g = cyclicOrbitTypeMk (Subgroup.zpowers g) (Subgroup.isCyclic_zpowers g) :=
  rfl

/-- Two elements have the same `cyclicOrbitOf` if and only if $\langle x \rangle$ and
$\langle y \rangle$ are conjugate in $G$. -/
@[simp, grind =]
lemma cyclicOrbitOf_eq_iff {x y : G} :
    cyclicOrbitOf x = cyclicOrbitOf y ↔
      Subgroup.IsConjugate (Subgroup.zpowers x) (Subgroup.zpowers y) :=
  cyclicOrbitTypeMk_eq_iff _ _

/-- Conjugating an element preserves its cyclic orbit type. -/
@[simp, grind =]
lemma cyclicOrbitOf_conj (g x : G) :
    cyclicOrbitOf (x * g * x⁻¹) = cyclicOrbitOf g := by
  rw [cyclicOrbitOf_eq_iff, Subgroup.isConjugate_iff]
  refine ⟨x⁻¹, ?_⟩
  ext y
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  have hy : (MulAut.conj x⁻¹)⁻¹ • y = x * y * x⁻¹ := by
    simp only [MulAut.smul_def, ← map_inv, inv_inv, MulAut.conj_apply]
  rw [hy]
  simp only [Subgroup.mem_zpowers_iff]
  refine exists_congr fun k ↦ ?_
  have hconj : (x * g * x⁻¹) ^ k = x * g ^ k * x⁻¹ := by
    rw [← MulAut.conj_apply, ← map_zpow, MulAut.conj_apply]
  rw [hconj]
  constructor
  · intro hk
    have hmul := congrArg (fun z ↦ x⁻¹ * z * x) hk
    simpa [mul_assoc] using hmul
  · intro hk
    rw [hk]

/-- Every `o : CyclicOrbitType G` arises as `cyclicOrbitOf g` for some $g \in G$. -/
lemma cyclicOrbitOf_surjective : Function.Surjective (cyclicOrbitOf (G := G)) := by
  intro o
  obtain ⟨H, hH, rfl⟩ := exists_rep_cyclicOrbitType o
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hH
  refine ⟨(x : G), ?_⟩
  have hsub : Subgroup.zpowers (x : G) = H := by
    have h1 : (Subgroup.zpowers x).map H.subtype = Subgroup.zpowers (x : G) := by
      ext y
      simp [Subgroup.mem_zpowers_iff]
    rw [← h1, hx, Subgroup.map_top, H.range_subtype]
  exact (cyclicOrbitTypeMk_eq_iff _ _).mpr (by rw [hsub]; exact Subgroup.isConjugate_refl H)

/-- The equivalence class $\mathcal{C}_o = \{x \in G \mid [\langle x \rangle] = o\}$ associated
to a conjugacy class $o$ of cyclic subgroups. -/
@[expose] def conjZPowersClass (o : CyclicOrbitType G) : Set G :=
  {x : G | cyclicOrbitOf x = o}

/-- Membership in `conjZPowersClass o`. -/
@[simp, grind =]
lemma mem_conjZPowersClass_iff {o : CyclicOrbitType G} {x : G} :
    x ∈ conjZPowersClass o ↔ cyclicOrbitOf x = o :=
  Iff.rfl

/-- The indicator class function $\Phi_o$ of the equivalence class $\mathcal{C}_o$. -/
noncomputable def conjZPowersIndicator (o : CyclicOrbitType G) : ClassFunction ℂ G :=
  ⟨(conjZPowersClass o).indicator (fun _ ↦ 1), by
    rw [ClassFunction.mem_iff]
    intro g h
    classical
    simp only [Set.indicator_apply, mem_conjZPowersClass_iff, cyclicOrbitOf_conj]⟩

/-- Evaluating `conjZPowersIndicator o` at $x \in G$. -/
@[simp, grind =]
lemma conjZPowersIndicator_apply (o : CyclicOrbitType G) [DecidablePred (· ∈ conjZPowersClass o)]
    (x : G) :
    (conjZPowersIndicator o).1 x = if x ∈ conjZPowersClass o then 1 else 0 := by
  classical
  exact Set.indicator_apply (conjZPowersClass o) (fun _ ↦ (1 : ℂ)) x

/-- The cardinality identity $|\mathcal{C}_{[H]}| = |G : N_G(H)| \varphi(|H|)$ for any cyclic
subgroup $H \le G$ of a finite group $G$. -/
theorem card_conjZPowersClass_eq [Finite G] (H : Subgroup G) (hH : IsCyclic H) :
    Nat.card (conjZPowersClass (cyclicOrbitTypeMk H hH)) =
      (Subgroup.normalizer (H : Set G)).index * (Nat.card H).totient := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype H := Fintype.ofFinite H
  have hmem_iff (x : G) : x ∈ conjZPowersClass (cyclicOrbitTypeMk H hH) ↔
      Subgroup.zpowers x ∈ MulAction.orbit (ConjAct G) H := by
    rw [mem_conjZPowersClass_iff, cyclicOrbitOf_def, cyclicOrbitTypeMk_eq_iff,
      Subgroup.isConjugate_iff]
    constructor
    · rintro ⟨g, hg⟩
      rw [TauCeti.mem_orbit_conjAct_iff]
      refine ⟨g⁻¹, ?_⟩
      ext y
      rw [Subgroup.mem_map]
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hz' : z ∈ MulAut.conj g • Subgroup.zpowers x := hg ▸ hz
        simpa [MulAut.conj_apply] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hz'
      · intro hy
        refine ⟨MulAut.conj g y, ?_, by simp [MulAut.conj_apply]; group⟩
        rw [← hg]
        exact Subgroup.smul_mem_pointwise_smul y (MulAut.conj g) (Subgroup.zpowers x) hy
    · intro hK
      obtain ⟨g, hg⟩ := TauCeti.mem_orbit_conjAct_iff.mp hK
      refine ⟨g⁻¹, ?_⟩
      ext y
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      have hy : (MulAut.conj g⁻¹)⁻¹ • y = MulAut.conj g y := by
        simp only [MulAut.smul_def, ← map_inv, inv_inv, MulAut.conj_apply]
      rw [hy, ← hg, Subgroup.mem_map]
      constructor
      · rintro ⟨z, hz, hzy⟩
        have hze : z = y := (MulAut.conj g).injective hzy
        exact hze ▸ hz
      · intro hyK
        exact ⟨y, hyK, rfl⟩
  let e_sigma : conjZPowersClass (cyclicOrbitTypeMk H hH) ≃
      Σ K : MulAction.orbit (ConjAct G) H, {x : G // Subgroup.zpowers x = K.1} :=
    { toFun x := ⟨⟨Subgroup.zpowers x.1, (hmem_iff x.1).mp x.2⟩, ⟨x.1, rfl⟩⟩
      invFun p := ⟨p.2.1, (hmem_iff p.2.1).mpr (p.2.2.symm ▸ p.1.2)⟩
      left_inv x := Subtype.ext rfl
      right_inv p := by
        rcases p with ⟨⟨K, hK⟩, ⟨x, hx⟩⟩
        dsimp only at hx
        subst hx
        rfl }
  have hfiber (K : MulAction.orbit (ConjAct G) H) :
      Nat.card {x : G // Subgroup.zpowers x = K.1} = (Nat.card H).totient := by
    obtain ⟨g, hg⟩ := TauCeti.mem_orbit_conjAct_iff.mp K.2
    let e_conj : {x : G // Subgroup.zpowers x = K.1} ≃ {x : G // Subgroup.zpowers x = H} :=
      { toFun x := ⟨(MulAut.conj g)⁻¹ x.1, by
          ext y
          simp only [Subgroup.mem_zpowers_iff]
          have hmap : MulAut.conj g y ∈ K.1 ↔ y ∈ H := by
            rw [← hg, Subgroup.mem_map]
            exact ⟨fun ⟨z, hz, hzy⟩ ↦ ((MulAut.conj g).injective hzy) ▸ hz,
              fun hy ↦ ⟨y, hy, rfl⟩⟩
          have hxK : MulAut.conj g y ∈ K.1 ↔ MulAut.conj g y ∈ Subgroup.zpowers x.1 :=
            (SetLike.ext_iff.mp x.2 (MulAut.conj g y)).symm
          rw [← hmap, hxK, Subgroup.mem_zpowers_iff]
          refine exists_congr fun k ↦ ?_
          have hpow : ((MulAut.conj g)⁻¹ x.1) ^ k = (MulAut.conj g)⁻¹ (x.1 ^ k) :=
            (map_zpow (MulAut.conj g)⁻¹ x.1 k).symm
          rw [hpow]
          constructor
          · intro hk
            rw [← hk]
            simp [MulAut.conj_apply]
            group
          · intro hk
            rw [hk]
            simp [MulAut.conj_apply]
            group⟩
        invFun y := ⟨MulAut.conj g y.1, by
          rw [← hg]
          ext w
          simp only [Subgroup.mem_zpowers_iff, Subgroup.mem_map]
          have hyH : y.1 ∈ H := (SetLike.ext_iff.mp y.2 y.1).mp (Subgroup.mem_zpowers y.1)
          constructor
          · rintro ⟨k, hk⟩
            refine ⟨y.1 ^ k, H.zpow_mem hyH k, ?_⟩
            rw [map_zpow]
            exact hk
          · rintro ⟨z, hz, rfl⟩
            obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp
              ((SetLike.ext_iff.mp y.2 z).mpr hz)
            exact ⟨k, (map_zpow (MulAut.conj g) y.1 k).symm⟩⟩
        left_inv x := Subtype.ext (by simp; group)
        right_inv y := Subtype.ext (by simp; group) }
    have hgens : {x : G // Subgroup.zpowers x = H} ≃ {x : H // orderOf x = Nat.card H} :=
      { toFun x := ⟨⟨x.1, (SetLike.ext_iff.mp x.2 x.1).mp (Subgroup.mem_zpowers x.1)⟩, by
          have hord : orderOf (⟨x.1, (SetLike.ext_iff.mp x.2 x.1).mp
              (Subgroup.mem_zpowers x.1)⟩ : H) = orderOf x.1 :=
            (Subgroup.orderOf_coe _).symm
          rw [hord, ← Nat.card_zpowers, x.2]⟩
        invFun y := ⟨y.1.1, by
          have hle : Subgroup.zpowers y.1.1 ≤ H := Subgroup.zpowers_le.mpr y.1.2
          have hcard : Nat.card (Subgroup.zpowers y.1.1) = Nat.card H := by
            rw [Nat.card_zpowers, Subgroup.orderOf_coe y.1, y.2]
          exact Subgroup.eq_of_le_of_card_ge hle hcard.ge⟩
        left_inv x := Subtype.ext rfl
        right_inv y := Subtype.ext (Subtype.ext rfl) }
    rw [Nat.card_congr e_conj, Nat.card_congr hgens, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsCyclic.card_orderOf_eq_totient dvd_rfl
  rw [Nat.card_congr e_sigma, Nat.card_sigma]
  have hsum : (∑ K : MulAction.orbit (ConjAct G) H,
      Nat.card {x : G // Subgroup.zpowers x = K.1}) =
      Fintype.card (MulAction.orbit (ConjAct G) H) * (Nat.card H).totient := by
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hsum, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    ← Subgroup.index_normalizer_eq_ncard_orbit]

end CyclicOrbitTypes

section RationalIntegralityAndInvariance

variable {G : Type*} [Group G] [Finite G]

/-- Every value of a rational-valued virtual character of a finite group is an integer. -/
theorem exists_intCast_of_mem_virtualCharacters_isRationalValued {f : G → ℂ}
    (hf : f ∈ virtualCharacters ℂ G) (hrat : IsRationalValued f) (g : G) :
    ∃ m : ℤ, f g = (m : ℂ) := by
  obtain ⟨A, B, hAB⟩ := exists_eq_character_sub_character hf
  obtain ⟨q, hq⟩ := hrat g
  have hfg : f g = A.character g - B.character g := by rw [hAB, Pi.sub_apply]
  have hint : IsIntegral ℤ (f g) := by
    rw [hfg]
    exact (A.isIntegral_character g).sub (B.isIntegral_character g)
  rw [← hq] at hint
  have hintQ : IsIntegral ℤ q := hint.tower_bot (algebraMap ℚ ℂ).injective
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
  exact ⟨m, by rw [← hq, ← hm]; simp⟩

/-- A rational-valued virtual character takes equal values on two elements generating the same
cyclic subgroup. -/
theorem apply_eq_of_zpowers_eq_of_isRationalValued {f : G → ℂ}
    (hf : f ∈ virtualCharacters ℂ G) (hrat : IsRationalValued f) {x y : G}
    (hxy : Subgroup.zpowers x = Subgroup.zpowers y) : f x = f y := by
  have hx_mem : x ∈ Submonoid.powers y :=
    mem_powers_iff_mem_zpowers.mpr (hxy ▸ Subgroup.mem_zpowers x)
  obtain ⟨j, hj⟩ := hx_mem
  have hj' : y ^ j = x := hj
  subst hj'
  have hord : orderOf (y ^ j) = orderOf y := by
    rw [← Nat.card_zpowers, hxy, Nat.card_zpowers]
  have hcop : (orderOf y).Coprime j := by
    rw [orderOf_pow] at hord
    exact Nat.coprime_iff_gcd_eq_one.mpr <|
      (Nat.div_eq_self.mp hord).resolve_left (orderOf_pos y).ne'
  let d : ℕ := orderOf y
  have hd_pos : 0 < d := orderOf_pos y
  have : NeZero d := ⟨hd_pos.ne'⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd_pos.ne'
  let L := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  have hcyc : IsCyclotomicExtension {d} ℚ L :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin d ℚ ℂ L hζ).mpr rfl
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {d} ℚ L
  let ζL : L := ⟨ζ, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ)⟩
  have hζL : IsPrimitiveRoot ζL d := hζ.of_map_of_injective (algebraMap L ℂ).injective
  obtain ⟨σ, hσ⟩ := hζL.exists_algEquiv_apply_eq_pow_of_coprime hcop
    (Polynomial.cyclotomic.irreducible_rat hd_pos)
  obtain ⟨A, B, hAB⟩ := exists_eq_character_sub_character hf
  have hpowA : (A.ρ y) ^ d = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hpowB : (B.ρ y) ^ d = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hmemL : ∀ μ : ℂ, μ ^ d = 1 → μ ∈ L := by
    intro μ hμ
    obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ
    exact pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζ)) k
  have hσ_root : ∀ μ : ℂ, (hμ : μ ^ d = 1) →
      (σ ⟨μ, hmemL μ hμ⟩ : ℂ) = μ ^ j := by
    intro μ hμ
    have hpowL : (⟨μ, hmemL μ hμ⟩ : L) ^ d = 1 := Subtype.ext (by simpa using hμ)
    have hmap := hζL.map_eq_pow σ.toAlgHom.toRingHom hσ hpowL
    exact congrArg Subtype.val hmap
  classical
  let EA := (Module.End.finite_hasEigenvalue (A.ρ y)).toFinset
  let EB := (Module.End.finite_hasEigenvalue (B.ρ y)).toFinset
  have hEA_pow : ∀ μ ∈ EA, μ ^ d = 1 := fun μ hμ ↦
    Module.End.pow_eq_one_of_hasEigenvalue hpowA
      ((Module.End.finite_hasEigenvalue (A.ρ y)).mem_toFinset.mp hμ)
  have hEB_pow : ∀ μ ∈ EB, μ ^ d = 1 := fun μ hμ ↦
    Module.End.pow_eq_one_of_hasEigenvalue hpowB
      ((Module.End.finite_hasEigenvalue (B.ρ y)).mem_toFinset.mp hμ)
  let αA : L := ∑ μ : EA,
    (Module.finrank ℂ (Module.End.eigenspace (A.ρ y) μ.1) : L) *
      ⟨μ.1, hmemL μ.1 (hEA_pow μ.1 μ.2)⟩
  let αB : L := ∑ μ : EB,
    (Module.finrank ℂ (Module.End.eigenspace (B.ρ y) μ.1) : L) *
      ⟨μ.1, hmemL μ.1 (hEB_pow μ.1 μ.2)⟩
  have hαA : (αA : ℂ) = A.character y := by
    have htr := Module.End.trace_pow_eq_sum_eigenvalue_pow
      (k := ℂ) (f := A.ρ y) (Nat.cast_ne_zero.mpr hd_pos.ne') hpowA 1
    simp only [pow_one] at htr
    have htr' : A.character y =
        ∑ μ ∈ EA, (Module.finrank ℂ (Module.End.eigenspace (A.ρ y) μ) : ℂ) * μ := htr
    rw [htr', ← Finset.sum_attach EA]
    simp [αA]
  have hαB : (αB : ℂ) = B.character y := by
    have htr := Module.End.trace_pow_eq_sum_eigenvalue_pow
      (k := ℂ) (f := B.ρ y) (Nat.cast_ne_zero.mpr hd_pos.ne') hpowB 1
    simp only [pow_one] at htr
    have htr' : B.character y =
        ∑ μ ∈ EB, (Module.finrank ℂ (Module.End.eigenspace (B.ρ y) μ) : ℂ) * μ := htr
    rw [htr', ← Finset.sum_attach EB]
    simp [αB]
  have hσαA : (σ αA : ℂ) = A.character (y ^ j) := by
    have htr := Module.End.trace_pow_eq_sum_eigenvalue_pow
      (k := ℂ) (f := A.ρ y) (Nat.cast_ne_zero.mpr hd_pos.ne') hpowA j
    rw [← map_pow] at htr
    have htr' : A.character (y ^ j) =
        ∑ μ ∈ EA, (Module.finrank ℂ (Module.End.eigenspace (A.ρ y) μ) : ℂ) * μ ^ j := htr
    rw [htr', ← Finset.sum_attach EA]
    change (algebraMap L ℂ) (σ αA) = _
    simp only [αA, map_sum, map_mul, map_natCast]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    exact congrArg (_ * ·) (hσ_root μ.1 (hEA_pow μ.1 μ.2))
  have hσαB : (σ αB : ℂ) = B.character (y ^ j) := by
    have htr := Module.End.trace_pow_eq_sum_eigenvalue_pow
      (k := ℂ) (f := B.ρ y) (Nat.cast_ne_zero.mpr hd_pos.ne') hpowB j
    rw [← map_pow] at htr
    have htr' : B.character (y ^ j) =
        ∑ μ ∈ EB, (Module.finrank ℂ (Module.End.eigenspace (B.ρ y) μ) : ℂ) * μ ^ j := htr
    rw [htr', ← Finset.sum_attach EB]
    change (algebraMap L ℂ) (σ αB) = _
    simp only [αB, map_sum, map_mul, map_natCast]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    exact congrArg (_ * ·) (hσ_root μ.1 (hEB_pow μ.1 μ.2))
  obtain ⟨q, hq⟩ := hrat y
  have hdiff_coe : ((αA - αB : L) : ℂ) = ((algebraMap ℚ L q : L) : ℂ) := by
    change (αA : ℂ) - (αB : ℂ) = algebraMap ℚ ℂ q
    rw [hαA, hαB, ← Pi.sub_apply, ← hAB, ← hq]
  have hdiff : αA - αB = algebraMap ℚ L q := (algebraMap L ℂ).injective hdiff_coe
  have hσdiff : σ αA - σ αB = algebraMap ℚ L q := by
    rw [← map_sub, hdiff, σ.commutes q]
  have hres := congrArg (algebraMap L ℂ) hσdiff
  change (σ αA : ℂ) - (σ αB : ℂ) = algebraMap ℚ ℂ q at hres
  rw [hσαA, hσαB, ← Pi.sub_apply, ← hAB, hq] at hres
  exact hres

/-- A rational-valued virtual character takes equal values on elements $x, y \in G$ whose cyclic
subgroups $\langle x \rangle$ and $\langle y \rangle$ are conjugate in $G$. -/
theorem apply_eq_of_isConjugate_zpowers_of_isRationalValued {f : G → ℂ}
    (hf : f ∈ virtualCharacters ℂ G) (hrat : IsRationalValued f) {x y : G}
    (hxy : Subgroup.IsConjugate (Subgroup.zpowers x) (Subgroup.zpowers y)) : f x = f y := by
  obtain ⟨g, hg⟩ := Subgroup.isConjugate_iff.mp hxy
  have hconj : Subgroup.zpowers (g * x * g⁻¹) = Subgroup.zpowers y := by
    rw [← hg]
    ext z
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    have hz : (MulAut.conj g)⁻¹ • z = g⁻¹ * z * g := by
      simp [MulAut.smul_def]
    rw [hz]
    simp only [Subgroup.mem_zpowers_iff]
    refine exists_congr fun k ↦ ?_
    have hmul : (g * x * g⁻¹) ^ k = g * x ^ k * g⁻¹ := by
      rw [← MulAut.conj_apply, ← map_zpow, MulAut.conj_apply]
    rw [hmul]
    constructor
    · intro hk
      rw [← hk]
      group
    · intro hk
      rw [hk]
      group
  have h1 := apply_eq_of_zpowers_eq_of_isRationalValued hf hrat hconj
  have hcf : f ∈ ClassFunction ℂ G := virtualCharacters_le_classFunction hf
  have h2 : f (g * x * g⁻¹) = f x := ClassFunction.mem_iff.mp hcf x g
  rw [← h2, h1]

/-- Every rational-valued virtual character (and in particular every rational-valued character) is
an integer linear combination of the indicator functions $\Phi_o$ as $o$ runs over the conjugacy
classes of cyclic subgroups of $G$. -/
theorem exists_int_comb_conjZPowersIndicator {f : ClassFunction ℂ G}
    (hf : (f : G → ℂ) ∈ virtualCharacters ℂ G) (hrat : IsRationalValued f.1) :
    ∃ m : CyclicOrbitType G → ℤ,
      f = ∑ o : CyclicOrbitType G, (m o : ℂ) • conjZPowersIndicator o := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hex : ∀ o : CyclicOrbitType G, ∃ m : ℤ, ∀ x ∈ conjZPowersClass o, f.1 x = (m : ℂ) := by
    intro o
    obtain ⟨y, hy⟩ := cyclicOrbitOf_surjective o
    obtain ⟨m, hm⟩ := exists_intCast_of_mem_virtualCharacters_isRationalValued hf hrat y
    refine ⟨m, fun x hx ↦ ?_⟩
    rw [mem_conjZPowersClass_iff, ← hy, cyclicOrbitOf_eq_iff] at hx
    rw [apply_eq_of_isConjugate_zpowers_of_isRationalValued hf hrat hx, hm]
  choose m hm using hex
  refine ⟨m, ?_⟩
  ext x
  rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single (cyclicOrbitOf x)]
  · rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, conjZPowersIndicator_apply,
      ite_eq_left (mem_conjZPowersClass_iff.mpr rfl), mul_one]
    exact hm (cyclicOrbitOf x) x rfl
  · intro o _ ho
    rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, conjZPowersIndicator_apply,
      ite_eq_right (fun hx ↦ ho (mem_conjZPowersClass_iff.mp hx).symm), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ (cyclicOrbitOf x)) h

end RationalIntegralityAndInvariance

end Papers.arxiv_2601_12185
