module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarou Jin, Yanyong Hong, "Solvability and
   nilpotency of transposed Novikov-Poisson algebras", arXiv:2607.00323,
   https://arxiv.org/abs/2607.00323. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_00323/README.md.
-/

public import Papers.arxiv_2607_00323.TransposedNovikovPoisson

/-!
# Metatriviality and Itô's Theorem for Transposed Novikov–Poisson Algebras

Formalization of Section 4 of *Solvability and nilpotency of transposed Novikov-Poisson algebras*
(`arXiv:2607.00323`, `Jin-Hong-3-7-1-Final.tex`) under standard Lean
axioms:

1. **Metatriviality and equivalent characterizations**:
   - `IsMetatrivial`: `P` is an extension `0 → V₁ → P → V₂ → 0` of abelian transposed
     Novikov–Poisson algebras.
   - `IsAbelianSubmodule` and `isAbelian_subalgebra_iff`: submodule-level abelianness matching
     `Dialgebra.IsAbelian` on the induced subalgebra.
   - `metatrivial_tfae` and `metatrivial_iff_isAbelian_square_subalgebra`: equivalence between
     metatriviality, solvability together with vanishing of all fourfold mixed products, and
     abelianness of `P² = Dialgebra.mulSubmodule R ⊤ ⊤`.
2. **Itô's theorem for transposed Novikov–Poisson algebras**:
   - `ito_metatrivial`: if `P = A + B` for two abelian subalgebras `A, B`, then `P` is
     metatrivial, using the fourfold Novikov product identity
     `LeftNovikovAlgebra.ito_four_mul_eq_zero` on `Dialgebra.NovikovPart R P` together with the
     transposed compatibility axioms.
   - Direct corollaries `ito_derivedSeries_two_eq_bot` (`P^{(2)} = ⊥`) and `ito_isSolvable`.
3. **Two-dimensional separation example**:
   - `Example44 K` (`K × K` over any field `K` with `2` invertible, trivial `⋆` product, and
     `(x₀, x₁) ⋄ (y₀, y₁) = (0, x₀ * y₁)`), showing that `P = K(1, 0) + K(0, 1)` is a sum of two
     abelian subalgebras, hence metatrivial and solvable, yet not nilpotent.

## Main declarations

- `Papers.arxiv_2607_00323.TransposedNovikovPoisson.IsMetatrivial`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.isMetatrivial_def`
- `Papers.arxiv_2607_00323.TransposedNovikovPoisson.IsAbelianSubmodule`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.isAbelianSubmodule_def`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.isAbelian_subalgebra_iff`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.metatrivial_tfae`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.metatrivial_iff_isAbelian_square_subalgebra`
- `Papers.arxiv_2607_00323.TransposedNovikovPoisson.ito_metatrivial`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.ito_derivedSeries_two_eq_bot`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.ito_isSolvable`
- `Papers.arxiv_2607_00323.TransposedNovikovPoisson.Example44`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.example44_isMetatrivial`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.example44_isSolvable`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.example44_not_isNilpotent`

## Source correspondence

- `Jin-Hong-3-7-1-Final.tex` (compiled body, Section 4):
  - Definition 4.1: `IsMetatrivial`.
  - Proposition 4.2: `metatrivial_tfae`,
    `metatrivial_iff_isAbelian_square_subalgebra`.
  - Theorem 4.3: `ito_metatrivial`, `ito_derivedSeries_two_eq_bot`,
    `ito_isSolvable`.
  - Example 4.4: `Example44`, `example44_span_fst_isAbelianSubmodule`,
    `example44_span_snd_isAbelianSubmodule`, `example44_span_sup_eq_top`,
    `example44_isMetatrivial`, `example44_isSolvable`, `example44_not_isNilpotent`.

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2607_00323

open scoped Dialgebra

namespace TransposedNovikovPoisson

/-! ### 1. Metatriviality and Proposition on equivalent characterizations -/

section Metatriviality

/-- A transposed Novikov–Poisson algebra `P` is *metatrivial* (or strongly metabelian) if it sits
in a short exact sequence `0 → V₁ → P → V₂ → 0` of dialgebra morphisms between abelian transposed
Novikov–Poisson algebras `V₁` and `V₂`. -/
def IsMetatrivial (R : Type*) (P : Type u) [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] : Prop :=
  ∃ (V₁ : Type u) (_ : AddCommGroup V₁) (_ : Module R V₁) (_ : Dialgebra R V₁)
      (_ : TransposedNovikovPoisson R V₁)
    (V₂ : Type u) (_ : AddCommGroup V₂) (_ : Module R V₂) (_ : Dialgebra R V₂)
      (_ : TransposedNovikovPoisson R V₂)
    (i : Dialgebra.Hom R V₁ P) (π : Dialgebra.Hom R P V₂),
    Dialgebra.IsAbelian R V₁ ∧ Dialgebra.IsAbelian R V₂ ∧
      Function.Injective i ∧ Function.Surjective π ∧ i.range = π.ker

/-- Definitional unfolding of `IsMetatrivial`. -/
theorem isMetatrivial_def (R : Type*) (P : Type u) [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] :
    IsMetatrivial R P =
      (∃ (V₁ : Type u) (_ : AddCommGroup V₁) (_ : Module R V₁) (_ : Dialgebra R V₁)
          (_ : TransposedNovikovPoisson R V₁)
        (V₂ : Type u) (_ : AddCommGroup V₂) (_ : Module R V₂) (_ : Dialgebra R V₂)
          (_ : TransposedNovikovPoisson R V₂)
        (i : Dialgebra.Hom R V₁ P) (π : Dialgebra.Hom R P V₂),
        Dialgebra.IsAbelian R V₁ ∧ Dialgebra.IsAbelian R V₂ ∧
          Function.Injective i ∧ Function.Surjective π ∧ i.range = π.ker) :=
  rfl

/-- An `R`-submodule `A` of a dialgebra `P` is *abelian* if `x ⋆ y = 0` and `x ⋄ y = 0` for all
`x, y ∈ A`. -/
def IsAbelianSubmodule (R : Type*) {P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] (A : Submodule R P) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ⋆[R] y = 0 ∧ x ⋄[R] y = 0

/-- Definitional unfolding of `IsAbelianSubmodule`. -/
theorem isAbelianSubmodule_def (R : Type*) {P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] (A : Submodule R P) :
    IsAbelianSubmodule R A = (∀ x ∈ A, ∀ y ∈ A, x ⋆[R] y = 0 ∧ x ⋄[R] y = 0) :=
  rfl

/-- Every abelian submodule of a dialgebra is automatically a subalgebra. -/
theorem IsAbelianSubmodule.isSubalgebra {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] {A : Submodule R P} (hA : IsAbelianSubmodule R A) :
    Dialgebra.IsSubalgebra R A := fun x hx y hy ↦ by
  rw [(hA x hx y hy).1, (hA x hx y hy).2]
  exact ⟨A.zero_mem, A.zero_mem⟩

/-- An `R`-submodule `A` is abelian iff `Dialgebra.mulSubmodule R A A = ⊥`. -/
@[simp, grind =] theorem isAbelianSubmodule_iff_mulSubmodule_eq_bot (R : Type*) {P : Type*}
    [CommRing R] [AddCommGroup P] [Module R P] [Dialgebra R P] (A : Submodule R P) :
    IsAbelianSubmodule R A ↔ Dialgebra.mulSubmodule R A A = ⊥ := by
  rw [isAbelianSubmodule_def, eq_bot_iff, Dialgebra.mulSubmodule_le_iff]
  simp only [Submodule.mem_bot]

/-- A subalgebra `A` of a dialgebra `P` is abelian as a dialgebra iff it satisfies
`IsAbelianSubmodule R A`. -/
theorem isAbelian_subalgebra_iff (R : Type*) {P : Type*} [CommRing R] [AddCommGroup P]
    [Module R P] [Dialgebra R P] {A : Submodule R P} (hA : Dialgebra.IsSubalgebra R A) :
    let _ := Dialgebra.subalgebraDialgebra R hA
    Dialgebra.IsAbelian R ↥A ↔ IsAbelianSubmodule R A := by
  dsimp only
  let _ := Dialgebra.subalgebraDialgebra R hA
  rw [Dialgebra.isAbelian_def, isAbelianSubmodule_def]
  refine ⟨fun h x hx y hy ↦ ?_, fun h x y ↦ ?_⟩
  · have hxy := h ⟨x, hx⟩ ⟨y, hy⟩
    rw [Subtype.ext_iff, Subtype.ext_iff,
      Dialgebra.subalgebra_dotMul_val, Dialgebra.subalgebra_circMul_val] at hxy
    exact hxy
  · have hxy := h x.1 x.2 y.1 y.2
    exact ⟨Subtype.ext (by rw [Dialgebra.subalgebra_dotMul_val]; exact hxy.1),
      Subtype.ext (by rw [Dialgebra.subalgebra_circMul_val]; exact hxy.2)⟩

private theorem isAbelianSubmodule_mulSubmodule_top_of_four_mul {R P : Type*} [CommRing R]
    [AddCommGroup P] [Module R P] [Dialgebra R P]
    (hfour : ∀ op₁ ∈ ({Dialgebra.dotMul R, Dialgebra.circMul R} : Set (P → P → P)),
      ∀ op₂ ∈ ({Dialgebra.dotMul R, Dialgebra.circMul R} : Set (P → P → P)),
        ∀ op₃ ∈ ({Dialgebra.dotMul R, Dialgebra.circMul R} : Set (P → P → P)),
          ∀ c₁ c₂ c₃ c₄ : P, op₂ (op₁ c₁ c₂) (op₃ c₃ c₄) = 0) :
    IsAbelianSubmodule R (Dialgebra.mulSubmodule R (⊤ : Submodule R P) ⊤) := by
  let M := Dialgebra.mulSubmodule R (⊤ : Submodule R P) ⊤
  have hgen : ∀ (op₁ : P → P → P),
      op₁ ∈ ({Dialgebra.dotMul R, Dialgebra.circMul R} : Set (P → P → P)) →
      ∀ c₁ c₂ : P, ∀ y ∈ M, op₁ c₁ c₂ ⋆[R] y = 0 ∧ op₁ c₁ c₂ ⋄[R] y = 0 := by
    intro op₁ hop₁ c₁ c₂
    have hdot : M ≤ (⊥ : Submodule R P).comap (Dialgebra.dotLeft R (op₁ c₁ c₂)) := by
      rw [show M = Dialgebra.dotSubmodule R (⊤ : Submodule R P) ⊤ ⊔
            Dialgebra.circSubmodule R (⊤ : Submodule R P) ⊤ from
          Dialgebra.mulSubmodule_eq_dotSubmodule_sup_circSubmodule R ⊤ ⊤,
        sup_le_iff]
      refine ⟨Dialgebra.dotSubmodule_le_iff.mpr fun c₃ _ c₄ _ ↦ ?_,
        Dialgebra.circSubmodule_le_iff.mpr fun c₃ _ c₄ _ ↦ ?_⟩
      · simp only [Submodule.mem_comap, Dialgebra.dotLeft_apply, Submodule.mem_bot]
        exact hfour op₁ hop₁ (Dialgebra.dotMul R) (by simp) (Dialgebra.dotMul R) (by simp)
          c₁ c₂ c₃ c₄
      · simp only [Submodule.mem_comap, Dialgebra.dotLeft_apply, Submodule.mem_bot]
        exact hfour op₁ hop₁ (Dialgebra.dotMul R) (by simp) (Dialgebra.circMul R) (by simp)
          c₁ c₂ c₃ c₄
    have hcirc : M ≤ (⊥ : Submodule R P).comap (Dialgebra.circLeft R (op₁ c₁ c₂)) := by
      rw [show M = Dialgebra.dotSubmodule R (⊤ : Submodule R P) ⊤ ⊔
            Dialgebra.circSubmodule R (⊤ : Submodule R P) ⊤ from
          Dialgebra.mulSubmodule_eq_dotSubmodule_sup_circSubmodule R ⊤ ⊤,
        sup_le_iff]
      refine ⟨Dialgebra.dotSubmodule_le_iff.mpr fun c₃ _ c₄ _ ↦ ?_,
        Dialgebra.circSubmodule_le_iff.mpr fun c₃ _ c₄ _ ↦ ?_⟩
      · simp only [Submodule.mem_comap, Dialgebra.circLeft_apply, Submodule.mem_bot]
        exact hfour op₁ hop₁ (Dialgebra.circMul R) (by simp) (Dialgebra.dotMul R) (by simp)
          c₁ c₂ c₃ c₄
      · simp only [Submodule.mem_comap, Dialgebra.circLeft_apply, Submodule.mem_bot]
        exact hfour op₁ hop₁ (Dialgebra.circMul R) (by simp) (Dialgebra.circMul R) (by simp)
          c₁ c₂ c₃ c₄
    intro y hy
    exact ⟨(Submodule.mem_bot R).mp (hdot hy), (Submodule.mem_bot R).mp (hcirc hy)⟩
  rw [isAbelianSubmodule_def]
  intro x hx y hy
  have hx1 : x ∈ (⊥ : Submodule R P).comap (Dialgebra.dotRight R y) := by
    have hle : M ≤ (⊥ : Submodule R P).comap (Dialgebra.dotRight R y) := by
      rw [show M = Dialgebra.dotSubmodule R (⊤ : Submodule R P) ⊤ ⊔
            Dialgebra.circSubmodule R (⊤ : Submodule R P) ⊤ from
          Dialgebra.mulSubmodule_eq_dotSubmodule_sup_circSubmodule R ⊤ ⊤,
        sup_le_iff]
      refine ⟨Dialgebra.dotSubmodule_le_iff.mpr fun c₁ _ c₂ _ ↦ ?_,
        Dialgebra.circSubmodule_le_iff.mpr fun c₁ _ c₂ _ ↦ ?_⟩
      · simp only [Submodule.mem_comap, Dialgebra.dotRight_apply, Submodule.mem_bot]
        exact (hgen (Dialgebra.dotMul R) (by simp) c₁ c₂ y hy).1
      · simp only [Submodule.mem_comap, Dialgebra.dotRight_apply, Submodule.mem_bot]
        exact (hgen (Dialgebra.circMul R) (by simp) c₁ c₂ y hy).1
    exact hle hx
  have hx2 : x ∈ (⊥ : Submodule R P).comap (Dialgebra.circRight R y) := by
    have hle : M ≤ (⊥ : Submodule R P).comap (Dialgebra.circRight R y) := by
      rw [show M = Dialgebra.dotSubmodule R (⊤ : Submodule R P) ⊤ ⊔
            Dialgebra.circSubmodule R (⊤ : Submodule R P) ⊤ from
          Dialgebra.mulSubmodule_eq_dotSubmodule_sup_circSubmodule R ⊤ ⊤,
        sup_le_iff]
      refine ⟨Dialgebra.dotSubmodule_le_iff.mpr fun c₁ _ c₂ _ ↦ ?_,
        Dialgebra.circSubmodule_le_iff.mpr fun c₁ _ c₂ _ ↦ ?_⟩
      · simp only [Submodule.mem_comap, Dialgebra.circRight_apply, Submodule.mem_bot]
        exact (hgen (Dialgebra.dotMul R) (by simp) c₁ c₂ y hy).2
      · simp only [Submodule.mem_comap, Dialgebra.circRight_apply, Submodule.mem_bot]
        exact (hgen (Dialgebra.circMul R) (by simp) c₁ c₂ y hy).2
    exact hle hx
  exact ⟨(Submodule.mem_bot R).mp hx1, (Submodule.mem_bot R).mp hx2⟩

/-- The square `P² = Dialgebra.mulSubmodule R ⊤ ⊤` is a dialgebra subalgebra of `P`. -/
theorem isSubalgebra_mulSubmodule_top (R P : Type*) [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] :
    Dialgebra.IsSubalgebra R (Dialgebra.mulSubmodule R (⊤ : Submodule R P) ⊤) :=
  (Dialgebra.isSubalgebra_iff R _).mpr (Dialgebra.mulSubmodule_mono le_top le_top)

/-- Equivalent characterizations of metatriviality for a transposed Novikov–Poisson algebra over a
commutative ring with `2` invertible: `P` is metatrivial iff `P` is solvable and every fourfold
mixed product vanishes iff `P² = Dialgebra.mulSubmodule R ⊤ ⊤` is an abelian submodule. -/
theorem metatrivial_tfae (R P : Type*) [CommRing R] [Invertible (2 : R)] [AddCommGroup P]
    [Module R P] [Dialgebra R P] [TransposedNovikovPoisson R P] :
    List.TFAE
      [IsMetatrivial R P,
       Dialgebra.IsSolvable R P ⊤ ∧
         ∀ op₁ ∈ ({Dialgebra.dotMul R, Dialgebra.circMul R} : Set (P → P → P)),
           ∀ op₂ ∈ ({Dialgebra.dotMul R, Dialgebra.circMul R} : Set (P → P → P)),
             ∀ op₃ ∈ ({Dialgebra.dotMul R, Dialgebra.circMul R} : Set (P → P → P)),
               ∀ c₁ c₂ c₃ c₄ : P, op₂ (op₁ c₁ c₂) (op₃ c₃ c₄) = 0,
       IsAbelianSubmodule R (Dialgebra.mulSubmodule R (⊤ : Submodule R P) ⊤)] := by
  tfae_have 1 → 2 := by
    rintro ⟨V₁, _, _, _, _, V₂, _, _, _, _, i, π, hV₁, hV₂, _, _, hex⟩
    have hker : Dialgebra.derivedSeries R P ⊤ 1 ≤ i.range := by
      rw [Dialgebra.derivedSeries_succ, Dialgebra.derivedSeries_zero, hex,
        Dialgebra.mulSubmodule_le_iff]
      intro x _ y _
      rw [Dialgebra.Hom.mem_ker, Dialgebra.Hom.mem_ker, π.map_dot, π.map_circ,
        Dialgebra.isAbelian_def] at *
      · exact ⟨(hV₂ (π x) (π y)).1, (hV₂ (π x) (π y)).2⟩
    have hder2 : Dialgebra.derivedSeries R P ⊤ 2 = ⊥ := by
      rw [Dialgebra.derivedSeries_succ, eq_bot_iff, Dialgebra.mulSubmodule_le_iff]
      intro x hx y hy
      rcases (Dialgebra.Hom.mem_range i).mp (hker hx) with ⟨u, rfl⟩
      rcases (Dialgebra.Hom.mem_range i).mp (hker hy) with ⟨v, rfl⟩
      rw [Dialgebra.isAbelian_def] at hV₁
      rw [← i.map_dot, ← i.map_circ, (hV₁ u v).1, (hV₁ u v).2, i.map_zero]
      exact ⟨(Submodule.mem_bot R).mpr rfl, (Submodule.mem_bot R).mpr rfl⟩
    refine ⟨⟨2, hder2⟩, fun op₁ hop₁ op₂ hop₂ op₃ hop₃ c₁ c₂ c₃ c₄ ↦ ?_⟩
    have hmem : ∀ op ∈ ({Dialgebra.dotMul R, Dialgebra.circMul R} : Set (P → P → P)),
        ∀ a b : P, op a b ∈ Dialgebra.derivedSeries R P ⊤ 1 := fun op hop a b ↦ by
      rw [Dialgebra.derivedSeries_succ, Dialgebra.derivedSeries_zero]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
      rcases hop with rfl | rfl
      · exact Dialgebra.dotMul_mem_mulSubmodule Submodule.mem_top Submodule.mem_top
      · exact Dialgebra.circMul_mem_mulSubmodule Submodule.mem_top Submodule.mem_top
    have h1 := hmem op₁ hop₁ c₁ c₂
    have h3 := hmem op₃ hop₃ c₃ c₄
    have hprod : op₂ (op₁ c₁ c₂) (op₃ c₃ c₄) ∈ Dialgebra.derivedSeries R P ⊤ 2 := by
      rw [Dialgebra.derivedSeries_succ]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop₂
      rcases hop₂ with rfl | rfl
      · exact Dialgebra.dotMul_mem_mulSubmodule h1 h3
      · exact Dialgebra.circMul_mem_mulSubmodule h1 h3
    rwa [hder2, Submodule.mem_bot] at hprod
  tfae_have 2 → 3 := fun ⟨_, hfour⟩ ↦ isAbelianSubmodule_mulSubmodule_top_of_four_mul hfour
  tfae_have 3 → 1 := fun h3 ↦ by
    let I := Dialgebra.mulSubmodule R (⊤ : Submodule R P) ⊤
    have hI_ideal : Dialgebra.IsIdeal R I :=
      (Dialgebra.isIdeal_top R).mulSubmodule (Dialgebra.isIdeal_top R)
    have hI_sub : Dialgebra.IsSubalgebra R I := hI_ideal.isSubalgebra
    let _ : Dialgebra R ↥I := Dialgebra.subalgebraDialgebra R hI_sub
    let _ : TransposedNovikovPoisson R ↥I := subalgebra_transposedNovikovPoisson hI_sub
    let _ : Dialgebra R (P ⧸ I) := Dialgebra.quotientDialgebra R hI_ideal
    let _ : TransposedNovikovPoisson R (P ⧸ I) := quotient_transposedNovikovPoisson hI_ideal
    have hV₁ : Dialgebra.IsAbelian R ↥I := (isAbelian_subalgebra_iff R hI_sub).mpr h3
    have hV₂ : Dialgebra.IsAbelian R (P ⧸ I) := by
      rw [Dialgebra.isAbelian_def]
      intro x' y'
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I x'
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I y'
      rw [Dialgebra.mk_dotMul R hI_ideal, Dialgebra.mk_circMul R hI_ideal,
        Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
      exact ⟨Dialgebra.dotMul_mem_mulSubmodule Submodule.mem_top Submodule.mem_top,
        Dialgebra.circMul_mem_mulSubmodule Submodule.mem_top Submodule.mem_top⟩
    let i := Dialgebra.subtypeHom R hI_sub
    let π := Dialgebra.mkQHom R hI_ideal
    have hi : Function.Injective i := fun x y hxy ↦ Subtype.ext (by
      simpa [i, Dialgebra.subtypeHom_apply] using hxy)
    have hπ : Function.Surjective π := Submodule.Quotient.mk_surjective I
    have hex : i.range = π.ker := by
      ext z
      rw [Dialgebra.Hom.mem_range, Dialgebra.Hom.mem_ker]
      simp only [i, π, Dialgebra.subtypeHom_apply, Dialgebra.mkQHom_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
    exact ⟨↥I, inferInstance, inferInstance, _, inferInstance, P ⧸ I, inferInstance, inferInstance,
      _, inferInstance, i, π, hV₁, hV₂, hi, hπ, hex⟩
  tfae_finish

/-- A transposed Novikov–Poisson algebra over a commutative ring with `2` invertible is
metatrivial iff `P² = Dialgebra.mulSubmodule R ⊤ ⊤` is an abelian dialgebra. -/
theorem metatrivial_iff_isAbelian_square_subalgebra (R P : Type*) [CommRing R] [Invertible (2 : R)]
    [AddCommGroup P] [Module R P] [Dialgebra R P] [TransposedNovikovPoisson R P] :
    IsMetatrivial R P ↔
      let _ := Dialgebra.subalgebraDialgebra R (isSubalgebra_mulSubmodule_top R P)
      Dialgebra.IsAbelian R ↥(Dialgebra.mulSubmodule R (⊤ : Submodule R P) ⊤) := by
  dsimp only
  exact ((metatrivial_tfae R P).out 1 3).trans
    (isAbelian_subalgebra_iff R (isSubalgebra_mulSubmodule_top R P)).symm

end Metatriviality

/-! ### 2. Itô's theorem for transposed Novikov–Poisson algebras -/

section ItoTheorem

private lemma eq_zero_of_two_nsmul_eq_zero (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Invertible (2 : R)] {x : M} (hx : (2 : ℕ) • x = 0) : x = 0 := by
  have h2 : (2 : R) • x = 0 := by
    rw [← Nat.cast_ofNat (n := 2) (R := R), Nat.cast_smul_eq_nsmul]; exact hx
  calc x = ⅟(2 : R) • ((2 : R) • x) := (invOf_smul_smul (2 : R) x).symm
    _ = 0 := by rw [h2, smul_zero]

private theorem ito_dot_dot_eq_zero {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] [TransposedNovikovPoisson R P] {A B : Submodule R P}
    (hAab : IsAbelianSubmodule R A) (hBab : IsAbelianSubmodule R B) (hAB : A ⊔ B = ⊤)
    (c₁ c₂ c₃ : P) : (c₁ ⋆[R] c₂) ⋆[R] c₃ = 0 := by
  rcases Submodule.mem_sup.mp (hAB ▸ Submodule.mem_top : c₁ ∈ A ⊔ B) with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  rcases Submodule.mem_sup.mp (hAB ▸ Submodule.mem_top : c₂ ∈ A ⊔ B) with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
  rcases Submodule.mem_sup.mp (hAB ▸ Submodule.mem_top : c₃ ∈ A ⊔ B) with ⟨a₃, ha₃, b₃, hb₃, rfl⟩
  simp only [Dialgebra.add_dotMul, Dialgebra.dotMul_add,
    (hAab a₁ ha₁ a₂ ha₂).1, (hBab b₁ hb₁ b₂ hb₂).1, zero_add, add_zero]
  have h1 : (a₁ ⋆[R] b₂) ⋆[R] a₃ = 0 := by
    rw [dot_right_comm (R := R), (hAab a₁ ha₁ a₃ ha₃).1, Dialgebra.zero_dotMul]
  have h2 : (a₁ ⋆[R] b₂) ⋆[R] b₃ = 0 := by
    rw [dot_assoc (R := R), (hBab b₂ hb₂ b₃ hb₃).1, Dialgebra.dotMul_zero]
  have h3 : (b₁ ⋆[R] a₂) ⋆[R] a₃ = 0 := by
    rw [dot_assoc (R := R), (hAab a₂ ha₂ a₃ ha₃).1, Dialgebra.dotMul_zero]
  have h4 : (b₁ ⋆[R] a₂) ⋆[R] b₃ = 0 := by
    rw [dot_right_comm (R := R), (hBab b₁ hb₁ b₃ hb₃).1, Dialgebra.zero_dotMul]
  rw [h1, h2, h3, h4, add_zero, add_zero]

private theorem ito_circ_dot_mem {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] [TransposedNovikovPoisson R P] {A : Submodule R P}
    (hAab : IsAbelianSubmodule R A) {a a' : P} (b' : P) (ha : a ∈ A) (ha' : a' ∈ A) :
    a' ⋄[R] (a ⋆[R] b') = 0 := by
  have h2 := two_dot_circ (R := R) a' a b'
  have h0 : (2 : ℕ) • (b' ⋆[R] (a' ⋄[R] a)) = 0 := by
    rw [(hAab a' ha' a ha).2, Dialgebra.dotMul_zero, smul_zero]
  have h1 : (b' ⋆[R] a') ⋄[R] a = 0 := by
    rw [dot_comm (R := R) b' a', dot_circ_comm (R := R), (hAab a' ha' a ha).1,
      Dialgebra.zero_circMul]
  rw [h0, h1, zero_add, dot_comm (R := R) b' a] at h2
  exact h2.symm

private theorem ito_dot_circ_mem_same {R P : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup P] [Module R P] [Dialgebra R P] [TransposedNovikovPoisson R P]
    {A : Submodule R P} (hAab : IsAbelianSubmodule R A) {a a' : P} (b' : P)
    (ha : a ∈ A) (ha' : a' ∈ A) :
    a ⋆[R] (a' ⋄[R] b') = 0 := by
  apply eq_zero_of_two_nsmul_eq_zero R
  rw [two_dot_circ (R := R), (hAab a ha a' ha').1, Dialgebra.zero_circMul,
    ito_circ_dot_mem hAab b' ha ha', zero_add]

private theorem ito_dot_circ_mem_cross {R P : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup P] [Module R P] [Dialgebra R P] [TransposedNovikovPoisson R P]
    {A : Submodule R P} (hAab : IsAbelianSubmodule R A) {a a' : P} (b' : P)
    (ha : a ∈ A) (ha' : a' ∈ A) :
    a ⋆[R] (b' ⋄[R] a') = 0 := by
  apply eq_zero_of_two_nsmul_eq_zero R
  rw [two_dot_circ (R := R), dot_circ_comm (R := R), (hAab a ha a' ha').1,
    Dialgebra.zero_circMul, Dialgebra.circMul_zero, zero_add]

private theorem ito_dot_circ_eq_zero {R P : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup P] [Module R P] [Dialgebra R P] [TransposedNovikovPoisson R P]
    {A B : Submodule R P} (hAab : IsAbelianSubmodule R A) (hBab : IsAbelianSubmodule R B)
    (hAB : A ⊔ B = ⊤) (c₁ c₂ c₃ : P) :
    c₃ ⋆[R] (c₁ ⋄[R] c₂) = 0 := by
  rcases Submodule.mem_sup.mp (hAB ▸ Submodule.mem_top : c₁ ∈ A ⊔ B) with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  rcases Submodule.mem_sup.mp (hAB ▸ Submodule.mem_top : c₂ ∈ A ⊔ B) with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
  rcases Submodule.mem_sup.mp (hAB ▸ Submodule.mem_top : c₃ ∈ A ⊔ B) with ⟨a₃, ha₃, b₃, hb₃, rfl⟩
  simp only [Dialgebra.add_circMul, Dialgebra.circMul_add, Dialgebra.add_dotMul,
    Dialgebra.dotMul_add, (hAab a₁ ha₁ a₂ ha₂).2, (hBab b₁ hb₁ b₂ hb₂).2, zero_add, add_zero,
    ito_dot_circ_mem_same hAab b₂ ha₃ ha₁, ito_dot_circ_mem_cross hAab b₁ ha₃ ha₂,
    ito_dot_circ_mem_cross hBab a₁ hb₃ hb₂, ito_dot_circ_mem_same hBab a₂ hb₃ hb₁]

private theorem ito_circ_dot_eq_zero_right {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] [TransposedNovikovPoisson R P] {A B : Submodule R P}
    (hAab : IsAbelianSubmodule R A) (hBab : IsAbelianSubmodule R B) (hAB : A ⊔ B = ⊤)
    (c₁ c₂ c₃ : P) :
    c₃ ⋄[R] (c₁ ⋆[R] c₂) = 0 := by
  rcases Submodule.mem_sup.mp (hAB ▸ Submodule.mem_top : c₁ ∈ A ⊔ B) with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  rcases Submodule.mem_sup.mp (hAB ▸ Submodule.mem_top : c₂ ∈ A ⊔ B) with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
  rcases Submodule.mem_sup.mp (hAB ▸ Submodule.mem_top : c₃ ∈ A ⊔ B) with ⟨a₃, ha₃, b₃, hb₃, rfl⟩
  simp only [Dialgebra.add_dotMul, Dialgebra.dotMul_add, Dialgebra.add_circMul,
    Dialgebra.circMul_add, (hAab a₁ ha₁ a₂ ha₂).1, (hBab b₁ hb₁ b₂ hb₂).1, zero_add, add_zero]
  have h1 : a₃ ⋄[R] (a₁ ⋆[R] b₂) = 0 := ito_circ_dot_mem hAab b₂ ha₁ ha₃
  have h2 : a₃ ⋄[R] (b₁ ⋆[R] a₂) = 0 := by
    rw [dot_comm (R := R) b₁ a₂]; exact ito_circ_dot_mem hAab b₁ ha₂ ha₃
  have h3 : b₃ ⋄[R] (a₁ ⋆[R] b₂) = 0 := by
    rw [dot_comm (R := R) a₁ b₂]; exact ito_circ_dot_mem hBab a₁ hb₂ hb₃
  have h4 : b₃ ⋄[R] (b₁ ⋆[R] a₂) = 0 := ito_circ_dot_mem hBab a₂ hb₁ hb₃
  rw [h1, h2, h3, h4, add_zero, add_zero]

private theorem ito_dot_circ_eq_zero_left {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] [TransposedNovikovPoisson R P] {A B : Submodule R P}
    (hAab : IsAbelianSubmodule R A) (hBab : IsAbelianSubmodule R B) (hAB : A ⊔ B = ⊤)
    (c₁ c₂ c₃ : P) :
    (c₁ ⋆[R] c₂) ⋄[R] c₃ = 0 := by
  rcases Submodule.mem_sup.mp (hAB ▸ Submodule.mem_top : c₁ ∈ A ⊔ B) with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  rcases Submodule.mem_sup.mp (hAB ▸ Submodule.mem_top : c₂ ∈ A ⊔ B) with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
  rcases Submodule.mem_sup.mp (hAB ▸ Submodule.mem_top : c₃ ∈ A ⊔ B) with ⟨a₃, ha₃, b₃, hb₃, rfl⟩
  simp only [Dialgebra.add_dotMul, Dialgebra.dotMul_add, Dialgebra.add_circMul,
    Dialgebra.circMul_add, (hAab a₁ ha₁ a₂ ha₂).1, (hBab b₁ hb₁ b₂ hb₂).1, zero_add, add_zero]
  have h1 : (a₁ ⋆[R] b₂) ⋄[R] a₃ = 0 := by
    rw [dot_circ_comm (R := R), (hAab a₁ ha₁ a₃ ha₃).1, Dialgebra.zero_circMul]
  have h2 : (a₁ ⋆[R] b₂) ⋄[R] b₃ = 0 := by
    rw [dot_comm (R := R) a₁ b₂, dot_circ_comm (R := R), (hBab b₂ hb₂ b₃ hb₃).1,
      Dialgebra.zero_circMul]
  have h3 : (b₁ ⋆[R] a₂) ⋄[R] a₃ = 0 := by
    rw [dot_comm (R := R) b₁ a₂, dot_circ_comm (R := R), (hAab a₂ ha₂ a₃ ha₃).1,
      Dialgebra.zero_circMul]
  have h4 : (b₁ ⋆[R] a₂) ⋄[R] b₃ = 0 := by
    rw [dot_circ_comm (R := R), (hBab b₁ hb₁ b₃ hb₃).1, Dialgebra.zero_circMul]
  rw [h1, h2, h3, h4, add_zero, add_zero]

private theorem ito_circ_four_mul_eq_zero {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] [TransposedNovikovPoisson R P] {A B : Submodule R P}
    (hA : Dialgebra.IsSubalgebra R A) (hB : Dialgebra.IsSubalgebra R B)
    (hAab : IsAbelianSubmodule R A) (hBab : IsAbelianSubmodule R B) (hAB : A ⊔ B = ⊤)
    (c₁ c₂ c₃ c₄ : P) :
    (c₁ ⋄[R] c₂) ⋄[R] (c₃ ⋄[R] c₄) = 0 := by
  let _ : Dialgebra R ↥A := Dialgebra.subalgebraDialgebra R hA
  let _ : Dialgebra R ↥B := Dialgebra.subalgebraDialgebra R hB
  have hAab' : Dialgebra.IsAbelian R ↥A := (isAbelian_subalgebra_iff R hA).mpr hAab
  have hBab' : Dialgebra.IsAbelian R ↥B := (isAbelian_subalgebra_iff R hB).mpr hBab
  let S := A.map (Dialgebra.toNovikovPart R P).toLinearMap
  let T := B.map (Dialgebra.toNovikovPart R P).toLinearMap
  have hS : NonAssocAlgebra.mulSubmodule R S S = ⊥ := by
    rw [eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
    intro u hu v hv
    rcases Submodule.mem_map.mp hu with ⟨a₁, ha₁, rfl⟩
    rcases Submodule.mem_map.mp hv with ⟨a₂, ha₂, rfl⟩
    rw [Submodule.mem_bot]
    exact Dialgebra.NovikovPart.ext <| by
      change a₁ ⋄[R] a₂ = 0
      simpa only [Dialgebra.subalgebra_circMul_val R hA, Submodule.coe_zero] using
        congrArg Subtype.val (hAab' ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩).2
  have hT : NonAssocAlgebra.mulSubmodule R T T = ⊥ := by
    rw [eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
    intro u hu v hv
    rcases Submodule.mem_map.mp hu with ⟨b₁, hb₁, rfl⟩
    rcases Submodule.mem_map.mp hv with ⟨b₂, hb₂, rfl⟩
    rw [Submodule.mem_bot]
    exact Dialgebra.NovikovPart.ext <| by
      change b₁ ⋄[R] b₂ = 0
      simpa only [Dialgebra.subalgebra_circMul_val R hB, Submodule.coe_zero] using
        congrArg Subtype.val (hBab' ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩).2
  have hST : S ⊔ T = ⊤ := by
    change A.map (Dialgebra.toNovikovPart R P).toLinearMap ⊔
        B.map (Dialgebra.toNovikovPart R P).toLinearMap = ⊤
    rw [← Submodule.map_sup, hAB, Submodule.map_top]
    exact LinearEquiv.range (Dialgebra.toNovikovPart R P)
  have hnov := LeftNovikovAlgebra.ito_four_mul_eq_zero hS hT hST
    (Dialgebra.toNovikovPart R P c₁) (Dialgebra.toNovikovPart R P c₂)
    (Dialgebra.toNovikovPart R P c₃) (Dialgebra.toNovikovPart R P c₄)
  have hzero : (0 : Dialgebra.NovikovPart R P).val = 0 :=
    map_zero (Dialgebra.toNovikovPart R P).symm
  have hval := congrArg Dialgebra.NovikovPart.val hnov
  simpa only [Dialgebra.novikovPart_mul_val, Dialgebra.toNovikovPart_apply, hzero] using hval

private theorem ito_isAbelianSubmodule_mulSubmodule_top {R P : Type*} [CommRing R]
    [Invertible (2 : R)] [AddCommGroup P] [Module R P] [Dialgebra R P]
    [TransposedNovikovPoisson R P] {A B : Submodule R P}
    (hA : Dialgebra.IsSubalgebra R A) (hB : Dialgebra.IsSubalgebra R B)
    (hAab : IsAbelianSubmodule R A) (hBab : IsAbelianSubmodule R B) (hAB : A ⊔ B = ⊤) :
    IsAbelianSubmodule R (Dialgebra.mulSubmodule R (⊤ : Submodule R P) ⊤) := by
  refine isAbelianSubmodule_mulSubmodule_top_of_four_mul ?_
  intro op₁ hop₁ op₂ hop₂ op₃ hop₃ c₁ c₂ c₃ c₄
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop₁ hop₂ hop₃
  rcases hop₁ with rfl | rfl <;> rcases hop₂ with rfl | rfl <;> rcases hop₃ with rfl | rfl
  · exact ito_dot_dot_eq_zero hAab hBab hAB c₁ c₂ (c₃ ⋆[R] c₄)
  · exact ito_dot_dot_eq_zero hAab hBab hAB c₁ c₂ (c₃ ⋄[R] c₄)
  · exact ito_dot_circ_eq_zero_left hAab hBab hAB c₁ c₂ (c₃ ⋆[R] c₄)
  · exact ito_dot_circ_eq_zero_left hAab hBab hAB c₁ c₂ (c₃ ⋄[R] c₄)
  · rw [dot_comm (R := R)]
    exact ito_dot_circ_eq_zero hAab hBab hAB c₁ c₂ (c₃ ⋆[R] c₄)
  · rw [dot_comm (R := R)]
    exact ito_dot_circ_eq_zero hAab hBab hAB c₁ c₂ (c₃ ⋄[R] c₄)
  · exact ito_circ_dot_eq_zero_right hAab hBab hAB c₃ c₄ (c₁ ⋄[R] c₂)
  · exact ito_circ_four_mul_eq_zero hA hB hAab hBab hAB c₁ c₂ c₃ c₄

/-- **Itô's theorem for transposed Novikov–Poisson algebras**: if a transposed Novikov–Poisson
algebra `P` over a commutative ring with `2` invertible decomposes as `P = A + B` for two abelian
subalgebras `A` and `B`, then `P` is metatrivial. -/
theorem ito_metatrivial {R P : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup P]
    [Module R P] [Dialgebra R P] [TransposedNovikovPoisson R P] {A B : Submodule R P}
    (hA : Dialgebra.IsSubalgebra R A) (hB : Dialgebra.IsSubalgebra R B)
    (hAab : IsAbelianSubmodule R A) (hBab : IsAbelianSubmodule R B) (hAB : A ⊔ B = ⊤) :
    IsMetatrivial R P :=
  ((metatrivial_tfae R P).out 3 1).mp
    (ito_isAbelianSubmodule_mulSubmodule_top hA hB hAab hBab hAB)

/-- Under the hypotheses of Itô's theorem, the second derived subalgebra `P^{(2)}` vanishes. -/
theorem ito_derivedSeries_two_eq_bot {R P : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup P] [Module R P] [Dialgebra R P] [TransposedNovikovPoisson R P]
    {A B : Submodule R P} (hA : Dialgebra.IsSubalgebra R A) (hB : Dialgebra.IsSubalgebra R B)
    (hAab : IsAbelianSubmodule R A) (hBab : IsAbelianSubmodule R B) (hAB : A ⊔ B = ⊤) :
    Dialgebra.derivedSeries R P ⊤ 2 = ⊥ := by
  rw [Dialgebra.derivedSeries_succ, Dialgebra.derivedSeries_succ, Dialgebra.derivedSeries_zero,
    ← isAbelianSubmodule_iff_mulSubmodule_eq_bot]
  exact ito_isAbelianSubmodule_mulSubmodule_top hA hB hAab hBab hAB

/-- Under the hypotheses of Itô's theorem, `P` is solvable. -/
theorem ito_isSolvable {R P : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup P]
    [Module R P] [Dialgebra R P] [TransposedNovikovPoisson R P] {A B : Submodule R P}
    (hA : Dialgebra.IsSubalgebra R A) (hB : Dialgebra.IsSubalgebra R B)
    (hAab : IsAbelianSubmodule R A) (hBab : IsAbelianSubmodule R B) (hAB : A ⊔ B = ⊤) :
    Dialgebra.IsSolvable R P ⊤ :=
  ⟨2, ito_derivedSeries_two_eq_bot hA hB hAab hBab hAB⟩

end ItoTheorem

/-! ### 3. Non-nilpotent metatrivial two-dimensional example -/

section Example

/-- Two-dimensional vector space `K × K` over a field `K`, carrying the trivial `⋆` product and
`(x₀, x₁) ⋄ (y₀, y₁) = (0, x₀ * y₁)`. -/
abbrev Example44 (K : Type*) := K × K

/-- Dialgebra structure on `Example44 K` over any field `K`. -/
instance instDialgebraExample44 (K : Type*) [Field K] : Dialgebra K (Example44 K) where
  dot' := 0
  circ' :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (0, x.1 * y.2)
          map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
          map_smul' := fun _ _ ↦ by ext <;> simp [mul_left_comm] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [add_mul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [mul_assoc] }

/-- `Example44 K` is a transposed Novikov–Poisson algebra over any field `K`. -/
instance instTransposedNovikovPoissonExample44 (K : Type*) [Field K] :
    TransposedNovikovPoisson K (Example44 K) where
  dot_comm _ _ := rfl
  dot_assoc _ _ _ := rfl
  circ_right_comm x y z := Prod.ext rfl (by change (0 : K) * z.2 = 0 * y.2; ring)
  circ_left_symm x y z := Prod.ext (by change (0 : K) - 0 = 0 - 0; ring) (by
    change (0 : K) * z.2 - x.1 * (y.1 * z.2) = 0 * z.2 - y.1 * (x.1 * z.2); ring)
  dot_circ_comm x y z := Prod.ext rfl (by change (0 : K) * z.2 = 0 * y.2; ring)
  two_dot_circ x y z := Prod.ext (by change (2 : ℕ) • (0 : K) = 0 + 0; simp) (by
    change (2 : ℕ) • (0 : K) = (0 : K) * y.2 + x.1 * 0; simp)

@[simp, grind =] theorem example44_dotMul {K : Type*} [Field K] (x y : Example44 K) :
    x ⋆[K] y = 0 := by
  rw [Dialgebra.dotMul_def]; rfl

@[simp, grind =] theorem example44_circMul {K : Type*} [Field K] (x y : Example44 K) :
    x ⋄[K] y = (0, x.1 * y.2) := by
  rw [Dialgebra.circMul_def]; rfl

/-- The line `K · (1, 0)` in `Example44 K` is an abelian submodule. -/
theorem example44_span_fst_isAbelianSubmodule (K : Type*) [Field K] :
    IsAbelianSubmodule K (Submodule.span K {((1, 0) : Example44 K)}) := by
  rw [isAbelianSubmodule_def]
  intro x hx y hy
  rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨s, rfl⟩
  simp

/-- The line `K · (1, 0)` in `Example44 K` is a dialgebra subalgebra. -/
theorem example44_span_fst_isSubalgebra (K : Type*) [Field K] :
    Dialgebra.IsSubalgebra K (Submodule.span K {((1, 0) : Example44 K)}) :=
  (example44_span_fst_isAbelianSubmodule K).isSubalgebra

/-- The line `K · (0, 1)` in `Example44 K` is an abelian submodule. -/
theorem example44_span_snd_isAbelianSubmodule (K : Type*) [Field K] :
    IsAbelianSubmodule K (Submodule.span K {((0, 1) : Example44 K)}) := by
  rw [isAbelianSubmodule_def]
  intro x hx y hy
  rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨s, rfl⟩
  simp

/-- The line `K · (0, 1)` in `Example44 K` is a dialgebra subalgebra. -/
theorem example44_span_snd_isSubalgebra (K : Type*) [Field K] :
    Dialgebra.IsSubalgebra K (Submodule.span K {((0, 1) : Example44 K)}) :=
  (example44_span_snd_isAbelianSubmodule K).isSubalgebra

/-- `Example44 K` decomposes as the sum `K · (1, 0) + K · (0, 1)`. -/
theorem example44_span_sup_eq_top (K : Type*) [Field K] :
    Submodule.span K {((1, 0) : Example44 K)} ⊔
      Submodule.span K {((0, 1) : Example44 K)} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hsplit : x = x.1 • ((1, 0) : Example44 K) + x.2 • ((0, 1) : Example44 K) := by
    ext <;> simp
  rw [hsplit]
  exact Submodule.add_mem_sup (Submodule.smul_mem _ x.1 (Submodule.subset_span rfl))
    (Submodule.smul_mem _ x.2 (Submodule.subset_span rfl))

/-- `Example44 K` is metatrivial when `2` is invertible in `K`. -/
theorem example44_isMetatrivial (K : Type*) [Field K] [Invertible (2 : K)] :
    IsMetatrivial K (Example44 K) :=
  ito_metatrivial (example44_span_fst_isSubalgebra K) (example44_span_snd_isSubalgebra K)
    (example44_span_fst_isAbelianSubmodule K) (example44_span_snd_isAbelianSubmodule K)
    (example44_span_sup_eq_top K)

/-- `Example44 K` is solvable when `2` is invertible in `K`. -/
theorem example44_isSolvable (K : Type*) [Field K] [Invertible (2 : K)] :
    Dialgebra.IsSolvable K (Example44 K) ⊤ :=
  ito_isSolvable (example44_span_fst_isSubalgebra K) (example44_span_snd_isSubalgebra K)
    (example44_span_fst_isAbelianSubmodule K) (example44_span_snd_isAbelianSubmodule K)
    (example44_span_sup_eq_top K)

/-- `Example44 K` is not nilpotent over any field `K`. -/
theorem example44_not_isNilpotent (K : Type*) [Field K] :
    ¬ Dialgebra.IsNilpotent K (Example44 K) ⊤ := by
  rintro ⟨k, hk, hbot⟩
  have hmem : ∀ n ≥ 1,
      ((0, 1) : Example44 K) ∈ Dialgebra.leftPower K (Example44 K) ⊤ n := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    induction m with
    | zero => rw [Dialgebra.leftPower_one]; exact Submodule.mem_top
    | succ m ih =>
      rw [Dialgebra.leftPower_succ K (Example44 K) ⊤ (by omega)]
      have heq : ((1, 0) : Example44 K) ⋄[K] ((0, 1) : Example44 K) = ((0, 1) : Example44 K) := by
        simp
      rw [← heq]
      exact Dialgebra.circMul_mem_mulSubmodule Submodule.mem_top ih
  have h0 : ((0, 1) : Example44 K) = 0 :=
    (Submodule.mem_bot K).mp (hbot ▸ Dialgebra.leftPower_le_lowerPower K (Example44 K) ⊤ hk
      (hmem k hk))
  exact one_ne_zero (congrArg Prod.snd h0)

end Example

end TransposedNovikovPoisson

end Papers.arxiv_2607_00323
