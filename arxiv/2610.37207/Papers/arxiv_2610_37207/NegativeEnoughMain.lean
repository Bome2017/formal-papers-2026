module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lydia Gösmann, "A nilpotent version of the
   first Kac conjecture", arXiv:2610.37207, https://arxiv.org/abs/2610.37207v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.WeightedPBW
public import Papers.arxiv_2610_37207.Defs
public import Papers.arxiv_2610_37207.NegativeEnoughSeries

import Mathlib.Tactic.NormNum

/-!
# Free Lie Algebra Realization and Main Theorem for Negative-Enough Euler Form

This module formalizes the Lie-algebra side and main theorem of Section 4.2 of Lydia Gösmann,
*"A nilpotent version of the first Kac conjecture"* (`arXiv:2610.37207v1`):

1. **Generators under negative-enough Euler form**:
   When `Q` satisfies `IsNegativeEnoughEulerForm Q`, every dimension-vector support is strongly
   connected (`isStronglyConnectedOn_dimSupport_of_isNegativeEnoughEulerForm`), every vertex
   carries at least two loops (`not_isEmpty_hom_self_of_isNegativeEnoughEulerForm`), and the
   symmetrized Euler form is strictly negative on all pairs of nonzero dimension vectors
   (`titsPolarForm_neg_of_ne_zero`, `nilpotentKacCartan_neg_of_isNegativeEnoughEulerForm`), so
   `NilpotentKacGen Q d` coincides with `d ≠ 0`
   (`nilpotentKacGen_iff_ne_zero`, `negEnoughGenEquiv`).
2. **Vanishing of defining relations and free Lie algebra realization**:
   Neither commutation relators nor Serre relators occur under `IsNegativeEnoughEulerForm Q`
   (`not_nilpotentKacRelator_of_isNegativeEnoughEulerForm`,
   `nilpotentKacIdeal_eq_bot_of_isNegativeEnoughEulerForm`), yielding a canonical graded Lie
   algebra isomorphism
   `nilpotentKacLie K Q ≃ₗ⁅K⁆ FreeLieAlgebra K {d : Q → ℕ // d ≠ 0}`
   (`nilpotentKacLieEquivFreeLie`). Identifying the multi-degree graded pieces with
   `FreeLieAlgebra.weightedSubmodule` (`map_nilpotentKacGrade_eq_weightedSubmodule`,
   `nilpotentKacGradeEquivWeightedSubmodule`) expresses
   `Module.finrank K (nilpotentKacGrade K Q d)` for `d ≠ 0` as the Witt–Lyndon dimension sum
   `FreeLieAlgebra.lyndonDimSum Q d` (`finrank_nilpotentKacGrade_eq_lyndonDimSum`).
3. **Main theorem for negative-enough Euler form**:
   Comparing the graded Lie dimension with the Möbius–Lyndon constant-term formula from
   `Papers.arxiv_2610_37207.NegativeEnoughSeries` proves `NilpotentKacConjectureOn K Q` for
   every field `K` and every finite quiver `Q` with negative-enough Euler form
   (`nilpotentKacConjectureOn_of_isNegativeEnoughEulerForm`), instantiated on the concrete
   two-vertex witness `TwoVertexNegQuiver` (`nilpotentKacConjectureOn_twoVertexNegQuiver`) along
   with explicit small-degree dimension evaluations.

## Main declarations

- `Papers.arxiv_2610_37207.isStronglyConnectedOn_dimSupport_of_isNegativeEnoughEulerForm`:
  strong connectivity of every dimension-vector support under negative-enough Euler form.
- `Papers.arxiv_2610_37207.nilpotentKacGen_iff_ne_zero`,
  `Papers.arxiv_2610_37207.negEnoughGenEquiv`: identification of generators with nonzero
  dimension vectors.
- `Papers.arxiv_2610_37207.not_isEmpty_hom_self_of_isNegativeEnoughEulerForm`,
  `Papers.arxiv_2610_37207.titsPolarForm_neg_of_ne_zero`,
  `Papers.arxiv_2610_37207.nilpotentKacCartan_neg_of_isNegativeEnoughEulerForm`: absence of
  loopless vertices and strict negativity of the Borcherds–Cartan matrix.
- `Papers.arxiv_2610_37207.not_nilpotentKacRelator_of_isNegativeEnoughEulerForm`,
  `Papers.arxiv_2610_37207.nilpotentKacIdeal_eq_bot_of_isNegativeEnoughEulerForm`: vanishing of
  all defining relations.
- `Papers.arxiv_2610_37207.nilpotentKacLieEquivFreeLie`,
  `Papers.arxiv_2610_37207.map_nilpotentKacGrade_eq_weightedSubmodule`,
  `Papers.arxiv_2610_37207.nilpotentKacGradeEquivWeightedSubmodule`,
  `Papers.arxiv_2610_37207.finrank_nilpotentKacGrade_eq_lyndonDimSum`: graded free Lie algebra
  realization and Witt–Lyndon dimension formula.
- `Papers.arxiv_2610_37207.nilpotentKacConjectureOn_of_isNegativeEnoughEulerForm`,
  `Papers.arxiv_2610_37207.nilpotentKacConjectureOn_twoVertexNegQuiver`,
  `Papers.arxiv_2610_37207.twoVertexNegQuiver_ones_witness`: main theorem of Section 4.2 and
  two-vertex witness instantiation.

## Source correspondence

- `main.tex` (`arXiv:2610.37207v1`), Section 4.2 (lines 269--333):
  - Characterization of generators, non-existence of relations, and free Lie realization
    (lines 270--271): `nilpotentKacGen_iff_ne_zero`, `negEnoughGenEquiv`,
    `not_nilpotentKacRelator_of_isNegativeEnoughEulerForm`,
    `nilpotentKacIdeal_eq_bot_of_isNegativeEnoughEulerForm`, `nilpotentKacLieEquivFreeLie`,
    `finrank_nilpotentKacGrade_eq_lyndonDimSum`.
  - Conjecture 3.3 for negative-enough Euler form (lines 269--332):
    `nilpotentKacConjectureOn_of_isNegativeEnoughEulerForm`,
    `nilpotentKacConjectureOn_twoVertexNegQuiver`.
-/

public section

open scoped BigOperators DirectSum

namespace Papers.arxiv_2610_37207

/-! ### Generators and Cartan pairing under negative-enough Euler form -/

section NegativeEnoughGenerators

/-- When `Q` has negative-enough Euler form, there is an arrow between any two distinct vertices,
so the support of every dimension vector is strongly connected. -/
theorem isStronglyConnectedOn_dimSupport_of_isNegativeEnoughEulerForm {Q : Type*} [Quiver Q]
    [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q] (d : Q → ℕ) :
    Quiver.IsStronglyConnectedOn Q (Quiver.dimSupport d) := by
  rw [Quiver.isStronglyConnectedOn_iff_exists_path]
  intro i hi j hj
  rcases eq_or_ne i j with rfl | hij
  · refine ⟨Quiver.Path.nil, fun u hu ↦ ?_⟩
    rw [Quiver.Path.vertices_nil, List.mem_singleton] at hu
    exact hu ▸ hi
  · have harrow : 1 ≤ Fintype.card (i ⟶ j) :=
      ((isNegativeEnoughEulerForm_iff_card_hom Q).mp ‹_›).2 i j hij
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (i ⟶ j))
    refine ⟨Quiver.Path.nil.cons e, fun u hu ↦ ?_⟩
    rw [Quiver.Path.mem_vertices_cons, Quiver.Path.vertices_nil, List.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption

/-- For a finite quiver with negative-enough Euler form, the generators of `nilpotentKacLie` are
precisely all nonzero dimension vectors `d ≠ 0`. -/
theorem nilpotentKacGen_iff_ne_zero {Q : Type*} [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q] (d : Q → ℕ) :
    NilpotentKacGen Q d ↔ d ≠ 0 := by
  classical
  refine ⟨fun hd ↦ nilpotentKacGen_ne_zero hd, fun hd ↦ ?_⟩
  rw [nilpotentKacGen_iff]
  refine Or.inr ⟨Quiver.dimSupport_nonempty_iff.mpr hd,
    isStronglyConnectedOn_dimSupport_of_isNegativeEnoughEulerForm d, fun i ↦ ?_⟩
  exact ⟨(IsNegativeEnoughEulerForm.eulerForm_nonpos d (Pi.single i 1)).1,
    (IsNegativeEnoughEulerForm.eulerForm_nonpos (Pi.single i 1) d).1⟩

/-- Canonical equivalence identifying the generator subtype `{d : Q → ℕ // NilpotentKacGen Q d}`
with `{d : Q → ℕ // d ≠ 0}` when `Q` has negative-enough Euler form. -/
def negEnoughGenEquiv (Q : Type*) [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsNegativeEnoughEulerForm Q] :
    {d : Q → ℕ // NilpotentKacGen Q d} ≃ {d : Q → ℕ // d ≠ 0} where
  toFun g := ⟨g.1, (nilpotentKacGen_iff_ne_zero g.1).mp g.2⟩
  invFun g := ⟨g.1, (nilpotentKacGen_iff_ne_zero g.1).mpr g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The equivalence `negEnoughGenEquiv` preserves underlying dimension vectors. -/
@[simp]
theorem negEnoughGenEquiv_val (Q : Type*) [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsNegativeEnoughEulerForm Q] (g : {d : Q → ℕ // NilpotentKacGen Q d}) :
    (negEnoughGenEquiv Q g).1 = g.1 := by
  rw [negEnoughGenEquiv]; rfl

/-- The inverse equivalence `(negEnoughGenEquiv Q).symm` preserves underlying dimension
vectors. -/
@[simp]
theorem negEnoughGenEquiv_symm_val (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q] (g : {d : Q → ℕ // d ≠ 0}) :
    ((negEnoughGenEquiv Q).symm g).1 = g.1 := by
  rw [negEnoughGenEquiv]; rfl

/-- Every vertex of a quiver with negative-enough Euler form carries at least two loops and
therefore cannot be loopless. -/
theorem not_isEmpty_hom_self_of_isNegativeEnoughEulerForm {Q : Type*} [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q] (i : Q) :
    ¬ IsEmpty (i ⟶ i) := by
  intro hloop
  have hcard : 2 ≤ Fintype.card (i ⟶ i) :=
    ((isNegativeEnoughEulerForm_iff_card_hom Q).mp ‹_›).1 i
  have hzero : Fintype.card (i ⟶ i) = 0 := Fintype.card_eq_zero_iff.mpr hloop
  omega

/-- Under negative-enough Euler form, the symmetrized Euler pairing `TauCeti.titsPolarForm` is
strictly negative on all pairs of nonzero dimension vectors. -/
theorem titsPolarForm_neg_of_ne_zero {Q : Type*} [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q]
    {d e : Q → ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    TauCeti.titsPolarForm Q (Nat.cast ∘ d) (Nat.cast ∘ e) < 0 := by
  rw [TauCeti.titsPolarForm_def]
  exact add_neg (eulerForm_neg_of_ne_zero hd he) (eulerForm_neg_of_ne_zero he hd)

/-- Every entry of the Borcherds–Cartan matrix `nilpotentKacCartan` is strictly negative when `Q`
has negative-enough Euler form. -/
theorem nilpotentKacCartan_neg_of_isNegativeEnoughEulerForm {Q : Type*} [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q]
    (f g : {d : Q → ℕ // NilpotentKacGen Q d}) :
    nilpotentKacCartan Q f g < 0 := by
  rw [nilpotentKacCartan_def]
  exact titsPolarForm_neg_of_ne_zero (nilpotentKacGen_ne_zero f.2) (nilpotentKacGen_ne_zero g.2)

end NegativeEnoughGenerators

/-! ### Vanishing of defining relations and free Lie algebra realization -/

section FreeLieRealization

/-- Under negative-enough Euler form, no defining relator of `nilpotentKacLie K Q` can exist:
strict negativity of the symmetrized Euler form rules out commutation relators, and having at
least two loops at every vertex rules out Serre relators. -/
theorem not_nilpotentKacRelator_of_isNegativeEnoughEulerForm (K Q : Type*) [Field K]
    [Quiver Q] [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsNegativeEnoughEulerForm Q]
    (x : FreeLieAlgebra K {d : Q → ℕ // NilpotentKacGen Q d}) :
    ¬ nilpotentKacRelator K Q x := by
  intro hx
  cases hx with
  | comm f g hfg =>
    have hneg := titsPolarForm_neg_of_ne_zero
      (nilpotentKacGen_ne_zero f.2) (nilpotentKacGen_ne_zero g.2)
    exact hneg.ne hfg
  | serre i hloop _ _ =>
    exact not_isEmpty_hom_self_of_isNegativeEnoughEulerForm i hloop

/-- Under negative-enough Euler form, the defining Lie ideal `nilpotentKacIdeal K Q` vanishes. -/
theorem nilpotentKacIdeal_eq_bot_of_isNegativeEnoughEulerForm (K Q : Type*) [Field K]
    [Quiver Q] [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsNegativeEnoughEulerForm Q] :
    nilpotentKacIdeal K Q = ⊥ := by
  rw [nilpotentKacIdeal_def]
  exact eq_bot_iff.mpr (LieSubmodule.lieSpan_le.mpr fun x hx ↦
    False.elim (not_nilpotentKacRelator_of_isNegativeEnoughEulerForm K Q x hx))

/-- Under negative-enough Euler form, the quotient homomorphism `nilpotentKacMk K Q` is
injective. -/
theorem nilpotentKacMk_injective_of_isNegativeEnoughEulerForm (K Q : Type*) [Field K]
    [Quiver Q] [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsNegativeEnoughEulerForm Q] :
    Function.Injective (nilpotentKacMk K Q) := by
  rw [← LieHom.coe_toLinearMap, ← LinearMap.ker_eq_bot, ← LieHom.ker_toSubmodule,
    nilpotentKacMk_ker, nilpotentKacIdeal_eq_bot_of_isNegativeEnoughEulerForm,
    LieSubmodule.bot_toSubmodule]

/-- Under negative-enough Euler form, the canonical presentation `nilpotentKacMk K Q` is
bijective. -/
theorem nilpotentKacMk_bijective_of_isNegativeEnoughEulerForm (K Q : Type*) [Field K]
    [Quiver Q] [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsNegativeEnoughEulerForm Q] :
    Function.Bijective (nilpotentKacMk K Q) :=
  ⟨nilpotentKacMk_injective_of_isNegativeEnoughEulerForm K Q, nilpotentKacMk_surjective K Q⟩

private noncomputable def nilpotentKacToFreeLieHom (K Q : Type*) [Field K] [Quiver Q]
    [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q] :
    nilpotentKacLie K Q →ₗ⁅K⁆ FreeLieAlgebra K {d : Q → ℕ // d ≠ 0} :=
  nilpotentKacLie.lift (fun g ↦ FreeLieAlgebra.of K (negEnoughGenEquiv Q g))
    (fun f g hfg ↦ False.elim
      ((titsPolarForm_neg_of_ne_zero (nilpotentKacGen_ne_zero f.2)
        (nilpotentKacGen_ne_zero g.2)).ne hfg))
    (fun i hloop _ _ ↦ False.elim (not_isEmpty_hom_self_of_isNegativeEnoughEulerForm i hloop))

private noncomputable def freeLieToNilpotentKacHom (K Q : Type*) [Field K] [Quiver Q]
    [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q] :
    FreeLieAlgebra K {d : Q → ℕ // d ≠ 0} →ₗ⁅K⁆ nilpotentKacLie K Q :=
  FreeLieAlgebra.lift K fun g ↦ nilpotentKacGenMap K Q ((negEnoughGenEquiv Q).symm g)

/-- When `Q` has negative-enough Euler form, the nilpotent Kac–Moody Lie algebra
`nilpotentKacLie K Q` is canonically isomorphic as a `K`-Lie algebra to the free Lie algebra on
all nonzero dimension vectors `{d : Q → ℕ // d ≠ 0}`. -/
noncomputable def nilpotentKacLieEquivFreeLie (K Q : Type*) [Field K] [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q] :
    nilpotentKacLie K Q ≃ₗ⁅K⁆ FreeLieAlgebra K {d : Q → ℕ // d ≠ 0} where
  toLieHom := nilpotentKacToFreeLieHom K Q
  invFun := freeLieToNilpotentKacHom K Q
  left_inv x := by
    have hcomp :
        (freeLieToNilpotentKacHom K Q).comp (nilpotentKacToFreeLieHom K Q) = LieHom.id := by
      apply nilpotentKacLie.hom_ext
      intro g
      simp [nilpotentKacToFreeLieHom, freeLieToNilpotentKacHom]
    exact LieHom.congr_fun hcomp x
  right_inv x := by
    have hcomp :
        (nilpotentKacToFreeLieHom K Q).comp (freeLieToNilpotentKacHom K Q) = LieHom.id := by
      apply FreeLieAlgebra.hom_ext
      intro g
      simp [nilpotentKacToFreeLieHom, freeLieToNilpotentKacHom]
    exact LieHom.congr_fun hcomp x

/-- `nilpotentKacLieEquivFreeLie` sends each canonical generator to the corresponding free Lie
generator. -/
@[simp]
theorem nilpotentKacLieEquivFreeLie_apply_gen (K Q : Type*) [Field K] [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q]
    (g : {d : Q → ℕ // NilpotentKacGen Q d}) :
    nilpotentKacLieEquivFreeLie K Q (nilpotentKacGenMap K Q g) =
      FreeLieAlgebra.of K (negEnoughGenEquiv Q g) := by
  change nilpotentKacToFreeLieHom K Q (nilpotentKacGenMap K Q g) = _
  simp [nilpotentKacToFreeLieHom]

/-- The inverse of `nilpotentKacLieEquivFreeLie` sends each free Lie generator to the
corresponding canonical generator of `nilpotentKacLie`. -/
@[simp]
theorem nilpotentKacLieEquivFreeLie_symm_apply_of (K Q : Type*) [Field K] [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q]
    (g : {d : Q → ℕ // d ≠ 0}) :
    (nilpotentKacLieEquivFreeLie K Q).symm (FreeLieAlgebra.of K g) =
      nilpotentKacGenMap K Q ((negEnoughGenEquiv Q).symm g) := by
  change freeLieToNilpotentKacHom K Q (FreeLieAlgebra.of K g) = _
  simp [freeLieToNilpotentKacHom]

/-- Composing `nilpotentKacLieEquivFreeLie` with the quotient presentation `nilpotentKacMk`
recovers the lifted generator reindexing homomorphism on the free Lie algebra. -/
theorem nilpotentKacLieEquivFreeLie_comp_mk (K Q : Type*) [Field K] [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q] :
    (nilpotentKacLieEquivFreeLie K Q).toLieHom.comp (nilpotentKacMk K Q) =
      FreeLieAlgebra.lift K fun g ↦ FreeLieAlgebra.of K (negEnoughGenEquiv Q g) :=
  FreeLieAlgebra.hom_ext fun g ↦ by simp [LieHom.comp_apply]

/-- The inverse homomorphism `(nilpotentKacLieEquivFreeLie K Q).symm.toLieHom` equals the lifted
generator inclusion into `nilpotentKacLie K Q`. -/
theorem nilpotentKacLieEquivFreeLie_symm_toLieHom (K Q : Type*) [Field K] [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q] :
    (nilpotentKacLieEquivFreeLie K Q).symm.toLieHom =
      FreeLieAlgebra.lift K fun g ↦ nilpotentKacGenMap K Q ((negEnoughGenEquiv Q).symm g) :=
  FreeLieAlgebra.hom_ext fun g ↦ by simp

/-- `nilpotentKacLieEquivFreeLie` maps the multi-degree `d` graded piece `nilpotentKacGrade K Q d`
onto `FreeLieAlgebra.weightedSubmodule K Subtype.val d`. -/
theorem map_nilpotentKacGrade_eq_weightedSubmodule (K Q : Type*) [Field K] [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q] (d : Q → ℕ) :
    Submodule.map (nilpotentKacLieEquivFreeLie K Q).toLinearEquiv.toLinearMap
        (nilpotentKacGrade K Q d) =
      FreeLieAlgebra.weightedSubmodule K (Subtype.val : {e : Q → ℕ // e ≠ 0} → Q → ℕ) d := by
  rw [nilpotentKacGrade_def, ← Submodule.map_comp]
  have hcomp :
      (nilpotentKacLieEquivFreeLie K Q).toLinearEquiv.toLinearMap.comp
          (nilpotentKacMk K Q).toLinearMap =
        (FreeLieAlgebra.lift K fun g ↦ FreeLieAlgebra.of K (negEnoughGenEquiv Q g)).toLinearMap :=
    LinearMap.ext fun x ↦ LieHom.congr_fun (nilpotentKacLieEquivFreeLie_comp_mk K Q) x
  rw [hcomp]
  exact FreeLieAlgebra.weightedSubmodule_map_lift_equiv K Subtype.val Subtype.val
    (negEnoughGenEquiv Q) (negEnoughGenEquiv_val Q) d

/-- The inverse of `nilpotentKacLieEquivFreeLie` maps `FreeLieAlgebra.weightedSubmodule` onto
`nilpotentKacGrade`. -/
theorem map_weightedSubmodule_symm_eq_nilpotentKacGrade (K Q : Type*) [Field K] [Quiver Q]
    [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q]
    (d : Q → ℕ) :
    Submodule.map (nilpotentKacLieEquivFreeLie K Q).symm.toLinearEquiv.toLinearMap
        (FreeLieAlgebra.weightedSubmodule K (Subtype.val : {e : Q → ℕ // e ≠ 0} → Q → ℕ) d) =
      nilpotentKacGrade K Q d := by
  rw [← map_nilpotentKacGrade_eq_weightedSubmodule K Q d, ← Submodule.map_comp]
  have hcomp :
      (nilpotentKacLieEquivFreeLie K Q).symm.toLinearEquiv.toLinearMap.comp
          (nilpotentKacLieEquivFreeLie K Q).toLinearEquiv.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x ↦ (nilpotentKacLieEquivFreeLie K Q).symm_apply_apply x
  rw [hcomp, Submodule.map_id]

/-- An element lies in `nilpotentKacGrade K Q d` if and only if its image under
`nilpotentKacLieEquivFreeLie` lies in `FreeLieAlgebra.weightedSubmodule K Subtype.val d`. -/
theorem mem_nilpotentKacGrade_iff_mem_weightedSubmodule {K Q : Type*} [Field K] [Quiver Q]
    [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q]
    (d : Q → ℕ) (x : nilpotentKacLie K Q) :
    x ∈ nilpotentKacGrade K Q d ↔
      nilpotentKacLieEquivFreeLie K Q x ∈
        FreeLieAlgebra.weightedSubmodule K (Subtype.val : {e : Q → ℕ // e ≠ 0} → Q → ℕ) d := by
  rw [← map_nilpotentKacGrade_eq_weightedSubmodule K Q d]
  refine ⟨fun hx ↦ Submodule.mem_map_of_mem hx, fun hx ↦ ?_⟩
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
  exact ((nilpotentKacLieEquivFreeLie K Q).injective hyx) ▸ hy

/-- Graded `K`-linear equivalence between `nilpotentKacGrade K Q d` and the multi-degree `d`
homogeneous piece of the free Lie algebra on nonzero dimension vectors. -/
noncomputable def nilpotentKacGradeEquivWeightedSubmodule (K Q : Type*) [Field K] [Quiver Q]
    [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q]
    (d : Q → ℕ) :
    nilpotentKacGrade K Q d ≃ₗ[K]
      FreeLieAlgebra.weightedSubmodule K (Subtype.val : {e : Q → ℕ // e ≠ 0} → Q → ℕ) d :=
  ((nilpotentKacLieEquivFreeLie K Q).toLinearEquiv.submoduleMap (nilpotentKacGrade K Q d)).trans
    (LinearEquiv.ofEq _ _ (map_nilpotentKacGrade_eq_weightedSubmodule K Q d))

/-- Underlying element evaluation of `nilpotentKacGradeEquivWeightedSubmodule`. -/
@[simp]
theorem nilpotentKacGradeEquivWeightedSubmodule_apply (K Q : Type*) [Field K] [Quiver Q]
    [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q]
    (d : Q → ℕ) (x : nilpotentKacGrade K Q d) :
    (nilpotentKacGradeEquivWeightedSubmodule K Q d x : FreeLieAlgebra K {e : Q → ℕ // e ≠ 0}) =
      nilpotentKacLieEquivFreeLie K Q x.1 := by
  simp [nilpotentKacGradeEquivWeightedSubmodule]

/-- Underlying element evaluation of `(nilpotentKacGradeEquivWeightedSubmodule K Q d).symm`. -/
@[simp]
theorem nilpotentKacGradeEquivWeightedSubmodule_symm_apply (K Q : Type*) [Field K] [Quiver Q]
    [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q]
    (d : Q → ℕ)
    (y : FreeLieAlgebra.weightedSubmodule K (Subtype.val : {e : Q → ℕ // e ≠ 0} → Q → ℕ) d) :
    ((nilpotentKacGradeEquivWeightedSubmodule K Q d).symm y : nilpotentKacLie K Q) =
      (nilpotentKacLieEquivFreeLie K Q).symm y.1 := by
  apply (nilpotentKacLieEquivFreeLie K Q).injective
  rw [LieEquiv.coe_toLieHom, ← nilpotentKacGradeEquivWeightedSubmodule_apply K Q d,
    LinearEquiv.apply_symm_apply, LieEquiv.apply_symm_apply]

/-- Equality of `K`-dimensions between `nilpotentKacGrade K Q d` and
`FreeLieAlgebra.weightedSubmodule K Subtype.val d` under negative-enough Euler form. -/
theorem finrank_nilpotentKacGrade_eq_finrank_weightedSubmodule (K Q : Type*) [Field K] [Quiver Q]
    [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q]
    (d : Q → ℕ) :
    Module.finrank K (nilpotentKacGrade K Q d) =
      Module.finrank K
        (FreeLieAlgebra.weightedSubmodule K (Subtype.val : {e : Q → ℕ // e ≠ 0} → Q → ℕ) d) :=
  (nilpotentKacGradeEquivWeightedSubmodule K Q d).finrank_eq

/-- **PBW Witt–Lyndon dimension formula for `nilpotentKacGrade`**: when `Q` has negative-enough
Euler form and `d ≠ 0`, the `K`-dimension of `nilpotentKacGrade K Q d` equals
`FreeLieAlgebra.lyndonDimSum Q d`. -/
theorem finrank_nilpotentKacGrade_eq_lyndonDimSum (K Q : Type*) [Field K] [Quiver Q] [Fintype Q]
    [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q]
    {d : Q → ℕ} (hd : d ≠ 0) :
    (Module.finrank K (nilpotentKacGrade K Q d) : ℚ) = FreeLieAlgebra.lyndonDimSum Q d := by
  rw [finrank_nilpotentKacGrade_eq_finrank_weightedSubmodule]
  exact FreeLieAlgebra.finrank_weightedSubmodule_nonzero_eq_lyndonDimSum K Q hd

end FreeLieRealization

/-! ### Main theorem for negative-enough Euler form and two-vertex witness -/

section MainTheoremNegativeEnough

/-- Under negative-enough Euler form, `Quiver.nilpotentKacZeroVal Q d` equals
`FreeLieAlgebra.lyndonDimSum Q d` for every dimension vector `d : Q → ℕ`. -/
theorem nilpotentKacZeroVal_eq_lyndonDimSum (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q] (d : Q → ℕ) :
    Quiver.nilpotentKacZeroVal Q d = FreeLieAlgebra.lyndonDimSum Q d := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [nilpotentKacZeroVal_zero, FreeLieAlgebra.lyndonDimSum_zero]
  · rw [FreeLieAlgebra.lyndonDimSum_def]
    exact lemma_4_3_nilpotentKacZeroVal_negativeEnough Q d hd

/-- **Main theorem for negative-enough Euler form**: for every field `K` and every finite
quiver `Q` satisfying `IsNegativeEnoughEulerForm Q`, `NilpotentKacConjectureOn K Q` holds
unconditionally: `dim_K (nilpotentKacGrade K Q d) = Quiver.nilpotentKacZeroVal Q d` for all
`d : Q → ℕ`. -/
theorem nilpotentKacConjectureOn_of_isNegativeEnoughEulerForm (K Q : Type*) [Field K] [Quiver Q]
    [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsNegativeEnoughEulerForm Q] :
    NilpotentKacConjectureOn K Q := by
  rw [nilpotentKacConjectureOn_def]
  intro d
  rcases eq_or_ne d 0 with rfl | hd
  · rw [nilpotentKacGrade_zero, finrank_bot, Nat.cast_zero, nilpotentKacZeroVal_zero]
  · rw [finrank_nilpotentKacGrade_eq_lyndonDimSum K Q hd, nilpotentKacZeroVal_eq_lyndonDimSum Q d]

/-- For every field `K`, a simple coordinate piece `nilpotentKacGrade K Q (Pi.single i 1)` has
dimension `1` when `Q` has negative-enough Euler form. -/
theorem finrank_nilpotentKacGrade_single_of_isNegativeEnoughEulerForm (K Q : Type*) [Field K]
    [Quiver Q] [Fintype Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsNegativeEnoughEulerForm Q] (i : Q) :
    Module.finrank K (nilpotentKacGrade K Q (Pi.single i 1)) = 1 := by
  have h := (nilpotentKacConjectureOn_def K Q).mp
    (nilpotentKacConjectureOn_of_isNegativeEnoughEulerForm K Q) (Pi.single i 1)
  rw [nilpotentKacZeroVal_single] at h
  exact_mod_cast h

/-- Concrete instantiation on `TwoVertexNegQuiver`: the nilpotent Kac conjecture holds over every
field `K`. -/
theorem nilpotentKacConjectureOn_twoVertexNegQuiver (K : Type*) [Field K] :
    NilpotentKacConjectureOn K TwoVertexNegQuiver :=
  nilpotentKacConjectureOn_of_isNegativeEnoughEulerForm K TwoVertexNegQuiver

/-- Concrete evaluation on `TwoVertexNegQuiver` at dimension vector `(1, 1)`: the Witt–Lyndon
dimension sum equals `2`, reflecting the two basis elements `e_{(1,1)}` and
`[e_{(1,0)}, e_{(0,1)}]`. -/
theorem lyndonDimSum_twoVertexNegQuiver_ones :
    FreeLieAlgebra.lyndonDimSum TwoVertexNegQuiver (fun _ ↦ 1) = 2 := by
  have hgcd : Finset.univ.gcd (fun _ : TwoVertexNegQuiver ↦ (1 : ℕ)) = 1 := by
    have hv0 : (TwoVertexNegQuiver.v0 : TwoVertexNegQuiver) ∈ Finset.univ := Finset.mem_univ _
    exact Nat.eq_one_of_dvd_one (Finset.gcd_dvd hv0)
  have hsum_card : (∑ _i : TwoVertexNegQuiver, (1 : ℕ)) = 2 := by
    change Finset.sum {TwoVertexNegQuiver.v0, TwoVertexNegQuiver.v1} (fun _ ↦ 1) = 2
    simp
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [FreeLieAlgebra.lyndonDimSum_def, hgcd, Nat.divisors_one, Finset.sum_singleton,
    ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, div_one, one_mul]
  simp_rw [Nat.div_one]
  rw [hsum_card, hIcc2, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_singleton, hIcc1, hIcc2,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
    Finset.sum_singleton]
  have hprod0 : (∏ _i : TwoVertexNegQuiver, (Nat.choose (1 + 1 - 1) (1 - 1) : ℚ)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ by simp
  have hprod1 : (∏ _i : TwoVertexNegQuiver, (Nat.choose (1 + 2 - 1) (2 - 1) : ℚ)) = 4 := by
    change Finset.prod {TwoVertexNegQuiver.v0, TwoVertexNegQuiver.v1}
      (fun _ ↦ (Nat.choose (1 + 2 - 1) (2 - 1) : ℚ)) = 4
    simp [Finset.prod_pair (by decide : TwoVertexNegQuiver.v0 ≠ TwoVertexNegQuiver.v1)]
    norm_num
  rw [hprod0, hprod1]
  norm_num

/-- On `TwoVertexNegQuiver` at dimension vector `(1, 1)`, the graded Lie piece has `K`-dimension
`2` and `Quiver.nilpotentKacZeroVal` equals `2`. -/
theorem twoVertexNegQuiver_ones_witness (K : Type*) [Field K] :
    Module.finrank K (nilpotentKacGrade K TwoVertexNegQuiver (fun _ ↦ 1)) = 2 ∧
      Quiver.nilpotentKacZeroVal TwoVertexNegQuiver (fun _ ↦ 1) = 2 := by
  have hne : (fun _ : TwoVertexNegQuiver ↦ (1 : ℕ)) ≠ 0 := fun h ↦ by
    simpa using congrFun h TwoVertexNegQuiver.v0
  have hdim :
      (Module.finrank K (nilpotentKacGrade K TwoVertexNegQuiver (fun _ ↦ 1)) : ℚ) = 2 := by
    rw [finrank_nilpotentKacGrade_eq_lyndonDimSum K TwoVertexNegQuiver hne,
      lyndonDimSum_twoVertexNegQuiver_ones]
  have hval : Quiver.nilpotentKacZeroVal TwoVertexNegQuiver (fun _ ↦ 1) = 2 := by
    rw [nilpotentKacZeroVal_eq_lyndonDimSum, lyndonDimSum_twoVertexNegQuiver_ones]
  exact ⟨by exact_mod_cast hdim, hval⟩

end MainTheoremNegativeEnough

end Papers.arxiv_2610_37207
