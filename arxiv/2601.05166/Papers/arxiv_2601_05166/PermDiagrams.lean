module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Opler, "Inapproximability of
   Counting Permutation Patterns", arXiv:2601.05166, https://arxiv.org/abs/2601.05166. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05166.PermPatterns
public import Mathlib.Data.Finset.Card
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Permutation Diagrams, General Position, and Clockwise-Rotated Reductions

Planar point-set representations of permutations for Sections 2 and 3 of Michal Opler,
"Inapproximability of Counting Permutation Patterns" (`arXiv:2601.05166`,
`main.tex`).

## Main definitions

* `diagram`, `InGeneralPosition`, `PointSetIso`: permutation diagrams and planar order-isomorphism.
* `ltX`, `ltY`, `rankX`, `rankY`, `cwReductionList`, `cwReduction`, `cwPointEquiv`: exact
  clockwise-rotated reduction of finite integer point sets used in the Section 3 reduction from
  `PSI` to `Left PPM`.

## Main results

* `existsUnique_reduction`: every finite planar point set in general position has a unique
  reduction permutation.
* `exists_small_cw_rotation`: sufficiently small clockwise rotation places any finite integer
  point set in general position with the orders `ltX` and `ltY`.
* `nonempty_patternEmbedding_iff_diagram`: equivalence between `PatternEmbedding` and
  order-isomorphic subsets of the diagram.
* `computableInPolyTime_cwReductionList`: polynomial-time computation of `cwReductionList`.
-/

public section

namespace Papers.arxiv_2601_05166

open Turing.MultiTapeTM

/-! ### Planar point sets, general position, diagrams, and unique reduction -/

/-- The diagram `S_π = {(i + 1, π(i) + 1) | i ∈ Fin n}` of a permutation `π` in `ℝ × ℝ`. -/
noncomputable def diagram {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (ℝ × ℝ) := by
  classical
  exact Finset.univ.image fun i : Fin n => ((i.val + 1 : ℝ), ((π i).val + 1 : ℝ))

/-- A finite planar point set is in general position when distinct points have distinct `x`- and
`y`-coordinates. -/
def InGeneralPosition (S : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2

/-- Two finite planar point sets are order-isomorphic when there is a bijection preserving both
horizontal and vertical strict order. -/
def PointSetIso (S R : Finset (ℝ × ℝ)) : Prop :=
  ∃ f : S ≃ R, ∀ p q : S,
    ((f p).1.1 < (f q).1.1 ↔ p.1.1 < q.1.1) ∧
    ((f p).1.2 < (f q).1.2 ↔ p.1.2 < q.1.2)

/-- Every permutation diagram is in general position. -/
theorem diagram_inGeneralPosition {n : ℕ} (π : Equiv.Perm (Fin n)) :
    InGeneralPosition (diagram π) := by
  classical
  intro p hp q hq hpq
  simp only [diagram, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hq
  have hij : i ≠ j := fun h => hpq (by rw [h])
  refine ⟨?_, ?_⟩
  · intro hx
    have hval : i.val = j.val := by exact_mod_cast (show (i.val : ℝ) = j.val by linarith)
    exact hij (Fin.ext hval)
  · intro hy
    have hval : (π i).val = (π j).val := by
      exact_mod_cast (show ((π i).val : ℝ) = (π j).val by linarith)
    exact hij (π.injective (Fin.ext hval))

/-- The diagram of an `n`-permutation has cardinality `n`. -/
@[simp] theorem card_diagram {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (diagram π).card = n := by
  classical
  rw [diagram, Finset.card_image_of_injective]
  · simp
  · intro i j h
    have hx : (i.val : ℝ) + 1 = (j.val : ℝ) + 1 := congrArg Prod.fst h
    exact Fin.ext (by exact_mod_cast (show (i.val : ℝ) = j.val by linarith))

private theorem fin_lt_iff_cast_add_one {n : ℕ} (a b : Fin n) :
    (a.val : ℝ) + 1 < (b.val : ℝ) + 1 ↔ a < b := by
  constructor
  · intro h
    have h' : (a.val : ℝ) < (b.val : ℝ) := by linarith
    exact Fin.lt_def.mpr (by exact_mod_cast h')
  · intro h
    have h' : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast Fin.lt_def.mp h
    linarith

private theorem orderIso_fin_eq_refl {n : ℕ} (e : Fin n ≃o Fin n) (i : Fin n) : e i = i := by
  have h : e = OrderIso.refl (Fin n) := Subsingleton.elim _ _
  rw [h]; rfl

/-- Every finite planar point set in general position has a unique reduction permutation. -/
theorem existsUnique_reduction (S : Finset (ℝ × ℝ)) (hS : InGeneralPosition S) :
    ∃! π : Equiv.Perm (Fin S.card), PointSetIso S (diagram π) := by
  classical
  let xs : Finset ℝ := S.image Prod.fst
  let ys : Finset ℝ := S.image Prod.snd
  have hx_inj : Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) := fun p hp q hq h => by
    by_contra hpq
    exact (hS p hp q hq hpq).1 h
  have hy_inj : Set.InjOn Prod.snd (S : Set (ℝ × ℝ)) := fun p hp q hq h => by
    by_contra hpq
    exact (hS p hp q hq hpq).2 h
  have hx_card : xs.card = S.card := Finset.card_image_of_injOn hx_inj
  have hy_card : ys.card = S.card := Finset.card_image_of_injOn hy_inj
  let eX : Fin S.card ≃o xs := Finset.orderIsoOfFin xs hx_card
  let eY : Fin S.card ≃o ys := Finset.orderIsoOfFin ys hy_card
  let fstBi : S ≃ xs := Equiv.ofBijective
    (fun p : S => (⟨p.1.1, Finset.mem_image_of_mem _ p.2⟩ : xs))
    ⟨fun p q h => Subtype.ext (hx_inj p.2 q.2 (congrArg Subtype.val h)),
      fun ⟨x, hx⟩ => let ⟨p, hp, hpx⟩ := Finset.mem_image.mp hx; ⟨⟨p, hp⟩, Subtype.ext hpx⟩⟩
  let sndBi : S ≃ ys := Equiv.ofBijective
    (fun p : S => (⟨p.1.2, Finset.mem_image_of_mem _ p.2⟩ : ys))
    ⟨fun p q h => Subtype.ext (hy_inj p.2 q.2 (congrArg Subtype.val h)),
      fun ⟨y, hy⟩ => let ⟨p, hp, hpy⟩ := Finset.mem_image.mp hy; ⟨⟨p, hp⟩, Subtype.ext hpy⟩⟩
  let pOfX : Fin S.card ≃ S := eX.toEquiv.trans fstBi.symm
  let pOfY : Fin S.card ≃ S := eY.toEquiv.trans sndBi.symm
  let π : Equiv.Perm (Fin S.card) := pOfX.trans pOfY.symm
  have hpOfX_fst (i : Fin S.card) : (pOfX i).1.1 = (eX i).1 :=
    congrArg Subtype.val (fstBi.apply_symm_apply (eX i))
  have hpOfY_snd (i : Fin S.card) : (pOfY i).1.2 = (eY i).1 :=
    congrArg Subtype.val (sndBi.apply_symm_apply (eY i))
  have hpOfX_lt (i j : Fin S.card) : (pOfX i).1.1 < (pOfX j).1.1 ↔ i < j := by
    rw [hpOfX_fst, hpOfX_fst]; exact eX.lt_iff_lt
  have hpOfY_lt (i j : Fin S.card) : (pOfY i).1.2 < (pOfY j).1.2 ↔ i < j := by
    rw [hpOfY_snd, hpOfY_snd]; exact eY.lt_iff_lt
  let mkDiag (σ : Equiv.Perm (Fin S.card)) : Fin S.card ≃ diagram σ :=
    Equiv.ofBijective
      (fun i : Fin S.card =>
        ⟨((i.val + 1 : ℝ), ((σ i).val + 1 : ℝ)),
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun i j h => by
        have hx : (i.val : ℝ) + 1 = (j.val : ℝ) + 1 := congrArg (fun z => z.1.1) h
        exact Fin.ext (by exact_mod_cast (show (i.val : ℝ) = j.val by linarith)),
       fun ⟨q, hq⟩ => let ⟨i, _, hi⟩ := Finset.mem_image.mp hq; ⟨i, Subtype.ext hi⟩⟩
  refine ⟨π, ⟨pOfX.symm.trans (mkDiag π), fun p q => ?_⟩, ?_⟩
  · set i := pOfX.symm p
    set j := pOfX.symm q
    have hp : p = pOfX i := (pOfX.apply_symm_apply p).symm
    have hq : q = pOfX j := (pOfX.apply_symm_apply q).symm
    have hx : ((mkDiag π i).1.1 < (mkDiag π j).1.1 ↔ p.1.1 < q.1.1) := by
      rw [hp, hq, hpOfX_lt]
      exact fin_lt_iff_cast_add_one i j
    have hy : ((mkDiag π i).1.2 < (mkDiag π j).1.2 ↔ p.1.2 < q.1.2) := by
      have hp' : p = pOfY (π i) := by simp [π, i]
      have hq' : q = pOfY (π j) := by simp [π, j]
      rw [hp', hq', hpOfY_lt]
      exact fin_lt_iff_cast_add_one (π i) (π j)
    exact ⟨hx, hy⟩
  · rintro σ ⟨f, hf⟩
    let dσ := mkDiag σ
    let gXe : Fin S.card ≃ Fin S.card := pOfX.trans (f.trans dσ.symm)
    have hgX_lt (i j : Fin S.card) : gXe i < gXe j ↔ i < j := by
      have h1 := (hf (pOfX i) (pOfX j)).1
      have h2 : (dσ (gXe i)).1.1 < (dσ (gXe j)).1.1 ↔ (pOfX i).1.1 < (pOfX j).1.1 := by
        simpa [gXe] using h1
      rw [hpOfX_lt] at h2
      exact (fin_lt_iff_cast_add_one (gXe i) (gXe j)).symm.trans h2
    let gX : Fin S.card ≃o Fin S.card :=
      { toEquiv := gXe
        map_rel_iff' := fun {i j} => by
          rw [← not_lt, ← not_lt]
          exact not_congr (hgX_lt j i) }
    have hgX_id (i : Fin S.card) : gXe i = i := orderIso_fin_eq_refl gX i
    let gYe : Fin S.card ≃ Fin S.card := π.symm.trans (gXe.trans σ)
    have hgY_lt (i j : Fin S.card) : gYe i < gYe j ↔ i < j := by
      have h1 := (hf (pOfY i) (pOfY j)).2
      have hpi : pOfY i = pOfX (π.symm i) := by simp [π]
      have hpj : pOfY j = pOfX (π.symm j) := by simp [π]
      have hfi : f (pOfY i) = dσ (gXe (π.symm i)) := by rw [hpi]; simp [gXe]
      have hfj : f (pOfY j) = dσ (gXe (π.symm j)) := by rw [hpj]; simp [gXe]
      rw [hfi, hfj, hpOfY_lt] at h1
      exact (fin_lt_iff_cast_add_one (gYe i) (gYe j)).symm.trans h1
    let gY : Fin S.card ≃o Fin S.card :=
      { toEquiv := gYe
        map_rel_iff' := fun {i j} => by
          rw [← not_lt, ← not_lt]
          exact not_congr (hgY_lt j i) }
    have hgY_id (i : Fin S.card) : gYe i = i := orderIso_fin_eq_refl gY i
    ext i
    have h := hgY_id (π i)
    simp only [gYe, Equiv.trans_apply, Equiv.symm_apply_apply, hgX_id] at h
    exact congrArg Fin.val h

/-- Equivalence between pattern embeddings and order-isomorphic subsets of the diagram `S_τ`. -/
theorem nonempty_patternEmbedding_iff_diagram {k n : ℕ}
    (π : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin n)) :
    Nonempty (PatternEmbedding π τ) ↔
      ∃ R : Finset (ℝ × ℝ), R ⊆ diagram τ ∧ PointSetIso (diagram π) R := by
  classical
  constructor
  · rintro ⟨e⟩
    let R : Finset (ℝ × ℝ) := Finset.univ.image fun i : Fin k =>
      (((e.toFun i).val + 1 : ℝ), ((τ (e.toFun i)).val + 1 : ℝ))
    have hRsub : R ⊆ diagram τ := by
      intro p hp
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_image.mpr ⟨e.toFun i, Finset.mem_univ _, rfl⟩
    let dπ : Fin k ≃ diagram π :=
      Equiv.ofBijective
        (fun i => ⟨((i.val + 1 : ℝ), ((π i).val + 1 : ℝ)),
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
        ⟨fun i j h => Fin.ext (by
          have hx : (i.val : ℝ) + 1 = (j.val : ℝ) + 1 := congrArg (fun z => z.1.1) h
          exact_mod_cast (show (i.val : ℝ) = j.val by linarith)),
         fun ⟨p, hp⟩ => let ⟨i, _, hi⟩ := Finset.mem_image.mp hp; ⟨i, Subtype.ext hi⟩⟩
    let dR : Fin k ≃ R :=
      Equiv.ofBijective
        (fun i => ⟨(((e.toFun i).val + 1 : ℝ), ((τ (e.toFun i)).val + 1 : ℝ)),
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
        ⟨fun i j h => e.strictMono.injective (Fin.ext (by
          have hx : ((e.toFun i).val : ℝ) + 1 = ((e.toFun j).val : ℝ) + 1 :=
            congrArg (fun z => z.1.1) h
          exact_mod_cast (show ((e.toFun i).val : ℝ) = (e.toFun j).val by linarith))),
         fun ⟨p, hp⟩ => let ⟨i, _, hi⟩ := Finset.mem_image.mp hp; ⟨i, Subtype.ext hi⟩⟩
    refine ⟨R, hRsub, dπ.symm.trans dR, fun p q => ?_⟩
    set i := dπ.symm p
    set j := dπ.symm q
    have hp : p = dπ i := (dπ.apply_symm_apply p).symm
    have hq : q = dπ j := (dπ.apply_symm_apply q).symm
    rw [hp, hq]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    refine ⟨?_, ?_⟩
    · exact (fin_lt_iff_cast_add_one (e.toFun i) (e.toFun j)).trans
        (e.strictMono.lt_iff_lt.trans (fin_lt_iff_cast_add_one i j).symm)
    · exact (fin_lt_iff_cast_add_one (τ (e.toFun i)) (τ (e.toFun j))).trans
        ((e.preservesOrder i j).symm.trans (fin_lt_iff_cast_add_one (π i) (π j)).symm)
  · rintro ⟨R, hRsub, f, hf⟩
    have hex : ∀ i : Fin k, ∃ j : Fin n,
        (f ⟨((i.val + 1 : ℝ), ((π i).val + 1 : ℝ)),
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩).1 =
        ((j.val + 1 : ℝ), ((τ j).val + 1 : ℝ)) := by
      intro i
      have hmem := hRsub (f ⟨((i.val + 1 : ℝ), ((π i).val + 1 : ℝ)),
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩).2
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
      exact ⟨j, hj.symm⟩
    choose g hg using hex
    refine ⟨⟨g, fun i j hij => ?_, fun i j => ?_⟩⟩
    · have h1 : (i.val : ℝ) + 1 < (j.val : ℝ) + 1 := (fin_lt_iff_cast_add_one i j).mpr hij
      have h2 := (hf ⟨((i.val + 1 : ℝ), ((π i).val + 1 : ℝ)),
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
        ⟨((j.val + 1 : ℝ), ((π j).val + 1 : ℝ)),
          Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩).1.mpr h1
      rw [hg i, hg j] at h2
      exact (fin_lt_iff_cast_add_one (g i) (g j)).mp h2
    · have h := (hf ⟨((i.val + 1 : ℝ), ((π i).val + 1 : ℝ)),
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
        ⟨((j.val + 1 : ℝ), ((π j).val + 1 : ℝ)),
          Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩).2
      rw [hg i, hg j] at h
      exact (fin_lt_iff_cast_add_one (π i) (π j)).symm.trans
        (h.symm.trans (fin_lt_iff_cast_add_one (τ (g i)) (τ (g j))))

/-! ### Clockwise-rotated reduction of integer point sets -/

/-- Horizontal order after a small clockwise rotation: primary `x` ascending, tie-breaker `y`
ascending. -/
@[expose] def ltX (p q : ℕ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- Vertical order after a small clockwise rotation: primary `y` ascending, tie-breaker `x`
descending. -/
@[expose] def ltY (p q : ℕ × ℕ) : Prop :=
  p.2 < q.2 ∨ (p.2 = q.2 ∧ q.1 < p.1)

/-- Coordinate characterization of `ltX`. -/
theorem ltX_iff {p q : ℕ × ℕ} : ltX p q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := Iff.rfl

/-- Coordinate characterization of `ltY`. -/
theorem ltY_iff {p q : ℕ × ℕ} : ltY p q ↔ p.2 < q.2 ∨ (p.2 = q.2 ∧ q.1 < p.1) := Iff.rfl

/-- Boolean decision for `ltX`. -/
@[expose] def ltXBool (p q : ℕ × ℕ) : Bool :=
  decide (p.1 < q.1) || (decide (p.1 = q.1) && decide (p.2 < q.2))

/-- Boolean decision for `ltY`. -/
@[expose] def ltYBool (p q : ℕ × ℕ) : Bool :=
  decide (p.2 < q.2) || (decide (p.2 = q.2) && decide (q.1 < p.1))

/-- Boolean decision `ltXBool` reflects the rotated x-order `ltX`. -/
@[simp] theorem ltXBool_eq_true (p q : ℕ × ℕ) : ltXBool p q = true ↔ ltX p q := by
  simp [ltXBool, ltX]

/-- Boolean decision `ltYBool` reflects the rotated y-order `ltY`. -/
@[simp] theorem ltYBool_eq_true (p q : ℕ × ℕ) : ltYBool p q = true ↔ ltY p q := by
  simp [ltYBool, ltY]

/-- The rotated x-order `ltX` is irreflexive. -/
theorem ltX_irrefl (p : ℕ × ℕ) : ¬ltX p p := by
  simp [ltX]

/-- The rotated x-order `ltX` is transitive. -/
theorem ltX_trans {p q r : ℕ × ℕ} (h1 : ltX p q) (h2 : ltX q r) : ltX p r := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ <;>
    simp only [ltX] <;> omega

/-- The rotated x-order `ltX` is trichotomous on `ℕ × ℕ`. -/
theorem ltX_trichotomy (p q : ℕ × ℕ) : ltX p q ∨ p = q ∨ ltX q p := by
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy p.2 q.2 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h, h2⟩)
    · exact Or.inr (Or.inl (Prod.ext h h2))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- The rotated y-order `ltY` is irreflexive. -/
theorem ltY_irrefl (p : ℕ × ℕ) : ¬ltY p p := by
  simp [ltY]

/-- The rotated y-order `ltY` is transitive. -/
theorem ltY_trans {p q r : ℕ × ℕ} (h1 : ltY p q) (h2 : ltY q r) : ltY p r := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ <;>
    simp only [ltY] <;> omega

/-- The rotated y-order `ltY` is trichotomous on `ℕ × ℕ`. -/
theorem ltY_trichotomy (p q : ℕ × ℕ) : ltY p q ∨ p = q ∨ ltY q p := by
  rcases lt_trichotomy p.2 q.2 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy q.1 p.1 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h, h2⟩)
    · exact Or.inr (Or.inl (Prod.ext h2.symm h))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- A sufficiently small clockwise rotation puts any finite set of integer points into general
position and induces the strict orders `ltX` and `ltY`. -/
theorem exists_small_cw_rotation (S : Finset (ℕ × ℕ)) :
    ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi / 2 ∧
      let rot : ℕ × ℕ → ℝ × ℝ := fun p =>
        ((p.1 : ℝ) * Real.cos θ + (p.2 : ℝ) * Real.sin θ,
          -(p.1 : ℝ) * Real.sin θ + (p.2 : ℝ) * Real.cos θ)
      InGeneralPosition (S.image rot) ∧
      ∀ p ∈ S, ∀ q ∈ S,
        ((rot p).1 < (rot q).1 ↔ ltX p q) ∧ ((rot p).2 < (rot q).2 ↔ ltY p q) := by
  let M : ℕ := S.sup (fun p => p.1 + p.2) + 1
  have hMpos : (0 : ℝ) < M := by positivity
  let t : ℝ := 1 / (2 * (M : ℝ))
  have htpos : 0 < t := by positivity
  let θ : ℝ := Real.arctan t
  have hθ0 : 0 < θ := Real.arctan_pos.mpr htpos
  have hθpi : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two t
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθpi⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have htan : Real.sin θ / Real.cos θ = t := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have hsin_eq : Real.sin θ = t * Real.cos θ := by
    rw [← htan, div_mul_cancel₀ _ hcos.ne']
  have hbound (p : ℕ × ℕ) (hp : p ∈ S) : p.1 + p.2 < M := by
    have hle : p.1 + p.2 ≤ S.sup (fun q => q.1 + q.2) :=
      Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2) hp
    omega
  have hltX_dir : ∀ a ∈ S, ∀ b ∈ S, ltX a b →
      (a.1 : ℝ) * Real.cos θ + (a.2 : ℝ) * Real.sin θ <
        (b.1 : ℝ) * Real.cos θ + (b.2 : ℝ) * Real.sin θ := by
    intro a ha b hb hab
    have hax := hbound a ha
    have hbx := hbound b hb
    rcases hab with h1 | ⟨h1, h2⟩
    · have hdiff : (a.1 : ℝ) + 1 ≤ (b.1 : ℝ) := by exact_mod_cast (show a.1 + 1 ≤ b.1 by omega)
      have ha2 : (a.2 : ℝ) < M := by exact_mod_cast (show a.2 < M by omega)
      have htm : t * M = 1 / 2 := by dsimp [t]; field_simp
      have hty : t * ((a.2 : ℝ) - b.2) < 1 := by
        nlinarith [mul_lt_mul_of_pos_left
          (show (a.2 : ℝ) - b.2 < M by linarith [Nat.cast_nonneg (α := ℝ) b.2]) htpos]
      rw [hsin_eq]
      nlinarith [mul_pos hcos
        (show (0 : ℝ) < (b.1 : ℝ) - a.1 - t * ((a.2 : ℝ) - b.2) by linarith)]
    · rw [h1]
      have : (a.2 : ℝ) < b.2 := by exact_mod_cast h2
      nlinarith
  have hltY_dir : ∀ a ∈ S, ∀ b ∈ S, ltY a b →
      -(a.1 : ℝ) * Real.sin θ + (a.2 : ℝ) * Real.cos θ <
        -(b.1 : ℝ) * Real.sin θ + (b.2 : ℝ) * Real.cos θ := by
    intro a ha b hb hab
    have hax := hbound a ha
    have hbx := hbound b hb
    rcases hab with h2 | ⟨h2, h1⟩
    · have hdiff : (a.2 : ℝ) + 1 ≤ (b.2 : ℝ) := by exact_mod_cast (show a.2 + 1 ≤ b.2 by omega)
      have hb1 : (b.1 : ℝ) < M := by exact_mod_cast (show b.1 < M by omega)
      have htm : t * M = 1 / 2 := by dsimp [t]; field_simp
      have htx : t * ((b.1 : ℝ) - a.1) < 1 := by
        nlinarith [mul_lt_mul_of_pos_left
          (show (b.1 : ℝ) - a.1 < M by linarith [Nat.cast_nonneg (α := ℝ) a.1]) htpos]
      rw [hsin_eq]
      nlinarith [mul_pos hcos
        (show (0 : ℝ) < (b.2 : ℝ) - a.2 - t * ((b.1 : ℝ) - a.1) by linarith)]
    · rw [h2]
      have : (b.1 : ℝ) < a.1 := by exact_mod_cast h1
      nlinarith
  refine ⟨θ, hθ0, hθpi, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
    have hpq : p ≠ q := fun h => hab (by rw [h])
    refine ⟨?_, ?_⟩
    · rcases ltX_trichotomy p q with hlt | rfl | hgt
      · exact ne_of_lt (hltX_dir p hp q hq hlt)
      · exact (hpq rfl).elim
      · exact ne_of_gt (hltX_dir q hq p hp hgt)
    · rcases ltY_trichotomy p q with hlt | rfl | hgt
      · exact ne_of_lt (hltY_dir p hp q hq hlt)
      · exact (hpq rfl).elim
      · exact ne_of_gt (hltY_dir q hq p hp hgt)
  · intro p hp q hq
    refine ⟨⟨fun h => ?_, hltX_dir p hp q hq⟩, ⟨fun h => ?_, hltY_dir p hp q hq⟩⟩
    · rcases ltX_trichotomy p q with hlt | rfl | hgt
      · exact hlt
      · exact (lt_irrefl _ h).elim
      · exact (lt_asymm h (hltX_dir q hq p hp hgt)).elim
    · rcases ltY_trichotomy p q with hlt | rfl | hgt
      · exact hlt
      · exact (lt_irrefl _ h).elim
      · exact (lt_asymm h (hltY_dir q hq p hp hgt)).elim

/-- The `ltX`-rank of a point `p` in a list of integer points `pts`. -/
@[expose] def rankX (pts : List (ℕ × ℕ)) (p : ℕ × ℕ) : ℕ :=
  (pts.filter fun q => ltXBool q p).length

/-- The `ltY`-rank of a point `p` in a list of integer points `pts`. -/
@[expose] def rankY (pts : List (ℕ × ℕ)) (p : ℕ × ℕ) : ℕ :=
  (pts.filter fun q => ltYBool q p).length

/-- The list representation of the clockwise-rotated reduction of `pts`. -/
@[expose] def cwReductionList (pts : List (ℕ × ℕ)) : List ℕ :=
  (List.range pts.length).map fun i =>
    match pts.find? (fun p => decide (rankX pts p = i)) with
    | some p => rankY pts p
    | none => 0

private theorem rankX_lt_length {pts : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ pts) :
    rankX pts p < pts.length := by
  unfold rankX
  have hnot : p ∉ pts.filter (fun q => ltXBool q p) := by
    simp [ltX_irrefl]
  have hle := List.length_filter_le (fun q => ltXBool q p) pts
  by_contra h
  have heq : (pts.filter fun q => ltXBool q p).length = pts.length := by omega
  have hfilt := List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp heq)
  rw [hfilt] at hnot
  exact hnot hp

private theorem rankY_lt_length {pts : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ pts) :
    rankY pts p < pts.length := by
  unfold rankY
  have hnot : p ∉ pts.filter (fun q => ltYBool q p) := by
    simp [ltY_irrefl]
  have hle := List.length_filter_le (fun q => ltYBool q p) pts
  by_contra h
  have heq : (pts.filter fun q => ltYBool q p).length = pts.length := by omega
  have hfilt := List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp heq)
  rw [hfilt] at hnot
  exact hnot hp

/-- The x-rank strictly respects the rotated x-order `ltX` on duplicate-free point lists. -/
theorem rankX_lt_iff {pts : List (ℕ × ℕ)} (hnd : pts.Nodup) {p q : ℕ × ℕ}
    (hp : p ∈ pts) (hq : q ∈ pts) :
    rankX pts p < rankX pts q ↔ ltX p q := by
  have hmono : ∀ a ∈ pts, ∀ b ∈ pts, ltX a b → rankX pts a < rankX pts b := by
    intro a ha b hb hab
    have hsub : (pts.filter fun r => ltXBool r a).toFinset ⊂
        (pts.filter fun r => ltXBool r b).toFinset := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun r hr => ?_, fun heq => ?_⟩
      · simp only [List.mem_toFinset, List.mem_filter, ltXBool_eq_true] at hr ⊢
        exact ⟨hr.1, ltX_trans hr.2 hab⟩
      · have ha_in : a ∈ (pts.filter fun r => ltXBool r b).toFinset := by
          simp [ha, hab]
        rw [← heq] at ha_in
        simp [ltX_irrefl] at ha_in
    have hcard := Finset.card_lt_card hsub
    rw [List.toFinset_card_of_nodup (hnd.filter _),
      List.toFinset_card_of_nodup (hnd.filter _)] at hcard
    exact hcard
  constructor
  · intro hlt
    rcases ltX_trichotomy p q with h | rfl | h
    · exact h
    · exact (lt_irrefl _ hlt).elim
    · exact (lt_asymm hlt (hmono q hq p hp h)).elim
  · exact hmono p hp q hq

/-- The y-rank strictly respects the rotated y-order `ltY` on duplicate-free point lists. -/
theorem rankY_lt_iff {pts : List (ℕ × ℕ)} (hnd : pts.Nodup) {p q : ℕ × ℕ}
    (hp : p ∈ pts) (hq : q ∈ pts) :
    rankY pts p < rankY pts q ↔ ltY p q := by
  have hmono : ∀ a ∈ pts, ∀ b ∈ pts, ltY a b → rankY pts a < rankY pts b := by
    intro a ha b hb hab
    have hsub : (pts.filter fun r => ltYBool r a).toFinset ⊂
        (pts.filter fun r => ltYBool r b).toFinset := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun r hr => ?_, fun heq => ?_⟩
      · simp only [List.mem_toFinset, List.mem_filter, ltYBool_eq_true] at hr ⊢
        exact ⟨hr.1, ltY_trans hr.2 hab⟩
      · have ha_in : a ∈ (pts.filter fun r => ltYBool r b).toFinset := by
          simp [ha, hab]
        rw [← heq] at ha_in
        simp [ltY_irrefl] at ha_in
    have hcard := Finset.card_lt_card hsub
    rw [List.toFinset_card_of_nodup (hnd.filter _),
      List.toFinset_card_of_nodup (hnd.filter _)] at hcard
    exact hcard
  constructor
  · intro hlt
    rcases ltY_trichotomy p q with h | rfl | h
    · exact h
    · exact (lt_irrefl _ hlt).elim
    · exact (lt_asymm hlt (hmono q hq p hp h)).elim
  · exact hmono p hp q hq

/-- The x-rank is injective on elements of a duplicate-free point list. -/
theorem rankX_inj {pts : List (ℕ × ℕ)} (hnd : pts.Nodup) {p q : ℕ × ℕ}
    (hp : p ∈ pts) (hq : q ∈ pts) (h : rankX pts p = rankX pts q) : p = q := by
  rcases ltX_trichotomy p q with hlt | rfl | hgt
  · exact absurd h (ne_of_lt ((rankX_lt_iff hnd hp hq).mpr hlt))
  · rfl
  · exact absurd h (ne_of_gt ((rankX_lt_iff hnd hq hp).mpr hgt))

/-- The y-rank is injective on elements of a duplicate-free point list. -/
theorem rankY_inj {pts : List (ℕ × ℕ)} (hnd : pts.Nodup) {p q : ℕ × ℕ}
    (hp : p ∈ pts) (hq : q ∈ pts) (h : rankY pts p = rankY pts q) : p = q := by
  rcases ltY_trichotomy p q with hlt | rfl | hgt
  · exact absurd h (ne_of_lt ((rankY_lt_iff hnd hp hq).mpr hlt))
  · rfl
  · exact absurd h (ne_of_gt ((rankY_lt_iff hnd hq hp).mpr hgt))

private theorem exists_rankX_eq {pts : List (ℕ × ℕ)} (hnd : pts.Nodup) {i : ℕ}
    (hi : i < pts.length) : ∃ p ∈ pts, rankX pts p = i := by
  classical
  have hinj : Set.InjOn (rankX pts) (pts.toFinset : Set (ℕ × ℕ)) := fun p hp q hq h =>
    rankX_inj hnd (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq) h
  have himg : pts.toFinset.image (rankX pts) = Finset.range pts.length := by
    refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (rankX_lt_length (List.mem_toFinset.mp hp))
    · rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd, Finset.card_range]
  obtain ⟨p, hp, hpi⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_range.mpr hi)
  exact ⟨p, List.mem_toFinset.mp hp, hpi⟩

/-- The clockwise-rotated reduction of a duplicate-free list of integer points as a `FinPerm`. -/
noncomputable def cwReduction (pts : List (ℕ × ℕ)) (hnd : pts.Nodup) : FinPerm :=
  FinPerm.ofList (cwReductionList pts)
    (fun i hi => by
      simp only [cwReductionList, List.length_map, List.length_range] at hi ⊢
      rw [List.getElem_map, List.getElem_range]
      obtain ⟨p, hp, hpi⟩ := exists_rankX_eq hnd hi
      cases hfind : pts.find? (fun q => decide (rankX pts q = i)) with
      | none =>
        have := List.find?_eq_none.mp hfind p hp
        simp [hpi] at this
      | some q =>
        exact rankY_lt_length (List.mem_of_find?_eq_some hfind))
    (fun i j hi hj heq => by
      simp only [cwReductionList, List.length_map, List.length_range] at hi hj
      simp only [cwReductionList, List.getElem_map, List.getElem_range] at heq
      obtain ⟨p₁, hp₁, hpi₁⟩ := exists_rankX_eq hnd hi
      obtain ⟨p₂, hp₂, hpi₂⟩ := exists_rankX_eq hnd hj
      cases hf₁ : pts.find? (fun q => decide (rankX pts q = i)) with
      | none =>
        have := List.find?_eq_none.mp hf₁ p₁ hp₁
        simp [hpi₁] at this
      | some q₁ =>
        cases hf₂ : pts.find? (fun q => decide (rankX pts q = j)) with
        | none =>
          have := List.find?_eq_none.mp hf₂ p₂ hp₂
          simp [hpi₂] at this
        | some q₂ =>
          rw [hf₁, hf₂] at heq
          have hq₁_mem := List.mem_of_find?_eq_some hf₁
          have hq₂_mem := List.mem_of_find?_eq_some hf₂
          have hq₁_r : rankX pts q₁ = i := by simpa using List.find?_some hf₁
          have hq₂_r : rankX pts q₂ = j := by simpa using List.find?_some hf₂
          have hqeq : q₁ = q₂ := rankY_inj hnd hq₁_mem hq₂_mem heq
          rw [← hq₁_r, hqeq, hq₂_r])

/-- The list representation of `cwReduction pts hnd` is `cwReductionList pts`. -/
@[simp] theorem cwReduction_toList (pts : List (ℕ × ℕ)) (hnd : pts.Nodup) :
    (cwReduction pts hnd).toList = cwReductionList pts := by
  simp [cwReduction]

/-- The length of `cwReduction pts hnd` equals `pts.length`. -/
@[simp] theorem cwReduction_len (pts : List (ℕ × ℕ)) (hnd : pts.Nodup) :
    (cwReduction pts hnd).len = pts.length := by
  rw [← FinPerm.length_toList, cwReduction_toList]
  simp [cwReductionList]

/-- Evaluating `cwReduction pts hnd` at the `ltX`-rank of a point `p ∈ pts` yields its
`ltY`-rank. -/
theorem cwReduction_apply_rankX {pts : List (ℕ × ℕ)} (hnd : pts.Nodup) {p : ℕ × ℕ}
    (hp : p ∈ pts) :
    ((cwReduction pts hnd).perm
      ⟨rankX pts p, by simpa using rankX_lt_length hp⟩).val = rankY pts p := by
  have hget := FinPerm.getElem_toList (cwReduction pts hnd) (rankX pts p)
    (by simpa using rankX_lt_length hp)
  rw [← hget]
  simp only [cwReduction_toList, cwReductionList, List.getElem_map, List.getElem_range]
  cases hf : pts.find? (fun q => decide (rankX pts q = rankX pts p)) with
  | none =>
    have := List.find?_eq_none.mp hf p hp
    simp at this
  | some q =>
    have hq_mem := List.mem_of_find?_eq_some hf
    have hq_r : rankX pts q = rankX pts p := by simpa using List.find?_some hf
    rw [rankX_inj hnd hq_mem hp hq_r]

/-- Bijection between points of `pts` and indices `Fin (cwReduction pts hnd).len` ordered by
`ltX`. -/
noncomputable def cwPointEquiv (pts : List (ℕ × ℕ)) (hnd : pts.Nodup) :
    {p // p ∈ pts} ≃ Fin (cwReduction pts hnd).len :=
  Equiv.ofBijective
    (fun p => ⟨rankX pts p.1, by simpa using rankX_lt_length p.2⟩)
    (by
      refine ⟨fun p q h => Subtype.ext (rankX_inj hnd p.2 q.2 (congrArg Fin.val h)), fun i => ?_⟩
      obtain ⟨p, hp, hpi⟩ := exists_rankX_eq hnd (by simpa using i.isLt)
      exact ⟨⟨p, hp⟩, Fin.ext hpi⟩)

/-- `cwPointEquiv` identifies `ltX` with `<` on indices and `ltY` with `<` on permutation values. -/
theorem cwPointEquiv_lt_iff (pts : List (ℕ × ℕ)) (hnd : pts.Nodup) (p q : {p // p ∈ pts}) :
    (cwPointEquiv pts hnd p < cwPointEquiv pts hnd q ↔ ltX p.1 q.1) ∧
    ((cwReduction pts hnd).perm (cwPointEquiv pts hnd p) <
      (cwReduction pts hnd).perm (cwPointEquiv pts hnd q) ↔ ltY p.1 q.1) := by
  refine ⟨?_, ?_⟩
  · change rankX pts p.1 < rankX pts q.1 ↔ ltX p.1 q.1
    exact rankX_lt_iff hnd p.2 q.2
  · have hp := cwReduction_apply_rankX hnd p.2
    have hq := cwReduction_apply_rankX hnd q.2
    change ((cwReduction pts hnd).perm
        ⟨rankX pts p.1, by simpa using rankX_lt_length p.2⟩).val <
      ((cwReduction pts hnd).perm
        ⟨rankX pts q.1, by simpa using rankX_lt_length q.2⟩).val ↔ ltY p.1 q.1
    rw [hp, hq]
    exact rankY_lt_iff hnd p.2 q.2

/-- Computing `cwReductionList` from a list of integer points is polynomial-time. -/
theorem computableInPolyTime_cwReductionList :
    ComputableInPolyTime cwReductionList (encList (encPair encNat encNat)) (encList encNat) := by
  let encPt := encPair encNat encNat
  let encPts := encList encPt
  have hp1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1)
      (encPair encPt encPt) encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.fst encPt encPt)
  have hp2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2)
      (encPair encPt encPt) encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.fst encPt encPt)
  have hq1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1)
      (encPair encPt encPt) encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd encPt encPt)
  have hq2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2)
      (encPair encPt encPt) encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd encPt encPt)
  have hltX : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => ltXBool p.1 p.2)
      (encPair encPt encPt) encBool := by
    unfold ltXBool
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.binary_lt' hp1 hq1)
      (ComputableInPolyTime.bool_and'
        (hp1.decide_eq' hq1)
        (ComputableInPolyTime.binary_lt' hp2 hq2))
  have hltY : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => ltYBool p.1 p.2)
      (encPair encPt encPt) encBool := by
    unfold ltYBool
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.binary_lt' hp2 hq2)
      (ComputableInPolyTime.bool_and'
        (hp2.decide_eq' hq2)
        (ComputableInPolyTime.binary_lt' hq1 hp1))
  have hrankX : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => rankX p.1 p.2)
      (encPair encPts encPt) encNat := by
    have hfilt : ComputableInPolyTime
        (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => p.1.filter fun q => ltXBool q p.2)
        (encPair encPts encPt) encPts :=
      ComputableInPolyTime.filterWithInput (ComputableInPolyTime.fst encPts encPt)
        (hltX.comp ((ComputableInPolyTime.snd (encPair encPts encPt) encPt).prod
          ((ComputableInPolyTime.snd encPts encPt).comp
            (ComputableInPolyTime.fst (encPair encPts encPt) encPt))))
    exact ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encPt).comp hfilt)
  have hrankY : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => rankY p.1 p.2)
      (encPair encPts encPt) encNat := by
    have hfilt : ComputableInPolyTime
        (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => p.1.filter fun q => ltYBool q p.2)
        (encPair encPts encPt) encPts :=
      ComputableInPolyTime.filterWithInput (ComputableInPolyTime.fst encPts encPt)
        (hltY.comp ((ComputableInPolyTime.snd (encPair encPts encPt) encPt).prod
          ((ComputableInPolyTime.snd encPts encPt).comp
            (ComputableInPolyTime.fst (encPair encPts encPt) encPt))))
    exact ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encPt).comp hfilt)
  unfold cwReductionList
  have hlen : ComputableInPolyTime
      (fun pts : List (ℕ × ℕ) => List.range pts.length) encPts (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.length_list encPt)
  have hfind : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => p.1.find? (fun q => decide (rankX p.1 q = p.2)))
      (encPair encPts encUnary) (encOption encPt) := by
    refine ComputableInPolyTime.findWithInput (ComputableInPolyTime.fst encPts encUnary) ?_
    have hr := hrankX.comp
      (((ComputableInPolyTime.fst encPts encUnary).comp
        (ComputableInPolyTime.fst (encPair encPts encUnary) encPt)).prod
        (ComputableInPolyTime.snd (encPair encPts encUnary) encPt))
    have hi := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encPts encUnary).comp
        (ComputableInPolyTime.fst (encPair encPts encUnary) encPt))
    exact hr.decide_eq' hi
  have hstep : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ =>
        match p.1.find? (fun q => decide (rankX p.1 q = p.2)) with
        | some q => rankY p.1 q
        | none => 0)
      (encPair encPts encUnary) encNat := by
    have hopt := ComputableInPolyTime.optionElimWithInput
      (body := fun (p : List (ℕ × ℕ) × ℕ) (q : ℕ × ℕ) => rankY p.1 q) hfind
      (ComputableInPolyTime.const 0)
      (hrankY.comp (((ComputableInPolyTime.fst encPts encUnary).comp
        (ComputableInPolyTime.fst (encPair encPts encUnary) encPt)).prod
        (ComputableInPolyTime.snd (encPair encPts encUnary) encPt)))
    refine hopt.of_enc_eq fun p => ?_
    cases p.1.find? (fun q => decide (rankX p.1 q = p.2)) <;> rfl
  exact ComputableInPolyTime.mapWithInput hlen hstep

end Papers.arxiv_2601_05166
