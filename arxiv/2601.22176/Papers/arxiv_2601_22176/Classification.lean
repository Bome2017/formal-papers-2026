module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel Tardón, Pablo Martín-Santamaría,
   "Proliferating series by Jean Barraqué: a study and classification in mathematical terms",
   arXiv:2601.22176 (v1), https://arxiv.org/abs/2601.22176. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22176.Defs
public import Papers.arxiv_2601_22176.PrimesInversion
public import Papers.arxiv_2601_22176.RetrogradeInversion
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Logic.Relation
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Classification of Proliferating Series under RI and R

Formalization of Section 5 of Tardón and Martín-Santamaría (`arXiv:2601.22176v1`), proving the
equivalence-class classification of `n`-note series under the elementary position and value
interchange operations, using only standard Lean axioms:

* The four elementary operations `(i)`–`(iv)` (`swapPosPairsPerm`, `swapPosPairPerm`,
  `swapInvPairsPerm`, `swapInvPairPerm`), the single-step relation `RIStep`, and the equivalence
  relations `RIEquiv` and `RIEquivNormalized`.
* Group-theoretic characterization of `(i)`–`(iv)` as generating the mirror-position centralizer
  `posCentralizer n` and the fixed-point-preserving inverse centralizer `invFixCentralizer t`.
* Soundness and completeness of the RI classification (`riEquiv_iff_fullCycleType_eq`) and its
  normalized `t = 0` specialization (`riEquivNormalized_zero_iff`).
* Soundness of the analogous R classification (`REquiv`) and failure of the reciprocal for
  retrogradation at `n = 8, t = 1`, witnessed by the two series `[0, 1, 2, 3, 5, 4, 7, 6]` and
  `[0, 1, 2, 3, 5, 7, 4, 6]`.
-/

namespace Papers.arxiv_2601_22176

public section

open Equiv Equiv.Perm

/-! ### Section 5.1: The Four Classification Operations and Equivalence Relations -/

/-- Operation (i): interchange two mirror position pairs `{i, Fin.rev i}` and `{j, Fin.rev j}`. -/
def swapPosPairsPerm {n : ℕ} (i j : Fin n) : Perm (Fin n) :=
  Equiv.swap i j * Equiv.swap (Fin.rev i) (Fin.rev j)

theorem swapPosPairsPerm_def {n : ℕ} (i j : Fin n) :
    swapPosPairsPerm i j = Equiv.swap i j * Equiv.swap (Fin.rev i) (Fin.rev j) := by rfl

@[simp]
theorem swapPosPairsPerm_apply {n : ℕ} (i j k : Fin n) :
    swapPosPairsPerm i j k = Equiv.swap i j (Equiv.swap (Fin.rev i) (Fin.rev j) k) := by rfl

/-- Operation (ii): interchange the two mirror positions `i` and `Fin.rev i`. -/
def swapPosPairPerm {n : ℕ} (i : Fin n) : Perm (Fin n) :=
  Equiv.swap i (Fin.rev i)

theorem swapPosPairPerm_def {n : ℕ} (i : Fin n) :
    swapPosPairPerm i = Equiv.swap i (Fin.rev i) := by rfl

@[simp]
theorem swapPosPairPerm_apply {n : ℕ} (i k : Fin n) :
    swapPosPairPerm i k = Equiv.swap i (Fin.rev i) k := by rfl

/-- Operation (iii): interchange two inverse pitch pairs `{x, -x + t}` and `{y, -y + t}`. -/
def swapInvPairsPerm {n : ℕ} (t x y : ZMod n) : Perm (ZMod n) :=
  Equiv.swap x y * Equiv.swap (invTransPerm t x) (invTransPerm t y)

theorem swapInvPairsPerm_def {n : ℕ} (t x y : ZMod n) :
    swapInvPairsPerm t x y =
      Equiv.swap x y * Equiv.swap (invTransPerm t x) (invTransPerm t y) := by rfl

@[simp]
theorem swapInvPairsPerm_apply {n : ℕ} (t x y z : ZMod n) :
    swapInvPairsPerm t x y z =
      Equiv.swap x y (Equiv.swap (invTransPerm t x) (invTransPerm t y) z) := by rfl

/-- Operation (iv): interchange the two pitches in an inverse pair `{x, -x + t}`. -/
def swapInvPairPerm {n : ℕ} (t x : ZMod n) : Perm (ZMod n) :=
  Equiv.swap x (invTransPerm t x)

theorem swapInvPairPerm_def {n : ℕ} (t x : ZMod n) :
    swapInvPairPerm t x = Equiv.swap x (invTransPerm t x) := by rfl

@[simp]
theorem swapInvPairPerm_apply {n : ℕ} (t x z : ZMod n) :
    swapInvPairPerm t x z = Equiv.swap x (invTransPerm t x) z := by rfl

/-- A single elementary classification move (i)–(iv) on `n`-note series with respect to
inversion-transposition `invTransPerm t`. -/
inductive RIStep {n : ℕ} (t : ZMod n) : Series n → Series n → Prop
  | posPairs (s : Series n) (i j : Fin n) (hi : i ≠ Fin.rev i) (hj : j ≠ Fin.rev j)
      (hij : i ≠ j) (hij' : i ≠ Fin.rev j) :
      RIStep t s ((swapPosPairsPerm i j).trans s)
  | posPair (s : Series n) (i : Fin n) :
      RIStep t s ((swapPosPairPerm i).trans s)
  | invPairs (s : Series n) (x y : ZMod n) (hx : x ≠ invTransPerm t x) (hy : y ≠ invTransPerm t y)
      (hxy : x ≠ y) (hxy' : x ≠ invTransPerm t y) :
      RIStep t s (s.trans (swapInvPairsPerm t x y))
  | invPair (s : Series n) (x : ZMod n) :
      RIStep t s (s.trans (swapInvPairPerm t x))

/-- Equivalence of `n`-note series generated by the four RI classification operations (i)–(iv). -/
def RIEquiv {n : ℕ} (t : ZMod n) : Series n → Series n → Prop :=
  Relation.EqvGen (RIStep t)

theorem riEquiv_def {n : ℕ} (t : ZMod n) : RIEquiv t = Relation.EqvGen (RIStep t) := by rfl

theorem riEquiv_iff {n : ℕ} (t : ZMod n) (s₁ s₂ : Series n) :
    RIEquiv t s₁ s₂ ↔ Relation.EqvGen (RIStep t) s₁ s₂ := by rfl

theorem riEquiv_refl {n : ℕ} (t : ZMod n) (s : Series n) : RIEquiv t s s :=
  Relation.EqvGen.refl s

theorem riEquiv_symm {n : ℕ} {t : ZMod n} {s₁ s₂ : Series n} (h : RIEquiv t s₁ s₂) :
    RIEquiv t s₂ s₁ := Relation.EqvGen.symm _ _ h

theorem riEquiv_trans {n : ℕ} {t : ZMod n} {s₁ s₂ s₃ : Series n}
    (h₁₂ : RIEquiv t s₁ s₂) (h₂₃ : RIEquiv t s₂ s₃) : RIEquiv t s₁ s₃ :=
  Relation.EqvGen.trans _ _ _ h₁₂ h₂₃

theorem riEquiv_of_step {n : ℕ} {t : ZMod n} {s₁ s₂ : Series n} (h : RIStep t s₁ s₂) :
    RIEquiv t s₁ s₂ := Relation.EqvGen.rel _ _ h

/-- Equivalence of normalized `n`-note series generated by the RI classification operations
(i)–(iv), keeping every intermediate series normalized. -/
def RIEquivNormalized {n : ℕ} [NeZero n] (t : ZMod n) (s₁ s₂ : Series n) : Prop :=
  Relation.EqvGen (fun a b => IsNormalizedSeries a ∧ IsNormalizedSeries b ∧ RIStep t a b) s₁ s₂

theorem riEquivNormalized_iff {n : ℕ} [NeZero n] (t : ZMod n) (s₁ s₂ : Series n) :
    RIEquivNormalized t s₁ s₂ ↔
      Relation.EqvGen (fun a b => IsNormalizedSeries a ∧ IsNormalizedSeries b ∧ RIStep t a b)
        s₁ s₂ := by rfl

theorem riEquivNormalized_refl {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) :
    RIEquivNormalized t s s := Relation.EqvGen.refl s

theorem riEquivNormalized_symm {n : ℕ} [NeZero n] {t : ZMod n} {s₁ s₂ : Series n}
    (h : RIEquivNormalized t s₁ s₂) : RIEquivNormalized t s₂ s₁ := Relation.EqvGen.symm _ _ h

theorem riEquivNormalized_trans {n : ℕ} [NeZero n] {t : ZMod n} {s₁ s₂ s₃ : Series n}
    (h₁₂ : RIEquivNormalized t s₁ s₂) (h₂₃ : RIEquivNormalized t s₂ s₃) :
    RIEquivNormalized t s₁ s₃ := Relation.EqvGen.trans _ _ _ h₁₂ h₂₃

theorem riEquivNormalized_of_step {n : ℕ} [NeZero n] {t : ZMod n} {s₁ s₂ : Series n}
    (h₁ : IsNormalizedSeries s₁) (h₂ : IsNormalizedSeries s₂) (h : RIStep t s₁ s₂) :
    RIEquivNormalized t s₁ s₂ := Relation.EqvGen.rel _ _ ⟨h₁, h₂, h⟩

theorem riEquiv_of_riEquivNormalized {n : ℕ} [NeZero n] {t : ZMod n} {s₁ s₂ : Series n}
    (h : RIEquivNormalized t s₁ s₂) : RIEquiv t s₁ s₂ := by
  induction h with
  | rel _ _ hr => exact riEquiv_of_step hr.2.2
  | refl _ => exact riEquiv_refl t _
  | symm _ _ _ ih => exact riEquiv_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact riEquiv_trans ih₁ ih₂

/-! ### Section 5.2: Centralizers and Generation by Elementary Interchanges -/

/-- The centralizer of `retrogradePerm n` in `Perm (Fin n)`: all position permutations
preserving mirror-position pairs. -/
def posCentralizer (n : ℕ) : Subgroup (Perm (Fin n)) :=
  Subgroup.centralizer {retrogradePerm n}

theorem posCentralizer_def (n : ℕ) :
    posCentralizer n = Subgroup.centralizer {retrogradePerm n} := by rfl

@[simp]
theorem mem_posCentralizer_iff {n : ℕ} {g : Perm (Fin n)} :
    g ∈ posCentralizer n ↔ g * retrogradePerm n = retrogradePerm n * g := by
  rw [posCentralizer_def, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]

theorem posCentralizer_apply_rev {n : ℕ} {g : Perm (Fin n)} (hg : g ∈ posCentralizer n)
    (i : Fin n) :
    g (Fin.rev i) = Fin.rev (g i) := by
  simpa [Perm.mul_apply] using DFunLike.congr_fun (mem_posCentralizer_iff.mp hg) i

theorem posCentralizer_fix_of_rev_eq {n : ℕ} {g : Perm (Fin n)} (hg : g ∈ posCentralizer n)
    {i : Fin n} (hi : Fin.rev i = i) :
    g i = i := by
  have hrev : retrogradePerm n (g i) = g i := by
    rw [retrogradePerm_apply, ← posCentralizer_apply_rev hg, hi]
  have h1 := (retrogradePerm_fixed_iff i).mp (by simpa [retrogradePerm_apply] using hi)
  have h2 := (retrogradePerm_fixed_iff (g i)).mp hrev
  exact Fin.ext (by omega)

/-- The subgroup of `Perm (ZMod n)` commuting with `invTransPerm t` and fixing every self-inverse
pitch `x = -x + t`. -/
def invFixCentralizer {n : ℕ} (t : ZMod n) : Subgroup (Perm (ZMod n)) where
  carrier := {h : Perm (ZMod n) |
    h * invTransPerm t = invTransPerm t * h ∧ ∀ x, invTransPerm t x = x → h x = x}
  mul_mem' {a b} ha hb :=
    ⟨by rw [mul_assoc, hb.1, ← mul_assoc, ha.1, mul_assoc],
      fun x hx => by simp [Perm.mul_apply, hb.2 x hx, ha.2 x hx]⟩
  one_mem' := ⟨by simp, fun _ _ => rfl⟩
  inv_mem' {a} ha :=
    ⟨by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ha.1, mul_assoc, mul_inv_cancel, mul_one],
      fun x hx => a.injective (by simpa using (ha.2 x hx).symm)⟩

@[simp]
theorem mem_invFixCentralizer_iff {n : ℕ} {t : ZMod n} {h : Perm (ZMod n)} :
    h ∈ invFixCentralizer t ↔
      h * invTransPerm t = invTransPerm t * h ∧ ∀ x, invTransPerm t x = x → h x = x := by rfl

theorem invFixCentralizer_apply_invTrans {n : ℕ} {t : ZMod n} {h : Perm (ZMod n)}
    (hh : h ∈ invFixCentralizer t) (x : ZMod n) :
    h (invTransPerm t x) = invTransPerm t (h x) := by
  simpa [Perm.mul_apply] using DFunLike.congr_fun (mem_invFixCentralizer_iff.mp hh).1 x

/-- Elementary pair-swap `swap x (ι x)` commutes with an involution `ι` and fixes all fixed points
of `ι`. -/
private theorem swap_involution_comm_and_fix {α : Type*} [DecidableEq α] {ι : Perm α}
    (hι : ι * ι = 1) (x : α) :
    (Equiv.swap x (ι x) * ι = ι * Equiv.swap x (ι x)) ∧
      ∀ z, ι z = z → Equiv.swap x (ι x) z = z := by
  have hι_self : ∀ a, ι (ι a) = a := fun a => by
    simpa [Perm.mul_apply] using DFunLike.congr_fun hι a
  constructor
  · ext a
    simp only [Perm.mul_apply]
    by_cases hax : a = x
    · subst hax; rw [Equiv.swap_apply_right, Equiv.swap_apply_left, hι_self]
    · by_cases haix : a = ι x
      · subst haix; rw [hι_self, Equiv.swap_apply_left, Equiv.swap_apply_right]
      · have hιax : ι a ≠ x := fun hEq => haix (by rw [← hEq, hι_self])
        have hιaix : ι a ≠ ι x := fun hEq => hax (ι.injective hEq)
        rw [Equiv.swap_apply_of_ne_of_ne hιax hιaix, Equiv.swap_apply_of_ne_of_ne hax haix]
  · intro z hz
    by_cases hxz : z = x
    · subst hxz; simp [hz]
    · by_cases hxiz : z = ι x
      · subst hxiz
        exact absurd (by rw [← hz, hι_self] : ι x = x) hxz
      · exact Equiv.swap_apply_of_ne_of_ne hxz hxiz

/-- Elementary double-pair-swap `swap x y * swap (ι x) (ι y)` commutes with an involution `ι`,
fixes all fixed points of `ι`, and squares to `1`. -/
private theorem swap_pairs_involution_props {α : Type*} [DecidableEq α] {ι : Perm α}
    (hι : ι * ι = 1) {x y : α}
    (hx : x ≠ ι x) (hy : y ≠ ι y) (hxy : x ≠ y) (hxy' : x ≠ ι y) :
    let γ : Perm α := Equiv.swap x y * Equiv.swap (ι x) (ι y)
    γ * ι = ι * γ ∧ (∀ z, ι z = z → γ z = z) ∧ γ * γ = 1 ∧ γ y = x := by
  have hι_self : ∀ a, ι (ι a) = a := fun a => by
    simpa [Perm.mul_apply] using DFunLike.congr_fun hι a
  have hyix : y ≠ ι x := fun hEq => hxy' (by rw [hEq, hι_self])
  have hdisj : Perm.Disjoint (Equiv.swap x y) (Equiv.swap (ι x) (ι y)) := fun a => by
    by_cases ha : a = x ∨ a = y
    · rcases ha with rfl | rfl
      · exact Or.inr (Equiv.swap_apply_of_ne_of_ne hx hxy')
      · exact Or.inr (Equiv.swap_apply_of_ne_of_ne hyix hy)
    · push Not at ha; exact Or.inl (Equiv.swap_apply_of_ne_of_ne ha.1 ha.2)
  have hconj : ∀ a b z : α, ι (Equiv.swap a b z) = Equiv.swap (ι a) (ι b) (ι z) := fun a b z => by
    simp only [Equiv.swap_apply_def]; split_ifs <;> simp_all
  refine ⟨?_, ?_, ?_, by simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hyix hy]⟩
  · ext a
    change (Equiv.swap x y * Equiv.swap (ι x) (ι y)) (ι a) =
      ι ((Equiv.swap x y * Equiv.swap (ι x) (ι y)) a)
    rw [Perm.mul_apply, Perm.mul_apply, hconj, hconj, hι_self, hι_self]
    exact DFunLike.congr_fun hdisj.commute.eq (ι a)
  · intro z hz
    have hzx : z ≠ x := fun hEq => hx (hEq ▸ hz.symm)
    have hzy : z ≠ y := fun hEq => hy (hEq ▸ hz.symm)
    have hzix : z ≠ ι x := fun hEq => hx (by rw [← hEq, ← hz, hEq, hι_self])
    have hziy : z ≠ ι y := fun hEq => hy (by rw [← hEq, ← hz, hEq, hι_self])
    simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzix hziy,
      Equiv.swap_apply_of_ne_of_ne hzx hzy]
  · have hcomm := hdisj.commute.eq
    calc
      _ = Equiv.swap x y * (Equiv.swap (ι x) (ι y) * Equiv.swap x y) * Equiv.swap (ι x) (ι y) := by
        group
      _ = (Equiv.swap x y * Equiv.swap x y) * (Equiv.swap (ι x) (ι y) * Equiv.swap (ι x) (ι y)) :=
        by rw [← hcomm]; group
      _ = 1 := by simp

/-- General generation principle for the fixed-point-preserving centralizer of any involution `ι`:
every `h` commuting with `ι` and fixing all fixed points of `ι` factors into a list of elementary
pair-swaps and double-pair-swaps, each fixing every element fixed by `h`. -/
private theorem exists_involution_factorization {α : Type*} [Finite α] [DecidableEq α]
    {ι : Perm α} (hι : ι * ι = 1) :
    ∀ h : Perm α, h * ι = ι * h → (∀ z, ι z = z → h z = z) →
      ∃ L : List (Perm α), L.prod = h ∧
        ∀ γ ∈ L, (∀ z, h z = z → γ z = z) ∧
          ((∃ x, γ = Equiv.swap x (ι x)) ∨
            ∃ x y, x ≠ ι x ∧ y ≠ ι y ∧ x ≠ y ∧ x ≠ ι y ∧
              γ = Equiv.swap x y * Equiv.swap (ι x) (ι y)) := by
  let _ : Fintype α := Fintype.ofFinite α
  have hι_self : ∀ a, ι (ι a) = a := fun a => by
    simpa [Perm.mul_apply] using DFunLike.congr_fun hι a
  intro h
  induction hcard : h.support.card using Nat.strong_induction_on generalizing h with
  | ind m ih =>
    intro hcomm hfix
    by_cases h1 : h = 1
    · exact ⟨[], by simp [h1], by simp⟩
    · have hne : h.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp => h1 <| by
        ext z; by_contra hz; exact Finset.notMem_empty z (hemp ▸ Equiv.Perm.mem_support.mpr hz)
      obtain ⟨x, hxsupp⟩ := hne
      have hx_moved : h x ≠ x := Equiv.Perm.mem_support.mp hxsupp
      have hx_nfix : x ≠ ι x := fun hEq => hx_moved (hfix x hEq.symm)
      have hcomm_apply : ∀ a, h (ι a) = ι (h a) := fun a => by
        simpa [Perm.mul_apply] using DFunLike.congr_fun hcomm a
      have hy_nfix : h x ≠ ι (h x) := fun hEq =>
        hx_nfix (h.injective (by rw [hcomm_apply, ← hEq]))
      have step : ∀ γ : Perm α,
          γ * ι = ι * γ → (∀ z, ι z = z → γ z = z) → γ * γ = 1 →
          γ (h x) = x → (∀ z, h z = z → γ z = z) →
          ((∃ a, γ = Equiv.swap a (ι a)) ∨
            ∃ a b, a ≠ ι a ∧ b ≠ ι b ∧ a ≠ b ∧ a ≠ ι b ∧
              γ = Equiv.swap a b * Equiv.swap (ι a) (ι b)) →
          ∃ L : List (Perm α), L.prod = h ∧
            ∀ δ ∈ L, (∀ z, h z = z → δ z = z) ∧
              ((∃ a, δ = Equiv.swap a (ι a)) ∨
                ∃ a b, a ≠ ι a ∧ b ≠ ι b ∧ a ≠ b ∧ a ≠ ι b ∧
                  δ = Equiv.swap a b * Equiv.swap (ι a) (ι b)) := by
        intro γ hγcomm hγfix hγsq hγy hγfixh hγgen
        let h' : Perm α := γ * h
        have hh'comm : h' * ι = ι * h' := by
          rw [show h' * ι = γ * (h * ι) from mul_assoc _ _ _, hcomm, ← mul_assoc, hγcomm,
            mul_assoc]
        have hh'fix : ∀ z, ι z = z → h' z = z := fun z hz => by
          simp [h', Perm.mul_apply, hfix z hz, hγfix z hz]
        have hh'fixh : ∀ z, h z = z → h' z = z := fun z hz => by
          simp [h', Perm.mul_apply, hz, hγfixh z hz]
        have hsub : h'.support ⊂ h.support := Finset.ssubset_iff_subset_ne.mpr
          ⟨fun z hz => Equiv.Perm.mem_support.mpr fun hhz =>
            Equiv.Perm.mem_support.mp hz (hh'fixh z hhz), fun heq =>
            (Equiv.Perm.mem_support.mp (heq.symm ▸ hxsupp)) (by simp [h', Perm.mul_apply, hγy])⟩
        obtain ⟨L', hL'prod, hL'mem⟩ :=
          ih h'.support.card (hcard ▸ Finset.card_lt_card hsub) h' rfl hh'comm hh'fix
        refine ⟨γ :: L', by simp [List.prod_cons, hL'prod, h', ← mul_assoc, hγsq], fun δ hδ => ?_⟩
        rcases List.mem_cons.mp hδ with rfl | hδ'
        · exact ⟨hγfixh, hγgen⟩
        · exact ⟨fun z hz => (hL'mem δ hδ').1 z (hh'fixh z hz), (hL'mem δ hδ').2⟩
      by_cases hyix : h x = ι x
      · obtain ⟨hγcomm, hγfix⟩ := swap_involution_comm_and_fix hι x
        refine step (Equiv.swap x (ι x)) hγcomm hγfix (Equiv.swap_mul_self x (ι x))
          (by rw [hyix, Equiv.swap_apply_right]) (fun z hz => Equiv.swap_apply_of_ne_of_ne
            (fun hEq => hx_moved (hEq ▸ hz))
            (fun hEq => hx_nfix (by
              have h1 : h (ι x) = ι x := hEq ▸ hz
              rwa [hcomm_apply, hyix, hι_self] at h1))) (Or.inl ⟨x, rfl⟩)
      · have hxiy : x ≠ ι (h x) := fun hEq =>
          hyix (by simpa [hι_self] using (congrArg ι hEq).symm)
        obtain ⟨hγcomm, hγfix, hγsq, hγy⟩ :=
          swap_pairs_involution_props hι hx_nfix hy_nfix hx_moved.symm hxiy
        refine step (Equiv.swap x (h x) * Equiv.swap (ι x) (ι (h x))) hγcomm hγfix hγsq hγy
          (fun z hz => by
            have hzx : z ≠ x := fun hEq => hx_moved (hEq ▸ hz)
            have hzy : z ≠ h x := fun hEq => hx_moved (h.injective (hEq ▸ hz))
            have hzix : z ≠ ι x := fun hEq => hx_moved (ι.injective
              (by have h1 : h (ι x) = ι x := hEq ▸ hz; rwa [hcomm_apply] at h1))
            have hziy : z ≠ ι (h x) := fun hEq => hx_moved (h.injective (ι.injective
              (by have h1 : h (ι (h x)) = ι (h x) := hEq ▸ hz; rwa [hcomm_apply] at h1)))
            simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzix hziy,
              Equiv.swap_apply_of_ne_of_ne hzx hzy])
          (Or.inr ⟨x, h x, hx_nfix, hy_nfix, hx_moved.symm, hxiy, rfl⟩)

theorem swapPosPairsPerm_mem_posCentralizer {n : ℕ} {i j : Fin n}
    (hi : i ≠ Fin.rev i) (hj : j ≠ Fin.rev j) (hij : i ≠ j) (hij' : i ≠ Fin.rev j) :
    swapPosPairsPerm i j ∈ posCentralizer n := by
  rw [mem_posCentralizer_iff, swapPosPairsPerm_def]
  have h := (swap_pairs_involution_props (retrogradePerm_mul_self n)
    (by simpa [retrogradePerm_apply] using hi) (by simpa [retrogradePerm_apply] using hj)
    hij (by simpa [retrogradePerm_apply] using hij')).1
  simpa only [retrogradePerm_apply] using h

theorem swapPosPairPerm_mem_posCentralizer {n : ℕ} (i : Fin n) :
    swapPosPairPerm i ∈ posCentralizer n := by
  rw [mem_posCentralizer_iff, swapPosPairPerm_def]
  simpa only [retrogradePerm_apply] using
    (swap_involution_comm_and_fix (retrogradePerm_mul_self n) i).1

theorem swapInvPairsPerm_mem_invFixCentralizer {n : ℕ} (t : ZMod n) {x y : ZMod n}
    (hx : x ≠ invTransPerm t x) (hy : y ≠ invTransPerm t y)
    (hxy : x ≠ y) (hxy' : x ≠ invTransPerm t y) :
    swapInvPairsPerm t x y ∈ invFixCentralizer t := by
  rw [mem_invFixCentralizer_iff, swapInvPairsPerm_def]
  have h := swap_pairs_involution_props (invTransPerm_mul_self t) hx hy hxy hxy'
  exact ⟨h.1, h.2.1⟩

theorem swapInvPairPerm_mem_invFixCentralizer {n : ℕ} (t x : ZMod n) :
    swapInvPairPerm t x ∈ invFixCentralizer t := by
  rw [mem_invFixCentralizer_iff, swapInvPairPerm_def]
  exact swap_involution_comm_and_fix (invTransPerm_mul_self t) x

private theorem exists_pos_step_list {n : ℕ} (t : ZMod n) {g : Perm (Fin n)}
    (hg : g ∈ posCentralizer n) :
    ∃ L : List (Perm (Fin n)), L.prod = g ∧
      ∀ γ ∈ L, (∀ i, g i = i → γ i = i) ∧ ∀ s : Series n, RIStep t s (γ.trans s) := by
  obtain ⟨L, hLprod, hLmem⟩ := exists_involution_factorization (retrogradePerm_mul_self n) g
    (mem_posCentralizer_iff.mp hg)
    (fun i hi => posCentralizer_fix_of_rev_eq hg (by simpa [retrogradePerm_apply] using hi))
  refine ⟨L, hLprod, fun γ hγ => ⟨(hLmem γ hγ).1, fun s => ?_⟩⟩
  have hgen : (∃ i, γ = swapPosPairPerm i) ∨
      ∃ i j, i ≠ Fin.rev i ∧ j ≠ Fin.rev j ∧ i ≠ j ∧ i ≠ Fin.rev j ∧ γ = swapPosPairsPerm i j := by
    simpa only [retrogradePerm_apply, swapPosPairPerm_def, swapPosPairsPerm_def] using
      (hLmem γ hγ).2
  rcases hgen with ⟨i, rfl⟩ | ⟨i, j, hi, hj, hij, hij', rfl⟩
  · exact RIStep.posPair s i
  · exact RIStep.posPairs s i j hi hj hij hij'

private theorem exists_inv_step_list {n : ℕ} [NeZero n] (t : ZMod n) {h : Perm (ZMod n)}
    (hh : h ∈ invFixCentralizer t) :
    ∃ L : List (Perm (ZMod n)), L.prod = h ∧
      ∀ γ ∈ L, (∀ x, h x = x → γ x = x) ∧ ∀ s : Series n, RIStep t s (s.trans γ) := by
  obtain ⟨L, hLprod, hLmem⟩ := exists_involution_factorization (invTransPerm_mul_self t) h
    (mem_invFixCentralizer_iff.mp hh).1 (mem_invFixCentralizer_iff.mp hh).2
  refine ⟨L, hLprod, fun γ hγ => ⟨(hLmem γ hγ).1, fun s => ?_⟩⟩
  have hgen : (∃ x, γ = swapInvPairPerm t x) ∨
      ∃ x y, x ≠ invTransPerm t x ∧ y ≠ invTransPerm t y ∧ x ≠ y ∧ x ≠ invTransPerm t y ∧
        γ = swapInvPairsPerm t x y := by
    simpa only [swapInvPairPerm_def, swapInvPairsPerm_def] using (hLmem γ hγ).2
  rcases hgen with ⟨x, rfl⟩ | ⟨x, y, hx, hy, hxy, hxy', rfl⟩
  · exact RIStep.invPair s x
  · exact RIStep.invPairs s x y hx hy hxy hxy'

/-- Every `g ∈ posCentralizer n` can be realized by a sequence of elementary position moves
(i) and (ii). -/
theorem riEquiv_of_posCentralizer {n : ℕ} (t : ZMod n) (s : Series n) {g : Perm (Fin n)}
    (hg : g ∈ posCentralizer n) :
    RIEquiv t s (g.trans s) := by
  obtain ⟨L, hprod, hL⟩ := exists_pos_step_list t hg
  rw [← hprod]; clear hprod hg
  induction L generalizing s with
  | nil =>
      rw [List.prod_nil, show (1 : Perm (Fin n)).trans s = s by ext k; rfl]
      exact riEquiv_refl t s
  | cons γ L' ih =>
      rw [List.prod_cons, show (γ * L'.prod).trans s = L'.prod.trans (γ.trans s) by ext k; rfl]
      exact riEquiv_trans (riEquiv_of_step ((hL γ List.mem_cons_self).2 s))
        (ih (γ.trans s) fun δ hδ => hL δ (List.mem_cons_of_mem γ hδ))

/-- Every `g ∈ posCentralizer n` fixing position `0` can be realized on a normalized series by
position moves (i) and (ii) that keep every intermediate series normalized. -/
theorem riEquivNormalized_of_posCentralizer {n : ℕ} [NeZero n] (t : ZMod n) {s : Series n}
    (hs : IsNormalizedSeries s) {g : Perm (Fin n)} (hg : g ∈ posCentralizer n) (hg0 : g 0 = 0) :
    RIEquivNormalized t s (g.trans s) := by
  obtain ⟨L, hprod, hL⟩ := exists_pos_step_list t hg
  have hL' : ∀ γ ∈ L, γ 0 = 0 ∧ ∀ u : Series n, RIStep t u (γ.trans u) :=
    fun γ hγ => ⟨(hL γ hγ).1 0 hg0, (hL γ hγ).2⟩
  rw [← hprod]; clear hprod hL hg hg0
  induction L generalizing s with
  | nil =>
      rw [List.prod_nil, show (1 : Perm (Fin n)).trans s = s by ext k; rfl]
      exact riEquivNormalized_refl t s
  | cons γ L' ih =>
      have ⟨hγ0, hγs⟩ := hL' γ List.mem_cons_self
      have hs' : IsNormalizedSeries (γ.trans s) := by
        rw [isNormalizedSeries_iff, Equiv.trans_apply, hγ0]; exact (isNormalizedSeries_iff s).mp hs
      rw [List.prod_cons, show (γ * L'.prod).trans s = L'.prod.trans (γ.trans s) by ext k; rfl]
      exact riEquivNormalized_trans (riEquivNormalized_of_step hs hs' (hγs s))
        (ih hs' fun δ hδ => hL' δ (List.mem_cons_of_mem γ hδ))

/-- Every `h ∈ invFixCentralizer t` can be realized by a sequence of elementary inverse-pair
moves (iii) and (iv). -/
theorem riEquiv_of_invFixCentralizer {n : ℕ} (t : ZMod n) (s : Series n) {h : Perm (ZMod n)}
    (hh : h ∈ invFixCentralizer t) :
    RIEquiv t s (s.trans h) := by
  cases n with
  | zero => exact (s.symm 0).elim0
  | succ m =>
      obtain ⟨L, hprod, hL⟩ := exists_inv_step_list t hh
      rw [← hprod]; clear hprod hh
      induction L generalizing s with
      | nil =>
          rw [List.prod_nil, show s.trans (1 : Perm (ZMod (m + 1))) = s by ext k; rfl]
          exact riEquiv_refl t s
      | cons γ L' ih =>
          rw [List.prod_cons, show s.trans (γ * L'.prod) = (s.trans L'.prod).trans γ by ext k; rfl]
          exact riEquiv_trans (ih s fun δ hδ => hL δ (List.mem_cons_of_mem γ hδ))
            (riEquiv_of_step ((hL γ List.mem_cons_self).2 (s.trans L'.prod)))

/-- At `t = 0`, every `h ∈ invFixCentralizer 0` fixes `0` and can be realized on a normalized
series by inverse-pair moves (iii) and (iv) keeping every intermediate series normalized. -/
theorem riEquivNormalized_zero_of_invFixCentralizer {n : ℕ} [NeZero n] {s : Series n}
    (hs : IsNormalizedSeries s) {h : Perm (ZMod n)} (hh : h ∈ invFixCentralizer (0 : ZMod n)) :
    RIEquivNormalized 0 s (s.trans h) := by
  have hh0 : h 0 = 0 := (mem_invFixCentralizer_iff.mp hh).2 0 (by simp)
  obtain ⟨L, hprod, hL⟩ := exists_inv_step_list 0 hh
  have hL' : ∀ γ ∈ L, γ 0 = 0 ∧ ∀ u : Series n, RIStep 0 u (u.trans γ) :=
    fun γ hγ => ⟨(hL γ hγ).1 0 hh0, (hL γ hγ).2⟩
  have hprod0 : ∀ M : List (Perm (ZMod n)), (∀ δ ∈ M, δ 0 = 0) → M.prod 0 = 0 := fun M hM => by
    induction M with
    | nil => rfl
    | cons a M' ihM =>
        rw [List.prod_cons, Perm.mul_apply,
          ihM (fun δ hδ => hM δ (List.mem_cons_of_mem a hδ)), hM a List.mem_cons_self]
  rw [← hprod]; clear hprod hL hh hh0
  induction L generalizing s with
  | nil =>
      rw [List.prod_nil, show s.trans (1 : Perm (ZMod n)) = s by ext k; rfl]
      exact riEquivNormalized_refl 0 s
  | cons γ L' ih =>
      have ⟨hγ0, hγs⟩ := hL' γ List.mem_cons_self
      have hsL' : IsNormalizedSeries (s.trans L'.prod) := by
        rw [isNormalizedSeries_iff, Equiv.trans_apply, (isNormalizedSeries_iff s).mp hs,
          hprod0 L' fun δ hδ => (hL' δ (List.mem_cons_of_mem γ hδ)).1]
      have hsAll : IsNormalizedSeries ((s.trans L'.prod).trans γ) := by
        rw [isNormalizedSeries_iff, Equiv.trans_apply, (isNormalizedSeries_iff _).mp hsL', hγ0]
      rw [List.prod_cons, show s.trans (γ * L'.prod) = (s.trans L'.prod).trans γ by ext k; rfl]
      exact riEquivNormalized_trans
        (ih hs fun δ hδ => hL' δ (List.mem_cons_of_mem γ hδ))
        (riEquivNormalized_of_step hsL' hsAll (hγs (s.trans L'.prod)))

/-- Two series are `RIEquiv t`-equivalent if and only if one is obtained from the other by a
position permutation in `posCentralizer n` and a value permutation in `invFixCentralizer t`. -/
theorem riEquiv_iff_exists_centralizers {n : ℕ} (t : ZMod n) (s₁ s₂ : Series n) :
    RIEquiv t s₁ s₂ ↔
      ∃ g ∈ posCentralizer n, ∃ h ∈ invFixCentralizer t, s₂ = (g.trans s₁).trans h := by
  constructor
  · intro h
    induction h with
    | rel a b hstep =>
        cases hstep with
        | posPairs i j hi hj hij hij' =>
            exact ⟨swapPosPairsPerm i j, swapPosPairsPerm_mem_posCentralizer hi hj hij hij',
              1, Subgroup.one_mem _, by ext k; rfl⟩
        | posPair i =>
            exact ⟨swapPosPairPerm i, swapPosPairPerm_mem_posCentralizer i,
              1, Subgroup.one_mem _, by ext k; rfl⟩
        | invPairs x y hx hy hxy hxy' =>
            exact ⟨1, Subgroup.one_mem _, swapInvPairsPerm t x y,
              swapInvPairsPerm_mem_invFixCentralizer t hx hy hxy hxy', by ext k; rfl⟩
        | invPair x =>
            exact ⟨1, Subgroup.one_mem _, swapInvPairPerm t x,
              swapInvPairPerm_mem_invFixCentralizer t x, by ext k; rfl⟩
    | refl a => exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by ext k; rfl⟩
    | symm a b _ ih =>
        obtain ⟨g, hg, h, hh, rfl⟩ := ih
        exact ⟨g⁻¹, Subgroup.inv_mem _ hg, h⁻¹, Subgroup.inv_mem _ hh,
          by ext k; simp [Equiv.Perm.inv_def]⟩
    | trans a b c _ _ ih₁ ih₂ =>
        obtain ⟨g₁, hg₁, h₁, hh₁, rfl⟩ := ih₁
        obtain ⟨g₂, hg₂, h₂, hh₂, rfl⟩ := ih₂
        exact ⟨g₁ * g₂, Subgroup.mul_mem _ hg₁ hg₂, h₂ * h₁, Subgroup.mul_mem _ hh₂ hh₁,
          by ext k; rfl⟩
  · rintro ⟨g, hg, h, hh, rfl⟩
    exact riEquiv_trans (riEquiv_of_posCentralizer t s₁ hg)
      (riEquiv_of_invFixCentralizer t (g.trans s₁) hh)

/-! ### Section 5.3: Soundness of the RI Classification -/

/-- Position permutations in `posCentralizer n` leave the mirror involution of a series
completely unchanged. -/
theorem mirrorInvolution_trans_left {n : ℕ} {g : Perm (Fin n)} (hg : g ∈ posCentralizer n)
    (s : Series n) :
    mirrorInvolution (g.trans s) = mirrorInvolution s := by
  ext x
  simp only [mirrorInvolution_apply, Equiv.trans_apply, Equiv.symm_trans_apply]
  have hrev_symm : ∀ j : Fin n, Fin.rev (g.symm j) = g.symm (Fin.rev j) := fun j =>
    g.injective (by rw [posCentralizer_apply_rev hg, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply])
  rw [hrev_symm, Equiv.apply_symm_apply]

/-- Applying a value permutation `h` to a series conjugates its mirror involution by `h`. -/
private theorem mirrorInvolution_trans_right {n : ℕ} (s : Series n) (h : Perm (ZMod n)) :
    mirrorInvolution (s.trans h) = h * mirrorInvolution s * h⁻¹ := by
  ext x; simp [mirrorInvolution_apply, Equiv.Perm.inv_def]

/-- Operations (i) and (ii) (`g ∈ posCentralizer n`) leave `ppRIFixed t` unchanged. -/
theorem ppRIFixed_posCentralizer {n : ℕ} (t : ZMod n) {g : Perm (Fin n)}
    (hg : g ∈ posCentralizer n) (s : Series n) :
    ppRIFixed t (g.trans s) = ppRIFixed t s := by
  rw [ppRIFixed_def, ppRIFixed_def, mirrorInvolution_trans_left hg]

/-- Operations (iii) and (iv) (`h ∈ invFixCentralizer t`) conjugate `ppRIFixed t` by `h`. -/
theorem ppRIFixed_invFixCentralizer {n : ℕ} (t : ZMod n) {h : Perm (ZMod n)}
    (hh : h ∈ invFixCentralizer t) (s : Series n) :
    ppRIFixed t (s.trans h) = h * ppRIFixed t s * h⁻¹ := by
  rw [ppRIFixed_def, ppRIFixed_def, mirrorInvolution_trans_right]
  have hcomm : h * invTransPerm t = invTransPerm t * h := (mem_invFixCentralizer_iff.mp hh).1
  calc
    invTransPerm t * (h * mirrorInvolution s * h⁻¹)
        = (invTransPerm t * h) * mirrorInvolution s * h⁻¹ := by group
    _ = (h * invTransPerm t) * mirrorInvolution s * h⁻¹ := by rw [← hcomm]
    _ = h * (invTransPerm t * mirrorInvolution s) * h⁻¹ := by group

/-- Soundness of the RI classification: `RIEquiv t`-equivalent series generate proliferating
permutations with the same full cycle type. -/
theorem fullCycleType_ppRIFixed_eq_of_riEquiv {n : ℕ} [NeZero n] {t : ZMod n} {s₁ s₂ : Series n}
    (h : RIEquiv t s₁ s₂) :
    (ppRIFixed t s₁).fullCycleType = (ppRIFixed t s₂).fullCycleType := by
  obtain ⟨g, hg, k, hk, rfl⟩ := (riEquiv_iff_exists_centralizers t s₁ s₂).mp h
  rw [ppRIFixed_invFixCentralizer t hk, ppRIFixed_posCentralizer t hg,
    Equiv.Perm.fullCycleType_conj]

/-! ### Section 5.4: Conjugacy of Products of Involutions and RI Completeness -/

private theorem sameCycle_apply_right_iff {α : Type*} (σ : Perm α) (a x : α) :
    σ.SameCycle a (σ x) ↔ σ.SameCycle a x := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - 1, by
      rw [sub_eq_add_neg, add_comm, zpow_add, Perm.mul_apply, hk, zpow_neg_one, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hk]⟩

private theorem zmod_cast_ring {m n : ℕ} (h : m = n) :
    let c : ZMod m ≃ ZMod n := Equiv.cast (congrArg ZMod h)
    (∀ a b, c (a + b) = c a + c b) ∧ c 1 = 1 ∧ (∀ a, c (-a) = -c a) ∧ c 0 = 0 := by
  subst h; exact ⟨fun _ _ => rfl, rfl, fun _ => rfl, rfl⟩

/-- Restricting a permutation `σ` to an invariant predicate `P`. -/
private def restrictPerm {α : Type*} (P : α → Prop) (σ : Perm α)
    (hP : ∀ x, P (σ x) ↔ P x) : Perm {x : α // P x} where
  toFun x := ⟨σ x.1, (hP x.1).mpr x.2⟩
  invFun x := ⟨σ⁻¹ x.1, (hP (σ⁻¹ x.1)).mp (by simpa using x.2)⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
  right_inv x := Subtype.ext (σ.apply_symm_apply x.1)

private theorem restrictPerm_apply {α : Type*} (P : α → Prop) (σ : Perm α)
    (hP : ∀ x, P (σ x) ↔ P x) (x : {x : α // P x}) :
    (restrictPerm P σ hP x).1 = σ x.1 := rfl

private theorem restrictPerm_mul {α : Type*} (P : α → Prop) (σ τ : Perm α)
    (hσ : ∀ x, P (σ x) ↔ P x) (hτ : ∀ x, P (τ x) ↔ P x)
    (hστ : ∀ x, P ((σ * τ) x) ↔ P x) :
    restrictPerm P (σ * τ) hστ = restrictPerm P σ hσ * restrictPerm P τ hτ := by ext x; rfl

private theorem restrictPerm_involution {α : Type*} (P : α → Prop) {ι : Perm α}
    (hι : ι * ι = 1) (hP : ∀ x, P (ι x) ↔ P x) :
    restrictPerm P ι hP * restrictPerm P ι hP = 1 := by
  ext x; simpa [Perm.mul_apply, restrictPerm_apply] using DFunLike.congr_fun hι x.1

private theorem restrictPerm_zpow_val {α : Type*} (P : α → Prop) (σ : Perm α)
    (hP : ∀ x, P (σ x) ↔ P x) (k : ℤ) (x : {x : α // P x}) :
    (((restrictPerm P σ hP) ^ k) x).1 = (σ ^ k) x.1 := by
  have hpow : ∀ (m : ℕ) (y : {x : α // P x}), (((restrictPerm P σ hP) ^ m) y).1 = (σ ^ m) y.1 := by
    intro m
    induction m with
    | zero => intro y; rfl
    | succ m ih =>
        intro y
        rw [pow_succ', Perm.mul_apply, restrictPerm_apply, ih, pow_succ', Perm.mul_apply]
  cases k with
  | ofNat m => simpa using hpow m x
  | negSucc m =>
      have h1 := hpow (m + 1) (((restrictPerm P σ hP) ^ Int.negSucc m) x)
      have h2 : ((restrictPerm P σ hP) ^ (m + 1)) (((restrictPerm P σ hP) ^ Int.negSucc m) x) = x :=
        by rw [← Perm.mul_apply, zpow_negSucc, mul_inv_cancel, Perm.one_apply]
      rw [h2] at h1
      have h3 := congrArg (((σ ^ (m + 1))⁻¹ : Perm α)) h1.symm
      simpa [zpow_negSucc] using h3

private theorem fullCycleType_split_pred {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (P : α → Prop) [DecidablePred P] (hP : ∀ x, P (σ x) ↔ P x) :
    σ.fullCycleType =
      (restrictPerm P σ hP).fullCycleType +
        (restrictPerm (fun x => ¬ P x) σ (fun x => not_congr (hP x))).fullCycleType := by
  let e : {x : α // P x} ⊕ {x : α // ¬ P x} ≃ α := Equiv.sumCompl P
  have hconj : e.permCongr (Perm.sumCongr (restrictPerm P σ hP)
      (restrictPerm (fun x => ¬ P x) σ (fun x => not_congr (hP x)))) = σ := by
    ext x
    by_cases hx : P x
    · have hs : e.symm x = Sum.inl ⟨x, hx⟩ := e.injective (by simp [e, hx])
      simp [Equiv.permCongr_apply, hs, e, restrictPerm_apply]
    · have hs : e.symm x = Sum.inr ⟨x, hx⟩ := e.injective (by simp [e, hx])
      simp [Equiv.permCongr_apply, hs, e, restrictPerm_apply]
  calc
    σ.fullCycleType = (e.permCongr (Perm.sumCongr (restrictPerm P σ hP)
        (restrictPerm (fun x => ¬ P x) σ (fun x => not_congr (hP x))))).fullCycleType := by
      rw [hconj]
    _ = (restrictPerm P σ hP).fullCycleType +
        (restrictPerm (fun x => ¬ P x) σ (fun x => not_congr (hP x))).fullCycleType := by
      rw [Equiv.Perm.fullCycleType_permCongr, Equiv.Perm.fullCycleType_def,
        Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_def,
        Equiv.Perm.parts_partition_sumCongr]

private def glueEquiv {α β : Type*} (P₁ : α → Prop) (P₂ : β → Prop)
    [DecidablePred P₁] [DecidablePred P₂]
    (eIn : {x : α // P₁ x} ≃ {y : β // P₂ y})
    (eOut : {x : α // ¬ P₁ x} ≃ {y : β // ¬ P₂ y}) : α ≃ β :=
  (Equiv.sumCompl P₁).symm.trans ((Equiv.sumCongr eIn eOut).trans (Equiv.sumCompl P₂))

private theorem glueEquiv_apply_pos {α β : Type*} {P₁ : α → Prop} {P₂ : β → Prop}
    [DecidablePred P₁] [DecidablePred P₂]
    (eIn : {x : α // P₁ x} ≃ {y : β // P₂ y})
    (eOut : {x : α // ¬ P₁ x} ≃ {y : β // ¬ P₂ y}) {x : α} (hx : P₁ x) :
    glueEquiv P₁ P₂ eIn eOut x = (eIn ⟨x, hx⟩).1 := by
  have h1 : (Equiv.sumCompl P₁).symm x = Sum.inl ⟨x, hx⟩ :=
    (Equiv.sumCompl P₁).injective (by simp [hx])
  simp [glueEquiv, h1]

private theorem glueEquiv_comm {α β : Type*} {P₁ : α → Prop} {P₂ : β → Prop}
    [DecidablePred P₁] [DecidablePred P₂]
    (eIn : {x : α // P₁ x} ≃ {y : β // P₂ y})
    (eOut : {x : α // ¬ P₁ x} ≃ {y : β // ¬ P₂ y})
    {τ₁ : Perm α} {τ₂ : Perm β}
    (hP₁ : ∀ x, P₁ (τ₁ x) ↔ P₁ x) (hP₂ : ∀ y, P₂ (τ₂ y) ↔ P₂ y)
    (hIn : ∀ x : {x : α // P₁ x}, (eIn (restrictPerm P₁ τ₁ hP₁ x)).1 = τ₂ (eIn x).1)
    (hOut : ∀ x : {x : α // ¬ P₁ x},
      eOut (restrictPerm (fun x => ¬ P₁ x) τ₁ (fun x => not_congr (hP₁ x)) x) =
        restrictPerm (fun y => ¬ P₂ y) τ₂ (fun y => not_congr (hP₂ y)) (eOut x)) (x : α) :
    glueEquiv P₁ P₂ eIn eOut (τ₁ x) = τ₂ (glueEquiv P₁ P₂ eIn eOut x) := by
  by_cases hx : P₁ x
  · rw [glueEquiv_apply_pos eIn eOut ((hP₁ x).mpr hx), glueEquiv_apply_pos eIn eOut hx]
    exact hIn ⟨x, hx⟩
  · have hx' : ¬ P₁ (τ₁ x) := fun h => hx ((hP₁ x).mp h)
    have h1 : (Equiv.sumCompl P₁).symm (τ₁ x) = Sum.inr ⟨τ₁ x, hx'⟩ :=
      (Equiv.sumCompl P₁).injective (by simp [hx'])
    have h2 : (Equiv.sumCompl P₁).symm x = Sum.inr ⟨x, hx⟩ :=
      (Equiv.sumCompl P₁).injective (by simp [hx])
    have h3 : (eOut ⟨τ₁ x, hx'⟩).1 = τ₂ (eOut ⟨x, hx⟩).1 :=
      congrArg Subtype.val (hOut ⟨x, hx⟩)
    simpa [glueEquiv, h1, h2] using h3

private theorem mem_fullCycleType_iff_exists_minimalPeriod {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (k : ℕ) :
    k ∈ σ.fullCycleType ↔ ∃ x : α, Function.minimalPeriod σ x = k := by
  classical
  let Q := Quotient (SameCycle.setoid σ)
  let f : Q → ℕ := Quotient.lift (Function.minimalPeriod σ) fun _ _ h =>
    Equiv.Perm.SameCycle.minimalPeriod_eq h
  rw [Equiv.Perm.fullCycleType_eq_map_univ (σ := σ) (Equiv.refl Q) (f := f) (fun _ => rfl),
    Multiset.mem_map]
  constructor
  · rintro ⟨q, -, hq⟩; obtain ⟨x, rfl⟩ := Quotient.exists_rep q; exact ⟨x, hq⟩
  · rintro ⟨x, hx⟩; exact ⟨Quotient.mk (SameCycle.setoid σ) x, Finset.mem_univ _, hx⟩

private theorem minimalPeriod_pos_of_finite' {α : Type*} [Finite α] (σ : Perm α) (x : α) :
    0 < Function.minimalPeriod σ x := by
  have hper : Function.IsPeriodicPt σ (orderOf σ) x := by
    simp [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, pow_orderOf_eq_one]
  exact hper.minimalPeriod_pos (orderOf_pos σ)

private theorem zpow_apply_eq_pow_zmod_val' {α : Type*} [Finite α] (σ : Perm α) (x : α) (m : ℤ) :
    (σ ^ m) x = (σ ^ (m : ZMod (Function.minimalPeriod σ x)).val) x := by
  set k := Function.minimalPeriod σ x
  have : NeZero k := ⟨Nat.pos_iff_ne_zero.mp (minimalPeriod_pos_of_finite' σ x)⟩
  have hkper : (σ ^ k) x = x := by
    rw [Perm.coe_pow]; exact Function.isPeriodicPt_minimalPeriod σ x
  have hzk : ∀ q : ℤ, (σ ^ (q * k)) x = x := fun q => by
    rw [mul_comm, zpow_mul, zpow_natCast]
    have hpow : ∀ n : ℕ, ((σ ^ k) ^ n) x = x := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Perm.mul_apply, ih, hkper]
    cases q with
    | ofNat n => simpa using hpow n
    | negSucc n =>
        simpa [zpow_negSucc] using (congrArg ((((σ ^ k) ^ (n + 1))⁻¹ : Perm α)) (hpow (n + 1))).symm
  set r : ℕ := (m : ZMod k).val
  obtain ⟨q, hq⟩ : (k : ℤ) ∣ m - (r : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast [r]; simp
  rw [show m = (r : ℤ) + q * (k : ℤ) by rw [mul_comm] at hq; omega, zpow_add, Perm.mul_apply,
    hzk q, zpow_natCast]

private theorem fullCycleType_transposePerm_one' (k : ℕ) [NeZero k] :
    (transposePerm (1 : ZMod k)).fullCycleType = {k} := by
  rw [fullCycleType_transposePerm]
  have hgcd : Nat.gcd k (1 : ZMod k).val = 1 := by
    rcases eq_or_ne k 1 with rfl | hk1
    · decide
    · rw [ZMod.val_one'' (by have := NeZero.ne k; omega), Nat.gcd_one_right]
  rw [hgcd, Nat.div_one, Multiset.replicate_one]

/-- Parametrization of a single `σ`-orbit `{x | σ.SameCycle a x}` by `ZMod k`. -/
private noncomputable def singleOrbitEquiv {α : Type*} [Finite α] (σ : Perm α) (a : α) :
    ZMod (Function.minimalPeriod σ a) ≃ {x : α // σ.SameCycle a x} := by
  set k := Function.minimalPeriod σ a
  have : NeZero k := ⟨Nat.pos_iff_ne_zero.mp (minimalPeriod_pos_of_finite' σ a)⟩
  refine Equiv.ofBijective
    (fun j : ZMod k => ⟨(σ ^ j.val) a, ⟨(j.val : ℤ), by rw [zpow_natCast]⟩⟩) ⟨?_, ?_⟩
  · intro i j hij
    exact ZMod.val_injective k ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      i.val_lt j.val_lt).mp (by simpa [Perm.coe_pow] using congrArg Subtype.val hij))
  · rintro ⟨y, m, rfl⟩
    exact ⟨(m : ZMod k), Subtype.ext (zpow_apply_eq_pow_zmod_val' σ a m).symm⟩

private theorem singleOrbitEquiv_apply {α : Type*} [Finite α] (σ : Perm α) (a : α)
    (j : ZMod (Function.minimalPeriod σ a)) :
    (singleOrbitEquiv σ a j).1 = (σ ^ j.val) a := rfl

private theorem singleOrbitEquiv_step {α : Type*} [Finite α] (σ : Perm α) (a : α)
    (j : ZMod (Function.minimalPeriod σ a)) :
    σ (singleOrbitEquiv σ a j).1 = (singleOrbitEquiv σ a (j + 1)).1 := by
  have : NeZero (Function.minimalPeriod σ a) :=
    ⟨Nat.pos_iff_ne_zero.mp (minimalPeriod_pos_of_finite' σ a)⟩
  simp only [singleOrbitEquiv_apply]
  have h1 : σ ((σ ^ j.val) a) = (σ ^ ((j.val : ℤ) + 1)) a := by
    rw [add_comm, zpow_add, zpow_one, zpow_natCast, Perm.mul_apply]
  rw [h1, zpow_apply_eq_pow_zmod_val' σ a]
  congr 2; simp

private theorem singleOrbitEquiv_ι {α : Type*} [Finite α] {ι ρ : Perm α}
    (hι : ι * ι = 1) (hρ : ρ * ρ = 1) {x₀ : α} (hx₀ : ι x₀ = x₀)
    (j : ZMod (Function.minimalPeriod (ι * ρ) x₀)) :
    ι (singleOrbitEquiv (ι * ρ) x₀ j).1 = (singleOrbitEquiv (ι * ρ) x₀ (-j)).1 := by
  have : NeZero (Function.minimalPeriod (ι * ρ) x₀) :=
    ⟨Nat.pos_iff_ne_zero.mp (minimalPeriod_pos_of_finite' (ι * ρ) x₀)⟩
  simp only [singleOrbitEquiv_apply]
  have h1 := involution_apply_zpow hι hρ (j.val : ℤ) x₀
  rw [zpow_natCast, hx₀] at h1
  rw [h1, zpow_apply_eq_pow_zmod_val' (ι * ρ) x₀]
  have hcast : ((-(j.val : ℤ) : ℤ) : ZMod (Function.minimalPeriod (ι * ρ) x₀)) = -j := by
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact congrArg (fun m => ((ι * ρ) ^ m) x₀) (congrArg ZMod.val hcast)

private theorem fullCycleType_restrict_singleOrbit {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (a : α) :
    (restrictPerm (fun x => σ.SameCycle a x) σ
      (fun x => sameCycle_apply_right_iff σ a x)).fullCycleType =
      {Function.minimalPeriod σ a} := by
  have : NeZero (Function.minimalPeriod σ a) :=
    ⟨Nat.pos_iff_ne_zero.mp (minimalPeriod_pos_of_finite' σ a)⟩
  let φ := singleOrbitEquiv σ a
  have hconj : φ.permCongr (transposePerm (1 : ZMod (Function.minimalPeriod σ a))) =
      restrictPerm (fun x => σ.SameCycle a x) σ (fun x => sameCycle_apply_right_iff σ a x) := by
    ext z
    obtain ⟨j, rfl⟩ := φ.surjective z
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, restrictPerm_apply,
      transposePerm_apply]
    exact (singleOrbitEquiv_step σ a j).symm
  rw [← hconj, Equiv.Perm.fullCycleType_permCongr, fullCycleType_transposePerm_one']

/-- Parametrization of a paired non-`ι`-invariant orbit by `ZMod k ⊕ ZMod k`. -/
private noncomputable def pairedOrbitEquiv {α : Type*} [Finite α] {ι ρ : Perm α}
    (hι : ι * ι = 1) (hρ : ρ * ρ = 1) {a : α} (hno : ¬ (ι * ρ).SameCycle a (ι a)) :
    ZMod (Function.minimalPeriod (ι * ρ) a) ⊕ ZMod (Function.minimalPeriod (ι * ρ) a) ≃
      {x : α // (ι * ρ).SameCycle a x ∨ (ι * ρ).SameCycle (ι a) x} := by
  set σ := ι * ρ
  set k := Function.minimalPeriod σ a
  have : NeZero k := ⟨Nat.pos_iff_ne_zero.mp (minimalPeriod_pos_of_finite' σ a)⟩
  have hι_self : ∀ x, ι (ι x) = x := fun x => by
    simpa [Perm.mul_apply] using DFunLike.congr_fun hι x
  let f : ZMod k ⊕ ZMod k → {x : α // σ.SameCycle a x ∨ σ.SameCycle (ι a) x}
    | .inl j => ⟨(σ ^ j.val) a, Or.inl ⟨(j.val : ℤ), by rw [zpow_natCast]⟩⟩
    | .inr j => ⟨ι ((σ ^ j.val) a), Or.inr
        ⟨-(j.val : ℤ), by rw [← involution_apply_zpow hι hρ (j.val : ℤ) a, zpow_natCast]⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · have hcross : ∀ i j : ZMod k, (σ ^ i.val) a ≠ ι ((σ ^ j.val) a) := fun i j heq => by
      have h1 : σ.SameCycle a ((σ ^ i.val) a) := ⟨(i.val : ℤ), by rw [zpow_natCast]⟩
      have h2 : σ.SameCycle (ι a) (ι ((σ ^ j.val) a)) :=
        ⟨-(j.val : ℤ), by rw [← involution_apply_zpow hι hρ (j.val : ℤ) a, zpow_natCast]⟩
      exact hno (h1.trans (heq ▸ h2.symm))
    rintro (i | i) (j | j) huv
    · have heq : (σ ^ i.val) a = (σ ^ j.val) a := congrArg Subtype.val huv
      exact congrArg Sum.inl ((singleOrbitEquiv σ a).injective (Subtype.ext heq))
    · exact False.elim (hcross i j (congrArg Subtype.val huv))
    · exact False.elim (hcross j i (congrArg Subtype.val huv).symm)
    · have heq : ι ((σ ^ i.val) a) = ι ((σ ^ j.val) a) := congrArg Subtype.val huv
      exact congrArg Sum.inr ((singleOrbitEquiv σ a).injective (Subtype.ext (ι.injective heq)))
  · rintro ⟨y, hy | hy⟩
    · obtain ⟨j, hj⟩ := (singleOrbitEquiv σ a).surjective ⟨y, hy⟩
      have heq : (σ ^ j.val) a = y := congrArg Subtype.val hj
      exact ⟨.inl j, Subtype.ext heq⟩
    · obtain ⟨j, hj⟩ := (singleOrbitEquiv σ a).surjective
        ⟨ι y, by simpa [hι_self] using (sameCycle_involution_iff hι hρ (ι a) y).mpr hy⟩
      have heq : (σ ^ j.val) a = ι y := congrArg Subtype.val hj
      exact ⟨.inr j, Subtype.ext (by simpa [f, hι_self] using congrArg ι heq)⟩

private theorem pairedOrbitEquiv_inl {α : Type*} [Finite α] {ι ρ : Perm α}
    (hι : ι * ι = 1) (hρ : ρ * ρ = 1) {a : α} (hno : ¬ (ι * ρ).SameCycle a (ι a))
    (j : ZMod (Function.minimalPeriod (ι * ρ) a)) :
    (pairedOrbitEquiv hι hρ hno (.inl j)).1 = ((ι * ρ) ^ j.val) a := rfl

private theorem pairedOrbitEquiv_inr {α : Type*} [Finite α] {ι ρ : Perm α}
    (hι : ι * ι = 1) (hρ : ρ * ρ = 1) {a : α} (hno : ¬ (ι * ρ).SameCycle a (ι a))
    (j : ZMod (Function.minimalPeriod (ι * ρ) a)) :
    (pairedOrbitEquiv hι hρ hno (.inr j)).1 = ι (((ι * ρ) ^ j.val) a) := rfl

private theorem pairedOrbitEquiv_ι {α : Type*} [Finite α] {ι ρ : Perm α}
    (hι : ι * ι = 1) (hρ : ρ * ρ = 1) {a : α} (hno : ¬ (ι * ρ).SameCycle a (ι a))
    (z : ZMod (Function.minimalPeriod (ι * ρ) a) ⊕ ZMod (Function.minimalPeriod (ι * ρ) a)) :
    ι (pairedOrbitEquiv hι hρ hno z).1 =
      (pairedOrbitEquiv hι hρ hno (Equiv.sumComm _ _ z)).1 := by
  have hι_self : ∀ x, ι (ι x) = x := fun x => by
    simpa [Perm.mul_apply] using DFunLike.congr_fun hι x
  cases z with
  | inl j => rfl
  | inr j => exact hι_self _

private theorem pairedOrbitEquiv_σ {α : Type*} [Finite α] {ι ρ : Perm α}
    (hι : ι * ι = 1) (hρ : ρ * ρ = 1) {a : α} (hno : ¬ (ι * ρ).SameCycle a (ι a))
    (z : ZMod (Function.minimalPeriod (ι * ρ) a) ⊕ ZMod (Function.minimalPeriod (ι * ρ) a)) :
    (ι * ρ) (pairedOrbitEquiv hι hρ hno z).1 =
      (pairedOrbitEquiv hι hρ hno
        (Perm.sumCongr (transposePerm 1) (transposePerm (-1)) z)).1 := by
  have : NeZero (Function.minimalPeriod (ι * ρ) a) :=
    ⟨Nat.pos_iff_ne_zero.mp (minimalPeriod_pos_of_finite' (ι * ρ) a)⟩
  cases z with
  | inl j =>
      simpa only [Perm.sumCongr_apply, Sum.map_inl, transposePerm_apply, pairedOrbitEquiv_inl,
        singleOrbitEquiv_apply] using singleOrbitEquiv_step (ι * ρ) a j
  | inr j =>
      simp only [Perm.sumCongr_apply, Sum.map_inr, transposePerm_apply, pairedOrbitEquiv_inr]
      have h1 := involution_apply_zpow hι hρ (-1 : ℤ) (((ι * ρ) ^ j.val) a)
      simp only [neg_neg, zpow_one] at h1
      have hstep : (ι * ρ) (ι (((ι * ρ) ^ j.val) a)) = ι (((ι * ρ) ^ ((j.val : ℤ) - 1)) a) := by
        rw [← h1]
        congr 1
        rw [← zpow_natCast (ι * ρ) j.val, ← Perm.mul_apply, ← zpow_add,
          show (-1 : ℤ) + (j.val : ℤ) = (j.val : ℤ) - 1 by ring]
      rw [hstep, zpow_apply_eq_pow_zmod_val' (ι * ρ) a]
      have hcast : (((j.val : ℤ) - 1 : ℤ) : ZMod (Function.minimalPeriod (ι * ρ) a)) = j + -1 := by
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val, sub_eq_add_neg]
      exact congrArg (fun m => ι (((ι * ρ) ^ m) a)) (congrArg ZMod.val hcast)

private theorem fullCycleType_restrict_pairedOrbit {α : Type*} [Fintype α] [DecidableEq α]
    {ι ρ : Perm α} (hι : ι * ι = 1) (hρ : ρ * ρ = 1) {a : α} (hno : ¬ (ι * ρ).SameCycle a (ι a)) :
    (restrictPerm (fun x => (ι * ρ).SameCycle a x ∨ (ι * ρ).SameCycle (ι a) x) (ι * ρ)
      (fun x => by simp only [sameCycle_apply_right_iff])).fullCycleType =
      {Function.minimalPeriod (ι * ρ) a, Function.minimalPeriod (ι * ρ) a} := by
  set k := Function.minimalPeriod (ι * ρ) a
  have : NeZero k := ⟨Nat.pos_iff_ne_zero.mp (minimalPeriod_pos_of_finite' (ι * ρ) a)⟩
  let φ := pairedOrbitEquiv hι hρ hno
  have hconj : φ.permCongr (Perm.sumCongr (transposePerm (1 : ZMod k))
      (transposePerm (-1 : ZMod k))) =
      restrictPerm (fun x => (ι * ρ).SameCycle a x ∨ (ι * ρ).SameCycle (ι a) x) (ι * ρ)
        (fun x => by simp only [sameCycle_apply_right_iff]) := by
    ext z
    obtain ⟨w, rfl⟩ := φ.surjective z
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, restrictPerm_apply]
    exact (pairedOrbitEquiv_σ hι hρ hno w).symm
  have hct_neg : (transposePerm (-1 : ZMod k)).fullCycleType = {k} := by
    rw [← transposePerm_inv, Equiv.Perm.fullCycleType_inv, fullCycleType_transposePerm_one' k]
  rw [← hconj, Equiv.Perm.fullCycleType_permCongr, Equiv.Perm.fullCycleType_def,
    Equiv.Perm.parts_partition_sumCongr, ← Equiv.Perm.fullCycleType_def,
    ← Equiv.Perm.fullCycleType_def, fullCycleType_transposePerm_one' k, hct_neg]
  rfl

/-- Conjugacy theorem in the fixed-point-free pairing regime: if neither `ι₁ * ρ₁` nor `ι₂ * ρ₂`
has any `ι`-invariant orbit and their full cycle types agree, then there is a bijection intertwining
both `ι` and `ι * ρ`. -/
private theorem exists_equiv_conj_involution_pair_free.{u} :
    ∀ {n : ℕ} {α β : Type u} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β],
      Fintype.card α = n →
      ∀ {ι₁ ρ₁ : Perm α} {ι₂ ρ₂ : Perm β},
        ι₁ * ι₁ = 1 → ρ₁ * ρ₁ = 1 → ι₂ * ι₂ = 1 → ρ₂ * ρ₂ = 1 →
        (∀ x, ¬ (ι₁ * ρ₁).SameCycle x (ι₁ x)) →
        (∀ y, ¬ (ι₂ * ρ₂).SameCycle y (ι₂ y)) →
        (ι₁ * ρ₁).fullCycleType = (ι₂ * ρ₂).fullCycleType →
        ∃ e : α ≃ β,
          (∀ x, e (ι₁ x) = ι₂ (e x)) ∧ (∀ x, e ((ι₁ * ρ₁) x) = (ι₂ * ρ₂) (e x)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α β _ _ _ _ hcardα ι₁ ρ₁ ι₂ ρ₂ hι₁ hρ₁ hι₂ hρ₂ hno₁ hno₂ hct
    classical
    by_cases hn0 : n = 0
    · subst hn0
      have hcardβ : Fintype.card β = 0 := by
        have h1 := Equiv.Perm.sum_fullCycleType (ι₁ * ρ₁)
        have h2 := Equiv.Perm.sum_fullCycleType (ι₂ * ρ₂)
        rw [hct] at h1; omega
      have : IsEmpty α := Fintype.card_eq_zero_iff.mp hcardα
      have : IsEmpty β := Fintype.card_eq_zero_iff.mp hcardβ
      exact ⟨Equiv.equivOfIsEmpty α β, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
    · obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card α by omega)
      set σ₁ := ι₁ * ρ₁
      set σ₂ := ι₂ * ρ₂
      set k := Function.minimalPeriod σ₁ a
      obtain ⟨b, hb⟩ := (mem_fullCycleType_iff_exists_minimalPeriod σ₂ k).mp
        (by rw [← hct, mem_fullCycleType_iff_exists_minimalPeriod]; exact ⟨a, rfl⟩)
      have hι₁_self : ∀ x, ι₁ (ι₁ x) = x := fun x => by
        simpa [Perm.mul_apply] using DFunLike.congr_fun hι₁ x
      have hι₂_self : ∀ y, ι₂ (ι₂ y) = y := fun y => by
        simpa [Perm.mul_apply] using DFunLike.congr_fun hι₂ y
      let P₁ : α → Prop := fun x => σ₁.SameCycle a x ∨ σ₁.SameCycle (ι₁ a) x
      let P₂ : β → Prop := fun y => σ₂.SameCycle b y ∨ σ₂.SameCycle (ι₂ b) y
      have hP₁σ : ∀ x, P₁ (σ₁ x) ↔ P₁ x := fun x => by simp only [P₁, sameCycle_apply_right_iff]
      have hP₂σ : ∀ y, P₂ (σ₂ y) ↔ P₂ y := fun y => by simp only [P₂, sameCycle_apply_right_iff]
      have hP₁ι : ∀ x, P₁ (ι₁ x) ↔ P₁ x := fun x => by
        simp only [P₁]
        rw [← sameCycle_involution_iff hι₁ hρ₁ a (ι₁ x), hι₁_self,
          ← sameCycle_involution_iff hι₁ hρ₁ (ι₁ a) (ι₁ x), hι₁_self, hι₁_self, or_comm]
      have hP₂ι : ∀ y, P₂ (ι₂ y) ↔ P₂ y := fun y => by
        simp only [P₂]
        rw [← sameCycle_involution_iff hι₂ hρ₂ b (ι₂ y), hι₂_self,
          ← sameCycle_involution_iff hι₂ hρ₂ (ι₂ b) (ι₂ y), hι₂_self, hι₂_self, or_comm]
      have hP₁ρ : ∀ x, P₁ (ρ₁ x) ↔ P₁ x := fun x => by
        rw [show ρ₁ = ι₁ * σ₁ by simp [σ₁, ← mul_assoc, hι₁], Perm.mul_apply, hP₁ι, hP₁σ]
      have hP₂ρ : ∀ y, P₂ (ρ₂ y) ↔ P₂ y := fun y => by
        rw [show ρ₂ = ι₂ * σ₂ by simp [σ₂, ← mul_assoc, hι₂], Perm.mul_apply, hP₂ι, hP₂σ]
      let c : ZMod k ≃ ZMod (Function.minimalPeriod σ₂ b) := Equiv.cast (congrArg ZMod hb.symm)
      obtain ⟨hc_add, hc_one, hc_neg, -⟩ := zmod_cast_ring hb.symm
      let eO : {x : α // P₁ x} ≃ {y : β // P₂ y} :=
        (pairedOrbitEquiv hι₁ hρ₁ (hno₁ a)).symm.trans
          ((Equiv.sumCongr c c).trans (pairedOrbitEquiv hι₂ hρ₂ (hno₂ b)))
      have heO_ι : ∀ x : {x : α // P₁ x}, (eO (restrictPerm P₁ ι₁ hP₁ι x)).1 = ι₂ (eO x).1 := by
        intro x
        obtain ⟨z, rfl⟩ := (pairedOrbitEquiv hι₁ hρ₁ (hno₁ a)).surjective x
        rw [show restrictPerm P₁ ι₁ hP₁ι (pairedOrbitEquiv hι₁ hρ₁ (hno₁ a) z) =
          pairedOrbitEquiv hι₁ hρ₁ (hno₁ a) (Equiv.sumComm _ _ z) from
          Subtype.ext (pairedOrbitEquiv_ι hι₁ hρ₁ (hno₁ a) z)]
        simp only [eO, Equiv.trans_apply, Equiv.symm_apply_apply]
        have hswap : Equiv.sumCongr c c (Equiv.sumComm _ _ z) =
            Equiv.sumComm _ _ (Equiv.sumCongr c c z) := by cases z <;> rfl
        rw [hswap, ← pairedOrbitEquiv_ι hι₂ hρ₂ (hno₂ b)]
      have heO_σ : ∀ x : {x : α // P₁ x}, (eO (restrictPerm P₁ σ₁ hP₁σ x)).1 = σ₂ (eO x).1 := by
        intro x
        obtain ⟨z, rfl⟩ := (pairedOrbitEquiv hι₁ hρ₁ (hno₁ a)).surjective x
        rw [show restrictPerm P₁ σ₁ hP₁σ (pairedOrbitEquiv hι₁ hρ₁ (hno₁ a) z) =
          pairedOrbitEquiv hι₁ hρ₁ (hno₁ a) (Perm.sumCongr (transposePerm 1) (transposePerm (-1)) z)
          from Subtype.ext (pairedOrbitEquiv_σ hι₁ hρ₁ (hno₁ a) z)]
        simp only [eO, Equiv.trans_apply, Equiv.symm_apply_apply]
        have htr : Equiv.sumCongr c c (Perm.sumCongr (transposePerm 1) (transposePerm (-1)) z) =
            Perm.sumCongr (transposePerm 1) (transposePerm (-1)) (Equiv.sumCongr c c z) := by
          cases z <;> simp only [Perm.sumCongr_apply, Equiv.sumCongr_apply, Sum.map_inl,
            Sum.map_inr, transposePerm_apply, c, hc_add, hc_one, hc_neg]
        rw [htr, ← pairedOrbitEquiv_σ hι₂ hρ₂ (hno₂ b)]
      let ι₁' := restrictPerm (fun x => ¬ P₁ x) ι₁ (fun x => not_congr (hP₁ι x))
      let ρ₁' := restrictPerm (fun x => ¬ P₁ x) ρ₁ (fun x => not_congr (hP₁ρ x))
      let ι₂' := restrictPerm (fun y => ¬ P₂ y) ι₂ (fun y => not_congr (hP₂ι y))
      let ρ₂' := restrictPerm (fun y => ¬ P₂ y) ρ₂ (fun y => not_congr (hP₂ρ y))
      have hσ₁' : ι₁' * ρ₁' = restrictPerm (fun x => ¬ P₁ x) σ₁ (fun x => not_congr (hP₁σ x)) :=
        (restrictPerm_mul _ ι₁ ρ₁ _ _ _).symm
      have hσ₂' : ι₂' * ρ₂' = restrictPerm (fun y => ¬ P₂ y) σ₂ (fun y => not_congr (hP₂σ y)) :=
        (restrictPerm_mul _ ι₂ ρ₂ _ _ _).symm
      have hct' : (ι₁' * ρ₁').fullCycleType = (ι₂' * ρ₂').fullCycleType := by
        have h1 := fullCycleType_split_pred σ₁ P₁ hP₁σ
        have h2 := fullCycleType_split_pred σ₂ P₂ hP₂σ
        rw [fullCycleType_restrict_pairedOrbit hι₁ hρ₁ (hno₁ a), ← hσ₁'] at h1
        rw [fullCycleType_restrict_pairedOrbit hι₂ hρ₂ (hno₂ b), hb, ← hσ₂'] at h2
        exact add_left_cancel (h1.symm.trans (hct.trans h2))
      have hlt : Fintype.card {x : α // ¬ P₁ x} < n := by
        rw [← hcardα]
        have hsplit := Fintype.card_congr (Equiv.sumCompl P₁)
        rw [Fintype.card_sum] at hsplit
        have hposO : 0 < Fintype.card {x : α // P₁ x} :=
          Fintype.card_pos_iff.mpr ⟨⟨a, Or.inl (Equiv.Perm.SameCycle.refl _ _)⟩⟩
        omega
      have hno₁' : ∀ x : {x : α // ¬ P₁ x}, ¬ (ι₁' * ρ₁').SameCycle x (ι₁' x) := by
        rintro x ⟨m, hm⟩
        have hv := congrArg Subtype.val hm
        rw [hσ₁', restrictPerm_zpow_val] at hv
        exact hno₁ x.1 ⟨m, hv⟩
      have hno₂' : ∀ y : {y : β // ¬ P₂ y}, ¬ (ι₂' * ρ₂').SameCycle y (ι₂' y) := by
        rintro y ⟨m, hm⟩
        have hv := congrArg Subtype.val hm
        rw [hσ₂', restrictPerm_zpow_val] at hv
        exact hno₂ y.1 ⟨m, hv⟩
      obtain ⟨e', he'ι, he'σ⟩ := ih _ hlt rfl
        (restrictPerm_involution _ hι₁ _) (restrictPerm_involution _ hρ₁ _)
        (restrictPerm_involution _ hι₂ _) (restrictPerm_involution _ hρ₂ _) hno₁' hno₂' hct'
      exact ⟨glueEquiv P₁ P₂ eO e', glueEquiv_comm eO e' hP₁ι hP₂ι heO_ι he'ι,
        glueEquiv_comm eO e' hP₁σ hP₂σ heO_σ (fun x => by rw [← hσ₁', ← hσ₂']; exact he'σ x)⟩

/-- If `k₁ ::ₘ (ν₁ + ν₁) = k₂ ::ₘ (ν₂ + ν₂)`, then `k₁ = k₂` (the unique odd-multiplicity entry). -/
private theorem eq_of_cons_add_self_eq {k₁ k₂ : ℕ} {ν₁ ν₂ : Multiset ℕ}
    (h : k₁ ::ₘ (ν₁ + ν₁) = k₂ ::ₘ (ν₂ + ν₂)) : k₁ = k₂ := by
  by_contra hne
  have hc := congrArg (Multiset.count k₁) h
  simp only [Multiset.count_cons_self, Multiset.count_cons_of_ne hne, Multiset.count_add] at hc
  omega

/-- Unified conjugacy theorem for products of involutions when `ι` has 1 or 2 fixed points and a
single `ι`-invariant orbit absorbs all fixed points of `ι`, `ρ₁`, and `ρ₂`. -/
private theorem exists_perm_conj_involution_with_fixed {α : Type*} [Fintype α] [DecidableEq α]
    {ι ρ₁ ρ₂ : Perm α} (hι : ι * ι = 1) (hρ₁ : ρ₁ * ρ₁ = 1) (hρ₂ : ρ₂ * ρ₂ = 1)
    {x₀ : α} (hx₀ : ι x₀ = x₀)
    (hι_card : Fintype.card {x : α // ι x = x} ≤ 2)
    (hι_orb₁ : ∀ y, ι y = y → (ι * ρ₁).SameCycle x₀ y)
    (hι_orb₂ : ∀ y, ι y = y → (ι * ρ₂).SameCycle x₀ y)
    (hρ₁_orb : ∀ y, ρ₁ y = y → (ι * ρ₁).SameCycle x₀ y)
    (hρ₂_orb : ∀ y, ρ₂ y = y → (ι * ρ₂).SameCycle x₀ y)
    (hct : (ι * ρ₁).fullCycleType = (ι * ρ₂).fullCycleType) :
    ∃ h : Perm α,
      h * ι = ι * h ∧
      (∀ x, ι x = x → h x = x) ∧
      h * (ι * ρ₁) * h⁻¹ = ι * ρ₂ := by
  classical
  set σ₁ := ι * ρ₁
  set σ₂ := ι * ρ₂
  let P₁ : α → Prop := fun x => σ₁.SameCycle x₀ x
  let P₂ : α → Prop := fun x => σ₂.SameCycle x₀ x
  have hP₁σ : ∀ x, P₁ (σ₁ x) ↔ P₁ x := fun x => sameCycle_apply_right_iff σ₁ x₀ x
  have hP₂σ : ∀ x, P₂ (σ₂ x) ↔ P₂ x := fun x => sameCycle_apply_right_iff σ₂ x₀ x
  have hP₁ι : ∀ x, P₁ (ι x) ↔ P₁ x := fun x => by
    simp only [P₁]; rw [← sameCycle_involution_iff hι hρ₁ x₀ x, hx₀]
  have hP₂ι : ∀ x, P₂ (ι x) ↔ P₂ x := fun x => by
    simp only [P₂]; rw [← sameCycle_involution_iff hι hρ₂ x₀ x, hx₀]
  have hP₁ρ : ∀ x, P₁ (ρ₁ x) ↔ P₁ x := fun x => by
    rw [show ρ₁ = ι * σ₁ by simp [σ₁, ← mul_assoc, hι], Perm.mul_apply, hP₁ι, hP₁σ]
  have hP₂ρ : ∀ x, P₂ (ρ₂ x) ↔ P₂ x := fun x => by
    rw [show ρ₂ = ι * σ₂ by simp [σ₂, ← mul_assoc, hι], Perm.mul_apply, hP₂ι, hP₂σ]
  let ι₁' := restrictPerm (fun x => ¬ P₁ x) ι (fun x => not_congr (hP₁ι x))
  let ρ₁' := restrictPerm (fun x => ¬ P₁ x) ρ₁ (fun x => not_congr (hP₁ρ x))
  let ι₂' := restrictPerm (fun x => ¬ P₂ x) ι (fun x => not_congr (hP₂ι x))
  let ρ₂' := restrictPerm (fun x => ¬ P₂ x) ρ₂ (fun x => not_congr (hP₂ρ x))
  have hσ₁' : ι₁' * ρ₁' = restrictPerm (fun x => ¬ P₁ x) σ₁ (fun x => not_congr (hP₁σ x)) :=
    (restrictPerm_mul _ ι ρ₁ _ _ _).symm
  have hσ₂' : ι₂' * ρ₂' = restrictPerm (fun x => ¬ P₂ x) σ₂ (fun x => not_congr (hP₂σ x)) :=
    (restrictPerm_mul _ ι ρ₂ _ _ _).symm
  have hι₁' : ι₁' * ι₁' = 1 := restrictPerm_involution _ hι _
  have hρ₁' : ρ₁' * ρ₁' = 1 := restrictPerm_involution _ hρ₁ _
  have hι₂' : ι₂' * ι₂' = 1 := restrictPerm_involution _ hι _
  have hρ₂' : ρ₂' * ρ₂' = 1 := restrictPerm_involution _ hρ₂ _
  obtain ⟨hno₁', ν₁, -, hctν₁⟩ := fullCycleType_involution_prod_zero_zero hι₁' hρ₁'
    (fun x hx => x.2 (hι_orb₁ x.1 (congrArg Subtype.val hx)))
    (fun x hx => x.2 (hρ₁_orb x.1 (congrArg Subtype.val hx)))
  obtain ⟨hno₂', ν₂, -, hctν₂⟩ := fullCycleType_involution_prod_zero_zero hι₂' hρ₂'
    (fun x hx => x.2 (hι_orb₂ x.1 (congrArg Subtype.val hx)))
    (fun x hx => x.2 (hρ₂_orb x.1 (congrArg Subtype.val hx)))
  have hsplit₁ : σ₁.fullCycleType = Function.minimalPeriod σ₁ x₀ ::ₘ (ν₁ + ν₁) := by
    have h1 := fullCycleType_split_pred σ₁ P₁ hP₁σ
    rw [fullCycleType_restrict_singleOrbit σ₁ x₀, ← hσ₁', hctν₁, Multiset.singleton_add] at h1
    exact h1
  have hsplit₂ : σ₂.fullCycleType = Function.minimalPeriod σ₂ x₀ ::ₘ (ν₂ + ν₂) := by
    have h2 := fullCycleType_split_pred σ₂ P₂ hP₂σ
    rw [fullCycleType_restrict_singleOrbit σ₂ x₀, ← hσ₂', hctν₂, Multiset.singleton_add] at h2
    exact h2
  have hk_eq : Function.minimalPeriod σ₁ x₀ = Function.minimalPeriod σ₂ x₀ :=
    eq_of_cons_add_self_eq (hsplit₁.symm.trans (hct.trans hsplit₂))
  have hct' : (ι₁' * ρ₁').fullCycleType = (ι₂' * ρ₂').fullCycleType := by
    have h1 := fullCycleType_split_pred σ₁ P₁ hP₁σ
    have h2 := fullCycleType_split_pred σ₂ P₂ hP₂σ
    rw [fullCycleType_restrict_singleOrbit σ₁ x₀, ← hσ₁', hk_eq] at h1
    rw [fullCycleType_restrict_singleOrbit σ₂ x₀, ← hσ₂'] at h2
    exact add_left_cancel (h1.symm.trans (hct.trans h2))
  obtain ⟨e', he'ι, he'σ⟩ :=
    exists_equiv_conj_involution_pair_free rfl hι₁' hρ₁' hι₂' hρ₂' hno₁' hno₂' hct'
  let c : ZMod (Function.minimalPeriod σ₁ x₀) ≃ ZMod (Function.minimalPeriod σ₂ x₀) :=
    Equiv.cast (congrArg ZMod hk_eq)
  obtain ⟨hc_add, hc_one, hc_neg, hc_zero⟩ := zmod_cast_ring hk_eq
  let eO : {x : α // P₁ x} ≃ {x : α // P₂ x} :=
    (singleOrbitEquiv σ₁ x₀).symm.trans (c.trans (singleOrbitEquiv σ₂ x₀))
  have heO_ι : ∀ x : {x : α // P₁ x}, (eO (restrictPerm P₁ ι hP₁ι x)).1 = ι (eO x).1 := by
    intro x
    obtain ⟨j, rfl⟩ := (singleOrbitEquiv σ₁ x₀).surjective x
    rw [show restrictPerm P₁ ι hP₁ι (singleOrbitEquiv σ₁ x₀ j) = singleOrbitEquiv σ₁ x₀ (-j) from
      Subtype.ext (singleOrbitEquiv_ι hι hρ₁ hx₀ j)]
    simp only [eO, Equiv.trans_apply, Equiv.symm_apply_apply, c, hc_neg]
    exact (singleOrbitEquiv_ι hι hρ₂ hx₀ (c j)).symm
  have heO_σ : ∀ x : {x : α // P₁ x}, (eO (restrictPerm P₁ σ₁ hP₁σ x)).1 = σ₂ (eO x).1 := by
    intro x
    obtain ⟨j, rfl⟩ := (singleOrbitEquiv σ₁ x₀).surjective x
    rw [show restrictPerm P₁ σ₁ hP₁σ (singleOrbitEquiv σ₁ x₀ j) = singleOrbitEquiv σ₁ x₀ (j + 1)
      from Subtype.ext (singleOrbitEquiv_step σ₁ x₀ j)]
    simp only [eO, Equiv.trans_apply, Equiv.symm_apply_apply, c, hc_add, hc_one]
    exact (singleOrbitEquiv_step σ₂ x₀ (c j)).symm
  let h : Perm α := glueEquiv P₁ P₂ eO e'
  have hh_ι : ∀ x, h (ι x) = ι (h x) := glueEquiv_comm eO e' hP₁ι hP₂ι heO_ι he'ι
  have hh_σ : ∀ x, h (σ₁ x) = σ₂ (h x) :=
    glueEquiv_comm eO e' hP₁σ hP₂σ heO_σ (fun x => by rw [← hσ₁', ← hσ₂']; exact he'σ x)
  have hh_x₀ : h x₀ = x₀ := by
    have hx₀P : P₁ x₀ := Equiv.Perm.SameCycle.refl _ _
    rw [glueEquiv_apply_pos eO e' hx₀P]
    rw [show (⟨x₀, hx₀P⟩ : {x : α // P₁ x}) = singleOrbitEquiv σ₁ x₀ 0 from
      Subtype.ext (by simp [singleOrbitEquiv_apply])]
    simp only [eO, Equiv.trans_apply, Equiv.symm_apply_apply, c, hc_zero]
    rw [singleOrbitEquiv_apply]
    simp
  refine ⟨h, by ext x; exact hh_ι x, ?_, ?_⟩
  · intro x hx
    by_cases hxx₀ : x = x₀
    · exact hxx₀ ▸ hh_x₀
    · have hhx_fix : ι (h x) = h x := by rw [← hh_ι x, hx]
      have hhx_ne : h x ≠ x₀ := fun heq => hxx₀ (h.injective (heq.trans hh_x₀.symm))
      let S : Finset α := Finset.univ.filter (fun z => ι z = z)
      have hsub : ({x₀, x} : Finset α) ⊆ S := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hz with rfl | rfl <;> assumption
      have heqS : ({x₀, x} : Finset α) = S := Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair (Ne.symm hxx₀)]; simpa [S, Fintype.card_subtype] using hι_card)
      have hmem : h x ∈ ({x₀, x} : Finset α) := by rw [heqS]; simp [S, hhx_fix]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hhx_ne
  · have hmul : h * σ₁ = σ₂ * h := by ext x; exact hh_σ x
    rw [hmul, mul_inv_cancel_right]

/-- Conjugacy in `invFixCentralizer t`: two series whose fixed-inversion RI proliferating
permutations have the same full cycle type have conjugate `ppRIFixed t` via some
`h ∈ invFixCentralizer t`. -/
private theorem exists_invFixCentralizer_conj {n : ℕ} [NeZero n] (t : ZMod n) (s₁ s₂ : Series n)
    (hct : (ppRIFixed t s₁).fullCycleType = (ppRIFixed t s₂).fullCycleType) :
    ∃ h ∈ invFixCentralizer t, h * ppRIFixed t s₁ * h⁻¹ = ppRIFixed t s₂ := by
  set ι := invTransPerm t; set ρ₁ := mirrorInvolution s₁; set ρ₂ := mirrorInvolution s₂
  have hι : ι * ι = 1 := invTransPerm_mul_self t
  have hρ₁ : ρ₁ * ρ₁ = 1 := mirrorInvolution_mul_self s₁
  have hρ₂ : ρ₂ * ρ₂ = 1 := mirrorInvolution_mul_self s₂
  rw [ppRIFixed_def, ppRIFixed_def] at hct ⊢
  rcases Nat.even_or_odd n with hn_ev | hn_odd
  · rcases Nat.even_or_odd t.val with ht_ev | ht_odd
    · have hι2 : Fintype.card {x : ZMod n // ι x = x} = 2 :=
        card_fixedPoints_invTransPerm_even_even hn_ev t ht_ev
      have hρ₁0 : ∀ x, ρ₁ x ≠ x := no_fixedPoints_mirrorInvolution_even hn_ev s₁
      have hρ₂0 : ∀ x, ρ₂ x ≠ x := no_fixedPoints_mirrorInvolution_even hn_ev s₂
      obtain ⟨⟨x₀, hx₀⟩⟩ := Fintype.card_pos_iff.mp
        (show 0 < Fintype.card {x : ZMod n // ι x = x} by omega)
      have all_in_orb : ∀ {ρ : Perm (ZMod n)}, ρ * ρ = 1 → (∀ x, ρ x ≠ x) →
          ∀ y, ι y = y → (ι * ρ).SameCycle x₀ y := by
        intro ρ hρ hρ0 y hy
        classical
        have hadd := card_fixedPoints_in_invariant_orbit_add hι hρ
          (show (ι * ρ).SameCycle x₀ (ι x₀) by rw [hx₀])
        have hρc : Fintype.card {z : ZMod n // (ι * ρ).SameCycle x₀ z ∧ ρ z = z} = 0 :=
          Fintype.card_eq_zero_iff.mpr ⟨fun ⟨z, _, hz⟩ => hρ0 z hz⟩
        have hιc : Fintype.card {z : ZMod n // (ι * ρ).SameCycle x₀ z ∧ ι z = z} = 2 := by omega
        let S₁ := Finset.univ.filter (fun z : ZMod n => (ι * ρ).SameCycle x₀ z ∧ ι z = z)
        let S₂ := Finset.univ.filter (fun z : ZMod n => ι z = z)
        have heq : S₁ = S₂ := Finset.eq_of_subset_of_card_le
          (fun z hz => by simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
                          exact hz.2)
          (by rw [show S₁.card = 2 by simpa [S₁, Fintype.card_subtype] using hιc,
                  show S₂.card = 2 by simpa [S₂, Fintype.card_subtype] using hι2])
        exact (Finset.mem_filter.mp (heq ▸ by simp [S₂, hy] : y ∈ S₁)).2.1
      obtain ⟨h, hhcomm, hhfix, hhconj⟩ := exists_perm_conj_involution_with_fixed hι hρ₁ hρ₂ hx₀
        (by omega) (all_in_orb hρ₁ hρ₁0) (all_in_orb hρ₂ hρ₂0)
        (fun y hy => (hρ₁0 y hy).elim) (fun y hy => (hρ₂0 y hy).elim) hct
      exact ⟨h, mem_invFixCentralizer_iff.mpr ⟨hhcomm, hhfix⟩, hhconj⟩
    · have hι0 : ∀ x, ι x ≠ x := no_fixedPoints_invTransPerm_even_odd hn_ev t ht_odd
      have hρ₁0 : ∀ x, ρ₁ x ≠ x := no_fixedPoints_mirrorInvolution_even hn_ev s₁
      have hρ₂0 : ∀ x, ρ₂ x ≠ x := no_fixedPoints_mirrorInvolution_even hn_ev s₂
      obtain ⟨h, hhι, hhσ⟩ := exists_equiv_conj_involution_pair_free rfl hι hρ₁ hι hρ₂
        (fullCycleType_involution_prod_zero_zero hι hρ₁ hι0 hρ₁0).1
        (fullCycleType_involution_prod_zero_zero hι hρ₂ hι0 hρ₂0).1 hct
      refine ⟨h, mem_invFixCentralizer_iff.mpr ⟨by ext x; exact hhι x,
        fun x hx => (hι0 x hx).elim⟩, ?_⟩
      rw [show h * (ι * ρ₁) = (ι * ρ₂) * h from by ext x; exact hhσ x, mul_inv_cancel_right]
  · obtain ⟨x₀, hx₀, hx₀uniq⟩ := existsUnique_fixedPoint_invTransPerm_odd hn_odd t
    have hι1 : Fintype.card {x : ZMod n // ι x = x} = 1 :=
      card_fixedPoints_invTransPerm_odd hn_odd t
    have hρ₁1 : Fintype.card {x : ZMod n // ρ₁ x = x} = 1 :=
      card_fixedPoints_mirrorInvolution_odd hn_odd s₁
    have hρ₂1 : Fintype.card {x : ZMod n // ρ₂ x = x} = 1 :=
      card_fixedPoints_mirrorInvolution_odd hn_odd s₂
    have ρ_in_orb : ∀ {ρ : Perm (ZMod n)}, ρ * ρ = 1 →
        Fintype.card {x : ZMod n // ρ x = x} = 1 →
        ∀ y, ρ y = y → (ι * ρ).SameCycle x₀ y := by
      intro ρ hρ hρ1 y hy
      classical
      have hadd := card_fixedPoints_in_invariant_orbit_add hι hρ
        (show (ι * ρ).SameCycle x₀ (ι x₀) by rw [hx₀])
      have hι_le : Fintype.card {z : ZMod n // (ι * ρ).SameCycle x₀ z ∧ ι z = z} ≤ 1 :=
        (Fintype.card_le_of_injective (fun z => (⟨z.1, z.2.2⟩ : {z : ZMod n // ι z = z}))
          fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)).trans_eq hι1
      obtain ⟨⟨z, hzsc, hzfix⟩⟩ := Fintype.card_pos_iff.mp
        (show 0 < Fintype.card {z : ZMod n // (ι * ρ).SameCycle x₀ z ∧ ρ z = z} by omega)
      obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp hρ1
      have hyz : y = z := congrArg Subtype.val ((ha ⟨y, hy⟩).trans (ha ⟨z, hzfix⟩).symm)
      exact hyz ▸ hzsc
    obtain ⟨h, hhcomm, hhfix, hhconj⟩ := exists_perm_conj_involution_with_fixed hι hρ₁ hρ₂ hx₀
      (by omega) (fun y hy => by rw [hx₀uniq y hy]) (fun y hy => by rw [hx₀uniq y hy])
      (ρ_in_orb hρ₁ hρ₁1) (ρ_in_orb hρ₂ hρ₂1) hct
    exact ⟨h, mem_invFixCentralizer_iff.mpr ⟨hhcomm, hhfix⟩, hhconj⟩

/-- Given `h ∈ invFixCentralizer t` conjugating `ppRIFixed t s₁` to `ppRIFixed t s₂`, the unique
position permutation `g := s₂.trans (s₁.trans h).symm` belongs to `posCentralizer n`. -/
private theorem posCentralizer_of_conj_ppRIFixed {n : ℕ} {t : ZMod n} {s₁ s₂ : Series n}
    {h : Perm (ZMod n)} (hh : h ∈ invFixCentralizer t)
    (hhconj : h * ppRIFixed t s₁ * h⁻¹ = ppRIFixed t s₂) :
    s₂.trans (s₁.trans h).symm ∈ posCentralizer n := by
  have hcomm : h * invTransPerm t = invTransPerm t * h := (mem_invFixCentralizer_iff.mp hh).1
  have hmir : h * mirrorInvolution s₁ * h⁻¹ = mirrorInvolution s₂ := by
    apply mul_left_cancel (a := invTransPerm t)
    rw [← ppRIFixed_def, ← hhconj, ppRIFixed_def, ← mul_assoc, ← mul_assoc, ← hcomm]
    group
  rw [mem_posCentralizer_iff]
  refine Equiv.ext fun i => ?_
  simp only [Perm.mul_apply, retrogradePerm_apply, Equiv.trans_apply, Equiv.symm_trans_apply]
  apply (s₁.trans h).injective
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [← mirrorInvolution_apply_series s₂ i, ← DFunLike.congr_fun hmir (s₂ i)]
  simp [Perm.mul_apply, Equiv.Perm.inv_def, mirrorInvolution_apply]

/-- Main classification theorem for retrograde inversion (Section 5): two `n`-note series are
equivalent under the four elementary operations (i)–(iv) if and only if their fixed-inversion RI
proliferating permutations have the same full cycle type. -/
theorem riEquiv_iff_fullCycleType_eq {n : ℕ} [NeZero n] (t : ZMod n) (s₁ s₂ : Series n) :
    RIEquiv t s₁ s₂ ↔ (ppRIFixed t s₁).fullCycleType = (ppRIFixed t s₂).fullCycleType := by
  constructor
  · exact fullCycleType_ppRIFixed_eq_of_riEquiv
  · intro hct
    obtain ⟨h, hh, hhconj⟩ := exists_invFixCentralizer_conj t s₁ s₂ hct
    refine (riEquiv_iff_exists_centralizers t s₁ s₂).mpr
      ⟨s₂.trans (s₁.trans h).symm, posCentralizer_of_conj_ppRIFixed hh hhconj, h, hh, ?_⟩
    ext i; simp

/-- Normalized `t = 0` classification theorem for retrograde inversion (matching Figures 7 and 8):
two normalized `n`-note series are equivalent via normalized elementary moves (i)–(iv) at `t = 0`
if and only if their `ppRI 0` permutations have the same full cycle type. -/
theorem riEquivNormalized_zero_iff {n : ℕ} [NeZero n] {s₁ s₂ : Series n}
    (h₁ : IsNormalizedSeries s₁) (h₂ : IsNormalizedSeries s₂) :
    RIEquivNormalized 0 s₁ s₂ ↔ (ppRI 0 s₁).fullCycleType = (ppRI 0 s₂).fullCycleType := by
  rw [ppRI_eq_ppRIFixed 0 h₁, ppRI_eq_ppRIFixed 0 h₂]
  constructor
  · intro h
    exact fullCycleType_ppRIFixed_eq_of_riEquiv (riEquiv_of_riEquivNormalized h)
  · intro hct
    obtain ⟨h, hh, hhconj⟩ := exists_invFixCentralizer_conj 0 s₁ s₂ hct
    have hh0 : h 0 = 0 := (mem_invFixCentralizer_iff.mp hh).2 0 (by simp)
    let s₁' : Series n := s₁.trans h
    have hs₁' : IsNormalizedSeries s₁' := by
      rw [isNormalizedSeries_iff, Equiv.trans_apply, (isNormalizedSeries_iff s₁).mp h₁, hh0]
    let g : Perm (Fin n) := s₂.trans s₁'.symm
    have hg0 : g 0 = 0 := by
      simp only [g, Equiv.trans_apply, (isNormalizedSeries_iff s₂).mp h₂]
      apply s₁'.injective
      rw [Equiv.apply_symm_apply, (isNormalizedSeries_iff s₁').mp hs₁']
    have hs₂ : g.trans s₁' = s₂ := by ext i; simp [g]
    rw [← hs₂]
    exact riEquivNormalized_trans
      (riEquivNormalized_zero_of_invFixCentralizer h₁ hh)
      (riEquivNormalized_of_posCentralizer 0 hs₁' (posCentralizer_of_conj_ppRIFixed hh hhconj) hg0)

/-! ### Section 5.5: Retrogradation (R) Classification and Failure of the Reciprocal -/

/-- The centralizer of `transposePerm t` in `Perm (ZMod n)`: all value permutations preserving the
cycles of `x ↦ x + t` of length `n / gcd(n, t)`. -/
def transCentralizer {n : ℕ} (t : ZMod n) : Subgroup (Perm (ZMod n)) :=
  Subgroup.centralizer {transposePerm t}

theorem transCentralizer_def {n : ℕ} (t : ZMod n) :
    transCentralizer t = Subgroup.centralizer {transposePerm t} := by rfl

@[simp]
theorem mem_transCentralizer_iff {n : ℕ} {t : ZMod n} {h : Perm (ZMod n)} :
    h ∈ transCentralizer t ↔ h * transposePerm t = transposePerm t * h := by
  rw [transCentralizer_def, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]

/-- A single classification move for retrogradation `R_t`: either a mirror-position symmetry in
`posCentralizer n` or a transposition-cycle symmetry in `transCentralizer t`. -/
inductive RStep {n : ℕ} (t : ZMod n) : Series n → Series n → Prop
  | pos (s : Series n) (g : Perm (Fin n)) (hg : g ∈ posCentralizer n) :
      RStep t s (g.trans s)
  | val (s : Series n) (h : Perm (ZMod n)) (hh : h ∈ transCentralizer t) :
      RStep t s (s.trans h)

/-- Equivalence of `n`-note series under the R classification operations (Section 5). -/
def REquiv {n : ℕ} (t : ZMod n) : Series n → Series n → Prop :=
  Relation.EqvGen (RStep t)

theorem rEquiv_iff {n : ℕ} (t : ZMod n) (s₁ s₂ : Series n) :
    REquiv t s₁ s₂ ↔ Relation.EqvGen (RStep t) s₁ s₂ := by rfl

theorem rEquiv_refl {n : ℕ} (t : ZMod n) (s : Series n) : REquiv t s s :=
  Relation.EqvGen.refl s

theorem rEquiv_symm {n : ℕ} {t : ZMod n} {s₁ s₂ : Series n} (h : REquiv t s₁ s₂) :
    REquiv t s₂ s₁ := Relation.EqvGen.symm _ _ h

theorem rEquiv_trans {n : ℕ} {t : ZMod n} {s₁ s₂ s₃ : Series n}
    (h₁₂ : REquiv t s₁ s₂) (h₂₃ : REquiv t s₂ s₃) : REquiv t s₁ s₃ :=
  Relation.EqvGen.trans _ _ _ h₁₂ h₂₃

theorem rEquiv_iff_exists_centralizers {n : ℕ} (t : ZMod n) (s₁ s₂ : Series n) :
    REquiv t s₁ s₂ ↔
      ∃ g ∈ posCentralizer n, ∃ h ∈ transCentralizer t, s₂ = (g.trans s₁).trans h := by
  constructor
  · intro h
    induction h with
    | rel a b hstep =>
        cases hstep with
        | pos g hg => exact ⟨g, hg, 1, Subgroup.one_mem _, by ext k; rfl⟩
        | val h hh => exact ⟨1, Subgroup.one_mem _, h, hh, by ext k; rfl⟩
    | refl a => exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by ext k; rfl⟩
    | symm a b _ ih =>
        obtain ⟨g, hg, h, hh, rfl⟩ := ih
        exact ⟨g⁻¹, Subgroup.inv_mem _ hg, h⁻¹, Subgroup.inv_mem _ hh,
          by ext k; simp [Equiv.Perm.inv_def]⟩
    | trans a b c _ _ ih₁ ih₂ =>
        obtain ⟨g₁, hg₁, h₁, hh₁, rfl⟩ := ih₁
        obtain ⟨g₂, hg₂, h₂, hh₂, rfl⟩ := ih₂
        exact ⟨g₁ * g₂, Subgroup.mul_mem _ hg₁ hg₂, h₂ * h₁, Subgroup.mul_mem _ hh₂ hh₁,
          by ext k; rfl⟩
  · rintro ⟨g, hg, h, hh, rfl⟩
    exact rEquiv_trans (Relation.EqvGen.rel _ _ (RStep.pos s₁ g hg))
      (Relation.EqvGen.rel _ _ (RStep.val (g.trans s₁) h hh))

/-- Position operations in `posCentralizer n` leave `ppR t` unchanged. -/
theorem ppR_posCentralizer {n : ℕ} (t : ZMod n) {g : Perm (Fin n)} (hg : g ∈ posCentralizer n)
    (s : Series n) :
    ppR t (g.trans s) = ppR t s := by
  rw [ppR_eq, ppR_eq, mirrorInvolution_trans_left hg]

/-- Value operations in `transCentralizer t` conjugate `ppR t` by `h`. -/
theorem ppR_transCentralizer {n : ℕ} (t : ZMod n) {h : Perm (ZMod n)} (hh : h ∈ transCentralizer t)
    (s : Series n) :
    ppR t (s.trans h) = h * ppR t s * h⁻¹ := by
  rw [ppR_eq, ppR_eq, mirrorInvolution_trans_right, ← mul_assoc, ← mul_assoc,
    ← mem_transCentralizer_iff.mp hh]
  group

/-- Soundness of the R classification: `REquiv t`-equivalent series generate retrogradation
proliferating permutations with the same full cycle type. -/
theorem fullCycleType_ppR_eq_of_rEquiv {n : ℕ} [NeZero n] {t : ZMod n} {s₁ s₂ : Series n}
    (h : REquiv t s₁ s₂) :
    (ppR t s₁).fullCycleType = (ppR t s₂).fullCycleType := by
  obtain ⟨g, hg, k, hk, rfl⟩ := (rEquiv_iff_exists_centralizers t s₁ s₂).mp h
  rw [ppR_transCentralizer t hk, ppR_posCentralizer t hg, Equiv.Perm.fullCycleType_conj]

/-- First counterexample series for `R` at `n = 8, t = 1`: `[0, 1, 2, 3, 5, 4, 7, 6]`. -/
def rCounterexampleS1 : Series 8 where
  toFun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6
  invFun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6
  left_inv := by decide
  right_inv := by decide

/-- Second counterexample series for `R` at `n = 8, t = 1`: `[0, 1, 2, 3, 5, 7, 4, 6]`. -/
def rCounterexampleS2 : Series 8 where
  toFun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 7 | 6 => 4 | 7 => 6
  invFun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 6 | 5 => 4 | 6 => 7 | 7 => 5
  left_inv := by decide
  right_inv := by decide

theorem isNormalizedSeries_rCounterexampleS1 : IsNormalizedSeries rCounterexampleS1 := by
  rw [isNormalizedSeries_iff]; rfl

theorem isNormalizedSeries_rCounterexampleS2 : IsNormalizedSeries rCounterexampleS2 := by
  rw [isNormalizedSeries_iff]; rfl

private theorem fullCycleType_eq_eight {σ : Perm (ZMod 8)} {a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ZMod 8}
    (h1 : σ 0 = a₁) (h2 : σ a₁ = a₂) (h3 : σ a₂ = a₃) (h4 : σ a₃ = a₄)
    (h5 : σ a₄ = a₅) (h6 : σ a₅ = a₆) (h7 : σ a₆ = a₇)
    (hall : ∀ y : ZMod 8, y = 0 ∨ y = a₁ ∨ y = a₂ ∨ y = a₃ ∨ y = a₄ ∨ y = a₅ ∨ y = a₆ ∨ y = a₇) :
    σ.fullCycleType = {8} := by
  have p1 : (σ ^ (1 : ℕ)) 0 = a₁ := by simpa using h1
  have p2 : (σ ^ (2 : ℕ)) 0 = a₂ := by rw [pow_succ', Perm.mul_apply, p1, h2]
  have p3 : (σ ^ (3 : ℕ)) 0 = a₃ := by rw [pow_succ', Perm.mul_apply, p2, h3]
  have p4 : (σ ^ (4 : ℕ)) 0 = a₄ := by rw [pow_succ', Perm.mul_apply, p3, h4]
  have p5 : (σ ^ (5 : ℕ)) 0 = a₅ := by rw [pow_succ', Perm.mul_apply, p4, h5]
  have p6 : (σ ^ (6 : ℕ)) 0 = a₆ := by rw [pow_succ', Perm.mul_apply, p5, h6]
  have p7 : (σ ^ (7 : ℕ)) 0 = a₇ := by rw [pow_succ', Perm.mul_apply, p6, h7]
  have hsame : ∀ y : ZMod 8, σ.SameCycle 0 y := fun y => by
    rcases hall y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨(1 : ℕ), by rw [zpow_natCast, p1]⟩
    · exact ⟨(2 : ℕ), by rw [zpow_natCast, p2]⟩
    · exact ⟨(3 : ℕ), by rw [zpow_natCast, p3]⟩
    · exact ⟨(4 : ℕ), by rw [zpow_natCast, p4]⟩
    · exact ⟨(5 : ℕ), by rw [zpow_natCast, p5]⟩
    · exact ⟨(6 : ℕ), by rw [zpow_natCast, p6]⟩
    · exact ⟨(7 : ℕ), by rw [zpow_natCast, p7]⟩
  simpa [ZMod.card] using Equiv.Perm.fullCycleType_of_forall_sameCycle (σ := σ) hsame

/-- Under `ppR 1`, `rCounterexampleS1` generates a single 8-cycle. -/
theorem fullCycleType_ppR_rCounterexampleS1 :
    (ppR 1 rCounterexampleS1).fullCycleType = {8} := by
  have hs : ∀ x : ZMod 8, ppR 1 rCounterexampleS1 x =
      rCounterexampleS1 (Fin.rev (rCounterexampleS1.symm x)) + 1 := fun x => by
    simp only [ppR_eq, Perm.mul_apply, transposePerm_apply, mirrorInvolution_apply]
  exact fullCycleType_eq_eight (a₁ := 7) (a₂ := 2) (a₃ := 5) (a₄ := 4) (a₅ := 3) (a₆ := 6) (a₇ := 1)
    (by rw [hs]; decide) (by rw [hs]; decide) (by rw [hs]; decide) (by rw [hs]; decide)
    (by rw [hs]; decide) (by rw [hs]; decide) (by rw [hs]; decide) (by decide)

/-- Under `ppR 1`, `rCounterexampleS2` also generates a single 8-cycle. -/
theorem fullCycleType_ppR_rCounterexampleS2 :
    (ppR 1 rCounterexampleS2).fullCycleType = {8} := by
  have hs : ∀ x : ZMod 8, ppR 1 rCounterexampleS2 x =
      rCounterexampleS2 (Fin.rev (rCounterexampleS2.symm x)) + 1 := fun x => by
    simp only [ppR_eq, Perm.mul_apply, transposePerm_apply, mirrorInvolution_apply]
  exact fullCycleType_eq_eight (a₁ := 7) (a₂ := 3) (a₃ := 6) (a₄ := 1) (a₅ := 5) (a₆ := 4) (a₇ := 2)
    (by rw [hs]; decide) (by rw [hs]; decide) (by rw [hs]; decide) (by rw [hs]; decide)
    (by rw [hs]; decide) (by rw [hs]; decide) (by rw [hs]; decide) (by decide)

/-- Failure of the reciprocal for retrogradation (Section 5): `rCounterexampleS1` and
`rCounterexampleS2` both have `fullCycleType = {8}` under `ppR 1`, yet are not
`REquiv 1`-equivalent. -/
theorem not_rEquiv_rCounterexample :
    ¬ REquiv 1 rCounterexampleS1 rCounterexampleS2 := by
  intro hreq
  obtain ⟨g, hg, h, hh, hs₂⟩ := (rEquiv_iff_exists_centralizers 1 _ _).mp hreq
  set c : ZMod 8 := h 0
  have hshift : ∀ x : ZMod 8, h x = x + c := by
    have hstep : ∀ x : ZMod 8, h (x + 1) = h x + 1 := fun x => by
      simpa [Perm.mul_apply, transposePerm_apply] using
        DFunLike.congr_fun (mem_transCentralizer_iff.mp hh) x
    have hnat : ∀ m : ℕ, h (m : ZMod 8) = (m : ZMod 8) + c := fun m => by
      induction m with
      | zero => simp [c]
      | succ m ih => push_cast; rw [hstep, ih]; ring
    exact fun x => by simpa [ZMod.natCast_zmod_val] using hnat x.val
  have hmir : mirrorInvolution rCounterexampleS2 =
      h * mirrorInvolution rCounterexampleS1 * h⁻¹ := by
    rw [hs₂, mirrorInvolution_trans_right, mirrorInvolution_trans_left hg]
  have hinv : ∀ y : ZMod 8, h⁻¹ y = y - c := fun y =>
    h.injective (by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hshift]; ring)
  have hdiff : mirrorInvolution rCounterexampleS1 (1 - c) - (1 - c) = (3 : ZMod 8) := by
    have h1 := DFunLike.congr_fun hmir 1
    simp only [Perm.mul_apply, hinv, hshift] at h1
    have hval2 : mirrorInvolution rCounterexampleS2 1 - 1 = (3 : ZMod 8) := by
      rw [mirrorInvolution_apply]; decide
    rw [← hval2, h1]; ring
  have hno3 : ∀ x : ZMod 8, mirrorInvolution rCounterexampleS1 x - x ≠ (3 : ZMod 8) := fun x => by
    rw [mirrorInvolution_apply]; fin_cases x <;> decide
  exact hno3 (1 - c) hdiff

end

end Papers.arxiv_2601_22176
