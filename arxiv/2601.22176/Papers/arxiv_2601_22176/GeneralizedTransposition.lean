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
public import TauCeti.Data.ZMod.FinEquiv
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Generalized Transpositions and Inductive Cycle-Structure Analysis

Formalization of Section 4.4.4 of Tardón and Martín-Santamaría (`arXiv:2601.22176v1`), together
with general cycle-structure lemmas for single-element deletion, insertion, and multiplication by
a transposition on `Fin n`:

* `GenTransposition n`, `FinSeries n`, `finMirror`, and `genPP`: generalized transpositions and
  generalized proliferating permutations on `Fin n`, with exact `fullCycleType` correspondence to
  `ppR` on `ZMod n` via `ZMod.finEquiv` and the `n = 1` base case.
* General swap-merge and swap-split `fullCycleType` theorems for `Equiv.swap a b * σ` and
  `σ * Equiv.swap a b` on any finite type.
* Single-element extension (`extendFixed`), deletion (`deleteElem`), and insertion (`insertElem`)
  on `Perm (Fin (n + 1))` ↔ `Perm (Fin n)`, including the swap factorization
  `γ = Equiv.swap a (γ a) * extendFixed a (deleteElem γ a)` and preservation of full cycles.
* Exact cycle-structure transitions for `Equiv.swap a b * extendFixed a σ'` and
  `Equiv.swap a b * extendFixed a σ' * Equiv.swap a c`.
* Exact even→odd and odd→even inductive decompositions and converse series extensions for `genPP`.
-/

namespace Papers.arxiv_2601_22176

public section

open Equiv Equiv.Perm

/-! ### Generalized transpositions and generalized proliferating permutations -/

/-- A generalized transposition on `n` notes: an arbitrary permutation of `Fin n` used in place
of a regular modular transposition during the inductive construction of Section 4.4.4. -/
abbrev GenTransposition (n : ℕ) := Perm (Fin n)

/-- A series of `n` notes indexed on `Fin n` (an ordering `Fin n ≃ Fin n`). -/
abbrev FinSeries (n : ℕ) := Perm (Fin n)

/-- The mirror involution on `Fin n` induced by `s : FinSeries n`, sending `s i` to
`s (Fin.rev i)`. -/
def finMirror {n : ℕ} (s : FinSeries n) : Perm (Fin n) :=
  s.permCongr (retrogradePerm n)

theorem finMirror_def {n : ℕ} (s : FinSeries n) :
    finMirror s = s.permCongr (retrogradePerm n) := by
  rfl

@[simp]
theorem finMirror_apply {n : ℕ} (s : FinSeries n) (x : Fin n) :
    finMirror s x = s (Fin.rev (s.symm x)) := by
  simp [finMirror_def]

theorem finMirror_apply_series {n : ℕ} (s : FinSeries n) (i : Fin n) :
    finMirror s (s i) = s (Fin.rev i) := by
  simp [finMirror_def]

@[simp]
theorem finMirror_inv {n : ℕ} (s : FinSeries n) :
    (finMirror s)⁻¹ = finMirror s := by
  refine Equiv.ext fun x => (finMirror s).injective ?_
  simp

@[simp]
theorem finMirror_mul_self {n : ℕ} (s : FinSeries n) :
    finMirror s * finMirror s = 1 :=
  Equiv.ext fun x => by simp

/-- The generalized proliferating permutation associated with a generalized transposition `γ`
and a series `s` on `Fin n`: `γ * finMirror s`. -/
def genPP {n : ℕ} (γ : GenTransposition n) (s : FinSeries n) : Perm (Fin n) :=
  γ * finMirror s

theorem genPP_def {n : ℕ} (γ : GenTransposition n) (s : FinSeries n) :
    genPP γ s = γ * finMirror s := by
  rfl

@[simp]
theorem genPP_apply {n : ℕ} (γ : GenTransposition n) (s : FinSeries n) (x : Fin n) :
    genPP γ s x = γ (finMirror s x) := by
  rfl

theorem genPP_apply_series {n : ℕ} (γ : GenTransposition n) (s : FinSeries n) (i : Fin n) :
    genPP γ s (s i) = γ (s (Fin.rev i)) := by
  simp [genPP_def]

/-- Relabeling the notes by `e : Perm (Fin n)` conjugates `genPP γ s` to
`genPP (e.permCongr γ) (s.trans e)`. -/
theorem permCongr_genPP {n : ℕ} (e : Perm (Fin n)) (γ : GenTransposition n) (s : FinSeries n) :
    e.permCongr (genPP γ s) = genPP (e.permCongr γ) (s.trans e) :=
  Equiv.ext fun x => by simp [genPP_def, finMirror_def]

/-- Relabeling notes preserves the full cycle structure of `genPP`. -/
theorem fullCycleType_genPP_permCongr {n : ℕ} (e : Perm (Fin n)) (γ : GenTransposition n)
    (s : FinSeries n) :
    (genPP (e.permCongr γ) (s.trans e)).fullCycleType = (genPP γ s).fullCycleType := by
  rw [← permCongr_genPP, Equiv.Perm.fullCycleType_permCongr]

/-- Transporting `ppR t s` along `(ZMod.finEquiv n).symm.toEquiv` gives a `genPP` on `Fin n`. -/
theorem permCongr_ppR_eq_genPP {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) :
    (ZMod.finEquiv n).symm.toEquiv.permCongr (ppR t s) =
      genPP ((ZMod.finEquiv n).symm.toEquiv.permCongr (transposePerm t))
        (s.trans (ZMod.finEquiv n).symm.toEquiv) :=
  Equiv.ext fun x => by simp [ppR_eq, genPP_def, finMirror_def, mirrorInvolution_def]

/-- `ppR t s` on `ZMod n` has the exact same `fullCycleType` as the corresponding `genPP` on
`Fin n`. -/
theorem fullCycleType_ppR_eq_genPP {n : ℕ} [NeZero n] (t : ZMod n) (s : Series n) :
    (ppR t s).fullCycleType =
      (genPP ((ZMod.finEquiv n).symm.toEquiv.permCongr (transposePerm t))
        (s.trans (ZMod.finEquiv n).symm.toEquiv)).fullCycleType := by
  rw [← permCongr_ppR_eq_genPP, Equiv.Perm.fullCycleType_permCongr]

/-- Conversely, every `genPP` for the transported transposition on `Fin n` has the same
`fullCycleType` as `ppR` on `ZMod n`. -/
theorem fullCycleType_genPP_transpose_eq_ppR {n : ℕ} [NeZero n] (t : ZMod n) (s : FinSeries n) :
    (genPP ((ZMod.finEquiv n).symm.toEquiv.permCongr (transposePerm t)) s).fullCycleType =
      (ppR t (s.trans (ZMod.finEquiv n).toEquiv)).fullCycleType := by
  rw [fullCycleType_ppR_eq_genPP]
  have hs : (s.trans (ZMod.finEquiv n).toEquiv).trans (ZMod.finEquiv n).symm.toEquiv = s :=
    Equiv.ext fun x => (ZMod.finEquiv n).symm_apply_apply (s x)
  rw [hs]

/-- Base case `n = 1` of Section 4.4.4: the unique generalized transposition is the identity, so
`genPP γ s = 1` with `fullCycleType = {1}`. -/
theorem genPP_one (γ : GenTransposition 1) (s : FinSeries 1) :
    genPP γ s = 1 ∧ (genPP γ s).fullCycleType = {1} := by
  have h1 : genPP γ s = 1 := Subsingleton.elim _ _
  refine ⟨h1, ?_⟩
  rw [h1, Equiv.Perm.fullCycleType_one]
  simp

/-! ### General cycle-type effect of multiplying by a swap -/

private theorem subtypePerm_sameCycle_iff {α : Type*} (σ : Perm α) {p : α → Prop}
    (h : ∀ x, p (σ x) ↔ p x) (x y : {a : α // p a}) :
    (σ.subtypePerm h).SameCycle x y ↔ σ.SameCycle x.1 y.1 := by
  have hsc : ∀ k : ℤ, (((σ.subtypePerm h) ^ k) x : α) = (σ ^ k) x.1 := fun k =>
    (Function.Semiconj.perm_zpow_right (g := Subtype.val) (σ := σ.subtypePerm h) (τ := σ)
      (fun _ => rfl) k) x
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← hsc k, hk]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Subtype.ext (by rw [hsc k, hk])⟩

private theorem card_sameCycle_eq_minimalPeriod {α : Type*} [Fintype α]
    (σ : Perm α) (a : α) [DecidablePred fun x => σ.SameCycle x a] :
    Fintype.card {x : α // σ.SameCycle x a} = Function.minimalPeriod σ a := by
  have : DecidablePred fun x => σ.SameCycle a x :=
    fun x => decidable_of_iff (σ.SameCycle x a) ⟨SameCycle.symm, SameCycle.symm⟩
  have h1 : Fintype.card {x : α // σ.SameCycle x a} = Fintype.card {x : α // σ.SameCycle a x} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => ⟨SameCycle.symm, SameCycle.symm⟩)
  rw [h1, ← Nat.card_eq_fintype_card]
  change Nat.card ({x : α | σ.SameCycle a x} : Set α) = Function.minimalPeriod σ a
  rw [Nat.card_coe_set_eq]
  exact Equiv.Perm.ncard_setOf_sameCycle (σ := σ) a

/-- The minimal period of any element belongs to `σ.fullCycleType`. -/
theorem minimalPeriod_mem_fullCycleType {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (x : α) :
    Function.minimalPeriod σ x ∈ σ.fullCycleType := by
  have : Fintype (Quotient (SameCycle.setoid σ)) := Fintype.ofFinite _
  let f : Quotient (SameCycle.setoid σ) → ℕ := fun q => Function.minimalPeriod σ q.out
  have hf : ∀ y, f (Quotient.mk (SameCycle.setoid σ) y) = Function.minimalPeriod σ y := by
    intro y
    have hq : σ.SameCycle (Quotient.mk (SameCycle.setoid σ) y).out y :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (SameCycle.setoid σ) y))
    exact hq.minimalPeriod_eq
  rw [Equiv.Perm.fullCycleType_eq_map_univ σ (Equiv.refl _) hf]
  exact Multiset.mem_map.mpr ⟨Quotient.mk (SameCycle.setoid σ) x, Finset.mem_univ _, hf x⟩

/-- Right-multiplying by a swap has the same `fullCycleType` as left-multiplying by that swap. -/
theorem fullCycleType_mul_swap_eq_swap_mul {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (a b : α) :
    (σ * Equiv.swap a b).fullCycleType = (Equiv.swap a b * σ).fullCycleType := by
  have hconj : Equiv.swap a b * (σ * Equiv.swap a b) * (Equiv.swap a b)⁻¹ =
      Equiv.swap a b * σ := by
    simp [mul_assoc]
  rw [← hconj, Equiv.Perm.fullCycleType_conj]

private theorem sameCycle_apply_left_iff {α : Type*} (σ : Perm α) (x y : α) :
    σ.SameCycle (σ x) y ↔ σ.SameCycle x y :=
  ⟨fun h => (SameCycle.rfl.apply_left.symm).trans h,
   fun h => SameCycle.rfl.apply_left.trans h⟩

private theorem swap_mul_sameCycle_or_invariant {α : Type*} [DecidableEq α]
    (σ : Perm α) (a b x : α) :
    (σ.SameCycle ((Equiv.swap a b * σ) x) a ∨ σ.SameCycle ((Equiv.swap a b * σ) x) b) ↔
      (σ.SameCycle x a ∨ σ.SameCycle x b) := by
  by_cases h1 : σ x = a
  · have hxa : σ.SameCycle x a := ⟨1, by simpa using h1⟩
    simp [h1, hxa, Equiv.Perm.SameCycle.rfl]
  · by_cases h2 : σ x = b
    · have hxb : σ.SameCycle x b := ⟨1, by simpa using h2⟩
      simp [h2, hxb, Equiv.Perm.SameCycle.rfl]
    · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
        sameCycle_apply_left_iff]

private theorem mem_periodicPts_of_finite {α : Type*} [Finite α] (σ : Perm α) (x : α) :
    x ∈ Function.periodicPts (σ : α → α) := by
  refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

private theorem swap_mul_sameCycle_iff_of_not_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    {σ : Perm α} {a b : α} (h : ¬ σ.SameCycle a b) (x : α) :
    (Equiv.swap a b * σ).SameCycle a x ↔ σ.SameCycle x a ∨ σ.SameCycle x b := by
  have hab : (Equiv.swap a b * σ).SameCycle a b :=
    TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (mem_periodicPts_of_finite σ b) h
  constructor
  · rintro ⟨k, rfl⟩
    have hinv := swap_mul_sameCycle_or_invariant σ a b
    induction k using Int.induction_on with
    | zero => exact Or.inl .rfl
    | succ n ih =>
      rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply]
      exact (hinv _).mpr ih
    | pred n ih =>
      have hstep : (Equiv.swap a b * σ) (((Equiv.swap a b * σ) ^ (-(n : ℤ) - 1)) a) =
          ((Equiv.swap a b * σ) ^ (-(n : ℤ))) a := by
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
        ring_nf
      exact (hinv _).mp (hstep ▸ ih)
  · rintro (hxa | hxb)
    · exact SameCycle.swap_mul_of_sameCycle hab hxa.symm
    · exact hab.trans (SameCycle.swap_mul_of_sameCycle hab hxb.symm)

private theorem card_sameCycle_or_eq_add {α : Type*} [Fintype α]
    {σ : Perm α} {a b : α} (h : ¬ σ.SameCycle a b)
    [DecidablePred fun x => σ.SameCycle x a ∨ σ.SameCycle x b] :
    Fintype.card {x : α // σ.SameCycle x a ∨ σ.SameCycle x b} =
      Function.minimalPeriod σ a + Function.minimalPeriod σ b := by
  let p : α → Prop := fun x => σ.SameCycle x a ∨ σ.SameCycle x b
  let q : {x : α // p x} → Prop := fun x => σ.SameCycle x.1 a
  have : DecidablePred q := Classical.decPred q
  have : DecidablePred fun x => σ.SameCycle x a := Classical.decPred _
  have : DecidablePred fun x => σ.SameCycle x b := Classical.decPred _
  have h1 : Fintype.card {x : {x : α // p x} // q x} = Function.minimalPeriod σ a := by
    rw [← card_sameCycle_eq_minimalPeriod σ a]
    exact Fintype.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, Or.inl x.2⟩, x.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have h2 : Fintype.card {x : {x : α // p x} // ¬ q x} = Function.minimalPeriod σ b := by
    rw [← card_sameCycle_eq_minimalPeriod σ b]
    exact Fintype.card_congr
      ⟨fun x => ⟨x.1.1, x.1.2.resolve_left x.2⟩,
       fun x => ⟨⟨x.1, Or.inr x.2⟩, fun hxa => h (hxa.symm.trans x.2)⟩,
       fun _ => rfl, fun _ => rfl⟩
  have hsum := Fintype.card_subtype_compl q
  have hle := Fintype.card_subtype_le q
  change Fintype.card {x : α // p x} = _
  omega

/-- Merging two distinct cycles via a swap: if `a` and `b` lie in different cycles of `σ`, then
`Equiv.swap a b * σ` merges their cycles into a single cycle of length
`minimalPeriod σ a + minimalPeriod σ b`, leaving all other cycles unchanged. -/
theorem fullCycleType_swap_mul_of_not_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Perm α} {a b : α} (h : ¬ σ.SameCycle a b) :
    (Equiv.swap a b * σ).fullCycleType =
      (Function.minimalPeriod σ a + Function.minimalPeriod σ b) ::ₘ
        ((σ.fullCycleType.erase (Function.minimalPeriod σ a)).erase
          (Function.minimalPeriod σ b)) := by
  let τ := Equiv.swap a b * σ
  let p : α → Prop := fun x => σ.SameCycle x a ∨ σ.SameCycle x b
  have : DecidablePred p := Classical.decPred p
  have hσp : ∀ x, p (σ x) ↔ p x := fun x => by
    simp only [p, sameCycle_apply_left_iff]
  have hτp : ∀ x, p (τ x) ↔ p x := swap_mul_sameCycle_or_invariant σ a b
  have hrest : τ.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (hτp x)) =
      σ.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (hσp x)) := by
    refine Equiv.ext fun ⟨x, hx⟩ => Subtype.ext ?_
    have hxa : σ x ≠ a := fun hEq => hx (Or.inl ⟨1, by simpa using hEq⟩)
    have hxb : σ x ≠ b := fun hEq => hx (Or.inr ⟨1, by simpa using hEq⟩)
    simp [τ, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hσ_sub : (σ.subtypePerm hσp).fullCycleType =
      Function.minimalPeriod σ a ::ₘ {Function.minimalPeriod σ b} := by
    let q : {x : α // p x} → Prop := fun x => σ.SameCycle x.1 a
    have : DecidablePred q := Classical.decPred q
    have : DecidablePred fun x => σ.SameCycle x a := Classical.decPred _
    have : DecidablePred fun x => σ.SameCycle x b := Classical.decPred _
    have hq : ∀ x : {x : α // p x}, q (σ.subtypePerm hσp x) ↔ q x := fun x => by
      simp only [q, Equiv.Perm.subtypePerm_apply, sameCycle_apply_left_iff]
    rw [Equiv.Perm.fullCycleType_eq_add_subtypePerm (σ.subtypePerm hσp) q hq]
    have h1 : ((σ.subtypePerm hσp).subtypePerm hq).fullCycleType =
        {Function.minimalPeriod σ a} := by
      have hall : ∀ y : {x : {x : α // p x} // q x},
          ((σ.subtypePerm hσp).subtypePerm hq).SameCycle ⟨⟨a, Or.inl .rfl⟩, .rfl⟩ y := by
        intro y
        rw [subtypePerm_sameCycle_iff, subtypePerm_sameCycle_iff]
        exact y.2.symm
      rw [Equiv.Perm.fullCycleType_of_forall_sameCycle _ hall]
      congr 1
      rw [← card_sameCycle_eq_minimalPeriod σ a]
      exact Fintype.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, Or.inl x.2⟩, x.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    have h2 : ((σ.subtypePerm hσp).subtypePerm (p := fun x => ¬ q x)
        (fun x => not_congr (hq x))).fullCycleType = {Function.minimalPeriod σ b} := by
      have hnb : ¬ q ⟨b, Or.inr .rfl⟩ := fun hba => h hba.symm
      have hall : ∀ y : {x : {x : α // p x} // ¬ q x},
          ((σ.subtypePerm hσp).subtypePerm (p := fun x => ¬ q x)
            (fun x => not_congr (hq x))).SameCycle ⟨⟨b, Or.inr .rfl⟩, hnb⟩ y := by
        intro y
        rw [subtypePerm_sameCycle_iff, subtypePerm_sameCycle_iff]
        exact (y.1.2.resolve_left y.2).symm
      rw [Equiv.Perm.fullCycleType_of_forall_sameCycle _ hall]
      congr 1
      rw [← card_sameCycle_eq_minimalPeriod σ b]
      exact Fintype.card_congr
        ⟨fun x => ⟨x.1.1, x.1.2.resolve_left x.2⟩,
         fun x => ⟨⟨x.1, Or.inr x.2⟩, fun hxa => h (hxa.symm.trans x.2)⟩,
         fun _ => rfl, fun _ => rfl⟩
    rw [h1, h2]
    rfl
  have hτ_sub : (τ.subtypePerm hτp).fullCycleType =
      {Function.minimalPeriod σ a + Function.minimalPeriod σ b} := by
    have hall : ∀ y : {x : α // p x}, (τ.subtypePerm hτp).SameCycle ⟨a, Or.inl .rfl⟩ y := by
      intro y
      rw [subtypePerm_sameCycle_iff]
      exact (swap_mul_sameCycle_iff_of_not_sameCycle h y.1).mpr y.2
    rw [Equiv.Perm.fullCycleType_of_forall_sameCycle _ hall, card_sameCycle_or_eq_add h]
  have hσ_eq : σ.fullCycleType = Function.minimalPeriod σ a ::ₘ Function.minimalPeriod σ b ::ₘ
      (σ.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (hσp x))).fullCycleType := by
    rw [Equiv.Perm.fullCycleType_eq_add_subtypePerm σ p hσp, hσ_sub]
    simp [Multiset.cons_add]
  have hτ_eq : τ.fullCycleType =
      (Function.minimalPeriod σ a + Function.minimalPeriod σ b) ::ₘ
        (σ.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (hσp x))).fullCycleType := by
    rw [Equiv.Perm.fullCycleType_eq_add_subtypePerm τ p hτp, hτ_sub, hrest]
    simp [Multiset.singleton_add]
  rw [hτ_eq, hσ_eq, Multiset.erase_cons_head, Multiset.erase_cons_head]

/-- When `a` and `b` lie in distinct cycles of `σ`, the merged cycle of `Equiv.swap a b * σ`
containing `a` (and `b`) has length `minimalPeriod σ a + minimalPeriod σ b`. -/
theorem minimalPeriod_swap_mul_of_not_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    {σ : Perm α} {a b : α} (h : ¬ σ.SameCycle a b) :
    Function.minimalPeriod (Equiv.swap a b * σ) a =
      Function.minimalPeriod σ a + Function.minimalPeriod σ b := by
  have : Fintype α := Fintype.ofFinite α
  let τ := Equiv.swap a b * σ
  have : DecidablePred fun x => τ.SameCycle x a := Classical.decPred _
  have : DecidablePred fun x => σ.SameCycle x a ∨ σ.SameCycle x b := Classical.decPred _
  rw [← card_sameCycle_eq_minimalPeriod τ a, ← card_sameCycle_or_eq_add h]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun x =>
    ⟨fun hxa => (swap_mul_sameCycle_iff_of_not_sameCycle h x).mp hxa.symm,
     fun hxp => ((swap_mul_sameCycle_iff_of_not_sameCycle h x).mpr hxp).symm⟩)

/-- Splitting a single cycle via a swap: if `a ≠ b` and `σ.SameCycle a b`, then the two resulting
cycle lengths of `Equiv.swap a b * σ` sum to `Function.minimalPeriod σ a`. -/
theorem minimalPeriod_swap_mul_add_of_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    {σ : Perm α} {a b : α} (hab : a ≠ b) (h : σ.SameCycle a b) :
    Function.minimalPeriod (Equiv.swap a b * σ) a +
        Function.minimalPeriod (Equiv.swap a b * σ) b =
      Function.minimalPeriod σ a := by
  have hnot : ¬ (Equiv.swap a b * σ).SameCycle a b :=
    TauCeti.not_sameCycle_swap_mul_of_ne_of_sameCycle hab h
  have hmp := minimalPeriod_swap_mul_of_not_sameCycle hnot
  have hback : Equiv.swap a b * (Equiv.swap a b * σ) = σ := by simp [← mul_assoc]
  rw [hback] at hmp
  exact hmp.symm

/-- Splitting a single cycle via a swap: if `a ≠ b` and `σ.SameCycle a b`, then
`(Equiv.swap a b * σ).fullCycleType` replaces one copy of `Function.minimalPeriod σ a` with the
two new cycle lengths containing `a` and `b`. -/
theorem fullCycleType_swap_mul_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Perm α} {a b : α} (hab : a ≠ b) (h : σ.SameCycle a b) :
    (Equiv.swap a b * σ).fullCycleType =
      Function.minimalPeriod (Equiv.swap a b * σ) a ::ₘ
        Function.minimalPeriod (Equiv.swap a b * σ) b ::ₘ
          (σ.fullCycleType.erase (Function.minimalPeriod σ a)) := by
  set τ := Equiv.swap a b * σ
  have hnot : ¬ τ.SameCycle a b :=
    TauCeti.not_sameCycle_swap_mul_of_ne_of_sameCycle hab h
  have hback : Equiv.swap a b * τ = σ := by simp [τ, ← mul_assoc]
  have hmerge := fullCycleType_swap_mul_of_not_sameCycle hnot
  rw [hback, minimalPeriod_swap_mul_add_of_sameCycle hab h] at hmerge
  have hma : Function.minimalPeriod τ a ∈ τ.fullCycleType := minimalPeriod_mem_fullCycleType τ a
  have hmb : Function.minimalPeriod τ b ∈ τ.fullCycleType.erase (Function.minimalPeriod τ a) := by
    by_cases hEq : Function.minimalPeriod τ b = Function.minimalPeriod τ a
    · rw [hEq]
      have hcount : 2 ≤ τ.fullCycleType.count (Function.minimalPeriod τ a) := by
        have : Fintype (Quotient (SameCycle.setoid τ)) := Fintype.ofFinite _
        have : DecidableEq (Quotient (SameCycle.setoid τ)) := Classical.decEq _
        let f : Quotient (SameCycle.setoid τ) → ℕ := fun q => Function.minimalPeriod τ q.out
        have hf : ∀ y, f (Quotient.mk (SameCycle.setoid τ) y) = Function.minimalPeriod τ y := by
          intro y
          have hq : τ.SameCycle (Quotient.mk (SameCycle.setoid τ) y).out y :=
            Quotient.exact (Quotient.out_eq (Quotient.mk (SameCycle.setoid τ) y))
          exact hq.minimalPeriod_eq
        rw [Equiv.Perm.fullCycleType_eq_map_univ τ (Equiv.refl _) hf]
        let qa : Quotient (SameCycle.setoid τ) := Quotient.mk _ a
        let qb : Quotient (SameCycle.setoid τ) := Quotient.mk _ b
        have hqab : qa ≠ qb := fun hq => hnot (Quotient.exact hq)
        have hsub : ({qa, qb} : Finset _) ⊆
            Finset.univ.filter (fun q => Function.minimalPeriod τ a = f q) := by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hq with rfl | rfl
          · exact (hf a).symm
          · rw [hf b, hEq]
        have h2 : 2 ≤ (Finset.univ.filter (fun q => Function.minimalPeriod τ a = f q)).card :=
          (by simp [hqab] : 2 = ({qa, qb} : Finset _).card).trans_le (Finset.card_le_card hsub)
        simpa [Multiset.count_map, Finset.card_def] using h2
      rw [← Multiset.count_pos, Multiset.count_erase_self]
      omega
    · rw [Multiset.mem_erase_of_ne hEq]
      exact minimalPeriod_mem_fullCycleType τ b
  rw [hmerge, Multiset.erase_cons_head, Multiset.cons_erase hmb, Multiset.cons_erase hma]

/-- Explicit cycle lengths in a cycle split: if `(σ ^ d) a = b` with
`0 < d < Function.minimalPeriod σ a`, then `Equiv.swap a b * σ` splits the cycle of `a` into
cycles of lengths `d` (containing `a`) and `Function.minimalPeriod σ a - d` (containing `b`). -/
theorem minimalPeriod_swap_mul_of_pow_eq {α : Type*} [Finite α] [DecidableEq α]
    {σ : Perm α} {a b : α} {d : ℕ} (hd0 : 0 < d) (hdL : d < Function.minimalPeriod σ a)
    (hpow : (σ ^ d) a = b) :
    Function.minimalPeriod (Equiv.swap a b * σ) a = d ∧
      Function.minimalPeriod (Equiv.swap a b * σ) b = Function.minimalPeriod σ a - d := by
  set τ := Equiv.swap a b * σ
  have hab : a ≠ b := by
    intro hEq
    have hper : Function.IsPeriodicPt (σ : α → α) d a := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, hpow, hEq]
    exact absurd (Nat.le_of_dvd hd0 hper.minimalPeriod_dvd) (by omega)
  have hsame : σ.SameCycle a b := ⟨d, by simpa using hpow⟩
  have hiter : ∀ k ≤ d - 1, (τ ^ k) a = (σ ^ k) a := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), pow_succ', Equiv.Perm.mul_apply]
      have hne_a : (σ ^ (m + 1)) a ≠ a := by
        intro hEq
        have hper : Function.IsPeriodicPt (σ : α → α) (m + 1) a := by
          rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, hEq]
        have := Nat.le_of_dvd (Nat.succ_pos m) hper.minimalPeriod_dvd
        omega
      have hne_b : (σ ^ (m + 1)) a ≠ b := by
        intro hEq
        rw [← hpow] at hEq
        have hdiff : (σ ^ (d - (m + 1))) a = a := by
          apply (σ ^ (m + 1)).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega), hEq]
        have hper : Function.IsPeriodicPt (σ : α → α) (d - (m + 1)) a := by
          rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, hdiff]
        have := Nat.le_of_dvd (by omega) hper.minimalPeriod_dvd
        omega
      have h1 : σ ((σ ^ m) a) = (σ ^ (m + 1)) a := by rw [pow_succ', Equiv.Perm.mul_apply]
      simp [h1, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
  have hper_d : Function.IsPeriodicPt (τ : α → α) d a := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
    have hd1 : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hd1, pow_succ', Equiv.Perm.mul_apply, hiter (d - 1) le_rfl]
    have hstep : σ ((σ ^ (d - 1)) a) = b := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hd1, hpow]
    simp [τ, hstep]
  have hmp_a : Function.minimalPeriod τ a = d := by
    apply le_antisymm (Nat.le_of_dvd hd0 hper_d.minimalPeriod_dvd)
    by_contra hlt
    push Not at hlt
    have hpos : 0 < Function.minimalPeriod τ a :=
      Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_of_finite τ a)
    have hfixed : (τ ^ Function.minimalPeriod τ a) a = a := by
      rw [Equiv.Perm.coe_pow]
      exact Function.iterate_minimalPeriod
    rw [hiter (Function.minimalPeriod τ a) (by omega)] at hfixed
    have hperσ : Function.IsPeriodicPt (σ : α → α) (Function.minimalPeriod τ a) a := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, hfixed]
    have := Nat.le_of_dvd hpos hperσ.minimalPeriod_dvd
    omega
  have hsum : Function.minimalPeriod τ a + Function.minimalPeriod τ b =
      Function.minimalPeriod σ a :=
    minimalPeriod_swap_mul_add_of_sameCycle hab hsame
  exact ⟨hmp_a, by omega⟩

/-- Explicit `fullCycleType` formula for splitting a cycle at distance `d` (`0 < d < L`). -/
theorem fullCycleType_swap_mul_of_pow_eq {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Perm α} {a b : α} {d : ℕ} (hd0 : 0 < d) (hdL : d < Function.minimalPeriod σ a)
    (hpow : (σ ^ d) a = b) :
    (Equiv.swap a b * σ).fullCycleType =
      d ::ₘ (Function.minimalPeriod σ a - d) ::ₘ
        (σ.fullCycleType.erase (Function.minimalPeriod σ a)) := by
  have hab : a ≠ b := by
    intro hEq
    have hper : Function.IsPeriodicPt (σ : α → α) d a := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, hpow, hEq]
    exact absurd (Nat.le_of_dvd hd0 hper.minimalPeriod_dvd) (by omega)
  have hsame : σ.SameCycle a b := ⟨d, by simpa using hpow⟩
  obtain ⟨ha, hb⟩ := minimalPeriod_swap_mul_of_pow_eq hd0 hdL hpow
  rw [fullCycleType_swap_mul_of_sameCycle hab hsame, ha, hb]

/-! ### Single-element deletion and insertion on `Fin (n + 1)` ↔ `Fin n` -/

/-- Construct a permutation of `Fin (n + 1)` mapping position `p` to value `a` and
`p.succAbove i` to `a.succAbove (s' i)`. -/
def insertAt {n : ℕ} (p a : Fin (n + 1)) (s' : Perm (Fin n)) : Perm (Fin (n + 1)) where
  toFun x := if hx : x = p then a else a.succAbove (s' ((finSuccAboveEquiv p).symm ⟨x, hx⟩))
  invFun y := if hy : y = a then p else p.succAbove (s'.symm ((finSuccAboveEquiv a).symm ⟨y, hy⟩))
  left_inv x := by
    by_cases hx : x = p
    · simp [hx]
    · simp only [hx, ↓reduceDIte]
      have hne : a.succAbove (s' ((finSuccAboveEquiv p).symm ⟨x, hx⟩)) ≠ a := a.succAbove_ne _
      simp only [hne, ↓reduceDIte]
      have h1 : (⟨a.succAbove (s' ((finSuccAboveEquiv p).symm ⟨x, hx⟩)), hne⟩ :
          {y : Fin (n + 1) // y ≠ a}) =
          finSuccAboveEquiv a (s' ((finSuccAboveEquiv p).symm ⟨x, hx⟩)) := rfl
      rw [h1, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact congrArg Subtype.val ((finSuccAboveEquiv p).apply_symm_apply ⟨x, hx⟩)
  right_inv y := by
    by_cases hy : y = a
    · simp [hy]
    · simp only [hy, ↓reduceDIte]
      have hne : p.succAbove (s'.symm ((finSuccAboveEquiv a).symm ⟨y, hy⟩)) ≠ p := p.succAbove_ne _
      simp only [hne, ↓reduceDIte]
      have h1 : (⟨p.succAbove (s'.symm ((finSuccAboveEquiv a).symm ⟨y, hy⟩)), hne⟩ :
          {x : Fin (n + 1) // x ≠ p}) =
          finSuccAboveEquiv p (s'.symm ((finSuccAboveEquiv a).symm ⟨y, hy⟩)) := rfl
      rw [h1, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      exact congrArg Subtype.val ((finSuccAboveEquiv a).apply_symm_apply ⟨y, hy⟩)

@[simp]
theorem insertAt_self {n : ℕ} (p a : Fin (n + 1)) (s' : Perm (Fin n)) :
    insertAt p a s' p = a := by
  simp [insertAt]

@[simp]
theorem insertAt_succAbove {n : ℕ} (p a : Fin (n + 1)) (s' : Perm (Fin n)) (i : Fin n) :
    insertAt p a s' (p.succAbove i) = a.succAbove (s' i) := by
  have hne : p.succAbove i ≠ p := p.succAbove_ne i
  simp only [insertAt, Equiv.coe_fn_mk, hne, ↓reduceDIte]
  have h1 : (⟨p.succAbove i, hne⟩ : {x : Fin (n + 1) // x ≠ p}) = finSuccAboveEquiv p i := rfl
  rw [h1, Equiv.symm_apply_apply]

/-- Remove position `p` (and its value `s p`) from `s : FinSeries (n + 1)` to obtain a series
on `Fin n`. -/
def removeAt {n : ℕ} (p : Fin (n + 1)) (s : FinSeries (n + 1)) : FinSeries n :=
  ((finSuccAboveEquiv p).trans
    (Equiv.subtypeEquiv s fun _ =>
      ⟨fun hx h => hx (s.injective h), fun hx h => hx (congrArg s h)⟩)).trans
    (finSuccAboveEquiv (s p)).symm

theorem removeAt_succAbove {n : ℕ} (p : Fin (n + 1)) (s : FinSeries (n + 1)) (i : Fin n) :
    (s p).succAbove (removeAt p s i) = s (p.succAbove i) :=
  congrArg Subtype.val ((finSuccAboveEquiv (s p)).apply_symm_apply
    ⟨s (p.succAbove i), fun h => p.succAbove_ne i (s.injective h)⟩)

private theorem insertAt_removeAt {n : ℕ} (p : Fin (n + 1)) (s : FinSeries (n + 1)) :
    insertAt p (s p) (removeAt p s) = s := by
  refine Equiv.ext fun x => ?_
  by_cases hxp : x = p
  · rw [hxp]; exact insertAt_self p (s p) (removeAt p s)
  · obtain ⟨i, hi⟩ := (finSuccAboveEquiv p).surjective ⟨x, hxp⟩
    have hx' : x = p.succAbove i := congrArg Subtype.val hi.symm
    rw [hx', insertAt_succAbove, removeAt_succAbove]

/-- Embed `σ' : Perm (Fin n)` into `Perm (Fin (n + 1))` by fixing `a` and acting via
`a.succAbove` on the remaining `n` elements. -/
def extendFixed {n : ℕ} (a : Fin (n + 1)) (σ' : Perm (Fin n)) : Perm (Fin (n + 1)) :=
  insertAt a a σ'

theorem extendFixed_def {n : ℕ} (a : Fin (n + 1)) (σ' : Perm (Fin n)) :
    extendFixed a σ' = insertAt a a σ' := by
  rfl

@[simp]
theorem extendFixed_self {n : ℕ} (a : Fin (n + 1)) (σ' : Perm (Fin n)) :
    extendFixed a σ' a = a :=
  insertAt_self a a σ'

@[simp]
theorem extendFixed_succAbove {n : ℕ} (a : Fin (n + 1)) (σ' : Perm (Fin n)) (i : Fin n) :
    extendFixed a σ' (a.succAbove i) = a.succAbove (σ' i) :=
  insertAt_succAbove a a σ' i

theorem extendFixed_mul {n : ℕ} (a : Fin (n + 1)) (σ₁ σ₂ : Perm (Fin n)) :
    extendFixed a (σ₁ * σ₂) = extendFixed a σ₁ * extendFixed a σ₂ := by
  refine Equiv.ext fun x => ?_
  by_cases hxa : x = a
  · rw [hxa]; simp
  · obtain ⟨i, hi⟩ := (finSuccAboveEquiv a).surjective ⟨x, hxa⟩
    have hx' : x = a.succAbove i := congrArg Subtype.val hi.symm
    rw [hx']; simp

@[simp]
theorem extendFixed_one {n : ℕ} (a : Fin (n + 1)) :
    extendFixed a 1 = 1 := by
  refine Equiv.ext fun x => ?_
  by_cases hxa : x = a
  · rw [hxa]; simp
  · obtain ⟨i, hi⟩ := (finSuccAboveEquiv a).surjective ⟨x, hxa⟩
    have hx' : x = a.succAbove i := congrArg Subtype.val hi.symm
    rw [hx']; simp

@[simp]
theorem extendFixed_inv {n : ℕ} (a : Fin (n + 1)) (σ' : Perm (Fin n)) :
    extendFixed a σ'⁻¹ = (extendFixed a σ')⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← extendFixed_mul, inv_mul_cancel, extendFixed_one]

theorem extendFixed_injective {n : ℕ} (a : Fin (n + 1)) :
    Function.Injective (extendFixed a : Perm (Fin n) → Perm (Fin (n + 1))) := by
  intro σ₁ σ₂ h
  refine Equiv.ext fun i => Fin.succAbove_right_injective (p := a) ?_
  rw [← extendFixed_succAbove, ← extendFixed_succAbove, h]

theorem extendFixed_pow_succAbove {n : ℕ} (a : Fin (n + 1)) (σ' : Perm (Fin n)) (k : ℕ)
    (i : Fin n) :
    (extendFixed a σ' ^ k) (a.succAbove i) = a.succAbove ((σ' ^ k) i) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, extendFixed_succAbove, pow_succ', Equiv.Perm.mul_apply]

theorem extendFixed_zpow_succAbove {n : ℕ} (a : Fin (n + 1)) (σ' : Perm (Fin n)) (k : ℤ)
    (i : Fin n) :
    (extendFixed a σ' ^ k) (a.succAbove i) = a.succAbove ((σ' ^ k) i) :=
  ((Function.Semiconj.perm_zpow_right (g := a.succAbove) (σ := σ') (τ := extendFixed a σ')
    (fun j => (extendFixed_succAbove a σ' j).symm) k) i).symm

theorem sameCycle_extendFixed_succAbove_iff {n : ℕ} (a : Fin (n + 1)) (σ' : Perm (Fin n))
    (i j : Fin n) :
    (extendFixed a σ').SameCycle (a.succAbove i) (a.succAbove j) ↔ σ'.SameCycle i j := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, Fin.succAbove_right_injective (p := a) (by rw [← extendFixed_zpow_succAbove, hk])⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [extendFixed_zpow_succAbove, hk]⟩

private theorem not_sameCycle_extendFixed_self_succAbove {n : ℕ} (a : Fin (n + 1))
    (σ' : Perm (Fin n)) (b' : Fin n) :
    ¬ (extendFixed a σ').SameCycle a (a.succAbove b') := by
  rintro ⟨k, hk⟩
  have hfix : (extendFixed a σ' ^ k) a = a :=
    (Function.Semiconj.perm_zpow_right (g := fun _ : Unit => a) (σ := (1 : Perm Unit))
      (τ := extendFixed a σ') (fun _ => (extendFixed_self a σ').symm) k) () |>.symm
  rw [hfix] at hk
  exact a.succAbove_ne b' hk.symm

theorem minimalPeriod_extendFixed_self {n : ℕ} (a : Fin (n + 1)) (σ' : Perm (Fin n)) :
    Function.minimalPeriod (extendFixed a σ') a = 1 :=
  Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (extendFixed_self a σ')

theorem minimalPeriod_extendFixed_succAbove {n : ℕ} (a : Fin (n + 1)) (σ' : Perm (Fin n))
    (i : Fin n) :
    Function.minimalPeriod (extendFixed a σ') (a.succAbove i) = Function.minimalPeriod σ' i := by
  have hiff : ∀ k, Function.IsPeriodicPt (extendFixed a σ' : Fin (n + 1) → Fin (n + 1)) k
      (a.succAbove i) ↔ Function.IsPeriodicPt (σ' : Fin n → Fin n) k i := by
    intro k
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow,
      extendFixed_pow_succAbove]
    exact Fin.succAbove_right_injective.eq_iff
  have hpos1 : 0 < Function.minimalPeriod (extendFixed a σ') (a.succAbove i) :=
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_of_finite _ _)
  have hpos2 : 0 < Function.minimalPeriod σ' i :=
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_of_finite _ _)
  apply le_antisymm
  · exact Nat.le_of_dvd hpos2
      ((hiff _).mpr (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd
  · exact Nat.le_of_dvd hpos1
      ((hiff _).mp (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd

/-- Extending `σ'` by a new fixed point `a` prepends a single `1`-cycle to `fullCycleType`. -/
theorem fullCycleType_extendFixed {n : ℕ} (a : Fin (n + 1)) (σ' : Perm (Fin n)) :
    (extendFixed a σ').fullCycleType = 1 ::ₘ σ'.fullCycleType := by
  have hp : ∀ x, extendFixed a σ' x = a ↔ x = a := fun x =>
    ⟨fun h => (extendFixed a σ').injective (h.trans (extendFixed_self a σ').symm),
     fun h => h ▸ extendFixed_self a σ'⟩
  rw [Equiv.Perm.fullCycleType_eq_add_subtypePerm (extendFixed a σ') (fun x => x = a) hp]
  have hall : ∀ y : {x : Fin (n + 1) // x = a},
      ((extendFixed a σ').subtypePerm (p := fun x => x = a) hp).SameCycle ⟨a, rfl⟩ y := by
    rintro ⟨x, rfl⟩
    exact .rfl
  rw [@Equiv.Perm.fullCycleType_of_forall_sameCycle _ (Subtype.fintype _) _ _ _ hall]
  have hcard1 : @Fintype.card {x : Fin (n + 1) // x = a} (Subtype.fintype _) = 1 :=
    (@Fintype.card_eq_one_iff _ (Subtype.fintype _)).mpr ⟨⟨a, rfl⟩, fun ⟨_, hx⟩ => Subtype.ext hx⟩
  have h2 : ((extendFixed a σ').subtypePerm (p := fun x => x ≠ a)
      (fun x => not_congr (hp x))) = (finSuccAboveEquiv a).permCongr σ' := by
    refine Equiv.ext fun ⟨x, hx⟩ => Subtype.ext ?_
    obtain ⟨i, hi⟩ := (finSuccAboveEquiv a).surjective ⟨x, hx⟩
    rw [← hi, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    simp only [Equiv.Perm.subtypePerm_apply, finSuccAboveEquiv_apply, extendFixed_succAbove]
  rw [hcard1, h2, Equiv.Perm.fullCycleType_permCongr]
  simp [Multiset.singleton_add]

/-- Remove `a` from its cycle in `γ : Perm (Fin (n + 1))`, yielding a permutation of `Fin n`:
`i` is sent to the preimage under `a.succAbove` of `if γ (a.succAbove i) = a then γ a else
γ (a.succAbove i)`. -/
def deleteElem {n : ℕ} (γ : Perm (Fin (n + 1))) (a : Fin (n + 1)) : Perm (Fin n) :=
  (finSuccAboveEquiv a).symm.permCongr
    ((Equiv.swap a (γ a) * γ).subtypePerm (p := fun x => x ≠ a) fun x =>
      ⟨fun hx hxa => hx (by rw [hxa]; simp),
       fun hxa hEq => hxa ((Equiv.swap a (γ a) * γ).injective (by simpa using hEq))⟩)

theorem extendFixed_deleteElem {n : ℕ} (γ : Perm (Fin (n + 1))) (a : Fin (n + 1)) :
    extendFixed a (deleteElem γ a) = Equiv.swap a (γ a) * γ := by
  refine Equiv.ext fun x => ?_
  by_cases hxa : x = a
  · rw [hxa]; simp
  · obtain ⟨i, hi⟩ := (finSuccAboveEquiv a).surjective ⟨x, hxa⟩
    have hx' : x = a.succAbove i := congrArg Subtype.val hi.symm
    rw [hx', extendFixed_succAbove]
    have hinv : ∀ x : Fin (n + 1), (Equiv.swap a (γ a) * γ) x ≠ a ↔ x ≠ a := fun x =>
      ⟨fun hx h => hx (by rw [h]; simp),
       fun h hEq => h ((Equiv.swap a (γ a) * γ).injective (by simpa using hEq))⟩
    have h1 := congrArg Subtype.val ((finSuccAboveEquiv a).apply_symm_apply
      ((Equiv.swap a (γ a) * γ).subtypePerm (p := fun x => x ≠ a) hinv (finSuccAboveEquiv a i)))
    exact h1

theorem deleteElem_apply_succAbove {n : ℕ} (γ : Perm (Fin (n + 1))) (a : Fin (n + 1))
    (i : Fin n) :
    a.succAbove (deleteElem γ a i) =
      if γ (a.succAbove i) = a then γ a else γ (a.succAbove i) := by
  rw [← extendFixed_succAbove, extendFixed_deleteElem, Equiv.Perm.mul_apply]
  split_ifs with h
  · simp [h]
  · exact Equiv.swap_apply_of_ne_of_ne h fun hEq => a.succAbove_ne i (γ.injective hEq)

/-- Fundamental swap factorization: every `γ : Perm (Fin (n + 1))` factors as
`Equiv.swap a (γ a) * extendFixed a (deleteElem γ a)`. -/
theorem eq_swap_mul_extendFixed_deleteElem {n : ℕ} (γ : Perm (Fin (n + 1))) (a : Fin (n + 1)) :
    γ = Equiv.swap a (γ a) * extendFixed a (deleteElem γ a) := by
  rw [extendFixed_deleteElem, ← mul_assoc, Equiv.swap_mul_self, one_mul]

@[simp]
theorem deleteElem_extendFixed {n : ℕ} (a : Fin (n + 1)) (σ' : Perm (Fin n)) :
    deleteElem (extendFixed a σ') a = σ' := by
  apply extendFixed_injective a
  rw [extendFixed_deleteElem, extendFixed_self, Equiv.swap_self]
  exact one_mul _

/-- Insert `a` into `γ' : Perm (Fin n)` with image `b : Fin (n + 1)` (if `b = a`, `a` is added as
a fixed point; if `b = a.succAbove b'`, `a` is spliced directly before `b'` in `γ'`). -/
def insertElem {n : ℕ} (γ' : Perm (Fin n)) (a b : Fin (n + 1)) : Perm (Fin (n + 1)) :=
  Equiv.swap a b * extendFixed a γ'

theorem insertElem_def {n : ℕ} (γ' : Perm (Fin n)) (a b : Fin (n + 1)) :
    insertElem γ' a b = Equiv.swap a b * extendFixed a γ' := by
  rfl

@[simp]
theorem insertElem_apply_self {n : ℕ} (γ' : Perm (Fin n)) (a b : Fin (n + 1)) :
    insertElem γ' a b a = b := by
  simp [insertElem_def]

@[simp]
theorem deleteElem_insertElem {n : ℕ} (γ' : Perm (Fin n)) (a b : Fin (n + 1)) :
    deleteElem (insertElem γ' a b) a = γ' := by
  apply extendFixed_injective a
  rw [extendFixed_deleteElem, insertElem_apply_self, insertElem_def, ← mul_assoc,
    Equiv.swap_mul_self, one_mul]

/-- Inserting `a` into `σ'` with target `b = a.succAbove b'` extends `b'`'s cycle by `1`. -/
theorem fullCycleType_swap_mul_extendFixed {n : ℕ} (σ' : Perm (Fin n)) (a : Fin (n + 1))
    (b' : Fin n) :
    (Equiv.swap a (a.succAbove b') * extendFixed a σ').fullCycleType =
      (Function.minimalPeriod σ' b' + 1) ::ₘ
        (σ'.fullCycleType.erase (Function.minimalPeriod σ' b')) := by
  rw [fullCycleType_swap_mul_of_not_sameCycle (not_sameCycle_extendFixed_self_succAbove a σ' b'),
    minimalPeriod_extendFixed_self, minimalPeriod_extendFixed_succAbove,
    fullCycleType_extendFixed, Multiset.erase_cons_head, add_comm]

/-- The cycle containing `a` in `Equiv.swap a (a.succAbove b') * extendFixed a σ'` has length
`Function.minimalPeriod σ' b' + 1`. -/
theorem minimalPeriod_swap_mul_extendFixed {n : ℕ} (σ' : Perm (Fin n)) (a : Fin (n + 1))
    (b' : Fin n) :
    Function.minimalPeriod (Equiv.swap a (a.succAbove b') * extendFixed a σ') a =
      Function.minimalPeriod σ' b' + 1 := by
  rw [minimalPeriod_swap_mul_of_not_sameCycle (not_sameCycle_extendFixed_self_succAbove a σ' b'),
    minimalPeriod_extendFixed_self, minimalPeriod_extendFixed_succAbove, add_comm]

/-- Deleting any element `a` from an `(n + 1)`-cycle (`n ≥ 1`) produces an `n`-cycle. -/
theorem deleteElem_isCycle_of_isCycle {n : ℕ} (hn : 1 ≤ n) {γ : Perm (Fin (n + 1))}
    (hγ : γ.fullCycleType = {n + 1}) (a : Fin (n + 1)) :
    (deleteElem γ a).fullCycleType = {n} := by
  have hne : γ a ≠ a := by
    intro hfix
    have h1 : Function.minimalPeriod γ a = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
    have hmem := minimalPeriod_mem_fullCycleType γ a
    rw [h1, hγ, Multiset.mem_singleton] at hmem
    omega
  obtain ⟨b', hb'⟩ := (finSuccAboveEquiv a).surjective ⟨γ a, hne⟩
  have hγa : γ a = a.succAbove b' := congrArg Subtype.val hb'.symm
  have hft : γ.fullCycleType =
      (Function.minimalPeriod (deleteElem γ a) b' + 1) ::ₘ
        ((deleteElem γ a).fullCycleType.erase (Function.minimalPeriod (deleteElem γ a) b')) := by
    conv_lhs => rw [eq_swap_mul_extendFixed_deleteElem γ a, hγa]
    exact fullCycleType_swap_mul_extendFixed (deleteElem γ a) a b'
  rw [hγ] at hft
  have hcard := congrArg Multiset.card hft
  simp only [Multiset.card_singleton, Multiset.card_cons] at hcard
  have herase : (deleteElem γ a).fullCycleType.erase
      (Function.minimalPeriod (deleteElem γ a) b') = 0 :=
    Multiset.card_eq_zero.mp (by omega)
  rw [herase] at hft
  have hmp : Function.minimalPeriod (deleteElem γ a) b' = n := by
    have hmem : n + 1 ∈ ((Function.minimalPeriod (deleteElem γ a) b' + 1) ::ₘ 0 : Multiset ℕ) := by
      rw [← hft]
      exact Multiset.mem_singleton_self _
    simp at hmem
    omega
  rw [← Multiset.cons_erase (minimalPeriod_mem_fullCycleType (deleteElem γ a) b'), herase, hmp]
  rfl

/-- Inserting `a` with target `b ≠ a` into an `n`-cycle produces an `(n + 1)`-cycle. -/
theorem insertElem_isCycle_of_isCycle {n : ℕ} {γ' : Perm (Fin n)}
    (hγ' : γ'.fullCycleType = {n}) {a b : Fin (n + 1)} (hab : b ≠ a) :
    (insertElem γ' a b).fullCycleType = {n + 1} := by
  obtain ⟨b', hb'⟩ := (finSuccAboveEquiv a).surjective ⟨b, hab⟩
  have hb : b = a.succAbove b' := congrArg Subtype.val hb'.symm
  have hmp : Function.minimalPeriod γ' b' = n := by
    have hmem := minimalPeriod_mem_fullCycleType γ' b'
    rw [hγ', Multiset.mem_singleton] at hmem
    exact hmem
  rw [insertElem_def, hb, fullCycleType_swap_mul_extendFixed, hmp, hγ', Multiset.erase_singleton]
  rfl

/-! ### Cycle-type effect of `Equiv.swap a b * extendFixed a σ' * Equiv.swap a c` -/

/-- Right-multiplying `extendFixed a σ'` by `Equiv.swap a (a.succAbove c')` inserts `a` into
`c'`'s cycle, increasing its length by `1`. -/
theorem fullCycleType_extendFixed_mul_swap {n : ℕ} (σ' : Perm (Fin n)) (a : Fin (n + 1))
    (c' : Fin n) :
    (extendFixed a σ' * Equiv.swap a (a.succAbove c')).fullCycleType =
      (Function.minimalPeriod σ' c' + 1) ::ₘ
        (σ'.fullCycleType.erase (Function.minimalPeriod σ' c')) := by
  rw [fullCycleType_mul_swap_eq_swap_mul, fullCycleType_swap_mul_extendFixed]

private theorem pow_extendFixed_mul_swap_apply_self {n : ℕ} (σ' : Perm (Fin n))
    (a : Fin (n + 1)) (c' : Fin n) :
    ∀ k, 1 ≤ k → k ≤ Function.minimalPeriod σ' c' →
      ((extendFixed a σ' * Equiv.swap a (a.succAbove c')) ^ k) a =
        a.succAbove ((σ' ^ k) c') := by
  intro k hk1 hkL
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega)]
      have hne_c : (σ' ^ m) c' ≠ c' := by
        intro hEq
        have hper : Function.IsPeriodicPt (σ' : Fin n → Fin n) m c' := by
          rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, hEq]
        have := Nat.le_of_dvd (by omega) hper.minimalPeriod_dvd
        omega
      have hne_ac : a.succAbove ((σ' ^ m) c') ≠ a.succAbove c' :=
        fun h => hne_c (Fin.succAbove_right_injective h)
      simp [Equiv.swap_apply_of_ne_of_ne (a.succAbove_ne _) hne_ac, pow_succ']

private theorem minimalPeriod_extendFixed_mul_swap_self {n : ℕ} (σ' : Perm (Fin n))
    (a : Fin (n + 1)) (c' : Fin n) :
    Function.minimalPeriod (extendFixed a σ' * Equiv.swap a (a.succAbove c')) a =
      Function.minimalPeriod σ' c' + 1 := by
  set τ := extendFixed a σ' * Equiv.swap a (a.succAbove c')
  set L := Function.minimalPeriod σ' c'
  have hLpos : 0 < L :=
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_of_finite σ' c')
  have hper : Function.IsPeriodicPt (τ : Fin (n + 1) → Fin (n + 1)) (L + 1) a := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow,
      pow_succ', Equiv.Perm.mul_apply,
      pow_extendFixed_mul_swap_apply_self σ' a c' L hLpos le_rfl]
    have hLc : (σ' ^ L) c' = c' := by
      rw [Equiv.Perm.coe_pow]
      exact Function.iterate_minimalPeriod
    simp [τ, hLc]
  apply le_antisymm (Nat.le_of_dvd (Nat.succ_pos L) hper.minimalPeriod_dvd)
  by_contra hlt
  push Not at hlt
  have hmpos : 0 < Function.minimalPeriod τ a :=
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_of_finite τ a)
  have hfix : (τ ^ Function.minimalPeriod τ a) a = a := by
    rw [Equiv.Perm.coe_pow]
    exact Function.iterate_minimalPeriod
  rw [pow_extendFixed_mul_swap_apply_self σ' a c' (Function.minimalPeriod τ a)
    hmpos (by omega)] at hfix
  exact a.succAbove_ne _ hfix

/-- Splitting case (i) of `Equiv.swap a (a.succAbove b') * extendFixed a σ' *
Equiv.swap a (a.succAbove c')`: when `(σ' ^ (r + 1)) c' = b'` with `r < minimalPeriod σ' c'`,
the cycle of length `L = minimalPeriod σ' c'` splits into cycles of lengths `r + 1` (containing
`a`) and `L - r` (containing `a.succAbove c'` and `a.succAbove b'`). -/
theorem fullCycleType_swap_mul_extendFixed_mul_swap_of_pow_eq {n : ℕ} {σ' : Perm (Fin n)}
    {a : Fin (n + 1)} {b' c' : Fin n} {r : ℕ}
    (hr : r < Function.minimalPeriod σ' c') (hpow : (σ' ^ (r + 1)) c' = b') :
    (Equiv.swap a (a.succAbove b') * extendFixed a σ' *
        Equiv.swap a (a.succAbove c')).fullCycleType =
      (r + 1) ::ₘ (Function.minimalPeriod σ' c' - r) ::ₘ
        (σ'.fullCycleType.erase (Function.minimalPeriod σ' c')) := by
  set τ := extendFixed a σ' * Equiv.swap a (a.succAbove c')
  rw [mul_assoc]
  have hmpτ : Function.minimalPeriod τ a = Function.minimalPeriod σ' c' + 1 :=
    minimalPeriod_extendFixed_mul_swap_self σ' a c'
  have hτpow : (τ ^ (r + 1)) a = a.succAbove b' := by
    rw [pow_extendFixed_mul_swap_apply_self σ' a c' (r + 1) (Nat.succ_pos r) (by omega), hpow]
  have hsplit := fullCycleType_swap_mul_of_pow_eq (σ := τ) (a := a) (b := a.succAbove b')
    (d := r + 1) (Nat.succ_pos r) (by omega) hτpow
  rw [hmpτ, fullCycleType_extendFixed_mul_swap, Multiset.erase_cons_head] at hsplit
  simpa [Nat.succ_sub_succ] using hsplit

private theorem pow_minimalPeriod_mul {α : Type*} (σ : Perm α) (x : α) (q : ℕ) :
    (σ ^ (Function.minimalPeriod σ x * q)) x = x := by
  induction q with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply]
    have hL : (σ ^ Function.minimalPeriod σ x) x = x := by
      rw [Equiv.Perm.coe_pow]
      exact Function.iterate_minimalPeriod
    rw [hL, ih]

/-- Existential form of the splitting case (i): whenever `σ'.SameCycle c' b'`, there exists
`r < Function.minimalPeriod σ' c'` with `(σ' ^ (r + 1)) c' = b'` and the exact split
`fullCycleType`. -/
theorem exists_split_fullCycleType_of_sameCycle {n : ℕ} {σ' : Perm (Fin n)}
    {a : Fin (n + 1)} {b' c' : Fin n} (h : σ'.SameCycle c' b') :
    ∃ r < Function.minimalPeriod σ' c',
      (σ' ^ (r + 1)) c' = b' ∧
      (Equiv.swap a (a.succAbove b') * extendFixed a σ' *
          Equiv.swap a (a.succAbove c')).fullCycleType =
        (r + 1) ::ₘ (Function.minimalPeriod σ' c' - r) ::ₘ
          (σ'.fullCycleType.erase (Function.minimalPeriod σ' c')) := by
  set L := Function.minimalPeriod σ' c'
  have hLpos : 0 < L :=
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_of_finite σ' c')
  obtain ⟨j, hjpos, hjpow⟩ :=
    h.exists_pos_pow_eq_of_mem_periodicPts (mem_periodicPts_of_finite σ' c')
  let r := (j - 1) % L
  have hr : r < L := Nat.mod_lt _ hLpos
  have hmod : (σ' ^ (r + 1)) c' = (σ' ^ j) c' := by
    have hdiv := Nat.div_add_mod (j - 1) L
    have hj_eq : j = (r + 1) + L * ((j - 1) / L) := by omega
    conv_rhs => rw [hj_eq, pow_add, Equiv.Perm.mul_apply, pow_minimalPeriod_mul σ' c']
  exact ⟨r, hr, hmod.trans hjpow,
    fullCycleType_swap_mul_extendFixed_mul_swap_of_pow_eq hr (hmod.trans hjpow)⟩

/-- Merging case (ii) of `Equiv.swap a (a.succAbove b') * extendFixed a σ' *
Equiv.swap a (a.succAbove c')`: when `¬ σ'.SameCycle c' b'`, the cycles of `c'` and `b'` merge
with `a` into a single cycle of length `minimalPeriod σ' c' + minimalPeriod σ' b' + 1`. -/
theorem fullCycleType_swap_mul_extendFixed_mul_swap_of_not_sameCycle {n : ℕ} {σ' : Perm (Fin n)}
    {a : Fin (n + 1)} {b' c' : Fin n} (h : ¬ σ'.SameCycle c' b') :
    (Equiv.swap a (a.succAbove b') * extendFixed a σ' *
        Equiv.swap a (a.succAbove c')).fullCycleType =
      (Function.minimalPeriod σ' c' + Function.minimalPeriod σ' b' + 1) ::ₘ
        ((σ'.fullCycleType.erase (Function.minimalPeriod σ' c')).erase
          (Function.minimalPeriod σ' b')) := by
  set τ := extendFixed a σ' * Equiv.swap a (a.succAbove c')
  rw [mul_assoc]
  have hnot_τ : ¬ τ.SameCycle a (a.succAbove b') := by
    intro hsame
    obtain ⟨j, _, hjpow⟩ :=
      hsame.exists_pos_pow_eq_of_mem_periodicPts (mem_periodicPts_of_finite τ a)
    set L := Function.minimalPeriod σ' c'
    have hmpτ : Function.minimalPeriod τ a = L + 1 :=
      minimalPeriod_extendFixed_mul_swap_self σ' a c'
    let m := j % (L + 1)
    have hm : (τ ^ m) a = a.succAbove b' := by
      have hdiv : j = m + (L + 1) * (j / (L + 1)) := by
        have := Nat.div_add_mod j (L + 1); omega
      rw [← hjpow]
      conv_rhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, ← hmpτ, pow_minimalPeriod_mul τ a]
    have hm0 : 1 ≤ m := by
      by_contra h0
      have hm_eq : m = 0 := by omega
      rw [hm_eq] at hm
      exact a.succAbove_ne b' hm.symm
    have hmL : m ≤ L := Nat.lt_succ_iff.mp (Nat.mod_lt j (Nat.succ_pos L))
    rw [pow_extendFixed_mul_swap_apply_self σ' a c' m hm0 hmL] at hm
    exact h ⟨m, by simpa using Fin.succAbove_right_injective hm⟩
  have hτ_b' : ∀ k : ℕ, (τ ^ k) (a.succAbove b') = a.succAbove ((σ' ^ k) b') := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      have hne_c : (σ' ^ m) b' ≠ c' := fun hEq =>
        h (SameCycle.symm ⟨m, by simpa using hEq⟩)
      have hne_ac : a.succAbove ((σ' ^ m) b') ≠ a.succAbove c' :=
        fun hEq => hne_c (Fin.succAbove_right_injective hEq)
      simp [τ, Equiv.swap_apply_of_ne_of_ne (a.succAbove_ne _) hne_ac, pow_succ']
  have hmp_b' : Function.minimalPeriod τ (a.succAbove b') = Function.minimalPeriod σ' b' := by
    have hiff : ∀ k, Function.IsPeriodicPt (τ : Fin (n + 1) → Fin (n + 1)) k (a.succAbove b') ↔
        Function.IsPeriodicPt (σ' : Fin n → Fin n) k b' := by
      intro k
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, hτ_b']
      exact Fin.succAbove_right_injective.eq_iff
    have hposτ : 0 < Function.minimalPeriod τ (a.succAbove b') :=
      Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_of_finite τ _)
    have hposσ : 0 < Function.minimalPeriod σ' b' :=
      Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_of_finite σ' _)
    apply le_antisymm
    · exact Nat.le_of_dvd hposσ
        ((hiff _).mpr (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd
    · exact Nat.le_of_dvd hposτ
        ((hiff _).mp (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd
  rw [fullCycleType_swap_mul_of_not_sameCycle hnot_τ,
    minimalPeriod_extendFixed_mul_swap_self, hmp_b', fullCycleType_extendFixed_mul_swap,
    Multiset.erase_cons_head]
  have hadd : Function.minimalPeriod σ' c' + 1 + Function.minimalPeriod σ' b' =
      Function.minimalPeriod σ' c' + Function.minimalPeriod σ' b' + 1 := by omega
  rw [hadd]

/-! ### Even→Odd and Odd→Even inductive theorems for `genPP` (Section 4.4.4) -/

private theorem retrogradePerm_eq_extendFixed_of_even {n : ℕ} (hn : Even n) :
    retrogradePerm (n + 1) = extendFixed ⟨n / 2, by omega⟩ (retrogradePerm n) := by
  obtain ⟨k, rfl⟩ := hn
  set mid : Fin (k + k + 1) := ⟨(k + k) / 2, by omega⟩
  have hmid : (mid : ℕ) = k := by simp [mid]; omega
  refine Equiv.ext fun x => ?_
  by_cases hx : x = mid
  · rw [hx, retrogradePerm_apply, extendFixed_self]
    exact Fin.ext (by simp [Fin.val_rev, hmid])
  · obtain ⟨i, hi⟩ := (finSuccAboveEquiv mid).surjective ⟨x, hx⟩
    have hx' : x = mid.succAbove i := congrArg Subtype.val hi.symm
    rw [hx', retrogradePerm_apply, extendFixed_succAbove, retrogradePerm_apply]
    apply Fin.ext
    by_cases hlt : (i : ℕ) < k
    · have h1 : i.castSucc < mid := by rw [Fin.lt_def, Fin.val_castSucc, hmid]; exact hlt
      have h2 : ¬ (Fin.rev i).castSucc < mid := by
        rw [Fin.lt_def]; simp [Fin.val_rev, hmid]; omega
      simp [Fin.succAbove, h1, h2, Fin.val_rev]; omega
    · have h1 : ¬ i.castSucc < mid := by rw [Fin.lt_def]; simp [hmid]; omega
      have h2 : (Fin.rev i).castSucc < mid := by
        rw [Fin.lt_def]; simp [Fin.val_rev, hmid]; omega
      simp [Fin.succAbove, h1, h2, Fin.val_rev]

/-- Removing the central note from an odd-length series (`n` even) gives an `n`-note series
whose mirror involution extends by fixing the central note. -/
def removeCenterSeries {n : ℕ} (_hn : Even n) (s : FinSeries (n + 1)) : FinSeries n :=
  removeAt ⟨n / 2, by omega⟩ s

private theorem finMirror_insertAt_of_even {n : ℕ} (hn : Even n) (s' : FinSeries n)
    (a : Fin (n + 1)) :
    finMirror (insertAt ⟨n / 2, by omega⟩ a s') = extendFixed a (finMirror s') := by
  let mid : Fin (n + 1) := ⟨n / 2, by omega⟩
  set s : FinSeries (n + 1) := insertAt mid a s'
  have hret : retrogradePerm (n + 1) = extendFixed mid (retrogradePerm n) :=
    retrogradePerm_eq_extendFixed_of_even hn
  refine Equiv.ext fun x => ?_
  by_cases hxa : x = a
  · rw [hxa]
    have hmid_rev : Fin.rev mid = mid := by
      have h := congrFun (congrArg DFunLike.coe hret) mid
      simpa [retrogradePerm_apply, extendFixed_self] using h
    rw [extendFixed_self, ← insertAt_self mid a s', finMirror_apply_series, hmid_rev]
  · obtain ⟨j, hj⟩ := (finSuccAboveEquiv a).surjective ⟨x, hxa⟩
    have hx' : x = a.succAbove j := congrArg Subtype.val hj.symm
    rw [hx']
    set i := s'.symm j
    have hij : a.succAbove j = s (mid.succAbove i) := by simp [s, i]
    have hstep : Fin.rev (mid.succAbove i) = mid.succAbove (Fin.rev i) := by
      have h := congrFun (congrArg DFunLike.coe hret) (mid.succAbove i)
      simpa [retrogradePerm_apply, extendFixed_succAbove] using h
    rw [extendFixed_succAbove, hij, finMirror_apply_series, hstep]
    simp [s, i]

theorem finMirror_eq_extendFixed_of_even {n : ℕ} (hn : Even n) (s : FinSeries (n + 1)) :
    finMirror s = extendFixed (s ⟨n / 2, by omega⟩) (finMirror (removeCenterSeries hn s)) := by
  have h := finMirror_insertAt_of_even hn (removeCenterSeries hn s) (s ⟨n / 2, by omega⟩)
  rwa [removeCenterSeries, insertAt_removeAt] at h

/-- Even `n` → Odd `n + 1` factorization of `genPP` (Section 4.4.4): removing the central note
`a = s mid` gives `genPP γ s = Equiv.swap a (γ a) * extendFixed a (genPP (deleteElem γ a) s')`. -/
theorem genPP_eq_of_even {n : ℕ} (hn : Even n) (γ : GenTransposition (n + 1))
    (s : FinSeries (n + 1)) :
    genPP γ s =
      Equiv.swap (s ⟨n / 2, by omega⟩) (γ (s ⟨n / 2, by omega⟩)) *
        extendFixed (s ⟨n / 2, by omega⟩)
          (genPP (deleteElem γ (s ⟨n / 2, by omega⟩)) (removeCenterSeries hn s)) := by
  conv_lhs =>
    rw [genPP_def, eq_swap_mul_extendFixed_deleteElem γ (s ⟨n / 2, by omega⟩),
      finMirror_eq_extendFixed_of_even hn s]
  rw [mul_assoc, ← extendFixed_mul, ← genPP_def]

/-- Even `n` → Odd `n + 1`, fixed-point case: if the central note `a = s mid` is fixed by `γ`,
then `genPP γ s` adds a `1`-cycle to the `n`-note generalized PP. -/
theorem fullCycleType_genPP_of_even_fixed {n : ℕ} (hn : Even n) {γ : GenTransposition (n + 1)}
    (s : FinSeries (n + 1)) (hfix : γ (s ⟨n / 2, by omega⟩) = s ⟨n / 2, by omega⟩) :
    (genPP γ s).fullCycleType =
      1 ::ₘ (genPP (deleteElem γ (s ⟨n / 2, by omega⟩))
        (removeCenterSeries hn s)).fullCycleType := by
  rw [genPP_eq_of_even hn γ s, hfix]
  have hsw : Equiv.swap (s ⟨n / 2, by omega⟩) (s ⟨n / 2, by omega⟩) = (1 : Perm (Fin (n + 1))) :=
    Equiv.swap_self _
  rw [hsw, one_mul, fullCycleType_extendFixed]

/-- Even `n` → Odd `n + 1`, non-fixed case: if the central note `a = s mid` satisfies
`γ a = a.succAbove b'`, then `genPP γ s` inserts `a` into the cycle of `b'` in the `n`-note
generalized PP (extending its length by `1`), and `a` lies in that extended cycle while sharing a
`γ`-cycle with `a.succAbove b'`. -/
theorem fullCycleType_genPP_of_even_ne {n : ℕ} (hn : Even n) {γ : GenTransposition (n + 1)}
    (s : FinSeries (n + 1)) {b' : Fin n}
    (hb' : γ (s ⟨n / 2, by omega⟩) = (s ⟨n / 2, by omega⟩).succAbove b') :
    let σ' := genPP (deleteElem γ (s ⟨n / 2, by omega⟩)) (removeCenterSeries hn s)
    (genPP γ s).fullCycleType =
        (Function.minimalPeriod σ' b' + 1) ::ₘ
          (σ'.fullCycleType.erase (Function.minimalPeriod σ' b')) ∧
      Function.minimalPeriod (genPP γ s) (s ⟨n / 2, by omega⟩) =
        Function.minimalPeriod σ' b' + 1 ∧
      γ.SameCycle (s ⟨n / 2, by omega⟩) ((s ⟨n / 2, by omega⟩).succAbove b') := by
  intro σ'
  refine ⟨?_, ?_, ⟨1, by simpa using hb'⟩⟩
  · rw [genPP_eq_of_even hn γ s, hb', fullCycleType_swap_mul_extendFixed]
  · rw [genPP_eq_of_even hn γ s, hb', minimalPeriod_swap_mul_extendFixed]

/-- Converse extension for Even `n` → Odd `n + 1`: inserting `a` into the center of `s'` produces
a series `s` of length `n + 1` with `s mid = a` and
`genPP (insertElem γ' a b) s = Equiv.swap a b * extendFixed a (genPP γ' s')`. -/
theorem exists_finSeries_genPP_insertElem_of_even {n : ℕ} (hn : Even n)
    (γ' : GenTransposition n) (s' : FinSeries n) (a b : Fin (n + 1)) :
    ∃ s : FinSeries (n + 1),
      s ⟨n / 2, by omega⟩ = a ∧
      genPP (insertElem γ' a b) s = Equiv.swap a b * extendFixed a (genPP γ' s') := by
  refine ⟨insertAt ⟨n / 2, by omega⟩ a s', insertAt_self _ a s', ?_⟩
  rw [genPP_def, insertElem_def, finMirror_insertAt_of_even hn s' a, mul_assoc, ← extendFixed_mul]
  rfl

private theorem retrogradePerm_eq_extendFixed_mul_swap_of_odd {n : ℕ} (hn : Odd n) :
    retrogradePerm (n + 1) =
      extendFixed ⟨n / 2 + 1, by obtain ⟨k, rfl⟩ := hn; omega⟩ (retrogradePerm n) *
        Equiv.swap ⟨n / 2 + 1, by obtain ⟨k, rfl⟩ := hn; omega⟩ ⟨n / 2, by omega⟩ := by
  obtain ⟨k, rfl⟩ := hn
  let p₁ : Fin (2 * k + 1 + 1) := ⟨(2 * k + 1) / 2 + 1, by omega⟩
  let p₀ : Fin (2 * k + 1 + 1) := ⟨(2 * k + 1) / 2, by omega⟩
  let mid : Fin (2 * k + 1) := ⟨k, by omega⟩
  have hp₁ : (p₁ : ℕ) = k + 1 := by simp [p₁]; omega
  have hp₀ : (p₀ : ℕ) = k := by simp [p₀]; omega
  change retrogradePerm (2 * k + 1 + 1) = extendFixed p₁ (retrogradePerm (2 * k + 1)) *
    Equiv.swap p₁ p₀
  have hp₀_eq : p₁.succAbove mid = p₀ := by
    apply Fin.ext
    have hlt : mid.castSucc < p₁ := by rw [Fin.lt_def]; simp [mid, hp₁]
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    simp [mid, hp₀]
  have hrev_mid : Fin.rev mid = mid := Fin.ext (by simp [Fin.val_rev, mid]; omega)
  refine Equiv.ext fun x => ?_
  by_cases hx1 : x = p₁
  · rw [hx1, retrogradePerm_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left, ← hp₀_eq,
      extendFixed_succAbove, retrogradePerm_apply, hrev_mid, hp₀_eq]
    exact Fin.ext (by simp [Fin.val_rev, hp₁, hp₀]; omega)
  · by_cases hx0 : x = p₀
    · rw [hx0, retrogradePerm_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right, extendFixed_self]
      exact Fin.ext (by simp [Fin.val_rev, hp₀]; omega)
    · obtain ⟨i, hi⟩ := (finSuccAboveEquiv p₁).surjective ⟨x, hx1⟩
      have hx' : x = p₁.succAbove i := congrArg Subtype.val hi.symm
      rw [hx'] at hx1 hx0 ⊢
      have hi_ne : i ≠ mid := fun h => hx0 (by rw [h, hp₀_eq])
      rw [retrogradePerm_apply, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hx1 hx0, extendFixed_succAbove, retrogradePerm_apply]
      apply Fin.ext
      by_cases hlt : (i : ℕ) < k
      · have h1 : i.castSucc < p₁ := by rw [Fin.lt_def]; simp [hp₁]; omega
        have h2 : ¬ (Fin.rev i).castSucc < p₁ := by
          rw [Fin.lt_def]; simp [Fin.val_rev, hp₁]; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h2)]
        simp [Fin.val_rev]; omega
      · have hgt : k < (i : ℕ) := by
          have : (i : ℕ) ≠ k := fun h => hi_ne (Fin.ext h)
          omega
        have h1 : ¬ i.castSucc < p₁ := by rw [Fin.lt_def]; simp [hp₁]; omega
        have h2 : (Fin.rev i).castSucc < p₁ := by
          rw [Fin.lt_def]; simp [Fin.val_rev, hp₁]; omega
        rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h1), Fin.succAbove_of_castSucc_lt _ _ h2]
        simp [Fin.val_rev]

private theorem rev_ne_self_of_odd {n : ℕ} (hn : Odd n) (x : Fin (n + 1)) :
    Fin.rev x ≠ x := by
  obtain ⟨k, rfl⟩ := hn
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_rev] at hv
  omega

private theorem exists_commute_retrograde_apply_eq {n : ℕ} (hn : Odd n)
    (pos : Fin (n + 1)) :
    ∃ q : Perm (Fin (n + 1)),
      q.permCongr (retrogradePerm (n + 1)) = retrogradePerm (n + 1) ∧
      q ⟨n / 2 + 1, by obtain ⟨k, rfl⟩ := hn; omega⟩ = pos := by
  let p₁ : Fin (n + 1) := ⟨n / 2 + 1, by obtain ⟨k, rfl⟩ := hn; omega⟩
  let p₀ : Fin (n + 1) := ⟨n / 2, by omega⟩
  have hrev_p₁ : Fin.rev p₁ = p₀ := by
    obtain ⟨k, rfl⟩ := hn
    exact Fin.ext (by simp [Fin.val_rev, p₁, p₀]; omega)
  have hrev_p₀ : Fin.rev p₀ = p₁ := by rw [← hrev_p₁, Fin.rev_rev]
  by_cases h1 : pos = p₁
  · rw [h1]; exact ⟨1, by simp, rfl⟩
  · by_cases h0 : pos = p₀
    · rw [h0]
      refine ⟨Equiv.swap p₁ p₀, Equiv.ext fun x => ?_, Equiv.swap_apply_left _ _⟩
      simp only [Equiv.permCongr_apply, Equiv.symm_swap, retrogradePerm_apply]
      by_cases hx1 : x = p₁
      · rw [hx1, Equiv.swap_apply_left, hrev_p₀, Equiv.swap_apply_left, hrev_p₁]
      · by_cases hx0 : x = p₀
        · rw [hx0, Equiv.swap_apply_right, hrev_p₁, Equiv.swap_apply_right, hrev_p₀]
        · have hrx1 : Fin.rev x ≠ p₁ := fun h => hx0 (by rw [← Fin.rev_rev x, h, hrev_p₁])
          have hrx0 : Fin.rev x ≠ p₀ := fun h => hx1 (by rw [← Fin.rev_rev x, h, hrev_p₀])
          rw [Equiv.swap_apply_of_ne_of_ne hx1 hx0, Equiv.swap_apply_of_ne_of_ne hrx1 hrx0]
    · set rpos := Fin.rev pos
      have hp10 : p₁ ≠ p₀ := fun h => rev_ne_self_of_odd hn p₁ (hrev_p₁.trans h.symm)
      have hpos_rpos : pos ≠ rpos := (rev_ne_self_of_odd hn pos).symm
      have hrpos_p1 : rpos ≠ p₁ := fun h =>
        h0 (by rw [← Fin.rev_rev pos, show pos.rev = p₁ from h, hrev_p₁])
      have hrpos_p0 : rpos ≠ p₀ := fun h =>
        h1 (by rw [← Fin.rev_rev pos, show pos.rev = p₀ from h, hrev_p₀])
      let q := Equiv.swap p₁ pos * Equiv.swap p₀ rpos
      have hq_p1 : q p₁ = pos := by
        simp [q, Equiv.swap_apply_of_ne_of_ne hp10 hrpos_p1.symm]
      have hq_p0 : q p₀ = rpos := by
        simp [q, Equiv.swap_apply_of_ne_of_ne hrpos_p1 hpos_rpos.symm]
      have hq_pos : q pos = p₁ := by
        simp [q, Equiv.swap_apply_of_ne_of_ne h0 hpos_rpos]
      have hq_rpos : q rpos = p₀ := by
        simp [q, Equiv.swap_apply_of_ne_of_ne hp10.symm (Ne.symm h0)]
      have hq_comm : ∀ x, q (Fin.rev x) = Fin.rev (q x) := by
        intro x
        by_cases hx1 : x = p₁
        · rw [hx1, hrev_p₁, hq_p0, hq_p1]
        · by_cases hx0 : x = p₀
          · rw [hx0, hrev_p₀, hq_p1, hq_p0, Fin.rev_rev]
          · by_cases hxp : x = pos
            · rw [hxp, hq_pos, hrev_p₁]; exact hq_rpos
            · by_cases hxr : x = rpos
              · rw [hxr, hq_rpos, hrev_p₀, show Fin.rev rpos = pos from Fin.rev_rev pos, hq_pos]
              · have hrx1 : Fin.rev x ≠ p₁ := fun h => hx0 (by rw [← Fin.rev_rev x, h, hrev_p₁])
                have hrx0 : Fin.rev x ≠ p₀ := fun h => hx1 (by rw [← Fin.rev_rev x, h, hrev_p₀])
                have hrxp : Fin.rev x ≠ pos := fun h => hxr (by rw [← Fin.rev_rev x, h])
                have hrxr : Fin.rev x ≠ rpos := fun h =>
                  hxp (by rw [← Fin.rev_rev x, h, Fin.rev_rev])
                simp [q, Equiv.swap_apply_of_ne_of_ne hx0 hxr,
                  Equiv.swap_apply_of_ne_of_ne hx1 hxp,
                  Equiv.swap_apply_of_ne_of_ne hrx0 hrxr,
                  Equiv.swap_apply_of_ne_of_ne hrx1 hrxp]
      refine ⟨q, Equiv.ext fun x => ?_, hq_p1⟩
      simp only [Equiv.permCongr_apply, retrogradePerm_apply]
      rw [hq_comm, Equiv.apply_symm_apply]

private theorem finMirror_insertAt_of_odd {n : ℕ} (hn : Odd n) (s' : FinSeries n)
    (a : Fin (n + 1)) :
    let p₁ : Fin (n + 1) := ⟨n / 2 + 1, by obtain ⟨k, rfl⟩ := hn; omega⟩
    let c' : Fin n := s' ⟨n / 2, by obtain ⟨k, rfl⟩ := hn; omega⟩
    finMirror (insertAt p₁ a s') a = a.succAbove c' ∧
    finMirror (insertAt p₁ a s') =
      extendFixed a (finMirror s') * Equiv.swap a (a.succAbove c') := by
  intro p₁ c'
  let p₀ : Fin (n + 1) := ⟨n / 2, by omega⟩
  let mid : Fin n := ⟨n / 2, by obtain ⟨k, rfl⟩ := hn; omega⟩
  set s : FinSeries (n + 1) := insertAt p₁ a s'
  have hp0_eq : p₁.succAbove mid = p₀ := by
    apply Fin.ext
    have hlt : mid.castSucc < p₁ := by rw [Fin.lt_def]; simp [mid, p₁]
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    rfl
  have hrev_p1 : Fin.rev p₁ = p₀ := by
    obtain ⟨k, rfl⟩ := hn
    exact Fin.ext (by simp [Fin.val_rev, p₁, p₀]; omega)
  have hrev_mid : Fin.rev mid = mid := by
    obtain ⟨k, rfl⟩ := hn
    exact Fin.ext (by simp [Fin.val_rev, mid]; omega)
  have hmir_a : finMirror s a = a.succAbove c' := by
    conv_lhs => rw [← insertAt_self p₁ a s']
    rw [finMirror_apply_series, hrev_p1, ← hp0_eq, insertAt_succAbove]
  have hret : retrogradePerm (n + 1) = extendFixed p₁ (retrogradePerm n) * Equiv.swap p₁ p₀ :=
    retrogradePerm_eq_extendFixed_mul_swap_of_odd hn
  refine ⟨hmir_a, Equiv.ext fun x => ?_⟩
  by_cases hxa : x = a
  · rw [hxa]
    have hfm_c' : finMirror s' c' = c' := by
      change finMirror s' (s' mid) = s' mid
      rw [finMirror_apply_series, hrev_mid]
    rw [hmir_a, Equiv.Perm.mul_apply, Equiv.swap_apply_left, extendFixed_succAbove, hfm_c']
  · by_cases hxc : x = a.succAbove c'
    · rw [hxc, Equiv.Perm.mul_apply, Equiv.swap_apply_right, extendFixed_self, ← hmir_a,
        ← Equiv.Perm.mul_apply, finMirror_mul_self]
      rfl
    · obtain ⟨j, hj⟩ := (finSuccAboveEquiv a).surjective ⟨x, hxa⟩
      have hx' : x = a.succAbove j := congrArg Subtype.val hj.symm
      rw [hx'] at hxa hxc ⊢
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxc, extendFixed_succAbove]
      set i := s'.symm j
      have hij : a.succAbove j = s (p₁.succAbove i) := by simp [s, i]
      have hi_ne_p0 : p₁.succAbove i ≠ p₀ := by
        intro hEq
        apply hxc
        rw [hij, hEq, ← hp0_eq, insertAt_succAbove]
      have hstep : Fin.rev (p₁.succAbove i) = p₁.succAbove (Fin.rev i) := by
        have h := congrFun (congrArg DFunLike.coe hret) (p₁.succAbove i)
        simpa [retrogradePerm_apply, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (p₁.succAbove_ne i) hi_ne_p0, extendFixed_succAbove] using h
      rw [hij, finMirror_apply_series, hstep, insertAt_succAbove]
      simp [i]

/-- For odd `n`, removing any element `a` from a series `s : FinSeries (n + 1)` yields a series
`s' : FinSeries n` whose center note is `finMirror s a`, with
`finMirror s = extendFixed a (finMirror s') * Equiv.swap a (finMirror s a)`. -/
theorem exists_finSeries_removeElem_of_odd {n : ℕ} (hn : Odd n) (s : FinSeries (n + 1))
    (a : Fin (n + 1)) :
    ∃ (s' : FinSeries n) (c' : Fin n),
      a.succAbove c' = finMirror s a ∧
      s' ⟨n / 2, by obtain ⟨k, rfl⟩ := hn; omega⟩ = c' ∧
      finMirror s = extendFixed a (finMirror s') * Equiv.swap a (finMirror s a) := by
  let p₁ : Fin (n + 1) := ⟨n / 2 + 1, by obtain ⟨k, rfl⟩ := hn; omega⟩
  obtain ⟨q, hq_ret, hq_p1⟩ := exists_commute_retrograde_apply_eq hn (s.symm a)
  set s₁ : FinSeries (n + 1) := q.trans s
  have hmir : finMirror s₁ = finMirror s := by
    refine Equiv.ext fun x => ?_
    have hq := congrFun (congrArg DFunLike.coe hq_ret) (s.symm x)
    simp only [Equiv.permCongr_apply, retrogradePerm_apply] at hq
    simp only [finMirror_apply, s₁, Equiv.trans_apply, Equiv.symm_trans_apply, hq]
  have hs1_p1 : s₁ p₁ = a := by
    change s (q p₁) = a
    rw [hq_p1, Equiv.apply_symm_apply]
  set s' : FinSeries n := removeAt p₁ s₁
  have hs1_eq : insertAt p₁ a s' = s₁ := by
    rw [← hs1_p1]
    exact insertAt_removeAt p₁ s₁
  obtain ⟨hmir_a, hmir_s⟩ := finMirror_insertAt_of_odd hn s' a
  rw [hs1_eq, hmir] at hmir_a hmir_s
  refine ⟨s', s' ⟨n / 2, by obtain ⟨k, rfl⟩ := hn; omega⟩, hmir_a.symm, rfl, ?_⟩
  rw [hmir_a]
  exact hmir_s

/-- Odd `n` → Even `n + 1` factorization of `genPP` (Section 4.4.4): removing any note `a`
yields a series `s' : FinSeries n` whose center note is `c' = finMirror s a` (under `a.succAbove`),
with `genPP γ s = Equiv.swap a (γ a) * extendFixed a (genPP (deleteElem γ a) s') *
Equiv.swap a (a.succAbove c')`. -/
theorem exists_genPP_eq_of_odd {n : ℕ} (hn : Odd n) (γ : GenTransposition (n + 1))
    (s : FinSeries (n + 1)) (a : Fin (n + 1)) :
    ∃ (s' : FinSeries n) (c' : Fin n),
      a.succAbove c' = finMirror s a ∧
      s' ⟨n / 2, by obtain ⟨k, rfl⟩ := hn; omega⟩ = c' ∧
      genPP γ s =
        Equiv.swap a (γ a) * extendFixed a (genPP (deleteElem γ a) s') *
          Equiv.swap a (a.succAbove c') := by
  obtain ⟨s', c', hc', hmid, hmir⟩ := exists_finSeries_removeElem_of_odd hn s a
  refine ⟨s', c', hc', hmid, ?_⟩
  conv_lhs => rw [genPP_def, eq_swap_mul_extendFixed_deleteElem γ a, hmir, ← hc']
  rw [← mul_assoc, mul_assoc (Equiv.swap a (γ a)), ← extendFixed_mul, ← genPP_def]

/-- Complete 3-case cycle-structure characterization for Odd `n` → Even `n + 1` (Section 4.4.4,
cases (i), (ii), (iii)): removing any note `a` produces an `n`-note series `s'` with center `c'`
and `σ' = genPP (deleteElem γ a) s'` such that `(genPP γ s).fullCycleType` arises from
`σ'.fullCycleType` by either:
- (iii) `γ a = a`: extending the central cycle of `σ'` by `1`;
- (i) `γ a = a.succAbove b'` with `σ'.SameCycle c' b'`: splitting the central cycle of length `L`
  into cycles of lengths `r + 1` and `L - r` (`r < L`);
- (ii) `γ a = a.succAbove b'` with `¬ σ'.SameCycle c' b'`: merging the central cycle of length
  `L₁` and `b'`'s cycle of length `L₂` into a single cycle of length `L₁ + L₂ + 1` (with
  `γ.SameCycle a (a.succAbove b')`). -/
theorem fullCycleType_genPP_of_odd_cases {n : ℕ} (hn : Odd n) (γ : GenTransposition (n + 1))
    (s : FinSeries (n + 1)) (a : Fin (n + 1)) :
    ∃ (s' : FinSeries n) (c' : Fin n),
      a.succAbove c' = finMirror s a ∧
      s' ⟨n / 2, by obtain ⟨k, rfl⟩ := hn; omega⟩ = c' ∧
      let σ' := genPP (deleteElem γ a) s'
      (γ a = a ∧
        (genPP γ s).fullCycleType =
          (Function.minimalPeriod σ' c' + 1) ::ₘ
            (σ'.fullCycleType.erase (Function.minimalPeriod σ' c'))) ∨
      (∃ b' : Fin n, γ a = a.succAbove b' ∧ γ.SameCycle a (a.succAbove b') ∧
        ((σ'.SameCycle c' b' ∧
          ∃ r < Function.minimalPeriod σ' c',
            (genPP γ s).fullCycleType =
              (r + 1) ::ₘ (Function.minimalPeriod σ' c' - r) ::ₘ
                (σ'.fullCycleType.erase (Function.minimalPeriod σ' c'))) ∨
         (¬ σ'.SameCycle c' b' ∧
          (genPP γ s).fullCycleType =
            (Function.minimalPeriod σ' c' + Function.minimalPeriod σ' b' + 1) ::ₘ
              ((σ'.fullCycleType.erase (Function.minimalPeriod σ' c')).erase
                (Function.minimalPeriod σ' b'))))) := by
  obtain ⟨s', c', hc', hmid, hgen⟩ := exists_genPP_eq_of_odd hn γ s a
  refine ⟨s', c', hc', hmid, ?_⟩
  set σ' := genPP (deleteElem γ a) s'
  by_cases hfix : γ a = a
  · left
    refine ⟨hfix, ?_⟩
    have hsw : Equiv.swap a a = (1 : Perm (Fin (n + 1))) := Equiv.swap_self a
    rw [hgen, hfix, hsw, one_mul, fullCycleType_extendFixed_mul_swap]
  · right
    obtain ⟨b', hb'⟩ := (finSuccAboveEquiv a).surjective ⟨γ a, hfix⟩
    have hγa : γ a = a.succAbove b' := congrArg Subtype.val hb'.symm
    refine ⟨b', hγa, ⟨1, by simpa using hγa⟩, ?_⟩
    by_cases hsc : σ'.SameCycle c' b'
    · left
      obtain ⟨r, hr, _, hft⟩ := exists_split_fullCycleType_of_sameCycle (a := a) hsc
      exact ⟨hsc, r, hr, by rw [hgen, hγa, hft]⟩
    · right
      exact ⟨hsc, by
        rw [hgen, hγa, fullCycleType_swap_mul_extendFixed_mul_swap_of_not_sameCycle hsc]⟩

/-- Converse extension for Odd `n` → Even `n + 1`: given an `n`-note series `s'` (`n` odd) with
center `c' = s' ⟨n / 2, _⟩`, inserting `a` next to `c'` produces an `(n + 1)`-note series `s`
with `finMirror s a = a.succAbove c'` and
`genPP (insertElem γ' a b) s = Equiv.swap a b * extendFixed a (genPP γ' s') *
Equiv.swap a (a.succAbove c')`. -/
theorem exists_finSeries_genPP_insertElem_of_odd {n : ℕ} (hn : Odd n)
    (γ' : GenTransposition n) (s' : FinSeries n) (a b : Fin (n + 1)) :
    let c' : Fin n := s' ⟨n / 2, by obtain ⟨k, rfl⟩ := hn; omega⟩
    ∃ s : FinSeries (n + 1),
      finMirror s a = a.succAbove c' ∧
      genPP (insertElem γ' a b) s =
        Equiv.swap a b * extendFixed a (genPP γ' s') * Equiv.swap a (a.succAbove c') := by
  intro c'
  obtain ⟨hmir_a, hmir_s⟩ := finMirror_insertAt_of_odd hn s' a
  refine ⟨insertAt ⟨n / 2 + 1, by obtain ⟨k, rfl⟩ := hn; omega⟩ a s', hmir_a, ?_⟩
  rw [genPP_def, insertElem_def, hmir_s, ← mul_assoc, mul_assoc (Equiv.swap a b),
    ← extendFixed_mul, ← genPP_def]

end

end Papers.arxiv_2601_22176
