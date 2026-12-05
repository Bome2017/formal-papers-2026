module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dudenhefner, "Mechanized
   Undecidability of Higher-order beta-Matching (Extended Version)", arXiv:2602.02091,
   https://arxiv.org/abs/2602.02091. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02091.TermCoding

/-!
# Primitive Recursive Encoding of Well-Typed Higher-Order `β`-Matching Instances

This module proves completeness of the bounded annotated worklist type-checker from
`Papers.arxiv_2602_02091.TermCoding` via a Martelli–Montanari unification size bound, thereby
establishing `PrimrecPred RawHOMInstance.WellTyped` and constructing a genuine
`Primcodable HOMInstance` instance.

## Main definitions

* `Papers.arxiv_2602_02091.homInstanceEquivSubtype`: equivalence between `HOMInstance` and the
  well-typed subtype of `RawHOMInstance`.
* `Papers.arxiv_2602_02091.instPrimcodableHOMInstance`: `Primcodable` instance for `HOMInstance`.

## Main results

* `Papers.arxiv_2602_02091.primrecPred_wellTyped`: closed STLC well-typedness is a primitive
  recursive predicate on `RawHOMInstance`.
* `Papers.arxiv_2602_02091.primrec_homInstance_iff`: characterization of primitive recursive maps
  into `HOMInstance` via `encodeTy` and `encodeTerm`.
-/

public section

namespace Papers.arxiv_2602_02091

open Cslib Cslib.LambdaCalculus.LocallyNameless
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open Cslib.LambdaCalculus.LocallyNameless.Stlc
open scoped Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

/-! ### Martelli–Montanari Unification Size Bound for Completeness -/

/-- Simple types with unification variables (used strictly for the size bound). -/
private inductive PType : Type where
  | base : PType
  | var : ℕ → PType
  | arrow : PType → PType → PType
  deriving DecidableEq

private def PType.size : PType → ℕ
  | .base => 1
  | .var _ => 1
  | .arrow a b => 1 + a.size + b.size

private lemma PType.size_pos (t : PType) : 1 ≤ t.size := by
  cases t <;> simp [PType.size]; omega

private def PType.vars : PType → Finset ℕ
  | .base => ∅
  | .var n => {n}
  | .arrow a b => a.vars ∪ b.vars

private def PType.ofSTy : STy → PType
  | .base () => .base
  | .arrow a b => .arrow (PType.ofSTy a) (PType.ofSTy b)

private def PType.eval (θ : ℕ → STy) : PType → STy
  | .base => iota
  | .var n => θ n
  | .arrow a b => a.eval θ ⤳ b.eval θ

private def PType.subst : PType → ℕ → PType → PType
  | .base, _, _ => .base
  | .var y, x, u => if y = x then u else .var y
  | .arrow a b, x, u => .arrow (a.subst x u) (b.subst x u)

private lemma PType.eval_ofSTy (θ : ℕ → STy) (σ : STy) : (PType.ofSTy σ).eval θ = σ := by
  induction σ with
  | base u => cases u; rfl
  | arrow a b iha ihb => simp [PType.ofSTy, PType.eval, iha, ihb]

private lemma PType.size_ofSTy (σ : STy) : (PType.ofSTy σ).size = tySize σ := by
  induction σ with
  | base u => cases u; rfl
  | arrow a b iha ihb => simp [PType.ofSTy, PType.size, iha, ihb]

private lemma PType.vars_ofSTy (σ : STy) : (PType.ofSTy σ).vars = ∅ := by
  induction σ with
  | base u => cases u; rfl
  | arrow a b iha ihb => simp [PType.ofSTy, PType.vars, iha, ihb]

private lemma PType.eval_subst (θ : ℕ → STy) (x : ℕ) (u t : PType) :
    (t.subst x u).eval θ = t.eval (Function.update θ x (u.eval θ)) := by
  induction t with
  | base => rfl
  | var y =>
    by_cases hy : y = x
    · subst hy; simp [PType.subst, PType.eval]
    · simp [PType.subst, PType.eval, hy]
  | arrow a b iha ihb => simp [PType.subst, PType.eval, iha, ihb]

private lemma PType.eval_congr {θ₁ θ₂ : ℕ → STy} {t : PType}
    (h : ∀ y ∈ t.vars, θ₁ y = θ₂ y) : t.eval θ₁ = t.eval θ₂ := by
  induction t with
  | base => rfl
  | var y => exact h y (Finset.mem_singleton_self y)
  | arrow a b iha ihb =>
    simp only [PType.eval]
    rw [iha (fun y hy ↦ h y (Finset.mem_union_left _ hy)),
      ihb (fun y hy ↦ h y (Finset.mem_union_right _ hy))]

private lemma PType.lt_tySize_eval_of_mem_vars (θ : ℕ → STy) {x : ℕ} {t : PType}
    (hx : x ∈ t.vars) (hne : t ≠ .var x) : tySize (θ x) < tySize (t.eval θ) := by
  induction t with
  | base => simp [PType.vars] at hx
  | var y =>
    simp only [PType.vars, Finset.mem_singleton] at hx
    exact absurd (congrArg PType.var hx.symm) hne
  | arrow a b iha ihb =>
    simp only [PType.vars, Finset.mem_union] at hx
    simp only [PType.eval, tySize_arrow]
    rcases hx with ha | hb
    · by_cases hax : a = .var x
      · subst hax; simp only [PType.eval]; have := tySize_pos (b.eval θ); omega
      · have := iha ha hax; have := tySize_pos (b.eval θ); omega
    · by_cases hbx : b = .var x
      · subst hbx; simp only [PType.eval]; have := tySize_pos (a.eval θ); omega
      · have := ihb hb hbx; have := tySize_pos (a.eval θ); omega

private lemma PType.vars_subst_subset (x : ℕ) (u t : PType) :
    (t.subst x u).vars ⊆ t.vars.erase x ∪ u.vars := by
  induction t with
  | base => simp [PType.subst, PType.vars]
  | var y =>
    by_cases hy : y = x
    · subst hy; simp [PType.subst, PType.vars]
    · simp only [PType.subst, hy, ↓reduceIte, PType.vars]
      intro z hz
      rw [Finset.mem_singleton] at hz; subst hz
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hy, Finset.mem_singleton_self _⟩)
  | arrow a b iha ihb =>
    simp only [PType.subst, PType.vars]
    intro z hz
    rw [Finset.mem_union] at hz
    rcases hz with ha | hb
    · have := iha ha
      rw [Finset.mem_union] at this
      rcases this with h1 | h2
      · rw [Finset.mem_erase] at h1
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h1.1, Finset.mem_union_left _ h1.2⟩)
      · exact Finset.mem_union_right _ h2
    · have := ihb hb
      rw [Finset.mem_union] at this
      rcases this with h1 | h2
      · rw [Finset.mem_erase] at h1
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h1.1, Finset.mem_union_right _ h1.2⟩)
      · exact Finset.mem_union_right _ h2

private lemma PType.size_subst_le (x : ℕ) (u t : PType) :
    (t.subst x u).size ≤ t.size * u.size := by
  induction t with
  | base => simp [PType.subst, PType.size, PType.size_pos]
  | var y =>
    by_cases hy : y = x
    · subst hy; simp [PType.subst, PType.size]
    · simp [PType.subst, hy, PType.size, PType.size_pos]
  | arrow a b iha ihb =>
    simp only [PType.subst, PType.size]
    have hu := u.size_pos
    nlinarith

private lemma PType.tySize_eval_le {θ : ℕ → STy} {B : ℕ} (hB : 1 ≤ B)
    (hθ : ∀ y, tySize (θ y) ≤ B) (t : PType) : tySize (t.eval θ) ≤ t.size * B := by
  induction t with
  | base => simp [PType.eval, PType.size, hB]
  | var y => simpa [PType.eval, PType.size] using hθ y
  | arrow a b iha ihb =>
    simp only [PType.eval, tySize_arrow, PType.size]
    nlinarith

private abbrev Eqns := List (PType × PType)

private def eqnsVars : Eqns → Finset ℕ
  | [] => ∅
  | p :: rest => p.1.vars ∪ p.2.vars ∪ eqnsVars rest

private def eqnsWeight : Eqns → ℕ
  | [] => 0
  | p :: rest => p.1.size + p.2.size + eqnsWeight rest

private def Solves (θ : ℕ → STy) (E : Eqns) : Prop :=
  ∀ p ∈ E, p.1.eval θ = p.2.eval θ

private def substEqns (x : ℕ) (u : PType) (E : Eqns) : Eqns :=
  E.map fun p ↦ (p.1.subst x u, p.2.subst x u)

private lemma eqnsVars_subst_subset (x : ℕ) (u : PType) (E : Eqns) :
    eqnsVars (substEqns x u E) ⊆ (eqnsVars E).erase x ∪ u.vars := by
  induction E with
  | nil => simp [substEqns, eqnsVars]
  | cons p rest ih =>
    simp only [substEqns, List.map_cons, eqnsVars]
    intro z hz
    simp only [Finset.mem_union] at hz
    rcases hz with (h1 | h2) | h3
    · have := PType.vars_subst_subset x u p.1 h1
      simp only [Finset.mem_union, Finset.mem_erase] at this ⊢
      rcases this with ⟨hne, hm⟩ | hu
      · exact Or.inl ⟨hne, Or.inl (Or.inl hm)⟩
      · exact Or.inr hu
    · have := PType.vars_subst_subset x u p.2 h2
      simp only [Finset.mem_union, Finset.mem_erase] at this ⊢
      rcases this with ⟨hne, hm⟩ | hu
      · exact Or.inl ⟨hne, Or.inl (Or.inr hm)⟩
      · exact Or.inr hu
    · have := ih h3
      simp only [Finset.mem_union, Finset.mem_erase] at this ⊢
      rcases this with ⟨hne, hm⟩ | hu
      · exact Or.inl ⟨hne, Or.inr hm⟩
      · exact Or.inr hu

private lemma eqnsWeight_subst_le (x : ℕ) (u : PType) (E : Eqns) :
    eqnsWeight (substEqns x u E) ≤ eqnsWeight E * u.size := by
  induction E with
  | nil => simp [substEqns, eqnsWeight]
  | cons p rest ih =>
    simp only [substEqns, List.map_cons, eqnsWeight] at ih ⊢
    have h1 := PType.size_subst_le x u p.1
    have h2 := PType.size_subst_le x u p.2
    nlinarith

/-- Primitive recursive upper bound for Martelli–Montanari unifier type sizes. -/
private def cubeBound (v W : ℕ) : ℕ :=
  v.rec (W + 2) (fun _ ih ↦ ih * ih * ih)

private lemma cubeBound_zero (W : ℕ) : cubeBound 0 W = W + 2 := rfl

private lemma cubeBound_succ (v W : ℕ) :
    cubeBound (v + 1) W = cubeBound v W * cubeBound v W * cubeBound v W := rfl

private lemma one_le_cubeBound (v W : ℕ) : 1 ≤ cubeBound v W := by
  induction v with
  | zero => simp [cubeBound_zero]
  | succ v ih =>
    rw [cubeBound_succ]
    nlinarith

private lemma le_cubeBound (v W : ℕ) : W + 2 ≤ cubeBound v W := by
  induction v with
  | zero => exact le_rfl
  | succ v ih =>
    rw [cubeBound_succ]
    nlinarith

private lemma cubeBound_mono_right {v W₁ W₂ : ℕ} (h : W₁ ≤ W₂) :
    cubeBound v W₁ ≤ cubeBound v W₂ := by
  induction v with
  | zero => simp [cubeBound_zero]; omega
  | succ v ih =>
    rw [cubeBound_succ, cubeBound_succ]
    exact Nat.mul_le_mul (Nat.mul_le_mul ih ih) ih

private lemma cubeBound_sq_le (v W : ℕ) :
    cubeBound v ((W + 1) * (W + 1)) ≤ cubeBound v W * cubeBound v W := by
  induction v with
  | zero =>
    rw [cubeBound_zero, cubeBound_zero]
    nlinarith
  | succ v ih =>
    rw [cubeBound_succ, cubeBound_succ]
    have hmul : cubeBound v ((W + 1) * (W + 1)) * cubeBound v ((W + 1) * (W + 1)) *
        cubeBound v ((W + 1) * (W + 1)) ≤
        (cubeBound v W * cubeBound v W) * (cubeBound v W * cubeBound v W) *
          (cubeBound v W * cubeBound v W) :=
      Nat.mul_le_mul (Nat.mul_le_mul ih ih) ih
    have hre : (cubeBound v W * cubeBound v W) * (cubeBound v W * cubeBound v W) *
        (cubeBound v W * cubeBound v W) =
        (cubeBound v W * cubeBound v W * cubeBound v W) *
          (cubeBound v W * cubeBound v W * cubeBound v W) := by
      simp only [Nat.mul_assoc]
    exact hre ▸ hmul

private lemma cubeBound_step_le (v W : ℕ) :
    (W + 1) * cubeBound v ((W + 1) * (W + 1)) ≤ cubeBound (v + 1) W := by
  rw [cubeBound_succ]
  have h1 : W + 1 ≤ cubeBound v W := Nat.le_trans (by omega) (le_cubeBound v W)
  have h2 := cubeBound_sq_le v W
  calc (W + 1) * cubeBound v ((W + 1) * (W + 1))
      ≤ cubeBound v W * (cubeBound v W * cubeBound v W) := Nat.mul_le_mul h1 h2
    _ = cubeBound v W * cubeBound v W * cubeBound v W := (Nat.mul_assoc _ _ _).symm

private lemma primrec_cubeBound : Primrec₂ cubeBound := by
  have hih : Primrec (fun p : (ℕ × ℕ) × ℕ × ℕ ↦ p.2.2) := Primrec.snd.comp .snd
  exact Primrec.to₂ (Primrec.nat_rec' (α := ℕ × ℕ) .fst
    (Primrec.nat_add.comp .snd (.const 2))
    (Primrec.to₂ (Primrec.nat_mul.comp (Primrec.nat_mul.comp hih hih) hih)))

/-- Every solvable system of type equations admits a solution bounded by `cubeBound v w`. -/
private lemma exists_bounded_solution (v : ℕ) :
    ∀ (w : ℕ) (E : Eqns),
      (eqnsVars E).card ≤ v →
      eqnsWeight E ≤ w →
      (∃ θ₀, Solves θ₀ E) →
      ∃ θ, Solves θ E ∧ ∀ y, tySize (θ y) ≤ cubeBound v w := by
  induction v with
  | zero =>
    intro w
    induction w using Nat.strongRecOn with
    | ind w ihw =>
      intro E hcard hwt ⟨θ₀, hsol⟩
      cases E with
      | nil =>
        refine ⟨fun _ ↦ iota, (fun _ h ↦ by cases h), fun _ ↦ ?_⟩
        simpa using one_le_cubeBound 0 w
      | cons p rest =>
        rcases p with ⟨s, t⟩
        have hst : s.eval θ₀ = t.eval θ₀ := hsol (s, t) List.mem_cons_self
        have hrest : Solves θ₀ rest := fun q hq ↦ hsol q (List.mem_cons_of_mem _ hq)
        have hvars_empty : eqnsVars ((s, t) :: rest) = ∅ :=
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        have hsv : s.vars = ∅ := by
          ext y; simp only [Finset.notMem_empty, iff_false]
          intro hy
          have : y ∈ eqnsVars ((s, t) :: rest) :=
            Finset.mem_union_left _ (Finset.mem_union_left _ hy)
          rw [hvars_empty] at this; exact Finset.notMem_empty _ this
        have htv : t.vars = ∅ := by
          ext y; simp only [Finset.notMem_empty, iff_false]
          intro hy
          have : y ∈ eqnsVars ((s, t) :: rest) :=
            Finset.mem_union_left _ (Finset.mem_union_right _ hy)
          rw [hvars_empty] at this; exact Finset.notMem_empty _ this
        cases s with
        | var x =>
          have : x ∈ (PType.var x).vars := Finset.mem_singleton_self x
          rw [hsv] at this; exact absurd this (Finset.notMem_empty _)
        | base =>
          cases t with
          | var x =>
            have : x ∈ (PType.var x).vars := Finset.mem_singleton_self x
            rw [htv] at this; exact absurd this (Finset.notMem_empty _)
          | base =>
            have hwt' : eqnsWeight rest < w := by
              simp only [eqnsWeight, PType.size] at hwt; omega
            have hcard' : (eqnsVars rest).card ≤ 0 := by
              have hsub : eqnsVars rest ⊆ eqnsVars ((PType.base, PType.base) :: rest) :=
                Finset.subset_union_right
              exact Nat.le_trans (Finset.card_le_card hsub) hcard
            obtain ⟨θ, hs, hb⟩ := ihw (eqnsWeight rest) hwt' rest hcard' le_rfl ⟨θ₀, hrest⟩
            refine ⟨θ, ?_, fun y ↦ Nat.le_trans (hb y) (cubeBound_mono_right (Nat.le_of_lt hwt'))⟩
            intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq
            · rfl
            · exact hs q hq
          | arrow _ _ => cases hst
        | arrow a₁ b₁ =>
          cases t with
          | var x =>
            have : x ∈ (PType.var x).vars := Finset.mem_singleton_self x
            rw [htv] at this; exact absurd this (Finset.notMem_empty _)
          | base => cases hst
          | arrow a₂ b₂ =>
            simp only [PType.eval, Ty.arrow.injEq] at hst
            let E' : Eqns := (a₁, a₂) :: (b₁, b₂) :: rest
            have hwt' : eqnsWeight E' < w := by
              simp only [E', eqnsWeight, PType.size] at hwt ⊢; omega
            have hcard' : (eqnsVars E').card ≤ 0 := by
              have hsub : eqnsVars E' ⊆ eqnsVars ((.arrow a₁ b₁, .arrow a₂ b₂) :: rest) := by
                intro y hy
                simp only [E', eqnsVars, PType.vars, Finset.mem_union] at hy ⊢
                tauto
              exact Nat.le_trans (Finset.card_le_card hsub) hcard
            have hsol' : Solves θ₀ E' := by
              intro q hq
              simp only [E', List.mem_cons] at hq
              rcases hq with rfl | rfl | hq
              · exact hst.1
              · exact hst.2
              · exact hrest q hq
            obtain ⟨θ, hs, hb⟩ := ihw (eqnsWeight E') hwt' E' hcard' le_rfl ⟨θ₀, hsol'⟩
            refine ⟨θ, ?_, fun y ↦ Nat.le_trans (hb y) (cubeBound_mono_right (Nat.le_of_lt hwt'))⟩
            intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq
            · simp only [PType.eval]
              rw [hs (a₁, a₂) List.mem_cons_self,
                hs (b₁, b₂) (List.mem_cons_of_mem _ List.mem_cons_self)]
            · exact hs q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))
  | succ v ihv =>
    intro w
    induction w using Nat.strongRecOn with
    | ind w ihw =>
      intro E hcard hwt ⟨θ₀, hsol⟩
      cases E with
      | nil =>
        refine ⟨fun _ ↦ iota, (fun _ h ↦ by cases h), fun _ ↦ ?_⟩
        simpa using one_le_cubeBound (v + 1) w
      | cons p rest =>
        rcases p with ⟨s, t⟩
        have hst : s.eval θ₀ = t.eval θ₀ := hsol (s, t) List.mem_cons_self
        have hrest : Solves θ₀ rest := fun q hq ↦ hsol q (List.mem_cons_of_mem _ hq)
        have elimVar : ∀ (x : ℕ) (u : PType),
            (s = .var x ∧ t = u ∨ s = u ∧ t = .var x) → u ≠ .var x →
            ∃ θ, Solves θ ((s, t) :: rest) ∧ ∀ y, tySize (θ y) ≤ cubeBound (v + 1) w := by
          intro x u hcase hne
          have hxu : θ₀ x = u.eval θ₀ := by
            rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hst
            · exact hst.symm
          have hx_not_u : x ∉ u.vars := fun hmem ↦ by
            have hlt := PType.lt_tySize_eval_of_mem_vars θ₀ hmem hne
            rw [hxu] at hlt
            exact Nat.lt_irrefl _ hlt
          let E' := substEqns x u rest
          have hx_mem : x ∈ eqnsVars ((s, t) :: rest) := by
            rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self x))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self x))
          have hsub_vars : eqnsVars E' ⊆ (eqnsVars ((s, t) :: rest)).erase x := by
            intro z hz
            have h1 := eqnsVars_subst_subset x u rest hz
            simp only [Finset.mem_union, Finset.mem_erase] at h1 ⊢
            rcases h1 with ⟨hne', hm⟩ | hu
            · exact ⟨hne', Finset.mem_union_right _ hm⟩
            · refine ⟨fun hzx ↦ hx_not_u (hzx ▸ hu), ?_⟩
              rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hu)
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hu)
          have hcard' : (eqnsVars E').card ≤ v := by
            have h1 := Finset.card_le_card hsub_vars
            rw [Finset.card_erase_of_mem hx_mem] at h1
            omega
          have hu_le : u.size ≤ w := by
            rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              (simp only [eqnsWeight] at hwt; omega)
          have hrest_le : eqnsWeight rest ≤ w := by
            simp only [eqnsWeight] at hwt; omega
          have hwt' : eqnsWeight E' ≤ (w + 1) * (w + 1) := by
            have h1 := eqnsWeight_subst_le x u rest
            have h2 : eqnsWeight rest * u.size ≤ w * w := Nat.mul_le_mul hrest_le hu_le
            nlinarith
          have hsol' : Solves θ₀ E' := by
            intro q hq
            obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hq
            have hupd : Function.update θ₀ x (u.eval θ₀) = θ₀ := by
              funext y; by_cases hy : y = x <;> simp [hy, hxu]
            rw [PType.eval_subst, PType.eval_subst, hupd]
            exact hrest (a, b) hab
          obtain ⟨θ', hs', hb'⟩ := ihv ((w + 1) * (w + 1)) E' hcard' hwt' ⟨θ₀, hsol'⟩
          let θ := Function.update θ' x (u.eval θ')
          refine ⟨θ, ?_, ?_⟩
          · intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq
            · have hu_eq : u.eval θ = u.eval θ' := PType.eval_congr fun y hy ↦ by
                have hyx : y ≠ x := fun h ↦ hx_not_u (h ▸ hy)
                simp [θ, hyx]
              rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp [PType.eval, θ, hu_eq]
              · simp [PType.eval, θ, hu_eq]
            · have h1 := hs' (q.1.subst x u, q.2.subst x u)
                (List.mem_map.mpr ⟨q, hq, rfl⟩)
              simpa [PType.eval_subst, θ] using h1
          · intro y
            by_cases hy : y = x
            · subst hy
              simp only [θ, Function.update_self]
              have hB := one_le_cubeBound v ((w + 1) * (w + 1))
              have hsz := PType.tySize_eval_le hB hb' u
              have hu1 : u.size ≤ w + 1 := by omega
              calc tySize (u.eval θ')
                  ≤ u.size * cubeBound v ((w + 1) * (w + 1)) := hsz
                _ ≤ (w + 1) * cubeBound v ((w + 1) * (w + 1)) := Nat.mul_le_mul_right _ hu1
                _ ≤ cubeBound (v + 1) w := cubeBound_step_le v w
            · simp only [θ, Function.update_of_ne hy]
              have h1 := hb' y
              have h2 : cubeBound v ((w + 1) * (w + 1)) ≤
                  (w + 1) * cubeBound v ((w + 1) * (w + 1)) :=
                Nat.le_mul_of_pos_left _ (Nat.succ_pos w)
              exact Nat.le_trans h1 (Nat.le_trans h2 (cubeBound_step_le v w))
        by_cases heq : s = t
        · subst heq
          have hwt' : eqnsWeight rest < w := by
            simp only [eqnsWeight] at hwt; have := s.size_pos; omega
          have hcard' : (eqnsVars rest).card ≤ v + 1 :=
            Nat.le_trans (Finset.card_le_card Finset.subset_union_right) hcard
          obtain ⟨θ, hs, hb⟩ := ihw (eqnsWeight rest) hwt' rest hcard' le_rfl ⟨θ₀, hrest⟩
          refine ⟨θ, ?_, fun y ↦ Nat.le_trans (hb y) (cubeBound_mono_right (Nat.le_of_lt hwt'))⟩
          intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · rfl
          · exact hs q hq
        · cases s with
          | var x => exact elimVar x t (Or.inl ⟨rfl, rfl⟩) (fun h ↦ heq h.symm)
          | base =>
            cases t with
            | var x => exact elimVar x .base (Or.inr ⟨rfl, rfl⟩) (by simp)
            | base => exact absurd rfl heq
            | arrow _ _ => cases hst
          | arrow a₁ b₁ =>
            cases t with
            | var x => exact elimVar x (.arrow a₁ b₁) (Or.inr ⟨rfl, rfl⟩) (by simp)
            | base => cases hst
            | arrow a₂ b₂ =>
              simp only [PType.eval, Ty.arrow.injEq] at hst
              let E' : Eqns := (a₁, a₂) :: (b₁, b₂) :: rest
              have hwt' : eqnsWeight E' < w := by
                simp only [E', eqnsWeight, PType.size] at hwt ⊢; omega
              have hcard' : (eqnsVars E').card ≤ v + 1 := by
                have hsub : eqnsVars E' ⊆ eqnsVars ((.arrow a₁ b₁, .arrow a₂ b₂) :: rest) := by
                  intro y hy
                  simp only [E', eqnsVars, PType.vars, Finset.mem_union] at hy ⊢
                  tauto
                exact Nat.le_trans (Finset.card_le_card hsub) hcard
              have hsol' : Solves θ₀ E' := by
                intro q hq
                simp only [E', List.mem_cons] at hq
                rcases hq with rfl | rfl | hq
                · exact hst.1
                · exact hst.2
                · exact hrest q hq
              obtain ⟨θ, hs, hb⟩ := ihw (eqnsWeight E') hwt' E' hcard' le_rfl ⟨θ₀, hsol'⟩
              refine ⟨θ, ?_, fun y ↦
                Nat.le_trans (hb y) (cubeBound_mono_right (Nat.le_of_lt hwt'))⟩
              intro q hq
              simp only [List.mem_cons] at hq
              rcases hq with rfl | hq
              · simp only [PType.eval]
                rw [hs (a₁, a₂) List.mem_cons_self,
                  hs (b₁, b₂) (List.mem_cons_of_mem _ List.mem_cons_self)]
              · exact hs q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))

/-! ### Constraint Generation from a Typing Derivation -/

/-- From any typing derivation `Γ ⊢ M : τ`, generate a system of type equations `E` of bounded
weight and variable count whose solutions yield valid application-type annotations for
`checkStep`. -/
private lemma hasType_exists_eqns (n : ℕ) :
    ∀ (Γ : Ctx) (M : LTerm) (τ : STy) (next vt : ℕ)
      (ΓV : List (ℕ × ℕ)) (θ₀ : ℕ → STy),
      termSize M ≤ n →
      Γ✓ →
      HasType Γ M τ →
      ΓV.map (fun p ↦ (p.1, θ₀ p.2)) = Γ.map (fun p ↦ (p.1, p.2)) →
      θ₀ vt = τ →
      vt < next →
      (∀ p ∈ ΓV, p.2 < next) →
      ∃ (E : Eqns) (appVars : List ℕ) (next' : ℕ) (θ₁ : ℕ → STy),
        (∀ y < next, θ₁ y = θ₀ y) ∧
        next ≤ next' ∧
        next' ≤ next + 2 * termSize M ∧
        appVars.length ≤ termSize M ∧
        (∀ v ∈ appVars, v < next') ∧
        (∀ y ∈ eqnsVars E, y < next') ∧
        eqnsWeight E ≤ 4 * termSize M ∧
        Solves θ₁ E ∧
        ∀ (θ : ℕ → STy), Solves θ E →
          ∀ (rest : List (CodeCtx × ℕ × ℕ)) (annTail : List ℕ),
            checkStep^[termSize M]
              (some ((ΓV.map (fun p ↦ (p.1, encodeTy (θ p.2))),
                      encodeTerm M,
                      encodeTy (θ vt)) :: rest,
                     appVars.map (fun v ↦ encodeTy (θ v)) ++ annTail)) =
            some (rest, annTail) := by
  induction n with
  | zero =>
    intro Γ M _ _ _ _ _ hle
    have := termSize_pos M; omega
  | succ n ih =>
    intro Γ M τ next vt ΓV θ₀ hle hwf hty hΓV hvt hvt_lt hΓV_lt
    cases M with
    | bvar k => cases hty
    | fvar x =>
      have hmem : ⟨x, τ⟩ ∈ Γ := by cases hty with | var _ hm => exact hm
      have hmem_map : (x, τ) ∈ Γ.map (fun p ↦ (p.1, p.2)) :=
        List.mem_map.mpr ⟨⟨x, τ⟩, hmem, rfl⟩
      rw [← hΓV] at hmem_map
      obtain ⟨⟨y, vx⟩, hvx_mem, hxy⟩ := List.mem_map.mp hmem_map
      simp only [Prod.mk.injEq] at hxy
      rcases hxy with ⟨hyx, hθvx⟩
      subst hyx
      refine ⟨[(.var vt, .var vx)], [], next, θ₀, fun _ _ ↦ rfl, le_rfl,
        by simp, by simp, (fun _ h ↦ by cases h), ?_, ?_, ?_, ?_⟩
      · intro z hz
        simp only [eqnsVars, PType.vars, Finset.union_empty, Finset.mem_union,
          Finset.mem_singleton] at hz
        rcases hz with h1 | h2
        · exact h1 ▸ hvt_lt
        · exact h2 ▸ hΓV_lt (y, vx) hvx_mem
      · simp [eqnsWeight, PType.size]
      · intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        simp [PType.eval, hvt, hθvx]
      · intro θ hsol rest annTail
        have hEq : θ vt = θ vx := hsol (.var vt, .var vx) List.mem_cons_self
        simp only [termSize_fvar, Function.iterate_one, List.map_nil, List.nil_append]
        rw [checkStep_fvar]
        have hany : (ΓV.map (fun p ↦ (p.1, encodeTy (θ p.2)))).any
            (fun p ↦ p.1 == y && p.2 == encodeTy (θ vt)) = true := by
          rw [List.any_eq_true]
          refine ⟨(y, encodeTy (θ vx)), List.mem_map.mpr ⟨(y, vx), hvx_mem, rfl⟩, ?_⟩
          simp [hEq]
        simp [hany]
    | abs body =>
      obtain ⟨σ₁, σ₂, rfl, _, _⟩ := hty.abs_arrow_inv
      let x := freshCodeVar (encodeCtx Γ) (encodeTerm body)
      have hxΓ : x ∉ Γ.dom := by
        intro hmem
        simp only [Context.dom, List.mem_toFinset, List.mem_keys] at hmem
        obtain ⟨t, ht⟩ := hmem
        exact Nat.lt_irrefl x (lt_freshCodeVar_ctx (mem_encodeCtx_iff.mpr ht))
      have hbodyTy : HasType (⟨x, σ₁⟩ :: Γ) (body ^ fvar x) σ₂ := hty.abs_open_fresh hxΓ
      have hwf' : (⟨x, σ₁⟩ :: Γ)✓ := hbodyTy.wf
      let v₁ := next
      let v₂ := next + 1
      let θ₀' : ℕ → STy := Function.update (Function.update θ₀ v₁ σ₁) v₂ σ₂
      have hθ₀'_lt : ∀ y < next, θ₀' y = θ₀ y := fun y hy ↦ by
        simp only [θ₀', v₁, v₂]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have hΓV' : ((x, v₁) :: ΓV).map (fun p ↦ (p.1, θ₀' p.2)) =
          (⟨x, σ₁⟩ :: Γ).map (fun p ↦ (p.1, p.2)) := by
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and]
        refine ⟨by simp [θ₀', v₁, v₂, Function.update_of_ne], ?_⟩
        rw [← hΓV]
        exact List.map_congr_left fun p hp ↦ by
          simp only [Prod.mk.injEq, true_and]
          exact hθ₀'_lt p.2 (hΓV_lt p hp)
      have hsz : termSize (body ^ fvar x) = termSize body := termSize_openRec 0 x body
      obtain ⟨E', appVars, next', θ₁, hθ₁_eq, hnext_le, hnext_ub, happ_len, happ_lt, hE'_vars,
          hE'_wt, hsol', hrun'⟩ :=
        ih (⟨x, σ₁⟩ :: Γ) (body ^ fvar x) σ₂ (next + 2) v₂ ((x, v₁) :: ΓV) θ₀'
          (by simp only [termSize_abs] at hle; omega) hwf' hbodyTy hΓV'
          (by simp [θ₀', v₂]) (by omega)
          (fun p hp ↦ by
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · omega
            · exact Nat.lt_trans (hΓV_lt p hp) (by omega))
      refine ⟨(.var vt, .arrow (.var v₁) (.var v₂)) :: E', appVars, next', θ₁,
        fun y hy ↦ (hθ₁_eq y (by omega)).trans (hθ₀'_lt y hy),
        by omega,
        by simp only [termSize_abs, hsz] at hnext_ub ⊢; omega,
        by simp only [termSize_abs, hsz] at happ_len ⊢; omega,
        happ_lt, ?_, ?_, ?_, ?_⟩
      · intro z hz
        simp only [eqnsVars, PType.vars, Finset.mem_union, Finset.mem_singleton] at hz
        rcases hz with (rfl | rfl | rfl) | hz'
        · omega
        · omega
        · omega
        · exact hE'_vars z hz'
      · simp only [eqnsWeight, PType.size, termSize_abs, hsz] at hE'_wt ⊢; omega
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · simp only [PType.eval]
          rw [hθ₁_eq vt (by omega), hθ₀'_lt vt hvt_lt, hvt,
            hθ₁_eq v₁ (by omega), hθ₁_eq v₂ (by omega)]
          simp [θ₀', v₁, v₂, Function.update_of_ne]
        · exact hsol' q hq
      · intro θ hsol rest annTail
        have hEq : θ vt = θ v₁ ⤳ θ v₂ :=
          hsol (.var vt, .arrow (.var v₁) (.var v₂)) List.mem_cons_self
        have hsolE' : Solves θ E' := fun q hq ↦ hsol q (List.mem_cons_of_mem _ hq)
        have hfresh_eq :
            freshCodeVar (ΓV.map fun p ↦ (p.1, encodeTy (θ p.2))) (encodeTerm body) = x := by
          apply freshCodeVar_eq_of_map_fst
          have h1 : (ΓV.map fun p ↦ p.1) = (Γ.map fun p ↦ p.1) := by
            have hc := congrArg (List.map Prod.fst) hΓV
            simpa [List.map_map, Function.comp_def] using hc
          rw [encodeCtx_map_fst]
          simpa [List.map_map, Function.comp_def] using h1
        have hstep1 :
            checkStep (some ((ΓV.map (fun p ↦ (p.1, encodeTy (θ p.2))),
              encodeTerm body.abs, encodeTy (θ vt)) :: rest,
              appVars.map (fun v ↦ encodeTy (θ v)) ++ annTail)) =
            some ((((x, v₁) :: ΓV).map (fun p ↦ (p.1, encodeTy (θ p.2))),
              encodeTerm (body ^ fvar x), encodeTy (θ v₂)) :: rest,
              appVars.map (fun v ↦ encodeTy (θ v)) ++ annTail) := by
          rw [hEq, checkStep_abs, hfresh_eq]; rfl
        have hsz' : termSize body.abs = termSize (body ^ fvar x) + 1 := by
          simp [hsz]
        rw [hsz', Function.iterate_succ_apply, hstep1]
        exact hrun' θ hsolE' rest annTail
    | app l r =>
      cases hty with
      | app hl hr =>
        rename_i σ
        let vArg := next
        let vFun := next + 1
        let θ₀' : ℕ → STy := Function.update (Function.update θ₀ vArg σ) vFun (σ ⤳ τ)
        have hθ₀'_lt : ∀ y < next, θ₀' y = θ₀ y := fun y hy ↦ by
          simp only [θ₀', vArg, vFun]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        have hΓV' : ΓV.map (fun p ↦ (p.1, θ₀' p.2)) = Γ.map (fun p ↦ (p.1, p.2)) := by
          rw [← hΓV]
          exact List.map_congr_left fun p hp ↦ by
            simp only [Prod.mk.injEq, true_and]
            exact hθ₀'_lt p.2 (hΓV_lt p hp)
        have hle_l : termSize l ≤ n := by
          simp only [termSize_app] at hle; have := termSize_pos r; omega
        have hle_r : termSize r ≤ n := by
          simp only [termSize_app] at hle; have := termSize_pos l; omega
        obtain ⟨E₁, app₁, next₁, θ₁, hθ₁_eq, hnext₁_ge, hnext₁_ub, happ₁_len, happ₁_lt,
            hE₁_vars, hE₁_wt, hsol₁, hrun₁⟩ :=
          ih Γ l (σ ⤳ τ) (next + 2) vFun ΓV θ₀' hle_l hwf hl hΓV'
            (by simp [θ₀', vFun]) (by omega)
            (fun p hp ↦ Nat.lt_trans (hΓV_lt p hp) (by omega))
        have hΓV₁ : ΓV.map (fun p ↦ (p.1, θ₁ p.2)) = Γ.map (fun p ↦ (p.1, p.2)) := by
          rw [← hΓV']
          exact List.map_congr_left fun p hp ↦ by
            simp only [Prod.mk.injEq, true_and]
            exact hθ₁_eq p.2 (Nat.lt_trans (hΓV_lt p hp) (by omega))
        have hvArg_eq : θ₁ vArg = σ := by
          rw [hθ₁_eq vArg (by omega)]
          simp [θ₀', vArg, vFun, Function.update_of_ne]
        obtain ⟨E₂, app₂, next₂, θ₂, hθ₂_eq, hnext₂_ge, hnext₂_ub, happ₂_len, happ₂_lt,
            hE₂_vars, hE₂_wt, hsol₂, hrun₂⟩ :=
          ih Γ r σ next₁ vArg ΓV θ₁ hle_r hwf hr hΓV₁ hvArg_eq (by omega)
            (fun p hp ↦ Nat.lt_of_lt_of_le (hΓV_lt p hp) (by omega))
        refine ⟨(.var vFun, .arrow (.var vArg) (.var vt)) :: (E₁ ++ E₂),
          vArg :: (app₁ ++ app₂), next₂, θ₂,
          fun y hy ↦ (hθ₂_eq y (by omega)).trans ((hθ₁_eq y (by omega)).trans (hθ₀'_lt y hy)),
          by omega,
          by simp only [termSize_app]; omega,
          by simp only [List.length_cons, List.length_append, termSize_app]; omega,
          ?_, ?_, ?_, ?_, ?_⟩
        · intro v hv
          simp only [List.mem_cons, List.mem_append] at hv
          rcases hv with rfl | h1 | h2
          · omega
          · exact Nat.lt_of_lt_of_le (happ₁_lt v h1) hnext₂_ge
          · exact happ₂_lt v h2
        · intro z hz
          have hvars_app : ∀ A B : Eqns, eqnsVars (A ++ B) = eqnsVars A ∪ eqnsVars B := by
            intro A B
            induction A with
            | nil => simp [eqnsVars]
            | cons p ps ihA => simp [eqnsVars, ihA, Finset.union_assoc]
          simp only [eqnsVars, PType.vars, hvars_app, Finset.mem_union,
            Finset.mem_singleton] at hz
          rcases hz with (rfl | rfl | rfl) | h1 | h2
          · omega
          · omega
          · omega
          · exact Nat.lt_of_lt_of_le (hE₁_vars z h1) hnext₂_ge
          · exact hE₂_vars z h2
        · have hwt_app : ∀ A B : Eqns, eqnsWeight (A ++ B) = eqnsWeight A + eqnsWeight B := by
            intro A B
            induction A with
            | nil => simp [eqnsWeight]
            | cons p ps ihA => simp [eqnsWeight, ihA]; omega
          simp only [eqnsWeight, PType.size, hwt_app, termSize_app]; omega
        · intro q hq
          simp only [List.mem_cons, List.mem_append] at hq
          rcases hq with rfl | h1 | h2
          · simp only [PType.eval]
            rw [hθ₂_eq vFun (by omega), hθ₁_eq vFun (by omega),
              hθ₂_eq vArg (by omega), hθ₁_eq vArg (by omega),
              hθ₂_eq vt (by omega), hθ₁_eq vt (by omega), hθ₀'_lt vt hvt_lt, hvt]
            simp [θ₀', vArg, vFun, Function.update_of_ne]
          · have h1' := hsol₁ q h1
            have hq1 : ∀ y ∈ q.1.vars, θ₂ y = θ₁ y := fun y hy ↦
              hθ₂_eq y (hE₁_vars y (by
                clear h1' hsol₁ hrun₁ hE₁_vars hE₁_wt
                induction E₁ with
                | nil => cases h1
                | cons e es ihe =>
                  simp only [List.mem_cons] at h1
                  simp only [eqnsVars, Finset.mem_union]
                  rcases h1 with rfl | h1
                  · exact Or.inl (Or.inl hy)
                  · exact Or.inr (ihe h1)))
            have hq2 : ∀ y ∈ q.2.vars, θ₂ y = θ₁ y := fun y hy ↦
              hθ₂_eq y (hE₁_vars y (by
                clear h1' hsol₁ hrun₁ hE₁_vars hE₁_wt
                induction E₁ with
                | nil => cases h1
                | cons e es ihe =>
                  simp only [List.mem_cons] at h1
                  simp only [eqnsVars, Finset.mem_union]
                  rcases h1 with rfl | h1
                  · exact Or.inl (Or.inr hy)
                  · exact Or.inr (ihe h1)))
            rw [PType.eval_congr hq1, PType.eval_congr hq2]
            exact h1'
          · exact hsol₂ q h2
        · intro θ hsol rest annTail
          have hEq : θ vFun = θ vArg ⤳ θ vt :=
            hsol (.var vFun, .arrow (.var vArg) (.var vt)) List.mem_cons_self
          have hsolE₁ : Solves θ E₁ := fun q hq ↦
            hsol q (List.mem_cons_of_mem _ (List.mem_append_left _ hq))
          have hsolE₂ : Solves θ E₂ := fun q hq ↦
            hsol q (List.mem_cons_of_mem _ (List.mem_append_right _ hq))
          have hsz' : termSize (.app l r) = termSize r + termSize l + 1 := by
            simp only [termSize_app]; omega
          rw [hsz', Function.iterate_succ_apply]
          simp only [List.map_cons, List.cons_append]
          rw [checkStep_app, ← hEq, Function.iterate_add_apply, List.map_append, List.append_assoc]
          rw [hrun₁ θ hsolE₁
            ((ΓV.map fun p ↦ (p.1, encodeTy (θ p.2)), encodeTerm r, encodeTy (θ vArg)) :: rest)
            (app₂.map (fun v ↦ encodeTy (θ v)) ++ annTail)]
          exact hrun₂ θ hsolE₂ rest annTail

/-! ### Encoding Bounds and `PrimrecPred RawHOMInstance.WellTyped` -/

/-- Upper bound on `encodeTy σ` as a function of `tySize σ`. -/
private def encodeTyBound : ℕ → ℕ
  | 0 => 0
  | n + 1 => (encodeTyBound n + 1) * (encodeTyBound n + 1)

private lemma encodeTy_le_encodeTyBound {σ : STy} {n : ℕ} (h : tySize σ ≤ n) :
    encodeTy σ ≤ encodeTyBound n := by
  induction σ generalizing n with
  | base u => cases u; simp
  | arrow a b iha ihb =>
    cases n with
    | zero => simp at h
    | succ k =>
      simp only [tySize_arrow] at h
      have ha : encodeTy a ≤ encodeTyBound k := iha (by have := tySize_pos b; omega)
      have hb : encodeTy b ≤ encodeTyBound k := ihb (by have := tySize_pos a; omega)
      simp only [encodeTy_arrow, encodeTyBound]
      exact Nat.succ_le_of_lt (nat_pair_lt_sq_succ ha hb)

private lemma primrec_encodeTyBound : Primrec encodeTyBound := by
  have hih : Primrec (fun p : ℕ × ℕ × ℕ ↦ p.2.2 + 1) :=
    Primrec.succ.comp (Primrec.snd.comp .snd)
  have hrec := Primrec.nat_rec' (α := ℕ) .id (.const 0)
    (Primrec.to₂ (Primrec.nat_mul.comp hih hih))
  exact hrec.of_eq fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih => simpa [encodeTyBound] using congrArg (fun x ↦ (x + 1) * (x + 1)) ih

/-- Upper bound on `Encodable.encode (l : List ℕ)` as a function of `l.length` and element bound. -/
private def encodeListBound (len bound : ℕ) : ℕ :=
  len.rec 0 (fun _ ih ↦ (bound + ih + 1) * (bound + ih + 1))

private lemma encodeListBound_mono_left {l₁ l₂ B : ℕ} (h : l₁ ≤ l₂) :
    encodeListBound l₁ B ≤ encodeListBound l₂ B := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    change encodeListBound _ B ≤
      (B + encodeListBound _ B + 1) * (B + encodeListBound _ B + 1)
    nlinarith

private lemma encode_list_le_encodeListBound {l : List ℕ} {B : ℕ}
    (hl : ∀ x ∈ l, x ≤ B) :
    Encodable.encode l ≤ encodeListBound l.length B := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    have ha : a ≤ B := hl a List.mem_cons_self
    have hrest : Encodable.encode rest ≤ encodeListBound rest.length B :=
      ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
    change Nat.pair a (Encodable.encode rest) + 1 ≤
      (B + encodeListBound rest.length B + 1) * (B + encodeListBound rest.length B + 1)
    have h1 : a ≤ B + encodeListBound rest.length B := Nat.le_add_right_of_le ha
    have h2 : Encodable.encode rest ≤ B + encodeListBound rest.length B :=
      Nat.le_add_left_of_le hrest
    exact Nat.succ_le_of_lt (nat_pair_lt_sq_succ h1 h2)

private lemma primrec_encodeListBound : Primrec₂ encodeListBound := by
  have hsum : Primrec (fun p : (ℕ × ℕ) × ℕ × ℕ ↦ p.1.2 + p.2.2 + 1) :=
    Primrec.succ.comp (Primrec.nat_add.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd))
  exact Primrec.to₂ (Primrec.nat_rec' (α := ℕ × ℕ) .fst (.const 0)
    (Primrec.to₂ (Primrec.nat_mul.comp hsum hsum)))

/-- Total primitive recursive upper bound on the encoded annotation list for `(mCode, tCode)`. -/
private def annCodeBound (mCode tCode : ℕ) : ℕ :=
  let s := termSizeCode mCode
  let ts := tySizeCode tCode
  let tyB := cubeBound (1 + 2 * s) (4 * s + ts + 1)
  encodeListBound s (encodeTyBound tyB)

private lemma primrec_annCodeBound : Primrec₂ annCodeBound := by
  have hs : Primrec (fun p : ℕ × ℕ ↦ termSizeCode p.1) := primrec_termSizeCode.comp .fst
  have hts : Primrec (fun p : ℕ × ℕ ↦ tySizeCode p.2) := primrec_tySizeCode.comp .snd
  have hv : Primrec (fun p : ℕ × ℕ ↦ 1 + 2 * termSizeCode p.1) :=
    Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp (.const 2) hs)
  have hw : Primrec (fun p : ℕ × ℕ ↦ 4 * termSizeCode p.1 + tySizeCode p.2 + 1) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) hs) hts) (.const 1)
  exact primrec_encodeListBound.comp hs
    (primrec_encodeTyBound.comp (primrec_cubeBound.comp hv hw))

/-- Primitive recursive decider for closed STLC typability on `(mCode, tCode)`. -/
def checkClosedTypable (mCode tCode : ℕ) : Bool :=
  let s : ℕ := termSizeCode mCode
  let ts : ℕ := tySizeCode tCode
  let tyB : ℕ := Nat.rec (4 * s + ts + 1 + 2) (fun _ ih ↦ ih * ih * ih) (1 + 2 * s)
  let eB : ℕ := Nat.rec 0 (fun _ ih ↦ (ih + 1) * (ih + 1)) tyB
  let bound : ℕ := Nat.rec 0 (fun _ ih ↦ (eB + ih + 1) * (eB + ih + 1)) s
  (List.range (bound + 1)).any fun c ↦
    match Encodable.decode (α := List ℕ) c with
    | some ann => checkExec mCode tCode ann
    | none => false

private lemma checkClosedTypable_eq (mCode tCode : ℕ) :
    checkClosedTypable mCode tCode =
      (List.range (annCodeBound mCode tCode + 1)).any fun c ↦
        match Encodable.decode (α := List ℕ) c with
        | some ann => checkExec mCode tCode ann
        | none => false := by
  have htyB : ∀ n : ℕ, Nat.rec 0 (fun _ ih ↦ (ih + 1) * (ih + 1)) n = encodeTyBound n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => simpa [encodeTyBound] using congrArg (fun x ↦ (x + 1) * (x + 1)) ih
  simp only [checkClosedTypable, annCodeBound, cubeBound, encodeListBound, htyB]

private lemma primrec_checkClosedTypable : Primrec₂ checkClosedTypable := by
  have hrange : Primrec (fun p : ℕ × ℕ ↦ List.range (annCodeBound p.1 p.2 + 1)) :=
    Primrec.list_range.comp (Primrec.succ.comp primrec_annCodeBound)
  have hpred : Primrec₂ (fun (p : ℕ × ℕ) (c : ℕ) ↦
      match Encodable.decode (α := List ℕ) c with
      | some ann => checkExec p.1 p.2 ann
      | none => false) := by
    have hopt := Primrec.option_casesOn (α := (ℕ × ℕ) × ℕ) (Primrec.decode.comp .snd)
      (.const false)
      (Primrec.to₂ (primrec_checkExec.comp (Primrec.pair (Primrec.fst.comp .fst) .snd)))
    exact (Primrec.to₂ hopt).of_eq fun p c ↦ by
      cases Encodable.decode (α := List ℕ) c <;> rfl
  exact (Primrec.list_any hrange hpred).of_eq fun p ↦ (checkClosedTypable_eq p.1 p.2).symm

theorem checkClosedTypable_iff (M : LTerm) (τ : STy) :
    checkClosedTypable (encodeTerm M) (encodeTy τ) = true ↔ HasType [] M τ := by
  rw [checkClosedTypable_eq]
  constructor
  · intro h
    rw [List.any_eq_true] at h
    obtain ⟨c, _, hc⟩ := h
    cases hdec : Encodable.decode (α := List ℕ) c with
    | none => rw [hdec] at hc; cases hc
    | some ann =>
      rw [hdec] at hc
      exact hasType_of_checkExec hc
  · intro hty
    obtain ⟨E, appVars, next', θ₁, hθ₁_eq, _, hnext_ub, happ_len, _, hE_vars, hE_wt,
        hsol₁, hrun⟩ :=
      hasType_exists_eqns (termSize M) [] M τ 1 0 [] (fun _ ↦ τ) le_rfl List.nodupKeys_nil hty
        rfl rfl (by omega) (fun _ h ↦ by cases h)
    let E_all : Eqns := (PType.ofSTy τ, .var 0) :: E
    have hvars_sub : eqnsVars E_all ⊆ Finset.range next' := by
      intro y hy
      simp only [E_all, eqnsVars, PType.vars_ofSTy, PType.vars, Finset.empty_union,
        Finset.mem_union, Finset.mem_singleton, Finset.mem_range] at hy ⊢
      rcases hy with rfl | hy
      · omega
      · exact hE_vars y hy
    have hcard : (eqnsVars E_all).card ≤ 1 + 2 * termSize M := by
      have h1 := Finset.card_le_card hvars_sub
      rw [Finset.card_range] at h1
      omega
    have hwt : eqnsWeight E_all ≤ 4 * termSize M + tySize τ + 1 := by
      simp only [E_all, eqnsWeight, PType.size_ofSTy, PType.size]
      omega
    have hsol_all : Solves θ₁ E_all := by
      intro q hq
      simp only [E_all, List.mem_cons] at hq
      rcases hq with rfl | hq
      · simp only [PType.eval, PType.eval_ofSTy]
        exact (hθ₁_eq 0 (by omega)).symm
      · exact hsol₁ q hq
    obtain ⟨θ, hsolθ, hboundθ⟩ :=
      exists_bounded_solution (1 + 2 * termSize M) (4 * termSize M + tySize τ + 1)
        E_all hcard hwt ⟨θ₁, hsol_all⟩
    have hθ0 : θ 0 = τ := by
      have h0 := hsolθ (PType.ofSTy τ, .var 0) List.mem_cons_self
      simpa [PType.eval, PType.eval_ofSTy] using h0.symm
    have hsolE : Solves θ E := fun q hq ↦ hsolθ q (List.mem_cons_of_mem _ hq)
    let ann : List ℕ := appVars.map fun v ↦ encodeTy (θ v)
    have hexec : checkExec (encodeTerm M) (encodeTy τ) ann = true := by
      rw [checkExec_eq_decide, decide_eq_true_eq, termSizeCode_encodeTerm, ← hθ0]
      simpa [ann] using hrun θ hsolE [] []
    have hann_le : Encodable.encode ann ≤ annCodeBound (encodeTerm M) (encodeTy τ) := by
      have hmem : ∀ x ∈ ann,
          x ≤ encodeTyBound (cubeBound (1 + 2 * termSize M) (4 * termSize M + tySize τ + 1)) := by
        intro x hx
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
        exact encodeTy_le_encodeTyBound (hboundθ v)
      have hlen : ann.length ≤ termSize M := by simpa [ann] using happ_len
      have h1 := encode_list_le_encodeListBound hmem
      have h2 := encodeListBound_mono_left
        (B := encodeTyBound (cubeBound (1 + 2 * termSize M) (4 * termSize M + tySize τ + 1))) hlen
      simpa only [annCodeBound, termSizeCode_encodeTerm, tySizeCode_encodeTy] using
        Nat.le_trans h1 h2
    rw [List.any_eq_true]
    refine ⟨Encodable.encode ann, List.mem_range.mpr (Nat.lt_succ_of_le hann_le), ?_⟩
    simp [hexec]

/-- Closed STLC well-typedness of a `RawHOMInstance` is a primitive recursive predicate. -/
theorem primrecPred_wellTyped : PrimrecPred RawHOMInstance.WellTyped := by
  have hdec : Primrec (fun r : RawHOMInstance ↦
      checkClosedTypable (encodeTerm r.F) (Nat.pair (encodeTy r.σ) (encodeTy r.τ) + 1) &&
        checkClosedTypable (encodeTerm r.N) (encodeTy r.τ)) := by
    have hσ : Primrec (fun r : RawHOMInstance ↦ encodeTy r.σ) :=
      (primrec_unpair_left.comp (primrec_unpair_left.comp Primrec.encode)).of_eq fun r ↦ by
        simp [encode_rawHOMInstance]
    have hτ : Primrec (fun r : RawHOMInstance ↦ encodeTy r.τ) :=
      (primrec_unpair_right.comp (primrec_unpair_left.comp Primrec.encode)).of_eq fun r ↦ by
        simp [encode_rawHOMInstance]
    have hF : Primrec (fun r : RawHOMInstance ↦ encodeTerm r.F) :=
      (primrec_unpair_left.comp (primrec_unpair_right.comp Primrec.encode)).of_eq fun r ↦ by
        simp [encode_rawHOMInstance]
    have hN : Primrec (fun r : RawHOMInstance ↦ encodeTerm r.N) :=
      (primrec_unpair_right.comp (primrec_unpair_right.comp Primrec.encode)).of_eq fun r ↦ by
        simp [encode_rawHOMInstance]
    exact Primrec.and.comp
      (primrec_checkClosedTypable.comp hF (Primrec.succ.comp (Primrec₂.natPair.comp hσ hτ)))
      (primrec_checkClosedTypable.comp hN hτ)
  refine (PrimrecPred.of_eq (p := fun r ↦
      (checkClosedTypable (encodeTerm r.F) (Nat.pair (encodeTy r.σ) (encodeTy r.τ) + 1) &&
        checkClosedTypable (encodeTerm r.N) (encodeTy r.τ)) = true) ?_ ?_)
  · exact Primrec.eq.comp hdec (.const true)
  · intro r
    rw [RawHOMInstance.wellTyped_iff, Bool.and_eq_true, ← encodeTy_arrow,
      checkClosedTypable_iff, checkClosedTypable_iff]

/-- Decidability of `RawHOMInstance.WellTyped`. -/
instance instDecidablePredWellTyped : DecidablePred RawHOMInstance.WellTyped := fun r ↦
  decidable_of_iff
    ((checkClosedTypable (encodeTerm r.F) (encodeTy (r.σ ⤳ r.τ)) &&
      checkClosedTypable (encodeTerm r.N) (encodeTy r.τ)) = true)
    (by rw [RawHOMInstance.wellTyped_iff, Bool.and_eq_true,
      checkClosedTypable_iff, checkClosedTypable_iff])

/-! ### `Primcodable HOMInstance` and Primitive Recursion Criterion -/

/-- Equivalence between `HOMInstance` and the well-typed subtype of `RawHOMInstance`. -/
def homInstanceEquivSubtype : HOMInstance ≃ { r : RawHOMInstance // r.WellTyped } where
  toFun inst := ⟨⟨inst.σ, inst.τ, inst.F, inst.N⟩, ⟨inst.hF, inst.hN⟩⟩
  invFun s := ⟨s.1.σ, s.1.τ, s.1.F, s.1.N, s.2.1, s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Primcodable` instance on well-typed higher-order `β`-matching instances `HOMInstance`. -/
instance instPrimcodableHOMInstance : Primcodable HOMInstance :=
  let _ : Primcodable { r : RawHOMInstance // r.WellTyped } :=
    Primcodable.subtype primrecPred_wellTyped
  Primcodable.ofEquiv { r : RawHOMInstance // r.WellTyped } homInstanceEquivSubtype

/-- A function into `HOMInstance` is primitive recursive iff its four encoded components are. -/
theorem primrec_homInstance_iff {α : Type*} [Primcodable α] {f : α → HOMInstance} :
    Primrec f ↔
      Primrec (fun a ↦ encodeTy (f a).σ) ∧
      Primrec (fun a ↦ encodeTy (f a).τ) ∧
      Primrec (fun a ↦ encodeTerm (f a).F) ∧
      Primrec (fun a ↦ encodeTerm (f a).N) := by
  have henc : ∀ a, Encodable.encode (f a) =
      Nat.pair (Nat.pair (encodeTy (f a).σ) (encodeTy (f a).τ))
        (Nat.pair (encodeTerm (f a).F) (encodeTerm (f a).N)) := fun _ ↦ rfl
  constructor
  · intro hf
    have hfe : Primrec (fun a ↦ Encodable.encode (f a)) := Primrec.encode.comp hf
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (primrec_unpair_left.comp (primrec_unpair_left.comp hfe)).of_eq fun a ↦ by
        simp [henc]
    · exact (primrec_unpair_right.comp (primrec_unpair_left.comp hfe)).of_eq fun a ↦ by
        simp [henc]
    · exact (primrec_unpair_left.comp (primrec_unpair_right.comp hfe)).of_eq fun a ↦ by
        simp [henc]
    · exact (primrec_unpair_right.comp (primrec_unpair_right.comp hfe)).of_eq fun a ↦ by
        simp [henc]
  · rintro ⟨hσ, hτ, hF, hN⟩
    rw [← Primrec.encode_iff]
    exact (Primrec₂.natPair.comp (Primrec₂.natPair.comp hσ hτ)
      (Primrec₂.natPair.comp hF hN)).of_eq fun a ↦ (henc a).symm

end Papers.arxiv_2602_02091
