module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangxu Kong, "Linear bounds for
   rich-neighbor edge-colorings", arXiv:2610.21036, https://arxiv.org/abs/2610.21036. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21036.CompleteGraphEvenLeavesBase

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Cyclic Matchings and Near-Perfect / Cross-Shift Matchings for Construction II (`arXiv:2610.21036`)

Formalizes the modified cyclic `1`-factorizations (`P_AC`, `P_BC`) and the near-perfect plus cross
shift matching coloring (`S_C`) for Construction II (`\label{c-even-leaves}`, Section 3.3) of
Jiangxu Kong, "Linear bounds for rich-neighbor edge-colorings" (`arXiv:2610.21036`), under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_21036

/-! ### 1. Cyclic Bipartite 1-Factorization with Replaced Star Edges (`P_AC`, `P_BC`) -/

section CyclicReplacedII

/-- Domain of the cyclic `1`-factorization modification for `P_AC` and `P_BC` in Construction II. -/
inductive EvenCycDom (h : ℕ) : Type
  | z | x | L (s : Bool) (i : Fin (h - 1)) | O (j : Fin h) | C (s : Bool) (j : Fin h)
  deriving DecidableEq

/-- Cyclic successor on `Bool × Fin h` (`(false, j) → (true, j) → (false, j + 1)`). -/
@[expose] def nextC {h : ℕ} [NeZero h] : Bool × Fin h → Bool × Fin h
  | (false, j) => (true, j)
  | (true, j) => (false, j + 1)

/-- Cyclic predecessor on `Bool × Fin h`. -/
@[expose] def prevC {h : ℕ} [NeZero h] : Bool × Fin h → Bool × Fin h
  | (false, j) => (true, j - 1)
  | (true, j) => (false, j)

@[simp] theorem nextC_false {h : ℕ} [NeZero h] (j : Fin h) : nextC (false, j) = (true, j) := rfl
@[simp] theorem nextC_true {h : ℕ} [NeZero h] (j : Fin h) :
    nextC (true, j) = (false, j + 1) := rfl
@[simp] theorem prevC_false {h : ℕ} [NeZero h] (j : Fin h) :
    prevC (false, j) = (true, j - 1) := rfl
@[simp] theorem prevC_true {h : ℕ} [NeZero h] (j : Fin h) : prevC (true, j) = (false, j) := rfl

@[simp]
theorem nextC_prevC {h : ℕ} [NeZero h] (c : Bool × Fin h) : nextC (prevC c) = c := by
  rcases c with ⟨_ | _, j⟩ <;> simp

@[simp]
theorem prevC_nextC {h : ℕ} [NeZero h] (c : Bool × Fin h) : prevC (nextC c) = c := by
  rcases c with ⟨_ | _, j⟩ <;> simp

theorem nextC_inj {h : ℕ} [NeZero h] : Function.Injective (@nextC h _) := fun c₁ c₂ heq ↦ by
  rw [← prevC_nextC c₁, ← prevC_nextC c₂, heq]

theorem nextC_ne {h : ℕ} [NeZero h] (c : Bool × Fin h) : nextC c ≠ c := by
  rcases c with ⟨_ | _, j⟩ <;> simp

private def toZMod (h : ℕ) (p : Bool × Fin h) : ZMod (2 * h) :=
  ((2 * p.2.1 + if p.1 then 1 else 0 : ℕ) : ZMod (2 * h))

private lemma toZMod_inj {h : ℕ} (hh : 1 ≤ h) : Function.Injective (toZMod h) := by
  have : NeZero (2 * h) := ⟨by omega⟩
  rintro ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ heq
  have hv := congrArg ZMod.val heq
  dsimp only [toZMod] at hv
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  have hj1 := j₁.isLt; have hj2 := j₂.isLt
  have h1 : 2 * j₁.1 + (if b₁ then 1 else 0) < 2 * h := by cases b₁ <;> simp; omega
  have h2 : 2 * j₂.1 + (if b₂ then 1 else 0) < 2 * h := by cases b₂ <;> simp; omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
  cases b₁ <;> cases b₂
  · change 2 * j₁.1 + 0 = 2 * j₂.1 + 0 at hv
    exact congrArg (Prod.mk false) (Fin.ext (by omega))
  · change 2 * j₁.1 + 0 = 2 * j₂.1 + 1 at hv; omega
  · change 2 * j₁.1 + 1 = 2 * j₂.1 + 0 at hv; omega
  · change 2 * j₁.1 + 1 = 2 * j₂.1 + 1 at hv
    exact congrArg (Prod.mk true) (Fin.ext (by omega))

private lemma toZMod_nextC {h : ℕ} [NeZero h] (hh : 2 ≤ h) (c : Bool × Fin h) :
    toZMod h (nextC c) = toZMod h c + 1 := by
  have : NeZero (2 * h) := ⟨by omega⟩
  rcases c with ⟨_ | _, j⟩
  · simp [toZMod, Nat.cast_add]
  · change ((2 * (j + 1).1 + 0 : ℕ) : ZMod (2 * h)) = ((2 * j.1 + 1 : ℕ) : ZMod (2 * h)) + 1
    have h1v : (1 : Fin h).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < h)]
    rw [add_zero, Fin.val_add, h1v, ← Nat.mul_mod_mul_left 2 (j.1 + 1) h, ZMod.natCast_mod]
    push_cast
    ring

/-- Existence of the cyclic replaced bipartite `1`-factorization for `P_AC` (`par = false`) or
`P_BC` (`par = true`) in Construction II. -/
theorem exists_evenCyclicMatching {h : ℕ} (hh : 2 ≤ h) (par : Bool) :
    ∃ σ : Bool × Fin h → EvenCycDom h → EvenCycDom h,
      (∀ t, Function.Involutive (σ t)) ∧
      (∀ t₁ t₂ d₁ d₂, d₁ ≠ d₂ → σ t₁ d₁ = d₂ → σ t₂ d₁ = d₂ → t₁ = t₂) ∧
      (∀ t s i, σ t (.L s i) ≠ .L s i) ∧
      (∀ t s j, σ t (.C s j) ≠ .C s j) ∧
      (∀ t d₁ d₂, d₁ ≠ d₂ → σ t d₁ = d₂ →
        (∃ s i sc jc, s(d₁, d₂) = s(.L s i, .C sc jc)) ∨
        (∃ sc jc, sc = !par ∧ s(d₁, d₂) = s(.z, .C sc jc)) ∨
        (∃ sc jc, sc = par ∧ s(d₁, d₂) = s(.x, .C sc jc)) ∨
        (∃ j, s(d₁, d₂) = s(.z, .O j)) ∨
        (∃ j, have : NeZero h := ⟨by omega⟩
          s(d₁, d₂) = s(.C par j, .C (nextC (par, j)).1 (nextC (par, j)).2))) ∧
      (∀ s i sc jc, ∃ t, σ t (.L s i) = .C sc jc) ∧
      (∀ sc jc, sc = !par → ∃ t, σ t .z = .C sc jc) ∧
      (∀ sc jc, sc = par → ∃ t, σ t .x = .C sc jc) ∧
      (∀ j, ∃ t, σ t .z = .O j) ∧
      (∀ j, have : NeZero h := ⟨by omega⟩
        ∃ t, σ t (.C par j) = .C (nextC (par, j)).1 (nextC (par, j)).2) := by
  classical
  have : NeZero h := ⟨by omega⟩
  have : NeZero (2 * h) := ⟨by omega⟩
  have : Fact (1 < 2 * h) := ⟨by omega⟩
  have hcardC : Fintype.card (Bool × Fin h) = Fintype.card (ZMod (2 * h)) := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, ZMod.card]
  let eC : (Bool × Fin h) ≃ ZMod (2 * h) := Equiv.ofBijective (toZMod h)
    ((Fintype.bijective_iff_injective_and_card (toZMod h)).mpr ⟨toZMod_inj (by omega), hcardC⟩)
  have heC_next : ∀ c, eC (nextC c) = eC c + 1 := toZMod_nextC hh
  let S_Z : Finset (ZMod (2 * h)) := (Finset.univ.erase 0).erase 1
  have h01 : (0 : ZMod (2 * h)) ≠ 1 := fun h' ↦ by
    have hv := congrArg ZMod.val h'
    rw [ZMod.val_zero, ZMod.val_one] at hv
    exact Nat.zero_ne_one hv
  have hSZ_card : S_Z.card = 2 * h - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩),
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    omega
  have hcardL : Fintype.card S_Z = Fintype.card (Bool × Fin (h - 1)) := by
    rw [Fintype.card_coe, hSZ_card, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  let eL : S_Z ≃ Bool × Fin (h - 1) := Fintype.equivOfCardEq hcardL
  let toZ : Bool × Fin (h - 1) → ZMod (2 * h) := fun p ↦ (eL.symm p).1
  have htoZ_ne0 : ∀ p, toZ p ≠ 0 := fun p ↦
    (Finset.mem_erase.mp (Finset.mem_erase.mp (eL.symm p).2).2).1
  have htoZ_ne1 : ∀ p, toZ p ≠ 1 := fun p ↦ (Finset.mem_erase.mp (eL.symm p).2).1
  let fromZ (z : ZMod (2 * h)) : EvenCycDom h :=
    if hz0 : z = 0 then .z
    else if hz1 : z = 1 then .x
    else
      let p := eL ⟨z, Finset.mem_erase.mpr ⟨hz1, Finset.mem_erase.mpr ⟨hz0, Finset.mem_univ _⟩⟩⟩
      .L p.1 p.2
  have hfrom_toZ : ∀ p, fromZ (toZ p) = .L p.1 p.2 := fun p ↦ by
    simp [fromZ, toZ, htoZ_ne0 p, htoZ_ne1 p]
  have hfrom_ne_C : ∀ z s j, fromZ z ≠ .C s j := fun z s j ↦ by
    dsimp only [fromZ]; split_ifs <;> simp
  have hfrom_inj : Function.Injective fromZ := fun z₁ z₂ heq ↦ by
    by_cases h10 : z₁ = 0 <;> by_cases h20 : z₂ = 0
    · exact h10.trans h20.symm
    · have h' := heq; by_cases h21 : z₂ = 1 <;> simp [fromZ, h10, h20, h21] at h'
    · have h' := heq; by_cases h11 : z₁ = 1 <;> simp [fromZ, h10, h11, h20] at h'
    · by_cases h11 : z₁ = 1 <;> by_cases h21 : z₂ = 1
      · exact h11.trans h21.symm
      · simp [fromZ, h11, h20, h21] at heq
      · simp [fromZ, h10, h11, h21] at heq
      · simp only [fromZ, h10, h11, h20, h21, ↓reduceDIte] at heq
        have hp := Prod.ext (EvenCycDom.L.inj heq).1 (EvenCycDom.L.inj heq).2
        exact congrArg Subtype.val (eL.injective hp)
  let σ : Bool × Fin h → EvenCycDom h → EvenCycDom h := fun t d ↦
    if t.1 = par then
      match d with
      | .z => .O t.2
      | .O q => if q = t.2 then .z else .O q
      | .x => .x
      | .L s i =>
        let c := eC.symm (eC t + toZ (s, i))
        .C c.1 c.2
      | .C sc jc =>
        if (sc, jc) = t then .C (nextC t).1 (nextC t).2
        else if (sc, jc) = nextC t then .C t.1 t.2
        else fromZ (eC (sc, jc) - eC t)
    else
      match d with
      | .z => .C t.1 t.2
      | .x => .C (nextC t).1 (nextC t).2
      | .L s i =>
        let c := eC.symm (eC t + toZ (s, i))
        .C c.1 c.2
      | .O q => .O q
      | .C sc jc => fromZ (eC (sc, jc) - eC t)
  have heq_t_iff : ∀ t s i, eC.symm (eC t + toZ (s, i)) = t ↔ False := fun t s i ↦
    ⟨fun h' ↦ htoZ_ne0 (s, i) (by
      have h1 := congrArg eC h'
      rw [Equiv.apply_symm_apply] at h1
      exact add_eq_left.mp h1), False.elim⟩
  have heq_next_iff : ∀ t s i, eC.symm (eC t + toZ (s, i)) = nextC t ↔ False := fun t s i ↦
    ⟨fun h' ↦ htoZ_ne1 (s, i) (by
      have h1 := congrArg eC h'
      rw [Equiv.apply_symm_apply, heC_next] at h1
      exact add_left_cancel h1), False.elim⟩
  have hσ_invol : ∀ t, Function.Involutive (σ t) := fun t d ↦ by
    by_cases htp : t.1 = par
    · rcases t with ⟨t1, t2⟩
      dsimp only at htp
      subst t1
      cases d with
      | z => simp [σ]
      | x => simp [σ]
      | O q => by_cases hqt : q = t2 <;> simp [σ, hqt]
      | L s i =>
        simp only [σ, ↓reduceIte]
        have h1 : eC.symm (eC (par, t2) + toZ (s, i)) ≠ (par, t2) := fun h' ↦
          (heq_t_iff (par, t2) s i).mp h'
        have h2 : eC.symm (eC (par, t2) + toZ (s, i)) ≠ nextC (par, t2) := fun h' ↦
          (heq_next_iff (par, t2) s i).mp h'
        simp only [Prod.mk.eta, h1, h2, ↓reduceIte, Equiv.apply_symm_apply, add_sub_cancel_left]
        exact hfrom_toZ (s, i)
      | C sc jc =>
        simp only [σ, ↓reduceIte]
        by_cases hct : (sc, jc) = (par, t2)
        · simp only [hct, ↓reduceIte, nextC_ne (par, t2)]
          exact congrArg (fun p : Bool × Fin h ↦ EvenCycDom.C p.1 p.2) hct.symm
        · by_cases hcn : (sc, jc) = nextC (par, t2)
          · simp only [hcn, nextC_ne (par, t2), ↓reduceIte]
            exact congrArg (fun p : Bool × Fin h ↦ EvenCycDom.C p.1 p.2) hcn.symm
          · simp only [hct, hcn, ↓reduceIte]
            have hz0 : eC (sc, jc) - eC (par, t2) ≠ 0 :=
              fun h' ↦ hct (eC.injective (sub_eq_zero.mp h'))
            have hz1 : eC (sc, jc) - eC (par, t2) ≠ 1 := fun h' ↦ hcn (eC.injective (by
              rw [heC_next]; exact (eq_add_of_sub_eq h').trans (add_comm _ _)))
            dsimp only [fromZ]
            simp only [hz0, hz1, ↓reduceDIte]
            have hto : toZ (eL ⟨eC (sc, jc) - eC (par, t2), Finset.mem_erase.mpr
                ⟨hz1, Finset.mem_erase.mpr ⟨hz0, Finset.mem_univ _⟩⟩⟩) =
                eC (sc, jc) - eC (par, t2) := by
              simp [toZ]
            simp only [Prod.mk.eta, hto, add_sub_cancel, Equiv.symm_apply_apply]
    · cases d with
      | z => simp [σ, htp, fromZ]
      | x =>
        simp only [σ, htp, ↓reduceIte, heC_next, add_sub_cancel_left]
        simp [fromZ, h01.symm]
      | O q => simp [σ, htp]
      | L s i =>
        simp only [σ, htp, ↓reduceIte, Prod.mk.eta, Equiv.apply_symm_apply, add_sub_cancel_left]
        exact hfrom_toZ (s, i)
      | C sc jc =>
        simp only [σ, htp, ↓reduceIte]
        by_cases hz0 : eC (sc, jc) - eC t = 0
        · have hct : (sc, jc) = t := eC.injective (sub_eq_zero.mp hz0)
          rw [hz0]; simp only [fromZ, ↓reduceDIte]; rw [← hct]
        · by_cases hz1 : eC (sc, jc) - eC t = 1
          · have hcn : (sc, jc) = nextC t := eC.injective (by
              rw [heC_next]; exact (eq_add_of_sub_eq hz1).trans (add_comm _ _))
            rw [hz1]; simp only [fromZ, h01.symm, ↓reduceDIte]; rw [← hcn]
          · dsimp only [fromZ]
            simp only [hz0, hz1, ↓reduceDIte]
            have hto : toZ (eL ⟨eC (sc, jc) - eC t, Finset.mem_erase.mpr
                ⟨hz1, Finset.mem_erase.mpr ⟨hz0, Finset.mem_univ _⟩⟩⟩) = eC (sc, jc) - eC t := by
              simp [toZ]
            rw [Prod.mk.eta, hto, add_sub_cancel, Equiv.symm_apply_apply]
  have hσ_disj : ∀ t₁ t₂ d₁ d₂, d₁ ≠ d₂ → σ t₁ d₁ = d₂ → σ t₂ d₁ = d₂ → t₁ = t₂ := by
    intro t₁ t₂ d₁ d₂ hne h1 h2
    cases d₁ with
    | z =>
      dsimp only [σ] at h1 h2
      split_ifs at h1 with hp1 <;> split_ifs at h2 with hp2
      · exact Prod.ext (hp1.trans hp2.symm) (EvenCycDom.O.inj (h1.trans h2.symm))
      · cases h1.trans h2.symm
      · cases h1.trans h2.symm
      · have hc := EvenCycDom.C.inj (h1.trans h2.symm)
        exact Prod.ext hc.1 hc.2
    | x =>
      dsimp only [σ] at h1 h2
      split_ifs at h1 with hp1 <;> split_ifs at h2 with hp2
      · exact absurd h1 hne
      · exact absurd h1 hne
      · exact absurd h2 hne
      · have hc := EvenCycDom.C.inj (h1.trans h2.symm)
        exact nextC_inj (Prod.ext hc.1 hc.2)
    | O q =>
      dsimp only [σ] at h1 h2
      split_ifs at h1 with hp1 hq1 <;> split_ifs at h2 with hp2 hq2
      · exact Prod.ext (hp1.trans hp2.symm) (hq1.symm.trans hq2)
      all_goals first | exact absurd h1 hne | exact absurd h2 hne
    | L s i =>
      have heq1 : eC.symm (eC t₁ + toZ (s, i)) = eC.symm (eC t₂ + toZ (s, i)) := by
        dsimp only [σ] at h1 h2
        split_ifs at h1 <;> split_ifs at h2 <;>
          exact Prod.ext (EvenCycDom.C.inj (h1.trans h2.symm)).1
            (EvenCycDom.C.inj (h1.trans h2.symm)).2
      exact eC.injective (add_right_cancel (eC.symm.injective heq1))
    | C sc jc =>
      have hC_other : ∀ {t : Bool × Fin h}
          (h : ¬ (t.1 = par ∧ ((sc, jc) = t ∨ (sc, jc) = nextC t))),
          σ t (.C sc jc) = fromZ (eC (sc, jc) - eC t) := fun {t} h ↦ by
        dsimp only [σ]
        by_cases hp : t.1 = par
        · simp only [hp, ↓reduceIte]
          by_cases ht : (sc, jc) = t
          · exact (h ⟨hp, Or.inl ht⟩).elim
          · by_cases hn : (sc, jc) = nextC t
            · exact (h ⟨hp, Or.inr hn⟩).elim
            · simp only [ht, hn, ↓reduceIte]
        · simp only [hp, ↓reduceIte]
      by_cases hc1 : t₁.1 = par ∧ ((sc, jc) = t₁ ∨ (sc, jc) = nextC t₁)
      · by_cases hc2 : t₂.1 = par ∧ ((sc, jc) = t₂ ∨ (sc, jc) = nextC t₂)
        · rcases hc1.2 with ht1 | hn1 <;> rcases hc2.2 with ht2 | hn2
          · exact ht1.symm.trans ht2
          · have h1' : EvenCycDom.C (nextC t₁).1 (nextC t₁).2 = d₂ := by
              simpa [σ, hc1.1, ht1] using h1
            have h2' : EvenCycDom.C t₂.1 t₂.2 = d₂ := by
              have hne' : (sc, jc) ≠ t₂ := fun h ↦ nextC_ne t₂ (hn2.symm.trans h)
              simpa [σ, hc2.1, hne', hn2, nextC_ne t₂] using h2
            have hpar : (nextC t₁).1 = t₂.1 := (EvenCycDom.C.inj (h1'.trans h2'.symm)).1
            have hp' : (nextC t₁).1 = !t₁.1 := by rcases t₁ with ⟨_ | _, _⟩ <;> rfl
            rw [hp', hc1.1, hc2.1] at hpar; exact absurd hpar (by cases par <;> simp)
          · have h1' : EvenCycDom.C t₁.1 t₁.2 = d₂ := by
              have hne' : (sc, jc) ≠ t₁ := fun h ↦ nextC_ne t₁ (hn1.symm.trans h)
              simpa [σ, hc1.1, hne', hn1, nextC_ne t₁] using h1
            have h2' : EvenCycDom.C (nextC t₂).1 (nextC t₂).2 = d₂ := by
              simpa [σ, hc2.1, ht2] using h2
            have hpar : t₁.1 = (nextC t₂).1 := (EvenCycDom.C.inj (h1'.trans h2'.symm)).1
            have hp' : (nextC t₂).1 = !t₂.1 := by rcases t₂ with ⟨_ | _, _⟩ <;> rfl
            rw [hp', hc1.1, hc2.1] at hpar; exact absurd hpar.symm (by cases par <;> simp)
          · exact nextC_inj (hn1.symm.trans hn2)
        · rw [hC_other hc2] at h2
          rcases hc1.2 with ht1 | hn1
          · have h1' : EvenCycDom.C (nextC t₁).1 (nextC t₁).2 = d₂ := by
              simpa [σ, hc1.1, ht1] using h1
            exact absurd (h2.trans h1'.symm) (hfrom_ne_C _ _ _)
          · have h1' : EvenCycDom.C t₁.1 t₁.2 = d₂ := by
              have hne' : (sc, jc) ≠ t₁ := fun h ↦ nextC_ne t₁ (hn1.symm.trans h)
              simpa [σ, hc1.1, hne', hn1, nextC_ne t₁] using h1
            exact absurd (h2.trans h1'.symm) (hfrom_ne_C _ _ _)
      · rw [hC_other hc1] at h1
        by_cases hc2 : t₂.1 = par ∧ ((sc, jc) = t₂ ∨ (sc, jc) = nextC t₂)
        · rcases hc2.2 with ht2 | hn2
          · have h2' : EvenCycDom.C (nextC t₂).1 (nextC t₂).2 = d₂ := by
              simpa [σ, hc2.1, ht2] using h2
            exact absurd (h1.trans h2'.symm) (hfrom_ne_C _ _ _)
          · have h2' : EvenCycDom.C t₂.1 t₂.2 = d₂ := by
              have hne' : (sc, jc) ≠ t₂ := fun h ↦ nextC_ne t₂ (hn2.symm.trans h)
              simpa [σ, hc2.1, hne', hn2, nextC_ne t₂] using h2
            exact absurd (h1.trans h2'.symm) (hfrom_ne_C _ _ _)
        · rw [hC_other hc2] at h2
          exact eC.injective (sub_right_injective (hfrom_inj (h1.trans h2.symm)))
  refine ⟨σ, hσ_invol, hσ_disj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t s i h'; dsimp only [σ] at h'; split_ifs at h'
  · intro t sc jc h'
    dsimp only [σ] at h'
    split_ifs at h' with hp ht hn
    · exact nextC_ne t
        ((Prod.ext (EvenCycDom.C.inj h').1 (EvenCycDom.C.inj h').2).trans ht)
    · exact (nextC_ne t).symm
        ((Prod.ext (EvenCycDom.C.inj h').1 (EvenCycDom.C.inj h').2).trans hn)
    · exact hfrom_ne_C _ sc jc h'
    · exact hfrom_ne_C _ sc jc h'
  · intro t d₁ d₂ hne h1
    cases d₁ with
    | z =>
      dsimp only [σ] at h1
      split_ifs at h1 with hp
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨t.2, by rw [← h1]⟩
      · exact Or.inr <| Or.inl ⟨t.1, t.2, Bool.eq_not_iff.mpr hp, by rw [← h1]⟩
    | x =>
      dsimp only [σ] at h1
      split_ifs at h1 with hp
      · exact absurd h1 hne
      · have hnp : (nextC t).1 = par := by
          rcases t with ⟨_ | _, _⟩ <;> cases par <;> simp_all
        exact Or.inr <| Or.inr <| Or.inl ⟨(nextC t).1, (nextC t).2, hnp, by rw [← h1]⟩
    | L s i =>
      dsimp only [σ] at h1
      split_ifs at h1 <;> exact Or.inl ⟨s, i, _, _, by rw [← h1]⟩
    | O q =>
      dsimp only [σ] at h1
      split_ifs at h1 with hp hq
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨q, by rw [← h1, Sym2.eq_swap]⟩
      all_goals exact absurd h1 hne
    | C sc jc =>
      dsimp only [σ] at h1
      split_ifs at h1 with hp ht hn
      · have hsc : sc = par := (Prod.ext_iff.mp ht).1.trans hp
        have hjc : jc = t.2 := (Prod.ext_iff.mp ht).2
        have ht' : (par, t.2) = t := Prod.ext hp.symm rfl
        refine Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨t.2, ?_⟩
        rw [← h1, hsc, hjc, ht']
      · have ht' : (par, t.2) = t := Prod.ext hp.symm rfl
        have hsc : sc = (nextC (par, t.2)).1 :=
          (Prod.ext_iff.mp hn).1.trans (congrArg (fun p ↦ (nextC p).1) ht'.symm)
        have hjc : jc = (nextC (par, t.2)).2 :=
          (Prod.ext_iff.mp hn).2.trans (congrArg (fun p ↦ (nextC p).2) ht'.symm)
        refine Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨t.2, ?_⟩
        rw [← h1, hsc, hjc, ← ht', Sym2.eq_swap]
      · have hz0 : eC (sc, jc) - eC t ≠ 0 := fun h' ↦ ht (eC.injective (sub_eq_zero.mp h'))
        have hz1 : eC (sc, jc) - eC t ≠ 1 := fun h' ↦ hn (eC.injective (by
          rw [heC_next]; exact (eq_add_of_sub_eq h').trans (add_comm _ _)))
        dsimp only [fromZ] at h1
        simp only [hz0, hz1, ↓reduceDIte] at h1
        exact Or.inl ⟨_, _, sc, jc, by rw [← h1, Sym2.eq_swap]⟩
      · by_cases hz0 : eC (sc, jc) - eC t = 0
        · have hct : (sc, jc) = t := eC.injective (sub_eq_zero.mp hz0)
          simp only [fromZ, hz0, ↓reduceDIte] at h1
          have hsc : sc = !par := (Prod.ext_iff.mp hct).1.trans (Bool.eq_not_iff.mpr hp)
          exact Or.inr <| Or.inl ⟨sc, jc, hsc, by rw [← h1, Sym2.eq_swap]⟩
        · by_cases hz1 : eC (sc, jc) - eC t = 1
          · have hcn : (sc, jc) = nextC t := eC.injective (by
              rw [heC_next]; exact (eq_add_of_sub_eq hz1).trans (add_comm _ _))
            have hnp : sc = par := by
              have h1' : sc = (nextC t).1 := (Prod.ext_iff.mp hcn).1
              have h2' : (nextC t).1 = !t.1 := by rcases t with ⟨_ | _, _⟩ <;> rfl
              rw [h1', h2']
              cases par <;> cases ht1 : t.1 <;> simp [ht1] at hp ⊢
            simp only [fromZ, hz1, h01.symm, ↓reduceDIte] at h1
            exact Or.inr <| Or.inr <| Or.inl ⟨sc, jc, hnp, by rw [← h1, Sym2.eq_swap]⟩
          · dsimp only [fromZ] at h1
            simp only [hz0, hz1, ↓reduceDIte] at h1
            exact Or.inl ⟨_, _, sc, jc, by rw [← h1, Sym2.eq_swap]⟩
  · intro s i sc jc
    refine ⟨eC.symm (eC (sc, jc) - toZ (s, i)), ?_⟩
    dsimp only [σ]
    split_ifs <;> simp
  · intro sc jc hsc
    refine ⟨(sc, jc), ?_⟩
    have hne : sc ≠ par := by rw [hsc]; cases par <;> decide
    simp [σ, hne]
  · intro sc jc hsc
    let t := prevC (sc, jc)
    have hne : t.1 ≠ par := by
      rcases par with _ | _ <;> simp [t, hsc]
    refine ⟨t, ?_⟩
    simp [σ, hne, t]
  · intro j
    refine ⟨(par, j), ?_⟩
    simp [σ]
  · intro j
    refine ⟨(par, j), ?_⟩
    simp [σ]

end CyclicReplacedII

/-! ### 2. Color Set `S_C` (Cyclic Near-Perfect Matchings + Cross Shifts `F_d`) -/

section SCConstruction

/-- Near-perfect matchings plus cross-shift matchings (`S_C`) on `EvenVert h` (`3 ≤ h` odd). -/
theorem exists_evenSCMatching {h : ℕ} (hh : 3 ≤ h) (hodd : Odd h) :
    ∃ (σNear : Fin h → EvenVert h → EvenVert h)
      (σCross : Fin (h - 2) → EvenVert h → EvenVert h),
      (∀ i, Function.Involutive (σNear i)) ∧
      (∀ d, Function.Involutive (σCross d)) ∧
      (∀ i₁ i₂ p q, p ≠ q → σNear i₁ p = q → σNear i₂ p = q → i₁ = i₂) ∧
      (∀ d₁ d₂ p q, p ≠ q → σCross d₁ p = q → σCross d₂ p = q → d₁ = d₂) ∧
      (∀ i s j, σNear i (.inC s j) ≠ .inC s j) ∧
      (∀ d s j, σCross d (.inC s j) ≠ .inC s j) ∧
      (∀ i p q, p ≠ q → σNear i p = q →
        (∃ s j₁ j₂, j₁ ≠ j₂ ∧ s(p, q) = s(.inC s j₁, .inC s j₂)) ∨
        (∃ j, s(p, q) = s(.b, .inC false j)) ∨
        (∃ j, s(p, q) = s(.a, .inC true j))) ∧
      (∀ d p q, p ≠ q → σCross d p = q →
        (∃ j₁ j₂, 1 ≤ (j₂ - j₁).1 ∧ (j₂ - j₁).1 ≤ h - 2 ∧
          s(p, q) = s(.inC false j₁, .inC true j₂)) ∨
        s(p, q) = s(.a, .b) ∨
        (∃ d' : Fin (h - 3),
          s(p, q) = s(.a, .inA (unusedIdx hh d').1 (unusedIdx hh d').2)) ∨
        (∃ d' : Fin (h - 3),
          s(p, q) = s(.b, .inB (unusedIdx hh d').1 (unusedIdx hh d').2))) ∧
      (∀ s j₁ j₂, j₁ ≠ j₂ → ∃ i, σNear i (.inC s j₁) = .inC s j₂) ∧
      (∀ j, ∃ i, σNear i .b = .inC false j) ∧
      (∀ j, ∃ i, σNear i .a = .inC true j) ∧
      (∀ j₁ j₂, 1 ≤ (j₂ - j₁).1 → (j₂ - j₁).1 ≤ h - 2 →
        ∃ d, σCross d (.inC false j₁) = .inC true j₂) ∧
      (∃ d, σCross d .a = .b) ∧
      (∀ d' : Fin (h - 3), ∃ d, σCross d .a = .inA (unusedIdx hh d').1 (unusedIdx hh d').2) ∧
      (∀ d' : Fin (h - 3),
        ∃ d, σCross d .b = .inB (unusedIdx hh d').1 (unusedIdx hh d').2) := by
  classical
  have : NeZero h := ⟨by omega⟩
  let eC0 : Fin h ≃ (Finset.univ : Finset (Fin h)) :=
    ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, fun x ↦ x.1, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  obtain ⟨N, _, hN_diag, _, hN_miss, hN_cov, hN_disj, hN_part⟩ :=
    exists_cyclic_nearPerfect_matchings hodd eC0
  let ν : Fin h → Fin h → Fin h := fun i u ↦
    if hu : u = i then u else Sym2.Mem.other (hN_cov i u (Finset.mem_univ u) hu).choose_spec.1.2
  have hν_mem : ∀ {i u}, u ≠ i → s(u, ν i u) ∈ N i := fun {i u} hu ↦ by
    simp only [ν, hu, ↓reduceDIte,
      Sym2.other_spec (hN_cov i u (Finset.mem_univ u) hu).choose_spec.1.2]
    exact (hN_cov i u (Finset.mem_univ u) hu).choose_spec.1.1
  have hν_ne : ∀ {i u}, u ≠ i → ν i u ≠ u := fun {i u} hu h' ↦
    (hN_diag i _ (hν_mem hu)).1 (Sym2.mk_isDiag_iff.mpr h'.symm)
  have hν_ne_i : ∀ {i u}, u ≠ i → ν i u ≠ i := fun {i u} hu h' ↦
    hN_miss i _ (hν_mem hu) (Sym2.mem_iff.mpr (Or.inr h'.symm))
  have hν_invol : ∀ i u, ν i (ν i u) = u := fun i u ↦ by
    by_cases hu : u = i
    · simp [ν, hu]
    · have hne : ν i u ≠ i := hν_ne_i hu
      have huniq := (hN_cov i (ν i u) (Finset.mem_univ _) hne).choose_spec.2
      have he1 : s(ν i u, ν i (ν i u)) = s(u, ν i u) :=
        (huniq _ ⟨hν_mem hne, Sym2.mem_mk_left _ _⟩).trans
          (huniq _ ⟨hν_mem hu, Sym2.mem_mk_right _ _⟩).symm
      rcases Sym2.eq_iff.mp he1 with ⟨_, h'⟩ | ⟨_, h'⟩
      · exact absurd h' (hν_ne hne)
      · exact h'
  have hν_disj : ∀ i₁ i₂ x y, x ≠ y → ν i₁ x = y → ν i₂ x = y → i₁ = i₂ := by
    intro i₁ i₂ x y hxy h1 h2
    have hx1 : x ≠ i₁ := fun h' ↦ by subst h'; simp only [ν, ↓reduceDIte] at h1; exact hxy h1
    have hx2 : x ≠ i₂ := fun h' ↦ by subst h'; simp only [ν, ↓reduceDIte] at h2; exact hxy h2
    by_contra hne
    exact Finset.disjoint_left.mp (hN_disj hne) (h1 ▸ hν_mem hx1) (h2 ▸ hν_mem hx2)
  have hν_cov : ∀ x y : Fin h, x ≠ y → ∃ i, ν i x = y := by
    intro x y hxy
    obtain ⟨i, hi, _⟩ := hN_part x (Finset.mem_univ x) y (Finset.mem_univ y) hxy
    have hxi : x ≠ i := fun h' ↦ hN_miss i _ hi (h' ▸ Sym2.mem_mk_left x y)
    have huniq := (hN_cov i x (Finset.mem_univ x) hxi).choose_spec.2
    have heq := (huniq _ ⟨hν_mem hxi, Sym2.mem_mk_left _ _⟩).trans
      (huniq _ ⟨hi, Sym2.mem_mk_left _ _⟩).symm
    rcases Sym2.eq_iff.mp heq with ⟨_, h'⟩ | ⟨h', _⟩
    · exact ⟨i, h'⟩
    · exact absurd h' hxy
  let σNear : Fin h → EvenVert h → EvenVert h := fun i p ↦
    match p with
    | .a => .inC true i
    | .b => .inC false i
    | .inC true j => if j = i then .a else .inC true (ν i j)
    | .inC false j => if j = i then .b else .inC false (ν i j)
    | q => q
  let shift (d : Fin (h - 2)) : Fin h := ⟨d.1 + 1, by have := d.isLt; omega⟩
  let σCross : Fin (h - 2) → EvenVert h → EvenVert h := fun d p ↦
    match p with
    | .inC false j => .inC true (j + shift d)
    | .inC true j => .inC false (j - shift d)
    | .a => if d.1 = 0 then .b else .inA false ⟨d.1, by have := d.isLt; omega⟩
    | .b => if d.1 = 0 then .a else .inB false ⟨d.1, by have := d.isLt; omega⟩
    | .inA false i => if 1 ≤ i.1 ∧ i.1 ≤ h - 3 ∧ d.1 = i.1 then .a else .inA false i
    | .inB false i => if 1 ≤ i.1 ∧ i.1 ≤ h - 3 ∧ d.1 = i.1 then .b else .inB false i
    | q => q
  have hσC_a0 : ∀ d, d.1 = 0 → σCross d .a = .b := fun d hd ↦ by simp [σCross, hd]
  have hσC_a1 : ∀ d, d.1 ≠ 0 → σCross d .a = .inA false ⟨d.1, by have := d.isLt; omega⟩ :=
    fun d hd ↦ by simp [σCross, hd]
  have hσC_b0 : ∀ d, d.1 = 0 → σCross d .b = .a := fun d hd ↦ by simp [σCross, hd]
  have hσC_b1 : ∀ d, d.1 ≠ 0 → σCross d .b = .inB false ⟨d.1, by have := d.isLt; omega⟩ :=
    fun d hd ↦ by simp [σCross, hd]
  have hσC_A_hit : ∀ d (i : Fin (h - 1)), 1 ≤ i.1 → i.1 ≤ h - 3 → d.1 = i.1 →
      σCross d (.inA false i) = .a := fun d i h1 h2 h3 ↦ by
    change (if 1 ≤ i.1 ∧ i.1 ≤ h - 3 ∧ d.1 = i.1 then EvenVert.a else EvenVert.inA false i) =
      EvenVert.a
    simp [h1, h2, h3]
  have hσC_A_miss : ∀ d (i : Fin (h - 1)), ¬ (1 ≤ i.1 ∧ i.1 ≤ h - 3 ∧ d.1 = i.1) →
      σCross d (.inA false i) = .inA false i := fun d i h' ↦ by
    change (if 1 ≤ i.1 ∧ i.1 ≤ h - 3 ∧ d.1 = i.1 then EvenVert.a else EvenVert.inA false i) =
      EvenVert.inA false i
    simp [h']
  have hσC_B_hit : ∀ d (i : Fin (h - 1)), 1 ≤ i.1 → i.1 ≤ h - 3 → d.1 = i.1 →
      σCross d (.inB false i) = .b := fun d i h1 h2 h3 ↦ by
    change (if 1 ≤ i.1 ∧ i.1 ≤ h - 3 ∧ d.1 = i.1 then EvenVert.b else EvenVert.inB false i) =
      EvenVert.b
    simp [h1, h2, h3]
  have hσC_B_miss : ∀ d (i : Fin (h - 1)), ¬ (1 ≤ i.1 ∧ i.1 ≤ h - 3 ∧ d.1 = i.1) →
      σCross d (.inB false i) = .inB false i := fun d i h' ↦ by
    change (if 1 ≤ i.1 ∧ i.1 ≤ h - 3 ∧ d.1 = i.1 then EvenVert.b else EvenVert.inB false i) =
      EvenVert.inB false i
    simp [h']
  have hσN_invol : ∀ i, Function.Involutive (σNear i) := fun i p ↦ by
    cases p with
    | c | x | inA _ _ | inB _ _ => rfl
    | a => simp [σNear]
    | b => simp [σNear]
    | inC s j =>
      cases s <;> dsimp only [σNear] <;> split_ifs with hj
      · subst hj; rfl
      · have hne := hν_ne_i hj; simp [hne, hν_invol i j]
      · subst hj; rfl
      · have hne := hν_ne_i hj; simp [hne, hν_invol i j]
  have hσC_invol : ∀ d, Function.Involutive (σCross d) := fun d p ↦ by
    have hdlt := d.isLt
    cases p with
    | c | x => rfl
    | inC s j => cases s <;> simp [σCross, add_sub_cancel_right, sub_add_cancel]
    | a =>
      by_cases hd : d.1 = 0
      · rw [hσC_a0 d hd, hσC_b0 d hd]
      · have hd1 : 1 ≤ d.1 := Nat.pos_of_ne_zero hd
        have hd2 : d.1 ≤ h - 3 := Nat.le_pred_of_lt hdlt
        rw [hσC_a1 d hd]
        exact hσC_A_hit d ⟨d.1, by omega⟩ hd1 hd2 rfl
    | b =>
      by_cases hd : d.1 = 0
      · rw [hσC_b0 d hd, hσC_a0 d hd]
      · have hd1 : 1 ≤ d.1 := Nat.pos_of_ne_zero hd
        have hd2 : d.1 ≤ h - 3 := Nat.le_pred_of_lt hdlt
        rw [hσC_b1 d hd]
        exact hσC_B_hit d ⟨d.1, by omega⟩ hd1 hd2 rfl
    | inA s i =>
      cases s
      · by_cases hi : 1 ≤ i.1 ∧ i.1 ≤ h - 3 ∧ d.1 = i.1
        · rw [hσC_A_hit d i hi.1 hi.2.1 hi.2.2, hσC_a1 d (by omega)]
          exact congrArg (EvenVert.inA false) (Fin.ext hi.2.2)
        · rw [hσC_A_miss d i hi, hσC_A_miss d i hi]
      · rfl
    | inB s i =>
      cases s
      · by_cases hi : 1 ≤ i.1 ∧ i.1 ≤ h - 3 ∧ d.1 = i.1
        · rw [hσC_B_hit d i hi.1 hi.2.1 hi.2.2, hσC_b1 d (by omega)]
          exact congrArg (EvenVert.inB false) (Fin.ext hi.2.2)
        · rw [hσC_B_miss d i hi, hσC_B_miss d i hi]
      · rfl
  have hσN_disj : ∀ i₁ i₂ p q, p ≠ q → σNear i₁ p = q → σNear i₂ p = q → i₁ = i₂ := by
    intro i₁ i₂ p q hpq h1 h2
    cases p with
    | c | x | inA _ _ | inB _ _ => exact absurd h1 hpq
    | a => exact (EvenVert.inC.inj (h1.trans h2.symm)).2
    | b => exact (EvenVert.inC.inj (h1.trans h2.symm)).2
    | inC s j =>
      cases s <;> dsimp only [σNear] at h1 h2 <;> split_ifs at h1 with hj1 <;>
        split_ifs at h2 with hj2
      · exact hj1.symm.trans hj2
      · cases h1.trans h2.symm
      · cases h1.trans h2.symm
      · have hj := (EvenVert.inC.inj (h1.trans h2.symm)).2
        have hne : j ≠ ν i₁ j := (hν_ne hj1).symm
        exact hν_disj i₁ i₂ j (ν i₁ j) hne rfl hj.symm
      · exact hj1.symm.trans hj2
      · cases h1.trans h2.symm
      · cases h1.trans h2.symm
      · have hj := (EvenVert.inC.inj (h1.trans h2.symm)).2
        have hne : j ≠ ν i₁ j := (hν_ne hj1).symm
        exact hν_disj i₁ i₂ j (ν i₁ j) hne rfl hj.symm
  have hσC_disj : ∀ d₁ d₂ p q, p ≠ q → σCross d₁ p = q → σCross d₂ p = q → d₁ = d₂ := by
    intro d₁ d₂ p q hpq h1 h2
    have := d₁.isLt; have := d₂.isLt
    cases p with
    | c | x => exact absurd h1 hpq
    | inC s j =>
      cases s <;> dsimp only [σCross] at h1 h2
      · have hj := (EvenVert.inC.inj (h1.trans h2.symm)).2
        exact Fin.ext
          (by have := congrArg Fin.val (add_left_cancel hj); simp [shift] at this; omega)
      · have hj := (EvenVert.inC.inj (h1.trans h2.symm)).2
        have hs : shift d₁ = shift d₂ := by
          calc shift d₁ = j - (j - shift d₁) := (sub_sub_cancel j (shift d₁)).symm
            _ = j - (j - shift d₂) := by rw [hj]
            _ = shift d₂ := sub_sub_cancel j (shift d₂)
        exact Fin.ext (by have := congrArg Fin.val hs; simp [shift] at this; omega)
    | a =>
      dsimp only [σCross] at h1 h2; split_ifs at h1 with hd1 <;> split_ifs at h2 with hd2
      · exact Fin.ext (hd1.trans hd2.symm)
      · cases h1.trans h2.symm
      · cases h1.trans h2.symm
      · have hv := congrArg Fin.val (EvenVert.inA.inj (h1.trans h2.symm)).2
        exact Fin.ext (by simpa using hv)
    | b =>
      dsimp only [σCross] at h1 h2; split_ifs at h1 with hd1 <;> split_ifs at h2 with hd2
      · exact Fin.ext (hd1.trans hd2.symm)
      · cases h1.trans h2.symm
      · cases h1.trans h2.symm
      · have hv := congrArg Fin.val (EvenVert.inB.inj (h1.trans h2.symm)).2
        exact Fin.ext (by simpa using hv)
    | inA s i =>
      cases s
      · dsimp only [σCross] at h1 h2; split_ifs at h1 with hi1 <;> split_ifs at h2 with hi2
        · exact Fin.ext (hi1.2.2.trans hi2.2.2.symm)
        · exact absurd h2 hpq
        · exact absurd h1 hpq
        · exact absurd h1 hpq
      · exact absurd (by simpa [σCross] using h1) hpq
    | inB s i =>
      cases s
      · dsimp only [σCross] at h1 h2; split_ifs at h1 with hi1 <;> split_ifs at h2 with hi2
        · exact Fin.ext (hi1.2.2.trans hi2.2.2.symm)
        · exact absurd h2 hpq
        · exact absurd h1 hpq
        · exact absurd h1 hpq
      · exact absurd (by simpa [σCross] using h1) hpq
  refine ⟨σNear, σCross, hσN_invol, hσC_invol, hσN_disj, hσC_disj,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i s j h'
    cases s <;> by_cases hj : j = i <;> simp only [σNear, hj, ↓reduceIte] at h'
    · cases h'
    · exact hν_ne hj (EvenVert.inC.inj h').2
    · cases h'
    · exact hν_ne hj (EvenVert.inC.inj h').2
  · intro d s j h'; cases s <;> simp [σCross] at h'
  · intro i p q hpq h1
    cases p with
    | c | x | inA _ _ | inB _ _ => exact absurd h1 hpq
    | a => exact Or.inr <| Or.inr ⟨i, by rw [← h1]⟩
    | b => exact Or.inr <| Or.inl ⟨i, by rw [← h1]⟩
    | inC s j =>
      cases s <;> dsimp only [σNear] at h1 <;> split_ifs at h1 with hj
      · exact Or.inr <| Or.inl ⟨j, by rw [← h1, Sym2.eq_swap]⟩
      · exact Or.inl ⟨false, j, ν i j, (hν_ne hj).symm, by rw [← h1]⟩
      · exact Or.inr <| Or.inr ⟨j, by rw [← h1, Sym2.eq_swap]⟩
      · exact Or.inl ⟨true, j, ν i j, (hν_ne hj).symm, by rw [← h1]⟩
  · intro d p q hpq h1
    have hdlt := d.isLt
    cases p with
    | c | x => exact absurd h1 hpq
    | inC s j =>
      cases s <;> dsimp only [σCross] at h1
      · have hsub : ((j + shift d) - j).1 = d.1 + 1 := by rw [add_sub_cancel_left]
        exact Or.inl ⟨j, j + shift d, by omega, by omega, by rw [← h1]⟩
      · have hsub : (j - (j - shift d)).1 = d.1 + 1 := by rw [sub_sub_cancel]
        exact Or.inl ⟨j - shift d, j, by omega, by omega, by rw [← h1, Sym2.eq_swap]⟩
    | a =>
      dsimp only [σCross] at h1; split_ifs at h1 with hd
      · exact Or.inr <| Or.inl (by rw [← h1])
      · refine Or.inr <| Or.inr <| Or.inl ⟨⟨d.1 - 1, by omega⟩, ?_⟩
        rw [← h1]
        exact congrArg (fun i' ↦ s(EvenVert.a, EvenVert.inA false i'))
          (Fin.ext (by change d.1 = (d.1 - 1) + 1; omega))
    | b =>
      dsimp only [σCross] at h1; split_ifs at h1 with hd
      · exact Or.inr <| Or.inl (by rw [← h1, Sym2.eq_swap])
      · refine Or.inr <| Or.inr <| Or.inr ⟨⟨d.1 - 1, by omega⟩, ?_⟩
        rw [← h1]
        exact congrArg (fun i' ↦ s(EvenVert.b, EvenVert.inB false i'))
          (Fin.ext (by change d.1 = (d.1 - 1) + 1; omega))
    | inA s i =>
      have := i.isLt
      cases s
      · dsimp only [σCross] at h1; split_ifs at h1 with hi
        · refine Or.inr <| Or.inr <| Or.inl ⟨⟨i.1 - 1, by omega⟩, ?_⟩
          rw [← h1, Sym2.eq_swap]
          exact congrArg (fun i' ↦ s(EvenVert.a, EvenVert.inA false i'))
            (Fin.ext (by change i.1 = (i.1 - 1) + 1; omega))
        · exact absurd h1 hpq
      · exact absurd (by simpa [σCross] using h1) hpq
    | inB s i =>
      have := i.isLt
      cases s
      · dsimp only [σCross] at h1; split_ifs at h1 with hi
        · refine Or.inr <| Or.inr <| Or.inr ⟨⟨i.1 - 1, by omega⟩, ?_⟩
          rw [← h1, Sym2.eq_swap]
          exact congrArg (fun i' ↦ s(EvenVert.b, EvenVert.inB false i'))
            (Fin.ext (by change i.1 = (i.1 - 1) + 1; omega))
        · exact absurd h1 hpq
      · exact absurd (by simpa [σCross] using h1) hpq
  · intro s j₁ j₂ hne
    obtain ⟨i, hi⟩ := hν_cov j₁ j₂ hne
    have hj : j₁ ≠ i := fun h' ↦ by subst h'; simp only [ν, ↓reduceDIte] at hi; exact hne hi
    cases s <;> exact ⟨i, by simp [σNear, hj, hi]⟩
  · intro j; exact ⟨j, rfl⟩
  · intro j; exact ⟨j, rfl⟩
  · intro j₁ j₂ h1 h2
    have hlt := (j₂ - j₁).isLt
    refine ⟨⟨(j₂ - j₁).1 - 1, by omega⟩, ?_⟩
    have hsh : j₁ + shift ⟨(j₂ - j₁).1 - 1, by omega⟩ = j₂ := by
      have hs : shift ⟨(j₂ - j₁).1 - 1, by omega⟩ = j₂ - j₁ := Fin.ext (by
        simp [shift]; omega)
      rw [hs, add_sub_cancel]
    simp [σCross, hsh]
  · exact ⟨⟨0, by omega⟩, by simp [σCross]⟩
  · intro d'
    have := d'.isLt
    refine ⟨⟨d'.1 + 1, by omega⟩, ?_⟩
    rw [hσC_a1 ⟨d'.1 + 1, by omega⟩ (by simp)]
    exact congrArg (EvenVert.inA false) (Fin.ext rfl)
  · intro d'
    have := d'.isLt
    refine ⟨⟨d'.1 + 1, by omega⟩, ?_⟩
    rw [hσC_b1 ⟨d'.1 + 1, by omega⟩ (by simp)]
    exact congrArg (EvenVert.inB false) (Fin.ext rfl)

end SCConstruction

end Papers.arxiv_2610_21036
