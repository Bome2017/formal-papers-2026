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

public import Papers.arxiv_2610_21036.ConstructionTools

import PaperLib.Combinatorics.EdgeColoring.Factorization
import Mathlib.Tactic.FinCases

/-!
# Types and Auxiliary-Vertex One-Factorizations for Construction II (`arXiv:2610.21036`)

Explicit vertex/color/leaf-role indexing for Construction II (`\label{c-even-leaves}`,
Section 3.3) of Jiangxu Kong, "Linear bounds for rich-neighbor edge-colorings" (`arXiv:2610.21036`),
together with the auxiliary-vertex `1`-factorization modification (`S_A`, `S_B`), formalized under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_21036

/-! ### 1. Explicit Vertex, Color, Family, and Leaf-Role Types for Construction II -/

section Types

/-- Explicit vertex type of order `6h = 3k` for Construction II (`k = 2h`, `h ≥ 3` odd). -/
inductive EvenVert (h : ℕ) : Type
  | a | b | c | x
  | inA (s : Bool) (i : Fin (h - 1))
  | inB (s : Bool) (i : Fin (h - 1))
  | inC (s : Bool) (j : Fin h)
  deriving DecidableEq

/-- Canonical ordering rank on `EvenVert h` for symmetric family assignment. -/
@[expose] def EvenVert.rank {h : ℕ} : EvenVert h → ℕ
  | .a => 0 | .b => 1 | .c => 2 | .x => 3
  | .inA _ _ => 4 | .inB _ _ => 5 | .inC _ _ => 6

@[simp] theorem EvenVert.rank_a {h : ℕ} : (EvenVert.a (h := h)).rank = 0 := rfl
@[simp] theorem EvenVert.rank_b {h : ℕ} : (EvenVert.b (h := h)).rank = 1 := rfl
@[simp] theorem EvenVert.rank_c {h : ℕ} : (EvenVert.c (h := h)).rank = 2 := rfl
@[simp] theorem EvenVert.rank_x {h : ℕ} : (EvenVert.x (h := h)).rank = 3 := rfl
@[simp] theorem EvenVert.rank_inA {h : ℕ} (s : Bool) (i : Fin (h - 1)) :
    (EvenVert.inA s i).rank = 4 := rfl
@[simp] theorem EvenVert.rank_inB {h : ℕ} (s : Bool) (i : Fin (h - 1)) :
    (EvenVert.inB s i).rank = 5 := rfl
@[simp] theorem EvenVert.rank_inC {h : ℕ} (s : Bool) (j : Fin h) :
    (EvenVert.inC s j).rank = 6 := rfl

instance instFintypeEvenVert (h : ℕ) : Fintype (EvenVert h) :=
  Fintype.ofEquiv
    (Fin 4 ⊕ (Bool × Fin (h - 1)) ⊕ (Bool × Fin (h - 1)) ⊕ (Bool × Fin h))
    { toFun := fun
        | .inl 0 => .a | .inl 1 => .b | .inl 2 => .c | .inl 3 => .x
        | .inr (.inl (s, i)) => .inA s i
        | .inr (.inr (.inl (s, i))) => .inB s i
        | .inr (.inr (.inr (s, j))) => .inC s j
      invFun := fun
        | .a => .inl 0 | .b => .inl 1 | .c => .inl 2 | .x => .inl 3
        | .inA s i => .inr (.inl (s, i))
        | .inB s i => .inr (.inr (.inl (s, i)))
        | .inC s j => .inr (.inr (.inr (s, j)))
      left_inv := fun q ↦ by
        rcases q with q | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
        · fin_cases q <;> rfl
        · rfl
        · rfl
        · rfl
      right_inv := fun p ↦ by cases p <;> rfl }

/-- Order of `EvenVert h` for `1 ≤ h`: `6 * h`. -/
theorem card_evenVert {h : ℕ} (hh : 1 ≤ h) : Fintype.card (EvenVert h) = 6 * h := by
  let e :
      EvenVert h ≃
        Fin 4 ⊕ (Bool × Fin (h - 1)) ⊕ (Bool × Fin (h - 1)) ⊕ (Bool × Fin h) :=
    { toFun := fun
        | .a => .inl 0 | .b => .inl 1 | .c => .inl 2 | .x => .inl 3
        | .inA s i => .inr (.inl (s, i))
        | .inB s i => .inr (.inr (.inl (s, i)))
        | .inC s j => .inr (.inr (.inr (s, j)))
      invFun := fun
        | .inl 0 => .a | .inl 1 => .b | .inl 2 => .c | .inl 3 => .x
        | .inr (.inl (s, i)) => .inA s i
        | .inr (.inr (.inl (s, i))) => .inB s i
        | .inr (.inr (.inr (s, j))) => .inC s j
      left_inv := fun p ↦ by cases p <;> rfl
      right_inv := fun q ↦ by
        rcases q with q | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
        · fin_cases q <;> rfl
        · rfl
        · rfl
        · rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  omega

/-- Palette family labels for Construction II (`Table c-tab-families`). -/
inductive EvenColorFamily : Type
  | pab | pac | pbc | sa | sb | scNear | scCross | o
  deriving DecidableEq

instance instFintypeEvenColorFamily : Fintype EvenColorFamily :=
  Fintype.ofEquiv (Fin 8)
    { toFun := fun
        | 0 => .pab | 1 => .pac | 2 => .pbc | 3 => .sa
        | 4 => .sb | 5 => .scNear | 6 => .scCross | 7 => .o
      invFun := fun
        | .pab => 0 | .pac => 1 | .pbc => 2 | .sa => 3
        | .sb => 4 | .scNear => 5 | .scCross => 6 | .o => 7
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun f ↦ by cases f <;> rfl }

/-- Explicit color type of size `12h - 3 = 6k - 3` for Construction II (`k = 2h`). -/
inductive EvenColor (h : ℕ) : Type
  | pab (t : Fin (2 * h - 1))
  | pac (t : Bool × Fin h)
  | pbc (t : Bool × Fin h)
  | sa (t : Fin (2 * h - 1))
  | sb (t : Fin (2 * h - 1))
  | scNear (i : Fin h)
  | scCross (d : Fin (h - 2))
  | o (t : Fin 2)
  deriving DecidableEq

/-- Family label of a color in `EvenColor h`. -/
@[expose] def EvenColor.family {h : ℕ} : EvenColor h → EvenColorFamily
  | .pab _ => .pab | .pac _ => .pac | .pbc _ => .pbc | .sa _ => .sa
  | .sb _ => .sb | .scNear _ => .scNear | .scCross _ => .scCross | .o _ => .o

@[simp] theorem EvenColor.family_pab {h : ℕ} (t : Fin (2 * h - 1)) :
    (EvenColor.pab t).family = .pab := rfl
@[simp] theorem EvenColor.family_pac {h : ℕ} (t : Bool × Fin h) :
    (EvenColor.pac t).family = .pac := rfl
@[simp] theorem EvenColor.family_pbc {h : ℕ} (t : Bool × Fin h) :
    (EvenColor.pbc t).family = .pbc := rfl
@[simp] theorem EvenColor.family_sa {h : ℕ} (t : Fin (2 * h - 1)) :
    (EvenColor.sa t).family = .sa := rfl
@[simp] theorem EvenColor.family_sb {h : ℕ} (t : Fin (2 * h - 1)) :
    (EvenColor.sb t).family = .sb := rfl
@[simp] theorem EvenColor.family_scNear {h : ℕ} (i : Fin h) :
    (EvenColor.scNear i).family = .scNear := rfl
@[simp] theorem EvenColor.family_scCross {h : ℕ} (d : Fin (h - 2)) :
    (EvenColor.scCross d).family = .scCross := rfl
@[simp] theorem EvenColor.family_o {h : ℕ} (t : Fin 2) :
    (EvenColor.o (h := h) t).family = .o := rfl

instance instFintypeEvenColor (h : ℕ) : Fintype (EvenColor h) :=
  Fintype.ofEquiv
    ((Fin (2 * h - 1) ⊕ (Bool × Fin h) ⊕ (Bool × Fin h) ⊕ Fin (2 * h - 1)) ⊕
      (Fin (2 * h - 1) ⊕ Fin h ⊕ Fin (h - 2) ⊕ Fin 2))
    { toFun := fun
        | .inl (.inl t) => .pab t | .inl (.inr (.inl t)) => .pac t
        | .inl (.inr (.inr (.inl t))) => .pbc t | .inl (.inr (.inr (.inr t))) => .sa t
        | .inr (.inl t) => .sb t | .inr (.inr (.inl i)) => .scNear i
        | .inr (.inr (.inr (.inl d))) => .scCross d | .inr (.inr (.inr (.inr t))) => .o t
      invFun := fun
        | .pab t => .inl (.inl t) | .pac t => .inl (.inr (.inl t))
        | .pbc t => .inl (.inr (.inr (.inl t))) | .sa t => .inl (.inr (.inr (.inr t)))
        | .sb t => .inr (.inl t) | .scNear i => .inr (.inr (.inl i))
        | .scCross d => .inr (.inr (.inr (.inl d))) | .o t => .inr (.inr (.inr (.inr t)))
      left_inv := fun q ↦ by rcases q with (q | q | q | q) | (q | q | q | q) <;> rfl
      right_inv := fun γ ↦ by cases γ <;> rfl }

/-- Cardinality of each family in `EvenColor h`. -/
@[expose] def evenFamCard (h : ℕ) : EvenColorFamily → ℕ
  | .pab => 2 * h - 1 | .pac => 2 * h | .pbc => 2 * h | .sa => 2 * h - 1
  | .sb => 2 * h - 1 | .scNear => h | .scCross => h - 2 | .o => 2

@[simp] theorem evenFamCard_pab (h : ℕ) : evenFamCard h .pab = 2 * h - 1 := rfl
@[simp] theorem evenFamCard_pac (h : ℕ) : evenFamCard h .pac = 2 * h := rfl
@[simp] theorem evenFamCard_pbc (h : ℕ) : evenFamCard h .pbc = 2 * h := rfl
@[simp] theorem evenFamCard_sa (h : ℕ) : evenFamCard h .sa = 2 * h - 1 := rfl
@[simp] theorem evenFamCard_sb (h : ℕ) : evenFamCard h .sb = 2 * h - 1 := rfl
@[simp] theorem evenFamCard_scNear (h : ℕ) : evenFamCard h .scNear = h := rfl
@[simp] theorem evenFamCard_scCross (h : ℕ) : evenFamCard h .scCross = h - 2 := rfl
@[simp] theorem evenFamCard_o (h : ℕ) : evenFamCard h .o = 2 := rfl

private lemma card_fiber_evenFamily (h : ℕ) (f : EvenColorFamily) :
    (Finset.univ.filter fun γ : EvenColor h ↦ γ.family = f).card = evenFamCard h f := by
  cases f
  · rw [show Finset.univ.filter (fun γ : EvenColor h ↦ γ.family = .pab) =
        Finset.univ.image EvenColor.pab from by ext γ; cases γ <;> simp,
      Finset.card_image_of_injective _ (fun _ _ h' ↦ EvenColor.pab.inj h'), Finset.card_univ,
      Fintype.card_fin]; rfl
  · rw [show Finset.univ.filter (fun γ : EvenColor h ↦ γ.family = .pac) =
        Finset.univ.image EvenColor.pac from by ext γ; cases γ <;> simp,
      Finset.card_image_of_injective _ (fun _ _ h' ↦ EvenColor.pac.inj h'), Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; rfl
  · rw [show Finset.univ.filter (fun γ : EvenColor h ↦ γ.family = .pbc) =
        Finset.univ.image EvenColor.pbc from by ext γ; cases γ <;> simp,
      Finset.card_image_of_injective _ (fun _ _ h' ↦ EvenColor.pbc.inj h'), Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; rfl
  · rw [show Finset.univ.filter (fun γ : EvenColor h ↦ γ.family = .sa) =
        Finset.univ.image EvenColor.sa from by ext γ; cases γ <;> simp,
      Finset.card_image_of_injective _ (fun _ _ h' ↦ EvenColor.sa.inj h'), Finset.card_univ,
      Fintype.card_fin]; rfl
  · rw [show Finset.univ.filter (fun γ : EvenColor h ↦ γ.family = .sb) =
        Finset.univ.image EvenColor.sb from by ext γ; cases γ <;> simp,
      Finset.card_image_of_injective _ (fun _ _ h' ↦ EvenColor.sb.inj h'), Finset.card_univ,
      Fintype.card_fin]; rfl
  · rw [show Finset.univ.filter (fun γ : EvenColor h ↦ γ.family = .scNear) =
        Finset.univ.image EvenColor.scNear from by ext γ; cases γ <;> simp,
      Finset.card_image_of_injective _ (fun _ _ h' ↦ EvenColor.scNear.inj h'), Finset.card_univ,
      Fintype.card_fin]; rfl
  · rw [show Finset.univ.filter (fun γ : EvenColor h ↦ γ.family = .scCross) =
        Finset.univ.image EvenColor.scCross from by ext γ; cases γ <;> simp,
      Finset.card_image_of_injective _ (fun _ _ h' ↦ EvenColor.scCross.inj h'), Finset.card_univ,
      Fintype.card_fin]; rfl
  · rw [show Finset.univ.filter (fun γ : EvenColor h ↦ γ.family = .o) =
        Finset.univ.image EvenColor.o from by ext γ; cases γ <;> simp,
      Finset.card_image_of_injective _ (fun _ _ h' ↦ EvenColor.o.inj h'), Finset.card_univ,
      Fintype.card_fin]; rfl

/-- Filtered family cardinality formula on `EvenColor h`. -/
theorem card_filter_evenFamily {h : ℕ} (p : EvenColorFamily → Prop) [DecidablePred p] :
    (Finset.univ.filter fun γ : EvenColor h ↦ p γ.family).card =
      ∑ f : EvenColorFamily, if p f then evenFamCard h f else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := EvenColor.family) (t := Finset.univ.filter p)
      (fun γ hγ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hγ).2⟩)]
  have hsum : ∑ f ∈ Finset.univ.filter p,
      ((Finset.univ.filter fun γ : EvenColor h ↦ p γ.family).filter
        fun γ ↦ γ.family = f).card =
      ∑ f ∈ Finset.univ.filter p, evenFamCard h f := by
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    rw [show (Finset.univ.filter fun γ : EvenColor h ↦ p γ.family).filter (fun γ ↦ γ.family = f) =
        Finset.univ.filter fun γ : EvenColor h ↦ γ.family = f from by
      ext γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h' ▸ (Finset.mem_filter.mp hf).2, h'⟩⟩]
    exact card_fiber_evenFamily h f
  rw [hsum, Finset.sum_filter]

/-- Unrolling of sums over `EvenColorFamily`. -/
theorem sum_evenColorFamily (g : EvenColorFamily → ℕ) :
    ∑ f : EvenColorFamily, g f =
      g .pab + g .pac + g .pbc + g .sa + g .sb + g .scNear + g .scCross + g .o := by
  let e : EvenColorFamily ≃ Fin 8 :=
    { toFun := fun
        | .pab => 0 | .pac => 1 | .pbc => 2 | .sa => 3
        | .sb => 4 | .scNear => 5 | .scCross => 6 | .o => 7
      invFun := fun
        | 0 => .pab | 1 => .pac | 2 => .pbc | 3 => .sa
        | 4 => .sb | 5 => .scNear | 6 => .scCross | 7 => .o
      left_inv := fun f ↦ by cases f <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e.symm g, Fin.sum_univ_eight]
  simp only [e, Equiv.coe_fn_symm_mk]

/-- Total cardinality of `EvenColor h` for `3 ≤ h`: `12 * h - 3`. -/
theorem card_evenColor {h : ℕ} (hh : 3 ≤ h) : Fintype.card (EvenColor h) = 12 * h - 3 := by
  have huniv : (Finset.univ : Finset (EvenColor h)) =
      Finset.univ.filter fun γ : EvenColor h ↦ (fun _ : EvenColorFamily ↦ True) γ.family := by simp
  rw [← Finset.card_univ, huniv, card_filter_evenFamily (fun _ ↦ True), sum_evenColorFamily]
  simp only [↓reduceIte, evenFamCard_pab, evenFamCard_pac, evenFamCard_pbc, evenFamCard_sa,
    evenFamCard_sb, evenFamCard_scNear, evenFamCard_scCross, evenFamCard_o]
  omega

/-- Role of each leaf index in `A` or `B` for Construction II (`O`, `P_BC`/`P_AC`, or `S_C`). -/
inductive EvenLeafRole (h : ℕ) : Type
  | ofO | ofP (j : Fin h) | ofSC (d : Fin (h - 3))
  deriving DecidableEq

/-- Assigns a role in `EvenLeafRole h` to each `(s, i) : Bool × Fin (h - 1)` when `3 ≤ h`. -/
@[expose] def evenLeafRole {h : ℕ} (hh : 3 ≤ h) : Bool × Fin (h - 1) → EvenLeafRole h
  | (true, i) => .ofP ⟨i.1, by have := i.isLt; omega⟩
  | (false, i) =>
    if h0 : i.1 = 0 then .ofP ⟨h - 1, by omega⟩
    else if hl : i.1 = h - 2 then .ofO
    else .ofSC ⟨i.1 - 1, by have := i.isLt; omega⟩

/-- Chosen `Bool × Fin (h - 1)` index representing `ofP j`. -/
@[expose] def chosenIdx {h : ℕ} (hh : 3 ≤ h) (j : Fin h) : Bool × Fin (h - 1) :=
  if hj : j.1 < h - 1 then (true, ⟨j.1, hj⟩) else (false, ⟨0, by omega⟩)

/-- Chosen `Bool × Fin (h - 1)` index representing `ofO`. -/
@[expose] def uStarIdx {h : ℕ} (hh : 3 ≤ h) : Bool × Fin (h - 1) :=
  (false, ⟨h - 2, by omega⟩)

/-- Chosen `Bool × Fin (h - 1)` index representing `ofSC d`. -/
@[expose] def unusedIdx {h : ℕ} (hh : 3 ≤ h) (d : Fin (h - 3)) : Bool × Fin (h - 1) :=
  (false, ⟨d.1 + 1, by have := d.isLt; omega⟩)

theorem chosenIdx_inj {h : ℕ} (hh : 3 ≤ h) : Function.Injective (chosenIdx hh) := by
  intro j₁ j₂ heq
  by_cases h1 : j₁.1 < h - 1 <;> by_cases h2 : j₂.1 < h - 1
  · simp only [chosenIdx, h1, h2, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff] at heq
    exact Fin.ext heq.2
  · simp [chosenIdx, h1, h2] at heq
  · simp [chosenIdx, h1, h2] at heq
  · have := j₁.isLt; have := j₂.isLt; exact Fin.ext (by omega)

@[simp]
theorem evenLeafRole_chosenIdx {h : ℕ} (hh : 3 ≤ h) (j : Fin h) :
    evenLeafRole hh (chosenIdx hh j) = .ofP j := by
  dsimp only [chosenIdx]
  split_ifs with hj
  · rfl
  · have := j.isLt; simp only [evenLeafRole, ↓reduceDIte]
    exact congrArg EvenLeafRole.ofP (Fin.ext (by dsimp only; omega))

@[simp]
theorem evenLeafRole_uStarIdx {h : ℕ} (hh : 3 ≤ h) :
    evenLeafRole hh (uStarIdx hh) = .ofO := by
  have hne : h - 2 ≠ 0 := by omega
  simp only [uStarIdx, evenLeafRole, hne, ↓reduceDIte]

@[simp]
theorem evenLeafRole_unusedIdx {h : ℕ} (hh : 3 ≤ h) (d : Fin (h - 3)) :
    evenLeafRole hh (unusedIdx hh d) = .ofSC d := by
  have h1 : d.1 + 1 ≠ 0 := by omega
  have h2 : d.1 + 1 ≠ h - 2 := by have := d.isLt; omega
  simp only [unusedIdx, evenLeafRole, h1, h2, ↓reduceDIte]
  exact congrArg EvenLeafRole.ofSC (Fin.ext (by dsimp only; omega))

theorem evenLeafRole_eq_ofO_iff {h : ℕ} (hh : 3 ≤ h) {s : Bool} {i : Fin (h - 1)} :
    evenLeafRole hh (s, i) = .ofO ↔ (s, i) = uStarIdx hh := by
  refine ⟨fun hr ↦ ?_, fun h' ↦ h' ▸ evenLeafRole_uStarIdx hh⟩
  cases s with
  | true => simp [evenLeafRole] at hr
  | false =>
    dsimp only [evenLeafRole] at hr
    by_cases h0 : i.1 = 0
    · simp [h0] at hr
    · by_cases hl : i.1 = h - 2
      · exact Prod.ext rfl (Fin.ext hl)
      · simp [h0, hl] at hr

theorem evenLeafRole_eq_ofP_iff {h : ℕ} (hh : 3 ≤ h) {s : Bool} {i : Fin (h - 1)} {j : Fin h} :
    evenLeafRole hh (s, i) = .ofP j ↔ (s, i) = chosenIdx hh j := by
  refine ⟨fun hr ↦ ?_, fun h' ↦ h' ▸ evenLeafRole_chosenIdx hh j⟩
  cases s with
  | true =>
    simp only [evenLeafRole, EvenLeafRole.ofP.injEq] at hr
    subst hr
    simp [chosenIdx, i.2]
  | false =>
    dsimp only [evenLeafRole] at hr
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceDIte, EvenLeafRole.ofP.injEq] at hr
      have hj : j.1 = h - 1 := congrArg Fin.val hr.symm
      have hnot : ¬ j.1 < h - 1 := by omega
      simp only [chosenIdx, hnot, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext h0)
    · by_cases hl : i.1 = h - 2
      · simp only [h0, ↓reduceDIte] at hr; simp only [hl, ↓reduceDIte] at hr; cases hr
      · simp only [h0, ↓reduceDIte] at hr; simp only [hl, ↓reduceDIte] at hr; cases hr

theorem evenLeafRole_eq_ofSC_iff {h : ℕ} (hh : 3 ≤ h) {s : Bool} {i : Fin (h - 1)}
    {d : Fin (h - 3)} :
    evenLeafRole hh (s, i) = .ofSC d ↔ (s, i) = unusedIdx hh d := by
  refine ⟨fun hr ↦ ?_, fun h' ↦ h' ▸ evenLeafRole_unusedIdx hh d⟩
  cases s with
  | true => simp [evenLeafRole] at hr
  | false =>
    dsimp only [evenLeafRole] at hr
    by_cases h0 : i.1 = 0
    · simp [h0] at hr
    · by_cases hl : i.1 = h - 2
      · simp only [h0, ↓reduceDIte] at hr; simp only [hl, ↓reduceDIte] at hr; cases hr
      · simp only [h0, ↓reduceDIte] at hr
        simp only [hl, ↓reduceDIte, EvenLeafRole.ofSC.injEq] at hr
        have hd : i.1 - 1 = d.1 := congrArg Fin.val hr
        have hi : i.1 = d.1 + 1 := by omega
        exact Prod.ext rfl (Fin.ext hi)

end Types

/-! ### 2. Auxiliary-Vertex 1-Factorization Modification (`S_A`, `S_B`) -/

section StarEven

/-- Domain of the auxiliary-vertex `1`-factorization modification for `S_A` and `S_B`. -/
inductive EvenStarDom (h : ℕ) : Type
  | z | c | x | L (s : Bool) (i : Fin (h - 1)) | C (j : Fin h)
  deriving DecidableEq

/-- Auxiliary-vertex `1`-factorization modification on `EvenStarDom h` (`1 ≤ h`). -/
theorem exists_evenStarMatching {h : ℕ} (hh : 1 ≤ h) :
    ∃ σ : Fin (2 * h - 1) → EvenStarDom h → EvenStarDom h,
      (∀ t, Function.Involutive (σ t)) ∧
      (∀ t₁ t₂ d₁ d₂, d₁ ≠ d₂ → σ t₁ d₁ = d₂ → σ t₂ d₁ = d₂ → t₁ = t₂) ∧
      (∀ t s i, σ t (.L s i) ≠ .L s i) ∧
      (∀ t, σ t .c ≠ .c) ∧
      (∀ t d₁ d₂, d₁ ≠ d₂ → σ t d₁ = d₂ →
        (∃ s₁ i₁ s₂ i₂, (s₁, i₁) ≠ (s₂, i₂) ∧ s(d₁, d₂) = s(.L s₁ i₁, .L s₂ i₂)) ∨
        (∃ s i, s(d₁, d₂) = s(.z, .L s i)) ∨
        (∃ i, s(d₁, d₂) = s(.c, .L false i)) ∨
        (∃ i, s(d₁, d₂) = s(.x, .L true i)) ∨
        s(d₁, d₂) = s(.z, .x) ∨
        (∃ j, s(d₁, d₂) = s(.c, .C j))) ∧
      (∀ s₁ i₁ s₂ i₂, (s₁, i₁) ≠ (s₂, i₂) → ∃ t, σ t (.L s₁ i₁) = .L s₂ i₂) ∧
      (∀ s i, ∃ t, σ t .z = .L s i) ∧
      (∀ i, ∃ t, σ t .c = .L false i) ∧
      (∀ i, ∃ t, σ t .x = .L true i) ∧
      (∃ t, σ t .z = .x) ∧
      (∀ j, ∃ t, σ t .c = .C j) := by
  classical
  let W := Option (Unit ⊕ (Bool × Fin (h - 1)))
  have hcardW : Fintype.card W = 2 * h := by
    simp only [W, Fintype.card_option, Fintype.card_sum, Fintype.card_unit,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  obtain ⟨H₀, hH₀⟩ := SimpleGraph.exists_isKFactorization_top_of_even_card (V := W) ⟨h, by omega⟩
  let eF : Fin (2 * h - 1) ≃ Fin (Fintype.card W - 1) := Fin.castOrderIso (by omega) |>.toEquiv
  let H : Fin (2 * h - 1) → SimpleGraph W := fun t ↦ H₀ (eF t)
  have hH : (⊤ : SimpleGraph W).IsKFactorization 1 H := hH₀.comp_equiv eF
  have hfac : ∀ t, ∃ μ : W → W, ∃ hμ : (⊤ : SimpleGraph W).IsOneFactor μ, hμ.toSimpleGraph = H t :=
    fun t ↦ SimpleGraph.isKFactor_one_iff_exists_isOneFactor.mp (hH.isKFactor t)
  let μ₀ : Fin (2 * h - 1) → W → W := fun t ↦ (hfac t).choose
  have hμ_spec : ∀ t, ∃ hμ : (⊤ : SimpleGraph W).IsOneFactor (μ₀ t), hμ.toSimpleGraph = H t :=
    fun t ↦ (hfac t).choose_spec
  have hμ_invol : ∀ t, Function.Involutive (μ₀ t) := fun t ↦ (hμ_spec t).choose.involutive
  have hμ_ne : ∀ t w, μ₀ t w ≠ w := fun t w ↦ (hμ_spec t).choose.ne w
  have hμ_adj : ∀ t u v, (H t).Adj u v ↔ μ₀ t u = v := fun t u v ↦ by
    rw [← (hμ_spec t).choose_spec, SimpleGraph.IsOneFactor.toSimpleGraph_adj]
  have hμ_disj : ∀ t₁ t₂ u v, u ≠ v → μ₀ t₁ u = v → μ₀ t₂ u = v → t₁ = t₂ := by
    intro t₁ t₂ u v _ h1 h2
    by_contra hne
    exact SimpleGraph.disjoint_left.mp (hH.pairwise_disjoint hne) u v
      ((hμ_adj t₁ u v).mpr h1) ((hμ_adj t₂ u v).mpr h2)
  have hμ_cov : ∀ u v : W, u ≠ v → ∃ t, μ₀ t u = v := by
    intro u v huv
    have htop : (⨆ t, H t).Adj u v := by rw [hH.iSup_eq]; exact huv
    rw [SimpleGraph.iSup_adj] at htop
    obtain ⟨t, ht⟩ := htop
    exact ⟨t, (hμ_adj t u v).mp ht⟩
  let P := Unit ⊕ (Bool × Fin (h - 1))
  let partner : Fin (2 * h - 1) → P := fun t ↦
    Option.get (μ₀ t none) (Option.isSome_iff_ne_none.mpr (hμ_ne t none))
  have hpart_eq : ∀ t, μ₀ t none = some (partner t) := fun t ↦ (Option.some_get _).symm
  have hpart_inj : Function.Injective partner := fun t₁ t₂ heq ↦
    hμ_disj t₁ t₂ none (some (partner t₁)) (by simp) (hpart_eq t₁) (heq ▸ hpart_eq t₂)
  have hcardP : Fintype.card (Fin (2 * h - 1)) = Fintype.card P := by
    simp only [P, Fintype.card_fin, Fintype.card_sum, Fintype.card_unit,
      Fintype.card_prod, Fintype.card_bool]
    omega
  let eP : Fin (2 * h - 1) ≃ P :=
    Equiv.ofBijective partner
      ((Fintype.bijective_iff_injective_and_card partner).mpr ⟨hpart_inj, hcardP⟩)
  let tOfC : Fin h → Fin (2 * h - 1) := fun j ↦
    if hj : j.1 = 0 then eP.symm (.inl ())
    else eP.symm (.inr (true, ⟨j.1 - 1, by have := j.isLt; omega⟩))
  let idxC (t : Fin (2 * h - 1)) : Option (Fin h) :=
    match eP t with
    | .inl () => some ⟨0, by omega⟩
    | .inr (true, i) => some ⟨i.1 + 1, by have := i.isLt; omega⟩
    | .inr (false, _) => none
  have htOfC_spec : ∀ j, idxC (tOfC j) = some j := fun j ↦ by
    dsimp only [tOfC, idxC]
    split_ifs with hj
    · simp only [Equiv.apply_symm_apply]; exact congrArg some (Fin.ext hj.symm)
    · simp only [Equiv.apply_symm_apply]; exact congrArg some (Fin.ext (by dsimp only; omega))
  have hidxC_eq : ∀ t j, idxC t = some j ↔ t = tOfC j := fun t j ↦
    ⟨fun h' ↦ by
      dsimp only [idxC, tOfC] at h' ⊢
      cases hpt : eP t with
      | inl u =>
        rw [hpt] at h'; cases h'; simp [eP.eq_symm_apply.mpr hpt]
      | inr p =>
        rcases p with ⟨_ | _, i⟩ <;> rw [hpt] at h'
        · cases h'
        · simp only [Option.some.injEq] at h'
          have hjval : j.1 = i.1 + 1 := congrArg Fin.val h'.symm
          have hj0 : j.1 ≠ 0 := by omega
          simp only [hj0, ↓reduceDIte]
          have hi : (⟨j.1 - 1, by have := j.isLt; omega⟩ : Fin (h - 1)) = i :=
            Fin.ext (by dsimp only; omega)
          rw [hi]; exact eP.eq_symm_apply.mpr hpt
      , fun h' ↦ h' ▸ htOfC_spec j⟩
  let fromP : P → EvenStarDom h
    | .inl () => .z
    | .inr (s, i) => .L s i
  let σ : Fin (2 * h - 1) → EvenStarDom h → EvenStarDom h := fun t d ↦
    match d with
    | .z =>
      match μ₀ t (some (.inl ())) with
      | some u' => fromP u'
      | none => match eP t with | .inr (false, _) => .c | _ => .x
    | .L s i =>
      match μ₀ t (some (.inr (s, i))) with
      | some u' => fromP u'
      | none => match eP t with | .inr (false, _) => .c | _ => .x
    | .c =>
      match eP t with
      | .inr (false, i) => .L false i
      | .inl () => .C ⟨0, by omega⟩
      | .inr (true, i) => .C ⟨i.1 + 1, by have := i.isLt; omega⟩
    | .x =>
      match eP t with
      | .inr (false, _) => .x
      | .inl () => .z
      | .inr (true, i) => .L true i
    | .C j => if t = tOfC j then .c else .C j
  have hσ_fromP : ∀ (t : Fin (2 * h - 1)) (u₀ : P), σ t (fromP u₀) =
      match μ₀ t (some u₀) with
      | some u' => fromP u'
      | none => match eP t with | .inr (false, _) => .c | _ => .x := fun t u₀ ↦ by
    rcases u₀ with ⟨⟩ | ⟨s, i⟩ <;> rfl
  have hσ_z : ∀ (t : Fin (2 * h - 1)), σ t .z =
      match μ₀ t (some (.inl ())) with
      | some u' => fromP u'
      | none => match eP t with | .inr (false, _) => .c | _ => .x := fun _ ↦ rfl
  have hσ_L : ∀ (t : Fin (2 * h - 1)) (s : Bool) (i : Fin (h - 1)), σ t (.L s i) =
      match μ₀ t (some (.inr (s, i))) with
      | some u' => fromP u'
      | none => match eP t with | .inr (false, _) => .c | _ => .x := fun _ _ _ ↦ rfl
  have hσ_c : ∀ (t : Fin (2 * h - 1)), σ t .c =
      match eP t with
      | .inr (false, i) => .L false i
      | .inl () => .C ⟨0, by omega⟩
      | .inr (true, i) => .C ⟨i.1 + 1, by have := i.isLt; omega⟩ := fun _ ↦ rfl
  have hσ_x : ∀ (t : Fin (2 * h - 1)), σ t .x =
      match eP t with
      | .inr (false, _) => .x
      | .inl () => .z
      | .inr (true, i) => .L true i := fun _ ↦ rfl
  have hσ_C : ∀ (t : Fin (2 * h - 1)) (j : Fin h),
      σ t (.C j) = if t = tOfC j then .c else .C j := fun _ _ ↦ rfl
  have heP_none : ∀ (t : Fin (2 * h - 1)) (u₀ : P), μ₀ t (some u₀) = none ↔ eP t = u₀ :=
    fun t u₀ ↦ by
      change μ₀ t (some u₀) = none ↔ partner t = u₀
      refine ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩
      · have h1 : μ₀ t none = some u₀ := by rw [← h', hμ_invol]
        exact Option.some.inj ((hpart_eq t).symm.trans h1)
      · rw [← h', ← hpart_eq, hμ_invol]
  have hσ_invol_fromP : ∀ (t : Fin (2 * h - 1)) (u₀ : P), σ t (σ t (fromP u₀)) = fromP u₀ :=
    fun t u₀ ↦ by
      rw [hσ_fromP t u₀]
      cases hw : μ₀ t (some u₀) with
      | some u' =>
        rw [hσ_fromP t u', show μ₀ t (some u') = some u₀ from by rw [← hw, hμ_invol]]
      | none =>
        have hpt := (heP_none t u₀).mp hw
        cases hpt2 : eP t with
        | inl _ =>
          have hu₀ : u₀ = .inl () := hpt.symm.trans hpt2
          rw [hσ_x, hpt2, hu₀]
        | inr p =>
          rcases p with ⟨_ | _, i⟩
          · have hu₀ : u₀ = .inr (false, i) := hpt.symm.trans hpt2
            rw [hσ_c, hpt2, hu₀]
          · have hu₀ : u₀ = .inr (true, i) := hpt.symm.trans hpt2
            rw [hσ_x, hpt2, hu₀]
  have hσ_invol : ∀ t, Function.Involutive (σ t) := fun t d ↦ by
    cases d with
    | z => exact hσ_invol_fromP t (.inl ())
    | L s i => exact hσ_invol_fromP t (.inr (s, i))
    | c =>
      rw [hσ_c]
      cases hpt : eP t with
      | inl _ =>
        have hc : idxC t = some ⟨0, by omega⟩ := by simp [idxC, hpt]
        have hteq : t = tOfC ⟨0, by omega⟩ := (hidxC_eq t _).mp hc
        rw [hσ_C]; simp only [hteq, ↓reduceIte]
      | inr p =>
        rcases p with ⟨_ | _, i⟩
        · have hnone : μ₀ t (some (.inr (false, i))) = none := (heP_none t _).mpr hpt
          rw [hσ_L, hnone, hpt]
        · have hc : idxC t = some ⟨i.1 + 1, by have := i.isLt; omega⟩ := by simp [idxC, hpt]
          have hteq : t = tOfC ⟨i.1 + 1, by have := i.isLt; omega⟩ := (hidxC_eq t _).mp hc
          rw [hσ_C]; simp only [hteq, ↓reduceIte]
    | x =>
      rw [hσ_x]
      cases hpt : eP t with
      | inl _ =>
        have hnone : μ₀ t (some (.inl ())) = none := (heP_none t _).mpr hpt
        rw [hσ_z, hnone, hpt]
      | inr p =>
        rcases p with ⟨_ | _, i⟩
        · rw [hσ_x, hpt]
        · have hnone : μ₀ t (some (.inr (true, i))) = none := (heP_none t _).mpr hpt
          rw [hσ_L, hnone, hpt]
    | C j =>
      rw [hσ_C]
      split_ifs with ht
      · subst ht
        have hc := htOfC_spec j
        dsimp only [idxC] at hc
        rw [hσ_c]
        cases hpt : eP (tOfC j) with
        | inl _ => rw [hpt] at hc; cases hc; rfl
        | inr p =>
          rcases p with ⟨_ | _, i⟩ <;> rw [hpt] at hc
          · cases hc
          · simp only [Option.some.injEq] at hc
            exact congrArg EvenStarDom.C (Fin.ext (congrArg Fin.val hc))
      · rw [hσ_C]; simp only [ht, ↓reduceIte]
  have hσ_disj_fromP : ∀ t₁ t₂ (u₀ : P) d₂, σ t₁ (fromP u₀) = d₂ → σ t₂ (fromP u₀) = d₂ →
      t₁ = t₂ := fun t₁ t₂ u₀ d₂ h1 h2 ↦ by
    rw [hσ_fromP t₁ u₀] at h1; rw [hσ_fromP t₂ u₀] at h2
    cases hw1 : μ₀ t₁ (some u₀) with
    | some u₁ =>
      cases hw2 : μ₀ t₂ (some u₀) with
      | some u₂ =>
        rw [hw1] at h1; rw [hw2] at h2
        dsimp only at h1 h2
        have hu : u₁ = u₂ := by
          rcases u₁ with ⟨⟩ | ⟨_, _⟩ <;> rcases u₂ with ⟨⟩ | ⟨_, _⟩ <;>
            dsimp only [fromP] at h1 h2
          · rfl
          · exact (by cases h1.trans h2.symm)
          · exact (by cases h1.trans h2.symm)
          · have hl := EvenStarDom.L.inj (h1.trans h2.symm)
            exact congrArg Sum.inr (Prod.ext hl.1 hl.2)
        exact hμ_disj t₁ t₂ (some u₀) (some u₁)
          (fun h ↦ hμ_ne t₁ (some u₀) (hw1.trans h.symm)) hw1 (hu ▸ hw2)
      | none =>
        rw [hw1] at h1; rw [hw2] at h2
        dsimp only at h1 h2
        cases hpt2 : eP t₂ with
        | inl _ =>
          rw [hpt2] at h2
          rcases u₁ with ⟨⟩ | ⟨_, _⟩ <;> dsimp only [fromP] at h1 <;> cases h1.trans h2.symm
        | inr p =>
          rcases p with ⟨_ | _, _⟩ <;> rw [hpt2] at h2 <;>
            (rcases u₁ with ⟨⟩ | ⟨_, _⟩ <;> dsimp only [fromP] at h1 <;> cases h1.trans h2.symm)
    | none =>
      cases hw2 : μ₀ t₂ (some u₀) with
      | some u₂ =>
        rw [hw1] at h1; rw [hw2] at h2
        dsimp only at h1 h2
        cases hpt1 : eP t₁ with
        | inl _ =>
          rw [hpt1] at h1
          rcases u₂ with ⟨⟩ | ⟨_, _⟩ <;> dsimp only [fromP] at h2 <;> cases h1.trans h2.symm
        | inr p =>
          rcases p with ⟨_ | _, _⟩ <;> rw [hpt1] at h1 <;>
            (rcases u₂ with ⟨⟩ | ⟨_, _⟩ <;> dsimp only [fromP] at h2 <;> cases h1.trans h2.symm)
      | none =>
        exact eP.injective (((heP_none t₁ u₀).mp hw1).trans ((heP_none t₂ u₀).mp hw2).symm)
  have hσ_disj : ∀ t₁ t₂ d₁ d₂, d₁ ≠ d₂ → σ t₁ d₁ = d₂ → σ t₂ d₁ = d₂ → t₁ = t₂ := by
    intro t₁ t₂ d₁ d₂ hne h1 h2
    cases d₁ with
    | z => exact hσ_disj_fromP t₁ t₂ (.inl ()) d₂ h1 h2
    | L s i => exact hσ_disj_fromP t₁ t₂ (.inr (s, i)) d₂ h1 h2
    | c =>
      rw [hσ_c] at h1 h2
      cases hpt1 : eP t₁ with
      | inl _ =>
        rw [hpt1] at h1
        cases hpt2 : eP t₂ with
        | inl _ => exact eP.injective (hpt1.trans hpt2.symm)
        | inr p2 =>
          rcases p2 with ⟨_ | _, i2⟩ <;> rw [hpt2] at h2
          · cases h1.trans h2.symm
          · have : i2.1 + 1 = 0 := congrArg Fin.val (EvenStarDom.C.inj (h1.trans h2.symm)).symm
            omega
      | inr p1 =>
        rcases p1 with ⟨_ | _, i1⟩ <;> rw [hpt1] at h1
        · cases hpt2 : eP t₂ with
          | inl _ => rw [hpt2] at h2; cases h1.trans h2.symm
          | inr p2 =>
            rcases p2 with ⟨_ | _, i2⟩ <;> rw [hpt2] at h2
            · have hi := EvenStarDom.L.inj (h1.trans h2.symm)
              exact eP.injective (hpt1.trans (by rw [hpt2, hi.2]))
            · cases h1.trans h2.symm
        · cases hpt2 : eP t₂ with
          | inl _ =>
            rw [hpt2] at h2
            have : i1.1 + 1 = 0 := congrArg Fin.val (EvenStarDom.C.inj (h1.trans h2.symm))
            omega
          | inr p2 =>
            rcases p2 with ⟨_ | _, i2⟩ <;> rw [hpt2] at h2
            · cases h1.trans h2.symm
            · have hi := Fin.ext (by
                have := congrArg Fin.val (EvenStarDom.C.inj (h1.trans h2.symm))
                dsimp only at this; omega : i1.1 = i2.1)
              exact eP.injective (hpt1.trans (by rw [hpt2, hi]))
    | x =>
      rw [hσ_x] at h1 h2
      cases hpt1 : eP t₁ with
      | inl _ =>
        rw [hpt1] at h1
        cases hpt2 : eP t₂ with
        | inl _ => exact eP.injective (hpt1.trans hpt2.symm)
        | inr p2 =>
          rcases p2 with ⟨_ | _, _⟩ <;> rw [hpt2] at h2
          · exact absurd h2 hne
          · cases h1.trans h2.symm
      | inr p1 =>
        rcases p1 with ⟨_ | _, _⟩ <;> rw [hpt1] at h1
        · exact absurd h1 hne
        · cases hpt2 : eP t₂ with
          | inl _ => rw [hpt2] at h2; cases h1.trans h2.symm
          | inr p2 =>
            rcases p2 with ⟨_ | _, i2⟩ <;> rw [hpt2] at h2
            · exact absurd h2 hne
            · have hi := (EvenStarDom.L.inj (h1.trans h2.symm)).2
              exact eP.injective (hpt1.trans (by rw [hpt2, hi]))
    | C j =>
      rw [hσ_C] at h1 h2
      split_ifs at h1 with ht1 <;> split_ifs at h2 with ht2
      · exact ht1.trans ht2.symm
      · exact absurd h2 hne
      · exact absurd h1 hne
      · exact absurd h1 hne
  refine ⟨σ, hσ_invol, hσ_disj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t s i h'
    rw [hσ_L] at h'
    cases hw : μ₀ t (some (.inr (s, i))) with
    | some u' =>
      rw [hw] at h'
      rcases u' with ⟨⟩ | ⟨s', i'⟩
      · cases h'
      · have hs := EvenStarDom.L.inj h'
        exact hμ_ne t (some (.inr (s, i))) (hw.trans (by rw [hs.1, hs.2]))
    | none =>
      rw [hw] at h'
      cases hpt : eP t with
      | inl _ => rw [hpt] at h'; cases h'
      | inr p => rcases p with ⟨_ | _, _⟩ <;> rw [hpt] at h' <;> cases h'
  · intro t h'
    rw [hσ_c] at h'
    cases hpt : eP t with
    | inl _ => rw [hpt] at h'; cases h'
    | inr p => rcases p with ⟨_ | _, _⟩ <;> rw [hpt] at h' <;> cases h'
  · intro t d₁ d₂ hne h1
    cases d₁ with
    | z =>
      rw [hσ_z] at h1
      cases hw : μ₀ t (some (.inl ())) with
      | some u' =>
        rw [hw] at h1
        rcases u' with ⟨⟩ | ⟨s', i'⟩
        · exact absurd hw (hμ_ne t (some (.inl ())))
        · exact Or.inr <| Or.inl ⟨s', i', by rw [← h1]⟩
      | none =>
        rw [hw] at h1
        have hpt := (heP_none t _).mp hw
        rw [hpt] at h1
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (by rw [← h1])
    | L s i =>
      rw [hσ_L] at h1
      cases hw : μ₀ t (some (.inr (s, i))) with
      | some u' =>
        rw [hw] at h1
        rcases u' with ⟨⟩ | ⟨s', i'⟩
        · exact Or.inr <| Or.inl ⟨s, i, by rw [← h1, Sym2.eq_swap]⟩
        · have hne' : (s, i) ≠ (s', i') := fun h' ↦ by
            rcases Prod.ext_iff.mp h' with ⟨rfl, rfl⟩
            exact hμ_ne t (some (.inr (s, i))) hw
          exact Or.inl ⟨s, i, s', i', hne', by rw [← h1]⟩
      | none =>
        rw [hw] at h1
        have hpt := (heP_none t _).mp hw
        rw [hpt] at h1
        cases s with
        | false => exact Or.inr <| Or.inr <| Or.inl ⟨i, by rw [← h1, Sym2.eq_swap]⟩
        | true => exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, by rw [← h1, Sym2.eq_swap]⟩
    | c =>
      rw [hσ_c] at h1
      cases hpt : eP t with
      | inl _ =>
        rw [hpt] at h1
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨_, by rw [← h1]⟩
      | inr p =>
        rcases p with ⟨_ | _, i⟩ <;> rw [hpt] at h1
        · exact Or.inr <| Or.inr <| Or.inl ⟨i, by rw [← h1]⟩
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨_, by rw [← h1]⟩
    | x =>
      rw [hσ_x] at h1
      cases hpt : eP t with
      | inl _ =>
        rw [hpt] at h1
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (by rw [← h1, Sym2.eq_swap])
      | inr p =>
        rcases p with ⟨_ | _, i⟩ <;> rw [hpt] at h1
        · exact absurd h1 hne
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, by rw [← h1]⟩
    | C j =>
      rw [hσ_C] at h1
      split_ifs at h1
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨j, by rw [← h1, Sym2.eq_swap]⟩
      · exact absurd h1 hne
  · intro s₁ i₁ s₂ i₂ hne
    have hneW : (some (.inr (s₁, i₁)) : W) ≠ some (.inr (s₂, i₂)) := fun h' ↦ by
      have hp := Sum.inr.inj (Option.some.inj h')
      exact hne hp
    obtain ⟨t, ht⟩ := hμ_cov (some (.inr (s₁, i₁))) (some (.inr (s₂, i₂))) hneW
    exact ⟨t, by rw [hσ_L, ht]⟩
  · intro s i
    obtain ⟨t, ht⟩ := hμ_cov (some (.inl ())) (some (.inr (s, i))) (fun h' ↦ by cases h')
    exact ⟨t, by rw [hσ_z, ht]⟩
  · intro i
    refine ⟨eP.symm (.inr (false, i)), ?_⟩
    simp only [hσ_c, Equiv.apply_symm_apply]
  · intro i
    refine ⟨eP.symm (.inr (true, i)), ?_⟩
    simp only [hσ_x, Equiv.apply_symm_apply]
  · refine ⟨eP.symm (.inl ()), ?_⟩
    rw [hσ_z, (heP_none _ _).mpr (eP.apply_symm_apply _), eP.apply_symm_apply]
  · intro j
    refine ⟨tOfC j, ?_⟩
    have hc := htOfC_spec j
    dsimp only [idxC] at hc
    rw [hσ_c]
    cases hpt : eP (tOfC j) with
    | inl _ => rw [hpt] at hc; cases hc; rfl
    | inr p =>
      rcases p with ⟨_ | _, i⟩ <;> rw [hpt] at hc
      · cases hc
      · simp only [Option.some.injEq] at hc
        exact congrArg EvenStarDom.C (Fin.ext (congrArg Fin.val hc))

end StarEven

end Papers.arxiv_2610_21036
