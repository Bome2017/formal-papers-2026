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

import Mathlib.Tactic.FinCases

/-!
# Types, Cyclic Bipartite Matchings, and Balanced Extensions for Construction I (`arXiv:2610.21036`)

Explicit vertex and color indexing for Construction I (`\label{c-odd-leaves}`, Section 3.3) of
Jiangxu Kong, "Linear bounds for rich-neighbor edge-colorings" (`arXiv:2610.21036`), together with
the modified cyclic bipartite `1`-factorizations (`P_AC`, `P_BC`) and the balanced matching coloring
extension (`S_C`), formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_21036

/-! ### 1. Explicit Vertex, Color, and Family Types for Construction I -/

section Types

/-- Explicit vertex type of order `6h + 2 = 3k + 2` for Construction I (`k = 2h`). -/
inductive OddVert (h : ℕ) : Type
  | a | b | c | x
  | inA (i : Fin (2 * h - 1)) | inB (j : Fin (2 * h - 1)) | inC (k : Fin (2 * h))
  deriving DecidableEq

/-- Canonical ordering rank on `OddVert h` for symmetric family assignment. -/
@[expose] def OddVert.rank {h : ℕ} : OddVert h → ℕ
  | .a => 0 | .b => 1 | .c => 2 | .x => 3 | .inA _ => 4 | .inB _ => 5 | .inC _ => 6

@[simp] theorem OddVert.rank_a {h : ℕ} : (OddVert.a (h := h)).rank = 0 := rfl
@[simp] theorem OddVert.rank_b {h : ℕ} : (OddVert.b (h := h)).rank = 1 := rfl
@[simp] theorem OddVert.rank_c {h : ℕ} : (OddVert.c (h := h)).rank = 2 := rfl
@[simp] theorem OddVert.rank_x {h : ℕ} : (OddVert.x (h := h)).rank = 3 := rfl
@[simp] theorem OddVert.rank_inA {h : ℕ} (i : Fin (2 * h - 1)) :
    (OddVert.inA i).rank = 4 := rfl
@[simp] theorem OddVert.rank_inB {h : ℕ} (j : Fin (2 * h - 1)) :
    (OddVert.inB j).rank = 5 := rfl
@[simp] theorem OddVert.rank_inC {h : ℕ} (k : Fin (2 * h)) :
    (OddVert.inC k).rank = 6 := rfl

instance instFintypeOddVert (h : ℕ) : Fintype (OddVert h) :=
  Fintype.ofEquiv
    (Fin 4 ⊕ Fin (2 * h - 1) ⊕ Fin (2 * h - 1) ⊕ Fin (2 * h))
    { toFun := fun
        | .inl 0 => .a | .inl 1 => .b | .inl 2 => .c | .inl 3 => .x
        | .inr (.inl i) => .inA i
        | .inr (.inr (.inl j)) => .inB j
        | .inr (.inr (.inr k)) => .inC k
      invFun := fun
        | .a => .inl 0 | .b => .inl 1 | .c => .inl 2 | .x => .inl 3
        | .inA i => .inr (.inl i)
        | .inB j => .inr (.inr (.inl j))
        | .inC k => .inr (.inr (.inr k))
      left_inv := fun q ↦ by
        rcases q with q | q | q | q
        · fin_cases q <;> rfl
        · rfl
        · rfl
        · rfl
      right_inv := fun p ↦ by cases p <;> rfl }

/-- Order of `OddVert h` for `1 ≤ h`: `6 * h + 2`. -/
theorem card_oddVert {h : ℕ} (hh : 1 ≤ h) : Fintype.card (OddVert h) = 6 * h + 2 := by
  let e : OddVert h ≃ Fin 4 ⊕ Fin (2 * h - 1) ⊕ Fin (2 * h - 1) ⊕ Fin (2 * h) :=
    { toFun := fun
        | .a => .inl 0 | .b => .inl 1 | .c => .inl 2 | .x => .inl 3
        | .inA i => .inr (.inl i)
        | .inB j => .inr (.inr (.inl j))
        | .inC k => .inr (.inr (.inr k))
      invFun := fun
        | .inl 0 => .a | .inl 1 => .b | .inl 2 => .c | .inl 3 => .x
        | .inr (.inl i) => .inA i
        | .inr (.inr (.inl j)) => .inB j
        | .inr (.inr (.inr k)) => .inC k
      left_inv := fun p ↦ by cases p <;> rfl
      right_inv := fun q ↦ by
        rcases q with q | q | q | q
        · fin_cases q <;> rfl
        · rfl
        · rfl
        · rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Palette family labels for Construction I (`Table c-tab-families`). -/
inductive OddColorFamily : Type
  | pabSw | pabLast | pac | pbc | sa | sb | sc | o
  deriving DecidableEq

instance instFintypeOddColorFamily : Fintype OddColorFamily :=
  Fintype.ofEquiv (Fin 8)
    { toFun := fun
        | 0 => .pabSw | 1 => .pabLast | 2 => .pac | 3 => .pbc
        | 4 => .sa | 5 => .sb | 6 => .sc | 7 => .o
      invFun := fun
        | .pabSw => 0 | .pabLast => 1 | .pac => 2 | .pbc => 3
        | .sa => 4 | .sb => 5 | .sc => 6 | .o => 7
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun f ↦ by cases f <;> rfl }

/-- Explicit color type of size `12h + 1 = 6k + 1` for Construction I (`k = 2h`). -/
inductive OddColor (h : ℕ) : Type
  | pabSw (t : Fin (2 * h)) | pabLast
  | pac (t : Fin (2 * h)) | pbc (t : Fin (2 * h))
  | sa (t : Fin (2 * h - 1)) | sb (t : Fin (2 * h - 1))
  | sc (t : Fin (2 * h)) | o (t : Fin 2)
  deriving DecidableEq

/-- Family label of a color in `OddColor h`. -/
@[expose] def OddColor.family {h : ℕ} : OddColor h → OddColorFamily
  | .pabSw _ => .pabSw | .pabLast => .pabLast | .pac _ => .pac | .pbc _ => .pbc
  | .sa _ => .sa | .sb _ => .sb | .sc _ => .sc | .o _ => .o

@[simp] theorem OddColor.family_pabSw {h : ℕ} (t : Fin (2 * h)) :
    (OddColor.pabSw t).family = .pabSw := rfl
@[simp] theorem OddColor.family_pabLast {h : ℕ} :
    (OddColor.pabLast (h := h)).family = .pabLast := rfl
@[simp] theorem OddColor.family_pac {h : ℕ} (t : Fin (2 * h)) :
    (OddColor.pac t).family = .pac := rfl
@[simp] theorem OddColor.family_pbc {h : ℕ} (t : Fin (2 * h)) :
    (OddColor.pbc t).family = .pbc := rfl
@[simp] theorem OddColor.family_sa {h : ℕ} (t : Fin (2 * h - 1)) :
    (OddColor.sa t).family = .sa := rfl
@[simp] theorem OddColor.family_sb {h : ℕ} (t : Fin (2 * h - 1)) :
    (OddColor.sb t).family = .sb := rfl
@[simp] theorem OddColor.family_sc {h : ℕ} (t : Fin (2 * h)) :
    (OddColor.sc t).family = .sc := rfl
@[simp] theorem OddColor.family_o {h : ℕ} (t : Fin 2) :
    (OddColor.o (h := h) t).family = .o := rfl

instance instFintypeOddColor (h : ℕ) : Fintype (OddColor h) :=
  Fintype.ofEquiv
    ((Fin (2 * h) ⊕ Unit ⊕ Fin (2 * h) ⊕ Fin (2 * h)) ⊕
      (Fin (2 * h - 1) ⊕ Fin (2 * h - 1) ⊕ Fin (2 * h) ⊕ Fin 2))
    { toFun := fun
        | .inl (.inl t) => .pabSw t | .inl (.inr (.inl ())) => .pabLast
        | .inl (.inr (.inr (.inl t))) => .pac t | .inl (.inr (.inr (.inr t))) => .pbc t
        | .inr (.inl t) => .sa t | .inr (.inr (.inl t)) => .sb t
        | .inr (.inr (.inr (.inl t))) => .sc t | .inr (.inr (.inr (.inr t))) => .o t
      invFun := fun
        | .pabSw t => .inl (.inl t) | .pabLast => .inl (.inr (.inl ()))
        | .pac t => .inl (.inr (.inr (.inl t))) | .pbc t => .inl (.inr (.inr (.inr t)))
        | .sa t => .inr (.inl t) | .sb t => .inr (.inr (.inl t))
        | .sc t => .inr (.inr (.inr (.inl t))) | .o t => .inr (.inr (.inr (.inr t)))
      left_inv := fun q ↦ by rcases q with (q | ⟨⟩ | q | q) | (q | q | q | q) <;> rfl
      right_inv := fun γ ↦ by cases γ <;> rfl }

/-- Cardinality of each family in `OddColor h`. -/
@[expose] def oddFamCard (h : ℕ) : OddColorFamily → ℕ
  | .pabSw => 2 * h | .pabLast => 1 | .pac => 2 * h | .pbc => 2 * h
  | .sa => 2 * h - 1 | .sb => 2 * h - 1 | .sc => 2 * h | .o => 2

@[simp] theorem oddFamCard_pabSw (h : ℕ) : oddFamCard h .pabSw = 2 * h := rfl
@[simp] theorem oddFamCard_pabLast (h : ℕ) : oddFamCard h .pabLast = 1 := rfl
@[simp] theorem oddFamCard_pac (h : ℕ) : oddFamCard h .pac = 2 * h := rfl
@[simp] theorem oddFamCard_pbc (h : ℕ) : oddFamCard h .pbc = 2 * h := rfl
@[simp] theorem oddFamCard_sa (h : ℕ) : oddFamCard h .sa = 2 * h - 1 := rfl
@[simp] theorem oddFamCard_sb (h : ℕ) : oddFamCard h .sb = 2 * h - 1 := rfl
@[simp] theorem oddFamCard_sc (h : ℕ) : oddFamCard h .sc = 2 * h := rfl
@[simp] theorem oddFamCard_o (h : ℕ) : oddFamCard h .o = 2 := rfl

private lemma card_fiber_oddFamily (h : ℕ) (f : OddColorFamily) :
    (Finset.univ.filter fun γ : OddColor h ↦ γ.family = f).card = oddFamCard h f := by
  cases f
  · rw [show Finset.univ.filter (fun γ : OddColor h ↦ γ.family = .pabSw) =
        Finset.univ.image OddColor.pabSw from by ext γ; cases γ <;> simp,
      Finset.card_image_of_injective _ (fun _ _ h' ↦ OddColor.pabSw.inj h'), Finset.card_univ,
      Fintype.card_fin]; rfl
  · rw [show Finset.univ.filter (fun γ : OddColor h ↦ γ.family = .pabLast) =
        ({OddColor.pabLast} : Finset (OddColor h)) from by ext γ; cases γ <;> simp,
      Finset.card_singleton]; rfl
  · rw [show Finset.univ.filter (fun γ : OddColor h ↦ γ.family = .pac) =
        Finset.univ.image OddColor.pac from by ext γ; cases γ <;> simp,
      Finset.card_image_of_injective _ (fun _ _ h' ↦ OddColor.pac.inj h'), Finset.card_univ,
      Fintype.card_fin]; rfl
  · rw [show Finset.univ.filter (fun γ : OddColor h ↦ γ.family = .pbc) =
        Finset.univ.image OddColor.pbc from by ext γ; cases γ <;> simp,
      Finset.card_image_of_injective _ (fun _ _ h' ↦ OddColor.pbc.inj h'), Finset.card_univ,
      Fintype.card_fin]; rfl
  · rw [show Finset.univ.filter (fun γ : OddColor h ↦ γ.family = .sa) =
        Finset.univ.image OddColor.sa from by ext γ; cases γ <;> simp,
      Finset.card_image_of_injective _ (fun _ _ h' ↦ OddColor.sa.inj h'), Finset.card_univ,
      Fintype.card_fin]; rfl
  · rw [show Finset.univ.filter (fun γ : OddColor h ↦ γ.family = .sb) =
        Finset.univ.image OddColor.sb from by ext γ; cases γ <;> simp,
      Finset.card_image_of_injective _ (fun _ _ h' ↦ OddColor.sb.inj h'), Finset.card_univ,
      Fintype.card_fin]; rfl
  · rw [show Finset.univ.filter (fun γ : OddColor h ↦ γ.family = .sc) =
        Finset.univ.image OddColor.sc from by ext γ; cases γ <;> simp,
      Finset.card_image_of_injective _ (fun _ _ h' ↦ OddColor.sc.inj h'), Finset.card_univ,
      Fintype.card_fin]; rfl
  · rw [show Finset.univ.filter (fun γ : OddColor h ↦ γ.family = .o) =
        Finset.univ.image OddColor.o from by ext γ; cases γ <;> simp,
      Finset.card_image_of_injective _ (fun _ _ h' ↦ OddColor.o.inj h'), Finset.card_univ,
      Fintype.card_fin]; rfl

/-- Filtered family cardinality formula on `OddColor h`. -/
theorem card_filter_oddFamily {h : ℕ} (p : OddColorFamily → Prop) [DecidablePred p] :
    (Finset.univ.filter fun γ : OddColor h ↦ p γ.family).card =
      ∑ f : OddColorFamily, if p f then oddFamCard h f else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := OddColor.family) (t := Finset.univ.filter p)
      (fun γ hγ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hγ).2⟩)]
  have hsum : ∑ f ∈ Finset.univ.filter p,
      ((Finset.univ.filter fun γ : OddColor h ↦ p γ.family).filter
        fun γ ↦ γ.family = f).card =
      ∑ f ∈ Finset.univ.filter p, oddFamCard h f := by
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    rw [show (Finset.univ.filter fun γ : OddColor h ↦ p γ.family).filter (fun γ ↦ γ.family = f) =
        Finset.univ.filter fun γ : OddColor h ↦ γ.family = f from by
      ext γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h' ▸ (Finset.mem_filter.mp hf).2, h'⟩⟩]
    exact card_fiber_oddFamily h f
  rw [hsum, Finset.sum_filter]

/-- Unrolling of sums over `OddColorFamily`. -/
theorem sum_oddColorFamily (g : OddColorFamily → ℕ) :
    ∑ f : OddColorFamily, g f =
      g .pabSw + g .pabLast + g .pac + g .pbc + g .sa + g .sb + g .sc + g .o := by
  let e : OddColorFamily ≃ Fin 8 :=
    { toFun := fun
        | .pabSw => 0 | .pabLast => 1 | .pac => 2 | .pbc => 3
        | .sa => 4 | .sb => 5 | .sc => 6 | .o => 7
      invFun := fun
        | 0 => .pabSw | 1 => .pabLast | 2 => .pac | 3 => .pbc
        | 4 => .sa | 5 => .sb | 6 => .sc | 7 => .o
      left_inv := fun f ↦ by cases f <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e.symm g, Fin.sum_univ_eight]
  simp only [e, Equiv.coe_fn_symm_mk]

/-- Total cardinality of `OddColor h` for `1 ≤ h`: `12 * h + 1`. -/
theorem card_oddColor {h : ℕ} (hh : 1 ≤ h) : Fintype.card (OddColor h) = 12 * h + 1 := by
  have huniv : (Finset.univ : Finset (OddColor h)) =
      Finset.univ.filter fun γ : OddColor h ↦ (fun _ : OddColorFamily ↦ True) γ.family := by simp
  rw [← Finset.card_univ, huniv, card_filter_oddFamily (fun _ ↦ True), sum_oddColorFamily]
  simp only [↓reduceIte, oddFamCard_pabSw, oddFamCard_pabLast, oddFamCard_pac, oddFamCard_pbc,
    oddFamCard_sa, oddFamCard_sb, oddFamCard_sc, oddFamCard_o]
  omega

end Types

/-! ### 2. Cyclic Bipartite 1-Factorization with Replaced Star Edges (`P_AC`, `P_BC`) -/

section CyclicReplaced

/-- Domain of the cyclic replaced bipartite `1`-factorization for `P_AC` and `P_BC`. -/
inductive OddCycDom (h : ℕ) : Type
  | z | x | L (i : Fin (2 * h - 1)) | O (j : Fin (2 * h - 1)) | C (k : Fin (2 * h))
  deriving DecidableEq

/-- Cyclic bipartite `1`-factorization on `OddCycDom h` with `C_sub` star edges replaced by
`x-C_sub` and a bijection into `O_sub`. -/
theorem exists_oddCyclicMatching {h : ℕ} (hh : 1 ≤ h)
    (C_sub : Finset (Fin (2 * h))) (O_sub : Finset (Fin (2 * h - 1)))
    (hC_sub : C_sub.card = h) (hO_sub : O_sub.card = h) :
    ∃ σ : Fin (2 * h) → OddCycDom h → OddCycDom h,
      (∀ t, Function.Involutive (σ t)) ∧
      (∀ t₁ t₂ d₁ d₂, d₁ ≠ d₂ → σ t₁ d₁ = d₂ → σ t₂ d₁ = d₂ → t₁ = t₂) ∧
      (∀ t i, σ t (.L i) ≠ .L i) ∧
      (∀ t k, σ t (.C k) ≠ .C k) ∧
      (∀ t d₁ d₂, d₁ ≠ d₂ → σ t d₁ = d₂ →
        (∃ i k, s(d₁, d₂) = s(.L i, .C k)) ∨
        (∃ k, k ∉ C_sub ∧ s(d₁, d₂) = s(.z, .C k)) ∨
        (∃ k ∈ C_sub, s(d₁, d₂) = s(.x, .C k)) ∨
        (∃ j ∈ O_sub, s(d₁, d₂) = s(.z, .O j))) ∧
      (∀ i k, ∃ t, σ t (.L i) = .C k) ∧
      (∀ k, k ∉ C_sub → ∃ t, σ t .z = .C k) ∧
      (∀ k ∈ C_sub, ∃ t, σ t .x = .C k) ∧
      (∀ j ∈ O_sub, ∃ t, σ t .z = .O j) := by
  classical
  have : NeZero (2 * h) := ⟨by omega⟩
  let fromIdx (j : Fin (2 * h)) : OddCycDom h :=
    if _ : j.1 = 0 then .z else .L ⟨j.1 - 1, by omega⟩
  have hfrom_zero : fromIdx 0 = .z := by simp [fromIdx]
  have hfrom_succ : ∀ i : Fin (2 * h - 1), fromIdx ⟨i.1 + 1, by omega⟩ = .L i := fun i ↦ by
    simp [fromIdx]
  have hfrom_inj : Function.Injective fromIdx := fun j₁ j₂ heq ↦ by
    by_cases h1 : j₁.1 = 0 <;> by_cases h2 : j₂.1 = 0
    · exact Fin.ext (h1.trans h2.symm)
    · simp only [fromIdx, h1, h2, ↓reduceDIte] at heq; cases heq
    · simp only [fromIdx, h1, h2, ↓reduceDIte] at heq; cases heq
    · simp only [fromIdx, h1, h2, ↓reduceDIte] at heq
      have h' := congrArg Fin.val (OddCycDom.L.inj heq)
      dsimp only at h'
      have := j₁.isLt; have := j₂.isLt
      exact Fin.ext (by omega)
  let g : C_sub ≃ O_sub := Fintype.equivOfCardEq (by simp [hC_sub, hO_sub])
  let σ : Fin (2 * h) → OddCycDom h → OddCycDom h := fun t d ↦
    match d with
    | .z => if ht : t ∈ C_sub then .O (g ⟨t, ht⟩).1 else .C t
    | .L i => .C (⟨i.1 + 1, by omega⟩ + t)
    | .x => if t ∈ C_sub then .C t else .x
    | .O j =>
      if hj : j ∈ O_sub then if t = (g.symm ⟨j, hj⟩).1 then .z else .O j else .O j
    | .C k => if _ : k = t ∧ t ∈ C_sub then .x else fromIdx (k - t)
  have hσ_z : ∀ t, σ t .z = if ht : t ∈ C_sub then .O (g ⟨t, ht⟩).1 else .C t := fun _ ↦ rfl
  have hσ_L : ∀ t i, σ t (.L i) = .C (⟨i.1 + 1, by omega⟩ + t) := fun _ _ ↦ rfl
  have hσ_x : ∀ t, σ t .x = if t ∈ C_sub then .C t else .x := fun _ ↦ rfl
  have hσ_O : ∀ t j, σ t (.O j) =
      if hj : j ∈ O_sub then if t = (g.symm ⟨j, hj⟩).1 then .z else .O j else .O j := fun _ _ ↦ rfl
  have hσ_C : ∀ t k, σ t (.C k) =
      if _ : k = t ∧ t ∈ C_sub then .x else fromIdx (k - t) := fun _ _ ↦ rfl
  have hσ_invol : ∀ t d, σ t (σ t d) = d := fun t d ↦ by
    cases d with
    | z =>
      rw [hσ_z]
      by_cases ht : t ∈ C_sub
      · have hmem : (g ⟨t, ht⟩).1 ∈ O_sub := (g ⟨t, ht⟩).2
        have hcond : t = (g.symm ⟨(g ⟨t, ht⟩).1, hmem⟩).1 := by
          rw [Subtype.coe_eta, Equiv.symm_apply_apply]
        simp only [ht, ↓reduceDIte, hσ_O, hmem]
        split_ifs with h'
        · rfl
        · exact absurd hcond h'
      · simp only [ht, ↓reduceDIte, hσ_C, and_false, sub_self, hfrom_zero]
    | L i =>
      rw [hσ_L, hσ_C]
      have hne : ¬ ((⟨i.1 + 1, by omega⟩ : Fin (2 * h)) + t = t ∧ t ∈ C_sub) := fun ⟨h1, _⟩ ↦ by
        simp only [add_eq_right] at h1
        have hv := congrArg Fin.val h1
        simp at hv
      simp only [hne, ↓reduceDIte, add_sub_cancel_right, hfrom_succ]
    | x =>
      rw [hσ_x]
      by_cases ht : t ∈ C_sub
      · have hif : (if t ∈ C_sub then OddCycDom.C t else OddCycDom.x) = .C t := by
          split_ifs; rfl
        rw [hif, hσ_C]
        split_ifs with h'
        · rfl
        · exact absurd ⟨rfl, ht⟩ h'
      · simp only [ht, ↓reduceIte, hσ_x]
    | O j =>
      rw [hσ_O]
      by_cases hj : j ∈ O_sub
      · simp only [hj, ↓reduceDIte]
        by_cases hteq : t = (g.symm ⟨j, hj⟩).1
        · have htC : t ∈ C_sub := hteq ▸ (g.symm ⟨j, hj⟩).2
          have hif : (if t = (g.symm ⟨j, hj⟩).1 then OddCycDom.z else OddCycDom.O j) = .z := by
            split_ifs; rfl
          rw [hif, hσ_z]
          simp only [htC, ↓reduceDIte]
          rw [show (⟨t, htC⟩ : C_sub) = g.symm ⟨j, hj⟩ from Subtype.ext hteq,
            Equiv.apply_symm_apply]
        · simp only [hteq, ↓reduceIte, hσ_O, hj, ↓reduceDIte]
      · simp only [hj, ↓reduceDIte, hσ_O]
    | C k =>
      rw [hσ_C]
      by_cases ht : k = t ∧ t ∈ C_sub
      · have hif : (if _ : k = t ∧ t ∈ C_sub then OddCycDom.x else fromIdx (k - t)) = .x := by
          split_ifs; rfl
        rw [hif, hσ_x]
        split_ifs
        · exact congrArg OddCycDom.C ht.1.symm
        · exact absurd ht.2 ‹_›
      · have hif : (if _ : k = t ∧ t ∈ C_sub then OddCycDom.x else fromIdx (k - t)) =
            fromIdx (k - t) := by
          split_ifs; rfl
        rw [hif]
        by_cases hkt : (k - t).1 = 0
        · have hkt' : k = t := sub_eq_zero.mp (Fin.ext hkt)
          have hnt : t ∉ C_sub := fun htC ↦ ht ⟨hkt', htC⟩
          rw [hkt', sub_self, hfrom_zero, hσ_z]
          simp only [hnt, ↓reduceDIte]
        · have hsub : (⟨(k - t).1 - 1 + 1, by omega⟩ : Fin (2 * h)) = k - t := by
            have := (k - t).isLt
            exact Fin.ext (by dsimp only; omega)
          have hfi : fromIdx (k - t) = .L ⟨(k - t).1 - 1, by omega⟩ := by
            simp only [fromIdx, hkt, ↓reduceDIte]
          rw [hfi, hσ_L, hsub, sub_add_cancel]
  have hσ_disj : ∀ t₁ t₂ d₁ d₂, d₁ ≠ d₂ → σ t₁ d₁ = d₂ → σ t₂ d₁ = d₂ → t₁ = t₂ := by
    intro t₁ t₂ d₁ d₂ hne h1 h2
    cases d₁ with
    | z =>
      rw [hσ_z] at h1 h2; split_ifs at h1 with ht1 <;> split_ifs at h2 with ht2
      · exact congrArg Subtype.val (g.injective (Subtype.ext (OddCycDom.O.inj (h1.trans h2.symm))))
      · cases h1.trans h2.symm
      · cases h1.trans h2.symm
      · exact OddCycDom.C.inj (h1.trans h2.symm)
    | L i => rw [hσ_L] at h1 h2; exact add_left_cancel (OddCycDom.C.inj (h1.trans h2.symm))
    | x =>
      rw [hσ_x] at h1 h2; split_ifs at h1 <;> split_ifs at h2
      · exact OddCycDom.C.inj (h1.trans h2.symm)
      all_goals exact absurd (by first | exact h2 | exact h1) hne
    | O j =>
      rw [hσ_O] at h1 h2
      by_cases hj : j ∈ O_sub
      · simp only [hj, ↓reduceDIte] at h1 h2
        split_ifs at h1 with heq1 <;> split_ifs at h2 with heq2
        · exact heq1.trans heq2.symm
        all_goals exact absurd (by first | exact h2 | exact h1) hne
      · simp only [hj, ↓reduceDIte] at h1; exact absurd h1 hne
    | C k =>
      rw [hσ_C] at h1 h2; split_ifs at h1 with ht1 <;> split_ifs at h2 with ht2
      · exact ht1.1.symm.trans ht2.1
      · dsimp only [fromIdx] at h2; split_ifs at h2 <;> cases h1.trans h2.symm
      · dsimp only [fromIdx] at h1; split_ifs at h1 <;> cases h1.trans h2.symm
      · exact sub_right_injective (hfrom_inj (h1.trans h2.symm))
  refine ⟨σ, hσ_invol, hσ_disj, fun t i ↦ by rw [hσ_L]; simp, fun t k ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hσ_C]; split_ifs
    · simp
    · dsimp only [fromIdx]; split_ifs <;> simp
  · intro t d₁ d₂ hne h1
    cases d₁ with
    | z =>
      rw [hσ_z] at h1; split_ifs at h1 with ht
      · exact Or.inr <| Or.inr <| Or.inr ⟨_, (g ⟨t, ht⟩).2, by rw [h1]⟩
      · exact Or.inr <| Or.inl ⟨t, ht, by rw [h1]⟩
    | L i => rw [hσ_L] at h1; exact Or.inl ⟨i, _, by rw [h1]⟩
    | x =>
      rw [hσ_x] at h1; split_ifs at h1 with ht
      · exact Or.inr <| Or.inr <| Or.inl ⟨t, ht, by rw [h1]⟩
      · exact absurd h1 hne
    | O j =>
      rw [hσ_O] at h1; split_ifs at h1 with hj _
      · exact Or.inr <| Or.inr <| Or.inr ⟨j, hj, by rw [← h1, Sym2.eq_swap]⟩
      all_goals exact absurd h1 hne
    | C k =>
      rw [hσ_C] at h1; split_ifs at h1 with ht
      · exact Or.inr <| Or.inr <| Or.inl ⟨k, ht.1 ▸ ht.2, by rw [← h1, Sym2.eq_swap]⟩
      · dsimp only [fromIdx] at h1; split_ifs at h1 with hk0
        · have hkt : k = t := sub_eq_zero.mp (Fin.ext hk0)
          exact Or.inr <| Or.inl ⟨k, hkt ▸ fun htC ↦ ht ⟨hkt, htC⟩, by rw [← h1, Sym2.eq_swap]⟩
        · exact Or.inl ⟨_, k, by rw [← h1, Sym2.eq_swap]⟩
  · intro i k; exact ⟨k - ⟨i.1 + 1, by omega⟩, by rw [hσ_L, add_sub_cancel]⟩
  · intro k hk; exact ⟨k, by simp only [hσ_z, hk, ↓reduceDIte]⟩
  · intro k hk; exact ⟨k, by simp only [hσ_x, hk, ↓reduceIte]⟩
  · intro j hj; refine ⟨(g.symm ⟨j, hj⟩).1, ?_⟩
    simp only [hσ_z, (g.symm ⟨j, hj⟩).2, ↓reduceDIte]
    exact congrArg (fun a : O_sub ↦ OddCycDom.O a.1) (g.apply_symm_apply ⟨j, hj⟩)

end CyclicReplaced

/-! ### 3. Balanced Matching Coloring Extension (`S_C`) -/

section BalancedSC

/-- Extended balanced matching coloring on `OddVert h` (`S_C`) from
`exists_balanced_matching_coloring`. -/
theorem exists_oddSCMatching {h : ℕ} (hh : 2 ≤ h) :
    ∃ (C₀ C₁ : Finset (Fin (2 * h))) (A' B' : Finset (Fin (2 * h - 1)))
      (σ : Fin (2 * h) → OddVert h → OddVert h),
      Disjoint C₀ C₁ ∧ C₀ ∪ C₁ = Finset.univ ∧
      C₀.card = h ∧ C₁.card = h ∧ A'.card = h ∧ B'.card = h ∧
      (∀ t, Function.Involutive (σ t)) ∧
      (∀ t₁ t₂ p q, p ≠ q → σ t₁ p = q → σ t₂ p = q → t₁ = t₂) ∧
      (∀ t k, σ t (.inC k) ≠ .inC k) ∧
      (∀ t, σ t .c = .c) ∧
      (∀ t, σ t .x = .x) ∧
      (∀ t p q, p ≠ q → σ t p = q →
        (∃ k₁ k₂, k₁ ≠ k₂ ∧ s(p, q) = s(.inC k₁, .inC k₂)) ∨
        s(p, q) = s(.a, .b) ∨
        (∃ i, i ∉ A' ∧ s(p, q) = s(.a, .inA i)) ∨
        (∃ j, j ∉ B' ∧ s(p, q) = s(.b, .inB j)) ∨
        (∃ k ∈ C₁, s(p, q) = s(.a, .inC k)) ∨
        (∃ k ∈ C₀, s(p, q) = s(.b, .inC k))) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → ∃ t, σ t (.inC k₁) = .inC k₂) ∧
      (∃ t, σ t .a = .b) ∧
      (∀ i, i ∉ A' → ∃ t, σ t .a = .inA i) ∧
      (∀ j, j ∉ B' → ∃ t, σ t .b = .inB j) ∧
      (∀ k ∈ C₁, ∃ t, σ t .a = .inC k) ∧
      (∀ k ∈ C₀, ∃ t, σ t .b = .inC k) := by
  classical
  obtain ⟨φC, C₀, C₁, P_C, hφC_prop, hC_disj, hC_union, hC₀_card, hC₁_card, hP_card,
    hP_cov, hnotP, hmissC⟩ :=
    exists_balanced_matching_coloring (V := Fin (2 * h)) (by omega) (Fintype.card_fin _)
  let A' : Finset (Fin (2 * h - 1)) :=
    (Finset.univ : Finset (Fin h)).image (Fin.castLE (by omega))
  let B' : Finset (Fin (2 * h - 1)) :=
    (Finset.univ : Finset (Fin h)).image (Fin.castLE (by omega))
  have hA'_card : A'.card = h := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective (by omega)),
      Finset.card_univ, Fintype.card_fin]
  have hB'_card : B'.card = h := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective (by omega)),
      Finset.card_univ, Fintype.card_fin]
  have hP_ne : P_C.Nonempty := Finset.card_pos.mp (by omega)
  let t₀ := hP_ne.choose
  have ht₀ : t₀ ∈ P_C := hP_ne.choose_spec
  let P_C' := P_C.erase t₀
  have hP_C' : P_C'.card = h - 1 := by rw [Finset.card_erase_of_mem ht₀, hP_card]
  have hAc : (Finset.univ \ A').card = P_C'.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hA'_card, hP_C']; omega
  have hBc : (Finset.univ \ B').card = P_C'.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hB'_card, hP_C']; omega
  let bijA : ↥(Finset.univ \ A') ≃ ↥P_C' :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hAc])
  let bijB : ↥(Finset.univ \ B') ≃ ↥P_C' :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hBc])
  let u₀ (t : Fin (2 * h)) (ht : t ∉ P_C) : Fin (2 * h) := (hnotP t ht).2.choose
  let u₁ (t : Fin (2 * h)) (ht : t ∉ P_C) : Fin (2 * h) :=
    (hnotP t ht).2.choose_spec.2.choose
  have hu₀_mem : ∀ t ht, u₀ t ht ∈ C₀ := fun t ht ↦ (hnotP t ht).2.choose_spec.1
  have hu₁_mem : ∀ t ht, u₁ t ht ∈ C₁ := fun t ht ↦
    (hnotP t ht).2.choose_spec.2.choose_spec.1
  have hu_miss : ∀ t ht v, t ∉ φC.incidentColorSet v ↔ v = u₀ t ht ∨ v = u₁ t ht := fun t ht ↦
    (hnotP t ht).2.choose_spec.2.choose_spec.2
  have hmiss_u₀ : ∀ t (ht : t ∉ P_C), t ∉ φC.incidentColorSet (u₀ t ht) := fun t ht ↦
    (hu_miss t ht _).mpr (Or.inl rfl)
  have hmiss_u₁ : ∀ t (ht : t ∉ P_C), t ∉ φC.incidentColorSet (u₁ t ht) := fun t ht ↦
    (hu_miss t ht _).mpr (Or.inr rfl)
  have hu₀_of_miss : ∀ t v, t ∉ φC.incidentColorSet v → v ∈ C₀ →
      ∃ ht : t ∉ P_C, u₀ t ht = v := fun t v hnv hvC ↦ by
    have ht : t ∉ P_C := fun htP ↦ hnv ((hP_cov t htP).1 v)
    exact ⟨ht, ((hu_miss t ht v).mp hnv |>.resolve_right fun h ↦
      Finset.disjoint_left.mp hC_disj hvC (h ▸ hu₁_mem t ht)).symm⟩
  have hu₁_of_miss : ∀ t v, t ∉ φC.incidentColorSet v → v ∈ C₁ →
      ∃ ht : t ∉ P_C, u₁ t ht = v := fun t v hnv hvC ↦ by
    have ht : t ∉ P_C := fun htP ↦ hnv ((hP_cov t htP).1 v)
    exact ⟨ht, ((hu_miss t ht v).mp hnv |>.resolve_left fun h ↦
      Finset.disjoint_left.mp hC_disj (h ▸ hu₀_mem t ht) hvC).symm⟩
  let pC (t v : Fin (2 * h)) (hv : t ∈ φC.incidentColorSet v) : Fin (2 * h) := hv.choose
  have hpC_ne : ∀ t v (hv : t ∈ φC.incidentColorSet v), v ≠ pC t v hv :=
    fun t v hv ↦ hv.choose_spec.choose
  have hpC_get : ∀ t v (hv : t ∈ φC.incidentColorSet v),
      φC.get v (pC t v hv) (hpC_ne t v hv) = t := fun t v hv ↦ hv.choose_spec.choose_spec
  have hpC_invol : ∀ t v (hv : t ∈ φC.incidentColorSet v),
      ∃ hw : t ∈ φC.incidentColorSet (pC t v hv), pC t (pC t v hv) hw = v := fun t v hv ↦ by
    have hw : t ∈ φC.incidentColorSet (pC t v hv) :=
      ⟨v, (hpC_ne t v hv).symm, (SimpleGraph.EdgeLabeling.get_comm _ _ _).trans (hpC_get t v hv)⟩
    exact ⟨hw, (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hφC_prop)
      (pC t v hv) (pC t (pC t v hv) hw) v (hpC_ne t (pC t v hv) hw) (hpC_ne t v hv).symm
      (by rw [← φC.get_eq, ← φC.get_eq, hpC_get t _ hw,
        SimpleGraph.EdgeLabeling.get_comm v (pC t v hv) (hpC_ne t v hv).symm, hpC_get t v hv])⟩
  have hpC_eq_iff : ∀ t {v₁ v₂} (hv₁ : t ∈ φC.incidentColorSet v₁) (hne : v₁ ≠ v₂),
      pC t v₁ hv₁ = v₂ ↔ φC.get v₁ v₂ hne = t := fun t v₁ v₂ hv₁ hne ↦
    ⟨fun heq ↦ heq ▸ hpC_get t v₁ hv₁, fun hcol ↦
      (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hφC_prop)
        v₁ (pC t v₁ hv₁) v₂ _ hne ((hpC_get t v₁ hv₁).trans hcol.symm)⟩
  let σ : Fin (2 * h) → OddVert h → OddVert h := fun t p ↦
    match p with
    | .a =>
      if ht : t ∈ P_C then
        if ht0 : t = t₀ then .b
        else .inA (bijA.symm ⟨t, Finset.mem_erase.mpr ⟨ht0, ht⟩⟩).1
      else .inC (u₁ t ht)
    | .b =>
      if ht : t ∈ P_C then
        if ht0 : t = t₀ then .a
        else .inB (bijB.symm ⟨t, Finset.mem_erase.mpr ⟨ht0, ht⟩⟩).1
      else .inC (u₀ t ht)
    | .inA i =>
      if hi : i ∈ Finset.univ \ A' then
        if t = (bijA ⟨i, hi⟩).1 then .a else .inA i
      else .inA i
    | .inB j =>
      if hj : j ∈ Finset.univ \ B' then
        if t = (bijB ⟨j, hj⟩).1 then .b else .inB j
      else .inB j
    | .inC v =>
      if hv : t ∈ φC.incidentColorSet v then .inC (pC t v hv)
      else if v ∈ C₀ then .b else .a
    | .c => .c
    | .x => .x
  have hσ_a_t0 : σ t₀ .a = .b := by simp [σ, ht₀]
  have hσ_a_P : ∀ {t} (ht : t ∈ P_C) (ht0 : t ≠ t₀),
      σ t .a = .inA (bijA.symm ⟨t, Finset.mem_erase.mpr ⟨ht0, ht⟩⟩).1 := fun ht ht0 ↦ by
    simp [σ, ht, ht0]
  have hσ_a_not : ∀ {t} (ht : t ∉ P_C), σ t .a = .inC (u₁ t ht) := fun ht ↦ by simp [σ, ht]
  have hσ_b_t0 : σ t₀ .b = .a := by simp [σ, ht₀]
  have hσ_b_P : ∀ {t} (ht : t ∈ P_C) (ht0 : t ≠ t₀),
      σ t .b = .inB (bijB.symm ⟨t, Finset.mem_erase.mpr ⟨ht0, ht⟩⟩).1 := fun ht ht0 ↦ by
    simp [σ, ht, ht0]
  have hσ_b_not : ∀ {t} (ht : t ∉ P_C), σ t .b = .inC (u₀ t ht) := fun ht ↦ by simp [σ, ht]
  have hσ_inA_hit : ∀ {i} (hi : i ∈ Finset.univ \ A'), σ (bijA ⟨i, hi⟩).1 (.inA i) = .a :=
    fun hi ↦ by simp only [σ, hi, ↓reduceDIte, ↓reduceIte]
  have hσ_inA_not : ∀ {t i}, (∀ hi : i ∈ Finset.univ \ A', t ≠ (bijA ⟨i, hi⟩).1) →
      σ t (.inA i) = .inA i := fun {t} {i} h ↦ by
    dsimp only [σ]
    by_cases hi : i ∈ Finset.univ \ A'
    · simp only [hi, ↓reduceDIte, h hi, ↓reduceIte]
    · simp only [hi, ↓reduceDIte]
  have hσ_inB_hit : ∀ {j} (hj : j ∈ Finset.univ \ B'), σ (bijB ⟨j, hj⟩).1 (.inB j) = .b :=
    fun hj ↦ by simp only [σ, hj, ↓reduceDIte, ↓reduceIte]
  have hσ_inB_not : ∀ {t j}, (∀ hj : j ∈ Finset.univ \ B', t ≠ (bijB ⟨j, hj⟩).1) →
      σ t (.inB j) = .inB j := fun {t} {j} h ↦ by
    dsimp only [σ]
    by_cases hj : j ∈ Finset.univ \ B'
    · simp only [hj, ↓reduceDIte, h hj, ↓reduceIte]
    · simp only [hj, ↓reduceDIte]
  have hσ_inC_inc : ∀ {t v} (hv : t ∈ φC.incidentColorSet v),
      σ t (.inC v) = .inC (pC t v hv) := fun hv ↦ by simp only [σ, hv, ↓reduceDIte]
  have hσ_inC_C₀ : ∀ {t v}, t ∉ φC.incidentColorSet v → v ∈ C₀ → σ t (.inC v) = .b :=
    fun hv hv0 ↦ by simp only [σ, hv, hv0, ↓reduceDIte, ↓reduceIte]
  have hσ_inC_C₁ : ∀ {t v}, t ∉ φC.incidentColorSet v → v ∉ C₀ → σ t (.inC v) = .a :=
    fun hv hv0 ↦ by simp only [σ, hv, hv0, ↓reduceDIte, ↓reduceIte]
  have hσ_invol : ∀ t p, σ t (σ t p) = p := fun t p ↦ by
    cases p with
    | c | x => rfl
    | a =>
      by_cases ht : t ∈ P_C
      · by_cases ht0 : t = t₀
        · subst ht0; rw [hσ_a_t0, hσ_b_t0]
        · rw [hσ_a_P ht ht0]
          have hmem := (bijA.symm ⟨t, Finset.mem_erase.mpr ⟨ht0, ht⟩⟩).2
          have hteq : (bijA ⟨_, hmem⟩).1 = t := by simp
          have hhit := hσ_inA_hit hmem
          rwa [hteq] at hhit
      · rw [hσ_a_not ht, hσ_inC_C₁ (hmiss_u₁ t ht)
          (Finset.disjoint_left.mp hC_disj.symm (hu₁_mem t ht))]
    | b =>
      by_cases ht : t ∈ P_C
      · by_cases ht0 : t = t₀
        · subst ht0; rw [hσ_b_t0, hσ_a_t0]
        · rw [hσ_b_P ht ht0]
          have hmem := (bijB.symm ⟨t, Finset.mem_erase.mpr ⟨ht0, ht⟩⟩).2
          have hteq : (bijB ⟨_, hmem⟩).1 = t := by simp
          have hhit := hσ_inB_hit hmem
          rwa [hteq] at hhit
      · rw [hσ_b_not ht, hσ_inC_C₀ (hmiss_u₀ t ht) (hu₀_mem t ht)]
    | inA i =>
      by_cases hcase : ∃ hi : i ∈ Finset.univ \ A', t = (bijA ⟨i, hi⟩).1
      · obtain ⟨hi, rfl⟩ := hcase
        have hmem := Finset.mem_erase.mp (bijA ⟨i, hi⟩).2
        rw [hσ_inA_hit hi, hσ_a_P hmem.2 hmem.1]
        exact congrArg (fun x : ↥(Finset.univ \ A') ↦ OddVert.inA x.1)
          (bijA.symm_apply_apply ⟨i, hi⟩)
      · have hnot : ∀ hi : i ∈ Finset.univ \ A', t ≠ (bijA ⟨i, hi⟩).1 := fun hi h ↦ hcase ⟨hi, h⟩
        rw [hσ_inA_not hnot, hσ_inA_not hnot]
    | inB j =>
      by_cases hcase : ∃ hj : j ∈ Finset.univ \ B', t = (bijB ⟨j, hj⟩).1
      · obtain ⟨hj, rfl⟩ := hcase
        have hmem := Finset.mem_erase.mp (bijB ⟨j, hj⟩).2
        rw [hσ_inB_hit hj, hσ_b_P hmem.2 hmem.1]
        exact congrArg (fun x : ↥(Finset.univ \ B') ↦ OddVert.inB x.1)
          (bijB.symm_apply_apply ⟨j, hj⟩)
      · have hnot : ∀ hj : j ∈ Finset.univ \ B', t ≠ (bijB ⟨j, hj⟩).1 := fun hj h ↦ hcase ⟨hj, h⟩
        rw [hσ_inB_not hnot, hσ_inB_not hnot]
    | inC v =>
      by_cases hv : t ∈ φC.incidentColorSet v
      · obtain ⟨hw, hpeq⟩ := hpC_invol t v hv
        rw [hσ_inC_inc hv, hσ_inC_inc hw, hpeq]
      · by_cases hv0 : v ∈ C₀
        · obtain ⟨ht, hu⟩ := hu₀_of_miss t v hv hv0
          rw [hσ_inC_C₀ hv hv0, hσ_b_not ht, hu]
        · have hv1 : v ∈ C₁ := (Finset.mem_union.mp (hC_union ▸ Finset.mem_univ v)).resolve_left hv0
          obtain ⟨ht, hu⟩ := hu₁_of_miss t v hv hv1
          rw [hσ_inC_C₁ hv hv0, hσ_a_not ht, hu]
  have hσ_disj : ∀ t₁ t₂ p q, p ≠ q → σ t₁ p = q → σ t₂ p = q → t₁ = t₂ := by
    intro t₁ t₂ p q hpq h1 h2
    cases p with
    | c | x => exact absurd h1 hpq
    | a =>
      by_cases ht1 : t₁ ∈ P_C <;> by_cases ht2 : t₂ ∈ P_C
      · by_cases h10 : t₁ = t₀ <;> by_cases h20 : t₂ = t₀
        · exact h10.trans h20.symm
        · rw [h10, hσ_a_t0] at h1; rw [hσ_a_P ht2 h20] at h2; cases h1.trans h2.symm
        · rw [hσ_a_P ht1 h10] at h1; rw [h20, hσ_a_t0] at h2; cases h1.trans h2.symm
        · rw [hσ_a_P ht1 h10] at h1; rw [hσ_a_P ht2 h20] at h2
          exact congrArg Subtype.val
            (bijA.symm.injective (Subtype.ext (OddVert.inA.inj (h1.trans h2.symm))))
      · rw [hσ_a_not ht2] at h2
        by_cases h10 : t₁ = t₀
        · rw [h10, hσ_a_t0] at h1; cases h1.trans h2.symm
        · rw [hσ_a_P ht1 h10] at h1; cases h1.trans h2.symm
      · rw [hσ_a_not ht1] at h1
        by_cases h20 : t₂ = t₀
        · rw [h20, hσ_a_t0] at h2; cases h1.trans h2.symm
        · rw [hσ_a_P ht2 h20] at h2; cases h1.trans h2.symm
      · rw [hσ_a_not ht1] at h1; rw [hσ_a_not ht2] at h2
        have heq : u₁ t₁ ht1 = u₁ t₂ ht2 := OddVert.inC.inj (h1.trans h2.symm)
        obtain ⟨_, _, huniq⟩ := hmissC (u₁ t₁ ht1)
        exact (huniq t₁ (hmiss_u₁ t₁ ht1)).trans (huniq t₂ (heq ▸ hmiss_u₁ t₂ ht2)).symm
    | b =>
      by_cases ht1 : t₁ ∈ P_C <;> by_cases ht2 : t₂ ∈ P_C
      · by_cases h10 : t₁ = t₀ <;> by_cases h20 : t₂ = t₀
        · exact h10.trans h20.symm
        · rw [h10, hσ_b_t0] at h1; rw [hσ_b_P ht2 h20] at h2; cases h1.trans h2.symm
        · rw [hσ_b_P ht1 h10] at h1; rw [h20, hσ_b_t0] at h2; cases h1.trans h2.symm
        · rw [hσ_b_P ht1 h10] at h1; rw [hσ_b_P ht2 h20] at h2
          exact congrArg Subtype.val
            (bijB.symm.injective (Subtype.ext (OddVert.inB.inj (h1.trans h2.symm))))
      · rw [hσ_b_not ht2] at h2
        by_cases h10 : t₁ = t₀
        · rw [h10, hσ_b_t0] at h1; cases h1.trans h2.symm
        · rw [hσ_b_P ht1 h10] at h1; cases h1.trans h2.symm
      · rw [hσ_b_not ht1] at h1
        by_cases h20 : t₂ = t₀
        · rw [h20, hσ_b_t0] at h2; cases h1.trans h2.symm
        · rw [hσ_b_P ht2 h20] at h2; cases h1.trans h2.symm
      · rw [hσ_b_not ht1] at h1; rw [hσ_b_not ht2] at h2
        have heq : u₀ t₁ ht1 = u₀ t₂ ht2 := OddVert.inC.inj (h1.trans h2.symm)
        obtain ⟨_, _, huniq⟩ := hmissC (u₀ t₁ ht1)
        exact (huniq t₁ (hmiss_u₀ t₁ ht1)).trans (huniq t₂ (heq ▸ hmiss_u₀ t₂ ht2)).symm
    | inA i =>
      have hk1 : ∃ hi : i ∈ Finset.univ \ A', t₁ = (bijA ⟨i, hi⟩).1 := by_contra fun hc ↦ by
        rw [hσ_inA_not fun hi h' ↦ hc ⟨hi, h'⟩] at h1; exact hpq h1
      have hk2 : ∃ hi : i ∈ Finset.univ \ A', t₂ = (bijA ⟨i, hi⟩).1 := by_contra fun hc ↦ by
        rw [hσ_inA_not fun hi h' ↦ hc ⟨hi, h'⟩] at h2; exact hpq h2
      exact hk1.choose_spec.trans hk2.choose_spec.symm
    | inB j =>
      have hk1 : ∃ hj : j ∈ Finset.univ \ B', t₁ = (bijB ⟨j, hj⟩).1 := by_contra fun hc ↦ by
        rw [hσ_inB_not fun hj h' ↦ hc ⟨hj, h'⟩] at h1; exact hpq h1
      have hk2 : ∃ hj : j ∈ Finset.univ \ B', t₂ = (bijB ⟨j, hj⟩).1 := by_contra fun hc ↦ by
        rw [hσ_inB_not fun hj h' ↦ hc ⟨hj, h'⟩] at h2; exact hpq h2
      exact hk1.choose_spec.trans hk2.choose_spec.symm
    | inC v =>
      by_cases hv1 : t₁ ∈ φC.incidentColorSet v <;> by_cases hv2 : t₂ ∈ φC.incidentColorSet v
      · rw [hσ_inC_inc hv1] at h1; rw [hσ_inC_inc hv2] at h2
        have hp : pC t₁ v hv1 = pC t₂ v hv2 := OddVert.inC.inj (h1.trans h2.symm)
        rw [← hpC_get t₁ v hv1, (hpC_eq_iff t₂ hv2 (hpC_ne t₁ v hv1)).mp hp.symm]
      · rw [hσ_inC_inc hv1] at h1
        by_cases hv0 : v ∈ C₀
        · rw [hσ_inC_C₀ hv2 hv0] at h2; cases h1.trans h2.symm
        · rw [hσ_inC_C₁ hv2 hv0] at h2; cases h1.trans h2.symm
      · rw [hσ_inC_inc hv2] at h2
        by_cases hv0 : v ∈ C₀
        · rw [hσ_inC_C₀ hv1 hv0] at h1; cases h1.trans h2.symm
        · rw [hσ_inC_C₁ hv1 hv0] at h1; cases h1.trans h2.symm
      · obtain ⟨_, _, huniq⟩ := hmissC v; exact (huniq t₁ hv1).trans (huniq t₂ hv2).symm
  refine ⟨C₀, C₁, A', B', σ, hC_disj, hC_union, hC₀_card, hC₁_card, hA'_card, hB'_card,
    hσ_invol, hσ_disj, ?_, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t k h
    by_cases hv : t ∈ φC.incidentColorSet k
    · rw [hσ_inC_inc hv] at h; exact hpC_ne t k hv (OddVert.inC.inj h).symm
    · by_cases hv0 : k ∈ C₀
      · rw [hσ_inC_C₀ hv hv0] at h; cases h
      · rw [hσ_inC_C₁ hv hv0] at h; cases h
  · intro t p q hpq h1
    cases p with
    | c | x => exact absurd h1 hpq
    | a =>
      by_cases ht : t ∈ P_C
      · by_cases ht0 : t = t₀
        · rw [ht0, hσ_a_t0] at h1; exact Or.inr <| Or.inl (by rw [← h1])
        · rw [hσ_a_P ht ht0] at h1
          have hi : (bijA.symm ⟨t, Finset.mem_erase.mpr ⟨ht0, ht⟩⟩).1 ∉ A' :=
            (Finset.mem_sdiff.mp (bijA.symm ⟨t, Finset.mem_erase.mpr ⟨ht0, ht⟩⟩).2).2
          exact Or.inr <| Or.inr <| Or.inl ⟨_, hi, by rw [← h1]⟩
      · rw [hσ_a_not ht] at h1
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨_, hu₁_mem t ht, by rw [← h1]⟩
    | b =>
      by_cases ht : t ∈ P_C
      · by_cases ht0 : t = t₀
        · rw [ht0, hσ_b_t0] at h1; exact Or.inr <| Or.inl (by rw [← h1, Sym2.eq_swap])
        · rw [hσ_b_P ht ht0] at h1
          have hj : (bijB.symm ⟨t, Finset.mem_erase.mpr ⟨ht0, ht⟩⟩).1 ∉ B' :=
            (Finset.mem_sdiff.mp (bijB.symm ⟨t, Finset.mem_erase.mpr ⟨ht0, ht⟩⟩).2).2
          exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨_, hj, by rw [← h1]⟩
      · rw [hσ_b_not ht] at h1
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨_, hu₀_mem t ht, by rw [← h1]⟩
    | inA i =>
      by_cases hcase : ∃ hi : i ∈ Finset.univ \ A', t = (bijA ⟨i, hi⟩).1
      · obtain ⟨hi, rfl⟩ := hcase; rw [hσ_inA_hit hi] at h1
        exact Or.inr <| Or.inr <| Or.inl ⟨i, (Finset.mem_sdiff.mp hi).2, by rw [← h1, Sym2.eq_swap]⟩
      · rw [hσ_inA_not fun hi h ↦ hcase ⟨hi, h⟩] at h1; exact absurd h1 hpq
    | inB j =>
      by_cases hcase : ∃ hj : j ∈ Finset.univ \ B', t = (bijB ⟨j, hj⟩).1
      · obtain ⟨hj, rfl⟩ := hcase; rw [hσ_inB_hit hj] at h1
        exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨j, (Finset.mem_sdiff.mp hj).2,
          by rw [← h1, Sym2.eq_swap]⟩
      · rw [hσ_inB_not fun hj h ↦ hcase ⟨hj, h⟩] at h1; exact absurd h1 hpq
    | inC v =>
      by_cases hv : t ∈ φC.incidentColorSet v
      · rw [hσ_inC_inc hv] at h1; exact Or.inl ⟨v, pC t v hv, hpC_ne t v hv, by rw [← h1]⟩
      · by_cases hv0 : v ∈ C₀
        · rw [hσ_inC_C₀ hv hv0] at h1
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨v, hv0, by rw [← h1, Sym2.eq_swap]⟩
        · have hv1 : v ∈ C₁ :=
            (Finset.mem_union.mp (hC_union ▸ Finset.mem_univ v)).resolve_left hv0
          rw [hσ_inC_C₁ hv hv0] at h1
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨v, hv1, by rw [← h1, Sym2.eq_swap]⟩
  · intro k₁ k₂ hne
    let t := φC.get k₁ k₂ hne
    have hv : t ∈ φC.incidentColorSet k₁ := ⟨k₂, hne, rfl⟩
    exact ⟨t, by rw [hσ_inC_inc hv, (hpC_eq_iff t hv hne).mpr rfl]⟩
  · exact ⟨t₀, hσ_a_t0⟩
  · intro i hi
    have hi' : i ∈ Finset.univ \ A' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
    let t := (bijA ⟨i, hi'⟩).1
    have hmem := Finset.mem_erase.mp (bijA ⟨i, hi'⟩).2
    refine ⟨t, ?_⟩
    rw [hσ_a_P hmem.2 hmem.1]
    exact congrArg (fun x : ↥(Finset.univ \ A') ↦ OddVert.inA x.1) (bijA.symm_apply_apply ⟨i, hi'⟩)
  · intro j hj
    have hj' : j ∈ Finset.univ \ B' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
    let t := (bijB ⟨j, hj'⟩).1
    have hmem := Finset.mem_erase.mp (bijB ⟨j, hj'⟩).2
    refine ⟨t, ?_⟩
    rw [hσ_b_P hmem.2 hmem.1]
    exact congrArg (fun x : ↥(Finset.univ \ B') ↦ OddVert.inB x.1) (bijB.symm_apply_apply ⟨j, hj'⟩)
  · intro k hk
    obtain ⟨t, ht, _⟩ := hmissC k
    obtain ⟨htP, hu⟩ := hu₁_of_miss t k ht hk
    exact ⟨t, by rw [hσ_a_not htP, hu]⟩
  · intro k hk
    obtain ⟨t, ht, _⟩ := hmissC k
    obtain ⟨htP, hu⟩ := hu₀_of_miss t k ht hk
    exact ⟨t, by rw [hσ_b_not htP, hu]⟩

end BalancedSC

end Papers.arxiv_2610_21036
