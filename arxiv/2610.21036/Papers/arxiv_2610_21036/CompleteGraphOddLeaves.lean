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

public import Papers.arxiv_2610_21036.Defs

import Papers.arxiv_2610_21036.CompleteGraphOddLeavesMatch
import Mathlib.Tactic.FinCases

/-!
# Construction I (Two Odd Leaf Sets) for `arXiv:2610.21036`

Formalizes Construction I (`\label{c-odd-leaves}`, Section 3.3) of Jiangxu Kong,
"Linear bounds for rich-neighbor edge-colorings" (`arXiv:2610.21036`), under standard Lean
axioms: for every even integer `k ≥ 4`, `K_{3k+2}` admits a rich-neighbor `(6k + 1)`-edge
coloring realizing the three-star complementary palettes of `\label{c-three-palettes}`, and hence
`rn(K_{3k+2}) ≤ 6k + 1`.
-/

public section

namespace Papers.arxiv_2610_21036

open Set
open SimpleGraph (completeGraph)

section OddLeaves

private def oddPal (h : ℕ) (p : OddColorFamily → Bool) : Finset (OddColor h) :=
  Finset.univ.filter fun γ ↦ p γ.family = true

private lemma mem_oddPal {h : ℕ} {p : OddColorFamily → Bool} {γ : OddColor h} :
    γ ∈ oddPal h p ↔ p γ.family = true := by
  simp [oddPal]

private lemma card_oddPal (h : ℕ) (p : OddColorFamily → Bool) :
    (oddPal h p).card = ∑ f : OddColorFamily, if p f = true then oddFamCard h f else 0 := by
  simpa [oddPal] using card_filter_oddFamily (h := h) (fun f ↦ p f = true)

private def isPalA : OddColorFamily → Bool
  | .pabSw | .pabLast | .pac | .sa => true
  | _ => false

private def isPalB : OddColorFamily → Bool
  | .pabSw | .pabLast | .pbc | .sb => true
  | _ => false

private def isPalC : OddColorFamily → Bool
  | .pac | .pbc | .sc => true
  | _ => false

private lemma card_oddPalA {h : ℕ} (hh : 1 ≤ h) : (oddPal h isPalA).card = 6 * h := by
  rw [card_oddPal, sum_oddColorFamily]
  simp only [isPalA, ↓reduceIte, Bool.false_eq_true, oddFamCard_pabSw, oddFamCard_pabLast,
    oddFamCard_pac, oddFamCard_sa]
  omega

private lemma card_oddPalB {h : ℕ} (hh : 1 ≤ h) : (oddPal h isPalB).card = 6 * h := by
  rw [card_oddPal, sum_oddColorFamily]
  simp only [isPalB, ↓reduceIte, Bool.false_eq_true, oddFamCard_pabSw, oddFamCard_pabLast,
    oddFamCard_pbc, oddFamCard_sb]
  omega

private lemma card_oddPalC (h : ℕ) : (oddPal h isPalC).card = 6 * h := by
  rw [card_oddPal, sum_oddColorFamily]
  simp only [isPalC, ↓reduceIte, Bool.false_eq_true, oddFamCard_pac, oddFamCard_pbc, oddFamCard_sc]
  omega

private lemma mem_oddPalA_iff {h : ℕ} {γ : OddColor h} :
    γ ∈ oddPal h isPalA ↔
      γ.family = .pabSw ∨ γ.family = .pabLast ∨ γ.family = .pac ∨ γ.family = .sa := by
  rw [mem_oddPal]; cases γ <;> simp [isPalA]

private lemma mem_oddPalB_iff {h : ℕ} {γ : OddColor h} :
    γ ∈ oddPal h isPalB ↔
      γ.family = .pabSw ∨ γ.family = .pabLast ∨ γ.family = .pbc ∨ γ.family = .sb := by
  rw [mem_oddPal]; cases γ <;> simp [isPalB]

private lemma mem_oddPalC_iff {h : ℕ} {γ : OddColor h} :
    γ ∈ oddPal h isPalC ↔ γ.family = .pac ∨ γ.family = .pbc ∨ γ.family = .sc := by
  rw [mem_oddPal]; cases γ <;> simp [isPalC]

private lemma exists_oddLeaves_of_ctx {h : ℕ} (hh : 2 ≤ h) (ctx : OddLeavesCtx h hh) :
    ∃ φ : (completeGraph (OddVert h)).EdgeLabeling (OddColor h),
      (completeGraph (OddVert h)).IsRichNeighborEdgeColoring φ ∧
      (∀ i : Fin (2 * h - 1), ∀ ha : OddVert.a ≠ OddVert.inA i,
        (completeGraph (OddVert h)).IsRichEdge φ ⟨s(.a, .inA i), ha⟩) ∧
      (∀ j : Fin (2 * h - 1), ∀ hb : OddVert.b ≠ OddVert.inB j,
        (completeGraph (OddVert h)).IsRichEdge φ ⟨s(.b, .inB j), hb⟩) ∧
      (∀ k : Fin (2 * h), ∀ hc : OddVert.c ≠ OddVert.inC k,
        (completeGraph (OddVert h)).IsRichEdge φ ⟨s(.c, .inC k), hc⟩) := by
  let M := oddM ctx
  let φ := coloringOfPartition M (oddM_disj ctx) (oddM_cov ctx)
  have hφ_prop : (completeGraph (OddVert h)).IsProperEdgeColoring φ :=
    coloringOfPartition_isProper M (oddM_match ctx) (oddM_disj ctx) (oddM_cov ctx)
  have hmiss_a : ∀ γ ∈ oddPal h isPalA, γ ∉ φ.incidentColorSet .a := fun γ hγ hinc ↦ by
    obtain ⟨w, hadj⟩ :=
      (coloringOfPartition_mem_incidentColorSet_iff
        M (oddM_disj ctx) (oddM_cov ctx) .a γ).mp hinc
    have hmem := mem_oddPal.mp hγ
    rcases oddM_adj_a_family ctx hadj with h' | h' | h' | h' <;>
      (rw [h'] at hmem; cases hmem)
  have hmiss_b : ∀ γ ∈ oddPal h isPalB, γ ∉ φ.incidentColorSet .b := fun γ hγ hinc ↦ by
    obtain ⟨w, hadj⟩ :=
      (coloringOfPartition_mem_incidentColorSet_iff
        M (oddM_disj ctx) (oddM_cov ctx) .b γ).mp hinc
    have hmem := mem_oddPal.mp hγ
    rcases oddM_adj_b_family ctx hadj with h' | h' | h' | h' <;>
      (rw [h'] at hmem; cases hmem)
  have hmiss_c : ∀ γ ∈ oddPal h isPalC, γ ∉ φ.incidentColorSet .c := fun γ hγ hinc ↦ by
    obtain ⟨w, hadj⟩ :=
      (coloringOfPartition_mem_incidentColorSet_iff
        M (oddM_disj ctx) (oddM_cov ctx) .c γ).mp hinc
    have hmem := mem_oddPal.mp hγ
    rcases oddM_adj_c_family ctx hadj with h' | h' | h' | h' | h' <;>
      (rw [h'] at hmem; cases hmem)
  have hhit_A : ∀ i, ∀ γ ∈ oddPal h isPalA, γ ∈ φ.incidentColorSet (.inA i) := fun i γ hγ ↦ by
    rw [coloringOfPartition_mem_incidentColorSet_iff M (oddM_disj ctx) (oddM_cov ctx)]
    exact oddM_exists_adj_inA ctx i (mem_oddPalA_iff.mp hγ)
  have hhit_B : ∀ j, ∀ γ ∈ oddPal h isPalB, γ ∈ φ.incidentColorSet (.inB j) := fun j γ hγ ↦ by
    rw [coloringOfPartition_mem_incidentColorSet_iff M (oddM_disj ctx) (oddM_cov ctx)]
    exact oddM_exists_adj_inB ctx j (mem_oddPalB_iff.mp hγ)
  have hhit_C : ∀ k, ∀ γ ∈ oddPal h isPalC, γ ∈ φ.incidentColorSet (.inC k) := fun k γ hγ ↦ by
    rw [coloringOfPartition_mem_incidentColorSet_iff M (oddM_disj ctx) (oddM_cov ctx)]
    exact oddM_exists_adj_inC ctx k (mem_oddPalC_iff.mp hγ)
  have hC : Fintype.card (OddColor h) = 2 * Fintype.card (OddVert h) - 3 := by
    rw [card_oddColor (by omega), card_oddVert (by omega)]; omega
  have hV : 2 ≤ Fintype.card (OddVert h) := by rw [card_oddVert (by omega)]; omega
  have hpalA_diff : ∀ i ha, φ.incidentColorSet (.inA i) \ {φ.get .a (.inA i) ha} =
      Set.univ \ φ.incidentColorSet .a := fun i ha ↦
    palette_diff_eq_of_card hφ_prop ha (oddPal h isPalA) hC hV
      (by rw [card_oddPalA (by omega), card_oddVert (by omega)]; omega) hmiss_a (hhit_A i)
  have hpalB_diff : ∀ j hb, φ.incidentColorSet (.inB j) \ {φ.get .b (.inB j) hb} =
      Set.univ \ φ.incidentColorSet .b := fun j hb ↦
    palette_diff_eq_of_card hφ_prop hb (oddPal h isPalB) hC hV
      (by rw [card_oddPalB (by omega), card_oddVert (by omega)]; omega) hmiss_b (hhit_B j)
  have hpalC_diff : ∀ k hc, φ.incidentColorSet (.inC k) \ {φ.get .c (.inC k) hc} =
      Set.univ \ φ.incidentColorSet .c := fun k hc ↦
    palette_diff_eq_of_card hφ_prop hc (oddPal h isPalC) hC hV
      (by rw [card_oddPalC h, card_oddVert (by omega)]; omega) hmiss_c (hhit_C k)
  let A_set : Finset (OddVert h) := Finset.univ.image OddVert.inA
  let B_set : Finset (OddVert h) := Finset.univ.image OddVert.inB
  let C_set : Finset (OddVert h) := Finset.univ.image OddVert.inC
  have hdisj4A : Disjoint ({OddVert.a, .b, .c, .x} : Finset (OddVert h)) A_set :=
    Finset.disjoint_left.mpr fun v hv hpA ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h' | h' | h' | h' <;> cases h'
  have hdisj4B : Disjoint ({OddVert.a, .b, .c, .x} : Finset (OddVert h)) B_set :=
    Finset.disjoint_left.mpr fun v hv hpB ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h' | h' | h' | h' <;> cases h'
  have hdisj4C : Disjoint ({OddVert.a, .b, .c, .x} : Finset (OddVert h)) C_set :=
    Finset.disjoint_left.mpr fun v hv hpC ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h' | h' | h' | h' <;> cases h'
  have hAB_disj : Disjoint A_set B_set := Finset.disjoint_left.mpr fun _ hpA hpB ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpA
    obtain ⟨_, _, h'⟩ := Finset.mem_image.mp hpB; cases h'
  have hAC_disj : Disjoint A_set C_set := Finset.disjoint_left.mpr fun _ hpA hpC ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpA
    obtain ⟨_, _, h'⟩ := Finset.mem_image.mp hpC; cases h'
  have hBC_disj : Disjoint B_set C_set := Finset.disjoint_left.mpr fun _ hpB hpC ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpB
    obtain ⟨_, _, h'⟩ := Finset.mem_image.mp hpC; cases h'
  have hA_card : A_set.card = 2 * h - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h' ↦ OddVert.inA.inj h'), Finset.card_univ,
      Fintype.card_fin]
  have hB_card : B_set.card = 2 * h - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h' ↦ OddVert.inB.inj h'), Finset.card_univ,
      Fintype.card_fin]
  have hC_card : C_set.card = 2 * h := by
    rw [Finset.card_image_of_injective _ (fun _ _ h' ↦ OddVert.inC.inj h'), Finset.card_univ,
      Fintype.card_fin]
  have hcov : ({OddVert.a, .b, .c, .x} : Finset (OddVert h)) ∪ A_set ∪ B_set ∪ C_set =
      Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
      iff_true]
    cases p with
    | a => exact Or.inl <| Or.inl <| Or.inl <| Or.inl rfl
    | b => exact Or.inl <| Or.inl <| Or.inl <| Or.inr (Or.inl rfl)
    | c => exact Or.inl <| Or.inl <| Or.inl <| Or.inr (Or.inr (Or.inl rfl))
    | x => exact Or.inl <| Or.inl <| Or.inl <| Or.inr (Or.inr (Or.inr rfl))
    | inA i => exact Or.inl <| Or.inl <| Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    | inB j => exact Or.inl <| Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    | inC l => exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  have hab : (OddVert.a (h := h)) ≠ .b := fun h' ↦ nomatch h'
  have hac : (OddVert.a (h := h)) ≠ .c := fun h' ↦ nomatch h'
  have hax : (OddVert.a (h := h)) ≠ .x := fun h' ↦ nomatch h'
  have hbc : (OddVert.b (h := h)) ≠ .c := fun h' ↦ nomatch h'
  have hbx : (OddVert.b (h := h)) ≠ .x := fun h' ↦ nomatch h'
  have hcx : (OddVert.c (h := h)) ≠ .x := fun h' ↦ nomatch h'
  have hA2 : 2 ≤ A_set.card := by rw [hA_card]; omega
  have hB2 : 2 ≤ B_set.card := by rw [hB_card]; omega
  have hC2 : 2 ≤ C_set.card := by rw [hC_card]; omega
  have hApal : ∀ t ∈ A_set, ∀ ha : OddVert.a ≠ t,
      φ.incidentColorSet t \ {φ.get .a t ha} = Set.univ \ φ.incidentColorSet .a := by
    intro t ht ha; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht; exact hpalA_diff i ha
  have hBpal : ∀ t ∈ B_set, ∀ hb : OddVert.b ≠ t,
      φ.incidentColorSet t \ {φ.get .b t hb} = Set.univ \ φ.incidentColorSet .b := by
    intro t ht hb; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht; exact hpalB_diff j hb
  have hCpal : ∀ t ∈ C_set, ∀ hc : OddVert.c ≠ t,
      φ.incidentColorSet t \ {φ.get .c t hc} = Set.univ \ φ.incidentColorSet .c := by
    intro t ht hc; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht; exact hpalC_diff k hc
  have hres := isRichNeighbor_threeStars_of_palettes
    (V := OddVert h) (C := OddColor h)
    (a := .a) (b := .b) (c := .c) (x := .x) (A := A_set) (B := B_set) (C_set := C_set)
    hab hac hax hbc hbx hcx
    hdisj4A hdisj4B hdisj4C hAB_disj hAC_disj hBC_disj hcov
    hA2 hB2 hC2 hφ_prop hApal hBpal hCpal
  rcases hres with ⟨hrA, hrB, hrC, hrich⟩
  exact ⟨φ, hrich,
    fun i ha ↦ hrA _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) ha,
    fun j hb ↦ hrB _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hb,
    fun k hc ↦ hrC _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hc⟩

private lemma exists_oddLeaves_oddVert {h : ℕ} (hh : 2 ≤ h) :
    ∃ φ : (completeGraph (OddVert h)).EdgeLabeling (OddColor h),
      (completeGraph (OddVert h)).IsRichNeighborEdgeColoring φ ∧
      (∀ i : Fin (2 * h - 1), ∀ ha : OddVert.a ≠ OddVert.inA i,
        (completeGraph (OddVert h)).IsRichEdge φ ⟨s(.a, .inA i), ha⟩) ∧
      (∀ j : Fin (2 * h - 1), ∀ hb : OddVert.b ≠ OddVert.inB j,
        (completeGraph (OddVert h)).IsRichEdge φ ⟨s(.b, .inB j), hb⟩) ∧
      (∀ k : Fin (2 * h), ∀ hc : OddVert.c ≠ OddVert.inC k,
        (completeGraph (OddVert h)).IsRichEdge φ ⟨s(.c, .inC k), hc⟩) :=
  exists_oddLeaves_of_ctx hh (mkOddLeavesCtx hh)

/-- **Construction I (`\label{c-odd-leaves}`, `c-three-palettes`)**: for every even integer `k ≥ 4`,
`K_{3k+2}` admits a rich-neighbor `(6k + 1)`-edge coloring together with a vertex partition
`{a}, {b}, {c}, {x}, A, B, C_set` (`|A| = |B| = k - 1`, `|C_set| = k`) such that every edge in
`E(a, A) ∪ E(b, B) ∪ E(c, C_set)` is rich. -/
theorem exists_richNeighbor_threeStars_oddLeaves {k : ℕ} (hk : 4 ≤ k) (heven : Even k) :
    ∃ (a b c x : Fin (3 * k + 2)) (A B C_set : Finset (Fin (3 * k + 2)))
      (φ : (completeGraph (Fin (3 * k + 2))).EdgeLabeling (Fin (6 * k + 1))),
      a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ b ≠ c ∧ b ≠ x ∧ c ≠ x ∧
      Disjoint ({a, b, c, x} : Finset (Fin (3 * k + 2))) A ∧
      Disjoint ({a, b, c, x} : Finset (Fin (3 * k + 2))) B ∧
      Disjoint ({a, b, c, x} : Finset (Fin (3 * k + 2))) C_set ∧
      Disjoint A B ∧ Disjoint A C_set ∧ Disjoint B C_set ∧
      ({a, b, c, x} : Finset (Fin (3 * k + 2))) ∪ A ∪ B ∪ C_set = Finset.univ ∧
      A.card = k - 1 ∧ B.card = k - 1 ∧ C_set.card = k ∧
      (completeGraph (Fin (3 * k + 2))).IsRichNeighborEdgeColoring φ ∧
      (∀ t ∈ A, ∀ ha : a ≠ t,
        (completeGraph (Fin (3 * k + 2))).IsRichEdge φ ⟨s(a, t), ha⟩) ∧
      (∀ t ∈ B, ∀ hb : b ≠ t,
        (completeGraph (Fin (3 * k + 2))).IsRichEdge φ ⟨s(b, t), hb⟩) ∧
      (∀ t ∈ C_set, ∀ hc : c ≠ t,
        (completeGraph (Fin (3 * k + 2))).IsRichEdge φ ⟨s(c, t), hc⟩) := by
  obtain ⟨h, rfl⟩ := heven
  have hh : 2 ≤ h := by omega
  obtain ⟨φ₀, hφ₀, hrichA, hrichB, hrichC⟩ := exists_oddLeaves_oddVert hh
  have hcardV : Fintype.card (Fin (3 * (h + h) + 2)) = Fintype.card (OddVert h) := by
    rw [Fintype.card_fin, card_oddVert (by omega)]; omega
  have hcardC : Fintype.card (OddColor h) = 6 * (h + h) + 1 := by
    rw [card_oddColor (by omega)]; omega
  let eV : completeGraph (Fin (3 * (h + h) + 2)) ≃g completeGraph (OddVert h) :=
    SimpleGraph.Iso.completeGraph (Fintype.equivOfCardEq hcardV)
  let eC : OddColor h ≃ Fin (6 * (h + h) + 1) := Fintype.equivFinOfCardEq hcardC
  let φ : (completeGraph (Fin (3 * (h + h) + 2))).EdgeLabeling (Fin (6 * (h + h) + 1)) :=
    (φ₀.compRight eC).pullback eV.toHom
  let a := eV.symm .a; let b := eV.symm .b; let c := eV.symm .c; let x := eV.symm .x
  let A : Finset (Fin (3 * (h + h) + 2)) :=
    Finset.univ.image fun i : Fin (2 * h - 1) ↦ eV.symm (.inA i)
  let B : Finset (Fin (3 * (h + h) + 2)) :=
    Finset.univ.image fun j : Fin (2 * h - 1) ↦ eV.symm (.inB j)
  let C_set : Finset (Fin (3 * (h + h) + 2)) :=
    Finset.univ.image fun l : Fin (2 * h) ↦ eV.symm (.inC l)
  have hdisj4A : Disjoint ({a, b, c, x} : Finset _) A := Finset.disjoint_left.mpr fun v hv hvA ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hvA
    simp only [Finset.mem_insert, Finset.mem_singleton, a, b, c, x] at hv
    rcases hv with h' | h' | h' | h' <;> cases eV.symm.injective h'
  have hdisj4B : Disjoint ({a, b, c, x} : Finset _) B := Finset.disjoint_left.mpr fun v hv hvB ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hvB
    simp only [Finset.mem_insert, Finset.mem_singleton, a, b, c, x] at hv
    rcases hv with h' | h' | h' | h' <;> cases eV.symm.injective h'
  have hdisj4C : Disjoint ({a, b, c, x} : Finset _) C_set :=
    Finset.disjoint_left.mpr fun v hv hvC ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hvC
      simp only [Finset.mem_insert, Finset.mem_singleton, a, b, c, x] at hv
      rcases hv with h' | h' | h' | h' <;> cases eV.symm.injective h'
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun _ hA hB ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨_, _, h'⟩ := Finset.mem_image.mp hB; cases eV.symm.injective h'
  have hAC : Disjoint A C_set := Finset.disjoint_left.mpr fun _ hA hC ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨_, _, h'⟩ := Finset.mem_image.mp hC; cases eV.symm.injective h'
  have hBC : Disjoint B C_set := Finset.disjoint_left.mpr fun _ hB hC ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨_, _, h'⟩ := Finset.mem_image.mp hC; cases eV.symm.injective h'
  have huniv : ({a, b, c, x} : Finset _) ∪ A ∪ B ∪ C_set = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
      iff_true]
    obtain ⟨y, rfl⟩ : ∃ y : OddVert h, eV.symm y = v := ⟨eV v, by simp⟩
    cases y with
    | a => exact Or.inl <| Or.inl <| Or.inl <| Or.inl rfl
    | b => exact Or.inl <| Or.inl <| Or.inl <| Or.inr (Or.inl rfl)
    | c => exact Or.inl <| Or.inl <| Or.inl <| Or.inr (Or.inr (Or.inl rfl))
    | x => exact Or.inl <| Or.inl <| Or.inl <| Or.inr (Or.inr (Or.inr rfl))
    | inA i => exact Or.inl <| Or.inl <| Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    | inB j => exact Or.inl <| Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    | inC l => exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  have hAcard : A.card = h + h - 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ h' ↦ OddVert.inA.inj (eV.symm.injective h'),
      Finset.card_univ, Fintype.card_fin]; omega
  have hBcard : B.card = h + h - 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ h' ↦ OddVert.inB.inj (eV.symm.injective h'),
      Finset.card_univ, Fintype.card_fin]; omega
  have hCcard : C_set.card = h + h := by
    rw [Finset.card_image_of_injective _ fun _ _ h' ↦ OddVert.inC.inj (eV.symm.injective h'),
      Finset.card_univ, Fintype.card_fin]; omega
  refine ⟨a, b, c, x, A, B, C_set, φ,
    (fun h' ↦ nomatch eV.symm.injective h'),
    (fun h' ↦ nomatch eV.symm.injective h'),
    (fun h' ↦ nomatch eV.symm.injective h'),
    (fun h' ↦ nomatch eV.symm.injective h'),
    (fun h' ↦ nomatch eV.symm.injective h'),
    (fun h' ↦ nomatch eV.symm.injective h'),
    hdisj4A, hdisj4B, hdisj4C, hAB, hAC, hBC, huniv, hAcard, hBcard, hCcard, ?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.Iso.isRichNeighborEdgeColoring_iff]; exact hφ₀.comp_of_injective eC.injective
  · intro t ht ha; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    have hne : OddVert.a ≠ OddVert.inA i := by simp
    have he : eV.lineGraph ⟨s(a, eV.symm (.inA i)), ha⟩ = ⟨s(.a, .inA i), hne⟩ :=
      Subtype.ext (by
        simp [SimpleGraph.Iso.lineGraph, SimpleGraph.Copy.lineGraph,
          SimpleGraph.Copy.toLineGraphEmbedding, a])
    exact (SimpleGraph.Iso.isRichEdge_iff eV _ _).mpr
      (he ▸ (hrichA i hne).comp_of_injective eC.injective)
  · intro t ht hb; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    have hne : OddVert.b ≠ OddVert.inB j := by simp
    have he : eV.lineGraph ⟨s(b, eV.symm (.inB j)), hb⟩ = ⟨s(.b, .inB j), hne⟩ :=
      Subtype.ext (by
        simp [SimpleGraph.Iso.lineGraph, SimpleGraph.Copy.lineGraph,
          SimpleGraph.Copy.toLineGraphEmbedding, b])
    exact (SimpleGraph.Iso.isRichEdge_iff eV _ _).mpr
      (he ▸ (hrichB j hne).comp_of_injective eC.injective)
  · intro t ht hc; obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp ht
    have hne : OddVert.c ≠ OddVert.inC l := by simp
    have he : eV.lineGraph ⟨s(c, eV.symm (.inC l)), hc⟩ = ⟨s(.c, .inC l), hne⟩ :=
      Subtype.ext (by
        simp [SimpleGraph.Iso.lineGraph, SimpleGraph.Copy.lineGraph,
          SimpleGraph.Copy.toLineGraphEmbedding, c])
    exact (SimpleGraph.Iso.isRichEdge_iff eV _ _).mpr
      (he ▸ (hrichC l hne).comp_of_injective eC.injective)

/-- **Lemma `c-odd-leaves`** (`\label{c-odd-leaves}`): for every even integer `k ≥ 4`,
`rn(K_{3k+2}) ≤ 6k + 1`. -/
theorem richNeighborChromaticIndex_completeGraph_oddLeaves {k : ℕ} (hk : 4 ≤ k)
    (heven : Even k) :
    (completeGraph (Fin (3 * k + 2))).richNeighborChromaticIndex ≤ ((6 * k + 1 : ℕ) : ℕ∞) := by
  rcases exists_richNeighbor_threeStars_oddLeaves hk heven with
    ⟨_, _, _, _, _, _, _, φ, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hφ, -⟩
  exact SimpleGraph.richNeighborChromaticIndex_le_of_exists ⟨φ, hφ⟩

end OddLeaves

end Papers.arxiv_2610_21036
