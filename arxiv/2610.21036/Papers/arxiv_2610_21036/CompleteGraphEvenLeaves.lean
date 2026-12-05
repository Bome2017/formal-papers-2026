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

import Papers.arxiv_2610_21036.CompleteGraphEvenLeavesMatch
import Mathlib.Tactic.FinCases

/-!
# Construction II (Two Smaller Even Leaf Sets) for `arXiv:2610.21036`

Formalizes Construction II (`\label{c-even-leaves}`, Section 3.3) of Jiangxu Kong,
"Linear bounds for rich-neighbor edge-colorings" (`arXiv:2610.21036`), under standard Lean
axioms: for every integer `k ≥ 6` with `k % 4 = 2`, `K_{3k}` admits a rich-neighbor `(6k - 3)`-edge
coloring realizing the three-star complementary palettes of `\label{c-three-palettes}`, and hence
`rn(K_{3k}) ≤ 6k - 3`.
-/

public section

namespace Papers.arxiv_2610_21036

open Set
open SimpleGraph (completeGraph)

section EvenLeaves

private lemma exists_evenLeaves_of_ctx {h : ℕ} (hh : 3 ≤ h) (hodd : Odd h)
    (ctx : EvenLeavesCtx h hh hodd) :
    ∃ φ : (completeGraph (EvenVert h)).EdgeLabeling (EvenColor h),
      (completeGraph (EvenVert h)).IsRichNeighborEdgeColoring φ ∧
      (∀ s i, ∀ ha : EvenVert.a ≠ EvenVert.inA s i,
        (completeGraph (EvenVert h)).IsRichEdge φ ⟨s(.a, .inA s i), ha⟩) ∧
      (∀ s i, ∀ hb : EvenVert.b ≠ EvenVert.inB s i,
        (completeGraph (EvenVert h)).IsRichEdge φ ⟨s(.b, .inB s i), hb⟩) ∧
      (∀ s j, ∀ hc : EvenVert.c ≠ EvenVert.inC s j,
        (completeGraph (EvenVert h)).IsRichEdge φ ⟨s(.c, .inC s j), hc⟩) := by
  classical
  let φ := coloringOfPartition (evenM ctx) (evenM_disj ctx) (evenM_cov ctx)
  have hφ_prop : (completeGraph (EvenVert h)).IsProperEdgeColoring φ :=
    coloringOfPartition_isProper (evenM ctx) (evenM_match ctx) (evenM_disj ctx) (evenM_cov ctx)
  let palA : Finset (EvenColor h) := Finset.univ.filter fun γ ↦
    γ.family = .pab ∨ γ.family = .pac ∨ γ.family = .sa
  let palB : Finset (EvenColor h) := Finset.univ.filter fun γ ↦
    γ.family = .pab ∨ γ.family = .pbc ∨ γ.family = .sb
  let palC : Finset (EvenColor h) := Finset.univ.filter fun γ ↦
    γ.family = .pac ∨ γ.family = .pbc ∨ γ.family = .scNear ∨ γ.family = .scCross
  have hpalA_card : palA.card = 6 * h - 2 := by
    let pA : EvenColorFamily → Prop := fun f ↦ f = .pab ∨ f = .pac ∨ f = .sa
    have h1 : palA = Finset.univ.filter fun γ : EvenColor h ↦ pA γ.family := by
      ext γ; simp [palA, pA]
    have hcard : palA.card = ∑ f : EvenColorFamily, if pA f then evenFamCard h f else 0 := by
      rw [h1]; convert card_filter_evenFamily (h := h) pA
    rw [hcard, sum_evenColorFamily]; simp [pA]; omega
  have hpalB_card : palB.card = 6 * h - 2 := by
    let pB : EvenColorFamily → Prop := fun f ↦ f = .pab ∨ f = .pbc ∨ f = .sb
    have h1 : palB = Finset.univ.filter fun γ : EvenColor h ↦ pB γ.family := by
      ext γ; simp [palB, pB]
    have hcard : palB.card = ∑ f : EvenColorFamily, if pB f then evenFamCard h f else 0 := by
      rw [h1]; convert card_filter_evenFamily (h := h) pB
    rw [hcard, sum_evenColorFamily]; simp [pB]; omega
  have hpalC_card : palC.card = 6 * h - 2 := by
    let pC : EvenColorFamily → Prop := fun f ↦
      f = .pac ∨ f = .pbc ∨ f = .scNear ∨ f = .scCross
    have h1 : palC = Finset.univ.filter fun γ : EvenColor h ↦ pC γ.family := by
      ext γ; simp [palC, pC]
    have hcard : palC.card = ∑ f : EvenColorFamily, if pC f then evenFamCard h f else 0 := by
      rw [h1]; convert card_filter_evenFamily (h := h) pC
    rw [hcard, sum_evenColorFamily]; simp [pC]; omega
  have hmiss_a : ∀ γ ∈ palA, γ ∉ φ.incidentColorSet .a := fun γ hγ hinc ↦ by
    obtain ⟨_, hadj⟩ := (coloringOfPartition_mem_incidentColorSet_iff
      (evenM ctx) (evenM_disj ctx) (evenM_cov ctx) .a γ).mp hinc
    have hfam := evenM_adj_a_family ctx hadj
    have hmem := (Finset.mem_filter.mp hγ).2
    rcases hfam with h' | h' | h' | h' | h' <;> rw [h'] at hmem <;> simp at hmem
  have hmiss_b : ∀ γ ∈ palB, γ ∉ φ.incidentColorSet .b := fun γ hγ hinc ↦ by
    obtain ⟨_, hadj⟩ := (coloringOfPartition_mem_incidentColorSet_iff
      (evenM ctx) (evenM_disj ctx) (evenM_cov ctx) .b γ).mp hinc
    have hfam := evenM_adj_b_family ctx hadj
    have hmem := (Finset.mem_filter.mp hγ).2
    rcases hfam with h' | h' | h' | h' | h' <;> rw [h'] at hmem <;> simp at hmem
  have hmiss_c : ∀ γ ∈ palC, γ ∉ φ.incidentColorSet .c := fun γ hγ hinc ↦ by
    obtain ⟨_, hadj⟩ := (coloringOfPartition_mem_incidentColorSet_iff
      (evenM ctx) (evenM_disj ctx) (evenM_cov ctx) .c γ).mp hinc
    have hfam := evenM_adj_c_family ctx hadj
    have hmem := (Finset.mem_filter.mp hγ).2
    rcases hfam with h' | h' | h' | h' <;> rw [h'] at hmem <;> simp at hmem
  have hhit_A : ∀ s i, ∀ γ ∈ palA, γ ∈ φ.incidentColorSet (.inA s i) := fun s i γ hγ ↦
    (coloringOfPartition_mem_incidentColorSet_iff
      (evenM ctx) (evenM_disj ctx) (evenM_cov ctx) (.inA s i) γ).mpr
      (evenM_exists_adj_inA ctx s i (Finset.mem_filter.mp hγ).2)
  have hhit_B : ∀ s i, ∀ γ ∈ palB, γ ∈ φ.incidentColorSet (.inB s i) := fun s i γ hγ ↦
    (coloringOfPartition_mem_incidentColorSet_iff
      (evenM ctx) (evenM_disj ctx) (evenM_cov ctx) (.inB s i) γ).mpr
      (evenM_exists_adj_inB ctx s i (Finset.mem_filter.mp hγ).2)
  have hhit_C : ∀ s j, ∀ γ ∈ palC, γ ∈ φ.incidentColorSet (.inC s j) := fun s j γ hγ ↦
    (coloringOfPartition_mem_incidentColorSet_iff
      (evenM ctx) (evenM_disj ctx) (evenM_cov ctx) (.inC s j) γ).mpr
      (evenM_exists_adj_inC ctx s j (Finset.mem_filter.mp hγ).2)
  have hC : Fintype.card (EvenColor h) = 2 * Fintype.card (EvenVert h) - 3 := by
    rw [card_evenColor hh, card_evenVert (by omega)]; omega
  have hV : 2 ≤ Fintype.card (EvenVert h) := by rw [card_evenVert (by omega)]; omega
  have hpalA_diff : ∀ s i ha, φ.incidentColorSet (.inA s i) \ {φ.get .a (.inA s i) ha} =
      Set.univ \ φ.incidentColorSet .a := fun s i ha ↦
    palette_diff_eq_of_card hφ_prop ha palA hC hV
      (by rw [hpalA_card, card_evenVert (by omega)]) hmiss_a (hhit_A s i)
  have hpalB_diff : ∀ s i hb, φ.incidentColorSet (.inB s i) \ {φ.get .b (.inB s i) hb} =
      Set.univ \ φ.incidentColorSet .b := fun s i hb ↦
    palette_diff_eq_of_card hφ_prop hb palB hC hV
      (by rw [hpalB_card, card_evenVert (by omega)]) hmiss_b (hhit_B s i)
  have hpalC_diff : ∀ s j hc, φ.incidentColorSet (.inC s j) \ {φ.get .c (.inC s j) hc} =
      Set.univ \ φ.incidentColorSet .c := fun s j hc ↦
    palette_diff_eq_of_card hφ_prop hc palC hC hV
      (by rw [hpalC_card, card_evenVert (by omega)]) hmiss_c (hhit_C s j)
  let C_set : Finset (EvenVert h) := Finset.univ.image fun p : Bool × Fin h ↦ .inC p.1 p.2
  have hC_card : C_set.card = 2 * h := by
    rw [Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h' ↦ by cases h'; rfl),
      Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have hcov : ({EvenVert.a, .b, .c, .x} : Finset (EvenVert h)) ∪ evenASet h ∪ evenBSet h ∪ C_set =
      Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
      iff_true]
    cases p with
    | a => exact Or.inl <| Or.inl <| Or.inl <| Or.inl rfl
    | b => exact Or.inl <| Or.inl <| Or.inl <| Or.inr (Or.inl rfl)
    | c => exact Or.inl <| Or.inl <| Or.inl <| Or.inr (Or.inr (Or.inl rfl))
    | x => exact Or.inl <| Or.inl <| Or.inl <| Or.inr (Or.inr (Or.inr rfl))
    | inA s i => exact Or.inl <| Or.inl <| Or.inr (mem_evenASet.mpr ⟨s, i, rfl⟩)
    | inB s i => exact Or.inl <| Or.inr (mem_evenBSet.mpr ⟨s, i, rfl⟩)
    | inC s j => exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ (s, j)))
  have hAC_disj : Disjoint (evenASet h) C_set := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨_, _, rfl⟩ := mem_evenASet.mp h1
    obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h2; cases h'
  have hBC_disj : Disjoint (evenBSet h) C_set := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨_, _, rfl⟩ := mem_evenBSet.mp h1
    obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h2; cases h'
  obtain ⟨hrA, hrB, hrC, hrich⟩ := isRichNeighbor_threeStars_of_palettes
    (V := EvenVert h) (C := EvenColor h)
    (a := .a) (b := .b) (c := .c) (x := .x)
    (A := evenASet h) (B := evenBSet h) (C_set := C_set)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp [C_set]) (evenASet_disj_evenBSet h)
    hAC_disj hBC_disj hcov
    (by rw [evenASet_card (by omega)]; omega) (by rw [evenBSet_card (by omega)]; omega)
    (by rw [hC_card]; omega) hφ_prop
    (fun t ht ha ↦ by obtain ⟨s, i, rfl⟩ := mem_evenASet.mp ht; exact hpalA_diff s i ha)
    (fun t ht hb ↦ by obtain ⟨s, i, rfl⟩ := mem_evenBSet.mp ht; exact hpalB_diff s i hb)
    (fun t ht hc ↦ by obtain ⟨⟨s, j⟩, _, rfl⟩ := Finset.mem_image.mp ht; exact hpalC_diff s j hc)
  exact ⟨φ, hrich,
    fun s i ha ↦ hrA _ (mem_evenASet.mpr ⟨s, i, rfl⟩) ha,
    fun s i hb ↦ hrB _ (mem_evenBSet.mpr ⟨s, i, rfl⟩) hb,
    fun s j hc ↦ hrC _ (Finset.mem_image_of_mem _ (Finset.mem_univ (s, j))) hc⟩

private lemma exists_evenLeaves_evenVert {h : ℕ} (hh : 3 ≤ h) (hodd : Odd h) :
    ∃ φ : (completeGraph (EvenVert h)).EdgeLabeling (EvenColor h),
      (completeGraph (EvenVert h)).IsRichNeighborEdgeColoring φ ∧
      (∀ s i, ∀ ha : EvenVert.a ≠ EvenVert.inA s i,
        (completeGraph (EvenVert h)).IsRichEdge φ ⟨s(.a, .inA s i), ha⟩) ∧
      (∀ s i, ∀ hb : EvenVert.b ≠ EvenVert.inB s i,
        (completeGraph (EvenVert h)).IsRichEdge φ ⟨s(.b, .inB s i), hb⟩) ∧
      (∀ s j, ∀ hc : EvenVert.c ≠ EvenVert.inC s j,
        (completeGraph (EvenVert h)).IsRichEdge φ ⟨s(.c, .inC s j), hc⟩) :=
  exists_evenLeaves_of_ctx hh hodd (mkEvenLeavesCtx hh hodd)

/-- **Construction II (`\label{c-even-leaves}`, `c-three-palettes`)**: for every integer `k ≥ 6`
with `k % 4 = 2`, `K_{3k}` admits a rich-neighbor `(6k - 3)`-edge coloring together with a vertex
partition `{a}, {b}, {c}, {x}, A, B, C_set` (`|A| = |B| = k - 2`, `|C_set| = k`) such that every
edge in `E(a, A) ∪ E(b, B) ∪ E(c, C_set)` is rich. -/
theorem exists_richNeighbor_threeStars_evenLeaves {k : ℕ} (hk : 6 ≤ k) (hmod : k % 4 = 2) :
    ∃ (a b c x : Fin (3 * k)) (A B C_set : Finset (Fin (3 * k)))
      (φ : (completeGraph (Fin (3 * k))).EdgeLabeling (Fin (6 * k - 3))),
      a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ b ≠ c ∧ b ≠ x ∧ c ≠ x ∧
      Disjoint ({a, b, c, x} : Finset (Fin (3 * k))) A ∧
      Disjoint ({a, b, c, x} : Finset (Fin (3 * k))) B ∧
      Disjoint ({a, b, c, x} : Finset (Fin (3 * k))) C_set ∧
      Disjoint A B ∧ Disjoint A C_set ∧ Disjoint B C_set ∧
      ({a, b, c, x} : Finset (Fin (3 * k))) ∪ A ∪ B ∪ C_set = Finset.univ ∧
      A.card = k - 2 ∧ B.card = k - 2 ∧ C_set.card = k ∧
      (completeGraph (Fin (3 * k))).IsRichNeighborEdgeColoring φ ∧
      (∀ t ∈ A, ∀ ha : a ≠ t,
        (completeGraph (Fin (3 * k))).IsRichEdge φ ⟨s(a, t), ha⟩) ∧
      (∀ t ∈ B, ∀ hb : b ≠ t,
        (completeGraph (Fin (3 * k))).IsRichEdge φ ⟨s(b, t), hb⟩) ∧
      (∀ t ∈ C_set, ∀ hc : c ≠ t,
        (completeGraph (Fin (3 * k))).IsRichEdge φ ⟨s(c, t), hc⟩) := by
  let h := 2 * (k / 4) + 1
  have hk_eq : k = 2 * h := by omega
  have hodd : Odd h := ⟨k / 4, by omega⟩
  have hh : 3 ≤ h := by omega
  obtain ⟨φ₀, hφ₀, hrichA, hrichB, hrichC⟩ := exists_evenLeaves_evenVert hh hodd
  have hcardV : Fintype.card (Fin (3 * k)) = Fintype.card (EvenVert h) := by
    rw [Fintype.card_fin, card_evenVert (by omega)]; omega
  have hcardC : Fintype.card (EvenColor h) = 6 * k - 3 := by
    rw [card_evenColor hh]; omega
  let eV : completeGraph (Fin (3 * k)) ≃g completeGraph (EvenVert h) :=
    SimpleGraph.Iso.completeGraph (Fintype.equivOfCardEq hcardV)
  let eC : EvenColor h ≃ Fin (6 * k - 3) := Fintype.equivFinOfCardEq hcardC
  let φ : (completeGraph (Fin (3 * k))).EdgeLabeling (Fin (6 * k - 3)) :=
    (φ₀.compRight eC).pullback eV.toHom
  let a := eV.symm .a
  let b := eV.symm .b
  let c := eV.symm .c
  let x := eV.symm .x
  let A : Finset (Fin (3 * k)) :=
    Finset.univ.image fun p : Bool × Fin (h - 1) ↦ eV.symm (.inA p.1 p.2)
  let B : Finset (Fin (3 * k)) :=
    Finset.univ.image fun p : Bool × Fin (h - 1) ↦ eV.symm (.inB p.1 p.2)
  let C_set : Finset (Fin (3 * k)) :=
    Finset.univ.image fun p : Bool × Fin h ↦ eV.symm (.inC p.1 p.2)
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
    obtain ⟨_, _, h'⟩ := Finset.mem_image.mp hB
    cases eV.symm.injective h'
  have hAC : Disjoint A C_set := Finset.disjoint_left.mpr fun _ hA hC ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨_, _, h'⟩ := Finset.mem_image.mp hC
    cases eV.symm.injective h'
  have hBC : Disjoint B C_set := Finset.disjoint_left.mpr fun _ hB hC ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨_, _, h'⟩ := Finset.mem_image.mp hC
    cases eV.symm.injective h'
  have huniv : ({a, b, c, x} : Finset _) ∪ A ∪ B ∪ C_set = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
      iff_true]
    obtain ⟨y, rfl⟩ : ∃ y : EvenVert h, eV.symm y = v := ⟨eV v, by simp⟩
    cases y with
    | a => exact Or.inl <| Or.inl <| Or.inl <| Or.inl rfl
    | b => exact Or.inl <| Or.inl <| Or.inl <| Or.inr (Or.inl rfl)
    | c => exact Or.inl <| Or.inl <| Or.inl <| Or.inr (Or.inr (Or.inl rfl))
    | x => exact Or.inl <| Or.inl <| Or.inl <| Or.inr (Or.inr (Or.inr rfl))
    | inA s i =>
      exact Or.inl <| Or.inl <| Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ (s, i)))
    | inB s i => exact Or.inl <| Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ (s, i)))
    | inC s j => exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ (s, j)))
  have hAcard : A.card = k - 2 := by
    rw [Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h' ↦ by
        have h'' := eV.symm.injective h'; cases h''; rfl),
      Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  have hBcard : B.card = k - 2 := by
    rw [Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h' ↦ by
        have h'' := eV.symm.injective h'; cases h''; rfl),
      Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  have hCcard : C_set.card = k := by
    rw [Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h' ↦ by
        have h'' := eV.symm.injective h'; cases h''; rfl),
      Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  refine ⟨a, b, c, x, A, B, C_set, φ,
    (fun h' ↦ nomatch eV.symm.injective h'),
    (fun h' ↦ nomatch eV.symm.injective h'),
    (fun h' ↦ nomatch eV.symm.injective h'),
    (fun h' ↦ nomatch eV.symm.injective h'),
    (fun h' ↦ nomatch eV.symm.injective h'),
    (fun h' ↦ nomatch eV.symm.injective h'),
    hdisj4A, hdisj4B, hdisj4C, hAB, hAC, hBC, huniv, hAcard, hBcard, hCcard, ?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.Iso.isRichNeighborEdgeColoring_iff]
    exact hφ₀.comp_of_injective eC.injective
  · intro t ht ha
    obtain ⟨⟨s, i⟩, _, rfl⟩ := Finset.mem_image.mp ht
    have hne : EvenVert.a ≠ EvenVert.inA s i := by simp
    have he : eV.lineGraph ⟨s(a, eV.symm (.inA s i)), ha⟩ = ⟨s(.a, .inA s i), hne⟩ :=
      Subtype.ext (by
        simp [SimpleGraph.Iso.lineGraph, SimpleGraph.Copy.lineGraph,
          SimpleGraph.Copy.toLineGraphEmbedding, a])
    exact (SimpleGraph.Iso.isRichEdge_iff eV _ _).mpr
      (he ▸ (hrichA s i hne).comp_of_injective eC.injective)
  · intro t ht hb
    obtain ⟨⟨s, i⟩, _, rfl⟩ := Finset.mem_image.mp ht
    have hne : EvenVert.b ≠ EvenVert.inB s i := by simp
    have he : eV.lineGraph ⟨s(b, eV.symm (.inB s i)), hb⟩ = ⟨s(.b, .inB s i), hne⟩ :=
      Subtype.ext (by
        simp [SimpleGraph.Iso.lineGraph, SimpleGraph.Copy.lineGraph,
          SimpleGraph.Copy.toLineGraphEmbedding, b])
    exact (SimpleGraph.Iso.isRichEdge_iff eV _ _).mpr
      (he ▸ (hrichB s i hne).comp_of_injective eC.injective)
  · intro t ht hc
    obtain ⟨⟨s, j⟩, _, rfl⟩ := Finset.mem_image.mp ht
    have hne : EvenVert.c ≠ EvenVert.inC s j := by simp
    have he : eV.lineGraph ⟨s(c, eV.symm (.inC s j)), hc⟩ = ⟨s(.c, .inC s j), hne⟩ :=
      Subtype.ext (by
        simp [SimpleGraph.Iso.lineGraph, SimpleGraph.Copy.lineGraph,
          SimpleGraph.Copy.toLineGraphEmbedding, c])
    exact (SimpleGraph.Iso.isRichEdge_iff eV _ _).mpr
      (he ▸ (hrichC s j hne).comp_of_injective eC.injective)

/-- **Lemma `c-even-leaves`** (`\label{c-even-leaves}`): for every integer `k ≥ 6` with
`k % 4 = 2`, `rn(K_{3k}) ≤ 6k - 3`. -/
theorem richNeighborChromaticIndex_completeGraph_evenLeaves {k : ℕ} (hk : 6 ≤ k)
    (hmod : k % 4 = 2) :
    (completeGraph (Fin (3 * k))).richNeighborChromaticIndex ≤ ((6 * k - 3 : ℕ) : ℕ∞) := by
  rcases exists_richNeighbor_threeStars_evenLeaves hk hmod with
    ⟨_, _, _, _, _, _, _, φ, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hφ, -⟩
  exact SimpleGraph.richNeighborChromaticIndex_le_of_exists ⟨φ, hφ⟩

end EvenLeaves

end Papers.arxiv_2610_21036
