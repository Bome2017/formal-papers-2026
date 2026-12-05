module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Yuan Li, "Quantum bootstrap product
   codes", arXiv:2601.22363 (v1), https://arxiv.org/abs/2601.22363. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22363.TetraDigitDuality

import Mathlib.Tactic.FinCases

/-!
# Geometric and Syndrome Structures of QBP and Tetra-Digit Codes

Formalizes the geometric error configurations and syndrome characterizations in Figs. 3(b), 4, and
S1(b)-(c) of *Quantum bootstrap product codes* (`arXiv:2601.22363v1`) under standard Lean axioms:

1. **Fig. 3(b) (`QBP20260129.tex:259`, `(3, 2, 0)` QBP X-cube)**:
   rectangular membrane `xcubeRectMembrane L a b` yields exact `4` point-like corner syndromes.
2. **Fig. S1(b) (`QBP20260129.tex:1260, 1264`, `[0, 1, 2, 3]` X-cube)**:
   logical `X`-string `xcubeTDLogicalXString` and 3-syndrome turning string `xcubeTurningXString`.
3. **Fig. S1(c) (`QBP20260129.tex:1260, 1266`, `[1, 2, 3, 4]` TD code)**:
   folded membrane `td1234FoldedMembrane` with hinge cancellation and degree-`3` junctions.
4. **Fig. 4 (`QBP20260129.tex:270`, `[2, 3, 4, 4]` 4D TD code)**:
   point-like `Z`-error endpoints (weight `2`) and closed 2D membrane `Z`-syndrome (`4 * a + 2`).

## Main declarations

* `Papers.arxiv_2601_22363.xcubeRectMembrane`, `xcubeRectMembrane_zSyndrome_support`,
  `xcubeRectMembrane_zSyndrome_card`, `xcubeRectMembrane_4_2_3_syndrome_card`.
* `Papers.arxiv_2601_22363.xcubeTDLogicalXString`, `xcubeTurningXString`,
  `xcubeTurningXString_excited_vertices`.
* `Papers.arxiv_2601_22363.td1234FoldedMembrane`, `td1234FoldedMembrane_hinge_syndrome`,
  `td1234FoldedMembrane_junction_degree`.
* `Papers.arxiv_2601_22363.td2344SingleCube_zSyndrome_card`, `td2344Prism`,
  `td2344Prism_xSyndrome_card`, `td2344Prism_xSyndrome_card_one`.

## Source correspondence

* `QBP20260129.tex:259, 270, 1260-1266` (Figs. 3(b), 4, S1(b)-(c)).
-/

public section

namespace Papers.arxiv_2601_22363

open Finset Matrix Module PiTensorProduct QuantumCoding
open scoped TensorProduct

/-! ### Shared Lattice and Boundary Helpers -/

section Helpers

private lemma fin_ne_add_one {L : ℕ} [NeZero L] (hL : 2 ≤ L) (b : Fin L) : b ≠ b + 1 := fun h ↦ by
  have hv := congrArg Fin.val (add_left_cancel (h.symm.trans (add_zero b).symm))
  simp [Nat.mod_eq_of_lt (by omega : 1 < L)] at hv

private lemma fin_sub_one_ne_self {L : ℕ} [NeZero L] (hL : 2 ≤ L) (u : Fin L) : u - 1 ≠ u :=
  fun h ↦ fin_ne_add_one hL (u - 1) (by rw [sub_add_cancel]; exact h)

private lemma zmod2_eq_ite_one {x : ZMod 2} {P : Prop} [Decidable P] (h : x ≠ 0 ↔ P) :
    x = if P then 1 else 0 := by
  rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x with rfl | rfl <;>
    [simp [h.not.mp (not_not.mpr rfl)]; simp [h.mp one_ne_zero]]

private lemma rep1D_single_ne_zero {L : ℕ} [NeZero L] (hL : 2 ≤ L) (b c : Fin L) :
    (rep1DCode L).δ (Pi.single b 1) c ≠ 0 ↔ c = b ∨ c = b + 1 := by
  rw [rep1DCode_δ_single]; have hL1 : L ≠ 1 := by omega
  by_cases h1 : c = b <;> by_cases h2 : c = b + 1
  · exact absurd (h1.symm.trans h2) (fin_ne_add_one hL b)
  · simp [h1, hL1]
  · simp [h2, hL1]
  · simp [h1, h2]

private lemma sum_rep1D_single_lt_ne_zero {L a : ℕ} [NeZero L] (hL : 2 ≤ L)
    (ha1 : 1 ≤ a) (haL : a < L) (u : Fin L) :
    (∑ x : Fin L, if x.1 < a then (rep1DCode L).δ (Pi.single x 1) u else 0) ≠ 0 ↔
      u.1 = 0 ∨ u.1 = a := by
  have hterm (x : Fin L) : (if x.1 < a then (rep1DCode L).δ (Pi.single x 1) u else 0) =
      if x.1 < a ∧ (u = x ∨ u = x + 1) then (1 : ZMod 2) else 0 := by
    rw [zmod2_eq_ite_one (rep1D_single_ne_zero hL x u)]; by_cases h : x.1 < a <;> simp [h]
  have hsum : (∑ x : Fin L, if x.1 < a then (rep1DCode L).δ (Pi.single x 1) u else 0) =
      (if u.1 < a then 1 else 0) + (if (u - 1).1 < a then 1 else 0) := by
    simp_rw [hterm]
    rw [← sum_subset (subset_univ ({u, u - 1} : Finset (Fin L))) (fun x _ hx ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by
        simp only [mem_insert, mem_singleton, not_or] at hx; rintro (rfl | rfl) <;> simp_all)),
      sum_pair (fin_sub_one_ne_self hL u).symm]
    congr 1 <;> simp [sub_add_cancel, fin_ne_add_one hL]
  rw [hsum]
  have hnz : ((if u.1 < a then (1 : ZMod 2) else 0) + (if (u - 1).1 < a then 1 else 0) ≠ 0) ↔
      ((u.1 < a) ≠ ((u - 1).1 < a)) := by
    by_cases p1 : u.1 < a <;> by_cases p2 : (u - 1).1 < a <;>
      simp only [p1, p2, ↓reduceIte, ne_eq, add_zero, zero_add] <;> decide
  refine hnz.trans ?_
  have h1v : (1 : Fin L).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < L)]
  by_cases hu0 : u = 0
  · subst hu0
    have hp : (0 - 1 : Fin L).1 = L - 1 := by
      rw [Fin.val_sub, Fin.val_zero, h1v, add_zero, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
    rw [eq_true (by simp; omega : (0 : Fin L).1 < a),
      eq_false (by rw [hp]; omega : ¬((0 - 1 : Fin L).1 < a))]; simp
  · have hup : 0 < u.1 := Nat.pos_of_ne_zero fun h ↦ hu0 (Fin.ext h)
    have hle : (1 : Fin L) ≤ u := Fin.le_def.mpr (by rw [h1v]; exact hup)
    have hp : (u - 1).1 = u.1 - 1 := (Fin.sub_val_of_le hle).trans (by rw [h1v])
    rw [hp]; have hiff : ((u.1 < a) ≠ (u.1 - 1 < a)) ↔ u.1 = a := by
      by_cases h1 : u.1 < a <;> by_cases h2 : u.1 - 1 < a <;> simp [h1, h2] <;> omega
    exact hiff.trans ⟨Or.inr, fun h ↦ h.resolve_left hup.ne'⟩

private lemma sum_rep1D_single_lt_eq_ite {L a : ℕ} [NeZero L] (hL : 2 ≤ L)
    (ha1 : 1 ≤ a) (haL : a < L) (u : Fin L) :
    (∑ x : Fin L, if x.1 < a then (rep1DCode L).δ (Pi.single x 1) u else 0) =
      if u.1 = 0 ∨ u.1 = a then 1 else 0 :=
  zmod2_eq_ite_one (sum_rep1D_single_lt_ne_zero hL ha1 haL u)

private lemma card_fin_lt (L a : ℕ) (haL : a ≤ L) :
    (univ.filter fun u : Fin L ↦ u.1 < a).card = a :=
  (Fintype.card_coe _).symm.trans ((Fintype.card_congr
    ⟨fun ⟨u, hu⟩ ↦ ⟨u.1, (mem_filter.mp hu).2⟩,
      fun k ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 haL⟩, mem_filter.mpr ⟨mem_univ _, k.2⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (Fintype.card_fin a))

private lemma card_triple {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 := by
  rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]

private lemma card_quad {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [card_insert_of_notMem (by simp [hab, hac, had]), card_triple hbc hbd hcd]

private lemma sum_indicator_image {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) [DecidablePred P] (f : α → β) (hf : Function.Injective f)
    (g s : β → ZMod 2) (hs : ∀ q : β, s q ≠ 0 ↔ ∃ x : α, P x ∧ q = f x) :
    (∑ q : β, g q * s q) = ∑ x : α, if P x then g (f x) else 0 := by
  classical
  have hs' (q : β) : g q * s q = if q ∈ (univ.filter P).image f then g q else 0 := by
    split_ifs with hq
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
      rw [(zmod2_eq_ite_one (hs (f x))).trans
        (ite_eq_left ⟨x, (mem_filter.mp hx).2, rfl⟩), mul_one]
    · rw [not_not.mp ((hs q).not.mpr fun ⟨x, hx, he⟩ ↦ hq (mem_image.mpr
        ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, he.symm⟩)), mul_zero]
  simp_rw [hs', ← sum_filter, filter_mem_eq_inter, univ_inter, sum_image (fun _ _ _ _ h ↦ hf h)]

private lemma sum_indicator_image₂ {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂] [Fintype β]
    (P : α₁ → α₂ → Prop) [∀ x₁, DecidablePred (P x₁)]
    (f : α₁ → α₂ → β) (hf : Function.Injective (fun p : α₁ × α₂ ↦ f p.1 p.2))
    (g s : β → ZMod 2) (hs : ∀ q : β, s q ≠ 0 ↔ ∃ x₁ : α₁, ∃ x₂ : α₂, P x₁ x₂ ∧ q = f x₁ x₂) :
    (∑ q : β, g q * s q) = ∑ x₁ : α₁, ∑ x₂ : α₂, if P x₁ x₂ then g (f x₁ x₂) else 0 :=
  (sum_indicator_image (fun p : α₁ × α₂ ↦ P p.1 p.2) (fun p ↦ f p.1 p.2) hf g s
    (fun q ↦ (hs q).trans ⟨fun ⟨x₁, x₂, h⟩ ↦ ⟨(x₁, x₂), h⟩, fun ⟨p, h⟩ ↦ ⟨p.1, p.2, h⟩⟩)).trans
    (Fintype.sum_prod_type _)

private lemma repr_monomialOp_globalBasis {p : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    [∀ i, DecidableEq (Bit i)] [∀ i, DecidableEq (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (S : Finset (Fin p)) (x y : Π i : Fin p, Bit i ⊕ Check i) :
    (globalBasis (Bit := Bit) (Check := Check)).repr (monomialOp C S (globalBasis x)) y =
      ∏ i : Fin p, if i ∈ S then
        (match x i, y i with | .inl b, .inr c => (C i).δ (Pi.single b 1) c | _, _ => 0)
      else if x i = y i then 1 else 0 := by
  classical
  rw [globalBasis_apply, monomialOp_tprod, globalBasis_repr_tprod]
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · simp only [ite_eq_left hi]; cases x i <;> cases y i <;>
      simp [extDiff_apply, localSpaceBasis_repr_apply]
  · simp only [ite_eq_right hi, Basis.repr_self, Finsupp.single_apply]

private lemma tdCode_hZ_of_sdiff_singleton {D L d_n d_s d_l : ℕ} [NeZero L]
    (z : TDZCheckIdx D L d_n d_l) (q : TDCellIdx D L d_s) (m : Fin D)
    (hm : q.1.1 \ z.1.1.1 = {m}) (hsub : z.1.1.1 ⊆ q.1.1 ∧ q.1.1 ⊆ z.1.1.2) :
    (tdCode D L d_n d_s d_l).hZ z q = (if ∀ i ≠ m, q.2 i = z.2 i then 1 else 0) *
      (rep1DCode L).δ (Pi.single (q.2 m) 1) (z.2 m) := by
  rw [tdCode_def]; dsimp only
  rw [tdHZMatrix_apply, ite_eq_left hsub, hm, prod_singleton]; congr 1
  by_cases h : ∀ i ≠ m, q.2 i = z.2 i
  · rw [ite_eq_left h]; exact prod_eq_one fun i hi ↦ ite_eq_left (h i (by simpa using hi))
  · rw [ite_eq_right h]; push Not at h; obtain ⟨i₀, hi₀m, hi₀ne⟩ := h
    exact prod_eq_zero (mem_compl.mpr (by simpa using hi₀m)) (ite_eq_right hi₀ne)

private lemma tdCode_hZ_eq_zero_of_not_subset {D L d_n d_s d_l : ℕ} [NeZero L]
    (z : TDZCheckIdx D L d_n d_l) (q : TDCellIdx D L d_s)
    (hnot : ¬ (z.1.1.1 ⊆ q.1.1 ∧ q.1.1 ⊆ z.1.1.2)) : (tdCode D L d_n d_s d_l).hZ z q = 0 := by
  rw [tdCode_def]; dsimp only; rw [tdHZMatrix_apply, ite_eq_right hnot]

end Helpers

/-! ### 1. Fig. 3(b): Four Point-Like Corner `Z`-Syndromes in `(3, 2, 0)` QBP -/

section Fig3bCornerSyndromes

/-- A `{1, 2}`-plane plaquette at `(0, x₁, x₂)` in the `(3, 2, 0)` X-cube QBP lattice. -/
def xcubePlaquette12 {L : ℕ} [NeZero L] (x₁ x₂ : Fin L) :
    TPBasisIdx (fun _ : Fin 3 ↦ Fin L) (fun _ : Fin 3 ↦ Fin L) 2 :=
  ⟨![.inr 0, .inl x₁, .inl x₂], by
    rw [show bitSupport (![.inr 0, .inl x₁, .inl x₂] : Fin 3 → Fin L ⊕ Fin L) = {1, 2} from
      ext fun i ↦ by fin_cases i <;> simp [mem_bitSupport_iff]]; decide⟩

/-- A `0`-cell vertex `v : Fin 3 → Fin L` embedded into `TPBasisIdx ... 0`. -/
def xcubeVertex3 {L : ℕ} [NeZero L] (v : Fin 3 → Fin L) :
    TPBasisIdx (fun _ : Fin 3 ↦ Fin L) (fun _ : Fin 3 ↦ Fin L) 0 :=
  ⟨fun i ↦ .inr (v i), by
    rw [show bitSupport (fun i : Fin 3 ↦ (.inr (v i) : Fin L ⊕ Fin L)) = ∅ from
      ext fun i ↦ by simp [mem_bitSupport_iff]]; rfl⟩

/-- Rectangular `a × b` membrane of `{1, 2}`-plaquettes `[.inr 0, .inl x₁, .inl x₂]` with
`x₁.1 < a ∧ x₂.1 < b` in `fractonQBPCode 3 L` (`QBP20260129.tex:259`, Fig. 3(b)). -/
def xcubeRectMembrane (L a b : ℕ) [NeZero L] :
    TPBasisIdx (fun _ : Fin 3 ↦ Fin L) (fun _ : Fin 3 ↦ Fin L) 2 → ZMod 2 :=
  fun q ↦ if ∃ x₁ x₂ : Fin L, x₁.1 < a ∧ x₂.1 < b ∧ q = xcubePlaquette12 x₁ x₂ then 1 else 0

/-- Definitional unfolding of `xcubeRectMembrane`. -/
theorem xcubeRectMembrane_def (L a b : ℕ) [NeZero L] :
    xcubeRectMembrane L a b =
      (fun q ↦ if ∃ x₁ x₂ : Fin L, x₁.1 < a ∧ x₂.1 < b ∧ q = xcubePlaquette12 x₁ x₂
        then 1 else 0) := (rfl)

private lemma fractonQBPCode3_hX_plaquette12 {L : ℕ} [NeZero L] (v : Fin 3 → Fin L)
    (x₁ x₂ : Fin L) :
    (fractonQBPCode 3 L).hX (xcubeVertex3 v) (xcubePlaquette12 x₁ x₂) =
      (if v 0 = 0 then 1 else 0) *
        (rep1DCode L).δ (Pi.single x₁ 1) (v 1) * (rep1DCode L).δ (Pi.single x₂ 1) (v 2) := by
  rw [← qbpPQ0Code_fractonQBPCode_eq 3 L]
  change (qbpPQ0Code 3 2 L).hX (xcubeVertex3 v) (xcubePlaquette12 x₁ x₂) = _
  rw [qbpPQ0Code_hX_apply, qbpBoundary1Poly_def, Nat.sub_zero, elemSym_def, map_sum,
    LinearMap.sum_apply, map_sum, ← Finsupp.lapply_apply (R := ZMod 2) (xcubeVertex3 v).1,
    map_sum]
  simp_rw [Finsupp.lapply_apply]; rw [sum_eq_single ({1, 2} : Finset (Fin 3))]
  · rw [polyRep_monomial, repr_monomialOp_globalBasis, Fin.prod_univ_three]
    simp [xcubePlaquette12, xcubeVertex3, eq_comm]
  · intro S hS hSne; rw [polyRep_monomial, repr_monomialOp_globalBasis]
    have h0 : (0 : Fin 3) ∈ S := by
      rcases mem_powersetCard.mp hS with ⟨_, hSc⟩; by_contra h0n
      exact hSne (eq_of_subset_of_card_le (fun i hi ↦ by
        fin_cases i <;> first | exact absurd hi h0n | decide) (by rw [hSc]; decide))
    refine prod_eq_zero (mem_univ (0 : Fin 3)) ?_; simp [ite_eq_left h0, xcubePlaquette12]
  · intro h; exact absurd (by decide : ({1, 2} : Finset (Fin 3)) ∈ powersetCard 2 univ) h

private lemma xcubePlaquette12_injective {L : ℕ} [NeZero L] :
    Function.Injective (fun p : Fin L × Fin L ↦ xcubePlaquette12 p.1 p.2) := fun _ _ h ↦
  Prod.ext (by simpa [xcubePlaquette12] using congrFun (congrArg Subtype.val h) 1)
    (by simpa [xcubePlaquette12] using congrFun (congrArg Subtype.val h) 2)

private lemma xcubeVertex3_injective {L : ℕ} [NeZero L] :
    Function.Injective (xcubeVertex3 (L := L)) := fun _ _ h ↦ funext fun i ↦
  Sum.inr.inj (congrFun (congrArg Subtype.val h) i)

private lemma tp0_eq_xcubeVertex3 {L : ℕ} [NeZero L]
    (c : TPBasisIdx (fun _ : Fin 3 ↦ Fin L) (fun _ : Fin 3 ↦ Fin L) 0) :
    ∃ v : Fin 3 → Fin L, c = xcubeVertex3 v := by
  have hv (i : Fin 3) : ∃ u : Fin L, c.1 i = .inr u := by
    cases hci : c.1 i with
    | inl b => exact absurd (card_eq_zero.mp c.2 ▸ (mem_bitSupport_iff c.1 i).mpr ⟨b, hci⟩)
                 (notMem_empty i)
    | inr u => exact ⟨u, rfl⟩
  choose v hv using hv; exact ⟨v, Subtype.ext (funext hv)⟩

/-- Exact `Z`-error syndrome support of `xcubeRectMembrane L a b` in `fractonQBPCode 3 L`
(`QBP20260129.tex:259`, Fig. 3(b)): the four corners `(0,0,0), (0,a,0), (0,0,b), (0,a,b)`. -/
theorem xcubeRectMembrane_zSyndrome_support {L a b : ℕ} [NeZero L] (hL : 2 ≤ L)
    (ha1 : 1 ≤ a) (haL : a < L) (hb1 : 1 ≤ b) (hbL : b < L) :
    CSSCode.support ((fractonQBPCode 3 L).zSyndrome (xcubeRectMembrane L a b)) =
      {xcubeVertex3 ![0, 0, 0], xcubeVertex3 ![0, ⟨a, haL⟩, 0],
        xcubeVertex3 ![0, 0, ⟨b, hbL⟩], xcubeVertex3 ![0, ⟨a, haL⟩, ⟨b, hbL⟩]} := by
  classical
  have hsyn (v : Fin 3 → Fin L) :
      (fractonQBPCode 3 L).zSyndrome (xcubeRectMembrane L a b) (xcubeVertex3 v) =
        (if v 0 = 0 then 1 else 0) *
          (∑ x₁ : Fin L, if x₁.1 < a then (rep1DCode L).δ (Pi.single x₁ 1) (v 1) else 0) *
          (∑ x₂ : Fin L, if x₂.1 < b then (rep1DCode L).δ (Pi.single x₂ 1) (v 2) else 0) := by
    rw [CSSCode.zSyndrome_def, Matrix.mulVec_apply, dotProduct]; simp_rw [Matrix.row_apply]
    rw [sum_indicator_image₂ (fun x₁ x₂ : Fin L ↦ x₁.1 < a ∧ x₂.1 < b)
      xcubePlaquette12 xcubePlaquette12_injective
      (fun q ↦ (fractonQBPCode 3 L).hX (xcubeVertex3 v) q) (xcubeRectMembrane L a b)
      (by simp [xcubeRectMembrane_def, and_assoc])]
    have hterm (x₁ x₂ : Fin L) : (if x₁.1 < a ∧ x₂.1 < b then
          (fractonQBPCode 3 L).hX (xcubeVertex3 v) (xcubePlaquette12 x₁ x₂) else 0) =
          (if v 0 = 0 then (1 : ZMod 2) else 0) *
            ((if x₁.1 < a then (rep1DCode L).δ (Pi.single x₁ 1) (v 1) else 0) *
              (if x₂.1 < b then (rep1DCode L).δ (Pi.single x₂ 1) (v 2) else 0)) := by
      by_cases h1 : x₁.1 < a <;> by_cases h2 : x₂.1 < b <;>
        simp [h1, h2, fractonQBPCode3_hX_plaquette12]
    simp_rw [hterm, ← mul_sum, ← sum_mul, mul_assoc]
  ext c; obtain ⟨v, rfl⟩ := tp0_eq_xcubeVertex3 c
  rw [CSSCode.mem_support_iff, hsyn, mul_ne_zero_iff, mul_ne_zero_iff,
    sum_rep1D_single_lt_ne_zero hL ha1 haL, sum_rep1D_single_lt_ne_zero hL hb1 hbL]
  simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not, mem_insert, mem_singleton]
  have heq_v (w : Fin 3 → Fin L) :
      xcubeVertex3 v = xcubeVertex3 w ↔ v 0 = w 0 ∧ v 1 = w 1 ∧ v 2 = w 2 :=
    ⟨fun h ↦ ⟨congrFun (xcubeVertex3_injective h) 0, congrFun (xcubeVertex3_injective h) 1,
        congrFun (xcubeVertex3_injective h) 2⟩,
      fun ⟨h0, h1, h2⟩ ↦ congrArg xcubeVertex3 (funext fun i ↦ by fin_cases i <;> assumption)⟩
  simp only [heq_v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.ext_iff,
    Fin.val_zero]; tauto

/-- Every rectangular `a × b` membrane in `fractonQBPCode 3 L` produces syndrome weight `4`. -/
theorem xcubeRectMembrane_zSyndrome_card {L a b : ℕ} [NeZero L] (hL : 2 ≤ L)
    (ha1 : 1 ≤ a) (haL : a < L) (hb1 : 1 ≤ b) (hbL : b < L) :
    (CSSCode.support ((fractonQBPCode 3 L).zSyndrome (xcubeRectMembrane L a b))).card = 4 := by
  rw [xcubeRectMembrane_zSyndrome_support hL ha1 haL hb1 hbL]
  have ha0 : (⟨a, haL⟩ : Fin L) ≠ 0 := Fin.ne_of_val_ne (by dsimp; omega)
  have hb0 : (⟨b, hbL⟩ : Fin L) ≠ 0 := Fin.ne_of_val_ne (by dsimp; omega)
  have hne {w₁ w₂ : Fin 3 → Fin L} (i : Fin 3) (h : w₁ i ≠ w₂ i) :
      xcubeVertex3 w₁ ≠ xcubeVertex3 w₂ := fun e ↦ h (congrFun (xcubeVertex3_injective e) i)
  exact card_quad (hne 1 ha0.symm) (hne 2 hb0.symm) (hne 1 ha0.symm)
    (hne 2 hb0.symm) (hne 2 hb0.symm) (hne 1 ha0.symm)

/-- Concrete Fig. 3(b) non-vacuity instance (`L = 4`, `2 × 3` rectangle): syndrome weight `4`. -/
theorem xcubeRectMembrane_4_2_3_syndrome_card :
    (CSSCode.support ((fractonQBPCode 3 4).zSyndrome (xcubeRectMembrane 4 2 3))).card = 4 :=
  xcubeRectMembrane_zSyndrome_card (by decide) (by decide) (by decide) (by decide) (by decide)

end Fig3bCornerSyndromes

/-! ### 2. Fig. S1(b): `[0, 1, 2, 3]` X-Cube Logical String `L_y^X` & Turning String `l^e` -/

section FigS1bTurningString

/-- A `1`-cell link along axis `k : Fin D` rooted at vertex `x : Fin D → Fin L`. -/
def tdCell1 {D L : ℕ} (k : Fin D) (x : Fin D → Fin L) : TDCellIdx D L 1 :=
  ⟨⟨{k}, card_singleton k⟩, x⟩

/-- Definitional unfolding of `tdCell1`. -/
theorem tdCell1_def {D L : ℕ} (k : Fin D) (x : Fin D → Fin L) :
    tdCell1 k x = ⟨⟨{k}, card_singleton k⟩, x⟩ := (rfl)

private lemma tdCell1_injective {D L : ℕ} (k : Fin D) :
    Function.Injective (tdCell1 (D := D) (L := L) k) := fun _ _ h ↦ congrArg Prod.snd h

/-- Noncontractible logical `X`-string `L_y^X` (`0`-plane `{1}`-links along axis `1`) in the
`[0, 1, 2, 3]` X-cube code `xcubeTDCode L` (`QBP20260129.tex:1260, 1264`, Fig. S1(b)). -/
def xcubeTDLogicalXString (L : ℕ) [NeZero L] : TDCellIdx 3 L 1 → ZMod 2 :=
  fun q ↦ if ∃ t : Fin L, q = tdCell1 1 ![0, t, 0] then 1 else 0

/-- Definitional unfolding of `xcubeTDLogicalXString`. -/
theorem xcubeTDLogicalXString_def (L : ℕ) [NeZero L] :
    xcubeTDLogicalXString L =
      (fun q ↦ if ∃ t : Fin L, q = tdCell1 1 ![0, t, 0] then 1 else 0) := (rfl)

/-- Dual-lattice identification: `xcubeTDLogicalXString L` is the `tdDualPullback` of
`logicalXString 3 L`. -/
theorem xcubeTDLogicalXString_eq_tdDualPullback (L : ℕ) [NeZero L] :
    xcubeTDLogicalXString L =
      tdDualPullback 3 2 L 1 (by decide) rfl (logicalXString 3 L (by decide)) := by
  ext ⟨⟨S, hS⟩, x⟩
  simp only [xcubeTDLogicalXString_def, tdDualPullback_apply, logicalXString_def]
  congr 1; apply propext; constructor
  · rintro ⟨t, ht⟩
    have hSeq : S = {1} := congrArg Subtype.val (congrArg Prod.fst ht)
    have hxeq : x = ![0, t, 0] := congrArg Prod.snd ht
    refine ⟨-t, funext fun i ↦ ?_⟩; rw [tdDualQubitEquiv_apply]; fin_cases i <;> simp [hSeq, hxeq]
  · rintro ⟨u, hu⟩
    have h0 := congrFun hu 0; have h1 := congrFun hu 1; have h2 := congrFun hu 2
    rw [tdDualQubitEquiv_apply] at h0 h1 h2
    have h1m : (1 : Fin 3) ∈ S := by
      by_contra h1n; rw [ite_eq_left (mem_compl.mpr h1n)] at h1; cases h1
    have hS1 : S = {1} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr h1m)
      (by rw [hS]; decide)).symm
    rw [ite_eq_left (by rw [hS1]; decide : (0 : Fin 3) ∈ Sᶜ)] at h0
    rw [ite_eq_left (by rw [hS1]; decide : (2 : Fin 3) ∈ Sᶜ)] at h2
    have hx0 : x 0 = 0 := by simpa using h0
    have hx2 : x 2 = 0 := by simpa using h2
    refine ⟨x 1, Prod.ext (Subtype.ext hS1) (funext fun i ↦ ?_)⟩
    fin_cases i
    · exact hx0
    · rfl
    · exact hx2

/-- Hamming weight of `xcubeTDLogicalXString L` is `L`. -/
theorem hammingNorm_xcubeTDLogicalXString (L : ℕ) [NeZero L] :
    hammingNorm (xcubeTDLogicalXString L) = L := by
  classical
  rw [← CSSCode.card_support_eq_hammingNorm]
  have hsupp : CSSCode.support (xcubeTDLogicalXString L) =
      univ.image (fun t : Fin L ↦ tdCell1 (D := 3) (L := L) 1 ![0, t, 0]) := by
    ext q; simp only [CSSCode.mem_support_iff, xcubeTDLogicalXString_def, mem_image, mem_univ,
      true_and, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, ht.symm⟩, fun ⟨t, ht⟩ ↦ ⟨t, ht.symm⟩⟩
  rw [hsupp, card_image_of_injective _ (fun _ _ h ↦ by
    simpa using congrFun (tdCell1_injective 1 h) 1), card_univ, Fintype.card_fin]

/-- `xcubeTDLogicalXString L` is an `X`-normalizer of `xcubeTDCode L`. -/
theorem xcubeTDLogicalXString_mem_xNormalizerCode (L : ℕ) [NeZero L] :
    xcubeTDLogicalXString L ∈ (xcubeTDCode L).xNormalizerCode := by
  rw [xcubeTDLogicalXString_eq_tdDualPullback, xcubeTDCode_def,
    tdCode_xNormalizerCode_eq_map 3 2 L 0 1 2 (by decide) (by decide) rfl rfl rfl,
    qbpPQ0Code_fractonQBPCode_eq]
  exact Submodule.mem_map_of_mem (logicalXString_mem_xNormalizerCode 3 L (by decide))

/-- `xcubeTDLogicalXString L` is a nontrivial logical operator (`∉ xStabilizerCode`). -/
theorem xcubeTDLogicalXString_notMem_xStabilizerCode (L : ℕ) [NeZero L] :
    xcubeTDLogicalXString L ∉ (xcubeTDCode L).xStabilizerCode := by
  rw [xcubeTDLogicalXString_eq_tdDualPullback, xcubeTDCode_def,
    tdCode_xStabilizerCode_eq_map 3 2 L 0 1 2 (by decide) rfl, qbpPQ0Code_fractonQBPCode_eq,
    Submodule.mem_map]
  rintro ⟨w, hw, heq⟩; rw [(tdDualPullback 3 2 L 1 (by decide) rfl).injective heq] at hw
  exact logicalXString_notMem_xStabilizerCode 3 L (by decide) hw

/-- L-shaped turning `X`-error string `l^e` in `xcubeTDCode L` (`QBP20260129.tex:1260, 1264`,
Fig. S1(b)): `a` links along axis `1` from `(0, 0, 0)` to `(0, a, 0)` then `b` along axis `0`. -/
def xcubeTurningXString (L a b : ℕ) [NeZero L] : TDCellIdx 3 L 1 → ZMod 2 :=
  fun q ↦ if (∃ x₁ : Fin L, x₁.1 < a ∧ q = tdCell1 1 ![0, x₁, 0]) ∨
      (∃ x₀ : Fin L, x₀.1 < b ∧ q = tdCell1 0 ![x₀, Fin.ofNat L a, 0])
    then 1 else 0

/-- Definitional unfolding of `xcubeTurningXString`. -/
theorem xcubeTurningXString_def (L a b : ℕ) [NeZero L] :
    xcubeTurningXString L a b =
      (fun q ↦ if (∃ x₁ : Fin L, x₁.1 < a ∧ q = tdCell1 1 ![0, x₁, 0]) ∨
          (∃ x₀ : Fin L, x₀.1 < b ∧ q = tdCell1 0 ![x₀, Fin.ofNat L a, 0])
        then 1 else 0) := (rfl)

private lemma xcube_seg_xSyndrome {L len : ℕ} [NeZero L] (hL : 2 ≤ L)
    (hl1 : 1 ≤ len) (hlL : len < L) (k : Fin 3) (base : Fin 3 → Fin L)
    (s : TDCellIdx 3 L 1 → ZMod 2)
    (hs : ∀ q, s q ≠ 0 ↔ ∃ t : Fin L, t.1 < len ∧ q = tdCell1 k (Function.update base k t))
    (NP : {NP : Finset (Fin 3) × Finset (Fin 3) // NP.1.card = 0 ∧ NP.2.card = 2 ∧ NP.1 ⊆ NP.2})
    (v : Fin 3 → Fin L) :
    (xcubeTDCode L).xSyndrome s ⟨NP, v⟩ =
      if k ∈ NP.1.2 ∧ (∀ i ≠ k, v i = base i) ∧ ((v k).1 = 0 ∨ (v k).1 = len)
      then 1 else 0 := by
  classical
  have hinj : Function.Injective (fun t : Fin L ↦ tdCell1 (D := 3) (L := L) k
      (Function.update base k t)) := fun _ _ h ↦ by simpa using congrFun (tdCell1_injective k h) k
  rw [CSSCode.xSyndrome_def, Matrix.mulVec_apply, dotProduct]; simp_rw [Matrix.row_apply]
  rw [sum_indicator_image (fun t : Fin L ↦ t.1 < len) _ hinj
    (fun q ↦ (xcubeTDCode L).hZ ⟨NP, v⟩ q) s hs]
  have hterm (t : Fin L) :
      (if t.1 < len then (xcubeTDCode L).hZ ⟨NP, v⟩ (tdCell1 k (Function.update base k t))
        else 0) = if k ∈ NP.1.2 ∧ ∀ i ≠ k, v i = base i then
          (if t.1 < len then (rep1DCode L).δ (Pi.single t 1) (v k) else 0) else 0 := by
    by_cases ht : t.1 < len
    · rw [ite_eq_left ht, ite_eq_left ht, xcubeTDCode_def]
      by_cases hk : k ∈ NP.1.2
      · have h0 : NP.1.1 = ∅ := card_eq_zero.mp NP.2.1
        rw [tdCode_hZ_of_sdiff_singleton ⟨NP, v⟩ (tdCell1 k (Function.update base k t)) k
          (by simp [tdCell1, h0]) (by simp [tdCell1, h0, hk])]
        have hco : (∀ i ≠ k, (Function.update base k t) i = v i) ↔ ∀ i ≠ k, v i = base i :=
          ⟨fun h i hi ↦ (h i hi).symm.trans (Function.update_of_ne hi _ _),
            fun h i hi ↦ (Function.update_of_ne hi _ _).trans (h i hi).symm⟩
        simp only [tdCell1, Function.update_self, hco]
        by_cases hvb : ∀ i ≠ k, v i = base i <;> simp [hk, hvb]
      · rw [tdCode_hZ_eq_zero_of_not_subset ⟨NP, v⟩ _ (by simp [tdCell1, hk])]; simp [hk]
    · simp [ht]
  simp_rw [hterm]
  by_cases hc : k ∈ NP.1.2 ∧ ∀ i ≠ k, v i = base i
  · simp_rw [ite_eq_left hc]; rw [sum_rep1D_single_lt_eq_ite hL hl1 hlL]
    by_cases hv : (v k).1 = 0 ∨ (v k).1 = len
    · rw [ite_eq_left hv, ite_eq_left ⟨hc.1, hc.2, hv⟩]
    · rw [ite_eq_right hv, ite_eq_right (fun h ↦ hv h.2.2)]
  · simp_rw [ite_eq_right hc]; simp only [sum_const_zero]
    exact (ite_eq_right fun h ↦ hc ⟨h.1, h.2.1⟩).symm

/-- Exact 3-vertex syndrome characterization of `xcubeTurningXString L a b` in `xcubeTDCode L`
(`QBP20260129.tex:1260, 1264`, Fig. S1(b)): `(0, 0, 0)`, `(b, a, 0)`, and `(0, a, 0)`. -/
theorem xcubeTurningXString_excited_vertices {L a b : ℕ} [NeZero L] (hL : 2 ≤ L)
    (ha1 : 1 ≤ a) (haL : a < L) (hb1 : 1 ≤ b) (hbL : b < L) :
    (univ.filter fun v : Fin 3 → Fin L ↦
        ∃ NP, (xcubeTDCode L).xSyndrome (xcubeTurningXString L a b) ⟨NP, v⟩ ≠ 0) =
      {![0, 0, 0], ![0, ⟨a, haL⟩, 0], ![⟨b, hbL⟩, ⟨a, haL⟩, 0]} ∧
    (univ.filter fun v : Fin 3 → Fin L ↦
        ∃ NP, (xcubeTDCode L).xSyndrome (xcubeTurningXString L a b) ⟨NP, v⟩ ≠ 0).card = 3 := by
  classical
  let s₁ : TDCellIdx 3 L 1 → ZMod 2 := fun q ↦
    if ∃ t : Fin L, t.1 < a ∧ q = tdCell1 1 (Function.update ![0, 0, 0] 1 t) then 1 else 0
  let s₀ : TDCellIdx 3 L 1 → ZMod 2 := fun q ↦
    if ∃ t : Fin L, t.1 < b ∧ q = tdCell1 0 (Function.update ![0, ⟨a, haL⟩, 0] 0 t) then 1 else 0
  have hu1 (t : Fin L) : Function.update (![0, 0, 0] : Fin 3 → Fin L) 1 t = ![0, t, 0] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hu0 (t : Fin L) : Function.update (![0, ⟨a, haL⟩, 0] : Fin 3 → Fin L) 0 t =
      ![t, ⟨a, haL⟩, 0] := funext fun i ↦ by fin_cases i <;> rfl
  have hsplit : xcubeTurningXString L a b = s₁ + s₀ := by
    ext q; rw [xcubeTurningXString_def, Pi.add_apply,
      show Fin.ofNat L a = ⟨a, haL⟩ from Fin.ext (Nat.mod_eq_of_lt haL)]
    simp only [s₁, s₀, hu1, hu0]
    by_cases h1 : ∃ x₁ : Fin L, x₁.1 < a ∧ q = tdCell1 1 ![0, x₁, 0]
    · have h2 : ¬ ∃ x₀ : Fin L, x₀.1 < b ∧ q = tdCell1 0 ![x₀, ⟨a, haL⟩, 0] := by
        rintro ⟨_, _, hq⟩; obtain ⟨_, _, hq1⟩ := h1
        exact absurd (singleton_injective (congrArg Subtype.val
          (congrArg Prod.fst (hq1.symm.trans hq)))) (by decide)
      simp [h1, h2]
    · by_cases h2 : ∃ x₀ : Fin L, x₀.1 < b ∧ q = tdCell1 0 ![x₀, ⟨a, haL⟩, 0] <;> simp [h1, h2]
  have hs1 (NP) (v : Fin 3 → Fin L) : (xcubeTDCode L).xSyndrome s₁ ⟨NP, v⟩ =
      if (1 : Fin 3) ∈ NP.1.2 ∧ v 0 = 0 ∧ v 2 = 0 ∧ ((v 1).1 = 0 ∨ (v 1).1 = a)
      then 1 else 0 := by
    have hfor : (∀ i : Fin 3, i ≠ 1 → v i = (![0, 0, 0] : Fin 3 → Fin L) i) ↔
        v 0 = 0 ∧ v 2 = 0 :=
      ⟨fun h ↦ ⟨h 0 (by decide), h 2 (by decide)⟩, fun ⟨h0, h2⟩ i hi ↦ by fin_cases i <;> simp_all⟩
    rw [xcube_seg_xSyndrome hL ha1 haL 1 ![0, 0, 0] s₁ (by simp [s₁])]
    simp only [hfor, and_assoc]
  have hs0 (NP) (v : Fin 3 → Fin L) : (xcubeTDCode L).xSyndrome s₀ ⟨NP, v⟩ =
      if (0 : Fin 3) ∈ NP.1.2 ∧ v 1 = ⟨a, haL⟩ ∧ v 2 = 0 ∧ ((v 0).1 = 0 ∨ (v 0).1 = b)
      then 1 else 0 := by
    have hfor : (∀ i : Fin 3, i ≠ 0 → v i = (![0, ⟨a, haL⟩, 0] : Fin 3 → Fin L) i) ↔
        v 1 = ⟨a, haL⟩ ∧ v 2 = 0 :=
      ⟨fun h ↦ ⟨h 1 (by decide), h 2 (by decide)⟩, fun ⟨h1, h2⟩ i hi ↦ by fin_cases i <;> simp_all⟩
    rw [xcube_seg_xSyndrome hL hb1 hbL 0 ![0, ⟨a, haL⟩, 0] s₀ (by simp [s₀])]
    simp only [hfor, and_assoc]
  have ha0 : (⟨a, haL⟩ : Fin L) ≠ 0 := Fin.ne_of_val_ne (by dsimp; omega)
  have hb0 : (⟨b, hbL⟩ : Fin L) ≠ 0 := Fin.ne_of_val_ne (by dsimp; omega)
  have hfilt : (univ.filter fun v : Fin 3 → Fin L ↦
      ∃ NP, (xcubeTDCode L).xSyndrome (xcubeTurningXString L a b) ⟨NP, v⟩ ≠ 0) =
      {![0, 0, 0], ![0, ⟨a, haL⟩, 0], ![⟨b, hbL⟩, ⟨a, haL⟩, 0]} := by
    ext v; simp only [mem_filter, mem_univ, true_and, hsplit, CSSCode.xSyndrome_add,
      Pi.add_apply, hs1, hs0, mem_insert, mem_singleton]
    constructor
    · rintro ⟨NP, hne⟩
      have hPQ : (1 ∈ NP.1.2 ∧ v 0 = 0 ∧ v 2 = 0 ∧ ((v 1).1 = 0 ∨ (v 1).1 = a)) ∨
          (0 ∈ NP.1.2 ∧ v 1 = ⟨a, haL⟩ ∧ v 2 = 0 ∧ ((v 0).1 = 0 ∨ (v 0).1 = b)) := by
        by_contra hnot; simp only [not_or] at hnot
        rw [ite_eq_right hnot.1, ite_eq_right hnot.2] at hne; exact hne rfl
      have hmk3 {x₀ x₁ x₂ : Fin L} (h0 : v 0 = x₀) (h1 : v 1 = x₁) (h2 : v 2 = x₂) :
          v = ![x₀, x₁, x₂] := funext fun i ↦ by fin_cases i <;> assumption
      rcases hPQ with ⟨_, hv0, hv2, hv1 | hv1⟩ | ⟨_, hv1, hv2, hv0 | hv0⟩
      · exact Or.inl (hmk3 hv0 (Fin.ext hv1) hv2)
      · exact Or.inr (Or.inl (hmk3 hv0 (Fin.ext hv1) hv2))
      · exact Or.inr (Or.inl (hmk3 (Fin.ext hv0) hv1 hv2))
      · exact Or.inr (Or.inr (hmk3 (Fin.ext hv0) hv1 hv2))
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨(∅, {0, 1}), by decide, by decide, empty_subset _⟩, by simp [ha0.symm]⟩
      · exact ⟨⟨(∅, {0, 2}), by decide, by decide, empty_subset _⟩, by simp⟩
      · exact ⟨⟨(∅, {0, 1}), by decide, by decide, empty_subset _⟩, by simp [hb0]⟩
  refine ⟨hfilt, ?_⟩
  have hne {w₁ w₂ : Fin 3 → Fin L} (i : Fin 3) (h : w₁ i ≠ w₂ i) : w₁ ≠ w₂ :=
    fun e ↦ h (congrFun e i)
  rw [hfilt]; exact card_triple (hne 1 ha0.symm) (hne 1 ha0.symm) (hne 0 hb0.symm)

end FigS1bTurningString

/-! ### 3. Fig. S1(c): Non-Manifold-Like `Z`-Syndrome in `[1, 2, 3, 4]` TD Code -/

section FigS1cNonManifold

/-- A `2`-cell plaquette spanning distinct axes `a ≠ b : Fin D` rooted at `x : Fin D → Fin L`. -/
def tdCell2 {D L : ℕ} {a b : Fin D} (hab : a ≠ b) (x : Fin D → Fin L) :
    TDCellIdx D L 2 :=
  ⟨⟨{a, b}, card_pair hab⟩, x⟩

/-- Folded two-plane `X`-error membrane in `tdCode 4 L 1 2 3` combining `{0, 1}`-plaquettes
(`x₀ < a, x₁ < b, x₂ = 0, x₃ = 0`) and `{0, 2}`-plaquettes (`x₀ < a, x₁ = 0, x₂ < c, x₃ = 0`)
(`QBP20260129.tex:1260, 1266`, Fig. S1(c)). -/
def td1234FoldedMembrane (L a b c : ℕ) [NeZero L] : TDCellIdx 4 L 2 → ZMod 2 :=
  fun q ↦ if
      (∃ x₀ x₁ : Fin L, x₀.1 < a ∧ x₁.1 < b ∧
        q = tdCell2 (by decide : (0 : Fin 4) ≠ 1) ![x₀, x₁, 0, 0]) ∨
      (∃ x₀ x₂ : Fin L, x₀.1 < a ∧ x₂.1 < c ∧
        q = tdCell2 (by decide : (0 : Fin 4) ≠ 2) ![x₀, 0, x₂, 0])
    then 1 else 0

/-- Definitional unfolding of `td1234FoldedMembrane`. -/
theorem td1234FoldedMembrane_def (L a b c : ℕ) [NeZero L] :
    td1234FoldedMembrane L a b c =
      (fun q ↦ if
          (∃ x₀ x₁ : Fin L, x₀.1 < a ∧ x₁.1 < b ∧
            q = tdCell2 (by decide : (0 : Fin 4) ≠ 1) ![x₀, x₁, 0, 0]) ∨
          (∃ x₀ x₂ : Fin L, x₀.1 < a ∧ x₂.1 < c ∧
            q = tdCell2 (by decide : (0 : Fin 4) ≠ 2) ![x₀, 0, x₂, 0])
        then 1 else 0) := (rfl)

/-- Predicate asserting that a `1`-cell edge `e : TDCellIdx D L 1` is incident to vertex `v`. -/
def isTD1CellAtVertex {D L : ℕ} [NeZero L] (v : Fin D → Fin L) (e : TDCellIdx D L 1) : Prop :=
  ∃ k : Fin D, e.1.1 = {k} ∧ (∀ i ≠ k, e.2 i = v i) ∧ (v k = e.2 k ∨ v k = e.2 k + 1)

/-- Expansion lemma for `isTD1CellAtVertex`. -/
@[simp]
theorem isTD1CellAtVertex_iff {D L : ℕ} [NeZero L] (v : Fin D → Fin L) (e : TDCellIdx D L 1) :
    isTD1CellAtVertex v e ↔
      ∃ k : Fin D, e.1.1 = {k} ∧ (∀ i ≠ k, e.2 i = v i) ∧ (v k = e.2 k ∨ v k = e.2 k + 1) :=
  Iff.rfl

instance instDecidableIsTD1CellAtVertex {D L : ℕ} [NeZero L] (v : Fin D → Fin L)
    (e : TDCellIdx D L 1) : Decidable (isTD1CellAtVertex v e) :=
  decidable_of_iff _ (isTD1CellAtVertex_iff v e).symm

/-- Predicate asserting that a `1`-cell `e` supports at least one excited `Z`-check in
`tdCode D L 1 d_s d_l` under `X`-error `s`. -/
def isExcitedTD1Cell {D L d_s d_l : ℕ} [NeZero L] (s : TDCellIdx D L d_s → ZMod 2)
    (e : TDCellIdx D L 1) : Prop :=
  ∃ z : TDZCheckIdx D L 1 d_l,
    z.1.1.1 = e.1.1 ∧ z.2 = e.2 ∧ (tdCode D L 1 d_s d_l).xSyndrome s z ≠ 0

/-- Expansion lemma for `isExcitedTD1Cell`. -/
@[simp]
theorem isExcitedTD1Cell_iff {D L d_s d_l : ℕ} [NeZero L] (s : TDCellIdx D L d_s → ZMod 2)
    (e : TDCellIdx D L 1) :
    isExcitedTD1Cell (d_l := d_l) s e ↔
      ∃ z : TDZCheckIdx D L 1 d_l,
        z.1.1.1 = e.1.1 ∧ z.2 = e.2 ∧ (tdCode D L 1 d_s d_l).xSyndrome s z ≠ 0 :=
  Iff.rfl

instance instDecidableIsExcitedTD1Cell {D L d_s d_l : ℕ} [NeZero L]
    (s : TDCellIdx D L d_s → ZMod 2) (e : TDCellIdx D L 1) :
    Decidable (isExcitedTD1Cell (d_l := d_l) s e) :=
  decidable_of_iff _ (isExcitedTD1Cell_iff (d_l := d_l) s e).symm

private lemma td1234_hZ_plaquette {L : ℕ} [NeZero L] {k : Fin 4} (hk0 : (0 : Fin 4) ≠ k)
    (mk : Fin L → Fin L → Fin 4 → Fin L)
    (hmk : ∀ x₀ x₁ : Fin L, mk x₀ x₁ 0 = x₀ ∧ mk x₀ x₁ k = x₁ ∧
      ∀ i, i ≠ 0 → i ≠ k → mk x₀ x₁ i = 0)
    (z : TDZCheckIdx 4 L 1 3) (x₀ x₁ : Fin L) :
    (tdCode 4 L 1 2 3).hZ z (tdCell2 hk0 (mk x₀ x₁)) =
      if ({0, k} : Finset (Fin 4)) ⊆ z.1.1.2 ∧ (∀ i, i ≠ 0 → i ≠ k → z.2 i = 0) then
        if z.1.1.1 = {0} then (if x₀ = z.2 0 then (rep1DCode L).δ (Pi.single x₁ 1) (z.2 k) else 0)
        else if z.1.1.1 = {k} then
          (if x₁ = z.2 k then (rep1DCode L).δ (Pi.single x₀ 1) (z.2 0) else 0)
        else 0
      else 0 := by
  by_cases hsub : z.1.1.1 ⊆ (tdCell2 hk0 (mk x₀ x₁)).1.1 ∧
      (tdCell2 hk0 (mk x₀ x₁)).1.1 ⊆ z.1.1.2
  · obtain ⟨n, hn⟩ := card_eq_one.mp z.1.2.1
    have hP2 : ({0, k} : Finset (Fin 4)) ⊆ z.1.1.2 := hsub.2
    rcases (by simpa [tdCell2] using hsub.1 (hn ▸ mem_singleton_self n) : n = 0 ∨ n = k) with
      rfl | hnk
    · have hd : ({0, k} : Finset (Fin 4)) \ {0} = {k} := ext fun i ↦ by
        simp only [mem_sdiff, mem_insert, mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun hi ↦ ⟨Or.inr hi, hi ▸ hk0.symm⟩⟩
      rw [tdCode_hZ_of_sdiff_singleton z _ k (by simpa [tdCell2, hn] using hd) hsub]
      have hco : (∀ i ≠ k, mk x₀ x₁ i = z.2 i) ↔ (∀ i, i ≠ 0 → i ≠ k → z.2 i = 0) ∧ x₀ = z.2 0 :=
        ⟨fun h ↦ ⟨fun i h0 hk ↦ (h i hk).symm.trans ((hmk x₀ x₁).2.2 i h0 hk),
            (hmk x₀ x₁).1.symm.trans (h 0 hk0)⟩, fun ⟨ha, hx⟩ i hk ↦ if h0 : i = 0 then
            h0 ▸ (hmk x₀ x₁).1.trans hx else ((hmk x₀ x₁).2.2 i h0 hk).trans (ha i h0 hk).symm⟩
      simp only [tdCell2, hn, hP2, hco, (hmk x₀ x₁).2.1, ↓reduceIte]
      by_cases ha : ∀ i, i ≠ 0 → i ≠ k → z.2 i = 0 <;> by_cases hx : x₀ = z.2 0 <;> simp [ha, hx]
    · rw [hnk] at hn
      have hd : ({0, k} : Finset (Fin 4)) \ {k} = {0} := ext fun i ↦ by
        simp only [mem_sdiff, mem_insert, mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right h2, fun hi ↦ ⟨Or.inl hi, hi ▸ hk0⟩⟩
      rw [tdCode_hZ_of_sdiff_singleton z _ 0 (by simpa [tdCell2, hn] using hd) hsub]
      have hne0 : ({k} : Finset (Fin 4)) ≠ {0} := fun h ↦ hk0 (singleton_injective h).symm
      have hco : (∀ i ≠ 0, mk x₀ x₁ i = z.2 i) ↔ (∀ i, i ≠ 0 → i ≠ k → z.2 i = 0) ∧ x₁ = z.2 k :=
        ⟨fun h ↦ ⟨fun i h0 hk ↦ (h i h0).symm.trans ((hmk x₀ x₁).2.2 i h0 hk),
            (hmk x₀ x₁).2.1.symm.trans (h k hk0.symm)⟩, fun ⟨ha, hx⟩ i h0 ↦ if hk : i = k then
            hk ▸ (hmk x₀ x₁).2.1.trans hx else ((hmk x₀ x₁).2.2 i h0 hk).trans (ha i h0 hk).symm⟩
      simp only [tdCell2, hn, hne0, hP2, hco, (hmk x₀ x₁).1, ↓reduceIte]
      by_cases ha : ∀ i, i ≠ 0 → i ≠ k → z.2 i = 0 <;> by_cases hx : x₁ = z.2 k <;> simp [ha, hx]
  · rw [tdCode_hZ_eq_zero_of_not_subset z _ hsub]
    by_cases h1 : ({0, k} : Finset (Fin 4)) ⊆ z.1.1.2 <;>
      by_cases h2 : ∀ i, i ≠ 0 → i ≠ k → z.2 i = 0 <;>
      by_cases h3 : z.1.1.1 = {0} <;> by_cases h4 : z.1.1.1 = {k} <;> simp_all [tdCell2]

private lemma td1234_rect_xSyndrome {L a len : ℕ} [NeZero L] (hL : 2 ≤ L)
    (ha1 : 1 ≤ a) (haL : a < L) (hl1 : 1 ≤ len) (hlL : len < L)
    {k : Fin 4} (hk0 : (0 : Fin 4) ≠ k) (mk : Fin L → Fin L → Fin 4 → Fin L)
    (hmk : ∀ x₀ x₁ : Fin L, mk x₀ x₁ 0 = x₀ ∧ mk x₀ x₁ k = x₁ ∧
      ∀ i, i ≠ 0 → i ≠ k → mk x₀ x₁ i = 0) (s : TDCellIdx 4 L 2 → ZMod 2)
    (hs : ∀ q, s q ≠ 0 ↔ ∃ x₀ x₁ : Fin L, x₀.1 < a ∧ x₁.1 < len ∧ q = tdCell2 hk0 (mk x₀ x₁))
    (z : TDZCheckIdx 4 L 1 3) :
    (tdCode 4 L 1 2 3).xSyndrome s z =
      (if z.1.1.1 = {0} ∧ ({0, k} : Finset (Fin 4)) ⊆ z.1.1.2 ∧ (z.2 0).1 < a ∧
          ((z.2 k).1 = 0 ∨ (z.2 k).1 = len) ∧ (∀ i, i ≠ 0 → i ≠ k → z.2 i = 0) then 1 else 0) +
      (if z.1.1.1 = {k} ∧ ({0, k} : Finset (Fin 4)) ⊆ z.1.1.2 ∧ ((z.2 0).1 = 0 ∨ (z.2 0).1 = a) ∧
          (z.2 k).1 < len ∧ (∀ i, i ≠ 0 → i ≠ k → z.2 i = 0) then 1 else 0) := by
  classical
  have hinj : Function.Injective (fun p : Fin L × Fin L ↦ tdCell2 hk0 (mk p.1 p.2)) :=
    fun p₁ p₂ h ↦ Prod.ext
      ((hmk p₁.1 p₁.2).1.symm.trans ((congrFun (congrArg Prod.snd h) 0).trans (hmk p₂.1 p₂.2).1))
      ((hmk p₁.1 p₁.2).2.1.symm.trans
        ((congrFun (congrArg Prod.snd h) k).trans (hmk p₂.1 p₂.2).2.1))
  rw [CSSCode.xSyndrome_def, Matrix.mulVec_apply, dotProduct]; simp_rw [Matrix.row_apply]
  rw [sum_indicator_image₂ (fun x₀ x₁ : Fin L ↦ x₀.1 < a ∧ x₁.1 < len)
    (fun x₀ x₁ ↦ tdCell2 hk0 (mk x₀ x₁)) hinj (fun q ↦ (tdCode 4 L 1 2 3).hZ z q) s
    (fun q ↦ by simpa [and_assoc] using hs q)]
  simp_rw [td1234_hZ_plaquette hk0 mk hmk]
  have h0k : ({0} : Finset (Fin 4)) ≠ {k} := fun h ↦ hk0 (singleton_injective h)
  by_cases hPz : ({0, k} : Finset (Fin 4)) ⊆ z.1.1.2 ∧ (∀ i, i ≠ 0 → i ≠ k → z.2 i = 0)
  · simp_rw [ite_eq_left hPz]
    by_cases h0 : z.1.1.1 = {0}
    · simp_rw [ite_eq_left h0]
      rw [sum_eq_single (z.2 0) (fun _ _ hne ↦ sum_eq_zero fun _ _ ↦ by simp [hne])
        (fun h ↦ absurd (mem_univ _) h)]
      by_cases hza : (z.2 0).1 < a
      · simp only [hza, h0, h0k, hPz.1, eq_true hPz.2, true_and, and_true, false_and, ↓reduceIte,
          add_zero, sum_rep1D_single_lt_eq_ite hL hl1 hlL]
      · simp [h0, h0k, hza]
    · simp_rw [ite_eq_right h0]
      by_cases hk : z.1.1.1 = {k}
      · simp_rw [ite_eq_left hk]
        rw [sum_comm, sum_eq_single (z.2 k) (fun _ _ hne ↦ sum_eq_zero fun _ _ ↦ by simp [hne])
          (fun h ↦ absurd (mem_univ _) h)]
        by_cases hzl : (z.2 k).1 < len
        · simp only [hzl, h0k.symm, hk, hPz.1, eq_true hPz.2, true_and, and_true, false_and,
            ↓reduceIte, zero_add, sum_rep1D_single_lt_eq_ite hL ha1 haL]
        · simp [hk, h0k.symm, hzl]
      · simp [h0, hk]
  · simp_rw [ite_eq_right hPz]; simp only [ite_self, sum_const_zero]
    rw [ite_eq_right (fun h ↦ hPz ⟨h.2.1, h.2.2.2.2⟩),
      ite_eq_right (fun h ↦ hPz ⟨h.2.1, h.2.2.2.2⟩), add_zero]

private lemma td1234FoldedMembrane_syndrome_eval {L a b c : ℕ} [NeZero L] (hL : 2 ≤ L)
    (ha1 : 1 ≤ a) (haL : a < L) (hb1 : 1 ≤ b) (hbL : b < L) (hc1 : 1 ≤ c) (hcL : c < L)
    (z : TDZCheckIdx 4 L 1 3) :
    (tdCode 4 L 1 2 3).xSyndrome (td1234FoldedMembrane L a b c) z =
      (if z.1.1.1 = {0} ∧ ({0, 1} : Finset (Fin 4)) ⊆ z.1.1.2 ∧
          (z.2 0).1 < a ∧ (z.2 1 = 0 ∨ (z.2 1).1 = b) ∧ z.2 2 = 0 ∧ z.2 3 = 0 then 1 else 0) +
      (if z.1.1.1 = {1} ∧ ({0, 1} : Finset (Fin 4)) ⊆ z.1.1.2 ∧
          (z.2 0 = 0 ∨ (z.2 0).1 = a) ∧ (z.2 1).1 < b ∧ z.2 2 = 0 ∧ z.2 3 = 0 then 1 else 0) +
      (if z.1.1.1 = {0} ∧ ({0, 2} : Finset (Fin 4)) ⊆ z.1.1.2 ∧
          (z.2 0).1 < a ∧ z.2 1 = 0 ∧ (z.2 2 = 0 ∨ (z.2 2).1 = c) ∧ z.2 3 = 0 then 1 else 0) +
      (if z.1.1.1 = {2} ∧ ({0, 2} : Finset (Fin 4)) ⊆ z.1.1.2 ∧
          (z.2 0 = 0 ∨ (z.2 0).1 = a) ∧ z.2 1 = 0 ∧ (z.2 2).1 < c ∧ z.2 3 = 0
        then 1 else 0) := by
  let m01 : TDCellIdx 4 L 2 → ZMod 2 := fun q ↦
    if ∃ x₀ x₁ : Fin L, x₀.1 < a ∧ x₁.1 < b ∧
      q = tdCell2 (by decide : (0 : Fin 4) ≠ 1) ![x₀, x₁, 0, 0] then 1 else 0
  let m02 : TDCellIdx 4 L 2 → ZMod 2 := fun q ↦
    if ∃ x₀ x₂ : Fin L, x₀.1 < a ∧ x₂.1 < c ∧
      q = tdCell2 (by decide : (0 : Fin 4) ≠ 2) ![x₀, 0, x₂, 0] then 1 else 0
  have hm_split : td1234FoldedMembrane L a b c = m01 + m02 := by
    ext q; rw [td1234FoldedMembrane_def, Pi.add_apply]; dsimp only [m01, m02]
    by_cases h1 : ∃ x₀ x₁ : Fin L, x₀.1 < a ∧ x₁.1 < b ∧
        q = tdCell2 (by decide : (0 : Fin 4) ≠ 1) ![x₀, x₁, 0, 0]
    · have h2 : ¬ ∃ x₀ x₂ : Fin L, x₀.1 < a ∧ x₂.1 < c ∧
          q = tdCell2 (by decide : (0 : Fin 4) ≠ 2) ![x₀, 0, x₂, 0] := by
        rintro ⟨_, _, _, _, hq2⟩; obtain ⟨_, _, _, _, hq1⟩ := h1
        exact absurd (congrArg (fun p : TDCellIdx 4 L 2 ↦ p.1.1) (hq1.symm.trans hq2))
          (by simp only [tdCell2]; decide)
      rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2, add_zero]
    · by_cases h2 : ∃ x₀ x₂ : Fin L, x₀.1 < a ∧ x₂.1 < c ∧
          q = tdCell2 (by decide : (0 : Fin 4) ≠ 2) ![x₀, 0, x₂, 0]
      · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add]
      · rw [ite_eq_right (not_or.mpr ⟨h1, h2⟩), ite_eq_right h1, ite_eq_right h2, add_zero]
  have hm01 := td1234_rect_xSyndrome hL ha1 haL hb1 hbL (by decide : (0 : Fin 4) ≠ 1)
    (fun x₀ x₁ ↦ ![x₀, x₁, 0, 0])
    (fun _ _ ↦ ⟨rfl, rfl, fun i hi0 hi1 ↦ by fin_cases i <;> simp_all⟩) m01 (by simp [m01]) z
  have hm02 := td1234_rect_xSyndrome hL ha1 haL hc1 hcL (by decide : (0 : Fin 4) ≠ 2)
    (fun x₀ x₂ ↦ ![x₀, 0, x₂, 0])
    (fun _ _ ↦ ⟨rfl, rfl, fun i hi0 hi2 ↦ by fin_cases i <;> simp_all⟩) m02 (by simp [m02]) z
  have hfor1 : (∀ i : Fin 4, i ≠ 0 → i ≠ 1 → z.2 i = 0) ↔ z.2 2 = 0 ∧ z.2 3 = 0 :=
    ⟨fun h ↦ ⟨h 2 (by decide) (by decide), h 3 (by decide) (by decide)⟩,
      fun ⟨h2, h3⟩ i hi0 hi1 ↦ by fin_cases i <;> simp_all⟩
  have hfor2 : (∀ i : Fin 4, i ≠ 0 → i ≠ 2 → z.2 i = 0) ↔ z.2 1 = 0 ∧ z.2 3 = 0 :=
    ⟨fun h ↦ ⟨h 1 (by decide) (by decide), h 3 (by decide) (by decide)⟩,
      fun ⟨h1, h3⟩ i hi0 hi2 ↦ by fin_cases i <;> simp_all⟩
  simp only [hfor1] at hm01; simp only [hfor2] at hm02
  simp only [Fin.ext_iff, Fin.val_zero] at hm01 hm02
  have hiff1 : ((z.2 2).1 = 0 ∨ (z.2 2).1 = c) ∧ (z.2 1).1 = 0 ∧ (z.2 3).1 = 0 ↔
      (z.2 1).1 = 0 ∧ ((z.2 2).1 = 0 ∨ (z.2 2).1 = c) ∧ (z.2 3).1 = 0 := and_left_comm
  have hiff2 : (z.2 2).1 < c ∧ (z.2 1).1 = 0 ∧ (z.2 3).1 = 0 ↔
      (z.2 1).1 = 0 ∧ (z.2 2).1 < c ∧ (z.2 3).1 = 0 := and_left_comm
  simp only [hiff1, hiff2] at hm02
  rw [hm_split, CSSCode.xSyndrome_add, Pi.add_apply, hm01, hm02]
  simp only [Fin.ext_iff, Fin.val_zero, add_assoc]

/-- Exact hinge `Z`-check characterization for `td1234FoldedMembrane L a b c`
(`QBP20260129.tex:1260, 1266`): checks `P = {0, 1, 3}` and `P = {0, 2, 3}` are excited (`= 1`),
whereas `P = {0, 1, 2}` cancels to `0`. -/
theorem td1234FoldedMembrane_hinge_syndrome {L a b c : ℕ} [NeZero L] (hL : 2 ≤ L)
    (ha1 : 1 ≤ a) (haL : a < L) (hb1 : 1 ≤ b) (hbL : b < L) (hc1 : 1 ≤ c) (hcL : c < L)
    {x₀ : Fin L} (hx₀ : x₀.1 < a)
    (P : Finset (Fin 4)) (hP : P.card = 3) (h0P : ({0} : Finset (Fin 4)) ⊆ P) :
    ((tdCode 4 L 1 2 3).xSyndrome (td1234FoldedMembrane L a b c)
        ⟨⟨({0}, P), card_singleton 0, hP, h0P⟩, ![x₀, 0, 0, 0]⟩ ≠ 0 ↔
      P = {0, 1, 3} ∨ P = {0, 2, 3}) ∧
    (P = {0, 1, 2} →
      (tdCode 4 L 1 2 3).xSyndrome (td1234FoldedMembrane L a b c)
        ⟨⟨({0}, P), card_singleton 0, hP, h0P⟩, ![x₀, 0, 0, 0]⟩ = 0) := by
  rw [td1234FoldedMembrane_syndrome_eval hL ha1 haL hb1 hbL hc1 hcL]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hx₀,
    (by decide : ({0} : Finset (Fin 4)) ≠ {1}), (by decide : ({0} : Finset (Fin 4)) ≠ {2}),
    true_and, false_and, ↓reduceIte, add_zero, Fin.val_zero, true_or, and_true]
  obtain ⟨m, hm⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset (subset_univ P), card_univ,
    Fintype.card_fin, hP] : (univ \ P).card = 1)
  have hmn : m ∉ P := (mem_sdiff.mp (hm ▸ mem_singleton_self m)).2
  have hPm : P = univ.erase m := ext fun i ↦ by
    simp only [mem_erase, mem_univ, and_true]
    exact ⟨fun hi him ↦ hmn (him ▸ hi), fun him ↦ by_contra fun hiP ↦
      him (by simpa [hm] using mem_sdiff.mpr ⟨mem_univ i, hiP⟩)⟩
  fin_cases m
  · exact absurd (h0P (mem_singleton_self 0)) hmn
  · have hPeq : P = {0, 2, 3} := by rw [hPm]; decide
    simp only [hPeq]; decide
  · have hPeq : P = {0, 1, 3} := by rw [hPm]; decide
    simp only [hPeq]; decide
  · have hPeq : P = {0, 1, 2} := by rw [hPm]; decide
    simp only [hPeq]; decide

private lemma td1234FoldedMembrane_isExcited_iff {L a b c : ℕ} [NeZero L] (hL : 2 ≤ L)
    (ha1 : 1 ≤ a) (haL : a < L) (hb1 : 1 ≤ b) (hbL : b < L) (hc1 : 1 ≤ c) (hcL : c < L)
    (e : TDCellIdx 4 L 1) :
    isExcitedTD1Cell (d_l := 3) (td1234FoldedMembrane L a b c) e ↔
      (e.1.1 = {0} ∧ (e.2 0).1 < a ∧ ((e.2 1 = 0 ∧ e.2 2 = 0) ∨
          ((e.2 1).1 = b ∧ e.2 2 = 0) ∨ (e.2 1 = 0 ∧ (e.2 2).1 = c)) ∧ e.2 3 = 0) ∨
        (e.1.1 = {1} ∧ (e.2 0 = 0 ∨ (e.2 0).1 = a) ∧ (e.2 1).1 < b ∧
          e.2 2 = 0 ∧ e.2 3 = 0) ∨
        (e.1.1 = {2} ∧ (e.2 0 = 0 ∨ (e.2 0).1 = a) ∧ e.2 1 = 0 ∧
          (e.2 2).1 < c ∧ e.2 3 = 0) := by
  rw [isExcitedTD1Cell_iff]
  have heval := td1234FoldedMembrane_syndrome_eval hL ha1 haL hb1 hbL hc1 hcL
  constructor
  · rintro ⟨⟨⟨⟨N, P⟩, hN, hP, hNP⟩, v⟩, hNe, hve, hne⟩; subst hNe hve; rw [heval] at hne
    have h4 : ∀ {A B C D : Prop} [Decidable A] [Decidable B] [Decidable C] [Decidable D],
        (if A then (1 : ZMod 2) else 0) + (if B then 1 else 0) +
          (if C then 1 else 0) + (if D then 1 else 0) ≠ 0 → A ∨ B ∨ C ∨ D := fun h ↦ by
      by_contra hn; simp only [not_or] at hn; simp [hn] at h
    rcases h4 hne with ⟨hN, _, h0, h1 | h1, h2, h3⟩ | ⟨hN, _, h0, h1, h2, h3⟩ |
        ⟨hN, _, h0, h1, h2 | h2, h3⟩ | ⟨hN, _, h0, h1, h2, h3⟩
    · exact Or.inl ⟨hN, h0, Or.inl ⟨h1, h2⟩, h3⟩
    · exact Or.inl ⟨hN, h0, Or.inr (Or.inl ⟨h1, h2⟩), h3⟩
    · exact Or.inr (Or.inl ⟨hN, h0, h1, h2, h3⟩)
    · exact Or.inl ⟨hN, h0, Or.inl ⟨h1, h2⟩, h3⟩
    · exact Or.inl ⟨hN, h0, Or.inr (Or.inr ⟨h1, h2⟩), h3⟩
    · exact Or.inr (Or.inr ⟨hN, h0, h1, h2, h3⟩)
  · have mkW (N P : Finset (Fin 4)) (hN' : e.1.1 = N) (hNP : N.card = 1 ∧ P.card = 3 ∧ N ⊆ P)
        (hsyn : (tdCode 4 L 1 2 3).xSyndrome (td1234FoldedMembrane L a b c)
          ⟨⟨(N, P), hNP.1, hNP.2.1, hNP.2.2⟩, e.2⟩ ≠ 0) :
        ∃ z : TDZCheckIdx 4 L 1 3, z.1.1.1 = e.1.1 ∧ z.2 = e.2 ∧
          (tdCode 4 L 1 2 3).xSyndrome (td1234FoldedMembrane L a b c) z ≠ 0 :=
      ⟨⟨⟨(N, P), hNP.1, hNP.2.1, hNP.2.2⟩, e.2⟩, hN'.symm, rfl, hsyn⟩
    rintro (⟨hN, h0, ⟨h10, h20⟩ | ⟨h1b, h20⟩ | ⟨h10, h2c⟩, h3⟩ |
        ⟨hN, h0, h1, h2, h3⟩ | ⟨hN, h0, h1, h2, h3⟩)
    · exact mkW {0} {0, 1, 3} hN (by decide) (by rw [heval]; simp [h0, h10, h20, h3])
    · exact mkW {0} {0, 1, 3} hN (by decide) (by rw [heval]; simp [h0, h1b, h20, h3])
    · exact mkW {0} {0, 2, 3} hN (by decide) (by rw [heval]; simp [h0, h10, h2c, h3])
    · exact mkW {1} {0, 1, 3} hN (by decide) (by rw [heval]; simp [h0, h1, h2, h3])
    · exact mkW {2} {0, 2, 3} hN (by decide) (by rw [heval]; simp [h0, h1, h2, h3])

/-- Triple-junction non-manifold branching (`QBP20260129.tex:1260, 1266`, Fig. S1(c)): at both
`(0, 0, 0, 0)` and `(a, 0, 0, 0)`, `td1234FoldedMembrane` excites `3` incident `1`-cell edges. -/
theorem td1234FoldedMembrane_junction_degree {L a b c : ℕ} [NeZero L] (hL : 2 ≤ L)
    (ha1 : 1 ≤ a) (haL : a < L) (hb1 : 1 ≤ b) (hbL : b < L) (hc1 : 1 ≤ c) (hcL : c < L) :
    (univ.filter fun e : TDCellIdx 4 L 1 ↦ isTD1CellAtVertex ![0, 0, 0, 0] e ∧
        isExcitedTD1Cell (d_l := 3) (td1234FoldedMembrane L a b c) e) =
      {tdCell1 0 ![0, 0, 0, 0], tdCell1 1 ![0, 0, 0, 0], tdCell1 2 ![0, 0, 0, 0]} ∧
    (univ.filter fun e : TDCellIdx 4 L 1 ↦ isTD1CellAtVertex ![0, 0, 0, 0] e ∧
        isExcitedTD1Cell (d_l := 3) (td1234FoldedMembrane L a b c) e).card = 3 ∧
    (univ.filter fun e : TDCellIdx 4 L 1 ↦ isTD1CellAtVertex ![⟨a, haL⟩, 0, 0, 0] e ∧
        isExcitedTD1Cell (d_l := 3) (td1234FoldedMembrane L a b c) e) =
      {tdCell1 0 ![⟨a - 1, by omega⟩, 0, 0, 0],
        tdCell1 1 ![⟨a, haL⟩, 0, 0, 0], tdCell1 2 ![⟨a, haL⟩, 0, 0, 0]} ∧
    (univ.filter fun e : TDCellIdx 4 L 1 ↦ isTD1CellAtVertex ![⟨a, haL⟩, 0, 0, 0] e ∧
        isExcitedTD1Cell (d_l := 3) (td1234FoldedMembrane L a b c) e).card = 3 := by
  have hzero_edge {n : ℕ} (hnL : n < L) (u : Fin L) (hun : u.1 < n)
      (hu : (0 : Fin L) = u ∨ (0 : Fin L) = u + 1) : u = 0 := by
    rcases hu with h | h
    · exact h.symm
    · have hv : (u.1 + 1) % L = 0 := by simpa [Fin.val_add] using congrArg Fin.val h.symm
      rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  have ha_edge (u : Fin L) (hun : u.1 < a) (hu : ⟨a, haL⟩ = u ∨ ⟨a, haL⟩ = u + 1) :
      u = ⟨a - 1, by omega⟩ := by
    rcases hu with h | h
    · have := congrArg Fin.val h; simp at this; omega
    · have hv : a = (u.1 + 1) % L := by simpa [Fin.val_add] using congrArg Fin.val h
      rw [Nat.mod_eq_of_lt (by omega)] at hv; exact Fin.ext (by dsimp; omega)
  have hS_eq (v : Fin 4 → Fin L) (x₀ : Fin L)
      (h₀ : ∀ u : Fin L, u.1 < a → ((v 0 = u ∨ v 0 = u + 1) ↔ u = x₀))
      (hx₀a : x₀.1 < a) (hv0 : v 0 = 0 ∨ (v 0).1 = a) (hv1 : v 1 = 0) (hv2 : v 2 = 0)
      (hv3 : v 3 = 0) :
      (univ.filter fun e : TDCellIdx 4 L 1 ↦ isTD1CellAtVertex v e ∧
          isExcitedTD1Cell (d_l := 3) (td1234FoldedMembrane L a b c) e) =
        {tdCell1 0 ![x₀, 0, 0, 0], tdCell1 1 v, tdCell1 2 v} := by
    ext e; simp only [mem_filter, mem_univ, true_and,
      td1234FoldedMembrane_isExcited_iff hL ha1 haL hb1 hbL hc1 hcL, isTD1CellAtVertex_iff,
      mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨k, hSk, hxo, hxk⟩, hexc⟩
      rcases e with ⟨⟨S, hS⟩, x⟩; dsimp only at hSk hxo hxk hexc; rw [hSk] at hexc
      have mkE (w : Fin 4 → Fin L) (hy : x k = w k) (hw : ∀ i ≠ k, v i = w i) :
          (⟨⟨S, hS⟩, x⟩ : TDCellIdx 4 L 1) = tdCell1 k w :=
        Prod.ext (Subtype.ext hSk) (funext fun i ↦
          if hi : i = k then hi ▸ hy else (hxo i hi).trans (hw i hi))
      fin_cases k
      · have hxa : (x 0).1 < a := by
          rcases hexc with h | h | h <;> [exact h.2.1; exact absurd h.1 (by decide);
            exact absurd h.1 (by decide)]
        exact Or.inl (mkE ![x₀, 0, 0, 0] ((h₀ (x 0) hxa).mp hxk) fun i hi ↦ by
          fin_cases i <;> [exact absurd rfl hi; exact hv1; exact hv2; exact hv3])
      · have hxb : (x 1).1 < b := by
          rcases hexc with h | h | h <;> [exact absurd h.1 (by decide); exact h.2.2.1;
            exact absurd h.1 (by decide)]
        exact Or.inr (Or.inl (mkE v ((hzero_edge hbL (x 1) hxb (hv1 ▸ hxk)).trans hv1.symm)
          fun _ _ ↦ rfl))
      · have hxc : (x 2).1 < c := by
          rcases hexc with h | h | h <;> [exact absurd h.1 (by decide);
            exact absurd h.1 (by decide); exact h.2.2.2.1]
        exact Or.inr (Or.inr (mkE v ((hzero_edge hcL (x 2) hxc (hv2 ▸ hxk)).trans hv2.symm)
          fun _ _ ↦ rfl))
      · rcases hexc with h | h | h <;> exact absurd h.1 (by decide)
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨0, rfl, fun i hi ↦ by
            fin_cases i <;> [exact absurd rfl hi; exact hv1.symm; exact hv2.symm; exact hv3.symm],
          by simpa [tdCell1_def] using (h₀ x₀ hx₀a).mpr rfl⟩,
          Or.inl ⟨rfl, by simpa [tdCell1_def] using hx₀a, Or.inl ⟨rfl, rfl⟩, rfl⟩⟩
      · exact ⟨⟨1, rfl, fun _ _ ↦ rfl, Or.inl rfl⟩, Or.inr (Or.inl ⟨rfl, hv0,
          by simpa [tdCell1_def, hv1] using (by omega : 0 < b), hv2, hv3⟩)⟩
      · exact ⟨⟨2, rfl, fun _ _ ↦ rfl, Or.inl rfl⟩, Or.inr (Or.inr ⟨rfl, hv0, hv1,
          by simpa [tdCell1_def, hv2] using (by omega : 0 < c), hv3⟩)⟩
  have hS0 := hS_eq ![0, 0, 0, 0] 0 (fun u hu ↦ ⟨hzero_edge haL u hu, fun h ↦ Or.inl h.symm⟩)
    (by simp; omega) (Or.inl rfl) rfl rfl rfl
  have ha_pred : (⟨a, haL⟩ : Fin L) = ⟨a - 1, by omega⟩ + 1 := Fin.ext (by
    simp [Fin.val_add, Nat.sub_add_cancel ha1, Nat.mod_eq_of_lt haL])
  have hSa := hS_eq ![⟨a, haL⟩, 0, 0, 0] ⟨a - 1, by omega⟩
    (fun u hu ↦ ⟨ha_edge u hu, fun h ↦ Or.inr (h ▸ ha_pred)⟩) (by simp; omega)
    (Or.inr (by simp)) rfl rfl rfl
  have hne {x y : Fin 4 → Fin L} {i j : Fin 4} (hij : i ≠ j) :
      tdCell1 (D := 4) (L := L) i x ≠ tdCell1 j y := fun h ↦
    hij (singleton_injective (congrArg Subtype.val (congrArg Prod.fst h)))
  refine ⟨hS0, ?_, hSa, ?_⟩ <;> [rw [hS0]; rw [hSa]] <;>
    exact card_triple (hne (by decide : (0 : Fin 4) ≠ 1))
      (hne (by decide : (0 : Fin 4) ≠ 2)) (hne (by decide : (1 : Fin 4) ≠ 2))

end FigS1cNonManifold

/-! ### 4. Fig. 4: Point- and Membrane-Like Syndromes in `[2, 3, 4, 4]` TD Code -/

section Fig4TD2344

/-- A single `3`-cell `Z`-error in `tdCode 4 L 2 3 4` (`2 ≤ L`) excites exact `2` `X`-checks
(`4`-cells, point-like endpoints; `QBP20260129.tex:270`, Fig. 4). -/
theorem td2344SingleCube_zSyndrome_card (L : ℕ) [NeZero L] (hL : 2 ≤ L) (q : TDCellIdx 4 L 3) :
    (CSSCode.support ((tdCode 4 L 2 3 4).zSyndrome (Pi.single q 1))).card = 2 := by
  classical
  obtain ⟨k, hk⟩ := card_eq_one.mp (by rw [card_compl, Fintype.card_fin, q.1.2] : q.1.1ᶜ.card = 1)
  have heval (c : Fin 4 → Fin L) : (tdCode 4 L 2 3 4).zSyndrome (Pi.single q 1) c ≠ 0 ↔
      (∀ i ≠ k, c i = q.2 i) ∧ (c k = q.2 k ∨ c k = q.2 k - 1) := by
    rw [CSSCode.zSyndrome_def, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply, tdCode_def]; dsimp only
    rw [tdHXMatrix_apply, hk, prod_singleton, mul_ne_zero_iff, prod_ne_zero_iff]
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    refine and_congr ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩ ?_
    · exact (h i (by_contra fun hn ↦ hi (by simpa [hk] using mem_compl.mpr hn))).symm
    · exact (h i fun h' ↦ (mem_compl.mp (hk ▸ mem_singleton.mpr h')) hi).symm
    · change (rep1DCode L).δ (Pi.single (c k) 1) (q.2 k) ≠ 0 ↔ c k = q.2 k ∨ c k = q.2 k - 1
      rw [rep1D_single_ne_zero hL, eq_comm (a := q.2 k)]
      exact or_congr_right (by rw [eq_comm, eq_sub_iff_add_eq])
  have hsupp : CSSCode.support ((tdCode 4 L 2 3 4).zSyndrome (Pi.single q 1)) =
      {q.2, Function.update q.2 k (q.2 k - 1)} := by
    ext c; simp only [CSSCode.mem_support_iff, heval, mem_insert, mem_singleton]
    refine ⟨fun ⟨ho, hck⟩ ↦ ?_, ?_⟩
    · rcases hck with h | h
      · exact Or.inl (funext fun i ↦ if hi : i = k then hi ▸ h else ho i hi)
      · exact Or.inr (funext fun i ↦
          if hi : i = k then by simp [hi, h] else by simp [hi, ho i hi])
    · rintro (rfl | rfl)
      · exact ⟨fun _ _ ↦ rfl, Or.inl rfl⟩
      · exact ⟨fun i hi ↦ by simp [hi], Or.inr (by simp)⟩
  rw [hsupp, card_pair]
  intro h; have hk_eq := congrFun h k; simp only [Function.update_self] at hk_eq
  exact fin_sub_one_ne_self hL (q.2 k) hk_eq.symm

/-- An `a`-prism of `{1, 2, 3}`-cubes stacked along axis `1` in `tdCode 4 L 2 3 4` (`2 ≤ L`,
`1 ≤ a < L`), whose `Z`-syndrome is a closed 2D membrane boundary (`QBP20260129.tex:270`). -/
def td2344Prism (L a : ℕ) [NeZero L] : TDCellIdx 4 L 3 → ZMod 2 :=
  fun q ↦ if ∃ x₁ : Fin L, x₁.1 < a ∧ q = ⟨⟨{1, 2, 3}, by decide⟩, ![0, x₁, 0, 0]⟩
    then 1 else 0

/-- Definitional unfolding of `td2344Prism`. -/
theorem td2344Prism_def (L a : ℕ) [NeZero L] :
    td2344Prism L a =
      (fun q ↦ if ∃ x₁ : Fin L, x₁.1 < a ∧ q = ⟨⟨{1, 2, 3}, by decide⟩, ![0, x₁, 0, 0]⟩
        then 1 else 0) := (rfl)

private lemma td2344_hZ_cube {L : ℕ} [NeZero L] (z : TDZCheckIdx 4 L 2 4) (x₁ : Fin L) :
    (tdCode 4 L 2 3 4).hZ z ⟨⟨{1, 2, 3}, by decide⟩, ![0, x₁, 0, 0]⟩ =
      if z.1.1.1 = {2, 3} then (if z.2 0 = 0 ∧ z.2 2 = 0 ∧ z.2 3 = 0 then
        (rep1DCode L).δ (Pi.single x₁ 1) (z.2 1) else 0)
      else if z.1.1.1 = {1, 3} then (if z.2 0 = 0 ∧ z.2 1 = x₁ ∧ z.2 3 = 0 then
        (rep1DCode L).δ (Pi.single 0 1) (z.2 2) else 0)
      else if z.1.1.1 = {1, 2} then (if z.2 0 = 0 ∧ z.2 1 = x₁ ∧ z.2 2 = 0 then
        (rep1DCode L).δ (Pi.single 0 1) (z.2 3) else 0)
      else 0 := by
  let q : TDCellIdx 4 L 3 := ⟨⟨{1, 2, 3}, by decide⟩, ![0, x₁, 0, 0]⟩
  change (tdCode 4 L 2 3 4).hZ z q = _
  have hPu : z.1.1.2 = univ := eq_univ_of_card z.1.1.2 (by simpa using z.1.2.2.1)
  have hcase (N' : Finset (Fin 4)) (m : Fin 4) (hN' : z.1.1.1 = N')
      (hsd : ({1, 2, 3} : Finset (Fin 4)) \ N' = {m}) (hsub' : N' ⊆ {1, 2, 3}) :
      (tdCode 4 L 2 3 4).hZ z q = (if ∀ i ≠ m, q.2 i = z.2 i then 1 else 0) *
        (rep1DCode L).δ (Pi.single (q.2 m) 1) (z.2 m) :=
    tdCode_hZ_of_sdiff_singleton z q m (by rw [hN']; exact hsd) ⟨hN' ▸ hsub', hPu ▸ subset_univ _⟩
  have hall (m : Fin 4) : (∀ i ≠ m, q.2 i = z.2 i) ↔ (0 ≠ m → z.2 0 = 0) ∧
      (1 ≠ m → z.2 1 = x₁) ∧ (2 ≠ m → z.2 2 = 0) ∧ (3 ≠ m → z.2 3 = 0) :=
    ⟨fun h ↦ ⟨fun h0 ↦ (h 0 h0).symm, fun h1 ↦ (h 1 h1).symm, fun h2 ↦ (h 2 h2).symm,
        fun h3 ↦ (h 3 h3).symm⟩, fun ⟨h0, h1, h2, h3⟩ i hi ↦ by fin_cases i <;> simp_all [q]⟩
  by_cases h23 : z.1.1.1 = {2, 3}
  · rw [hcase {2, 3} 1 h23 (by decide) (by decide)]; simp [q, h23, hall 1]
  · by_cases h13 : z.1.1.1 = {1, 3}
    · rw [hcase {1, 3} 2 h13 (by decide) (by decide)]
      simp [q, h13, (by decide : ({1, 3} : Finset (Fin 4)) ≠ {2, 3}), hall 2]
    · by_cases h12 : z.1.1.1 = {1, 2}
      · rw [hcase {1, 2} 3 h12 (by decide) (by decide)]
        simp [q, h12, (by decide : ({1, 2} : Finset (Fin 4)) ≠ {2, 3}),
          (by decide : ({1, 2} : Finset (Fin 4)) ≠ {1, 3}), hall 3]
      · rw [tdCode_hZ_eq_zero_of_not_subset z q fun hsub ↦ ?_]
        · simp [h23, h13, h12]
        · obtain ⟨a, b, hab, hN⟩ := card_eq_two.mp z.1.2.1
          have ha : a ∈ ({1, 2, 3} : Finset (Fin 4)) := by
            simpa [q] using hsub.1 (hN ▸ mem_insert_self a {b})
          have hb : b ∈ ({1, 2, 3} : Finset (Fin 4)) := by
            simpa [q] using hsub.1 (hN ▸ mem_insert_of_mem (mem_singleton_self b))
          fin_cases a <;> fin_cases b <;> first
            | exact absurd ha (by decide) | exact absurd hb (by decide) | exact absurd rfl hab
            | exact h23 (hN.trans (by decide)) | exact h13 (hN.trans (by decide))
            | exact h12 (hN.trans (by decide))

private lemma td2344Prism_xSyndrome_iff {L a : ℕ} [NeZero L] (hL : 2 ≤ L)
    (ha1 : 1 ≤ a) (haL : a < L) (z : TDZCheckIdx 4 L 2 4) :
    (tdCode 4 L 2 3 4).xSyndrome (td2344Prism L a) z ≠ 0 ↔
      (z.1.1.1 = {2, 3} ∧ z.2 0 = 0 ∧ (z.2 1 = 0 ∨ (z.2 1).1 = a) ∧ z.2 2 = 0 ∧ z.2 3 = 0) ∨
        (z.1.1.1 = {1, 3} ∧ z.2 0 = 0 ∧ (z.2 1).1 < a ∧ (z.2 2 = 0 ∨ z.2 2 = 1) ∧ z.2 3 = 0) ∨
        (z.1.1.1 = {1, 2} ∧ z.2 0 = 0 ∧ (z.2 1).1 < a ∧ z.2 2 = 0 ∧
          (z.2 3 = 0 ∨ z.2 3 = 1)) := by
  classical
  let mkC : Fin L → TDCellIdx 4 L 3 := fun x₁ ↦ ⟨⟨{1, 2, 3}, by decide⟩, ![0, x₁, 0, 0]⟩
  rw [CSSCode.xSyndrome_def, Matrix.mulVec_apply, dotProduct]; simp_rw [Matrix.row_apply]
  rw [sum_indicator_image (fun x₁ : Fin L ↦ x₁.1 < a) mkC (fun _ _ h ↦ by
      simpa [mkC] using congrFun (congrArg Prod.snd h) 1)
    (fun q ↦ (tdCode 4 L 2 3 4).hZ z q) (td2344Prism L a) (by simp [td2344Prism_def, mkC])]
  simp_rw [mkC, td2344_hZ_cube]
  by_cases h23 : z.1.1.1 = {2, 3}
  · simp only [h23, ↓reduceIte, (by decide : ¬({2, 3} : Finset (Fin 4)) = {1, 3}),
      (by decide : ¬({2, 3} : Finset (Fin 4)) = {1, 2}), true_and, false_and, or_false]
    by_cases hc : z.2 0 = 0 ∧ z.2 2 = 0 ∧ z.2 3 = 0
    · simp_rw [ite_eq_left hc]; rw [sum_rep1D_single_lt_ne_zero hL ha1 haL]
      simp only [Fin.ext_iff, Fin.val_zero]
      exact ⟨fun h ↦ ⟨Fin.ext_iff.mp hc.1, h, Fin.ext_iff.mp hc.2.1, Fin.ext_iff.mp hc.2.2⟩,
        fun h ↦ h.2.1⟩
    · simp_rw [ite_eq_right hc]; simp only [ite_self, sum_const_zero, ne_eq, not_true_eq_false,
        false_iff, not_and]; exact fun h0 _ h2 h3 ↦ hc ⟨h0, h2, h3⟩
  · have hside {C : Prop} [Decidable C] (u : Fin L) :
        (∑ x₁ : Fin L, if x₁.1 < a then
          (if z.2 0 = 0 ∧ z.2 1 = x₁ ∧ C then (rep1DCode L).δ (Pi.single 0 1) u else 0)
          else 0) ≠ 0 ↔ z.2 0 = 0 ∧ (z.2 1).1 < a ∧ C ∧ (u = 0 ∨ u = 1) := by
      rw [sum_eq_single (z.2 1) (fun _ _ hx ↦ by simp [hx.symm]) (fun h ↦ absurd (mem_univ _) h)]
      by_cases hc : (z.2 1).1 < a ∧ z.2 0 = 0 ∧ C
      · simp only [hc.1, hc.2.1, hc.2.2, ↓reduceIte, and_self, true_and]
        simpa only [zero_add] using rep1D_single_ne_zero hL 0 u
      · have hz : (if (z.2 1).1 < a then if z.2 0 = 0 ∧ z.2 1 = z.2 1 ∧ C then
            (rep1DCode L).δ (Pi.single 0 1) u else 0 else 0) = 0 := by
          split_ifs with h1 h2
          · exact absurd ⟨h1, h2.1, h2.2.2⟩ hc
          · rfl
          · rfl
        rw [hz]; simp only [ne_eq, not_true_eq_false, false_iff, not_and]
        exact fun h0 h1 hC _ ↦ hc ⟨h1, h0, hC⟩
    by_cases h13 : z.1.1.1 = {1, 3}
    · simp only [h13, ↓reduceIte, (by decide : ¬({1, 3} : Finset (Fin 4)) = {2, 3}),
        (by decide : ¬({1, 3} : Finset (Fin 4)) = {1, 2}),
        true_and, false_and, false_or, or_false]
      exact (hside (C := z.2 3 = 0) (z.2 2)).trans
        ⟨fun ⟨h0, h1, h3, h2⟩ ↦ ⟨h0, h1, h2, h3⟩, fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h0, h1, h3, h2⟩⟩
    · by_cases h12 : z.1.1.1 = {1, 2}
      · simp only [h12, ↓reduceIte, (by decide : ¬({1, 2} : Finset (Fin 4)) = {2, 3}),
          (by decide : ¬({1, 2} : Finset (Fin 4)) = {1, 3}), true_and, false_and, false_or]
        exact hside (C := z.2 2 = 0) (z.2 3)
      · simp [h23, h13, h12]

/-- An `a`-prism of `3`-cell `X`-errors in `tdCode 4 L 2 3 4` (`2 ≤ L`, `1 ≤ a < L`) excites
exact `4 * a + 2` `Z`-checks (`2`-cells, closed 2D membrane boundary; `QBP20260129.tex:270`). -/
theorem td2344Prism_xSyndrome_card {L a : ℕ} [NeZero L] (hL : 2 ≤ L)
    (ha1 : 1 ≤ a) (haL : a < L) :
    (CSSCode.support ((tdCode 4 L 2 3 4).xSyndrome (td2344Prism L a))).card = 4 * a + 2 := by
  classical
  let mkZ (N : Finset (Fin 4)) (hN : N.card = 2) (v : Fin 4 → Fin L) : TDZCheckIdx 4 L 2 4 :=
    ⟨⟨(N, univ), hN, card_univ.trans (Fintype.card_fin 4), subset_univ N⟩, v⟩
  let A := ({0, ⟨a, haL⟩} : Finset (Fin L)).image fun u ↦ mkZ {2, 3} (by decide) ![0, u, 0, 0]
  let B := ((univ.filter fun u₁ : Fin L ↦ u₁.1 < a) ×ˢ ({0, 1} : Finset (Fin L))).image
    fun p ↦ mkZ {1, 3} (by decide) ![0, p.1, p.2, 0]
  let C := ((univ.filter fun u₁ : Fin L ↦ u₁.1 < a) ×ˢ ({0, 1} : Finset (Fin L))).image
    fun p ↦ mkZ {1, 2} (by decide) ![0, p.1, 0, p.2]
  have hsupp : CSSCode.support ((tdCode 4 L 2 3 4).xSyndrome (td2344Prism L a)) = A ∪ B ∪ C := by
    ext z
    rw [CSSCode.mem_support_iff, td2344Prism_xSyndrome_iff hL ha1 haL, mem_union, mem_union]
    have hmk (N' : Finset (Fin 4)) (hN' : N'.card = 2) (v' : Fin 4 → Fin L)
        (hNe : z.1.1.1 = N') (hv : z.2 = v') : z = mkZ N' hN' v' := by
      rcases z with ⟨⟨⟨N, P⟩, _, hP0, _⟩, v⟩; dsimp only at hNe hv; subst hNe hv
      exact Prod.ext (Subtype.ext (Prod.ext rfl (eq_univ_of_card P (by simpa using hP0)))) rfl
    simp only [A, B, C, mem_image, mem_product, mem_filter, mem_univ, true_and, mem_insert,
      mem_singleton, Prod.exists]
    constructor
    · rintro (⟨hN, h0, h1, h2, h3⟩ | ⟨hN, h0, h1, h2, h3⟩ | ⟨hN, h0, h1, h2, h3⟩)
      · refine Or.inl (Or.inl ?_)
        have hv_eq (u : Fin L) (hu : z.2 1 = u) :=
          hmk {2, 3} (by decide) ![0, u, 0, 0] hN
            (funext fun i ↦ by fin_cases i <;> [exact h0; exact hu; exact h2; exact h3])
        rcases h1 with h10 | h1a
        · exact ⟨0, Or.inl rfl, (hv_eq 0 h10).symm⟩
        · exact ⟨⟨a, haL⟩, Or.inr rfl, (hv_eq ⟨a, haL⟩ (Fin.ext h1a)).symm⟩
      · exact Or.inl (Or.inr ⟨z.2 1, z.2 2, ⟨h1, h2⟩, (hmk {1, 3} (by decide)
          ![0, z.2 1, z.2 2, 0] hN (funext fun i ↦ by fin_cases i <;> simp [h0, h3])).symm⟩)
      · exact Or.inr ⟨z.2 1, z.2 3, ⟨h1, h3⟩, (hmk {1, 2} (by decide)
          ![0, z.2 1, 0, z.2 3] hN (funext fun i ↦ by fin_cases i <;> simp [h0, h2])).symm⟩
    · rintro ((⟨u, hu, rfl⟩ | ⟨u₁, u₂, ⟨hu₁, hu₂⟩, rfl⟩) | ⟨u₁, u₃, ⟨hu₁, hu₃⟩, rfl⟩)
      · exact Or.inl ⟨rfl, rfl,
          by rcases hu with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl], rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, hu₁, hu₂, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, hu₁, rfl, hu₃⟩)
  have hdisj {α₁ α₂ : Type} {s₁ : Finset α₁} {s₂ : Finset α₂} {N₁ N₂ : Finset (Fin 4)}
      (hN₁ : N₁.card = 2) (hN₂ : N₂.card = 2) {v₁ : α₁ → Fin 4 → Fin L}
      {v₂ : α₂ → Fin 4 → Fin L} (hne : N₁ ≠ N₂) :
      Disjoint (s₁.image fun x ↦ mkZ N₁ hN₁ (v₁ x)) (s₂.image fun y ↦ mkZ N₂ hN₂ (v₂ y)) :=
    disjoint_left.mpr fun _ h₁ h₂ ↦ by
      obtain ⟨_, _, rfl⟩ := mem_image.mp h₁; obtain ⟨_, _, h⟩ := mem_image.mp h₂
      exact absurd (congrArg (fun z : TDZCheckIdx 4 L 2 4 ↦ z.1.1.1) h.symm) hne
  have ha0 : (0 : Fin L) ≠ ⟨a, haL⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have h01 : (0 : Fin L) ≠ 1 := Fin.ne_of_val_ne
    (by simp [Nat.mod_eq_of_lt (by omega : 1 < L)])
  rw [hsupp,
    card_union_of_disjoint (disjoint_union_left.mpr
      ⟨hdisj (by decide) (by decide) (by decide), hdisj (by decide) (by decide) (by decide)⟩),
    card_union_of_disjoint (hdisj (by decide) (by decide) (by decide)),
    card_image_of_injective _ (fun _ _ h ↦ congrFun (congrArg Prod.snd h) 1),
    card_image_of_injective _ (fun _ _ h ↦
      Prod.ext (congrFun (congrArg Prod.snd h) 1) (congrFun (congrArg Prod.snd h) 2)),
    card_image_of_injective _ (fun _ _ h ↦
      Prod.ext (congrFun (congrArg Prod.snd h) 1) (congrFun (congrArg Prod.snd h) 3)),
    card_pair ha0, card_product, card_pair h01, card_fin_lt L a haL.le]
  omega

/-- Concrete `[2, 3, 4, 4]` single-cube `X`-error witness (`a = 1`, `L = 2`): closed boundary
syndrome of `6` plaquettes (`QBP20260129.tex:270`, Fig. 4). -/
theorem td2344Prism_xSyndrome_card_one (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    (CSSCode.support ((tdCode 4 L 2 3 4).xSyndrome (td2344Prism L 1))).card = 6 := by
  simpa using td2344Prism_xSyndrome_card hL le_rfl (by omega)

end Fig4TD2344

end Papers.arxiv_2601_22363
