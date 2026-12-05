module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Rupprecht, Sabine Wölk, "Faster
   matrix product state preparation by exploiting symmetry-induced block-sparsity",
   arXiv:2605.28489, https://arxiv.org/abs/2605.28489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28489.GivensGates
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clements `l`-Layer Unitary and Orthogonal Synthesis (`arXiv:2605.28489`)

This module proves the full `l`-layer alternating gate decompositions of Section 2
(`main.tex:200-257, 323-325`) of Felix Rupprecht and Sabine Wölk, *"Faster matrix product state
preparation by exploiting symmetry-induced block-sparsity"* (`arXiv:2605.28489`):

## Main results

- `givensLayerMat_mul_diagPhase`: sequential application of eq. (2) to an
  entire parallel Givens layer.
- `unitary_clements_givens_decomp`: every `l × l` unitary `U ∈ U(l)` factors as
  `U = D̃ L̃_l ⋯ L̃_1` with `l` alternating Givens layers and a diagonal phase matrix `D̃`
  (`main.tex:200-226`).
- `unitary_ry_rz_layer_decomp`: eq. (4) (`\label{eq:lay}`, `main.tex:253-257`) — every
  `U ∈ U(l)` factors as `U = D L_l ⋯ L_1` with `l` alternating `R_y R_z` layers and a diagonal
  phase matrix `D`.
- `orthogonal_ry_layer_decomp`: real-unitary specialization (`main.tex:323-325`) — every real
  orthogonal `U ∈ O(l)` factors as `U = D L_l ⋯ L_1` with `l` alternating `R_y`-only layers and
  a `±1` diagonal sign matrix `D`.
-/

public section

namespace Papers.arxiv_2605_28489

open Matrix Complex

/-! ### Brick-wall sorting and layer packing -/

private def gateListProd {l : ℕ} {R : Type*} [Semiring R] :
    List (ℕ × ℕ × Matrix (Fin 2) (Fin 2) R) → Matrix (Fin l) (Fin l) R
  | [] => 1
  | (_, k, B) :: rest => embedTwo (l := l) k B * gateListProd rest

private theorem gateListProd_append {l : ℕ} {R : Type*} [Semiring R]
    (xs ys : List (ℕ × ℕ × Matrix (Fin 2) (Fin 2) R)) :
    gateListProd (l := l) (xs ++ ys) = gateListProd xs * gateListProd ys := by
  induction xs with
  | nil => simp [gateListProd]
  | cons x xs ih =>
    rcases x with ⟨t, k, B⟩
    simp [gateListProd, ih, Matrix.mul_assoc]

private def BrickWallValid {R : Type*} (l : ℕ)
    (gs : List (ℕ × ℕ × Matrix (Fin 2) (Fin 2) R)) : Prop :=
  (∀ g ∈ gs, g.1 < l ∧ g.2.1 + 1 < l ∧ g.1 % 2 = g.2.1 % 2) ∧
  gs.Pairwise (fun g₁ g₂ ↦
    (g₁.2.1 + 2 ≤ g₂.2.1 ∨ g₂.2.1 + 2 ≤ g₁.2.1 ∨ g₂.1 < g₁.1) ∧
    (g₁.1 = g₂.1 → g₁.2.1 ≠ g₂.2.1))

private theorem insert_sorted_gate {l : ℕ} {R : Type*} [Semiring R]
    (g : ℕ × ℕ × Matrix (Fin 2) (Fin 2) R)
    (gs : List (ℕ × ℕ × Matrix (Fin 2) (Fin 2) R))
    (hvalid : BrickWallValid l (g :: gs))
    (hsort : gs.Pairwise (fun a b ↦ b.1 ≤ a.1)) :
    ∃ gs' : List (ℕ × ℕ × Matrix (Fin 2) (Fin 2) R),
      gs'.Perm (g :: gs) ∧
      gs'.Pairwise (fun a b ↦ b.1 ≤ a.1) ∧
      BrickWallValid l gs' ∧
      gateListProd (l := l) gs' = gateListProd (l := l) (g :: gs) := by
  induction gs with
  | nil =>
    exact ⟨[g], List.Perm.refl _, List.pairwise_singleton _ _, hvalid, rfl⟩
  | cons h rest ih =>
    by_cases hle : h.1 ≤ g.1
    · refine ⟨g :: h :: rest, List.Perm.refl _, ?_, hvalid, rfl⟩
      rw [List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, hsort⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hle
      · exact le_trans ((List.pairwise_cons.mp hsort).1 x hx') hle
    · have hgt : g.1 < h.1 := Nat.lt_of_not_ge hle
      have hpw := List.pairwise_cons.mp hvalid.2
      have hgh := hpw.1 h List.mem_cons_self
      have hsep : g.2.1 + 2 ≤ h.2.1 ∨ h.2.1 + 2 ≤ g.2.1 := by
        rcases hgh.1 with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr h2
        · omega
      have hvalid_sub : BrickWallValid l (g :: rest) := by
        refine ⟨fun x hx ↦ hvalid.1 x ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')
        · rw [List.pairwise_cons]
          exact ⟨fun x hx ↦ hpw.1 x (List.mem_cons_of_mem _ hx),
            (List.pairwise_cons.mp hpw.2).2⟩
      obtain ⟨rest', hperm, hsort', hvalid', hprod'⟩ :=
        ih hvalid_sub (List.pairwise_cons.mp hsort).2
      refine ⟨h :: rest', ?_, ?_, ?_, ?_⟩
      · exact (hperm.cons h).trans (List.Perm.swap g h rest)
      · rw [List.pairwise_cons]
        refine ⟨fun x hx ↦ ?_, hsort'⟩
        rcases List.mem_cons.mp (hperm.subset hx) with rfl | hx'
        · exact le_of_lt hgt
        · exact (List.pairwise_cons.mp hsort).1 x hx'
      · refine ⟨fun x hx ↦ ?_, ?_⟩
        · rcases List.mem_cons.mp hx with hxh | hx'
          · rw [hxh]; exact hvalid.1 h (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact hvalid'.1 x hx'
        · rw [List.pairwise_cons]
          refine ⟨fun x hx ↦ ?_, hvalid'.2⟩
          rcases List.mem_cons.mp (hperm.subset hx) with rfl | hx'
          · exact ⟨Or.inr (Or.inr hgt), fun heq ↦ absurd heq (ne_of_gt hgt)⟩
          · exact (List.pairwise_cons.mp hpw.2).1 x hx'
      · rcases g with ⟨tg, kg, Bg⟩
        rcases h with ⟨th, kh, Bh⟩
        simp only [gateListProd] at hprod' ⊢
        rw [hprod', ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          embedTwo_comm_of_dist_ge_two hsep.symm]

private theorem sort_brickWall_gates {l : ℕ} {R : Type*} [Semiring R]
    (gs : List (ℕ × ℕ × Matrix (Fin 2) (Fin 2) R)) (hvalid : BrickWallValid l gs) :
    ∃ gs' : List (ℕ × ℕ × Matrix (Fin 2) (Fin 2) R),
      gs'.Perm gs ∧
      gs'.Pairwise (fun a b ↦ b.1 ≤ a.1) ∧
      BrickWallValid l gs' ∧
      gateListProd (l := l) gs' = gateListProd (l := l) gs := by
  induction gs with
  | nil =>
    exact ⟨[], List.Perm.refl _, List.Pairwise.nil, hvalid, rfl⟩
  | cons g rest ih =>
    have hpw := List.pairwise_cons.mp hvalid.2
    have hvalid_rest : BrickWallValid l rest :=
      ⟨fun x hx ↦ hvalid.1 x (List.mem_cons_of_mem _ hx), hpw.2⟩
    obtain ⟨rest', hperm', hsort', hvalid', hprod'⟩ := ih hvalid_rest
    have hvalid_cons : BrickWallValid l (g :: rest') := by
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hx with hxg | hx'
        · rw [hxg]; exact hvalid.1 g List.mem_cons_self
        · exact hvalid'.1 x hx'
      · rw [List.pairwise_cons]
        exact ⟨fun x hx ↦ hpw.1 x (hperm'.subset hx), hvalid'.2⟩
    obtain ⟨gs', hperm'', hsort'', hvalid'', hprod''⟩ :=
      insert_sorted_gate g rest' hvalid_cons hsort'
    refine ⟨gs', hperm''.trans (hperm'.cons g), hsort'', hvalid'', ?_⟩
    rcases g with ⟨tg, kg, Bg⟩
    simp only [gateListProd] at hprod'' ⊢
    rw [hprod'', hprod']

private theorem pack_same_layer {l t : ℕ} {R : Type*} [Semiring R]
    (P : Matrix (Fin 2) (Fin 2) R → Prop) (hP1 : P 1)
    (gs : List (ℕ × ℕ × Matrix (Fin 2) (Fin 2) R))
    (hmem : ∀ g ∈ gs, g.1 = t ∧ g.2.1 + 1 < l ∧ g.2.1 % 2 = t % 2 ∧ P g.2.2)
    (huniq : gs.Pairwise (fun g₁ g₂ ↦ g₁.2.1 ≠ g₂.2.1)) :
    ∃ blocks : Fin (layerBlockCount l (alternatingParity false t)) → Matrix (Fin 2) (Fin 2) R,
      (∀ r, P (blocks r)) ∧
      (∀ r, (∀ g ∈ gs, g.2.1 ≠ layerBlockStart (alternatingParity false t) r.val) →
        blocks r = 1) ∧
      gateListProd (l := l) gs = alternatingLayer (alternatingParity false t) blocks := by
  induction gs with
  | nil =>
    exact ⟨fun _ ↦ 1, fun _ ↦ hP1, fun _ _ ↦ rfl, (alternatingLayer_one _).symm⟩
  | cons g rest ih =>
    rcases g with ⟨tg, k, B⟩
    have hg := hmem (tg, k, B) List.mem_cons_self
    have hpw := List.pairwise_cons.mp huniq
    obtain ⟨blocks, hPblocks, hfresh, hprod⟩ :=
      ih (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)) hpw.2
    let p := alternatingParity false t
    have hp : p = decide (t % 2 = 1) := alternatingParity_false t
    set offset := if p then 1 else 0
    have hk_lt : k + 1 < l := hg.2.1
    have hk_par : k % 2 = t % 2 := hg.2.2.1
    have hoff : offset = t % 2 := by
      simp only [offset, hp]
      by_cases h : t % 2 = 1
      · simp [h]
      · simp [h]; omega
    have hrlt : (k - offset) / 2 < layerBlockCount l p := by
      simp only [p, hp]
      by_cases h : t % 2 = 1 <;> simp [h] <;> omega
    let r : Fin (layerBlockCount l p) := ⟨(k - offset) / 2, hrlt⟩
    have hstart : layerBlockStart p r.val = k := by
      simp only [p, hp, r]
      by_cases h : t % 2 = 1 <;> simp [h] <;> omega
    have hbr : blocks r = 1 := hfresh r (fun x hx ↦ by rw [hstart]; exact (hpw.1 x hx).symm)
    refine ⟨Function.update blocks r B, ?_, ?_, ?_⟩
    · intro r'
      by_cases hrr' : r' = r
      · subst hrr'; simpa using hg.2.2.2
      · rw [Function.update_of_ne hrr']; exact hPblocks r'
    · intro r' hne
      have hrr' : r' ≠ r := by
        intro heq; subst heq
        exact hne (tg, k, B) List.mem_cons_self hstart.symm
      rw [Function.update_of_ne hrr']
      exact hfresh r' (fun x hx ↦ hne x (List.mem_cons_of_mem _ hx))
    · simp only [gateListProd]
      rw [hprod, ← hstart, embedTwo_mul_alternatingLayer, hbr, Matrix.mul_one]

/-- Split a `t`-descending list with all `g.1 ≤ s` into a prefix with `g.1 = s` and a suffix with
`g.1 < s`. -/
private theorem split_top_layer {α : Type*} (s : ℕ) :
    ∀ (gs : List (ℕ × α)),
      (∀ g ∈ gs, g.1 ≤ s) →
      gs.Pairwise (fun a b ↦ b.1 ≤ a.1) →
      ∃ hi lo : List (ℕ × α),
        hi ++ lo = gs ∧ (∀ g ∈ hi, g.1 = s) ∧ (∀ g ∈ lo, g.1 < s)
  | [], _, _ => ⟨[], [], rfl, fun _ h ↦ absurd h List.not_mem_nil,
      fun _ h ↦ absurd h List.not_mem_nil⟩
  | g :: rest, hle, hsort => by
    have hpw := List.pairwise_cons.mp hsort
    by_cases hgs : g.1 = s
    · obtain ⟨hi, lo, hsp, hhi, hlo⟩ :=
        split_top_layer s rest (fun x hx ↦ hle x (List.mem_cons_of_mem _ hx)) hpw.2
      refine ⟨g :: hi, lo, by simp [hsp], fun x hx ↦ ?_, hlo⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hgs
      · exact hhi x hx'
    · have hglt : g.1 < s := Nat.lt_of_le_of_ne (hle g List.mem_cons_self) hgs
      refine ⟨[], g :: rest, rfl, fun _ h ↦ absurd h List.not_mem_nil, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hglt
      · exact lt_of_le_of_lt (hpw.1 x hx') hglt

private theorem pack_sorted_brickWall {l : ℕ} {R : Type*} [Semiring R]
    (P : Matrix (Fin 2) (Fin 2) R → Prop) (hP1 : P 1) :
    ∀ (s : ℕ) (gs : List (ℕ × ℕ × Matrix (Fin 2) (Fin 2) R)),
      (∀ g ∈ gs, g.1 < s ∧ g.2.1 + 1 < l ∧ g.1 % 2 = g.2.1 % 2 ∧ P g.2.2) →
      gs.Pairwise (fun a b ↦ b.1 ≤ a.1) →
      gs.Pairwise (fun a b ↦ a.1 = b.1 → a.2.1 ≠ b.2.1) →
      ∃ blocks : (r : Fin s) →
        Fin (layerBlockCount l (alternatingParity false r.val)) → Matrix (Fin 2) (Fin 2) R,
        (∀ r i, P (blocks r i)) ∧
        gateListProd (l := l) gs =
          layerProd s (fun r ↦ alternatingLayer (alternatingParity false r.val) (blocks r))
  | 0, gs, hmem, _, _ => by
    cases gs with
    | nil => exact ⟨fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, by simp [gateListProd]⟩
    | cons g _ => exact absurd (hmem g List.mem_cons_self).1 (Nat.not_lt_zero _)
  | s + 1, gs, hmem, hsort, huniq => by
    obtain ⟨hi, lo, hsplit, hhi_eq, hlo_lt⟩ :=
      split_top_layer s gs (fun g hg ↦ Nat.lt_succ_iff.mp (hmem g hg).1) hsort
    have hhi_uniq : hi.Pairwise (fun a b ↦ a.2.1 ≠ b.2.1) := by
      have hpw := (List.pairwise_append.mp (hsplit.symm ▸ huniq)).1
      exact hpw.imp_of_mem fun {a b} ha hb h ↦ h ((hhi_eq a ha).trans (hhi_eq b hb).symm)
    obtain ⟨blocks_s, hPs, _, hprod_s⟩ :=
      pack_same_layer (l := l) (t := s) P hP1 hi
        (fun g hg ↦ by
          have hm := hmem g (hsplit ▸ List.mem_append_left _ hg)
          exact ⟨hhi_eq g hg, hm.2.1, (hhi_eq g hg ▸ hm.2.2.1).symm, hm.2.2.2⟩)
        hhi_uniq
    have hlo_sort : lo.Pairwise (fun a b ↦ b.1 ≤ a.1) :=
      (List.pairwise_append.mp (hsplit.symm ▸ hsort)).2.1
    have hlo_uniq : lo.Pairwise (fun a b ↦ a.1 = b.1 → a.2.1 ≠ b.2.1) :=
      (List.pairwise_append.mp (hsplit.symm ▸ huniq)).2.1
    obtain ⟨blocks_lo, hPlo, hprod_lo⟩ :=
      pack_sorted_brickWall P hP1 s lo
        (fun g hg ↦ by
          have hm := hmem g (hsplit ▸ List.mem_append_right _ hg)
          exact ⟨hlo_lt g hg, hm.2.1, hm.2.2.1, hm.2.2.2⟩)
        hlo_sort hlo_uniq
    let blocks' : (r : Fin (s + 1)) →
        Fin (layerBlockCount l (alternatingParity false r.val)) → Matrix (Fin 2) (Fin 2) R :=
      fun r ↦
        if hr : r.val = s then
          cast (by rw [hr]) blocks_s
        else
          blocks_lo ⟨r.val, by omega⟩
    refine ⟨blocks', ?_, ?_⟩
    · intro r i
      dsimp only [blocks']
      split_ifs with hr
      · rcases r with ⟨rv, hlt⟩
        simp only at hr
        subst hr
        simpa using hPs i
      · exact hPlo ⟨r.val, by omega⟩ i
    · rw [← hsplit, gateListProd_append, hprod_s, hprod_lo, layerProd_succ]
      congr 1
      · simp [blocks']
      · congr 1
        funext r
        have hne : r.val ≠ s := ne_of_lt r.isLt
        simp only [Fin.val_castSucc, blocks', hne, ↓reduceDIte, Fin.eta]

/-! ### Upper-triangular unitaries are diagonal & polymorphic Clements engine -/

private theorem upperTriangular_unitary_eq_diagonal {l : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {U : Matrix (Fin l) (Fin l) 𝕜} (hU : U ∈ Matrix.unitaryGroup (Fin l) 𝕜)
    (hupper : ∀ r c : Fin l, c.val < r.val → U r c = 0) :
    U = Matrix.diagonal (fun i ↦ U i i) ∧ ∀ i : Fin l, star (U i i) * U i i = 1 := by
  have hcol_norm : ∀ c : Fin l, ∑ r : Fin l, ‖U r c‖ ^ 2 = 1 := by
    intro c
    have h1 := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff').mp hU) c) c
    simp only [star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq] at h1
    have hre := congrArg RCLike.re h1
    rw [map_sum, RCLike.one_re] at hre
    convert hre using 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hrow_norm : ∀ r : Fin l, ∑ c : Fin l, ‖U r c‖ ^ 2 = 1 := by
    intro r
    have h1 := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff).mp hU) r) r
    simp only [star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq] at h1
    have hre := congrArg RCLike.re h1
    rw [map_sum, RCLike.one_re] at hre
    convert hre using 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hdiag : ∀ k : ℕ, ∀ hk : k < l,
      ‖U ⟨k, hk⟩ ⟨k, hk⟩‖ ^ 2 = 1 ∧ ∀ c : Fin l, k < c.val → U ⟨k, hk⟩ c = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      set ik : Fin l := ⟨k, hk⟩
      have hcol_zero : ∀ r : Fin l, r ≠ ik → U r ik = 0 := by
        intro r hrik
        rcases lt_or_gt_of_ne (fun h ↦ hrik (Fin.ext h)) with hlt | hgt
        · exact (ih r.val hlt r.isLt).2 ik hlt
        · exact hupper r ik hgt
      have hkk : ‖U ik ik‖ ^ 2 = 1 := by
        have hc := hcol_norm ik
        rw [Finset.sum_eq_single ik] at hc
        · exact hc
        · intro r _ hrik; simp [hcol_zero r hrik]
        · intro h; exact absurd (Finset.mem_univ ik) h
      refine ⟨hkk, fun c hkc ↦ ?_⟩
      have hr := hrow_norm ik
      have hsub : ‖U ik ik‖ ^ 2 + ‖U ik c‖ ^ 2 ≤ ∑ x : Fin l, ‖U ik x‖ ^ 2 := by
        have hne : ik ≠ c := fun h ↦ by have hv := congrArg Fin.val h; simp only [ik] at hv; omega
        have hpair : ({ik, c} : Finset (Fin l)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : Fin l ↦ ‖U ik x‖ ^ 2)
          hpair (fun _ _ _ ↦ sq_nonneg _)
        rwa [Finset.sum_pair hne] at hle
      rw [hkk, hr] at hsub
      have hsq0 : ‖U ik c‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hoff : ∀ r c : Fin l, r ≠ c → U r c = 0 := by
    intro r c hrc
    rcases lt_or_gt_of_ne (fun h ↦ hrc (Fin.ext h)) with hlt | hgt
    · exact (hdiag r.val r.isLt).2 c hlt
    · exact hupper r c hgt
  refine ⟨?_, ?_⟩
  · ext r c
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc, hoff r c hrc]
  · intro i
    have hsq : ‖U i i‖ ^ 2 = 1 := (hdiag i.val i.isLt).1
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, hsq]
    simp

private def ZeroBelow (l : ℕ) {𝕜 : Type*} [Zero 𝕜] (U : Matrix (Fin l) (Fin l) 𝕜) (d : ℕ) : Prop :=
  ∀ r c : Fin l, l + c.val ≤ r.val + d → U r c = 0

private def IsClementsGateFamily {𝕜 : Type*} [RCLike 𝕜]
    (S : Set (Matrix (Fin 2) (Fin 2) 𝕜)) : Prop :=
  (1 ∈ S) ∧
  (∀ B ∈ S, B ∈ Matrix.unitaryGroup (Fin 2) 𝕜) ∧
  (∀ a b : 𝕜, ∃ B ∈ S, (Matrix.vecMul ![a, b] Bᴴ) 0 = 0) ∧
  (∀ a b : 𝕜, ∃ B ∈ S, (B *ᵥ ![a, b]) 1 = 0) ∧
  (∀ B ∈ S, ∀ d₀ d₁ : 𝕜, star d₀ * d₀ = 1 → star d₁ * d₁ = 1 →
    ∃ d₀' d₁' : 𝕜, star d₀' * d₀' = 1 ∧ star d₁' * d₁' = 1 ∧
      ∃ B' ∈ S, Bᴴ * Matrix.diagonal ![d₀, d₁] = Matrix.diagonal ![d₀', d₁'] * B')

/-- One odd anti-diagonal pass of Clements' algorithm (`d` odd, `1 ≤ d < l`), zeroing entries
`(l - d + k, k)` for `k = d - 1` down to `0` by right-multiplying with `Gᴴ`. -/
private theorem clements_odd_pass {l : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {S : Set (Matrix (Fin 2) (Fin 2) 𝕜)} (hS : IsClementsGateFamily S)
    {d : ℕ} (hd1 : 1 ≤ d) (hdl : d < l) (hodd : d % 2 = 1)
    {U : Matrix (Fin l) (Fin l) 𝕜} (hU : U ∈ Matrix.unitaryGroup (Fin l) 𝕜)
    (hzero : ZeroBelow l U (d - 1)) :
    ∃ (U' : Matrix (Fin l) (Fin l) 𝕜)
      (gs : List (ℕ × ℕ × Matrix (Fin 2) (Fin 2) 𝕜)),
      U' ∈ Matrix.unitaryGroup (Fin l) 𝕜 ∧
      ZeroBelow l U' d ∧
      U = U' * gateListProd (l := l) gs ∧
      (∀ g ∈ gs, g.1 + g.2.1 = d - 1 ∧ g.2.1 < d ∧ g.1 < l ∧ g.2.1 + 1 < l ∧
        g.1 % 2 = g.2.1 % 2 ∧ g.2.2 ∈ S) ∧
      gs.Pairwise (fun g₁ g₂ ↦ g₂.1 < g₁.1 ∧ g₁.2.1 < g₂.2.1) := by
  suffices ∀ (m : ℕ), m ≤ d →
      ∃ (U' : Matrix (Fin l) (Fin l) 𝕜)
        (gs : List (ℕ × ℕ × Matrix (Fin 2) (Fin 2) 𝕜)),
        U' ∈ Matrix.unitaryGroup (Fin l) 𝕜 ∧
        (∀ r c : Fin l, l + c.val ≤ r.val + (d - 1) ∨
          (l + c.val = r.val + d ∧ d - m ≤ c.val) → U' r c = 0) ∧
        U = U' * gateListProd (l := l) gs ∧
        (∀ g ∈ gs, g.1 + g.2.1 = d - 1 ∧ d - m ≤ g.2.1 ∧ g.2.1 < d ∧
          g.1 < l ∧ g.2.1 + 1 < l ∧ g.1 % 2 = g.2.1 % 2 ∧ g.2.2 ∈ S) ∧
        gs.Pairwise (fun g₁ g₂ ↦ g₂.1 < g₁.1 ∧ g₁.2.1 < g₂.2.1) by
    obtain ⟨U', gs, hU', hz', heq, hmem, hpw⟩ := this d le_rfl
    refine ⟨U', gs, hU', ?_, heq, fun g hg ↦ ?_, hpw⟩
    · intro r c hrc
      have hrlt := r.isLt
      have hclt := c.isLt
      by_cases hlt : l + c.val ≤ r.val + (d - 1)
      · exact hz' r c (Or.inl hlt)
      · exact hz' r c (Or.inr ⟨by omega, by omega⟩)
    · have hm := hmem g hg
      exact ⟨hm.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨U, [], hU, ?_, by simp [gateListProd], fun _ h ↦ absurd h List.not_mem_nil,
      List.Pairwise.nil⟩
    intro r c hrc
    have hrlt := r.isLt
    rcases hrc with h1 | ⟨h2, h3⟩
    · exact hzero r c h1
    · omega
  | succ m ih =>
    intro hmd
    obtain ⟨U₁, gs₁, hU₁, hz₁, heq₁, hmem₁, hpw₁⟩ := ih (Nat.le_of_succ_le hmd)
    set k : ℕ := d - (m + 1)
    have hk_lt : k + 1 < l := by omega
    let r₀ : Fin l := ⟨l - d + k, by omega⟩
    let c₀ : Fin l := ⟨k, by omega⟩
    let c₁ : Fin l := ⟨k + 1, hk_lt⟩
    obtain ⟨B, hPB, hBzero⟩ := hS.2.2.1 (U₁ r₀ c₀) (U₁ r₀ c₁)
    have hBU : embedTwo (l := l) k B ∈ Matrix.unitaryGroup (Fin l) 𝕜 :=
      embedTwo_mem_unitaryGroup hk_lt (hS.2.1 B hPB)
    have hBH_U : (embedTwo (l := l) k B)ᴴ ∈ Matrix.unitaryGroup (Fin l) 𝕜 := by
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact (Matrix.mem_unitaryGroup_iff').mp hBU
    let U₂ : Matrix (Fin l) (Fin l) 𝕜 := U₁ * (embedTwo (l := l) k B)ᴴ
    refine ⟨U₂, (d - 1 - k, k, B) :: gs₁,
      (Matrix.unitaryGroup (Fin l) 𝕜).mul_mem hU₁ hBH_U, ?_, ?_, ?_, ?_⟩
    · intro r c hrc
      have hrlt := r.isLt
      have hclt := c.isLt
      have hU2 : U₂ r c = (U₁ * embedTwo (l := l) k Bᴴ) r c := by
        simp only [U₂, embedTwo_conjTranspose]
      rw [hU2, mul_embedTwo_apply hk_lt]
      have hrc' : l + c.val ≤ r.val + (d - 1) ∨ (l + c.val = r.val + d ∧ k ≤ c.val) := hrc
      by_cases hc0 : c.val = k
      · simp only [hc0, ↓reduceIte]
        by_cases hrr0 : r = r₀
        · subst hrr0
          simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, c₀, c₁] using hBzero
        · have hr_gt : l + k ≤ r.val + (d - 1) := by
            have hne : r.val ≠ l - d + k := fun h ↦ hrr0 (Fin.ext h)
            rcases hrc' with h1 | ⟨h2, _⟩ <;> omega
          have h1 : U₁ r ⟨k, by omega⟩ = 0 := hz₁ r ⟨k, by omega⟩ (Or.inl hr_gt)
          have h2 : U₁ r ⟨k + 1, hk_lt⟩ = 0 := by
            by_cases hlt' : l + (k + 1) ≤ r.val + (d - 1)
            · exact hz₁ r ⟨k + 1, hk_lt⟩ (Or.inl hlt')
            · exact hz₁ r ⟨k + 1, hk_lt⟩ (Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩)
          simp [h1, h2]
      · by_cases hc1 : c.val = k + 1
        · simp only [hc1, ↓reduceIte]
          have h1 : U₁ r ⟨k, by omega⟩ = 0 := by
            rcases hrc' with h1' | ⟨h2', _⟩
            · exact hz₁ r ⟨k, by omega⟩ (Or.inl (by dsimp only; omega))
            · exact hz₁ r ⟨k, by omega⟩ (Or.inl (by dsimp only; omega))
          have h2 : U₁ r ⟨k + 1, hk_lt⟩ = 0 := by
            by_cases hlt' : l + (k + 1) ≤ r.val + (d - 1)
            · exact hz₁ r ⟨k + 1, hk_lt⟩ (Or.inl hlt')
            · rcases hrc' with h1' | ⟨h2', _⟩
              · exact absurd (by omega : l + (k + 1) ≤ r.val + (d - 1)) hlt'
              · exact hz₁ r ⟨k + 1, hk_lt⟩ (Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩)
          simp [h1, h2]
        · simp only [hc0, hc1, ↓reduceIte]
          rcases hrc' with h1 | ⟨h2, h3⟩
          · exact hz₁ r c (Or.inl h1)
          · exact hz₁ r c (Or.inr ⟨h2, by omega⟩)
    · simp only [gateListProd]
      rw [heq₁, ← Matrix.mul_assoc U₂, show U₂ * embedTwo (l := l) k B = U₁ by
        simp only [U₂, Matrix.mul_assoc, ← star_eq_conjTranspose,
          (Matrix.mem_unitaryGroup_iff').mp hBU, Matrix.mul_one]]
    · intro g hg
      rcases List.mem_cons.mp hg with hge | hg'
      · rw [hge]
        dsimp only
        exact ⟨by omega, by omega, by omega, by omega, hk_lt, by omega, hPB⟩
      · have hm := hmem₁ g hg'
        exact ⟨hm.1, by omega, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩
    · rw [List.pairwise_cons]
      refine ⟨fun g hg ↦ ?_, hpw₁⟩
      have hm := hmem₁ g hg
      have hm1 := hm.1
      have hm2 := hm.2.1
      dsimp only
      exact ⟨by omega, by omega⟩

/-- One even anti-diagonal pass of Clements' algorithm (`d` even, `2 ≤ d < l`), zeroing entries
`(l - d + k, k)` for `k = 0, ..., d - 1` by left-multiplying with `G`. -/
private theorem clements_even_pass {l : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {S : Set (Matrix (Fin 2) (Fin 2) 𝕜)} (hS : IsClementsGateFamily S)
    {d : ℕ} (hd2 : 2 ≤ d) (hdl : d < l) (heven : d % 2 = 0)
    {U : Matrix (Fin l) (Fin l) 𝕜} (hU : U ∈ Matrix.unitaryGroup (Fin l) 𝕜)
    (hzero : ZeroBelow l U (d - 1)) :
    ∃ (U' : Matrix (Fin l) (Fin l) 𝕜)
      (gs : List (ℕ × ℕ × Matrix (Fin 2) (Fin 2) 𝕜)),
      U' ∈ Matrix.unitaryGroup (Fin l) 𝕜 ∧
      ZeroBelow l U' d ∧
      U = (gateListProd (l := l) (gs.map fun g ↦ (g.1, g.2.1, g.2.2ᴴ))) * U' ∧
      (∀ g ∈ gs, g.1 + g.2.1 = 2 * l - 2 - d ∧ l - d - 1 ≤ g.2.1 ∧ g.1 < l ∧
        g.2.1 + 1 < l ∧ g.1 % 2 = g.2.1 % 2 ∧ g.2.2 ∈ S) ∧
      gs.Pairwise (fun g₁ g₂ ↦ g₂.1 < g₁.1 ∧ g₁.2.1 < g₂.2.1) := by
  suffices ∀ (m : ℕ), m ≤ d →
      ∃ (U' : Matrix (Fin l) (Fin l) 𝕜)
        (gs : List (ℕ × ℕ × Matrix (Fin 2) (Fin 2) 𝕜)),
        U' ∈ Matrix.unitaryGroup (Fin l) 𝕜 ∧
        (∀ r c : Fin l, l + c.val ≤ r.val + (d - 1) ∨
          (l + c.val = r.val + d ∧ c.val < m) → U' r c = 0) ∧
        U = (gateListProd (l := l) (gs.map fun g ↦ (g.1, g.2.1, g.2.2ᴴ))) * U' ∧
        (∀ g ∈ gs, g.1 + g.2.1 = 2 * l - 2 - d ∧ l - d - 1 ≤ g.2.1 ∧
          g.2.1 < l - d - 1 + m ∧ g.1 < l ∧ g.2.1 + 1 < l ∧ g.1 % 2 = g.2.1 % 2 ∧
          g.2.2 ∈ S) ∧
        gs.Pairwise (fun g₁ g₂ ↦ g₂.1 < g₁.1 ∧ g₁.2.1 < g₂.2.1) by
    obtain ⟨U', gs, hU', hz', heq, hmem, hpw⟩ := this d le_rfl
    refine ⟨U', gs, hU', ?_, heq, fun g hg ↦ ?_, hpw⟩
    · intro r c hrc
      have hrlt := r.isLt
      have hclt := c.isLt
      by_cases hlt : l + c.val ≤ r.val + (d - 1)
      · exact hz' r c (Or.inl hlt)
      · exact hz' r c (Or.inr ⟨by omega, by omega⟩)
    · have hm := hmem g hg
      exact ⟨hm.1, hm.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨U, [], hU, ?_, by simp [gateListProd], fun _ h ↦ absurd h List.not_mem_nil,
      List.Pairwise.nil⟩
    intro r c hrc
    rcases hrc with h1 | ⟨_, h3⟩
    · exact hzero r c h1
    · omega
  | succ m ih =>
    intro hmd
    obtain ⟨U₁, gs₁, hU₁, hz₁, heq₁, hmem₁, hpw₁⟩ := ih (Nat.le_of_succ_le hmd)
    set a : ℕ := l - d - 1 + m
    have ha_lt : a + 1 < l := by omega
    let r₀ : Fin l := ⟨a, by omega⟩
    let r₁ : Fin l := ⟨a + 1, ha_lt⟩
    let c₀ : Fin l := ⟨m, by omega⟩
    obtain ⟨B, hPB, hBzero⟩ := hS.2.2.2.1 (U₁ r₀ c₀) (U₁ r₁ c₀)
    have hBU : embedTwo (l := l) a B ∈ Matrix.unitaryGroup (Fin l) 𝕜 :=
      embedTwo_mem_unitaryGroup ha_lt (hS.2.1 B hPB)
    let U₂ : Matrix (Fin l) (Fin l) 𝕜 := embedTwo (l := l) a B * U₁
    let g_new : ℕ × ℕ × Matrix (Fin 2) (Fin 2) 𝕜 := (l - 1 - m, a, B)
    refine ⟨U₂, gs₁ ++ [g_new], (Matrix.unitaryGroup (Fin l) 𝕜).mul_mem hBU hU₁, ?_, ?_, ?_, ?_⟩
    · intro r c hrc
      have hrlt := r.isLt
      have hclt := c.isLt
      rw [show U₂ r c = (embedTwo (l := l) a B * U₁) r c from rfl, embedTwo_mul_apply ha_lt]
      by_cases hr0 : r.val = a
      · simp only [hr0, ↓reduceIte]
        have h1 : U₁ ⟨a, by omega⟩ c = 0 := by
          by_cases hlt' : l + c.val ≤ a + (d - 1)
          · exact hz₁ ⟨a, by omega⟩ c (Or.inl hlt')
          · rcases hrc with h1' | ⟨h2', h3'⟩
            · exact absurd (by omega : l + c.val ≤ a + (d - 1)) hlt'
            · exact hz₁ ⟨a, by omega⟩ c (Or.inr ⟨by dsimp only; omega, by omega⟩)
        have h2 : U₁ ⟨a + 1, ha_lt⟩ c = 0 := by
          rcases hrc with h1' | ⟨h2', _⟩ <;>
            exact hz₁ ⟨a + 1, ha_lt⟩ c (Or.inl (by dsimp only; omega))
        simp [h1, h2]
      · by_cases hr1 : r.val = a + 1
        · simp only [hr1, ↓reduceIte]
          by_cases hcc0 : c = c₀
          · subst hcc0
            simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, r₀, r₁] using hBzero
          · have hcm : c.val < m := by
              have hne : c.val ≠ m := fun h ↦ hcc0 (Fin.ext h)
              rcases hrc with h1' | ⟨h2', h3'⟩ <;> omega
            have h1 : U₁ ⟨a, by omega⟩ c = 0 := by
              by_cases hlt' : l + c.val ≤ a + (d - 1)
              · exact hz₁ ⟨a, by omega⟩ c (Or.inl hlt')
              · exact hz₁ ⟨a, by omega⟩ c (Or.inr ⟨by dsimp only; omega, hcm⟩)
            have h2 : U₁ ⟨a + 1, ha_lt⟩ c = 0 := by
              rcases hrc with h1' | ⟨h2', _⟩ <;>
                exact hz₁ ⟨a + 1, ha_lt⟩ c (Or.inl (by dsimp only; omega))
            simp [h1, h2]
        · simp only [hr0, hr1, ↓reduceIte]
          rcases hrc with h1 | ⟨h2, h3⟩
          · exact hz₁ r c (Or.inl h1)
          · exact hz₁ r c (Or.inr ⟨h2, by omega⟩)
    · rw [List.map_append, gateListProd_append, Matrix.mul_assoc]
      have hstep : gateListProd (l := l) [(l - 1 - m, a, Bᴴ)] * U₂ = U₁ := by
        simp only [gateListProd, Matrix.mul_one, U₂]
        rw [← embedTwo_conjTranspose, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
          (Matrix.mem_unitaryGroup_iff').mp hBU, Matrix.one_mul]
      rw [show ([g_new].map fun g ↦ (g.1, g.2.1, g.2.2ᴴ)) = [(l - 1 - m, a, Bᴴ)] from rfl,
        hstep, ← heq₁]
    · intro g hg
      rcases List.mem_append.mp hg with hg' | hg'
      · have hm := hmem₁ g hg'
        exact ⟨hm.1, hm.2.1, by omega, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩
      · rcases List.mem_singleton.mp hg' with hge
        rw [hge]
        dsimp only [g_new]
        exact ⟨by omega, by omega, by omega, by omega, ha_lt, by omega, hPB⟩
    · rw [List.pairwise_append]
      refine ⟨hpw₁, List.pairwise_singleton _ _, fun g hg x hx ↦ ?_⟩
      rcases List.mem_singleton.mp hx with hxe
      rw [hxe]
      dsimp only [g_new]
      have hm := hmem₁ g hg
      have hm1 := hm.1
      have hm2 := hm.2.2.1
      exact ⟨by omega, by omega⟩

/-- Push a unitary diagonal matrix left across a list of conjugate-transpose left gates while
preserving all `(t, k)` coordinates. -/
private theorem push_diag_through_leftGates {l : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {S : Set (Matrix (Fin 2) (Fin 2) 𝕜)} (hS : IsClementsGateFamily S) :
    ∀ (gs : List (ℕ × ℕ × Matrix (Fin 2) (Fin 2) 𝕜)),
      (∀ g ∈ gs, g.2.1 + 1 < l ∧ g.2.2 ∈ S) →
      ∀ (d : Fin l → 𝕜), (∀ i, star (d i) * d i = 1) →
      ∃ (d' : Fin l → 𝕜) (gs' : List (ℕ × ℕ × Matrix (Fin 2) (Fin 2) 𝕜)),
        (∀ i, star (d' i) * d' i = 1) ∧
        gs'.map (fun g ↦ (g.1, g.2.1)) = gs.map (fun g ↦ (g.1, g.2.1)) ∧
        (∀ g ∈ gs', g.2.2 ∈ S) ∧
        gateListProd (l := l) (gs.map fun g ↦ (g.1, g.2.1, g.2.2ᴴ)) * Matrix.diagonal d =
          Matrix.diagonal d' * gateListProd (l := l) gs'
  | [], _, d, hd =>
    ⟨d, [], hd, rfl, fun _ h ↦ absurd h List.not_mem_nil, by simp [gateListProd]⟩
  | (t, k, B) :: rest, hmem, d, hd => by
    have hhead := hmem (t, k, B) List.mem_cons_self
    have hk1 : k + 1 < l := hhead.1
    obtain ⟨d₁, rest', hd₁, hcoords, hPrest', hprod⟩ :=
      push_diag_through_leftGates hS rest (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)) d hd
    let ik : Fin l := ⟨k, by omega⟩
    let ik1 : Fin l := ⟨k + 1, hk1⟩
    obtain ⟨d₀', d₁', hd₀', hd₁', B', hPB', hpush⟩ :=
      hS.2.2.2.2 B hhead.2 (d₁ ik) (d₁ ik1) (hd₁ ik) (hd₁ ik1)
    let d₂ := Function.update (Function.update d₁ ik d₀') ik1 d₁'
    refine ⟨d₂, (t, k, B') :: rest', ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases h1 : i = ik1
      · subst h1; simpa [d₂] using hd₁'
      · rw [show d₂ i = Function.update d₁ ik d₀' i from Function.update_of_ne h1 _ _]
        by_cases h0 : i = ik
        · subst h0; simpa using hd₀'
        · rw [Function.update_of_ne h0]; exact hd₁ i
    · simp [hcoords]
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact hPB'
      · exact hPrest' g hg'
    · simp only [List.map_cons, gateListProd, Matrix.mul_assoc]
      rw [hprod, ← Matrix.mul_assoc (embedTwo (l := l) k Bᴴ),
        embedTwo_mul_diagonal hhead.1 Bᴴ B' d₁ d₀' d₁' hpush, Matrix.mul_assoc]

/-- Complete polymorphic Clements algorithm: for any `U ∈ unitaryGroup (Fin l) 𝕜` and any gate
family `S` satisfying `IsClementsGateFamily S`, `U` factors as a unitary diagonal matrix times `l`
alternating layers of gates from `S`. -/
private theorem clements_decomp_family {l : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {S : Set (Matrix (Fin 2) (Fin 2) 𝕜)} (hS : IsClementsGateFamily S)
    {U : Matrix (Fin l) (Fin l) 𝕜} (hU : U ∈ Matrix.unitaryGroup (Fin l) 𝕜) :
    ∃ (d : Fin l → 𝕜)
      (blocks : (r : Fin l) →
        Fin (layerBlockCount l (alternatingParity false r.val)) → Matrix (Fin 2) (Fin 2) 𝕜),
      (∀ i, star (d i) * d i = 1) ∧
      (∀ r i, blocks r i ∈ S) ∧
      U = Matrix.diagonal d *
        layerProd l (fun r ↦ alternatingLayer (alternatingParity false r.val) (blocks r)) := by
  -- Loop `m = 0, ..., l - 1` zeroing anti-diagonals `1, ..., m`.
  have hloop : ∀ (m : ℕ), m < l →
      ∃ (U' : Matrix (Fin l) (Fin l) 𝕜)
        (leftGs rightGs : List (ℕ × ℕ × Matrix (Fin 2) (Fin 2) 𝕜)),
        U' ∈ Matrix.unitaryGroup (Fin l) 𝕜 ∧
        ZeroBelow l U' m ∧
        U = gateListProd (l := l) (leftGs.map fun g ↦ (g.1, g.2.1, g.2.2ᴴ)) *
            U' * gateListProd (l := l) rightGs ∧
        (∀ g ∈ leftGs, g.1 < l ∧ g.2.1 + 1 < l ∧ g.1 % 2 = g.2.1 % 2 ∧
          2 * l - 2 - m ≤ g.1 + g.2.1 ∧ g.2.2 ∈ S) ∧
        (∀ g ∈ rightGs, g.1 < l ∧ g.2.1 + 1 < l ∧ g.1 % 2 = g.2.1 % 2 ∧
          g.1 + g.2.1 + 1 ≤ m ∧ g.2.2 ∈ S) ∧
        leftGs.Pairwise (fun g₁ g₂ ↦
          (g₁.2.1 + 2 ≤ g₂.2.1 ∨ g₂.2.1 + 2 ≤ g₁.2.1 ∨ g₂.1 < g₁.1) ∧
          (g₁.1 = g₂.1 → g₁.2.1 ≠ g₂.2.1)) ∧
        rightGs.Pairwise (fun g₁ g₂ ↦
          (g₁.2.1 + 2 ≤ g₂.2.1 ∨ g₂.2.1 + 2 ≤ g₁.2.1 ∨ g₂.1 < g₁.1) ∧
          (g₁.1 = g₂.1 → g₁.2.1 ≠ g₂.2.1)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨U, [], [], hU, fun r c hrc ↦ absurd hrc (by omega),
        by simp [gateListProd], fun _ h ↦ absurd h List.not_mem_nil,
        fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil, List.Pairwise.nil⟩
    | succ m ih =>
      intro hml
      obtain ⟨U₁, lGs, rGs, hU₁, hz₁, heq₁, hlMem, hrMem, hlPw, hrPw⟩ :=
        ih (Nat.lt_of_succ_lt hml)
      by_cases hodd : (m + 1) % 2 = 1
      · obtain ⟨U₂, gsNew, hU₂, hz₂, heq₂, hnewMem, hnewPw⟩ :=
          clements_odd_pass hS (by omega) hml hodd hU₁ hz₁
        refine ⟨U₂, lGs, gsNew ++ rGs, hU₂, hz₂, ?_, ?_, ?_, hlPw, ?_⟩
        · rw [heq₁, heq₂, gateListProd_append]
          simp only [Matrix.mul_assoc]
        · intro g hg
          have hm := hlMem g hg
          exact ⟨hm.1, hm.2.1, hm.2.2.1, by omega, hm.2.2.2.2⟩
        · intro g hg
          rcases List.mem_append.mp hg with hg' | hg'
          · have hm := hnewMem g hg'
            exact ⟨hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, by omega, hm.2.2.2.2.2⟩
          · have hm := hrMem g hg'
            exact ⟨hm.1, hm.2.1, hm.2.2.1, by omega, hm.2.2.2.2⟩
        · rw [List.pairwise_append]
          refine ⟨hnewPw.imp fun h ↦ ⟨Or.inr (Or.inr h.1), fun heq ↦ by omega⟩, hrPw,
            fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩
          have hm₁ := hnewMem g₁ hg₁
          have hm₂ := hrMem g₂ hg₂
          have hev₂ : (g₂.1 + g₂.2.1) % 2 = 0 := by omega
          have hsum₂ : g₂.1 + g₂.2.1 + 2 ≤ g₁.1 + g₁.2.1 := by omega
          by_cases hclose : g₁.2.1 + 2 ≤ g₂.2.1 ∨ g₂.2.1 + 2 ≤ g₁.2.1
          · exact ⟨hclose.imp id Or.inl, fun _ ↦ by omega⟩
          · have hlt : g₂.1 < g₁.1 := by omega
            exact ⟨Or.inr (Or.inr hlt), fun heq ↦ absurd heq (ne_of_gt hlt)⟩
      · have heven : (m + 1) % 2 = 0 := by omega
        obtain ⟨U₂, gsNew, hU₂, hz₂, heq₂, hnewMem, hnewPw⟩ :=
          clements_even_pass hS (by omega) hml heven hU₁ hz₁
        refine ⟨U₂, lGs ++ gsNew, rGs, hU₂, hz₂, ?_, ?_, ?_, ?_, hrPw⟩
        · rw [heq₁, heq₂, List.map_append, gateListProd_append]
          simp only [Matrix.mul_assoc]
        · intro g hg
          rcases List.mem_append.mp hg with hg' | hg'
          · have hm := hlMem g hg'
            exact ⟨hm.1, hm.2.1, hm.2.2.1, by omega, hm.2.2.2.2⟩
          · have hm := hnewMem g hg'
            exact ⟨hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, by omega, hm.2.2.2.2.2⟩
        · intro g hg
          have hm := hrMem g hg
          exact ⟨hm.1, hm.2.1, hm.2.2.1, by omega, hm.2.2.2.2⟩
        · rw [List.pairwise_append]
          refine ⟨hlPw, hnewPw.imp fun h ↦ ⟨Or.inr (Or.inr h.1), fun heq ↦ by omega⟩,
            fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩
          have hm₁ := hlMem g₁ hg₁
          have hm₂ := hnewMem g₂ hg₂
          have hev₁ : (g₁.1 + g₁.2.1) % 2 = 0 := by omega
          have hsum : g₂.1 + g₂.2.1 + 2 ≤ g₁.1 + g₁.2.1 := by omega
          by_cases hclose : g₁.2.1 + 2 ≤ g₂.2.1 ∨ g₂.2.1 + 2 ≤ g₁.2.1
          · exact ⟨hclose.imp id Or.inl, fun _ ↦ by omega⟩
          · have hlt : g₂.1 < g₁.1 := by omega
            exact ⟨Or.inr (Or.inr hlt), fun heq ↦ absurd heq (ne_of_gt hlt)⟩
  cases l with
  | zero =>
    refine ⟨Fin.elim0, fun r ↦ Fin.elim0 r, fun i ↦ Fin.elim0 i, fun r ↦ Fin.elim0 r, ?_⟩
    ext i; exact Fin.elim0 i
  | succ l' =>
    obtain ⟨U', lGs, rGs, hU', hz', heq', hlMem, hrMem, hlPw, hrPw⟩ :=
      hloop l' (Nat.lt_succ_self l')
    have hupper : ∀ r c : Fin (l' + 1), c.val < r.val → U' r c = 0 :=
      fun r c hcr ↦ hz' r c (by omega)
    obtain ⟨hU'diag, hd_unit⟩ := upperTriangular_unitary_eq_diagonal hU' hupper
    obtain ⟨d', lGs', hd', hcoords, hPlGs', hpush⟩ :=
      push_diag_through_leftGates hS lGs
        (fun g hg ↦ ⟨(hlMem g hg).2.1, (hlMem g hg).2.2.2.2⟩)
        (fun i ↦ U' i i) hd_unit
    have hUeq : U = Matrix.diagonal d' * gateListProd (l := l' + 1) (lGs' ++ rGs) := by
      rw [heq', hU'diag, hpush, gateListProd_append, Matrix.mul_assoc]
    have hl'Mem : ∀ g ∈ lGs', g.1 < l' + 1 ∧ g.2.1 + 1 < l' + 1 ∧ g.1 % 2 = g.2.1 % 2 ∧
        2 * (l' + 1) - 2 - l' ≤ g.1 + g.2.1 := by
      intro g hg
      have hmem_map : (g.1, g.2.1) ∈ lGs.map (fun x ↦ (x.1, x.2.1)) := by
        rw [← hcoords]; exact List.mem_map_of_mem hg
      obtain ⟨x, hx, hxeq⟩ := List.mem_map.mp hmem_map
      have hm := hlMem x hx
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxeq
      rw [← h1, ← h2]
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
    have hl'Pw : lGs'.Pairwise (fun g₁ g₂ ↦
        (g₁.2.1 + 2 ≤ g₂.2.1 ∨ g₂.2.1 + 2 ≤ g₁.2.1 ∨ g₂.1 < g₁.1) ∧
        (g₁.1 = g₂.1 → g₁.2.1 ≠ g₂.2.1)) := by
      have hmap : (lGs.map fun g ↦ (g.1, g.2.1)).Pairwise (fun p₁ p₂ ↦
          (p₁.2 + 2 ≤ p₂.2 ∨ p₂.2 + 2 ≤ p₁.2 ∨ p₂.1 < p₁.1) ∧
          (p₁.1 = p₂.1 → p₁.2 ≠ p₂.2)) := by
        rw [List.pairwise_map]; exact hlPw
      rw [← hcoords, List.pairwise_map] at hmap
      exact hmap
    have hvalid : BrickWallValid (l' + 1) (lGs' ++ rGs) := by
      refine ⟨fun g hg ↦ ?_, ?_⟩
      · rcases List.mem_append.mp hg with hg' | hg'
        · have hm := hl'Mem g hg'; exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
        · have hm := hrMem g hg'; exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
      · rw [List.pairwise_append]
        refine ⟨hl'Pw, hrPw, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩
        have hm₁ := hl'Mem g₁ hg₁
        have hm₂ := hrMem g₂ hg₂
        have hev₁ : (g₁.1 + g₁.2.1) % 2 = 0 := by omega
        have hev₂ : (g₂.1 + g₂.2.1) % 2 = 0 := by omega
        have hsum : g₂.1 + g₂.2.1 + 2 ≤ g₁.1 + g₁.2.1 := by omega
        by_cases hclose : g₁.2.1 + 2 ≤ g₂.2.1 ∨ g₂.2.1 + 2 ≤ g₁.2.1
        · exact ⟨hclose.imp id Or.inl, fun _ ↦ by omega⟩
        · have hlt : g₂.1 < g₁.1 := by omega
          exact ⟨Or.inr (Or.inr hlt), fun heq ↦ absurd heq (ne_of_gt hlt)⟩
    obtain ⟨gsSorted, hperm, hsort, hvalidS, hprodS⟩ :=
      sort_brickWall_gates (lGs' ++ rGs) hvalid
    have hP_all : ∀ g ∈ gsSorted, g.2.2 ∈ S := by
      intro g hg
      rcases List.mem_append.mp (hperm.subset hg) with hg' | hg'
      · exact hPlGs' g hg'
      · exact (hrMem g hg').2.2.2.2
    obtain ⟨blocks, hPblocks, hpack⟩ :=
      pack_sorted_brickWall (· ∈ S) hS.1 (l' + 1) gsSorted
        (fun g hg ↦ by
          have hv := hvalidS.1 g hg
          exact ⟨hv.1, hv.2.1, hv.2.2, hP_all g hg⟩)
        hsort (hvalidS.2.imp fun h ↦ h.2)
    refine ⟨d', blocks, hd', hPblocks, ?_⟩
    rw [hUeq, ← hprodS, hpack]

/-! ### Complex Givens & `R_y R_z` layer synthesis (eq. (3)–(4)) -/

/-- Any unit-modulus complex number equals `exp (I * arg z)`. -/
private theorem complex_eq_exp_arg_of_star_mul_self {z : ℂ} (hz : star z * z = 1) :
    z = Complex.exp (Complex.I * Complex.arg z) := by
  have hnorm : ‖z‖ = 1 := by
    have hre := congrArg Complex.re hz
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.one_re] at hre
    nlinarith [norm_nonneg z]
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hnorm, Complex.ofReal_one, one_mul, mul_comm (Complex.arg z : ℂ) Complex.I] at h
  exact h.symm

private theorem isClementsGateFamily_complexGivens :
    IsClementsGateFamily {B : Matrix (Fin 2) (Fin 2) ℂ | ∃ θ φ : ℝ, B = givensMat θ φ} := by
  refine ⟨⟨0, 0, givensMat_zero_zero.symm⟩, ?_, ?_, ?_, ?_⟩
  · rintro B ⟨θ, φ, rfl⟩; exact givensMat_mem_unitaryGroup θ φ
  · intro a b
    obtain ⟨θ, φ, _, h⟩ := exists_givens_conjTranspose_zero_fst a b
    exact ⟨givensMat θ φ, ⟨θ, φ, rfl⟩, by simpa using congrFun h 0⟩
  · intro a b
    obtain ⟨θ, φ, _, h⟩ := exists_givens_mulVec_zero_snd a b
    exact ⟨givensMat θ φ, ⟨θ, φ, rfl⟩, by simpa using congrFun h 1⟩
  · rintro B ⟨θ, φ, rfl⟩ d₀ d₁ hd₀ hd₁
    have h0 := complex_eq_exp_arg_of_star_mul_self hd₀
    have h1 := complex_eq_exp_arg_of_star_mul_self hd₁
    let α₀ := Complex.arg d₀
    let α₁ := Complex.arg d₁
    refine ⟨Complex.exp (Complex.I * ↑(α₁ - φ)), Complex.exp (Complex.I * ↑α₁), ?_, ?_,
      givensMat (-θ) (α₀ - α₁), ⟨-θ, α₀ - α₁, rfl⟩, ?_⟩
    · simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, neg_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    · simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, neg_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    · have hpush := givensMat_conjTranspose_mul_diagPhase θ φ α₀ α₁
      convert hpush using 2
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [diagPhase_eq_diagonal, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one,
            Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            ↓reduceIte, Fin.reduceEq]
        · exact h0
        · exact h1
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [diagPhase_eq_diagonal]

/-- **Clements `l`-layer Givens decomposition** (`main.tex:200-226`): every `l × l` unitary matrix
`U ∈ U(l)` decomposes as `U = D̃ L̃_l ⋯ L̃_1`, where the `l` layers `L̃_j` alternate between the two
forms in eq. (3) with `2 × 2` Givens blocks and `D̃` is a diagonal phase
matrix. -/
theorem unitary_clements_givens_decomp {l : ℕ} {U : Matrix (Fin l) (Fin l) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin l) ℂ) :
    ∃ (β : Fin l → ℝ)
      (L : (r : Fin l) → GivensLayerParams l (alternatingParity false r.val)),
      U = diagPhase β * layerProd l (fun r ↦ givensLayerMat (L r)) := by
  classical
  obtain ⟨d, blocks, hd, hPblocks, hUeq⟩ :=
    clements_decomp_family isClementsGateFamily_complexGivens hU
  let β : Fin l → ℝ := fun i ↦ Complex.arg (d i)
  let L : (r : Fin l) → GivensLayerParams l (alternatingParity false r.val) := fun r ↦
    { theta := fun i ↦ (hPblocks r i).choose
      phi := fun i ↦ (hPblocks r i).choose_spec.choose }
  refine ⟨β, L, ?_⟩
  have hd_eq : Matrix.diagonal d = diagPhase β := by
    rw [diagPhase_eq_diagonal]
    congr 1
    funext i
    exact complex_eq_exp_arg_of_star_mul_self (hd i)
  have hL_eq : ∀ r : Fin l,
      alternatingLayer (alternatingParity false r.val) (blocks r) = givensLayerMat (L r) := by
    intro r
    rw [givensLayerMat_eq]
    congr 1
    funext i
    exact (hPblocks r i).choose_spec.choose_spec
  rw [hUeq, hd_eq]
  congr 1
  congr 1
  funext r
  exact hL_eq r

/-- Applying eq. (2) simultaneously to every `2 × 2` block of a Givens layer
pushes a right diagonal phase matrix `diagPhase β` to the left and turns the layer into an
`R_y R_z` layer (`main.tex:245-256`). -/
theorem givensLayerMat_mul_diagPhase {l : ℕ} {p : Bool}
    (L : GivensLayerParams l p) (β : Fin l → ℝ) :
    ∃ (β' : Fin l → ℝ) (L' : RyRzLayerParams l p),
      givensLayerMat L * diagPhase β = diagPhase β' * ryRzLayerMat L' := by
  set offset := if p then 1 else 0
  have hoff_eq : (if p then 1 else 0) = offset := rfl
  let β' : Fin l → ℝ := fun i ↦
    if h1 : offset ≤ i.val then
      let b := (i.val - offset) / 2
      if h2 : b < layerBlockCount l p then
        let k := layerBlockStart p b
        have hk : k + 1 < l := layerBlockStart_add_one_lt h2
        (L.phi ⟨b, h2⟩ + β ⟨k, by omega⟩ + β ⟨k + 1, hk⟩) / 2
      else β i
    else β i
  let L' : RyRzLayerParams l p :=
    { theta := L.theta
      phi := fun r ↦
        let k := layerBlockStart p r.val
        have hk : k + 1 < l := layerBlockStart_add_one_lt r.isLt
        (β ⟨k + 1, hk⟩ - β ⟨k, by omega⟩ - L.phi r) / 2 }
  refine ⟨β', L', ?_⟩
  ext i j
  rw [givensLayerMat_eq, ryRzLayerMat_eq, diagPhase_eq_diagonal, diagPhase_eq_diagonal,
    Matrix.mul_diagonal, Matrix.diagonal_mul, alternatingLayer_apply, alternatingLayer_apply]
  dsimp only
  simp only [hoff_eq]
  by_cases h1 : offset ≤ i.val ∧ offset ≤ j.val
  · simp only [h1, and_self, ↓reduceIte]
    by_cases hsame : (i.val - offset) / 2 = (j.val - offset) / 2
    · simp only [← hsame, ↓reduceIte]
      by_cases hlt : (i.val - offset) / 2 < layerBlockCount l p
      · simp only [hlt, ↓reduceDIte]
        let r : Fin (layerBlockCount l p) := ⟨(i.val - offset) / 2, hlt⟩
        let k := layerBlockStart p r.val
        have hk : k + 1 < l := layerBlockStart_add_one_lt hlt
        have hk_def : k = 2 * ((i.val - offset) / 2) + offset := by
          cases p <;> simp [k, r, offset]
        let a : Fin 2 := ⟨(i.val - offset) % 2, Nat.mod_lt _ (by omega)⟩
        let b : Fin 2 := ⟨(j.val - offset) % 2, Nat.mod_lt _ (by omega)⟩
        have hb_val : (![β ⟨k, by omega⟩, β ⟨k + 1, hk⟩] : Fin 2 → ℝ) b = β j := by
          rcases Nat.mod_two_eq_zero_or_one (j.val - offset) with hm | hm
          · have hb0 : b = 0 := Fin.ext hm
            have hj0 : j = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
            simp [hb0, hj0]
          · have hb1 : b = 1 := Fin.ext hm
            have hj1 : j = ⟨k + 1, hk⟩ := Fin.ext (by dsimp only; omega)
            simp [hb1, hj1]
        have hβ'i : β' i = (L.phi r + β ⟨k, by omega⟩ + β ⟨k + 1, hk⟩) / 2 := by
          simp only [β', h1.1, ↓reduceDIte, hlt, r, k]
        have h2 := congrFun (congrFun
          (givensMat_mul_diagPhase_eq (L.theta r) (L.phi r) (β ⟨k, by omega⟩) (β ⟨k + 1, hk⟩))
          a) b
        rw [hβ'i]
        rw [Matrix.mul_assoc, diagPhase_eq_diagonal, diagPhase_eq_diagonal,
          Matrix.mul_diagonal, Matrix.diagonal_mul] at h2
        have h2' : givensMat (L.theta r) (L.phi r) a b * Complex.exp (Complex.I * ↑(β j)) =
            Complex.exp (Complex.I * ↑((L.phi r + β ⟨k, by omega⟩ + β ⟨k + 1, hk⟩) / 2)) *
              (rotY (L.theta r) * rotZ (L'.phi r)) a b := by
          have ha_val : (![(L.phi r + β ⟨k, by omega⟩ + β ⟨k + 1, hk⟩) / 2,
              (L.phi r + β ⟨k, by omega⟩ + β ⟨k + 1, hk⟩) / 2] : Fin 2 → ℝ) a =
              (L.phi r + β ⟨k, by omega⟩ + β ⟨k + 1, hk⟩) / 2 := by
            rcases Nat.mod_two_eq_zero_or_one (i.val - offset) with hm | hm
            · have ha0 : a = 0 := Fin.ext hm; simp [ha0]
            · have ha1 : a = 1 := Fin.ext hm; simp [ha1]
          simpa [hb_val, ha_val, L', k] using h2
        exact h2'
      · simp only [hlt, ↓reduceDIte]
        by_cases hij : i = j
        · subst hij; simp [β', h1.1, hlt]
        · simp [hij]
    · simp [hsame]
  · simp only [h1, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      have hni : ¬offset ≤ i.val := fun h ↦ h1 ⟨h, h⟩
      simp [β', hni]
    · simp [hij]

/-- **Equation (4)** (`\label{eq:lay}`, `main.tex:251-257`): every `l × l` unitary `U ∈ U(l)`
decomposes as `U = D L_l ⋯ L_1` where each `L_j` is an alternating layer of eq. (3) form with
`2 × 2` blocks `R_y(θ) R_z(φ')` and `D` is a diagonal phase matrix. -/
theorem unitary_ry_rz_layer_decomp {l : ℕ} {U : Matrix (Fin l) (Fin l) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin l) ℂ) :
    ∃ (β : Fin l → ℝ)
      (L : (r : Fin l) → RyRzLayerParams l (alternatingParity false r.val)),
      U = diagPhase β * layerProd l (fun r ↦ ryRzLayerMat (L r)) := by
  obtain ⟨β₀, L₀, hU₀⟩ := unitary_clements_givens_decomp hU
  have hpush_prod : ∀ (s : ℕ)
      (Ls : (r : Fin s) → GivensLayerParams l (alternatingParity false r.val))
      (β : Fin l → ℝ),
      ∃ (β' : Fin l → ℝ)
        (Ls' : (r : Fin s) → RyRzLayerParams l (alternatingParity false r.val)),
        layerProd s (fun r ↦ givensLayerMat (Ls r)) * diagPhase β =
          diagPhase β' * layerProd s (fun r ↦ ryRzLayerMat (Ls' r)) := by
    intro s
    induction s with
    | zero =>
      intro _ β
      exact ⟨β, fun r ↦ Fin.elim0 r, by simp⟩
    | succ s ih =>
      intro Ls β
      obtain ⟨β₁, Ls₁, h₁⟩ := ih (fun r ↦ Ls r.castSucc) β
      obtain ⟨β₂, Ltop, htop⟩ := givensLayerMat_mul_diagPhase (Ls ⟨s, Nat.lt_succ_self s⟩) β₁
      let Ls' : (r : Fin (s + 1)) → RyRzLayerParams l (alternatingParity false r.val) :=
        fun r ↦ if hr : r.val = s then cast (by rw [hr]) Ltop else Ls₁ ⟨r.val, by omega⟩
      refine ⟨β₂, Ls', ?_⟩
      rw [layerProd_succ, Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, htop, Matrix.mul_assoc,
        layerProd_succ]
      congr 1
      congr 1
      · simp [Ls']
      · congr 1
        funext r
        have hne : r.val ≠ s := ne_of_lt r.isLt
        simp only [Fin.val_castSucc, Ls', hne, ↓reduceDIte, Fin.eta]
  obtain ⟨β₁, L', hpush⟩ := hpush_prod l L₀ (fun _ ↦ 0)
  have hdiag0 : diagPhase (l := l) (fun _ ↦ 0) = 1 := by
    rw [diagPhase_eq_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; simp
  refine ⟨fun i ↦ β₀ i + β₁ i, L', ?_⟩
  have hdiag_mul : diagPhase β₀ * diagPhase β₁ = diagPhase (fun i ↦ β₀ i + β₁ i) := by
    rw [diagPhase_eq_diagonal, diagPhase_eq_diagonal, diagPhase_eq_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  calc
    U = diagPhase β₀ * (layerProd l (fun r ↦ givensLayerMat (L₀ r)) *
        diagPhase (fun _ ↦ 0)) := by rw [hdiag0, Matrix.mul_one, hU₀]
    _ = diagPhase β₀ * (diagPhase β₁ * layerProd l (fun r ↦ ryRzLayerMat (L' r))) := by
        rw [hpush]
    _ = diagPhase (fun i ↦ β₀ i + β₁ i) * layerProd l (fun r ↦ ryRzLayerMat (L' r)) := by
        rw [← Matrix.mul_assoc, hdiag_mul]

/-! ### Real orthogonal `R_y`-only synthesis (`main.tex:323-325`) -/

private theorem real_eq_signVal_of_mul_self {x : ℝ} (hx : star x * x = 1) :
    ∃ b : Bool, x = signVal (R := ℝ) b := by
  have hsq : x * x = 1 := by simpa using hx
  rcases mul_self_eq_one_iff.mp hsq with rfl | rfl
  · exact ⟨false, signVal_false.symm⟩
  · exact ⟨true, signVal_true.symm⟩

private theorem isClementsGateFamily_realRotY :
    IsClementsGateFamily {B : Matrix (Fin 2) (Fin 2) ℝ | ∃ θ : ℝ, B = rotYReal θ} := by
  refine ⟨⟨0, rotYReal_zero.symm⟩, ?_, ?_, ?_, ?_⟩
  · rintro B ⟨θ, rfl⟩
    simpa [Matrix.orthogonalGroup] using rotYReal_mem_orthogonalGroup θ
  · intro a b
    obtain ⟨θ, _, h⟩ := exists_rotYReal_transpose_zero_fst a b
    refine ⟨rotYReal θ, ⟨θ, rfl⟩, ?_⟩
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using congrFun h 0
  · intro a b
    obtain ⟨θ, _, h⟩ := exists_rotYReal_mulVec_zero_snd a b
    exact ⟨rotYReal θ, ⟨θ, rfl⟩, by simpa using congrFun h 1⟩
  · rintro B ⟨θ, rfl⟩ d₀ d₁ hd₀ hd₁
    obtain ⟨s₀, rfl⟩ := real_eq_signVal_of_mul_self hd₀
    obtain ⟨s₁, rfl⟩ := real_eq_signVal_of_mul_self hd₁
    refine ⟨signVal s₀, signVal s₁, hd₀, hd₁,
      rotYReal (-(signVal (R := ℝ) s₀ * signVal (R := ℝ) s₁ * θ)),
      ⟨-(signVal (R := ℝ) s₀ * signVal (R := ℝ) s₁ * θ), rfl⟩, ?_⟩
    have hpush := rotYReal_transpose_mul_diagSign θ s₀ s₁
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    convert hpush using 2 <;>
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [diagSign_eq_diagonal]

/-- **Real-unitary `R_y`-only synthesis** (`main.tex:323-325`): every real orthogonal matrix
`U ∈ O(l)` decomposes as `U = D L_l ⋯ L_1` with `l` alternating layers of `R_y` rotations only
(no `R_z` gates) and a final diagonal sign matrix `D = diag(±1, ..., ±1)`. -/
theorem orthogonal_ry_layer_decomp {l : ℕ} {U : Matrix (Fin l) (Fin l) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin l) ℝ) :
    ∃ (s : Fin l → Bool)
      (theta : (r : Fin l) → Fin (layerBlockCount l (alternatingParity false r.val)) → ℝ),
      U = diagSign (R := ℝ) s *
        layerProd l (fun r ↦ ryLayerMatReal (alternatingParity false r.val) (theta r)) := by
  classical
  have hU' : U ∈ Matrix.unitaryGroup (Fin l) ℝ := by simpa [Matrix.orthogonalGroup] using hU
  obtain ⟨d, blocks, hd, hPblocks, hUeq⟩ :=
    clements_decomp_family isClementsGateFamily_realRotY hU'
  let s : Fin l → Bool := fun i ↦ (real_eq_signVal_of_mul_self (hd i)).choose
  let theta : (r : Fin l) → Fin (layerBlockCount l (alternatingParity false r.val)) → ℝ :=
    fun r i ↦ (hPblocks r i).choose
  refine ⟨s, theta, ?_⟩
  have hd_eq : Matrix.diagonal d = diagSign (R := ℝ) s := by
    rw [diagSign_eq_diagonal]
    congr 1
    funext i
    exact (real_eq_signVal_of_mul_self (hd i)).choose_spec
  have hL_eq : ∀ r : Fin l,
      alternatingLayer (alternatingParity false r.val) (blocks r) =
        ryLayerMatReal (alternatingParity false r.val) (theta r) := by
    intro r
    rw [ryLayerMatReal_eq]
    congr 1
    funext i
    exact (hPblocks r i).choose_spec
  rw [hUeq, hd_eq]
  congr 1
  congr 1
  funext r
  exact hL_eq r

end Papers.arxiv_2605_28489
