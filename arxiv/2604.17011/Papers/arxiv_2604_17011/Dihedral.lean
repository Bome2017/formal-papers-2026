module

/- Source paper attribution (adapted work):
Title: The Cayley graph of a quandle
Authors: David Dolžan, Bogdana Oliynyk
Source: arXiv:2604.17011 (v1), https://arxiv.org/abs/2604.17011
Copyright: Copyright (c) 2026 David Dolžan, Bogdana Oliynyk
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2604_17011.Defs

/-!
# Cayley Digraphs of Finite Dihedral Quandles `R_n`

This module characterizes the right Cayley digraph `cayleyDigraph (Quandle.Dihedral n)` of
finite dihedral quandles `R_n` from Section 3 of `arXiv:2604.17011v1` (Proposition 3.4 and
Figure 1): symmetry for every `n : ℕ`, completeness and isomorphism with `⊤ : Digraph (Fin n)`
for odd `n`, parity decomposition into two complete strongly and weakly connected components
isomorphic to `⊤ : Digraph (Fin (n / 2))` for positive even `n`, and the complete arc
characterization of `R_4` matching Figure 1.

## Main declarations

- `Papers.arxiv_2604_17011.isSymmetric_cayleyDigraph_dihedral`: symmetry of
  `cayleyDigraph (Quandle.Dihedral n)` for every `n : ℕ`.
- `isCompleteDirected_cayleyDigraph_dihedral_of_odd`, `cayleyDigraphDihedralOddIsoTop`,
  `nonempty_iso_top_cayleyDigraph_dihedral_of_odd`, `dihedral_odd`: completeness and isomorphism
  with `⊤ : Digraph (Fin n)` for odd `n`.
- `cayleyDigraph_dihedral_even_adj_iff`, `cayleyDigraph_dihedral_even_adj_iff_mod`,
  `cayleyDigraph_dihedral_even_adj_iff_add_mod`, `toSCC_cayleyDigraph_dihedral_even_eq_iff`,
  `toWCC_cayleyDigraph_dihedral_even_eq_iff`, `sccEquiv_cayleyDigraph_dihedral_even`,
  `wccEquiv_cayleyDigraph_dihedral_even`, `card_scc_cayleyDigraph_dihedral_even`,
  `card_wcc_cayleyDigraph_dihedral_even`,
  `isCompleteDirected_induce_scc_cayleyDigraph_dihedral_even`,
  `isCompleteDirected_induce_wcc_cayleyDigraph_dihedral_even`,
  `isoTop_induce_scc_cayleyDigraph_dihedral_even`,
  `nonempty_iso_top_induce_scc_cayleyDigraph_dihedral_even`,
  `nonempty_iso_top_induce_wcc_cayleyDigraph_dihedral_even`, `dihedral_even`: parity
  decomposition for positive even `n`.
- `dihedral_four_adj_iff`, `dihedral_four_cayleyDigraph`, `dihedral_three_cayleyDigraph`:
  full arc characterization of `R_4` (Figure 1) and concrete sanity checks on `R_4` and `R_3`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2604.17011v1`, Section 3):
- Proposition 3.4: `isSymmetric_cayleyDigraph_dihedral`,
  `isCompleteDirected_cayleyDigraph_dihedral_of_odd`, `cayleyDigraphDihedralOddIsoTop`,
  `nonempty_iso_top_cayleyDigraph_dihedral_of_odd`, `dihedral_odd`,
  `cayleyDigraph_dihedral_even_adj_iff`, `cayleyDigraph_dihedral_even_adj_iff_mod`,
  `cayleyDigraph_dihedral_even_adj_iff_add_mod`, `toSCC_cayleyDigraph_dihedral_even_eq_iff`,
  `toWCC_cayleyDigraph_dihedral_even_eq_iff`, `sccEquiv_cayleyDigraph_dihedral_even`,
  `wccEquiv_cayleyDigraph_dihedral_even`, `card_scc_cayleyDigraph_dihedral_even`,
  `card_wcc_cayleyDigraph_dihedral_even`,
  `isReflexiveCompleteOn_scc_cayleyDigraph_dihedral_even`,
  `isCompleteDirected_induce_scc_cayleyDigraph_dihedral_even`,
  `isCompleteDirected_induce_wcc_cayleyDigraph_dihedral_even`,
  `mem_carrier_scc_dihedral_even_iff`, `sccCarrierEquivFin_cayleyDigraph_dihedral_even`,
  `isoTop_induce_scc_cayleyDigraph_dihedral_even`,
  `nonempty_iso_top_induce_scc_cayleyDigraph_dihedral_even`,
  `nonempty_iso_top_induce_wcc_cayleyDigraph_dihedral_even`, `dihedral_even`,
  `dihedral_three_cayleyDigraph`.
- Figure 1 (`R_4`): `dihedral_four_adj_iff`, `dihedral_four_cayleyDigraph`.
-/

@[expose] public section

open scoped Quandles Papers.arxiv_2604_17011

namespace Papers.arxiv_2604_17011

/-! ### Dihedral Quandles `R_n` -/

section Dihedral

/-- For every `n : ℕ`, the Cayley digraph of the dihedral quandle `Quandle.Dihedral n` is
symmetric. -/
theorem isSymmetric_cayleyDigraph_dihedral (n : ℕ) :
    (cayleyDigraph (Quandle.Dihedral n)).IsSymmetric := by
  rw [Digraph.isSymmetric_iff]
  intro a c hac
  obtain ⟨b, hb⟩ := (cayleyDigraph_adj a c).mp hac
  exact (cayleyDigraph_adj c a).mpr
    ⟨b, hb ▸ (isInvolutory_iff_rightAct.mp (Quandle.isInvolutory_dihedral n) a b)⟩

/-- For every odd `n : ℕ`, the Cayley digraph of `Quandle.Dihedral n` is complete
(`IsCompleteDirected`). -/
theorem isCompleteDirected_cayleyDigraph_dihedral_of_odd {n : ℕ} (hn : Odd n) :
    IsCompleteDirected (cayleyDigraph (Quandle.Dihedral n)) := by
  rw [isCompleteDirected_iff_forall_adj]
  intro a c
  rw [cayleyDigraph_adj]
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime 2 hn.coprime_two_left
  let b : Quandle.Dihedral n :=
    Quandle.Dihedral.ofZMod (↑u⁻¹ * (Quandle.Dihedral.toZMod c + Quandle.Dihedral.toZMod a))
  refine ⟨b, ?_⟩
  rw [dihedral_rightAct]
  apply Quandle.Dihedral.ext
  rw [Quandle.Dihedral.toZMod_ofZMod]
  simp only [b, Quandle.Dihedral.toZMod_ofZMod]
  have h2u : (2 : ZMod n) * (↑u⁻¹ : ZMod n) = 1 := by
    rw [← Nat.cast_two, ← ZMod.coe_unitOfCoprime 2 hn.coprime_two_left]
    exact Units.mul_inv u
  rw [← mul_assoc, h2u, one_mul, add_sub_cancel_right]

/-- For odd `n : ℕ`, explicit digraph isomorphism between `cayleyDigraph (Quandle.Dihedral n)`
and the complete digraph `⊤ : Digraph (Fin n)`. -/
def cayleyDigraphDihedralOddIsoTop {n : ℕ} (hn : Odd n) :
    (cayleyDigraph (Quandle.Dihedral n)).Iso (⊤ : Digraph (Fin n)) :=
  have : NeZero n := ⟨hn.pos.ne'⟩
  { toEquiv := (Quandle.Dihedral.equivZMod n).trans (ZMod.finEquiv n).toEquiv.symm
    map_rel_iff' {a c} := by
      have htop : cayleyDigraph (Quandle.Dihedral n) = ⊤ :=
        isCompleteDirected_iff.mp (isCompleteDirected_cayleyDigraph_dihedral_of_odd hn)
      simp [htop] }

/-- Forward evaluation of `cayleyDigraphDihedralOddIsoTop`. -/
@[simp] theorem cayleyDigraphDihedralOddIsoTop_apply {n : ℕ} (hn : Odd n)
    (a : Quandle.Dihedral n) :
    (cayleyDigraphDihedralOddIsoTop hn a).val = (Quandle.Dihedral.toZMod a).val := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ _ => rfl

/-- Inverse evaluation of `cayleyDigraphDihedralOddIsoTop`. -/
@[simp] theorem cayleyDigraphDihedralOddIsoTop_symm_apply {n : ℕ} (hn : Odd n) (j : Fin n) :
    (Quandle.Dihedral.toZMod ((cayleyDigraphDihedralOddIsoTop hn).symm j)).val = j.val := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ _ => rfl

/-- For odd `n : ℕ`, `cayleyDigraph (Quandle.Dihedral n)` is isomorphic to `⊤ : Digraph (Fin n)`.
-/
theorem nonempty_iso_top_cayleyDigraph_dihedral_of_odd {n : ℕ} (hn : Odd n) :
    Nonempty ((cayleyDigraph (Quandle.Dihedral n)).Iso (⊤ : Digraph (Fin n))) :=
  ⟨cayleyDigraphDihedralOddIsoTop hn⟩

/-- **Odd-modulus dihedral Cayley graph**: for every odd `n : ℕ`,
`cayleyDigraph (Quandle.Dihedral n)` is complete (`IsCompleteDirected`) and isomorphic to
`⊤ : Digraph (Fin n)`. -/
theorem dihedral_odd {n : ℕ} (hn : Odd n) :
    IsCompleteDirected (cayleyDigraph (Quandle.Dihedral n)) ∧
      Nonempty ((cayleyDigraph (Quandle.Dihedral n)).Iso (⊤ : Digraph (Fin n))) :=
  ⟨isCompleteDirected_cayleyDigraph_dihedral_of_odd hn,
    nonempty_iso_top_cayleyDigraph_dihedral_of_odd hn⟩

private lemma mod_two_eq_zero_iff_mod_eq {x y : ℕ} :
    (y + x) % 2 = 0 ↔ x % 2 = y % 2 := by
  omega

/-- For even `n : ℕ` with `0 < n`, there is a directed arc `a → c` in
`cayleyDigraph (Quandle.Dihedral n)` if and only if
`Even (Quandle.Dihedral.toZMod c + Quandle.Dihedral.toZMod a).val`. -/
theorem cayleyDigraph_dihedral_even_adj_iff {n : ℕ} (hn : Even n) (hn_pos : 0 < n)
    (a c : Quandle.Dihedral n) :
    (cayleyDigraph (Quandle.Dihedral n)).Adj a c ↔
      Even (Quandle.Dihedral.toZMod c + Quandle.Dihedral.toZMod a).val := by
  have : NeZero n := ⟨hn_pos.ne'⟩
  rw [cayleyDigraph_adj]
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn
  constructor
  · rintro ⟨b, hb⟩
    rw [dihedral_rightAct, Quandle.Dihedral.ext_iff, Quandle.Dihedral.toZMod_ofZMod] at hb
    have hsum : 2 * Quandle.Dihedral.toZMod b =
        Quandle.Dihedral.toZMod c + Quandle.Dihedral.toZMod a :=
      eq_add_of_sub_eq hb
    have hcast : (((2 * (Quandle.Dihedral.toZMod b).val : ℕ) : ZMod (2 * m)) : ZMod (2 * m)) =
        (((Quandle.Dihedral.toZMod c + Quandle.Dihedral.toZMod a).val : ℕ) : ZMod (2 * m)) := by
      rw [Nat.cast_mul, Nat.cast_two, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hsum]
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (ZMod.val_lt _)] at hcast
    rw [Nat.even_iff, ← hcast, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)]
    omega
  · rintro ⟨k, hk⟩
    refine ⟨Quandle.Dihedral.ofZMod (k : ZMod (2 * m)), ?_⟩
    rw [dihedral_rightAct]
    apply Quandle.Dihedral.ext
    rw [Quandle.Dihedral.toZMod_ofZMod, Quandle.Dihedral.toZMod_ofZMod]
    have hmul : 2 * (k : ZMod (2 * m)) =
        Quandle.Dihedral.toZMod c + Quandle.Dihedral.toZMod a := by
      calc 2 * (k : ZMod (2 * m)) = ((k + k : ℕ) : ZMod (2 * m)) := by push_cast; ring
        _ = ((Quandle.Dihedral.toZMod c + Quandle.Dihedral.toZMod a).val : ZMod (2 * m)) := by
          rw [hk]
        _ = Quandle.Dihedral.toZMod c + Quandle.Dihedral.toZMod a := ZMod.natCast_zmod_val _
    rw [hmul, add_sub_cancel_right]

/-- Parity remainder characterization of adjacency in `cayleyDigraph (Quandle.Dihedral n)` for
even `n > 0`. -/
theorem cayleyDigraph_dihedral_even_adj_iff_mod {n : ℕ} (hn : Even n) (hn_pos : 0 < n)
    (a c : Quandle.Dihedral n) :
    (cayleyDigraph (Quandle.Dihedral n)).Adj a c ↔
      (Quandle.Dihedral.toZMod a).val % 2 = (Quandle.Dihedral.toZMod c).val % 2 := by
  have : NeZero n := ⟨hn_pos.ne'⟩
  rw [cayleyDigraph_dihedral_even_adj_iff hn hn_pos, Nat.even_iff, ZMod.val_add]
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)]
  exact mod_two_eq_zero_iff_mod_eq

/-- Sum-modulo-2 characterization of adjacency in `cayleyDigraph (Quandle.Dihedral n)` for
even `n > 0`. -/
theorem cayleyDigraph_dihedral_even_adj_iff_add_mod {n : ℕ} (hn : Even n) (hn_pos : 0 < n)
    (a c : Quandle.Dihedral n) :
    (cayleyDigraph (Quandle.Dihedral n)).Adj a c ↔
      ((Quandle.Dihedral.toZMod a).val + (Quandle.Dihedral.toZMod c).val) % 2 = 0 := by
  rw [cayleyDigraph_dihedral_even_adj_iff_mod hn hn_pos]
  omega

private lemma mod_eq_of_reflTransGen_dihedral_even {n : ℕ} (hn : Even n) (hn_pos : 0 < n)
    {a c : Quandle.Dihedral n}
    (h : Relation.ReflTransGen (cayleyDigraph (Quandle.Dihedral n)).Adj a c) :
    (Quandle.Dihedral.toZMod a).val % 2 = (Quandle.Dihedral.toZMod c).val % 2 := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    exact ih.trans ((cayleyDigraph_dihedral_even_adj_iff_mod hn hn_pos _ _).mp hbc)

/-- For even `n > 0`, two vertices of `cayleyDigraph (Quandle.Dihedral n)` lie in the same
strongly connected component if and only if their `ZMod n` residues have the same parity. -/
theorem toSCC_cayleyDigraph_dihedral_even_eq_iff {n : ℕ} (hn : Even n) (hn_pos : 0 < n)
    {a c : Quandle.Dihedral n} :
    (cayleyDigraph (Quandle.Dihedral n)).toSCC a =
        (cayleyDigraph (Quandle.Dihedral n)).toSCC c ↔
      (Quandle.Dihedral.toZMod a).val % 2 = (Quandle.Dihedral.toZMod c).val % 2 := by
  rw [Digraph.toSCC_eq_iff]
  refine ⟨fun ⟨hac, _⟩ ↦ mod_eq_of_reflTransGen_dihedral_even hn hn_pos hac, fun h ↦ ?_⟩
  exact ⟨.single ((cayleyDigraph_dihedral_even_adj_iff_mod hn hn_pos a c).mpr h),
    .single ((cayleyDigraph_dihedral_even_adj_iff_mod hn hn_pos c a).mpr h.symm)⟩

/-- For even `n > 0`, two vertices of `cayleyDigraph (Quandle.Dihedral n)` lie in the same
weakly connected component if and only if their `ZMod n` residues have the same parity. -/
theorem toWCC_cayleyDigraph_dihedral_even_eq_iff {n : ℕ} (hn : Even n) (hn_pos : 0 < n)
    {a c : Quandle.Dihedral n} :
    (cayleyDigraph (Quandle.Dihedral n)).toWCC a =
        (cayleyDigraph (Quandle.Dihedral n)).toWCC c ↔
      (Quandle.Dihedral.toZMod a).val % 2 = (Quandle.Dihedral.toZMod c).val % 2 :=
  (isSymmetric_toWCC_eq_iff_toSCC_eq (isSymmetric_cayleyDigraph_dihedral n)).trans
    (toSCC_cayleyDigraph_dihedral_even_eq_iff hn hn_pos)

/-- Canonical bijection identifying the strongly connected components of
`cayleyDigraph (Quandle.Dihedral n)` with `Fin 2` for even `n > 0`. -/
def sccEquiv_cayleyDigraph_dihedral_even {n : ℕ} (hn : Even n) (hn_pos : 0 < n) :
    (cayleyDigraph (Quandle.Dihedral n)).SCC ≃ Fin 2 where
  toFun C := Quotient.liftOn C
    (fun a : Quandle.Dihedral n ↦
      ⟨(Quandle.Dihedral.toZMod a).val % 2, Nat.mod_lt _ (by decide)⟩)
    fun a b h ↦ Fin.ext <| toSCC_cayleyDigraph_dihedral_even_eq_iff hn hn_pos |>.mp
      (Digraph.toSCC_eq_iff.mpr
        ⟨Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.1,
         Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.2⟩)
  invFun i := (cayleyDigraph (Quandle.Dihedral n)).toSCC
    (Quandle.Dihedral.ofZMod (i.val : ZMod n))
  left_inv C := by
    obtain ⟨a, rfl⟩ := (cayleyDigraph (Quandle.Dihedral n)).toSCC_surjective C
    apply (toSCC_cayleyDigraph_dihedral_even_eq_iff hn hn_pos).mpr
    have h2 : 2 ≤ n := by
      obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn
      omega
    have hlt : (Quandle.Dihedral.toZMod a).val % 2 < n :=
      lt_of_lt_of_le (Nat.mod_lt _ (by decide)) h2
    change (Quandle.Dihedral.toZMod
        (Quandle.Dihedral.ofZMod (((Quandle.Dihedral.toZMod a).val % 2 : ℕ) : ZMod n))).val % 2 =
      (Quandle.Dihedral.toZMod a).val % 2
    rw [Quandle.Dihedral.toZMod_ofZMod, ZMod.val_natCast_of_lt hlt, Nat.mod_mod]
  right_inv i := by
    apply Fin.ext
    have h2 : 2 ≤ n := by
      obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn
      omega
    have hlt : i.val < n := lt_of_lt_of_le i.isLt h2
    change (Quandle.Dihedral.toZMod
        (Quandle.Dihedral.ofZMod (i.val : ZMod n))).val % 2 = i.val
    rw [Quandle.Dihedral.toZMod_ofZMod, ZMod.val_natCast_of_lt hlt]
    exact Nat.mod_eq_of_lt i.isLt

/-- Evaluation of `sccEquiv_cayleyDigraph_dihedral_even` on `toSCC a`. -/
@[simp, grind =] theorem sccEquiv_cayleyDigraph_dihedral_even_toSCC {n : ℕ}
    (hn : Even n) (hn_pos : 0 < n) (a : Quandle.Dihedral n) :
    sccEquiv_cayleyDigraph_dihedral_even hn hn_pos
        ((cayleyDigraph (Quandle.Dihedral n)).toSCC a) =
      ⟨(Quandle.Dihedral.toZMod a).val % 2, Nat.mod_lt _ (by decide)⟩ := rfl

/-- Evaluation of `(sccEquiv_cayleyDigraph_dihedral_even hn hn_pos).symm` on `i : Fin 2`. -/
@[simp, grind =] theorem sccEquiv_cayleyDigraph_dihedral_even_symm {n : ℕ}
    (hn : Even n) (hn_pos : 0 < n) (i : Fin 2) :
    (sccEquiv_cayleyDigraph_dihedral_even hn hn_pos).symm i =
      (cayleyDigraph (Quandle.Dihedral n)).toSCC (Quandle.Dihedral.ofZMod (i.val : ZMod n)) :=
  rfl

/-- Canonical bijection identifying the weakly connected components of
`cayleyDigraph (Quandle.Dihedral n)` with `Fin 2` for even `n > 0`. -/
def wccEquiv_cayleyDigraph_dihedral_even {n : ℕ} (hn : Even n) (hn_pos : 0 < n) :
    (cayleyDigraph (Quandle.Dihedral n)).WCC ≃ Fin 2 :=
  (sccEquivWCCOfIsSymmetric (isSymmetric_cayleyDigraph_dihedral n)).symm.trans
    (sccEquiv_cayleyDigraph_dihedral_even hn hn_pos)

/-- Evaluation of `wccEquiv_cayleyDigraph_dihedral_even` on `toWCC a`. -/
@[simp, grind =] theorem wccEquiv_cayleyDigraph_dihedral_even_toWCC {n : ℕ}
    (hn : Even n) (hn_pos : 0 < n) (a : Quandle.Dihedral n) :
    wccEquiv_cayleyDigraph_dihedral_even hn hn_pos
        ((cayleyDigraph (Quandle.Dihedral n)).toWCC a) =
      ⟨(Quandle.Dihedral.toZMod a).val % 2, Nat.mod_lt _ (by decide)⟩ := by
  simp only [wccEquiv_cayleyDigraph_dihedral_even, Equiv.trans_apply,
    sccEquivWCCOfIsSymmetric_symm_toWCC, sccEquiv_cayleyDigraph_dihedral_even_toSCC]

/-- Evaluation of `(wccEquiv_cayleyDigraph_dihedral_even hn hn_pos).symm` on `i : Fin 2`. -/
@[simp, grind =] theorem wccEquiv_cayleyDigraph_dihedral_even_symm {n : ℕ}
    (hn : Even n) (hn_pos : 0 < n) (i : Fin 2) :
    (wccEquiv_cayleyDigraph_dihedral_even hn hn_pos).symm i =
      (cayleyDigraph (Quandle.Dihedral n)).toWCC (Quandle.Dihedral.ofZMod (i.val : ZMod n)) := by
  simp only [wccEquiv_cayleyDigraph_dihedral_even, Equiv.symm_trans_apply, Equiv.symm_symm,
    sccEquiv_cayleyDigraph_dihedral_even_symm, sccEquivWCCOfIsSymmetric_toSCC]

/-- For even `n > 0`, `cayleyDigraph (Quandle.Dihedral n)` has exactly `2` strongly connected
components. -/
theorem card_scc_cayleyDigraph_dihedral_even {n : ℕ} (hn : Even n) (hn_pos : 0 < n) :
    Nat.card (cayleyDigraph (Quandle.Dihedral n)).SCC = 2 := by
  rw [Nat.card_congr (sccEquiv_cayleyDigraph_dihedral_even hn hn_pos),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For even `n > 0`, `cayleyDigraph (Quandle.Dihedral n)` has exactly `2` weakly connected
components. -/
theorem card_wcc_cayleyDigraph_dihedral_even {n : ℕ} (hn : Even n) (hn_pos : 0 < n) :
    Nat.card (cayleyDigraph (Quandle.Dihedral n)).WCC = 2 := by
  rw [Nat.card_congr (wccEquiv_cayleyDigraph_dihedral_even hn hn_pos),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For even `n > 0`, every strongly connected component of `cayleyDigraph (Quandle.Dihedral n)`
is reflexively complete on its carrier. -/
theorem isReflexiveCompleteOn_scc_cayleyDigraph_dihedral_even {n : ℕ}
    (hn : Even n) (hn_pos : 0 < n) (C : (cayleyDigraph (Quandle.Dihedral n)).SCC) :
    (cayleyDigraph (Quandle.Dihedral n)).IsReflexiveCompleteOn C.carrier := by
  rw [Digraph.isReflexiveCompleteOn_iff]
  intro u hu v hv
  rw [Digraph.SCC.mem_carrier] at hu hv
  exact (cayleyDigraph_dihedral_even_adj_iff_mod hn hn_pos u v).mpr
    ((toSCC_cayleyDigraph_dihedral_even_eq_iff hn hn_pos).mp (hu.trans hv.symm))

/-- For even `n > 0`, every strongly connected component of `cayleyDigraph (Quandle.Dihedral n)`
induces a complete directed subgraph. -/
theorem isCompleteDirected_induce_scc_cayleyDigraph_dihedral_even {n : ℕ}
    (hn : Even n) (hn_pos : 0 < n) (C : (cayleyDigraph (Quandle.Dihedral n)).SCC) :
    IsCompleteDirected ((cayleyDigraph (Quandle.Dihedral n)).induce C.carrier) :=
  isCompleteDirected_induce_iff.mpr
    (isReflexiveCompleteOn_scc_cayleyDigraph_dihedral_even hn hn_pos C)

/-- For even `n > 0`, every weakly connected component of `cayleyDigraph (Quandle.Dihedral n)`
induces a complete directed subgraph. -/
theorem isCompleteDirected_induce_wcc_cayleyDigraph_dihedral_even {n : ℕ}
    (hn : Even n) (hn_pos : 0 < n) (W : (cayleyDigraph (Quandle.Dihedral n)).WCC) :
    IsCompleteDirected ((cayleyDigraph (Quandle.Dihedral n)).induce W.carrier) := by
  obtain ⟨a, rfl⟩ := (cayleyDigraph (Quandle.Dihedral n)).toWCC_surjective W
  rw [isSymmetric_carrier_toWCC_eq (isSymmetric_cayleyDigraph_dihedral n)]
  exact isCompleteDirected_induce_scc_cayleyDigraph_dihedral_even hn hn_pos _

/-- For even `n > 0`, an element `a : Quandle.Dihedral n` belongs to the strongly connected
component `C` if and only if `(toZMod a).val % 2` equals the parity index
`sccEquiv_cayleyDigraph_dihedral_even hn hn_pos C`. -/
theorem mem_carrier_scc_dihedral_even_iff {n : ℕ} (hn : Even n) (hn_pos : 0 < n)
    (C : (cayleyDigraph (Quandle.Dihedral n)).SCC) (a : Quandle.Dihedral n) :
    a ∈ C.carrier ↔
      (Quandle.Dihedral.toZMod a).val % 2 =
        (sccEquiv_cayleyDigraph_dihedral_even hn hn_pos C).val := by
  obtain ⟨x, rfl⟩ := (cayleyDigraph (Quandle.Dihedral n)).toSCC_surjective C
  rw [Digraph.SCC.mem_carrier, toSCC_cayleyDigraph_dihedral_even_eq_iff hn hn_pos,
    sccEquiv_cayleyDigraph_dihedral_even_toSCC]

/-- Canonical bijection between the carrier of any strongly connected component `C` of
`cayleyDigraph (Quandle.Dihedral n)` (for even `n > 0`) and `Fin (n / 2)`. -/
def sccCarrierEquivFin_cayleyDigraph_dihedral_even {n : ℕ}
    (hn : Even n) (hn_pos : 0 < n) (C : (cayleyDigraph (Quandle.Dihedral n)).SCC) :
    C.carrier ≃ Fin (n / 2) where
  toFun x :=
    ⟨(Quandle.Dihedral.toZMod x.1).val / 2, by
      have : NeZero n := ⟨hn_pos.ne'⟩
      have hxlt : (Quandle.Dihedral.toZMod x.1).val < n := ZMod.val_lt _
      have h2m : 2 * (n / 2) = n := Nat.mul_div_cancel' (even_iff_two_dvd.mp hn)
      omega⟩
  invFun j :=
    ⟨Quandle.Dihedral.ofZMod
        ((2 * j.val + (sccEquiv_cayleyDigraph_dihedral_even hn hn_pos C).val : ℕ) : ZMod n), by
      have h2m : 2 * (n / 2) = n := Nat.mul_div_cancel' (even_iff_two_dvd.mp hn)
      have hj := j.isLt
      have hi := (sccEquiv_cayleyDigraph_dihedral_even hn hn_pos C).isLt
      have hlt : 2 * j.val + (sccEquiv_cayleyDigraph_dihedral_even hn hn_pos C).val < n := by
        omega
      rw [mem_carrier_scc_dihedral_even_iff hn hn_pos C, Quandle.Dihedral.toZMod_ofZMod,
        ZMod.val_natCast_of_lt hlt]
      omega⟩
  left_inv x := by
    apply Subtype.ext
    apply Quandle.Dihedral.ext
    have : NeZero n := ⟨hn_pos.ne'⟩
    have hx := (mem_carrier_scc_dihedral_even_iff hn hn_pos C x.1).mp x.2
    have hnat : 2 * ((Quandle.Dihedral.toZMod x.1).val / 2) +
        (sccEquiv_cayleyDigraph_dihedral_even hn hn_pos C).val =
        (Quandle.Dihedral.toZMod x.1).val := by omega
    rw [Quandle.Dihedral.toZMod_ofZMod, hnat, ZMod.natCast_zmod_val]
  right_inv j := by
    apply Fin.ext
    have h2m : 2 * (n / 2) = n := Nat.mul_div_cancel' (even_iff_two_dvd.mp hn)
    have hj := j.isLt
    have hi := (sccEquiv_cayleyDigraph_dihedral_even hn hn_pos C).isLt
    have hlt : 2 * j.val + (sccEquiv_cayleyDigraph_dihedral_even hn hn_pos C).val < n := by
      omega
    change (Quandle.Dihedral.toZMod (Quandle.Dihedral.ofZMod
        ((2 * j.val +
          (sccEquiv_cayleyDigraph_dihedral_even hn hn_pos C).val : ℕ) : ZMod n))).val / 2 =
      j.val
    rw [Quandle.Dihedral.toZMod_ofZMod, ZMod.val_natCast_of_lt hlt]
    omega

/-- Forward evaluation of `sccCarrierEquivFin_cayleyDigraph_dihedral_even`. -/
@[simp] theorem sccCarrierEquivFin_cayleyDigraph_dihedral_even_apply {n : ℕ}
    (hn : Even n) (hn_pos : 0 < n) (C : (cayleyDigraph (Quandle.Dihedral n)).SCC)
    (x : C.carrier) :
    (sccCarrierEquivFin_cayleyDigraph_dihedral_even hn hn_pos C x).val =
      (Quandle.Dihedral.toZMod x.1).val / 2 := rfl

/-- Inverse evaluation of `sccCarrierEquivFin_cayleyDigraph_dihedral_even`. -/
@[simp] theorem sccCarrierEquivFin_cayleyDigraph_dihedral_even_symm_apply {n : ℕ}
    (hn : Even n) (hn_pos : 0 < n) (C : (cayleyDigraph (Quandle.Dihedral n)).SCC)
    (j : Fin (n / 2)) :
    ((sccCarrierEquivFin_cayleyDigraph_dihedral_even hn hn_pos C).symm j : Quandle.Dihedral n) =
      Quandle.Dihedral.ofZMod
        ((2 * j.val + (sccEquiv_cayleyDigraph_dihedral_even hn hn_pos C).val : ℕ) : ZMod n) :=
  rfl

/-- For even `n > 0`, explicit digraph isomorphism from the subdigraph induced on any strongly
connected component of `cayleyDigraph (Quandle.Dihedral n)` to `⊤ : Digraph (Fin (n / 2))`. -/
def isoTop_induce_scc_cayleyDigraph_dihedral_even {n : ℕ}
    (hn : Even n) (hn_pos : 0 < n) (C : (cayleyDigraph (Quandle.Dihedral n)).SCC) :
    ((cayleyDigraph (Quandle.Dihedral n)).induce C.carrier).Iso (⊤ : Digraph (Fin (n / 2))) where
  toEquiv := sccCarrierEquivFin_cayleyDigraph_dihedral_even hn hn_pos C
  map_rel_iff' {u v} := by
    have htop : (cayleyDigraph (Quandle.Dihedral n)).induce C.carrier = ⊤ :=
      isCompleteDirected_iff.mp
        (isCompleteDirected_induce_scc_cayleyDigraph_dihedral_even hn hn_pos C)
    simp [htop]

/-- Forward evaluation of `isoTop_induce_scc_cayleyDigraph_dihedral_even`. -/
@[simp] theorem isoTop_induce_scc_cayleyDigraph_dihedral_even_apply {n : ℕ}
    (hn : Even n) (hn_pos : 0 < n) (C : (cayleyDigraph (Quandle.Dihedral n)).SCC)
    (x : C.carrier) :
    isoTop_induce_scc_cayleyDigraph_dihedral_even hn hn_pos C x =
      sccCarrierEquivFin_cayleyDigraph_dihedral_even hn hn_pos C x := rfl

/-- Inverse evaluation of `isoTop_induce_scc_cayleyDigraph_dihedral_even`. -/
@[simp] theorem isoTop_induce_scc_cayleyDigraph_dihedral_even_symm_apply {n : ℕ}
    (hn : Even n) (hn_pos : 0 < n) (C : (cayleyDigraph (Quandle.Dihedral n)).SCC)
    (j : Fin (n / 2)) :
    ((isoTop_induce_scc_cayleyDigraph_dihedral_even hn hn_pos C).symm j :
        Quandle.Dihedral n) =
      Quandle.Dihedral.ofZMod
        ((2 * j.val + (sccEquiv_cayleyDigraph_dihedral_even hn hn_pos C).val : ℕ) : ZMod n) :=
  rfl

/-- For even `n > 0`, the subdigraph induced on every strongly connected component of
`cayleyDigraph (Quandle.Dihedral n)` is isomorphic to `⊤ : Digraph (Fin (n / 2))`. -/
theorem nonempty_iso_top_induce_scc_cayleyDigraph_dihedral_even {n : ℕ}
    (hn : Even n) (hn_pos : 0 < n) (C : (cayleyDigraph (Quandle.Dihedral n)).SCC) :
    Nonempty (((cayleyDigraph (Quandle.Dihedral n)).induce C.carrier).Iso
      (⊤ : Digraph (Fin (n / 2)))) :=
  ⟨isoTop_induce_scc_cayleyDigraph_dihedral_even hn hn_pos C⟩

/-- For even `n > 0`, the subdigraph induced on every weakly connected component of
`cayleyDigraph (Quandle.Dihedral n)` is isomorphic to `⊤ : Digraph (Fin (n / 2))`. -/
theorem nonempty_iso_top_induce_wcc_cayleyDigraph_dihedral_even {n : ℕ}
    (hn : Even n) (hn_pos : 0 < n) (W : (cayleyDigraph (Quandle.Dihedral n)).WCC) :
    Nonempty (((cayleyDigraph (Quandle.Dihedral n)).induce W.carrier).Iso
      (⊤ : Digraph (Fin (n / 2)))) := by
  obtain ⟨a, rfl⟩ := (cayleyDigraph (Quandle.Dihedral n)).toWCC_surjective W
  rw [isSymmetric_carrier_toWCC_eq (isSymmetric_cayleyDigraph_dihedral n)]
  exact nonempty_iso_top_induce_scc_cayleyDigraph_dihedral_even hn hn_pos _

/-- **Even-modulus dihedral Cayley graph**: for every positive even `n : ℕ`,
`cayleyDigraph (Quandle.Dihedral n)` has `2` strongly connected components, and every component
induces a complete directed subgraph isomorphic to `⊤ : Digraph (Fin (n / 2))`. -/
theorem dihedral_even {n : ℕ} (hn : Even n) (hn_pos : 0 < n) :
    Nat.card (cayleyDigraph (Quandle.Dihedral n)).SCC = 2 ∧
      ∀ C : (cayleyDigraph (Quandle.Dihedral n)).SCC,
        IsCompleteDirected ((cayleyDigraph (Quandle.Dihedral n)).induce C.carrier) ∧
          Nonempty (((cayleyDigraph (Quandle.Dihedral n)).induce C.carrier).Iso
            (⊤ : Digraph (Fin (n / 2)))) :=
  ⟨card_scc_cayleyDigraph_dihedral_even hn hn_pos, fun C ↦
    ⟨isCompleteDirected_induce_scc_cayleyDigraph_dihedral_even hn hn_pos C,
      nonempty_iso_top_induce_scc_cayleyDigraph_dihedral_even hn hn_pos C⟩⟩

/-- Complete arc characterization of `cayleyDigraph (Quandle.Dihedral 4)` (`R_4`): the directed
arcs are precisely the four self-loops together with the four non-loop arcs `0 → 2`, `2 → 0`,
`1 → 3`, and `3 → 1`. -/
theorem dihedral_four_adj_iff (a b : Quandle.Dihedral 4) :
    (cayleyDigraph (Quandle.Dihedral 4)).Adj a b ↔
      a = b ∨
        (a = .ofZMod 0 ∧ b = .ofZMod 2) ∨
        (a = .ofZMod 2 ∧ b = .ofZMod 0) ∨
        (a = .ofZMod 1 ∧ b = .ofZMod 3) ∨
        (a = .ofZMod 3 ∧ b = .ofZMod 1) := by
  have heven : Even 4 := ⟨2, rfl⟩
  have hpos : (0 : ℕ) < 4 := by decide
  rw [cayleyDigraph_dihedral_even_adj_iff_mod heven hpos]
  obtain ⟨x, rfl⟩ := (Quandle.Dihedral.equivZMod 4).symm.surjective a
  obtain ⟨y, rfl⟩ := (Quandle.Dihedral.equivZMod 4).symm.surjective b
  change (Quandle.Dihedral.toZMod (.ofZMod x)).val % 2 =
      (Quandle.Dihedral.toZMod (.ofZMod y)).val % 2 ↔ _
  simp only [Quandle.Dihedral.toZMod_ofZMod, Quandle.Dihedral.ext_iff]
  fin_cases x <;> fin_cases y <;> decide

/-- Sanity check on `Quandle.Dihedral 4` (`R_4`): the Cayley digraph is symmetric, has `2`
strongly connected components each inducing `⊤ : Digraph (Fin 2)`, contains the arc `0 → 2`,
and lacks the arc `0 → 1`. -/
theorem dihedral_four_cayleyDigraph :
    (cayleyDigraph (Quandle.Dihedral 4)).IsSymmetric ∧
      Nat.card (cayleyDigraph (Quandle.Dihedral 4)).SCC = 2 ∧
      (cayleyDigraph (Quandle.Dihedral 4)).Adj
        (Quandle.Dihedral.ofZMod 0) (Quandle.Dihedral.ofZMod 2) ∧
      ¬ (cayleyDigraph (Quandle.Dihedral 4)).Adj
        (Quandle.Dihedral.ofZMod 0) (Quandle.Dihedral.ofZMod 1) ∧
      ∀ C : (cayleyDigraph (Quandle.Dihedral 4)).SCC,
        IsCompleteDirected ((cayleyDigraph (Quandle.Dihedral 4)).induce C.carrier) ∧
          Nonempty (((cayleyDigraph (Quandle.Dihedral 4)).induce C.carrier).Iso
            (⊤ : Digraph (Fin 2))) := by
  have heven : Even 4 := ⟨2, rfl⟩
  have hpos : (0 : ℕ) < 4 := by decide
  obtain ⟨hcard, hcomp⟩ := dihedral_even heven hpos
  refine ⟨isSymmetric_cayleyDigraph_dihedral 4, hcard, ?_, ?_, hcomp⟩
  · rw [dihedral_four_adj_iff]
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rw [cayleyDigraph_dihedral_even_adj_iff heven hpos, Quandle.Dihedral.toZMod_ofZMod,
      Quandle.Dihedral.toZMod_ofZMod]
    decide

/-- Sanity check on `Quandle.Dihedral 3` (`R_3`): the Cayley digraph is symmetric, complete,
and isomorphic to `⊤ : Digraph (Fin 3)`. -/
theorem dihedral_three_cayleyDigraph :
    (cayleyDigraph (Quandle.Dihedral 3)).IsSymmetric ∧
      IsCompleteDirected (cayleyDigraph (Quandle.Dihedral 3)) ∧
      Nonempty ((cayleyDigraph (Quandle.Dihedral 3)).Iso (⊤ : Digraph (Fin 3))) :=
  have hodd : Odd 3 := ⟨1, rfl⟩
  ⟨isSymmetric_cayleyDigraph_dihedral 3, dihedral_odd hodd⟩

end Dihedral

end Papers.arxiv_2604_17011
