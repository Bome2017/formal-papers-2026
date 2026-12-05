module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna B. Romanowska, Jonathan D. H. Smith,
   Anna Zamojska-Dzienio, "On the intrinsic geometry of polyhedra: Convex polygon coordinates",
   arXiv:2603.08757, https://arxiv.org/abs/2603.08757v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08757.ChordalDecompositions
public import Papers.arxiv_2603_08757.CoordinateSystems
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Ring

/-!
# Dihedral Group Action, Chordal Orbits, and Hexagon Decompositions

Right action of `DihedralGroup n` on polygon vertices, cycle graphs, and non-crossing chordal
decompositions from Sections 4.1.2, 4.1.5--4.1.6, and 5 of Romanowska, Smith, and Zamojska-Dzienio
(`arXiv:2603.08757v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_08757.finOneBasedZMod`, `Papers.arxiv_2603_08757.dihedralZModPerm`,
  `Papers.arxiv_2603_08757.dihedralVertPerm`, `Papers.arxiv_2603_08757.dihedralActVert`,
  `Papers.arxiv_2603_08757.cycleGraphDihedralIso`,
  `Papers.arxiv_2603_08757.ChordalDecomposition.act`,
  `Papers.arxiv_2603_08757.ChordalDecomposition.chordGraphActIso`,
  `Papers.arxiv_2603_08757.ChordalDecomposition.chordalDegreeSeq_act`,
  `Papers.arxiv_2603_08757.ChordalDecomposition.dihedralOrbit`,
  `Papers.arxiv_2603_08757.ChordalDecomposition.chordIndicator`.
* `Papers.arxiv_2603_08757.pos_chordalDegreeSeq_of_lt_six`,
  `Papers.arxiv_2603_08757.quadDecompDiag02`, `Papers.arxiv_2603_08757.hexDecompFan`,
  `Papers.arxiv_2603_08757.hexDecompZigzag`, `Papers.arxiv_2603_08757.hexDecompCentral`,
  `Papers.arxiv_2603_08757.univ_chordalDecomposition_six`.

## Source correspondence

* `arXiv:2603.08757v1` (`BACPCem_4.tex`, §§4.1.2, 4.1.5--4.1.6 & 5):
  - `\label{SSS:SkGrChrd}`: `finOneBasedZMod`, `dihedralZModPerm`, `dihedralVertPerm`,
    `dihedralActVert`, `card_dihedralGroup_eq_two_mul`, `cycleGraphDihedralIso`,
    `ChordalDecomposition.act`, `ChordalDecomposition.chordGraphActIso`,
    `ChordalDecomposition.chordalDegreeSeq_act`.
  - `\label{F:HexDcomp}`, `\label{T:vertchrd}`: `chordalDegreeSeq_three`, `chordalDegreeSeq_four`,
    `chordalDegreeSeq_five`, `pos_chordalDegreeSeq_of_lt_six`, `hexDecompFan`, `hexDecompZigzag`,
    `hexDecompCentral`, `univ_chordalDecomposition_six`.
  - `\label{SSS:VerChTab}`, `\label{E:ChDunits}`:
    `ChordalDecomposition.chordIndicator`, `ChordalDecomposition.chordalDegreeSeq_eq_indicator`,
    `charUnit_dualMul_triple`, `chords_hexDecompZigzag_act_r_one`,
    `chords_hexDecompZigzag_act_sr_zero`.
  - `\label{X:ChordFun}`,
    `\label{E:averaged}`: `quadDecompDiag02`, `quadDecompDiag13`,
    `card_stabilizer_quadDecompDiag02`, `card_transporter_quadDecompDiag02`,
    `hexDecompCentralAlt`, `hexDecompCentral_act_cases`, `card_stabilizer_hexDecompCentral`,
    `card_transporter_hexDecompCentral`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_08757

open Finset SimpleGraph

/-! ### 1-Based Combinatorial Residue and Right Dihedral Action on Vertices -/

/-- Bijection between 0-based vertex indices `Fin n` and 1-based residues `ZMod n` mapping `i` to
`(i.val : ZMod n) + 1`, so `0 ↦ 1, 1 ↦ 2, ..., n - 2 ↦ n - 1, n - 1 ↦ 0`. -/
def finOneBasedZMod {n : ℕ} [NeZero n] : Fin n ≃ ZMod n :=
  (ZMod.finEquiv n).toEquiv.trans (Equiv.addRight 1)

@[simp, grind =] theorem finOneBasedZMod_apply {n : ℕ} [NeZero n] (i : Fin n) :
    finOneBasedZMod i = (i.val : ZMod n) + 1 := by
  rcases n with _ | m
  · exact (NeZero.ne 0 rfl).elim
  · have hval : (ZMod.finEquiv (m + 1) i).val = i.val := rfl
    change ZMod.finEquiv (m + 1) i + 1 = (i.val : ZMod (m + 1)) + 1
    rw [← hval, ZMod.natCast_zmod_val]

private lemma finOneBasedZMod_sub {m : ℕ} (u v : Fin (m + 2)) :
    finOneBasedZMod u - finOneBasedZMod v = ZMod.finEquiv (m + 2) (u - v) := by
  change (ZMod.finEquiv (m + 2) u + 1) - (ZMod.finEquiv (m + 2) v + 1) =
    ZMod.finEquiv (m + 2) (u - v)
  rw [map_sub]; ring

private lemma finOneBasedZMod_finRotate {n : ℕ} [NeZero n] (v : Fin n) :
    finOneBasedZMod (finRotate n v) = finOneBasedZMod v + 1 := by
  rcases n with _ | m
  · exact (NeZero.ne 0 rfl).elim
  · rw [finOneBasedZMod_apply, finOneBasedZMod_apply, coe_finRotate]; split_ifs with hv
    · rw [hv, Fin.val_last, Nat.cast_zero, zero_add]
      have h0 := ZMod.natCast_self (m + 1); rw [Nat.cast_add, Nat.cast_one] at h0; rw [h0, zero_add]
    · rw [Nat.cast_add, Nat.cast_one]

/-- Permutation of `ZMod n` associated with `g : DihedralGroup n` (`r k` adds `k`, `sr k` maps
`z ↦ k - z`). -/
def dihedralZModPerm {n : ℕ} : DihedralGroup n → Equiv.Perm (ZMod n)
  | DihedralGroup.r k => Equiv.addRight k
  | DihedralGroup.sr k => Equiv.subLeft k
@[simp, grind =] theorem dihedralZModPerm_r {n : ℕ} (k z : ZMod n) :
    dihedralZModPerm (DihedralGroup.r k) z = z + k := by rfl
@[simp, grind =] theorem dihedralZModPerm_sr {n : ℕ} (k z : ZMod n) :
    dihedralZModPerm (DihedralGroup.sr k) z = k - z := by rfl

/-- The identity of `DihedralGroup n` acts trivially on `ZMod n`. -/
@[simp] theorem dihedralZModPerm_one {n : ℕ} : dihedralZModPerm (1 : DihedralGroup n) = 1 :=
  Equiv.ext fun z ↦ by rw [DihedralGroup.one_def, dihedralZModPerm_r, add_zero]; rfl

/-- Right-action composition law for `dihedralZModPerm`: `g₁ * g₂` acts as `g₁` then `g₂`. -/
theorem dihedralZModPerm_mul {n : ℕ} (g₁ g₂ : DihedralGroup n) :
    dihedralZModPerm (g₁ * g₂) = (dihedralZModPerm g₁).trans (dihedralZModPerm g₂) := by
  rcases g₁ with i | i <;> rcases g₂ with j | j <;> refine Equiv.ext fun z ↦ ?_ <;> simp <;> ring

/-- Vertex permutation of `Fin n` induced by `g : DihedralGroup n` via `finOneBasedZMod`. -/
def dihedralVertPerm {n : ℕ} [NeZero n] (g : DihedralGroup n) : Equiv.Perm (Fin n) :=
  finOneBasedZMod.trans ((dihedralZModPerm g).trans finOneBasedZMod.symm)

/-- Semiconjugacy of `dihedralVertPerm` with `dihedralZModPerm` under `finOneBasedZMod`. -/
theorem finOneBasedZMod_dihedralVertPerm {n : ℕ} [NeZero n] (g : DihedralGroup n) (v : Fin n) :
    finOneBasedZMod (dihedralVertPerm g v) = dihedralZModPerm g (finOneBasedZMod v) :=
  finOneBasedZMod.apply_symm_apply _

private lemma dihedralVertPerm_one {n : ℕ} [NeZero n] :
    dihedralVertPerm (1 : DihedralGroup n) = 1 :=
  Equiv.ext fun v ↦ finOneBasedZMod.injective <| by
    rw [finOneBasedZMod_dihedralVertPerm, dihedralZModPerm_one]; rfl

private lemma dihedralVertPerm_mul {n : ℕ} [NeZero n] (g₁ g₂ : DihedralGroup n) :
    dihedralVertPerm (g₁ * g₂) = (dihedralVertPerm g₁).trans (dihedralVertPerm g₂) :=
  Equiv.ext fun v ↦ finOneBasedZMod.injective <| by
    rw [finOneBasedZMod_dihedralVertPerm, dihedralZModPerm_mul, Equiv.trans_apply,
      Equiv.trans_apply, finOneBasedZMod_dihedralVertPerm, finOneBasedZMod_dihedralVertPerm]

private lemma dihedralVertPerm_r_one {n : ℕ} [NeZero n] :
    dihedralVertPerm (DihedralGroup.r 1) = finRotate n :=
  Equiv.ext fun v ↦ finOneBasedZMod.injective <| by
    rw [finOneBasedZMod_dihedralVertPerm, dihedralZModPerm_r, finOneBasedZMod_finRotate]

/-- Right action of `DihedralGroup n` on `Fin n` via `dihedralVertPerm`. -/
def dihedralActVert {n : ℕ} [NeZero n] (v : Fin n) (g : DihedralGroup n) : Fin n :=
  dihedralVertPerm g v

/-- Definitional unfolding of `dihedralActVert`. -/
theorem dihedralActVert_def {n : ℕ} [NeZero n] (v : Fin n) (g : DihedralGroup n) :
    dihedralActVert v g = dihedralVertPerm g v := by rfl

/-- Right identity law for `dihedralActVert`. -/
@[simp] theorem dihedralActVert_one {n : ℕ} [NeZero n] (v : Fin n) : dihedralActVert v 1 = v := by
  rw [dihedralActVert_def, dihedralVertPerm_one]; rfl

/-- Right-action associativity law for `dihedralActVert`. -/
theorem dihedralActVert_mul {n : ℕ} [NeZero n] (v : Fin n) (g₁ g₂ : DihedralGroup n) :
    dihedralActVert v (g₁ * g₂) = dihedralActVert (dihedralActVert v g₁) g₂ := by
  simp [dihedralActVert_def, dihedralVertPerm_mul]

/-- The rotation generator `DihedralGroup.r 1` acts on `Fin n` as `finRotate n`. -/
theorem dihedralActVert_r_one {n : ℕ} [NeZero n] (v : Fin n) :
    dihedralActVert v (DihedralGroup.r 1) = finRotate n v := by
  rw [dihedralActVert_def, dihedralVertPerm_r_one]

/-- The reflection generator `DihedralGroup.sr 0` negates 1-based vertex residues modulo `n`. -/
theorem finOneBasedZMod_dihedralActVert_sr_zero {n : ℕ} [NeZero n] (v : Fin n) :
    finOneBasedZMod (dihedralActVert v (DihedralGroup.sr 0)) = -finOneBasedZMod v := by
  rw [dihedralActVert_def, finOneBasedZMod_dihedralVertPerm, dihedralZModPerm_sr, zero_sub]

/-- Order of the finite dihedral group `DihedralGroup n` for nonzero `n`. -/
theorem card_dihedralGroup_eq_two_mul {n : ℕ} [NeZero n] : Fintype.card (DihedralGroup n) = 2 * n :=
  DihedralGroup.card

private lemma univ_dihedralGroup {n : ℕ} [NeZero n] :
    (Finset.univ : Finset (DihedralGroup n)) =
      (Finset.univ.image DihedralGroup.r) ∪ (Finset.univ.image DihedralGroup.sr) := by
  ext g; rcases g with k | k <;> simp

private lemma card_filter_dihedralGroup {n : ℕ} [NeZero n] (P : DihedralGroup n → Prop)
    [DecidablePred P] : (Finset.univ.filter P).card =
      (Finset.univ.filter fun k : ZMod n ↦ P (.r k)).card +
        (Finset.univ.filter fun k : ZMod n ↦ P (.sr k)).card := by
  have hdisj : Disjoint (Finset.univ.image (DihedralGroup.r (n := n)))
      (Finset.univ.image DihedralGroup.sr) := disjoint_left.mpr fun _ hr hsr ↦ by
    obtain ⟨_, _, rfl⟩ := mem_image.mp hr; obtain ⟨_, _, h⟩ := mem_image.mp hsr; cases h
  rw [univ_dihedralGroup, filter_union, card_union_of_disjoint (hdisj.mono (filter_subset _ _)
    (filter_subset _ _)), filter_image, filter_image,
    card_image_of_injective _ (fun _ _ h ↦ by injection h),
    card_image_of_injective _ (fun _ _ h ↦ by injection h)]

/-! ### Cycle-Graph Automorphisms and Right Action on Chordal Decompositions -/

private lemma cycleGraph_adj_dihedralVertPerm_iff {n : ℕ} [NeZero n] (g : DihedralGroup n)
    (u v : Fin n) :
    (cycleGraph n).Adj (dihedralVertPerm g u) (dihedralVertPerm g v) ↔ (cycleGraph n).Adj u v := by
  rcases n with _ | _ | m
  · exact (NeZero.ne 0 rfl).elim
  · simp [cycleGraph_one_adj]
  · have hsub (x y : Fin (m + 2)) : x - y = 1 ↔ finOneBasedZMod x - finOneBasedZMod y = 1 := by
      rw [finOneBasedZMod_sub]
      exact ⟨fun h ↦ by rw [h, map_one],
        fun h ↦ (ZMod.finEquiv (m + 2)).injective (by rwa [map_one])⟩
    rw [cycleGraph_adj, cycleGraph_adj, hsub, hsub, hsub, hsub,
      finOneBasedZMod_dihedralVertPerm, finOneBasedZMod_dihedralVertPerm]
    rcases g with k | k
    · simp only [dihedralZModPerm_r, add_sub_add_right_eq_sub]
    · simp only [dihedralZModPerm_sr, sub_sub_sub_cancel_left, or_comm]

/-- Graph automorphism of `SimpleGraph.cycleGraph n` induced by `g : DihedralGroup n`. -/
def cycleGraphDihedralIso {n : ℕ} [NeZero n] (g : DihedralGroup n) :
    cycleGraph n ≃g cycleGraph n := ⟨dihedralVertPerm g, cycleGraph_adj_dihedralVertPerm_iff g _ _⟩
@[simp, grind =] theorem cycleGraphDihedralIso_apply {n : ℕ} [NeZero n]
    (g : DihedralGroup n) (v : Fin n) : cycleGraphDihedralIso g v = dihedralVertPerm g v := by rfl

private lemma isPolygonChord_mk_iff_not_adj {n : ℕ} (a b : Fin n) :
    IsPolygonChord s(a, b) ↔ a ≠ b ∧ ¬ (cycleGraph n).Adj a b := by
  rw [isPolygonChord_iff, Sym2.mk_isDiag_iff, mem_edgeSet]

/-- Every dihedral vertex permutation preserves and reflects `IsPolygonChord`. -/
@[simp] theorem isPolygonChord_map_dihedral_iff {n : ℕ} [NeZero n] (g : DihedralGroup n)
    {e : Sym2 (Fin n)} : IsPolygonChord (e.map (dihedralVertPerm g)) ↔ IsPolygonChord e := by
  induction e using Sym2.ind with | _ a b =>
    rw [Sym2.map_mk, isPolygonChord_mk_iff_not_adj, isPolygonChord_mk_iff_not_adj,
      (dihedralVertPerm g).injective.ne_iff]
    exact and_congr_right' (not_congr (cycleGraphDihedralIso g).map_rel_iff)

private lemma val_dihedralVertPerm_sr_zero {n : ℕ} [NeZero n] (v : Fin n) :
    (dihedralVertPerm (DihedralGroup.sr 0) v).val =
      if v.val = n - 1 then n - 1 else n - 2 - v.val := by
  have hv := v.isLt
  let w : Fin n := ⟨if v.val = n - 1 then n - 1 else n - 2 - v.val, by split_ifs <;> omega⟩
  suffices dihedralVertPerm (DihedralGroup.sr 0) v = w by rw [this]
  apply finOneBasedZMod.injective
  rw [finOneBasedZMod_dihedralVertPerm, dihedralZModPerm_sr, zero_sub, eq_comm,
    eq_neg_iff_add_eq_zero, finOneBasedZMod_apply, finOneBasedZMod_apply]
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (w.val + 1) + (v.val + 1) = c * n := by
    dsimp only [w]; split_ifs <;> [exact ⟨2, by omega⟩; exact ⟨1, by omega⟩]
  calc ((w.val : ZMod n) + 1) + ((v.val : ZMod n) + 1)
      = (((w.val + 1) + (v.val + 1) : ℕ) : ZMod n) := by push_cast; ring
    _ = 0 := by rw [hc, Nat.cast_mul, ZMod.natCast_self, mul_zero]

private lemma chordsCross_of_val_lt {n : ℕ} {a b c d : Fin n}
    (h : a.val < b.val ∧ b.val < c.val ∧ c.val < d.val) : ChordsCross s(a, c) s(b, d) :=
  (chordsCross_mk_iff_of_lt (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))).mpr
    (Or.inl ⟨Fin.lt_def.mpr h.1, Fin.lt_def.mpr h.2.1, Fin.lt_def.mpr h.2.2⟩)

private lemma chordsCross_map_of_step {n : ℕ} (f : Fin n → Fin n)
    (step : ∀ {a b c d : Fin n}, a < b → b < c → c < d →
      ChordsCross (s(a, c).map f) (s(b, d).map f))
    {e₁ e₂ : Sym2 (Fin n)} (h : ChordsCross e₁ e₂) : ChordsCross (e₁.map f) (e₂.map f) := by
  induction e₁ using Sym2.ind with | _ a c => induction e₂ using Sym2.ind with | _ b d =>
    have hm (x y : Fin n) : s(min x y, max x y) = s(x, y) := by
      rcases le_total x y with hle | hle <;> simp [hle, Sym2.eq_swap]
    rw [← hm a c, ← hm b d]
    exact ((chordsCross_mk_iff a c b d).mp h).elim
      (fun ⟨h1, h2, h3⟩ ↦ step h1 h2 h3) (fun ⟨h1, h2, h3⟩ ↦ (step h1 h2 h3).symm)

private lemma chordsCross_map_finRotate {n : ℕ} [NeZero n] {e₁ e₂ : Sym2 (Fin n)}
    (h : ChordsCross e₁ e₂) : ChordsCross (e₁.map (finRotate n)) (e₂.map (finRotate n)) := by
  rcases n with _ | m
  · exact (NeZero.ne 0 rfl).elim
  · refine chordsCross_map_of_step (finRotate (m + 1)) (fun {a b c d} hab hbc hcd ↦ ?_) h
    have rot_lt {x : Fin (m + 1)} (hx : x.val < m) : (finRotate (m + 1) x).val = x.val + 1 :=
      coe_finRotate_of_ne_last fun he ↦ by rw [he, Fin.val_last] at hx; omega
    have : a.val < b.val := hab; have : b.val < c.val := hbc
    have : c.val < d.val := hcd; have := d.isLt
    have hra := rot_lt (by omega : a.val < m); have hrb := rot_lt (by omega : b.val < m)
    have hrc := rot_lt (by omega : c.val < m); rw [Sym2.map_mk, Sym2.map_mk]
    by_cases hdm : d.val = m
    · rw [(Fin.ext hdm : d = Fin.last m), finRotate_last, Sym2.eq_swap (a := finRotate (m + 1) b)]
      exact (chordsCross_of_val_lt (by rw [Fin.val_zero, hra, hrb, hrc]; omega)).symm
    · have hrd := rot_lt (by omega : d.val < m)
      exact chordsCross_of_val_lt (by rw [hra, hrb, hrc, hrd]; omega)

private lemma chordsCross_map_sr_zero {n : ℕ} [NeZero n] {e₁ e₂ : Sym2 (Fin n)}
    (h : ChordsCross e₁ e₂) :
    ChordsCross (e₁.map (dihedralVertPerm (.sr 0))) (e₂.map (dihedralVertPerm (.sr 0))) := by
  let σ := dihedralVertPerm (DihedralGroup.sr (0 : ZMod n))
  refine chordsCross_map_of_step σ (fun {a b c d} hab hbc hcd ↦ ?_) h
  have sr_lt {x : Fin n} (hx : x.val ≠ n - 1) : (σ x).val = n - 2 - x.val := by
    have hval := val_dihedralVertPerm_sr_zero x; split_ifs at hval with heq
    · exact (hx heq).elim
    · exact hval
  have : a.val < b.val := hab; have : b.val < c.val := hbc
  have : c.val < d.val := hcd; have := d.isLt
  have hsa := sr_lt (by omega : a.val ≠ n - 1); have hsb := sr_lt (by omega : b.val ≠ n - 1)
  have hsc := sr_lt (by omega : c.val ≠ n - 1)
  rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_swap (a := σ a)]
  by_cases hlast : d.val = n - 1
  · have hsd : (σ d).val = n - 1 := by
      have hval := val_dihedralVertPerm_sr_zero d; split_ifs at hval; exact hval
    exact chordsCross_of_val_lt (by rw [hsc, hsb, hsa, hsd]; omega)
  · have hsd := sr_lt hlast; rw [Sym2.eq_swap (a := σ b)]
    exact (chordsCross_of_val_lt (by rw [hsd, hsc, hsb, hsa]; omega)).symm

private lemma chordsCross_map_dihedral_imp {n : ℕ} [NeZero n] (g : DihedralGroup n)
    {e₁ e₂ : Sym2 (Fin n)} (h : ChordsCross e₁ e₂) :
    ChordsCross (e₁.map (dihedralVertPerm g)) (e₂.map (dihedralVertPerm g)) := by
  have map_trans (π₁ π₂ : Equiv.Perm (Fin n)) (x : Sym2 (Fin n)) :
      x.map (π₁.trans π₂) = (x.map π₁).map π₂ := by rw [Equiv.coe_trans, ← Sym2.map_map]
  have hrot_pow : ∀ (k : ℕ) {x₁ x₂ : Sym2 (Fin n)}, ChordsCross x₁ x₂ →
      ChordsCross (x₁.map (dihedralVertPerm ((DihedralGroup.r 1) ^ k)))
        (x₂.map (dihedralVertPerm ((DihedralGroup.r 1) ^ k))) := by
    intro k; induction k with
    | zero => intro _ _ hx; simpa [pow_zero, dihedralVertPerm_one] using hx
    | succ k ih =>
      intro _ _ hx
      rw [pow_succ, dihedralVertPerm_mul, dihedralVertPerm_r_one, map_trans, map_trans]
      exact chordsCross_map_finRotate (ih hx)
  have hr (c : ZMod n) {x₁ x₂ : Sym2 (Fin n)} (hx : ChordsCross x₁ x₂) :
      ChordsCross (x₁.map (dihedralVertPerm (.r c))) (x₂.map (dihedralVertPerm (.r c))) := by
    have hc : DihedralGroup.r c = (DihedralGroup.r 1 : DihedralGroup n) ^ c.val := by
      rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
    rw [hc]; exact hrot_pow c.val hx
  rcases g with c | c
  · exact hr c h
  · have hsr : DihedralGroup.sr c = DihedralGroup.sr 0 * DihedralGroup.r c := by
      rw [DihedralGroup.sr_mul_r, zero_add]
    rw [hsr, dihedralVertPerm_mul, map_trans, map_trans]; exact hr c (chordsCross_map_sr_zero h)

/-- Every dihedral vertex permutation preserves and reflects `ChordsCross`. -/
@[simp] theorem chordsCross_map_dihedral_iff {n : ℕ} [NeZero n] (g : DihedralGroup n)
    {e₁ e₂ : Sym2 (Fin n)} :
    ChordsCross (e₁.map (dihedralVertPerm g)) (e₂.map (dihedralVertPerm g)) ↔
      ChordsCross e₁ e₂ := by
  refine ⟨fun h ↦ ?_, chordsCross_map_dihedral_imp g⟩
  have hinv := chordsCross_map_dihedral_imp g⁻¹ h
  have hcomp (x : Sym2 (Fin n)) : (x.map (dihedralVertPerm g)).map (dihedralVertPerm g⁻¹) = x := by
    rw [Sym2.map_map, ← Equiv.coe_trans, ← dihedralVertPerm_mul, mul_inv_cancel,
      dihedralVertPerm_one]; simp
  rwa [hcomp, hcomp] at hinv

namespace ChordalDecomposition

/-- Right action of `DihedralGroup n` on `ChordalDecomposition n` via
`Sym2.map (dihedralVertPerm g)`. -/
def act {n : ℕ} [NeZero n] (δ : ChordalDecomposition n) (g : DihedralGroup n) :
    ChordalDecomposition n where
  chords := δ.chords.image (Sym2.map (dihedralVertPerm g))
  isChord e he := by
    obtain ⟨c, hc, rfl⟩ := mem_image.mp he
    exact (isPolygonChord_map_dihedral_iff g).mpr (δ.isChord c hc)
  pairwise_noncrossing e₁ he₁ e₂ he₂ := by
    obtain ⟨c₁, hc₁, rfl⟩ := mem_image.mp he₁; obtain ⟨c₂, hc₂, rfl⟩ := mem_image.mp he₂
    exact (chordsCross_map_dihedral_iff g).not.mpr (δ.pairwise_noncrossing c₁ hc₁ c₂ hc₂)
  card_chords := by
    rw [card_image_of_injective _ (Sym2.map.injective (dihedralVertPerm g).injective),
      δ.card_chords]
@[simp, grind =] theorem chords_act {n : ℕ} [NeZero n] (δ : ChordalDecomposition n)
    (g : DihedralGroup n) :
    (δ.act g).chords = δ.chords.image (Sym2.map (dihedralVertPerm g)) := by rfl

/-- Right identity law for `ChordalDecomposition.act`. -/
@[simp] theorem act_one {n : ℕ} [NeZero n] (δ : ChordalDecomposition n) : δ.act 1 = δ := by
  ext e; simp [dihedralVertPerm_one]

/-- Right-action associativity law for `ChordalDecomposition.act`. -/
theorem act_mul {n : ℕ} [NeZero n] (δ : ChordalDecomposition n) (g₁ g₂ : DihedralGroup n) :
    δ.act (g₁ * g₂) = (δ.act g₁).act g₂ := by
  apply ChordalDecomposition.ext
  rw [chords_act, chords_act, chords_act, image_image, dihedralVertPerm_mul]
  exact image_congr fun e _ ↦ by rw [Function.comp_apply, Equiv.coe_trans, ← Sym2.map_map]

/-- Graph isomorphism between `δ.chordGraph` and `(δ.act g).chordGraph` via `dihedralVertPerm g`. -/
def chordGraphActIso {n : ℕ} [NeZero n] (δ : ChordalDecomposition n) (g : DihedralGroup n) :
    δ.chordGraph ≃g (δ.act g).chordGraph where
  toEquiv := dihedralVertPerm g
  map_rel_iff' := by
    intro u v; rw [chordGraph_adj, chordGraph_adj, chords_act]
    change (s(u, v)).map (dihedralVertPerm g) ∈ δ.chords.image (Sym2.map (dihedralVertPerm g)) ↔ _
    exact (Sym2.map.injective (dihedralVertPerm g).injective).mem_finset_image
@[simp, grind =] theorem chordGraphActIso_apply {n : ℕ} [NeZero n] (δ : ChordalDecomposition n)
    (g : DihedralGroup n) (v : Fin n) : δ.chordGraphActIso g v = dihedralVertPerm g v := by rfl

/-- Dihedral invariance of the chordal degree sequence `chordalDegreeSeq`. -/
@[simp] theorem chordalDegreeSeq_act {n : ℕ} [NeZero n] (δ : ChordalDecomposition n)
    (g : DihedralGroup n) : (δ.act g).chordalDegreeSeq = δ.chordalDegreeSeq := by
  rw [chordalDegreeSeq_def, chordalDegreeSeq_def]
  conv_lhs =>
    rw [← congrArg Finset.val (Finset.map_univ_equiv (δ.chordGraphActIso g).toEquiv),
      Finset.map_val, Multiset.map_map]
  congr 1; funext v; exact (δ.chordGraphActIso g).degree_eq v

/-- The orbit finset of `δ` under the right action of `DihedralGroup n`. -/
def dihedralOrbit {n : ℕ} [NeZero n] (δ : ChordalDecomposition n) :
    Finset (ChordalDecomposition n) := Finset.univ.image fun g : DihedralGroup n ↦ δ.act g

/-- Definitional unfolding of `ChordalDecomposition.dihedralOrbit`. -/
theorem dihedralOrbit_def {n : ℕ} [NeZero n] (δ : ChordalDecomposition n) :
    δ.dihedralOrbit = Finset.univ.image fun g : DihedralGroup n ↦ δ.act g := by rfl

@[simp, grind =] theorem mem_dihedralOrbit_iff {n : ℕ} [NeZero n] {δ δ' : ChordalDecomposition n} :
    δ' ∈ δ.dihedralOrbit ↔ ∃ g : DihedralGroup n, δ.act g = δ' := by simp [dihedralOrbit]

private lemma chords_injective {n : ℕ} :
    Function.Injective (ChordalDecomposition.chords (n := n)) := fun _ _ ↦ ChordalDecomposition.ext

private lemma image_chords_dihedralOrbit {n : ℕ} [NeZero n] (δ : ChordalDecomposition n) :
    δ.dihedralOrbit.image ChordalDecomposition.chords =
      (Finset.univ.image fun k : ZMod n ↦ (δ.act (.r k)).chords) ∪
        (Finset.univ.image fun k : ZMod n ↦ (δ.act (.sr k)).chords) := by
  rw [dihedralOrbit_def, univ_dihedralGroup, image_union, image_union,
    image_image, image_image, image_image, image_image]; rfl

private lemma chordalDegreeSeq_eq_of_mem_dihedralOrbit {n : ℕ} [NeZero n]
    {δ δ' : ChordalDecomposition n} (h : δ' ∈ δ.dihedralOrbit) :
    δ'.chordalDegreeSeq = δ.chordalDegreeSeq := by
  obtain ⟨g, rfl⟩ := mem_dihedralOrbit_iff.mp h; exact δ.chordalDegreeSeq_act g

/-! ### Boolean Indicator Encoding of Chordal Decompositions -/

/-- Unit-interval indicator function `Sym2 (Fin n) → unitInterval` of the chord set of `δ`. -/
noncomputable def chordIndicator {n : ℕ} (δ : ChordalDecomposition n) :
    Sym2 (Fin n) → unitInterval := charUnit (δ.chords : Set (Sym2 (Fin n)))

/-- Definitional unfolding of `ChordalDecomposition.chordIndicator`. -/
theorem chordIndicator_def {n : ℕ} (δ : ChordalDecomposition n) :
    δ.chordIndicator = charUnit (δ.chords : Set (Sym2 (Fin n))) := by rfl

@[simp, grind =] theorem chordIndicator_eq_one_iff {n : ℕ} (δ : ChordalDecomposition n)
    (e : Sym2 (Fin n)) : δ.chordIndicator e = 1 ↔ e ∈ δ.chords := by
  rw [chordIndicator_def]; by_cases he : e ∈ δ.chords <;> simp [he]
@[simp, grind =] theorem chordIndicator_eq_zero_iff {n : ℕ} (δ : ChordalDecomposition n)
    (e : Sym2 (Fin n)) : δ.chordIndicator e = 0 ↔ e ∉ δ.chords := by
  rw [chordIndicator_def]; by_cases he : e ∈ δ.chords <;> simp [he]

/-- The indicator function `δ.chordIndicator` uniquely determines `δ`. -/
theorem chordIndicator_injective {n : ℕ} :
    Function.Injective (chordIndicator (n := n)) := fun δ₁ δ₂ h ↦ by
  ext e; rw [← chordIndicator_eq_one_iff, ← chordIndicator_eq_one_iff, h]

/-- Recovery of `δ.chordalDegreeSeq` directly from the Boolean indicator `δ.chordIndicator`. -/
theorem chordalDegreeSeq_eq_indicator {n : ℕ} (δ : ChordalDecomposition n) :
    δ.chordalDegreeSeq = Finset.univ.val.map fun v : Fin n ↦
      (Finset.univ.filter fun w : Fin n ↦ δ.chordIndicator s(v, w) = 1).card := by
  rw [chordalDegreeSeq_def]; congr 1; funext v
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]; congr 1; ext w; simp

/-- Two decompositions with the same `chordIndicator` have the same `chordalDegreeSeq`. -/
theorem chordalDegreeSeq_eq_of_chordIndicator_eq {n : ℕ} {δ₁ δ₂ : ChordalDecomposition n}
    (h : δ₁.chordIndicator = δ₂.chordIndicator) :
    δ₁.chordalDegreeSeq = δ₂.chordalDegreeSeq := by rw [chordIndicator_injective h]

end ChordalDecomposition

/-- Iterated pointwise `unitInterval.dualMul` of three singleton indicator functions equals the
indicator function of `{c₁, c₂, c₃}`. -/
theorem charUnit_dualMul_triple {B : Type*} (c₁ c₂ c₃ : B) :
    (fun e ↦ unitInterval.dualMul (unitInterval.dualMul (charUnit {c₁} e) (charUnit {c₂} e))
      (charUnit {c₃} e)) = charUnit ({c₁, c₂, c₃} : Set B) := by
  funext e
  rw [congrFun (charUnit_dualMul ({c₁} : Set B) {c₂}) e,
    congrFun (charUnit_dualMul (({c₁} : Set B) ∪ {c₂}) {c₃}) e]
  simp only [Set.insert_eq, Set.union_assoc]

/-- Representation of `δ.chordIndicator` as an iterated pointwise `unitInterval.dualMul` when
`δ.chords = {c₁, c₂, c₃}`. -/
theorem ChordalDecomposition.chordIndicator_of_three_chords {n : ℕ} (δ : ChordalDecomposition n)
    {c₁ c₂ c₃ : Sym2 (Fin n)} (h : δ.chords = {c₁, c₂, c₃}) :
    δ.chordIndicator = fun e ↦
      unitInterval.dualMul (unitInterval.dualMul (charUnit {c₁} e) (charUnit {c₂} e))
        (charUnit {c₃} e) := by
  rw [ChordalDecomposition.chordIndicator_def, h, coe_insert, coe_insert, coe_singleton,
    ← charUnit_dualMul_triple]

/-! ### Small-Polygon Classifications and Chordal Degree Sequences (`2 < n < 6`) -/

private def candidateChordSets (n : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  ((Finset.univ.filter (IsPolygonChord (n := n))).powersetCard (n - 3)).filter
    fun C ↦ ∀ e₁ ∈ C, ∀ e₂ ∈ C, ¬ ChordsCross e₁ e₂

private lemma chords_mem_candidateChordSets {n : ℕ} (δ : ChordalDecomposition n) :
    δ.chords ∈ candidateChordSets n :=
  mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨fun e he ↦ mem_filter.mpr ⟨mem_univ e, δ.isChord e he⟩, δ.card_chords⟩,
    δ.pairwise_noncrossing⟩

private lemma chordalDegreeSeq_eq_filter_card {n : ℕ} (δ : ChordalDecomposition n) :
    δ.chordalDegreeSeq = Finset.univ.val.map fun v : Fin n ↦
      (Finset.univ.filter fun w : Fin n ↦ s(v, w) ∈ δ.chords).card := by
  rw [ChordalDecomposition.chordalDegreeSeq_eq_indicator]; congr 1; funext v; congr 1; ext w; simp

/-- Every triangle chordal decomposition (`n = 3`) has chordal degree sequence `{0, 0, 0}`. -/
theorem chordalDegreeSeq_three (δ : ChordalDecomposition 3) :
    δ.chordalDegreeSeq = {0, 0, 0} := by
  rw [chordalDegreeSeq_eq_filter_card, card_eq_zero.mp δ.card_chords]; decide

/-- Quadrilateral chordal decomposition formed by the diagonal `s(0, 2)` (1-based chord `13`). -/
def quadDecompDiag02 : ChordalDecomposition 4 := ⟨{s(0, 2)}, by decide, by decide, rfl⟩
@[simp, grind =] theorem chords_quadDecompDiag02 : quadDecompDiag02.chords = {s(0, 2)} := by rfl

/-- Quadrilateral chordal decomposition formed by the diagonal `s(1, 3)` (1-based chord `24`). -/
def quadDecompDiag13 : ChordalDecomposition 4 := ⟨{s(1, 3)}, by decide, by decide, rfl⟩
@[simp, grind =] theorem chords_quadDecompDiag13 : quadDecompDiag13.chords = {s(1, 3)} := by rfl

/-- Every quadrilateral chordal decomposition is either `quadDecompDiag02` or `quadDecompDiag13`. -/
theorem quadDecomp_cases (δ : ChordalDecomposition 4) :
    δ = quadDecompDiag02 ∨ δ = quadDecompDiag13 := by
  have hm := chords_mem_candidateChordSets δ
  rw [show candidateChordSets 4 = {{s(0, 2)}, {s(1, 3)}} by decide] at hm
  simpa [ChordalDecomposition.ext_iff] using hm

/-- A quadrilateral admits `2` chordal decompositions. -/
theorem card_chordalDecomposition_four : Fintype.card (ChordalDecomposition 4) = 2 := by
  have huniv : (Finset.univ : Finset (ChordalDecomposition 4)) =
      {quadDecompDiag02, quadDecompDiag13} := by ext δ; simp [quadDecomp_cases δ]
  rw [← Finset.card_univ, huniv, card_pair
    (by intro h; have hc := congrArg (·.chords) h; revert hc; decide)]

/-- Cyclic rotation `DihedralGroup.r 1` sends `quadDecompDiag02` to `quadDecompDiag13`. -/
theorem quadDecompDiag02_act_r_one :
    quadDecompDiag02.act (DihedralGroup.r 1) = quadDecompDiag13 :=
  ChordalDecomposition.ext (by decide)

/-- Explicit two-element `DihedralGroup 4` orbit of `quadDecompDiag02`. -/
theorem dihedralOrbit_quadDecompDiag02 :
    quadDecompDiag02.dihedralOrbit = {quadDecompDiag02, quadDecompDiag13} := by
  apply Finset.image_injective ChordalDecomposition.chords_injective
  rw [ChordalDecomposition.image_chords_dihedralOrbit, image_insert, image_singleton]; decide

/-- Orbit dichotomy of `quadDecompDiag02` under `DihedralGroup 4`. -/
theorem quadDecompDiag02_act_cases (g : DihedralGroup 4) :
    quadDecompDiag02.act g = quadDecompDiag02 ∨ quadDecompDiag02.act g = quadDecompDiag13 :=
  quadDecomp_cases (quadDecompDiag02.act g)

/-- Exactly `4` elements of `DihedralGroup 4` stabilize `quadDecompDiag02`. -/
theorem card_stabilizer_quadDecompDiag02 :
    (Finset.univ.filter fun g : DihedralGroup 4 ↦
      quadDecompDiag02.act g = quadDecompDiag02).card = 4 := by
  simp only [ChordalDecomposition.ext_iff, card_filter_dihedralGroup]; decide

/-- Exactly `4` elements of `DihedralGroup 4` carry `quadDecompDiag02` to `quadDecompDiag13`. -/
theorem card_transporter_quadDecompDiag02 :
    (Finset.univ.filter fun g : DihedralGroup 4 ↦
      quadDecompDiag02.act g = quadDecompDiag13).card = 4 := by
  simp only [ChordalDecomposition.ext_iff, card_filter_dihedralGroup]; decide

/-- Every quadrilateral chordal decomposition has chordal degree sequence `{0, 0, 1, 1}`. -/
theorem chordalDegreeSeq_four (δ : ChordalDecomposition 4) :
    δ.chordalDegreeSeq = {0, 0, 1, 1} := by
  rcases quadDecomp_cases δ with rfl | rfl <;> (rw [chordalDegreeSeq_eq_filter_card]; decide)

private def pentDecompFan : ChordalDecomposition 5 :=
  ⟨{s(0, 2), s(0, 3)}, by decide, by decide, rfl⟩

/-- Every pentagon chordal decomposition (`n = 5`) has chordal degree sequence `{0, 0, 1, 1, 2}`. -/
theorem chordalDegreeSeq_five (δ : ChordalDecomposition 5) :
    δ.chordalDegreeSeq = {0, 0, 1, 1, 2} := by
  have hsub : candidateChordSets 5 ⊆
      (Finset.univ.image fun k : ZMod 5 ↦ (pentDecompFan.act (.r k)).chords) ∪
        (Finset.univ.image fun k : ZMod 5 ↦ (pentDecompFan.act (.sr k)).chords) := by decide
  have horb : δ ∈ pentDecompFan.dihedralOrbit :=
    (ChordalDecomposition.chords_injective.mem_finset_image).mp
      (ChordalDecomposition.image_chords_dihedralOrbit pentDecompFan ▸
        hsub (chords_mem_candidateChordSets δ))
  rw [ChordalDecomposition.chordalDegreeSeq_eq_of_mem_dihedralOrbit horb,
    chordalDegreeSeq_eq_filter_card]; decide

/-- For `2 < n < 6`, the positive chordal degrees of any `δ : ChordalDecomposition n` equal
`1^(n - 3) (n - 3)` (`0` when `n = 3`, `{1, 1}` when `n = 4`, and `{1, 1, 2}` when `n = 5`). -/
theorem pos_chordalDegreeSeq_of_lt_six {n : ℕ} (hn2 : 2 < n) (hn6 : n < 6)
    (δ : ChordalDecomposition n) :
    δ.chordalDegreeSeq.filter (0 < ·) =
      Multiset.replicate (n - 3) 1 + (if n = 3 then 0 else {n - 3}) := by
  rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5) with rfl | rfl | rfl
  · rw [chordalDegreeSeq_three]; decide
  · rw [chordalDegreeSeq_four]; decide
  · rw [chordalDegreeSeq_five]; decide

/-! ### Hexagon Decompositions, Dihedral Orbits, and Remark 4.10(c) -/

/-- Fan hexagon chordal decomposition `{s(0, 2), s(0, 3), s(0, 4)}` (`13, 14, 15`, CDS `1^3 3`). -/
def hexDecompFan : ChordalDecomposition 6 :=
  ⟨{s(0, 2), s(0, 3), s(0, 4)}, by decide, by decide, rfl⟩
@[simp, grind =] theorem chords_hexDecompFan :
    hexDecompFan.chords = {s(0, 2), s(0, 3), s(0, 4)} := by rfl

/-- Zigzag hexagon chordal decomposition `{s(0, 2), s(2, 5), s(3, 5)}` (`13, 36, 46`,
CDS `1^2 2^2`). -/
def hexDecompZigzag : ChordalDecomposition 6 :=
  ⟨{s(0, 2), s(2, 5), s(3, 5)}, by decide, by decide, rfl⟩
@[simp, grind =] theorem chords_hexDecompZigzag :
    hexDecompZigzag.chords = {s(0, 2), s(2, 5), s(3, 5)} := by rfl

/-- Central-triangle hexagon chordal decomposition `{s(0, 2), s(0, 4), s(2, 4)}` (`13, 15, 35`). -/
def hexDecompCentral : ChordalDecomposition 6 :=
  ⟨{s(0, 2), s(0, 4), s(2, 4)}, by decide, by decide, rfl⟩
@[simp, grind =] theorem chords_hexDecompCentral :
    hexDecompCentral.chords = {s(0, 2), s(0, 4), s(2, 4)} := by rfl

/-- Rotated central-triangle hexagon decomposition `{s(1, 3), s(1, 5), s(3, 5)}` (`24, 26, 46`). -/
def hexDecompCentralAlt : ChordalDecomposition 6 :=
  ⟨{s(1, 3), s(1, 5), s(3, 5)}, by decide, by decide, rfl⟩
@[simp, grind =] theorem chords_hexDecompCentralAlt :
    hexDecompCentralAlt.chords = {s(1, 3), s(1, 5), s(3, 5)} := by rfl

/-- Chordal degree sequence `{0, 0, 1, 1, 1, 3}` of `hexDecompFan` (`1^3 3`). -/
theorem chordalDegreeSeq_hexDecompFan : hexDecompFan.chordalDegreeSeq = {0, 0, 1, 1, 1, 3} := by
  rw [chordalDegreeSeq_eq_filter_card]; decide

/-- Chordal degree sequence `{0, 0, 1, 1, 2, 2}` of `hexDecompZigzag` (`1^2 2^2`). -/
theorem chordalDegreeSeq_hexDecompZigzag :
    hexDecompZigzag.chordalDegreeSeq = {0, 0, 1, 1, 2, 2} := by
  rw [chordalDegreeSeq_eq_filter_card]; decide

/-- Chordal degree sequence `{0, 0, 0, 2, 2, 2}` of `hexDecompCentral` (`2^3`). -/
theorem chordalDegreeSeq_hexDecompCentral :
    hexDecompCentral.chordalDegreeSeq = {0, 0, 0, 2, 2, 2} := by
  rw [chordalDegreeSeq_eq_filter_card]; decide

/-- Chordal degree sequence `{0, 0, 0, 2, 2, 2}` of `hexDecompCentralAlt` (`2^3`). -/
theorem chordalDegreeSeq_hexDecompCentralAlt :
    hexDecompCentralAlt.chordalDegreeSeq = {0, 0, 0, 2, 2, 2} := by
  rw [chordalDegreeSeq_eq_filter_card]; decide

/-- Action of `DihedralGroup.r 1` on `hexDecompZigzag` (`13, 36, 46 ↦ 14, 15, 24`). -/
theorem chords_hexDecompZigzag_act_r_one :
    (hexDecompZigzag.act (DihedralGroup.r 1)).chords = {s(0, 3), s(0, 4), s(1, 3)} := by decide

/-- Action of `DihedralGroup.sr 0` on `hexDecompZigzag` (`13, 36, 46 ↦ 26, 35, 36`). -/
theorem chords_hexDecompZigzag_act_sr_zero :
    (hexDecompZigzag.act (DihedralGroup.sr 0)).chords = {s(1, 5), s(2, 4), s(2, 5)} := by decide

/-- The `DihedralGroup 6` orbit of `hexDecompFan` has cardinality `6`. -/
theorem card_dihedralOrbit_hexDecompFan : hexDecompFan.dihedralOrbit.card = 6 := by
  rw [← card_image_of_injective _ ChordalDecomposition.chords_injective,
    ChordalDecomposition.image_chords_dihedralOrbit]; decide

/-- The `DihedralGroup 6` orbit of `hexDecompZigzag` has cardinality `6`. -/
theorem card_dihedralOrbit_hexDecompZigzag : hexDecompZigzag.dihedralOrbit.card = 6 := by
  rw [← card_image_of_injective _ ChordalDecomposition.chords_injective,
    ChordalDecomposition.image_chords_dihedralOrbit]; decide

/-- Explicit two-element `DihedralGroup 6` orbit of `hexDecompCentral`. -/
theorem dihedralOrbit_hexDecompCentral :
    hexDecompCentral.dihedralOrbit = {hexDecompCentral, hexDecompCentralAlt} := by
  apply Finset.image_injective ChordalDecomposition.chords_injective
  rw [ChordalDecomposition.image_chords_dihedralOrbit, image_insert, image_singleton]; decide

/-- The `DihedralGroup 6` orbit of `hexDecompCentral` has cardinality `2`. -/
theorem card_dihedralOrbit_hexDecompCentral : hexDecompCentral.dihedralOrbit.card = 2 := by
  rw [← card_image_of_injective _ ChordalDecomposition.chords_injective,
    ChordalDecomposition.image_chords_dihedralOrbit]; decide

private lemma disjoint_orbit_of_cds_ne (δ₁ δ₂ : ChordalDecomposition 6)
    (h : δ₁.chordalDegreeSeq ≠ δ₂.chordalDegreeSeq) : Disjoint δ₁.dihedralOrbit δ₂.dihedralOrbit :=
  disjoint_left.mpr fun _ h1 h2 ↦ h <|
    (ChordalDecomposition.chordalDegreeSeq_eq_of_mem_dihedralOrbit h1).symm.trans
      (ChordalDecomposition.chordalDegreeSeq_eq_of_mem_dihedralOrbit h2)

/-- Every hexagon chordal decomposition belongs to one of the three `DihedralGroup 6` orbits
represented by `hexDecompFan`, `hexDecompZigzag`, and `hexDecompCentral`. -/
theorem mem_hexOrbits (δ : ChordalDecomposition 6) :
    δ ∈ hexDecompFan.dihedralOrbit ∨ δ ∈ hexDecompZigzag.dihedralOrbit ∨
      δ ∈ hexDecompCentral.dihedralOrbit := by
  have hall : δ.chords ∈ (hexDecompFan.dihedralOrbit ∪ hexDecompZigzag.dihedralOrbit ∪
      hexDecompCentral.dihedralOrbit).image ChordalDecomposition.chords := by
    rw [image_union, image_union, ChordalDecomposition.image_chords_dihedralOrbit,
      ChordalDecomposition.image_chords_dihedralOrbit,
      ChordalDecomposition.image_chords_dihedralOrbit]
    exact (by decide : candidateChordSets 6 ⊆ _) (chords_mem_candidateChordSets δ)
  simpa only [mem_union, or_assoc] using
    (ChordalDecomposition.chords_injective.mem_finset_image).mp hall

/-- The three `DihedralGroup 6` orbits of `hexDecompFan`, `hexDecompZigzag`, and `hexDecompCentral`
partition `Finset.univ : Finset (ChordalDecomposition 6)`. -/
theorem univ_chordalDecomposition_six :
    (Finset.univ : Finset (ChordalDecomposition 6)) =
      hexDecompFan.dihedralOrbit ∪ hexDecompZigzag.dihedralOrbit ∪
        hexDecompCentral.dihedralOrbit := by
  ext δ; simp only [mem_univ, mem_union, or_assoc, true_iff]; exact mem_hexOrbits δ

/-- A hexagon admits `14` chordal decompositions (`6 + 6 + 2`). -/
theorem card_chordalDecomposition_six : Fintype.card (ChordalDecomposition 6) = 14 := by
  have hfc := disjoint_orbit_of_cds_ne hexDecompFan hexDecompCentral
    (by rw [chordalDegreeSeq_hexDecompFan, chordalDegreeSeq_hexDecompCentral]; decide)
  have hzc := disjoint_orbit_of_cds_ne hexDecompZigzag hexDecompCentral
    (by rw [chordalDegreeSeq_hexDecompZigzag, chordalDegreeSeq_hexDecompCentral]; decide)
  have hfz := disjoint_orbit_of_cds_ne hexDecompFan hexDecompZigzag
    (by rw [chordalDegreeSeq_hexDecompFan, chordalDegreeSeq_hexDecompZigzag]; decide)
  rw [← Finset.card_univ, univ_chordalDecomposition_six,
    card_union_of_disjoint (disjoint_union_left.mpr ⟨hfc, hzc⟩), card_union_of_disjoint hfz,
    card_dihedralOrbit_hexDecompFan, card_dihedralOrbit_hexDecompZigzag,
    card_dihedralOrbit_hexDecompCentral]

private lemma orbit_cds_false {δ₀ δ : ChordalDecomposition 6} {m : Multiset ℕ}
    (horb : δ ∈ δ₀.dihedralOrbit) (hδ : δ.chordalDegreeSeq = m) (hne : δ₀.chordalDegreeSeq ≠ m) :
    False :=
  hne ((ChordalDecomposition.chordalDegreeSeq_eq_of_mem_dihedralOrbit horb).symm.trans hδ)

/-- A hexagon decomposition lies in the `hexDecompFan` orbit iff its CDS is `{0, 0, 1, 1, 1, 3}`. -/
theorem mem_dihedralOrbit_hexDecompFan_iff_cds (δ : ChordalDecomposition 6) :
    δ ∈ hexDecompFan.dihedralOrbit ↔ δ.chordalDegreeSeq = {0, 0, 1, 1, 1, 3} :=
  ⟨fun h ↦ (ChordalDecomposition.chordalDegreeSeq_eq_of_mem_dihedralOrbit h).trans
    chordalDegreeSeq_hexDecompFan, fun h ↦ (mem_hexOrbits δ).elim id fun h' ↦ h'.elim
      (fun hz ↦ (orbit_cds_false hz h (by rw [chordalDegreeSeq_hexDecompZigzag]; decide)).elim)
      (fun hc ↦ (orbit_cds_false hc h (by rw [chordalDegreeSeq_hexDecompCentral]; decide)).elim)⟩

/-- A hexagon decomposition lies in the `hexDecompZigzag` orbit iff its CDS is
`{0, 0, 1, 1, 2, 2}`. -/
theorem mem_dihedralOrbit_hexDecompZigzag_iff_cds (δ : ChordalDecomposition 6) :
    δ ∈ hexDecompZigzag.dihedralOrbit ↔ δ.chordalDegreeSeq = {0, 0, 1, 1, 2, 2} :=
  ⟨fun h ↦ (ChordalDecomposition.chordalDegreeSeq_eq_of_mem_dihedralOrbit h).trans
    chordalDegreeSeq_hexDecompZigzag, fun h ↦ (mem_hexOrbits δ).elim
      (fun hf ↦ (orbit_cds_false hf h (by rw [chordalDegreeSeq_hexDecompFan]; decide)).elim)
      fun h' ↦ h'.elim id
        fun hc ↦ (orbit_cds_false hc h (by rw [chordalDegreeSeq_hexDecompCentral]; decide)).elim⟩

/-- A hexagon decomposition lies in the `hexDecompCentral` orbit iff its CDS is
`{0, 0, 0, 2, 2, 2}`. -/
theorem mem_dihedralOrbit_hexDecompCentral_iff_cds (δ : ChordalDecomposition 6) :
    δ ∈ hexDecompCentral.dihedralOrbit ↔ δ.chordalDegreeSeq = {0, 0, 0, 2, 2, 2} :=
  ⟨fun h ↦ (ChordalDecomposition.chordalDegreeSeq_eq_of_mem_dihedralOrbit h).trans
    chordalDegreeSeq_hexDecompCentral, fun h ↦ (mem_hexOrbits δ).elim
      (fun hf ↦ (orbit_cds_false hf h (by rw [chordalDegreeSeq_hexDecompFan]; decide)).elim)
      fun h' ↦ h'.elim
        (fun hz ↦ (orbit_cds_false hz h (by rw [chordalDegreeSeq_hexDecompZigzag]; decide)).elim)
        id⟩

/-- Orbit dichotomy of `hexDecompCentral` under `DihedralGroup 6`. -/
theorem hexDecompCentral_act_cases (g : DihedralGroup 6) :
    hexDecompCentral.act g = hexDecompCentral ∨ hexDecompCentral.act g = hexDecompCentralAlt := by
  have hg : hexDecompCentral.act g ∈ hexDecompCentral.dihedralOrbit :=
    ChordalDecomposition.mem_dihedralOrbit_iff.mpr ⟨g, rfl⟩
  rw [dihedralOrbit_hexDecompCentral] at hg; simpa using hg

/-- Exactly `6` elements of `DihedralGroup 6` stabilize `hexDecompCentral`. -/
theorem card_stabilizer_hexDecompCentral :
    (Finset.univ.filter fun g : DihedralGroup 6 ↦
      hexDecompCentral.act g = hexDecompCentral).card = 6 := by
  simp only [ChordalDecomposition.ext_iff, card_filter_dihedralGroup]; decide

/-- Exactly `6` elements of `DihedralGroup 6` carry `hexDecompCentral` to `hexDecompCentralAlt`. -/
theorem card_transporter_hexDecompCentral :
    (Finset.univ.filter fun g : DihedralGroup 6 ↦
      hexDecompCentral.act g = hexDecompCentralAlt).card = 6 := by
  simp only [ChordalDecomposition.ext_iff, card_filter_dihedralGroup]; decide

end Papers.arxiv_2603_08757

end
