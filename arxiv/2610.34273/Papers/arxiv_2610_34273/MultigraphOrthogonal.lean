module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyi Zhou, "Asymptotic Rank of Weighted
   Graph Tensors via Completely Positive Bounds", arXiv:2610.34273,
   https://arxiv.org/abs/2610.34273. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PaperLib.Combinatorics.SimpleGraph.LovaszSaksSchrijver
public import Papers.arxiv_2610_34273.CutBounds

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B (Part 1): Multigraph Line Graphs, Integral Orthogonal Representations, and Trees

This module formalizes the first half of Appendix B (`app:subrank`, Definition B.1
`def:orthogonal-representation`, Lemma B.2 `lem:integral-orthogonal`, and Lemma B.3
`lem:tree-diagonal`) of Huanyi Zhou, *Asymptotic Rank of Weighted Graph Tensors via Completely
Positive Bounds* (`arXiv:2610.34273`).
-/

public section

namespace Papers.arxiv_2610_34273

open PaperLib Matrix

/-! ### Definition B.1 & Loopless Multigraphs -/

/-- **Definition B.1 (`def:orthogonal-representation`)**: orthogonal representation of a simple
graph `G` in `R^d` (`⟨c u, c v⟩ = 0` for distinct non-adjacent vertices `u, v`). -/
abbrev IsOrthogonalRep {V : Type*} (G : _root_.SimpleGraph V) {R : Type*} [CommSemiring R]
    {d : ℕ} (c : V → Fin d → R) : Prop :=
  PaperLib.SimpleGraph.IsOrthogonalRep G c

/-- **Definition B.1 (`def:orthogonal-representation`)**: general-position orthogonal representation
of a simple graph `G` in `R^d`. -/
abbrev IsGeneralPositionOrthogonalRep {V : Type*} (G : _root_.SimpleGraph V) (R : Type*)
    [CommRing R] {d : ℕ} (c : V → Fin d → R) : Prop :=
  PaperLib.SimpleGraph.IsGeneralPositionOrthogonalRep G R c

/-- A finite loopless multigraph on `k` vertices (`Fin k`) with `m` labeled edges (`Fin m`) and
canonically ordered endpoints `src e < dst e`. -/
structure LooplessMultigraph (k m : ℕ) where
  /-- Smaller endpoint `src e ∈ Fin k` of edge label `e`. -/
  src : Fin m → Fin k
  /-- Larger endpoint `dst e ∈ Fin k` of edge label `e`. -/
  dst : Fin m → Fin k
  /-- Looplessness and canonical endpoint ordering `src e < dst e`. -/
  src_lt_dst : ∀ e : Fin m, src e < dst e

/-- Incidence between edge label `e : Fin m` and vertex `v : Fin k` in `H`. -/
@[expose] def LooplessMultigraph.Incident {k m : ℕ} (H : LooplessMultigraph k m) (e : Fin m)
    (v : Fin k) : Prop :=
  v = H.src e ∨ v = H.dst e

instance LooplessMultigraph.instDecidableIncident {k m : ℕ} (H : LooplessMultigraph k m)
    (e : Fin m) (v : Fin k) : Decidable (H.Incident e v) :=
  inferInstanceAs (Decidable (v = H.src e ∨ v = H.dst e))

/-- Underlying simple graph on `Fin k` joining `u` and `v` iff some edge label of `H` has endpoints
`{u, v}`. -/
@[expose] def LooplessMultigraph.toSimpleGraph {k m : ℕ} (H : LooplessMultigraph k m) :
    _root_.SimpleGraph (Fin k) where
  Adj u v := ∃ e : Fin m, (H.src e = u ∧ H.dst e = v) ∨ (H.src e = v ∧ H.dst e = u)
  symm := ⟨fun _ _ ⟨e, h⟩ ↦ ⟨e, h.symm⟩⟩
  loopless := ⟨fun _ ⟨e, h⟩ ↦ by
    have hlt := H.src_lt_dst e
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hlt.ne (h1.trans h2.symm)⟩

/-- Connectedness of a loopless multigraph via its underlying simple graph. -/
@[expose] def LooplessMultigraph.Connected {k m : ℕ} (H : LooplessMultigraph k m) : Prop :=
  H.toSimpleGraph.Connected

/-- **Definition B.1 (`def:orthogonal-representation`)**: the *line graph* `L(H)` of a loopless
multigraph `H`, with vertex set `Fin m` and adjacency when distinct edge labels share an endpoint.
-/
@[expose] def lineGraph {k m : ℕ} (H : LooplessMultigraph k m) : _root_.SimpleGraph (Fin m) where
  Adj e f := e ≠ f ∧ ∃ v : Fin k, H.Incident e v ∧ H.Incident f v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨v, he, hf⟩ := h.2; ⟨v, hf, he⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelLineGraphAdj {k m : ℕ} (H : LooplessMultigraph k m) :
    DecidableRel (lineGraph H).Adj :=
  fun e f ↦ inferInstanceAs (Decidable (e ≠ f ∧ ∃ v : Fin k, H.Incident e v ∧ H.Incident f v))

/-- Cut size `|δ_H(S)|` counting edge labels with exactly one endpoint in `S`. -/
@[expose] def multigraphCutSize {k m : ℕ} (H : LooplessMultigraph k m) (S : Finset (Fin k)) : ℕ :=
  (Finset.univ.filter fun e : Fin m ↦
    (H.src e ∈ S ∧ H.dst e ∉ S) ∨ (H.src e ∉ S ∧ H.dst e ∈ S)).card

theorem multigraphCutSize_eq_card {k m : ℕ} (H : LooplessMultigraph k m) (S : Finset (Fin k)) :
    multigraphCutSize H S = (Finset.univ.filter fun e : Fin m ↦
      (H.src e ∈ S ∧ H.dst e ∉ S) ∨ (H.src e ∉ S ∧ H.dst e ∈ S)).card := rfl

/-- Minimum cut `MinCut(H) = min_{∅ ≠ S ⊂ Fin k} |δ_H(S)|` (`k ≥ 2`). -/
@[expose] def multigraphMinCut {k m : ℕ} [Fact (2 ≤ k)] (H : LooplessMultigraph k m) : ℕ :=
  (properCuts k).inf' properCuts_nonempty (multigraphCutSize H)

/-- Multigraph tensor `GT_q(H) = ∏_{e : Fin m} E_{src e, dst e}^{(q)}` in `TensorSemiring k F`. -/
@[expose] noncomputable def multigraphTensor (F : Type*) [Field F] {k m : ℕ}
    (H : LooplessMultigraph k m) (q : ℕ) : TensorSemiring k F :=
  ∏ e : Fin m, edgeTensor F k (H.src e) (H.dst e) q

theorem multigraphTensor_eq_prod (F : Type*) [Field F] {k m : ℕ}
    (H : LooplessMultigraph k m) (q : ℕ) :
    multigraphTensor F H q = ∏ e : Fin m, edgeTensor F k (H.src e) (H.dst e) q := rfl

/-! ### Multigraph Cuts, Degrees, Powers, and Flattenings -/

theorem singleton_mem_properCuts {k : ℕ} [Fact (2 ≤ k)] (v : Fin k) :
    ({v} : Finset (Fin k)) ∈ properCuts k := by
  have hk2 : 2 ≤ k := Fact.out
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, Finset.mem_singleton_self v⟩, fun huniv ↦ ?_⟩
  let w : Fin k := if v.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hw_ne : w ≠ v := by
    dsimp [w]; split_ifs with h0 <;> intro heq <;> have :=
      congrArg Fin.val heq <;> dsimp at this <;> omega
  exact hw_ne (Finset.mem_singleton.mp (huniv ▸ Finset.mem_univ w))

theorem multigraphCutSize_singleton {k m : ℕ} (H : LooplessMultigraph k m) (v : Fin k) :
    multigraphCutSize H {v} = (Finset.univ.filter fun e : Fin m ↦ H.Incident e v).card := by
  dsimp [multigraphCutSize]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  dsimp only [LooplessMultigraph.Incident]
  have hne : H.src e ≠ H.dst e := (H.src_lt_dst e).ne
  constructor
  · rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact .inl ⟨rfl, hne.symm⟩
    · exact .inr ⟨hne, rfl⟩

private theorem sum_multigraphCutSize_singleton {k m : ℕ} (H : LooplessMultigraph k m) :
    ∑ v : Fin k, multigraphCutSize H {v} = 2 * m := by
  simp_rw [multigraphCutSize_singleton, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have heach : ∀ e : Fin m, (∑ v : Fin k, if H.Incident e v then 1 else 0) = 2 := fun e ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hset : (Finset.univ.filter fun v : Fin k ↦ H.Incident e v) = {H.src e, H.dst e} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rfl
    rw [hset, Finset.card_pair (H.src_lt_dst e).ne]
  simp_rw [heach, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]

private theorem exists_crossing_edge_of_connected {k m : ℕ}
    {H : LooplessMultigraph k m} (hconn : H.Connected) {S : Finset (Fin k)}
    (hS : S ∈ properCuts k) :
    ∃ e : Fin m, (H.src e ∈ S ∧ H.dst e ∉ S) ∨ (H.src e ∉ S ∧ H.dst e ∈ S) := by
  obtain ⟨⟨u, huS⟩, hS_ne⟩ := (Finset.mem_filter.mp hS).2
  obtain ⟨v, hvS⟩ : ∃ v : Fin k, v ∉ S := by
    by_contra hall; push Not at hall
    exact hS_ne (Finset.ext fun x ↦ ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ hall x⟩)
  obtain ⟨w⟩ := hconn.preconnected u v
  have hwalk : ∀ {a b : Fin k} (p : H.toSimpleGraph.Walk a b), a ∈ S → b ∉ S →
      ∃ e : Fin m, (H.src e ∈ S ∧ H.dst e ∉ S) ∨ (H.src e ∉ S ∧ H.dst e ∈ S) := by
    intro a b p
    induction p with
    | nil => intro ha hb; exact absurd ha hb
    | @cons a x b hadj p' ih =>
      intro ha hb
      by_cases hx : x ∈ S
      · exact ih hx hb
      · obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hadj
        · exact ⟨e, .inl ⟨ha, hx⟩⟩
        · exact ⟨e, .inr ⟨hx, ha⟩⟩
  exact hwalk w huS hvS

private theorem multigraphMinCut_pos_of_connected {k m : ℕ} [Fact (2 ≤ k)]
    {H : LooplessMultigraph k m} (hconn : H.Connected) :
    1 ≤ multigraphMinCut H := by
  dsimp [multigraphMinCut]
  refine Finset.le_inf' properCuts_nonempty _ fun S hS ↦ ?_
  obtain ⟨e, he⟩ := exists_crossing_edge_of_connected hconn hS
  exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩

theorem multigraphTensor_ne_zero (F : Type*) [Field F] {k m : ℕ} [Fact (2 ≤ k)]
    (H : LooplessMultigraph k m) {q : ℕ} (hq : 1 ≤ q) :
    have : NeZero k := ⟨by have : 2 ≤ k := Fact.out; omega⟩
    multigraphTensor F H q ≠ 0 := by
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  dsimp only
  obtain ⟨φ₀⟩ := PaperLib.StrassenPreorder.nonempty_spectralPoint (S := TensorSemiring k F)
  intro h0
  have hφ0 : φ₀ (multigraphTensor F H q) = 0 := by rw [h0, φ₀.map_zero]
  rw [multigraphTensor, spectralPoint_map_prod] at hφ0
  obtain ⟨e, _, he0⟩ := Finset.prod_eq_zero_iff.mp hφ0
  exact edgeTensor_ne_zero F (H.src e) (H.dst e) hq ((φ₀.apply_eq_zero_iff).mp he0)

theorem multigraphTensor_pow (F : Type*) [Field F] {k m : ℕ} [Fact (2 ≤ k)]
    (H : LooplessMultigraph k m) {q : ℕ} (hq : 1 ≤ q) (s : ℕ) :
    have : NeZero k := ⟨by have : 2 ≤ k := Fact.out; omega⟩
    (multigraphTensor F H q) ^ s = multigraphTensor F H (q ^ s) := by
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  dsimp [multigraphTensor]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ, ih, edgeTensor_mul_eq F (Nat.one_le_pow s q hq) hq, pow_succ]

theorem flatteningRank_multigraphTensor (F : Type*) [Field F] {k m : ℕ} [Fact (2 ≤ k)]
    (H : LooplessMultigraph k m) {q : ℕ} (hq : 1 ≤ q) (S : Finset (Fin k)) :
    have : NeZero k := ⟨by have : 2 ≤ k := Fact.out; omega⟩
    flatteningRank (S : Set (Fin k)) (multigraphTensor F H q) = q ^ multigraphCutSize H S := by
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  have hprod : ∀ u : Finset (Fin m),
      flatteningRank (S : Set (Fin k)) (∏ e ∈ u, edgeTensor F k (H.src e) (H.dst e) q) =
        q ^ (u.filter fun e ↦
          (H.src e ∈ S ∧ H.dst e ∉ S) ∨ (H.src e ∉ S ∧ H.dst e ∈ S)).card := by
    intro u
    classical
    induction u using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.filter_empty, Finset.card_empty, pow_zero]
      generalize (S : Set (Fin k)) = U
      have h1_eq : (1 : TensorSemiring k F) = ofArray (diagArray k 1 Nat.one_pos) :=
        PaperLib.TensorSemiring.diagTensor_pos Nat.one_pos
      rw [h1_eq]
      refine (PaperLib.TensorSemiring.flatteningRank_ofArray U _).trans ?_
      rw [PaperLib.TensorArray.flatteningRank_eq_rank]
      have hr1 : Fintype.card
          (PaperLib.TensorArray.FlatteningRow U
            (diagArray (R := F) k 1 Nat.one_pos).dims) = 1 := by
        rw [Fintype.card_pi]
        exact Finset.prod_eq_one fun _ _ ↦ by rw [Fintype.card_fin]; rfl
      have hc1 : Fintype.card
          (PaperLib.TensorArray.FlatteningCol U
            (diagArray (R := F) k 1 Nat.one_pos).dims) = 1 := by
        rw [Fintype.card_pi]
        exact Finset.prod_eq_one fun _ _ ↦ by rw [Fintype.card_fin]; rfl
      let er := Fintype.equivFinOfCardEq hr1
      let ec := Fintype.equivFinOfCardEq hc1
      rw [← Matrix.rank_submatrix _ er.symm ec.symm]
      have hm : ((diagArray (R := F) k 1 Nat.one_pos).flatteningMatrix U).submatrix
          er.symm ec.symm = (1 : Matrix (Fin 1) (Fin 1) F) := by
        ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]
        simp only [Matrix.submatrix_apply, PaperLib.TensorArray.flatteningMatrix_apply,
          Matrix.one_apply, ↓reduceIte]
        exact PaperLib.TensorArray.diagArray_one_entry k _
      rw [hm, Matrix.rank_one, Fintype.card_fin]
    | insert e u he ih =>
      have hmul : flatteningRank (S : Set (Fin k))
          (edgeTensor F k (H.src e) (H.dst e) q * ∏ x ∈ u, edgeTensor F k (H.src x) (H.dst x) q) =
          flatteningRank (S : Set (Fin k)) (edgeTensor F k (H.src e) (H.dst e) q) *
            flatteningRank (S : Set (Fin k)) (∏ x ∈ u, edgeTensor F k (H.src x) (H.dst x) q) :=
        PaperLib.TensorSemiring.flatteningRank_mul _ _ _
      rw [Finset.prod_insert he, hmul, ih,
        flatteningRank_edgeTensor F hq, Finset.filter_insert]
      simp only [Finset.mem_coe]
      split_ifs with hc
      · rw [Finset.card_insert_of_notMem (by simp [he]), pow_succ, mul_comm]
      · rw [one_mul]
  exact hprod Finset.univ

/-! ### Lemma B.2 (`lem:integral-orthogonal`): Integral Orthogonal Representations -/

private def nonNbrPrefix {k m : ℕ} (H : LooplessMultigraph k m) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m ↦ j < i ∧ ¬ (lineGraph H).Adj j i

/-- Division-free polynomial Gram-adjugate projection recursion over any commutative ring `K`. -/
private def gramProjStep {k m d : ℕ} (H : LooplessMultigraph k m) {K : Type*} [CommRing K]
    (f : Fin m → Fin d → K) : ℕ → (Fin m → Fin d → K)
  | 0 => f
  | t + 1 =>
    let prev := gramProjStep H f t
    if ht : t < m then
      let i : Fin m := ⟨t, ht⟩
      let B : Matrix {j : Fin m // j ∈ nonNbrPrefix H i} (Fin d) K :=
        Matrix.of fun j r ↦ prev j.1 r
      let G_mat := B * B.transpose
      let z_i : Fin d → K :=
        G_mat.det • (f i) - B.transpose *ᵥ (G_mat.adjugate *ᵥ (B *ᵥ (f i)))
      Function.update prev i z_i
    else prev

private def gramProj {k m d : ℕ} (H : LooplessMultigraph k m) {K : Type*} [CommRing K]
    (f : Fin m → Fin d → K) : Fin m → Fin d → K :=
  gramProjStep H f m

private theorem gramProjStep_stable {k m d : ℕ} (H : LooplessMultigraph k m) {K : Type*}
    [CommRing K] (f : Fin m → Fin d → K) {i : Fin m} {t : ℕ} (hit : i.1 < t) :
    gramProjStep H f t i = gramProjStep H f (i.1 + 1) i := by
  induction t, hit using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    conv_lhs => dsimp only [gramProjStep]
    split_ifs with hsm
    · have hne : i ≠ ⟨s, hsm⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      rw [Function.update_of_ne hne]
      exact ih
    · exact ih

private theorem gramProj_eq_step {k m d : ℕ} (H : LooplessMultigraph k m) {K : Type*} [CommRing K]
    (f : Fin m → Fin d → K) (i : Fin m) :
    let B : Matrix {j : Fin m // j ∈ nonNbrPrefix H i} (Fin d) K :=
      Matrix.of fun j r ↦ gramProj H f j.1 r
    let G_mat := B * B.transpose
    gramProj H f i = G_mat.det • (f i) - B.transpose *ᵥ (G_mat.adjugate *ᵥ (B *ᵥ (f i))) := by
  intro B G_mat
  have hstab : gramProj H f i = gramProjStep H f (i.1 + 1) i :=
    gramProjStep_stable H f i.2
  rw [hstab]
  dsimp only [gramProjStep]
  rw [difPos i.2]
  have hi_eta : (⟨i.1, i.2⟩ : Fin m) = i := Fin.eta i i.2
  simp only [hi_eta, Function.update_self]
  have hB_eq : (Matrix.of fun (j : {j : Fin m // j ∈ nonNbrPrefix H i}) (r : Fin d) ↦
      gramProjStep H f i.1 j.1 r) = B := by
    ext j r
    dsimp only [B, Matrix.of_apply]
    have hj_lt : j.1.1 < i.1 := (Finset.mem_filter.mp j.2).2.1
    rw [gramProj, gramProjStep_stable H f j.1.2, gramProjStep_stable H f hj_lt]
  rw [hB_eq]

private theorem gramProj_isOrthogonalRep {k m d : ℕ} (H : LooplessMultigraph k m) {K : Type*}
    [CommRing K] (f : Fin m → Fin d → K) :
    IsOrthogonalRep (lineGraph H) (gramProj H f) := by
  have hpair : ∀ (u i : Fin m), u < i → ¬ (lineGraph H).Adj u i →
      dotProduct (gramProj H f u) (gramProj H f i) = 0 := by
    intro u i hui hna
    have hu_mem : u ∈ nonNbrPrefix H i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hui, hna⟩
    set B : Matrix {j : Fin m // j ∈ nonNbrPrefix H i} (Fin d) K :=
      Matrix.of fun j r ↦ gramProj H f j.1 r
    set G_mat := B * B.transpose
    have hzi := gramProj_eq_step H f i
    dsimp only at hzi
    have hmul0 : (B *ᵥ gramProj H f i) ⟨u, hu_mem⟩ = 0 := by
      rw [hzi, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        show B * B.transpose = G_mat from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_adjugate G_mat, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self, Pi.zero_apply]
    simpa [B, Matrix.mulVec, dotProduct] using hmul0
  intro u v huv hna
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact hpair u v hlt hna
  · rw [dotProduct_comm]
    exact hpair v u hgt (mt (lineGraph H).adj_symm hna)

private theorem map_gramProjStep {k m d : ℕ} (H : LooplessMultigraph k m)
    {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] (φ : K₁ →+* K₂)
    (f : Fin m → Fin d → K₁) (t : ℕ) (j : Fin m) (r : Fin d) :
    φ (gramProjStep H f t j r) = gramProjStep H (fun x y ↦ φ (f x y)) t j r := by
  induction t generalizing j r with
  | zero => rfl
  | succ t ih =>
    dsimp only [gramProjStep]
    split_ifs with ht
    · by_cases hji : j = ⟨t, ht⟩
      · subst hji
        simp only [Function.update_self]
        set i : Fin m := ⟨t, ht⟩
        set B₁ : Matrix {x : Fin m // x ∈ nonNbrPrefix H i} (Fin d) K₁ :=
          Matrix.of fun x s ↦ gramProjStep H f t x.1 s
        set B₂ : Matrix {x : Fin m // x ∈ nonNbrPrefix H i} (Fin d) K₂ :=
          Matrix.of fun x s ↦ gramProjStep H (fun x' y' ↦ φ (f x' y')) t x.1 s
        have hB : B₁.map φ = B₂ := by ext x s; exact ih x.1 s
        have hG : φ.mapMatrix (B₁ * B₁.transpose) = B₂ * B₂.transpose := by
          ext a b
          simp [RingHom.mapMatrix_apply, Matrix.mul_apply, map_sum, map_mul, ← hB]
        have hdet : φ (B₁ * B₁.transpose).det = (B₂ * B₂.transpose).det := by
          rw [RingHom.map_det φ, hG]
        have hadj : ((B₁ * B₁.transpose).adjugate).map φ = (B₂ * B₂.transpose).adjugate := by
          rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate φ, hG]
        have hmv : ∀ {α β : Type} [Fintype β] (M : Matrix α β K₁) (w : β → K₁) (a : α),
            φ ((M *ᵥ w) a) = ((M.map φ) *ᵥ (fun b ↦ φ (w b))) a := fun M w a ↦ by
          simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
        have hBT : B₁.transpose.map φ = B₂.transpose := by
          rw [← hB]; ext a b; rfl
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, hdet]
        congr 1
        rw [hmv B₁.transpose, hBT]
        congr 1; funext x
        rw [hmv (B₁ * B₁.transpose).adjugate, hadj]
        congr 1; funext y
        rw [hmv B₁ (f i) y, hB]
      · simp only [Function.update_of_ne hji]
        exact ih j r
    · exact ih j r

private theorem continuous_matrix_det {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    [DecidableEq ι] {M : X → Matrix ι ι ℝ}
    (hM : ∀ i j, Continuous fun x ↦ M x i j) :
    Continuous fun x ↦ (M x).det := by
  simp_rw [Matrix.det_apply']
  exact continuous_finset_sum _ fun σ _ ↦
    continuous_const.mul (continuous_finset_prod _ fun i _ ↦ hM (σ i) i)

private theorem continuous_matrix_adjugate {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    [DecidableEq ι] {M : X → Matrix ι ι ℝ}
    (hM : ∀ i j, Continuous fun x ↦ M x i j) (i j : ι) :
    Continuous fun x ↦ (M x).adjugate i j := by
  simp_rw [Matrix.adjugate_apply]
  refine continuous_matrix_det fun a b ↦ ?_
  by_cases haj : a = j
  · subst haj; simp only [Matrix.updateRow_self]; exact continuous_const
  · simp only [Matrix.updateRow_ne haj]; exact hM a b

private theorem continuous_gramProjStep {k m d : ℕ} (H : LooplessMultigraph k m) (t : ℕ) :
    ∀ (j : Fin m) (r : Fin d),
      Continuous fun f : (Fin m → Fin d → ℝ) ↦ gramProjStep H f t j r := by
  induction t with
  | zero => intro j r; exact (continuous_apply r).comp (continuous_apply j)
  | succ t ih =>
    intro j r
    dsimp only [gramProjStep]
    split_ifs with ht
    · by_cases hji : j = ⟨t, ht⟩
      · subst hji
        simp only [Function.update_self]
        set i : Fin m := ⟨t, ht⟩
        let B_fn (f : Fin m → Fin d → ℝ) :
            Matrix {x : Fin m // x ∈ nonNbrPrefix H i} (Fin d) ℝ :=
          Matrix.of fun x s ↦ gramProjStep H f t x.1 s
        let G_fn (f : Fin m → Fin d → ℝ) := B_fn f * (B_fn f).transpose
        have hG_cont : ∀ a b, Continuous fun f ↦ G_fn f a b := fun a b ↦ by
          simp only [G_fn, B_fn, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
          exact continuous_finset_sum _ fun s _ ↦ (ih a.1 s).mul (ih b.1 s)
        have hdet_cont : Continuous fun f ↦ (G_fn f).det := continuous_matrix_det hG_cont
        have hadj_cont : ∀ a b, Continuous fun f ↦ (G_fn f).adjugate a b :=
          fun a b ↦ continuous_matrix_adjugate hG_cont a b
        have hBf_cont : ∀ b, Continuous fun f ↦ (B_fn f *ᵥ f i) b := fun b ↦ by
          simp only [B_fn, Matrix.mulVec, dotProduct, Matrix.of_apply]
          exact continuous_finset_sum _ fun s _ ↦
            (ih b.1 s).mul ((continuous_apply s).comp (continuous_apply i))
        have hadj_Bf_cont : ∀ a, Continuous fun f ↦ ((G_fn f).adjugate *ᵥ (B_fn f *ᵥ f i)) a :=
          fun a ↦ by
            simp only [Matrix.mulVec, dotProduct]
            exact continuous_finset_sum _ fun b _ ↦ (hadj_cont a b).mul (hBf_cont b)
        have hBT_cont : Continuous fun f ↦
            ((B_fn f).transpose *ᵥ ((G_fn f).adjugate *ᵥ (B_fn f *ᵥ f i))) r := by
          simp only [B_fn, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
          exact continuous_finset_sum _ fun a _ ↦ (ih a.1 r).mul (hadj_Bf_cont a)
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        exact (hdet_cont.mul ((continuous_apply r).comp (continuous_apply i))).sub hBT_cont
      · simp only [Function.update_of_ne hji]
        exact ih j r
    · exact ih j r

/-- **Lemma B.2 (`lem:integral-orthogonal`)**: for every finite connected loopless multigraph `H`
on `k ≥ 3` vertices with `m` edges and minimum cut `ℓ = multigraphMinCut H`, `d = m - ℓ ≥ 1` and
`lineGraph H` admits an integral general-position orthogonal representation `c : Fin m → Fin d → ℤ`.
-/
theorem lem_integral_orthogonal {k m : ℕ} (hk : 3 ≤ k) (H : LooplessMultigraph k m)
    (hconn : H.Connected) :
    have : Fact (2 ≤ k) := ⟨by omega⟩
    let ℓ := multigraphMinCut H
    let d := m - ℓ
    1 ≤ d ∧ ∃ c : Fin m → Fin d → ℤ,
      IsGeneralPositionOrthogonalRep (lineGraph H) ℤ c := by
  have : Fact (2 ≤ k) := ⟨by omega⟩
  dsimp only
  set ℓ := multigraphMinCut H
  set d := m - ℓ
  have hℓ_pos : 1 ≤ ℓ := multigraphMinCut_pos_of_connected hconn
  have hℓ_lt_m : ℓ < m := by
    have hdeg : ∀ v : Fin k, ℓ ≤ multigraphCutSize H {v} := fun v ↦
      Finset.inf'_le (multigraphCutSize H) (singleton_mem_properCuts v)
    have hsum : k * ℓ ≤ 2 * m := by
      calc k * ℓ = ∑ _ : Fin k, ℓ := by simp
        _ ≤ ∑ v : Fin k, multigraphCutSize H {v} := Finset.sum_le_sum fun v _ ↦ hdeg v
        _ = 2 * m := sum_multigraphCutSize_singleton H
    nlinarith
  have hd1 : 1 ≤ d := by dsimp [d]; omega
  have hd_le_m : d ≤ Fintype.card (Fin m) := by rw [Fintype.card_fin]; dsimp [d]; omega
  have hLG_conn : (lineGraph H).IsVertexConnected ((Fintype.card (Fin m) - d : ℕ) : ℕ∞) := by
    have hsub_eq : Fintype.card (Fin m) - d = ℓ := by rw [Fintype.card_fin]; dsimp [d]; omega
    rw [hsub_eq, _root_.SimpleGraph.isVertexConnected_iff]
    refine ⟨?_, fun s hs ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ ?_⟩
    · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      exact_mod_cast (by omega : ℓ + 1 ≤ m)
    · classical
      let S_del : Finset (Fin m) := Finset.univ.filter (· ∈ s)
      have hS_coe : (S_del : Set (Fin m)) = s := by ext x; simp [S_del]
      have hS_lt : S_del.card < ℓ := by
        rw [← hS_coe, Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] at hs
        exact hs
      let G_rem : _root_.SimpleGraph (Fin k) :=
        { Adj := fun u v ↦ ∃ e : Fin m, e ∉ s ∧
            ((H.src e = u ∧ H.dst e = v) ∨ (H.src e = v ∧ H.dst e = u))
          symm := ⟨fun _ _ ⟨e, he, hor⟩ ↦ ⟨e, he, hor.symm⟩⟩
          loopless := ⟨fun _ ⟨e, _, hor⟩ ↦ by
            have hlt := H.src_lt_dst e
            rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hlt.ne (h1.trans h2.symm)⟩ }
      have hG_rem_pre : G_rem.Preconnected := by
        let x₀ : Fin k := ⟨0, by omega⟩
        let Comp : Finset (Fin k) := Finset.univ.filter fun y ↦ G_rem.Reachable x₀ y
        have hx₀_mem : x₀ ∈ Comp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩
        have hComp_univ : Comp = Finset.univ := by
          by_contra hne_u
          have hComp_cut : Comp ∈ properCuts k :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x₀, hx₀_mem⟩, hne_u⟩
          have hcut_ge : ℓ ≤ multigraphCutSize H Comp :=
            Finset.inf'_le (multigraphCutSize H) hComp_cut
          have hsub_del : (Finset.univ.filter fun e : Fin m ↦
              (H.src e ∈ Comp ∧ H.dst e ∉ Comp) ∨ (H.src e ∉ Comp ∧ H.dst e ∈ Comp)) ⊆ S_del := by
            intro e he
            have hcross := (Finset.mem_filter.mp he).2
            by_contra he_not
            have he_s : e ∉ s := by simpa [S_del] using he_not
            rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hr1 : G_rem.Reachable x₀ (H.src e) := (Finset.mem_filter.mp h1).2
              have hadj : G_rem.Adj (H.src e) (H.dst e) := ⟨e, he_s, .inl ⟨rfl, rfl⟩⟩
              exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1.trans hadj.reachable⟩)
            · have hr2 : G_rem.Reachable x₀ (H.dst e) := (Finset.mem_filter.mp h2).2
              have hadj : G_rem.Adj (H.dst e) (H.src e) := ⟨e, he_s, .inr ⟨rfl, rfl⟩⟩
              exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2.trans hadj.reachable⟩)
          have hcard_le := Finset.card_le_card hsub_del
          dsimp [multigraphCutSize] at hcut_ge
          omega
        intro u v
        have hu : G_rem.Reachable x₀ u :=
          (Finset.mem_filter.mp (hComp_univ ▸ Finset.mem_univ u)).2
        have hv : G_rem.Reachable x₀ v :=
          (Finset.mem_filter.mp (hComp_univ ▸ Finset.mem_univ v)).2
        exact hu.symm.trans hv
      have hwalk_lift : ∀ {u v : Fin k} (p : G_rem.Walk u v) (f₁ f₂ : Fin m)
          (hf₁ : f₁ ∉ s) (hf₂ : f₂ ∉ s), H.Incident f₁ u → H.Incident f₂ v →
          ((lineGraph H).induce sᶜ).Reachable ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ := by
        intro u v p
        induction p with
        | @nil u =>
          intro f₁ f₂ hf₁ hf₂ inc₁ inc₂
          by_cases hfeq : f₁ = f₂
          · subst hfeq; exact .rfl
          · exact _root_.SimpleGraph.Adj.reachable ⟨hfeq, u, inc₁, inc₂⟩
        | @cons u x v hadj p' ih =>
          intro f₁ f₂ hf₁ hf₂ inc₁ inc₂
          obtain ⟨em, hem_s, ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩⟩ := hadj
          · have inc_u : H.Incident em u := .inl hsrc.symm
            have inc_x : H.Incident em x := .inr hdst.symm
            have hstep : ((lineGraph H).induce sᶜ).Reachable ⟨f₁, hf₁⟩ ⟨em, hem_s⟩ := by
              by_cases hfeq : f₁ = em
              · subst hfeq; exact .rfl
              · exact _root_.SimpleGraph.Adj.reachable ⟨hfeq, u, inc₁, inc_u⟩
            exact hstep.trans (ih em f₂ hem_s hf₂ inc_x inc₂)
          · have inc_u : H.Incident em u := .inr hdst.symm
            have inc_x : H.Incident em x := .inl hsrc.symm
            have hstep : ((lineGraph H).induce sᶜ).Reachable ⟨f₁, hf₁⟩ ⟨em, hem_s⟩ := by
              by_cases hfeq : f₁ = em
              · subst hfeq; exact .rfl
              · exact _root_.SimpleGraph.Adj.reachable ⟨hfeq, u, inc₁, inc_u⟩
            exact hstep.trans (ih em f₂ hem_s hf₂ inc_x inc₂)
      obtain ⟨p⟩ := hG_rem_pre (H.src e₁) (H.src e₂)
      exact hwalk_lift p e₁ e₂ he₁ he₂ (.inl rfl) (.inl rfl)
  have hnonNbr_card : ∀ i : Fin m, (nonNbrPrefix H i).card ≤ d := by
    intro i
    let N_i : Finset (Fin m) := Finset.univ.filter fun j ↦ (lineGraph H).Adj i j
    have hNi_ge : ℓ ≤ N_i.card := by
      by_contra hlt
      push Not at hlt
      have hconn_iff := _root_.SimpleGraph.isVertexConnected_iff.mp hLG_conn
      have hsub_eq : Fintype.card (Fin m) - d = ℓ := by rw [Fintype.card_fin]; dsimp [d]; omega
      rw [hsub_eq] at hconn_iff
      let s : Set (Fin m) := (N_i : Set (Fin m))
      have hs_lt : s.encard < (ℓ : ℕ∞) := by
        rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt]; exact hlt
      have hcard_ins : (insert i N_i).card < m := by
        calc (insert i N_i).card ≤ N_i.card + 1 := Finset.card_insert_le i N_i
          _ ≤ ℓ := hlt
          _ < m := hℓ_lt_m
      obtain ⟨w, hw_not⟩ : ∃ w : Fin m, w ∉ insert i N_i := by
        by_contra hall; push Not at hall
        have heq : insert i N_i = Finset.univ :=
          Finset.ext fun x ↦ ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ hall x⟩
        rw [heq, Finset.card_fin] at hcard_ins; omega
      have hi_s : i ∉ s := fun hi ↦ (lineGraph H).loopless.irrefl i (Finset.mem_filter.mp hi).2
      have hw_ne_i : w ≠ i := fun h ↦ hw_not (h ▸ Finset.mem_insert_self i N_i)
      have hw_s : w ∉ s := fun hw ↦ hw_not (Finset.mem_insert_of_mem hw)
      obtain ⟨p⟩ := hconn_iff.2 hs_lt ⟨i, hi_s⟩ ⟨w, hw_s⟩
      cases p with
      | nil => exact hw_ne_i rfl
      | @cons _ u _ hadj _ =>
        exact u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, hadj⟩)
    let M_i : Finset (Fin m) := Finset.univ.filter fun j ↦ j ≠ i ∧ ¬ (lineGraph H).Adj i j
    have hdisj : Disjoint N_i M_i := Finset.disjoint_left.mpr fun j hj1 hj2 ↦
      (Finset.mem_filter.mp hj2).2.2 (Finset.mem_filter.mp hj1).2
    have hunion : N_i ∪ M_i = Finset.univ.erase i := by
      ext j; simp only [Finset.mem_union, N_i, M_i, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro (h | ⟨hne, _⟩)
        · exact ⟨h.ne', trivial⟩
        · exact ⟨hne, trivial⟩
      · rintro ⟨hne, _⟩
        by_cases h : (lineGraph H).Adj i j
        · exact .inl h
        · exact .inr ⟨hne, h⟩
    have hsum_card : N_i.card + M_i.card = m - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    have hsub : nonNbrPrefix H i ⊆ M_i := fun j hj ↦ by
      obtain ⟨_, hlt, hna⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt.ne, mt (lineGraph H).adj_symm hna⟩
    calc (nonNbrPrefix H i).card ≤ M_i.card := Finset.card_le_card hsub
      _ ≤ d := by dsimp [d]; omega
  obtain ⟨a, ha⟩ :=
    PaperLib.SimpleGraph.lovasz_saks_schrijver_orthogonal_rep (lineGraph H) hd1 hd_le_m hLG_conn
  have hscale_step : ∀ t : ℕ, ∀ i : Fin m, i.1 < t →
      ∃ c_i : ℝ, c_i ≠ 0 ∧ gramProjStep H a t i = c_i • a i := by
    intro t
    induction t with
    | zero => intro i hi; omega
    | succ t ih =>
      intro i hit
      dsimp only [gramProjStep]
      split_ifs with ht
      · by_cases hji : i = ⟨t, ht⟩
        · subst hji
          simp only [Function.update_self]
          set i₀ : Fin m := ⟨t, ht⟩
          set B : Matrix {j : Fin m // j ∈ nonNbrPrefix H i₀} (Fin d) ℝ :=
            Matrix.of fun j r ↦ gramProjStep H a t j.1 r
          set G_mat := B * B.transpose
          have hj_scale : ∀ j : {j : Fin m // j ∈ nonNbrPrefix H i₀},
              ∃ cj : ℝ, cj ≠ 0 ∧ gramProjStep H a t j.1 = cj • a j.1 := fun j ↦
            ih j.1 (Finset.mem_filter.mp j.2).2.1
          choose cj hcj_ne hcj_eq using hj_scale
          have hli_B : LinearIndependent ℝ (fun j : {j : Fin m // j ∈ nonNbrPrefix H i₀} ↦
              gramProjStep H a t j.1) := by
            have hli_a := ha.generalPosition (nonNbrPrefix H i₀) (hnonNbr_card i₀)
            rw [linearIndependent_iff'] at hli_a ⊢
            intro s g hg j hj
            have hg' : ∑ x ∈ s, (g x * cj x) • a x.1 = 0 := by
              calc ∑ x ∈ s, (g x * cj x) • a x.1
                  = ∑ x ∈ s, g x • (cj x • a x.1) :=
                    Finset.sum_congr rfl fun x _ ↦ mul_smul _ _ _
                _ = ∑ x ∈ s, g x • gramProjStep H a t x.1 :=
                    Finset.sum_congr rfl fun x _ ↦ by rw [← hcj_eq x]
                _ = 0 := hg
            exact (mul_eq_zero.mp (hli_a s (fun x ↦ g x * cj x) hg' j hj)).resolve_right (hcj_ne j)
          have hG_det : G_mat.det ≠ 0 := by
            intro hdet0
            obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
            have hnorm0 : dotProduct (B.transpose *ᵥ w) (B.transpose *ᵥ w) = 0 := by
              have hid : dotProduct (B.transpose *ᵥ w) (B.transpose *ᵥ w) =
                  dotProduct w (G_mat *ᵥ w) := by
                simp only [G_mat, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
                  Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j' _ ↦
                  Finset.sum_congr rfl fun r _ ↦ by ring
              rw [hid, hw0, dotProduct_zero]
            have hBTw_zero : ∑ j : {j : Fin m // j ∈ nonNbrPrefix H i₀},
                w j • gramProjStep H a t j.1 = 0 := by
              funext r
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
              have hsq_sum : ∑ s : Fin d, ((B.transpose *ᵥ w) s) ^ 2 = 0 := by
                simpa [dotProduct, sq] using hnorm0
              have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sq_nonneg _).mp hsq_sum
                r (Finset.mem_univ r)
              have hval0 : (B.transpose *ᵥ w) r = 0 := sq_eq_zero_iff.mp hs0
              simpa [B, Matrix.mulVec, dotProduct, mul_comm] using hval0
            have hw_all0 := (linearIndependent_iff'.mp hli_B) Finset.univ w hBTw_zero
            exact hw_ne (funext fun j ↦ hw_all0 j (Finset.mem_univ j))
          have hBa0 : B *ᵥ a i₀ = 0 := by
            funext j
            obtain ⟨hj_lt, hna⟩ := (Finset.mem_filter.mp j.2).2
            have horth := ha.orthogonal hj_lt.ne hna
            have hrow : (fun r ↦ B j r) = cj j • a j.1 := hcj_eq j
            change dotProduct (fun r ↦ B j r) (a i₀) = 0
            rw [hrow, smul_dotProduct, horth, smul_zero]
          refine ⟨G_mat.det, hG_det, ?_⟩
          rw [hBa0, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]
        · rw [Function.update_of_ne hji]
          exact ih i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hit) (fun h ↦ hji (Fin.ext h)))
      · exact ih i (by omega)
  let detEmb (e : Fin d ↪ Fin m) (f : Fin m → Fin d → ℝ) : ℝ :=
    (Matrix.of fun r s : Fin d ↦ gramProj H f (e r) s).det
  have hdetEmb_cont : ∀ e : Fin d ↪ Fin m, Continuous (detEmb e) := fun e ↦
    continuous_matrix_det fun r s ↦ continuous_gramProjStep H m (e r) s
  have hdetEmb_a : ∀ e : Fin d ↪ Fin m, detEmb e a ≠ 0 := by
    intro e hdet0
    obtain ⟨w, hw_ne, hw0⟩ :=
      Matrix.exists_mulVec_eq_zero_iff.mpr ((Matrix.det_transpose _).trans hdet0)
    let S_e : Finset (Fin m) := Finset.univ.map e
    have hSe_card : S_e.card ≤ d := by rw [Finset.card_map, Finset.card_fin]
    have hli_Se := ha.generalPosition S_e hSe_card
    choose ci hci_ne hci_eq using fun r : Fin d ↦ hscale_step m (e r) (e r).2
    let embS : Fin d ↪ S_e :=
      ⟨fun r ↦ ⟨e r, Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩,
       fun r₁ r₂ h ↦ e.injective (Subtype.mk.inj h)⟩
    have hli_d : LinearIndependent ℝ (fun r : Fin d ↦ a (e r)) := hli_Se.comp embS embS.injective
    have hlin0 : ∑ r : Fin d, (w r * ci r) • a (e r) = 0 := by
      funext s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hws := congrFun hw0 s
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Pi.zero_apply] at hws
      rw [← hws]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h1 := congrFun (hci_eq r) s
      dsimp [gramProj] at *; rw [h1]; ring
    have hw_zero := (linearIndependent_iff'.mp hli_d) Finset.univ (fun r ↦ w r * ci r) hlin0
    exact hw_ne (funext fun r ↦
      (mul_eq_zero.mp (hw_zero r (Finset.mem_univ r))).resolve_right (hci_ne r))
  let q_seq (n : ℕ) (i : Fin m) (r : Fin d) : ℚ :=
    ((⌊a i r * ((n + 1 : ℕ) : ℝ)⌋ : ℤ) : ℚ) / ((n + 1 : ℕ) : ℚ)
  let r_seq (n : ℕ) : Fin m → Fin d → ℝ := fun i r ↦ (q_seq n i r : ℝ)
  have htend_r : Filter.Tendsto r_seq Filter.atTop (nhds a) := by
    rw [tendsto_pi_nhds]
    intro i; rw [tendsto_pi_nhds]; intro r
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hcast : r_seq n i r = ((⌊a i r * ((n + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      dsimp [r_seq, q_seq]; push_cast; rfl
    have hle1 := Int.floor_le (a i r * ((n + 1 : ℕ) : ℝ))
    have hlt2 := Int.lt_floor_add_one (a i r * ((n + 1 : ℕ) : ℝ))
    have hdiff_nn : 0 ≤ a i r - r_seq n i r := by
      rw [hcast, sub_nonneg, div_le_iff₀ hn1_pos]; exact hle1
    have hdiff_le : a i r - r_seq n i r < 1 / ((n + 1 : ℕ) : ℝ) := by
      have hdiv : a i r - ((⌊a i r * ((n + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ) =
          (a i r * ((n + 1 : ℕ) : ℝ) - ((⌊a i r * ((n + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ)) /
            ((n + 1 : ℕ) : ℝ) := by field_simp
      rw [hcast, hdiv, div_lt_div_iff_of_pos_right hn1_pos]; linarith
    have h1n_lt : 1 / ((n + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ hn1_pos]
      have hmul := mul_lt_mul_of_pos_right hN hε
      field_simp at hmul
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; nlinarith
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hdiff_nn]
    exact hdiff_le.trans h1n_lt
  have hev_all : ∀ᶠ n : ℕ in Filter.atTop, ∀ e : Fin d ↪ Fin m, detEmb e (r_seq n) ≠ 0 :=
    Filter.eventually_all.mpr fun e ↦
      ((hdetEmb_cont e).tendsto a |>.comp htend_r).eventually_ne (hdetEmb_a e)
  obtain ⟨n₀, hn₀⟩ := hev_all.exists
  set z_Q : Fin m → Fin d → ℚ := gramProj H (q_seq n₀)
  set D_den : ℕ := ∏ i : Fin m, ∏ r : Fin d, (z_Q i r).den
  have hD_pos : 1 ≤ D_den :=
    Finset.prod_pos fun i _ ↦ Finset.prod_pos fun r _ ↦ (z_Q i r).den_pos
  have hint : ∀ (i : Fin m) (r : Fin d), ∃ z : ℤ, (z : ℚ) = (D_den : ℚ) * z_Q i r := by
    intro i r
    have hdvd1 : (z_Q i r).den ∣ ∏ s : Fin d, (z_Q i s).den :=
      Finset.dvd_prod_of_mem (fun s : Fin d ↦ (z_Q i s).den) (Finset.mem_univ r)
    have hdvd2 : (∏ s : Fin d, (z_Q i s).den) ∣ D_den :=
      Finset.dvd_prod_of_mem (fun x : Fin m ↦ ∏ s : Fin d, (z_Q x s).den) (Finset.mem_univ i)
    obtain ⟨q_quo, hq_quo⟩ := hdvd1.trans hdvd2
    refine ⟨(z_Q i r).num * (q_quo : ℤ), ?_⟩
    push_cast
    rw [hq_quo]; push_cast
    calc ((z_Q i r).num : ℚ) * (q_quo : ℚ)
        = (z_Q i r * ((z_Q i r).den : ℚ)) * (q_quo : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (((z_Q i r).den : ℚ) * (q_quo : ℚ)) * z_Q i r := by ring
  choose c hc_eq using hint
  have hc_real : ∀ (i : Fin m) (r : Fin d),
      (c i r : ℝ) = (D_den : ℝ) * gramProj H (r_seq n₀) i r := by
    intro i r
    have hq := congrArg (Rat.castHom ℝ) (hc_eq i r)
    simp only [map_intCast, map_mul, map_natCast] at hq
    rw [hq]; congr 1
    exact map_gramProjStep H (Rat.castHom ℝ) (q_seq n₀) m i r
  refine ⟨hd1, c, ⟨?_, ?_⟩⟩
  · intro u v huv hna
    have horth_R := gramProj_isOrthogonalRep H (r_seq n₀) huv hna
    apply Int.cast_injective (α := ℝ)
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_zero, hc_real]
    calc ∑ r : Fin d, ((D_den : ℝ) * gramProj H (r_seq n₀) u r) *
            ((D_den : ℝ) * gramProj H (r_seq n₀) v r)
        = (D_den : ℝ) ^ 2 * dotProduct (gramProj H (r_seq n₀) u) (gramProj H (r_seq n₀) v) := by
          rw [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = 0 := by rw [horth_R, mul_zero]
  · intro S hS_card
    obtain ⟨T, hST, hT_card⟩ := Finset.exists_superset_card_eq hS_card hd_le_m
    let equivT : {x : Fin m // x ∈ T} ≃ Fin d :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT_card])
    let eT : Fin d ↪ Fin m := equivT.symm.toEmbedding.trans (Function.Embedding.subtype _)
    have hdet_nz : detEmb eT (r_seq n₀) ≠ 0 := hn₀ eT
    have hli_eT : LinearIndependent ℝ (fun r : Fin d ↦ fun s ↦ (c (eT r) s : ℝ)) := by
      rw [linearIndependent_iff']
      intro u g hg r hr
      let M_sub : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b ↦ gramProj H (r_seq n₀) (eT a) b
      have hM_det : M_sub.transpose.det ≠ 0 := (Matrix.det_transpose M_sub).trans_ne hdet_nz
      let w : Fin d → ℝ := fun a ↦ if a ∈ u then g a * (D_den : ℝ) else 0
      have hw0 : M_sub.transpose *ᵥ w = 0 := by
        funext b
        have hb := congrFun hg b
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hc_real] at hb
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M_sub, Matrix.of_apply,
          w, Pi.zero_apply, mul_ite, mul_zero, ← Finset.sum_filter]
        have hfilt : Finset.univ.filter (· ∈ u) = u := by ext a; simp
        rw [hfilt, ← hb]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      have hw_all0 : w = 0 := by
        by_contra hne
        exact hM_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hne, hw0⟩)
      have hwr : g r * (D_den : ℝ) = 0 := by simpa [w, hr] using congrFun hw_all0 r
      exact (mul_eq_zero.mp hwr).resolve_right (by positivity)
    let inclS : S → Fin d := fun v ↦ equivT ⟨v.1, hST v.2⟩
    have hincl_inj : Function.Injective inclS := fun v₁ v₂ h ↦ by
      have h1 := equivT.injective h
      exact Subtype.ext (Subtype.mk.inj h1)
    have heT_incl : ∀ v : S, eT (inclS v) = v.1 := fun v ↦ by
      simp [eT, inclS]
    have hli_S_R : LinearIndependent ℝ (fun v : S ↦ fun s ↦ (c v.1 s : ℝ)) := by
      have hcomp := hli_eT.comp inclS hincl_inj
      simpa [Function.comp_def, heT_incl] using hcomp
    rw [linearIndependent_iff'] at hli_S_R ⊢
    intro u g hg v hv
    have hg_R : ∑ x ∈ u, (g x : ℝ) • (fun s : Fin d ↦ (c x.1 s : ℝ)) = 0 := by
      funext s
      have hs := congrFun hg s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs ⊢
      exact_mod_cast hs
    exact Int.cast_eq_zero.mp (hli_S_R u (fun x ↦ (g x : ℝ)) hg_R v hv)

/-! ### Lemma B.3 (`lem:tree-diagonal`): Spanning-Tree Diagonal Restriction -/

private theorem subsetGhzArray_singleton_le_one {F : Type*} [Field F] {k : ℕ}
    (v₀ : Fin k) {q : ℕ} (hq : 0 < q) :
    ofArray (subsetGhzArray (F := F) k {v₀} q hq) ≤ (1 : TensorSemiring k F) := by
  have h1 : (1 : TensorSemiring k F) = ofArray (diagArray k 1 Nat.one_pos) :=
    PaperLib.TensorSemiring.diagTensor_pos Nat.one_pos
  rw [h1]
  refine PaperLib.TensorSemiring.ofArray_le_ofArray_of_restrictsTo ?_
  refine ⟨fun _ ↦ Matrix.of fun _ _ ↦ 1, ?_⟩
  apply applyLocal_eq_of_entry
  intro j
  have hall : ∀ d ∈ ({v₀} : Finset (Fin k)), (j d).1 = (j v₀).1 := by
    intro d hd; rw [Finset.mem_singleton.mp hd]
  rw [subsetGhzArray_entry_eq_ite (Finset.mem_singleton_self v₀) hq, ifPos hall]
  change ∑ i : (∀ d : Fin k, Fin ((diagArray (R := F) k 1 Nat.one_pos).dims d)), _ = 1
  rw [Finset.sum_eq_single (fun _ ↦ ⟨0, Nat.one_pos⟩)]
  · have hdiag1 : (diagArray (R := F) k 1 Nat.one_pos).entry (fun _ ↦ ⟨0, Nat.one_pos⟩) = 1 :=
      PaperLib.TensorArray.diagArray_one_entry k _
    rw [hdiag1, one_mul]
    exact Finset.prod_eq_one fun _ _ ↦ rfl
  · intro i _ hne
    exact absurd (funext fun d ↦ Fin.eq_zero (i d)) hne
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem one_le_prod_tensor {F : Type*} [Field F] {k : ℕ} [Fact (2 ≤ k)] {ι : Type*}
    (s : Finset ι) {f : ι → TensorSemiring k F} (hf : ∀ i ∈ s, (1 : TensorSemiring k F) ≤ f i) :
    (1 : TensorSemiring k F) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    simpa using PaperLib.StrassenPreorder.mul_le_mul
      (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Lemma B.3 (`lem:tree-diagonal`)**: for every finite connected loopless multigraph `H` on
`k ≥ 2` vertices and every integer `q ≥ 2`, `(q : TensorSemiring k F) ≤ multigraphTensor F H q`. -/
theorem lem_tree_diagonal (F : Type*) [Field F] {k m : ℕ} [Fact (2 ≤ k)]
    (H : LooplessMultigraph k m) (hconn : H.Connected) {q : ℕ} (hq : 2 ≤ q) :
    have : NeZero k := ⟨by have : 2 ≤ k := Fact.out; omega⟩
    (q : TensorSemiring k F) ≤ multigraphTensor F H q := by
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  have hq_pos : 0 < q := by omega
  let v_root : Fin k := ⟨0, by omega⟩
  have hgrow : ∀ (rem : ℕ) (U : Finset (Fin k)) (used : Finset (Fin m)),
      v_root ∈ U → k - U.card ≤ rem →
      (∀ e ∈ used, H.src e ∈ U ∧ H.dst e ∈ U) →
      ofArray (subsetGhzArray (F := F) k U q hq_pos) ≤
        ∏ e ∈ used, edgeTensor F k (H.src e) (H.dst e) q →
      ofArray (subsetGhzArray (F := F) k Finset.univ q hq_pos) ≤ multigraphTensor F H q := by
    intro rem
    induction rem with
    | zero =>
      intro U used _ hrem _ hle
      have hcard_eq : U.card = k := by
        have hle_k : U.card ≤ k :=
          (Finset.card_le_card (Finset.subset_univ U)).trans_eq (Fintype.card_fin k)
        omega
      have hU_univ : U = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ U) (by simp [hcard_eq])
      subst hU_univ
      have hrest : (1 : TensorSemiring k F) ≤
          ∏ e ∈ Finset.univ \ used, edgeTensor F k (H.src e) (H.dst e) q :=
        one_le_prod_tensor _ fun e _ ↦
          PaperLib.TensorSemiring.one_le_of_ne_zero (edgeTensor_ne_zero F _ _ hq_pos)
      calc ofArray (subsetGhzArray (F := F) k Finset.univ q hq_pos)
          = ofArray (subsetGhzArray (F := F) k Finset.univ q hq_pos) * 1 := (mul_one _).symm
        _ ≤ (∏ e ∈ used, edgeTensor F k (H.src e) (H.dst e) q) *
              (∏ e ∈ Finset.univ \ used, edgeTensor F k (H.src e) (H.dst e) q) :=
            PaperLib.StrassenPreorder.mul_le_mul hle hrest
        _ = multigraphTensor F H q := by
            rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ used)]; rfl
    | succ rem ih =>
      intro U used hroot hrem hused hle
      by_cases hU_univ : U = Finset.univ
      · exact ih U used hroot (by subst hU_univ; simp) hused hle
      · have hU_cut : U ∈ properCuts k :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v_root, hroot⟩, hU_univ⟩
        obtain ⟨e₀, hcross⟩ := exists_crossing_edge_of_connected hconn hU_cut
        have he₀_not : e₀ ∉ used := fun hmem ↦ by
          obtain ⟨h1, h2⟩ := hused e₀ hmem
          rcases hcross with ⟨_, hn2⟩ | ⟨hn1, _⟩
          · exact hn2 h2
          · exact hn1 h1
        let U' : Finset (Fin k) := {H.src e₀, H.dst e₀} ∪ U
        have hU'_card : U.card < U'.card := by
          rcases hcross with ⟨_, hn2⟩ | ⟨hn1, _⟩
          · exact Finset.card_lt_card <|
              (Finset.ssubset_iff_of_subset Finset.subset_union_right).mpr
                ⟨H.dst e₀, Finset.mem_union_left _ (Finset.mem_insert_of_mem
                  (Finset.mem_singleton_self _)), hn2⟩
          · exact Finset.card_lt_card <|
              (Finset.ssubset_iff_of_subset Finset.subset_union_right).mpr
                ⟨H.src e₀, Finset.mem_union_left _ (Finset.mem_insert_self _ _), hn1⟩
        let v₀ : Fin k := if H.src e₀ ∈ U then H.src e₀ else H.dst e₀
        have hv₀_edge : v₀ ∈ ({H.src e₀, H.dst e₀} : Finset (Fin k)) := by
          dsimp [v₀]; split_ifs <;> simp
        have hv₀_U : v₀ ∈ U := by
          dsimp [v₀]; split_ifs with h1
          · exact h1
          · rcases hcross with ⟨hs1, _⟩ | ⟨_, hd2⟩
            · exact absurd hs1 h1
            · exact hd2
        have hmerge := PaperLib.TensorSemiring.ofArray_le_ofArray_of_restrictsTo
          (subsetGhzArray_union_restrictsTo (F := F) hv₀_edge hv₀_U hq_pos)
        have hedge_eq : PaperLib.TensorSemiring.ofArray
            (subsetGhzArray (F := F) k {H.src e₀, H.dst e₀} q hq_pos) =
            edgeTensor F k (H.src e₀) (H.dst e₀) q := (edgeTensor_pos F k _ _ hq_pos).symm
        rw [PaperLib.TensorSemiring.ofArray_kroneckerMul, hedge_eq] at hmerge
        have hle' : ofArray (subsetGhzArray (F := F) k U' q hq_pos) ≤
            ∏ e ∈ insert e₀ used, edgeTensor F k (H.src e) (H.dst e) q := by
          rw [Finset.prod_insert he₀_not]
          exact hmerge.trans (PaperLib.StrassenPreorder.mul_le_mul_left hle _)
        refine ih U' (insert e₀ used) (Finset.mem_union_right _ hroot) (by omega) ?_ hle'
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he_old
        · exact ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _),
            Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
        · obtain ⟨h1, h2⟩ := hused e he_old
          exact ⟨Finset.mem_union_right _ h1, Finset.mem_union_right _ h2⟩
  have hbase : ofArray (subsetGhzArray (F := F) k {v_root} q hq_pos) ≤
      ∏ e ∈ (∅ : Finset (Fin m)), edgeTensor F k (H.src e) (H.dst e) q := by
    rw [Finset.prod_empty]
    exact subsetGhzArray_singleton_le_one v_root hq_pos
  have huniv := hgrow k {v_root} ∅ (Finset.mem_singleton_self _) (by omega)
    (fun _ h ↦ False.elim (Finset.notMem_empty _ h)) hbase
  have hq_eq : (q : TensorSemiring k F) = ofArray (subsetGhzArray k Finset.univ q hq_pos) := by
    rw [PaperLib.TensorSemiring.natCast_eq_diagTensor,
      PaperLib.TensorSemiring.diagTensor_pos hq_pos]
    exact (PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv
      (subsetGhzArray_univ_eq_diagArray k hq_pos)).symm
  rwa [← hq_eq] at huniv

end Papers.arxiv_2610_34273
