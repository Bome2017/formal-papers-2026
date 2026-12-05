module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Harlander, Maizie Quatrone, "Circuit
   Decomposition for Triangulations of Surfaces", arXiv:2609.02701v1,
   https://arxiv.org/abs/2609.02701v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.SurfaceMappingClass.WalkHomotopy
public import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
public import Mathlib.GroupTheory.Abelianization.Defs
public import Papers.arxiv_2609_02701.Defs

/-!
# Combinatorial Fundamental Group, Closed-Walk Angles, and the $\theta$ Homomorphism

Formalization of Section 2 ("Fundamental group, orientations, and angles") of Jens Harlander and
Maizie Quatrone, *Circuit Decompositions for Triangulations of Surfaces* (`arXiv:2609.02701`),
in Lean 4 under standard Lean axioms:

- Closed edge paths $P(K, v_0)$, triangular $2$-cell boundary walks `triangleCell K`, combinatorial
  $\pi_1(K, v_0)$ (`combPi1 K v₀`), and equivalence between canceling-pair/triangle-rerouting moves
  and `SimpleGraph.Walk.RelHomotopic (triangleCell K)`.
- Closed-walk interior angle sums `closedWalkAngle` and `closedWalkAngleMod3`, cyclic shift
  invariance, concatenation additivity modulo valency and modulo $3$, and reversal negation.
- Homotopy invariance and the group homomorphism `thetaHom` on $\pi_1(S, v_0)$ for $3$-divisible
  oriented closed surface triangulations (Theorem 2), plus its abelianization factorization
  `thetaAbelianizationHom` via `Abelianization.lift`.

## Main declarations

- `ClosedEdgePath`, `triangleCell`, `combPi1`, `EdgePathHomotopic`,
  `relHomotopic_reroute_triangle`, `edgePathHomotopic_cell`, `edgePathHomotopic_iff_relHomotopic`.
- `closedWalkAngle`, `closedWalkAngleMod3`, `closedWalkAngle_append_comm`,
  `closedWalkAngle_append_mod_valency`, `closedWalkAngleMod3_append`, `closedWalkAngleMod3_reverse`.
- `closedWalkAngleMod3_of_relHomotopic`, `thetaHom`, `thetaAbelianizationHom`,
  `thetaHom_eq_one_of_mem_commutator`.

## Source correspondence

- Closed paths $P(K, v_0)$, canceling pairs, triangle rerouting, and $\pi_1(K, v_0)$
  (`main.tex`, lines 81--90): `ClosedEdgePath`, `triangleCell`,
  `combPi1`, `EdgePathHomotopic`, `edgePathHomotopic_iff_relHomotopic`.
- Closed-path angle sum $\theta(p)$ (`main.tex`, lines 97--98):
  `closedWalkAngle`, `closedWalkAngleMod3`, `closedWalkAngleMod3_append`,
  `closedWalkAngleMod3_reverse`.
- Theorem 2 and $H_1$ factorization (`main.tex`, lines 99--140):
  `closedWalkAngleMod3_of_relHomotopic`, `thetaHom`, `thetaAbelianizationHom`.

## Formalization notes

- In `main.tex` (line 98), $\theta(pp') = \theta(p) + \theta(p')$
  for $p, p' \in P(S, v_0)$ holds modulo $\mathrm{val}_2(v_0)$
  (`closedWalkAngle_append_mod_valency`) and modulo $3$ when $3 \mid \mathrm{val}_2(v_0)$
  (`closedWalkAngleMod3_append`), matching $\theta(pp') \equiv \theta(p) + \theta(p') \pmod 3$ on
  line 135.
-/

public section

namespace Papers.arxiv_2609_02701

open AbstractSimplicialComplex SimpleGraph

/-! ### 1. Closed Edge Paths, Triangle $2$-Cells, and Combinatorial $\pi_1(K, v_0)$ -/

section CombinatorialHomotopy

variable {ι : Type*}

/-- Closed edge paths $P(K, v_0)$ in the $1$-skeleton of `K` based at `v₀`, including `.nil`. -/
abbrev ClosedEdgePath (K : AbstractSimplicialComplex ι) (v₀ : ι) : Type _ :=
  K.oneSkeleton.Walk v₀ v₀

/-- Triangular $2$-cells of `K`: $3$-step closed walks `u → v → w → u` spanning `{u, v, w} ∈ K`. -/
inductive triangleCell (K : AbstractSimplicialComplex ι) :
    ∀ {u : ι}, K.oneSkeleton.Walk u u → Prop
  /-- A $3$-step closed walk around a $2$-simplex `{u, v, w}` of `K`. -/
  | mk {u v w : ι} (huv : K.oneSkeleton.Adj u v) (hvw : K.oneSkeleton.Adj v w)
      (hwu : K.oneSkeleton.Adj w u) (hmem : ∃ σ ∈ K, (σ : Set ι) = {u, v, w}) :
      triangleCell K (.cons huv (.cons hvw (.cons hwu .nil)))

theorem triangleCell_iff {K : AbstractSimplicialComplex ι} {u : ι} {c : K.oneSkeleton.Walk u u} :
    triangleCell K c ↔
      ∃ (v w : ι) (huv : K.oneSkeleton.Adj u v) (hvw : K.oneSkeleton.Adj v w)
        (hwu : K.oneSkeleton.Adj w u),
        (∃ σ ∈ K, (σ : Set ι) = {u, v, w}) ∧ c = .cons huv (.cons hvw (.cons hwu .nil)) :=
  ⟨fun ⟨huv, hvw, hwu, hmem⟩ ↦ ⟨_, _, huv, hvw, hwu, hmem, rfl⟩,
   fun ⟨_, _, huv, hvw, hwu, hmem, hc⟩ ↦ hc ▸ .mk huv hvw hwu hmem⟩

/-- Smart constructor for `triangleCell` from membership of `{u, v, w} : Finset ι` in `K`. -/
theorem triangleCell_of_mem [DecidableEq ι] {K : AbstractSimplicialComplex ι} {u v w : ι}
    (huv : K.oneSkeleton.Adj u v) (hvw : K.oneSkeleton.Adj v w) (hwu : K.oneSkeleton.Adj w u)
    (hmem : ({u, v, w} : Finset ι) ∈ K) :
    triangleCell K (.cons huv (.cons hvw (.cons hwu .nil))) :=
  .mk huv hvw hwu ⟨{u, v, w}, hmem, by simp⟩

@[simp, grind =]
theorem triangleCell_cons_cons_cons_nil_iff [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {u v w : ι} (huv : K.oneSkeleton.Adj u v) (hvw : K.oneSkeleton.Adj v w)
    (hwu : K.oneSkeleton.Adj w u) :
    triangleCell K (.cons huv (.cons hvw (.cons hwu .nil))) ↔ ({u, v, w} : Finset ι) ∈ K := by
  refine ⟨fun hc ↦ ?_, triangleCell_of_mem huv hvw hwu⟩
  obtain ⟨v', w', _, _, _, ⟨σ, hσK, hσset⟩, heq⟩ := triangleCell_iff.mp hc
  have hsup := congrArg Walk.support heq
  simp only [Walk.support_cons, Walk.support_nil, List.cons.injEq, and_true] at hsup
  rcases hsup with ⟨-, rfl, rfl⟩
  exact (Finset.coe_inj.mp (by simpa using hσset) : σ = {u, v, w}) ▸ hσK

/-- Combinatorial fundamental group $\pi_1(K, v_0)$ modulo backtracks and triangular $2$-cells. -/
abbrev combPi1 (K : AbstractSimplicialComplex ι) (v₀ : ι) : Type _ :=
  SimpleGraph.RelFundamentalGroup K.oneSkeleton (triangleCell K) v₀

/-- Combinatorial homotopy of edge walks in `K.oneSkeleton` generated by inserting/deleting
canceling edge pairs `[x, y][y, x]` and rerouting `[u, v] ↔ [u, w][w, v]` across `{u, v, w} ∈ K`. -/
inductive EdgePathHomotopic (K : AbstractSimplicialComplex ι) {s t : ι} :
    K.oneSkeleton.Walk s t → K.oneSkeleton.Walk s t → Prop
  /-- Reflexivity of edge-path homotopy. -/
  | refl (w : K.oneSkeleton.Walk s t) : EdgePathHomotopic K w w
  /-- Symmetry of edge-path homotopy (giving canceling-pair insertion and `[u, w][w, v] → [u, v]`).
  -/
  | symm {w₁ w₂ : K.oneSkeleton.Walk s t} :
      EdgePathHomotopic K w₁ w₂ → EdgePathHomotopic K w₂ w₁
  /-- Transitivity of edge-path homotopy. -/
  | trans {w₁ w₂ w₃ : K.oneSkeleton.Walk s t} :
      EdgePathHomotopic K w₁ w₂ → EdgePathHomotopic K w₂ w₃ → EdgePathHomotopic K w₁ w₃
  /-- Deletion of a canceling edge pair `[x, y][y, x]` inside a walk. -/
  | cancel_pair {x y : ι} (p : K.oneSkeleton.Walk s x) (hxy : K.oneSkeleton.Adj x y)
      (q : K.oneSkeleton.Walk x t) :
      EdgePathHomotopic K (p.append (.cons hxy (.cons hxy.symm q))) (p.append q)
  /-- Rerouting an edge `[u, v]` to `[u, w][w, v]` across a $2$-simplex `{u, v, w}` of `K`. -/
  | reroute_triangle {u v w : ι} (p : K.oneSkeleton.Walk s u) (huv : K.oneSkeleton.Adj u v)
      (huw : K.oneSkeleton.Adj u w) (hwv : K.oneSkeleton.Adj w v)
      (hmem : ∃ σ ∈ K, (σ : Set ι) = {u, v, w}) (q : K.oneSkeleton.Walk v t) :
      EdgePathHomotopic K (p.append (.cons huv q)) (p.append (.cons huw (.cons hwv q)))

/-- `EdgePathHomotopic` is an equivalence relation on walks with fixed endpoints. -/
theorem edgePathHomotopic_equivalence (K : AbstractSimplicialComplex ι) (s t : ι) :
    Equivalence (EdgePathHomotopic K (s := s) (t := t)) :=
  ⟨EdgePathHomotopic.refl, EdgePathHomotopic.symm, EdgePathHomotopic.trans⟩

/-- Rerouting `[u, v]` to `[u, w][w, v]` across `{u, v, w} ∈ K` implies `RelHomotopic`. -/
theorem relHomotopic_reroute_triangle {K : AbstractSimplicialComplex ι} {s t u v w : ι}
    (p : K.oneSkeleton.Walk s u) (huv : K.oneSkeleton.Adj u v) (huw : K.oneSkeleton.Adj u w)
    (hwv : K.oneSkeleton.Adj w v) (hmem : ∃ σ ∈ K, (σ : Set ι) = {u, v, w})
    (q : K.oneSkeleton.Walk v t) :
    (p.append (.cons huv q)).RelHomotopic (triangleCell K)
      (p.append (.cons huw (.cons hwv q))) := by
  obtain ⟨σ, hσK, hσ⟩ := hmem
  have hmem' : ∃ τ ∈ K, (τ : Set ι) = {u, w, v} := ⟨σ, hσK, hσ.trans (by ext x; simp; tauto)⟩
  let c : K.oneSkeleton.Walk u u := .cons huw (.cons hwv (.cons huv.symm .nil))
  have hcell := (Walk.RelHomotopic.cell p (.mk huw hwv huv.symm hmem' : triangleCell K c)
    (.cons huv q)).symm
  have heq : p.append (c.append (.cons huv q)) =
      (p.append (.cons huw (.cons hwv .nil))).append (.cons huv.symm (.cons huv q)) := by
    rw [← Walk.append_assoc]; rfl
  have hbt := Walk.RelHomotopic.cancel_backtrack (C := triangleCell K)
    (p.append (.cons huw (.cons hwv .nil))) huv.symm q
  have hgoal := hcell.trans (heq ▸ hbt)
  rwa [← Walk.append_assoc] at hgoal

/-- Canceling `triangleCell K c` reduces to reverse triangle rerouting plus pair cancellation. -/
theorem edgePathHomotopic_cell {K : AbstractSimplicialComplex ι} {s t x : ι}
    (p : K.oneSkeleton.Walk s x) {c : K.oneSkeleton.Walk x x} (hc : triangleCell K c)
    (q : K.oneSkeleton.Walk x t) :
    EdgePathHomotopic K (p.append (c.append q)) (p.append q) := by
  obtain ⟨v, w, huv, hvw, hwu, ⟨σ, hσK, hσ⟩, rfl⟩ := triangleCell_iff.mp hc
  have hmem' : ∃ τ ∈ K, (τ : Set ι) = {x, w, v} := ⟨σ, hσK, hσ.trans (by ext z; simp; tauto)⟩
  exact (EdgePathHomotopic.reroute_triangle p hwu.symm huv hvw hmem' (.cons hwu q)).symm.trans
    (EdgePathHomotopic.cancel_pair p hwu.symm q)

/-- Equivalence between `EdgePathHomotopic K` and `SimpleGraph.Walk.RelHomotopic (triangleCell K)`.
-/
theorem edgePathHomotopic_iff_relHomotopic {K : AbstractSimplicialComplex ι} {s t : ι}
    {w₁ w₂ : K.oneSkeleton.Walk s t} :
    EdgePathHomotopic K w₁ w₂ ↔ w₁.RelHomotopic (triangleCell K) w₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl w => exact .refl w | symm _ ih => exact ih.symm | trans _ _ h₁ h₂ => exact h₁.trans h₂
    | cancel_pair p hxy q => exact .cancel_backtrack p hxy q
    | reroute_triangle p huv huw hwv hmem q =>
      exact relHomotopic_reroute_triangle p huv huw hwv hmem q
  · induction h with
    | refl w => exact .refl w | symm _ ih => exact ih.symm | trans _ _ h₁ h₂ => exact h₁.trans h₂
    | cancel_backtrack p hxy q => exact .cancel_pair p hxy q
    | cell p hc q => exact edgePathHomotopic_cell p hc q

/-- Equality in `combPi1 K v₀` coincides with `EdgePathHomotopic K` on closed edge paths. -/
theorem combPi1_mk_eq_mk_iff_edgePathHomotopic {K : AbstractSimplicialComplex ι} {v₀ : ι}
    {p₁ p₂ : ClosedEdgePath K v₀} :
    (RelHomotopyClass.mk (C := triangleCell K) p₁ : combPi1 K v₀) =
        RelHomotopyClass.mk (C := triangleCell K) p₂ ↔ EdgePathHomotopic K p₁ p₂ := by
  rw [RelHomotopyClass.mk_eq_mk_iff, edgePathHomotopic_iff_relHomotopic]

end CombinatorialHomotopy

/-! ### 2. Closed-Walk Interior Angle Sum and Concatenation / Reversal Identities -/

section ClosedWalkAngles

variable {ι : Type*}

/-- Interior angle sum $\theta(p) = \sum_{i=1}^n \theta(e_i e_{i+1}) \in \mathbb{N}$ of a closed
edge path `p`, including wrap-around from the last edge back to the first edge (`0` on `.nil`). -/
noncomputable def closedWalkAngle (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool)
    {u : ι} (p : K.oneSkeleton.Walk u u) : ℕ :=
  ∑ i : Fin p.length, orientedEdgeAngle K o (p.getVert i.val) (p.getVert (i.val + 1))
    (p.getVert ((i.val + 1) % p.length + 1))

theorem closedWalkAngle_def (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool) {u : ι}
    (p : K.oneSkeleton.Walk u u) :
    closedWalkAngle K o p = ∑ i : Fin p.length, orientedEdgeAngle K o (p.getVert i.val)
      (p.getVert (i.val + 1)) (p.getVert ((i.val + 1) % p.length + 1)) := by rfl

/-- Closed-walk interior angle sum $\theta(p) \bmod 3 \in \mathbb{Z}/3\mathbb{Z}$, summing
`orientedEdgeAngleMod3` over all consecutive edge pairs including wrap-around (`0` on `.nil`). -/
noncomputable def closedWalkAngleMod3 (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool)
    {u : ι} (p : K.oneSkeleton.Walk u u) : ZMod 3 :=
  ∑ i : Fin p.length, orientedEdgeAngleMod3 K o (p.getVert i.val) (p.getVert (i.val + 1))
    (p.getVert ((i.val + 1) % p.length + 1))

theorem closedWalkAngleMod3_def (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool) {u : ι}
    (p : K.oneSkeleton.Walk u u) :
    closedWalkAngleMod3 K o p = ∑ i : Fin p.length, orientedEdgeAngleMod3 K o (p.getVert i.val)
      (p.getVert (i.val + 1)) (p.getVert ((i.val + 1) % p.length + 1)) := by rfl

@[simp, grind =]
theorem closedWalkAngle_nil (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool) (u : ι) :
    closedWalkAngle K o (.nil : K.oneSkeleton.Walk u u) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ i.elim0

@[simp, grind =]
theorem closedWalkAngleMod3_nil (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool) (u : ι) :
    closedWalkAngleMod3 K o (.nil : K.oneSkeleton.Walk u u) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ i.elim0

private def walkInternalSum {G : SimpleGraph ι} {M : Type*} [AddCommMonoid M]
    (f : ι → ι → ι → M) : ∀ {u t : ι}, G.Walk u t → M
  | _, _, .nil => 0
  | _, _, .cons _ .nil => 0
  | u, _, @Walk.cons _ _ _ v _ _ (@Walk.cons _ _ _ w _ hvw q) =>
      f u v w + walkInternalSum f (.cons hvw q)

private lemma walkInternalSum_eq_sum_fin {G : SimpleGraph ι} {M : Type*} [AddCommMonoid M]
    (f : ι → ι → ι → M) : ∀ {u v t : ι} (huv : G.Adj u v) (q : G.Walk v t),
      walkInternalSum f (.cons huv q) = ∑ i : Fin q.length,
        f ((Walk.cons huv q).getVert i.val) ((Walk.cons huv q).getVert (i.val + 1))
          ((Walk.cons huv q).getVert (i.val + 2))
  | _, _, _, _, .nil => (Finset.sum_eq_zero fun i _ ↦ i.elim0).symm
  | u, v, _, huv, @Walk.cons _ _ _ w _ hvw q' => by
    rw [Walk.length_cons, Fin.sum_univ_succ]
    simp only [walkInternalSum, Fin.val_zero, Fin.val_succ]
    have h0 : (Walk.cons huv (Walk.cons hvw q')).getVert 0 = u := rfl
    have h1 : (Walk.cons huv (Walk.cons hvw q')).getVert 1 = v := rfl
    have h2 : (Walk.cons huv (Walk.cons hvw q')).getVert 2 = w := by
      simp [Walk.getVert_cons_succ, Walk.getVert_zero]
    rw [h0, h1, h2, walkInternalSum_eq_sum_fin f hvw q']; congr 1

private lemma closedWalkSum_eq_walkInternalSum_add {G : SimpleGraph ι} {M : Type*}
    [AddCommMonoid M] (f : ι → ι → ι → M) {u : ι} (p : G.Walk u u) (hp : 0 < p.length) :
    (∑ i : Fin p.length,
        f (p.getVert i.val) (p.getVert (i.val + 1)) (p.getVert ((i.val + 1) % p.length + 1))) =
      walkInternalSum f p + f (p.getVert (p.length - 1)) u (p.getVert 1) := by
  rcases p with _ | ⟨huv, q⟩; · simp at hp
  let w : G.Walk u u := .cons huv q
  change (∑ i : Fin (q.length + 1), f (w.getVert i.val) (w.getVert (i.val + 1))
      (w.getVert ((i.val + 1) % (q.length + 1) + 1))) =
    walkInternalSum f w + f (w.getVert q.length) u (w.getVert 1)
  rw [Fin.sum_univ_castSucc]; congr 1
  · rw [walkInternalSum_eq_sum_fin f huv q]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.val_castSucc, Nat.mod_eq_of_lt (by omega : i.val + 1 < q.length + 1)]
  · simp only [Fin.val_last, Nat.mod_self, zero_add]
    rw [show w.getVert (q.length + 1) = u from w.getVert_length]

private lemma walkInternalSum_append {G : SimpleGraph ι} {M : Type*} [AddCommMonoid M]
    (f : ι → ι → ι → M) :
    ∀ {u v t : ι} (w₁ : G.Walk u v) (w₂ : G.Walk v t), 0 < w₁.length → 0 < w₂.length →
      walkInternalSum f (w₁.append w₂) = walkInternalSum f w₁ +
        f (w₁.getVert (w₁.length - 1)) v (w₂.getVert 1) + walkInternalSum f w₂
  | _, _, _, .nil, _, h₁, _ => by simp at h₁
  | _, _, _, .cons _ .nil, w₂, _, h₂ => by
    cases w₂ with | nil => simp at h₂ | cons _ _ => simp [walkInternalSum]
  | u, v, _, @Walk.cons _ _ _ z₁ _ h₁ (@Walk.cons _ _ _ z₂ _ h₁' q₁), w₂, _, h₂ => by
    let q' : G.Walk z₁ v := .cons h₁' q₁
    have hq' : 0 < q'.length := by simp [q']
    change f u z₁ z₂ + walkInternalSum f (q'.append w₂) = (f u z₁ z₂ + walkInternalSum f q') +
      f ((Walk.cons h₁ q').getVert ((Walk.cons h₁ q').length - 1)) v (w₂.getVert 1) +
      walkInternalSum f w₂
    rw [walkInternalSum_append f q' w₂ hq' h₂]
    have hlast : (Walk.cons h₁ q').getVert ((Walk.cons h₁ q').length - 1) =
        q'.getVert (q'.length - 1) := by
      simp only [Walk.length_cons, Nat.add_sub_cancel]; exact q'.getVert_cons h₁ (by omega)
    rw [hlast]; ac_rfl

private lemma getVert_one_append {G : SimpleGraph ι} {u v t : ι} (w₁ : G.Walk u v)
    (w₂ : G.Walk v t) (h₁ : 0 < w₁.length) : (w₁.append w₂).getVert 1 = w₁.getVert 1 := by
  cases w₁ with | nil => simp at h₁ | cons _ _ => simp

private lemma getVert_pred_length_append {G : SimpleGraph ι} :
    ∀ {u v t : ι} (w₁ : G.Walk u v) (w₂ : G.Walk v t), 0 < w₂.length →
      (w₁.append w₂).getVert ((w₁.append w₂).length - 1) = w₂.getVert (w₂.length - 1)
  | _, _, _, .nil, _, _ => by simp
  | _, _, _, .cons h q, w₂, h₂ => by
    have hlen : 0 < (q.append w₂).length := by simp; omega
    simp only [Walk.cons_append, Walk.length_cons, Nat.add_sub_cancel]
    rw [(q.append w₂).getVert_cons h (by omega)]
    exact getVert_pred_length_append q w₂ h₂

private lemma adj_getVert_one {G : SimpleGraph ι} {u v : ι} (w : G.Walk u v) (hw : 0 < w.length) :
    G.Adj u (w.getVert 1) := by cases w with | nil => simp at hw | cons h _ => simpa using h

private lemma adj_getVert_pred_length {G : SimpleGraph ι} :
    ∀ {u v : ι} (w : G.Walk u v), 0 < w.length → G.Adj (w.getVert (w.length - 1)) v
  | _, _, .nil, hw => by simp at hw
  | _, _, .cons h .nil, _ => by simpa using h
  | _, _, .cons h (.cons h' q), _ => by
    let q' := Walk.cons h' q
    have hq' : 0 < q'.length := by simp [q']
    change G.Adj ((Walk.cons h q').getVert ((Walk.cons h q').length - 1)) _
    simp only [Walk.length_cons, Nat.add_sub_cancel]
    rw [q'.getVert_cons h (by omega)]
    exact adj_getVert_pred_length q' hq'

private lemma closedWalkSum_append_of_pos {G : SimpleGraph ι} {M : Type*} [AddCommMonoid M]
    (f : ι → ι → ι → M) {u v : ι} (a : G.Walk u v) (b : G.Walk v u)
    (ha : 0 < a.length) (hb : 0 < b.length) :
    (∑ i : Fin (a.append b).length,
        f ((a.append b).getVert i.val) ((a.append b).getVert (i.val + 1))
          ((a.append b).getVert ((i.val + 1) % (a.append b).length + 1))) =
      walkInternalSum f a + f (a.getVert (a.length - 1)) v (b.getVert 1) +
        walkInternalSum f b + f (b.getVert (b.length - 1)) u (a.getVert 1) := by
  have hab : 0 < (a.append b).length := by simp [Walk.length_append]; omega
  rw [closedWalkSum_eq_walkInternalSum_add f (a.append b) hab, walkInternalSum_append f a b ha hb,
    getVert_one_append a b ha, getVert_pred_length_append a b hb]

private lemma closedWalkSum_append_comm {G : SimpleGraph ι} {M : Type*} [AddCommMonoid M]
    (f : ι → ι → ι → M) {u v : ι} (a : G.Walk u v) (b : G.Walk v u) :
    (∑ i : Fin (a.append b).length,
        f ((a.append b).getVert i.val) ((a.append b).getVert (i.val + 1))
          ((a.append b).getVert ((i.val + 1) % (a.append b).length + 1))) =
      ∑ i : Fin (b.append a).length,
        f ((b.append a).getVert i.val) ((b.append a).getVert (i.val + 1))
          ((b.append a).getVert ((i.val + 1) % (b.append a).length + 1)) := by
  rcases a with _ | ⟨ha, qa⟩; · rw [Walk.nil_append, Walk.append_nil]
  rcases b with _ | ⟨hb, qb⟩; · rw [Walk.append_nil, Walk.nil_append]
  rw [closedWalkSum_append_of_pos f (.cons ha qa) (.cons hb qb) (by simp) (by simp),
    closedWalkSum_append_of_pos f (.cons hb qb) (.cons ha qa) (by simp) (by simp)]
  ac_rfl

/-- Cyclic-shift invariance of `closedWalkAngle` in `ℕ`. -/
theorem closedWalkAngle_append_comm (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool)
    {u v : ι} (a : K.oneSkeleton.Walk u v) (b : K.oneSkeleton.Walk v u) :
    closedWalkAngle K o (a.append b) = closedWalkAngle K o (b.append a) :=
  closedWalkSum_append_comm (orientedEdgeAngle K o) a b

/-- Cyclic-shift invariance of `closedWalkAngleMod3` in `ZMod 3`. -/
theorem closedWalkAngleMod3_append_comm (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool)
    {u v : ι} (a : K.oneSkeleton.Walk u v) (b : K.oneSkeleton.Walk v u) :
    closedWalkAngleMod3 K o (a.append b) = closedWalkAngleMod3 K o (b.append a) :=
  closedWalkSum_append_comm (orientedEdgeAngleMod3 K o) a b

private lemma orientedEdgeAngle_swap_mod_valency {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    {x₁ x₂ v y₁ y₂ : ι} (hx₁ : K.oneSkeleton.Adj x₁ v) (hx₂ : K.oneSkeleton.Adj x₂ v)
    (hy₁ : K.oneSkeleton.Adj v y₁) (hy₂ : K.oneSkeleton.Adj v y₂) :
    (orientedEdgeAngle K o x₁ v y₂ + orientedEdgeAngle K o x₂ v y₁) % valency K 2 v =
      (orientedEdgeAngle K o x₁ v y₁ + orientedEdgeAngle K o x₂ v y₂) % valency K 2 v := by
  obtain ⟨c, hc⟩ := exists_isOrientedLinkEnum hK ho v
  have hverts := (isOrientedLinkEnum_iff.mp hc).2.1
  obtain ⟨i₁, hi₁⟩ : x₁ ∈ Set.range c := hverts ▸ mem_vertices_vertexLink_iff.mpr hx₁.symm
  obtain ⟨i₂, hi₂⟩ : x₂ ∈ Set.range c := hverts ▸ mem_vertices_vertexLink_iff.mpr hx₂.symm
  obtain ⟨j₁, hj₁⟩ : y₁ ∈ Set.range c := hverts ▸ mem_vertices_vertexLink_iff.mpr hy₁
  obtain ⟨j₂, hj₂⟩ : y₂ ∈ Set.range c := hverts ▸ mem_vertices_vertexLink_iff.mpr hy₂
  rw [orientedEdgeAngle_eq_of_isOrientedLinkEnum hK ho hx₁ hy₂ hc hi₁ hj₂,
    orientedEdgeAngle_eq_of_isOrientedLinkEnum hK ho hx₂ hy₁ hc hi₂ hj₁,
    orientedEdgeAngle_eq_of_isOrientedLinkEnum hK ho hx₁ hy₁ hc hi₁ hj₁,
    orientedEdgeAngle_eq_of_isOrientedLinkEnum hK ho hx₂ hy₂ hc hi₂ hj₂,
    valency_two_eq_ncard_vertexLink hK v]
  let m := (K.vertexLink v).vertices.ncard
  have _ := i₁.isLt; have _ := i₂.isLt
  change ((j₂.val + m - i₁.val) % m + (j₁.val + m - i₂.val) % m) % m =
    ((j₁.val + m - i₁.val) % m + (j₂.val + m - i₂.val) % m) % m
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  conv_rhs => rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  congr 1; omega

private lemma add_four_mod_of_eq {a₁ a₂ c₁ c₂ d₁ d₂ m : ℕ} (h : (c₁ + c₂) % m = (d₁ + d₂) % m) :
    (a₁ + c₁ + a₂ + c₂) % m = (a₁ + d₁ + (a₂ + d₂)) % m := by
  rw [show a₁ + c₁ + a₂ + c₂ = (a₁ + a₂) + (c₁ + c₂) by omega,
    show a₁ + d₁ + (a₂ + d₂) = (a₁ + a₂) + (d₁ + d₂) by omega, Nat.add_mod, h, ← Nat.add_mod]

/-- Concatenating closed edge paths at `v₀` adds their angle sums modulo `valency K 2 v₀`. -/
theorem closedWalkAngle_append_mod_valency {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    {v₀ : ι} (p p' : K.oneSkeleton.Walk v₀ v₀) :
    closedWalkAngle K o (p.append p') % valency K 2 v₀ =
      (closedWalkAngle K o p + closedWalkAngle K o p') % valency K 2 v₀ := by
  rcases p with _ | ⟨hp, qp⟩; · simp
  rcases p' with _ | ⟨hp', qp'⟩; · simp
  let wp := Walk.cons hp qp; let wp' := Walk.cons hp' qp'
  have h1 : 0 < wp.length := by simp [wp]
  have h2 : 0 < wp'.length := by simp [wp']
  change closedWalkAngle K o (wp.append wp') % valency K 2 v₀ =
    (closedWalkAngle K o wp + closedWalkAngle K o wp') % valency K 2 v₀
  rw [closedWalkAngle_def, closedWalkAngle_def, closedWalkAngle_def,
    closedWalkSum_append_of_pos _ wp wp' h1 h2, closedWalkSum_eq_walkInternalSum_add _ wp h1,
    closedWalkSum_eq_walkInternalSum_add _ wp' h2]
  exact add_four_mod_of_eq (orientedEdgeAngle_swap_mod_valency hK ho
    (adj_getVert_pred_length wp h1) (adj_getVert_pred_length wp' h2)
    (adj_getVert_one wp h1) (adj_getVert_one wp' h2))

private lemma orientedEdgeAngleMod3_swap {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    {x₁ x₂ v y₁ y₂ : ι} (hx₁ : K.oneSkeleton.Adj x₁ v) (hx₂ : K.oneSkeleton.Adj x₂ v)
    (hy₁ : K.oneSkeleton.Adj v y₁) (hy₂ : K.oneSkeleton.Adj v y₂) :
    orientedEdgeAngleMod3 K o x₁ v y₂ + orientedEdgeAngleMod3 K o x₂ v y₁ =
      orientedEdgeAngleMod3 K o x₁ v y₁ + orientedEdgeAngleMod3 K o x₂ v y₂ := by
  have h1 := (orientedEdgeAngleMod3_add hK hdiv ho hx₁ hy₁ hy₂).symm
  have h2 := (orientedEdgeAngleMod3_add hK hdiv ho hx₂ hy₂ hy₁).symm
  have h0 : orientedEdgeAngleMod3 K o y₁ v y₂ + orientedEdgeAngleMod3 K o y₂ v y₁ = 0 := by
    rw [orientedEdgeAngleMod3_add hK hdiv ho hy₁.symm hy₂ hy₁,
      orientedEdgeAngleMod3_self hK ho hy₁.symm]
  rw [h1, h2]; linear_combination h0

/-- On a $3$-divisible oriented closed surface triangulation, `closedWalkAngleMod3` is additive
under concatenation of closed edge paths based at `v₀`. -/
theorem closedWalkAngleMod3_append {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    {v₀ : ι} (p p' : K.oneSkeleton.Walk v₀ v₀) :
    closedWalkAngleMod3 K o (p.append p') =
      closedWalkAngleMod3 K o p + closedWalkAngleMod3 K o p' := by
  rcases p with _ | ⟨hp, qp⟩; · simp
  rcases p' with _ | ⟨hp', qp'⟩; · simp
  let wp := Walk.cons hp qp; let wp' := Walk.cons hp' qp'
  have h1 : 0 < wp.length := by simp [wp]
  have h2 : 0 < wp'.length := by simp [wp']
  change closedWalkAngleMod3 K o (wp.append wp') =
    closedWalkAngleMod3 K o wp + closedWalkAngleMod3 K o wp'
  rw [closedWalkAngleMod3_def, closedWalkAngleMod3_def, closedWalkAngleMod3_def,
    closedWalkSum_append_of_pos _ wp wp' h1 h2, closedWalkSum_eq_walkInternalSum_add _ wp h1,
    closedWalkSum_eq_walkInternalSum_add _ wp' h2]
  linear_combination orientedEdgeAngleMod3_swap hK hdiv ho
    (adj_getVert_pred_length wp h1) (adj_getVert_pred_length wp' h2)
    (adj_getVert_one wp h1) (adj_getVert_one wp' h2)

/-- Inserting a canceling edge pair `[x, y][y, x]` between consecutive edges `[a, x]` and `[x, b]`
preserves the local interior angle sum modulo $3$. -/
theorem orientedEdgeAngleMod3_insert_cancel_pair {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {a x y b : ι}
    (hax : K.oneSkeleton.Adj a x) (hxy : K.oneSkeleton.Adj x y) (hxb : K.oneSkeleton.Adj x b) :
    orientedEdgeAngleMod3 K o a x y + orientedEdgeAngleMod3 K o x y x +
      orientedEdgeAngleMod3 K o y x b = orientedEdgeAngleMod3 K o a x b := by
  rw [orientedEdgeAngleMod3_self hK ho hxy, add_zero,
    orientedEdgeAngleMod3_add hK hdiv ho hax hxy hxb]

/-- Deleting or inserting a canceling edge pair `[x, y][y, x]` preserves `closedWalkAngleMod3`. -/
theorem closedWalkAngleMod3_cancel_backtrack {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {v₀ x y : ι}
    (p : K.oneSkeleton.Walk v₀ x) (hxy : K.oneSkeleton.Adj x y) (q : K.oneSkeleton.Walk x v₀) :
    closedWalkAngleMod3 K o (p.append (.cons hxy (.cons hxy.symm q))) =
      closedWalkAngleMod3 K o (p.append q) := by
  let b : K.oneSkeleton.Walk x x := .cons hxy (.cons hxy.symm .nil)
  have hb0 : closedWalkAngleMod3 K o b = 0 := by
    rw [closedWalkAngleMod3_def, closedWalkSum_eq_walkInternalSum_add _ b (by simp [b])]
    simp [b, walkInternalSum, orientedEdgeAngleMod3_self hK ho hxy,
      orientedEdgeAngleMod3_self hK ho hxy.symm]
  have heq : p.append (.cons hxy (.cons hxy.symm q)) = p.append (b.append q) := rfl
  rw [heq, closedWalkAngleMod3_append_comm K o p (b.append q), ← Walk.append_assoc,
    closedWalkAngleMod3_append hK hdiv ho b (q.append p), hb0, zero_add,
    closedWalkAngleMod3_append_comm K o q p]

/-- Reversing a closed edge path negates its interior angle sum modulo $3$. -/
theorem closedWalkAngleMod3_reverse {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {v₀ : ι} (p : K.oneSkeleton.Walk v₀ v₀) :
    closedWalkAngleMod3 K o p.reverse = -closedWalkAngleMod3 K o p := by
  have hinv : ∀ {w₁ w₂ : K.oneSkeleton.Walk v₀ v₀}, w₁.RelHomotopic (fun _ ↦ False) w₂ →
      closedWalkAngleMod3 K o w₁ = closedWalkAngleMod3 K o w₂ := fun h ↦ by
    induction h with
    | refl _ => rfl | symm _ ih => exact ih.symm | trans _ _ h₁ h₂ => exact h₁.trans h₂
    | cancel_backtrack p' hxy q' => exact closedWalkAngleMod3_cancel_backtrack hK hdiv ho p' hxy q'
    | cell _ hc _ => exact hc.elim
  refine eq_neg_of_add_eq_zero_right ?_
  rw [← closedWalkAngleMod3_append hK hdiv ho p p.reverse,
    hinv (Walk.RelHomotopic.self_append_reverse p), closedWalkAngleMod3_nil]

end ClosedWalkAngles

/-! ### 3. Homotopy Invariance and the Fundamental-Group Homomorphism $\theta$ -/

section ThetaHomomorphism

variable {ι : Type*}

/-- Every $3$-step triangle walk in a $3$-divisible oriented surface has angle sum $0 \pmod 3$. -/
theorem closedWalkAngleMod3_triangleCell {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    {u : ι} {c : K.oneSkeleton.Walk u u} (hc : triangleCell K c) :
    closedWalkAngleMod3 K o c = 0 := by
  classical
  obtain ⟨v, w, huv, hvw, hwu, ⟨σ, hσK, hσset⟩, rfl⟩ := triangleCell_iff.mp hc
  have hmem : ({u, w, v} : Finset ι) ∈ K :=
    (Finset.coe_inj.mp (hσset.trans (by ext z; simp; tauto)) : σ = {u, w, v}) ▸ hσK
  let c₀ : K.oneSkeleton.Walk u u := .cons huv (.cons hvw (.cons hwu .nil))
  change closedWalkAngleMod3 K o c₀ = 0
  rw [closedWalkAngleMod3_def, closedWalkSum_eq_walkInternalSum_add _ c₀ (by simp [c₀])]
  have hexp : walkInternalSum (orientedEdgeAngleMod3 K o) c₀ +
      orientedEdgeAngleMod3 K o (c₀.getVert (c₀.length - 1)) u (c₀.getVert 1) =
      orientedEdgeAngleMod3 K o w u v + orientedEdgeAngleMod3 K o u v w +
        orientedEdgeAngleMod3 K o v w u := by
    simp only [c₀, walkInternalSum, Walk.length_cons, Walk.length_nil, Nat.reduceAdd,
      Walk.getVert_cons_succ, Walk.getVert_zero]
    ac_rfl
  rw [hexp, orientedEdgeAngleMod3_triangle_reroute hK hdiv ho hwu hwu
    hwu.ne.symm hvw.ne.symm huv.ne hmem,
    orientedEdgeAngleMod3_self hK ho hwu, orientedEdgeAngleMod3_self hK ho hwu.symm, add_zero]

/-- Canceling a triangular $2$-cell loop `c` inside a closed walk preserves `closedWalkAngleMod3`.
-/
theorem closedWalkAngleMod3_cell {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {v₀ x : ι}
    (p : K.oneSkeleton.Walk v₀ x) {c : K.oneSkeleton.Walk x x} (hc : triangleCell K c)
    (q : K.oneSkeleton.Walk x v₀) :
    closedWalkAngleMod3 K o (p.append (c.append q)) = closedWalkAngleMod3 K o (p.append q) := by
  rw [closedWalkAngleMod3_append_comm K o p (c.append q), ← Walk.append_assoc,
    closedWalkAngleMod3_append hK hdiv ho c (q.append p),
    closedWalkAngleMod3_triangleCell hK hdiv ho hc, zero_add,
    closedWalkAngleMod3_append_comm K o q p]

/-- Combinatorial homotopy invariance of `closedWalkAngleMod3` under
`SimpleGraph.Walk.RelHomotopic (triangleCell K)`. -/
theorem closedWalkAngleMod3_of_relHomotopic {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {v₀ : ι}
    {p₁ p₂ : K.oneSkeleton.Walk v₀ v₀} (h : p₁.RelHomotopic (triangleCell K) p₂) :
    closedWalkAngleMod3 K o p₁ = closedWalkAngleMod3 K o p₂ := by
  induction h with
  | refl _ => rfl | symm _ ih => exact ih.symm | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | cancel_backtrack p hxy q => exact closedWalkAngleMod3_cancel_backtrack hK hdiv ho p hxy q
  | cell p hc q => exact closedWalkAngleMod3_cell hK hdiv ho p hc q

/-- Rerouting `[u, v]` to `[u, w][w, v]` across `{u, v, w} ∈ K` preserves `closedWalkAngleMod3`. -/
theorem closedWalkAngleMod3_reroute_triangle {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {v₀ u v w : ι}
    (p : K.oneSkeleton.Walk v₀ u) (huv : K.oneSkeleton.Adj u v) (huw : K.oneSkeleton.Adj u w)
    (hwv : K.oneSkeleton.Adj w v) (hmem : ∃ σ ∈ K, (σ : Set ι) = {u, v, w})
    (q : K.oneSkeleton.Walk v v₀) :
    closedWalkAngleMod3 K o (p.append (.cons huv q)) =
      closedWalkAngleMod3 K o (p.append (.cons huw (.cons hwv q))) :=
  closedWalkAngleMod3_of_relHomotopic hK hdiv ho
    (relHomotopic_reroute_triangle p huv huw hwv hmem q)

/-- Closed edge paths related by `EdgePathHomotopic K` have equal interior angle sums modulo $3$. -/
theorem closedWalkAngleMod3_of_edgePathHomotopic {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {v₀ : ι}
    {p₁ p₂ : K.oneSkeleton.Walk v₀ v₀} (h : EdgePathHomotopic K p₁ p₂) :
    closedWalkAngleMod3 K o p₁ = closedWalkAngleMod3 K o p₂ :=
  closedWalkAngleMod3_of_relHomotopic hK hdiv ho (edgePathHomotopic_iff_relHomotopic.mp h)

/-- On a $3$-divisible oriented closed surface triangulation `(K, o)`, the closed-walk angle sum
modulo $3$ descends to a well-defined group homomorphism
$\theta \colon \pi_1(K, v_0) \to \mathbb{Z}/3\mathbb{Z}$ (valued in `Multiplicative (ZMod 3)`). -/
noncomputable def thetaHom {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (v₀ : ι) :
    SimpleGraph.RelFundamentalGroup K.oneSkeleton (triangleCell K) v₀ →*
      Multiplicative (ZMod 3) where
  toFun := Quotient.lift (fun p ↦ Multiplicative.ofAdd (closedWalkAngleMod3 K o p))
    fun _ _ h ↦ congrArg Multiplicative.ofAdd (closedWalkAngleMod3_of_relHomotopic hK hdiv ho h)
  map_one' := by
    rw [relFundamentalGroup_one, RelHomotopyClass.mk_def]
    change Multiplicative.ofAdd (closedWalkAngleMod3 K o .nil) = 1
    rw [closedWalkAngleMod3_nil, ofAdd_zero]
  map_mul' a b := by
    obtain ⟨p, rfl⟩ : ∃ p, RelHomotopyClass.mk p = a :=
      Quotient.inductionOn a fun p ↦ ⟨p, RelHomotopyClass.mk_def p⟩
    obtain ⟨q, rfl⟩ : ∃ q, RelHomotopyClass.mk q = b :=
      Quotient.inductionOn b fun q ↦ ⟨q, RelHomotopyClass.mk_def q⟩
    rw [relFundamentalGroup_mul_mk, RelHomotopyClass.mk_def, RelHomotopyClass.mk_def,
      RelHomotopyClass.mk_def]
    change Multiplicative.ofAdd (closedWalkAngleMod3 K o (p.append q)) =
      Multiplicative.ofAdd (closedWalkAngleMod3 K o p) *
        Multiplicative.ofAdd (closedWalkAngleMod3 K o q)
    rw [closedWalkAngleMod3_append hK hdiv ho p q, ofAdd_add]

@[simp, grind =]
theorem thetaHom_mk {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {v₀ : ι}
    (p : K.oneSkeleton.Walk v₀ v₀) :
    thetaHom hK hdiv ho v₀ (RelHomotopyClass.mk p) =
      Multiplicative.ofAdd (closedWalkAngleMod3 K o p) := by
  rw [RelHomotopyClass.mk_def]; rfl

theorem toAdd_thetaHom_mk {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {v₀ : ι}
    (p : K.oneSkeleton.Walk v₀ v₀) :
    Multiplicative.toAdd (thetaHom hK hdiv ho v₀ (RelHomotopyClass.mk p)) =
      closedWalkAngleMod3 K o p := by
  rw [thetaHom_mk, toAdd_ofAdd]

theorem thetaHom_mk_eq_one_iff {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {v₀ : ι} (p : K.oneSkeleton.Walk v₀ v₀) :
    thetaHom hK hdiv ho v₀ (RelHomotopyClass.mk p) = 1 ↔ closedWalkAngleMod3 K o p = 0 := by
  rw [thetaHom_mk, ofAdd_eq_one]

/-- `thetaHom` is trivial iff `closedWalkAngleMod3 K o p = 0` for every closed walk `p` at `v₀`. -/
theorem thetaHom_eq_one_iff {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {v₀ : ι} :
    thetaHom hK hdiv ho v₀ = 1 ↔ ∀ p : K.oneSkeleton.Walk v₀ v₀, closedWalkAngleMod3 K o p = 0 := by
  refine ⟨fun h p ↦ (thetaHom_mk_eq_one_iff hK hdiv ho p).mp (by simp [h]), fun hall ↦ ?_⟩
  refine MonoidHom.ext fun γ ↦ Quotient.inductionOn γ fun p ↦ ?_
  change thetaHom hK hdiv ho v₀
    (Quotient.mk (Walk.relHomotopicSetoid (triangleCell K) v₀ v₀) p) = 1
  rw [← RelHomotopyClass.mk_def]
  exact (thetaHom_mk_eq_one_iff hK hdiv ho p).mpr (hall p)

end ThetaHomomorphism

/-! ### 4. Abelianization / $H_1$ Factorization of $\theta$ -/

section AbelianizationFactorization

variable {ι : Type*}

/-- Canonical factorization of `thetaHom` through `Abelianization (combPi1 K v₀)` via
`Abelianization.lift`. -/
noncomputable def thetaAbelianizationHom {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (v₀ : ι) :
    Group.Abelianization (SimpleGraph.RelFundamentalGroup K.oneSkeleton (triangleCell K) v₀) →*
      Multiplicative (ZMod 3) :=
  Group.Abelianization.lift (thetaHom hK hdiv ho v₀)

theorem thetaAbelianizationHom_def {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (v₀ : ι) :
    thetaAbelianizationHom hK hdiv ho v₀ = Group.Abelianization.lift (thetaHom hK hdiv ho v₀) := by
      rfl

@[simp, grind =]
theorem thetaAbelianizationHom_of {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {v₀ : ι}
    (γ : SimpleGraph.RelFundamentalGroup K.oneSkeleton (triangleCell K) v₀) :
    thetaAbelianizationHom hK hdiv ho v₀ (Group.Abelianization.of γ) = thetaHom hK hdiv ho v₀ γ :=
  Group.Abelianization.lift_apply_of _ γ

@[simp]
theorem thetaAbelianizationHom_comp_of {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (v₀ : ι) :
    (thetaAbelianizationHom hK hdiv ho v₀).comp Group.Abelianization.of = thetaHom hK hdiv ho v₀ :=
  Group.Abelianization.lift.symm_apply_apply _

/-- `thetaAbelianizationHom` is the unique homomorphism factoring `thetaHom` through
`Abelianization.of`. -/
theorem eq_thetaAbelianizationHom_of_comp_of {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {v₀ : ι}
    (φ : Group.Abelianization (SimpleGraph.RelFundamentalGroup K.oneSkeleton (triangleCell K) v₀) →*
      Multiplicative (ZMod 3))
    (hφ : φ.comp Group.Abelianization.of = thetaHom hK hdiv ho v₀) :
    φ = thetaAbelianizationHom hK hdiv ho v₀ :=
  Group.Abelianization.lift.symm_apply_eq.mp hφ

/-- Because `Multiplicative (ZMod 3)` is commutative, `thetaHom` vanishes on the commutator
subgroup of `combPi1 K v₀`. -/
theorem thetaHom_eq_one_of_mem_commutator {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {v₀ : ι}
    {γ : SimpleGraph.RelFundamentalGroup K.oneSkeleton (triangleCell K) v₀}
    (hγ : γ ∈ commutator (SimpleGraph.RelFundamentalGroup K.oneSkeleton (triangleCell K) v₀)) :
    thetaHom hK hdiv ho v₀ γ = 1 := by
  have h0 : Group.Abelianization.of γ = 1 := by
    rw [← Group.Abelianization.ker_of] at hγ; exact MonoidHom.mem_ker.mp hγ
  rw [← thetaAbelianizationHom_of hK hdiv ho γ, h0, map_one]

/-- `thetaAbelianizationHom` is trivial if and only if `thetaHom` is trivial. -/
theorem thetaAbelianizationHom_eq_one_iff {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {v₀ : ι} :
    thetaAbelianizationHom hK hdiv ho v₀ = 1 ↔ thetaHom hK hdiv ho v₀ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← thetaAbelianizationHom_comp_of hK hdiv ho v₀, h]; rfl
  · apply Group.Abelianization.hom_ext; rw [thetaAbelianizationHom_comp_of, h]; rfl

/-- `thetaAbelianizationHom` is trivial iff every closed edge path at `v₀` has angle sum `0`. -/
theorem thetaAbelianizationHom_eq_one_iff_forall {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {v₀ : ι} :
    thetaAbelianizationHom hK hdiv ho v₀ = 1 ↔
      ∀ p : K.oneSkeleton.Walk v₀ v₀, closedWalkAngleMod3 K o p = 0 :=
  (thetaAbelianizationHom_eq_one_iff hK hdiv ho).trans (thetaHom_eq_one_iff hK hdiv ho)

end AbelianizationFactorization

end Papers.arxiv_2609_02701
