module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjaye Ramgoolam, Michał Studziński,
   "Degeneracy graph determinants and higher-dimensional Young diagrams", arXiv:2610.20368 (v1),
   https://arxiv.org/abs/2610.20368v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.PlanePartition
public import PaperLib.Combinatorics.Young.MultidimDiagram
public import Mathlib.Data.PNat.Interval
public import Papers.arxiv_2610_20368.GraphNewton
/-!
# Sibling Exponents, Higher-Dimensional Young Diagrams, Stacking, and Low Depths

Formalizes $G_{\mathrm{trunc}}(i, p, q)$, $\mathrm{Exp}(i, p, q)$, path multiplicity,
$\mathcal{Y}(p)$ and its unit-cube body, $\mathrm{Exp}(i, p, q) = |\mathcal{Y}(p) \cap
\mathcal{Y}(q)|$, stacking height $h_p(c)$, low-depth profiles ($k = 1, 2, 3$), and the nesting
criterion under standard Lean axioms.

## Main declarations
- `DegeneracyGraph.{siblingTruncGraph, siblingExp,
  card_finalNode_ancestor_eq_and_mem_earlierAdmissible}`
- `DegeneracyGraph.{nodeYoungPoints, nodeYoungDiagram}`, `unitCube`,
  `DegeneracyGraph.{biUnion_unitCube_nodeYoungPoints_eq_cubeBody,
  siblingExp_eq_card_inter_nodeYoungDiagram}`
- `DegeneracyGraph.{stackingHeight, partitionRowLen, nodeYoungDiagram2D, planeHeight,
  nodePlanePartition, all_admissible_initialSegment_iff_nodeYoungDiagram_nested}`

## Source correspondence
`arXiv:2610.20368v1` (`Proof-Geom-ExtendedV6.tex`), Section `sec:exponents` (excluding `thm:KR`)
and Section `sec:young` (`def:Y`, `eq:Ydef`, `eq:cube`, `prop:overlap`, `eq:higheroverlap`,
`sec:stacking`, `eq:stacking`, `eq:profileoverlap`, `sec:lowdepths`, `eq:minchildren`,
`eq:partitionlambda`, `eq:youngprofile`, `eq:youngoverlap`, `eq:planepartition`,
`eq:planeprofile`, `eq:planeoverlap`, `rem:nested`). Errata: None.
-/
public section
namespace Papers.arxiv_2610_20368
/-- Order isomorphism between $0$-based cells and $1$-based positive-integer tuples. -/
def cellToPoint {k : ℕ} : (Fin k → ℕ) ≃o (Fin k → ℕ+) :=
  ⟨⟨fun c r ↦ (c r).succPNat, fun d r ↦ (d r : ℕ) - 1, fun _ ↦ funext fun _ ↦ by simp,
    fun d ↦ funext fun r ↦ PNat.succPNat_natPred (d r)⟩, fun {a b} ↦ forall_congr' fun r ↦ by
    change (a r).succPNat ≤ (b r).succPNat ↔ a r ≤ b r; rw [← PNat.coe_le_coe]; simp⟩
private def castMultidim {d₁ d₂ : ℕ} (h : d₁ = d₂) (D : MultidimYoungDiagram d₁) :
    MultidimYoungDiagram d₂ :=
  ⟨D.cells.map (Equiv.piCongrLeft' (fun _ ↦ ℕ) (finCongr h)).toEmbedding, fun _ _ hba ha ↦ by
    rw [Finset.mem_coe, Finset.mem_map_equiv] at ha ⊢; exact D.isLowerSet (fun r ↦ hba _) ha⟩
private theorem contCons_eq_iff {L : ℕ} {α : Type*} (j : Fin L) {h₁ h₂ : α}
    {t₁ t₂ : Fin (L - j.succ.1) → α} : contCons j h₁ t₁ = contCons j h₂ t₂ ↔ h₁ = h₂ ∧ t₁ = t₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (contHead j) h, by simpa using congrArg (contTail j) h⟩,
    fun ⟨hh, ht⟩ ↦ by rw [hh, ht]⟩
private theorem eq_of_ordRank_eq {α : Type*} [LinearOrder α] {s : Finset α} {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) (h : ordRank s x = ordRank s y) : x = y := (orderEmbOfFin_ordRank
  hx).symm.trans ((congrArg _ (Fin.ext h)).trans (orderEmbOfFin_ordRank hy))
private theorem mem_map_orderEmbOfFin {α : Type*} [LinearOrder α] (s : Finset α)
    (t : Finset (Fin s.card)) (y : α) : y ∈ t.map (s.orderEmbOfFin rfl).toEmbedding ↔
      ∃ hy : y ∈ s, (⟨ordRank s y, ordRank_lt_card hy⟩ : Fin s.card) ∈ t := by
  simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding]
  refine ⟨fun ⟨w, hw, hwy⟩ ↦ ?_, fun ⟨hy, hw⟩ ↦ ⟨_, hw, orderEmbOfFin_ordRank hy⟩⟩
  exact hwy ▸ ⟨Finset.orderEmbOfFin_mem s rfl w,
    (Fin.ext (ordRank_orderEmbOfFin s w) : (⟨ordRank s _, _⟩ : Fin s.card) = w).symm ▸ hw⟩
/-- Euclidean unit cube $\square(\vec{d}) = \prod_{r=1}^k [d_r - 1, d_r]$ (`eq:cube`). -/
def unitCube {k : ℕ} (d : Fin k → ℕ+) : Set (EuclideanSpace ℝ (Fin k)) :=
  {x | ∀ r : Fin k, ((d r : ℕ) - 1 : ℝ) ≤ x r ∧ x r ≤ (d r : ℝ)}
theorem unitCube_def {k : ℕ} (d : Fin k → ℕ+) :
    unitCube d = {x | ∀ r : Fin k, ((d r : ℕ) - 1 : ℝ) ≤ x r ∧ x r ≤ (d r : ℝ)} := by rfl
@[simp] theorem mem_unitCube_iff {k : ℕ} {d : Fin k → ℕ+} {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ unitCube d ↔ ∀ r : Fin k, ((d r : ℕ) - 1 : ℝ) ≤ x r ∧ x r ≤ (d r : ℝ) := by rfl
/-- Final step index $L - 1$ when $1 \le L$. -/
abbrev lastStep {L : ℕ} (hL1 : 1 ≤ L) : Fin L := ⟨L - 1, by omega⟩
/-- Penultimate step index $L - 2$ when $2 \le L$. -/
abbrev penultStep {L : ℕ} (hL2 : 2 ≤ L) : Fin L := ⟨L - 2, by omega⟩
/-- Antepenultimate step index $L - 3$ when $3 \le L$. -/
abbrev antepenultStep {L : ℕ} (hL3 : 3 ≤ L) : Fin L := ⟨L - 3, by omega⟩

namespace DegeneracyGraph
variable {L : ℕ} (Γ : DegeneracyGraph L)
/-- Every coordinate $d_{i+r+1}$ of a tuple surviving at $p \in V_i$ is at most $D_{i+r+1}$. -/
theorem le_layerCard_of_mem_survivingSet (i : Fin (L + 1)) {p : Γ.Node i} {d : Fin (L - i.1) → ℕ+}
    (hp : p ∈ Γ.survivingSet i d) (r : Fin (L - i.1)) :
    (d r : ℕ) ≤ Γ.layerCard ⟨i.1 + r.1 + 1, by omega⟩ := by
  induction i using Fin.reverseInduction with
  | last => exact absurd r.isLt (by simp)
  | cast j ih =>
    rw [Γ.mem_survivingSet_castSucc] at hp; rcases r with ⟨_ | k, hr⟩
    · dsimp only; rw [show d ⟨0, hr⟩ = contHead j d from (contHead_apply j d).symm,
        show (⟨j.castSucc.1 + 0 + 1, by omega⟩ : Fin (L + 1)) = j.succ by ext; simp]
      exact hp.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
    · obtain ⟨u, hu⟩ := Finset.card_pos.mp (lt_of_lt_of_le (contHead j d).pos hp)
      have hk : k < L - j.succ.1 := by simp only [Fin.val_castSucc, Fin.val_succ] at hr ⊢; omega
      rw [show d ⟨k + 1, hr⟩ = contTail j d ⟨k, hk⟩ from (contTail_apply j d ⟨k, hk⟩).symm,
        show (⟨j.castSucc.1 + (k + 1) + 1, _⟩ : Fin (L + 1)) = ⟨j.succ.1 + k + 1, by omega⟩ by
          ext; simp; omega]; exact ih (Finset.mem_inter.mp hu).2 ⟨k, hk⟩
/-- Canonical finite box bounding continuation tuples surviving at layer $i$. -/
def contBox (i : Fin (L + 1)) : Finset (Fin (L - i.1) → ℕ+) :=
  Fintype.piFinset fun r : Fin (L - i.1) ↦
    Finset.Icc 1 ⟨Γ.layerCard ⟨i.1 + r.1 + 1, by omega⟩, Γ.layerCard_pos _⟩
theorem contBox_def (i : Fin (L + 1)) : Γ.contBox i = Fintype.piFinset fun r : Fin (L - i.1) ↦
    Finset.Icc 1 ⟨Γ.layerCard ⟨i.1 + r.1 + 1, by omega⟩, Γ.layerCard_pos _⟩ := by rfl
@[simp] theorem mem_contBox_iff {i : Fin (L + 1)} {d : Fin (L - i.1) → ℕ+} :
    d ∈ Γ.contBox i ↔ ∀ r : Fin (L - i.1), (d r : ℕ) ≤ Γ.layerCard ⟨i.1 + r.1 + 1, by omega⟩ := by
  rw [contBox_def, Fintype.mem_piFinset]
  exact forall_congr' fun r ↦ ⟨fun h ↦ (PNat.coe_le_coe _ _).mpr (Finset.mem_Icc.mp h).2,
    fun h ↦ Finset.mem_Icc.mpr ⟨one_le, (PNat.coe_le_coe _ _).mp h⟩⟩
theorem mem_contBox_of_mem_survivingSet {i : Fin (L + 1)} {p : Γ.Node i} {d : Fin (L - i.1) → ℕ+}
    (hp : p ∈ Γ.survivingSet i d) : d ∈ Γ.contBox i :=
  Γ.mem_contBox_iff.mpr (Γ.le_layerCard_of_mem_survivingSet i hp)
@[simp] theorem card_contBox_last : (Γ.contBox (Fin.last L)).card = 1 := by simp [contBox_def]
/-- Surviving tuples $\mathcal{Y}(p) \subseteq \mathbb{N}_{\ge 1}^{L - i}$ (`def:Y`). -/
def nodeYoungPoints (i : Fin (L + 1)) (p : Γ.Node i) : Finset (Fin (L - i.1) → ℕ+) :=
  (Γ.contBox i).filter fun d ↦ p ∈ Γ.survivingSet i d
theorem nodeYoungPoints_def (i : Fin (L + 1)) (p : Γ.Node i) :
    Γ.nodeYoungPoints i p = (Γ.contBox i).filter fun d ↦ p ∈ Γ.survivingSet i d := by rfl
@[simp, grind =] theorem mem_nodeYoungPoints_iff {i : Fin (L + 1)} {p : Γ.Node i}
    {d : Fin (L - i.1) → ℕ+} : d ∈ Γ.nodeYoungPoints i p ↔ p ∈ Γ.survivingSet i d :=
  (Finset.mem_filter).trans (and_iff_right_of_imp Γ.mem_contBox_of_mem_survivingSet)
theorem nodeYoungPoints_last (T : Γ.FinalNode) : Γ.nodeYoungPoints (Fin.last L) T =
    {fun r ↦ False.elim (by have := r.isLt; simp at this)} := by
  ext d; exact ⟨fun _ ↦ Finset.mem_singleton.mpr (funext fun r ↦ absurd r.isLt (by simp)),
    fun _ ↦ Γ.mem_nodeYoungPoints_iff.mpr (by simp)⟩
/-- Canonical $(L - i)$-dimensional Young diagram attached to $p \in V_i$ (`def:Y`). -/
def nodeYoungDiagram (i : Fin (L + 1)) (p : Γ.Node i) : MultidimYoungDiagram (L - i.1) :=
  ⟨(Γ.nodeYoungPoints i p).map cellToPoint.symm.toEquiv.toEmbedding, fun _ _ hcb hc ↦ by
    rw [Finset.mem_coe, Finset.mem_map_equiv, mem_nodeYoungPoints_iff] at hc ⊢
    exact Γ.survivingSet_anti i (cellToPoint.monotone hcb) hc⟩
theorem nodeYoungDiagram_def (i : Fin (L + 1)) (p : Γ.Node i) : (Γ.nodeYoungDiagram i p).cells =
    (Γ.nodeYoungPoints i p).map cellToPoint.symm.toEquiv.toEmbedding := by rfl
@[simp, grind =] theorem mem_nodeYoungDiagram_iff {i : Fin (L + 1)} {p : Γ.Node i}
    {c : Fin (L - i.1) → ℕ} : c ∈ Γ.nodeYoungDiagram i p ↔
      (fun r ↦ (c r).succPNat) ∈ Γ.nodeYoungPoints i p := by
  change c ∈ (Γ.nodeYoungPoints i p).map _ ↔ _; rw [Finset.mem_map_equiv]; rfl
@[simp] theorem volume_nodeYoungDiagram (i : Fin (L + 1)) (p : Γ.Node i) :
    (Γ.nodeYoungDiagram i p).volume = (Γ.nodeYoungPoints i p).card := by
  rw [MultidimYoungDiagram.volume_def, nodeYoungDiagram_def, Finset.card_map]
theorem card_inter_cells_nodeYoungDiagram (i : Fin (L + 1)) (p q : Γ.Node i) :
    ((Γ.nodeYoungDiagram i p).cells ∩ (Γ.nodeYoungDiagram i q).cells).card =
      (Γ.nodeYoungPoints i p ∩ Γ.nodeYoungPoints i q).card := by
  rw [nodeYoungDiagram_def, nodeYoungDiagram_def, ← Finset.map_inter, Finset.card_map]
/-- Union of unit cubes $\square(\vec{d})$ over $\vec{d} \in \mathcal{Y}(p)$ (`eq:cube`). -/
theorem biUnion_unitCube_nodeYoungPoints_eq_cubeBody (i : Fin (L + 1)) (p : Γ.Node i) :
    (⋃ d ∈ Γ.nodeYoungPoints i p, unitCube d) = (Γ.nodeYoungDiagram i p).cubeBody := by
  ext x; simp only [Set.mem_iUnion, exists_prop, mem_unitCube_iff,
    MultidimYoungDiagram.mem_cubeBody_iff, mem_nodeYoungDiagram_iff]
  refine ⟨fun ⟨d, hd, hbox⟩ ↦ ⟨cellToPoint.symm d, ?_, fun r ↦ ?_⟩,
    fun ⟨c, hc, hbox⟩ ↦ ⟨cellToPoint c, hc, fun r ↦ ?_⟩⟩
  · rwa [show (fun r ↦ (cellToPoint.symm d r).succPNat) = d from cellToPoint.apply_symm_apply d]
  · have h1 : (cellToPoint.symm d r : ℝ) = ((d r : ℕ) : ℝ) - 1 := by
      change (((d r : ℕ) - 1 : ℕ) : ℝ) = _; rw [Nat.cast_sub (d r).pos, Nat.cast_one]
    exact ⟨h1 ▸ (hbox r).1, by linarith [(hbox r).2, h1]⟩
  · have hr := hbox r; change (((c r).succPNat : ℕ) - 1 : ℝ) ≤ x r ∧ x r ≤ ((c r).succPNat : ℝ)
    simp only [Nat.succPNat_coe]; push_cast; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
private abbrev TruncNode (j : Fin L) (m : ℕ) (hm : m ≤ L - j.1) : Type :=
  Γ.Node ⟨j.1 + m, by omega⟩
private def truncNodes (j : Fin L) (p q : Γ.Node j.succ) (hlt : p < q) :
    ∀ (m : ℕ) (hm : m ≤ L - j.1), Finset (TruncNode Γ j m hm)
  | 0, _ => {Γ.parent j p} | 1, _ => Finset.cons p {q} (Finset.notMem_singleton.mpr hlt.ne)
  | n + 2, _ =>
    (truncNodes j p q hlt (n + 1) (by omega)).biUnion (Γ.children ⟨j.1 + (n + 1), by omega⟩)
private theorem parent_mem_truncNodes (j : Fin L) (p q : Γ.Node j.succ) (hpq : Γ.Siblings j p q)
    (hlt : p < q) (r : Fin (L - j.1)) (hm0 : r.1 ≤ L - j.1) (hm1 : r.1 + 1 ≤ L - j.1)
    {x : TruncNode Γ j (r.1 + 1) hm1} (hx : x ∈ truncNodes Γ j p q hlt (r.1 + 1) hm1) :
    Γ.parent ⟨j.1 + r.1, by omega⟩ x ∈ truncNodes Γ j p q hlt r.1 hm0 := by
  rcases r with ⟨_ | n, _⟩
  · dsimp only [truncNodes] at hx ⊢; rw [Finset.mem_singleton]
    exact (Finset.mem_cons.mp hx).elim (fun h ↦ h ▸ rfl) fun h ↦
      (Finset.mem_singleton.mp h) ▸ (Γ.siblings_iff.mp hpq).symm
  · obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx; exact (Γ.mem_children_iff.mp hxu) ▸ hu
private theorem exists_child_truncNodes (j : Fin L) (p q : Γ.Node j.succ) (hlt : p < q)
    (r : Fin (L - j.1)) (hm0 : r.1 ≤ L - j.1) (hm1 : r.1 + 1 ≤ L - j.1)
    {u : TruncNode Γ j r.1 hm0} (hu : u ∈ truncNodes Γ j p q hlt r.1 hm0) :
    ∃ x : TruncNode Γ j (r.1 + 1) hm1, x ∈ truncNodes Γ j p q hlt (r.1 + 1) hm1 ∧
      Γ.parent ⟨j.1 + r.1, by omega⟩ x = u := by
  rcases r with ⟨_ | n, _⟩
  · dsimp only [truncNodes] at hu ⊢; rw [Finset.mem_singleton] at hu; subst hu
    exact ⟨p, Finset.mem_cons_self _ _, rfl⟩
  · obtain ⟨x, hx⟩ := Γ.children_nonempty ⟨j.1 + (n + 1), by omega⟩ u
    exact ⟨x, Finset.mem_biUnion.mpr ⟨u, hu, hx⟩, Γ.mem_children_iff.mp hx⟩
/-- Sibling-pair-truncated degeneracy graph $G_{\mathrm{trunc}}(i, p, q)$ (`sec:exponents`). -/
def siblingTruncGraph (j : Fin L) (p q : Γ.Node j.succ) (hpq : Γ.Siblings j p q) (hlt : p < q) :
    DegeneracyGraph (L - j.1) where
  layerCard k := (truncNodes Γ j p q hlt k.1 (by omega)).card
  layerCard_zero := by simp [truncNodes]
  parent r v := let s1 := truncNodes Γ j p q hlt (r.1 + 1) (by omega)
    ⟨ordRank _ (Γ.parent ⟨j.1 + r.1, by omega⟩ (s1.orderEmbOfFin rfl v)), ordRank_lt_card
      (parent_mem_truncNodes Γ j p q hpq hlt r _ _ (s1.orderEmbOfFin_mem rfl v))⟩
  parent_mono r v₁ v₂ hv := let s1 := truncNodes Γ j p q hlt (r.1 + 1) (by omega)
    (ordRank_strictMonoOn _).monotoneOn
      (parent_mem_truncNodes Γ j p q hpq hlt r _ _ (s1.orderEmbOfFin_mem rfl v₁))
      (parent_mem_truncNodes Γ j p q hpq hlt r _ _ (s1.orderEmbOfFin_mem rfl v₂))
      (Γ.parent_mono ⟨j.1 + r.1, by omega⟩ ((s1.orderEmbOfFin rfl).monotone hv))
  parent_surjective r u := by
    let s0 := truncNodes Γ j p q hlt r.1 (by omega)
    let s1 := truncNodes Γ j p q hlt (r.1 + 1) (by omega)
    obtain ⟨x, hx, hpx⟩ := exists_child_truncNodes Γ j p q hlt r _ _ (s0.orderEmbOfFin_mem rfl u)
    exact ⟨⟨ordRank s1 x, ordRank_lt_card hx⟩, Fin.ext (by
      dsimp only; rw [orderEmbOfFin_ordRank hx, hpx]; exact ordRank_orderEmbOfFin s0 u)⟩
/-- Order embedding of layer $k$ of `siblingTruncGraph` into layer $j + k$ of $\Gamma$. -/
def siblingTruncEmb (j : Fin L) (p q : Γ.Node j.succ) (hpq : Γ.Siblings j p q) (hlt : p < q)
    (k : Fin ((L - j.1) + 1)) : (Γ.siblingTruncGraph j p q hpq hlt).Node k ↪o
      Γ.Node ⟨j.1 + k.1, by omega⟩ := (truncNodes Γ j p q hlt k.1 (by omega)).orderEmbOfFin rfl
@[simp] theorem layerCard_siblingTruncGraph_one (j : Fin L) (p q : Γ.Node j.succ)
    (hpq : Γ.Siblings j p q) (hlt : p < q) : (Γ.siblingTruncGraph j p q hpq hlt).layerCard
      ⟨1, by omega⟩ = 2 := by
  change (Finset.cons p {q} (Finset.notMem_singleton.mpr hlt.ne)).card = 2
  rw [Finset.card_cons, Finset.card_singleton]
private theorem map_children_siblingTruncGraph (j : Fin L) (p q : Γ.Node j.succ)
    (hpq : Γ.Siblings j p q) (hlt : p < q) (r : Fin (L - j.1)) (hr : 1 ≤ r.1)
    (u : (Γ.siblingTruncGraph j p q hpq hlt).Node r.castSucc) :
    ((Γ.siblingTruncGraph j p q hpq hlt).children r u).map
      (Γ.siblingTruncEmb j p q hpq hlt r.succ).toEmbedding =
      Γ.children ⟨j.1 + r.1, by omega⟩ (Γ.siblingTruncEmb j p q hpq hlt r.castSucc u) := by
  let s0 := truncNodes Γ j p q hlt r.1 (by omega)
  let s1 := truncNodes Γ j p q hlt (r.1 + 1) (by omega)
  ext y; refine (mem_map_orderEmbOfFin s1 _ y).trans (Iff.trans ?_ Γ.mem_children_iff.symm)
  refine ⟨fun ⟨hy, hw⟩ ↦ ?_, fun hy ↦ ?_⟩
  · have hEq := congrArg Fin.val ((mem_children_iff _).mp hw)
    dsimp only [siblingTruncGraph] at hEq; rw [orderEmbOfFin_ordRank hy] at hEq
    exact eq_of_ordRank_eq (parent_mem_truncNodes Γ j p q hpq hlt r _ _ hy)
      (s0.orderEmbOfFin_mem rfl u) (hEq.trans (ordRank_orderEmbOfFin s0 _).symm)
  · have hyMem : y ∈ s1 := by
      rcases r with ⟨_ | n, _⟩; · simp at hr
      · exact Finset.mem_biUnion.mpr ⟨_, s0.orderEmbOfFin_mem rfl u, Γ.mem_children_iff.mpr hy⟩
    refine ⟨hyMem, (mem_children_iff _).mpr (Fin.ext ?_)⟩; dsimp only [siblingTruncGraph]
    rw [orderEmbOfFin_ordRank hyMem, hy]; exact ordRank_orderEmbOfFin s0 u
/-- Equivalence reindexing tuples from `Fin ((L - j.1) - 1)` to `Fin (L - j.succ.1)`. -/
def truncTupleEquiv (j : Fin L) : (Fin ((L - j.1) - 1) → ℕ+) ≃ (Fin (L - (j.1 + 1)) → ℕ+) :=
  ⟨fun d r ↦ d ⟨r.1, by have := r.isLt; omega⟩, fun d' r ↦ d' ⟨r.1, by have := r.isLt; omega⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp] theorem truncTupleEquiv_apply (j : Fin L) (d : Fin ((L - j.1) - 1) → ℕ+)
    (r : Fin (L - (j.1 + 1))) : truncTupleEquiv j d r =
      d ⟨r.1, by have := r.isLt; omega⟩ := by rfl
private theorem mem_survivingSet_siblingTruncGraph_iff (j : Fin L) (p q : Γ.Node j.succ)
    (hpq : Γ.Siblings j p q) (hlt : p < q) (k : Fin ((L - j.1) + 1)) (hk : 1 ≤ k.1)
    (d : Fin ((L - j.1) - k.1) → ℕ+) (v : (Γ.siblingTruncGraph j p q hpq hlt).Node k) :
    v ∈ (Γ.siblingTruncGraph j p q hpq hlt).survivingSet k d ↔
      Γ.siblingTruncEmb j p q hpq hlt k v ∈
        Γ.survivingSet _ (fun s ↦ d ⟨s.1, by have hs := s.isLt; dsimp only at hs; omega⟩) := by
  induction k using Fin.reverseInduction with
  | last => refine iff_of_true (by simp) ((show ∀ m, m = Fin.last L → ∀ e (w : Γ.Node m),
      w ∈ Γ.survivingSet m e by rintro _ rfl e w; simp) _ (by ext; simp) _ _)
  | cast r ih =>
    let step : Fin L := ⟨j.1 + r.1, by omega⟩; let d0 : Fin (L - step.castSucc.1) → ℕ+ :=
      fun s ↦ d ⟨s.1, by have hs := s.isLt; dsimp only [Fin.val_castSucc, step] at hs ⊢; omega⟩
    rw [mem_survivingSet_castSucc]; change (contHead r d).1 ≤ _ ↔
      Γ.siblingTruncEmb j p q hpq hlt r.castSucc v ∈ Γ.survivingSet step.castSucc d0
    rw [Γ.mem_survivingSet_castSucc, show contHead r d = contHead step d0 by
      rw [contHead_apply, contHead_apply]]
    have hTail : (fun s : Fin (L - step.succ.1) ↦ contTail r d ⟨s.1, by
      have hs := s.isLt; dsimp only [Fin.val_succ, step] at hs ⊢; omega⟩) = contTail step d0 :=
      funext fun s ↦ by simp only [contTail_apply, d0]
    have hih (w) : w ∈ (Γ.siblingTruncGraph j p q hpq hlt).survivingSet r.succ (contTail r d) ↔
        Γ.siblingTruncEmb j p q hpq hlt r.succ w ∈ Γ.survivingSet step.succ (contTail step d0)
      := by rw [ih (Nat.succ_pos r.1) (contTail r d) w]; dsimp only [step]; rw [← hTail]; rfl
    suffices (((Γ.siblingTruncGraph j p q hpq hlt).children r v ∩ (Γ.siblingTruncGraph j p q
        hpq hlt).survivingSet r.succ (contTail r d)).map (Γ.siblingTruncEmb j p q hpq hlt
        r.succ).toEmbedding) = Γ.children step (Γ.siblingTruncEmb j p q hpq hlt r.castSucc v) ∩
        Γ.survivingSet step.succ (contTail step d0) by rw [← this, Finset.card_map]
    rw [Finset.map_inter, map_children_siblingTruncGraph Γ j p q hpq hlt r hk v]; ext y
    simp only [Finset.mem_inter, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨hy, w, hw, hwy⟩ ↦ ⟨hy, hwy ▸ (hih w).mp hw⟩, fun ⟨hy, hyS⟩ ↦ ⟨hy, ?_⟩⟩
    rw [← map_children_siblingTruncGraph Γ j p q hpq hlt r hk v] at hy
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hy; exact ⟨w, (hih w).mpr hyS, rfl⟩
/-- `siblingTruncEmb` maps layer-$1$ survival onto $\{p, q\} \cap S^{(j+1)}_{[d']}(\Gamma)$. -/
theorem map_survivingSet_one_siblingTruncGraph (j : Fin L) (p q : Γ.Node j.succ)
    (hpq : Γ.Siblings j p q) (hlt : p < q) (d : Fin ((L - j.1) - 1) → ℕ+) :
    ((Γ.siblingTruncGraph j p q hpq hlt).survivingSet ⟨1, by omega⟩ d).map
      (Γ.siblingTruncEmb j p q hpq hlt ⟨1, by omega⟩).toEmbedding =
      ({p, q} : Finset (Γ.Node j.succ)) ∩ Γ.survivingSet j.succ (truncTupleEquiv j d) := by
  let s1 := truncNodes Γ j p q hlt 1 (by omega)
  ext y; rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  refine (mem_map_orderEmbOfFin s1 _ y).trans ⟨fun ⟨hy, hv⟩ ↦
    ⟨(Finset.mem_cons.mp hy).imp_right Finset.mem_singleton.mp, ?_⟩, fun ⟨hy, hyS⟩ ↦ ?_⟩
  · exact (orderEmbOfFin_ordRank hy : Γ.siblingTruncEmb j p q hpq hlt ⟨1, by omega⟩ _ = y) ▸
      (mem_survivingSet_siblingTruncGraph_iff Γ j p q hpq hlt ⟨1, by omega⟩ le_rfl d _).mp hv
  · have hyMem : y ∈ s1 := Finset.mem_cons.mpr (hy.imp_right Finset.mem_singleton.mpr)
    exact ⟨hyMem, (mem_survivingSet_siblingTruncGraph_iff Γ j p q hpq hlt ⟨1, by omega⟩ le_rfl
      d _).mpr ((orderEmbOfFin_ordRank hyMem : _ = y).symm ▸ hyS)⟩
/-- Layer-$1$ survival in `siblingTruncGraph` has cardinality $2$ iff both $p$ and $q$ survive. -/
theorem card_survivingSet_one_siblingTruncGraph_eq_two_iff (j : Fin L) (p q : Γ.Node j.succ)
    (hpq : Γ.Siblings j p q) (hlt : p < q) (d : Fin ((L - j.1) - 1) → ℕ+) :
    ((Γ.siblingTruncGraph j p q hpq hlt).survivingSet ⟨1, by omega⟩ d).card = 2 ↔
      p ∈ Γ.survivingSet j.succ (truncTupleEquiv j d) ∧
        q ∈ Γ.survivingSet j.succ (truncTupleEquiv j d) := by
  let S := Γ.survivingSet j.succ (truncTupleEquiv j d)
  rw [← Finset.card_map (Γ.siblingTruncEmb j p q hpq hlt ⟨1, by omega⟩).toEmbedding,
    Γ.map_survivingSet_one_siblingTruncGraph j p q hpq hlt d,
    ← (by rw [Finset.inter_eq_left, Finset.insert_subset_iff, Finset.singleton_subset_iff] :
      ({p, q} : Finset _) ∩ S = {p, q} ↔ p ∈ S ∧ q ∈ S)]
  exact ⟨fun h ↦ Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    (by rw [Finset.card_pair hlt.ne, h]), fun h ↦ by rw [h, Finset.card_pair hlt.ne]⟩
/-- **Sibling-difference exponent** $\mathrm{Exp}(i, p, q)$ (`eq:expfinal`, `eq:exptrunc`). -/
def siblingExp (j : Fin L) (p q : Γ.Node j.succ) (hpq : Γ.Siblings j p q) (hlt : p < q) : ℕ :=
  if j.1 + 1 = L then 1 else let G := Γ.siblingTruncGraph j p q hpq hlt
    ((G.contBox ⟨1, by omega⟩).filter fun d ↦ (G.survivingSet ⟨1, by omega⟩ d).card = 2).card
theorem siblingExp_def (j : Fin L) (p q : Γ.Node j.succ) (hpq : Γ.Siblings j p q) (hlt : p < q) :
    Γ.siblingExp j p q hpq hlt = if j.1 + 1 = L then 1 else
      let G := Γ.siblingTruncGraph j p q hpq hlt; ((G.contBox ⟨1, by omega⟩).filter fun d ↦
        (G.survivingSet ⟨1, by omega⟩ d).card = 2).card := by rfl
@[simp] theorem siblingExp_of_succ_eq (j : Fin L) (hj : j.1 + 1 = L) (p q : Γ.Node j.succ)
    (hpq : Γ.Siblings j p q) (hlt : p < q) : Γ.siblingExp j p q hpq hlt = 1 := by
  simp [siblingExp, hj]
private theorem siblingExp_eq_card_filter_two (j : Fin L) (p q : Γ.Node j.succ)
    (hpq : Γ.Siblings j p q) (hlt : p < q) : let G := Γ.siblingTruncGraph j p q hpq hlt
    Γ.siblingExp j p q hpq hlt = ((G.contBox ⟨1, by omega⟩).filter fun d ↦
      (G.survivingSet ⟨1, by omega⟩ d).card = 2).card := by
  intro G; rw [siblingExp_def]; split_ifs with hj
  · have hlast : (⟨1, by omega⟩ : Fin ((L - j.1) + 1)) = Fin.last (L - j.1) := by ext; simp; omega
    rw [Finset.filter_true_of_mem fun d _ ↦ by
      rw [((show ∀ m, m = Fin.last (L - j.1) → ∀ d, G.survivingSet m d = Finset.univ by
        rintro _ rfl d; simp) _ hlast d), Finset.card_univ, Fintype.card_fin]
      exact Γ.layerCard_siblingTruncGraph_one j p q hpq hlt]
    exact ((show ∀ m, m = Fin.last (L - j.1) → (G.contBox m).card = 1 by
      rintro _ rfl; exact G.card_contBox_last) _ hlast).symm
  · rfl
/-- Point-count form of the overlap-volume formula (`prop:overlap`, `eq:higheroverlap`). -/
theorem siblingExp_eq_card_inter_nodeYoungPoints (j : Fin L) (p q : Γ.Node j.succ)
    (hpq : Γ.Siblings j p q) (hlt : p < q) : Γ.siblingExp j p q hpq hlt =
      (Γ.nodeYoungPoints j.succ p ∩ Γ.nodeYoungPoints j.succ q).card := by
  rw [siblingExp_eq_card_filter_two]; let G := Γ.siblingTruncGraph j p q hpq hlt
  refine Finset.card_bij (fun d _ ↦ truncTupleEquiv j d) (fun d hd ↦ ?_) (fun _ _ _ _ hEq ↦
    (truncTupleEquiv j).injective hEq) (fun d' hd' ↦ ?_)
  · obtain ⟨hp, hq⟩ := (Γ.card_survivingSet_one_siblingTruncGraph_eq_two_iff j p q hpq hlt d).mp
      (Finset.mem_filter.mp hd).2
    exact Finset.mem_inter.mpr
      ⟨Γ.mem_nodeYoungPoints_iff.mpr hp, Γ.mem_nodeYoungPoints_iff.mpr hq⟩
  · obtain ⟨hp, hq⟩ := Finset.mem_inter.mp hd'; let d := (truncTupleEquiv j).symm d'
    have h2 : (G.survivingSet ⟨1, by omega⟩ d).card = 2 := by
      rw [Γ.card_survivingSet_one_siblingTruncGraph_eq_two_iff, Equiv.apply_symm_apply]
      exact ⟨Γ.mem_nodeYoungPoints_iff.mp hp, Γ.mem_nodeYoungPoints_iff.mp hq⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (h2.symm ▸ Nat.zero_lt_two)
    exact ⟨d, Finset.mem_filter.mpr ⟨G.mem_contBox_of_mem_survivingSet hv, h2⟩,
      Equiv.apply_symm_apply _ d'⟩
/-- **Exponent as overlap volume** (`prop:overlap`, `eq:higheroverlap`). -/
theorem siblingExp_eq_card_inter_nodeYoungDiagram (j : Fin L) (p q : Γ.Node j.succ)
    (hpq : Γ.Siblings j p q) (hlt : p < q) : Γ.siblingExp j p q hpq hlt =
      ((Γ.nodeYoungDiagram j.succ p).cells ∩ (Γ.nodeYoungDiagram j.succ q).cells).card := by
  rw [Γ.card_inter_cells_nodeYoungDiagram,
    Γ.siblingExp_eq_card_inter_nodeYoungPoints j p q hpq hlt]
/-- Graph-monomial count of $\mathrm{Exp}(i, p, q)$ containing the first generator. -/
theorem card_filter_graphMonomialFinset_siblingTruncGraph (R : Type*) [CommSemiring R]
    [Nontrivial R] (j : Fin L) (p q : Γ.Node j.succ) (hpq : Γ.Siblings j p q) (hlt : p < q) :
    let G := Γ.siblingTruncGraph j p q hpq hlt
    ((G.graphMonomialFinset R (by omega)).filter fun m ↦ 1 ≤ m.degreeOf ⟨0, by omega⟩).card =
      Γ.siblingExp j p q hpq hlt := by
  classical
  intro G; let hL' : 1 ≤ L - j.1 := by omega
  let adm := (Finset.univ : Finset G.FinalNode).image (G.rankDataOfNode hL')
  have hadm (r) : r ∈ adm ↔ r.a < (G.survivingSet (⟨0, hL'⟩ : Fin _).succ r.cont).card := by
    rw [Finset.mem_image, ← G.isAdmissibleRankData_iff_lt hL' r]
    exact ⟨fun ⟨T, _, hr⟩ ↦ hr ▸ G.isAdmissibleRankData_rankDataOfNode hL' T,
      fun hr ↦ ⟨_, Finset.mem_univ _, G.rankDataOfNode_nodeOfRankData hL' ⟨r, hr⟩⟩⟩
  rw [show G.graphMonomialFinset R hL' = adm.image (graphMonomialPoly R) by
    rw [G.graphMonomialFinset_def, Finset.image_image]; ext m; simp [graphMonomial_def],
    Finset.filter_image, Finset.card_image_of_injective _ (graphMonomialPoly_injective R hL'),
    show (adm.filter fun m ↦ 1 ≤ (graphMonomialPoly R m).degreeOf ⟨0, hL'⟩) =
      adm.filter fun r ↦ 1 ≤ r.a from Finset.filter_congr fun r _ ↦ by
        rw [graphMonomialPoly_def, MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero]
        change 1 ≤ r.expVec ⟨0, hL'⟩ ↔ _; rw [RankData.expVec_zero hL' r],
    siblingExp_eq_card_filter_two Γ j p q hpq hlt, ← Finset.card_image_of_injective _
      (fun _ _ h ↦ by injection h : Function.Injective fun d ↦ (⟨1, d⟩ : RankData (L - j.1)))]
  congr 1; ext ⟨a, d⟩; simp only [Finset.mem_filter, hadm, Finset.mem_image]
  refine ⟨fun ⟨hltC, ha1⟩ ↦ ?_, fun ⟨d', ⟨_, h2⟩, hEq⟩ ↦ ?_⟩
  · have h2 : (G.survivingSet (⟨0, hL'⟩ : Fin _).succ d).card = 2 := by
      have hle : (G.survivingSet (⟨0, hL'⟩ : Fin _).succ d).card ≤ 2 :=
        (Finset.card_le_univ _).trans_eq ((Finset.card_univ.trans (Fintype.card_fin _)).trans
          (Γ.layerCard_siblingTruncGraph_one j p q hpq hlt))
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (h2.symm ▸ Nat.zero_lt_two)
    exact ⟨d, ⟨G.mem_contBox_of_mem_survivingSet hv, h2⟩, RankData.ext (by dsimp; omega) rfl⟩
  · injection hEq with ha hd; subst ha hd
    have h2' : (G.survivingSet (⟨0, hL'⟩ : Fin (L - j.1)).succ d').card = 2 := h2; omega
private theorem existsUnique_finalNode_ancestor_and_tailFrom (hL : 1 ≤ L) (j : Fin L)
    (q : Γ.Node j.succ) (d : Fin (L - j.succ.1) → ℕ+) (hq : q ∈ Γ.survivingSet j.succ d) :
    ∃! T : Γ.FinalNode, Γ.ancestor T j.succ = q ∧ (Γ.rankDataOfNode hL T).tailFrom j = d := by
  rcases j with ⟨m, hm⟩; induction m with
  | zero =>
    let j0 : Fin L := ⟨0, hm⟩; let r : RankData L := ⟨ordRank (Γ.survivingSet j0.succ d) q, d⟩
    have hr := (Γ.isAdmissibleRankData_iff_lt hL r).mpr (ordRank_lt_card hq)
    refine ⟨Γ.nodeOfRankData hL ⟨r, hr⟩, ⟨?_, by rw [Γ.rankDataOfNode_nodeOfRankData,
      RankData.tailFrom_zero hm]⟩, fun T' ⟨hT'q, hT'd⟩ ↦ ?_⟩
    · obtain ⟨hmem, hord⟩ := Γ.ancestor_nodeOfRankData_mem_and_ordRank hL ⟨r, hr⟩ j0
      dsimp only at hmem hord; rw [RankData.tailFrom_zero hm r,
        Γ.admissibleChildren_zero] at hmem hord; rw [RankData.expVec_zero hm r] at hord
      exact eq_of_ordRank_eq hmem hq hord
    · have hcont : (Γ.rankDataOfNode hL T').cont = d := by rwa [RankData.tailFrom_zero hm] at hT'd
      have hord := Γ.ordRank_ancestor_eq_expVec_rankDataOfNode hL T' j0
      rw [RankData.tailFrom_zero hm, Γ.admissibleChildren_zero, hcont, hT'q, RankData.expVec_zero
        hm] at hord; exact (Γ.nodeOfRankData_admissibleRankDataOfNode hL T').symm.trans
        (congrArg _ ((Γ.admissibleRankDataOfNode_def hL T').trans (Subtype.ext
          (RankData.ext hord.symm hcont))))
  | succ m ih =>
    let jm : Fin L := ⟨m, by omega⟩; let jm1 : Fin L := ⟨m + 1, hm⟩
    let i1 : Fin (L - 1) := ⟨m, by omega⟩; let u : Γ.Node jm.succ := Γ.parent jm1 q
    let sj := Γ.admissibleChildren jm1 u d
    have hqMem : q ∈ sj := Γ.mem_admissibleChildren_iff.mpr ⟨Γ.mem_children_iff.mpr rfl, hq⟩
    let dm1 : ℕ+ := (ordRank sj q).succPNat; let d' := contCons jm1 dm1 d
    have hdm1 : (dm1 : ℕ) = ordRank sj q + 1 := Nat.succPNat_coe _
    have huSurv : u ∈ Γ.survivingSet jm.succ d' := by
      change u ∈ Γ.survivingSet jm1.castSucc d'
      rw [Γ.mem_survivingSet_castSucc_iff_admissibleChildren, contHead_contCons,
        contTail_contCons]
      exact (hdm1 ▸ Nat.succ_le_of_lt (ordRank_lt_card hqMem) : (dm1 : ℕ) ≤ sj.card)
    refine (existsUnique_congr fun T ↦ ?_).mpr (ih (by omega) u d' huSurv)
    rw [RankData.tailFrom_eq_contCons (Γ.rankDataOfNode hL T) hm, contCons_eq_iff]
    refine ⟨fun ⟨hTq, hTd⟩ ↦ ?_, fun ⟨hTu, hdm, hTd⟩ ↦ ?_⟩
    · have hTu : Γ.ancestor T jm1.castSucc = u := by rw [Γ.ancestor_castSucc, hTq]
      have hord := Γ.ordRank_ancestor_eq_expVec_rankDataOfNode hL T jm1
      change ordRank _ _ = (Γ.rankDataOfNode hL T).expVec ⟨i1.1 + 1, hm⟩ at hord
      rw [hTu, hTd, hTq, RankData.expVec_succ] at hord; refine ⟨hTu, PNat.eq ?_, hTd⟩
      have := ((Γ.rankDataOfNode hL T).cont ⟨m, by omega⟩).pos; dsimp only [sj, i1] at hdm1 hord
      change ((Γ.rankDataOfNode hL T).cont _ : ℕ) = _; omega
    · change Γ.ancestor T jm1.castSucc = u at hTu
      have hmemT := Γ.ancestor_mem_admissibleChildren_rankDataOfNode hL T jm1
      have hordT := Γ.ordRank_ancestor_eq_expVec_rankDataOfNode hL T jm1
      change ordRank _ _ = (Γ.rankDataOfNode hL T).expVec ⟨i1.1 + 1, hm⟩ at hordT
      rw [hTu, hTd] at hmemT hordT; rw [RankData.expVec_succ, hdm] at hordT
      have hordEq : ordRank sj (Γ.ancestor T jm1.succ) = ordRank sj q := by
        have := dm1.pos; dsimp only [sj, i1] at hdm1 hordT ⊢; omega
      exact ⟨eq_of_ordRank_eq hmemT hqMem hordEq, hTd⟩
/-- **Diagonal-factor path multiplicity** (`sec:exponents`). -/
theorem card_finalNode_ancestor_eq_and_mem_earlierAdmissible (hL : 1 ≤ L) (j : Fin L)
    (p q : Γ.Node j.succ) (hpq : Γ.Siblings j p q) (hlt : p < q) :
    (Finset.univ.filter fun T : Γ.FinalNode ↦
      Γ.ancestor T j.succ = q ∧ p ∈ Γ.earlierAdmissible hL T j).card =
      Γ.siblingExp j p q hpq hlt := by
  rw [Γ.siblingExp_eq_card_inter_nodeYoungPoints j p q hpq hlt]
  refine Finset.card_bij (fun T _ ↦ (Γ.rankDataOfNode hL T).tailFrom j) (fun T hT ↦ ?_)
    (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_) (fun d hd ↦ ?_)
  · obtain ⟨_, hTq, hpAdm⟩ := Finset.mem_filter.mp hT; exact Finset.mem_inter.mpr
      ⟨Γ.mem_nodeYoungPoints_iff.mpr (Γ.mem_admissibleChildren_iff.mp
        (Γ.mem_earlierAdmissible_iff.mp hpAdm).1).2, Γ.mem_nodeYoungPoints_iff.mpr (hTq ▸
          (Γ.mem_admissibleChildren_iff.mp
            (Γ.ancestor_mem_admissibleChildren_rankDataOfNode hL T j)).2)⟩
  · have hq₁ := (Finset.mem_filter.mp hT₁).2.1; have hq₂ := (Finset.mem_filter.mp hT₂).2.1
    obtain ⟨_, _, huniq⟩ := Γ.existsUnique_finalNode_ancestor_and_tailFrom hL j q _ (hq₁ ▸
      (Γ.mem_admissibleChildren_iff.mp (Γ.ancestor_mem_admissibleChildren_rankDataOfNode
        hL T₁ j)).2); exact (huniq T₁ ⟨hq₁, rfl⟩).trans (huniq T₂ ⟨hq₂, hEq.symm⟩).symm
  · obtain ⟨hp, hq⟩ := Finset.mem_inter.mp hd; obtain ⟨T, ⟨hTq, hTd⟩, _⟩ :=
      Γ.existsUnique_finalNode_ancestor_and_tailFrom hL j q d (Γ.mem_nodeYoungPoints_iff.mp hq)
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTq, ?_⟩, hTd⟩
    rw [Γ.mem_earlierAdmissible_iff, Γ.mem_admissibleChildren_iff, Γ.mem_children_iff,
      Γ.ancestor_castSucc, hTq, hTd]
    exact ⟨⟨Γ.siblings_iff.mp hpq, Γ.mem_nodeYoungPoints_iff.mp hp⟩, hlt⟩
/-- **Stacking height** $h_p(c) = |R_{j+1}(p; c)|$ above floor tuple $c$ (`eq:stacking`). -/
def stackingHeight (j : Fin L) (p : Γ.Node j.castSucc) (c : Fin (L - j.succ.1) → ℕ+) : ℕ :=
  (Γ.admissibleChildren j p c).card
theorem stackingHeight_def (j : Fin L) (p : Γ.Node j.castSucc) (c : Fin (L - j.succ.1) → ℕ+) :
    Γ.stackingHeight j p c = (Γ.admissibleChildren j p c).card := by rfl
/-- Children-diagram count $h_p(c) = \#\{u \in \mathrm{Ch}_{j+1}(p) : c \in \mathcal{Y}(u)\}$. -/
theorem stackingHeight_eq_card_children_mem (j : Fin L) (p : Γ.Node j.castSucc)
    (c : Fin (L - j.succ.1) → ℕ+) : Γ.stackingHeight j p c = ((Γ.children j p).filter fun u ↦
      c ∈ Γ.nodeYoungPoints j.succ u).card := by
  rw [stackingHeight_def, admissibleChildren_def]; congr 1; ext u
  simp only [Finset.mem_inter, Finset.mem_filter, mem_nodeYoungPoints_iff]
/-- Stacking height $h_p(c)$ is antitone in the floor tuple $c$. -/
theorem stackingHeight_anti (j : Fin L) (p : Γ.Node j.castSucc) {c' c : Fin (L - j.succ.1) → ℕ+}
    (hc : c' ≤ c) : Γ.stackingHeight j p c ≤ Γ.stackingHeight j p c' :=
  Finset.card_le_card (Γ.admissibleChildren_anti j p hc)
private theorem stackingHeight_last {hL : 1 ≤ L} (p : Γ.Node (lastStep hL).castSucc)
    (c : Fin (L - (lastStep hL).succ.1) → ℕ+) : Γ.stackingHeight (lastStep hL) p c =
      (Γ.children (lastStep hL) p).card := by
  rw [stackingHeight_def, Γ.admissibleChildren_last (hL := hL)]
private theorem stackingHeight_eq_zero_of_notMem_contBox (j : Fin L) (p : Γ.Node j.castSucc)
    {c : Fin (L - j.succ.1) → ℕ+} (hc : c ∉ Γ.contBox j.succ) : Γ.stackingHeight j p c = 0 := by
  rw [Γ.stackingHeight_eq_card_children_mem, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ hmem ↦ hc (Γ.mem_contBox_of_mem_survivingSet (Γ.mem_nodeYoungPoints_iff.mp hmem))
/-- Allowed first-coordinate values $(t, c) \in \mathcal{Y}(p) \iff t \le h_p(c)$. -/
theorem mem_nodeYoungPoints_contCons_iff (j : Fin L) (p : Γ.Node j.castSucc) (t : ℕ+)
    (c : Fin (L - j.succ.1) → ℕ+) :
    contCons j t c ∈ Γ.nodeYoungPoints j.castSucc p ↔ (t : ℕ) ≤ Γ.stackingHeight j p c := by
  rw [mem_nodeYoungPoints_iff, Γ.mem_survivingSet_castSucc_iff_admissibleChildren,
    contHead_contCons, contTail_contCons, stackingHeight_def]; rfl
theorem mem_nodeYoungPoints_castSucc_iff (j : Fin L) (p : Γ.Node j.castSucc)
    (d : Fin (L - j.castSucc.1) → ℕ+) : d ∈ Γ.nodeYoungPoints j.castSucc p ↔
      ((contHead j d : ℕ+) : ℕ) ≤ Γ.stackingHeight j p (contTail j d) := by
  conv_lhs => rw [← contCons_contHead_contTail j d]
  exact Γ.mem_nodeYoungPoints_contCons_iff j p (contHead j d) (contTail j d)
/-- **Profile-overlap sum formula** (`eq:profileoverlap`). -/
theorem card_inter_nodeYoungPoints_castSucc_eq_sum_min (j : Fin L) (p q : Γ.Node j.castSucc) :
    (Γ.nodeYoungPoints j.castSucc p ∩ Γ.nodeYoungPoints j.castSucc q).card =
      ∑ c ∈ Γ.contBox j.succ, min (Γ.stackingHeight j p c) (Γ.stackingHeight j q c) := by
  let S := (Γ.contBox j.succ).sigma fun c ↦ Finset.range (min (Γ.stackingHeight j p c)
    (Γ.stackingHeight j q c))
  rw [show ∑ c ∈ Γ.contBox j.succ, min (Γ.stackingHeight j p c) (Γ.stackingHeight j q c) = S.card
    by simp [S]]; symm; refine Finset.card_bij (fun x _ ↦ contCons j x.2.succPNat x.1)
    (fun ⟨c, k⟩ hx ↦ ?_) (fun ⟨c₁, k₁⟩ _ ⟨c₂, k₂⟩ _ hEq ↦ ?_) (fun d hd ↦ ?_)
  · have hk := lt_min_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hx).2)
    rw [Finset.mem_inter, Γ.mem_nodeYoungPoints_contCons_iff, Γ.mem_nodeYoungPoints_contCons_iff,
      Nat.succPNat_coe]; omega
  · obtain ⟨hk, rfl⟩ := (contCons_eq_iff j).mp hEq
    have := congrArg PNat.val hk; simp only [Nat.succPNat_coe] at this; congr; omega
  · obtain ⟨hp, hq⟩ := Finset.mem_inter.mp hd; rw [Γ.mem_nodeYoungPoints_castSucc_iff] at hp hq
    have hc : contTail j d ∈ Γ.contBox j.succ := by
      by_contra hn; exact (lt_of_lt_of_le (contHead j d).pos hp).ne'
        (Γ.stackingHeight_eq_zero_of_notMem_contBox j p hn)
    refine ⟨⟨contTail j d, (contHead j d).natPred⟩, Finset.mem_sigma.mpr ⟨hc, ?_⟩, ?_⟩
    · dsimp only [PNat.natPred]; rw [Finset.mem_range, lt_min_iff]; have := (contHead j d).pos
      omega
    · dsimp only; rw [PNat.succPNat_natPred, contCons_contHead_contTail]
/-- Volume of $\mathcal{Y}(p)$ as the sum of stacking heights $h_p(c)$ over $c$. -/
theorem card_nodeYoungPoints_castSucc_eq_sum (j : Fin L) (p : Γ.Node j.castSucc) :
    (Γ.nodeYoungPoints j.castSucc p).card = ∑ c ∈ Γ.contBox j.succ, Γ.stackingHeight j p c := by
  simpa using Γ.card_inter_nodeYoungPoints_castSucc_eq_sum_min j p p
/-- Casts a node across propositionally equal layer indices. -/
abbrev castNode {i₁ i₂ : Fin (L + 1)} (h : i₁ = i₂) (p : Γ.Node i₁) : Γ.Node i₂ :=
  Fin.cast (congrArg Γ.layerCard h) p
private theorem card_inter_nodeYoungPoints_cast {i₁ i₂ : Fin (L + 1)} (h : i₁ = i₂) (p q :
    Γ.Node i₁) : (Γ.nodeYoungPoints i₁ p ∩ Γ.nodeYoungPoints i₁ q).card = (Γ.nodeYoungPoints i₂
      (Γ.castNode h p) ∩ Γ.nodeYoungPoints i₂ (Γ.castNode h q)).card := by cases h; rfl
private theorem mem_nodeYoungPoints_cast {i₁ i₂ : Fin (L + 1)} (h : i₁ = i₂) (p : Γ.Node i₁)
    (d : Fin (L - i₁.1) → ℕ+) : d ∈ Γ.nodeYoungPoints i₁ p ↔ (fun r ↦ d ⟨r.1, by
      subst h; exact r.isLt⟩) ∈ Γ.nodeYoungPoints i₂ (Γ.castNode h p) := by cases h; rfl
private theorem card_contBox_eq_one_of_eq_last {k : Fin (L + 1)} (hk : k = Fin.last L) :
    (Γ.contBox k).card = 1 := by subst hk; exact Γ.card_contBox_last
/-- **Depth $k = 1$ volume** (`sec:lowdepths`): $|\mathcal{Y}(p)| = |\mathrm{Ch}_L(p)|$. -/
theorem volume_nodeYoungDiagram_penultimate (hL1 : 1 ≤ L)
    (p : Γ.Node (lastStep hL1).castSucc) : (Γ.nodeYoungDiagram (lastStep hL1).castSucc p).volume =
      (Γ.children (lastStep hL1) p).card := by
  rw [volume_nodeYoungDiagram, Γ.card_nodeYoungPoints_castSucc_eq_sum (lastStep hL1) p]
  simp_rw [Γ.stackingHeight_last (hL := hL1) p]; rw [Finset.sum_const, smul_eq_mul,
    card_contBox_eq_one_of_eq_last Γ (by ext; simp; omega), one_mul]
/-- **Depth $k = 1$ exponent** (`eq:minchildren`). -/
theorem siblingExp_penultimate (hL2 : 2 ≤ L) (p q : Γ.Node (penultStep hL2).succ)
    (hpq : Γ.Siblings (penultStep hL2) p q) (hlt : p < q) :
    Γ.siblingExp (penultStep hL2) p q hpq hlt =
      min (Γ.children (lastStep (by omega)) (Γ.castNode (by ext; simp; omega) p)).card
        (Γ.children (lastStep (by omega)) (Γ.castNode (by ext; simp; omega) q)).card := by
  rw [Γ.siblingExp_eq_card_inter_nodeYoungPoints, card_inter_nodeYoungPoints_cast Γ
    (by ext; simp; omega : (penultStep hL2).succ = (lastStep (by omega)).castSucc),
    Γ.card_inter_nodeYoungPoints_castSucc_eq_sum_min (lastStep (by omega))]
  simp_rw [Γ.stackingHeight_last (hL := by omega)]; rw [Finset.sum_const, smul_eq_mul,
    card_contBox_eq_one_of_eq_last Γ (by ext; simp; omega), one_mul]
/-- **Depth $k = 2$ row profile** $\lambda_r(p)$ (`eq:partitionlambda`). -/
def partitionRowLen (hL2 : 2 ≤ L) (p : Γ.Node (penultStep hL2).castSucc) (r : ℕ+) : ℕ :=
  ((Γ.children (penultStep hL2) p).filter fun u ↦
    (r : ℕ) ≤ (Γ.children (lastStep (by omega)) (Γ.castNode (by ext; simp; omega) u)).card).card
theorem partitionRowLen_def (hL2 : 2 ≤ L) (p : Γ.Node (penultStep hL2).castSucc) (r : ℕ+) :
    Γ.partitionRowLen hL2 p r = ((Γ.children (penultStep hL2) p).filter fun u ↦ (r : ℕ) ≤
      (Γ.children (lastStep (by omega)) (Γ.castNode (by ext; simp; omega) u)).card).card := by rfl
private theorem partitionRowLen_eq_stackingHeight (hL2 : 2 ≤ L)
    (p : Γ.Node (penultStep hL2).castSucc) (c : Fin (L - (penultStep hL2).succ.1) → ℕ+) :
    Γ.stackingHeight (penultStep hL2) p c = Γ.partitionRowLen hL2 p (c ⟨0, by simp; omega⟩) := by
  rw [Γ.stackingHeight_eq_card_children_mem, partitionRowLen_def]; refine congrArg Finset.card
    (Finset.filter_congr fun u _ ↦ ?_); rw [mem_nodeYoungPoints_cast Γ (by ext; simp; omega :
      (penultStep hL2).succ = (lastStep (by omega)).castSucc) u c, mem_nodeYoungPoints_iff,
    Γ.mem_survivingSet_penultimate (hL := by omega), contHead_apply]; rfl
/-- Weak decrease $\lambda_1(p) \ge \lambda_2(p) \ge \dots$ (`eq:partitionlambda`). -/
theorem partitionRowLen_anti (hL2 : 2 ≤ L) (p : Γ.Node (penultStep hL2).castSucc) :
    Antitone (Γ.partitionRowLen hL2 p) := fun _ _ hr ↦ by
  rw [partitionRowLen_def, partitionRowLen_def]; exact Finset.card_le_card fun u hu ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
      (Subtype.coe_le_coe.mpr hr).trans (Finset.mem_filter.mp hu).2⟩
/-- **Canonical 2D `YoungDiagram`** of $p \in V_{L-2}$ (`eq:youngprofile`). -/
def nodeYoungDiagram2D (hL2 : 2 ≤ L) (p : Γ.Node (penultStep hL2).castSucc) : YoungDiagram :=
  (MultidimYoungDiagram.orderIsoYoungDiagram (castMultidim (by simp; omega)
    (Γ.nodeYoungDiagram (penultStep hL2).castSucc p))).transpose
@[simp] theorem mem_nodeYoungDiagram2D_iff (hL2 : 2 ≤ L) (p : Γ.Node (penultStep hL2).castSucc)
    (x : ℕ × ℕ) :
    x ∈ Γ.nodeYoungDiagram2D hL2 p ↔ x.2 < Γ.partitionRowLen hL2 p x.1.succPNat := by
  rw [nodeYoungDiagram2D, YoungDiagram.mem_transpose,
    MultidimYoungDiagram.mem_orderIsoYoungDiagram]; change ![x.2, x.1] ∈ (Γ.nodeYoungDiagram
    (penultStep hL2).castSucc p).cells.map (Equiv.piCongrLeft' (fun _ ↦ ℕ) (finCongr
      (by simp; omega))).toEmbedding ↔ _
  rw [Finset.mem_map_equiv, MultidimYoungDiagram.mem_cells, mem_nodeYoungDiagram_iff,
    Γ.mem_nodeYoungPoints_castSucc_iff, Γ.partitionRowLen_eq_stackingHeight hL2,
    contHead_apply, contTail_apply]; change (((![x.2, x.1] : Fin 2 → ℕ) 0).succPNat : ℕ) ≤
    Γ.partitionRowLen hL2 p ((![x.2, x.1] : Fin 2 → ℕ) 1).succPNat ↔ _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.succPNat_coe]; omega
@[simp] theorem rowLen_nodeYoungDiagram2D (hL2 : 2 ≤ L) (p : Γ.Node (penultStep hL2).castSucc)
    (i : ℕ) : (Γ.nodeYoungDiagram2D hL2 p).rowLen i = Γ.partitionRowLen hL2 p i.succPNat := by
  refine le_antisymm ?_ ?_ <;> by_contra h
  · have := (Γ.mem_nodeYoungDiagram2D_iff hL2 p (i, _)).mp (YoungDiagram.mem_iff_lt_rowLen.mpr
      (by have := not_le.mp h; omega)); dsimp only at this; omega
  · exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp ((Γ.mem_nodeYoungDiagram2D_iff hL2 p
      _).mpr (not_le.mp h)))
@[simp] theorem card_nodeYoungDiagram2D_eq_volume (hL2 : 2 ≤ L)
    (p : Γ.Node (penultStep hL2).castSucc) : (Γ.nodeYoungDiagram2D hL2 p).card =
      (Γ.nodeYoungDiagram (penultStep hL2).castSucc p).volume := by
  rw [nodeYoungDiagram2D, YoungDiagram.card_transpose,
    MultidimYoungDiagram.card_orderIsoYoungDiagram, MultidimYoungDiagram.volume_def,
    MultidimYoungDiagram.volume_def]; exact Finset.card_map _
/-- **Depth $k = 2$ exponent** (`eq:youngoverlap`). -/
theorem siblingExp_two_before_last (hL3 : 3 ≤ L) (p q : Γ.Node (antepenultStep hL3).succ)
    (hpq : Γ.Siblings (antepenultStep hL3) p q) (hlt : p < q) :
    Γ.siblingExp (antepenultStep hL3) p q hpq hlt =
      ∑ r ∈ Finset.Icc 1 ⟨Γ.layerCard (Fin.last L), Γ.layerCard_pos _⟩,
        min (Γ.partitionRowLen (by omega) (Γ.castNode (by ext; simp; omega) p) r)
          (Γ.partitionRowLen (by omega) (Γ.castNode (by ext; simp; omega) q) r) := by
  let jPen := penultStep (L := L) (by omega); have hidx : (⟨jPen.succ.1 + 0 + 1,
    by simp [jPen]; omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext (by simp [jPen]; omega)
  rw [Γ.siblingExp_eq_card_inter_nodeYoungPoints, card_inter_nodeYoungPoints_cast Γ (Fin.ext
    (by simp [jPen]; omega) : (antepenultStep hL3).succ = jPen.castSucc),
    Γ.card_inter_nodeYoungPoints_castSucc_eq_sum_min jPen]
  refine Finset.sum_bij (fun c _ ↦ c ⟨0, by simp [jPen]; omega⟩) (fun c hc ↦ ?_)
    (fun c₁ _ c₂ _ h0 ↦ ?_) (fun r hr ↦ ?_) (fun c _ ↦ by
      rw [Γ.partitionRowLen_eq_stackingHeight _ _ c, Γ.partitionRowLen_eq_stackingHeight _ _ c])
  · have hle := Γ.mem_contBox_iff.mp hc ⟨0, by simp [jPen]; omega⟩; dsimp only at hle
    rw [hidx] at hle; exact Finset.mem_Icc.mpr ⟨one_le, (PNat.coe_le_coe _ _).mp hle⟩
  · ext ⟨k, hk⟩; exact match k with | 0 => h0 | k + 1 => absurd hk (by simp [jPen]; omega)
  · refine ⟨fun _ ↦ r, Γ.mem_contBox_iff.mpr fun ⟨k, hk⟩ ↦ ?_, rfl⟩; rcases k with _ | k
    · dsimp only; rw [hidx]; exact (PNat.coe_le_coe _ _).mpr (Finset.mem_Icc.mp hr).2
    · simp [jPen] at hk; omega
/-- **Depth $k = 3$ height array** $\Lambda_{s, r}(p)$ (`eq:planepartition`). -/
def planeHeight (hL3 : 3 ≤ L) (p : Γ.Node (antepenultStep hL3).castSucc) (s r : ℕ+) : ℕ :=
  ((Γ.children (antepenultStep hL3) p).filter fun u ↦
    (s : ℕ) ≤ Γ.partitionRowLen (by omega) (Γ.castNode (by ext; simp; omega) u) r).card
theorem planeHeight_def (hL3 : 3 ≤ L) (p : Γ.Node (antepenultStep hL3).castSucc) (s r : ℕ+) :
    Γ.planeHeight hL3 p s r = ((Γ.children (antepenultStep hL3) p).filter fun u ↦ (s : ℕ) ≤
      Γ.partitionRowLen (by omega) (Γ.castNode (by ext; simp; omega) u) r).card := by rfl
private theorem planeHeight_eq_stackingHeight (hL3 : 3 ≤ L)
    (p : Γ.Node (antepenultStep hL3).castSucc) (c : Fin (L - (antepenultStep hL3).succ.1) → ℕ+) :
    Γ.stackingHeight (antepenultStep hL3) p c =
      Γ.planeHeight hL3 p (c ⟨0, by simp; omega⟩) (c ⟨1, by simp; omega⟩) := by
  rw [Γ.stackingHeight_eq_card_children_mem, planeHeight_def]; refine congrArg Finset.card
    (Finset.filter_congr fun u _ ↦ ?_); rw [mem_nodeYoungPoints_cast Γ (by ext; simp; omega :
      (antepenultStep hL3).succ = (penultStep (by omega)).castSucc) u c,
    Γ.mem_nodeYoungPoints_castSucc_iff (penultStep _), Γ.partitionRowLen_eq_stackingHeight
      (by omega), contHead_apply, contTail_apply]
/-- `planeHeight` is weakly decreasing in both $s$ and $r$ (`eq:planepartition`). -/
theorem planeHeight_anti (hL3 : 3 ≤ L) (p : Γ.Node (antepenultStep hL3).castSucc)
    {s₁ s₂ r₁ r₂ : ℕ+} (hs : s₁ ≤ s₂) (hr : r₁ ≤ r₂) :
    Γ.planeHeight hL3 p s₂ r₂ ≤ Γ.planeHeight hL3 p s₁ r₁ := by
  rw [planeHeight_def, planeHeight_def]; exact Finset.card_le_card fun u hu ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, (Subtype.coe_le_coe.mpr hs).trans
      ((Finset.mem_filter.mp hu).2.trans (Γ.partitionRowLen_anti (by omega) _ hr))⟩
private theorem planeHeight_eq_zero_of_lt (hL3 : 3 ≤ L) (p : Γ.Node (antepenultStep hL3).castSucc)
    {s r : ℕ+} (h : Γ.layerCard ⟨L - 1, by omega⟩ < (s : ℕ) ∨
      Γ.layerCard (Fin.last L) < (r : ℕ)) : Γ.planeHeight hL3 p s r = 0 := by
  let c : Fin (L - (antepenultStep hL3).succ.1) → ℕ+ := fun k ↦ if k.1 = 0 then s else r
  rw [show Γ.planeHeight hL3 p s r = Γ.stackingHeight (antepenultStep hL3) p c by
    rw [Γ.planeHeight_eq_stackingHeight hL3 p c]; simp [c]]
  refine Γ.stackingHeight_eq_zero_of_notMem_contBox _ p fun hmem ↦ ?_; rcases h with hs | hr
  · have h0 : (s : ℕ) ≤ _ := Γ.mem_contBox_iff.mp hmem ⟨0, by simp; omega⟩
    rw [show (⟨_ + 0 + 1, _⟩ : Fin (L + 1)) = ⟨L - 1, by omega⟩ by ext; simp; omega] at h0; omega
  · have h1 : (r : ℕ) ≤ _ := Γ.mem_contBox_iff.mp hmem ⟨1, by simp; omega⟩
    rw [show (⟨_ + 1 + 1, _⟩ : Fin (L + 1)) = Fin.last L by ext; simp; omega] at h1; omega
/-- **Canonical `PlanePartition`** of $p \in V_{L-3}$ (`eq:planeprofile`). -/
def nodePlanePartition (hL3 : 3 ≤ L) (p : Γ.Node (antepenultStep hL3).castSucc) :
    PlanePartition where
  entry i j := Γ.planeHeight hL3 p i.succPNat j.succPNat
  antitone _ _ _ _ hi hj := Γ.planeHeight_anti hL3 p ((PNat.coe_le_coe _ _).mp
    (Nat.succ_le_succ hi)) ((PNat.coe_le_coe _ _).mp (Nat.succ_le_succ hj))
  finite_support := ((Finset.range (Γ.layerCard ⟨L - 1, by omega⟩) ×ˢ Finset.range
    (Γ.layerCard (Fin.last L))).finite_toSet).subset fun ⟨_, _⟩ hij ↦ by
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hij ⊢
      by_contra hnot; exact hij (Γ.planeHeight_eq_zero_of_lt hL3 p (by simp; omega))
@[simp] theorem nodePlanePartition_apply (hL3 : 3 ≤ L) (p : Γ.Node (antepenultStep hL3).castSucc)
    (i j : ℕ) :
    Γ.nodePlanePartition hL3 p i j = Γ.planeHeight hL3 p i.succPNat j.succPNat := by rfl
/-- Cell membership for `ofPlanePartition (nodePlanePartition ...)` via `nodeYoungDiagram`. -/
theorem mem_ofPlanePartition_nodePlanePartition_iff (hL3 : 3 ≤ L)
    (p : Γ.Node (antepenultStep hL3).castSucc) (x : ℕ × ℕ × ℕ) :
    x ∈ SolidYoungDiagram.ofPlanePartition (Γ.nodePlanePartition hL3 p) ↔
      (fun m : Fin (L - (antepenultStep hL3).castSucc.1) ↦
        if m.1 = 0 then x.2.2 else if m.1 = 1 then x.1 else x.2.1) ∈
        Γ.nodeYoungDiagram (antepenultStep hL3).castSucc p := by
  rw [SolidYoungDiagram.mem_ofPlanePartition, nodePlanePartition_apply, mem_nodeYoungDiagram_iff,
    Γ.mem_nodeYoungPoints_castSucc_iff, Γ.planeHeight_eq_stackingHeight hL3 p,
    contHead_apply, contTail_apply, contTail_apply]
  have h0 : (0 + 1 : ℕ) ≠ 0 := by omega
  have h1 : (1 + 1 : ℕ) ≠ 0 := by omega
  have h2 : (1 + 1 : ℕ) ≠ 1 := by omega
  simp only [↓reduceIte, h0, h1, h2]; change x.2.2 < _ ↔ x.2.2 + 1 ≤ _; omega
@[simp] theorem volume_nodePlanePartition_eq_volume (hL3 : 3 ≤ L)
    (p : Γ.Node (antepenultStep hL3).castSucc) : (Γ.nodePlanePartition hL3 p).volume =
      (Γ.nodeYoungDiagram (antepenultStep hL3).castSucc p).volume := by
  let e : (ℕ × ℕ × ℕ) ≃ (Fin (L - (antepenultStep hL3).castSucc.1) → ℕ) := ⟨fun x m ↦
    if m.1 = 0 then x.2.2 else if m.1 = 1 then x.1 else x.2.1, fun c ↦ (c ⟨1, by simp; omega⟩,
    c ⟨2, by simp; omega⟩, c ⟨0, by simp; omega⟩), fun ⟨_, _, _⟩ ↦ rfl, fun c ↦ funext fun
      ⟨m, hm⟩ ↦ match m with | 0 | 1 | 2 => rfl | _ + 3 => absurd hm (by simp; omega)⟩
  rw [← SolidYoungDiagram.volume_symm_equivPlanePartition,
    show SolidYoungDiagram.equivPlanePartition.symm (Γ.nodePlanePartition hL3 p) =
      SolidYoungDiagram.ofPlanePartition (Γ.nodePlanePartition hL3 p) by ext x; simp,
    SolidYoungDiagram.volume_def, MultidimYoungDiagram.volume_def,
    ← Finset.card_map e.toEmbedding]; congr 1; ext c
  rw [Finset.mem_map_equiv, SolidYoungDiagram.mem_cells, MultidimYoungDiagram.mem_cells,
    Γ.mem_ofPlanePartition_nodePlanePartition_iff hL3 p]
  exact (show e (e.symm c) = c from e.apply_symm_apply c) ▸ Iff.rfl
/-- **Depth $k = 3$ exponent** (`eq:planeoverlap`). -/
theorem siblingExp_three_before_last (hL4 : 4 ≤ L) (p q : Γ.Node (Fin.succ ⟨L - 4, by omega⟩))
    (hpq : Γ.Siblings ⟨L - 4, by omega⟩ p q) (hlt : p < q) :
    Γ.siblingExp ⟨L - 4, by omega⟩ p q hpq hlt =
      ∑ s ∈ Finset.Icc 1 ⟨Γ.layerCard ⟨L - 1, by omega⟩, Γ.layerCard_pos _⟩,
        ∑ r ∈ Finset.Icc 1 ⟨Γ.layerCard (Fin.last L), Γ.layerCard_pos _⟩,
          min (Γ.planeHeight (by omega) (Γ.castNode (by ext; simp; omega) p) s r)
            (Γ.planeHeight (by omega) (Γ.castNode (by ext; simp; omega) q) s r) := by
  let j3 := antepenultStep (L := L) (by omega); have hi0 : (⟨j3.succ.1 + 0 + 1, by
    simp [j3]; omega⟩ : Fin (L + 1)) = ⟨L - 1, by omega⟩ := Fin.ext (by simp [j3]; omega)
  have hi1 : (⟨j3.succ.1 + 1 + 1, by simp [j3]; omega⟩ : Fin (L + 1)) = Fin.last L :=
    Fin.ext (by simp [j3]; omega); rw [Γ.siblingExp_eq_card_inter_nodeYoungPoints,
    card_inter_nodeYoungPoints_cast Γ (Fin.ext (by simp [j3]; omega) :
      (⟨L - 4, by omega⟩ : Fin L).succ = j3.castSucc),
    Γ.card_inter_nodeYoungPoints_castSucc_eq_sum_min j3, ← Finset.sum_product']
  refine Finset.sum_bij (fun c _ ↦ (c ⟨0, by simp [j3]; omega⟩, c ⟨1, by simp [j3]; omega⟩))
    (fun c hc ↦ ?_) (fun c₁ _ c₂ _ hpair ↦ ?_) (fun ⟨s, r⟩ hsr ↦ ?_) (fun c _ ↦ by
      rw [Γ.planeHeight_eq_stackingHeight _ _ c, Γ.planeHeight_eq_stackingHeight _ _ c])
  · have h0 := Γ.mem_contBox_iff.mp hc ⟨0, by simp [j3]; omega⟩; dsimp only at h0; rw [hi0] at h0
    have h1 := Γ.mem_contBox_iff.mp hc ⟨1, by simp [j3]; omega⟩; dsimp only at h1; rw [hi1] at h1
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨one_le, (PNat.coe_le_coe _ _).mp h0⟩,
      Finset.mem_Icc.mpr ⟨one_le, (PNat.coe_le_coe _ _).mp h1⟩⟩
  · injection hpair with h0 h1; ext ⟨k, hk⟩
    exact match k with | 0 => h0 | 1 => h1 | _ + 2 => absurd hk (by simp [j3]; omega)
  · obtain ⟨hs, hr⟩ := Finset.mem_product.mp hsr; refine ⟨fun k ↦ if k.1 = 0 then s else r,
      Γ.mem_contBox_iff.mpr fun ⟨k, hk⟩ ↦ ?_, by simp⟩; rcases k with _ | ⟨_ | k⟩
    · dsimp only; rw [hi0]; exact (PNat.coe_le_coe _ _).mpr (Finset.mem_Icc.mp hs).2
    · dsimp only; rw [hi1]; exact (PNat.coe_le_coe _ _).mpr (Finset.mem_Icc.mp hr).2
    · simp [j3] at hk; omega
/-- **Nesting characterization of initial-segment admissibility** (`rem:nested`). -/
theorem all_admissible_initialSegment_iff_nodeYoungDiagram_nested :
    (∀ (j : Fin L) (v : Γ.Node j.castSucc) (d : Fin (L - j.succ.1) → ℕ+),
      IsInitialSegment (Γ.admissibleChildren j v d) (Γ.children j v)) ↔ ∀ (j : Fin L)
      (v : Γ.Node j.castSucc) {u u' : Γ.Node j.succ}, u ∈ Γ.children j v → u' ∈ Γ.children j v →
      u < u' → Γ.nodeYoungDiagram j.succ u' ≤ Γ.nodeYoungDiagram j.succ u := by
  simp_rw [isInitialSegment_def]
  refine ⟨fun hInit j v u u' hu hu' hlt c hc ↦ ?_, fun hNest j v d u' hu' u hu hlt ↦ ?_⟩
  · rw [mem_nodeYoungDiagram_iff, mem_nodeYoungPoints_iff] at hc ⊢; exact
      (Γ.mem_admissibleChildren_iff.mp (hInit j v _ (Γ.mem_admissibleChildren_iff.mpr
        ⟨hu', hc⟩) hu hlt)).2
  · obtain ⟨hu'Ch, hu'Surv⟩ := Γ.mem_admissibleChildren_iff.mp hu'
    have hcd : (fun r ↦ (cellToPoint.symm d r).succPNat) = d := cellToPoint.apply_symm_apply d
    have huMem := hNest j v hu hu'Ch hlt ((Γ.mem_nodeYoungDiagram_iff).mpr
      (by rw [hcd, mem_nodeYoungPoints_iff]; exact hu'Surv)); rw [mem_nodeYoungDiagram_iff,
      hcd, mem_nodeYoungPoints_iff] at huMem; exact Γ.mem_admissibleChildren_iff.mpr ⟨hu, huMem⟩
/-- Lower triangularity of $\mathcal{N}$ when sibling Young diagrams are nested (`rem:nested`). -/
theorem newtonEvalMatrix_eq_zero_of_lt_of_nodeYoungDiagram_nested {R : Type*} [CommRing R]
    (x : Γ.Eigenvalues R) (hL : 1 ≤ L) (hNest : ∀ (j : Fin L) (v : Γ.Node j.castSucc)
      {u u' : Γ.Node j.succ}, u ∈ Γ.children j v → u' ∈ Γ.children j v → u < u' →
      Γ.nodeYoungDiagram j.succ u' ≤ Γ.nodeYoungDiagram j.succ u) {T' T : Γ.FinalNode}
    (hlt : T' < T) : Γ.newtonEvalMatrix x hL T' T = 0 :=
  Γ.newtonEvalMatrix_eq_zero_of_lt_of_initialSegment x hL
    (Γ.all_admissible_initialSegment_iff_nodeYoungDiagram_nested.mpr hNest) hlt
end DegeneracyGraph
end Papers.arxiv_2610_20368
