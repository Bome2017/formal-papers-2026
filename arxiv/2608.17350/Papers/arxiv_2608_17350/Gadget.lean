module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Heejae Jung,
"A 15/31 Counterexample Family to the Albertson-Berman Conjecture",
arXiv:2608.17350 (v1), https://arxiv.org/abs/2608.17350v1.
Original paper copyright (c) 2026 Heejae Jung, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2608_17350/README.md. -/

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
public import PaperLib.Combinatorics.PlanarExtremal.StellarTriangulation
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The 14-Vertex Two-Terminal Triangulation Gadget

Formalizes the `14`-vertex two-terminal plane triangulation gadget $X$
(`Papers.arxiv_2608_17350.abGadget`), its spherical rotation system
(`Papers.arxiv_2608_17350.abGadgetRotation`), the `12`-vertex internal subgraph $J = X - \{g, h\}$
(`Papers.arxiv_2608_17350.abInternalGraph`), and the `5`-regular icosahedral graph $I = J + bf$
(`Papers.arxiv_2608_17350.abIcosahedralGraph`). (The icosahedral edge bounds and terminal
induced-forest capacity profile continue in `Papers.arxiv_2608_17350.GadgetProfile`.)

## Main declarations

* `Papers.arxiv_2608_17350.abTermG`, `Papers.arxiv_2608_17350.abTermH`,
  `Papers.arxiv_2608_17350.abGadgetNeighbors`, `Papers.arxiv_2608_17350.abGadget`,
  `Papers.arxiv_2608_17350.abGadgetSwapIso`:
  the `14`-vertex gadget $X$ with adjacent terminals $g = 6$ and $h = 7$, edge count `36`,
  connectedness, and terminal-swapping involution automorphism.
* `Papers.arxiv_2608_17350.abGadgetNext`, `Papers.arxiv_2608_17350.abGadgetRotation`,
  `Papers.arxiv_2608_17350.isTriangularRotation_abGadgetRotation`,
  `Papers.arxiv_2608_17350.orbitCount_facePerm_abGadgetRotation`,
  `Papers.arxiv_2608_17350.isTopologicallyPlanar_abGadget`,
  `Papers.arxiv_2608_17350.isMaximalPlanarGraph_abGadget`:
  spherical rotation system with `24` triangular faces, topological planarity, and maximal
  planarity of $X$.
* `Papers.arxiv_2608_17350.abInternalEmbed`, `Papers.arxiv_2608_17350.abInternalGraph`,
  `Papers.arxiv_2608_17350.abIcosahedralGraph`,
  `Papers.arxiv_2608_17350.isRegularOfDegree_abIcosahedralGraph`,
  `Papers.arxiv_2608_17350.abIcosahedralSwapIso`:
  internal vertex embedding `Fin 12 ↪ Fin 14`, internal graph $J$, `5`-regular `30`-edge
  icosahedral graph $I = J + bf$, and involution automorphism mapping $abf$ to $bfi$.

## Source correspondence

Corresponds to Section 2 opening construction and Figure 1 of Heejae Jung,
*A 15/31 Counterexample Family to the Albertson--Berman Conjecture*, `arXiv:2608.17350v1`:
* `abGadget`, `abTermG`, `abTermH`, `abGadgetSwapIso`, `abGadgetRotation`,
  `isTriangularRotation_abGadgetRotation`, `orbitCount_facePerm_abGadgetRotation`,
  `isTopologicallyPlanar_abGadget`, `isMaximalPlanarGraph_abGadget`, `abInternalEmbed`,
  `abInternalGraph`, `abIcosahedralGraph`, `isRegularOfDegree_abIcosahedralGraph`,
  `abIcosahedralSwapIso`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17350

open SimpleGraph Equiv Equiv.Perm TauCeti

/-! ### 1. The 14-Vertex Two-Terminal Gadget $X$ and Its Spherical Rotation -/

/-- First distinguished terminal vertex $g = 6$ of the `14`-vertex gadget `abGadget`. -/
@[expose]
def abTermG : Fin 14 := 6

/-- Definitional value of `Papers.arxiv_2608_17350.abTermG`. -/
theorem abTermG_def : abTermG = 6 := rfl

/-- Second distinguished terminal vertex $h = 7$ of the `14`-vertex gadget `abGadget`. -/
@[expose]
def abTermH : Fin 14 := 7

/-- Definitional value of `Papers.arxiv_2608_17350.abTermH`. -/
theorem abTermH_def : abTermH = 7 := rfl

/-- The two terminal vertices `abTermG` and `abTermH` are distinct. -/
theorem abTermG_ne_abTermH : abTermG ≠ abTermH := by decide

/-- Cyclic neighbor lists around vertices `0..13` (`a..n`) of the `14`-vertex gadget `abGadget`
in its spherical embedding. -/
@[expose]
def abGadgetNeighbors : Fin 14 → List (Fin 14)
  | 0 => [1, 2, 3, 4, 5, 6]
  | 1 => [0, 6, 7, 8, 9, 2]
  | 2 => [0, 1, 9, 10, 3]
  | 3 => [0, 2, 10, 11, 4]
  | 4 => [0, 3, 11, 12, 5]
  | 5 => [0, 4, 12, 8, 7, 6]
  | 6 => [0, 5, 7, 1]
  | 7 => [1, 6, 5, 8]
  | 8 => [1, 7, 5, 12, 13, 9]
  | 9 => [1, 8, 13, 10, 2]
  | 10 => [2, 9, 13, 11, 3]
  | 11 => [3, 10, 13, 12, 4]
  | 12 => [4, 11, 13, 8, 5]
  | 13 => [8, 12, 11, 10, 9]

/-- Definitional equation for `Papers.arxiv_2608_17350.abGadgetNeighbors`. -/
theorem abGadgetNeighbors_def (u : Fin 14) :
    abGadgetNeighbors u =
      match u with
      | 0 => [1, 2, 3, 4, 5, 6] | 1 => [0, 6, 7, 8, 9, 2] | 2 => [0, 1, 9, 10, 3]
      | 3 => [0, 2, 10, 11, 4] | 4 => [0, 3, 11, 12, 5] | 5 => [0, 4, 12, 8, 7, 6]
      | 6 => [0, 5, 7, 1] | 7 => [1, 6, 5, 8] | 8 => [1, 7, 5, 12, 13, 9]
      | 9 => [1, 8, 13, 10, 2] | 10 => [2, 9, 13, 11, 3] | 11 => [3, 10, 13, 12, 4]
      | 12 => [4, 11, 13, 8, 5] | 13 => [8, 12, 11, 10, 9] := rfl

/-- The `14`-vertex two-terminal plane triangulation gadget $X$ on `Fin 14` (`0..13` encoding
`a..n`), with distinguished adjacent terminals `abTermG = 6` ($g$) and `abTermH = 7` ($h$). -/
@[expose]
def abGadget : SimpleGraph (Fin 14) where
  Adj u v := v ∈ abGadgetNeighbors u
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Definitional expansion of `Papers.arxiv_2608_17350.abGadget` via `SimpleGraph.ext`. -/
theorem abGadget_def :
    abGadget =
      SimpleGraph.mk (fun u v : Fin 14 ↦ v ∈ abGadgetNeighbors u) ⟨by decide⟩ ⟨by decide⟩ := rfl

/-- Adjacency characterization of `Papers.arxiv_2608_17350.abGadget` via `abGadgetNeighbors`. -/
@[simp, grind =]
theorem abGadget_adj {u v : Fin 14} :
    abGadget.Adj u v ↔ v ∈ abGadgetNeighbors u := Iff.rfl

/-- Decidable adjacency instance on `Papers.arxiv_2608_17350.abGadget`. -/
instance instDecidableRelAbGadgetAdj : DecidableRel abGadget.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v ∈ abGadgetNeighbors u))

/-- The distinguished terminals `abTermG` and `abTermH` are adjacent in `abGadget`. -/
theorem abGadget_adj_term : abGadget.Adj abTermG abTermH := by decide

/-- Symmetric terminal adjacency `abGadget.Adj abTermH abTermG`. -/
theorem abGadget_adj_term_symm : abGadget.Adj abTermH abTermG :=
  abGadget_adj_term.symm

/-- The `14`-vertex gadget `abGadget` has `36` edges (`edgeFinset.card = 36`). -/
@[simp, grind =]
theorem card_edgeFinset_abGadget : abGadget.edgeFinset.card = 36 := by
  have hdeg : ∑ v : Fin 14, abGadget.degree v = 72 := by decide
  have hsum := abGadget.sum_degrees_eq_twice_card_edges
  omega

/-- The edge set of `abGadget` has `ncard` equal to `36`. -/
@[simp, grind =]
theorem ncard_edgeSet_abGadget : abGadget.edgeSet.ncard = 36 := by
  rw [← abGadget.coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_abGadget]

/-- The `14`-vertex gadget `abGadget` is connected. -/
theorem connected_abGadget : abGadget.Connected := by
  refine (connected_iff abGadget).mpr ⟨fun u v ↦ ?_, ⟨0⟩⟩
  have hstep : ∀ w : Fin 14, w = 0 ∨ abGadget.Adj 0 w ∨ abGadget.Adj 1 w ∨
      abGadget.Adj 2 w ∨ abGadget.Adj 3 w ∨ abGadget.Adj 4 w ∨ w = 13 := by decide
  have h0 : ∀ w : Fin 14, abGadget.Reachable 0 w := fun w ↦ by
    rcases hstep w with rfl | h0w | h1w | h2w | h3w | h4w | rfl
    · exact Reachable.refl 0
    · exact Adj.reachable h0w
    · exact (Adj.reachable (by decide : abGadget.Adj 0 1)).trans (Adj.reachable h1w)
    · exact (Adj.reachable (by decide : abGadget.Adj 0 2)).trans (Adj.reachable h2w)
    · exact (Adj.reachable (by decide : abGadget.Adj 0 3)).trans (Adj.reachable h3w)
    · exact (Adj.reachable (by decide : abGadget.Adj 0 4)).trans (Adj.reachable h4w)
    · exact (Adj.reachable (by decide : abGadget.Adj 0 1)).trans
        ((Adj.reachable (by decide : abGadget.Adj 1 8)).trans
          (Adj.reachable (by decide : abGadget.Adj 8 13)))
  exact (h0 u).symm.trans (h0 v)

/-- Explicit terminal-swapping involution automorphism `(0 8)(1 5)(2 12)(3 13)(4 9)(6 7)(10 11)`
(`(a i)(b f)(c m)(d n)(e j)(g h)(k l)`) of `abGadget`. -/
@[expose]
def abGadgetSwapIso : abGadget ≃g abGadget where
  toFun
    | 0 => 8 | 1 => 5 | 2 => 12 | 3 => 13 | 4 => 9 | 5 => 1 | 6 => 7
    | 7 => 6 | 8 => 0 | 9 => 4 | 10 => 11 | 11 => 10 | 12 => 2 | 13 => 3
  invFun
    | 0 => 8 | 1 => 5 | 2 => 12 | 3 => 13 | 4 => 9 | 5 => 1 | 6 => 7
    | 7 => 6 | 8 => 0 | 9 => 4 | 10 => 11 | 11 => 10 | 12 => 2 | 13 => 3
  left_inv v := by fin_cases v <;> rfl
  right_inv v := by fin_cases v <;> rfl
  map_rel_iff' := @fun u v ↦ by revert u v; decide

/-- Definitional expansion of `Papers.arxiv_2608_17350.abGadgetSwapIso` on vertices. -/
theorem abGadgetSwapIso_def (v : Fin 14) :
    abGadgetSwapIso v =
      match v with
      | 0 => 8 | 1 => 5 | 2 => 12 | 3 => 13 | 4 => 9 | 5 => 1 | 6 => 7
      | 7 => 6 | 8 => 0 | 9 => 4 | 10 => 11 | 11 => 10 | 12 => 2 | 13 => 3 := rfl

@[simp, grind =]
theorem abGadgetSwapIso_abTermG : abGadgetSwapIso abTermG = abTermH := rfl

@[simp, grind =]
theorem abGadgetSwapIso_abTermH : abGadgetSwapIso abTermH = abTermG := rfl

@[simp]
theorem abGadgetSwapIso_symm : abGadgetSwapIso.symm = abGadgetSwapIso := rfl

@[simp, grind =]
theorem abGadgetSwapIso_apply_apply (v : Fin 14) :
    abGadgetSwapIso (abGadgetSwapIso v) = v := by
  fin_cases v <;> rfl

private def listCyclicNextAux {α : Type*} [DecidableEq α] (hd : α) : List α → α → α
  | [], _ => hd
  | [_], _ => hd
  | x :: y :: rest, v => if x = v then y else listCyclicNextAux hd (y :: rest) v

/-- Cyclic successor of `v` in the outgoing neighbor list `abGadgetNeighbors u` around `u`. -/
def abGadgetNext (u v : Fin 14) : Fin 14 :=
  match abGadgetNeighbors u with
  | [] => v
  | hd :: _ => listCyclicNextAux hd (abGadgetNeighbors u) v

private def abGadgetPrev (u v : Fin 14) : Fin 14 :=
  match (abGadgetNeighbors u).reverse with
  | [] => v
  | hd :: _ => listCyclicNextAux hd (abGadgetNeighbors u).reverse v

private lemma abGadgetNext_adj :
    ∀ u v : Fin 14, abGadget.Adj u v → abGadget.Adj u (abGadgetNext u v) := by decide

private lemma abGadgetPrev_adj :
    ∀ u v : Fin 14, abGadget.Adj u v → abGadget.Adj u (abGadgetPrev u v) := by decide

private lemma abGadgetPrev_next :
    ∀ u v : Fin 14, abGadget.Adj u v → abGadgetPrev u (abGadgetNext u v) = v := by decide

private lemma abGadgetNext_prev :
    ∀ u v : Fin 14, abGadget.Adj u v → abGadgetNext u (abGadgetPrev u v) = v := by decide

private def abGadgetRot : Perm abGadget.Dart where
  toFun d := ⟨(d.fst, abGadgetNext d.fst d.snd), abGadgetNext_adj d.fst d.snd d.adj⟩
  invFun d := ⟨(d.fst, abGadgetPrev d.fst d.snd), abGadgetPrev_adj d.fst d.snd d.adj⟩
  left_inv d := Dart.ext _ _ (Prod.ext rfl (abGadgetPrev_next d.fst d.snd d.adj))
  right_inv d := Dart.ext _ _ (Prod.ext rfl (abGadgetNext_prev d.fst d.snd d.adj))

private lemma abGadgetRot_pow_fst_snd (n : ℕ) (d : abGadget.Dart) :
    ((abGadgetRot ^ n) d).fst = d.fst ∧
      ((abGadgetRot ^ n) d).snd = (abGadgetNext d.fst)^[n] d.snd := by
  induction n generalizing d with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    obtain ⟨hfst, hsnd⟩ := ih d
    refine ⟨hfst, ?_⟩
    change abGadgetNext ((abGadgetRot ^ n) d).fst ((abGadgetRot ^ n) d).snd = _
    rw [hfst, hsnd, Function.iterate_succ_apply']

private def abFirstNeighbor (u : Fin 14) : Fin 14 := (abGadgetNeighbors u).headI

private lemma abFirstNeighbor_adj : ∀ u : Fin 14, abGadget.Adj u (abFirstNeighbor u) := by decide

private def abBaseDart (u : Fin 14) : abGadget.Dart :=
  ⟨(u, abFirstNeighbor u), abFirstNeighbor_adj u⟩

private lemma abGadgetNext_iter_idxOf :
    ∀ u v : Fin 14, abGadget.Adj u v →
      (abGadgetNext u)^[(abGadgetNeighbors u).idxOf v] (abFirstNeighbor u) = v := by decide

private lemma abGadgetRot_sameCycle_base (d : abGadget.Dart) :
    abGadgetRot.SameCycle (abBaseDart d.fst) d := by
  let k := (abGadgetNeighbors d.fst).idxOf d.snd
  refine ⟨(k : ℤ), ?_⟩
  rw [zpow_natCast]
  obtain ⟨hfst, hsnd⟩ := abGadgetRot_pow_fst_snd k (abBaseDart d.fst)
  exact Dart.ext _ _ (Prod.ext hfst (hsnd.trans (abGadgetNext_iter_idxOf d.fst d.snd d.adj)))

private lemma abGadgetRot_sameCycle_of_fst_eq (d₁ d₂ : abGadget.Dart) (h : d₁.fst = d₂.fst) :
    abGadgetRot.SameCycle d₁ d₂ := by
  have h2 := abGadgetRot_sameCycle_base d₂
  rw [← h] at h2
  exact (abGadgetRot_sameCycle_base d₁).symm.trans h2

private lemma orbitCount_abGadgetRot : orbitCount abGadgetRot = 14 := by
  have hsc : ∀ d₁ d₂ : abGadget.Dart, abGadgetRot.SameCycle d₁ d₂ ↔ d₁.fst = d₂.fst := by
    refine fun d₁ d₂ ↦ ⟨fun ⟨k, hk⟩ ↦ ?_, abGadgetRot_sameCycle_of_fst_eq d₁ d₂⟩
    have hz : ∀ m : ℤ, ∀ d : abGadget.Dart, ((abGadgetRot ^ m) d).fst = d.fst := fun m d ↦ by
      induction m using Int.induction_on generalizing d with
      | zero => rfl
      | succ m ih => rw [zpow_add_one, Perm.mul_apply, ih]; rfl
      | pred m ih => rw [zpow_sub_one, Perm.mul_apply, ih]; rfl
    rw [← hk, hz]
  let e : Quotient (SameCycle.setoid abGadgetRot) ≃ Fin 14 :=
    { toFun := Quotient.lift (fun d : abGadget.Dart ↦ d.fst) fun _ _ h ↦ (hsc _ _).mp h
      invFun := fun u ↦ ⟦abBaseDart u⟧
      left_inv := fun q ↦ Quotient.inductionOn q fun d ↦ Quotient.sound ((hsc _ _).mpr rfl)
      right_inv := fun _ ↦ rfl }
  rw [orbitCount_def, Nat.card_congr e, Nat.card_fin]

private def abFaceStep (p : Fin 14 × Fin 14) : Fin 14 × Fin 14 := (abGadgetNext p.1 p.2, p.1)

private lemma abFaceStep_three_and_ne :
    ∀ u v : Fin 14, abGadget.Adj u v →
      abFaceStep (abFaceStep (abFaceStep (u, v))) = (u, v) ∧ abFaceStep (u, v) ≠ (u, v) := by
  decide

private lemma minimalPeriod_eq_three_of_cube {α : Type*} {σ : Perm α} {x : α}
    (h3 : σ (σ (σ x)) = x) (hne : σ x ≠ x) :
    Function.minimalPeriod σ x = 3 := by
  have hper : Function.IsPeriodicPt σ 3 x := h3
  have hdvd : Function.minimalPeriod σ x ∣ 3 := hper.minimalPeriod_dvd
  have hpos : 0 < Function.minimalPeriod σ x :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨3, by decide, hper⟩
  have hne1 : Function.minimalPeriod σ x ≠ 1 := fun h1 ↦ by
    have hfix : (σ ^ Function.minimalPeriod σ x) x = x := by
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := σ) (x := x)
    rw [h1, pow_one] at hfix
    exact hne hfix
  have hle : Function.minimalPeriod σ x ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  rcases (by omega : Function.minimalPeriod σ x = 2 ∨ Function.minimalPeriod σ x = 3) with h2 | h
  · exfalso; rw [h2] at hdvd; omega
  · exact h

private lemma minimalPeriod_abFacePerm0 (d : abGadget.Dart) :
    Function.minimalPeriod (dartRev abGadget * abGadgetRot) d = 3 := by
  let F := dartRev abGadget * abGadgetRot
  have htoProd : ∀ x : abGadget.Dart, (F x).toProd = abFaceStep x.toProd := fun _ ↦ rfl
  obtain ⟨h3p, hnep⟩ := abFaceStep_three_and_ne d.fst d.snd d.adj
  have h3 : F (F (F d)) = d := Dart.ext _ _ (by rw [htoProd, htoProd, htoProd]; exact h3p)
  have hne : F d ≠ d := fun h ↦ hnep (by rw [← htoProd, h])
  exact minimalPeriod_eq_three_of_cube h3 hne

private lemma three_mul_orbitCount_of_minimalPeriod_three {α : Type*} [Fintype α]
    (σ : Perm α) (h3 : ∀ x : α, Function.minimalPeriod σ x = 3) :
    3 * orbitCount σ = Fintype.card α := by
  classical
  let instFintypeQuot : Fintype (Quotient (SameCycle.setoid σ)) := Fintype.ofFinite _
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk (SameCycle.setoid σ)) (s := Finset.univ) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _
  have hfib : ∀ q : Quotient (SameCycle.setoid σ),
      (Finset.univ.filter fun x : α ↦ Quotient.mk (SameCycle.setoid σ) x = q).card = 3 := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    set m := Function.minimalPeriod σ x
    have hm : m = 3 := h3 x
    have hm_pos : 0 < m := by omega
    let img : Finset α := (Finset.range m).image (fun i ↦ (σ ^ i) x)
    have hinj : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m,
        (σ ^ a) x = (σ ^ b) x → a = b := fun a ha b hb hab ↦
      Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
        (by simpa only [Perm.coe_pow] using hab)
    have heq : Finset.univ.filter (fun y : α ↦ Quotient.mk (SameCycle.setoid σ) y = ⟦x⟧) = img := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq, img, Finset.mem_image,
        Finset.mem_range]
      refine ⟨fun hsc ↦ ?_,
        fun ⟨i, _, hi⟩ ↦ hi ▸ Perm.SameCycle.symm ⟨(i : ℤ), by rw [zpow_natCast]⟩⟩
      obtain ⟨r, rfl⟩ := (Perm.SameCycle.symm hsc).exists_nat_pow_eq
      refine ⟨r % m, Nat.mod_lt r hm_pos, ?_⟩
      simpa only [Perm.coe_pow] using
        Function.iterate_mod_minimalPeriod_eq (f := σ) (x := x) (n := r)
    rw [heq, Finset.card_image_of_injOn hinj, Finset.card_range, hm]
  have hsum3 : ∑ q : Quotient (SameCycle.setoid σ),
      (Finset.univ.filter fun x : α ↦ Quotient.mk (SameCycle.setoid σ) x = q).card =
      orbitCount σ * 3 := by
    rw [Finset.sum_congr rfl fun q _ ↦ hfib q, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      orbitCount_def, Nat.card_eq_fintype_card]
  rw [Finset.card_univ, hsum3] at hsum
  omega

private lemma card_dart_abGadget : Fintype.card abGadget.Dart = 72 := by
  rw [abGadget.dart_card_eq_twice_card_edges, card_edgeFinset_abGadget]

private lemma orbitCount_abFacePerm0 : orbitCount (dartRev abGadget * abGadgetRot) = 24 := by
  have h3 := three_mul_orbitCount_of_minimalPeriod_three (dartRev abGadget * abGadgetRot)
    minimalPeriod_abFacePerm0
  rw [card_dart_abGadget] at h3
  omega

/-- Explicit genus-zero spherical rotation system on `abGadget` induced by the cyclic neighbor
table `abGadgetNeighbors`. -/
def abGadgetRotation : PlanarRotation abGadget where
  rot := abGadgetRot
  fst_rot _ := rfl
  sameCycle_of_fst_eq := abGadgetRot_sameCycle_of_fst_eq
  euler_eq_two := by
    have hcard : Nat.card abGadget.Dart = 72 := by
      rw [Nat.card_eq_fintype_card, card_dart_abGadget]
    have hrev : orbitCount (dartRev abGadget) = 36 := by
      have hpm := (dartRev_isPerfectMatching abGadget).two_mul_orbitCount
      rw [hcard] at hpm
      omega
    rw [orbitCount_abGadgetRot, hrev, orbitCount_abFacePerm0, hcard]
    rfl

/-- Characterization of the head vertex of `abGadgetRotation.rot d` via `abGadgetNext`. -/
@[simp, grind =]
theorem abGadgetRotation_rot_snd (d : abGadget.Dart) :
    (abGadgetRotation.rot d).snd = abGadgetNext d.fst d.snd := by rfl

/-- Characterization of the third vertex `(abGadgetRotation.facePerm d).fst` of the face to the
left of dart `d` via `abGadgetNext`. -/
@[grind =]
theorem abGadgetRotation_facePerm_fst (d : abGadget.Dart) :
    (abGadgetRotation.facePerm d).fst = abGadgetNext d.fst d.snd := by rfl

/-- The spherical rotation system `abGadgetRotation` is triangular: every face cycle has minimal
period `3`. -/
theorem isTriangularRotation_abGadgetRotation : abGadgetRotation.IsTriangularRotation :=
  fun d ↦ minimalPeriod_abFacePerm0 d

/-- The spherical rotation system `abGadgetRotation` has `24` triangular faces. -/
@[simp, grind =]
theorem orbitCount_facePerm_abGadgetRotation : orbitCount abGadgetRotation.facePerm = 24 :=
  orbitCount_abFacePerm0

/-- In `abGadgetRotation`, the directed terminal dart `g → h` (`6 → 7`) bounds the facial triangle
`ghb` (third vertex `1`). -/
theorem facePerm_abGadgetRotation_term_gh_fst :
    (abGadgetRotation.facePerm ⟨(abTermG, abTermH), abGadget_adj_term⟩).fst = 1 := by rfl

/-- In `abGadgetRotation`, the reverse terminal dart `h → g` (`7 → 6`) bounds the facial triangle
`ghf` (third vertex `5`). -/
theorem facePerm_abGadgetRotation_term_hg_fst :
    (abGadgetRotation.facePerm ⟨(abTermH, abTermG), abGadget_adj_term_symm⟩).fst = 5 := by rfl

/-- In `abGadgetRotation`, the dart `g → a` (`6 → 0`) bounds the facial triangle `gaf` (third
vertex `5`). -/
theorem facePerm_abGadgetRotation_ga_fst :
    (abGadgetRotation.facePerm ⟨(abTermG, 0), by decide⟩).fst = 5 := by rfl

/-- The `14`-vertex gadget `abGadget` is topologically planar. -/
theorem isTopologicallyPlanar_abGadget : abGadget.IsTopologicallyPlanar :=
  isTriangularRotation_abGadgetRotation.isTopologicallyPlanar connected_abGadget (by simp)

/-- The `14`-vertex gadget `abGadget` is maximal planar (`|E| + 6 = 3|V|` and Kuratowski-planar). -/
theorem isMaximalPlanarGraph_abGadget : abGadget.IsMaximalPlanarGraph :=
  IsMaximalPlanarGraph.of_isTopologicallyPlanar (by simp) isTopologicallyPlanar_abGadget
    (by rw [ncard_edgeSet_abGadget, Nat.card_fin])

/-! ### 2. Internal Graph $J = X - \{g, h\}$ and Icosahedral Graph $I = J + bf$ -/

/-- Canonical order-preserving embedding `Fin 12 ↪ Fin 14` of the `12` internal vertices
`(a, b, c, d, e, f, i, j, k, l, m, n)` into `abGadget`, mapping `0..5 ↦ 0..5` and `6..11 ↦ 8..13`
and omitting the terminals `abTermG = 6` and `abTermH = 7`. -/
@[expose]
def abInternalEmbed : Fin 12 ↪ Fin 14 where
  toFun x := ⟨if x.val < 6 then x.val else x.val + 2, by split_ifs <;> omega⟩
  inj' x y h := by
    have hv := congrArg Fin.val h
    dsimp only at hv
    split_ifs at hv <;> exact Fin.ext (by omega)

/-- Definitional expansion of `Papers.arxiv_2608_17350.abInternalEmbed`. -/
theorem abInternalEmbed_def (x : Fin 12) :
    abInternalEmbed x = ⟨if x.val < 6 then x.val else x.val + 2, by split_ifs <;> omega⟩ := rfl

@[simp, grind =]
theorem val_abInternalEmbed (x : Fin 12) :
    (abInternalEmbed x).val = if x.val < 6 then x.val else x.val + 2 := rfl

/-- Every internal vertex `abInternalEmbed x` differs from `abTermG`. -/
@[simp]
theorem abInternalEmbed_ne_abTermG (x : Fin 12) : abInternalEmbed x ≠ abTermG := by
  intro h
  have hv := congrArg Fin.val h
  rw [val_abInternalEmbed, abTermG_def] at hv
  change (if x.val < 6 then x.val else x.val + 2) = 6 at hv
  split_ifs at hv <;> omega

/-- Every internal vertex `abInternalEmbed x` differs from `abTermH`. -/
@[simp]
theorem abInternalEmbed_ne_abTermH (x : Fin 12) : abInternalEmbed x ≠ abTermH := by
  intro h
  have hv := congrArg Fin.val h
  rw [val_abInternalEmbed, abTermH_def] at hv
  change (if x.val < 6 then x.val else x.val + 2) = 7 at hv
  split_ifs at hv <;> omega

/-- Every non-terminal vertex `v : Fin 14` (`v ≠ abTermG` and `v ≠ abTermH`) lies in
`Set.range abInternalEmbed`. -/
theorem mem_range_abInternalEmbed_of_ne {v : Fin 14} (hg : v ≠ abTermG) (hh : v ≠ abTermH) :
    v ∈ Set.range abInternalEmbed := by
  have hg' : v.val ≠ 6 := fun h ↦ hg (Fin.ext h)
  have hh' : v.val ≠ 7 := fun h ↦ hh (Fin.ext h)
  by_cases hlt : v.val < 6
  · exact ⟨⟨v.val, by omega⟩, Fin.ext (by simp [hlt])⟩
  · refine ⟨⟨v.val - 2, by omega⟩, Fin.ext ?_⟩
    have hnot : ¬ (v.val - 2 < 6) := by omega
    simp [hnot]; omega

/-- Exact range characterization of `Papers.arxiv_2608_17350.abInternalEmbed`: a vertex of `Fin
14` is in the
range of `abInternalEmbed` if and only if it is neither `abTermG` nor `abTermH`. -/
@[grind =]
theorem mem_range_abInternalEmbed_iff (v : Fin 14) :
    v ∈ Set.range abInternalEmbed ↔ v ≠ abTermG ∧ v ≠ abTermH :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨hx ▸ abInternalEmbed_ne_abTermG x, hx ▸ abInternalEmbed_ne_abTermH x⟩,
    fun ⟨hg, hh⟩ ↦ mem_range_abInternalEmbed_of_ne hg hh⟩

/-- The `12`-vertex internal subgraph $J = X - \{g, h\}$ (`abGadget.comap abInternalEmbed`). -/
@[expose]
def abInternalGraph : SimpleGraph (Fin 12) := abGadget.comap abInternalEmbed

/-- Definitional expansion of `Papers.arxiv_2608_17350.abInternalGraph`. -/
theorem abInternalGraph_def : abInternalGraph = abGadget.comap abInternalEmbed := rfl

@[simp, grind =]
theorem abInternalGraph_adj {x y : Fin 12} :
    abInternalGraph.Adj x y ↔ abGadget.Adj (abInternalEmbed x) (abInternalEmbed y) := Iff.rfl

/-- Decidable adjacency instance on `Papers.arxiv_2608_17350.abInternalGraph`. -/
instance instDecidableRelAbInternalGraphAdj : DecidableRel abInternalGraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (abGadget.Adj (abInternalEmbed x) (abInternalEmbed y)))

/-- In `abInternalGraph`, vertices `1` ($b$) and `5` ($f$) are nonadjacent. -/
theorem not_adj_abInternalGraph_one_five : ¬ abInternalGraph.Adj 1 5 := by decide

/-- The `12`-vertex icosahedral graph $I = J + bf$ (`abInternalGraph ⊔ SimpleGraph.edge 1 5`). -/
@[expose]
def abIcosahedralGraph : SimpleGraph (Fin 12) := abInternalGraph ⊔ SimpleGraph.edge 1 5

/-- Definitional expansion of `Papers.arxiv_2608_17350.abIcosahedralGraph`. -/
theorem abIcosahedralGraph_def :
    abIcosahedralGraph = abInternalGraph ⊔ SimpleGraph.edge 1 5 := rfl

/-- Adjacency characterization of `Papers.arxiv_2608_17350.abIcosahedralGraph`. -/
@[simp, grind =]
theorem abIcosahedralGraph_adj {x y : Fin 12} :
    abIcosahedralGraph.Adj x y ↔
      abInternalGraph.Adj x y ∨ (x = 1 ∧ y = 5) ∨ (x = 5 ∧ y = 1) := by
  rw [abIcosahedralGraph_def, sup_adj, edge_adj]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | ⟨hpair, _⟩
    · exact Or.inl h
    · exact Or.inr hpair
  · rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, by decide⟩

/-- Decidable adjacency instance on `Papers.arxiv_2608_17350.abIcosahedralGraph`. -/
instance instDecidableRelAbIcosahedralGraphAdj : DecidableRel abIcosahedralGraph.Adj :=
  fun x y ↦ decidable_of_iff
    (abInternalGraph.Adj x y ∨ (x = 1 ∧ y = 5) ∨ (x = 5 ∧ y = 1))
    abIcosahedralGraph_adj.symm

/-- The icosahedral graph `abIcosahedralGraph` is `5`-regular. -/
theorem isRegularOfDegree_abIcosahedralGraph : abIcosahedralGraph.IsRegularOfDegree 5 := by
  intro x; fin_cases x <;> decide

/-- The icosahedral graph `abIcosahedralGraph` has `30` edges (`edgeFinset.card = 30`). -/
@[simp, grind =]
theorem card_edgeFinset_abIcosahedralGraph : abIcosahedralGraph.edgeFinset.card = 30 := by
  have hsum := abIcosahedralGraph.sum_degrees_eq_twice_card_edges
  have hreg : ∑ x : Fin 12, abIcosahedralGraph.degree x = 60 := by
    rw [Finset.sum_congr rfl fun x _ ↦ isRegularOfDegree_abIcosahedralGraph x,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- The edge set of `abIcosahedralGraph` has `ncard` equal to `30`. -/
@[simp, grind =]
theorem ncard_edgeSet_abIcosahedralGraph : abIcosahedralGraph.edgeSet.ncard = 30 := by
  rw [← abIcosahedralGraph.coe_edgeFinset, Set.ncard_coe_finset,
    card_edgeFinset_abIcosahedralGraph]

/-- Involution automorphism `(a i)(b f)(c m)(d n)(e j)(k l)`
(`(0 6)(1 5)(2 10)(3 11)(4 7)(8 9)`) of the icosahedral graph `abIcosahedralGraph`, exchanging the
faces $abf$ (`{0, 1, 5}`) and $bfi$ (`{1, 5, 6}`). -/
@[expose]
def abIcosahedralSwapIso : abIcosahedralGraph ≃g abIcosahedralGraph where
  toFun
    | 0 => 6 | 1 => 5 | 2 => 10 | 3 => 11 | 4 => 7 | 5 => 1
    | 6 => 0 | 7 => 4 | 8 => 9 | 9 => 8 | 10 => 2 | 11 => 3
  invFun
    | 0 => 6 | 1 => 5 | 2 => 10 | 3 => 11 | 4 => 7 | 5 => 1
    | 6 => 0 | 7 => 4 | 8 => 9 | 9 => 8 | 10 => 2 | 11 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' := @fun x y ↦ by revert x y; decide

/-- Definitional expansion of `Papers.arxiv_2608_17350.abIcosahedralSwapIso` on vertices. -/
theorem abIcosahedralSwapIso_def (x : Fin 12) :
    abIcosahedralSwapIso x =
      match x with
      | 0 => 6 | 1 => 5 | 2 => 10 | 3 => 11 | 4 => 7 | 5 => 1
      | 6 => 0 | 7 => 4 | 8 => 9 | 9 => 8 | 10 => 2 | 11 => 3 := rfl

@[simp]
theorem abIcosahedralSwapIso_symm : abIcosahedralSwapIso.symm = abIcosahedralSwapIso := rfl

@[simp, grind =]
theorem abIcosahedralSwapIso_apply_apply (x : Fin 12) :
    abIcosahedralSwapIso (abIcosahedralSwapIso x) = x := by
  fin_cases x <;> rfl

/-- Compatibility of `abIcosahedralSwapIso` with `abGadgetSwapIso` along `abInternalEmbed`. -/
theorem abInternalEmbed_abIcosahedralSwapIso (x : Fin 12) :
    abInternalEmbed (abIcosahedralSwapIso x) = abGadgetSwapIso (abInternalEmbed x) := by
  fin_cases x <;> rfl

/-- The involution `abIcosahedralSwapIso` maps the triangular face $abf$ (`{0, 1, 5}`) to $bfi$
(`{1, 5, 6}`). -/
theorem image_abIcosahedralSwapIso_abf :
    ({0, 1, 5} : Finset (Fin 12)).image abIcosahedralSwapIso = {1, 5, 6} := by decide

/-- The involution `abIcosahedralSwapIso` maps the triangular face $bfi$ (`{1, 5, 6}`) to $abf$
(`{0, 1, 5}`). -/
theorem image_abIcosahedralSwapIso_bfi :
    ({1, 5, 6} : Finset (Fin 12)).image abIcosahedralSwapIso = {0, 1, 5} := by decide

end Papers.arxiv_2608_17350
