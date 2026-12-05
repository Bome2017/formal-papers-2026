module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford Green, Cornell Holmes, Mee Seong
   Im, "Multisymmetric polynomials on set-theoretic quiver representations", arXiv:2606.16956,
   https://arxiv.org/abs/2606.16956. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16956.Graphs
public import Papers.arxiv_2606_16956.QuiverReps
public import Papers.arxiv_2606_16956.GraphEncoding
public import Papers.arxiv_2606_16956.CardVectors
public import Papers.arxiv_2606_16956.RepresentableDAGs
public import Papers.arxiv_2606_16956.GeneratingFunctions
public import Papers.arxiv_2606_16956.Cardinality
public import Papers.arxiv_2606_16956.PartitionAlgorithm
public import Mathlib.Combinatorics.Quiver.SingleObj
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Eventually Constant Endomorphisms over Jordan Quivers

Formalizes Section 5.1 of Radford Green, Cornell Holmes, and Mee Seong Im,
"Multisymmetric polynomials on set-theoretic quiver representations" (`arXiv:2606.16956`),
under standard Lean axioms.

## Main declarations

- `liftJordanSub`, `liftJordanSubOrderIso`, `mem_transversals_jordan_iff`,
  `stabilizesIn_jordan_iff`, `isEventuallyConstant_jordan_iff`, `graphWeight_repGraph_jordanRep`,
  `targetSpec_repGraph_jordanRep_prod`, `quiverAdjMatrix_jordan`, `quiverInDeg_jordan`.
- `fig00015Map`, `fig00015Rep`, `fig00015Rep_isEventuallyConstant`: `\label{fig_00015}` witness.
- `attachingWeightMatrix_jordan`, `edgeGenFun_jordan_eq_inv`, `edgeGenFun_jordan_eq_sum_chain`,
  `e1V`, `targetAttachingMatrix_jordan`, `targetGenFun_jordan_eq_inv`,
  `targetSpec_stabilizingReps_jordan_eq_chain`, `targetGenFun_jordan_eq_sum_chain`,
  `isSymmetric_targetGenFun_jordan`.
- `strictChainFinsetsIcc_codim_two`, `targetSpec_stabilizingReps_jordan_codim_two`,
  `targetAttachingMatrix_jordan_two_fin3`, `targetSpec_stabilizingReps_jordan_fin3_zero`,
  `targetGenFun_jordan_two_fin3`, `sub98`, `targetSpec_repGraphs_jordan_two_sub98`,
  `targetSpec_stabilizingReps_jordan_fin100`.
- `cardPointEquivJordan`, `jordanCardMatrix`, `attachingCardMatrix_jordan_eq`,
  `card_eventuallyConstantReps_jordan_eq_inv`, `card_stabilizingReps_jordan_eq_inv`,
  `jordanCardMatrix_three_five_submatrix`, `jordanECCard`, `jordanECCard_rec`,
  `card_eventuallyConstantReps_jordan_rec`, `card_eventuallyConstantReps_jordan_three_fin5`,
  `jordanSinkDAGCard`, `liskovets_recurrence_eq`, `jordanSinkDAGCard_rec`.

## Source correspondence & errata

- `main.tex`: Section 5.1 (lines 1171–1281) and `fig_00015.tex`.
- Source discrepancies: none.
-/

@[expose] public section

namespace Papers.arxiv_2606_16956

open Finset
open scoped Matrix Nat Papers.arxiv_2606_16956

/-! ### Lifted Subset Poset, Transversals, Stabilization, and Figure `fig_00015` -/

section JordanBasics

private abbrev jStar (j : ℕ) : Quiver.SingleObj (Fin j) := Quiver.SingleObj.star (Fin j)

private lemma length_listToPath_jordan {α : Type*} (l : List α) :
    (Quiver.SingleObj.listToPath l).length = l.length := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

private lemma length_pathToList_jordan {α : Type*} {x : Quiver.SingleObj α}
    (p : Quiver.Path (Quiver.SingleObj.star α) x) :
    (Quiver.SingleObj.pathToList p).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [Quiver.SingleObj.pathToList, ih]

private lemma prod_jordanTotal {R : Type*} [CommMonoid R] (j : ℕ)
    (f : Quiver.Total (Quiver.SingleObj (Fin j)) → R) :
    (∏ e, f e) = ∏ i : Fin j, f ⟨jStar j, jStar j, Quiver.SingleObj.toHom i⟩ := by
  let e : Quiver.Total (Quiver.SingleObj (Fin j)) ≃ Fin j :=
    { toFun := fun x ↦ x.hom, invFun := fun i ↦ ⟨jStar j, jStar j, Quiver.SingleObj.toHom i⟩
      left_inv := fun ⟨a, b, _⟩ ↦ by
        obtain rfl := Subsingleton.elim a (jStar j); obtain rfl := Subsingleton.elim b (jStar j)
        rfl
      right_inv := fun _ ↦ rfl }
  exact Fintype.prod_equiv e _ _ fun ⟨a, b, _⟩ ↦ by
    obtain rfl := Subsingleton.elim a (jStar j); obtain rfl := Subsingleton.elim b (jStar j); rfl

/-- Embed a vertex subset `S : Finset V` into the Jordan representation vertex set
$\overline V = V_{v_0}$. -/
def liftJordanSub {V : Type*} {j : ℕ} (S : Finset V) :
    Finset (RepVertex (fun _ : Quiver.SingleObj (Fin j) ↦ V)) :=
  S.map ⟨fun v ↦ ⟨Quiver.SingleObj.star (Fin j), v⟩, fun _ _ h ↦ by cases h; rfl⟩

theorem liftJordanSub_def {V : Type*} {j : ℕ} (S : Finset V) : liftJordanSub (j := j) S =
    S.map ⟨fun v ↦ ⟨Quiver.SingleObj.star (Fin j), v⟩, fun _ _ h ↦ by cases h; rfl⟩ := rfl

@[simp, grind =] theorem mem_liftJordanSub {V : Type*} {j : ℕ} {S : Finset V}
    {x : RepVertex (fun _ : Quiver.SingleObj (Fin j) ↦ V)} :
    x ∈ liftJordanSub S ↔ x.elem ∈ S := by
  rw [liftJordanSub_def, Finset.mem_map]
  exact ⟨fun ⟨_, hv, h⟩ ↦ h ▸ hv, fun hx ↦ ⟨x.elem, hx, by
    rcases x with ⟨a, _⟩; obtain rfl := Subsingleton.elim a (jStar j); rfl⟩⟩

@[simp] theorem fiber_liftJordanSub {V : Type*} {j : ℕ} [Fintype V] [DecidableEq V]
    (S : Finset V) (a : Quiver.SingleObj (Fin j)) : fiber (liftJordanSub (j := j) S) a = S := by
  ext; simp [mem_fiber]

@[simp] theorem liftJordanSub_empty {V : Type*} {j : ℕ} :
    liftJordanSub (j := j) (∅ : Finset V) = ∅ := by rw [liftJordanSub_def, Finset.map_empty]
@[simp] theorem liftJordanSub_univ {V : Type*} {j : ℕ} [Fintype V] :
    liftJordanSub (j := j) (Finset.univ : Finset V) = Finset.univ := by ext; simp
@[simp] theorem liftJordanSub_singleton {V : Type*} {j : ℕ} (c : V) :
    liftJordanSub (j := j) ({c} : Finset V) = {⟨Quiver.SingleObj.star (Fin j), c⟩} := by
  rw [liftJordanSub_def, Finset.map_singleton]; rfl
@[simp] theorem liftJordanSub_sdiff {V : Type*} {j : ℕ} [DecidableEq V] (U S : Finset V) :
    liftJordanSub (j := j) (U \ S) = liftJordanSub U \ liftJordanSub S := by ext; simp
@[simp] theorem card_liftJordanSub {V : Type*} {j : ℕ} (S : Finset V) :
    #(liftJordanSub (j := j) S) = #S := by rw [liftJordanSub_def, Finset.card_map]

theorem liftJordanSub_injective {V : Type*} {j : ℕ} :
    Function.Injective (liftJordanSub (V := V) (j := j)) := fun _ _ h ↦ by
  ext v; exact (@mem_liftJordanSub V j _ ⟨jStar j, v⟩).symm.trans (by rw [h, mem_liftJordanSub])

theorem liftJordanSub_subset_iff {V : Type*} {j : ℕ} {S U : Finset V} :
    liftJordanSub (j := j) S ⊆ liftJordanSub U ↔ S ⊆ U :=
  ⟨fun h v hv ↦ mem_liftJordanSub.1 (h ((@mem_liftJordanSub V j S ⟨jStar j, v⟩).2 hv)),
    fun h _ hx ↦ mem_liftJordanSub.2 (h (mem_liftJordanSub.1 hx))⟩

theorem liftJordanSub_ssubset_iff {V : Type*} {j : ℕ} {S U : Finset V} :
    liftJordanSub (j := j) S ⊂ liftJordanSub U ↔ S ⊂ U := by
  simp only [Finset.ssubset_iff_subset_ne, liftJordanSub_subset_iff, ne_eq,
    liftJordanSub_injective.eq_iff]

/-- Order isomorphism between `Finset V` and `Finset (RepVertex (fun _ : SingleObj (Fin j) ↦ V))`
induced by `liftJordanSub`. -/
def liftJordanSubOrderIso (V : Type*) (j : ℕ) :
    Finset V ≃o Finset (RepVertex (fun _ : Quiver.SingleObj (Fin j) ↦ V)) where
  toFun := liftJordanSub
  invFun T := T.map ⟨RepVertex.elem, fun ⟨a₁, _⟩ ⟨a₂, _⟩ h ↦ by
    obtain rfl := Subsingleton.elim a₁ (jStar j)
    obtain rfl := Subsingleton.elim a₂ (jStar j); cases h; rfl⟩
  left_inv S := by
    ext v; rw [Finset.mem_map]
    exact ⟨fun ⟨_, hx, he⟩ ↦ he ▸ mem_liftJordanSub.1 hx,
      fun hv ↦ ⟨⟨jStar j, v⟩, mem_liftJordanSub.2 hv, rfl⟩⟩
  right_inv T := by
    ext ⟨a, v⟩; obtain rfl := Subsingleton.elim a (jStar j)
    simp only [mem_liftJordanSub, Finset.mem_map]
    exact ⟨fun ⟨⟨b, _⟩, hx, he⟩ ↦ by
      obtain rfl := Subsingleton.elim b (jStar j); cases he; exact hx, fun h ↦ ⟨⟨_, v⟩, h, rfl⟩⟩
  map_rel_iff' := liftJordanSub_subset_iff

@[simp] theorem liftJordanSubOrderIso_apply (V : Type*) (j : ℕ) (S : Finset V) :
    liftJordanSubOrderIso V j S = liftJordanSub S := rfl
@[simp] theorem liftJordanSubOrderIso_symm_apply (V : Type*) (j : ℕ) (S : Finset V) :
    (liftJordanSubOrderIso V j).symm (liftJordanSub S) = S :=
  (liftJordanSubOrderIso V j).symm_apply_apply S

/-- Transversals of the $j$-Jordan quiver on `V` are precisely lifted singletons `{c}`. -/
theorem mem_transversals_jordan_iff {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    {C : Finset (RepVertex (fun _ : Quiver.SingleObj (Fin j) ↦ V))} :
    C ∈ transversals (fun _ : Quiver.SingleObj (Fin j) ↦ V) ↔ ∃ c : V, C = liftJordanSub {c} :=
  ⟨fun hC ↦ ⟨transversalElem hC (jStar j), fiber_ext fun a ↦ by
      obtain rfl := Subsingleton.elim a (jStar j)
      rw [fiber_transversal_eq_singleton hC, fiber_liftJordanSub]⟩,
    fun ⟨_, h⟩ ↦ h ▸ mem_transversals.2 fun _ ↦ by rw [fiber_liftJordanSub, Finset.card_singleton]⟩

theorem transversalElem_liftJordanSub {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ} (c : V)
    (hC : liftJordanSub (j := j) {c} ∈ transversals (fun _ : Quiver.SingleObj (Fin j) ↦ V))
    (a : Quiver.SingleObj (Fin j)) : transversalElem hC a = c := by
  have hf := fiber_transversal_eq_singleton hC a
  rw [fiber_liftJordanSub] at hf; exact Finset.singleton_injective hf.symm

private noncomputable def transversalsJordanEquiv (V : Type*) [Fintype V] [DecidableEq V]
    (j : ℕ) : ↥(transversals (fun _ : Quiver.SingleObj (Fin j) ↦ V)) ≃ V where
  toFun C := transversalElem C.2 (jStar j)
  invFun c := ⟨liftJordanSub {c}, mem_transversals_jordan_iff.2 ⟨c, rfl⟩⟩
  left_inv C := Subtype.ext <| fiber_ext fun a ↦ by
    obtain rfl := Subsingleton.elim a (jStar j)
    rw [fiber_liftJordanSub, fiber_transversal_eq_singleton C.2]
  right_inv c := transversalElem_liftJordanSub c _ _

/-- Stabilization characterization for a $j$-tuple of endomorphisms `W : Fin j → V → V` in `S`. -/
theorem stabilizesIn_jordan_iff {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (W : Fin j → V → V) (S : Finset V) :
    StabilizesIn (liftJordanSub S) ((jordanRepEquiv V j).symm W) ↔
      (∀ (i : Fin j) (u : V), u ∈ S → W i u ∈ S) ∧
        ∃ l₀ : ℕ, ∀ l : List (Fin j), l₀ < l.length → ∀ u : V, wordEval W l u ∈ S := by
  rw [stabilizesIn_def, isClosedUnder_def]; constructor
  · rintro ⟨hcl, l₀, hl₀⟩; refine ⟨fun i u hu ↦ ?_, l₀, fun l hl u ↦ ?_⟩
    · have h := hcl (Quiver.SingleObj.toHom i) ⟨u, mem_fiber.2 (Finset.mem_univ _)⟩
        (by rw [fiber_liftJordanSub]; exact hu)
      rwa [jordanRepEquiv_symm_map, fiber_liftJordanSub] at h
    · have h := hl₀ (Quiver.SingleObj.listToPath l) (by rw [length_listToPath_jordan]; exact hl)
        ⟨u, mem_fiber.2 (Finset.mem_univ _)⟩
      rwa [evalPath_listToPath_eq_wordEval, Equiv.apply_symm_apply, fiber_liftJordanSub] at h
  · rintro ⟨hcl, l₀, hl₀⟩; refine ⟨fun {a b} α u hu ↦ ?_, l₀, fun {a b} p hp u ↦ ?_⟩
    · obtain rfl := Subsingleton.elim a (jStar j); obtain rfl := Subsingleton.elim b (jStar j)
      rw [jordanRepEquiv_symm_map, fiber_liftJordanSub]; rw [fiber_liftJordanSub] at hu
      exact hcl α u.1 hu
    · obtain rfl := Subsingleton.elim a (jStar j); obtain rfl := Subsingleton.elim b (jStar j)
      have hp_eq : Quiver.SingleObj.listToPath (Quiver.SingleObj.pathToList p) = p :=
        Quiver.SingleObj.listToPath_pathToList p
      rw [← hp_eq, evalPath_listToPath_eq_wordEval, Equiv.apply_symm_apply, fiber_liftJordanSub]
      exact hl₀ (Quiver.SingleObj.pathToList p) (by rw [length_pathToList_jordan]; exact hp) u.1

/-- For `0 < j`, a $j$-tuple of endomorphisms `W` is eventually constant iff all sufficiently
long words evaluate to a single constant `c : V`. -/
theorem isEventuallyConstant_jordan_iff {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (hj : 0 < j) (W : Fin j → V → V) :
    IsEventuallyConstant ((jordanRepEquiv V j).symm W) ↔
      ∃ c : V, ∃ l₀ : ℕ, ∀ l : List (Fin j), l₀ < l.length → ∀ u : V, wordEval W l u = c := by
  rw [isEventuallyConstant_def]; constructor
  · rintro ⟨C, hC, _, hstab⟩; obtain ⟨c, rfl⟩ := mem_transversals_jordan_iff.1 hC
    obtain ⟨_, l₀, hl₀⟩ := (stabilizesIn_jordan_iff W {c}).1 hstab
    exact ⟨c, l₀, fun l hl u ↦ Finset.mem_singleton.1 (hl₀ l hl u)⟩
  · rintro ⟨c, l₀, hl₀⟩
    refine ⟨liftJordanSub {c}, mem_transversals_jordan_iff.2 ⟨c, rfl⟩,
      Finset.subset_univ _, (stabilizesIn_jordan_iff W {c}).2 ⟨fun i u hu ↦ ?_, l₀, ?_⟩⟩
    · rw [Finset.mem_singleton] at hu ⊢; rw [hu]
      let l₁ : List (Fin j) := List.replicate (l₀ + 1) ⟨0, hj⟩
      have h1 := hl₀ l₁ (by simp [l₁]) c; have h2 := hl₀ (i :: l₁) (by simp [l₁]) c
      rwa [wordEval_cons, h1] at h2
    · exact fun l hl u ↦ Finset.mem_singleton.2 (hl₀ l hl u)

/-- Edge-variable weight of the representation graph `repGraph ((jordanRepEquiv V j).symm W)`. -/
theorem graphWeight_repGraph_jordanRep {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (W : Fin j → V → V) :
    graphWeight (repGraph ((jordanRepEquiv V j).symm W)) =
      ∏ i : Fin j, ∏ u : V, MvPolynomial.X
        (⟨⟨Quiver.SingleObj.star (Fin j), u⟩,
          ⟨Quiver.SingleObj.star (Fin j), W i u⟩, Quiver.SingleObj.toHom i⟩ :
          Quiver.Total (RepVertex (fun _ : Quiver.SingleObj (Fin j) ↦ V))) := by
  let V' := fun _ : Quiver.SingleObj (Fin j) ↦ V
  let f : Fin j × V → Quiver.Total (RepVertex V') := fun p ↦
    ⟨⟨jStar j, p.2⟩, ⟨jStar j, W p.1 p.2⟩, Quiver.SingleObj.toHom p.1⟩
  have hf_inj : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext
    (congrArg (fun e : Quiver.Total (RepVertex V') ↦ (e.hom : Fin j)) h)
    (congrArg (fun e : Quiver.Total (RepVertex V') ↦ e.left.elem) h)
  have hedges : (repGraph ((jordanRepEquiv V j).symm W)).edges = Finset.univ.image f := by
    ext ⟨⟨a, u⟩, ⟨b, v⟩, i⟩; obtain rfl := Subsingleton.elim a (jStar j)
    obtain rfl := Subsingleton.elim b (jStar j); rw [mem_repGraph_edges, Finset.mem_image]
    refine ⟨fun ⟨_, heq⟩ ↦ ⟨(i, u), Finset.mem_univ _, by
        change W i u = v at heq; dsimp [f]; rw [heq]; rfl⟩,
      fun ⟨⟨i', u'⟩, _, h⟩ ↦ ⟨Finset.mem_univ _, ?_⟩⟩
    have hi : i' = i := congrArg (fun e : Quiver.Total (RepVertex V') ↦ (e.hom : Fin j)) h
    have hu : u' = u := congrArg (fun e : Quiver.Total (RepVertex V') ↦ e.left.elem) h
    have hv : W i' u' = v := congrArg (fun e : Quiver.Total (RepVertex V') ↦ e.right.elem) h
    change W i u = v; rw [← hi, ← hu]; exact hv
  rw [graphWeight_def, hedges, Finset.prod_image (fun _ _ _ _ h ↦ hf_inj h), Fintype.prod_prod_type]

/-- Target-variable weight $w(G(W)) = \prod_{i=1}^j \prod_{u \in V} x_{W_i(u)}$ of a $j$-Jordan
quiver representation `W`. -/
theorem targetSpec_repGraph_jordanRep_prod {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (W : Fin j → V → V) :
    MvPolynomial.rename RepVertex.elem
        (targetSpec _ (graphWeight (repGraph ((jordanRepEquiv V j).symm W)))) =
      ∏ i : Fin j, ∏ u : V, MvPolynomial.X (W i u) := by
  rw [targetSpec_repGraph_jordanRep, jordanRepTargetWeight_def]

/-- Adjacency matrix $\mathsf{A}(Q)$ of the $j$-Jordan quiver has single entry `j`. -/
theorem quiverAdjMatrix_jordan {j : ℕ} (a b : Quiver.SingleObj (Fin j)) :
    quiverAdjMatrix (Quiver.SingleObj (Fin j)) a b = (j : ℤ) := by
  rw [quiverAdjMatrix_apply]; change (Fintype.card (Fin j) : ℤ) = (j : ℤ); rw [Fintype.card_fin]

/-- Each vertex of the $j$-Jordan quiver has in-degree `j`. -/
@[simp] theorem quiverInDeg_jordan {j : ℕ} (b : Quiver.SingleObj (Fin j)) :
    quiverInDeg (Quiver.SingleObj (Fin j)) b = j := by
  rw [quiverInDeg_def, Fintype.sum_unique]; change Fintype.card (Fin j) = j; rw [Fintype.card_fin]

private lemma toNat_mulVec_quiverAdjMatrix_jordan {j : ℕ}
    (v : Quiver.SingleObj (Fin j) → ℕ) (b : Quiver.SingleObj (Fin j)) :
    ((quiverAdjMatrix (Quiver.SingleObj (Fin j)) *ᵥ fun a ↦ (v a : ℤ)) b).toNat = j * v b := by
  rw [toNat_mulVec_quiverAdjMatrix, Fintype.sum_unique, Subsingleton.elim default b]
  change Fintype.card (Fin j) * v b = j * v b; rw [Fintype.card_fin]

private lemma toNat_mulVec_quiverAdjMatrix_sub_jordan {V : Type*} [Fintype V] {j : ℕ}
    {c d : CardPoint (fun _ : Quiver.SingleObj (Fin j) ↦ V)} (hcd : c ≤ d)
    (b : Quiver.SingleObj (Fin j)) :
    ((quiverAdjMatrix (Quiver.SingleObj (Fin j)) *ᵥ
        fun a ↦ (d.val a : ℤ) - (c.val a : ℤ)) b).toNat = j * (d.val b - c.val b) := by
  rw [toNat_mulVec_quiverAdjMatrix_sub hcd, Fintype.sum_unique, Subsingleton.elim default b]
  change Fintype.card (Fin j) * (d.val b - c.val b) = j * (d.val b - c.val b); rw [Fintype.card_fin]

private lemma vecPow_jordan {R : Type*} [CommMonoid R] {j : ℕ}
    (q : Quiver.SingleObj (Fin j) → R) (e : Quiver.SingleObj (Fin j) → ℕ) :
    vecPow q e = q (jStar j) ^ e (jStar j) := by
  rw [vecPow_def, Fintype.prod_unique, Subsingleton.elim default (jStar j)]

private lemma vecFact_jordan {j : ℕ} (c : Quiver.SingleObj (Fin j) → ℕ) :
    vecFact c = (c (jStar j))! := by
  rw [vecFact_def, Fintype.prod_unique, Subsingleton.elim default (jStar j)]

private lemma vecL1Norm_jordan {j : ℕ} (c : Quiver.SingleObj (Fin j) → ℕ) :
    vecL1Norm c = c (jStar j) := by
  rw [vecL1Norm_def, Fintype.sum_unique, Subsingleton.elim default (jStar j)]

private lemma vecChoose_jordan {j : ℕ} (d c : Quiver.SingleObj (Fin j) → ℕ) :
    vecChoose d c = Nat.choose (d (jStar j)) (c (jStar j)) := by
  rw [vecChoose_def, Fintype.prod_unique, Subsingleton.elim default (jStar j)]

/-! ### Concrete Figure `\label{fig_00015}` Witness -/

/-- The three endomorphisms `(W₁, W₂, W₃)` on `Fin 7` depicted in `\label{fig_00015}`
(shifting 1-indexed vertices `1..7` to `0..6`, with colors blue=0, green=1, red=2). -/
def fig00015Map (i : Fin 3) (u : Fin 7) : Fin 7 :=
  ![![2, 4, 6, 4, 6, 6, 6], ![1, 6, 4, 5, 6, 6, 6], ![1, 3, 5, 6, 6, 4, 6]] i u

/-- Representation of the $3$-Jordan quiver on `Fin 7` corresponding to `fig00015Map`. -/
def fig00015Rep : RepOn (fun _ : Quiver.SingleObj (Fin 3) ↦ Fin 7) Finset.univ :=
  (jordanRepEquiv (Fin 7) 3).symm fig00015Map

private def fig00015Steps (u : Fin 7) : ℕ := ![5, 4, 3, 3, 1, 2, 0] u

/-- The representation `fig00015Rep` from `\label{fig_00015}` is eventually constant,
stabilizing to vertex `6` (vertex `7` in 1-based numbering). -/
theorem fig00015Rep_isEventuallyConstant : IsEventuallyConstant fig00015Rep := by
  refine (isEventuallyConstant_jordan_iff (by decide : 0 < 3) fig00015Map).2
    ⟨6, 5, fun l hl u ↦ ?_⟩
  have hstep : ∀ (i : Fin 3) (v : Fin 7), fig00015Steps (fig00015Map i v) ≤ fig00015Steps v - 1 :=
    fun i v ↦ by fin_cases i <;> fin_cases v <;> decide
  have hlen : ∀ (w : List (Fin 3)) (v : Fin 7),
      fig00015Steps (wordEval fig00015Map w v) ≤ fig00015Steps v - w.length := fun w v ↦ by
    induction w with
    | nil => simp
    | cons i r ih =>
      rw [wordEval_cons, List.length_cons]; have := hstep i (wordEval fig00015Map r v); omega
  have h5 : fig00015Steps u ≤ 5 := by fin_cases u <;> decide
  have h0 : fig00015Steps (wordEval fig00015Map l u) = 0 := by have := hlen l u; omega
  revert h0; generalize wordEval fig00015Map l u = v; fin_cases v <;> decide

end JordanBasics

/-! ### Edge- and Target-Variable Enumerators and `S_V`-Symmetry -/

section JordanGeneratingFunctions

private lemma map_chainProd {α F R S : Type*} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    [CommMonoid R] [CommMonoid S] [FunLike F R S] [MonoidHomClass F R S] (φ : F)
    (f : α → α → R) (Γ : Finset α) :
    φ (chainProd f Γ) = chainProd (fun x y ↦ φ (f x y)) Γ := by
  by_cases hc : IsChain (· < ·) (Γ : Set α)
  · rw [chainProd_of_isChain f hc, chainProd_of_isChain _ hc, map_prod]
  · rw [chainProd_of_not_isChain f hc, chainProd_of_not_isChain _ hc, map_one]

private def mapFinsetEmbedding {α β : Type*} (e : α ≃ β) : Finset α ↪ Finset β :=
  ⟨fun Γ ↦ Γ.map e.toEmbedding, fun _ _ h ↦ Finset.map_injective e.toEmbedding h⟩

@[simp] private lemma mapFinsetEmbedding_apply {α β : Type*} (e : α ≃ β) (Γ : Finset α) :
    mapFinsetEmbedding e Γ = Γ.map e.toEmbedding := rfl

private lemma map_mem_strictChainFinsetsIcc_orderIso {α β : Type*} [PartialOrder α]
    [PartialOrder β] [LocallyFiniteOrder α] [LocallyFiniteOrder β] [DecidableEq α] [DecidableEq β]
    [DecidableLT α] [DecidableLT β] (e : α ≃o β) {a b : α} {Γ : Finset α}
    (hΓ : Γ ∈ PosetChain.strictChainFinsetsIcc a b) :
    Γ.map e.toEquiv.toEmbedding ∈ PosetChain.strictChainFinsetsIcc (e a) (e b) := by
  obtain ⟨hsub, hch, ha, hb⟩ := PosetChain.mem_strictChainFinsetsIcc.1 hΓ
  refine PosetChain.mem_strictChainFinsetsIcc.2 ⟨fun y hy ↦ ?_,
    by rw [Finset.coe_map]; exact hch.image_of_map_rel _ _ e fun _ _ h ↦ e.strictMono h,
    Finset.mem_map.2 ⟨a, ha, rfl⟩, Finset.mem_map.2 ⟨b, hb, rfl⟩⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
  exact Finset.mem_Icc.2 ⟨e.monotone (Finset.mem_Icc.1 (hsub hx)).1,
    e.monotone (Finset.mem_Icc.1 (hsub hx)).2⟩

private lemma strictChainFinsetsIcc_map_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    [LocallyFiniteOrder α] [LocallyFiniteOrder β] [DecidableEq α] [DecidableEq β]
    [DecidableLT α] [DecidableLT β] (e : α ≃o β) (a b : α) :
    PosetChain.strictChainFinsetsIcc (e a) (e b) =
      (PosetChain.strictChainFinsetsIcc a b).map (mapFinsetEmbedding e.toEquiv) := by
  ext Γ'; rw [Finset.mem_map]
  refine ⟨fun hΓ' ↦ ⟨Γ'.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩,
    fun ⟨Γ, hΓ, h⟩ ↦ h ▸ map_mem_strictChainFinsetsIcc_orderIso e hΓ⟩
  · simpa only [OrderIso.symm_apply_apply] using map_mem_strictChainFinsetsIcc_orderIso e.symm hΓ'
  · ext y; simp only [mapFinsetEmbedding_apply, Finset.mem_map, Equiv.coe_toEmbedding,
      OrderIso.coe_toEquiv]
    exact ⟨fun ⟨_, ⟨x, hx, h1⟩, h2⟩ ↦ by subst h1; simpa [← h2] using hx,
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩

private lemma chainProd_map_orderIso {α β R : Type*} [PartialOrder α] [PartialOrder β]
    [DecidableEq α] [DecidableEq β] [DecidableLT α] [DecidableLT β] [CommMonoid R]
    (e : α ≃o β) (f : β → β → R) {Γ : Finset α} (hc : IsChain (· < ·) (Γ : Set α)) :
    chainProd f (Γ.map e.toEquiv.toEmbedding) = chainProd (fun x y ↦ f (e x) (e y)) Γ := by
  have hc' : IsChain (· < ·) ((Γ.map e.toEquiv.toEmbedding : Finset β) : Set β) := by
    rw [Finset.coe_map]; exact hc.image_of_map_rel _ _ e fun _ _ h ↦ e.strictMono h
  rw [chainProd_of_isChain f hc', chainProd_of_isChain _ hc]
  have hcast : ∀ (n m : ℕ) (hn : n = m) (g : Fin n → R),
      (∏ i : Fin n, g i) = ∏ i : Fin m, g (Fin.cast hn.symm i) := by rintro n _ rfl g; rfl
  rw [hcast _ _ (by rw [Finset.card_map]) _]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpt : ∀ k : Fin #Γ,
      (chainOrderIsoFin (Γ.map e.toEquiv.toEmbedding) hc'
        (Fin.cast (Finset.card_map _).symm k)).1 = e (chainOrderIsoFin Γ hc k).1 := fun k ↦ by
    let X := (chainOrderIsoFin Γ hc k).1; have hX := (chainOrderIsoFin Γ hc k).2
    have hfilter : (Γ.map e.toEquiv.toEmbedding).filter (· < e X) =
        (Γ.filter (· < X)).map e.toEquiv.toEmbedding := by
      ext y; simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨⟨z, hz, hy⟩, hlt⟩ ↦ ⟨z, ⟨hz, e.lt_iff_lt.1 (hy.symm ▸ hlt)⟩, hy⟩,
        fun ⟨z, ⟨hz, hlt⟩, hy⟩ ↦ ⟨⟨z, hz, hy⟩, hy ▸ e.strictMono hlt⟩⟩
    have hfin : (chainOrderIsoFin (Γ.map e.toEquiv.toEmbedding) hc').symm
        ⟨e X, Finset.mem_map.2 ⟨X, hX, rfl⟩⟩ = Fin.cast (Finset.card_map _).symm k :=
      Fin.ext <| by rw [chainOrderIsoFin_symm_val, hfilter, Finset.card_map,
        ← chainOrderIsoFin_symm_val Γ hc ⟨X, hX⟩]; simp [X]
    rw [← hfin, (chainOrderIsoFin (Γ.map e.toEquiv.toEmbedding) hc').apply_symm_apply]
  have h0 := hpt ⟨i.1, by omega⟩; have h1 := hpt ⟨i.1 + 1, by omega⟩
  simp only [Fin.val_cast]; rw [← h0, ← h1]; rfl

/-- Attaching weight matrix `M` in edge variables for the $j$-Jordan quiver (`0 < j`). -/
theorem attachingWeightMatrix_jordan {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (hj : 0 < j) (T U : Finset V) :
    attachingWeightMatrix (repDAGAssignment (fun _ : Quiver.SingleObj (Fin j) ↦ V))
        (liftJordanSub T) (liftJordanSub U) =
      if T ⊂ U then
        (-1 : EdgePoly (RepVertex (fun _ : Quiver.SingleObj (Fin j) ↦ V))) ^ (#(U \ T) - 1) *
          ∏ i : Fin j, ∏ u ∈ U \ T, ∑ v ∈ T,
            MvPolynomial.X (⟨⟨Quiver.SingleObj.star (Fin j), u⟩,
              ⟨Quiver.SingleObj.star (Fin j), v⟩, Quiver.SingleObj.toHom i⟩ :
              Quiver.Total (RepVertex (fun _ : Quiver.SingleObj (Fin j) ↦ V)))
      else 0 := by
  rw [attachingWeightMatrix_repDAGAssignment (jordan_quiverNonterminal hj).no_sink]
  by_cases hTU : T ⊂ U
  · rw [ite_eq_left (liftJordanSub_ssubset_iff.2 hTU), ite_eq_left hTU,
      ← liftJordanSub_sdiff, card_liftJordanSub, prod_jordanTotal]
    simp only [fiber_liftJordanSub]
  · have hnot : ¬ liftJordanSub (j := j) T ⊂ liftJordanSub U := by rwa [liftJordanSub_ssubset_iff]
    rw [ite_eq_right hnot, ite_eq_right hTU]

/-- Edge-variable matrix enumerator for $P(\mathbf{x})$ over the $j$-Jordan quiver. -/
theorem edgeGenFun_jordan_eq_inv {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (hj : 0 < j) :
    edgeGenFun (fun _ : Quiver.SingleObj (Fin j) ↦ V) =
      ∑ c : V,
        (∏ i : Fin j, MvPolynomial.X
          (⟨⟨Quiver.SingleObj.star (Fin j), c⟩,
            ⟨Quiver.SingleObj.star (Fin j), c⟩, Quiver.SingleObj.toHom i⟩ :
            Quiver.Total (RepVertex (fun _ : Quiver.SingleObj (Fin j) ↦ V)))) *
          (1 - attachingWeightMatrix
            (repDAGAssignment (fun _ : Quiver.SingleObj (Fin j) ↦ V)))⁻¹
            (liftJordanSub {c}) Finset.univ := by
  rw [edgeGenFun_eq_sum_transversals_inv (jordan_quiverNonterminal hj)]
  refine Fintype.sum_equiv (transversalsJordanEquiv V j) _ _ fun C ↦ ?_
  have hC : C.1 = liftJordanSub {transversalsJordanEquiv V j C} :=
    (congrArg Subtype.val ((transversalsJordanEquiv V j).symm_apply_apply C)).symm
  rw [prod_jordanTotal, ← hC]; rfl

/-- Edge-variable subset-chain formula for $P(\mathbf{x})$ over the $j$-Jordan quiver. -/
theorem edgeGenFun_jordan_eq_sum_chain {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (hj : 0 < j) :
    edgeGenFun (fun _ : Quiver.SingleObj (Fin j) ↦ V) =
      ∑ c : V,
        (∏ i : Fin j, MvPolynomial.X
          (⟨⟨Quiver.SingleObj.star (Fin j), c⟩,
            ⟨Quiver.SingleObj.star (Fin j), c⟩, Quiver.SingleObj.toHom i⟩ :
            Quiver.Total (RepVertex (fun _ : Quiver.SingleObj (Fin j) ↦ V)))) *
          ∑ Γ ∈ PosetChain.strictChainFinsetsIcc ({c} : Finset V) Finset.univ,
            (-1 : EdgePoly (RepVertex (fun _ : Quiver.SingleObj (Fin j) ↦ V))) ^
                (Fintype.card V - 1 - chainLen Γ) *
              chainProd (fun T₁ T₂ ↦
                ∏ i : Fin j, ∏ u ∈ T₂ \ T₁, ∑ v ∈ T₁,
                  MvPolynomial.X (⟨⟨Quiver.SingleObj.star (Fin j), u⟩,
                    ⟨Quiver.SingleObj.star (Fin j), v⟩, Quiver.SingleObj.toHom i⟩ :
                    Quiver.Total (RepVertex (fun _ : Quiver.SingleObj (Fin j) ↦ V)))) Γ := by
  rw [edgeGenFun_eq_sum_transversals (jordan_quiverNonterminal hj), ← Finset.sum_coe_sort]
  refine Fintype.sum_equiv (transversalsJordanEquiv V j) _ _ fun C ↦ ?_
  have hC : C.1 = liftJordanSub {transversalsJordanEquiv V j C} :=
    (congrArg Subtype.val ((transversalsJordanEquiv V j).symm_apply_apply C)).symm
  rw [hC, setWeight_stabilizingReps_eq_chain (jordan_quiverNonterminal hj).no_sink
    (Finset.subset_univ _), prod_jordanTotal]
  simp only [fiber_liftJordanSub, Finset.prod_singleton, Finset.sum_singleton]
  congr 1; conv_lhs => rw [← liftJordanSub_univ (V := V) (j := j)]
  rw [← liftJordanSubOrderIso_apply V j {transversalsJordanEquiv V j C},
    ← liftJordanSubOrderIso_apply V j Finset.univ,
    strictChainFinsetsIcc_map_orderIso (liftJordanSubOrderIso V j) _ Finset.univ, Finset.sum_map]
  refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
  have hcard : #(liftJordanSub (j := j) Finset.univ \
      liftJordanSub {transversalsJordanEquiv V j C}) = Fintype.card V - 1 := by
    rw [← liftJordanSub_sdiff, card_liftJordanSub,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_singleton]
  simp only [mapFinsetEmbedding_apply, liftJordanSubOrderIso_apply]
  rw [hcard, chainLen_def, chainLen_def, Finset.card_map,
    chainProd_map_orderIso (liftJordanSubOrderIso V j) _
      (PosetChain.mem_strictChainFinsetsIcc.1 hΓ).2.1]
  congr 1; refine chainProd_congr fun T₁ _ T₂ _ _ ↦ ?_
  rw [prod_jordanTotal]; simp only [liftJordanSubOrderIso_apply, ← liftJordanSub_sdiff,
    fiber_liftJordanSub]

/-- Target polynomial sum $e_1(T) = \sum_{v \in T} x_v \in \mathbb{Z}[x_v : v \in V]$. -/
noncomputable def e1V {V : Type*} (T : Finset V) : VertexPoly V := ∑ v ∈ T, MvPolynomial.X v
theorem e1V_def {V : Type*} (T : Finset V) : e1V T = ∑ v ∈ T, MvPolynomial.X v := rfl
@[simp] theorem e1V_empty {V : Type*} : e1V (∅ : Finset V) = 0 := by simp [e1V_def]
@[simp] theorem e1V_singleton {V : Type*} (v : V) : e1V ({v} : Finset V) = MvPolynomial.X v := by
  simp [e1V_def]
theorem e1V_insert {V : Type*} [DecidableEq V] {v : V} {S : Finset V} (hv : v ∉ S) :
    e1V (insert v S) = e1V S + MvPolynomial.X v := by
  rw [e1V_def, Finset.sum_insert hv, add_comm, ← e1V_def]

private lemma rename_vecPow_e1Vec_jordan {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (T : Finset V) (e : Quiver.SingleObj (Fin j) → ℕ) :
    MvPolynomial.rename RepVertex.elem (vecPow (e1Vec (liftJordanSub (j := j) T)) e) =
      e1V T ^ e (jStar j) := by
  rw [vecPow_jordan, map_pow, e1Vec_apply, fiber_liftJordanSub, e1_def, map_sum]
  simp only [MvPolynomial.rename_X, e1V_def]

/-- Equation `\eqref{target_weight_simplification}`: target-specialized attaching weight matrix $M$
for the $j$-Jordan quiver (`0 < j`). -/
theorem targetAttachingMatrix_jordan {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (hj : 0 < j) (T U : Finset V) :
    MvPolynomial.rename RepVertex.elem
        (targetAttachingMatrix (fun _ : Quiver.SingleObj (Fin j) ↦ V)
          (liftJordanSub T) (liftJordanSub U)) =
      if T ⊂ U then
        (-1 : VertexPoly V) ^ (#(U \ T) - 1) * (∑ v ∈ T, MvPolynomial.X v) ^ (j * #(U \ T))
      else 0 := by
  rw [targetAttachingMatrix_apply (jordan_quiverNonterminal hj).no_sink]
  by_cases hTU : T ⊂ U
  · rw [ite_eq_left (liftJordanSub_ssubset_iff.2 hTU), ite_eq_left hTU, map_mul, map_pow,
      map_neg, map_one, ← liftJordanSub_sdiff, card_liftJordanSub, rename_vecPow_e1Vec_jordan,
      e1V_def]
    simp only [fiber_liftJordanSub, ← Int.ofNat_sub (Finset.card_le_card hTU.subset),
      ← Finset.card_sdiff_of_subset hTU.subset]
    rw [toNat_mulVec_quiverAdjMatrix_jordan]
  · have hnot : ¬ liftJordanSub (j := j) T ⊂ liftJordanSub U := by rwa [liftJordanSub_ssubset_iff]
    rw [ite_eq_right hnot, ite_eq_right hTU, map_zero]

private lemma rename_inv_one_sub_targetAttachingMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {j : ℕ} (S U : Finset (RepVertex (fun _ : Quiver.SingleObj (Fin j) ↦ V))) :
    MvPolynomial.rename RepVertex.elem
        ((1 - targetAttachingMatrix (fun _ : Quiver.SingleObj (Fin j) ↦ V))⁻¹ S U) =
      (1 - (targetAttachingMatrix (fun _ : Quiver.SingleObj (Fin j) ↦ V)).map
        (MvPolynomial.rename RepVertex.elem))⁻¹ S U := by
  let M := targetAttachingMatrix (fun _ : Quiver.SingleObj (Fin j) ↦ V)
  let M' := M.map (MvPolynomial.rename RepVertex.elem)
  have hM' : ∀ A B, M' A B ≠ 0 → A < B := fun A B h ↦
    targetAttachingMatrix_strictUpper A B fun h0 ↦ h (by
      have h0' : M A B = 0 := h0
      change MvPolynomial.rename RepVertex.elem (M A B) = 0; rw [h0', map_zero])
  have hpow : ∀ k : ℕ, M' ^ k = (M ^ k).map (MvPolynomial.rename RepVertex.elem) := by
    intro k; induction k with
    | zero => refine Matrix.ext fun A B ↦ ?_; simp [Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]; refine Matrix.ext fun A B ↦ ?_
      rw [Matrix.mul_apply, Matrix.map_apply, Matrix.mul_apply, map_sum]
      exact Finset.sum_congr rfl fun C _ ↦ by rw [Matrix.map_apply, map_mul]; rfl
  rw [inv_one_sub_eq_sum_pow_of_strictUpper targetAttachingMatrix_strictUpper,
    inv_one_sub_eq_sum_pow_of_strictUpper hM', Matrix.sum_apply, Matrix.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [hpow d, Matrix.map_apply]

/-- Target-specialized matrix formula for $P(\mathbf{x})$ over the $j$-Jordan quiver. -/
theorem targetGenFun_jordan_eq_inv {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (hj : 0 < j) :
    MvPolynomial.rename RepVertex.elem
        (targetGenFun (fun _ : Quiver.SingleObj (Fin j) ↦ V)) =
      ∑ c : V,
        MvPolynomial.X c ^ j *
          (1 - (targetAttachingMatrix (fun _ : Quiver.SingleObj (Fin j) ↦ V)).map
            (MvPolynomial.rename RepVertex.elem))⁻¹ (liftJordanSub {c}) Finset.univ := by
  rw [targetGenFun_eq_inv (jordan_quiverNonterminal hj), map_sum]
  refine Fintype.sum_equiv (transversalsJordanEquiv V j) _ _ fun C ↦ ?_
  have hC : C.1 = liftJordanSub {transversalsJordanEquiv V j C} :=
    (congrArg Subtype.val ((transversalsJordanEquiv V j).symm_apply_apply C)).symm
  rw [map_mul, Fintype.prod_unique, map_pow, MvPolynomial.rename_X, quiverInDeg_jordan,
    rename_inv_one_sub_targetAttachingMatrix,
    Subsingleton.elim (default : Quiver.SingleObj (Fin j)) (jStar j), ← hC]; rfl

/-- Target-specialized chain formula for $w(\mathrm{EC}_S(U))$ over the $j$-Jordan quiver. -/
theorem targetSpec_stabilizingReps_jordan_eq_chain {V : Type*} [Fintype V] [DecidableEq V]
    {j : ℕ} (hj : 0 < j) {S U : Finset V} (hSU : S ⊆ U) :
    MvPolynomial.rename RepVertex.elem
        (targetSpec _ (∑ W ∈ stabilizingReps (fun _ : Quiver.SingleObj (Fin j) ↦ V)
          (liftJordanSub S) (liftJordanSub U), graphWeight (repGraph W))) =
      (∑ v ∈ S, MvPolynomial.X v) ^ (j * #S) *
        ∑ Γ ∈ PosetChain.strictChainFinsetsIcc S U,
          (-1 : VertexPoly V) ^ (#(U \ S) - chainLen Γ) *
            chainProd (fun T₁ T₂ ↦ (∑ v ∈ T₁, MvPolynomial.X v) ^ (j * #(T₂ \ T₁))) Γ := by
  rw [targetSpec_stabilizingReps_eq_chain (jordan_quiverNonterminal hj).no_sink
      (liftJordanSub_subset_iff.2 hSU),
    map_mul, rename_vecPow_e1Vec_jordan, toNat_mulVec_quiverAdjMatrix_jordan,
    fiber_liftJordanSub, map_sum, e1V_def]
  congr 1
  rw [← liftJordanSubOrderIso_apply V j S, ← liftJordanSubOrderIso_apply V j U,
    strictChainFinsetsIcc_map_orderIso (liftJordanSubOrderIso V j) S U, Finset.sum_map]
  refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
  simp only [mapFinsetEmbedding_apply, liftJordanSubOrderIso_apply]
  rw [map_mul, map_pow, map_neg, map_one, ← liftJordanSub_sdiff, card_liftJordanSub,
    chainLen_def, chainLen_def, Finset.card_map,
    map_chainProd (MvPolynomial.rename RepVertex.elem :
      VertexPoly (RepVertex (fun _ : Quiver.SingleObj (Fin j) ↦ V)) →ₐ[ℤ] VertexPoly V),
    chainProd_map_orderIso (liftJordanSubOrderIso V j) _
      (PosetChain.mem_strictChainFinsetsIcc.1 hΓ).2.1]
  congr 1; refine chainProd_congr fun T₁ _ T₂ _ hlt ↦ ?_
  rw [liftJordanSubOrderIso_apply, liftJordanSubOrderIso_apply, rename_vecPow_e1Vec_jordan]
  simp only [fiber_liftJordanSub, ← Int.ofNat_sub (Finset.card_le_card hlt.le),
    ← Finset.card_sdiff_of_subset hlt.le]
  rw [toNat_mulVec_quiverAdjMatrix_jordan, e1V_def]

/-- Target-specialized chain formula for $P(\mathbf{x})$ over the $j$-Jordan quiver. -/
theorem targetGenFun_jordan_eq_sum_chain {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (hj : 0 < j) :
    MvPolynomial.rename RepVertex.elem
        (targetGenFun (fun _ : Quiver.SingleObj (Fin j) ↦ V)) =
      ∑ c : V, MvPolynomial.X c ^ j *
        ∑ Γ ∈ PosetChain.strictChainFinsetsIcc ({c} : Finset V) Finset.univ,
          (-1 : VertexPoly V) ^ (Fintype.card V - 1 - chainLen Γ) *
            chainProd (fun T₁ T₂ ↦ (∑ v ∈ T₁, MvPolynomial.X v) ^ (j * #(T₂ \ T₁))) Γ := by
  rw [targetGenFun_def, edgeGenFun_eq_sum_transversals (jordan_quiverNonterminal hj),
    map_sum, map_sum, ← Finset.sum_coe_sort]
  refine Fintype.sum_equiv (transversalsJordanEquiv V j) _ _ fun C ↦ ?_
  have hC : C.1 = liftJordanSub {transversalsJordanEquiv V j C} :=
    (congrArg Subtype.val ((transversalsJordanEquiv V j).symm_apply_apply C)).symm
  rw [hC]; conv_lhs => rw [← liftJordanSub_univ (V := V) (j := j)]
  rw [targetSpec_stabilizingReps_jordan_eq_chain hj (Finset.subset_univ _),
    Finset.sum_singleton, Finset.card_singleton, mul_one,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_singleton]

/-- The target-specialized generating function $P(\mathbf{x})$ of the $j$-Jordan quiver is a
symmetric polynomial in $\{x_v : v \in V\}$. -/
theorem isSymmetric_targetGenFun_jordan {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (hj : 0 < j) :
    (MvPolynomial.rename RepVertex.elem
      (targetGenFun (fun _ : Quiver.SingleObj (Fin j) ↦ V))).IsSymmetric := by
  intro e; let μ : ∀ _ : Quiver.SingleObj (Fin j), Equiv.Perm V := fun _ ↦ e
  have hcomp : (e ∘ RepVertex.elem : RepVertex (fun _ : Quiver.SingleObj (Fin j) ↦ V) → V) =
      RepVertex.elem ∘ repVertexPerm μ := by
    ext ⟨a, v⟩; rw [Function.comp_apply, Function.comp_apply, repVertexPerm_apply]
  rw [MvPolynomial.rename_rename, hcomp, ← MvPolynomial.rename_rename]
  have hinv := congrArg (MvPolynomial.rename RepVertex.elem)
    (vertexPermHom_targetGenFun (V := fun _ : Quiver.SingleObj (Fin j) ↦ V)
      (jordan_quiverNonterminal hj) μ)
  simpa only [vertexPermHom_def, MvPolynomial.renameEquiv_apply] using hinv

end JordanGeneratingFunctions

/-! ### Codimension-Two Chain Formula and `j = 2` Examples (`V = Fin 3`, `Fin 100`) -/

section JordanPolynomialExamples

private lemma chainProd_pair {α R : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] [CommMonoid R] (f : α → α → R) {x y : α} (hxy : x < y) :
    chainProd f ({x, y} : Finset α) = f x y := by
  have hx : ({x} : Finset α) ∈ PosetChain.strictChainFinsetsIcc x x := by
    rw [PosetChain.strictChainFinsetsIcc_self]; exact Finset.mem_singleton_self _
  have h := (chainProd_insert_top f le_rfl hxy hx).2.2
  rwa [chainProd_singleton, one_mul,
    show insert y ({x} : Finset α) = {x, y} by ext w; simp [or_comm]] at h

private lemma chainProd_triple {α R : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] [CommMonoid R] (f : α → α → R) {x y z : α}
    (hxy : x < y) (hyz : y < z) : chainProd f ({x, y, z} : Finset α) = f x y * f y z := by
  have hpair : ({x, y} : Finset α) ∈ PosetChain.strictChainFinsetsIcc x y :=
    PosetChain.mem_strictChainFinsetsIcc.2
      ⟨Finset.insert_subset_iff.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, hxy.le⟩,
        Finset.singleton_subset_iff.2 (Finset.mem_Icc.2 ⟨hxy.le, le_rfl⟩)⟩,
        by simpa using IsChain.pair hxy, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have h := (chainProd_insert_top f hxy.le hyz hpair).2.2
  rw [chainProd_pair f hxy] at h
  rwa [show insert z ({x, y} : Finset α) = {x, y, z} by
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto] at h

private lemma isChain_triple {α : Type*} [PartialOrder α] [DecidableEq α] {x y z : α}
    (hxy : x < y) (hyz : y < z) : IsChain (· < ·) (({x, y, z} : Finset α) : Set α) := by
  intro u hu v hv hne
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact (hne rfl).elim | exact Or.inl hxy | exact Or.inr hxy |
      exact Or.inl hyz | exact Or.inr hyz | exact Or.inl (hxy.trans hyz) |
      exact Or.inr (hxy.trans hyz)

/-- Strict chain lattice between `S` and `insert a (insert b S)` for `a ∉ S`, `b ∉ S`,
`a ≠ b`. -/
theorem strictChainFinsetsIcc_codim_two {V : Type*} [DecidableEq V] {S : Finset V} {a b : V}
    (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    PosetChain.strictChainFinsetsIcc S (insert a (insert b S)) =
      {{S, insert a (insert b S)},
       {S, insert a S, insert a (insert b S)},
       {S, insert b S, insert a (insert b S)}} := by
  let U := insert a (insert b S)
  have haS : S ⊂ insert a S := Finset.ssubset_insert ha
  have hbS : S ⊂ insert b S := Finset.ssubset_insert hb
  have hau : insert a S ⊂ U := by
    dsimp only [U]; rw [Finset.insert_comm]
    exact Finset.ssubset_insert fun h ↦ by simp [hab.symm, hb] at h
  have hbu : insert b S ⊂ U := Finset.ssubset_insert fun h ↦ by simp [hab, ha] at h
  have hsu : S ⊂ U := haS.trans hau
  have hIcc : Finset.Icc S U = {S, insert a S, insert b S, U} := by
    ext T; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hST, hTU⟩ ↦ ?_, by rintro (rfl | rfl | rfl | rfl) <;>
      first | exact ⟨Subset.rfl, hsu.le⟩ | exact ⟨haS.le, hau.le⟩ |
        exact ⟨hbS.le, hbu.le⟩ | exact ⟨hsu.le, Subset.rfl⟩⟩
    have hm : ∀ {x}, x ∈ T → x = a ∨ x = b ∨ x ∈ S := fun hx ↦ by simpa [U] using hTU hx
    by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T
    · exact Or.inr (Or.inr (Or.inr (Finset.Subset.antisymm hTU
        (Finset.insert_subset haT (Finset.insert_subset hbT hST)))))
    · refine Or.inr (Or.inl (Finset.Subset.antisymm
        (fun x hx ↦ ?_) (Finset.insert_subset haT hST)))
      rcases hm hx with rfl | rfl | hxS <;> [simp; exact (hbT hx).elim; simp [hxS]]
    · refine Or.inr (Or.inr (Or.inl (Finset.Subset.antisymm
        (fun x hx ↦ ?_) (Finset.insert_subset hbT hST))))
      rcases hm hx with rfl | rfl | hxS <;> [exact (haT hx).elim; simp; simp [hxS]]
    · refine Or.inl (Finset.Subset.antisymm (fun x hx ↦ ?_) hST)
      rcases hm hx with rfl | rfl | hxS <;>
        [exact (haT hx).elim; exact (hbT hx).elim; exact hxS]
  ext Γ; rw [PosetChain.mem_strictChainFinsetsIcc, hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
  · rintro ⟨hsub, hch, _, _⟩
    have hnot : ¬ (insert a S ∈ Γ ∧ insert b S ∈ Γ) := fun ⟨haΓ, hbΓ⟩ ↦ by
      have hne : insert a S ≠ insert b S := fun h ↦ by
        have hm : a ∈ insert b S := h ▸ Finset.mem_insert_self a S; simp [hab, ha] at hm
      rcases hch haΓ hbΓ hne with h1 | h2
      · have hm : a ∈ insert b S := h1.le (Finset.mem_insert_self a S); simp [hab, ha] at hm
      · have hm : b ∈ insert a S := h2.le (Finset.mem_insert_self b S); simp [hab.symm, hb] at hm
    have hmem : ∀ T ∈ Γ, T = S ∨ T = insert a S ∨ T = insert b S ∨ T = U := fun T hT ↦ by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub hT
    by_cases haΓ : insert a S ∈ Γ
    · right; left; ext T; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hT ↦ by rcases hmem T hT with rfl | rfl | rfl | rfl <;> tauto,
        by rintro (rfl | rfl | rfl) <;> assumption⟩
    · by_cases hbΓ : insert b S ∈ Γ
      · right; right; ext T; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hT ↦ by rcases hmem T hT with rfl | rfl | rfl | rfl <;> tauto,
          by rintro (rfl | rfl | rfl) <;> assumption⟩
      · left; ext T; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hT ↦ by rcases hmem T hT with rfl | rfl | rfl | rfl <;> tauto,
          by rintro (rfl | rfl) <;> assumption⟩
  · rintro (rfl | rfl | rfl)
    · exact ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
        by simpa using IsChain.pair hsu, by simp, by simp⟩
    · exact ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
        isChain_triple haS hau, by simp, by simp⟩
    · exact ⟨fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
        isChain_triple hbS hbu, by simp, by simp⟩

/-- Lifted strict chain lattice between `liftJordanSub S` and
`liftJordanSub (insert a (insert b S))`. -/
theorem strictChainFinsetsIcc_liftJordanSub_codim_two {V : Type*} [DecidableEq V] (j : ℕ)
    {S : Finset V} {a b : V} (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    PosetChain.strictChainFinsetsIcc (liftJordanSub (j := j) S)
        (liftJordanSub (insert a (insert b S))) =
      {{liftJordanSub S, liftJordanSub (insert a (insert b S))},
       {liftJordanSub S, liftJordanSub (insert a S), liftJordanSub (insert a (insert b S))},
       {liftJordanSub S, liftJordanSub (insert b S), liftJordanSub (insert a (insert b S))}} := by
  rw [← liftJordanSubOrderIso_apply V j S,
    ← liftJordanSubOrderIso_apply V j (insert a (insert b S)),
    strictChainFinsetsIcc_map_orderIso (liftJordanSubOrderIso V j) S (insert a (insert b S)),
    strictChainFinsetsIcc_codim_two ha hb hab]
  simp only [Finset.map_insert, Finset.map_singleton, mapFinsetEmbedding_apply]; rfl

/-- General codimension-two formula for $w(\mathrm{EC}_S(S \cup \{a, b\}))$ in target variables
over the $j$-Jordan quiver (`0 < j`, `a ∉ S`, `b ∉ S`, `a ≠ b`). -/
theorem targetSpec_stabilizingReps_jordan_codim_two {V : Type*} [Fintype V] [DecidableEq V]
    {j : ℕ} (hj : 0 < j) (S : Finset V) {a b : V} (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    MvPolynomial.rename RepVertex.elem
        (targetSpec _ (∑ W ∈ stabilizingReps (fun _ : Quiver.SingleObj (Fin j) ↦ V)
          (liftJordanSub S) (liftJordanSub (insert a (insert b S))),
          graphWeight (repGraph W))) =
      e1V S ^ (j * #S) *
        (-(e1V S ^ (2 * j)) +
          e1V S ^ j * (e1V S + MvPolynomial.X a) ^ j +
          e1V S ^ j * (e1V S + MvPolynomial.X b) ^ j) := by
  let U := insert a (insert b S)
  have hSU : S ⊆ U := (Finset.subset_insert b S).trans (Finset.subset_insert a _)
  have haS : S ⊂ insert a S := Finset.ssubset_insert ha
  have hbS : S ⊂ insert b S := Finset.ssubset_insert hb
  have hba' : b ∉ insert a S := fun h ↦ by simp [hab.symm, hb] at h
  have hab' : a ∉ insert b S := fun h ↦ by simp [hab, ha] at h
  have hau : insert a S ⊂ U := by
    dsimp only [U]; rw [Finset.insert_comm]; exact Finset.ssubset_insert hba'
  have hbu : insert b S ⊂ U := Finset.ssubset_insert hab'
  have hsu : S ⊂ U := haS.trans hau
  have hdiff : ∀ {x : V} {A : Finset V}, x ∉ A → insert x A \ A = {x} := fun hx ↦ by
    ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hn⟩ ↦ h.elim id (absurd · hn), fun h ↦ ⟨Or.inl h, h ▸ hx⟩⟩
  have hUS : U \ S = {a, b} := by
    ext x; simp only [U, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hn⟩ ↦ hx.elim Or.inl fun hx' ↦ hx'.elim Or.inr (absurd · hn),
      fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl h, h ▸ ha⟩) fun h ↦ ⟨Or.inr (Or.inl h), h ▸ hb⟩⟩
  let Γ₁ : Finset (Finset V) := {S, U}
  let Γ₂ : Finset (Finset V) := {S, insert a S, U}
  let Γ₃ : Finset (Finset V) := {S, insert b S, U}
  have hc₁ : #Γ₁ = 2 := Finset.card_pair hsu.ne
  have hc₂ : #Γ₂ = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [haS.ne, hsu.ne]), Finset.card_pair hau.ne]
  have hc₃ : #Γ₃ = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hbS.ne, hsu.ne]), Finset.card_pair hbu.ne]
  have h23 : Γ₂ ≠ Γ₃ := fun h ↦ by
    have hm : insert a S ∈ Γ₃ := h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    simp only [Γ₃, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h' | h' | h'
    · exact haS.ne' h'
    · exact hab' (h' ▸ Finset.mem_insert_self a S)
    · exact hau.ne h'
  rw [targetSpec_stabilizingReps_jordan_eq_chain hj hSU, strictChainFinsetsIcc_codim_two ha hb hab]
  change e1V S ^ (j * #S) * ∑ Γ ∈ ({Γ₁, Γ₂, Γ₃} : Finset (Finset (Finset V))),
      (-1 : VertexPoly V) ^ (#(U \ S) - chainLen Γ) *
        chainProd (fun T₁ T₂ ↦ e1V T₁ ^ (j * #(T₂ \ T₁))) Γ = _
  have h1not : Γ₁ ∉ ({Γ₂, Γ₃} : Finset (Finset (Finset V))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> have := congrArg Finset.card h <;> omega
  rw [Finset.sum_insert h1not,
    Finset.sum_pair h23, show #(U \ S) = 2 by rw [hUS, Finset.card_pair hab],
    show chainLen Γ₁ = 1 by rw [chainLen_def, hc₁], show chainLen Γ₂ = 2 by rw [chainLen_def, hc₂],
    show chainLen Γ₃ = 2 by rw [chainLen_def, hc₃],
    show chainProd (fun T₁ T₂ ↦ e1V T₁ ^ (j * #(T₂ \ T₁))) Γ₁ = e1V S ^ (2 * j) by
      rw [chainProd_pair _ hsu, hUS, Finset.card_pair hab, mul_comm j 2],
    show chainProd (fun T₁ T₂ ↦ e1V T₁ ^ (j * #(T₂ \ T₁))) Γ₂ =
        e1V S ^ j * (e1V S + MvPolynomial.X a) ^ j by
      rw [chainProd_triple _ haS hau, hdiff ha, show U \ insert a S = insert b (insert a S) \
        insert a S by simp [U, Finset.insert_comm], hdiff hba']; simp [e1V_insert ha],
    show chainProd (fun T₁ T₂ ↦ e1V T₁ ^ (j * #(T₂ \ T₁))) Γ₃ =
        e1V S ^ j * (e1V S + MvPolynomial.X b) ^ j by
      rw [chainProd_triple _ hbS hbu, hdiff hb, hdiff hab']; simp [e1V_insert hb]]
  simp only [show (2 - 1 : ℕ) = 1 from rfl, Nat.sub_self, pow_one, pow_zero, one_mul, neg_one_mul]
  ring

/-- Example ($j = 2, V = [3]$): explicit $4 \times 4$ submatrix of $M$ on
$\{\{1\}, \{1, 2\}, \{1, 3\}, [3]\}$ in target variables (0-indexed on `Fin 3`). -/
theorem targetAttachingMatrix_jordan_two_fin3 :
    let idx : Fin 4 → Finset (RepVertex (fun _ : Quiver.SingleObj (Fin 2) ↦ Fin 3)) :=
      fun i ↦ liftJordanSub (![({0} : Finset (Fin 3)), {0, 1}, {0, 2}, {0, 1, 2}] i)
    ((targetAttachingMatrix (fun _ : Quiver.SingleObj (Fin 2) ↦ Fin 3)).map
        (MvPolynomial.rename RepVertex.elem)).submatrix idx idx =
      Matrix.of
        ![![0, MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 ^ 2, -(MvPolynomial.X 0 ^ 4)],
          ![0, 0, 0, (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2],
          ![0, 0, 0, (MvPolynomial.X 0 + MvPolynomial.X 2) ^ 2],
          ![0, 0, 0, 0]] := by
  intro idx
  have hidx : ∀ i : Fin 4, idx i = liftJordanSub (match i with
      | 0 => ({0} : Finset (Fin 3)) | 1 => {0, 1} | 2 => {0, 2} | 3 => {0, 1, 2}) :=
    fun i ↦ by fin_cases i <;> rfl
  have hrhs : ∀ a b : Fin 4, (Matrix.of
      ![![0, MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 ^ 2, -(MvPolynomial.X 0 ^ 4)],
        ![0, 0, 0, (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2],
        ![0, 0, 0, (MvPolynomial.X 0 + MvPolynomial.X 2) ^ 2],
        ![0, 0, 0, 0]] : Matrix (Fin 4) (Fin 4) (VertexPoly (Fin 3))) a b =
      match a, b with
      | 0, 1 => MvPolynomial.X 0 ^ 2
      | 0, 2 => MvPolynomial.X 0 ^ 2
      | 0, 3 => -(MvPolynomial.X 0 ^ 4)
      | 1, 3 => (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2
      | 2, 3 => (MvPolynomial.X 0 + MvPolynomial.X 2) ^ 2
      | _, _ => 0 := fun a b ↦ by fin_cases a <;> fin_cases b <;> simp
  refine Matrix.ext fun a b ↦ ?_
  rw [Matrix.submatrix_apply, Matrix.map_apply, hidx a, hidx b, hrhs a b,
    targetAttachingMatrix_jordan (by decide : 0 < 2)]
  fin_cases a <;> fin_cases b
  all_goals first
    | (rw [ite_eq_right_iff.mpr (by decide)]; simp)
    | (rw [ite_eq_left_iff.mpr (by decide)]
       first
       | (rw [show #(({0, 1} : Finset (Fin 3)) \ {0}) = 1 by decide]; simp)
       | (rw [show #(({0, 2} : Finset (Fin 3)) \ {0}) = 1 by decide]; simp)
       | (rw [show #(({0, 1, 2} : Finset (Fin 3)) \ {0}) = 2 by decide]; simp)
       | (rw [show #(({0, 1, 2} : Finset (Fin 3)) \ {0, 1}) = 1 by decide]
          simp [Finset.sum_insert, Finset.sum_singleton])
       | (rw [show #(({0, 1, 2} : Finset (Fin 3)) \ {0, 2}) = 1 by decide]
          simp [Finset.sum_insert, Finset.sum_singleton]))

private lemma targetSpec_stabilizingReps_jordan_fin3_singleton (c a b : Fin 3)
    (hca : a ∉ ({c} : Finset (Fin 3))) (hcb : b ∉ ({c} : Finset (Fin 3))) (hab : a ≠ b)
    (huniv : insert a (insert b ({c} : Finset (Fin 3))) = Finset.univ) :
    MvPolynomial.rename RepVertex.elem
        (targetSpec _ (∑ W ∈ stabilizingReps (fun _ : Quiver.SingleObj (Fin 2) ↦ Fin 3)
          (liftJordanSub ({c} : Finset (Fin 3))) Finset.univ, graphWeight (repGraph W))) =
      MvPolynomial.X c ^ 2 * (-(MvPolynomial.X c ^ 4) +
        MvPolynomial.X c ^ 2 * (MvPolynomial.X c + MvPolynomial.X a) ^ 2 +
        MvPolynomial.X c ^ 2 * (MvPolynomial.X c + MvPolynomial.X b) ^ 2) := by
  have h := targetSpec_stabilizingReps_jordan_codim_two (V := Fin 3) (j := 2)
    (by decide) ({c} : Finset (Fin 3)) hca hcb hab
  rw [huniv, liftJordanSub_univ] at h; simpa [e1V_singleton] using h

/-- Example ($j = 2, V = [3]$): target-specialized weight $w(\mathrm{EC}_{\{0\}}([3]))$. -/
theorem targetSpec_stabilizingReps_jordan_fin3_zero :
    MvPolynomial.rename RepVertex.elem
        (targetSpec _ (∑ W ∈ stabilizingReps (fun _ : Quiver.SingleObj (Fin 2) ↦ Fin 3)
          (liftJordanSub ({0} : Finset (Fin 3))) Finset.univ, graphWeight (repGraph W))) =
      MvPolynomial.X (0 : Fin 3) ^ 2 * (-(MvPolynomial.X 0 ^ 4) +
        MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 +
        MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 + MvPolynomial.X 2) ^ 2) :=
  targetSpec_stabilizingReps_jordan_fin3_singleton 0 1 2 (by decide) (by decide) (by decide)
    (by decide)

/-- Example ($j = 2, V = [3]$): explicit target-specialized generating function $P(\mathbf{x})$
obtained by summing over the three transversals. -/
theorem targetGenFun_jordan_two_fin3 :
    MvPolynomial.rename RepVertex.elem
        (targetGenFun (fun _ : Quiver.SingleObj (Fin 2) ↦ Fin 3)) =
      MvPolynomial.X (0 : Fin 3) ^ 2 * (-(MvPolynomial.X 0 ^ 4) +
        MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 +
        MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 + MvPolynomial.X 2) ^ 2) +
      MvPolynomial.X (1 : Fin 3) ^ 2 * (-(MvPolynomial.X 1 ^ 4) +
        MvPolynomial.X 1 ^ 2 * (MvPolynomial.X 1 + MvPolynomial.X 0) ^ 2 +
        MvPolynomial.X 1 ^ 2 * (MvPolynomial.X 1 + MvPolynomial.X 2) ^ 2) +
      MvPolynomial.X (2 : Fin 3) ^ 2 * (-(MvPolynomial.X 2 ^ 4) +
        MvPolynomial.X 2 ^ 2 * (MvPolynomial.X 2 + MvPolynomial.X 0) ^ 2 +
        MvPolynomial.X 2 ^ 2 * (MvPolynomial.X 2 + MvPolynomial.X 1) ^ 2) := by
  rw [targetGenFun_def,
    edgeGenFun_eq_sum_transversals (jordan_quiverNonterminal (by decide : 0 < 2)),
    map_sum, map_sum, ← Finset.sum_coe_sort]
  have hsum :
      (∑ C : ↥(transversals (fun _ : Quiver.SingleObj (Fin 2) ↦ Fin 3)),
        MvPolynomial.rename RepVertex.elem (targetSpec _
          (∑ W ∈ stabilizingReps _ C.1 Finset.univ, graphWeight (repGraph W)))) =
      ∑ c : Fin 3, MvPolynomial.rename RepVertex.elem (targetSpec _
        (∑ W ∈ stabilizingReps _ (liftJordanSub ({c} : Finset (Fin 3))) Finset.univ,
          graphWeight (repGraph W))) :=
    Fintype.sum_equiv (transversalsJordanEquiv (Fin 3) 2) _ _ fun C ↦ by
      rw [(congrArg Subtype.val ((transversalsJordanEquiv (Fin 3) 2).symm_apply_apply C)).symm]
      rfl
  rw [hsum, Fin.sum_univ_three, targetSpec_stabilizingReps_jordan_fin3_zero,
    targetSpec_stabilizingReps_jordan_fin3_singleton 1 0 2 (by decide) (by decide) (by decide)
      (by decide),
    targetSpec_stabilizingReps_jordan_fin3_singleton 2 0 1 (by decide) (by decide) (by decide)
      (by decide)]

/-- The initial subset `[98]` (0-indexed `{0, ..., 97}`) inside `Fin 100`. -/
def sub98 : Finset (Fin 100) := Finset.Iio ⟨98, by decide⟩
/-- The initial subset `[99]` (0-indexed `{0, ..., 98}`) inside `Fin 100`. -/
def sub99 : Finset (Fin 100) := insert ⟨98, by decide⟩ sub98
/-- The subset `[98] ∪ {100}` (0-indexed `{0, ..., 97} ∪ {99}`) inside `Fin 100`. -/
def sub98_100 : Finset (Fin 100) := insert ⟨99, by decide⟩ sub98

theorem card_sub98 : #sub98 = 98 := by
  calc #sub98 = #(Finset.univ : Finset (Fin 98)) := by
        symm; refine Finset.card_bij (fun i _ ↦ Fin.castLE (by decide) i)
          (fun i _ ↦ Finset.mem_Iio.2 i.2) (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)
          fun x hx ↦ ⟨⟨x.1, Fin.lt_def.1 (Finset.mem_Iio.1 hx)⟩, Finset.mem_univ _, rfl⟩
    _ = 98 := Finset.card_fin 98

/-- Target-specialized weight $w(\mathcal{R}([98])) = e_1([98])^{196}$ for $j = 2$. -/
theorem targetSpec_repGraphs_jordan_two_sub98 :
    MvPolynomial.rename RepVertex.elem
        (targetSpec _ (setWeight (repGraphs
          (liftJordanSub (V := Fin 100) (j := 2) sub98)))) = e1V sub98 ^ 196 := by
  rw [targetSpec_setWeight_repGraphs, rename_vecPow_e1Vec_jordan,
    toNat_mulVec_quiverAdjMatrix_jordan, fiber_liftJordanSub, card_sub98]

/-- Example ($j = 2, V = [100]$): target-specialized weight $w(\mathrm{EC}_{[98]}([100]))$. -/
theorem targetSpec_stabilizingReps_jordan_fin100 :
    MvPolynomial.rename RepVertex.elem
        (targetSpec _ (∑ W ∈ stabilizingReps (fun _ : Quiver.SingleObj (Fin 2) ↦ Fin 100)
          (liftJordanSub sub98) Finset.univ, graphWeight (repGraph W))) =
      e1V sub98 ^ 196 *
        (-(e1V sub98 ^ 4) + e1V sub98 ^ 2 * e1V sub99 ^ 2 + e1V sub98 ^ 2 * e1V sub98_100 ^ 2) := by
  have ha : (⟨98, by decide⟩ : Fin 100) ∉ sub98 := by simp [sub98]
  have hb : (⟨99, by decide⟩ : Fin 100) ∉ sub98 := by simp [sub98]
  have huniv : insert ⟨98, by decide⟩ (insert ⟨99, by decide⟩ sub98) =
      (Finset.univ : Finset (Fin 100)) := by
    ext x; simp only [sub98, Finset.mem_insert, Finset.mem_Iio, Finset.mem_univ, iff_true,
      Fin.lt_def, Fin.ext_iff]; omega
  have h := targetSpec_stabilizingReps_jordan_codim_two (V := Fin 100) (j := 2)
    (by decide) sub98 ha hb (by decide)
  rw [huniv, liftJordanSub_univ, card_sub98] at h
  rw [h, sub99, sub98_100, e1V_insert ha, e1V_insert hb]

end JordanPolynomialExamples

/-! ### Cardinality Matrix `N`, `(j, n) = (3, 5)` Example, and Liskovets Recurrence -/

section JordanCardinality

/-- Order isomorphism identifying `CardPoint` of the $j$-Jordan quiver on `V` with
`Fin (|V| + 1)`. -/
def cardPointEquivJordan (V : Type*) [Fintype V] (j : ℕ) :
    CardPoint (fun _ : Quiver.SingleObj (Fin j) ↦ V) ≃o Fin (Fintype.card V + 1) where
  toFun c := ⟨c.val (Quiver.SingleObj.star (Fin j)),
    Nat.lt_succ_of_le (c.le_card (Quiver.SingleObj.star (Fin j)))⟩
  invFun k := ⟨fun _ ↦ k.1, fun _ ↦ Nat.le_of_lt_succ k.2⟩
  left_inv c := by ext a; obtain rfl := Subsingleton.elim a (jStar j); rfl
  right_inv _ := rfl
  map_rel_iff' {c₁ c₂} := by
    change c₁.val (jStar j) ≤ c₂.val (jStar j) ↔ c₁ ≤ c₂; rw [CardPoint.le_iff]
    exact ⟨fun h a ↦ by obtain rfl := Subsingleton.elim a (jStar j); exact h, fun h ↦ h _⟩

@[simp] theorem cardPointEquivJordan_val {V : Type*} [Fintype V] (j : ℕ)
    (c : CardPoint (fun _ : Quiver.SingleObj (Fin j) ↦ V)) :
    (cardPointEquivJordan V j c : ℕ) = c.val (Quiver.SingleObj.star (Fin j)) := rfl
@[simp] theorem cardPointEquivJordan_symm_val {V : Type*} [Fintype V] (j : ℕ)
    (k : Fin (Fintype.card V + 1)) (a : Quiver.SingleObj (Fin j)) :
    ((cardPointEquivJordan V j).symm k).val a = k.1 := rfl
@[simp] theorem cardPointEquivJordan_bot {V : Type*} [Fintype V] (j : ℕ) :
    cardPointEquivJordan V j ⊥ = 0 := rfl
theorem cardPointEquivJordan_top {V : Type*} [Fintype V] (j : ℕ) :
    cardPointEquivJordan V j ⊤ = Fin.last (Fintype.card V) := by ext; simp
@[simp] theorem cardPointEquivJordan_one {V : Type*} [Fintype V] [Nonempty V] (j : ℕ) :
    cardPointEquivJordan V j 1 = 1 := by
  ext; simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ Fintype.card_pos)]
@[simp] theorem cardPointEquivJordan_cardVecPoint {V : Type*} [Fintype V] [DecidableEq V] (j : ℕ)
    (S : Finset V) :
    cardPointEquivJordan V j (cardVecPoint (liftJordanSub (j := j) S)) =
      ⟨#S, Nat.lt_succ_of_le (Finset.card_le_univ S)⟩ := by ext; simp [cardVec_apply]

/-- Attaching cardinality matrix `N` on `[0, n]` for the $j$-Jordan quiver. -/
def jordanCardMatrix (n j : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of fun t u ↦
    if t < u then
      ((-1 : ℚ) ^ (u.1 - t.1 - 1) / ((u.1 - t.1)! : ℚ)) * (t.1 : ℚ) ^ (j * (u.1 - t.1))
    else 0

theorem jordanCardMatrix_def (n j : ℕ) :
    jordanCardMatrix n j = Matrix.of fun t u ↦
      if t < u then
        ((-1 : ℚ) ^ (u.1 - t.1 - 1) / ((u.1 - t.1)! : ℚ)) * (t.1 : ℚ) ^ (j * (u.1 - t.1))
      else 0 := rfl

@[simp] theorem jordanCardMatrix_apply (n j : ℕ) (t u : Fin (n + 1)) :
    jordanCardMatrix n j t u =
      if t < u then
        ((-1 : ℚ) ^ (u.1 - t.1 - 1) / ((u.1 - t.1)! : ℚ)) * (t.1 : ℚ) ^ (j * (u.1 - t.1))
      else 0 := rfl

theorem jordanCardMatrix_strictUpper (n j : ℕ) (t u : Fin (n + 1))
    (hne : jordanCardMatrix n j t u ≠ 0) : t < u := by
  rw [jordanCardMatrix_apply] at hne; by_contra hnot; simp [hnot] at hne

/-- Bridge identifying `attachingCardMatrix` for the $j$-Jordan quiver on `V` with
`jordanCardMatrix (Fintype.card V) j`. -/
theorem attachingCardMatrix_jordan_eq (V : Type*) [Fintype V] (j : ℕ)
    (c d : CardPoint (fun _ : Quiver.SingleObj (Fin j) ↦ V)) :
    attachingCardMatrix (fun _ : Quiver.SingleObj (Fin j) ↦ V) c d =
      jordanCardMatrix (Fintype.card V) j
        (cardPointEquivJordan V j c) (cardPointEquivJordan V j d) := by
  by_cases hcd : c < d
  · have hlt := (cardPointEquivJordan V j).strictMono hcd
    rw [attachingCardMatrix_apply_of_lt _ hcd, jordanCardMatrix_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), vecL1Norm_jordan, vecFact_jordan,
      vecPow_jordan, toNat_mulVec_quiverAdjMatrix_sub_jordan hcd.le]; rfl
  · have hnlt : ¬ cardPointEquivJordan V j c < cardPointEquivJordan V j d := by
      simpa only [(cardPointEquivJordan V j).lt_iff_lt] using hcd
    rw [attachingCardMatrix_apply_of_not_lt _ hcd, jordanCardMatrix_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnlt)]

private lemma inv_one_sub_attachingCardMatrix_jordan_eq (V : Type*) [Fintype V] (j : ℕ)
    (c d : CardPoint (fun _ : Quiver.SingleObj (Fin j) ↦ V)) :
    (1 - attachingCardMatrix (fun _ : Quiver.SingleObj (Fin j) ↦ V))⁻¹ c d =
      (1 - jordanCardMatrix (Fintype.card V) j)⁻¹
        (cardPointEquivJordan V j c) (cardPointEquivJordan V j d) := by
  let e := cardPointEquivJordan V j
  have hpow : ∀ k : ℕ, ∀ x y,
      (attachingCardMatrix (fun _ : Quiver.SingleObj (Fin j) ↦ V) ^ k) x y =
        (jordanCardMatrix (Fintype.card V) j ^ k) (e x) (e y) := by
    intro k; induction k with
    | zero => intro x y; simp only [pow_zero, Matrix.one_apply, e.injective.eq_iff]
    | succ k ih =>
      intro x y; rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine Fintype.sum_equiv e.toEquiv _ _ fun z ↦ ?_
      rw [ih x z]; exact congrArg (_ * ·) (attachingCardMatrix_jordan_eq V j z y)
  have hcard : Fintype.card (CardPoint (fun _ : Quiver.SingleObj (Fin j) ↦ V)) =
      Fintype.card (Fin (Fintype.card V + 1)) := Fintype.card_congr e.toEquiv
  rw [inv_one_sub_eq_sum_pow_of_strictUpper (attachingCardMatrix_strictUpper _),
    inv_one_sub_eq_sum_pow_of_strictUpper (jordanCardMatrix_strictUpper _ j),
    Matrix.sum_apply, Matrix.sum_apply, hcard]
  exact Finset.sum_congr rfl fun k _ ↦ hpow k c d

/-- Cardinality of eventually constant $j$-Jordan quiver representations on nonempty `V`:
$|\mathrm{EC}| = |V|! (I - N)^{-1}_{1, |V|}$. -/
theorem card_eventuallyConstantReps_jordan_eq_inv {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {j : ℕ} (hj : 0 < j) :
    (#(eventuallyConstantReps (fun _ : Quiver.SingleObj (Fin j) ↦ V)) : ℚ) =
      ((Fintype.card V)! : ℚ) *
        (1 - jordanCardMatrix (Fintype.card V) j)⁻¹ 1 (Fin.last (Fintype.card V)) := by
  rw [card_eventuallyConstantReps_eq_inv _ (jordan_quiverNonterminal hj),
    inv_one_sub_attachingCardMatrix_jordan_eq, cardPointEquivJordan_one, cardPointEquivJordan_top,
    vecFact_jordan]

/-- Cardinality of stabilizing $j$-Jordan quiver representations $\mathrm{EC}_S(U)$:
$|\mathrm{EC}_S(U)| = |S|^{j|S|} (|U| - |S|)! (I - N)^{-1}_{|S|, |U|}$. -/
theorem card_stabilizingReps_jordan_eq_inv {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (hj : 0 < j) {S U : Finset V} (hSU : S ⊆ U) :
    (#(stabilizingReps (fun _ : Quiver.SingleObj (Fin j) ↦ V)
        (liftJordanSub S) (liftJordanSub U)) : ℚ) =
      ((#S ^ (j * #S) * (#U - #S)! : ℕ) : ℚ) *
        (1 - jordanCardMatrix (Fintype.card V) j)⁻¹
          ⟨#S, Nat.lt_succ_of_le (Finset.card_le_univ S)⟩
          ⟨#U, Nat.lt_succ_of_le (Finset.card_le_univ U)⟩ := by
  rw [card_stabilizingReps_eq_inv (jordan_quiverNonterminal hj).no_sink
      (liftJordanSub_subset_iff.2 hSU),
    inv_one_sub_attachingCardMatrix_jordan_eq, cardPointEquivJordan_cardVecPoint,
    cardPointEquivJordan_cardVecPoint, vecPow_jordan, toNat_mulVec_quiverAdjMatrix_jordan,
    cardVec_apply, fiber_liftJordanSub, vecFact_jordan]
  simp only [Pi.sub_apply, cardVec_apply, fiber_liftJordanSub, Nat.cast_mul, Nat.cast_pow]

/-- Example ($j = 3, V = [5]$): explicit entries of the submatrix $N[1, 5]$. -/
theorem jordanCardMatrix_three_five_submatrix :
    (jordanCardMatrix 5 3).submatrix
        (fun i : Fin 5 ↦ (⟨i.1 + 1, by omega⟩ : Fin 6))
        (fun i : Fin 5 ↦ (⟨i.1 + 1, by omega⟩ : Fin 6)) =
      Matrix.of
        ![![0, 1, -1 / 2, 1 / 6, -1 / 24], ![0, 0, 8, -32, 256 / 3],
          ![0, 0, 0, 27, -729 / 2], ![0, 0, 0, 0, 64], ![0, 0, 0, 0, 0]] := by
  ext a b; rw [Matrix.submatrix_apply, jordanCardMatrix_apply]
  fin_cases a <;> fin_cases b <;> norm_num [Nat.factorial_succ, Nat.factorial_zero]

/-- Jordan quiver specialization $E_j(s, u) = |\mathrm{EC}_S(U)|$ for $|S| = s \le u = |U|$
(guarded to `0` if `u < s`). -/
noncomputable def jordanECCard (j s u : ℕ) : ℕ :=
  if h : s ≤ u then
    ecCard (fun _ : Quiver.SingleObj (Fin j) ↦ Fin u)
      ⟨fun _ ↦ s, fun _ ↦ (Fintype.card_fin u).symm ▸ h⟩ ⊤
  else 0

theorem jordanECCard_def (j s u : ℕ) :
    jordanECCard j s u =
      if h : s ≤ u then
        ecCard (fun _ : Quiver.SingleObj (Fin j) ↦ Fin u)
          ⟨fun _ ↦ s, fun _ ↦ (Fintype.card_fin u).symm ▸ h⟩ ⊤
      else 0 := rfl

theorem jordanECCard_of_not_le (j : ℕ) {s u : ℕ} (h : ¬ s ≤ u) : jordanECCard j s u = 0 := by
  simp [jordanECCard_def, h]

private def ptV (V : Type*) [Fintype V] (j m : ℕ) :
    CardPoint (fun _ : Quiver.SingleObj (Fin j) ↦ V) :=
  ⟨fun _ ↦ min m (Fintype.card V), fun _ ↦ min_le_right _ _⟩

private lemma sum_Ico_cardPoint_jordan {V R : Type*} [Fintype V] [AddCommMonoid R] (j : ℕ)
    (c d : CardPoint (fun _ : Quiver.SingleObj (Fin j) ↦ V)) (f : ℕ → R) :
    ∑ t ∈ Finset.Ico c d, f (t.val (jStar j)) =
      ∑ t ∈ Finset.Ico (c.val (jStar j)) (d.val (jStar j)), f t := by
  refine Finset.sum_bij (fun t _ ↦ t.val (jStar j))
    (fun t ht ↦ ?_) (fun t₁ _ t₂ _ h ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨hct, htd⟩ := Finset.mem_Ico.1 ht
    obtain ⟨_, a, ha⟩ := CardPoint.lt_iff.1 htd
    obtain rfl := Subsingleton.elim a (jStar j); exact Finset.mem_Ico.2 ⟨hct _, ha⟩
  · ext a; obtain rfl := Subsingleton.elim a (jStar j); exact h
  · obtain ⟨hct, htu⟩ := Finset.mem_Ico.1 ht
    exact ⟨⟨fun _ ↦ t, fun _ ↦ htu.le.trans (d.le_card _)⟩, Finset.mem_Ico.2 ⟨fun _ ↦ hct,
      CardPoint.lt_iff.2 ⟨fun _ ↦ htu.le, jStar j, htu⟩⟩, rfl⟩

private lemma ecCard_jordan_rec_any {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (hj : 0 < j) {c d : CardPoint (fun _ : Quiver.SingleObj (Fin j) ↦ V)} (hcd : c ≤ d) :
    (ecCard (fun _ : Quiver.SingleObj (Fin j) ↦ V) c d : ℤ) =
      (if c.val (jStar j) = d.val (jStar j) then ((c.val (jStar j) ^ (j * c.val (jStar j)) : ℕ) : ℤ)
      else 0) +
      ∑ t ∈ Finset.Ico (c.val (jStar j)) (d.val (jStar j)),
        (-1 : ℤ) ^ (d.val (jStar j) - t - 1) *
          (Nat.choose (d.val (jStar j) - c.val (jStar j)) (t - c.val (jStar j)) : ℤ) *
          ((t ^ (j * (d.val (jStar j) - t)) : ℕ) : ℤ) *
          (ecCard (fun _ : Quiver.SingleObj (Fin j) ↦ V) c (ptV V j t) : ℤ) := by
  let V' := fun _ : Quiver.SingleObj (Fin j) ↦ V
  rw [ecCard_rec (jordan_quiverNonterminal hj).no_sink hcd]; congr 1
  · have hc_iff : c = d ↔ c.val (jStar j) = d.val (jStar j) :=
      ⟨congrArg (fun x : CardPoint V' ↦ x.val (jStar j)), fun h ↦ by
        ext a; obtain rfl := Subsingleton.elim a (jStar j); exact h⟩
    rw [if_congr hc_iff rfl rfl]; split_ifs
    · rw [vecPow_jordan, toNat_mulVec_quiverAdjMatrix_jordan]
    · rfl
  · refine (Finset.sum_congr rfl fun t ht ↦ ?_).trans (sum_Ico_cardPoint_jordan j c d _)
    obtain ⟨_, htd⟩ := Finset.mem_Ico.1 ht
    have ht_eq : t = ptV V j (t.val (jStar j)) := by
      ext a; obtain rfl := Subsingleton.elim a (jStar j); simp [ptV, Nat.min_eq_left (t.le_card _)]
    rw [vecL1Norm_jordan, vecChoose_jordan, vecPow_jordan,
      toNat_mulVec_quiverAdjMatrix_sub_jordan htd.le, congrArg (fun x ↦ (ecCard V' c x : ℤ)) ht_eq]
    rfl

private lemma ecCard_jordan_congr {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {j : ℕ} (hj : 0 < j) :
    ∀ (m : ℕ) (c₁ d₁ : CardPoint (fun _ : Quiver.SingleObj (Fin j) ↦ V₁))
      (c₂ d₂ : CardPoint (fun _ : Quiver.SingleObj (Fin j) ↦ V₂)),
      c₁ ≤ d₁ → c₂ ≤ d₂ → c₁.val (jStar j) = c₂.val (jStar j) →
      d₁.val (jStar j) = m → d₂.val (jStar j) = m →
      ecCard (fun _ : Quiver.SingleObj (Fin j) ↦ V₁) c₁ d₁ =
        ecCard (fun _ : Quiver.SingleObj (Fin j) ↦ V₂) c₂ d₂ := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro c₁ d₁ c₂ d₂ h₁ h₂ hc hm₁ hm₂
    apply Nat.cast_injective (R := ℤ)
    rw [ecCard_jordan_rec_any hj h₁, ecCard_jordan_rec_any hj h₂, hc, hm₁, hm₂]
    congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨hst, htm⟩ := Finset.mem_Ico.1 ht
    have htv₁ : t ≤ Fintype.card V₁ := htm.le.trans (hm₁ ▸ d₁.le_card _)
    have htv₂ : t ≤ Fintype.card V₂ := htm.le.trans (hm₂ ▸ d₂.le_card _)
    have hc₁ : c₁ ≤ ptV V₁ j t := fun a ↦ by
      obtain rfl := Subsingleton.elim a (jStar j)
      simpa [ptV, Nat.min_eq_left htv₁, hc] using hst
    have hc₂ : c₂ ≤ ptV V₂ j t := fun a ↦ by
      obtain rfl := Subsingleton.elim a (jStar j)
      simpa [ptV, Nat.min_eq_left htv₂] using hst
    rw [ih t htm c₁ (ptV V₁ j t) c₂ (ptV V₂ j t) hc₁ hc₂ hc
      (by simp [ptV, Nat.min_eq_left htv₁]) (by simp [ptV, Nat.min_eq_left htv₂])]

/-- Cardinality of `ecCard` over the $j$-Jordan quiver depends only on the scalar sizes `c ≤ d`.
-/
theorem ecCard_jordan_eq_jordanECCard {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (hj : 0 < j) {c d : CardPoint (fun _ : Quiver.SingleObj (Fin j) ↦ V)} (hcd : c ≤ d) :
    ecCard (fun _ : Quiver.SingleObj (Fin j) ↦ V) c d =
      jordanECCard j (c.val (Quiver.SingleObj.star (Fin j)))
        (d.val (Quiver.SingleObj.star (Fin j))) := by
  let u := d.val (jStar j); have hcu : c.val (jStar j) ≤ u := hcd _
  let c' : CardPoint (fun _ : Quiver.SingleObj (Fin j) ↦ Fin u) :=
    ⟨fun _ ↦ c.val (jStar j), fun _ ↦ (Fintype.card_fin u).symm ▸ hcu⟩
  have hdef : jordanECCard j (c.val (jStar j)) u =
      ecCard (fun _ : Quiver.SingleObj (Fin j) ↦ Fin u) c' ⊤ := by
    rw [jordanECCard_def]; split_ifs; rfl
  rw [show d.val (Quiver.SingleObj.star (Fin j)) = u from rfl, hdef]
  exact ecCard_jordan_congr hj u c d c' ⊤ hcd le_top rfl rfl (by simp)

/-- Remark (`\label{remark:card_recurrence}`, Jordan specialization):
$E_j(s, u) = \delta_{s, u} s^{js} + \sum_{s \le t < u} (-1)^{u - t - 1} \binom{u - s}{t - s}
t^{j(u - t)} E_j(s, t)$. -/
theorem jordanECCard_rec {j s u : ℕ} (hj : 0 < j) (hsu : s ≤ u) :
    (jordanECCard j s u : ℤ) =
      (if s = u then ((s ^ (j * s) : ℕ) : ℤ) else 0) +
        ∑ t ∈ Finset.Ico s u,
          (-1 : ℤ) ^ (u - t - 1) * (Nat.choose (u - s) (t - s) : ℤ) *
            ((t ^ (j * (u - t)) : ℕ) : ℤ) * (jordanECCard j s t : ℤ) := by
  let c : CardPoint (fun _ : Quiver.SingleObj (Fin j) ↦ Fin u) :=
    ⟨fun _ ↦ s, fun _ ↦ (Fintype.card_fin u).symm ▸ hsu⟩
  have hdef : jordanECCard j s u = ecCard (fun _ : Quiver.SingleObj (Fin j) ↦ Fin u) c ⊤ := by
    rw [jordanECCard_def]; split_ifs; rfl
  rw [hdef, ecCard_jordan_rec_any hj (le_top : c ≤ ⊤)]
  have htop : (⊤ : CardPoint (fun _ : Quiver.SingleObj (Fin j) ↦ Fin u)).val (jStar j) = u := by
    simp
  simp only [c, htop]; congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htu : t ≤ u := (Finset.mem_Ico.1 ht).2.le
  have hct : c ≤ ptV (Fin u) j t := fun a ↦ by
    obtain rfl := Subsingleton.elim a (jStar j)
    simpa [c, ptV, Fintype.card_fin, Nat.min_eq_left htu] using (Finset.mem_Ico.1 ht).1
  rw [ecCard_jordan_eq_jordanECCard hj hct]
  simp [c, ptV, Fintype.card_fin, Nat.min_eq_left htu]

/-- `jordanECCard j (#S) (#U)` equals `#(stabilizingReps _ (liftJordanSub S) (liftJordanSub U))`
for any `S ⊆ U`. -/
theorem jordanECCard_eq_card_stabilizingReps {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (hj : 0 < j) {S U : Finset V} (hSU : S ⊆ U) :
    jordanECCard j (#S) (#U) =
      #(stabilizingReps (fun _ : Quiver.SingleObj (Fin j) ↦ V)
        (liftJordanSub S) (liftJordanSub U)) := by
  rw [← ecCard_eq_card_stabilizingReps (jordan_quiverNonterminal hj).no_sink
      (liftJordanSub_subset_iff.2 hSU) rfl rfl,
    ecCard_jordan_eq_jordanECCard hj (cardVecPoint_mono (liftJordanSub_subset_iff.2 hSU))]
  simp [cardVec_apply]

/-- Cardinality recurrence for $|\mathrm{EC}|$ over the $j$-Jordan quiver on nonempty `V`:
$|\mathrm{EC}| = \delta_{1, |V|} + |V| \sum_{1 \le t < |V|} (-1)^{|V|-t-1} \binom{|V|-1}{t-1}
t^{j(|V|-t)} E_j(1, t)$. -/
theorem card_eventuallyConstantReps_jordan_rec {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {j : ℕ} (hj : 0 < j) :
    (#(eventuallyConstantReps (fun _ : Quiver.SingleObj (Fin j) ↦ V)) : ℤ) =
      (if Fintype.card V = 1 then 1 else 0) +
        (Fintype.card V : ℤ) *
          ∑ t ∈ Finset.Ico 1 (Fintype.card V),
            (-1 : ℤ) ^ (Fintype.card V - t - 1) *
              (Nat.choose (Fintype.card V - 1) (t - 1) : ℤ) *
              ((t ^ (j * (Fintype.card V - t)) : ℕ) : ℤ) * (jordanECCard j 1 t : ℤ) := by
  let V' := fun _ : Quiver.SingleObj (Fin j) ↦ V
  rw [card_eventuallyConstantReps_rec V' (jordan_quiverNonterminal hj)]; congr 1
  · have hiff : (1 : CardPoint V') = ⊤ ↔ Fintype.card V = 1 :=
      ⟨fun h ↦ by simpa [V'] using (congrArg (fun x : CardPoint V' ↦ x.val (jStar j)) h).symm,
        fun h ↦ by ext a; dsimp [V']; simp [h]⟩
    rw [if_congr hiff rfl rfl]
  · rw [vecPow_def, Fintype.prod_unique]; simp only [pow_one]; congr 1
    refine (Finset.sum_congr rfl fun t ht ↦ ?_).trans
      (by simpa only [CardPoint.one_val, CardPoint.top_val] using
        sum_Ico_cardPoint_jordan j (1 : CardPoint V') ⊤ (fun t ↦
          (-1 : ℤ) ^ (Fintype.card V - t - 1) * (Nat.choose (Fintype.card V - 1) (t - 1) : ℤ) *
            ((t ^ (j * (Fintype.card V - t)) : ℕ) : ℤ) * (jordanECCard j 1 t : ℤ)))
    obtain ⟨h1t, htd⟩ := Finset.mem_Ico.1 ht
    rw [vecL1Norm_jordan, vecChoose_jordan, vecPow_jordan,
      toNat_mulVec_quiverAdjMatrix_sub_jordan htd.le, ecCard_jordan_eq_jordanECCard hj h1t]
    simp only [Pi.sub_apply, CardPoint.top_val, CardPoint.one_val, V']

/-- Example ($j = 3, V = [5]$): the number of eventually constant $3$-tuples of endomorphisms
on `Fin 5` is `992,905`. -/
theorem card_eventuallyConstantReps_jordan_three_fin5 :
    #(eventuallyConstantReps (fun _ : Quiver.SingleObj (Fin 3) ↦ Fin 5)) = 992905 := by
  have hrec (u : ℕ) (hu : 1 ≤ u) : (jordanECCard 3 1 u : ℤ) =
      (if 1 = u then 1 else 0) + ∑ t ∈ Finset.Ico 1 u,
        (-1 : ℤ) ^ (u - t - 1) * (Nat.choose (u - 1) (t - 1) : ℤ) *
          ((t ^ (3 * (u - t)) : ℕ) : ℤ) * (jordanECCard 3 1 t : ℤ) := by
    simpa using jordanECCard_rec (j := 3) (s := 1) (u := u) (by decide) hu
  have h1 : jordanECCard 3 1 1 = 1 := by
    apply Nat.cast_injective (R := ℤ); rw [hrec 1 le_rfl]; simp
  have h2 : jordanECCard 3 1 2 = 1 := by
    apply Nat.cast_injective (R := ℤ)
    rw [hrec 2 (by decide), show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, h1]
    norm_num
  have h3 : jordanECCard 3 1 3 = 15 := by
    apply Nat.cast_injective (R := ℤ)
    rw [hrec 3 (by decide), show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide),
      h1, h2]; norm_num
  have h4 : jordanECCard 3 1 4 = 1024 := by
    apply Nat.cast_injective (R := ℤ)
    rw [hrec 4 (by decide), show Finset.Ico 1 4 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), h1, h2, h3]
    norm_num [Nat.choose_succ_succ, Nat.choose_zero_right]
  apply Nat.cast_injective (R := ℤ)
  rw [card_eventuallyConstantReps_jordan_rec (V := Fin 5) (by decide : 0 < 3), Fintype.card_fin,
    show Finset.Ico 1 5 = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), h1, h2, h3, h4]
  norm_num [Nat.choose_succ_succ, Nat.choose_zero_right]

/-- Number $a_j(n, s) = |\mathcal{D}_S(U)|$ of representable DAGs on `Fin (n + s)` with sink
set of size `s` for the $j$-Jordan quiver. -/
noncomputable def jordanSinkDAGCard (j n s : ℕ) : ℕ :=
  #(sinkSet (repDAGAssignment (fun _ : Quiver.SingleObj (Fin j) ↦ Fin (n + s)))
    (liftJordanSub (Finset.univ.filter fun v : Fin (n + s) ↦ v.1 < s)) Finset.univ)

theorem jordanSinkDAGCard_def (j n s : ℕ) :
    jordanSinkDAGCard j n s =
      #(sinkSet (repDAGAssignment (fun _ : Quiver.SingleObj (Fin j) ↦ Fin (n + s)))
        (liftJordanSub (Finset.univ.filter fun v : Fin (n + s) ↦ v.1 < s)) Finset.univ) := rfl

/-- Scaling identity $E_j(s, n + s) = a_j(n, s) s^{js}$ relating `jordanECCard` and
`jordanSinkDAGCard`. -/
theorem jordanECCard_add_eq_mul_jordanSinkDAGCard {j : ℕ} (hj : 0 < j) (n s : ℕ) :
    jordanECCard j s (n + s) = jordanSinkDAGCard j n s * s ^ (j * s) := by
  let S : Finset (Fin (n + s)) := Finset.univ.filter fun v : Fin (n + s) ↦ v.1 < s
  have hcardS : #S = s := by
    calc #S = #(Finset.univ : Finset (Fin s)) := by
          symm; refine Finset.card_bij (fun i _ ↦ Fin.castLE (Nat.le_add_left s n) i)
            (fun i _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2⟩)
            (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)
            fun v hv ↦ ⟨⟨v.1, (Finset.mem_filter.1 hv).2⟩, Finset.mem_univ _, rfl⟩
      _ = s := Finset.card_fin s
  have hec := jordanECCard_eq_card_stabilizingReps (V := Fin (n + s)) hj (Finset.subset_univ S)
  rw [hcardS, show (#(Finset.univ : Finset (Fin (n + s)))) = n + s from Fintype.card_fin _,
    liftJordanSub_univ] at hec
  rw [hec, card_stabilizingReps (jordan_quiverNonterminal hj).no_sink (Finset.subset_univ _),
    card_repGraphs_eq_vecPow, vecPow_jordan, toNat_mulVec_quiverAdjMatrix_jordan, cardVec_apply,
    fiber_liftJordanSub, hcardS, jordanSinkDAGCard_def]

/-- **Liskovets' recurrence** (Theorem 3.1 of Liskovets 2006): under $k = j$, $r = s \ge 1$,
$n = u - s$, and scaling $E_j(s, m + s) = a(m) s^{js}$, the scaled sequence $a(n)$ satisfies
$a(n) = \delta_{n, 0} + \sum_{m=0}^{n-1} (-1)^{n-m-1} \binom{n}{m} (m+s)^{j(n-m)} a(m)$. -/
theorem liskovets_recurrence_eq {j s n : ℕ} (hj : 0 < j) (hs : 1 ≤ s) (a : ℕ → ℕ)
    (ha : ∀ m : ℕ, m ≤ n → jordanECCard j s (m + s) = a m * s ^ (j * s)) :
    (a n : ℤ) =
      (if n = 0 then 1 else 0) +
        ∑ m ∈ Finset.range n,
          (-1 : ℤ) ^ (n - m - 1) * (Nat.choose n m : ℤ) *
            (((m + s) ^ (j * (n - m)) : ℕ) : ℤ) * (a m : ℤ) := by
  have hrec := jordanECCard_rec hj (Nat.le_add_left s n)
  have hmul : (a n : ℤ) * ((s ^ (j * s) : ℕ) : ℤ) =
      ((if n = 0 then 1 else 0) +
        ∑ m ∈ Finset.range n,
          (-1 : ℤ) ^ (n - m - 1) * (Nat.choose n m : ℤ) *
            (((m + s) ^ (j * (n - m)) : ℕ) : ℤ) * (a m : ℤ)) * ((s ^ (j * s) : ℕ) : ℤ) := by
    have hL : (a n : ℤ) * ((s ^ (j * s) : ℕ) : ℤ) = (jordanECCard j s (n + s) : ℤ) := by
      exact_mod_cast (ha n le_rfl).symm
    rw [hL, hrec, add_mul, Finset.sum_mul]; congr 1
    · have hiff : s = n + s ↔ n = 0 := ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      rw [if_congr hiff rfl rfl]; split_ifs <;> ring
    · refine (Finset.sum_bij (fun m _ ↦ m + s)
        (fun m hm ↦ Finset.mem_Ico.2 ⟨Nat.le_add_left _ _, by rw [Finset.mem_range] at hm; omega⟩)
        (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
        (fun t ht ↦ ⟨t - s, Finset.mem_range.2 (by
            obtain ⟨_, h2⟩ := Finset.mem_Ico.1 ht; omega),
          Nat.sub_add_cancel (Finset.mem_Ico.1 ht).1⟩)
        fun m hm ↦ ?_).symm
      rw [Finset.mem_range] at hm
      have ham : (jordanECCard j s (m + s) : ℤ) = (a m : ℤ) * ((s ^ (j * s) : ℕ) : ℤ) := by
        exact_mod_cast ha m hm.le
      rw [show n + s - (m + s) = n - m by omega, Nat.add_sub_cancel, Nat.add_sub_cancel, ham]; ring
  exact Int.eq_of_mul_eq_mul_right (Nat.cast_ne_zero.2 (Nat.pow_pos hs).ne') hmul

/-- Liskovets' recurrence instantiated at `jordanSinkDAGCard j · s`. -/
theorem jordanSinkDAGCard_rec {j s n : ℕ} (hj : 0 < j) (hs : 1 ≤ s) :
    (jordanSinkDAGCard j n s : ℤ) =
      (if n = 0 then 1 else 0) +
        ∑ m ∈ Finset.range n,
          (-1 : ℤ) ^ (n - m - 1) * (Nat.choose n m : ℤ) *
            (((m + s) ^ (j * (n - m)) : ℕ) : ℤ) * (jordanSinkDAGCard j m s : ℤ) :=
  liskovets_recurrence_eq hj hs (fun m ↦ jordanSinkDAGCard j m s)
    fun m _ ↦ jordanECCard_add_eq_mul_jordanSinkDAGCard hj m s

end JordanCardinality

end Papers.arxiv_2606_16956
