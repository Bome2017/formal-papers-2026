module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Jiang, Yuhan Jiang, Yiyang Li, Lujia
   Wang, Aitao Zhang, "Disjoint unions and fixed-parameter algorithms for chromatic villainy",
   arXiv:2610.13556, https://arxiv.org/abs/2610.13556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13556.Defs
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Hamming

/-!
# Counterexamples to Unrestricted Superadditivity Under Disjoint Union

Formalization of Section 3 of Jiang, Jiang, Li, Wang, and Zhang
(`arXiv:2610.13556`), proving that neither weak chromatic villainy $B_{\mathrm w}$ nor ordinary
chromatic villainy $B$ is superadditive on arbitrary connected summands, under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2610_13556.doubleStar`, `Papers.arxiv_2610_13556.doubleStar_connected`,
  `Papers.arxiv_2610_13556.chromaticNumber_doubleStar`,
  `Papers.arxiv_2610_13556.weakVillainy_doubleStar`: the balanced double star $T_s$ of order
  $6s + 2$, its connectedness, chromatic number $2$, and exact weak villainy
  $B_{\mathrm w}(T_s) = 2\lfloor(3s+1)/2\rfloor$.
- `Papers.arxiv_2610_13556.weakVillainy_doubleStar_sum_completeGraph_fin3_le`,
  `Papers.arxiv_2610_13556.exists_weakVillainy_sum_completeGraph_fin3_lt`: the upper bound
  $B_{\mathrm w}(T_s \sqcup K_3) \le 2s + 3$ by averaging over off-diagonal color pairs, and
  Theorem 3.1 showing $B_{\mathrm w}(G \sqcup K_3) < B_{\mathrm w}(G) + B_{\mathrm w}(K_3) - C$.
- `Papers.arxiv_2610_13556.max_card_sub_hammingDist_ge_of_disjoint_fiber`,
  `Papers.arxiv_2610_13556.min_hammingDist_le_of_disjoint_fiber`: the general agreement lower
  bound $\max\{0, \lceil(3p_X - N)/2\rceil\}$ when two proper targets of profile $\mathbf p$ have
  disjoint color-$X$ fibers.
- `Papers.arxiv_2610_13556.joinGraphJt`, `Papers.arxiv_2610_13556.joinGraphJt_connected`,
  `Papers.arxiv_2610_13556.chromaticNumber_joinGraphJt`,
  `Papers.arxiv_2610_13556.villainy_joinGraphJt`,
  `Papers.arxiv_2610_13556.villainy_joinGraphJt_sum_le`,
  `Papers.arxiv_2610_13556.exists_villainy_self_sum_lt`: the connected $3$-chromatic graph
  $J_t = \overline{K_{5t}} \vee (K_{t,2t} \sqcup K_{t,3t})$ with $B(J_t) = 12t$ and
  $B(J_t \sqcup J_t) \le 24t - \lceil 3t/2 \rceil$, establishing Theorem 3.2
  $B(G \sqcup G) < 2B(G) - C$.

## Source correspondence

- `chromatic_villainy_unions_recognition.tex` (`arXiv:2610.13556`, Section 3):
  - : `doubleStar`, `weakVillainy_doubleStar`,
    `weakVillainy_doubleStar_sum_completeGraph_fin3_le`,
    `exists_weakVillainy_sum_completeGraph_fin3_lt`.
  - `\eqref{union:disjoint-class-bound}`: `max_card_sub_hammingDist_ge_of_disjoint_fiber`,
    `min_hammingDist_le_of_disjoint_fiber`.
  - : `joinGraphJt`, `villainy_joinGraphJt`,
    `villainy_joinGraphJt_sum_le`, `exists_villainy_self_sum_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13556

open SimpleGraph Finset

/-! ### Auxiliary counting and graph-sum helpers -/

section Helpers

private lemma card_filter_sum {α β : Type*} [Fintype α] [Fintype β] (P : α ⊕ β → Prop)
    [DecidablePred P] [DecidablePred fun a ↦ P (Sum.inl a)]
    [DecidablePred fun b ↦ P (Sum.inr b)] :
    #(univ.filter P) =
      #(univ.filter fun a ↦ P (Sum.inl a)) + #(univ.filter fun b ↦ P (Sum.inr b)) := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_sum]
  exact Fintype.card_congr Equiv.subtypeSum

private lemma card_filter_unit (P : Unit → Prop) [DecidablePred P] :
    #(univ.filter P) = if P () then 1 else 0 := by
  by_cases h : P ()
  · have heq : (univ.filter P) = univ := by ext ⟨⟩; simp [h]
    rw [heq]; simp [h]
  · have heq : (univ.filter P) = ∅ := by ext ⟨⟩; simp [h]
    rw [heq]; simp [h]

private lemma card_filter_fin_lt (n k : ℕ) :
    #(univ.filter fun i : Fin n ↦ i.1 < k) = min k n := by
  rw [← Fintype.card_subtype, ← Fintype.card_fin (min k n)]
  refine Fintype.card_congr ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, Nat.lt_min.mpr ⟨hi, i.2⟩⟩,
    fun j ↦ ⟨⟨j.1, (Nat.lt_min.mp j.2).2⟩, (Nat.lt_min.mp j.2).1⟩, ?_, ?_⟩
  · intro ⟨i, hi⟩; rfl
  · intro j; rfl

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] :
    #(s.filter P) + #(s.filter fun x ↦ ¬ P x) = #s := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
  congr 1
  ext x
  simp only [mem_union, mem_filter]
  tauto

private lemma chromaticNumber_le_of_hom {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) : G.chromaticNumber ≤ H.chromaticNumber := by
  by_cases hH : H.chromaticNumber = ⊤
  · simp [hH]
  · have hc : G.Colorable H.chromaticNumber.toNat :=
      (colorable_of_chromaticNumber_ne_top hH).of_hom f
    exact hc.chromaticNumber_le.trans_eq (ENat.natCast_toNat hH)

private lemma profile_sum_apply {V W C : Type*} [Fintype V] [Fintype W] [DecidableEq C]
    (w : V ⊕ W → C) (c : C) :
    profile w c = profile (w ∘ Sum.inl) c + profile (w ∘ Sum.inr) c := by
  classical
  simpa [profile_def] using card_filter_sum (fun x : V ⊕ W ↦ w x = c)

private lemma hammingDist_sum_apply {V W C : Type*} [Fintype V] [Fintype W] [DecidableEq C]
    (w y : V ⊕ W → C) :
    hammingDist w y = hammingDist (w ∘ Sum.inl) (y ∘ Sum.inl) +
      hammingDist (w ∘ Sum.inr) (y ∘ Sum.inr) := by
  change #(univ.filter fun x : V ⊕ W ↦ w x ≠ y x) =
    #(univ.filter fun u : V ↦ w (Sum.inl u) ≠ y (Sum.inl u)) +
    #(univ.filter fun v : W ↦ w (Sum.inr v) ≠ y (Sum.inr v))
  exact card_filter_sum (fun x : V ⊕ W ↦ w x ≠ y x)

private lemma minProperDistWithProfile_comp_perm {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (π : Equiv.Perm (Fin k)) (p : Fin k → ℕ) (w : V → Fin k) :
    minProperDistWithProfile G k (fun c ↦ p (π.symm c)) (π ∘ w) =
      minProperDistWithProfile G k p w := by
  by_cases hp : p ∈ feasibleProfilesOf G k
  · have hp' : (fun c ↦ p (π.symm c)) ∈ feasibleProfilesOf G k := by
      obtain ⟨y, hy⟩ := (mem_feasibleProfilesOf_iff G k p).mp hp
      rw [mem_feasibleProfilesOf_iff]
      refine ⟨Coloring.mk (fun v ↦ π (y v)) fun huv ↦ π.injective.ne (y.valid huv), ?_⟩
      rw [← hy]
      exact profile_comp_perm π y
    apply le_antisymm
    · obtain ⟨y, hy, hdist⟩ := exists_properClassOf_hammingDist_eq hp w
      let y' : G.Coloring (Fin k) :=
        Coloring.mk (fun v ↦ π (y v)) fun huv ↦ π.injective.ne (y.valid huv)
      have hy' : y' ∈ properClassOf G k (fun c ↦ p (π.symm c)) := by
        rw [mem_properClassOf_iff]
        have hprof : profile (y' : V → Fin k) = profile (π ∘ (y : V → Fin k)) := rfl
        rw [hprof, profile_comp_perm, (mem_properClassOf_iff G k p y).mp hy]
      calc minProperDistWithProfile G k (fun c ↦ p (π.symm c)) (π ∘ w)
          ≤ hammingDist (π ∘ w) y' := minProperDistWithProfile_le _ hy'
        _ = hammingDist w y := hammingDist_comp (fun _ ↦ π) (fun _ ↦ π.injective)
        _ = minProperDistWithProfile G k p w := hdist
    · obtain ⟨y', hy', hdist⟩ := exists_properClassOf_hammingDist_eq hp' (π ∘ w)
      let y : G.Coloring (Fin k) :=
        Coloring.mk (fun v ↦ π.symm (y' v)) fun huv ↦ π.symm.injective.ne (y'.valid huv)
      have hy : y ∈ properClassOf G k p := by
        rw [mem_properClassOf_iff]
        have hprof : profile (y : V → Fin k) = profile (π.symm ∘ (y' : V → Fin k)) := rfl
        rw [hprof, profile_comp_perm, (mem_properClassOf_iff G k _ y').mp hy']
        ext c; simp
      have hcomp : (fun v ↦ π.symm ((π ∘ w) v)) = w := by ext v; simp
      calc minProperDistWithProfile G k p w
          ≤ hammingDist w y := minProperDistWithProfile_le _ hy
        _ = hammingDist (π ∘ w) y' := by
            have h := hammingDist_comp (fun _ ↦ π.symm) (fun _ ↦ π.symm.injective)
              (x := π ∘ w) (y := y')
            change hammingDist (fun v ↦ π.symm ((π ∘ w) v)) y = hammingDist (π ∘ w) y' at h
            rw [hcomp] at h
            exact h
        _ = minProperDistWithProfile G k (fun c ↦ p (π.symm c)) (π ∘ w) := hdist
  · have hp' : (fun c ↦ p (π.symm c)) ∉ feasibleProfilesOf G k := by
      intro hmem
      obtain ⟨y', hy'⟩ := (mem_feasibleProfilesOf_iff G k _).mp hmem
      apply hp
      rw [mem_feasibleProfilesOf_iff]
      refine ⟨Coloring.mk (fun v ↦ π.symm (y' v)) fun huv ↦ π.symm.injective.ne (y'.valid huv), ?_⟩
      have hprof : profile (π.symm ∘ (y' : V → Fin k)) = p := by
        rw [profile_comp_perm, hy']
        ext c; simp
      exact hprof
    rw [minProperDistWithProfile_eq_zero_of_not_mem hp,
      minProperDistWithProfile_eq_zero_of_not_mem hp']

private lemma repairRadiusOf_comp_perm {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (π : Equiv.Perm (Fin k)) (p : Fin k → ℕ) :
    repairRadiusOf G k (fun c ↦ p (π.symm c)) = repairRadiusOf G k p := by
  apply le_antisymm
  · refine Finset.sup_le fun w hw ↦ ?_
    have hw' : π.symm ∘ w ∈ wordClass G k p := by
      rw [mem_wordClass_iff, profile_comp_perm]
      ext c
      have h := congrFun ((mem_wordClass_iff G k _ w).mp hw) (π c)
      simpa using h
    have hcomp : π ∘ (π.symm ∘ w) = w := by ext v; simp
    calc minProperDistWithProfile G k (fun c ↦ p (π.symm c)) w
        = minProperDistWithProfile G k (fun c ↦ p (π.symm c)) (π ∘ (π.symm ∘ w)) := by rw [hcomp]
      _ = minProperDistWithProfile G k p (π.symm ∘ w) :=
          minProperDistWithProfile_comp_perm G k π p (π.symm ∘ w)
      _ ≤ repairRadiusOf G k p := Finset.le_sup hw'
  · refine Finset.sup_le fun w hw ↦ ?_
    have hw' : π ∘ w ∈ wordClass G k (fun c ↦ p (π.symm c)) := by
      rw [mem_wordClass_iff, profile_comp_perm]
      ext c
      exact congrFun ((mem_wordClass_iff G k p w).mp hw) (π.symm c)
    calc minProperDistWithProfile G k p w
        = minProperDistWithProfile G k (fun c ↦ p (π.symm c)) (π ∘ w) :=
          (minProperDistWithProfile_comp_perm G k π p w).symm
      _ ≤ repairRadiusOf G k (fun c ↦ p (π.symm c)) := Finset.le_sup hw'

end Helpers

/-! ### Double star $T_s$ and weak superadditivity counterexample -/

section DoubleStar

/-- Adjacency predicate for the double star $T_s$ on `(Unit ⊕ Fin (3 * s)) ⊕ (Unit ⊕ Fin (3 * s))`,
with an edge between the two centers `Sum.inl (Sum.inl ())` and `Sum.inr (Sum.inl ())` and $3s$
leaves attached to each center. -/
def doubleStarAdj (s : ℕ) :
    (Unit ⊕ Fin (3 * s)) ⊕ (Unit ⊕ Fin (3 * s)) →
      (Unit ⊕ Fin (3 * s)) ⊕ (Unit ⊕ Fin (3 * s)) → Prop
  | .inl (.inl ()), .inr (.inl ()) => True
  | .inr (.inl ()), .inl (.inl ()) => True
  | .inl (.inl ()), .inl (.inr _) => True
  | .inl (.inr _), .inl (.inl ()) => True
  | .inr (.inl ()), .inr (.inr _) => True
  | .inr (.inr _), .inr (.inl ()) => True
  | _, _ => False

/-- The balanced double star $T_s$ of order $6s + 2$, consisting of a central edge $uv$ with $3s$
leaves adjoined to each endpoint. -/
def doubleStar (s : ℕ) : SimpleGraph ((Unit ⊕ Fin (3 * s)) ⊕ (Unit ⊕ Fin (3 * s))) where
  Adj := doubleStarAdj s
  symm.symm x y h := by
    rcases x with ((⟨⟩ | i) | (⟨⟩ | i)) <;> rcases y with ((⟨⟩ | j) | (⟨⟩ | j)) <;>
      simp_all [doubleStarAdj]
  loopless.irrefl x h := by
    rcases x with ((⟨⟩ | i) | (⟨⟩ | i)) <;> simp [doubleStarAdj] at h

@[simp]
lemma doubleStar_adj_centers (s : ℕ) :
    (doubleStar s).Adj (Sum.inl (Sum.inl ())) (Sum.inr (Sum.inl ())) := trivial

@[simp]
lemma doubleStar_adj_left_leaf (s : ℕ) (i : Fin (3 * s)) :
    (doubleStar s).Adj (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inr i)) := trivial

@[simp]
lemma doubleStar_adj_right_leaf (s : ℕ) (j : Fin (3 * s)) :
    (doubleStar s).Adj (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr j)) := trivial

/-- The double star $T_s$ is connected for every $s \ge 0$. -/
theorem doubleStar_connected (s : ℕ) : (doubleStar s).Connected := by
  let u : (Unit ⊕ Fin (3 * s)) ⊕ (Unit ⊕ Fin (3 * s)) := Sum.inl (Sum.inl ())
  have hu : ∀ x, (doubleStar s).Reachable u x := by
    intro x
    rcases x with ((⟨⟩ | i) | (⟨⟩ | j))
    · exact Reachable.refl _
    · exact Adj.reachable (doubleStar_adj_left_leaf s i)
    · exact Adj.reachable (doubleStar_adj_centers s)
    · exact (Adj.reachable (doubleStar_adj_centers s)).trans
        (Adj.reachable (doubleStar_adj_right_leaf s j))
  exact {
    preconnected := fun x y ↦ (hu x).symm.trans (hu y)
    nonempty := ⟨u⟩
  }

/-- Bipartition bit of a vertex in `doubleStar s`: `0` on $\{u\} \cup L_v$ and `1` on
$\{v\} \cup L_u$. -/
def doubleStarSide {s : ℕ} :
    (Unit ⊕ Fin (3 * s)) ⊕ (Unit ⊕ Fin (3 * s)) → Fin 2
  | .inl (.inl ()) => 0
  | .inl (.inr _) => 1
  | .inr (.inl ()) => 1
  | .inr (.inr _) => 0

/-- Canonical proper $2$-coloring of `doubleStar s`. -/
def doubleStarColoring (s : ℕ) : (doubleStar s).Coloring (Fin 2) :=
  Coloring.mk doubleStarSide fun {x y} hadj ↦ by
    rcases x with ((⟨⟩ | i) | (⟨⟩ | i)) <;> rcases y with ((⟨⟩ | j) | (⟨⟩ | j)) <;>
      simp [doubleStar, doubleStarAdj, doubleStarSide] at hadj ⊢

/-- Flipped proper $2$-coloring of `doubleStar s`. -/
def doubleStarColoringFlip (s : ℕ) : (doubleStar s).Coloring (Fin 2) :=
  Coloring.mk (fun x ↦ doubleStarSide x + 1) fun {x y} hadj ↦ by
    have h : doubleStarSide x ≠ doubleStarSide y := (doubleStarColoring s).valid hadj
    simpa using h

/-- Every double star $T_s$ has chromatic number $2$. -/
theorem chromaticNumber_doubleStar (s : ℕ) : (doubleStar s).chromaticNumber = 2 := by
  apply le_antisymm
  · exact (doubleStarColoring s).colorable.chromaticNumber_le.trans_eq (by simp)
  · let f : completeGraph (Fin 2) →g doubleStar s :=
      ⟨fun i ↦ if i = 0 then Sum.inl (Sum.inl ()) else Sum.inr (Sum.inl ()), fun {i j} hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [doubleStar, doubleStarAdj]⟩
    calc (2 : ℕ∞) = (completeGraph (Fin 2)).chromaticNumber := by simp [chromaticNumber_top]
      _ ≤ (doubleStar s).chromaticNumber := chromaticNumber_le_of_hom f

private lemma doubleStar_coloring_dichotomy (s : ℕ) (y : (doubleStar s).Coloring (Fin 2)) :
    y = doubleStarColoring s ∨ y = doubleStarColoringFlip s := by
  let u : (Unit ⊕ Fin (3 * s)) ⊕ (Unit ⊕ Fin (3 * s)) := Sum.inl (Sum.inl ())
  let v : (Unit ⊕ Fin (3 * s)) ⊕ (Unit ⊕ Fin (3 * s)) := Sum.inr (Sum.inl ())
  have huv : y u ≠ y v := y.valid (doubleStar_adj_centers s)
  have hu_leaf : ∀ i : Fin (3 * s), y u ≠ y (Sum.inl (Sum.inr i)) :=
    fun i ↦ y.valid (doubleStar_adj_left_leaf s i)
  have hv_leaf : ∀ j : Fin (3 * s), y v ≠ y (Sum.inr (Sum.inr j)) :=
    fun j ↦ y.valid (doubleStar_adj_right_leaf s j)
  have hfin2 : ∀ c : Fin 2, c = 0 ∨ c = 1 := by intro c; fin_cases c <;> simp
  rcases hfin2 (y u) with hyu | hyu
  · left
    have hyv : y v = 1 := by
      rcases hfin2 (y v) with hv | hv
      · exact absurd (hyu.trans hv.symm) huv
      · exact hv
    apply RelHom.ext; intro x
    rcases x with ((⟨⟩ | i) | (⟨⟩ | j))
    · exact hyu
    · rcases hfin2 (y (.inl (.inr i))) with hi | hi
      · exact absurd (hyu.trans hi.symm) (hu_leaf i)
      · exact hi
    · exact hyv
    · rcases hfin2 (y (.inr (.inr j))) with hj | hj
      · exact hj
      · exact absurd (hyv.trans hj.symm) (hv_leaf j)
  · right
    have hyv : y v = 0 := by
      rcases hfin2 (y v) with hv | hv
      · exact hv
      · exact absurd (hyu.trans hv.symm) huv
    apply RelHom.ext; intro x
    rcases x with ((⟨⟩ | i) | (⟨⟩ | j))
    · exact hyu
    · rcases hfin2 (y (.inl (.inr i))) with hi | hi
      · exact hi
      · exact absurd (hyu.trans hi.symm) (hu_leaf i)
    · exact hyv
    · rcases hfin2 (y (.inr (.inr j))) with hj | hj
      · exact absurd (hyv.trans hj.symm) (hv_leaf j)
      · exact hj

private lemma card_doubleStarSide_eq (s : ℕ) (c : Fin 2) :
    #(univ.filter fun x : (Unit ⊕ Fin (3 * s)) ⊕ (Unit ⊕ Fin (3 * s)) ↦
      doubleStarSide x = c) = 3 * s + 1 := by
  classical
  fin_cases c
  · change #(univ.filter fun x : (Unit ⊕ Fin (3 * s)) ⊕ (Unit ⊕ Fin (3 * s)) ↦
      doubleStarSide x = 0) = 3 * s + 1
    rw [card_filter_sum, card_filter_sum, card_filter_sum, card_filter_unit, card_filter_unit]
    simp only [doubleStarSide, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      filter_false, card_empty, filter_true, card_univ, Fintype.card_fin]
    omega
  · change #(univ.filter fun x : (Unit ⊕ Fin (3 * s)) ⊕ (Unit ⊕ Fin (3 * s)) ↦
      doubleStarSide x = 1) = 3 * s + 1
    rw [card_filter_sum, card_filter_sum, card_filter_sum, card_filter_unit, card_filter_unit]
    simp only [doubleStarSide, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      filter_true, card_univ, Fintype.card_fin, filter_false, card_empty]
    omega

private lemma profile_doubleStarColoring (s : ℕ) :
    profile (doubleStarColoring s) = ![3 * s + 1, 3 * s + 1] := by
  ext c
  fin_cases c <;> rw [profile_def] <;> exact card_doubleStarSide_eq s _

private lemma profile_doubleStarColoringFlip (s : ℕ) :
    profile (doubleStarColoringFlip s) = ![3 * s + 1, 3 * s + 1] := by
  have h : (doubleStarColoringFlip s : _ → Fin 2) =
      (Equiv.addRight (1 : Fin 2)) ∘ (doubleStarColoring s) := by
    ext x; rfl
  rw [h, profile_comp_perm, profile_doubleStarColoring]
  ext c
  fin_cases c <;> simp

private lemma hammingDist_doubleStar_add (s : ℕ)
    (w : (Unit ⊕ Fin (3 * s)) ⊕ (Unit ⊕ Fin (3 * s)) → Fin 2) :
    hammingDist w (doubleStarColoring s) + hammingDist w (doubleStarColoringFlip s) =
      6 * s + 2 := by
  have h1 : hammingDist w (doubleStarColoring s) =
      #(univ.filter fun x ↦ w x ≠ doubleStarSide x) := rfl
  have h2 : hammingDist w (doubleStarColoringFlip s) =
      #(univ.filter fun x ↦ w x ≠ doubleStarSide x + 1) := rfl
  rw [h1, h2]
  have hnot : (univ.filter fun x ↦ w x ≠ doubleStarSide x + 1) =
      (univ.filter fun x ↦ ¬ (w x ≠ doubleStarSide x)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    generalize hwx : w x = cw
    generalize hsx : doubleStarSide x = cs
    fin_cases cw <;> fin_cases cs <;> simp
  have hadd := card_filter_add_card_filter_not
    (s := (univ : Finset ((Unit ⊕ Fin (3 * s)) ⊕ (Unit ⊕ Fin (3 * s)))))
    (P := fun x ↦ w x ≠ doubleStarSide x)
  rw [hnot, hadd, card_univ]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

private lemma hammingDist_doubleStarColoring_even (s : ℕ)
    {w : (Unit ⊕ Fin (3 * s)) ⊕ (Unit ⊕ Fin (3 * s)) → Fin 2}
    (hw : profile w = ![3 * s + 1, 3 * s + 1]) :
    Even (hammingDist w (doubleStarColoring s)) := by
  let a0 := #(univ.filter fun x ↦ doubleStarSide x = 0 ∧ w x = 0)
  let a1 := #(univ.filter fun x ↦ doubleStarSide x = 0 ∧ w x = 1)
  let b0 := #(univ.filter fun x ↦ doubleStarSide x = 1 ∧ w x = 0)
  have hside0 : a0 + a1 = 3 * s + 1 := by
    have h := card_filter_add_card_filter_not
      (s := univ.filter fun x ↦ doubleStarSide x = (0 : Fin 2)) (P := fun x ↦ w x = 0)
    have h0 : #(univ.filter fun x ↦ doubleStarSide x = (0 : Fin 2)) = 3 * s + 1 :=
      card_doubleStarSide_eq s 0
    have hsplit1 : (univ.filter fun x ↦ doubleStarSide x = (0 : Fin 2) ∧ w x = 0) =
        (univ.filter fun x ↦ doubleStarSide x = (0 : Fin 2)).filter fun x ↦ w x = 0 := by
      ext x; simp [and_comm]
    have hsplit2 : (univ.filter fun x ↦ doubleStarSide x = (0 : Fin 2) ∧ w x = 1) =
        (univ.filter fun x ↦ doubleStarSide x = (0 : Fin 2)).filter fun x ↦ ¬ w x = 0 := by
      ext x
      simp only [mem_filter, mem_univ, true_and]
      generalize hwx : w x = cw
      fin_cases cw <;> simp
    rw [← hsplit1, ← hsplit2] at h
    omega
  have hw0 : a0 + b0 = 3 * s + 1 := by
    have h := card_filter_add_card_filter_not
      (s := univ.filter fun x ↦ w x = (0 : Fin 2)) (P := fun x ↦ doubleStarSide x = 0)
    have h0 : #(univ.filter fun x ↦ w x = (0 : Fin 2)) = 3 * s + 1 := by
      have hp := congrFun hw 0
      simpa [profile_def] using hp
    have hsplit1 : (univ.filter fun x ↦ doubleStarSide x = (0 : Fin 2) ∧ w x = 0) =
        (univ.filter fun x ↦ w x = (0 : Fin 2)).filter fun x ↦ doubleStarSide x = 0 := by
      ext x; simp [and_comm]
    have hsplit2 : (univ.filter fun x ↦ doubleStarSide x = (1 : Fin 2) ∧ w x = 0) =
        (univ.filter fun x ↦ w x = (0 : Fin 2)).filter fun x ↦ ¬ doubleStarSide x = 0 := by
      ext x
      simp only [mem_filter, mem_univ, true_and]
      generalize hsx : doubleStarSide x = cs
      fin_cases cs <;> simp
    rw [← hsplit1, ← hsplit2] at h
    omega
  have hdist : hammingDist w (doubleStarColoring s) = a1 + b0 := by
    change #(univ.filter fun x ↦ w x ≠ doubleStarSide x) = a1 + b0
    have hunion : (univ.filter fun x ↦ w x ≠ doubleStarSide x) =
        (univ.filter fun x ↦ doubleStarSide x = 0 ∧ w x = 1) ∪
        (univ.filter fun x ↦ doubleStarSide x = 1 ∧ w x = 0) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_union]
      generalize hwx : w x = cw
      generalize hsx : doubleStarSide x = cs
      fin_cases cw <;> fin_cases cs <;> simp
    rw [hunion, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    omega
  refine ⟨b0, ?_⟩
  omega

/-- Balanced witness word on `doubleStar s` achieving the maximum repair distance
$2\lfloor(3s+1)/2\rfloor$. -/
def doubleStarWorstWord (s : ℕ) :
    (Unit ⊕ Fin (3 * s)) ⊕ (Unit ⊕ Fin (3 * s)) → Fin 2
  | .inl (.inl ()) => if 0 < 3 * s + 1 - (3 * s + 1) / 2 then 0 else 1
  | .inr (.inr j) => if j.1 + 1 < 3 * s + 1 - (3 * s + 1) / 2 then 0 else 1
  | .inr (.inl ()) => if 0 < (3 * s + 1) / 2 then 0 else 1
  | .inl (.inr i) => if i.1 + 1 < (3 * s + 1) / 2 then 0 else 1

private lemma profile_doubleStarWorstWord (s : ℕ) :
    profile (doubleStarWorstWord s) = ![3 * s + 1, 3 * s + 1] := by
  classical
  let m := (3 * s + 1) / 2
  have hm_le : m ≤ 3 * s + 1 := Nat.div_le_self _ _
  have h0 : #(univ.filter fun x ↦ doubleStarWorstWord s x = (0 : Fin 2)) = 3 * s + 1 := by
    rw [card_filter_sum, card_filter_sum, card_filter_sum, card_filter_unit, card_filter_unit]
    have hL : #(univ.filter fun i : Fin (3 * s) ↦
        doubleStarWorstWord s (Sum.inl (Sum.inr i)) = 0) =
        #(univ.filter fun i : Fin (3 * s) ↦ i.1 < m - 1) := by
      congr 1; ext i
      simp only [mem_filter, mem_univ, true_and]
      dsimp only [doubleStarWorstWord]
      split_ifs <;> omega
    have hR : #(univ.filter fun j : Fin (3 * s) ↦
        doubleStarWorstWord s (Sum.inr (Sum.inr j)) = 0) =
        #(univ.filter fun j : Fin (3 * s) ↦ j.1 < 3 * s - m) := by
      congr 1; ext j
      simp only [mem_filter, mem_univ, true_and]
      dsimp only [doubleStarWorstWord]
      split_ifs <;> omega
    rw [hL, hR, card_filter_fin_lt, card_filter_fin_lt]
    dsimp only [doubleStarWorstWord]
    split_ifs <;> omega
  have hsum := sum_profile_eq_card (doubleStarWorstWord s)
  simp only [Fin.sum_univ_two, profile_def, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_fin] at hsum
  ext c
  fin_cases c
  · change #(univ.filter fun x ↦ doubleStarWorstWord s x = 0) = 3 * s + 1
    exact h0
  · change #(univ.filter fun x ↦ doubleStarWorstWord s x = 1) = 3 * s + 1
    omega

private lemma hammingDist_doubleStarWorstWord (s : ℕ) :
    hammingDist (doubleStarWorstWord s) (doubleStarColoring s) = 2 * ((3 * s + 1) / 2) := by
  classical
  let m := (3 * s + 1) / 2
  have hhd : hammingDist (doubleStarWorstWord s) (doubleStarColoring s) =
      #(univ.filter fun x ↦ doubleStarWorstWord s x ≠ doubleStarSide x) := by
    change #(univ.filter _) = #(univ.filter _)
    congr 1
  rw [hhd, card_filter_sum, card_filter_sum, card_filter_sum, card_filter_unit, card_filter_unit]
  have hL : #(univ.filter fun i : Fin (3 * s) ↦
      doubleStarWorstWord s (Sum.inl (Sum.inr i)) ≠ doubleStarSide (Sum.inl (Sum.inr i))) =
      #(univ.filter fun i : Fin (3 * s) ↦ i.1 < m - 1) := by
    congr 1; ext i
    simp only [mem_filter, mem_univ, true_and]
    dsimp only [doubleStarWorstWord, doubleStarSide]
    split_ifs <;> omega
  have hR : #(univ.filter fun j : Fin (3 * s) ↦
      doubleStarWorstWord s (Sum.inr (Sum.inr j)) ≠ doubleStarSide (Sum.inr (Sum.inr j))) =
      #(univ.filter fun j : Fin (3 * s) ↦ ¬ j.1 < 3 * s - m) := by
    congr 1; ext j
    simp only [mem_filter, mem_univ, true_and]
    dsimp only [doubleStarWorstWord, doubleStarSide]
    split_ifs <;> omega
  have hR_card : #(univ.filter fun j : Fin (3 * s) ↦ ¬ j.1 < 3 * s - m) =
      3 * s - (3 * s - m) := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (3 * s))))
      (P := fun j : Fin (3 * s) ↦ j.1 < 3 * s - m)
    rw [card_filter_fin_lt] at h
    simp only [card_univ, Fintype.card_fin] at h
    omega
  rw [hL, hR, card_filter_fin_lt, hR_card]
  dsimp only [doubleStarWorstWord, doubleStarSide]
  split_ifs <;> omega

/-- Exact weak villainy of the balanced double star $T_s$:
$B_{\mathrm w}(T_s) = 2\lfloor(3s+1)/2\rfloor$. -/
theorem weakVillainy_doubleStar (s : ℕ) :
    weakVillainy (doubleStar s) = 2 * ((3 * s + 1) / 2) := by
  have hchr : (doubleStar s).chromaticNumber.toNat = 2 := by
    rw [chromaticNumber_doubleStar]
    rfl
  rw [weakVillainy_eq_sup_of_chromaticNumber_toNat _ hchr]
  apply le_antisymm
  · refine Finset.sup_le fun p hp ↦ ?_
    obtain ⟨y, hy⟩ := (mem_feasibleProfilesOf_iff _ 2 p).mp hp
    have hp_eq : p = ![3 * s + 1, 3 * s + 1] := by
      rcases doubleStar_coloring_dichotomy s y with rfl | rfl
      · exact hy.symm.trans (profile_doubleStarColoring s)
      · exact hy.symm.trans (profile_doubleStarColoringFlip s)
    subst hp_eq
    refine Finset.sup_le fun w hw ↦ ?_
    have hw_prof : profile w = ![3 * s + 1, 3 * s + 1] := (mem_wordClass_iff _ _ _ w).mp hw
    have hsum := hammingDist_doubleStar_add s w
    obtain ⟨k, hk⟩ := hammingDist_doubleStarColoring_even s hw_prof
    have hd0 : hammingDist w (doubleStarColoring s) = 2 * k := by omega
    have hd1 : hammingDist w (doubleStarColoringFlip s) = 6 * s + 2 - 2 * k := by omega
    by_cases hle : k ≤ (3 * s + 1) / 2
    · exact (minProperDist_le w (doubleStarColoring s)).trans (by omega)
    · exact (minProperDist_le w (doubleStarColoringFlip s)).trans (by omega)
  · have hp_mem : ![3 * s + 1, 3 * s + 1] ∈ feasibleProfilesOf (doubleStar s) 2 :=
      (mem_feasibleProfilesOf_iff _ 2 _).mpr ⟨doubleStarColoring s, profile_doubleStarColoring s⟩
    have hw_mem : doubleStarWorstWord s ∈ wordClass (doubleStar s) 2 ![3 * s + 1, 3 * s + 1] :=
      (mem_wordClass_iff _ _ _ _).mpr (profile_doubleStarWorstWord s)
    refine le_trans ?_
      (le_trans (Finset.le_sup hw_mem)
        (Finset.le_sup (f := paletteRadius (doubleStar s) 2) hp_mem))
    have hc : (doubleStar s).Colorable 2 := ⟨doubleStarColoring s⟩
    obtain ⟨y, hy⟩ := exists_coloring_hammingDist_eq_minProperDist hc (doubleStarWorstWord s)
    rw [← hy]
    rcases doubleStar_coloring_dichotomy s y with rfl | rfl
    · exact (hammingDist_doubleStarWorstWord s).ge
    · have hsum := hammingDist_doubleStar_add s (doubleStarWorstWord s)
      have hd0 := hammingDist_doubleStarWorstWord s
      omega

private def doubleStarPairColoring (s : ℕ)
    (w : (Unit ⊕ Fin (3 * s)) ⊕ (Unit ⊕ Fin (3 * s)) → Fin 3)
    (i j : Fin 3) (hij : i ≠ j) : (doubleStar s).Coloring (Fin 3) :=
  Coloring.mk (fun x ↦ match x with
    | .inl (.inl ()) => i
    | .inl (.inr r) => if w (.inl (.inr r)) = i then j else w (.inl (.inr r))
    | .inr (.inl ()) => j
    | .inr (.inr r) => if w (.inr (.inr r)) = j then i else w (.inr (.inr r))) fun {x y} hadj ↦ by
    rcases x with ((⟨⟩ | r) | (⟨⟩ | r)) <;> rcases y with ((⟨⟩ | r') | (⟨⟩ | r')) <;>
      simp only [doubleStar, doubleStarAdj] at hadj
    all_goals dsimp only; try split_ifs with h
    all_goals first | exact hij | exact hij.symm | exact h | exact Ne.symm h

private lemma minProperDist_doubleStar_fin3_le (s : ℕ)
    (w : (Unit ⊕ Fin (3 * s)) ⊕ (Unit ⊕ Fin (3 * s)) → Fin 3) :
    minProperDist (doubleStar s) 3 w ≤ 2 * s + 1 := by
  let cost : Fin 3 → Fin 3 → ℕ := fun i j ↦
    #(univ.filter fun r : Fin (3 * s) ↦ w (.inl (.inr r)) = i) +
    #(univ.filter fun r : Fin (3 * s) ↦ w (.inr (.inr r)) = j) +
    (if ¬ w (.inl (.inl ())) = i then 1 else 0) +
    (if ¬ w (.inr (.inl ())) = j then 1 else 0)
  have hcost_eq : ∀ (i j : Fin 3) (hij : i ≠ j),
      hammingDist w (doubleStarPairColoring s w i j hij) = cost i j := by
    intro i j hij
    change #(univ.filter fun x ↦ w x ≠ doubleStarPairColoring s w i j hij x) = cost i j
    rw [card_filter_sum, card_filter_sum, card_filter_sum, card_filter_unit, card_filter_unit]
    have hL : #(univ.filter fun r : Fin (3 * s) ↦
        w (.inl (.inr r)) ≠ doubleStarPairColoring s w i j hij (.inl (.inr r))) =
        #(univ.filter fun r : Fin (3 * s) ↦ w (.inl (.inr r)) = i) := by
      congr 1; ext r
      simp only [mem_filter, mem_univ, true_and]
      change (w (.inl (.inr r)) ≠ if w (.inl (.inr r)) = i then j else w (.inl (.inr r))) ↔
        w (.inl (.inr r)) = i
      split_ifs with h
      · simp [h, hij]
      · simp [h]
    have hR : #(univ.filter fun r : Fin (3 * s) ↦
        w (.inr (.inr r)) ≠ doubleStarPairColoring s w i j hij (.inr (.inr r))) =
        #(univ.filter fun r : Fin (3 * s) ↦ w (.inr (.inr r)) = j) := by
      congr 1; ext r
      simp only [mem_filter, mem_univ, true_and]
      change (w (.inr (.inr r)) ≠ if w (.inr (.inr r)) = j then i else w (.inr (.inr r))) ↔
        w (.inr (.inr r)) = j
      split_ifs with h
      · simp [h, hij.symm]
      · simp [h]
    rw [hL, hR]
    change (if w (.inl (.inl ())) ≠ i then 1 else 0) +
      #(univ.filter fun r : Fin (3 * s) ↦ w (.inl (.inr r)) = i) +
      ((if w (.inr (.inl ())) ≠ j then 1 else 0) +
        #(univ.filter fun r : Fin (3 * s) ↦ w (.inr (.inr r)) = j)) = cost i j
    dsimp [cost]
    omega
  have hsum_Nu :
      ∑ i : Fin 3, #(univ.filter fun r : Fin (3 * s) ↦ w (.inl (.inr r)) = i) = 3 * s := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin (3 * s))))
      (t := (univ : Finset (Fin 3))) (f := fun r ↦ w (.inl (.inr r)))
      (fun _ _ ↦ mem_univ _)
    simpa using h.symm
  have hsum_Nv :
      ∑ j : Fin 3, #(univ.filter fun r : Fin (3 * s) ↦ w (.inr (.inr r)) = j) = 3 * s := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin (3 * s))))
      (t := (univ : Finset (Fin 3))) (f := fun r ↦ w (.inr (.inr r)))
      (fun _ _ ↦ mem_univ _)
    simpa using h.symm
  have hsum_u : ∑ i : Fin 3, (if ¬ w (.inl (.inl ())) = i then (1 : ℕ) else 0) = 2 := by
    generalize hwu : w (.inl (.inl ())) = cu
    fin_cases cu <;> simp [Fin.sum_univ_three]
  have hsum_v : ∑ j : Fin 3, (if ¬ w (.inr (.inl ())) = j then (1 : ℕ) else 0) = 2 := by
    generalize hwv : w (.inr (.inl ())) = cv
    fin_cases cv <;> simp [Fin.sum_univ_three]
  have htot :
      cost 0 1 + cost 0 2 + cost 1 0 + cost 1 2 + cost 2 0 + cost 2 1 = 12 * s + 8 := by
    simp only [Fin.sum_univ_three] at hsum_Nu hsum_Nv hsum_u hsum_v
    dsimp [cost]
    omega
  have h01 : minProperDist (doubleStar s) 3 w ≤ cost 0 1 :=
    (minProperDist_le w (doubleStarPairColoring s w 0 1 (by decide))).trans_eq (hcost_eq 0 1 _)
  have h02 : minProperDist (doubleStar s) 3 w ≤ cost 0 2 :=
    (minProperDist_le w (doubleStarPairColoring s w 0 2 (by decide))).trans_eq (hcost_eq 0 2 _)
  have h10 : minProperDist (doubleStar s) 3 w ≤ cost 1 0 :=
    (minProperDist_le w (doubleStarPairColoring s w 1 0 (by decide))).trans_eq (hcost_eq 1 0 _)
  have h12 : minProperDist (doubleStar s) 3 w ≤ cost 1 2 :=
    (minProperDist_le w (doubleStarPairColoring s w 1 2 (by decide))).trans_eq (hcost_eq 1 2 _)
  have h20 : minProperDist (doubleStar s) 3 w ≤ cost 2 0 :=
    (minProperDist_le w (doubleStarPairColoring s w 2 0 (by decide))).trans_eq (hcost_eq 2 0 _)
  have h21 : minProperDist (doubleStar s) 3 w ≤ cost 2 1 :=
    (minProperDist_le w (doubleStarPairColoring s w 2 1 (by decide))).trans_eq (hcost_eq 2 1 _)
  omega

private lemma minProperDist_completeGraph_fin3_le (w : Fin 3 → Fin 3) :
    minProperDist (completeGraph (Fin 3)) 3 w ≤ 2 := by
  let y0 : (completeGraph (Fin 3)).Coloring (Fin 3) :=
    Coloring.mk (fun x ↦ x) fun huv ↦ huv
  let y1 : (completeGraph (Fin 3)).Coloring (Fin 3) :=
    Coloring.mk (fun x ↦ x + 1) fun huv h ↦ huv (add_right_cancel h)
  let y2 : (completeGraph (Fin 3)).Coloring (Fin 3) :=
    Coloring.mk (fun x ↦ x + 2) fun huv h ↦ huv (add_right_cancel h)
  have hsum : hammingDist w y0 + hammingDist w y1 + hammingDist w y2 = 6 := by
    change #(univ.filter fun x : Fin 3 ↦ w x ≠ x) +
      #(univ.filter fun x : Fin 3 ↦ w x ≠ x + 1) +
      #(univ.filter fun x : Fin 3 ↦ w x ≠ x + 2) = 6
    simp only [Finset.card_filter, Fin.sum_univ_three]
    generalize hw0 : w 0 = c0
    generalize hw1 : w 1 = c1
    generalize hw2 : w 2 = c2
    fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> simp
  have h0 : minProperDist (completeGraph (Fin 3)) 3 w ≤ hammingDist w y0 := minProperDist_le w y0
  have h1 : minProperDist (completeGraph (Fin 3)) 3 w ≤ hammingDist w y1 := minProperDist_le w y1
  have h2 : minProperDist (completeGraph (Fin 3)) 3 w ≤ hammingDist w y2 := minProperDist_le w y2
  omega

/-- Upper bound on the weak villainy of $T_s \sqcup K_3$:
$B_{\mathrm w}(T_s \sqcup K_3) \le 2s + 3$. -/
theorem weakVillainy_doubleStar_sum_completeGraph_fin3_le (s : ℕ) :
    weakVillainy (doubleStar s ⊕g completeGraph (Fin 3)) ≤ 2 * s + 3 := by
  have hchr : (doubleStar s ⊕g completeGraph (Fin 3)).chromaticNumber.toNat = 3 := by
    rw [chromaticNumber_sum, chromaticNumber_doubleStar]
    simp only [completeGraph_eq_top, chromaticNumber_top, Fintype.card_fin, Nat.cast_ofNat,
      ENat.toNat_eq_iff_eq_natCast, sup_eq_right]
    decide
  rw [weakVillainy_eq_sup_of_chromaticNumber_toNat _ hchr]
  refine Finset.sup_le fun p _ ↦ Finset.sup_le fun w _ ↦ ?_
  obtain ⟨yT, hyT⟩ := exists_coloring_hammingDist_eq_minProperDist
    (⟨Coloring.mk (fun x ↦ ⟨(doubleStarSide x).1,
        Nat.lt_of_lt_of_le (Fin.isLt (doubleStarSide x)) (by decide)⟩)
      fun {x y} hadj ↦ by
        have h := (doubleStarColoring s).valid hadj
        intro heq
        exact h (Fin.ext (Fin.mk.inj heq))⟩ : (doubleStar s).Colorable 3) (w ∘ Sum.inl)
  obtain ⟨yK, hyK⟩ := exists_coloring_hammingDist_eq_minProperDist
    (⟨Coloring.mk id fun huv ↦ huv⟩ : (completeGraph (Fin 3)).Colorable 3) (w ∘ Sum.inr)
  calc minProperDist (doubleStar s ⊕g completeGraph (Fin 3)) 3 w
      ≤ hammingDist w (Coloring.sum yT yK) := minProperDist_le w (Coloring.sum yT yK)
    _ = hammingDist (w ∘ Sum.inl) yT + hammingDist (w ∘ Sum.inr) yK := hammingDist_sum_apply w _
    _ = minProperDist (doubleStar s) 3 (w ∘ Sum.inl) +
          minProperDist (completeGraph (Fin 3)) 3 (w ∘ Sum.inr) := by rw [hyT, hyK]
    _ ≤ (2 * s + 1) + 2 :=
          Nat.add_le_add (minProperDist_doubleStar_fin3_le s (w ∘ Sum.inl))
            (minProperDist_completeGraph_fin3_le (w ∘ Sum.inr))
    _ = 2 * s + 3 := by omega

/-- **Theorem 3.1**: weak chromatic villainy can fail
superadditivity by an arbitrarily large gap even when one summand is $K_3$ and the other is
connected. -/
theorem exists_weakVillainy_sum_completeGraph_fin3_lt (C : ℝ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧
      (weakVillainy (G ⊕g completeGraph (Fin 3)) : ℝ) <
        (weakVillainy G : ℝ) + (weakVillainy (completeGraph (Fin 3)) : ℝ) - C := by
  let s : ℕ := Nat.ceil C + 4
  refine ⟨(Unit ⊕ Fin (3 * s)) ⊕ (Unit ⊕ Fin (3 * s)), inferInstance, doubleStar s,
    doubleStar_connected s, ?_⟩
  have hTs : 3 * s ≤ weakVillainy (doubleStar s) := by
    rw [weakVillainy_doubleStar]
    omega
  have hK3 : weakVillainy (completeGraph (Fin 3)) = 0 := weakVillainy_completeGraph_fin3
  have hsum : weakVillainy (doubleStar s ⊕g completeGraph (Fin 3)) ≤ 2 * s + 3 :=
    weakVillainy_doubleStar_sum_completeGraph_fin3_le s
  have hC : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
  have hTs_real : ((3 * s : ℕ) : ℝ) ≤ (weakVillainy (doubleStar s) : ℝ) := Nat.cast_le.mpr hTs
  have hsum_real :
      (weakVillainy (doubleStar s ⊕g completeGraph (Fin 3)) : ℝ) ≤ ((2 * s + 3 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hsum
  have hs_real : (s : ℝ) = (Nat.ceil C : ℝ) + 4 := by
    simp [s]
  push_cast at hTs_real hsum_real
  rw [hK3]
  simp only [Nat.cast_zero, add_zero]
  linarith

end DoubleStar

/-! ### General disjoint color-$X$ class agreement lemma -/

section DisjointFiberAgreement

/-- **Disjoint color-$X$ class agreement lemma (`\eqref{union:disjoint-class-bound}`)**: if two
proper $k$-colorings `y₁, y₂` of profile `p` have disjoint color-`X` fibers, then every word `w`
of profile `p` agrees with at least one of `y₁, y₂` on at least
`⌈(3 * p X - Fintype.card V) / 2⌉` vertices. -/
theorem max_card_sub_hammingDist_ge_of_disjoint_fiber {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {p : Fin k → ℕ} {X : Fin k}
    {y₁ y₂ : G.Coloring (Fin k)} (hy₁ : y₁ ∈ properClassOf G k p)
    (hy₂ : y₂ ∈ properClassOf G k p) (hdisj : ∀ v : V, ¬ (y₁ v = X ∧ y₂ v = X))
    {w : V → Fin k} (hw : w ∈ wordClass G k p) :
    (3 * p X - Fintype.card V + 1) / 2 ≤
      max (Fintype.card V - hammingDist w y₁) (Fintype.card V - hammingDist w y₂) := by
  classical
  let Sw : Finset V := univ.filter fun v ↦ w v = X
  let S1 : Finset V := univ.filter fun v ↦ y₁ v = X
  let S2 : Finset V := univ.filter fun v ↦ y₂ v = X
  have hSw : #Sw = p X := by
    simpa [Sw, profile_def] using congrFun ((mem_wordClass_iff G k p w).mp hw) X
  have hS1 : #S1 = p X := by
    simpa [S1, profile_def] using congrFun ((mem_properClassOf_iff G k p y₁).mp hy₁) X
  have hS2 : #S2 = p X := by
    simpa [S2, profile_def] using congrFun ((mem_properClassOf_iff G k p y₂).mp hy₂) X
  have hS12_disj : Disjoint S1 S2 := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h2
    exact hdisj v ⟨h1, h2⟩
  have hS12 : #(S1 ∪ S2) = 2 * p X := by
    rw [Finset.card_union_of_disjoint hS12_disj, hS1, hS2]
    omega
  have hunion_le : #(Sw ∪ (S1 ∪ S2)) ≤ Fintype.card V :=
    (Finset.card_le_univ _).trans_eq rfl
  have hinter_eq : Sw ∩ (S1 ∪ S2) = (Sw ∩ S1) ∪ (Sw ∩ S2) := Finset.inter_union_distrib_left _ _ _
  have hinter_disj : Disjoint (Sw ∩ S1) (Sw ∩ S2) :=
    hS12_disj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hinter_card : #(Sw ∩ (S1 ∪ S2)) = #(Sw ∩ S1) + #(Sw ∩ S2) := by
    rw [hinter_eq, Finset.card_union_of_disjoint hinter_disj]
  have hpie := Finset.card_union_add_card_inter Sw (S1 ∪ S2)
  rw [hSw, hS12, hinter_card] at hpie
  have hagree1 : #(Sw ∩ S1) ≤ Fintype.card V - hammingDist w y₁ := by
    have hsub : Sw ∩ S1 ⊆ univ.filter fun v ↦ w v = y₁ v := by
      intro v hv
      simp only [Sw, S1, mem_inter, mem_filter, mem_univ, true_and] at hv ⊢
      exact hv.1.trans hv.2.symm
    have hcompl : #(univ.filter fun v ↦ w v = y₁ v) = Fintype.card V - hammingDist w y₁ := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset V)) (P := fun v ↦ w v = y₁ v)
      change #(univ.filter fun v ↦ w v = y₁ v) + hammingDist w y₁ = Fintype.card V at h
      omega
    exact (Finset.card_le_card hsub).trans_eq hcompl
  have hagree2 : #(Sw ∩ S2) ≤ Fintype.card V - hammingDist w y₂ := by
    have hsub : Sw ∩ S2 ⊆ univ.filter fun v ↦ w v = y₂ v := by
      intro v hv
      simp only [Sw, S2, mem_inter, mem_filter, mem_univ, true_and] at hv ⊢
      exact hv.1.trans hv.2.symm
    have hcompl : #(univ.filter fun v ↦ w v = y₂ v) = Fintype.card V - hammingDist w y₂ := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset V)) (P := fun v ↦ w v = y₂ v)
      change #(univ.filter fun v ↦ w v = y₂ v) + hammingDist w y₂ = Fintype.card V at h
      omega
    exact (Finset.card_le_card hsub).trans_eq hcompl
  omega

/-- Hamming-distance form of the disjoint color-$X$ class agreement lemma:
`min (hammingDist w y₁) (hammingDist w y₂) ≤ Fintype.card V - (3 * p X - Fintype.card V + 1) / 2`.
-/
theorem min_hammingDist_le_of_disjoint_fiber {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {p : Fin k → ℕ} {X : Fin k}
    {y₁ y₂ : G.Coloring (Fin k)} (hy₁ : y₁ ∈ properClassOf G k p)
    (hy₂ : y₂ ∈ properClassOf G k p) (hdisj : ∀ v : V, ¬ (y₁ v = X ∧ y₂ v = X))
    {w : V → Fin k} (hw : w ∈ wordClass G k p) :
    min (hammingDist w y₁) (hammingDist w y₂) ≤
      Fintype.card V - (3 * p X - Fintype.card V + 1) / 2 := by
  have h := max_card_sub_hammingDist_ge_of_disjoint_fiber hy₁ hy₂ hdisj hw
  have hd1 : hammingDist w y₁ ≤ Fintype.card V := hammingDist_le_card_fintype
  have hd2 : hammingDist w y₂ ≤ Fintype.card V := hammingDist_le_card_fintype
  omega

private lemma repairRadiusOf_le_of_disjoint_fiber {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {p : Fin k → ℕ} {X : Fin k}
    {y₁ y₂ : G.Coloring (Fin k)} (hy₁ : y₁ ∈ properClassOf G k p)
    (hy₂ : y₂ ∈ properClassOf G k p) (hdisj : ∀ v : V, ¬ (y₁ v = X ∧ y₂ v = X)) :
    repairRadiusOf G k p ≤ Fintype.card V - (3 * p X - Fintype.card V + 1) / 2 := by
  refine Finset.sup_le fun w hw ↦ ?_
  have hmin := min_hammingDist_le_of_disjoint_fiber hy₁ hy₂ hdisj hw
  have h1 : minProperDistWithProfile G k p w ≤ hammingDist w y₁ :=
    minProperDistWithProfile_le w hy₁
  have h2 : minProperDistWithProfile G k p w ≤ hammingDist w y₂ :=
    minProperDistWithProfile_le w hy₂
  omega

end DisjointFiberAgreement

/-! ### The join graph $J_t$ and ordinary superadditivity counterexample -/

section JoinGraphJt

/-- Vertex type of $J_t = \overline{K_{5t}} \vee (K_{t,2t} \sqcup K_{t,3t})$, partitioned into
$S$, $L_1$, $R_1$, $L_2$, and $R_2$ of sizes $5t, t, 2t, t, 3t$. -/
abbrev JoinGraphJtVert (t : ℕ) :=
  Fin (5 * t) ⊕ ((Fin t ⊕ Fin (2 * t)) ⊕ (Fin t ⊕ Fin (3 * t)))

/-- The connected $3$-chromatic graph $J_t = \overline{K_{5t}} \vee (K_{t,2t} \sqcup K_{t,3t})$
of order $12t$. -/
def joinGraphJt (t : ℕ) : SimpleGraph (JoinGraphJtVert t) :=
  (⊥ : SimpleGraph (Fin (5 * t))).join
    (completeBipartiteGraph (Fin t) (Fin (2 * t)) ⊕g
      completeBipartiteGraph (Fin t) (Fin (3 * t)))

private lemma card_joinGraphJtVert (t : ℕ) : Fintype.card (JoinGraphJtVert t) = 12 * t := by
  simp only [JoinGraphJtVert, Fintype.card_sum, Fintype.card_fin]
  omega

/-- For every $t \ge 1$, the graph $J_t$ is connected. -/
theorem joinGraphJt_connected (t : ℕ) (ht : 1 ≤ t) : (joinGraphJt t).Connected := by
  let G0 : SimpleGraph (Fin (5 * t)) := ⊥
  let s0 : JoinGraphJtVert t := Sum.inl ⟨0, by omega⟩
  let w0 : (Fin t ⊕ Fin (2 * t)) ⊕ (Fin t ⊕ Fin (3 * t)) := Sum.inl (Sum.inl ⟨0, by omega⟩)
  have hs0 : ∀ x : JoinGraphJtVert t, (joinGraphJt t).Reachable s0 x := by
    intro x
    rcases x with s | w
    · exact (Adj.reachable (join_adj_inl_inr (G := G0) ⟨0, by omega⟩ w0)).trans
        (Adj.reachable (join_adj_inr_inl (G := G0) w0 s))
    · exact Adj.reachable (join_adj_inl_inr (G := G0) ⟨0, by omega⟩ w)
  exact {
    preconnected := fun x y ↦ (hs0 x).symm.trans (hs0 y)
    nonempty := ⟨s0⟩
  }

/-- Block assignment on `JoinGraphJtVert t` assigning `(cS, cL1, cR1, cL2, cR2)` to
`(S, L₁, R₁, L₂, R₂)`. -/
def jtBlockWord (t : ℕ) (cS cL1 cR1 cL2 cR2 : Fin 3) : JoinGraphJtVert t → Fin 3
  | .inl _ => cS
  | .inr (.inl (.inl _)) => cL1
  | .inr (.inl (.inr _)) => cR1
  | .inr (.inr (.inl _)) => cL2
  | .inr (.inr (.inr _)) => cR2

/-- Condition that block colors `(cS, cL1, cR1, cL2, cR2)` define a proper $3$-coloring of
$J_t$. -/
def ValidJtBlocks (cS cL1 cR1 cL2 cR2 : Fin 3) : Prop :=
  cS ≠ cL1 ∧ cS ≠ cR1 ∧ cL1 ≠ cR1 ∧ cS ≠ cL2 ∧ cS ≠ cR2 ∧ cL2 ≠ cR2

instance (cS cL1 cR1 cL2 cR2 : Fin 3) : Decidable (ValidJtBlocks cS cL1 cR1 cL2 cR2) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Proper $3$-coloring of `joinGraphJt t` determined by valid block colors
`(cS, cL1, cR1, cL2, cR2)`. -/
def jtBlockColoring (t : ℕ) (cS cL1 cR1 cL2 cR2 : Fin 3)
    (h : ValidJtBlocks cS cL1 cR1 cL2 cR2) :
    (joinGraphJt t).Coloring (Fin 3) :=
  Coloring.mk (jtBlockWord t cS cL1 cR1 cL2 cR2) fun {x y} hadj ↦ by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    rcases x with s | ((a | b) | (a | b)) <;> rcases y with s' | ((a' | b') | (a' | b')) <;>
      simp [joinGraphJt] at hadj
    all_goals dsimp only [jtBlockWord]
    all_goals
      first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
            | exact Ne.symm h1 | exact Ne.symm h2 | exact Ne.symm h3 | exact Ne.symm h4
            | exact Ne.symm h5 | exact Ne.symm h6

private lemma profile_jtBlockWord (t : ℕ) (cS cL1 cR1 cL2 cR2 : Fin 3) (c : Fin 3) :
    profile (jtBlockWord t cS cL1 cR1 cL2 cR2) c =
      (if cS = c then 5 * t else 0) + (if cL1 = c then t else 0) +
      (if cR1 = c then 2 * t else 0) + (if cL2 = c then t else 0) +
      (if cR2 = c then 3 * t else 0) := by
  simp only [profile_def]
  rw [card_filter_sum, card_filter_sum, card_filter_sum, card_filter_sum]
  dsimp only [jtBlockWord]
  by_cases hS : cS = c <;> by_cases hL1 : cL1 = c <;> by_cases hR1 : cR1 = c <;>
    by_cases hL2 : cL2 = c <;> by_cases hR2 : cR2 = c <;>
    simp [hS, hL1, hR1, hL2, hR2] <;> omega

/-- For every $t \ge 1$, the graph $J_t$ has chromatic number $3$. -/
theorem chromaticNumber_joinGraphJt (t : ℕ) (ht : 1 ≤ t) :
    (joinGraphJt t).chromaticNumber = 3 := by
  apply le_antisymm
  · let y0 := jtBlockColoring t 2 1 0 0 1 (by decide)
    exact y0.colorable.chromaticNumber_le.trans_eq (by simp)
  · let s0 : JoinGraphJtVert t := Sum.inl ⟨0, by omega⟩
    let l1 : JoinGraphJtVert t := Sum.inr (Sum.inl (Sum.inl ⟨0, by omega⟩))
    let r1 : JoinGraphJtVert t := Sum.inr (Sum.inl (Sum.inr ⟨0, by omega⟩))
    let f : completeGraph (Fin 3) →g joinGraphJt t :=
      ⟨![s0, l1, r1], fun {i j} hij ↦ by
        fin_cases i <;> fin_cases j <;>
          simp_all [joinGraphJt, SimpleGraph.join_adj, completeBipartiteGraph, s0, l1, r1]⟩
    calc (3 : ℕ∞) = (completeGraph (Fin 3)).chromaticNumber := by simp [chromaticNumber_top]
      _ ≤ (joinGraphJt t).chromaticNumber := chromaticNumber_le_of_hom f

private lemma fin3_eq_or_eq_of_ne {a b c x : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) : x = b ∨ x = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all

private lemma joinGraphJt_coloring_classification (t : ℕ) (ht : 1 ≤ t)
    (y : (joinGraphJt t).Coloring (Fin 3)) :
    ∃ (cS cL1 cR1 cL2 cR2 : Fin 3),
      cS ≠ cL1 ∧ cS ≠ cR1 ∧ cL1 ≠ cR1 ∧
      ((cL2 = cL1 ∧ cR2 = cR1) ∨ (cL2 = cR1 ∧ cR2 = cL1)) ∧
      (y : JoinGraphJtVert t → Fin 3) = jtBlockWord t cS cL1 cR1 cL2 cR2 := by
  let s0 : JoinGraphJtVert t := Sum.inl ⟨0, by omega⟩
  let l1 : JoinGraphJtVert t := Sum.inr (Sum.inl (Sum.inl ⟨0, by omega⟩))
  let r1 : JoinGraphJtVert t := Sum.inr (Sum.inl (Sum.inr ⟨0, by omega⟩))
  let l2 : JoinGraphJtVert t := Sum.inr (Sum.inr (Sum.inl ⟨0, by omega⟩))
  let r2 : JoinGraphJtVert t := Sum.inr (Sum.inr (Sum.inr ⟨0, by omega⟩))
  have hsl1 : y s0 ≠ y l1 := y.valid (join_adj_inl_inr _ _)
  have hsr1 : y s0 ≠ y r1 := y.valid (join_adj_inl_inr _ _)
  have hl1r1 : y l1 ≠ y r1 := y.valid (by simp [joinGraphJt, completeBipartiteGraph, l1, r1])
  have hsl2 : y s0 ≠ y l2 := y.valid (join_adj_inl_inr _ _)
  have hsr2 : y s0 ≠ y r2 := y.valid (join_adj_inl_inr _ _)
  have hl2r2 : y l2 ≠ y r2 := y.valid (by simp [joinGraphJt, completeBipartiteGraph, l2, r2])
  have hS_const : ∀ s : Fin (5 * t), y (Sum.inl s) = y s0 := by
    intro s
    have h1 : y (Sum.inl s) ≠ y l1 := y.valid (join_adj_inl_inr _ _)
    have h2 : y (Sum.inl s) ≠ y r1 := y.valid (join_adj_inl_inr _ _)
    rcases fin3_eq_or_eq_of_ne hl1r1 hsl1.symm hsr1.symm h1 with h | h
    · exact absurd h h2
    · exact h
  have hL1_const : ∀ a : Fin t, y (Sum.inr (Sum.inl (Sum.inl a))) = y l1 := by
    intro a
    have h1 : y (Sum.inr (Sum.inl (Sum.inl a))) ≠ y s0 := y.valid (join_adj_inr_inl _ _)
    have h2 : y (Sum.inr (Sum.inl (Sum.inl a))) ≠ y r1 :=
      y.valid (by simp [joinGraphJt, completeBipartiteGraph, r1])
    rcases fin3_eq_or_eq_of_ne hsl1 hsr1 hl1r1 h1 with h | h
    · exact h
    · exact absurd h h2
  have hR1_const : ∀ b : Fin (2 * t), y (Sum.inr (Sum.inl (Sum.inr b))) = y r1 := by
    intro b
    have h1 : y (Sum.inr (Sum.inl (Sum.inr b))) ≠ y s0 := y.valid (join_adj_inr_inl _ _)
    have h2 : y (Sum.inr (Sum.inl (Sum.inr b))) ≠ y l1 :=
      y.valid (by simp [joinGraphJt, completeBipartiteGraph, l1])
    rcases fin3_eq_or_eq_of_ne hsl1 hsr1 hl1r1 h1 with h | h
    · exact absurd h h2
    · exact h
  have hL2_const : ∀ a : Fin t, y (Sum.inr (Sum.inr (Sum.inl a))) = y l2 := by
    intro a
    have h1 : y (Sum.inr (Sum.inr (Sum.inl a))) ≠ y s0 := y.valid (join_adj_inr_inl _ _)
    have h2 : y (Sum.inr (Sum.inr (Sum.inl a))) ≠ y r2 :=
      y.valid (by simp [joinGraphJt, completeBipartiteGraph, r2])
    rcases fin3_eq_or_eq_of_ne hsl2 hsr2 hl2r2 h1 with h | h
    · exact h
    · exact absurd h h2
  have hR2_const : ∀ b : Fin (3 * t), y (Sum.inr (Sum.inr (Sum.inr b))) = y r2 := by
    intro b
    have h1 : y (Sum.inr (Sum.inr (Sum.inr b))) ≠ y s0 := y.valid (join_adj_inr_inl _ _)
    have h2 : y (Sum.inr (Sum.inr (Sum.inr b))) ≠ y l2 :=
      y.valid (by simp [joinGraphJt, completeBipartiteGraph, l2])
    rcases fin3_eq_or_eq_of_ne hsl2 hsr2 hl2r2 h1 with h | h
    · exact absurd h h2
    · exact h
  refine ⟨y s0, y l1, y r1, y l2, y r2, hsl1, hsr1, hl1r1, ?_, ?_⟩
  · rcases fin3_eq_or_eq_of_ne hsl1 hsr1 hl1r1 hsl2.symm with hl2 | hl2 <;>
      rcases fin3_eq_or_eq_of_ne hsl1 hsr1 hl1r1 hsr2.symm with hr2 | hr2
    · exact absurd (hl2.trans hr2.symm) hl2r2
    · exact Or.inl ⟨hl2, hr2⟩
    · exact Or.inr ⟨hl2, hr2⟩
    · exact absurd (hl2.trans hr2.symm) hl2r2
  · funext x
    rcases x with s | ((a | b) | (a | b))
    · exact hS_const s
    · exact hL1_const a
    · exact hR1_const b
    · exact hL2_const a
    · exact hR2_const b

private def jtCanonicalTarget (t : ℕ) : (joinGraphJt t).Coloring (Fin 3) :=
  jtBlockColoring t 2 1 0 0 1 (by decide)

private lemma profile_jtCanonicalTarget (t : ℕ) :
    profile (jtCanonicalTarget t) = ![3 * t, 4 * t, 5 * t] := by
  ext c
  have hdef : (jtCanonicalTarget t : JoinGraphJtVert t → Fin 3) =
      jtBlockWord t 2 1 0 0 1 := rfl
  rw [hdef]
  fin_cases c <;> simp [profile_jtBlockWord] <;> omega

private lemma jtCanonicalTarget_unique (t : ℕ) (ht : 1 ≤ t)
    (y : (joinGraphJt t).Coloring (Fin 3))
    (hy : profile y = ![3 * t, 4 * t, 5 * t]) :
    y = jtCanonicalTarget t := by
  obtain ⟨cS, cL1, cR1, cL2, cR2, h1, h2, h3, hcases, hword⟩ :=
    joinGraphJt_coloring_classification t ht y
  have h0 : profile y 0 = 3 * t := congrFun hy 0
  have h1p : profile y 1 = 4 * t := congrFun hy 1
  have h2p : profile y 2 = 5 * t := congrFun hy 2
  rw [hword, profile_jtBlockWord] at h0 h1p h2p
  apply RelHom.ext
  intro x
  have hvals : cS = 2 ∧ cL1 = 1 ∧ cR1 = 0 ∧ cL2 = 0 ∧ cR2 = 1 := by
    rcases hcases with ⟨hL2, hR2⟩ | ⟨hL2, hR2⟩
    · subst cL2 cR2; fin_cases cS <;> fin_cases cL1 <;> fin_cases cR1 <;> simp_all; omega
    · subst cL2 cR2; fin_cases cS <;> fin_cases cL1 <;> fin_cases cR1 <;> simp_all
  rcases hvals with ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact congrFun hword x

private def jtWorstSourceWord (t : ℕ) : JoinGraphJtVert t → Fin 3
  | .inl s => if s.1 < 3 * t then 0 else 1
  | .inr (.inl (.inl _)) => 2
  | .inr (.inl (.inr _)) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 2

private lemma profile_jtWorstSourceWord (t : ℕ) :
    profile (jtWorstSourceWord t) = ![3 * t, 4 * t, 5 * t] := by
  classical
  ext c
  fin_cases c
  · change #(univ.filter fun x ↦ jtWorstSourceWord t x = 0) = 3 * t
    rw [card_filter_sum, card_filter_sum, card_filter_sum, card_filter_sum]
    have hS : #(univ.filter fun s : Fin (5 * t) ↦ jtWorstSourceWord t (.inl s) = 0) =
        #(univ.filter fun s : Fin (5 * t) ↦ s.1 < 3 * t) := by
      congr 1; ext s
      simp only [mem_filter, mem_univ, true_and]
      dsimp only [jtWorstSourceWord]
      split_ifs <;> omega
    rw [hS, card_filter_fin_lt]
    dsimp only [jtWorstSourceWord]
    simp only [Fin.isValue, one_ne_zero, filter_false, card_empty, Fin.reduceEq, add_zero]
    omega
  · change #(univ.filter fun x ↦ jtWorstSourceWord t x = 1) = 4 * t
    rw [card_filter_sum, card_filter_sum, card_filter_sum, card_filter_sum]
    have hS : #(univ.filter fun s : Fin (5 * t) ↦ jtWorstSourceWord t (.inl s) = 1) = 2 * t := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (5 * t))))
        (P := fun s : Fin (5 * t) ↦ s.1 < 3 * t)
      rw [card_filter_fin_lt] at h
      simp only [card_univ, Fintype.card_fin] at h
      have heq : (univ.filter fun s : Fin (5 * t) ↦ jtWorstSourceWord t (.inl s) = 1) =
          univ.filter fun s : Fin (5 * t) ↦ ¬ s.1 < 3 * t := by
        congr 1; ext s
        dsimp only [jtWorstSourceWord]
        split_ifs <;> omega
      rw [heq]; omega
    rw [hS]
    dsimp only [jtWorstSourceWord]
    have h21 : ((2 : Fin 3) = (1 : Fin 3)) ↔ False := by decide
    simp only [h21, filter_false, card_empty, filter_true, card_univ, Fintype.card_fin,
      add_zero, zero_add]
    omega
  · change #(univ.filter fun x ↦ jtWorstSourceWord t x = 2) = 5 * t
    rw [card_filter_sum, card_filter_sum, card_filter_sum, card_filter_sum]
    have hS : #(univ.filter fun s : Fin (5 * t) ↦ jtWorstSourceWord t (.inl s) = 2) = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs
      dsimp only [jtWorstSourceWord] at hs
      split_ifs at hs <;> simp at hs
    rw [hS]
    dsimp only [jtWorstSourceWord]
    have h12 : ((1 : Fin 3) = (2 : Fin 3)) ↔ False := by decide
    simp only [filter_true, card_univ, Fintype.card_fin, h12, filter_false, card_empty,
      add_zero, zero_add]
    omega

private lemma hammingDist_jtWorstSourceWord (t : ℕ) :
    hammingDist (jtWorstSourceWord t) (jtCanonicalTarget t) = 12 * t := by
  change #(univ.filter fun x : JoinGraphJtVert t ↦
    jtWorstSourceWord t x ≠ jtCanonicalTarget t x) = 12 * t
  have huniv : (univ.filter fun x : JoinGraphJtVert t ↦
      jtWorstSourceWord t x ≠ jtCanonicalTarget t x) = univ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, iff_true]
    rcases x with s | ((a | b) | (a | b))
    · change (if s.1 < 3 * t then (0 : Fin 3) else 1) ≠ 2
      split_ifs <;> decide
    · exact (by decide : (2 : Fin 3) ≠ 1)
    · exact (by decide : (1 : Fin 3) ≠ 0)
    · exact (by decide : (2 : Fin 3) ≠ 0)
    · exact (by decide : (2 : Fin 3) ≠ 1)
  rw [huniv, card_univ, card_joinGraphJtVert]

/-- Exact chromatic villainy of $J_t$: $B(J_t) = 12t$ for every $t \ge 1$. -/
theorem villainy_joinGraphJt (t : ℕ) (ht : 1 ≤ t) : villainy (joinGraphJt t) = 12 * t := by
  apply le_antisymm
  · exact (villainy_le_card _).trans_eq (card_joinGraphJtVert t)
  · have : Nonempty (JoinGraphJtVert t) := ⟨Sum.inl ⟨0, by omega⟩⟩
    have hchr : (joinGraphJt t).chromaticNumber.toNat = 3 := by
      rw [chromaticNumber_joinGraphJt t ht]
      rfl
    rw [villainy_eq_sup_of_chromaticNumber_toNat _ hchr]
    let p : Fin 3 → ℕ := ![3 * t, 4 * t, 5 * t]
    have hp : p ∈ feasibleProfilesOf (joinGraphJt t) 3 :=
      (mem_feasibleProfilesOf_iff _ 3 p).mpr ⟨jtCanonicalTarget t, profile_jtCanonicalTarget t⟩
    have hw : jtWorstSourceWord t ∈ wordClass (joinGraphJt t) 3 p :=
      (mem_wordClass_iff _ 3 p _).mpr (profile_jtWorstSourceWord t)
    refine le_trans ?_
      (le_trans (Finset.le_sup hw)
        (Finset.le_sup (f := repairRadiusOf (joinGraphJt t) 3) hp))
    obtain ⟨y, hy_mem, hy_dist⟩ := exists_properClassOf_hammingDist_eq hp (jtWorstSourceWord t)
    rw [← hy_dist]
    have hy_eq : y = jtCanonicalTarget t :=
      jtCanonicalTarget_unique t ht y ((mem_properClassOf_iff _ 3 p y).mp hy_mem)
    rw [hy_eq]
    exact (hammingDist_jtWorstSourceWord t).ge
private def jtSumBlockColoring (t : ℕ)
    (aS aL1 aR1 aL2 aR2 bS bL1 bR1 bL2 bR2 : Fin 3)
    (ha : ValidJtBlocks aS aL1 aR1 aL2 aR2) (hb : ValidJtBlocks bS bL1 bR1 bL2 bR2) :
    (joinGraphJt t ⊕g joinGraphJt t).Coloring (Fin 3) :=
  Coloring.sum (jtBlockColoring t aS aL1 aR1 aL2 aR2 ha) (jtBlockColoring t bS bL1 bR1 bL2 bR2 hb)
private lemma profile_jtSumBlockColoring (t : ℕ)
    (aS aL1 aR1 aL2 aR2 bS bL1 bR1 bL2 bR2 : Fin 3)
    (ha : ValidJtBlocks aS aL1 aR1 aL2 aR2) (hb : ValidJtBlocks bS bL1 bR1 bL2 bR2) (c : Fin 3) :
    profile (jtSumBlockColoring t aS aL1 aR1 aL2 aR2 bS bL1 bR1 bL2 bR2 ha hb) c =
      profile (jtBlockWord t aS aL1 aR1 aL2 aR2) c +
      profile (jtBlockWord t bS bL1 bR1 bL2 bR2) c :=
  profile_sum_apply (jtSumBlockColoring t aS aL1 aR1 aL2 aR2 bS bL1 bR1 bL2 bR2 ha hb) c
private lemma fin3_ne_triple_cases (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨
    (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨
    (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) := by
  revert a b c; decide
private def jtBlockCount (cS cL1 cR1 cL2 cR2 c : Fin 3) : ℕ :=
  (if cS = c then 5 else 0) + (if cL1 = c then 1 else 0) +
    (if cR1 = c then 2 else 0) + (if cL2 = c then 1 else 0) + (if cR2 = c then 3 else 0)
private lemma profile_jtBlockWord_eq_mul (t : ℕ) (cS cL1 cR1 cL2 cR2 c : Fin 3) :
    profile (jtBlockWord t cS cL1 cR1 cL2 cR2) c = jtBlockCount cS cL1 cR1 cL2 cR2 c * t := by
  rw [profile_jtBlockWord]
  simp only [jtBlockCount, ite_mul, zero_mul, add_mul, one_mul]
private lemma jtBlockCount_cases (cS cL1 cR1 cL2 cR2 : Fin 3)
    (h1 : cS ≠ cL1) (h2 : cS ≠ cR1) (h3 : cL1 ≠ cR1)
    (hcases : (cL2 = cL1 ∧ cR2 = cR1) ∨ (cL2 = cR1 ∧ cR2 = cL1)) :
    let f := jtBlockCount cS cL1 cR1 cL2 cR2
    (f 0 = 2 ∧ f 1 = 5 ∧ f 2 = 5) ∨ (f 0 = 5 ∧ f 1 = 2 ∧ f 2 = 5) ∨
    (f 0 = 5 ∧ f 1 = 5 ∧ f 2 = 2) ∨ (f 0 = 3 ∧ f 1 = 4 ∧ f 2 = 5) ∨
    (f 0 = 3 ∧ f 1 = 5 ∧ f 2 = 4) ∨ (f 0 = 4 ∧ f 1 = 3 ∧ f 2 = 5) ∨
    (f 0 = 4 ∧ f 1 = 5 ∧ f 2 = 3) ∨ (f 0 = 5 ∧ f 1 = 3 ∧ f 2 = 4) ∨
    (f 0 = 5 ∧ f 1 = 4 ∧ f 2 = 3) := by
  rcases fin3_ne_triple_cases cS cL1 cR1 h1 h2 h3 with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
private lemma jtBlock_single_profile (t : ℕ) {cS cL1 cR1 cL2 cR2 : Fin 3}
    (h1 : cS ≠ cL1) (h2 : cS ≠ cR1) (h3 : cL1 ≠ cR1)
    (hcases : (cL2 = cL1 ∧ cR2 = cR1) ∨ (cL2 = cR1 ∧ cR2 = cL1)) :
    let f := profile (jtBlockWord t cS cL1 cR1 cL2 cR2)
    (f 0 = 2 * t ∧ f 1 = 5 * t ∧ f 2 = 5 * t) ∨ (f 0 = 5 * t ∧ f 1 = 2 * t ∧ f 2 = 5 * t) ∨
    (f 0 = 5 * t ∧ f 1 = 5 * t ∧ f 2 = 2 * t) ∨ (f 0 = 3 * t ∧ f 1 = 4 * t ∧ f 2 = 5 * t) ∨
    (f 0 = 3 * t ∧ f 1 = 5 * t ∧ f 2 = 4 * t) ∨ (f 0 = 4 * t ∧ f 1 = 3 * t ∧ f 2 = 5 * t) ∨
    (f 0 = 4 * t ∧ f 1 = 5 * t ∧ f 2 = 3 * t) ∨ (f 0 = 5 * t ∧ f 1 = 3 * t ∧ f 2 = 4 * t) ∨
    (f 0 = 5 * t ∧ f 1 = 4 * t ∧ f 2 = 3 * t) := by
  dsimp only
  rw [profile_jtBlockWord_eq_mul t cS cL1 cR1 cL2 cR2 0,
    profile_jtBlockWord_eq_mul t cS cL1 cR1 cL2 cR2 1,
    profile_jtBlockWord_eq_mul t cS cL1 cR1 cL2 cR2 2]
  have hone := jtBlockCount_cases cS cL1 cR1 cL2 cR2 h1 h2 h3 hcases
  dsimp only at hone
  rcases hone with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
    ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c] <;> omega

private lemma sorted_jt_sum_profile_cases (t : ℕ) (ht : 1 ≤ t)
    {q : Fin 3 → ℕ} (hq : q ∈ feasibleProfilesOf (joinGraphJt t ⊕g joinGraphJt t) 3)
    (h01 : q 0 ≤ q 1) (h12 : q 1 ≤ q 2) :
    (q 0 = 4 * t ∧ q 1 = 10 * t ∧ q 2 = 10 * t) ∨
    (q 0 = 5 * t ∧ q 1 = 9 * t ∧ q 2 = 10 * t) ∨
    (q 0 = 6 * t ∧ q 1 = 8 * t ∧ q 2 = 10 * t) ∨
    (q 0 = 6 * t ∧ q 1 = 9 * t ∧ q 2 = 9 * t) ∨
    (q 0 = 7 * t ∧ q 1 = 7 * t ∧ q 2 = 10 * t) ∨
    (q 0 = 7 * t ∧ q 1 = 8 * t ∧ q 2 = 9 * t) ∨
    (q 0 = 8 * t ∧ q 1 = 8 * t ∧ q 2 = 8 * t) := by
  obtain ⟨y, hy⟩ := (mem_feasibleProfilesOf_iff (joinGraphJt t ⊕g joinGraphJt t) 3 q).mp hq
  obtain ⟨aS, aL1, aR1, aL2, aR2, ha1, ha2, ha3, hacases, haword⟩ :=
    joinGraphJt_coloring_classification t ht y.sumLeft
  obtain ⟨bS, bL1, bR1, bL2, bR2, hb1, hb2, hb3, hbcases, hbword⟩ :=
    joinGraphJt_coloring_classification t ht y.sumRight
  have hq0 : q 0 = profile (jtBlockWord t aS aL1 aR1 aL2 aR2) 0 +
      profile (jtBlockWord t bS bL1 bR1 bL2 bR2) 0 := by
    have h := profile_sum_apply y 0
    change profile y 0 = profile y.sumLeft 0 + profile y.sumRight 0 at h
    rw [hy, haword, hbword] at h; exact h
  have hq1 : q 1 = profile (jtBlockWord t aS aL1 aR1 aL2 aR2) 1 +
      profile (jtBlockWord t bS bL1 bR1 bL2 bR2) 1 := by
    have h := profile_sum_apply y 1
    change profile y 1 = profile y.sumLeft 1 + profile y.sumRight 1 at h
    rw [hy, haword, hbword] at h; exact h
  have hq2 : q 2 = profile (jtBlockWord t aS aL1 aR1 aL2 aR2) 2 +
      profile (jtBlockWord t bS bL1 bR1 bL2 bR2) 2 := by
    have h := profile_sum_apply y 2
    change profile y 2 = profile y.sumLeft 2 + profile y.sumRight 2 at h
    rw [hy, haword, hbword] at h; exact h
  have ha := jtBlock_single_profile t ha1 ha2 ha3 hacases
  have hb := jtBlock_single_profile t hb1 hb2 hb3 hbcases
  rcases ha with ⟨ha0, ha1', ha2'⟩ | ⟨ha0, ha1', ha2'⟩ | ⟨ha0, ha1', ha2'⟩ |
    ⟨ha0, ha1', ha2'⟩ | ⟨ha0, ha1', ha2'⟩ | ⟨ha0, ha1', ha2'⟩ |
    ⟨ha0, ha1', ha2'⟩ | ⟨ha0, ha1', ha2'⟩ | ⟨ha0, ha1', ha2'⟩ <;>
  rcases hb with ⟨hb0, hb1', hb2'⟩ | ⟨hb0, hb1', hb2'⟩ | ⟨hb0, hb1', hb2'⟩ |
    ⟨hb0, hb1', hb2'⟩ | ⟨hb0, hb1', hb2'⟩ | ⟨hb0, hb1', hb2'⟩ |
    ⟨hb0, hb1', hb2'⟩ | ⟨hb0, hb1', hb2'⟩ | ⟨hb0, hb1', hb2'⟩ <;>
  omega

private noncomputable def fin3PermOf (a b c : Fin 3)
    (h01 : a ≠ b) (h02 : a ≠ c) (h12 : b ≠ c) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective ![a, b, c] (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h ↦ ?_, rfl⟩
    fin_cases i <;> fin_cases j <;> simp_all)

private lemma fin3PermOf_symm_apply (a b c : Fin 3)
    (h01 : a ≠ b) (h02 : a ≠ c) (h12 : b ≠ c) (i v : Fin 3) (hv : ![a, b, c] v = i) :
    (fin3PermOf a b c h01 h02 h12).symm i = v :=
  (fin3PermOf a b c h01 h02 h12).symm_apply_eq.mpr hv.symm

private lemma exists_sort_perm_fin3 (p : Fin 3 → ℕ) :
    ∃ π : Equiv.Perm (Fin 3), p (π.symm 0) ≤ p (π.symm 1) ∧ p (π.symm 1) ≤ p (π.symm 2) := by
  by_cases h01 : p 0 ≤ p 1
  · by_cases h12 : p 1 ≤ p 2
    · refine ⟨fin3PermOf 0 1 2 (by decide) (by decide) (by decide), ?_, ?_⟩
      · rw [fin3PermOf_symm_apply _ _ _ _ _ _ 0 0 rfl, fin3PermOf_symm_apply _ _ _ _ _ _ 1 1 rfl]
        exact h01
      · rw [fin3PermOf_symm_apply _ _ _ _ _ _ 1 1 rfl, fin3PermOf_symm_apply _ _ _ _ _ _ 2 2 rfl]
        exact h12
    · by_cases h02 : p 0 ≤ p 2
      · refine ⟨fin3PermOf 0 2 1 (by decide) (by decide) (by decide), ?_, ?_⟩
        · rw [fin3PermOf_symm_apply _ _ _ _ _ _ 0 0 rfl,
            fin3PermOf_symm_apply _ _ _ _ _ _ 1 2 rfl]
          exact h02
        · rw [fin3PermOf_symm_apply _ _ _ _ _ _ 1 2 rfl,
            fin3PermOf_symm_apply _ _ _ _ _ _ 2 1 rfl]
          omega
      · refine ⟨fin3PermOf 1 2 0 (by decide) (by decide) (by decide), ?_, ?_⟩
        · rw [fin3PermOf_symm_apply _ _ _ _ _ _ 0 2 rfl,
            fin3PermOf_symm_apply _ _ _ _ _ _ 1 0 rfl]
          omega
        · rw [fin3PermOf_symm_apply _ _ _ _ _ _ 1 0 rfl,
            fin3PermOf_symm_apply _ _ _ _ _ _ 2 1 rfl]
          omega
  · by_cases h02 : p 0 ≤ p 2
    · refine ⟨fin3PermOf 1 0 2 (by decide) (by decide) (by decide), ?_, ?_⟩
      · rw [fin3PermOf_symm_apply _ _ _ _ _ _ 0 1 rfl, fin3PermOf_symm_apply _ _ _ _ _ _ 1 0 rfl]
        omega
      · rw [fin3PermOf_symm_apply _ _ _ _ _ _ 1 0 rfl, fin3PermOf_symm_apply _ _ _ _ _ _ 2 2 rfl]
        exact h02
    · by_cases h12 : p 1 ≤ p 2
      · refine ⟨fin3PermOf 2 0 1 (by decide) (by decide) (by decide), ?_, ?_⟩
        · rw [fin3PermOf_symm_apply _ _ _ _ _ _ 0 1 rfl,
            fin3PermOf_symm_apply _ _ _ _ _ _ 1 2 rfl]
          omega
        · rw [fin3PermOf_symm_apply _ _ _ _ _ _ 1 2 rfl,
            fin3PermOf_symm_apply _ _ _ _ _ _ 2 0 rfl]
          omega
      · refine ⟨fin3PermOf 2 1 0 (by decide) (by decide) (by decide), ?_, ?_⟩
        · rw [fin3PermOf_symm_apply _ _ _ _ _ _ 0 2 rfl,
            fin3PermOf_symm_apply _ _ _ _ _ _ 1 1 rfl]
          omega
        · rw [fin3PermOf_symm_apply _ _ _ _ _ _ 1 1 rfl,
            fin3PermOf_symm_apply _ _ _ _ _ _ 2 0 rfl]
          omega

private lemma jt_disjoint_C_bound (t : ℕ) {q : Fin 3 → ℕ} (hq2 : 9 * t ≤ q 2)
    {z1 z2 : (joinGraphJt t ⊕g joinGraphJt t).Coloring (Fin 3)}
    (hz1 : z1 ∈ properClassOf (joinGraphJt t ⊕g joinGraphJt t) 3 q)
    (hz2 : z2 ∈ properClassOf (joinGraphJt t ⊕g joinGraphJt t) 3 q)
    (hdisj : ∀ v, ¬ (z1 v = 2 ∧ z2 v = 2)) :
    repairRadiusOf (joinGraphJt t ⊕g joinGraphJt t) 3 q ≤ 24 * t - (3 * t + 1) / 2 := by
  have hcard : Fintype.card (JoinGraphJtVert t ⊕ JoinGraphJtVert t) = 24 * t := by
    rw [Fintype.card_sum, card_joinGraphJtVert]
    omega
  have hbound := repairRadiusOf_le_of_disjoint_fiber (X := 2) hz1 hz2 hdisj
  omega

private lemma jt_sum_two_blocks_bound (t : ℕ) {q : Fin 3 → ℕ} (hq2 : 9 * t ≤ q 2)
    (aS aL1 aR1 aL2 aR2 bS bL1 bR1 bL2 bR2 : Fin 3)
    (ha : ValidJtBlocks aS aL1 aR1 aL2 aR2) (hb : ValidJtBlocks bS bL1 bR1 bL2 bR2)
    (cS cL1 cR1 cL2 cR2 dS dL1 dR1 dL2 dR2 : Fin 3)
    (hc : ValidJtBlocks cS cL1 cR1 cL2 cR2) (hd : ValidJtBlocks dS dL1 dR1 dL2 dR2)
    (hp1 : ∀ c : Fin 3,
      profile (jtBlockWord t aS aL1 aR1 aL2 aR2) c +
      profile (jtBlockWord t bS bL1 bR1 bL2 bR2) c = q c)
    (hp2 : ∀ c : Fin 3,
      profile (jtBlockWord t cS cL1 cR1 cL2 cR2) c +
      profile (jtBlockWord t dS dL1 dR1 dL2 dR2) c = q c)
    (hdisj : ¬ (aS = 2 ∧ cS = 2) ∧ ¬ (aL1 = 2 ∧ cL1 = 2) ∧ ¬ (aR1 = 2 ∧ cR1 = 2) ∧
      ¬ (aL2 = 2 ∧ cL2 = 2) ∧ ¬ (aR2 = 2 ∧ cR2 = 2) ∧ ¬ (bS = 2 ∧ dS = 2) ∧
      ¬ (bL1 = 2 ∧ dL1 = 2) ∧ ¬ (bR1 = 2 ∧ dR1 = 2) ∧ ¬ (bL2 = 2 ∧ dL2 = 2) ∧
      ¬ (bR2 = 2 ∧ dR2 = 2)) :
    repairRadiusOf (joinGraphJt t ⊕g joinGraphJt t) 3 q ≤ 24 * t - (3 * t + 1) / 2 := by
  let z1 := jtSumBlockColoring t aS aL1 aR1 aL2 aR2 bS bL1 bR1 bL2 bR2 ha hb
  let z2 := jtSumBlockColoring t cS cL1 cR1 cL2 cR2 dS dL1 dR1 dL2 dR2 hc hd
  refine jt_disjoint_C_bound (z1 := z1) (z2 := z2) t hq2 ?_ ?_ ?_
  · rw [mem_properClassOf_iff]; ext c
    rw [profile_jtSumBlockColoring, hp1]
  · rw [mem_properClassOf_iff]; ext c
    rw [profile_jtSumBlockColoring, hp2]
  · intro v
    rcases v with (s | ((a | b) | (a | b))) | (s | ((a | b) | (a | b)))
    · change ¬ (aS = 2 ∧ cS = 2); exact hdisj.1
    · change ¬ (aL1 = 2 ∧ cL1 = 2); exact hdisj.2.1
    · change ¬ (aR1 = 2 ∧ cR1 = 2); exact hdisj.2.2.1
    · change ¬ (aL2 = 2 ∧ cL2 = 2); exact hdisj.2.2.2.1
    · change ¬ (aR2 = 2 ∧ cR2 = 2); exact hdisj.2.2.2.2.1
    · change ¬ (bS = 2 ∧ dS = 2); exact hdisj.2.2.2.2.2.1
    · change ¬ (bL1 = 2 ∧ dL1 = 2); exact hdisj.2.2.2.2.2.2.1
    · change ¬ (bR1 = 2 ∧ dR1 = 2); exact hdisj.2.2.2.2.2.2.2.1
    · change ¬ (bL2 = 2 ∧ dL2 = 2); exact hdisj.2.2.2.2.2.2.2.2.1
    · change ¬ (bR2 = 2 ∧ dR2 = 2); exact hdisj.2.2.2.2.2.2.2.2.2

private lemma repairRadiusOf_jt_sum_sorted_le (t : ℕ) (ht : 1 ≤ t)
    {q : Fin 3 → ℕ} (hq : q ∈ feasibleProfilesOf (joinGraphJt t ⊕g joinGraphJt t) 3)
    (h01 : q 0 ≤ q 1) (h12 : q 1 ≤ q 2) :
    repairRadiusOf (joinGraphJt t ⊕g joinGraphJt t) 3 q ≤ 24 * t - (3 * t + 1) / 2 := by
  rcases sorted_jt_sum_profile_cases t ht hq h01 h12 with
    ⟨hq0, hq1, hq2⟩ | ⟨hq0, hq1, hq2⟩ | ⟨hq0, hq1, hq2⟩ | ⟨hq0, hq1, hq2⟩ |
    ⟨hq0, hq1, hq2⟩ | ⟨hq0, hq1, hq2⟩ | ⟨hq0, hq1, hq2⟩
  · -- (4t, 10t, 10t): BACAC | BACAC and CABAB | CABAB
    refine jt_sum_two_blocks_bound t (by omega) 1 0 2 0 2 1 0 2 0 2 (by decide) (by decide)
      2 0 1 0 1 2 0 1 0 1 (by decide) (by decide)
      (fun c ↦ by fin_cases c <;> simp [profile_jtBlockWord, hq0, hq1, hq2] <;> omega)
      (fun c ↦ by fin_cases c <;> simp [profile_jtBlockWord, hq0, hq1, hq2] <;> omega) (by decide)
  · -- (5t, 9t, 10t): BACAC | CBAAB and CBAAB | BACAC
    refine jt_sum_two_blocks_bound t (by omega) 1 0 2 0 2 2 1 0 0 1 (by decide) (by decide)
      2 1 0 0 1 1 0 2 0 2 (by decide) (by decide)
      (fun c ↦ by fin_cases c <;> simp [profile_jtBlockWord, hq0, hq1, hq2] <;> omega)
      (fun c ↦ by fin_cases c <;> simp [profile_jtBlockWord, hq0, hq1, hq2] <;> omega) (by decide)
  · -- (6t, 8t, 10t): BACAC | CABBA and CABBA | BACAC
    refine jt_sum_two_blocks_bound t (by omega) 1 0 2 0 2 2 0 1 1 0 (by decide) (by decide)
      2 0 1 1 0 1 0 2 0 2 (by decide) (by decide)
      (fun c ↦ by fin_cases c <;> simp [profile_jtBlockWord, hq0, hq1, hq2] <;> omega)
      (fun c ↦ by fin_cases c <;> simp [profile_jtBlockWord, hq0, hq1, hq2] <;> omega) (by decide)
  · -- (6t, 9t, 9t): BCAAC | CBAAB and CBAAB | BCAAC
    refine jt_sum_two_blocks_bound t (by omega) 1 2 0 0 2 2 1 0 0 1 (by decide) (by decide)
      2 1 0 0 1 1 2 0 0 2 (by decide) (by decide)
      (fun c ↦ by fin_cases c <;> simp [profile_jtBlockWord, hq0, hq1, hq2] <;> omega)
      (fun c ↦ by fin_cases c <;> simp [profile_jtBlockWord, hq0, hq1, hq2] <;> omega) (by decide)
  · -- (7t, 7t, 10t): ABCBC | BACAC and CABAB | CBABA
    refine jt_sum_two_blocks_bound t (by omega) 0 1 2 1 2 1 0 2 0 2 (by decide) (by decide)
      2 0 1 0 1 2 1 0 1 0 (by decide) (by decide)
      (fun c ↦ by fin_cases c <;> simp [profile_jtBlockWord, hq0, hq1, hq2] <;> omega)
      (fun c ↦ by fin_cases c <;> simp [profile_jtBlockWord, hq0, hq1, hq2] <;> omega) (by decide)
  · -- (7t, 8t, 9t): ACBBC | CABAB and CABAB | ACBBC
    refine jt_sum_two_blocks_bound t (by omega) 0 2 1 1 2 2 0 1 0 1 (by decide) (by decide)
      2 0 1 0 1 0 2 1 1 2 (by decide) (by decide)
      (fun c ↦ by fin_cases c <;> simp [profile_jtBlockWord, hq0, hq1, hq2] <;> omega)
      (fun c ↦ by fin_cases c <;> simp [profile_jtBlockWord, hq0, hq1, hq2] <;> omega) (by decide)
  · -- (8t, 8t, 8t): three cyclic relabelings of a proper coloring of profile q
    classical
    have hcard : Fintype.card (JoinGraphJtVert t ⊕ JoinGraphJtVert t) = 24 * t := by
      rw [Fintype.card_sum, card_joinGraphJtVert]; omega
    obtain ⟨y0, hy0⟩ := (mem_feasibleProfilesOf_iff (joinGraphJt t ⊕g joinGraphJt t) 3 q).mp hq
    let y1 : (joinGraphJt t ⊕g joinGraphJt t).Coloring (Fin 3) :=
      Coloring.mk (fun v ↦ y0 v + 1) fun hadj h ↦ y0.valid hadj (add_right_cancel h)
    let y2 : (joinGraphJt t ⊕g joinGraphJt t).Coloring (Fin 3) :=
      Coloring.mk (fun v ↦ y0 v + 2) fun hadj h ↦ y0.valid hadj (add_right_cancel h)
    have hy0_mem : y0 ∈ properClassOf (joinGraphJt t ⊕g joinGraphJt t) 3 q :=
      (mem_properClassOf_iff _ 3 q y0).mpr hy0
    have hy1_mem : y1 ∈ properClassOf (joinGraphJt t ⊕g joinGraphJt t) 3 q := by
      rw [mem_properClassOf_iff]
      have hprof : profile (y1 : _ → Fin 3) = profile ((Equiv.addRight (1 : Fin 3)) ∘ y0) := rfl
      rw [hprof, profile_comp_perm, hy0]
      funext c; fin_cases c <;> [change q 2 = q 0; change q 0 = q 1; change q 1 = q 2] <;> omega
    have hy2_mem : y2 ∈ properClassOf (joinGraphJt t ⊕g joinGraphJt t) 3 q := by
      rw [mem_properClassOf_iff]
      have hprof : profile (y2 : _ → Fin 3) = profile ((Equiv.addRight (2 : Fin 3)) ∘ y0) := rfl
      rw [hprof, profile_comp_perm, hy0]
      funext c; fin_cases c <;> [change q 1 = q 0; change q 2 = q 1; change q 0 = q 2] <;> omega
    refine Finset.sup_le fun w _ ↦ ?_
    have hadd_dist : ∀ z : (joinGraphJt t ⊕g joinGraphJt t).Coloring (Fin 3),
        hammingDist w z + #(univ.filter fun v ↦ w v = z v) = 24 * t := by
      intro z
      have h := card_filter_add_card_filter_not
        (s := (univ : Finset (JoinGraphJtVert t ⊕ JoinGraphJtVert t)))
        (P := fun v ↦ w v = z v)
      change #(univ.filter fun v ↦ w v = z v) + hammingDist w z = _ at h
      rw [card_univ, hcard] at h; omega
    have ha0 := hadd_dist y0
    have ha1 := hadd_dist y1
    have ha2 := hadd_dist y2
    have hpart : #(univ.filter fun v ↦ w v = y0 v) +
        #(univ.filter fun v ↦ w v = y1 v) +
        #(univ.filter fun v ↦ w v = y2 v) = 24 * t := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := (univ : Finset (JoinGraphJtVert t ⊕ JoinGraphJtVert t)))
        (t := (univ : Finset (Fin 3))) (f := fun v ↦ w v - y0 v) (fun _ _ ↦ mem_univ _)
      simp only [Fin.sum_univ_three, card_univ, hcard] at hfib
      have heq0 : (univ.filter fun v ↦ w v - y0 v = 0) = (univ.filter fun v ↦ w v = y0 v) := by
        ext v; simp [sub_eq_zero]
      have heq1 : (univ.filter fun v ↦ w v - y0 v = 1) = (univ.filter fun v ↦ w v = y1 v) := by
        ext v; simp only [mem_filter, mem_univ, true_and]; change w v - y0 v = 1 ↔ w v = y0 v + 1
        rw [sub_eq_iff_eq_add, add_comm]
      have heq2 : (univ.filter fun v ↦ w v - y0 v = 2) = (univ.filter fun v ↦ w v = y2 v) := by
        ext v; simp only [mem_filter, mem_univ, true_and]; change w v - y0 v = 2 ↔ w v = y0 v + 2
        rw [sub_eq_iff_eq_add, add_comm]
      rw [heq0, heq1, heq2] at hfib; exact hfib.symm
    have d0 := minProperDistWithProfile_le w hy0_mem
    have d1 := minProperDistWithProfile_le w hy1_mem
    have d2 := minProperDistWithProfile_le w hy2_mem
    omega

/-- Upper bound on the chromatic villainy of $J_t \sqcup J_t$:
$B(J_t \sqcup J_t) \le 24t - \lceil 3t/2 \rceil$ for every $t \ge 1$. -/
theorem villainy_joinGraphJt_sum_le (t : ℕ) (ht : 1 ≤ t) :
    villainy (joinGraphJt t ⊕g joinGraphJt t) ≤ 24 * t - (3 * t + 1) / 2 := by
  have : Nonempty (JoinGraphJtVert t ⊕ JoinGraphJtVert t) := ⟨Sum.inl (Sum.inl ⟨0, by omega⟩)⟩
  have hchr : (joinGraphJt t ⊕g joinGraphJt t).chromaticNumber.toNat = 3 := by
    rw [chromaticNumber_sum, chromaticNumber_joinGraphJt t ht]; simp
  rw [villainy_eq_sup_of_chromaticNumber_toNat _ hchr]
  refine Finset.sup_le fun p hp ↦ ?_
  obtain ⟨π, h01, h12⟩ := exists_sort_perm_fin3 p
  let q : Fin 3 → ℕ := fun c ↦ p (π.symm c)
  have hq : q ∈ feasibleProfilesOf (joinGraphJt t ⊕g joinGraphJt t) 3 := by
    obtain ⟨y, hy⟩ := (mem_feasibleProfilesOf_iff (joinGraphJt t ⊕g joinGraphJt t) 3 p).mp hp
    rw [mem_feasibleProfilesOf_iff]
    refine ⟨Coloring.mk (fun v ↦ π (y v)) fun huv ↦ π.injective.ne (y.valid huv), ?_⟩
    have hprof : profile (π ∘ (y : _ → Fin 3)) = q := by rw [profile_comp_perm, hy]
    exact hprof
  rw [← repairRadiusOf_comp_perm (joinGraphJt t ⊕g joinGraphJt t) 3 π p]
  exact repairRadiusOf_jt_sum_sorted_le t ht hq h01 h12

/-- **Theorem 3.2**: ordinary chromatic villainy can fail
superadditivity by an arbitrarily large gap even for two isomorphic connected $3$-chromatic
summands. -/
theorem exists_villainy_self_sum_lt (C : ℝ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ G.chromaticNumber = 3 ∧
      (villainy (G ⊕g G) : ℝ) < 2 * (villainy G : ℝ) - C := by
  let t : ℕ := max 1 (Nat.ceil C + 1)
  have ht : 1 ≤ t := le_max_left _ _
  refine ⟨JoinGraphJtVert t, inferInstance, joinGraphJt t,
    joinGraphJt_connected t ht, chromaticNumber_joinGraphJt t ht, ?_⟩
  have hJt : villainy (joinGraphJt t) = 12 * t := villainy_joinGraphJt t ht
  have hsum : villainy (joinGraphJt t ⊕g joinGraphJt t) ≤ 24 * t - (3 * t + 1) / 2 :=
    villainy_joinGraphJt_sum_le t ht
  have hgap : Nat.ceil C + 1 ≤ (3 * t + 1) / 2 := by
    have ht2 : Nat.ceil C + 1 ≤ t := le_max_right _ _
    omega
  have hle : villainy (joinGraphJt t ⊕g joinGraphJt t) + (Nat.ceil C + 1) ≤ 24 * t := by
    have hsub : (3 * t + 1) / 2 ≤ 24 * t := by omega
    omega
  have hC : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
  have hle_real : ((villainy (joinGraphJt t ⊕g joinGraphJt t) + (Nat.ceil C + 1) : ℕ) : ℝ) ≤
      ((24 * t : ℕ) : ℝ) := Nat.cast_le.mpr hle
  rw [hJt]
  push_cast at hle_real ⊢
  linarith

end JoinGraphJt

end Papers.arxiv_2610_13556
