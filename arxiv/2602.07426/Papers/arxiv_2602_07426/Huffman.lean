module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily H. Dickey, Noah A. Rosenberg,
   "Maximally probable tree topologies with $r$-furcation", arXiv:2602.07426,
   https://arxiv.org/abs/2602.07426. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07426.Trees
public import Papers.arxiv_2602_07426.MergeOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Huffman Trees, Uniqueness, and Structural Recurrence

This module formalizes Section 5.3 (Lemmas 14–16, Corollary 15, and Proposition 17) of Emily H.
Dickey and Noah A. Rosenberg, *"Maximally probable tree topologies with $r$-furcation"*
(`arXiv:2602.07426`), in Lean with standard axioms.

## Main declarations

- `HuffmanStep`, `HuffmanSteps`, `IsHTree`: greedy $r$-furcating Huffman merge derivations and
  $H$-trees associated with a leaf weight sequence.
- `huffmanSteps_pow_eq_fullySymmetricTree` (Lemma 14): every node of weight `r ^ m` in a uniform
  $r$-furcating Huffman derivation has unlabeled topology `fullySymmetricTree r m`.
- `isHTree_pow_eq_fullySymmetricTree` (Corollary 15): for `n = r ^ m`, every uniform
  $r$-furcating $H$-tree equals `fullySymmetricTree r m`.
- `isHTree_uniform_unique` (Lemma 16): uniqueness of the uniform $r$-furcating $H$-tree
  topology on `n` leaves.
- `hTreeShape`, `isHTree_hTreeShape`, `hTreeShape_pow`, `hTreeShape_recurrence` (Proposition 17):
  recursive structure of the unique uniform $r$-furcating $H$-tree.

## Source correspondence

- `appendix_paper.tex`:
  - Section 5.3: Lemma 14 (`\label{lemma:powers_are_sym}`), Corollary 15
    (`\label{cor:perf_power_H_tree}`), Lemma 16 (`\label{lemma:unique}`), Proposition 17
    (`\label{prop:h_tree_shape}`).

## Formalization notes

In Proposition 17 (`\label{prop:h_tree_shape}`, lines 376–378), the paper writes
$s = \lfloor (r^{p+1} - n)/(r^p - r^{p-1}) \rfloor$ instead of the ceiling
$\lceil (r^{p+1} - n)/(r^p - r^{p-1}) \rceil$. For $n = s r^{p-1} + (r - s) r^p + b$ with
$0 \le b < r^p - r^{p-1}$, $(r^{p+1} - n)/(r^p - r^{p-1}) = s - b/(r^p - r^{p-1}) \in (s - 1, s]$,
so the floor equals $s - 1$ whenever $b > 0$ (e.g., $r = 2, n = 5$ gives $\lfloor 3/2 \rfloor = 1$
and $b = -1$, whereas $(s, b) = (2, 1)$). `hTreeShape_recurrence` formalizes the exact repaired
recurrence using the unique decomposition of Lemma 12.
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2602_07426

private theorem perm_cons_cancel {γ : Type*} (a : γ) {l₁ l₂ : List γ}
    (h : (a :: l₁).Perm (a :: l₂)) : l₁.Perm l₂ := by
  classical
  refine List.perm_iff_count.mpr fun x ↦ ?_
  have hx := h.count_eq x
  simp only [List.count_cons] at hx
  omega

private theorem perm_cons_middle {γ : Type*} (x : γ) (l₁ l₂ : List γ) :
    (x :: (l₁ ++ l₂)).Perm (l₁ ++ [x] ++ l₂) := by
  rw [List.append_assoc, List.singleton_append]
  exact List.perm_middle.symm

/-! ### 1. Huffman Derivations and $H$-Trees -/

/-- Single step of the greedy $r$-furcating Huffman algorithm on a forest `F` of `(weight, tree)`
pairs: select `r` nodes `cs` of minimum weight (every selected node has weight `≤` every remaining
node `R`) and replace them by a single internal node of weight `(cs.map Prod.fst).sum` whose
children are `cs` in planar order. -/
def HuffmanStep (r : ℕ) (F F' : List (ℕ × UnlabeledTopology r)) : Prop :=
  ∃ (cs R : List (ℕ × UnlabeledTopology r)) (hcs : cs.length = r),
    F.Perm (cs ++ R) ∧
    (∀ x ∈ cs, ∀ y ∈ R, x.1 ≤ y.1) ∧
    F'.Perm (((cs.map Prod.fst).sum,
      UnlabeledTopology.ofChildList (cs.map Prod.snd) (by simpa using hcs)) :: R)

theorem huffmanStep_def (r : ℕ) (F F' : List (ℕ × UnlabeledTopology r)) :
    HuffmanStep r F F' ↔
      ∃ (cs R : List (ℕ × UnlabeledTopology r)) (hcs : cs.length = r),
        F.Perm (cs ++ R) ∧
        (∀ x ∈ cs, ∀ y ∈ R, x.1 ≤ y.1) ∧
        F'.Perm (((cs.map Prod.fst).sum,
          UnlabeledTopology.ofChildList (cs.map Prod.snd) (by simpa using hcs)) :: R) :=
  Iff.rfl

theorem huffmanStep_perm_right {r : ℕ} {F F₁ F₂ : List (ℕ × UnlabeledTopology r)}
    (h1 : HuffmanStep r F F₁) (h2 : F₁.Perm F₂) : HuffmanStep r F F₂ := by
  rcases h1 with ⟨cs, R, hcs, hF, hMR, hF₁⟩
  exact ⟨cs, R, hcs, hF, hMR, h2.symm.trans hF₁⟩

theorem huffmanStep_perm_left {r : ℕ} {F₁ F₂ F' : List (ℕ × UnlabeledTopology r)}
    (h1 : F₁.Perm F₂) (h2 : HuffmanStep r F₂ F') : HuffmanStep r F₁ F' := by
  rcases h2 with ⟨cs, R, hcs, hF₂, hMR, hF'⟩
  exact ⟨cs, R, hcs, h1.trans hF₂, hMR, hF'⟩

/-- `k`-step Huffman derivation relation on forests of `(weight, tree)` pairs. -/
inductive HuffmanSteps (r : ℕ) :
    ℕ → List (ℕ × UnlabeledTopology r) → List (ℕ × UnlabeledTopology r) → Prop where
  | refl (F : List (ℕ × UnlabeledTopology r)) : HuffmanSteps r 0 F F
  | step {k : ℕ} {F₁ F₂ F₃ : List (ℕ × UnlabeledTopology r)}
      (h12 : HuffmanSteps r k F₁ F₂) (h23 : HuffmanStep r F₂ F₃) :
      HuffmanSteps r (k + 1) F₁ F₃

theorem huffmanSteps_perm_left {r k : ℕ} {A B C : List (ℕ × UnlabeledTopology r)}
    (hAB : A.Perm B) (hBC : HuffmanSteps r k B C) :
    ∃ C' : List (ℕ × UnlabeledTopology r), HuffmanSteps r k A C' ∧ C'.Perm C := by
  induction hBC with
  | refl _ => exact ⟨A, HuffmanSteps.refl A, hAB⟩
  | step _ h23 ih =>
    rcases ih hAB with ⟨C', hAC', hC'B⟩
    exact ⟨_, HuffmanSteps.step hAC' (huffmanStep_perm_left hC'B h23), List.Perm.refl _⟩

/-- Initial leaf forest `c.map (fun x ↦ (x, UnlabeledTopology.leaf))` for leaf weights `c`. -/
def leafForest (r : ℕ) (c : List ℕ) : List (ℕ × UnlabeledTopology r) :=
  c.map fun x ↦ (x, UnlabeledTopology.leaf)

theorem leafForest_def (r : ℕ) (c : List ℕ) :
    leafForest r c = c.map fun x ↦ (x, UnlabeledTopology.leaf) := rfl
@[simp] theorem leafForest_length (r : ℕ) (c : List ℕ) : (leafForest r c).length = c.length :=
  List.length_map _
@[simp] theorem leafForest_map_fst (r : ℕ) (c : List ℕ) :
    (leafForest r c).map Prod.fst = c := by
  simp [leafForest, Function.comp_def]

/-- An unlabeled topology `S` is an $r$-furcating $H$-tree associated with leaf weights `c` if
starting from `leafForest r c`, some finite sequence of greedy Huffman steps produces the
singleton forest `[(c.sum, S)]`. -/
def IsHTree (r : ℕ) (c : List ℕ) (S : UnlabeledTopology r) : Prop :=
  c ≠ [] ∧ ∃ w : ℕ, HuffmanSteps r w (leafForest r c) [(c.sum, S)]

theorem isHTree_def (r : ℕ) (c : List ℕ) (S : UnlabeledTopology r) :
    IsHTree r c S ↔ c ≠ [] ∧ ∃ w : ℕ, HuffmanSteps r w (leafForest r c) [(c.sum, S)] :=
  Iff.rfl

theorem huffmanStep_sum {r : ℕ} {F F' : List (ℕ × UnlabeledTopology r)}
    (h : HuffmanStep r F F') :
    (F'.map Prod.fst).sum = (F.map Prod.fst).sum := by
  rcases h with ⟨cs, R, _, hF, _, hF'⟩
  have h1 : (F.map Prod.fst).sum = (cs.map Prod.fst).sum + (R.map Prod.fst).sum := by
    rw [(hF.map Prod.fst).sum_eq, List.map_append, List.sum_append]
  have h2 : (F'.map Prod.fst).sum = (cs.map Prod.fst).sum + (R.map Prod.fst).sum := by
    rw [(hF'.map Prod.fst).sum_eq, List.map_cons, List.sum_cons]
  exact h2.trans h1.symm

theorem huffmanSteps_sum {r k : ℕ} {F₀ F : List (ℕ × UnlabeledTopology r)}
    (h : HuffmanSteps r k F₀ F) :
    (F.map Prod.fst).sum = (F₀.map Prod.fst).sum := by
  induction h with
  | refl _ => rfl
  | step _ h23 ih => exact (huffmanStep_sum h23).trans ih

theorem huffmanStep_length {r : ℕ} {F F' : List (ℕ × UnlabeledTopology r)}
    (h : HuffmanStep r F F') :
    r ≤ F.length ∧ F'.length + r = F.length + 1 := by
  rcases h with ⟨cs, R, hcs, hF, _, hF'⟩
  have h1 : F.length = r + R.length := by rw [hF.length_eq, List.length_append, hcs]
  have h2 : F'.length = R.length + 1 := by simpa using hF'.length_eq
  omega

theorem huffmanSteps_length {r k : ℕ} {F₀ F : List (ℕ × UnlabeledTopology r)}
    (hr : 1 ≤ r) (h : HuffmanSteps r k F₀ F) :
    F.length + k * (r - 1) = F₀.length := by
  induction h with
  | refl _ => simp
  | @step k' F₁ F₂ F₃ _ h23 ih =>
    obtain ⟨_, hlen⟩ := huffmanStep_length h23
    have hmul : (k' + 1) * (r - 1) = k' * (r - 1) + (r - 1) := Nat.succ_mul k' (r - 1)
    rw [hmul]
    omega

theorem huffmanSteps_pos {r k : ℕ} {F₀ F : List (ℕ × UnlabeledTopology r)}
    (hr : 1 ≤ r) (hF₀ : ∀ x ∈ F₀, 1 ≤ x.1) (h : HuffmanSteps r k F₀ F) :
    ∀ x ∈ F, 1 ≤ x.1 := by
  induction h with
  | refl _ => exact hF₀
  | step _ h23 ih =>
    have ih' := ih hF₀
    rcases h23 with ⟨cs, R, hcs, hF, _, hF'⟩
    intro x hx
    have hx' : x = ((cs.map Prod.fst).sum,
        UnlabeledTopology.ofChildList (cs.map Prod.snd) (by simpa using hcs)) ∨ x ∈ R := by
      simpa using hF'.subset hx
    rcases hx' with rfl | hxR
    · have hne : cs ≠ [] := by rw [← List.length_pos_iff_ne_nil, hcs]; omega
      obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil cs hne
      have h1 := ih' c₀ (hF.symm.subset (List.mem_append_left R hc₀))
      have h2 : c₀.1 ≤ (cs.map Prod.fst).sum :=
        List.single_le_sum (fun _ _ ↦ Nat.zero_le _) c₀.1 (List.mem_map.mpr ⟨c₀, hc₀, rfl⟩)
      exact h1.trans h2
    · exact ih' x (hF.symm.subset (List.mem_append_right cs hxR))

theorem huffmanStep_weights {r : ℕ} {F F' : List (ℕ × UnlabeledTopology r)}
    (h : HuffmanStep r F F') :
    let σ := sortNat (F.map Prod.fst)
    r ≤ σ.length ∧
      sortNat (F'.map Prod.fst) = mergeStep r σ ∧
      ∀ p ∈ F', p ∈ F ∨ p.1 = (σ.take r).sum := by
  rcases h with ⟨cs, R, hcs, hF, hMR, hF'⟩
  set σ := sortNat (F.map Prod.fst)
  have hMlen : (cs.map Prod.fst).length = r := by simpa using hcs
  have hperm_F : (F.map Prod.fst).Perm (cs.map Prod.fst ++ R.map Prod.fst) := by
    simpa using hF.map Prod.fst
  have hMR_list : ∀ x ∈ cs.map Prod.fst, ∀ y ∈ R.map Prod.fst, x ≤ y := by
    intro x hx y hy
    rw [List.mem_map] at hx hy
    rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
    exact hMR a ha b hb
  have hσ_eq : σ = sortNat (cs.map Prod.fst ++ R.map Prod.fst) := sortNat_eq_of_perm hperm_F
  obtain ⟨htake, hdrop⟩ := take_eq_take_of_min_split hMR_list
  rw [hMlen, ← hσ_eq] at htake hdrop
  refine ⟨?_, ?_, ?_⟩
  · rw [sortNat_length, hperm_F.length_eq, List.length_append, hMlen]
    omega
  · have hsum_eq : (cs.map Prod.fst).sum = (σ.take r).sum := by
      rw [htake, sortNat_sum]
    have hperm_F' : (F'.map Prod.fst).Perm ((cs.map Prod.fst).sum :: R.map Prod.fst) := by
      simpa using hF'.map Prod.fst
    rw [mergeStep_def, ← hsum_eq, hdrop, insertSorted_eq_sortNat (sortNat_sorted _)]
    exact sortNat_eq_of_perm (hperm_F'.trans ((sortNat_perm (R.map Prod.fst)).symm.cons _))
  · intro p hp
    have hp' : p = ((cs.map Prod.fst).sum,
        UnlabeledTopology.ofChildList (cs.map Prod.snd) (by simpa using hcs)) ∨ p ∈ R := by
      simpa using hF'.subset hp
    rcases hp' with rfl | hpR
    · right
      dsimp only
      rw [htake, sortNat_sum]
    · exact Or.inl (hF.symm.subset (List.mem_append_right cs hpR))

theorem huffmanSteps_uniform_normal {r w i : ℕ} {F : List (ℕ × UnlabeledTopology r)}
    (hr : 2 ≤ r) (hi : i ≤ w)
    (hsteps : HuffmanSteps r i (leafForest r (List.replicate (w * (r - 1) + 1) 1)) F) :
    sortNat (F.map Prod.fst) = mergeIter r i (List.replicate (w * (r - 1) + 1) 1) ∧
      IsNormalSeq r (sortNat (F.map Prod.fst)) := by
  induction i generalizing F with
  | zero =>
    cases hsteps
    rw [leafForest_map_fst, sortNat_eq_self (List.pairwise_replicate.mpr (by omega))]
    exact ⟨rfl, normalSeq_replicate_one hr _⟩
  | succ k ih =>
    cases hsteps with
    | step h12 h23 =>
      rcases ih (by omega) h12 with ⟨hsort_eq, _⟩
      have hst := huffmanStep_weights h23
      rw [hsort_eq] at hst
      have heq : sortNat (F.map Prod.fst) =
          mergeIter r (k + 1) (List.replicate (w * (r - 1) + 1) 1) := hst.2.1
      rw [heq]
      exact ⟨rfl, isNormalSeq_mergeIter_replicate_one hr hi⟩

/-! ### 2. Lemma 14, Corollary 15, and Lemma 16 -/

/-- Lemma 14 (`\label{lemma:powers_are_sym}`): in any uniform-weight $r$-furcating Huffman
derivation (`r ≥ 2`), every node `(w, T)` produced at any step whose weight equals `r ^ m`
(`m ≥ 0`) has unlabeled topology `T = fullySymmetricTree r m`. -/
theorem huffmanSteps_pow_eq_fullySymmetricTree {r w_tot i : ℕ}
    {F : List (ℕ × UnlabeledTopology r)}
    (hr : 2 ≤ r) (hi : i ≤ w_tot)
    (hsteps : HuffmanSteps r i (leafForest r (List.replicate (w_tot * (r - 1) + 1) 1)) F)
    {m : ℕ} {T : UnlabeledTopology r} (hmem : (r ^ m, T) ∈ F) :
    T = fullySymmetricTree r m := by
  induction m using Nat.strong_induction_on generalizing i F T with
  | _ m ihm =>
    induction i generalizing F with
    | zero =>
      cases hsteps
      rw [leafForest, List.mem_map] at hmem
      rcases hmem with ⟨x, hx, hpair⟩
      rcases List.mem_replicate.mp hx with ⟨_, rfl⟩
      injection hpair with hpow hT
      have hm0 : m = 0 := by
        by_contra hne
        have : r ≤ r ^ m := Nat.le_self_pow hne r
        omega
      subst hm0
      exact hT.symm
    | succ k ihstep =>
      cases hsteps with
      | @step _ _ F₁ _ h12 h23 =>
        rcases h23 with ⟨cs, R, hcs, hF₁, hMR, hF₂⟩
        have hmem' : (r ^ m, T) = ((cs.map Prod.fst).sum,
            UnlabeledTopology.ofChildList (cs.map Prod.snd) (by simpa using hcs)) ∨
            (r ^ m, T) ∈ R := by
          simpa using hF₂.subset hmem
        rcases hmem' with hnew | hR
        · injection hnew with hw_eq hT_eq
          have hm0 : m ≠ 0 := by
            intro h0
            rw [h0, pow_zero] at hw_eq
            have hpos : ∀ z ∈ leafForest r (List.replicate (w_tot * (r - 1) + 1) 1),
                1 ≤ z.1 := by
              intro z hz
              rw [leafForest, List.mem_map] at hz
              rcases hz with ⟨a, ha, rfl⟩
              obtain rfl := List.eq_of_mem_replicate ha
              exact le_rfl
            have hall_pos : ∀ y ∈ cs.map Prod.fst, 1 ≤ y := by
              intro y hy
              rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩
              exact huffmanSteps_pos (by omega) hpos h12 c
                (hF₁.symm.subset (List.mem_append_left R hc))
            have hlen_sum : ∀ l : List ℕ, (∀ y ∈ l, 1 ≤ y) → l.length ≤ l.sum := by
              intro l hl
              induction l with
              | nil => simp
              | cons a l' ih =>
                simp only [List.length_cons, List.sum_cons]
                have ha1 : 1 ≤ a := hl a List.mem_cons_self
                have hl' := ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
                omega
            have hcs_sum := hlen_sum (cs.map Prod.fst) hall_pos
            rw [List.length_map, hcs] at hcs_sum
            omega
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          obtain ⟨_, hnorm⟩ := huffmanSteps_uniform_normal hr (by omega) h12
          set σ := sortNat (F₁.map Prod.fst)
          have hperm_F : (F₁.map Prod.fst).Perm (cs.map Prod.fst ++ R.map Prod.fst) := by
            simpa using hF₁.map Prod.fst
          have hMR_list : ∀ x ∈ cs.map Prod.fst, ∀ y ∈ R.map Prod.fst, x ≤ y := by
            intro x hx y hy
            rw [List.mem_map] at hx hy
            rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
            exact hMR a ha b hb
          have hσ_eq : σ = sortNat (cs.map Prod.fst ++ R.map Prod.fst) :=
            sortNat_eq_of_perm hperm_F
          have htake := (take_eq_take_of_min_split hMR_list).1
          rw [← hσ_eq, show (cs.map Prod.fst).length = r by simpa using hcs] at htake
          have hsum_σ : (σ.take r).sum = r ^ (m' + 1) := by
            rw [htake, sortNat_sum, hw_eq]
          have hrlen : r ≤ σ.length := by
            rw [sortNat_length, hperm_F.length_eq, List.length_append, List.length_map, hcs]
            omega
          have hall_pow : ∀ x ∈ cs.map Prod.fst, x = r ^ m' := by
            intro x hx
            have hx_take : x ∈ σ.take r := htake ▸ (mem_sortNat.mpr hx)
            exact mergeStep_eq_pow_succ_imp hr hnorm hrlen hsum_σ x hx_take
          have hchildren : ∀ j : Fin r, (cs.map Prod.snd)[j.1]'(by simp [hcs]) =
              fullySymmetricTree r m' := by
            intro j
            simp only [List.getElem_map]
            change (cs[j.1]'(by omega : j.1 < cs.length)).2 = fullySymmetricTree r m'
            set c := cs[j.1]'(by omega : j.1 < cs.length)
            have hc_mem_cs : c ∈ cs := List.getElem_mem _
            have hc_fst : c.1 = r ^ m' := hall_pow c.1 (List.mem_map.mpr ⟨c, hc_mem_cs, rfl⟩)
            have hc_mem_F₁ : (r ^ m', c.2) ∈ F₁ := by
              rw [← hc_fst]
              exact hF₁.symm.subset (List.mem_append_left R hc_mem_cs)
            exact ihm m' (Nat.lt_succ_self m') (by omega) h12 hc_mem_F₁
          rw [hT_eq, fullySymmetricTree_succ, UnlabeledTopology.ofChildList_def]
          exact congrArg UnlabeledTopology.node (funext hchildren)
        · exact ihstep (by omega) h12 (hF₁.symm.subset (List.mem_append_right cs hR))

/-- Corollary 15 (`\label{cor:perf_power_H_tree}`): for `r ≥ 2` and any `m ≥ 0`, every
$r$-furcating $H$-tree on `r ^ m` uniform-weight leaves equals `fullySymmetricTree r m`. -/
theorem isHTree_pow_eq_fullySymmetricTree {r m : ℕ} {S : UnlabeledTopology r}
    (hr : 2 ≤ r) (hS : IsHTree r (List.replicate (r ^ m) 1) S) :
    S = fullySymmetricTree r m := by
  rcases hS with ⟨_, w, hsteps⟩
  have hlen := huffmanSteps_length (by omega : 1 ≤ r) hsteps
  rw [List.length_singleton, leafForest_length, List.length_replicate] at hlen
  have hsum : r ^ m = w * (r - 1) + 1 := by omega
  have hsum_rep : (List.replicate (r ^ m) 1 : List ℕ).sum = r ^ m := by simp
  rw [hsum_rep] at hsteps
  rw [hsum] at hsteps
  have hmem : (r ^ m, S) ∈ [(w * (r - 1) + 1, S)] := by simp [hsum]
  exact huffmanSteps_pow_eq_fullySymmetricTree hr le_rfl hsteps hmem

private theorem list_perm_of_map_fst_perm {r : ℕ} :
    ∀ {L₁ L₂ : List (ℕ × UnlabeledTopology r)},
      (∀ x ∈ L₁, ∀ y ∈ L₂, x.1 = y.1 → x.2 = y.2) →
      (L₁.map Prod.fst).Perm (L₂.map Prod.fst) →
      L₁.Perm L₂
  | [], [], _, _ => List.Perm.nil
  | [], (_, _) :: _, _, hp => by simp at hp
  | (_, _) :: _, [], _, hp => by simp at hp
  | (w, T) :: L₁', L₂, hpair, hp => by
    have hw_mem : w ∈ L₂.map Prod.fst := hp.subset List.mem_cons_self
    obtain ⟨⟨w', T'⟩, hmem₂, hw'⟩ := List.mem_map.mp hw_mem
    dsimp only at hw'
    have hw_eq : w' = w := hw'
    subst hw_eq
    have hT_eq : T' = T := (hpair (w', T) List.mem_cons_self (w', T') hmem₂ rfl).symm
    subst hT_eq
    obtain ⟨L₂', hL₂_perm⟩ := exists_perm_cons_of_mem hmem₂
    have hp' : (w' :: L₁'.map Prod.fst).Perm (w' :: L₂'.map Prod.fst) := by
      simpa using hp.trans (hL₂_perm.map Prod.fst)
    have hp_tail : (L₁'.map Prod.fst).Perm (L₂'.map Prod.fst) := perm_cons_cancel w' hp'
    have hpair' : ∀ x ∈ L₁', ∀ y ∈ L₂', x.1 = y.1 → x.2 = y.2 := fun x hx y hy hxy ↦
      hpair x (List.mem_cons_of_mem _ hx) y (hL₂_perm.symm.subset (List.mem_cons_of_mem _ hy)) hxy
    exact ((list_perm_of_map_fst_perm hpair' hp_tail).cons (w', T')).trans hL₂_perm.symm

private theorem list_pair_perm_of_fst_unique {r : ℕ}
    {F cs₁ R₁ cs₂ R₂ : List (ℕ × UnlabeledTopology r)}
    (huniq : ∀ w T₁ T₂, (w, T₁) ∈ F → (w, T₂) ∈ F → T₁ = T₂)
    (hF₁ : F.Perm (cs₁ ++ R₁)) (hF₂ : F.Perm (cs₂ ++ R₂))
    (hcs₁ : cs₁.length = r) (hcs₂ : cs₂.length = r)
    (hmin₁ : ∀ x ∈ cs₁, ∀ y ∈ R₁, x.1 ≤ y.1)
    (hmin₂ : ∀ x ∈ cs₂, ∀ y ∈ R₂, x.1 ≤ y.1) :
    cs₁.Perm cs₂ := by
  have h1 : sortNat (cs₁.map Prod.fst) = (sortNat (F.map Prod.fst)).take r := by
    have hp : (F.map Prod.fst).Perm (cs₁.map Prod.fst ++ R₁.map Prod.fst) := by
      simpa using hF₁.map Prod.fst
    rw [sortNat_eq_of_perm hp]
    have hMR : ∀ x ∈ cs₁.map Prod.fst, ∀ y ∈ R₁.map Prod.fst, x ≤ y := by
      intro x hx y hy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
      exact hmin₁ a ha b hb
    have htake := (take_eq_take_of_min_split hMR).1
    rw [show (cs₁.map Prod.fst).length = r by simpa using hcs₁] at htake
    exact htake.symm
  have h2 : sortNat (cs₂.map Prod.fst) = (sortNat (F.map Prod.fst)).take r := by
    have hp : (F.map Prod.fst).Perm (cs₂.map Prod.fst ++ R₂.map Prod.fst) := by
      simpa using hF₂.map Prod.fst
    rw [sortNat_eq_of_perm hp]
    have hMR : ∀ x ∈ cs₂.map Prod.fst, ∀ y ∈ R₂.map Prod.fst, x ≤ y := by
      intro x hx y hy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
      exact hmin₂ a ha b hb
    have htake := (take_eq_take_of_min_split hMR).1
    rw [show (cs₂.map Prod.fst).length = r by simpa using hcs₂] at htake
    exact htake.symm
  have hsort_eq : sortNat (cs₁.map Prod.fst) = sortNat (cs₂.map Prod.fst) := h1.trans h2.symm
  have hfst_perm : (cs₁.map Prod.fst).Perm (cs₂.map Prod.fst) :=
    (sortNat_perm _).symm.trans (hsort_eq ▸ sortNat_perm _)
  refine list_perm_of_map_fst_perm (fun x hx y hy hxy ↦ ?_) hfst_perm
  have hxF : (x.1, x.2) ∈ F := hF₁.symm.subset (by simp [hx])
  have hyF : (x.1, y.2) ∈ F := hF₂.symm.subset (by simp [hxy, hy])
  exact huniq x.1 x.2 y.2 hxF hyF

theorem huffmanSteps_uniform_perm {r w_tot i : ℕ}
    {F₁ F₂ : List (ℕ × UnlabeledTopology r)}
    (hr : 2 ≤ r) (hi : i ≤ w_tot)
    (h1 : HuffmanSteps r i (leafForest r (List.replicate (w_tot * (r - 1) + 1) 1)) F₁)
    (h2 : HuffmanSteps r i (leafForest r (List.replicate (w_tot * (r - 1) + 1) 1)) F₂) :
    F₁.Perm F₂ := by
  induction i generalizing F₁ F₂ with
  | zero => cases h1; cases h2; exact List.Perm.refl _
  | succ i ih =>
    cases h1 with
    | @step _ _ F₁_prev _ h1a h1b =>
      cases h2 with
      | @step _ _ F₂_prev _ h2a h2b =>
        have hFprev : F₁_prev.Perm F₂_prev := ih (by omega) h1a h2a
        rcases h1b with ⟨cs₁, R₁, hcs₁, hF₁, hmin₁, hF'₁⟩
        rcases h2b with ⟨cs₂, R₂, hcs₂, hF₂, hmin₂, hF'₂⟩
        have hF₂' : F₁_prev.Perm (cs₂ ++ R₂) := hFprev.trans hF₂
        have huniq : ∀ w T₁ T₂, (w, T₁) ∈ F₁_prev → (w, T₂) ∈ F₁_prev → T₁ = T₂ := by
          intro w T₁ T₂ hw₁ hw₂
          by_cases hpow : ∃ m : ℕ, w = r ^ m
          · rcases hpow with ⟨m, rfl⟩
            exact (huffmanSteps_pow_eq_fullySymmetricTree hr (by omega) h1a hw₁).trans
              (huffmanSteps_pow_eq_fullySymmetricTree hr (by omega) h1a hw₂).symm
          · by_cases hT : T₁ = T₂
            · exact hT
            · exfalso
              obtain ⟨rest₁, hperm₁⟩ := exists_perm_cons_of_mem hw₁
              have hw₂' : (w, T₂) ∈ rest₁ := by
                have hmem := hperm₁.subset hw₂
                rcases List.mem_cons.mp hmem with heq | hmem'
                · exact absurd (congrArg Prod.snd heq).symm hT
                · exact hmem'
              obtain ⟨rest₂, hperm₂⟩ := exists_perm_cons_of_mem hw₂'
              have hperm_two : F₁_prev.Perm ((w, T₁) :: (w, T₂) :: rest₂) :=
                hperm₁.trans (hperm₂.cons (w, T₁))
              have hmap_perm : (sortNat (F₁_prev.map Prod.fst)).Perm
                  (w :: w :: rest₂.map Prod.fst) :=
                (sortNat_perm _).trans (by simpa using hperm_two.map Prod.fst)
              have hnp : ((!isPowOf r w : Bool)) = true := not_isPowOf_eq_true_iff.mpr hpow
              have hf₁ : (List.filter (fun z ↦ !isPowOf r z) (w :: rest₂.map Prod.fst)) =
                  w :: List.filter (fun z ↦ !isPowOf r z) (rest₂.map Prod.fst) :=
                List.filter_cons_of_pos hnp
              have hf₂ : (List.filter (fun z ↦ !isPowOf r z) (w :: w :: rest₂.map Prod.fst)) =
                  w :: List.filter (fun z ↦ !isPowOf r z) (w :: rest₂.map Prod.fst) :=
                List.filter_cons_of_pos hnp
              have hfilt_len : ((sortNat (F₁_prev.map Prod.fst)).filter
                  fun z ↦ !isPowOf r z).length =
                  2 + ((rest₂.map Prod.fst).filter fun z ↦ !isPowOf r z).length := by
                rw [(hmap_perm.filter _).length_eq, hf₂, hf₁, List.length_cons, List.length_cons]
                omega
              obtain ⟨_, _, _, _, hfilt_le⟩ := huffmanSteps_uniform_normal hr (by omega) h1a
              omega
        have hcs_perm : cs₁.Perm cs₂ :=
          list_pair_perm_of_fst_unique huniq hF₁ hF₂' hcs₁ hcs₂ hmin₁ hmin₂
        have hR_perm : R₁.Perm R₂ := by
          have h12 : (cs₁ ++ R₁).Perm (cs₂ ++ R₂) := hF₁.symm.trans hF₂'
          have h22 : (cs₂ ++ R₁).Perm (cs₂ ++ R₂) := (hcs_perm.append_right R₁).symm.trans h12
          exact (List.perm_append_left_iff cs₂).mp h22
        have hsum_eq : (cs₁.map Prod.fst).sum = (cs₂.map Prod.fst).sum :=
          (hcs_perm.map Prod.fst).sum_eq
        have htree_eq :
            UnlabeledTopology.ofChildList (cs₁.map Prod.snd) (by simpa using hcs₁) =
            UnlabeledTopology.ofChildList (cs₂.map Prod.snd) (by simpa using hcs₂) :=
          UnlabeledTopology.ofChildList_perm (hcs_perm.map Prod.snd) _ _
        rw [hsum_eq, htree_eq] at hF'₁
        exact hF'₁.trans ((hR_perm.cons _).trans hF'₂.symm)

/-- Lemma 16 (`\label{lemma:unique}`): for `r ≥ 2`, any two $r$-furcating $H$-trees on `n`
uniform-weight leaves have the exact same unlabeled topology. -/
theorem isHTree_uniform_unique {r n : ℕ} {S₁ S₂ : UnlabeledTopology r}
    (hr : 2 ≤ r)
    (h1 : IsHTree r (List.replicate n 1) S₁)
    (h2 : IsHTree r (List.replicate n 1) S₂) : S₁ = S₂ := by
  rcases h1 with ⟨_, w₁, hs₁⟩
  rcases h2 with ⟨_, w₂, hs₂⟩
  have hc1 := huffmanSteps_length (by omega : 1 ≤ r) hs₁
  have hc2 := huffmanSteps_length (by omega : 1 ≤ r) hs₂
  rw [List.length_singleton, leafForest_length, List.length_replicate] at hc1 hc2
  have hw_eq : w₁ = w₂ := by
    have : w₁ * (r - 1) = w₂ * (r - 1) := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r - 1) this
  subst hw_eq
  have hn_eq : n = w₁ * (r - 1) + 1 := by omega
  subst hn_eq
  have hperm := huffmanSteps_uniform_perm hr le_rfl hs₁ hs₂
  have hsingle := List.perm_singleton.mp hperm
  injection hsingle with hhead
  exact congrArg Prod.snd hhead

/-! ### 3. Canonical $H$-Tree Construction and Proposition 17 -/

/-- Deterministic greedy step on a list of `(weight, tree)` pairs sorted by weight. -/
def huffmanDetStep (r : ℕ) (L : List (ℕ × UnlabeledTopology r)) :
    List (ℕ × UnlabeledTopology r) :=
  if L.length ≤ 1 then L
  else
    let cs := L.take r
    let rest := L.drop r
    let merged : ℕ × UnlabeledTopology r :=
      ((cs.map Prod.fst).sum, UnlabeledTopology.node (fun i : Fin r ↦
        if hi : i.1 < cs.length then (cs[i.1]'hi).2 else UnlabeledTopology.leaf))
    (merged :: rest).mergeSort (fun a b ↦ a.1 ≤ b.1)

private theorem huffmanDetStep_eq_if_gt (r : ℕ) {L : List (ℕ × UnlabeledTopology r)}
    (h : ¬ L.length ≤ 1) :
    huffmanDetStep r L =
      (((L.take r |>.map Prod.fst).sum, UnlabeledTopology.node (fun i : Fin r ↦
        if hi : i.1 < (L.take r).length then ((L.take r)[i.1]'hi).2 else UnlabeledTopology.leaf)) ::
        L.drop r).mergeSort (fun a b ↦ a.1 ≤ b.1) := by
  dsimp [huffmanDetStep]
  split_ifs
  rfl

private theorem huffmanDetStep_eq_self (r : ℕ) {L : List (ℕ × UnlabeledTopology r)}
    (h : L.length ≤ 1) : huffmanDetStep r L = L := by
  dsimp [huffmanDetStep]
  split_ifs
  rfl

/-- Canonical uniform-weight $r$-furcating $H$-tree `hTreeShape r n` on `n` leaves. -/
def hTreeShape (r n : ℕ) : UnlabeledTopology r :=
  if n = 0 then UnlabeledTopology.leaf
  else
    let L₀ := leafForest r (List.replicate n 1)
    let Lfinal := Nat.iterate (huffmanDetStep r) n L₀
    match Lfinal.head? with
    | some p => p.2
    | none => UnlabeledTopology.leaf

private theorem huffmanDetStep_isStep {r : ℕ} {L : List (ℕ × UnlabeledTopology r)}
    (hr : 2 ≤ r) (hsort : L.Pairwise (fun a b ↦ a.1 ≤ b.1)) (hlen : r ≤ L.length) :
    HuffmanStep r L (huffmanDetStep r L) := by
  have hgt : ¬ L.length ≤ 1 := by omega
  let cs := L.take r
  let rest := L.drop r
  have hcs_len : cs.length = r := List.length_take_of_le hlen
  have hL : L.Perm (cs ++ rest) := by rw [List.take_append_drop]
  have hmin : ∀ x ∈ cs, ∀ y ∈ rest, x.1 ≤ y.1 := fun x hx y hy ↦
    pairwise_rel_of_take_drop hsort r hx hy
  have hnode : UnlabeledTopology.node (fun i : Fin r ↦
      if hi : i.1 < cs.length then (cs[i.1]'hi).2 else UnlabeledTopology.leaf) =
      UnlabeledTopology.ofChildList (cs.map Prod.snd) (by simpa using hcs_len) := by
    rw [UnlabeledTopology.ofChildList_def]
    congr 1
    ext i
    have hi : i.1 < cs.length := hcs_len.symm ▸ i.isLt
    simp [hi]
  have hperm : (huffmanDetStep r L).Perm
      (((cs.map Prod.fst).sum,
        UnlabeledTopology.ofChildList (cs.map Prod.snd) (by simpa using hcs_len)) :: rest) := by
    rw [huffmanDetStep_eq_if_gt r hgt, ← hnode]
    exact List.mergeSort_perm _ _
  exact ⟨cs, rest, hcs_len, hL, hmin, hperm⟩

/-- For any `r ≥ 2` and `w ≥ 0`, `hTreeShape r (w * (r - 1) + 1)` is a valid $r$-furcating
$H$-tree on `w * (r - 1) + 1` uniform-weight leaves. -/
theorem isHTree_hTreeShape {r w : ℕ} (hr : 2 ≤ r) :
    IsHTree r (List.replicate (w * (r - 1) + 1) 1) (hTreeShape r (w * (r - 1) + 1)) := by
  set n := w * (r - 1) + 1
  have hn_pos : n ≠ 0 := by omega
  have hne : (List.replicate n 1 : List ℕ) ≠ [] := by simp [n]
  refine ⟨hne, w, ?_⟩
  have hdet_le : ∀ a b c : ℕ × UnlabeledTopology r,
      decide (a.1 ≤ b.1) = true → decide (b.1 ≤ c.1) = true → decide (a.1 ≤ c.1) = true := by
    intro a b c hab hbc
    simp only [decide_eq_true_eq] at hab hbc ⊢
    exact hab.trans hbc
  have hdet_tot : ∀ a b : ℕ × UnlabeledTopology r,
      (decide (a.1 ≤ b.1) || decide (b.1 ≤ a.1)) = true := by
    intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact le_total a.1 b.1
  have hsteps_iter : ∀ i ≤ w,
      (Nat.iterate (huffmanDetStep r) i (leafForest r (List.replicate n 1))).Pairwise
        (fun a b ↦ a.1 ≤ b.1) ∧
      (Nat.iterate (huffmanDetStep r) i (leafForest r (List.replicate n 1))).length =
        (w - i) * (r - 1) + 1 ∧
      HuffmanSteps r i (leafForest r (List.replicate n 1))
        (Nat.iterate (huffmanDetStep r) i (leafForest r (List.replicate n 1))) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨?_, ?_, HuffmanSteps.refl _⟩
      · rw [leafForest, List.map_replicate]
        exact List.pairwise_replicate.mpr (by omega)
      · simp [n]
    | succ i ih =>
      intro hi
      obtain ⟨hsort, hlen, hst⟩ := ih (by omega)
      have hrlen : r ≤ (Nat.iterate (huffmanDetStep r) i
          (leafForest r (List.replicate n 1))).length := by
        have : 1 ≤ w - i := by omega
        calc r = 1 * (r - 1) + 1 := by omega
          _ ≤ (w - i) * (r - 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right (r - 1) this) 1
          _ = _ := hlen.symm
      have hgt1 : ¬ (Nat.iterate (huffmanDetStep r) i
          (leafForest r (List.replicate n 1))).length ≤ 1 := by omega
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_, HuffmanSteps.step hst (huffmanDetStep_isStep hr hsort hrlen)⟩
      · rw [huffmanDetStep_eq_if_gt r hgt1]
        let mergedTree : UnlabeledTopology r := UnlabeledTopology.node (fun j : Fin r ↦
          if hj : j.1 < ((Nat.iterate (huffmanDetStep r) i (leafForest r (List.replicate n 1))).take
              r).length then
            ((Nat.iterate (huffmanDetStep r) i (leafForest r (List.replicate n 1))).take r)[j.1].2
          else UnlabeledTopology.leaf)
        have hms := List.pairwise_mergeSort hdet_le hdet_tot
          ((((Nat.iterate (huffmanDetStep r) i (leafForest r (List.replicate n 1))).take r |>.map
              Prod.fst).sum, mergedTree) ::
            (Nat.iterate (huffmanDetStep r) i (leafForest r (List.replicate n 1))).drop r)
        exact hms.imp (fun {a b} h ↦ decide_eq_true_eq.mp h)
      · rw [huffmanDetStep_eq_if_gt r hgt1, List.length_mergeSort, List.length_cons,
          List.length_drop, hlen]
        have hwsub : w - i = (w - (i + 1)) + 1 := by omega
        have h1 : ((w - (i + 1)) + 1) * (r - 1) + 1 = (w - (i + 1)) * (r - 1) + r := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hwsub, h1, Nat.add_sub_cancel]
  obtain ⟨_, hlen_w, hsteps_w⟩ := hsteps_iter w le_rfl
  rw [Nat.sub_self, Nat.zero_mul, Nat.zero_add] at hlen_w
  set L_w := Nat.iterate (huffmanDetStep r) w (leafForest r (List.replicate n 1))
  obtain ⟨⟨wt, T⟩, hLw_eq⟩ := List.length_eq_one_iff.mp hlen_w
  have hdet_fix : ∀ k, Nat.iterate (huffmanDetStep r) (w + k)
      (leafForest r (List.replicate n 1)) = L_w := by
    intro k
    induction k with
    | zero => rfl
    | succ k ihk =>
      rw [Nat.add_succ, Function.iterate_succ_apply', ihk,
        huffmanDetStep_eq_self r (by rw [hLw_eq]; simp)]
  have hn_ge_w : w ≤ n := by
    have : w * 1 ≤ w * (r - 1) := Nat.mul_le_mul_left w (by omega)
    omega
  have hLw_iter : Nat.iterate (huffmanDetStep r) n
      (leafForest r (List.replicate n 1)) = L_w := by
    have hsplit : n = w + (n - w) := (Nat.add_sub_of_le hn_ge_w).symm
    have hcongr : Nat.iterate (huffmanDetStep r) n (leafForest r (List.replicate n 1)) =
        Nat.iterate (huffmanDetStep r) (w + (n - w)) (leafForest r (List.replicate n 1)) := by
      rw [← hsplit]
    exact hcongr.trans (hdet_fix (n - w))
  have hshape_eq : hTreeShape r n = T := by
    dsimp only [hTreeShape]
    simp only [hn_pos, ↓reduceIte]
    rw [hLw_iter, hLw_eq]
    rfl
  rw [hshape_eq]
  have hsum : wt = n := by
    have hs := huffmanSteps_sum hsteps_w
    rw [hLw_eq, leafForest_map_fst] at hs
    simpa [n] using hs
  subst hsum
  have hsum_rep : (List.replicate n 1 : List ℕ).sum = n := by simp [n]
  rw [hsum_rep]
  rwa [hLw_eq] at hsteps_w

theorem hTreeShape_pow {r m : ℕ} (hr : 2 ≤ r) :
    hTreeShape r (r ^ m) = fullySymmetricTree r m := by
  have hpow : ∃ w : ℕ, r ^ m = w * (r - 1) + 1 := by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      rcases ih with ⟨w, hw⟩
      refine ⟨w * r + 1, ?_⟩
      rw [pow_succ, hw]
      have hr1 : (r - 1) + 1 = r := by omega
      calc (w * (r - 1) + 1) * r = w * r * (r - 1) + r := by ring
        _ = w * r * (r - 1) + ((r - 1) + 1) := by rw [hr1]
        _ = (w * r + 1) * (r - 1) + 1 := by ring
  rcases hpow with ⟨w, hw⟩
  have htree : IsHTree r (List.replicate (r ^ m) 1) (hTreeShape r (r ^ m)) := by
    rw [hw]
    exact isHTree_hTreeShape hr
  exact isHTree_pow_eq_fullySymmetricTree hr htree

private theorem huffmanStep_pullback {r : ℕ}
    {F F' G' Q' : List (ℕ × UnlabeledTopology r)}
    (hstep : HuffmanStep r F F') (hG' : F'.Perm (G' ++ Q')) :
    ∃ G Q : List (ℕ × UnlabeledTopology r),
      F.Perm (G ++ Q) ∧ (G.Perm G' ∨ HuffmanStep r G G') := by
  rcases hstep with ⟨cs, R, hcs, hF, hMR, hF'⟩
  set T₀ : UnlabeledTopology r :=
    UnlabeledTopology.ofChildList (cs.map Prod.snd) (by simpa using hcs)
  set p : ℕ × UnlabeledTopology r := ((cs.map Prod.fst).sum, T₀)
  have hp_mem : p ∈ G' ++ Q' := (hF'.symm.trans hG').subset List.mem_cons_self
  rcases List.mem_append.mp hp_mem with hpG | hpQ
  · obtain ⟨G_R, hG'_perm⟩ := exists_perm_cons_of_mem hpG
    have hR_perm : R.Perm (G_R ++ Q') := by
      have h1 : (p :: R).Perm (p :: (G_R ++ Q')) :=
        (hF'.symm.trans hG').trans (hG'_perm.append_right Q')
      exact perm_cons_cancel p h1
    have hstepG : HuffmanStep r (cs ++ G_R) G' :=
      ⟨cs, G_R, hcs, List.Perm.refl _,
        fun x hx y hy ↦ hMR x hx y (hR_perm.symm.subset (by simp [hy])), hG'_perm⟩
    have hpermF : F.Perm ((cs ++ G_R) ++ Q') := by
      refine hF.trans ((hR_perm.append_left cs).trans ?_)
      rw [List.append_assoc]
    exact ⟨cs ++ G_R, Q', hpermF, Or.inr hstepG⟩
  · obtain ⟨Q_R, hQ'_perm⟩ := exists_perm_cons_of_mem hpQ
    have hR_perm : R.Perm (G' ++ Q_R) := by
      have h1 : (p :: R).Perm (p :: (G' ++ Q_R)) :=
        (hF'.symm.trans hG').trans ((hQ'_perm.append_left G').trans List.perm_middle)
      exact perm_cons_cancel p h1
    have hpermF : F.Perm (G' ++ (cs ++ Q_R)) :=
      hF.trans ((hR_perm.append_left cs).trans (List.perm_append_comm_assoc cs G' Q_R))
    exact ⟨G', cs ++ Q_R, hpermF, Or.inl (List.Perm.refl _)⟩

theorem huffmanSteps_pullback {r k : ℕ}
    {F₀ F G Q : List (ℕ × UnlabeledTopology r)}
    (hsteps : HuffmanSteps r k F₀ F) (hG : F.Perm (G ++ Q)) :
    ∃ (G₀ Q₀ : List (ℕ × UnlabeledTopology r)) (m : ℕ),
      F₀.Perm (G₀ ++ Q₀) ∧ HuffmanSteps r m G₀ G := by
  induction hsteps generalizing G Q with
  | refl _ => exact ⟨G, Q, 0, hG, HuffmanSteps.refl G⟩
  | step _ h23 ih =>
    obtain ⟨G_prev, Q_prev, hprev_perm, hcase⟩ := huffmanStep_pullback h23 hG
    obtain ⟨G₀, Q₀, m, hG₀_perm, hm⟩ := ih hprev_perm
    rcases hcase with hG_perm | hst
    · cases hm with
      | refl _ =>
        exact ⟨G, Q₀, 0, hG₀_perm.trans (hG_perm.append_right Q₀), HuffmanSteps.refl G⟩
      | step hm1 hm2 =>
        exact ⟨G₀, Q₀, _ + 1, hG₀_perm,
          HuffmanSteps.step hm1 (huffmanStep_perm_right hm2 hG_perm)⟩
    · exact ⟨G₀, Q₀, m + 1, hG₀_perm, HuffmanSteps.step hm hst⟩

theorem isHTree_child_of_lastStep {r w n : ℕ}
    {F : List (ℕ × UnlabeledTopology r)} (hr : 1 ≤ r)
    (h1 : HuffmanSteps r w (leafForest r (List.replicate n 1)) F)
    {m : ℕ} {T : UnlabeledTopology r} (hmem : (m, T) ∈ F) :
    IsHTree r (List.replicate m 1) T := by
  obtain ⟨Q, hF_perm⟩ := exists_perm_cons_of_mem hmem
  have hF_perm' : F.Perm ([(m, T)] ++ Q) := by simpa using hF_perm
  obtain ⟨G₀, Q₀, steps, hG₀_perm, hderiv⟩ := huffmanSteps_pullback h1 hF_perm'
  have hG₀_eq : G₀ = List.replicate G₀.length (1, UnlabeledTopology.leaf) := by
    refine List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ ?_⟩
    have hx_orig : x ∈ leafForest r (List.replicate n 1) :=
      hG₀_perm.symm.subset (by simp [hx])
    rw [leafForest_def, List.map_replicate] at hx_orig
    exact List.eq_of_mem_replicate hx_orig
  have hG₀_rep : G₀.Perm (leafForest r (List.replicate G₀.length 1)) := by
    rw [leafForest_def, List.map_replicate]
    exact List.Perm.of_eq hG₀_eq
  have hsum : G₀.length = m := by
    have hs := huffmanSteps_sum hderiv
    rw [(hG₀_rep.map Prod.fst).sum_eq, leafForest_map_fst, List.sum_replicate, smul_eq_mul,
      mul_one] at hs
    simpa using hs.symm
  have hG₀_rep' : G₀.Perm (leafForest r (List.replicate m 1)) := hsum ▸ hG₀_rep
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hlen0 : G₀.length = 0 := hsum.trans hm0
    have hc := huffmanSteps_length hr hderiv
    rw [List.length_singleton, hlen0] at hc
    have : 1 + steps * (r - 1) = 0 := hc
    omega
  refine ⟨by simp [hm_ne], steps, ?_⟩
  have hsum_rep : (List.replicate m 1 : List ℕ).sum = m := by simp
  rw [hsum_rep]
  obtain ⟨C', hC'_steps, hC'_perm⟩ := huffmanSteps_perm_left hG₀_rep'.symm hderiv
  have hC'_eq : C' = [(m, T)] := List.perm_singleton.mp hC'_perm
  rwa [hC'_eq] at hC'_steps

private theorem le_of_pow_le_pow_left' {r m k : ℕ} (hr : 1 < r) (h : r ^ m ≤ r ^ k) : m ≤ k := by
  by_contra hlt
  exact absurd (h.trans_lt (Nat.pow_lt_pow_right hr (by omega : k < m))) (lt_irrefl _)

private theorem two_val_list_decomp {a b : ℕ} :
    ∀ l : List ℕ, (∀ x ∈ l, x = a ∨ x = b) →
      ∃ c1 c2 : ℕ, c1 + c2 = l.length ∧ l.sum = c1 * a + c2 * b ∧
        l.Perm (List.replicate c1 a ++ List.replicate c2 b)
  | [], _ => ⟨0, 0, rfl, by simp, List.Perm.refl []⟩
  | x :: l, hall => by
    obtain ⟨c1, c2, hlen, hsum, hperm⟩ :=
      two_val_list_decomp l (fun y hy ↦ hall y (by simp [hy]))
    rcases hall x (by simp) with rfl | rfl
    · refine ⟨c1 + 1, c2, by simp; omega, by simp [hsum]; ring, ?_⟩
      simpa [List.replicate_succ] using hperm.cons x
    · refine ⟨c1, c2 + 1, by simp; omega, by simp [hsum]; ring, ?_⟩
      refine (hperm.cons x).trans ?_
      rw [List.replicate_succ]
      exact List.perm_middle.symm

private theorem perm_of_normal_weight_seq {r n p s b : ℕ}
    (hr : 2 ≤ r) (hp : 1 ≤ p) (hs1 : 1 ≤ s) (hsr : s ≤ r)
    (hb : b < r ^ p - r ^ (p - 1))
    (hn : n = s * r ^ (p - 1) + (r - s) * r ^ p + b)
    (wseq : List ℕ) (hnorm : IsNormalSeq r wseq)
    (hlen : wseq.length = r) (hsum : wseq.sum = n) :
    wseq.Perm
      (List.replicate (s - 1) (r ^ (p - 1)) ++ [r ^ (p - 1) + b] ++
        List.replicate (r - s) (r ^ p)) := by
  have hn_ge_r : r ≤ n := by
    have hk : r ^ (p - 1) ≤ r ^ p := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : r * r ^ (p - 1) ≤ s * r ^ (p - 1) + (r - s) * r ^ p := by
      have : r * r ^ (p - 1) = s * r ^ (p - 1) + (r - s) * r ^ (p - 1) := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hsr]
      have : (r - s) * r ^ (p - 1) ≤ (r - s) * r ^ p := Nat.mul_le_mul_left _ hk
      omega
    have h2 : r ≤ r * r ^ (p - 1) := Nat.le_mul_of_pos_right r (by positivity)
    omega
  obtain ⟨⟨p₀, s₀, b₀⟩, _, huniq⟩ := existsUnique_decomp_base2 hr hn_ge_r
  have hp₀_eq : (p, s, b) = (p₀, s₀, b₀) := huniq ⟨p, s, b⟩ ⟨hp, hs1, hsr, hb, hn⟩
  rcases hnorm with ⟨_, k, hbound, hfilt⟩
  by_cases h_all_pow : ∀ x ∈ wseq, ∃ m : ℕ, x = r ^ m
  · have hmem_two : ∀ x ∈ wseq, x = r ^ k ∨ x = r ^ (k + 1) := by
      intro x hx
      obtain ⟨m, rfl⟩ := h_all_pow x hx
      rcases hbound (r ^ m) hx with ⟨hlo, hhi⟩
      have hm1 : k ≤ m := le_of_pow_le_pow_left' (by omega : 1 < r) hlo
      have hm2 : m ≤ k + 1 := le_of_pow_le_pow_left' (by omega : 1 < r) hhi
      rcases Nat.le_or_eq_of_le_succ hm2 with hm_le | rfl
      · exact Or.inl (congrArg (r ^ ·) (by omega))
      · exact Or.inr rfl
    obtain ⟨c1, c2, hcount_sum, hsum_wseq, hperm⟩ := two_val_list_decomp wseq hmem_two
    have hcount_r : c1 + c2 = r := hcount_sum.trans hlen
    have hsum_eq : n = c1 * r ^ k + c2 * r ^ (k + 1) := hsum.symm.trans hsum_wseq
    rcases eq_or_ne c1 0 with hc1_0 | hc1_pos
    · have hc2_r : c2 = r := by omega
      have hdecomp : 1 ≤ k + 2 ∧ 1 ≤ r ∧ r ≤ r ∧
          0 < r ^ (k + 2) - r ^ ((k + 2) - 1) ∧
          n = r * r ^ ((k + 2) - 1) + (r - r) * r ^ (k + 2) + 0 := by
        simp only [Nat.sub_self, Nat.zero_mul, add_zero]
        refine ⟨by omega, by omega, le_rfl,
          Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by omega) (by omega)), ?_⟩
        rw [show k + 2 - 1 = k + 1 by rfl, hsum_eq, hc1_0, hc2_r, Nat.zero_mul, Nat.zero_add,
          ← pow_succ']
      have hpsb := (huniq ⟨k + 2, r, 0⟩ hdecomp).trans hp₀_eq.symm
      have hp_eq : p = k + 2 := (congrArg Prod.fst hpsb).symm
      have hs_eq : s = r := (congrArg (fun t ↦ t.2.1) hpsb).symm
      have hb_eq : b = 0 := (congrArg (fun t ↦ t.2.2) hpsb).symm
      rw [hp_eq, hs_eq, hb_eq]
      simp only [Nat.sub_self, List.replicate_zero, List.append_nil, add_zero]
      have hperm_rep : wseq.Perm (List.replicate r (r ^ (k + 1))) := by
        simpa [hc1_0, hc2_r] using hperm
      have hrep_r : r = (r - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ r)).symm
      refine hperm_rep.trans ?_
      rw [show k + 2 - 1 = k + 1 by rfl]
      conv_lhs => arg 1; rw [hrep_r]
      rw [List.replicate_succ]
      simpa using perm_cons_middle (r ^ (k + 1)) (List.replicate (r - 1) (r ^ (k + 1))) []
    · have hdecomp : 1 ≤ k + 1 ∧ 1 ≤ c1 ∧ c1 ≤ r ∧
          0 < r ^ (k + 1) - r ^ ((k + 1) - 1) ∧
          n = c1 * r ^ ((k + 1) - 1) + (r - c1) * r ^ (k + 1) + 0 := by
        simp only [Nat.add_sub_cancel, add_zero]
        refine ⟨by omega, by omega, by omega,
          Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by omega) (by omega)), ?_⟩
        rw [hsum_eq, show c2 = r - c1 by omega]
      have hpsb := (huniq ⟨k + 1, c1, 0⟩ hdecomp).trans hp₀_eq.symm
      have hp_eq : p = k + 1 := (congrArg Prod.fst hpsb).symm
      have hs_eq : s = c1 := (congrArg (fun t ↦ t.2.1) hpsb).symm
      have hb_eq : b = 0 := (congrArg (fun t ↦ t.2.2) hpsb).symm
      rw [hp_eq, hs_eq, hb_eq]
      have hc2_eq : c2 = r - c1 := by omega
      have hrep_c1 : List.replicate c1 (r ^ k) =
          (r ^ k) :: List.replicate (c1 - 1) (r ^ k) := by
        have hc1_succ : c1 = (c1 - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ c1)).symm
        conv_lhs => rw [hc1_succ, List.replicate_succ]
      simp only [Nat.add_sub_cancel, add_zero]
      refine hperm.trans ?_
      rw [hc2_eq, hrep_c1]
      exact perm_cons_middle (r ^ k) (List.replicate (c1 - 1) (r ^ k))
        (List.replicate (r - c1) (r ^ (k + 1)))
  · push Not at h_all_pow
    rcases h_all_pow with ⟨x₀, hx₀_mem, hx₀_np⟩
    have hx₀_lo : r ^ k < x₀ :=
      lt_of_le_of_ne (hbound x₀ hx₀_mem).1 (fun h ↦ hx₀_np k h.symm)
    have hx₀_lt : x₀ < r ^ (k + 1) :=
      lt_of_le_of_ne (hbound x₀ hx₀_mem).2 (fun h ↦ hx₀_np (k + 1) h)
    obtain ⟨wrest, hwrest_perm⟩ := exists_perm_cons_of_mem hx₀_mem
    have hrest_pow : ∀ y ∈ wrest, y = r ^ k ∨ y = r ^ (k + 1) := by
      intro y hy
      have hy_mem : y ∈ wseq := hwrest_perm.symm.subset (by simp [hy])
      have hy_pow : ∃ m : ℕ, y = r ^ m := by
        by_contra hy_np
        have hnp_wseq : (wseq.filter fun z ↦ !isPowOf r z).length =
            ((x₀ :: wrest).filter fun z ↦ !isPowOf r z).length :=
          (hwrest_perm.filter _).length_eq
        have hx₀_b : ((!isPowOf r x₀ : Bool)) = true :=
          not_isPowOf_eq_true_iff.mpr fun ⟨m, hm⟩ ↦ hx₀_np m hm
        have hy_b : ((!isPowOf r y : Bool)) = true := not_isPowOf_eq_true_iff.mpr hy_np
        have hf₀ : (List.filter (fun z ↦ !isPowOf r z) (x₀ :: wrest)) =
            x₀ :: List.filter (fun z ↦ !isPowOf r z) wrest :=
          List.filter_cons_of_pos hx₀_b
        have hlen_ge : 2 ≤ ((x₀ :: wrest).filter fun z ↦ !isPowOf r z).length := by
          rw [hf₀, List.length_cons]
          have : 1 ≤ (wrest.filter fun z ↦ !isPowOf r z).length :=
            List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hy, hy_b⟩))
          omega
        omega
      obtain ⟨m, rfl⟩ := hy_pow
      rcases hbound (r ^ m) hy_mem with ⟨hlo, hhi⟩
      have hm1 : k ≤ m := le_of_pow_le_pow_left' (by omega : 1 < r) hlo
      have hm2 : m ≤ k + 1 := le_of_pow_le_pow_left' (by omega : 1 < r) hhi
      rcases Nat.le_or_eq_of_le_succ hm2 with hm_le | rfl
      · exact Or.inl (congrArg (r ^ ·) (by omega))
      · exact Or.inr rfl
    obtain ⟨c1, c2, hrest_cnt, hrest_sum, hperm_rest⟩ := two_val_list_decomp wrest hrest_pow
    set b' := x₀ - r ^ k
    have hx₀_eq : x₀ = r ^ k + b' := (Nat.add_sub_of_le hx₀_lo.le).symm
    have hb'_lt : b' < r ^ (k + 1) - r ^ k := by omega
    set s' := c1 + 1
    have hrest_len : wrest.length = r - 1 := by
      have := hwrest_perm.length_eq
      simp only [List.length_cons] at this
      omega
    have hc1_le : c1 ≤ r - 1 := by omega
    have hc2_eq : c2 = r - (c1 + 1) := by omega
    have hdecomp : 1 ≤ k + 1 ∧ 1 ≤ s' ∧ s' ≤ r ∧
        b' < r ^ (k + 1) - r ^ ((k + 1) - 1) ∧
        n = s' * r ^ ((k + 1) - 1) + (r - s') * r ^ (k + 1) + b' := by
      simp only [Nat.add_sub_cancel]
      refine ⟨by omega, by omega, by omega, hb'_lt, ?_⟩
      have h1 : n = x₀ + wrest.sum := by
        rw [← hsum, hwrest_perm.sum_eq, List.sum_cons]
      have h2 : c2 = r - s' := hc2_eq
      rw [h1, hx₀_eq, hrest_sum, h2]
      simp only [s', Nat.add_mul, Nat.one_mul]
      ring
    have hpsb := (huniq ⟨k + 1, s', b'⟩ hdecomp).trans hp₀_eq.symm
    have hp_eq : p = k + 1 := (congrArg Prod.fst hpsb).symm
    have hs_eq : s = s' := (congrArg (fun t ↦ t.2.1) hpsb).symm
    have hb_eq : b = b' := (congrArg (fun t ↦ t.2.2) hpsb).symm
    rw [hp_eq, hs_eq, hb_eq]
    have hperm_all : wseq.Perm
        (List.replicate c1 (r ^ k) ++ [r ^ k + b'] ++
          List.replicate (r - (c1 + 1)) (r ^ (k + 1))) := by
      refine hwrest_perm.trans (((hc2_eq ▸ hperm_rest).cons x₀).trans ?_)
      rw [← hx₀_eq]
      exact perm_cons_middle x₀ (List.replicate c1 (r ^ k))
        (List.replicate (r - (c1 + 1)) (r ^ (k + 1)))
    simpa [s', Nat.add_sub_cancel] using hperm_all

/-- Proposition 17 (`\label{prop:h_tree_shape}`): for `r ≥ 2` and `w ≥ 1`, let
`n = w * (r - 1) + 1`, and let `(p, s, b)` be the unique decomposition of `n` from Lemma 12
(`1 ≤ p`, `1 ≤ s ≤ r`, `b < r ^ p - r ^ (p - 1)`, and `n = s * r ^ (p - 1) + (r - s) * r ^ p + b`).
Then the unique $r$-furcating $H$-tree `hTreeShape r n` on `n` uniform-weight leaves equals
$$(s - 1) U_{r^{p-1}}^* \oplus U_{r^{p-1} + b}^* \oplus (r - s) U_{r^p}^*.$$ -/
theorem hTreeShape_recurrence {r w p s b : ℕ} (hr : 2 ≤ r) (hw : 1 ≤ w)
    (hp : 1 ≤ p) (hs1 : 1 ≤ s) (hsr : s ≤ r) (hb : b < r ^ p - r ^ (p - 1))
    (hn : w * (r - 1) + 1 = s * r ^ (p - 1) + (r - s) * r ^ p + b) :
    hTreeShape r (w * (r - 1) + 1) =
      UnlabeledTopology.ofChildList
        (List.replicate (s - 1) (fullySymmetricTree r (p - 1)) ++
          [hTreeShape r (r ^ (p - 1) + b)] ++
          List.replicate (r - s) (fullySymmetricTree r p))
        (by simp; omega) := by
  set n := w * (r - 1) + 1
  obtain ⟨_, w_steps, hF_all⟩ := isHTree_hTreeShape hr (w := w)
  have hlen_w' := huffmanSteps_length (by omega : 1 ≤ r) hF_all
  rw [List.length_singleton, leafForest_length, List.length_replicate] at hlen_w'
  have hw_eq : w_steps = w := by
    have : w_steps * (r - 1) = w * (r - 1) := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r - 1) this
  have hF_all1 : HuffmanSteps r w (leafForest r (List.replicate n 1))
      [((List.replicate n 1 : List ℕ).sum, hTreeShape r n)] := hw_eq ▸ hF_all
  have hsum_rep : (List.replicate n 1 : List ℕ).sum = n := by simp [n]
  rw [hsum_rep] at hF_all1
  obtain ⟨w', hw'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
  have hw_succ : w = w' + 1 := hw'
  have hF_all2 : HuffmanSteps r (w' + 1) (leafForest r (List.replicate n 1))
      [(n, hTreeShape r n)] := hw_succ ▸ hF_all1
  cases hF_all2 with
  | @step _ _ F_prev _ h_prev h_last =>
    rcases h_last with ⟨cs, R, hcs, hF_prev_perm, _, hsingle⟩
    have hR0 : R = [] := by
      have hlen := hsingle.length_eq
      simp only [List.length_cons, List.length_nil] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    subst hR0
    rw [List.append_nil] at hF_prev_perm
    injection List.perm_singleton.mp hsingle.symm with hpair
    have hS_node : hTreeShape r n =
        UnlabeledTopology.ofChildList (cs.map Prod.snd) (by simpa using hcs) :=
      (congrArg Prod.snd hpair).symm
    have hsum_cs : (cs.map Prod.fst).sum = n := congrArg Prod.fst hpair
    obtain ⟨_, hnorm⟩ := huffmanSteps_uniform_normal hr (by omega : w' ≤ w) h_prev
    have hsort_perm : (sortNat (F_prev.map Prod.fst)).Perm (cs.map Prod.fst) :=
      (sortNat_perm _).trans (hF_prev_perm.map Prod.fst)
    have hF_sort_len : (sortNat (F_prev.map Prod.fst)).length = r := by
      rw [hsort_perm.length_eq, List.length_map, hcs]
    have hF_sort_sum : (sortNat (F_prev.map Prod.fst)).sum = n :=
      hsort_perm.sum_eq.trans hsum_cs
    have hmweights := perm_of_normal_weight_seq hr hp hs1 hsr hb hn
      (sortNat (F_prev.map Prod.fst)) hnorm hF_sort_len hF_sort_sum
    have hcs_weights : (cs.map Prod.fst).Perm
        (List.replicate (s - 1) (r ^ (p - 1)) ++ [r ^ (p - 1) + b] ++
          List.replicate (r - s) (r ^ p)) :=
      hsort_perm.symm.trans hmweights
    let targetTrees : List (UnlabeledTopology r) :=
      List.replicate (s - 1) (fullySymmetricTree r (p - 1)) ++
        [hTreeShape r (r ^ (p - 1) + b)] ++
        List.replicate (r - s) (fullySymmetricTree r p)
    have hmap_pair : ∀ x ∈ cs,
        x.2 = if x.1 = r ^ (p - 1) then fullySymmetricTree r (p - 1)
          else if x.1 = r ^ p then fullySymmetricTree r p
          else hTreeShape r (r ^ (p - 1) + b) := by
      intro x hx
      have hxF : (x.1, x.2) ∈ F_prev := hF_prev_perm.symm.subset hx
      split_ifs with h1 h2
      · rw [h1] at hxF
        exact huffmanSteps_pow_eq_fullySymmetricTree hr (by omega : w' ≤ w) h_prev hxF
      · rw [h2] at hxF
        exact huffmanSteps_pow_eq_fullySymmetricTree hr (by omega : w' ≤ w) h_prev hxF
      · have hxW : x.1 ∈ (List.replicate (s - 1) (r ^ (p - 1)) ++ [r ^ (p - 1) + b] ++
            List.replicate (r - s) (r ^ p)) :=
          hcs_weights.subset (List.mem_map.mpr ⟨x, hx, rfl⟩)
        simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hxW
        rcases hxW with (⟨_, h_eq⟩ | h_eq) | ⟨_, h_eq⟩
        · exact absurd h_eq h1
        · have hx_b : x.1 = r ^ (p - 1) + b := h_eq
          have hchild_htree := isHTree_child_of_lastStep (by omega : 1 ≤ r) h_prev hxF
          rw [hx_b] at hchild_htree
          obtain ⟨w_b, hw_b⟩ : ∃ w_b : ℕ, r ^ (p - 1) + b = w_b * (r - 1) + 1 := by
            obtain ⟨_, w_b, hsteps_b⟩ := hchild_htree
            have hcb := huffmanSteps_length (by omega : 1 ≤ r) hsteps_b
            rw [List.length_singleton, leafForest_length, List.length_replicate] at hcb
            exact ⟨w_b, by omega⟩
          have href_htree : IsHTree r (List.replicate (r ^ (p - 1) + b) 1)
              (hTreeShape r (r ^ (p - 1) + b)) := by
            rw [hw_b]; exact isHTree_hTreeShape hr
          exact isHTree_uniform_unique hr hchild_htree href_htree
        · exact absurd h_eq h2
    let φ : ℕ → UnlabeledTopology r := fun w ↦
      if w = r ^ (p - 1) then fullySymmetricTree r (p - 1)
      else if w = r ^ p then fullySymmetricTree r p
      else hTreeShape r (r ^ (p - 1) + b)
    have hcs_snd : cs.map Prod.snd = (cs.map Prod.fst).map φ := by
      rw [List.map_map]
      exact List.map_congr_left hmap_pair
    have htarget_map :
        (List.replicate (s - 1) (r ^ (p - 1)) ++ [r ^ (p - 1) + b] ++
          List.replicate (r - s) (r ^ p)).map φ = targetTrees := by
      have hlt_pp : r ^ (p - 1) < r ^ p := Nat.pow_lt_pow_right (by omega) (by omega)
      have hne_pp : r ^ (p - 1) ≠ r ^ p := hlt_pp.ne
      have hφ1 : φ (r ^ (p - 1)) = fullySymmetricTree r (p - 1) := by simp [φ]
      have hφ2 : φ (r ^ p) = fullySymmetricTree r p := by
        simp [φ, hne_pp.symm]
      have hφ3 : φ (r ^ (p - 1) + b) = hTreeShape r (r ^ (p - 1) + b) := by
        by_cases hb0 : b = 0
        · rw [hb0, Nat.add_zero, hφ1, hTreeShape_pow hr]
        · have hne2 : r ^ (p - 1) + b ≠ r ^ p := by omega
          simp [φ, hb0, hne2]
      simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil,
        hφ1, hφ2, hφ3, targetTrees]
    have hperm_trees : (cs.map Prod.snd).Perm targetTrees := by
      rw [hcs_snd, ← htarget_map]
      exact hcs_weights.map φ
    rw [hS_node]
    exact UnlabeledTopology.ofChildList_perm hperm_trees (by simpa using hcs) _

end Papers.arxiv_2602_07426
