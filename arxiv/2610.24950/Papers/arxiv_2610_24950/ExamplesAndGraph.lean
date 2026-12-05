module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec, "On the strong
   domination relation of order sequences for some group extensions", arXiv:2610.24950v1,
   https://arxiv.org/abs/2610.24950v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Order.OrderType
public import PaperLib.GroupTheory.Order.OrderSequence
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Tactic.Ring

/-!
# Order-Divisibility Graph, Necessary Condition Pair, and Concrete Examples

Formalizes the bipartite order-divisibility graph $\mathcal{G}_{G,H,K}$, Hall's marriage
criterion on $\mathcal{G}_{G,H,K}$, the necessary condition pair `(r3)`, and the four
concrete semidirect-product examples (orders $150$, $450$, $240$, and $600$) in Sections 2 and 3
of Lazorec (`arXiv:2610.24950`), all proved under standard Lean axioms.

## Source correspondence

- `arXiv:2610.24950`
  `On_the_strong_domination_relation_of_order_sequences_for_some_group_extensions.tex`:
  - Section 2: order-$150$, order-$450$ (`natCard_dvd_five_G₂_prod_H₂`, `natCard_dvd_five_K₂`),
    order-$240$, and order-$600$ counterexamples, together with the bipartite graph
    $\mathcal{G}_{G,H,K}$ and Hall's marriage criterion.
  - Section 3: necessary condition pair `(r3)` and its verification for $(G_4, H_4, K_4)$.
-/

public section
namespace Papers.arxiv_2610_24950

/-! ### 1. Bipartite Order-Divisibility Graph and Necessary Condition Pair -/
section BipartiteGraphAndR3
variable (G H K : Type*) [Group G] [Group H] [Group K]
/-- The bipartite order-divisibility graph $\mathcal{G}_{G,H,K}$ on $K \sqcup (G \times H)$,
where $x \in K$ and $y \in G \times H$ are adjacent iff $\mathrm{ord}(x) \mid \mathrm{ord}(y)$. -/
@[expose] def orderDivisibilityGraph : SimpleGraph (K ⊕ (G × H)) where
  Adj
    | Sum.inl x, Sum.inr y => orderOf x ∣ orderOf y
    | Sum.inr y, Sum.inl x => orderOf x ∣ orderOf y
    | _, _ => False
  symm := ⟨fun a b ↦ by cases a <;> cases b <;> simp⟩
  loopless := ⟨fun a ↦ by cases a <;> simp⟩
/-- The neighborhood $N(X) \subseteq G \times H$ of a subset $X \subseteq K$ in the bipartite
order-divisibility graph $\mathcal{G}_{G,H,K}$. -/
@[expose] def orderDivisibilityNeighborhood (X : Set K) : Set (G × H) :=
  {y : G × H | ∃ x ∈ X, (orderDivisibilityGraph G H K).Adj (Sum.inl x) (Sum.inr y)}
/-- Definitional expansion of `orderDivisibilityNeighborhood`. -/
theorem orderDivisibilityNeighborhood_def (X : Set K) : orderDivisibilityNeighborhood G H K X =
    {y : G × H | ∃ x ∈ X, (orderDivisibilityGraph G H K).Adj (Sum.inl x) (Sum.inr y)} := rfl
/-- The pair of necessary conditions `(r3)` for strong domination of $\mathrm{os}(K)$ by
$\mathrm{os}(G \times H)$: weak order-sequence domination and the divisor-multiple count
inequality $|M_d(K)| \le |M_d(G \times H)|$ for every $d \mid |K|$. -/
@[expose] def SatisfiesNecessaryR3 [Finite G] [Finite H] [Finite K] : Prop :=
  Group.osDominates (G × H) K ∧ ∀ d : ℕ, d ∣ Nat.card K →
    Nat.card {x : K // d ∣ orderOf x} ≤ Nat.card {y : G × H // d ∣ orderOf y}
/-- Definitional expansion of `SatisfiesNecessaryR3`. -/
theorem satisfiesNecessaryR3_def [Finite G] [Finite H] [Finite K] : SatisfiesNecessaryR3 G H K ↔
    Group.osDominates (G × H) K ∧ ∀ d : ℕ, d ∣ Nat.card K →
      Nat.card {x : K // d ∣ orderOf x} ≤ Nat.card {y : G × H // d ∣ orderOf y} := Iff.rfl
end BipartiteGraphAndR3
section BipartiteGraphAndR3Props
variable {G H K : Type*} [Group G] [Group H] [Group K]
@[simp] theorem orderDivisibilityGraph_adj_inl_inr (x : K) (y : G × H) :
    (orderDivisibilityGraph G H K).Adj (Sum.inl x) (Sum.inr y) ↔ orderOf x ∣ orderOf y := Iff.rfl
@[simp] theorem orderDivisibilityGraph_adj_inr_inl (y : G × H) (x : K) :
    (orderDivisibilityGraph G H K).Adj (Sum.inr y) (Sum.inl x) ↔ orderOf x ∣ orderOf y := Iff.rfl
@[simp] theorem orderDivisibilityGraph_adj_inl_inl (x₁ x₂ : K) :
    ¬ (orderDivisibilityGraph G H K).Adj (Sum.inl x₁) (Sum.inl x₂) := not_false
@[simp] theorem orderDivisibilityGraph_adj_inr_inr (y₁ y₂ : G × H) :
    ¬ (orderDivisibilityGraph G H K).Adj (Sum.inr y₁) (Sum.inr y₂) := not_false
@[simp] theorem mem_orderDivisibilityNeighborhood_iff {X : Set K} {y : G × H} :
    y ∈ orderDivisibilityNeighborhood G H K X ↔ ∃ x ∈ X, orderOf x ∣ orderOf y := Iff.rfl
/-- Hall's marriage criterion on the bipartite order-divisibility graph $\mathcal{G}_{G,H,K}$:
when $|G \times H| = |K|$, $\mathrm{os}(G \times H)$ strongly dominates $\mathrm{os}(K)$ if and
only if $|X| \le |N(X)|$ for every subset $X \subseteq K$. -/
theorem osStronglyDominates_iff_hall_graph [Finite G] [Finite H] [Finite K]
    (hcard : Nat.card (G × H) = Nat.card K) : Group.osStronglyDominates (G × H) K ↔
      ∀ X : Set K, Nat.card X ≤ Nat.card (orderDivisibilityNeighborhood G H K X) :=
  Group.osStronglyDominates_iff_hall hcard
/-- If $|G \times H| = |K|$ and $|N(X)| < |X|$ in $\mathcal{G}_{G,H,K}$ for some $X \subseteq K$,
then $\mathrm{os}(G \times H)$ does not strongly dominate $\mathrm{os}(K)$. -/
theorem not_osStronglyDominates_of_hall_graph_lt [Finite G] [Finite H] [Finite K]
    (hcard : Nat.card (G × H) = Nat.card K) {X : Set K}
    (hlt : Nat.card (orderDivisibilityNeighborhood G H K X) < Nat.card X) :
    ¬ Group.osStronglyDominates (G × H) K :=
  fun h ↦ Nat.not_le_of_lt hlt ((osStronglyDominates_iff_hall_graph hcard).mp h X)
/-- Strong domination of $\mathrm{os}(K)$ by $\mathrm{os}(G \times H)$ implies both conditions in
`SatisfiesNecessaryR3`. -/
theorem Group.osStronglyDominates.satisfiesNecessaryR3 [Finite G] [Finite H] [Finite K]
    (h : Group.osStronglyDominates (G × H) K) : SatisfiesNecessaryR3 G H K :=
  ⟨h.osDominates, fun d _ ↦ by
    by_contra hlt
    exact Group.not_osStronglyDominates_of_orderMultipleCount_lt h.osDominates.1
      (Nat.not_le.mp hlt) h⟩
end BipartiteGraphAndR3Props
/-! ### 2. Fast Flat-Carrier Finite Order-Type and Order-Sequence Helpers -/
section FiniteCalculators
/-- Underlying product bijection for a semidirect product `N ⋊[φ] H`. -/
def semidirectEquivProd {N H : Type*} [Group N] [Group H] {φ : H →* MulAut N} :
    (N ⋊[φ] H) ≃ N × H :=
  { toFun g := (g.left, g.right), invFun p := ⟨p.1, p.2⟩,
    left_inv g := by cases g; rfl, right_inv p := by cases p; rfl }
private instance instFintypeSemidirect {N H : Type*} [Group N] [Group H] {φ : H →* MulAut N}
    [Fintype N] [Fintype H] : Fintype (N ⋊[φ] H) := Fintype.ofEquiv (N × H) semidirectEquivProd.symm
private instance instDecidableEqSemidirect {N H : Type*} [Group N] [Group H] {φ : H →* MulAut N}
    [DecidableEq N] [DecidableEq H] : DecidableEq (N ⋊[φ] H) :=
  Equiv.decidableEq semidirectEquivProd
/-- Group homomorphism from `Multiplicative (ZMod m)` to `MulAut N` generated by an automorphism
`φ` with `φ ^ m = 1`. -/
def zmodPowHom {N : Type*} [Group N] (m : ℕ) [NeZero m] (φ : MulAut N) (hφ : φ ^ m = 1) :
    Multiplicative (ZMod m) →* MulAut N where
  toFun c := φ ^ (Multiplicative.toAdd c).val
  map_one' := by simp
  map_mul' c₁ c₂ := by
    have hval : (Multiplicative.toAdd (c₁ * c₂)).val =
        ((Multiplicative.toAdd c₁).val + (Multiplicative.toAdd c₂).val) % m := by
      simp [toAdd_mul, ZMod.val_add]
    rw [hval, ← mul_one (φ ^ (_ % m)), ← one_pow (_ / m), ← hφ, ← pow_mul, ← pow_add,
      Nat.mod_add_div, pow_add]
private structure FlatCarrier (α : Type*) where
  mul : α → α → α
  one : α
private def flatSqStep {α : Type*} (fc : FlatCarrier α) (x : α) (odd : Bool) (half : α) : α :=
  let sq := fc.mul half half; if odd then fc.mul sq x else sq
private def flatPowAux {α : Type*} (fc : FlatCarrier α) (x : α) : ℕ → ℕ → α
  | 0, _ | _ + 1, 0 => fc.one
  | fuel + 1, n + 1 =>
    flatSqStep fc x (decide ((n + 1) % 2 ≠ 0)) (flatPowAux fc x fuel ((n + 1) / 2))
private def flatPow {α : Type*} (fc : FlatCarrier α) (x : α) (n : ℕ) : α :=
  flatPowAux fc x (n + 1) n
private def flatExpCount {α : Type*} [DecidableEq α] (fc : FlatCarrier α) (elems : List α)
    (n : ℕ) : ℕ := elems.foldl (fun acc x ↦ if flatPow fc x n = fc.one then acc + 1 else acc) 0
private lemma foldl_count_eq_filter_length {α : Type*} (p : α → Bool) (l : List α) (acc : ℕ) :
    l.foldl (fun s x ↦ if p x then s + 1 else s) acc = acc + (l.filter p).length := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, List.filter_cons]; cases p a <;> simp [ih]; omega
private lemma foldl_count_le {α : Type*} (p : α → Bool) (l : List α) (acc : ℕ) :
    l.foldl (fun s x ↦ if p x then s + 1 else s) acc ≤ acc + l.length := by
  rw [foldl_count_eq_filter_length]; exact Nat.add_le_add_left (List.length_filter_le _ _) _
private lemma mem_of_foldl_count_eq_length {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (acc : ℕ), l.foldl (fun s x ↦ if p x then s + 1 else s) acc = acc + l.length →
      ∀ x ∈ l, p x = true
  | [], _, _, _, hx => nomatch hx
  | a :: l, acc, h, x, hx => by
    simp only [List.foldl_cons, List.length_cons] at h
    have hle := foldl_count_le p l (if p a then acc + 1 else acc)
    cases hpa : p a <;> simp only [hpa, Bool.false_eq_true, ↓reduceIte] at h hle
    · omega
    · rcases List.mem_cons.mp hx with rfl | hxl
      exacts [hpa, mem_of_foldl_count_eq_length p l (acc + 1) (by omega) x hxl]
private lemma flatExpCount_flatMap_cons {α β : Type*} [DecidableEq α] (fc : FlatCarrier α)
    (l : List β) (f : β → α) (g : β → List α) (m : ℕ) :
    flatExpCount fc (l.flatMap fun b ↦ f b :: g b) m =
      flatExpCount fc (l.map f) m + flatExpCount fc (l.flatMap g) m := by
  let p : α → Bool := fun x ↦ decide (flatPow fc x m = fc.one)
  have h0 : ∀ s : List α, flatExpCount fc s m = (s.filter p).length := fun s ↦ by
    simpa [flatExpCount, p] using foldl_count_eq_filter_length p s 0
  simp only [h0]; induction l with
  | nil => rfl
  | cons b bs ih => simp only [List.flatMap_cons, List.map_cons, List.filter_cons,
      List.filter_append, List.length_append, ih]; cases p (f b) <;> simp <;> omega
private lemma flatExpCount_flatMap_singleton {α β : Type*} [DecidableEq α] (fc : FlatCarrier α)
    (l : List β) (f : β → α) (m : ℕ) :
    flatExpCount fc (l.flatMap fun b ↦ [f b]) m = flatExpCount fc (l.map f) m := by
  congr 1; induction l <;> simp [*]
private lemma flatExpCount_flatMap {α β : Type*} [DecidableEq α] (fc : FlatCarrier α)
    (l : List β) (g : β → List α) (m : ℕ) :
    flatExpCount fc (l.flatMap g) m = (l.map fun b ↦ flatExpCount fc (g b) m).sum := by
  have h0 : ∀ s : List α, flatExpCount fc s m =
      (s.filter fun x ↦ decide (flatPow fc x m = fc.one)).length := fun s ↦ by
    simpa [flatExpCount] using
      foldl_count_eq_filter_length (fun x ↦ decide (flatPow fc x m = fc.one)) s 0
  simp only [h0]; induction l <;> simp [List.filter_append, *]
private lemma flatPowAux_equiv {M α : Type*} [Group M] (fc : FlatCarrier α) (e : M ≃ α)
    (hone : e 1 = fc.one) (hmul : ∀ g₁ g₂ : M, e (g₁ * g₂) = fc.mul (e g₁) (e g₂)) (g : M) :
    ∀ (fuel n : ℕ), n < 2 ^ fuel → e (g ^ n) = flatPowAux fc (e g) fuel n
  | 0, 0, _ | _ + 1, 0, _ => by simp [flatPowAux, hone]
  | 0, n + 1, hn => by simp at hn
  | fuel + 1, n + 1, hn => by
    simp only [flatPowAux, flatSqStep]; set k := (n + 1) / 2
    have hk : k < 2 ^ fuel := by have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
                                 omega
    have hsq : e (g ^ (2 * k)) =
        fc.mul (flatPowAux fc (e g) fuel k) (flatPowAux fc (e g) fuel k) := by
      rw [two_mul, pow_add, hmul, flatPowAux_equiv fc e hone hmul g fuel k hk]
    by_cases hev : (n + 1) % 2 ≠ 0
    · simp only [decide_eq_true hev, ↓reduceIte, k] at hsq ⊢
      rw [show n + 1 = 2 * ((n + 1) / 2) + 1 by omega, pow_succ, hmul, hsq,
        show (2 * ((n + 1) / 2) + 1) / 2 = (n + 1) / 2 by omega]
    · simp only [decide_eq_false hev, Bool.false_eq_true, ↓reduceIte, k] at hsq ⊢
      rw [show n + 1 = 2 * ((n + 1) / 2) by omega, hsq,
        show 2 * ((n + 1) / 2) / 2 = (n + 1) / 2 by omega]
private lemma flatPow_equiv {M α : Type*} [Group M] (fc : FlatCarrier α) (e : M ≃ α)
    (hone : e 1 = fc.one) (hmul : ∀ g₁ g₂ : M, e (g₁ * g₂) = fc.mul (e g₁) (e g₂))
    (g : M) (n : ℕ) : e (g ^ n) = flatPow fc (e g) n :=
  flatPowAux_equiv fc e hone hmul g (n + 1) n
    (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)))
private lemma natCard_subtype_eq_filter_length {α : Type*} (elems : List α)
    (helems : elems.Nodup ∧ ∀ x : α, x ∈ elems) (p : α → Bool) :
    Nat.card {x : α // p x = true} = (elems.filter p).length := by
  classical
  have hcard : Nat.card {x : α // p x = true} = (elems.filter p).toFinset.card := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ⟨fun x ↦ ⟨x.1, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨helems.2 x.1, x.2⟩)⟩, fun x ↦ ⟨x.1, (List.mem_filter.mp (List.mem_toFinset.mp x.2)).2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hcard, List.toFinset_card_of_nodup (helems.1.filter p)]
private lemma exponentType_eq_flatExpCount {M α : Type*} [Group M] [DecidableEq α]
    (fc : FlatCarrier α) (e : M ≃ α) (hone : e 1 = fc.one)
    (hmul : ∀ g₁ g₂ : M, e (g₁ * g₂) = fc.mul (e g₁) (e g₂))
    (elems : List α) (helems : elems.Nodup ∧ ∀ x : α, x ∈ elems) (n : ℕ) :
    Monoid.exponentType M n = flatExpCount fc elems n := by
  have heq : Nat.card (Monoid.powSolSet n M) =
      Nat.card {x : α // decide (flatPow fc x n = fc.one) = true} := by
    refine Nat.card_congr ⟨fun g ↦ ⟨e g.1, ?_⟩, fun x ↦ ⟨e.symm x.1, ?_⟩,
      fun _ ↦ Subtype.ext (e.symm_apply_apply _), fun _ ↦ Subtype.ext (e.apply_symm_apply _)⟩
    · rw [decide_eq_true_iff, ← flatPow_equiv fc e hone hmul, g.2, hone]
    · rw [Monoid.mem_powSolSet_iff]; apply e.injective
      rw [flatPow_equiv fc e hone hmul, e.apply_symm_apply, decide_eq_true_iff.mp x.2, hone]
  rw [Monoid.exponentType_def, heq, natCard_subtype_eq_filter_length elems helems, flatExpCount]
  simpa using (foldl_count_eq_filter_length (fun x ↦ decide (flatPow fc x n = fc.one)) elems 0).symm
private def lookupCount (pairs : List (ℕ × ℕ)) (d : ℕ) : ℕ :=
  (pairs.filter fun p ↦ p.1 = d).foldl (fun acc p ↦ acc + p.2) 0
private lemma lookupCount_eq_zero_of_not_mem {pairs : List (ℕ × ℕ)} {d : ℕ}
    (h : d ∉ pairs.map Prod.fst) : lookupCount pairs d = 0 := by
  have hfilt : pairs.filter (fun p ↦ p.1 = d) = [] := List.filter_eq_nil_iff.mpr fun p hp hpd ↦
    h (List.mem_map.mpr ⟨p, hp, decide_eq_true_iff.mp hpd⟩)
  simp [lookupCount, hfilt]
private def iteChain : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0 | (k, v) :: ps, d => if d = k then v else iteChain ps d
private lemma lookupCount_eq_iteChain :
    ∀ (pairs : List (ℕ × ℕ)), (pairs.map Prod.fst).Nodup →
      ∀ d : ℕ, lookupCount pairs d = iteChain pairs d
  | [], _, _ => rfl
  | (k, v) :: ps, hnodup, d => by
    rw [List.map_cons, List.nodup_cons] at hnodup; simp only [iteChain]
    by_cases hdk : d = k
    · subst hdk
      have hfilt : ps.filter (fun p ↦ p.1 = d) = [] := List.filter_eq_nil_iff.mpr fun p hp hpd ↦
        hnodup.1 (List.mem_map.mpr ⟨p, hp, decide_eq_true_iff.mp hpd⟩)
      simp [lookupCount, hfilt]
    · have hne : decide (k = d) = false := decide_eq_false (Ne.symm hdk)
      simp only [lookupCount, List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte, hdk]
      exact lookupCount_eq_iteChain ps hnodup.2 d

/-- Expands a run-length `(order, multiplicity)` list into a sorted list of element orders. -/
@[expose] def expandOrderList (pairs : List (ℕ × ℕ)) : List ℕ :=
  pairs.flatMap fun p ↦ List.replicate p.2 p.1
private lemma countP_expandOrderList (pairs : List (ℕ × ℕ)) (p : ℕ → Bool) :
    (expandOrderList pairs).countP p =
      (pairs.filter fun q ↦ p q.1).foldl (fun s q ↦ s + q.2) 0 := by
  have h : ∀ (l : List (ℕ × ℕ)) (acc : ℕ),
      (l.filter fun q ↦ p q.1).foldl (fun s q ↦ s + q.2) acc =
        acc + (expandOrderList l).countP p := by
    intro l; induction l with
    | nil => intro acc; simp [expandOrderList]
    | cons q qs ih =>
      intro acc; simp only [expandOrderList, List.flatMap_cons,
        List.countP_append, List.countP_replicate, List.filter_cons]
      cases p q.1
      · simp [ih, expandOrderList]
      · simp [ih, expandOrderList]; omega
  simpa using (h pairs 0).symm
private lemma orderType_eq_lookupCount_of_expFn {M : Type*} [Group M] [Finite M]
    {E : ℕ} (hE0 : E ≠ 0) (hE : ∀ g : M, g ^ E = 1)
    (expFn : ℕ → ℕ) (hexpFn : ∀ m ∈ E.divisors, Monoid.exponentType M m = expFn m)
    (pairs : List (ℕ × ℕ)) (hpairs : ∀ p ∈ pairs, p.1 ∣ E)
    (hsum : ∀ m ∈ E.divisors, expFn m = ∑ d ∈ m.divisors, lookupCount pairs d) :
    ∀ d : ℕ, Monoid.orderType M d = lookupCount pairs d := by
  have hdvd : ∀ m ∈ E.divisors, Monoid.orderType M m = lookupCount pairs m := by
    intro m hm; induction m using Nat.strong_induction_on with | ind m ih =>
      have hm0 : m ≠ 0 := (Nat.pos_of_mem_divisors hm).ne'
      have hmE : m ∣ E := (Nat.mem_divisors.mp hm).1
      have hsum₁ := Monoid.exponentType_eq_sum_divisors (M := M) hm0
      rw [hexpFn m hm, hsum m hm] at hsum₁
      have hprop : ∑ d ∈ m.divisors.erase m, Monoid.orderType M d =
          ∑ d ∈ m.divisors.erase m, lookupCount pairs d := Finset.sum_congr rfl fun d hd ↦ by
        obtain ⟨hdm_ne, hdm_mem⟩ := Finset.mem_erase.mp hd
        have hd_dvd_m : d ∣ m := (Nat.mem_divisors.mp hdm_mem).1
        exact ih d (Nat.lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd_dvd_m) hdm_ne)
          (Nat.mem_divisors.mpr ⟨hd_dvd_m.trans hmE, hE0⟩)
      have hmm : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hm0⟩
      rw [← Finset.add_sum_erase _ _ hmm, ← Finset.add_sum_erase _ _ hmm, hprop] at hsum₁; omega
  intro d; by_cases hdE : d ∣ E
  · exact hdvd d (Nat.mem_divisors.mpr ⟨hdE, hE0⟩)
  · rw [lookupCount_eq_zero_of_not_mem fun hmem ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem; exact hdE (hpairs p hp), Monoid.orderType_def]
    have hemp : Monoid.orderSlice d M = ∅ := by
      ext g; simp only [Monoid.mem_orderSlice_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hgd ↦ hdE (hgd ▸ orderOf_dvd_of_pow_eq_one (hE g))
    rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty]
private lemma foldl_add_count_replicate (pairs : List (ℕ × ℕ)) (d acc : ℕ) :
    (pairs.filter fun p ↦ p.1 = d).foldl (fun s p ↦ s + p.2) acc =
      acc + (expandOrderList pairs).count d := by
  induction pairs generalizing acc with
  | nil => simp [expandOrderList]
  | cons p ps ih =>
    simp only [expandOrderList, List.flatMap_cons, List.count_append, List.count_replicate,
      beq_iff_eq]
    by_cases hpd : p.1 = d
    · simp only [List.filter_cons, hpd, decide_true, List.foldl_cons, ↓reduceIte, ih (acc + p.2),
        expandOrderList]; omega
    · have hne : decide (p.1 = d) = false := decide_eq_false hpd
      simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte, ih acc, ite_eq_right hpd,
        zero_add, expandOrderList]
private lemma count_expandOrderList (pairs : List (ℕ × ℕ)) (d : ℕ) :
    (expandOrderList pairs).count d = lookupCount pairs d := by
  simpa [lookupCount] using (foldl_add_count_replicate pairs d 0).symm
private lemma pairwise_expandOrderList :
    ∀ {pairs : List (ℕ × ℕ)}, pairs.Pairwise (fun a b ↦ a.1 < b.1) →
      (expandOrderList pairs).Pairwise (· ≤ ·)
  | [], _ => List.Pairwise.nil
  | p :: ps, hp => by
    rw [List.pairwise_cons] at hp; simp only [expandOrderList, List.flatMap_cons]
    refine List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
      pairwise_expandOrderList hp.2, fun a ha b hb ↦ ?_⟩
    rw [List.mem_replicate] at ha; rw [List.mem_flatMap] at hb
    obtain ⟨_, rfl⟩ := ha; obtain ⟨q, hq_mem, hbq⟩ := hb
    rw [List.mem_replicate] at hbq; rw [hbq.2]; exact Nat.le_of_lt (hp.1 q hq_mem)
private lemma orderSequence_eq_expandOrderList {M : Type*} [Group M] [Finite M]
    (pairs : List (ℕ × ℕ)) (hsort : pairs.Pairwise (fun a b ↦ a.1 < b.1))
    (hord : ∀ d : ℕ, Monoid.orderType M d = lookupCount pairs d) :
    Group.orderSequence M = expandOrderList pairs :=
  (List.perm_iff_count.mpr fun d ↦ by
    rw [Group.count_orderSequence, hord d, count_expandOrderList]).eq_of_pairwise'
    (Group.pairwise_orderSequence M) (pairwise_expandOrderList hsort)
private lemma natCard_orderOf_eq_countP {M : Type*} [Group M] [Finite M]
    {L : List ℕ} (hL : Group.orderSequence M = L) (P : ℕ → Prop) [DecidablePred P] :
    Nat.card {x : M // P (orderOf x)} = L.countP (fun n ↦ decide (P n)) := by
  classical
  let _ := Fintype.ofFinite M
  have heq : Nat.card {x : M // P (orderOf x)} =
      Nat.card {x : M // decide (P (orderOf x)) = true} :=
    Nat.card_congr ⟨fun x ↦ ⟨x.1, decide_eq_true x.2⟩,
      fun x ↦ ⟨x.1, of_decide_eq_true x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [heq, ← hL, show (Group.orderSequence M).countP (fun n ↦ decide (P n)) =
    Multiset.countP (fun n ↦ decide (P n) = true) (Group.orderSequence M : Multiset ℕ) by simp,
    Group.orderSequence_def, Multiset.sort_eq, Multiset.countP_map, Nat.card_eq_fintype_card,
    Fintype.card_subtype]; rfl
private def zmodList (m : ℕ) : List (ZMod m) :=
  (List.finRange m).map fun i ↦ (i : ZMod m)
private lemma forall_mem_divisors_of_list {E : ℕ} (ds : List ℕ)
    (hds : ∀ m ∈ E.divisors, m ∈ ds) {P : ℕ → Prop} (hP : ∀ m ∈ ds, P m) :
    ∀ m ∈ E.divisors, P m := fun m hm ↦ hP m (hds m hm)
private lemma forall_mem_divisors_of_list' {E : ℕ} (ds : List ℕ)
    (hds : ∀ m ∈ E.divisors, m ∈ ds) {P : ℕ → Prop} (d : ℕ) (hd : d ∈ E.divisors)
    (hP : ∀ m ∈ ds, P m) : P d := hP d (hds d hd)
private lemma forall₂_replicate {a b : ℕ} (hab : b ≤ a) :
    ∀ k : ℕ, List.Forall₂ (· ≥ ·) (List.replicate k a) (List.replicate k b)
  | 0 => .nil | k + 1 => .cons hab (forall₂_replicate hab k)
private lemma forall₂_append {l₁ l₂ r₁ r₂ : List ℕ}
    (h₁ : List.Forall₂ (· ≥ ·) l₁ r₁) (h₂ : List.Forall₂ (· ≥ ·) l₂ r₂) :
    List.Forall₂ (· ≥ ·) (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h₁ with | nil => exact h₂ | cons ha _ ih => exact .cons ha ih
private def insertRun (a k : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(a, k)]
  | (b, m) :: rest => if a = b then (a, k + m) :: rest else (a, k) :: (b, m) :: rest
private def compressRuns : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [] | (a, k) :: rest => insertRun a k (compressRuns rest)
private lemma expandOrderList_insertRun (a k : ℕ) : ∀ runs : List (ℕ × ℕ),
    expandOrderList (insertRun a k runs) = List.replicate k a ++ expandOrderList runs
  | [] => by simp [insertRun, expandOrderList]
  | (b, m) :: rest => by
    simp only [insertRun]; split_ifs with hab
    · subst hab
      simp only [expandOrderList, List.flatMap_cons, List.replicate_add, List.append_assoc]
    · rfl
private lemma expandOrderList_compressRuns : ∀ runs : List (ℕ × ℕ),
    expandOrderList (compressRuns runs) = expandOrderList runs
  | [] => rfl
  | (a, k) :: rest => by
    rw [compressRuns, expandOrderList_insertRun, expandOrderList_compressRuns]; rfl
private lemma forall₂_runs : ∀ bs : List (ℕ × ℕ × ℕ), (∀ t ∈ bs, t.2.2 ≤ t.2.1) →
    List.Forall₂ (· ≥ ·) (expandOrderList (bs.map fun t ↦ (t.2.1, t.1)))
      (expandOrderList (bs.map fun t ↦ (t.2.2, t.1)))
  | [], _ => .nil
  | (k, _, _) :: bs, h => forall₂_append (forall₂_replicate (h _ (List.mem_cons_self ..)) k)
      (forall₂_runs bs fun t ht ↦ h t (List.mem_cons_of_mem _ ht))

end FiniteCalculators

/-! ### 3. Examples 1 & 2: Orders 150 and 450 ($C_5^2 \rtimes C_{3k}$ and $C_2$) -/

section ExamplesOrder150And450

/-- Order-$3$ automorphism of $(\mathbb{Z}/5\mathbb{Z})^2$ given by $(x, y) \mapsto (-y, x - y)$. -/
def matOrderThree : MulAut (Multiplicative (ZMod 5 × ZMod 5)) where
  toFun v := let p := Multiplicative.toAdd v; Multiplicative.ofAdd (-p.2, p.1 - p.2)
  invFun v := let p := Multiplicative.toAdd v; Multiplicative.ofAdd (-p.1 + p.2, -p.1)
  left_inv v := Multiplicative.toAdd.injective (by
    rcases hv : Multiplicative.toAdd v with ⟨x, y⟩; ext <;> simp [hv])
  right_inv v := Multiplicative.toAdd.injective (by
    rcases hv : Multiplicative.toAdd v with ⟨x, y⟩; ext <;> simp [hv])
  map_mul' u v := Multiplicative.toAdd.injective (by
    rcases hu : Multiplicative.toAdd u with ⟨x₁, y₁⟩
    rcases hv : Multiplicative.toAdd v with ⟨x₂, y₂⟩
    ext <;> simp [toAdd_mul, hu, hv] <;> ring)
lemma matOrderThree_pow_three : matOrderThree ^ 3 = 1 := by
  have h3 : ∀ v, matOrderThree (matOrderThree (matOrderThree v)) = v := fun v ↦
    Multiplicative.toAdd.injective (by
      rcases hv : Multiplicative.toAdd v with ⟨x, y⟩; ext <;> simp [matOrderThree, hv]; ring)
  ext v; exacts [congrArg (fun u ↦ (Multiplicative.toAdd u).1) (h3 v),
    congrArg (fun u ↦ (Multiplicative.toAdd u).2) (h3 v)]
lemma matOrderThree_pow_nine : matOrderThree ^ 9 = 1 := by
  rw [show (9 : ℕ) = 3 * 3 from rfl, pow_mul, matOrderThree_pow_three, one_pow]

/-- Semidirect product $(\mathbb{Z}/5\mathbb{Z})^2 \rtimes \mathbb{Z}/m\mathbb{Z}$ induced by
`matOrderThree`. -/
abbrev MatSemi (m : ℕ) [NeZero m] (hm : matOrderThree ^ m = 1) :=
  Multiplicative (ZMod 5 × ZMod 5) ⋊[zmodPowHom m matOrderThree hm] Multiplicative (ZMod m)

/-- Equivariance condition ensuring the coordinate swap and negation define an automorphism of
`MatSemi m hm`. -/
abbrev SwapMatCond (m : ℕ) [NeZero m] (hm : matOrderThree ^ m = 1) : Prop :=
  ∀ (a : ZMod m) (x y : ZMod 5),
    let u := Multiplicative.toAdd
      (zmodPowHom m matOrderThree hm (Multiplicative.ofAdd a) (Multiplicative.ofAdd (x, y)))
    (u.2, u.1) = Multiplicative.toAdd
      (zmodPowHom m matOrderThree hm (Multiplicative.ofAdd (-a)) (Multiplicative.ofAdd (y, x)))

private abbrev FlatMatG (m : ℕ) := ZMod 5 × ZMod 5 × ZMod m
private def elemsFlatMatG (m : ℕ) : List (FlatMatG m) :=
  (zmodList 5).flatMap fun x ↦ (zmodList 5).flatMap fun y ↦ (zmodList m).map fun c ↦ (x, y, c)
private def flatMatG (m : ℕ) : FlatCarrier (FlatMatG m) :=
  { one := (0, 0, 0),
    mul a b := match a.2.2.val % 3 with
      | 0 => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
      | 1 => (a.1 - b.2.1, a.2.1 + b.1 - b.2.1, a.2.2 + b.2.2)
      | _ => (a.1 - b.1 + b.2.1, a.2.1 - b.1, a.2.2 + b.2.2) }
private def flatMatK (m : ℕ) : FlatCarrier (FlatMatG m × ZMod 2) :=
  { one := ((flatMatG m).one, 0),
    mul a b := if a.2 = 0 then ((flatMatG m).mul a.1 b.1, b.2)
      else ((flatMatG m).mul a.1 (b.1.2.1, b.1.1, -b.1.2.2), 1 + b.2) }

section MatParam

variable {m : ℕ} [NeZero m] {hm : matOrderThree ^ m = 1}

/-- Underlying involution $((x, y), c) \mapsto ((y, x), -c)$ on `MatSemi m hm`. -/
def swapInvMatFun (g : MatSemi m hm) : MatSemi m hm :=
  let p := Multiplicative.toAdd g.left
  ⟨Multiplicative.ofAdd (p.2, p.1), Multiplicative.ofAdd (-Multiplicative.toAdd g.right)⟩
private lemma swapInvMatFun_invol (g : MatSemi m hm) : swapInvMatFun (swapInvMatFun g) = g := by
  rcases g with ⟨v, c⟩; refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
    (Multiplicative.toAdd.injective (by simp [swapInvMatFun]))
  rcases hv : Multiplicative.toAdd v with ⟨x, y⟩; simp [swapInvMatFun, hv]

/-- Automorphism of `MatSemi m hm` exchanging the two $\mathbb{Z}/5\mathbb{Z}$ coordinates and
negating the $\mathbb{Z}/m\mathbb{Z}$ factor. -/
def swapInvMat (hc : SwapMatCond m hm) : MulAut (MatSemi m hm) where
  toFun := swapInvMatFun
  invFun := swapInvMatFun
  left_inv := swapInvMatFun_invol
  right_inv := swapInvMatFun_invol
  map_mul' g₁ g₂ := by
    rcases g₁ with ⟨v₁, c₁⟩; rcases g₂ with ⟨v₂, c₂⟩
    rcases hv₁ : Multiplicative.toAdd v₁ with ⟨x₁, y₁⟩
    rcases hv₂ : Multiplicative.toAdd v₂ with ⟨x₂, y₂⟩
    have hv₂' : v₂ = Multiplicative.ofAdd (x₂, y₂) := Multiplicative.toAdd.injective hv₂
    have hc₁' : c₁ = Multiplicative.ofAdd (Multiplicative.toAdd c₁) := rfl
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
      (Multiplicative.toAdd.injective (by simp [swapInvMatFun, toAdd_mul, add_comm]))
    have h := congrArg Multiplicative.toAdd (hc (Multiplicative.toAdd c₁) x₂ y₂)
    simp only [swapInvMatFun, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      toAdd_mul, toAdd_ofAdd, hv₁, hv₂]
    rw [hv₂']; conv_lhs => rw [hc₁']
    exact Prod.ext (congrArg (y₁ + ·) (congrArg Prod.fst h))
      (congrArg (x₁ + ·) (congrArg Prod.snd h))
lemma swapInvMat_sq (hc : SwapMatCond m hm) : swapInvMat hc ^ 2 = 1 := by
  ext g
  exacts [congrArg (fun u ↦ (Multiplicative.toAdd u.left).1) (swapInvMatFun_invol g),
    congrArg (fun u ↦ (Multiplicative.toAdd u.left).2) (swapInvMatFun_invol g),
    congrArg (fun u ↦ Multiplicative.toAdd u.right) (swapInvMatFun_invol g)]
private def equivFlatMatG : MatSemi m hm ≃ FlatMatG m :=
  { toFun g := ((Multiplicative.toAdd g.left).1, (Multiplicative.toAdd g.left).2,
      Multiplicative.toAdd g.right),
    invFun p := ⟨Multiplicative.ofAdd (p.1, p.2.1), Multiplicative.ofAdd p.2.2⟩,
    left_inv g := by rcases g with ⟨v, c⟩; rfl, right_inv p := by rcases p with ⟨x, y, c⟩; rfl }
private lemma equivFlatMatG_mul
    (hact : ∀ (a : ZMod m) (x y : ZMod 5),
      Multiplicative.toAdd
        (zmodPowHom m matOrderThree hm (Multiplicative.ofAdd a) (Multiplicative.ofAdd (x, y))) =
        match a.val % 3 with | 0 => (x, y) | 1 => (-y, x - y) | _ => (-x + y, -x))
    (g₁ g₂ : MatSemi m hm) :
    equivFlatMatG (g₁ * g₂) = (flatMatG m).mul (equivFlatMatG g₁) (equivFlatMatG g₂) := by
  rcases g₁ with ⟨v₁, c₁⟩; rcases g₂ with ⟨v₂, c₂⟩
  rcases hv₁ : Multiplicative.toAdd v₁ with ⟨x₁, y₁⟩
  rcases hv₂ : Multiplicative.toAdd v₂ with ⟨x₂, y₂⟩
  have hv₂' : v₂ = Multiplicative.ofAdd (x₂, y₂) := Multiplicative.toAdd.injective hv₂
  have hc₁' : c₁ = Multiplicative.ofAdd (Multiplicative.toAdd c₁) := rfl
  simp only [equivFlatMatG, Equiv.coe_fn_mk, SemidirectProduct.mul_left,
    SemidirectProduct.mul_right, toAdd_mul, hv₁, hv₂, flatMatG]
  rw [hv₂']; conv_lhs => rw [hc₁']; rw [hact]
  rcases hmod : (Multiplicative.toAdd c₁).val % 3 with _ | _ | _ <;>
    simp only <;> ext <;> dsimp <;> ring
/-- Involution action of $\mathbb{Z}/2\mathbb{Z}$ on `MatSemi m hm` via `swapInvMat hc`. -/
abbrev actMatK (hc : SwapMatCond m hm) : Multiplicative (ZMod 2) →* MulAut (MatSemi m hm) :=
  SemidirectProduct.involutionAction (MonoidHom.id _) (swapInvMat hc) (swapInvMat_sq hc)
private def equivFlatMatK (hc : SwapMatCond m hm) :
    (MatSemi m hm ⋊[actMatK hc] Multiplicative (ZMod 2)) ≃ FlatMatG m × ZMod 2 :=
  { toFun k := (equivFlatMatG k.left, Multiplicative.toAdd k.right),
    invFun p := ⟨equivFlatMatG.symm p.1, Multiplicative.ofAdd p.2⟩,
    left_inv k := by rcases k with ⟨g, h⟩; rfl, right_inv p := by rcases p with ⟨g, h⟩; rfl }
private lemma equivFlatMatK_mul {hc : SwapMatCond m hm}
    (hmulG : ∀ g₁ g₂ : MatSemi m hm,
      equivFlatMatG (g₁ * g₂) = (flatMatG m).mul (equivFlatMatG g₁) (equivFlatMatG g₂))
    (k₁ k₂ : MatSemi m hm ⋊[actMatK hc] Multiplicative (ZMod 2)) :
    equivFlatMatK hc (k₁ * k₂) =
      (flatMatK m).mul (equivFlatMatK hc k₁) (equivFlatMatK hc k₂) := by
  rcases k₁ with ⟨g₁, h₁⟩; rcases k₂ with ⟨g₂, h₂⟩
  have heq : equivFlatMatK hc (⟨g₁, h₁⟩ * ⟨g₂, h₂⟩) =
      (equivFlatMatG (g₁ * actMatK hc h₁ g₂),
       Multiplicative.toAdd h₁ + Multiplicative.toAdd h₂) := by simp [equivFlatMatK, toAdd_mul]
  rw [heq]; have hh₁ : h₁ = Multiplicative.ofAdd (Multiplicative.toAdd h₁) := rfl
  rw [hh₁]; generalize Multiplicative.toAdd h₁ = b₁; fin_cases b₁
  · change (equivFlatMatG (g₁ * actMatK hc 1 g₂), (0 : ZMod 2) + Multiplicative.toAdd h₂) =
      ((flatMatG m).mul (equivFlatMatG g₁) (equivFlatMatG g₂), Multiplicative.toAdd h₂)
    rw [map_one, MulAut.one_apply, hmulG, zero_add]
  · change (equivFlatMatG (g₁ * actMatK hc (Multiplicative.ofAdd (1 : ZMod 2)) g₂),
      (1 : ZMod 2) + Multiplicative.toAdd h₂) =
      ((flatMatG m).mul (equivFlatMatG g₁) (equivFlatMatG (swapInvMatFun g₂)),
       1 + Multiplicative.toAdd h₂)
    exact Prod.ext (hmulG g₁ (swapInvMatFun g₂)) rfl

end MatParam

private def elemsFlatMatK (k : ℕ) : List (FlatMatG k × ZMod 2) :=
  (elemsFlatMatG k).flatMap fun g ↦ [(g, 0), (g, 1)]
private lemma elemsFlatMatK_spec (k : ℕ) (hG : (elemsFlatMatG k).Nodup ∧
    ∀ g : FlatMatG k, g ∈ elemsFlatMatG k) :
    (elemsFlatMatK k).Nodup ∧ ∀ x : FlatMatG k × ZMod 2, x ∈ elemsFlatMatK k := by
  refine ⟨List.nodup_flatMap.mpr ⟨fun _ _ ↦ by simp,
    hG.1.imp fun hne ↦ List.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩, fun ⟨g, b⟩ ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> exact hne (Prod.mk.inj h).1
  · refine List.mem_flatMap.mpr ⟨g, hG.2 g, ?_⟩
    rcases (by revert b; decide : b = 0 ∨ b = 1) with rfl | rfl <;> simp
private lemma flatExpCount_elemsFlatMatK (k : ℕ) (d : ℕ) :
    flatExpCount (flatMatK k) (elemsFlatMatK k) d =
      flatExpCount (flatMatK k) ((elemsFlatMatG k).map (·, 0)) d +
      flatExpCount (flatMatK k) ((elemsFlatMatG k).map (·, 1)) d := by
  rw [elemsFlatMatK, flatExpCount_flatMap_cons, flatExpCount_flatMap_singleton]
private lemma forall₂_ge_countP_ge {l₁ l₂ : List ℕ} (h : List.Forall₂ (· ≥ ·) l₁ l₂) (k : ℕ) :
    l₂.countP (fun n ↦ decide (k ≤ n)) ≤ l₁.countP (fun n ↦ decide (k ≤ n)) := by
  induction h with
  | nil => exact le_rfl
  | @cons a b _ _ hxy _ ih =>
    simp only [List.countP_cons]
    by_cases hka : k ≤ a <;> by_cases hkb : k ≤ b <;> simp [hka, hkb] <;> omega
private lemma elemsFlatMatG_spec (k : ℕ)
    (hnk : (zmodList k).Nodup ∧ ∀ x : ZMod k, x ∈ zmodList k) :
    (elemsFlatMatG k).Nodup ∧ ∀ g : FlatMatG k, g ∈ elemsFlatMatG k := by
  have h5 : (zmodList 5).Nodup ∧ ∀ x : ZMod 5, x ∈ zmodList 5 := by decide
  obtain ⟨hn5, hm5⟩ := h5; obtain ⟨hnk, hmk⟩ := hnk; rw [elemsFlatMatG]
  refine ⟨List.nodup_flatMap.mpr ⟨fun x _ ↦ List.nodup_flatMap.mpr ⟨fun y _ ↦
    List.Nodup.map (fun c₁ c₂ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2) hnk,
    hn5.imp fun {y₁ y₂} hne ↦ List.disjoint_left.mpr fun p h1 h2 ↦ ?_⟩,
    hn5.imp fun {x₁ x₂} hne ↦ List.disjoint_left.mpr fun p h1 h2 ↦ ?_⟩, fun ⟨x, y, c⟩ ↦ ?_⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; obtain ⟨_, _, h⟩ := List.mem_map.mp h2
    exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
  · obtain ⟨y₁, _, h1'⟩ := List.mem_flatMap.mp h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1'
    obtain ⟨y₂, _, h2'⟩ := List.mem_flatMap.mp h2; obtain ⟨_, _, h⟩ := List.mem_map.mp h2'
    exact hne (Prod.mk.inj h).1.symm
  · exact List.mem_flatMap.mpr ⟨x, hm5 x, List.mem_flatMap.mpr
      ⟨y, hm5 y, List.mem_map.mpr ⟨c, hmk c, rfl⟩⟩⟩
private lemma flatExpCount_elemsFlatMatG (k : ℕ) (d : ℕ) :
    flatExpCount (flatMatG k) (elemsFlatMatG k) d = ((zmodList 5).map fun x ↦
      ((zmodList 5).map fun y ↦ flatExpCount (flatMatG k) ((zmodList k).map fun c ↦
        (x, y, c)) d).sum).sum := by
  rw [elemsFlatMatG, flatExpCount_flatMap]; simp_rw [flatExpCount_flatMap]
private lemma flatExpCount_elemsFlatMatK_chunked (k : ℕ) (d : ℕ) :
    flatExpCount (flatMatK k) (elemsFlatMatK k) d =
      ((zmodList 5).map fun x ↦ ((zmodList 5).map fun y ↦
        flatExpCount (flatMatK k) ((zmodList k).map fun c ↦ ((x, y, c), 0)) d).sum).sum +
      ((zmodList 5).map fun x ↦ ((zmodList 5).map fun y ↦
        flatExpCount (flatMatK k) ((zmodList k).map fun c ↦ ((x, y, c), 1)) d).sum).sum := by
  rw [flatExpCount_elemsFlatMatK, elemsFlatMatG, List.map_flatMap, flatExpCount_flatMap,
    List.map_flatMap, flatExpCount_flatMap]
  simp_rw [List.map_flatMap, flatExpCount_flatMap, List.map_map]; rfl
private lemma zmodList_five_eq : zmodList 5 = [0, 1, 2, 3, 4] := by decide
private lemma sum_zmodList_five (f : ZMod 5 → ℕ) :
    ((zmodList 5).map f).sum = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [zmodList_five_eq]; simp [add_assoc]
private lemma length_elemsFlatMatG (k : ℕ) : (elemsFlatMatG k).length = 25 * k := by
  simp [elemsFlatMatG, zmodList, List.length_flatMap]; ring
private lemma length_elemsFlatMatK (k : ℕ) : (elemsFlatMatK k).length = 50 * k := by
  simp [elemsFlatMatK, length_elemsFlatMatG]; ring
private lemma pow_eq_one_of_flatExpCount_eq_length {M α : Type*} [Group M] [DecidableEq α]
    (fc : FlatCarrier α) (e : M ≃ α) (hone : e 1 = fc.one)
    (hmul : ∀ g₁ g₂ : M, e (g₁ * g₂) = fc.mul (e g₁) (e g₂))
    (elems : List α) (helems : ∀ x : α, x ∈ elems) (E : ℕ)
    (hfull : flatExpCount fc elems E = elems.length) (g : M) : g ^ E = 1 := by
  have hp := mem_of_foldl_count_eq_length (fun x ↦ decide (flatPow fc x E = fc.one)) elems 0
    (by simpa [flatExpCount] using hfull) (e g) (helems (e g))
  apply e.injective; rw [flatPow_equiv fc e hone hmul, decide_eq_true_iff.mp hp, hone]
private abbrev divs30 : List ℕ := [1, 2, 3, 5, 6, 10, 15, 30]
private lemma fiberMatG3 (x y : ZMod 5) {d : ℕ} (hd : d ∈ divs30) :
    flatExpCount (flatMatG 3) ((zmodList 3).map fun c ↦ (x, y, c)) d =
      (if (if x = 0 ∧ y = 0 then 1 else 5) ∣ d then 1 else 0) + (if 3 ∣ d then 2 else 0) := by
  revert x y d hd; decide
private lemma fiberMatK3_zero (x y : ZMod 5) {d : ℕ} (hd : d ∈ divs30) :
    flatExpCount (flatMatK 3) ((zmodList 3).map fun c ↦ ((x, y, c), 0)) d =
      (if (if x = 0 ∧ y = 0 then 1 else 5) ∣ d then 1 else 0) + (if 3 ∣ d then 2 else 0) := by
  revert x y d hd; decide
private lemma fiberMatK3_one (x y : ZMod 5) {d : ℕ} (hd : d ∈ divs30) :
    flatExpCount (flatMatK 3) ((zmodList 3).map fun c ↦ ((x, y, c), 1)) d =
      (if (if x + y = 0 then 2 else 10) ∣ d then 1 else 0) +
      (if (if x + 3 * y = 0 then 2 else 10) ∣ d then 1 else 0) +
      (if (if 3 * x + y = 0 then 2 else 10) ∣ d then 1 else 0) := by revert x y d hd; decide
private abbrev expG₁ (d : ℕ) : ℕ := 1 + (if 5 ∣ d then 24 else 0) + (if 3 ∣ d then 50 else 0)
private abbrev expK₁One (d : ℕ) : ℕ := (if 2 ∣ d then 15 else 0) + (if 10 ∣ d then 60 else 0)
private lemma sumMatG3 {d : ℕ} (hd : d ∈ divs30) :
    flatExpCount (flatMatG 3) (elemsFlatMatG 3) d = expG₁ d := by
  rw [flatExpCount_elemsFlatMatG]; simp_rw [fiberMatG3 _ _ hd, sum_zmodList_five]
  revert d hd; decide
private lemma sumMatK3 {d : ℕ} (hd : d ∈ divs30) :
    flatExpCount (flatMatK 3) (elemsFlatMatK 3) d = expG₁ d + expK₁One d := by
  rw [flatExpCount_elemsFlatMatK_chunked]
  simp_rw [fiberMatK3_zero _ _ hd, fiberMatK3_one _ _ hd, sum_zmodList_five]; revert d hd; decide
/-- Action of $\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$ on
$\mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/5\mathbb{Z})$ via
$(x, y) \mapsto (-y, x - y)$. -/
abbrev actG₁ : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 5 × ZMod 5)) :=
  zmodPowHom 3 matOrderThree matOrderThree_pow_three
/-- First factor $G_1 \cong C_5^2 \rtimes C_3$ of order $75$. -/
abbrev G₁ := MatSemi 3 matOrderThree_pow_three
/-- Second factor $H_1 \cong C_2$ of order $2$. -/
abbrev H₁ := Multiplicative (ZMod 2)
lemma swapMatCond_three : SwapMatCond 3 matOrderThree_pow_three := by decide
/-- Involutive action of $H_1 \cong C_2$ on $G_1$ sending $((x, y), c) \mapsto ((y, x), -c)$. -/
abbrev actK₁ : H₁ →* MulAut G₁ := actMatK swapMatCond_three
/-- Extension $K_1 = G_1 \rtimes H_1 \cong C_5^2 \rtimes S_3$ of order $150$. -/
abbrev K₁ := G₁ ⋊[actK₁] H₁
instance instFiniteG₁ : Finite G₁ := Finite.of_equiv (FlatMatG 3) equivFlatMatG.symm
instance instFiniteK₁ : Finite K₁ := Finite.of_equiv (FlatMatG 3 × ZMod 2) (equivFlatMatK _).symm
private def pairsGH₁ : List (ℕ × ℕ) := [(1, 1), (2, 1), (3, 50), (5, 24), (6, 50), (10, 24)]
private def pairsK₁ : List (ℕ × ℕ) := [(1, 1), (2, 15), (3, 50), (5, 24), (10, 60)]
private lemma prod_pow_fst_snd {A B : Type*} [Monoid A] [Monoid B] (x : A × B) :
    ∀ n : ℕ, x ^ n = (x.1 ^ n, x.2 ^ n)
  | 0 => rfl | n + 1 => by simp [pow_succ, prod_pow_fst_snd x n]; rfl
private lemma orderType_GH₁_lookup :
    ∀ d : ℕ, Monoid.orderType (G₁ × H₁) d = lookupCount pairsGH₁ d := by
  have hmulG := equivFlatMatG_mul (m := 3) (hm := matOrderThree_pow_three) (by decide)
  have hexpG : ∀ g : G₁, g ^ 30 = 1 := pow_eq_one_of_flatExpCount_eq_length (flatMatG 3)
    equivFlatMatG (by rfl) hmulG (elemsFlatMatG 3) (elemsFlatMatG_spec 3 (by decide)).2 30
    (by rw [sumMatG3 (by decide : 30 ∈ divs30), length_elemsFlatMatG]; decide)
  have hexp30 : ∀ x : G₁ × H₁, x ^ 30 = 1 := fun x ↦ by
    have hh2 : x.2 ^ 2 = 1 := by generalize x.2 = h; revert h; decide
    rw [prod_pow_fst_snd, hexpG x.1, show (30 : ℕ) = 2 * 15 by decide, pow_mul, hh2, one_pow]; rfl
  refine orderType_eq_lookupCount_of_expFn (E := 30) (by decide) hexp30 (fun m ↦ expG₁ m * m.gcd 2)
    (forall_mem_divisors_of_list divs30 (by decide) fun m hm ↦ by
      rw [Monoid.exponentType_prod, exponentType_eq_flatExpCount (flatMatG 3) equivFlatMatG
        (by rfl) hmulG (elemsFlatMatG 3) (elemsFlatMatG_spec 3 (by decide)) m,
        sumMatG3 hm, Monoid.exponentType_multiplicative_zmod 2 m])
    pairsGH₁ (by decide) (forall_mem_divisors_of_list divs30 (by decide) fun m hm ↦ by
      revert m hm; decide)
private lemma orderType_K₁_lookup : ∀ d : ℕ, Monoid.orderType K₁ d = lookupCount pairsK₁ d := by
  have hmulK := equivFlatMatK_mul (hc := swapMatCond_three)
    (equivFlatMatG_mul (m := 3) (hm := matOrderThree_pow_three) (by decide))
  have hsK := elemsFlatMatK_spec 3 (elemsFlatMatG_spec 3 (by decide))
  refine orderType_eq_lookupCount_of_expFn (E := 30) (by decide)
    (pow_eq_one_of_flatExpCount_eq_length (flatMatK 3) (equivFlatMatK swapMatCond_three)
      (by rfl) hmulK (elemsFlatMatK 3) hsK.2 30
      (by rw [sumMatK3 (by decide : 30 ∈ divs30), length_elemsFlatMatK]; decide))
    (fun m ↦ expG₁ m + expK₁One m)
    (forall_mem_divisors_of_list divs30 (by decide) fun m hm ↦ by
      rw [exponentType_eq_flatExpCount (flatMatK 3) (equivFlatMatK swapMatCond_three)
        (by rfl) hmulK (elemsFlatMatK 3) hsK m, sumMatK3 hm])
    pairsK₁ (by decide) (forall_mem_divisors_of_list divs30 (by decide) fun m hm ↦ by
      revert m hm; decide)
/-- Exact order type of $G_1 \times H_1$ (order $150$). -/
theorem orderType_G₁_prod_H₁ (d : ℕ) : Monoid.orderType (G₁ × H₁) d =
    if d = 1 then 1 else if d = 2 then 1 else if d = 3 then 50
    else if d = 5 then 24 else if d = 6 then 50 else if d = 10 then 24 else 0 :=
  (orderType_GH₁_lookup d).trans (lookupCount_eq_iteChain pairsGH₁ (by decide) d)
/-- Exact order type of $K_1$ (order $150$). -/
theorem orderType_K₁ (d : ℕ) : Monoid.orderType K₁ d =
    if d = 1 then 1 else if d = 2 then 15 else if d = 3 then 50
    else if d = 5 then 24 else if d = 10 then 60 else 0 :=
  (orderType_K₁_lookup d).trans (lookupCount_eq_iteChain pairsK₁ (by decide) d)
private lemma orderSequence_GH₁ : Group.orderSequence (G₁ × H₁) = expandOrderList pairsGH₁ :=
  orderSequence_eq_expandOrderList pairsGH₁ (by decide) orderType_GH₁_lookup
private lemma orderSequence_K₁ : Group.orderSequence K₁ = expandOrderList pairsK₁ :=
  orderSequence_eq_expandOrderList pairsK₁ (by decide) orderType_K₁_lookup
/-- $\mathrm{os}(G_1 \times H_1)$ does not weakly dominate $\mathrm{os}(K_1)$. -/
theorem not_osDominates_G₁_prod_H₁_K₁ : ¬ Group.osDominates (G₁ × H₁) K₁ := fun h ↦
  absurd (by simpa [orderSequence_GH₁, orderSequence_K₁, countP_expandOrderList] using
    forall₂_ge_countP_ge h.2 10) (by decide)
/-- $\mathrm{os}(K_1)$ does not weakly dominate $\mathrm{os}(G_1 \times H_1)$. -/
theorem not_osDominates_K₁_G₁_prod_H₁ : ¬ Group.osDominates K₁ (G₁ × H₁) := fun h ↦
  absurd (by simpa [orderSequence_GH₁, orderSequence_K₁, countP_expandOrderList] using
    forall₂_ge_countP_ge h.2 3) (by decide)
/-- $\mathrm{os}(G_1 \times H_1)$ does not strongly dominate $\mathrm{os}(K_1)$. -/
private lemma not_osStronglyDominates_G₁_prod_H₁_K₁ : ¬ Group.osStronglyDominates (G₁ × H₁) K₁ :=
  Group.not_osStronglyDominates_of_not_osDominates not_osDominates_G₁_prod_H₁_K₁
private abbrev divs90 : List ℕ := [1, 2, 3, 5, 6, 9, 10, 15, 18, 30, 45, 90]
private lemma fiberMatG9 (x y : ZMod 5) {d : ℕ} (hd : d ∈ divs90) :
    flatExpCount (flatMatG 9) ((zmodList 9).map fun c ↦ (x, y, c)) d =
      (if (if x = 0 ∧ y = 0 then 1 else 5) ∣ d then (if 3 ∣ d then 3 else 1) else 0) +
      (if 9 ∣ d then 6 else 0) := by revert x y d hd; decide
private lemma fiberMatK9_zero (x y : ZMod 5) {d : ℕ} (hd : d ∈ divs90) :
    flatExpCount (flatMatK 9) ((zmodList 9).map fun c ↦ ((x, y, c), 0)) d =
      (if (if x = 0 ∧ y = 0 then 1 else 5) ∣ d then (if 3 ∣ d then 3 else 1) else 0) +
      (if 9 ∣ d then 6 else 0) := by revert x y d hd; decide
private lemma fiberMatK9_one (x y : ZMod 5) {d : ℕ} (hd : d ∈ divs90) :
    flatExpCount (flatMatK 9) ((zmodList 9).map fun c ↦ ((x, y, c), 1)) d =
      (if (if x + y = 0 then 2 else 10) ∣ d then 3 else 0) +
      (if (if x + 3 * y = 0 then 2 else 10) ∣ d then 3 else 0) +
      (if (if 3 * x + y = 0 then 2 else 10) ∣ d then 3 else 0) := by revert x y d hd; decide
private abbrev expG₂ (d : ℕ) : ℕ :=
  (if 3 ∣ d then 3 else 1) + (if 5 ∣ d then (if 3 ∣ d then 72 else 24) else 0) +
  (if 9 ∣ d then 150 else 0)
private abbrev expK₂One (d : ℕ) : ℕ := (if 2 ∣ d then 45 else 0) + (if 10 ∣ d then 180 else 0)
private lemma sumMatG9 {d : ℕ} (hd : d ∈ divs90) :
    flatExpCount (flatMatG 9) (elemsFlatMatG 9) d = expG₂ d := by
  rw [flatExpCount_elemsFlatMatG]; simp_rw [fiberMatG9 _ _ hd, sum_zmodList_five]
  revert d hd; decide
private lemma sumMatK9 {d : ℕ} (hd : d ∈ divs90) :
    flatExpCount (flatMatK 9) (elemsFlatMatK 9) d = expG₂ d + expK₂One d := by
  rw [flatExpCount_elemsFlatMatK_chunked]
  simp_rw [fiberMatK9_zero _ _ hd, fiberMatK9_one _ _ hd, sum_zmodList_five]; revert d hd; decide
/-- Action of $\mathrm{Multiplicative}(\mathbb{Z}/9\mathbb{Z})$ on
$\mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/5\mathbb{Z})$ via powers of
$(x, y) \mapsto (-y, x - y)$. -/
abbrev actG₂ : Multiplicative (ZMod 9) →* MulAut (Multiplicative (ZMod 5 × ZMod 5)) :=
  zmodPowHom 9 matOrderThree matOrderThree_pow_nine
/-- First factor $G_2 \cong C_5^2 \rtimes C_9$ of order $225$. -/
abbrev G₂ := MatSemi 9 matOrderThree_pow_nine
/-- Second factor $H_2 \cong C_2$ of order $2$. -/
abbrev H₂ := Multiplicative (ZMod 2)
lemma swapMatCond_nine : SwapMatCond 9 matOrderThree_pow_nine := by decide
/-- Involutive action of $H_2 \cong C_2$ on $G_2$ sending $((x, y), c) \mapsto ((y, x), -c)$. -/
abbrev actK₂ : H₂ →* MulAut G₂ := actMatK swapMatCond_nine
/-- Extension $K_2 = G_2 \rtimes H_2 \cong C_5^2 \rtimes D_{18}$ of order $450$. -/
abbrev K₂ := G₂ ⋊[actK₂] H₂
instance instFiniteG₂ : Finite G₂ := Finite.of_equiv (FlatMatG 9) equivFlatMatG.symm
instance instFiniteK₂ : Finite K₂ := Finite.of_equiv (FlatMatG 9 × ZMod 2) (equivFlatMatK _).symm
private def pairsGH₂ : List (ℕ × ℕ) :=
  [(1, 1), (2, 1), (3, 2), (5, 24), (6, 2), (9, 150), (10, 24), (15, 48), (18, 150), (30, 48)]
private def pairsK₂ : List (ℕ × ℕ) :=
  [(1, 1), (2, 45), (3, 2), (5, 24), (9, 150), (10, 180), (15, 48)]
private lemma orderType_GH₂_lookup :
    ∀ d : ℕ, Monoid.orderType (G₂ × H₂) d = lookupCount pairsGH₂ d := by
  have hmulG := equivFlatMatG_mul (m := 9) (hm := matOrderThree_pow_nine) (by decide)
  have hexpG : ∀ g : G₂, g ^ 90 = 1 := pow_eq_one_of_flatExpCount_eq_length (flatMatG 9)
    equivFlatMatG (by rfl) hmulG (elemsFlatMatG 9) (elemsFlatMatG_spec 9 (by decide)).2 90
    (by rw [sumMatG9 (by decide : 90 ∈ divs90), length_elemsFlatMatG]; decide)
  have hexp90 : ∀ x : G₂ × H₂, x ^ 90 = 1 := fun x ↦ by
    have hh2 : x.2 ^ 2 = 1 := by generalize x.2 = h; revert h; decide
    rw [prod_pow_fst_snd, hexpG x.1, show (90 : ℕ) = 2 * 45 by decide, pow_mul, hh2, one_pow]; rfl
  refine orderType_eq_lookupCount_of_expFn (E := 90) (by decide) hexp90 (fun m ↦ expG₂ m * m.gcd 2)
    (forall_mem_divisors_of_list divs90 (by decide) fun m hm ↦ by
      rw [Monoid.exponentType_prod, exponentType_eq_flatExpCount (flatMatG 9) equivFlatMatG
        (by rfl) hmulG (elemsFlatMatG 9) (elemsFlatMatG_spec 9 (by decide)) m,
        sumMatG9 hm, Monoid.exponentType_multiplicative_zmod 2 m])
    pairsGH₂ (by decide) (forall_mem_divisors_of_list divs90 (by decide) fun m hm ↦ by
      revert m hm; decide)
private lemma orderType_K₂_lookup : ∀ d : ℕ, Monoid.orderType K₂ d = lookupCount pairsK₂ d := by
  have hmulK := equivFlatMatK_mul (hc := swapMatCond_nine)
    (equivFlatMatG_mul (m := 9) (hm := matOrderThree_pow_nine) (by decide))
  have hsK := elemsFlatMatK_spec 9 (elemsFlatMatG_spec 9 (by decide))
  refine orderType_eq_lookupCount_of_expFn (E := 90) (by decide)
    (pow_eq_one_of_flatExpCount_eq_length (flatMatK 9) (equivFlatMatK swapMatCond_nine)
      (by rfl) hmulK (elemsFlatMatK 9) hsK.2 90
      (by rw [sumMatK9 (by decide : 90 ∈ divs90), length_elemsFlatMatK]; decide))
    (fun m ↦ expG₂ m + expK₂One m)
    (forall_mem_divisors_of_list divs90 (by decide) fun m hm ↦ by
      rw [exponentType_eq_flatExpCount (flatMatK 9) (equivFlatMatK swapMatCond_nine)
        (by rfl) hmulK (elemsFlatMatK 9) hsK m, sumMatK9 hm])
    pairsK₂ (by decide) (forall_mem_divisors_of_list divs90 (by decide) fun m hm ↦ by
      revert m hm; decide)
/-- Exact order type of $G_2 \times H_2$ (order $450$). -/
theorem orderType_G₂_prod_H₂ (d : ℕ) : Monoid.orderType (G₂ × H₂) d =
    if d = 1 then 1 else if d = 2 then 1 else if d = 3 then 2 else if d = 5 then 24
    else if d = 6 then 2 else if d = 9 then 150 else if d = 10 then 24
    else if d = 15 then 48 else if d = 18 then 150 else if d = 30 then 48 else 0 :=
  (orderType_GH₂_lookup d).trans (lookupCount_eq_iteChain pairsGH₂ (by decide) d)
/-- Exact order type of $K_2$ (order $450$). -/
theorem orderType_K₂ (d : ℕ) : Monoid.orderType K₂ d =
    if d = 1 then 1 else if d = 2 then 45 else if d = 3 then 2 else if d = 5 then 24
    else if d = 9 then 150 else if d = 10 then 180 else if d = 15 then 48 else 0 :=
  (orderType_K₂_lookup d).trans (lookupCount_eq_iteChain pairsK₂ (by decide) d)
private lemma orderSequence_GH₂ : Group.orderSequence (G₂ × H₂) = expandOrderList pairsGH₂ :=
  orderSequence_eq_expandOrderList pairsGH₂ (by decide) orderType_GH₂_lookup
private lemma orderSequence_K₂ : Group.orderSequence K₂ = expandOrderList pairsK₂ :=
  orderSequence_eq_expandOrderList pairsK₂ (by decide) orderType_K₂_lookup
/-- $\mathrm{os}(G_2 \times H_2)$ weakly dominates $\mathrm{os}(K_2)$. -/
theorem osDominates_G₂_prod_H₂_K₂ : Group.osDominates (G₂ × H₂) K₂ := by
  have hGH : Nat.card (G₂ × H₂) = 450 := by
    rw [Nat.card_prod, Nat.card_congr (equivFlatMatG (m := 9) (hm := matOrderThree_pow_nine))]
    simp
  have hK : Nat.card K₂ = 450 := by rw [Nat.card_congr (equivFlatMatK swapMatCond_nine)]; simp
  let bs : List (ℕ × ℕ × ℕ) :=
    [(1, 1, 1), (1, 2, 2), (2, 3, 2), (24, 5, 2), (2, 6, 2), (16, 9, 2), (2, 9, 3),
     (24, 9, 5), (108, 9, 9), (24, 10, 9), (18, 15, 9), (30, 15, 10), (150, 18, 10),
     (48, 30, 15)]
  have h1 : pairsGH₂ = compressRuns (bs.map fun t ↦ (t.2.1, t.1)) := by decide
  have h2 : pairsK₂ = compressRuns (bs.map fun t ↦ (t.2.2, t.1)) := by decide
  rw [Group.osDominates_def, orderSequence_GH₂, orderSequence_K₂, hGH, hK,
    h1, h2, expandOrderList_compressRuns, expandOrderList_compressRuns]
  exact ⟨rfl, forall₂_runs bs (by decide)⟩
/-- $|M_5(G_2 \times H_2)| = 144$. -/
theorem natCard_dvd_five_G₂_prod_H₂ : Nat.card {x : G₂ × H₂ // 5 ∣ orderOf x} = 144 := by
  rw [natCard_orderOf_eq_countP orderSequence_GH₂ (fun n ↦ 5 ∣ n), countP_expandOrderList]; decide
/-- $|M_5(K_2)| = 252$. -/
theorem natCard_dvd_five_K₂ : Nat.card {x : K₂ // 5 ∣ orderOf x} = 252 := by
  rw [natCard_orderOf_eq_countP orderSequence_K₂ (fun n ↦ 5 ∣ n), countP_expandOrderList]; decide
/-- $\mathrm{os}(G_2 \times H_2)$ does not strongly dominate $\mathrm{os}(K_2)$. -/
private lemma not_osStronglyDominates_G₂_prod_H₂_K₂ : ¬ Group.osStronglyDominates (G₂ × H₂) K₂ :=
  Group.not_osStronglyDominates_of_orderMultipleCount_lt osDominates_G₂_prod_H₂_K₂.1
    (by rw [natCard_dvd_five_G₂_prod_H₂, natCard_dvd_five_K₂]; decide)
end ExamplesOrder150And450
/-! ### 5. Example 3: Order 240 ($G_3 = Q_8 \rtimes D_{10}$, $H_3 = C_3$) -/
section ExampleOrder240
private def quatTauFun : QuaternionGroup 2 → QuaternionGroup 2
  | .a t => .a t | .xa t => .xa (t + 2)
private def quatTau : MulAut (QuaternionGroup 2) :=
  { toFun := quatTauFun, invFun := quatTauFun, left_inv q := by revert q; decide,
    right_inv q := by revert q; decide, map_mul' q₁ q₂ := by revert q₁ q₂; decide }
private lemma quatTau_sq : quatTau ^ 2 = 1 := by ext q; revert q; decide
private def dihedralSign : DihedralGroup 5 →* Multiplicative (ZMod 2) :=
  { toFun := fun | .r _ => 1 | .sr _ => Multiplicative.ofAdd 1,
    map_one' := rfl, map_mul' d₁ d₂ := by revert d₁ d₂; decide }
/-- Action of $D_{10}$ on $Q_8$ sending rotations to $1$ and reflections to the involution
fixing $i$ and negating $j, k$. -/
def actG₃ : DihedralGroup 5 →* MulAut (QuaternionGroup 2) :=
  SemidirectProduct.involutionAction dihedralSign quatTau quatTau_sq
/-- First factor $G_3 = Q_8 \rtimes D_{10}$ of order $80$. -/
abbrev G₃ := QuaternionGroup 2 ⋊[actG₃] DihedralGroup 5
/-- Second factor $H_3 \cong C_3$ of order $3$. -/
abbrev H₃ := Multiplicative (ZMod 3)
private def quatCycleFun : QuaternionGroup 2 → QuaternionGroup 2
  | .a 0 => .a 0 | .a 1 => .xa 0 | .a 2 => .a 2 | .a 3 => .xa 2
  | .xa 0 => .xa 3 | .xa 1 => .a 3 | .xa 2 => .xa 1 | .xa 3 => .a 1
private def quatCycle : MulAut (QuaternionGroup 2) :=
  { toFun := quatCycleFun, invFun q := quatCycleFun (quatCycleFun q),
    left_inv := by decide, right_inv := by decide, map_mul' := by decide }
private def twistG₃Fun : G₃ → G₃
  | ⟨q, .r a⟩ => ⟨quatCycle q, .r a⟩
  | ⟨q, .sr a⟩ => ⟨quatCycle q * QuaternionGroup.xa 3, .sr a⟩
private def twistG₃ : MulAut G₃ :=
  { toFun := twistG₃Fun, invFun g := twistG₃Fun (twistG₃Fun g),
    left_inv g := by rcases g with ⟨q, d⟩; revert q d; decide,
    right_inv g := by rcases g with ⟨q, d⟩; revert q d; decide,
    map_mul' g₁ g₂ := by
      rcases g₁ with ⟨q₁, d₁⟩; rcases g₂ with ⟨q₂, d₂⟩
      rcases d₁ with a₁ | a₁ <;> rcases d₂ with a₂ | a₂ <;> (revert q₁ q₂ a₁ a₂; decide) }
private lemma twistG₃_pow_three : twistG₃ ^ 3 = 1 := by
  have h3 : ∀ g : G₃, twistG₃ (twistG₃ (twistG₃ g)) = g := fun ⟨q, d⟩ ↦ by revert q d; decide
  ext g; exacts [congrArg SemidirectProduct.left (h3 g), congrArg SemidirectProduct.right (h3 g)]
/-- Action of $H_3 \cong C_3$ on $G_3 = Q_8 \rtimes D_{10}$ via the order-$3$ automorphism
cycling $i \mapsto j \mapsto k \mapsto i$. -/
def actK₃ : H₃ →* MulAut G₃ := zmodPowHom 3 twistG₃ twistG₃_pow_three
/-- Extension $K_3 = G_3 \rtimes H_3$ of order $240$. -/
abbrev K₃ := G₃ ⋊[actK₃] H₃
private abbrev FlatG₃ := QuaternionGroup 2 × DihedralGroup 5
private def elemsQuat : List (QuaternionGroup 2) :=
  (zmodList 4).map QuaternionGroup.a ++ (zmodList 4).map QuaternionGroup.xa
private def elemsDih5 : List (DihedralGroup 5) :=
  (zmodList 5).map DihedralGroup.r ++ (zmodList 5).map DihedralGroup.sr
private def elemsFlatG₃ : List FlatG₃ := elemsQuat.flatMap fun q ↦ elemsDih5.map fun d ↦ (q, d)
private lemma elemsFlatG₃_spec : elemsFlatG₃.Nodup ∧ ∀ g : FlatG₃, g ∈ elemsFlatG₃ := by decide
private def flatG₃ : FlatCarrier FlatG₃ :=
  { one := (1, 1),
    mul a b := match a.2 with
      | .r i => (a.1 * b.1, .r i * b.2) | .sr i => (a.1 * quatTauFun b.1, .sr i * b.2) }
private abbrev equivFlatG₃ : G₃ ≃ FlatG₃ := semidirectEquivProd
instance instFiniteG₃ : Finite G₃ := Finite.of_equiv FlatG₃ equivFlatG₃.symm
private lemma equivFlatG₃_mul (g₁ g₂ : G₃) :
    equivFlatG₃ (g₁ * g₂) = flatG₃.mul (equivFlatG₃ g₁) (equivFlatG₃ g₂) := by
  rcases g₁ with ⟨q₁, d₁⟩; rcases g₂ with ⟨q₂, d₂⟩
  cases d₁ with | r a => revert q₁ q₂ a d₂; decide | sr a => revert q₁ q₂ a d₂; decide
private def twistFlatG₃ : FlatG₃ → FlatG₃
  | (q, .r a) => (quatCycleFun q, .r a)
  | (q, .sr a) => (quatCycleFun q * QuaternionGroup.xa 3, .sr a)
private abbrev FlatK₃ := FlatG₃ × ZMod 3
private def elemsFlatK₃ : List FlatK₃ := elemsFlatG₃.flatMap fun g ↦ [(g, 0), (g, 1), (g, 2)]
private lemma elemsFlatK₃_spec : elemsFlatK₃.Nodup ∧ ∀ x : FlatK₃, x ∈ elemsFlatK₃ := by
  refine ⟨List.nodup_flatMap.mpr ⟨fun x _ ↦ by revert x; decide,
    elemsFlatG₃_spec.1.imp fun hne ↦ List.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩, fun ⟨g, c⟩ ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
    rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with h | h | h <;> exact hne (Prod.mk.inj h).1
  · refine List.mem_flatMap.mpr ⟨g, elemsFlatG₃_spec.2 g, ?_⟩
    rcases (by revert c; decide : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> simp
private def flatK₃ : FlatCarrier FlatK₃ :=
  { one := (flatG₃.one, 0),
    mul a b := match a.2.val with
      | 0 => (flatG₃.mul a.1 b.1, b.2) | 1 => (flatG₃.mul a.1 (twistFlatG₃ b.1), 1 + b.2)
      | _ => (flatG₃.mul a.1 (twistFlatG₃ (twistFlatG₃ b.1)), 2 + b.2) }
private def equivFlatK₃ : K₃ ≃ FlatK₃ :=
  { toFun k := (equivFlatG₃ k.left, Multiplicative.toAdd k.right),
    invFun p := ⟨equivFlatG₃.symm p.1, Multiplicative.ofAdd p.2⟩,
    left_inv k := by rcases k with ⟨g, h⟩; rfl, right_inv p := by rcases p with ⟨g, h⟩; rfl }
instance instFiniteK₃ : Finite K₃ := Finite.of_equiv FlatK₃ equivFlatK₃.symm
private lemma flatExpCount_elemsFlatG₃ (d : ℕ) :
    flatExpCount flatG₃ elemsFlatG₃ d =
      (elemsQuat.map fun q ↦ flatExpCount flatG₃ (elemsDih5.map fun x ↦ (q, x)) d).sum := by
  rw [elemsFlatG₃, flatExpCount_flatMap]
private lemma flatExpCount_elemsFlatK₃ (d : ℕ) :
    flatExpCount flatK₃ elemsFlatK₃ d =
      (elemsQuat.map fun q ↦ flatExpCount flatK₃ (elemsDih5.map fun x ↦ ((q, x), 0)) d).sum +
      (elemsQuat.map fun q ↦ flatExpCount flatK₃ (elemsDih5.map fun x ↦ ((q, x), 1)) d).sum +
      (elemsQuat.map fun q ↦ flatExpCount flatK₃ (elemsDih5.map fun x ↦ ((q, x), 2)) d).sum := by
  have h0 : ∀ c : ZMod 3, flatExpCount flatK₃ (elemsFlatG₃.map (·, c)) d =
      (elemsQuat.map fun q ↦ flatExpCount flatK₃ (elemsDih5.map fun x ↦ ((q, x), c)) d).sum :=
    fun c ↦ by rw [elemsFlatG₃, List.map_flatMap, flatExpCount_flatMap]; rfl
  rw [elemsFlatK₃, flatExpCount_flatMap_cons, flatExpCount_flatMap_cons,
    flatExpCount_flatMap_singleton, ← add_assoc, h0 0, h0 1, h0 2]
private lemma twistG₃_zmodPow (c : H₃) (g : G₃) :
    equivFlatG₃ (actK₃ c g) = match (Multiplicative.toAdd c).val with
      | 0 => equivFlatG₃ g | 1 => twistFlatG₃ (equivFlatG₃ g)
      | _ => twistFlatG₃ (twistFlatG₃ (equivFlatG₃ g)) := by
  generalize ha : Multiplicative.toAdd c = a
  have hc : c = Multiplicative.ofAdd a := by rw [← ha]; rfl
  rw [hc]; clear ha
  have ha_cases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases ha_cases a with rfl | rfl | rfl <;> (rcases g with ⟨q, d⟩; revert q d; decide)
private lemma equivFlatK₃_mul (k₁ k₂ : K₃) :
    equivFlatK₃ (k₁ * k₂) = flatK₃.mul (equivFlatK₃ k₁) (equivFlatK₃ k₂) := by
  rcases k₁ with ⟨g₁, c₁⟩; rcases k₂ with ⟨g₂, c₂⟩
  have h1 : equivFlatK₃ (⟨g₁, c₁⟩ * ⟨g₂, c₂⟩ : K₃) =
      (equivFlatG₃ (g₁ * actK₃ c₁ g₂), Multiplicative.toAdd (c₁ * c₂)) := rfl
  rw [h1, equivFlatG₃_mul, twistG₃_zmodPow]; simp only [equivFlatK₃, flatK₃, toAdd_mul]
  generalize ha₁ : Multiplicative.toAdd c₁ = a₁
  have hv0 : (0 : ZMod 3).val = 0 := rfl; have hv1 : (1 : ZMod 3).val = 1 := rfl
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  have ha_cases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases ha_cases a₁ with rfl | rfl | rfl <;> simp [ha₁, hv0, hv1, hv2]
private abbrev divs60 : List ℕ := [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60]
private def pairsGH₃ : List (ℕ × ℕ) :=
  [(1, 1), (2, 31), (3, 2), (4, 16), (5, 4), (6, 62), (10, 4), (12, 32), (15, 8), (20, 24),
   (30, 8), (60, 48)]
private def pairsK₃ : List (ℕ × ℕ) :=
  [(1, 1), (2, 31), (3, 8), (4, 16), (5, 4), (6, 8), (10, 4), (12, 80), (15, 32), (20, 24),
   (30, 32)]
private lemma pow_twenty_G₃ (g : G₃) : g ^ 20 = 1 := by
  apply equivFlatG₃.injective; rw [flatPow_equiv flatG₃ equivFlatG₃ (by rfl) equivFlatG₃_mul]
  generalize equivFlatG₃ g = p; revert p; decide
private lemma orderType_GH₃_lookup :
    ∀ d : ℕ, Monoid.orderType (G₃ × H₃) d = lookupCount pairsGH₃ d := by
  have hexp60 : ∀ x : G₃ × H₃, x ^ 60 = 1 := fun x ↦ by
    have h1 : (x ^ 20) ^ 3 = (1, 1) := Prod.ext
      (by change (x.1 ^ 20) ^ 3 = 1; rw [pow_twenty_G₃, one_pow])
      (by change (x.2 ^ 20) ^ 3 = 1; have hr : ∀ h : H₃, h ^ 3 = 1 := by decide
          rw [← pow_mul, show 20 * 3 = 3 * 20 from rfl, pow_mul, hr, one_pow])
    rw [show (60 : ℕ) = 20 * 3 from rfl, pow_mul]; exact h1
  refine orderType_eq_lookupCount_of_expFn (E := 60) (by decide) hexp60
    (fun m ↦ flatExpCount flatG₃ elemsFlatG₃ m * Monoid.exponentType H₃ m)
    (fun m _ ↦ by rw [Monoid.exponentType_prod, exponentType_eq_flatExpCount flatG₃ equivFlatG₃
      (by rfl) equivFlatG₃_mul elemsFlatG₃ elemsFlatG₃_spec]) pairsGH₃ (by decide)
    (forall_mem_divisors_of_list divs60 (by decide) fun m hm ↦ by
      rw [Monoid.exponentType_multiplicative_zmod 3 m, flatExpCount_elemsFlatG₃]
      revert m hm; decide)
private lemma orderType_K₃_lookup : ∀ d : ℕ, Monoid.orderType K₃ d = lookupCount pairsK₃ d := by
  have hexp60 : ∀ k : K₃, k ^ 60 = 1 := fun k ↦ by
    have h3_right : (k ^ 3).right = 1 := by
      have hr : ∀ h : H₃, h ^ 3 = 1 := fun h ↦ by change ZMod 3 at h; fin_cases h <;> decide
      rw [SemidirectProduct.pow_right, hr]
    rw [show (60 : ℕ) = 3 * 20 from rfl, pow_mul,
      (SemidirectProduct.ext rfl h3_right : k ^ 3 = SemidirectProduct.inl (k ^ 3).left),
      ← map_pow, pow_twenty_G₃, map_one]
  refine orderType_eq_lookupCount_of_expFn (E := 60) (by decide) hexp60
    (flatExpCount flatK₃ elemsFlatK₃) (fun m _ ↦ exponentType_eq_flatExpCount flatK₃ equivFlatK₃
      (by rfl) equivFlatK₃_mul elemsFlatK₃ elemsFlatK₃_spec m) pairsK₃ (by decide)
    (forall_mem_divisors_of_list divs60 (by decide) fun m hm ↦ by
      rw [flatExpCount_elemsFlatK₃]; revert m hm; decide)
/-- Exact order type of $G_3 \times H_3$ (order $240$). -/
theorem orderType_G₃_prod_H₃ (d : ℕ) :
    Monoid.orderType (G₃ × H₃) d =
      if d = 1 then 1 else if d = 2 then 31 else if d = 3 then 2 else if d = 4 then 16
      else if d = 5 then 4 else if d = 6 then 62 else if d = 10 then 4 else if d = 12 then 32
      else if d = 15 then 8 else if d = 20 then 24 else if d = 30 then 8
      else if d = 60 then 48 else 0 :=
  (orderType_GH₃_lookup d).trans (lookupCount_eq_iteChain pairsGH₃ (by decide) d)
/-- Exact order type of $K_3$ (order $240$). -/
theorem orderType_K₃ (d : ℕ) :
    Monoid.orderType K₃ d =
      if d = 1 then 1 else if d = 2 then 31 else if d = 3 then 8 else if d = 4 then 16
      else if d = 5 then 4 else if d = 6 then 8 else if d = 10 then 4 else if d = 12 then 80
      else if d = 15 then 32 else if d = 20 then 24 else if d = 30 then 32 else 0 :=
  (orderType_K₃_lookup d).trans (lookupCount_eq_iteChain pairsK₃ (by decide) d)
private lemma orderSequence_GH₃ : Group.orderSequence (G₃ × H₃) = expandOrderList pairsGH₃ :=
  orderSequence_eq_expandOrderList pairsGH₃ (by decide) orderType_GH₃_lookup
private lemma orderSequence_K₃ : Group.orderSequence K₃ = expandOrderList pairsK₃ :=
  orderSequence_eq_expandOrderList pairsK₃ (by decide) orderType_K₃_lookup
/-- $\mathrm{os}(G_3 \times H_3)$ does not weakly dominate $\mathrm{os}(K_3)$. -/
theorem not_osDominates_G₃_prod_H₃_K₃ : ¬ Group.osDominates (G₃ × H₃) K₃ := fun h ↦
  absurd (by simpa [orderSequence_GH₃, orderSequence_K₃, countP_expandOrderList] using
    forall₂_ge_countP_ge h.2 12) (by decide)
/-- $\mathrm{os}(G_3 \times H_3)$ does not strongly dominate $\mathrm{os}(K_3)$. -/
private lemma not_osStronglyDominates_G₃_prod_H₃_K₃ : ¬ Group.osStronglyDominates (G₃ × H₃) K₃ :=
  Group.not_osStronglyDominates_of_not_osDominates not_osDominates_G₃_prod_H₃_K₃
/-- For every divisor $d \mid 240$, $|M_d(K_3)| \le |M_d(G_3 \times H_3)|$. -/
theorem forall_dvd_natCard_le_G₃_H₃_K₃ : ∀ d : ℕ, d ∣ 240 →
    Nat.card {x : K₃ // d ∣ orderOf x} ≤ Nat.card {y : G₃ × H₃ // d ∣ orderOf y} := by
  intro d hd; rw [natCard_orderOf_eq_countP orderSequence_K₃ (fun n ↦ d ∣ n),
    natCard_orderOf_eq_countP orderSequence_GH₃ (fun n ↦ d ∣ n),
    countP_expandOrderList, countP_expandOrderList]
  apply forall_mem_divisors_of_list'
    [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 20, 24, 30, 40, 48, 60, 80, 120, 240]
    (by decide) d (Nat.mem_divisors.mpr ⟨hd, by decide⟩)
  decide
end ExampleOrder240
/-! ### 6. Example 4: Order 600 ($G_4 = \mathbb{F}_{25} \rtimes C_3$, $H_4 = C_2 \times C_4$) -/
section ExampleOrder600
lemma five_prime : Fact (Nat.Prime 5) := ⟨by decide⟩
attribute [local instance] five_prime
private abbrev F25 := ZMod 5 × ZMod 5
private structure F25Box where val : F25 deriving DecidableEq
private def equivF25Box : F25Box ≃ F25 :=
  { toFun := F25Box.val, invFun := F25Box.mk, left_inv _ := rfl, right_inv _ := rfl }
private instance instFintypeF25Box : Fintype F25Box := Fintype.ofEquiv F25 equivF25Box.symm
private instance instZeroF25Box : Zero F25Box := ⟨⟨(0, 0)⟩⟩
private instance instOneF25Box : One F25Box := ⟨⟨(1, 0)⟩⟩
private instance instAddF25Box : Add F25Box := ⟨fun x y ↦ ⟨(x.val.1 + y.val.1, x.val.2 + y.val.2)⟩⟩
private instance instNegF25Box : Neg F25Box := ⟨fun x ↦ ⟨(-x.val.1, -x.val.2)⟩⟩
private instance instMulF25Box : Mul F25Box :=
  ⟨fun x y ↦ ⟨(x.val.1 * y.val.1 + 2 * x.val.2 * y.val.2, x.val.1 * y.val.2 + x.val.2 * y.val.1)⟩⟩
private lemma f25Box_mk_eq {x y : F25Box} (h1 : x.val.1 = y.val.1) (h2 : x.val.2 = y.val.2) :
    x = y := congrArg F25Box.mk (Prod.ext h1 h2)
private lemma f25Box_hmul (x y : F25Box) : x * y =
    ⟨(x.val.1 * y.val.1 + 2 * x.val.2 * y.val.2, x.val.1 * y.val.2 + x.val.2 * y.val.1)⟩ := rfl
private lemma f25Box_hadd (x y : F25Box) : x + y = ⟨(x.val.1 + y.val.1, x.val.2 + y.val.2)⟩ := rfl
private instance instCommRingF25Box : CommRing F25Box :=
  { mul := instMulF25Box.mul, add := instAddF25Box.add, zero := instZeroF25Box.zero,
    one := instOneF25Box.one, neg := instNegF25Box.neg, nsmul := nsmulRec, zsmul := zsmulRec,
    npow := npowRec, add_assoc _ _ _ := f25Box_mk_eq (add_assoc _ _ _) (add_assoc _ _ _),
    zero_add _ := f25Box_mk_eq (zero_add _) (zero_add _),
    add_zero _ := f25Box_mk_eq (add_zero _) (add_zero _),
    neg_add_cancel _ := f25Box_mk_eq (neg_add_cancel _) (neg_add_cancel _),
    add_comm _ _ := f25Box_mk_eq (add_comm _ _) (add_comm _ _),
    mul_assoc _ _ _ := f25Box_mk_eq (by simp [f25Box_hmul]; ring) (by simp [f25Box_hmul]; ring),
    one_mul := by decide, mul_one := by decide,
    left_distrib _ _ _ := f25Box_mk_eq
      (by simp [f25Box_hmul, f25Box_hadd]; ring) (by simp [f25Box_hmul, f25Box_hadd]; ring),
    right_distrib _ _ _ := f25Box_mk_eq
      (by simp [f25Box_hmul, f25Box_hadd]; ring) (by simp [f25Box_hmul, f25Box_hadd]; ring),
    zero_mul := by decide, mul_zero := by decide,
    mul_comm _ _ := f25Box_mk_eq (by simp [f25Box_hmul]; ring) (by simp [f25Box_hmul]; ring) }
private instance instInvF25Box : Inv F25Box :=
  ⟨fun x ↦ let n := x.val.1 * x.val.1 - 2 * x.val.2 * x.val.2; let d := n * n * n
   ⟨(x.val.1 * d, -x.val.2 * d)⟩⟩
private instance instFieldF25Box : Field F25Box :=
  { toCommRing := instCommRingF25Box, exists_pair_ne := ⟨⟨(0, 0)⟩, ⟨(1, 0)⟩, by decide⟩,
    inv := instInvF25Box.inv, mul_inv_cancel := by decide, inv_zero := by decide,
    nnqsmul := _, qsmul := _ }
private instance instAlgebraF25Box : Algebra (ZMod 5) F25Box :=
  { algebraMap := ({ toFun r := ⟨(r, 0)⟩, map_one' := rfl, map_mul' a b := by revert a b; decide
                     map_zero' := rfl, map_add' a b := by revert a b; decide } : ZMod 5 →+* F25Box),
    commutes' _ _ := mul_comm _ _, smul_def' r x := by revert r x; decide,
    smul r x := ⟨(r * x.val.1, r * x.val.2)⟩ }
private noncomputable def gf25RingEquivF25 : GaloisField 5 2 ≃+* F25Box :=
  (GaloisField.algEquivGaloisFieldOfFintype 5 2 (K := F25Box) (by decide)).symm.toRingEquiv
private lemma gf25_equiv_map_zero : gf25RingEquivF25 0 = 0 := RingEquiv.map_zero gf25RingEquivF25
private lemma gf25_equiv_map_two : gf25RingEquivF25 2 = 2 := by
  have h2 : (2 : GaloisField 5 2) = 1 + 1 := one_add_one_eq_two.symm
  rw [h2, RingEquiv.map_add, RingEquiv.map_one, one_add_one_eq_two]
private lemma gf25_equiv_map_pow (x : GaloisField 5 2) (k : ℕ) :
    gf25RingEquivF25 (x ^ k) = gf25RingEquivF25 x ^ k := map_pow gf25RingEquivF25 x k
private lemma gf25_symm_map_pow (x : F25Box) (k : ℕ) :
    gf25RingEquivF25.symm (x ^ k) = gf25RingEquivF25.symm x ^ k := map_pow gf25RingEquivF25.symm x k
private def omegaF25 : F25Box := ⟨(2, 2)⟩
private lemma omegaF25_pow_three : omegaF25 ^ 3 = 1 := by decide
private lemma omegaF25_pow_five : omegaF25 ^ 5 * omegaF25 = 1 := by decide
/-- Element of order $3$ in $(\mathbb{F}_{25})^\times$. -/
noncomputable def omegaGF25 : GaloisField 5 2 := gf25RingEquivF25.symm omegaF25
private lemma omegaGF25_pow_three : omegaGF25 ^ 3 = 1 :=
  show gf25RingEquivF25.symm omegaF25 ^ 3 = 1 by
    rw [← gf25_symm_map_pow, omegaF25_pow_three, RingEquiv.map_one]
private lemma omegaGF25_pow_five : omegaGF25 ^ 5 * omegaGF25 = 1 :=
  show gf25RingEquivF25.symm omegaF25 ^ 5 * gf25RingEquivF25.symm omegaF25 = 1 by
    rw [← gf25_symm_map_pow, ← RingEquiv.map_mul, omegaF25_pow_five, RingEquiv.map_one]
private lemma omegaGF25_ne_zero : omegaGF25 ≠ 0 := fun h ↦
  one_ne_zero (omegaGF25_pow_three ▸ (by rw [h]; exact zero_pow (by decide) : omegaGF25 ^ 3 = 0))
private noncomputable def mulOmegaGF25 : MulAut (Multiplicative (GaloisField 5 2)) where
  toFun v := Multiplicative.ofAdd (omegaGF25 * Multiplicative.toAdd v)
  invFun v := Multiplicative.ofAdd (omegaGF25⁻¹ * Multiplicative.toAdd v)
  left_inv v := Multiplicative.toAdd.injective (by simp [inv_mul_cancel_left₀ omegaGF25_ne_zero])
  right_inv v := Multiplicative.toAdd.injective (by simp [mul_inv_cancel_left₀ omegaGF25_ne_zero])
  map_mul' u v := Multiplicative.toAdd.injective (by simp [toAdd_mul, mul_add])
private lemma mulOmegaGF25_pow_apply (k : ℕ) (v : Multiplicative (GaloisField 5 2)) :
    Multiplicative.toAdd ((mulOmegaGF25 ^ k) v) = omegaGF25 ^ k * Multiplicative.toAdd v := by
  induction k with | zero => simp | succ k ih =>
    rw [pow_succ', MulAut.mul_apply]; change omegaGF25 * Multiplicative.toAdd _ = _
    rw [ih, pow_succ', mul_assoc]
private lemma mulOmegaGF25_pow_three : mulOmegaGF25 ^ 3 = 1 := by
  ext v; apply Multiplicative.toAdd.injective
  have h := mulOmegaGF25_pow_apply 3 v; rw [omegaGF25_pow_three, one_mul] at h; exact h
/-- Action of $\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$ on
$\mathrm{Multiplicative}(\mathbb{F}_{25})$ via multiplication by powers of $\omega$. -/
noncomputable def actG₄ : Multiplicative (ZMod 3) →* MulAut (Multiplicative (GaloisField 5 2)) :=
  zmodPowHom 3 mulOmegaGF25 mulOmegaGF25_pow_three
/-- First factor $G_4 \cong \mathbb{F}_{25} \rtimes C_3$ of order $75$. -/
abbrev G₄ := Multiplicative (GaloisField 5 2) ⋊[actG₄] Multiplicative (ZMod 3)
/-- Second factor $H_4 \cong C_2 \times C_4$ of order $8$. -/
abbrev H₄ := Multiplicative (ZMod 2 × ZMod 4)
private lemma f25Box_pow_five (x : F25Box) : x ^ 5 = ⟨(x.val.1, -x.val.2)⟩ := by revert x; decide
private lemma gf25_pow_twentyfive (v : GaloisField 5 2) : v ^ 25 = v := by
  apply gf25RingEquivF25.injective
  rw [show (25 : ℕ) = 5 * 5 from rfl, pow_mul, gf25_equiv_map_pow, gf25_equiv_map_pow,
    f25Box_pow_five, f25Box_pow_five]; exact f25Box_mk_eq rfl (neg_neg _)
private lemma gf25_frob_add (u v : GaloisField 5 2) : (u + v) ^ 5 = u ^ 5 + v ^ 5 := by
  apply gf25RingEquivF25.injective
  simp only [RingEquiv.map_add, gf25_equiv_map_pow, f25Box_pow_five]
  exact f25Box_mk_eq rfl (neg_add _ _)
private lemma gf25_two_pow_four : (2 : GaloisField 5 2) ^ 4 = 1 := by
  apply gf25RingEquivF25.injective; have h2 : (2 : F25Box) = ⟨(2, 0)⟩ := by decide
  rw [gf25_equiv_map_pow, gf25_equiv_map_two, RingEquiv.map_one, h2]; decide
private noncomputable def frobStepGF25 (a : ZMod 2) (u : ZMod 4) (v : GaloisField 5 2) :
    GaloisField 5 2 := (2 : GaloisField 5 2) ^ u.val * v ^ (5 ^ a.val)
private lemma frobStepGF25_add (a : ZMod 2) (u : ZMod 4) (v₁ v₂ : GaloisField 5 2) :
    frobStepGF25 a u (v₁ + v₂) = frobStepGF25 a u v₁ + frobStepGF25 a u v₂ := by
  have ha0 : (0 : ZMod 2).val = 0 := rfl; have ha1 : (1 : ZMod 2).val = 1 := rfl
  rcases (by revert a; decide : a = 0 ∨ a = 1) with rfl | rfl
  · simp [frobStepGF25, ha0, mul_add]
  · simp [frobStepGF25, ha1, gf25_frob_add, mul_add]
private lemma frobStepGF25_comp :
    ∀ (a₁ a₂ : ZMod 2) (u₁ u₂ : ZMod 4) (v : GaloisField 5 2),
      frobStepGF25 a₁ u₁ (frobStepGF25 a₂ u₂ v) = frobStepGF25 (a₁ + a₂) (u₁ + u₂) v := by
  have ha_case : ∀ x y : ZMod 2,
      x.val + y.val = (x + y).val ∨ x.val + y.val = (x + y).val + 2 := by decide
  have hexp2_all : ∀ (x : ZMod 2) (y₁ y₂ : ZMod 4),
      (y₁.val + y₂.val * 5 ^ x.val) % 4 = (y₁ + y₂).val := by decide
  intro a₁ a₂ u₁ u₂ v
  have htwo_pow : ∀ k : ℕ, (2 : GaloisField 5 2) ^ k = (2 : GaloisField 5 2) ^ (k % 4) := fun k ↦ by
    conv_lhs => rw [← Nat.mod_add_div k 4]
    rw [pow_add, pow_mul, gf25_two_pow_four, one_pow, mul_one]
  have hv_exp : v ^ (5 ^ a₂.val * 5 ^ a₁.val) = v ^ (5 ^ (a₁ + a₂).val) := by
    rw [Nat.mul_comm, ← pow_add]
    rcases ha_case a₁ a₂ with h | h
    · rw [h]
    · rw [h, pow_add, pow_mul, show (5 : ℕ) ^ 2 = 25 by decide, gf25_pow_twentyfive]
  calc frobStepGF25 a₁ u₁ (frobStepGF25 a₂ u₂ v)
      = (2 : GaloisField 5 2) ^ (u₁.val + u₂.val * 5 ^ a₁.val) *
          v ^ (5 ^ a₂.val * 5 ^ a₁.val) := by
        simp only [frobStepGF25, mul_pow, ← pow_mul, pow_add, mul_assoc]
    _ = frobStepGF25 (a₁ + a₂) (u₁ + u₂) v := by rw [htwo_pow, hexp2_all, hv_exp]; rfl
private lemma frobStepGF25_omega :
    ∀ (a : ZMod 2) (u : ZMod 4) (c : ZMod 3) (v : GaloisField 5 2),
      frobStepGF25 a u (omegaGF25 ^ c.val * v) =
        omegaGF25 ^ (if a = 0 then c else -c).val * frobStepGF25 a u v := by
  intro a _ c v; simp only [frobStepGF25]
  have h5 : omegaGF25 ^ 5 = omegaGF25 ^ 2 := by
    rw [show omegaGF25 ^ 5 = omegaGF25 ^ 3 * omegaGF25 ^ 2 by ring, omegaGF25_pow_three, one_mul]
  have h10 : omegaGF25 ^ 10 = omegaGF25 := by
    rw [show omegaGF25 ^ 10 = (omegaGF25 ^ 3) ^ 3 * omegaGF25 by ring, omegaGF25_pow_three]; simp
  have h25 : (2 : ℕ) * 5 = 10 := rfl
  have hv0 : (0 : ZMod 3).val = 0 := rfl; have hv1 : (1 : ZMod 3).val = 1 := rfl
  have hv2 : (2 : ZMod 3).val = 2 := rfl; have hn0 : (-0 : ZMod 3).val = 0 := rfl
  have hn1 : (-1 : ZMod 3).val = 2 := rfl; have hn2 : (-2 : ZMod 3).val = 1 := rfl
  have ha0 : (0 : ZMod 2).val = 0 := rfl; have ha1 : (1 : ZMod 2).val = 1 := rfl
  rcases (by revert a; decide : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by revert c; decide : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    simp only [↓reduceIte, one_ne_zero, hv0, hv1, hv2, hn0, hn1, hn2, ha0, ha1,
      one_mul, pow_zero, pow_one, mul_pow, ← pow_mul, h25, h5, h10, mul_left_comm]
/-- Action of $H_4 \cong C_2 \times C_4$ on $G_4 \cong \mathbb{F}_{25} \rtimes C_3$. -/
noncomputable def actK₄ : H₄ →* MulAut G₄ where
  toFun h :=
    let au := Multiplicative.toAdd h; let sgn : ZMod 3 := if au.1 = 0 then 1 else -1
    have hsgn : sgn * sgn = 1 := by
      dsimp [sgn]; generalize (Multiplicative.toAdd h).1 = a
      rcases (by revert a; decide : a = 0 ∨ a = 1) with rfl | rfl <;> decide
    { toFun g := ⟨Multiplicative.ofAdd (frobStepGF25 au.1 au.2 (Multiplicative.toAdd g.left)),
        Multiplicative.ofAdd (sgn * Multiplicative.toAdd g.right)⟩,
      invFun g :=
        ⟨Multiplicative.ofAdd (frobStepGF25 (-au.1) (-au.2) (Multiplicative.toAdd g.left)),
         Multiplicative.ofAdd (sgn * Multiplicative.toAdd g.right)⟩,
      left_inv g := SemidirectProduct.ext (Multiplicative.toAdd.injective (by
          dsimp; rw [frobStepGF25_comp, neg_add_cancel, neg_add_cancel]; simp [frobStepGF25]))
        (Multiplicative.toAdd.injective (by dsimp; rw [← mul_assoc, hsgn, one_mul])),
      right_inv g := SemidirectProduct.ext (Multiplicative.toAdd.injective (by
          dsimp; rw [frobStepGF25_comp, add_neg_cancel, add_neg_cancel]; simp [frobStepGF25]))
        (Multiplicative.toAdd.injective (by dsimp; rw [← mul_assoc, hsgn, one_mul])),
      map_mul' g₁ g₂ := SemidirectProduct.ext (Multiplicative.toAdd.injective (by
          dsimp
          have hact1 : actG₄ g₁.right g₂.left =
              (mulOmegaGF25 ^ (Multiplicative.toAdd g₁.right).val) g₂.left := rfl
          have hact2 : ∀ (c : ZMod 3) (w : GaloisField 5 2),
              actG₄ (Multiplicative.ofAdd c) (Multiplicative.ofAdd w) =
                (mulOmegaGF25 ^ c.val) (Multiplicative.ofAdd w) := fun _ _ ↦ rfl
          rw [hact1, hact2, mulOmegaGF25_pow_apply, mulOmegaGF25_pow_apply,
            frobStepGF25_add, frobStepGF25_omega]
          congr 2; dsimp [sgn]; generalize (Multiplicative.toAdd h).1 = a
          rcases (by revert a; decide : a = 0 ∨ a = 1) with rfl | rfl <;> simp [one_ne_zero]))
        (Multiplicative.toAdd.injective (by simp [toAdd_mul, mul_add])) }
  map_one' := by ext g <;> apply Multiplicative.toAdd.injective <;> simp [frobStepGF25]
  map_mul' h₁ h₂ := by
    ext g
    · exact Multiplicative.toAdd.injective
        (by simp [MulAut.mul_apply, toAdd_mul, frobStepGF25_comp])
    · apply Multiplicative.toAdd.injective; dsimp; have h11 : (1 : ZMod 2) + 1 = 0 := rfl
      have ha₁ : (Multiplicative.toAdd h₁).1 = 0 ∨ (Multiplicative.toAdd h₁).1 = 1 := by
        generalize (Multiplicative.toAdd h₁).1 = x; revert x; decide
      have ha₂ : (Multiplicative.toAdd h₂).1 = 0 ∨ (Multiplicative.toAdd h₂).1 = 1 := by
        generalize (Multiplicative.toAdd h₂).1 = x; revert x; decide
      rcases ha₁ with h1 | h1 <;> rcases ha₂ with h2 | h2 <;> simp [h1, h2, h11, one_ne_zero]
/-- Extension $K_4 = G_4 \rtimes H_4 \cong C_5^2 \rtimes (C_4 \times S_3)$ of order $600$. -/
abbrev K₄ := G₄ ⋊[actK₄] H₄
private abbrev FlatG₄ := F25 × ZMod 3
private def elemsF25 : List F25 := (zmodList 5).flatMap fun a ↦ (zmodList 5).map fun b ↦ (a, b)
private def elemsFlatG₄ : List FlatG₄ := elemsF25.flatMap fun x ↦ [(x, 0), (x, 1), (x, 2)]
private lemma elemsFlatG₄_spec : elemsFlatG₄.Nodup ∧ ∀ x : FlatG₄, x ∈ elemsFlatG₄ := by decide
private def mulOmegaPowF25 (c : ZMod 3) (x : F25) : F25 := match c.val with
  | 0 => x | 1 => (2 * x.1 + 4 * x.2, 2 * x.1 + 2 * x.2) | _ => (2 * x.1 + x.2, 3 * x.1 + 2 * x.2)
private lemma mulOmegaPowF25_eq (c : ZMod 3) (x : F25) :
    mulOmegaPowF25 c x = (omegaF25 ^ c.val * ⟨x⟩).val := by revert c x; decide
private def flatG₄ : FlatCarrier FlatG₄ :=
  { one := ((0, 0), 0), mul a b := (a.1 + mulOmegaPowF25 a.2 b.1, a.2 + b.2) }
private noncomputable def equivFlatG₄ : G₄ ≃ FlatG₄ :=
  { toFun g := ((gf25RingEquivF25 (Multiplicative.toAdd g.left)).val, Multiplicative.toAdd g.right),
    invFun p := ⟨Multiplicative.ofAdd (gf25RingEquivF25.symm ⟨p.1⟩), Multiplicative.ofAdd p.2⟩,
    left_inv g := SemidirectProduct.ext (Multiplicative.toAdd.injective
      (gf25RingEquivF25.symm_apply_apply (Multiplicative.toAdd g.left))) rfl,
    right_inv p := by rcases p with ⟨x, c⟩; simp }
instance instFiniteG₄ : Finite G₄ := Finite.of_equiv FlatG₄ equivFlatG₄.symm
private lemma equivFlatG₄_one : equivFlatG₄ 1 = flatG₄.one := by
  change ((gf25RingEquivF25 0).val, (0 : ZMod 3)) = ((0, 0), 0); rw [gf25_equiv_map_zero]; rfl
private lemma gf25RingEquivF25_omega : gf25RingEquivF25 omegaGF25 = omegaF25 :=
  gf25RingEquivF25.apply_symm_apply omegaF25
private lemma equivFlatG₄_mul (g₁ g₂ : G₄) :
    equivFlatG₄ (g₁ * g₂) = flatG₄.mul (equivFlatG₄ g₁) (equivFlatG₄ g₂) := by
  rcases g₁ with ⟨v₁, c₁⟩; rcases g₂ with ⟨v₂, c₂⟩
  have hact : Multiplicative.toAdd (actG₄ c₁ v₂) =
      omegaGF25 ^ (Multiplicative.toAdd c₁).val * Multiplicative.toAdd v₂ := by
    have h0 : actG₄ c₁ v₂ = (mulOmegaGF25 ^ (Multiplicative.toAdd c₁).val) v₂ := rfl
    rw [h0, mulOmegaGF25_pow_apply]
  have h1 : equivFlatG₄ (⟨v₁, c₁⟩ * ⟨v₂, c₂⟩ : G₄) =
      ((gf25RingEquivF25 (Multiplicative.toAdd v₁ +
        omegaGF25 ^ (Multiplicative.toAdd c₁).val * Multiplicative.toAdd v₂)).val,
       Multiplicative.toAdd c₁ + Multiplicative.toAdd c₂) := by
    change ((gf25RingEquivF25 (Multiplicative.toAdd (v₁ * actG₄ c₁ v₂))).val,
      Multiplicative.toAdd (c₁ * c₂)) = _
    rw [toAdd_mul, toAdd_mul, hact]
  rw [h1]; simp only [equivFlatG₄, flatG₄, Equiv.coe_fn_mk, RingEquiv.map_add, RingEquiv.map_mul,
    gf25_equiv_map_pow, gf25RingEquivF25_omega, mulOmegaPowF25_eq]; rfl
private def frobStepF25 (a : ZMod 2) (u : ZMod 4) (x : F25) : F25 :=
  let c : ZMod 5 := match u.val with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 3
  (c * x.1, if a = 0 then c * x.2 else -c * x.2)
private lemma frobStepF25_eq (a : ZMod 2) (u : ZMod 4) (x : F25) :
    frobStepF25 a u x = ((2 : F25Box) ^ u.val * (⟨x⟩ : F25Box) ^ (5 ^ a.val)).val := by
  revert a u x; decide
private lemma gf25RingEquivF25_frob (a : ZMod 2) (u : ZMod 4) (w : GaloisField 5 2) :
    (gf25RingEquivF25 (frobStepGF25 a u w)).val = frobStepF25 a u (gf25RingEquivF25 w).val := by
  simp only [frobStepGF25, RingEquiv.map_mul, gf25_equiv_map_pow, gf25_equiv_map_two,
    frobStepF25_eq]
private def flatH₄ : FlatCarrier (ZMod 2 × ZMod 4) :=
  { one := (0, 0), mul a b := (a.1 + b.1, a.2 + b.2) }
private def elemsFlatH₄ : List (ZMod 2 × ZMod 4) :=
  (zmodList 2).flatMap fun a ↦ (zmodList 4).map fun u ↦ (a, u)
private lemma elemsFlatH₄_spec : elemsFlatH₄.Nodup ∧ ∀ h : ZMod 2 × ZMod 4, h ∈ elemsFlatH₄ := by
  decide
private abbrev FlatK₄ := FlatG₄ × ZMod 2 × ZMod 4
private def elemsFlatK₄ : List FlatK₄ :=
  elemsFlatG₄.flatMap fun g ↦ elemsFlatH₄.map fun h ↦ (g, h.1, h.2)
private lemma elemsFlatK₄_spec : elemsFlatK₄.Nodup ∧ ∀ x : FlatK₄, x ∈ elemsFlatK₄ := by
  refine ⟨List.nodup_flatMap.mpr ⟨fun _ _ ↦ elemsFlatH₄_spec.1.map fun h₁ h₂ heq ↦ ?_,
    elemsFlatG₄_spec.1.imp fun hne ↦ List.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩,
    fun ⟨g, a, u⟩ ↦ List.mem_flatMap.mpr ⟨g, elemsFlatG₄_spec.2 g,
      List.mem_map.mpr ⟨(a, u), elemsFlatH₄_spec.2 (a, u), rfl⟩⟩⟩
  · have h2 := (Prod.mk.inj heq).2; exact Prod.ext (Prod.mk.inj h2).1 (Prod.mk.inj h2).2
  · rw [List.mem_map] at hx₁ hx₂; obtain ⟨h₁, _, rfl⟩ := hx₁; obtain ⟨h₂, _, heq⟩ := hx₂
    exact hne (Prod.mk.inj heq).1.symm
private def flatK₄ : FlatCarrier FlatK₄ :=
  { one := (flatG₄.one, 0, 0),
    mul a b := let sgn : ZMod 3 := if a.2.1 = 0 then 1 else -1
      (flatG₄.mul a.1 (frobStepF25 a.2.1 a.2.2 b.1.1, sgn * b.1.2), a.2.1 + b.2.1, a.2.2 + b.2.2) }
private noncomputable def equivFlatK₄ : K₄ ≃ FlatK₄ :=
  { toFun k :=
      (equivFlatG₄ k.left, (Multiplicative.toAdd k.right).1, (Multiplicative.toAdd k.right).2),
    invFun p := ⟨equivFlatG₄.symm p.1, Multiplicative.ofAdd (p.2.1, p.2.2)⟩,
    left_inv k := SemidirectProduct.ext (equivFlatG₄.left_inv k.left)
      (Multiplicative.toAdd.injective rfl),
    right_inv p := by rcases p with ⟨g, a, u⟩; simp }
instance instFiniteK₄ : Finite K₄ := Finite.of_equiv FlatK₄ equivFlatK₄.symm
private lemma equivFlatK₄_one : equivFlatK₄ 1 = flatK₄.one := Prod.ext equivFlatG₄_one rfl
private lemma equivFlatK₄_mul (k₁ k₂ : K₄) :
    equivFlatK₄ (k₁ * k₂) = flatK₄.mul (equivFlatK₄ k₁) (equivFlatK₄ k₂) := by
  rcases k₁ with ⟨g₁, h₁⟩; rcases k₂ with ⟨⟨v₂, c₂⟩, h₂⟩
  have hact : equivFlatG₄ (actK₄ h₁ ⟨v₂, c₂⟩) =
      (frobStepF25 (Multiplicative.toAdd h₁).1 (Multiplicative.toAdd h₁).2
        (gf25RingEquivF25 (Multiplicative.toAdd v₂)).val,
       (if (Multiplicative.toAdd h₁).1 = 0 then 1 else -1) * Multiplicative.toAdd c₂) := by
    have hact0 : actK₄ h₁ ⟨v₂, c₂⟩ =
        ⟨Multiplicative.ofAdd (frobStepGF25 (Multiplicative.toAdd h₁).1
          (Multiplicative.toAdd h₁).2 (Multiplicative.toAdd v₂)),
         Multiplicative.ofAdd ((if (Multiplicative.toAdd h₁).1 = 0 then 1 else -1) *
          Multiplicative.toAdd c₂)⟩ := rfl
    rw [hact0]; simp only [equivFlatG₄, Equiv.coe_fn_mk, toAdd_ofAdd, gf25RingEquivF25_frob]
  have h1 : equivFlatK₄ (⟨g₁, h₁⟩ * ⟨⟨v₂, c₂⟩, h₂⟩ : K₄) =
      (equivFlatG₄ (g₁ * actK₄ h₁ ⟨v₂, c₂⟩),
        (Multiplicative.toAdd (h₁ * h₂)).1, (Multiplicative.toAdd (h₁ * h₂)).2) := rfl
  rw [h1, equivFlatG₄_mul, hact]; rfl
private def pairsGH₄ : List (ℕ × ℕ) :=
  [(1, 1), (2, 3), (3, 50), (4, 4), (5, 24), (6, 150), (10, 72), (12, 200), (20, 96)]
private def pairsK₄ : List (ℕ × ℕ) :=
  [(1, 1), (2, 55), (3, 50), (4, 200), (5, 24), (6, 50), (10, 120), (12, 100)]
private lemma pow_fifteen_G₄ (g : G₄) : g ^ 15 = 1 := by
  apply equivFlatG₄.injective
  rw [flatPow_equiv flatG₄ equivFlatG₄ equivFlatG₄_one equivFlatG₄_mul, equivFlatG₄_one]
  exact (by decide : ∀ p ∈ elemsFlatG₄, flatPow flatG₄ p 15 = flatG₄.one) _ (elemsFlatG₄_spec.2 _)
private lemma flatExpCount_elemsFlatG₄ (m : ℕ) :
    flatExpCount flatG₄ elemsFlatG₄ m =
      flatExpCount flatG₄ (elemsF25.map (·, 0)) m +
      flatExpCount flatG₄ (elemsF25.map (·, 1)) m +
      flatExpCount flatG₄ (elemsF25.map (·, 2)) m := by
  rw [elemsFlatG₄, flatExpCount_flatMap_cons, flatExpCount_flatMap_cons,
    flatExpCount_flatMap_singleton, ← add_assoc]
private lemma orderType_GH₄_lookup :
    ∀ d : ℕ, Monoid.orderType (G₄ × H₄) d = lookupCount pairsGH₄ d := by
  have hexp60 : ∀ x : G₄ × H₄, x ^ 60 = 1 := fun x ↦ by
    have h1 : (x ^ 15) ^ 4 = (1, 1) := Prod.ext
      (by change (x.1 ^ 15) ^ 4 = 1; rw [pow_fifteen_G₄, one_pow])
      (by change (x.2 ^ 15) ^ 4 = 1; generalize x.2 = h; revert h; decide)
    rw [show (60 : ℕ) = 15 * 4 from rfl, pow_mul]; exact h1
  refine orderType_eq_lookupCount_of_expFn (E := 60) (by decide) hexp60
    (fun m ↦ flatExpCount flatG₄ elemsFlatG₄ m * flatExpCount flatH₄ elemsFlatH₄ m)
    (fun m _ ↦ by
      rw [Monoid.exponentType_prod (M₁ := G₄) (M₂ := H₄),
        exponentType_eq_flatExpCount flatG₄ equivFlatG₄ equivFlatG₄_one equivFlatG₄_mul
          elemsFlatG₄ elemsFlatG₄_spec,
        exponentType_eq_flatExpCount flatH₄ Multiplicative.toAdd rfl
          (fun _ _ ↦ rfl) elemsFlatH₄ elemsFlatH₄_spec]) pairsGH₄ (by decide)
    (forall_mem_divisors_of_list divs60 (by decide) fun m hm ↦ by
      rw [flatExpCount_elemsFlatG₄]; revert m hm; decide)
private def fiberExpCountK₄ (a : ZMod 2) (u : ZMod 4) (m : ℕ) : ℕ :=
  flatExpCount flatK₄ (elemsFlatG₄.map fun g ↦ (g, a, u)) m
private def subFiberK₄ (a : ZMod 2) (u : ZMod 4) (c : ZMod 3) (m : ℕ) : ℕ :=
  flatExpCount flatK₄ (elemsF25.map fun x ↦ ((x, c), a, u)) m
private lemma fiberExpCountK₄_eq (a : ZMod 2) (u : ZMod 4) (m : ℕ) :
    fiberExpCountK₄ a u m = subFiberK₄ a u 0 m + subFiberK₄ a u 1 m + subFiberK₄ a u 2 m := by
  have heq : (elemsFlatG₄.map fun g ↦ (g, a, u)) =
      elemsF25.flatMap fun x ↦ [((x, 0), a, u), ((x, 1), a, u), ((x, 2), a, u)] := by
    simp only [elemsFlatG₄, List.map_flatMap]; rfl
  rw [fiberExpCountK₄, heq, flatExpCount_flatMap_cons, flatExpCount_flatMap_cons,
    flatExpCount_flatMap_singleton]; simp [subFiberK₄, add_assoc]
private lemma flatExpCount_elemsFlatK₄ (m : ℕ) :
    flatExpCount flatK₄ elemsFlatK₄ m =
      fiberExpCountK₄ 0 0 m + fiberExpCountK₄ 0 1 m + fiberExpCountK₄ 0 2 m +
      fiberExpCountK₄ 0 3 m + fiberExpCountK₄ 1 0 m + fiberExpCountK₄ 1 1 m +
      fiberExpCountK₄ 1 2 m + fiberExpCountK₄ 1 3 m := by
  have heq : elemsFlatK₄ = elemsFlatG₄.flatMap fun g ↦
      [(g, 0, 0), (g, 0, 1), (g, 0, 2), (g, 0, 3),
       (g, 1, 0), (g, 1, 1), (g, 1, 2), (g, 1, 3)] := rfl
  rw [heq, flatExpCount_flatMap_cons, flatExpCount_flatMap_cons, flatExpCount_flatMap_cons,
    flatExpCount_flatMap_cons, flatExpCount_flatMap_cons, flatExpCount_flatMap_cons,
    flatExpCount_flatMap_cons, flatExpCount_flatMap_singleton]; simp [fiberExpCountK₄, add_assoc]
private lemma h00 (c : ZMod 3) {m : ℕ} (hm : m ∈ divs60) :
    subFiberK₄ 0 0 c m = if c = 0 then (if 5 ∣ m then 25 else 1) else if 3 ∣ m then 25 else 0 := by
  revert c m hm; decide
private lemma h013 {u : ZMod 4} (hu : u = 1 ∨ u = 3) (c : ZMod 3) {m : ℕ} (hm : m ∈ divs60) :
    subFiberK₄ 0 u c m = if (if c = 0 then 4 else 12) ∣ m then 25 else 0 := by
  revert u hu c m hm; decide
private lemma h02 (c : ZMod 3) {m : ℕ} (hm : m ∈ divs60) :
    subFiberK₄ 0 2 c m = if (if c = 0 then 2 else 6) ∣ m then 25 else 0 := by
  revert c m hm; decide
private lemma h102 {u : ZMod 4} (hu : u = 0 ∨ u = 2) (c : ZMod 3) {m : ℕ} (hm : m ∈ divs60) :
    subFiberK₄ 1 u c m = if 10 ∣ m then 25 else if 2 ∣ m then 5 else 0 := by
  revert u hu c m hm; decide
private lemma h113 {u : ZMod 4} (hu : u = 1 ∨ u = 3) (c : ZMod 3) {m : ℕ} (hm : m ∈ divs60) :
    subFiberK₄ 1 u c m = if 4 ∣ m then 25 else 0 := by revert u hu c m hm; decide
private lemma orderType_K₄_lookup : ∀ d : ℕ, Monoid.orderType K₄ d = lookupCount pairsK₄ d := by
  have hexp60 : ∀ k : K₄, k ^ 60 = 1 := fun k ↦ by
    have h4_right : (k ^ 4).right = 1 := by
      have hr : ∀ h : H₄, h ^ 4 = 1 := by decide
      rw [SemidirectProduct.pow_right, hr]
    rw [show (60 : ℕ) = 4 * 15 from rfl, pow_mul,
      (SemidirectProduct.ext rfl h4_right : k ^ 4 = SemidirectProduct.inl (k ^ 4).left),
      ← map_pow, pow_fifteen_G₄, map_one]
  refine orderType_eq_lookupCount_of_expFn (E := 60) (by decide) hexp60
    (flatExpCount flatK₄ elemsFlatK₄) (fun m _ ↦ exponentType_eq_flatExpCount flatK₄ equivFlatK₄
      equivFlatK₄_one equivFlatK₄_mul elemsFlatK₄ elemsFlatK₄_spec m) pairsK₄ (by decide)
    (forall_mem_divisors_of_list divs60 (by decide) fun m hm ↦ by
      rw [flatExpCount_elemsFlatK₄, fiberExpCountK₄_eq 0 0, fiberExpCountK₄_eq 0 1,
        fiberExpCountK₄_eq 0 2, fiberExpCountK₄_eq 0 3, fiberExpCountK₄_eq 1 0,
        fiberExpCountK₄_eq 1 1, fiberExpCountK₄_eq 1 2, fiberExpCountK₄_eq 1 3,
        h00 0 hm, h00 1 hm, h00 2 hm, h013 (Or.inl rfl) 0 hm, h013 (Or.inl rfl) 1 hm,
        h013 (Or.inl rfl) 2 hm, h02 0 hm, h02 1 hm, h02 2 hm, h013 (Or.inr rfl) 0 hm,
        h013 (Or.inr rfl) 1 hm, h013 (Or.inr rfl) 2 hm, h102 (Or.inl rfl) 0 hm,
        h102 (Or.inl rfl) 1 hm, h102 (Or.inl rfl) 2 hm, h113 (Or.inl rfl) 0 hm,
        h113 (Or.inl rfl) 1 hm, h113 (Or.inl rfl) 2 hm, h102 (Or.inr rfl) 0 hm,
        h102 (Or.inr rfl) 1 hm, h102 (Or.inr rfl) 2 hm, h113 (Or.inr rfl) 0 hm,
        h113 (Or.inr rfl) 1 hm, h113 (Or.inr rfl) 2 hm]; revert m hm; decide)

/-- Exact order type of $G_4 \times H_4$ (order $600$). -/
theorem orderType_G₄_prod_H₄ (d : ℕ) :
    Monoid.orderType (G₄ × H₄) d =
      if d = 1 then 1 else if d = 2 then 3 else if d = 3 then 50 else if d = 4 then 4
      else if d = 5 then 24 else if d = 6 then 150 else if d = 10 then 72
      else if d = 12 then 200 else if d = 20 then 96 else 0 :=
  (orderType_GH₄_lookup d).trans (lookupCount_eq_iteChain pairsGH₄ (by decide) d)

/-- Exact order type of $K_4$ (order $600$). -/
theorem orderType_K₄ (d : ℕ) :
    Monoid.orderType K₄ d =
      if d = 1 then 1 else if d = 2 then 55 else if d = 3 then 50 else if d = 4 then 200
      else if d = 5 then 24 else if d = 6 then 50 else if d = 10 then 120
      else if d = 12 then 100 else 0 :=
  (orderType_K₄_lookup d).trans (lookupCount_eq_iteChain pairsK₄ (by decide) d)
private lemma orderSequence_GH₄ : Group.orderSequence (G₄ × H₄) = expandOrderList pairsGH₄ :=
  orderSequence_eq_expandOrderList pairsGH₄ (by decide) orderType_GH₄_lookup
private lemma orderSequence_K₄ : Group.orderSequence K₄ = expandOrderList pairsK₄ :=
  orderSequence_eq_expandOrderList pairsK₄ (by decide) orderType_K₄_lookup
/-- Both conditions in `(r3)` hold for $(G_4, H_4, K_4)$. -/
theorem satisfiesNecessaryR3_G₄_H₄_K₄ : SatisfiesNecessaryR3 G₄ H₄ K₄ := by
  have hK : Nat.card K₄ = 600 := by simp [Nat.card_congr equivFlatK₄]
  have hGH : Nat.card (G₄ × H₄) = 600 := by
    simp [Nat.card_congr (Equiv.prodCongr equivFlatG₄ Multiplicative.toAdd)]
  refine ⟨?_, fun d hd ↦ ?_⟩
  · let bs : List (ℕ × ℕ × ℕ) :=
      [(1, 1, 1), (3, 2, 2), (50, 3, 2), (2, 4, 2), (2, 4, 3), (24, 5, 3), (24, 6, 3),
       (126, 6, 4), (72, 10, 4), (2, 12, 4), (24, 12, 5), (50, 12, 6), (120, 12, 10),
       (4, 12, 12), (96, 20, 12)]
    have h1 : pairsGH₄ = compressRuns (bs.map fun t ↦ (t.2.1, t.1)) := by decide
    have h2 : pairsK₄ = compressRuns (bs.map fun t ↦ (t.2.2, t.1)) := by decide
    rw [Group.osDominates_def, orderSequence_GH₄, orderSequence_K₄, hGH, hK,
      h1, h2, expandOrderList_compressRuns, expandOrderList_compressRuns]
    exact ⟨rfl, forall₂_runs bs (by decide)⟩
  · rw [hK] at hd; rw [natCard_orderOf_eq_countP orderSequence_K₄ (fun n ↦ d ∣ n),
      natCard_orderOf_eq_countP orderSequence_GH₄ (fun n ↦ d ∣ n),
      countP_expandOrderList, countP_expandOrderList]
    apply forall_mem_divisors_of_list' [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 25, 30, 40,
      50, 60, 75, 100, 120, 150, 200, 300, 600] (by decide) d (Nat.mem_divisors.mpr ⟨hd, by decide⟩)
    decide
/-- The subset $X = \{x \in K_4 \mid \mathrm{ord}(x) \in \{4, 10, 12\}\}$ of Hall-violating
elements in $K_4$. -/
@[expose] def hallCounterexampleSet₄ : Set K₄ := {x : K₄ | orderOf x ∈ ({4, 10, 12} : Finset ℕ)}
private lemma natCard_setOf_orderOf_eq_countP {M : Type*} [Group M] [Finite M]
    {L : List ℕ} (hL : Group.orderSequence M = L) (S : Set M) (p : ℕ → Bool)
    (hS : ∀ x : M, x ∈ S ↔ p (orderOf x) = true) : Nat.card S = L.countP p := by
  have e : S ≃ {x : M // p (orderOf x) = true} :=
    ⟨fun x ↦ ⟨x.1, (hS x.1).mp x.2⟩, fun x ↦ ⟨x.1, (hS x.1).mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, natCard_orderOf_eq_countP hL (fun n ↦ p n = true)]; simp
/-- $|X| = 420$ for $X = \{x \in K_4 \mid \mathrm{ord}(x) \in \{4, 10, 12\}\}$. -/
theorem natCard_hallCounterexampleSet₄ : Nat.card hallCounterexampleSet₄ = 420 := by
  rw [natCard_setOf_orderOf_eq_countP orderSequence_K₄ hallCounterexampleSet₄
    (fun n ↦ decide (n ∈ ({4, 10, 12} : Finset ℕ)))
    (fun x ↦ (decide_eq_true_iff (p := orderOf x ∈ ({4, 10, 12} : Finset ℕ))).symm),
    countP_expandOrderList]; decide
/-- $|N(X)| = 372$ for the neighborhood of $X$ in $\mathcal{G}_{G_4, H_4, K_4}$. -/
theorem natCard_orderDivisibilityNeighborhood_hallCounterexampleSet₄ :
    Nat.card (orderDivisibilityNeighborhood G₄ H₄ K₄ hallCounterexampleSet₄) = 372 := by
  have hex : ∀ d ∈ ({4, 10, 12} : Finset ℕ), ∃ x : K₄, orderOf x = d := fun d hd ↦ by
    have hpos : 0 < Nat.card (Monoid.orderSlice d K₄) := by
      simpa only [Monoid.orderType_def] using
        (by rw [orderType_K₄]; revert d hd; decide : 0 < Monoid.orderType K₄ d)
    rw [Nat.card_pos_iff] at hpos; obtain ⟨⟨x, hx⟩⟩ := hpos.1; exact ⟨x, hx⟩
  rw [natCard_setOf_orderOf_eq_countP orderSequence_GH₄
    (orderDivisibilityNeighborhood G₄ H₄ K₄ hallCounterexampleSet₄)
    (fun n ↦ decide (4 ∣ n ∨ 10 ∣ n ∨ 12 ∣ n))]
  · rw [countP_expandOrderList]; decide
  · intro y; rw [mem_orderDivisibilityNeighborhood_iff, decide_eq_true_iff]
    have hfrom : ∀ d ∈ ({4, 10, 12} : Finset ℕ), d ∣ @orderOf (G₄ × H₄) Prod.instMonoid y →
        ∃ x ∈ hallCounterexampleSet₄,
          orderOf x ∣ @orderOf (G₄ × H₄) Prod.instGroup.toMonoid y := fun d hd hdvd ↦ by
      obtain ⟨x, hx⟩ := hex d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      exact ⟨x, by simp [hallCounterexampleSet₄, hx, hd], (hx ▸ hdvd : orderOf x ∣ _)⟩
    refine ⟨fun ⟨x, hx, hdvd⟩ ↦ ?_, fun h ↦ ?_⟩
    · simp only [hallCounterexampleSet₄, Set.mem_ofPred_eq, Finset.mem_insert,
        Finset.mem_singleton] at hx
      rcases hx with h | h | h <;> (generalize orderOf x = d at h hdvd; subst h; simp [hdvd])
    · rcases h with h | h | h
      exacts [hfrom 4 (by decide) h, hfrom 10 (by decide) h, hfrom 12 (by decide) h]

/-- $\mathrm{os}(G_4 \times H_4)$ does not strongly dominate $\mathrm{os}(K_4)$, refuting the
sufficiency of `(r3)`. -/
theorem not_osStronglyDominates_G₄_prod_H₄_K₄ : ¬ Group.osStronglyDominates (G₄ × H₄) K₄ :=
  not_osStronglyDominates_of_hall_graph_lt satisfiesNecessaryR3_G₄_H₄_K₄.1.1
    (by rw [natCard_orderDivisibilityNeighborhood_hallCounterexampleSet₄,
      natCard_hallCounterexampleSet₄]; decide)
end ExampleOrder600
end Papers.arxiv_2610_24950
