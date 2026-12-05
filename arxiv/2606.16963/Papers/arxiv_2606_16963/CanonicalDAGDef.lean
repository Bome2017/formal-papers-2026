module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Hellmuth, Anna Lindeberg, Vincent
   Moulton, "Encoding Phylogenetic Networks with Least Common Ancestor Constraints",
   arXiv:2606.16963 (v1), https://arxiv.org/abs/2606.16963v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16963.Basics

/-!
# Canonical DAG Construction from an LCA Relation

This module defines the canonical DAG $\mathscr{G}_R$ associated with a relation
$R \subseteq \mathcal{P}_2(X) \times \mathcal{P}_2(X)$ from Marc Hellmuth, Anna Lindeberg, and
Vincent Moulton, *Encoding Phylogenetic Networks with Least Common Ancestor Constraints*
(`arXiv:2606.16963v1`):

1. **Quotient poset $(Q, \sqsubseteq)$ and Hasse arcs**:
   equivalence classes `relEquivClass` ($[p]$), quotient set `relQuotient` ($Q$), downward slice
   `relDownSet`, partial order `relQuotientLe` ($\sqsubseteq$), and Hasse arcs
   `relQuotientHasseArcs`.
2. **Same-type canonical DAG `canonicalDAG` (`[Infinite V]`)**:
   fresh vertex stream `freshVertexStream` in $V \setminus \mathrm{relSupportVertices}(R)$,
   relabeling `relabelClass`, and `canonicalDAG R : DAG V`.
3. **Type-erased canonical DAG `sumCanonicalDAG` (no `[Infinite V]` needed)**:
   relabeling into `V ⊕ Finset (Finset V)` sending singleton leaf classes $[aa]$ to `Sum.inl a`
   and internal classes $C$ to `Sum.inr C`, giving `sumCanonicalDAG R : DAG (V ⊕ Finset (Finset V))`
   with explicit polynomial size bounds in $|\mathrm{supp}_R|$ and $|X|$.

## Source correspondence

- `main_Encoding.tex` (`arXiv:2606.16963v1`): `\label{def:qset}`,
  `\label{prop:some-properties}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16963
open Finset Function Relation

section CanonicalDAGDef
variable {V : Type*}

/-- The equivalence class $[p] = \{q \in \mathrm{supp}_R \mid (p, q) \in R \land (q, p) \in R\}$
under $\doteqdot$. -/
noncomputable def relEquivClass (R : Finset (Finset V × Finset V)) (p : Finset V) :
    Finset (Finset V) := by
  classical exact (relSupport R).filter (fun q ↦ (p, q) ∈ R ∧ (q, p) ∈ R)

@[simp]
theorem mem_relEquivClass {R : Finset (Finset V × Finset V)} {p q : Finset V} :
    q ∈ relEquivClass R p ↔ q ∈ relSupport R ∧ (p, q) ∈ R ∧ (q, p) ∈ R := by
  change q ∈ (by classical exact (relSupport R).filter (fun q ↦ (p, q) ∈ R ∧ (q, p) ∈ R)) ↔ _
  classical
  exact mem_filter

/-- The quotient set $Q = \{[p] \mid p \in \mathrm{supp}_R\}$. -/
noncomputable def relQuotient (R : Finset (Finset V × Finset V)) :
    Finset (Finset (Finset V)) := by
  classical exact (relSupport R).image (relEquivClass R)

@[simp]
theorem mem_relQuotient {R : Finset (Finset V × Finset V)} {C : Finset (Finset V)} :
    C ∈ relQuotient R ↔ ∃ p ∈ relSupport R, relEquivClass R p = C := by
  change C ∈ (by classical exact (relSupport R).image (relEquivClass R)) ↔ _
  classical
  simp

theorem card_relQuotient_le (R : Finset (Finset V × Finset V)) :
    (relQuotient R).card ≤ (relSupport R).card := by
  classical
  exact card_image_le

/-- The downward support slice $\{r \in \mathrm{supp}_R \mid \forall q \in C, (r, q) \in R\}$ of a
subset $C \subseteq \mathrm{supp}_R$. -/
noncomputable def relDownSet (R : Finset (Finset V × Finset V)) (C : Finset (Finset V)) :
    Finset (Finset V) := by
  classical exact (relSupport R).filter (fun r ↦ ∀ q ∈ C, (r, q) ∈ R)

@[simp]
theorem mem_relDownSet {R : Finset (Finset V × Finset V)} {C : Finset (Finset V)} {r : Finset V} :
    r ∈ relDownSet R C ↔ r ∈ relSupport R ∧ ∀ q ∈ C, (r, q) ∈ R := by
  change r ∈ (by classical exact (relSupport R).filter (fun r ↦ ∀ q ∈ C, (r, q) ∈ R)) ↔ _
  classical
  exact mem_filter

/-- The partial order $[p] \sqsubseteq [q] \iff (p, q) \in R$ on $Q$,
including downward-slice monotonicity so transitivity holds unconditionally for every finite
relation $R$. -/
def relQuotientLe (R : Finset (Finset V × Finset V)) (C₁ C₂ : Finset (Finset V)) : Prop :=
  C₁.Nonempty ∧ C₂.Nonempty ∧ (∀ p ∈ C₁, ∀ q ∈ C₂, (p, q) ∈ R) ∧
    relDownSet R C₁ ⊆ relDownSet R C₂

/-- Definitional unfolding of `relQuotientLe`. -/
lemma relQuotientLe_def (R : Finset (Finset V × Finset V)) (C₁ C₂ : Finset (Finset V)) :
    relQuotientLe R C₁ C₂ =
      (C₁.Nonempty ∧ C₂.Nonempty ∧ (∀ p ∈ C₁, ∀ q ∈ C₂, (p, q) ∈ R) ∧
        relDownSet R C₁ ⊆ relDownSet R C₂) := rfl

theorem relQuotientLe_trans {R : Finset (Finset V × Finset V)}
    {C₁ C₂ C₃ : Finset (Finset V)} (hC₁ : C₁ ⊆ relSupport R)
    (h12 : relQuotientLe R C₁ C₂) (h23 : relQuotientLe R C₂ C₃) :
    relQuotientLe R C₁ C₃ := by
  refine ⟨h12.1, h23.2.1, fun p hp q hq ↦ ?_, h12.2.2.2.trans h23.2.2.2⟩
  have hp2 : p ∈ relDownSet R C₂ := mem_relDownSet.mpr ⟨hC₁ hp, h12.2.2.1 p hp⟩
  exact (mem_relDownSet.mp (h23.2.2.2 hp2)).2 q hq

/-- On any relation $R$ that is reflexive on $\mathrm{supp}_R$ and transitive, the partial order
`relQuotientLe` on equivalence classes satisfies $[p] \sqsubseteq [q] \iff (p, q) \in R$ for all
$p, q \in \mathrm{supp}_R$. -/
theorem relQuotientLe_relEquivClass_iff {R : Finset (Finset V × Finset V)}
    (hRefl : ∀ r ∈ relSupport R, (r, r) ∈ R)
    (hTrans : ∀ a b c, (a, b) ∈ R → (b, c) ∈ R → (a, c) ∈ R)
    {p q : Finset V} (hp : p ∈ relSupport R) (hq : q ∈ relSupport R) :
    relQuotientLe R (relEquivClass R p) (relEquivClass R q) ↔ (p, q) ∈ R := by
  have hp_mem : p ∈ relEquivClass R p := mem_relEquivClass.mpr ⟨hp, hRefl p hp, hRefl p hp⟩
  have hq_mem : q ∈ relEquivClass R q := mem_relEquivClass.mpr ⟨hq, hRefl q hq, hRefl q hq⟩
  refine ⟨fun h ↦ h.2.2.1 p hp_mem q hq_mem, fun hpq ↦ ⟨⟨p, hp_mem⟩, ⟨q, hq_mem⟩,
    fun p' hp' q' hq' ↦ hTrans p' q q'
      (hTrans p' p q (mem_relEquivClass.mp hp').2.2 hpq)
      (mem_relEquivClass.mp hq').2.1,
    fun r hr ↦ mem_relDownSet.mpr ⟨(mem_relDownSet.mp hr).1, fun q' hq' ↦
      hTrans r q q' (hTrans r p q ((mem_relDownSet.mp hr).2 p hp_mem) hpq)
        (mem_relEquivClass.mp hq').2.1⟩⟩⟩

/-- The Hasse diagram arcs of $(Q, \sqsubseteq)$: $(A, B)$ is an arc if
$B \sqsubseteq A$, $\neg (A \sqsubseteq B)$, and there is no $C \in Q$ with
$B \sqsubseteq C \sqsubseteq A$ and $C \neq A, B$. -/
noncomputable def relQuotientHasseArcs (R : Finset (Finset V × Finset V)) :
    Finset (Finset (Finset V) × Finset (Finset V)) := by
  classical
  exact (relQuotient R ×ˢ relQuotient R).filter (fun p ↦
    relQuotientLe R p.2 p.1 ∧ ¬ relQuotientLe R p.1 p.2 ∧
      ∀ D ∈ relQuotient R, relQuotientLe R p.2 D → relQuotientLe R D p.1 → D = p.1 ∨ D = p.2)

@[simp]
theorem mem_relQuotientHasseArcs {R : Finset (Finset V × Finset V)}
    {A B : Finset (Finset V)} :
    (A, B) ∈ relQuotientHasseArcs R ↔
      A ∈ relQuotient R ∧ B ∈ relQuotient R ∧
        relQuotientLe R B A ∧ ¬ relQuotientLe R A B ∧
        ∀ D ∈ relQuotient R, relQuotientLe R B D → relQuotientLe R D A → D = A ∨ D = B := by
  change (A, B) ∈ (by
    classical
    exact (relQuotient R ×ˢ relQuotient R).filter (fun p ↦
      relQuotientLe R p.2 p.1 ∧ ¬ relQuotientLe R p.1 p.2 ∧
        ∀ D ∈ relQuotient R,
          relQuotientLe R p.2 D → relQuotientLe R D p.1 → D = p.1 ∨ D = p.2)) ↔ _
  classical
  simp [and_assoc]

theorem card_relQuotientHasseArcs_le (R : Finset (Finset V × Finset V)) :
    (relQuotientHasseArcs R).card ≤ (relQuotient R).card * (relQuotient R).card := by
  classical
  calc
    (relQuotientHasseArcs R).card ≤ (relQuotient R ×ˢ relQuotient R).card := card_filter_le _ _
    _ = (relQuotient R).card * (relQuotient R).card := card_product _ _

theorem subset_relSupport_of_mem_relQuotient {R : Finset (Finset V × Finset V)}
    {C : Finset (Finset V)} (hC : C ∈ relQuotient R) : C ⊆ relSupport R := by
  rcases mem_relQuotient.mp hC with ⟨p, _, rfl⟩
  intro q hq
  exact (mem_relEquivClass.mp hq).1

theorem relQuotientHasseArcs_transGen_strict {R : Finset (Finset V × Finset V)}
    {A B : Finset (Finset V)}
    (h : TransGen (fun C₁ C₂ ↦ (C₁, C₂) ∈ relQuotientHasseArcs R) A B) :
    A ∈ relQuotient R ∧ B ∈ relQuotient R ∧ relQuotientLe R B A ∧ ¬ relQuotientLe R A B := by
  induction h with
  | single hAB =>
    rcases mem_relQuotientHasseArcs.mp hAB with ⟨hA, hB, hBA, hnAB, _⟩
    exact ⟨hA, hB, hBA, hnAB⟩
  | tail _ hBC ih =>
    rcases ih with ⟨hA, _, hBA, hnAB⟩
    rcases mem_relQuotientHasseArcs.mp hBC with ⟨_, hC, hCB, _, _⟩
    have hCsub := subset_relSupport_of_mem_relQuotient hC
    have hAsub := subset_relSupport_of_mem_relQuotient hA
    refine ⟨hA, hC, relQuotientLe_trans hCsub hCB hBA, fun hAC ↦ ?_⟩
    exact hnAB (relQuotientLe_trans hAsub hAC hCB)

/-- The set of all vertices of $V$ appearing in elements of $\mathrm{supp}_R$. -/
noncomputable def relSupportVertices (R : Finset (Finset V × Finset V)) : Finset V := by
  classical exact (relSupport R).biUnion id

@[simp]
theorem mem_relSupportVertices {R : Finset (Finset V × Finset V)} {x : V} :
    x ∈ relSupportVertices R ↔ ∃ p ∈ relSupport R, x ∈ p := by
  change x ∈ (by classical exact (relSupport R).biUnion id) ↔ _
  classical
  simp

/-- Structural accumulation of $n$ fresh vertices above a finite set $S \subseteq V$. -/
noncomputable def freshVertexAcc [Infinite V] (S : Finset V) : ℕ → Finset V
  | 0 => S
  | n + 1 => by
    classical
    exact insert (Infinite.exists_notMem_finset (freshVertexAcc S n)).choose (freshVertexAcc S n)

/-- Deterministic stream of pairwise distinct fresh vertices in $V \setminus S$. -/
noncomputable def freshVertexStream [Infinite V] (S : Finset V) (n : ℕ) : V :=
  (Infinite.exists_notMem_finset (freshVertexAcc S n)).choose

theorem freshVertexAcc_subset_succ [Infinite V] (S : Finset V) (n : ℕ) :
    freshVertexAcc S n ⊆ freshVertexAcc S (n + 1) := by
  intro x hx
  change x ∈ (by
    classical
    exact insert (Infinite.exists_notMem_finset (freshVertexAcc S n)).choose (freshVertexAcc S n))
  classical
  exact mem_insert_of_mem hx

theorem freshVertexAcc_mono [Infinite V] (S : Finset V) {m n : ℕ} (hmn : m ≤ n) :
    freshVertexAcc S m ⊆ freshVertexAcc S n := by
  induction hmn with
  | refl => exact Subset.rfl
  | @step k _ ih => exact ih.trans (freshVertexAcc_subset_succ S k)

theorem freshVertexStream_mem_succ [Infinite V] (S : Finset V) (n : ℕ) :
    freshVertexStream S n ∈ freshVertexAcc S (n + 1) := by
  change (Infinite.exists_notMem_finset (freshVertexAcc S n)).choose ∈ (by
    classical
    exact insert (Infinite.exists_notMem_finset (freshVertexAcc S n)).choose (freshVertexAcc S n))
  classical
  exact mem_insert_self _ _

theorem freshVertexStream_notMem_acc [Infinite V] (S : Finset V) (n : ℕ) :
    freshVertexStream S n ∉ freshVertexAcc S n :=
  (Infinite.exists_notMem_finset (freshVertexAcc S n)).choose_spec

theorem freshVertexStream_notMem [Infinite V] (S : Finset V) (n : ℕ) :
    freshVertexStream S n ∉ S :=
  fun h ↦ freshVertexStream_notMem_acc S n (freshVertexAcc_mono S (Nat.zero_le n) h)

theorem freshVertexStream_injective [Infinite V] (S : Finset V) :
    Function.Injective (freshVertexStream S) := by
  have hlt : ∀ m n, m < n → freshVertexStream S m ≠ freshVertexStream S n := by
    intro m n hmn heq
    have hmem : freshVertexStream S m ∈ freshVertexAcc S n :=
      freshVertexAcc_mono S hmn (freshVertexStream_mem_succ S m)
    exact freshVertexStream_notMem_acc S n (heq ▸ hmem)
  intro m n hmn
  rcases lt_trichotomy m n with h | rfl | h
  · exact (hlt m n h hmn).elim
  · rfl
  · exact (hlt n m h hmn.symm).elim

/-- Predicate testing whether an equivalence class $C \in Q$ is a singleton leaf class
$[aa] = \{\{a\}\}$ for some $a \in V$. -/
def IsSingletonLeafClass (C : Finset (Finset V)) : Prop :=
  ∃ a, (∃ p ∈ C, a ∈ p) ∧ C = {pairSet a a}

theorem isSingletonLeafClass_unique {C : Finset (Finset V)} {a b : V}
    (ha : C = {pairSet a a}) (hb : C = {pairSet b b}) : a = b := by
  have h : ({pairSet a a} : Finset (Finset V)) = {pairSet b b} := ha.symm.trans hb
  have hmem : pairSet a a ∈ ({pairSet b b} : Finset (Finset V)) := h ▸ mem_singleton_self _
  have heq : pairSet a a = pairSet b b := mem_singleton.mp hmem
  rw [pairSet_self] at heq
  exact (pairSet_eq_singleton_iff.mp heq.symm).1.symm

/-- Relabeling map on equivalence classes $C \in Q$:
if $C = [aa] = \{\{a\}\}$ for a leaf $a$, relabel $C$ with $a$; otherwise relabel $C$ with a
distinct fresh vertex in $V \setminus \mathrm{relSupportVertices}(R)$. -/
noncomputable def relabelClass [Infinite V] (R : Finset (Finset V × Finset V))
    (C : Finset (Finset V)) : V := by
  classical
  exact if h1 : IsSingletonLeafClass C then
    h1.choose
  else if hQ : C ∈ relQuotient R then
    freshVertexStream (relSupportVertices R) ((relQuotient R).equivFin ⟨C, hQ⟩).1
  else
    freshVertexStream (relSupportVertices R) 0

theorem relabelClass_of_isSingletonLeafClass [Infinite V] (R : Finset (Finset V × Finset V))
    {C : Finset (Finset V)} {a : V} (hC : C = {pairSet a a}) :
    relabelClass R C = a := by
  have h1 : IsSingletonLeafClass C := ⟨a, ⟨pairSet a a, hC ▸ mem_singleton_self _, by simp⟩, hC⟩
  have hval : relabelClass R C = h1.choose := by
    dsimp only [relabelClass]
    split_ifs
    rfl
  rw [hval]
  exact isSingletonLeafClass_unique h1.choose_spec.2 hC

theorem relabelClass_singleton_pairSet [Infinite V] (R : Finset (Finset V × Finset V)) (a : V) :
    relabelClass R {pairSet a a} = a :=
  relabelClass_of_isSingletonLeafClass R rfl

theorem relabelClass_of_not_isSingletonLeafClass [Infinite V] (R : Finset (Finset V × Finset V))
    {C : Finset (Finset V)} (h1 : ¬ IsSingletonLeafClass C) (hQ : C ∈ relQuotient R) :
    relabelClass R C =
      freshVertexStream (relSupportVertices R) ((relQuotient R).equivFin ⟨C, hQ⟩).1 := by
  dsimp only [relabelClass]
  split_ifs
  rfl

theorem relabelClass_injective_on_relQuotient [Infinite V] (R : Finset (Finset V × Finset V)) :
    Set.InjOn (relabelClass R) (relQuotient R) := by
  intro C₁ hC₁ C₂ hC₂ heq
  have hSub : ∀ C ∈ relQuotient R, ∀ p ∈ C, ∀ a ∈ p, a ∈ relSupportVertices R := by
    intro C hC p hp a hap
    have hsupp := subset_relSupport_of_mem_relQuotient hC hp
    exact mem_relSupportVertices.mpr ⟨p, hsupp, hap⟩
  by_cases h1 : IsSingletonLeafClass C₁
  · rcases h1 with ⟨a, ⟨p₁, hp₁, hap₁⟩, hC₁eq⟩
    have val1 : relabelClass R C₁ = a := relabelClass_of_isSingletonLeafClass R hC₁eq
    by_cases h2 : IsSingletonLeafClass C₂
    · rcases h2 with ⟨b, _, hC₂eq⟩
      have val2 : relabelClass R C₂ = b := relabelClass_of_isSingletonLeafClass R hC₂eq
      have hab : a = b := val1.symm.trans (heq.trans val2)
      rw [hC₁eq, hC₂eq, hab]
    · have val2 := relabelClass_of_not_isSingletonLeafClass R h2 hC₂
      have hmem : a ∈ relSupportVertices R := hSub C₁ hC₁ p₁ hp₁ a hap₁
      have hnot : relabelClass R C₂ ∉ relSupportVertices R := by
        rw [val2]
        exact freshVertexStream_notMem (relSupportVertices R) _
      exact (hnot (heq ▸ val1 ▸ hmem)).elim
  · have val1 := relabelClass_of_not_isSingletonLeafClass R h1 hC₁
    by_cases h2 : IsSingletonLeafClass C₂
    · rcases h2 with ⟨b, ⟨p₂, hp₂, hbp₂⟩, hC₂eq⟩
      have val2 : relabelClass R C₂ = b := relabelClass_of_isSingletonLeafClass R hC₂eq
      have hmem : b ∈ relSupportVertices R := hSub C₂ hC₂ p₂ hp₂ b hbp₂
      have hnot : relabelClass R C₁ ∉ relSupportVertices R := by
        rw [val1]
        exact freshVertexStream_notMem (relSupportVertices R) _
      exact (hnot (heq.symm ▸ val2 ▸ hmem)).elim
    · have val2 := relabelClass_of_not_isSingletonLeafClass R h2 hC₂
      have hinj := freshVertexStream_injective (relSupportVertices R)
        (val1.symm.trans (heq.trans val2))
      have he_eq : (relQuotient R).equivFin ⟨C₁, hC₁⟩ = (relQuotient R).equivFin ⟨C₂, hC₂⟩ :=
        Fin.ext hinj
      exact congrArg Subtype.val ((relQuotient R).equivFin.injective he_eq)

/-- The canonical DAG $\mathscr{G}_R$ obtained from the Hasse diagram
$\mathscr{H}(Q, \sqsubseteq)$ of a relation $R$ by relabeling all vertices $[aa] \in Q$ with $a$. -/
noncomputable def canonicalDAG [Infinite V] (R : Finset (Finset V × Finset V)) : DAG V := by
  classical
  exact if hQ : (relQuotient R).Nonempty then
    { V := (relQuotient R).image (relabelClass R)
      E := (relQuotientHasseArcs R).image
        (fun p ↦ (relabelClass R p.1, relabelClass R p.2))
      v_nonempty := hQ.image (relabelClass R)
      edges_valid := by
        intro e he
        rcases mem_image.mp he with ⟨⟨A, B⟩, hAB, rfl⟩
        rcases mem_relQuotientHasseArcs.mp hAB with ⟨hA, hB, _, _, _⟩
        exact ⟨mem_image_of_mem _ hA, mem_image_of_mem _ hB⟩
      acyclic := by
        intro v _ htr
        have hinj := relabelClass_injective_on_relQuotient R
        have hLift : ∀ x y,
            TransGen (fun u w ↦ (u, w) ∈
              (relQuotientHasseArcs R).image
                (fun p ↦ (relabelClass R p.1, relabelClass R p.2))) x y →
            ∃ A ∈ relQuotient R, ∃ B ∈ relQuotient R,
              relabelClass R A = x ∧ relabelClass R B = y ∧
              TransGen (fun C₁ C₂ ↦ (C₁, C₂) ∈ relQuotientHasseArcs R) A B := by
          intro x y h
          induction h with
          | single hxy =>
            rcases mem_image.mp hxy with ⟨⟨A, B⟩, hAB, hEq⟩
            rcases Prod.mk.injEq _ _ _ _ |>.mp hEq with ⟨rfl, rfl⟩
            rcases mem_relQuotientHasseArcs.mp hAB with ⟨hA, hB, _, _, _⟩
            exact ⟨A, hA, B, hB, rfl, rfl, TransGen.single hAB⟩
          | tail _ hyz ih =>
            rcases ih with ⟨A, hA, B, hB, rfl, hBy, hAB⟩
            rcases mem_image.mp hyz with ⟨⟨B', C⟩, hB'C, hEq⟩
            rcases Prod.mk.injEq _ _ _ _ |>.mp hEq with ⟨hB'y, rfl⟩
            rcases mem_relQuotientHasseArcs.mp hB'C with ⟨hB', hC, _, _, _⟩
            have hBB' : B = B' := hinj hB hB' (hBy.trans hB'y.symm)
            subst hBB'
            exact ⟨A, hA, C, hC, rfl, rfl, TransGen.tail hAB hB'C⟩
        rcases hLift v v htr with ⟨A, hA, B, hB, hAv, hBv, hAB⟩
        have hAB_eq : A = B := hinj hA hB (hAv.trans hBv.symm)
        subst hAB_eq
        have hstr := relQuotientHasseArcs_transGen_strict hAB
        exact hstr.2.2.2 hstr.2.2.1 }
  else
    { V := {(Infinite.exists_notMem_finset ∅).choose}
      E := ∅
      v_nonempty := singleton_nonempty _
      edges_valid := by intro e he; exact (notMem_empty e he).elim
      acyclic := by
        intro v _ htr
        rcases TransGen.head'_iff.mp htr with ⟨w, hvw, _⟩
        exact notMem_empty _ hvw }

theorem mem_canonicalDAG_V_of_nonempty [Infinite V] {R : Finset (Finset V × Finset V)}
    (hQ : (relQuotient R).Nonempty) {v : V} :
    v ∈ (canonicalDAG R).V ↔ ∃ C ∈ relQuotient R, relabelClass R C = v := by
  dsimp only [canonicalDAG]
  split_ifs
  classical
  exact mem_image

theorem mem_canonicalDAG_E_of_nonempty [Infinite V] {R : Finset (Finset V × Finset V)}
    (hQ : (relQuotient R).Nonempty) {u v : V} :
    (u, v) ∈ (canonicalDAG R).E ↔
      ∃ A B, (A, B) ∈ relQuotientHasseArcs R ∧ relabelClass R A = u ∧ relabelClass R B = v := by
  dsimp only [canonicalDAG]
  split_ifs
  classical
  rw [mem_image, Prod.exists]
  simp only [Prod.mk.injEq]

/-- Relabeling map on equivalence classes $C \in Q$ into `V ⊕ Finset (Finset V)` without
requiring `[Infinite V]`: singleton leaf classes $[aa] = \{\{a\}\}$ map to `Sum.inl a`, and all
other classes $C$ map to `Sum.inr C`. -/
noncomputable def relabelSumClass (C : Finset (Finset V)) : V ⊕ Finset (Finset V) := by
  classical
  exact if h1 : IsSingletonLeafClass C then Sum.inl h1.choose else Sum.inr C

theorem relabelSumClass_of_isSingletonLeafClass {C : Finset (Finset V)} {a : V}
    (hC : C = {pairSet a a}) :
    relabelSumClass C = Sum.inl a := by
  have h1 : IsSingletonLeafClass C := ⟨a, ⟨pairSet a a, hC ▸ mem_singleton_self _, by simp⟩, hC⟩
  have hval : relabelSumClass C = Sum.inl h1.choose := by
    dsimp only [relabelSumClass]
    split_ifs
    rfl
  rw [hval, isSingletonLeafClass_unique h1.choose_spec.2 hC]

theorem relabelSumClass_singleton_pairSet (a : V) :
    relabelSumClass {pairSet a a} = Sum.inl a :=
  relabelSumClass_of_isSingletonLeafClass rfl

theorem relabelSumClass_injective : Function.Injective (relabelSumClass (V := V)) := by
  intro C₁ C₂ heq
  dsimp only [relabelSumClass] at heq
  split_ifs at heq with h1 h2
  · rw [h1.choose_spec.2, h2.choose_spec.2, Sum.inl.inj heq]
  · exact Sum.inr.inj heq

/-- Type-erased canonical DAG $\mathscr{G}_R$ on `V ⊕ Finset (Finset V)`, avoiding `[Infinite V]`
so it applies directly to arbitrary finite vertex types. -/
noncomputable def sumCanonicalDAG (R : Finset (Finset V × Finset V))
    (hQ : (relQuotient R).Nonempty) : DAG (V ⊕ Finset (Finset V)) where
  V := by classical exact (relQuotient R).image relabelSumClass
  E := by
    classical
    exact (relQuotientHasseArcs R).image
      (fun p ↦ (relabelSumClass p.1, relabelSumClass p.2))
  v_nonempty := by
    classical exact hQ.image relabelSumClass
  edges_valid := by
    intro e he
    classical
    rcases mem_image.mp he with ⟨⟨A, B⟩, hAB, rfl⟩
    rcases mem_relQuotientHasseArcs.mp hAB with ⟨hA, hB, _, _, _⟩
    exact ⟨mem_image_of_mem _ hA, mem_image_of_mem _ hB⟩
  acyclic := by
    intro v _ htr
    classical
    have hLift : ∀ x y,
        TransGen (fun u w ↦ (u, w) ∈
          (relQuotientHasseArcs R).image
            (fun p ↦ (relabelSumClass p.1, relabelSumClass p.2))) x y →
        ∃ A B, relabelSumClass A = x ∧ relabelSumClass B = y ∧
          TransGen (fun C₁ C₂ ↦ (C₁, C₂) ∈ relQuotientHasseArcs R) A B := by
      intro x y h
      induction h with
      | single hxy =>
        rcases mem_image.mp hxy with ⟨⟨A, B⟩, hAB, hEq⟩
        rcases Prod.mk.injEq _ _ _ _ |>.mp hEq with ⟨rfl, rfl⟩
        exact ⟨A, B, rfl, rfl, TransGen.single hAB⟩
      | tail _ hyz ih =>
        rcases ih with ⟨A, B, rfl, hBy, hAB⟩
        rcases mem_image.mp hyz with ⟨⟨B', C⟩, hB'C, hEq⟩
        rcases Prod.mk.injEq _ _ _ _ |>.mp hEq with ⟨hB'y, rfl⟩
        have hBB' : B = B' := relabelSumClass_injective (hBy.trans hB'y.symm)
        subst hBB'
        exact ⟨A, C, rfl, rfl, TransGen.tail hAB hB'C⟩
    rcases hLift v v htr with ⟨A, B, hAv, hBv, hAB⟩
    have hAB_eq : A = B := relabelSumClass_injective (hAv.trans hBv.symm)
    subst hAB_eq
    have hstr := relQuotientHasseArcs_transGen_strict hAB
    exact hstr.2.2.2 hstr.2.2.1

theorem mem_sumCanonicalDAG_V {R : Finset (Finset V × Finset V)} (hQ : (relQuotient R).Nonempty)
    {v : V ⊕ Finset (Finset V)} :
    v ∈ (sumCanonicalDAG R hQ).V ↔ ∃ C ∈ relQuotient R, relabelSumClass C = v := by
  classical
  exact mem_image

theorem mem_sumCanonicalDAG_E {R : Finset (Finset V × Finset V)} (hQ : (relQuotient R).Nonempty)
    {u v : V ⊕ Finset (Finset V)} :
    (u, v) ∈ (sumCanonicalDAG R hQ).E ↔
      ∃ A B, (A, B) ∈ relQuotientHasseArcs R ∧ relabelSumClass A = u ∧ relabelSumClass B = v := by
  classical
  rw [sumCanonicalDAG, mem_image, Prod.exists]
  simp only [Prod.mk.injEq]

theorem sumCanonicalDAG_card_bounds {R : Finset (Finset V × Finset V)}
    (hQ : (relQuotient R).Nonempty) :
    (sumCanonicalDAG R hQ).V.card ≤ (relSupport R).card ∧
      (sumCanonicalDAG R hQ).E.card ≤ (relSupport R).card ^ 2 := by
  classical
  have hV : (sumCanonicalDAG R hQ).V.card ≤ (relSupport R).card :=
    card_image_le.trans (card_relQuotient_le R)
  have hE : (sumCanonicalDAG R hQ).E.card ≤ (relSupport R).card ^ 2 := by
    calc
      (sumCanonicalDAG R hQ).E.card ≤ (relQuotientHasseArcs R).card := card_image_le
      _ ≤ (relQuotient R).card * (relQuotient R).card := card_relQuotientHasseArcs_le R
      _ ≤ (relSupport R).card * (relSupport R).card :=
        Nat.mul_le_mul (card_relQuotient_le R) (card_relQuotient_le R)
      _ = (relSupport R).card ^ 2 := by rw [sq]
  exact ⟨hV, hE⟩

end CanonicalDAGDef
end Papers.arxiv_2606_16963
