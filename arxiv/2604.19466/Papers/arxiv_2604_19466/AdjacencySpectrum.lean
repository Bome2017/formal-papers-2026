module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjiang Bu, Haotian Zeng, Qingying
   Zhang, "The eigenvector centrality of hypergraphs", arXiv:2604.19466 (v1),
   https://arxiv.org/abs/2604.19466. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Component
public import Papers.arxiv_2604_19466.Defs

/-!
# Adjacency Tensor Contraction and Weak Irreducibility of Non-Uniform Hypergraphs

Formalizes the structural and algebraic properties of the unified order-`(s(H) + 1)` hypergraph
adjacency tensor `adjacencyTensor H` from Section 3 (*Eigenvector centrality of hypergraphs*) of
Changjiang Bu, Haotian Zeng, and Qingying Zhang, *The eigenvector centrality of hypergraphs*
(`arXiv:2604.19466v1`):

1. **Multinomial fiber counting**: exact cardinality `s! / ((s / (k - 1))!)^(k - 1)` of index
   tails realizing `(s / (k - 1)) • (e \ {i})` and product evaluation along each fiber.
2. **Uniform hypergraph reduction** (Remark 3.4): when `H` is `r`-uniform (`2 ≤ r`,
   `E(H).Nonempty`), `adjacencyTensor H` coincides entrywise (along `Fin.cast`) with the
   Cooper–Dutle / Benson uniform adjacency tensor `H.adjTensor r`.
3. **Weak irreducibility characterization** (Theorem 3.5): `(adjacencyTensor H)` is
   weakly irreducible (and `(adjacencyTensor H).digraph` is strongly connected) if and only if `H`
   is connected.
4. **Multinomial contraction identity and eigenvector reformulation** (Equations
   (3.4)–(3.5) in the proof of Theorem 3.6): `contract (adjacencyTensor H)`
   evaluates the polynomial-lifted geometric-mean sum of Equation (3.3), identifying
   solutions of Equation (3.3) with eigenvectors of `adjacencyTensor H`.

## Main declarations

* `Papers.arxiv_2604_19466.adjacencyTensor_cast_eq_adjTensor`: Remark 3.4 uniform reduction.
* `Papers.arxiv_2604_19466.edgeSet_nonempty_iff_nontrivial`,
  `Papers.arxiv_2604_19466.digraph_adjacencyTensor_adj_iff`,
  `Papers.arxiv_2604_19466.isStronglyConnected_digraph_adjacencyTensor_iff`,
  `Papers.arxiv_2604_19466.isWeaklyIrreducible_adjacencyTensor_iff`,
  `Papers.arxiv_2604_19466.not_isWeaklyReducible_adjacencyTensor_iff`:
  Theorem 3.5.
* `Papers.arxiv_2604_19466.contract_adjacencyTensor_eq_sum_incEdgeFinset`,
  `Papers.arxiv_2604_19466.contract_adjacencyTensor_apply`,
  `Papers.arxiv_2604_19466.satisfiesLiftedCentralityEq_iff_isEigenvector`:
  Equations (3.4)–(3.5).

## Source correspondence

* `1126.tex`, Section 3 (lines 300–348):
  Remark 3.4 (lines 300–309) -> `adjacencyTensor_cast_eq_adjTensor`;
  Theorem 3.5 (lines 312–322) -> `digraph_adjacencyTensor_adj_iff`,
  `isStronglyConnected_digraph_adjacencyTensor_iff`, `isWeaklyIrreducible_adjacencyTensor_iff`;
  Equations (3.4)–(3.5) in Proof of Theorem 3.6 (lines 330–348) ->
  `contract_adjacencyTensor_apply`, `satisfiesLiftedCentralityEq_iff_isEigenvector`.
-/

public section

namespace Papers.arxiv_2604_19466

open Finset Hypergraph Hypermatrix Relation

/-! ### Multinomial fiber counting and product evaluation -/

section MultinomialFiber

private lemma prod_tail_of_multiset_eq_nsmul {V : Type*} {s q : ℕ}
    {S : Finset V} {t : Fin s → V} (ht : Finset.univ.val.map t = q • S.val) (y : V → ℝ) :
    ∏ j : Fin s, y (t j) = (∏ v ∈ S, y v) ^ q := by
  have h1 : ∏ j : Fin s, y (t j) = ((Finset.univ.val.map t).map y).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [h1, ht, Multiset.map_nsmul, Multiset.prod_nsmul, Finset.prod_eq_multiset_prod]

private lemma multiset_map_univ_eq_iff {V : Type*} [DecidableEq V] {s : ℕ}
    (t : Fin s → V) (M : Multiset V) :
    Finset.univ.val.map t = M ↔
      ∀ v : V, #(Finset.univ.filter fun j : Fin s ↦ t j = v) = M.count v := by
  rw [Multiset.ext]
  refine forall_congr' fun v ↦ ?_
  rw [Multiset.count_map]
  have hcard : (Finset.univ.val.filter fun a : Fin s ↦ v = t a).card =
      #(Finset.univ.filter fun j : Fin s ↦ t j = v) := by
    rw [Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun _ _ ↦ eq_comm
  rw [hcard]

private lemma count_nsmul_finset {V : Type*} [DecidableEq V] (q : ℕ) (S : Finset V) (v : V) :
    Multiset.count v (q • S.val) = if v ∈ S then q else 0 := by
  rw [Multiset.count_nsmul, Multiset.count_eq_of_nodup S.nodup]
  simp [Finset.mem_val]

private lemma card_multiset_fiber_mul_factorial_pow {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (q : ℕ) :
    ∀ (s : ℕ), #S * q = s →
      #{t : Fin s → V | Finset.univ.val.map t = q • S.val} * (q.factorial ^ #S) =
        s.factorial := by
  induction S using Finset.induction_on with
  | empty =>
    intro s hs
    simp only [Finset.card_empty, zero_mul] at hs
    subst hs
    have hcard : #{t : Fin 0 → V | Finset.univ.val.map t = q • (∅ : Finset V).val} = 1 := by
      have heq : (Finset.univ.filter fun t : Fin 0 → V ↦
          Finset.univ.val.map t = q • (∅ : Finset V).val) = Finset.univ := by
        ext t
        simp
      rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    rw [hcard]
    simp
  | @insert a S ha ih =>
    intro s hs
    rw [Finset.card_insert_of_notMem ha] at hs
    have hs_add : #S * q + q = s := by linarith [add_mul (#S) 1 q]
    have hqs : q ≤ s := by omega
    have hs' : #S * q = s - q := by omega
    let Fib : Finset (Fin s → V) :=
      Finset.univ.filter fun t : Fin s → V ↦
        Finset.univ.val.map t = q • (insert a S).val
    let Sub : Finset (Finset (Fin s)) := (Finset.univ : Finset (Fin s)).powersetCard q
    have hpart : #Fib = ∑ A ∈ Sub,
        #(Fib.filter fun t ↦ (Finset.univ.filter fun j : Fin s ↦ t j = a) = A) := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext t
        simp only [Finset.mem_biUnion, Finset.mem_filter, Sub, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        refine ⟨fun ht ↦ ⟨_, ?_, ht, rfl⟩, fun ⟨_, _, ht, _⟩ ↦ ht⟩
        have htMap : Finset.univ.val.map t = q • (insert a S).val :=
          (Finset.mem_filter.mp ht).2
        have hcnt := (multiset_map_univ_eq_iff t _).mp htMap a
        rw [count_nsmul_finset] at hcnt
        simpa using hcnt
      · intro A₁ _ A₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        exact hne ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2)
    have hslice : ∀ A ∈ Sub,
        #(Fib.filter fun t ↦ (Finset.univ.filter fun j : Fin s ↦ t j = a) = A) =
          #{t' : Fin (s - q) → V | Finset.univ.val.map t' = q • S.val} := by
      intro A hA
      have hcardA : #A = q := (Finset.mem_powersetCard.mp hA).2
      have hcardCompl : Fintype.card ↥(Aᶜ : Finset (Fin s)) = s - q := by
        rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hcardA]
      let eCompl : Fin (s - q) ≃ {j : Fin s // j ∈ Aᶜ} :=
        (Fintype.equivFinOfCardEq hcardCompl).symm
      refine Finset.card_bij
        (fun t _ ↦ fun k : Fin (s - q) ↦ t (eCompl k).1)
        (fun t ht ↦ ?_)
        (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
        (fun t' ht' ↦ ?_)
      · rcases Finset.mem_filter.mp ht with ⟨htFib, hAt⟩
        have mem_A_iff : ∀ j : Fin s, j ∈ A ↔ t j = a := fun j ↦ by simp [← hAt]
        have htMap : Finset.univ.val.map t = q • (insert a S).val :=
          (Finset.mem_filter.mp htFib).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (multiset_map_univ_eq_iff _ _).mpr fun v ↦ ?_⟩
        rw [count_nsmul_finset]
        by_cases hva : v = a
        · subst hva
          simp only [ha, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
            Finset.mem_filter, Finset.mem_univ, true_and]
          intro k htk
          exact (Finset.mem_compl.mp (eCompl k).2) ((mem_A_iff (eCompl k).1).mpr htk)
        · have h1 : #(Finset.univ.filter fun k : Fin (s - q) ↦ t (eCompl k).1 = v) =
              #(Aᶜ.filter fun j : Fin s ↦ t j = v) :=
            Finset.card_bij (fun k _ ↦ (eCompl k).1)
              (fun k hk ↦ Finset.mem_filter.mpr ⟨(eCompl k).2, (Finset.mem_filter.mp hk).2⟩)
              (fun k₁ _ k₂ _ h ↦ eCompl.injective (Subtype.ext h))
              (fun j hj ↦ ⟨eCompl.symm ⟨j, (Finset.mem_filter.mp hj).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  simpa using (Finset.mem_filter.mp hj).2⟩,
                by simp⟩)
          have h2 : #(Aᶜ.filter fun j : Fin s ↦ t j = v) =
              #(Finset.univ.filter fun j : Fin s ↦ t j = v) := by
            congr 1
            ext j
            simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and,
              and_iff_right_iff_imp]
            intro htv hjA
            exact hva (htv.symm.trans ((mem_A_iff j).mp hjA))
          have hcnt := (multiset_map_univ_eq_iff t _).mp htMap v
          rw [count_nsmul_finset] at hcnt
          simp only [Finset.mem_insert, hva, false_or] at hcnt
          rw [h1, h2, hcnt]
      · rcases Finset.mem_filter.mp ht₁ with ⟨_, hAt₁⟩
        rcases Finset.mem_filter.mp ht₂ with ⟨_, hAt₂⟩
        have mem_A₁ : ∀ j : Fin s, j ∈ A ↔ t₁ j = a := fun j ↦ by simp [← hAt₁]
        have mem_A₂ : ∀ j : Fin s, j ∈ A ↔ t₂ j = a := fun j ↦ by simp [← hAt₂]
        funext j
        by_cases hj : j ∈ A
        · exact ((mem_A₁ j).mp hj).trans ((mem_A₂ j).mp hj).symm
        · have hjc : j ∈ Aᶜ := Finset.mem_compl.mpr hj
          have hk := congrFun heq (eCompl.symm ⟨j, hjc⟩)
          simpa using hk
      · have ht'Map : Finset.univ.val.map t' = q • S.val := (Finset.mem_filter.mp ht').2
        let t : Fin s → V := fun j ↦
          if hj : j ∈ A then a else t' (eCompl.symm ⟨j, Finset.mem_compl.mpr hj⟩)
        have hAt : (Finset.univ.filter fun j : Fin s ↦ t j = a) = A := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, t]
          by_cases hj : j ∈ A
          · simp [hj]
          · simp only [hj, ↓reduceDIte, iff_false]
            intro hta
            have hcnt := (multiset_map_univ_eq_iff t' _).mp ht'Map a
            rw [count_nsmul_finset] at hcnt
            simp only [ha, ↓reduceIte] at hcnt
            have hmem : eCompl.symm ⟨j, Finset.mem_compl.mpr hj⟩ ∈
                Finset.univ.filter (fun k : Fin (s - q) ↦ t' k = a) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hta⟩
            exact Finset.card_ne_zero_of_mem hmem hcnt
        refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hAt⟩, ?_⟩
        · rw [multiset_map_univ_eq_iff]
          intro v
          rw [count_nsmul_finset]
          by_cases hva : v = a
          · subst hva
            simp only [Finset.mem_insert_self, ↓reduceIte]
            rw [hAt, hcardA]
          · simp only [Finset.mem_insert, hva, false_or]
            have hcnt := (multiset_map_univ_eq_iff t' _).mp ht'Map v
            rw [count_nsmul_finset] at hcnt
            rw [← hcnt]
            refine Finset.card_bij
              (fun j hj ↦ eCompl.symm ⟨j, Finset.mem_compl.mpr fun hjA ↦
                hva (by have h := (Finset.mem_filter.mp hj).2; simp [t, hjA] at h; exact h.symm)⟩)
              (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have h := (Finset.mem_filter.mp hj).2
                have hjA : j ∉ A := fun hjA ↦ hva (by simp [t, hjA] at h; exact h.symm)
                simpa [t, hjA] using h⟩)
              (fun j₁ _ j₂ _ heq ↦ congrArg Subtype.val (eCompl.symm.injective heq))
              (fun k hk ↦ ⟨(eCompl k).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hjA : (eCompl k).1 ∉ A := Finset.mem_compl.mp (eCompl k).2
                simpa [t, hjA] using (Finset.mem_filter.mp hk).2⟩, by simp⟩)
        · funext k
          have hjA : (eCompl k).1 ∉ A := Finset.mem_compl.mp (eCompl k).2
          simp [t, hjA]
    change #Fib * q.factorial ^ #(insert a S) = s.factorial
    rw [Finset.card_insert_of_notMem ha, hpart, Finset.sum_congr rfl hslice, Finset.sum_const,
      smul_eq_mul, show #Sub = s.choose q from Finset.card_powersetCard q Finset.univ |>.trans
        (by simp), pow_succ',
      show s.choose q * #{t' : Fin (s - q) → V | Finset.univ.val.map t' = q • S.val} *
          (q.factorial * q.factorial ^ #S) =
        s.choose q * q.factorial *
          (#{t' : Fin (s - q) → V | Finset.univ.val.map t' = q • S.val} * q.factorial ^ #S)
        by ring,
      ih (s - q) hs', Nat.choose_mul_factorial_mul_factorial hqs]

end MultinomialFiber

/-! ### Remark 3.4: Reduction of `adjacencyTensor` on `r`-uniform hypergraphs -/

section UniformReduction

variable {V : Type*} [Fintype V]

/-- **Remark 3.4 (Uniform hypergraph reduction of `𝒜_H`)**: for an `r`-uniform hypergraph `H`
(`2 ≤ r`, `E(H).Nonempty`), `lcmOrder H = r - 1` and `adjacencyTensor H` coincides entrywise
(along `Fin.cast`) with the `r`-uniform adjacency tensor `H.adjTensor r` (`1 / (r - 1)!` on
hyperedges and `0` otherwise). -/
theorem adjacencyTensor_cast_eq_adjTensor {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r)
    (hU : H.IsUniform r) (hE : E(H).Nonempty) (m : Fin r → V) :
    adjacencyTensor H (m ∘ Fin.cast (by have := lcmOrder_of_isUniform hU hE; omega)) =
      H.adjTensor r m := by
  classical
  have hs : lcmOrder H = r - 1 := lcmOrder_of_isUniform hU hE
  have hord : lcmOrder H + 1 = r := by omega
  have h2 : ∀ f ∈ E(H), 2 ≤ f.ncard := fun f hf ↦ by rw [hU.ncard_eq hf]; exact hr
  let m' : Fin (lcmOrder H + 1) → V := m ∘ Fin.cast hord
  have himg : ((Finset.univ.image m' : Finset V) : Set V) = Set.range m := by
    ext v
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, m',
      Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hord i, hi⟩,
      fun ⟨j, hj⟩ ↦ ⟨Fin.cast hord.symm j, by simpa using hj⟩⟩
  rw [Hypergraph.adjTensor_apply]
  by_cases hmem : Set.range m ∈ E(H)
  · set e : Finset V := Finset.univ.image m'
    have heE : (e : Set V) ∈ E(H) := by rwa [himg]
    have heFin : e ∈ H.edgeFinset := Hypergraph.mem_edgeFinset.mpr heE
    have hcard_e : #e = r := hU.card_eq_of_mem_edgeFinset heFin
    have hinj : Function.Injective m' := by
      have hcard_eq : #(Finset.univ.image m') = #(Finset.univ : Finset (Fin (lcmOrder H + 1))) := by
        change #e = _
        rw [hcard_e, Finset.card_univ, Fintype.card_fin, hord]
      exact Set.injOn_univ.mp (by simpa using Finset.card_image_iff.mp hcard_eq)
    have hdiv : lcmOrder H / (#e - 1) = 1 := by
      rw [hs, hcard_e, Nat.div_self (by omega)]
    have hseq : IsHyperedgeIndexSeq H e m' := by
      rw [isHyperedgeIndexSeq_def]
      refine ⟨heFin, by omega, Finset.mem_image_of_mem m' (Finset.mem_univ 0), ?_⟩
      rw [hdiv, one_smul, Multiset.ext]
      intro v
      have hnodup_lhs : (Finset.univ.val.map (Fin.tail m')).Nodup :=
        Finset.univ.nodup.map fun j₁ j₂ h ↦ Fin.succ_injective _ (hinj h)
      have hnodup_rhs : (e.erase (m' 0)).val.Nodup := (e.erase (m' 0)).nodup
      have hlhs : Multiset.count v (Finset.univ.val.map (Fin.tail m')) =
          if v ∈ Finset.univ.val.map (Fin.tail m') then 1 else 0 :=
        Multiset.count_eq_of_nodup hnodup_lhs
      have hrhs : Multiset.count v (e.erase (m' 0)).val =
          if v ∈ (e.erase (m' 0)).val then 1 else 0 :=
        Multiset.count_eq_of_nodup hnodup_rhs
      have hmem_iff : v ∈ Finset.univ.val.map (Fin.tail m') ↔ v ∈ (e.erase (m' 0)).val := by
        simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Fin.tail,
          Finset.mem_erase, e, Finset.mem_image]
        refine ⟨?_, ?_⟩
        · rintro ⟨j, rfl⟩
          exact ⟨fun h ↦ Fin.succ_ne_zero j (hinj h), ⟨j.succ, rfl⟩⟩
        · rintro ⟨hne, ⟨idx, rfl⟩⟩
          have hidx0 : idx ≠ 0 := fun h0 ↦ hne (congrArg m' h0)
          exact ⟨idx.pred hidx0, by simp⟩
      rw [hlhs, hrhs]
      split_ifs <;> tauto
    simp only [hmem, ↓reduceIte]
    rw [show adjacencyTensor H (m ∘ Fin.cast hord) = adjacencyTensor H m' from rfl,
      adjacencyTensor_eq_of_isHyperedgeIndexSeq h2 hseq, hdiv, hs,
      Nat.factorial_one, Nat.cast_one, one_pow]
  · simp only [hmem, ↓reduceIte]
    apply adjacencyTensor_eq_zero_of_not_exists
    rintro ⟨e, he⟩
    have heq : e = Finset.univ.image m' := eq_image_of_isHyperedgeIndexSeq (one_le_lcmOrder h2) he
    have heE : (e : Set V) ∈ E(H) :=
      Hypergraph.mem_edgeFinset.mp ((isHyperedgeIndexSeq_def H e m').mp he).1
    rw [heq, himg] at heE
    exact hmem heE

end UniformReduction

/-! ### Theorem 3.5: Weak irreducibility iff hypergraph connectivity -/

section ConnectivityEquivalence

/-- In a connected hypergraph with `V(H) = Set.univ` and hyperedges of size at least `2`,
`E(H).Nonempty` is equivalent to `Nontrivial V`. -/
theorem edgeSet_nonempty_iff_nontrivial {V : Type*} {H : Hypergraph V} (hV : V(H) = Set.univ)
    (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) (hConn : H.IsConnected) :
    E(H).Nonempty ↔ Nontrivial V := by
  constructor
  · rintro ⟨e, he⟩
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    have hle : e.ncard ≤ 1 := Set.ncard_le_one_of_subsingleton e
    have hge : 2 ≤ e.ncard := h2 e he
    omega
  · rintro ⟨⟨u, v, huv⟩⟩
    have hreach := (Hypergraph.isConnected_def H |>.mp hConn).2 (hV ▸ Set.mem_univ u)
      (hV ▸ Set.mem_univ v)
    have hrt : ReflTransGen H.Adj u v := (Hypergraph.vertReachable_def H u v |>.mp hreach).2.2
    rcases reflTransGen_iff_eq_or_transGen.mp hrt with rfl | htr
    · exact absurd rfl huv
    · obtain ⟨_, hadj, -⟩ := TransGen.head'_iff.mp htr
      obtain ⟨e, he, -⟩ := hadj
      exact ⟨e, he⟩

variable {V : Type*} [Fintype V]

/-- An arc `(u, v)` belongs to `(adjacencyTensor H).digraph` (for a hypergraph whose edges all have
size at least `2`) if and only if `u ≠ v` and `u, v` share a hyperedge of `H`. -/
theorem digraph_adjacencyTensor_adj_iff {H : Hypergraph V} (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard)
    (u v : V) :
    (adjacencyTensor H).digraph.Adj u v ↔ u ≠ v ∧ H.Adj u v := by
  classical
  rw [Hypermatrix.digraph_adj]
  constructor
  · rintro ⟨m, hm_ne, ⟨_, rfl⟩, j, hj1, rfl⟩
    obtain ⟨e, hm⟩ := (adjacencyTensor_ne_zero_iff h2 m).mp hm_ne
    rcases (isHyperedgeIndexSeq_def H e m).mp hm with ⟨he, _, hm0, hms⟩
    have hj0 : j ≠ 0 := fun h ↦ by simp [h] at hj1
    let r : Fin (lcmOrder H) := j.pred hj0
    have hmr : m j = Fin.tail m r := by simp [Fin.tail, r]
    have hmem : m j ∈ Finset.univ.val.map (Fin.tail m) :=
      Multiset.mem_map.mpr ⟨r, Finset.mem_univ r, hmr.symm⟩
    rw [hms] at hmem
    have hver : m j ∈ e.erase (m 0) := Finset.mem_val.mp (Multiset.mem_of_mem_nsmul hmem)
    rcases Finset.mem_erase.mp hver with ⟨hne, hje⟩
    exact ⟨hne.symm, (e : Set V), Hypergraph.mem_edgeFinset.mp he, hm0, hje⟩
  · rintro ⟨huv, s_edge, hsE, hu, hv⟩
    let e : Finset V := (Set.toFinite s_edge).toFinset
    have he_coe : (e : Set V) = s_edge := Set.Finite.coe_toFinset _
    have heFin : e ∈ H.edgeFinset := Hypergraph.mem_edgeFinset.mpr (he_coe ▸ hsE)
    have hue : u ∈ e := by simpa [e] using hu
    have hve : v ∈ e.erase u := Finset.mem_erase.mpr ⟨huv.symm, by simpa [e] using hv⟩
    have hcard2 : 2 ≤ #e := by
      have h := h2 s_edge hsE
      rwa [← he_coe, Set.ncard_coe_finset] at h
    have hdvd : #e - 1 ∣ lcmOrder H := dvd_lcmOrder_of_mem_edgeFinset heFin
    set q : ℕ := lcmOrder H / (#e - 1)
    have hmul : #(e.erase u) * q = lcmOrder H := by
      rw [Finset.card_erase_of_mem hue]
      exact Nat.mul_div_cancel' hdvd
    have hcnt := card_multiset_fiber_mul_factorial_pow (e.erase u) q (lcmOrder H) hmul
    have hcard_pos : 0 < #{t : Fin (lcmOrder H) → V |
        Finset.univ.val.map t = q • (e.erase u).val} := by
      by_contra h0
      simp only [not_lt, Nat.le_zero_eq] at h0
      rw [h0, zero_mul] at hcnt
      exact Nat.factorial_ne_zero (lcmOrder H) hcnt.symm
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hcard_pos
    have htMap : Finset.univ.val.map t = q • (e.erase u).val := (Finset.mem_filter.mp ht).2
    let m : Fin (lcmOrder H + 1) → V := Fin.cons u t
    have hseq : IsHyperedgeIndexSeq H e m := by
      rw [isHyperedgeIndexSeq_def]
      exact ⟨heFin, hcard2, hue, by simpa [m] using htMap⟩
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (one_le_lcmOrder h2) hdvd) (by omega)
    have hv_nsmul : v ∈ q • (e.erase u).val :=
      Multiset.mem_nsmul.mpr ⟨hq_pos.ne', Finset.mem_val.mpr hve⟩
    rw [← htMap, Multiset.mem_map] at hv_nsmul
    obtain ⟨r, -, htr⟩ := hv_nsmul
    refine ⟨m, (adjacencyTensor_ne_zero_iff h2 m).mpr ⟨e, hseq⟩, ⟨Nat.succ_pos _, rfl⟩,
      r.succ, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
    simpa [m] using htr

/-- `(adjacencyTensor H).digraph` is strongly connected if and only if `H` is connected. -/
theorem isStronglyConnected_digraph_adjacencyTensor_iff [Nonempty V] {H : Hypergraph V}
    (hV : V(H) = Set.univ) (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) :
    (adjacencyTensor H).digraph.IsStronglyConnected ↔ H.IsConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen, Hypergraph.isConnected_def]
  have hVne : V(H).Nonempty := hV ▸ Set.univ_nonempty
  have hstep : ∀ {a b : V}, ReflTransGen (adjacencyTensor H).digraph.Adj a b →
      ReflTransGen H.Adj a b := by
    intro a b hpath
    induction hpath with
    | refl => exact ReflTransGen.refl
    | tail _ hadj ih =>
      exact ih.tail ((digraph_adjacencyTensor_adj_iff h2 _ _).mp hadj).2
  refine ⟨fun h ↦ ⟨hVne, fun u hu v hv ↦ ?_⟩, fun ⟨_, h⟩ u v ↦ ?_⟩
  · exact (Hypergraph.vertReachable_def H u v).mpr ⟨hu, hv, hstep (h u v)⟩
  · have hreach : ReflTransGen H.Adj u v :=
      (Hypergraph.vertReachable_def H u v |>.mp
        (h (hV ▸ Set.mem_univ u) (hV ▸ Set.mem_univ v))).2.2
    induction hreach with
    | refl => exact ReflTransGen.refl
    | @tail b c _ hadj ih =>
      by_cases hbc : b = c
      · exact hbc ▸ ih
      · exact ih.tail ((digraph_adjacencyTensor_adj_iff h2 b c).mpr ⟨hbc, hadj⟩)

/-- **Theorem 3.5**: for a hypergraph `H` on a finite nonempty vertex set
`V(H) = Set.univ` with hyperedges of cardinality at least `2`, the adjacency tensor
`adjacencyTensor H` is weakly irreducible if and only if `H` is connected. -/
theorem isWeaklyIrreducible_adjacencyTensor_iff [Nonempty V] {H : Hypergraph V}
    (hV : V(H) = Set.univ) (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) :
    (adjacencyTensor H).IsWeaklyIrreducible ↔ H.IsConnected := by
  rw [isWeaklyIrreducible_iff_isStronglyConnected_digraph (two_le_lcmOrder_succ h2)
      (isNonneg_adjacencyTensor H),
    isStronglyConnected_digraph_adjacencyTensor_iff hV h2]

/-- Support-based formulation of Theorem 3.5 via `¬ IsWeaklyReducible`. -/
theorem not_isWeaklyReducible_adjacencyTensor_iff [Nonempty V] {H : Hypergraph V}
    (hV : V(H) = Set.univ) (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) :
    ¬ IsWeaklyReducible (adjacencyTensor H) ↔ H.IsConnected := by
  rw [not_isWeaklyReducible_iff_isWeaklyIrreducible (isNonneg_adjacencyTensor H),
    isWeaklyIrreducible_adjacencyTensor_iff hV h2]

end ConnectivityEquivalence

/-! ### Equations (3.4)–(3.5): Multinomial contraction identity -/

section ContractionIdentity

variable {V : Type*} [Fintype V]

/-- Slice-free sum form of `contract (adjacencyTensor H) y i` over `H.incEdgeFinset i`. -/
theorem contract_adjacencyTensor_eq_sum_incEdgeFinset {H : Hypergraph V}
    (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) (y : V → ℝ) (i : V) :
    contract (adjacencyTensor H) y i =
      ∑ e ∈ H.incEdgeFinset i, (edgeComplementProd y e i) ^ (lcmOrder H / (#e - 1)) := by
  classical
  rw [contract_apply_succ]
  set s : ℕ := lcmOrder H
  let supp : Finset (Fin s → V) :=
    Finset.univ.filter fun t : Fin s → V ↦ ∃ e : Finset V, IsHyperedgeIndexSeq H e (Fin.cons i t)
  have hsum_supp :
      ∑ t : Fin s → V, adjacencyTensor H (Fin.cons i t) * ∏ j : Fin s, y (t j) =
        ∑ t ∈ supp, adjacencyTensor H (Fin.cons i t) * ∏ j : Fin s, y (t j) := by
    rw [← Finset.sum_subset (Finset.subset_univ supp)]
    intro t _ ht
    have hno : ¬ ∃ e : Finset V, IsHyperedgeIndexSeq H e (Fin.cons i t) := by
      simpa [supp] using ht
    rw [adjacencyTensor_eq_zero_of_not_exists hno, zero_mul]
  rw [hsum_supp]
  let fiberOf : Finset V → Finset (Fin s → V) := fun e ↦
    Finset.univ.filter fun t : Fin s → V ↦
      Finset.univ.val.map t = (s / (#e - 1)) • (e.erase i).val
  have hbi : (H.incEdgeFinset i).biUnion fiberOf = supp := by
    ext t
    simp only [Finset.mem_biUnion, Hypergraph.mem_incEdgeFinset, fiberOf, Finset.mem_filter,
      Finset.mem_univ, true_and, supp]
    constructor
    · rintro ⟨e, ⟨heE, hi⟩, htMap⟩
      have hcard2 : 2 ≤ #e := by
        have h := h2 (e : Set V) heE
        rwa [Set.ncard_coe_finset] at h
      exact ⟨e, (isHyperedgeIndexSeq_def H e (Fin.cons i t)).mpr
        ⟨Hypergraph.mem_edgeFinset.mpr heE, hcard2, hi, by simpa using htMap⟩⟩
    · rintro ⟨e, heSeq⟩
      rcases (isHyperedgeIndexSeq_def H e (Fin.cons i t)).mp heSeq with ⟨heFin, _, hi, htMap⟩
      exact ⟨e, ⟨Hypergraph.mem_edgeFinset.mp heFin, by simpa using hi⟩, by simpa using htMap⟩
  have hdisj : (H.incEdgeFinset i : Set (Finset V)).PairwiseDisjoint fiberOf := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint (fiberOf e₁) (fiberOf e₂)
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    have hs1 : 1 ≤ s := one_le_lcmOrder h2
    have hseq₁ : IsHyperedgeIndexSeq H e₁ (Fin.cons i t) := by
      rcases Hypergraph.mem_incEdgeFinset.mp he₁ with ⟨he₁E, hi₁⟩
      have hc₁ : 2 ≤ #e₁ := by
        have h := h2 (e₁ : Set V) he₁E
        rwa [Set.ncard_coe_finset] at h
      exact (isHyperedgeIndexSeq_def H e₁ (Fin.cons i t)).mpr
        ⟨Hypergraph.mem_edgeFinset.mpr he₁E, hc₁, hi₁,
         by simpa using (Finset.mem_filter.mp ht₁).2⟩
    have hseq₂ : IsHyperedgeIndexSeq H e₂ (Fin.cons i t) := by
      rcases Hypergraph.mem_incEdgeFinset.mp he₂ with ⟨he₂E, hi₂⟩
      have hc₂ : 2 ≤ #e₂ := by
        have h := h2 (e₂ : Set V) he₂E
        rwa [Set.ncard_coe_finset] at h
      exact (isHyperedgeIndexSeq_def H e₂ (Fin.cons i t)).mpr
        ⟨Hypergraph.mem_edgeFinset.mpr he₂E, hc₂, hi₂,
         by simpa using (Finset.mem_filter.mp ht₂).2⟩
    exact hne ((eq_image_of_isHyperedgeIndexSeq hs1 hseq₁).trans
      (eq_image_of_isHyperedgeIndexSeq hs1 hseq₂).symm)
  rw [← hbi, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rcases Hypergraph.mem_incEdgeFinset.mp he with ⟨heE, hi⟩
  have heFin : e ∈ H.edgeFinset := Hypergraph.mem_edgeFinset.mpr heE
  have hcard2 : 2 ≤ #e := by
    have h := h2 (e : Set V) heE
    rwa [Set.ncard_coe_finset] at h
  set q : ℕ := s / (#e - 1)
  have hterm : ∀ t ∈ fiberOf e,
      adjacencyTensor H (Fin.cons i t) * (∏ j : Fin s, y (t j)) =
        (((q.factorial : ℝ) ^ (#e - 1)) / (s.factorial : ℝ)) *
          (edgeComplementProd y e i) ^ q := by
    intro t ht
    have htMap : Finset.univ.val.map t = q • (e.erase i).val := (Finset.mem_filter.mp ht).2
    have hseq : IsHyperedgeIndexSeq H e (Fin.cons i t) :=
      (isHyperedgeIndexSeq_def H e (Fin.cons i t)).mpr ⟨heFin, hcard2, hi, by simpa using htMap⟩
    rw [adjacencyTensor_eq_of_isHyperedgeIndexSeq h2 hseq,
      prod_tail_of_multiset_eq_nsmul htMap y, edgeComplementProd_def]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hdvd : #e - 1 ∣ s := dvd_lcmOrder_of_mem_edgeFinset heFin
  have hmul : #(e.erase i) * q = s := by
    rw [Finset.card_erase_of_mem hi]
    exact Nat.mul_div_cancel' hdvd
  have hcnt := card_multiset_fiber_mul_factorial_pow (e.erase i) q s hmul
  rw [Finset.card_erase_of_mem hi] at hcnt
  have hcnt_real : (↑(#(fiberOf e)) : ℝ) * ((q.factorial : ℝ) ^ (#e - 1)) = (s.factorial : ℝ) := by
    exact_mod_cast hcnt
  have hs_ne : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  calc (↑(#(fiberOf e)) : ℝ) *
        ((((q.factorial : ℝ) ^ (#e - 1)) / (s.factorial : ℝ)) * (edgeComplementProd y e i) ^ q)
      = (((↑(#(fiberOf e)) : ℝ) * ((q.factorial : ℝ) ^ (#e - 1))) / (s.factorial : ℝ)) *
          (edgeComplementProd y e i) ^ q := by ring
    _ = ((s.factorial : ℝ) / (s.factorial : ℝ)) * (edgeComplementProd y e i) ^ q := by
          rw [hcnt_real]
    _ = (edgeComplementProd y e i) ^ q := by rw [div_self hs_ne, one_mul]

/-- **Contraction identity** (Section 3, proof of Theorem 3.6, lines 331–337):
`(𝒜_H y^s)_i = ∑_{k = 2}^{rank(H)} ∑_{e ∈ E_k(i)} (y^{e \ {i}})^{s / (k - 1)}`. -/
theorem contract_adjacencyTensor_apply {H : Hypergraph V} (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard)
    (y : V → ℝ) (i : V) :
    contract (adjacencyTensor H) y i =
      ∑ k ∈ Finset.Icc 2 H.maxRank,
        ∑ e ∈ incEdgesOfCard H k i,
          (edgeComplementProd y e i) ^ (lcmOrder H / (k - 1)) := by
  rw [contract_adjacencyTensor_eq_sum_incEdgeFinset h2 y i,
    sum_incEdgeFinset_eq_sum_Icc_incEdgesOfCard h2 i]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun e he ↦ ?_
  rw [(mem_incEdgesOfCard.mp he).2.2]

/-- **Equivalence of Equations (3.3), (3.4), and (3.5)**: when `λ ≠ 0`,
a nonzero vector `y` satisfies `SatisfiesLiftedCentralityEq H lam y` if and only if `y` is an
eigenvector of `adjacencyTensor H` corresponding to `lam`. -/
theorem satisfiesLiftedCentralityEq_iff_isEigenvector {H : Hypergraph V}
    (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) {lam : ℝ} (hlam : lam ≠ 0) {y : V → ℝ} (hy0 : y ≠ 0) :
    SatisfiesLiftedCentralityEq H lam y ↔ (adjacencyTensor H).IsEigenvector lam y := by
  rw [satisfiesLiftedCentralityEq_iff, Hypermatrix.isEigenvector_iff, and_iff_right hy0,
    funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← contract_adjacencyTensor_apply h2 y i, Pi.smul_apply, smul_eq_mul, powVec_apply,
    Nat.add_sub_cancel]
  constructor
  · intro hi
    calc contract (adjacencyTensor H) y i
        = lam * ((1 / lam) * contract (adjacencyTensor H) y i) := by field_simp [hlam]
      _ = lam * y i ^ lcmOrder H := by rw [← hi]
  · intro hi
    rw [hi]
    field_simp [hlam]

end ContractionIdentity

end Papers.arxiv_2604_19466
