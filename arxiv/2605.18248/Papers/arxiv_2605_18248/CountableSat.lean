module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rabinovich, "Decidability of MSO
   Reparameterization over Countable Chains", arXiv:2605.18248,
   https://arxiv.org/abs/2605.18248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18248.ShuffleExact
public import Papers.arxiv_2605_18248.LocalNormalForm

/-!
# Decidability of MSO Satisfiability over Countable Chains

This module establishes the Shelah–Rabin characterization and decidability of the set of rank-`r`
MSO sentence types realized by countable `k`-labelled chains.

## Main definitions

- `Papers.arxiv_2605_18248.singletonChain`, `singletonType`: the 1-element `k`-labelled chain
  with Boolean label vector `lab : Fin k → Bool` and its computable rank-`r` MSO type.
- `Papers.arxiv_2605_18248.countableTypes`: computable `Finset (MSOType k r 0 0)` obtained as
  the least fixed point containing the empty and singleton types and closed under binary sum,
  `ω`-power, `ω*`-power, and dense shuffle.
- `Papers.arxiv_2605_18248.nonemptyCountableTypes`, `hasMinCountableTypes`: computable filters
  for nonempty countable chains (`r ≥ 1`) and countable chains with a minimum element (`r ≥ 2`).
- `Papers.arxiv_2605_18248.isCountableSat`, `isCountableSatFormula`: computable decision
  procedures for MSO satisfiability over countable `k`-labelled chains.

## Main results

- `Papers.arxiv_2605_18248.mem_countableTypes_iff`: exact soundness and completeness of
  `countableTypes k r` via countable condensation.
- `Papers.arxiv_2605_18248.mem_nonemptyCountableTypes_iff`,
  `mem_hasMinCountableTypes_iff`: exact characterizations of nonempty and minimum-having countable
  chain types.
- `Papers.arxiv_2605_18248.isCountableSat_iff`, `isCountableSatFormula_iff`: correctness of the
  computable satisfiability decision procedures.

## References

- S. Shelah, *The monadic theory of order*, Annals of Mathematics 102 (1975), 379–419.
- A. Rabinovich, *Decidability of MSO Reparameterization over Countable Chains*, arXiv:2605.18248.
-/

public section

namespace Papers.arxiv_2605_18248

/-! ### Countable Chain Closure Constructors -/

/-- Countable empty `k`-labelled chain. -/
@[expose]
def CountableChain.empty (k : ℕ) : CountableChain k where
  toChain := Chain.empty k
  countable := inferInstanceAs (Countable Empty)

/-- Singleton `k`-labelled chain with predicate labels `lab : Fin k → Bool`. -/
@[expose]
def singletonChain {k : ℕ} (lab : Fin k → Bool) : Chain.{0} k where
  carrier := Unit
  linearOrder := inferInstance
  pred p _ := lab p = true

/-- Countable singleton `k`-labelled chain with label `lab`. -/
@[expose]
def CountableChain.singleton {k : ℕ} (lab : Fin k → Bool) : CountableChain k where
  toChain := singletonChain lab
  countable := inferInstanceAs (Countable Unit)

/-- Binary concatenation of countable `k`-labelled chains. -/
@[expose]
def CountableChain.sum {k : ℕ} (A B : CountableChain k) : CountableChain k where
  toChain := A.toChain.sum B.toChain
  countable :=
    Function.Injective.countable (f := @ofLex (A.carrier ⊕ B.carrier)) fun _ _ h =>
      ofLex.injective h

/-- Finite power `M^m` of a countable chain. -/
@[expose]
def CountableChain.finPow {k : ℕ} (M : CountableChain k) (m : ℕ) : CountableChain k where
  toChain := M.toChain.finPow m
  countable :=
    Function.Injective.countable (f := fun x => ((ofLex x).1, (ofLex x).2)) fun x y h => by
      apply ofLex.injective
      exact Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2)

/-- `ω`-power of a countable chain. -/
@[expose]
def CountableChain.omegaPow {k : ℕ} (M : CountableChain k) : CountableChain k where
  toChain := M.toChain.omegaPow
  countable :=
    Function.Injective.countable (f := fun x => ((ofLex x).1, (ofLex x).2)) fun x y h => by
      apply ofLex.injective
      exact Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2)

/-- `ω*`-power of a countable chain. -/
@[expose]
def CountableChain.omegaStarPow {k : ℕ} (M : CountableChain k) : CountableChain k where
  toChain := M.toChain.omegaStarPow
  countable :=
    let _ : Countable ℕᵒᵈ := Function.Injective.countable (f := OrderDual.ofDual) fun _ _ h => h
    Function.Injective.countable (f := fun x => ((ofLex x).1, (ofLex x).2)) fun x y h => by
      apply ofLex.injective
      exact Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2)

/-- Dense shuffle of a nonempty finite family of countable chains. -/
@[expose]
def CountableChain.shuffle {k m : ℕ} (hm : 0 < m) (F : Fin m → CountableChain k) :
    CountableChain k where
  toChain := Chain.shuffle hm (fun j => (F j).toChain)
  countable :=
    let _ : Countable ℚ := countable_rat
    let _ : ∀ q : ℚ, Countable (F (denseRatColor hm q)).carrier := fun _ => (F _).countable
    Function.Injective.countable
      (f := @ofLex (Σ q : ℚ, (F (denseRatColor hm q)).carrier)) fun _ _ h => ofLex.injective h

/-- Induced countable subchain on a subset `I`. -/
@[expose]
def CountableChain.restrict {k : ℕ} (M : CountableChain k) (I : Set M.carrier) :
    CountableChain k where
  toChain := M.toChain.restrict I
  countable := inferInstanceAs (Countable I)

/-! ### Computable Singleton Type -/

/-- Auxiliary computable rank-`r` MSO type of the singleton chain `singletonChain lab` with `m`
first-order variables and `n` monadic predicates encoded by `vBool : Fin n → Bool`. -/
def singletonTypeAux {k : ℕ} (lab : Fin k → Bool) :
    (r m n : ℕ) → (Fin n → Bool) → MSOType k r m n
  | 0, m, n, vBool =>
      { ltRel := fun _ _ => false
        eqRel := fun _ _ => true
        predRel := fun p _ => lab p
        setRel := fun j _ => vBool j }
  | r + 1, m, n, vBool =>
      (singletonTypeAux lab 0 m n vBool,
        {singletonTypeAux lab r (m + 1) n vBool},
        {singletonTypeAux lab r m (n + 1) (Fin.snoc vBool false),
         singletonTypeAux lab r m (n + 1) (Fin.snoc vBool true)})

/-- Exact type of `singletonChain lab` at every quantifier rank and arity. -/
theorem chainType_singletonChain {k : ℕ} (lab : Fin k → Bool) :
    ∀ (r m n : ℕ) (v : Fin m → (singletonChain lab).carrier)
      (V : Fin n → Set (singletonChain lab).carrier),
      chainType r (singletonChain lab) v V =
        singletonTypeAux lab r m n
          (fun j => @decide ((() : (singletonChain lab).carrier) ∈ V j)
            (Classical.propDecidable _))
  | 0, m, n, v, V => by
      rw [← MSOType.atomic_zero (chainType 0 (singletonChain lab) v V), chainType_atomic]
      apply AtomicType.ext
      · funext i j; apply Bool.eq_iff_iff.mpr
        rw [AtomicType.ofChain_ltRel]
        simp only [singletonTypeAux]
        exact iff_of_false (by cases v i; cases v j; exact lt_irrefl ()) Bool.false_ne_true
      · funext i j; apply Bool.eq_iff_iff.mpr
        rw [AtomicType.ofChain_eqRel]
        simp only [singletonTypeAux]
        exact iff_of_true (by cases v i; cases v j; rfl) trivial
      · funext p j; apply Bool.eq_iff_iff.mpr
        rw [AtomicType.ofChain_predRel]
        simp only [singletonTypeAux, singletonChain]
      · funext s j; apply Bool.eq_iff_iff.mpr
        rw [AtomicType.ofChain_setRel]
        have hv : v j = (() : (singletonChain lab).carrier) := by cases v j; rfl
        rw [hv]
        simp only [singletonTypeAux, decide_eq_true_eq]
        exact Iff.rfl
  | r + 1, m, n, v, V => by
      have hFst :
          (chainType (r + 1) (singletonChain lab) v V).1 =
            (singletonTypeAux lab (r + 1) m n
              (fun j => @decide ((() : (singletonChain lab).carrier) ∈ V j)
                (Classical.propDecidable _))).1 := by
        have h1 : (chainType (r + 1) (singletonChain lab) v V).1 =
            AtomicType.ofChain (singletonChain lab) v V := by
          rw [← MSOType.atomic_succ, chainType_atomic]
        have h2 : (chainType 0 (singletonChain lab) v V).atomic =
            AtomicType.ofChain (singletonChain lab) v V :=
          chainType_atomic (r := 0) (singletonChain lab) v V
        have h0 := chainType_singletonChain lab 0 m n v V
        rw [MSOType.atomic_zero] at h2
        refine h1.trans (h2.symm.trans (h0.trans ?_))
        simp only [singletonTypeAux]
        apply AtomicType.ext <;> (funext _ _; simp)
      refine Prod.ext hFst (Prod.ext ?_ ?_)
      · ext t
        rw [mem_chainType_foSet]
        simp only [singletonTypeAux, Finset.mem_singleton]
        constructor
        · rintro ⟨x, rfl⟩
          exact chainType_singletonChain lab r (m + 1) n (Fin.snoc v x) V
        · rintro rfl
          exact ⟨(), chainType_singletonChain lab r (m + 1) n (Fin.snoc v ()) V⟩
      · ext t
        rw [mem_chainType_soSet]
        simp only [singletonTypeAux, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨S, rfl⟩
          rw [chainType_singletonChain lab r m (n + 1) v (Fin.snoc V S)]
          by_cases hS : (() : (singletonChain lab).carrier) ∈ S
          · right
            congr 1; funext j
            refine Fin.lastCases ?_ ?_ j
            · simp [hS]
            · intro j₀; simp
          · left
            congr 1; funext j
            refine Fin.lastCases ?_ ?_ j
            · simp [hS]
            · intro j₀; simp
        · rintro (rfl | rfl)
          · refine ⟨∅, ?_⟩
            rw [chainType_singletonChain lab r m (n + 1) v (Fin.snoc V ∅)]
            congr 1; funext j
            refine Fin.lastCases ?_ ?_ j
            · simp only [Fin.snoc_last, decide_eq_false_iff_not]; exact fun h => h
            · intro j₀; simp
          · refine ⟨Set.univ, ?_⟩
            rw [chainType_singletonChain lab r m (n + 1) v (Fin.snoc V Set.univ)]
            congr 1; funext j
            refine Fin.lastCases ?_ ?_ j
            · simp only [Fin.snoc_last, decide_eq_true_eq]; trivial
            · intro j₀; simp

/-- Computable rank-`r` sentence type of the singleton chain with label `lab : Fin k → Bool`. -/
def singletonType {k : ℕ} (r : ℕ) (lab : Fin k → Bool) : MSOType k r 0 0 :=
  singletonTypeAux lab r 0 0 Fin.elim0

/-- The sentence type of `singletonChain lab` equals `singletonType r lab`. -/
theorem chainSentType_singletonChain {k : ℕ} (r : ℕ) (lab : Fin k → Bool) :
    chainSentType r (singletonChain lab) = singletonType r lab := by
  have h := chainType_singletonChain lab r 0 0 Fin.elim0 Fin.elim0
  refine h.trans ?_
  change singletonTypeAux lab r 0 0 _ = singletonTypeAux lab r 0 0 Fin.elim0
  congr 1
  funext j; exact j.elim0

/-- Any empty chain has sentence type `emptyType k r 0`. -/
theorem chainSentType_of_isEmpty {k r : ℕ} {M : Chain.{0} k} (h : IsEmpty M.carrier) :
    chainSentType r M = emptyType k r 0 := by
  let e : ChainEquiv M (Chain.empty k) :=
    { toOrderIso :=
        { toFun := fun x => (h.false x).elim
          invFun := fun x => x.elim
          left_inv := fun x => (h.false x).elim
          right_inv := fun x => x.elim
          map_rel_iff' := fun {x} => (h.false x).elim }
      map_pred := fun _ x => (h.false x).elim }
  exact (chainSentType_congr e r).symm.trans (chainSentType_empty r)

/-- Any chain whose carrier is a singleton `{a}` has sentence type `singletonType r lab`. -/
theorem chainSentType_of_unique {k r : ℕ} {M : Chain.{0} k} (a : M.carrier)
    (hUniq : ∀ x : M.carrier, x = a) :
    chainSentType r M =
      singletonType r (fun p => @decide (M.pred p a) (Classical.propDecidable _)) := by
  classical
  let lab : Fin k → Bool := fun p => decide (M.pred p a)
  let e : ChainEquiv M (singletonChain lab) :=
    { toOrderIso :=
        { toFun := fun _ => ()
          invFun := fun _ => a
          left_inv := fun x => (hUniq x).symm
          right_inv := fun _ => rfl
          map_rel_iff' := fun {x y} => by
            rw [hUniq x, hUniq y]; simp }
      map_pred := fun p x => by
        rw [hUniq x]
        simp [singletonChain, lab] }
  exact (chainSentType_congr e r).symm.trans (chainSentType_singletonChain r lab)

/-! ### Computable Set of Countable Chain Sentence Types -/

/-- Base finset of sentence types: empty chain and all `2^k` singleton chains. -/
def baseCountableTypes (k r : ℕ) : Finset (MSOType k r 0 0) :=
  insert (emptyType k r 0) (Finset.univ.image fun lab : Fin k → Bool => singletonType r lab)

/-- One closure step under binary sum, `ω`-power, `ω*`-power, and nonempty dense shuffle. -/
def countableTypesStep {k r : ℕ} (A : Finset (MSOType k r 0 0)) : Finset (MSOType k r 0 0) :=
  A ∪
    (A ×ˢ A).image (fun p => addType p.1 p.2) ∪
    A.image omegaType ∪
    A.image omegaStarType ∪
    (A.powerset.filter Finset.Nonempty).image shuffleType

/-- Computable finset of all rank-`r` MSO sentence types realized by countable `k`-chains. -/
def countableTypes (k r : ℕ) : Finset (MSOType k r 0 0) :=
  lfpFinset (MSOType.allList k r 0 0).length (baseCountableTypes k r) countableTypesStep

private theorem countableTypesStep_infl {k r : ℕ} (A : Finset (MSOType k r 0 0)) :
    A ⊆ countableTypesStep A := by
  intro t ht
  simp only [countableTypesStep, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl ht)))

private theorem countableTypesStep_mono {k r : ℕ} {A B : Finset (MSOType k r 0 0)} (h : A ⊆ B) :
    countableTypesStep A ⊆ countableTypesStep B := by
  intro t ht
  simp only [countableTypesStep, Finset.mem_union] at ht ⊢
  rcases ht with (((h1 | h2) | h3) | h4) | h5
  · exact Or.inl (Or.inl (Or.inl (Or.inl (h h1))))
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact Or.inl (Or.inl (Or.inl (Or.inr
      (Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨h hp1, h hp2⟩, rfl⟩))))
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h3
    exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨x, h hx, rfl⟩)))
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h4
    exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨x, h hx, rfl⟩))
  · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp h5
    rcases Finset.mem_filter.mp hW with ⟨hWsub, hWne⟩
    exact Or.inr (Finset.mem_image.mpr ⟨W,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.Subset.trans (Finset.mem_powerset.mp hWsub) h), hWne⟩, rfl⟩)

private theorem countableTypes_fixed {k r : ℕ} :
    countableTypesStep (countableTypes k r) ⊆ countableTypes k r :=
  lfpFinset_fixed countableTypesStep_infl (fun _ _ h => countableTypesStep_mono h)
    (fun A => card_le_allList_length A)

theorem emptyType_mem_countableTypes (k r : ℕ) :
    emptyType k r 0 ∈ countableTypes k r :=
  init_subset_lfpFinset countableTypesStep_infl (Finset.mem_insert_self _ _)

theorem singletonType_mem_countableTypes {k r : ℕ} (lab : Fin k → Bool) :
    singletonType r lab ∈ countableTypes k r :=
  init_subset_lfpFinset countableTypesStep_infl
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨lab, Finset.mem_univ _, rfl⟩))

theorem addType_mem_countableTypes {k r : ℕ} {t₁ t₂ : MSOType k r 0 0}
    (h₁ : t₁ ∈ countableTypes k r) (h₂ : t₂ ∈ countableTypes k r) :
    addType t₁ t₂ ∈ countableTypes k r := by
  apply countableTypes_fixed
  simp only [countableTypesStep, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr
    (Finset.mem_image.mpr ⟨(t₁, t₂), Finset.mem_product.mpr ⟨h₁, h₂⟩, rfl⟩))))

theorem omegaType_mem_countableTypes {k r : ℕ} {t : MSOType k r 0 0}
    (ht : t ∈ countableTypes k r) : omegaType t ∈ countableTypes k r := by
  apply countableTypes_fixed
  simp only [countableTypesStep, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨t, ht, rfl⟩)))

theorem omegaStarType_mem_countableTypes {k r : ℕ} {t : MSOType k r 0 0}
    (ht : t ∈ countableTypes k r) : omegaStarType t ∈ countableTypes k r := by
  apply countableTypes_fixed
  simp only [countableTypesStep, Finset.mem_union]
  exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨t, ht, rfl⟩))

theorem shuffleType_mem_countableTypes {k r : ℕ} {W : Finset (MSOType k r 0 0)}
    (hWne : W.Nonempty) (hWsub : W ⊆ countableTypes k r) :
    shuffleType W ∈ countableTypes k r := by
  apply countableTypes_fixed
  simp only [countableTypesStep, Finset.mem_union]
  exact Or.inr (Finset.mem_image.mpr ⟨W,
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hWsub, hWne⟩, rfl⟩)

/-! ### Soundness of `countableTypes` -/

/-- Every type in `countableTypes k r` is realized by a countable `k`-labelled chain. -/
theorem exists_countableChain_of_mem_countableTypes {k r : ℕ} {t : MSOType k r 0 0}
    (ht : t ∈ countableTypes k r) :
    ∃ M : CountableChain k, chainSentType r M.toChain = t := by
  classical
  let Target : Finset (MSOType k r 0 0) :=
    Finset.univ.filter fun s => ∃ M : CountableChain k, chainSentType r M.toChain = s
  have hSub : countableTypes k r ⊆ Target := by
    apply lfpFinset_subset_of_closed
    · intro s hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hs with rfl | hSing
      · exact ⟨CountableChain.empty k, chainSentType_empty r⟩
      · obtain ⟨lab, _, rfl⟩ := Finset.mem_image.mp hSing
        exact ⟨CountableChain.singleton lab, chainSentType_singletonChain r lab⟩
    · intro A hA s hs
      simp only [countableTypesStep, Finset.mem_union] at hs
      rcases hs with (((hAs | hAdd) | hOm) | hOmS) | hSh
      · exact hA hAs
      · obtain ⟨⟨t₁, t₂⟩, hprod, rfl⟩ := Finset.mem_image.mp hAdd
        rcases Finset.mem_product.mp hprod with ⟨h₁, h₂⟩
        obtain ⟨M₁, hM₁⟩ := (Finset.mem_filter.mp (hA h₁)).2
        obtain ⟨M₂, hM₂⟩ := (Finset.mem_filter.mp (hA h₂)).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨M₁.sum M₂, ?_⟩⟩
        exact (chainSentType_sum r M₁.toChain M₂.toChain).trans (by rw [hM₁, hM₂]; rfl)
      · obtain ⟨t₁, h₁, rfl⟩ := Finset.mem_image.mp hOm
        obtain ⟨M₁, hM₁⟩ := (Finset.mem_filter.mp (hA h₁)).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨M₁.omegaPow, ?_⟩⟩
        exact (chainSentType_omegaPow M₁.toChain).trans (congrArg omegaType hM₁)
      · obtain ⟨t₁, h₁, rfl⟩ := Finset.mem_image.mp hOmS
        obtain ⟨M₁, hM₁⟩ := (Finset.mem_filter.mp (hA h₁)).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨M₁.omegaStarPow, ?_⟩⟩
        exact (chainSentType_omegaStarPow M₁.toChain).trans (congrArg omegaStarType hM₁)
      · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hSh
        rcases Finset.mem_filter.mp hW with ⟨hWsub, hWne⟩
        rw [Finset.mem_powerset] at hWsub
        let eW : W ≃ Fin W.card := W.equivFin
        have hwPos : 0 < W.card := Finset.card_pos.mpr hWne
        have hRealW : ∀ i : Fin W.card,
            ∃ M : CountableChain k, chainSentType r M.toChain = (eW.symm i).1 := fun i =>
          (Finset.mem_filter.mp (hA (hWsub (eW.symm i).2))).2
        choose F hF using hRealW
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨CountableChain.shuffle hwPos F, ?_⟩⟩
        refine (chainSentType_shuffle hwPos (fun j => (F j).toChain)).trans ?_
        congr 1
        ext w
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; rw [hF i]; exact (eW.symm i).2
        · intro hw; exact ⟨eW ⟨w, hw⟩, by rw [hF]; simp⟩
  exact (Finset.mem_filter.mp (hSub ht)).2

/-! ### Completeness of `countableTypes` via Countable Condensation -/

private theorem chainSentType_restrict_split {k r : ℕ} (M : Chain.{0} k) (J : Set M.carrier)
    (P : M.carrier → Prop) (hDown : ∀ x y : M.carrier, x ≤ y → P y → P x) :
    chainSentType r (M.restrict J) =
      addType (chainSentType r (M.restrict { x ∈ J | P x }))
        (chainSentType r (M.restrict { x ∈ J | ¬ P x })) := by
  let AL := M.restrict { x ∈ J | P x }
  let AR := M.restrict { x ∈ J | ¬ P x }
  let g : (AL.sum AR).carrier → (M.restrict J).carrier := fun x =>
    match ofLex x with
    | Sum.inl a => ⟨a.1, a.2.1⟩
    | Sum.inr b => ⟨b.1, b.2.1⟩
  have hMono : StrictMono g := by
    intro x y hxy
    obtain ⟨a | a, rfl⟩ := toLex.surjective x <;> obtain ⟨b | b, rfl⟩ := toLex.surjective y
    · exact Subtype.mk_lt_mk.mpr (Subtype.mk_lt_mk.mp (Sum.Lex.inl_lt_inl_iff.mp hxy))
    · exact Subtype.mk_lt_mk.mpr (lt_of_not_ge fun hle => b.2.2 (hDown b.1 a.1 hle a.2.2))
    · exact absurd hxy (not_lt_of_ge (Sum.Lex.inl_le_inr b a))
    · exact Subtype.mk_lt_mk.mpr (Subtype.mk_lt_mk.mp (Sum.Lex.inr_lt_inr_iff.mp hxy))
  have hSurj : Function.Surjective g := by
    intro ⟨x, hxJ⟩
    by_cases hPx : P x
    · exact ⟨Sum.inlₗ ⟨x, hxJ, hPx⟩, rfl⟩
    · exact ⟨Sum.inrₗ ⟨x, hxJ, hPx⟩, rfl⟩
  have hPred : ∀ p x, (M.restrict J).pred p (g x) ↔ (AL.sum AR).pred p x := by
    intro p x; obtain ⟨a | a, rfl⟩ := toLex.surjective x <;> rfl
  let e : ChainEquiv (AL.sum AR) (M.restrict J) :=
    chainEquivOfStrictMonoSurj g hMono hSurj hPred
  exact (chainSentType_congr e r).trans (chainSentType_sum r AL AR)

private theorem chainSentType_restrict_sigma {k r : ℕ} {M : Chain.{0} k} {ι : Type}
    [LinearOrder ι] {K : Set M.carrier} {I : ι → Set M.carrier}
    (e : (Σₗ i : ι, I i) ≃o K) (hVal : ∀ z, (e z).1 = (ofLex z).2.1) :
    chainSentType r (M.restrict K) =
      chainSentType r (Chain.sigmaSum fun i : ι => M.restrict (I i)) := by
  let eCh : ChainEquiv (Chain.sigmaSum fun i : ι => M.restrict (I i)) (M.restrict K) :=
    { toOrderIso := e
      map_pred := fun p z => by
        change M.pred p (e z).1 ↔ M.pred p (ofLex z).2.1
        rw [hVal z]
        exact Iff.rfl }
  exact (chainSentType_congr eCh r)

private structure CtCtx (k r : ℕ) where
  M : CountableChain k

private noncomputable def CtCtx.subType {k r : ℕ} (C : CtCtx k r) (J : Set C.M.carrier) :
    MSOType k r 0 0 :=
  chainSentType r (C.M.toChain.restrict J)

private def CtCtx.InC {k r : ℕ} (C : CtCtx k r) (J : Set C.M.carrier) : Prop :=
  C.subType J ∈ countableTypes k r

private def CtCtx.Rel {k r : ℕ} (C : CtCtx k r) (x y : C.M.carrier) : Prop :=
  ∀ J : Set C.M.carrier, IsConvex J → J ⊆ Set.Icc (min x y) (max x y) → C.InC J

private theorem CtCtx.emptyInC {k r : ℕ} (C : CtCtx k r) : C.InC ∅ := by
  change chainSentType r (C.M.toChain.restrict ∅) ∈ countableTypes k r
  rw [chainSentType_of_isEmpty (M := C.M.toChain.restrict ∅) ⟨fun x => x.2⟩]
  exact emptyType_mem_countableTypes k r

private theorem CtCtx.singInC {k r : ℕ} (C : CtCtx k r) (a : C.M.carrier) : C.InC {a} := by
  change chainSentType r (C.M.toChain.restrict {a}) ∈ countableTypes k r
  rw [chainSentType_of_unique (M := C.M.toChain.restrict {a}) (a := ⟨a, rfl⟩)
    (fun ⟨x, hx⟩ => Subtype.ext hx)]
  exact singletonType_mem_countableTypes _

private theorem CtCtx.splitInC {k r : ℕ} (C : CtCtx k r) {J : Set C.M.carrier}
    {P : C.M.carrier → Prop} (hDown : ∀ x y : C.M.carrier, x ≤ y → P y → P x)
    (h1 : C.InC { x ∈ J | P x }) (h2 : C.InC { x ∈ J | ¬ P x }) : C.InC J := by
  change C.subType J ∈ countableTypes k r
  have hEq : C.subType J = addType (C.subType { x ∈ J | P x }) (C.subType { x ∈ J | ¬ P x }) :=
    chainSentType_restrict_split C.M.toChain J P hDown
  rw [hEq]
  exact addType_mem_countableTypes h1 h2

private theorem CtCtx.relRefl {k r : ℕ} (C : CtCtx k r) (a : C.M.carrier) : C.Rel a a := by
  intro J _ hJsub
  by_cases hne : J.Nonempty
  · have hEq : J = {a} := by
      ext x; constructor
      · intro hx
        have hIcc := hJsub hx
        rw [min_self, max_self, Set.mem_Icc] at hIcc
        exact le_antisymm hIcc.2 hIcc.1
      · rintro rfl
        obtain ⟨y, hy⟩ := hne
        have hIcc := hJsub hy
        rw [min_self, max_self, Set.mem_Icc] at hIcc
        have hyx : y = x := le_antisymm hIcc.2 hIcc.1
        exact hyx ▸ hy
    rw [hEq]; exact C.singInC a
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact C.emptyInC

private theorem CtCtx.relSymm {k r : ℕ} {C : CtCtx k r} {a b : C.M.carrier}
    (h : C.Rel a b) : C.Rel b a := by
  intro J hconv hsub; rw [min_comm, max_comm] at hsub; exact h J hconv hsub

private theorem CtCtx.relTransLe {k r : ℕ} {C : CtCtx k r} {a b c : C.M.carrier}
    (hac : a ≤ c) (hab : C.Rel a b) (hbc : C.Rel b c) : C.Rel a c := by
  intro J hconv hsub
  rw [min_eq_left hac, max_eq_right hac] at hsub
  by_cases hba : b ≤ a
  · refine hbc J hconv (Set.Subset.trans hsub ?_)
    rw [min_eq_left (le_trans hba hac), max_eq_right (le_trans hba hac)]
    exact Set.Icc_subset_Icc_left hba
  · by_cases hcb : c ≤ b
    · refine hab J hconv (Set.Subset.trans hsub ?_)
      rw [min_eq_left (le_trans hac hcb), max_eq_right (le_trans hac hcb)]
      exact Set.Icc_subset_Icc_right hcb
    · have hablt : a < b := lt_of_not_ge hba
      have hbclt : b < c := lt_of_not_ge hcb
      have hDown : ∀ x y : C.M.carrier, x ≤ y → y < b → x < b :=
        fun _ _ hxy hy => lt_of_le_of_lt hxy hy
      have hConv1 : IsConvex { x ∈ J | x < b } :=
        fun u v w hu hv huv hvw => ⟨hconv hu.1 hv.1 huv hvw, lt_of_le_of_lt hvw hv.2⟩
      have hConv2 : IsConvex { x ∈ J | ¬ x < b } :=
        fun u v w hu hv huv hvw => ⟨hconv hu.1 hv.1 huv hvw, fun hw => hu.2 (lt_of_le_of_lt huv hw)⟩
      have hSub1 : { x ∈ J | x < b } ⊆ Set.Icc (min a b) (max a b) := by
        intro x hx
        rw [min_eq_left (le_of_lt hablt), max_eq_right (le_of_lt hablt)]
        exact ⟨(hsub hx.1).1, le_of_lt hx.2⟩
      have hSub2 : { x ∈ J | ¬ x < b } ⊆ Set.Icc (min b c) (max b c) := by
        intro x hx
        rw [min_eq_left (le_of_lt hbclt), max_eq_right (le_of_lt hbclt)]
        exact ⟨not_lt.mp hx.2, (hsub hx.1).2⟩
      exact C.splitInC hDown (hab _ hConv1 hSub1) (hbc _ hConv2 hSub2)

private theorem CtCtx.relTrans {k r : ℕ} {C : CtCtx k r} {a b c : C.M.carrier}
    (hab : C.Rel a b) (hbc : C.Rel b c) : C.Rel a c := by
  rcases le_total a c with hac | hca
  · exact C.relTransLe hac hab hbc
  · exact C.relSymm (C.relTransLe hca (C.relSymm hbc) (C.relSymm hab))

private theorem CtCtx.relConvex {k r : ℕ} {C : CtCtx k r} {a b c : C.M.carrier}
    (hab : C.Rel a b) (hac : a ≤ c) (hcb : c ≤ b) : C.Rel a c := by
  intro J hconv hsub
  have hab' : a ≤ b := le_trans hac hcb
  refine hab J hconv (Set.Subset.trans hsub ?_)
  rw [min_eq_left hac, max_eq_right hac, min_eq_left hab', max_eq_right hab']
  exact Set.Icc_subset_Icc_right hcb

private theorem CtCtx.notRelLt {k r : ℕ} {C : CtCtx k r} {a b a' b' : C.M.carrier}
    (hnab : ¬ C.Rel a b) (hab : a < b) (haa' : C.Rel a a') (hbb' : C.Rel b b') : a' < b' := by
  by_contra hge
  have hba' : b' ≤ a' := not_lt.mp hge
  rcases le_or_gt a b' with hab' | hb'a
  · rcases le_or_gt b' b with _ | hbb'lt
    · exact hnab (C.relTrans (C.relConvex haa' hab' hba') (C.relSymm hbb'))
    · exact hnab (C.relConvex haa' (le_of_lt hab) (le_trans (le_of_lt hbb'lt) hba'))
  · exact hnab (C.relTrans
      (C.relSymm (C.relConvex (C.relSymm hbb') (le_of_lt hb'a) (le_of_lt hab))) (C.relSymm hbb'))

private def CtCtx.setoid {k r : ℕ} (C : CtCtx k r) : Setoid C.M.carrier :=
  ⟨C.Rel, ⟨C.relRefl, C.relSymm, C.relTrans⟩⟩

private abbrev CtCtx.Q {k r : ℕ} (C : CtCtx k r) : Type := Quotient C.setoid

private def CtCtx.mkQ {k r : ℕ} (C : CtCtx k r) : C.M.carrier → C.Q := Quotient.mk C.setoid

@[instance_reducible]
private noncomputable def CtCtx.linearOrderQ {k r : ℕ} (C : CtCtx k r) : LinearOrder C.Q := by
  classical
  let leQ : C.Q → C.Q → Prop :=
    Quotient.lift₂ (fun a b => C.Rel a b ∨ a ≤ b) fun a₁ b₁ a₂ b₂ ha hb => by
      apply propext; constructor
      · rintro (hr | hle)
        · exact Or.inl (C.relTrans (C.relSymm ha) (C.relTrans hr hb))
        · by_cases hr : C.Rel a₁ b₁
          · exact Or.inl (C.relTrans (C.relSymm ha) (C.relTrans hr hb))
          · have hlt : a₁ < b₁ := lt_of_le_of_ne hle (fun hEq => hr (hEq ▸ C.relRefl a₁))
            exact Or.inr (le_of_lt (C.notRelLt hr hlt ha hb))
      · rintro (hr | hle)
        · exact Or.inl (C.relTrans ha (C.relTrans hr (C.relSymm hb)))
        · by_cases hr : C.Rel a₂ b₂
          · exact Or.inl (C.relTrans ha (C.relTrans hr (C.relSymm hb)))
          · have hlt : a₂ < b₂ := lt_of_le_of_ne hle (fun hEq => hr (hEq ▸ C.relRefl a₂))
            exact Or.inr (le_of_lt (C.notRelLt hr hlt (C.relSymm ha) (C.relSymm hb)))
  exact
    { le := leQ
      le_refl := fun E => Quotient.inductionOn E fun a => Or.inl (C.relRefl a)
      le_trans := fun E₁ E₂ E₃ => Quotient.inductionOn₃ E₁ E₂ E₃ fun a b c hab hbc => by
        rcases hab with h1 | h1 <;> rcases hbc with h2 | h2
        · exact Or.inl (C.relTrans h1 h2)
        · by_cases hbc' : C.Rel b c
          · exact Or.inl (C.relTrans h1 hbc')
          · have hlt : b < c := lt_of_le_of_ne h2 (fun hEq => hbc' (hEq ▸ C.relRefl b))
            exact Or.inr (le_of_lt (C.notRelLt hbc' hlt (C.relSymm h1) (C.relRefl c)))
        · by_cases hab' : C.Rel a b
          · exact Or.inl (C.relTrans hab' h2)
          · have hlt : a < b := lt_of_le_of_ne h1 (fun hEq => hab' (hEq ▸ C.relRefl a))
            exact Or.inr (le_of_lt (C.notRelLt hab' hlt (C.relRefl a) h2))
        · exact Or.inr (le_trans h1 h2)
      le_antisymm := fun E₁ E₂ => Quotient.inductionOn₂ E₁ E₂ fun a b hab hba => by
        apply Quotient.sound
        rcases hab with h1 | h1
        · exact h1
        · rcases hba with h2 | h2
          · exact C.relSymm h2
          · exact (le_antisymm h1 h2) ▸ C.relRefl a
      le_total := fun E₁ E₂ => Quotient.inductionOn₂ E₁ E₂ fun a b => by
        rcases le_total a b with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
      toDecidableLE := Classical.decRel _ }

private theorem CtCtx.mkQ_mono {k r : ℕ} (C : CtCtx k r) {a b : C.M.carrier} (hab : a ≤ b) :
    @LE.le C.Q C.linearOrderQ.toLE (C.mkQ a) (C.mkQ b) :=
  Or.inr hab

private theorem CtCtx.mkQ_eq_iff {k r : ℕ} (C : CtCtx k r) {a b : C.M.carrier} :
    C.mkQ a = C.mkQ b ↔ C.Rel a b :=
  Quotient.eq'

private theorem CtCtx.mkQ_lt_iff {k r : ℕ} (C : CtCtx k r) {a b : C.M.carrier} :
    @LT.lt C.Q C.linearOrderQ.toLT (C.mkQ a) (C.mkQ b) ↔ ¬ C.Rel a b ∧ a < b := by
  let _ : LinearOrder C.Q := C.linearOrderQ
  rw [lt_iff_le_not_ge]
  change (C.Rel a b ∨ a ≤ b) ∧ ¬ (C.Rel b a ∨ b ≤ a) ↔ ¬ C.Rel a b ∧ a < b
  constructor
  · rintro ⟨_, h2⟩
    exact ⟨fun hr => h2 (Or.inl (C.relSymm hr)), lt_of_not_ge fun hba => h2 (Or.inr hba)⟩
  · rintro ⟨hnb, hlt⟩
    exact ⟨Or.inr (le_of_lt hlt), fun h => h.elim (fun hr => hnb (C.relSymm hr)) (not_le.mpr hlt)⟩

private theorem CtCtx.classHasMin_inC {k r : ℕ} (C : CtCtx k r) {K : Set C.M.carrier}
    (hConv : IsConvex K) (hSame : ∀ x ∈ K, ∀ y ∈ K, C.Rel x y)
    {a : C.M.carrier} (haK : a ∈ K) (haMin : ∀ x ∈ K, a ≤ x) : C.InC K := by
  classical
  by_cases hMax : ∃ b ∈ K, ∀ x ∈ K, x ≤ b
  · obtain ⟨b, hbK, hbMax⟩ := hMax
    have hab : a ≤ b := haMin b hbK
    refine hSame a haK b hbK K hConv ?_
    rw [min_eq_left hab, max_eq_right hab]
    exact fun x hx => ⟨haMin x hx, hbMax x hx⟩
  · push Not at hMax
    have hNoMax : ∀ x : K, ∃ y : K, x < y := by
      intro ⟨x, hxK⟩
      obtain ⟨y, hyK, hygt⟩ := hMax x hxK
      exact ⟨⟨y, hyK⟩, hygt⟩
    obtain ⟨f, _, hfMono, hfCof⟩ := exists_strictMono_cofinal (⟨a, haK⟩ : K) hNoMax
    let seg : ℕ → ℕ → Set C.M.carrier := fun i j => { x | (f i).1 ≤ x ∧ x < (f j).1 }
    let cFn : ℕ → ℕ → MSOType k r 0 0 := fun i j =>
      if i < j then C.subType (seg i j) else emptyType k r 0
    obtain ⟨col, g, hgMono, hgCol⟩ := ramsey_pairs cFn
    have hColEq : ∀ i j : ℕ, i < j → C.subType (seg (g i) (g j)) = col := by
      intro i j hij; have hlt := hgMono hij; simpa [cFn, hlt] using hgCol i j hij
    have hColInC : col ∈ countableTypes k r := by
      rw [← hColEq 0 1 Nat.zero_lt_one]
      have hlt : (f (g 0)).1 < (f (g 1)).1 := hfMono (hgMono Nat.zero_lt_one)
      refine hSame (f (g 0)).1 (f (g 0)).2 (f (g 1)).1 (f (g 1)).2 _
        (fun u v w hu hv huv hvw => ⟨le_trans hu.1 huv, lt_of_le_of_lt hvw hv.2⟩) ?_
      rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      exact fun x hx => ⟨hx.1, le_of_lt hx.2⟩
    let Ktail : Set C.M.carrier := { x ∈ K | (f (g 0)).1 ≤ x }
    have hTailCof : ∀ x ∈ Ktail, ∃ p : ℕ, x < (f (g (p + 1))).1 := by
      intro x hx
      obtain ⟨m₀, hm₀⟩ := hfCof ⟨x, hx.1⟩
      exact ⟨m₀, lt_of_lt_of_le hm₀
        (hfMono.monotone (le_trans (hgMono.id_le m₀) (le_of_lt (hgMono (Nat.lt_succ_self m₀)))))⟩
    let eTail : (Σₗ p : ℕ, seg (g p) (g (p + 1))) ≃o Ktail :=
      orderIsoOfStrictMonoSurj
        (fun z => ⟨(ofLex z).2.1,
          hConv (f (g (ofLex z).1)).2 (f (g ((ofLex z).1 + 1))).2
            (ofLex z).2.2.1 (le_of_lt (ofLex z).2.2.2),
          le_trans (hfMono.monotone (hgMono.monotone (Nat.zero_le _))) (ofLex z).2.2.1⟩)
        (by
          intro x y hxy
          obtain ⟨⟨p₁, ⟨q₁, hq₁⟩⟩, rfl⟩ := toLex.surjective x
          obtain ⟨⟨p₂, ⟨q₂, hq₂⟩⟩, rfl⟩ := toLex.surjective y
          apply Subtype.mk_lt_mk.mpr
          rcases sigmaLex_toLex_lt_iff.mp hxy with hlt | ⟨heq, hlt⟩
          · exact lt_of_lt_of_le hq₁.2 (le_trans
              (hfMono.monotone (hgMono.monotone (Nat.succ_le_of_lt hlt))) hq₂.1)
          · subst heq; exact hlt)
        (by
          intro ⟨x, hxK, hxGe⟩
          have hEx := hTailCof x ⟨hxK, hxGe⟩
          let p := Nat.find hEx
          have hpLt : x < (f (g (p + 1))).1 := Nat.find_spec hEx
          have hpGe : (f (g p)).1 ≤ x := by
            cases hp : p with
            | zero => exact hxGe
            | succ p' => exact not_lt.mp (Nat.find_min hEx (by omega))
          exact ⟨toLex ⟨p, ⟨x, hpGe, hpLt⟩⟩, Subtype.ext rfl⟩)
    have hTailEq : C.subType Ktail = omegaType col := by
      let B₀ := C.M.toChain.restrict (seg (g 0) (g 1))
      have h1 := chainSentType_restrict_sigma (r := r) eTail (fun _ => rfl)
      have h2 : chainSentType r (Chain.sigmaSum fun p : ℕ =>
            C.M.toChain.restrict (seg (g p) (g (p + 1)))) =
          chainSentType r B₀.omegaPow := by
        apply chainSentType_sigmaSum_congr
        intro p
        exact (hColEq p (p + 1) (Nat.lt_succ_self p)).trans (hColEq 0 1 Nat.zero_lt_one).symm
      exact h1.trans (h2.trans ((chainSentType_omegaPow B₀).trans
        (congrArg omegaType (hColEq 0 1 Nat.zero_lt_one))))
    have hTailInC : C.InC Ktail := by
      change C.subType Ktail ∈ countableTypes k r
      rw [hTailEq]
      exact omegaType_mem_countableTypes hColInC
    let P : C.M.carrier → Prop := fun x => x < (f (g 0)).1
    have hDown : ∀ x y : C.M.carrier, x ≤ y → P y → P x := fun _ _ hxy hy => lt_of_le_of_lt hxy hy
    have hPreInC : C.InC { x ∈ K | P x } := by
      have haLe : a ≤ (f (g 0)).1 := haMin (f (g 0)).1 (f (g 0)).2
      refine hSame a haK (f (g 0)).1 (f (g 0)).2 _
        (fun u v w hu hv huv hvw => ⟨hConv hu.1 hv.1 huv hvw, lt_of_le_of_lt hvw hv.2⟩) ?_
      rw [min_eq_left haLe, max_eq_right haLe]
      exact fun x hx => ⟨haMin x hx.1, le_of_lt hx.2⟩
    have hEqTail : { x ∈ K | ¬ P x } = Ktail := by ext x; simp [P, Ktail, not_lt]
    exact C.splitInC hDown hPreInC (hEqTail ▸ hTailInC)

private theorem CtCtx.classHasMax_inC {k r : ℕ} (C : CtCtx k r) {K : Set C.M.carrier}
    (hConv : IsConvex K) (hSame : ∀ x ∈ K, ∀ y ∈ K, C.Rel x y)
    {b : C.M.carrier} (hbK : b ∈ K) (hbMax : ∀ x ∈ K, x ≤ b) : C.InC K := by
  classical
  by_cases hMin : ∃ a ∈ K, ∀ x ∈ K, a ≤ x
  · obtain ⟨a, haK, haMin⟩ := hMin
    have hab : a ≤ b := haMin b hbK
    refine hSame a haK b hbK K hConv ?_
    rw [min_eq_left hab, max_eq_right hab]
    exact fun x hx => ⟨haMin x hx, hbMax x hx⟩
  · push Not at hMin
    have hNoMin : ∀ x : K, ∃ y : K, y < x := by
      intro ⟨x, hxK⟩
      obtain ⟨y, hyK, hylt⟩ := hMin x hxK
      exact ⟨⟨y, hyK⟩, hylt⟩
    obtain ⟨f, _, hfAnti, hfCoi⟩ := exists_strictAnti_coinitial (⟨b, hbK⟩ : K) hNoMin
    let seg : ℕ → ℕ → Set C.M.carrier := fun i j => { x | (f j).1 < x ∧ x ≤ (f i).1 }
    let cFn : ℕ → ℕ → MSOType k r 0 0 := fun i j =>
      if i < j then C.subType (seg i j) else emptyType k r 0
    obtain ⟨col, g, hgMono, hgCol⟩ := ramsey_pairs cFn
    have hColEq : ∀ i j : ℕ, i < j → C.subType (seg (g i) (g j)) = col := by
      intro i j hij; have hlt := hgMono hij; simpa [cFn, hlt] using hgCol i j hij
    have hColInC : col ∈ countableTypes k r := by
      rw [← hColEq 0 1 Nat.zero_lt_one]
      have hlt : (f (g 1)).1 < (f (g 0)).1 := hfAnti (hgMono Nat.zero_lt_one)
      refine hSame (f (g 1)).1 (f (g 1)).2 (f (g 0)).1 (f (g 0)).2 _
        (fun u v w hu hv huv hvw => ⟨lt_of_lt_of_le hu.1 huv, le_trans hvw hv.2⟩) ?_
      rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      exact fun x hx => ⟨le_of_lt hx.1, hx.2⟩
    let Kinit : Set C.M.carrier := { x ∈ K | x ≤ (f (g 0)).1 }
    have hInitCoi : ∀ x ∈ Kinit, ∃ p : ℕ, (f (g (p + 1))).1 < x := by
      intro x hx
      obtain ⟨m₀, hm₀⟩ := hfCoi ⟨x, hx.1⟩
      exact ⟨m₀, lt_of_le_of_lt
        (hfAnti.antitone (le_trans (hgMono.id_le m₀) (le_of_lt (hgMono (Nat.lt_succ_self m₀)))))
        hm₀⟩
    let eInit : (Σₗ p : ℕᵒᵈ, seg (g (OrderDual.ofDual p)) (g (OrderDual.ofDual p + 1))) ≃o Kinit :=
      orderIsoOfStrictMonoSurj
        (fun z => ⟨(ofLex z).2.1,
          hConv (f (g (OrderDual.ofDual (ofLex z).1 + 1))).2
            (f (g (OrderDual.ofDual (ofLex z).1))).2
            (le_of_lt (ofLex z).2.2.1) (ofLex z).2.2.2,
          le_trans (ofLex z).2.2.2 (hfAnti.antitone (hgMono.monotone (Nat.zero_le _)))⟩)
        (by
          intro x y hxy
          obtain ⟨⟨p₁, ⟨q₁, hq₁⟩⟩, rfl⟩ := toLex.surjective x
          obtain ⟨⟨p₂, ⟨q₂, hq₂⟩⟩, rfl⟩ := toLex.surjective y
          apply Subtype.mk_lt_mk.mpr
          rcases sigmaLex_toLex_lt_iff.mp hxy with hlt | ⟨heq, hlt⟩
          · have hNat : OrderDual.ofDual p₂ + 1 ≤ OrderDual.ofDual p₁ := Nat.succ_le_of_lt hlt
            exact lt_of_le_of_lt hq₁.2 (lt_of_le_of_lt
              (hfAnti.antitone (hgMono.monotone hNat)) hq₂.1)
          · subst heq; exact hlt)
        (by
          intro ⟨x, hxK, hxLe⟩
          have hEx := hInitCoi x ⟨hxK, hxLe⟩
          let p := Nat.find hEx
          have hpGt : (f (g (p + 1))).1 < x := Nat.find_spec hEx
          have hpLe : x ≤ (f (g p)).1 := by
            cases hp : p with
            | zero => exact hxLe
            | succ p' => exact not_lt.mp (Nat.find_min hEx (by omega))
          exact ⟨toLex ⟨OrderDual.toDual p, ⟨x, hpGt, hpLe⟩⟩, Subtype.ext rfl⟩)
    have hInitEq : C.subType Kinit = omegaStarType col := by
      let B₀ := C.M.toChain.restrict (seg (g 0) (g 1))
      have h1 := chainSentType_restrict_sigma (r := r) eInit (fun _ => rfl)
      have h2 : chainSentType r (Chain.sigmaSum fun p : ℕᵒᵈ =>
            C.M.toChain.restrict (seg (g (OrderDual.ofDual p)) (g (OrderDual.ofDual p + 1)))) =
          chainSentType r B₀.omegaStarPow := by
        apply chainSentType_sigmaSum_congr
        intro p
        exact (hColEq (OrderDual.ofDual p) (OrderDual.ofDual p + 1) (Nat.lt_succ_self _)).trans
          (hColEq 0 1 Nat.zero_lt_one).symm
      exact h1.trans (h2.trans ((chainSentType_omegaStarPow B₀).trans
        (congrArg omegaStarType (hColEq 0 1 Nat.zero_lt_one))))
    have hInitInC : C.InC Kinit := by
      change C.subType Kinit ∈ countableTypes k r
      rw [hInitEq]
      exact omegaStarType_mem_countableTypes hColInC
    let P : C.M.carrier → Prop := fun x => x ≤ (f (g 0)).1
    have hDown : ∀ x y : C.M.carrier, x ≤ y → P y → P x := fun _ _ hxy hy => le_trans hxy hy
    have hSufInC : C.InC { x ∈ K | ¬ P x } := by
      have hbGe : (f (g 0)).1 ≤ b := hbMax (f (g 0)).1 (f (g 0)).2
      refine hSame (f (g 0)).1 (f (g 0)).2 b hbK _
        (fun u v w hu hv huv hvw => ⟨hConv hu.1 hv.1 huv hvw, fun hw => hu.2 (le_trans huv hw)⟩) ?_
      rw [min_eq_left hbGe, max_eq_right hbGe]
      exact fun x hx => ⟨le_of_lt (not_le.mp hx.2), hbMax x hx.1⟩
    exact C.splitInC hDown hInitInC hSufInC

private theorem CtCtx.classInC {k r : ℕ} (C : CtCtx k r) {K : Set C.M.carrier}
    (hConv : IsConvex K) (hSame : ∀ x ∈ K, ∀ y ∈ K, C.Rel x y) : C.InC K := by
  by_cases hne : K.Nonempty
  · obtain ⟨x₀, hx₀K⟩ := hne
    let P : C.M.carrier → Prop := fun x => x < x₀
    have hDown : ∀ u v : C.M.carrier, u ≤ v → P v → P u := fun _ _ huv hv => lt_of_le_of_lt huv hv
    have hGeConv : IsConvex { x ∈ K | ¬ P x } :=
      fun u v w hu hv huv hvw => ⟨hConv hu.1 hv.1 huv hvw, fun hw => hu.2 (lt_of_le_of_lt huv hw)⟩
    have hGeInC : C.InC { x ∈ K | ¬ P x } :=
      C.classHasMin_inC hGeConv (fun u hu v hv => hSame u hu.1 v hv.1)
        ⟨hx₀K, not_lt.mpr (le_refl x₀)⟩ (fun x hx => not_lt.mp hx.2)
    have hLtInC : C.InC { x ∈ K | P x } := by
      by_cases hLtNe : { x ∈ K | P x }.Nonempty
      · obtain ⟨x₁, hx₁K, hx₁lt⟩ := hLtNe
        let Klt : Set C.M.carrier := { x ∈ K | P x }
        have hLtConv : IsConvex Klt :=
          fun u v w hu hv huv hvw => ⟨hConv hu.1 hv.1 huv hvw, lt_of_le_of_lt hvw hv.2⟩
        let P₁ : C.M.carrier → Prop := fun x => x ≤ x₁
        have hDown₁ : ∀ u v : C.M.carrier, u ≤ v → P₁ v → P₁ u := fun _ _ huv hv => le_trans huv hv
        have h1Conv : IsConvex { x ∈ Klt | P₁ x } :=
          fun u v w hu hv huv hvw => ⟨hLtConv hu.1 hv.1 huv hvw, le_trans hvw hv.2⟩
        have h1InC : C.InC { x ∈ Klt | P₁ x } :=
          C.classHasMax_inC h1Conv (fun u hu v hv => hSame u hu.1.1 v hv.1.1)
            ⟨⟨hx₁K, hx₁lt⟩, le_refl x₁⟩ (fun x hx => hx.2)
        have h2Conv : IsConvex { x ∈ Klt | ¬ P₁ x } :=
          fun u v w hu hv huv hvw =>
            ⟨hLtConv hu.1 hv.1 huv hvw, fun hw => hu.2 (le_trans huv hw)⟩
        have h2InC : C.InC { x ∈ Klt | ¬ P₁ x } := by
          refine hSame x₁ hx₁K x₀ hx₀K _ h2Conv ?_
          rw [min_eq_left (le_of_lt hx₁lt), max_eq_right (le_of_lt hx₁lt)]
          exact fun x hx => ⟨le_of_lt (not_le.mp hx.2), le_of_lt hx.1.2⟩
        exact C.splitInC hDown₁ h1InC h2InC
      · rw [Set.not_nonempty_iff_eq_empty.mp hLtNe]; exact C.emptyInC
    exact C.splitInC hDown hLtInC hGeInC
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact C.emptyInC

private theorem CtCtx.denseQ {k r : ℕ} (C : CtCtx k r) :
    ∀ E₁ E₂ : C.Q, @LT.lt C.Q C.linearOrderQ.toLT E₁ E₂ →
      ∃ E : C.Q, @LT.lt C.Q C.linearOrderQ.toLT E₁ E ∧ @LT.lt C.Q C.linearOrderQ.toLT E E₂ := by
  let _ : LinearOrder C.Q := C.linearOrderQ
  intro E₁ E₂ hlt
  by_contra hNo
  push Not at hNo
  obtain ⟨a, rfl⟩ := Quotient.exists_rep E₁
  obtain ⟨b, rfl⟩ := Quotient.exists_rep E₂
  obtain ⟨hnab, hab⟩ := (C.mkQ_lt_iff (a := a) (b := b)).mp hlt
  apply hnab
  intro J hJconv hJsub
  rw [min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)] at hJsub
  have hTwo : ∀ q ∈ J, C.mkQ q = C.mkQ a ∨ C.mkQ q = C.mkQ b := by
    intro q hq
    have hle1 : C.mkQ a ≤ C.mkQ q := C.mkQ_mono (hJsub hq).1
    have hle2 : C.mkQ q ≤ C.mkQ b := C.mkQ_mono (hJsub hq).2
    rcases eq_or_lt_of_le hle1 with h1 | h1
    · exact Or.inl h1.symm
    · rcases eq_or_lt_of_le hle2 with h2 | h2
      · exact Or.inr h2
      · exact absurd h2 (not_lt.mpr (hNo (C.mkQ q) h1))
  let P : C.M.carrier → Prop := fun q => C.mkQ q ≤ C.mkQ a
  have hDown : ∀ x y : C.M.carrier, x ≤ y → P y → P x :=
    fun _ _ hxy hy => le_trans (C.mkQ_mono hxy) hy
  have hC1 : IsConvex { q ∈ J | P q } :=
    fun u v w hu hv huv hvw => ⟨hJconv hu.1 hv.1 huv hvw, hDown w v hvw hv.2⟩
  have hC2 : IsConvex { q ∈ J | ¬ P q } :=
    fun u v w hu hv huv hvw => ⟨hJconv hu.1 hv.1 huv hvw, fun hw => hu.2 (hDown u w huv hw)⟩
  have hSame1 : ∀ x ∈ { q ∈ J | P q }, ∀ y ∈ { q ∈ J | P q }, C.Rel x y := by
    intro x hx y hy
    have hxEq : C.mkQ x = C.mkQ a := le_antisymm hx.2 (C.mkQ_mono (hJsub hx.1).1)
    have hyEq : C.mkQ y = C.mkQ a := le_antisymm hy.2 (C.mkQ_mono (hJsub hy.1).1)
    exact C.mkQ_eq_iff.mp (hxEq.trans hyEq.symm)
  have hSame2 : ∀ x ∈ { q ∈ J | ¬ P q }, ∀ y ∈ { q ∈ J | ¬ P q }, C.Rel x y := by
    intro x hx y hy
    have hxEq : C.mkQ x = C.mkQ b := (hTwo x hx.1).resolve_left (fun h => hx.2 (le_of_eq h))
    have hyEq : C.mkQ y = C.mkQ b := (hTwo y hy.1).resolve_left (fun h => hy.2 (le_of_eq h))
    exact C.mkQ_eq_iff.mp (hxEq.trans hyEq.symm)
  exact C.splitInC hDown (C.classInC hC1 hSame1) (C.classInC hC2 hSame2)

private theorem CtCtx.subsingletonQ {k r : ℕ} (C : CtCtx k r) : ∀ E₁ E₂ : C.Q, E₁ = E₂ := by
  classical
  let _ : LinearOrder C.Q := C.linearOrderQ
  have _ : Countable C.Q :=
    Function.Surjective.countable (Quotient.mk'_surjective (s := C.setoid))
  have hDenseQ := C.denseQ
  suffices hNoLt : ∀ X Y : C.Q, ¬ X < Y by
    intro E₁ E₂
    rcases lt_trichotomy E₁ E₂ with h | h | h
    · exact (hNoLt E₁ E₂ h).elim
    · exact h
    · exact (hNoLt E₂ E₁ h).elim
  intro X Y hXY
  let classSet : C.Q → Set C.M.carrier := fun E => { q | C.mkQ q = E }
  have hClassNe : ∀ E : C.Q, (classSet E).Nonempty := fun E => by
    obtain ⟨q, rfl⟩ := Quotient.exists_rep E; exact ⟨q, rfl⟩
  have hClassConv : ∀ E : C.Q, IsConvex (classSet E) := by
    intro E x y z hx hy hxz hzy
    exact le_antisymm (le_trans (C.mkQ_mono hzy) (le_of_eq hy))
      (le_trans (le_of_eq hx.symm) (C.mkQ_mono hxz))
  have hClassSame : ∀ E : C.Q, ∀ x ∈ classSet E, ∀ y ∈ classSet E, C.Rel x y :=
    fun _ _ hx _ hy => C.mkQ_eq_iff.mp (hx.trans hy.symm)
  let colQ : C.Q → MSOType k r 0 0 := fun E => C.subType (classSet E)
  obtain ⟨E', E'', _, hE'lt, _, hDenseCol⟩ :=
    exists_dense_subinterval colQ hDenseQ (MSOType.allList k r 0 0).length
      (MSOType.allList k r 0 0).toFinset X Y hXY (List.toFinset_card_le _)
      (fun _ _ _ => List.mem_toFinset.mpr (MSOType.mem_allList k _))
  let W : Finset (MSOType k r 0 0) :=
    Finset.univ.filter fun w => ∃ E : C.Q, E' < E ∧ E < E'' ∧ colQ E = w
  have hMemW : ∀ w, w ∈ W ↔ ∃ E : C.Q, E' < E ∧ E < E'' ∧ colQ E = w := fun w => by simp [W]
  obtain ⟨Emid, hE'm, hmE''⟩ := hDenseQ E' E'' hE'lt
  have hWne : W.Nonempty := ⟨colQ Emid, (hMemW _).mpr ⟨Emid, hE'm, hmE'', rfl⟩⟩
  have hWsub : W ⊆ countableTypes k r := by
    intro w hw
    obtain ⟨E, _, _, rfl⟩ := (hMemW w).mp hw
    exact C.classInC (hClassConv E) (hClassSame E)
  have hShuffleInC : shuffleType W ∈ countableTypes k r :=
    shuffleType_mem_countableTypes hWne hWsub
  obtain ⟨F₁, hE'1, h1E''⟩ := hDenseQ E' E'' hE'lt
  obtain ⟨F₂, h12, h2E''⟩ := hDenseQ F₁ E'' h1E''
  obtain ⟨a, haF₁⟩ := hClassNe F₁
  obtain ⟨b, hbF₂⟩ := hClassNe F₂
  obtain ⟨hnab, hab⟩ := (C.mkQ_lt_iff (a := a) (b := b)).mp (by rw [haF₁, hbF₂]; exact h12)
  apply hnab
  intro J hJconv hJsub
  rw [min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)] at hJsub
  let A : Set C.Q := { E : C.Q | (∃ q₁ ∈ J, C.mkQ q₁ < E) ∧ (∃ q₂ ∈ J, E < C.mkQ q₂) }
  by_cases hAne : A.Nonempty
  · have hSubJ : ∀ {E : C.Q}, E ∈ A → classSet E ⊆ J := by
      rintro E ⟨⟨q₁, hq₁, hlt1⟩, ⟨q₂, hq₂, hlt2⟩⟩ q hqE
      have h1 : q₁ < q := (C.mkQ_lt_iff.mp (hqE.symm ▸ hlt1)).2
      have h2 : q < q₂ := (C.mkQ_lt_iff.mp (hqE.symm ▸ hlt2)).2
      exact hJconv hq₁ hq₂ (le_of_lt h1) (le_of_lt h2)
    have hAin : ∀ E ∈ A, E' < E ∧ E < E'' := by
      rintro E ⟨⟨q₁, hq₁, hlt1⟩, ⟨q₂, hq₂, hlt2⟩⟩
      exact ⟨lt_trans (lt_of_lt_of_le hE'1 (haF₁ ▸ C.mkQ_mono (hJsub hq₁).1)) hlt1,
        lt_trans hlt2 (lt_of_le_of_lt (hbF₂ ▸ C.mkQ_mono (hJsub hq₂).2) h2E'')⟩
    have hANoMin : ∀ E : A, ∃ E₀ : A, E₀ < E := by
      rintro ⟨E, ⟨q₁, hq₁, hlt1⟩, ⟨q₂, hq₂, hlt2⟩⟩
      obtain ⟨E₀, h10, h0E⟩ := hDenseQ (C.mkQ q₁) E hlt1
      exact ⟨⟨E₀, ⟨q₁, hq₁, h10⟩, ⟨q₂, hq₂, lt_trans h0E hlt2⟩⟩, h0E⟩
    have hANoMax : ∀ E : A, ∃ E₀ : A, E < E₀ := by
      rintro ⟨E, ⟨q₁, hq₁, hlt1⟩, ⟨q₂, hq₂, hlt2⟩⟩
      obtain ⟨E₀, hE0, h02⟩ := hDenseQ E (C.mkQ q₂) hlt2
      exact ⟨⟨E₀, ⟨q₁, hq₁, lt_trans hlt1 hE0⟩, ⟨q₂, hq₂, h02⟩⟩, hE0⟩
    let JA : Set C.M.carrier := { q ∈ J | C.mkQ q ∈ A }
    have hJAeq : ∀ q : C.M.carrier, q ∈ JA ↔ C.mkQ q ∈ A := fun q =>
      ⟨fun h => h.2, fun h => ⟨hSubJ h rfl, h⟩⟩
    let eW : W ≃ Fin W.card := W.equivFin
    have hwPos : 0 < W.card := Finset.card_pos.mpr hWne
    let Wseq : Fin W.card → MSOType k r 0 0 := fun i => (eW.symm i).1
    have hImgW : Finset.univ.image Wseq = W := by
      ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and, Wseq]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (eW.symm i).2, fun hw => ⟨eW ⟨w, hw⟩, by simp⟩⟩
    have hRepW : ∀ i : Fin W.card, ∃ E : C.Q, E' < E ∧ E < E'' ∧ colQ E = Wseq i := fun i =>
      (hMemW (Wseq i)).mp (eW.symm i).2
    choose repE hrepE1 hrepE2 hrepCol using hRepW
    let G : Fin W.card → Chain.{0} k := fun i => C.M.toChain.restrict (classSet (repE i))
    let cA : A → Fin W.card := fun E =>
      eW ⟨colQ E.1, (hMemW _).mpr ⟨E.1, (hAin E.1 E.2).1, (hAin E.1 E.2).2, rfl⟩⟩
    have hcADense : IsDenselyColored cA := by
      rw [isDenselyColored_iff]
      obtain ⟨E₀, hE₀⟩ := hAne
      refine ⟨⟨⟨E₀, hE₀⟩⟩, ⟨hANoMin⟩, ⟨hANoMax⟩, ?_⟩
      intro i ⟨Ea, hEa⟩ ⟨Eb, hEb⟩ hlt
      obtain ⟨Erep, h1, h2, hcol⟩ := hDenseCol (Wseq i)
        ⟨repE i, hrepE1 i, hrepE2 i, hrepCol i⟩ Ea Eb
        (le_of_lt (hAin Ea hEa).1) hlt (le_of_lt (hAin Eb hEb).2)
      have hErepA : Erep ∈ A :=
        ⟨let ⟨q₁, hq₁, hlt1⟩ := hEa.1; ⟨q₁, hq₁, lt_trans hlt1 h1⟩,
         let ⟨q₂, hq₂, hlt2⟩ := hEb.2; ⟨q₂, hq₂, lt_trans h2 hlt2⟩⟩
      refine ⟨⟨Erep, hErepA⟩, h1, h2, ?_⟩
      change eW ⟨colQ Erep, _⟩ = i
      apply eW.symm.injective; apply Subtype.ext; simp only [Equiv.symm_apply_apply]; exact hcol
    have _ : Countable ℚ := countable_rat
    obtain ⟨eA, heA⟩ := cantor_back_and_forth hcADense (isDenselyColored_denseRatColor hwPos)
    let eJA : (Σₗ E : A, classSet E.1) ≃o JA :=
      orderIsoOfStrictMonoSurj
        (fun x => ⟨(ofLex x).2.1, (hJAeq _).mpr ((ofLex x).2.2.symm ▸ (ofLex x).1.2)⟩)
        (by
          intro x y hxy
          obtain ⟨⟨Ea, ⟨qa, hqa⟩⟩, rfl⟩ := toLex.surjective x
          obtain ⟨⟨Eb, ⟨qb, hqb⟩⟩, rfl⟩ := toLex.surjective y
          apply Subtype.mk_lt_mk.mpr
          rcases sigmaLex_toLex_lt_iff.mp hxy with hlt | ⟨heq, hlt⟩
          · exact (C.mkQ_lt_iff.mp (hqa.symm ▸ hqb.symm ▸ hlt)).2
          · subst heq; exact hlt)
        (by
          intro ⟨q, hq⟩
          exact ⟨toLex ⟨⟨C.mkQ q, hq.2⟩, ⟨q, rfl⟩⟩, Subtype.ext rfl⟩)
    have hJAInC : C.InC JA := by
      change C.subType JA ∈ countableTypes k r
      have h1 := chainSentType_restrict_sigma (r := r) eJA (fun _ => rfl)
      have h2 : chainSentType r (Chain.sigmaSum fun E : A => C.M.toChain.restrict (classSet E.1)) =
          chainSentType r (Chain.sigmaSum fun E : A => G (cA E)) := by
        apply chainSentType_sigmaSum_congr
        intro E
        have hEq : colQ E.1 = Wseq (cA E) := by dsimp only [Wseq, cA]; simp
        exact hEq.trans (hrepCol (cA E)).symm
      have h3 := chainType_sigmaSum_colorIso (r := r) eA (c₁ := cA)
        (c₂ := denseRatColor hwPos) heA G (fun _ => Fin.elim0)
      have h0L : (fun j : Fin 0 => { p : (Chain.sigmaSum fun i : A => G (cA i)).carrier |
          (ofLex p).2 ∈ (Fin.elim0 : Fin 0 → Set (G (cA (ofLex p).1)).carrier) j }) =
          Fin.elim0 := by
        funext j; exact j.elim0
      have h0R : (fun j : Fin 0 => { p : (Chain.sigmaSum fun q : ℚ =>
          G (denseRatColor hwPos q)).carrier |
          (ofLex p).2 ∈ (Fin.elim0 : Fin 0 → Set (G (denseRatColor hwPos (ofLex p).1)).carrier) j })
          = Fin.elim0 := by
        funext j; exact j.elim0
      rw [h0L, h0R] at h3
      have h4 := chainSentType_shuffle (r := r) hwPos G
      have h5 : Finset.univ.image (fun i => chainSentType r (G i)) = W := by
        have hFun : (fun i => chainSentType r (G i)) = Wseq := funext hrepCol
        rw [hFun, hImgW]
      have hJAeqSh : C.subType JA = shuffleType W :=
        h1.trans (h2.trans (h3.trans (h4.trans (congrArg shuffleType h5))))
      rw [hJAeqSh]
      exact hShuffleInC
    let Pleft : C.M.carrier → Prop := fun q => ∀ E ∈ A, C.mkQ q < E
    have hDownLeft : ∀ x y : C.M.carrier, x ≤ y → Pleft y → Pleft x :=
      fun _ _ hxy hy E hE => lt_of_le_of_lt (C.mkQ_mono hxy) (hy E hE)
    have hConvL : IsConvex { q ∈ J | Pleft q } :=
      fun u v w hu hv huv hvw => ⟨hJconv hu.1 hv.1 huv hvw, hDownLeft w v hvw hv.2⟩
    have hConvGe : IsConvex { q ∈ J | ¬ Pleft q } :=
      fun u v w hu hv huv hvw => ⟨hJconv hu.1 hv.1 huv hvw, fun hw => hu.2 (hDownLeft u w huv hw)⟩
    have hSameL : ∀ x ∈ { q ∈ J | Pleft q }, ∀ y ∈ { q ∈ J | Pleft q }, C.Rel x y := by
      intro x hx y hy
      apply C.mkQ_eq_iff.mp
      obtain ⟨E₀, hE₀⟩ := hAne
      rcases lt_trichotomy (C.mkQ x) (C.mkQ y) with hlt | heq | hgt
      · have hyA : C.mkQ y ∈ A :=
          ⟨⟨x, hx.1, hlt⟩, let ⟨q₂, hq₂, h2⟩ := hE₀.2; ⟨q₂, hq₂, lt_trans (hy.2 E₀ hE₀) h2⟩⟩
        exact absurd (hy.2 (C.mkQ y) hyA) (lt_irrefl _)
      · exact heq
      · have hxA : C.mkQ x ∈ A :=
          ⟨⟨y, hy.1, hgt⟩, let ⟨q₂, hq₂, h2⟩ := hE₀.2; ⟨q₂, hq₂, lt_trans (hx.2 E₀ hE₀) h2⟩⟩
        exact absurd (hx.2 (C.mkQ x) hxA) (lt_irrefl _)
    let Jge : Set C.M.carrier := { q ∈ J | ¬ Pleft q }
    let Pmid : C.M.carrier → Prop := fun q => ∃ E ∈ A, C.mkQ q ≤ E
    have hDownMid : ∀ x y : C.M.carrier, x ≤ y → Pmid y → Pmid x := fun _ _ hxy ⟨E, hE, hyE⟩ =>
      ⟨E, hE, le_trans (C.mkQ_mono hxy) hyE⟩
    have hEqMid : { q ∈ Jge | Pmid q } = JA := by
      ext q; constructor
      · rintro ⟨⟨hqJ, hNotL⟩, ⟨E₂, hE₂, hqE₂⟩⟩
        dsimp only [Pleft] at hNotL; push Not at hNotL
        obtain ⟨E₁, hE₁, hE₁q⟩ := hNotL
        refine ⟨hqJ, ?_, ?_⟩
        · obtain ⟨q₁, hq₁, hlt1⟩ := hE₁.1; exact ⟨q₁, hq₁, lt_of_lt_of_le hlt1 hE₁q⟩
        · obtain ⟨q₂, hq₂, hlt2⟩ := hE₂.2; exact ⟨q₂, hq₂, lt_of_le_of_lt hqE₂ hlt2⟩
      · intro hq
        exact ⟨⟨hq.1, fun hAll => lt_irrefl _ (hAll (C.mkQ q) hq.2)⟩, ⟨C.mkQ q, hq.2, le_refl _⟩⟩
    have hConvR : IsConvex { q ∈ Jge | ¬ Pmid q } :=
      fun u v w hu hv huv hvw => ⟨hConvGe hu.1 hv.1 huv hvw, fun hw => hu.2 (hDownMid u w huv hw)⟩
    have hSameR : ∀ x ∈ { q ∈ Jge | ¬ Pmid q }, ∀ y ∈ { q ∈ Jge | ¬ Pmid q }, C.Rel x y := by
      intro x hx y hy
      apply C.mkQ_eq_iff.mp
      obtain ⟨E₀, hE₀⟩ := hAne
      have hxGt : ∀ E ∈ A, E < C.mkQ x := fun E hE => not_le.mp fun hle => hx.2 ⟨E, hE, hle⟩
      have hyGt : ∀ E ∈ A, E < C.mkQ y := fun E hE => not_le.mp fun hle => hy.2 ⟨E, hE, hle⟩
      rcases lt_trichotomy (C.mkQ x) (C.mkQ y) with hlt | heq | hgt
      · have hxA : C.mkQ x ∈ A :=
          ⟨let ⟨q₁, hq₁, h1⟩ := hE₀.1; ⟨q₁, hq₁, lt_trans h1 (hxGt E₀ hE₀)⟩, ⟨y, hy.1.1, hlt⟩⟩
        exact absurd (hxGt (C.mkQ x) hxA) (lt_irrefl _)
      · exact heq
      · have hyA : C.mkQ y ∈ A :=
          ⟨let ⟨q₁, hq₁, h1⟩ := hE₀.1; ⟨q₁, hq₁, lt_trans h1 (hyGt E₀ hE₀)⟩, ⟨x, hx.1.1, hgt⟩⟩
        exact absurd (hyGt (C.mkQ y) hyA) (lt_irrefl _)
    have hGeInC : C.InC Jge :=
      C.splitInC hDownMid (hEqMid.symm ▸ hJAInC) (C.classInC hConvR hSameR)
    exact C.splitInC hDownLeft (C.classInC hConvL hSameL) hGeInC
  · by_cases hJne : J.Nonempty
    · obtain ⟨q₀, hq₀J⟩ := hJne
      by_cases hAllSame : ∀ q ∈ J, C.mkQ q = C.mkQ q₀
      · exact C.classInC hJconv
          (fun x hx y hy => C.mkQ_eq_iff.mp ((hAllSame x hx).trans (hAllSame y hy).symm))
      · push Not at hAllSame
        obtain ⟨q₁, hq₁J, hq₁ne⟩ := hAllSame
        let Elo := min (C.mkQ q₀) (C.mkQ q₁)
        let Ehi := max (C.mkQ q₀) (C.mkQ q₁)
        have hLoLtHi : Elo < Ehi := by
          rcases lt_or_gt_of_ne hq₁ne with hlt | hgt
          · simp [Elo, Ehi, min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt), hlt]
          · simp [Elo, Ehi, min_eq_left (le_of_lt hgt), max_eq_right (le_of_lt hgt), hgt]
        have hLoMem : ∃ q ∈ J, C.mkQ q = Elo := by
          rcases le_total (C.mkQ q₀) (C.mkQ q₁) with h | h
          · exact ⟨q₀, hq₀J, (min_eq_left h).symm⟩
          · exact ⟨q₁, hq₁J, (min_eq_right h).symm⟩
        have hHiMem : ∃ q ∈ J, C.mkQ q = Ehi := by
          rcases le_total (C.mkQ q₀) (C.mkQ q₁) with h | h
          · exact ⟨q₁, hq₁J, (max_eq_right h).symm⟩
          · exact ⟨q₀, hq₀J, (max_eq_left h).symm⟩
        obtain ⟨qL, hqLJ, hqLEq⟩ := hLoMem
        obtain ⟨qH, hqHJ, hqHEq⟩ := hHiMem
        have hTwo : ∀ q ∈ J, C.mkQ q = Elo ∨ C.mkQ q = Ehi := by
          intro q hqJ
          rcases lt_trichotomy (C.mkQ q) Elo with h1 | h1 | h1
          · exact absurd ⟨Elo, ⟨q, hqJ, h1⟩, ⟨qH, hqHJ, hqHEq.symm ▸ hLoLtHi⟩⟩ hAne
          · exact Or.inl h1
          · rcases lt_trichotomy (C.mkQ q) Ehi with h2 | h2 | h2
            · exact absurd ⟨C.mkQ q, ⟨qL, hqLJ, hqLEq.symm ▸ h1⟩, ⟨qH, hqHJ, hqHEq.symm ▸ h2⟩⟩
                hAne
            · exact Or.inr h2
            · exact absurd ⟨Ehi, ⟨qL, hqLJ, hqLEq.symm ▸ hLoLtHi⟩, ⟨q, hqJ, h2⟩⟩ hAne
        let P : C.M.carrier → Prop := fun q => C.mkQ q ≤ Elo
        have hDown : ∀ x y : C.M.carrier, x ≤ y → P y → P x :=
          fun _ _ hxy hy => le_trans (C.mkQ_mono hxy) hy
        have hC1 : IsConvex { q ∈ J | P q } :=
          fun u v w hu hv huv hvw => ⟨hJconv hu.1 hv.1 huv hvw, hDown w v hvw hv.2⟩
        have hC2 : IsConvex { q ∈ J | ¬ P q } :=
          fun u v w hu hv huv hvw => ⟨hJconv hu.1 hv.1 huv hvw, fun hw => hu.2 (hDown u w huv hw)⟩
        have hSame1 : ∀ x ∈ { q ∈ J | P q }, ∀ y ∈ { q ∈ J | P q }, C.Rel x y := by
          intro x hx y hy
          have hxEq : C.mkQ x = Elo :=
            (hTwo x hx.1).resolve_right (fun h => not_le.mpr hLoLtHi (h ▸ hx.2))
          have hyEq : C.mkQ y = Elo :=
            (hTwo y hy.1).resolve_right (fun h => not_le.mpr hLoLtHi (h ▸ hy.2))
          exact C.mkQ_eq_iff.mp (hxEq.trans hyEq.symm)
        have hSame2 : ∀ x ∈ { q ∈ J | ¬ P q }, ∀ y ∈ { q ∈ J | ¬ P q }, C.Rel x y := by
          intro x hx y hy
          have hxEq : C.mkQ x = Ehi := (hTwo x hx.1).resolve_left (fun h => hx.2 (le_of_eq h))
          have hyEq : C.mkQ y = Ehi := (hTwo y hy.1).resolve_left (fun h => hy.2 (le_of_eq h))
          exact C.mkQ_eq_iff.mp (hxEq.trans hyEq.symm)
        exact C.splitInC hDown (C.classInC hC1 hSame1) (C.classInC hC2 hSame2)
    · rw [Set.not_nonempty_iff_eq_empty.mp hJne]; exact C.emptyInC

/-- Every countable `k`-labelled chain has its rank-`r` sentence type in `countableTypes k r`. -/
theorem chainSentType_mem_countableTypes {k r : ℕ} (M : CountableChain k) :
    chainSentType r M.toChain ∈ countableTypes k r := by
  let C : CtCtx k r := ⟨M⟩
  have hUnivInC : C.InC Set.univ :=
    C.classInC (fun _ _ _ _ _ _ _ => trivial)
      (fun x _ y _ => C.mkQ_eq_iff.mp (C.subsingletonQ (C.mkQ x) (C.mkQ y)))
  let e : ChainEquiv (M.toChain.restrict Set.univ) M.toChain :=
    { toOrderIso :=
        { toFun := Subtype.val
          invFun := fun x => ⟨x, trivial⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      map_pred := fun _ _ => Iff.rfl }
  have hEq : chainSentType r M.toChain = C.subType Set.univ := chainSentType_congr e r
  rw [hEq]
  exact hUnivInC

/-- Exact characterization of `countableTypes k r`: a rank-`r` sentence type belongs to
`countableTypes k r` iff it is realized by a countable `k`-labelled chain. -/
theorem mem_countableTypes_iff {k r : ℕ} (t : MSOType k r 0 0) :
    t ∈ countableTypes k r ↔ ∃ M : CountableChain k, chainSentType r M.toChain = t :=
  ⟨exists_countableChain_of_mem_countableTypes,
    fun ⟨M, hM⟩ => hM ▸ chainSentType_mem_countableTypes M⟩

/-! ### Nonempty, Minimum-Having, and Formula Satisfiability Decision Procedures -/

/-- Computable finset of rank-`r` (`r ≥ 1`) sentence types realized by nonempty countable chains. -/
def nonemptyCountableTypes (k r : ℕ) (hr : 1 ≤ r) : Finset (MSOType k r 0 0) :=
  (countableTypes k r).filter fun t => t.isNonempty hr

theorem mem_nonemptyCountableTypes_iff {k r : ℕ} (hr : 1 ≤ r) (t : MSOType k r 0 0) :
    t ∈ nonemptyCountableTypes k r hr ↔
      ∃ M : CountableChain k, Nonempty M.carrier ∧ chainSentType r M.toChain = t := by
  simp only [nonemptyCountableTypes, Finset.mem_filter, mem_countableTypes_iff]
  constructor
  · rintro ⟨⟨M, rfl⟩, hne⟩
    exact ⟨M, (MSOType.isNonempty_chainSentType hr M.toChain).mp hne, rfl⟩
  · rintro ⟨M, hne, rfl⟩
    exact ⟨⟨M, rfl⟩, (MSOType.isNonempty_chainSentType hr M.toChain).mpr hne⟩

/-- Computable finset of rank-`r` (`r ≥ 2`) sentence types realized by countable chains with a
minimum element. -/
def hasMinCountableTypes (k r : ℕ) (hr : 2 ≤ r) : Finset (MSOType k r 0 0) :=
  (countableTypes k r).filter fun t => t.hasMin hr

theorem mem_hasMinCountableTypes_iff {k r : ℕ} (hr : 2 ≤ r) (t : MSOType k r 0 0) :
    t ∈ hasMinCountableTypes k r hr ↔
      ∃ M : CountableChain k,
        (∃ a : M.carrier, ∀ b : M.carrier, ¬ b < a) ∧ chainSentType r M.toChain = t := by
  simp only [hasMinCountableTypes, Finset.mem_filter, mem_countableTypes_iff]
  constructor
  · rintro ⟨⟨M, rfl⟩, hmin⟩
    exact ⟨M, (MSOType.hasMin_chainSentType hr M.toChain).mp hmin, rfl⟩
  · rintro ⟨M, hmin, rfl⟩
    exact ⟨⟨M, rfl⟩, (MSOType.hasMin_chainSentType hr M.toChain).mpr hmin⟩

/-- Existential closure of an MSO formula `φ : ChainMSOFormula k m 0` into a sentence. -/
def ChainMSOFormula.existsClose {k : ℕ} : {m : ℕ} → ChainMSOFormula k m 0 → ChainMSOSentence k
  | 0, φ => φ
  | _ + 1, φ => (ChainMSOFormula.ex φ).existsClose

theorem ChainMSOFormula.realize_existsClose {k : ℕ} :
    ∀ {m : ℕ} (φ : ChainMSOFormula k m 0) (M : Chain.{0} k),
      φ.existsClose.Realize M Fin.elim0 Fin.elim0 ↔ ∃ v : Fin m → M.carrier, φ.Realize M v Fin.elim0
  | 0, φ, M => by
      constructor
      · intro h; exact ⟨Fin.elim0, h⟩
      · rintro ⟨v, hv⟩
        have h0 : v = Fin.elim0 := by funext i; exact i.elim0
        exact h0 ▸ hv
  | m + 1, φ, M => by
      rw [ChainMSOFormula.existsClose, ChainMSOFormula.realize_existsClose]
      simp only [ChainMSOFormula.realize_ex]
      constructor
      · rintro ⟨v, a, h⟩; exact ⟨Fin.snoc v a, h⟩
      · rintro ⟨v, hv⟩; exact ⟨Fin.init v, v (Fin.last m), (Fin.snoc_init_self v).symm ▸ hv⟩

/-- Computable decision procedure for MSO sentence satisfiability over countable `k`-chains. -/
def isCountableSat {k : ℕ} (φ : ChainMSOSentence k) : Bool :=
  decide (∃ t ∈ countableTypes k φ.qr, MSOType.evalFormula φ le_rfl t = true)

theorem isCountableSat_iff {k : ℕ} (φ : ChainMSOSentence k) :
    isCountableSat φ = true ↔ ∃ M : CountableChain k, φ.Realize M.toChain Fin.elim0 Fin.elim0 := by
  simp only [isCountableSat, decide_eq_true_eq, mem_countableTypes_iff]
  constructor
  · rintro ⟨t, ⟨M, rfl⟩, hEval⟩
    exact ⟨M, (realize_iff_evalFormula φ le_rfl M.toChain Fin.elim0 Fin.elim0).mpr hEval⟩
  · rintro ⟨M, hReal⟩
    exact ⟨chainSentType φ.qr M.toChain, ⟨M, rfl⟩,
      (realize_iff_evalFormula φ le_rfl M.toChain Fin.elim0 Fin.elim0).mp hReal⟩

/-- Computable decision procedure for satisfiability of a formula `φ(x̄)` over countable chains. -/
def isCountableSatFormula {k m : ℕ} (φ : ChainMSOFormula k m 0) : Bool :=
  isCountableSat φ.existsClose

theorem isCountableSatFormula_iff {k m : ℕ} (φ : ChainMSOFormula k m 0) :
    isCountableSatFormula φ = true ↔
      ∃ (M : CountableChain k) (v : Fin m → M.carrier), φ.Realize M.toChain v Fin.elim0 := by
  rw [isCountableSatFormula, isCountableSat_iff]
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨v, hv⟩ := (ChainMSOFormula.realize_existsClose φ M.toChain).mp hM
    exact ⟨M, v, hv⟩
  · rintro ⟨M, v, hv⟩
    exact ⟨M, (ChainMSOFormula.realize_existsClose φ M.toChain).mpr ⟨v, hv⟩⟩

end Papers.arxiv_2605_18248

end
