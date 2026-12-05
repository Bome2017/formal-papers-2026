module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadley Black, Geelon So, "Learning
   Nearest-Neighbor Maps from Adaptive Queries", arXiv:2608.07352,
   https://arxiv.org/abs/2608.07352. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07352.LowerBoundEngine

/-!
# Measurability of the Query-by-Query Simulator

This module establishes joint measurability of the query-by-query simulator primitives
(`nextQuery`, `applyAnswer`, `finalOutput`, `simRun`, `simHitSet`) from `LowerBoundEngine` with
respect to block-local oracles `blockOracle`. These measurability theorems discharge the hypotheses
of `pascal_hitAll_bound` and `neverHit_recovery_measure_zero` in continuous Euclidean lower bounds.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2608_07352

section SimMeasurability

variable {Q Ans Out α : Type*} [MeasurableSpace Q] [MeasurableSpace Ans] [MeasurableSpace Out]
  [MeasurableSpace α]

private theorem measurableSet_sigma_iff {ι : Type*} {π : ι → Type*}
    [∀ i, MeasurableSpace (π i)] {s : Set (Σ i, π i)} :
    MeasurableSet s ↔ ∀ i, MeasurableSet ((Sigma.mk i : π i → Σ j, π j) ⁻¹' s) :=
  MeasurableSpace.measurableSet_iInf

private theorem measurable_sigmaMk {ι : Type*} {π : ι → Type*}
    [∀ i, MeasurableSpace (π i)] (i : ι) : Measurable (Sigma.mk i : π i → Σ j, π j) :=
  fun _ hs ↦ measurableSet_sigma_iff.mp hs i

private theorem measurableEmbedding_sigmaMk {ι : Type*} {π : ι → Type*}
    [∀ i, MeasurableSpace (π i)] (i : ι) : MeasurableEmbedding (Sigma.mk i : π i → Σ j, π j) where
  injective := sigma_mk_injective
  measurable := measurable_sigmaMk i
  measurableSet_image' s hs := by
    classical
    rw [measurableSet_sigma_iff]
    intro j
    by_cases hji : j = i
    · subst hji
      simpa [sigma_mk_injective.preimage_image] using hs
    · have hemp : (Sigma.mk j : π j → Σ k, π k) ⁻¹' (Sigma.mk i '' s) = ∅ := by
        ext x
        simp [Ne.symm hji]
      rw [hemp]
      exact MeasurableSet.empty

private theorem measurable_from_sigma {ι : Type*} {π : ι → Type*} {β : Type*}
    [∀ i, MeasurableSpace (π i)] [MeasurableSpace β] {f : (Σ i, π i) → β}
    (hf : ∀ i, Measurable fun x : π i ↦ f ⟨i, x⟩) : Measurable f := by
  intro s hs
  rw [measurableSet_sigma_iff]
  intro i
  exact hf i hs

private theorem measurableSet_finSeq_len (m : ℕ) :
    MeasurableSet {s : FinSeq Q | s.1 = m} := by
  have heq : {s : FinSeq Q | s.1 = m} =
      (Sigma.mk (β := fun n ↦ Fin n → Q) m) '' univ := by
    ext ⟨m', f⟩
    simp only [mem_ofPred_eq, mem_image, mem_univ, true_and]
    exact ⟨fun h ↦ ⟨h ▸ f, by subst h; rfl⟩, fun ⟨g, hg⟩ ↦ congrArg Sigma.fst hg.symm⟩
  rw [heq]
  exact (measurableEmbedding_sigmaMk (π := fun n ↦ Fin n → Q) m).measurableSet_image.mpr
    MeasurableSet.univ

private theorem measurable_prod_option {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {fNone : X → Y} {fSome : X × Q → Y}
    (hNone : Measurable fNone) (hSome : Measurable fSome) :
    Measurable fun p : X × Option Q ↦
      match p.2 with
      | none => fNone p.1
      | some q => fSome (p.1, q) := by
  intro s hs
  have hpre :
      (fun p : X × Option Q ↦
        match p.2 with
        | none => fNone p.1
        | some q => fSome (p.1, q)) ⁻¹' s =
      ((fNone ⁻¹' s) ×ˢ ({none} : Set (Option Q))) ∪
        (Prod.map id some '' (fSome ⁻¹' s)) := by
    ext ⟨x, oq⟩
    cases oq with
    | none => simp
    | some q => simp
  rw [hpre]
  refine ((hNone hs).prod Option.measurableSet_none).union ?_
  have hme : MeasurableEmbedding (Prod.map (id : X → X) (some : Q → Option Q)) :=
    MeasurableEmbedding.id.prodMap Option.measurableEmbedding_some
  exact hme.measurableSet_image.mpr (hSome hs)

private theorem measurable_prod_sum {X A B Y : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace Y]
    {fInl : X × A → Y} {fInr : X × B → Y}
    (hInl : Measurable fInl) (hInr : Measurable fInr) :
    Measurable fun p : X × (A ⊕ B) ↦
      match p.2 with
      | .inl a => fInl (p.1, a)
      | .inr b => fInr (p.1, b) := by
  intro s hs
  have hpre :
      (fun p : X × (A ⊕ B) ↦
        match p.2 with
        | .inl a => fInl (p.1, a)
        | .inr b => fInr (p.1, b)) ⁻¹' s =
      (Prod.map id Sum.inl '' (fInl ⁻¹' s)) ∪ (Prod.map id Sum.inr '' (fInr ⁻¹' s)) := by
    ext ⟨x, ab⟩
    cases ab with
    | inl a => simp
    | inr b => simp
  rw [hpre]
  have h1 : MeasurableEmbedding (Prod.map (id : X → X) (Sum.inl : A → A ⊕ B)) :=
    MeasurableEmbedding.id.prodMap ⟨Sum.inl_injective, measurable_inl, fun _ hs ↦ hs.inl_image⟩
  have h2 : MeasurableEmbedding (Prod.map (id : X → X) (Sum.inr : B → A ⊕ B)) :=
    MeasurableEmbedding.id.prodMap ⟨Sum.inr_injective, measurable_inr, fun _ hs ↦ hs.inr_image⟩
  exact (h1.measurableSet_image.mpr (hInl hs)).union (h2.measurableSet_image.mpr (hInr hs))

private theorem measurableSet_simState_idx_lt :
    MeasurableSet {st : SimState Q Ans | st.2.2.1 < st.2.1.1} := by
  have heq : {st : SimState Q Ans | st.2.2.1 < st.2.1.1} =
      ⋃ m : ℕ, ⋃ j : ℕ, ⋃ (_ : j < m),
        ((fun st : SimState Q Ans ↦ st.2.1) ⁻¹' {s : FinSeq Q | s.1 = m}) ∩
        ((fun st : SimState Q Ans ↦ st.2.2.1) ⁻¹' {j}) := by
    ext st
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨st.2.1.1, st.2.2.1, h, rfl, rfl⟩,
      fun ⟨m, j, hjm, hm, hj⟩ ↦ hm ▸ hj ▸ hjm⟩
  rw [heq]
  refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun j ↦
    MeasurableSet.iUnion fun _ ↦ ?_
  exact ((measurable_fst.comp measurable_snd) (measurableSet_finSeq_len m)).inter
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)) (MeasurableSet.singleton j))

private theorem measurable_finSeq_get :
    Measurable fun p : FinSeq Q × ℕ ↦
      if h : p.2 < p.1.1 then some (p.1.2 ⟨p.2, h⟩) else (none : Option Q) := by
  let e : FinSeq Q × ℕ ≃ᵐ Σ m : ℕ, (Fin m → Q) × ℕ :=
    { toFun := fun p ↦ ⟨p.1.1, (p.1.2, p.2)⟩
      invFun := fun x ↦ (⟨x.1, x.2.1⟩, x.2.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      measurable_toFun := by
        intro s hs
        let mkM (m : ℕ) : (Fin m → Q) → FinSeq Q := fun f ↦ ⟨m, f⟩
        have hdecomp :
            (fun p : FinSeq Q × ℕ ↦ (⟨p.1.1, (p.1.2, p.2)⟩ : Σ m : ℕ, (Fin m → Q) × ℕ)) ⁻¹' s =
              ⋃ m : ℕ, (Prod.map (mkM m) (id : ℕ → ℕ)) ''
                {q : (Fin m → Q) × ℕ | (⟨m, q⟩ : Σ m : ℕ, (Fin m → Q) × ℕ) ∈ s} := by
          ext ⟨⟨m, f⟩, j⟩
          simp only [mem_preimage, mem_iUnion, mem_image, mem_ofPred_eq, mkM]
          exact ⟨fun h ↦ ⟨m, (f, j), h, rfl⟩, fun ⟨m', ⟨f', j'⟩, h, hp⟩ ↦ by
            rcases Prod.mk.inj hp with ⟨h1, rfl⟩; cases h1; exact h⟩
        change MeasurableSet ((fun p : FinSeq Q × ℕ ↦
          (⟨p.1.1, (p.1.2, p.2)⟩ : Σ m : ℕ, (Fin m → Q) × ℕ)) ⁻¹' s)
        rw [hdecomp]
        refine MeasurableSet.iUnion fun m ↦ ?_
        have hm : MeasurableSet {q : (Fin m → Q) × ℕ | (⟨m, q⟩ : Σ m : ℕ, (Fin m → Q) × ℕ) ∈ s} :=
          measurableSet_sigma_iff.mp hs m
        have hme : MeasurableEmbedding (Prod.map (mkM m) (id : ℕ → ℕ)) :=
          (measurableEmbedding_sigmaMk (π := fun n ↦ Fin n → Q) m).prodMap MeasurableEmbedding.id
        exact hme.measurableSet_image.mpr hm
      measurable_invFun := by
        refine measurable_from_sigma fun m ↦ ?_
        exact ((measurable_sigmaMk (π := fun n ↦ Fin n → Q) m).comp measurable_fst).prodMk
          measurable_snd }
  have hcomp :
      (fun p : FinSeq Q × ℕ ↦
        if h : p.2 < p.1.1 then some (p.1.2 ⟨p.2, h⟩) else (none : Option Q)) =
      (fun x : Σ m : ℕ, (Fin m → Q) × ℕ ↦
        if h : x.2.2 < x.1 then some (x.2.1 ⟨x.2.2, h⟩) else none) ∘ e := rfl
  rw [hcomp]
  refine (measurable_from_sigma fun m ↦ ?_).comp e.measurable
  intro t ht
  have hdecomp :
      (fun q : (Fin m → Q) × ℕ ↦
        if h : q.2 < m then some (q.1 ⟨q.2, h⟩) else (none : Option Q)) ⁻¹' t =
      ⋃ j : ℕ, {q : (Fin m → Q) × ℕ | q.2 = j} ∩
        {q : (Fin m → Q) × ℕ |
          if h : j < m then some (q.1 ⟨j, h⟩) ∈ t else (none : Option Q) ∈ t} := by
    ext ⟨f, j⟩
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨j, rfl, ?_⟩
      by_cases hjm : j < m <;> simpa [hjm] using h
    · rintro ⟨j', rfl, h⟩
      by_cases hjm : j < m <;> simpa [hjm] using h
  rw [hdecomp]
  refine MeasurableSet.iUnion fun j ↦ ?_
  have h1 : MeasurableSet {q : (Fin m → Q) × ℕ | q.2 = j} :=
    measurable_snd (MeasurableSet.singleton j)
  have h2 : MeasurableSet {q : (Fin m → Q) × ℕ |
      if h : j < m then some (q.1 ⟨j, h⟩) ∈ t else (none : Option Q) ∈ t} := by
    by_cases hjm : j < m
    · simp only [hjm, ↓reduceDIte]
      exact (Option.measurable_some.comp
        ((measurable_pi_apply (⟨j, hjm⟩ : Fin m)).comp measurable_fst)) ht
    · simp only [hjm, ↓reduceDIte]
      by_cases hn : (none : Option Q) ∈ t <;> simp [hn]
  exact h1.inter h2

/-- `nextQuery alg st` is measurable in `st` whenever `alg.step` is measurable. -/
theorem measurable_nextQuery {alg : AdaptiveQueryAlg Q Ans Out} (halg : Measurable alg.step) :
    Measurable (nextQuery alg) := by
  have hfirst : Measurable fun b : FinSeq Q ↦
      if hb : 0 < b.1 then some (b.2 ⟨0, hb⟩) else (none : Option Q) :=
    measurable_finSeq_get.comp (measurable_id.prodMk measurable_const)
  have hbranch2 : Measurable fun st : SimState Q Ans ↦
      match alg.step st.1 with
      | .inl _ => (none : Option Q)
      | .inr batch => if hb : 0 < batch.1 then some (batch.2 ⟨0, hb⟩) else none := by
    have heq : (fun st : SimState Q Ans ↦
        match alg.step st.1 with
        | .inl _ => (none : Option Q)
        | .inr batch => if hb : 0 < batch.1 then some (batch.2 ⟨0, hb⟩) else none) =
        Sum.elim (fun _ : Out ↦ (none : Option Q))
          (fun b : FinSeq Q ↦ if hb : 0 < b.1 then some (b.2 ⟨0, hb⟩) else none) ∘
        (alg.step ∘ Prod.fst) := by
      funext st
      cases h : alg.step st.1 <;> simp [h]
    rw [heq]
    exact (Measurable.sumElim measurable_const hfirst).comp (halg.comp measurable_fst)
  have hbranch1 : Measurable fun st : SimState Q Ans ↦
      if h : st.2.2.1 < st.2.1.1 then some (st.2.1.2 ⟨st.2.2.1, h⟩) else (none : Option Q) :=
    measurable_finSeq_get.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hpiece : nextQuery alg = Set.piecewise {st : SimState Q Ans | st.2.2.1 < st.2.1.1}
      (fun st ↦ if h : st.2.2.1 < st.2.1.1 then some (st.2.1.2 ⟨st.2.2.1, h⟩) else none)
      (fun st ↦ match alg.step st.1 with
        | .inl _ => none
        | .inr batch => if hb : 0 < batch.1 then some (batch.2 ⟨0, hb⟩) else none) := by
    funext st
    by_cases h : st.2.2.1 < st.2.1.1
    · simp [nextQuery_eq, Set.piecewise, h]
    · simp only [nextQuery_eq, Set.piecewise, mem_ofPred_eq, h, ↓reduceDIte, ↓reduceIte]
      rfl
  rw [hpiece]
  exact Measurable.piecewise measurableSet_simState_idx_lt hbranch1 hbranch2

/-- `finalOutput alg st` is measurable in `st` whenever `alg.step` is measurable. -/
theorem measurable_finalOutput {alg : AdaptiveQueryAlg Q Ans Out} (halg : Measurable alg.step) :
    Measurable (finalOutput alg) := by
  have hbranch2 : Measurable fun st : SimState Q Ans ↦
      match alg.step st.1 with
      | .inl out => some out
      | .inr _ => (none : Option Out) := by
    have heq : (fun st : SimState Q Ans ↦
        match alg.step st.1 with
        | .inl out => some out
        | .inr _ => (none : Option Out)) =
        Sum.elim (some : Out → Option Out) (fun _ : FinSeq Q ↦ (none : Option Out)) ∘
        (alg.step ∘ Prod.fst) := by
      funext st
      cases h : alg.step st.1 <;> simp [h]
    rw [heq]
    exact (Measurable.sumElim Option.measurable_some measurable_const).comp
      (halg.comp measurable_fst)
  have hpiece : finalOutput alg = Set.piecewise {st : SimState Q Ans | st.2.2.1 < st.2.1.1}
      (fun _ ↦ (none : Option Out))
      (fun st ↦ match alg.step st.1 with
        | .inl out => some out
        | .inr _ => none) := by
    funext st
    by_cases h : st.2.2.1 < st.2.1.1
    · simp [finalOutput_eq, Set.piecewise, h]
    · simp only [finalOutput_eq, Set.piecewise, mem_ofPred_eq, h, ↓reduceIte]
      rfl
  rw [hpiece]
  exact Measurable.piecewise measurableSet_simState_idx_lt measurable_const hbranch2

/-- `applyAnswer alg st a` is jointly measurable in `(st, a)` when `alg.step` is measurable. -/
theorem measurable_applyAnswer {alg : AdaptiveQueryAlg Q Ans Out} (halg : Measurable alg.step) :
    Measurable fun p : SimState Q Ans × Ans ↦ applyAnswer alg p.1 p.2 := by
  have hmk_sing : Measurable fun qa : Q × Ans ↦ FinSeq.singleton qa :=
    (measurable_sigmaMk (π := fun n ↦ Fin n → Q × Ans) 1).comp
      (Measurable.of_eval fun _ ↦ measurable_id)
  have hget_opt : Measurable (nextQuery alg) := measurable_nextQuery halg
  have hlt_set : MeasurableSet {p : SimState Q Ans × Ans | p.1.2.2.1 < p.1.2.1.1} :=
    measurableSet_simState_idx_lt.preimage measurable_fst
  -- Branch 1: `p.1.2.2.1 < p.1.2.1.1` (continuing an active batch).
  let branch1 : SimState Q Ans × Ans → SimState Q Ans := fun p ↦
    match nextQuery alg p.1 with
    | none => p.1
    | some q =>
      let inProg' := FinSeq.append p.1.2.2.2 (FinSeq.singleton (q, p.2))
      if p.1.2.2.1 + 1 < p.1.2.1.1 then
        (p.1.1, p.1.2.1, p.1.2.2.1 + 1, inProg')
      else
        (FinSeq.append p.1.1 inProg', FinSeq.empty, 0, FinSeq.empty)
  have hbranch1_meas : Measurable branch1 := by
    have hlt1 : MeasurableSet {p : SimState Q Ans × Ans | p.1.2.2.1 + 1 < p.1.2.1.1} := by
      have heq : {p : SimState Q Ans × Ans | p.1.2.2.1 + 1 < p.1.2.1.1} =
          ⋃ m : ℕ, ⋃ j : ℕ, ⋃ (_ : j + 1 < m),
            ((fun p : SimState Q Ans × Ans ↦ p.1.2.1) ⁻¹' {s : FinSeq Q | s.1 = m}) ∩
            ((fun p : SimState Q Ans × Ans ↦ p.1.2.2.1) ⁻¹' {j}) := by
        ext ⟨st, a⟩
        simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
        exact ⟨fun h ↦ ⟨st.2.1.1, st.2.2.1, h, rfl, rfl⟩,
          fun ⟨m, j, hjm, hm, hj⟩ ↦ hm ▸ hj ▸ hjm⟩
      rw [heq]
      refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun j ↦
        MeasurableSet.iUnion fun _ ↦ ?_
      exact ((measurable_fst.comp (measurable_snd.comp measurable_fst))
          (measurableSet_finSeq_len m)).inter
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
          (MeasurableSet.singleton j))
    let fSome : (SimState Q Ans × Ans) × Q → SimState Q Ans := fun x ↦
      let inProg' := FinSeq.append x.1.1.2.2.2 (FinSeq.singleton (x.2, x.1.2))
      if x.1.1.2.2.1 + 1 < x.1.1.2.1.1 then
        (x.1.1.1, x.1.1.2.1, x.1.1.2.2.1 + 1, inProg')
      else
        (FinSeq.append x.1.1.1 inProg', FinSeq.empty, 0, FinSeq.empty)
    have hfSome : Measurable fSome := by
      have hinp : Measurable fun x : (SimState Q Ans × Ans) × Q ↦
          FinSeq.append x.1.1.2.2.2 (FinSeq.singleton (x.2, x.1.2)) :=
        FinSeq.measurable_append.comp
          ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
            (measurable_fst.comp measurable_fst)))).prodMk
            (hmk_sing.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
      have hfst : Measurable fun x : (SimState Q Ans × Ans) × Q ↦
          (x.1.1.1, x.1.1.2.1, x.1.1.2.2.1 + 1,
            FinSeq.append x.1.1.2.2.2 (FinSeq.singleton (x.2, x.1.2))) :=
        (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk <|
          (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk <|
            ((measurable_add_const 1).comp (measurable_fst.comp (measurable_snd.comp
              (measurable_snd.comp (measurable_fst.comp measurable_fst))))).prodMk hinp
      have hsnd : Measurable fun x : (SimState Q Ans × Ans) × Q ↦
          ((FinSeq.append x.1.1.1 (FinSeq.append x.1.1.2.2.2 (FinSeq.singleton (x.2, x.1.2))),
            FinSeq.empty, 0, FinSeq.empty) : SimState Q Ans) :=
        (FinSeq.measurable_append.comp
          ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk hinp)).prodMk
          (measurable_const (a := ((FinSeq.empty, 0, FinSeq.empty) :
            FinSeq Q × ℕ × FinSeq (Q × Ans))))
      exact Measurable.ite (hlt1.preimage measurable_fst) hfst hsnd
    exact (measurable_prod_option measurable_fst hfSome).comp
      (measurable_id.prodMk (hget_opt.comp measurable_fst))
  -- Branch 2: `¬ p.1.2.2.1 < p.1.2.1.1` (starting a new batch from `alg.step p.1.1`).
  let branch2 : SimState Q Ans × Ans → SimState Q Ans := fun p ↦
    match nextQuery alg p.1 with
    | none => p.1
    | some q =>
      match alg.step p.1.1 with
      | .inl _ => p.1
      | .inr batch =>
        let inProg' := FinSeq.singleton (q, p.2)
        if 1 < batch.1 then (p.1.1, batch, 1, inProg')
        else (FinSeq.append p.1.1 inProg', FinSeq.empty, 0, FinSeq.empty)
  have hbranch2_meas : Measurable branch2 := by
    have h1lt : MeasurableSet {z : ((SimState Q Ans × Ans) × Q) × FinSeq Q | 1 < z.2.1} := by
      have : {z : ((SimState Q Ans × Ans) × Q) × FinSeq Q | 1 < z.2.1} =
          ⋃ m : ℕ, ⋃ (_ : 1 < m), Prod.snd ⁻¹' {b : FinSeq Q | b.1 = m} := by
        ext ⟨_, b⟩
        simp only [mem_ofPred_eq, mem_iUnion, mem_preimage]
        exact ⟨fun h ↦ ⟨b.1, h, rfl⟩, fun ⟨m, hm, hbm⟩ ↦ hbm ▸ hm⟩
      rw [this]
      exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
        measurable_snd (measurableSet_finSeq_len m)
    have hsing_z : Measurable fun z : ((SimState Q Ans × Ans) × Q) × FinSeq Q ↦
        FinSeq.singleton (z.1.2, z.1.1.2) :=
      hmk_sing.comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.comp (measurable_fst.comp measurable_fst)))
    have hthen : Measurable fun z : ((SimState Q Ans × Ans) × Q) × FinSeq Q ↦
        (z.1.1.1.1, z.2, 1, FinSeq.singleton (z.1.2, z.1.1.2)) :=
      (measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk <|
        measurable_snd.prodMk (measurable_const.prodMk hsing_z)
    have helse : Measurable fun z : ((SimState Q Ans × Ans) × Q) × FinSeq Q ↦
        ((FinSeq.append z.1.1.1.1 (FinSeq.singleton (z.1.2, z.1.1.2)),
          FinSeq.empty, 0, FinSeq.empty) : SimState Q Ans) :=
      (FinSeq.measurable_append.comp
        ((measurable_fst.comp (measurable_fst.comp
          (measurable_fst.comp measurable_fst))).prodMk hsing_z)).prodMk
        (measurable_const (a := ((FinSeq.empty, 0, FinSeq.empty) :
          FinSeq Q × ℕ × FinSeq (Q × Ans))))
    have hite_z : Measurable fun z : ((SimState Q Ans × Ans) × Q) × FinSeq Q ↦
        if 1 < z.2.1 then (z.1.1.1.1, z.2, 1, FinSeq.singleton (z.1.2, z.1.1.2))
        else (FinSeq.append z.1.1.1.1 (FinSeq.singleton (z.1.2, z.1.1.2)),
          FinSeq.empty, 0, FinSeq.empty) :=
      Measurable.ite h1lt hthen helse
    have hfSome : Measurable fun x : (SimState Q Ans × Ans) × Q ↦
        match alg.step x.1.1.1 with
        | .inl _ => x.1.1
        | .inr batch =>
          let inProg' := FinSeq.singleton (x.2, x.1.2)
          if 1 < batch.1 then (x.1.1.1, batch, 1, inProg')
          else (FinSeq.append x.1.1.1 inProg', FinSeq.empty, 0, FinSeq.empty) := by
      have hcomp := (measurable_prod_sum
          (fInl := fun z : ((SimState Q Ans × Ans) × Q) × Out ↦ z.1.1.1)
          (measurable_fst.comp (measurable_fst.comp measurable_fst))
          hite_z).comp
        (measurable_id.prodMk (halg.comp (measurable_fst.comp
          (measurable_fst.comp measurable_fst))))
      convert hcomp using 1
      funext x
      dsimp only [Function.comp_apply, id_eq]
      cases alg.step x.1.1.1 <;> simp
    exact (measurable_prod_option measurable_fst hfSome).comp
      (measurable_id.prodMk (hget_opt.comp measurable_fst))
  have hpiece :
      (fun p : SimState Q Ans × Ans ↦ applyAnswer alg p.1 p.2) =
        Set.piecewise {p : SimState Q Ans × Ans | p.1.2.2.1 < p.1.2.1.1} branch1 branch2 := by
    funext ⟨st, a⟩
    by_cases h : st.2.2.1 < st.2.1.1
    · simp [applyAnswer_eq, Set.piecewise, branch1, nextQuery_eq, h]
    · simp only [applyAnswer_eq, Set.piecewise, mem_ofPred_eq, h, ite_false, dite_false,
        branch2, nextQuery_eq]
      cases alg.step st.1 with
      | inl _ => rfl
      | inr batch =>
        by_cases hb : 0 < batch.1 <;> simp [hb]
  rw [hpiece]
  exact Measurable.piecewise hlt_set hbranch1_meas hbranch2_meas

/-- Joint measurability of `simRun` and `simHitSet` for a measurable deterministic algorithm
interacting with a jointly measurable `blockOracle`. -/
theorem measurable_simRun_and_simHitSet {k : ℕ}
    {alg : AdaptiveQueryAlg Q Ans Out} (halg : Measurable alg.step)
    {baseOracle : Q → Ans} (hbase : Measurable baseOracle)
    {blockOf : Q → Option (Fin k)} (hblk : ∀ i, MeasurableSet {q : Q | blockOf q = some i})
    {Hits : Fin k → Q → α → Prop} [∀ i q a, Decidable (Hits i q a)]
    (hHits : ∀ i, MeasurableSet {p : Q × α | Hits i p.1 p.2})
    {hitAns : Fin k → α → Ans} (hhitAns : ∀ i, Measurable (hitAns i)) :
    ∀ (m : ℕ),
      Measurable (fun p : (Fin k → α) × SimState Q Ans ↦
        simRun alg (blockOracle baseOracle blockOf Hits hitAns p.1) m p.2) ∧
      ∀ i₀ : Fin k, MeasurableSet {p : (Fin k → α) × SimState Q Ans |
        i₀ ∈ simHitSet alg baseOracle blockOf Hits hitAns p.1 m p.2} := by
  have ho_meas : Measurable fun p : (Fin k → α) × Q ↦
      blockOracle baseOracle blockOf Hits hitAns p.1 p.2 := by
    have hfin_ite : ∀ (s : Finset (Fin k)),
        Measurable fun p : (Fin k → α) × Q ↦
          match blockOf p.2 with
          | none => baseOracle p.2
          | some i =>
            if i ∈ s then (if Hits i p.2 (p.1 i) then hitAns i (p.1 i) else baseOracle p.2)
            else baseOracle p.2 := by
      intro s
      induction s using Finset.induction with
      | empty =>
        have : (fun p : (Fin k → α) × Q ↦
            match blockOf p.2 with
            | none => baseOracle p.2
            | some i =>
              if i ∈ (∅ : Finset (Fin k)) then
                (if Hits i p.2 (p.1 i) then hitAns i (p.1 i) else baseOracle p.2)
              else baseOracle p.2) = fun p ↦ baseOracle p.2 := by
          funext p; cases blockOf p.2 <;> simp
        rw [this]
        exact hbase.comp measurable_snd
      | insert a s ha ih =>
        have hset : MeasurableSet {p : (Fin k → α) × Q | blockOf p.2 = some a} :=
          (hblk a).preimage measurable_snd
        have hhit_a : MeasurableSet {p : (Fin k → α) × Q | Hits a p.2 (p.1 a)} :=
          (hHits a).preimage (measurable_snd.prodMk ((measurable_pi_apply a).comp measurable_fst))
        have hbranch_a : Measurable fun p : (Fin k → α) × Q ↦
            if Hits a p.2 (p.1 a) then hitAns a (p.1 a) else baseOracle p.2 :=
          Measurable.ite hhit_a ((hhitAns a).comp ((measurable_pi_apply a).comp measurable_fst))
            (hbase.comp measurable_snd)
        have hpiece :
            (fun p : (Fin k → α) × Q ↦
              match blockOf p.2 with
              | none => baseOracle p.2
              | some i =>
                if i ∈ insert a s then
                  (if Hits i p.2 (p.1 i) then hitAns i (p.1 i) else baseOracle p.2)
                else baseOracle p.2) =
            Set.piecewise {p : (Fin k → α) × Q | blockOf p.2 = some a}
              (fun p : (Fin k → α) × Q ↦
                if Hits a p.2 (p.1 a) then hitAns a (p.1 a) else baseOracle p.2)
              (fun p : (Fin k → α) × Q ↦ match blockOf p.2 with
                | none => baseOracle p.2
                | some i =>
                  if i ∈ s then (if Hits i p.2 (p.1 i) then hitAns i (p.1 i) else baseOracle p.2)
                  else baseOracle p.2) := by
          funext p
          by_cases hpa : blockOf p.2 = some a
          · simp [Set.piecewise, hpa]
          · simp only [Set.piecewise, mem_ofPred_eq, hpa, ite_false]
            cases hbp : blockOf p.2 with
            | none => rfl
            | some i =>
              have hia : i ≠ a := fun h ↦ hpa (hbp.trans (congrArg some h))
              simp [Finset.mem_insert, hia]
        rw [hpiece]
        exact Measurable.piecewise hset hbranch_a ih
    have heq : (fun p : (Fin k → α) × Q ↦ blockOracle baseOracle blockOf Hits hitAns p.1 p.2) =
        fun p ↦ match blockOf p.2 with
          | none => baseOracle p.2
          | some i =>
            if i ∈ (Finset.univ : Finset (Fin k)) then
              (if Hits i p.2 (p.1 i) then hitAns i (p.1 i) else baseOracle p.2)
            else baseOracle p.2 := by
      funext p
      cases h : blockOf p.2 <;> simp [blockOracle_eq, h]
    rw [heq]
    exact hfin_ite Finset.univ
  have hnq_meas : Measurable (nextQuery alg) := measurable_nextQuery halg
  have haa_meas : Measurable fun p : SimState Q Ans × Ans ↦ applyAnswer alg p.1 p.2 :=
    measurable_applyAnswer halg
  have hnextState_meas : Measurable fun p : (Fin k → α) × SimState Q Ans ↦
      match nextQuery alg p.2 with
      | none => p.2
      | some q => applyAnswer alg p.2 (blockOracle baseOracle blockOf Hits hitAns p.1 q) := by
    have hfSome : Measurable fun z : ((Fin k → α) × SimState Q Ans) × Q ↦
        applyAnswer alg z.1.2 (blockOracle baseOracle blockOf Hits hitAns z.1.1 z.2) :=
      haa_meas.comp ((measurable_snd.comp measurable_fst).prodMk
        (ho_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
    exact (measurable_prod_option measurable_snd hfSome).comp
      (measurable_id.prodMk (hnq_meas.comp measurable_snd))
  intro m
  induction m with
  | zero =>
    refine ⟨by simpa only [simRun_zero] using measurable_snd, fun i₀ ↦ ?_⟩
    have : {p : (Fin k → α) × SimState Q Ans |
        i₀ ∈ simHitSet alg baseOracle blockOf Hits hitAns p.1 0 p.2} = ∅ := by
      ext p; simp [simHitSet_zero]
    rw [this]
    exact MeasurableSet.empty
  | succ m ih =>
    obtain ⟨ih_run, ih_hit⟩ := ih
    have hnone_set : MeasurableSet {p : (Fin k → α) × SimState Q Ans | nextQuery alg p.2 = none} :=
      (hnq_meas.comp measurable_snd) Option.measurableSet_none
    constructor
    · have hrun_eq :
          (fun p : (Fin k → α) × SimState Q Ans ↦
            simRun alg (blockOracle baseOracle blockOf Hits hitAns p.1) (m + 1) p.2) =
          Set.piecewise {p | nextQuery alg p.2 = none} (fun p ↦ p.2)
            (fun p ↦ simRun alg (blockOracle baseOracle blockOf Hits hitAns p.1) m
              (match nextQuery alg p.2 with
               | none => p.2
               | some q =>
                 applyAnswer alg p.2 (blockOracle baseOracle blockOf Hits hitAns p.1 q))) := by
        funext p
        by_cases h : nextQuery alg p.2 = none
        · simp [Set.piecewise, simRun_succ, h]
        · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp h
          simp [Set.piecewise, simRun_succ, hq]
      rw [hrun_eq]
      exact Measurable.piecewise hnone_set measurable_snd
        (ih_run.comp (measurable_fst.prodMk hnextState_meas))
    · intro i₀
      have hhitNow : MeasurableSet {p : (Fin k → α) × SimState Q Ans |
          ∃ q, nextQuery alg p.2 = some q ∧ blockOf q = some i₀ ∧ Hits i₀ q (p.1 i₀)} := by
        let S_q : Set ((Fin k → α) × Option Q) :=
          Prod.map id some '' {z : (Fin k → α) × Q | blockOf z.2 = some i₀ ∧ Hits i₀ z.2 (z.1 i₀)}
        have hSq : MeasurableSet S_q := by
          have hme : MeasurableEmbedding (Prod.map (id : (Fin k → α) → (Fin k → α))
              (some : Q → Option Q)) :=
            MeasurableEmbedding.id.prodMap Option.measurableEmbedding_some
          refine hme.measurableSet_image.mpr ?_
          exact ((hblk i₀).preimage measurable_snd).inter
            ((hHits i₀).preimage
              (measurable_snd.prodMk ((measurable_pi_apply i₀).comp measurable_fst)))
        have heq : {p : (Fin k → α) × SimState Q Ans |
            ∃ q, nextQuery alg p.2 = some q ∧ blockOf q = some i₀ ∧ Hits i₀ q (p.1 i₀)} =
            (fun p : (Fin k → α) × SimState Q Ans ↦ (p.1, nextQuery alg p.2)) ⁻¹' S_q := by
          ext ⟨u, st⟩
          simp only [mem_ofPred_eq, mem_preimage, S_q, mem_image]
          cases hnq : nextQuery alg st with
          | none => simp
          | some q => simp
        rw [heq]
        exact (measurable_fst.prodMk (hnq_meas.comp measurable_snd)) hSq
      have hrest : MeasurableSet {p : (Fin k → α) × SimState Q Ans |
          nextQuery alg p.2 ≠ none ∧
          i₀ ∈ simHitSet alg baseOracle blockOf Hits hitAns p.1 m
            (match nextQuery alg p.2 with
             | none => p.2
             | some q => applyAnswer alg p.2 (blockOracle baseOracle blockOf Hits hitAns p.1 q))} :=
        hnone_set.compl.inter ((ih_hit i₀).preimage (measurable_fst.prodMk hnextState_meas))
      have heq_set :
          {p : (Fin k → α) × SimState Q Ans |
            i₀ ∈ simHitSet alg baseOracle blockOf Hits hitAns p.1 (m + 1) p.2} =
          {p | ∃ q, nextQuery alg p.2 = some q ∧ blockOf q = some i₀ ∧ Hits i₀ q (p.1 i₀)} ∪
          {p | nextQuery alg p.2 ≠ none ∧
            i₀ ∈ simHitSet alg baseOracle blockOf Hits hitAns p.1 m
              (match nextQuery alg p.2 with
               | none => p.2
               | some q =>
                 applyAnswer alg p.2 (blockOracle baseOracle blockOf Hits hitAns p.1 q))} := by
        ext ⟨u, st⟩
        simp only [mem_ofPred_eq, mem_union]
        cases hnq : nextQuery alg st with
        | none => simp [simHitSet_succ, hnq]
        | some q =>
          simp only [simHitSet_succ, hnq, Option.some.injEq, exists_eq_left', ne_eq, reduceCtorEq,
            not_false_eq_true, true_and]
          cases hbq : blockOf q with
          | none => simp
          | some i =>
            by_cases hhit : Hits i q (u i)
            · simp only [hhit, ↓reduceIte, Finset.mem_insert, Option.some.injEq]
              constructor
              · rintro (rfl | h)
                · exact Or.inl ⟨rfl, hhit⟩
                · exact Or.inr h
              · rintro (⟨rfl, _⟩ | h)
                · exact Or.inl rfl
                · exact Or.inr h
            · simp only [hhit, ↓reduceIte, Option.some.injEq]
              exact ⟨fun h ↦ Or.inr h, fun h ↦ by
                rcases h with ⟨rfl, hh⟩ | h
                · exact (hhit hh).elim
                · exact h⟩
      rw [heq_set]
      exact hhitNow.union hrest

/-- Corollary: `Dᶜ ⊆ simHitSet ...` and `i₀ ∉ simHitSet ...` are measurable in `u`. -/
theorem measurable_hitAll_and_notMem {k : ℕ}
    {alg : AdaptiveQueryAlg Q Ans Out} (halg : Measurable alg.step)
    {baseOracle : Q → Ans} (hbase : Measurable baseOracle)
    {blockOf : Q → Option (Fin k)} (hblk : ∀ i, MeasurableSet {q : Q | blockOf q = some i})
    {Hits : Fin k → Q → α → Prop} [∀ i q a, Decidable (Hits i q a)]
    (hHits : ∀ i, MeasurableSet {p : Q × α | Hits i p.1 p.2})
    {hitAns : Fin k → α → Ans} (hhitAns : ∀ i, Measurable (hitAns i)) :
    (∀ (m : ℕ) (D : Finset (Fin k)) (u₀ : Fin k → α) (st : SimState Q Ans),
      MeasurableSet {u : Fin k → α |
        Dᶜ ⊆ simHitSet alg baseOracle blockOf Hits hitAns (mergeBlocks D u₀ u) m st}) ∧
    (∀ (m : ℕ) (i₀ : Fin k),
      MeasurableSet {u : Fin k → α |
        i₀ ∉ simHitSet alg baseOracle blockOf Hits hitAns u m initSimState}) := by
  have hsim := measurable_simRun_and_simHitSet halg hbase hblk hHits hhitAns
  constructor
  · intro m D u₀ st
    have hmerge : Measurable (mergeBlocks D u₀) := by
      refine Measurable.of_eval fun j ↦ ?_
      by_cases hj : j ∈ D
      · simp [hj]
      · simpa [hj] using measurable_pi_apply j
    have heq : {u : Fin k → α |
        Dᶜ ⊆ simHitSet alg baseOracle blockOf Hits hitAns (mergeBlocks D u₀ u) m st} =
        ⋂ i ∈ Dᶜ, {u : Fin k → α |
          i ∈ simHitSet alg baseOracle blockOf Hits hitAns (mergeBlocks D u₀ u) m st} := by
      ext u; simp [Finset.subset_iff]
    rw [heq]
    refine MeasurableSet.biInter (Finset.countable_toSet _) fun i _ ↦ ?_
    exact ((hsim m).2 i).preimage (hmerge.prodMk measurable_const)
  · intro m i₀
    exact (((hsim m).2 i₀).preimage (measurable_id.prodMk measurable_const)).compl

end SimMeasurability

/-- Joint measurability of exact hidden-set recovery `{(ω, θ) | ∃ out, Outputs (o θ) out ∧
out.toSet = (Hseq θ).toSet}` under a uniform query budget `M`. -/
theorem measurableSet_recovery_param {Ω Θ Q E : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [MeasurableSpace Q] [TopologicalSpace E] [T2Space E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (R : RandomizedQueryAlg Ω Q E (FinSeq E)) (hR : R.IsMeasurable)
    {o : Θ → Q → E} (ho : Measurable (Function.uncurry o))
    {Hseq : Θ → FinSeq E} (hH : Measurable Hseq) {M : ℕ}
    (hBound : ∀ θ, R.QueryBound (o θ) M) :
    MeasurableSet {p : Ω × Θ | ∃ out : FinSeq E,
      (R.alg p.1).Outputs (o p.2) out ∧ out.toSet = (Hseq p.2).toSet} := by
  have hrun := (R.measurable_run_param hR ho M).2
  let target : Set (Option (FinSeq E) × FinSeq E) :=
    Prod.map (some : FinSeq E → Option (FinSeq E)) (id : FinSeq E → FinSeq E) ''
      {q : FinSeq E × FinSeq E | q.1.toSet = q.2.toSet}
  have htarget_meas : MeasurableSet target := by
    have hme : MeasurableEmbedding
        (Prod.map (some : FinSeq E → Option (FinSeq E)) (id : FinSeq E → FinSeq E)) :=
      Option.measurableEmbedding_some.prodMap MeasurableEmbedding.id
    exact hme.measurableSet_image.mpr FinSeq.measurableSet_toSet_eq
  have heq :
      {p : Ω × Θ | ∃ out : FinSeq E,
        (R.alg p.1).Outputs (o p.2) out ∧ out.toSet = (Hseq p.2).toSet} =
      (fun p : Ω × Θ ↦ (((R.alg p.1).run (o p.2) M).2.2, Hseq p.2)) ⁻¹' target := by
    ext ⟨ω, θ⟩
    simp only [mem_ofPred_eq, mem_preimage, target, mem_image]
    have hqb := (RandomizedQueryAlg.queryBound_iff.mp (hBound θ)) ω
    constructor
    · rintro ⟨out, hout, hset⟩
      refine ⟨(out, Hseq θ), hset, ?_⟩
      exact Prod.ext
        ((AdaptiveQueryAlg.outputs_iff_run_eq_some_of_queryBound hqb).mp hout).symm rfl
    · rintro ⟨⟨out, h'⟩, hset, hpair⟩
      rcases Prod.mk.inj hpair with ⟨h1, rfl⟩
      exact ⟨out,
        (AdaptiveQueryAlg.outputs_iff_run_eq_some_of_queryBound hqb).mpr h1.symm, hset⟩
  rw [heq]
  exact (hrun.prodMk (hH.comp measurable_snd)) htarget_meas

end Papers.arxiv_2608_07352
