module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Schmidt, Mohamed Maizia, Victor
   Lagerkvist, Johannes K. Fichte, "Representative Sets in Propositional Abduction",
   arXiv:2607.21183, https://arxiv.org/abs/2607.21183, DOI: https://doi.org/10.4204/EPTCS.450.1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21183.ClassicalComplexity
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Parameterized Complexity of `RepABD(Γ)` for Parameter `k` (Section 5.1)

- **Lemma 5.1 (`lemma_pRepABD_k_coW1_IS1_2`)**: `IS₁² ⊆ ⟨Γ⟩ → p-RepABD(Γ, k)` is `coW[1]`-hard.
- **Lemma 5.2 (`lemma_pRepABD_k_coW1_IM`)**: `IM ⊆ ⟨Γ⟩ → p-RepABD(Γ, k)` is `coW[1]`-hard.
-/

public section

namespace Papers.arxiv_2607_21183

open Cslib.Complexity Cslib.Logic Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Helper: `FPT` closure under complement and `FPTReducible` from poly-time -/

/-- `FPT` is closed under complement. -/
theorem mem_FPT_compl_iff {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {A : Set α} :
    Aᶜ ∈ FPT enc κ ↔ A ∈ FPT enc κ :=
  ⟨fun h => compl_compl A ▸ compl_mem_FPT h, compl_mem_FPT⟩

/-- Every polynomial-time reduction with a parameter upper bound is an FPT reduction. -/
theorem fptReducible_of_polyTime {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {κA : α → ℕ} {κB : β → ℕ} {A : Set α} {B : Set β}
    {r : α → β} (hr : ComputableInPolyTime r encA encB)
    (hAB : ∀ a, a ∈ A ↔ r a ∈ B)
    {g : ℕ → ℕ} (hg : ∀ a, κB (r a) ≤ g (κA a)) :
    FPTReducible encA encB κA κB A B :=
  ⟨r, ⟨hr.computableInFPTTime κA, g, hg⟩, hAB⟩

/-! ### Lemma 5.1 (`p-RepABD(Γ, k)` is `coW[1]`-hard for `IS₁² ⊆ ⟨Γ⟩`) -/

private theorem nandRel_prime : IsPrime nandRel := by
  refine ⟨?_, fun i h => ?_⟩
  · rintro i ⟨j, hij, h⟩
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · have h1 := h ![false, true] (Or.inl rfl); exact absurd h1 (by decide)
    · have h1 := h ![false, true] (Or.inl rfl); exact absurd h1 (by decide)
    · exact (hij rfl).elim
  · fin_cases i
    · have := (h ![false, true]).mp (Or.inl rfl)
      change (_ = false ∨ _ = false) at this; exact absurd this (by decide)
    · have := (h ![true, false]).mp (Or.inr rfl)
      change (_ = false ∨ _ = false) at this; exact absurd this (by decide)

private theorem impRel_prime : IsPrime impRel := by
  refine ⟨?_, fun i h => ?_⟩
  · rintro i ⟨j, hij, h⟩
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · have h1 := h ![false, true] (by change _ → _; decide); exact absurd h1 (by decide)
    · have h1 := h ![false, true] (by change _ → _; decide); exact absurd h1 (by decide)
    · exact (hij rfl).elim
  · fin_cases i
    · have := (h ![false, false]).mp (by change _ → _; decide)
      change (true = true → false = true) at this; exact absurd (this rfl) (by decide)
    · have := (h ![true, true]).mp (by change _ → _; decide)
      change (true = true → false = true) at this; exact absurd (this rfl) (by decide)

/-- **Lemma 5.1** of `arXiv:2607.21183`: `p-RepABD(Γ, k)` is `coW[1]`-hard whenever
`IS₁² ⊆ ⟨Γ⟩`. -/
theorem lemma_pRepABD_k_coW1_IS1_2 {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hco : coClone_IS1_2 ⊆ clos (langOf arity sem)) :
    coWHard 1 (encRepABDInstance encRel) paramK (RepABD arity sem) := by
  classical
  rw [coWHard_iff_wHard_compl]
  have hnand : nandRel ∈ closNeq (langOf arity sem) :=
    (lemma_can_define (hco (subset_clos _ rfl))).1 nandRel_prime
  let uAr : Unit → ℕ := fun _ => 2
  let uSem : Unit → List Bool → Bool := fun _ bs => match bs with | [x, y] => !x || !y | _ => false
  let encU : Unit ↪ List Bool :=
    Function.Embedding.trans ⟨fun _ => false, fun _ _ _ => rfl⟩ encBool
  have hsubU : langOf uAr uSem ⊆ closNeq (langOf arity sem) := by
    rintro _ ⟨⟨⟩, rfl⟩
    convert hnand using 1; ext; · rfl
    · refine heq_of_eq (Set.ext fun a => ?_)
      change (uSem () (List.ofFn a) = true) ↔ (a 0 = false ∨ a 1 = false)
      simp only [uSem, List.ofFn_succ, Fin.isValue, List.ofFn_zero, Fin.succ_zero_eq_one]
      cases a 0 <;> cases a 1 <;> decide
  obtain ⟨g, hg_poly, hg_rep, _, hg_K, _, _, _⟩ :=
    lemma_baseIndneq encU encRel uAr uSem arity sem hsubU
  -- Reduce `IndependentSet` to `(RepABD uAr uSem)ᶜ`:
  let r0 : IndependentSetInstance → RepABDInstance Unit := fun x =>
    if x.m = 0 then repNoInstance Unit
    else if x.m = 1 then
      if x.graph.vertices.isEmpty then repYesInstance Unit else repNoInstance Unit
    else
      let V := x.graph.vertices
      let E := x.graph.edges.filter fun e =>
        x.graph.vertices.contains e.1 && x.graph.vertices.contains e.2 && (e.1 != e.2)
      let kb :=
        (V.map fun v => ⟨(), [2 * v, 2 * v + 1]⟩) ++
        (E.map fun e => ⟨(), [2 * e.1, 2 * e.2]⟩)
      ⟨kb, V.map (2 * ·), [], [[]], x.m - 1⟩
  have hr0_poly : ComputableInPolyTime r0 encIndependentSetInstance (encRepABDInstance encU) := by
    have hG := encIndependentSetInstance_graph_polyTime (.id' (encIn := encIndependentSetInstance))
    have hm := encIndependentSetInstance_m_polyTime (.id' (encIn := encIndependentSetInstance))
    have hVs := encGraph_vertices_polyTime hG
    have hEs := encGraph_edges_polyTime hG
    have hE : ComputableInPolyTime
        (fun x : IndependentSetInstance => x.graph.edges.filter fun e =>
          x.graph.vertices.contains e.1 && x.graph.vertices.contains e.2 && (e.1 != e.2))
        encIndependentSetInstance (encList (encPair encNat encNat)) :=
      filterWithInput hEs (bool_and.comp
        ((bool_and.comp ((contains (hVs.comp (fst _ _)) ((fst _ _).comp (snd _ _))).prod
          (contains (hVs.comp (fst _ _)) ((snd _ _).comp (snd _ _))))).prod
        (ComputableInPolyTime.bne ((fst _ _).comp (snd _ _)) ((snd _ _).comp (snd _ _)))))
    have hkb1 : ComputableInPolyTime
        (fun x : IndependentSetInstance => x.graph.vertices.map fun v =>
          (⟨(), [2 * v, 2 * v + 1]⟩ : Constraint Unit ℕ))
        encIndependentSetInstance (encCSP encU encNat) :=
      mapWithInput hVs (encConstraint_mk_polyTime (const ())
        (cons' (binary_mul' (const 2) (snd _ _))
          (cons' (binary_add' (binary_mul' (const 2) (snd _ _)) (const 1)) (const []))))
    have hkb2 : ComputableInPolyTime
        (fun x : IndependentSetInstance =>
          (x.graph.edges.filter fun e =>
            x.graph.vertices.contains e.1 && x.graph.vertices.contains e.2 && (e.1 != e.2)).map
            fun e => (⟨(), [2 * e.1, 2 * e.2]⟩ : Constraint Unit ℕ))
        encIndependentSetInstance (encCSP encU encNat) :=
      mapWithInput hE (encConstraint_mk_polyTime (const ())
        (cons' (binary_mul' (const 2) ((fst _ _).comp (snd _ _)))
          (cons' (binary_mul' (const 2) ((snd _ _).comp (snd _ _))) (const []))))
    have hH : ComputableInPolyTime
        (fun x : IndependentSetInstance => x.graph.vertices.map (2 * ·))
        encIndependentSetInstance (encList encNat) :=
      mapWithInput hVs (binary_mul' (const 2) (snd _ _))
    have hall := (decide_eq' hm (const 0)).ite (const (repNoInstance Unit))
      ((decide_eq' hm (const 1)).ite
        (((listIsEmpty' encNat).comp hVs).ite
          (const (repYesInstance Unit)) (const (repNoInstance Unit)))
        (encRepABDInstance_mk_polyTime encU
          ((listAppend (enc := encConstraint encU encNat)).comp (hkb1.prod hkb2))
          hH (const []) (const [[]]) (binary_sub' hm (const 1))))
    convert hall using 1; funext x; simp only [r0, decide_eq_true_eq, Function.comp_def]
  have hr0_iff : ∀ x, x ∈ IndependentSet ↔ r0 x ∈ (RepABD uAr uSem)ᶜ := by
    intro x
    by_cases hm0 : x.m = 0
    · simp only [r0, hm0, ↓reduceIte, Set.mem_compl_iff, repNoInstance_not_mem_RepABD,
        not_false_eq_true, iff_true, mem_IndependentSet_iff]
      exact ⟨∅, (fun _ h => nomatch h), ⟨by simp, by simp⟩⟩
    · by_cases hm1 : x.m = 1
      · simp only [r0, hm1, Nat.one_ne_zero, ↓reduceIte, Set.mem_compl_iff]
        by_cases hemp : x.graph.vertices.isEmpty
        · simp only [hemp, ↓reduceIte, repYesInstance_mem_RepABD, not_true_eq_false, iff_false,
            mem_IndependentSet_iff]
          rintro ⟨S, hS, _, hcard⟩
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          have := hS v hv; rw [List.isEmpty_iff.mp hemp] at this; exact nomatch this
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte, repNoInstance_not_mem_RepABD,
            not_false_eq_true, iff_true, mem_IndependentSet_iff]
          obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (mt List.isEmpty_iff.mpr hemp)
          exact ⟨{v}, (fun u hu => by simpa [Finset.mem_singleton.mp hu] using hv),
            ⟨by simp, by simp [hm1]⟩⟩
      · have hm2 : 2 ≤ x.m := by omega
        simp only [r0, hm0, hm1, ↓reduceIte, Set.mem_compl_iff]
        set V := x.graph.vertices
        set E := x.graph.edges.filter fun e =>
          x.graph.vertices.contains e.1 && x.graph.vertices.contains e.2 && (e.1 != e.2)
        set I : RepABDInstance Unit :=
          ⟨(V.map fun v => ⟨(), [2 * v, 2 * v + 1]⟩) ++ (E.map fun e => ⟨(), [2 * e.1, 2 * e.2]⟩),
           V.map (2 * ·), [], [[]], x.m - 1⟩
        have hI_WF : I.WellFormed uAr := by
          refine ⟨⟨fun c hc => ?_, fun u hu => ?_, fun _ h => nomatch h⟩,
            show 1 ≤ x.m - 1 by omega, fun E' hE' => ?_⟩
          · rcases List.mem_append.mp hc with h1 | h2
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
          · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
            exact List.mem_flatMap.mpr ⟨⟨(), [2 * v, 2 * v + 1]⟩,
              List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩), by simp⟩
          · simp only [I, List.mem_singleton] at hE'; subst hE'; exact fun _ h => nomatch h
        have hexpl_iff : ∀ F : Finset ℕ, IsExplanation uSem I.toAbduction F ↔
            F ⊆ (V.map (2 * ·)).toFinset ∧
            ∀ u v, (u, v) ∈ E → ¬(2 * u ∈ F ∧ 2 * v ∈ F) := by
          intro F
          constructor
          · rintro ⟨hsub, ⟨σ, hσkb, hσF⟩, _⟩
            refine ⟨hsub, fun u v huv ⟨hu, hv⟩ => ?_⟩
            have hc := (List.all_eq_true.mp hσkb) ⟨(), [2 * u, 2 * v]⟩
              (List.mem_append_right _ (List.mem_map.mpr ⟨(u, v), huv, rfl⟩))
            simp [Constraint.eval, uSem, hσF _ hu, hσF _ hv] at hc
          · rintro ⟨hsub, hno⟩
            refine ⟨hsub, ⟨fun u => decide (u ∈ F), ?_, fun u hu => by simp [hu]⟩,
              fun _ _ _ _ hm => nomatch hm⟩
            simp only [RepABDInstance.toAbduction_kb, I, CSP.eval, List.all_append,
              Bool.and_eq_true]
            refine ⟨List.all_eq_true.mpr fun c hc => ?_, List.all_eq_true.mpr fun c hc => ?_⟩
            · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
              have hodd : 2 * v + 1 ∉ F := fun h => by
                have := hsub h; rw [List.mem_toFinset] at this
                obtain ⟨w, _, he⟩ := List.mem_map.mp this; omega
              simp [Constraint.eval, uSem, hodd]
            · obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp hc
              simp only [Constraint.eval, List.map_cons, List.map_nil, uSem, Bool.or_eq_true,
                Bool.not_eq_true', decide_eq_false_iff_not]
              by_cases hu : 2 * u ∈ F
              · exact Or.inr fun hv => hno u v huv ⟨hu, hv⟩
              · exact Or.inl hu
        have hnil_expl : IsExplanation uSem I.toAbduction ∅ :=
          (hexpl_iff ∅).mpr ⟨Finset.empty_subset _, fun _ _ _ ⟨h, _⟩ => nomatch h⟩
        have hS_ok : ∀ E' ∈ I.S, IsExplanation uSem I.toAbduction E'.toFinset := by
          intro E' hE'; simp only [I, List.mem_singleton] at hE'; subst hE'; exact hnil_expl
        simp only [mem_RepABD_iff, hI_WF, true_and, mem_IndependentSet_iff]
        constructor
        · rintro ⟨S, hS, hind, hcard⟩ hrep
          have hE_ok : IsExplanation uSem I.toAbduction (S.image (2 * ·)) :=
            (hexpl_iff _).mpr ⟨fun u hu => by
              obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
              exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hS v hv, rfl⟩),
              fun u v huv ⟨hu, hv⟩ => by
                obtain ⟨u', hu', heu⟩ := Finset.mem_image.mp hu
                obtain ⟨v', hv', hev⟩ := Finset.mem_image.mp hv
                have hu_eq : u' = u := by omega
                have hv_eq : v' = v := by omega
                subst hu_eq hv_eq
                have hf := (List.mem_filter.mp huv).2
                simp only [Bool.and_eq_true, List.contains_eq_mem, bne_iff_ne] at hf
                exact hind hu' hv' hf.2 (Graph.toSimpleGraph_adj.mpr ⟨hf.2,
                  Or.inl (List.mem_filter.mp huv).1⟩)⟩
          obtain ⟨E', hE', hle⟩ := hrep.2 (S.image (2 * ·)) hE_ok
          simp only [I, List.mem_singleton] at hE'; subst hE'
          rw [symmDiffCard_eq, List.toFinset_nil, ← Finset.bot_eq_empty, symmDiff_bot,
            Finset.card_image_of_injective _ (fun a b h => by omega), hcard] at hle
          change x.m ≤ x.m - 1 at hle
          omega
        · intro hnot
          have hnot_cov : ¬∀ F : Finset ℕ, IsExplanation uSem I.toAbduction F →
              ∃ E' ∈ I.S, symmDiffCard F E'.toFinset ≤ I.k := fun h => hnot ⟨hS_ok, h⟩
          push Not at hnot_cov
          obtain ⟨F, hF, hgt⟩ := hnot_cov
          have hgt := hgt [] (by simp [I])
          rw [symmDiffCard_eq, List.toFinset_nil, ← Finset.bot_eq_empty, symmDiff_bot] at hgt
          have hFcard : x.m - 1 < F.card := hgt
          have hFsub := ((hexpl_iff F).mp hF).1
          have hFno := ((hexpl_iff F).mp hF).2
          have hcard_ge : x.m ≤ (F.image (· / 2)).card := by
            have hinj : Set.InjOn (· / 2) (F : Set ℕ) := by
              intro a ha b hb hdiv
              obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hFsub ha))
              obtain ⟨v, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hFsub hb))
              dsimp only at hdiv; omega
            rw [Finset.card_image_of_injOn hinj]; omega
          obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard_ge
          refine ⟨S, fun v hv => ?_, ⟨fun u hu v hv huv hadj => ?_, hScard⟩⟩
          · obtain ⟨a, haF, rfl⟩ := Finset.mem_image.mp (hSsub hv)
            obtain ⟨w, hwV, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hFsub haF))
            simpa [show (2 * w) / 2 = w by omega] using hwV
          · obtain ⟨a, haF, rfl⟩ := Finset.mem_image.mp (hSsub hu)
            obtain ⟨b, hbF, rfl⟩ := Finset.mem_image.mp (hSsub hv)
            obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hFsub haF))
            obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hFsub hbF))
            simp only [show (2 * u₀) / 2 = u₀ by omega, show (2 * v₀) / 2 = v₀ by omega] at huv hadj
            rcases (Graph.toSimpleGraph_adj.mp hadj).2 with he | he
            · exact hFno u₀ v₀ (List.mem_filter.mpr ⟨he, by
                simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne]
                exact ⟨⟨hu₀, hv₀⟩, huv⟩⟩) ⟨haF, hbF⟩
            · exact hFno v₀ u₀ (List.mem_filter.mpr ⟨he, by
                simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne]
                exact ⟨⟨hv₀, hu₀⟩, huv.symm⟩⟩) ⟨hbF, haF⟩
  have hr0_K : ∀ x, paramK (r0 x) ≤ x.m + 1 := fun x => by
    rw [paramK_eq]; unfold r0; split_ifs <;> simp [repYesInstance_k, repNoInstance_k]; omega
  exact IndependentSet_wHard.trans (fptReducible_of_polyTime (hg_poly.comp hr0_poly)
    (fun x => (hr0_iff x).trans (not_congr (hg_rep (r0 x))))
    (g := fun m => m + 2) (fun x => (hg_K (r0 x)).trans (Nat.add_le_add_right (hr0_K x) 1)))

/-! ### Lemma 5.2 (`p-RepABD(Γ, k)` is `coW[1]`-hard for `IM ⊆ ⟨Γ⟩`) -/

/-- **Lemma 5.2** of `arXiv:2607.21183`: `p-RepABD(Γ, k)` is `coW[1]`-hard whenever
`IM ⊆ ⟨Γ⟩`. -/
theorem lemma_pRepABD_k_coW1_IM {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hco : coClone_IM ⊆ clos (langOf arity sem)) :
    coWHard 1 (encRepABDInstance encRel) paramK (RepABD arity sem) := by
  classical
  rw [coWHard_iff_wHard_compl]
  have himp : impRel ∈ closNeq (langOf arity sem) :=
    (lemma_can_define (hco (subset_clos _ rfl))).1 impRel_prime
  let uAr : Unit → ℕ := fun _ => 2
  let uSem : Unit → List Bool → Bool := fun _ bs => match bs with | [x, y] => !x || y | _ => false
  let encU : Unit ↪ List Bool :=
    Function.Embedding.trans ⟨fun _ => false, fun _ _ _ => rfl⟩ encBool
  have hsubU : langOf uAr uSem ⊆ closNeq (langOf arity sem) := by
    rintro _ ⟨⟨⟩, rfl⟩
    convert himp using 1; ext; · rfl
    · refine heq_of_eq (Set.ext fun a => ?_)
      change (uSem () (List.ofFn a) = true) ↔ (a 0 = true → a 1 = true)
      simp only [uSem, List.ofFn_succ, Fin.isValue, List.ofFn_zero, Fin.succ_zero_eq_one]
      cases a 0 <;> cases a 1 <;> decide
  obtain ⟨g, hg_poly, hg_rep, _, hg_K, _, _, _⟩ :=
    lemma_baseIndneq encU encRel uAr uSem arity sem hsubU
  -- Reduce `IndependentSet` to `(RepABD uAr uSem)ᶜ` via vertex-cover dual `S = [H]`:
  let r0 : IndependentSetInstance → RepABDInstance Unit := fun x =>
    if x.m = 0 then repNoInstance Unit
    else if x.m = 1 then
      if x.graph.vertices.isEmpty then repYesInstance Unit else repNoInstance Unit
    else
      let V := x.graph.vertices
      let E := x.graph.edges.filter fun e =>
        x.graph.vertices.contains e.1 && x.graph.vertices.contains e.2 && (e.1 != e.2)
      let kb :=
        (V.map fun v => ⟨(), [2 * v, 2 * v]⟩) ++
        (E.zipIdx.flatMap fun (e, j) => [⟨(), [2 * e.1, 2 * j + 1]⟩, ⟨(), [2 * e.2, 2 * j + 1]⟩])
      let H := V.map (2 * ·)
      let M := (List.range E.length).map fun j => 2 * j + 1
      ⟨kb, H, M, [H], x.m - 1⟩
  have hr0_poly : ComputableInPolyTime r0 encIndependentSetInstance (encRepABDInstance encU) := by
    have hG := encIndependentSetInstance_graph_polyTime (.id' (encIn := encIndependentSetInstance))
    have hm := encIndependentSetInstance_m_polyTime (.id' (encIn := encIndependentSetInstance))
    have hVs := encGraph_vertices_polyTime hG
    have hEs := encGraph_edges_polyTime hG
    have hE : ComputableInPolyTime
        (fun x : IndependentSetInstance => x.graph.edges.filter fun e =>
          x.graph.vertices.contains e.1 && x.graph.vertices.contains e.2 && (e.1 != e.2))
        encIndependentSetInstance (encList (encPair encNat encNat)) :=
      filterWithInput hEs (bool_and.comp
        ((bool_and.comp ((contains (hVs.comp (fst _ _)) ((fst _ _).comp (snd _ _))).prod
          (contains (hVs.comp (fst _ _)) ((snd _ _).comp (snd _ _))))).prod
        (ComputableInPolyTime.bne ((fst _ _).comp (snd _ _)) ((snd _ _).comp (snd _ _)))))
    have hkb1 : ComputableInPolyTime
        (fun x : IndependentSetInstance => x.graph.vertices.map fun v =>
          (⟨(), [2 * v, 2 * v]⟩ : Constraint Unit ℕ))
        encIndependentSetInstance (encCSP encU encNat) :=
      mapWithInput hVs (encConstraint_mk_polyTime (const ())
        (cons' (binary_mul' (const 2) (snd _ _))
          (cons' (binary_mul' (const 2) (snd _ _)) (const []))))
    have hkb2 : ComputableInPolyTime
        (fun x : IndependentSetInstance =>
          ((x.graph.edges.filter fun e =>
            x.graph.vertices.contains e.1 && x.graph.vertices.contains e.2 &&
              (e.1 != e.2)).zipIdx).flatMap
            fun (e, j) =>
              [(⟨(), [2 * e.1, 2 * j + 1]⟩ : Constraint Unit ℕ), ⟨(), [2 * e.2, 2 * j + 1]⟩])
        encIndependentSetInstance (encCSP encU encNat) := by
      refine flatMapWithInput ((ComputableInPolyTime.zipIdx _).comp hE) ?_
      let encE := encPair (encPair encNat encNat) encUnary
      have he1 := binary_mul' (const 2) ((fst encNat encNat).comp
        ((fst (encPair encNat encNat) encUnary).comp (snd encIndependentSetInstance encE)))
      have he2 := binary_mul' (const 2) ((snd encNat encNat).comp
        ((fst (encPair encNat encNat) encUnary).comp (snd encIndependentSetInstance encE)))
      have hj := binary_add' (binary_mul' (const 2)
        (unary_to_binary.comp ((snd (encPair encNat encNat) encUnary).comp
          (snd encIndependentSetInstance encE)))) (const 1)
      have hc1 := encConstraint_mk_polyTime (const (encOut := encU) ())
        (cons' he1 (cons' hj (const [])))
      have hc2 := encConstraint_mk_polyTime (const (encOut := encU) ())
        (cons' he2 (cons' hj (const [])))
      exact cons' hc1 (cons' hc2 (const []))
    have hH : ComputableInPolyTime
        (fun x : IndependentSetInstance => x.graph.vertices.map (2 * ·))
        encIndependentSetInstance (encList encNat) :=
      mapWithInput hVs (binary_mul' (const 2) (snd _ _))
    have hM : ComputableInPolyTime
        (fun x : IndependentSetInstance =>
          (List.range (x.graph.edges.filter fun e =>
            x.graph.vertices.contains e.1 && x.graph.vertices.contains e.2 &&
              (e.1 != e.2)).length).map
            fun j => 2 * j + 1)
        encIndependentSetInstance (encList encNat) :=
      mapWithInput (range.comp ((length_list (encPair encNat encNat)).comp hE))
        (binary_add' (binary_mul' (const 2) (unary_to_binary.comp (snd _ _))) (const 1))
    have hS : ComputableInPolyTime
        (fun x : IndependentSetInstance => [x.graph.vertices.map (2 * ·)])
        encIndependentSetInstance (encList (encList encNat)) :=
      cons' hH (const [])
    have hall := (decide_eq' hm (const 0)).ite (const (repNoInstance Unit))
      ((decide_eq' hm (const 1)).ite
        (((listIsEmpty' encNat).comp hVs).ite
          (const (repYesInstance Unit)) (const (repNoInstance Unit)))
        (encRepABDInstance_mk_polyTime encU
          ((listAppend (enc := encConstraint encU encNat)).comp (hkb1.prod hkb2))
          hH hM hS (binary_sub' hm (const 1))))
    convert hall using 1; funext x; simp only [r0, decide_eq_true_eq, Function.comp_def]
  have hr0_iff : ∀ x, x ∈ IndependentSet ↔ r0 x ∈ (RepABD uAr uSem)ᶜ := by
    intro x
    by_cases hm0 : x.m = 0
    · simp only [r0, hm0, ↓reduceIte, Set.mem_compl_iff, repNoInstance_not_mem_RepABD,
        not_false_eq_true, iff_true, mem_IndependentSet_iff]
      exact ⟨∅, (fun _ h => nomatch h), ⟨by simp, by simp⟩⟩
    · by_cases hm1 : x.m = 1
      · simp only [r0, hm1, Nat.one_ne_zero, ↓reduceIte, Set.mem_compl_iff]
        by_cases hemp : x.graph.vertices.isEmpty
        · simp only [hemp, ↓reduceIte, repYesInstance_mem_RepABD, not_true_eq_false, iff_false,
            mem_IndependentSet_iff]
          rintro ⟨S, hS, _, hcard⟩
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          have := hS v hv; rw [List.isEmpty_iff.mp hemp] at this; exact nomatch this
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte, repNoInstance_not_mem_RepABD,
            not_false_eq_true, iff_true, mem_IndependentSet_iff]
          obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (mt List.isEmpty_iff.mpr hemp)
          exact ⟨{v}, (fun u hu => by simpa [Finset.mem_singleton.mp hu] using hv),
            ⟨by simp, by simp [hm1]⟩⟩
      · have hm2 : 2 ≤ x.m := by omega
        simp only [r0, hm0, hm1, ↓reduceIte, Set.mem_compl_iff]
        set V := x.graph.vertices
        set E := x.graph.edges.filter fun e =>
          x.graph.vertices.contains e.1 && x.graph.vertices.contains e.2 && (e.1 != e.2)
        set H := V.map (2 * ·)
        set M := (List.range E.length).map fun j => 2 * j + 1
        set I : RepABDInstance Unit :=
          ⟨(V.map fun v => ⟨(), [2 * v, 2 * v]⟩) ++
            (E.zipIdx.flatMap fun (e, j) => [⟨(), [2 * e.1, 2 * j + 1]⟩, ⟨(), [2 * e.2, 2 * j +
              1]⟩]),
           H, M, [H], x.m - 1⟩
        have hI_WF : I.WellFormed uAr := by
          refine ⟨⟨fun c hc => ?_, fun u hu => ?_, fun u hu => ?_⟩,
            show 1 ≤ x.m - 1 by omega, fun E' hE' => ?_⟩
          · rcases List.mem_append.mp hc with h1 | h2
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
            · obtain ⟨⟨_, _⟩, _, hmem⟩ := List.mem_flatMap.mp h2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl <;> rfl
          · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
            exact List.mem_flatMap.mpr ⟨⟨(), [2 * v, 2 * v]⟩,
              List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩), by simp⟩
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
            have hjlt := List.mem_range.mp hj
            refine List.mem_flatMap.mpr ⟨⟨(), [2 * E[j].1, 2 * j + 1]⟩,
              List.mem_append_right _ (List.mem_flatMap.mpr ⟨(E[j], j),
                List.mem_zipIdx_iff_getElem?.mpr (by simp [hjlt]), by simp⟩), by simp⟩
          · simp only [I, List.mem_singleton] at hE'; subst hE'; exact fun _ h => h
        have hexpl_iff : ∀ C : Finset ℕ, IsExplanation uSem I.toAbduction C ↔
            C ⊆ H.toFinset ∧ ∀ (j : ℕ) (hj : j < E.length), 2 * E[j].1 ∈ C ∨ 2 * E[j].2 ∈ C := by
          intro C
          constructor
          · rintro ⟨hsub, _, hent⟩
            refine ⟨hsub, fun j hj => ?_⟩
            by_contra hnone
            push Not at hnone
            let τ : ℕ → Bool := fun u => decide (u ≠ 2 * E[j].1 ∧ u ≠ 2 * E[j].2 ∧ u ≠ 2 * j + 1)
            have hτkb : I.kb.eval uSem τ = true := by
              rw [CSP.eval, List.all_append, Bool.and_eq_true]
              refine ⟨List.all_eq_true.mpr fun c hc => ?_, List.all_eq_true.mpr fun c hc => ?_⟩
              · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
                simp only [Constraint.eval, List.map_cons, List.map_nil, uSem]
                cases τ (2 * v) <;> rfl
              · obtain ⟨⟨e, k⟩, hk, hmem⟩ := List.mem_flatMap.mp hc
                have hget := List.mem_zipIdx_iff_getElem?.mp hk
                have hklt : k < E.length := by
                  rcases lt_or_ge k E.length with h | h; · exact h
                  · simp [List.getElem?_eq_none h] at hget
                have hek : e = E[k] :=
                  (by simpa using (List.getElem?_eq_getElem hklt).symm.trans hget : E[k] = e).symm
                subst hek
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with rfl | rfl
                · simp only [Constraint.eval, List.map_cons, List.map_nil, uSem, Bool.or_eq_true,
                    Bool.not_eq_true', τ, decide_eq_false_iff_not, decide_eq_true_eq]
                  by_cases hkj : k = j
                  · left; subst hkj; exact fun h => h.1 rfl
                  · right; exact ⟨by omega, by omega, by omega⟩
                · simp only [Constraint.eval, List.map_cons, List.map_nil, uSem, Bool.or_eq_true,
                    Bool.not_eq_true', τ, decide_eq_false_iff_not, decide_eq_true_eq]
                  by_cases hkj : k = j
                  · left; subst hkj; exact fun h => h.2.1 rfl
                  · right; exact ⟨by omega, by omega, by omega⟩
            have hτC : ∀ u ∈ C, τ u = true := fun u hu => by
              obtain ⟨v, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hsub hu))
              simp only [τ, decide_eq_true_eq]
              exact ⟨fun he => hnone.1 (he ▸ hu), fun he => hnone.2 (he ▸ hu), by omega⟩
            have := hent τ hτkb hτC (2 * j + 1) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
            simp [τ] at this
          · rintro ⟨hsub, hcov⟩
            refine ⟨hsub, ⟨fun _ => true, by
              simp only [RepABDInstance.toAbduction_kb, I, CSP.eval, List.all_append,
              Bool.and_eq_true]
              refine ⟨List.all_eq_true.mpr fun c hc => ?_, List.all_eq_true.mpr fun c hc => ?_⟩
              · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc; rfl
              · obtain ⟨⟨_, _⟩, _, hmem⟩ := List.mem_flatMap.mp hc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with rfl | rfl <;> rfl, fun _ _ => rfl⟩,
              fun τ hτkb hτC m hm => ?_⟩
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
            have hjlt := List.mem_range.mp hj
            rcases hcov j hjlt with h1 | h2
            · have hc1 := (List.all_eq_true.mp hτkb) ⟨(), [2 * E[j].1, 2 * j + 1]⟩
                (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(E[j], j),
                  List.mem_zipIdx_iff_getElem?.mpr (by simp [hjlt]), by simp⟩))
              simpa [Constraint.eval, uSem, hτC _ h1] using hc1
            · have hc2 := (List.all_eq_true.mp hτkb) ⟨(), [2 * E[j].2, 2 * j + 1]⟩
                (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(E[j], j),
                  List.mem_zipIdx_iff_getElem?.mpr (by simp [hjlt]), by simp⟩))
              simpa [Constraint.eval, uSem, hτC _ h2] using hc2
        have hH_expl : IsExplanation uSem I.toAbduction H.toFinset :=
          (hexpl_iff H.toFinset).mpr ⟨Finset.Subset.refl _, fun j hj => by
            have hf := (List.mem_filter.mp (List.getElem_mem hj)).2
            simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hf
            exact Or.inl (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hf.1.1, rfl⟩))⟩
        have hS_ok : ∀ E' ∈ I.S, IsExplanation uSem I.toAbduction E'.toFinset := by
          intro E' hE'; simp only [I, List.mem_singleton] at hE'; subst hE'; exact hH_expl
        simp only [mem_RepABD_iff, hI_WF, true_and, mem_IndependentSet_iff]
        constructor
        · rintro ⟨S, hS, hind, hcard⟩ hrep
          let C : Finset ℕ := H.toFinset \ S.image (2 * ·)
          have hC_ok : IsExplanation uSem I.toAbduction C :=
            (hexpl_iff C).mpr ⟨Finset.sdiff_subset, fun j hj => by
              by_contra hnone; push Not at hnone
              have hf := (List.mem_filter.mp (List.getElem_mem hj)).2
              simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
                bne_iff_ne] at hf
              have h1H : 2 * E[j].1 ∈ H.toFinset :=
                List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hf.1.1, rfl⟩)
              have h2H : 2 * E[j].2 ∈ H.toFinset :=
                List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hf.1.2, rfl⟩)
              have h1S : 2 * E[j].1 ∈ S.image (2 * ·) := by
                by_contra hn; exact hnone.1 (Finset.mem_sdiff.mpr ⟨h1H, hn⟩)
              have h2S : 2 * E[j].2 ∈ S.image (2 * ·) := by
                by_contra hn; exact hnone.2 (Finset.mem_sdiff.mpr ⟨h2H, hn⟩)
              obtain ⟨u, hu, heu⟩ := Finset.mem_image.mp h1S
              obtain ⟨v, hv, hev⟩ := Finset.mem_image.mp h2S
              have hu_eq : u = E[j].1 := by omega
              have hv_eq : v = E[j].2 := by omega
              subst hu_eq hv_eq
              exact hind hu hv hf.2 (Graph.toSimpleGraph_adj.mpr ⟨hf.2,
                Or.inl (List.mem_filter.mp (List.getElem_mem hj)).1⟩)⟩
          obtain ⟨E', hE', hle⟩ := hrep.2 C hC_ok
          simp only [I, List.mem_singleton] at hE'; subst hE'
          have hSsubH : S.image (2 * ·) ⊆ H.toFinset := fun u hu => by
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
            exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hS v hv, rfl⟩)
          have hsymm : symmDiff C H.toFinset = S.image (2 * ·) := by
            ext u; simp only [C, Finset.mem_symmDiff, Finset.mem_sdiff]
            constructor
            · rintro (⟨⟨huH, _⟩, hno⟩ | ⟨huH, hno⟩)
              · exact (hno huH).elim
              · by_contra hn; exact hno ⟨huH, hn⟩
            · intro huS; exact Or.inr ⟨hSsubH huS, fun h => h.2 huS⟩
          rw [symmDiffCard_eq, hsymm, Finset.card_image_of_injective _ (fun a b h => by omega),
            hcard] at hle
          change x.m ≤ x.m - 1 at hle
          omega
        · intro hnot
          have hnot_cov : ¬∀ C : Finset ℕ, IsExplanation uSem I.toAbduction C →
              ∃ E' ∈ I.S, symmDiffCard C E'.toFinset ≤ I.k := fun h => hnot ⟨hS_ok, h⟩
          push Not at hnot_cov
          obtain ⟨C, hC, hgt⟩ := hnot_cov
          have hgt := hgt H (by simp [I])
          have hCsub := ((hexpl_iff C).mp hC).1
          have hCcov := ((hexpl_iff C).mp hC).2
          have hsymm : symmDiff C H.toFinset = H.toFinset \ C := by
            ext u; simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
            exact ⟨fun h => h.elim (fun h1 => (h1.2 (hCsub h1.1)).elim) id, Or.inr⟩
          have hCcard : x.m - 1 < (H.toFinset \ C).card := by
            simpa [symmDiffCard_eq, hsymm] using hgt
          have hcard_ge : x.m ≤ ((H.toFinset \ C).image (· / 2)).card := by
            have hinj : Set.InjOn (· / 2) ((H.toFinset \ C : Finset ℕ) : Set ℕ) := by
              intro a ha b hb hdiv
              obtain ⟨u, _, rfl⟩ :=
                List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp ha).1)
              obtain ⟨v, _, rfl⟩ :=
                List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hb).1)
              dsimp only at hdiv; omega
            rw [Finset.card_image_of_injOn hinj]; omega
          obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard_ge
          refine ⟨S, fun v hv => ?_, ⟨fun u hu v hv huv hadj => ?_, hScard⟩⟩
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hSsub hv)
            obtain ⟨w, hwV, rfl⟩ :=
              List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp ha).1)
            simpa [show (2 * w) / 2 = w by omega] using hwV
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hSsub hu)
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (hSsub hv)
            obtain ⟨u₀, hu₀, rfl⟩ :=
              List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp ha).1)
            obtain ⟨v₀, hv₀, rfl⟩ :=
              List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hb).1)
            simp only [show (2 * u₀) / 2 = u₀ by omega, show (2 * v₀) / 2 = v₀ by omega] at huv hadj
            have hnot1 : 2 * u₀ ∉ C := (Finset.mem_sdiff.mp ha).2
            have hnot2 : 2 * v₀ ∉ C := (Finset.mem_sdiff.mp hb).2
            have hmemE : (u₀, v₀) ∈ E ∨ (v₀, u₀) ∈ E := by
              rcases (Graph.toSimpleGraph_adj.mp hadj).2 with he | he
              · exact Or.inl (List.mem_filter.mpr ⟨he, by
                  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne]
                  exact ⟨⟨hu₀, hv₀⟩, huv⟩⟩)
              · exact Or.inr (List.mem_filter.mpr ⟨he, by
                  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne]
                  exact ⟨⟨hv₀, hu₀⟩, huv.symm⟩⟩)
            rcases hmemE with he | he
            · obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
              rcases hCcov j hj with h1 | h2
              · rw [hje] at h1; exact hnot1 h1
              · rw [hje] at h2; exact hnot2 h2
            · obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
              rcases hCcov j hj with h1 | h2
              · rw [hje] at h1; exact hnot2 h1
              · rw [hje] at h2; exact hnot1 h2
  have hr0_K : ∀ x, paramK (r0 x) ≤ x.m + 1 := fun x => by
    rw [paramK_eq]; unfold r0; split_ifs <;> simp [repYesInstance_k, repNoInstance_k]; omega
  exact IndependentSet_wHard.trans (fptReducible_of_polyTime (hg_poly.comp hr0_poly)
    (fun x => (hr0_iff x).trans (not_congr (hg_rep (r0 x))))
    (g := fun m => m + 2) (fun x => (hg_K (r0 x)).trans (Nat.add_le_add_right (hr0_K x) 1)))


end Papers.arxiv_2607_21183
