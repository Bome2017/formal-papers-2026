module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Liell-Cock, Sam Staton, "Imprecise
   Probabilistic Programming, Precisely: Credal Sets via Graded Monads, BDDs, and
   Semiring-Parametric Inference (Functional Pearl)", arXiv:2607.20801 (v1),
   https://arxiv.org/abs/2607.20801v1, DOI: https://doi.org/10.1145/3828698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20801.CompileSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Real Inference and Hypercube-Vertex Extremality on Compiled BDDs

Formalizes exact weighted model counting inference on compiled BDDs (`§4.2`, `§5`, `§5.1`) and
multilinear hypercube-vertex extremality (`§5`, `§5.2`):

1. **Precise real probabilities (`§5.1`)**: `preciseProb` / `preciseMarginal` for ungraded
   `Imp [] α` programs, together with `compile_probWeights_mem_Icc`, `totalWorldsWeight`,
   `condProbOfCompiled`, and equivalence between compiled-BDD `intervalProbabilityWMC` and
   denotational `intervalProbability` (`§4.2`, `§5`).
2. **Hypercube-vertex extremality (`§5`, `§5.1`, `§5.2`)**: `continuousRealWeights` over the
   hypercube `[0, 1]^|g|` of Knightian coin biases, full `[0, 1]^n` extremality
   (`exists_boolWeights_le_wmc`, `exists_wmc_le_boolWeights`), single-variable affine decomposition
   (`wmc_continuousRealWeights_affine`), and Knightian-only hypercube extremality holding
   probabilistic flip weights fixed (`exists_knightValuation_le_wmc`,
   `exists_wmc_le_knightValuation`, `exists_knightValuation_le_compiledScore`,
   `exists_compiledScore_le_knightValuation`).

## Main declarations

- `Papers.arxiv_2607_20801.preciseProb`, `Papers.arxiv_2607_20801.preciseMarginal`: single-pass
  marginal inference for ungraded `Imp [] α` programs.
- `Papers.arxiv_2607_20801.totalWorldsWeight`, `Papers.arxiv_2607_20801.condProbOfCompiled`,
  `Papers.arxiv_2607_20801.intervalProbabilityWMC`: compiled-BDD inference with per-valuation
  renormalization (`§4.2`, `§5`).
- `Papers.arxiv_2607_20801.continuousRealWeights`,
  `Papers.arxiv_2607_20801.exists_boolWeights_le_wmc`,
  `Papers.arxiv_2607_20801.exists_wmc_le_boolWeights`,
  `Papers.arxiv_2607_20801.exists_knightValuation_le_wmc`,
  `Papers.arxiv_2607_20801.exists_wmc_le_knightValuation`: hypercube-vertex extremality of `wmc`.

## Source correspondence

- `pearl.tex` §4.2 (`\label{sec:wmc}`, per-valuation normalization), §5 (`\label{sec:inference}`,
  `intervalProbability`), §5.1 (`preciseMarginal`), and §5.2 (`\label{sec:ad}`, multilinearity and
  extremality on `[0, 1]`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_20801

/-! ### Precise Real Inference and Compiled WMC Renormalization (§4.2, §5, §5.1) -/

/-- Exact marginal probability of outcome `a` for an ungraded program `m : Imp [] α` computed by a
single weighted model counting pass over `compile m` (`§5.1`). -/
def preciseProb {α : Type} [DecidableEq α] (m : Imp [] α) (a : α) : ℝ :=
  let (worlds, st) := compile m
  worldsWeight st worlds (fun _ ↦ false) a

theorem preciseProb_def {α : Type} [DecidableEq α] (m : Imp [] α) (a : α) :
    preciseProb m a =
      let (worlds, st) := compile m
      worldsWeight st worlds (fun _ ↦ false) a := by rfl

/-- Exact marginal distribution table for an ungraded program `m : Imp [] α` (`preciseMarginal` in
`§5.1`). -/
def preciseMarginal {α : Type} [DecidableEq α] (m : Imp [] α) : List (α × ℝ) :=
  let (worlds, st) := compile m
  ((worlds.map Prod.fst).eraseDups).map fun a ↦
    (a, worldsWeight st worlds (fun _ ↦ false) a)

theorem preciseMarginal_def {α : Type} [DecidableEq α] (m : Imp [] α) :
    preciseMarginal m =
      let (worlds, st) := compile m
      ((worlds.map Prod.fst).eraseDups).map fun a ↦
        (a, worldsWeight st worlds (fun _ ↦ false) a) := by rfl

/-- `preciseProb` agrees with the denotational unnormalized mass `massOfImp` (`§5.1`). -/
theorem preciseProb_eq_massOfImp {α : Type} [DecidableEq α] (m : Imp [] α) (a : α) :
    preciseProb m a = massOfImp m (fun _ ↦ false) a := by
  rw [preciseProb_def]
  exact compile_sound m (fun _ ↦ false) a

/-- Every entry `(a, p)` emitted by `preciseMarginal m` carries `p = massOfImp m _ a`. -/
theorem preciseMarginal_snd_eq_massOfImp {α : Type} [DecidableEq α] (m : Imp [] α)
    {a : α} {p : ℝ} (hp : (a, p) ∈ preciseMarginal m) :
    p = massOfImp m (fun _ ↦ false) a := by
  rw [preciseMarginal_def] at hp
  rcases List.mem_map.mp hp with ⟨a', _, heq⟩
  cases heq
  exact compile_sound m (fun _ ↦ false) a

private lemma foldl_innerStep_probWeights {γ : Type} (g1 : BDD) (ws : List (World γ))
    (acc0 : List (World γ)) (st0 : CompileState)
    (h0 : ∀ q ∈ st0.probWeights, 0 ≤ q.2 ∧ q.2 ≤ 1) :
    ∀ q ∈ (ws.foldl (fun (acc2, stInner) (b, g2) ↦
        let (gAnd, mgr') := andBDD stInner.mgr stInner.nextVar g1 g2
        (acc2 ++ [(b, gAnd)], ⟨mgr', stInner.nextVar, stInner.probWeights, stInner.knightVars⟩))
      (acc0, st0)).2.probWeights, 0 ≤ q.2 ∧ q.2 ≤ 1 := by
  induction ws generalizing acc0 st0 with
  | nil => exact h0
  | cons w ws ih =>
    simp only [List.foldl_cons]
    exact ih _ _ h0

private lemma foldl_outerStep_probWeights {α β : Type}
    (step : CompileState → α → List (World β) × CompileState)
    (hstep : ∀ a st0, (∀ q ∈ st0.probWeights, 0 ≤ q.2 ∧ q.2 ≤ 1) →
      ∀ q ∈ (step st0 a).2.probWeights, 0 ≤ q.2 ∧ q.2 ≤ 1)
    (ws : List (World α)) (acc0 : List (World β)) (st0 : CompileState)
    (h0 : ∀ q ∈ st0.probWeights, 0 ≤ q.2 ∧ q.2 ≤ 1) :
    ∀ q ∈ (ws.foldl (fun (acc, stCur) (a, g1) ↦
        let (fWorlds, st2) := step stCur a
        let (mapped, st3) := fWorlds.foldl (fun (acc2, stInner) (b, g2) ↦
          let (gAnd, mgr') := andBDD stInner.mgr stInner.nextVar g1 g2
          (acc2 ++ [(b, gAnd)], ⟨mgr', stInner.nextVar, stInner.probWeights, stInner.knightVars⟩))
          ([], st2)
        (acc ++ mapped, st3))
      (acc0, st0)).2.probWeights, 0 ≤ q.2 ∧ q.2 ≤ 1 := by
  induction ws generalizing acc0 st0 with
  | nil => exact h0
  | cons w ws ih =>
    simp only [List.foldl_cons]
    exact ih _ _ (foldl_innerStep_probWeights w.2 _ [] _ (hstep w.1 st0 h0))

/-- Every probabilistic variable weight recorded by `compileImp` lies in `[0, 1]`. -/
theorem compileImp_probWeights_mem_Icc :
    ∀ {α : Type} {g : List KnightName} (m : Imp g α) (tagPrefix : Option KnightName)
      {st : CompileState},
      (∀ p ∈ st.probWeights, 0 ≤ p.2 ∧ p.2 ≤ 1) →
      ∀ p ∈ (compileImp tagPrefix st m).2.probWeights, 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  intro α g m
  induction m with
  | impReturn _ =>
    intro tagPrefix st hst p hp
    rw [compileImp_impReturn] at hp
    exact hst p hp
  | impObserve _ =>
    intro tagPrefix st hst p hp
    rw [compileImp_impObserve] at hp
    exact hst p hp
  | impFlip bias =>
    intro tagPrefix st hst p hp
    simp only [compileImp_impFlip, flipVar_probWeights, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨clamp01_nonneg bias, clamp01_le_one bias⟩
    · exact hst p hp
  | impKnight n =>
    intro tagPrefix st hst p hp
    rw [compileImp_impKnight] at hp
    dsimp only at hp
    rw [knightVar_def] at hp
    cases hfind : st.knightVars.find? fun q ↦ decide (q.1 = _) with
    | some _ =>
      rw [hfind] at hp
      exact hst p hp
    | none =>
      rw [hfind] at hp
      exact hst p hp
  | impTag t m ihm =>
    intro tagPrefix st hst p hp
    rw [compileImp_impTag] at hp
    exact ihm _ hst p hp
  | impBind _ m f ihm ihf =>
    intro tagPrefix st hst p hp
    rw [compileImp_impBind] at hp
    have hst1 : ∀ q ∈ (compileImp tagPrefix st m).2.probWeights, 0 ≤ q.2 ∧ q.2 ≤ 1 :=
      ihm tagPrefix hst
    exact foldl_outerStep_probWeights (fun s a ↦ compileImp tagPrefix s (f a))
      (fun a s hs ↦ ihf a tagPrefix hs) _ [] _ hst1 p hp

/-- Every probabilistic bias in `(compile m).2.probWeights` lies in `[0, 1]`. -/
theorem compile_probWeights_mem_Icc {α : Type} {g : List KnightName} (m : Imp g α) :
    ∀ p ∈ (compile m).2.probWeights, 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rw [compile_def]
  exact compileImp_probWeights_mem_Icc m none fun p hp ↦ by
    simp [initCompileState_probWeights] at hp

/-- Helper relating a weighted linear sum over a list to grouped bucket sums over a finite
covering set `S`. -/
theorem sum_map_mul_eq_finset {α : Type} [DecidableEq α] (xs : List (α × ℝ)) (F : α → ℝ)
    {S : Finset α} (hS : ∀ p ∈ xs, p.1 ∈ S) :
    (xs.map fun p ↦ p.2 * F p.1).sum =
      ∑ a ∈ S, (((xs.filter fun p ↦ decide (p.1 = a)).map Prod.snd).sum) * F a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    have hxS : x.1 ∈ S := hS x List.mem_cons_self
    rw [ih (fun p hp ↦ hS p (List.mem_cons_of_mem x hp))]
    have hpt : ∀ a ∈ S,
        ((if decide (x.1 = a) then x :: xs.filter (fun p ↦ decide (p.1 = a))
          else xs.filter (fun p ↦ decide (p.1 = a))).map Prod.snd).sum * F a =
        (if a = x.1 then x.2 * F x.1 else 0) +
          ((xs.filter (fun p ↦ decide (p.1 = a))).map Prod.snd).sum * F a := by
      intro a _
      by_cases hax : a = x.1
      · subst hax
        simp [add_mul]
      · have hne : x.1 ≠ a := Ne.symm hax
        simp [hax, hne]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    simp [hxS]

/-- Linear score weighted sum over compiled worlds agrees with denotational expectation sum. -/
theorem worlds_map_score_compile_eq {α : Type} {g : List KnightName}
    (m : Imp g α) (v : KnightValuation) (F : α → ℝ) :
    let (worlds, st) := compile m
    (worlds.map fun w ↦ wmc (inducedRealWeights st v) st.mgr w.2 * F w.1).sum =
      ((weightedOutcomes m v).map fun p ↦ p.2 * F p.1).sum := by
  classical
  dsimp only
  set worlds := (compile m).1
  set st := (compile m).2
  let xs : List (α × ℝ) := worlds.map fun w ↦ (w.1, wmc (inducedRealWeights st v) st.mgr w.2)
  let ys : List (α × ℝ) := weightedOutcomes m v
  let S : Finset α := (xs.map Prod.fst ++ ys.map Prod.fst).toFinset
  have hxs_eq : (worlds.map fun w ↦ wmc (inducedRealWeights st v) st.mgr w.2 * F w.1).sum =
      (xs.map fun p ↦ p.2 * F p.1).sum := by
    simp [xs, List.map_map, Function.comp_def]
  rw [hxs_eq]
  rw [sum_map_mul_eq_finset xs F (fun p hp ↦ List.mem_toFinset.mpr
        (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))),
      sum_map_mul_eq_finset ys F (fun p hp ↦ List.mem_toFinset.mpr
        (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hs := compile_sound m v a
  dsimp only at hs
  rw [worldsWeight_def, massOfImp_def] at hs
  have hfilt : (((xs.filter fun p ↦ decide (p.1 = a)).map Prod.snd).sum) =
      ((worlds.filter fun w ↦ decide (w.1 = a)).map fun w ↦
        wmc (inducedRealWeights st v) st.mgr w.2).sum := by
    simp [xs, List.filter_map, List.map_map, Function.comp_def]
  rw [hfilt, hs]

/-- Total normalizing WMC mass across all compiled worlds under Knightian valuation `v`. -/
def totalWorldsWeight {α : Type} (st : CompileState) (worlds : List (World α))
    (v : KnightValuation) : ℝ :=
  (worlds.map fun w ↦ wmc (inducedRealWeights st v) st.mgr w.2).sum

theorem totalWorldsWeight_def {α : Type} (st : CompileState) (worlds : List (World α))
    (v : KnightValuation) :
    totalWorldsWeight st worlds v =
      (worlds.map fun w ↦ wmc (inducedRealWeights st v) st.mgr w.2).sum := by rfl

/-- Total compiled WMC mass equals denotational `totalMassOfImp` (`§4.2`). -/
theorem totalWorldsWeight_compile_eq_totalMassOfImp {α : Type}
    {g : List KnightName} (m : Imp g α) (v : KnightValuation) :
    let (worlds, st) := compile m
    totalWorldsWeight st worlds v = totalMassOfImp m v := by
  dsimp only
  have h := worlds_map_score_compile_eq m v (fun _ ↦ 1)
  dsimp only at h
  simpa [totalWorldsWeight_def, totalMassOfImp_def] using h

/-- Normalized conditional probability computed from compiled BDD worlds (`§4.2`). -/
noncomputable def condProbOfCompiled {α : Type} [DecidableEq α] (st : CompileState)
    (worlds : List (World α)) (v : KnightValuation) (a : α) : ℝ :=
  if totalWorldsWeight st worlds v = 0 then 0
  else worldsWeight st worlds v a / totalWorldsWeight st worlds v

theorem condProbOfCompiled_def {α : Type} [DecidableEq α] (st : CompileState)
    (worlds : List (World α)) (v : KnightValuation) (a : α) :
    condProbOfCompiled st worlds v a =
      if totalWorldsWeight st worlds v = 0 then 0
      else worldsWeight st worlds v a / totalWorldsWeight st worlds v := by rfl

/-- Per-valuation renormalization equivalence (`§4.2`): compiled WMC conditioning recovers
`condProbOfImp`. -/
theorem condProbOfCompiled_compile_eq_condProbOfImp {α : Type} [DecidableEq α]
    {g : List KnightName} (m : Imp g α) (v : KnightValuation) (a : α) :
    let (worlds, st) := compile m
    condProbOfCompiled st worlds v a = condProbOfImp m v a := by
  dsimp only
  rw [condProbOfCompiled_def, condProbOfImp_def, totalWorldsWeight_compile_eq_totalMassOfImp,
    compile_sound m v a]

/-- Compiled-BDD exact interval probability obtained by enumerating `allValuations g` over a
single compiled BDD list (`§5`). -/
noncomputable def intervalProbabilityWMC {α : Type} {g : List KnightName}
    (m : Imp g α) (pred : α → Bool) : ℝ × ℝ :=
  let (worlds, st) := compile m
  let vals := ((allValuations g).filter fun v ↦
      decide (totalWorldsWeight st worlds v ≠ 0)).map fun v ↦
    ((worlds.filter fun w ↦ pred w.1).map fun w ↦
      wmc (inducedRealWeights st v) st.mgr w.2).sum / totalWorldsWeight st worlds v
  match vals with
  | [] => (0, 0)
  | x :: xs => (xs.foldl min x, xs.foldl max x)

theorem intervalProbabilityWMC_def {α : Type} {g : List KnightName}
    (m : Imp g α) (pred : α → Bool) :
    intervalProbabilityWMC m pred =
      let (worlds, st) := compile m
      let vals := ((allValuations g).filter fun v ↦
          decide (totalWorldsWeight st worlds v ≠ 0)).map fun v ↦
        ((worlds.filter fun w ↦ pred w.1).map fun w ↦
          wmc (inducedRealWeights st v) st.mgr w.2).sum / totalWorldsWeight st worlds v
      match vals with
      | [] => (0, 0)
      | x :: xs => (xs.foldl min x, xs.foldl max x) := by rfl

private lemma filter_pred_sum_eq_map_ite {α : Type} (xs : List (α × ℝ)) (pred : α → Bool) :
    ((xs.filter fun p ↦ pred p.1).map Prod.snd).sum =
      (xs.map fun p ↦ p.2 * if pred p.1 then 1 else 0).sum := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases hpred : pred p.1
    · simp [ih]
    · simp [ih]

/-- Compiled-BDD exact `intervalProbabilityWMC` agrees identically with denotational
`intervalProbability` (`§5`). -/
theorem intervalProbabilityWMC_eq_intervalProbability {α : Type}
    {g : List KnightName} (m : Imp g α) (pred : α → Bool) :
    intervalProbabilityWMC m pred = intervalProbability m pred := by
  rw [intervalProbabilityWMC_def, intervalProbability_def]
  dsimp only
  have htot : ∀ v : KnightValuation,
      totalWorldsWeight (compile m).2 (compile m).1 v = totalMassOfImp m v :=
    totalWorldsWeight_compile_eq_totalMassOfImp m
  have hnum : ∀ v : KnightValuation,
      (((compile m).1.filter fun w ↦ pred w.1).map fun w ↦
          wmc (inducedRealWeights (compile m).2 v) (compile m).2.mgr w.2).sum =
        (((weightedOutcomes m v).filter fun p ↦ pred p.1).map Prod.snd).sum := by
    intro v
    have hscore := worlds_map_score_compile_eq m v (fun a ↦ if pred a then 1 else 0)
    dsimp only at hscore
    have hlhs : (((compile m).1.filter fun w ↦ pred w.1).map fun w ↦
          wmc (inducedRealWeights (compile m).2 v) (compile m).2.mgr w.2).sum =
        ((compile m).1.map fun w ↦
          wmc (inducedRealWeights (compile m).2 v) (compile m).2.mgr w.2 *
            if pred w.1 then 1 else 0).sum := by
      have hsub := filter_pred_sum_eq_map_ite
        ((compile m).1.map fun w ↦
          (w.1, wmc (inducedRealWeights (compile m).2 v) (compile m).2.mgr w.2)) pred
      simpa [List.filter_map, List.map_map, Function.comp_def] using hsub
    rw [hlhs, hscore, filter_pred_sum_eq_map_ite]
  have hfilt : ((allValuations g).filter fun v ↦
        decide (totalWorldsWeight (compile m).2 (compile m).1 v ≠ 0)) =
      (allValuations g).filter fun v ↦ decide (totalMassOfImp m v ≠ 0) := by
    congr 1
    funext v
    rw [htot v]
  rw [hfilt]
  have hvals : (((allValuations g).filter fun v ↦ decide (totalMassOfImp m v ≠ 0)).map fun v ↦
        (((compile m).1.filter fun w ↦ pred w.1).map fun w ↦
          wmc (inducedRealWeights (compile m).2 v) (compile m).2.mgr w.2).sum /
          totalWorldsWeight (compile m).2 (compile m).1 v) =
      (((allValuations g).filter fun v ↦ decide (totalMassOfImp m v ≠ 0)).map fun v ↦
        (((weightedOutcomes m v).filter fun p ↦ pred p.1).map Prod.snd).sum /
          totalMassOfImp m v) :=
    List.map_congr_left fun v _ ↦ by rw [hnum v, htot v]
  rw [hvals]
  rfl

/-! ### Continuous Hypercube Weights and Extremality (§5, §5.1, §5.2) -/

/-- Real semiring weights induced by a continuous Knightian bias assignment `θ : KnightName → ℝ`
(`§5`). -/
def continuousRealWeights (st : CompileState) (θ : KnightName → ℝ) : SemiringWeights ℝ :=
  fun u ↦
    match st.probWeights.find? fun p ↦ decide (p.1 = u) with
    | some (_, bias) => (1 - bias, bias)
    | none =>
      match st.knightVars.find? fun p ↦ decide (p.2 = u) with
      | some (n, _) => (1 - clamp01 (θ n), clamp01 (θ n))
      | none => (1, 0)

theorem continuousRealWeights_def (st : CompileState) (θ : KnightName → ℝ) (u : VarLabel) :
    continuousRealWeights st θ u =
      match st.probWeights.find? fun p ↦ decide (p.1 = u) with
      | some (_, bias) => (1 - bias, bias)
      | none =>
        match st.knightVars.find? fun p ↦ decide (p.2 = u) with
        | some (n, _) => (1 - clamp01 (θ n), clamp01 (θ n))
        | none => (1, 0) := by rfl

/-- Continuous weights are always normalized (`w0 + w1 = 1`) at every variable label. -/
theorem continuousRealWeights_sum_one (st : CompileState) (θ : KnightName → ℝ) (u : VarLabel) :
    (continuousRealWeights st θ u).1 + (continuousRealWeights st θ u).2 = 1 := by
  rw [continuousRealWeights_def]
  cases st.probWeights.find? fun p ↦ decide (p.1 = u) with
  | some _ => simp
  | none =>
    cases st.knightVars.find? fun p ↦ decide (p.2 = u) with
    | some _ => simp
    | none => simp

/-- Evaluating `continuousRealWeights` on a Boolean indicator recovers `inducedRealWeights`. -/
theorem continuousRealWeights_bool_eq_inducedRealWeights (st : CompileState) (v : KnightValuation) :
    continuousRealWeights st (fun n ↦ if v n then 1 else 0) = inducedRealWeights st v := by
  funext u
  rw [continuousRealWeights_def, inducedRealWeights_def]
  cases st.probWeights.find? fun p ↦ decide (p.1 = u) with
  | some _ => rfl
  | none =>
    cases st.knightVars.find? fun p ↦ decide (p.2 = u) with
    | some kv =>
      cases hv : v kv.1 <;> simp [hv]
    | none => rfl

/-- Purely Boolean semiring weights induced by `α : Fin n → Bool` on variables `< n`. -/
def boolWeights {n : ℕ} (α : Fin n → Bool) : SemiringWeights ℝ :=
  fun u ↦ if hu : u < n then (if α ⟨u, hu⟩ then (0, 1) else (1, 0)) else (1, 0)

theorem boolWeights_def {n : ℕ} (α : Fin n → Bool) (u : VarLabel) :
    boolWeights α u = if hu : u < n then (if α ⟨u, hu⟩ then (0, 1) else (1, 0)) else (1, 0) := by
  rfl

/-- Affine decomposition of `wmc` along a single variable `j < n` when `(w j).1 + (w j).2 = 1`. -/
theorem wmc_affine_single_var (w : SemiringWeights ℝ)
    {mgr : BDDManager} {hmgr : IsValidMgr mgr} {n : ℕ}
    (hw1 : ∀ i < n, (w i).1 + (w i).2 = 1)
    {minVar : ℕ} {b : BDD} (hord : IsOrderedAbove mgr hmgr minVar n b)
    (j : Fin n) :
    wmc w mgr b =
      (1 - (w j.val).2) * wmc (Function.update w j.val (1, 0)) mgr b +
      (w j.val).2 * wmc (Function.update w j.val (0, 1)) mgr b := by
  let w0 := Function.update w j.val (1, 0)
  let w1 := Function.update w j.val (0, 1)
  have hw0_1 : ∀ i < n, (w0 i).1 + (w0 i).2 = 1 := by
    intro i hi
    by_cases hij : i = j.val
    · subst hij; simp [w0]
    · simp [w0, hij, hw1 i hi]
  have hw1_1 : ∀ i < n, (w1 i).1 + (w1 i).2 = 1 := by
    intro i hi
    by_cases hij : i = j.val
    · subst hij; simp [w1]
    · simp [w1, hij, hw1 i hi]
  rw [wmc_eq_sum_assignments w hw1 hord,
      wmc_eq_sum_assignments w0 hw0_1 hord,
      wmc_eq_sum_assignments w1 hw1_1 hord,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases heval : evalBDD mgr b (extendAssign α) = true
  · simp only [heval, ↓reduceIte, assignmentWeight_def]
    have hsplit : ∀ (u : SemiringWeights ℝ),
        (∏ i : Fin n, if α i then (u i.val).2 else (u i.val).1) =
        (if α j then (u j.val).2 else (u j.val).1) *
          ∏ i ∈ Finset.univ.erase j, if α i then (u i.val).2 else (u i.val).1 := by
      intro u
      exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
    rw [hsplit w, hsplit w0, hsplit w1]
    have hprod_eq : ∀ u : SemiringWeights ℝ,
        (∀ i : Fin n, i ≠ j → u i.val = w i.val) →
        (∏ i ∈ Finset.univ.erase j, if α i then (u i.val).2 else (u i.val).1) =
        (∏ i ∈ Finset.univ.erase j, if α i then (w i.val).2 else (w i.val).1) := by
      intro u hu
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      rw [hu i hij]
    rw [hprod_eq w0 (fun i hij ↦ Function.update_of_ne (Fin.val_ne_of_ne hij) _ _),
        hprod_eq w1 (fun i hij ↦ Function.update_of_ne (Fin.val_ne_of_ne hij) _ _)]
    have hj1 : (w j.val).1 = 1 - (w j.val).2 := by
      have := hw1 j.val j.isLt; linarith
    cases hαj : α j <;> simp [w0, w1, hj1]
  · simp [heval]

/-- Updating coordinate `k` in `α` extends the prefix `< k` of Boolean weights to `< k + 1`. -/
private lemma update_partial_bool_eq (w : SemiringWeights ℝ) {n k : ℕ} (hk : k + 1 ≤ n)
    (α : Fin n → Bool) (bit : Bool) :
    (fun u ↦ if u < k + 1 then boolWeights (Function.update α ⟨k, hk⟩ bit) u else w u) =
      Function.update (fun u ↦ if u < k then boolWeights α u else w u)
        k (if bit then (0, 1) else (1, 0)) := by
  funext u
  by_cases huk : u = k
  · subst huk
    simp [boolWeights_def, Nat.lt_of_succ_le hk]
  · have hup : Function.update (fun u ↦ if u < k then boolWeights α u else w u)
        k (if bit then (0, 1) else (1, 0)) u =
        (if u < k then boolWeights α u else w u) :=
      Function.update_of_ne huk _ _
    rw [hup]
    by_cases hlt : u < k
    · have hlt' : u < k + 1 := Nat.lt_succ_of_lt hlt
      have hun : u < n := Nat.lt_of_lt_of_le hlt' hk
      have hne : (⟨u, hun⟩ : Fin n) ≠ ⟨k, hk⟩ := by
        intro h; exact huk (congrArg Fin.val h)
      simp [hlt, hlt', boolWeights_def, hun, Function.update_of_ne hne]
    · have hlt' : ¬(u < k + 1) := by omega
      simp [hlt, hlt']

/-- Auxiliary induction replacing coordinates `< k` by Boolean weights without increasing `wmc`. -/
private lemma exists_partial_bool_le_wmc (w : SemiringWeights ℝ)
    {mgr : BDDManager} {hmgr : IsValidMgr mgr} {n : ℕ}
    (hw1 : ∀ i < n, (w i).1 + (w i).2 = 1)
    (hw01 : ∀ i < n, 0 ≤ (w i).2 ∧ (w i).2 ≤ 1)
    {minVar : ℕ} {b : BDD} (hord : IsOrderedAbove mgr hmgr minVar n b)
    (k : ℕ) (hk : k ≤ n) :
    ∃ α : Fin n → Bool,
      wmc (fun u ↦ if u < k then boolWeights α u else w u) mgr b ≤ wmc w mgr b := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ false, ?_⟩
    simp
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨α, hα⟩
    let j : Fin n := ⟨k, hk⟩
    let wk : SemiringWeights ℝ := fun u ↦ if u < k then boolWeights α u else w u
    have hwk1 : ∀ i < n, (wk i).1 + (wk i).2 = 1 := by
      intro i hi
      by_cases hik : i < k
      · simp only [wk, hik, ↓reduceIte, boolWeights_def, hi, ↓reduceDIte]
        cases α ⟨i, hi⟩ <;> norm_num
      · simp [wk, hik, hw1 i hi]
    have haff := wmc_affine_single_var wk hwk1 hord j
    have hkj : (wk j.val).2 = (w k).2 := by simp [wk, j]
    have ⟨hp0, hp1⟩ := hw01 k hk
    let w0 := Function.update wk j.val (1, 0)
    let w1 := Function.update wk j.val (0, 1)
    by_cases hle : wmc w0 mgr b ≤ wmc w1 mgr b
    · refine ⟨Function.update α j false, ?_⟩
      rw [update_partial_bool_eq w hk α false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact le_trans (by rw [haff, hkj]; nlinarith : wmc w0 mgr b ≤ wmc wk mgr b) hα
    · push Not at hle
      refine ⟨Function.update α j true, ?_⟩
      rw [update_partial_bool_eq w hk α true]
      simp only [↓reduceIte]
      exact le_trans (by rw [haff, hkj]; nlinarith : wmc w1 mgr b ≤ wmc wk mgr b) hα

/-- Auxiliary induction replacing coordinates `< k` by Boolean weights without decreasing `wmc`. -/
private lemma exists_wmc_le_partial_bool (w : SemiringWeights ℝ)
    {mgr : BDDManager} {hmgr : IsValidMgr mgr} {n : ℕ}
    (hw1 : ∀ i < n, (w i).1 + (w i).2 = 1)
    (hw01 : ∀ i < n, 0 ≤ (w i).2 ∧ (w i).2 ≤ 1)
    {minVar : ℕ} {b : BDD} (hord : IsOrderedAbove mgr hmgr minVar n b)
    (k : ℕ) (hk : k ≤ n) :
    ∃ α : Fin n → Bool,
      wmc w mgr b ≤ wmc (fun u ↦ if u < k then boolWeights α u else w u) mgr b := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ false, ?_⟩
    simp
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨α, hα⟩
    let j : Fin n := ⟨k, hk⟩
    let wk : SemiringWeights ℝ := fun u ↦ if u < k then boolWeights α u else w u
    have hwk1 : ∀ i < n, (wk i).1 + (wk i).2 = 1 := by
      intro i hi
      by_cases hik : i < k
      · simp only [wk, hik, ↓reduceIte, boolWeights_def, hi, ↓reduceDIte]
        cases α ⟨i, hi⟩ <;> norm_num
      · simp [wk, hik, hw1 i hi]
    have haff := wmc_affine_single_var wk hwk1 hord j
    have hkj : (wk j.val).2 = (w k).2 := by simp [wk, j]
    have ⟨hp0, hp1⟩ := hw01 k hk
    let w0 := Function.update wk j.val (1, 0)
    let w1 := Function.update wk j.val (0, 1)
    by_cases hle : wmc w1 mgr b ≤ wmc w0 mgr b
    · refine ⟨Function.update α j false, ?_⟩
      rw [update_partial_bool_eq w hk α false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact le_trans hα (by rw [haff, hkj]; nlinarith : wmc wk mgr b ≤ wmc w0 mgr b)
    · push Not at hle
      refine ⟨Function.update α j true, ?_⟩
      rw [update_partial_bool_eq w hk α true]
      simp only [↓reduceIte]
      exact le_trans hα (by rw [haff, hkj]; nlinarith : wmc wk mgr b ≤ wmc w1 mgr b)

/-- Hypercube-vertex lower bound over all BDD variables (`§5`, `§5.1`). -/
theorem exists_boolWeights_le_wmc (w : SemiringWeights ℝ)
    {mgr : BDDManager} {hmgr : IsValidMgr mgr} {n : ℕ}
    (hw1 : ∀ i < n, (w i).1 + (w i).2 = 1)
    (hw01 : ∀ i < n, 0 ≤ (w i).2 ∧ (w i).2 ≤ 1)
    {minVar : ℕ} {b : BDD} (hord : IsOrderedAbove mgr hmgr minVar n b) :
    ∃ α : Fin n → Bool, wmc (boolWeights α) mgr b ≤ wmc w mgr b := by
  rcases exists_partial_bool_le_wmc w hw1 hw01 hord n (le_refl n) with ⟨α, hα⟩
  refine ⟨α, ?_⟩
  have heq : wmc (fun u ↦ if u < n then boolWeights α u else w u) mgr b =
      wmc (boolWeights α) mgr b :=
    wmc_congr_of_isOrderedAbove _ _ hord fun u _ hun ↦ by simp [hun]
  rwa [heq] at hα

/-- Hypercube-vertex upper bound over all BDD variables (`§5`, `§5.1`). -/
theorem exists_wmc_le_boolWeights (w : SemiringWeights ℝ)
    {mgr : BDDManager} {hmgr : IsValidMgr mgr} {n : ℕ}
    (hw1 : ∀ i < n, (w i).1 + (w i).2 = 1)
    (hw01 : ∀ i < n, 0 ≤ (w i).2 ∧ (w i).2 ≤ 1)
    {minVar : ℕ} {b : BDD} (hord : IsOrderedAbove mgr hmgr minVar n b) :
    ∃ α : Fin n → Bool, wmc w mgr b ≤ wmc (boolWeights α) mgr b := by
  rcases exists_wmc_le_partial_bool w hw1 hw01 hord n (le_refl n) with ⟨α, hα⟩
  refine ⟨α, ?_⟩
  have heq : wmc (fun u ↦ if u < n then boolWeights α u else w u) mgr b =
      wmc (boolWeights α) mgr b :=
    wmc_congr_of_isOrderedAbove _ _ hord fun u _ hun ↦ by simp [hun]
  rwa [heq] at hα

/-! ### Knightian-Only Hypercube Extremality (Probabilistic Weights Held Fixed) -/

private lemma find?_list_snd_eq_some {α β : Type} [DecidableEq β]
    {xs : List (α × β)} (hnodup : (xs.map Prod.snd).Nodup)
    {p : α × β} (hp : p ∈ xs) :
    (xs.find? fun q ↦ decide (q.2 = p.2)) = some p := by
  induction xs with
  | nil => simp at hp
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases List.mem_cons.mp hp with rfl | hptl
    · simp
    · have hne : hd.2 ≠ p.2 := fun heq ↦ hnodup.1 ⟨p, hptl, heq.symm⟩
      rw [List.find?_cons_of_neg]
      · exact ih hnodup.2 hptl
      · simp [hne]

private lemma knightVar_unique_label {st : CompileState} (hinv : CompileStateInv st)
    {k : KnightName} {u₁ u₂ : VarLabel}
    (h1 : (k, u₁) ∈ st.knightVars) (h2 : (k, u₂) ∈ st.knightVars) : u₁ = u₂ := by
  have hnd := hinv.knightNamesNodup
  generalize hkvs : st.knightVars = kvs at h1 h2 hnd
  clear hkvs
  induction kvs with
  | nil => simp at h1
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at h1 h2
    rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2'
    · exact (Prod.mk.inj (h1'.trans h2'.symm)).2
    · exact False.elim (hnd.1 (List.mem_map.mpr ⟨(k, u₂), h2', h1' ▸ rfl⟩))
    · exact False.elim (hnd.1 (List.mem_map.mpr ⟨(k, u₁), h1', h2' ▸ rfl⟩))
    · exact ih h1' h2' hnd.2

theorem continuousRealWeights_update_mem {st : CompileState} (hinv : CompileStateInv st)
    (θ : KnightName → ℝ) {k : KnightName} {u : VarLabel} (hku : (k, u) ∈ st.knightVars)
    (r : ℝ) :
    continuousRealWeights st (Function.update θ k r) =
      Function.update (continuousRealWeights st θ) u (1 - clamp01 r, clamp01 r) := by
  funext v
  rw [continuousRealWeights_def, Function.update_apply]
  by_cases hvu : v = u
  · subst hvu
    have hnotprob : (st.probWeights.find? fun p ↦ decide (p.1 = v)) = none := by
      rw [List.find?_eq_none]
      intro p hp
      simp only [decide_eq_true_eq]
      exact hinv.disjoint p hp (k, v) hku
    have hfind := find?_list_snd_eq_some hinv.knightVarsNodup hku
    rw [hnotprob, hfind]
    simp
  · rw [continuousRealWeights_def]
    cases st.probWeights.find? fun p ↦ decide (p.1 = v) with
    | some _ => simp [hvu]
    | none =>
      cases hfind : st.knightVars.find? fun p ↦ decide (p.2 = v) with
      | none => simp [hvu]
      | some kv =>
        have hmem := List.mem_of_find?_eq_some hfind
        have hkv2 : kv.2 = v := of_decide_eq_true
          (List.find?_some (p := fun p : KnightName × VarLabel ↦ decide (p.2 = v)) hfind)
        have hkne : kv.1 ≠ k := by
          intro heq
          apply hvu
          rw [← hkv2]
          exact knightVar_unique_label hinv (heq ▸ hmem) hku
        simp [hvu, hkne]

theorem continuousRealWeights_update_not_mem (st : CompileState)
    (θ : KnightName → ℝ) (k : KnightName) (hnot : ∀ u, (k, u) ∉ st.knightVars) (r : ℝ) :
    continuousRealWeights st (Function.update θ k r) = continuousRealWeights st θ := by
  funext v
  rw [continuousRealWeights_def, continuousRealWeights_def]
  cases st.probWeights.find? fun p ↦ decide (p.1 = v) with
  | some _ => rfl
  | none =>
    cases hfind : st.knightVars.find? fun p ↦ decide (p.2 = v) with
    | none => rfl
    | some kv =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hkne : kv.1 ≠ k := fun heq ↦ hnot kv.2 (heq ▸ hmem)
      simp [hkne]

/-- Exact single-Knightian-coordinate affine linearity of `wmc` (`§5`, `§5.2`), holding all
probabilistic coin weights fixed. -/
theorem wmc_continuousRealWeights_affine {st : CompileState} (hinv : CompileStateInv st)
    (θ : KnightName → ℝ) (k : KnightName) {minVar : ℕ} {b : BDD}
    (hord : IsOrderedAbove st.mgr hinv.validMgr minVar st.nextVar b) :
    wmc (continuousRealWeights st θ) st.mgr b =
      (1 - clamp01 (θ k)) *
        wmc (continuousRealWeights st (Function.update θ k 0)) st.mgr b +
      clamp01 (θ k) *
        wmc (continuousRealWeights st (Function.update θ k 1)) st.mgr b := by
  by_cases hex : ∃ u, (k, u) ∈ st.knightVars
  · rcases hex with ⟨u, hu⟩
    have hult : u < st.nextVar := hinv.knightLt (k, u) hu
    have haff := wmc_affine_single_var (continuousRealWeights st θ)
      (fun i _ ↦ continuousRealWeights_sum_one st θ i) hord ⟨u, hult⟩
    have hu_val : (continuousRealWeights st θ u).2 = clamp01 (θ k) := by
      have hnotprob : (st.probWeights.find? fun p ↦ decide (p.1 = u)) = none := by
        rw [List.find?_eq_none]
        intro p hp
        simp only [decide_eq_true_eq]
        exact hinv.disjoint p hp (k, u) hu
      rw [continuousRealWeights_def, hnotprob, find?_list_snd_eq_some hinv.knightVarsNodup hu]
    have hupd0 := continuousRealWeights_update_mem hinv θ hu 0
    have hupd1 := continuousRealWeights_update_mem hinv θ hu 1
    simp only [clamp01_zero, sub_zero, clamp01_one, sub_self] at hupd0 hupd1
    rw [← hupd0, ← hupd1, hu_val] at haff
    exact haff
  · push Not at hex
    rw [continuousRealWeights_update_not_mem st θ k hex 0,
        continuousRealWeights_update_not_mem st θ k hex 1]
    ring

private lemma map_score_continuousRealWeights_affine {α : Type} {st : CompileState}
    (hinv : CompileStateInv st) (worlds : List (World α))
    (hord : ∀ w ∈ worlds, IsOrderedAbove st.mgr hinv.validMgr 0 st.nextVar w.2)
    (score : α → ℝ) (θ : KnightName → ℝ) (k : KnightName) :
    (worlds.map fun w ↦ score w.1 * wmc (continuousRealWeights st θ) st.mgr w.2).sum =
      (1 - clamp01 (θ k)) *
        (worlds.map fun w ↦
          score w.1 * wmc (continuousRealWeights st (Function.update θ k 0)) st.mgr w.2).sum +
      clamp01 (θ k) *
        (worlds.map fun w ↦
          score w.1 * wmc (continuousRealWeights st (Function.update θ k 1)) st.mgr w.2).sum := by
  induction worlds with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    ring
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons]
    have hw := wmc_continuousRealWeights_affine hinv θ k (hord w List.mem_cons_self)
    have hws := ih (fun w' hw' ↦ hord w' (List.mem_cons_of_mem w hw'))
    rw [hw, hws]
    ring

private lemma exists_knight_replace_le_compiledScore {α : Type} {st : CompileState}
    (hinv : CompileStateInv st) (worlds : List (World α))
    (hord : ∀ w ∈ worlds, IsOrderedAbove st.mgr hinv.validMgr 0 st.nextVar w.2)
    (score : α → ℝ) (ks : List KnightName) (θ : KnightName → ℝ) :
    ∃ v : KnightValuation,
      (worlds.map fun w ↦ score w.1 *
        wmc (continuousRealWeights st
          (fun n ↦ if n ∈ ks then (if v n then 1 else 0) else θ n)) st.mgr w.2).sum ≤
      (worlds.map fun w ↦ score w.1 * wmc (continuousRealWeights st θ) st.mgr w.2).sum := by
  induction ks with
  | nil =>
    exact ⟨fun _ ↦ false, by simp⟩
  | cons k ks ih =>
    rcases ih with ⟨v, hv⟩
    let θv : KnightName → ℝ := fun n ↦ if n ∈ ks then (if v n then 1 else 0) else θ n
    by_cases hmem : k ∈ ks
    · refine ⟨v, ?_⟩
      have hfn : (fun n ↦ if n ∈ k :: ks then (if v n then 1 else 0) else θ n) = θv := by
        funext n
        by_cases hnk : n = k
        · subst hnk; simp [θv, hmem]
        · simp [θv, hnk]
      simpa only [hfn] using hv
    · have haff := map_score_continuousRealWeights_affine hinv worlds hord score θv k
      have h0 : 0 ≤ clamp01 (θv k) := clamp01_nonneg _
      have h1 : clamp01 (θv k) ≤ 1 := clamp01_le_one _
      let S0 := (worlds.map fun w ↦
        score w.1 * wmc (continuousRealWeights st (Function.update θv k 0)) st.mgr w.2).sum
      let S1 := (worlds.map fun w ↦
        score w.1 * wmc (continuousRealWeights st (Function.update θv k 1)) st.mgr w.2).sum
      by_cases hle : S0 ≤ S1
      · refine ⟨Function.update v k false, ?_⟩
        have hfn : (fun n ↦ if n ∈ k :: ks then (if Function.update v k false n then 1 else 0)
            else θ n) = Function.update θv k 0 := by
          funext n
          by_cases hnk : n = k
          · subst hnk; simp
          · simp [θv, hnk]
        rw [hfn]
        exact le_trans (by change S0 ≤ _; rw [haff]; nlinarith) hv
      · push Not at hle
        refine ⟨Function.update v k true, ?_⟩
        have hfn : (fun n ↦ if n ∈ k :: ks then (if Function.update v k true n then 1 else 0)
            else θ n) = Function.update θv k 1 := by
          funext n
          by_cases hnk : n = k
          · subst hnk; simp
          · simp [θv, hnk]
        rw [hfn]
        exact le_trans (by change S1 ≤ _; rw [haff]; nlinarith) hv

private lemma exists_compiledScore_le_knight_replace {α : Type} {st : CompileState}
    (hinv : CompileStateInv st) (worlds : List (World α))
    (hord : ∀ w ∈ worlds, IsOrderedAbove st.mgr hinv.validMgr 0 st.nextVar w.2)
    (score : α → ℝ) (ks : List KnightName) (θ : KnightName → ℝ) :
    ∃ v : KnightValuation,
      (worlds.map fun w ↦ score w.1 * wmc (continuousRealWeights st θ) st.mgr w.2).sum ≤
      (worlds.map fun w ↦ score w.1 *
        wmc (continuousRealWeights st
          (fun n ↦ if n ∈ ks then (if v n then 1 else 0) else θ n)) st.mgr w.2).sum := by
  induction ks with
  | nil =>
    exact ⟨fun _ ↦ false, by simp⟩
  | cons k ks ih =>
    rcases ih with ⟨v, hv⟩
    let θv : KnightName → ℝ := fun n ↦ if n ∈ ks then (if v n then 1 else 0) else θ n
    by_cases hmem : k ∈ ks
    · refine ⟨v, ?_⟩
      have hfn : (fun n ↦ if n ∈ k :: ks then (if v n then 1 else 0) else θ n) = θv := by
        funext n
        by_cases hnk : n = k
        · subst hnk; simp [θv, hmem]
        · simp [θv, hnk]
      simpa only [hfn] using hv
    · have haff := map_score_continuousRealWeights_affine hinv worlds hord score θv k
      have h0 : 0 ≤ clamp01 (θv k) := clamp01_nonneg _
      have h1 : clamp01 (θv k) ≤ 1 := clamp01_le_one _
      let S0 := (worlds.map fun w ↦
        score w.1 * wmc (continuousRealWeights st (Function.update θv k 0)) st.mgr w.2).sum
      let S1 := (worlds.map fun w ↦
        score w.1 * wmc (continuousRealWeights st (Function.update θv k 1)) st.mgr w.2).sum
      by_cases hle : S1 ≤ S0
      · refine ⟨Function.update v k false, ?_⟩
        have hfn : (fun n ↦ if n ∈ k :: ks then (if Function.update v k false n then 1 else 0)
            else θ n) = Function.update θv k 0 := by
          funext n
          by_cases hnk : n = k
          · subst hnk; simp
          · simp [θv, hnk]
        rw [hfn]
        exact le_trans hv (by change _ ≤ S0; rw [haff]; nlinarith)
      · push Not at hle
        refine ⟨Function.update v k true, ?_⟩
        have hfn : (fun n ↦ if n ∈ k :: ks then (if Function.update v k true n then 1 else 0)
            else θ n) = Function.update θv k 1 := by
          funext n
          by_cases hnk : n = k
          · subst hnk; simp
          · simp [θv, hnk]
        rw [hfn]
        exact le_trans hv (by change _ ≤ S1; rw [haff]; nlinarith)

private lemma continuousRealWeights_replace_knightVars_eq (st : CompileState)
    (v : KnightValuation) (θ : KnightName → ℝ) :
    continuousRealWeights st
        (fun n ↦ if n ∈ st.knightVars.map Prod.fst then (if v n then 1 else 0) else θ n) =
      inducedRealWeights st v := by
  funext u
  rw [continuousRealWeights_def, inducedRealWeights_def]
  cases st.probWeights.find? fun p ↦ decide (p.1 = u) with
  | some _ => rfl
  | none =>
    cases hfind : st.knightVars.find? fun p ↦ decide (p.2 = u) with
    | none => rfl
    | some kv =>
      have hmem : kv.1 ∈ st.knightVars.map Prod.fst :=
        List.mem_map.mpr ⟨kv, List.mem_of_find?_eq_some hfind, rfl⟩
      simp only [hmem, ↓reduceIte]
      cases hv : v kv.1 <;> simp

/-- Knightian-only hypercube lower bound (`§5`, `§5.2`): holding probabilistic weights fixed in
`st`, any continuous Knightian assignment `θ` is bounded below on an ordered BDD `b` by a Boolean
Knightian valuation `inducedRealWeights st v`. -/
theorem exists_knightValuation_le_wmc {st : CompileState} (hinv : CompileStateInv st)
    (θ : KnightName → ℝ) {b : BDD}
    (hord : IsOrderedAbove st.mgr hinv.validMgr 0 st.nextVar b) :
    ∃ v : KnightValuation,
      wmc (inducedRealWeights st v) st.mgr b ≤ wmc (continuousRealWeights st θ) st.mgr b := by
  rcases exists_knight_replace_le_compiledScore hinv [((), b)]
    (fun w hw ↦ by simp only [List.mem_singleton] at hw; subst hw; exact hord)
    (fun _ ↦ 1) (st.knightVars.map Prod.fst) θ with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  rw [continuousRealWeights_replace_knightVars_eq] at hv
  simpa using hv

/-- Knightian-only hypercube upper bound (`§5`, `§5.2`): holding probabilistic weights fixed in
`st`, any continuous Knightian assignment `θ` is bounded above on an ordered BDD `b` by a Boolean
Knightian valuation `inducedRealWeights st v`. -/
theorem exists_wmc_le_knightValuation {st : CompileState} (hinv : CompileStateInv st)
    (θ : KnightName → ℝ) {b : BDD}
    (hord : IsOrderedAbove st.mgr hinv.validMgr 0 st.nextVar b) :
    ∃ v : KnightValuation,
      wmc (continuousRealWeights st θ) st.mgr b ≤ wmc (inducedRealWeights st v) st.mgr b := by
  rcases exists_compiledScore_le_knight_replace hinv [((), b)]
    (fun w hw ↦ by simp only [List.mem_singleton] at hw; subst hw; exact hord)
    (fun _ ↦ 1) (st.knightVars.map Prod.fst) θ with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  rw [continuousRealWeights_replace_knightVars_eq] at hv
  simpa using hv

/-- Knightian-only hypercube lower bound for any compiled program `m : Imp g α` and linear score
`score : α → ℝ` (`§5`, `§5.2`), producing a Boolean vertex `v ∈ allValuations g`. -/
theorem exists_knightValuation_le_compiledScore {α : Type} {g : List KnightName}
    (m : Imp g α) (score : α → ℝ) (θ : KnightName → ℝ) :
    let (worlds, st) := compile m
    ∃ v ∈ allValuations g,
      (worlds.map fun w ↦ score w.1 * wmc (inducedRealWeights st v) st.mgr w.2).sum ≤
        (worlds.map fun w ↦ score w.1 * wmc (continuousRealWeights st θ) st.mgr w.2).sum := by
  dsimp only
  have hwf := compile_isOrderedBDD m
  dsimp only at hwf
  have hord : ∀ w ∈ (compile m).1,
      IsOrderedAbove (compile m).2.mgr hwf.1.validMgr 0 (compile m).2.nextVar w.2 := by
    intro w hw
    rcases (hwf.2 w hw).2 with ⟨hvm, hbdd⟩
    exact isOrderedAbove_of_isOrderedBDD hbdd
  rcases exists_knight_replace_le_compiledScore hwf.1 (compile m).1 hord score
    ((compile m).2.knightVars.map Prod.fst) θ with ⟨v0, hv0⟩
  rw [continuousRealWeights_replace_knightVars_eq] at hv0
  rcases exists_mem_allValuations_eqOn g v0 with ⟨v, hv_mem, hv_eq⟩
  refine ⟨v, hv_mem, ?_⟩
  have heq1 : ((compile m).1.map fun w ↦
        score w.1 * wmc (inducedRealWeights (compile m).2 v) (compile m).2.mgr w.2).sum =
      ((weightedOutcomes m v).map fun p ↦ p.2 * score p.1).sum := by
    have h := worlds_map_score_compile_eq m v score
    dsimp only at h
    simpa [mul_comm] using h
  have heq0 : ((compile m).1.map fun w ↦
        score w.1 * wmc (inducedRealWeights (compile m).2 v0) (compile m).2.mgr w.2).sum =
      ((weightedOutcomes m v0).map fun p ↦ p.2 * score p.1).sum := by
    have h := worlds_map_score_compile_eq m v0 score
    dsimp only at h
    simpa [mul_comm] using h
  rw [heq1]
  rw [heq0] at hv0
  rwa [weightedOutcomes_congr_on_grade m hv_eq]

/-- Knightian-only hypercube upper bound for any compiled program `m : Imp g α` and linear score
`score : α → ℝ` (`§5`, `§5.2`), producing a Boolean vertex `v ∈ allValuations g`. -/
theorem exists_compiledScore_le_knightValuation {α : Type} {g : List KnightName}
    (m : Imp g α) (score : α → ℝ) (θ : KnightName → ℝ) :
    let (worlds, st) := compile m
    ∃ v ∈ allValuations g,
      (worlds.map fun w ↦ score w.1 * wmc (continuousRealWeights st θ) st.mgr w.2).sum ≤
        (worlds.map fun w ↦ score w.1 * wmc (inducedRealWeights st v) st.mgr w.2).sum := by
  dsimp only
  have hwf := compile_isOrderedBDD m
  dsimp only at hwf
  have hord : ∀ w ∈ (compile m).1,
      IsOrderedAbove (compile m).2.mgr hwf.1.validMgr 0 (compile m).2.nextVar w.2 := by
    intro w hw
    rcases (hwf.2 w hw).2 with ⟨hvm, hbdd⟩
    exact isOrderedAbove_of_isOrderedBDD hbdd
  rcases exists_compiledScore_le_knight_replace hwf.1 (compile m).1 hord score
    ((compile m).2.knightVars.map Prod.fst) θ with ⟨v0, hv0⟩
  rw [continuousRealWeights_replace_knightVars_eq] at hv0
  rcases exists_mem_allValuations_eqOn g v0 with ⟨v, hv_mem, hv_eq⟩
  refine ⟨v, hv_mem, ?_⟩
  have heq1 : ((compile m).1.map fun w ↦
        score w.1 * wmc (inducedRealWeights (compile m).2 v) (compile m).2.mgr w.2).sum =
      ((weightedOutcomes m v).map fun p ↦ p.2 * score p.1).sum := by
    have h := worlds_map_score_compile_eq m v score
    dsimp only at h
    simpa [mul_comm] using h
  have heq0 : ((compile m).1.map fun w ↦
        score w.1 * wmc (inducedRealWeights (compile m).2 v0) (compile m).2.mgr w.2).sum =
      ((weightedOutcomes m v0).map fun p ↦ p.2 * score p.1).sum := by
    have h := worlds_map_score_compile_eq m v0 score
    dsimp only at h
    simpa [mul_comm] using h
  rw [heq1]
  rw [heq0] at hv0
  rwa [weightedOutcomes_congr_on_grade m hv_eq]

end Papers.arxiv_2607_20801
