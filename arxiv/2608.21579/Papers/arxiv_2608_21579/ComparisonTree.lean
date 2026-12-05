module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Shay Moran, Shlomo Moran,
   "Sorting from Counterexamples", arXiv:2608.21579 (v1), https://arxiv.org/abs/2608.21579.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2608_21579/README.md. -/

public import Papers.arxiv_2608_21579.QueryComplexity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Comparison-Tree Random-Branch and Condorcet-Cycle Lower-Bound Engines

Reusable lower-bound engines for Noga Alon, Shay Moran, and Shlomo Moran, *Sorting from
Counterexamples* (`arXiv:2608.21579v1`), under standard Lean axioms (`CompTree`,
`CompTree.exists_target_expectedQueryCount_ge`, `sum_hittingTime_ge`,
`condorcet_subset_lower_bound`).

## Source correspondence
* `main.tex` (lines 1580–1743, 2227–2235, 2324–2346).

## Formalization Notes
None. -/
public section
namespace Papers.arxiv_2608_21579
open MeasureTheory
open scoped ENNReal

/-! ### Binary comparison trees and truthful branch oracles -/

/-- Binary comparison tree over `Fin n` comparing distinct items `i ≠ j` at internal nodes. -/
inductive CompTree (n : ℕ) : Type where
  /-- Leaf labeled by a ranking `π : Equiv.Perm (Fin n)`. -/
  | leaf (π : Equiv.Perm (Fin n)) : CompTree n
  /-- Internal comparison node on `i ≠ j` with `left` (`i ≺ j`) and `right` (`j ≺ i`). -/
  | node (i j : Fin n) (hne : i ≠ j) (left right : CompTree n) : CompTree n

/-- Predicate asserting that every leaf of a comparison tree satisfies `P`. -/
def CompTree.AllLeaves {n : ℕ} (P : Equiv.Perm (Fin n) → Prop) : CompTree n → Prop
  | .leaf π => P π
  | .node _ _ _ left right => left.AllLeaves P ∧ right.AllLeaves P
@[simp] theorem CompTree.allLeaves_leaf {n : ℕ} (P : Equiv.Perm (Fin n) → Prop)
    (π : Equiv.Perm (Fin n)) : (CompTree.leaf π).AllLeaves P ↔ P π := by rfl
@[simp] theorem CompTree.allLeaves_node {n : ℕ} (P : Equiv.Perm (Fin n) → Prop) (i j : Fin n)
    (hne : i ≠ j) (l r : CompTree n) :
    (CompTree.node i j hne l r).AllLeaves P ↔ l.AllLeaves P ∧ r.AllLeaves P := by rfl
theorem CompTree.AllLeaves.mono {n : ℕ} {P Q : Equiv.Perm (Fin n) → Prop}
    (hPQ : ∀ π, P π → Q π) {T : CompTree n} (hT : T.AllLeaves P) : T.AllLeaves Q := by
  induction T with
  | leaf π => exact hPQ π hT
  | node _ _ _ _ _ ihl ihr => exact ⟨ihl hT.1, ihr hT.2⟩
/-- Consistency of a comparison tree with all internal item comparisons. -/
def CompTree.IsConsistent {n : ℕ} : CompTree n → Prop
  | .leaf _ => True
  | .node i j _ l r =>
      l.AllLeaves (Precedes · i j) ∧ r.AllLeaves (Precedes · j i) ∧
        l.IsConsistent ∧ r.IsConsistent
@[simp] theorem CompTree.isConsistent_leaf {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (CompTree.leaf π).IsConsistent := trivial
@[simp] theorem CompTree.isConsistent_node {n : ℕ} (i j : Fin n) (hne : i ≠ j)
    (l r : CompTree n) : (CompTree.node i j hne l r).IsConsistent ↔
      l.AllLeaves (Precedes · i j) ∧ r.AllLeaves (Precedes · j i) ∧
        l.IsConsistent ∧ r.IsConsistent := by rfl
/-- Minimum root-to-leaf depth of a comparison tree. -/
def CompTree.minDepth {n : ℕ} : CompTree n → ℕ
  | .leaf _ => 0
  | .node _ _ _ l r => 1 + min l.minDepth r.minDepth
/-- Maximum root-to-leaf depth of a comparison tree. -/
def CompTree.maxDepth {n : ℕ} : CompTree n → ℕ
  | .leaf _ => 0
  | .node _ _ _ l r => 1 + max l.maxDepth r.maxDepth
@[simp] theorem CompTree.minDepth_leaf {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (CompTree.leaf π).minDepth = 0 := by rfl
@[simp] theorem CompTree.minDepth_node {n : ℕ} (i j : Fin n) (hne : i ≠ j) (l r : CompTree n) :
    (CompTree.node i j hne l r).minDepth = 1 + min l.minDepth r.minDepth := by rfl
@[simp] theorem CompTree.maxDepth_leaf {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (CompTree.leaf π).maxDepth = 0 := by rfl
@[simp] theorem CompTree.maxDepth_node {n : ℕ} (i j : Fin n) (hne : i ≠ j) (l r : CompTree n) :
    (CompTree.node i j hne l r).maxDepth = 1 + max l.maxDepth r.maxDepth := by rfl
theorem CompTree.minDepth_le_maxDepth {n : ℕ} (T : CompTree n) : T.minDepth ≤ T.maxDepth := by
  induction T with
  | leaf _ => exact le_rfl
  | node _ _ _ _ _ ihl ihr => simp only [minDepth_node, maxDepth_node]; omega
/-- Leaf ranking reached along branch bit-vector `b` (`true` goes `left`, `false` `right`). -/
def CompTree.leafAt {n : ℕ} : (T : CompTree n) → (Fin T.maxDepth → Bool) → Equiv.Perm (Fin n)
  | .leaf π, _ => π
  | .node _ _ _ l r, b =>
      if b ⟨0, by simp⟩ then l.leafAt fun idx ↦ b ⟨idx.1 + 1, by simp; have := idx.2; omega⟩
      else r.leafAt fun idx ↦ b ⟨idx.1 + 1, by simp; have := idx.2; omega⟩
/-- Number of internal comparisons along the root-to-leaf path selected by `b`. -/
def CompTree.pathLength {n : ℕ} : (T : CompTree n) → (Fin T.maxDepth → Bool) → ℕ
  | .leaf _, _ => 0
  | .node _ _ _ l r, b =>
      if b ⟨0, by simp⟩ then
        1 + l.pathLength fun idx ↦ b ⟨idx.1 + 1, by simp; have := idx.2; omega⟩
      else 1 + r.pathLength fun idx ↦ b ⟨idx.1 + 1, by simp; have := idx.2; omega⟩
theorem CompTree.AllLeaves.leafAt {n : ℕ} {P : Equiv.Perm (Fin n) → Prop} {T : CompTree n}
    (hT : T.AllLeaves P) (b : Fin T.maxDepth → Bool) : P (T.leafAt b) := by
  induction T with
  | leaf _ => exact hT
  | node _ _ _ _ _ ihl ihr =>
    simp only [CompTree.leafAt]; split_ifs <;> [exact ihl hT.1 _; exact ihr hT.2 _]
theorem CompTree.minDepth_le_pathLength {n : ℕ} (T : CompTree n)
    (b : Fin T.maxDepth → Bool) : T.minDepth ≤ T.pathLength b := by
  induction T with
  | leaf _ => exact le_rfl
  | node _ _ _ _ _ ihl ihr =>
    have hl := ihl fun idx ↦ b ⟨idx.1 + 1, by simp; have := idx.2; omega⟩
    have hr := ihr fun idx ↦ b ⟨idx.1 + 1, by simp; have := idx.2; omega⟩
    simp only [minDepth_node, pathLength]; split_ifs <;> omega
theorem CompTree.pathLength_le_maxDepth {n : ℕ} (T : CompTree n)
    (b : Fin T.maxDepth → Bool) : T.pathLength b ≤ T.maxDepth := by
  induction T with
  | leaf _ => exact le_rfl
  | node _ _ _ _ _ ihl ihr =>
    have hl := ihl fun idx ↦ b ⟨idx.1 + 1, by simp; have := idx.2; omega⟩
    have hr := ihr fun idx ↦ b ⟨idx.1 + 1, by simp; have := idx.2; omega⟩
    simp only [maxDepth_node, pathLength]; split_ifs <;> omega
/-- First comparison along `b` violated by `π`, returning `some (d + 1, mkItemPair hne)` at
depth `d`, or `none` if `π` agrees with all branch comparisons. -/
noncomputable def CompTree.firstDisagreement {n : ℕ} :
    (T : CompTree n) → (Fin T.maxDepth → Bool) → Equiv.Perm (Fin n) → Option (ℕ × ItemPair n)
  | .leaf _, _, _ => none
  | .node i j hne l r, b, π => by classical
      exact if b ⟨0, by simp⟩ then
        if Precedes π i j then
          (l.firstDisagreement (fun idx ↦ b ⟨idx.1 + 1, by simp; have := idx.2; omega⟩) π).map
            fun x ↦ (x.1 + 1, x.2)
        else some (1, mkItemPair hne)
      else if Precedes π j i then
        (r.firstDisagreement (fun idx ↦ b ⟨idx.1 + 1, by simp; have := idx.2; omega⟩) π).map
          fun x ↦ (x.1 + 1, x.2)
      else some (1, mkItemPair hne)
private lemma firstDisagreement_truthful {n : ℕ} {T : CompTree n} (hT : T.IsConsistent)
    {b : Fin T.maxDepth → Bool} {π : Equiv.Perm (Fin n)} {d : ℕ} {p : ItemPair n}
    (hfd : T.firstDisagreement b π = some (d, p)) : IsTruthfulPair π (T.leafAt b) p := by classical
  induction T generalizing d with
  | leaf _ => simp [CompTree.firstDisagreement] at hfd
  | node i j hne l r ihl ihr =>
    simp only [CompTree.firstDisagreement] at hfd; split_ifs at hfd with hb hp hp'
    · obtain ⟨⟨_, q⟩, hq, hpair⟩ := Option.map_eq_some_iff.mp hfd
      obtain ⟨_, rfl⟩ := Prod.mk.inj hpair; simp only [CompTree.leafAt, hb, ↓reduceIte]
      exact ihl hT.2.2.1 hq
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hfd)
      simp only [CompTree.leafAt, hb, ↓reduceIte]
      have hleaf := hT.1.leafAt fun idx ↦ b ⟨idx.1 + 1, by simp; have := idx.2; omega⟩; simp_all
    · obtain ⟨⟨_, q⟩, hq, hpair⟩ := Option.map_eq_some_iff.mp hfd
      obtain ⟨_, rfl⟩ := Prod.mk.inj hpair; simp only [CompTree.leafAt, hb]; exact ihr hT.2.2.2 hq
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hfd); simp only [CompTree.leafAt, hb]
      have hleaf_not : ¬ Precedes (r.leafAt fun idx ↦
          b ⟨idx.1 + 1, by simp; have := idx.2; omega⟩) i j := precedes_asymm (hT.2.1.leafAt _)
      have hπij : Precedes π i j := (not_precedes_iff_of_ne hne.symm).mp hp'; simp_all
/-- Truthful (`0`-lie) oracle associated with branch `b` of comparison tree `T`. -/
noncomputable def CompTree.branchOracle {n : ℕ} (T : CompTree n)
    (b : Fin T.maxDepth → Bool) : CounterexampleOracle n := fun _ π ↦ by classical
  exact match T.firstDisagreement b π with
    | some dp => .counterexample dp.2
    | none => if h : π = T.leafAt b then .correct
        else .counterexample (exists_isTruthfulPair_of_ne h).choose
theorem CompTree.isAdmissibleOracle_branchOracle {n : ℕ} {T : CompTree n} (hT : T.IsConsistent)
    (k : ℕ) (b : Fin T.maxDepth → Bool) :
    IsAdmissibleOracle k (T.leafAt b) (T.branchOracle b) := by classical
  refine (isAdmissibleOracle_zero_of_truthful ?_ ?_).mono (Nat.zero_le k)
  · intro _ π hc; simp only [CompTree.branchOracle] at hc
    cases hfd : T.firstDisagreement b π with
    | some _ => simp [hfd] at hc
    | none => simp only [hfd] at hc; split_ifs at hc with h; exact h
  · intro _ π p hp; simp only [CompTree.branchOracle] at hp
    cases hfd : T.firstDisagreement b π with
    | some dp =>
      simp only [hfd] at hp; obtain rfl := OracleReply.counterexample.inj hp
      exact firstDisagreement_truthful hT (d := dp.1) hfd
    | none =>
      simp only [hfd] at hp; split_ifs at hp with h
      obtain rfl := OracleReply.counterexample.inj hp
      exact (exists_isTruthfulPair_of_ne h).choose_spec

/-! ### Memoryless guard simulation and random-branch lower bound -/

private lemma queryCountUpTo_pastQ_irrel {n : ℕ} (L : DetLearner n) {O : CounterexampleOracle n}
    (hmem : ∀ past π, O past π = O [] π) :
    ∀ (f : ℕ) (q₁ q₂ : List (Equiv.Perm (Fin n))) (cs : List (ItemPair n)),
      queryCountUpTo L O f q₁ cs = queryCountUpTo L O f q₂ cs
  | 0, _, _, _ => by simp
  | f + 1, q₁, q₂, cs => by
      simp only [queryCountUpTo_succ, hmem q₁, hmem q₂]; cases O [] (L cs) <;>
        [rfl; exact congrArg (Option.map (· + 1)) (queryCountUpTo_pastQ_irrel L hmem f _ _ _)]
private lemma queryCountUpTo_shift_cons {n : ℕ} (L₀ : DetLearner n) {O : CounterexampleOracle n}
    (hmem : ∀ past π, O past π = O [] π) (p₀ : ItemPair n) : ∀ (f : ℕ) (cs : List (ItemPair n)),
      queryCountUpTo L₀ O f [] (p₀ :: cs) = queryCountUpTo (fun c ↦ L₀ (p₀ :: c)) O f [] cs
  | 0, _ => by simp
  | f + 1, cs => by
      simp only [queryCountUpTo_succ]; cases O [] (L₀ (p₀ :: cs)) with
      | correct => rfl
      | counterexample p => dsimp only; rw [queryCountUpTo_pastQ_irrel L₀ hmem f _ [],
          queryCountUpTo_pastQ_irrel (fun c ↦ L₀ (p₀ :: c)) hmem f _ [],
          List.cons_append, queryCountUpTo_shift_cons L₀ hmem p₀ f (cs ++ [p])]
private lemma one_add_queryCount_of_first_counterexample {n : ℕ} (L₀ : DetLearner n)
    {O : CounterexampleOracle n} (hmem : ∀ past π, O past π = O [] π) {p₀ : ItemPair n}
    (h0 : O [] (L₀ []) = .counterexample p₀) :
    1 + queryCount (fun cs ↦ L₀ (p₀ :: cs)) O ≤ queryCount L₀ O := by
  rw [queryCount_def L₀ O]; refine le_iInf fun fuel ↦ ?_; cases fuel with
  | zero => simp
  | succ m =>
    simp only [queryCountUpTo_succ, h0, List.nil_append]
    rw [queryCountUpTo_pastQ_irrel L₀ hmem m _ [], show ([p₀] : List _) = p₀ :: [] from rfl,
      queryCountUpTo_shift_cons L₀ hmem p₀ m []]
    cases hq : queryCountUpTo (fun c ↦ L₀ (p₀ :: c)) O m [] [] with
    | none => simp
    | some q =>
      simp only [Option.map_some, queryCount_eq_of_queryCountUpTo hq]
      exact_mod_cast (Nat.add_comm 1 q).le
private noncomputable def nextValid {n : ℕ} (L₀ : DetLearner n) (P : Equiv.Perm (Fin n) → Prop)
    (p₀ : ItemPair n) (cs : List (ItemPair n)) : Option (List (ItemPair n)) := by classical
  exact if hex : ∃ m : ℕ, P (L₀ (cs ++ List.replicate m p₀)) then
    some (cs ++ List.replicate (Nat.find hex) p₀) else none
private lemma nat_find_eq {p : ℕ → Prop} (d₁ d₂ : DecidablePred p) (h₁ h₂ : ∃ m, p m) :
    @Nat.find p d₁ h₁ = @Nat.find p d₂ h₂ :=
  le_antisymm (@Nat.find_min' p d₁ h₁ _ (@Nat.find_spec p d₂ h₂))
    (@Nat.find_min' p d₂ h₂ _ (@Nat.find_spec p d₁ h₁))
private noncomputable def simHistory {n : ℕ} (L₀ : DetLearner n)
    (P : Equiv.Perm (Fin n) → Prop) (p₀ : ItemPair n) (cs' : List (ItemPair n)) :=
  cs'.foldl (fun acc q ↦ acc.bind fun cs ↦ nextValid L₀ P p₀ (cs ++ [q])) (nextValid L₀ P p₀ [])
private noncomputable def guardLearner {n : ℕ} (L₀ : DetLearner n)
    (P : Equiv.Perm (Fin n) → Prop) (p₀ : ItemPair n) : DetLearner n :=
  fun cs' ↦ match simHistory L₀ P p₀ cs' with | some cs => L₀ cs | none => 1
private lemma queryCountUpTo_fastForward {n : ℕ} (L₀ : DetLearner n)
    {O : CounterexampleOracle n} (hmem : ∀ past π, O past π = O [] π)
    {P : Equiv.Perm (Fin n) → Prop} {p₀ : ItemPair n}
    (hfalse : ∀ π, ¬ P π → O [] π = .counterexample p₀) :
    ∀ (m f : ℕ) (cs : List (ItemPair n)), (∀ r < m, ¬ P (L₀ (cs ++ List.replicate r p₀))) →
      queryCountUpTo L₀ O f [] cs =
        (queryCountUpTo L₀ O (f - m) [] (cs ++ List.replicate m p₀)).map (· + m)
  | 0, f, cs, _ => by
      simp only [Nat.sub_zero, List.replicate_zero, List.append_nil]
      cases queryCountUpTo L₀ O f [] cs <;> rfl
  | m + 1, 0, _, _ => by simp
  | m + 1, f + 1, cs, hnot => by
      have h0 : ¬ P (L₀ cs) := by simpa using hnot 0 (Nat.succ_pos m)
      simp only [queryCountUpTo_succ, hfalse _ h0]; rw [queryCountUpTo_pastQ_irrel L₀ hmem f _ []]
      have hnot' : ∀ r < m, ¬ P (L₀ ((cs ++ [p₀]) ++ List.replicate r p₀)) := fun r hr ↦ by
        simpa [List.append_assoc, List.replicate_succ] using hnot (r + 1) (Nat.succ_lt_succ hr)
      rw [queryCountUpTo_fastForward L₀ hmem hfalse m f (cs ++ [p₀]) hnot']
      simp [List.append_assoc, List.replicate_succ, Option.map_map, Function.comp_def,
        Nat.add_assoc]
private lemma queryCount_guardLearner_le {n : ℕ} (L₀ : DetLearner n)
    (P : Equiv.Perm (Fin n) → Prop) (p₀ : ItemPair n) {O O' : CounterexampleOracle n}
    (hmemO : ∀ past π, O past π = O [] π) (hmemO' : ∀ past π, O' past π = O' [] π)
    (hfalse : ∀ π, ¬ P π → O [] π = .counterexample p₀)
    (htrue : ∀ π, P π → O [] π = O' [] π) :
    queryCount (guardLearner L₀ P p₀) O' ≤ queryCount L₀ O := by classical
  have hstep : ∀ (fuel : ℕ) (cs cs' : List (ItemPair n)) (q : ℕ),
      simHistory L₀ P p₀ cs' = nextValid L₀ P p₀ cs → queryCountUpTo L₀ O fuel [] cs = some q →
      ∃ q' ≤ q, queryCountUpTo (guardLearner L₀ P p₀) O' q' [] cs' = some q' := by
    intro fuel; induction fuel using Nat.strong_induction_on with
    | ind fuel ih =>
      intro cs cs' q hsim hq
      have hex : ∃ m : ℕ, P (L₀ (cs ++ List.replicate m p₀)) := by
        by_contra hall; push Not at hall
        have hnone : ∀ k m : ℕ, queryCountUpTo L₀ O k [] (cs ++ List.replicate m p₀) = none := by
          intro k; induction k with
          | zero => intro _; simp
          | succ k ihk =>
            intro m; simp only [queryCountUpTo_succ, hfalse _ (hall m)]
            rw [queryCountUpTo_pastQ_irrel L₀ hmemO k _ [],
              show (cs ++ List.replicate m p₀) ++ [p₀] = cs ++ List.replicate (m + 1) p₀ by
                rw [List.append_assoc, ← List.replicate_succ'], ihk (m + 1)]; rfl
        have h0 := hnone fuel 0; simp [hq] at h0
      let m₀ := Nat.find hex; let cs_v := cs ++ List.replicate m₀ p₀
      have hnv : nextValid L₀ P p₀ cs = some cs_v := by
        simp only [nextValid, hex, ↓reduceDIte]
        exact congrArg (fun k ↦ some (cs ++ List.replicate k p₀)) (nat_find_eq _ _ _ _)
      rw [queryCountUpTo_fastForward L₀ hmemO hfalse m₀ fuel cs (fun r hr ↦ Nat.find_min hex hr),
        Option.map_eq_some_iff] at hq; obtain ⟨q₁, hq₁, rfl⟩ := hq
      have hf_pos := (queryCountUpTo_pos_and_le hq₁).1.trans (queryCountUpTo_pos_and_le hq₁).2
      obtain ⟨f₁, hf₁⟩ : ∃ f₁, fuel - m₀ = f₁ + 1 := ⟨fuel - m₀ - 1, by omega⟩
      rw [hf₁] at hq₁; change queryCountUpTo L₀ O (f₁ + 1) [] cs_v = some q₁ at hq₁
      have hgl : guardLearner L₀ P p₀ cs' = L₀ cs_v := by simp [guardLearner, hsim, hnv]
      rw [queryCountUpTo_succ, htrue _ (Nat.find_spec hex), ← hgl] at hq₁
      cases hO' : O' [] (guardLearner L₀ P p₀ cs') with
      | correct =>
        rw [hO'] at hq₁; obtain rfl := Option.some.inj hq₁
        exact ⟨1, by omega, by simp [queryCountUpTo_succ, hO']⟩
      | counterexample r_pair =>
        rw [hO'] at hq₁; dsimp only at hq₁
        rw [queryCountUpTo_pastQ_irrel L₀ hmemO f₁ _ [], Option.map_eq_some_iff] at hq₁
        obtain ⟨q₂, hq₂, rfl⟩ := hq₁
        have hsim' : simHistory L₀ P p₀ (cs' ++ [r_pair]) =
            nextValid L₀ P p₀ (cs_v ++ [r_pair]) := by
          rw [simHistory, List.foldl_append, List.foldl_cons, List.foldl_nil]
          change (simHistory L₀ P p₀ cs').bind _ = _; rw [hsim, hnv]; rfl
        obtain ⟨q', hq'le, hq'⟩ := ih f₁ (by omega) _ _ q₂ hsim' hq₂
        refine ⟨q' + 1, by omega, ?_⟩; simp only [queryCountUpTo_succ, hO']
        rw [queryCountUpTo_pastQ_irrel _ hmemO' q' _ [], hq']; rfl
  rw [queryCount_def L₀ O]; refine le_iInf fun fuel ↦ ?_
  cases hq : queryCountUpTo L₀ O fuel [] [] with
  | none => simp
  | some q =>
    dsimp only; obtain ⟨q', hq'le, hq'⟩ := hstep fuel [] [] q rfl hq
    rw [queryCount_eq_of_queryCountUpTo hq']; exact_mod_cast hq'le
private def nodeBoolEquiv {n : ℕ} (i j : Fin n) (hne : i ≠ j) (l r : CompTree n) :
    (Fin (CompTree.node i j hne l r).maxDepth → Bool) ≃
      Bool × (Fin (max l.maxDepth r.maxDepth) → Bool) where
  toFun b := (b ⟨0, by simp⟩, fun idx ↦ b ⟨idx.1 + 1, by simp; have := idx.2; omega⟩)
  invFun bw idx := if h : idx.1 = 0 then bw.1
    else bw.2 ⟨idx.1 - 1, by have := idx.2; simp at this; omega⟩
  left_inv b := by ext idx; dsimp; split_ifs with h <;> (congr 1; ext; dsimp; omega)
  right_inv bw := by rcases bw with ⟨_, _⟩; ext idx <;> simp
private lemma nodeBoolEquiv_symm_zero {n : ℕ} (i j : Fin n) (hne : i ≠ j) (l r : CompTree n)
    (bit : Bool) (w : Fin (max l.maxDepth r.maxDepth) → Bool)
    (h0 : 0 < (CompTree.node i j hne l r).maxDepth) :
    (nodeBoolEquiv i j hne l r).symm (bit, w) ⟨0, h0⟩ = bit := rfl
private lemma nodeBoolEquiv_symm_succ {n : ℕ} (i j : Fin n) (hne : i ≠ j) (l r : CompTree n)
    (bit : Bool) (w : Fin (max l.maxDepth r.maxDepth) → Bool) (k : ℕ)
    (hk : k + 1 < (CompTree.node i j hne l r).maxDepth) :
    (nodeBoolEquiv i j hne l r).symm (bit, w) ⟨k + 1, hk⟩ =
      w ⟨k, by simp at hk; omega⟩ := by simp [nodeBoolEquiv]
private def splitBoolEquiv {m K : ℕ} (hm : m ≤ K) :
    (Fin K → Bool) ≃ (Fin m → Bool) × (Fin (K - m) → Bool) where
  toFun b := (fun i ↦ b ⟨i.1, lt_of_lt_of_le i.2 hm⟩, fun j ↦ b ⟨m + j.1, by have := j.2; omega⟩)
  invFun vw idx := if h : idx.1 < m then vw.1 ⟨idx.1, h⟩
    else vw.2 ⟨idx.1 - m, by have := idx.2; omega⟩
  left_inv b := by ext idx; dsimp; split_ifs with h <;> [rfl; (congr 1; ext; dsimp; omega)]
  right_inv vw := by
    rcases vw with ⟨_, _⟩; ext i <;> dsimp
    · split_ifs with h <;> [rfl; exact (h i.2).elim]
    · split_ifs with h <;> [omega; (congr 1; ext; dsimp; omega)]
private lemma sum_proj_ennreal {a B : ℕ} (hab : a ≤ B) (g : (Fin a → Bool) → ℝ≥0∞) :
    (∑ w : Fin B → Bool, g (fun idx ↦ w ⟨idx.1, lt_of_lt_of_le idx.2 hab⟩)) =
      (2 : ℝ≥0∞) ^ (B - a) * ∑ v : Fin a → Bool, g v := by
  rw [← (splitBoolEquiv hab).symm.sum_comp, Fintype.sum_prod_type]
  have h1 : ∀ (u : Fin a → Bool) (w : Fin (B - a) → Bool), (fun idx : Fin a ↦
      (splitBoolEquiv hab).symm (u, w) ⟨idx.1, lt_of_lt_of_le idx.2 hab⟩) = u :=
    fun u w ↦ by ext idx; simp [splitBoolEquiv, idx.2]
  simp [h1, mul_comm, Finset.mul_sum]
private lemma subtree_sum_bound {n M : ℕ} (sub : CompTree n) (hsub : sub.maxDepth ≤ M)
    (ih : ∀ L : DetLearner n, (sub.minDepth : ℝ≥0∞) * (2 : ℝ≥0∞) ^ sub.maxDepth ≤
      2 * ∑ c : Fin sub.maxDepth → Bool, queryCount L (sub.branchOracle c))
    (P : Equiv.Perm (Fin n) → Prop) (p₀ : ItemPair n)
    (Os : (Fin M → Bool) → CounterexampleOracle n) (hmem : ∀ w past π, Os w past π = Os w [] π)
    (hfalse : ∀ w π, ¬ P π → Os w [] π = .counterexample p₀)
    (htrue : ∀ w π, P π → Os w [] π =
      sub.branchOracle (fun idx ↦ w ⟨idx.1, lt_of_lt_of_le idx.2 hsub⟩) [] π) :
    (∀ L_a : DetLearner n,
      (sub.minDepth : ℝ≥0∞) * (2 : ℝ≥0∞) ^ M ≤ 2 * ∑ w : Fin M → Bool, queryCount L_a (Os w)) ∧
    (∀ L_a : DetLearner n, ¬ P (L_a []) →
      2 * (2 : ℝ≥0∞) ^ M + (sub.minDepth : ℝ≥0∞) * (2 : ℝ≥0∞) ^ M ≤
        2 * ∑ w : Fin M → Bool, queryCount L_a (Os w)) := by
  have hbase : ∀ L_a : DetLearner n,
      (sub.minDepth : ℝ≥0∞) * (2 : ℝ≥0∞) ^ M ≤ 2 * ∑ w : Fin M → Bool, queryCount L_a (Os w) := by
    intro L_a; let Lg := guardLearner L_a P p₀
    have hpt : ∀ w : Fin M → Bool,
        queryCount Lg (sub.branchOracle (fun idx ↦ w ⟨idx.1, lt_of_lt_of_le idx.2 hsub⟩)) ≤
          queryCount L_a (Os w) := fun w ↦
      queryCount_guardLearner_le L_a P p₀ (hmem w) (fun _ _ ↦ rfl) (hfalse w) (htrue w)
    have hpow : (2 : ℝ≥0∞) ^ (M - sub.maxDepth) * (2 : ℝ≥0∞) ^ sub.maxDepth = (2 : ℝ≥0∞) ^ M := by
      rw [← pow_add, Nat.sub_add_cancel hsub]
    calc (sub.minDepth : ℝ≥0∞) * (2 : ℝ≥0∞) ^ M
      _ = (2 : ℝ≥0∞) ^ (M - sub.maxDepth) *
            ((sub.minDepth : ℝ≥0∞) * (2 : ℝ≥0∞) ^ sub.maxDepth) := by rw [← hpow]; ring
      _ ≤ (2 : ℝ≥0∞) ^ (M - sub.maxDepth) *
            (2 * ∑ c : Fin sub.maxDepth → Bool, queryCount Lg (sub.branchOracle c)) :=
          mul_le_mul_of_nonneg_left (ih Lg) zero_le
      _ = 2 * ∑ w : Fin M → Bool, queryCount Lg
            (sub.branchOracle (fun idx ↦ w ⟨idx.1, lt_of_lt_of_le idx.2 hsub⟩)) := by
          rw [sum_proj_ennreal hsub (fun c ↦ queryCount Lg (sub.branchOracle c))]; ring
      _ ≤ 2 * ∑ w : Fin M → Bool, queryCount L_a (Os w) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ hpt w) zero_le
  refine ⟨hbase, fun L_a hnot0 ↦ ?_⟩; let L₁ : DetLearner n := fun cs ↦ L_a (p₀ :: cs)
  have hwaste : ∀ w : Fin M → Bool, 1 + queryCount L₁ (Os w) ≤ queryCount L_a (Os w) := fun w ↦
    one_add_queryCount_of_first_counterexample L_a (hmem w) (hfalse w _ hnot0)
  calc 2 * (2 : ℝ≥0∞) ^ M + (sub.minDepth : ℝ≥0∞) * (2 : ℝ≥0∞) ^ M
    _ ≤ 2 * (2 : ℝ≥0∞) ^ M + 2 * ∑ w : Fin M → Bool, queryCount L₁ (Os w) :=
        add_le_add le_rfl (hbase L₁)
    _ = 2 * ∑ w : Fin M → Bool, (1 + queryCount L₁ (Os w)) := by
        simp [Finset.sum_add_distrib, mul_add]
    _ ≤ 2 * ∑ w : Fin M → Bool, queryCount L_a (Os w) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ hwaste w) zero_le
theorem CompTree.minDepth_mul_two_pow_le_two_mul_sum_queryCount {n : ℕ} (T : CompTree n)
    (L₀ : DetLearner n) : (T.minDepth : ℝ≥0∞) * (2 : ℝ≥0∞) ^ T.maxDepth ≤
      2 * ∑ b : Fin T.maxDepth → Bool, queryCount L₀ (T.branchOracle b) := by classical
  induction T generalizing L₀ with
  | leaf _ => simp
  | node i j hne l r ihl ihr =>
    let e := nodeBoolEquiv i j hne l r
    have hL := subtree_sum_bound l (le_max_left _ _) ihl (Precedes · i j) (mkItemPair hne)
      (fun w ↦ (CompTree.node i j hne l r).branchOracle (e.symm (true, w))) (fun _ _ _ ↦ rfl)
      (fun w π hnot ↦ by
        simp only [e, CompTree.branchOracle, CompTree.firstDisagreement, nodeBoolEquiv_symm_zero,
          ↓reduceIte]; rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim])
      (fun w π hp ↦ by
        have hleaf : (CompTree.node i j hne l r).leafAt (e.symm (true, w)) =
            l.leafAt (fun idx ↦ w ⟨idx.1, lt_of_lt_of_le idx.2 (le_max_left _ _)⟩) := by
          simp [e, CompTree.leafAt, nodeBoolEquiv_symm_zero, nodeBoolEquiv_symm_succ]
        simp only [CompTree.branchOracle, hleaf, e, CompTree.firstDisagreement,
          nodeBoolEquiv_symm_zero, ↓reduceIte, hp, nodeBoolEquiv_symm_succ]
        cases l.firstDisagreement _ π <;> simp)
    have hR := subtree_sum_bound r (le_max_right _ _) ihr (Precedes · j i) (mkItemPair hne)
      (fun w ↦ (CompTree.node i j hne l r).branchOracle (e.symm (false, w))) (fun _ _ _ ↦ rfl)
      (fun w π hnot ↦ by
        simp only [e, CompTree.branchOracle, CompTree.firstDisagreement, nodeBoolEquiv_symm_zero,
          Bool.false_eq_true, ↓reduceIte]; rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim])
      (fun w π hp ↦ by
        have hleaf : (CompTree.node i j hne l r).leafAt (e.symm (false, w)) =
            r.leafAt (fun idx ↦ w ⟨idx.1, lt_of_lt_of_le idx.2 (le_max_right _ _)⟩) := by
          simp [e, CompTree.leafAt, nodeBoolEquiv_symm_zero, nodeBoolEquiv_symm_succ]
        simp only [CompTree.branchOracle, hleaf, e, CompTree.firstDisagreement,
          nodeBoolEquiv_symm_zero, Bool.false_eq_true, ↓reduceIte, hp, nodeBoolEquiv_symm_succ]
        cases r.firstDisagreement _ π <;> simp)
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, mul_add]
    set M := max l.maxDepth r.maxDepth
    have hlhs_le : ((CompTree.node i j hne l r).minDepth : ℝ≥0∞) *
        (2 : ℝ≥0∞) ^ (CompTree.node i j hne l r).maxDepth ≤
        ((l.minDepth : ℝ≥0∞) + (r.minDepth : ℝ≥0∞) + 2) * (2 : ℝ≥0∞) ^ M := by
      simp only [CompTree.minDepth_node, CompTree.maxDepth_node, pow_add, pow_one]
      have hcoef : (2 : ℝ≥0∞) * ((1 + min l.minDepth r.minDepth : ℕ) : ℝ≥0∞) ≤
          (l.minDepth : ℝ≥0∞) + (r.minDepth : ℝ≥0∞) + 2 := by
        exact_mod_cast (show 2 * (1 + min l.minDepth r.minDepth) ≤
          l.minDepth + r.minDepth + 2 by omega)
      calc (((1 + min l.minDepth r.minDepth : ℕ) : ℝ≥0∞) * (2 * (2 : ℝ≥0∞) ^ M))
        _ = (2 * ((1 + min l.minDepth r.minDepth : ℕ) : ℝ≥0∞)) * (2 : ℝ≥0∞) ^ M := by ring
        _ ≤ ((l.minDepth : ℝ≥0∞) + (r.minDepth : ℝ≥0∞) + 2) * (2 : ℝ≥0∞) ^ M := by gcongr
    refine hlhs_le.trans ?_; rcases precedes_total_of_ne (L₀ []) hne with hpij | hpji
    · exact (by ring : ((l.minDepth : ℝ≥0∞) + (r.minDepth : ℝ≥0∞) + 2) * (2 : ℝ≥0∞) ^ M =
        (l.minDepth : ℝ≥0∞) * (2 : ℝ≥0∞) ^ M +
          (2 * (2 : ℝ≥0∞) ^ M + (r.minDepth : ℝ≥0∞) * (2 : ℝ≥0∞) ^ M)).trans_le
        (add_le_add (hL.1 L₀) (hR.2 L₀ (precedes_asymm hpij)))
    · exact (by ring : ((l.minDepth : ℝ≥0∞) + (r.minDepth : ℝ≥0∞) + 2) * (2 : ℝ≥0∞) ^ M =
        (2 * (2 : ℝ≥0∞) ^ M + (l.minDepth : ℝ≥0∞) * (2 : ℝ≥0∞) ^ M) +
          (r.minDepth : ℝ≥0∞) * (2 : ℝ≥0∞) ^ M).trans_le
        (add_le_add (hL.2 L₀ (precedes_asymm hpji)) (hR.1 L₀))
private lemma ennreal_le_of_mul_le_mul_left {a b c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (h : c * a ≤ c * b) : a ≤ b := by
  have h' := mul_le_mul_of_nonneg_left h (zero_le : 0 ≤ c⁻¹)
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul] at h'
private lemma exists_index_expectedQueryCount_ge {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : Ω → DetLearner n} (hL : IsMeasurableLearner L) (O : ι → CounterexampleOracle n) (B : ℝ)
    (hdet : ∀ L₀ : DetLearner n,
      (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal B ≤ ∑ i : ι, queryCount L₀ (O i)) :
    ∃ i : ι, ENNReal.ofReal B ≤ expectedQueryCount μ L (O i) := by classical
  have hint : (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal B ≤
      ∑ i : ι, expectedQueryCount μ L (O i) := by
    simp_rw [expectedQueryCount_def]; calc (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal B
      _ = ∫⁻ _ω : Ω, (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal B ∂μ := by simp
      _ ≤ ∫⁻ ω : Ω, ∑ i : ι, queryCount (L ω) (O i) ∂μ := lintegral_mono fun ω ↦ hdet (L ω)
      _ = ∑ i : ι, ∫⁻ ω : Ω, queryCount (L ω) (O i) ∂μ :=
          lintegral_finsetSum Finset.univ fun i _ ↦ hL.measurable_queryCount (O i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun i : ι ↦ expectedQueryCount μ L (O i)) Finset.univ_nonempty
  have hsum := (Finset.sum_le_sum fun i hi ↦ hi₀ i hi).trans_eq
    (by simp : ∑ _i : ι, expectedQueryCount μ L (O i₀) =
      (Fintype.card ι : ℝ≥0∞) * expectedQueryCount μ L (O i₀))
  have hc0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact ⟨i₀, ennreal_le_of_mul_le_mul_left hc0 (ENNReal.natCast_ne_top _) (hint.trans hsum)⟩
theorem CompTree.exists_target_expectedQueryCount_ge {n : ℕ} {H : Set (Equiv.Perm (Fin n))}
    {T : CompTree n} (hT : T.IsConsistent) (hH : T.AllLeaves (· ∈ H)) (k : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : Ω → DetLearner n} (hL : IsMeasurableLearner L) :
    ∃ target ∈ H, ∃ O : CounterexampleOracle n, IsAdmissibleOracle k target O ∧
      ENNReal.ofReal ((T.minDepth : ℝ) / 2) ≤ expectedQueryCount μ L O := by
  obtain ⟨b₀, hb₀⟩ := exists_index_expectedQueryCount_ge μ hL T.branchOracle
    ((T.minDepth : ℝ) / 2) fun L₀ ↦ by
      have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal ((T.minDepth : ℝ) / 2) = (T.minDepth : ℝ≥0∞) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.ofReal_natCast]
      have htwo : 2 * ((Fintype.card (Fin T.maxDepth → Bool) : ℝ≥0∞) *
          ENNReal.ofReal ((T.minDepth : ℝ) / 2)) =
          (T.minDepth : ℝ≥0∞) * (2 : ℝ≥0∞) ^ T.maxDepth := by
        simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
          Nat.cast_ofNat]
        exact (by ring : 2 * ((2 : ℝ≥0∞) ^ T.maxDepth * ENNReal.ofReal ((T.minDepth : ℝ) / 2)) =
          (2 * ENNReal.ofReal ((T.minDepth : ℝ) / 2)) * (2 : ℝ≥0∞) ^ T.maxDepth).trans (by rw [h2])
      exact ennreal_le_of_mul_le_mul_left (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)
        (htwo.trans_le (T.minDepth_mul_two_pow_le_two_mul_sum_queryCount L₀))
  exact ⟨T.leafAt b₀, hH.leafAt b₀, T.branchOracle b₀,
    T.isAdmissibleOracle_branchOracle hT k b₀, hb₀⟩

/-! ### Condorcet-cycle hitting-time coupling on an `m`-item subset -/

/-- Cyclic successor `(s + 1) mod m` in `Fin m` for `2 ≤ m`. -/
def nextMod (m : ℕ) (hm : 2 ≤ m) (s : Fin m) : Fin m := ⟨(s.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
theorem nextMod_def (m : ℕ) (hm : 2 ≤ m) (s : Fin m) :
    nextMod m hm s = ⟨(s.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by rfl
@[simp] theorem val_nextMod (m : ℕ) (hm : 2 ≤ m) (s : Fin m) :
    (nextMod m hm s).1 = (s.1 + 1) % m := by rfl
theorem ne_nextMod {m : ℕ} (hm : 2 ≤ m) (s : Fin m) : s ≠ nextMod m hm s := by
  intro h; have hv : s.1 = (s.1 + 1) % m := congrArg Fin.val h
  by_cases hs : s.1 + 1 < m <;>
    [rw [Nat.mod_eq_of_lt hs] at hv; rw [show s.1 + 1 = m by omega, Nat.mod_self] at hv] <;> omega
theorem exists_precedes_nextMod {n m : ℕ} (ι : Fin m ↪ Fin n) (hm : 2 ≤ m)
    (π : Equiv.Perm (Fin n)) : ∃ s : Fin m, Precedes π (ι (nextMod m hm s)) (ι s) := by
  by_contra hall; push Not at hall
  have hfwd : ∀ s : Fin m, Precedes π (ι s) (ι (nextMod m hm s)) := fun s ↦
    (not_precedes_iff_of_ne (ι.injective.ne (ne_nextMod hm s)).symm).mp (hall s)
  have hchain : ∀ (j : ℕ), 1 ≤ j → (hjm : j < m) → Precedes π (ι ⟨0, by omega⟩) (ι ⟨j, hjm⟩) := by
    intro j hj1 hjm; induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj0 : j = 0
      · subst hj0; have hm0 : nextMod m hm ⟨0, by omega⟩ = ⟨1, hjm⟩ := by
          ext; simp [Nat.mod_eq_of_lt hjm]
        simpa [hm0] using hfwd ⟨0, by omega⟩
      · have hmj : nextMod m hm ⟨j, by omega⟩ = ⟨j + 1, hjm⟩ := by
          ext; simp [Nat.mod_eq_of_lt hjm]
        exact precedes_trans (ih (by omega) (by omega)) (hmj ▸ hfwd ⟨j, by omega⟩)
  have hm1 : nextMod m hm ⟨m - 1, by omega⟩ = ⟨0, by omega⟩ := by
    ext; simp [show m - 1 + 1 = m by omega]
  exact precedes_irrefl π (ι ⟨0, by omega⟩)
    (precedes_trans (hchain (m - 1) (by omega) (by omega)) (hm1 ▸ hfwd ⟨m - 1, by omega⟩))
/-- Smallest index `s : Fin m` of a directed cycle edge reversed by `π`. -/
noncomputable def firstViolatedCycleIdx {n m : ℕ} (ι : Fin m ↪ Fin n) (hm : 2 ≤ m)
    (π : Equiv.Perm (Fin n)) : Fin m := by classical
  refine (Finset.univ.filter fun s : Fin m ↦ Precedes π (ι (nextMod m hm s)) (ι s)).min' ?_
  exact let ⟨s, hs⟩ := exists_precedes_nextMod ι hm π; ⟨s, Finset.mem_filter.mpr ⟨by simp, hs⟩⟩
theorem precedes_firstViolatedCycleIdx {n m : ℕ} (ι : Fin m ↪ Fin n) (hm : 2 ≤ m)
    (π : Equiv.Perm (Fin n)) : Precedes π (ι (nextMod m hm (firstViolatedCycleIdx ι hm π)))
      (ι (firstViolatedCycleIdx ι hm π)) := by classical
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun s : Fin m ↦ Precedes π (ι (nextMod m hm s)) (ι s))
    (let ⟨s, hs⟩ := exists_precedes_nextMod ι hm π
     ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩))).2
/-- Unordered item pair `{ι s, ι (nextMod m hm s)}` corresponding to the `s`-th cycle edge. -/
def cyclePair {n m : ℕ} (ι : Fin m ↪ Fin n) (hm : 2 ≤ m) (s : Fin m) : ItemPair n :=
  mkItemPair (ι.injective.ne (ne_nextMod hm s))
theorem cyclePair_def {n m : ℕ} (ι : Fin m ↪ Fin n) (hm : 2 ≤ m) (s : Fin m) :
    cyclePair ι hm s = mkItemPair (ι.injective.ne (ne_nextMod hm s)) := by rfl
private lemma isTruthfulPair_cyclePair_of_ne {n m : ℕ} {ι : Fin m ↪ Fin n} {hm : 2 ≤ m}
    {σ : Fin m → Equiv.Perm (Fin n)}
    (hCyc : ∀ r s : Fin m, r ≠ s → Precedes (σ r) (ι s) (ι (nextMod m hm s)))
    {π : Equiv.Perm (Fin n)} {R : Fin m} (hne : firstViolatedCycleIdx ι hm π ≠ R) :
    IsTruthfulPair π (σ R) (cyclePair ι hm (firstViolatedCycleIdx ι hm π)) := by
  set s := firstViolatedCycleIdx ι hm π
  rw [cyclePair_def, isTruthfulPair_iff, agreesOnPair_mkItemPair]
  exact fun h ↦ precedes_asymm (precedes_firstViolatedCycleIdx ι hm π) (h.mpr (hCyc R s hne.symm))
/-- Target-independent reference counterexample trajectory against deterministic learner `L₀`. -/
noncomputable def refHistory {n m : ℕ} (L₀ : DetLearner n) (ι : Fin m ↪ Fin n) (hm : 2 ≤ m) :
    ℕ → List (ItemPair n)
  | 0 => []
  | t + 1 =>
      let cs := refHistory L₀ ι hm t; cs ++ [cyclePair ι hm (firstViolatedCycleIdx ι hm (L₀ cs))]
@[simp] theorem refHistory_zero {n m : ℕ} (L₀ : DetLearner n) (ι : Fin m ↪ Fin n) (hm : 2 ≤ m) :
    refHistory L₀ ι hm 0 = [] := by rfl
@[simp] theorem refHistory_succ {n m : ℕ} (L₀ : DetLearner n) (ι : Fin m ↪ Fin n) (hm : 2 ≤ m)
    (t : ℕ) : refHistory L₀ ι hm (t + 1) = refHistory L₀ ι hm t ++
      [cyclePair ι hm (firstViolatedCycleIdx ι hm (L₀ (refHistory L₀ ι hm t)))] := by rfl
/-- Cycle-edge index in `Fin m` returned on round `t` (0-indexed) of the reference trajectory. -/
noncomputable def refEdgeSeq {n m : ℕ} (L₀ : DetLearner n) (ι : Fin m ↪ Fin n) (hm : 2 ≤ m)
    (t : ℕ) : Fin m := firstViolatedCycleIdx ι hm (L₀ (refHistory L₀ ι hm t))
theorem refEdgeSeq_def {n m : ℕ} (L₀ : DetLearner n) (ι : Fin m ↪ Fin n) (hm : 2 ≤ m) :
    refEdgeSeq L₀ ι hm = fun t ↦ firstViolatedCycleIdx ι hm (L₀ (refHistory L₀ ι hm t)) := by rfl
@[simp] theorem refEdgeSeq_apply {n m : ℕ} (L₀ : DetLearner n) (ι : Fin m ↪ Fin n) (hm : 2 ≤ m)
    (t : ℕ) :
    refEdgeSeq L₀ ι hm t = firstViolatedCycleIdx ι hm (L₀ (refHistory L₀ ι hm t)) := by rfl
/-- Round `t + 1` on which cycle edge `r` is returned for the `(k + 1)`-st time (`⊤` if never). -/
noncomputable def hittingTime {n m : ℕ} (L₀ : DetLearner n) (ι : Fin m ↪ Fin n) (hm : 2 ≤ m)
    (k : ℕ) (r : Fin m) : ℝ≥0∞ := ⨅ (t : {t : ℕ //
      k + 1 ≤ ((Finset.range (t + 1)).filter fun u ↦ refEdgeSeq L₀ ι hm u = r).card}),
    ((t.1 + 1 : ℕ) : ℝ≥0∞)
theorem hittingTime_def {n m : ℕ} (L₀ : DetLearner n) (ι : Fin m ↪ Fin n) (hm : 2 ≤ m)
    (k : ℕ) (r : Fin m) : hittingTime L₀ ι hm k r = ⨅ (t : {t : ℕ //
        k + 1 ≤ ((Finset.range (t + 1)).filter fun u ↦ refEdgeSeq L₀ ι hm u = r).card}),
      ((t.1 + 1 : ℕ) : ℝ≥0∞) := by rfl
private lemma two_mul_sum_range_add_one (m : ℕ) :
    2 * ∑ i ∈ Finset.range m, (i + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
theorem sum_hittingTime_ge {n m : ℕ} (L₀ : DetLearner n) (ι : Fin m ↪ Fin n)
    (hm : 2 ≤ m) (k : ℕ) : ENNReal.ofReal ((m : ℝ) * ((m : ℝ) + 1) * ((k : ℝ) + 1) / 2) ≤
      ∑ r : Fin m, hittingTime L₀ ι hm k r := by classical
  by_cases hall : ∀ r : Fin m, ∃ t : ℕ,
      k + 1 ≤ ((Finset.range (t + 1)).filter fun u ↦ refEdgeSeq L₀ ι hm u = r).card
  · let tFun : Fin m → ℕ := fun r ↦ Nat.find (hall r); let τ : Fin m → ℕ := fun r ↦ tFun r + 1
    have hhit_eq : ∀ r : Fin m, hittingTime L₀ ι hm k r = (τ r : ℝ≥0∞) := fun r ↦
      le_antisymm (iInf_le_of_le ⟨tFun r, Nat.find_spec (hall r)⟩ le_rfl)
        (le_iInf fun t ↦ by exact_mod_cast Nat.succ_le_succ (Nat.find_min' (hall r) t.2))
    let ρ : Equiv.Perm (Fin m) := Tuple.sort τ; have hmono := Tuple.monotone_sort τ
    have hord : ∀ j : Fin m, (j.1 + 1) * (k + 1) ≤ τ (ρ j) := by
      intro j; let Sj : Finset (Fin m) := (Finset.Iic j).map ρ.toEmbedding
      have hdisj : (Sj : Set (Fin m)).PairwiseDisjoint fun r ↦
          (Finset.range (τ (ρ j))).filter fun u ↦ refEdgeSeq L₀ ι hm u = r :=
        fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
      calc (j.1 + 1) * (k + 1) = ∑ _r ∈ Sj, (k + 1) := by simp [Sj]
        _ ≤ ∑ r ∈ Sj,
              ((Finset.range (τ (ρ j))).filter fun u ↦ refEdgeSeq L₀ ι hm u = r).card := by
            refine Finset.sum_le_sum fun r hr ↦ ?_; obtain ⟨i, hi_le, rfl⟩ := Finset.mem_map.mp hr
            exact (Nat.find_spec (hall (ρ i))).trans (Finset.card_le_card
              (Finset.filter_subset_filter _
                (Finset.range_mono (hmono (Finset.mem_Iic.mp hi_le)))))
        _ = (Sj.biUnion fun r ↦
              (Finset.range (τ (ρ j))).filter fun u ↦ refEdgeSeq L₀ ι hm u = r).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ (Finset.range (τ (ρ j))).card := Finset.card_le_card fun u hu ↦ by
            obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp hu; exact (Finset.mem_filter.mp hmem).1
        _ = τ (ρ j) := Finset.card_range _
    have hnat_sum : m * (m + 1) * (k + 1) ≤ 2 * ∑ r : Fin m, τ r := by
      calc m * (m + 1) * (k + 1)
        _ = (2 * ∑ i ∈ Finset.range m, (i + 1)) * (k + 1) := by rw [two_mul_sum_range_add_one]
        _ = 2 * ∑ j : Fin m, (j.1 + 1) * (k + 1) := by
            rw [← Fin.sum_univ_eq_sum_range (· + 1) m, mul_assoc, Finset.sum_mul, Finset.mul_sum]
        _ ≤ 2 * ∑ j : Fin m, τ (ρ j) := by gcongr with j; exact hord j
        _ = 2 * ∑ r : Fin m, τ r := by rw [Equiv.sum_comp ρ τ]
    have hreal : (m : ℝ) * ((m : ℝ) + 1) * ((k : ℝ) + 1) / 2 ≤ ((∑ r : Fin m, τ r : ℕ) : ℝ) := by
      have hcast : ((m * (m + 1) * (k + 1) : ℕ) : ℝ) ≤ ((2 * ∑ r : Fin m, τ r : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat_sum
      push_cast at hcast ⊢; linarith
    calc ENNReal.ofReal ((m : ℝ) * ((m : ℝ) + 1) * ((k : ℝ) + 1) / 2)
      _ ≤ ENNReal.ofReal ((∑ r : Fin m, τ r : ℕ) : ℝ) := ENNReal.ofReal_le_ofReal hreal
      _ = ((∑ r : Fin m, τ r : ℕ) : ℝ≥0∞) := ENNReal.ofReal_natCast _
      _ = ∑ r : Fin m, hittingTime L₀ ι hm k r := by simp [Nat.cast_sum, hhit_eq]
  · push Not at hall; obtain ⟨r₀, hr₀⟩ := hall; have : IsEmpty {t : ℕ //
        k + 1 ≤ ((Finset.range (t + 1)).filter fun u ↦ refEdgeSeq L₀ ι hm u = r₀).card} :=
      ⟨fun t ↦ not_le_of_gt (hr₀ t.1) t.2⟩
    have htop : hittingTime L₀ ι hm k r₀ = ⊤ := by simp [hittingTime]
    exact le_top.trans_eq (top_unique
      (htop ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ r₀))).symm
/-- Adaptive `k`-lie counterexample oracle for target `σ R`. -/
noncomputable def condorcetOracle {n m : ℕ} (ι : Fin m ↪ Fin n) (hm : 2 ≤ m)
    (σ : Fin m → Equiv.Perm (Fin n)) (k : ℕ) (R : Fin m) : CounterexampleOracle n :=
  fun past π ↦ by classical
    let totalR := ((past ++ [π]).filter fun q ↦ firstViolatedCycleIdx ι hm q = R).length
    exact if totalR ≤ k then .counterexample (cyclePair ι hm (firstViolatedCycleIdx ι hm π))
    else if h : π = σ R then .correct
    else .counterexample (exists_isTruthfulPair_of_ne h).choose
theorem isAdmissibleOracle_condorcetOracle {n m : ℕ} (ι : Fin m ↪ Fin n) (hm : 2 ≤ m)
    (σ : Fin m → Equiv.Perm (Fin n))
    (hCyc : ∀ r s : Fin m, r ≠ s → Precedes (σ r) (ι s) (ι (nextMod m hm s)))
    (k : ℕ) (R : Fin m) : IsAdmissibleOracle k (σ R) (condorcetOracle ι hm σ k R) := by classical
  set O := condorcetOracle ι hm σ k R
  refine (isAdmissibleOracle_def k (σ R) O).mpr ⟨?_, fun qs ↦ ?_⟩
  · intro past π hc; simp only [O, condorcetOracle] at hc; split_ifs at hc with _ h; exact h
  · suffices ∀ past : List (Equiv.Perm (Fin n)), untruthfulCount (σ R) (activeReplies O past qs) ≤
        k - (past.filter fun q ↦ firstViolatedCycleIdx ι hm q = R).length by simpa using this []
    induction qs with
    | nil => intro _; simp
    | cons π rest ih =>
      intro past; set c := (past.filter fun q ↦ firstViolatedCycleIdx ι hm q = R).length
      have htotal : ((past ++ [π]).filter fun q ↦ firstViolatedCycleIdx ι hm q = R).length =
          c + if firstViolatedCycleIdx ι hm π = R then 1 else 0 := by
        by_cases hs : firstViolatedCycleIdx ι hm π = R <;> simp [c, List.filter_append, hs]
      by_cases hle : ((past ++ [π]).filter fun q ↦ firstViolatedCycleIdx ι hm q = R).length ≤ k
      · have hO : O past π = .counterexample (cyclePair ι hm (firstViolatedCycleIdx ι hm π)) := by
          simp only [O, condorcetOracle]; exact ite_eq_left_iff.mpr fun h ↦ (h hle).elim
        rw [activeReplies_cons_of_counterexample hO]
        by_cases hsR : firstViolatedCycleIdx ι hm π = R
        · have hc1 : c + 1 ≤ k := by simpa [htotal, hsR] using hle
          have hih := ih (past ++ [π]); simp only [htotal, hsR, ↓reduceIte] at hih
          by_cases hunt : IsUntruthfulPair π (σ R) (cyclePair ι hm (firstViolatedCycleIdx ι hm π))
          · rw [untruthfulCount_cons_of_isUntruthfulPair hunt]; omega
          · rw [untruthfulCount_cons_of_isTruthfulPair (not_isUntruthfulPair_iff.mp hunt)]; omega
        · rw [untruthfulCount_cons_of_isTruthfulPair (isTruthfulPair_cyclePair_of_ne hCyc hsR)]
          have hih := ih (past ++ [π]); simpa [htotal, hsR] using hih
      · have hO_else : O past π = if h : π = σ R then .correct
            else .counterexample (exists_isTruthfulPair_of_ne h).choose := by
          simp only [O, condorcetOracle]; exact ite_eq_right_iff.mpr fun h ↦ (hle h).elim
        by_cases hπ : π = σ R
        · have hO : O past π = .correct := by rw [hO_else]; simp [hπ]
          simp [hO]
        · have hO : O past π = .counterexample (exists_isTruthfulPair_of_ne hπ).choose := by
            rw [hO_else]; simp [hπ]
          rw [activeReplies_cons_of_counterexample hO,
            untruthfulCount_cons_of_isTruthfulPair (exists_isTruthfulPair_of_ne hπ).choose_spec]
          have hih := ih (past ++ [π]); rw [htotal] at hih; omega
private noncomputable def refQueryHistory {n m : ℕ} (L₀ : DetLearner n) (ι : Fin m ↪ Fin n)
    (hm : 2 ≤ m) : ℕ → List (Equiv.Perm (Fin n))
  | 0 => []
  | t + 1 => refQueryHistory L₀ ι hm t ++ [L₀ (refHistory L₀ ι hm t)]
private lemma refQueryHistory_filter_length {n m : ℕ} (L₀ : DetLearner n) (ι : Fin m ↪ Fin n)
    (hm : 2 ≤ m) (R : Fin m) (t : ℕ) :
    ((refQueryHistory L₀ ι hm t).filter fun q ↦ firstViolatedCycleIdx ι hm q = R).length =
      ((Finset.range t).filter fun u ↦ refEdgeSeq L₀ ι hm u = R).card := by classical
  induction t with
  | zero => simp [refQueryHistory]
  | succ t ih =>
    simp only [refQueryHistory, List.filter_append, List.length_append, ih, Finset.range_add_one,
      Finset.filter_insert, refEdgeSeq_apply, List.filter_cons, List.filter_nil,
      decide_eq_true_eq]
    split_ifs with h <;> [(rw [Finset.card_insert_of_notMem (by simp)]; rfl); simp]
private lemma counterexampleHistory_condorcetOracle_eq_ref {n m : ℕ} (L₀ : DetLearner n)
    (ι : Fin m ↪ Fin n) (hm : 2 ≤ m) (σ : Fin m → Equiv.Perm (Fin n)) (k : ℕ) (R : Fin m) :
    ∀ t : ℕ, ((Finset.range t).filter fun u ↦ refEdgeSeq L₀ ι hm u = R).card ≤ k →
      counterexampleHistory L₀ (condorcetOracle ι hm σ k R) t =
        some (refQueryHistory L₀ ι hm t, refHistory L₀ ι hm t)
  | 0, _ => by simp [refQueryHistory]
  | t + 1, hcard => by classical
      have hprev := (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.range_mono (Nat.le_succ t)))).trans hcard
      have ih := counterexampleHistory_condorcetOracle_eq_ref L₀ ι hm σ k R t hprev
      have htot : (((refQueryHistory L₀ ι hm t ++ [L₀ (refHistory L₀ ι hm t)]).filter
          fun q ↦ firstViolatedCycleIdx ι hm q = R).length) ≤ k := by
        simpa [refQueryHistory] using
          (refQueryHistory_filter_length L₀ ι hm R (t + 1)).trans_le hcard
      have hO : condorcetOracle ι hm σ k R (refQueryHistory L₀ ι hm t)
          (L₀ (refHistory L₀ ι hm t)) = .counterexample (cyclePair ι hm
            (firstViolatedCycleIdx ι hm (L₀ (refHistory L₀ ι hm t)))) := by
        simp only [condorcetOracle]; exact ite_eq_left_iff.mpr fun h ↦ (h htot).elim
      simp [counterexampleHistory_succ, ih, hO, refQueryHistory, refHistory]
theorem hittingTime_le_queryCount_condorcetOracle {n m : ℕ} (L₀ : DetLearner n)
    (ι : Fin m ↪ Fin n) (hm : 2 ≤ m) (σ : Fin m → Equiv.Perm (Fin n)) (k : ℕ) (R : Fin m) :
    hittingTime L₀ ι hm k R ≤ queryCount L₀ (condorcetOracle ι hm σ k R) := by classical
  by_cases hex : ∃ t : ℕ,
      k + 1 ≤ ((Finset.range (t + 1)).filter fun u ↦ refEdgeSeq L₀ ι hm u = R).card
  · let t₀ := Nat.find hex; refine (iInf_le_of_le ⟨t₀, Nat.find_spec hex⟩ le_rfl).trans ?_
    rcases Nat.eq_zero_or_pos t₀ with ht₀ | ht₀
    · simpa [ht₀] using one_le_queryCount L₀ (condorcetOracle ι hm σ k R)
    · have hnot := Nat.find_min hex (show t₀ - 1 < t₀ by omega)
      exact add_one_le_queryCount_of_counterexampleHistory_eq_some
        (counterexampleHistory_condorcetOracle_eq_ref L₀ ι hm σ k R t₀
          (by rw [show t₀ = t₀ - 1 + 1 by omega]; omega))
  · push Not at hex; have hq_top : queryCount L₀ (condorcetOracle ι hm σ k R) = ⊤ := by
      rw [queryCount_def]; refine iInf_eq_top.mpr fun fuel ↦ ?_
      cases hq : queryCountUpTo L₀ (condorcetOracle ι hm σ k R) fuel [] [] with
      | none => rfl
      | some q =>
        have hle := add_one_le_queryCount_of_counterexampleHistory_eq_some
          (counterexampleHistory_condorcetOracle_eq_ref L₀ ι hm σ k R (q + 1)
            (Nat.le_of_lt_succ (hex q)))
        rw [queryCount_eq_of_queryCountUpTo hq] at hle
        exact absurd (by exact_mod_cast hle : q + 2 ≤ q) (by omega)
    rw [hq_top]; exact le_top
theorem condorcet_subset_lower_bound {n m : ℕ} (hm : 2 ≤ m) {H : Set (Equiv.Perm (Fin n))}
    (ι : Fin m ↪ Fin n) (σ : Fin m → Equiv.Perm (Fin n)) (hH : ∀ r : Fin m, σ r ∈ H)
    (hCyc : ∀ r s : Fin m, r ≠ s → Precedes (σ r) (ι s) (ι (nextMod m hm s)))
    (k : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {L : Ω → DetLearner n} (hL : IsMeasurableLearner L) :
    ∃ target ∈ H, ∃ O : CounterexampleOracle n, IsAdmissibleOracle k target O ∧
      ENNReal.ofReal (((m : ℝ) + 1) * ((k : ℝ) + 1) / 2) ≤ expectedQueryCount μ L O := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨R₀, hR₀⟩ := exists_index_expectedQueryCount_ge μ hL (condorcetOracle ι hm σ k)
    (((m : ℝ) + 1) * ((k : ℝ) + 1) / 2) fun L₀ ↦ by
      have hlhs : (Fintype.card (Fin m) : ℝ≥0∞) *
          ENNReal.ofReal (((m : ℝ) + 1) * ((k : ℝ) + 1) / 2) =
          ENNReal.ofReal ((m : ℝ) * ((m : ℝ) + 1) * ((k : ℝ) + 1) / 2) := by
        rw [Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        congr 1; ring
      exact hlhs.trans_le ((sum_hittingTime_ge L₀ ι hm k).trans
        (Finset.sum_le_sum fun r _ ↦ hittingTime_le_queryCount_condorcetOracle L₀ ι hm σ k r))
  exact ⟨σ R₀, hH R₀, condorcetOracle ι hm σ k R₀,
    isAdmissibleOracle_condorcetOracle ι hm σ hCyc k R₀, hR₀⟩

end Papers.arxiv_2608_21579
