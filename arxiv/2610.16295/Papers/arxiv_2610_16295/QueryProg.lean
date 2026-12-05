module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanjian Zhou, Taiji Suzuki, "On the
   Complexity of Finding Stationary Points of p-th Order Hölder Smooth Functions in One
   Dimension", arXiv:2610.16295 (v1), https://arxiv.org/abs/2610.16295. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16295.Defs

/-!
# Compositional Query Trees and Extended-Real Complexity Bounds

Structured adaptive query-tree combinators compiling directly to `QueryAlgorithm`, together with
`ENNReal` (`ℝ≥0∞`) upper and lower bound characterizations for `detQueryComplexity` and
`randQueryComplexity` (`arXiv:2610.16295v1`, `arxiv.tex`).

## Main declarations

- `QueryTree`, `QueryTree.query`, `QueryTree.bind`, `QueryTree.map`, `QueryTree.askList`,
  `QueryTree.askFin`, `QueryTree.mapQueryResp`: compositional adaptive query programs.
- `QueryTree.toAlg`, `QueryTree.runOut`, `QueryTree.runCost`,
  `QueryTree.execAux_toAlg_of_runCost_le`: compilation to `QueryAlgorithm` and exact query-budget
  simulation theorem.
- `ofReal_le_coe_enat_iff`, `coe_enat_le_ofReal_iff`, `ofReal_le_detQueryComplexity_of_forall`,
  `ofReal_le_randQueryComplexity_of_forall`, `detQueryComplexity_le_ofReal_of_exists`,
  `randQueryComplexity_le_ofReal_of_exists`: junk-free `ℝ≥0∞` complexity bound principles.

## Source correspondence

- `arxiv.tex` (`arXiv:2610.16295v1`), Section 2 (`Preliminaries`,
  lines 566–585): adaptive query execution and worst-case query complexity in `ℕ₀ ∪ {+∞}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_16295

/-! ### Extended-Real (`ℝ≥0∞`) Complexity Bound Characterizations -/

section ComplexityBounds

/-- `ENNReal.ofReal b ≤ (k : ENNReal)` holds if and only if `b ≤ N` for every finite value
`k = (N : ℕ∞)`. -/
theorem ofReal_le_coe_enat_iff {b : ℝ} {k : ℕ∞} :
    ENNReal.ofReal b ≤ (k : ENNReal) ↔ ∀ N : ℕ, k = N → b ≤ (N : ℝ) := by
  cases k with
  | top => simp
  | coe n =>
    have hcast : (((n : ℕ∞) : ENNReal)) = (n : ENNReal) := rfl
    rw [hcast, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg n)]
    simp

/-- For `0 ≤ b`, `(k : ENNReal) ≤ ENNReal.ofReal b` holds if and only if `k = (N : ℕ∞)` for some
natural number `N` satisfying `(N : ℝ) ≤ b`. -/
theorem coe_enat_le_ofReal_iff {b : ℝ} (hb : 0 ≤ b) {k : ℕ∞} :
    (k : ENNReal) ≤ ENNReal.ofReal b ↔ ∃ N : ℕ, k = N ∧ (N : ℝ) ≤ b := by
  cases k with
  | top => simp [ENNReal.ofReal_ne_top]
  | coe n =>
    have hcast : (((n : ℕ∞) : ENNReal)) = (n : ENNReal) := rfl
    rw [hcast, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hb]
    simp

/-- Real lower bound principle for `detQueryComplexity`: if every deterministic algorithm
succeeding in `N` queries satisfies `b ≤ N`, then
`ENNReal.ofReal b ≤ (detQueryComplexity p ℐ β L Δ ε 𝒪 : ENNReal)`. -/
theorem ofReal_le_detQueryComplexity_of_forall {Y : Type*} {p : ℕ} {ℐ : Finset ℕ}
    {β L : ℕ → ℝ} {Δ ε b : ℝ} {𝒪 : (ℝ → ℝ) → (ℝ → Y)}
    (h : ∀ (N : ℕ) (A : QueryAlgorithm Y), DetSucceedsIn A 𝒪 p ℐ β L Δ ε N → b ≤ (N : ℝ)) :
    ENNReal.ofReal b ≤ (detQueryComplexity p ℐ β L Δ ε 𝒪 : ENNReal) := by
  rw [ofReal_le_coe_enat_iff]
  intro N hN
  rw [detQueryComplexity_def] at hN
  set E : Set ℕ∞ := {k : ℕ∞ | ∃ (M : ℕ) (A : QueryAlgorithm Y),
    (M : ℕ∞) = k ∧ DetSucceedsIn A 𝒪 p ℐ β L Δ ε M}
  have hne : ({m : ℕ | (m : ℕ∞) ∈ E}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hE : E = ∅ := by
      ext k
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨m, A, rfl, hA⟩
      have hm : m ∈ ({n : ℕ | (n : ℕ∞) ∈ E} : Set ℕ) := ⟨m, A, rfl, hA⟩
      rw [hemp] at hm
      exact hm
    rw [hE, sInf_empty] at hN
    exact ENat.natCast_ne_top N hN.symm
  let m₀ : ℕ := sInf {m : ℕ | (m : ℕ∞) ∈ E}
  have hm₀_mem : (m₀ : ℕ∞) ∈ E := Nat.sInf_mem hne
  have hsInf_le : sInf E ≤ (m₀ : ℕ∞) := sInf_le hm₀_mem
  have hle_sInf : (m₀ : ℕ∞) ≤ sInf E := by
    refine le_sInf ?_
    rintro k ⟨m, A, rfl, hA⟩
    exact_mod_cast Nat.sInf_le (⟨m, A, rfl, hA⟩ : (m : ℕ∞) ∈ E)
  have hm₀_eq : m₀ = N := by
    have h1 : (m₀ : ℕ∞) = (N : ℕ∞) := (le_antisymm hle_sInf hsInf_le).trans hN
    exact_mod_cast h1
  subst hm₀_eq
  obtain ⟨M, A, hMN, hA⟩ := hm₀_mem
  have hMN' : M = m₀ := by exact_mod_cast hMN
  subst hMN'
  exact h m₀ A hA

/-- Real lower bound principle for `randQueryComplexity`: if every randomized algorithm succeeding
in `N` queries satisfies `b ≤ N`, then
`ENNReal.ofReal b ≤ (randQueryComplexity p ℐ β L Δ ε 𝒪 : ENNReal)`. -/
theorem ofReal_le_randQueryComplexity_of_forall {Y : Type*} {p : ℕ} {ℐ : Finset ℕ}
    {β L : ℕ → ℝ} {Δ ε b : ℝ} {𝒪 : (ℝ → ℝ) → (ℝ → Y)}
    (h : ∀ (N : ℕ) (A : RandQueryAlgorithm Y),
      RandSucceedsIn A 𝒪 p ℐ β L Δ ε N → b ≤ (N : ℝ)) :
    ENNReal.ofReal b ≤ (randQueryComplexity p ℐ β L Δ ε 𝒪 : ENNReal) := by
  rw [ofReal_le_coe_enat_iff]
  intro N hN
  rw [randQueryComplexity_def] at hN
  set E : Set ℕ∞ := {k : ℕ∞ | ∃ (M : ℕ) (A : RandQueryAlgorithm Y),
    (M : ℕ∞) = k ∧ RandSucceedsIn A 𝒪 p ℐ β L Δ ε M}
  have hne : ({m : ℕ | (m : ℕ∞) ∈ E}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hE : E = ∅ := by
      ext k
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨m, A, rfl, hA⟩
      have hm : m ∈ ({n : ℕ | (n : ℕ∞) ∈ E} : Set ℕ) := ⟨m, A, rfl, hA⟩
      rw [hemp] at hm
      exact hm
    rw [hE, sInf_empty] at hN
    exact ENat.natCast_ne_top N hN.symm
  let m₀ : ℕ := sInf {m : ℕ | (m : ℕ∞) ∈ E}
  have hm₀_mem : (m₀ : ℕ∞) ∈ E := Nat.sInf_mem hne
  have hsInf_le : sInf E ≤ (m₀ : ℕ∞) := sInf_le hm₀_mem
  have hle_sInf : (m₀ : ℕ∞) ≤ sInf E := by
    refine le_sInf ?_
    rintro k ⟨m, A, rfl, hA⟩
    exact_mod_cast Nat.sInf_le (⟨m, A, rfl, hA⟩ : (m : ℕ∞) ∈ E)
  have hm₀_eq : m₀ = N := by
    have h1 : (m₀ : ℕ∞) = (N : ℕ∞) := (le_antisymm hle_sInf hsInf_le).trans hN
    exact_mod_cast h1
  subst hm₀_eq
  obtain ⟨M, A, hMN, hA⟩ := hm₀_mem
  have hMN' : M = m₀ := by exact_mod_cast hMN
  subst hMN'
  exact h m₀ A hA

/-- Real upper bound principle for `detQueryComplexity`: if some deterministic algorithm succeeds
in `N` queries with `(N : ℝ) ≤ b`, then
`(detQueryComplexity p ℐ β L Δ ε 𝒪 : ENNReal) ≤ ENNReal.ofReal b`. -/
theorem detQueryComplexity_le_ofReal_of_exists {Y : Type*} {p : ℕ} {ℐ : Finset ℕ}
    {β L : ℕ → ℝ} {Δ ε b : ℝ} {𝒪 : (ℝ → ℝ) → (ℝ → Y)}
    (h : ∃ (N : ℕ) (A : QueryAlgorithm Y), (N : ℝ) ≤ b ∧ DetSucceedsIn A 𝒪 p ℐ β L Δ ε N) :
    (detQueryComplexity p ℐ β L Δ ε 𝒪 : ENNReal) ≤ ENNReal.ofReal b := by
  obtain ⟨N, A, hNb, hA⟩ := h
  have hle : detQueryComplexity p ℐ β L Δ ε 𝒪 ≤ (N : ℕ∞) :=
    detQueryComplexity_le_nat_of_exists ⟨A, hA⟩
  have hle' : (detQueryComplexity p ℐ β L Δ ε 𝒪 : ENNReal) ≤ (N : ENNReal) := by
    exact_mod_cast hle
  refine hle'.trans ?_
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hNb

/-- Real upper bound principle for `randQueryComplexity`: if some randomized algorithm succeeds in
`N` queries with `(N : ℝ) ≤ b`, then
`(randQueryComplexity p ℐ β L Δ ε 𝒪 : ENNReal) ≤ ENNReal.ofReal b`. -/
theorem randQueryComplexity_le_ofReal_of_exists {Y : Type*} {p : ℕ} {ℐ : Finset ℕ}
    {β L : ℕ → ℝ} {Δ ε b : ℝ} {𝒪 : (ℝ → ℝ) → (ℝ → Y)}
    (h : ∃ (N : ℕ) (A : RandQueryAlgorithm Y), (N : ℝ) ≤ b ∧ RandSucceedsIn A 𝒪 p ℐ β L Δ ε N) :
    (randQueryComplexity p ℐ β L Δ ε 𝒪 : ENNReal) ≤ ENNReal.ofReal b := by
  obtain ⟨N, A, hNb, hA⟩ := h
  have hle : randQueryComplexity p ℐ β L Δ ε 𝒪 ≤ (N : ℕ∞) :=
    randQueryComplexity_le_nat_of_exists ⟨A, hA⟩
  have hle' : (randQueryComplexity p ℐ β L Δ ε 𝒪 : ENNReal) ≤ (N : ENNReal) := by
    exact_mod_cast hle
  refine hle'.trans ?_
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hNb

end ComplexityBounds

/-! ### Compositional Adaptive Query Trees (`QueryTree`) -/

section QueryTree

/-- Well-founded adaptive query decision tree with oracle response type `Y` and return type `α`. -/
inductive QueryTree (Y : Type*) (α : Type*) where
  /-- Terminate immediately with value `val : α`. -/
  | ret (val : α) : QueryTree Y α
  /-- Issue an oracle query at `q : ℝ` and continue via `cont` upon receiving `Y`. -/
  | ask (q : ℝ) (cont : Y → QueryTree Y α) : QueryTree Y α

namespace QueryTree

/-- Single oracle query at `q : ℝ` returning the oracle response directly. -/
def query {Y : Type*} (q : ℝ) : QueryTree Y Y :=
  .ask q .ret

/-- Sequential composition (`bind`) of adaptive query trees. -/
def bind {Y α β : Type*} : QueryTree Y α → (α → QueryTree Y β) → QueryTree Y β
  | .ret a, f => f a
  | .ask q k, f => .ask q fun y ↦ bind (k y) f

/-- Functorial post-composition (`map`) of a query tree's return value. -/
def map {Y α β : Type*} (f : α → β) (t : QueryTree Y α) : QueryTree Y β :=
  t.bind fun a ↦ .ret (f a)

/-- Non-adaptive batch query of a list of points `qs : List ℝ`. -/
def askList {Y : Type*} : List ℝ → QueryTree Y (List Y)
  | [] => .ret []
  | q :: qs => .ask q fun y ↦ (askList qs).map (y :: ·)

/-- Non-adaptive batch query of `n` points `qs : Fin n → ℝ`. -/
def askFin {Y : Type*} : ∀ (n : ℕ), (Fin n → ℝ) → QueryTree Y (Fin n → Y)
  | 0, _ => .ret Fin.elim0
  | n + 1, qs => .ask (qs 0) fun y₀ ↦ (askFin n (fun i ↦ qs i.succ)).map (Fin.cons y₀)

/-- Transform outgoing query points by `qMap` and incoming responses by `yMap`. -/
def mapQueryResp {Y₁ Y₂ α : Type*} (qMap : ℝ → ℝ) (yMap : Y₂ → Y₁) :
    QueryTree Y₁ α → QueryTree Y₂ α
  | .ret a => .ret a
  | .ask q k => .ask (qMap q) fun y ↦ mapQueryResp qMap yMap (k (yMap y))

/-- Value returned when executing `t : QueryTree Y α` against oracle `o : ℝ → Y`. -/
def runOut {Y α : Type*} (o : ℝ → Y) : QueryTree Y α → α
  | .ret a => a
  | .ask q k => runOut o (k (o q))

/-- Exact number of oracle queries issued when executing `t : QueryTree Y α` against `o`. -/
def runCost {Y α : Type*} (o : ℝ → Y) : QueryTree Y α → ℕ
  | .ret _ => 0
  | .ask q k => runCost o (k (o q)) + 1

@[simp, grind =]
theorem runOut_ret {Y α : Type*} (o : ℝ → Y) (a : α) :
    (QueryTree.ret a).runOut o = a := rfl

@[simp, grind =]
theorem runCost_ret {Y α : Type*} (o : ℝ → Y) (a : α) :
    (QueryTree.ret a).runCost o = 0 := rfl

@[simp, grind =]
theorem runOut_ask {Y α : Type*} (o : ℝ → Y) (q : ℝ) (k : Y → QueryTree Y α) :
    (QueryTree.ask q k).runOut o = (k (o q)).runOut o := rfl

@[simp, grind =]
theorem runCost_ask {Y α : Type*} (o : ℝ → Y) (q : ℝ) (k : Y → QueryTree Y α) :
    (QueryTree.ask q k).runCost o = (k (o q)).runCost o + 1 := rfl

@[simp, grind =]
theorem runOut_query {Y : Type*} (o : ℝ → Y) (q : ℝ) :
    (QueryTree.query q).runOut o = o q := rfl

@[simp, grind =]
theorem runCost_query {Y : Type*} (o : ℝ → Y) (q : ℝ) :
    (QueryTree.query q).runCost o = 1 := rfl

@[simp, grind =]
theorem runOut_bind {Y α β : Type*} (o : ℝ → Y) (t : QueryTree Y α) (f : α → QueryTree Y β) :
    (t.bind f).runOut o = (f (t.runOut o)).runOut o := by
  induction t with
  | ret a => rfl
  | ask q k ih => exact ih (o q)

@[simp, grind =]
theorem runCost_bind {Y α β : Type*} (o : ℝ → Y) (t : QueryTree Y α) (f : α → QueryTree Y β) :
    (t.bind f).runCost o = t.runCost o + (f (t.runOut o)).runCost o := by
  induction t with
  | ret a => simp [bind]
  | ask q k ih =>
    simp only [bind, runCost_ask, runOut_ask, ih (o q)]
    omega

@[simp, grind =]
theorem runOut_map {Y α β : Type*} (o : ℝ → Y) (f : α → β) (t : QueryTree Y α) :
    (t.map f).runOut o = f (t.runOut o) := by
  simp [map]

@[simp, grind =]
theorem runCost_map {Y α β : Type*} (o : ℝ → Y) (f : α → β) (t : QueryTree Y α) :
    (t.map f).runCost o = t.runCost o := by
  simp [map]

@[simp, grind =]
theorem runOut_askList {Y : Type*} (o : ℝ → Y) (qs : List ℝ) :
    (QueryTree.askList qs).runOut o = qs.map o := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [askList, ih]

@[simp, grind =]
theorem runCost_askList {Y : Type*} (o : ℝ → Y) (qs : List ℝ) :
    (QueryTree.askList qs).runCost o = qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [askList, runCost_ask, runCost_map, ih, List.length_cons]

@[simp, grind =]
theorem runOut_askFin {Y : Type*} (o : ℝ → Y) :
    ∀ (n : ℕ) (qs : Fin n → ℝ), (QueryTree.askFin n qs).runOut o = o ∘ qs
  | 0, qs => by
    ext i
    exact i.elim0
  | n + 1, qs => by
    ext i
    simp only [askFin, runOut_ask, runOut_map, Function.comp_apply]
    rw [runOut_askFin o n]
    cases i using Fin.cases <;> rfl

@[simp, grind =]
theorem runCost_askFin {Y : Type*} (o : ℝ → Y) :
    ∀ (n : ℕ) (qs : Fin n → ℝ), (QueryTree.askFin n qs).runCost o = n
  | 0, _ => rfl
  | n + 1, qs => by
    simp [askFin, runCost_askFin o n]

/-- Simulation of `mapQueryResp` when `yMap (o₂ (qMap q)) = o₁ q` for all `q`. -/
theorem runOut_mapQueryResp {Y₁ Y₂ α : Type*} (qMap : ℝ → ℝ) (yMap : Y₂ → Y₁)
    {o₁ : ℝ → Y₁} {o₂ : ℝ → Y₂} (ho : ∀ q, yMap (o₂ (qMap q)) = o₁ q)
    (t : QueryTree Y₁ α) :
    (t.mapQueryResp qMap yMap).runOut o₂ = t.runOut o₁ := by
  induction t with
  | ret a => rfl
  | ask q k ih =>
    simp only [mapQueryResp, runOut_ask, ho q]
    exact ih (o₁ q)

/-- Query-cost invariance of `mapQueryResp` when `yMap (o₂ (qMap q)) = o₁ q` for all `q`. -/
theorem runCost_mapQueryResp {Y₁ Y₂ α : Type*} (qMap : ℝ → ℝ) (yMap : Y₂ → Y₁)
    {o₁ : ℝ → Y₁} {o₂ : ℝ → Y₂} (ho : ∀ q, yMap (o₂ (qMap q)) = o₁ q)
    (t : QueryTree Y₁ α) :
    (t.mapQueryResp qMap yMap).runCost o₂ = t.runCost o₁ := by
  induction t with
  | ret a => rfl
  | ask q k ih =>
    simp only [mapQueryResp, runCost_ask, ho q]
    rw [ih (o₁ q)]

/-- Advance a query tree along a recorded response history `hist : List Y`. -/
def advance {Y α : Type*} (t : QueryTree Y α) : List Y → QueryTree Y α
  | [] => t
  | y :: ys =>
    match t with
    | .ret a => .ret a
    | .ask _ k => advance (k y) ys

@[simp]
private lemma advance_nil {Y α : Type*} (t : QueryTree Y α) :
    t.advance [] = t := by
  cases t <;> rfl

private lemma advance_ret {Y α : Type*} (a : α) (hist : List Y) :
    (QueryTree.ret a).advance hist = .ret a := by
  induction hist <;> rfl

private lemma advance_append {Y α : Type*} (t : QueryTree Y α) (l₁ l₂ : List Y) :
    t.advance (l₁ ++ l₂) = (t.advance l₁).advance l₂ := by
  induction l₁ generalizing t with
  | nil => simp
  | cons y ys ih =>
    cases t with
    | ret a => simp [advance, advance_ret]
    | ask q k => exact ih (k y)

/-- Compile a `QueryTree Y ℝ` into a `QueryAlgorithm Y`. -/
def toAlg {Y : Type*} (t : QueryTree Y ℝ) : QueryAlgorithm Y where
  step hist :=
    match t.advance hist with
    | .ret x => Sum.inr x
    | .ask q _ => Sum.inl q

private lemma execAux_toAlg_advance {Y : Type*} (t₀ : QueryTree Y ℝ) (o : ℝ → Y) :
    ∀ (m n : ℕ) (pref : List Y),
      (t₀.advance pref).runCost o = m →
      m ≤ n →
      execAux t₀.toAlg o n pref = some ((t₀.advance pref).runOut o)
  | 0, n, pref, hcost, _ => by
    cases hadv : t₀.advance pref with
    | ret x =>
      have hstep : t₀.toAlg.step pref = Sum.inr x := by simp [toAlg, hadv]
      simpa [hadv] using execAux_of_step_inr t₀.toAlg o n hstep
    | ask q k =>
      rw [hadv, runCost_ask] at hcost
      omega
  | m + 1, 0, _, _, hle => by omega
  | m + 1, n + 1, pref, hcost, hle => by
    cases hadv : t₀.advance pref with
    | ret x =>
      rw [hadv, runCost_ret] at hcost
      omega
    | ask q k =>
      have hstep : t₀.toAlg.step pref = Sum.inl q := by simp [toAlg, hadv]
      rw [execAux_succ_of_step_inl t₀.toAlg o n hstep]
      have hnext : t₀.advance (pref ++ [o q]) = k (o q) := by
        rw [advance_append, hadv, advance, advance_nil]
      rw [hadv, runCost_ask] at hcost
      have hcost' : (t₀.advance (pref ++ [o q])).runCost o = m := by
        rw [hnext]
        omega
      have ih := execAux_toAlg_advance t₀ o m n (pref ++ [o q]) hcost' (by omega)
      rwa [hnext] at ih

/-- **Exact simulation theorem**: if `t.runCost o ≤ N`, then `t.toAlg` halts within `N` queries
against `o` and outputs `some (t.runOut o)`. -/
theorem execAux_toAlg_of_runCost_le {Y : Type*} (t : QueryTree Y ℝ) (o : ℝ → Y) {N : ℕ}
    (hN : t.runCost o ≤ N) :
    execAux t.toAlg o N [] = some (t.runOut o) := by
  simpa using execAux_toAlg_advance t o (t.runCost o) N [] (by simp) hN

end QueryTree

end QueryTree

end Papers.arxiv_2610_16295
