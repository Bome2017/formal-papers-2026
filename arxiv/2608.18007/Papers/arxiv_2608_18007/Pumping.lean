module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Grätz, "A Denotational Semantics for
   Synchronized Regular Expressions (extended version)", arXiv:2608.18007,
   https://arxiv.org/abs/2608.18007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18007.Defs
import Papers.arxiv_2608_18007.Concretizations

/-!
# Pumping Lemma for Pure Synchronized Languages

This file formalizes Theorem `thm:pumping` (`main.tex:513-548`) of `arXiv:2608.18007`:
- `pumping_lemma_pure`: the existential Pumping Lemma for pure synchronized languages (satisfying
  all three conditions `1 ≤ |y₁ ⋯ y_q|`, `|x₀| + |y₁ ⋯ y_q| ≤ p`, and
  `∀ k, x₀ y₁^k x₁ ⋯ y_q^k x_q ∈ L`);
- `pumping_lemma_pure_sharp_succ`: sharp quantitative repair with `p = s.size` and
  `q = s.maxLabelCount + 1` satisfying all three conditions;
- `pumping_lemma_pure_sharp_no_prefix`: sharp quantitative repair with `p = s.size` and
  `q = s.maxLabelCount` satisfying `1 ≤ |y₁ ⋯ y_q| ≤ |s|` and pumping for all `k`.

Applications (`lem:pumproof1`, `lem:pumproof2`), the counterexample to the literal multiplicity
refinement (`main.tex:520-521`), and the Section 4 full-sregex separation examples live in
`PumpingApplications.lean`.
-/

namespace Papers.arxiv_2608_18007

public section

universe u v w

/-! ### Pumping Word Helper -/

section PumpWord

variable {α : Type u}

/-- The pumped word `x₀ y₁^k x₁ ⋯ y_q^k x_q` for `x₀ : List α` and `y, x : Fin q → List α`. -/
@[expose] def pumpWord {q : ℕ} (x₀ : List α) (y x : Fin q → List α) (k : ℕ) : List α :=
  x₀ ++ ((List.finRange q).map fun i => (List.replicate k (y i)).flatten ++ x i).flatten

/-- The concatenation `y₁ ⋯ y_q` of all pumped factors. -/
@[expose] def pumpFactors {q : ℕ} (y : Fin q → List α) : List α :=
  ((List.finRange q).map y).flatten

/-- Explicit formula for `pumpWord` on `q = 2` pumped factors. -/
theorem pumpWord_two (x₀ : List α) (y x : Fin 2 → List α) (k : ℕ) :
    pumpWord x₀ y x k =
      x₀ ++ (List.replicate k (y 0)).flatten ++ x 0 ++
        (List.replicate k (y 1)).flatten ++ x 1 := by
  simp [pumpWord, List.finRange_succ, List.append_assoc]

/-- Explicit formula for `pumpFactors` on `q = 2` pumped factors. -/
theorem pumpFactors_two (y : Fin 2 → List α) :
    pumpFactors y = y 0 ++ y 1 := by
  simp [pumpFactors, List.finRange_succ]

/-- Length of `(List.replicate k u).flatten`. -/
theorem length_replicate_flatten (k : ℕ) (u : List α) :
    (List.replicate k u).flatten.length = k * u.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

/-- Count of a symbol in `(List.replicate k u).flatten`. -/
theorem count_replicate_flatten [DecidableEq α] (k : ℕ) (u : List α) (a : α) :
    (List.replicate k u).flatten.count a = k * u.count a := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [List.replicate_succ, List.count_append, ih, Nat.succ_mul, Nat.add_comm]

/-- Length formula for `pumpWord`: `|pumpWord x₀ y x k| = |pumpWord x₀ y x 0| + k * |y₁ ⋯ y_q|`. -/
theorem pumpWord_length {q : ℕ} (x₀ : List α) (y x : Fin q → List α) (k : ℕ) :
    (pumpWord x₀ y x k).length =
      (pumpWord x₀ y x 0).length + k * (pumpFactors y).length := by
  unfold pumpWord pumpFactors
  have hgen : ∀ (l : List (Fin q)),
      (l.map fun i => (List.replicate k (y i)).flatten ++ x i).flatten.length =
        (l.map x).flatten.length + k * (l.map y).flatten.length := by
    intro l
    induction l with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, length_replicate_flatten]
      rw [ih, Nat.mul_add]
      omega
  have h0 : ((List.finRange q).map fun i => (List.replicate 0 (y i)).flatten ++ x i).flatten =
      ((List.finRange q).map x).flatten := by
    simp
  simp only [List.length_append, h0, hgen]
  omega

/-- Symbol-count formula for `pumpWord`. -/
theorem pumpWord_count [DecidableEq α] {q : ℕ} (x₀ : List α) (y x : Fin q → List α)
    (k : ℕ) (a : α) :
    (pumpWord x₀ y x k).count a =
      (pumpWord x₀ y x 0).count a + k * (pumpFactors y).count a := by
  unfold pumpWord pumpFactors
  have hgen : ∀ (l : List (Fin q)),
      (l.map fun i => (List.replicate k (y i)).flatten ++ x i).flatten.count a =
        (l.map x).flatten.count a + k * (l.map y).flatten.count a := by
    intro l
    induction l with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, List.flatten_cons, List.count_append, count_replicate_flatten]
      rw [ih, Nat.mul_add]
      omega
  have h0 : ((List.finRange q).map fun i => (List.replicate 0 (y i)).flatten ++ x i).flatten =
      ((List.finRange q).map x).flatten := by
    simp
  simp only [List.count_append, h0, hgen]
  omega

/-- `x₀` is a prefix of `pumpWord x₀ y x k`. -/
theorem prefix_pumpWord {q : ℕ} (x₀ : List α) (y x : Fin q → List α) (k : ℕ) :
    x₀ <+: pumpWord x₀ y x k :=
  ⟨_, rfl⟩

end PumpWord

/-! ### Tree Unrolling and Formal Pumping Polynomials -/

section PumpingConstruction

variable {I : Type w} {L : Type v} {α : Type u}

private theorem option_mapM_cons_eq_some {β γ : Type*} {f : β → Option γ} {a : β} {as : List β}
    {bs : List γ} :
    (a :: as).mapM f = some bs ↔ ∃ b bs', f a = some b ∧ as.mapM f = some bs' ∧ bs = b :: bs' := by
  rw [List.mapM_cons]
  cases ha : f a with
  | none => simp
  | some b =>
    cases has : as.mapM f with
    | none => simp
    | some bs' =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
      constructor
      · intro h; exact ⟨b, bs', rfl, rfl, h.symm⟩
      · rintro ⟨_, _, h1, h2, h3⟩; cases h1; cases h2; exact h3.symm

private theorem evalPure_star_eq_some (C : Concretization I L) (l : L) (r : PureSRegex α L)
    (x : I) (w : List α) :
    C.evalPure (.star l r) x = some w ↔
      ∃ ws : List (List α), (C.star l x).mapM (C.evalPure r) = some ws ∧ ws.flatten = w := by
  simp only [Concretization.evalPure_star, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq]

/-- A formal pumping expression `x₀ y₁^k x₁ ⋯ y_n^k x_n` represented by `x₀` and the list of
`(y_t, x_t)` pairs. -/
private abbrev PumpPoly (α : Type u) := List α × List (List α × List α)

/-- Evaluates a formal pumping expression at exponent `k`. -/
private def evalPoly (P : PumpPoly α) (k : ℕ) : List α :=
  P.1 ++ (P.2.map fun p => (List.replicate k p.1).flatten ++ p.2).flatten

/-- Concatenation of all `y`-factors in a `PumpPoly`. -/
private def polyYs (P : PumpPoly α) : List α :=
  (P.2.map Prod.fst).flatten

/-- Concatenates two formal pumping expressions, merging the trailing `x` of the first with the
leading `x₀` of the second. -/
private def concatPoly (A B : PumpPoly α) : PumpPoly α :=
  match A.2 with
  | [] => (A.1 ++ B.1, B.2)
  | p :: ps =>
      let last := (p :: ps).getLast (List.cons_ne_nil p ps)
      (A.1, (p :: ps).dropLast ++ [(last.1, last.2 ++ B.1)] ++ B.2)

private theorem evalPoly_concatPoly (A B : PumpPoly α) (k : ℕ) :
    evalPoly (concatPoly A B) k = evalPoly A k ++ evalPoly B k := by
  rcases A with ⟨a₀, aps⟩
  rcases B with ⟨b₀, bps⟩
  cases aps with
  | nil =>
    simp [concatPoly, evalPoly, List.append_assoc]
  | cons p ps =>
    have hne : (p :: ps) ≠ [] := List.cons_ne_nil p ps
    have hsplit : p :: ps = (p :: ps).dropLast ++ [(p :: ps).getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    change a₀ ++ ((((p :: ps).dropLast ++
      [(((p :: ps).getLast hne).1, ((p :: ps).getLast hne).2 ++ b₀)] ++ bps).map
        fun q => (List.replicate k q.1).flatten ++ q.2)).flatten =
      (a₀ ++ ((p :: ps).map fun q => (List.replicate k q.1).flatten ++ q.2).flatten) ++
        (b₀ ++ (bps.map fun q => (List.replicate k q.1).flatten ++ q.2).flatten)
    conv_rhs => rw [hsplit]
    simp [List.map_append, List.flatten_append, List.append_assoc]

private theorem concatPoly_snd_length (A B : PumpPoly α) :
    (concatPoly A B).2.length = A.2.length + B.2.length := by
  rcases A with ⟨a₀, aps⟩
  rcases B with ⟨b₀, bps⟩
  cases aps with
  | nil => simp [concatPoly]
  | cons p ps =>
    simp only [concatPoly, List.length_append, List.length_dropLast, List.length_cons,
      List.length_nil]
    omega

private theorem polyYs_concatPoly (A B : PumpPoly α) :
    polyYs (concatPoly A B) = polyYs A ++ polyYs B := by
  rcases A with ⟨a₀, aps⟩
  rcases B with ⟨b₀, bps⟩
  cases aps with
  | nil => simp [concatPoly, polyYs]
  | cons p ps =>
    have hne : (p :: ps) ≠ [] := List.cons_ne_nil p ps
    have hsplit : p :: ps = (p :: ps).dropLast ++ [(p :: ps).getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    change ((((p :: ps).dropLast ++ [(((p :: ps).getLast hne).1, ((p :: ps).getLast hne).2 ++ b₀)]
      ++ bps).map Prod.fst)).flatten =
      ((p :: ps).map Prod.fst).flatten ++ (bps.map Prod.fst).flatten
    conv_rhs => rw [hsplit]
    simp [List.map_append, List.flatten_append, List.append_assoc]

/-- Folds a list of formal pumping expressions from left to right. -/
private def foldPoly : List (PumpPoly α) → PumpPoly α
  | [] => ([], [])
  | P :: Ps => concatPoly P (foldPoly Ps)

private theorem evalPoly_foldPoly (Ps : List (PumpPoly α)) (k : ℕ) :
    evalPoly (foldPoly Ps) k = (Ps.map fun P => evalPoly P k).flatten := by
  induction Ps with
  | nil => simp [foldPoly, evalPoly]
  | cons P Ps ih =>
    simp [foldPoly, evalPoly_concatPoly, ih]

private theorem foldPoly_snd_length (Ps : List (PumpPoly α)) :
    (foldPoly Ps).2.length = (Ps.map fun P => P.2.length).sum := by
  induction Ps with
  | nil => simp [foldPoly]
  | cons P Ps ih =>
    simp [foldPoly, concatPoly_snd_length, ih]

private theorem polyYs_foldPoly (Ps : List (PumpPoly α)) :
    polyYs (foldPoly Ps) = (Ps.map polyYs).flatten := by
  induction Ps with
  | nil => simp [foldPoly, polyYs]
  | cons P Ps ih =>
    simp [foldPoly, polyYs_concatPoly, ih]

/-- Downward tree worlds for a concretization `C`, without needing a dummy spine label. -/
private abbrev TreeWorld (C : Concretization I L) := Sigma (DownNode C)

/-- Local transparent depth function on `DownNode C`. -/
private def treeDepth {C : Concretization I L} : {i : I} → DownNode C i → ℕ
  | _, .root _ => 0
  | _, .step p _ _ => treeDepth p + 1

/-- Tree-unrolled concretization of `C` on `TreeWorld C`. -/
private def downTree (C : Concretization I L) : Concretization (TreeWorld C) L where
  init := ⟨C.init, .root C.init⟩
  alt l x := C.alt l x.1
  star l x := (List.finRange (C.star l x.1).length).map fun idx => ⟨_, .step x.2 l idx⟩

private theorem evalPure_downTree (C : Concretization I L) (s : PureSRegex α L)
    (x : TreeWorld C) : (downTree C).evalPure s x = C.evalPure s x.1 := by
  refine Concretization.evalPure_hom (downTree C) C Sigma.fst s (fun _ _ _ => rfl)
    (fun l _ y => ?_) x
  simp only [downTree, List.map_map, Function.comp_def]
  exact List.map_getElem_finRange (C.star l y.1)

/-- Structural ancestor predicate on `DownNode C`. -/
private def IsAncDown {C : Concretization I L} (x : TreeWorld C) : {i : I} → DownNode C i → Prop
  | i, .root _ => x = ⟨i, .root i⟩
  | _, .step p l idx => x = ⟨_, .step p l idx⟩ ∨ IsAncDown x p

/-- Ancestor relation on `TreeWorld C`: `IsAnc x y` means `x` is an ancestor of `y` (including
`x = y`). -/
private def IsAnc {C : Concretization I L} (x y : TreeWorld C) : Prop :=
  IsAncDown x y.2

private theorem isAnc_refl {C : Concretization I L} (x : TreeWorld C) : IsAnc x x := by
  rcases x with ⟨i, d⟩
  cases d <;> simp [IsAnc, IsAncDown]

private theorem isAnc_depth_le {C : Concretization I L} {x y : TreeWorld C} (h : IsAnc x y) :
    treeDepth x.2 ≤ treeDepth y.2 := by
  rcases y with ⟨i, d⟩
  simp only [IsAnc] at h
  induction d with
  | root j =>
    simp only [IsAncDown] at h
    subst h
    exact le_refl _
  | step p l idx ih =>
    simp only [IsAncDown] at h
    rcases h with rfl | h'
    · exact le_refl _
    · have hle : treeDepth x.2 ≤ treeDepth p := ih h'
      simp only [treeDepth]
      omega

private theorem isAnc_unique_of_eq_depth {C : Concretization I L} {x₁ x₂ y : TreeWorld C}
    (h₁ : IsAnc x₁ y) (h₂ : IsAnc x₂ y) (hd : treeDepth x₁.2 = treeDepth x₂.2) : x₁ = x₂ := by
  rcases y with ⟨i, d⟩
  simp only [IsAnc] at h₁ h₂
  induction d with
  | root j =>
    simp only [IsAncDown] at h₁ h₂
    exact h₁.trans h₂.symm
  | step p l idx ih =>
    simp only [IsAncDown] at h₁ h₂
    rcases h₁ with rfl | h₁' <;> rcases h₂ with rfl | h₂'
    · rfl
    · have hle : treeDepth x₂.2 ≤ treeDepth p := isAnc_depth_le (y := ⟨_, p⟩) h₂'
      simp only [treeDepth] at hd
      omega
    · have hle : treeDepth x₁.2 ≤ treeDepth p := isAnc_depth_le (y := ⟨_, p⟩) h₁'
      simp only [treeDepth] at hd
      omega
    · exact ih h₁' h₂'

private theorem isAnc_step_of_isAnc {C : Concretization I L} {x y d₀ : TreeWorld C} {l : L}
    (hy : y ∈ (downTree C).star l x) (h : IsAnc y d₀) : IsAnc x d₀ := by
  simp only [downTree, List.mem_map] at hy
  rcases hy with ⟨idx, _, rfl⟩
  rcases d₀ with ⟨j, d⟩
  simp only [IsAnc] at h ⊢
  induction d with
  | root r =>
    simp only [IsAncDown] at h
    cases h
  | step p l' idx' ih =>
    simp only [IsAncDown] at h
    rcases h with heq | h'
    · have hxp : x = ⟨_, p⟩ :=
        congrArg (fun z : TreeWorld C =>
          match z with
          | ⟨_, .root _⟩ => x
          | ⟨_, .step q _ _⟩ => ⟨_, q⟩) heq
      exact Or.inr (hxp ▸ isAnc_refl ⟨_, p⟩)
    · exact Or.inr (ih h')

/-- Modified concretization repeating the single iteration `idx₀` of `(d₀, l₀)` exactly `k` times
in `downTree C`. -/
private noncomputable def pumpConc (C : Concretization I L) (d₀ : TreeWorld C) (l₀ : L)
    (idx₀ : Fin (C.star l₀ d₀.1).length) (k : ℕ) : Concretization (TreeWorld C) L where
  init := (downTree C).init
  alt := (downTree C).alt
  star l x :=
    if @Decidable.decide (x = d₀ ∧ l = l₀) (Classical.propDecidable _) then
      (List.finRange (C.star l x.1).length).flatMap fun idx =>
        let child : TreeWorld C := ⟨_, .step x.2 l idx⟩
        if idx.val = idx₀.val then List.replicate k child else [child]
    else
      (downTree C).star l x

private theorem evalPure_pumpConc_of_not_isAnc (C : Concretization I L) (d₀ : TreeWorld C)
    (l₀ : L) (idx₀ : Fin (C.star l₀ d₀.1).length) (k : ℕ) (t : PureSRegex α L) :
    ∀ x : TreeWorld C, ¬ IsAnc x d₀ →
      (pumpConc C d₀ l₀ idx₀ k).evalPure t x = (downTree C).evalPure t x := by
  induction t with
  | empty => intro _ _; rfl
  | epsilon => intro _ _; rfl
  | char _ => intro _ _; rfl
  | concat r₁ r₂ ih₁ ih₂ =>
    intro x hx
    simp only [Concretization.evalPure_concat, ih₁ x hx, ih₂ x hx]
  | alt l r₁ r₂ ih₁ ih₂ =>
    intro x hx
    have halt : (pumpConc C d₀ l₀ idx₀ k).alt l x = (downTree C).alt l x := rfl
    simp only [Concretization.evalPure_alt_eq, halt]
    cases (downTree C).alt l x
    · exact ih₁ x hx
    · exact ih₂ x hx
  | star l r ih =>
    intro x hx
    have hne : ¬ (x = d₀ ∧ l = l₀) := fun h => hx (h.1 ▸ isAnc_refl d₀)
    have hst : (pumpConc C d₀ l₀ idx₀ k).star l x = (downTree C).star l x := by
      simp [pumpConc, hne]
    change (do
        let ws ← ((pumpConc C d₀ l₀ idx₀ k).star l x).mapM ((pumpConc C d₀ l₀ idx₀ k).evalPure r)
        pure ws.flatten) =
      (do
        let ws ← ((downTree C).star l x).mapM ((downTree C).evalPure r)
        pure ws.flatten)
    rw [hst]
    congr 1
    have hmem : ∀ y ∈ (downTree C).star l x,
        (pumpConc C d₀ l₀ idx₀ k).evalPure r y = (downTree C).evalPure r y := fun y hy =>
      ih y (fun hanc => hx (isAnc_step_of_isAnc hy hanc))
    generalize (downTree C).star l x = ys at hmem ⊢
    induction ys with
    | nil => rfl
    | cons y ys ihys =>
      rw [List.mapM_cons, List.mapM_cons, hmem y (List.mem_cons_self ..)]
      cases (downTree C).evalPure r y with
      | none => rfl
      | some u => simp [ihys (fun z hz => hmem z (List.mem_cons_of_mem _ hz))]

private theorem evalPure_pumpConc_of_gt_depth (C : Concretization I L) (d₀ : TreeWorld C)
    (l₀ : L) (idx₀ : Fin (C.star l₀ d₀.1).length) (k : ℕ) (t : PureSRegex α L)
    {x : TreeWorld C} (hgt : treeDepth d₀.2 < treeDepth x.2) :
    (pumpConc C d₀ l₀ idx₀ k).evalPure t x = (downTree C).evalPure t x :=
  evalPure_pumpConc_of_not_isAnc C d₀ l₀ idx₀ k t x (fun h => by
    have := isAnc_depth_le h
    omega)

/-- Decomposes `(downTree C).evalPure t x` into a formal pumping expression tracking every
occurrence of the iteration `(d₀, l₀, idx₀)`. -/
private noncomputable def splitAt (C : Concretization I L) (d₀ : TreeWorld C) (l₀ : L)
    (idx₀ : Fin (C.star l₀ d₀.1).length) :
    PureSRegex α L → TreeWorld C → Option (PumpPoly α)
  | .empty, _ => none
  | .epsilon, _ => some ([], [])
  | .char a, _ => some ([a], [])
  | .concat r₁ r₂, x => do
      let A ← splitAt C d₀ l₀ idx₀ r₁ x
      let B ← splitAt C d₀ l₀ idx₀ r₂ x
      return concatPoly A B
  | .alt l r₁ r₂, x =>
      match (downTree C).alt l x with
      | .left => splitAt C d₀ l₀ idx₀ r₁ x
      | .right => splitAt C d₀ l₀ idx₀ r₂ x
  | .star l r, x =>
      let _ := Classical.propDecidable
      if h : x = d₀ ∧ l = l₀ then
        let children := (downTree C).star l x
        let before := children.take idx₀.val
        let after := children.drop (idx₀.val + 1)
        let target : TreeWorld C := ⟨_, .step x.2 l ⟨idx₀.val, by
          rcases h with ⟨rfl, rfl⟩; exact idx₀.isLt⟩⟩
        do
          let wsBefore ← before.mapM ((downTree C).evalPure r)
          let yPiece ← (downTree C).evalPure r target
          let wsAfter ← after.mapM ((downTree C).evalPure r)
          return (wsBefore.flatten, [(yPiece, wsAfter.flatten)])
      else do
        let ps ← ((downTree C).star l x).mapM (splitAt C d₀ l₀ idx₀ r)
        return foldPoly ps

/-- Exact pumping identity for `splitAt`. -/
private theorem splitAt_spec (C : Concretization I L) (d₀ : TreeWorld C) (l₀ : L)
    (idx₀ : Fin (C.star l₀ d₀.1).length) (t : PureSRegex α L) :
    ∀ (x : TreeWorld C) (w : List α), (downTree C).evalPure t x = some w →
      ∃ P : PumpPoly α,
        splitAt C d₀ l₀ idx₀ t x = some P ∧
        (∀ k : ℕ, (pumpConc C d₀ l₀ idx₀ k).evalPure t x = some (evalPoly P k)) ∧
        evalPoly P 1 = w := by
  induction t with
  | empty =>
    intro _ _ h; simp at h
  | epsilon =>
    intro x w h
    simp only [Concretization.evalPure_epsilon, Option.some.injEq] at h
    subst h
    exact ⟨([], []), rfl, fun _ => rfl, rfl⟩
  | char a =>
    intro x w h
    simp only [Concretization.evalPure_char, Option.some.injEq] at h
    subst h
    exact ⟨([a], []), rfl, fun _ => rfl, rfl⟩
  | concat r₁ r₂ ih₁ ih₂ =>
    intro x w h
    rw [Concretization.evalPure_concat_eq_some] at h
    rcases h with ⟨w₁, w₂, h₁, h₂, rfl⟩
    obtain ⟨A, hA, hAk, hA1⟩ := ih₁ x w₁ h₁
    obtain ⟨B, hB, hBk, hB1⟩ := ih₂ x w₂ h₂
    refine ⟨concatPoly A B, by simp [splitAt, hA, hB], fun k => ?_, ?_⟩
    · rw [Concretization.evalPure_concat_eq_some]
      exact ⟨evalPoly A k, evalPoly B k, hAk k, hBk k, evalPoly_concatPoly A B k⟩
    · rw [evalPoly_concatPoly, hA1, hB1]
  | alt l r₁ r₂ ih₁ ih₂ =>
    intro x w h
    simp only [Concretization.evalPure_alt_eq] at h
    cases halt : (downTree C).alt l x with
    | left =>
      simp only [halt, Choice.apply_left] at h
      obtain ⟨P, hP, hPk, hP1⟩ := ih₁ x w h
      refine ⟨P, by simp [splitAt, halt, hP], fun k => ?_, hP1⟩
      have halt' : (pumpConc C d₀ l₀ idx₀ k).alt l x = .left := halt
      simp only [Concretization.evalPure_alt_eq, halt', Choice.apply_left]
      exact hPk k
    | right =>
      simp only [halt, Choice.apply_right] at h
      obtain ⟨P, hP, hPk, hP1⟩ := ih₂ x w h
      refine ⟨P, by simp [splitAt, halt, hP], fun k => ?_, hP1⟩
      have halt' : (pumpConc C d₀ l₀ idx₀ k).alt l x = .right := halt
      simp only [Concretization.evalPure_alt_eq, halt', Choice.apply_right]
      exact hPk k
  | star l r ih =>
    intro x w h
    rw [evalPure_star_eq_some] at h
    rcases h with ⟨ws, hmap, rfl⟩
    by_cases hcond : x = d₀ ∧ l = l₀
    · rcases hcond with ⟨hx_eq, hl_eq⟩
      subst hx_eq; subst hl_eq
      let m := (C.star l x.1).length
      let f : Fin m → TreeWorld C := fun idx => ⟨_, .step x.2 l idx⟩
      have hch_eq : (downTree C).star l x = (List.finRange m).map f := rfl
      have hfr_split : List.finRange m =
          (List.finRange m).take idx₀.val ++ [idx₀] ++ (List.finRange m).drop (idx₀.val + 1) := by
        have hlt : idx₀.val < (List.finRange m).length := by
          rw [List.length_finRange]; exact idx₀.isLt
        have hget : (List.finRange m)[idx₀.val]'hlt = idx₀ := by ext; simp
        conv_lhs => rw [← List.take_append_drop idx₀.val (List.finRange m)]
        rw [List.drop_eq_getElem_cons hlt, hget]
        simp [List.append_assoc]
      have hch_split : (downTree C).star l x =
          ((downTree C).star l x).take idx₀.val ++ [f idx₀] ++
            ((downTree C).star l x).drop (idx₀.val + 1) := by
        rw [hch_eq, ← List.map_take, ← List.map_drop]
        conv_lhs => rw [hfr_split]
        simp [List.map_append, List.append_assoc]
      rw [hch_split, List.mapM_append, List.mapM_append, List.mapM_cons, List.mapM_nil] at hmap
      cases hb : (((downTree C).star l x).take idx₀.val).mapM ((downTree C).evalPure r) with
      | none => simp [hb] at hmap
      | some wsB =>
        cases ht : (downTree C).evalPure r (f idx₀) with
        | none => simp [hb, ht] at hmap
        | some yP =>
          cases ha : (((downTree C).star l x).drop (idx₀.val + 1)).mapM
              ((downTree C).evalPure r) with
          | none => simp [hb, ht, ha] at hmap
          | some wsA =>
            simp only [hb, ht, ha, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
              Option.some.injEq] at hmap
            subst hmap
            refine ⟨(wsB.flatten, [(yP, wsA.flatten)]), ?_, ?_, ?_⟩
            · simp only [splitAt, and_self, ↓reduceDIte, hb, ha, Option.bind_eq_bind,
                Option.bind_some, Option.pure_def]
              change ((downTree C).evalPure r (f idx₀)).bind _ = _
              rw [ht]
              rfl
            · intro k
              have hpk_list : (pumpConc C x l idx₀ k).star l x =
                  ((downTree C).star l x).take idx₀.val ++
                    List.replicate k (f idx₀) ++
                    ((downTree C).star l x).drop (idx₀.val + 1) := by
                simp only [pumpConc, and_self, decide_true, ↓reduceIte]
                conv_lhs => rw [hfr_split]
                rw [List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
                simp only [↓reduceIte]
                have hflat_other : ∀ (l' : List (Fin m)),
                    (∀ idx ∈ l', idx.val ≠ idx₀.val) →
                    l'.flatMap (fun idx =>
                      if idx.val = idx₀.val then List.replicate k (f idx) else [f idx]) =
                    l'.map f := by
                  intro l' hl'
                  induction l' with
                  | nil => rfl
                  | cons j js ihjs =>
                    have hj : j.val ≠ idx₀.val := hl' j (List.mem_cons_self ..)
                    simp [hj, ihjs (fun z hz => hl' z (List.mem_cons_of_mem _ hz))]
                have hlt_take : ∀ idx ∈ (List.finRange m).take idx₀.val, idx.val ≠ idx₀.val := by
                  intro idx hidx
                  rw [List.mem_iff_getElem] at hidx
                  rcases hidx with ⟨i, hi, rfl⟩
                  simp only [List.length_take, List.length_finRange, lt_min_iff] at hi
                  simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]
                  omega
                have hgt_drop : ∀ idx ∈ (List.finRange m).drop (idx₀.val + 1),
                    idx.val ≠ idx₀.val := by
                  intro idx hidx
                  rw [List.mem_iff_getElem] at hidx
                  rcases hidx with ⟨i, hi, rfl⟩
                  simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]
                  omega
                change ((List.finRange m).take idx₀.val).flatMap (fun idx =>
                    if idx.val = idx₀.val then List.replicate k (f idx) else [f idx]) ++
                  List.replicate k (f idx₀) ++
                  ((List.finRange m).drop (idx₀.val + 1)).flatMap (fun idx =>
                    if idx.val = idx₀.val then List.replicate k (f idx) else [f idx]) = _
                rw [hflat_other _ hlt_take, hflat_other _ hgt_drop]
                simp [hch_eq, List.map_take, List.map_drop]
              have hgt_child : ∀ y ∈ (downTree C).star l x, treeDepth x.2 < treeDepth y.2 := by
                intro y hy
                simp only [downTree, List.mem_map] at hy
                rcases hy with ⟨idx, _, rfl⟩
                simp [treeDepth]
              have heq_mapM : ∀ (ys : List (TreeWorld C)),
                  (∀ y ∈ ys, treeDepth x.2 < treeDepth y.2) →
                  ys.mapM ((pumpConc C x l idx₀ k).evalPure r) =
                    ys.mapM ((downTree C).evalPure r) := by
                intro ys hys
                induction ys with
                | nil => rfl
                | cons y ys ihys =>
                  rw [List.mapM_cons, List.mapM_cons,
                    evalPure_pumpConc_of_gt_depth C x l idx₀ k r
                      (hys y (List.mem_cons_self ..))]
                  cases (downTree C).evalPure r y with
                  | none => rfl
                  | some u => simp [ihys (fun z hz => hys z (List.mem_cons_of_mem _ hz))]
              have hB' : (((downTree C).star l x).take idx₀.val).mapM
                  ((pumpConc C x l idx₀ k).evalPure r) = some wsB := by
                rw [heq_mapM _ (fun y hy => hgt_child y (List.mem_of_mem_take hy)), hb]
              have hA' : (((downTree C).star l x).drop (idx₀.val + 1)).mapM
                  ((pumpConc C x l idx₀ k).evalPure r) = some wsA := by
                rw [heq_mapM _ (fun y hy => hgt_child y (List.mem_of_mem_drop hy)), ha]
              have hT' : (List.replicate k (f idx₀)).mapM
                  ((pumpConc C x l idx₀ k).evalPure r) = some (List.replicate k yP) := by
                have htf : (pumpConc C x l idx₀ k).evalPure r (f idx₀) = some yP := by
                  rw [evalPure_pumpConc_of_gt_depth C x l idx₀ k r
                    (by simp [f, treeDepth]), ht]
                suffices ∀ n : ℕ, (List.replicate n (f idx₀)).mapM
                    ((pumpConc C x l idx₀ k).evalPure r) = some (List.replicate n yP) from this k
                intro n
                induction n with
                | zero => rfl
                | succ n ihn =>
                  rw [List.replicate_succ, List.mapM_cons, htf, ihn]
                  rfl
              rw [evalPure_star_eq_some]
              refine ⟨wsB ++ List.replicate k yP ++ wsA, ?_, ?_⟩
              · simp [hpk_list, List.mapM_append, hB', hT', hA']
              · simp [evalPoly, List.flatten_append, List.append_assoc]
            · simp [evalPoly, List.flatten_append, List.append_assoc]
    · have hchild : ∀ (ys : List (TreeWorld C)) (ws' : List (List α)),
          ys.mapM ((downTree C).evalPure r) = some ws' →
          ∃ ps : List (PumpPoly α),
            ys.mapM (splitAt C d₀ l₀ idx₀ r) = some ps ∧
            (∀ k : ℕ, ys.mapM ((pumpConc C d₀ l₀ idx₀ k).evalPure r) =
              some (ps.map fun P => evalPoly P k)) ∧
            (ps.map fun P => evalPoly P 1) = ws' := by
        intro ys
        induction ys with
        | nil =>
          intro ws' h'
          simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h'
          subst h'
          exact ⟨[], rfl, fun _ => rfl, rfl⟩
        | cons y ys ihys =>
          intro ws' h'
          rw [option_mapM_cons_eq_some] at h'
          rcases h' with ⟨w₁, ws₁, hy, hys', rfl⟩
          obtain ⟨P, hP, hPk, hP1⟩ := ih y w₁ hy
          obtain ⟨Ps, hPs, hPsk, hPs1⟩ := ihys ws₁ hys'
          refine ⟨P :: Ps, ?_, fun k => ?_, by simp [hP1, hPs1]⟩
          · rw [option_mapM_cons_eq_some]; exact ⟨P, Ps, hP, hPs, rfl⟩
          · rw [option_mapM_cons_eq_some]
            exact ⟨evalPoly P k, Ps.map fun Q => evalPoly Q k, hPk k, hPsk k, rfl⟩
      obtain ⟨ps, hps, hpsk, hps1⟩ := hchild _ ws hmap
      refine ⟨foldPoly ps, by simp [splitAt, hcond, hps], fun k => ?_, ?_⟩
      · have hst : (pumpConc C d₀ l₀ idx₀ k).star l x = (downTree C).star l x := by
          simp [pumpConc, hcond]
        rw [evalPure_star_eq_some]
        exact ⟨ps.map fun P => evalPoly P k, by rw [hst, hpsk k], (evalPoly_foldPoly ps k).symm⟩
      · rw [evalPoly_foldPoly, hps1]

/-- When `x` is not an ancestor of `d₀`, `splitAt` produces zero pumped pairs. -/
private theorem splitAt_snd_eq_nil_of_not_isAnc (C : Concretization I L) (d₀ : TreeWorld C)
    (l₀ : L) (idx₀ : Fin (C.star l₀ d₀.1).length) (t : PureSRegex α L) :
    ∀ {x : TreeWorld C} {P : PumpPoly α},
      ¬ IsAnc x d₀ → splitAt C d₀ l₀ idx₀ t x = some P → P.2 = [] := by
  induction t with
  | empty => intro _ _ _ h; simp [splitAt] at h
  | epsilon =>
    intro _ _ _ h; simp only [splitAt, Option.some.injEq] at h; rw [← h]
  | char _ =>
    intro _ _ _ h; simp only [splitAt, Option.some.injEq] at h; rw [← h]
  | concat r₁ r₂ ih₁ ih₂ =>
    intro x P hx h
    simp only [splitAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨A, hA, B, hB, rfl⟩
    have hlen : (concatPoly A B).2.length = 0 := by
      rw [concatPoly_snd_length, ih₁ hx hA, ih₂ hx hB]; rfl
    exact List.eq_nil_of_length_eq_zero hlen
  | alt l r₁ r₂ ih₁ ih₂ =>
    intro x P hx h
    simp only [splitAt] at h
    cases halt : (downTree C).alt l x with
    | left => simp only [halt] at h; exact ih₁ hx h
    | right => simp only [halt] at h; exact ih₂ hx h
  | star l r ih =>
    intro x P hx h
    have hne : ¬ (x = d₀ ∧ l = l₀) := fun hc => hx (hc.1 ▸ isAnc_refl d₀)
    simp only [splitAt, hne, ↓reduceDIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    rcases h with ⟨ps, hps, rfl⟩
    have hall : ∀ Q ∈ ps, Q.2 = [] := by
      have hmem : ∀ (ys : List (TreeWorld C)) (qs : List (PumpPoly α)),
          (∀ y ∈ ys, ¬ IsAnc y d₀) → ys.mapM (splitAt C d₀ l₀ idx₀ r) = some qs →
          ∀ Q ∈ qs, Q.2 = [] := by
        intro ys
        induction ys with
        | nil =>
          intro qs _ hqs
          simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hqs
          subst hqs; intro _ hmem; cases hmem
        | cons y ys ihys =>
          intro qs hys hqs
          rw [option_mapM_cons_eq_some] at hqs
          rcases hqs with ⟨Q, qs', hy, hqs', rfl⟩
          intro R hR
          rcases List.mem_cons.mp hR with rfl | hR'
          · exact ih (hys y (List.mem_cons_self ..)) hy
          · exact ihys qs' (fun z hz => hys z (List.mem_cons_of_mem _ hz)) hqs' R hR'
      exact hmem _ ps (fun y hy hanc => hx (isAnc_step_of_isAnc hy hanc)) hps
    have hlen : (foldPoly ps).2.length = 0 := by
      rw [foldPoly_snd_length]
      clear hps
      induction ps with
      | nil => rfl
      | cons Q qs ihqs =>
        simp [hall Q (List.mem_cons_self ..),
          ihqs (fun R hR => hall R (List.mem_cons_of_mem _ hR))]
    exact List.eq_nil_of_length_eq_zero hlen

private theorem nodup_downTree_star (C : Concretization I L) (l : L) (x : TreeWorld C) :
    ((downTree C).star l x).Nodup := by
  simp only [downTree]
  refine (List.nodup_finRange _).map ?_
  intro i₁ i₂ heq
  have hfin : i₁.val = i₂.val :=
    congrArg (fun z : TreeWorld C =>
      match z with
      | ⟨_, .root _⟩ => 0
      | ⟨_, .step _ _ j⟩ => j.val) heq
  exact Fin.ext hfin

/-- The number of pumped pairs produced by `splitAt` is at most `t.starLabelCount l₀`. -/
private theorem splitAt_snd_length_le [DecidableEq L] (C : Concretization I L) (d₀ : TreeWorld C)
    (l₀ : L) (idx₀ : Fin (C.star l₀ d₀.1).length) (t : PureSRegex α L) :
    ∀ {x : TreeWorld C} {P : PumpPoly α},
      splitAt C d₀ l₀ idx₀ t x = some P → P.2.length ≤ t.starLabelCount l₀ := by
  induction t with
  | empty => intro _ _ h; simp [splitAt] at h
  | epsilon =>
    intro _ _ h; simp only [splitAt, Option.some.injEq] at h; subst h; simp
  | char _ =>
    intro _ _ h; simp only [splitAt, Option.some.injEq] at h; subst h; simp
  | concat r₁ r₂ ih₁ ih₂ =>
    intro x P h
    simp only [splitAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨A, hA, B, hB, rfl⟩
    rw [concatPoly_snd_length]
    simp only [PureSRegex.starLabelCount_eq_count, PureSRegex.starLabelsList_concat,
      List.count_append]
    exact Nat.add_le_add (ih₁ hA) (ih₂ hB)
  | alt l r₁ r₂ ih₁ ih₂ =>
    intro x P h
    simp only [splitAt] at h
    simp only [PureSRegex.starLabelCount_eq_count, PureSRegex.starLabelsList_alt,
      List.count_append]
    cases halt : (downTree C).alt l x with
    | left => simp only [halt] at h; exact (ih₁ h).trans (Nat.le_add_right _ _)
    | right => simp only [halt] at h; exact (ih₂ h).trans (Nat.le_add_left _ _)
  | star l r ih =>
    intro x P h
    by_cases hcond : x = d₀ ∧ l = l₀
    · rcases hcond with ⟨rfl, rfl⟩
      simp only [splitAt, and_self, ↓reduceDIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      rcases h with ⟨_, _, _, _, _, _, rfl⟩
      simp [PureSRegex.starLabelCount_eq_count]
    · simp only [splitAt, hcond, ↓reduceDIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      rcases h with ⟨ps, hps, rfl⟩
      rw [foldPoly_snd_length]
      have huniq : ∀ y₁ ∈ (downTree C).star l x, ∀ y₂ ∈ (downTree C).star l x,
          IsAnc y₁ d₀ → IsAnc y₂ d₀ → y₁ = y₂ := by
        intro y₁ hy₁ y₂ hy₂ h₁ h₂
        simp only [downTree, List.mem_map] at hy₁ hy₂
        rcases hy₁ with ⟨i₁, _, rfl⟩
        rcases hy₂ with ⟨i₂, _, rfl⟩
        exact isAnc_unique_of_eq_depth h₁ h₂ (by simp [treeDepth])
      have hsum : ∀ (ys : List (TreeWorld C)) (qs : List (PumpPoly α)),
          ys.Nodup →
          (∀ y₁ ∈ ys, ∀ y₂ ∈ ys, IsAnc y₁ d₀ → IsAnc y₂ d₀ → y₁ = y₂) →
          ys.mapM (splitAt C d₀ l₀ idx₀ r) = some qs →
          (qs.map fun Q => Q.2.length).sum ≤ r.starLabelCount l₀ := by
        intro ys
        induction ys with
        | nil =>
          intro qs _ _ hqs
          simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hqs
          subst hqs; simp
        | cons y ys ihys =>
          intro qs hnd hun hqs
          rw [List.nodup_cons] at hnd
          rw [option_mapM_cons_eq_some] at hqs
          rcases hqs with ⟨Q, qs', hy, hqs', rfl⟩
          simp only [List.map_cons, List.sum_cons]
          by_cases hya : IsAnc y d₀
          · have hzero : ∀ z ∈ ys, ¬ IsAnc z d₀ := by
              intro z hz hza
              have hzy := hun z (List.mem_cons_of_mem _ hz) y (List.mem_cons_self ..) hza hya
              exact hnd.1 (hzy ▸ hz)
            have hrest0 : (qs'.map fun R => R.2.length).sum = 0 := by
              clear hy ihys hnd hun hya
              induction ys generalizing qs' with
              | nil =>
                simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hqs'
                subst hqs'; rfl
              | cons z zs ihzs =>
                rw [option_mapM_cons_eq_some] at hqs'
                rcases hqs' with ⟨R, qs'', hz, hqs'', rfl⟩
                have hR0 := splitAt_snd_eq_nil_of_not_isAnc C d₀ l₀ idx₀ r
                  (hzero z (List.mem_cons_self ..)) hz
                simp [hR0, ihzs qs'' hqs'' (fun u hu => hzero u (List.mem_cons_of_mem _ hu))]
            rw [hrest0, Nat.add_zero]
            exact ih hy
          · have hQ0 := splitAt_snd_eq_nil_of_not_isAnc C d₀ l₀ idx₀ r hya hy
            rw [hQ0, List.length_nil, Nat.zero_add]
            exact ihys qs' hnd.2 (fun z₁ hz₁ z₂ hz₂ =>
              hun z₁ (List.mem_cons_of_mem _ hz₁) z₂ (List.mem_cons_of_mem _ hz₂)) hqs'
      have hle := hsum _ ps (nodup_downTree_star C l x) huniq hps
      simp only [PureSRegex.starLabelCount_eq_count, PureSRegex.starLabelsList_star,
        List.count_cons] at hle ⊢
      omega

/-- An active star iteration triple `(d, l, idx)` whose body evaluates to a non-empty word. -/
private abbrev StarIter (C : Concretization I L) :=
  Σ d : TreeWorld C, Σ l : L, Fin (C.star l d.1).length

/-- Collects all active star iterations producing non-empty output in `t` at `x`. -/
private noncomputable def activeIters (C : Concretization I L) :
    PureSRegex α L → TreeWorld C → List (StarIter C)
  | .empty, _ => []
  | .epsilon, _ => []
  | .char _, _ => []
  | .concat r₁ r₂, x => activeIters C r₁ x ++ activeIters C r₂ x
  | .alt l r₁ r₂, x =>
      match (downTree C).alt l x with
      | .left => activeIters C r₁ x
      | .right => activeIters C r₂ x
  | .star l r, x =>
      let _ := Classical.propDecidable
      (List.finRange (C.star l x.1).length).flatMap fun idx =>
        let y : TreeWorld C := ⟨_, .step x.2 l idx⟩
        (if (downTree C).evalPure r y = some [] then [] else [⟨x, l, idx⟩]) ++
          activeIters C r y

/-- Every active iteration collected from `t` at `x` has depth at least `treeDepth x.2`. -/
private theorem activeIters_depth_ge (C : Concretization I L) (t : PureSRegex α L) :
    ∀ {x : TreeWorld C} {it : StarIter C},
      it ∈ activeIters C t x → treeDepth x.2 ≤ treeDepth it.1.2 := by
  induction t with
  | empty => intro _ _ h; simp [activeIters] at h
  | epsilon => intro _ _ h; simp [activeIters] at h
  | char _ => intro _ _ h; simp [activeIters] at h
  | concat r₁ r₂ ih₁ ih₂ =>
    intro x it h
    simp only [activeIters, List.mem_append] at h
    rcases h with h₁ | h₂
    · exact ih₁ h₁
    · exact ih₂ h₂
  | alt l r₁ r₂ ih₁ ih₂ =>
    intro x it h
    simp only [activeIters] at h
    cases halt : (downTree C).alt l x with
    | left => simp only [halt] at h; exact ih₁ h
    | right => simp only [halt] at h; exact ih₂ h
  | star l r ih =>
    intro x it h
    simp only [activeIters, List.mem_flatMap, List.mem_append] at h
    rcases h with ⟨idx, _, hmem | hrec⟩
    · split_ifs at hmem
      · cases hmem
      · simp only [List.mem_singleton] at hmem
        subst hmem
        exact le_refl _
    · have hle := ih hrec
      simp only [treeDepth] at hle
      omega

/-- If no active star iteration occurs in `t` at `x`, then the evaluated word has length at most
`t.charCount`. -/
private theorem length_le_charCount_of_activeIters_nil (C : Concretization I L)
    (t : PureSRegex α L) :
    ∀ {x : TreeWorld C} {w : List α},
      (downTree C).evalPure t x = some w → activeIters C t x = [] → w.length ≤ t.charCount := by
  induction t with
  | empty => intro _ _ h _; simp at h
  | epsilon =>
    intro _ _ h _; simp only [Concretization.evalPure_epsilon, Option.some.injEq] at h
    subst h; simp
  | char _ =>
    intro _ _ h _; simp only [Concretization.evalPure_char, Option.some.injEq] at h
    subst h; simp
  | concat r₁ r₂ ih₁ ih₂ =>
    intro x w h hact
    rw [Concretization.evalPure_concat_eq_some] at h
    rcases h with ⟨w₁, w₂, h₁, h₂, rfl⟩
    simp only [activeIters, List.append_eq_nil_iff] at hact
    simp only [List.length_append, PureSRegex.charCount_concat]
    exact Nat.add_le_add (ih₁ h₁ hact.1) (ih₂ h₂ hact.2)
  | alt l r₁ r₂ ih₁ ih₂ =>
    intro x w h hact
    simp only [Concretization.evalPure_alt_eq] at h
    simp only [activeIters] at hact
    simp only [PureSRegex.charCount_alt]
    cases halt : (downTree C).alt l x with
    | left =>
      simp only [halt, Choice.apply_left] at h hact
      exact (ih₁ h hact).trans (Nat.le_add_right _ _)
    | right =>
      simp only [halt, Choice.apply_right] at h hact
      exact (ih₂ h hact).trans (Nat.le_add_left _ _)
  | star l r _ =>
    intro x w h hact
    rw [evalPure_star_eq_some] at h
    rcases h with ⟨ws, hmap, rfl⟩
    have hnil : ∀ u ∈ ws, u = [] := by
      have hall : ∀ idx : Fin (C.star l x.1).length,
          (downTree C).evalPure r ⟨_, .step x.2 l idx⟩ = some [] := by
        intro idx
        by_contra hne
        have hmem : (⟨x, l, idx⟩ : StarIter C) ∈ activeIters C (.star l r) x := by
          simp only [activeIters, List.mem_flatMap, List.mem_append]
          refine ⟨idx, List.mem_finRange idx, Or.inl ?_⟩
          rw [ite_eq_right hne]
          exact List.mem_singleton_self _
        rw [hact] at hmem
        cases hmem
      have hgo : ∀ (idxs : List (Fin (C.star l x.1).length)) (ws' : List (List α)),
          (idxs.map fun idx => (⟨_, .step x.2 l idx⟩ : TreeWorld C)).mapM
            ((downTree C).evalPure r) = some ws' →
          ∀ u ∈ ws', u = [] := by
        intro idxs
        induction idxs with
        | nil =>
          intro ws' h'
          simp only [List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at h'
          subst h'; intro _ hu; cases hu
        | cons idx idxs ihidxs =>
          intro ws' h'
          rw [List.map_cons, option_mapM_cons_eq_some] at h'
          rcases h' with ⟨w₁, ws₁, hw₁, hrest, rfl⟩
          have hw1 : w₁ = [] := Option.some.inj ((hall idx).symm.trans hw₁).symm
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hw1
          · exact ihidxs ws₁ hrest u hu'
      exact hgo (List.finRange _) ws hmap
    have hflat : ws.flatten = [] := by
      clear hmap
      induction ws with
      | nil => rfl
      | cons u us ihus =>
        simp [hnil u (List.mem_cons_self ..), ihus (fun v hv => hnil v (List.mem_cons_of_mem _ hv))]
    simp [hflat]

/-- Any active star iteration in `t` at `x` yields a non-empty concatenation of pumped factors. -/
private theorem polyYs_pos_of_mem_activeIters (C : Concretization I L) (d₀ : TreeWorld C) (l₀ : L)
    (idx₀ : Fin (C.star l₀ d₀.1).length) (t : PureSRegex α L) :
    ∀ {x : TreeWorld C} {P : PumpPoly α},
      ⟨d₀, l₀, idx₀⟩ ∈ activeIters C t x →
      splitAt C d₀ l₀ idx₀ t x = some P →
      1 ≤ (polyYs P).length := by
  induction t with
  | empty => intro _ _ h _; simp [activeIters] at h
  | epsilon => intro _ _ h _; simp [activeIters] at h
  | char _ => intro _ _ h _; simp [activeIters] at h
  | concat r₁ r₂ ih₁ ih₂ =>
    intro x P hmem hsp
    simp only [activeIters, List.mem_append] at hmem
    simp only [splitAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hsp
    rcases hsp with ⟨A, hA, B, hB, rfl⟩
    rw [polyYs_concatPoly, List.length_append]
    rcases hmem with h₁ | h₂
    · have := ih₁ h₁ hA; omega
    · have := ih₂ h₂ hB; omega
  | alt l r₁ r₂ ih₁ ih₂ =>
    intro x P hmem hsp
    simp only [activeIters] at hmem
    simp only [splitAt] at hsp
    cases halt : (downTree C).alt l x with
    | left => simp only [halt] at hmem hsp; exact ih₁ hmem hsp
    | right => simp only [halt] at hmem hsp; exact ih₂ hmem hsp
  | star l r ih =>
    intro x P hmem hsp
    by_cases hcond : x = d₀ ∧ l = l₀
    · rcases hcond with ⟨rfl, rfl⟩
      simp only [splitAt, and_self, ↓reduceDIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hsp
      rcases hsp with ⟨_, _, yP, hyP, _, _, rfl⟩
      simp only [activeIters, List.mem_flatMap, List.mem_append] at hmem
      rcases hmem with ⟨idx, _, hhere | hrec⟩
      · split_ifs at hhere with hev
        · cases hhere
        · simp only [List.mem_singleton] at hhere
          have hidx : idx = idx₀ := by
            have := congrArg (fun z : StarIter C => z.2.2.val) hhere
            exact Fin.ext this.symm
          subst hidx
          have hne : yP ≠ [] := by
            intro hnil
            rw [hnil] at hyP
            exact hev hyP
          simp only [polyYs, List.map_singleton, List.flatten_singleton]
          exact List.length_pos_iff.mpr hne
      · have hge := activeIters_depth_ge C r hrec
        simp only [treeDepth] at hge
        omega
    · simp only [activeIters, List.mem_flatMap, List.mem_append] at hmem
      rcases hmem with ⟨idx, _, hhere | hrec⟩
      · split_ifs at hhere
        · cases hhere
        · simp only [List.mem_singleton] at hhere
          exfalso
          have hx : d₀ = x := congrArg Sigma.fst hhere
          subst hx
          have hl : l₀ = l := congrArg (fun z : StarIter C => z.2.1) hhere
          exact hcond ⟨rfl, hl.symm⟩
      · simp only [splitAt, hcond, ↓reduceDIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at hsp
        rcases hsp with ⟨ps, hps, rfl⟩
        rw [polyYs_foldPoly]
        have hchild_mem : (⟨_, .step x.2 l idx⟩ : TreeWorld C) ∈ (downTree C).star l x := by
          simp only [downTree, List.mem_map]
          exact ⟨idx, List.mem_finRange idx, rfl⟩
        have hfind : ∀ (ys : List (TreeWorld C)) (qs : List (PumpPoly α)) (y : TreeWorld C),
            y ∈ ys → ys.mapM (splitAt C d₀ l₀ idx₀ r) = some qs →
            ∃ Q ∈ qs, splitAt C d₀ l₀ idx₀ r y = some Q := by
          intro ys
          induction ys with
          | nil => intro _ _ hy; cases hy
          | cons z zs ihzs =>
            intro qs y hy hqs
            rw [option_mapM_cons_eq_some] at hqs
            rcases hqs with ⟨Q, qs', hz, hqs', rfl⟩
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact ⟨Q, List.mem_cons_self .., hz⟩
            · obtain ⟨Q', hQ'mem, hQ'eq⟩ := ihzs qs' y hy' hqs'
              exact ⟨Q', List.mem_cons_of_mem _ hQ'mem, hQ'eq⟩
        obtain ⟨Q, hQmem, hQeq⟩ := hfind _ ps _ hchild_mem hps
        have hQpos := ih hrec hQeq
        have hle : (polyYs Q).length ≤ (ps.map polyYs).flatten.length := by
          have : polyYs Q ∈ ps.map polyYs := List.mem_map_of_mem hQmem
          clear hps hQmem hQeq hQpos
          induction ps with
          | nil => cases this
          | cons R rs ihrs =>
            simp only [List.map_cons, List.flatten_cons, List.length_append]
            rcases List.mem_cons.mp this with heq | hmem'
            · rw [heq]; exact Nat.le_add_right _ _
            · exact (ihrs hmem').trans (Nat.le_add_left _ _)
        omega

/-- If `(d₀, l₀, idx₀)` has maximum depth among all active iterations in `t` at `x`, then the total
length of all pumped factors is at most `t.charCount`. -/
private theorem polyYs_length_le_charCount_of_max_depth (C : Concretization I L)
    (d₀ : TreeWorld C) (l₀ : L) (idx₀ : Fin (C.star l₀ d₀.1).length) (t : PureSRegex α L) :
    ∀ {x : TreeWorld C} {P : PumpPoly α},
      (∀ it ∈ activeIters C t x, treeDepth it.1.2 ≤ treeDepth d₀.2) →
      splitAt C d₀ l₀ idx₀ t x = some P →
      (polyYs P).length ≤ t.charCount := by
  induction t with
  | empty => intro _ _ _ h; simp [splitAt] at h
  | epsilon =>
    intro _ _ _ h; simp only [splitAt, Option.some.injEq] at h; subst h; simp [polyYs]
  | char _ =>
    intro _ _ _ h; simp only [splitAt, Option.some.injEq] at h; subst h; simp [polyYs]
  | concat r₁ r₂ ih₁ ih₂ =>
    intro x P hmax hsp
    simp only [splitAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hsp
    rcases hsp with ⟨A, hA, B, hB, rfl⟩
    rw [polyYs_concatPoly, List.length_append, PureSRegex.charCount_concat]
    exact Nat.add_le_add
      (ih₁ (fun it hit => hmax it (by simp [activeIters, hit])) hA)
      (ih₂ (fun it hit => hmax it (by simp [activeIters, hit])) hB)
  | alt l r₁ r₂ ih₁ ih₂ =>
    intro x P hmax hsp
    simp only [splitAt] at hsp
    simp only [activeIters] at hmax
    rw [PureSRegex.charCount_alt]
    cases halt : (downTree C).alt l x with
    | left =>
      simp only [halt] at hmax hsp
      exact (ih₁ hmax hsp).trans (Nat.le_add_right _ _)
    | right =>
      simp only [halt] at hmax hsp
      exact (ih₂ hmax hsp).trans (Nat.le_add_left _ _)
  | star l r ih =>
    intro x P hmax hsp
    by_cases hcond : x = d₀ ∧ l = l₀
    · rcases hcond with ⟨rfl, rfl⟩
      simp only [splitAt, and_self, ↓reduceDIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hsp
      rcases hsp with ⟨_, _, yP, hyP, _, _, rfl⟩
      set target : TreeWorld C := ⟨_, .step x.2 l ⟨idx₀.val, idx₀.isLt⟩⟩
      have hact_nil : activeIters C r target = [] := by
        cases hlist : activeIters C r target with
        | nil => rfl
        | cons it rest =>
          have hit_in : it ∈ activeIters C r target := by rw [hlist]; exact List.mem_cons_self ..
          have hge := activeIters_depth_ge C r hit_in
          have hle := hmax it (by
            simp only [activeIters, List.mem_flatMap, List.mem_append]
            exact ⟨idx₀, List.mem_finRange idx₀, Or.inr hit_in⟩)
          simp only [target, treeDepth] at hge
          omega
      simp only [polyYs, List.map_singleton, List.flatten_singleton, PureSRegex.charCount_star]
      exact length_le_charCount_of_activeIters_nil C r hyP hact_nil
    · simp only [splitAt, hcond, ↓reduceDIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hsp
      rcases hsp with ⟨ps, hps, rfl⟩
      rw [polyYs_foldPoly, PureSRegex.charCount_star]
      have hmax_child : ∀ y ∈ (downTree C).star l x,
          ∀ it ∈ activeIters C r y, treeDepth it.1.2 ≤ treeDepth d₀.2 := by
        intro y hy it hit
        simp only [downTree, List.mem_map] at hy
        rcases hy with ⟨idx, _, rfl⟩
        exact hmax it (by
          simp only [activeIters, List.mem_flatMap, List.mem_append]
          exact ⟨idx, List.mem_finRange idx, Or.inr hit⟩)
      have huniq : ∀ y₁ ∈ (downTree C).star l x, ∀ y₂ ∈ (downTree C).star l x,
          IsAnc y₁ d₀ → IsAnc y₂ d₀ → y₁ = y₂ := by
        intro y₁ hy₁ y₂ hy₂ h₁ h₂
        simp only [downTree, List.mem_map] at hy₁ hy₂
        rcases hy₁ with ⟨i₁, _, rfl⟩
        rcases hy₂ with ⟨i₂, _, rfl⟩
        exact isAnc_unique_of_eq_depth h₁ h₂ (by simp [treeDepth])
      have hsum : ∀ (ys : List (TreeWorld C)) (qs : List (PumpPoly α)),
          ys.Nodup →
          (∀ y ∈ ys, ∀ it ∈ activeIters C r y, treeDepth it.1.2 ≤ treeDepth d₀.2) →
          (∀ y₁ ∈ ys, ∀ y₂ ∈ ys, IsAnc y₁ d₀ → IsAnc y₂ d₀ → y₁ = y₂) →
          ys.mapM (splitAt C d₀ l₀ idx₀ r) = some qs →
          (qs.map polyYs).flatten.length ≤ r.charCount := by
        intro ys
        induction ys with
        | nil =>
          intro qs _ _ _ hqs
          simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hqs
          subst hqs; simp
        | cons y ys ihys =>
          intro qs hnd hmc hun hqs
          rw [List.nodup_cons] at hnd
          rw [option_mapM_cons_eq_some] at hqs
          rcases hqs with ⟨Q, qs', hy, hqs', rfl⟩
          simp only [List.map_cons, List.flatten_cons, List.length_append]
          by_cases hya : IsAnc y d₀
          · have hzero : ∀ z ∈ ys, ¬ IsAnc z d₀ := by
              intro z hz hza
              have hzy := hun z (List.mem_cons_of_mem _ hz) y (List.mem_cons_self ..) hza hya
              exact hnd.1 (hzy ▸ hz)
            have hrest0 : (qs'.map polyYs).flatten = [] := by
              clear hy ihys hnd hmc hun hya
              induction ys generalizing qs' with
              | nil =>
                simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hqs'
                subst hqs'; rfl
              | cons z zs ihzs =>
                rw [option_mapM_cons_eq_some] at hqs'
                rcases hqs' with ⟨R, qs'', hz, hqs'', rfl⟩
                have hR0 := splitAt_snd_eq_nil_of_not_isAnc C d₀ l₀ idx₀ r
                  (hzero z (List.mem_cons_self ..)) hz
                simp [polyYs, hR0,
                  ihzs qs'' hqs'' (fun u hu => hzero u (List.mem_cons_of_mem _ hu))]
            rw [hrest0, List.length_nil, Nat.add_zero]
            exact ih (hmc y (List.mem_cons_self ..)) hy
          · have hQ0 := splitAt_snd_eq_nil_of_not_isAnc C d₀ l₀ idx₀ r hya hy
            simp only [polyYs, hQ0, List.map_nil, List.flatten_nil, List.length_nil, Nat.zero_add]
            exact ihys qs' hnd.2 (fun z hz => hmc z (List.mem_cons_of_mem _ hz))
              (fun z₁ hz₁ z₂ hz₂ =>
                hun z₁ (List.mem_cons_of_mem _ hz₁) z₂ (List.mem_cons_of_mem _ hz₂)) hqs'
      exact hsum _ ps (nodup_downTree_star C l x) hmax_child huniq hps

/-- Every non-empty list of star iterations contains one maximizing `treeDepth`. -/
private theorem exists_max_depth_iter {C : Concretization I L}
    (l : List (StarIter C)) (hne : l ≠ []) :
    ∃ it ∈ l, ∀ it' ∈ l, treeDepth it'.1.2 ≤ treeDepth it.1.2 := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil =>
      exact ⟨a, List.mem_cons_self .., fun _ h => by rw [List.mem_singleton.mp h]⟩
    | cons b bs =>
      obtain ⟨m, hm, hmax⟩ := ih (List.cons_ne_nil b bs)
      by_cases hle : treeDepth m.1.2 ≤ treeDepth a.1.2
      · refine ⟨a, List.mem_cons_self .., fun it hit => ?_⟩
        rcases List.mem_cons.mp hit with rfl | hit'
        · exact le_refl _
        · exact (hmax it hit').trans hle
      · refine ⟨m, List.mem_cons_of_mem _ hm, fun it hit => ?_⟩
        rcases List.mem_cons.mp hit with rfl | hit'
        · omega
        · exact hmax it hit'

/-- Core pumping decomposition for a pure sregex `s` and word `w ∈ s.lang` with `w.length > s.size`.
-/
private theorem exists_pumpPoly_of_mem_lang [DecidableEq L] (s : PureSRegex α L) {w : List α}
    (hw : w ∈ s.lang) (hlen : s.size < w.length) :
    ∃ P : PumpPoly α,
      evalPoly P 1 = w ∧
      P.2.length ≤ s.maxLabelCount ∧
      1 ≤ (polyYs P).length ∧
      (polyYs P).length ≤ s.size ∧
      ∀ k : ℕ, evalPoly P k ∈ s.lang := by
  rw [PureSRegex.mem_lang_iff] at hw
  rcases hw with ⟨I, C, hC⟩
  have htree : (downTree C).evalPure s (downTree C).init = some w := by
    rw [evalPure_downTree]
    exact hC
  have hact_ne : activeIters C s (downTree C).init ≠ [] := by
    intro hnil
    have hle := length_le_charCount_of_activeIters_nil C s htree hnil
    have hcs := s.charCount_le_size
    omega
  obtain ⟨⟨d₀, l₀, idx₀⟩, hmem, hmax⟩ := exists_max_depth_iter _ hact_ne
  obtain ⟨P, hP, hPk, hP1⟩ := splitAt_spec C d₀ l₀ idx₀ s (downTree C).init w htree
  have hlen_pairs : P.2.length ≤ s.maxLabelCount :=
    (splitAt_snd_length_le C d₀ l₀ idx₀ s hP).trans (s.starLabelCount_le_maxLabelCount l₀)
  have hpos : 1 ≤ (polyYs P).length :=
    polyYs_pos_of_mem_activeIters C d₀ l₀ idx₀ s hmem hP
  have hbound : (polyYs P).length ≤ s.size :=
    (polyYs_length_le_charCount_of_max_depth C d₀ l₀ idx₀ s hmax hP).trans s.charCount_le_size
  refine ⟨P, hP1, hlen_pairs, hpos, hbound, fun k => ?_⟩
  exact evalPure_mem_lang (pumpConc C d₀ l₀ idx₀ k) s (hPk k)

/-- Pads a `PumpPoly` of length `≤ q` to `Fin q → List α` arrays preserving `pumpWord` and
`pumpFactors`. -/
private theorem pumpPoly_to_fin {q : ℕ} (P : PumpPoly α) (hq : P.2.length ≤ q) :
    ∃ y x : Fin q → List α,
      pumpFactors y = polyYs P ∧
      ∀ k : ℕ, pumpWord P.1 y x k = evalPoly P k := by
  let y : Fin q → List α := fun i =>
    if h : i.val < P.2.length then (P.2[i.val]'h).1 else []
  let x : Fin q → List α := fun i =>
    if h : i.val < P.2.length then (P.2[i.val]'h).2 else []
  have hmap_pair : ∀ (f : List α × List α → List α) (_ : f ([], []) = []),
      ((List.finRange q).map fun i => f (y i, x i)).flatten = (P.2.map f).flatten := by
    intro f hf
    have hsplit : List.finRange q =
        (List.finRange q).take P.2.length ++ (List.finRange q).drop P.2.length :=
      (List.take_append_drop P.2.length (List.finRange q)).symm
    rw [hsplit, List.map_append, List.flatten_append]
    have htail : (((List.finRange q).drop P.2.length).map fun i => f (y i, x i)).flatten = [] := by
      have hall : ∀ i ∈ (List.finRange q).drop P.2.length, f (y i, x i) = [] := by
        intro i hi
        rw [List.mem_iff_getElem] at hi
        rcases hi with ⟨j, hj, rfl⟩
        have hge : ¬ (P.2.length + j < P.2.length) := by omega
        simp only [List.getElem_drop, List.getElem_finRange]
        simp [y, x, hge, hf]
      generalize (List.finRange q).drop P.2.length = ls at hall ⊢
      induction ls with
      | nil => rfl
      | cons a as ihas =>
        simp [hall a (List.mem_cons_self ..),
          ihas (fun b hb => hall b (List.mem_cons_of_mem _ hb))]
    rw [htail, List.append_nil]
    congr 1
    refine List.ext_getElem (by simp [Nat.min_eq_left hq]) fun i hi₁ hi₂ => ?_
    simp only [List.length_map, List.length_take, List.length_finRange,
      Nat.min_eq_left hq] at hi₁
    simp [y, x, hi₁]
  refine ⟨y, x, ?_, fun k => ?_⟩
  · unfold pumpFactors polyYs
    simpa using hmap_pair Prod.fst rfl
  · unfold pumpWord evalPoly
    congr 1
    exact hmap_pair (fun p => (List.replicate k p.1).flatten ++ p.2) (by simp)

/-- Sharp repair 1 of the quantitative Pumping Lemma (`main.tex:520-521`): for any pure sregex `s`,
taking `p = s.size` and `q = s.maxLabelCount + 1` satisfies ALL THREE pumping conditions,
including `|x₀| + |y₁ ⋯ y_q| ≤ p`. -/
theorem pumping_lemma_pure_sharp_succ [DecidableEq L] (s : PureSRegex α L) {w : List α}
    (hw : w ∈ s.lang) (hlen : s.size < w.length) :
    ∃ (x₀ : List α) (y x : Fin (s.maxLabelCount + 1) → List α),
      pumpWord x₀ y x 1 = w ∧
      1 ≤ (pumpFactors y).length ∧
      x₀.length + (pumpFactors y).length ≤ s.size ∧
      ∀ k : ℕ, pumpWord x₀ y x k ∈ s.lang := by
  obtain ⟨P, hP1, hPlen, hPpos, hPbound, hPk⟩ := exists_pumpPoly_of_mem_lang s hw hlen
  let P' : PumpPoly α := ([], ([], P.1) :: P.2)
  have hP'eval : ∀ k : ℕ, evalPoly P' k = evalPoly P k := fun k => by simp [P', evalPoly]
  have hP'ys : polyYs P' = polyYs P := by simp [P', polyYs]
  have hP'len : P'.2.length ≤ s.maxLabelCount + 1 := by simp [P']; omega
  obtain ⟨y, x, hys, hpw⟩ := pumpPoly_to_fin P' hP'len
  refine ⟨[], y, x, ?_, ?_, ?_, ?_⟩
  · rw [hpw 1, hP'eval 1, hP1]
  · rw [hys, hP'ys]; exact hPpos
  · rw [List.length_nil, Nat.zero_add, hys, hP'ys]; exact hPbound
  · intro k; rw [hpw k, hP'eval k]; exact hPk k

/-- Sharp repair 2 of the quantitative Pumping Lemma (`main.tex:520-521`): for any pure sregex `s`,
taking `p = s.size` and `q = s.maxLabelCount` satisfies `1 ≤ |y₁ ⋯ y_q| ≤ p` and pumping for all
`k : ℕ` (without the `|x₀|` term in condition 2). -/
theorem pumping_lemma_pure_sharp_no_prefix [DecidableEq L] (s : PureSRegex α L) {w : List α}
    (hw : w ∈ s.lang) (hlen : s.size < w.length) :
    ∃ (x₀ : List α) (y x : Fin s.maxLabelCount → List α),
      pumpWord x₀ y x 1 = w ∧
      1 ≤ (pumpFactors y).length ∧
      (pumpFactors y).length ≤ s.size ∧
      ∀ k : ℕ, pumpWord x₀ y x k ∈ s.lang := by
  obtain ⟨P, hP1, hPlen, hPpos, hPbound, hPk⟩ := exists_pumpPoly_of_mem_lang s hw hlen
  obtain ⟨y, x, hys, hpw⟩ := pumpPoly_to_fin P hPlen
  refine ⟨P.1, y, x, ?_, ?_, ?_, ?_⟩
  · rw [hpw 1, hP1]
  · rw [hys]; exact hPpos
  · rw [hys]; exact hPbound
  · intro k; rw [hpw k]; exact hPk k

end PumpingConstruction

/-- **Theorem `thm:pumping` (`main.tex:513-519`)**: Pumping Lemma for pure synchronized languages.
For every pure synchronized language `Lang` (over any label type `L`), there exist constants
`p, q : ℕ` such that every word `w ∈ Lang` with `|w| > p` decomposes as
`w = x₀ y₁ x₁ ⋯ y_q x_q` with `1 ≤ |y₁ ⋯ y_q|`, `|x₀| + |y₁ ⋯ y_q| ≤ p`, and
`x₀ y₁^k x₁ ⋯ y_q^k x_q ∈ Lang` for all `k : ℕ`. -/
theorem pumping_lemma_pure {α : Type u} {L : Type v} {Lang : Language α}
    (hL : IsPureSynchronized L Lang) :
    ∃ p q : ℕ, ∀ w ∈ Lang, p < w.length →
      ∃ (x₀ : List α) (y x : Fin q → List α),
        pumpWord x₀ y x 1 = w ∧
        1 ≤ (pumpFactors y).length ∧
        x₀.length + (pumpFactors y).length ≤ p ∧
        ∀ k : ℕ, pumpWord x₀ y x k ∈ Lang := by
  classical
  rw [isPureSynchronized_iff] at hL
  rcases hL with ⟨s, rfl⟩
  exact ⟨s.size, s.maxLabelCount + 1, fun w hw hlen =>
    pumping_lemma_pure_sharp_succ s hw hlen⟩

end

end Papers.arxiv_2608_18007
