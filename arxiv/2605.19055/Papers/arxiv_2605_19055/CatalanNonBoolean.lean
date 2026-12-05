module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami,
   Bart M. P. Jansen, Victor Lagerkvist, and Magnus Wahlström, "Super-linear Lower Bounds for CSP
   Non-Redundancy via Shrinking Instances", arXiv:2605.19055 (v2),
   https://arxiv.org/abs/2605.19055. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19055.Defs
public import Papers.arxiv_2605_19055.Shrinking
public import Papers.arxiv_2605_19055.GirthAndBoxProduct
public import Papers.arxiv_2605_19055.BoolBCK

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand

/-!
# Lower Bounds for Non-Boolean Predicates via Catalan Identities

Formalization of Appendix C (`\label{app:non-Boolean}`) of Joshua Brakensiek, Venkatesan
Guruswami, Bart M. P. Jansen, Victor Lagerkvist, and Magnus Wahlström, *"Super-linear Lower Bounds
for CSP Non-Redundancy via Shrinking Instances"* (`arXiv:2605.19055v2`).

## Main declarations

- `CancelStep`, `IsReduced`, `reduceWord`, `reduceWord_isReduced`,
  `reflTransGen_cancelStep_reduceWord`, `reduceWord_eq_of_cancelStep`,
  `unique_normal_form_cancelStep`, `reduceWord_example`: the adjacent-pair word cancellation game
  and uniqueness of its reduced normal form.
- `cat5Pred`, `cat5SupPred`, `cat5Pred_ssubset_sup`, `cat5Matrix`, `reduceWord_cat5Matrix_row`,
  `zero_notMem_cat5Pred`, `cat5ToBoolBCK`, `isSubstructure_cat5_boolBCK_tuples`,
  `isSubstructure_cat5_boolBCK`: the ternary Catalan predicate
  $\mathrm{Cat}_5 \subsetneq \mathrm{Cat}_5^+ \subseteq \{0, 1, 2\}^5$, its $5 \times 5$ witness
  matrix, and its $1$-ary substructure embedding into $\mathrm{BoolBCK} \mid \mathrm{BoolBCK}^+$.
- `p1Pred`, `q1Pred`, `p2Pred`, `q2Pred`, `p3Pred`, `q3Pred`, `bck20TernaryPred`: coordinate
  projections $P_1 \mid Q_1$, $P_2 \mid Q_2$, $P_3 \mid Q_3$ of
  $\mathrm{Cat}_5 \mid \mathrm{Cat}_5^+$ and the ternary predicate $\pi_{\{3,4,5\}}\mathrm{Cat}_5$,
  together with `condNrd_p1_q1_eq_projPred`, `condNrd_p2_q2_eq_projPred`,
  `condNrd_p3_q3_eq_projPred`, and `nrd_bck20TernaryPred_eq_projPred`.
- `isSubstructure_r1_s1_p1_q1`, `exists_isSubstructure_r1_s1_p1_q1`,
  `isSubstructure_r1_s1_p2_q2`, `exists_isSubstructure_r1_s1_p2_q2`,
  `isSubstructure_r2_s2_p3_q3`, `exists_isSubstructure_r2_s2_p3_q3`: $\mathcal{I}$-substructure
  witnesses from $R_1 \mid S_1$ and $R_2 \mid S_2$ into $P_1 \mid Q_1$, $P_2 \mid Q_2$, and
  $P_3 \mid Q_3$.
- `condNrd_lower_bound_of_r1_s1_substructure`, `condNrd_p1_q1_lower_bound`,
  `condNrd_p2_q2_lower_bound`, `condNrd_p3_q3_lower_bound`, `condNrd_proj4_cat5_lower_bound`:
  super-linear conditional non-redundancy lower bounds $\Omega(n^{4/3})$ for $P_1 \mid Q_1$ and
  $P_2 \mid Q_2$ and $\Omega(n^{6/5})$ for $P_3 \mid Q_3$ and
  $\pi_{[4]}\mathrm{Cat}_5 \mid \pi_{[4]}\mathrm{Cat}_5^+$.

## Source correspondence

- `\label{app:non-Boolean}` (Appendix C, word cancellation game): `CancelStep`, `IsReduced`,
  `reduceWord`, `reduceWord_isReduced`, `reflTransGen_cancelStep_reduceWord`,
  `reduceWord_eq_of_cancelStep`, `unique_normal_form_cancelStep`, `reduceWord_example`
- `\label{eq:cat5}` (Appendix C): `cat5Pred`, `cat5SupPred`, `cat5Pred_ssubset_sup`,
  `cat5Matrix`, `reduceWord_cat5Matrix_row`, `zero_notMem_cat5Pred`, `cat5ToBoolBCK`,
  `isSubstructure_cat5_boolBCK_tuples`, `isSubstructure_cat5_boolBCK`
- `\label{thm:cat5}` (Appendix C, Theorem C.1): `condNrd_proj4_cat5_lower_bound`
- Projections $P_1 \mid Q_1$, $P_2 \mid Q_2$, $P_3 \mid Q_3$ and Remark C.2 (Appendix C):
  `p1Pred`, `q1Pred`, `p2Pred`, `q2Pred`, `p3Pred`, `q3Pred`, `bck20TernaryPred`,
  `condNrd_p1_q1_eq_projPred`, `condNrd_p2_q2_eq_projPred`, `condNrd_p3_q3_eq_projPred`,
  `nrd_bck20TernaryPred_eq_projPred`
- `\label{thm:catalan-cousins}` (Appendix C, Theorem C.3):
  `condNrd_lower_bound_of_r1_s1_substructure`, `condNrd_p1_q1_lower_bound`,
  `condNrd_p2_q2_lower_bound`, `condNrd_p3_q3_lower_bound`
- `\label{lem:P1Q1}` (Appendix C, Lemma C.4): `isSubstructure_r1_s1_p1_q1`,
  `exists_isSubstructure_r1_s1_p1_q1`
- `\label{lem:P2Q2}` (Appendix C, Lemma C.5): `isSubstructure_r1_s1_p2_q2`,
  `exists_isSubstructure_r1_s1_p2_q2`
- `\label{lem:P3Q3}` (Appendix C, Lemma C.7): `isSubstructure_r2_s2_p3_q3`,
  `exists_isSubstructure_r2_s2_p3_q3`

## Formalization notes

1. **Theorem C.1 (`\label{thm:cat5}`, `ipec26-full.tex:1170-1172`, `arXiv:2605.19055v2`)**:
   States $\mathrm{NRD}(\pi_{[4]}\mathrm{Cat}_5 \mid \pi_{[4]}\mathrm{Cat}_5^{+}, n) \ge n^{6/5}$
   without the asymptotic $\Omega(\cdot)$ constant factor (unlike Theorem C.3 and Theorem 4.6).
   Without a positive constant factor, the literal inequality fails at small $n$: for instance,
   at $n = 2$, any conditionally non-redundant instance of $P_3 \mid Q_3$ on $2$ vertices has only
   constant hyperedges (since a non-constant edge forces its separating assignment to be
   identically $0$), so $\mathrm{NRD}(P_3 \mid Q_3, 2) \le 2 < 2^{6/5}$
   (`erratum_condNrd_p3_q3_two_lt`). Here `condNrd_proj4_cat5_lower_bound` states the repaired
   asymptotic lower bound $\exists c > 0, \exists N_0, \forall n \ge N_0, c \cdot n^{6/5} \le
   \mathrm{NRD}(\pi_{[4]}\mathrm{Cat}_5 \mid \pi_{[4]}\mathrm{Cat}_5^{+}, n)$.
2. **Lemmas C.4 and C.5 (`\label{lem:P1Q1}`, `\label{lem:P2Q2}`, `ipec26-full.tex:1222-1288`,
   `arXiv:2605.19055v2`)**:
   First, the statements of both Lemma C.4 and Lemma C.5 write $\mathcal{I} = \{I_1, I_2, I_3\}$
   "each of size $3$", whereas their proofs construct subsets of $[3]$ of size $2$ (sets of
   size $3$ equal $[3]$ and provide no projection shrinkage). Second, in the proof of Lemma C.5
   (`\label{lem:P2Q2}`, `ipec26-full.tex:1267-1287`), the printed lookup table for
   $\Sigma : S_1 \to Q_2$ transposes the second and third output coordinates (e.g., mapping
   $(0, 1, 0) \mapsto (2, 2, 0) \notin Q_2$ and $(0, 0, 1) \mapsto (1, 0, 2) \notin Q_2$, whereas
   $(2, 0, 2)$ and $(1, 2, 0)$ belong to $P_2$), and line 1287 copy-pasted
   $(\{1, 2\}, \{2, 3\}, \{1, 3\})$ from Lemma C.4 whereas after swapping output coordinates $2$
   and $3$ the output coordinates depend on $(\{2, 3\}, \{1, 3\}, \{1, 2\})$.
   Transposing the second and third output coordinates (0-indexed coordinates `1` and `2`) yields
   a valid substructure witness for $\mathcal{I} = (\{2, 3\}, \{1, 3\}, \{1, 2\})$
   (`![{1, 2}, {0, 2}, {0, 1}]`), formalized in `isSubstructure_r1_s1_p2_q2` and
   `exists_isSubstructure_r1_s1_p2_q2`.
-/

public section

namespace Papers.arxiv_2605_19055

/-! ### Word Cancellation Game -/

/-- One adjacent-pair deletion step `w₁ ++ [a, a] ++ w₂ → w₁ ++ w₂` in the word cancellation
game. -/
@[expose] def CancelStep {D : Type*} (u v : List D) : Prop :=
  ∃ (w₁ w₂ : List D) (a : D), u = w₁ ++ [a, a] ++ w₂ ∧ v = w₁ ++ w₂

/-- A word is reduced if it contains no two equal adjacent symbols. -/
inductive IsReduced {D : Type*} : List D → Prop
  | nil : IsReduced []
  | single (a : D) : IsReduced [a]
  | cons_cons {a b : D} {l : List D} : a ≠ b → IsReduced (b :: l) → IsReduced (a :: b :: l)

/-- Stack-based canonical reducer for the adjacent-pair word cancellation game. -/
@[expose] def reduceWord {D : Type*} [DecidableEq D] (w : List D) : List D :=
  w.foldr (fun a acc ↦ match acc with
    | [] => [a]
    | b :: t => if a = b then t else a :: b :: t) []

private lemma reduceWord_nil {D : Type*} [DecidableEq D] :
    reduceWord ([] : List D) = [] := rfl

private lemma reduceWord_cons {D : Type*} [DecidableEq D] (a : D) (w : List D) :
    reduceWord (a :: w) = match reduceWord w with
      | [] => [a]
      | b :: t => if a = b then t else a :: b :: t := rfl

private lemma isReduced_iff_isChain {D : Type*} (l : List D) :
    IsReduced l ↔ l.IsChain (· ≠ ·) := by
  induction l with
  | nil => exact ⟨fun _ ↦ List.isChain_nil, fun _ ↦ IsReduced.nil⟩
  | cons a l ih =>
    cases l with
    | nil => exact ⟨fun _ ↦ List.isChain_singleton a, fun _ ↦ IsReduced.single a⟩
    | cons b t =>
      rw [List.isChain_cons_cons, ← ih]
      exact ⟨fun h ↦ by cases h with | cons_cons hab hbl => exact ⟨hab, hbl⟩,
        fun ⟨hab, hbl⟩ ↦ IsReduced.cons_cons hab hbl⟩

private lemma not_cancelStep_of_isReduced {D : Type*} {u v : List D}
    (hu : IsReduced u) (hstep : CancelStep u v) : False := by
  obtain ⟨w₁, w₂, a, rfl, -⟩ := hstep
  rw [isReduced_iff_isChain] at hu
  induction w₁ with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.isChain_cons_cons] at hu
    exact hu.1 rfl
  | cons c w₁ ih =>
    simp only [List.cons_append] at hu
    exact ih (List.IsChain.tail hu)

/-- `reduceWord w` is always reduced (contains no equal adjacent symbols). -/
theorem reduceWord_isReduced {D : Type*} [DecidableEq D] (w : List D) :
    IsReduced (reduceWord w) := by
  induction w with
  | nil => exact IsReduced.nil
  | cons a w ih =>
    rw [reduceWord_cons]
    cases h : reduceWord w with
    | nil => exact IsReduced.single a
    | cons b t =>
      dsimp only
      rw [h] at ih
      split_ifs with hab
      · cases ih with
        | single => exact IsReduced.nil
        | cons_cons _ ht => exact ht
      · exact IsReduced.cons_cons hab ih

private lemma cancelStep_cons {D : Type*} (c : D) {u v : List D}
    (h : CancelStep u v) : CancelStep (c :: u) (c :: v) := by
  obtain ⟨w₁, w₂, a, rfl, rfl⟩ := h
  exact ⟨c :: w₁, w₂, a, rfl, rfl⟩

private lemma reflTransGen_cancelStep_cons {D : Type*} (c : D) {u v : List D}
    (h : Relation.ReflTransGen CancelStep u v) :
    Relation.ReflTransGen CancelStep (c :: u) (c :: v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (cancelStep_cons c hstep)

/-- Every word reduces to `reduceWord w` in zero or more adjacent-pair cancellation steps. -/
theorem reflTransGen_cancelStep_reduceWord {D : Type*} [DecidableEq D] (w : List D) :
    Relation.ReflTransGen CancelStep w (reduceWord w) := by
  induction w with
  | nil => exact Relation.ReflTransGen.refl
  | cons a w ih =>
    refine (reflTransGen_cancelStep_cons a ih).trans ?_
    rw [reduceWord_cons]
    cases reduceWord w with
    | nil => exact Relation.ReflTransGen.refl
    | cons b t =>
      dsimp only
      split_ifs with hab
      · subst hab
        exact Relation.ReflTransGen.single ⟨[], t, a, rfl, rfl⟩
      · exact Relation.ReflTransGen.refl

private lemma reduceWord_cons_cons_of_isReduced {D : Type*} [DecidableEq D] (a : D)
    {r : List D} (hr : IsReduced r) :
    (match (match r with | [] => [a] | b :: t => if a = b then t else a :: b :: t) with
      | [] => [a]
      | b :: t => if a = b then t else a :: b :: t) = r := by
  cases hr with
  | nil => simp
  | single b =>
    dsimp only
    split_ifs with hab
    · subst hab; rfl
    · simp
  | cons_cons hbc hc =>
    rename_i b c t
    dsimp only
    split_ifs with hab
    · subst hab
      dsimp only
      split_ifs with hbc'
      · exact absurd hbc' hbc
      · rfl
    · simp

/-- A single cancellation step preserves the canonical reduced word `reduceWord`. -/
theorem reduceWord_eq_of_cancelStep {D : Type*} [DecidableEq D] {u v : List D}
    (h : CancelStep u v) : reduceWord u = reduceWord v := by
  obtain ⟨w₁, w₂, a, rfl, rfl⟩ := h
  induction w₁ with
  | nil =>
    simp only [List.nil_append, List.cons_append]
    rw [reduceWord_cons, reduceWord_cons]
    exact reduceWord_cons_cons_of_isReduced a (reduceWord_isReduced w₂)
  | cons c w₁ ih =>
    simp only [List.cons_append]
    rw [reduceWord_cons, reduceWord_cons, ih]

private lemma reduceWord_eq_of_reflTransGen {D : Type*} [DecidableEq D] {u v : List D}
    (h : Relation.ReflTransGen CancelStep u v) : reduceWord u = reduceWord v := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (reduceWord_eq_of_cancelStep hstep)

private lemma reduceWord_eq_self_of_isReduced {D : Type*} [DecidableEq D] {v : List D}
    (hv : IsReduced v) : reduceWord v = v := by
  rcases Relation.ReflTransGen.cases_head (reflTransGen_cancelStep_reduceWord v) with
    heq | ⟨w, hstep, _⟩
  · exact heq.symm
  · exact False.elim (not_cancelStep_of_isReduced hv hstep)

/-- Confluence / unique normal form for the word cancellation game: any two reduced words
reachable from `u` are equal. -/
theorem unique_normal_form_cancelStep {D : Type*} {u v₁ v₂ : List D}
    (h₁ : Relation.ReflTransGen CancelStep u v₁) (hr₁ : IsReduced v₁)
    (h₂ : Relation.ReflTransGen CancelStep u v₂) (hr₂ : IsReduced v₂) :
    v₁ = v₂ := by
  classical
  calc
    v₁ = reduceWord v₁ := (reduceWord_eq_self_of_isReduced hr₁).symm
    _ = reduceWord u := (reduceWord_eq_of_reflTransGen h₁).symm
    _ = reduceWord v₂ := reduceWord_eq_of_reflTransGen h₂
    _ = v₂ := reduceWord_eq_self_of_isReduced hr₂

/-- The word `[0, 2, 2, 1, 2, 2, 1]` reduces to `[0]` under `reduceWord`. -/
theorem reduceWord_example :
    reduceWord ([0, 2, 2, 1, 2, 2, 1] : List (Fin 3)) = [0] := rfl

/-! ### The Catalan Predicate `Cat₅`, Matrix Witness, and Embedding into `BoolBCK⁺` -/

/-- The `5`-ary ternary Catalan predicate
`Cat₅ = {01012, 11111, 12201, 22222, 20120} ⊆ {0, 1, 2}^5`. -/
@[expose] def cat5Pred : Set (Fin 5 → Fin 3) :=
  {![0, 1, 0, 1, 2], ![1, 1, 1, 1, 1], ![1, 2, 2, 0, 1], ![2, 2, 2, 2, 2], ![2, 0, 1, 2, 0]}

/-- Definitional unfolding of `cat5Pred`. -/
theorem cat5Pred_def :
    cat5Pred = ({![0, 1, 0, 1, 2], ![1, 1, 1, 1, 1], ![1, 2, 2, 0, 1], ![2, 2, 2, 2, 2],
      ![2, 0, 1, 2, 0]} : Set (Fin 5 → Fin 3)) := rfl

/-- Membership characterization for `cat5Pred`. -/
@[simp] theorem mem_cat5Pred_iff {x : Fin 5 → Fin 3} :
    x ∈ cat5Pred ↔
      x = ![0, 1, 0, 1, 2] ∨ x = ![1, 1, 1, 1, 1] ∨ x = ![1, 2, 2, 0, 1] ∨
        x = ![2, 2, 2, 2, 2] ∨ x = ![2, 0, 1, 2, 0] := by
  simp [cat5Pred_def]

/-- The extended Catalan predicate `Cat₅⁺ = Cat₅ ∪ {00000}`. -/
@[expose] def cat5SupPred : Set (Fin 5 → Fin 3) := cat5Pred ∪ {0}

/-- Definitional unfolding of `cat5SupPred`. -/
theorem cat5SupPred_def : cat5SupPred = cat5Pred ∪ {0} := rfl

/-- Membership characterization for `cat5SupPred`. -/
@[simp] theorem mem_cat5SupPred_iff {x : Fin 5 → Fin 3} :
    x ∈ cat5SupPred ↔ x ∈ cat5Pred ∨ x = 0 := Iff.rfl

/-- `cat5Pred` is contained in `cat5SupPred`. -/
theorem cat5Pred_subset_sup : cat5Pred ⊆ cat5SupPred := Set.subset_union_left

/-- The all-zero tuple `00000` does not belong to `cat5Pred`. -/
theorem zero_notMem_cat5Pred : (0 : Fin 5 → Fin 3) ∉ cat5Pred := by
  rw [mem_cat5Pred_iff]
  decide

/-- `cat5Pred` is strictly contained in `cat5SupPred`. -/
theorem cat5Pred_ssubset_sup : cat5Pred ⊂ cat5SupPred :=
  ⟨cat5Pred_subset_sup, fun h ↦ zero_notMem_cat5Pred (h (Set.mem_union_right _ rfl))⟩

/-- The `5 × 5` matrix over `Fin 3` whose columns are the five tuples of `cat5Pred`. -/
@[expose] def cat5Matrix : Matrix (Fin 5) (Fin 5) (Fin 3) :=
  Matrix.of fun r c ↦
    (![![0, 1, 0, 1, 2],
       ![1, 1, 1, 1, 1],
       ![1, 2, 2, 0, 1],
       ![2, 2, 2, 2, 2],
       ![2, 0, 1, 2, 0]] : Fin 5 → Fin 5 → Fin 3) c r

/-- Every column of `cat5Matrix` belongs to `cat5Pred`. -/
theorem cat5Matrix_col_mem_cat5Pred (c : Fin 5) : (fun r ↦ cat5Matrix r c) ∈ cat5Pred := by
  rw [mem_cat5Pred_iff]
  simp only [cat5Matrix, Matrix.of_apply]
  fin_cases c <;> decide

/-- Playing the word cancellation game on any row of `cat5Matrix` yields `[0]`. -/
theorem reduceWord_cat5Matrix_row : ∀ r : Fin 5, reduceWord (List.ofFn (cat5Matrix r)) = [0] := by
  intro r
  simp only [List.ofFn_succ, List.ofFn_zero, cat5Matrix, Matrix.of_apply]
  fin_cases r <;> rfl

/-- The `1`-coordinate-local map `Cat₅⁺ → BoolBCK⁺` witnessing the `1`-ary substructure
embedding. -/
@[expose] def cat5ToBoolBCK (x : Fin 5 → Fin 3) : Fin 9 → Fin 2 :=
  ![if x 1 = 0 then 1 else 0,
    if x 4 = 2 then 1 else 0,
    if x 0 = 1 then 1 else 0,
    if x 1 = 1 then 1 else 0,
    if x 3 = 0 then 1 else 0,
    if x 0 = 2 then 1 else 0,
    if x 2 = 2 then 1 else 0,
    if x 2 = 1 then 1 else 0,
    if x 0 = 0 then 1 else 0]

/-- `cat5Pred | cat5SupPred` is a `1`-ary substructure of `BoolBCK | BoolBCK⁺`. -/
theorem isSubstructure_cat5_boolBCK_tuples :
    IsSubstructure cat5Pred cat5SupPred
      ({![0, 1, 0, 1, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 1, 0, 1, 0, 0],
        ![1, 0, 0, 0, 0, 1, 0, 1, 0], ![0, 0, 1, 1, 0, 0, 0, 1, 0],
        ![0, 1, 0, 0, 0, 1, 1, 0, 0]} : Set (Fin 9 → Fin 2))
      (({![0, 1, 0, 1, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 1, 0, 1, 0, 0],
         ![1, 0, 0, 0, 0, 1, 0, 1, 0], ![0, 0, 1, 1, 0, 0, 0, 1, 0],
         ![0, 1, 0, 0, 0, 1, 1, 0, 0]} : Set (Fin 9 → Fin 2)) ∪
        {![1, 0, 0, 0, 1, 0, 0, 0, 1]})
      ![{1}, {4}, {0}, {1}, {3}, {0}, {2}, {2}, {0}] := by
  let I : Fin 9 → Finset (Fin 5) := ![{1}, {4}, {0}, {1}, {3}, {0}, {2}, {2}, {0}]
  let g : (j : Fin 9) → (I j → Fin 3) → Fin 2
    | ⟨0, _⟩ => fun u ↦ if u ⟨1, by change (1 : Fin 5) ∈ ({1} : Finset (Fin 5)); decide⟩ = 0
        then 1 else 0
    | ⟨1, _⟩ => fun u ↦ if u ⟨4, by change (4 : Fin 5) ∈ ({4} : Finset (Fin 5)); decide⟩ = 2
        then 1 else 0
    | ⟨2, _⟩ => fun u ↦ if u ⟨0, by change (0 : Fin 5) ∈ ({0} : Finset (Fin 5)); decide⟩ = 1
        then 1 else 0
    | ⟨3, _⟩ => fun u ↦ if u ⟨1, by change (1 : Fin 5) ∈ ({1} : Finset (Fin 5)); decide⟩ = 1
        then 1 else 0
    | ⟨4, _⟩ => fun u ↦ if u ⟨3, by change (3 : Fin 5) ∈ ({3} : Finset (Fin 5)); decide⟩ = 0
        then 1 else 0
    | ⟨5, _⟩ => fun u ↦ if u ⟨0, by change (0 : Fin 5) ∈ ({0} : Finset (Fin 5)); decide⟩ = 2
        then 1 else 0
    | ⟨6, _⟩ => fun u ↦ if u ⟨2, by change (2 : Fin 5) ∈ ({2} : Finset (Fin 5)); decide⟩ = 2
        then 1 else 0
    | ⟨7, _⟩ => fun u ↦ if u ⟨2, by change (2 : Fin 5) ∈ ({2} : Finset (Fin 5)); decide⟩ = 1
        then 1 else 0
    | ⟨8, _⟩ => fun u ↦ if u ⟨0, by change (0 : Fin 5) ∈ ({0} : Finset (Fin 5)); decide⟩ = 0
        then 1 else 0
  have hvec : ∀ x : Fin 5 → Fin 3, (fun j ↦ g j (projTuple (I j) x)) = cat5ToBoolBCK x := by
    intro x
    funext j
    fin_cases j <;> rfl
  refine ⟨g, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hvec x]
    rw [mem_cat5Pred_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [hvec x]
    obtain ⟨hx_sup, hx_not⟩ := hx
    have hx0 : x = 0 := (mem_cat5SupPred_iff.mp hx_sup).resolve_left hx_not
    subst hx0
    decide

/-- `cat5Pred | cat5SupPred` is a `1`-ary substructure of `boolBCKPred | boolBCKpPred`. -/
theorem isSubstructure_cat5_boolBCK :
    IsSubstructure cat5Pred cat5SupPred boolBCKPred boolBCKpPred
      ![{1}, {4}, {0}, {1}, {3}, {0}, {2}, {2}, {0}] := by
  obtain ⟨g, hP, hQP⟩ := isSubstructure_cat5_boolBCK_tuples
  refine ⟨g, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hmem := hP x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    exact mem_boolBCKPred_iff.mpr hmem
  · obtain ⟨hsup, hnot⟩ := hQP x hx
    have hsup' : (fun j ↦ g j (projTuple (![{1}, {4}, {0}, {1}, {3}, {0}, {2}, {2}, {0}] j) x)) ∈
        boolBCKpPred := by
      rcases hsup with h5 | h1
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h5
        exact boolBCKPred_subset_boolBCKpPred (mem_boolBCKPred_iff.mpr h5)
      · rw [Set.mem_singleton_iff.mp h1]
        exact mem_boolBCKpPred_iff.mpr (Or.inl rfl)
    exact ⟨hsup', fun hbck ↦ hnot (by
      have h5 := mem_boolBCKPred_iff.mp hbck
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact h5)⟩

/-! ### Coordinate Projections `P₁ | Q₁`, `P₂ | Q₂`, `P₃ | Q₃` and Remark C.2 -/

/-- The ternary projection `P₁ := π_{1,3,4} Cat₅ = {001, 111, 120, 222, 212}`. -/
@[expose] def p1Pred : Set (Fin 3 → Fin 3) :=
  {![0, 0, 1], ![1, 1, 1], ![1, 2, 0], ![2, 2, 2], ![2, 1, 2]}

/-- Definitional unfolding of `p1Pred`. -/
theorem p1Pred_def :
    p1Pred = ({![0, 0, 1], ![1, 1, 1], ![1, 2, 0], ![2, 2, 2], ![2, 1, 2]} :
      Set (Fin 3 → Fin 3)) := rfl

/-- Membership characterization for `p1Pred`. -/
@[simp] theorem mem_p1Pred_iff {x : Fin 3 → Fin 3} :
    x ∈ p1Pred ↔
      x = ![0, 0, 1] ∨ x = ![1, 1, 1] ∨ x = ![1, 2, 0] ∨ x = ![2, 2, 2] ∨ x = ![2, 1, 2] := by
  simp [p1Pred_def]

/-- The ternary superset projection `Q₁ := P₁ ∪ {000}`. -/
@[expose] def q1Pred : Set (Fin 3 → Fin 3) := p1Pred ∪ {0}

/-- Definitional unfolding of `q1Pred`. -/
theorem q1Pred_def : q1Pred = p1Pred ∪ {0} := rfl

/-- Membership characterization for `q1Pred`. -/
@[simp] theorem mem_q1Pred_iff {x : Fin 3 → Fin 3} : x ∈ q1Pred ↔ x ∈ p1Pred ∨ x = 0 := Iff.rfl

/-- `p1Pred` is contained in `q1Pred`. -/
theorem p1Pred_subset_q1Pred : p1Pred ⊆ q1Pred := Set.subset_union_left

/-- `p1Pred` is strictly contained in `q1Pred`. -/
theorem p1Pred_ssubset_q1Pred : p1Pred ⊂ q1Pred := by
  refine ⟨p1Pred_subset_q1Pred, fun h ↦ ?_⟩
  have h0 : (0 : Fin 3 → Fin 3) ∈ p1Pred := h (Set.mem_union_right _ rfl)
  rw [mem_p1Pred_iff] at h0
  revert h0
  decide

/-- The ternary projection `P₂ := π_{1,2,4} Cat₅ = {011, 111, 120, 222, 202}`. -/
@[expose] def p2Pred : Set (Fin 3 → Fin 3) :=
  {![0, 1, 1], ![1, 1, 1], ![1, 2, 0], ![2, 2, 2], ![2, 0, 2]}

/-- Definitional unfolding of `p2Pred`. -/
theorem p2Pred_def :
    p2Pred = ({![0, 1, 1], ![1, 1, 1], ![1, 2, 0], ![2, 2, 2], ![2, 0, 2]} :
      Set (Fin 3 → Fin 3)) := rfl

/-- Membership characterization for `p2Pred`. -/
@[simp] theorem mem_p2Pred_iff {x : Fin 3 → Fin 3} :
    x ∈ p2Pred ↔
      x = ![0, 1, 1] ∨ x = ![1, 1, 1] ∨ x = ![1, 2, 0] ∨ x = ![2, 2, 2] ∨ x = ![2, 0, 2] := by
  simp [p2Pred_def]

/-- The ternary superset projection `Q₂ := P₂ ∪ {000}`. -/
@[expose] def q2Pred : Set (Fin 3 → Fin 3) := p2Pred ∪ {0}

/-- Definitional unfolding of `q2Pred`. -/
theorem q2Pred_def : q2Pred = p2Pred ∪ {0} := rfl

/-- Membership characterization for `q2Pred`. -/
@[simp] theorem mem_q2Pred_iff {x : Fin 3 → Fin 3} : x ∈ q2Pred ↔ x ∈ p2Pred ∨ x = 0 := Iff.rfl

/-- `p2Pred` is contained in `q2Pred`. -/
theorem p2Pred_subset_q2Pred : p2Pred ⊆ q2Pred := Set.subset_union_left

/-- `p2Pred` is strictly contained in `q2Pred`. -/
theorem p2Pred_ssubset_q2Pred : p2Pred ⊂ q2Pred := by
  refine ⟨p2Pred_subset_q2Pred, fun h ↦ ?_⟩
  have h0 : (0 : Fin 3 → Fin 3) ∈ p2Pred := h (Set.mem_union_right _ rfl)
  rw [mem_p2Pred_iff] at h0
  revert h0
  decide

/-- The quaternary projection `P₃ := π_{1,2,3,4} Cat₅ = {0101, 1111, 1220, 2222, 2012}`. -/
@[expose] def p3Pred : Set (Fin 4 → Fin 3) :=
  {![0, 1, 0, 1], ![1, 1, 1, 1], ![1, 2, 2, 0], ![2, 2, 2, 2], ![2, 0, 1, 2]}

/-- Definitional unfolding of `p3Pred`. -/
theorem p3Pred_def :
    p3Pred = ({![0, 1, 0, 1], ![1, 1, 1, 1], ![1, 2, 2, 0], ![2, 2, 2, 2], ![2, 0, 1, 2]} :
      Set (Fin 4 → Fin 3)) := rfl

/-- Membership characterization for `p3Pred`. -/
@[simp] theorem mem_p3Pred_iff {x : Fin 4 → Fin 3} :
    x ∈ p3Pred ↔
      x = ![0, 1, 0, 1] ∨ x = ![1, 1, 1, 1] ∨ x = ![1, 2, 2, 0] ∨
        x = ![2, 2, 2, 2] ∨ x = ![2, 0, 1, 2] := by
  simp [p3Pred_def]

/-- The quaternary superset projection `Q₃ := P₃ ∪ {0000}`. -/
@[expose] def q3Pred : Set (Fin 4 → Fin 3) := p3Pred ∪ {0}

/-- Definitional unfolding of `q3Pred`. -/
theorem q3Pred_def : q3Pred = p3Pred ∪ {0} := rfl

/-- Membership characterization for `q3Pred`. -/
@[simp] theorem mem_q3Pred_iff {x : Fin 4 → Fin 3} : x ∈ q3Pred ↔ x ∈ p3Pred ∨ x = 0 := Iff.rfl

/-- `p3Pred` is contained in `q3Pred`. -/
theorem p3Pred_subset_q3Pred : p3Pred ⊆ q3Pred := Set.subset_union_left

/-- `p3Pred` is strictly contained in `q3Pred`. -/
theorem p3Pred_ssubset_q3Pred : p3Pred ⊂ q3Pred := by
  refine ⟨p3Pred_subset_q3Pred, fun h ↦ ?_⟩
  have h0 : (0 : Fin 4 → Fin 3) ∈ p3Pred := h (Set.mem_union_right _ rfl)
  rw [mem_p3Pred_iff] at h0
  revert h0
  decide

/-- The ternary predicate `{012, 111, 201, 222, 120} ⊆ {0, 1, 2}^3` obtained by projecting `Cat₅`
onto its last three coordinates. -/
@[expose] def bck20TernaryPred : Set (Fin 3 → Fin 3) :=
  {![0, 1, 2], ![1, 1, 1], ![2, 0, 1], ![2, 2, 2], ![1, 2, 0]}

/-- Definitional unfolding of `bck20TernaryPred`. -/
theorem bck20TernaryPred_def :
    bck20TernaryPred = ({![0, 1, 2], ![1, 1, 1], ![2, 0, 1], ![2, 2, 2], ![1, 2, 0]} :
      Set (Fin 3 → Fin 3)) := rfl

/-- Membership characterization for `bck20TernaryPred`. -/
@[simp] theorem mem_bck20TernaryPred_iff {x : Fin 3 → Fin 3} :
    x ∈ bck20TernaryPred ↔
      x = ![0, 1, 2] ∨ x = ![1, 1, 1] ∨ x = ![2, 0, 1] ∨ x = ![2, 2, 2] ∨ x = ![1, 2, 0] := by
  simp [bck20TernaryPred_def]

private lemma mem_projPred_cat5Pred_iff {I : Finset (Fin 5)} {y : I → Fin 3} :
    y ∈ projPred I cat5Pred ↔
      projTuple I ![0, 1, 0, 1, 2] = y ∨ projTuple I ![1, 1, 1, 1, 1] = y ∨
        projTuple I ![1, 2, 2, 0, 1] = y ∨ projTuple I ![2, 2, 2, 2, 2] = y ∨
        projTuple I ![2, 0, 1, 2, 0] = y := by
  simp only [mem_projPred_iff, mem_cat5Pred_iff, exists_eq_or_imp, exists_eq_left]

private lemma mem_projPred_cat5SupPred_iff {I : Finset (Fin 5)} {y : I → Fin 3} :
    y ∈ projPred I cat5SupPred ↔ y ∈ projPred I cat5Pred ∨ projTuple I 0 = y := by
  simp only [mem_projPred_iff, mem_cat5SupPred_iff, or_and_right, exists_or, exists_eq_left]

private def idxEquiv023 : Fin 3 ≃ ↥({0, 2, 3} : Finset (Fin 5)) where
  toFun
    | ⟨0, _⟩ => ⟨0, by decide⟩
    | ⟨1, _⟩ => ⟨2, by decide⟩
    | ⟨2, _⟩ => ⟨3, by decide⟩
  invFun x := if x.1 = 0 then 0 else if x.1 = 2 then 1 else 2
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨v, hv⟩
    fin_cases v <;> first | rfl | exact absurd hv (by decide)

/-- Coordinate equivalence between `projPred {0, 2, 3} cat5Pred` and `p1Pred`. -/
theorem mem_projPred_023_cat5Pred_iff (y : ↥({0, 2, 3} : Finset (Fin 5)) → Fin 3) :
    y ∈ projPred {0, 2, 3} cat5Pred ↔
      ![y ⟨0, by decide⟩, y ⟨2, by decide⟩, y ⟨3, by decide⟩] ∈ p1Pred := by
  rw [mem_projPred_cat5Pred_iff, mem_p1Pred_iff]
  have heq : ∀ t : Fin 5 → Fin 3,
      projTuple {0, 2, 3} t = y ↔
        ![y ⟨0, by decide⟩, y ⟨2, by decide⟩, y ⟨3, by decide⟩] = ![t 0, t 2, t 3] := by
    intro t
    have hcomp : projTuple {0, 2, 3} t ∘ idxEquiv023 = ![t 0, t 2, t 3] := by
      funext i; fin_cases i <;> rfl
    have hy : y ∘ idxEquiv023 = ![y ⟨0, by decide⟩, y ⟨2, by decide⟩, y ⟨3, by decide⟩] := by
      funext i; fin_cases i <;> rfl
    rw [← hy, ← hcomp]
    exact ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by
      simpa using (congr_fun h (idxEquiv023.symm i)).symm⟩
  simp only [heq]
  rfl

/-- Coordinate equivalence between `projPred {0, 2, 3} cat5SupPred` and `q1Pred`. -/
theorem mem_projPred_023_cat5SupPred_iff (y : ↥({0, 2, 3} : Finset (Fin 5)) → Fin 3) :
    y ∈ projPred {0, 2, 3} cat5SupPred ↔
      ![y ⟨0, by decide⟩, y ⟨2, by decide⟩, y ⟨3, by decide⟩] ∈ q1Pred := by
  rw [mem_projPred_cat5SupPred_iff, mem_q1Pred_iff, mem_projPred_023_cat5Pred_iff]
  have hy : y ∘ idxEquiv023 = ![y ⟨0, by decide⟩, y ⟨2, by decide⟩, y ⟨3, by decide⟩] := by
    funext i; fin_cases i <;> rfl
  have hzero : projTuple {0, 2, 3} (0 : Fin 5 → Fin 3) ∘ idxEquiv023 = 0 := by
    funext i; fin_cases i <;> rfl
  refine or_congr_right ⟨fun h ↦ by rw [← hy, ← h, hzero], fun h ↦ funext fun i ↦ ?_⟩
  simpa using (congr_fun ((hy.trans h).trans hzero.symm) (idxEquiv023.symm i)).symm

/-- `condNrd p1Pred q1Pred n` equals the conditional non-redundancy of the `{0, 2, 3}`
projection of `cat5Pred | cat5SupPred`. -/
theorem condNrd_p1_q1_eq_projPred (n : ℕ) :
    condNrd p1Pred q1Pred n =
      condNrd (projPred {0, 2, 3} cat5Pred) (projPred {0, 2, 3} cat5SupPred) n := by
  refine condNrd_congr_arity idxEquiv023 (fun y ↦ ?_) (fun y ↦ ?_) n
  · rw [mem_projPred_023_cat5Pred_iff]
    have hy : y ∘ idxEquiv023 = ![y ⟨0, by decide⟩, y ⟨2, by decide⟩, y ⟨3, by decide⟩] := by
      funext i; fin_cases i <;> rfl
    rw [hy]
  · rw [mem_projPred_023_cat5SupPred_iff]
    have hy : y ∘ idxEquiv023 = ![y ⟨0, by decide⟩, y ⟨2, by decide⟩, y ⟨3, by decide⟩] := by
      funext i; fin_cases i <;> rfl
    rw [hy]

private def idxEquiv013 : Fin 3 ≃ ↥({0, 1, 3} : Finset (Fin 5)) where
  toFun
    | ⟨0, _⟩ => ⟨0, by decide⟩
    | ⟨1, _⟩ => ⟨1, by decide⟩
    | ⟨2, _⟩ => ⟨3, by decide⟩
  invFun x := if x.1 = 0 then 0 else if x.1 = 1 then 1 else 2
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨v, hv⟩
    fin_cases v <;> first | rfl | exact absurd hv (by decide)

/-- Coordinate equivalence between `projPred {0, 1, 3} cat5Pred` and `p2Pred`. -/
theorem mem_projPred_013_cat5Pred_iff (y : ↥({0, 1, 3} : Finset (Fin 5)) → Fin 3) :
    y ∈ projPred {0, 1, 3} cat5Pred ↔
      ![y ⟨0, by decide⟩, y ⟨1, by decide⟩, y ⟨3, by decide⟩] ∈ p2Pred := by
  rw [mem_projPred_cat5Pred_iff, mem_p2Pred_iff]
  have heq : ∀ t : Fin 5 → Fin 3,
      projTuple {0, 1, 3} t = y ↔
        ![y ⟨0, by decide⟩, y ⟨1, by decide⟩, y ⟨3, by decide⟩] = ![t 0, t 1, t 3] := by
    intro t
    have hcomp : projTuple {0, 1, 3} t ∘ idxEquiv013 = ![t 0, t 1, t 3] := by
      funext i; fin_cases i <;> rfl
    have hy : y ∘ idxEquiv013 = ![y ⟨0, by decide⟩, y ⟨1, by decide⟩, y ⟨3, by decide⟩] := by
      funext i; fin_cases i <;> rfl
    rw [← hy, ← hcomp]
    exact ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by
      simpa using (congr_fun h (idxEquiv013.symm i)).symm⟩
  simp only [heq]
  rfl

/-- Coordinate equivalence between `projPred {0, 1, 3} cat5SupPred` and `q2Pred`. -/
theorem mem_projPred_013_cat5SupPred_iff (y : ↥({0, 1, 3} : Finset (Fin 5)) → Fin 3) :
    y ∈ projPred {0, 1, 3} cat5SupPred ↔
      ![y ⟨0, by decide⟩, y ⟨1, by decide⟩, y ⟨3, by decide⟩] ∈ q2Pred := by
  rw [mem_projPred_cat5SupPred_iff, mem_q2Pred_iff, mem_projPred_013_cat5Pred_iff]
  have hy : y ∘ idxEquiv013 = ![y ⟨0, by decide⟩, y ⟨1, by decide⟩, y ⟨3, by decide⟩] := by
    funext i; fin_cases i <;> rfl
  have hzero : projTuple {0, 1, 3} (0 : Fin 5 → Fin 3) ∘ idxEquiv013 = 0 := by
    funext i; fin_cases i <;> rfl
  refine or_congr_right ⟨fun h ↦ by rw [← hy, ← h, hzero], fun h ↦ funext fun i ↦ ?_⟩
  simpa using (congr_fun ((hy.trans h).trans hzero.symm) (idxEquiv013.symm i)).symm

/-- `condNrd p2Pred q2Pred n` equals the conditional non-redundancy of the `{0, 1, 3}`
projection of `cat5Pred | cat5SupPred`. -/
theorem condNrd_p2_q2_eq_projPred (n : ℕ) :
    condNrd p2Pred q2Pred n =
      condNrd (projPred {0, 1, 3} cat5Pred) (projPred {0, 1, 3} cat5SupPred) n := by
  refine condNrd_congr_arity idxEquiv013 (fun y ↦ ?_) (fun y ↦ ?_) n
  · rw [mem_projPred_013_cat5Pred_iff]
    have hy : y ∘ idxEquiv013 = ![y ⟨0, by decide⟩, y ⟨1, by decide⟩, y ⟨3, by decide⟩] := by
      funext i; fin_cases i <;> rfl
    rw [hy]
  · rw [mem_projPred_013_cat5SupPred_iff]
    have hy : y ∘ idxEquiv013 = ![y ⟨0, by decide⟩, y ⟨1, by decide⟩, y ⟨3, by decide⟩] := by
      funext i; fin_cases i <;> rfl
    rw [hy]

private def idxEquiv0123 : Fin 4 ≃ ↥({0, 1, 2, 3} : Finset (Fin 5)) where
  toFun
    | ⟨0, _⟩ => ⟨0, by decide⟩
    | ⟨1, _⟩ => ⟨1, by decide⟩
    | ⟨2, _⟩ => ⟨2, by decide⟩
    | ⟨3, _⟩ => ⟨3, by decide⟩
  invFun x := if x.1 = 0 then 0 else if x.1 = 1 then 1 else if x.1 = 2 then 2 else 3
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨v, hv⟩
    fin_cases v <;> first | rfl | exact absurd hv (by decide)

/-- Coordinate equivalence between `projPred {0, 1, 2, 3} cat5Pred` and `p3Pred`. -/
theorem mem_projPred_0123_cat5Pred_iff (y : ↥({0, 1, 2, 3} : Finset (Fin 5)) → Fin 3) :
    y ∈ projPred {0, 1, 2, 3} cat5Pred ↔
      ![y ⟨0, by decide⟩, y ⟨1, by decide⟩, y ⟨2, by decide⟩, y ⟨3, by decide⟩] ∈ p3Pred := by
  rw [mem_projPred_cat5Pred_iff, mem_p3Pred_iff]
  have heq : ∀ t : Fin 5 → Fin 3,
      projTuple {0, 1, 2, 3} t = y ↔
        ![y ⟨0, by decide⟩, y ⟨1, by decide⟩, y ⟨2, by decide⟩, y ⟨3, by decide⟩] =
          ![t 0, t 1, t 2, t 3] := by
    intro t
    have hcomp : projTuple {0, 1, 2, 3} t ∘ idxEquiv0123 = ![t 0, t 1, t 2, t 3] := by
      funext i; fin_cases i <;> rfl
    have hy : y ∘ idxEquiv0123 =
        ![y ⟨0, by decide⟩, y ⟨1, by decide⟩, y ⟨2, by decide⟩, y ⟨3, by decide⟩] := by
      funext i; fin_cases i <;> rfl
    rw [← hy, ← hcomp]
    exact ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by
      simpa using (congr_fun h (idxEquiv0123.symm i)).symm⟩
  simp only [heq]
  rfl

/-- Coordinate equivalence between `projPred {0, 1, 2, 3} cat5SupPred` and `q3Pred`. -/
theorem mem_projPred_0123_cat5SupPred_iff (y : ↥({0, 1, 2, 3} : Finset (Fin 5)) → Fin 3) :
    y ∈ projPred {0, 1, 2, 3} cat5SupPred ↔
      ![y ⟨0, by decide⟩, y ⟨1, by decide⟩, y ⟨2, by decide⟩, y ⟨3, by decide⟩] ∈ q3Pred := by
  rw [mem_projPred_cat5SupPred_iff, mem_q3Pred_iff, mem_projPred_0123_cat5Pred_iff]
  have hy : y ∘ idxEquiv0123 =
      ![y ⟨0, by decide⟩, y ⟨1, by decide⟩, y ⟨2, by decide⟩, y ⟨3, by decide⟩] := by
    funext i; fin_cases i <;> rfl
  have hzero : projTuple {0, 1, 2, 3} (0 : Fin 5 → Fin 3) ∘ idxEquiv0123 = 0 := by
    funext i; fin_cases i <;> rfl
  refine or_congr_right ⟨fun h ↦ by rw [← hy, ← h, hzero], fun h ↦ funext fun i ↦ ?_⟩
  simpa using (congr_fun ((hy.trans h).trans hzero.symm) (idxEquiv0123.symm i)).symm

/-- `condNrd p3Pred q3Pred n` equals the conditional non-redundancy of the `{0, 1, 2, 3}`
projection of `cat5Pred | cat5SupPred`. -/
theorem condNrd_p3_q3_eq_projPred (n : ℕ) :
    condNrd p3Pred q3Pred n =
      condNrd (projPred {0, 1, 2, 3} cat5Pred) (projPred {0, 1, 2, 3} cat5SupPred) n := by
  refine condNrd_congr_arity idxEquiv0123 (fun y ↦ ?_) (fun y ↦ ?_) n
  · rw [mem_projPred_0123_cat5Pred_iff]
    have hy : y ∘ idxEquiv0123 =
        ![y ⟨0, by decide⟩, y ⟨1, by decide⟩, y ⟨2, by decide⟩, y ⟨3, by decide⟩] := by
      funext i; fin_cases i <;> rfl
    rw [hy]
  · rw [mem_projPred_0123_cat5SupPred_iff]
    have hy : y ∘ idxEquiv0123 =
        ![y ⟨0, by decide⟩, y ⟨1, by decide⟩, y ⟨2, by decide⟩, y ⟨3, by decide⟩] := by
      funext i; fin_cases i <;> rfl
    rw [hy]

private def idxEquiv234 : Fin 3 ≃ ↥({2, 3, 4} : Finset (Fin 5)) where
  toFun
    | ⟨0, _⟩ => ⟨2, by decide⟩
    | ⟨1, _⟩ => ⟨3, by decide⟩
    | ⟨2, _⟩ => ⟨4, by decide⟩
  invFun x := if x.1 = 2 then 0 else if x.1 = 3 then 1 else 2
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨v, hv⟩
    fin_cases v <;> first | rfl | exact absurd hv (by decide)

/-- Coordinate equivalence between `projPred {2, 3, 4} cat5Pred` and `bck20TernaryPred`. -/
theorem mem_projPred_234_cat5Pred_iff (y : ↥({2, 3, 4} : Finset (Fin 5)) → Fin 3) :
    y ∈ projPred {2, 3, 4} cat5Pred ↔
      ![y ⟨2, by decide⟩, y ⟨3, by decide⟩, y ⟨4, by decide⟩] ∈ bck20TernaryPred := by
  rw [mem_projPred_cat5Pred_iff, mem_bck20TernaryPred_iff]
  have heq : ∀ t : Fin 5 → Fin 3,
      projTuple {2, 3, 4} t = y ↔
        ![y ⟨2, by decide⟩, y ⟨3, by decide⟩, y ⟨4, by decide⟩] = ![t 2, t 3, t 4] := by
    intro t
    have hcomp : projTuple {2, 3, 4} t ∘ idxEquiv234 = ![t 2, t 3, t 4] := by
      funext i; fin_cases i <;> rfl
    have hy : y ∘ idxEquiv234 = ![y ⟨2, by decide⟩, y ⟨3, by decide⟩, y ⟨4, by decide⟩] := by
      funext i; fin_cases i <;> rfl
    rw [← hy, ← hcomp]
    exact ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by
      simpa using (congr_fun h (idxEquiv234.symm i)).symm⟩
  simp only [heq]
  rfl

/-- Standard non-redundancy of `bck20TernaryPred` equals that of `projPred {2, 3, 4} cat5Pred`. -/
theorem nrd_bck20TernaryPred_eq_projPred (n : ℕ) :
    nrd bck20TernaryPred n = nrd (projPred {2, 3, 4} cat5Pred) n := by
  simp only [nrd_def]
  refine condNrd_congr_arity idxEquiv234 (fun y ↦ ?_) (fun _ ↦ Iff.rfl) n
  rw [mem_projPred_234_cat5Pred_iff]
  have hy : y ∘ idxEquiv234 = ![y ⟨2, by decide⟩, y ⟨3, by decide⟩, y ⟨4, by decide⟩] := by
    funext i; fin_cases i <;> rfl
  rw [hy]

/-! ### Substructure Reductions for `P₁ | Q₁`, `P₂ | Q₂`, and `P₃ | Q₃` -/

private lemma vec2_eq_iff {α : Type*} {a b c d : α} :
    (![a, b] : Fin 2 → α) = ![c, d] ↔ a = c ∧ b = d := by
  refine ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1⟩, fun ⟨h0, h1⟩ ↦ funext fun i ↦ ?_⟩
  fin_cases i <;> assumption

private lemma vec3_eq_iff {α : Type*} {a b c d e f : α} :
    (![a, b, c] : Fin 3 → α) = ![d, e, f] ↔ a = d ∧ b = e ∧ c = f := by
  refine ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1, congr_fun h 2⟩,
    fun ⟨h0, h1, h2⟩ ↦ funext fun i ↦ ?_⟩
  fin_cases i <;> assumption

private lemma vec3_eq_zero_iff {α : Type*} [Zero α] {a b c : α} :
    (![a, b, c] : Fin 3 → α) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1, congr_fun h 2⟩,
    fun ⟨h0, h1, h2⟩ ↦ funext fun i ↦ ?_⟩
  fin_cases i <;> assumption

private lemma vec4_eq_iff {α : Type*} {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : α} :
    (![a₁, a₂, a₃, a₄] : Fin 4 → α) = ![b₁, b₂, b₃, b₄] ↔
      a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := by
  refine ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1, congr_fun h 2, congr_fun h 3⟩,
    fun ⟨h0, h1, h2, h3⟩ ↦ funext fun i ↦ ?_⟩
  fin_cases i <;> assumption

private lemma vec4_eq_zero_iff {α : Type*} [Zero α] {a₁ a₂ a₃ a₄ : α} :
    (![a₁, a₂, a₃, a₄] : Fin 4 → α) = 0 ↔
      a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ a₄ = 0 := by
  refine ⟨fun h ↦ ⟨congr_fun h 0, congr_fun h 1, congr_fun h 2, congr_fun h 3⟩,
    fun ⟨h0, h1, h2, h3⟩ ↦ funext fun i ↦ ?_⟩
  fin_cases i <;> assumption

private def p1Q1G0 (a b : Fin 3) : Fin 3 :=
  match a.val, b.val with
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 0 => 0
  | 1, 2 => 1
  | 2, 1 => 2
  | 2, 2 => 2
  | _, _ => 0

private def p1Q1G1 (b c : Fin 3) : Fin 3 :=
  match b.val, c.val with
  | 0, _ => 0
  | 1, 0 => 2
  | 1, _ => 1
  | 2, _ => 1
  | _, _ => 0

private def p1Q1G2 (a c : Fin 3) : Fin 3 :=
  match a.val, c.val with
  | 0, 0 => 0
  | 0, _ => 1
  | 1, _ => 1
  | 2, _ => 2
  | _, _ => 0

/-- `r1Pred | s1Pred` is a `({0, 1}, {1, 2}, {0, 2})`-substructure of `p1Pred | q1Pred`. -/
theorem isSubstructure_r1_s1_p1_q1 :
    IsSubstructure r1Pred s1Pred p1Pred q1Pred ![{0, 1}, {1, 2}, {0, 2}] := by
  let I : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]
  let g : (j : Fin 3) → (I j → Fin 3) → Fin 3
    | ⟨0, _⟩ => fun u ↦ p1Q1G0
        (u ⟨0, by change (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)); decide⟩)
        (u ⟨1, by change (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)); decide⟩)
    | ⟨1, _⟩ => fun u ↦ p1Q1G1
        (u ⟨1, by change (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)); decide⟩)
        (u ⟨2, by change (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)); decide⟩)
    | ⟨2, _⟩ => fun u ↦ p1Q1G2
        (u ⟨0, by change (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)); decide⟩)
        (u ⟨2, by change (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)); decide⟩)
  have hvec : ∀ x : Fin 3 → Fin 3,
      (fun j ↦ g j (projTuple (I j) x)) =
        ![p1Q1G0 (x 0) (x 1), p1Q1G1 (x 1) (x 2), p1Q1G2 (x 0) (x 2)] := fun x ↦ by
    funext j; fin_cases j <;> rfl
  have hcheck : ∀ a b c : Fin 3,
      ((![a, b] ∈ c6StarPred ∨ (![a, b] ∈ c6Pred ∧ c ≠ 0)) →
        ![p1Q1G0 a b, p1Q1G1 b c, p1Q1G2 a c] ∈ p1Pred) ∧
      ((![a, b] ∈ c6Pred ∧ ¬ (![a, b] ∈ c6StarPred ∨ (![a, b] ∈ c6Pred ∧ c ≠ 0))) →
        ![p1Q1G0 a b, p1Q1G1 b c, p1Q1G2 a c] ∈ q1Pred ∧
        ![p1Q1G0 a b, p1Q1G1 b c, p1Q1G2 a c] ∉ p1Pred) := by
    intro a b c
    simp only [mem_c6StarPred_iff, mem_c6Pred_iff, mem_p1Pred_iff, mem_q1Pred_iff,
      vec2_eq_iff, vec3_eq_iff, vec3_eq_zero_iff]
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals
      dsimp only [p1Q1G0, p1Q1G1, p1Q1G2]
      simp [Fin.ext_iff]
  refine ⟨g, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hvec x]
    exact (hcheck (x 0) (x 1) (x 2)).1 (mem_r1Pred_iff.mp hx)
  · rw [hvec x]
    exact (hcheck (x 0) (x 1) (x 2)).2
      ⟨mem_s1Pred_iff.mp hx.1, fun hr ↦ hx.2 (mem_r1Pred_iff.mpr hr)⟩

/-- Existence of a family `I : Fin 3 → Finset (Fin 3)` of size-`2` coordinate subsets witnessing
`IsSubstructure r1Pred s1Pred p1Pred q1Pred I`. -/
theorem exists_isSubstructure_r1_s1_p1_q1 :
    ∃ I : Fin 3 → Finset (Fin 3),
      (∀ j, (I j).card = 2) ∧ IsSubstructure r1Pred s1Pred p1Pred q1Pred I :=
  ⟨![{0, 1}, {1, 2}, {0, 2}], fun j ↦ by fin_cases j <;> decide, isSubstructure_r1_s1_p1_q1⟩

private def p2Q2G0 (b c : Fin 3) : Fin 3 :=
  match b.val, c.val with
  | 0, 0 => 0
  | 0, _ => 1
  | 1, _ => 2
  | 2, _ => 1
  | _, _ => 0

private def p2Q2G1 (a c : Fin 3) : Fin 3 :=
  match a.val, c.val with
  | 0, 0 => 0
  | 0, _ => 2
  | 1, _ => 1
  | 2, _ => 2
  | _, _ => 0

private def p2Q2G2 (a b : Fin 3) : Fin 3 :=
  match a.val, b.val with
  | 0, 0 => 0
  | 0, 1 => 2
  | 1, 0 => 1
  | 1, 2 => 1
  | 2, 1 => 2
  | 2, 2 => 0
  | _, _ => 0

/-- `r1Pred | s1Pred` is a `({1, 2}, {0, 2}, {0, 1})`-substructure of `p2Pred | q2Pred`. -/
theorem isSubstructure_r1_s1_p2_q2 :
    IsSubstructure r1Pred s1Pred p2Pred q2Pred ![{1, 2}, {0, 2}, {0, 1}] := by
  let I : Fin 3 → Finset (Fin 3) := ![{1, 2}, {0, 2}, {0, 1}]
  let g : (j : Fin 3) → (I j → Fin 3) → Fin 3
    | ⟨0, _⟩ => fun u ↦ p2Q2G0
        (u ⟨1, by change (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)); decide⟩)
        (u ⟨2, by change (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)); decide⟩)
    | ⟨1, _⟩ => fun u ↦ p2Q2G1
        (u ⟨0, by change (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)); decide⟩)
        (u ⟨2, by change (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)); decide⟩)
    | ⟨2, _⟩ => fun u ↦ p2Q2G2
        (u ⟨0, by change (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)); decide⟩)
        (u ⟨1, by change (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)); decide⟩)
  have hvec : ∀ x : Fin 3 → Fin 3,
      (fun j ↦ g j (projTuple (I j) x)) =
        ![p2Q2G0 (x 1) (x 2), p2Q2G1 (x 0) (x 2), p2Q2G2 (x 0) (x 1)] := fun x ↦ by
    funext j; fin_cases j <;> rfl
  have hcheck : ∀ a b c : Fin 3,
      ((![a, b] ∈ c6StarPred ∨ (![a, b] ∈ c6Pred ∧ c ≠ 0)) →
        ![p2Q2G0 b c, p2Q2G1 a c, p2Q2G2 a b] ∈ p2Pred) ∧
      ((![a, b] ∈ c6Pred ∧ ¬ (![a, b] ∈ c6StarPred ∨ (![a, b] ∈ c6Pred ∧ c ≠ 0))) →
        ![p2Q2G0 b c, p2Q2G1 a c, p2Q2G2 a b] ∈ q2Pred ∧
        ![p2Q2G0 b c, p2Q2G1 a c, p2Q2G2 a b] ∉ p2Pred) := by
    intro a b c
    simp only [mem_c6StarPred_iff, mem_c6Pred_iff, mem_p2Pred_iff, mem_q2Pred_iff,
      vec2_eq_iff, vec3_eq_iff, vec3_eq_zero_iff]
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals
      dsimp only [p2Q2G0, p2Q2G1, p2Q2G2]
      simp [Fin.ext_iff]
  refine ⟨g, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hvec x]
    exact (hcheck (x 0) (x 1) (x 2)).1 (mem_r1Pred_iff.mp hx)
  · rw [hvec x]
    exact (hcheck (x 0) (x 1) (x 2)).2
      ⟨mem_s1Pred_iff.mp hx.1, fun hr ↦ hx.2 (mem_r1Pred_iff.mpr hr)⟩

/-- Existence of a family `I : Fin 3 → Finset (Fin 3)` of size-`2` coordinate subsets witnessing
`IsSubstructure r1Pred s1Pred p2Pred q2Pred I`. -/
theorem exists_isSubstructure_r1_s1_p2_q2 :
    ∃ I : Fin 3 → Finset (Fin 3),
      (∀ j, (I j).card = 2) ∧ IsSubstructure r1Pred s1Pred p2Pred q2Pred I :=
  ⟨![{1, 2}, {0, 2}, {0, 1}], fun j ↦ by fin_cases j <;> decide, isSubstructure_r1_s1_p2_q2⟩

/-- Witness that the tuple `(2, 2, 0)` does not belong to `q2Pred`. -/
theorem erratum_printed_p2q2_not_mem_q2 : (![2, 2, 0] : Fin 3 → Fin 3) ∉ q2Pred := by
  rw [mem_q2Pred_iff, mem_p2Pred_iff]
  decide

private def p3Q3G0 (b c d : Fin 3) : Fin 3 :=
  match b.val, c.val, d.val with
  | 0, 0, 0 => 0
  | 0, 0, 1 => 1
  | 0, 1, 0 => 0
  | 0, 1, 2 => 1
  | 0, 2, 1 => 2
  | 0, 2, 2 => 2
  | 1, 0, 0 => 2
  | 1, 0, 1 => 2
  | 1, 1, 0 => 1
  | 1, 1, 2 => 1
  | 1, 2, 1 => 2
  | 1, 2, 2 => 2
  | 2, 0, 0 => 1
  | 2, 0, 1 => 1
  | 2, 1, 0 => 1
  | 2, 1, 2 => 1
  | 2, 2, 1 => 2
  | 2, 2, 2 => 2
  | _, _, _ => 0

private def p3Q3G1 (a c d : Fin 3) : Fin 3 :=
  match a.val, c.val, d.val with
  | 0, 0, 0 => 0
  | 0, 0, 1 => 2
  | 0, 1, 0 => 1
  | 0, 1, 2 => 1
  | 0, 2, 1 => 2
  | 0, 2, 2 => 0
  | 1, 0, 0 => 1
  | 1, 0, 1 => 1
  | 1, 1, 0 => 1
  | 1, 1, 2 => 1
  | 1, 2, 1 => 0
  | 1, 2, 2 => 0
  | 2, 0, 0 => 2
  | 2, 0, 1 => 2
  | 2, 1, 0 => 2
  | 2, 1, 2 => 2
  | 2, 2, 1 => 2
  | 2, 2, 2 => 2
  | _, _, _ => 0

private def p3Q3G2 (a b d : Fin 3) : Fin 3 :=
  match a.val, b.val, d.val with
  | 0, 0, 0 => 0
  | 0, 0, 1 => 2
  | 0, 0, 2 => 1
  | 0, 1, 0 => 1
  | 0, 1, 1 => 2
  | 0, 1, 2 => 1
  | 1, 0, 0 => 0
  | 1, 0, 1 => 1
  | 1, 0, 2 => 1
  | 1, 2, 0 => 1
  | 1, 2, 1 => 1
  | 1, 2, 2 => 1
  | 2, 1, 0 => 2
  | 2, 1, 1 => 2
  | 2, 1, 2 => 2
  | 2, 2, 0 => 2
  | 2, 2, 1 => 2
  | 2, 2, 2 => 2
  | _, _, _ => 0

private def p3Q3G3 (a b c : Fin 3) : Fin 3 :=
  match a.val, b.val, c.val with
  | 0, 0, 0 => 0
  | 0, 0, 1 => 1
  | 0, 0, 2 => 2
  | 0, 1, 0 => 2
  | 0, 1, 1 => 1
  | 0, 1, 2 => 2
  | 1, 0, 0 => 1
  | 1, 0, 1 => 1
  | 1, 0, 2 => 2
  | 1, 2, 0 => 1
  | 1, 2, 1 => 1
  | 1, 2, 2 => 2
  | 2, 1, 0 => 2
  | 2, 1, 1 => 0
  | 2, 1, 2 => 2
  | 2, 2, 0 => 0
  | 2, 2, 1 => 0
  | 2, 2, 2 => 2
  | _, _, _ => 0

private def inC6 (a b : Fin 3) : Bool :=
  (a == 0 && b == 0) || (a == 0 && b == 1) || (a == 1 && b == 0) ||
  (a == 1 && b == 2) || (a == 2 && b == 1) || (a == 2 && b == 2)

private lemma inC6_iff (a b : Fin 3) : inC6 a b = true ↔ ![a, b] ∈ c6Pred := by
  simp [inC6, mem_c6Pred_iff, or_assoc]

private def inC6Star (a b : Fin 3) : Bool :=
  (a == 0 && b == 1) || (a == 1 && b == 0) || (a == 1 && b == 2) ||
  (a == 2 && b == 1) || (a == 2 && b == 2)

private lemma inC6Star_iff (a b : Fin 3) : inC6Star a b = true ↔ ![a, b] ∈ c6StarPred := by
  simp [inC6Star, mem_c6StarPred_iff, or_assoc]

private def inP3 (x₀ x₁ x₂ x₃ : Fin 3) : Bool :=
  (x₀ == 0 && x₁ == 1 && x₂ == 0 && x₃ == 1) ||
  (x₀ == 1 && x₁ == 1 && x₂ == 1 && x₃ == 1) ||
  (x₀ == 1 && x₁ == 2 && x₂ == 2 && x₃ == 0) ||
  (x₀ == 2 && x₁ == 2 && x₂ == 2 && x₃ == 2) ||
  (x₀ == 2 && x₁ == 0 && x₂ == 1 && x₃ == 2)

private lemma inP3_iff (x₀ x₁ x₂ x₃ : Fin 3) :
    inP3 x₀ x₁ x₂ x₃ = true ↔ ![x₀, x₁, x₂, x₃] ∈ p3Pred := by
  simp [inP3, mem_p3Pred_iff, or_assoc, and_assoc]

private def inQ3 (x₀ x₁ x₂ x₃ : Fin 3) : Bool :=
  inP3 x₀ x₁ x₂ x₃ || (x₀ == 0 && x₁ == 0 && x₂ == 0 && x₃ == 0)

private lemma inQ3_iff (x₀ x₁ x₂ x₃ : Fin 3) :
    inQ3 x₀ x₁ x₂ x₃ = true ↔ ![x₀, x₁, x₂, x₃] ∈ q3Pred := by
  simp [inQ3, inP3_iff, mem_q3Pred_iff, and_assoc]

private def checkP3Q3 (a b c d : Fin 3) : Bool :=
  let r := (inC6Star a b && inC6 c d) || (inC6 a b && inC6Star c d)
  let s := inC6 a b && inC6 c d
  let y₀ := p3Q3G0 b c d
  let y₁ := p3Q3G1 a c d
  let y₂ := p3Q3G2 a b d
  let y₃ := p3Q3G3 a b c
  (!r || inP3 y₀ y₁ y₂ y₃) && (!(s && !r) || (inQ3 y₀ y₁ y₂ y₃ && !inP3 y₀ y₁ y₂ y₃))

private lemma checkP3Q3_all : ∀ a b c d : Fin 3, checkP3Q3 a b c d = true := by decide

private lemma bool_check_fst {r s p q : Bool}
    (h : ((!r || p) && (!(s && !r) || (q && !p))) = true) (hr : r = true) :
    p = true := by
  subst hr; simpa using h

private lemma bool_check_snd {r s p q : Bool}
    (h : ((!r || p) && (!(s && !r) || (q && !p))) = true) (hs : s = true) (hr : r = false) :
    q = true ∧ p = false := by
  subst hs; subst hr; simpa using h

/-- `r2Pred | s2Pred` is a `({1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2})`-substructure of
`p3Pred | q3Pred`. -/
theorem isSubstructure_r2_s2_p3_q3 :
    IsSubstructure r2Pred s2Pred p3Pred q3Pred
      ![{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}] := by
  let I : Fin 4 → Finset (Fin 4) := ![{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}]
  let g : (j : Fin 4) → (I j → Fin 3) → Fin 3
    | ⟨0, _⟩ => fun u ↦ p3Q3G0
        (u ⟨1, by change (1 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)); decide⟩)
        (u ⟨2, by change (2 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)); decide⟩)
        (u ⟨3, by change (3 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)); decide⟩)
    | ⟨1, _⟩ => fun u ↦ p3Q3G1
        (u ⟨0, by change (0 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)); decide⟩)
        (u ⟨2, by change (2 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)); decide⟩)
        (u ⟨3, by change (3 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)); decide⟩)
    | ⟨2, _⟩ => fun u ↦ p3Q3G2
        (u ⟨0, by change (0 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)); decide⟩)
        (u ⟨1, by change (1 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)); decide⟩)
        (u ⟨3, by change (3 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)); decide⟩)
    | ⟨3, _⟩ => fun u ↦ p3Q3G3
        (u ⟨0, by change (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)); decide⟩)
        (u ⟨1, by change (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)); decide⟩)
        (u ⟨2, by change (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)); decide⟩)
  have hvec : ∀ x : Fin 4 → Fin 3,
      (fun j ↦ g j (projTuple (I j) x)) =
        ![p3Q3G0 (x 1) (x 2) (x 3), p3Q3G1 (x 0) (x 2) (x 3),
          p3Q3G2 (x 0) (x 1) (x 3), p3Q3G3 (x 0) (x 1) (x 2)] := fun x ↦ by
    funext j; fin_cases j <;> rfl
  refine ⟨g, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hvec x]
    have h := checkP3Q3_all (x 0) (x 1) (x 2) (x 3)
    dsimp only [checkP3Q3] at h
    have hr : ((inC6Star (x 0) (x 1) && inC6 (x 2) (x 3)) ||
        (inC6 (x 0) (x 1) && inC6Star (x 2) (x 3))) = true := by
      have hx' := mem_r2Pred_iff.mp hx
      simp only [← inC6Star_iff, ← inC6_iff, ← Bool.and_eq_true, ← Bool.or_eq_true] at hx'
      exact hx'
    exact (inP3_iff _ _ _ _).mp (bool_check_fst h hr)
  · rw [hvec x]
    have h := checkP3Q3_all (x 0) (x 1) (x 2) (x 3)
    dsimp only [checkP3Q3] at h
    have hs : (inC6 (x 0) (x 1) && inC6 (x 2) (x 3)) = true := by
      have hx' := mem_s2Pred_iff.mp hx.1
      simp only [← inC6_iff, ← Bool.and_eq_true] at hx'
      exact hx'
    have hnr : ((inC6Star (x 0) (x 1) && inC6 (x 2) (x 3)) ||
        (inC6 (x 0) (x 1) && inC6Star (x 2) (x 3))) = false := by
      rw [Bool.eq_false_iff]
      intro hr
      have hr' := hr
      simp only [Bool.or_eq_true, Bool.and_eq_true, inC6Star_iff, inC6_iff] at hr'
      exact hx.2 (mem_r2Pred_iff.mpr hr')
    obtain ⟨hq, hnp⟩ := bool_check_snd h hs hnr
    exact ⟨(inQ3_iff _ _ _ _).mp hq, fun hp ↦ by
      rw [(inP3_iff _ _ _ _).mpr hp] at hnp; exact Bool.noConfusion hnp⟩

/-- Existence of a family `I : Fin 4 → Finset (Fin 4)` of size-`3` coordinate subsets witnessing
`IsSubstructure r2Pred s2Pred p3Pred q3Pred I`. -/
theorem exists_isSubstructure_r2_s2_p3_q3 :
    ∃ I : Fin 4 → Finset (Fin 4),
      (∀ j, (I j).card = 3) ∧ IsSubstructure r2Pred s2Pred p3Pred q3Pred I :=
  ⟨![{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}],
    fun j ↦ by fin_cases j <;> decide, isSubstructure_r2_s2_p3_q3⟩

/-! ### Super-Linear Lower Bounds (`Theorem C.1` and `Theorem C.3`) -/

/-- Any proper-coordinate substructure of `r1Pred | s1Pred` inherits an `Ω(n^{4/3})` conditional
non-redundancy lower bound. -/
theorem condNrd_lower_bound_of_r1_s1_substructure {ι₂ D₂ : Type*} [Finite ι₂]
    {R S : Set (ι₂ → D₂)} {I : ι₂ → Finset (Fin 3)}
    (hI : ∀ j : ι₂, I j ≠ Finset.univ)
    (hsub : IsSubstructure r1Pred s1Pred R S I) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (condNrd R S n : ℝ) := by
  obtain ⟨c₁, hc₁, M₀, hraw⟩ := exists_shrinking_r1_s1_raw
  let m : ℕ → ℕ := fun i ↦ max M₀ 1 + i
  have hm_ge_M₀ : ∀ i : ℕ, M₀ ≤ m i := fun i ↦ (le_max_left M₀ 1).trans (Nat.le_add_right _ i)
  have hm_ge_one : ∀ i : ℕ, 1 ≤ m i := fun i ↦ (le_max_right M₀ 1).trans (Nat.le_add_right _ i)
  let V : ℕ → Fin 3 → Type := fun i ↦ (hraw (m i) (hm_ge_M₀ i)).choose
  let H : ∀ i : ℕ, PartiteHypergraph (Fin 3) (V i) :=
    fun i ↦ (hraw (m i) (hm_ge_M₀ i)).choose_spec.choose
  have hH_card : ∀ i : ℕ, (H i).edges.card = m i :=
    fun i ↦ (hraw (m i) (hm_ge_M₀ i)).choose_spec.choose_spec.1
  have hH_nr : ∀ i : ℕ, IsCondNonRedundant r1Pred s1Pred (H i).toUniform :=
    fun i ↦ (hraw (m i) (hm_ge_M₀ i)).choose_spec.choose_spec.2.1
  have hH_shrink : ∀ (i : ℕ) (J : Finset (Fin 3)), J ≠ Finset.univ →
      (((H i).proj J).edges.card : ℝ) ≤
        ((H i).edges.card : ℝ) / (c₁ * (m i : ℝ) ^ ((1 : ℝ) / 4)) :=
    fun i ↦ (hraw (m i) (hm_ge_M₀ i)).choose_spec.choose_spec.2.2.2
  have hshrink : ∀ (i : ℕ) (j : ι₂),
      (((H i).proj (I j)).edges.card : ℝ) ≤
        c₁⁻¹ * ((H i).edges.card : ℝ) ^ (1 - (1 : ℝ) / 4) := by
    intro i j
    have hle := hH_shrink i (I j) (hI j)
    rw [hH_card i] at hle ⊢
    have hm_pos : (0 : ℝ) < (m i : ℝ) := Nat.cast_pos.mpr (hm_ge_one i)
    refine hle.trans (le_of_eq ?_)
    rw [Real.rpow_sub hm_pos, Real.rpow_one, inv_mul_eq_div, div_div, mul_comm]
  have hgrowth : ∀ i : ℕ,
      ((H i).edges.card : ℝ) ≤ ((H (i + 1)).edges.card : ℝ) ∧
        ((H (i + 1)).edges.card : ℝ) ≤ 2 * ((H i).edges.card : ℝ) := by
    intro i
    rw [hH_card i, hH_card (i + 1)]
    have h1 : m i ≤ m (i + 1) := by dsimp only [m]; omega
    have h2 : m (i + 1) ≤ 2 * m i := by
      have hm1 : 1 ≤ m i := hm_ge_one i
      dsimp only [m] at hm1 ⊢; omega
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have htend : Filter.Tendsto (fun i ↦ (H i).edges.card) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    refine Filter.eventually_atTop.mpr ⟨B, fun i hi ↦ ?_⟩
    rw [hH_card i]
    dsimp only [m]
    omega
  obtain ⟨c, hc, N₀, hres⟩ := condNrd_lower_bound_of_shrinking hsub H hH_nr
    (inv_pos.mpr hc₁) (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 : ℝ) / 4 < 1) (fun i ↦ (hH_card i).symm ▸ hm_ge_one i)
    hshrink hgrowth htend
  have hexp : 1 / (1 - (1 : ℝ) / 4) = (4 : ℝ) / 3 := by norm_num
  refine ⟨c, hc, N₀, fun n hn ↦ ?_⟩
  simpa only [hexp] using hres n hn

/-- Super-linear conditional non-redundancy lower bound `condNrd p1Pred q1Pred n = Ω(n^{4/3})`. -/
theorem condNrd_p1_q1_lower_bound :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (condNrd p1Pred q1Pred n : ℝ) :=
  condNrd_lower_bound_of_r1_s1_substructure
    (fun j ↦ by fin_cases j <;> decide) isSubstructure_r1_s1_p1_q1

/-- Super-linear conditional non-redundancy lower bound `condNrd p2Pred q2Pred n = Ω(n^{4/3})`. -/
theorem condNrd_p2_q2_lower_bound :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (condNrd p2Pred q2Pred n : ℝ) :=
  condNrd_lower_bound_of_r1_s1_substructure
    (fun j ↦ by fin_cases j <;> decide) isSubstructure_r1_s1_p2_q2

private noncomputable def bertrandPrime : ℕ → {q : ℕ // q.Prime}
  | 0 => ⟨2, Nat.prime_two⟩
  | i + 1 =>
    let prev := bertrandPrime i
    let h := Nat.exists_prime_lt_and_le_two_mul prev.1 prev.2.ne_zero
    ⟨h.choose, h.choose_spec.1⟩

private lemma bertrandPrime_lt_succ (i : ℕ) :
    (bertrandPrime i).1 < (bertrandPrime (i + 1)).1 :=
  (Nat.exists_prime_lt_and_le_two_mul
    (bertrandPrime i).1 (bertrandPrime i).2.ne_zero).choose_spec.2.1

private lemma bertrandPrime_succ_le_two_mul (i : ℕ) :
    (bertrandPrime (i + 1)).1 ≤ 2 * (bertrandPrime i).1 :=
  (Nat.exists_prime_lt_and_le_two_mul
    (bertrandPrime i).1 (bertrandPrime i).2.ne_zero).choose_spec.2.2

private lemma add_two_le_bertrandPrime (i : ℕ) : i + 2 ≤ (bertrandPrime i).1 := by
  induction i with
  | zero => simp [bertrandPrime]
  | succ i ih =>
    have hlt := bertrandPrime_lt_succ i
    omega

private lemma not_both_preimage_univ_fin2 {I : Finset (Fin 2 ⊕ Fin 2)} (hI : I ≠ Finset.univ) :
    I.preimage Sum.inl Sum.inl_injective.injOn ≠ Finset.univ ∨
      I.preimage Sum.inr Sum.inr_injective.injOn ≠ Finset.univ := by
  by_contra hboth
  push Not at hboth
  apply hI
  ext k
  simp only [Finset.mem_univ, iff_true]
  cases k with
  | inl i => exact Finset.mem_preimage.mp (by rw [hboth.1]; exact Finset.mem_univ i)
  | inr j => exact Finset.mem_preimage.mp (by rw [hboth.2]; exact Finset.mem_univ j)

private lemma map_symm_ne_univ_fin4 (e : Fin 2 ⊕ Fin 2 ≃ Fin 4) {I : Finset (Fin 4)}
    (hI : I ≠ Finset.univ) : I.map e.symm.toEmbedding ≠ Finset.univ := by
  intro heq
  apply hI
  ext j
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨j', _, hjj⟩ := Finset.mem_map.mp (by rw [heq]; exact Finset.mem_univ (e.symm j))
  rwa [← e.symm.injective hjj]

/-- Super-linear conditional non-redundancy lower bound `condNrd p3Pred q3Pred n = Ω(n^{6/5})`. -/
theorem condNrd_p3_q3_lower_bound :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, c * (n : ℝ) ^ ((6 : ℝ) / 5) ≤ (condNrd p3Pred q3Pred n : ℝ) := by
  classical
  let e_idx : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv (m := 2) (n := 2)
  let V : ℕ → Fin 4 → Type := fun i ↦
    let q := (bertrandPrime i).1
    let F := Fin.cases (ZMod q × ZMod q) (fun _ ↦ ZMod q × ZMod q)
    fun j ↦ Sum.elim F F (e_idx.symm j)
  let H : ∀ i : ℕ, PartiteHypergraph (Fin 4) (V i) := fun i ↦
    let G := affinePlaneBipartite (bertrandPrime i).1
    let H₁ := bipartiteToPartite G (affinePlaneBipartite_edgeSet_finite (bertrandPrime i).1)
    (H₁.boxProd H₁).reindex e_idx
  have hH_card : ∀ i : ℕ, (H i).edges.card = (bertrandPrime i).1 ^ 6 := by
    intro i
    have : NeZero (bertrandPrime i).1 := ⟨(bertrandPrime i).2.ne_zero⟩
    dsimp only [H]
    rw [PartiteHypergraph.card_reindex_edges, PartiteHypergraph.card_boxProd_edges,
      card_bipartiteToPartite_edges, card_affinePlaneBipartite_edges]
    ring
  have hH_nr : ∀ i : ℕ, IsCondNonRedundant r2Pred s2Pred (H i).toUniform := by
    intro i
    have : Fact (bertrandPrime i).1.Prime := ⟨(bertrandPrime i).2⟩
    have h₁ := (six_le_egirth_iff_isCondNonRedundant (affinePlaneBipartite (bertrandPrime i).1)
      (affinePlaneBipartite_edgeSet_finite (bertrandPrime i).1)).mp
      (six_le_egirth_affinePlaneBipartite (bertrandPrime i).1)
    exact (h₁.boxProd c6StarPred_subset_c6Pred h₁).reindex e_idx
  have hcard_pos : ∀ i : ℕ, 1 ≤ (H i).edges.card := by
    intro i
    rw [hH_card i]
    exact Nat.one_le_pow 6 _ (bertrandPrime i).2.pos
  have hshrink : ∀ (i : ℕ) (j : Fin 4),
      (((H i).proj (![{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}] j)).edges.card : ℝ) ≤
        1 * ((H i).edges.card : ℝ) ^ (1 - (1 : ℝ) / 6) := by
    intro i j
    let q := (bertrandPrime i).1
    have : NeZero q := ⟨(bertrandPrime i).2.ne_zero⟩
    let G := affinePlaneBipartite q
    let H₁ := bipartiteToPartite G (affinePlaneBipartite_edgeSet_finite q)
    let Ij := (![{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}] : Fin 4 → Finset (Fin 4)) j
    have hIj_ne : Ij ≠ Finset.univ := by fin_cases j <;> decide
    let I' := Ij.map e_idx.symm.toEmbedding
    have hI'_ne : I' ≠ Finset.univ := map_symm_ne_univ_fin4 e_idx hIj_ne
    have hproj_le_q5 : ((H i).proj Ij).edges.card ≤ q ^ 5 := by
      refine ((H₁.boxProd H₁).card_proj_reindex_edges_le e_idx Ij).trans ?_
      refine (H₁.card_proj_boxProd_edges_le H₁ I').trans ?_
      rcases not_both_preimage_univ_fin2 hI'_ne with hL | hR
      · have h1 : (H₁.proj (I'.preimage Sum.inl Sum.inl_injective.injOn)).edges.card ≤ q * q := by
          simpa only [Fintype.card_prod, ZMod.card, max_self] using
            card_proj_bipartiteToPartite_le G (affinePlaneBipartite_edgeSet_finite q) hL
        have h2 : (H₁.proj (I'.preimage Sum.inr Sum.inr_injective.injOn)).edges.card ≤ q ^ 3 := by
          refine (H₁.card_proj_edges_le _).trans_eq ?_
          dsimp only [H₁, G]
          rw [card_bipartiteToPartite_edges, card_affinePlaneBipartite_edges]
        exact (Nat.mul_le_mul h1 h2).trans_eq (by ring)
      · have h1 : (H₁.proj (I'.preimage Sum.inl Sum.inl_injective.injOn)).edges.card ≤ q ^ 3 := by
          refine (H₁.card_proj_edges_le _).trans_eq ?_
          dsimp only [H₁, G]
          rw [card_bipartiteToPartite_edges, card_affinePlaneBipartite_edges]
        have h2 : (H₁.proj (I'.preimage Sum.inr Sum.inr_injective.injOn)).edges.card ≤ q * q := by
          simpa only [Fintype.card_prod, ZMod.card, max_self] using
            card_proj_bipartiteToPartite_le G (affinePlaneBipartite_edgeSet_finite q) hR
        exact (Nat.mul_le_mul h1 h2).trans_eq (by ring)
    rw [one_mul, hH_card i]
    have hcast_q5 : (((H i).proj Ij).edges.card : ℝ) ≤ (q : ℝ) ^ (5 : ℕ) := by
      exact_mod_cast hproj_le_q5
    have hcast_q6 : ((q ^ 6 : ℕ) : ℝ) = (q : ℝ) ^ (6 : ℕ) := by push_cast; rfl
    rw [hcast_q6, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
    refine hcast_q5.trans_eq ?_
    rw [← Real.rpow_natCast]
    norm_num
  have hgrowth : ∀ i : ℕ,
      ((H i).edges.card : ℝ) ≤ ((H (i + 1)).edges.card : ℝ) ∧
        ((H (i + 1)).edges.card : ℝ) ≤ 64 * ((H i).edges.card : ℝ) := by
    intro i
    rw [hH_card i, hH_card (i + 1)]
    have hle : (bertrandPrime i).1 ^ 6 ≤ (bertrandPrime (i + 1)).1 ^ 6 :=
      Nat.pow_le_pow_left (bertrandPrime_lt_succ i).le 6
    have hle2 : (bertrandPrime (i + 1)).1 ^ 6 ≤ 64 * (bertrandPrime i).1 ^ 6 := by
      calc
        (bertrandPrime (i + 1)).1 ^ 6 ≤ (2 * (bertrandPrime i).1) ^ 6 :=
          Nat.pow_le_pow_left (bertrandPrime_succ_le_two_mul i) 6
        _ = 64 * (bertrandPrime i).1 ^ 6 := by ring
    exact ⟨by exact_mod_cast hle, by exact_mod_cast hle2⟩
  have htend : Filter.Tendsto (fun i ↦ (H i).edges.card) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    refine Filter.eventually_atTop.mpr ⟨B, fun i hi ↦ ?_⟩
    rw [hH_card i]
    have hp_ge : i + 2 ≤ (bertrandPrime i).1 := add_two_le_bertrandPrime i
    have hpow : (bertrandPrime i).1 ≤ (bertrandPrime i).1 ^ 6 :=
      Nat.le_self_pow (by decide : 6 ≠ 0) _
    omega
  obtain ⟨c, hc, N₀, hres⟩ := condNrd_lower_bound_of_shrinking isSubstructure_r2_s2_p3_q3 H hH_nr
    zero_lt_one (by norm_num : (1 : ℝ) ≤ 64) (by norm_num : (0 : ℝ) < 1 / 6)
    (by norm_num : (1 : ℝ) / 6 < 1) hcard_pos hshrink hgrowth htend
  have hexp : 1 / (1 - (1 : ℝ) / 6) = (6 : ℝ) / 5 := by norm_num
  refine ⟨c, hc, N₀, fun n hn ↦ ?_⟩
  simpa only [hexp] using hres n hn

/-- Super-linear conditional non-redundancy lower bound
`condNrd (projPred {0, 1, 2, 3} cat5Pred) (projPred {0, 1, 2, 3} cat5SupPred) n = Ω(n^{6/5})`. -/
theorem condNrd_proj4_cat5_lower_bound :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c * (n : ℝ) ^ ((6 : ℝ) / 5) ≤
        (condNrd (projPred {0, 1, 2, 3} cat5Pred) (projPred {0, 1, 2, 3} cat5SupPred) n : ℝ) := by
  obtain ⟨c, hc, N₀, hres⟩ := condNrd_p3_q3_lower_bound
  refine ⟨c, hc, N₀, fun n hn ↦ ?_⟩
  rw [← condNrd_p3_q3_eq_projPred n]
  exact hres n hn

/-- At `n = 2`, `condNrd p3Pred q3Pred 2 ≤ 2 < 2^{6/5}`, showing that a positive constant
prefactor is required in the `Ω(n^{6/5})` lower bound. -/
theorem erratum_condNrd_p3_q3_two_lt :
    (condNrd p3Pred q3Pred 2 : ℝ) < (2 : ℝ) ^ ((6 : ℝ) / 5) := by
  have hle2 : condNrd p3Pred q3Pred 2 ≤ 2 := by
    apply condNrd_le_of_forall
    intro H hH
    by_cases hconst : ∀ e ∈ H.edges, ∀ i : Fin 4, e i = e 0
    · have hinj : Set.InjOn (fun e : Fin 4 → Fin 2 ↦ e 0) H.edges := fun e₁ he₁ e₂ he₂ heq ↦
        funext fun i ↦ (hconst e₁ he₁ i).trans (heq.trans (hconst e₂ he₂ i).symm)
      calc
        H.edges.card = (H.edges.image (fun e : Fin 4 → Fin 2 ↦ e 0)).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (Fin 2) := Finset.card_le_univ _
        _ = 2 := Fintype.card_fin 2
    · push Not at hconst
      obtain ⟨e₀, he₀, i₀, hi₀⟩ := hconst
      obtain ⟨ψ, hother, hself⟩ := hH e₀ he₀
      have hself0 : ψ ∘ e₀ = 0 := by
        obtain ⟨hq, hnp⟩ := hself
        exact (mem_q3Pred_iff.mp hq).resolve_left hnp
      have hsurj : ∀ v : Fin 2, ∃ i : Fin 4, e₀ i = v := by
        intro v
        have h0 : (e₀ 0).val < 2 := (e₀ 0).isLt
        have hi : (e₀ i₀).val < 2 := (e₀ i₀).isLt
        have hne : (e₀ i₀).val ≠ (e₀ 0).val := fun h ↦ hi₀ (Fin.ext h)
        have hv : v.val < 2 := v.isLt
        by_cases hv0 : v = e₀ 0
        · exact ⟨0, hv0.symm⟩
        · refine ⟨i₀, Fin.ext ?_⟩
          have hv0' : v.val ≠ (e₀ 0).val := fun h ↦ hv0 (Fin.ext h)
          omega
      have hψ0 : ∀ v : Fin 2, ψ v = 0 := by
        intro v
        obtain ⟨i, rfl⟩ := hsurj v
        exact congr_fun hself0 i
      have hcard_le1 : H.edges.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
        by_contra hne
        have he_ne : e₁ ≠ e₀ ∨ e₂ ≠ e₀ := by
          by_cases h1 : e₁ = e₀
          · exact Or.inr (fun h2 ↦ hne (h1.trans h2.symm))
          · exact Or.inl h1
        have hp_not0 : (0 : Fin 4 → Fin 3) ∉ p3Pred := by
          rw [mem_p3Pred_iff]; decide
        rcases he_ne with h1 | h2
        · have hp := hother e₁ he₁ h1
          have hcomp : ψ ∘ e₁ = 0 := funext fun i ↦ hψ0 (e₁ i)
          exact hp_not0 (hcomp ▸ hp)
        · have hp := hother e₂ he₂ h2
          have hcomp : ψ ∘ e₂ = 0 := funext fun i ↦ hψ0 (e₂ i)
          exact hp_not0 (hcomp ▸ hp)
      exact hcard_le1.trans (by omega)
  have hcast : (condNrd p3Pred q3Pred 2 : ℝ) ≤ 2 := by exact_mod_cast hle2
  have hpow : (2 : ℝ) < (2 : ℝ) ^ ((6 : ℝ) / 5) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (1 : ℝ) < (6 : ℝ) / 5)
  exact hcast.trans_lt hpow

end Papers.arxiv_2605_19055
