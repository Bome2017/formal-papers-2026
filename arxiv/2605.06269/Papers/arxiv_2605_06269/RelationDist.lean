module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prince Mathew, Saina Sunny, "Edit Distance
   of Finite-Valued Transducers", arXiv:2605.06269, https://arxiv.org/abs/2605.06269. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06269.EditMetrics
public import Mathlib.Computability.RE
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Basic

/-!
# Relation Distances, Relative Distance, Examples, and Proposition `prop:disttoclose`

This module formalizes directed and Hausdorff distances between languages, distance between word
relations (Definition `def:distrel`, `main.tex:223-235`), Example `app:exdistance`
(`main.tex:239-268`), relative distance (Definition `def:relative`, `main.tex:435-439`), Lemma
`prop:multusingreldis` (`main.tex:442-447`), the remark example (`main.tex:458`), and
Proposition `prop:disttoclose` (`main.tex:472-476`).

## Main definitions

* `Papers.arxiv_2605_06269.WordRel`, `relDom`, `relImage`, `IsKValued`, `IsFiniteValued`,
  `IsFunctional`, `partialFunRel`.
* `Papers.arxiv_2605_06269.directedDist`, `hausdorffDist`, `relDistance`, `relDist`.
* `Papers.arxiv_2605_06269.enatToOption`, `optionToENat`, `expBinarySearch`.

## Main results

* `Papers.arxiv_2605_06269.relDistance_eq_zero_iff`, `relDistance_comm`, `relDistance_triangle`:
  metric axioms for `relDistance`.
* `Papers.arxiv_2605_06269.relDistance_union_eq_relDist`: Lemma `prop:multusingreldis`.
* `Papers.arxiv_2605_06269.example_exdistance_one`, `example_exdistance_two`: Example
  `app:exdistance`.
* `Papers.arxiv_2605_06269.remark_relDist_needed`: Remark example (`main.tex:458`).
* `Papers.arxiv_2605_06269.computable_relDist_iff`: Proposition `prop:disttoclose`.
-/

public section

namespace Papers.arxiv_2605_06269

open Cslib.Algorithms.Lean.EditDistance

/-! ### Relations, Hausdorff distance, relation distance, and relative distance -/

section RelationDistances

variable {A B : Type*}

/-- A word relation between `A^*` and `B^*`. -/
abbrev WordRel (A B : Type*) := Set (List A × List B)

/-- The domain of a word relation `R`: words `u` with at least one related output `v`. -/
@[expose] def relDom (R : WordRel A B) : Set (List A) := {u | ∃ v, (u, v) ∈ R}

/-- The set of outputs `R(u)` associated to an input word `u`. -/
@[expose] def relImage (R : WordRel A B) (u : List A) : Set (List B) := {v | (u, v) ∈ R}

theorem mem_relDom_iff {R : WordRel A B} {u : List A} :
    u ∈ relDom R ↔ (relImage R u).Nonempty := Iff.rfl

theorem mem_relImage_iff {R : WordRel A B} {u : List A} {v : List B} :
    v ∈ relImage R u ↔ (u, v) ∈ R := Iff.rfl

/-- A relation `R` is `k`-valued if every input word has at most `k` outputs (`main.tex:135`). -/
@[expose] def IsKValued (k : ℕ) (R : WordRel A B) : Prop :=
  ∀ u, ∃ s : Finset (List B), s.card ≤ k ∧ ∀ v, (u, v) ∈ R → v ∈ s

/-- A relation `R` is finite-valued if it is `k`-valued for some `k ∈ ℕ`. -/
@[expose] def IsFiniteValued (R : WordRel A B) : Prop :=
  ∃ k, IsKValued k R

/-- A relation `R` is functional (a partial function) if every input has at most one output. -/
@[expose] def IsFunctional (R : WordRel A B) : Prop :=
  ∀ u v₁ v₂, (u, v₁) ∈ R → (u, v₂) ∈ R → v₁ = v₂

/-- The graph of a partial function `f : List A → Option (List B)` as a word relation. -/
@[expose] def partialFunRel (f : List A → Option (List B)) : WordRel A B :=
  {p | f p.1 = some p.2}

theorem mem_partialFunRel_iff {f : List A → Option (List B)} {u : List A} {v : List B} :
    (u, v) ∈ partialFunRel f ↔ f u = some v := Iff.rfl

theorem isFunctional_partialFunRel (f : List A → Option (List B)) :
    IsFunctional (partialFunRel f) := by
  intro u v₁ v₂ h1 h2
  simp only [partialFunRel, Set.mem_ofPred_eq] at h1 h2
  exact Option.some.inj (h1.symm.trans h2)

theorem mem_relDom_partialFunRel {f : List A → Option (List B)} {u : List A} :
    u ∈ relDom (partialFunRel f) ↔ (f u).isSome := by
  simp only [relDom, partialFunRel, Set.mem_ofPred_eq, Option.isSome_iff_exists]

/-- Directed distance $\overset{\rightsquigarrow}{d}(L, L') = \sup_{w \in L} \inf_{w' \in L'}
d(w, w')$ in `ℕ∞` (`main.tex:218`). -/
noncomputable def directedDist (d : List B → List B → ℕ) (L L' : Set (List B)) : ℕ∞ :=
  ⨆ w ∈ L, ⨅ w' ∈ L', (d w w' : ℕ∞)

/-- Hausdorff distance $H_d(L, L') = \max\{\overset{\rightsquigarrow}{d}(L, L'),
\overset{\rightsquigarrow}{d}(L', L)\}$ in `ℕ∞` (`main.tex:220`). -/
noncomputable def hausdorffDist (d : List B → List B → ℕ) (L L' : Set (List B)) : ℕ∞ :=
  max (directedDist d L L') (directedDist d L' L)

/-- Distance between two word relations $d(R, S) \in \mathbb{N}_\infty$
(Definition `def:distrel`, `main.tex:223-235`). -/
noncomputable def relDistance (d : List B → List B → ℕ) (R S : WordRel A B) : ℕ∞ :=
  by
    classical
    exact if relDom R = relDom S then
      ⨆ w ∈ relDom R, hausdorffDist d (relImage R w) (relImage S w)
    else ⊤

/-- Relative distance $\overrightarrow{d}(f, R) \in \mathbb{N}_\infty$ from a partial function
`f` to a relation `R` (Definition `def:relative`, `main.tex:435-439`). -/
noncomputable def relDist (d : List B → List B → ℕ)
    (f : List A → Option (List B)) (R : WordRel A B) : ℕ∞ :=
  by
    classical
    exact if relDom (partialFunRel f) ⊆ relDom R then
      ⨆ u, ⨆ v, ⨆ (_ : f u = some v), ⨅ v' ∈ relImage R u, (d v v' : ℕ∞)
    else ⊤

theorem directedDist_le_nat_iff {d : List B → List B → ℕ} {L L' : Set (List B)} {k : ℕ} :
    directedDist d L L' ≤ k ↔ ∀ w ∈ L, ∃ w' ∈ L', d w w' ≤ k := by
  simp only [directedDist, iSup_le_iff]
  constructor
  · intro h w hw
    have hinf := h w hw
    by_contra hno
    push Not at hno
    have hge : ((k + 1 : ℕ) : ℕ∞) ≤ ⨅ w' ∈ L', (d w w' : ℕ∞) := by
      refine le_iInf fun w' ↦ le_iInf fun hw' ↦ ?_
      exact_mod_cast Nat.succ_le_of_lt (hno w' hw')
    have hle : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := hge.trans hinf
    have hnat : k + 1 ≤ k := by exact_mod_cast hle
    omega
  · intro h w hw
    obtain ⟨w', hw', hle⟩ := h w hw
    exact (iInf₂_le w' hw').trans (by exact_mod_cast hle)

theorem hausdorffDist_le_nat_iff {d : List B → List B → ℕ} {L L' : Set (List B)} {k : ℕ} :
    hausdorffDist d L L' ≤ k ↔
      (∀ w ∈ L, ∃ w' ∈ L', d w w' ≤ k) ∧ (∀ w' ∈ L', ∃ w ∈ L, d w' w ≤ k) := by
  simp only [hausdorffDist, max_le_iff, directedDist_le_nat_iff]

theorem relDistance_le_nat_iff {d : List B → List B → ℕ} {R S : WordRel A B} {k : ℕ} :
    relDistance d R S ≤ k ↔
      relDom R = relDom S ∧
      (∀ u v₁, (u, v₁) ∈ R → ∃ v₂, (u, v₂) ∈ S ∧ d v₁ v₂ ≤ k) ∧
      (∀ u v₂, (u, v₂) ∈ S → ∃ v₁, (u, v₁) ∈ R ∧ d v₂ v₁ ≤ k) := by
  classical
  simp only [relDistance]
  split_ifs with hdom
  · simp only [iSup_le_iff, hausdorffDist_le_nat_iff, relImage, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨hdom, fun u v₁ hv₁ ↦ (h u ⟨v₁, hv₁⟩).1 v₁ hv₁,
        fun u v₂ hv₂ ↦ (h u (hdom ▸ ⟨v₂, hv₂⟩)).2 v₂ hv₂⟩
    · rintro ⟨_, h1, h2⟩ u _
      exact ⟨fun v₁ hv₁ ↦ h1 u v₁ hv₁, fun v₂ hv₂ ↦ h2 u v₂ hv₂⟩
  · constructor
    · intro h
      exact absurd (lt_of_le_of_lt h (ENat.natCast_lt_top k)) (lt_irrefl _)
    · rintro ⟨h, _, _⟩
      exact absurd h hdom

theorem relDistance_lt_top_iff {d : List B → List B → ℕ} {R S : WordRel A B} :
    relDistance d R S < ⊤ ↔ ∃ k : ℕ, relDistance d R S ≤ k := by
  constructor
  · intro h
    cases hx : relDistance d R S with
    | top => rw [hx] at h; exact absurd h (lt_irrefl _)
    | coe k => exact ⟨k, le_rfl⟩
  · rintro ⟨k, hk⟩
    exact lt_of_le_of_lt hk (ENat.natCast_lt_top k)

theorem relDist_le_nat_iff {d : List B → List B → ℕ}
    {f : List A → Option (List B)} {R : WordRel A B} {k : ℕ} :
    relDist d f R ≤ k ↔
      ∀ u v, f u = some v → ∃ v', (u, v') ∈ R ∧ d v v' ≤ k := by
  classical
  simp only [relDist]
  split_ifs with hdom
  · simp only [iSup_le_iff]
    constructor
    · intro h u v hfu
      have hinf := h u v hfu
      by_contra hno
      push Not at hno
      have hge : ((k + 1 : ℕ) : ℕ∞) ≤ ⨅ v' ∈ relImage R u, (d v v' : ℕ∞) := by
        refine le_iInf fun v' ↦ le_iInf fun hv' ↦ ?_
        exact_mod_cast Nat.succ_le_of_lt (hno v' hv')
      have hnat : k + 1 ≤ k := by exact_mod_cast hge.trans hinf
      omega
    · intro h u v hfu
      obtain ⟨v', hv', hle⟩ := h u v hfu
      exact (iInf₂_le v' hv').trans (by exact_mod_cast hle)
  · constructor
    · intro h
      exact absurd (lt_of_le_of_lt h (ENat.natCast_lt_top k)) (lt_irrefl _)
    · intro h
      exfalso
      apply hdom
      intro u ⟨v, hfu⟩
      obtain ⟨v', hv', _⟩ := h u v hfu
      exact ⟨v', hv'⟩

theorem relDist_lt_top_iff {d : List B → List B → ℕ}
    {f : List A → Option (List B)} {R : WordRel A B} :
    relDist d f R < ⊤ ↔ ∃ k : ℕ, relDist d f R ≤ k := by
  constructor
  · intro h
    cases hx : relDist d f R with
    | top => rw [hx] at h; exact absurd h (lt_irrefl _)
    | coe k => exact ⟨k, le_rfl⟩
  · rintro ⟨k, hk⟩
    exact lt_of_le_of_lt hk (ENat.natCast_lt_top k)

/-- Metric properties of `relDistance` for any metric `d` (`main.tex:236-237`): separation. -/
theorem relDistance_eq_zero_iff {d : List B → List B → ℕ}
    (hsep : ∀ x y, d x y = 0 ↔ x = y) (R S : WordRel A B) :
    relDistance d R S = 0 ↔ R = S := by
  rw [← le_zero_iff]
  change relDistance d R S ≤ (0 : ℕ) ↔ R = S
  rw [relDistance_le_nat_iff]
  constructor
  · rintro ⟨_, h1, h2⟩
    ext ⟨u, v⟩
    constructor
    · intro hv
      obtain ⟨v', hv', h0⟩ := h1 u v hv
      have : v = v' := (hsep v v').mp (Nat.eq_zero_of_le_zero h0)
      exact this ▸ hv'
    · intro hv
      obtain ⟨v', hv', h0⟩ := h2 u v hv
      have : v = v' := (hsep v v').mp (Nat.eq_zero_of_le_zero h0)
      exact this ▸ hv'
  · rintro rfl
    exact ⟨rfl, fun u v hv ↦ ⟨v, hv, by rw [(hsep v v).mpr rfl]⟩,
      fun u v hv ↦ ⟨v, hv, by rw [(hsep v v).mpr rfl]⟩⟩

/-- Metric properties of `relDistance`: symmetry. -/
theorem relDistance_comm {d : List B → List B → ℕ} (R S : WordRel A B) :
    relDistance d R S = relDistance d S R := by
  classical
  simp only [relDistance]
  by_cases h : relDom R = relDom S
  · simp only [h, ↓reduceIte]
    congr 1; ext w; congr 1; ext _
    exact max_comm _ _
  · have h' : relDom S ≠ relDom R := Ne.symm h
    simp only [h, h', ↓reduceIte]

/-- Metric properties of `relDistance`: triangle inequality. -/
theorem relDistance_triangle {d : List B → List B → ℕ}
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (R S T : WordRel A B) :
    relDistance d R T ≤ relDistance d R S + relDistance d S T := by
  cases h1 : relDistance d R S with
  | top => simp
  | coe k₁ =>
    cases h2 : relDistance d S T with
    | top => simp
    | coe k₂ =>
      have hk1 := (relDistance_le_nat_iff (k := k₁)).mp h1.le
      have hk2 := (relDistance_le_nat_iff (k := k₂)).mp h2.le
      rw [← ENat.natCast_add, relDistance_le_nat_iff]
      refine ⟨hk1.1.trans hk2.1, ?_, ?_⟩
      · intro u v₁ hv₁
        obtain ⟨v₂, hv₂, hd1⟩ := hk1.2.1 u v₁ hv₁
        obtain ⟨v₃, hv₃, hd2⟩ := hk2.2.1 u v₂ hv₂
        exact ⟨v₃, hv₃, (htri v₁ v₂ v₃).trans (Nat.add_le_add hd1 hd2)⟩
      · intro u v₃ hv₃
        obtain ⟨v₂, hv₂, hd2⟩ := hk2.2.2 u v₃ hv₃
        obtain ⟨v₁, hv₁, hd1⟩ := hk1.2.2 u v₂ hv₂
        exact ⟨v₁, hv₁, (htri v₃ v₂ v₁).trans (by have := Nat.add_le_add hd2 hd1; omega)⟩

/-- **Lemma `prop:multusingreldis`** (`main.tex:442-447`): for finite unions of partial functions
$R = \bigcup_{i \in [m]} f_i$ and $S = \bigcup_{j \in [n]} g_j$ and any integer-valued metric $d$,
$d(R, S) = \max(\{\overrightarrow{d}(f_i, S)\} \cup \{\overrightarrow{d}(g_j, R)\})$ if
$\dom(R) = \dom(S)$, and $\infty$ otherwise. -/
theorem relDistance_union_eq_relDist {m n : ℕ}
    (d : List B → List B → ℕ)
    (f : Fin m → List A → Option (List B))
    (g : Fin n → List A → Option (List B)) :
    let R : WordRel A B := ⋃ i, partialFunRel (f i)
    let S : WordRel A B := ⋃ j, partialFunRel (g j)
    relDistance d R S =
      by
        classical
        exact if relDom R = relDom S then
          max (⨆ i, relDist d (f i) S) (⨆ j, relDist d (g j) R)
        else ⊤ := by
  classical
  intro R S
  by_cases hdom : relDom R = relDom S
  · simp only [hdom, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · cases hrhs : max (⨆ i, relDist d (f i) S) (⨆ j, relDist d (g j) R) with
      | top => exact le_top
      | coe k =>
        have h1 : ∀ i, relDist d (f i) S ≤ k := fun i ↦
          (le_iSup (fun i ↦ relDist d (f i) S) i).trans ((le_max_left _ _).trans hrhs.le)
        have h2 : ∀ j, relDist d (g j) R ≤ k := fun j ↦
          (le_iSup (fun j ↦ relDist d (g j) R) j).trans ((le_max_right _ _).trans hrhs.le)
        rw [relDistance_le_nat_iff]
        refine ⟨hdom, ?_, ?_⟩
        · intro u v₁ hv₁
          rcases Set.mem_iUnion.mp hv₁ with ⟨i, hi⟩
          exact (relDist_le_nat_iff.mp (h1 i)) u v₁ hi
        · intro u v₂ hv₂
          rcases Set.mem_iUnion.mp hv₂ with ⟨j, hj⟩
          exact (relDist_le_nat_iff.mp (h2 j)) u v₂ hj
    · cases hlhs : relDistance d R S with
      | top => exact le_top
      | coe k =>
        have hk := relDistance_le_nat_iff.mp hlhs.le
        rw [max_le_iff]
        refine ⟨iSup_le fun i ↦ relDist_le_nat_iff.mpr fun u v hfu ↦ ?_,
          iSup_le fun j ↦ relDist_le_nat_iff.mpr fun u v hgu ↦ ?_⟩
        · exact hk.2.1 u v (Set.mem_iUnion.mpr ⟨i, hfu⟩)
        · exact hk.2.2 u v (Set.mem_iUnion.mpr ⟨j, hgu⟩)
  · simp only [relDistance, hdom, ↓reduceIte]

end RelationDistances

/-! ### Example `app:exdistance` (`main.tex:239-268`) and Remark (`main.tex:458`) -/

section Examples

private theorem lcsLength_replicate_ne {a b : Bool} (hab : a ≠ b) (n : ℕ) :
    lcsLength (List.replicate n a) (List.replicate n b) = 0 := by
  obtain ⟨h1, h2, hlen⟩ := lcs_spec (List.replicate n a) (List.replicate n b)
  cases hz : lcs (List.replicate n a) (List.replicate n b) with
  | nil => simp [← hlen, hz]
  | cons c cs =>
    have hc1 : c ∈ List.replicate n a := h1.subset (by simp [hz])
    have hc2 : c ∈ List.replicate n b := h2.subset (by simp [hz])
    rw [List.mem_replicate] at hc1 hc2
    exact absurd (hc1.2.symm.trans hc2.2) hab

/-- **Example `app:exdistance` (1)** (`main.tex:244-255`): for $R(w) = \{a^{|w|}, b^{|w|}\}$ and
$S(w) = \{a^{|w|}\}$ over $\{a, b\}^*$, $d(R, S) = \infty$ for every
$d \in \{d_{lcs}, d_l, d_{dl}\}$. -/
theorem example_exdistance_one (d : EditMetric) :
    let R : WordRel Bool Bool :=
      {p | p.2 = List.replicate p.1.length false ∨ p.2 = List.replicate p.1.length true}
    let S : WordRel Bool Bool := {p | p.2 = List.replicate p.1.length false}
    relDistance (wordDist d) R S = ⊤ := by
  intro R S
  by_contra hne
  have hlt : relDistance (wordDist d) R S < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨k, hk⟩ := relDistance_lt_top_iff.mp hlt
  have hk' := relDistance_le_nat_iff.mp hk
  let w : List Bool := List.replicate (k + 1) false
  obtain ⟨v₂, hv₂, hle⟩ := hk'.2.1 w (List.replicate w.length true) (Or.inr rfl)
  simp only [S, Set.mem_ofPred_eq] at hv₂
  subst hv₂
  have hdl : wordDist .lcs (List.replicate w.length true) (List.replicate w.length false) ≤
      2 * k := (wordDist_equiv_lcs d _ _).2.trans (Nat.mul_le_mul_left 2 hle)
  have heq := wordDist_lcs_add_two_mul_lcsLength
    (List.replicate w.length true) (List.replicate w.length false)
  rw [lcsLength_replicate_ne (by decide)] at heq
  simp only [w, List.length_replicate] at heq hdl
  omega

/-- Repeating a 2-letter block `[a, b]` `n` times, i.e., $(ab)^n$. -/
@[expose] def repeatPair (a b : Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => a :: b :: repeatPair a b n

private theorem repeatPair_comm_dist_le_two (d : EditMetric) (n : ℕ) :
    wordDist d (repeatPair true false n) (repeatPair false true n) ≤ 2 := by
  cases n with
  | zero => simp [repeatPair]
  | succ n =>
    have hshift : ∀ m, repeatPair true false (m + 1) =
        [true] ++ (repeatPair false true m ++ [false]) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        calc repeatPair true false (m + 2)
            = true :: false :: repeatPair true false (m + 1) := rfl
          _ = true :: false :: ([true] ++ (repeatPair false true m ++ [false])) := by rw [ih]
          _ = [true] ++ (repeatPair false true (m + 1) ++ [false]) := rfl
    have hshift2 : ∀ m, repeatPair false true (m + 1) =
        (repeatPair false true m ++ [false]) ++ [true] := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        calc repeatPair false true (m + 2)
            = false :: true :: repeatPair false true (m + 1) := rfl
          _ = false :: true :: ((repeatPair false true m ++ [false]) ++ [true]) := by rw [ih]
          _ = (repeatPair false true (m + 1) ++ [false]) ++ [true] := rfl
    rw [hshift n, hshift2 n]
    have hdel : OneStepEdit d ([true] ++ (repeatPair false true n ++ [false]))
        (repeatPair false true n ++ [false]) := by
      simpa using OneStepEdit.del d [] (repeatPair false true n ++ [false]) true
    have hins : OneStepEdit d (repeatPair false true n ++ [false])
        ((repeatPair false true n ++ [false]) ++ [true]) := by
      simpa using OneStepEdit.ins d (repeatPair false true n ++ [false]) [] true
    exact (isLeast_wordDist d _ _).2 (EditSteps.step hdel (EditSteps.step hins (EditSteps.refl _)))

private theorem not_oneStep_baba_abab :
    ¬ OneStepEdit .dl [true, false, true, false] [false, true, false, true] := by
  intro h
  generalize hu : ([true, false, true, false] : List Bool) = u at h
  generalize hv : ([false, true, false, true] : List Bool) = v at h
  cases h with
  | ins _ p q a =>
    have hlu := congrArg List.length hu
    have hlv := congrArg List.length hv
    simp at hlu hlv; omega
  | del _ p q a =>
    have hlu := congrArg List.length hu
    have hlv := congrArg List.length hv
    simp at hlu hlv; omega
  | sub _ _ p q a b =>
    rcases p with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, p'⟩⟩⟩⟩ <;>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hu hv
    · obtain ⟨_, hq⟩ := hu; obtain ⟨_, hq'⟩ := hv
      rw [← hq] at hq'; simp at hq'
    · exact Bool.noConfusion (hu.1.trans hv.1.symm)
    · exact Bool.noConfusion (hu.1.trans hv.1.symm)
    · exact Bool.noConfusion (hu.1.trans hv.1.symm)
    · exact Bool.noConfusion (hu.1.trans hv.1.symm)
  | swap p q a b =>
    rcases p with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, p'⟩⟩⟩ <;>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hu hv
    · obtain ⟨_, _, hq⟩ := hu; obtain ⟨_, _, hq'⟩ := hv
      rw [← hq] at hq'; simp at hq'
    · exact Bool.noConfusion (hu.1.trans hv.1.symm)
    · exact Bool.noConfusion (hu.1.trans hv.1.symm)
    · exact Bool.noConfusion (hu.1.trans hv.1.symm)

private theorem wordDist_dl_baba_abab :
    wordDist .dl [true, false, true, false] [false, true, false, true] = 2 := by
  have hle : wordDist .dl [true, false, true, false] [false, true, false, true] ≤ 2 :=
    repeatPair_comm_dist_le_two .dl 2
  have hge : 2 ≤ wordDist .dl [true, false, true, false] [false, true, false, true] := by
    by_contra hlt
    have hle1 : wordDist .dl [true, false, true, false] [false, true, false, true] ≤ 1 := by omega
    obtain ⟨n, hn, hsteps⟩ := wordDist_le_iff_exists_editSteps.mp hle1
    cases hsteps with
    | step h1 hrest =>
      cases hrest with
      | refl => exact not_oneStep_baba_abab h1
      | step _ _ => omega
  omega

/-- **Example `app:exdistance` (2)** (`main.tex:257-267`): for $R(w) = \{(ab)^{|w|}, (ba)^{|w|}\}$
and $S(w) = \{(ab)^{|w|}\}$ over $\{a, b\}^*$, $d(R, S) = 2$ for every
$d \in \{d_{lcs}, d_l, d_{dl}\}$. -/
theorem example_exdistance_two (d : EditMetric) :
    let R : WordRel Bool Bool :=
      {p | p.2 = repeatPair false true p.1.length ∨ p.2 = repeatPair true false p.1.length}
    let S : WordRel Bool Bool := {p | p.2 = repeatPair false true p.1.length}
    relDistance (wordDist d) R S = 2 := by
  intro R S
  apply le_antisymm
  · change relDistance (wordDist d) R S ≤ (2 : ℕ)
    rw [relDistance_le_nat_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext u
      simp only [relDom, R, S, Set.mem_ofPred_eq]
      exact ⟨fun _ ↦ ⟨_, rfl⟩, fun ⟨v, hv⟩ ↦ ⟨v, Or.inl hv⟩⟩
    · intro u v₁ hv₁
      simp only [R, Set.mem_ofPred_eq] at hv₁
      rcases hv₁ with hv₁ | hv₁
      · rw [hv₁]; exact ⟨repeatPair false true u.length, rfl, by simp⟩
      · rw [hv₁]
        exact ⟨repeatPair false true u.length, rfl, repeatPair_comm_dist_le_two d u.length⟩
    · intro u v₂ hv₂
      exact ⟨v₂, Or.inl hv₂, by simp⟩
  · by_contra hlt
    push Not at hlt
    have hle1 : relDistance (wordDist d) R S ≤ (1 : ℕ) := by
      cases hx : relDistance (wordDist d) R S with
      | top => rw [hx] at hlt; exact absurd hlt (not_lt_of_ge le_top)
      | coe k =>
        rw [hx] at hlt
        have hk : k < 2 := by exact_mod_cast hlt
        exact_mod_cast (show k ≤ 1 by omega)
    have hk1 := relDistance_le_nat_iff.mp hle1
    obtain ⟨v₂, hv₂, hdist⟩ := hk1.2.1 [false, false] (repeatPair true false 2) (Or.inr rfl)
    simp only [S, Set.mem_ofPred_eq, List.length_cons, List.length_nil] at hv₂
    subst hv₂
    have hdl_le : wordDist .dl (repeatPair true false 2) (repeatPair false true 2) ≤ 1 := by
      cases d with
      | dl => exact hdist
      | lev => exact (wordDist_dl_le_lev _ _).trans hdist
      | lcs => exact ((wordDist_dl_le_lev _ _).trans (wordDist_lev_le_lcs _ _)).trans hdist
    have h2 : wordDist .dl (repeatPair true false 2) (repeatPair false true 2) = 2 :=
      wordDist_dl_baba_abab
    omega

/-- **Remark example (`main.tex:458`)**: for $f(w) = a^{|w|}$, $g(w) = b^{|w|}$, and $R = f \cup g$,
$d(R, R) = 0$ while $d(f, R) = \infty$ and $d(g, R) = \infty$ (explaining why relative distance
$\overrightarrow{d}$ is needed in Lemma `prop:multusingreldis`). -/
theorem remark_relDist_needed (d : EditMetric) :
    let f : WordRel Bool Bool := {p | p.2 = List.replicate p.1.length false}
    let g : WordRel Bool Bool := {p | p.2 = List.replicate p.1.length true}
    let R : WordRel Bool Bool := f ∪ g
    relDistance (wordDist d) R R = 0 ∧
      relDistance (wordDist d) f R = ⊤ ∧ relDistance (wordDist d) g R = ⊤ := by
  intro f g R
  refine ⟨(relDistance_eq_zero_iff (wordDist_eq_zero_iff d) R R).mpr rfl, ?_, ?_⟩
  · rw [relDistance_comm]
    exact example_exdistance_one d
  · by_contra hne
    have hlt : relDistance (wordDist d) g R < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨k, hk⟩ := relDistance_lt_top_iff.mp hlt
    have hk' := relDistance_le_nat_iff.mp hk
    let w : List Bool := List.replicate (k + 1) false
    obtain ⟨v₁, hv₁, hle⟩ := hk'.2.2 w (List.replicate w.length false) (Or.inl rfl)
    simp only [g, Set.mem_ofPred_eq] at hv₁
    subst hv₁
    have hdl : wordDist .lcs (List.replicate w.length false) (List.replicate w.length true) ≤
        2 * k := (wordDist_equiv_lcs d _ _).2.trans (Nat.mul_le_mul_left 2 hle)
    have heq := wordDist_lcs_add_two_mul_lcsLength
      (List.replicate w.length false) (List.replicate w.length true)
    rw [lcsLength_replicate_ne (by decide)] at heq
    simp only [w, List.length_replicate] at heq hdl
    omega

end Examples

/-! ### Proposition `prop:disttoclose` (`main.tex:472-476`) -/

section PropDistToClose

/-- Convert `ℕ∞` to `Option ℕ` (`⊤ ↦ none`, `(k : ℕ∞) ↦ some k`). -/
@[expose] def enatToOption : ℕ∞ → Option ℕ
  | ⊤ => none
  | (k : ℕ) => some k

/-- Convert `Option ℕ` back to `ℕ∞` (`none ↦ ⊤`, `some k ↦ k`). -/
@[expose] def optionToENat : Option ℕ → ℕ∞
  | none => ⊤
  | some k => k

@[simp] theorem enatToOption_top : enatToOption ⊤ = none := rfl
@[simp] theorem enatToOption_natCast (k : ℕ) : enatToOption (k : ℕ∞) = some k := rfl
@[simp] theorem optionToENat_none : optionToENat none = ⊤ := rfl
@[simp] theorem optionToENat_some (k : ℕ) : optionToENat (some k) = k := rfl

@[simp] theorem optionToENat_enatToOption (x : ℕ∞) : optionToENat (enatToOption x) = x := by
  cases x <;> rfl

@[simp] theorem enatToOption_optionToENat (o : Option ℕ) : enatToOption (optionToENat o) = o := by
  cases o <;> rfl

/-- Binary search on `[lo, hi]` with structural fuel, returning the least `k ∈ [lo, hi]` with
`isLe k = true` (given `isLe hi = true`). -/
@[expose] def binarySearchAux (isLe : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    if hi ≤ lo then lo
    else
      let mid := (lo + hi) / 2
      if isLe mid then binarySearchAux isLe fuel lo mid
      else binarySearchAux isLe fuel (mid + 1) hi

private theorem binarySearchAux_spec (isLe : ℕ → Bool) (v : ℕ)
    (hspec : ∀ k, isLe k = true ↔ v ≤ k) :
    ∀ fuel lo hi, hi - lo ≤ fuel → lo ≤ v → v ≤ hi →
      binarySearchAux isLe fuel lo hi = v
  | 0, lo, hi, hfuel, hlo, hhi => by
    have : lo = hi := by omega
    subst this
    simp only [binarySearchAux]
    omega
  | fuel + 1, lo, hi, hfuel, hlo, hhi => by
    simp only [binarySearchAux]
    split_ifs with hle hmid
    · omega
    · have hv : v ≤ (lo + hi) / 2 := (hspec _).mp hmid
      exact binarySearchAux_spec isLe v hspec fuel lo ((lo + hi) / 2) (by omega) hlo hv
    · have hv : ¬ v ≤ (lo + hi) / 2 := fun h ↦ hmid ((hspec _).mpr h)
      exact binarySearchAux_spec isLe v hspec fuel ((lo + hi) / 2 + 1) hi (by omega)
        (by omega) hhi

/-- Computable exponential-and-binary search (`main.tex:479`): given computable deciders `isFin`
(for `val < ⊤`) and `isLe` (for `val ≤ k`), computes `enatToOption val : Option ℕ`. -/
@[expose] def expBinarySearch (val : ℕ∞) (isFin : Bool) (isLe : ℕ → Bool)
    (hFin : isFin = true ↔ val < ⊤) (hLe : ∀ k, isLe k = true ↔ val ≤ k) : Option ℕ :=
  if h : isFin = true then
    if isLe 0 = true then some 0
    else
      have hex : ∃ n : ℕ, isLe (2 ^ n) = true := by
        obtain ⟨k, hk⟩ : ∃ k : ℕ, val = k := by
          cases hx : val with
          | top => exact absurd (hx ▸ hFin.mp h) (lt_irrefl _)
          | coe k => exact ⟨k, rfl⟩
        refine ⟨k, (hLe (2 ^ k)).mpr ?_⟩
        rw [hk]
        exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
      let e := Nat.find hex
      some (binarySearchAux isLe (2 ^ e) (2 ^ (e - 1)) (2 ^ e))
  else none

theorem expBinarySearch_eq_none (val : ℕ∞) (isFin : Bool) (isLe : ℕ → Bool)
    (hFin : isFin = true ↔ val < ⊤) (hLe : ∀ k, isLe k = true ↔ val ≤ k) (hf : isFin ≠ true) :
    expBinarySearch val isFin isLe hFin hLe = none := by
  unfold expBinarySearch; simp [hf]

theorem expBinarySearch_eq_zero (val : ℕ∞) (isFin : Bool) (isLe : ℕ → Bool)
    (hFin : isFin = true ↔ val < ⊤) (hLe : ∀ k, isLe k = true ↔ val ≤ k)
    (ht : isFin = true) (h0 : isLe 0 = true) :
    expBinarySearch val isFin isLe hFin hLe = some 0 := by
  unfold expBinarySearch; simp [ht, h0]

theorem expBinarySearch_eq_binarySearchAux (val : ℕ∞) (isFin : Bool) (isLe : ℕ → Bool)
    (hFin : isFin = true ↔ val < ⊤) (hLe : ∀ k, isLe k = true ↔ val ≤ k)
    (ht : isFin = true) (h0 : isLe 0 ≠ true) (hBound : ∃ n : ℕ, isLe (2 ^ n) = true) :
    let e := Nat.find hBound
    expBinarySearch val isFin isLe hFin hLe =
      some (binarySearchAux isLe (2 ^ e) (2 ^ (e - 1)) (2 ^ e)) := by
  unfold expBinarySearch; simp [ht, h0]

/-- Correctness of `expBinarySearch`: the returned `Option ℕ` equals `val` in `ℕ∞`. -/
theorem optionToENat_expBinarySearch (val : ℕ∞) (isFin : Bool) (isLe : ℕ → Bool)
    (hFin : isFin = true ↔ val < ⊤) (hLe : ∀ k, isLe k = true ↔ val ≤ k) :
    optionToENat (expBinarySearch val isFin isLe hFin hLe) = val := by
  cases val with
  | top =>
    have hf : ¬ isFin = true := fun h ↦ absurd (hFin.mp h) (lt_irrefl _)
    simp [expBinarySearch, hf]
  | coe v =>
    have ht : isFin = true := hFin.mpr (ENat.natCast_lt_top v)
    have hspec : ∀ k, isLe k = true ↔ v ≤ k := fun k ↦ by
      rw [hLe k]
      exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
    unfold expBinarySearch
    simp only [ht, ↓reduceDIte]
    split_ifs with h0
    · have hv0 : v ≤ 0 := (hspec 0).mp h0
      have : v = 0 := by omega
      subst this
      rfl
    · simp only [optionToENat_some]
      have hvpos : 0 < v := by
        by_contra h0v
        have : v = 0 := by omega
        subst this
        exact h0 ((hspec 0).mpr le_rfl)
      set hex : ∃ n : ℕ, isLe (2 ^ n) = true :=
        ⟨v, (hspec (2 ^ v)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)⟩
      set e := Nat.find hex
      have he_spec : isLe (2 ^ e) = true := Nat.find_spec hex
      have hv_le : v ≤ 2 ^ e := (hspec _).mp he_spec
      have hlo : 2 ^ (e - 1) ≤ v := by
        cases he : e with
        | zero => omega
        | succ e' =>
          have hlt' : e' < e := he ▸ Nat.lt_succ_self e'
          have hlt : ¬ isLe (2 ^ e') = true := Nat.find_min hex hlt'
          have : ¬ v ≤ 2 ^ e' := fun hle ↦ hlt ((hspec _).mpr hle)
          simp only [Nat.add_sub_cancel]
          omega
      congr 1
      exact binarySearchAux_spec isLe v hspec (2 ^ e) (2 ^ (e - 1)) (2 ^ e)
        (Nat.sub_le _ _) hlo hv_le

/-- **Proposition `prop:disttoclose`** (`main.tex:472-476`): for any `Primcodable` family of
functions `f` and relations `R` and integer-valued metric `d`, $\overrightarrow{d}(f_i, R_i)$ (as
an `Option ℕ`) is computable iff (1) $\overrightarrow{d}(f_i, R_i) < \infty$ is decidable and (2)
$\overrightarrow{d}(f_i, R_i) \le k$ is decidable. -/
theorem computable_relDist_iff {ι A B : Type*} [Primcodable ι]
    (d : List B → List B → ℕ)
    (f : ι → List A → Option (List B))
    (R : ι → WordRel A B) :
    Computable (fun i ↦ enatToOption (relDist d (f i) (R i))) ↔
      ComputablePred (fun i ↦ relDist d (f i) (R i) < ⊤) ∧
      ComputablePred (fun p : ι × ℕ ↦ relDist d (f p.1) (R p.1) ≤ p.2) := by
  classical
  let val : ι → ℕ∞ := fun i ↦ relDist d (f i) (R i)
  change Computable (fun i ↦ enatToOption (val i)) ↔
    ComputablePred (fun i ↦ val i < ⊤) ∧ ComputablePred (fun p : ι × ℕ ↦ val p.1 ≤ p.2)
  constructor
  · intro hcomp
    refine ⟨?_, ?_⟩
    · rw [computablePred_iff_computable_decide]
      have hEq : (fun i ↦ decide (val i < ⊤)) =
          fun i ↦ Option.casesOn (enatToOption (val i)) false (fun _ ↦ true) := by
        ext i
        cases hx : val i with
        | top => rfl
        | coe n => simp only [enatToOption_natCast, ENat.natCast_lt_top, decide_true]
      rw [hEq]
      exact Computable.option_casesOn hcomp (Computable.const false) (Computable.const true)
    · rw [computablePred_iff_computable_decide]
      have hEq : (fun p : ι × ℕ ↦ decide (val p.1 ≤ p.2)) =
          fun p : ι × ℕ ↦ Option.casesOn (enatToOption (val p.1)) false
            (fun n ↦ decide (n ≤ p.2)) := by
        ext ⟨i, k⟩
        cases hx : val i with
        | top => simp only [enatToOption_top, top_le_iff, ENat.natCast_ne_top, decide_false]
        | coe n =>
          simp only [enatToOption_natCast, decide_eq_decide]
          exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
      rw [hEq]
      have h1 : Computable (fun p : ι × ℕ ↦ enatToOption (val p.1)) := hcomp.comp Computable.fst
      have hle : Computable₂ (fun (p : ι × ℕ) (n : ℕ) ↦ decide (n ≤ p.2)) := by
        have hp : PrimrecPred (fun q : (ι × ℕ) × ℕ ↦ q.2 ≤ q.1.2) :=
          Primrec.nat_le.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
        exact (computablePred_iff_computable_decide.mp hp.computablePred)
      exact Computable.option_casesOn h1 (Computable.const false) hle
  · rintro ⟨hfin, hle⟩
    rw [computablePred_iff_computable_decide] at hfin hle
    have htag : Computable (fun i : ι ↦ if decide (val i < ⊤) then 1 else 0) := by
      have : (fun i : ι ↦ if decide (val i < ⊤) then 1 else 0) =
          fun i ↦ cond (decide (val i < ⊤)) 1 0 := by
        ext i; cases decide (val i < ⊤) <;> rfl
      rw [this]
      exact Computable.cond hfin (Computable.const 1) (Computable.const 0)
    let pred : ι → ℕ →. Bool := fun i k ↦ Part.some (decide (val i ≤ k))
    have hr : Partrec (fun i : ι ↦ Nat.rfind (pred i)) :=
      Partrec.rfind hle.partrec
    have hrSome : Partrec (fun i : ι ↦ (Nat.rfind (pred i)).map Option.some) :=
      Partrec.option_some_iff.mpr hr
    have hpart : Partrec (fun i : ι ↦
        Nat.casesOn (motive := fun _ ↦ Part (Option ℕ))
          (if decide (val i < ⊤) then 1 else 0)
          (Part.some (none : Option ℕ))
          (fun _ ↦ (Nat.rfind (pred i)).map Option.some)) :=
      Partrec.nat_casesOn_right htag (Computable.const none) (hrSome.comp Computable.fst)
    refine hpart.of_eq fun i ↦ ?_
    cases hx : val i with
    | top =>
      simp [hx]
    | coe k =>
      simp only [ENat.natCast_lt_top, decide_true, ↓reduceIte]
      have hmem : k ∈ Nat.rfind (pred i) := by
        rw [Nat.mem_rfind]
        refine ⟨by simp [pred, hx], fun {m} hm ↦ ?_⟩
        have hnot : ¬ (k : ℕ∞) ≤ (m : ℕ∞) := by
          intro hle'
          have : k ≤ m := by exact_mod_cast hle'
          omega
        simp [pred, hx, hnot]
      have hdom : (Nat.rfind (pred i)).Dom := Part.dom_iff_mem.mpr ⟨k, hmem⟩
      have hget : (Nat.rfind (pred i)).get hdom = k := Part.get_eq_of_mem hmem hdom
      have hrEq : Nat.rfind (pred i) = Part.some k := Part.eq_some_iff.mpr ⟨hdom, hget⟩
      change Part.map Option.some (Nat.rfind (pred i)) = Part.some (enatToOption (val i))
      rw [hrEq, hx, enatToOption_natCast]
      rfl

end PropDistToClose

end Papers.arxiv_2605_06269
