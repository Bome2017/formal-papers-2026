module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manohar Choudhary, Triloki Nath, Ram K.
   Pandey, "A Generalized Heron-Waist Problem: Optimality Conditions and Convergence Analysis",
   arXiv:2603.00071, https://arxiv.org/abs/2603.00071. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00071.Formulation

/-!
# Generalized Heron–Waist Problem: Existence of Optimal Solutions

Formalization of Section 3.1 (`Existence of Optimal Solutions`, lines 709–853 of
`Heron_Waist_Final.tex`, `arXiv:2603.00071v1`) for the Generalized
Heron–Waist Problem (GHWP).

## Main declarations

- **Graph-coordinate accessors and walk-boundedness**: `Papers.arxiv_2603_00071.ghwpCoord`,
  `Papers.arxiv_2603_00071.ghwpCoord_def`, `Papers.arxiv_2603_00071.ghwpCoord_inl`,
  `Papers.arxiv_2603_00071.ghwpCoord_inr`, `Papers.arxiv_2603_00071.ghwpVertexSet`,
  `Papers.arxiv_2603_00071.ghwpVertexSet_def`, `Papers.arxiv_2603_00071.ghwpVertexSet_inl`,
  `Papers.arxiv_2603_00071.ghwpVertexSet_inr`,
  `Papers.arxiv_2603_00071.ghwpCoord_mem_ghwpVertexSet`,
  `Papers.arxiv_2603_00071.exists_norm_ghwpCoord_sub_le_of_adj`,
  `Papers.arxiv_2603_00071.exists_norm_ghwpCoord_sub_le_of_walk`,
  `Papers.arxiv_2603_00071.exists_norm_ghwpCoord_sub_le_of_reachable`,
  `Papers.arxiv_2603_00071.exists_norm_ghwpCoord_le_of_reachable`.
- **Existence theorems**: `Papers.arxiv_2603_00071.exists_isGHWPOptimal`,
  `Papers.arxiv_2603_00071.exists_isGHWPOptimal_of_pos_omega`,
  `Papers.arxiv_2603_00071.exists_isGHWPOptimal_of_isBounded_feasible`,
  `Papers.arxiv_2603_00071.exists_isGHWPOptimal_of_isBounded`.

## Source correspondence

- `\label{existencetheorem}` (Theorem 3.2, lines 714–833):
  `Papers.arxiv_2603_00071.exists_isGHWPOptimal`, supported by walk-boundedness along `ghwpGraph`
  (`Papers.arxiv_2603_00071.exists_norm_ghwpCoord_sub_le_of_walk`,
  `Papers.arxiv_2603_00071.exists_norm_ghwpCoord_le_of_reachable`).
- `\label{cor:uniform_positive}` (Corollary 3.3, lines 836–843):
  `Papers.arxiv_2603_00071.exists_isGHWPOptimal_of_pos_omega`.
- `\label{cor:bounded_feasible}` (Corollary 3.4, lines 845–852):
  `Papers.arxiv_2603_00071.exists_isGHWPOptimal_of_isBounded_feasible` and
  `Papers.arxiv_2603_00071.exists_isGHWPOptimal_of_isBounded`.

## Formalization notes

- In Theorem 3.2, the source assumes convexity (`Convex ℝ`) of the
  constraint sets `C_1, ..., C_m, S` and general position (`IsGeneralPosition C S`); neither
  hypothesis is used in the compactness existence proof, so both are omitted from
  `Papers.arxiv_2603_00071.exists_isGHWPOptimal`,
  `Papers.arxiv_2603_00071.exists_isGHWPOptimal_of_pos_omega`,
  `Papers.arxiv_2603_00071.exists_isGHWPOptimal_of_isBounded_feasible`, and
  `Papers.arxiv_2603_00071.exists_isGHWPOptimal_of_isBounded`.
- In the proof of Theorem 3.2 (lines 792–816), the source argues that all minimizing sequence
  components `a_i^{(\ell)}` and `x^{(\ell)}` are bounded by invoking positivity of at least one
  incident weight (`ω_j`, `ρ_j`, or `ρ_{j-1}`), without imposing Assumption 1
  (`IsNondegenerateWeights`) or excluding the all-`ω = 0` and `m = 1, ω_0 = 0` configurations.
  Without nondegeneracy, minimizing sequences may be unbounded in decoupled chain coordinates
  (`ρ_{k-1} + ρ_k + ω_k = 0`) or in the hub coordinate when `ω_i = 0` for all `i`, yet an optimal
  solution still exists by pinning those decoupled coordinates to fixed feasible base points inside
  a closed bounded sublevel set.
- In Corollary 3.4, compactness of a nonempty closed bounded
  feasible region yields an optimal solution for arbitrary real weights `ρ, ω : Fin m → ℝ`, so the
  standing nonnegativity assumptions `0 ≤ ρ` and `0 ≤ ω` are omitted in
  `Papers.arxiv_2603_00071.exists_isGHWPOptimal_of_isBounded_feasible` and
  `Papers.arxiv_2603_00071.exists_isGHWPOptimal_of_isBounded`.
-/

public section

namespace Papers.arxiv_2603_00071

/-! ### Graph-coordinate accessors and walk-boundedness -/

section WalkBoundedness

/-- Evaluate a composite point `u : GHWPPoint m E` at a vertex of `ghwpGraph ρ ω`: chain
coordinate `u.ofLp.1 i` at `Sum.inl i` and hub coordinate `u.ofLp.2` at `Sum.inr ()`. -/
@[expose] def ghwpCoord {m : ℕ} {E : Type*} (u : GHWPPoint m E) : Fin m ⊕ Unit → E
  | Sum.inl i => u.ofLp.1 i
  | Sum.inr () => u.ofLp.2

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ghwpCoord`. -/
theorem ghwpCoord_def {m : ℕ} {E : Type*} (u : GHWPPoint m E) (v : Fin m ⊕ Unit) :
    ghwpCoord u v = match v with
      | Sum.inl i => u.ofLp.1 i
      | Sum.inr () => u.ofLp.2 := rfl

/-- Evaluation of `Papers.arxiv_2603_00071.ghwpCoord` at a chain vertex `Sum.inl i`. -/
@[simp, grind =] theorem ghwpCoord_inl {m : ℕ} {E : Type*} (u : GHWPPoint m E) (i : Fin m) :
    ghwpCoord u (Sum.inl i) = u.ofLp.1 i := rfl

/-- Evaluation of `Papers.arxiv_2603_00071.ghwpCoord` at the hub vertex `Sum.inr ()`. -/
@[simp, grind =] theorem ghwpCoord_inr {m : ℕ} {E : Type*} (u : GHWPPoint m E) :
    ghwpCoord u (Sum.inr ()) = u.ofLp.2 := rfl

/-- Constraint set attached to a vertex of `ghwpGraph ρ ω`: `C i` at `Sum.inl i` and `S` at
`Sum.inr ()`. -/
@[expose] def ghwpVertexSet {m : ℕ} {E : Type*} (C : Fin m → Set E) (S : Set E) :
    Fin m ⊕ Unit → Set E
  | Sum.inl i => C i
  | Sum.inr () => S

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ghwpVertexSet`. -/
theorem ghwpVertexSet_def {m : ℕ} {E : Type*} (C : Fin m → Set E) (S : Set E)
    (v : Fin m ⊕ Unit) :
    ghwpVertexSet C S v = match v with
      | Sum.inl i => C i
      | Sum.inr () => S := rfl

/-- Evaluation of `Papers.arxiv_2603_00071.ghwpVertexSet` at a chain vertex `Sum.inl i`. -/
@[simp, grind =] theorem ghwpVertexSet_inl {m : ℕ} {E : Type*} (C : Fin m → Set E) (S : Set E)
    (i : Fin m) : ghwpVertexSet C S (Sum.inl i) = C i := rfl

/-- Evaluation of `Papers.arxiv_2603_00071.ghwpVertexSet` at the hub vertex `Sum.inr ()`. -/
@[simp, grind =] theorem ghwpVertexSet_inr {m : ℕ} {E : Type*} (C : Fin m → Set E) (S : Set E) :
    ghwpVertexSet C S (Sum.inr ()) = S := rfl

/-- For any feasible point `u ∈ ghwpFeasible C S`, the coordinate `ghwpCoord u v` lies in the
vertex constraint set `ghwpVertexSet C S v`. -/
theorem ghwpCoord_mem_ghwpVertexSet {m : ℕ} {E : Type*} {C : Fin m → Set E} {S : Set E}
    {u : GHWPPoint m E} (hu : u ∈ ghwpFeasible C S) (v : Fin m ⊕ Unit) :
    ghwpCoord u v ∈ ghwpVertexSet C S v := by
  rw [mem_ghwpFeasible_iff] at hu
  rcases v with i | ⟨⟨⟩⟩
  · exact hu.1 i
  · exact hu.2

/-- Along a single edge `(ghwpGraph ρ ω).Adj x y`, a sublevel bound `ghwpObj ρ ω u ≤ M` under
nonnegative weights gives a uniform bound on `‖ghwpCoord u x - ghwpCoord u y‖`. -/
theorem exists_norm_ghwpCoord_sub_le_of_adj {m : ℕ} [NeZero m] {E : Type*}
    [SeminormedAddCommGroup E] {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i)
    {x y : Fin m ⊕ Unit} (hadj : (ghwpGraph ρ ω).Adj x y) (M : ℝ) :
    ∃ B : ℝ, ∀ u : GHWPPoint m E, ghwpObj ρ ω u ≤ M → ‖ghwpCoord u x - ghwpCoord u y‖ ≤ B := by
  rcases x with i | ⟨⟨⟩⟩ <;> rcases y with j | ⟨⟨⟩⟩
  · rw [ghwpGraph_adj_inl_inl] at hadj
    rcases hadj.2 with ⟨rfl, hρi⟩ | ⟨rfl, hρj⟩
    · refine ⟨M / ρ i, fun u hu ↦ ?_⟩
      simp only [ghwpCoord_inl]
      have h1 := edgeLength_le_ghwpObj_div hρ hω hρi u
      rw [edgeLength_def] at h1
      exact h1.trans (div_le_div_of_nonneg_right hu hρi.le)
    · refine ⟨M / ρ j, fun u hu ↦ ?_⟩
      simp only [ghwpCoord_inl]
      rw [norm_sub_rev]
      have h1 := edgeLength_le_ghwpObj_div hρ hω hρj u
      rw [edgeLength_def] at h1
      exact h1.trans (div_le_div_of_nonneg_right hu hρj.le)
  · rw [ghwpGraph_adj_inl_inr] at hadj
    refine ⟨M / ω i, fun u hu ↦ ?_⟩
    simp only [ghwpCoord_inl, ghwpCoord_inr]
    exact (norm_chain_sub_hub_le_ghwpObj_div hρ hω hadj u).trans
      (div_le_div_of_nonneg_right hu hadj.le)
  · rw [ghwpGraph_adj_inr_inl] at hadj
    refine ⟨M / ω j, fun u hu ↦ ?_⟩
    simp only [ghwpCoord_inr, ghwpCoord_inl]
    rw [norm_sub_rev]
    exact (norm_chain_sub_hub_le_ghwpObj_div hρ hω hadj u).trans
      (div_le_div_of_nonneg_right hu hadj.le)
  · rw [ghwpGraph_adj_inr_inr] at hadj
    exact False.elim hadj

/-- Along any fixed walk `w : (ghwpGraph ρ ω).Walk x y`, a sublevel bound `ghwpObj ρ ω u ≤ M`
under nonnegative weights yields a uniform bound `‖ghwpCoord u x - ghwpCoord u y‖ ≤ B`. -/
theorem exists_norm_ghwpCoord_sub_le_of_walk {m : ℕ} [NeZero m] {E : Type*}
    [SeminormedAddCommGroup E] {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i)
    {x y : Fin m ⊕ Unit} (w : (ghwpGraph ρ ω).Walk x y) (M : ℝ) :
    ∃ B : ℝ, ∀ u : GHWPPoint m E, ghwpObj ρ ω u ≤ M → ‖ghwpCoord u x - ghwpCoord u y‖ ≤ B := by
  induction w with
  | nil => exact ⟨0, fun u _ ↦ by simp⟩
  | @cons a b c hadj p ih =>
    obtain ⟨B₁, hB₁⟩ := exists_norm_ghwpCoord_sub_le_of_adj (E := E) hρ hω hadj M
    obtain ⟨B₂, hB₂⟩ := ih
    refine ⟨B₁ + B₂, fun u hu ↦ ?_⟩
    exact (norm_sub_le_norm_sub_add_norm_sub _ (ghwpCoord u b) _).trans
      (add_le_add (hB₁ u hu) (hB₂ u hu))

/-- Whenever `x` and `y` are reachable in `ghwpGraph ρ ω`, `‖ghwpCoord u x - ghwpCoord u y‖` is
uniformly bounded on any sublevel set `{u | ghwpObj ρ ω u ≤ M}` under nonnegative weights. -/
theorem exists_norm_ghwpCoord_sub_le_of_reachable {m : ℕ} [NeZero m] {E : Type*}
    [SeminormedAddCommGroup E] {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i)
    {x y : Fin m ⊕ Unit} (hreach : (ghwpGraph ρ ω).Reachable x y) (M : ℝ) :
    ∃ B : ℝ, ∀ u : GHWPPoint m E, ghwpObj ρ ω u ≤ M → ‖ghwpCoord u x - ghwpCoord u y‖ ≤ B := by
  obtain ⟨w⟩ := hreach
  exact exists_norm_ghwpCoord_sub_le_of_walk hρ hω w M

/-- If `x` is reachable from `y` in `ghwpGraph ρ ω` and the constraint set `ghwpVertexSet C S y`
at `y` is bounded, then `‖ghwpCoord u x‖` is uniformly bounded over all feasible points
`u ∈ ghwpFeasible C S` satisfying `ghwpObj ρ ω u ≤ M`. -/
theorem exists_norm_ghwpCoord_le_of_reachable {m : ℕ} [NeZero m] {E : Type*}
    [SeminormedAddCommGroup E] {C : Fin m → Set E} {S : Set E} {ρ ω : Fin m → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i) {x y : Fin m ⊕ Unit}
    (hreach : (ghwpGraph ρ ω).Reachable x y)
    (hbdd : Bornology.IsBounded (ghwpVertexSet C S y)) (M : ℝ) :
    ∃ R : ℝ, ∀ u ∈ ghwpFeasible C S, ghwpObj ρ ω u ≤ M → ‖ghwpCoord u x‖ ≤ R := by
  obtain ⟨B, hB⟩ := exists_norm_ghwpCoord_sub_le_of_reachable (E := E) hρ hω hreach M
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
  refine ⟨B + R₀, fun u hu hobj ↦ ?_⟩
  have hmem := ghwpCoord_mem_ghwpVertexSet hu y
  have h1 : ‖ghwpCoord u x‖ ≤ ‖ghwpCoord u x - ghwpCoord u y‖ + ‖ghwpCoord u y‖ := by
    simpa [sub_add_cancel] using norm_add_le (ghwpCoord u x - ghwpCoord u y) (ghwpCoord u y)
  exact h1.trans (add_le_add (hB u hobj) (hR₀ _ hmem))

end WalkBoundedness

/-! ### Existence theorems -/

section ExistenceTheorems

private lemma exists_pos_omega_of_reachable_hub {m : ℕ} [NeZero m] {ρ ω : Fin m → ℝ}
    {x : Fin m ⊕ Unit} (hne : x ≠ Sum.inr ())
    (hreach : (ghwpGraph ρ ω).Reachable x (Sum.inr ())) :
    ∃ k : Fin m, 0 < ω k := by
  obtain ⟨w⟩ := hreach
  suffices h : ∀ (u v : Fin m ⊕ Unit), (ghwpGraph ρ ω).Walk u v → u ≠ Sum.inr () →
      v = Sum.inr () → ∃ k : Fin m, 0 < ω k from
    h x (Sum.inr ()) w hne rfl
  intro u v p
  induction p with
  | nil => intro hne heq; exact absurd heq hne
  | @cons u z v hadj p ih =>
    intro hne hv
    subst hv
    rcases z with k | ⟨⟨⟩⟩
    · exact ih Sum.inl_ne_inr rfl
    · rcases u with k | ⟨⟨⟩⟩
      · rw [ghwpGraph_adj_inl_inr] at hadj
        exact ⟨k, hadj⟩
      · exact absurd rfl hne

private lemma isHubConnectedComponent_of_exists_pos_omega {m : ℕ} [NeZero m]
    {ρ ω : Fin m → ℝ} (hpos : ∃ k : Fin m, 0 < ω k) :
    IsHubConnectedComponent ρ ω
      {k : Fin m | (ghwpGraph ρ ω).Reachable (Sum.inl k) (Sum.inr ())} := by
  rw [isHubConnectedComponent_iff]
  let K : Set (Fin m) := {k : Fin m | (ghwpGraph ρ ω).Reachable (Sum.inl k) (Sum.inr ())}
  obtain ⟨k₀, hωk₀⟩ := hpos
  have hk₀ : k₀ ∈ K := SimpleGraph.Adj.reachable (by rw [ghwpGraph_adj_inl_inr]; exact hωk₀)
  refine ⟨⟨k₀, hk₀, hωk₀⟩, fun k hk ↦ ?_, fun u hu v huv ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨w⟩ := hk
    suffices h : ∀ (x y : Fin m ⊕ Unit), (ghwpGraph ρ ω).Walk x y →
        ∀ a : Fin m, x = Sum.inl a → y = Sum.inr () →
        ∃ j ∈ K, 0 < ω j ∧ Relation.ReflTransGen
          (fun u v ↦ u ∈ K ∧ v ∈ K ∧ ((v = u + 1 ∧ 0 < ρ u) ∨ (u = v + 1 ∧ 0 < ρ v))) a j from
      h (Sum.inl k) (Sum.inr ()) w k rfl rfl
    intro x y p
    induction p with
    | nil => intro a ha hy; rw [ha] at hy; exact absurd hy Sum.inl_ne_inr
    | @cons x z y hadj p ih =>
      intro a ha hy
      subst ha hy
      have haK : a ∈ K := ⟨SimpleGraph.Walk.cons hadj p⟩
      rcases z with a' | ⟨⟨⟩⟩
      · rw [ghwpGraph_adj_inl_inl] at hadj
        have ha'K : a' ∈ K := ⟨p⟩
        obtain ⟨j, hjK, hωj, hrt⟩ := ih a' rfl rfl
        exact ⟨j, hjK, hωj, Relation.ReflTransGen.head ⟨haK, ha'K, hadj.2⟩ hrt⟩
      · rw [ghwpGraph_adj_inl_inr] at hadj
        exact ⟨a, haK, hadj, Relation.ReflTransGen.refl⟩
  · by_cases hvu : v = u
    · subst hvu; exact hu
    · have hadj : (ghwpGraph ρ ω).Adj (Sum.inl v) (Sum.inl u) := by
        rw [ghwpGraph_adj_inl_inl]
        exact ⟨hvu, huv.symm⟩
      exact hadj.reachable.trans hu
  · exact SimpleGraph.Adj.reachable (by rw [ghwpGraph_adj_inl_inr]; exact hv)

private lemma isChainConnectedComponent_of_not_reachable_hub {m : ℕ} [NeZero m]
    {ρ ω : Fin m → ℝ} (hω : ∀ i, 0 ≤ ω i) {i j : Fin m} (hjne : j ≠ i)
    (hnohub : ¬ (ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inr ()))
    (hij : (ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inl j)) :
    IsChainConnectedComponent ρ ω
      {k : Fin m | (ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inl k)} := by
  rw [isChainConnectedComponent_iff]
  let K : Set (Fin m) := {k : Fin m | (ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inl k)}
  refine ⟨⟨i, SimpleGraph.Reachable.rfl, j, hij, hjne.symm⟩, fun k hk ↦ ?_,
    fun u hu v hv ↦ ?_, fun u hu v huv ↦ ?_⟩
  · have hno : ¬ (ghwpGraph ρ ω).Adj (Sum.inl k) (Sum.inr ()) :=
      fun hadj ↦ hnohub (hk.trans hadj.reachable)
    rw [ghwpGraph_adj_inl_inr, not_lt] at hno
    exact le_antisymm hno (hω k)
  · obtain ⟨w⟩ := hu.symm.trans hv
    suffices h : ∀ (x y : Fin m ⊕ Unit), (ghwpGraph ρ ω).Walk x y →
        ∀ a b : Fin m, x = Sum.inl a → y = Sum.inl b → a ∈ K →
        Relation.ReflTransGen
          (fun p q ↦ p ∈ K ∧ q ∈ K ∧ ((q = p + 1 ∧ 0 < ρ p) ∨ (p = q + 1 ∧ 0 < ρ q))) a b from
      h (Sum.inl u) (Sum.inl v) w u v rfl rfl hu
    intro x y p
    induction p with
    | nil =>
      intro a b ha hb _
      have hab : a = b := Sum.inl.inj (ha.symm.trans hb)
      subst hab
      exact Relation.ReflTransGen.refl
    | @cons x z y hadj p ih =>
      intro a b ha hb haK
      subst ha
      rcases z with a' | ⟨⟨⟩⟩
      · rw [ghwpGraph_adj_inl_inl] at hadj
        have ha'K : a' ∈ K := haK.trans (SimpleGraph.Adj.reachable (by
          rw [ghwpGraph_adj_inl_inl]; exact hadj))
        exact Relation.ReflTransGen.head ⟨haK, ha'K, hadj.2⟩ (ih a' b rfl hb ha'K)
      · exact absurd (haK.trans hadj.reachable) hnohub
  · by_cases hvu : v = u
    · subst hvu; exact hu
    · have hadj : (ghwpGraph ρ ω).Adj (Sum.inl u) (Sum.inl v) := by
        rw [ghwpGraph_adj_inl_inl]
        exact ⟨Ne.symm hvu, huv⟩
      exact hu.trans hadj.reachable

private lemma ghwpObj_ghwpMk_eq_of_active {m : ℕ} [NeZero m] {E : Type*}
    [SeminormedAddCommGroup E] {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i)
    (u : GHWPPoint m E) (a : Fin m → E) (y : E)
    (ha : ∀ i : Fin m,
      ((ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inr ()) ∨
        ∃ j : Fin m, j ≠ i ∧ (ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inl j)) →
      a i = u.ofLp.1 i)
    (hy : (∃ i : Fin m, 0 < ω i) → y = u.ofLp.2) :
    ghwpObj ρ ω (ghwpMk a y) = ghwpObj ρ ω u := by
  simp only [ghwpObj_apply, ghwpMk_fst_apply, ghwpMk_snd]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases heq : i = i + 1
    · have h1 : a i - a (i + 1) = 0 := by rw [← heq, sub_self]
      have h2 : u.ofLp.1 i - u.ofLp.1 (i + 1) = 0 := by rw [← heq, sub_self]
      rw [h1, h2, norm_zero, mul_zero]
    · by_cases hi : (ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inr ()) ∨
          ∃ j : Fin m, j ≠ i ∧ (ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inl j)
      · by_cases hi1 : (ghwpGraph ρ ω).Reachable (Sum.inl (i + 1)) (Sum.inr ()) ∨
            ∃ j : Fin m, j ≠ i + 1 ∧ (ghwpGraph ρ ω).Reachable (Sum.inl (i + 1)) (Sum.inl j)
        · rw [ha i hi, ha (i + 1) hi1]
        · have hρi : ρ i = 0 := by
            refine le_antisymm (not_lt.mp fun hpos ↦ hi1 ?_) (hρ i)
            exact Or.inr ⟨i, heq, SimpleGraph.Adj.reachable
              (by rw [ghwpGraph_adj_inl_inl]; exact ⟨Ne.symm heq, Or.inr ⟨rfl, hpos⟩⟩)⟩
          simp [hρi]
      · have hρi : ρ i = 0 := by
          refine le_antisymm (not_lt.mp fun hpos ↦ hi ?_) (hρ i)
          exact Or.inr ⟨i + 1, Ne.symm heq, SimpleGraph.Adj.reachable
            (by rw [ghwpGraph_adj_inl_inl]; exact ⟨heq, Or.inl ⟨rfl, hpos⟩⟩)⟩
        simp [hρi]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hhub : ∃ j : Fin m, 0 < ω j
    · by_cases hi : (ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inr ()) ∨
          ∃ j : Fin m, j ≠ i ∧ (ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inl j)
      · rw [ha i hi, hy hhub]
      · have hωi : ω i = 0 := by
          refine le_antisymm (not_lt.mp fun hpos ↦ hi ?_) (hω i)
          exact Or.inl (SimpleGraph.Adj.reachable (by rw [ghwpGraph_adj_inl_inr]; exact hpos))
        simp [hωi]
    · have hωi : ω i = 0 := le_antisymm (not_lt.mp fun hpos ↦ hhub ⟨i, hpos⟩) (hω i)
      simp [hωi]

private lemma isClosed_pinnedSublevel {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    {C : Fin m → Set E} {S : Set E} {ρ ω : Fin m → ℝ}
    (hclosedC : ∀ i, IsClosed (C i)) (hclosedS : IsClosed S)
    (M : ℝ) (active : Fin m → Prop) (hasHub : Prop) (c : Fin m → E) (x₀ : E) :
    IsClosed
      {u : GHWPPoint m E | u ∈ ghwpFeasible C S ∧ ghwpObj ρ ω u ≤ M ∧
        (∀ i : Fin m, ¬ active i → u.ofLp.1 i = c i) ∧
        (¬ hasHub → u.ofLp.2 = x₀)} := by
  classical
  have hfst : Continuous (fun u : GHWPPoint m E ↦ u.ofLp.1) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (GHWPChain m E) E)
  have hsnd : Continuous (fun u : GHWPPoint m E ↦ u.ofLp.2) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (GHWPChain m E) E)
  have hcoord : ∀ i : Fin m, Continuous (fun u : GHWPPoint m E ↦ u.ofLp.1 i) := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin m ↦ E) i).comp hfst
  have heq : {u : GHWPPoint m E | u ∈ ghwpFeasible C S ∧ ghwpObj ρ ω u ≤ M ∧
        (∀ i : Fin m, ¬ active i → u.ofLp.1 i = c i) ∧
        (¬ hasHub → u.ofLp.2 = x₀)} =
      ghwpFeasible C S ∩ {u | ghwpObj ρ ω u ≤ M} ∩
        (⋂ i : Fin m, {u : GHWPPoint m E | ¬ active i → u.ofLp.1 i = c i}) ∩
        {u : GHWPPoint m E | ¬ hasHub → u.ofLp.2 = x₀} := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  refine (((isClosed_ghwpFeasible hclosedC hclosedS).inter
    (isClosed_le (continuous_ghwpObj ρ ω) continuous_const)).inter
    (isClosed_iInter fun i ↦ ?_)).inter ?_
  · by_cases hi : active i
    · have huniv : {u : GHWPPoint m E | ¬ active i → u.ofLp.1 i = c i} = Set.univ := by
        ext u; simp [hi]
      rw [huniv]
      exact isClosed_univ
    · have hpre : {u : GHWPPoint m E | ¬ active i → u.ofLp.1 i = c i} =
          (fun u : GHWPPoint m E ↦ u.ofLp.1 i) ⁻¹' {c i} := by
        ext u; simp [hi]
      rw [hpre]
      exact isClosed_singleton.preimage (hcoord i)
  · by_cases hh : hasHub
    · have huniv : {u : GHWPPoint m E | ¬ hasHub → u.ofLp.2 = x₀} = Set.univ := by
        ext u; simp [hh]
      rw [huniv]
      exact isClosed_univ
    · have hpre : {u : GHWPPoint m E | ¬ hasHub → u.ofLp.2 = x₀} =
          (fun u : GHWPPoint m E ↦ u.ofLp.2) ⁻¹' {x₀} := by
        ext u; simp [hh]
      rw [hpre]
      exact isClosed_singleton.preimage hsnd

/-- **Existence of Optimal Solutions**: Under closedness and nonemptiness of the constraint sets
`C₁, ..., Cₘ, S` in a finite-dimensional normed real vector space and nonnegative weights `ρ, ω`,
the GHWP admits at least one optimal solution provided that every hub-connected component bounds
`S` or at least one member `C j` and every chain-connected component without hub bounds at least
one member `C j`. -/
theorem exists_isGHWPOptimal {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {C : Fin m → Set E} {S : Set E}
    {ρ ω : Fin m → ℝ} (hneC : ∀ i, (C i).Nonempty) (hneS : S.Nonempty)
    (hclosedC : ∀ i, IsClosed (C i)) (hclosedS : IsClosed S)
    (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i)
    (ha : ∀ K : Set (Fin m), IsHubConnectedComponent ρ ω K →
      Bornology.IsBounded S ∨ ∃ j ∈ K, Bornology.IsBounded (C j))
    (hb : ∀ K : Set (Fin m), IsChainConnectedComponent ρ ω K →
      ∃ j ∈ K, Bornology.IsBounded (C j)) :
    ∃ u : GHWPPoint m E, IsGHWPOptimal ρ ω C S u := by
  classical
  choose c hc using hneC
  obtain ⟨x₀, hx₀⟩ := hneS
  let u₀ : GHWPPoint m E := ghwpMk c x₀
  have hu₀_feas : u₀ ∈ ghwpFeasible C S := by
    rw [mem_ghwpFeasible_iff]
    exact ⟨fun i ↦ by simp only [u₀, ghwpMk_fst_apply]; exact hc i,
      by simp only [u₀, ghwpMk_snd]; exact hx₀⟩
  let M : ℝ := ghwpObj ρ ω u₀
  let active : Fin m → Prop := fun i ↦
    (ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inr ()) ∨
      ∃ j : Fin m, j ≠ i ∧ (ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inl j)
  let hasHub : Prop := ∃ i : Fin m, 0 < ω i
  let Ω₀ : Set (GHWPPoint m E) :=
    {u | u ∈ ghwpFeasible C S ∧ ghwpObj ρ ω u ≤ M ∧
      (∀ i : Fin m, ¬ active i → u.ofLp.1 i = c i) ∧
      (¬ hasHub → u.ofLp.2 = x₀)}
  have hu₀_mem : u₀ ∈ Ω₀ :=
    ⟨hu₀_feas, le_rfl, fun i _ ↦ ghwpMk_fst_apply c x₀ i, fun _ ↦ ghwpMk_snd c x₀⟩
  have hclosed_Ω₀ : IsClosed Ω₀ :=
    isClosed_pinnedSublevel hclosedC hclosedS M active hasHub c x₀
  have hchain_bdd : ∀ i : Fin m, ∃ R : ℝ, ∀ u ∈ Ω₀, ‖u.ofLp.1 i‖ ≤ R := by
    intro i
    by_cases hhub : (ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inr ())
    · have hpos : ∃ k : Fin m, 0 < ω k :=
        exists_pos_omega_of_reachable_hub Sum.inl_ne_inr hhub
      let K : Set (Fin m) := {k : Fin m | (ghwpGraph ρ ω).Reachable (Sum.inl k) (Sum.inr ())}
      have hK : IsHubConnectedComponent ρ ω K :=
        isHubConnectedComponent_of_exists_pos_omega hpos
      rcases ha K hK with hS_bdd | ⟨j, hjK, hCj_bdd⟩
      · obtain ⟨R, hR⟩ := exists_norm_ghwpCoord_le_of_reachable (E := E) (C := C) (S := S)
          hρ hω hhub (by rwa [ghwpVertexSet_inr]) M
        exact ⟨R, fun u hu ↦ by simpa only [ghwpCoord_inl] using hR u hu.1 hu.2.1⟩
      · have hij : (ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inl j) :=
          hhub.trans hjK.symm
        obtain ⟨R, hR⟩ := exists_norm_ghwpCoord_le_of_reachable (E := E) (C := C) (S := S)
          hρ hω hij (by rwa [ghwpVertexSet_inl]) M
        exact ⟨R, fun u hu ↦ by simpa only [ghwpCoord_inl] using hR u hu.1 hu.2.1⟩
    · by_cases hch : ∃ j : Fin m, j ≠ i ∧ (ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inl j)
      · obtain ⟨j, hjne, hij⟩ := hch
        let K : Set (Fin m) := {k : Fin m | (ghwpGraph ρ ω).Reachable (Sum.inl i) (Sum.inl k)}
        have hK : IsChainConnectedComponent ρ ω K :=
          isChainConnectedComponent_of_not_reachable_hub hω hjne hhub hij
        obtain ⟨j', hj'K, hCj'_bdd⟩ := hb K hK
        obtain ⟨R, hR⟩ := exists_norm_ghwpCoord_le_of_reachable (E := E) (C := C) (S := S)
          hρ hω hj'K (by rwa [ghwpVertexSet_inl]) M
        exact ⟨R, fun u hu ↦ by simpa only [ghwpCoord_inl] using hR u hu.1 hu.2.1⟩
      · have hnot : ¬ active i := fun h ↦ h.elim hhub hch
        exact ⟨‖c i‖, fun u hu ↦ by rw [hu.2.2.1 i hnot]⟩
  have hhub_bdd : ∃ R : ℝ, ∀ u ∈ Ω₀, ‖u.ofLp.2‖ ≤ R := by
    by_cases hh : hasHub
    · let K : Set (Fin m) := {k : Fin m | (ghwpGraph ρ ω).Reachable (Sum.inl k) (Sum.inr ())}
      have hK : IsHubConnectedComponent ρ ω K :=
        isHubConnectedComponent_of_exists_pos_omega hh
      rcases ha K hK with hS_bdd | ⟨j, hjK, hCj_bdd⟩
      · obtain ⟨R, hR⟩ := exists_norm_ghwpCoord_le_of_reachable (E := E) (C := C) (S := S)
          hρ hω (SimpleGraph.Reachable.rfl : (ghwpGraph ρ ω).Reachable (Sum.inr ()) (Sum.inr ()))
          (by rwa [ghwpVertexSet_inr]) M
        exact ⟨R, fun u hu ↦ by simpa only [ghwpCoord_inr] using hR u hu.1 hu.2.1⟩
      · obtain ⟨R, hR⟩ := exists_norm_ghwpCoord_le_of_reachable (E := E) (C := C) (S := S)
          hρ hω hjK.symm (by rwa [ghwpVertexSet_inl]) M
        exact ⟨R, fun u hu ↦ by simpa only [ghwpCoord_inr] using hR u hu.1 hu.2.1⟩
    · exact ⟨‖x₀‖, fun u hu ↦ by rw [hu.2.2.2 hh]⟩
  have hbdd_Ω₀ : Bornology.IsBounded Ω₀ := by
    choose RC hRC using hchain_bdd
    obtain ⟨RS, hRS⟩ := hhub_bdd
    refine isBounded_iff_forall_norm_le.mpr
      ⟨√((∑ i : Fin m, (max (RC i) 0) ^ 2) + (max RS 0) ^ 2), fun u hu ↦ ?_⟩
    have hsq : ‖u‖ ^ 2 ≤ (∑ i : Fin m, (max (RC i) 0) ^ 2) + (max RS 0) ^ 2 := by
      rw [norm_sq_ghwpPoint]
      refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) ?_
      · have hi : ‖u.ofLp.1 i‖ ≤ max (RC i) 0 := (hRC i u hu).trans (le_max_left _ _)
        exact sq_le_sq' (by linarith [norm_nonneg (u.ofLp.1 i)]) hi
      · have hs : ‖u.ofLp.2‖ ≤ max RS 0 := (hRS u hu).trans (le_max_left _ _)
        exact sq_le_sq' (by linarith [norm_nonneg u.ofLp.2]) hs
    exact Real.le_sqrt_of_sq_le hsq
  have hcompact_Ω₀ : IsCompact Ω₀ :=
    Metric.isCompact_of_isClosed_isBounded hclosed_Ω₀ hbdd_Ω₀
  obtain ⟨u_star, hu_star_mem, hu_star_min⟩ :=
    hcompact_Ω₀.exists_isMinOn ⟨u₀, hu₀_mem⟩ (continuous_ghwpObj ρ ω).continuousOn
  refine ⟨u_star, ?_⟩
  rw [isGHWPOptimal_iff]
  refine ⟨hu_star_mem.1, fun v hv ↦ ?_⟩
  rcases lt_or_ge M (ghwpObj ρ ω v) with hgt | hle
  · exact (hu_star_min hu₀_mem).trans hgt.le
  · let v' : GHWPPoint m E :=
      ghwpMk (fun i ↦ if active i then v.ofLp.1 i else c i)
        (if hasHub then v.ofLp.2 else x₀)
    have hv'_feas : v' ∈ ghwpFeasible C S := by
      rw [mem_ghwpFeasible_iff] at hv ⊢
      refine ⟨fun i ↦ ?_, ?_⟩
      · dsimp only [v']
        rw [ghwpMk_fst_apply]
        split_ifs
        · exact hv.1 i
        · exact hc i
      · dsimp only [v']
        rw [ghwpMk_snd]
        split_ifs
        · exact hv.2
        · exact hx₀
    have hv'_obj : ghwpObj ρ ω v' = ghwpObj ρ ω v :=
      ghwpObj_ghwpMk_eq_of_active hρ hω v _ _
        (fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h)
        (fun hh ↦ ite_eq_left_iff.mpr fun h ↦ absurd hh h)
    have hv'_mem : v' ∈ Ω₀ := by
      refine ⟨hv'_feas, hv'_obj.symm ▸ hle, fun i hni ↦ ?_, fun hnh ↦ ?_⟩
      · dsimp only [v']
        rw [ghwpMk_fst_apply, ite_eq_right_iff.mpr (absurd · hni)]
      · dsimp only [v']
        rw [ghwpMk_snd, ite_eq_right_iff.mpr (absurd · hnh)]
    exact (hu_star_min hv'_mem).trans_eq hv'_obj

/-- **Uniform Positive Radial Weights**: If `ω i > 0` for all `i : Fin m` and either `S` or at
least one `C i` is bounded (together with closedness and nonemptiness in a finite-dimensional
normed real vector space and `0 ≤ ρ`), then the GHWP admits an optimal solution. -/
theorem exists_isGHWPOptimal_of_pos_omega {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {C : Fin m → Set E} {S : Set E}
    {ρ ω : Fin m → ℝ} (hneC : ∀ i, (C i).Nonempty) (hneS : S.Nonempty)
    (hclosedC : ∀ i, IsClosed (C i)) (hclosedS : IsClosed S)
    (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 < ω i)
    (hbdd : Bornology.IsBounded S ∨ ∃ i : Fin m, Bornology.IsBounded (C i)) :
    ∃ u : GHWPPoint m E, IsGHWPOptimal ρ ω C S u := by
  refine exists_isGHWPOptimal hneC hneS hclosedC hclosedS hρ (fun i ↦ (hω i).le) ?_ ?_
  · intro K hK
    rw [isHubConnectedComponent_iff] at hK
    rcases hbdd with hS | ⟨i, hi⟩
    · exact Or.inl hS
    · exact Or.inr ⟨i, hK.2.2.2 i (hω i), hi⟩
  · intro K hK
    rw [isChainConnectedComponent_iff] at hK
    obtain ⟨k, hkK, _⟩ := hK.1
    exact absurd (hK.2.1 k hkK) (hω k).ne'

/-- **Bounded Feasible Region (Feasible-Set Form)**: If `ghwpFeasible C S` is nonempty, closed, and
bounded in a finite-dimensional normed real vector space, then the GHWP admits an optimal solution
for arbitrary real weights `ρ, ω`. -/
theorem exists_isGHWPOptimal_of_isBounded_feasible {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Fin m → Set E} {S : Set E} (hne : (ghwpFeasible C S).Nonempty)
    (hclosed : IsClosed (ghwpFeasible C S)) (hbdd : Bornology.IsBounded (ghwpFeasible C S))
    (ρ ω : Fin m → ℝ) :
    ∃ u : GHWPPoint m E, IsGHWPOptimal ρ ω C S u := by
  have hcompact : IsCompact (ghwpFeasible C S) :=
    Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  obtain ⟨u, hu_mem, hu_min⟩ :=
    hcompact.exists_isMinOn hne (continuous_ghwpObj ρ ω).continuousOn
  exact ⟨u, (isGHWPOptimal_iff).mpr ⟨hu_mem, fun v hv ↦ hu_min hv⟩⟩

/-- **Bounded Feasible Region (Constraint-Wise Form)**: If each `C i` and `S` are nonempty, closed,
and bounded in a finite-dimensional normed real vector space, then the GHWP admits an optimal
solution for arbitrary real weights `ρ, ω`. -/
theorem exists_isGHWPOptimal_of_isBounded {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {C : Fin m → Set E} {S : Set E}
    (hneC : ∀ i, (C i).Nonempty) (hneS : S.Nonempty)
    (hclosedC : ∀ i, IsClosed (C i)) (hclosedS : IsClosed S)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (hS_bdd : Bornology.IsBounded S)
    (ρ ω : Fin m → ℝ) :
    ∃ u : GHWPPoint m E, IsGHWPOptimal ρ ω C S u :=
  exists_isGHWPOptimal_of_isBounded_feasible
    ((nonempty_ghwpFeasible_iff C S).mpr ⟨hneC, hneS⟩)
    (isClosed_ghwpFeasible hclosedC hclosedS)
    (isBounded_ghwpFeasible hC_bdd hS_bdd)
    ρ ω

end ExistenceTheorems

end Papers.arxiv_2603_00071
