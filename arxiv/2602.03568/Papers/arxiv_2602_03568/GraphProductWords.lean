module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhabrata Das, Partha Sarathi Ghosh,
   "Stability of Haagerup property under graph product", arXiv:2602.03568,
   https://arxiv.org/abs/2602.03568, DOI: https://doi.org/10.1007/s00013-023-01904-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.AsymptoticRigidity.WallspaceHaagerup
public import PaperLib.GroupTheory.Geometric.GraphProduct.Parabolic

/-!
# Star-Coset Coordinates, Reduced Length, and Reckwerdt's Wallspace on Graph Products

For a simple graph `Γ : SimpleGraph V` and a family of vertex groups `G : V → Type*`, this module
develops the raw-word reduction calculus, the real-valued reduced syllable length `reducedLength`
and left-invariant reduced metric `reducedDist`, the disjoint union `StarCoset Γ G` of left coset
spaces `(Γ.GraphProduct G) ⧸ starSubgroup Γ G v` over closed-star parabolic subgroups, the
shuffle-invariant local syllable coordinate `cosetSyllable`, and Reckwerdt's genuine-partition
wallspace `reckwerdtWallspace` whose wall separation count equals twice the reduced distance.

## Main declarations

- **Star subgroups**:
  `Papers.arxiv_2602_03568.starSubgroup`,
  `Papers.arxiv_2602_03568.mem_starSubgroup_iff_support_subset`,
  `Papers.arxiv_2602_03568.of_mem_starSubgroup_self`,
  `Papers.arxiv_2602_03568.of_mem_starSubgroup_of_adj`.
- **Raw vertex words and reduction steps**:
  `Papers.arxiv_2602_03568.RawWord`, `Papers.arxiv_2602_03568.evalRawWord`,
  `Papers.arxiv_2602_03568.RawShuffleStep`, `Papers.arxiv_2602_03568.RawDropOneStep`,
  `Papers.arxiv_2602_03568.RawMergeStep`, `Papers.arxiv_2602_03568.RawWordStep`,
  `Papers.arxiv_2602_03568.IsMinimalRawWord`, `Papers.arxiv_2602_03568.isMinimalRawWord_iff`.
- **Reduced length, reduced distance, and closed-star separation**:
  `Papers.arxiv_2602_03568.syllableLength_inv`,
  `Papers.arxiv_2602_03568.syllableLength_mul_le`,
  `Papers.arxiv_2602_03568.reducedLength`, `Papers.arxiv_2602_03568.reducedDist`,
  `Papers.arxiv_2602_03568.exists_notMem_closedStar_between_of_isReducedWord`.
- **Star-coset space and local syllable coordinates**:
  `Papers.arxiv_2602_03568.StarCoset`, `Papers.arxiv_2602_03568.instMulActionStarCoset`,
  `Papers.arxiv_2602_03568.baseStarCoset`, `Papers.arxiv_2602_03568.wordStarCoset`,
  `Papers.arxiv_2602_03568.wordStarCoset_injective_of_isReducedWord`,
  `Papers.arxiv_2602_03568.cosetSyllable`,
  `Papers.arxiv_2602_03568.cosetSyllable_evalWord_wordStarCoset_of_isReducedWord`,
  `Papers.arxiv_2602_03568.cosetSyllable_evalWord_eq_one_of_notMem_range`,
  `Papers.arxiv_2602_03568.finite_support_cosetSyllable`,
  `Papers.arxiv_2602_03568.ncard_support_cosetSyllable`,
  `Papers.arxiv_2602_03568.cosetSyllable_of_mul_baseStarCoset`,
  `Papers.arxiv_2602_03568.cosetSyllable_of_mul_of_ne_baseStarCoset`,
  `Papers.arxiv_2602_03568.cosetSyllable_mul_eq_iff`.
- **Reckwerdt's wallspace and conditional negative definiteness**:
  `Papers.arxiv_2602_03568.reckwerdtWallspace`,
  `Papers.arxiv_2602_03568.isGenuinePartition_reckwerdtWallspace`,
  `Papers.arxiv_2602_03568.isWallspace_reckwerdtWallspace`,
  `Papers.arxiv_2602_03568.ncard_diff_cosetSyllable`,
  `Papers.arxiv_2602_03568.wallSeparationCount_reckwerdtWallspace`,
  `Papers.arxiv_2602_03568.wallSeparationCount_reckwerdtWallspace_real`,
  `Papers.arxiv_2602_03568.isConditionallyNegDef_reducedDist`,
  `Papers.arxiv_2602_03568.isConditionallyNegDef_reducedLength_inv_mul`.

## Source correspondence

All anchors refer to `main.tex`:

- Definition 3.1 and Section 3 closed-star subgroups and raw
  word operations (a), (b), (c): `Papers.arxiv_2602_03568.starSubgroup`,
  `Papers.arxiv_2602_03568.RawWord`, `Papers.arxiv_2602_03568.evalRawWord`,
  `Papers.arxiv_2602_03568.RawShuffleStep`, `Papers.arxiv_2602_03568.RawDropOneStep`,
  `Papers.arxiv_2602_03568.RawMergeStep`, `Papers.arxiv_2602_03568.RawWordStep`.
- Remark 3.2 and reduced raw words (Section 3):
  `Papers.arxiv_2602_03568.RawShuffleStep.length_eq`,
  `Papers.arxiv_2602_03568.RawDropOneStep.length_eq`,
  `Papers.arxiv_2602_03568.RawMergeStep.length_eq`,
  `Papers.arxiv_2602_03568.RawWordStep.length_le`,
  `Papers.arxiv_2602_03568.RawWordStep.evalRawWord_eq`,
  `Papers.arxiv_2602_03568.reflTransGen_evalRawWord_eq`,
  `Papers.arxiv_2602_03568.IsMinimalRawWord`,
  `Papers.arxiv_2602_03568.isMinimalRawWord_iff`.
- Equation (2) and Section 4 reduced metric $d_r$:
  `Papers.arxiv_2602_03568.reducedLength`, `Papers.arxiv_2602_03568.reducedDist`.
- Remark 3.3:
  `Papers.arxiv_2602_03568.exists_notMem_closedStar_between_of_isReducedWord`.
- Section 4 ("Main Result") star-coset index set $T = \bigsqcup_{v \in V(\Gamma)} G(\Gamma) /
  G(\mathrm{st}(v))$ and well-definedness of reduced-word coset coordinates under shuffles:
  `Papers.arxiv_2602_03568.StarCoset`, `Papers.arxiv_2602_03568.wordStarCoset`,
  `Papers.arxiv_2602_03568.wordStarCoset_injective_of_isReducedWord`,
  `Papers.arxiv_2602_03568.cosetSyllable`,
  `Papers.arxiv_2602_03568.cosetSyllable_of_mul_baseStarCoset`,
  `Papers.arxiv_2602_03568.cosetSyllable_of_mul_of_ne_baseStarCoset`.
- Equation (3) and conditional negative definiteness of $d_r$ and
  $(g, h) \mapsto l_r(h^{-1} g)$:
  `Papers.arxiv_2602_03568.reckwerdtWallspace`,
  `Papers.arxiv_2602_03568.isWallspace_reckwerdtWallspace`,
  `Papers.arxiv_2602_03568.wallSeparationCount_reckwerdtWallspace`,
  `Papers.arxiv_2602_03568.wallSeparationCount_reckwerdtWallspace_real`,
  `Papers.arxiv_2602_03568.isConditionallyNegDef_reducedDist`,
  `Papers.arxiv_2602_03568.isConditionallyNegDef_reducedLength_inv_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_03568

open SimpleGraph.GraphProduct

/-! ### Closed-Star Parabolic Subgroups -/

section StarSubgroup

variable {V : Type*} {Γ : SimpleGraph V} {G : V → Type*} [∀ v, Group (G v)]

/-- The closed-star parabolic subgroup $G(\mathrm{st}(v)) \le \Gamma.\mathrm{GraphProduct}\ G$
generated by the vertex groups in `insert v (Γ.neighborSet v)`. -/
def starSubgroup (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] (v : V) :
    Subgroup (Γ.GraphProduct G) :=
  parabolicSubgroup Γ G (insert v (Γ.neighborSet v))

/-- Definitional unfolding of `starSubgroup Γ G v` as a full parabolic subgroup. -/
theorem starSubgroup_def (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] (v : V) :
    starSubgroup Γ G v = parabolicSubgroup Γ G (insert v (Γ.neighborSet v)) := (rfl)

/-- An element belongs to `starSubgroup Γ G v` iff its vertex support lies in the closed star
`insert v (Γ.neighborSet v)`. -/
@[simp, grind =] theorem mem_starSubgroup_iff_support_subset {v : V} {g : Γ.GraphProduct G} :
    g ∈ starSubgroup Γ G v ↔ (support g : Set V) ⊆ insert v (Γ.neighborSet v) :=
  mem_parabolicSubgroup_iff_support_subset

/-- Every element of the vertex group `G v` embeds into `starSubgroup Γ G v`. -/
@[grind .] theorem of_mem_starSubgroup_self (v : V) (g : G v) :
    of Γ G v g ∈ starSubgroup Γ G v :=
  mem_parabolicSubgroup_def.mpr
    ⟨of (Γ.induce (insert v (Γ.neighborSet v))) (fun w ↦ G w) ⟨v, Set.mem_insert v _⟩ g,
      induceHom_of (insert v (Γ.neighborSet v)) ⟨v, Set.mem_insert v _⟩ g⟩

/-- For any vertex `u` adjacent to `v` in `Γ`, every element of `G u` embeds into
`starSubgroup Γ G v`. -/
theorem of_mem_starSubgroup_of_adj {u v : V} (h : Γ.Adj v u) (g : G u) :
    of Γ G u g ∈ starSubgroup Γ G v :=
  mem_parabolicSubgroup_def.mpr
    ⟨of (Γ.induce (insert v (Γ.neighborSet v))) (fun w ↦ G w)
        ⟨u, Set.mem_insert_of_mem v ((Γ.mem_neighborSet v u).mpr h)⟩ g,
      induceHom_of (insert v (Γ.neighborSet v))
        ⟨u, Set.mem_insert_of_mem v ((Γ.mem_neighborSet v u).mpr h)⟩ g⟩

end StarSubgroup

/-! ### Raw Vertex Words and Elementary Reduction Steps -/

section RawWords

variable {V : Type*}

/-- Unreduced vertex words `g₁ ⋯ gₘ` with letters in `Σ v : V, G v` (allowing identity elements and
adjacent letters from the same vertex group). -/
abbrev RawWord (G : V → Type*) : Type _ := List (Σ v : V, G v)

/-- Evaluates a raw vertex word in `Γ.GraphProduct G` as the ordered product of its vertex images.
-/
@[expose] def evalRawWord (Γ : SimpleGraph V) {G : V → Type*} [∀ v, Group (G v)] :
    RawWord G → Γ.GraphProduct G
  | [] => 1
  | x :: W => of Γ G x.1 x.2 * evalRawWord Γ W

/-- Evaluation of the empty raw vertex word equals `1`. -/
@[simp, grind =] theorem evalRawWord_nil (Γ : SimpleGraph V) {G : V → Type*} [∀ v, Group (G v)] :
    evalRawWord Γ ([] : RawWord G) = 1 := rfl

/-- Evaluation of `x :: W` left-multiplies `evalRawWord Γ W` by `of Γ G x.1 x.2`. -/
@[simp, grind =] theorem evalRawWord_cons (Γ : SimpleGraph V) {G : V → Type*} [∀ v, Group (G v)]
    (x : Σ v : V, G v) (W : RawWord G) :
    evalRawWord Γ (x :: W) = of Γ G x.1 x.2 * evalRawWord Γ W := rfl

/-- Raw-word evaluation distributes multiplicatively over list concatenation. -/
@[simp, grind =] theorem evalRawWord_append (Γ : SimpleGraph V) {G : V → Type*} [∀ v, Group (G v)]
    (W₁ W₂ : RawWord G) :
    evalRawWord Γ (W₁ ++ W₂) = evalRawWord Γ W₁ * evalRawWord Γ W₂ := by
  induction W₁ with | nil => simp | cons _ _ ih => simp [ih, mul_assoc]

/-- Forgetting the non-identity proofs in a syllable word `W` preserves evaluation in
`Γ.GraphProduct G`. -/
@[simp, grind =] theorem evalRawWord_map_syllable {Γ : SimpleGraph V} {G : V → Type*}
    [∀ v, Group (G v)] (W : List (Syllable G)) :
    evalRawWord Γ (W.map fun s ↦ ⟨s.1, s.2.1⟩) = evalWord Γ W := by
  induction W with | nil => simp | cons _ _ ih => simp [ih]

/-- Elementary shuffle step swapping two adjacent raw letters over adjacent vertices of `Γ`. -/
inductive RawShuffleStep (Γ : SimpleGraph V) {G : V → Type*} : RawWord G → RawWord G → Prop
  | swap (pre suf : RawWord G) (x y : Σ v : V, G v) (h : Γ.Adj x.1 y.1) :
      RawShuffleStep Γ (pre ++ x :: y :: suf) (pre ++ y :: x :: suf)

/-- Elementary deletion step removing an identity letter `⟨v, 1⟩` from a raw word. -/
inductive RawDropOneStep {G : V → Type*} [∀ v, One (G v)] : RawWord G → RawWord G → Prop
  | drop (pre suf : RawWord G) (v : V) : RawDropOneStep (pre ++ ⟨v, 1⟩ :: suf) (pre ++ suf)

/-- Elementary multiplication step replacing adjacent letters `⟨v, g₁⟩, ⟨v, g₂⟩` from the same
vertex group by `⟨v, g₁ * g₂⟩`. -/
inductive RawMergeStep {G : V → Type*} [∀ v, Mul (G v)] : RawWord G → RawWord G → Prop
  | merge (pre suf : RawWord G) (v : V) (g₁ g₂ : G v) :
      RawMergeStep (pre ++ ⟨v, g₁⟩ :: ⟨v, g₂⟩ :: suf) (pre ++ ⟨v, g₁ * g₂⟩ :: suf)

/-- Combined elementary raw-word operation consisting of an edge shuffle, an identity deletion, or
a same-vertex multiplication. -/
def RawWordStep (Γ : SimpleGraph V) {G : V → Type*} [∀ v, Group (G v)]
    (W₁ W₂ : RawWord G) : Prop :=
  RawShuffleStep Γ W₁ W₂ ∨ RawDropOneStep W₁ W₂ ∨ RawMergeStep W₁ W₂

/-- Definitional unfolding of `RawWordStep Γ W₁ W₂`. -/
theorem rawWordStep_def (Γ : SimpleGraph V) {G : V → Type*} [∀ v, Group (G v)]
    (W₁ W₂ : RawWord G) :
    RawWordStep Γ W₁ W₂ =
      (RawShuffleStep Γ W₁ W₂ ∨ RawDropOneStep W₁ W₂ ∨ RawMergeStep W₁ W₂) := (rfl)

/-- Disjunctive characterization of `RawWordStep Γ W₁ W₂`. -/
@[simp, grind =] theorem rawWordStep_iff {Γ : SimpleGraph V} {G : V → Type*} [∀ v, Group (G v)]
    {W₁ W₂ : RawWord G} :
    RawWordStep Γ W₁ W₂ ↔
      RawShuffleStep Γ W₁ W₂ ∨ RawDropOneStep W₁ W₂ ∨ RawMergeStep W₁ W₂ := Iff.rfl

/-- An elementary shuffle step preserves the length of a raw vertex word. -/
theorem RawShuffleStep.length_eq {Γ : SimpleGraph V} {G : V → Type*} {W₁ W₂ : RawWord G} :
    RawShuffleStep Γ W₁ W₂ → W₁.length = W₂.length
  | .swap pre suf x y _ => by simp

/-- Deleting an identity letter decreases the length of a raw vertex word by `1`. -/
theorem RawDropOneStep.length_eq {G : V → Type*} [∀ v, One (G v)] {W₁ W₂ : RawWord G} :
    RawDropOneStep W₁ W₂ → W₂.length + 1 = W₁.length
  | .drop pre suf _ => by simp; omega

/-- Multiplying two adjacent letters from the same vertex group decreases the length of a raw
vertex word by `1`. -/
theorem RawMergeStep.length_eq {G : V → Type*} [∀ v, Mul (G v)] {W₁ W₂ : RawWord G} :
    RawMergeStep W₁ W₂ → W₂.length + 1 = W₁.length
  | .merge pre suf _ _ _ => by simp; omega

section RawWordGroup

variable {Γ : SimpleGraph V} {G : V → Type*} [∀ v, Group (G v)]

/-- Every elementary raw-word operation is length-nonincreasing. -/
theorem RawWordStep.length_le {W₁ W₂ : RawWord G} (h : RawWordStep Γ W₁ W₂) :
    W₂.length ≤ W₁.length := by
  rcases h with hs | hd | hm
  · exact hs.length_eq.symm.le
  · have := hd.length_eq; omega
  · have := hm.length_eq; omega

/-- Every elementary raw-word operation preserves evaluation in `Γ.GraphProduct G`. -/
theorem RawWordStep.evalRawWord_eq {W₁ W₂ : RawWord G} (h : RawWordStep Γ W₁ W₂) :
    evalRawWord Γ W₁ = evalRawWord Γ W₂ := by
  rcases h with ⟨pre, suf, x, y, hadj⟩ | ⟨pre, suf, v⟩ | ⟨pre, suf, v, g₁, g₂⟩
  · simp only [evalRawWord_append, evalRawWord_cons, ← mul_assoc]
    rw [mul_assoc (evalRawWord Γ pre), of_mul_of_comm hadj, ← mul_assoc]
  · simp
  · simp [map_mul, mul_assoc]

end RawWordGroup

end RawWords

/-- Any sequence of elementary raw-word operations preserves evaluation in `Γ.GraphProduct G`. -/
theorem reflTransGen_evalRawWord_eq {V : Type*} {Γ : SimpleGraph V} {G : V → Type*}
    [∀ v, Group (G v)] {W₁ W₂ : RawWord G}
    (h : Relation.ReflTransGen (RawWordStep Γ) W₁ W₂) :
    evalRawWord Γ W₁ = evalRawWord Γ W₂ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans hstep.evalRawWord_eq

section MinimalRawWords

variable {V : Type*} {Γ : SimpleGraph V} {G : V → Type*} [∀ v, Group (G v)]

/-- A raw vertex word `W` is reduced (length-minimal under raw-word operations) if every raw word
`W'` reachable from `W` by `RawWordStep Γ` has the same length as `W`. -/
def IsMinimalRawWord (Γ : SimpleGraph V) {G : V → Type*} [∀ v, Group (G v)] (W : RawWord G) :
    Prop :=
  ∀ W', Relation.ReflTransGen (RawWordStep Γ) W W' → W'.length = W.length

/-- Definitional unfolding of `IsMinimalRawWord Γ W`. -/
theorem isMinimalRawWord_def (Γ : SimpleGraph V) {G : V → Type*} [∀ v, Group (G v)]
    (W : RawWord G) :
    IsMinimalRawWord Γ W =
      ∀ W', Relation.ReflTransGen (RawWordStep Γ) W W' → W'.length = W.length := (rfl)

/-- Unfolding characterization of `IsMinimalRawWord Γ W`. -/
@[simp, grind =] theorem isMinimalRawWord_iff_forall {W : RawWord G} :
    IsMinimalRawWord Γ W ↔
      ∀ W', Relation.ReflTransGen (RawWordStep Γ) W W' → W'.length = W.length := Iff.rfl

private lemma length_le_of_reflTransGen_rawWordStep {W₁ W₂ : RawWord G}
    (h : Relation.ReflTransGen (RawWordStep Γ) W₁ W₂) : W₂.length ≤ W₁.length := by
  induction h with | refl => exact le_rfl | tail _ hstep ih => exact hstep.length_le.trans ih

private lemma syllableLength_evalRawWord_le (W : RawWord G) :
    syllableLength (evalRawWord Γ W) ≤ W.length := by
  induction W with
  | nil => simp
  | cons x U ih =>
    rcases x with ⟨v, g⟩; classical
    if hg : g = 1 then subst hg; simpa using le_trans ih (Nat.le_succ U.length)
    else
      obtain ⟨U₀, hU₀, hevalU⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) (evalRawWord Γ U)
      rw [← hevalU, syllableLength_evalWord_of_isReducedWord hU₀] at ih
      rw [evalRawWord_cons, ← hevalU, ← evalWord_cons Γ ⟨v, ⟨g, hg⟩⟩ U₀]
      exact (syllableLength_evalWord_le (⟨v, ⟨g, hg⟩⟩ :: U₀)).trans (by simp; omega)

private lemma reflTransGen_map_of_shuffleEquiv {W₁ W₂ : List (Syllable G)}
    (h : ShuffleEquiv Γ W₁ W₂) :
    Relation.ReflTransGen (RawWordStep Γ)
      (W₁.map fun s ↦ ⟨s.1, s.2.1⟩) (W₂.map fun s ↦ ⟨s.1, s.2.1⟩) := by
  rw [shuffleEquiv_iff_reflTransGen] at h
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    rcases hstep with ⟨pre, suf, s, t, hadj⟩
    refine ih.tail (Or.inl ?_)
    simpa [List.map_append] using RawShuffleStep.swap (pre.map fun u ↦ ⟨u.1, u.2.1⟩)
      (suf.map fun u ↦ ⟨u.1, u.2.1⟩) ⟨s.1, s.2.1⟩ ⟨t.1, t.2.1⟩ hadj

private lemma exists_same_vertex_split_of_not_isChain {W : List (Syllable G)}
    (h : ¬ W.IsChain fun s t ↦ s.1 ≠ t.1) :
    ∃ (pre : List (Syllable G)) (s t : Syllable G) (suf : List (Syllable G)),
      W = pre ++ s :: t :: suf ∧ s.1 = t.1 := by
  induction W with
  | nil => exact (h .nil).elim
  | cons a W ih =>
    rcases W with _ | ⟨b, W'⟩
    · exact (h (.singleton a)).elim
    · classical
      if hab : a.1 = b.1 then exact ⟨[], a, b, W', rfl, hab⟩
      else
        obtain ⟨pre, s, t, suf, heq, hst⟩ := ih fun hc ↦ h (.cons_cons hab hc)
        exact ⟨a :: pre, s, t, suf, by simp [heq], hst⟩

/-- A raw vertex word `W` is length-minimal under `RawWordStep Γ` if and only if it arises from a
reduced syllable word `W₀ : List (Syllable G)` by forgetting non-identity proofs. -/
theorem isMinimalRawWord_iff {W : RawWord G} :
    IsMinimalRawWord Γ W ↔
      ∃ W₀ : List (Syllable G), W = W₀.map (fun s ↦ ⟨s.1, s.2.1⟩) ∧ IsReducedWord Γ W₀ := by
  refine ⟨fun hmin ↦ ?_, fun ⟨W₀, hW, hred⟩ W' hsteps ↦ ?_⟩
  · have hne : ∀ x ∈ W, x.2 ≠ 1 := by
      rintro ⟨v, g⟩ hx (hg : g = 1)
      obtain ⟨pre, suf, heq⟩ := List.mem_iff_append.mp hx; rw [hg] at heq
      have hstep : RawWordStep Γ (pre ++ ⟨v, 1⟩ :: suf) (pre ++ suf) :=
        Or.inr (Or.inl (.drop pre suf v))
      have hlen := hmin (pre ++ suf) (heq ▸ .single hstep)
      rw [heq] at hlen; simp at hlen
    have ⟨W₀, hW₀⟩ : ∃ W₀ : List (Syllable G), W = W₀.map fun s ↦ ⟨s.1, s.2.1⟩ := by
      clear hmin; induction W with
      | nil => exact ⟨[], rfl⟩
      | cons x U ih =>
        obtain ⟨U₀, rfl⟩ := ih fun y hy ↦ hne y (List.mem_cons_of_mem x hy)
        exact ⟨⟨x.1, ⟨x.2, hne x List.mem_cons_self⟩⟩ :: U₀, rfl⟩
    refine ⟨W₀, hW₀, isReducedWord_iff_forall_shuffleEquiv_isChain.mpr fun W₁ hsh ↦ ?_⟩
    by_contra hnot
    obtain ⟨pre, ⟨v, g₁, _⟩, ⟨v', g₂, _⟩, suf, hW₁, hv⟩ :=
      exists_same_vertex_split_of_not_isChain hnot
    dsimp only at hv; subst hv
    have hpath₁ : Relation.ReflTransGen (RawWordStep Γ) W (W₁.map fun s ↦ ⟨s.1, s.2.1⟩) :=
      hW₀ ▸ reflTransGen_map_of_shuffleEquiv hsh
    let W₂ : RawWord G :=
      (pre.map fun s ↦ ⟨s.1, s.2.1⟩) ++ ⟨v, g₁ * g₂⟩ :: (suf.map fun s ↦ ⟨s.1, s.2.1⟩)
    have hmerge : RawWordStep Γ (W₁.map fun s ↦ ⟨s.1, s.2.1⟩) W₂ := by
      rw [hW₁]; simpa [W₂, List.map_append] using Or.inr (Or.inr
        (RawMergeStep.merge (pre.map fun s ↦ ⟨s.1, s.2.1⟩) (suf.map fun s ↦ ⟨s.1, s.2.1⟩) v g₁ g₂))
    have hlen := hmin W₂ (hpath₁.tail hmerge)
    have hW₁_len : W₁.length = W.length := by rw [hW₀, List.length_map, hsh.length_eq]
    have hW₂_len : W₂.length + 1 = W₁.length := by rw [hW₁]; simp [W₂]; omega
    omega
  · refine le_antisymm (length_le_of_reflTransGen_rawWordStep hsteps) ?_
    have heval : evalRawWord Γ W' = evalWord Γ W₀ := by
      rw [← reflTransGen_evalRawWord_eq hsteps, hW, evalRawWord_map_syllable]
    rw [hW, List.length_map, ← syllableLength_evalWord_of_isReducedWord hred, ← heval]
    exact syllableLength_evalRawWord_le W'

end MinimalRawWords

/-! ### Reduced Length, Reduced Distance, and Closed-Star Separation -/

section ClosedStarSeparation

variable {V : Type*} {Γ : SimpleGraph V} {G : V → Type*} [∀ v, One (G v)]

/-- Between any two distinct positions `i < j` carrying the same vertex `v` in a reduced syllable
word `W`, there exists an intermediate position `i < q < j` whose vertex lies outside the closed
star `insert v (Γ.neighborSet v)`. -/
theorem exists_notMem_closedStar_between_of_isReducedWord {W : List (Syllable G)}
    (hW : IsReducedWord Γ W) {v : V} {i j : Fin W.length} (hij : i < j)
    (hvi : (W[i]).1 = v) (hvj : (W[j]).1 = v) :
    ∃ q : Fin W.length, i < q ∧ q < j ∧ (W[q]).1 ∉ insert v (Γ.neighborSet v) := by
  suffices ∀ d : ℕ, ∀ i j : Fin W.length, j.1 - i.1 = d → i < j →
      (W[i]).1 = v → (W[j]).1 = v →
      ∃ q : Fin W.length, i < q ∧ q < j ∧ (W[q]).1 ∉ insert v (Γ.neighborSet v) from
    this (j.1 - i.1) i j rfl hij hvi hvj
  intro d; refine Nat.strong_induction_on d fun d ih i j hd hij hvi hvj ↦ ?_
  obtain ⟨k, hik, hkj, hnotadj⟩ := (isReducedWord_def Γ W).mp hW i j hij (hvi.trans hvj.symm)
  rw [hvi] at hnotadj; classical
  if hkv : (W[k]).1 = v then
    have hlt : k.1 - i.1 < d := by change i.1 < k.1 at hik; change k.1 < j.1 at hkj; omega
    obtain ⟨q, hiq, hqk, hqstar⟩ := ih (k.1 - i.1) hlt i k rfl hik hvi hkv
    exact ⟨q, hiq, hqk.trans hkj, hqstar⟩
  else
    refine ⟨k, hik, hkj, fun hmem ↦ (Set.mem_insert_iff.mp hmem).elim hkv fun hadj ↦ ?_⟩
    exact hnotadj ((Γ.mem_neighborSet v (W[k]).1).mp hadj)

end ClosedStarSeparation

section ReducedLengthAndDist

variable {V : Type*} {Γ : SimpleGraph V} {G : V → Type*} [∀ v, Group (G v)]

private def invSyllable (s : Syllable G) : Syllable G :=
  ⟨s.1, ⟨s.2.1⁻¹, inv_ne_one.mpr s.2.2⟩⟩

private lemma evalWord_reverse_map_invSyllable (W : List (Syllable G)) :
    evalWord Γ ((W.map invSyllable).reverse) = (evalWord Γ W)⁻¹ := by
  induction W with
  | nil => simp
  | cons s U ih =>
    simp [List.map_cons, List.reverse_cons, evalWord_append, ih, invSyllable, mul_inv_rev]

private lemma syllableLength_inv_le (g : Γ.GraphProduct G) :
    syllableLength g⁻¹ ≤ syllableLength g := by
  obtain ⟨W, hW, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) g
  rw [← evalWord_reverse_map_invSyllable, syllableLength_evalWord_of_isReducedWord hW]
  exact (syllableLength_evalWord_le ((W.map invSyllable).reverse)).trans (by simp)

/-- Syllable length in `Γ.GraphProduct G` is invariant under group inversion. -/
@[simp, grind =] theorem syllableLength_inv (g : Γ.GraphProduct G) :
    syllableLength g⁻¹ = syllableLength g :=
  le_antisymm (syllableLength_inv_le g) (by simpa using syllableLength_inv_le g⁻¹)

/-- Syllable length in `Γ.GraphProduct G` is subadditive under group multiplication. -/
theorem syllableLength_mul_le (g h : Γ.GraphProduct G) :
    syllableLength (g * h) ≤ syllableLength g + syllableLength h := by
  obtain ⟨Wg, hWg, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) g
  obtain ⟨Wh, hWh, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) h
  rw [← evalWord_append, syllableLength_evalWord_of_isReducedWord hWg,
    syllableLength_evalWord_of_isReducedWord hWh, ← List.length_append]
  exact syllableLength_evalWord_le (Wg ++ Wh)

/-- Real-valued reduced syllable length $l_r(g) = |g|_r \in \mathbb{R}$ on `Γ.GraphProduct G`. -/
noncomputable def reducedLength (g : Γ.GraphProduct G) : ℝ := (syllableLength g : ℝ)

/-- Definitional unfolding of `reducedLength g` as `(syllableLength g : ℝ)`. -/
theorem reducedLength_def (g : Γ.GraphProduct G) : reducedLength g = (syllableLength g : ℝ) := (rfl)

/-- The reduced length of the identity element `1` is `0`. -/
@[simp, grind =] theorem reducedLength_one : reducedLength (1 : Γ.GraphProduct G) = 0 := by
  simp [reducedLength_def]

/-- Reduced length is nonnegative on `Γ.GraphProduct G`. -/
theorem reducedLength_nonneg (g : Γ.GraphProduct G) : 0 ≤ reducedLength g :=
  Nat.cast_nonneg (syllableLength g)

/-- `reducedLength g = 0` holds if and only if `g = 1`. -/
@[simp, grind =] theorem reducedLength_eq_zero_iff {g : Γ.GraphProduct G} :
    reducedLength g = 0 ↔ g = 1 := by simp [reducedLength_def]

/-- Every non-identity element `x ≠ 1` of a vertex group `G v` has reduced length `1`. -/
@[simp, grind =] theorem reducedLength_of_ne_one {v : V} {x : G v} (hx : x ≠ 1) :
    reducedLength (of Γ G v x) = 1 := by simp [reducedLength_def, hx]

/-- Reduced length is symmetric under group inversion: `reducedLength g⁻¹ = reducedLength g`. -/
@[simp, grind =] theorem reducedLength_inv (g : Γ.GraphProduct G) :
    reducedLength g⁻¹ = reducedLength g := by simp [reducedLength_def]

/-- Evaluating `reducedLength` on a reduced syllable word `W` returns `(W.length : ℝ)`. -/
@[simp, grind =] theorem reducedLength_evalWord_of_isReducedWord {W : List (Syllable G)}
    (hW : IsReducedWord Γ W) : reducedLength (evalWord Γ W) = (W.length : ℝ) := by
  simp [reducedLength_def, hW]

/-- Subadditivity `reducedLength (g * h) ≤ reducedLength g + reducedLength h` of reduced length. -/
theorem reducedLength_mul_le (g h : Γ.GraphProduct G) :
    reducedLength (g * h) ≤ reducedLength g + reducedLength h := by
  rw [reducedLength_def, reducedLength_def, reducedLength_def]
  exact_mod_cast syllableLength_mul_le g h

/-- Left-invariant reduced distance $d_r(g, h) = l_r(h^{-1} g)$ on `Γ.GraphProduct G`. -/
@[expose] noncomputable def reducedDist (g h : Γ.GraphProduct G) : ℝ := reducedLength (h⁻¹ * g)

/-- Definitional unfolding of `reducedDist g h` as `reducedLength (h⁻¹ * g)`. -/
theorem reducedDist_def (g h : Γ.GraphProduct G) : reducedDist g h = reducedLength (h⁻¹ * g) := rfl

/-- `reducedDist` vanishes on the diagonal. -/
@[simp, grind =] theorem reducedDist_self (g : Γ.GraphProduct G) : reducedDist g g = 0 := by
  simp [reducedDist_def]

/-- Symmetry `reducedDist g h = reducedDist h g` of the reduced distance. -/
theorem reducedDist_symm (g h : Γ.GraphProduct G) : reducedDist g h = reducedDist h g := by
  rw [reducedDist_def, reducedDist_def, ← reducedLength_inv (g⁻¹ * h), mul_inv_rev, inv_inv]

/-- Nonnegativity `0 ≤ reducedDist g h` of the reduced distance. -/
theorem reducedDist_nonneg (g h : Γ.GraphProduct G) : 0 ≤ reducedDist g h :=
  reducedLength_nonneg (h⁻¹ * g)

/-- `reducedDist g h = 0` holds if and only if `g = h`. -/
@[simp, grind =] theorem reducedDist_eq_zero_iff {g h : Γ.GraphProduct G} :
    reducedDist g h = 0 ↔ g = h := by
  rw [reducedDist_def, reducedLength_eq_zero_iff, inv_mul_eq_one, eq_comm]

/-- Triangle inequality for the reduced distance `reducedDist` on `Γ.GraphProduct G`. -/
theorem reducedDist_triangle (f g h : Γ.GraphProduct G) :
    reducedDist f h ≤ reducedDist f g + reducedDist g h := by
  calc reducedDist f h = reducedLength ((h⁻¹ * g) * (g⁻¹ * f)) := by
          rw [reducedDist_def, mul_assoc, mul_inv_cancel_left]
    _ ≤ reducedLength (h⁻¹ * g) + reducedLength (g⁻¹ * f) := reducedLength_mul_le _ _
    _ = reducedDist f g + reducedDist g h := by rw [add_comm, reducedDist_def, reducedDist_def]

/-- Distance from `g` to `1` under `reducedDist` equals `reducedLength g`. -/
@[simp, grind =] theorem reducedDist_one_right (g : Γ.GraphProduct G) :
    reducedDist g 1 = reducedLength g := by simp [reducedDist_def]

/-- Distance from `1` to `g` under `reducedDist` equals `reducedLength g`. -/
@[simp, grind =] theorem reducedDist_one_left (g : Γ.GraphProduct G) :
    reducedDist 1 g = reducedLength g := by simp [reducedDist_def]

/-- Left-multiplication invariance of `reducedDist` on `Γ.GraphProduct G`. -/
@[simp, grind =] theorem reducedDist_mul_left (f g h : Γ.GraphProduct G) :
    reducedDist (f * g) (f * h) = reducedDist g h := by
  rw [reducedDist_def, reducedDist_def, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

end ReducedLengthAndDist

/-! ### Star-Coset Space and Shuffle-Invariant Local Syllable Coordinates -/

section StarCosetAndSyllable

variable {V : Type*} {Γ : SimpleGraph V} {G : V → Type*} [∀ v, Group (G v)]

/-- Disjoint union $T = \bigsqcup_{v \in V} (\Gamma.\mathrm{GraphProduct}\ G) / G(\mathrm{st}(v))$
of left coset spaces of closed-star parabolic subgroups. -/
abbrev StarCoset (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] : Type _ :=
  Σ v : V, (Γ.GraphProduct G) ⧸ starSubgroup Γ G v

/-- Left translation action of `Γ.GraphProduct G` on `StarCoset Γ G` preserving the base vertex
projection definitionally. -/
scoped instance instMulActionStarCoset : MulAction (Γ.GraphProduct G) (StarCoset Γ G) where
  smul f t := ⟨t.1, f • t.2⟩
  one_smul t := by change (⟨t.1, (1 : Γ.GraphProduct G) • t.2⟩ : StarCoset Γ G) = t; rw [one_smul]
  mul_smul f₁ f₂ t := by
    change (⟨t.1, (f₁ * f₂) • t.2⟩ : StarCoset Γ G) = ⟨t.1, f₁ • (f₂ • t.2)⟩; rw [mul_smul]

/-- Left translation on `StarCoset Γ G` preserves the vertex component `.1` definitionally. -/
@[simp, grind =] theorem smul_fst (f : Γ.GraphProduct G) (t : StarCoset Γ G) : (f • t).1 = t.1 :=
  rfl

/-- Left translation on `StarCoset Γ G` acts on the coset component `.2` by coset translation. -/
@[simp, grind =] theorem smul_snd (f : Γ.GraphProduct G) (t : StarCoset Γ G) :
    (f • t).2 = f • t.2 := rfl

/-- Identity coset `1 · G(st(v))` in the fiber over vertex `v` inside `StarCoset Γ G`. -/
@[reducible, expose] def baseStarCoset (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)]
    (v : V) : StarCoset Γ G :=
  ⟨v, QuotientGroup.mk 1⟩

/-- Definitional unfolding of `baseStarCoset Γ G v`. -/
theorem baseStarCoset_def (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] (v : V) :
    baseStarCoset Γ G v = ⟨v, QuotientGroup.mk 1⟩ := rfl

/-- Elements of `G v` fix `baseStarCoset Γ G v` under the left action on `StarCoset Γ G`. -/
@[simp, grind =] theorem of_smul_baseStarCoset (v : V) (x : G v) :
    of Γ G v x • baseStarCoset Γ G v = baseStarCoset Γ G v := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  change QuotientGroup.mk (of Γ G v x * 1) = (QuotientGroup.mk 1 : _ ⧸ starSubgroup Γ G v)
  rw [mul_one]
  exact QuotientGroup.eq.mpr (by rw [mul_one, inv_mem_iff]; exact of_mem_starSubgroup_self v x)

/-- For `Γ.Adj v u`, elements of `G u` fix `baseStarCoset Γ G v` under the left action. -/
theorem of_smul_baseStarCoset_of_adj {u v : V} (h : Γ.Adj v u) (x : G u) :
    of Γ G u x • baseStarCoset Γ G v = baseStarCoset Γ G v := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  change QuotientGroup.mk (of Γ G u x * 1) = (QuotientGroup.mk 1 : _ ⧸ starSubgroup Γ G v)
  rw [mul_one]
  exact QuotientGroup.eq.mpr (by rw [mul_one, inv_mem_iff]; exact of_mem_starSubgroup_of_adj h x)

/-- Star-coset position `(vᵢ, g₁ ⋯ gᵢ₋₁ G(st(vᵢ)))` associated to the `i`-th syllable of `W`. -/
@[expose] def wordStarCoset (Γ : SimpleGraph V) {G : V → Type*} [∀ v, Group (G v)]
    (W : List (Syllable G)) (i : Fin W.length) : StarCoset Γ G :=
  ⟨(W[i]).1, QuotientGroup.mk (evalWord Γ (W.take i.1))⟩

/-- Definitional unfolding of `wordStarCoset Γ W i`. -/
theorem wordStarCoset_def (Γ : SimpleGraph V) {G : V → Type*} [∀ v, Group (G v)]
    (W : List (Syllable G)) (i : Fin W.length) :
    wordStarCoset Γ W i = ⟨(W[i]).1, QuotientGroup.mk (evalWord Γ (W.take i.1))⟩ := rfl

/-- Vertex projection of `wordStarCoset Γ W i`. -/
@[simp, grind =] theorem wordStarCoset_fst (W : List (Syllable G)) (i : Fin W.length) :
    (wordStarCoset Γ W i).1 = (W[i]).1 := rfl

/-- Coset projection of `wordStarCoset Γ W i`. -/
@[simp, grind =] theorem wordStarCoset_snd (W : List (Syllable G)) (i : Fin W.length) :
    (wordStarCoset Γ W i).2 = QuotientGroup.mk (evalWord Γ (W.take i.1)) := rfl

/-- At index `0` of `s :: U`, `wordStarCoset` evaluates to `baseStarCoset Γ G s.1`. -/
@[simp, grind =] theorem wordStarCoset_cons_zero (s : Syllable G) (U : List (Syllable G)) :
    wordStarCoset Γ (s :: U) 0 = baseStarCoset Γ G s.1 := by
  simp only [wordStarCoset_def, Fin.getElem_fin, Fin.val_zero, List.take_zero, evalWord_nil,
    baseStarCoset_def]
  rfl

/-- At successor index `i.succ` of `s :: U`, `wordStarCoset` translates `wordStarCoset Γ U i` by
`of Γ G s.1 s.2.1`. -/
@[simp, grind =] theorem wordStarCoset_cons_succ (s : Syllable G) (U : List (Syllable G))
    (i : Fin U.length) :
    wordStarCoset Γ (s :: U) i.succ = of Γ G s.1 s.2.1 • wordStarCoset Γ U i := by
  simp only [wordStarCoset_def, Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ,
    List.take_succ_cons, evalWord_cons]
  rfl

private lemma starCoset_mk_eq {u v : V} (hv : u = v) (g₁ g₂ : Γ.GraphProduct G) (hg : g₁ = g₂) :
    (⟨u, QuotientGroup.mk g₁⟩ : StarCoset Γ G) = ⟨v, QuotientGroup.mk g₂⟩ := by
  subst hv; subst hg; rfl

private lemma wordStarCoset_append_cons (pre : List (Syllable G)) (a : Syllable G)
    (suf : List (Syllable G)) :
    wordStarCoset Γ (pre ++ a :: suf) ⟨pre.length, by simp⟩ =
      ⟨a.1, QuotientGroup.mk (evalWord Γ pre)⟩ :=
  starCoset_mk_eq (by simp) _ _ (by simp)

private lemma wordStarCoset_append_cons_cons (pre : List (Syllable G)) (a b : Syllable G)
    (suf : List (Syllable G)) :
    wordStarCoset Γ (pre ++ a :: b :: suf) ⟨pre.length + 1, by simp⟩ =
      ⟨b.1, QuotientGroup.mk (evalWord Γ (pre ++ [a]))⟩ :=
  starCoset_mk_eq (by simp) _ _ <| by
    change evalWord Γ ((pre ++ a :: b :: suf).take (pre.length + 1)) = _
    rw [List.take_append, List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left]; rfl

private lemma baseStarCoset_notMem_range_wordStarCoset_of_noHead {v : V} {U : List (Syllable G)}
    (hU : IsReducedWord Γ U)
    (hno : ¬ ∃ (t : Syllable G) (Z : List (Syllable G)), t.1 = v ∧ ShuffleEquiv Γ U (t :: Z)) :
    baseStarCoset Γ G v ∉ Set.range (wordStarCoset Γ U) := by
  rintro ⟨j, hj⟩
  have hvj : (U[j]).1 = v := congrArg Sigma.fst hj
  rcases hUj : U[j] with ⟨w, y, hy⟩
  have hwv : w = v := by rw [← hvj, hUj]
  subst hwv
  let s₀ : Syllable G := ⟨w, ⟨y, hy⟩⟩
  have hsU : IsReducedWord Γ (s₀ :: U) :=
    isReducedWord_cons_iff_not_exists_shuffleEquiv.mpr ⟨hU, hno⟩
  obtain ⟨q, h0q, hqj, hnotmem⟩ := exists_notMem_closedStar_between_of_isReducedWord hsU
    (v := w) (i := 0) (j := j.succ) (Nat.succ_pos _) rfl hvj
  cases q using Fin.cases with
  | zero => exact Nat.lt_irrefl 0 h0q
  | succ k =>
    have hkj : k.1 < j.1 := Fin.succ_lt_succ_iff.mp hqj
    have hcos : (QuotientGroup.mk (evalWord Γ (U.take j.1)) :
        (Γ.GraphProduct G) ⧸ starSubgroup Γ G w) = QuotientGroup.mk 1 := by
      rw [wordStarCoset_def] at hj
      have hj' : (⟨(U[j]).1, QuotientGroup.mk (evalWord Γ (U.take j.1))⟩ : StarCoset Γ G) =
          ⟨w, QuotientGroup.mk 1⟩ := hj
      revert hj'; rw [hUj]; intro hj'; exact eq_of_heq (Sigma.mk.inj hj').2
    have hmem_star : evalWord Γ (U.take j.1) ∈ starSubgroup Γ G w := by
      have hinv := QuotientGroup.eq.mp hcos; rwa [mul_one, inv_mem_iff] at hinv
    have hsub : (support (evalWord Γ (U.take j.1)) : Set V) ⊆ insert w (Γ.neighborSet w) :=
      mem_starSubgroup_iff_support_subset.mp hmem_star
    have hred_take : IsReducedWord Γ (U.take j.1) := hU.of_isPrefix (List.take_prefix j.1 U)
    rw [support_evalWord_of_isReducedWord hred_take] at hsub
    have hk_len : k.1 < (U.take j.1).length := by simp [List.length_take, hkj, j.2.le]
    have hk_in_supp : (U[k]).1 ∈ wordSupport (U.take j.1) :=
      mem_wordSupport_iff.mpr ⟨(U.take j.1)[k.1], List.getElem_mem hk_len, by simp⟩
    exact hnotmem (hsub hk_in_supp)

/-- In any reduced syllable word `W`, distinct syllable positions carry distinct star-cosets in
`StarCoset Γ G`. -/
theorem wordStarCoset_injective_of_isReducedWord {W : List (Syllable G)}
    (hW : IsReducedWord Γ W) : Function.Injective (wordStarCoset Γ W) := by
  induction W with
  | nil => intro i; exact Fin.elim0 i
  | cons s U ih =>
    obtain ⟨hU, hno⟩ := isReducedWord_cons_iff_not_exists_shuffleEquiv.mp hW
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ j =>
        rw [wordStarCoset_cons_zero, wordStarCoset_cons_succ] at hab
        have hj : wordStarCoset Γ U j = baseStarCoset Γ G s.1 := by
          have hsmul := congrArg ((of Γ G s.1 s.2.1)⁻¹ • ·) hab.symm
          rwa [inv_smul_smul, ← map_inv, of_smul_baseStarCoset] at hsmul
        exact (baseStarCoset_notMem_range_wordStarCoset_of_noHead hU hno ⟨j, hj⟩).elim
    | succ i =>
      cases b using Fin.cases with
      | zero =>
        rw [wordStarCoset_cons_succ, wordStarCoset_cons_zero] at hab
        have hi : wordStarCoset Γ U i = baseStarCoset Γ G s.1 := by
          have hsmul := congrArg ((of Γ G s.1 s.2.1)⁻¹ • ·) hab
          rwa [inv_smul_smul, ← map_inv, of_smul_baseStarCoset] at hsmul
        exact (baseStarCoset_notMem_range_wordStarCoset_of_noHead hU hno ⟨i, hi⟩).elim
      | succ j =>
        rw [wordStarCoset_cons_succ, wordStarCoset_cons_succ] at hab
        exact congrArg Fin.succ (ih hU (MulAction.injective (of Γ G s.1 s.2.1) hab))

private noncomputable def wordCosetSyllable (Γ : SimpleGraph V) {G : V → Type*} [∀ v, Group (G v)]
    (W : List (Syllable G)) (t : StarCoset Γ G) : G t.1 := by
  classical
  exact if h : ∃ i : Fin W.length, wordStarCoset Γ W i = t then
    (congrArg Sigma.fst h.choose_spec) ▸ (W[h.choose]).2.1
  else 1

private lemma wordCosetSyllable_eq_of_wordStarCoset_eq {W : List (Syllable G)}
    (hW : IsReducedWord Γ W) {i : Fin W.length} {t : StarCoset Γ G}
    (hi : wordStarCoset Γ W i = t) :
    wordCosetSyllable Γ W t = (congrArg Sigma.fst hi) ▸ (W[i]).2.1 := by
  classical
  have hex : ∃ j : Fin W.length, wordStarCoset Γ W j = t := ⟨i, hi⟩
  simp only [wordCosetSyllable, hex, ↓reduceDIte]
  have hji : hex.choose = i :=
    wordStarCoset_injective_of_isReducedWord hW (hex.choose_spec.trans hi.symm)
  revert hex; intro hex hji; generalize hex.choose_spec = hspec at *; subst hji; rfl

private lemma wordCosetSyllable_eq_one_of_notMem_range {W : List (Syllable G)} {t : StarCoset Γ G}
    (ht : t ∉ Set.range (wordStarCoset Γ W)) : wordCosetSyllable Γ W t = 1 := by
  classical
  have hnot : ¬ ∃ i : Fin W.length, wordStarCoset Γ W i = t := fun ⟨i, hi⟩ ↦ ht ⟨i, hi⟩
  simp only [wordCosetSyllable, hnot, ↓reduceDIte]

private lemma cast_syllable_eq {s₁ s₂ : Syllable G} {v : V} (hs : s₁ = s₂)
    (h₁ : s₁.1 = v) (h₂ : s₂.1 = v) : h₁ ▸ s₁.2.1 = h₂ ▸ s₂.2.1 := by subst hs; rfl

private lemma exists_wordStarCoset_eq_of_shuffleStep {W₁ W₂ : List (Syllable G)}
    (hstep : ShuffleStep Γ W₁ W₂) (i₁ : Fin W₁.length) :
    ∃ i₂ : Fin W₂.length, W₂[i₂] = W₁[i₁] ∧ wordStarCoset Γ W₂ i₂ = wordStarCoset Γ W₁ i₁ := by
  rcases hstep with ⟨pre, suf, s, t, hadj⟩
  let k := pre.length
  if hlt : i₁.1 < k then
    refine ⟨⟨i₁.1, by
      have hi₁_lt := i₁.2; simp only [List.length_append, List.length_cons] at hi₁_lt ⊢; omega⟩,
      ?_, ?_⟩
    · simp only [Fin.getElem_fin]; rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
    · simp only [wordStarCoset_def, Fin.getElem_fin]
      rw [List.getElem_append_left hlt, List.getElem_append_left hlt,
        List.take_append_of_le_length hlt.le, List.take_append_of_le_length hlt.le]
  else if heq₀ : i₁.1 = k then
    have hi₁_eq : i₁ = ⟨pre.length, by simp⟩ := Fin.ext heq₀; subst hi₁_eq
    refine ⟨⟨pre.length + 1, by simp⟩, by simp, ?_⟩
    rw [wordStarCoset_append_cons pre s (t :: suf), wordStarCoset_append_cons_cons pre t s suf]
    refine Sigma.ext rfl (heq_of_eq (QuotientGroup.eq.mpr ?_))
    rw [evalWord_append, evalWord_singleton, mul_inv_rev, inv_mul_cancel_right, ← map_inv]
    exact of_mem_starSubgroup_of_adj hadj t.2.1⁻¹
  else if heq₁ : i₁.1 = k + 1 then
    have hi₁_eq : i₁ = ⟨pre.length + 1, by simp⟩ := Fin.ext heq₁; subst hi₁_eq
    refine ⟨⟨pre.length, by simp⟩, by simp, ?_⟩
    rw [wordStarCoset_append_cons_cons pre s t suf, wordStarCoset_append_cons pre t (s :: suf)]
    refine Sigma.ext rfl (heq_of_eq (QuotientGroup.eq.mpr ?_))
    rw [evalWord_append, evalWord_singleton, inv_mul_cancel_left]
    exact of_mem_starSubgroup_of_adj hadj.symm s.2.1
  else
    have hge : k + 2 ≤ i₁.1 := by omega
    let m := i₁.1 - (k + 2)
    have hi₁_eq : i₁.1 = pre.length + (m + 2) := by omega
    refine ⟨⟨i₁.1, by
      have hi₁_lt := i₁.2; simp only [List.length_append, List.length_cons] at hi₁_lt ⊢; omega⟩,
      ?_, ?_⟩
    · simp only [Fin.getElem_fin, hi₁_eq]
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]; simp
    · have htake₁ : (pre ++ s :: t :: suf).take (pre.length + (m + 2)) =
          pre ++ s :: t :: suf.take m := by
        rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]; rfl
      have htake₂ : (pre ++ t :: s :: suf).take (pre.length + (m + 2)) =
          pre ++ t :: s :: suf.take m := by
        rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]; rfl
      have heval : evalWord Γ (pre ++ t :: s :: suf.take m) =
          evalWord Γ (pre ++ s :: t :: suf.take m) :=
        (ShuffleStep.swap pre (suf.take m) t s hadj.symm).evalWord_eq
      refine starCoset_mk_eq ?_ _ _ (by simp only [hi₁_eq, htake₁, htake₂, heval])
      simp only [Fin.getElem_fin, hi₁_eq]
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]; simp

private lemma wordCosetSyllable_eq_of_shuffleStep {W₁ W₂ : List (Syllable G)}
    (hstep : ShuffleStep Γ W₁ W₂) (hW₁ : IsReducedWord Γ W₁) (t : StarCoset Γ G) :
    wordCosetSyllable Γ W₁ t = wordCosetSyllable Γ W₂ t := by
  have hW₂ : IsReducedWord Γ W₂ := hstep.isReducedWord hW₁; classical
  if hex₁ : ∃ i₁ : Fin W₁.length, wordStarCoset Γ W₁ i₁ = t then
    obtain ⟨i₁, hi₁⟩ := hex₁
    obtain ⟨i₂, hget, hcos⟩ := exists_wordStarCoset_eq_of_shuffleStep hstep i₁
    have hi₂ : wordStarCoset Γ W₂ i₂ = t := hcos.trans hi₁
    rw [wordCosetSyllable_eq_of_wordStarCoset_eq hW₁ hi₁,
      wordCosetSyllable_eq_of_wordStarCoset_eq hW₂ hi₂]
    have h₁ : (W₁[i₁]).1 = t.1 := congrArg Sigma.fst hi₁
    have h₂ : (W₂[i₂]).1 = t.1 := congrArg Sigma.fst hi₂
    exact cast_syllable_eq hget.symm h₁ h₂
  else
    have hex₂ : t ∉ Set.range (wordStarCoset Γ W₂) := fun ⟨i₂, hi₂⟩ ↦ by
      obtain ⟨i₁, -, hcos⟩ := exists_wordStarCoset_eq_of_shuffleStep hstep.symm i₂
      exact hex₁ ⟨i₁, hcos.trans hi₂⟩
    rw [wordCosetSyllable_eq_one_of_notMem_range hex₁,
      wordCosetSyllable_eq_one_of_notMem_range hex₂]

private lemma wordCosetSyllable_eq_of_shuffleEquiv {W₁ W₂ : List (Syllable G)}
    (h : ShuffleEquiv Γ W₁ W₂) (hW₁ : IsReducedWord Γ W₁) (t : StarCoset Γ G) :
    wordCosetSyllable Γ W₁ t = wordCosetSyllable Γ W₂ t := by
  rw [shuffleEquiv_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail hprev hstep ih =>
    exact ih.trans (wordCosetSyllable_eq_of_shuffleStep hstep
      (((shuffleEquiv_iff_reflTransGen.mpr hprev).isReducedWord_iff).mp hW₁) t)

/-- Local syllable coordinate $\sigma_t(g) \in G_{t.1}$ of `g : Γ.GraphProduct G` at a star-coset
`t : StarCoset Γ G`, returning the unique reduced-word syllable positioned at `t` if one exists
and `1` otherwise. -/
noncomputable def cosetSyllable (g : Γ.GraphProduct G) (t : StarCoset Γ G) : G t.1 :=
  Quotient.lift (fun W : ReducedWord Γ G ↦ wordCosetSyllable Γ W.1 t)
    (fun W₁ _ h ↦ wordCosetSyllable_eq_of_shuffleEquiv h W₁.2 t)
    ((reducedQuotientEquiv Γ G).symm g)

private lemma starCoset_snd_eq_of_eq {v : V} {q₁ q₂ : (Γ.GraphProduct G) ⧸ starSubgroup Γ G v}
    (h : (⟨v, q₁⟩ : StarCoset Γ G) = ⟨v, q₂⟩) : q₁ = q₂ :=
  eq_of_heq (Sigma.mk.inj h).2

private lemma cosetSyllable_mk_congr (g : Γ.GraphProduct G) {v : V}
    {q₁ q₂ : (Γ.GraphProduct G) ⧸ starSubgroup Γ G v} (hq : q₁ = q₂) :
    cosetSyllable g ⟨v, q₁⟩ = cosetSyllable g ⟨v, q₂⟩ := by subst hq; rfl

private lemma cosetSyllable_one_smul (g : Γ.GraphProduct G) (t : StarCoset Γ G) :
    cosetSyllable g ((1 : Γ.GraphProduct G) • t) = cosetSyllable g t :=
  cosetSyllable_mk_congr g (one_smul _ t.2)

/-- On a reduced syllable word `W`, `cosetSyllable (evalWord Γ W)` at `wordStarCoset Γ W i`
recovers the `i`-th syllable `(W[i]).2.1`. -/
@[simp, grind =] theorem cosetSyllable_evalWord_wordStarCoset_of_isReducedWord
    {W : List (Syllable G)} (hW : IsReducedWord Γ W) (i : Fin W.length) :
    cosetSyllable (evalWord Γ W) (wordStarCoset Γ W i) = (W[i]).2.1 := by
  change Quotient.lift _ _ ((reducedQuotientEquiv Γ G).symm (evalWord Γ W)) = (W[i]).2.1
  rw [reducedQuotientEquiv_symm_evalWord hW]
  exact wordCosetSyllable_eq_of_wordStarCoset_eq hW rfl

private lemma cosetSyllable_evalWord_eq_one_of_notMem_range_of_isReducedWord {W : List (Syllable G)}
    (hW : IsReducedWord Γ W) {t : StarCoset Γ G} (ht : t ∉ Set.range (wordStarCoset Γ W)) :
    cosetSyllable (evalWord Γ W) t = 1 := by
  change Quotient.lift _ _ ((reducedQuotientEquiv Γ G).symm (evalWord Γ W)) = 1
  rw [reducedQuotientEquiv_symm_evalWord hW]
  exact wordCosetSyllable_eq_one_of_notMem_range ht

/-- At `g = 1`, `cosetSyllable 1 t` equals `1` for every `t : StarCoset Γ G`. -/
@[simp, grind =] theorem cosetSyllable_one (t : StarCoset Γ G) :
    cosetSyllable (1 : Γ.GraphProduct G) t = 1 := by
  rw [← evalWord_nil Γ]
  exact cosetSyllable_evalWord_eq_one_of_notMem_range_of_isReducedWord (isReducedWord_nil Γ)
    (by rintro ⟨i, -⟩; exact Fin.elim0 i)

/-- Support identity for `cosetSyllable` on the evaluation of a reduced syllable word `W`. -/
theorem support_cosetSyllable_evalWord_of_isReducedWord {W : List (Syllable G)}
    (hW : IsReducedWord Γ W) :
    {t : StarCoset Γ G | cosetSyllable (evalWord Γ W) t ≠ 1} = Set.range (wordStarCoset Γ W) := by
  ext t; refine ⟨fun hne ↦ ?_, ?_⟩
  · by_contra hnot
    exact hne (cosetSyllable_evalWord_eq_one_of_notMem_range_of_isReducedWord hW hnot)
  · rintro ⟨i, rfl⟩
    rw [Set.mem_ofPred_eq, cosetSyllable_evalWord_wordStarCoset_of_isReducedWord hW i]
    exact (W[i]).2.2

/-- For every `g : Γ.GraphProduct G`, only finitely many star-cosets `t : StarCoset Γ G` have
`cosetSyllable g t ≠ 1`. -/
theorem finite_support_cosetSyllable (g : Γ.GraphProduct G) :
    {t : StarCoset Γ G | cosetSyllable g t ≠ 1}.Finite := by
  obtain ⟨W, hW, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) g
  rw [support_cosetSyllable_evalWord_of_isReducedWord hW]
  exact Set.finite_range (wordStarCoset Γ W)

/-- The cardinality of the star-coset support `{t | cosetSyllable g t ≠ 1}` equals
`syllableLength g`. -/
theorem ncard_support_cosetSyllable (g : Γ.GraphProduct G) :
    {t : StarCoset Γ G | cosetSyllable g t ≠ 1}.ncard = syllableLength g := by
  obtain ⟨W, hW, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) g
  rw [support_cosetSyllable_evalWord_of_isReducedWord hW,
    syllableLength_evalWord_of_isReducedWord hW,
    Set.ncard_range_of_injective (wordStarCoset_injective_of_isReducedWord hW), Nat.card_fin]

private lemma cosetSyllable_of_mul_baseStarCoset_of_noHead {v : V} (x : G v)
    {Z : List (Syllable G)} (hZ : IsReducedWord Γ Z)
    (hno : ¬ ∃ (t : Syllable G) (U : List (Syllable G)), t.1 = v ∧ ShuffleEquiv Γ Z (t :: U)) :
    cosetSyllable (of Γ G v x * evalWord Γ Z) (baseStarCoset Γ G v) =
      x * cosetSyllable (evalWord Γ Z) (baseStarCoset Γ G v) := by
  have hz1 : cosetSyllable (evalWord Γ Z) (baseStarCoset Γ G v) = 1 :=
    cosetSyllable_evalWord_eq_one_of_notMem_range_of_isReducedWord hZ
      (baseStarCoset_notMem_range_wordStarCoset_of_noHead hZ hno)
  classical
  if hx : x = 1 then rw [hx, map_one, one_mul, one_mul]
  else
    let s : Syllable G := ⟨v, ⟨x, hx⟩⟩
    have hsZ : IsReducedWord Γ (s :: Z) :=
      isReducedWord_cons_iff_not_exists_shuffleEquiv.mpr ⟨hZ, hno⟩
    have hq : (baseStarCoset Γ G v).2 = (wordStarCoset Γ (s :: Z) 0).2 :=
      starCoset_snd_eq_of_eq (wordStarCoset_cons_zero (Γ := Γ) s Z).symm
    rw [hz1, mul_one, ← evalWord_cons Γ s Z]
    exact (cosetSyllable_mk_congr (evalWord Γ (s :: Z)) hq).trans
      (cosetSyllable_evalWord_wordStarCoset_of_isReducedWord hsZ 0)

private lemma cosetSyllable_of_mul_of_ne_baseStarCoset_of_noHead {v : V} (x : G v)
    {Z : List (Syllable G)} (hZ : IsReducedWord Γ Z)
    (hno : ¬ ∃ (t : Syllable G) (U : List (Syllable G)), t.1 = v ∧ ShuffleEquiv Γ Z (t :: U))
    {t : StarCoset Γ G} (ht : t ≠ baseStarCoset Γ G v) :
    cosetSyllable (of Γ G v x * evalWord Γ Z) t =
      cosetSyllable (evalWord Γ Z) ((of Γ G v x)⁻¹ • t) := by
  classical
  if hx : x = 1 then rw [hx, map_one, one_mul, inv_one, cosetSyllable_one_smul]
  else
    let s : Syllable G := ⟨v, ⟨x, hx⟩⟩
    have hsZ : IsReducedWord Γ (s :: Z) :=
      isReducedWord_cons_iff_not_exists_shuffleEquiv.mpr ⟨hZ, hno⟩
    rw [← evalWord_cons Γ s Z]
    if hmem : (of Γ G v x)⁻¹ • t ∈ Set.range (wordStarCoset Γ Z) then
      obtain ⟨i, hi⟩ := hmem
      have hi' : wordStarCoset Γ (s :: Z) i.succ = t := by
        rw [wordStarCoset_cons_succ]
        simpa [s, smul_inv_smul] using congrArg (of Γ G v x • ·) hi
      change Quotient.lift _ _ ((reducedQuotientEquiv Γ G).symm (evalWord Γ (s :: Z))) =
        Quotient.lift _ _ ((reducedQuotientEquiv Γ G).symm (evalWord Γ Z))
      rw [reducedQuotientEquiv_symm_evalWord hsZ, reducedQuotientEquiv_symm_evalWord hZ]
      simp only [Quotient.lift_mk]
      rw [wordCosetSyllable_eq_of_wordStarCoset_eq hsZ hi',
        wordCosetSyllable_eq_of_wordStarCoset_eq hZ hi]
      have h₁ : ((s :: Z)[i.succ]).1 = t.1 := congrArg Sigma.fst hi'
      have h₂ : (Z[i]).1 = t.1 := congrArg Sigma.fst hi
      exact cast_syllable_eq (by simp) h₁ h₂
    else
      have hmem' : t ∉ Set.range (wordStarCoset Γ (s :: Z)) := by
        rintro ⟨j, hj⟩
        cases j using Fin.cases with
        | zero => rw [wordStarCoset_cons_zero] at hj; exact ht hj.symm
        | succ i =>
          refine hmem ⟨i, ?_⟩; rw [wordStarCoset_cons_succ] at hj
          simpa [s, inv_smul_smul] using congrArg ((of Γ G v x)⁻¹ • ·) hj
      rw [cosetSyllable_evalWord_eq_one_of_notMem_range_of_isReducedWord hsZ hmem',
        cosetSyllable_evalWord_eq_one_of_notMem_range_of_isReducedWord hZ hmem]

/-- Left multiplication by `of Γ G v x` multiplies `cosetSyllable` at `baseStarCoset Γ G v` on the
left by `x`. -/
@[simp, grind =] theorem cosetSyllable_of_mul_baseStarCoset (v : V) (x : G v)
    (g : Γ.GraphProduct G) :
    cosetSyllable (of Γ G v x * g) (baseStarCoset Γ G v) =
      x * cosetSyllable g (baseStarCoset Γ G v) := by
  obtain ⟨W, hW, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) g; classical
  if hex : ∃ (s' : Syllable G) (Z : List (Syllable G)), s'.1 = v ∧ ShuffleEquiv Γ W (s' :: Z) then
    obtain ⟨⟨v', y, hy⟩, Z, hv', hsh⟩ := hex
    have hvv' : v = v' := hv'.symm; subst hvv'
    obtain ⟨hZ, hnoZ⟩ := isReducedWord_cons_iff_not_exists_shuffleEquiv.mp
      ((hsh.isReducedWord_iff).mp hW)
    rw [hsh.evalWord_eq, evalWord_cons, ← mul_assoc, ← map_mul,
      cosetSyllable_of_mul_baseStarCoset_of_noHead (x * y) hZ hnoZ,
      cosetSyllable_of_mul_baseStarCoset_of_noHead y hZ hnoZ, mul_assoc]
  else
    exact cosetSyllable_of_mul_baseStarCoset_of_noHead x hW hex

/-- Left multiplication by `of Γ G v x` shifts `cosetSyllable` by `(of Γ G v x)⁻¹ • t` at every
star-coset `t ≠ baseStarCoset Γ G v`. -/
theorem cosetSyllable_of_mul_of_ne_baseStarCoset {v : V} (x : G v) (g : Γ.GraphProduct G)
    {t : StarCoset Γ G} (ht : t ≠ baseStarCoset Γ G v) :
    cosetSyllable (of Γ G v x * g) t = cosetSyllable g ((of Γ G v x)⁻¹ • t) := by
  obtain ⟨W, hW, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) g; classical
  if hex : ∃ (s' : Syllable G) (Z : List (Syllable G)), s'.1 = v ∧ ShuffleEquiv Γ W (s' :: Z) then
    obtain ⟨⟨v', y, hy⟩, Z, hv', hsh⟩ := hex
    have hvv' : v = v' := hv'.symm; subst hvv'
    obtain ⟨hZ, hnoZ⟩ := isReducedWord_cons_iff_not_exists_shuffleEquiv.mp
      ((hsh.isReducedWord_iff).mp hW)
    have ht' : (of Γ G v x)⁻¹ • t ≠ baseStarCoset Γ G v := fun heq ↦
      ht (by simpa [smul_inv_smul] using congrArg (of Γ G v x • ·) heq)
    rw [hsh.evalWord_eq, evalWord_cons, ← mul_assoc, ← map_mul,
      cosetSyllable_of_mul_of_ne_baseStarCoset_of_noHead (x * y) hZ hnoZ ht,
      cosetSyllable_of_mul_of_ne_baseStarCoset_of_noHead y hZ hnoZ ht']
    exact cosetSyllable_mk_congr (evalWord Γ Z) (by simp [map_mul, mul_inv_rev, mul_smul])
  else
    exact cosetSyllable_of_mul_of_ne_baseStarCoset_of_noHead x hW hex ht

/-- Evaluating `cosetSyllable (of Γ G v x)` at `baseStarCoset Γ G v` yields `x`. -/
@[simp, grind =] theorem cosetSyllable_of_baseStarCoset (v : V) (x : G v) :
    cosetSyllable (of Γ G v x) (baseStarCoset Γ G v) = x := by
  simpa using cosetSyllable_of_mul_baseStarCoset v x 1

/-- Evaluating `cosetSyllable (of Γ G v x)` at any `t ≠ baseStarCoset Γ G v` yields `1`. -/
theorem cosetSyllable_of_eq_one_of_ne_baseStarCoset {v : V} (x : G v) {t : StarCoset Γ G}
    (ht : t ≠ baseStarCoset Γ G v) : cosetSyllable (of Γ G v x) t = 1 := by
  simpa using cosetSyllable_of_mul_of_ne_baseStarCoset x 1 ht

/-- For any syllable word `W` (not necessarily reduced), `cosetSyllable (evalWord Γ W) t = 1`
outside `Set.range (wordStarCoset Γ W)`. -/
theorem cosetSyllable_evalWord_eq_one_of_notMem_range {W : List (Syllable G)} {t : StarCoset Γ G}
    (ht : t ∉ Set.range (wordStarCoset Γ W)) : cosetSyllable (evalWord Γ W) t = 1 := by
  induction W generalizing t with
  | nil => simp
  | cons s U ih =>
    have ht_ne : t ≠ baseStarCoset Γ G s.1 := fun heq ↦
      ht ⟨0, heq ▸ wordStarCoset_cons_zero s U⟩
    rw [evalWord_cons, cosetSyllable_of_mul_of_ne_baseStarCoset s.2.1 (evalWord Γ U) ht_ne]
    refine ih fun ⟨i, hi⟩ ↦ ht ⟨i.succ, ?_⟩
    rw [wordStarCoset_cons_succ]
    simpa [smul_inv_smul] using congrArg (of Γ G s.1 s.2.1 • ·) hi

/-- Equivariant equality law: left multiplication by `f` preserves agreement of `cosetSyllable`
after translating the star-coset coordinate by `f⁻¹`. -/
theorem cosetSyllable_mul_eq_iff (f g h : Γ.GraphProduct G) (t : StarCoset Γ G) :
    cosetSyllable (f * g) t = cosetSyllable (f * h) t ↔
      cosetSyllable g (f⁻¹ • t) = cosetSyllable h (f⁻¹ • t) := by
  induction f using induction_left generalizing t with
  | one => rw [one_mul, one_mul, inv_one, cosetSyllable_one_smul, cosetSyllable_one_smul]
  | mul_of v x y ih =>
    rw [mul_assoc, mul_assoc, mul_inv_rev, mul_smul, ← ih ((of Γ G v x)⁻¹ • t)]; classical
    if ht : t = baseStarCoset Γ G v then
      subst ht
      have hfix : ((of Γ G v x)⁻¹ • baseStarCoset Γ G v).2 = (baseStarCoset Γ G v).2 :=
        starCoset_snd_eq_of_eq (by rw [← map_inv]; exact of_smul_baseStarCoset (Γ := Γ) v x⁻¹)
      rw [cosetSyllable_of_mul_baseStarCoset, cosetSyllable_of_mul_baseStarCoset, mul_right_inj,
        cosetSyllable_mk_congr (y * g) hfix, cosetSyllable_mk_congr (y * h) hfix]; rfl
    else
      rw [cosetSyllable_of_mul_of_ne_baseStarCoset x (y * g) ht,
        cosetSyllable_of_mul_of_ne_baseStarCoset x (y * h) ht]

end StarCosetAndSyllable

/-! ### Reckwerdt's Wallspace and Conditional Negative Definiteness of Reduced Distance -/

section ReckwerdtWallspace

variable {V : Type*} {Γ : SimpleGraph V} {G : V → Type*} [∀ v, Group (G v)]

/-- Reckwerdt's indexed wallspace on `Γ.GraphProduct G`, indexed by `Σ t : StarCoset Γ G, G t.1`
with walls partitioning `Γ.GraphProduct G` according to whether `cosetSyllable g t = a`. -/
@[expose] def reckwerdtWallspace (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] :
    Wallspace.IndexedWallspace (Γ.GraphProduct G) (Σ t : StarCoset Γ G, G t.1) where
  wall ω := ⟨{g | cosetSyllable g ω.1 = ω.2}, {g | cosetSyllable g ω.1 ≠ ω.2}⟩

/-- Definitional unfolding of `reckwerdtWallspace Γ G`. -/
theorem reckwerdtWallspace_def (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] :
    reckwerdtWallspace Γ G =
      { wall := fun ω ↦ ⟨{g | cosetSyllable g ω.1 = ω.2}, {g | cosetSyllable g ω.1 ≠ ω.2}⟩ } :=
  rfl

/-- Left halfspace of `(reckwerdtWallspace Γ G).wall ω`. -/
@[simp, grind =] theorem reckwerdtWallspace_wall_left (ω : Σ t : StarCoset Γ G, G t.1) :
    ((reckwerdtWallspace Γ G).wall ω).left = {g | cosetSyllable g ω.1 = ω.2} := rfl

/-- Right halfspace of `(reckwerdtWallspace Γ G).wall ω`. -/
@[simp, grind =] theorem reckwerdtWallspace_wall_right (ω : Σ t : StarCoset Γ G, G t.1) :
    ((reckwerdtWallspace Γ G).wall ω).right = {g | cosetSyllable g ω.1 ≠ ω.2} := rfl

/-- Every wall in `reckwerdtWallspace Γ G` is a genuine two-block partition of `Γ.GraphProduct G`.
-/
theorem isGenuinePartition_reckwerdtWallspace (ω : Σ t : StarCoset Γ G, G t.1) :
    ((reckwerdtWallspace Γ G).wall ω).IsGenuinePartition := by
  classical
  exact Wallspace.HalfspacePair.isGenuinePartition_iff.mpr
    ⟨by ext g; simp [em], Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂ h₁⟩

/-- For any `g, h : Γ.GraphProduct G`, `cosetSyllable g` and `cosetSyllable h` disagree on only
finitely many star-cosets. -/
theorem finite_diff_cosetSyllable (g h : Γ.GraphProduct G) :
    {t : StarCoset Γ G | cosetSyllable g t ≠ cosetSyllable h t}.Finite := by
  refine ((finite_support_cosetSyllable g).union (finite_support_cosetSyllable h)).subset
    fun t ht ↦ ?_
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, Classical.not_not] at hnot
  exact ht (hnot.1.trans hnot.2.symm)

private lemma separatesPoints_reckwerdtWallspace_eq_union (g h : Γ.GraphProduct G) :
    {ω : Σ t : StarCoset Γ G, G t.1 |
        ((reckwerdtWallspace Γ G).wall ω).SeparatesPoints g h} =
      (fun t : StarCoset Γ G ↦ (⟨t, cosetSyllable g t⟩ : Σ t : StarCoset Γ G, G t.1)) ''
          {t | cosetSyllable g t ≠ cosetSyllable h t} ∪
        (fun t : StarCoset Γ G ↦ (⟨t, cosetSyllable h t⟩ : Σ t : StarCoset Γ G, G t.1)) ''
          {t | cosetSyllable g t ≠ cosetSyllable h t} := by
  ext ⟨t, a⟩
  simp only [Wallspace.HalfspacePair.separatesPoints_iff,
    Wallspace.HalfspacePair.mem_openLeft_iff, Wallspace.HalfspacePair.mem_openRight_iff,
    reckwerdtWallspace_wall_left, reckwerdtWallspace_wall_right, Set.mem_ofPred_eq,
    Classical.not_not, Set.mem_union, Set.mem_image, Sigma.mk.inj_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨rfl, hne⟩ | ⟨hne, rfl⟩)
    · exact Or.inl ⟨t, Ne.symm hne, rfl, HEq.rfl⟩
    · exact Or.inr ⟨t, hne, rfl, HEq.rfl⟩
  · rintro (⟨t', ht', rfl, ha⟩ | ⟨t', ht', rfl, ha⟩) <;> cases eq_of_heq ha
    · exact Or.inl ⟨rfl, ht'.symm⟩
    · exact Or.inr ⟨ht', rfl⟩

/-- `reckwerdtWallspace Γ G` satisfies all axioms of a space with walls on `Γ.GraphProduct G`. -/
theorem isWallspace_reckwerdtWallspace : (reckwerdtWallspace Γ G).IsWallspace := by
  refine Wallspace.IndexedWallspace.isWallspace_iff.mpr ⟨fun ω ↦
    (isGenuinePartition_reckwerdtWallspace ω).isWall, fun g h ↦ ?_, fun g ↦ ?_⟩
  · rw [separatesPoints_reckwerdtWallspace_eq_union]
    exact ((finite_diff_cosetSyllable g h).image _).union ((finite_diff_cosetSyllable g h).image _)
  · exact Set.finite_empty.subset fun ω hω ↦
      ((isGenuinePartition_reckwerdtWallspace ω).not_betwixtsPoint g hω).elim

/-- The number of star-cosets at which `cosetSyllable g` and `cosetSyllable h` differ equals
`syllableLength (h⁻¹ * g)`. -/
theorem ncard_diff_cosetSyllable (g h : Γ.GraphProduct G) :
    {t : StarCoset Γ G | cosetSyllable g t ≠ cosetSyllable h t}.ncard =
      syllableLength (h⁻¹ * g) := by
  have himg : {t : StarCoset Γ G | cosetSyllable g t ≠ cosetSyllable h t} =
      (MulAction.toPerm h) '' {u : StarCoset Γ G | cosetSyllable (h⁻¹ * g) u ≠ 1} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_image, MulAction.toPerm_apply]
    refine ⟨fun hne ↦ ⟨h⁻¹ • t, fun heq ↦ hne ?_, smul_inv_smul h t⟩, ?_⟩
    · have hmul : cosetSyllable (h * (h⁻¹ * g)) t = cosetSyllable (h * 1) t :=
        (cosetSyllable_mul_eq_iff h (h⁻¹ * g) 1 t).mpr (by simpa using heq)
      simpa [mul_inv_cancel_left] using hmul
    · rintro ⟨u, hu, rfl⟩ heq; apply hu
      have hmul : cosetSyllable (h * (h⁻¹ * g)) (h • u) = cosetSyllable (h * 1) (h • u) := by
        simpa [mul_inv_cancel_left] using heq
      have hinv := (cosetSyllable_mul_eq_iff h (h⁻¹ * g) 1 (h • u)).mp hmul
      rwa [inv_smul_smul, cosetSyllable_one] at hinv
  rw [himg, Set.ncard_image_of_injective _ (MulAction.toPerm h).injective,
    ncard_support_cosetSyllable]

/-- **Reckwerdt's Wall-Separation Identity**: the number of walls in `reckwerdtWallspace Γ G`
separating `g` and `h` equals `2 * syllableLength (h⁻¹ * g)`. -/
theorem wallSeparationCount_reckwerdtWallspace (g h : Γ.GraphProduct G) :
    Wallspace.wallSeparationCount (reckwerdtWallspace Γ G) g h =
      2 * syllableLength (h⁻¹ * g) := by
  let D : Set (StarCoset Γ G) := {t | cosetSyllable g t ≠ cosetSyllable h t}
  let f₁ : StarCoset Γ G → Σ t : StarCoset Γ G, G t.1 := fun t ↦ ⟨t, cosetSyllable g t⟩
  let f₂ : StarCoset Γ G → Σ t : StarCoset Γ G, G t.1 := fun t ↦ ⟨t, cosetSyllable h t⟩
  have hf₁ : Function.Injective f₁ := fun _ _ heq ↦ congrArg Sigma.fst heq
  have hf₂ : Function.Injective f₂ := fun _ _ heq ↦ congrArg Sigma.fst heq
  have hD : D.Finite := finite_diff_cosetSyllable g h
  have hdisj : Disjoint (f₁ '' D) (f₂ '' D) := Set.disjoint_left.mpr <| by
    rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, _, heq⟩
    obtain ⟨rfl, ha⟩ := Sigma.mk.inj_iff.mp heq; exact ht₁ (eq_of_heq ha).symm
  rw [Wallspace.wallSeparationCount_def, separatesPoints_reckwerdtWallspace_eq_union,
    Set.ncard_union_eq hdisj (hD.image f₁) (hD.image f₂),
    Set.ncard_image_of_injective D hf₁, Set.ncard_image_of_injective D hf₂, ← two_mul,
    ncard_diff_cosetSyllable]

/-- Real-valued form of Reckwerdt's wall-separation identity:
`(Wallspace.wallSeparationCount (reckwerdtWallspace Γ G) g h : ℝ) = 2 * reducedDist g h`. -/
theorem wallSeparationCount_reckwerdtWallspace_real (g h : Γ.GraphProduct G) :
    (Wallspace.wallSeparationCount (reckwerdtWallspace Γ G) g h : ℝ) = 2 * reducedDist g h := by
  rw [wallSeparationCount_reckwerdtWallspace, Nat.cast_mul, Nat.cast_ofNat, reducedDist_def,
    reducedLength_def]

/-- The reduced distance `reducedDist` on `Γ.GraphProduct G` is conditionally negative definite. -/
theorem isConditionallyNegDef_reducedDist :
    TauCeti.IsConditionallyNegDef (reducedDist (Γ := Γ) (G := G)) := by
  have hwall := Wallspace.isConditionallyNegDef_wallSeparationCount
    (isWallspace_reckwerdtWallspace (Γ := Γ) (G := G))
    (isGenuinePartition_reckwerdtWallspace (Γ := Γ) (G := G))
  refine (hwall.smul (by positivity : (0 : ℝ) ≤ 1 / 2)).congr fun g h ↦ ?_
  rw [wallSeparationCount_reckwerdtWallspace_real]; ring

/-- The left-invariant kernel `(g, h) ↦ reducedLength (h⁻¹ * g)` on `Γ.GraphProduct G` is
conditionally negative definite. -/
theorem isConditionallyNegDef_reducedLength_inv_mul :
    TauCeti.IsConditionallyNegDef (fun g h : Γ.GraphProduct G ↦ reducedLength (h⁻¹ * g)) :=
  isConditionallyNegDef_reducedDist (Γ := Γ) (G := G)

end ReckwerdtWallspace

end Papers.arxiv_2602_03568
