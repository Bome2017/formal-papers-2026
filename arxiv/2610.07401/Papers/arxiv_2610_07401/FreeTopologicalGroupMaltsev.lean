module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkady Leiderman, Evgenii Reznichenko, and
   Ol'ga Sipacheva, "$\varkappa$-Fréchet--Urysohn and Baire subgroups of free topological
   groups", arXiv:2610.07401, https://arxiv.org/abs/2610.07401 (2026). Original paper copyright
   (c) 2026 Arkady Leiderman, Evgenii Reznichenko, and Ol'ga Sipacheva, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2610_07401.AbsorbingFamilies
public import Papers.arxiv_2610_07401.FreeTopologicalGroup

import Mathlib.Topology.Compactification.StoneCech

/-!
# Mal'tsev's Inductive Limit Theorem and Word-Ball Absorption in Free Topological Groups

This module proves compactness of the word balls $F_n^{\mathscr{V}}(K)$ and Mal'tsev's inductive
limit theorem (`[Maltsev1957, Lemma in Section 5]`) for free topological groups
$F^{\mathscr{V}}(K)$ over compact Hausdorff spaces `K`, and deduces Theorem 5.1: for any full
variety $\mathscr{V}$ and any Tychonoff space `X`, each
word ball $F_n^{\mathscr{V}}(X)$ is closed in $F^{\mathscr{V}}(X)$ and the family
$\{F_n^{\mathscr{V}}(X) : n \in \mathbb{N}\}$ absorbs convergent sequences in
$F^{\mathscr{V}}(X)$, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_07401.FreeTopologicalGroup.wordBall`: the `n`-th word ball
  $F_n^{\mathscr{V}}(X)$ viewed as a subset of `FreeTopologicalGroup V X`.
* `Papers.arxiv_2610_07401.FreeTopologicalGroup.isCompact_wordBall`: for any compact space `K`
  and `n : ℕ`, the word ball `wordBall V K n` is compact in `FreeTopologicalGroup V K`.
* `Papers.arxiv_2610_07401.FreeTopologicalGroup.isInductiveLimitOf_wordBall`: Mal'tsev's
  inductive limit theorem (`[Maltsev1957, Lemma in Section 5]`), showing that for any nontrivial
  variety `V` and compact Hausdorff space `K`, `FreeTopologicalGroup V K` carries the inductive
  limit topology with respect to `wordBall V K`.
* `Papers.arxiv_2610_07401.FreeTopologicalGroup.isClosed_wordBall`,
  `Papers.arxiv_2610_07401.FreeTopologicalGroup.absorbsConvergentSequences_wordBall`
  (Theorem 5.1): for any nontrivial variety `V` and Tychonoff space
  `X`, each word ball $F_n^{\mathscr{V}}(X)$ is closed in $F^{\mathscr{V}}(X)$ and the family
  $\{F_n^{\mathscr{V}}(X) : n \in \mathbb{N}\}$ absorbs convergent sequences in
  $F^{\mathscr{V}}(X)$.

## Source correspondence

* `GR-ArX.tex` (`arXiv:2610.07401`), Section 5:
  - Lines 685–689 (compactness of $F_n^{\mathscr{V}}(K)$ and Mal'tsev's inductive limit theorem
    `[Maltsev1957, Lemma in Section 5]`):
    `FreeTopologicalGroup.isCompact_wordBall`, `FreeTopologicalGroup.isInductiveLimitOf_wordBall`.
  - Theorem 5.1 (`\label{new_old_theorem}`, lines 669–695):
    `FreeTopologicalGroup.isClosed_wordBall`,
    `FreeTopologicalGroup.absorbsConvergentSequences_wordBall`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

open Filter Set Topology PaperLib

namespace Papers.arxiv_2610_07401.FreeTopologicalGroup

section MaltsevInductiveLimit

/-- The `n`-th word ball $F_n^{\mathscr{V}}(X)$ viewed as a subset of
`FreeTopologicalGroup V X`. -/
def wordBall (V : Group.Variety) (X : Type u) [TopologicalSpace X] (n : ℕ) :
    Set (FreeTopologicalGroup V X) :=
  VarietyFreeGroup.wordBall V X n

private def evalPaddedLetterTop (V : Group.Variety) (K : Type u) [TopologicalSpace K]
    (s : K ⊕ Unit ⊕ K) : FreeTopologicalGroup V K :=
  VarietyFreeGroup.evalPaddedLetter V (X := K) s

private def evalPaddedTupleTop (V : Group.Variety) (K : Type u) [TopologicalSpace K]
    {m : ℕ} (w : Fin m → K ⊕ Unit ⊕ K) : FreeTopologicalGroup V K :=
  VarietyFreeGroup.evalPaddedTuple V (X := K) w

/-- For any compact space `K` and `n : ℕ`, the word ball $F_n^{\mathscr{V}}(K)$ is compact in
`FreeTopologicalGroup V K` as the continuous image of `(K ⊕ Unit ⊕ K)^n`. -/
theorem isCompact_wordBall (V : Group.Variety) (K : Type u)
    [TopologicalSpace K] [CompactSpace K] (n : ℕ) :
    IsCompact (wordBall V K n) := by
  have hrange : wordBall V K n = Set.range (evalPaddedTupleTop V K (m := n)) :=
    (VarietyFreeGroup.range_evalPaddedTuple_eq_wordBall V K n).symm
  rw [hrange]
  have hevalLetter : Continuous (evalPaddedLetterTop V K) :=
    continuous_sum_dom.mpr ⟨continuous_of V K,
      continuous_sum_dom.mpr ⟨continuous_const, (continuous_of V K).inv⟩⟩
  let rec hevalTuple : ∀ m : ℕ, Continuous (evalPaddedTupleTop V K (m := m))
    | 0 => continuous_const
    | m + 1 => by
      have hfun : evalPaddedTupleTop V K (m := m + 1) =
          fun w ↦ evalPaddedLetterTop V K (w 0) * evalPaddedTupleTop V K (w ∘ Fin.succ) :=
        funext fun w ↦ VarietyFreeGroup.evalPaddedTuple_succ V w
      rw [hfun]
      exact (hevalLetter.comp (continuous_apply 0)).mul
        ((hevalTuple m).comp (continuous_pi fun i ↦ continuous_apply (Fin.succ i)))
  exact isCompact_range (hevalTuple n)

private lemma exists_isOpen_between_of_isCompact {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {C O : Set Y} (hC : IsCompact C) (hO : IsOpen O)
    (hCO : C ⊆ O) :
    ∃ U : Set Y, IsOpen U ∧ C ⊆ U ∧ closure U ⊆ O := by
  have hdisj : Disjoint C Oᶜ := Set.disjoint_compl_right_iff_subset.mpr hCO
  obtain ⟨U, E, hU, hE, hCU, hOE, hUE⟩ :=
    normal_separation hC.isClosed hO.isClosed_compl hdisj
  refine ⟨U, hU, hCU, ?_⟩
  have hsub : U ⊆ Eᶜ := Set.disjoint_left.mp hUE
  have hcl : closure U ⊆ Eᶜ := hE.isClosed_compl.closure_subset_iff.mpr hsub
  exact hcl.trans (Set.compl_subset_comm.mp hOE)

private lemma closure_image_val_eq {G : Type*} [TopologicalSpace G] {B : Set G}
    (hB : IsClosed B) (S : Set B) :
    closure ((Subtype.val : B → G) '' S) = (Subtype.val : B → G) '' closure S := by
  apply Set.Subset.antisymm
  · have hclosed : IsClosed ((Subtype.val : B → G) '' closure S) :=
      hB.isClosedMap_subtype_val _ isClosed_closure
    exact hclosed.closure_subset_iff.mpr (Set.image_mono subset_closure)
  · exact image_closure_subset_closure_image continuous_subtype_val

private structure StepState {G : Type*} [TopologicalSpace G] [Mul G] (B : ℕ → Set G)
    (W : Set G) (n₀ k : ℕ) where
  U : Set G
  V : Set G
  U_sub : U ⊆ B (n₀ + k)
  V_sub : V ⊆ B (n₀ + k)
  U_open : IsOpen ((Subtype.val : B (n₀ + k) → G) ⁻¹' U)
  V_open : IsOpen ((Subtype.val : B (n₀ + k) → G) ⁻¹' V)
  closure_mul : ∀ x ∈ closure U, ∀ y ∈ closure V, x * y ∈ W

@[instance_reducible]
private def wordBallIndTopology (V : Group.Variety) (K : Type u) [TopologicalSpace K] :
    TopologicalSpace (FreeTopologicalGroup V K) where
  IsOpen S := ∀ n : ℕ, IsOpen ((Subtype.val : wordBall V K n → FreeTopologicalGroup V K) ⁻¹' S)
  isOpen_univ _ := isOpen_univ
  isOpen_inter _ _ hS hT n := (hS n).inter (hT n)
  isOpen_sUnion 𝒮 h𝒮 n := by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun S hS ↦ h𝒮 S hS n

/-- **Mal'tsev's Inductive Limit Theorem (`[Maltsev1957, Lemma in Section 5]`)**: for any
nontrivial group variety `V` and any compact Hausdorff space `K`, the free topological group
`FreeTopologicalGroup V K` carries the inductive limit topology with respect to the increasing
sequence of compact word balls $F_n^{\mathscr{V}}(K)$. -/
theorem isInductiveLimitOf_wordBall (V : Group.Variety)
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    IsInductiveLimitOf (wordBall V K) := by
  have hB_comp : ∀ n : ℕ, IsCompact (wordBall V K n) := isCompact_wordBall V K
  have hB_closed : ∀ n : ℕ, IsClosed (wordBall V K n) := fun n ↦ (hB_comp n).isClosed
  have hB_cov : (⋃ n : ℕ, wordBall V K n) = Set.univ := VarietyFreeGroup.iUnion_wordBall_eq_univ V K
  refine ⟨hB_closed, hB_cov, fun U ↦ ⟨fun hU n ↦ hU.preimage continuous_subtype_val, ?_⟩⟩
  have hle_ind : instTopologicalSpace V K ≤ wordBallIndTopology V K := by
    refine topologicalSpace_le (V := V) (X := K) (wordBallIndTopology V K) ?_ ?_
    · refine @IsTopologicalGroup.mk (FreeTopologicalGroup V K) (wordBallIndTopology V K) _ ?_ ?_
      · refine @ContinuousMul.mk (FreeTopologicalGroup V K) (wordBallIndTopology V K) _ ?_
        rw [@continuous_iff_continuousAt (FreeTopologicalGroup V K × FreeTopologicalGroup V K)
          (FreeTopologicalGroup V K)
          (@instTopologicalSpaceProd _ _ (wordBallIndTopology V K) (wordBallIndTopology V K))
          (wordBallIndTopology V K)]
        rintro ⟨a, b⟩ W hW
        rw [@mem_nhds_iff (FreeTopologicalGroup V K) (wordBallIndTopology V K)] at hW
        rw [@Filter.mem_map, @mem_nhds_iff (FreeTopologicalGroup V K × FreeTopologicalGroup V K)
          (@instTopologicalSpaceProd _ _ (wordBallIndTopology V K) (wordBallIndTopology V K))]
        rcases hW with ⟨W₀, hW₀W, hW₀_open, habW₀⟩
        let n₀ : ℕ := max (VarietyFreeGroup.wordLength V a) (VarietyFreeGroup.wordLength V b)
        have ha₀ : a ∈ wordBall V K n₀ := by
          change VarietyFreeGroup.wordLength V a ≤ n₀
          exact le_max_left _ _
        have hb₀ : b ∈ wordBall V K n₀ := by
          change VarietyFreeGroup.wordLength V b ≤ n₀
          exact le_max_right _ _
        have hstep : ∀ (k : ℕ) (C₁ C₂ : Set (wordBall V K (n₀ + k))),
            IsCompact C₁ → IsCompact C₂ →
            (∀ x ∈ C₁, ∀ y ∈ C₂, x.1 * y.1 ∈ W₀) →
            ∃ (U' V' : Set (wordBall V K (n₀ + k))),
              IsOpen U' ∧ IsOpen V' ∧ C₁ ⊆ U' ∧ C₂ ⊆ V' ∧
              ∀ x ∈ closure U', ∀ y ∈ closure V', x.1 * y.1 ∈ W₀ := by
          intro k C₁ C₂ hC₁ hC₂ hC₁C₂
          have _ : CompactSpace (wordBall V K (n₀ + k)) :=
            isCompact_iff_compactSpace.mp (hB_comp (n₀ + k))
          let mulk : wordBall V K (n₀ + k) × wordBall V K (n₀ + k) →
              wordBall V K ((n₀ + k) + (n₀ + k)) :=
            fun p ↦ ⟨p.1.1 * p.2.1, VarietyFreeGroup.mul_mem_wordBall p.1.2 p.2.2⟩
          have hmulk_cont : Continuous mulk :=
            Continuous.subtype_mk
              ((continuous_subtype_val.comp continuous_fst).mul
                (continuous_subtype_val.comp continuous_snd)) _
          let N : Set (wordBall V K (n₀ + k) × wordBall V K (n₀ + k)) :=
            mulk ⁻¹' ((Subtype.val : wordBall V K ((n₀ + k) + (n₀ + k)) →
              FreeTopologicalGroup V K) ⁻¹' W₀)
          have hN_open : IsOpen N := (hW₀_open ((n₀ + k) + (n₀ + k))).preimage hmulk_cont
          have hC₁C₂_N : C₁ ×ˢ C₂ ⊆ N := by
            rintro ⟨x, y⟩ ⟨hx, hy⟩
            exact hC₁C₂ x hx y hy
          obtain ⟨O₁, O₂, hO₁, hO₂, hC₁O₁, hC₂O₂, hO₁O₂_N⟩ :=
            generalized_tube_lemma hC₁ hC₂ hN_open hC₁C₂_N
          obtain ⟨U', hU'_open, hC₁U', hclU'_O₁⟩ :=
            exists_isOpen_between_of_isCompact hC₁ hO₁ hC₁O₁
          obtain ⟨V', hV'_open, hC₂V', hclV'_O₂⟩ :=
            exists_isOpen_between_of_isCompact hC₂ hO₂ hC₂O₂
          refine ⟨U', V', hU'_open, hV'_open, hC₁U', hC₂V', fun x hx y hy ↦ ?_⟩
          exact hO₁O₂_N (Set.mk_mem_prod (hclU'_O₁ hx) (hclV'_O₂ hy))
        let a₀ : wordBall V K (n₀ + 0) := ⟨a, by simpa using ha₀⟩
        let b₀ : wordBall V K (n₀ + 0) := ⟨b, by simpa using hb₀⟩
        have hex0 := hstep 0 {a₀} {b₀} isCompact_singleton isCompact_singleton (by
          rintro x rfl y rfl
          exact habW₀)
        let U₀' := Classical.choose hex0
        let V₀' := Classical.choose (Classical.choose_spec hex0)
        have hspec0 := Classical.choose_spec (Classical.choose_spec hex0)
        let s₀ : StepState (wordBall V K) W₀ n₀ 0 :=
          { U := (Subtype.val : wordBall V K (n₀ + 0) → FreeTopologicalGroup V K) '' U₀'
            V := (Subtype.val : wordBall V K (n₀ + 0) → FreeTopologicalGroup V K) '' V₀'
            U_sub := by rintro _ ⟨x, _, rfl⟩; exact x.2
            V_sub := by rintro _ ⟨y, _, rfl⟩; exact y.2
            U_open := by
              rw [Set.preimage_image_eq _ Subtype.val_injective]
              exact hspec0.1
            V_open := by
              rw [Set.preimage_image_eq _ Subtype.val_injective]
              exact hspec0.2.1
            closure_mul := by
              intro x hx y hy
              rw [closure_image_val_eq (hB_closed (n₀ + 0))] at hx hy
              rcases hx with ⟨x', hx', rfl⟩
              rcases hy with ⟨y', hy', rfl⟩
              exact hspec0.2.2.2.2 x' hx' y' hy' }
        have haU₀ : a ∈ s₀.U := ⟨a₀, hspec0.2.2.1 rfl, rfl⟩
        have hbV₀ : b ∈ s₀.V := ⟨b₀, hspec0.2.2.2.1 rfl, rfl⟩
        have hnext_ex : ∀ (k : ℕ) (s : StepState (wordBall V K) W₀ n₀ k),
            ∃ s' : StepState (wordBall V K) W₀ n₀ (k + 1), s.U ⊆ s'.U ∧ s.V ⊆ s'.V := by
          intro k s
          have hclU_sub : closure s.U ⊆ wordBall V K (n₀ + (k + 1)) :=
            ((hB_closed (n₀ + k)).closure_subset_iff.mpr s.U_sub).trans
              (VarietyFreeGroup.wordBall_mono (Nat.add_le_add_left (Nat.le_succ k) n₀))
          have hclV_sub : closure s.V ⊆ wordBall V K (n₀ + (k + 1)) :=
            ((hB_closed (n₀ + k)).closure_subset_iff.mpr s.V_sub).trans
              (VarietyFreeGroup.wordBall_mono (Nat.add_le_add_left (Nat.le_succ k) n₀))
          let C₁ : Set (wordBall V K (n₀ + (k + 1))) :=
            (Subtype.val : wordBall V K (n₀ + (k + 1)) → FreeTopologicalGroup V K) ⁻¹' closure s.U
          let C₂ : Set (wordBall V K (n₀ + (k + 1))) :=
            (Subtype.val : wordBall V K (n₀ + (k + 1)) → FreeTopologicalGroup V K) ⁻¹' closure s.V
          have _ : CompactSpace (wordBall V K (n₀ + (k + 1))) :=
            isCompact_iff_compactSpace.mp (hB_comp (n₀ + (k + 1)))
          have hC₁ : IsCompact C₁ :=
            (isClosed_closure.preimage continuous_subtype_val).isCompact
          have hC₂ : IsCompact C₂ :=
            (isClosed_closure.preimage continuous_subtype_val).isCompact
          obtain ⟨U', V', hU'_open, hV'_open, hC₁U', hC₂V', hmul'⟩ :=
            hstep (k + 1) C₁ C₂ hC₁ hC₂ fun x hx y hy ↦ s.closure_mul x.1 hx y.1 hy
          refine ⟨
            { U := (Subtype.val : wordBall V K (n₀ + (k + 1)) → FreeTopologicalGroup V K) '' U'
              V := (Subtype.val : wordBall V K (n₀ + (k + 1)) → FreeTopologicalGroup V K) '' V'
              U_sub := by rintro _ ⟨x, _, rfl⟩; exact x.2
              V_sub := by rintro _ ⟨y, _, rfl⟩; exact y.2
              U_open := by
                rw [Set.preimage_image_eq _ Subtype.val_injective]
                exact hU'_open
              V_open := by
                rw [Set.preimage_image_eq _ Subtype.val_injective]
                exact hV'_open
              closure_mul := by
                intro x hx y hy
                rw [closure_image_val_eq (hB_closed (n₀ + (k + 1)))] at hx hy
                rcases hx with ⟨x', hx', rfl⟩
                rcases hy with ⟨y', hy', rfl⟩
                exact hmul' x' hx' y' hy' }, ?_, ?_⟩
          · intro x hxU
            have hx_cl : x ∈ closure s.U := subset_closure hxU
            exact ⟨⟨x, hclU_sub hx_cl⟩, hC₁U' hx_cl, rfl⟩
          · intro y hyV
            have hy_cl : y ∈ closure s.V := subset_closure hyV
            exact ⟨⟨y, hclV_sub hy_cl⟩, hC₂V' hy_cl, rfl⟩
        let seq : ∀ k : ℕ, StepState (wordBall V K) W₀ n₀ k :=
          Nat.rec s₀ fun k s ↦ Classical.choose (hnext_ex k s)
        have hseq_mono_U : ∀ {j k : ℕ}, j ≤ k → (seq j).U ⊆ (seq k).U := by
          intro j k hjk
          induction hjk with
          | refl => exact Subset.rfl
          | @step m _ ih =>
            exact ih.trans (Classical.choose_spec (hnext_ex m (seq m))).1
        have hseq_mono_V : ∀ {j k : ℕ}, j ≤ k → (seq j).V ⊆ (seq k).V := by
          intro j k hjk
          induction hjk with
          | refl => exact Subset.rfl
          | @step m _ ih =>
            exact ih.trans (Classical.choose_spec (hnext_ex m (seq m))).2
        let U_lim : Set (FreeTopologicalGroup V K) := ⋃ k : ℕ, (seq k).U
        let V_lim : Set (FreeTopologicalGroup V K) := ⋃ k : ℕ, (seq k).V
        have hU_lim_open : (wordBallIndTopology V K).IsOpen U_lim := by
          intro r
          have heq : (Subtype.val : wordBall V K r → FreeTopologicalGroup V K) ⁻¹' U_lim =
              ⋃ k : ℕ,
                (Subtype.val : wordBall V K r → FreeTopologicalGroup V K) ⁻¹' (seq (r + k)).U := by
            ext x
            simp only [U_lim, Set.mem_preimage, Set.mem_iUnion]
            refine ⟨fun ⟨k, hxk⟩ ↦ ⟨k, hseq_mono_U (Nat.le_add_left k r) hxk⟩,
              fun ⟨k, hxk⟩ ↦ ⟨r + k, hxk⟩⟩
          rw [heq]
          refine isOpen_iUnion fun k ↦ ?_
          have hsub_rk : r ≤ n₀ + (r + k) := by omega
          let ι : wordBall V K r → wordBall V K (n₀ + (r + k)) :=
            fun x ↦ ⟨x.1, VarietyFreeGroup.wordBall_mono hsub_rk x.2⟩
          have hι_cont : Continuous ι := Continuous.subtype_mk continuous_subtype_val _
          have hpre :
              (Subtype.val : wordBall V K r → FreeTopologicalGroup V K) ⁻¹' (seq (r + k)).U =
              ι ⁻¹' ((Subtype.val : wordBall V K (n₀ + (r + k)) → FreeTopologicalGroup V K) ⁻¹'
                (seq (r + k)).U) := rfl
          rw [hpre]
          exact (seq (r + k)).U_open.preimage hι_cont
        have hV_lim_open : (wordBallIndTopology V K).IsOpen V_lim := by
          intro r
          have heq : (Subtype.val : wordBall V K r → FreeTopologicalGroup V K) ⁻¹' V_lim =
              ⋃ k : ℕ,
                (Subtype.val : wordBall V K r → FreeTopologicalGroup V K) ⁻¹' (seq (r + k)).V := by
            ext x
            simp only [V_lim, Set.mem_preimage, Set.mem_iUnion]
            refine ⟨fun ⟨k, hxk⟩ ↦ ⟨k, hseq_mono_V (Nat.le_add_left k r) hxk⟩,
              fun ⟨k, hxk⟩ ↦ ⟨r + k, hxk⟩⟩
          rw [heq]
          refine isOpen_iUnion fun k ↦ ?_
          have hsub_rk : r ≤ n₀ + (r + k) := by omega
          let ι : wordBall V K r → wordBall V K (n₀ + (r + k)) :=
            fun x ↦ ⟨x.1, VarietyFreeGroup.wordBall_mono hsub_rk x.2⟩
          have hι_cont : Continuous ι := Continuous.subtype_mk continuous_subtype_val _
          have hpre :
              (Subtype.val : wordBall V K r → FreeTopologicalGroup V K) ⁻¹' (seq (r + k)).V =
              ι ⁻¹' ((Subtype.val : wordBall V K (n₀ + (r + k)) → FreeTopologicalGroup V K) ⁻¹'
                (seq (r + k)).V) := rfl
          rw [hpre]
          exact (seq (r + k)).V_open.preimage hι_cont
        refine ⟨U_lim ×ˢ V_lim, ?_, ?_, ⟨Set.mem_iUnion.mpr ⟨0, haU₀⟩,
          Set.mem_iUnion.mpr ⟨0, hbV₀⟩⟩⟩
        · rintro ⟨x, y⟩ ⟨hxU, hyV⟩
          rcases Set.mem_iUnion.mp hxU with ⟨k₁, hxk₁⟩
          rcases Set.mem_iUnion.mp hyV with ⟨k₂, hyk₂⟩
          let k := max k₁ k₂
          have hxk : x ∈ closure (seq k).U :=
            subset_closure (hseq_mono_U (le_max_left k₁ k₂) hxk₁)
          have hyk : y ∈ closure (seq k).V :=
            subset_closure (hseq_mono_V (le_max_right k₁ k₂) hyk₂)
          exact hW₀W ((seq k).closure_mul x hxk y hyk)
        · exact @IsOpen.prod _ _ (wordBallIndTopology V K) (wordBallIndTopology V K)
            U_lim V_lim hU_lim_open hV_lim_open
      · refine @ContinuousInv.mk (FreeTopologicalGroup V K) (wordBallIndTopology V K) _ ?_
        rw [@continuous_def _ _ (wordBallIndTopology V K) (wordBallIndTopology V K)]
        intro S hS n
        let invBn : wordBall V K n → wordBall V K n :=
          fun x ↦ ⟨x.1⁻¹, VarietyFreeGroup.inv_mem_wordBall_iff.mpr x.2⟩
        have hinv_cont : Continuous invBn :=
          Continuous.subtype_mk (continuous_inv.comp continuous_subtype_val) _
        have hpre : (Subtype.val : wordBall V K n → FreeTopologicalGroup V K) ⁻¹' (Inv.inv ⁻¹' S) =
            invBn ⁻¹' ((Subtype.val : wordBall V K n → FreeTopologicalGroup V K) ⁻¹' S) := rfl
        rw [hpre]
        exact (hS n).preimage hinv_cont
    · rw [@continuous_def K (FreeTopologicalGroup V K) _ (wordBallIndTopology V K)]
      intro S hS
      let of₁ : K → wordBall V K 1 :=
        fun x ↦ ⟨of V x, VarietyFreeGroup.of_mem_wordBall_one V x⟩
      have hof₁_cont : Continuous of₁ := Continuous.subtype_mk (continuous_of V K) _
      have hpre : (of V : K → FreeTopologicalGroup V K) ⁻¹' S =
          of₁ ⁻¹' ((Subtype.val : wordBall V K 1 → FreeTopologicalGroup V K) ⁻¹' S) := rfl
      rw [hpre]
      exact (hS 1).preimage hof₁_cont
  exact fun hU ↦ hle_ind U hU

/-! ### Theorem 5.1: Closedness and Sequence Absorption of Word Balls -/

/-- **Theorem 5.1 (part 1)**: for any nontrivial group variety `V`,
any Tychonoff (`T35Space`) space `X`, and any `n : ℕ`, the word ball $F_n^{\mathscr{V}}(X)$ is
closed in `FreeTopologicalGroup V X`. -/
theorem isClosed_wordBall (V : Group.Variety)
    (X : Type u) [TopologicalSpace X] [T35Space X] (n : ℕ) :
    IsClosed (wordBall V X n) := by
  let ι : C(X, StoneCech X) := ⟨stoneCechUnit, continuous_stoneCechUnit⟩
  let emb : FreeTopologicalGroup V X →ₜ* FreeTopologicalGroup V (StoneCech X) :=
    map V ι
  have hpre : wordBall V X n = emb ⁻¹' wordBall V (StoneCech X) n :=
    (VarietyFreeGroup.preimage_map_wordBall_of_injective V
      isEmbedding_stoneCechUnit.injective n).symm
  rw [hpre]
  exact (isCompact_wordBall V (StoneCech X) n).isClosed.preimage emb.continuous

/-- **Theorem 5.1 (part 2)**: for any nontrivial group variety `V` and
any Tychonoff (`T35Space`) space `X`, the family $\{F_n^{\mathscr{V}}(X) : n \in \mathbb{N}\}$
absorbs convergent sequences in `FreeTopologicalGroup V X`. -/
theorem absorbsConvergentSequences_wordBall (V : Group.Variety)
    (X : Type u) [TopologicalSpace X] [T35Space X] :
    AbsorbsConvergentSequences (Set.range (wordBall V X)) := by
  let ι : C(X, StoneCech X) := ⟨stoneCechUnit, continuous_stoneCechUnit⟩
  let emb : FreeTopologicalGroup V X →ₜ* FreeTopologicalGroup V (StoneCech X) :=
    map V ι
  have habsK : AbsorbsConvergentSequences (Set.range (wordBall V (StoneCech X))) :=
    (isInductiveLimitOf_wordBall V (StoneCech X)).absorbsConvergentSequences
      (VarietyFreeGroup.monotone_wordBall V (StoneCech X))
  intro seq a hconv
  have hconvK : Tendsto (fun k ↦ emb (seq k)) atTop (𝓝 (emb a)) :=
    (emb.continuous.tendsto a).comp hconv
  obtain ⟨_, ⟨n, rfl⟩, hsub⟩ := habsK (fun k ↦ emb (seq k)) (emb a) hconvK
  refine ⟨wordBall V X n, ⟨n, rfl⟩, ?_⟩
  have hpre : wordBall V X n = emb ⁻¹' wordBall V (StoneCech X) n :=
    (VarietyFreeGroup.preimage_map_wordBall_of_injective V
      isEmbedding_stoneCechUnit.injective n).symm
  rw [hpre]
  rintro _ ⟨k, rfl⟩
  exact hsub ⟨k, rfl⟩

end MaltsevInductiveLimit

end Papers.arxiv_2610_07401.FreeTopologicalGroup
