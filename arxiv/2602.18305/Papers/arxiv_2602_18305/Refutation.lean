module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Yordzhev, "On A. V. Anisimov's
   problem for finding a polynomial algorithm checking inclusion of context-free languages in
   group languages", arXiv:2602.18305 (v1), https://arxiv.org/abs/2602.18305, DOI:
   https://doi.org/10.2298/FIL2412157Y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18305.GroupInclusion

import Mathlib.Data.Fintype.Option
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.FinCases

/-!
# Sharp Repaired Equivalences and Formal Refutations (`arXiv:2602.18305v1`)

1. Sharp repaired characterizations `theorem43_repaired_tfae_of_dyck_trivial` and
   `languageAt_subset_groupLanguage_iff_algorithm44Accepts_of_dyck_trivial` when all walks in
   $P_{1Z}$ have trivial Dyck projection, and structural obstruction
   `no_binary_rule_of_algorithm44Accepts` showing that Algorithm 4.4 accepts a reduced weak-CNF
   grammar only when it has no binary rules and a single nonterminal.
2. Constructive $F_4$ counterexample (`CounterexampleGroup`, `counterexampleVal`,
   `counterexampleGrammar`) satisfying all standing hypotheses of `arXiv:2602.18305v1`, formal
   disproofs `disproof_equation_8` (Equation (8), `Yordzhev.tex:409`),
   `disproof_theorem_4_3`, and `disproof_theorem_4_5`, and `standing_hypotheses_nonvacuous`.
-/

public section

namespace Papers.arxiv_2602_18305

open TauCeti
open RestrictedDyckMonoid

/-! ### Sharp repaired equivalence under trivial Dyck projections on $P_{1Z}$ -/

/-- In `RestrictedDyckMonoid α`, `x * y = 1` implies `rev y = x`. -/
theorem rev_eq_of_mul_eq_one {α : Type*} {x y : RestrictedDyckMonoid α}
    (h : x * y = 1) : rev y = x := by
  classical
  have haux : ∀ (n : ℕ) (w₁ w₂ : List (α ⊕ α)),
      w₁.length = n → evalWord w₁ * evalWord w₂ = 1 → rev (evalWord w₂) = evalWord w₁ := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rintro (_ | ⟨z, s⟩) w₂ rfl h1
      · rw [evalWord_nil, one_mul] at h1; rw [h1, rev_one, evalWord_nil]
      · have h1' : evalWord (z :: (s ++ w₂)) = 1 := by
          simpa [evalWord_cons, evalWord_append, mul_assoc] using h1
        obtain ⟨c, u₁, u₂, rfl, hsplit, hu₁, hu₂⟩ := exists_split_of_evalWord_cons_eq_one h1'
        have hsplit' : s ++ w₂ = u₁ ++ ((.inr c : α ⊕ α) :: u₂) := by
          simpa [List.append_assoc] using hsplit
        rcases List.append_eq_append_iff.mp hsplit' with ⟨t, rfl, rfl⟩ | ⟨t, rfl, ht⟩
        · have hst : evalWord s * evalWord t = 1 := by simpa [evalWord_append] using hu₁
          rw [evalWord_append, evalWord_cons, rev_mul, rev_mul, hu₂, rev_one, one_mul,
            ← closeGen_def, rev_closeGen,
            ih s.length (Nat.lt_succ_self _) s t rfl hst, evalWord_cons, ← openGen_def]
        · cases t with
          | nil =>
            simp only [List.nil_append] at ht
            obtain ⟨rfl, rfl⟩ := ht
            simp only [List.append_nil]
            rw [evalWord_cons, hu₂, mul_one, evalWord_cons, ← closeGen_def,
              rev_closeGen, hu₁, mul_one, ← openGen_def]
          | cons x t' =>
            simp only [List.cons_append] at ht
            obtain ⟨rfl, rfl⟩ := ht
            have ht2 : evalWord t' * evalWord w₂ = 1 := by simpa [evalWord_append] using hu₂
            have hlt : t'.length < (u₁ ++ (.inr c : α ⊕ α) :: t').length + 1 := by simp; omega
            rw [ih t'.length hlt t' w₂ rfl ht2, evalWord_cons, evalWord_append, evalWord_cons,
              hu₁, one_mul, ← openGen_def, ← closeGen_def,
              ← mul_assoc (openGen c), openGen_mul_closeGen, one_mul]
  obtain ⟨w₁, rfl⟩ := evalWord_surjective x
  obtain ⟨w₂, rfl⟩ := evalWord_surjective y
  exact haux w₁.length w₁ w₂ rfl h

private def castWalk {V : Type*} {Q : V → V → Type*} {u₁ v₁ u₂ v₂ : V}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (q : ArrowWalk Q u₁ v₁) : ArrowWalk Q u₂ v₂ :=
  hu ▸ hv ▸ q

private lemma prodLabel_castWalk {V M : Type*} [Monoid M] {Q : V → V → Type*}
    (l : TauCeti.Assignment Q M) {u₁ v₁ u₂ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (q : ArrowWalk Q u₁ v₁) :
    ArrowWalk.prodLabel l (castWalk hu hv q) = ArrowWalk.prodLabel l q := by
  subst hu; subst hv; rfl

/-- **Sharp repaired equivalence for Theorem 4.3 and Theorem 4.5**: when every
walk $\pi \in P_{1Z}$ in $H_\Gamma$ has trivial Dyck projection `evalWord (walkDyckWord π) = 1`,
$L(\Gamma, A_1) \subseteq \mathfrak{L}(G)$ is equivalent to `algorithm44Accepts val g eV`. -/
theorem languageAt_subset_groupLanguage_iff_algorithm44Accepts_of_dyck_trivial
    {T G : Type*} [Group G] {val : T → G} {g : ContextFreeGrammar T}
    (hweak : g.IsWeakCNF) (hg : g.IsReduced)
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m)
    (hdyck : ∀ π : ArrowWalk (DiagramArc g) (.some g.initial) .none,
      evalWord (walkDyckWord π) = 1) :
    g.languageAt g.initial ≤ Language.groupLanguage val ↔ algorithm44Accepts val g eV := by
  constructor
  · intro hsub
    rw [algorithm44Accepts_iff_witnessW3_subset_one]
    have hP1Z : ∀ π : ArrowWalk (DiagramArc g) (.some g.initial) .none,
        ArrowWalk.prodLabel (groupDiagramLabel val g) π = 1 := by
      intro π
      have hαG := hsub (exists_walk_imp_derives π (hdyck π))
      rw [prodLabel_groupDiagramLabel_eq, prodLabel_diagramLabel_eq_mkU, evalDiagramLabel_mkU]
      ext
      · exact hαG
      · exact hdyck π
    rintro x (hx5 | hx6)
    · obtain ⟨π, _, rfl⟩ := omega5_subset_walkSetLabels_walksToSink val g eV hx5
      exact hP1Z π
    · rw [omega6_def, Set.mem_iUnion] at hx6; rcases hx6 with ⟨j, hj⟩
      rw [Set.mem_iUnion] at hj
      rcases hj with ⟨⟨_, ⟨π₁, _, rfl⟩⟩, _, ⟨π₂, _, rfl⟩, _, ⟨π₃, _, rfl⟩, rfl⟩
      let q₁ := castWalk (eV.symm_apply_apply (.some g.initial)) rfl (mapWalkFromFin eV π₁)
      let q₂ := mapWalkFromFin eV π₂
      let q₃ := castWalk rfl (eV.symm_apply_apply .none) (mapWalkFromFin eV π₃)
      have hq1 : ArrowWalk.prodLabel (groupDiagramLabel val g) q₁ =
          ArrowWalk.prodLabel (indexedGroupDiagramLabel val g eV) π₁ :=
        (prodLabel_castWalk _ _ _ _).trans (prodLabel_mapWalkFromFin val eV π₁)
      have hq2 : ArrowWalk.prodLabel (groupDiagramLabel val g) q₂ =
          ArrowWalk.prodLabel (indexedGroupDiagramLabel val g eV) π₂ :=
        prodLabel_mapWalkFromFin val eV π₂
      have hq3 : ArrowWalk.prodLabel (groupDiagramLabel val g) q₃ =
          ArrowWalk.prodLabel (indexedGroupDiagramLabel val g eV) π₃ :=
        (prodLabel_castWalk _ _ _ _).trans (prodLabel_mapWalkFromFin val eV π₃)
      have h13 := hP1Z (q₁.comp q₃)
      have h123 := hP1Z (q₁.comp (q₂.comp q₃))
      rw [ArrowWalk.prodLabel_comp, hq1, hq3] at h13
      rw [ArrowWalk.prodLabel_comp, ArrowWalk.prodLabel_comp, hq1, hq2, hq3] at h123
      set a := ArrowWalk.prodLabel (indexedGroupDiagramLabel val g eV) π₁
      set b := ArrowWalk.prodLabel (indexedGroupDiagramLabel val g eV) π₂
      set c := ArrowWalk.prodLabel (indexedGroupDiagramLabel val g eV) π₃
      ext
      · have hc1 : c.1 = a.1⁻¹ := eq_inv_of_mul_eq_one_right (Prod.mk.inj h13).1
        have hbc1 : b.1 * c.1 = a.1⁻¹ :=
          eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using (Prod.mk.inj h123).1)
        change c.1⁻¹ * b.1 * c.1 = 1
        rw [mul_assoc, hbc1, hc1, inv_mul_cancel]
      · have hac2 : a.2 * c.2 = 1 := (Prod.mk.inj h13).2
        have habc2 : a.2 * (b.2 * c.2) = 1 := (Prod.mk.inj h123).2
        change rev c.2 * b.2 * c.2 = 1
        rw [rev_eq_of_mul_eq_one hac2, mul_assoc]; exact habc2
  · intro hacc
    rw [← ContextFreeGrammar.language_eq_languageAt_initial]
    exact algorithm44_sound hweak hg eV hacc

/-- **Sharp repaired equivalence for Equation (8)**: when every walk
$\pi \in P_{iZ}$ has trivial Dyck projection, $L(\Gamma, A_i) \subseteq \mathfrak{L}(G)$ if and
only if $l_G(P_{iZ}) = \{1_{\mathcal{U}_G}\}$ (for any essential nonterminal $A_i$). -/
theorem walkSetLabels_walksToSink_eq_one_iff_languageAt_subset_groupLanguage_of_dyck_trivial
    {T G : Type*} [Group G] {val : T → G} {g : ContextFreeGrammar T}
    (hweak : g.IsWeakCNF) {A : g.NT} (hA : g.IsEssentialAt A)
    (hdyck : ∀ π : ArrowWalk (DiagramArc g) (.some A) .none,
      evalWord (walkDyckWord π) = 1) :
    g.languageAt A ≤ Language.groupLanguage val ↔
      ArrowWalk.walkSetLabels (groupDiagramLabel val g) (walksToSink g (.some A)) = {1} := by
  constructor
  · intro hsub
    refine Set.Subset.antisymm ?_ ?_
    · rintro x ⟨π, _, rfl⟩
      have hαG := hsub (exists_walk_imp_derives π (hdyck π))
      rw [prodLabel_groupDiagramLabel_eq, prodLabel_diagramLabel_eq_mkU, evalDiagramLabel_mkU]
      ext
      · exact hαG
      · exact hdyck π
    · rintro x (rfl : x = 1)
      obtain ⟨w, hw⟩ := hA
      obtain ⟨π, _⟩ := derives_imp_exists_walk hweak hw
      have hαG := hsub (exists_walk_imp_derives π (hdyck π))
      have h1 : ArrowWalk.prodLabel (groupDiagramLabel val g) π = 1 := by
        rw [prodLabel_groupDiagramLabel_eq, prodLabel_diagramLabel_eq_mkU, evalDiagramLabel_mkU]
        ext
        · exact hαG
        · exact hdyck π
      exact ⟨π, trivial, h1⟩
  · intro heq
    exact walkSetLabels_walksToSink_subset_one_imp_languageAt_subset_groupLanguage
      hweak A heq.subset

private lemma exists_isPath_of_walk {V : Type*} {Q : V → V → Type*} {u v : V}
    (p : ArrowWalk Q u v) : ∃ q : ArrowWalk Q u v, q.IsPath :=
  let ⟨q, hq, _⟩ := ArrowWalk.exists_isPath_arrows_subset p
  ⟨q, hq⟩

private lemma witnessW2_nonempty_of_reduced {T G : Type*} [Group G]
    {val : T → G} {g : ContextFreeGrammar T} (hweak : g.IsWeakCNF) (hred : g.IsReduced) :
    (witnessW2 val g).Nonempty := by
  obtain ⟨α, hα⟩ := hred.1 g.initial
  obtain ⟨π, _⟩ := (mem_languageAt_iff_exists_walk hweak g.initial α).mp hα
  obtain ⟨q, hq⟩ := exists_isPath_of_walk π
  exact ⟨ArrowWalk.prodLabel (groupDiagramLabel val g) q, Or.inl ⟨q, hq, rfl⟩⟩

/-- **Repaired 4-way equivalence for Theorem 4.3**: for a reduced CNF grammar
$\Gamma$ and a group $G$ with symmetric valuation `val`, when every walk $\pi \in P_{1Z}$ has
trivial Dyck projection, all four conditions (i)–(iv) of Theorem 4.3 are equivalent. -/
theorem theorem43_repaired_tfae_of_dyck_trivial
    {T G : Type*} [Group G] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (hg : g.IsCNF) (hred : g.IsReduced)
    (val : T → G) (inv : T → T) (hval : Language.IsSymmVal val inv)
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m)
    (hdyck : ∀ π : ArrowWalk (DiagramArc g) (.some g.initial) .none,
      evalWord (walkDyckWord π) = 1) :
    (g.languageAt g.initial ≤ Language.groupLanguage val ↔
      g.anisimovW1 inv
        ((max 2 (g.rules.sup (·.output.length))) ^ (g.rules.image ContextFreeRule.input).card)
        ((max 2 (g.rules.sup (·.output.length))) ^
          ((g.rules.image ContextFreeRule.input).card + 1)) ≤ Language.groupLanguage val) ∧
    (g.languageAt g.initial ≤ Language.groupLanguage val ↔ witnessW2 val g = {1}) ∧
    (g.languageAt g.initial ≤ Language.groupLanguage val ↔ witnessW3 val g eV = {1}) := by
  have h14_sub : g.languageAt g.initial ≤ Language.groupLanguage val ↔
      witnessW3 val g eV ⊆ {1} :=
    (languageAt_subset_groupLanguage_iff_algorithm44Accepts_of_dyck_trivial
      hg.isWeakCNF hred eV hdyck).trans (algorithm44Accepts_iff_witnessW3_subset_one val g eV)
  have hne2 : (witnessW2 val g).Nonempty := witnessW2_nonempty_of_reduced hg.isWeakCNF hred
  have hsub_iff_eq : ∀ {S : Set (GroupUMonoid G g.NT)}, S.Nonempty → (S ⊆ {1} ↔ S = {1}) :=
    fun hne => ⟨fun h => Set.Subset.antisymm h (fun x (hx : x = 1) =>
      let ⟨_, hy⟩ := hne; hx ▸ h hy ▸ hy), fun h => h ▸ Set.Subset.rfl⟩
  exact ⟨theorem43_i_iff_ii g hred val inv hval,
    ⟨fun h1 => (hsub_iff_eq hne2).mp
      (witnessW3_subset_one_imp_witnessW2_subset_one val hg.isWeakCNF hred eV (h14_sub.mp h1)),
     fun h3 => witnessW2_subset_one_imp_languageAt_subset_groupLanguage hg.isWeakCNF
      (h3 ▸ Set.Subset.rfl)⟩,
    h14_sub.trans (hsub_iff_eq (hne2.mono (witnessW2_subset_witnessW3 val hg.isWeakCNF hred eV)))⟩

/-! ### Structural obstruction for Algorithm 4.4 acceptance -/

private lemma exists_walk_to_nonterminal_local {T : Type*} {g : ContextFreeGrammar T}
    (hweak : g.IsWeakCNF) (hg : g.IsReduced) (A : g.NT) :
    Nonempty (ArrowWalk (DiagramArc g) (.some g.initial) (.some A)) := by
  obtain ⟨s, hder, hmem⟩ := hg.2 A
  induction hder generalizing A with
  | refl =>
    simp only [List.mem_singleton, Symbol.nonterminal.injEq] at hmem
    subst hmem
    exact ⟨ArrowWalk.nil (Option.some g.initial)⟩
  | @tail b c _ hbc ih =>
    obtain ⟨r, hr, hrew⟩ := hbc
    obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
    simp only [List.mem_append] at hmem
    rcases hmem with (hmem | hmem) | hmem
    · exact ih A (by simp [hmem])
    · obtain ⟨πD⟩ := ih r.input (by simp)
      rcases hweak r hr with hout | ⟨a, hout⟩ | ⟨B, C, hout⟩
      · rw [hout] at hmem; cases hmem
      · rw [hout] at hmem; simp at hmem
      · rw [hout] at hmem
        simp only [List.mem_cons, Symbol.nonterminal.injEq, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨πD.cons (DiagramArc.binLeftArc r hr A C hout)⟩
        · obtain ⟨w, hw⟩ := hg.1 B
          obtain ⟨πB, _⟩ := derives_imp_exists_walk hweak hw
          exact ⟨((πD.cons (DiagramArc.binLeftArc r hr B A hout)).comp πB).cons
            (DiagramArc.binRightArc r hr B A hout)⟩
    · exact ih A (by simp [hmem])

/-- **Structural obstruction for Algorithm 4.4**: if Algorithm 4.4 accepts a reduced weak-CNF
grammar $\Gamma$, then $\Gamma$ has no binary rules $A \to BC$ and every nonterminal coincides
with the start symbol $A_1$. -/
theorem no_binary_rule_of_algorithm44Accepts {T G : Type*} [Group G]
    {val : T → G} {g : ContextFreeGrammar T} (hweak : g.IsWeakCNF) (hg : g.IsReduced)
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) (hacc : algorithm44Accepts val g eV) :
    (∀ r ∈ g.rules, ∀ B C : g.NT, r.output ≠ [.nonterminal B, .nonterminal C]) ∧
      (∀ A : g.NT, A = g.initial) := by
  have hW3 : witnessW3 val g eV ⊆ {1} :=
    (algorithm44Accepts_iff_witnessW3_subset_one val g eV).mp hacc
  have hW2 : witnessW2 val g ⊆ {1} :=
    witnessW3_subset_one_imp_witnessW2_subset_one val hweak hg eV hW3
  have hwalk : ∀ (n : ℕ) (π : ArrowWalk (DiagramArc g) (.some g.initial) .none),
      π.length ≤ n → ArrowWalk.prodLabel (groupDiagramLabel val g) π = 1 := by
    intro n; induction n with
    | zero =>
      intro π hlen
      have h0 := Nat.eq_zero_of_le_zero hlen
      cases π with | cons _ _ => simp at h0
    | succ n ih =>
      intro π hlen
      rcases ArrowWalk.isPath_or_exists_cycle_decomp π with hpath | ⟨v, π₁, π₂, π₃, hπ₂, hπ₃, rfl⟩
      · exact hW2 (Or.inl ⟨π, hpath, rfl⟩)
      · have hπ₂_pos : 0 < π₂.arrows.length := by
          rw [ArrowWalk.length_arrows]; exact ((ArrowWalk.isCycle_def π₂).mp hπ₂).1
        have hmem4 : uRev (ArrowWalk.prodLabel (groupDiagramLabel val g) π₃) *
            ArrowWalk.prodLabel (groupDiagramLabel val g) π₂ *
            ArrowWalk.prodLabel (groupDiagramLabel val g) π₃ ∈ omega4 val g := by
          rw [omega4_def, Set.mem_iUnion]; refine ⟨v, ?_⟩; rw [Set.mem_iUnion]
          exact ⟨⟨_, ⟨π₁, trivial, rfl⟩⟩, ArrowWalk.prodLabel (groupDiagramLabel val g) π₂,
            ⟨π₂, hπ₂, rfl⟩, ArrowWalk.prodLabel (groupDiagramLabel val g) π₃, ⟨π₃, hπ₃, rfl⟩, rfl⟩
        have hcancel := eq_right_of_uRev_mul_mul_eq_one (hW2 (Or.inr hmem4))
        have hlen_sub : (π₁.comp π₃).length ≤ n := by
          simp only [← ArrowWalk.length_arrows, ArrowWalk.arrows_comp, List.length_append] at hlen ⊢
          omega
        have hih := ih (π₁.comp π₃) hlen_sub
        rw [ArrowWalk.prodLabel_comp, ArrowWalk.prodLabel_comp, hcancel]
        rw [ArrowWalk.prodLabel_comp] at hih; exact hih
  have hdyck : ∀ π : ArrowWalk (DiagramArc g) (.some g.initial) .none,
      evalWord (walkDyckWord π) = 1 := by
    intro π
    have h1 := hwalk π.length π le_rfl
    rw [prodLabel_groupDiagramLabel_eq, prodLabel_diagramLabel_eq_mkU, evalDiagramLabel_mkU] at h1
    exact (Prod.mk.inj h1).2
  have hnobin : ∀ r ∈ g.rules, ∀ B C : g.NT, r.output ≠ [.nonterminal B, .nonterminal C] := by
    intro r hr B C hBC
    obtain ⟨π₀⟩ := exists_walk_to_nonterminal_local hweak hg r.input
    obtain ⟨wB, hwB⟩ := hg.1 B
    obtain ⟨πB, hπB⟩ := derives_imp_exists_walk hweak hwB
    have hdyckB : evalWord (walkDyckWord πB) = 1 :=
      ((prodLabel_diagramLabel_eq_mkU_one_iff g πB wB).mp hπB).2
    let π : ArrowWalk (DiagramArc g) (.some g.initial) .none :=
      (π₀.cons (DiagramArc.binLeftArc r hr B C hBC)).comp πB
    have h1 := hdyck π
    dsimp only [π] at h1
    rw [walkDyckWord_comp, walkDyckWord_cons_binLeftArc, evalWord_append, evalWord_append,
      evalWord_singleton, ← openGen_def, hdyckB, mul_one] at h1
    exact mul_openGen_ne_one (evalWord (walkDyckWord π₀)) C h1
  refine ⟨hnobin, fun A => ?_⟩
  obtain ⟨s, hder, hmem⟩ := hg.2 A
  have hinv : ∀ s' : List (Symbol T g.NT), g.Derives [.nonterminal g.initial] s' →
      ∀ X : g.NT, .nonterminal X ∈ s' → X = g.initial := by
    intro s' hs'
    induction hs' with
    | refl =>
      intro X hX
      simp only [List.mem_singleton, Symbol.nonterminal.injEq] at hX
      exact hX
    | @tail b c _ hbc ih =>
      obtain ⟨r, hr, hrew⟩ := hbc
      obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
      intro X hX
      simp only [List.mem_append] at hX
      rcases hX with (hX | hX) | hX
      · exact ih X (by simp [hX])
      · rcases hweak r hr with hout | ⟨a, hout⟩ | ⟨B, C, hout⟩
        · rw [hout] at hX; cases hX
        · rw [hout] at hX; simp at hX
        · exact (hnobin r hr B C hout).elim
      · exact ih X (by simp [hX])
  exact hinv s hder A hmem

/-! ### Constructive $F_4$ counterexample and formal disproofs -/

/-- Free group $F_4$ on symmetric generators `Fin 4 ⊕ Fin 4`. -/
abbrev CounterexampleGroup :=
  PresentedGroup (PresentedGroup.symmRels (Fin 4))

/-- Canonical symmetric generator valuation `Fin 4 ⊕ Fin 4 → CounterexampleGroup`. -/
def counterexampleVal : Fin 4 ⊕ Fin 4 → CounterexampleGroup :=
  PresentedGroup.of

/-- `counterexampleVal` is symmetric with respect to `Sum.swap`. -/
theorem counterexampleVal_isSymmVal :
    Language.IsSymmVal counterexampleVal Sum.swap :=
  PresentedGroup.isSymmVal_of Set.Subset.rfl

private def toFreeGroupGen : Fin 4 ⊕ Fin 4 → FreeGroup (Fin 4)
  | .inl i => FreeGroup.of i
  | .inr i => (FreeGroup.of i)⁻¹

private def toFreeGroupHom : CounterexampleGroup →* FreeGroup (Fin 4) :=
  PresentedGroup.toGroup (rels := PresentedGroup.symmRels (Fin 4))
    (f := toFreeGroupGen) (fun r hr => by
      rw [PresentedGroup.symmRels_def] at hr
      obtain ⟨i, rfl⟩ := hr
      simp [toFreeGroupGen])

private def fromFreeGroupHom : FreeGroup (Fin 4) →* CounterexampleGroup :=
  FreeGroup.lift (fun i => counterexampleVal (.inl i))

private lemma toFreeGroupHom_counterexampleVal (a : Fin 4 ⊕ Fin 4) :
    toFreeGroupHom (counterexampleVal a) = toFreeGroupGen a :=
  PresentedGroup.toGroup.of
    (rels := PresentedGroup.symmRels (Fin 4)) (f := toFreeGroupGen) _

private lemma fromFreeGroupHom_of (i : Fin 4) :
    fromFreeGroupHom (FreeGroup.of i) = counterexampleVal (.inl i) :=
  FreeGroup.lift_apply_of

/-- Constructive group isomorphism between `CounterexampleGroup` and `FreeGroup (Fin 4)`. -/
def counterexampleGroupEquivFreeGroup : CounterexampleGroup ≃* FreeGroup (Fin 4) where
  toFun := toFreeGroupHom
  invFun := fromFreeGroupHom
  left_inv x := QuotientGroup.induction_on x (fun w => by
    have hcomp :
        MonoidHom.comp (fromFreeGroupHom.comp toFreeGroupHom)
          (QuotientGroup.mk' (Subgroup.normalClosure (PresentedGroup.symmRels (Fin 4)))) =
        QuotientGroup.mk' (Subgroup.normalClosure (PresentedGroup.symmRels (Fin 4))) := by
      refine FreeGroup.ext_hom _ _ (fun a => ?_)
      change fromFreeGroupHom (toFreeGroupHom (counterexampleVal a)) = counterexampleVal a
      rw [toFreeGroupHom_counterexampleVal]
      cases a with
      | inl i => exact fromFreeGroupHom_of i
      | inr i =>
        rw [toFreeGroupGen, map_inv, fromFreeGroupHom_of]
        exact (counterexampleVal_isSymmVal.val_inv (.inl i)).symm
    exact DFunLike.congr_fun hcomp w)
  right_inv y := by
    have hcomp : toFreeGroupHom.comp fromFreeGroupHom = MonoidHom.id (FreeGroup (Fin 4)) := by
      refine FreeGroup.ext_hom _ _ (fun i => ?_)
      change toFreeGroupHom (fromFreeGroupHom (FreeGroup.of i)) = FreeGroup.of i
      rw [fromFreeGroupHom_of, toFreeGroupHom_counterexampleVal, toFreeGroupGen]
    exact DFunLike.congr_fun hcomp y
  map_mul' := toFreeGroupHom.map_mul

/-- The symmetric alphabet `Fin 4 ⊕ Fin 4` generates `CounterexampleGroup` (Equation (1)). -/
theorem counterexampleVal_generates :
    Subgroup.closure (Set.range counterexampleVal) = ⊤ := by
  rw [eq_top_iff]; intro x _
  rw [← counterexampleGroupEquivFreeGroup.symm_apply_apply x]
  have hmem : ∀ y : FreeGroup (Fin 4),
      counterexampleGroupEquivFreeGroup.symm y ∈
        Subgroup.closure (Set.range counterexampleVal) := by
    intro y
    induction y using FreeGroup.induction_on with
    | one =>
      rw [map_one]
      exact Subgroup.one_mem _
    | of i =>
      have hsymm : counterexampleGroupEquivFreeGroup.symm (FreeGroup.of i) =
          counterexampleVal (.inl i) :=
        fromFreeGroupHom_of i
      rw [hsymm]
      exact Subgroup.subset_closure ⟨.inl i, rfl⟩
    | inv_of i _ =>
      rw [map_inv]
      have hof : counterexampleGroupEquivFreeGroup.symm (FreeGroup.of i) =
          counterexampleVal (.inl i) :=
        fromFreeGroupHom_of i
      rw [hof]
      exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨.inl i, rfl⟩)
    | mul u v hu hv =>
      rw [map_mul]
      exact Subgroup.mul_mem _ hu hv
  exact hmem _

/-- Constructive decidable equality on `CounterexampleGroup`. -/
def counterexampleGroup_decidableEq : DecidableEq CounterexampleGroup :=
  Equiv.decidableEq counterexampleGroupEquivFreeGroup.toEquiv

/-- Constructive decidability of the word problem for `CounterexampleGroup`. -/
def counterexampleGroup_decidableWordProblem :
    ∀ w : List (Fin 4 ⊕ Fin 4), Decidable (w ∈ Language.groupLanguage counterexampleVal) :=
  @Language.decidablePredGroupLanguage _ _ _ counterexampleGroup_decidableEq counterexampleVal

/-- Reduced strict-CNF context-free grammar $\Gamma$ with nonterminals $\{S, A, B, C\}$ and rules
$S \to AB$, $S \to SC$, $C \to AB$, $A \to x_0$, $B \to x_0'$, generating
$L(\Gamma, S) = \{(x_0 x_0')^k \mid k \ge 1\} \subseteq \mathfrak{L}(F_4)$. -/
@[expose, reducible] def counterexampleGrammar : ContextFreeGrammar (Fin 4 ⊕ Fin 4) where
  NT := Fin 4
  initial := 0
  rules :=
    { ⟨0, [.nonterminal 1, .nonterminal 2]⟩,
      ⟨0, [.nonterminal 0, .nonterminal 3]⟩,
      ⟨3, [.nonterminal 1, .nonterminal 2]⟩,
      ⟨1, [.terminal (.inl 0)]⟩,
      ⟨2, [.terminal (.inr 0)]⟩ }

/-- `counterexampleGrammar` is in strict Chomsky normal form. -/
theorem counterexampleGrammar_isCNF : counterexampleGrammar.IsCNF := by
  intro r hr; dsimp only [counterexampleGrammar] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨1, 2, rfl⟩
  · exact Or.inr ⟨0, 3, rfl⟩
  · exact Or.inr ⟨1, 2, rfl⟩
  · exact Or.inl ⟨.inl 0, rfl⟩
  · exact Or.inl ⟨.inr 0, rfl⟩

/-- Every nonterminal in `counterexampleGrammar` is essential (`IsReduced`). -/
theorem counterexampleGrammar_isReduced : counterexampleGrammar.IsReduced := by
  have hrAB : ⟨0, [.nonterminal 1, .nonterminal 2]⟩ ∈ counterexampleGrammar.rules := by
    simp [counterexampleGrammar]
  have hrSC : ⟨0, [.nonterminal 0, .nonterminal 3]⟩ ∈ counterexampleGrammar.rules := by
    simp [counterexampleGrammar]
  have hrCAB : ⟨3, [.nonterminal 1, .nonterminal 2]⟩ ∈ counterexampleGrammar.rules := by
    simp [counterexampleGrammar]
  have hrA : ⟨1, [.terminal (.inl 0)]⟩ ∈ counterexampleGrammar.rules := by
    simp [counterexampleGrammar]
  have hrB : ⟨2, [.terminal (.inr 0)]⟩ ∈ counterexampleGrammar.rules := by
    simp [counterexampleGrammar]
  have hwA := ContextFreeGrammar.mem_languageAt_of_terminal_rule hrA
  have hwB := ContextFreeGrammar.mem_languageAt_of_terminal_rule hrB
  refine ⟨fun A => ?_, fun A => ?_⟩
  · fin_cases A
    · exact ⟨[.inl 0, .inr 0], ContextFreeGrammar.mem_languageAt_of_binary_rule hrAB hwA hwB⟩
    · exact ⟨[.inl 0], hwA⟩
    · exact ⟨[.inr 0], hwB⟩
    · exact ⟨[.inl 0, .inr 0], ContextFreeGrammar.mem_languageAt_of_binary_rule hrCAB hwA hwB⟩
  · fin_cases A
    · exact ⟨[.nonterminal 0], Relation.ReflTransGen.refl, by simp⟩
    · exact ⟨[.nonterminal 1, .nonterminal 2],
        Relation.ReflTransGen.single ⟨_, hrAB, ContextFreeRule.Rewrites.head []⟩, by simp⟩
    · exact ⟨[.nonterminal 1, .nonterminal 2],
        Relation.ReflTransGen.single ⟨_, hrAB, ContextFreeRule.Rewrites.head []⟩, by simp⟩
    · exact ⟨[.nonterminal 0, .nonterminal 3],
        Relation.ReflTransGen.single ⟨_, hrSC, ContextFreeRule.Rewrites.head []⟩, by simp⟩

/-- The language generated by `counterexampleGrammar` is nonempty. -/
theorem counterexampleGrammar_nonempty :
    counterexampleGrammar.language.Nonempty := by
  rw [ContextFreeGrammar.language_eq_languageAt_initial]
  exact counterexampleGrammar_isReduced.1 counterexampleGrammar.initial

/-- Every word generated by `counterexampleGrammar` evaluates to `1` in `CounterexampleGroup`,
so $L(\Gamma, S) \subseteq \mathfrak{L}(F_4)$ holds. -/
theorem counterexampleGrammar_language_subset_groupLanguage :
    counterexampleGrammar.language ≤ Language.groupLanguage counterexampleVal := by
  have h01 : counterexampleVal (.inl 0) * counterexampleVal (.inr 0) = 1 :=
    counterexampleVal_isSymmVal (.inl 0)
  let valS : Symbol (Fin 4 ⊕ Fin 4) (Fin 4) → CounterexampleGroup
    | .terminal a => counterexampleVal a
    | .nonterminal 0 => 1
    | .nonterminal 1 => counterexampleVal (.inl 0)
    | .nonterminal 2 => counterexampleVal (.inr 0)
    | .nonterminal 3 => 1
  have hinv : ∀ s : List (Symbol (Fin 4 ⊕ Fin 4) (Fin 4)),
      counterexampleGrammar.Derives [.nonterminal 0] s → (s.map valS).prod = 1 := by
    intro s hs; induction hs with
    | refl => simp [valS]
    | @tail b c _ hbc ih =>
      obtain ⟨r, hr, hrew⟩ := hbc; obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
      have hr_prod : (r.output.map valS).prod = valS (.nonterminal r.input) := by
        dsimp only [counterexampleGrammar] at hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [valS, h01]
      simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons,
        List.map_nil, List.prod_nil, mul_one] at ih ⊢
      rw [hr_prod]; exact ih
  intro w (hw : w ∈ counterexampleGrammar.language)
  rw [ContextFreeGrammar.mem_language_iff] at hw
  have hprod := hinv (w.map .terminal) hw
  have hmap :
      (w.map (Symbol.terminal : Fin 4 ⊕ Fin 4 → Symbol (Fin 4 ⊕ Fin 4) (Fin 4))).map valS =
        w.map counterexampleVal := by rw [List.map_map]; rfl
  rw [hmap] at hprod; exact hprod

private def witnessWalk : ArrowWalk (DiagramArc counterexampleGrammar) (.some 0) .none :=
  have hrAB : ⟨0, [.nonterminal 1, .nonterminal 2]⟩ ∈ counterexampleGrammar.rules := by
    simp [counterexampleGrammar]
  have hrA : ⟨1, [.terminal (.inl 0)]⟩ ∈ counterexampleGrammar.rules := by
    simp [counterexampleGrammar]
  ((ArrowWalk.nil (.some 0)).cons (DiagramArc.binLeftArc _ hrAB 1 2 rfl)).cons
    (DiagramArc.termArc _ hrA (.inl 0) rfl)

private lemma witnessWalk_isPath : witnessWalk.IsPath := by
  rw [witnessWalk, ArrowWalk.isPath_def, ArrowWalk.vertices_cons, ArrowWalk.vertices_cons,
    ArrowWalk.vertices_nil]; decide

private lemma witnessWalk_prodLabel :
    ArrowWalk.prodLabel (groupDiagramLabel counterexampleVal counterexampleGrammar) witnessWalk =
      mkUG (counterexampleVal (.inl 0)) (openGen (2 : Fin 4)) := by
  dsimp only [witnessWalk]
  rw [ArrowWalk.prodLabel_cons, ArrowWalk.prodLabel_single]
  rw [groupDiagramLabel_apply, diagramLabel_binLeftArc, evalDiagramLabel_mkU]
  rw [groupDiagramLabel_apply, diagramLabel_termArc, evalDiagramLabel_mkU]
  rw [mkUG_def, mkUG_def, mkUG_def]
  ext
  · simp
  · simp

private lemma witnessLabel_ne_one :
    mkUG (counterexampleVal (.inl 0)) (openGen (2 : Fin 4)) ≠ 1 := by
  intro h1
  have hred := congrArg reduce ((Prod.mk.inj h1).2)
  rw [openGen_def, reduce_of, reduce_one] at hred; cases hred

/-- Witness walk $\pi_0 = (S \to A)(A \to Z) \in \widehat{P_{1Z}}$ in $H_\Gamma$ for
`counterexampleGrammar`, whose group-evaluated label is $\langle x_0, B \rangle \neq 1$. -/
theorem counterexampleGrammar_exists_witness_mem_witnessW2 :
    ∃ x ∈ witnessW2 counterexampleVal counterexampleGrammar, x ≠ 1 :=
  ⟨mkUG (counterexampleVal (.inl 0)) (openGen (2 : Fin 4)),
    Or.inl ⟨witnessWalk, witnessWalk_isPath, witnessWalk_prodLabel⟩, witnessLabel_ne_one⟩

/-- $l_G(P_{1Z}) \neq \{1\}$ on `counterexampleGrammar` despite
$L(\Gamma, S) \subseteq \mathfrak{L}(F_4)$. -/
theorem counterexampleGrammar_walkSetLabels_walksToSink_ne_one :
    ArrowWalk.walkSetLabels (groupDiagramLabel counterexampleVal counterexampleGrammar)
      (walksToSink counterexampleGrammar (.some counterexampleGrammar.initial)) ≠ {1} := by
  intro heq
  have hmem : mkUG (counterexampleVal (.inl 0)) (openGen (2 : Fin 4)) ∈
      ArrowWalk.walkSetLabels (groupDiagramLabel counterexampleVal counterexampleGrammar)
        (walksToSink counterexampleGrammar (.some counterexampleGrammar.initial)) :=
    ⟨witnessWalk, trivial, witnessWalk_prodLabel⟩
  rw [heq] at hmem
  exact witnessLabel_ne_one (Set.mem_singleton_iff.mp hmem)

/-- $W_2 \neq \{1\}$ on `counterexampleGrammar` despite
$L(\Gamma, S) \subseteq \mathfrak{L}(F_4)$. -/
theorem counterexampleGrammar_witnessW2_ne_one :
    witnessW2 counterexampleVal counterexampleGrammar ≠ {1} := by
  obtain ⟨x, hxW2, hx1⟩ := counterexampleGrammar_exists_witness_mem_witnessW2
  intro heq; rw [heq, Set.mem_singleton_iff] at hxW2; exact hx1 hxW2

/-- Consequently $W_3 \neq \{1\}$ and Algorithm 4.4 rejects on `counterexampleGrammar`
despite $L(\Gamma, S) \subseteq \mathfrak{L}(F_4)$. -/
theorem counterexampleGrammar_algorithm44_rejects {m : ℕ}
    (eV : GraphVertex counterexampleGrammar.NT ≃ Fin m) :
    witnessW3 counterexampleVal counterexampleGrammar eV ≠ {1} ∧
      ¬ algorithm44Accepts counterexampleVal counterexampleGrammar eV := by
  obtain ⟨x, hxW2, hx1⟩ := counterexampleGrammar_exists_witness_mem_witnessW2
  have hW3_nsub : ¬ witnessW3 counterexampleVal counterexampleGrammar eV ⊆ {1} := fun hsub =>
    hx1 (witnessW3_subset_one_imp_witnessW2_subset_one
      counterexampleVal counterexampleGrammar_isCNF.isWeakCNF
      counterexampleGrammar_isReduced eV hsub hxW2)
  refine ⟨fun heq => hW3_nsub (heq ▸ Set.Subset.rfl), ?_⟩
  rw [algorithm44Accepts_iff_witnessW3_subset_one]; exact hW3_nsub

private lemma counterexampleGroup_nontrivial : Nontrivial CounterexampleGroup := by
  refine ⟨⟨counterexampleVal (.inl 0), 1, fun h => ?_⟩⟩
  have h' := congrArg (fun x => (counterexampleGroupEquivFreeGroup x).toWord) h
  have hof : counterexampleGroupEquivFreeGroup (counterexampleVal (.inl 0)) =
      FreeGroup.of (0 : Fin 4) :=
    toFreeGroupHom_counterexampleVal (.inl 0)
  rw [hof, map_one, FreeGroup.toWord_of, FreeGroup.toWord_one] at h'
  cases h'

/-- **Formal Disproof of Equation (8) (`Yordzhev.tex:409`)**: under
all standing hypotheses of `arXiv:2602.18305v1`, $L(\Gamma, A_1) \subseteq \mathfrak{L}(G)$ does
NOT imply $l_G(P_{1Z}) = \{1_{\mathcal{U}_G}\}$. -/
theorem disproof_equation_8 :
    ¬ ∀ {T G : Type} [Fintype T] [DecidableEq T] [Nonempty T]
        [Group G] [DecidableEq G] [Nontrivial G]
        (g : ContextFreeGrammar T) [Fintype g.NT] [DecidableEq g.NT]
        (val : T → G) (inv : T → T),
        g.IsCNF → g.IsReduced → g.language.Nonempty →
        Function.Involutive inv → (∀ a, inv a ≠ a) →
        Subgroup.closure (Set.range val) = ⊤ →
        Language.IsSymmVal val inv →
        (∀ w : List T, Decidable (w ∈ Language.groupLanguage val)) →
        g.language ≤ Language.groupLanguage val →
        ArrowWalk.walkSetLabels (groupDiagramLabel val g)
          (walksToSink g (.some g.initial)) = {1} := by
  intro hall
  have hne : ∀ a : Fin 4 ⊕ Fin 4, Sum.swap a ≠ a := by decide
  exact counterexampleGrammar_walkSetLabels_walksToSink_ne_one
    (@hall (Fin 4 ⊕ Fin 4) CounterexampleGroup inferInstance inferInstance ⟨.inl 0⟩
      _ counterexampleGroup_decidableEq counterexampleGroup_nontrivial
      counterexampleGrammar (inferInstanceAs (Fintype (Fin 4)))
      (inferInstanceAs (DecidableEq (Fin 4)))
      counterexampleVal Sum.swap
      counterexampleGrammar_isCNF counterexampleGrammar_isReduced counterexampleGrammar_nonempty
      Sum.swap_swap hne counterexampleVal_generates counterexampleVal_isSymmVal
      counterexampleGroup_decidableWordProblem
      counterexampleGrammar_language_subset_groupLanguage)

/-- **Formal Disproof of Theorem 4.3**: under all standing hypotheses of
Theorem 4.3, (i) $L \subseteq \mathfrak{L}(G)$ implies neither (iii) $W_2 = \{1\}$ nor
(iv) $W_3 = \{1\}$, refuted individually. -/
theorem disproof_theorem_4_3 :
    (¬ ∀ {T G : Type} [Fintype T] [DecidableEq T] [Nonempty T]
        [Group G] [DecidableEq G] [Nontrivial G]
        (g : ContextFreeGrammar T) [Fintype g.NT] [DecidableEq g.NT]
        (val : T → G) (inv : T → T),
        g.IsCNF → g.IsReduced → g.language.Nonempty →
        Function.Involutive inv → (∀ a, inv a ≠ a) →
        Subgroup.closure (Set.range val) = ⊤ →
        Language.IsSymmVal val inv →
        (∀ w : List T, Decidable (w ∈ Language.groupLanguage val)) →
        g.language ≤ Language.groupLanguage val →
        witnessW2 val g = {1}) ∧
    (¬ ∀ {T G : Type} [Fintype T] [DecidableEq T] [Nonempty T]
        [Group G] [DecidableEq G] [Nontrivial G]
        (g : ContextFreeGrammar T) [Fintype g.NT] [DecidableEq g.NT]
        (val : T → G) (inv : T → T)
        {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m),
        g.IsCNF → g.IsReduced → g.language.Nonempty →
        Function.Involutive inv → (∀ a, inv a ≠ a) →
        Subgroup.closure (Set.range val) = ⊤ →
        Language.IsSymmVal val inv →
        (∀ w : List T, Decidable (w ∈ Language.groupLanguage val)) →
        g.language ≤ Language.groupLanguage val →
        witnessW3 val g eV = {1}) := by
  have hne : ∀ a : Fin 4 ⊕ Fin 4, Sum.swap a ≠ a := by decide
  refine ⟨fun hall => ?_, fun hall => ?_⟩
  · exact counterexampleGrammar_witnessW2_ne_one
      (@hall (Fin 4 ⊕ Fin 4) CounterexampleGroup inferInstance inferInstance ⟨.inl 0⟩
        _ counterexampleGroup_decidableEq counterexampleGroup_nontrivial
        counterexampleGrammar (inferInstanceAs (Fintype (Fin 4)))
        (inferInstanceAs (DecidableEq (Fin 4)))
        counterexampleVal Sum.swap
        counterexampleGrammar_isCNF counterexampleGrammar_isReduced counterexampleGrammar_nonempty
        Sum.swap_swap hne counterexampleVal_generates counterexampleVal_isSymmVal
        counterexampleGroup_decidableWordProblem
        counterexampleGrammar_language_subset_groupLanguage)
  · let eV : GraphVertex (Fin 4) ≃ Fin 5 := Fintype.equivFin (GraphVertex (Fin 4))
    exact (counterexampleGrammar_algorithm44_rejects eV).1
      (@hall (Fin 4 ⊕ Fin 4) CounterexampleGroup inferInstance inferInstance ⟨.inl 0⟩
        _ counterexampleGroup_decidableEq counterexampleGroup_nontrivial
        counterexampleGrammar (inferInstanceAs (Fintype (Fin 4)))
        (inferInstanceAs (DecidableEq (Fin 4)))
        counterexampleVal Sum.swap 5 eV
        counterexampleGrammar_isCNF counterexampleGrammar_isReduced counterexampleGrammar_nonempty
        Sum.swap_swap hne counterexampleVal_generates counterexampleVal_isSymmVal
        counterexampleGroup_decidableWordProblem
        counterexampleGrammar_language_subset_groupLanguage)

/-- **Formal Disproof of Theorem 4.5**: under all standing hypotheses of
Theorem 4.5, Algorithm 4.4 does NOT decide $L(\Gamma) \subseteq \mathfrak{L}(G)$. -/
theorem disproof_theorem_4_5 :
    ¬ ∀ {T G : Type} [Fintype T] [DecidableEq T] [Nonempty T]
        [Group G] [DecidableEq G] [Nontrivial G]
        (g : ContextFreeGrammar T) [Fintype g.NT] [DecidableEq g.NT]
        (val : T → G) (inv : T → T)
        {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m),
        g.IsCNF → g.IsReduced → g.language.Nonempty →
        Function.Involutive inv → (∀ a, inv a ≠ a) →
        Subgroup.closure (Set.range val) = ⊤ →
        Language.IsSymmVal val inv →
        (∀ w : List T, Decidable (w ∈ Language.groupLanguage val)) →
        (g.language ≤ Language.groupLanguage val ↔ algorithm44Accepts val g eV) := by
  intro hall
  let eV : GraphVertex (Fin 4) ≃ Fin 5 := Fintype.equivFin (GraphVertex (Fin 4))
  have hne : ∀ a : Fin 4 ⊕ Fin 4, Sum.swap a ≠ a := by decide
  exact (counterexampleGrammar_algorithm44_rejects eV).2
    ((@hall (Fin 4 ⊕ Fin 4) CounterexampleGroup inferInstance inferInstance ⟨.inl 0⟩
      _ counterexampleGroup_decidableEq counterexampleGroup_nontrivial
      counterexampleGrammar (inferInstanceAs (Fintype (Fin 4)))
      (inferInstanceAs (DecidableEq (Fin 4)))
      counterexampleVal Sum.swap 5 eV
      counterexampleGrammar_isCNF counterexampleGrammar_isReduced counterexampleGrammar_nonempty
      Sum.swap_swap hne counterexampleVal_generates counterexampleVal_isSymmVal
      counterexampleGroup_decidableWordProblem).mp
      counterexampleGrammar_language_subset_groupLanguage)

/-- **Standing-hypothesis non-vacuity witness**: all standing hypotheses of `arXiv:2602.18305v1`
are jointly satisfied both on the infinite non-abelian $F_4$ instance and on a positive
Dyck-trivial instance over the nontrivial group `Multiplicative (ZMod 2)` accepted by
Algorithm 4.4. -/
theorem standing_hypotheses_nonvacuous :
    (counterexampleGrammar.IsCNF ∧ counterexampleGrammar.IsReduced ∧
      counterexampleGrammar.language.Nonempty ∧
      Function.Involutive (Sum.swap : Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4) ∧
      (∀ a : Fin 4 ⊕ Fin 4, Sum.swap a ≠ a) ∧
      Subgroup.closure (Set.range counterexampleVal) = ⊤ ∧
      Language.IsSymmVal counterexampleVal Sum.swap ∧
      Nonempty (DecidableEq CounterexampleGroup) ∧
      Nonempty (∀ w : List (Fin 4 ⊕ Fin 4),
        Decidable (w ∈ Language.groupLanguage counterexampleVal))) ∧
    ∃ (T G : Type) (_ : Group G) (_ : DecidableEq G) (_ : Nontrivial G)
      (g : ContextFreeGrammar T) (_ : Fintype g.NT) (_ : DecidableEq g.NT)
      (val : T → G) (inv : T → T) (m : ℕ) (eV : GraphVertex g.NT ≃ Fin m),
      g.IsCNF ∧ g.IsReduced ∧ g.language.Nonempty ∧
      Function.Involutive inv ∧ (∀ a, inv a ≠ a) ∧
      Subgroup.closure (Set.range val) = ⊤ ∧
      Language.IsSymmVal val inv ∧
      Nonempty (∀ w : List T, Decidable (w ∈ Language.groupLanguage val)) ∧
      algorithm44Accepts val g eV ∧
      g.language ≤ Language.groupLanguage val := by
  have hne_swap4 : ∀ a : Fin 4 ⊕ Fin 4, Sum.swap a ≠ a := by decide
  refine ⟨⟨counterexampleGrammar_isCNF, counterexampleGrammar_isReduced,
    counterexampleGrammar_nonempty, Sum.swap_swap, hne_swap4,
    counterexampleVal_generates, counterexampleVal_isSymmVal, ⟨counterexampleGroup_decidableEq⟩,
    ⟨counterexampleGroup_decidableWordProblem⟩⟩, ?_⟩
  let g₁ : ContextFreeGrammar (Fin 2 ⊕ Fin 2) :=
    { NT := Fin 1
      initial := 0
      rules := { ⟨0, [.terminal (.inl 0)]⟩ } }
  let val₁ : Fin 2 ⊕ Fin 2 → Multiplicative (ZMod 2)
    | .inl 0 => 1
    | .inr 0 => 1
    | .inl 1 => Multiplicative.ofAdd 1
    | .inr 1 => Multiplicative.ofAdd 1
  let eV₁ : GraphVertex g₁.NT ≃ Fin 2 :=
    { toFun := fun v => match v with | .some _ => 0 | .none => 1
      invFun := fun i => if i = 0 then .some (0 : Fin 1) else .none
      left_inv := fun v => by
        cases v with
        | some a =>
          have ha : a = (0 : Fin 1) := Subsingleton.elim a 0
          subst ha; rfl
        | none => rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  have hr₀ : (⟨0, [.terminal (.inl 0)]⟩ :
      ContextFreeRule (Fin 2 ⊕ Fin 2) (Fin 1)) ∈ g₁.rules :=
    Finset.mem_singleton.mpr rfl
  have hcnf₁ : g₁.IsCNF := by
    intro r hr; rw [Finset.mem_singleton] at hr; subst hr
    exact Or.inl ⟨.inl 0, rfl⟩
  have hred₁ : g₁.IsReduced :=
    ⟨fun (A : Fin 1) => by
      fin_cases A; exact ⟨[.inl 0], ContextFreeGrammar.mem_languageAt_of_terminal_rule hr₀⟩,
     fun (A : Fin 1) => by
      fin_cases A; exact ⟨[.nonterminal (0 : Fin 1)], Relation.ReflTransGen.refl, by simp⟩⟩
  have hne₁ : g₁.language.Nonempty := by
    rw [ContextFreeGrammar.language_eq_languageAt_initial]
    exact hred₁.1 (0 : Fin 1)
  have hne_inv₁ : ∀ a : Fin 2 ⊕ Fin 2, Sum.swap a ≠ a := by decide
  have hgen₁ : Subgroup.closure (Set.range val₁) = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective x
    fin_cases y
    · exact Subgroup.subset_closure ⟨.inl 0, rfl⟩
    · exact Subgroup.subset_closure ⟨.inl 1, rfl⟩
  have hsymm₁ : Language.IsSymmVal val₁ Sum.swap := by
    intro a; rcases a with i | i <;> fin_cases i
    · simp [val₁]
    · simp only [val₁, Sum.swap_inl, ← ofAdd_add]; exact ofAdd_eq_one.mpr (by decide)
    · simp [val₁]
    · simp only [val₁, Sum.swap_inr, ← ofAdd_add]; exact ofAdd_eq_one.mpr (by decide)
  have hdyck₁_all : ∀ {u v : GraphVertex g₁.NT} (π : ArrowWalk (DiagramArc g₁) u v),
      evalWord (walkDyckWord π) = 1 := by
    intro u v π; induction π with
    | nil => rw [walkDyckWord_nil, evalWord_nil]
    | cons p e ih =>
      cases e with
      | termArc r _ a _ =>
        rw [walkDyckWord_cons_termArc, ih]
      | epsArc r _ _ =>
        rw [walkDyckWord_cons_epsArc, ih]
      | binLeftArc r hr _ _ hBC | binRightArc r hr _ _ hBC =>
        have hr' : r ∈ ({ ⟨0, [.terminal (.inl 0)]⟩ } :
            Finset (ContextFreeRule (Fin 2 ⊕ Fin 2) (Fin 1))) := hr
        rw [Finset.mem_singleton] at hr'; rw [hr'] at hBC; simp at hBC
  have hdyck₁ : ∀ π : ArrowWalk (DiagramArc g₁) (.some g₁.initial) .none,
      evalWord (walkDyckWord π) = 1 :=
    fun π => hdyck₁_all π
  have hsub₁ : g₁.language ≤ Language.groupLanguage val₁ := by
    intro w (hw : w ∈ g₁.language)
    rw [ContextFreeGrammar.mem_language_iff] at hw
    have hinv : ∀ s : List (Symbol (Fin 2 ⊕ Fin 2) (Fin 1)),
        g₁.Derives [.nonterminal (0 : Fin 1)] s →
        ∀ a : Fin 2 ⊕ Fin 2, .terminal a ∈ s → val₁ a = 1 := by
      intro s hs; induction hs with
      | refl => simp [val₁]
      | @tail b c _ hbc ih =>
        obtain ⟨r, hr, hrew⟩ := hbc; obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
        rw [Finset.mem_singleton] at hr; subst hr
        intro a ha
        simp only [List.mem_append, List.mem_cons, Symbol.terminal.injEq, List.not_mem_nil,
          or_false] at ha
        rcases ha with (ha | rfl) | ha
        · exact ih a (by simp [ha])
        · rfl
        · exact ih a (by simp [ha])
    have hprod : (w.map val₁).prod = 1 :=
      List.prod_eq_one (fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        exact hinv (w.map .terminal) hw a (List.mem_map.mpr ⟨a, ha, rfl⟩))
    exact (Language.mem_groupLanguage val₁ w).mpr hprod
  have hacc₁ : algorithm44Accepts val₁ g₁ eV₁ := by
    have hsub1 : g₁.languageAt g₁.initial ≤ Language.groupLanguage val₁ := by
      rw [← ContextFreeGrammar.language_eq_languageAt_initial]; exact hsub₁
    exact (languageAt_subset_groupLanguage_iff_algorithm44Accepts_of_dyck_trivial
      hcnf₁.isWeakCNF hred₁ eV₁ hdyck₁).mp hsub1
  have hntZ2 : Nontrivial (Multiplicative (ZMod 2)) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  exact ⟨Fin 2 ⊕ Fin 2, Multiplicative (ZMod 2), inferInstance, inferInstance, hntZ2,
    g₁, inferInstanceAs (Fintype (Fin 1)), inferInstanceAs (DecidableEq (Fin 1)),
    val₁, Sum.swap, 2, eV₁,
    hcnf₁, hred₁, hne₁, Sum.swap_swap, hne_inv₁, hgen₁, hsymm₁,
    ⟨Language.decidablePredGroupLanguage val₁⟩, hacc₁, hsub₁⟩

/-- The computable finite-set decision procedure `alg44Decide` returns `false` on
`counterexampleGrammar` (with decidable equality on `CounterexampleGroup`) despite
`counterexampleGrammar.language ≤ Language.groupLanguage counterexampleVal`. -/
theorem counterexampleGrammar_alg44Decide_false {m : ℕ}
    (eV : GraphVertex counterexampleGrammar.NT ≃ Fin m) :
    @alg44Decide _ _ _ counterexampleGroup_decidableEq counterexampleVal counterexampleGrammar
      (inferInstanceAs (DecidableEq (Fin 4))) m eV = false := by
  let _ : DecidableEq CounterexampleGroup := counterexampleGroup_decidableEq
  rw [Bool.eq_false_iff]
  intro htrue
  exact (counterexampleGrammar_algorithm44_rejects eV).2
    ((alg44Decide_eq_true_iff counterexampleVal counterexampleGrammar eV).mp htrue)

end Papers.arxiv_2602_18305
