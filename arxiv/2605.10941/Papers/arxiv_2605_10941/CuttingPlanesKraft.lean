module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende, David Engström,
   Yassine Ghannane, Duri Andrea Janett, Artur Riazanov, "Average-Case Hardness of
   Binary-Encoded Clique in Proof and Communication Complexity", arXiv:2605.10941,
   https://arxiv.org/abs/2605.10941. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10941.CuttingPlanesAlg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 2 Kraft Bound and Dense Triangle-DAG Lower Bound (Section 4.2)

This module formalizes Lemma 4.4 (`lemma:few x are assigned per node`, via the Algorithm 2
Kraft-inequality recursion) and Theorem 4.2 (`theorem:dense-dag-bound`, repaired to
`IsSymAlmostComplete`) from Section 4 (`sec-binCliqueDagCP.tex`) of de Rezende, Engström,
Ghannane, Janett, and Riazanov, *Average-Case Hardness of Binary-Encoded Clique in Proof and
Communication Complexity* (`arXiv:2605.10941`).

## Main results

* `Papers.arxiv_2605_10941.lemma_few_assigned_per_node` (`lemma:few x are assigned per node`):
  every node receives at most `2^(-q) * |X ⊔ Y|` inputs under symmetric `s`-almost-completeness.
* `Papers.arxiv_2605_10941.theorem_dense_dag_bound` (`theorem:dense-dag-bound`, repaired to
  `IsSymAlmostComplete`): every `TriangleDAG` solving the bipartite block-clique search problem
  requires size at least `2^(q - 2)`.
-/

public section

namespace Papers.arxiv_2605_10941

open Finset Cslib.Logic.PL

/-! ### Algorithm 2 Kraft-Inequality Bound and Lemma 4.4 (`lemma:few x are assigned per node`) -/

section Algorithm2Kraft

/-- Set of `x ∈ halfCyl F val` for which no block set `B ⊇ F` of size `≤ q` covers `T^x`. -/
private noncomputable def highBWX {k h : ℕ}
    (G : SimpleGraph (Fin k × (Fin (2 * h) → Bool)))
    (T : Finset (HalfAssign k h × HalfAssign k h))
    (F : Finset (Fin k)) (val : Fin k → Fin h → Bool) (q : ℝ) :
    Finset (HalfAssign k h) := by
  classical
  exact (halfCyl F val).filter fun x ↦
    ∀ B : Finset (Fin k), F ⊆ B → HasBlockCoverX G (T : Set _) x B → q < (B.card : ℝ)

/-- Core Kraft-inequality induction underlying Algorithm 2 (`alg:2`, `claim:size-bound`, and
`lemma:few x are assigned per node`, `sec-binCliqueDagCP.tex:167-299`). -/
private theorem highBWX_card_le {k h : ℕ}
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))} {s q : ℝ}
    (hs : 0 ≤ s) (hq : 0 < q) (hqs : 8 * q ^ 2 * s ≤ (2 ^ h : ℝ))
    (hG : IsSymAlmostComplete G s)
    (b : HalfAssign k h → ℝ)
    (nT : ℕ) :
    ∀ (T : Finset (HalfAssign k h × HalfAssign k h)),
      T.card ≤ nT →
      ∀ (F : Finset (Fin k)) (val : Fin k → Fin h → Bool),
        (∀ p ∈ T, p.1 ∈ halfCyl F val) →
        (∀ p ∈ T, ∀ p' ∈ T, b p.2 ≤ b p'.2 → (p.1, p'.2) ∈ T) →
        (∀ y : HalfAssign k h, ∃ B : Finset (Fin k),
          (B.card : ℝ) ≤ 2 * q ∧ HasBlockCoverY G (T : Set _) y B) →
        ((highBWX G T F val q).card : ℝ) ≤
          (Fintype.card (HalfAssign k h) : ℝ) * (2 / (2 ^ h : ℝ)) ^ F.card * (2 : ℝ) ^ (-q) := by
  classical
  induction nT using Nat.strong_induction_on with
  | ind nT ih =>
    intro T hTcard F val hTcyl hTtri hTbw
    let m : ℝ := (2 ^ h : ℝ)
    have hm_pos : 0 < m := by positivity
    -- Case 1: `q < F.card` — base bound directly from `|halfCyl F val| = |X| / m^|F|`.
    by_cases hFq : q < (F.card : ℝ)
    · have hsub : highBWX G T F val q ⊆ halfCyl F val := Finset.filter_subset _ _
      have hcyl : ((halfCyl F val).card : ℝ) =
          (Fintype.card (HalfAssign k h) : ℝ) / m ^ F.card := by
        have hnat : ((halfCyl F val).card : ℝ) * m ^ F.card =
            (Fintype.card (HalfAssign k h) : ℝ) := by
          dsimp only [m]
          exact_mod_cast card_halfCyl F val
        exact eq_div_of_mul_eq (ne_of_gt (pow_pos hm_pos F.card)) hnat
      have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ (F.card : ℝ) * (2 : ℝ) ^ (-q) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        exact Real.one_le_rpow (by norm_num) (by linarith)
      have hrew : (Fintype.card (HalfAssign k h) : ℝ) / m ^ F.card *
          ((2 : ℝ) ^ (F.card : ℝ) * (2 : ℝ) ^ (-q)) =
          (Fintype.card (HalfAssign k h) : ℝ) * (2 / m) ^ F.card * (2 : ℝ) ^ (-q) := by
        rw [Real.rpow_natCast, div_pow]
        field_simp [ne_of_gt (pow_pos hm_pos F.card)]
      calc ((highBWX G T F val q).card : ℝ)
          ≤ ((halfCyl F val).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ = (Fintype.card (HalfAssign k h) : ℝ) / m ^ F.card := hcyl
        _ ≤ (Fintype.card (HalfAssign k h) : ℝ) / m ^ F.card *
              ((2 : ℝ) ^ (F.card : ℝ) * (2 : ℝ) ^ (-q)) :=
            le_mul_of_one_le_right (by positivity) hpow2
        _ = (Fintype.card (HalfAssign k h) : ℝ) * (2 / m) ^ F.card * (2 : ℝ) ^ (-q) := hrew
    -- Case 2: `F.card ≤ q` and `T = ∅`.
    push Not at hFq
    by_cases hTe : T = ∅
    · have hemp : highBWX G T F val q = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hcov : HasBlockCoverX G (T : Set _) x F :=
          ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), fun y hy ↦ by
            rw [hTe] at hy; exact absurd hy (Finset.notMem_empty _)⟩
        have hbad := (Finset.mem_filter.1 hx).2 F Subset.rfl hcov
        linarith
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
    -- Case 3: `F.card ≤ q` and `T.Nonempty`. Pick `p₀ ∈ T` maximizing `b p₀.2`.
    have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.2 hTe
    obtain ⟨p₀, hp₀T, hp₀max⟩ := Finset.exists_max_image T (fun p ↦ b p.2) hTne
    let y₀ := p₀.2
    have hproj_y₀ : ∀ p ∈ T, (p.1, y₀) ∈ T := fun p hp ↦
      hTtri p hp p₀ hp₀T (hp₀max p hp)
    obtain ⟨B_S, hB_S_card, S, hSB, hScov⟩ := hTbw y₀
    let S₀ : Finset (NonEdgePair G) :=
      (S.image NonEdgePair.orient).filter fun r ↦ ∃ x, (x, y₀) ∈ T ∧ (x, y₀) ∈ r.rect
    have hS₀_cov : ∀ x, (x, y₀) ∈ T → ∃ r ∈ S₀, (x, y₀) ∈ r.rect := by
      intro x hx
      obtain ⟨r, hrS, hxy⟩ := hScov x hx
      rw [← r.orient_rect] at hxy
      exact ⟨r.orient, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hrS, x, hx, hxy⟩, hxy⟩
    let childT : NonEdgePair G → Finset (HalfAssign k h × HalfAssign k h) :=
      fun r ↦ T.filter fun p ↦ p.1 ∈ r.XSet ∧ p.2 ∉ r.YSet
    have hchild_lt : ∀ r ∈ S₀, (childT r).card < T.card := by
      intro r hr
      obtain ⟨x_w, hxwT, hxwR⟩ := (Finset.mem_filter.1 hr).2
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, ?_⟩)
      intro heq
      have hmem : (x_w, y₀) ∈ childT r := heq ▸ hxwT
      exact (Finset.mem_filter.1 hmem).2.2 hxwR.2
    have hchild_tri : ∀ r : NonEdgePair G,
        ∀ p ∈ childT r, ∀ p' ∈ childT r, b p.2 ≤ b p'.2 → (p.1, p'.2) ∈ childT r := by
      intro r p hp p' hp' hble
      obtain ⟨hpT, hpx, _⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp'T, _, hp'y⟩ := Finset.mem_filter.1 hp'
      exact Finset.mem_filter.2 ⟨hTtri p hpT p' hp'T hble, hpx, hp'y⟩
    have hchild_bw : ∀ r : NonEdgePair G, ∀ y : HalfAssign k h,
        ∃ B : Finset (Fin k), (B.card : ℝ) ≤ 2 * q ∧ HasBlockCoverY G (childT r : Set _) y B := by
      intro r y
      obtain ⟨B, hBc, S', hS'B, hS'c⟩ := hTbw y
      exact ⟨B, hBc, S', hS'B, fun x hx ↦ hS'c x (Finset.filter_subset _ _ hx)⟩
    -- Subcase 3a: Some `r ∈ S₀` has `r.blocks ⊆ F` (same block-depth single child).
    by_cases hsame : ∃ r ∈ S₀, r.blocks ⊆ F
    · obtain ⟨r, hrS₀, hrF⟩ := hsame
      obtain ⟨x_w, hxwT, hxwR⟩ := (Finset.mem_filter.1 hrS₀).2
      have hxwCyl : x_w ∈ halfCyl F val := hTcyl (x_w, y₀) hxwT
      have hall_X : ∀ x ∈ halfCyl F val, x ∈ r.XSet := by
        intro x hx
        have hxf := mem_halfCyl_iff.1 hx
        have hxwf := mem_halfCyl_iff.1 hxwCyl
        have hiF : r.i ∈ F := hrF r.i_mem_blocks
        have hjF : r.j ∈ F := hrF r.j_mem_blocks
        exact ⟨(hxf r.i hiF).trans ((hxwf r.i hiF).symm.trans hxwR.1.1),
               (hxf r.j hjF).trans ((hxwf r.j hjF).symm.trans hxwR.1.2)⟩
      have hsub_high : highBWX G T F val q ⊆ highBWX G (childT r) F val q := by
        intro x hx
        obtain ⟨hxCyl, hxBad⟩ := Finset.mem_filter.1 hx
        refine Finset.mem_filter.2 ⟨hxCyl, fun B hFB hBcov ↦ ?_⟩
        apply hxBad B hFB
        obtain ⟨S', hS'B, hS'c⟩ := hBcov
        refine ⟨insert r S', ?_, fun y hyT ↦ ?_⟩
        · intro r' hr'
          rcases Finset.mem_insert.1 hr' with rfl | hr'S
          · exact hrF.trans hFB
          · exact hS'B r' hr'S
        · by_cases hyR : y ∈ r.YSet
          · exact ⟨r, Finset.mem_insert_self r S', hall_X x hxCyl, hyR⟩
          · obtain ⟨r', hr'S, hmem⟩ := hS'c y
              (Finset.mem_filter.2 ⟨hyT, hall_X x hxCyl, hyR⟩)
            exact ⟨r', Finset.mem_insert_of_mem hr'S, hmem⟩
      have hih := ih (childT r).card (lt_of_lt_of_le (hchild_lt r hrS₀) hTcard)
        (childT r) le_rfl F val
        (fun p hp ↦ hTcyl p (Finset.filter_subset _ _ hp)) (hchild_tri r) (hchild_bw r)
      exact (Nat.cast_le.2 (Finset.card_le_card hsub_high)).trans hih
    -- Subcase 3b: No `r ∈ S₀` has `r.blocks ⊆ F`. Every child strictly increases `|F|` by 1 or 2.
    push Not at hsame
    let valChild : NonEdgePair G → Fin k → Fin h → Bool := fun r t ↦
      if t = r.i then r.x_i else if t = r.j then r.x_j else val t
    have hchild_cyl : ∀ r ∈ S₀, ∀ p ∈ childT r, p.1 ∈ halfCyl (F ∪ r.blocks) (valChild r) := by
      intro r _ p hp
      obtain ⟨hpT, hpx, _⟩ := Finset.mem_filter.1 hp
      have hpF := mem_halfCyl_iff.1 (hTcyl p hpT)
      refine mem_halfCyl_iff.2 fun t ht ↦ ?_
      dsimp only [valChild]
      by_cases hti : t = r.i
      · subst hti; simp [hpx.1]
      · by_cases htj : t = r.j
        · subst htj; simp [hti, hpx.2]
        · have htF : t ∈ F := by
            rcases Finset.mem_union.1 ht with h1 | h2
            · exact h1
            · rcases (r.mem_blocks_iff t).1 h2 with rfl | rfl <;> contradiction
          simp [hti, htj, hpF t htF]
    have hcov_high : highBWX G T F val q ⊆
        S₀.biUnion fun r ↦ highBWX G (childT r) (F ∪ r.blocks) (valChild r) q := by
      intro x hx
      obtain ⟨hxCyl, hxBad⟩ := Finset.mem_filter.1 hx
      have hex_y : ∃ y, (x, y) ∈ T := by
        by_contra hno
        push Not at hno
        have hcov : HasBlockCoverX G (T : Set _) x F :=
          ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), fun y hy ↦ absurd hy (hno y)⟩
        have hlt := hxBad F Subset.rfl hcov
        linarith
      obtain ⟨y₁, hy₁T⟩ := hex_y
      have hxy₀ : (x, y₀) ∈ T := hproj_y₀ (x, y₁) hy₁T
      obtain ⟨r, hrS₀, hxy₀R⟩ := hS₀_cov x hxy₀
      refine Finset.mem_biUnion.2 ⟨r, hrS₀, Finset.mem_filter.2 ⟨?_, ?_⟩⟩
      · refine mem_halfCyl_iff.2 fun t ht ↦ ?_
        have hxF := mem_halfCyl_iff.1 hxCyl
        dsimp only [valChild]
        by_cases hti : t = r.i
        · subst hti; simp [hxy₀R.1.1]
        · by_cases htj : t = r.j
          · subst htj; simp [hti, hxy₀R.1.2]
          · have htF : t ∈ F := by
              rcases Finset.mem_union.1 ht with h1 | h2
              · exact h1
              · rcases (r.mem_blocks_iff t).1 h2 with rfl | rfl <;> contradiction
            simp [hti, htj, hxF t htF]
      · intro B hFrB hBcov
        apply hxBad B (Finset.subset_union_left.trans hFrB)
        obtain ⟨S', hS'B, hS'c⟩ := hBcov
        refine ⟨insert r S', ?_, fun y hyT ↦ ?_⟩
        · intro r' hr'
          rcases Finset.mem_insert.1 hr' with rfl | hr'S
          · exact Finset.subset_union_right.trans hFrB
          · exact hS'B r' hr'S
        · by_cases hyR : y ∈ r.YSet
          · exact ⟨r, Finset.mem_insert_self r S', hxy₀R.1, hyR⟩
          · obtain ⟨r', hr'S, hmem⟩ := hS'c y
              (Finset.mem_filter.2 ⟨hyT, hxy₀R.1, hyR⟩)
            exact ⟨r', Finset.mem_insert_of_mem hr'S, hmem⟩
    let S₁ : Finset (NonEdgePair G) := S₀.filter fun r ↦ (F ∪ r.blocks).card = F.card + 1
    let S₂ : Finset (NonEdgePair G) := S₀.filter fun r ↦ (F ∪ r.blocks).card = F.card + 2
    have hS₁₂_disj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      have h1 := (Finset.mem_filter.1 hr1).2
      have h2 := (Finset.mem_filter.1 hr2).2
      omega
    have hS₀_part : S₀ = S₁ ∪ S₂ := by
      ext r
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hr
        have hnot := hsame r hr
        have hpair : r.blocks = {r.i, r.j} := rfl
        by_cases hi : r.i ∈ F <;> by_cases hj : r.j ∈ F
        · exfalso; apply hnot
          intro t ht
          rw [hpair, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact hi
          · exact hj
        · left; refine ⟨hr, ?_⟩
          have h1 : F ∪ {r.i, r.j} = insert r.j F := by
            ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (ht | rfl | rfl)
              · exact Or.inr ht
              · exact Or.inr hi
              · exact Or.inl rfl
            · rintro (rfl | ht)
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl ht
          rw [hpair, h1, Finset.card_insert_of_notMem hj]
        · left; refine ⟨hr, ?_⟩
          have h1 : F ∪ {r.i, r.j} = insert r.i F := by
            ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (ht | rfl | rfl)
              · exact Or.inr ht
              · exact Or.inl rfl
              · exact Or.inr hj
            · rintro (rfl | ht)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl ht
          rw [hpair, h1, Finset.card_insert_of_notMem hi]
        · right; refine ⟨hr, ?_⟩
          have h1 : F ∪ {r.i, r.j} = insert r.i (insert r.j F) := by
            ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
          have hi' : r.i ∉ insert r.j F := by
            simp [Finset.mem_insert, r.hij, hi]
          rw [hpair, h1, Finset.card_insert_of_notMem hi', Finset.card_insert_of_notMem hj]
      · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
    let A : Finset (Fin k) := B_S ∩ F
    let C : Finset (Fin k) := B_S \ F
    have hAC_sum : A.card + C.card = B_S.card := Finset.card_inter_add_card_sdiff B_S F
    have hS₁_card : (S₁.card : ℝ) ≤ (A.card : ℝ) * (C.card : ℝ) * s := by
      let f₁ : NonEdgePair G → Fin k × Fin k × (Fin h → Bool) := fun r ↦
        if r.i ∈ F then (r.i, r.j, r.x_j) else (r.j, r.i, r.x_i)
      have hf₁_inj : Set.InjOn f₁ S₁ := by
        intro r₁ hr₁ r₂ hr₂ hfeq
        have hr₁₀ := (Finset.mem_filter.1 hr₁).1
        have hr₂₀ := (Finset.mem_filter.1 hr₂).1
        obtain ⟨himg₁, x₁, hx₁T, hx₁R⟩ := Finset.mem_filter.1 hr₁₀
        obtain ⟨himg₂, x₂, hx₂T, hx₂R⟩ := Finset.mem_filter.1 hr₂₀
        obtain ⟨r₁', _, rfl⟩ := Finset.mem_image.1 himg₁
        obtain ⟨r₂', _, rfl⟩ := Finset.mem_image.1 himg₂
        have hlt₁ := r₁'.orient_lt
        have hlt₂ := r₂'.orient_lt
        have hx₁F := mem_halfCyl_iff.1 (hTcyl (x₁, y₀) hx₁T)
        have hx₂F := mem_halfCyl_iff.1 (hTcyl (x₂, y₀) hx₂T)
        have hmem_pair : ({r₁'.orient.i, r₁'.orient.j} : Finset (Fin k)) =
            {r₂'.orient.i, r₂'.orient.j} := by
          dsimp only [f₁] at hfeq
          split_ifs at hfeq with h1 h2 h2 <;>
            simp only [Prod.mk.injEq] at hfeq
          · rw [hfeq.1, hfeq.2.1]
          · rw [hfeq.1, hfeq.2.1, Finset.pair_comm]
          · rw [hfeq.1, hfeq.2.1, Finset.pair_comm]
          · rw [hfeq.1, hfeq.2.1]
        have hi_eq : r₁'.orient.i = r₂'.orient.i := by
          have hm1 : r₁'.orient.i ∈ ({r₂'.orient.i, r₂'.orient.j} : Finset (Fin k)) := by
            rw [← hmem_pair]; simp
          have hm2 : r₂'.orient.i ∈ ({r₁'.orient.i, r₁'.orient.j} : Finset (Fin k)) := by
            rw [hmem_pair]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
          rcases hm1 with h | h <;> rcases hm2 with h' | h'
          · exact h
          · exact h
          · exact h'.symm
          · exfalso; exact lt_asymm hlt₁ (h ▸ h' ▸ hlt₂)
        have hj_eq : r₁'.orient.j = r₂'.orient.j := by
          have hm1 : r₁'.orient.j ∈ ({r₂'.orient.i, r₂'.orient.j} : Finset (Fin k)) := by
            rw [← hmem_pair]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
          rcases hm1 with h | h
          · exfalso; rw [hi_eq, h] at hlt₁; exact lt_irrefl _ hlt₁
          · exact h
        have hyi_eq : r₁'.orient.y_i = r₂'.orient.y_i := by
          rw [← hx₁R.2.1, ← hx₂R.2.1, hi_eq]
        have hyj_eq : r₁'.orient.y_j = r₂'.orient.y_j := by
          rw [← hx₁R.2.2, ← hx₂R.2.2, hj_eq]
        have hxi_xj : r₁'.orient.x_i = r₂'.orient.x_i ∧ r₁'.orient.x_j = r₂'.orient.x_j := by
          dsimp only [f₁] at hfeq
          by_cases hi1 : r₁'.orient.i ∈ F
          · have hi2 : r₂'.orient.i ∈ F := hi_eq ▸ hi1
            simp only [hi1, hi2, ↓reduceIte, Prod.mk.injEq] at hfeq
            refine ⟨?_, hfeq.2.2⟩
            rw [← hx₁R.1.1, ← hx₂R.1.1, hx₁F _ hi1, hx₂F _ hi2, hi_eq]
          · have hi2 : r₂'.orient.i ∉ F := fun h ↦ hi1 (hi_eq.symm ▸ h)
            simp only [hi1, hi2, ↓reduceIte, Prod.mk.injEq] at hfeq
            have hj1 : r₁'.orient.j ∈ F := by
              by_contra hnj
              have hcard := (Finset.mem_filter.1 hr₁).2
              have h1 : F ∪ r₁'.orient.blocks = insert r₁'.orient.i (insert r₁'.orient.j F) := by
                ext t
                simp only [Finset.mem_union, Finset.mem_insert, NonEdgePair.mem_blocks_iff]
                tauto
              have hi' : r₁'.orient.i ∉ insert r₁'.orient.j F := by
                simp [r₁'.orient.hij, hi1]
              rw [h1, Finset.card_insert_of_notMem hi', Finset.card_insert_of_notMem hnj] at hcard
              omega
            have hj2 : r₂'.orient.j ∈ F := hj_eq ▸ hj1
            refine ⟨hfeq.2.2, ?_⟩
            rw [← hx₁R.1.2, ← hx₂R.1.2, hx₁F _ hj1, hx₂F _ hj2, hj_eq]
        exact NonEdgePair.ext hi_eq hj_eq hxi_xj.1 hyi_eq hxi_xj.2 hyj_eq
      let target₁ : Finset (Fin k × Fin k × (Fin h → Bool)) :=
        A.biUnion fun a ↦ C.biUnion fun c ↦
          (Finset.univ.filter fun x_c : Fin h → Bool ↦
            ¬ G.Adj (mkHalfVertex a (val a) (blockPart y₀ a))
              (mkHalfVertex c x_c (blockPart y₀ c))).image fun x_c ↦ (a, c, x_c)
      have hsub₁ : S₁.image f₁ ⊆ target₁ := by
        intro w hw
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hw
        obtain ⟨hr₀, hcard₁⟩ := Finset.mem_filter.1 hr
        obtain ⟨himg, x_w, hxwT, hxwR⟩ := Finset.mem_filter.1 hr₀
        obtain ⟨r', hr'S, rfl⟩ := Finset.mem_image.1 himg
        have hblk : r'.orient.blocks ⊆ B_S := by
          rw [r'.orient_blocks]; exact hSB r' hr'S
        have hiB : r'.orient.i ∈ B_S := hblk r'.orient.i_mem_blocks
        have hjB : r'.orient.j ∈ B_S := hblk r'.orient.j_mem_blocks
        have hxwF := mem_halfCyl_iff.1 (hTcyl (x_w, y₀) hxwT)
        dsimp only [f₁]
        by_cases hi : r'.orient.i ∈ F
        · have hnj : r'.orient.j ∉ F := by
            intro hj
            apply hsame r'.orient hr₀
            intro t ht
            rcases (r'.orient.mem_blocks_iff t).1 ht with rfl | rfl
            · exact hi
            · exact hj
          simp only [hi, ↓reduceIte]
          refine Finset.mem_biUnion.2 ⟨r'.orient.i, Finset.mem_inter.2 ⟨hiB, hi⟩, ?_⟩
          refine Finset.mem_biUnion.2 ⟨r'.orient.j, Finset.mem_sdiff.2 ⟨hjB, hnj⟩, ?_⟩
          refine Finset.mem_image.2 ⟨r'.orient.x_j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
            rfl⟩
          rw [← hxwF _ hi, hxwR.1.1, hxwR.2.1, hxwR.2.2]
          exact r'.orient.nonAdj
        · have hj : r'.orient.j ∈ F := by
            by_contra hnj
            have h1 : F ∪ r'.orient.blocks = insert r'.orient.i (insert r'.orient.j F) := by
              ext t
              simp only [Finset.mem_union, Finset.mem_insert, NonEdgePair.mem_blocks_iff]
              tauto
            have hi' : r'.orient.i ∉ insert r'.orient.j F := by simp [r'.orient.hij, hi]
            rw [h1, Finset.card_insert_of_notMem hi', Finset.card_insert_of_notMem hnj] at hcard₁
            omega
          simp only [hi, ↓reduceIte]
          refine Finset.mem_biUnion.2 ⟨r'.orient.j, Finset.mem_inter.2 ⟨hjB, hj⟩, ?_⟩
          refine Finset.mem_biUnion.2 ⟨r'.orient.i, Finset.mem_sdiff.2 ⟨hiB, hi⟩, ?_⟩
          refine Finset.mem_image.2 ⟨r'.orient.x_i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
            rfl⟩
          rw [← hxwF _ hj, hxwR.1.2, hxwR.2.2, hxwR.2.1]
          exact fun hadj ↦ r'.orient.nonAdj ((G.adj_comm _ _).1 hadj)
      have hcard₁_le : S₁.card ≤ target₁.card := by
        rw [← Finset.card_image_of_injOn hf₁_inj]
        exact Finset.card_le_card hsub₁
      have ht₁_le : (target₁.card : ℝ) ≤ (A.card : ℝ) * (C.card : ℝ) * s := by
        have hnat : target₁.card ≤ ∑ a ∈ A, ∑ c ∈ C,
            (Finset.univ.filter fun x_c : Fin h → Bool ↦
              ¬ G.Adj (mkHalfVertex a (val a) (blockPart y₀ a))
                (mkHalfVertex c x_c (blockPart y₀ c))).card := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ ↦ ?_)
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ ↦ ?_)
          exact Finset.card_image_le
        have hcast : (target₁.card : ℝ) ≤ ∑ a ∈ A, ∑ c ∈ C,
            ((Finset.univ.filter fun x_c : Fin h → Bool ↦
              ¬ G.Adj (mkHalfVertex a (val a) (blockPart y₀ a))
                (mkHalfVertex c x_c (blockPart y₀ c))).card : ℝ) := by exact_mod_cast hnat
        refine hcast.trans ?_
        calc ∑ a ∈ A, ∑ c ∈ C, _
            ≤ ∑ a ∈ A, ∑ _c ∈ C, s := by
              refine Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun c hc ↦ ?_
              have hac : a ≠ c := fun h ↦
                (Finset.mem_sdiff.1 hc).2 (h ▸ (Finset.mem_inter.1 ha).2)
              exact hG.card_nonAdj_left_le hac (val a) (blockPart y₀ a) (blockPart y₀ c)
          _ = (A.card : ℝ) * (C.card : ℝ) * s := by simp [mul_assoc]
      exact (Nat.cast_le.2 hcard₁_le).trans ht₁_le
    have hS₂_card : (S₂.card : ℝ) ≤ (C.card : ℝ) ^ 2 / 2 * m * s := by
      let pairsC := (C ×ˢ C).filter fun p : Fin k × Fin k ↦ p.1 < p.2
      let f₂ : NonEdgePair G → (Fin k × Fin k) × (Fin h → Bool) × (Fin h → Bool) :=
        fun r ↦ ((r.i, r.j), r.x_i, r.x_j)
      have hf₂_inj : Set.InjOn f₂ S₂ := by
        intro r₁ hr₁ r₂ hr₂ hfeq
        obtain ⟨_, x₁, _, hx₁R⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hr₁).1
        obtain ⟨_, x₂, _, hx₂R⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hr₂).1
        simp only [f₂, Prod.mk.injEq] at hfeq
        obtain ⟨⟨hi, hj⟩, hxi, hxj⟩ := hfeq
        have hyi : r₁.y_i = r₂.y_i := by rw [← hx₁R.2.1, ← hx₂R.2.1, hi]
        have hyj : r₁.y_j = r₂.y_j := by rw [← hx₁R.2.2, ← hx₂R.2.2, hj]
        exact NonEdgePair.ext hi hj hxi hyi hxj hyj
      let target₂ : Finset ((Fin k × Fin k) × (Fin h → Bool) × (Fin h → Bool)) :=
        pairsC.biUnion fun ij ↦
          (Finset.univ : Finset (Fin h → Bool)).biUnion fun x_i ↦
            (Finset.univ.filter fun x_j : Fin h → Bool ↦
              ¬ G.Adj (mkHalfVertex ij.1 x_i (blockPart y₀ ij.1))
                (mkHalfVertex ij.2 x_j (blockPart y₀ ij.2))).image fun x_j ↦ (ij, x_i, x_j)
      have hsub₂ : S₂.image f₂ ⊆ target₂ := by
        intro w hw
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hw
        obtain ⟨hr₀, hcard₂⟩ := Finset.mem_filter.1 hr
        obtain ⟨himg, _, _, hxwR⟩ := Finset.mem_filter.1 hr₀
        obtain ⟨r', hr'S, rfl⟩ := Finset.mem_image.1 himg
        have hblk : r'.orient.blocks ⊆ B_S := by
          rw [r'.orient_blocks]; exact hSB r' hr'S
        have hiB : r'.orient.i ∈ B_S := hblk r'.orient.i_mem_blocks
        have hjB : r'.orient.j ∈ B_S := hblk r'.orient.j_mem_blocks
        have hni : r'.orient.i ∉ F := by
          intro hi
          have hle : (F ∪ r'.orient.blocks).card ≤ F.card + 1 := by
            have h1 : F ∪ r'.orient.blocks ⊆ insert r'.orient.j F := by
              intro t ht
              simp only [Finset.mem_union, Finset.mem_insert, NonEdgePair.mem_blocks_iff] at ht ⊢
              rcases ht with h | rfl | rfl
              · exact Or.inr h
              · exact Or.inr hi
              · exact Or.inl rfl
            exact (Finset.card_le_card h1).trans (Finset.card_insert_le _ _)
          omega
        have hnj : r'.orient.j ∉ F := by
          intro hj
          have hle : (F ∪ r'.orient.blocks).card ≤ F.card + 1 := by
            have h1 : F ∪ r'.orient.blocks ⊆ insert r'.orient.i F := by
              intro t ht
              simp only [Finset.mem_union, Finset.mem_insert, NonEdgePair.mem_blocks_iff] at ht ⊢
              rcases ht with h | rfl | rfl
              · exact Or.inr h
              · exact Or.inl rfl
              · exact Or.inr hj
            exact (Finset.card_le_card h1).trans (Finset.card_insert_le _ _)
          omega
        refine Finset.mem_biUnion.2 ⟨(r'.orient.i, r'.orient.j),
          Finset.mem_filter.2 ⟨Finset.mem_product.2
            ⟨Finset.mem_sdiff.2 ⟨hiB, hni⟩, Finset.mem_sdiff.2 ⟨hjB, hnj⟩⟩,
            r'.orient_lt⟩, ?_⟩
        refine Finset.mem_biUnion.2 ⟨r'.orient.x_i, Finset.mem_univ _, ?_⟩
        refine Finset.mem_image.2 ⟨r'.orient.x_j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [hxwR.2.1, hxwR.2.2]
        exact r'.orient.nonAdj
      have hcard₂_le : S₂.card ≤ target₂.card := by
        rw [← Finset.card_image_of_injOn hf₂_inj]
        exact Finset.card_le_card hsub₂
      have ht₂_le : (target₂.card : ℝ) ≤ (pairsC.card : ℝ) * m * s := by
        have hnat : target₂.card ≤ ∑ ij ∈ pairsC, ∑ x_i : Fin h → Bool,
            (Finset.univ.filter fun x_j : Fin h → Bool ↦
              ¬ G.Adj (mkHalfVertex ij.1 x_i (blockPart y₀ ij.1))
                (mkHalfVertex ij.2 x_j (blockPart y₀ ij.2))).card := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ij _ ↦ ?_)
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x_i _ ↦ ?_)
          exact Finset.card_image_le
        have hcast : (target₂.card : ℝ) ≤ ∑ ij ∈ pairsC, ∑ x_i : Fin h → Bool,
            ((Finset.univ.filter fun x_j : Fin h → Bool ↦
              ¬ G.Adj (mkHalfVertex ij.1 x_i (blockPart y₀ ij.1))
                (mkHalfVertex ij.2 x_j (blockPart y₀ ij.2))).card : ℝ) := by exact_mod_cast hnat
        refine hcast.trans ?_
        have hinner : ∀ ij ∈ pairsC,
            (∑ x_i : Fin h → Bool, ((Finset.univ.filter fun x_j : Fin h → Bool ↦
              ¬ G.Adj (mkHalfVertex ij.1 x_i (blockPart y₀ ij.1))
                (mkHalfVertex ij.2 x_j (blockPart y₀ ij.2))).card : ℝ)) ≤ m * s := by
          intro ij hij
          have hne : ij.1 ≠ ij.2 := ne_of_lt (Finset.mem_filter.1 hij).2
          calc ∑ x_i : Fin h → Bool, _
              ≤ ∑ _x_i : Fin h → Bool, s := Finset.sum_le_sum fun x_i _ ↦
                hG.card_nonAdj_left_le hne x_i (blockPart y₀ ij.1) (blockPart y₀ ij.2)
            _ = m * s := by simp [m]
        calc ∑ ij ∈ pairsC, _
            ≤ ∑ _ij ∈ pairsC, (m * s) := Finset.sum_le_sum hinner
          _ = (pairsC.card : ℝ) * m * s := by simp [mul_assoc]
      have hpairsC_le : (pairsC.card : ℝ) ≤ (C.card : ℝ) ^ 2 / 2 := by
        have hnat : (2 * pairsC.card : ℝ) ≤ (C.card : ℝ) * (C.card : ℝ) := by
          exact_mod_cast card_ordered_pairs_mul_two_le C
        nlinarith
      calc (S₂.card : ℝ) ≤ (target₂.card : ℝ) := by exact_mod_cast hcard₂_le
        _ ≤ (pairsC.card : ℝ) * m * s := ht₂_le
        _ ≤ (C.card : ℝ) ^ 2 / 2 * m * s := by gcongr
    let W : ℝ := (Fintype.card (HalfAssign k h) : ℝ) * (2 / m) ^ F.card * (2 : ℝ) ^ (-q)
    have hW_nn : 0 ≤ W := by positivity
    have hsum_le : ((highBWX G T F val q).card : ℝ) ≤
        ∑ r ∈ S₁, ((highBWX G (childT r) (F ∪ r.blocks) (valChild r) q).card : ℝ) +
        ∑ r ∈ S₂, ((highBWX G (childT r) (F ∪ r.blocks) (valChild r) q).card : ℝ) := by
      have hnat : (highBWX G T F val q).card ≤
          ∑ r ∈ S₁, (highBWX G (childT r) (F ∪ r.blocks) (valChild r) q).card +
          ∑ r ∈ S₂, (highBWX G (childT r) (F ∪ r.blocks) (valChild r) q).card := by
        calc (highBWX G T F val q).card
            ≤ (S₀.biUnion fun r ↦
                highBWX G (childT r) (F ∪ r.blocks) (valChild r) q).card :=
              Finset.card_le_card hcov_high
          _ ≤ ∑ r ∈ S₀, (highBWX G (childT r) (F ∪ r.blocks) (valChild r) q).card :=
              Finset.card_biUnion_le
          _ = ∑ r ∈ S₁, (highBWX G (childT r) (F ∪ r.blocks) (valChild r) q).card +
              ∑ r ∈ S₂, (highBWX G (childT r) (F ∪ r.blocks) (valChild r) q).card := by
              rw [hS₀_part, Finset.sum_union hS₁₂_disj]
      exact_mod_cast hnat
    have hsum₁ : (∑ r ∈ S₁, ((highBWX G (childT r) (F ∪ r.blocks) (valChild r) q).card : ℝ)) ≤
        (S₁.card : ℝ) * (W * (2 / m)) := by
      calc ∑ r ∈ S₁, _
          ≤ ∑ _r ∈ S₁, (W * (2 / m)) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hr₀ := (Finset.mem_filter.1 hr).1
            have hc1 := (Finset.mem_filter.1 hr).2
            have hih := ih (childT r).card (lt_of_lt_of_le (hchild_lt r hr₀) hTcard)
              (childT r) le_rfl (F ∪ r.blocks) (valChild r) (hchild_cyl r hr₀)
              (hchild_tri r) (hchild_bw r)
            rw [hc1, pow_succ] at hih
            have heq : (Fintype.card (HalfAssign k h) : ℝ) *
                ((2 / m) ^ F.card * (2 / m)) * (2 : ℝ) ^ (-q) = W * (2 / m) := by
              dsimp only [W]; ring
            linarith
        _ = (S₁.card : ℝ) * (W * (2 / m)) := by simp
    have hsum₂ : (∑ r ∈ S₂, ((highBWX G (childT r) (F ∪ r.blocks) (valChild r) q).card : ℝ)) ≤
        (S₂.card : ℝ) * (W * (2 / m) ^ 2) := by
      calc ∑ r ∈ S₂, _
          ≤ ∑ _r ∈ S₂, (W * (2 / m) ^ 2) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hr₀ := (Finset.mem_filter.1 hr).1
            have hc2 := (Finset.mem_filter.1 hr).2
            have hih := ih (childT r).card (lt_of_lt_of_le (hchild_lt r hr₀) hTcard)
              (childT r) le_rfl (F ∪ r.blocks) (valChild r) (hchild_cyl r hr₀)
              (hchild_tri r) (hchild_bw r)
            rw [hc2, pow_add] at hih
            have heq : (Fintype.card (HalfAssign k h) : ℝ) *
                ((2 / m) ^ F.card * (2 / m) ^ 2) * (2 : ℝ) ^ (-q) = W * (2 / m) ^ 2 := by
              dsimp only [W]; ring
            linarith
        _ = (S₂.card : ℝ) * (W * (2 / m) ^ 2) := by simp
    have hkraft : (S₁.card : ℝ) * (2 / m) + (S₂.card : ℝ) * (2 / m) ^ 2 ≤ 1 := by
      have hAC_r : (A.card : ℝ) + (C.card : ℝ) ≤ 2 * q := by
        have h1 : (A.card : ℝ) + (C.card : ℝ) = (B_S.card : ℝ) := by exact_mod_cast hAC_sum
        linarith
      have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
      have hC_nn : (0 : ℝ) ≤ (C.card : ℝ) := Nat.cast_nonneg _
      have hC_le : (C.card : ℝ) ≤ 2 * q := by linarith
      have h1 : (S₁.card : ℝ) * (2 / m) + (S₂.card : ℝ) * (2 / m) ^ 2 ≤
          ((A.card : ℝ) * (C.card : ℝ) * s) * (2 / m) +
            ((C.card : ℝ) ^ 2 / 2 * m * s) * (2 / m) ^ 2 := by gcongr
      have h2 : ((A.card : ℝ) * (C.card : ℝ) * s) * (2 / m) +
          ((C.card : ℝ) ^ 2 / 2 * m * s) * (2 / m) ^ 2 =
          (2 * s / m) * (C.card : ℝ) * ((A.card : ℝ) + (C.card : ℝ)) := by
        have hm_ne : m ≠ 0 := ne_of_gt hm_pos
        have hm_cancel : m * (1 / m ^ 2) = 1 / m := by
          rw [pow_two, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul, one_div]
        calc ((A.card : ℝ) * (C.card : ℝ) * s) * (2 / m) +
              ((C.card : ℝ) ^ 2 / 2 * m * s) * (2 / m) ^ 2
            = (2 * s * (A.card : ℝ) * (C.card : ℝ)) * (1 / m) +
              (2 * s * (C.card : ℝ) ^ 2) * (m * (1 / m ^ 2)) := by ring
          _ = (2 * s * (A.card : ℝ) * (C.card : ℝ)) * (1 / m) +
              (2 * s * (C.card : ℝ) ^ 2) * (1 / m) := by rw [hm_cancel]
          _ = (2 * s / m) * (C.card : ℝ) * ((A.card : ℝ) + (C.card : ℝ)) := by ring
      have h3 : (C.card : ℝ) * ((A.card : ℝ) + (C.card : ℝ)) ≤ (2 * q) * (2 * q) :=
        mul_le_mul hC_le hAC_r (add_nonneg hA_nn hC_nn) (by linarith)
      have h4 : (2 * s / m) * (C.card : ℝ) * ((A.card : ℝ) + (C.card : ℝ)) ≤
          8 * q ^ 2 * s / m := by
        calc (2 * s / m) * (C.card : ℝ) * ((A.card : ℝ) + (C.card : ℝ))
            = (2 * s / m) * ((C.card : ℝ) * ((A.card : ℝ) + (C.card : ℝ))) := by ring
          _ ≤ (2 * s / m) * ((2 * q) * (2 * q)) := by gcongr
          _ = 8 * q ^ 2 * s / m := by ring
      have h5 : 8 * q ^ 2 * s / m ≤ 1 := (div_le_one hm_pos).2 hqs
      linarith
    calc ((highBWX G T F val q).card : ℝ)
        ≤ (S₁.card : ℝ) * (W * (2 / m)) + (S₂.card : ℝ) * (W * (2 / m) ^ 2) := by linarith
      _ = W * ((S₁.card : ℝ) * (2 / m) + (S₂.card : ℝ) * (2 / m) ^ 2) := by ring
      _ ≤ W * 1 := mul_le_mul_of_nonneg_left hkraft hW_nn
      _ = W := mul_one W

/-- Helper graph swapping the two `h`-bit halves of every vertex, reducing the `Y`-side of Lemma 4.4
to the `X`-side by symmetry. -/
private def swapHalfGraph {k h : ℕ}
    (G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))) :
    SimpleGraph (Fin k × (Fin (2 * h) → Bool)) where
  Adj u v :=
    let pu := splitHalfEquiv h u.2
    let pv := splitHalfEquiv h v.2
    G.Adj (mkHalfVertex u.1 pu.2 pu.1) (mkHalfVertex v.1 pv.2 pv.1)
  symm := ⟨fun _ _ hadj ↦ (G.adj_comm _ _).1 hadj⟩
  loopless := ⟨fun _ hadj ↦ G.loopless.irrefl _ hadj⟩

private theorem swapHalfGraph_adj_mkHalfVertex {k h : ℕ}
    (G : SimpleGraph (Fin k × (Fin (2 * h) → Bool)))
    (i j : Fin k) (x_i y_i x_j y_j : Fin h → Bool) :
    (swapHalfGraph G).Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j) ↔
      G.Adj (mkHalfVertex i y_i x_i) (mkHalfVertex j y_j x_j) := by
  dsimp only [swapHalfGraph]
  simp only [mkHalfVertex_fst, splitHalfEquiv_mkHalfVertex]

private theorem isSymAlmostComplete_swapHalfGraph {k h : ℕ}
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))} {s : ℝ}
    (hG : IsSymAlmostComplete G s) : IsSymAlmostComplete (swapHalfGraph G) s := by
  classical
  refine isSymAlmostComplete_of_card_le (fun i j hij x_i y_i x_j _ ↦ ?_)
    (fun i j hij x_i y_i y_j _ ↦ ?_)
  · have hfeq : (Finset.univ.filter fun y_j : Fin h → Bool ↦
        ¬ (swapHalfGraph G).Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)) =
        (Finset.univ.filter fun y_j : Fin h → Bool ↦
          ¬ G.Adj (mkHalfVertex i y_i x_i) (mkHalfVertex j y_j x_j)) := by
      refine Finset.filter_congr fun y_j _ ↦ ?_
      rw [swapHalfGraph_adj_mkHalfVertex]
    rw [hfeq]
    exact hG.card_nonAdj_left_le hij y_i x_i x_j
  · have hfeq : (Finset.univ.filter fun x_j : Fin h → Bool ↦
        ¬ (swapHalfGraph G).Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)) =
        (Finset.univ.filter fun x_j : Fin h → Bool ↦
          ¬ G.Adj (mkHalfVertex i y_i x_i) (mkHalfVertex j y_j x_j)) := by
      refine Finset.filter_congr fun x_j _ ↦ ?_
      rw [swapHalfGraph_adj_mkHalfVertex]
    rw [hfeq]
    exact hG.toIsAlmostComplete.card_nonAdj_right_le hij y_i x_i y_j

/-- **Lemma 4.4 (`lemma:few x are assigned per node`, `sec-binCliqueDagCP.tex:167-170`)**:
If `G` is symmetrically `s`-almost-complete (`0 ≤ s`), `1 ≤ q`, and `8 * q^2 * s ≤ 2^h`, then
Algorithm 1 assigns at most `2^(-q) * |X ⊔ Y|` inputs to any single node `u` of `D`. -/
theorem lemma_few_assigned_per_node {k h : ℕ}
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    {hunsat : ¬ (bCliqueBlockCNF G).Satisfiable} {s q : ℝ}
    (hs : 0 ≤ s) (hq : 1 ≤ q) (hqs : 8 * q ^ 2 * s ≤ (2 ^ h : ℝ))
    (hG : IsSymAlmostComplete G s)
    (D : TriangleDAG (clauseSearchBipartite (bCliqueBlockCNF G) hunsat (blockVarHalfEquiv k h)))
    (u : Fin D.size) :
    ((alg1AssignedX D q u).card : ℝ) + ((alg1AssignedY D q u).card : ℝ) ≤
      ((Fintype.card (HalfAssign k h) : ℝ) + (Fintype.card (HalfAssign k h) : ℝ)) *
        (2 : ℝ) ^ (-q) := by
  classical
  obtain ⟨a, b, hTu⟩ := (isTriangle_iff (D.shape u)).1 (D.shape_mem u)
  have hq0 : 0 < q := by linarith
  let X' := (alg1State D q u.1).1
  let Y' := (alg1State D q u.1).2
  let X₁ := (alg1State D q (u.1 + 1)).1
  have hinv := claim_alg1_blockWidth_le_two_q hq D u
  have hX_bound : ((alg1AssignedX D q u).card : ℝ) ≤
      (Fintype.card (HalfAssign k h) : ℝ) * (2 : ℝ) ^ (-q) := by
    let T₁ : Finset (HalfAssign k h × HalfAssign k h) :=
      (X' ×ˢ Y').filter fun p ↦ p ∈ D.shape u
    have hT₁_coe : (T₁ : Set (HalfAssign k h × HalfAssign k h)) =
        D.shape u ∩ ((X' : Set _) ×ˢ (Y' : Set _)) := by
      ext p; simp [T₁, and_comm]
    have hsubX : alg1AssignedX D q u ⊆ highBWX G T₁ ∅ (fun _ _ ↦ false) q := by
      intro x hx
      obtain ⟨_, hgt⟩ := (mem_alg1AssignedX_iff D q u x).1 hx
      rw [← hT₁_coe] at hgt
      refine Finset.mem_filter.2 ⟨mem_halfCyl_iff.2 fun _ h ↦ absurd h (Finset.notMem_empty _),
        fun B _ hBcov ↦ ?_⟩
      have hle : (blockWidthX G (T₁ : Set _) x : ℝ) ≤ (B.card : ℝ) := by
        exact_mod_cast (blockWidthX_le_iff hunsat).2 ⟨B, le_rfl, hBcov⟩
      linarith
    have hT₁_tri : ∀ p ∈ T₁, ∀ p' ∈ T₁, b p.2 ≤ b p'.2 → (p.1, p'.2) ∈ T₁ := by
      intro p hp p' hp' hble
      obtain ⟨hpP, hpS⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp'P, _⟩ := Finset.mem_filter.1 hp'
      rw [hTu] at hpS
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨(Finset.mem_product.1 hpP).1, (Finset.mem_product.1 hp'P).2⟩, ?_⟩
      rw [hTu]; exact le_trans hpS hble
    have hT₁_bw : ∀ y : HalfAssign k h, ∃ B : Finset (Fin k),
        (B.card : ℝ) ≤ 2 * q ∧ HasBlockCoverY G (T₁ : Set _) y B := by
      intro y
      by_cases hy : y ∈ Y'
      · obtain ⟨B, hBc, hBcov⟩ := (blockWidthY_le_iff hunsat).1
          (le_refl (blockWidthY G (T₁ : Set _) y))
        refine ⟨B, ?_, hBcov⟩
        rw [hT₁_coe] at hBc
        exact (Nat.cast_le.2 hBc).trans (hinv.2 y hy)
      · refine ⟨∅, by simp only [Finset.card_empty, Nat.cast_zero]; linarith,
          ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), fun x hx ↦ ?_⟩⟩
        exact absurd (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).2 hy
    have hmain := highBWX_card_le hs hq0 hqs hG b T₁.card T₁ le_rfl ∅ (fun _ _ ↦ false)
      (fun _ _ ↦ mem_halfCyl_iff.2 fun _ h ↦ absurd h (Finset.notMem_empty _)) hT₁_tri hT₁_bw
    simp only [Finset.card_empty, pow_zero, mul_one] at hmain
    exact (Nat.cast_le.2 (Finset.card_le_card hsubX)).trans hmain
  have hY_bound : ((alg1AssignedY D q u).card : ℝ) ≤
      (Fintype.card (HalfAssign k h) : ℝ) * (2 : ℝ) ^ (-q) := by
    let T₂ : Finset (HalfAssign k h × HalfAssign k h) :=
      (X₁ ×ˢ Y').filter fun p ↦ p ∈ D.shape u
    let T₂s : Finset (HalfAssign k h × HalfAssign k h) :=
      (Y' ×ˢ X₁).filter fun p ↦ (p.2, p.1) ∈ D.shape u
    have hT₂_coe : (T₂ : Set (HalfAssign k h × HalfAssign k h)) =
        D.shape u ∩ ((X₁ : Set _) ×ˢ (Y' : Set _)) := by
      ext p; simp [T₂, and_comm]
    let swapR : NonEdgePair (swapHalfGraph G) → NonEdgePair G := fun r ↦
      ⟨r.i, r.j, r.hij, r.y_i, r.x_i, r.y_j, r.x_j,
        fun hadj ↦ r.nonAdj ((swapHalfGraph_adj_mkHalfVertex G r.i r.j r.x_i r.y_i r.x_j r.y_j).2
          hadj)⟩
    let unswapR : NonEdgePair G → NonEdgePair (swapHalfGraph G) := fun r ↦
      ⟨r.i, r.j, r.hij, r.y_i, r.x_i, r.y_j, r.x_j,
        fun hadj ↦ r.nonAdj ((swapHalfGraph_adj_mkHalfVertex G r.i r.j r.y_i r.x_i r.y_j r.x_j).1
          hadj)⟩
    have hcov_iff : ∀ (y : HalfAssign k h) (B : Finset (Fin k)),
        HasBlockCoverX (swapHalfGraph G) (T₂s : Set _) y B ↔ HasBlockCoverY G (T₂ : Set _) y B := by
      intro y B
      constructor
      · rintro ⟨S, hSB, hSc⟩
        refine ⟨S.image swapR, ?_, fun x hx ↦ ?_⟩
        · intro r hr; obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.1 hr; exact hSB r₀ hr₀
        · have hx' : (y, x) ∈ T₂s := by
            obtain ⟨hP, hS⟩ := Finset.mem_filter.1 hx
            exact Finset.mem_filter.2 ⟨Finset.mem_product.2
              ⟨(Finset.mem_product.1 hP).2, (Finset.mem_product.1 hP).1⟩, hS⟩
          obtain ⟨r₀, hr₀, hmem⟩ := hSc x hx'
          exact ⟨swapR r₀, Finset.mem_image_of_mem _ hr₀, hmem.2, hmem.1⟩
      · rintro ⟨S, hSB, hSc⟩
        refine ⟨S.image unswapR, ?_, fun x hx ↦ ?_⟩
        · intro r hr; obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.1 hr; exact hSB r₀ hr₀
        · have hx' : (x, y) ∈ T₂ := by
            obtain ⟨hP, hS⟩ := Finset.mem_filter.1 hx
            exact Finset.mem_filter.2 ⟨Finset.mem_product.2
              ⟨(Finset.mem_product.1 hP).2, (Finset.mem_product.1 hP).1⟩, hS⟩
          obtain ⟨r₀, hr₀, hmem⟩ := hSc x hx'
          exact ⟨unswapR r₀, Finset.mem_image_of_mem _ hr₀, hmem.2, hmem.1⟩
    have hcovY_iff : ∀ (x : HalfAssign k h) (B : Finset (Fin k)),
        HasBlockCoverY (swapHalfGraph G) (T₂s : Set _) x B ↔ HasBlockCoverX G (T₂ : Set _) x B := by
      intro x B
      constructor
      · rintro ⟨S, hSB, hSc⟩
        refine ⟨S.image swapR, ?_, fun y hy ↦ ?_⟩
        · intro r hr; obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.1 hr; exact hSB r₀ hr₀
        · have hy' : (y, x) ∈ T₂s := by
            obtain ⟨hP, hS⟩ := Finset.mem_filter.1 hy
            exact Finset.mem_filter.2 ⟨Finset.mem_product.2
              ⟨(Finset.mem_product.1 hP).2, (Finset.mem_product.1 hP).1⟩, hS⟩
          obtain ⟨r₀, hr₀, hmem⟩ := hSc y hy'
          exact ⟨swapR r₀, Finset.mem_image_of_mem _ hr₀, hmem.2, hmem.1⟩
      · rintro ⟨S, hSB, hSc⟩
        refine ⟨S.image unswapR, ?_, fun y hy ↦ ?_⟩
        · intro r hr; obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.1 hr; exact hSB r₀ hr₀
        · have hy' : (x, y) ∈ T₂ := by
            obtain ⟨hP, hS⟩ := Finset.mem_filter.1 hy
            exact Finset.mem_filter.2 ⟨Finset.mem_product.2
              ⟨(Finset.mem_product.1 hP).2, (Finset.mem_product.1 hP).1⟩, hS⟩
          obtain ⟨r₀, hr₀, hmem⟩ := hSc y hy'
          exact ⟨unswapR r₀, Finset.mem_image_of_mem _ hr₀, hmem.2, hmem.1⟩
    have hsubY : alg1AssignedY D q u ⊆
        highBWX (swapHalfGraph G) T₂s ∅ (fun _ _ ↦ false) q := by
      intro y hy
      obtain ⟨_, hgt⟩ := (mem_alg1AssignedY_iff D q u y).1 hy
      rw [← hT₂_coe] at hgt
      refine Finset.mem_filter.2 ⟨mem_halfCyl_iff.2 fun _ h ↦ absurd h (Finset.notMem_empty _),
        fun B _ hBcov ↦ ?_⟩
      have hBcov' := (hcov_iff y B).1 hBcov
      have hle : (blockWidthY G (T₂ : Set _) y : ℝ) ≤ (B.card : ℝ) := by
        exact_mod_cast (blockWidthY_le_iff hunsat).2 ⟨B, le_rfl, hBcov'⟩
      linarith
    have hT₂s_tri : ∀ p ∈ T₂s, ∀ p' ∈ T₂s, (-a p.2) ≤ (-a p'.2) → (p.1, p'.2) ∈ T₂s := by
      intro p hp p' hp' hale
      obtain ⟨hpP, hpS⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp'P, _⟩ := Finset.mem_filter.1 hp'
      simp only [hTu, Set.mem_ofPred_eq] at hpS
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨(Finset.mem_product.1 hpP).1, (Finset.mem_product.1 hp'P).2⟩, ?_⟩
      simp only [hTu, Set.mem_ofPred_eq]
      linarith
    have hT₂s_bw : ∀ x : HalfAssign k h, ∃ B : Finset (Fin k),
        (B.card : ℝ) ≤ 2 * q ∧ HasBlockCoverY (swapHalfGraph G) (T₂s : Set _) x B := by
      intro x
      by_cases hx : x ∈ X₁
      · have hX₁_sub : X₁ ⊆ X' := (alg1State_anti D q (Nat.le_succ u.1)).1
        have hT₂_sub : (T₂ : Set _) ⊆ D.shape u ∩ ((X' : Set _) ×ˢ (Y' : Set _)) := by
          rw [hT₂_coe]
          exact Set.inter_subset_inter_right _
            (Set.prod_mono (Finset.coe_subset.2 hX₁_sub) Subset.rfl)
        obtain ⟨B, hBc, hBcov⟩ := (blockWidthX_le_iff hunsat).1
          (le_refl (blockWidthX G (T₂ : Set _) x))
        refine ⟨B, ?_, (hcovY_iff x B).2 hBcov⟩
        have hmono := blockWidthX_mono hunsat hT₂_sub x
        exact (Nat.cast_le.2 (hBc.trans hmono)).trans (hinv.1 x (hX₁_sub hx))
      · refine ⟨∅, by simp only [Finset.card_empty, Nat.cast_zero]; linarith,
          ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), fun y hy ↦ ?_⟩⟩
        exact absurd (Finset.mem_product.1 (Finset.mem_filter.1 hy).1).2 hx
    have hmain := highBWX_card_le hs hq0 hqs (isSymAlmostComplete_swapHalfGraph hG) (fun x ↦ -a x)
      T₂s.card T₂s le_rfl ∅ (fun _ _ ↦ false)
      (fun _ _ ↦ mem_halfCyl_iff.2 fun _ h ↦ absurd h (Finset.notMem_empty _)) hT₂s_tri hT₂s_bw
    simp only [Finset.card_empty, pow_zero, mul_one] at hmain
    exact (Nat.cast_le.2 (Finset.card_le_card hsubY)).trans hmain
  linarith

end Algorithm2Kraft

/-! ### Theorem 4.2 (`theorem:dense-dag-bound`) -/

section TheoremDenseDAG

/-- **Theorem 4.2 (`theorem:dense-dag-bound`, `sec-binCliqueDagCP.tex:33-36`, repaired with
`IsSymAlmostComplete`)**: If `G` over `k` blocks of size `n = 2^(2h)` is symmetrically
`s`-almost-complete (`0 < s`), and `q = n^(1/4) / √(8s)`, then every `TriangleDAG` solving the
bipartite block-clique search problem has size at least `2^(q - 2)`. -/
theorem theorem_dense_dag_bound {k h : ℕ}
    (G : SimpleGraph (Fin k × (Fin (2 * h) → Bool)))
    (hunsat : ¬ (bCliqueBlockCNF G).Satisfiable) {s : ℝ} (hs : 0 < s)
    (hG : IsSymAlmostComplete G s)
    (D : TriangleDAG (clauseSearchBipartite (bCliqueBlockCNF G) hunsat (blockVarHalfEquiv k h))) :
    let n : ℝ := (2 ^ (2 * h) : ℝ)
    let q : ℝ := n ^ (1 / 4 : ℝ) / Real.sqrt (8 * s)
    (2 : ℝ) ^ (q - 2) ≤ (D.size : ℝ) := by
  intro n q
  have hD_pos : (1 : ℝ) ≤ (D.size : ℝ) := by
    have h1 : 1 ≤ D.size := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) D.root.2)
    exact_mod_cast h1
  by_cases hq2 : q ≤ 2
  · have hle1 : (2 : ℝ) ^ (q - 2) ≤ 1 := by
      calc (2 : ℝ) ^ (q - 2) ≤ (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 := Real.rpow_zero 2
    linarith
  push Not at hq2
  have hq1 : 1 ≤ q := by linarith
  have h8qs : 8 * q ^ 2 * s = (2 ^ h : ℝ) := by
    have hn_pos : 0 < n := by positivity
    have h8s_pos : 0 < 8 * s := by positivity
    have hsq : q ^ 2 = n ^ (1 / 2 : ℝ) / (8 * s) := by
      dsimp only [q]
      rw [div_pow, Real.sq_sqrt h8s_pos.le, ← Real.rpow_natCast (n ^ (1 / 4 : ℝ)) 2,
        ← Real.rpow_mul hn_pos.le]
      norm_num
    have hsqrt_n : n ^ (1 / 2 : ℝ) = (2 ^ h : ℝ) := by
      have hn_eq : n = ((2 ^ h : ℝ) ^ (2 : ℕ)) := by
        dsimp only [n]; rw [← pow_mul, mul_comm 2 h]
      rw [hn_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hsq, hsqrt_n]
    field_simp [ne_of_gt h8s_pos]
  have hq2s_le : q ^ 2 * s ≤ (2 ^ h : ℝ) := by
    have : 0 ≤ q ^ 2 * s := by positivity
    linarith
  have hmany := lemma_many_assigned hs.le hq2s_le hG.toIsAlmostComplete D
  have hsum_nat := alg1State_compl_card_le_sum D q
  have hsum_r : ((Finset.univ \ (alg1State D q D.size).1).card : ℝ) +
      ((Finset.univ \ (alg1State D q D.size).2).card : ℝ) ≤
      ∑ u : Fin D.size, (((alg1AssignedX D q u).card : ℝ) + ((alg1AssignedY D q u).card : ℝ)) := by
    exact_mod_cast hsum_nat
  have hfew : (∑ u : Fin D.size,
      (((alg1AssignedX D q u).card : ℝ) + ((alg1AssignedY D q u).card : ℝ))) ≤
      (D.size : ℝ) * (((Fintype.card (HalfAssign k h) : ℝ) +
        (Fintype.card (HalfAssign k h) : ℝ)) * (2 : ℝ) ^ (-q)) := by
    calc ∑ u : Fin D.size, _
        ≤ ∑ _u : Fin D.size, (((Fintype.card (HalfAssign k h) : ℝ) +
            (Fintype.card (HalfAssign k h) : ℝ)) * (2 : ℝ) ^ (-q)) :=
          Finset.sum_le_sum fun u _ ↦ lemma_few_assigned_per_node hs.le hq1 h8qs.le hG D u
      _ = _ := by simp
  have hXY_pos : (0 : ℝ) < (Fintype.card (HalfAssign k h) : ℝ) +
      (Fintype.card (HalfAssign k h) : ℝ) := by
    have : 0 < Fintype.card (HalfAssign k h) := Fintype.card_pos
    positivity
  have hcomb : ((Fintype.card (HalfAssign k h) : ℝ) + (Fintype.card (HalfAssign k h) : ℝ)) / 4 ≤
      ((Fintype.card (HalfAssign k h) : ℝ) + (Fintype.card (HalfAssign k h) : ℝ)) *
        ((D.size : ℝ) * (2 : ℝ) ^ (-q)) := by
    linarith [show (D.size : ℝ) * (((Fintype.card (HalfAssign k h) : ℝ) +
      (Fintype.card (HalfAssign k h) : ℝ)) * (2 : ℝ) ^ (-q)) =
      ((Fintype.card (HalfAssign k h) : ℝ) + (Fintype.card (HalfAssign k h) : ℝ)) *
        ((D.size : ℝ) * (2 : ℝ) ^ (-q)) by ring]
  have hquarter : (1 / 4 : ℝ) ≤ (D.size : ℝ) * (2 : ℝ) ^ (-q) := by
    have h1 : ((Fintype.card (HalfAssign k h) : ℝ) + (Fintype.card (HalfAssign k h) : ℝ)) *
        (1 / 4 : ℝ) ≤ ((Fintype.card (HalfAssign k h) : ℝ) +
          (Fintype.card (HalfAssign k h) : ℝ)) * ((D.size : ℝ) * (2 : ℝ) ^ (-q)) := by linarith
    exact le_of_mul_le_mul_left h1 hXY_pos
  have hpow_mul := mul_le_mul_of_nonneg_right hquarter (show (0 : ℝ) ≤ (2 : ℝ) ^ q by positivity)
  have hcancel : (D.size : ℝ) * (2 : ℝ) ^ (-q) * (2 : ℝ) ^ q = (D.size : ℝ) := by
    rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  have h2q2 : (1 / 4 : ℝ) * (2 : ℝ) ^ q = (2 : ℝ) ^ (q - 2) := by
    have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    rw [h4, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_neg_add]
  linarith

end TheoremDenseDAG

end Papers.arxiv_2605_10941
