module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Dütting, Federico Fusco, Silvio
   Lattanzi, Ashkan Norouzi-Fard, Ola Svensson, Morteza Zadimoghaddam, "A General Framework for
   Dynamic Consistent Submodular Maximization", arXiv:2606.04946,
   https://arxiv.org/abs/2606.04946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04946.Defs
public import Papers.arxiv_2606_04946.FeasibleTransition

/-!
# `Robust-Greedy` and Cardinality Chunked Transition (Section 5 & Appendix A.1)

This module formalizes **Algorithm 3 (`Robust-Greedy`)** (`alg:rebustgreedy`, `main.tex:717-732`)
together with its deletion-robustness inequality (Equation `eq:I_vs_I'`, `main.tex:893`),
threshold property (core of **Lemma A.2**, `lem:theta`, `main.tex:908-929`), and the
budget-aware cardinality chunked transition used inside single-level transition windows.

## Main definitions
* `Papers.arxiv_2606_04946.topCandidates`
* `Papers.arxiv_2606_04946.robustGreedyLoop`
* `Papers.arxiv_2606_04946.robustGreedyPMF`
* `Papers.arxiv_2606_04946.cardChunkedTransition`

## Main results
* `Papers.arxiv_2606_04946.robustGreedyPMF_spec`
* `Papers.arxiv_2606_04946.robustGreedyPMF_deletion_robust`
* `Papers.arxiv_2606_04946.cardChunkedTransition_card_add_le`
* `Papers.arxiv_2606_04946.cardChunkedTransition_step_symmDiff_le`

## References
* Paul Dütting, Federico Fusco, Silvio Lattanzi, Ashkan Norouzi-Fard, Ola Svensson,
  Morteza Zadimoghaddam, *A General Framework for Dynamic Consistent Submodular Maximization*,
  arXiv:2606.04946 (Section 5 & Appendix A.1).
-/

namespace Papers.arxiv_2606_04946

open Cslib.Algorithms.Lean.Submodular
open Cslib.Probability
open scoped symmDiff

public section

section TopCandidatesAndRobustGreedy

variable {α : Type*} [DecidableEq α]

/-- Select the `min |C| s` elements of `C` with the largest marginal gain `f(u | I)`
(`Algorithm 3` line 6, `main.tex:726`). -/
noncomputable def topCandidates (f : Finset α → ℝ) (I : Finset α) :
    Finset α → ℕ → Finset α
  | _, 0 => ∅
  | C, s + 1 =>
    if h : C.Nonempty then
      let x := (C.exists_max_image (marginalGain f I) h).choose
      insert x (topCandidates f I (C.erase x) s)
    else
      ∅

theorem topCandidates_subset (f : Finset α → ℝ) (I : Finset α) :
    ∀ (C : Finset α) (s : ℕ), topCandidates f I C s ⊆ C
  | _, 0 => Finset.empty_subset _
  | C, s + 1 => by
    unfold topCandidates
    split_ifs with h
    · set x := (C.exists_max_image (marginalGain f I) h).choose
      have hx : x ∈ C := (C.exists_max_image (marginalGain f I) h).choose_spec.1
      intro y hy
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy'
      · exact hx
      · exact Finset.mem_of_mem_erase (topCandidates_subset f I (C.erase x) s hy')
    · exact Finset.empty_subset _

theorem card_topCandidates (f : Finset α → ℝ) (I : Finset α) :
    ∀ (C : Finset α) (s : ℕ), (topCandidates f I C s).card = min C.card s
  | _, 0 => by simp [topCandidates]
  | C, s + 1 => by
    unfold topCandidates
    split_ifs with h
    · set x := (C.exists_max_image (marginalGain f I) h).choose
      have hx : x ∈ C := (C.exists_max_image (marginalGain f I) h).choose_spec.1
      have hx_not : x ∉ topCandidates f I (C.erase x) s := fun hmem =>
        Finset.notMem_erase x C (topCandidates_subset f I (C.erase x) s hmem)
      rw [Finset.card_insert_of_notMem hx_not, card_topCandidates f I (C.erase x) s,
        Finset.card_erase_of_mem hx]
      have hpos : 0 < C.card := Finset.card_pos.mpr h
      omega
    · have hempty : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      simp [hempty]

theorem topCandidates_ge (f : Finset α → ℝ) (I : Finset α) :
    ∀ (C : Finset α) (s : ℕ),
      ∀ x ∈ topCandidates f I C s, ∀ y ∈ C \ topCandidates f I C s,
        marginalGain f I y ≤ marginalGain f I x
  | _, 0 => fun _ hx => by simp [topCandidates] at hx
  | C, s + 1 => by
    unfold topCandidates
    split_ifs with h
    · set x₀ := (C.exists_max_image (marginalGain f I) h).choose
      have hx₀_spec := (C.exists_max_image (marginalGain f I) h).choose_spec
      intro x hx y hy
      rw [Finset.mem_sdiff, Finset.mem_insert] at hy
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx'
      · exact hx₀_spec.2 y hy.1
      · have hy_ne : y ≠ x₀ := fun heq => hy.2 (Or.inl heq)
        have hy_not : y ∉ topCandidates f I (C.erase x₀) s := fun hmem => hy.2 (Or.inr hmem)
        exact topCandidates_ge f I (C.erase x₀) s x hx' y
          (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy_ne, hy.1⟩, hy_not⟩)
    · intro x hx; simp at hx

theorem topCandidates_eq_self_of_card_le (f : Finset α → ℝ) (I C : Finset α) {s : ℕ}
    (hle : C.card ≤ s) :
    topCandidates f I C s = C :=
  Finset.eq_of_subset_of_card_le (topCandidates_subset f I C s)
    (by rw [card_topCandidates, Nat.min_eq_left hle])

/-- Elements of `C` with strictly positive marginal gain over `I`. -/
noncomputable def posCandidates (f : Finset α → ℝ) (I C : Finset α) : Finset α :=
  @Finset.filter α (fun u => 0 < marginalGain f I u) (fun _ => Classical.propDecidable _) C

theorem mem_posCandidates {f : Finset α → ℝ} {I C : Finset α} {u : α} :
    u ∈ posCandidates f I C ↔ u ∈ C ∧ 0 < marginalGain f I u := by
  unfold posCandidates
  simp

theorem posCandidates_subset (f : Finset α → ℝ) (I C : Finset α) :
    posCandidates f I C ⊆ C := fun _ hu => (mem_posCandidates.mp hu).1

/-- Recursive loop for **Algorithm 3 (`Robust-Greedy`)** (`alg:rebustgreedy`, `main.tex:717-732`):
performs up to `r` iterations sampling from the top `s` positive-marginal candidates with
probability inversely proportional to `f(u | I)`, returning `(I, C_out)` where `C_out` consists of
the top `min |C_pos| s` remaining positive-marginal candidates (ensuring `|C_out| ≤ s`). -/
@[expose] noncomputable def robustGreedyLoop (f : Finset α → ℝ) (s : ℕ) :
    ℕ → Finset α → Finset α → PMF (Finset α × Finset α)
  | 0, I, C =>
    let Cpos := posCandidates f I C
    PMF.pure (I, topCandidates f I Cpos s)
  | r + 1, I, C =>
    let Cpos := posCandidates f I C
    if s < Cpos.card then
      let C' := topCandidates f I Cpos s
      if hne : C'.Nonempty then
        have hw : ∀ u ∈ C', 0 < marginalGain f I u := fun _ hu =>
          (mem_posCandidates.mp (topCandidates_subset f I Cpos s hu)).2
        (invWeightPMF C' (marginalGain f I) hne hw).bind fun u =>
          robustGreedyLoop f s r (insert u I) Cpos
      else
        PMF.pure (I, C')
    else
      PMF.pure (I, Cpos)

/-- **Algorithm 3 (`Robust-Greedy`)** (`alg:rebustgreedy`, `main.tex:717-732`) starting from `∅`. -/
@[expose] noncomputable def robustGreedyPMF (f : Finset α → ℝ) (s r : ℕ) (C : Finset α) :
    PMF (Finset α × Finset α) :=
  robustGreedyLoop f s r ∅ C

theorem robustGreedyLoop_zero (f : Finset α → ℝ) (s : ℕ) (I C : Finset α) :
    robustGreedyLoop f s 0 I C = PMF.pure (I, topCandidates f I (posCandidates f I C) s) := rfl

theorem robustGreedyLoop_succ_of_le (f : Finset α → ℝ) {s : ℕ} (r : ℕ) (I C : Finset α)
    (hle : (posCandidates f I C).card ≤ s) :
    robustGreedyLoop f s (r + 1) I C = PMF.pure (I, posCandidates f I C) := by
  rw [robustGreedyLoop]
  dsimp only
  have hnot : ¬ s < (posCandidates f I C).card := Nat.not_lt.mpr hle
  simp only [hnot, ↓reduceIte]

theorem mem_support_robustGreedyPMF_step {f : Finset α → ℝ} {s r : ℕ} {C : Finset α}
    (hs : 0 < s) (hgt : s < (posCandidates f ∅ C).card)
    {u : α} (hu : u ∈ topCandidates f ∅ (posCandidates f ∅ C) s)
    {p : Finset α × Finset α}
    (hp : p ∈ (robustGreedyLoop f s r {u} (posCandidates f ∅ C)).support) :
    p ∈ (robustGreedyPMF f s (r + 1) C).support := by
  unfold robustGreedyPMF
  rw [robustGreedyLoop]
  dsimp only
  set Cpos := posCandidates f ∅ C with hCpos_def
  simp only [← hCpos_def, hgt, ↓reduceIte]
  set C' := topCandidates f ∅ Cpos s with hC'_def
  have hC'_card : C'.card = s := by rw [card_topCandidates, Nat.min_eq_right (le_of_lt hgt)]
  have hC'_ne : C'.Nonempty := Finset.card_pos.mp (by omega)
  simp only [← hC'_def, hC'_ne, ↓reduceDIte, PMF.mem_support_bind_iff]
  exact ⟨u, by rw [support_invWeightPMF]; exact Finset.mem_coe.mpr hu, hp⟩

/-- If every unpicked element of `C \ J` has strictly positive marginal gain and
`r + s < (C \ I).card`, then `robustGreedyLoop f s r I C` never terminates early and every
realization `(I_out, C_out)` in its support satisfies `I_out.card = I.card + r`. -/
theorem card_fst_robustGreedyLoop_of_pos {f : Finset α → ℝ} {s : ℕ} (hs : 0 < s) :
    ∀ (r : ℕ) (I C : Finset α),
      (∀ J ⊆ I ∪ C, ∀ u ∈ C \ J, 0 < marginalGain f J u) →
      r + s < (C \ I).card →
      ∀ p ∈ (robustGreedyLoop f s r I C).support, p.1.card = I.card + r
  | 0, I, _, _, _, p, hp => by
    rw [robustGreedyLoop, PMF.mem_support_pure_iff] at hp
    subst hp
    simp
  | r + 1, I, C, hpos, hcard, p, hp => by
    rw [robustGreedyLoop] at hp
    dsimp only at hp
    set Cpos := posCandidates f I C with hCpos_def
    have hCpos_eq : Cpos = C \ I := by
      ext u
      simp only [Cpos, mem_posCandidates, Finset.mem_sdiff]
      constructor
      · rintro ⟨huC, hmg⟩
        refine ⟨huC, fun huI => ?_⟩
        rw [marginalGain_of_mem huI] at hmg
        linarith
      · rintro ⟨huC, huI⟩
        exact ⟨huC, hpos I Finset.subset_union_left u (Finset.mem_sdiff.mpr ⟨huC, huI⟩)⟩
    have hCpos_card : Cpos.card = (C \ I).card := by rw [hCpos_eq]
    have hgt : s < Cpos.card := by omega
    simp only [← hCpos_def, hgt, ↓reduceIte] at hp
    set C' := topCandidates f I Cpos s with hC'_def
    have hC'_card : C'.card = s := by rw [card_topCandidates, Nat.min_eq_right (le_of_lt hgt)]
    have hC'_ne : C'.Nonempty := Finset.card_pos.mp (by omega)
    simp only [← hC'_def, hC'_ne, ↓reduceDIte, PMF.mem_support_bind_iff] at hp
    obtain ⟨u, hu_supp, hp_rec⟩ := hp
    rw [support_invWeightPMF] at hu_supp
    have hu_Cpos : u ∈ Cpos := topCandidates_subset f I Cpos s (Finset.mem_coe.mp hu_supp)
    have hu_sdiff : u ∈ C \ I := hCpos_eq ▸ hu_Cpos
    have hu_notI : u ∉ I := (Finset.mem_sdiff.mp hu_sdiff).2
    have hsub_union : insert u I ∪ Cpos ⊆ I ∪ C := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
      rcases hx with (rfl | hxI) | hxCpos
      · exact Or.inr (Finset.mem_sdiff.mp hu_sdiff).1
      · exact Or.inl hxI
      · exact Or.inr (posCandidates_subset f I C hxCpos)
    have hrec_pos : ∀ J ⊆ insert u I ∪ Cpos, ∀ v ∈ Cpos \ J, 0 < marginalGain f J v := by
      intro J hJ v hv
      rw [Finset.mem_sdiff] at hv
      exact hpos J (Finset.Subset.trans hJ hsub_union) v
        (Finset.mem_sdiff.mpr ⟨posCandidates_subset f I C hv.1, hv.2⟩)
    have hCpos_sdiff : Cpos \ insert u I = Cpos.erase u := by
      ext x
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, hCpos_eq, Finset.mem_sdiff]
      tauto
    have hrec_card : r + s < (Cpos \ insert u I).card := by
      rw [hCpos_sdiff, Finset.card_erase_of_mem hu_Cpos]
      omega
    have hrec := card_fst_robustGreedyLoop_of_pos hs r (insert u I) Cpos hrec_pos hrec_card p hp_rec
    rw [Finset.card_insert_of_notMem hu_notI] at hrec
    omega

theorem robustGreedyPMF_card_fst_of_pos {f : Finset α → ℝ} {s r : ℕ} {C : Finset α}
    (hs : 0 < s) (hpos : ∀ J ⊆ C, ∀ u ∈ C \ J, 0 < marginalGain f J u)
    (hcard : r + s < C.card) {p : Finset α × Finset α}
    (hp : p ∈ (robustGreedyPMF f s r C).support) :
    p.1.card = r := by
  have h := card_fst_robustGreedyLoop_of_pos hs r ∅ C
    (fun J hJ => hpos J (by simpa using hJ)) (by simpa using hcard) p hp
  simpa using h

theorem support_robustGreedyLoop_finite (f : Finset α → ℝ) (s : ℕ) :
    ∀ (r : ℕ) (I C : Finset α), (robustGreedyLoop f s r I C).support.Finite
  | 0, I, C => support_pure_finite _
  | r + 1, I, C => by
    unfold robustGreedyLoop
    dsimp only
    split_ifs with h hne
    · refine support_bind_finite ?_ (fun u _ =>
        support_robustGreedyLoop_finite f s r (insert u I) _)
      rw [support_invWeightPMF]
      exact Finset.finite_toSet _
    · exact support_pure_finite _
    · exact support_pure_finite _

theorem support_robustGreedyPMF_finite (f : Finset α → ℝ) (s r : ℕ) (C : Finset α) :
    (robustGreedyPMF f s r C).support.Finite :=
  support_robustGreedyLoop_finite f s r ∅ C

/-- Helper inductive specification for `robustGreedyLoop`: tracks the incremental gain bound
`f p.1 - f I ≥ (p.1.card - I.card) * θ` and candidate dominance relative to any threshold
`θ = min_{x ∈ p.2} f(x | p.1)` when `p.2.card = s` (or `θ = 0` when `p.2.card < s`). -/
theorem robustGreedyLoop_spec {f : Finset α → ℝ} (hf : IsNormMonoSubmod f) {s : ℕ} (hs : 0 < s) :
    ∀ (r : ℕ) (I C : Finset α) (p : Finset α × Finset α),
      p ∈ (robustGreedyLoop f s r I C).support →
      I ⊆ p.1 ∧
      p.1 ⊆ I ∪ C ∧
      p.2 ⊆ C ∧
      Disjoint p.1 p.2 ∧
      p.1.card ≤ I.card + r ∧
      p.2.card ≤ s ∧
      (∀ x ∈ p.2, 0 < marginalGain f p.1 x) ∧
      (∀ y ∈ C \ p.2,
        (∀ x ∈ p.2, marginalGain f p.1 y ≤ marginalGain f p.1 x) ∧
        (p.2.card < s → marginalGain f p.1 y ≤ 0)) ∧
      (p.1.card < I.card + r → ∀ y ∈ C \ p.2, marginalGain f p.1 y ≤ 0) ∧
      (∀ θ : ℝ, 0 ≤ θ → (∀ x ∈ p.2, θ ≤ marginalGain f p.1 x) → p.2.card = s →
        ((p.1.card - I.card : ℕ) : ℝ) * θ ≤ f p.1 - f I)
  | 0, I, C, p, hp => by
    rw [robustGreedyLoop] at hp
    rw [PMF.mem_support_pure_iff] at hp
    subst hp
    dsimp only
    set Cpos := posCandidates f I C
    have hsub_pos : topCandidates f I Cpos s ⊆ Cpos := topCandidates_subset f I Cpos s
    have hsub_C : topCandidates f I Cpos s ⊆ C :=
      Finset.Subset.trans hsub_pos (posCandidates_subset f I C)
    have hcard : (topCandidates f I Cpos s).card = min Cpos.card s :=
      card_topCandidates f I Cpos s
    have hdisj : Disjoint I (topCandidates f I Cpos s) := by
      rw [Finset.disjoint_left]
      intro x hxI hx2
      have hpos := (mem_posCandidates.mp (hsub_pos hx2)).2
      rw [marginalGain_of_mem hxI] at hpos
      linarith
    refine ⟨Finset.Subset.refl _, Finset.subset_union_left, hsub_C, hdisj, by omega, by omega,
      fun x hx => (mem_posCandidates.mp (hsub_pos hx)).2, ?_, fun h => by omega,
      fun θ _ _ _ => by simp⟩
    intro y hy
    rw [Finset.mem_sdiff] at hy
    constructor
    · intro x hx
      by_cases hypos : y ∈ Cpos
      · exact topCandidates_ge f I Cpos s x hx y (Finset.mem_sdiff.mpr ⟨hypos, hy.2⟩)
      · have hle0 : marginalGain f I y ≤ 0 := by
          by_contra hgt
          exact hypos (mem_posCandidates.mpr ⟨hy.1, lt_of_not_ge hgt⟩)
        exact le_trans hle0 (le_of_lt (mem_posCandidates.mp (hsub_pos hx)).2)
    · intro hlt
      have hCpos_lt : Cpos.card < s := by omega
      have heq := topCandidates_eq_self_of_card_le f I Cpos (le_of_lt hCpos_lt)
      by_contra hgt
      have hypos : y ∈ Cpos := mem_posCandidates.mpr ⟨hy.1, lt_of_not_ge hgt⟩
      rw [heq] at hy
      exact hy.2 hypos
  | r + 1, I, C, p, hp => by
    rw [robustGreedyLoop] at hp
    dsimp only at hp
    set Cpos := posCandidates f I C with hCpos_def
    by_cases hgt : s < Cpos.card
    · simp only [← hCpos_def, hgt, ↓reduceIte] at hp
      set C' := topCandidates f I Cpos s with hC'_def
      have hC'_card : C'.card = s := by rw [card_topCandidates, Nat.min_eq_right (le_of_lt hgt)]
      have hC'_ne : C'.Nonempty := Finset.card_pos.mp (by omega)
      simp only [← hC'_def, hC'_ne, ↓reduceDIte, PMF.mem_support_bind_iff] at hp
      obtain ⟨u, hu_supp, hp_rec⟩ := hp
      rw [support_invWeightPMF] at hu_supp
      have hu_C' : u ∈ C' := Finset.mem_coe.mp hu_supp
      have hu_pos : u ∈ Cpos := topCandidates_subset f I Cpos s hu_C'
      have hu_C : u ∈ C := (mem_posCandidates.mp hu_pos).1
      have hu_mg : 0 < marginalGain f I u := (mem_posCandidates.mp hu_pos).2
      have hu_notI : u ∉ I := by
        intro hmem
        rw [marginalGain_of_mem hmem] at hu_mg
        linarith
      obtain ⟨hI1, hp1_sub, hp2_sub, hdisj, hcard_le, hp2_le, hp2_pos, hdom, hlt_zero, hgain⟩ :=
        robustGreedyLoop_spec hf hs r (insert u I) Cpos p hp_rec
      have hI_sub : I ⊆ p.1 := Finset.Subset.trans (Finset.subset_insert u I) hI1
      have hcard_ins : (insert u I).card = I.card + 1 := Finset.card_insert_of_notMem hu_notI
      have hcard_I_lt : I.card < p.1.card := by
        have h1 : (insert u I).card ≤ p.1.card := Finset.card_le_card hI1
        omega
      refine ⟨hI_sub, ?_, Finset.Subset.trans hp2_sub (posCandidates_subset f I C), hdisj,
        by omega, hp2_le, hp2_pos, ?_, ?_, ?_⟩
      · intro x hx
        have hx' := hp1_sub hx
        simp only [Finset.mem_union, Finset.mem_insert] at hx' ⊢
        rcases hx' with (rfl | hxI) | hxCpos
        · exact Or.inr hu_C
        · exact Or.inl hxI
        · exact Or.inr (posCandidates_subset f I C hxCpos)
      · intro y hy
        rw [Finset.mem_sdiff] at hy
        by_cases hypos : y ∈ Cpos
        · exact hdom y (Finset.mem_sdiff.mpr ⟨hypos, hy.2⟩)
        · have hle0 : marginalGain f I y ≤ 0 := by
            by_contra hpos
            exact hypos (mem_posCandidates.mpr ⟨hy.1, lt_of_not_ge hpos⟩)
          have hanti : marginalGain f p.1 y ≤ marginalGain f I y := hf.marginalGain_anti hI_sub y
          exact ⟨fun x hx => le_trans (le_trans hanti hle0) (le_of_lt (hp2_pos x hx)),
            fun _ => le_trans hanti hle0⟩
      · intro hlt_r y hy
        rw [Finset.mem_sdiff] at hy
        by_cases hypos : y ∈ Cpos
        · exact hlt_zero (by omega) y (Finset.mem_sdiff.mpr ⟨hypos, hy.2⟩)
        · have hle0 : marginalGain f I y ≤ 0 := by
            by_contra hpos
            exact hypos (mem_posCandidates.mpr ⟨hy.1, lt_of_not_ge hpos⟩)
          exact le_trans (hf.marginalGain_anti hI_sub y) hle0
      · intro θ hθ hθ_p2 hp2_eq
        have hu_ge_θ : θ ≤ marginalGain f I u := by
          by_cases hsub : p.2 ⊆ C'
          · have heq : p.2 = C' := Finset.eq_of_subset_of_card_le hsub (by omega)
            have hu_p2 : u ∈ p.2 := heq ▸ hu_C'
            exact le_trans (hθ_p2 u hu_p2) (hf.marginalGain_anti hI_sub u)
          · obtain ⟨z, hz_p2, hz_notC'⟩ := Finset.not_subset.mp hsub
            have hz_Cpos : z ∈ Cpos := hp2_sub hz_p2
            have hge_z : marginalGain f I z ≤ marginalGain f I u :=
              topCandidates_ge f I Cpos s u hu_C' z (Finset.mem_sdiff.mpr ⟨hz_Cpos, hz_notC'⟩)
            have hanti_z : marginalGain f p.1 z ≤ marginalGain f I z :=
              hf.marginalGain_anti hI_sub z
            exact le_trans (hθ_p2 z hz_p2) (le_trans hanti_z hge_z)
        have hrec_gain := hgain θ hθ hθ_p2 hp2_eq
        have hsub_nat : ((p.1.card - I.card : ℕ) : ℝ) =
            ((p.1.card - (insert u I).card : ℕ) : ℝ) + 1 := by
          have : p.1.card - I.card = (p.1.card - (insert u I).card) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        have hmg_eq : marginalGain f I u = f (insert u I) - f I := rfl
        rw [hsub_nat]
        linarith
    · simp only [← hCpos_def, hgt, ↓reduceIte, PMF.mem_support_pure_iff] at hp
      subst hp
      dsimp only
      have hsub_C : Cpos ⊆ C := posCandidates_subset f I C
      have hdisj : Disjoint I Cpos := by
        rw [Finset.disjoint_left]
        intro x hxI hxpos
        have hpos := (mem_posCandidates.mp hxpos).2
        rw [marginalGain_of_mem hxI] at hpos
        linarith
      have hle_s : Cpos.card ≤ s := Nat.le_of_not_lt hgt
      have hnot_pos : ∀ y ∈ C \ Cpos, marginalGain f I y ≤ 0 := by
        intro y hy
        rw [Finset.mem_sdiff] at hy
        by_contra hpos
        exact hy.2 (mem_posCandidates.mpr ⟨hy.1, lt_of_not_ge hpos⟩)
      refine ⟨Finset.Subset.refl _, Finset.subset_union_left, hsub_C, hdisj, by omega, hle_s,
        fun x hx => (mem_posCandidates.mp hx).2,
        fun y hy => ⟨fun x hx => le_trans (hnot_pos y hy) (le_of_lt (mem_posCandidates.mp hx).2),
          fun _ => hnot_pos y hy⟩,
        fun _ y hy => hnot_pos y hy,
        fun θ _ _ _ => by simp⟩

/-- Complete structural and threshold specification of `robustGreedyPMF` (`Algorithm 3`,
`alg:rebustgreedy`, and core of **Lemma A.2**, `lem:theta`). -/
theorem robustGreedyPMF_spec {f : Finset α → ℝ} (hf : IsNormMonoSubmod f) {s r : ℕ} (hs : 0 < s)
    {C : Finset α} {p : Finset α × Finset α} (hp : p ∈ (robustGreedyPMF f s r C).support) :
    p.1 ⊆ C ∧
    p.2 ⊆ C ∧
    Disjoint p.1 p.2 ∧
    p.1.card ≤ r ∧
    p.2.card ≤ s ∧
    (∃ θ : ℝ, 0 ≤ θ ∧ (p.1.card : ℝ) * θ ≤ f p.1 ∧
      (∀ y ∈ C \ (p.1 ∪ p.2), marginalGain f p.1 y ≤ θ) ∧
      (p.1.card < r → θ = 0)) := by
  obtain ⟨_, hp1_sub, hp2_sub, hdisj, hcard_le, hp2_le, hp2_pos, hdom, hlt_zero, hgain⟩ :=
    robustGreedyLoop_spec hf hs r ∅ C p hp
  simp only [Finset.empty_union, Finset.card_empty, zero_add, Nat.sub_zero, hf.map_empty,
    sub_zero] at hp1_sub hcard_le hlt_zero hgain
  refine ⟨hp1_sub, hp2_sub, hdisj, hcard_le, hp2_le, ?_⟩
  by_cases hfull : p.1.card = r ∧ p.2.card = s
  · have hne : p.2.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀, hmin⟩ := p.2.exists_min_image (marginalGain f p.1) hne
    refine ⟨marginalGain f p.1 x₀, le_of_lt (hp2_pos x₀ hx₀),
      hgain _ (le_of_lt (hp2_pos x₀ hx₀)) hmin hfull.2, ?_, fun h => by omega⟩
    intro y hy
    rw [Finset.mem_sdiff, Finset.mem_union] at hy
    exact (hdom y (Finset.mem_sdiff.mpr ⟨hy.1, fun h2 => hy.2 (Or.inr h2)⟩)).1 x₀ hx₀
  · refine ⟨0, le_rfl, by simpa using hf.nonneg p.1, ?_, fun _ => rfl⟩
    intro y hy
    rw [Finset.mem_sdiff, Finset.mem_union] at hy
    by_cases hlt_r : p.1.card < r
    · exact hlt_zero hlt_r y (Finset.mem_sdiff.mpr ⟨hy.1, fun h2 => hy.2 (Or.inr h2)⟩)
    · have hlt_s : p.2.card < s := by omega
      exact (hdom y (Finset.mem_sdiff.mpr ⟨hy.1, fun h2 => hy.2 (Or.inr h2)⟩)).2 hlt_s

/-- Inductive deletion-robustness lemma for `robustGreedyLoop` (proving Equation `eq:I_vs_I'`,
`main.tex:893`): for any deletion set `D` with `|D| ≤ ε · s`,
`(1 - ε) · 𝔼[f(I_out) - f(I₀)] ≤ 𝔼[f(I_out \ D) - f(I₀ \ D)]`. -/
theorem robustGreedyLoop_deletion_robust {f : Finset α → ℝ} (hf : IsNormMonoSubmod f)
    {s : ℕ} (hs : 0 < s) {ε : ℝ} (hε : 0 ≤ ε)
    (D : Finset α) (hD : (D.card : ℝ) ≤ ε * (s : ℝ)) :
    ∀ (r : ℕ) (I₀ C : Finset α),
      (1 - ε) * expectedVal (robustGreedyLoop f s r I₀ C) (fun p => f p.1 - f I₀) ≤
        expectedVal (robustGreedyLoop f s r I₀ C) (fun p => f (p.1 \ D) - f (I₀ \ D))
  | 0, I₀, C => by
    rw [robustGreedyLoop]
    simp
  | r + 1, I₀, C => by
    rw [robustGreedyLoop]
    dsimp only
    set Cpos := posCandidates f I₀ C with hCpos_def
    by_cases hgt : s < Cpos.card
    · simp only [← hCpos_def, hgt, ↓reduceIte]
      set C' := topCandidates f I₀ Cpos s with hC'_def
      have hC'_card : C'.card = s := by rw [card_topCandidates, Nat.min_eq_right (le_of_lt hgt)]
      have hC'_ne : C'.Nonempty := Finset.card_pos.mp (by omega)
      simp only [← hC'_def, hC'_ne, ↓reduceDIte]
      have hw : ∀ u ∈ C', 0 < marginalGain f I₀ u := fun _ hu =>
        (mem_posCandidates.mp (topCandidates_subset f I₀ Cpos s hu)).2
      set μ := invWeightPMF C' (marginalGain f I₀) hC'_ne hw
      have hμ_fin : μ.support.Finite := by
        rw [support_invWeightPMF]; exact Finset.finite_toSet _
      rw [expectedVal_bind hμ_fin (fun u _ =>
            support_robustGreedyLoop_finite f s r (insert u I₀) _),
        expectedVal_bind hμ_fin (fun u _ =>
            support_robustGreedyLoop_finite f s r (insert u I₀) _)]
      have hsplit_tot : ∀ u ∈ μ.support,
          expectedVal (robustGreedyLoop f s r (insert u I₀) Cpos) (fun p => f p.1 - f I₀) =
            marginalGain f I₀ u +
              expectedVal (robustGreedyLoop f s r (insert u I₀) Cpos)
                (fun p => f p.1 - f (insert u I₀)) := by
        intro u _
        have hfin := support_robustGreedyLoop_finite f s r (insert u I₀) Cpos
        rw [← expectedVal_const hfin (marginalGain f I₀ u), ← expectedVal_add hfin]
        apply expectedVal_congr hfin
        intro p _
        simp only [marginalGain]
        ring
      have hsplit_surv : ∀ u ∈ μ.support,
          expectedVal (robustGreedyLoop f s r (insert u I₀) Cpos)
              (fun p => f (p.1 \ D) - f (I₀ \ D)) =
            (f (insert u I₀ \ D) - f (I₀ \ D)) +
              expectedVal (robustGreedyLoop f s r (insert u I₀) Cpos)
                (fun p => f (p.1 \ D) - f (insert u I₀ \ D)) := by
        intro u _
        have hfin := support_robustGreedyLoop_finite f s r (insert u I₀) Cpos
        rw [← expectedVal_const hfin (f (insert u I₀ \ D) - f (I₀ \ D)), ← expectedVal_add hfin]
        apply expectedVal_congr hfin
        intro p _
        ring
      rw [expectedVal_congr hμ_fin hsplit_tot, expectedVal_congr hμ_fin hsplit_surv,
        expectedVal_add hμ_fin, expectedVal_add hμ_fin, mul_add]
      have hD_C' : (D.card : ℝ) ≤ ε * (C'.card : ℝ) := by rwa [hC'_card]
      have hfirst1 : (1 - ε) * expectedVal μ (marginalGain f I₀) ≤
          expectedVal μ (fun u => if u ∉ D then marginalGain f I₀ u else 0) :=
        expectedVal_invWeightPMF_notMem_ge hC'_ne hw D hD_C'
      have hfirst2 :
          expectedVal μ (fun u => if u ∉ D then marginalGain f I₀ u else 0) ≤
            expectedVal μ (fun u => f (insert u I₀ \ D) - f (I₀ \ D)) := by
        apply expectedVal_mono hμ_fin
        intro u _
        by_cases huD : u ∈ D
        · simp only [huD, not_true_eq_false, ↓reduceIte]
          have heq : insert u I₀ \ D = I₀ \ D := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; aesop
          rw [heq, sub_self]
        · simp only [huD, not_false_eq_true, ↓reduceIte]
          have heq : insert u I₀ \ D = insert u (I₀ \ D) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; aesop
          rw [heq]
          exact hf.marginalGain_anti Finset.sdiff_subset u
      have hsecond :
          (1 - ε) * expectedVal μ (fun u =>
              expectedVal (robustGreedyLoop f s r (insert u I₀) Cpos)
                (fun p => f p.1 - f (insert u I₀))) ≤
            expectedVal μ (fun u =>
              expectedVal (robustGreedyLoop f s r (insert u I₀) Cpos)
                (fun p => f (p.1 \ D) - f (insert u I₀ \ D))) := by
        rw [← expectedVal_const_mul hμ_fin]
        apply expectedVal_mono hμ_fin
        intro u _
        exact robustGreedyLoop_deletion_robust hf hs hε D hD r (insert u I₀) Cpos
      linarith
    · simp only [← hCpos_def, hgt, ↓reduceIte, expectedVal_pure, sub_self, mul_zero, le_refl]

/-- Equation `eq:I_vs_I'` (`main.tex:893`): deletion robustness of `robustGreedyPMF` for any
deletion set `D` of size at most `ε · s`. -/
theorem robustGreedyPMF_deletion_robust {f : Finset α → ℝ} (hf : IsNormMonoSubmod f)
    {s r : ℕ} (hs : 0 < s) {ε : ℝ} (hε : 0 ≤ ε)
    (D : Finset α) (hD : (D.card : ℝ) ≤ ε * (s : ℝ)) (C : Finset α) :
    (1 - ε) * expectedVal (robustGreedyPMF f s r C) (fun p => f p.1) ≤
      expectedVal (robustGreedyPMF f s r C) (fun p => f (p.1 \ D)) := by
  have h := robustGreedyLoop_deletion_robust hf hs hε D hD r ∅ C
  simpa [robustGreedyPMF, hf.map_empty] using h

/-! ## Budget-Aware Cardinality Chunked Transition -/

/-- Chunked cardinality transition between `A` and `B` over `w ≥ 1` steps: at step `j`, drops the
first `chunkStepIdx |A \ B| w (j + 1)` elements of `A \ B` and adds the first
`chunkStepIdx |B \ A| w (j + 1)` elements of `B \ A`. -/
noncomputable def cardChunkedTransition (A B : Finset α) (w j : ℕ) : Finset α :=
  let as := (A \ B).toList
  let bs := (B \ A).toList
  (A ∩ B) ∪ (bs.take (chunkStepIdx bs.length w (j + 1))).toFinset ∪
    (as.drop (chunkStepIdx as.length w (j + 1))).toFinset

theorem cardChunkedTransition_last (A B : Finset α) {w : ℕ} (hw : 0 < w) :
    cardChunkedTransition A B w (w - 1) = B := by
  unfold cardChunkedTransition
  dsimp only
  have h1 : w - 1 + 1 = w := by omega
  rw [h1, chunkStepIdx_self _ hw, chunkStepIdx_self _ hw, List.take_length, List.drop_length]
  ext x
  simp only [Finset.mem_union, List.toFinset_nil, Finset.union_empty, List.mem_toFinset,
    Finset.mem_toList, Finset.mem_inter, Finset.mem_sdiff]
  by_cases hx : x ∈ A <;> tauto

/-- Cardinality invariant: when `|A| ≤ k`, `|B| ≤ k - d`, and `2 * w ≤ d`, every intermediate
transition set `cardChunkedTransition A B w j` (`j < w`) leaves at least `j` slots of room
(`|mid_j| + j ≤ k`) to absorb elements newly arriving during the transition window! -/
theorem cardChunkedTransition_card_add_le (A B : Finset α) {k d w j : ℕ}
    (hA : A.card ≤ k) (hB : B.card + d ≤ k) (hw : 0 < w) (h2w : 2 * w ≤ d) (hj : j < w) :
    (cardChunkedTransition A B w j).card + j ≤ k := by
  unfold cardChunkedTransition
  dsimp only
  set as := (A \ B).toList
  set bs := (B \ A).toList
  set qa := chunkStepIdx as.length w (j + 1)
  set qb := chunkStepIdx bs.length w (j + 1)
  have hma : as.length = (A \ B).card := Finset.length_toList _
  have hmb : bs.length = (B \ A).card := Finset.length_toList _
  have hcard_le : ((A ∩ B) ∪ (bs.take qb).toFinset ∪ (as.drop qa).toFinset).card ≤
      (A ∩ B).card + qb + (as.length - qa) := by
    have h1 := Finset.card_union_le ((A ∩ B) ∪ (bs.take qb).toFinset) (as.drop qa).toFinset
    have h2 := Finset.card_union_le (A ∩ B) (bs.take qb).toFinset
    have h3 : (bs.take qb).toFinset.card ≤ (bs.take qb).length := List.toFinset_card_le _
    have h4 : (bs.take qb).length ≤ qb := List.length_take_le _ _
    have h5 : (as.drop qa).toFinset.card ≤ (as.drop qa).length := List.toFinset_card_le _
    have h6 : (as.drop qa).length = as.length - qa := List.length_drop ..
    omega
  have hA_split : (A ∩ B).card + (A \ B).card = A.card := Finset.card_inter_add_card_sdiff A B
  have hB_split : (A ∩ B).card + (B \ A).card = B.card := by
    rw [Finset.inter_comm]
    exact Finset.card_inter_add_card_sdiff B A
  have hqa_le : qa ≤ as.length := chunkStepIdx_le as.length hw (by omega)
  have hqa_mul : (j + 1) * as.length ≤ qa * w + (w - 1) := by
    have hdm : ((j + 1) * as.length) / w * w + ((j + 1) * as.length) % w = (j + 1) * as.length := by
      rw [mul_comm]; exact Nat.div_add_mod _ _
    have hmod := Nat.mod_lt ((j + 1) * as.length) hw
    change (j + 1) * as.length ≤ ((j + 1) * as.length) / w * w + (w - 1)
    omega
  have hqb_mul : qb * w ≤ (j + 1) * bs.length := by
    change ((j + 1) * bs.length) / w * w ≤ (j + 1) * bs.length
    rw [mul_comm]
    exact Nat.mul_div_le _ _
  -- Multiply by `w > 0`: `((A ∩ B).card + qb + (as.length - qa) + j) * w ≤ k * w`
  have hmul : ((A ∩ B).card + qb + (as.length - qa) + j) * w ≤ k * w := by
    have hsub_mul : (as.length - qa) * w = as.length * w - qa * w := Nat.sub_mul ..
    have hqa_w_le : qa * w ≤ as.length * w := Nat.mul_le_mul_right w hqa_le
    have hstep1 : ((A ∩ B).card + qb + (as.length - qa) + j) * w + qa * w =
        (A ∩ B).card * w + qb * w + as.length * w + j * w := by
      have : ((A ∩ B).card + qb + (as.length - qa) + j) * w =
          (A ∩ B).card * w + qb * w + (as.length * w - qa * w) + j * w := by
        rw [← hsub_mul]; ring
      omega
    have hdecomp : w = (w - (j + 1)) + (j + 1) := by omega
    have hstep2 : (A ∩ B).card * w + (j + 1) * bs.length + as.length * w + j * w =
        (w - (j + 1)) * ((A ∩ B).card + as.length) + (j + 1) * ((A ∩ B).card + bs.length) +
          (j + 1) * as.length + j * w := by
      calc
        (A ∩ B).card * w + (j + 1) * bs.length + as.length * w + j * w
            = ((A ∩ B).card + as.length) * ((w - (j + 1)) + (j + 1)) +
                (j + 1) * bs.length + j * w := by rw [← hdecomp]; ring
        _ = (w - (j + 1)) * ((A ∩ B).card + as.length) + (j + 1) * ((A ∩ B).card + bs.length) +
              (j + 1) * as.length + j * w := by ring
    have hbound1 : (w - (j + 1)) * ((A ∩ B).card + as.length) ≤ (w - (j + 1)) * k :=
      Nat.mul_le_mul_left _ (by omega)
    have hbound2 : (j + 1) * ((A ∩ B).card + bs.length) + (j + 1) * d ≤ (j + 1) * k := by
      have : (j + 1) * ((A ∩ B).card + bs.length + d) ≤ (j + 1) * k :=
        Nat.mul_le_mul_left _ (by omega)
      linarith
    have hbound3 : (w - (j + 1)) * k + (j + 1) * k = k * w := by
      calc
        (w - (j + 1)) * k + (j + 1) * k = k * ((w - (j + 1)) + (j + 1)) := by ring
        _ = k * w := by rw [← hdecomp]
    have hbound4 : (w - 1) + j * w ≤ (j + 1) * d := by
      have h1 : w - 1 ≤ w := Nat.sub_le w 1
      have h2 : (j + 1) * (2 * w) ≤ (j + 1) * d := Nat.mul_le_mul_left _ h2w
      have h3 : (j + 1) * (2 * w) = 2 * (j * w) + 2 * w := by ring
      omega
    linarith
  have hfinal : (A ∩ B).card + qb + (as.length - qa) + j ≤ k :=
    Nat.le_of_mul_le_mul_right hmul hw
  omega

/-- First step symmetric-difference bound for `cardChunkedTransition`. -/
theorem cardChunkedTransition_first_symmDiff_le (A B : Finset α) {w : ℕ} (hw : 0 < w) :
    (cardChunkedTransition A B w 0 ∆ A).card ≤
      (A \ B).card / w + (B \ A).card / w + 2 := by
  unfold cardChunkedTransition
  dsimp only
  set as := (A \ B).toList
  set bs := (B \ A).toList
  set qa := chunkStepIdx as.length w 1
  set qb := chunkStepIdx bs.length w 1
  have hsub : ((A ∩ B) ∪ (bs.take qb).toFinset ∪ (as.drop qa).toFinset) ∆ A ⊆
      (bs.take qb).toFinset ∪ (as.take qa).toFinset := by
    intro x hx
    have hmem_as : x ∈ as ↔ x ∈ A \ B := by simp [as]
    have hsplit_as : as = as.take qa ++ as.drop qa := (List.take_append_drop qa as).symm
    have hmem_split : x ∈ as ↔ x ∈ as.take qa ∨ x ∈ as.drop qa := by
      rw [← List.mem_append, ← hsplit_as]
    simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_inter, List.mem_toFinset] at hx ⊢
    rcases hx with ⟨hxL, hxnotA⟩ | ⟨hxA, hxnotL⟩
    · rcases hxL with (⟨hxA, _⟩ | hxbs) | hxdrop
      · exact False.elim (hxnotA hxA)
      · exact Or.inl hxbs
      · have h1 : x ∈ as := hmem_split.mpr (Or.inr hxdrop)
        exact False.elim (hxnotA (Finset.mem_sdiff.mp (hmem_as.mp h1)).1)
    · by_cases hxB : x ∈ B
      · exact False.elim (hxnotL (Or.inl (Or.inl ⟨hxA, hxB⟩)))
      · have h1 : x ∈ as := hmem_as.mpr (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩)
        rcases hmem_split.mp h1 with htake | hdrop
        · exact Or.inr htake
        · exact False.elim (hxnotL (Or.inr hdrop))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (bs.take qb).toFinset (as.take qa).toFinset
  have h3 : (bs.take qb).toFinset.card ≤ qb :=
    le_trans (List.toFinset_card_le _) (List.length_take_le _ _)
  have h4 : (as.take qa).toFinset.card ≤ qa :=
    le_trans (List.toFinset_card_le _) (List.length_take_le _ _)
  have hqa_le : qa ≤ (A \ B).card / w + 1 := by
    have h := chunkStepIdx_succ_sub_le as.length hw 0
    rw [chunkStepIdx_zero, Nat.sub_zero] at h
    exact le_trans h (by rw [Finset.length_toList])
  have hqb_le : qb ≤ (B \ A).card / w + 1 := by
    have h := chunkStepIdx_succ_sub_le bs.length hw 0
    rw [chunkStepIdx_zero, Nat.sub_zero] at h
    exact le_trans h (by rw [Finset.length_toList])
  omega

/-- Consecutive-step symmetric-difference bound for `cardChunkedTransition`. -/
theorem cardChunkedTransition_step_symmDiff_le (A B : Finset α) {w j : ℕ} (hw : 0 < w) :
    (cardChunkedTransition A B w (j + 1) ∆ cardChunkedTransition A B w j).card ≤
      (A \ B).card / w + (B \ A).card / w + 2 := by
  unfold cardChunkedTransition
  dsimp only
  set as := (A \ B).toList
  set bs := (B \ A).toList
  set qa0 := chunkStepIdx as.length w (j + 1)
  set qa1 := chunkStepIdx as.length w (j + 2)
  set qb0 := chunkStepIdx bs.length w (j + 1)
  set qb1 := chunkStepIdx bs.length w (j + 2)
  have hqa_mono : qa0 ≤ qa1 := chunkStepIdx_mono as.length w (Nat.le_succ _)
  have hqb_mono : qb0 ≤ qb1 := chunkStepIdx_mono bs.length w (Nat.le_succ _)
  have hsub :
      (((A ∩ B) ∪ (bs.take qb1).toFinset ∪ (as.drop qa1).toFinset) ∆
        ((A ∩ B) ∪ (bs.take qb0).toFinset ∪ (as.drop qa0).toFinset)) ⊆
      ((bs.take qb1).drop qb0).toFinset ∪ ((as.drop qa0).take (qa1 - qa0)).toFinset := by
    intro x hx
    have htake_split : bs.take qb1 = bs.take qb0 ++ (bs.take qb1).drop qb0 := by
      have h := (List.take_append_drop qb0 (bs.take qb1)).symm
      rwa [List.take_take, Nat.min_eq_left hqb_mono] at h
    have hdrop_split : as.drop qa0 = (as.drop qa0).take (qa1 - qa0) ++ as.drop qa1 := by
      have h := (List.take_append_drop (qa1 - qa0) (as.drop qa0)).symm
      rwa [List.drop_drop, Nat.add_sub_of_le hqa_mono] at h
    have hbs_mem : x ∈ bs.take qb1 ↔ x ∈ bs.take qb0 ∨ x ∈ (bs.take qb1).drop qb0 := by
      rw [← List.mem_append, ← htake_split]
    have has_mem : x ∈ as.drop qa0 ↔ x ∈ (as.drop qa0).take (qa1 - qa0) ∨ x ∈ as.drop qa1 := by
      rw [← List.mem_append, ← hdrop_split]
    simp only [Finset.mem_symmDiff, Finset.mem_union, List.mem_toFinset] at hx ⊢
    rcases hx with ⟨h1, hnot0⟩ | ⟨h0, hnot1⟩
    · rcases h1 with (hAB | hbs1) | has1
      · exact False.elim (hnot0 (Or.inl (Or.inl hAB)))
      · rcases hbs_mem.mp hbs1 with hbs0 | hdiff
        · exact False.elim (hnot0 (Or.inl (Or.inr hbs0)))
        · exact Or.inl hdiff
      · exact False.elim (hnot0 (Or.inr (has_mem.mpr (Or.inr has1))))
    · rcases h0 with (hAB | hbs0) | has0
      · exact False.elim (hnot1 (Or.inl (Or.inl hAB)))
      · exact False.elim (hnot1 (Or.inl (Or.inr (hbs_mem.mpr (Or.inl hbs0)))))
      · rcases has_mem.mp has0 with hdiff | has1
        · exact Or.inr hdiff
        · exact False.elim (hnot1 (Or.inr has1))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((bs.take qb1).drop qb0).toFinset
    ((as.drop qa0).take (qa1 - qa0)).toFinset
  have h3 : ((bs.take qb1).drop qb0).toFinset.card ≤ qb1 - qb0 := by
    have ha := List.toFinset_card_le ((bs.take qb1).drop qb0)
    have hb : ((bs.take qb1).drop qb0).length = (bs.take qb1).length - qb0 := List.length_drop ..
    have hc : (bs.take qb1).length ≤ qb1 := List.length_take_le _ _
    omega
  have h4 : ((as.drop qa0).take (qa1 - qa0)).toFinset.card ≤ qa1 - qa0 :=
    le_trans (List.toFinset_card_le _) (List.length_take_le _ _)
  have hqa_diff : qa1 - qa0 ≤ (A \ B).card / w + 1 := by
    have h := chunkStepIdx_succ_sub_le as.length hw (j + 1)
    exact le_trans h (by rw [Finset.length_toList])
  have hqb_diff : qb1 - qb0 ≤ (B \ A).card / w + 1 := by
    have h := chunkStepIdx_succ_sub_le bs.length hw (j + 1)
    exact le_trans h (by rw [Finset.length_toList])
  omega

end TopCandidatesAndRobustGreedy

end

end Papers.arxiv_2606_04946
