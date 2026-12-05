module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Cremer, "Selecting the 7th
   Smallest of 16 Elements Takes Exactly 28 Comparisons", arXiv:2610.18740 (v1),
   https://arxiv.org/abs/2610.18740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18740.CompatibleSolutions

/-!
# Leaf-Count and Pathwise Lower Bounds for Poset Selection

Formalizes the second half of Section 5 (`\label{sec:lb}`) of Jonathan Cremer, *Selecting the 7th
Smallest of 16 Elements Takes Exactly 28 Comparisons* (`arXiv:2610.18740v1`):
1. Solved-leaf values and single-comparison subadditivity of $\Phi^*$
   (`weights_of_leaf_selectsRank`, `compatCount_add_eq`, `phiStar_le_add_of_incomparable`),
   yielding the $\Phi^*$ leaf-count, worst-case active-cost, and complexity lower bounds
   (`thm_phi_leaves`, `thm_phi_two_pow`, `thm_phi`).
2. The single-input crucial-comparison lower bound $\mathrm{KEY}(P) = \max_{s \in C(P)} (a_s + b_s)$
   (`keyBound`, `thm_key`).
3. The combined lower bound $\mathrm{LB}(P) = \max\{\lceil \log_2 \Phi^*(P) \rceil,
   \mathrm{KEY}(P)\}$ dominating $|C(P)|$, $\mathrm{FG}(P)$, and $\mathrm{FG}^\delta(P)$
   (`combinedLB`, `cor_combined`), together with closed-form discrete-order evaluations and the
   $(E_4, 1)$ benchmark (`discrete_four_min_benchmark`).
4. Extremality of $\Phi^*$ within the additive weight family $\Psi_{F, G}$ (`psiFamily`,
   `psiFamily_canonical_eq_phiStarInt`, `prop_phiopt`).

## Source correspondence
`selection-7-of-16.tex` (`arXiv:2610.18740v1`, `\label{sec:lb}`,
lines 414--415 and 460--546): lines 414--415 (`discrete_four_min_benchmark`), Theorem 5
`\label{thm:phi}`, lines 460--487 & 541--543 (`weights_of_leaf_selectsRank`, `compatCount_add_eq`,
`phiStar_le_add_of_incomparable`, `thm_phi_leaves`, `thm_phi_two_pow`, `thm_phi`), Theorem 6
`\label{thm:key}`, lines 489--508 (`keyBound`, `thm_key`), Corollary 7 `\label{cor:combined}`,
lines 510--514 (`combinedLB`, `cor_combined`), Proposition 8 `\label{prop:phiopt}`, lines 516--530
(`psiFamily`, `psiFamily_canonical_eq_phiStarInt`, `prop_phiopt`).
-/

@[expose] public section
universe u
namespace Papers.arxiv_2610_18740
open Order

section PhiStarBound
variable {α : Type u} [Fintype α]

private lemma sum_two_pow_eq_one_of_sum_add_one_eq_one {β : Type*} {s : Finset β} {f : β → ℕ}
    (hsum : ∑ x ∈ s, (f x + 1) = 1) :
    (∀ x ∈ s, f x = 0) ∧ ∑ x ∈ s, 2 ^ f x = 1 := by
  have hall : ∀ x ∈ s, f x = 0 := fun x hx ↦ by
    have hle : f x + 1 ≤ ∑ y ∈ s, (f y + 1) :=
      Finset.single_le_sum (f := fun y ↦ f y + 1) (fun _ _ ↦ Nat.zero_le _) hx
    omega
  have hcard : s.card = 1 := by
    have h1 : ∑ x ∈ s, (f x + 1) = ∑ _x ∈ s, 1 :=
      Finset.sum_congr rfl fun x hx ↦ by rw [hall x hx]
    rw [hsum, Finset.sum_const] at h1
    simpa using h1.symm
  refine ⟨hall, ?_⟩
  have h2 : ∑ x ∈ s, 2 ^ f x = ∑ _x ∈ s, 1 :=
    Finset.sum_congr rfl fun x hx ↦ by rw [hall x hx, pow_zero]
  rw [h2, Finset.sum_const, hcard]
  rfl

/-- At any solved leaf `ComparisonTree.leaf e` selecting rank $i$ on $P$, all four weights satisfy
$\mathrm{FG}(P) = \mathrm{FG}^\delta(P) = |C(P)| = \Phi^*(P) = 1$. -/
theorem weights_of_leaf_selectsRank {P : PartialOrder α} {i : ℕ} {e : α}
    (hsel : (ComparisonTree.leaf e).SelectsRank P i) :
    fgWeight P i = 1 ∧ fgDualWeight P i = 1 ∧ compatCount P i = 1 ∧ phiStar P i = 1 := by
  have hc : compatCount P i = 1 := (compatCount_eq_one_of_leaf_selectsRank hsel).2
  have hb := compatCount_eq_sum_bVal P hsel.one_le hsel.le_card
  have ha := compatCount_eq_sum_aVal P hsel.one_le hsel.le_card
  rw [hc] at hb ha
  have hfg : fgWeight P i = 1 := by
    rw [fgWeight_def]; exact (sum_two_pow_eq_one_of_sum_add_one_eq_one hb.symm).2
  have hfgd : fgDualWeight P i = 1 := by
    rw [fgDualWeight_def]; exact (sum_two_pow_eq_one_of_sum_add_one_eq_one ha.symm).2
  exact ⟨hfg, hfgd, hc, by rw [phiStar_def, hfg, hfgd, hc]⟩

private lemma isCompatibleSolution_addComparison_of_mem_left {P : PartialOrder α} {a b : α}
    (hnot : ¬ P.le b a) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α)
    {L : Set α} {z : α} {U : Set α} (hs : IsCompatibleSolution P i (L, z, U)) (ha : a ∈ L) :
    IsCompatibleSolution (addComparison P hnot) i (L, z, U) := by
  obtain ⟨hL, hcard, hmin, hU⟩ := (isCompatibleSolution_iff_downSet_minimal P hi1 hi2).mp hs
  rw [isCompatibleSolution_iff_downSet_minimal (addComparison P hnot) hi1 hi2]
  refine ⟨fun u v hvu hu ↦ hvu.elim (fun h ↦ hL h hu) fun ⟨hva, _⟩ ↦ hL hva ha, hcard,
    ⟨hmin.prop, fun w hwL hwz ↦ ?_⟩, hU⟩
  exact Or.inl (hmin.2 hwL (hwz.elim id fun ⟨hwa, _⟩ ↦ (hwL (hL hwa ha)).elim))

private lemma isCompatibleSolution_addComparison_of_notMem_right {P : PartialOrder α} {a b : α}
    (hnot : ¬ P.le b a) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α)
    {L : Set α} {z : α} {U : Set α} (hs : IsCompatibleSolution P i (L, z, U))
    (hb : b ∉ L ∪ {z}) : IsCompatibleSolution (addComparison P hnot) i (L, z, U) := by
  obtain ⟨hA, hcard, hzL, hmax, hU⟩ :=
    (isCompatibleSolution_iff_initial_maximal P hi1 hi2).mp hs
  rw [isCompatibleSolution_iff_initial_maximal (addComparison P hnot) hi1 hi2]
  refine ⟨fun u v hvu hu ↦ hvu.elim (fun h ↦ hA h hu) fun ⟨_, hbu⟩ ↦ (hb (hA hbu hu)).elim,
    hcard, hzL, ⟨hmax.prop, fun w hwA hzw ↦ ?_⟩, hU⟩
  exact Or.inl (hmax.2 hwA (hzw.elim id fun ⟨_, hbw⟩ ↦ (hb (hA hbw hwA)).elim))

private lemma isCompatibleSolution_both_iff {P : PartialOrder α} {x y : α}
    (hxy : Incomparable P x y) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α)
    {L : Set α} {z : α} {U : Set α} :
    (IsCompatibleSolution (addComparison P hxy.2) i (L, z, U) ∧
      IsCompatibleSolution (addComparison P hxy.1) i (L, z, U)) ↔
    IsCompatibleSolution P i (L, z, U) ∧
      ((x ∈ L ∧ y ∈ L) ∨ (x ∉ L ∪ {z} ∧ y ∉ L ∪ {z})) := by
  refine ⟨fun ⟨hs₁, hs₂⟩ ↦ ?_, fun ⟨hs, hside⟩ ↦ ?_⟩
  · have hsP : IsCompatibleSolution P i (L, z, U) :=
      isCompatibleSolution_mono (fun _ _ ↦ le_addComparison_of_le hxy.2) hs₁
    obtain ⟨hL₁, _, _, _⟩ :=
      (isCompatibleSolution_iff_downSet_minimal (addComparison P hxy.2) hi1 hi2).mp hs₁
    obtain ⟨hL₂, _, _, _⟩ :=
      (isCompatibleSolution_iff_downSet_minimal (addComparison P hxy.1) hi1 hi2).mp hs₂
    obtain ⟨hA₁, _, _, _, _⟩ :=
      (isCompatibleSolution_iff_initial_maximal (addComparison P hxy.2) hi1 hi2).mp hs₁
    obtain ⟨hA₂, _, _, _, _⟩ :=
      (isCompatibleSolution_iff_initial_maximal (addComparison P hxy.1) hi1 hi2).mp hs₂
    have hxy_le₁ : (addComparison P hxy.2).le x y := Or.inr ⟨P.le_refl x, P.le_refl y⟩
    have hyx_le₂ : (addComparison P hxy.1).le y x := Or.inr ⟨P.le_refl y, P.le_refl x⟩
    have hL_iff : x ∈ L ↔ y ∈ L := ⟨fun hx ↦ hL₂ hyx_le₂ hx, fun hy ↦ hL₁ hxy_le₁ hy⟩
    have hA_iff : x ∈ L ∪ {z} ↔ y ∈ L ∪ {z} :=
      ⟨fun hx ↦ hA₂ hyx_le₂ hx, fun hy ↦ hA₁ hxy_le₁ hy⟩
    refine ⟨hsP, ?_⟩
    by_cases hxA : x ∈ L ∪ {z}
    · have hyA : y ∈ L ∪ {z} := hA_iff.mp hxA
      rcases hxA with hxL | hxz
      · exact Or.inl ⟨hxL, hL_iff.mp hxL⟩
      · rcases hyA with hyL | hyz
        · exact Or.inl ⟨hL_iff.mpr hyL, hyL⟩
        · exact (hxy.ne ((Set.mem_singleton_iff.mp hxz).trans
            (Set.mem_singleton_iff.mp hyz).symm)).elim
    · exact Or.inr ⟨hxA, fun hyA ↦ hxA (hA_iff.mpr hyA)⟩
  · rcases hside with ⟨hxL, hyL⟩ | ⟨hxA, hyA⟩
    · exact ⟨isCompatibleSolution_addComparison_of_mem_left hxy.2 hi1 hi2 hs hxL,
        isCompatibleSolution_addComparison_of_mem_left hxy.1 hi1 hi2 hs hyL⟩
    · exact ⟨isCompatibleSolution_addComparison_of_notMem_right hxy.2 hi1 hi2 hs hyA,
        isCompatibleSolution_addComparison_of_notMem_right hxy.1 hi1 hi2 hs hxA⟩

/-- Exact compatible-solution split identity under comparing an incomparable pair $(x, y)$:
$|C(P + xy)| + |C(P + yx)| = |C(P)| + \sum_{L \ni x, y} (b_P(L) + 1) +
\sum_{A \not\ni x, y} (a_P(A) + 1)$. -/
theorem compatCount_add_eq (P : PartialOrder α) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) {x y : α} (hxy : Incomparable P x y) :
    compatCount (addComparison P hxy.2) i + compatCount (addComparison P hxy.1) i =
      compatCount P i +
        (∑ L ∈ {L : Set α | IsSizedDownSet P (i - 1) L ∧ x ∈ L ∧ y ∈ L}.toFinite.toFinset,
          (bVal P L + 1)) +
        (∑ A ∈ {A : Set α | IsSizedDownSet P i A ∧ x ∉ A ∧ y ∉ A}.toFinite.toFinset,
          (aVal P A + 1)) := by
  classical
  rw [compatCount_eq_card_toFinset, compatCount_eq_card_toFinset, compatCount_eq_card_toFinset]
  let C := {s : Set α × α × Set α | IsCompatibleSolution P i s}.toFinite.toFinset
  let C₁ := {s : Set α × α × Set α |
    IsCompatibleSolution (addComparison P hxy.2) i s}.toFinite.toFinset
  let C₂ := {s : Set α × α × Set α |
    IsCompatibleSolution (addComparison P hxy.1) i s}.toFinite.toFinset
  have hcup : C₁ ∪ C₂ = C := by
    ext s; simp only [C, C₁, C₂, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim (isCompatibleSolution_mono fun _ _ ↦ le_addComparison_of_le hxy.2)
      (isCompatibleSolution_mono fun _ _ ↦ le_addComparison_of_le hxy.1),
      isCompatibleSolution_addComparison_or hxy⟩
  have hsum_card := (Finset.card_union_add_card_inter C₁ C₂).symm
  rw [hcup] at hsum_card
  let B₁ := C.filter fun s ↦ x ∈ s.1 ∧ y ∈ s.1
  let B₂ := C.filter fun s ↦ x ∉ s.1 ∪ {s.2.1} ∧ y ∉ s.1 ∪ {s.2.1}
  have hcap : C₁ ∩ C₂ = B₁ ∪ B₂ := by
    ext ⟨L, z, U⟩
    simp only [C, C₁, C₂, B₁, B₂, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [isCompatibleSolution_both_iff hxy hi1 hi2]; grind
  have hdisj : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦
    (Finset.mem_filter.mp hs₂).2.1 (Or.inl (Finset.mem_filter.mp hs₁).2.1)
  have hB₁_card : B₁.card =
      ∑ L ∈ {L : Set α | IsSizedDownSet P (i - 1) L ∧ x ∈ L ∧ y ∈ L}.toFinite.toFinset,
        (bVal P L + 1) := by
    let DL := {L : Set α | IsSizedDownSet P (i - 1) L ∧ x ∈ L ∧ y ∈ L}.toFinite.toFinset
    have hmaps : ∀ s ∈ B₁, s.1 ∈ DL := fun ⟨L, z, U⟩ hs ↦ by
      obtain ⟨hsC, hxL, hyL⟩ := Finset.mem_filter.mp hs
      obtain ⟨hL, hcard, _, _⟩ :=
        (isCompatibleSolution_iff_downSet_minimal P hi1 hi2).mp ((Set.Finite.mem_toFinset _).mp hsC)
      exact (Set.Finite.mem_toFinset _).mpr ⟨⟨hL, hcard⟩, hxL, hyL⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    obtain ⟨⟨hL_low, hL_card⟩, hxL, hyL⟩ := (Set.Finite.mem_toFinset _).mp hL
    rw [bVal_add_one_of_ncard_lt P (by omega : L.ncard < Fintype.card α),
      Set.ncard_eq_toFinset_card]
    refine Finset.card_bij (fun s _ ↦ s.2.1) (fun ⟨L', z, U⟩ hs ↦ ?_)
      (fun ⟨L₁, z₁, U₁⟩ hs₁ ⟨L₂, z₂, U₂⟩ hs₂ h ↦ ?_) (fun z hz ↦ ?_)
    · obtain ⟨hsB₁, rfl⟩ := Finset.mem_filter.mp hs
      obtain ⟨_, _, hmin, _⟩ := (isCompatibleSolution_iff_downSet_minimal P hi1 hi2).mp
        ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hsB₁).1)
      exact (Set.Finite.mem_toFinset _).mpr hmin
    · obtain ⟨hsB₁, rfl⟩ := Finset.mem_filter.mp hs₁
      obtain ⟨hsB₂, rfl⟩ := Finset.mem_filter.mp hs₂
      dsimp at h; subst h
      obtain ⟨_, _, _, hU₁⟩ := (isCompatibleSolution_iff_downSet_minimal P hi1 hi2).mp
        ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hsB₁).1)
      obtain ⟨_, _, _, hU₂⟩ := (isCompatibleSolution_iff_downSet_minimal P hi1 hi2).mp
        ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hsB₂).1)
      rw [hU₁, hU₂]
    · have hmin : @Minimal α P.toLE (· ∈ Lᶜ) z := (Set.Finite.mem_toFinset _).mp hz
      refine ⟨(L, z, (L ∪ {z})ᶜ), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr ((isCompatibleSolution_iff_downSet_minimal P hi1 hi2).mpr
          ⟨hL_low, hL_card, hmin, rfl⟩), hxL, hyL⟩, rfl⟩, rfl⟩
  have hB₂_card : B₂.card =
      ∑ A ∈ {A : Set α | IsSizedDownSet P i A ∧ x ∉ A ∧ y ∉ A}.toFinite.toFinset,
        (aVal P A + 1) := by
    let DA := {A : Set α | IsSizedDownSet P i A ∧ x ∉ A ∧ y ∉ A}.toFinite.toFinset
    have hmaps : ∀ s ∈ B₂, s.1 ∪ {s.2.1} ∈ DA := fun ⟨L, z, U⟩ hs ↦ by
      obtain ⟨hsC, hxA, hyA⟩ := Finset.mem_filter.mp hs
      obtain ⟨hA, hcard, _, _, _⟩ :=
        (isCompatibleSolution_iff_initial_maximal P hi1 hi2).mp ((Set.Finite.mem_toFinset _).mp hsC)
      exact (Set.Finite.mem_toFinset _).mpr ⟨⟨hA, hcard⟩, hxA, hyA⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    obtain ⟨⟨hA_low, hA_card⟩, hxA, hyA⟩ := (Set.Finite.mem_toFinset _).mp hA
    have hA_ne : A.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
    rw [aVal_add_one P hA_ne, Set.ncard_eq_toFinset_card]
    refine Finset.card_bij (fun s _ ↦ s.2.1) (fun ⟨L, z, U⟩ hs ↦ ?_)
      (fun ⟨L₁, z₁, U₁⟩ hs₁ ⟨L₂, z₂, U₂⟩ hs₂ h ↦ ?_) (fun z hz ↦ ?_)
    · obtain ⟨hsB₂, heq⟩ := Finset.mem_filter.mp hs; dsimp at heq
      obtain ⟨_, _, _, hmax, _⟩ := (isCompatibleSolution_iff_initial_maximal P hi1 hi2).mp
        ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hsB₂).1)
      rw [heq] at hmax; exact (Set.Finite.mem_toFinset _).mpr hmax
    · obtain ⟨hsB₁, heq₁⟩ := Finset.mem_filter.mp hs₁
      obtain ⟨hsB₂, heq₂⟩ := Finset.mem_filter.mp hs₂
      dsimp at h heq₁ heq₂; subst h
      obtain ⟨_, _, _, _, hU₁⟩ := (isCompatibleSolution_iff_initial_maximal P hi1 hi2).mp
        ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hsB₁).1)
      obtain ⟨_, _, _, _, hU₂⟩ := (isCompatibleSolution_iff_initial_maximal P hi1 hi2).mp
        ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hsB₂).1)
      have hL₁ : L₁ = A \ {z₁} := by rw [← heq₁]; ext w; simp; grind
      have hL₂ : L₂ = A \ {z₁} := by rw [← heq₂]; ext w; simp; grind
      rw [hL₁, hL₂, hU₁, heq₁, hU₂, heq₂]
    · have hmax : @Maximal α P.toLE (· ∈ A) z := (Set.Finite.mem_toFinset _).mp hz
      have hu : A \ {z} ∪ {z} = A :=
        Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hmax.prop)
      refine ⟨(A \ {z}, z, Aᶜ), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr ((isCompatibleSolution_sdiff_singleton_iff P hi1 hi2).mpr
          ⟨hA_low, hA_card, hmax⟩), by rw [hu]; exact ⟨hxA, hyA⟩⟩, hu⟩, rfl⟩
  rw [hsum_card, hcap, Finset.card_union_of_disjoint hdisj, hB₁_card, hB₂_card, Nat.add_assoc]

/-- Subadditivity of $\Phi^*$ across an incomparable comparison: for $1 \le i \le |\alpha|$ and
$x \parallel_P y$, $\Phi^*(P) \le \Phi^*(P + xy) + \Phi^*(P + yx)$. -/
theorem phiStar_le_add_of_incomparable (P : PartialOrder α) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) {x y : α} (hxy : Incomparable P x y) :
    phiStar P i ≤
      phiStar (addComparison P hxy.2) i + phiStar (addComparison P hxy.1) i := by
  classical
  let DL := {L : Set α | IsSizedDownSet P (i - 1) L}.toFinite.toFinset
  let DA := {A : Set α | IsSizedDownSet P i A}.toFinite.toFinset
  have hL_sum : fgWeight P i +
      (∑ L ∈ {L : Set α | IsSizedDownSet P (i - 1) L ∧ x ∈ L ∧ y ∈ L}.toFinite.toFinset,
        (bVal P L + 1)) ≤
      fgWeight (addComparison P hxy.2) i + fgWeight (addComparison P hxy.1) i := by
    have hfilt : {L : Set α | IsSizedDownSet P (i - 1) L ∧ x ∈ L ∧ y ∈ L}.toFinite.toFinset =
        DL.filter (fun L ↦ x ∈ L ∧ y ∈ L) := by
      ext L; simp only [DL, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [hfilt, Finset.sum_filter, fgWeight_def P,
      fgWeight_eq_sum_psiLower_of_le (fun _ _ ↦ le_addComparison_of_le hxy.2) i,
      fgWeight_eq_sum_psiLower_of_le (fun _ _ ↦ le_addComparison_of_le hxy.1) i,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun L hL ↦ ?_
    have hLP : IsSizedDownSet P (i - 1) L := (Set.Finite.mem_toFinset _).mp hL
    have hw := lem_world_lower hxy hLP
    have hpsiP : psiLower P L = 2 ^ bVal P L := psiLower_of_isLowerSet hLP.1
    by_cases hboth : x ∈ L ∧ y ∈ L
    · rw [ite_eq_left hboth]
      obtain ⟨h1, h2⟩ := hw.1 hboth.1 hboth.2
      have hlt : bVal P L + 1 ≤ 2 ^ bVal P L := Nat.lt_two_pow_self
      rw [h1, h2, hpsiP]; omega
    · rw [ite_eq_right hboth, add_zero]
      by_cases hx : x ∈ L
      · have hy : y ∉ L := fun hy ↦ hboth ⟨hx, hy⟩
        rcases hw.2.1 (Or.inl ⟨hx, hy⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, ← hpsiP] <;> omega
      · by_cases hy : y ∈ L
        · rcases hw.2.1 (Or.inr ⟨hx, hy⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rw [h1, h2, ← hpsiP] <;> omega
        · rw [← hpsiP]; exact hw.2.2 hx hy
  have hA_sum : fgDualWeight P i +
      (∑ A ∈ {A : Set α | IsSizedDownSet P i A ∧ x ∉ A ∧ y ∉ A}.toFinite.toFinset,
        (aVal P A + 1)) ≤
      fgDualWeight (addComparison P hxy.2) i + fgDualWeight (addComparison P hxy.1) i := by
    have hfilt : {A : Set α | IsSizedDownSet P i A ∧ x ∉ A ∧ y ∉ A}.toFinite.toFinset =
        DA.filter (fun A ↦ x ∉ A ∧ y ∉ A) := by
      ext A; simp only [DA, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [hfilt, Finset.sum_filter, fgDualWeight_def P,
      fgDualWeight_eq_sum_psiInitial_of_le (fun _ _ ↦ le_addComparison_of_le hxy.2) i,
      fgDualWeight_eq_sum_psiInitial_of_le (fun _ _ ↦ le_addComparison_of_le hxy.1) i,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A hA ↦ ?_
    have hAP : IsSizedDownSet P i A := (Set.Finite.mem_toFinset _).mp hA
    have hw := lem_world_initial hxy hAP
    have hpsiP : psiInitial P A = 2 ^ aVal P A := psiInitial_of_isLowerSet hAP.1
    by_cases hboth : x ∉ A ∧ y ∉ A
    · rw [ite_eq_left hboth]
      obtain ⟨h1, h2⟩ := hw.1 hboth.1 hboth.2
      have hlt : aVal P A + 1 ≤ 2 ^ aVal P A := Nat.lt_two_pow_self
      rw [h1, h2, hpsiP]; omega
    · rw [ite_eq_right hboth, add_zero]
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ A
        · rw [← hpsiP]; exact hw.2.2 hx hy
        · rcases hw.2.1 (Or.inl ⟨hx, hy⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rw [h1, h2, ← hpsiP] <;> omega
      · have hy : y ∈ A := Decidable.byContradiction fun hy ↦ hboth ⟨hx, hy⟩
        rcases hw.2.1 (Or.inr ⟨hx, hy⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, ← hpsiP] <;> omega
  have hcc := compatCount_add_eq P hi1 hi2 hxy
  have hleP := compatCount_le_fgWeight P hi1 hi2
  have hle₁ := compatCount_le_fgWeight (addComparison P hxy.2) hi1 hi2
  have hle₂ := compatCount_le_fgWeight (addComparison P hxy.1) hi1 hi2
  rw [phiStar_def, phiStar_def, phiStar_def]
  omega

/-- Every comparison tree selecting rank $i$ on $P$ has at least $\Phi^*(P)$ leaves. -/
theorem thm_phi_leaves {P : PartialOrder α} {i : ℕ} {T : ComparisonTree α}
    (hsel : T.SelectsRank P i) : phiStar P i ≤ T.numLeaves := by
  induction T generalizing P with
  | leaf e => rw [(weights_of_leaf_selectsRank hsel).2.2.2, ComparisonTree.numLeaves_leaf]
  | node a b l r ihl ihr =>
    obtain ⟨hi1, hi2⟩ := hsel.1
    by_cases hab : Incomparable P a b
    · have hl : l.SelectsRank (addComparison P hab.2) i :=
        ComparisonTree.selectsRank_iff.mpr ⟨⟨hi1, hi2⟩, fun σ hσ ↦ by
          obtain ⟨hσP, hlt⟩ := (isLinearExtension_addComparison_iff_lt P hab.2 σ).mp hσ
          have hev := hsel.eval_eq σ hσP; rwa [ComparisonTree.eval_node, decide_eq_true hlt] at hev⟩
      have hr : r.SelectsRank (addComparison P hab.1) i :=
        ComparisonTree.selectsRank_iff.mpr ⟨⟨hi1, hi2⟩, fun σ hσ ↦ by
          obtain ⟨hσP, hba⟩ := (isLinearExtension_addComparison_iff P hab.1 σ).mp hσ
          have hev := hsel.eval_eq σ hσP
          rwa [ComparisonTree.eval_node, decide_eq_false (not_lt_of_ge hba)] at hev⟩
      exact (phiStar_le_add_of_incomparable P hi1 hi2 hab).trans (Nat.add_le_add (ihl hl) (ihr hr))
    · classical
      by_cases hba : P.le b a
      · have hr : r.SelectsRank P i := ComparisonTree.selectsRank_iff.mpr ⟨⟨hi1, hi2⟩, fun σ hσ ↦ by
          have hle := @Equiv.IsLinearExtension.symm_le_of_le _ _ _ P.toLE σ hσ b a hba
          have hev := hsel.eval_eq σ hσ
          rwa [ComparisonTree.eval_node, decide_eq_false (not_lt_of_ge hle)] at hev⟩
        exact (ihr hr).trans (Nat.le_add_left _ _)
      · have hab_lt : P.lt a b := (P.lt_iff_le_not_ge a b).mpr
          ⟨Decidable.byContradiction fun hn ↦ hab ⟨hn, hba⟩, hba⟩
        have hl : l.SelectsRank P i := ComparisonTree.selectsRank_iff.mpr ⟨⟨hi1, hi2⟩, fun σ hσ ↦ by
          have hlt := @Equiv.IsLinearExtension.symm_lt_of_lt _ _ _ P σ hσ a b hab_lt
          have hev := hsel.eval_eq σ hσ; rwa [ComparisonTree.eval_node, decide_eq_true hlt] at hev⟩
        exact (ihl hl).trans (Nat.le_add_right _ _)

/-- Every comparison tree selecting rank $i$ on $P$ with worst-case active cost at most $d$
satisfies $\Phi^*(P) \le 2^d$ in both $\mathbb{N}$ and $\mathbb{Z}$. -/
theorem thm_phi_two_pow {P : PartialOrder α} {i d : ℕ} {T : ComparisonTree α}
    (hsel : T.SelectsRank P i) (hcost : T.HasWorstCostLe P d) :
    phiStar P i ≤ 2 ^ d ∧ phiStarInt P i ≤ (2 : ℤ) ^ d := by
  obtain ⟨T', hsel', hd', _⟩ := ComparisonTree.exists_depth_le_of_hasWorstCostLe hsel hcost
  have hnat : phiStar P i ≤ 2 ^ d :=
    (thm_phi_leaves hsel').trans
      (T'.numLeaves_le_two_pow_depth.trans (Nat.pow_le_pow_right (by omega) hd'))
  refine ⟨hnat, ?_⟩
  rw [← natCast_phiStar_eq_phiStarInt P hsel.one_le hsel.le_card]
  exact_mod_cast hnat

/-- **Combined weight complexity lower bound**: for $1 \le i \le |\alpha|$,
$\lceil \log_2 \Phi^*(P) \rceil \le V_i(P)$. -/
theorem thm_phi (P : PartialOrder α) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) :
    Nat.clog 2 (phiStar P i) ≤ posetSelectionComplexity P i := by
  obtain ⟨T, hsel, hd⟩ := exists_selectsRank_depth_eq_posetSelectionComplexity P hi1 hi2
  rw [← hd, Nat.clog_le_iff_le_pow one_lt_two]
  exact (thm_phi_two_pow hsel (ComparisonTree.hasWorstCostLe_of_depth_le le_rfl)).1
end PhiStarBound

section CrucialComparisonBound
variable {α : Type u} [Fintype α]

/-- Maximum crucial-comparison lower bound $\mathrm{KEY}(P) = \max_{s \in C(P)}
(a_P(L \cup \{e\}) + b_P(L))$. -/
noncomputable def keyBound (P : PartialOrder α) (i : ℕ) : ℕ :=
  ({s : Set α × α × Set α | IsCompatibleSolution P i s}.toFinite.toFinset).sup
    fun s ↦ aVal P (s.1 ∪ {s.2.1}) + bVal P s.1

lemma keyBound_def (P : PartialOrder α) (i : ℕ) :
    keyBound P i =
      ({s : Set α × α × Set α | IsCompatibleSolution P i s}.toFinite.toFinset).sup
        (fun s ↦ aVal P (s.1 ∪ {s.2.1}) + bVal P s.1) := rfl

private lemma aVal_add_bVal_step_le {Q : PartialOrder α} {u v : α} (hnot : ¬ Q.le v u)
    {σ : Fin (Fintype.card α) ≃ α} (hσQ : @Equiv.IsLinearExtension _ _ _ Q.toLE σ)
    (huv : σ.symm u < σ.symm v) (k : Fin (Fintype.card α)) :
    aVal Q ({x : α | σ.symm x < k} ∪ {σ k}) + bVal Q {x : α | σ.symm x < k} ≤
      aVal (addComparison Q hnot) ({x : α | σ.symm x < k} ∪ {σ k}) +
        bVal (addComparison Q hnot) {x : α | σ.symm x < k} + 1 := by
  let L : Set α := {x : α | σ.symm x < k}
  let A : Set α := L ∪ {σ k}
  change aVal Q A + bVal Q L ≤
    aVal (addComparison Q hnot) A + bVal (addComparison Q hnot) L + 1
  have hA_eq : A = {x : α | σ.symm x ≤ k} := by
    ext x; simp only [A, L, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim le_of_lt fun hx ↦ by simp [hx],
      fun hle ↦ (lt_or_eq_of_le hle).imp_right fun heq ↦ σ.symm_apply_eq.mp heq⟩
  have hL_low : @IsLowerSet α Q.toLE L := fun a b hba ha ↦
    lt_of_le_of_lt (@Equiv.IsLinearExtension.symm_le_of_le _ _ _ Q.toLE σ hσQ b a hba) ha
  have hA_low : @IsLowerSet α Q.toLE A := fun a b hba ha ↦ by
    rw [hA_eq] at ha ⊢
    exact (@Equiv.IsLinearExtension.symm_le_of_le _ _ _ Q.toLE σ hσQ b a hba).trans ha
  have hA_ne : A.Nonempty := ⟨σ k, Or.inr rfl⟩
  have hLc_ne : Lᶜ.Nonempty := ⟨σ k, by simp [L]⟩
  have ha_notMem (hv : v ∉ A) : aVal (addComparison Q hnot) A = aVal Q A := by
    have hset : {x : α | @Maximal α (addComparison Q hnot).toLE (· ∈ A) x} =
        {x : α | @Maximal α Q.toLE (· ∈ A) x} := by
      ext z; simp only [Set.mem_ofPred_eq]
      refine ⟨fun ⟨hzA, hmax⟩ ↦ ⟨hzA, fun w hwA hzw ↦ ?_⟩,
        fun ⟨hzA, hmax⟩ ↦ ⟨hzA, fun w hwA hzw ↦ ?_⟩⟩
      · exact (hmax hwA (Or.inl hzw)).elim id fun ⟨_, hvz⟩ ↦ (hv (hA_low hvz hzA)).elim
      · exact Or.inl (hmax hwA (hzw.elim id fun ⟨_, hvw⟩ ↦ (hv (hA_low hvw hwA)).elim))
    rw [aVal_def (addComparison Q hnot), aVal_def Q, hset]
  have hb_mem (hu : u ∈ L) : bVal (addComparison Q hnot) L = bVal Q L := by
    have hset : {x : α | @Minimal α (addComparison Q hnot).toLE (· ∈ Lᶜ) x} =
        {x : α | @Minimal α Q.toLE (· ∈ Lᶜ) x} := by
      ext z; simp only [Set.mem_ofPred_eq]
      refine ⟨fun ⟨hzL, hmin⟩ ↦ ⟨hzL, fun w hwL hwz ↦ ?_⟩,
        fun ⟨hzL, hmin⟩ ↦ ⟨hzL, fun w hwL hwz ↦ ?_⟩⟩
      · exact (hmin hwL (Or.inl hwz)).elim id fun ⟨hzu, _⟩ ↦ (hzL (hL_low hzu hu)).elim
      · exact Or.inl (hmin hwL (hwz.elim id fun ⟨hwu, _⟩ ↦ (hwL (hL_low hwu hu)).elim))
    rw [bVal_def (addComparison Q hnot), bVal_def Q, hset]
  by_cases huL : u ∈ L
  · rw [hb_mem huL]
    by_cases hvA : v ∈ A
    · have huA : u ∈ A := Or.inl huL
      let SA := {x : α | @Maximal α Q.toLE (· ∈ A) x}
      have hsub : SA \ {u} ⊆ {x : α | @Maximal α (addComparison Q hnot).toLE (· ∈ A) x} := by
        intro z ⟨hz_max, hzu⟩
        refine ⟨hz_max.prop, fun w hwA hzw ↦ ?_⟩
        rcases hzw with hzw_Q | ⟨hzu_le, _⟩
        · exact Or.inl (hz_max.2 hwA hzw_Q)
        · exact (hzu (Q.le_antisymm z u hzu_le (hz_max.2 huA hzu_le))).elim
      have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
      have h1 : SA.ncard ≤ (SA \ {u}).ncard + 1 := by
        by_cases hmem : u ∈ SA
        · rw [Set.ncard_sdiff_singleton_add_one hmem]
        · have hsub0 : SA ⊆ SA \ {u} := fun z hz ↦ ⟨hz, fun hzu ↦ hmem (hzu ▸ hz)⟩
          have hc0 := Set.ncard_le_ncard hsub0 (Set.toFinite _); omega
      have ha_eq : aVal Q A + 1 = SA.ncard := aVal_add_one Q hA_ne
      have ha'_eq := aVal_add_one (addComparison Q hnot) hA_ne
      omega
    · rw [ha_notMem hvA]; omega
  · have hvA : v ∉ A := by
      rw [hA_eq]; simp only [Set.mem_ofPred_eq, not_le]
      have hge : k ≤ σ.symm u := not_lt.mp huL
      exact lt_of_le_of_lt hge huv
    have hvL : v ∉ L := fun hvL ↦ hvA (Or.inl hvL)
    rw [ha_notMem hvA]
    let SL := {x : α | @Minimal α Q.toLE (· ∈ Lᶜ) x}
    have hsub : SL \ {v} ⊆ {x : α | @Minimal α (addComparison Q hnot).toLE (· ∈ Lᶜ) x} := by
      intro z ⟨hz_min, hzv⟩
      refine ⟨hz_min.prop, fun w hwL hwz ↦ ?_⟩
      rcases hwz with hwz_Q | ⟨_, hvz_le⟩
      · exact Or.inl (hz_min.2 hwL hwz_Q)
      · exact (hzv (Q.le_antisymm z v (hz_min.2 hvL hvz_le) hvz_le)).elim
    have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h1 : SL.ncard ≤ (SL \ {v}).ncard + 1 := by
      by_cases hmem : v ∈ SL
      · rw [Set.ncard_sdiff_singleton_add_one hmem]
      · have hsub0 : SL ⊆ SL \ {v} := fun z hz ↦ ⟨hz, fun hzv ↦ hmem (hzv ▸ hz)⟩
        have hc0 := Set.ncard_le_ncard hsub0 (Set.toFinite _); omega
    have hb_eq : bVal Q L + 1 = SL.ncard := bVal_add_one Q hLc_ne
    have hb'_eq := bVal_add_one (addComparison Q hnot) hLc_ne
    omega

private lemma aVal_add_bVal_le_pathCost {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α)
    (σ : Fin (Fintype.card α) ≃ α) (k : Fin (Fintype.card α)) (hk : (k : ℕ) = i - 1)
    (hcardL : {x : α | σ.symm x < k}.ncard = i - 1) {T : ComparisonTree α} {Q : PartialOrder α}
    (hsel : T.SelectsRank Q i) (hσQ : @Equiv.IsLinearExtension _ _ _ Q.toLE σ) :
    aVal Q ({x : α | σ.symm x < k} ∪ {σ k}) + bVal Q {x : α | σ.symm x < k} ≤
      T.pathCost (fun x y ↦ decide (σ.symm x < σ.symm y)) := by
  induction T generalizing Q with
  | leaf e =>
    let L : Set α := {x : α | σ.symm x < k}
    have hk_eq : k = ⟨i - 1, by omega⟩ := Fin.ext hk
    have hsQ : IsCompatibleSolution Q i (L, σ k, {x : α | k < σ.symm x}) :=
      ⟨hcardL, ⟨hi1, hi2⟩, σ, hσQ, by simp [L, hk_eq], by rw [hk_eq], by simp [hk_eq]⟩
    obtain ⟨hL_low, _, _, _⟩ := (isCompatibleSolution_iff_downSet_minimal Q hi1 hi2).mp hsQ
    obtain ⟨hA_low, hcardA, _, _, _⟩ := (isCompatibleSolution_iff_initial_maximal Q hi1 hi2).mp hsQ
    have hc : compatCount Q i = 1 := (compatCount_eq_one_of_leaf_selectsRank hsel).2
    have hb := compatCount_eq_sum_bVal Q hi1 hi2; rw [hc] at hb
    have ha := compatCount_eq_sum_aVal Q hi1 hi2; rw [hc] at ha
    have hb0 := (sum_two_pow_eq_one_of_sum_add_one_eq_one hb.symm).1 L
      ((Set.Finite.mem_toFinset _).mpr ⟨hL_low, hcardL⟩)
    have ha0 := (sum_two_pow_eq_one_of_sum_add_one_eq_one ha.symm).1 (L ∪ {σ k})
      ((Set.Finite.mem_toFinset _).mpr ⟨hA_low, hcardA⟩)
    change aVal Q (L ∪ {σ k}) + bVal Q L ≤ _
    rw [ha0, hb0, ComparisonTree.pathCost_leaf]
  | node x y l r ihl ihr =>
    by_cases hlt : σ.symm x < σ.symm y
    · have hnot : ¬ Q.le y x := fun hyx ↦
        not_le_of_gt hlt (@Equiv.IsLinearExtension.symm_le_of_le _ _ _ Q.toLE σ hσQ y x hyx)
      have hne : x ≠ y := fun h ↦ lt_irrefl _ (h ▸ hlt)
      have hl : l.SelectsRank (addComparison Q hnot) i :=
        ComparisonTree.selectsRank_iff.mpr ⟨⟨hi1, hi2⟩, fun τ hτ ↦ by
          obtain ⟨hτQ, hle⟩ := (isLinearExtension_addComparison_iff Q hnot τ).mp hτ
          have hlt' : τ.symm x < τ.symm y :=
            lt_of_le_of_ne hle fun h ↦ hne (τ.symm.injective h)
          have hev := hsel.eval_eq τ hτQ
          rwa [ComparisonTree.eval_node, decide_eq_true hlt'] at hev⟩
      have hσQ' : @Equiv.IsLinearExtension _ _ _ (addComparison Q hnot).toLE σ :=
        (isLinearExtension_addComparison_iff Q hnot σ).mpr ⟨hσQ, hlt.le⟩
      have hstep := aVal_add_bVal_step_le hnot hσQ hlt k
      have hrec := ihl hl hσQ'
      rw [ComparisonTree.pathCost_node, decide_eq_true hlt]; dsimp; omega
    · by_cases hxy_eq : x = y
      · subst hxy_eq
        have hr : r.SelectsRank Q i :=
          ComparisonTree.selectsRank_iff.mpr ⟨⟨hi1, hi2⟩, fun τ hτ ↦ by
            have hev := hsel.eval_eq τ hτ
            rwa [ComparisonTree.eval_node, decide_eq_false (lt_irrefl _)] at hev⟩
        have hrec := ihr hr hσQ
        rw [ComparisonTree.pathCost_node, decide_eq_false hlt]; dsimp; omega
      · have hgt : σ.symm y < σ.symm x :=
          lt_of_le_of_ne (le_of_not_gt hlt) fun h ↦ hxy_eq (σ.symm.injective h.symm)
        have hnot : ¬ Q.le x y := fun hxy ↦
          not_le_of_gt hgt (@Equiv.IsLinearExtension.symm_le_of_le _ _ _ Q.toLE σ hσQ x y hxy)
        have hr : r.SelectsRank (addComparison Q hnot) i :=
          ComparisonTree.selectsRank_iff.mpr ⟨⟨hi1, hi2⟩, fun τ hτ ↦ by
            obtain ⟨hτQ, hle⟩ := (isLinearExtension_addComparison_iff Q hnot τ).mp hτ
            have hev := hsel.eval_eq τ hτQ
            rwa [ComparisonTree.eval_node, decide_eq_false (not_lt_of_ge hle)] at hev⟩
        have hσQ' : @Equiv.IsLinearExtension _ _ _ (addComparison Q hnot).toLE σ :=
          (isLinearExtension_addComparison_iff Q hnot σ).mpr ⟨hσQ, hgt.le⟩
        have hstep := aVal_add_bVal_step_le hnot hσQ hgt k
        have hrec := ihr hr hσQ'
        rw [ComparisonTree.pathCost_node, decide_eq_false hlt]; dsimp; omega

/-- **Crucial-comparison complexity lower bound**: for $1 \le i \le |\alpha|$,
$\mathrm{KEY}(P) \le V_i(P)$. -/
theorem thm_key (P : PartialOrder α) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) :
    keyBound P i ≤ posetSelectionComplexity P i := by
  obtain ⟨T, hsel, hd⟩ := exists_selectsRank_depth_eq_posetSelectionComplexity P hi1 hi2
  rw [keyBound_def, ← hd]
  refine Finset.sup_le fun ⟨L, e, U⟩ hs ↦ ?_
  obtain ⟨hcardL, _, σ, hσP, hL, he, _⟩ := (Set.Finite.mem_toFinset _).mp hs
  dsimp at hcardL hL he ⊢
  rw [hL] at hcardL
  rw [hL, he]
  exact (aVal_add_bVal_le_pathCost hi1 hi2 σ ⟨i - 1, by omega⟩ rfl hcardL hsel hσP).trans
    (T.pathCost_le_depth _)
end CrucialComparisonBound

section DiscreteHelpers
private lemma isLowerSet_discretePartialOrder {α : Type u} (S : Set α) :
    @IsLowerSet α (discretePartialOrder α).toLE S :=
  fun _ _ hba ha ↦ (discretePartialOrder_le_iff.mp hba) ▸ ha

private lemma bVal_discretePartialOrder {α : Type u} (L : Set α) :
    bVal (discretePartialOrder α) L = Lᶜ.ncard - 1 := by
  have hset : {x : α | @Minimal α (discretePartialOrder α).toLE (· ∈ Lᶜ) x} = Lᶜ := by
    ext x; refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun _ _ hyx ↦ ?_⟩⟩; exact hyx.symm
  rw [bVal_def, hset]

private lemma aVal_discretePartialOrder {α : Type u} (A : Set α) :
    aVal (discretePartialOrder α) A = A.ncard - 1 := by
  have hset : {x : α | @Maximal α (discretePartialOrder α).toLE (· ∈ A) x} = A := by
    ext x; refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun _ _ hxy ↦ ?_⟩⟩; exact hxy.symm
  rw [aVal_def, hset]
end DiscreteHelpers

section CombinedBoundAndDiscrete
variable {α : Type u} [Fintype α]

/-- Combined lower bound $\mathrm{LB}(P) = \max\{\lceil \log_2 \Phi^*(P) \rceil,
\mathrm{KEY}(P)\}$. -/
noncomputable def combinedLB (P : PartialOrder α) (i : ℕ) : ℕ :=
  max (Nat.clog 2 (phiStar P i)) (keyBound P i)

lemma combinedLB_def (P : PartialOrder α) (i : ℕ) :
    combinedLB P i = max (Nat.clog 2 (phiStar P i)) (keyBound P i) := rfl

/-- **Combined lower bound and dominance**: for $1 \le i \le |\alpha|$, $\mathrm{LB}(P) \le V_i(P)$,
and $\mathrm{LB}(P)$ is at least $\lceil \log_2 |C(P)| \rceil$,
$\lceil \log_2 \mathrm{FG}(P) \rceil$, and $\lceil \log_2 \mathrm{FG}^\delta(P) \rceil$. -/
theorem cor_combined (P : PartialOrder α) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) :
    combinedLB P i ≤ posetSelectionComplexity P i ∧
      Nat.clog 2 (compatCount P i) ≤ combinedLB P i ∧
      Nat.clog 2 (fgWeight P i) ≤ combinedLB P i ∧
      Nat.clog 2 (fgDualWeight P i) ≤ combinedLB P i := by
  have hfg := compatCount_le_fgWeight P hi1 hi2
  have hfgd := compatCount_le_fgDualWeight P hi1 hi2
  have hle_fg : fgWeight P i ≤ phiStar P i := by rw [phiStar_def]; omega
  have hle_fgd : fgDualWeight P i ≤ phiStar P i := by rw [phiStar_def]; omega
  have hle_cc : compatCount P i ≤ phiStar P i := hfg.trans hle_fg
  rw [combinedLB_def]
  exact ⟨max_le (thm_phi P hi1 hi2) (thm_key P hi1 hi2),
    (Nat.clog_mono_right 2 hle_cc).trans (le_max_left _ _),
    (Nat.clog_mono_right 2 hle_fg).trans (le_max_left _ _),
    (Nat.clog_mono_right 2 hle_fgd).trans (le_max_left _ _)⟩

private lemma toFinset_sizedDownSet_zero_discrete (n : ℕ) :
    {L : Set (Fin n) | IsSizedDownSet (discretePartialOrder (Fin n)) 0 L}.toFinite.toFinset =
      {∅} := by
  ext L
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, isSizedDownSet_iff,
    Finset.mem_singleton]
  exact ⟨fun ⟨_, h0⟩ ↦ (Set.ncard_eq_zero (s := L)).mp h0,
    fun h ↦ ⟨isLowerSet_discretePartialOrder L, by rw [h, Set.ncard_empty]⟩⟩

private lemma toFinset_sizedDownSet_self_discrete (n : ℕ) :
    {A : Set (Fin n) | IsSizedDownSet (discretePartialOrder (Fin n)) n A}.toFinite.toFinset =
      {Set.univ} := by
  ext A
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, isSizedDownSet_iff,
    Finset.mem_singleton]
  refine ⟨fun ⟨_, hn⟩ ↦ Set.eq_of_subset_of_ncard_le (Set.subset_univ A) ?_,
    fun h ↦ ⟨isLowerSet_discretePartialOrder A, ?_⟩⟩
  · rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, hn]
  · rw [h, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Exact weights on the discrete order $E_n = (\mathrm{Fin}\,n, =)$ at rank $i = 1$ ($n \ge 1$):
$\mathrm{FG}(E_n) = 2^{n - 1}$, $\mathrm{FG}^\delta(E_n) = n$, $|C(E_n)| = n$,
$\Phi^*(E_n) = 2^{n - 1}$, and $\mathrm{KEY}(E_n) = n - 1$. -/
theorem discrete_min_weights {n : ℕ} (hn : 1 ≤ n) :
    fgWeight (discretePartialOrder (Fin n)) 1 = 2 ^ (n - 1) ∧
      fgDualWeight (discretePartialOrder (Fin n)) 1 = n ∧
      compatCount (discretePartialOrder (Fin n)) 1 = n ∧
      phiStar (discretePartialOrder (Fin n)) 1 = 2 ^ (n - 1) ∧
      keyBound (discretePartialOrder (Fin n)) 1 = n - 1 := by
  have hb_emp : bVal (discretePartialOrder (Fin n)) ∅ = n - 1 := by
    rw [bVal_discretePartialOrder, Set.compl_empty, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hfg : fgWeight (discretePartialOrder (Fin n)) 1 = 2 ^ (n - 1) := by
    rw [fgWeight_def, Nat.sub_self, toFinset_sizedDownSet_zero_discrete, Finset.sum_singleton,
      hb_emp]
  have hcc : compatCount (discretePartialOrder (Fin n)) 1 = n := by
    rw [compatCount_eq_sum_bVal (discretePartialOrder (Fin n)) le_rfl (by simpa using hn),
      Nat.sub_self, toFinset_sizedDownSet_zero_discrete, Finset.sum_singleton, hb_emp]
    omega
  have ha0 : ∀ A ∈ {A : Set (Fin n) |
      IsSizedDownSet (discretePartialOrder (Fin n)) 1 A}.toFinite.toFinset,
      aVal (discretePartialOrder (Fin n)) A = 0 := fun A hA ↦ by
    obtain ⟨_, hc⟩ := (Set.Finite.mem_toFinset _).mp hA
    rw [aVal_discretePartialOrder, hc]
  have hfgd : fgDualWeight (discretePartialOrder (Fin n)) 1 = n := by
    have ha_sum := compatCount_eq_sum_aVal (discretePartialOrder (Fin n)) le_rfl (by simpa using hn)
    rw [fgDualWeight_def, Finset.sum_congr rfl fun A hA ↦ by rw [ha0 A hA, pow_zero]]
    rw [hcc, Finset.sum_congr rfl fun A hA ↦ by rw [ha0 A hA]] at ha_sum
    exact ha_sum.symm
  have hphi : phiStar (discretePartialOrder (Fin n)) 1 = 2 ^ (n - 1) := by
    rw [phiStar_def, hfg, hfgd, hcc]; omega
  have hkey : keyBound (discretePartialOrder (Fin n)) 1 = n - 1 := by
    rw [keyBound_def]
    refine le_antisymm (Finset.sup_le fun ⟨L, x, U⟩ hs ↦ ?_) ?_
    · obtain ⟨_, hL_card, _, _⟩ := (isCompatibleSolution_iff_downSet_minimal
        (discretePartialOrder (Fin n)) le_rfl (by simpa using hn)).mp
        ((Set.Finite.mem_toFinset _).mp hs)
      obtain ⟨_, hA_card, _, _, _⟩ := (isCompatibleSolution_iff_initial_maximal
        (discretePartialOrder (Fin n)) le_rfl (by simpa using hn)).mp
        ((Set.Finite.mem_toFinset _).mp hs)
      have hL_emp : L = ∅ := (Set.ncard_eq_zero (s := L)).mp hL_card
      dsimp; rw [hL_emp, hb_emp, aVal_discretePartialOrder,
        show (∅ ∪ {x} : Set (Fin n)).ncard = 1 by rwa [hL_emp] at hA_card]
      omega
    · have hx0 : @Minimal (Fin n) (discretePartialOrder (Fin n)).toLE (· ∈ (∅ : Set (Fin n))ᶜ)
          ⟨0, hn⟩ := by
        refine ⟨fun h ↦ False.elim h, fun _ _ hyx ↦ ?_⟩
        exact hyx.symm
      have hmem : ((∅ : Set (Fin n)), (⟨0, hn⟩ : Fin n), ((∅ : Set (Fin n)) ∪ {⟨0, hn⟩})ᶜ) ∈
          {s | IsCompatibleSolution (discretePartialOrder (Fin n)) 1 s}.toFinite.toFinset :=
        (Set.Finite.mem_toFinset _).mpr ((isCompatibleSolution_iff_downSet_minimal
          (discretePartialOrder (Fin n)) le_rfl (by simpa using hn)).mpr
          ⟨isLowerSet_discretePartialOrder ∅, Set.ncard_empty (Fin n), hx0, rfl⟩)
      have hle := Finset.le_sup (f := fun s : Set (Fin n) × Fin n × Set (Fin n) ↦
        aVal (discretePartialOrder (Fin n)) (s.1 ∪ {s.2.1}) +
          bVal (discretePartialOrder (Fin n)) s.1) hmem
      dsimp at hle; rw [hb_emp] at hle; omega
  exact ⟨hfg, hfgd, hcc, hphi, hkey⟩

/-- Concrete benchmark for minimum selection on four elements $(E_4, 1)$:
$\mathrm{FG} = 8$, $\mathrm{FG}^\delta = 4$, $|C| = 4$, $\Phi^* = 8$, and
$\mathrm{LB}(E_4, 1) = 3$. -/
theorem discrete_four_min_benchmark :
    fgWeight (discretePartialOrder (Fin 4)) 1 = 8 ∧
      fgDualWeight (discretePartialOrder (Fin 4)) 1 = 4 ∧
      compatCount (discretePartialOrder (Fin 4)) 1 = 4 ∧
      phiStar (discretePartialOrder (Fin 4)) 1 = 8 ∧
      combinedLB (discretePartialOrder (Fin 4)) 1 = 3 := by
  obtain ⟨hfg, hfgd, hcc, hphi, hkey⟩ := discrete_min_weights (n := 4) (by omega)
  have h8 : (2 : ℕ) ^ (4 - 1) = 8 := by decide
  have hclog : Nat.clog 2 8 = 3 := by decide
  rw [h8] at hfg hphi
  exact ⟨hfg, hfgd, hcc, hphi, by rw [combinedLB_def, hphi, hkey, hclog]; omega⟩
end CombinedBoundAndDiscrete

section ExtremalityOfPhiStar

/-- Additive weight family $\Psi_{F, G}(P) = |C(P)| + \sum_{L \in \mathcal{D}_{i - 1}(P)} F(b_P(L))
+ \sum_{A \in \mathcal{D}_i(P)} G(a_P(A))$ over $\mathbb{Z}$. -/
noncomputable def psiFamily {α : Type u} [Fintype α] (F G : ℕ → ℤ) (P : PartialOrder α)
    (i : ℕ) : ℤ :=
  (compatCount P i : ℤ) +
    (∑ L ∈ {L : Set α | IsSizedDownSet P (i - 1) L}.toFinite.toFinset, F (bVal P L)) +
    (∑ A ∈ {A : Set α | IsSizedDownSet P i A}.toFinite.toFinset, G (aVal P A))

lemma psiFamily_def {α : Type u} [Fintype α] (F G : ℕ → ℤ) (P : PartialOrder α) (i : ℕ) :
    psiFamily F G P i =
      (compatCount P i : ℤ) +
        (∑ L ∈ {L : Set α | IsSizedDownSet P (i - 1) L}.toFinite.toFinset, F (bVal P L)) +
        (∑ A ∈ {A : Set α | IsSizedDownSet P i A}.toFinite.toFinset, G (aVal P A)) := rfl

private lemma natCast_sum {β : Type*} (s : Finset β) (f : β → ℕ) :
    ((∑ x ∈ s, f x : ℕ) : ℤ) = ∑ x ∈ s, (f x : ℤ) := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert _ _ hnot ih => simp [Finset.sum_insert hnot, ih]

/-- Evaluating $\Psi_{F, G}$ at $F(t) = G(t) = 2^t - t - 1$ recovers $\Phi^*(P)$ for
$1 \le i \le |\alpha|$. -/
theorem psiFamily_canonical_eq_phiStarInt {α : Type u} [Fintype α] (P : PartialOrder α) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) :
    psiFamily (fun t ↦ (2 : ℤ) ^ t - (t : ℤ) - 1) (fun t ↦ (2 : ℤ) ^ t - (t : ℤ) - 1) P i =
      phiStarInt P i := by
  have hL : (∑ L ∈ {L : Set α | IsSizedDownSet P (i - 1) L}.toFinite.toFinset,
      ((2 : ℤ) ^ bVal P L - (bVal P L : ℤ) - 1)) = (fgWeight P i : ℤ) - (compatCount P i : ℤ) := by
    rw [fgWeight_def, compatCount_eq_sum_bVal P hi1 hi2, natCast_sum, natCast_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; omega
  have hA : (∑ A ∈ {A : Set α | IsSizedDownSet P i A}.toFinite.toFinset,
      ((2 : ℤ) ^ aVal P A - (aVal P A : ℤ) - 1)) =
      (fgDualWeight P i : ℤ) - (compatCount P i : ℤ) := by
    rw [fgDualWeight_def, compatCount_eq_sum_aVal P hi1 hi2, natCast_sum, natCast_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; omega
  rw [psiFamily_def, hL, hA, phiStarInt_def]; omega

private lemma psiFamily_discrete_one {F G : ℕ → ℤ} (hG0 : G 0 = 0) {n : ℕ} (hn : 1 ≤ n) :
    psiFamily F G (discretePartialOrder (Fin n)) 1 = (n : ℤ) + F (n - 1) := by
  have hcc : compatCount (discretePartialOrder (Fin n)) 1 = n := (discrete_min_weights hn).2.2.1
  have hb_emp : bVal (discretePartialOrder (Fin n)) ∅ = n - 1 := by
    rw [bVal_discretePartialOrder, Set.compl_empty, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have ha0 : ∀ A ∈ {A : Set (Fin n) |
      IsSizedDownSet (discretePartialOrder (Fin n)) 1 A}.toFinite.toFinset,
      G (aVal (discretePartialOrder (Fin n)) A) = 0 := fun A hA ↦ by
    rw [aVal_discretePartialOrder, ((Set.Finite.mem_toFinset _).mp hA).2, Nat.sub_self, hG0]
  rw [psiFamily_def, hcc, Nat.sub_self, toFinset_sizedDownSet_zero_discrete, Finset.sum_singleton,
    hb_emp, Finset.sum_eq_zero ha0, add_zero]

private lemma psiFamily_discrete_self {F G : ℕ → ℤ} (hF0 : F 0 = 0) {n : ℕ} (hn : 1 ≤ n) :
    psiFamily F G (discretePartialOrder (Fin n)) n = (n : ℤ) + G (n - 1) := by
  have ha_univ : aVal (discretePartialOrder (Fin n)) Set.univ = n - 1 := by
    rw [aVal_discretePartialOrder, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcc : compatCount (discretePartialOrder (Fin n)) n = n := by
    rw [compatCount_eq_sum_aVal (discretePartialOrder (Fin n)) hn (by simp),
      toFinset_sizedDownSet_self_discrete, Finset.sum_singleton, ha_univ]; omega
  have hb0 : ∀ L ∈ {L : Set (Fin n) |
      IsSizedDownSet (discretePartialOrder (Fin n)) (n - 1) L}.toFinite.toFinset,
      F (bVal (discretePartialOrder (Fin n)) L) = 0 := fun L hL ↦ by
    have hcompl := Set.ncard_add_ncard_compl L
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, ((Set.Finite.mem_toFinset _).mp hL).2] at hcompl
    rw [bVal_discretePartialOrder, show Lᶜ.ncard = 1 by omega, Nat.sub_self, hF0]
  rw [psiFamily_def, hcc, toFinset_sizedDownSet_self_discrete, Finset.sum_singleton, ha_univ,
    Finset.sum_eq_zero hb0, add_zero]

/-- **Extremality of $\Phi^*$ within $\Psi_{F, G}$**: if $F(0) = G(0) = 0$ and $\Psi_{F, G}$ is a
valid leaf-count lower bound on $(E_n, 1)$ and $(E_n, n)$ for every $n \ge 1$, then
$F(t), G(t) \le 2^t - t - 1$ for all $t \ge 0$, and hence $\Psi_{F, G}(P) \le \Phi^*(P)$ on every
poset selection instance $(P, i)$ with $1 \le i \le |\alpha|$. -/
theorem prop_phiopt {F G : ℕ → ℤ} (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    (hmin : ∀ n : ℕ, 1 ≤ n →
      psiFamily F G (discretePartialOrder (Fin n)) 1 ≤ (2 : ℤ) ^ selectionComplexity n 1)
    (hmax : ∀ n : ℕ, 1 ≤ n →
      psiFamily F G (discretePartialOrder (Fin n)) n ≤ (2 : ℤ) ^ selectionComplexity n n) :
    (∀ t : ℕ, F t ≤ (2 : ℤ) ^ t - (t : ℤ) - 1 ∧ G t ≤ (2 : ℤ) ^ t - (t : ℤ) - 1) ∧
      ∀ {α : Type u} [Fintype α] (P : PartialOrder α) {i : ℕ},
        1 ≤ i → i ≤ Fintype.card α → psiFamily F G P i ≤ phiStarInt P i := by
  have hFG : ∀ t : ℕ, F t ≤ (2 : ℤ) ^ t - (t : ℤ) - 1 ∧ G t ≤ (2 : ℤ) ^ t - (t : ℤ) - 1 :=
    fun t ↦ by
      have h1 := hmin (t + 1) (by omega); have h2 := hmax (t + 1) (by omega)
      rw [psiFamily_discrete_one hG0 (by omega), selectionComplexity_one (by omega),
        Nat.add_sub_cancel] at h1
      rw [psiFamily_discrete_self hF0 (by omega), selectionComplexity_self (by omega),
        Nat.add_sub_cancel] at h2
      push_cast at h1 h2; exact ⟨by omega, by omega⟩
  refine ⟨hFG, fun {α} _ P {i} hi1 hi2 ↦ ?_⟩
  rw [← psiFamily_canonical_eq_phiStarInt P hi1 hi2, psiFamily_def, psiFamily_def]
  have hL := Finset.sum_le_sum fun L (_ : L ∈ {L : Set α |
    IsSizedDownSet P (i - 1) L}.toFinite.toFinset) ↦ (hFG (bVal P L)).1
  have hA := Finset.sum_le_sum fun A (_ : A ∈ {A : Set α |
    IsSizedDownSet P i A}.toFinite.toFinset) ↦ (hFG (aVal P A)).2
  omega
end ExtremalityOfPhiStar

end Papers.arxiv_2610_18740
end
