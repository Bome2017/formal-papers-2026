module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Daniel Dobak, Vojtěch Rödl,
   Marcelo Sales, "On Ramsey numbers of Steiner systems", arXiv:2603.06799,
   https://arxiv.org/abs/2603.06799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06799.Projections
import Mathlib.Tactic

/-!
# Stepping-Up Case Analysis (Part I): Universe Lifting and Case I Claims

This module formalizes universe-lifting transfers for `OrderedHypergraph` and all Case I
structural and projection claims (plus the unified Remark 2.14 right-comb analysis also used in
Case II.3) in the proof of Proposition 2.10 (`ramsey_steiner.tex`, lines 1739–2878 & 2937–2950) of
Ayush Basu, Daniel Dobak, Vojtěch Rödl, and Marcelo Sales, *"On Ramsey numbers of Steiner systems"*
(`arXiv:2603.06799`):

- **Universe lifting** (`OrderedHypergraph.ulift`, `exists_mem_FFamily_containsMonoOrdCopy_ulift`,
  `exists_mem_revFFamily_containsMonoOrdCopy_ulift`): transfers monochromatic ordered copies in
  `FFamily.{0}` and `revFFamily.{0}` to arbitrary universe levels `FFamily.{u}` and
  `revFFamily.{u}`.
- **Case I.1** (`claim_caseI1_rightComb`, `claim_caseI1_proj`): when the special edge $X^I$ forms
  a balanced split and $(F, <)$ has color $0$, $\{x_0, x_{a_{k-2}}, \ldots, x_{a_{k-1}}\}$ is a
  right comb and $c^{-1}(0)$ contains a monochromatic copy of a member of
  $\mathcal{F}_{I'}^{(k-1)}(t)$.
- **Case I.2 & Case II.3** (`claim_caseI2_rightComb`, `claim_caseI2_proj`,
  `claim_caseI2_proj_separated`): unified via Remark 2.14 (`\label{rem: notofcolor2}`): whenever
  $X^I$ is a right comb and $(F, <)$ has color $\alpha \in \{0, 1\}$ (not color $2$),
  $\{x_0, x_1, \ldots, x_{a_{k-1}}\}$ is a right comb and $c^{-1}(\alpha)$ contains a monochromatic
  copy of a member of $\mathcal{F}_{I \setminus \{\max I\}}^{(k-1)}(a_{k-1} - 1)$ and hence of
  $\mathcal{F}_{I'}^{(k-1)}(t)$.
- **Case I.3** (`claim_caseI3_comb`, `claim_caseI3_proj`): when $X^I$ forms a left comb and
  $(F, <)$ has color $0$, there exists $m \in [k - 1, a_3]$ yielding either a right comb
  $\{x_0, x_m, \ldots, x_{a_3}\}$ (if $m < a_3 - t$) or a left comb
  $\{x_0, x_1, x_2, x_{k-1}, \ldots, x_{m-1}, x_{a_3}\}$ (if $m \ge a_3 - t$), so $c$ contains
  either a monochromatic copy of a member of $\mathcal{F}_{I'}^{(k-1)}(t)$ in color $0$ or a
  monochromatic clique $K_{t+2}^{(k-1)}$.

## Main declarations

- `Papers.«arxiv-2603.06799».OrderedHypergraph.ulift`: universe-lifted ordered hypergraph.
- `Papers.«arxiv-2603.06799».claim_caseI1_rightComb`, `claim_caseI1_proj`: Case I.1 claims
  (`\label{claim: CaseI.1St}`, `\label{claim: CaseI.1Proj}`).
- `Papers.«arxiv-2603.06799».claim_caseI2_rightComb`, `claim_caseI2_proj`,
  `claim_caseI2_proj_separated`: Case I.2 and Case II.3 claims (`\label{claim: CaseI.3St}`,
  `\label{claim: CaseI.3Proj}`, `\label{rem: notofcolor2}`, line 2941).
- `Papers.«arxiv-2603.06799».claim_caseI3_comb`, `claim_caseI3_proj`: Case I.3 claims
  (`\label{claim: CaseI.2St}`, `\label{claim: CaseI.2Proj}`).

## Source correspondence

- `ramsey_steiner.tex`, lines 1753–2013 (`\label{claim: CaseI.1St}`, `\label{claim: CaseI.1Proj}`):
  `claim_caseI1_rightComb`, `claim_caseI1_proj`.
- `ramsey_steiner.tex`, lines 2015–2283 & 2937–2950 (`\label{rem: notofcolor2}`,
  `\label{claim: CaseI.3St}`, `\label{claim: CaseI.3Proj}`):
  `claim_caseI2_rightComb`, `claim_caseI2_proj`, `claim_caseI2_proj_separated`.
- `ramsey_steiner.tex`, lines 2285–2878 (`\label{claim: CaseI.2St}`, `\label{claim: CaseI.2Proj}`):
  `claim_caseI3_comb`, `claim_caseI3_proj`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_06799

open Finset

universe u v

/-! ### 1. Universe Lifting for `OrderedHypergraph`, `FFamily`, and `revFFamily` -/

/-- Universe lift of an ordered $k$-uniform hypergraph from `Type v` to `Type (max u v)`. -/
@[expose]
def OrderedHypergraph.ulift {k : ℕ} (F : OrderedHypergraph.{v} k) :
    OrderedHypergraph.{max u v} k where
  V := ULift.{u} F.V
  fintypeV := Fintype.ofEquiv F.V Equiv.ulift.symm
  linearOrderV := LinearOrder.lift' Equiv.ulift Equiv.ulift.injective
  toUniformHypergraph := F.toUniformHypergraph.mapEquiv Equiv.ulift.symm

/-- Order isomorphism between `F.ulift.V` and `F.V`. -/
@[expose]
def OrderedHypergraph.uliftOrderIso {k : ℕ} (F : OrderedHypergraph.{v} k) :
    (OrderedHypergraph.ulift.{u} F).V ≃o F.V where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

private lemma OrderedHypergraph.mem_ulift_edges_iff {k : ℕ} (F : OrderedHypergraph.{v} k)
    (e : Finset (OrderedHypergraph.ulift.{u} F).V) :
    e ∈ (OrderedHypergraph.ulift.{u} F).edges ↔
      e.map (OrderedHypergraph.uliftOrderIso.{u} F).toEmbedding ∈ F.edges :=
  TauCeti.UniformHypergraph.mem_mapEquiv_edges_iff

theorem OrderedHypergraph.ordEmbeds_ulift {k : ℕ} (F : OrderedHypergraph.{v} k) :
    OrdEmbeds F (OrderedHypergraph.ulift.{u} F) := by
  rw [ordEmbeds_iff]
  refine ⟨(OrderedHypergraph.uliftOrderIso.{u} F).symm.toOrderEmbedding,
    isOrdEmbed_iff.mpr fun e he ↦ ?_⟩
  rw [OrderedHypergraph.mem_ulift_edges_iff, Finset.map_map]
  have hId : (OrderedHypergraph.uliftOrderIso.{u} F).symm.toOrderEmbedding.toEmbedding.trans
      (OrderedHypergraph.uliftOrderIso.{u} F).toEmbedding = .refl _ := by
    ext x; exact (OrderedHypergraph.uliftOrderIso.{u} F).apply_symm_apply x
  rwa [hId, Finset.map_refl]

theorem OrderedHypergraph.ulift_ordEmbeds {k : ℕ} (F : OrderedHypergraph.{v} k) :
    OrdEmbeds (OrderedHypergraph.ulift.{u} F) F :=
  ordEmbeds_iff.mpr ⟨(OrderedHypergraph.uliftOrderIso.{u} F).toOrderEmbedding,
    isOrdEmbed_iff.mpr fun _ he ↦ (OrderedHypergraph.mem_ulift_edges_iff F _).mp he⟩

theorem OrderedHypergraph.ulift_mem_FFamily {k n : ℕ} {I : Finset ℕ}
    {F : OrderedHypergraph.{v} k} (hF : F ∈ FFamily.{v} k n I) :
    OrderedHypergraph.ulift.{u} F ∈ FFamily.{max u v} k n I := by
  classical
  rcases mem_FFamily_iff.mp hF with ⟨x, xAux, hmono, hxI, hxAux, huniv, hedges⟩
  let φ := (OrderedHypergraph.uliftOrderIso.{u} F).symm
  rw [mem_FFamily_iff]
  refine ⟨fun i ↦ φ (x i), fun J ↦ φ (xAux J), fun _ _ hij hj ↦ φ.strictMono (hmono hij hj),
    congrArg φ hxI, fun _ hJ ↦ ⟨φ.monotone (hxAux hJ).1, φ.monotone (hxAux hJ).2⟩, ?_, ?_⟩
  · ext w
    simp only [Finset.mem_univ, true_iff, Finset.mem_union, Finset.mem_image]
    have hw : φ.symm w ∈ (Finset.Iic n).image x ∪ (omegaSet k n I).image xAux := by
      rw [← huniv]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hw with h1 | h2
    · left
      rcases Finset.mem_image.mp h1 with ⟨i, hi, hEq⟩
      exact ⟨i, hi, by rw [hEq, φ.apply_symm_apply]⟩
    · right
      rcases Finset.mem_image.mp h2 with ⟨J, hJ, hEq⟩
      exact ⟨J, hJ, by rw [hEq, φ.apply_symm_apply]⟩
  · ext e
    rw [OrderedHypergraph.mem_ulift_edges_iff, hedges]
    have himg : ∀ J : Finset ℕ,
        insert (φ (xAux J)) (J.image (fun i ↦ φ (x i))) =
          (insert (xAux J) (J.image x)).map φ.toEmbedding := by
      intro J; rw [Finset.map_insert, Finset.map_eq_image, Finset.image_image]; rfl
    have hId1 : (OrderedHypergraph.uliftOrderIso.{u} F).toEmbedding.trans φ.toEmbedding =
        .refl _ := by ext w; exact φ.apply_symm_apply w
    have hId2 : φ.toEmbedding.trans (OrderedHypergraph.uliftOrderIso.{u} F).toEmbedding =
        .refl _ := by ext w; exact φ.symm_apply_apply w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨J, hJ, hEq⟩
      refine ⟨J, hJ, ?_⟩
      rw [himg J, hEq, Finset.map_map, hId1, Finset.map_refl]
    · rintro ⟨J, hJ, rfl⟩
      refine ⟨J, hJ, ?_⟩
      rw [himg J, Finset.map_map, hId2, Finset.map_refl]

theorem OrderedHypergraph.ulift_mem_revFFamily {k n : ℕ} {I : Finset ℕ}
    {F : OrderedHypergraph.{v} k} (hF : F ∈ revFFamily.{v} k n I) :
    OrderedHypergraph.ulift.{u} F ∈ revFFamily.{max u v} k n I := by
  classical
  rcases mem_FFamily_iff.mp (mem_revFFamily_iff.mp hF) with
    ⟨x, xAux, hmono, hxI, hxAux, huniv, hedges⟩
  let φ : F.rev.V ≃o (OrderedHypergraph.ulift.{u} F).rev.V :=
    (OrderedHypergraph.uliftOrderIso.{u} F).symm.dual
  rw [mem_revFFamily_iff, mem_FFamily_iff]
  refine ⟨fun i ↦ φ (x i), fun J ↦ φ (xAux J), fun _ _ hij hj ↦ φ.strictMono (hmono hij hj),
    congrArg φ hxI, fun _ hJ ↦ ⟨φ.monotone (hxAux hJ).1, φ.monotone (hxAux hJ).2⟩, ?_, ?_⟩
  · ext w
    simp only [Finset.mem_univ, true_iff, Finset.mem_union, Finset.mem_image]
    have hw : φ.symm w ∈ (Finset.Iic n).image x ∪ (omegaSet k n I).image xAux := by
      rw [← huniv]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hw with h1 | h2
    · left
      rcases Finset.mem_image.mp h1 with ⟨i, hi, hEq⟩
      exact ⟨i, hi, by rw [hEq, φ.apply_symm_apply]⟩
    · right
      rcases Finset.mem_image.mp h2 with ⟨J, hJ, hEq⟩
      exact ⟨J, hJ, by rw [hEq, φ.apply_symm_apply]⟩
  · ext e
    rw [OrderedHypergraph.mem_rev_edges_iff, OrderedHypergraph.mem_ulift_edges_iff, Finset.map_map]
    have hEqEdge : e.map ((OrderedHypergraph.ulift.{u} F).revEquiv.toEmbedding.trans
        (OrderedHypergraph.uliftOrderIso.{u} F).toEmbedding) ∈ F.edges ↔
        e.map φ.symm.toEmbedding ∈ F.rev.edges := by
      rw [OrderedHypergraph.mem_rev_edges_iff, Finset.map_map]; rfl
    rw [hEqEdge, hedges]
    have himg : ∀ J : Finset ℕ,
        insert (φ (xAux J)) (J.image (fun i ↦ φ (x i))) =
          (insert (xAux J) (J.image x)).map φ.toEmbedding := by
      intro J; rw [Finset.map_insert, Finset.map_eq_image, Finset.image_image]; rfl
    have hId1 : φ.symm.toEmbedding.trans φ.toEmbedding = .refl _ := by
      ext w; exact φ.apply_symm_apply w
    have hId2 : φ.toEmbedding.trans φ.symm.toEmbedding = .refl _ := by
      ext w; exact φ.symm_apply_apply w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨J, hJ, hEq⟩
      refine ⟨J, hJ, ?_⟩
      rw [himg J, hEq, Finset.map_map, hId1, Finset.map_refl]
    · rintro ⟨J, hJ, rfl⟩
      refine ⟨J, hJ, ?_⟩
      rw [himg J, Finset.map_map, hId2, Finset.map_refl]

theorem exists_mem_FFamily_containsMonoOrdCopy_ulift {k n : ℕ} {I : Finset ℕ}
    {W κ : Type*} [LinearOrder W] {c : {e : Finset W // #e = k} → κ} {α : κ}
    (h : ∃ F ∈ FFamily.{0} k n I, ContainsMonoOrdCopy F c α) :
    ∃ F ∈ FFamily.{u} k n I, ContainsMonoOrdCopy F c α := by
  rcases h with ⟨F, hF, hcopy⟩
  exact ⟨OrderedHypergraph.ulift.{u} F, OrderedHypergraph.ulift_mem_FFamily.{u} hF,
    hcopy.of_ordEmbeds (OrderedHypergraph.ulift_ordEmbeds.{u} F)⟩

theorem exists_mem_revFFamily_containsMonoOrdCopy_ulift {k n : ℕ} {I : Finset ℕ}
    {W κ : Type*} [LinearOrder W] {c : {e : Finset W // #e = k} → κ} {α : κ}
    (h : ∃ F ∈ revFFamily.{0} k n I, ContainsMonoOrdCopy F c α) :
    ∃ F ∈ revFFamily.{u} k n I, ContainsMonoOrdCopy F c α := by
  rcases h with ⟨F, hF, hcopy⟩
  exact ⟨OrderedHypergraph.ulift.{u} F, OrderedHypergraph.ulift_mem_revFFamily.{u} hF,
    hcopy.of_ordEmbeds (OrderedHypergraph.ulift_ordEmbeds.{u} F)⟩

/-! ### 2. Shared Comb & Separated-Set Helper Lemmas -/

lemma IsSeparatedSet.sepSeq_le {n k : ℕ} {I : Finset ℕ} (hI : IsSeparatedSet n k I)
    {i : ℕ} (hi : i ≤ k) : sepSeq I n i ≤ n := by
  have hk3 := hI.three_le
  by_cases hi0 : i = 0
  · subst hi0; rw [sepSeq_zero]; exact Nat.zero_le n
  · by_cases hik : i = k
    · subst hik; rw [hI.sepSeq_last]
    · exact (Finset.mem_Icc.mp (hI.subset_Icc (hI.sepSeq_mem (by omega) (by omega)))).2

lemma IsSeparatedSet.two_le_sepSeq {n k : ℕ} {I : Finset ℕ} (hI : IsSeparatedSet n k I)
    {i : ℕ} (hi2 : 2 ≤ i) (hi : i ≤ k) : 2 ≤ sepSeq I n i := by
  have hk3 := hI.three_le; have hkn := hI.le
  by_cases hik : i = k
  · subst hik; rw [hI.sepSeq_last]; omega
  · rcases eq_or_lt_of_le hi2 with rfl | hlt
    · rw [hI.sepSeq_two]
    · have := hI.sepSeq_strictMono hlt (by omega)
      rw [hI.sepSeq_two] at this; omega

lemma IsSeparatedSet.nat_gap {n k : ℕ} {I : Finset ℕ} (hI : IsSeparatedSet n k I)
    {i : ℕ} (hi2 : 2 ≤ i) (hi : i ≤ k - 1) :
    n / (2 * k) ≤ sepSeq I n (i + 1) - sepSeq I n i := by
  have hk3 := hI.three_le
  have hR := hI.gap hi2 hi
  have hdiv : ((n / (2 * k) : ℕ) : ℝ) ≤ (n : ℝ) / (2 * k) := by
    have hmul : (n / (2 * k) : ℕ) * (2 * k) ≤ n := Nat.div_mul_le_self n (2 * k)
    have hpos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    rw [le_div_iff₀ hpos]
    exact_mod_cast hmul
  have hle : sepSeq I n i ≤ sepSeq I n (i + 1) := by
    by_cases hik : i = k - 1
    · subst hik
      rw [show k - 1 + 1 = k by omega, hI.sepSeq_last]
      exact hI.sepSeq_le (by omega)
    · exact (hI.sepSeq_strictMono (i := i) (j := i + 1) (by omega) (by omega)).le
  have hR' : ((n / (2 * k) : ℕ) : ℝ) ≤ ((sepSeq I n (i + 1) - sepSeq I n i : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle]; linarith
  exact_mod_cast hR'

lemma mem_powersetCard_Icc_two_of_injOn {n m : ℕ} {f : ℕ → ℕ} {J : Finset ℕ}
    (hf_lo : ∀ ⦃i : ℕ⦄, i ∈ J → 2 ≤ f i)
    (hf_hi : ∀ ⦃i : ℕ⦄, i ∈ J → f i ≤ n)
    (hf_inj : Set.InjOn f (J : Set ℕ))
    (hJcard : #J = m) :
    J.image f ∈ (Finset.Icc 2 n).powersetCard m := by
  rw [Finset.mem_powersetCard]
  refine ⟨fun u hu ↦ ?_, (Finset.card_image_of_injOn hf_inj).trans hJcard⟩
  rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
  exact Finset.mem_Icc.mpr ⟨hf_lo hi, hf_hi hi⟩

lemma card_insert_image_eq_of_le_one {N k n : ℕ} {x : ℕ → Fin (2 ^ N)}
    (hx : ∀ ⦃i j : ℕ⦄, i < j → j ≤ n → x i < x j)
    {J : Finset ℕ} (hJ : J ∈ (Finset.Icc 2 n).powersetCard (k - 1))
    {xJ : Fin (2 ^ N)} (hxJ1 : xJ ≤ x 1) (hk : 1 ≤ k) :
    #(insert xJ (J.image x)) = k := by
  have h := (notMem_image_and_card_insert_of_le_one hx hJ hxJ1).2; omega

lemma card_insert_zero_image_of_isSeparatedSet {N k n : ℕ} {I : Finset ℕ}
    (hI : IsSeparatedSet n k I) {x : ℕ → Fin (2 ^ N)}
    (hx : ∀ ⦃i j : ℕ⦄, i < j → j ≤ n → x i < x j) :
    #(insert (x 0) (I.image x)) = k := by
  have hk3 := hI.three_le; have hkn := hI.le
  have h := (notMem_image_and_card_insert_of_lt_one hx hI.mem_powersetCard
    (hx (by omega : 0 < 1) (by omega))).2
  omega

lemma card_triple_of_lt {α : Type*} [LinearOrder α] {a b c : α}
    (hab : a < b) (hbc : b < c) : #({a, b, c} : Finset α) = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨hab.ne, (hab.trans hbc).ne⟩

lemma two_le_card_of_pair_subset {α : Type*} [DecidableEq α] {a b : α} {S : Finset α}
    (hab : a ≠ b) (hsub : ({a, b} : Finset α) ⊆ S) : 2 ≤ #S :=
  (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsub)

private lemma mem_leftPart_and_rightPart_of_isBalancedSplit {N k n : ℕ} {I : Finset ℕ}
    (hk : 4 ≤ k) (hI : IsSeparatedSet n k I)
    {x : ℕ → Fin (2 ^ N)} (hx : ∀ ⦃i j : ℕ⦄, i < j → j ≤ n → x i < x j)
    (hB : IsBalancedSplit (insert (x 0) (I.image x))) :
    x 0 ∈ leftPart (insert (x 0) (I.image x)) ∧
    x 1 ∈ leftPart (insert (x 0) (I.image x)) ∧
    x (sepSeq I n (k - 2)) ∈ rightPart (insert (x 0) (I.image x)) ∧
    x (sepSeq I n (k - 1)) ∈ rightPart (insert (x 0) (I.image x)) := by
  set XI := insert (x 0) (I.image x)
  have hkn := hI.le
  have hXI_card : #XI = k := card_insert_zero_image_of_isSeparatedSet hI hx
  have hne : XI.Nonempty := ⟨x 0, Finset.mem_insert_self _ _⟩
  obtain ⟨_, _, _, hL2, hR2⟩ := isBalancedSplit_iff.mp hB
  have h0_mem : x 0 ∈ XI := Finset.mem_insert_self _ _
  have h1_mem : x 1 ∈ XI := Finset.mem_insert_of_mem (Finset.mem_image_of_mem x hI.one_mem)
  have ha2_mem : x (sepSeq I n (k - 2)) ∈ XI :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (hI.sepSeq_mem (by omega) (by omega)))
  have ha1_mem : x (sepSeq I n (k - 1)) ∈ XI :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (hI.sepSeq_mem (by omega) le_rfl))
  have ha2_ge2 : 2 ≤ sepSeq I n (k - 2) := hI.two_le_sepSeq (by omega) (by omega)
  have ha1_ge2 : 2 ≤ sepSeq I n (k - 1) := hI.two_le_sepSeq (by omega) (by omega)
  have ha2_le_n : sepSeq I n (k - 2) ≤ n := hI.sepSeq_le (by omega)
  have ha1_le_n : sepSeq I n (k - 1) ≤ n := hI.sepSeq_le (by omega)
  have hmin : XI.min' hne = x 0 := by
    refine le_antisymm (Finset.min'_le _ _ h0_mem) (Finset.le_min' _ _ _ fun z hz ↦ ?_)
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact le_rfl
    · rcases Finset.mem_image.mp hz' with ⟨j, hj, rfl⟩
      obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp (hI.subset_Icc hj)
      exact (hx (by omega) hjn).le
  have hmax : XI.max' hne = x (sepSeq I n (k - 1)) := by
    refine le_antisymm (Finset.max'_le _ _ _ fun z hz ↦ ?_) (Finset.le_max' _ _ ha1_mem)
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact (hx (by omega) ha1_le_n).le
    · rcases Finset.mem_image.mp hz' with ⟨j, hj, rfl⟩
      have hj_le : j ≤ sepSeq I n (k - 1) := by
        rw [hI.sepSeq_max']; exact Finset.le_max' I j hj
      exact le_of_strictMono_le hx hj_le ha1_le_n
  obtain ⟨hminL, hmaxR⟩ := min'_mem_leftPart_and_max'_mem_rightPart (by omega : 2 ≤ #XI) hne
  rw [hmin] at hminL; rw [hmax] at hmaxR
  have h1L : x 1 ∈ leftPart XI := by
    by_contra h1nL
    have hLsub : leftPart XI ⊆ {x 0} := by
      intro z hz
      rw [Finset.mem_singleton]
      by_contra hne0
      have hzXI := leftPart_subset XI hz
      have hx1_le_z : x 1 ≤ z := by
        rcases Finset.mem_insert.mp hzXI with rfl | hz'
        · exact absurd rfl hne0
        · rcases Finset.mem_image.mp hz' with ⟨j, hj, rfl⟩
          obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp (hI.subset_Icc hj)
          exact le_of_strictMono_le hx hj1 hjn
      exact h1nL (mem_leftPart_of_le hminL hz h1_mem (hx (by omega) (by omega)).le hx1_le_z)
    have hle1 : #(leftPart XI) ≤ 1 := (Finset.card_le_card hLsub).trans (by simp)
    omega
  have ha2R : x (sepSeq I n (k - 2)) ∈ rightPart XI := by
    by_contra ha2nR
    have hRsub : rightPart XI ⊆ {x (sepSeq I n (k - 1))} := by
      intro z hz
      rw [Finset.mem_singleton]
      by_contra hneMax
      have hzXI := rightPart_subset XI hz
      have hz_le_a2 : z ≤ x (sepSeq I n (k - 2)) := by
        rcases Finset.mem_insert.mp hzXI with rfl | hz'
        · exact (hx (by omega) ha2_le_n).le
        · rcases Finset.mem_image.mp hz' with ⟨j, hj, rfl⟩
          have hj_lt : j < sepSeq I n (k - 1) := by
            have hj_le : j ≤ sepSeq I n (k - 1) := by
              rw [hI.sepSeq_max']; exact Finset.le_max' I j hj
            rcases eq_or_lt_of_le hj_le with rfl | hlt
            · exact absurd rfl hneMax
            · exact hlt
          have hjR : j ∈ Set.range (I.orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]; exact hj
          rcases hjR with ⟨idx, rfl⟩
          have hcardI : #I = k - 1 := hI.card_eq
          have hidx_lt : idx.1 < k - 2 := by
            by_contra! hge
            have hidx_val : idx.1 = k - 2 := by have := idx.2; omega
            have hEq : I.orderEmbOfFin rfl idx = sepSeq I n (k - 1) := by
              rw [sepSeq_of_le_card n (by omega) (by omega)]
              congr 1; apply Fin.ext; dsimp; omega
            omega
          have hle_j : I.orderEmbOfFin rfl idx ≤ sepSeq I n (k - 2) := by
            rw [sepSeq_of_le_card n (by omega) (by omega)]
            exact (I.orderEmbOfFin rfl).monotone (Fin.le_def.mpr (by dsimp; omega))
          exact le_of_strictMono_le hx hle_j ha2_le_n
      exact ha2nR (mem_rightPart_of_le hz hmaxR ha2_mem hz_le_a2
        (hx (hI.sepSeq_strictMono (by omega) le_rfl) ha1_le_n).le)
    have hle1 : #(rightPart XI) ≤ 1 := (Finset.card_le_card hRsub).trans (by simp)
    omega
  exact ⟨hminL, h1L, ha2R, hmaxR⟩

/-! ### 3. Case I.1: `X^I` Forms a Balanced Split (Color 0) -/

/-- When the special edge $X^I = \{x_0\} \cup \{x_i : i \in I\}$ forms a balanced split and all
$\Omega_I$-edges have color $0$ under `chi4 hk c`, the interval leaf set
$Y := \{x_0, x_{a_{k-2}}, x_{a_{k-2}+1}, \ldots, x_{a_{k-1}}\}$ forms a right comb. -/
theorem claim_caseI1_rightComb {N k n : ℕ} {I : Finset ℕ}
    (hk : 4 ≤ k) (hI : IsSeparatedSet n k I) (hnk : 2 * k * k ≤ n)
    {c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4}
    {x : ℕ → Fin (2 ^ N)} (hx : ∀ ⦃i j : ℕ⦄, i < j → j ≤ n → x i < x j)
    {xAux : Finset ℕ → Fin (2 ^ N)}
    (hxAux : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 n).powersetCard (k - 1) →
      x 0 ≤ xAux J ∧ xAux J ≤ x 1)
    (hcol : ∀ ⦃J : Finset ℕ⦄, J ∈ omegaSet k n I →
      ∀ (he : #(insert (xAux J) (J.image x)) = k),
        chi4 hk c ⟨insert (xAux J) (J.image x), he⟩ = 0)
    (hB : IsBalancedSplit (insert (x 0) (I.image x))) :
    IsRightComb (insert (x 0)
      ((Finset.Icc (sepSeq I n (k - 2)) (sepSeq I n (k - 1))).image x)) := by
  set a₂ := sepSeq I n (k - 2)
  set a₁ := sepSeq I n (k - 1)
  have ha₂_ge2 : 2 ≤ a₂ := hI.two_le_sepSeq (by omega) (by omega)
  have ha₁_le_n : a₁ ≤ n := hI.sepSeq_le (by omega)
  have hgap : k ≤ a₁ - a₂ := by
    have h1 := hI.nat_gap (by omega : 2 ≤ k - 2) (by omega : k - 2 ≤ k - 1)
    have hdiv : k ≤ n / (2 * k) := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    have hEq : k - 2 + 1 = k - 1 := by omega
    rw [hEq] at h1; omega
  set ℓ := a₁ - a₂ + 2
  have hkℓ : k ≤ ℓ := by omega
  let fIdx : ℕ → ℕ := fun i ↦ if i ≤ 1 then i else a₂ + (i - 2)
  let y : ℕ → Fin (2 ^ N) := fun i ↦ x (fIdx i)
  have hy_mono : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j := by
    intro i j hij hj; dsimp only [y, fIdx]; split_ifs <;> exact hx (by omega) (by omega)
  obtain ⟨h0L, h1L, ha₂R, ha₁R⟩ := mem_leftPart_and_rightPart_of_isBalancedSplit hk hI hx hB
  have h12ℓ : IsRightComb ({y 1, y 2, y ℓ} : Finset (Fin (2 ^ N))) := by
    have hy1 : y 1 = x 1 := rfl
    have hy2 : y 2 = x a₂ := by simp [y, fIdx]
    have hyℓ : y ℓ = x a₁ := by
      have hℓ1 : ¬ ℓ ≤ 1 := by omega
      simp [y, fIdx, hℓ1]; congr 1; omega
    rw [hy1, hy2, hyℓ]
    have h1a₂ : x 1 < x a₂ := hx (by omega) (by omega)
    have ha₂a₁ : x a₂ < x a₁ := hx (by omega) ha₁_le_n
    rw [(isLeftComb_and_isRightComb_triple_iff h1a₂ ha₂a₁).2]
    have hgca1 := (eq_gca_iff_isLeftDesc_and_isRightDesc (h1a₂.trans ha₂a₁)).mpr
      ⟨(mem_leftPart_iff.mp h1L).2, (mem_rightPart_iff.mp ha₁R).2⟩
    have hgca2 := (eq_gca_iff_isLeftDesc_and_isRightDesc h1a₂).mpr
      ⟨(mem_leftPart_iff.mp h1L).2, (mem_rightPart_iff.mp ha₂R).2⟩
    rcases delta_trichotomy_of_lt h1a₂ ha₂a₁ with ⟨hlt, hEq, _⟩ | ⟨hlt, _, _⟩
    · exfalso
      have hdeq : delta (x 1) (x a₂) = delta (x 1) (x a₁) := by
        rw [delta_def, delta_def, ← hgca1, ← hgca2]
      have hdeq2 : delta (x 1) (x a₁) = delta (x a₂) (x a₁) := by
        rw [delta_def, delta_def, hEq]
      omega
    · exact hlt
  have hnoSplit : ∀ J ∈ (Finset.Icc 2 ℓ).powersetCard (k - 1),
      ∃ yJ : Fin (2 ^ N), y 0 ≤ yJ ∧ yJ ≤ y 1 ∧ ¬ IsSplit 1 (k - 1) (insert yJ (J.image y)) := by
    intro J hJ
    obtain ⟨hJsub, hJcard⟩ := Finset.mem_powersetCard.mp hJ
    have hfJ : J.image fIdx ∈ (Finset.Icc 2 n).powersetCard (k - 1) := by
      refine mem_powersetCard_Icc_two_of_injOn ?_ ?_ ?_ hJcard
      · intro i hi; have := (Finset.mem_Icc.mp (hJsub hi)).1
        have hi1 : ¬ i ≤ 1 := by omega
        simp only [fIdx, hi1, ↓reduceIte]; omega
      · intro i hi; have := Finset.mem_Icc.mp (hJsub hi)
        have hi1 : ¬ i ≤ 1 := by omega
        simp only [fIdx, hi1, ↓reduceIte]; omega
      · intro i hi j hj hEq
        have hi' := Finset.mem_Icc.mp (hJsub hi)
        have hj' := Finset.mem_Icc.mp (hJsub hj)
        have hi1 : ¬ i ≤ 1 := by omega
        have hj1 : ¬ j ≤ 1 := by omega
        simp only [fIdx, hi1, hj1, ↓reduceIte] at hEq; omega
    obtain ⟨h0J, hJ1⟩ := hxAux hfJ
    refine ⟨xAux (J.image fIdx), h0J, hJ1, ?_⟩
    have himg : J.image y = (J.image fIdx).image x := by rw [Finset.image_image]; rfl
    rw [himg]
    have hcard := card_insert_image_eq_of_le_one hx hfJ hJ1 (by omega)
    exact not_isSplit_one_sub_one_of_chi4_mem_zero_one
      (Or.inl (hcol (mem_omegaSet_iff.mpr (Or.inr hfJ)) hcard))
  have hRC := fact_bigFact hk hkℓ hy_mono h12ℓ hnoSplit
  have hsetEq : ((Finset.Iic ℓ).image y).erase (y 1) =
      insert (x 0) ((Finset.Icc a₂ a₁).image x) := by
    rw [erase_one_image_Iic (by omega) hy_mono]
    ext v; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro (rfl | ⟨i, ⟨hi2, hiℓ⟩, rfl⟩)
      · exact Or.inl rfl
      · have hi1 : ¬ i ≤ 1 := by omega
        exact Or.inr ⟨a₂ + (i - 2), ⟨by omega, by omega⟩, by simp [y, fIdx, hi1]⟩
    · rintro (rfl | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨j - a₂ + 2, ⟨by omega, by omega⟩, ?_⟩
        have hnot1 : ¬ j - a₂ + 2 ≤ 1 := by omega
        simp only [y, fIdx, hnot1, ↓reduceIte]; congr 1; omega
  rwa [← hsetEq]

/-- Under the hypotheses of `claim_caseI1_rightComb` with `t + 1 ≤ n / (2 * k)` and an
$(t, k - 1)$-separated set `I'`, the projection coloring $c$ contains a monochromatic ordered copy
of some $(F', <) \in \mathcal{F}_{I'}^{(k-1)}(t)$ in color $0$. -/
theorem claim_caseI1_proj {N k n t : ℕ} {I I' : Finset ℕ}
    (hk : 4 ≤ k) (hI : IsSeparatedSet n k I) (hI' : IsSeparatedSet t (k - 1) I')
    (ht_gap : t + 1 ≤ n / (2 * k)) (hnk : 2 * k * k ≤ n)
    {c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4}
    {x : ℕ → Fin (2 ^ N)} (hx : ∀ ⦃i j : ℕ⦄, i < j → j ≤ n → x i < x j)
    {xAux : Finset ℕ → Fin (2 ^ N)}
    (hxAux : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 n).powersetCard (k - 1) →
      x 0 ≤ xAux J ∧ xAux J ≤ x 1)
    (hcol : ∀ ⦃J : Finset ℕ⦄, J ∈ omegaSet k n I →
      ∀ (he : #(insert (xAux J) (J.image x)) = k),
        chi4 hk c ⟨insert (xAux J) (J.image x), he⟩ = 0)
    (hB : IsBalancedSplit (insert (x 0) (I.image x))) :
    ∃ F' ∈ FFamily.{u} (k - 1) t I', ContainsMonoOrdCopy F' c 0 := by
  apply exists_mem_FFamily_containsMonoOrdCopy_ulift
  set a₂ := sepSeq I n (k - 2)
  set a₁ := sepSeq I n (k - 1)
  have ha₂_ge2 : 2 ≤ a₂ := hI.two_le_sepSeq (by omega) (by omega)
  have ha₁_le_n : a₁ ≤ n := hI.sepSeq_le (by omega)
  have hgap : t + 1 ≤ a₁ - a₂ := by
    have h1 := hI.nat_gap (by omega : 2 ≤ k - 2) (by omega : k - 2 ≤ k - 1)
    have hEq : k - 2 + 1 = k - 1 := by omega
    rw [hEq] at h1; omega
  have hRC_all := claim_caseI1_rightComb hk hI hnk hx hxAux hcol hB
  set ℓ := t + 1
  have hkℓ : k ≤ ℓ := by have := hI'.le; omega
  let fIdx : ℕ → ℕ := fun i ↦ if i = 0 then 0 else if i ≤ t then a₂ + (i - 1) else a₁
  let y : ℕ → Fin (2 ^ N) := fun i ↦ x (fIdx i)
  have hy_mono : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j := by
    intro i j hij hj; dsimp only [y, fIdx]; split_ifs <;> exact hx (by omega) (by omega)
  have hY_sub : (Finset.Iic ℓ).image y ⊆ insert (x 0) ((Finset.Icc a₂ a₁).image x) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    rw [Finset.mem_Iic] at hi
    by_cases hi0 : i = 0
    · subst hi0; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨fIdx i, Finset.mem_Icc.mpr ?_, rfl⟩)
      dsimp only [fIdx]; split_ifs <;> omega
  have hY_card : #((Finset.Iic ℓ).image y) = ℓ + 1 := card_image_Iic_of_strictMono_le ℓ hy_mono
  have hY_RC : IsRightComb ((Finset.Iic ℓ).image y) := hRC_all.subset hY_sub (by omega)
  set Iproj : Finset ℕ := insert ℓ I'
  have hℓ_notI' : ℓ ∉ I' := fun hmem ↦ by
    have := (Finset.mem_Icc.mp (hI'.subset_Icc hmem)).2; omega
  have hIproj_pow : Iproj ∈ (Finset.Icc 1 ℓ).powersetCard (k - 1) := by
    rw [Finset.mem_powersetCard, Finset.card_insert_of_notMem hℓ_notI', hI'.card_eq]
    refine ⟨fun u hu ↦ ?_, by omega⟩
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    · exact Finset.Icc_subset_Icc_right (by omega) (hI'.subset_Icc hu')
  have h1Iproj : 1 ∈ Iproj := Finset.mem_insert_of_mem hI'.one_mem
  have hIproj_ne : Iproj.Nonempty := ⟨1, h1Iproj⟩
  have hIproj_max : Iproj.max' hIproj_ne = ℓ := by
    refine le_antisymm (Finset.max'_le _ _ _ fun u hu ↦ ?_)
      (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact le_rfl
    · have := (Finset.mem_Icc.mp (hI'.subset_Icc hu')).2; omega
  have hIproj_erase : Iproj.erase (Iproj.max' hIproj_ne) = I' := by
    rw [hIproj_max, Finset.erase_insert hℓ_notI']
  have hf_map : ∀ ⦃J : Finset ℕ⦄, J ∈ omegaSet k ℓ Iproj →
      J.image fIdx ∈ (Finset.Icc 2 n).powersetCard (k - 1) := by
    intro J hJ
    have hJsub := subset_Icc_one_of_mem_omegaSet (Finset.mem_powersetCard.mp hIproj_pow).1 hJ
    have hJcard := card_of_mem_omegaSet (Finset.mem_powersetCard.mp hIproj_pow).2 hJ
    refine mem_powersetCard_Icc_two_of_injOn ?_ ?_ ?_ hJcard
    · intro i hi; have hi' := Finset.mem_Icc.mp (hJsub hi)
      dsimp only [fIdx]; split_ifs <;> omega
    · intro i hi; have hi' := Finset.mem_Icc.mp (hJsub hi)
      dsimp only [fIdx]; split_ifs <;> omega
    · intro i hi j hj hEq
      have hi' := Finset.mem_Icc.mp (hJsub hi)
      have hj' := Finset.mem_Icc.mp (hJsub hj)
      dsimp only [fIdx] at hEq; split_ifs at hEq <;> omega
  let yAux : Finset ℕ → Fin (2 ^ N) := fun J ↦ xAux (J.image fIdx)
  have hy0_eq : y 0 = x 0 := rfl
  have hy1_eq : y 1 = x a₂ := by
    have ht1 : 1 ≤ t := by have := hI'.le; omega
    simp [y, fIdx, ht1]
  have hyAux_bounds : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 ℓ).powersetCard (k - 1) →
      y 0 ≤ yAux J ∧ yAux J ≤ y 1 := by
    intro J hJ
    obtain ⟨h0J, hJ1⟩ := hxAux (hf_map (mem_omegaSet_iff.mpr (Or.inr hJ)))
    exact ⟨h0J, hJ1.trans (by rw [hy1_eq]; exact (hx (by omega) (by omega)).le)⟩
  obtain ⟨h0L, h1L, ha₂R, _⟩ := mem_leftPart_and_rightPart_of_isBalancedSplit hk hI hx hB
  have hyI_cond : y 0 ≤ yAux Iproj ∧ yAux Iproj < y 1 ∧
      gca (yAux Iproj) (y 1) = gca (y 0) (y 1) := by
    obtain ⟨h0I, hI1⟩ := hxAux (hf_map (self_mem_omegaSet k ℓ Iproj))
    have hlt_y1 : yAux Iproj < y 1 :=
      lt_of_le_of_lt hI1 (by rw [hy1_eq]; exact hx (by omega) (by omega))
    have hAuxL : IsLeftDesc (setGca (insert (x 0) (I.image x))) (leafVertex N (yAux Iproj)) :=
      isLeftDesc_of_le (mem_leftPart_iff.mp h0L).2 (mem_leftPart_iff.mp h1L).2 h0I hI1
    have hgca1 := (eq_gca_iff_isLeftDesc_and_isRightDesc hlt_y1).mpr
      ⟨hAuxL, by rw [hy1_eq]; exact (mem_rightPart_iff.mp ha₂R).2⟩
    have hgca0 := (eq_gca_iff_isLeftDesc_and_isRightDesc
      (by rw [hy0_eq, hy1_eq]; exact hx (by omega) (by omega) : y 0 < y 1)).mpr
      ⟨(mem_leftPart_iff.mp h0L).2, by rw [hy1_eq]; exact (mem_rightPart_iff.mp ha₂R).2⟩
    exact ⟨h0I, hlt_y1, hgca1.symm.trans hgca0⟩
  have hcol_proj : ∀ ⦃J : Finset ℕ⦄, J ∈ omegaSet k ℓ Iproj →
      ∀ (he : #(insert (yAux J) (J.image y)) = k),
        chi4 hk c ⟨insert (yAux J) (J.image y), he⟩ = 0 := by
    intro J hJ he
    have himg : J.image y = (J.image fIdx).image x := by rw [Finset.image_image]; rfl
    have he' : #(insert (xAux (J.image fIdx)) ((J.image fIdx).image x)) = k := by rwa [← himg]
    have h1 := hcol (mem_omegaSet_iff.mpr (Or.inr (hf_map hJ))) he'
    convert h1 using 2; exact Subtype.ext (by simp [yAux, himg])
  have hres := prop_rightProjection hk hkℓ hIproj_pow h1Iproj c hy_mono hY_RC
    hyAux_bounds hyI_cond hcol_proj hIproj_ne
  rwa [hIproj_erase, show ℓ - 1 = t by omega] at hres

/-! ### 4. Case I.2 & Case II.3: `X^I` Forms a Right Comb (Color 0 or 1; Remark 2.14) -/

/-- Whenever the special edge $X^I = \{x_0\} \cup \{x_i : i \in I\}$ forms a right comb and all
$\Omega_I$-edges have color $\alpha \in \{0, 1\}$ under `chi4 hk c`, the prefix leaf set
$Y := \{x_0, x_1, x_2, \ldots, x_{a_{k-1}}\}$ forms a right comb. -/
theorem claim_caseI2_rightComb {N k n : ℕ} {I : Finset ℕ}
    (hk : 4 ≤ k) (hI : IsSeparatedSet n k I) (hnk : 2 * k * k ≤ n)
    {c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4} {α : ZMod 4} (hα : α = 0 ∨ α = 1)
    {x : ℕ → Fin (2 ^ N)} (hx : ∀ ⦃i j : ℕ⦄, i < j → j ≤ n → x i < x j)
    {xAux : Finset ℕ → Fin (2 ^ N)}
    (hxAux : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 n).powersetCard (k - 1) →
      x 0 ≤ xAux J ∧ xAux J ≤ x 1)
    (hcol : ∀ ⦃J : Finset ℕ⦄, J ∈ omegaSet k n I →
      ∀ (he : #(insert (xAux J) (J.image x)) = k),
        chi4 hk c ⟨insert (xAux J) (J.image x), he⟩ = α)
    (hR : IsRightComb (insert (x 0) (I.image x))) :
    IsRightComb ((Finset.Iic (sepSeq I n (k - 1))).image x) := by
  set a₁ := sepSeq I n (k - 1)
  have ha₁_le_n : a₁ ≤ n := hI.sepSeq_le (by omega)
  have hka₁ : k ≤ a₁ := by
    have h1 := hI.nat_gap (by omega : 2 ≤ k - 2) (by omega : k - 2 ≤ k - 1)
    have hdiv : k ≤ n / (2 * k) := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    have hEq : k - 2 + 1 = k - 1 := by omega
    rw [hEq] at h1; omega
  have hx_a₁ : ∀ ⦃i j : ℕ⦄, i < j → j ≤ a₁ → x i < x j :=
    fun _ _ hij hj ↦ hx hij (hj.trans ha₁_le_n)
  have h012a₁_sub : ({x 0, x 1, x 2, x a₁} : Finset (Fin (2 ^ N))) ⊆
      insert (x 0) (I.image x) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem x hI.one_mem)
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem x hI.two_mem)
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (hI.sepSeq_mem (by omega) le_rfl))
  have h12a₁_sub : ({x 1, x 2, x a₁} : Finset (Fin (2 ^ N))) ⊆ insert (x 0) (I.image x) := by
    intro v hv; apply h012a₁_sub
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto
  have h12a₁_card : #({x 1, x 2, x a₁} : Finset (Fin (2 ^ N))) = 3 :=
    card_triple_of_lt (hx (by omega) (by omega)) (hx (by omega) ha₁_le_n)
  have h12a₁_RC : IsRightComb ({x 1, x 2, x a₁} : Finset (Fin (2 ^ N))) :=
    hR.subset h12a₁_sub (by omega)
  have h012_sub : ({x 0, x 1, x 2} : Finset (Fin (2 ^ N))) ⊆ insert (x 0) (I.image x) := by
    intro v hv; apply h012a₁_sub
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto
  have h012_card : #({x 0, x 1, x 2} : Finset (Fin (2 ^ N))) = 3 :=
    card_triple_of_lt (hx (by omega) (by omega)) (hx (by omega) (by omega))
  have h012_RC : IsRightComb ({x 0, x 1, x 2} : Finset (Fin (2 ^ N))) :=
    hR.subset h012_sub (by omega)
  have hnoSplit : ∀ J ∈ (Finset.Icc 2 a₁).powersetCard (k - 1),
      ∃ yJ : Fin (2 ^ N), x 0 ≤ yJ ∧ yJ ≤ x 1 ∧ ¬ IsSplit 1 (k - 1) (insert yJ (J.image x)) := by
    intro J hJ
    have hJn : J ∈ (Finset.Icc 2 n).powersetCard (k - 1) := by
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hJ
      exact Finset.mem_powersetCard.mpr ⟨hsub.trans (Finset.Icc_subset_Icc_right ha₁_le_n), hcard⟩
    obtain ⟨h0J, hJ1⟩ := hxAux hJn
    have hcard := card_insert_image_eq_of_le_one hx hJn hJ1 (by omega)
    have hcolJ := hcol (mem_omegaSet_iff.mpr (Or.inr hJn)) hcard
    have h01 : chi4 hk c ⟨insert (xAux J) (J.image x), hcard⟩ = 0 ∨
        chi4 hk c ⟨insert (xAux J) (J.image x), hcard⟩ = 1 := by
      rw [hcolJ]; exact hα
    exact ⟨xAux J, h0J, hJ1, not_isSplit_one_sub_one_of_chi4_mem_zero_one h01⟩
  have hRC_no1 := fact_bigFact hk hka₁ hx_a₁ h12a₁_RC hnoSplit
  have h01_lt_12 : delta (x 0) (x 1) < delta (x 1) (x 2) :=
    (isLeftComb_and_isRightComb_triple_iff (hx (by omega) (by omega))
      (hx (by omega) (by omega))).2.mp h012_RC
  have h12_lt_23 : delta (x 1) (x 2) < delta (x 2) (x 3) := by
    have h12_lt_2a₁ : delta (x 1) (x 2) < delta (x 2) (x a₁) :=
      (isLeftComb_and_isRightComb_triple_iff (hx (by omega) (by omega))
        (hx (by omega) ha₁_le_n)).2.mp h12a₁_RC
    have h2a₁_le_23 : delta (x 2) (x a₁) ≤ delta (x 2) (x 3) :=
      delta_le_delta_of_interval le_rfl (hx (by omega) (by omega)).le
        (le_of_strictMono_le hx (by omega) ha₁_le_n)
    omega
  rw [image_Iic_eq_univ_image_natSeqOrderEmb a₁ hx_a₁,
    isRightComb_image_iff_of_strictMono (natSeqOrderEmb a₁ hx_a₁).strictMono]
  refine ⟨by omega, fun i hi ↦ ?_⟩
  simp only [natSeqOrderEmb_apply]
  rcases i with _ | _ | i
  · exact h01_lt_12
  · exact h12_lt_23
  · have hsub : ({x (i + 2), x (i + 3), x (i + 4)} : Finset (Fin (2 ^ N))) ⊆
        ((Finset.Iic a₁).image x).erase (x 1) := by
      rw [erase_one_image_Iic (by omega) hx_a₁]
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;>
        exact Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem x (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    have hcard : #({x (i + 2), x (i + 3), x (i + 4)} : Finset (Fin (2 ^ N))) = 3 :=
      card_triple_of_lt (hx (by omega) (by omega)) (hx (by omega) (by omega))
    have htri := hRC_no1.subset hsub (by omega)
    exact (isLeftComb_and_isRightComb_triple_iff (hx (by omega) (by omega))
      (hx (by omega) (by omega))).2.mp htri

/-- When the special edge $X^I$ forms a right comb and all $\Omega_I$-edges have color
$\alpha \in \{0, 1\}$ under `chi4 hk c`, $c^{-1}(\alpha)$ contains a monochromatic ordered copy of
some $(F'', <) \in \mathcal{F}_{I \setminus \{\max I\}}^{(k-1)}(\max I - 1)$. -/
theorem claim_caseI2_proj {N k n : ℕ} {I : Finset ℕ}
    (hk : 4 ≤ k) (hI : IsSeparatedSet n k I) (hnk : 2 * k * k ≤ n)
    {c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4} {α : ZMod 4} (hα : α = 0 ∨ α = 1)
    {x : ℕ → Fin (2 ^ N)} (hx : ∀ ⦃i j : ℕ⦄, i < j → j ≤ n → x i < x j)
    {xAux : Finset ℕ → Fin (2 ^ N)} (hxI : xAux I = x 0)
    (hxAux : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 n).powersetCard (k - 1) →
      x 0 ≤ xAux J ∧ xAux J ≤ x 1)
    (hcol : ∀ ⦃J : Finset ℕ⦄, J ∈ omegaSet k n I →
      ∀ (he : #(insert (xAux J) (J.image x)) = k),
        chi4 hk c ⟨insert (xAux J) (J.image x), he⟩ = α)
    (hR : IsRightComb (insert (x 0) (I.image x))) :
    ∃ F'' ∈ FFamily.{u} (k - 1) (I.max' hI.nonempty - 1) (I.erase (I.max' hI.nonempty)),
      ContainsMonoOrdCopy F'' c α := by
  apply exists_mem_FFamily_containsMonoOrdCopy_ulift
  set a₁ := I.max' hI.nonempty
  have ha₁_eq : sepSeq I n (k - 1) = a₁ := hI.sepSeq_max'
  have ha₁_le_n : a₁ ≤ n := ha₁_eq ▸ hI.sepSeq_le (by omega)
  have hka₁ : k ≤ a₁ := by
    have h1 := hI.nat_gap (by omega : 2 ≤ k - 2) (by omega : k - 2 ≤ k - 1)
    have hdiv : k ≤ n / (2 * k) := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    have hEq : k - 2 + 1 = k - 1 := by omega
    rw [hEq, ha₁_eq] at h1; omega
  have hY_RC : IsRightComb ((Finset.Iic a₁).image x) :=
    ha₁_eq ▸ claim_caseI2_rightComb hk hI hnk hα hx hxAux hcol hR
  have hx_a₁ : ∀ ⦃i j : ℕ⦄, i < j → j ≤ a₁ → x i < x j :=
    fun _ _ hij hj ↦ hx hij (hj.trans ha₁_le_n)
  have hI_pow : I ∈ (Finset.Icc 1 a₁).powersetCard (k - 1) := by
    rw [Finset.mem_powersetCard]
    refine ⟨fun u hu ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hI.subset_Icc hu)).1,
      Finset.le_max' I u hu⟩, hI.card_eq⟩
  have hxAux_a₁ : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 a₁).powersetCard (k - 1) →
      x 0 ≤ xAux J ∧ xAux J ≤ x 1 := fun J hJ ↦ by
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hJ
    exact hxAux (Finset.mem_powersetCard.mpr
      ⟨hsub.trans (Finset.Icc_subset_Icc_right ha₁_le_n), hcard⟩)
  have hxI_cond : x 0 ≤ xAux I ∧ xAux I < x 1 ∧ gca (xAux I) (x 1) = gca (x 0) (x 1) := by
    rw [hxI]; exact ⟨le_rfl, hx (by omega) (by omega), rfl⟩
  have hcol_a₁ : ∀ ⦃J : Finset ℕ⦄, J ∈ omegaSet k a₁ I →
      ∀ (he : #(insert (xAux J) (J.image x)) = k),
        chi4 hk c ⟨insert (xAux J) (J.image x), he⟩ = α := by
    intro J hJ he
    rcases mem_omegaSet_iff.mp hJ with hEq | hJ2
    · have h1 := hcol (self_mem_omegaSet k n I) (hEq ▸ he)
      exact (congrArg (chi4 hk c) (Subtype.ext (by dsimp; rw [hEq]))).trans h1
    · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hJ2
      exact hcol (mem_omegaSet_iff.mpr (Or.inr (Finset.mem_powersetCard.mpr
        ⟨hsub.trans (Finset.Icc_subset_Icc_right ha₁_le_n), hcard⟩))) he
  exact prop_rightProjection hk hka₁ hI_pow hI.one_mem c hx_a₁ hY_RC
    hxAux_a₁ hxI_cond hcol_a₁ hI.nonempty

/-- Combining `claim_caseI2_proj` with `exists_mem_FFamily_ordEmbeds_of_isSeparatedSet_erase_max`:
when $X^I$ forms a right comb and all $\Omega_I$-edges have color $\alpha \in \{0, 1\}$,
$c^{-1}(\alpha)$ contains a monochromatic ordered copy of some member of
$\mathcal{F}_{I'}^{(k-1)}(t)$. -/
theorem claim_caseI2_proj_separated {N k n t : ℕ} {I I' : Finset ℕ}
    (hk : 4 ≤ k) (hI : IsSeparatedSet n k I) (hI' : IsSeparatedSet t (k - 1) I')
    (ht_gap : (t : ℝ) + 1 ≤ (n : ℝ) / (2 * k)) (hnk : 2 * k * k ≤ n)
    {c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4} {α : ZMod 4} (hα : α = 0 ∨ α = 1)
    {x : ℕ → Fin (2 ^ N)} (hx : ∀ ⦃i j : ℕ⦄, i < j → j ≤ n → x i < x j)
    {xAux : Finset ℕ → Fin (2 ^ N)} (hxI : xAux I = x 0)
    (hxAux : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 n).powersetCard (k - 1) →
      x 0 ≤ xAux J ∧ xAux J ≤ x 1)
    (hcol : ∀ ⦃J : Finset ℕ⦄, J ∈ omegaSet k n I →
      ∀ (he : #(insert (xAux J) (J.image x)) = k),
        chi4 hk c ⟨insert (xAux J) (J.image x), he⟩ = α)
    (hR : IsRightComb (insert (x 0) (I.image x))) :
    ∃ F' ∈ FFamily.{u} (k - 1) t I', ContainsMonoOrdCopy F' c α := by
  obtain ⟨F'', hF'', hcopy''⟩ := claim_caseI2_proj.{u} hk hI hnk hα hx hxI hxAux hcol hR
  obtain ⟨F', hF', hemb⟩ :=
    exists_mem_FFamily_ordEmbeds_of_isSeparatedSet_erase_max.{u} hk hI hI' ht_gap hF''
  exact ⟨F', hF', hcopy''.of_ordEmbeds hemb⟩

/-! ### 5. Left-Comb Special Edge in Color 0 -/

/-- When the special edge $X^I$ forms a left comb and all $\Omega_I$-edges have color $0$ under
`chi4 hk c`, there exists an integer $m$ with $k - 1 \le m \le a_3$ such that
(i) if $m < a_3 - t$, $\{x_0, x_m, \ldots, x_{a_3}\}$ forms a right comb, and
(ii) if $m \ge a_3 - t$, $\{x_0, x_1, x_2, x_{k-1}, \ldots, x_{m-1}, x_{a_3}\}$ is a left comb. -/
theorem claim_caseI3_comb {N k n t : ℕ} {I : Finset ℕ}
    (hk : 4 ≤ k) (hI : IsSeparatedSet n k I) (htk : k ≤ t) (ht_gap : 4 * t ≤ n / (2 * k))
    {c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4}
    {x : ℕ → Fin (2 ^ N)} (hx : ∀ ⦃i j : ℕ⦄, i < j → j ≤ n → x i < x j)
    {xAux : Finset ℕ → Fin (2 ^ N)}
    (hxAux : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 n).powersetCard (k - 1) →
      x 0 ≤ xAux J ∧ xAux J ≤ x 1)
    (hcol : ∀ ⦃J : Finset ℕ⦄, J ∈ omegaSet k n I →
      ∀ (he : #(insert (xAux J) (J.image x)) = k),
        chi4 hk c ⟨insert (xAux J) (J.image x), he⟩ = 0)
    (hL : IsLeftComb (insert (x 0) (I.image x))) :
    ∃ m : ℕ, k - 1 ≤ m ∧ m ≤ sepSeq I n 3 ∧
      (m < sepSeq I n 3 - t →
        IsRightComb (insert (x 0) ((Finset.Icc m (sepSeq I n 3)).image x))) ∧
      (sepSeq I n 3 - t ≤ m →
        IsLeftComb (({x 0, x 1, x 2, x (sepSeq I n 3)} : Finset (Fin (2 ^ N))) ∪
          (Finset.Ico (k - 1) m).image x)) := by
  classical
  set a₃ := sepSeq I n 3
  have ha₃_le_n : a₃ ≤ n := hI.sepSeq_le (by omega)
  have ha₃_gap : 4 * t ≤ a₃ - 2 := by
    have h1 := hI.nat_gap (by omega : 2 ≤ 2) (by omega : 2 ≤ k - 1)
    rw [hI.sepSeq_two] at h1
    change n / (2 * k) ≤ a₃ - 2 at h1
    omega
  have h012a₃_sub : ({x 0, x 1, x 2, x a₃} : Finset (Fin (2 ^ N))) ⊆
      insert (x 0) (I.image x) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem x hI.one_mem)
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem x hI.two_mem)
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem x (hI.sepSeq_mem (by omega) (by omega)))
  have h012_LC : IsLeftComb ({x 0, x 1, x 2} : Finset (Fin (2 ^ N))) := by
    have hsub : ({x 0, x 1, x 2} : Finset (Fin (2 ^ N))) ⊆ insert (x 0) (I.image x) := by
      intro v hv; apply h012a₃_sub
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto
    have hcard : #({x 0, x 1, x 2} : Finset (Fin (2 ^ N))) = 3 :=
      card_triple_of_lt (hx (by omega) (by omega)) (hx (by omega) (by omega))
    exact hL.subset hsub (by omega)
  have h01a₃_LC : IsLeftComb ({x 0, x 1, x a₃} : Finset (Fin (2 ^ N))) := by
    have hsub : ({x 0, x 1, x a₃} : Finset (Fin (2 ^ N))) ⊆ insert (x 0) (I.image x) := by
      intro v hv; apply h012a₃_sub
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto
    have hcard : #({x 0, x 1, x a₃} : Finset (Fin (2 ^ N))) = 3 :=
      card_triple_of_lt (hx (by omega) (by omega)) (hx (by omega) ha₃_le_n)
    exact hL.subset hsub (by omega)
  let S : Finset ℕ := (Finset.Ico (k - 1) a₃).filter
    (fun j ↦ IsRightComb ({x 1, x j, x a₃} : Finset (Fin (2 ^ N))))
  let m : ℕ := if hS : S.Nonempty then S.min' hS else a₃
  have hm_lo : k - 1 ≤ m := by
    dsimp only [m]; split_ifs with hS
    · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (S.min'_mem hS)).1).1
    · omega
  have hm_hi : m ≤ a₃ := by
    dsimp only [m]; split_ifs with hS
    · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (S.min'_mem hS)).1).2.le
    · exact le_rfl
  have hm_RC_of_lt : m < a₃ → IsRightComb ({x 1, x m, x a₃} : Finset (Fin (2 ^ N))) := by
    intro hlt
    have hS : S.Nonempty := by
      by_contra hE; simp only [m, hE, ↓reduceDIte] at hlt; omega
    have hmem : m ∈ S := by simp only [m, hS, ↓reduceDIte]; exact S.min'_mem hS
    exact (Finset.mem_filter.mp hmem).2
  have hm_LC_before : ∀ ⦃j : ℕ⦄, k - 1 ≤ j → j < m →
      IsLeftComb ({x 1, x j, x a₃} : Finset (Fin (2 ^ N))) := by
    intro j hj1 hjm
    have hcard3 : #({x 1, x j, x a₃} : Finset (Fin (2 ^ N))) = 3 :=
      card_triple_of_lt (hx (by omega) (by omega)) (hx (by omega) ha₃_le_n)
    rcases isLeftComb_or_isRightComb_of_card_three hcard3 with hLj | hRj
    · exact hLj
    · exfalso
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, hRj⟩
      have hS : S.Nonempty := ⟨j, hjS⟩
      have hle : m ≤ j := by simp only [m, hS, ↓reduceDIte]; exact Finset.min'_le S j hjS
      omega
  refine ⟨m, hm_lo, hm_hi, ?_, ?_⟩
  · -- Part (i): `m < a₃ - t` → `{x 0, x m, ..., x a₃}` is a right comb via `fact_bigFact`
    intro hm_lt
    set ℓ := a₃ - m + 2
    have hkℓ : k ≤ ℓ := by omega
    let fIdx : ℕ → ℕ := fun i ↦ if i ≤ 1 then i else m + (i - 2)
    let y : ℕ → Fin (2 ^ N) := fun i ↦ x (fIdx i)
    have hy_mono : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j := by
      intro i j hij hj; dsimp only [y, fIdx]; split_ifs <;> exact hx (by omega) (by omega)
    have h12ℓ : IsRightComb ({y 1, y 2, y ℓ} : Finset (Fin (2 ^ N))) := by
      have hy1 : y 1 = x 1 := rfl
      have hy2 : y 2 = x m := by simp [y, fIdx]
      have hyℓ : y ℓ = x a₃ := by
        have hℓ1 : ¬ ℓ ≤ 1 := by omega
        simp [y, fIdx, hℓ1]; congr 1; omega
      rw [hy1, hy2, hyℓ]; exact hm_RC_of_lt (by omega)
    have hnoSplit : ∀ J ∈ (Finset.Icc 2 ℓ).powersetCard (k - 1),
        ∃ yJ : Fin (2 ^ N), y 0 ≤ yJ ∧ yJ ≤ y 1 ∧ ¬ IsSplit 1 (k - 1) (insert yJ (J.image y)) := by
      intro J hJ
      obtain ⟨hJsub, hJcard⟩ := Finset.mem_powersetCard.mp hJ
      have hfJ : J.image fIdx ∈ (Finset.Icc 2 n).powersetCard (k - 1) := by
        refine mem_powersetCard_Icc_two_of_injOn ?_ ?_ ?_ hJcard
        · intro i hi; have := (Finset.mem_Icc.mp (hJsub hi)).1
          have hi1 : ¬ i ≤ 1 := by omega
          simp only [fIdx, hi1, ↓reduceIte]; omega
        · intro i hi; have := Finset.mem_Icc.mp (hJsub hi)
          have hi1 : ¬ i ≤ 1 := by omega
          simp only [fIdx, hi1, ↓reduceIte]; omega
        · intro i hi j hj hEq
          have hi' := Finset.mem_Icc.mp (hJsub hi)
          have hj' := Finset.mem_Icc.mp (hJsub hj)
          have hi1 : ¬ i ≤ 1 := by omega
          have hj1 : ¬ j ≤ 1 := by omega
          simp only [fIdx, hi1, hj1, ↓reduceIte] at hEq; omega
      obtain ⟨h0J, hJ1⟩ := hxAux hfJ
      refine ⟨xAux (J.image fIdx), h0J, hJ1, ?_⟩
      have himg : J.image y = (J.image fIdx).image x := by rw [Finset.image_image]; rfl
      rw [himg]
      have hcard := card_insert_image_eq_of_le_one hx hfJ hJ1 (by omega)
      exact not_isSplit_one_sub_one_of_chi4_mem_zero_one
        (Or.inl (hcol (mem_omegaSet_iff.mpr (Or.inr hfJ)) hcard))
    have hRC := fact_bigFact hk hkℓ hy_mono h12ℓ hnoSplit
    have hsetEq : ((Finset.Iic ℓ).image y).erase (y 1) =
        insert (x 0) ((Finset.Icc m a₃).image x) := by
      rw [erase_one_image_Iic (by omega) hy_mono]
      ext v; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro (rfl | ⟨i, ⟨hi2, hiℓ⟩, rfl⟩)
        · exact Or.inl rfl
        · have hi1 : ¬ i ≤ 1 := by omega
          exact Or.inr ⟨m + (i - 2), ⟨by omega, by omega⟩, by simp [y, fIdx, hi1]⟩
      · rintro (rfl | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
        · exact Or.inl rfl
        · refine Or.inr ⟨j - m + 2, ⟨by omega, by omega⟩, ?_⟩
          have hnot1 : ¬ j - m + 2 ≤ 1 := by omega
          simp only [y, fIdx, hnot1, ↓reduceIte]; congr 1; omega
    rwa [← hsetEq]
  · -- Part (ii): `a₃ - t ≤ m` → `{x 0, x 1, x 2, x_{k-1}, ..., x_{m-1}, x_{a₃}}` is a left comb
    intro hm_ge
    have hk1_lt_m : k - 1 < m := by omega
    have hx01 : x 0 < x 1 := hx (by omega) (by omega)
    have hx1a₃ : x 1 < x a₃ := hx (by omega) ha₃_le_n
    have hx0a₃ : x 0 < x a₃ := hx01.trans hx1a₃
    have h01_lt : delta (x 1) (x a₃) < delta (x 0) (x 1) :=
      (isLeftComb_and_isRightComb_triple_iff hx01 hx1a₃).1.mp h01a₃_LC
    have hgca01 : gca (x 0) (x a₃) = gca (x 1) (x a₃) := by
      rcases delta_trichotomy_of_lt hx01 hx1a₃ with ⟨_, hEq, _⟩ | ⟨hlt, _, _⟩
      · exact hEq
      · omega
    have h012_del : delta (x 1) (x 2) < delta (x 0) (x 1) :=
      (isLeftComb_and_isRightComb_triple_iff hx01 (hx (by omega) (by omega))).1.mp h012_LC
    have hXJ_leftComb : ∀ (J : Finset ℕ), J ∈ (Finset.Icc 2 n).powersetCard (k - 1) →
        a₃ ∈ J → (∀ j ∈ J, j ≠ a₃ → j < m) →
        IsLeftComb (insert (xAux J) (J.image x)) := by
      intro J hJ ha₃J hJ_lt
      obtain ⟨h0J, hJ1⟩ := hxAux hJ
      have hcard := card_insert_image_eq_of_le_one hx hJ hJ1 (by omega)
      set XJ := insert (xAux J) (J.image x)
      have hne : XJ.Nonempty := ⟨xAux J, Finset.mem_insert_self _ _⟩
      have hmin : XJ.min' hne = xAux J := by
        refine le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
          (Finset.le_min' _ _ _ fun z hz ↦ ?_)
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact le_rfl
        · rcases Finset.mem_image.mp hz' with ⟨j, hj, rfl⟩
          have hjI := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hJ).1 hj)
          exact hJ1.trans (hx (by omega) hjI.2).le
      have hmax : XJ.max' hne = x a₃ := by
        refine le_antisymm (Finset.max'_le _ _ _ fun z hz ↦ ?_)
          (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x ha₃J)))
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hJ1.trans hx1a₃.le
        · rcases Finset.mem_image.mp hz' with ⟨j, hj, rfl⟩
          by_cases hja : j = a₃
          · subst hja; exact le_rfl
          · exact (hx (by have := hJ_lt j hj hja; omega) ha₃_le_n).le
      obtain ⟨hL0, hRa₃⟩ := isLeftDesc_gca_and_isRightDesc_gca hx0a₃
      have hL1 : IsLeftDesc (gca (x 0) (x a₃)) (leafVertex N (x 1)) := by
        rw [hgca01]; exact (isLeftDesc_gca_and_isRightDesc_gca hx1a₃).1
      have hL_aux : IsLeftDesc (gca (x 0) (x a₃)) (leafVertex N (xAux J)) :=
        isLeftDesc_of_le hL0 hL1 h0J hJ1
      have hgca_XJ : setGca XJ = gca (x 0) (x a₃) := by
        rw [setGca_of_nonempty hne, hmin, hmax]
        exact ((eq_gca_iff_isLeftDesc_and_isRightDesc (lt_of_le_of_lt hJ1 hx1a₃)).mpr
          ⟨hL_aux, hRa₃⟩).symm
      have hR_eq : rightPart XJ = {x a₃} := by
        ext z; simp only [Finset.mem_singleton]
        constructor
        · intro hz
          have hzR := (mem_rightPart_iff.mp hz).2
          rw [hgca_XJ] at hzR
          by_contra hne_a₃
          rcases Finset.mem_insert.mp (rightPart_subset XJ hz) with rfl | hz'
          · exact (lt_of_isLeftDesc_of_isRightDesc hL_aux hzR).ne rfl
          · rcases Finset.mem_image.mp hz' with ⟨j, hj, rfl⟩
            have hja : j ≠ a₃ := fun hEq ↦ hne_a₃ (by rw [hEq])
            have hjm := hJ_lt j hj hja
            have hLj : IsLeftDesc (gca (x 0) (x a₃)) (leafVertex N (x j)) := by
              by_cases hjk : k - 1 ≤ j
              · have hLCj := hm_LC_before hjk hjm
                have hx1j : x 1 < x j := hx (by omega) (by omega)
                have hxja₃ : x j < x a₃ := hx (by omega) ha₃_le_n
                have hltj : delta (x j) (x a₃) < delta (x 1) (x j) :=
                  (isLeftComb_and_isRightComb_triple_iff hx1j hxja₃).1.mp hLCj
                rcases delta_trichotomy_of_lt hx1j hxja₃ with ⟨_, _, hL'⟩ | ⟨hlt, _, _⟩
                · rwa [hgca01]
                · omega
              · have hLm1 : IsLeftDesc (gca (x 0) (x a₃)) (leafVertex N (x (k - 1))) := by
                  have hLCk := hm_LC_before le_rfl hk1_lt_m
                  have hx1k : x 1 < x (k - 1) := hx (by omega) (by omega)
                  have hxka₃ : x (k - 1) < x a₃ := hx (by omega) ha₃_le_n
                  have hltk : delta (x (k - 1)) (x a₃) < delta (x 1) (x (k - 1)) :=
                    (isLeftComb_and_isRightComb_triple_iff hx1k hxka₃).1.mp hLCk
                  rcases delta_trichotomy_of_lt hx1k hxka₃ with ⟨_, _, hL'⟩ | ⟨hlt, _, _⟩
                  · rwa [hgca01]
                  · omega
                have hj2 := (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hJ).1 hj)).1
                exact isLeftDesc_of_le hL1 hLm1 (hx (by omega) (by omega)).le
                  (le_of_strictMono_le hx (by omega) (by omega))
            exact (lt_of_isLeftDesc_of_isRightDesc hLj hzR).ne rfl
        · rintro rfl
          exact mem_rightPart_iff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem x ha₃J),
            by rw [hgca_XJ]; exact hRa₃⟩
      have hRcard : #(rightPart XJ) = 1 := by rw [hR_eq, Finset.card_singleton]
      have hcol0 := hcol (mem_omegaSet_iff.mpr (Or.inr hJ)) hcard
      rcases shape_classification_of_card_eq hk hcard with hLC | hRC | hB | hS1 | hS2
      · exact hLC
      · exfalso; have := (hRC.leftPart_and_rightPart (by omega)).2.2.2; omega
      · exfalso; have := (isBalancedSplit_iff.mp hB).2.2.2.2; omega
      · exfalso; rw [chi4_of_isSplit_sub_one_one hk c _ hS1] at hcol0; revert hcol0; decide
      · exfalso; rw [chi4_of_isSplit_one_sub_one hk c _ hS2] at hcol0; revert hcol0; decide
    have hbase_del : delta (x (k - 1)) (x a₃) < delta (x 2) (x (k - 1)) ∧
        delta (x 2) (x (k - 1)) < delta (x 1) (x 2) := by
      let J0 : Finset ℕ := insert a₃ (Finset.Icc 2 (k - 1))
      have ha₃_not : a₃ ∉ Finset.Icc 2 (k - 1) := fun hm ↦ by
        have := (Finset.mem_Icc.mp hm).2; omega
      have hJ0 : J0 ∈ (Finset.Icc 2 n).powersetCard (k - 1) := by
        rw [Finset.mem_powersetCard, Finset.card_insert_of_notMem ha₃_not, Nat.card_Icc]
        refine ⟨fun u hu ↦ ?_, by omega⟩
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact Finset.mem_Icc.mpr ⟨by omega, ha₃_le_n⟩
        · exact Finset.Icc_subset_Icc_right (by omega) hu'
      have hLJ0 := hXJ_leftComb J0 hJ0 (Finset.mem_insert_self _ _) fun j hj hne ↦ by
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact absurd rfl hne
        · have := (Finset.mem_Icc.mp hj').2; omega
      obtain ⟨_, hJ01⟩ := hxAux hJ0
      have hx12 : x 1 < x 2 := hx (by omega) (by omega)
      have hx2k : x 2 < x (k - 1) := hx (by omega) (by omega)
      have hxka₃ : x (k - 1) < x a₃ := hx (by omega) ha₃_le_n
      have hsub1 : ({xAux J0, x 2, x (k - 1)} : Finset (Fin (2 ^ N))) ⊆
          insert (xAux J0) (J0.image x) := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem x
            (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)))
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem x
            (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)))
      have hcard1 : #({xAux J0, x 2, x (k - 1)} : Finset (Fin (2 ^ N))) = 3 :=
        card_triple_of_lt (lt_of_le_of_lt hJ01 hx12) hx2k
      have hd1 : delta (x 2) (x (k - 1)) < delta (xAux J0) (x 2) :=
        (isLeftComb_and_isRightComb_triple_iff (lt_of_le_of_lt hJ01 hx12) hx2k).1.mp
          (hLJ0.subset hsub1 (by omega))
      have hsub2 : ({x 2, x (k - 1), x a₃} : Finset (Fin (2 ^ N))) ⊆
          insert (xAux J0) (J0.image x) := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem x
            (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)))
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem x
            (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)))
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (Finset.mem_insert_self _ _))
      have hcard2 : #({x 2, x (k - 1), x a₃} : Finset (Fin (2 ^ N))) = 3 :=
        card_triple_of_lt hx2k hxka₃
      have hd2 : delta (x (k - 1)) (x a₃) < delta (x 2) (x (k - 1)) :=
        (isLeftComb_and_isRightComb_triple_iff hx2k hxka₃).1.mp (hLJ0.subset hsub2 (by omega))
      have hmin := delta_eq_min_of_le hJ01 hx12.le
      exact ⟨hd2, by omega⟩
    have hind : ∀ r : ℕ, k - 1 ≤ r → r < m →
        (∀ j : ℕ, k ≤ j → j ≤ r →
          delta (x (j - 1)) (x j) <
            if j = k then delta (x 2) (x (k - 1)) else delta (x (j - 2)) (x (j - 1))) ∧
        delta (x r) (x a₃) <
          if r = k - 1 then delta (x 2) (x (k - 1)) else delta (x (r - 1)) (x r) := by
      intro r hr1
      induction r, hr1 using Nat.le_induction with
      | base =>
        intro _
        exact ⟨fun j hj1 hj2 ↦ by omega, by simpa using hbase_del.1⟩
      | succ r hr_ge ih =>
        intro hr1_lt
        obtain ⟨ih_steps, _⟩ := ih (by omega)
        let J : Finset ℕ := (Finset.Icc 3 (k - 2)) ∪ {r, r + 1, a₃}
        have hdisj : Disjoint (Finset.Icc 3 (k - 2)) ({r, r + 1, a₃} : Finset ℕ) := by
          rw [Finset.disjoint_left]
          intro u hu hu'
          have hu_le := (Finset.mem_Icc.mp hu).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
          rcases hu' with rfl | rfl | rfl <;> omega
        have hcard3 : #({r, r + 1, a₃} : Finset ℕ) = 3 :=
          card_triple_of_lt (by omega : r < r + 1) (by omega : r + 1 < a₃)
        have hJ : J ∈ (Finset.Icc 2 n).powersetCard (k - 1) := by
          rw [Finset.mem_powersetCard, Finset.card_union_of_disjoint hdisj, Nat.card_Icc, hcard3]
          refine ⟨fun u hu ↦ ?_, by omega⟩
          rcases Finset.mem_union.mp hu with hu1 | hu2
          · exact Finset.Icc_subset_Icc (by omega) (by omega) hu1
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hu2
            rw [Finset.mem_Icc]; rcases hu2 with rfl | rfl | rfl <;> omega
        have ha₃J : a₃ ∈ J := Finset.mem_union_right _ (by simp)
        have hLJ := hXJ_leftComb J hJ ha₃J fun j hj hne ↦ by
          rcases Finset.mem_union.mp hj with hj1 | hj2
          · have := (Finset.mem_Icc.mp hj1).2; omega
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hj2
            rcases hj2 with rfl | rfl | rfl
            · omega
            · exact hr1_lt
            · exact absurd rfl hne
        have hxr1 : x r < x (r + 1) := hx (by omega) (by omega)
        have hxr1a₃ : x (r + 1) < x a₃ := hx (by omega) ha₃_le_n
        have hsub : ({x r, x (r + 1), x a₃} : Finset (Fin (2 ^ N))) ⊆
            insert (xAux J) (J.image x) := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;>
            exact Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem x (Finset.mem_union_right _ (by simp)))
        have hcardSub : #({x r, x (r + 1), x a₃} : Finset (Fin (2 ^ N))) = 3 :=
          card_triple_of_lt hxr1 hxr1a₃
        have hdel_step : delta (x (r + 1)) (x a₃) < delta (x r) (x (r + 1)) :=
          (isLeftComb_and_isRightComb_triple_iff hxr1 hxr1a₃).1.mp (hLJ.subset hsub (by omega))
        have hsub_aux : ({xAux J, x r, x (r + 1)} : Finset (Fin (2 ^ N))) ⊆
            insert (xAux J) (J.image x) := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem x (Finset.mem_union_right _ (by simp)))
          · exact Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem x (Finset.mem_union_right _ (by simp)))
        obtain ⟨_, hJ1⟩ := hxAux hJ
        have hJ_lt_r : xAux J < x r := lt_of_le_of_lt hJ1 (hx (by omega) (by omega))
        have hcardAux : #({xAux J, x r, x (r + 1)} : Finset (Fin (2 ^ N))) = 3 :=
          card_triple_of_lt hJ_lt_r hxr1
        have hdel_aux : delta (x r) (x (r + 1)) < delta (xAux J) (x r) :=
          (isLeftComb_and_isRightComb_triple_iff hJ_lt_r hxr1).1.mp
            (hLJ.subset hsub_aux (by omega))
        have hdelta_aux_le : delta (xAux J) (x r) ≤
            if r = k - 1 then delta (x 2) (x (k - 1)) else delta (x (r - 1)) (x r) := by
          split_ifs with hrk
          · subst hrk
            exact delta_le_delta_of_interval (hJ1.trans (hx (by omega) (by omega)).le)
              (hx (by omega) (by omega)).le le_rfl
          · exact delta_le_delta_of_interval (hJ1.trans (hx (by omega) (by omega)).le)
              (hx (by omega) (by omega)).le le_rfl
        have hnew_step : delta (x r) (x (r + 1)) <
            if r + 1 = k then delta (x 2) (x (k - 1))
            else delta (x (r + 1 - 2)) (x (r + 1 - 1)) := by
          by_cases hrk : r = k - 1
          · subst hrk
            have h1 : k - 1 + 1 = k := by omega
            simp only [↓reduceIte] at hdelta_aux_le
            simp only [h1, ↓reduceIte]
            rw [h1] at hdel_aux; omega
          · have h1 : r + 1 ≠ k := by omega
            have h2 : r + 1 - 2 = r - 1 := by omega
            have h3 : r + 1 - 1 = r := by omega
            simp only [hrk, ↓reduceIte] at hdelta_aux_le
            simp only [h1, h2, h3, ↓reduceIte]; omega
        refine ⟨fun j hj1 hj2 ↦ ?_, ?_⟩
        · rcases eq_or_lt_of_le hj2 with rfl | hjlt
          · have hsub1 : r + 1 - 1 = r := by omega
            rw [hsub1]; exact hnew_step
          · exact ih_steps j hj1 (by omega)
        · have hne : r + 1 ≠ k - 1 := by omega
          simp only [hne, ↓reduceIte, Nat.add_sub_cancel]; exact hdel_step
    obtain ⟨hsteps, hlast⟩ := hind (m - 1) (by omega) (by omega)
    set len := 4 + (m - (k - 1))
    let g : Fin len → Fin (2 ^ N) := fun i ↦
      if i.1 = 0 then x 0
      else if i.1 = 1 then x 1
      else if i.1 = 2 then x 2
      else if i.1 < len - 1 then x (k - 1 + (i.1 - 3))
      else x a₃
    have hg : StrictMono g := by
      refine fun a b hab ↦ ?_
      rw [Fin.lt_def] at hab
      dsimp only [g]; split_ifs <;> exact hx (by omega) (by omega)
    have hg_img : Finset.univ.image g =
        ({x 0, x 1, x 2, x a₃} : Finset (Fin (2 ^ N))) ∪ (Finset.Ico (k - 1) m).image x := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico]
      constructor
      · rintro ⟨i, rfl⟩
        dsimp only [g]
        by_cases h0 : i.1 = 0
        · simp [h0]
        · by_cases h1 : i.1 = 1
          · simp [h1]
          · by_cases h2 : i.1 = 2
            · simp [h2]
            · by_cases hl : i.1 < len - 1
              · simp only [h0, h1, h2, hl, ↓reduceIte]
                exact Or.inr ⟨k - 1 + (i.1 - 3), ⟨by omega, by omega⟩, rfl⟩
              · simp [h0, h1, h2, hl]
      · rintro ((rfl | rfl | rfl | rfl) | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
        · exact ⟨⟨0, by omega⟩, by simp [g]⟩
        · exact ⟨⟨1, by omega⟩, by simp [g]⟩
        · exact ⟨⟨2, by omega⟩, by simp [g]⟩
        · exact ⟨⟨len - 1, by omega⟩, by
            have h0 : len - 1 ≠ 0 := by omega
            have h1 : len - 1 ≠ 1 := by omega
            have h2 : len - 1 ≠ 2 := by omega
            simp [g, h0, h1, h2]⟩
        · refine ⟨⟨j - (k - 1) + 3, by omega⟩, ?_⟩
          have h0 : j - (k - 1) + 3 ≠ 0 := by omega
          have h1 : j - (k - 1) + 3 ≠ 1 := by omega
          have h2 : j - (k - 1) + 3 ≠ 2 := by omega
          have hl : j - (k - 1) + 3 < len - 1 := by omega
          simp only [g, h0, h1, h2, hl, ↓reduceIte]; congr 1; omega
    rw [← hg_img, isLeftComb_image_iff_of_strictMono hg]
    refine ⟨by omega, fun i hi ↦ ?_⟩
    rcases i with _ | _ | _ | i
    · have h0 : g ⟨0, by omega⟩ = x 0 := by simp [g]
      have h1 : g ⟨1, by omega⟩ = x 1 := by simp [g]
      have h2 : g ⟨2, by omega⟩ = x 2 := by simp [g]
      rw [h0, h1, h2]; exact h012_del
    · have h1 : g ⟨1, by omega⟩ = x 1 := by simp [g]
      have h2 : g ⟨2, by omega⟩ = x 2 := by simp [g]
      have h3 : g ⟨3, by omega⟩ = x (k - 1) := by
        have hlt : 3 < len - 1 := by omega
        simp [g, hlt]
      rw [h1, h2, h3]; exact hbase_del.2
    · have h2 : g ⟨2, by omega⟩ = x 2 := by simp [g]
      have h3 : g ⟨3, by omega⟩ = x (k - 1) := by
        have hlt : 3 < len - 1 := by omega
        simp [g, hlt]
      by_cases h4lt : 4 < len - 1
      · have h4 : g ⟨4, hi⟩ = x k := by
          simp only [g, h4lt, ↓reduceIte]; norm_num; congr 1; omega
        rw [h2, h3, h4]
        have hs := hsteps k le_rfl (by omega)
        simpa only [↓reduceIte] using hs
      · have hm_eq : m - 1 = k - 1 := by omega
        have h4 : g ⟨4, hi⟩ = x a₃ := by
          simp only [g, h4lt, ↓reduceIte]; norm_num
        rw [h2, h3, h4]
        simpa [hm_eq] using hlast
    · have hlt1 : i + 3 < len - 1 := by omega
      have hlt2 : i + 4 < len - 1 := by omega
      have hg1 : g ⟨i + 3, by omega⟩ = x (k - 1 + i) := by
        have h0 : i + 3 ≠ 0 := by omega
        have h1 : i + 3 ≠ 1 := by omega
        have h2 : i + 3 ≠ 2 := by omega
        simp only [g, h0, h1, h2, hlt1, ↓reduceIte, Nat.add_sub_cancel]
      have hg2 : g ⟨i + 4, by omega⟩ = x (k - 1 + (i + 1)) := by
        have h0 : i + 4 ≠ 0 := by omega
        have h1 : i + 4 ≠ 1 := by omega
        have h2 : i + 4 ≠ 2 := by omega
        simp only [g, h0, h1, h2, hlt2, ↓reduceIte]
        exact congrArg x (by omega)
      by_cases hlt3 : i + 5 < len - 1
      · have hg3 : g ⟨i + 5, hi⟩ = x (k - 1 + (i + 2)) := by
          have h0 : i + 5 ≠ 0 := by omega
          have h1 : i + 5 ≠ 1 := by omega
          have h2 : i + 5 ≠ 2 := by omega
          simp only [g, h0, h1, h2, hlt3, ↓reduceIte]
          exact congrArg x (by omega)
        rw [hg1, hg2, hg3]
        have hs := hsteps (k - 1 + (i + 2)) (by omega) (by omega)
        have hne : k - 1 + (i + 2) ≠ k := by omega
        simp only [hne, ↓reduceIte] at hs
        have he1 : k - 1 + (i + 2) - 1 = k - 1 + (i + 1) := by omega
        have he2 : k - 1 + (i + 2) - 2 = k - 1 + i := by omega
        rwa [he1, he2] at hs
      · have hg3 : g ⟨i + 5, hi⟩ = x a₃ := by
          have h0 : i + 5 ≠ 0 := by omega
          have h1 : i + 5 ≠ 1 := by omega
          have h2 : i + 5 ≠ 2 := by omega
          simp only [g, h0, h1, h2, hlt3, ↓reduceIte]
        rw [hg1, hg2, hg3]
        have hm_eq : m - 1 = k - 1 + (i + 1) := by omega
        have hne : m - 1 ≠ k - 1 := by omega
        simp only [hne, ↓reduceIte] at hlast
        have he1 : m - 1 - 1 = k - 1 + i := by omega
        rwa [he1, hm_eq] at hlast

/-- Under the hypotheses of `claim_caseI3_comb` with an $(t, k - 1)$-separated set `I'`, the
projection coloring $c : [N]^{(k-1)} \to \mathbb{Z}_4$ contains either a monochromatic ordered copy
of some $(F', <) \in \mathcal{F}_{I'}^{(k-1)}(t)$ in color $0$ or a $(k - 1)$-uniformly
monochromatic subset $S$ of cardinality $t + 2$ in color $3$. -/
theorem claim_caseI3_proj {N k n t : ℕ} {I I' : Finset ℕ}
    (hk : 4 ≤ k) (hI : IsSeparatedSet n k I) (hI' : IsSeparatedSet t (k - 1) I')
    (htk : k ≤ t) (ht_gap : 4 * t ≤ n / (2 * k))
    {c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4}
    {x : ℕ → Fin (2 ^ N)} (hx : ∀ ⦃i j : ℕ⦄, i < j → j ≤ n → x i < x j)
    {xAux : Finset ℕ → Fin (2 ^ N)}
    (hxAux : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 n).powersetCard (k - 1) →
      x 0 ≤ xAux J ∧ xAux J ≤ x 1)
    (hcol : ∀ ⦃J : Finset ℕ⦄, J ∈ omegaSet k n I →
      ∀ (he : #(insert (xAux J) (J.image x)) = k),
        chi4 hk c ⟨insert (xAux J) (J.image x), he⟩ = 0)
    (hL : IsLeftComb (insert (x 0) (I.image x))) :
    (∃ F' ∈ FFamily.{u} (k - 1) t I', ContainsMonoOrdCopy F' c 0) ∨
      (∃ (β : ZMod 4) (S : Finset (Fin N)), #S = t + 2 ∧ Finset.IsUniformMono (k - 1) c β S) := by
  set a₃ := sepSeq I n 3
  have ha₃_le_n : a₃ ≤ n := hI.sepSeq_le (by omega)
  have ha₃_gap : 4 * t ≤ a₃ - 2 := by
    have h1 := hI.nat_gap (by omega : 2 ≤ 2) (by omega : 2 ≤ k - 1)
    rw [hI.sepSeq_two] at h1
    change n / (2 * k) ≤ a₃ - 2 at h1
    omega
  obtain ⟨m, hm_lo, hm_hi, hRC_case, hLC_case⟩ :=
    claim_caseI3_comb hk hI htk ht_gap hx hxAux hcol hL
  by_cases hm_lt : m < a₃ - t
  · -- Subcase (i): right comb `{x 0, x m, ..., x_{m + t - 1}, x a₃}` → `FFamily` in color 0
    left
    apply exists_mem_FFamily_containsMonoOrdCopy_ulift
    have hRC_all := hRC_case hm_lt
    set ℓ := t + 1
    have hkℓ : k ≤ ℓ := by omega
    let fIdx : ℕ → ℕ := fun i ↦ if i = 0 then 0 else if i ≤ t then m + (i - 1) else a₃
    let y : ℕ → Fin (2 ^ N) := fun i ↦ x (fIdx i)
    have hy_mono : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j := by
      intro i j hij hj; dsimp only [y, fIdx]; split_ifs <;> exact hx (by omega) (by omega)
    have hY_sub : (Finset.Iic ℓ).image y ⊆ insert (x 0) ((Finset.Icc m a₃).image x) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
      rw [Finset.mem_Iic] at hi
      by_cases hi0 : i = 0
      · subst hi0; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨fIdx i, Finset.mem_Icc.mpr ?_, rfl⟩)
        dsimp only [fIdx]; split_ifs <;> omega
    have hY_card : #((Finset.Iic ℓ).image y) = ℓ + 1 := card_image_Iic_of_strictMono_le ℓ hy_mono
    have hY_RC : IsRightComb ((Finset.Iic ℓ).image y) := hRC_all.subset hY_sub (by omega)
    set Iproj : Finset ℕ := insert ℓ I'
    have hℓ_notI' : ℓ ∉ I' := fun hm ↦ by have := (Finset.mem_Icc.mp (hI'.subset_Icc hm)).2; omega
    have hIproj_pow : Iproj ∈ (Finset.Icc 1 ℓ).powersetCard (k - 1) := by
      rw [Finset.mem_powersetCard, Finset.card_insert_of_notMem hℓ_notI', hI'.card_eq]
      refine ⟨fun u hu ↦ ?_, by omega⟩
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      · exact Finset.Icc_subset_Icc_right (by omega) (hI'.subset_Icc hu')
    have h1Iproj : 1 ∈ Iproj := Finset.mem_insert_of_mem hI'.one_mem
    have hIproj_ne : Iproj.Nonempty := ⟨1, h1Iproj⟩
    have hIproj_max : Iproj.max' hIproj_ne = ℓ := by
      refine le_antisymm (Finset.max'_le _ _ _ fun u hu ↦ ?_)
        (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact le_rfl
      · have := (Finset.mem_Icc.mp (hI'.subset_Icc hu')).2; omega
    have hIproj_erase : Iproj.erase (Iproj.max' hIproj_ne) = I' := by
      rw [hIproj_max, Finset.erase_insert hℓ_notI']
    have hf_map : ∀ ⦃J : Finset ℕ⦄, J ∈ omegaSet k ℓ Iproj →
        J.image fIdx ∈ (Finset.Icc 2 n).powersetCard (k - 1) := by
      intro J hJ
      have hJsub := subset_Icc_one_of_mem_omegaSet (Finset.mem_powersetCard.mp hIproj_pow).1 hJ
      have hJcard := card_of_mem_omegaSet (Finset.mem_powersetCard.mp hIproj_pow).2 hJ
      refine mem_powersetCard_Icc_two_of_injOn ?_ ?_ ?_ hJcard
      · intro i hi; have hi' := Finset.mem_Icc.mp (hJsub hi)
        dsimp only [fIdx]; split_ifs <;> omega
      · intro i hi; have hi' := Finset.mem_Icc.mp (hJsub hi)
        dsimp only [fIdx]; split_ifs <;> omega
      · intro i hi j hj hEq
        have hi' := Finset.mem_Icc.mp (hJsub hi)
        have hj' := Finset.mem_Icc.mp (hJsub hj)
        dsimp only [fIdx] at hEq; split_ifs at hEq <;> omega
    let yAux : Finset ℕ → Fin (2 ^ N) := fun J ↦ xAux (J.image fIdx)
    have hy0_eq : y 0 = x 0 := rfl
    have hy1_eq : y 1 = x m := by
      have ht1 : 1 ≤ t := by omega
      simp [y, fIdx, ht1]
    have hyAux_bounds : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 ℓ).powersetCard (k - 1) →
        y 0 ≤ yAux J ∧ yAux J ≤ y 1 := by
      intro J hJ
      obtain ⟨h0J, hJ1⟩ := hxAux (hf_map (mem_omegaSet_iff.mpr (Or.inr hJ)))
      exact ⟨h0J, hJ1.trans (by rw [hy1_eq]; exact (hx (by omega) (by omega)).le)⟩
    have hyI_cond : y 0 ≤ yAux Iproj ∧ yAux Iproj < y 1 ∧
        gca (yAux Iproj) (y 1) = gca (y 0) (y 1) := by
      obtain ⟨h0I, hI1⟩ := hxAux (hf_map (self_mem_omegaSet k ℓ Iproj))
      have hx01 : x 0 < x 1 := hx (by omega) (by omega)
      have hx1a₃ : x 1 < x a₃ := hx (by omega) ha₃_le_n
      have hx0m : x 0 < x m := hx (by omega) (by omega)
      have hxma₃ : x m < x a₃ := hx (by omega) ha₃_le_n
      have hlt_y1 : yAux Iproj < y 1 :=
        lt_of_le_of_lt hI1 (by rw [hy1_eq]; exact hx (by omega) (by omega))
      have h01a₃_sub : ({x 0, x 1, x a₃} : Finset (Fin (2 ^ N))) ⊆ insert (x 0) (I.image x) := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem x hI.one_mem)
        · exact Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem x (hI.sepSeq_mem (by omega) (by omega)))
      have h01a₃_card : #({x 0, x 1, x a₃} : Finset (Fin (2 ^ N))) = 3 :=
        card_triple_of_lt hx01 hx1a₃
      have h01a₃_del : delta (x 1) (x a₃) < delta (x 0) (x 1) :=
        (isLeftComb_and_isRightComb_triple_iff hx01 hx1a₃).1.mp (hL.subset h01a₃_sub (by omega))
      have h0ma₃_sub : ({x 0, x m, x a₃} : Finset (Fin (2 ^ N))) ⊆
          insert (x 0) ((Finset.Icc m a₃).image x) := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem x (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
        · exact Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem x (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
      have h0ma₃_card : #({x 0, x m, x a₃} : Finset (Fin (2 ^ N))) = 3 :=
        card_triple_of_lt hx0m hxma₃
      have h0ma₃_del : delta (x 0) (x m) < delta (x m) (x a₃) :=
        (isLeftComb_and_isRightComb_triple_iff hx0m hxma₃).2.mp
          (hRC_all.subset h0ma₃_sub (by omega))
      obtain ⟨hL0, _⟩ := isLeftDesc_gca_and_isRightDesc_gca (hx01.trans hx1a₃)
      have hL1 : IsLeftDesc (gca (x 0) (x a₃)) (leafVertex N (x 1)) := by
        rcases delta_trichotomy_of_lt hx01 hx1a₃ with ⟨_, _, h⟩ | ⟨hlt, _, _⟩
        · exact h
        · omega
      have hRm : IsRightDesc (gca (x 0) (x a₃)) (leafVertex N (x m)) := by
        rcases delta_trichotomy_of_lt hx0m hxma₃ with ⟨hlt, _, _⟩ | ⟨_, _, h⟩
        · omega
        · exact h
      have hLaux : IsLeftDesc (gca (x 0) (x a₃)) (leafVertex N (yAux Iproj)) :=
        isLeftDesc_of_le hL0 hL1 h0I hI1
      have hgca1 := (eq_gca_iff_isLeftDesc_and_isRightDesc hlt_y1).mpr
        ⟨hLaux, by rw [hy1_eq]; exact hRm⟩
      have hgca0 := (eq_gca_iff_isLeftDesc_and_isRightDesc
        (by rw [hy0_eq, hy1_eq]; exact hx0m : y 0 < y 1)).mpr
        ⟨hL0, by rw [hy1_eq]; exact hRm⟩
      exact ⟨h0I, hlt_y1, hgca1.symm.trans hgca0⟩
    have hcol_proj : ∀ ⦃J : Finset ℕ⦄, J ∈ omegaSet k ℓ Iproj →
        ∀ (he : #(insert (yAux J) (J.image y)) = k),
          chi4 hk c ⟨insert (yAux J) (J.image y), he⟩ = 0 := by
      intro J hJ he
      have himg : J.image y = (J.image fIdx).image x := by rw [Finset.image_image]; rfl
      have he' : #(insert (xAux (J.image fIdx)) ((J.image fIdx).image x)) = k := by rwa [← himg]
      have h1 := hcol (mem_omegaSet_iff.mpr (Or.inr (hf_map hJ))) he'
      convert h1 using 2; exact Subtype.ext (by simp [yAux, himg])
    have hres := prop_rightProjection hk hkℓ hIproj_pow h1Iproj c hy_mono hY_RC
      hyAux_bounds hyI_cond hcol_proj hIproj_ne
    rwa [hIproj_erase, show ℓ - 1 = t by omega] at hres
  · -- Subcase (ii): left comb `{x 0, x 1, x 2, x_{k-1}, ..., x_{k-1+t-1}, x a₃}` → clique
    right
    have hm_ge : a₃ - t ≤ m := by omega
    have hLC_all := hLC_case hm_ge
    set ℓ := t + 3
    have hkℓ : k ≤ ℓ := by omega
    let fIdx : ℕ → ℕ := fun i ↦
      if i ≤ 2 then i else if i < ℓ then k - 1 + (i - 3) else a₃
    let y : ℕ → Fin (2 ^ N) := fun i ↦ x (fIdx i)
    have hy_mono : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j := by
      intro i j hij hj; dsimp only [y, fIdx]; split_ifs <;> exact hx (by omega) (by omega)
    have hY_sub : (Finset.Iic ℓ).image y ⊆
        ({x 0, x 1, x 2, x a₃} : Finset (Fin (2 ^ N))) ∪ (Finset.Ico (k - 1) m).image x := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
      rw [Finset.mem_Iic] at hi
      dsimp only [y, fIdx]
      by_cases h2 : i ≤ 2
      · simp only [h2, ↓reduceIte]
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      · by_cases hlt : i < ℓ
        · simp only [h2, hlt, ↓reduceIte]
          exact Finset.mem_union_right _
            (Finset.mem_image_of_mem x (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
        · simp [h2, hlt]
    have hY_card : #((Finset.Iic ℓ).image y) = ℓ + 1 := card_image_Iic_of_strictMono_le ℓ hy_mono
    have hY_LC : IsLeftComb ((Finset.Iic ℓ).image y) := hLC_all.subset hY_sub (by omega)
    have hf_map : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 ℓ).powersetCard (k - 1) →
        J.image fIdx ∈ (Finset.Icc 2 n).powersetCard (k - 1) := by
      intro J hJ
      obtain ⟨hJsub, hJcard⟩ := Finset.mem_powersetCard.mp hJ
      refine mem_powersetCard_Icc_two_of_injOn ?_ ?_ ?_ hJcard
      · intro i hi; have hi' := Finset.mem_Icc.mp (hJsub hi)
        dsimp only [fIdx]; split_ifs <;> omega
      · intro i hi; have hi' := Finset.mem_Icc.mp (hJsub hi)
        dsimp only [fIdx]; split_ifs <;> omega
      · intro i hi j hj hEq
        have hi' := Finset.mem_Icc.mp (hJsub hi)
        have hj' := Finset.mem_Icc.mp (hJsub hj)
        dsimp only [fIdx] at hEq; split_ifs at hEq <;> omega
    let yAux : Finset ℕ → Fin (2 ^ N) := fun J ↦ xAux (J.image fIdx)
    have hyAux_bounds : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 ℓ).powersetCard (k - 1) →
        y 0 ≤ yAux J ∧ yAux J ≤ y 1 := fun J hJ ↦ hxAux (hf_map hJ)
    have hcol_proj : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 ℓ).powersetCard (k - 1) →
        ∀ (he : #(insert (yAux J) (J.image y)) = k),
          chi4 hk c ⟨insert (yAux J) (J.image y), he⟩ = 0 := by
      intro J hJ he
      have himg : J.image y = (J.image fIdx).image x := by rw [Finset.image_image]; rfl
      have he' : #(insert (xAux (J.image fIdx)) ((J.image fIdx).image x)) = k := by rwa [← himg]
      have h1 := hcol (mem_omegaSet_iff.mpr (Or.inr (hf_map hJ))) he'
      convert h1 using 2; exact Subtype.ext (by simp [yAux, himg])
    obtain ⟨hcardP, hmonoP⟩ := prop_leftComb_chi4 hk hkℓ c hy_mono hY_LC hyAux_bounds hcol_proj
    exact ⟨3 - 0, projFinSet (((Finset.Iic ℓ).image y).erase (y 0)), by omega, hmonoP⟩

end Papers.arxiv_2603_06799
