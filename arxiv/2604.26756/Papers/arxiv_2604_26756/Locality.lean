module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giulia Cavicchioni, Eleonora Guerrini, and Julien Lavauzelle, "Locality for codes over integers",
arXiv:2604.26756 (v1), https://arxiv.org/abs/2604.26756. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2604_26756.LocalityDefs

/-!
# Singleton-Like Bound for Locally Recoverable Integer Codes

Section 3.1 ("A Singleton-like bound for LR codes over integers", lines 510–642) of Cavicchioni,
Guerrini, and Lavauzelle, *Locality for codes over integers* (`arXiv:2604.26756v1`), inside
`Papers.arxiv_2604_26756` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
- **Lemma 3.1** (`\label{lem:shortening-locality}`, lines 528–541): helper-set and locality
  preservation under subcodes, shortening, and punctured shortening, plus pigeonhole lower bounds;
- **Theorem 3.2** (`\label{thm:singletion-intLRC}`, lines 556–642): Singleton-like bounds
  (`lrc_singleton_bound_sq`, `lrc_singleton_bound_rpow`, `lrc_singleton_bound`), strict bound for
  $K < q_{\max}$ (`lrc_singleton_bound_lt_of_card_lt_max`), non-strict bound for $0 < r \le 1$
  (`lrc_singleton_bound_of_le_one`), and `lrcCounterexampleCode` ($\mathrm{CR}((11, 12, 13), 132)$)
  refuting line 559 (`not_lt_lrc_bound_counterexample`,
  `lrc_singleton_bound_literal_counterexample`).
-/

public section

namespace Papers.arxiv_2604_26756

open Function

/-! ### Section 3.1 Lemma 3.1: Shortening and locality -/

/-- Any helper set `S` for coordinate `i` in `C` remains a helper set in any subcode `C' ⊆ C`. -/
theorem IsHelperSet.of_subset {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    {C C' : Finset (CodeSpace q)} {i : ι} {S : Finset ι}
    (hS : IsHelperSet C i S) (hsub : C' ⊆ C) : IsHelperSet C' i S := by
  rw [isHelperSet_iff_unique_recovery] at hS ⊢
  exact ⟨hS.1, fun c hc c' hc' hagree ↦ hS.2 c (hsub hc) c' (hsub hc') hagree⟩

/-- Coordinate locality `r` is preserved when passing to a subcode `C' ⊆ C`. -/
theorem HasCoordLocality.of_subset {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    {C C' : Finset (CodeSpace q)} {i : ι} {r : ℝ}
    (h : HasCoordLocality q C i r) (hsub : C' ⊆ C) : HasCoordLocality q C' i r := by
  rw [hasCoordLocality_def] at h ⊢; rcases h with ⟨hr, S, hS, hwt⟩
  exact ⟨hr, S, hS.of_subset hsub, hwt⟩

/-- Code locality `r` is preserved when passing to a subcode `C' ⊆ C`. -/
theorem HasLocality.of_subset {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    {C C' : Finset (CodeSpace q)} {r : ℝ}
    (h : HasLocality q C r) (hsub : C' ⊆ C) : HasLocality q C' r := by
  rw [hasLocality_def] at h ⊢; exact ⟨h.1, fun i ↦ (h.2 i).of_subset hsub⟩

/-- Shortening an integer code preserves coordinate locality `r`. -/
theorem hasCoordLocality_shortenCode {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    {C : Finset (CodeSpace q)} {i : ι} {r : ℝ}
    (h : HasCoordLocality q C i r) (I : Finset ι) (a : CodeSpace (fun j : I ↦ q j.1)) :
    HasCoordLocality q (shortenCode C I a) i r := h.of_subset (shortenCode_subset C I a)

/-- Shortening an `r`-LR integer code `C` on `I` and `a` yields `shortenCode C I a` with
locality `r`. -/
theorem hasLocality_shortenCode {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    {C : Finset (CodeSpace q)} {r : ℝ}
    (h : HasLocality q C r) (I : Finset ι) (a : CodeSpace (fun j : I ↦ q j.1)) :
    HasLocality q (shortenCode C I a) r := h.of_subset (shortenCode_subset C I a)

/-- Restricting a helper set `S` for `k ∉ I` in `C` to `{j : ι // j ∉ I}` yields a helper set in
`puncturedShortenCode C I a`. -/
theorem isHelperSet_puncturedShortenCode {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    {C : Finset (CodeSpace q)} {I S : Finset ι} (a : CodeSpace (fun j : I ↦ q j.1))
    (k : {j : ι // j ∉ I}) (hS : IsHelperSet C k.1 S) :
    IsHelperSet (puncturedShortenCode C I a) k
      (Finset.univ.filter (fun j : {j : ι // j ∉ I} ↦ j.1 ∈ S)) := by
  rw [isHelperSet_iff_unique_recovery] at hS ⊢
  refine ⟨by simp [hS.1], fun u hu v hv hagree ↦ ?_⟩
  rcases mem_puncturedShortenCode_iff.mp hu with ⟨c, hc, hca, rfl⟩
  rcases mem_puncturedShortenCode_iff.mp hv with ⟨c', hc', hc'a, rfl⟩
  rw [puncture_apply, puncture_apply]
  refine hS.2 c hc c' hc' (fun j hjS ↦ ?_)
  by_cases hjI : j ∈ I
  · simpa using (congr_fun hca ⟨j, hjI⟩).trans (congr_fun hc'a ⟨j, hjI⟩).symm
  · simpa using hagree ⟨j, hjI⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjS⟩)

/-- Coordinate locality `r` is preserved by `puncturedShortenCode C I a` on coordinates `k ∉ I`. -/
theorem hasCoordLocality_puncturedShortenCode {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    {C : Finset (CodeSpace q)} {I : Finset ι} (a : CodeSpace (fun j : I ↦ q j.1))
    (hq : ∀ j, 1 ≤ q j) (k : {j : ι // j ∉ I}) {r : ℝ} (hk : HasCoordLocality q C k.1 r) :
    HasCoordLocality (fun j : {j : ι // j ∉ I} ↦ q j.1) (puncturedShortenCode C I a) k r := by
  rw [hasCoordLocality_def] at hk ⊢; rcases hk with ⟨hr, S, hS, hwt⟩
  let S' : Finset {j : ι // j ∉ I} := Finset.univ.filter (fun j ↦ j.1 ∈ S)
  refine ⟨hr, S', isHelperSet_puncturedShortenCode a k hS, ?_⟩
  have hle : coordWeight (fun j : {j : ι // j ∉ I} ↦ q j.1) S' ≤ coordWeight q S := by
    rw [coordWeight_def, ← Finset.prod_image (fun _ _ _ _ h ↦ Subtype.ext h), ← coordWeight_def]
    exact coordWeight_mono hq fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩; exact (Finset.mem_filter.mp hj).2
  exact (by exact_mod_cast hle :
    (coordWeight (fun j : {j : ι // j ∉ I} ↦ q j.1) S' : ℝ) ≤ (coordWeight q S : ℝ)).trans hwt

/-- Punctured shortening `puncturedShortenCode C I a` preserves global code locality `r`. -/
theorem hasLocality_puncturedShortenCode {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    {C : Finset (CodeSpace q)} {I : Finset ι} (a : CodeSpace (fun j : I ↦ q j.1))
    (hq : ∀ j, 1 ≤ q j) {r : ℝ} (h : HasLocality q C r) :
    HasLocality (fun j : {j : ι // j ∉ I} ↦ q j.1) (puncturedShortenCode C I a) r := by
  rw [hasLocality_def] at h ⊢
  exact ⟨h.1, fun k ↦ hasCoordLocality_puncturedShortenCode a hq k (h.2 k.1)⟩

/-- The sum of the cardinalities of `shortenCode C S a` over `a ∈ restrictCode S C` is `C.card`. -/
theorem sum_card_shortenCode {ι : Type*} {q : ι → ℕ} (C : Finset (CodeSpace q)) (S : Finset ι) :
    ∑ a ∈ restrictCode S C, (shortenCode C S a).card = C.card := by
  simp_rw [restrictCode_def, shortenCode_def]
  exact (Finset.card_eq_sum_card_image (restrict S) C).symm

/-- Pigeonhole principle for code restriction: for nonempty `C`, some `a ∈ restrictCode S C`
satisfies `C.card ≤ (restrictCode S C).card * (shortenCode C S a).card`. -/
theorem exists_le_card_restrictCode_mul_card_shortenCode {ι : Type*} {q : ι → ℕ}
    {C : Finset (CodeSpace q)} (hC : C.Nonempty) (S : Finset ι) :
    ∃ a ∈ restrictCode S C, C.card ≤ (restrictCode S C).card * (shortenCode C S a).card := by
  rw [restrictCode_def]
  have hsum : ∑ _a ∈ C.image (restrict S), C.card ≤
      ∑ a ∈ C.image (restrict S), (C.image (restrict S)).card * (shortenCode C S a).card := by
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, ← restrictCode_def, sum_card_shortenCode]
  exact Finset.exists_le_of_sum_le (hC.image (restrict S)) hsum

/-- For nonempty `C` and `S`, some `a ∈ restrictCode S C` satisfies
`C.card ≤ (shortenCode C S a).card * coordWeight q S` and the corresponding real lower bound. -/
theorem exists_le_card_shortenCode {ι : Type*} {q : ι → ℕ}
    {C : Finset (CodeSpace q)} (hq : ∀ j, 0 < q j) (hC : C.Nonempty) (S : Finset ι) :
    ∃ a ∈ restrictCode S C,
      C.card ≤ (shortenCode C S a).card * coordWeight q S ∧
        (C.card : ℝ) / (coordWeight q S : ℝ) ≤ ((shortenCode C S a).card : ℝ) := by
  have : ∀ j, NeZero (q j) := fun j ↦ ⟨ne_of_gt (hq j)⟩
  obtain ⟨a, ha, hle⟩ := exists_le_card_restrictCode_mul_card_shortenCode hC S
  have hmul : C.card ≤ (shortenCode C S a).card * coordWeight q S :=
    mul_comm (coordWeight q S) (shortenCode C S a).card ▸
      hle.trans (Nat.mul_le_mul_right _ (card_restrictCode_le_coordWeight S C))
  exact ⟨a, ha, hmul,
    (div_le_iff₀ (by exact_mod_cast coordWeight_pos hq S)).mpr (by exact_mod_cast hmul)⟩

/-- When `S` is a helper set for `i` in nonempty `C`, some `a ∈ restrictCode (S ∪ {i}) C`
satisfies `C.card ≤ (puncturedShortenCode C (S ∪ {i}) a).card * coordWeight q S`. -/
theorem exists_le_card_puncturedShortenCode_of_isHelperSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℕ} {C : Finset (CodeSpace q)} {i : ι} {S : Finset ι}
    (hq : ∀ j, 0 < q j) (hC : C.Nonempty) (hS : IsHelperSet C i S) :
    ∃ a ∈ restrictCode (S ∪ {i}) C,
      C.card ≤ (puncturedShortenCode C (S ∪ {i}) a).card * coordWeight q S ∧
        (C.card : ℝ) / (coordWeight q S : ℝ) ≤
          ((puncturedShortenCode C (S ∪ {i}) a).card : ℝ) := by
  have : ∀ j, NeZero (q j) := fun j ↦ ⟨ne_of_gt (hq j)⟩
  obtain ⟨a, ha, hle⟩ := exists_le_card_restrictCode_mul_card_shortenCode hC (S ∪ {i})
  have hmul : C.card ≤ (puncturedShortenCode C (S ∪ {i}) a).card * coordWeight q S := by
    rw [card_puncturedShortenCode_eq_card_shortenCode, mul_comm]
    exact hle.trans (Nat.mul_le_mul_right _
      (((isHelperSet_iff_restrictCode_card C i S).mp hS).2.symm ▸
        card_restrictCode_le_coordWeight S C))
  exact ⟨a, ha, hmul,
    (div_le_iff₀ (by exact_mod_cast coordWeight_pos hq S)).mpr (by exact_mod_cast hmul)⟩

/-! ### Section 3.1 Theorem 3.2: Singleton-like bound for LRC integer codes -/

private theorem card_restrictCode_union_le {ι : Type*} [DecidableEq ι] {q : ι → ℕ}
    [∀ i, NeZero (q i)] (C : Finset (CodeSpace q)) (B D : Finset ι) :
    (restrictCode (B ∪ D) C).card ≤ (restrictCode B C).card * coordWeight q (D \ B) := by
  let split : CodeSpace (fun j : (B ∪ D : Finset ι) ↦ q j.1) →
      CodeSpace (fun j : B ↦ q j.1) × CodeSpace (fun j : (D \ B : Finset ι) ↦ q j.1) :=
    fun f ↦ (fun j ↦ f ⟨j.1, Finset.mem_union_left _ j.2⟩,
      fun j ↦ f ⟨j.1, Finset.mem_union_right _ (Finset.mem_sdiff.mp j.2).1⟩)
  have hinj : Set.InjOn split (restrictCode (B ∪ D) C : Set _) := fun f₁ _ f₂ _ h ↦ by
    ext ⟨j, hj⟩; by_cases hjB : j ∈ B
    · exact congr_fun (congrArg Prod.fst h) ⟨j, hjB⟩
    · exact congr_fun (congrArg Prod.snd h)
        ⟨j, Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hj).resolve_left hjB, hjB⟩⟩
  have hsub : (restrictCode (B ∪ D) C).image split ⊆ restrictCode B C ×ˢ
      (Finset.univ : Finset (CodeSpace (fun j : (D \ B : Finset ι) ↦ q j.1))) := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨f, hf, rfl⟩
    rcases mem_restrictCode_iff.mp hf with ⟨c, hc, rfl⟩
    exact Finset.mem_product.mpr
      ⟨mem_restrictCode_iff.mpr ⟨c, hc, by dsimp only [split]; ext k; simp⟩, Finset.mem_univ _⟩
  have hamp : Fintype.card (CodeSpace (fun j : (D \ B : Finset ι) ↦ q j.1)) =
      coordWeight q (D \ B) := by
    rw [card_codeSpace, amplitude_def, coordWeight_def, Finset.prod_coe_sort (D \ B) q]
  rw [← Finset.card_image_of_injOn hinj]
  simpa [Finset.card_product, Finset.card_univ, hamp] using Finset.card_le_card hsub

private theorem card_restrictCode_insert_le {ι : Type*} [DecidableEq ι] {q : ι → ℕ}
    [∀ i, NeZero (q i)] (C : Finset (CodeSpace q)) (B : Finset ι) (j : ι) :
    (restrictCode (insert j B) C).card ≤ (restrictCode B C).card * q j := by
  have heq : insert j B = B ∪ {j} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, or_comm]
  have hwt : coordWeight q ({j} \ B) ≤ q j := by
    simpa [coordWeight_singleton] using coordWeight_mono
      (fun k ↦ Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q k))) (Finset.sdiff_subset : {j} \ B ⊆ {j})
  exact (heq ▸ card_restrictCode_union_le C B {j}).trans (Nat.mul_le_mul_left _ hwt)

private theorem card_restrictCode_insert_eq_of_isHelperSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℕ} {C : Finset (CodeSpace q)} {B S : Finset ι} {i : ι}
    (hS : IsHelperSet C i S) (hSB : S ⊆ B) :
    (restrictCode (insert i B) C).card = (restrictCode B C).card := by
  let proj : CodeSpace (fun j : (insert i B : Finset ι) ↦ q j.1) →
      CodeSpace (fun j : B ↦ q j.1) := fun f j ↦ f ⟨j.1, Finset.mem_insert_of_mem j.2⟩
  have himg : restrictCode B C = (restrictCode (insert i B) C).image proj := by
    ext g; simp only [Finset.mem_image, mem_restrictCode_iff]
    refine ⟨fun ⟨c, hc, h⟩ ↦ ⟨restrict (insert i B) c, ⟨c, hc, rfl⟩, ?_⟩,
      fun ⟨_, ⟨c, hc, rfl⟩, h⟩ ↦ ⟨c, hc, ?_⟩⟩
    · ext ⟨j, hj⟩; simp only [proj]; simpa only [restrict_apply] using congr_fun h ⟨j, hj⟩
    · ext ⟨j, hj⟩; simpa only [proj, restrict_apply] using congr_fun h ⟨j, hj⟩
  rw [himg, Finset.card_image_of_injOn]
  rintro u hu v hv hproj
  rcases mem_restrictCode_iff.mp (Finset.mem_coe.mp hu) with ⟨c, hc, rfl⟩
  rcases mem_restrictCode_iff.mp (Finset.mem_coe.mp hv) with ⟨c', hc', rfl⟩
  have hB : ∀ j ∈ B, c j = c' j := fun j hj ↦ by
    simpa only [proj, restrict_apply] using congr_fun hproj ⟨j, hj⟩
  have hi : c i = c' i :=
    ((isHelperSet_iff_unique_recovery C i S).mp hS).2 c hc c' hc' (fun j hj ↦ hB j (hSB hj))
  ext ⟨j, hj⟩; simp only [restrict_apply]
  rcases Finset.mem_insert.mp hj with rfl | hjB <;> [exact hi; exact hB j hjB]

private theorem ne_univ_of_card_restrictCode_lt {ι : Type*} [Fintype ι]
    {q : ι → ℕ} {C : Finset (CodeSpace q)} {A : Finset ι}
    (hA : (restrictCode A C).card < C.card) : A ≠ Finset.univ := by
  rintro rfl; rw [restrictCode_def] at hA
  exact ne_of_lt hA (Finset.card_image_of_injOn fun _ _ _ _ h ↦
    funext fun i ↦ by simpa only [restrict_apply] using congr_fun h ⟨i, Finset.mem_univ i⟩)

private theorem exists_step_subset_of_card_restrictCode_ge {ι : Type*} [DecidableEq ι]
    {q : ι → ℕ} {C : Finset (CodeSpace q)} (A D : Finset ι)
    (hA : (restrictCode A C).card < C.card) (hAD : C.card ≤ (restrictCode (A ∪ D) C).card) :
    ∃ T ⊆ D, ∃ j ∈ D, j ∉ T ∧ (restrictCode (A ∪ T) C).card < C.card ∧
      C.card ≤ (restrictCode (insert j (A ∪ T)) C).card := by
  induction D using Finset.induction_on with
  | empty => rw [Finset.union_empty] at hAD; exact (not_le_of_gt hA hAD).elim
  | insert j D' hjD' ih =>
    by_cases hAD' : C.card ≤ (restrictCode (A ∪ D') C).card
    · obtain ⟨T, hTD', j_star, hj_starD', hj_starT, hlt, hge⟩ := ih hAD'
      exact ⟨T, hTD'.trans (Finset.subset_insert j D'), j_star,
        Finset.mem_insert_of_mem hj_starD', hj_starT, hlt, hge⟩
    · exact ⟨D', Finset.subset_insert j D', j, Finset.mem_insert_self j D', hjD',
        Nat.lt_of_not_le hAD', Finset.union_insert j A D' ▸ hAD⟩

private theorem exists_lrc_factors_from {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℕ} {C : Finset (CodeSpace q)} {r : ℝ}
    (hq : ∀ i, 2 ≤ q i) (hr : HasLocality q C r) (k : ℕ) (A P : Finset ι) (W : ℕ)
    (hk : Fintype.card ι - A.card ≤ k) (hPA : P ⊆ A) (hA_lt : (restrictCode A C).card < C.card)
    (hA_le_W : (restrictCode A C).card ≤ W) (hW_eq : W * coordWeight q P = coordWeight q A)
    (hW_rpow : (W : ℝ) ≤ (coordWeight q P : ℝ) ^ r) :
    ∃ (U V : ℕ) (i_t j_star : ι),
      0 < U ∧ 0 < V ∧ minDist q C * (V * U) ≤ amplitude q ∧
      C.card ≤ V * q j_star ∧ (C.card : ℝ) ≤ ((U : ℝ) * (q i_t : ℝ)) ^ r := by
  have hq1 : ∀ i, 1 ≤ q i := fun i ↦ (by decide : 1 ≤ 2).trans (hq i)
  have hq0 : ∀ i, 0 < q i := fun i ↦ lt_of_lt_of_le (by decide : 0 < 2) (hq i)
  have : ∀ i, NeZero (q i) := fun i ↦ ⟨ne_of_gt (hq0 i)⟩
  induction k generalizing A P W with
  | zero =>
    have hcard := le_antisymm A.card_le_univ (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hk))
    exact (ne_univ_of_card_restrictCode_lt hA_lt (Finset.eq_univ_of_card A hcard)).elim
  | succ k ih =>
    obtain ⟨i_t, hi_t_sdiff⟩ := Finset.nonempty_iff_ne_empty.mpr fun h ↦
      ne_univ_of_card_restrictCode_lt hA_lt (Finset.eq_univ_of_forall fun x ↦
        Finset.sdiff_eq_empty_iff_subset.mp h (Finset.mem_univ x))
    have hi_tA : i_t ∉ A := (Finset.mem_sdiff.mp hi_t_sdiff).2
    rcases ((hasCoordLocality_def q C i_t r).mp
      (((hasLocality_def q C r).mp hr).2 i_t)).2 with ⟨S_t, hS_t, hwt_S_t⟩
    by_cases hcase : (restrictCode (A ∪ S_t) C).card < C.card
    · let A' := insert i_t (A ∪ S_t)
      let P' := insert i_t P
      let W' := W * coordWeight q (S_t \ A)
      have hi_t_AS : i_t ∉ A ∪ S_t :=
        Finset.notMem_union.mpr ⟨hi_tA, ((isHelperSet_def C i_t S_t).mp hS_t).1⟩
      have hi_t_P : i_t ∉ P := fun h ↦ hi_tA (hPA h)
      have hk' : Fintype.card ι - A'.card ≤ k := by
        have hssub : A ⊂ A' :=
          (Finset.subset_union_left.trans (Finset.subset_insert i_t _)).ssubset_of_ne
            (fun hEq ↦ hi_tA (hEq ▸ Finset.mem_insert_self i_t (A ∪ S_t)))
        have := Finset.card_lt_card hssub; have := A'.card_le_univ; omega
      have hA'_eq : (restrictCode A' C).card = (restrictCode (A ∪ S_t) C).card :=
        card_restrictCode_insert_eq_of_isHelperSet hS_t Finset.subset_union_right
      have hW'_eq : W' * coordWeight q P' = coordWeight q A' := by
        rw [coordWeight_insert q hi_t_AS, coordWeight_insert q hi_t_P,
          ← Finset.union_sdiff_self_eq_union,
          coordWeight_union_disjoint q Finset.disjoint_sdiff, ← hW_eq]
        dsimp only [W']; ring
      have hW'_rpow : (W' : ℝ) ≤ (coordWeight q P' : ℝ) ^ r := by
        rw [coordWeight_insert q hi_t_P, mul_comm (q i_t) (coordWeight q P)]
        dsimp only [W']; push_cast
        rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        exact mul_le_mul hW_rpow ((by exact_mod_cast coordWeight_mono hq1 Finset.sdiff_subset :
          (coordWeight q (S_t \ A) : ℝ) ≤ (coordWeight q S_t : ℝ)).trans hwt_S_t)
          (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      exact ih A' P' W' hk' (Finset.insert_subset_insert i_t (hPA.trans Finset.subset_union_left))
        (hA'_eq.symm ▸ hcase)
        (hA'_eq ▸ (card_restrictCode_union_le C A S_t).trans (Nat.mul_le_mul_right _ hA_le_W))
        hW'_eq hW'_rpow
    · obtain ⟨T, hT_sub, j_star, hj_mem, hj_not_T, hAT_lt, hATj_ge⟩ :=
        exists_step_subset_of_card_restrictCode_ge A (S_t \ A) hA_lt
          (by rw [Finset.union_sdiff_self_eq_union]; exact Nat.le_of_not_lt hcase)
      let U := coordWeight q P
      let V := W * coordWeight q T
      have hW_pos : 0 < W := Nat.pos_of_ne_zero fun hW0 ↦
        ne_of_gt (coordWeight_pos hq0 A) (by rw [← hW_eq, hW0, zero_mul])
      have hdisj : Disjoint A T := Finset.disjoint_of_subset_right hT_sub Finset.disjoint_sdiff
      have hmin_mul : minDist q C * (V * U) ≤ amplitude q :=
        (by rw [coordWeight_union_disjoint q hdisj, ← hW_eq]; dsimp only [U, V]; ring :
          coordWeight q (A ∪ T) = V * U) ▸ (Nat.mul_le_mul_right _
            (minDist_le_coordWeight_compl_of_card_restrictCode_lt hq1 hAT_lt)).trans_eq
              (coordWeight_compl_mul q (A ∪ T))
      have hC_le_Vq : C.card ≤ V * q j_star :=
        hATj_ge.trans ((card_restrictCode_insert_le C (A ∪ T) j_star).trans
          (Nat.mul_le_mul_right _ (((Finset.sdiff_eq_self_of_disjoint hdisj.symm) ▸
            card_restrictCode_union_le C A T).trans (Nat.mul_le_mul_right _ hA_le_W))))
      have hC_le_rpow : (C.card : ℝ) ≤ ((U : ℝ) * (q i_t : ℝ)) ^ r := by
        have hC_WSt : C.card ≤ W * coordWeight q S_t := hC_le_Vq.trans
          ((by dsimp only [V]; ring : V * q j_star = W * (coordWeight q T * q j_star)).le.trans
            (Nat.mul_le_mul_left _ (mul_comm (q j_star) (coordWeight q T) ▸
              coordWeight_insert q hj_not_T ▸ coordWeight_mono hq1
                (Finset.insert_subset (Finset.mem_sdiff.mp hj_mem).1
                  (hT_sub.trans Finset.sdiff_subset)))))
        rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        exact (by exact_mod_cast hC_WSt :
          (C.card : ℝ) ≤ (W : ℝ) * (coordWeight q S_t : ℝ)).trans (mul_le_mul hW_rpow hwt_S_t
            (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      exact ⟨U, V, i_t, j_star, coordWeight_pos hq0 P, Nat.mul_pos hW_pos (coordWeight_pos hq0 T),
        hmin_mul, hC_le_Vq, hC_le_rpow⟩

private theorem exists_lrc_factors {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℕ} {C : Finset (CodeSpace q)} {r : ℝ}
    (hq : ∀ i, 2 ≤ q i) (hC : 2 ≤ C.card) (hr : HasLocality q C r) :
    ∃ (U V : ℕ) (i_t j_star : ι),
      0 < U ∧ 0 < V ∧ minDist q C * (V * U) ≤ amplitude q ∧
      C.card ≤ V * q j_star ∧ (C.card : ℝ) ≤ ((U : ℝ) * (q i_t : ℝ)) ^ r := by
  have : ∀ i, NeZero (q i) := fun i ↦ ⟨ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (hq i))⟩
  have h0_le : (restrictCode (∅ : Finset ι) C).card ≤ 1 := by
    simpa [coordWeight_empty] using card_restrictCode_le_coordWeight (∅ : Finset ι) C
  exact exists_lrc_factors_from hq hr (Fintype.card ι) ∅ ∅ 1 le_rfl (Finset.Subset.refl _)
    (lt_of_le_of_lt h0_le hC) h0_le (by simp) (by simp)

private theorem one_le_max_modulus {ι : Type*} [Fintype ι] [Nonempty ι] {q : ι → ℕ}
    (hq : ∀ i, 2 ≤ q i) : 1 ≤ Finset.univ.sup' Finset.univ_nonempty q := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (by decide : 1 ≤ 2).trans ((hq i₀).trans (Finset.le_sup' q (Finset.mem_univ i₀)))

/-- Squared-$q_{\max}$ Singleton-like bound for locally recoverable integer codes:
$D(\mathcal{C}) \le N \cdot q_{\max}^2 / K^{1 + 1/r}$. -/
theorem lrc_singleton_bound_sq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {q : ι → ℕ} {C : Finset (CodeSpace q)} {r : ℝ}
    (hq : ∀ i, 2 ≤ q i) (hC : 2 ≤ C.card) (hr : HasLocality q C r) :
    (minDist q C : ℝ) ≤
      (amplitude q : ℝ) * ((Finset.univ.sup' Finset.univ_nonempty q : ℕ) : ℝ) ^ (2 : ℝ) /
        (C.card : ℝ) ^ (1 + 1 / r) := by
  obtain ⟨U, V, i_t, j_star, hU_pos, _, hmin_mul, hC_le_Vq, hC_le_rpow⟩ :=
    exists_lrc_factors hq hC hr
  let q_max : ℕ := Finset.univ.sup' Finset.univ_nonempty q
  have hpos_r : 0 < r := ((hasLocality_def q C r).mp hr).1
  have hpos_K : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast (by omega : 0 < C.card)
  have hpos_U : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU_pos
  have hK_le_Vqmax : (C.card : ℝ) ≤ (V : ℝ) * (q_max : ℝ) :=
    (by exact_mod_cast hC_le_Vq : (C.card : ℝ) ≤ (V : ℝ) * (q j_star : ℝ)).trans
      (mul_le_mul_of_nonneg_left
        (by exact_mod_cast Finset.le_sup' q (Finset.mem_univ j_star)) (Nat.cast_nonneg _))
  have hK_rpow_le_Uqmax : (C.card : ℝ) ^ (1 / r) ≤ (U : ℝ) * (q_max : ℝ) :=
    (Real.rpow_le_rpow (le_of_lt hpos_K) (hC_le_rpow.trans (Real.rpow_le_rpow
      (mul_nonneg (le_of_lt hpos_U) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.le_sup' q (Finset.mem_univ i_t) :
        (q i_t : ℝ) ≤ (q_max : ℝ)) (le_of_lt hpos_U)) (le_of_lt hpos_r)))
      (by positivity)).trans_eq (by
        rw [← Real.rpow_mul (mul_nonneg (le_of_lt hpos_U) (Nat.cast_nonneg _)),
          mul_one_div_cancel (ne_of_gt hpos_r), Real.rpow_one])
  have hK_prod : (C.card : ℝ) ^ (1 + 1 / r) ≤ ((V : ℝ) * (U : ℝ)) * (q_max : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_add hpos_K, Real.rpow_one, Real.rpow_two]
    exact (mul_le_mul hK_le_Vqmax hK_rpow_le_Uqmax (by positivity) (by positivity)).trans_eq
      (by ring)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hpos_K _)]
  exact (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hK_prod (Nat.cast_nonneg _) :
    (minDist q C : ℝ) * (C.card : ℝ) ^ (1 + 1 / r) ≤
      ((minDist q C : ℝ) * ((V : ℝ) * (U : ℝ))) * (q_max : ℝ) ^ (2 : ℝ)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hmin_mul)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Ratio-power Singleton-like bound for locally recoverable integer codes:
$D(\mathcal{C}) \le N \cdot q_{\max}^{1 - 1/r} \cdot (q_{\max} / K)^{1 + 1/r}$. -/
theorem lrc_singleton_bound_rpow {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {q : ι → ℕ} {C : Finset (CodeSpace q)} {r : ℝ}
    (hq : ∀ i, 2 ≤ q i) (hC : 2 ≤ C.card) (hr : HasLocality q C r) :
    (minDist q C : ℝ) ≤
      (amplitude q : ℝ) *
        ((Finset.univ.sup' Finset.univ_nonempty q : ℕ) : ℝ) ^ (1 - 1 / r) *
        (((Finset.univ.sup' Finset.univ_nonempty q : ℕ) : ℝ) / (C.card : ℝ)) ^ (1 + 1 / r) := by
  let q_max : ℕ := Finset.univ.sup' Finset.univ_nonempty q
  have hqmax_pos : (0 : ℝ) < (q_max : ℝ) := by exact_mod_cast one_le_max_modulus hq
  have hEq : (amplitude q : ℝ) * (q_max : ℝ) ^ (2 : ℝ) / (C.card : ℝ) ^ (1 + 1 / r) =
      (amplitude q : ℝ) * (q_max : ℝ) ^ (1 - 1 / r) *
        ((q_max : ℝ) / (C.card : ℝ)) ^ (1 + 1 / r) := by
    rw [Real.div_rpow (le_of_lt hqmax_pos) (Nat.cast_nonneg _), mul_div_assoc',
      mul_assoc (amplitude q : ℝ), ← Real.rpow_add hqmax_pos,
      (by ring : (1 - 1 / r) + (1 + 1 / r) = (2 : ℝ)), mul_div_assoc]
  exact hEq ▸ lrc_singleton_bound_sq hq hC hr

/-- Singleton-like bound for locally recoverable integer codes with the Singleton $q_{\max}$
factor: $D(\mathcal{C}) \le N \cdot q_{\max} \cdot (q_{\max} / K)^{1 + 1/r}$. -/
theorem lrc_singleton_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {q : ι → ℕ} {C : Finset (CodeSpace q)} {r : ℝ}
    (hq : ∀ i, 2 ≤ q i) (hC : 2 ≤ C.card) (hr : HasLocality q C r) :
    (minDist q C : ℝ) ≤
      (amplitude q : ℝ) * ((Finset.univ.sup' Finset.univ_nonempty q : ℕ) : ℝ) *
        (((Finset.univ.sup' Finset.univ_nonempty q : ℕ) : ℝ) / (C.card : ℝ)) ^ (1 + 1 / r) := by
  let q_max : ℕ := Finset.univ.sup' Finset.univ_nonempty q
  have hqmax_ge1 : (1 : ℝ) ≤ (q_max : ℝ) := by exact_mod_cast one_le_max_modulus hq
  have hpos_r : 0 < r := ((hasLocality_def q C r).mp hr).1
  have hrpow_le : (q_max : ℝ) ^ (1 - 1 / r) ≤ (q_max : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hqmax_ge1 (sub_le_self 1 (by positivity))
  exact (lrc_singleton_bound_rpow hq hC hr).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg _))
      (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _))

/-- Whenever $K < q_{\max}$, the strict inequality
$D(\mathcal{C}) < N \cdot (q_{\max} / K)^{1 + 1/r}$ holds for $K \ge 2$ and $r > 0$. -/
theorem lrc_singleton_bound_lt_of_card_lt_max {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ι → ℕ} {C : Finset (CodeSpace q)} {r : ℝ}
    (hq : ∀ i, 2 ≤ q i) (hC : 2 ≤ C.card) (hr : 0 < r)
    (hlt : C.card < Finset.univ.sup' Finset.univ_nonempty q) :
    (minDist q C : ℝ) <
      (amplitude q : ℝ) *
        (((Finset.univ.sup' Finset.univ_nonempty q : ℕ) : ℝ) / (C.card : ℝ)) ^ (1 + 1 / r) := by
  have hdiv_gt1 : 1 < ((Finset.univ.sup' Finset.univ_nonempty q : ℕ) : ℝ) / (C.card : ℝ) :=
    (one_lt_div (by exact_mod_cast (by omega : 0 < C.card))).mpr (by exact_mod_cast hlt)
  have hrpow_gt1 := Real.one_lt_rpow hdiv_gt1 (by positivity : 0 < 1 + 1 / r)
  have hamp_pos : (0 : ℝ) < (amplitude q : ℝ) := by
    exact_mod_cast amplitude_pos (fun i ↦ lt_of_lt_of_le (by decide : 0 < 2) (hq i))
  exact (by exact_mod_cast minDist_le_amplitude hC (fun i ↦ (by decide : 1 ≤ 2).trans (hq i)) :
    (minDist q C : ℝ) ≤ (amplitude q : ℝ)).trans_lt
      (by simpa using mul_lt_mul_of_pos_left hrpow_gt1 hamp_pos)

/-- Whenever an integer code `C` of cardinality $K \ge 2$ with moduli $q_i \ge 2$ has code
locality $0 < r \le 1$, the non-strict inequality
$D(\mathcal{C}) \le N \cdot (q_{\max} / K)^{1 + 1/r}$ holds. -/
theorem lrc_singleton_bound_of_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {q : ι → ℕ} {C : Finset (CodeSpace q)} {r : ℝ}
    (hq : ∀ i, 2 ≤ q i) (hC : 2 ≤ C.card) (hr : HasLocality q C r) (hr1 : r ≤ 1) :
    (minDist q C : ℝ) ≤
      (amplitude q : ℝ) *
        (((Finset.univ.sup' Finset.univ_nonempty q : ℕ) : ℝ) / (C.card : ℝ)) ^ (1 + 1 / r) := by
  let q_max : ℕ := Finset.univ.sup' Finset.univ_nonempty q
  have hqmax_ge1 : (1 : ℝ) ≤ (q_max : ℝ) := by exact_mod_cast one_le_max_modulus hq
  have hpos_r : 0 < r := ((hasLocality_def q C r).mp hr).1
  have hrpow_le : (q_max : ℝ) ^ (1 - 1 / r) ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hqmax_ge1 (sub_nonpos.mpr ((one_le_div hpos_r).mpr hr1))
  have hmul : (amplitude q : ℝ) * (q_max : ℝ) ^ (1 - 1 / r) ≤ (amplitude q : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg _)
  exact (lrc_singleton_bound_rpow hq hC hr).trans
    (mul_le_mul_of_nonneg_right hmul
      (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _))

/-! ### Counterexample to the literal strict inequality in Theorem 3.2 when $K \ge q_{\max}$ -/

/-- Pairwise-coprime moduli $\mathbf{q} = (11, 12, 13)$ refuting Eq. `(1)` when $K \ge q_{\max}$. -/
def lrcCounterexampleModuli : Fin 3 → ℕ := ![11, 12, 13]

theorem lrcCounterexampleModuli_def : lrcCounterexampleModuli = ![11, 12, 13] := by rfl

/-- The Chinese Remainder code $\mathrm{CR}((11, 12, 13), 132)$ with $N = 1716$, $K = 132$,
$D = 132$, and $r = 3$. -/
def lrcCounterexampleCode : Finset (CodeSpace lrcCounterexampleModuli) :=
  chineseRemainderCode lrcCounterexampleModuli 132

theorem lrcCounterexampleCode_def :
    lrcCounterexampleCode = chineseRemainderCode lrcCounterexampleModuli 132 := by rfl

/-- Every modulus in `lrcCounterexampleModuli` is at least $2$. -/
theorem two_le_lrcCounterexampleModuli (i : Fin 3) : 2 ≤ lrcCounterexampleModuli i := by
  fin_cases i <;> decide

/-- The moduli `lrcCounterexampleModuli = ![11, 12, 13]` are pairwise coprime. -/
theorem pairwise_coprime_lrcCounterexampleModuli :
    Pairwise (Nat.Coprime on lrcCounterexampleModuli) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide

/-- The amplitude of `lrcCounterexampleModuli` is $1716$. -/
theorem amplitude_lrcCounterexampleModuli : amplitude lrcCounterexampleModuli = 1716 := by
  rw [amplitude_def, Fin.prod_univ_three]; rfl

/-- The maximum modulus of `lrcCounterexampleModuli` is $13$. -/
theorem max_lrcCounterexampleModuli :
    Finset.univ.sup' Finset.univ_nonempty lrcCounterexampleModuli = 13 := by decide

/-- The cardinality of `lrcCounterexampleCode` is $132$. -/
theorem card_lrcCounterexampleCode : lrcCounterexampleCode.card = 132 := by
  rw [lrcCounterexampleCode_def]
  refine card_chineseRemainderCode pairwise_coprime_lrcCounterexampleModuli ?_
  rw [amplitude_lrcCounterexampleModuli]; decide

private theorem le_coordWeight_compl_singleton_lrcCounterexampleModuli (i : Fin 3) :
    132 ≤ coordWeight lrcCounterexampleModuli ({i}ᶜ : Finset (Fin 3)) := by
  rw [coordWeight_def, lrcCounterexampleModuli_def]; fin_cases i <;> decide

/-- `lrcCounterexampleCode` is a non-degenerate integer code. -/
theorem isNondegenerate_lrcCounterexampleCode : IsNondegenerate lrcCounterexampleCode := by
  rw [isNondegenerate_def, lrcCounterexampleCode_def]
  exact fun i ↦ isInformationSet_chineseRemainderCode_of_le_coordWeight
    pairwise_coprime_lrcCounterexampleModuli
    (le_coordWeight_compl_singleton_lrcCounterexampleModuli i)

/-- `lrcCounterexampleCode` has code locality $r = 3$. -/
theorem hasLocality_lrcCounterexampleCode :
    HasLocality lrcCounterexampleModuli lrcCounterexampleCode 3 := by
  rw [hasLocality_def]; refine ⟨by norm_num, fun i ↦ ?_⟩; rw [hasCoordLocality_def]
  refine ⟨by norm_num, {i}ᶜ,
    isNondegenerate_lrcCounterexampleCode.isHelperSet_compl_singleton i, ?_⟩
  have hwt : coordWeight lrcCounterexampleModuli ({i}ᶜ : Finset (Fin 3)) ≤
      (lrcCounterexampleModuli i) ^ 3 := by
    rw [coordWeight_def, lrcCounterexampleModuli_def]; fin_cases i <;> decide
  exact (by exact_mod_cast hwt :
    (coordWeight lrcCounterexampleModuli ({i}ᶜ : Finset (Fin 3)) : ℝ) ≤
      ((lrcCounterexampleModuli i ^ 3 : ℕ) : ℝ)).trans_eq
        (by push_cast; exact (Real.rpow_natCast (lrcCounterexampleModuli i : ℝ) 3).symm)

/-- The minimum weighted distance of `lrcCounterexampleCode` is $132$. -/
theorem minDist_lrcCounterexampleCode :
    minDist lrcCounterexampleModuli lrcCounterexampleCode = 132 := by
  rw [lrcCounterexampleCode_def, minDist_chineseRemainderCode two_le_lrcCounterexampleModuli
    pairwise_coprime_lrcCounterexampleModuli (by decide : 2 ≤ 132)
    (by rw [amplitude_lrcCounterexampleModuli]; decide)]
  have h01 : coordWeight lrcCounterexampleModuli ({0, 1} : Finset (Fin 3)) = 132 := by
    rw [coordWeight_def, lrcCounterexampleModuli_def]; decide
  have hmem : 132 ∈ { w : ℕ | ∃ I : Finset (Fin 3),
      (amplitude lrcCounterexampleModuli : ℝ) / ((132 : ℕ) : ℝ) <
        (coordWeight lrcCounterexampleModuli I : ℝ) ∧ coordWeight lrcCounterexampleModuli I = w } :=
    ⟨{0, 1}, by rw [amplitude_lrcCounterexampleModuli, h01]; norm_num, h01⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨132, hmem⟩ ?_)
  rintro w ⟨I, hIgt, rfl⟩; rw [amplitude_lrcCounterexampleModuli] at hIgt
  have h13 : 13 < coordWeight lrcCounterexampleModuli I := by
    exact_mod_cast (by linarith : (13 : ℝ) < (coordWeight lrcCounterexampleModuli I : ℝ))
  rw [coordWeight_def, lrcCounterexampleModuli_def] at h13 ⊢
  exact (by decide : ∀ J : Finset (Fin 3), 13 < ∏ j ∈ J, (![11, 12, 13] : Fin 3 → ℕ) j →
    132 ≤ ∏ j ∈ J, (![11, 12, 13] : Fin 3 → ℕ) j) I h13

/-- For `lrcCounterexampleCode`,
$N (q_{\max} / K)^{1 + 1/r} = 1716 \cdot (13 / 132)^{4/3} < 132$. -/
theorem not_lt_lrc_bound_counterexample :
    (amplitude lrcCounterexampleModuli : ℝ) *
      (((Finset.univ.sup' Finset.univ_nonempty lrcCounterexampleModuli : ℕ) : ℝ) /
        (lrcCounterexampleCode.card : ℝ)) ^ (1 + 1 / (3 : ℝ)) <
      (minDist lrcCounterexampleModuli lrcCounterexampleCode : ℝ) := by
  rw [amplitude_lrcCounterexampleModuli, max_lrcCounterexampleModuli,
    card_lrcCounterexampleCode, minDist_lrcCounterexampleCode]
  push_cast
  have hpow3 : (((13 : ℝ) / 132) ^ (1 + 1 / (3 : ℝ))) ^ (3 : ℝ) < ((1 : ℝ) / 13) ^ (3 : ℝ) := by
    rw [← Real.rpow_mul (by positivity), (by ring : (1 + 1 / (3 : ℝ)) * 3 = (4 : ℝ))]; norm_num
  have hlt : ((13 : ℝ) / 132) ^ (1 + 1 / (3 : ℝ)) < (1 : ℝ) / 13 := lt_of_not_ge fun hge ↦
    not_le_of_gt hpow3 (Real.rpow_le_rpow (by positivity) hge (by positivity))
  linarith

/-- Bundled disproof of the literal strict inequality in Theorem 3.2 (line 559) when
$K \ge q_{\max}$ and non-vacuity witness for `lrc_singleton_bound_sq` and `lrc_singleton_bound`:
`lrcCounterexampleCode` over `lrcCounterexampleModuli = ![11, 12, 13]` satisfies all standing and
local hypotheses ($q_i \ge 2$, pairwise coprimality, $K = 132 \ge 2$, non-degeneracy, code locality
$r = 3$, $N = 1716$, $D = 132$, $q_{\max} = 13$), while
$1716 \cdot (13 / 132)^{1 + 1/3} < 132$. -/
theorem lrc_singleton_bound_literal_counterexample :
    let q := lrcCounterexampleModuli
    let C := lrcCounterexampleCode
    let q_max := Finset.univ.sup' Finset.univ_nonempty q
    (∀ i, 2 ≤ q i) ∧ Pairwise (Nat.Coprime on q) ∧
      2 ≤ C.card ∧ IsNondegenerate C ∧ HasLocality q C 3 ∧
      amplitude q = 1716 ∧ C.card = 132 ∧ minDist q C = 132 ∧ q_max = 13 ∧
      (amplitude q : ℝ) * ((q_max : ℝ) / (C.card : ℝ)) ^ (1 + 1 / (3 : ℝ)) <
        (minDist q C : ℝ) := by
  dsimp only
  refine ⟨two_le_lrcCounterexampleModuli, pairwise_coprime_lrcCounterexampleModuli, ?_,
    isNondegenerate_lrcCounterexampleCode, hasLocality_lrcCounterexampleCode,
    amplitude_lrcCounterexampleModuli, card_lrcCounterexampleCode,
    minDist_lrcCounterexampleCode, max_lrcCounterexampleModuli,
    not_lt_lrc_bound_counterexample⟩
  rw [card_lrcCounterexampleCode]; decide

end Papers.arxiv_2604_26756
