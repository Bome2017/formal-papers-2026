module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay Kumar, Rajiv Kumar, Paramhans
   Kushwaha, "The Waldschmidt constant of square-free principal Borel ideals", arXiv:2609.32524,
   https://arxiv.org/abs/2609.32524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32524.LowerBound

/-!
# Square-Free Borel Ideals and Square-Free Lex-Segment Ideals

Formalization of Section 6 (`sfBorel.tex:404-447`): componentwise join and meet over finite sets
(`sfFinsetSup`, `sfFinsetInf`), Theorem `thm: upper and lower bound of Borel ideals`
(`waldschmidtConstant_sfBorelIdeal_sandwich`), Waldschmidt constants of initial and tail segments,
and Theorem `thm: the Waldschmidt constant of lex ideals`
(`sfLexIdeal_waldschmidtConstant_upper`, `sfLexIdeal_waldschmidtConstant_lower_of_ge`,
`sfLexIdeal_waldschmidtConstant_lower_of_lt`, `sfLexIdeal_waldschmidtConstant_eq_of_ge_pred`).
All results use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_32524

open MvPolynomial

/-! ### 1. Componentwise join/meet and `thm: upper and lower bound of Borel ideals` -/

section BorelJoinMeet

private lemma orderEmbOfFin_eq_of_eq {n k₁ k₂ : ℕ} (s₁ s₂ : Finset (Fin n))
    (hs : s₁ = s₂) (h₁ : s₁.card = k₁) (h₂ : s₂.card = k₂)
    {i₁ : Fin k₁} {i₂ : Fin k₂} (hi : i₁.1 = i₂.1) :
    s₁.orderEmbOfFin h₁ i₁ = s₂.orderEmbOfFin h₂ i₂ := by
  subst hs h₁ h₂; exact congrArg (s₁.orderEmbOfFin rfl) (Fin.ext hi)

/-- Componentwise join `m_1 ∨ ... ∨ m_t` of a nonempty finite set `T` of equal-cardinality
subsets `σ : Finset (Fin n)` (`sfBorel.tex:408-411`). -/
def sfFinsetSup {n s : ℕ} (T : Finset (Finset (Fin n))) (hT : T.Nonempty)
    (hcard : ∀ σ ∈ T, σ.card = s) : Finset (Fin n) :=
  Finset.univ.image fun j : Fin s ↦
    T.attach.sup' (Finset.attach_nonempty_iff.mpr hT)
      fun σ ↦ σ.1.orderEmbOfFin (hcard σ.1 σ.2) j

/-- Definitional unfolding of `sfFinsetSup`. -/
lemma sfFinsetSup_def {n s : ℕ} (T : Finset (Finset (Fin n))) (hT : T.Nonempty)
    (hcard : ∀ σ ∈ T, σ.card = s) :
    sfFinsetSup T hT hcard = Finset.univ.image fun j : Fin s ↦
      T.attach.sup' (Finset.attach_nonempty_iff.mpr hT)
        fun σ ↦ σ.1.orderEmbOfFin (hcard σ.1 σ.2) j := by
  rfl

/-- Componentwise meet `m_1 ∧ ... ∧ m_t` of a nonempty finite set `T` of equal-cardinality
subsets `σ : Finset (Fin n)` (`sfBorel.tex:408-411`). -/
def sfFinsetInf {n s : ℕ} (T : Finset (Finset (Fin n))) (hT : T.Nonempty)
    (hcard : ∀ σ ∈ T, σ.card = s) : Finset (Fin n) :=
  Finset.univ.image fun j : Fin s ↦
    T.attach.inf' (Finset.attach_nonempty_iff.mpr hT)
      fun σ ↦ σ.1.orderEmbOfFin (hcard σ.1 σ.2) j

/-- Definitional unfolding of `sfFinsetInf`. -/
lemma sfFinsetInf_def {n s : ℕ} (T : Finset (Finset (Fin n))) (hT : T.Nonempty)
    (hcard : ∀ σ ∈ T, σ.card = s) :
    sfFinsetInf T hT hcard = Finset.univ.image fun j : Fin s ↦
      T.attach.inf' (Finset.attach_nonempty_iff.mpr hT)
        fun σ ↦ σ.1.orderEmbOfFin (hcard σ.1 σ.2) j := by
  rfl

private lemma strictMono_sfFinsetSupFn {n s : ℕ} (T : Finset (Finset (Fin n)))
    (hT : T.Nonempty) (hcard : ∀ σ ∈ T, σ.card = s) :
    StrictMono fun j : Fin s ↦ T.attach.sup' (Finset.attach_nonempty_iff.mpr hT)
      fun σ ↦ σ.1.orderEmbOfFin (hcard σ.1 σ.2) j := fun _ j₂ hj ↦ by
  rw [Finset.sup'_lt_iff]
  intro σ hσ
  exact ((σ.1.orderEmbOfFin (hcard σ.1 σ.2)).strictMono hj).trans_le
    (Finset.le_sup' (fun τ : {x // x ∈ T} ↦ τ.1.orderEmbOfFin (hcard τ.1 τ.2) j₂) hσ)

private lemma strictMono_sfFinsetInfFn {n s : ℕ} (T : Finset (Finset (Fin n)))
    (hT : T.Nonempty) (hcard : ∀ σ ∈ T, σ.card = s) :
    StrictMono fun j : Fin s ↦ T.attach.inf' (Finset.attach_nonempty_iff.mpr hT)
      fun σ ↦ σ.1.orderEmbOfFin (hcard σ.1 σ.2) j := fun j₁ _ hj ↦ by
  rw [Finset.lt_inf'_iff]
  intro σ hσ
  exact (Finset.inf'_le (fun τ : {x // x ∈ T} ↦ τ.1.orderEmbOfFin (hcard τ.1 τ.2) j₁)
    hσ).trans_lt ((σ.1.orderEmbOfFin (hcard σ.1 σ.2)).strictMono hj)

/-- Cardinality of `sfFinsetSup T hT hcard`. -/
@[simp] theorem sfFinsetSup_card {n s : ℕ} (T : Finset (Finset (Fin n))) (hT : T.Nonempty)
    (hcard : ∀ σ ∈ T, σ.card = s) : (sfFinsetSup T hT hcard).card = s := by
  rw [sfFinsetSup_def, Finset.card_image_of_injective _
    (strictMono_sfFinsetSupFn T hT hcard).injective, Finset.card_univ, Fintype.card_fin]

/-- Cardinality of `sfFinsetInf T hT hcard`. -/
@[simp] theorem sfFinsetInf_card {n s : ℕ} (T : Finset (Finset (Fin n))) (hT : T.Nonempty)
    (hcard : ∀ σ ∈ T, σ.card = s) : (sfFinsetInf T hT hcard).card = s := by
  rw [sfFinsetInf_def, Finset.card_image_of_injective _
    (strictMono_sfFinsetInfFn T hT hcard).injective, Finset.card_univ, Fintype.card_fin]

/-- Every `σ ∈ T` is a square-free Borel move of `sfFinsetSup T hT hcard`. -/
theorem isSquarefreeBorelMove_sfFinsetSup {n s : ℕ} (T : Finset (Finset (Fin n)))
    (hT : T.Nonempty) (hcard : ∀ σ ∈ T, σ.card = s) {σ : Finset (Fin n)} (hσ : σ ∈ T) :
    IsSquarefreeBorelMove σ (sfFinsetSup T hT hcard) := by
  have hsup_card := sfFinsetSup_card T hT hcard
  have hemb := Finset.orderEmbOfFin_unique hsup_card
    (fun j ↦ by rw [sfFinsetSup_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j))
    (strictMono_sfFinsetSupFn T hT hcard)
  rw [isSquarefreeBorelMove_iff_orderEmb]
  refine ⟨(hcard σ hσ).trans hsup_card.symm, fun r ↦ ?_⟩
  let j : Fin s := ⟨r.1, (hcard σ hσ) ▸ r.2⟩
  rw [orderEmbOfFin_eq_of_eq σ σ rfl rfl (hcard σ hσ) (i₁ := r) (i₂ := j) rfl,
    orderEmbOfFin_eq_of_eq _ _ rfl rfl hsup_card
      (i₁ := ⟨r.1, ((hcard σ hσ).trans hsup_card.symm) ▸ r.2⟩) (i₂ := j) rfl,
    ← congrFun hemb j]
  exact Finset.le_sup' (fun τ : {x // x ∈ T} ↦ τ.1.orderEmbOfFin (hcard τ.1 τ.2) j)
    (Finset.mem_attach T ⟨σ, hσ⟩)

/-- `sfFinsetInf T hT hcard` is a square-free Borel move of every `σ ∈ T`. -/
theorem sfFinsetInf_isSquarefreeBorelMove {n s : ℕ} (T : Finset (Finset (Fin n)))
    (hT : T.Nonempty) (hcard : ∀ σ ∈ T, σ.card = s) {σ : Finset (Fin n)} (hσ : σ ∈ T) :
    IsSquarefreeBorelMove (sfFinsetInf T hT hcard) σ := by
  have hinf_card := sfFinsetInf_card T hT hcard
  have hemb := Finset.orderEmbOfFin_unique hinf_card
    (fun j ↦ by rw [sfFinsetInf_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j))
    (strictMono_sfFinsetInfFn T hT hcard)
  rw [isSquarefreeBorelMove_iff_orderEmb]
  refine ⟨hinf_card.trans (hcard σ hσ).symm, fun r ↦ ?_⟩
  let j : Fin s := ⟨r.1, Nat.lt_of_lt_of_eq r.2 hinf_card⟩
  rw [orderEmbOfFin_eq_of_eq _ _ rfl rfl hinf_card (i₁ := r) (i₂ := j) rfl,
    orderEmbOfFin_eq_of_eq σ σ rfl rfl (hcard σ hσ)
      (i₁ := ⟨r.1, Nat.lt_of_lt_of_eq j.2 (hcard σ hσ).symm⟩) (i₂ := j) rfl,
    ← congrFun hemb j]
  exact Finset.inf'_le (fun τ : {x // x ∈ T} ↦ τ.1.orderEmbOfFin (hcard τ.1 τ.2) j)
    (Finset.mem_attach T ⟨σ, hσ⟩)

/-- Ideal inclusion `sfPrincipalBorelIdeal R (sfFinsetInf T hT hcard) ≤ sfBorelIdeal R T`. -/
theorem sfPrincipalBorelIdeal_sfFinsetInf_le_sfBorelIdeal (R : Type*) [CommSemiring R]
    {n s : ℕ} (T : Finset (Finset (Fin n))) (hT : T.Nonempty) (hcard : ∀ σ ∈ T, σ.card = s) :
    sfPrincipalBorelIdeal R (sfFinsetInf T hT hcard) ≤
      sfBorelIdeal R (T : Set (Finset (Fin n))) := by
  obtain ⟨σ, hσ⟩ := hT
  rw [sfPrincipalBorelIdeal_eq_span, Ideal.span_le]
  rintro _ ⟨τ, hmove, rfl⟩
  exact squarefreeMonomial_mem_sfBorelIdeal hσ
    (hmove.trans (sfFinsetInf_isSquarefreeBorelMove T ⟨σ, hσ⟩ hcard hσ))

/-- Ideal inclusion `sfBorelIdeal R T ≤ sfPrincipalBorelIdeal R (sfFinsetSup T hT hcard)`. -/
theorem sfBorelIdeal_le_sfPrincipalBorelIdeal_sfFinsetSup (R : Type*) [CommSemiring R]
    {n s : ℕ} (T : Finset (Finset (Fin n))) (hT : T.Nonempty) (hcard : ∀ σ ∈ T, σ.card = s) :
    sfBorelIdeal R (T : Set (Finset (Fin n))) ≤
      sfPrincipalBorelIdeal R (sfFinsetSup T hT hcard) := by
  rw [sfBorelIdeal_def, Ideal.span_le]
  rintro _ ⟨τ, ⟨σ, hσ, hmove⟩, rfl⟩
  exact squarefreeMonomial_mem_sfPrincipalBorelIdeal
    (hmove.trans (isSquarefreeBorelMove_sfFinsetSup T hT hcard hσ))

/-- Over `[Nontrivial R]`, `sfBorelIdeal R T ≠ ⊥` whenever `T` is nonempty. -/
theorem sfBorelIdeal_ne_bot (R : Type*) [CommSemiring R] [Nontrivial R]
    {n : ℕ} {T : Finset (Finset (Fin n))} (hT : T.Nonempty) :
    sfBorelIdeal R (T : Set (Finset (Fin n))) ≠ ⊥ := by
  obtain ⟨σ, hσ⟩ := hT
  intro hbot
  have hle : sfPrincipalBorelIdeal R σ ≤ sfBorelIdeal R (T : Set (Finset (Fin n))) := by
    rw [sfPrincipalBorelIdeal_def]
    exact sfBorelIdeal_mono R (Set.singleton_subset_iff.mpr hσ)
  exact sfPrincipalBorelIdeal_ne_bot R σ (le_bot_iff.mp (hle.trans_eq hbot))

/-- Over `[Nontrivial R]`, `sfBorelIdeal R T ≠ ⊤` when `T` is nonempty of uniform size `s ≥ 1`. -/
theorem sfBorelIdeal_ne_top (R : Type*) [CommSemiring R] [Nontrivial R]
    {n s : ℕ} (hs : 1 ≤ s) {T : Finset (Finset (Fin n))} (hT : T.Nonempty)
    (hcard : ∀ σ ∈ T, σ.card = s) :
    sfBorelIdeal R (T : Set (Finset (Fin n))) ≠ ⊤ := by
  intro htop
  have hsup_ne : (sfFinsetSup T hT hcard).Nonempty :=
    Finset.card_pos.mp ((sfFinsetSup_card T hT hcard).symm ▸ hs)
  exact sfPrincipalBorelIdeal_ne_top R hsup_ne
    (top_unique (htop ▸ sfBorelIdeal_le_sfPrincipalBorelIdeal_sfFinsetSup R T hT hcard))

/-- **Theorem `thm: upper and lower bound of Borel ideals` (`sfBorel.tex:410-416`)**:
for a nonempty finite set `T` of equal-cardinality subsets of size `s ≥ 1`,
`waldschmidtConstant (sfPrincipalBorelIdeal K (sfFinsetSup T hT hcard)) ≤
  waldschmidtConstant (sfBorelIdeal K T) ≤
  waldschmidtConstant (sfPrincipalBorelIdeal K (sfFinsetInf T hT hcard))`. -/
theorem waldschmidtConstant_sfBorelIdeal_sandwich {K : Type*} [Field K] {n s : ℕ} (hs : 1 ≤ s)
    (T : Finset (Finset (Fin n))) (hT : T.Nonempty) (hcard : ∀ σ ∈ T, σ.card = s) :
    waldschmidtConstant (sfPrincipalBorelIdeal K (sfFinsetSup T hT hcard)) ≤
        waldschmidtConstant (sfBorelIdeal K (T : Set (Finset (Fin n)))) ∧
      waldschmidtConstant (sfBorelIdeal K (T : Set (Finset (Fin n)))) ≤
        waldschmidtConstant (sfPrincipalBorelIdeal K (sfFinsetInf T hT hcard)) := by
  have hsup_ne : (sfFinsetSup T hT hcard).Nonempty :=
    Finset.card_pos.mp ((sfFinsetSup_card T hT hcard).symm ▸ hs)
  refine ⟨?_, ?_⟩
  · exact waldschmidtConstant_antitone
      (isSquarefreeMonomialIdeal_sfBorelIdeal K (T : Set (Finset (Fin n))))
      (isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal K (sfFinsetSup T hT hcard))
      (sfBorelIdeal_ne_bot K hT) (sfPrincipalBorelIdeal_ne_top K hsup_ne)
      (sfBorelIdeal_le_sfPrincipalBorelIdeal_sfFinsetSup K T hT hcard)
  · exact waldschmidtConstant_antitone
      (isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal K (sfFinsetInf T hT hcard))
      (isSquarefreeMonomialIdeal_sfBorelIdeal K (T : Set (Finset (Fin n))))
      (sfPrincipalBorelIdeal_ne_bot K (sfFinsetInf T hT hcard))
      (sfBorelIdeal_ne_top K hs hT hcard)
      (sfPrincipalBorelIdeal_sfFinsetInf_le_sfBorelIdeal K T hT hcard)

end BorelJoinMeet

/-! ### 2. Direct LP bounds for `initSegmentFinset` and `tailSegmentFinset` -/

section SegmentBounds

private lemma orderEmbOfFin_Icc {n : ℕ} (a b : Fin n) (hab : a ≤ b)
    (r : Fin (Finset.Icc a b).card) : ((Finset.Icc a b).orderEmbOfFin rfl r).1 = a.1 + r.1 := by
  let k := (Finset.Icc a b).card
  let g : Fin k → Fin n := fun q ↦
    ⟨a.1 + q.1, by have hq := q.2; simp only [k, Fin.card_Icc] at hq; omega⟩
  have hg_mono : StrictMono g := fun _ _ hq ↦
    Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hq) a.1)
  have hg_mem : ∀ q, g q ∈ Finset.Icc a b := fun q ↦
    Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by dsimp only [g]; omega), Fin.le_def.mpr (by
      have hq := q.2; simp only [k, Fin.card_Icc] at hq; dsimp only [g]; omega)⟩
  exact congrArg Fin.val (congrFun (Finset.orderEmbOfFin_unique rfl hg_mem hg_mono) r).symm

private lemma min'_add_card_le {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty) :
    (σ.min' hs).1 + σ.card ≤ n := by
  have hle : σ.card ≤ (Finset.Ici (σ.min' hs)).card :=
    Finset.card_le_card fun x hx ↦ Finset.mem_Ici.mpr (σ.min'_le x hx)
  rw [Fin.card_Ici] at hle
  have hmin := (σ.min' hs).2
  omega

private lemma oneIdx_zero_eq_min' {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty) :
    oneIdx σ ⟨0, hs.card_pos⟩ = (σ.min' hs).1 + 1 := by
  rw [oneIdx_def, Finset.orderEmbOfFin_zero rfl hs.card_pos]

private lemma card_filter_val_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun v : Fin n ↦ v.1 < k).card = k := by
  refine (Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_).trans (Finset.card_range k)
  · intro v hv; exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
  · intro _ _ _ _ h; exact Fin.ext h
  · intro i hi
    exact ⟨⟨i, (Finset.mem_range.mp hi).trans_le hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩

private lemma sum_ite_of_subset {n : ℕ} (S : Finset (Finset (Fin n)))
    (P : Finset (Fin n) → Prop) [DecidablePred P] (hPS : ∀ C, P C → C ∈ S) (w : ℝ) :
    ∑ C ∈ S, (if P C then w else 0) = ((Finset.univ.filter P).card : ℝ) * w := by
  have hfilt : S.filter P = Finset.univ.filter P := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hPS C h, h⟩⟩
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]

private lemma sum_filter_ite_of_subset {n : ℕ} (M : Finset (Finset (Fin n))) (e : Fin n)
    (P : Finset (Fin n) → Prop) [DecidablePred P]
    (hPM : ∀ C, P C → C ∈ M) (w : ℝ) :
    ∑ C ∈ M.filter (e ∈ ·), (if P C then w else 0) =
      ((Finset.univ.filter fun C ↦ P C ∧ e ∈ C).card : ℝ) * w := by
  rw [show ∑ C ∈ M.filter (e ∈ ·), (if P C then w else 0) =
      ∑ C ∈ M.filter (e ∈ ·), (if P C ∧ e ∈ C then w else 0) from
    Finset.sum_congr rfl fun C hC ↦ by
      simp only [(Finset.mem_filter.mp hC).2, and_true]]
  exact sum_ite_of_subset (M.filter (e ∈ ·)) (fun C ↦ P C ∧ e ∈ C)
    (fun C hC ↦ Finset.mem_filter.mpr ⟨hPM C hC.1, hC.2⟩) w

/-- Direct primal/dual LP computation of CKSV Corollary 4.2 on the contiguous block
`initSegmentFinset σ`:
`waldschmidtConstant (sfPrincipalBorelIdeal K (initSegmentFinset σ)) =
  1 + (σ.card - 1) / oneIdx σ ⟨0, hs.card_pos⟩`. -/
theorem waldschmidtConstant_initSegmentFinset {K : Type*} [Field K] {n : ℕ}
    (σ : Finset (Fin n)) (hs : σ.Nonempty) :
    waldschmidtConstant (sfPrincipalBorelIdeal K (initSegmentFinset σ)) =
      1 + ((σ.card : ℝ) - 1) / oneIdx σ ⟨0, hs.card_pos⟩ := by
  let τ := initSegmentFinset σ
  let a := (σ.min' hs).1
  let s := σ.card
  let i₁ := oneIdx σ ⟨0, hs.card_pos⟩
  have ha_add : a + s ≤ n := min'_add_card_le σ hs
  have hs_pos : 0 < s := hs.card_pos
  have hi₁_eq : i₁ = a + 1 := oneIdx_zero_eq_min' σ hs
  have hi₁_pos : 0 < i₁ := hi₁_eq ▸ Nat.succ_pos a
  have hτ_card : τ.card = s := card_initSegmentFinset σ
  have hτ_ne : τ.Nonempty := Finset.card_pos.mp (by rw [hτ_card]; exact hs_pos)
  let hi : Fin n := ⟨a + s - 1, by omega⟩
  have hle : σ.min' hs ≤ hi := Fin.le_def.mpr (by dsimp only [hi, a]; omega)
  have hτ_eq : τ = Finset.Icc (σ.min' hs) hi := by
    dsimp only [τ, hi, a, s]
    rw [initSegmentFinset_def, dite_eq_left hs]
  have hemb : ∀ r : Fin τ.card, (τ.orderEmbOfFin rfl r).1 = a + r.1 := fun r ↦ by
    have hIcc_card : (Finset.Icc (σ.min' hs) hi).card = τ.card := congrArg Finset.card hτ_eq.symm
    have h1 := congrArg Fin.val (orderEmbOfFin_eq_of_eq τ (Finset.Icc (σ.min' hs) hi)
      hτ_eq rfl rfl (i₁ := r) (i₂ := ⟨r.1, Nat.lt_of_lt_of_eq r.2 hIcc_card.symm⟩) rfl)
    exact h1.trans
      (orderEmbOfFin_Icc (σ.min' hs) hi hle ⟨r.1, Nat.lt_of_lt_of_eq r.2 hIcc_card.symm⟩)
  have hupper : waldschmidtConstant (sfPrincipalBorelIdeal K τ) ≤ 1 + ((s : ℝ) - 1) / i₁ := by
    let y : Fin n → ℝ := fun v ↦ if v.1 < a + s then 1 / (i₁ : ℝ) else 0
    have hy0 : ∀ v, 0 ≤ y v := fun v ↦ by dsimp only [y]; split_ifs <;> positivity
    have hy_anti : ∀ u v : Fin n, u ≤ v → y v ≤ y u := fun u v huv ↦ by
      have huv' : u.1 ≤ v.1 := huv
      dsimp only [y]
      split_ifs with hv hu hu
      · exact le_rfl
      · exact absurd (lt_of_le_of_lt huv' hv) hu
      · positivity
      · exact le_rfl
    have h1 : ∀ r : Fin τ.card, 1 ≤ ∑ v ∈ tailInterval τ r, y v := fun r ↦ by
      have hcard_tail : (tailInterval τ r).card = i₁ := by
        rw [card_tailInterval, hemb r]; omega
      have hconst : ∀ v ∈ tailInterval τ r, y v = 1 / (i₁ : ℝ) := fun v hv ↦ by
        have hv_le : v.1 ≤ (τ.orderEmbOfFin rfl r).1 := ((mem_tailInterval τ r v).mp hv).2
        have hr_lt : r.1 < s := hτ_card ▸ r.2
        have hv_lt : v.1 < a + s := by rw [hemb r] at hv_le; omega
        dsimp only [y]; exact ite_eq_left hv_lt
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_tail, nsmul_eq_mul,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr hi₁_pos.ne')]
    have hsum_y : ∑ v : Fin n, y v = 1 + ((s : ℝ) - 1) / (i₁ : ℝ) := by
      have hi₁_ne : (i₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi₁_pos.ne'
      have ha_s_cast : ((a + s : ℕ) : ℝ) = (i₁ : ℝ) + ((s : ℝ) - 1) := by
        rw [hi₁_eq, Nat.cast_add, Nat.cast_add, Nat.cast_one]; ring
      dsimp only [y]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        card_filter_val_lt n (a + s) ha_add, mul_one_div, ha_s_cast, add_div, div_self hi₁_ne]
    exact (waldschmidtConstant_le_of_submatrix_primal hτ_ne y hy0 h1
      (fun u v huv _ ↦ hy_anti u v huv)
      (fun v hv _ ↦ hy_anti _ v (Fin.le_def.mpr (by dsimp only; omega)))).trans_eq hsum_y
  have hlower : 1 + ((s : ℝ) - 1) / i₁ ≤ waldschmidtConstant (sfPrincipalBorelIdeal K τ) := by
    let rm := maxGap τ hτ_ne
    let bm := τ.orderEmbOfFin rfl rm
    let c0 : Fin n := ⟨0, by omega⟩
    have hrm_val : rm.1 = s - 1 := by dsimp only [rm]; rw [maxGap_val, hτ_card]
    have hbm_val : bm.1 = a + s - 1 := by dsimp only [bm]; rw [hemb rm, hrm_val]; omega
    have hnogap : ∀ q : Fin τ.card, q < rm → ¬ IsGapIndex τ q := fun q hq hgap ↦ by
      have hq_lt : q.1 < τ.card - 1 := by
        have hlt_rm : q.1 < rm.1 := Fin.lt_def.mp hq
        omega
      obtain ⟨hq1, hgap_lt⟩ := hgap.resolve_left hq_lt.ne
      have h1 := hemb q
      have h2 := hemb ⟨q.1 + 1, hq1⟩
      dsimp only at hgap_lt h2
      omega
    have hsupp : ∀ C, IsSquarefreeBorelMove C (tailInterval τ rm) ∧
        Disjoint (Finset.Iio c0) C →
        C ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal K τ) := fun C ⟨hmove, _⟩ ↦
      mem_minimalPrimeFinsets_sfPrincipalBorelIdeal_of_lt_card τ
        ((mem_gapIndices_iff τ rm).mp (maxGap_mem_gapIndices τ hτ_ne)) hmove
        fun q hq hqrm ↦ absurd ((mem_gapIndices_iff τ q).mp hq) (hnogap q hqrm)
    let w : ℝ := 1 / (Nat.choose (a + s - 1) a : ℝ)
    let z : Finset (Fin n) → ℝ := fun C ↦
      if IsSquarefreeBorelMove C (tailInterval τ rm) ∧ Disjoint (Finset.Iio c0) C then w else 0
    let M := minimalPrimeFinsets (sfPrincipalBorelIdeal K τ)
    have hz0 : ∀ C, 0 ≤ z C := fun C ↦ by dsimp only [z, w]; split_ifs <;> positivity
    have hz_supp : ∀ C, z C ≠ 0 → C ∈ M := fun C hC ↦ by
      dsimp only [z] at hC
      split_ifs at hC with hmove
      · exact hsupp C hmove
      · exact absurd rfl hC
    have hc0_bm : c0 ≤ bm := Fin.le_def.mpr (Nat.zero_le _)
    have hcho_pos : 0 < Nat.choose (a + s - 1) a := Nat.choose_pos (by omega)
    have hsum_z : ∑ C ∈ M, z C = 1 + ((s : ℝ) - 1) / (i₁ : ℝ) := by
      have hi₁_ne : (i₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi₁_pos.ne'
      have ha_s_cast : ((a + s : ℕ) : ℝ) = (i₁ : ℝ) + ((s : ℝ) - 1) := by
        rw [hi₁_eq, Nat.cast_add, Nat.cast_add, Nat.cast_one]; ring
      have ha_cast : (a : ℝ) + 1 = (i₁ : ℝ) := by rw [hi₁_eq, Nat.cast_add, Nat.cast_one]
      have hrat := choose_div_choose_pred_eq (n := a + s) (k := a + 1)
        (Nat.succ_pos a) (by omega)
      simp only [show a + 1 - 1 = a from rfl] at hrat
      dsimp only [z]
      rw [sum_ite_of_subset M _ hsupp w, card_filter_borelMove_tailInterval_disjoint τ rm hc0_bm,
        show bm.1 + 1 - c0.1 = a + s from by dsimp only [c0]; rw [hbm_val]; omega,
        show bm.1 + 1 - rm.1 = a + 1 from by rw [hbm_val, hrm_val]; omega]
      dsimp only [w]
      rw [mul_one_div, hrat, ha_s_cast, Nat.cast_add, Nat.cast_one, ha_cast, add_div,
        div_self hi₁_ne]
    have hz_col : ∀ e : Fin n, (∑ C ∈ M.filter (e ∈ ·), z C) ≤ 1 := fun e ↦ by
      by_cases heb : e ≤ bm
      · dsimp only [z]
        rw [sum_filter_ite_of_subset M e _ hsupp w]
        simp only [and_assoc]
        rw [card_filter_borelMove_tailInterval_disjoint_mem τ rm
            (Fin.le_def.mpr (Nat.zero_le _)) heb,
          show bm.1 - c0.1 = a + s - 1 from by dsimp only [c0]; rw [hbm_val]; omega,
          show bm.1 - rm.1 = a from by rw [hbm_val, hrm_val]; omega]
        dsimp only [w]
        rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr hcho_pos.ne')]
      · have hbm_lt : bm < e := not_le.mp heb
        have hzero : ∀ C ∈ M.filter (e ∈ ·), z C = 0 := fun C hC ↦ by
          dsimp only [z]
          rw [ite_eq_right]
          intro ⟨hmove, _⟩
          exact hbm_lt.not_ge
            (mem_borelMove_tailInterval_le hmove (Finset.mem_filter.mp hC).2)
        rw [Finset.sum_eq_zero hzero]
        exact zero_le_one
    exact hsum_z ▸ le_waldschmidtConstant_of_dual
      (isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal K τ)
      (sfPrincipalBorelIdeal_ne_bot K τ) (sfPrincipalBorelIdeal_ne_top K hτ_ne)
      hz0 hz_supp hz_col
  exact le_antisymm hupper hlower

private lemma tailSegmentFinset_eq_initSegmentFinset_of {n : ℕ} (σ : Finset (Fin n))
    (hs : σ.Nonempty) (h : σ.card = 1 ∨ (σ.min' hs).1 + σ.card = n) :
    tailSegmentFinset σ = initSegmentFinset σ := by
  have ha_add := min'_add_card_le σ hs
  rw [tailSegmentFinset_def, initSegmentFinset_def, dite_eq_left hs, dite_eq_left hs]
  ext x
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc,
    Fin.ext_iff, Fin.le_def]
  have hx := x.2
  rcases h with hs1 | hsum
  · rw [hs1]; omega
  · omega

private lemma tailSegmentFinset_orderEmb {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty)
    (r : Fin (tailSegmentFinset σ).card) :
    ((tailSegmentFinset σ).orderEmbOfFin rfl r).1 =
      if r.1 = 0 then (σ.min' hs).1 else n - σ.card + r.1 := by
  have ha_add := min'_add_card_le σ hs
  have hcard := card_tailSegmentFinset σ
  let g : Fin σ.card → Fin n := fun q ↦
    if hq : q.1 = 0 then σ.min' hs else ⟨n - σ.card + q.1, by have := q.2; omega⟩
  have hg_mono : StrictMono g := fun q₁ q₂ hq ↦ by
    have hq' : q₁.1 < q₂.1 := hq
    have hq₂ : q₂.1 ≠ 0 := by omega
    by_cases hq₁ : q₁.1 = 0
    · simp only [g, dite_eq_left hq₁, dite_eq_right hq₂, Fin.lt_def]; omega
    · simp only [g, dite_eq_right hq₁, dite_eq_right hq₂, Fin.lt_def]; omega
  have hg_mem : ∀ q : Fin σ.card, g q ∈ tailSegmentFinset σ := fun q ↦ by
    rw [tailSegmentFinset_def, dite_eq_left hs]
    by_cases hq : q.1 = 0
    · simp only [g, dite_eq_left hq]; exact Finset.mem_insert_self _ _
    · simp only [g, dite_eq_right hq]
      exact Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
  have hemb := Finset.orderEmbOfFin_unique hcard hg_mem hg_mono
  let r' : Fin σ.card := ⟨r.1, hcard ▸ r.2⟩
  rw [orderEmbOfFin_eq_of_eq (tailSegmentFinset σ) (tailSegmentFinset σ) rfl rfl hcard
    (i₁ := r) (i₂ := r') rfl, ← congrFun hemb r']
  dsimp only [g, r']
  split_ifs <;> rfl

private lemma tailSegmentFinset_gapIndices_spec {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty)
    (hs2 : 2 ≤ σ.card) (hlt : (σ.min' hs).1 + σ.card < n) :
    let τ := tailSegmentFinset σ
    have hτ_ne : τ.Nonempty :=
      Finset.card_pos.mp ((card_tailSegmentFinset σ).symm ▸ hs.card_pos)
    IsGapIndex τ ⟨0, hτ_ne.card_pos⟩ ∧
      ∀ q : Fin τ.card, IsGapIndex τ q → q = ⟨0, hτ_ne.card_pos⟩ ∨ q = maxGap τ hτ_ne := by
  intro τ hτ_ne
  have hτ_card : τ.card = σ.card := card_tailSegmentFinset σ
  refine ⟨?_, fun q hq ↦ ?_⟩
  · rw [isGapIndex_def]
    refine Or.inr ⟨by change 0 + 1 < τ.card; rw [hτ_card]; omega, ?_⟩
    rw [tailSegmentFinset_orderEmb σ hs, tailSegmentFinset_orderEmb σ hs]
    dsimp only
    rw [ite_eq_left rfl, ite_eq_right (by omega)]
    omega
  · by_cases hq0 : q.1 = 0
    · exact Or.inl (Fin.ext hq0)
    · by_cases hq_last : q.1 = τ.card - 1
      · exact Or.inr (Fin.ext (by rw [maxGap_val]; exact hq_last))
      · exfalso
        obtain ⟨hq1, hgap⟩ := ((isGapIndex_def τ q).mp hq).resolve_left hq_last
        rw [tailSegmentFinset_orderEmb σ hs, tailSegmentFinset_orderEmb σ hs] at hgap
        dsimp only at hgap
        rw [ite_eq_right hq0, ite_eq_right (by omega)] at hgap
        omega

private lemma tailSegmentFinset_tPrime_spec {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty)
    (hs2 : 2 ≤ σ.card) (hlt_n : (σ.min' hs).1 + σ.card < n)
    (hlt_idx : oneIdx σ ⟨0, hs.card_pos⟩ ≤ σ.card - 1) :
    let τ := tailSegmentFinset σ
    have hτ_ne : τ.Nonempty :=
      Finset.card_pos.mp ((card_tailSegmentFinset σ).symm ▸ hs.card_pos)
    have htk : oneIdx τ (minGap τ hτ_ne) < τ.card := by
      have hr0 := (tailSegmentFinset_gapIndices_spec σ hs hs2 hlt_n).1
      have hmin : minGap τ hτ_ne = ⟨0, hτ_ne.card_pos⟩ :=
        le_antisymm (minGap_le τ hτ_ne ((mem_gapIndices_iff τ _).mpr hr0))
          (Fin.le_def.mpr (Nat.zero_le _))
      have ho0 : oneIdx τ ⟨0, hτ_ne.card_pos⟩ = oneIdx σ ⟨0, hs.card_pos⟩ := by
        rw [oneIdx_def, tailSegmentFinset_orderEmb σ hs, ite_eq_left rfl,
          oneIdx_zero_eq_min' σ hs]
      rw [hmin, ho0, card_tailSegmentFinset σ]; omega
    minGap τ hτ_ne = ⟨0, hτ_ne.card_pos⟩ ∧
      tPrimeList τ = [⟨0, hτ_ne.card_pos⟩] ∧
      tPrimeLast τ hτ_ne htk = ⟨0, hτ_ne.card_pos⟩ ∧
      cutoffGapIndex τ hτ_ne htk = maxGap τ hτ_ne ∧
      oneIdx τ ⟨0, hτ_ne.card_pos⟩ = oneIdx σ ⟨0, hs.card_pos⟩ ∧
      oneIdx τ (maxGap τ hτ_ne) = n := by
  intro τ hτ_ne htk
  have ha_add := min'_add_card_le σ hs
  have hτ_card : τ.card = σ.card := card_tailSegmentFinset σ
  let r0 : Fin τ.card := ⟨0, hτ_ne.card_pos⟩
  let rm := maxGap τ hτ_ne
  have hgap_spec := tailSegmentFinset_gapIndices_spec σ hs hs2 hlt_n
  have hminGap : minGap τ hτ_ne = r0 :=
    le_antisymm (minGap_le τ hτ_ne ((mem_gapIndices_iff τ r0).mpr hgap_spec.1))
      (Fin.le_def.mpr (Nat.zero_le _))
  have ho0 : oneIdx τ r0 = oneIdx σ ⟨0, hs.card_pos⟩ := by
    rw [oneIdx_def, tailSegmentFinset_orderEmb σ hs, ite_eq_left rfl, oneIdx_zero_eq_min' σ hs]
  have hrm_val : rm.1 = σ.card - 1 := by dsimp only [rm]; rw [maxGap_val, hτ_card]
  have horm : oneIdx τ rm = n := by
    rw [oneIdx_def, tailSegmentFinset_orderEmb σ hs, ite_eq_right (by rw [hrm_val]; omega),
      hrm_val]
    omega
  have htp_eq : tPrimeList τ = [r0] := by
    have hhead := (tPrimeList_head hτ_ne htk).trans hminGap
    have hch := tPrimeList_chain τ
    cases htp : tPrimeList τ with
    | nil => exact absurd htp (tPrimeList_nonempty hτ_ne htk)
    | cons b l =>
      have hb : b = r0 := by simpa [htp] using hhead
      rcases l with _ | ⟨c, _⟩
      · exact congrArg ([·]) hb
      · exfalso
        rw [htp, hb] at hch
        have h1 := (List.isChain_cons_cons.mp hch).1
        rcases hgap_spec.2 c ((mem_gapIndices_iff τ c).mp h1.2.1) with rfl | rfl
        · have h11 := h1.1; rw [ho0] at h11; dsimp only [r0] at h11
          have := oneIdx_pos σ ⟨0, hs.card_pos⟩; omega
        · have h12 := h1.2.2.1; rw [horm, hτ_card] at h12; omega
  have hlast : tPrimeLast τ hτ_ne htk = r0 := by rw [tPrimeLast_def]; simp [htp_eq]
  have htl : cutoffGapIndex τ hτ_ne htk = rm := by
    have hspec := cutoffGapIndex_spec τ hτ_ne htk
    have hge_tl := hspec.2.1
    rw [hlast, ho0] at hge_tl
    rcases hgap_spec.2 (cutoffGapIndex τ hτ_ne htk) hspec.1 with h0 | hm
    · rw [h0] at hge_tl; dsimp only [r0] at hge_tl; have := oneIdx_pos σ ⟨0, hs.card_pos⟩; omega
    · exact hm
  exact ⟨hminGap, htp_eq, hlast, htl, ho0, horm⟩

/-- Direct dual LP lower bound on `tailSegmentFinset σ` when `σ.card ≤ oneIdx σ ⟨0, hs.card_pos⟩`
(CKSV Theorem 4.1 on tail segments):
`1 + (σ.card - 1) / oneIdx σ ⟨0, hs.card_pos⟩ ≤
  waldschmidtConstant (sfPrincipalBorelIdeal K (tailSegmentFinset σ))`. -/
theorem waldschmidtConstant_tailSegmentFinset_ge {K : Type*} [Field K] {n : ℕ}
    (σ : Finset (Fin n)) (hs : σ.Nonempty) (hge : σ.card ≤ oneIdx σ ⟨0, hs.card_pos⟩) :
    1 + ((σ.card : ℝ) - 1) / oneIdx σ ⟨0, hs.card_pos⟩ ≤
      waldschmidtConstant (sfPrincipalBorelIdeal K (tailSegmentFinset σ)) := by
  have ha_add := min'_add_card_le σ hs
  have hi₁_eq := oneIdx_zero_eq_min' σ hs
  by_cases hcont : σ.card = 1 ∨ (σ.min' hs).1 + σ.card = n
  · rw [tailSegmentFinset_eq_initSegmentFinset_of σ hs hcont,
      waldschmidtConstant_initSegmentFinset σ hs]
  · push Not at hcont
    have hs2 : 2 ≤ σ.card := by have := hs.card_pos; omega
    have hlt_n : (σ.min' hs).1 + σ.card < n := by omega
    let τ := tailSegmentFinset σ
    have hτ_card : τ.card = σ.card := card_tailSegmentFinset σ
    have hτ_ne : τ.Nonempty := Finset.card_pos.mp (by rw [hτ_card]; exact hs.card_pos)
    let r0 : Fin τ.card := ⟨0, hτ_ne.card_pos⟩
    let rm := maxGap τ hτ_ne
    have hgap_spec := tailSegmentFinset_gapIndices_spec σ hs hs2 hlt_n
    have hrm_gap : IsGapIndex τ rm := (mem_gapIndices_iff τ rm).mp (maxGap_mem_gapIndices τ hτ_ne)
    let M := minimalPrimeFinsets (sfPrincipalBorelIdeal K τ)
    let P₁ := tailInterval τ r0
    have hP₁_mem : P₁ ∈ M :=
      mem_minimalPrimeFinsets_iff.mpr
        (coordVarIdeal_tailInterval_mem_minimalPrimes_of_isGapIndex τ hgap_spec.1)
    have hr0_emb : τ.orderEmbOfFin rfl r0 = σ.min' hs := by
      apply Fin.ext; rw [tailSegmentFinset_orderEmb σ hs]; exact ite_eq_left rfl
    have hP₁_eq : P₁ = Finset.Iic (σ.min' hs) := by
      ext x; dsimp only [P₁]; rw [mem_tailInterval, hr0_emb, Finset.mem_Iic]
      exact and_iff_right (Nat.zero_le x.1)
    have hP₁_card : P₁.card = oneIdx σ ⟨0, hs.card_pos⟩ := by
      rw [hP₁_eq, Fin.card_Iic, hi₁_eq]
    let c0 : Fin n := ⟨0, by omega⟩
    let d : Fin n := σ.min' hs
    let bm := τ.orderEmbOfFin rfl rm
    have hrm_val : rm.1 = σ.card - 1 := by dsimp only [rm]; rw [maxGap_val, hτ_card]
    have hbm_val : bm.1 = n - 1 := by
      dsimp only [bm]
      rw [tailSegmentFinset_orderEmb σ hs, ite_eq_right (by rw [hrm_val]; omega), hrm_val]
      omega
    let k := oneIdx σ ⟨0, hs.card_pos⟩ - σ.card + 1
    have hk_pos : 1 ≤ k := by dsimp only [k]; omega
    have hk_le : k ≤ oneIdx σ ⟨0, hs.card_pos⟩ := by dsimp only [k]; omega
    have hcho_pos : 0 < Nat.choose (oneIdx σ ⟨0, hs.card_pos⟩) k := Nat.choose_pos hk_le
    let w : ℝ := 1 / (Nat.choose (oneIdx σ ⟨0, hs.card_pos⟩) k : ℝ)
    let zA : Finset (Fin n) → ℝ := fun C ↦
      if C = P₁ then ((σ.card : ℝ) - 1) / (oneIdx σ ⟨0, hs.card_pos⟩ : ℝ) else 0
    let zB : Finset (Fin n) → ℝ := fun C ↦
      if IsSquarefreeBorelMove C (tailInterval τ rm) ∧
          Disjoint (Finset.Iio c0) C ∧ Finset.Ioc d bm ⊆ C then w else 0
    let z : Finset (Fin n) → ℝ := fun C ↦ zA C + zB C
    have hzB_supp : ∀ C, IsSquarefreeBorelMove C (tailInterval τ rm) ∧
        Disjoint (Finset.Iio c0) C ∧ Finset.Ioc d bm ⊆ C → C ∈ M :=
      fun C ⟨hmove, _, hIoc⟩ ↦ by
        refine mem_minimalPrimeFinsets_sfPrincipalBorelIdeal_of_lt_card τ hrm_gap hmove
          fun q hq hqrm ↦ ?_
        have hq_eq : q = r0 := by
          rcases hgap_spec.2 q ((mem_gapIndices_iff τ q).mp hq) with rfl | rfl
          · rfl
          · exact absurd hqrm (lt_irrefl _)
        subst hq_eq; rw [hr0_emb]
        have hsum : (C ∩ Finset.Iic d).card + (Finset.Ioc d bm).card ≤ C.card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
            (Finset.mem_Ioc.mp h2).1.not_ge (Finset.mem_Iic.mp (Finset.mem_inter.mp h1).2))]
          exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left hIoc)
        rw [hmove.card_eq, card_tailInterval, Fin.card_Ioc] at hsum
        dsimp only [d] at hsum
        have hbm' : (τ.orderEmbOfFin rfl rm).1 = n - 1 := hbm_val
        have hcard_P₁ : (tailInterval τ r0).card = (σ.min' hs).1 + 1 := by
          change P₁.card = (σ.min' hs).1 + 1; rw [hP₁_card, hi₁_eq]
        omega
    have hz0 : ∀ C, 0 ≤ z C := fun C ↦ by
      have hs1 : (1 : ℝ) ≤ (σ.card : ℝ) := by exact_mod_cast hs.card_pos
      have hzA0 : 0 ≤ zA C := by
        dsimp only [zA]; split_ifs
        · exact div_nonneg (sub_nonneg.mpr hs1) (Nat.cast_nonneg _)
        · exact le_rfl
      exact add_nonneg hzA0 (by dsimp only [zB, w]; split_ifs <;> positivity)
    have hz_supp : ∀ C, z C ≠ 0 → C ∈ M := fun C hC ↦ by
      by_cases hA : C = P₁
      · exact hA ▸ hP₁_mem
      · by_cases hB : IsSquarefreeBorelMove C (tailInterval τ rm) ∧
            Disjoint (Finset.Iio c0) C ∧ Finset.Ioc d bm ⊆ C
        · exact hzB_supp C hB
        · exfalso; apply hC; dsimp only [z, zA, zB]
          rw [ite_eq_right hA, ite_eq_right hB, add_zero]
    have hcd : c0 ≤ d := Fin.le_def.mpr (Nat.zero_le _)
    have hdb : d ≤ bm := Fin.le_def.mpr (by dsimp only [d]; rw [hbm_val]; omega)
    have hrd : rm.1 ≤ d.1 + 1 := by rw [hrm_val]; dsimp only [d]; omega
    have hn_eq : d.1 + 1 - c0.1 = oneIdx σ ⟨0, hs.card_pos⟩ := by
      dsimp only [d, c0]; rw [hi₁_eq]; rfl
    have hk_eq : d.1 + 1 - rm.1 = k := by
      dsimp only [d, k]; rw [hrm_val, hi₁_eq]; omega
    have hsum_zA : ∑ C ∈ M, zA C = ((σ.card : ℝ) - 1) / (oneIdx σ ⟨0, hs.card_pos⟩ : ℝ) := by
      dsimp only [zA]; rw [Finset.sum_ite_eq' M P₁, ite_eq_left hP₁_mem]
    have hsum_zB : ∑ C ∈ M, zB C = 1 := by
      dsimp only [zB]
      rw [sum_ite_of_subset M _ hzB_supp w,
        card_filter_borelMove_tailInterval τ rm hcd hdb hrd, hn_eq, hk_eq]
      dsimp only [w]
      exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hcho_pos.ne')
    have hsum_z : ∑ C ∈ M, z C = 1 + ((σ.card : ℝ) - 1) / (oneIdx σ ⟨0, hs.card_pos⟩ : ℝ) := by
      dsimp only [z]; rw [Finset.sum_add_distrib, hsum_zA, hsum_zB, add_comm]
    have hz_col : ∀ e : Fin n, (∑ C ∈ M.filter (e ∈ ·), z C) ≤ 1 := fun e ↦ by
      dsimp only [z]; rw [Finset.sum_add_distrib]
      have hi₁_ne : (oneIdx σ ⟨0, hs.card_pos⟩ : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (oneIdx_pos σ ⟨0, hs.card_pos⟩))
      by_cases hed : e ≤ d
      · have heP₁ : e ∈ P₁ := by rw [hP₁_eq, Finset.mem_Iic]; exact hed
        have hcolA : ∑ C ∈ M.filter (e ∈ ·), zA C =
            ((σ.card : ℝ) - 1) / (oneIdx σ ⟨0, hs.card_pos⟩ : ℝ) := by
          dsimp only [zA]
          rw [Finset.sum_ite_eq' (M.filter (e ∈ ·)) P₁,
            ite_eq_left (Finset.mem_filter.mpr ⟨hP₁_mem, heP₁⟩)]
        have hcolB : ∑ C ∈ M.filter (e ∈ ·), zB C =
            ((oneIdx σ ⟨0, hs.card_pos⟩ : ℝ) - (σ.card : ℝ) + 1) /
              (oneIdx σ ⟨0, hs.card_pos⟩ : ℝ) := by
          dsimp only [zB]
          rw [sum_filter_ite_of_subset M e _ hzB_supp w]
          simp only [and_assoc]
          rw [card_filter_borelMove_tailInterval_mem τ rm
              (Fin.le_def.mpr (Nat.zero_le _)) hed hdb (by rw [hrm_val]; dsimp only [d]; omega),
            show d.1 - c0.1 = oneIdx σ ⟨0, hs.card_pos⟩ - 1 from by
              dsimp only [d, c0]; rw [hi₁_eq]; omega,
            show d.1 - rm.1 = k - 1 from by dsimp only [d, k]; rw [hrm_val, hi₁_eq]; omega]
          dsimp only [w]
          rw [mul_one_div, choose_pred_div_choose_eq hk_pos hk_le]
          have hk_cast : (k : ℝ) = (oneIdx σ ⟨0, hs.card_pos⟩ : ℝ) - (σ.card : ℝ) + 1 := by
            dsimp only [k]; rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
          rw [hk_cast]
        rw [hcolA, hcolB, ← add_div]
        exact le_of_eq (by
          rw [show (σ.card : ℝ) - 1 + ((oneIdx σ ⟨0, hs.card_pos⟩ : ℝ) - (σ.card : ℝ) + 1) =
            (oneIdx σ ⟨0, hs.card_pos⟩ : ℝ) by ring, div_self hi₁_ne])
      · have hde : d < e := not_le.mp hed
        have he_bm : e ≤ bm := Fin.le_def.mpr (by rw [hbm_val]; have := e.2; omega)
        have heP₁ : e ∉ P₁ := by rw [hP₁_eq, Finset.mem_Iic]; exact hed
        have hcolA : ∑ C ∈ M.filter (e ∈ ·), zA C = 0 := by
          dsimp only [zA]
          rw [Finset.sum_ite_eq' (M.filter (e ∈ ·)) P₁,
            ite_eq_right (show P₁ ∉ M.filter (e ∈ ·) from
              fun hm ↦ heP₁ (Finset.mem_filter.mp hm).2)]
        have hsub : ∀ C, IsSquarefreeBorelMove C (tailInterval τ rm) ∧
            Disjoint (Finset.Iio c0) C ∧ Finset.Ioc d bm ⊆ C → C ∈ M.filter (e ∈ ·) :=
          fun C hC ↦ Finset.mem_filter.mpr
            ⟨hzB_supp C hC, hC.2.2 (Finset.mem_Ioc.mpr ⟨hde, he_bm⟩)⟩
        have hcolB : ∑ C ∈ M.filter (e ∈ ·), zB C = 1 := by
          dsimp only [zB]
          rw [sum_ite_of_subset (M.filter (e ∈ ·)) _ hsub w,
            card_filter_borelMove_tailInterval τ rm hcd hdb hrd, hn_eq, hk_eq]
          dsimp only [w]
          exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hcho_pos.ne')
        rw [hcolA, zero_add, hcolB]
    exact hsum_z ▸ le_waldschmidtConstant_of_dual
      (isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal K τ)
      (sfPrincipalBorelIdeal_ne_bot K τ) (sfPrincipalBorelIdeal_ne_top K hτ_ne)
      hz0 hz_supp hz_col

/-- Lower bound on `tailSegmentFinset σ` when `oneIdx σ ⟨0, hs.card_pos⟩ ≤ σ.card - 1`
(from `LowerBound.lowerBound_waldschmidtConstant` when `a + s < n` and the contiguous identity
when `a + s = n`):
`2 + (σ.card - oneIdx σ ⟨0, hs.card_pos⟩ - 1) / (n - σ.card + 1) ≤
  waldschmidtConstant (sfPrincipalBorelIdeal K (tailSegmentFinset σ))`. -/
theorem waldschmidtConstant_tailSegmentFinset_lt {K : Type*} [Field K] {n : ℕ}
    (σ : Finset (Fin n)) (hs : σ.Nonempty) (hlt : oneIdx σ ⟨0, hs.card_pos⟩ ≤ σ.card - 1) :
    2 + ((σ.card : ℝ) - oneIdx σ ⟨0, hs.card_pos⟩ - 1) / ((n : ℝ) - σ.card + 1) ≤
      waldschmidtConstant (sfPrincipalBorelIdeal K (tailSegmentFinset σ)) := by
  have ha_add := min'_add_card_le σ hs
  have hi₁_eq := oneIdx_zero_eq_min' σ hs
  have hi₁_pos := oneIdx_pos σ ⟨0, hs.card_pos⟩
  have hs2 : 2 ≤ σ.card := by omega
  by_cases hfull : (σ.min' hs).1 + σ.card = n
  · rw [tailSegmentFinset_eq_initSegmentFinset_of σ hs (Or.inr hfull),
      waldschmidtConstant_initSegmentFinset σ hs]
    have hden_eq : (n : ℝ) - (σ.card : ℝ) + 1 = (oneIdx σ ⟨0, hs.card_pos⟩ : ℝ) := by
      have hn_eq : n + 1 = oneIdx σ ⟨0, hs.card_pos⟩ + σ.card := by omega
      have hn_cast : (n : ℝ) + 1 = (oneIdx σ ⟨0, hs.card_pos⟩ : ℝ) + (σ.card : ℝ) := by
        exact_mod_cast hn_eq
      linarith
    have hi₁_ne : (oneIdx σ ⟨0, hs.card_pos⟩ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hi₁_pos)
    rw [hden_eq]
    exact le_of_eq (by field_simp [hi₁_ne]; ring)
  · have hlt_n : (σ.min' hs).1 + σ.card < n := by omega
    let τ := tailSegmentFinset σ
    have hτ_card : τ.card = σ.card := card_tailSegmentFinset σ
    have hτ_ne : τ.Nonempty := Finset.card_pos.mp (by rw [hτ_card]; exact hs.card_pos)
    obtain ⟨hminGap, htp_eq, hlast, htl, ho0, horm⟩ :=
      tailSegmentFinset_tPrime_spec σ hs hs2 hlt_n hlt
    have hlb := lowerBound_waldschmidtConstant (K := K) τ hτ_ne
      (by rw [hminGap, ho0, hτ_card]; omega)
    have hlen : (tPrimeList τ).length = 1 := by
      change (tPrimeList (tailSegmentFinset σ)).length = 1; rw [htp_eq]; rfl
    have hempty : IsEmpty (Fin ((tPrimeList τ).length - 1)) :=
      ⟨fun j ↦ absurd (Nat.lt_of_lt_of_eq j.2 (by rw [hlen])) (Nat.not_lt_zero _)⟩
    have hcard_rm : (tailInterval τ (maxGap τ hτ_ne)).card = n - σ.card + 1 := by
      rw [card_tailInterval_eq_oneIdx, horm, maxGap_val, hτ_card]; omega
    have hcard_r0 : (tailInterval τ ⟨0, hτ_ne.card_pos⟩).card = oneIdx σ ⟨0, hs.card_pos⟩ := by
      rw [card_tailInterval_eq_oneIdx, ho0]; dsimp only; omega
    have hi₁_ne : (oneIdx σ ⟨0, hs.card_pos⟩ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hi₁_pos)
    have hden_cast : ((n - σ.card + 1 : ℕ) : ℝ) = (n : ℝ) - (σ.card : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
    have hτ_card_r : (τ.card : ℝ) = (σ.card : ℝ) := by exact_mod_cast hτ_card
    rw [lowerBoundExpr_def, Fintype.sum_empty, add_zero, hlast, htl, hminGap, hτ_card_r,
      ho0, hcard_rm, hcard_r0, div_self hi₁_ne, hden_cast] at hlb
    exact hlb.trans_eq' (by ring)

end SegmentBounds

/-! ### 3. Theorem `thm: the Waldschmidt constant of lex ideals` (`sfBorel.tex:421-447`) -/

section LexConstant

/-- Over `[Nontrivial R]`, `sfLexIdeal R σ ≠ ⊥`. -/
theorem sfLexIdeal_ne_bot {R : Type*} [CommSemiring R] [Nontrivial R] {n : ℕ}
    (σ : Finset (Fin n)) : sfLexIdeal R σ ≠ ⊥ := by
  intro hbot
  have hmem : squarefreeMonomial R σ ∈ sfLexIdeal R σ :=
    squarefreeMonomial_mem_sfLexIdeal_of_lex rfl le_rfl
  rw [hbot, Ideal.mem_bot, squarefreeMonomial_eq_monomial, monomial_eq_zero] at hmem
  exact one_ne_zero hmem

/-- Over `[Nontrivial R]`, if `σ.Nonempty`, then `sfLexIdeal R σ ≠ ⊤`. -/
theorem sfLexIdeal_ne_top {R : Type*} [CommSemiring R] [Nontrivial R] {n : ℕ}
    {σ : Finset (Fin n)} (hs : σ.Nonempty) : sfLexIdeal R σ ≠ ⊤ := by
  intro htop
  have hne : (tailSegmentFinset σ).Nonempty :=
    Finset.card_pos.mp ((card_tailSegmentFinset σ).symm ▸ hs.card_pos)
  exact sfPrincipalBorelIdeal_ne_top R hne
    (top_unique (htop ▸ sfLexIdeal_le_sfPrincipalBorelIdeal_tailSegmentFinset R σ))

/-- **Theorem `thm: the Waldschmidt constant of lex ideals`, part (1) (`sfBorel.tex:425`)**:
for any nonempty `σ : Finset (Fin n)`,
`waldschmidtConstant (sfLexIdeal K σ) ≤ 1 + (σ.card - 1) / oneIdx σ ⟨0, hs.card_pos⟩`. -/
theorem sfLexIdeal_waldschmidtConstant_upper {K : Type*} [Field K] {n : ℕ}
    (σ : Finset (Fin n)) (hs : σ.Nonempty) :
    waldschmidtConstant (sfLexIdeal K σ) ≤ 1 + ((σ.card : ℝ) - 1) / oneIdx σ ⟨0, hs.card_pos⟩ :=
  (waldschmidtConstant_antitone
    (isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal K (initSegmentFinset σ))
    (isSquarefreeMonomialIdeal_sfLexIdeal K σ)
    (sfPrincipalBorelIdeal_ne_bot K (initSegmentFinset σ))
    (sfLexIdeal_ne_top hs)
    (sfPrincipalBorelIdeal_initSegmentFinset_le_sfLexIdeal K σ)).trans_eq
    (waldschmidtConstant_initSegmentFinset σ hs)

/-- **Theorem `thm: the Waldschmidt constant of lex ideals`, part (2a) (`sfBorel.tex:428`)**:
if `σ.card ≤ oneIdx σ ⟨0, hs.card_pos⟩`, then
`1 + (σ.card - 1) / oneIdx σ ⟨0, hs.card_pos⟩ ≤ waldschmidtConstant (sfLexIdeal K σ)`. -/
theorem sfLexIdeal_waldschmidtConstant_lower_of_ge {K : Type*} [Field K] {n : ℕ}
    (σ : Finset (Fin n)) (hs : σ.Nonempty) (hge : σ.card ≤ oneIdx σ ⟨0, hs.card_pos⟩) :
    1 + ((σ.card : ℝ) - 1) / oneIdx σ ⟨0, hs.card_pos⟩ ≤
      waldschmidtConstant (sfLexIdeal K σ) := by
  have hne : (tailSegmentFinset σ).Nonempty :=
    Finset.card_pos.mp ((card_tailSegmentFinset σ).symm ▸ hs.card_pos)
  exact (waldschmidtConstant_tailSegmentFinset_ge σ hs hge).trans
    (waldschmidtConstant_antitone
      (isSquarefreeMonomialIdeal_sfLexIdeal K σ)
      (isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal K (tailSegmentFinset σ))
      (sfLexIdeal_ne_bot σ)
      (sfPrincipalBorelIdeal_ne_top K hne)
      (sfLexIdeal_le_sfPrincipalBorelIdeal_tailSegmentFinset K σ))

/-- **Theorem `thm: the Waldschmidt constant of lex ideals`, part (2b) (`sfBorel.tex:429`)**:
if `oneIdx σ ⟨0, hs.card_pos⟩ ≤ σ.card - 1`, then
`2 + (σ.card - oneIdx σ ⟨0, hs.card_pos⟩ - 1) / (n - σ.card + 1) ≤
  waldschmidtConstant (sfLexIdeal K σ)`. -/
theorem sfLexIdeal_waldschmidtConstant_lower_of_lt {K : Type*} [Field K] {n : ℕ}
    (σ : Finset (Fin n)) (hs : σ.Nonempty) (hlt : oneIdx σ ⟨0, hs.card_pos⟩ ≤ σ.card - 1) :
    2 + ((σ.card : ℝ) - oneIdx σ ⟨0, hs.card_pos⟩ - 1) / ((n : ℝ) - σ.card + 1) ≤
      waldschmidtConstant (sfLexIdeal K σ) := by
  have hne : (tailSegmentFinset σ).Nonempty :=
    Finset.card_pos.mp ((card_tailSegmentFinset σ).symm ▸ hs.card_pos)
  exact (waldschmidtConstant_tailSegmentFinset_lt σ hs hlt).trans
    (waldschmidtConstant_antitone
      (isSquarefreeMonomialIdeal_sfLexIdeal K σ)
      (isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal K (tailSegmentFinset σ))
      (sfLexIdeal_ne_bot σ)
      (sfPrincipalBorelIdeal_ne_top K hne)
      (sfLexIdeal_le_sfPrincipalBorelIdeal_tailSegmentFinset K σ))

/-- **Theorem `thm: the Waldschmidt constant of lex ideals`, equality case (`sfBorel.tex:432`)**:
if `σ.card - 1 ≤ oneIdx σ ⟨0, hs.card_pos⟩`, then
`waldschmidtConstant (sfLexIdeal K σ) = 1 + (σ.card - 1) / oneIdx σ ⟨0, hs.card_pos⟩`. -/
theorem sfLexIdeal_waldschmidtConstant_eq_of_ge_pred {K : Type*} [Field K] {n : ℕ}
    (σ : Finset (Fin n)) (hs : σ.Nonempty) (hge : σ.card - 1 ≤ oneIdx σ ⟨0, hs.card_pos⟩) :
    waldschmidtConstant (sfLexIdeal K σ) =
      1 + ((σ.card : ℝ) - 1) / oneIdx σ ⟨0, hs.card_pos⟩ := by
  refine le_antisymm (sfLexIdeal_waldschmidtConstant_upper σ hs) ?_
  rcases lt_or_eq_of_le hge with hlt | heq
  · exact sfLexIdeal_waldschmidtConstant_lower_of_ge σ hs (by omega)
  · have h1 := oneIdx_pos σ ⟨0, hs.card_pos⟩
    have hlow := sfLexIdeal_waldschmidtConstant_lower_of_lt (K := K) σ hs heq.symm.le
    have hs2 : 2 ≤ σ.card := by omega
    have hcast : (oneIdx σ ⟨0, hs.card_pos⟩ : ℝ) = (σ.card : ℝ) - 1 := by
      rw [← heq, Nat.cast_sub hs.card_pos, Nat.cast_one]
    have hne0 : (oneIdx σ ⟨0, hs.card_pos⟩ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hcast] at hlow ⊢
    have hnum0 : (σ.card : ℝ) - ((σ.card : ℝ) - 1) - 1 = 0 := by ring
    rw [hnum0, zero_div, add_zero] at hlow
    have hs_ne0 : ((σ.card : ℝ) - 1) ≠ 0 := by rw [← hcast]; exact hne0
    rwa [div_self hs_ne0, one_add_one_eq_two]

end LexConstant

end Papers.arxiv_2609_32524
end
