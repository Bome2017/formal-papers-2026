module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliann Geraci, Alexander B. Kunin,
   Alexandra Seceleanu, "Adjoints of Morphisms of Neural Codes", arXiv:2603.10837,
   https://arxiv.org/abs/2603.10837. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10837.NeuralRings
public import Papers.arxiv_2603_10837.TrunkMorphisms

/-!
# Canonical Forms of Neural Ideals and Separator Characterization

Formalization of Section 3.1 and Section 3.2 (through Theorem 3.3) of `arXiv:2603.10837v1`:
canonical form characterizations of intersection-complete and union-complete neural codes
(Propositions 3.1 and 3.2) and the Geller–R.G. (2024) characterization of canonical forms via
separators (Theorem 3.3), proved under standard Lean axioms. (Theorems 3.4 and 3.5 on completions
are formalized in `CompletionCanonicalForms`.)

## Main declarations

* `exists_mem_canonicalForm_dvd_of_mem_vanishingIdeal`, `exists_mem_zeroLocusCode_of_not_dvd`,
  `zeroLocusCode_canonicalForm`: canonical form divisibility and zero-locus correspondence.
* `isIntersectionComplete_iff_canonicalForm_neg_card_le_one`: Proposition 3.1 (`lem:intgens`).
* `isUnionComplete_iff_canonicalForm_pos_card_le_one`: Proposition 3.2 (`lem:uniongens`).
* `IsCanonicalFormSet`, `whencanonical_set`, `whencanonical`, `isCanonicalFormSet_iff_separator`:
  Theorem 3.3 (`thm:whencanonical`, Geller–R.G. 2024 Theorem 1.1) in set-level and
  polynomial-quotient forms.

## Source correspondence

Corresponds to Section 3 (`sec:canonicalforms`), Lines 313–365 of `arXiv:2603.10837v1`.
-/

public section

namespace Papers.arxiv_2603_10837

/-! ### Divisibility, zero-locus, and canonical-form API -/

private theorem exists_mem_canonicalForm_dvd_aux {n : ℕ} {C : NeuralCode n} :
    ∀ k : ℕ, ∀ σ τ : Finset (Fin n),
      σ.card + τ.card = k → Disjoint σ τ →
      pseudoMonomial σ τ ∈ vanishingIdeal C →
      ∃ q ∈ canonicalForm C, q ∣ pseudoMonomial σ τ := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro σ τ hcard hd hvan
    by_cases hcf : pseudoMonomial σ τ ∈ canonicalForm C
    · exact ⟨pseudoMonomial σ τ, hcf, dvd_rfl⟩
    · have hsq : IsSquarefreePseudoMonomial (pseudoMonomial σ τ) :=
        isSquarefreePseudoMonomial_pseudoMonomial hd
      rw [mem_canonicalForm_iff] at hcf
      push Not at hcf
      obtain ⟨q, hqsq, hqvan, hqdvd, hndvd⟩ := hcf hsq hvan
      obtain ⟨σ', τ', hd', rfl⟩ := isSquarefreePseudoMonomial_iff.mp hqsq
      obtain ⟨hσ, hτ⟩ := (pseudoMonomial_dvd_iff hd).mp hqdvd
      have hne : ¬ (σ ⊆ σ' ∧ τ ⊆ τ') := fun hsub ↦
        hndvd ((pseudoMonomial_dvd_iff hd').mpr hsub)
      have hlt : σ'.card + τ'.card < k := by
        rw [← hcard]
        by_cases hσeq : σ ⊆ σ'
        · have hτss : τ' ⊂ τ := ssubset_iff_subset_ne.mpr
            ⟨hτ, fun heq ↦ hne ⟨hσeq, heq ▸ Finset.Subset.rfl⟩⟩
          exact Nat.add_lt_add_of_le_of_lt (Finset.card_le_card hσ) (Finset.card_lt_card hτss)
        · have hσss : σ' ⊂ σ := ssubset_iff_subset_ne.mpr
            ⟨hσ, fun heq ↦ hσeq (heq ▸ Finset.Subset.rfl)⟩
          exact Nat.add_lt_add_of_lt_of_le (Finset.card_lt_card hσss) (Finset.card_le_card hτ)
      obtain ⟨r, hrCF, hrdvd⟩ := ih (σ'.card + τ'.card) hlt σ' τ' rfl hd' hqvan
      exact ⟨r, hrCF, hrdvd.trans hqdvd⟩

/-- Every squarefree pseudomonomial in `I_C` is divisible by an element of `CF(I_C)`. -/
theorem exists_mem_canonicalForm_dvd_of_mem_vanishingIdeal {n : ℕ} {C : NeuralCode n}
    {p : MvPolynomial (Fin n) (ZMod 2)} (hp : IsSquarefreePseudoMonomial p)
    (hvan : p ∈ vanishingIdeal C) :
    ∃ q ∈ canonicalForm C, q ∣ p := by
  obtain ⟨σ, τ, hd, rfl⟩ := isSquarefreePseudoMonomial_iff.mp hp
  exact exists_mem_canonicalForm_dvd_aux (σ.card + τ.card) σ τ rfl hd hvan

theorem isSquarefreePseudoMonomial_of_mem_canonicalForm {n : ℕ} {C : NeuralCode n}
    {p : MvPolynomial (Fin n) (ZMod 2)} (hp : p ∈ canonicalForm C) :
    IsSquarefreePseudoMonomial p :=
  (mem_canonicalForm_iff.mp hp).1

theorem mem_vanishingIdeal_of_mem_canonicalForm {n : ℕ} {C : NeuralCode n}
    {p : MvPolynomial (Fin n) (ZMod 2)} (hp : p ∈ canonicalForm C) :
    p ∈ vanishingIdeal C :=
  (mem_canonicalForm_iff.mp hp).2.1

theorem not_dvd_of_ne_of_mem_canonicalForm {n : ℕ} {C : NeuralCode n}
    {p q : MvPolynomial (Fin n) (ZMod 2)} (hp : p ∈ canonicalForm C)
    (hq : q ∈ canonicalForm C) (hne : p ≠ q) : ¬ (p ∣ q) := by
  intro hpq
  have hp' := mem_canonicalForm_iff.mp hp
  have hq' := mem_canonicalForm_iff.mp hq
  have hqp := hq'.2.2 p hp'.1 hp'.2.1 hpq
  exact hne (eq_of_dvd_of_dvd_of_isSquarefreePseudoMonomial hp'.1 hq'.1 hpq hqp)

theorem subset_vanishingIdeal_zeroLocusCode {n : ℕ}
    (S : Set (MvPolynomial (Fin n) (ZMod 2))) :
    S ⊆ (vanishingIdeal (zeroLocusCode S) : Set (MvPolynomial (Fin n) (ZMod 2))) := by
  intro p hp
  rw [SetLike.mem_coe, mem_vanishingIdeal_iff]
  intro c hc
  exact (mem_zeroLocusCode_iff.mp hc) p hp

theorem eval_codewordVec_pseudoMonomial_eq_zero_iff_not_dvd {n : ℕ}
    (σ τ c : Finset (Fin n)) :
    MvPolynomial.eval (codewordVec c) (pseudoMonomial σ τ) = 0 ↔
      ¬ (pseudoMonomial σ τ ∣ pseudoMonomial c (Finset.univ \ c)) := by
  rw [pseudoMonomial_dvd_iff disjoint_sdiff_self_right, eval_pseudoMonomial]
  have hsub : τ ⊆ Finset.univ \ c ↔ Disjoint c τ := by
    simp only [Finset.disjoint_left, Finset.subset_iff, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    exact ⟨fun h x hxc hx ↦ h hx hxc, fun h x hx hxc ↦ h hxc hx⟩
  by_cases h1 : σ ⊆ c <;> by_cases h2 : Disjoint c τ <;> simp [h1, h2, hsub]

theorem mem_zeroLocusCode_iff_not_dvd {n : ℕ}
    {S : Set (MvPolynomial (Fin n) (ZMod 2))}
    (hS : ∀ p ∈ S, IsSquarefreePseudoMonomial p) {c : Finset (Fin n)} :
    c ∈ zeroLocusCode S ↔ ∀ p ∈ S, ¬ (p ∣ pseudoMonomial c (Finset.univ \ c)) := by
  rw [mem_zeroLocusCode_iff]
  refine forall₂_congr fun p hp ↦ ?_
  obtain ⟨σ, τ, _, rfl⟩ := isSquarefreePseudoMonomial_iff.mp (hS p hp)
  exact eval_codewordVec_pseudoMonomial_eq_zero_iff_not_dvd σ τ c

/-- If a full-support squarefree pseudomonomial `x^σ (1 - x)^τ` (`σ ∪ τ = univ`) is not divisible
by any element of `S`, then `σ ∈ zeroLocusCode S` witnesses non-vanishing on `zeroLocusCode S`. -/
theorem exists_mem_zeroLocusCode_of_not_dvd {n : ℕ}
    {S : Set (MvPolynomial (Fin n) (ZMod 2))}
    (hS : ∀ p ∈ S, IsSquarefreePseudoMonomial p)
    {σ τ : Finset (Fin n)} (hd : Disjoint σ τ) (hu : σ ∪ τ = Finset.univ)
    (hnd : ∀ p ∈ S, ¬ (p ∣ pseudoMonomial σ τ)) :
    ∃ c ∈ zeroLocusCode S, MvPolynomial.eval (codewordVec c) (pseudoMonomial σ τ) ≠ 0 := by
  have hcompl : Finset.univ \ σ = τ := Finset.ext fun i ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun hi ↦ (Finset.mem_union.mp (hu ▸ Finset.mem_univ i)).resolve_left hi,
      fun hi hσ ↦ Finset.disjoint_left.mp hd hσ hi⟩
  exact ⟨σ, (mem_zeroLocusCode_iff_not_dvd hS).mpr (hcompl ▸ hnd),
    by simp [eval_pseudoMonomial, hd]⟩

private theorem fullPseudoMonomial_mem_vanishingIdeal_of_notMem {n : ℕ} {C : NeuralCode n}
    {s : Finset (Fin n)} (hs : s ∉ C) :
    pseudoMonomial s (Finset.univ \ s) ∈ vanishingIdeal C := by
  rw [mem_vanishingIdeal_iff]
  intro c _
  rw [eval_codewordVec_pseudoMonomial_eq_zero_iff_not_dvd,
    pseudoMonomial_dvd_iff disjoint_sdiff_self_right]
  rintro ⟨hsc, hcs⟩
  apply hs
  have heq : s = c := Finset.Subset.antisymm hsc fun i hic ↦ by_contra fun his ↦
    (Finset.mem_sdiff.mp (hcs (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, his⟩))).2 hic
  rwa [heq]

theorem zeroLocusCode_canonicalForm {n : ℕ} (C : NeuralCode n) :
    zeroLocusCode (canonicalForm C : Set (MvPolynomial (Fin n) (ZMod 2))) = C := by
  ext c
  rw [mem_zeroLocusCode_iff]
  constructor
  · intro hc
    by_contra hcC
    obtain ⟨q, hqCF, hqdvd⟩ := exists_mem_canonicalForm_dvd_of_mem_vanishingIdeal
      (isSquarefreePseudoMonomial_pseudoMonomial disjoint_sdiff_self_right)
      (fullPseudoMonomial_mem_vanishingIdeal_of_notMem hcC)
    obtain ⟨σ, τ, _, rfl⟩ := isSquarefreePseudoMonomial_iff.mp
      (isSquarefreePseudoMonomial_of_mem_canonicalForm hqCF)
    exact (eval_codewordVec_pseudoMonomial_eq_zero_iff_not_dvd σ τ c).mp
      (hc (pseudoMonomial σ τ) hqCF) hqdvd
  · intro hc p hp
    exact (mem_vanishingIdeal_iff.mp (mem_vanishingIdeal_of_mem_canonicalForm hp)) c hc

/-! ### Intersection-complete and union-complete codes (Propositions 3.1 and 3.2) -/

private theorem codeRoot_mem_of_isIntersectionComplete {n : ℕ} {C : NeuralCode n}
    (hC : IsIntersectionComplete C) {S : Finset (Finset (Fin n))} (hne : S.Nonempty) :
    S ⊆ C → codeRoot S ∈ C := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a => intro hS; simpa [codeRoot_singleton] using hS (Finset.mem_singleton_self a)
  | cons a s ha _ ih =>
    intro hS
    have has : Finset.cons a s ha = {a} ∪ s := Finset.cons_eq_insert a s ha ▸ rfl
    rw [has, codeRoot_union, codeRoot_singleton]
    exact (isIntersectionComplete_iff.mp hC) (hS (Finset.mem_cons_self a s))
      (ih (fun _ hx ↦ hS (Finset.mem_cons_of_mem hx)))

private theorem biUnion_id_mem_of_isUnionComplete {n : ℕ} {C : NeuralCode n}
    (hC : IsUnionComplete C) {S : Finset (Finset (Fin n))} (hne : S.Nonempty) :
    S ⊆ C → S.biUnion id ∈ C := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a => intro hS; simpa using hS (Finset.mem_singleton_self a)
  | cons a s ha _ ih =>
    intro hS
    rw [Finset.cons_eq_insert, Finset.biUnion_insert]
    exact (isUnionComplete_iff.mp hC) (hS (Finset.mem_cons_self a s))
      (ih (fun _ hx ↦ hS (Finset.mem_cons_of_mem hx)))

/-- A code is intersection-complete if and only if every element of its canonical form has at
most one `(1 - xᵢ)` factor. -/
theorem isIntersectionComplete_iff_canonicalForm_neg_card_le_one {n : ℕ} (C : NeuralCode n) :
    IsIntersectionComplete C ↔
      ∀ p ∈ canonicalForm C, ∃ σ τ, Disjoint σ τ ∧ p = pseudoMonomial σ τ ∧ τ.card ≤ 1 := by
  constructor
  · intro hC p hp
    obtain ⟨hsq, hvan, hmin⟩ := mem_canonicalForm_iff.mp hp
    obtain ⟨σ, τ, hd, rfl⟩ := isSquarefreePseudoMonomial_iff.mp hsq
    refine ⟨σ, τ, hd, rfl, ?_⟩
    by_cases hne : (trunk C σ).Nonempty
    · let s := codeRoot (trunk C σ)
      have hsC : s ∈ C := codeRoot_mem_of_isIntersectionComplete hC hne (trunk_subset C σ)
      have hσs : σ ⊆ s := by simpa [relRoot_def] using subset_relRoot C σ
      have hs0 := (mem_vanishingIdeal_iff.mp hvan) s hsC
      rw [eval_pseudoMonomial] at hs0
      have hndisj : ¬ Disjoint s τ := fun hds ↦ by simp [hσs, hds] at hs0
      obtain ⟨j, hjs, hjτ⟩ := Finset.not_disjoint_iff.mp hndisj
      have hdj : Disjoint σ {j} :=
        Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hd hjτ)
      have hqvan : pseudoMonomial σ {j} ∈ vanishingIdeal C := by
        rw [mem_vanishingIdeal_iff]
        intro c hc
        rw [eval_pseudoMonomial]
        by_cases hσc : σ ⊆ c
        · have hjc : j ∈ c := (mem_codeRoot_iff.mp hjs) c (mem_trunk_iff.mpr ⟨hc, hσc⟩)
          simp [Finset.disjoint_singleton_right, hjc]
        · simp [hσc]
      have hqdvd : pseudoMonomial σ {j} ∣ pseudoMonomial σ τ :=
        (pseudoMonomial_dvd_iff hd).mpr ⟨Finset.Subset.rfl, Finset.singleton_subset_iff.mpr hjτ⟩
      have hτsub : τ ⊆ {j} := ((pseudoMonomial_dvd_iff hdj).mp
        (hmin _ (isSquarefreePseudoMonomial_pseudoMonomial hdj) hqvan hqdvd)).2
      exact (Finset.card_le_card hτsub).trans (by simp)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hqvan : pseudoMonomial σ ∅ ∈ vanishingIdeal C := by
        rw [mem_vanishingIdeal_iff]
        intro c hc
        rw [eval_pseudoMonomial]
        have hnc : ¬ (σ ⊆ c) := fun hsub ↦ by
          have hmem : c ∈ trunk C σ := mem_trunk_iff.mpr ⟨hc, hsub⟩
          rw [hne] at hmem; simp at hmem
        simp [hnc]
      have hqdvd : pseudoMonomial σ ∅ ∣ pseudoMonomial σ τ :=
        (pseudoMonomial_dvd_iff hd).mpr ⟨Finset.Subset.rfl, Finset.empty_subset τ⟩
      have hτsub : τ ⊆ ∅ := ((pseudoMonomial_dvd_iff (Finset.disjoint_empty_right σ)).mp
        (hmin _ (isSquarefreePseudoMonomial_pseudoMonomial (Finset.disjoint_empty_right σ))
          hqvan hqdvd)).2
      simp [Finset.subset_empty.mp hτsub]
  · intro hCF
    rw [isIntersectionComplete_iff]
    intro σ₁ hσ₁ σ₂ hσ₂
    by_contra hsC
    let s := σ₁ ∩ σ₂
    obtain ⟨q, hqCF, hqdvd⟩ := exists_mem_canonicalForm_dvd_of_mem_vanishingIdeal
      (isSquarefreePseudoMonomial_pseudoMonomial disjoint_sdiff_self_right)
      (fullPseudoMonomial_mem_vanishingIdeal_of_notMem hsC)
    obtain ⟨α, β, _, rfl, hβcard⟩ := hCF q hqCF
    obtain ⟨hαs, hβs⟩ := (pseudoMonomial_dvd_iff disjoint_sdiff_self_right).mp hqdvd
    have hqvan := mem_vanishingIdeal_of_mem_canonicalForm hqCF
    have hdisj_or : Disjoint σ₁ β ∨ Disjoint σ₂ β := by
      by_contra hboth
      simp only [not_or, Finset.not_disjoint_iff] at hboth
      obtain ⟨⟨a, ha₁, haβ⟩, ⟨b, hb₂, hbβ⟩⟩ := hboth
      obtain rfl : a = b := Finset.card_le_one.mp hβcard a haβ b hbβ
      exact (Finset.mem_sdiff.mp (hβs haβ)).2 (Finset.mem_inter.mpr ⟨ha₁, hb₂⟩)
    rcases hdisj_or with hd₁ | hd₂
    · have hev := (mem_vanishingIdeal_iff.mp hqvan) σ₁ hσ₁
      have hα₁ : α ⊆ σ₁ := hαs.trans Finset.inter_subset_left
      simp [eval_pseudoMonomial, hα₁, hd₁] at hev
    · have hev := (mem_vanishingIdeal_iff.mp hqvan) σ₂ hσ₂
      have hα₂ : α ⊆ σ₂ := hαs.trans Finset.inter_subset_right
      simp [eval_pseudoMonomial, hα₂, hd₂] at hev

/-- In an intersection-complete code, any squarefree pseudomonomial in `canonicalForm C` has at
most one `(1 - xᵢ)` factor. -/
theorem forall_neg_card_le_one_of_mem_canonicalForm {n : ℕ} {C : NeuralCode n}
    (hC : IsIntersectionComplete C) {σ τ : Finset (Fin n)} (hd : Disjoint σ τ)
    (hp : pseudoMonomial σ τ ∈ canonicalForm C) : τ.card ≤ 1 := by
  obtain ⟨σ', τ', hd', heq, hcard⟩ :=
    (isIntersectionComplete_iff_canonicalForm_neg_card_le_one C).mp hC (pseudoMonomial σ τ) hp
  obtain ⟨_, rfl⟩ := (pseudoMonomial_eq_pseudoMonomial_iff hd hd').mp heq
  exact hcard

/-- A code is union-complete if and only if every element of its canonical form has at most one
`xᵢ` factor. -/
theorem isUnionComplete_iff_canonicalForm_pos_card_le_one {n : ℕ} (C : NeuralCode n) :
    IsUnionComplete C ↔
      ∀ p ∈ canonicalForm C, ∃ σ τ, Disjoint σ τ ∧ p = pseudoMonomial σ τ ∧ σ.card ≤ 1 := by
  constructor
  · intro hC p hp
    obtain ⟨hsq, hvan, hmin⟩ := mem_canonicalForm_iff.mp hp
    obtain ⟨σ, τ, hd, rfl⟩ := isSquarefreePseudoMonomial_iff.mp hsq
    refine ⟨σ, τ, hd, rfl, ?_⟩
    let S := C.filter (fun c ↦ Disjoint c τ)
    by_cases hne : S.Nonempty
    · let t := S.biUnion id
      have htC : t ∈ C := biUnion_id_mem_of_isUnionComplete hC hne (Finset.filter_subset _ C)
      have htdisj : Disjoint t τ := Finset.disjoint_left.mpr fun i hit hiτ ↦ by
        obtain ⟨c, hcS, hic⟩ := Finset.mem_biUnion.mp hit
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp hcS).2 hic hiτ
      have ht0 := (mem_vanishingIdeal_iff.mp hvan) t htC
      rw [eval_pseudoMonomial] at ht0
      have hnσt : ¬ (σ ⊆ t) := fun hsub ↦ by simp [hsub, htdisj] at ht0
      obtain ⟨j, hjσ, hjt⟩ := Finset.not_subset.mp hnσt
      have hdj : Disjoint ({j} : Finset (Fin n)) τ :=
        Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp hd hjσ)
      have hqvan : pseudoMonomial {j} τ ∈ vanishingIdeal C := by
        rw [mem_vanishingIdeal_iff]
        intro c hc
        rw [eval_pseudoMonomial]
        by_cases hct : Disjoint c τ
        · have hjc : j ∉ c := fun hmem ↦
            hjt (Finset.subset_biUnion_of_mem id (Finset.mem_filter.mpr ⟨hc, hct⟩) hmem)
          simp [hjc]
        · simp [hct]
      have hqdvd : pseudoMonomial {j} τ ∣ pseudoMonomial σ τ :=
        (pseudoMonomial_dvd_iff hd).mpr ⟨Finset.singleton_subset_iff.mpr hjσ, Finset.Subset.rfl⟩
      have hσsub : σ ⊆ {j} := ((pseudoMonomial_dvd_iff hdj).mp
        (hmin _ (isSquarefreePseudoMonomial_pseudoMonomial hdj) hqvan hqdvd)).1
      exact (Finset.card_le_card hσsub).trans (by simp)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hqvan : pseudoMonomial ∅ τ ∈ vanishingIdeal C := by
        rw [mem_vanishingIdeal_iff]
        intro c hc
        rw [eval_pseudoMonomial]
        have hndisj : ¬ Disjoint c τ := fun hdisj ↦ by
          have hmem : c ∈ S := Finset.mem_filter.mpr ⟨hc, hdisj⟩
          rw [hne] at hmem; simp at hmem
        simp [hndisj]
      have hqdvd : pseudoMonomial ∅ τ ∣ pseudoMonomial σ τ :=
        (pseudoMonomial_dvd_iff hd).mpr ⟨Finset.empty_subset σ, Finset.Subset.rfl⟩
      have hσsub : σ ⊆ ∅ := ((pseudoMonomial_dvd_iff (Finset.disjoint_empty_left τ)).mp
        (hmin _ (isSquarefreePseudoMonomial_pseudoMonomial (Finset.disjoint_empty_left τ))
          hqvan hqdvd)).1
      simp [Finset.subset_empty.mp hσsub]
  · intro hCF
    rw [isUnionComplete_iff]
    intro σ₁ hσ₁ σ₂ hσ₂
    by_contra huC
    let u := σ₁ ∪ σ₂
    obtain ⟨q, hqCF, hqdvd⟩ := exists_mem_canonicalForm_dvd_of_mem_vanishingIdeal
      (isSquarefreePseudoMonomial_pseudoMonomial disjoint_sdiff_self_right)
      (fullPseudoMonomial_mem_vanishingIdeal_of_notMem huC)
    obtain ⟨α, β, _, rfl, hαcard⟩ := hCF q hqCF
    obtain ⟨hαu, hβu⟩ := (pseudoMonomial_dvd_iff disjoint_sdiff_self_right).mp hqdvd
    have hqvan := mem_vanishingIdeal_of_mem_canonicalForm hqCF
    have hdisj₁ : Disjoint σ₁ β := Finset.disjoint_left.mpr fun i hi₁ hiβ ↦
      (Finset.mem_sdiff.mp (hβu hiβ)).2 (Finset.mem_union_left σ₂ hi₁)
    have hdisj₂ : Disjoint σ₂ β := Finset.disjoint_left.mpr fun i hi₂ hiβ ↦
      (Finset.mem_sdiff.mp (hβu hiβ)).2 (Finset.mem_union_right σ₁ hi₂)
    have hsub_or : α ⊆ σ₁ ∨ α ⊆ σ₂ := by
      by_contra hboth
      simp only [not_or, Finset.not_subset] at hboth
      obtain ⟨⟨a, haα, ha₁⟩, ⟨b, hbα, hb₂⟩⟩ := hboth
      obtain rfl : a = b := Finset.card_le_one.mp hαcard a haα b hbα
      exact (Finset.mem_union.mp (hαu haα)).elim ha₁ hb₂
    rcases hsub_or with hα₁ | hα₂
    · have hev := (mem_vanishingIdeal_iff.mp hqvan) σ₁ hσ₁
      simp [eval_pseudoMonomial, hα₁, hdisj₁] at hev
    · have hev := (mem_vanishingIdeal_iff.mp hqvan) σ₂ hσ₂
      simp [eval_pseudoMonomial, hα₂, hdisj₂] at hev

/-! ### Geller–R.G. characterization of canonical forms (Theorem 3.3) -/

private theorem X_mul_one_sub_X_ne_zero {n : ℕ} (i : Fin n) :
    (MvPolynomial.X i * (1 - MvPolynomial.X i) : MvPolynomial (Fin n) (ZMod 2)) ≠ 0 := by
  refine mul_ne_zero (fun h ↦ ?_) (fun h ↦ ?_)
  · simpa using congrArg (MvPolynomial.eval (fun _ ↦ (1 : ZMod 2))) h
  · simpa using congrArg (MvPolynomial.eval (fun _ ↦ (0 : ZMod 2))) h

theorem disjoint_union_erase_of_separator_eq_singleton {n : ℕ}
    {σ₁ τ₁ σ₂ τ₂ : Finset (Fin n)} (h₁ : Disjoint σ₁ τ₁) (h₂ : Disjoint σ₂ τ₂)
    {i : Fin n} (hsep : separator (pseudoMonomial σ₁ τ₁) (pseudoMonomial σ₂ τ₂) = {i}) :
    Disjoint ((σ₁ ∪ σ₂).erase i) ((τ₁ ∪ τ₂).erase i) := by
  rw [Finset.disjoint_left]
  intro j hjσ hjτ
  have hne : j ≠ i := (Finset.mem_erase.mp hjσ).1
  have hmemσ := Finset.mem_union.mp (Finset.mem_erase.mp hjσ).2
  have hmemτ := Finset.mem_union.mp (Finset.mem_erase.mp hjτ).2
  have hjsep : j ∈ separator (pseudoMonomial σ₁ τ₁) (pseudoMonomial σ₂ τ₂) := by
    rw [mem_separator_pseudoMonomial_iff h₁ h₂]
    rcases hmemσ with h1 | h2 <;> rcases hmemτ with t1 | t2
    · exact absurd t1 (Finset.disjoint_left.mp h₁ h1)
    · exact Or.inl ⟨h1, t2⟩
    · exact Or.inr ⟨h2, t1⟩
    · exact absurd t2 (Finset.disjoint_left.mp h₂ h2)
  rw [hsep, Finset.mem_singleton] at hjsep
  exact hne hjsep

theorem pseudoMonomial_mul_eq_quot_mul_sep {n : ℕ} {σ₁ τ₁ σ₂ τ₂ : Finset (Fin n)}
    (h₁ : Disjoint σ₁ τ₁) (h₂ : Disjoint σ₂ τ₂) {i : Fin n}
    (hisep : i ∈ separator (pseudoMonomial σ₁ τ₁) (pseudoMonomial σ₂ τ₂)) :
    pseudoMonomial σ₁ τ₁ * pseudoMonomial σ₂ τ₂ =
      (pseudoMonomial ((σ₁ ∪ σ₂).erase i) ((τ₁ ∪ τ₂).erase i) *
        pseudoMonomial (σ₁ ∩ σ₂) (τ₁ ∩ τ₂)) *
        (MvPolynomial.X i * (1 - MvPolynomial.X i)) := by
  rw [mem_separator_pseudoMonomial_iff h₁ h₂] at hisep
  have hiσ : i ∈ σ₁ ∪ σ₂ := hisep.elim (fun h ↦ Finset.mem_union_left σ₂ h.1)
    (fun h ↦ Finset.mem_union_right σ₁ h.1)
  have hiτ : i ∈ τ₁ ∪ τ₂ := hisep.elim (fun h ↦ Finset.mem_union_right τ₁ h.2)
    (fun h ↦ Finset.mem_union_left τ₂ h.2)
  have hpos : monomialOfSet σ₁ * monomialOfSet σ₂ =
      MvPolynomial.X i * monomialOfSet ((σ₁ ∪ σ₂).erase i) * monomialOfSet (σ₁ ∩ σ₂) := by
    simp only [monomialOfSet_def]
    rw [← Finset.prod_union_inter, ← Finset.mul_prod_erase (σ₁ ∪ σ₂) _ hiσ]
  have hneg : complMonomialOfSet τ₁ * complMonomialOfSet τ₂ =
      (1 - MvPolynomial.X i) * complMonomialOfSet ((τ₁ ∪ τ₂).erase i) *
        complMonomialOfSet (τ₁ ∩ τ₂) := by
    simp only [complMonomialOfSet_def]
    rw [← Finset.prod_union_inter, ← Finset.mul_prod_erase (τ₁ ∪ τ₂) _ hiτ]
  simp only [pseudoMonomial_def]
  calc
    (monomialOfSet σ₁ * complMonomialOfSet τ₁) * (monomialOfSet σ₂ * complMonomialOfSet τ₂)
        = (monomialOfSet σ₁ * monomialOfSet σ₂) *
            (complMonomialOfSet τ₁ * complMonomialOfSet τ₂) := by ring
    _ = ((monomialOfSet ((σ₁ ∪ σ₂).erase i) * complMonomialOfSet ((τ₁ ∪ τ₂).erase i)) *
          (monomialOfSet (σ₁ ∩ σ₂) * complMonomialOfSet (τ₁ ∩ τ₂))) *
          (MvPolynomial.X i * (1 - MvPolynomial.X i)) := by
        rw [hpos, hneg]; ring

theorem dvd_pseudoMonomial_erase_of_dvd_quot {n : ℕ} {σ₁ τ₁ σ₂ τ₂ : Finset (Fin n)}
    (h₁ : Disjoint σ₁ τ₁) (h₂ : Disjoint σ₂ τ₂) {i : Fin n}
    (hsep : separator (pseudoMonomial σ₁ τ₁) (pseudoMonomial σ₂ τ₂) = {i})
    {quot r : MvPolynomial (Fin n) (ZMod 2)} (hr : IsSquarefreePseudoMonomial r)
    (hdiv : pseudoMonomial σ₁ τ₁ * pseudoMonomial σ₂ τ₂ =
      quot * (MvPolynomial.X i * (1 - MvPolynomial.X i)))
    (hrq : r ∣ quot) :
    r ∣ pseudoMonomial ((σ₁ ∪ σ₂).erase i) ((τ₁ ∪ τ₂).erase i) := by
  have hisep : i ∈ separator (pseudoMonomial σ₁ τ₁) (pseudoMonomial σ₂ τ₂) := by simp [hsep]
  have hquot_eq : quot =
      pseudoMonomial ((σ₁ ∪ σ₂).erase i) ((τ₁ ∪ τ₂).erase i) *
        pseudoMonomial (σ₁ ∩ σ₂) (τ₁ ∩ τ₂) :=
    mul_right_cancel₀ (X_mul_one_sub_X_ne_zero i)
      (hdiv.symm.trans (pseudoMonomial_mul_eq_quot_mul_sep h₁ h₂ hisep))
  have hisep' := (mem_separator_pseudoMonomial_iff h₁ h₂ i).mp hisep
  have hiσ : i ∉ σ₁ ∩ σ₂ := fun hi ↦ hisep'.elim
    (fun h ↦ Finset.disjoint_left.mp h₂ (Finset.mem_inter.mp hi).2 h.2)
    (fun h ↦ Finset.disjoint_left.mp h₁ (Finset.mem_inter.mp hi).1 h.2)
  have hiτ : i ∉ τ₁ ∩ τ₂ := fun hi ↦ hisep'.elim
    (fun h ↦ Finset.disjoint_left.mp h₁ h.1 (Finset.mem_inter.mp hi).1)
    (fun h ↦ Finset.disjoint_left.mp h₂ h.1 (Finset.mem_inter.mp hi).2)
  obtain ⟨α, β, _, rfl⟩ := isSquarefreePseudoMonomial_iff.mp hr
  let σ' := (σ₁ ∪ σ₂).erase i
  let τ' := (τ₁ ∪ τ₂).erase i
  have hd' : Disjoint σ' τ' := disjoint_union_erase_of_separator_eq_singleton h₁ h₂ hsep
  have heval : ∀ c, MvPolynomial.eval (codewordVec c) quot = 1 →
      α ⊆ c ∧ Disjoint c β := fun c hc ↦ by
    obtain ⟨w, hw⟩ := hrq
    have hm : MvPolynomial.eval (codewordVec c) (pseudoMonomial α β) *
        MvPolynomial.eval (codewordVec c) w = 1 := by rw [← map_mul, ← hw, hc]
    by_contra hnot
    have h0 : MvPolynomial.eval (codewordVec c) (pseudoMonomial α β) = 0 := by
      simp [eval_pseudoMonomial, hnot]
    simp [h0] at hm
  have hq1 : MvPolynomial.eval (codewordVec σ') quot = 1 := by
    rw [hquot_eq, map_mul]
    have hsub : σ₁ ∩ σ₂ ⊆ σ' := fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun hxi ↦ hiσ (hxi ▸ hx), Finset.mem_union_left σ₂ (Finset.mem_inter.mp hx).1⟩
    have hdj : Disjoint σ' (τ₁ ∩ τ₂) := Finset.disjoint_left.mpr fun x hxσ hxτ ↦ by
      rcases Finset.mem_union.mp (Finset.mem_erase.mp hxσ).2 with hx1 | hx2
      · exact Finset.disjoint_left.mp h₁ hx1 (Finset.mem_inter.mp hxτ).1
      · exact Finset.disjoint_left.mp h₂ hx2 (Finset.mem_inter.mp hxτ).2
    have hdj' : (σ₁ ∪ σ₂).erase i ⊆ σ' ∧ Disjoint σ' ((τ₁ ∪ τ₂).erase i) :=
      ⟨Finset.Subset.rfl, hd'⟩
    simp [eval_pseudoMonomial, hdj', hsub, hdj]
  have hq2 : MvPolynomial.eval (codewordVec (Finset.univ \ τ')) quot = 1 := by
    rw [hquot_eq, map_mul]
    have hsub1 : σ' ⊆ Finset.univ \ τ' := fun x hx ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hd' hx⟩
    have hsub2 : σ₁ ∩ σ₂ ⊆ Finset.univ \ τ' := fun x hx ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxτ ↦ by
        rcases Finset.mem_union.mp (Finset.mem_erase.mp hxτ).2 with ht1 | ht2
        · exact Finset.disjoint_left.mp h₁ (Finset.mem_inter.mp hx).1 ht1
        · exact Finset.disjoint_left.mp h₂ (Finset.mem_inter.mp hx).2 ht2⟩
    have hdj2 : Disjoint (Finset.univ \ τ') (τ₁ ∩ τ₂) := Finset.disjoint_left.mpr fun x hxs hxτ ↦
      (Finset.mem_sdiff.mp hxs).2 (Finset.mem_erase.mpr
        ⟨fun hxi ↦ hiτ (hxi ▸ hxτ), Finset.mem_union_left τ₂ (Finset.mem_inter.mp hxτ).1⟩)
    have hdj1' : (σ₁ ∪ σ₂).erase i ⊆ Finset.univ \ τ' ∧
        Disjoint (Finset.univ \ τ') ((τ₁ ∪ τ₂).erase i) :=
      ⟨hsub1, disjoint_sdiff_self_left⟩
    simp [eval_pseudoMonomial, hdj1', hsub2, hdj2]
  have hβ : β ⊆ τ' := fun x hx ↦ by_contra fun hxn ↦
    Finset.disjoint_right.mp (heval _ hq2).2 hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxn⟩)
  exact (pseudoMonomial_dvd_iff hd').mpr ⟨(heval _ hq1).1, hβ⟩

theorem exists_dvd_quot_iff_dvd_pseudoMonomial_erase {n : ℕ}
    {σ₁ τ₁ σ₂ τ₂ : Finset (Fin n)} (h₁ : Disjoint σ₁ τ₁) (h₂ : Disjoint σ₂ τ₂)
    {i : Fin n} (hsep : separator (pseudoMonomial σ₁ τ₁) (pseudoMonomial σ₂ τ₂) = {i})
    {r : MvPolynomial (Fin n) (ZMod 2)} (hr : IsSquarefreePseudoMonomial r) :
    (∃ quot : MvPolynomial (Fin n) (ZMod 2),
      pseudoMonomial σ₁ τ₁ * pseudoMonomial σ₂ τ₂ =
        quot * (MvPolynomial.X i * (1 - MvPolynomial.X i)) ∧ r ∣ quot) ↔
      r ∣ pseudoMonomial ((σ₁ ∪ σ₂).erase i) ((τ₁ ∪ τ₂).erase i) := by
  refine ⟨fun ⟨_, hdiv, hrq⟩ ↦ dvd_pseudoMonomial_erase_of_dvd_quot h₁ h₂ hsep hr hdiv hrq,
    fun hrd ↦ ?_⟩
  have hisep : i ∈ separator (pseudoMonomial σ₁ τ₁) (pseudoMonomial σ₂ τ₂) := by
    simp [hsep]
  refine ⟨pseudoMonomial ((σ₁ ∪ σ₂).erase i) ((τ₁ ∪ τ₂).erase i) *
      pseudoMonomial (σ₁ ∩ σ₂) (τ₁ ∩ τ₂),
    pseudoMonomial_mul_eq_quot_mul_sep h₁ h₂ hisep,
    hrd.trans (dvd_mul_right _ _)⟩

/-- A finite set of polynomials `Γ` is a canonical form set if `Γ = CF(I_C)` for some code `C`. -/
def IsCanonicalFormSet {n : ℕ} (Γ : Finset (MvPolynomial (Fin n) (ZMod 2))) : Prop :=
  ∃ C : NeuralCode n, canonicalForm C = Γ

theorem isCanonicalFormSet_iff {n : ℕ} {Γ : Finset (MvPolynomial (Fin n) (ZMod 2))} :
    IsCanonicalFormSet Γ ↔ ∃ C : NeuralCode n, canonicalForm C = Γ := by
  rw [IsCanonicalFormSet]

theorem isCanonicalFormSet_iff_canonicalForm_zeroLocusCode {n : ℕ}
    {Γ : Finset (MvPolynomial (Fin n) (ZMod 2))} :
    IsCanonicalFormSet Γ ↔
      canonicalForm (zeroLocusCode (Γ : Set (MvPolynomial (Fin n) (ZMod 2)))) = Γ := by
  rw [isCanonicalFormSet_iff]
  refine ⟨?_, fun h ↦ ⟨zeroLocusCode (Γ : Set (MvPolynomial (Fin n) (ZMod 2))), h⟩⟩
  rintro ⟨C, rfl⟩
  rw [zeroLocusCode_canonicalForm]

private theorem canonicalForm_zeroLocusCode_eq_of_separator {n : ℕ}
    (Γ : Finset (MvPolynomial (Fin n) (ZMod 2)))
    (hsq : ∀ p ∈ Γ, IsSquarefreePseudoMonomial p)
    (hmin : ∀ p ∈ Γ, ∀ q ∈ Γ, p ≠ q → ¬ (p ∣ q))
    (hsep : ∀ σ₁ τ₁ σ₂ τ₂ : Finset (Fin n),
      Disjoint σ₁ τ₁ → Disjoint σ₂ τ₂ →
      pseudoMonomial σ₁ τ₁ ∈ Γ → pseudoMonomial σ₂ τ₂ ∈ Γ →
      pseudoMonomial σ₁ τ₁ ≠ pseudoMonomial σ₂ τ₂ →
      ∀ i : Fin n, separator (pseudoMonomial σ₁ τ₁) (pseudoMonomial σ₂ τ₂) = {i} →
      ∃ r ∈ Γ, r ∣ pseudoMonomial ((σ₁ ∪ σ₂).erase i) ((τ₁ ∪ τ₂).erase i)) :
    canonicalForm (zeroLocusCode (Γ : Set (MvPolynomial (Fin n) (ZMod 2)))) = Γ := by
  classical
  let C := zeroLocusCode (Γ : Set (MvPolynomial (Fin n) (ZMod 2)))
  have hkey : ∀ α β : Finset (Fin n), Disjoint α β →
      pseudoMonomial α β ∈ vanishingIdeal C → ∃ r ∈ Γ, r ∣ pseudoMonomial α β := by
    by_contra hbad
    push Not at hbad
    let badPairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
      (Finset.univ ×ˢ Finset.univ).filter fun p ↦
        Disjoint p.1 p.2 ∧ pseudoMonomial p.1 p.2 ∈ vanishingIdeal C ∧
          ∀ r ∈ Γ, ¬ (r ∣ pseudoMonomial p.1 p.2)
    have hne : badPairs.Nonempty := by
      obtain ⟨α, β, hd, hv, hnd⟩ := hbad
      exact ⟨(α, β), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ α,
        Finset.mem_univ β⟩, hd, hv, hnd⟩⟩
    obtain ⟨⟨α, β⟩, hmem, hmax⟩ := badPairs.exists_max_image (fun p ↦ p.1.card + p.2.card) hne
    obtain ⟨_, hαβ, hvan, hnd⟩ := Finset.mem_filter.mp hmem
    by_cases huniv : α ∪ β = Finset.univ
    · obtain ⟨c, hcC, hev⟩ := exists_mem_zeroLocusCode_of_not_dvd
        (S := (Γ : Set (MvPolynomial (Fin n) (ZMod 2))))
        (fun p hp ↦ hsq p hp) hαβ huniv (fun p hp ↦ hnd p hp)
      exact hev ((mem_vanishingIdeal_iff.mp hvan) c hcC)
    · have hss : (Finset.univ \ (α ∪ β)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
        exact fun hsub ↦ huniv (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
      obtain ⟨i, hi⟩ := hss
      obtain ⟨_, hiαβ⟩ := Finset.mem_sdiff.mp hi
      have hiα : i ∉ α := fun h ↦ hiαβ (Finset.mem_union_left β h)
      have hiβ : i ∉ β := fun h ↦ hiαβ (Finset.mem_union_right α h)
      have h1disj : Disjoint (insert i α) β := Finset.disjoint_insert_left.mpr ⟨hiβ, hαβ⟩
      have h1van : pseudoMonomial (insert i α) β ∈ vanishingIdeal C := by
        obtain ⟨w, hw⟩ := (pseudoMonomial_dvd_iff h1disj).mpr
          ⟨Finset.subset_insert i α, Finset.Subset.rfl⟩
        rw [hw]; exact Ideal.mul_mem_right _ _ hvan
      have h1max : ¬ (∀ r ∈ Γ, ¬ (r ∣ pseudoMonomial (insert i α) β)) := fun hbad1 ↦ by
        have hmem1 : (insert i α, β) ∈ badPairs := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h1disj, h1van, hbad1⟩
        have hle := hmax (insert i α, β) hmem1
        dsimp only at hle
        rw [Finset.card_insert_of_notMem hiα] at hle
        omega
      push Not at h1max
      obtain ⟨r₁, hr₁Γ, hr₁dvd⟩ := h1max
      have h2disj : Disjoint α (insert i β) := Finset.disjoint_insert_right.mpr ⟨hiα, hαβ⟩
      have h2van : pseudoMonomial α (insert i β) ∈ vanishingIdeal C := by
        obtain ⟨w, hw⟩ := (pseudoMonomial_dvd_iff h2disj).mpr
          ⟨Finset.Subset.rfl, Finset.subset_insert i β⟩
        rw [hw]; exact Ideal.mul_mem_right _ _ hvan
      have h2max : ¬ (∀ r ∈ Γ, ¬ (r ∣ pseudoMonomial α (insert i β))) := fun hbad2 ↦ by
        have hmem2 : (α, insert i β) ∈ badPairs := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h2disj, h2van, hbad2⟩
        have hle := hmax (α, insert i β) hmem2
        dsimp only at hle
        rw [Finset.card_insert_of_notMem hiβ] at hle
        omega
      push Not at h2max
      obtain ⟨r₂, hr₂Γ, hr₂dvd⟩ := h2max
      obtain ⟨σ₁, τ₁, hd₁, rfl⟩ := isSquarefreePseudoMonomial_iff.mp (hsq r₁ hr₁Γ)
      obtain ⟨σ₂, τ₂, hd₂, rfl⟩ := isSquarefreePseudoMonomial_iff.mp (hsq r₂ hr₂Γ)
      obtain ⟨hσ₁, hτ₁⟩ := (pseudoMonomial_dvd_iff h1disj).mp hr₁dvd
      obtain ⟨hσ₂, hτ₂⟩ := (pseudoMonomial_dvd_iff h2disj).mp hr₂dvd
      have hiσ₁ : i ∈ σ₁ := by
        by_contra hin
        have hsub : σ₁ ⊆ α := fun x hx ↦
          (Finset.mem_insert.mp (hσ₁ hx)).resolve_left fun hxe ↦ hin (hxe ▸ hx)
        exact hnd _ hr₁Γ ((pseudoMonomial_dvd_iff hαβ).mpr ⟨hsub, hτ₁⟩)
      have hiτ₂ : i ∈ τ₂ := by
        by_contra hin
        have hsub : τ₂ ⊆ β := fun x hx ↦
          (Finset.mem_insert.mp (hτ₂ hx)).resolve_left fun hxe ↦ hin (hxe ▸ hx)
        exact hnd _ hr₂Γ ((pseudoMonomial_dvd_iff hαβ).mpr ⟨hσ₂, hsub⟩)
      have hne12 : pseudoMonomial σ₁ τ₁ ≠ pseudoMonomial σ₂ τ₂ := fun heq ↦ by
        have hτ12 := ((pseudoMonomial_eq_pseudoMonomial_iff hd₁ hd₂).mp heq).2
        exact hiβ (hτ₁ (hτ12 ▸ hiτ₂))
      have hsep12 : separator (pseudoMonomial σ₁ τ₁) (pseudoMonomial σ₂ τ₂) = {i} := by
        ext j
        rw [mem_separator_pseudoMonomial_iff hd₁ hd₂, Finset.mem_singleton]
        constructor
        · rintro (⟨hj₁, hj₂⟩ | ⟨hj₂, hj₁⟩)
          · by_contra hji
            have hjα : j ∈ α := (Finset.mem_insert.mp (hσ₁ hj₁)).resolve_left hji
            have hjβ : j ∈ β := (Finset.mem_insert.mp (hτ₂ hj₂)).resolve_left hji
            exact Finset.disjoint_left.mp hαβ hjα hjβ
          · exact absurd (hτ₁ hj₁) (Finset.disjoint_left.mp hαβ (hσ₂ hj₂))
        · rintro rfl
          exact Or.inl ⟨hiσ₁, hiτ₂⟩
      obtain ⟨r, hrΓ, hrdvd⟩ := hsep σ₁ τ₁ σ₂ τ₂ hd₁ hd₂ hr₁Γ hr₂Γ hne12 i hsep12
      have herase_dvd : pseudoMonomial ((σ₁ ∪ σ₂).erase i) ((τ₁ ∪ τ₂).erase i) ∣
          pseudoMonomial α β := by
        rw [pseudoMonomial_dvd_iff hαβ]
        constructor
        · intro j hj
          obtain ⟨hji, hj12⟩ := Finset.mem_erase.mp hj
          rcases Finset.mem_union.mp hj12 with hj₁ | hj₂
          · exact (Finset.mem_insert.mp (hσ₁ hj₁)).resolve_left hji
          · exact hσ₂ hj₂
        · intro j hj
          obtain ⟨hji, hj12⟩ := Finset.mem_erase.mp hj
          rcases Finset.mem_union.mp hj12 with hj₁ | hj₂
          · exact hτ₁ hj₁
          · exact (Finset.mem_insert.mp (hτ₂ hj₂)).resolve_left hji
      exact hnd r hrΓ (hrdvd.trans herase_dvd)
  ext p
  rw [mem_canonicalForm_iff]
  constructor
  · rintro ⟨hp_sq, hp_van, hp_min⟩
    obtain ⟨α, β, hαβ, rfl⟩ := isSquarefreePseudoMonomial_iff.mp hp_sq
    obtain ⟨r, hrΓ, hr_dvd⟩ := hkey α β hαβ hp_van
    have hr_sq := hsq r hrΓ
    have hr_van : r ∈ vanishingIdeal C := by
      dsimp only [C]; exact subset_vanishingIdeal_zeroLocusCode _ hrΓ
    have hpr := hp_min r hr_sq hr_van hr_dvd
    rwa [eq_of_dvd_of_dvd_of_isSquarefreePseudoMonomial hp_sq hr_sq hpr hr_dvd]
  · intro hpΓ
    have hp_sq := hsq p hpΓ
    have hp_van : p ∈ vanishingIdeal C := by
      dsimp only [C]; exact subset_vanishingIdeal_zeroLocusCode _ hpΓ
    refine ⟨hp_sq, hp_van, fun q hq_sq hq_van hqp ↦ ?_⟩
    obtain ⟨α, β, hαβ, rfl⟩ := isSquarefreePseudoMonomial_iff.mp hq_sq
    obtain ⟨r, hrΓ, hr_dvd⟩ := hkey α β hαβ hq_van
    have hrp : r ∣ p := hr_dvd.trans hqp
    have heq : r = p := by
      by_contra hne
      exact hmin r hrΓ p hpΓ hne hrp
    exact heq ▸ hr_dvd

/-- Set-level separator characterization of canonical form sets (Geller–R.G., 2024). -/
theorem whencanonical_set {n : ℕ} (Γ : Finset (MvPolynomial (Fin n) (ZMod 2)))
    (hsq : ∀ p ∈ Γ, IsSquarefreePseudoMonomial p)
    (hmin : ∀ p ∈ Γ, ∀ q ∈ Γ, p ≠ q → ¬ (p ∣ q)) :
    IsCanonicalFormSet Γ ↔
      ∀ σ₁ τ₁ σ₂ τ₂ : Finset (Fin n),
        Disjoint σ₁ τ₁ → Disjoint σ₂ τ₂ →
        pseudoMonomial σ₁ τ₁ ∈ Γ → pseudoMonomial σ₂ τ₂ ∈ Γ →
        pseudoMonomial σ₁ τ₁ ≠ pseudoMonomial σ₂ τ₂ →
        ∀ i : Fin n, separator (pseudoMonomial σ₁ τ₁) (pseudoMonomial σ₂ τ₂) = {i} →
        ∃ r ∈ Γ, r ∣ pseudoMonomial ((σ₁ ∪ σ₂).erase i) ((τ₁ ∪ τ₂).erase i) := by
  constructor
  · rintro ⟨C, rfl⟩ σ₁ τ₁ σ₂ τ₂ hd₁ hd₂ h₁ h₂ _ i hsep
    have hdisj := disjoint_union_erase_of_separator_eq_singleton hd₁ hd₂ hsep
    have hisep : i ∈ separator (pseudoMonomial σ₁ τ₁) (pseudoMonomial σ₂ τ₂) := by
      simp [hsep]
    have hsep_cases := (mem_separator_pseudoMonomial_iff hd₁ hd₂ i).mp hisep
    have hr₀van : pseudoMonomial ((σ₁ ∪ σ₂).erase i) ((τ₁ ∪ τ₂).erase i) ∈ vanishingIdeal C := by
      rw [mem_vanishingIdeal_iff]
      intro c hc
      rw [eval_pseudoMonomial]
      have h10 := (mem_vanishingIdeal_iff.mp (mem_vanishingIdeal_of_mem_canonicalForm h₁)) c hc
      have h20 := (mem_vanishingIdeal_iff.mp (mem_vanishingIdeal_of_mem_canonicalForm h₂)) c hc
      have hfail : ¬ ((σ₁ ∪ σ₂).erase i ⊆ c ∧ Disjoint c ((τ₁ ∪ τ₂).erase i)) := by
        rintro ⟨hσc, hτc⟩
        have hcheck : ∀ {A₁ B₁ A₂ B₂ : Finset (Fin n)},
            Disjoint A₁ B₁ → Disjoint A₂ B₂ →
            MvPolynomial.eval (codewordVec c) (pseudoMonomial A₁ B₁) = 0 →
            MvPolynomial.eval (codewordVec c) (pseudoMonomial A₂ B₂) = 0 →
            ((A₁ ∪ A₂).erase i ⊆ c ∧ Disjoint c ((B₁ ∪ B₂).erase i)) →
            i ∈ A₁ ∧ i ∈ B₂ → False := by
          intro A₁ B₁ A₂ B₂ hAB₁ hAB₂ he₁ he₂ ⟨hAc, hBc⟩ ⟨hiA₁, hiB₂⟩
          rw [eval_pseudoMonomial] at he₁ he₂
          by_cases hic : i ∈ c
          · have hsub1 : A₁ ⊆ c ∧ Disjoint c B₁ := by
              refine ⟨fun j hj ↦ ?_, Finset.disjoint_left.mpr fun j hjc hjB ↦ ?_⟩
              · by_cases hji : j = i
                · exact hji ▸ hic
                · exact hAc (Finset.mem_erase.mpr ⟨hji, Finset.mem_union_left A₂ hj⟩)
              · have hji : j ≠ i := fun hje ↦ Finset.disjoint_left.mp hAB₁ hiA₁ (hje ▸ hjB)
                exact Finset.disjoint_left.mp hBc hjc
                  (Finset.mem_erase.mpr ⟨hji, Finset.mem_union_left B₂ hjB⟩)
            simp [hsub1] at he₁
          · have hsub2 : A₂ ⊆ c ∧ Disjoint c B₂ := by
              refine ⟨fun j hj ↦ ?_, Finset.disjoint_left.mpr fun j hjc hjB ↦ ?_⟩
              · have hji : j ≠ i := fun hje ↦ Finset.disjoint_left.mp hAB₂ (hje ▸ hj) hiB₂
                exact hAc (Finset.mem_erase.mpr ⟨hji, Finset.mem_union_right A₁ hj⟩)
              · by_cases hji : j = i
                · exact hic (hji ▸ hjc)
                · exact Finset.disjoint_left.mp hBc hjc
                    (Finset.mem_erase.mpr ⟨hji, Finset.mem_union_right B₁ hjB⟩)
            simp [hsub2] at he₂
        rcases hsep_cases with hcase | hcase
        · exact hcheck hd₁ hd₂ h10 h20 ⟨hσc, hτc⟩ hcase
        · have hσc' : (σ₂ ∪ σ₁).erase i ⊆ c := by simpa [Finset.union_comm] using hσc
          have hτc' : Disjoint c ((τ₂ ∪ τ₁).erase i) := by
            simpa [Finset.union_comm] using hτc
          exact hcheck hd₂ hd₁ h20 h10 ⟨hσc', hτc'⟩ hcase
      simp [hfail]
    exact exists_mem_canonicalForm_dvd_of_mem_vanishingIdeal
      (isSquarefreePseudoMonomial_pseudoMonomial hdisj) hr₀van
  · intro hsep
    exact ⟨zeroLocusCode (Γ : Set _), canonicalForm_zeroLocusCode_eq_of_separator Γ hsq hmin hsep⟩

/-- Polynomial-quotient separator characterization of canonical form sets (Geller–R.G., 2024). -/
theorem whencanonical {n : ℕ} (Γ : Finset (MvPolynomial (Fin n) (ZMod 2)))
    (hsq : ∀ p ∈ Γ, IsSquarefreePseudoMonomial p)
    (hmin : ∀ p ∈ Γ, ∀ q ∈ Γ, p ≠ q → ¬ (p ∣ q)) :
    (∃ C : NeuralCode n, canonicalForm C = Γ) ↔
      ∀ p ∈ Γ, ∀ q ∈ Γ, p ≠ q → ∀ i : Fin n, separator p q = {i} →
        ∃ r ∈ Γ, ∃ quot : MvPolynomial (Fin n) (ZMod 2),
          p * q = quot * (MvPolynomial.X i * (1 - MvPolynomial.X i)) ∧ r ∣ quot := by
  rw [← isCanonicalFormSet_iff, whencanonical_set Γ hsq hmin]
  constructor
  · intro h p hp q hq hne i hsep
    obtain ⟨σ₁, τ₁, hd₁, rfl⟩ := isSquarefreePseudoMonomial_iff.mp (hsq p hp)
    obtain ⟨σ₂, τ₂, hd₂, rfl⟩ := isSquarefreePseudoMonomial_iff.mp (hsq q hq)
    obtain ⟨r, hrΓ, hrdvd⟩ := h σ₁ τ₁ σ₂ τ₂ hd₁ hd₂ hp hq hne i hsep
    refine ⟨r, hrΓ, ?_⟩
    exact (exists_dvd_quot_iff_dvd_pseudoMonomial_erase hd₁ hd₂ hsep (hsq r hrΓ)).mpr hrdvd
  · intro h σ₁ τ₁ σ₂ τ₂ hd₁ hd₂ h₁ h₂ hne i hsep
    obtain ⟨r, hrΓ, hquot⟩ := h (pseudoMonomial σ₁ τ₁) h₁ (pseudoMonomial σ₂ τ₂) h₂ hne i hsep
    exact ⟨r, hrΓ, (exists_dvd_quot_iff_dvd_pseudoMonomial_erase hd₁ hd₂ hsep
      (hsq r hrΓ)).mp hquot⟩

theorem isCanonicalFormSet_iff_separator {n : ℕ} (Γ : Finset (MvPolynomial (Fin n) (ZMod 2)))
    (hsq : ∀ p ∈ Γ, IsSquarefreePseudoMonomial p)
    (hmin : ∀ p ∈ Γ, ∀ q ∈ Γ, p ≠ q → ¬ (p ∣ q)) :
    IsCanonicalFormSet Γ ↔
      ∀ p ∈ Γ, ∀ q ∈ Γ, p ≠ q → ∀ i : Fin n, separator p q = {i} →
        ∃ r ∈ Γ, ∃ quot : MvPolynomial (Fin n) (ZMod 2),
          p * q = quot * (MvPolynomial.X i * (1 - MvPolynomial.X i)) ∧ r ∣ quot :=
  (isCanonicalFormSet_iff).trans (whencanonical Γ hsq hmin)

/-- Unconditional joint-hypothesis witness instantiating `whencanonical` on `exampleCode1CFSet`. -/
theorem whencanonical_exampleCode1CFSet :
    (∀ p ∈ exampleCode1CFSet, IsSquarefreePseudoMonomial p) ∧
    (∀ p ∈ exampleCode1CFSet, ∀ q ∈ exampleCode1CFSet, p ≠ q → ¬ (p ∣ q)) ∧
    (∀ p ∈ exampleCode1CFSet, ∀ q ∈ exampleCode1CFSet, p ≠ q → ∀ i : Fin 4,
      separator p q = {i} → ∃ r ∈ exampleCode1CFSet, ∃ quot : MvPolynomial (Fin 4) (ZMod 2),
        p * q = quot * (MvPolynomial.X i * (1 - MvPolynomial.X i)) ∧ r ∣ quot) := by
  have hsq : ∀ p ∈ exampleCode1CFSet, IsSquarefreePseudoMonomial p := fun p hp ↦
    isSquarefreePseudoMonomial_of_mem_canonicalForm (canonicalForm_exampleCode1 ▸ hp)
  have hmin : ∀ p ∈ exampleCode1CFSet, ∀ q ∈ exampleCode1CFSet, p ≠ q → ¬ (p ∣ q) :=
    fun p hp q hq hne ↦ not_dvd_of_ne_of_mem_canonicalForm
      (canonicalForm_exampleCode1 ▸ hp) (canonicalForm_exampleCode1 ▸ hq) hne
  exact ⟨hsq, hmin, (whencanonical exampleCode1CFSet hsq hmin).mp
    ⟨exampleCode1, canonicalForm_exampleCode1⟩⟩

end Papers.arxiv_2603_10837
