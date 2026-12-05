module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Kovalyov, "A natural
   axiomatization of Büchi Arithmetic", arXiv:2605.28408, https://arxiv.org/abs/2605.28408v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28408.Automata
public import Papers.arxiv_2605_28408.Restriction

/-!
# Least-Element Scheme in $\mathsf{T}_{k,\mathrm{ind}}$, Automaton Constructions, and DFA Runs

This module develops the $P_k$-induction least-element scheme inside $\mathsf{T}_{k,\mathrm{ind}}$,
congruence and step-expansion characterizations of the semantic run predicate `mWRun`, the
automaton constructions theorem (`lemma_for_automaton_constructions`, parts (i)–(v) including
(iii')) inside both $\mathsf{T}_{k,\mathrm{ind}}$ and $\mathsf{T}_k$, and compositional DFA `mWRun`
and trailing-zero-invariance theorems (`IsTrailingZeroInvariant`) needed for formalizing
Büchi's theorem and completeness.

## Main declarations

- Least-element scheme in `T_k_ind k`: `mLeastElement_ind`, `least_element_scheme_ind`.
- Congruence and step expansion for `mWRun`: `mWRun_congr`, `mWRun_restrictEq_snoc_iff`,
  `mWRun_mul_k_iff`.
- Automaton constructions (semantic & syntactic): `mWRun_faProd_iff`, `mWRun_faDet_iff`,
  `mWRun_faProj_iff`, `mWRun_faProj_iff_ex`, `mWRun_faPad_iff`, `mWRun_exists_unique_of_isDFA`,
  `autoPart1Formula` .. `autoPart5Formula`, `autoPart1Sentence` .. `autoPart5Sentence`,
  `hilbertProves_autoPart1_ind` .. `hilbertProves_autoPart5_ind`,
  `hilbertProves_autoPart1` .. `hilbertProves_autoPart5`, `automatonConstructionsSentence`,
  `lemma_for_automaton_constructions_ind`, `lemma_for_automaton_constructions`.
- Compositional DFA `mWRun` and trailing-zero invariance: `mWRun_dfaComap_iff`,
  `mWRun_prodInter_iff`, `mWRun_compl_iff`, `mWRun_projectLast_iff`, `IsTrailingZeroInvariant`,
  `isTrailingZeroInvariant_def`, `isTrailingZeroInvariant_iff`, `isTrailingZeroInvariant_comap`,
  `isTrailingZeroInvariant_prodInter`, `isTrailingZeroInvariant_compl`,
  `isTrailingZeroInvariant_projectLast`, `exists_mWRun_accept_iff_of_isTrailingZeroInvariant`.

## Source correspondence

- `paper__1_.tex`: Section 3 (`lemma_for_automaton_constructions`,
  `remark_on_induction`) and Appendix A (proof of `lemma_for_automaton_constructions`(iii)).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_28408

open FirstOrder FirstOrder.Language Structure BoundedFormula

private lemma hilbertProves_sentence_of_forall_models {T : L_BA.Theory} {σ : L_BA.Sentence}
    (h : ∀ (M : Type) [L_BA.Structure M] [Nonempty M] [M ⊨ T], M ⊨ σ) :
    T.HilbertProves σ := by
  refine hilbertProves_of_forall_models fun M _ _ _ xs ↦ ?_
  have hv : (Empty.elim : Empty → M) = default := Subsingleton.elim _ _
  have hxs : xs = default := Subsingleton.elim _ _
  rw [hv, hxs]
  exact h M

/-! ### 1. Least-Element Principle in `T_k_ind` -/

section LeastElementInd

private def leastElementIndFormula {n : ℕ} (φ : L_BA.BoundedFormula Empty (n + 1)) :
    L_BA.BoundedFormula Empty (n + 1) :=
  bdAllLt' &(Fin.last n)
    (pkFormula &(Fin.last (n + 1)) ⟹
      ∼(φ.substBound (Fin.snoc (fun i : Fin n ↦ &(Fin.castSucc (Fin.castSucc i)))
        &(Fin.last (n + 1)))))

private lemma isDelta0_leastElementIndFormula {n : ℕ}
    {φ : L_BA.BoundedFormula Empty (n + 1)} (hφ : IsDelta0 φ) :
    IsDelta0 (leastElementIndFormula φ) :=
  isDelta0_bdAllLt' _
    (isDelta0_imp (isDelta0_pkFormula _) (isDelta0_not (isDelta0_substBound hφ _)))

private lemma realize_leastElementIndFormula {M : Type*} [L_BA.Structure M] {n : ℕ}
    (φ : L_BA.BoundedFormula Empty (n + 1)) (ys : Fin n → M) (d : M) :
    (leastElementIndFormula φ).Realize Empty.elim (Fin.snoc ys d) ↔
      ∀ d' : M, mLt M d' d → mPk M d' → ¬ φ.Realize Empty.elim (Fin.snoc ys d') := by
  rw [leastElementIndFormula]
  simp only [realize_bdAllLt'_mLt, realize_imp, realize_pkFormula, realize_not,
    realize_substBound, Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  refine forall_congr' fun d' ↦ imp_congr Iff.rfl (imp_congr Iff.rfl ?_)
  have hvec : (fun r : Fin (n + 1) ↦ Term.realize
      (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ys d) d'))
      (@Fin.snoc n (fun _ ↦ L_BA.Term (Empty ⊕ Fin (n + 2)))
        (fun i : Fin n ↦ Term.var (Sum.inr i.castSucc.castSucc))
        (Term.var (Sum.inr (Fin.last (n + 1)))) r)) =
      Fin.snoc ys d' := by
    funext r
    refine Fin.lastCases (by simp) (fun i ↦ by simp) r
  rw [hvec]

/-- Least-element principle on `P_k` for $\Delta_0$-formulas in any model `M ⊨ T_k_ind k`. -/
theorem mLeastElement_ind (k : ℕ) (M : Type*) [L_BA.Structure M] [M ⊨ T_k_ind k] (hk : 2 ≤ k)
    {n : ℕ} (φ : L_BA.BoundedFormula Empty (n + 1)) (hφ : IsDelta0 φ) (ys : Fin n → M)
    (hex : ∃ d : M, mPk M d ∧ φ.Realize Empty.elim (Fin.snoc ys d)) :
    ∃ d₀ : M, mPk M d₀ ∧ φ.Realize Empty.elim (Fin.snoc ys d₀) ∧
      ∀ d' : M, mLt M d' d₀ → mPk M d' → ¬ φ.Realize Empty.elim (Fin.snoc ys d') := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  obtain ⟨d, hd, hφd⟩ := hex
  by_contra hno
  push Not at hno
  have hind : ∀ d' : M, mPk M d' →
      (leastElementIndFormula φ).Realize Empty.elim (Fin.snoc ys d') := by
    refine mIndSchema k M (leastElementIndFormula φ) (isDelta0_leastElementIndFormula hφ) ys ?_ ?_
    · rw [realize_leastElementIndFormula]
      intro d' hd'lt hd'pk _
      exact hd'lt.2 (mOne_le_of_pos k M hd'pk.1)
    · intro d0 hd0_pk ih
      rw [realize_leastElementIndFormula] at ih ⊢
      have hnot0 : ¬ φ.Realize Empty.elim (Fin.snoc ys d0) := by
        intro hφ0
        obtain ⟨d', hd'lt, hd'pk, hφd'⟩ := hno d0 hd0_pk hφ0
        exact ih d' hd'lt hd'pk hφd'
      intro d' hd'lt hd'pk
      have hd'le : mLe M d' d0 := (mPk_lt_mul_k_iff_le k M hk hd0_pk hd'pk).mp hd'lt
      rcases mLt_or_eq_of_mLe k M hd'le with hlt | rfl
      · exact ih d' hlt hd'pk
      · exact hnot0
  have hbelow := (realize_leastElementIndFormula φ ys d).mp (hind d hd)
  obtain ⟨d', hd'lt, hd'pk, hφd'⟩ := hno d hd hφd
  exact hbelow d' hd'lt hd'pk hφd'

/-- Least-element scheme on `P_k` for $\Delta_0$-formulas in `T_k_ind k`. -/
theorem least_element_scheme_ind {k : ℕ} (hk : 2 ≤ k) {n : ℕ}
    (φ : L_BA.BoundedFormula Empty (n + 1)) (hφ : IsDelta0 φ) :
    (T_k_ind k).HilbertProves (leastElementAx φ) := by
  refine hilbertProves_sentence_of_forall_models fun M _ _ _ ↦ ?_
  rw [realize_leastElementAx]
  exact mLeastElement_ind k M hk φ hφ

end LeastElementInd

/-! ### 2. Congruence and Step Expansion for `mWRun` -/

section WRunStep

/-- Two input tuples with identical base-`k` digits below `d` admit the exact same `mWRun`
witnesses up to `d`. -/
theorem mWRun_congr {k m : ℕ} {M : Type*} [L_BA.Structure M] {Q : Type}
    (A : FiniteAutomaton (Fin m → Fin k) Q) (q₁ : Q) {xs xs' : Fin m → M} {d : M}
    (h : ∀ d' : M, mPk M d' → mLt M d' d → ∀ i : Fin m, ∀ a : Fin k,
      mDigitEq M (xs i) d' a.1 ↔ mDigitEq M (xs' i) d' a.1) :
    mWRun k M A q₁ xs d ↔ mWRun k M A q₁ xs' d := by
  rw [mWRun_def, mWRun_def]
  refine and_congr Iff.rfl (exists_congr fun w ↦
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))))
  refine forall_congr' fun d' ↦ imp_congr_right fun hd'lt ↦ imp_congr_right fun hd'pk ↦ ?_
  refine forall_congr' fun q ↦ imp_congr Iff.rfl (exists_congr fun a ↦
    exists_congr fun q' ↦ and_congr Iff.rfl (and_congr Iff.rfl ?_))
  refine forall_congr' fun i ↦ h d' hd'pk hd'lt i (a i)

/-- Restricting the last coordinate `y` to `d` preserves `mWRun k M A q₁ (Fin.snoc xs y) d`. -/
theorem mWRun_restrictEq_snoc_iff {k m : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_ind k] {Q : Type} (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) (q₁ : Q)
    (xs : Fin m → M) {y y' d : M} (hres : mRestrictEq M y d y') :
    mWRun k M A q₁ (Fin.snoc xs y) d ↔ mWRun k M A q₁ (Fin.snoc xs y') d := by
  refine mWRun_congr A q₁ fun d' hd'pk hd'lt i a ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last] using mRestrictEq_mDigitEq_iff k M hk hd'pk hd'lt hres a
  · simp only [Fin.snoc_castSucc]

/-- One-step expansion of `mWRun` from `d` to `k * d` in any model of `T_k_ind k` (`2 ≤ k`),
without requiring finiteness of `Q`. -/
theorem mWRun_mul_k_iff {k m : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M] [M ⊨ T_k_ind k]
    {Q : Type} (A : FiniteAutomaton (Fin m → Fin k) Q) (q₁ : Q) (xs : Fin m → M)
    {d : M} (hd : mPk M d) :
    mWRun k M A q₁ xs (mMulNat M k d) ↔
      ∃ (q : Q) (a : Fin m → Fin k),
        mWRun k M A q xs d ∧ q₁ ∈ A.step q a ∧ ∀ i : Fin m, mDigitEq M (xs i) d (a i).1 := by
  classical
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  have h10 : (⟨1, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ := by
    intro heq; exact Nat.one_ne_zero (congrArg Fin.val heq)
  have hkd_pk : mPk M (mMulNat M k d) := mPk_mul_k k M hk hd
  have hd_lt_kd : mLt M d (mMulNat M k d) := mLt_mul_k k M hk hd.1
  constructor
  · intro hrun
    rcases (mWRun_def k M A q₁ xs (mMulNat M k d)).mp hrun with
      ⟨_, w, _, hw_uniq, hw_start, hw_q1, hw_step⟩
    obtain ⟨q, hq_dig, _⟩ := hw_uniq d hd_lt_kd.1 hd
    obtain ⟨a, q', hq'step, hq'dig, hxs_d⟩ := hw_step d hd_lt_kd hd q hq_dig
    obtain ⟨r₀, _, hr₀_others⟩ := hw_uniq (mMulNat M k d) (mLe_refl k M _) hkd_pk
    have hq'_eq : q' = r₀ := by
      by_contra hne
      exact mDigitEq_unique_of_fin k M h10 hq'dig (hr₀_others q' hne)
    have hq₁_eq : q₁ = r₀ := by
      by_contra hne
      exact mDigitEq_unique_of_fin k M h10 hw_q1 (hr₀_others q₁ hne)
    have hq'q₁ : q' = q₁ := hq'_eq.trans hq₁_eq.symm
    subst hq'q₁
    let w' : Q → M := fun r ↦ Classical.choose (exists_mRestrictEq k M hk hkd_pk (x := w r))
    have hw'_res : ∀ r : Q, mRestrictEq M (w r) (mMulNat M k d) (w' r) := fun r ↦
      (Classical.choose_spec (exists_mRestrictEq k M hk hkd_pk (x := w r))).2
    refine ⟨q, a, (mWRun_def k M A q xs d).mpr ⟨hd, w', ?_, ?_, ?_, ?_, ?_⟩, hq'step, hxs_d⟩
    · exact fun r ↦ ((mRestrictEq_def M _ _ _).mp (hw'_res r)).2.1
    · intro d' hd'd hd'pk
      have hd'_kd : mLe M d' (mMulNat M k d) := mLe_trans k M hd'd hd_lt_kd.1
      obtain ⟨r, hr1, hr0⟩ := hw_uniq d' hd'_kd hd'pk
      refine ⟨r, (mDigitEq_mRestrictEq_of_le k M hk (hw'_res r) hd'pk hd'd
          ⟨1, by omega⟩).mpr hr1, fun r' hr' ↦ ?_⟩
      exact (mDigitEq_mRestrictEq_of_le k M hk (hw'_res r') hd'pk hd'd
        ⟨0, by omega⟩).mpr (hr0 r' hr')
    · exact (mDigitEq_mRestrictEq_of_le k M hk (hw'_res A.start) (mPk_one k M)
        (mOne_le_of_pos k M hd.1) ⟨1, by omega⟩).mpr hw_start
    · exact (mDigitEq_mRestrictEq_of_le k M hk (hw'_res q) hd (mLe_refl k M d)
        ⟨1, by omega⟩).mpr hq_dig
    · intro d' hd'lt hd'pk r hr_dig
      have hr_w : mDigitEq M (w r) d' 1 :=
        (mDigitEq_mRestrictEq_of_le k M hk (hw'_res r) hd'pk hd'lt.1 ⟨1, by omega⟩).mp hr_dig
      have hd'_lt_kd : mLt M d' (mMulNat M k d) := mLt_trans k M hd'lt hd_lt_kd
      obtain ⟨a', r', hr'step, hr'dig, hxs_d'⟩ := hw_step d' hd'_lt_kd hd'pk r hr_w
      have hkd'_le_d : mLe M (mMulNat M k d') d := (mPk_lt_iff_mul_k_le k M hk hd'pk hd).mp hd'lt
      refine ⟨a', r', hr'step, ?_, hxs_d'⟩
      exact (mDigitEq_mRestrictEq_of_le k M hk (hw'_res r') (mPk_mul_k k M hk hd'pk)
        hkd'_le_d ⟨1, by omega⟩).mpr hr'dig
  · rintro ⟨q, a, hrun, hq₁_step, hxs_d⟩
    rcases (mWRun_def k M A q xs d).mp hrun with
      ⟨_, w, hw_bd, hw_uniq, hw_start, hw_q, hw_step⟩
    let w' : Q → M := fun r ↦ if r = q₁ then mAdd M (w r) (mMulNat M k d) else w r
    have hw'_add_eq : ∀ r : Q, mAdd M (w r) (mMulNat M k d) =
        mAdd M (w r) (mMulNat M 1 (mMulNat M k d)) := fun r ↦ by
      rw [mMulNat_one k M]
    have hw'_dig_le : ∀ (r : Q) {d' : M}, mPk M d' → mLe M d' d → ∀ b : Fin k,
        mDigitEq M (w' r) d' b.1 ↔ mDigitEq M (w r) d' b.1 := by
      intro r d' hd'pk hd'd b
      dsimp only [w']
      split_ifs with hr
      · have hd'_lt_kd : mLt M d' (mMulNat M k d) := mLt_of_mLe_of_mLt k M hd'd hd_lt_kd
        rw [hw'_add_eq r]
        exact mDigitEq_add_mul_of_lt k M hk 1 hkd_pk (hw_bd r) hd'pk hd'_lt_kd b
      · rfl
    have hw'_q1_kd : mDigitEq M (w' q₁) (mMulNat M k d) 1 := by
      dsimp only [w']
      simp only [↓reduceIte, hw'_add_eq q₁]
      exact mDigitEq_add_mul_k k M 1 hkd_pk (hw_bd q₁)
    have hw'_ne_kd : ∀ r : Q, r ≠ q₁ → mDigitEq M (w' r) (mMulNat M k d) 0 := by
      intro r hr
      dsimp only [w']
      split_ifs with h
      · exact absurd h hr
      · exact mDigitEq_zero_of_lt k M (hw_bd r) hkd_pk
    refine (mWRun_def k M A q₁ xs (mMulNat M k d)).mpr ⟨hkd_pk, w', ?_, ?_, ?_, hw'_q1_kd, ?_⟩
    · intro r
      dsimp only [w']
      split_ifs with hr
      · have h1 : mLt M (mAdd M (w r) (mMulNat M k d))
            (mAdd M (mMulNat M k d) (mMulNat M k d)) :=
          mAdd_lt_add_right k M (hw_bd r) (mMulNat M k d)
        have h2 : mAdd M (mMulNat M k d) (mMulNat M k d) = mMulNat M 2 (mMulNat M k d) := by
          rw [mMulNat_succ, mMulNat_one k M]
        have h3 : mLe M (mMulNat M 2 (mMulNat M k d)) (mMulNat M k (mMulNat M k d)) :=
          mMulNat_le_mulNat k M hk (mMulNat M k d)
        exact mLt_of_mLt_of_mLe k M (h2 ▸ h1) h3
      · exact mLt_trans k M (hw_bd r) (mLt_mul_k k M hk hkd_pk.1)
    · intro d' hd'_le_kd hd'pk
      rcases mLt_or_eq_of_mLe k M hd'_le_kd with hd'_lt_kd | heq
      · have hd'd : mLe M d' d := (mPk_lt_mul_k_iff_le k M hk hd hd'pk).mp hd'_lt_kd
        obtain ⟨r, hr1, hr0⟩ := hw_uniq d' hd'd hd'pk
        refine ⟨r, (hw'_dig_le r hd'pk hd'd ⟨1, by omega⟩).mpr hr1, fun r' hr' ↦ ?_⟩
        exact (hw'_dig_le r' hd'pk hd'd ⟨0, by omega⟩).mpr (hr0 r' hr')
      · subst heq; exact ⟨q₁, hw'_q1_kd, hw'_ne_kd⟩
    · exact (hw'_dig_le A.start (mPk_one k M) (mOne_le_of_pos k M hd.1)
        ⟨1, by omega⟩).mpr hw_start
    · intro d' hd'_lt_kd hd'pk r hr_dig
      have hd'd : mLe M d' d := (mPk_lt_mul_k_iff_le k M hk hd hd'pk).mp hd'_lt_kd
      have hr_w : mDigitEq M (w r) d' 1 :=
        (hw'_dig_le r hd'pk hd'd ⟨1, by omega⟩).mp hr_dig
      rcases mLt_or_eq_of_mLe k M hd'd with hd'lt | heq
      · obtain ⟨a', r', hr'step, hr'dig, hxs_d'⟩ := hw_step d' hd'lt hd'pk r hr_w
        have hkd'_le_d : mLe M (mMulNat M k d') d :=
          (mPk_lt_iff_mul_k_le k M hk hd'pk hd).mp hd'lt
        exact ⟨a', r', hr'step,
          (hw'_dig_le r' (mPk_mul_k k M hk hd'pk) hkd'_le_d ⟨1, by omega⟩).mpr hr'dig, hxs_d'⟩
      · subst heq
        obtain ⟨s, _, hs_others⟩ := hw_uniq d' (mLe_refl k M d') hd'pk
        have hqs : q = s := by
          by_contra hne
          exact mDigitEq_unique_of_fin k M h10 hw_q (hs_others q hne)
        have hrs : r = s := by
          by_contra hne
          exact mDigitEq_unique_of_fin k M h10 hr_w (hs_others r hne)
        have hrq : r = q := hrs.trans hqs.symm
        subst hrq
        exact ⟨a, q₁, hq₁_step, hw'_q1_kd, hxs_d⟩

end WRunStep

/-! ### 3. Lemma for Automaton Constructions (`lemma_for_automaton_constructions`) -/

section AutomatonConstructionsLemma

/-- Formula for product-automaton construction (i):
`P_k(d) → ⋀_{q, q'} (W_{A×A', (q, q')}(x̄, d) ↔ W_{A, q} ∧ W_{A', q'})`. -/
noncomputable def autoPart1Formula (k : ℕ) {m : ℕ} {Q Q' : Type} [Fintype Q] [Fintype Q']
    (A : FiniteAutomaton (Fin m → Fin k) Q) (A' : FiniteAutomaton (Fin m → Fin k) Q') :
    L_BA.BoundedFormula Empty (m + 1) :=
  pkFormula &(Fin.last m) ⟹
    BoundedFormula.iInf fun p : Q × Q' ↦
      wFormula k m (faProd A A') p ⇔ (wFormula k m A p.1 ⊓ wFormula k m A' p.2)

/-- Definitional unfolding of `autoPart1Formula`. -/
theorem autoPart1Formula_def (k : ℕ) {m : ℕ} {Q Q' : Type} [Fintype Q] [Fintype Q']
    (A : FiniteAutomaton (Fin m → Fin k) Q) (A' : FiniteAutomaton (Fin m → Fin k) Q') :
    autoPart1Formula k A A' =
      (pkFormula &(Fin.last m) ⟹
        BoundedFormula.iInf fun p : Q × Q' ↦
          wFormula k m (faProd A A') p ⇔ (wFormula k m A p.1 ⊓ wFormula k m A' p.2)) := rfl

/-- Universal sentence for product-automaton construction (i). -/
noncomputable def autoPart1Sentence (k : ℕ) {m : ℕ} {Q Q' : Type} [Fintype Q] [Fintype Q']
    (A : FiniteAutomaton (Fin m → Fin k) Q) (A' : FiniteAutomaton (Fin m → Fin k) Q') :
    L_BA.Sentence :=
  (autoPart1Formula k A A').alls

/-- Definitional unfolding of `autoPart1Sentence`. -/
theorem autoPart1Sentence_def (k : ℕ) {m : ℕ} {Q Q' : Type} [Fintype Q] [Fintype Q']
    (A : FiniteAutomaton (Fin m → Fin k) Q) (A' : FiniteAutomaton (Fin m → Fin k) Q') :
    autoPart1Sentence k A A' = (autoPart1Formula k A A').alls := rfl

/-- Formula for determinization construction (ii):
`P_k(d) → ⋀_q (W_{A, q}(x̄, d) ↔ ⋁_{q ∈ H} W_{det(A), H}(x̄, d))`. -/
noncomputable def autoPart2Formula (k : ℕ) {m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) :
    L_BA.BoundedFormula Empty (m + 1) :=
  pkFormula &(Fin.last m) ⟹
    BoundedFormula.iInf fun q : Q ↦
      wFormula k m A q ⇔
        BoundedFormula.iSup fun H : {H : Set Q // q ∈ H} ↦
          wFormula k m (DFA.toFA (faDet A)) H.1

/-- Definitional unfolding of `autoPart2Formula`. -/
theorem autoPart2Formula_def (k : ℕ) {m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) :
    autoPart2Formula k A =
      (pkFormula &(Fin.last m) ⟹
        BoundedFormula.iInf fun q : Q ↦
          wFormula k m A q ⇔
            BoundedFormula.iSup fun H : {H : Set Q // q ∈ H} ↦
              wFormula k m (DFA.toFA (faDet A)) H.1) := rfl

/-- Universal sentence for determinization construction (ii). -/
noncomputable def autoPart2Sentence (k : ℕ) {m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) : L_BA.Sentence :=
  (autoPart2Formula k A).alls

/-- Definitional unfolding of `autoPart2Sentence`. -/
theorem autoPart2Sentence_def (k : ℕ) {m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) :
    autoPart2Sentence k A = (autoPart2Formula k A).alls := rfl

/-- Formula for bounded projection construction (iii):
`P_k(d) → ⋀_q (W_{pr(A), q}(x̄, d) ↔ ∃ y < d, W_{A, q}(x̄, y, d))`. -/
noncomputable def autoPart3Formula (k : ℕ) {m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) :
    L_BA.BoundedFormula Empty (m + 1) :=
  pkFormula &(Fin.last m) ⟹
    BoundedFormula.iInf fun q : Q ↦
      wFormula k m (faProj A) q ⇔
        bdExLt' &(Fin.last m)
          (wFormulaApp k A q
            (Fin.snoc (fun i : Fin m ↦ &(Fin.castSucc (Fin.castSucc i))) &(Fin.last (m + 1)))
            &(Fin.castSucc (Fin.last m)))

/-- Definitional unfolding of `autoPart3Formula`. -/
theorem autoPart3Formula_def (k : ℕ) {m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) :
    autoPart3Formula k A =
      (pkFormula &(Fin.last m) ⟹
        BoundedFormula.iInf fun q : Q ↦
          wFormula k m (faProj A) q ⇔
            bdExLt' &(Fin.last m)
              (wFormulaApp k A q
                (Fin.snoc (fun i : Fin m ↦ &(Fin.castSucc (Fin.castSucc i)))
                  &(Fin.last (m + 1)))
                &(Fin.castSucc (Fin.last m)))) := rfl

/-- Universal sentence for bounded projection construction (iii). -/
noncomputable def autoPart3Sentence (k : ℕ) {m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) : L_BA.Sentence :=
  (autoPart3Formula k A).alls

/-- Definitional unfolding of `autoPart3Sentence`. -/
theorem autoPart3Sentence_def (k : ℕ) {m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) :
    autoPart3Sentence k A = (autoPart3Formula k A).alls := rfl

/-- Formula for unbounded projection construction (iii'):
`P_k(d) → ⋀_q (W_{pr(A), q}(x̄, d) ↔ ∃ y, W_{A, q}(x̄, y, d))`. -/
noncomputable def autoPart3'Formula (k : ℕ) {m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) :
    L_BA.BoundedFormula Empty (m + 1) :=
  pkFormula &(Fin.last m) ⟹
    BoundedFormula.iInf fun q : Q ↦
      wFormula k m (faProj A) q ⇔
        ∃' (wFormulaApp k A q
          (Fin.snoc (fun i : Fin m ↦ &(Fin.castSucc (Fin.castSucc i))) &(Fin.last (m + 1)))
          &(Fin.castSucc (Fin.last m)))

/-- Definitional unfolding of `autoPart3'Formula`. -/
theorem autoPart3'Formula_def (k : ℕ) {m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) :
    autoPart3'Formula k A =
      (pkFormula &(Fin.last m) ⟹
        BoundedFormula.iInf fun q : Q ↦
          wFormula k m (faProj A) q ⇔
            ∃' (wFormulaApp k A q
              (Fin.snoc (fun i : Fin m ↦ &(Fin.castSucc (Fin.castSucc i))) &(Fin.last (m + 1)))
              &(Fin.castSucc (Fin.last m)))) := rfl

/-- Universal sentence for unbounded projection construction (iii'). -/
noncomputable def autoPart3'Sentence (k : ℕ) {m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) : L_BA.Sentence :=
  (autoPart3'Formula k A).alls

/-- Definitional unfolding of `autoPart3'Sentence`. -/
theorem autoPart3'Sentence_def (k : ℕ) {m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) :
    autoPart3'Sentence k A = (autoPart3'Formula k A).alls := rfl

/-- Formula for coordinate-padding construction (iv):
`P_k(d) → ⋀_q (W_{A, q}(x̄, d) ↔ W_{A^{+n}, q}(x̄, ȳ, d))`. -/
noncomputable def autoPart4Formula (k : ℕ) {m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) (n : ℕ) :
    L_BA.BoundedFormula Empty (m + n + 1) :=
  pkFormula &(Fin.last (m + n)) ⟹
    BoundedFormula.iInf fun q : Q ↦
      wFormulaApp k A q (fun i : Fin m ↦ &(Fin.castAdd n i).castSucc) &(Fin.last (m + n)) ⇔
        wFormula k (m + n) (faPad A n) q

/-- Definitional unfolding of `autoPart4Formula`. -/
theorem autoPart4Formula_def (k : ℕ) {m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) (n : ℕ) :
    autoPart4Formula k A n =
      (pkFormula &(Fin.last (m + n)) ⟹
        BoundedFormula.iInf fun q : Q ↦
          wFormulaApp k A q (fun i : Fin m ↦ &(Fin.castAdd n i).castSucc) &(Fin.last (m + n)) ⇔
            wFormula k (m + n) (faPad A n) q) := rfl

/-- Universal sentence for coordinate-padding construction (iv). -/
noncomputable def autoPart4Sentence (k : ℕ) {m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) (n : ℕ) : L_BA.Sentence :=
  (autoPart4Formula k A n).alls

/-- Definitional unfolding of `autoPart4Sentence`. -/
theorem autoPart4Sentence_def (k : ℕ) {m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) (n : ℕ) :
    autoPart4Sentence k A n = (autoPart4Formula k A n).alls := rfl

/-- Formula for DFA run uniqueness (v):
`P_k(d) → ⋁_q (W_{A, q}(x̄, d) ∧ ⋀_{q' ≠ q} ¬ W_{A, q'}(x̄, d))`. -/
noncomputable def autoPart5Formula (k : ℕ) {m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) : L_BA.BoundedFormula Empty (m + 1) :=
  pkFormula &(Fin.last m) ⟹
    BoundedFormula.iSup fun q : Q ↦
      wFormula k m A q ⊓ BoundedFormula.iInf fun q' : {q' : Q // q' ≠ q} ↦ ∼(wFormula k m A q'.1)

/-- Definitional unfolding of `autoPart5Formula`. -/
theorem autoPart5Formula_def (k : ℕ) {m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) :
    autoPart5Formula k A =
      (pkFormula &(Fin.last m) ⟹
        BoundedFormula.iSup fun q : Q ↦
          wFormula k m A q ⊓
            BoundedFormula.iInf fun q' : {q' : Q // q' ≠ q} ↦ ∼(wFormula k m A q'.1)) := rfl

/-- Universal sentence for DFA run uniqueness (v). -/
noncomputable def autoPart5Sentence (k : ℕ) {m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) : L_BA.Sentence :=
  (autoPart5Formula k A).alls

/-- Definitional unfolding of `autoPart5Sentence`. -/
theorem autoPart5Sentence_def (k : ℕ) {m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) :
    autoPart5Sentence k A = (autoPart5Formula k A).alls := rfl

/-- Conjunction of all six parts of `lemma_for_automaton_constructions`. -/
noncomputable def automatonConstructionsSentence (k : ℕ) {m : ℕ} {Q Q' : Type}
    [Fintype Q] [Fintype Q']
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q)
    (A' : FiniteAutomaton (Fin (m + 1) → Fin k) Q') (n : ℕ) : L_BA.Sentence :=
  autoPart1Sentence k A A' ⊓ autoPart2Sentence k A ⊓ autoPart3Sentence k A ⊓
    autoPart3'Sentence k A ⊓ autoPart4Sentence k A n ⊓ autoPart5Sentence k A

/-- Definitional unfolding of `automatonConstructionsSentence`. -/
theorem automatonConstructionsSentence_def (k : ℕ) {m : ℕ} {Q Q' : Type}
    [Fintype Q] [Fintype Q']
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q)
    (A' : FiniteAutomaton (Fin (m + 1) → Fin k) Q') (n : ℕ) :
    automatonConstructionsSentence k A A' n =
      (autoPart1Sentence k A A' ⊓ autoPart2Sentence k A ⊓ autoPart3Sentence k A ⊓
        autoPart3'Sentence k A ⊓ autoPart4Sentence k A n ⊓ autoPart5Sentence k A) := rfl

private lemma isDelta0_autoPart1Ind {k m : ℕ} {Q Q' : Type} [Fintype Q] [Fintype Q']
    (A : FiniteAutomaton (Fin m → Fin k) Q) (A' : FiniteAutomaton (Fin m → Fin k) Q') :
    IsDelta0 (BoundedFormula.iInf fun p : Q × Q' ↦
      wFormula k m (faProd A A') p ⇔ (wFormula k m A p.1 ⊓ wFormula k m A' p.2)) :=
  isDelta0_iInf fun _ ↦ isDelta0_iff_connective (isDelta0_wFormula _ _ _ _)
    (isDelta0_inf (isDelta0_wFormula _ _ _ _) (isDelta0_wFormula _ _ _ _))

private lemma mWRun_faProd_of_mPk {k m : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_ind k] {Q Q' : Type} [Finite Q] [Finite Q']
    (A : FiniteAutomaton (Fin m → Fin k) Q) (A' : FiniteAutomaton (Fin m → Fin k) Q')
    (q : Q) (q' : Q') (xs : Fin m → M) {d : M} (hd : mPk M d) :
    mWRun k M (faProd A A') (q, q') xs d ↔ mWRun k M A q xs d ∧ mWRun k M A' q' xs d := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype Q' := Fintype.ofFinite Q'
  let φ : L_BA.BoundedFormula Empty (m + 1) := BoundedFormula.iInf fun p : Q × Q' ↦
    wFormula k m (faProd A A') p ⇔ (wFormula k m A p.1 ⊓ wFormula k m A' p.2)
  have hreal : ∀ d' : M, φ.Realize Empty.elim (Fin.snoc xs d') ↔
      ∀ p : Q × Q', mWRun k M (faProd A A') p xs d' ↔
        mWRun k M A p.1 xs d' ∧ mWRun k M A' p.2 xs d' := fun d' ↦ by
    simp only [φ, realize_iInf, realize_iff, realize_inf, realize_wFormula]
  have hind : ∀ d' : M, mPk M d' → φ.Realize Empty.elim (Fin.snoc xs d') := by
    refine mIndSchema k M φ (isDelta0_autoPart1Ind A A') xs ?_ ?_
    · rw [hreal]
      rintro ⟨r, r'⟩
      rw [mWRun_one_iff hk M, mWRun_one_iff hk M, mWRun_one_iff hk M, faProd_def]
      exact Prod.ext_iff
    · intro d0 hd0 ih
      rw [hreal] at ih ⊢
      rintro ⟨r, r'⟩
      rw [mWRun_mul_k_iff hk M _ _ _ hd0, mWRun_mul_k_iff hk M _ _ _ hd0,
        mWRun_mul_k_iff hk M _ _ _ hd0]
      constructor
      · rintro ⟨⟨s, s'⟩, a, hs_run, hr_step, hxs_d⟩
        have hs' := (ih (s, s')).mp hs_run
        rw [faProd_def] at hr_step
        exact ⟨⟨s, a, hs'.1, hr_step.1, hxs_d⟩, ⟨s', a, hs'.2, hr_step.2, hxs_d⟩⟩
      · rintro ⟨⟨s, a, hs, hr, hxa⟩, ⟨s', a', hs', hr', hxa'⟩⟩
        have ha_eq : a = a' := funext fun i ↦ by
          by_contra hne
          exact mDigitEq_unique_of_fin k M hne (hxa i) (hxa' i)
        subst ha_eq
        refine ⟨(s, s'), a, (ih (s, s')).mpr ⟨hs, hs'⟩, ?_, hxa⟩
        rw [faProd_def]
        exact ⟨hr, hr'⟩
  exact (hreal d).mp (hind d hd) (q, q')

/-- Product automaton run equivalence in models of `T_k_ind k`. -/
theorem mWRun_faProd_iff {k m : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M] [M ⊨ T_k_ind k]
    {Q Q' : Type} [Finite Q] [Finite Q']
    (A : FiniteAutomaton (Fin m → Fin k) Q) (A' : FiniteAutomaton (Fin m → Fin k) Q')
    (q : Q) (q' : Q') (xs : Fin m → M) (d : M) :
    mWRun k M (faProd A A') (q, q') xs d ↔ mWRun k M A q xs d ∧ mWRun k M A' q' xs d := by
  by_cases hd : mPk M d
  · exact mWRun_faProd_of_mPk hk M A A' q q' xs hd
  · constructor
    · intro h; exact absurd ((mWRun_def k M _ _ _ _).mp h).1 hd
    · rintro ⟨h, _⟩; exact absurd ((mWRun_def k M _ _ _ _).mp h).1 hd

private lemma isDelta0_autoPart2Ind {k m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) :
    IsDelta0 (BoundedFormula.iInf fun q : Q ↦
      wFormula k m A q ⇔
        BoundedFormula.iSup fun H : {H : Set Q // q ∈ H} ↦
          wFormula k m (DFA.toFA (faDet A)) H.1) :=
  isDelta0_iInf fun _ ↦ isDelta0_iff_connective (isDelta0_wFormula _ _ _ _)
    (isDelta0_iSup fun _ ↦ isDelta0_wFormula _ _ _ _)

/-- Subset-construction determinization run equivalence in models of `T_k_ind k`. -/
theorem mWRun_faDet_iff {k m : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M] [M ⊨ T_k_ind k]
    {Q : Type} [Finite Q] (A : FiniteAutomaton (Fin m → Fin k) Q)
    (q₁ : Q) (xs : Fin m → M) (d : M) :
    mWRun k M A q₁ xs d ↔
      ∃ H : {H : Set Q // q₁ ∈ H}, mWRun k M (DFA.toFA (faDet A)) H.1 xs d := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  let _ : Fintype Q := Fintype.ofFinite Q
  by_cases hd : mPk M d
  · let φ : L_BA.BoundedFormula Empty (m + 1) := BoundedFormula.iInf fun q : Q ↦
      wFormula k m A q ⇔
        BoundedFormula.iSup fun H : {H : Set Q // q ∈ H} ↦
          wFormula k m (DFA.toFA (faDet A)) H.1
    have hreal : ∀ d' : M, φ.Realize Empty.elim (Fin.snoc xs d') ↔
        ∀ q : Q, mWRun k M A q xs d' ↔
          ∃ H : {H : Set Q // q ∈ H}, mWRun k M (DFA.toFA (faDet A)) H.1 xs d' := fun d' ↦ by
      simp only [φ, realize_iInf, realize_iff, realize_iSup, realize_wFormula]
    have hind : ∀ d' : M, mPk M d' → φ.Realize Empty.elim (Fin.snoc xs d') := by
      refine mIndSchema k M φ (isDelta0_autoPart2Ind A) xs ?_ ?_
      · rw [hreal]
        intro q
        rw [mWRun_one_iff hk M]
        simp only [mWRun_one_iff hk M, dfa_toFA_def, faDet_start]
        constructor
        · rintro rfl; exact ⟨⟨{A.start}, Set.mem_singleton _⟩, rfl⟩
        · rintro ⟨⟨H, hqH⟩, hHeq⟩; change H = {A.start} at hHeq
          rw [hHeq] at hqH; exact Set.mem_singleton_iff.mp hqH
      · intro d0 hd0 ih
        rw [hreal] at ih ⊢
        intro q
        rw [mWRun_mul_k_iff hk M _ _ _ hd0]
        constructor
        · rintro ⟨q₀, a, hrun, hstep, hxs_d⟩
          obtain ⟨⟨H, hq₀H⟩, hH_run⟩ := (ih q₀).mp hrun
          refine ⟨⟨(faDet A).step H a, ?_⟩, ?_⟩
          · rw [faDet_step]
            exact Set.mem_biUnion hq₀H hstep
          · exact (mWRun_mul_k_iff hk M _ _ _ hd0).mpr ⟨H, a, hH_run, rfl, hxs_d⟩
        · rintro ⟨⟨H', hqH'⟩, hH'_run⟩
          obtain ⟨H, a, hH_run, hstep, hxs_d⟩ := (mWRun_mul_k_iff hk M _ _ _ hd0).mp hH'_run
          have hmem : q ∈ (faDet A).step H a := hstep ▸ hqH'
          rw [faDet_step, Set.mem_iUnion₂] at hmem
          obtain ⟨q₀, hq₀H, hq_step⟩ := hmem
          have hq₀_run : mWRun k M A q₀ xs d0 := (ih q₀).mpr ⟨⟨H, hq₀H⟩, hH_run⟩
          exact ⟨q₀, a, hq₀_run, hq_step, hxs_d⟩
    exact (hreal d).mp (hind d hd) q₁
  · constructor
    · intro h; exact absurd ((mWRun_def k M _ _ _ _).mp h).1 hd
    · rintro ⟨H, h⟩; exact absurd ((mWRun_def k M _ _ _ _).mp h).1 hd

private lemma isDelta0_autoPart3Ind {k m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) :
    IsDelta0 (BoundedFormula.iInf fun q : Q ↦
      wFormula k m (faProj A) q ⇔
        bdExLt' &(Fin.last m)
          (wFormulaApp k A q
            (Fin.snoc (fun i : Fin m ↦ &(Fin.castSucc (Fin.castSucc i))) &(Fin.last (m + 1)))
            &(Fin.castSucc (Fin.last m)))) :=
  isDelta0_iInf fun _ ↦ isDelta0_iff_connective (isDelta0_wFormula _ _ _ _)
    (isDelta0_bdExLt' _ (isDelta0_wFormulaApp _ _ _ _ _))

/-- Projection automaton bounded-existential run equivalence in models of `T_k_ind k`. -/
theorem mWRun_faProj_iff {k m : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M] [M ⊨ T_k_ind k]
    {Q : Type} [Finite Q] (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q)
    (q₁ : Q) (xs : Fin m → M) (d : M) :
    mWRun k M (faProj A) q₁ xs d ↔ ∃ y : M, mLt M y d ∧ mWRun k M A q₁ (Fin.snoc xs y) d := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  let _ : Fintype Q := Fintype.ofFinite Q
  by_cases hd : mPk M d
  · let φ : L_BA.BoundedFormula Empty (m + 1) := BoundedFormula.iInf fun q : Q ↦
      wFormula k m (faProj A) q ⇔
        bdExLt' &(Fin.last m)
          (wFormulaApp k A q
            (Fin.snoc (fun i : Fin m ↦ &(Fin.castSucc (Fin.castSucc i))) &(Fin.last (m + 1)))
            &(Fin.castSucc (Fin.last m)))
    have hsnoc : ∀ (d' y : M),
        (fun i : Fin (m + 1) ↦ Term.realize (Sum.elim Empty.elim (Fin.snoc (Fin.snoc xs d') y))
          (@Fin.snoc m (fun _ ↦ L_BA.Term (Empty ⊕ Fin (m + 2)))
            (fun i : Fin m ↦ Term.var (L := L_BA) (Sum.inr i.castSucc.castSucc))
            (Term.var (L := L_BA) (Sum.inr (Fin.last (m + 1)))) i)) =
          Fin.snoc xs y := fun d' y ↦ by
      funext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i
    have hreal : ∀ d' : M, φ.Realize Empty.elim (Fin.snoc xs d') ↔
        ∀ q : Q, mWRun k M (faProj A) q xs d' ↔
          ∃ y : M, mLt M y d' ∧ mWRun k M A q (Fin.snoc xs y) d' := fun d' ↦ by
      simp only [φ, realize_iInf, realize_iff, realize_wFormula, realize_bdExLt'_mLt,
        Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, realize_wFormulaApp,
        hsnoc, Fin.snoc_castSucc]
    have hind : ∀ d' : M, mPk M d' → φ.Realize Empty.elim (Fin.snoc xs d') := by
      refine mIndSchema k M φ (isDelta0_autoPart3Ind A) xs ?_ ?_
      · rw [hreal]
        intro q
        rw [mWRun_one_iff hk M, faProj_def]
        simp only [mWRun_one_iff hk M]
        exact ⟨fun hq ↦ ⟨mZero M, mZero_lt_mOne k M, hq⟩, fun ⟨_, _, hq⟩ ↦ hq⟩
      · intro d0 hd0 ih
        rw [hreal] at ih ⊢
        intro q
        rw [mWRun_mul_k_iff hk M _ _ _ hd0]
        constructor
        · rintro ⟨q₀, a, hrun, hstep, hxs_d⟩
          obtain ⟨y, hy_lt, hy_run⟩ := (ih q₀).mp hrun
          rw [faProj_def] at hstep
          simp only [Set.mem_iUnion] at hstep
          obtain ⟨b, hb_step⟩ := hstep
          let y' := mAdd M y (mMulNat M b.1 d0)
          have hy'_lt : mLt M y' (mMulNat M k d0) := by
            have h1 : mLt M y' (mAdd M d0 (mMulNat M b.1 d0)) :=
              mAdd_lt_add_right k M hy_lt _
            have h2 : mAdd M d0 (mMulNat M b.1 d0) = mMulNat M (b.1 + 1) d0 :=
              (mMulNat_succ M b.1 d0).symm
            have h3 : mLe M (mMulNat M (b.1 + 1) d0) (mMulNat M k d0) :=
              mMulNat_le_mulNat k M (by omega) d0
            exact mLt_of_mLt_of_mLe k M (h2 ▸ h1) h3
          have hres : mRestrictEq M y' d0 y := mRestrictEq_add_mul k M hk b.1 hd0 hy_lt
          have hy'_run : mWRun k M A q₀ (Fin.snoc xs y') d0 :=
            (mWRun_restrictEq_snoc_iff hk M A q₀ xs hres).mpr hy_run
          refine ⟨y', hy'_lt, (mWRun_mul_k_iff hk M _ _ _ hd0).mpr
            ⟨q₀, Fin.snoc a b, hy'_run, hb_step, ?_⟩⟩
          intro j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simpa only [Fin.snoc_last] using mDigitEq_add_mul_k k M b.1 hd0 hy_lt
          · simpa only [Fin.snoc_castSucc] using hxs_d i
        · rintro ⟨y', _, hy'_run⟩
          obtain ⟨q₀, c, hrun, hstep, hdig⟩ := (mWRun_mul_k_iff hk M _ _ _ hd0).mp hy'_run
          obtain ⟨y, _, hres⟩ := exists_mRestrictEq k M hk hd0 (x := y')
          have hy_lt : mLt M y d0 := ((mRestrictEq_def M y' d0 y).mp hres).2.1
          have hy_run : mWRun k M A q₀ (Fin.snoc xs y) d0 :=
            (mWRun_restrictEq_snoc_iff hk M A q₀ xs hres).mp hrun
          have hq₀_run : mWRun k M (faProj A) q₀ xs d0 := (ih q₀).mpr ⟨y, hy_lt, hy_run⟩
          refine ⟨q₀, Fin.init c, hq₀_run, ?_, fun i ↦ ?_⟩
          · rw [faProj_def]
            refine Set.mem_iUnion.mpr ⟨c (Fin.last m), ?_⟩
            simpa only [Fin.snoc_init_self] using hstep
          · simpa only [Fin.init_def, Fin.snoc_castSucc] using hdig i.castSucc
    exact (hreal d).mp (hind d hd) q₁
  · constructor
    · intro h; exact absurd ((mWRun_def k M _ _ _ _).mp h).1 hd
    · rintro ⟨_, _, h⟩; exact absurd ((mWRun_def k M _ _ _ _).mp h).1 hd

/-- Projection automaton unbounded-existential run equivalence in models of `T_k_ind k`. -/
theorem mWRun_faProj_iff_ex {k m : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M] [M ⊨ T_k_ind k]
    {Q : Type} [Finite Q] (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q)
    (q₁ : Q) (xs : Fin m → M) (d : M) :
    mWRun k M (faProj A) q₁ xs d ↔ ∃ y : M, mWRun k M A q₁ (Fin.snoc xs y) d := by
  constructor
  · intro h
    obtain ⟨y, _, hy⟩ := (mWRun_faProj_iff hk M A q₁ xs d).mp h
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    have hd : mPk M d := ((mWRun_def k M _ _ _ _).mp hy).1
    obtain ⟨y', _, hres⟩ := exists_mRestrictEq k M hk hd (x := y)
    have hy'_lt : mLt M y' d := ((mRestrictEq_def M y d y').mp hres).2.1
    have hy' : mWRun k M A q₁ (Fin.snoc xs y') d :=
      (mWRun_restrictEq_snoc_iff hk M A q₁ xs hres).mp hy
    exact (mWRun_faProj_iff hk M A q₁ xs d).mpr ⟨y', hy'_lt, hy'⟩

private lemma isDelta0_autoPart4Ind {k m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) (n : ℕ) :
    IsDelta0 (BoundedFormula.iInf fun q : Q ↦
      wFormulaApp k A q (fun i : Fin m ↦ &(Fin.castAdd n i).castSucc) &(Fin.last (m + n)) ⇔
        wFormula k (m + n) (faPad A n) q) :=
  isDelta0_iInf fun _ ↦ isDelta0_iff_connective (isDelta0_wFormulaApp _ _ _ _ _)
    (isDelta0_wFormula _ _ _ _)

/-- Padding automaton run equivalence in models of `T_k_ind k`. -/
theorem mWRun_faPad_iff {k m n : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M] [M ⊨ T_k_ind k]
    {Q : Type} [Finite Q] (A : FiniteAutomaton (Fin m → Fin k) Q)
    (q₁ : Q) (xs : Fin m → M) (ys : Fin n → M) (d : M) :
    mWRun k M A q₁ xs d ↔ mWRun k M (faPad A n) q₁ (Fin.append xs ys) d := by
  classical
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  let _ : Fintype Q := Fintype.ofFinite Q
  by_cases hd : mPk M d
  · let φ : L_BA.BoundedFormula Empty (m + n + 1) := BoundedFormula.iInf fun q : Q ↦
      wFormulaApp k A q (fun i : Fin m ↦ &(Fin.castAdd n i).castSucc) &(Fin.last (m + n)) ⇔
        wFormula k (m + n) (faPad A n) q
    have happ : (fun i : Fin m ↦ Fin.append xs ys (Fin.castAdd n i)) = xs :=
      funext (Fin.append_left xs ys)
    have hreal : ∀ d' : M, φ.Realize Empty.elim (Fin.snoc (Fin.append xs ys) d') ↔
        ∀ q : Q, mWRun k M A q xs d' ↔ mWRun k M (faPad A n) q (Fin.append xs ys) d' :=
      fun d' ↦ by
        simp only [φ, realize_iInf, realize_iff, realize_wFormulaApp, Function.comp_apply,
          Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, happ, realize_wFormula]
    have hind : ∀ d' : M, mPk M d' → φ.Realize Empty.elim (Fin.snoc (Fin.append xs ys) d') := by
      refine mIndSchema k M φ (isDelta0_autoPart4Ind A n) (Fin.append xs ys) ?_ ?_
      · rw [hreal]
        intro q
        rw [mWRun_one_iff hk M, mWRun_one_iff hk M, faPad_def]
      · intro d0 hd0 ih
        rw [hreal] at ih ⊢
        intro q
        rw [mWRun_mul_k_iff hk M _ _ _ hd0, mWRun_mul_k_iff hk M _ _ _ hd0]
        constructor
        · rintro ⟨q₀, a, hrun, hstep, hxs_d⟩
          let b : Fin n → Fin k :=
            fun j ↦ Classical.choose (exists_mDigitEq k M hk hd0 (x := ys j))
          have hb : ∀ j : Fin n, mDigitEq M (ys j) d0 (b j).1 :=
            fun j ↦ Classical.choose_spec (exists_mDigitEq k M hk hd0 (x := ys j))
          let c : Fin (m + n) → Fin k := Fin.append a b
          refine ⟨q₀, c, (ih q₀).mp hrun, ?_, ?_⟩
          · rw [faPad_def]
            have hc : (fun i : Fin m ↦ c (Fin.castAdd n i)) = a :=
              funext fun i ↦ Fin.append_left a b i
            simpa only [hc] using hstep
          · intro r
            refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
            · simpa only [c, Fin.append_left] using hxs_d i
            · simpa only [c, Fin.append_right] using hb j
        · rintro ⟨q₀, c, hrun, hstep, hxy_d⟩
          rw [faPad_def] at hstep
          refine ⟨q₀, fun i ↦ c (Fin.castAdd n i), (ih q₀).mpr hrun, hstep, fun i ↦ ?_⟩
          simpa only [Fin.append_left] using hxy_d (Fin.castAdd n i)
    exact (hreal d).mp (hind d hd) q₁
  · constructor
    · intro h; exact absurd ((mWRun_def k M _ _ _ _).mp h).1 hd
    · intro h; exact absurd ((mWRun_def k M _ _ _ _).mp h).1 hd

private lemma isDelta0_autoPart5Ind {k m : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) :
    IsDelta0 (BoundedFormula.iSup fun q : Q ↦ wFormula k m A q ⊓
      BoundedFormula.iInf fun q' : {q' : Q // q' ≠ q} ↦ ∼(wFormula k m A q'.1)) :=
  isDelta0_iSup fun _ ↦ isDelta0_inf (isDelta0_wFormula _ _ _ _)
    (isDelta0_iInf fun _ ↦ isDelta0_not (isDelta0_wFormula _ _ _ _))

/-- Every DFA has a unique accepting state of length `log_k d` in `mWRun`. -/
theorem mWRun_exists_unique_of_isDFA {k m : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_ind k] {Q : Type} [Finite Q] {A : FiniteAutomaton (Fin m → Fin k) Q}
    (hA : A.IsDFA) (xs : Fin m → M) {d : M} (hd : mPk M d) :
    ∃! q : Q, mWRun k M A q xs d := by
  classical
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  let _ : Fintype Q := Fintype.ofFinite Q
  let φ : L_BA.BoundedFormula Empty (m + 1) := BoundedFormula.iSup fun q : Q ↦
    wFormula k m A q ⊓ BoundedFormula.iInf fun q' : {q' : Q // q' ≠ q} ↦ ∼(wFormula k m A q'.1)
  have hreal : ∀ d' : M, φ.Realize Empty.elim (Fin.snoc xs d') ↔
      ∃ q : Q, mWRun k M A q xs d' ∧ ∀ q' : Q, q' ≠ q → ¬ mWRun k M A q' xs d' := fun d' ↦ by
    simp only [φ, realize_iSup, realize_inf, realize_wFormula, realize_iInf, realize_not,
      Subtype.forall]
  have hind : ∀ d' : M, mPk M d' → φ.Realize Empty.elim (Fin.snoc xs d') := by
    refine mIndSchema k M φ (isDelta0_autoPart5Ind A) xs ?_ ?_
    · rw [hreal]
      refine ⟨A.start, (mWRun_one_iff hk M A A.start xs).mpr rfl, fun q' hne hrun ↦ ?_⟩
      exact hne ((mWRun_one_iff hk M A q' xs).mp hrun)
    · intro d0 hd0 ih
      rw [hreal] at ih ⊢
      obtain ⟨q, hq_run, hq_uniq⟩ := ih
      let a : Fin m → Fin k := fun i ↦ Classical.choose (exists_mDigitEq k M hk hd0 (x := xs i))
      have ha : ∀ i : Fin m, mDigitEq M (xs i) d0 (a i).1 :=
        fun i ↦ Classical.choose_spec (exists_mDigitEq k M hk hd0 (x := xs i))
      obtain ⟨q₁, hq₁_step, hq₁_uniq⟩ := hA q a
      refine ⟨q₁, (mWRun_mul_k_iff hk M A q₁ xs hd0).mpr ⟨q, a, hq_run, hq₁_step, ha⟩, ?_⟩
      intro q' hne hrun'
      obtain ⟨r, b, hr_run, hr_step, hb⟩ := (mWRun_mul_k_iff hk M A q' xs hd0).mp hrun'
      have hr_eq : r = q := by
        by_contra hrne
        exact hq_uniq r hrne hr_run
      subst hr_eq
      have hb_eq : b = a := funext fun i ↦ by
        by_contra hbi
        exact mDigitEq_unique_of_fin k M hbi (hb i) (ha i)
      subst hb_eq
      exact hne (hq₁_uniq q' hr_step)
  obtain ⟨q, hq_run, hq_uniq⟩ := (hreal d).mp (hind d hd)
  refine ⟨q, hq_run, fun q' hq'_run ↦ ?_⟩
  by_contra hne
  exact hq_uniq q' hne hq'_run

/-- Provability in `T_k_ind k` of product-automaton construction (i). -/
theorem hilbertProves_autoPart1_ind {k m : ℕ} (hk : 2 ≤ k) {Q Q' : Type} [Fintype Q] [Fintype Q']
    (A : FiniteAutomaton (Fin m → Fin k) Q) (A' : FiniteAutomaton (Fin m → Fin k) Q') :
    (T_k_ind k).HilbertProves (autoPart1Sentence k A A') := by
  refine hilbertProves_sentence_of_forall_models fun M _ _ _ ↦ ?_
  rw [autoPart1Sentence_def, Sentence.realize_alls]
  intro v
  rw [autoPart1Formula_def]
  simp only [realize_imp, realize_pkFormula, realize_iInf, realize_iff, realize_inf,
    realize_wFormula_vec]
  intro _ ⟨q, q'⟩
  exact mWRun_faProd_iff hk M A A' q q' (Fin.init v) (v (Fin.last m))

/-- Provability in `T_k_ind k` of determinization construction (ii). -/
theorem hilbertProves_autoPart2_ind {k m : ℕ} (hk : 2 ≤ k) {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) :
    (T_k_ind k).HilbertProves (autoPart2Sentence k A) := by
  refine hilbertProves_sentence_of_forall_models fun M _ _ _ ↦ ?_
  rw [autoPart2Sentence_def, Sentence.realize_alls]
  intro v
  rw [autoPart2Formula_def]
  simp only [realize_imp, realize_pkFormula, realize_iInf, realize_iff, realize_iSup,
    realize_wFormula_vec]
  intro _ q
  exact mWRun_faDet_iff hk M A q (Fin.init v) (v (Fin.last m))

/-- Provability in `T_k_ind k` of bounded projection construction (iii). -/
theorem hilbertProves_autoPart3_ind {k m : ℕ} (hk : 2 ≤ k) {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) :
    (T_k_ind k).HilbertProves (autoPart3Sentence k A) := by
  refine hilbertProves_sentence_of_forall_models fun M _ _ _ ↦ ?_
  rw [autoPart3Sentence_def, Sentence.realize_alls]
  intro v
  rw [autoPart3Formula_def]
  have hsnoc : ∀ y : M,
      (fun i : Fin (m + 1) ↦ Term.realize (Sum.elim Empty.elim (Fin.snoc v y))
        (@Fin.snoc m (fun _ ↦ L_BA.Term (Empty ⊕ Fin (m + 2)))
          (fun i : Fin m ↦ Term.var (L := L_BA) (Sum.inr i.castSucc.castSucc))
          (Term.var (L := L_BA) (Sum.inr (Fin.last (m + 1)))) i)) =
        Fin.snoc (Fin.init v) y := fun y ↦ by
    funext i; refine Fin.lastCases (by simp) (fun j ↦ by simp [Fin.init_def]) i
  simp only [realize_imp, realize_pkFormula, realize_iInf, realize_iff, realize_bdExLt'_mLt,
    realize_wFormula_vec, realize_wFormulaApp, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, Fin.snoc_castSucc, hsnoc]
  intro _ q
  exact mWRun_faProj_iff hk M A q (Fin.init v) (v (Fin.last m))

/-- Provability in `T_k_ind k` of unbounded projection construction (iii'). -/
theorem hilbertProves_autoPart3'_ind {k m : ℕ} (hk : 2 ≤ k) {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) :
    (T_k_ind k).HilbertProves (autoPart3'Sentence k A) := by
  refine hilbertProves_sentence_of_forall_models fun M _ _ _ ↦ ?_
  rw [autoPart3'Sentence_def, Sentence.realize_alls]
  intro v
  rw [autoPart3'Formula_def]
  have hsnoc : ∀ y : M,
      (fun i : Fin (m + 1) ↦ Term.realize (Sum.elim Empty.elim (Fin.snoc v y))
        (@Fin.snoc m (fun _ ↦ L_BA.Term (Empty ⊕ Fin (m + 2)))
          (fun i : Fin m ↦ Term.var (L := L_BA) (Sum.inr i.castSucc.castSucc))
          (Term.var (L := L_BA) (Sum.inr (Fin.last (m + 1)))) i)) =
        Fin.snoc (Fin.init v) y := fun y ↦ by
    funext i; refine Fin.lastCases (by simp) (fun j ↦ by simp [Fin.init_def]) i
  simp only [realize_imp, realize_pkFormula, realize_iInf, realize_iff, realize_ex,
    realize_wFormula_vec, realize_wFormulaApp, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, Fin.snoc_castSucc, hsnoc]
  intro _ q
  exact mWRun_faProj_iff_ex hk M A q (Fin.init v) (v (Fin.last m))

/-- Provability in `T_k_ind k` of coordinate-padding construction (iv). -/
theorem hilbertProves_autoPart4_ind {k m : ℕ} (hk : 2 ≤ k) {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) (n : ℕ) :
    (T_k_ind k).HilbertProves (autoPart4Sentence k A n) := by
  refine hilbertProves_sentence_of_forall_models fun M _ _ _ ↦ ?_
  rw [autoPart4Sentence_def, Sentence.realize_alls]
  intro v
  rw [autoPart4Formula_def]
  let xs : Fin m → M := fun i ↦ v (Fin.castAdd n i).castSucc
  let ys : Fin n → M := fun j ↦ v (Fin.natAdd m j).castSucc
  have hinit : Fin.init v = Fin.append xs ys := by
    funext r
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
    · simp [Fin.init_def, xs]
    · simp [Fin.init_def, ys]
  simp only [realize_imp, realize_pkFormula, realize_iInf, realize_iff, realize_wFormulaApp,
    realize_wFormula_vec, hinit, Function.comp_apply, Term.realize_var, Sum.elim_inr]
  intro _ q
  exact mWRun_faPad_iff hk M A q xs ys (v (Fin.last (m + n)))

/-- Provability in `T_k_ind k` of DFA run uniqueness (v). -/
theorem hilbertProves_autoPart5_ind {k m : ℕ} (hk : 2 ≤ k) {Q : Type} [Fintype Q]
    {A : FiniteAutomaton (Fin m → Fin k) Q} (hA : A.IsDFA) :
    (T_k_ind k).HilbertProves (autoPart5Sentence k A) := by
  refine hilbertProves_sentence_of_forall_models fun M _ _ _ ↦ ?_
  rw [autoPart5Sentence_def, Sentence.realize_alls]
  intro v
  rw [autoPart5Formula_def]
  simp only [realize_imp, realize_pkFormula, realize_iSup, realize_inf, realize_iInf,
    realize_not, realize_wFormula_vec, Subtype.forall]
  intro hd
  obtain ⟨q, hq, hq_uniq⟩ := mWRun_exists_unique_of_isDFA hk M hA (Fin.init v) hd
  exact ⟨q, hq, fun q' hne hq' ↦ hne (hq_uniq q' hq')⟩

/-- Provability in `T_k k` of product-automaton construction (i). -/
theorem hilbertProves_autoPart1 {k m : ℕ} (hk : 2 ≤ k) {Q Q' : Type} [Fintype Q] [Fintype Q']
    (A : FiniteAutomaton (Fin m → Fin k) Q) (A' : FiniteAutomaton (Fin m → Fin k) Q') :
    (T_k k).HilbertProves (autoPart1Sentence k A A') :=
  hilbertProves_T_k_of_T_k_ind hk (hilbertProves_autoPart1_ind hk A A')

/-- Provability in `T_k k` of determinization construction (ii). -/
theorem hilbertProves_autoPart2 {k m : ℕ} (hk : 2 ≤ k) {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) :
    (T_k k).HilbertProves (autoPart2Sentence k A) :=
  hilbertProves_T_k_of_T_k_ind hk (hilbertProves_autoPart2_ind hk A)

/-- Provability in `T_k k` of bounded projection construction (iii). -/
theorem hilbertProves_autoPart3 {k m : ℕ} (hk : 2 ≤ k) {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) :
    (T_k k).HilbertProves (autoPart3Sentence k A) :=
  hilbertProves_T_k_of_T_k_ind hk (hilbertProves_autoPart3_ind hk A)

/-- Provability in `T_k k` of unbounded projection construction (iii'). -/
theorem hilbertProves_autoPart3' {k m : ℕ} (hk : 2 ≤ k) {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) :
    (T_k k).HilbertProves (autoPart3'Sentence k A) :=
  hilbertProves_T_k_of_T_k_ind hk (hilbertProves_autoPart3'_ind hk A)

/-- Provability in `T_k k` of coordinate-padding construction (iv). -/
theorem hilbertProves_autoPart4 {k m : ℕ} (hk : 2 ≤ k) {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) (n : ℕ) :
    (T_k k).HilbertProves (autoPart4Sentence k A n) :=
  hilbertProves_T_k_of_T_k_ind hk (hilbertProves_autoPart4_ind hk A n)

/-- Provability in `T_k k` of DFA run uniqueness (v). -/
theorem hilbertProves_autoPart5 {k m : ℕ} (hk : 2 ≤ k) {Q : Type} [Fintype Q]
    {A : FiniteAutomaton (Fin m → Fin k) Q} (hA : A.IsDFA) :
    (T_k k).HilbertProves (autoPart5Sentence k A) :=
  hilbertProves_T_k_of_T_k_ind hk (hilbertProves_autoPart5_ind hk hA)

/-- Full 6-part `lemma_for_automaton_constructions` proved syntactically in `T_k_ind k`. -/
theorem lemma_for_automaton_constructions_ind {k m : ℕ} (hk : 2 ≤ k) {Q Q' : Type}
    [Fintype Q] [Fintype Q']
    {A : FiniteAutomaton (Fin (m + 1) → Fin k) Q} (hA : A.IsDFA)
    (A' : FiniteAutomaton (Fin (m + 1) → Fin k) Q') (n : ℕ) :
    (T_k_ind k).HilbertProves (automatonConstructionsSentence k A A' n) := by
  rw [automatonConstructionsSentence_def]
  exact .and_intro (.and_intro (.and_intro (.and_intro (.and_intro
    (hilbertProves_autoPart1_ind hk A A')
    (hilbertProves_autoPart2_ind hk A))
    (hilbertProves_autoPart3_ind hk A))
    (hilbertProves_autoPart3'_ind hk A))
    (hilbertProves_autoPart4_ind hk A n))
    (hilbertProves_autoPart5_ind hk hA)

/-- Full 6-part `lemma_for_automaton_constructions` lifted syntactically to `T_k k`. -/
theorem lemma_for_automaton_constructions {k m : ℕ} (hk : 2 ≤ k) {Q Q' : Type}
    [Fintype Q] [Fintype Q']
    {A : FiniteAutomaton (Fin (m + 1) → Fin k) Q} (hA : A.IsDFA)
    (A' : FiniteAutomaton (Fin (m + 1) → Fin k) Q') (n : ℕ) :
    (T_k k).HilbertProves (automatonConstructionsSentence k A A' n) :=
  hilbertProves_T_k_of_T_k_ind hk (lemma_for_automaton_constructions_ind hk hA A' n)

end AutomatonConstructionsLemma

/-! ### 4. Compositional DFA `mWRun` and Trailing-Zero Invariance Helpers -/

section CompositionalDFA

private lemma isDelta0_dfaComapInd {k m n : ℕ} {Q : Type} [Fintype Q]
    (A : DFA (Fin m → Fin k) Q) (f : Fin m → Fin n) :
    IsDelta0 (BoundedFormula.iInf fun q : Q ↦
      wFormula k n (DFA.toFA (A.comap fun a i ↦ a (f i))) q ⇔
        wFormulaApp k (DFA.toFA A) q (fun i : Fin m ↦ &(Fin.castSucc (f i))) &(Fin.last n)) :=
  isDelta0_iInf fun _ ↦ isDelta0_iff_connective (isDelta0_wFormula _ _ _ _)
    (isDelta0_wFormulaApp _ _ _ _ _)

/-- Reindexing the input tuple along `f : Fin m → Fin n` via `DFA.comap` translates directly to
`mWRun` on `xs ∘ f`. -/
theorem mWRun_dfaComap_iff {k m n : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_ind k] {Q : Type} [Finite Q] (A : DFA (Fin m → Fin k) Q)
    (f : Fin m → Fin n) (q₁ : Q) (xs : Fin n → M) {d : M} (hd : mPk M d) :
    mWRun k M (DFA.toFA (A.comap fun a i ↦ a (f i))) q₁ xs d ↔
      mWRun k M (DFA.toFA A) q₁ (xs ∘ f) d := by
  classical
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  let _ : Fintype Q := Fintype.ofFinite Q
  let φ : L_BA.BoundedFormula Empty (n + 1) := BoundedFormula.iInf fun q : Q ↦
    wFormula k n (DFA.toFA (A.comap fun a i ↦ a (f i))) q ⇔
      wFormulaApp k (DFA.toFA A) q (fun i : Fin m ↦ &(Fin.castSucc (f i))) &(Fin.last n)
  have hreal : ∀ d' : M, φ.Realize Empty.elim (Fin.snoc xs d') ↔
      ∀ q : Q, mWRun k M (DFA.toFA (A.comap fun a i ↦ a (f i))) q xs d' ↔
        mWRun k M (DFA.toFA A) q (xs ∘ f) d' := fun d' ↦ by
    simp only [φ, realize_iInf, realize_iff, realize_wFormula, realize_wFormulaApp,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    rfl
  have hind : ∀ d' : M, mPk M d' → φ.Realize Empty.elim (Fin.snoc xs d') := by
    refine mIndSchema k M φ (isDelta0_dfaComapInd A f) xs ?_ ?_
    · rw [hreal]
      intro q
      rw [mWRun_one_iff hk M, mWRun_one_iff hk M, dfa_toFA_def, dfa_toFA_def]
      rfl
    · intro d0 hd0 ih
      rw [hreal] at ih ⊢
      intro q
      rw [mWRun_mul_k_iff hk M _ _ _ hd0, mWRun_mul_k_iff hk M _ _ _ hd0]
      constructor
      · rintro ⟨q₀, b, hrun, hstep, hxs_d⟩
        rw [dfa_toFA_def] at hstep
        refine ⟨q₀, fun i ↦ b (f i), (ih q₀).mp hrun, ?_, fun i ↦ hxs_d (f i)⟩
        rw [dfa_toFA_def]
        exact hstep
      · rintro ⟨q₀, a, hrun, hstep, hxs_d⟩
        rw [dfa_toFA_def] at hstep
        let b : Fin n → Fin k := fun j ↦ Classical.choose (exists_mDigitEq k M hk hd0 (x := xs j))
        have hb : ∀ j : Fin n, mDigitEq M (xs j) d0 (b j).1 :=
          fun j ↦ Classical.choose_spec (exists_mDigitEq k M hk hd0 (x := xs j))
        have hbf : (fun i : Fin m ↦ b (f i)) = a := funext fun i ↦ by
          by_contra hne
          exact mDigitEq_unique_of_fin k M hne (hb (f i)) (hxs_d i)
        refine ⟨q₀, b, (ih q₀).mpr hrun, ?_, hb⟩
        change q ∈ ({A.step q₀ (fun i ↦ b (f i))} : Set Q)
        rw [hbf]
        exact hstep
  exact (hreal d).mp (hind d hd) q₁

private lemma dfa_toFA_prodInter {k m : ℕ} {Q₁ Q₂ : Type}
    (A₁ : DFA (Fin m → Fin k) Q₁) (A₂ : DFA (Fin m → Fin k) Q₂) :
    DFA.toFA (A₁.prodInter A₂) = faProd (DFA.toFA A₁) (DFA.toFA A₂) := by
  refine FiniteAutomaton.ext ?_ rfl rfl
  funext ⟨q₁, q₂⟩ a
  ext ⟨r₁, r₂⟩
  simp only [dfa_toFA_def, faProd_def, DFA.prodInter_def, DFA.prod_def, Set.mem_singleton_iff,
    Set.mem_prod, Prod.ext_iff]

/-- Acceptance-state `mWRun` for `A₁.prodInter A₂` splits into the conjunction of acceptance-state
`mWRun`s for `A₁` and `A₂`. -/
theorem mWRun_prodInter_iff {k m : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_ind k] {Q₁ Q₂ : Type} [Finite Q₁] [Finite Q₂]
    (A₁ : DFA (Fin m → Fin k) Q₁) (A₂ : DFA (Fin m → Fin k) Q₂)
    (xs : Fin m → M) {d : M} (hd : mPk M d) :
    (∃ q ∈ (A₁.prodInter A₂).accept, mWRun k M (DFA.toFA (A₁.prodInter A₂)) q xs d) ↔
      (∃ q₁ ∈ A₁.accept, mWRun k M (DFA.toFA A₁) q₁ xs d) ∧
      (∃ q₂ ∈ A₂.accept, mWRun k M (DFA.toFA A₂) q₂ xs d) := by
  rw [dfa_toFA_prodInter, DFA.prodInter_def, DFA.prod_accept]
  constructor
  · rintro ⟨⟨q₁, q₂⟩, ⟨hq₁, hq₂⟩, hrun⟩
    obtain ⟨h1, h2⟩ := (mWRun_faProd_of_mPk hk M (DFA.toFA A₁) (DFA.toFA A₂) q₁ q₂ xs hd).mp hrun
    exact ⟨⟨q₁, hq₁, h1⟩, ⟨q₂, hq₂, h2⟩⟩
  · rintro ⟨⟨q₁, hq₁, h1⟩, ⟨q₂, hq₂, h2⟩⟩
    exact ⟨(q₁, q₂), ⟨hq₁, hq₂⟩,
      (mWRun_faProd_of_mPk hk M (DFA.toFA A₁) (DFA.toFA A₂) q₁ q₂ xs hd).mpr ⟨h1, h2⟩⟩

private lemma mWRun_dfaCompl_iff {k m : ℕ} (M : Type*) [L_BA.Structure M] {Q : Type}
    (A : DFA (Fin m → Fin k) Q) (q : Q) (xs : Fin m → M) (d : M) :
    mWRun k M (DFA.toFA Aᶜ) q xs d ↔ mWRun k M (DFA.toFA A) q xs d := by
  rw [mWRun_def, mWRun_def, dfa_toFA_def, dfa_toFA_def]
  rfl

/-- Acceptance-state `mWRun` for the complement DFA `Aᶜ` negates acceptance-state `mWRun` for
`A`. -/
theorem mWRun_compl_iff {k m : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M] [M ⊨ T_k_ind k]
    {Q : Type} [Finite Q] (A : DFA (Fin m → Fin k) Q) (xs : Fin m → M) {d : M}
    (hd : mPk M d) :
    (∃ q ∈ Aᶜ.accept, mWRun k M (DFA.toFA Aᶜ) q xs d) ↔
      ¬ (∃ q ∈ A.accept, mWRun k M (DFA.toFA A) q xs d) := by
  obtain ⟨q₀, hq₀_run, hq₀_uniq⟩ :=
    mWRun_exists_unique_of_isDFA hk M (dfa_toFA_isDFA A) xs hd
  constructor
  · rintro ⟨q, hq_acc, hq_run⟩ ⟨r, hr_acc, hr_run⟩
    have hq_eq : q = q₀ := hq₀_uniq q ((mWRun_dfaCompl_iff M A q xs d).mp hq_run)
    have hr_eq : r = q₀ := hq₀_uniq r hr_run
    subst hq_eq hr_eq
    exact hq_acc hr_acc
  · intro hnot
    refine ⟨q₀, fun hmem ↦ hnot ⟨q₀, hmem, hq₀_run⟩, (mWRun_dfaCompl_iff M A q₀ xs d).mpr hq₀_run⟩

private lemma mWRun_faProjPad_iff_faProj {k m : ℕ} (M : Type*) [L_BA.Structure M] {Q : Type}
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) (q : Q) (xs : Fin m → M) (d : M) :
    mWRun k M (faProjPad A) q xs d ↔ mWRun k M (faProj A) q xs d := by
  rw [mWRun_def, mWRun_def, faProjPad_def, faProj_def]

private lemma mWRun_faProjPad_eval_zero_step {k m : ℕ} (hk : 2 ≤ k) [NeZero k] (M : Type*)
    [L_BA.Structure M] [M ⊨ T_k_ind k] {Q : Type} (A : DFA (Fin (m + 1) → Fin k) Q)
    (xs : Fin m → M) (u : List (Fin k)) :
    ∀ (q : Q) (y₀ d : M), mPk M d → (∀ i : Fin m, mLt M (xs i) d) → mLt M y₀ d →
      mWRun k M (DFA.toFA A) q (Fin.snoc xs y₀) d →
      ∃ (y₁ d₁ : M), mPk M d₁ ∧ mLe M d d₁ ∧ mLt M y₁ d₁ ∧
        mWRun k M (DFA.toFA A)
          (A.evalFrom q (u.map (Fin.snoc (α := fun _ ↦ Fin k) 0))) (Fin.snoc xs y₁) d₁ := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  induction u with
  | nil =>
    intro q y₀ d hd _ hy₀ hrun
    exact ⟨y₀, d, hd, mLe_refl k M d, hy₀, hrun⟩
  | cons b u ih =>
    intro q y₀ d hd hxs hy₀ hrun
    let q_next := A.step q (Fin.snoc (α := fun _ ↦ Fin k) 0 b)
    let y_next := mAdd M y₀ (mMulNat M b.1 d)
    have hkd_pk : mPk M (mMulNat M k d) := mPk_mul_k k M hk hd
    have hxs_next : ∀ i : Fin m, mLt M (xs i) (mMulNat M k d) := fun i ↦
      mLt_trans k M (hxs i) (mLt_mul_k k M hk hd.1)
    have hy_next_lt : mLt M y_next (mMulNat M k d) := by
      have h1 : mLt M y_next (mAdd M d (mMulNat M b.1 d)) := mAdd_lt_add_right k M hy₀ _
      have h2 : mAdd M d (mMulNat M b.1 d) = mMulNat M (b.1 + 1) d :=
        (mMulNat_succ M b.1 d).symm
      have h3 : mLe M (mMulNat M (b.1 + 1) d) (mMulNat M k d) := mMulNat_le_mulNat k M (by omega) d
      exact mLt_of_mLt_of_mLe k M (h2 ▸ h1) h3
    have hrun_next : mWRun k M (DFA.toFA A) q_next (Fin.snoc xs y_next) (mMulNat M k d) := by
      refine (mWRun_mul_k_iff hk M _ _ _ hd).mpr ⟨q, Fin.snoc 0 b, ?_, rfl, ?_⟩
      · exact (mWRun_restrictEq_snoc_iff hk M (DFA.toFA A) q xs
          (mRestrictEq_add_mul k M hk b.1 hd hy₀)).mpr hrun
      · intro j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa only [Fin.snoc_last] using mDigitEq_add_mul_k k M b.1 hd hy₀
        · simpa only [Fin.snoc_castSucc, Pi.zero_apply, Fin.val_zero] using
            mDigitEq_zero_of_lt k M (hxs i) hd
    obtain ⟨y₁, d₁, hd₁, hle_kd, hy₁, hrun₁⟩ :=
      ih q_next y_next (mMulNat M k d) hkd_pk hxs_next hy_next_lt hrun_next
    exact ⟨y₁, d₁, hd₁, mLe_trans k M (mLt_mul_k k M hk hd.1).1 hle_kd, hy₁, hrun₁⟩

private lemma faProjPad_toFA_accept_of_accept {k m : ℕ} [NeZero k] {Q : Type}
    (A : DFA (Fin (m + 1) → Fin k) Q) {q : Q} (hq : q ∈ A.accept) :
    q ∈ (faProjPad (DFA.toFA A)).accept :=
  (mem_faProjPad_accept_iff (DFA.toFA A) q).mpr ⟨[], q, hq, rfl⟩

private lemma faProjPad_toFA_accept_step {k m : ℕ} [NeZero k] {Q : Type}
    (A : DFA (Fin (m + 1) → Fin k) Q) {q : Q} {b : Fin k}
    (hmem : A.step q (Fin.snoc (0 : Fin m → Fin k) b) ∈ (faProjPad (DFA.toFA A)).accept) :
    q ∈ (faProjPad (DFA.toFA A)).accept := by
  rw [mem_faProjPad_accept_iff] at hmem ⊢
  obtain ⟨u, q', hq'acc, hq'reach⟩ := hmem
  refine ⟨b :: u, q', hq'acc, ?_⟩
  rw [List.map_cons, NFA.evalFrom_cons]
  have hstep : (DFA.toFA A).toNFA.stepSet {q} (Fin.snoc (0 : Fin m → Fin k) b) =
      {A.step q (Fin.snoc (0 : Fin m → Fin k) b)} := by
    rw [NFA.stepSet_singleton, FiniteAutomaton.toNFA_step, dfa_toFA_def]
  rwa [hstep]

private lemma isDelta0_projectLastMin {k m : ℕ} {Q : Type} [Fintype Q]
    (A : DFA (Fin (m + 1) → Fin k) Q) :
    IsDelta0 (pkFormula &(Fin.last (m + 2)) ⊓
      (&(Fin.last (m + 1)).castSucc).le &(Fin.last (m + 2)) ⊓
      BoundedFormula.iSup fun q : {q : Q // q ∈ (faProjPad (DFA.toFA A)).accept} ↦
        wFormulaApp k (DFA.toFA A) q.1
          (Fin.snoc (fun i : Fin m ↦ &(Fin.castSucc (Fin.castSucc (Fin.castSucc i))))
            &(Fin.castSucc (Fin.castSucc (Fin.last m))))
          &(Fin.last (m + 2))) :=
  isDelta0_inf (isDelta0_inf (isDelta0_pkFormula _) (isDelta0_le _ _))
    (isDelta0_iSup fun _ ↦ isDelta0_wFormulaApp _ _ _ _ _)

/-- Acceptance-state `mWRun` for `A.projectLast` characterizes bounded existential projection at
some `d₁ ≥ d`. -/
theorem mWRun_projectLast_iff {k m : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_ind k] {Q : Type} [Finite Q] (A : DFA (Fin (m + 1) → Fin k) Q)
    (xs : Fin m → M) {d : M} (hd : mPk M d) (hxs : ∀ i : Fin m, mLt M (xs i) d) :
    (∃ H ∈ A.projectLast.accept, mWRun k M (DFA.toFA A.projectLast) H xs d) ↔
      ∃ (y : M) (d₁ : M), mPk M d₁ ∧ mLe M d d₁ ∧ mLt M y d₁ ∧
        (∃ q ∈ A.accept, mWRun k M (DFA.toFA A) q (Fin.snoc xs y) d₁) := by
  classical
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  let _ : NeZero k := ⟨by omega⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  constructor
  · rintro ⟨H, hHacc, hHrun⟩
    rw [← faDet_faProjPad_toFA A] at hHacc hHrun
    rw [faDet_accept] at hHacc
    obtain ⟨q, hqH, hq_acc⟩ := hHacc
    have hq_pad : mWRun k M (faProjPad (DFA.toFA A)) q xs d :=
      (mWRun_faDet_iff hk M (faProjPad (DFA.toFA A)) q xs d).mpr ⟨⟨H, hqH⟩, hHrun⟩
    have hq_proj : mWRun k M (faProj (DFA.toFA A)) q xs d :=
      (mWRun_faProjPad_iff_faProj M (DFA.toFA A) q xs d).mp hq_pad
    obtain ⟨y₀, hy₀, hrun₀⟩ := (mWRun_faProj_iff hk M (DFA.toFA A) q xs d).mp hq_proj
    rw [mem_faProjPad_accept_iff] at hq_acc
    obtain ⟨u, q', hq'acc, hq'reach⟩ := hq_acc
    rw [dfa_toFA_toNFA, DFA.toNFA_evalFrom_match, Set.mem_singleton_iff] at hq'reach
    obtain ⟨y₁, d₁, hd₁, hle, hy₁, hrun₁⟩ :=
      mWRun_faProjPad_eval_zero_step hk M A xs u q y₀ d hd hxs hy₀ hrun₀
    exact ⟨y₁, d₁, hd₁, hle, hy₁, q', hq'acc, hq'reach ▸ hrun₁⟩
  · rintro ⟨y, d₁, hd₁, hle, _, q_acc, hq_acc, hrun₁⟩
    let ψ : L_BA.BoundedFormula Empty ((m + 2) + 1) :=
      pkFormula &(Fin.last (m + 2)) ⊓
        (&(Fin.last (m + 1)).castSucc).le &(Fin.last (m + 2)) ⊓
        BoundedFormula.iSup fun q : {q : Q // q ∈ (faProjPad (DFA.toFA A)).accept} ↦
          wFormulaApp k (DFA.toFA A) q.1
            (Fin.snoc (fun i : Fin m ↦ &(Fin.castSucc (Fin.castSucc (Fin.castSucc i))))
              &(Fin.castSucc (Fin.castSucc (Fin.last m))))
            &(Fin.last (m + 2))
    let ys : Fin (m + 2) → M := Fin.snoc (Fin.snoc xs y) d
    have hsnoc : ∀ d_run : M,
        (fun j : Fin (m + 1) ↦
          Term.realize (Sum.elim Empty.elim (Fin.snoc ys d_run))
            (@Fin.snoc m (fun _ ↦ L_BA.Term (Empty ⊕ Fin (m + 3)))
              (fun i : Fin m ↦ Term.var (Sum.inr i.castSucc.castSucc.castSucc))
              (Term.var (Sum.inr (Fin.last m).castSucc.castSucc)) j)) =
          Fin.snoc xs y := fun d_run ↦ by
      funext j; refine Fin.lastCases (by simp [ys]) (fun i ↦ by simp [ys]) j
    have hreal : ∀ d_run : M, ψ.Realize Empty.elim (Fin.snoc ys d_run) ↔
        mPk M d_run ∧ mLe M d d_run ∧
          ∃ q ∈ (faProjPad (DFA.toFA A)).accept,
            mWRun k M (DFA.toFA A) q (Fin.snoc xs y) d_run := fun d_run ↦ by
      simp only [ψ, realize_inf, realize_pkFormula, realize_term_le_mLe, realize_iSup,
        realize_wFormulaApp, Function.comp_apply, Term.realize_var, Sum.elim_inr,
        Fin.snoc_last, Fin.snoc_castSucc, ys, hsnoc, Subtype.exists, exists_prop, and_assoc]
    have hex : ∃ d_run : M, mPk M d_run ∧ ψ.Realize Empty.elim (Fin.snoc ys d_run) :=
      ⟨d₁, hd₁, (hreal d₁).mpr ⟨hd₁, hle, q_acc, faProjPad_toFA_accept_of_accept A hq_acc, hrun₁⟩⟩
    obtain ⟨d_min, hd_min, hψ_min, hmin⟩ :=
      mLeastElement_ind k M hk ψ (isDelta0_projectLastMin A) ys hex
    obtain ⟨_, hle_min, q_min, hq_min_acc, hrun_min⟩ := (hreal d_min).mp hψ_min
    have hd_min_eq : d_min = d := by
      by_contra hne
      have hd_lt_min : mLt M d d_min := by
        rcases mLt_or_eq_of_mLe k M hle_min with hlt | heq
        · exact hlt
        · exact absurd heq.symm hne
      have h1_lt_min : mLt M (mOne M) d_min :=
        mLt_of_mLe_of_mLt k M (mOne_le_of_pos k M hd.1) hd_lt_min
      obtain ⟨d', hd'pk, hd_min_eq_kd'⟩ := exists_mPk_mul_k_of_mOne_lt k M hk h1_lt_min hd_min
      have hd'_lt_min : mLt M d' d_min := hd_min_eq_kd' ▸ mLt_mul_k k M hk hd'pk.1
      have hd_le_d' : mLe M d d' :=
        (mPk_lt_mul_k_iff_le k M hk hd'pk hd).mp (hd_min_eq_kd' ▸ hd_lt_min)
      rw [hd_min_eq_kd'] at hrun_min
      obtain ⟨q', c, hrun_q', hstep, hdig⟩ := (mWRun_mul_k_iff hk M _ _ _ hd'pk).mp hrun_min
      have hc0 : ∀ i : Fin m, c i.castSucc = 0 := fun i ↦ by
        have hlt_d' : mLt M (xs i) d' := mLt_of_mLt_of_mLe k M (hxs i) hd_le_d'
        have h0 : mDigitEq M (xs i) d' (0 : Fin k).1 := mDigitEq_zero_of_lt k M hlt_d' hd'pk
        have hi := hdig i.castSucc
        rw [Fin.snoc_castSucc] at hi
        by_contra hne_c
        exact mDigitEq_unique_of_fin k M hne_c hi h0
      have hc_eq : c = Fin.snoc (0 : Fin m → Fin k) (c (Fin.last m)) := by
        funext j; refine Fin.lastCases (by simp) (fun i ↦ by simp [hc0 i]) j
      rw [hc_eq, dfa_toFA_def, Set.mem_singleton_iff] at hstep
      have hq'_acc : q' ∈ (faProjPad (DFA.toFA A)).accept :=
        faProjPad_toFA_accept_step A (hstep ▸ hq_min_acc)
      exact hmin d' hd'_lt_min hd'pk
        ((hreal d').mpr ⟨hd'pk, hd_le_d', q', hq'_acc, hrun_q'⟩)
    rw [hd_min_eq] at hrun_min
    have hq_proj : mWRun k M (faProj (DFA.toFA A)) q_min xs d :=
      (mWRun_faProj_iff_ex hk M (DFA.toFA A) q_min xs d).mpr ⟨y, hrun_min⟩
    have hq_pad : mWRun k M (faProjPad (DFA.toFA A)) q_min xs d :=
      (mWRun_faProjPad_iff_faProj M (DFA.toFA A) q_min xs d).mpr hq_proj
    obtain ⟨⟨H, hqH⟩, hHrun⟩ :=
      (mWRun_faDet_iff hk M (faProjPad (DFA.toFA A)) q_min xs d).mp hq_pad
    rw [← faDet_faProjPad_toFA A]
    refine ⟨H, ?_, hHrun⟩
    rw [faDet_accept]
    exact ⟨q_min, hqH, hq_min_acc⟩

/-- A `DFA` over `Fin m → Fin k` is trailing-zero invariant if reading the all-zero symbol
`0 : Fin m → Fin k` preserves membership in `A.accept`. -/
def IsTrailingZeroInvariant (k m : ℕ) [NeZero k] {Q : Type*} (A : DFA (Fin m → Fin k) Q) :
    Prop :=
  ∀ q : Q, q ∈ A.accept ↔ A.step q 0 ∈ A.accept

/-- Definitional unfolding of `IsTrailingZeroInvariant`. -/
theorem isTrailingZeroInvariant_def (k m : ℕ) [NeZero k] {Q : Type*}
    (A : DFA (Fin m → Fin k) Q) :
    IsTrailingZeroInvariant k m A = (∀ q : Q, q ∈ A.accept ↔ A.step q 0 ∈ A.accept) := rfl

/-- Equivalence characterization of `IsTrailingZeroInvariant`. -/
theorem isTrailingZeroInvariant_iff (k m : ℕ) [NeZero k] {Q : Type*}
    (A : DFA (Fin m → Fin k) Q) :
    IsTrailingZeroInvariant k m A ↔ ∀ q : Q, q ∈ A.accept ↔ A.step q 0 ∈ A.accept := Iff.rfl

/-- `DFA.comap` along coordinate reindexing preserves `IsTrailingZeroInvariant`. -/
theorem isTrailingZeroInvariant_comap {k m n : ℕ} [NeZero k] {Q : Type*}
    {A : DFA (Fin m → Fin k) Q} (hA : IsTrailingZeroInvariant k m A) (f : Fin m → Fin n) :
    IsTrailingZeroInvariant k n (A.comap fun a i ↦ a (f i)) := by
  intro q
  change q ∈ A.accept ↔ A.step q (fun i ↦ (0 : Fin n → Fin k) (f i)) ∈ A.accept
  exact hA q

/-- `DFA.prodInter` preserves `IsTrailingZeroInvariant`. -/
theorem isTrailingZeroInvariant_prodInter {k m : ℕ} [NeZero k] {Q₁ Q₂ : Type*}
    {A₁ : DFA (Fin m → Fin k) Q₁} {A₂ : DFA (Fin m → Fin k) Q₂}
    (h₁ : IsTrailingZeroInvariant k m A₁) (h₂ : IsTrailingZeroInvariant k m A₂) :
    IsTrailingZeroInvariant k m (A₁.prodInter A₂) := by
  intro ⟨q₁, q₂⟩
  change (q₁, q₂) ∈ A₁.accept ×ˢ A₂.accept ↔
    (A₁.step q₁ 0, A₂.step q₂ 0) ∈ A₁.accept ×ˢ A₂.accept
  simp only [Set.mem_prod]
  exact and_congr (h₁ q₁) (h₂ q₂)

/-- Complement `Aᶜ` preserves `IsTrailingZeroInvariant`. -/
theorem isTrailingZeroInvariant_compl {k m : ℕ} [NeZero k] {Q : Type*}
    {A : DFA (Fin m → Fin k) Q} (hA : IsTrailingZeroInvariant k m A) :
    IsTrailingZeroInvariant k m Aᶜ := by
  intro q
  exact (hA q).not

/-- `DFA.projectLast` preserves `IsTrailingZeroInvariant`. -/
theorem isTrailingZeroInvariant_projectLast {k m : ℕ} [NeZero k] {Q : Type*}
    {A : DFA (Fin (m + 1) → Fin k) Q} (hA : IsTrailingZeroInvariant k (m + 1) A) :
    IsTrailingZeroInvariant k m A.projectLast := by
  intro H
  rw [← faDet_faProjPad_toFA A]
  have hstep_pad : ∀ (q : Q) (a : Fin m → Fin k),
      (faProjPad (DFA.toFA A)).step q a = ⋃ b : Fin k, {A.step q (Fin.snoc a b)} :=
    fun _ _ ↦ rfl
  simp only [faDet_accept, faDet_step, hstep_pad]
  constructor
  · rintro ⟨q, hqH, hqacc⟩
    rw [mem_faProjPad_accept_iff] at hqacc
    obtain ⟨u, q', hq'acc, hq'reach⟩ := hqacc
    rw [dfa_toFA_toNFA, DFA.toNFA_evalFrom_match, Set.mem_singleton_iff] at hq'reach
    subst hq'reach
    cases u with
    | nil =>
      have h0_eq : Fin.snoc (0 : Fin m → Fin k) (0 : Fin k) = (0 : Fin (m + 1) → Fin k) := by
        funext j; refine Fin.lastCases (by simp) (fun _ ↦ by simp) j
      have hstep_acc : A.step q (Fin.snoc (0 : Fin m → Fin k) 0) ∈ A.accept := by
        rw [h0_eq]
        change q ∈ A.accept at hq'acc
        exact (hA q).mp hq'acc
      refine ⟨A.step q (Fin.snoc 0 0),
        Set.mem_iUnion₂.mpr ⟨q, hqH, Set.mem_iUnion.mpr ⟨0, rfl⟩⟩, ?_⟩
      exact (mem_faProjPad_accept_iff (DFA.toFA A) _).mpr ⟨[], _, hstep_acc, rfl⟩
    | cons b u' =>
      refine ⟨A.step q (Fin.snoc 0 b),
        Set.mem_iUnion₂.mpr ⟨q, hqH, Set.mem_iUnion.mpr ⟨b, rfl⟩⟩, ?_⟩
      rw [mem_faProjPad_accept_iff]
      refine ⟨u', _, hq'acc, ?_⟩
      rw [dfa_toFA_toNFA, DFA.toNFA_evalFrom_match, Set.mem_singleton_iff]
      rfl
  · rintro ⟨q', hq'_mem, hq'acc⟩
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hq'_mem
    rcases hq'_mem with ⟨q, hqH, b, rfl⟩
    rw [mem_faProjPad_accept_iff] at hq'acc
    obtain ⟨u, q_end, hq_end, hreach⟩ := hq'acc
    rw [dfa_toFA_toNFA, DFA.toNFA_evalFrom_match, Set.mem_singleton_iff] at hreach
    refine ⟨q, hqH, (mem_faProjPad_accept_iff (DFA.toFA A) q).mpr ⟨b :: u, q_end, hq_end, ?_⟩⟩
    rw [dfa_toFA_toNFA, DFA.toNFA_evalFrom_match, Set.mem_singleton_iff]
    exact hreach

private lemma isDelta0_trailingZeroInd {k m : ℕ} {Q : Type} [Fintype Q]
    (A : DFA (Fin m → Fin k) Q) :
    IsDelta0 ((&(Fin.last m).castSucc).le &(Fin.last (m + 1)) ⟹
      ((BoundedFormula.iSup fun q : {q : Q // q ∈ A.accept} ↦
          wFormulaApp k (DFA.toFA A) q.1 (fun i : Fin m ↦ &(Fin.castSucc (Fin.castSucc i)))
            &(Fin.last (m + 1))) ⇔
       (BoundedFormula.iSup fun q : {q : Q // q ∈ A.accept} ↦
          wFormulaApp k (DFA.toFA A) q.1 (fun i : Fin m ↦ &(Fin.castSucc (Fin.castSucc i)))
            &(Fin.last m).castSucc))) :=
  isDelta0_imp (isDelta0_le _ _)
    (isDelta0_iff_connective
      (isDelta0_iSup fun _ ↦ isDelta0_wFormulaApp _ _ _ _ _)
      (isDelta0_iSup fun _ ↦ isDelta0_wFormulaApp _ _ _ _ _))

/-- Fundamental trailing-zero-invariance theorem: for any trailing-zero-invariant DFA `A`,
padding the run length from `d` to `d' ≥ d` (when all `xs i < d`) preserves accepting `mWRun`
existence in every model of `T_k_ind k` (`2 ≤ k`). -/
theorem exists_mWRun_accept_iff_of_isTrailingZeroInvariant {k m : ℕ} (hk : 2 ≤ k) (M : Type*)
    [L_BA.Structure M] [M ⊨ T_k_ind k] {Q : Type} [Finite Q] {A : DFA (Fin m → Fin k) Q}
    (hA : @IsTrailingZeroInvariant k m ⟨by omega⟩ Q A)
    (xs : Fin m → M) {d d' : M} (hd : mPk M d) (hd' : mPk M d') (hle : mLe M d d')
    (hxs : ∀ i : Fin m, mLt M (xs i) d) :
    (∃ q ∈ A.accept, mWRun k M (DFA.toFA A) q xs d') ↔
      (∃ q ∈ A.accept, mWRun k M (DFA.toFA A) q xs d) := by
  classical
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  let _ : NeZero k := ⟨by omega⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  let φ : L_BA.BoundedFormula Empty ((m + 1) + 1) :=
    (&(Fin.last m).castSucc).le &(Fin.last (m + 1)) ⟹
      ((BoundedFormula.iSup fun q : {q : Q // q ∈ A.accept} ↦
          wFormulaApp k (DFA.toFA A) q.1 (fun i : Fin m ↦ &(Fin.castSucc (Fin.castSucc i)))
            &(Fin.last (m + 1))) ⇔
       (BoundedFormula.iSup fun q : {q : Q // q ∈ A.accept} ↦
          wFormulaApp k (DFA.toFA A) q.1 (fun i : Fin m ↦ &(Fin.castSucc (Fin.castSucc i)))
            &(Fin.last m).castSucc))
  have hreal : ∀ r : M, φ.Realize Empty.elim (Fin.snoc (Fin.snoc xs d) r) ↔
      (mLe M d r →
        ((∃ q ∈ A.accept, mWRun k M (DFA.toFA A) q xs r) ↔
         (∃ q ∈ A.accept, mWRun k M (DFA.toFA A) q xs d))) := fun r ↦ by
    simp only [φ, realize_imp, realize_term_le_mLe, realize_iff, realize_iSup,
      realize_wFormulaApp, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc, Subtype.exists, exists_prop]
  have hind : ∀ r : M, mPk M r → φ.Realize Empty.elim (Fin.snoc (Fin.snoc xs d) r) := by
    refine mIndSchema k M φ (isDelta0_trailingZeroInd A) (Fin.snoc xs d) ?_ ?_
    · rw [hreal]
      intro hd_le_1
      have h1_le_d : mLe M (mOne M) d := mOne_le_of_pos k M hd.1
      have hd_eq : d = mOne M := mLe_antisymm k M hd_le_1 h1_le_d
      rw [hd_eq]
    · intro d0 hd0 ih
      rw [hreal] at ih ⊢
      intro hle_kd0
      rcases mLt_or_eq_of_mLe k M hle_kd0 with hlt_kd0 | heq_kd0
      · have hdd0 : mLe M d d0 := (mPk_lt_mul_k_iff_le k M hk hd0 hd).mp hlt_kd0
        have hstep : (∃ q ∈ A.accept, mWRun k M (DFA.toFA A) q xs (mMulNat M k d0)) ↔
            (∃ q ∈ A.accept, mWRun k M (DFA.toFA A) q xs d0) := by
          have hxs0 : ∀ i : Fin m, mDigitEq M (xs i) d0 ((0 : Fin m → Fin k) i).1 := fun i ↦ by
            simpa only [Pi.zero_apply, Fin.val_zero] using
              mDigitEq_zero_of_lt k M (mLt_of_mLt_of_mLe k M (hxs i) hdd0) hd0
          constructor
          · rintro ⟨q₁, hq₁_acc, hrun₁⟩
            obtain ⟨q, a, hrun, hstep, hdig⟩ := (mWRun_mul_k_iff hk M _ _ _ hd0).mp hrun₁
            have ha0 : a = 0 := funext fun i ↦ by
              by_contra hne
              exact mDigitEq_unique_of_fin k M hne (hdig i) (hxs0 i)
            subst ha0
            rw [dfa_toFA_def, Set.mem_singleton_iff] at hstep
            have hq_acc : q ∈ A.accept := (hA q).mpr (hstep ▸ hq₁_acc)
            exact ⟨q, hq_acc, hrun⟩
          · rintro ⟨q, hq_acc, hrun⟩
            refine ⟨A.step q 0, (hA q).mp hq_acc,
              (mWRun_mul_k_iff hk M _ _ _ hd0).mpr ⟨q, 0, hrun, rfl, hxs0⟩⟩
        exact hstep.trans (ih hdd0)
      · rw [← heq_kd0]
  exact ((hreal d').mp (hind d' hd')) hle

end CompositionalDFA

end Papers.arxiv_2605_28408
