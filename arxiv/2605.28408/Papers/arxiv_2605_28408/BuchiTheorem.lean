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

public import Papers.arxiv_2605_28408.BaseCase

import Mathlib.Tactic.FinCases

/-!
# Compositional DFA Combinators, Term-Graph Automata, and `theorem_Buchi_formalized`

This module extends the base-case DFA equivalences of `BaseCase.lean` to arbitrary
$\mathcal{L}_{\mathsf{BA}}$ terms and formulas:
1. Compositional `wGGraphFormula` equivalences under DFA complement (`Aᶜ`), product intersection
   (`DFA.prodInter`), coordinate reindexing (`DFA.comap`), and trailing-zero-padded existential
   projection (`DFA.projectLast`);
2. Term-graph DFA construction (`term_dfa_exists`) for arbitrary nested $\mathcal{L}_{\mathsf{BA}}$
   terms;
3. `theorem_Buchi_formalized` inside both $\mathsf{T}_{k,\mathrm{ind}}$ and $\mathsf{T}_k$
   (`theorem_Buchi_formalized_ind`, `theorem_Buchi_formalized`).

## Main declarations

- Compositional DFA formulas: `dfaEmpty`, `dfaEmpty_def`, `isTrailingZeroInvariant_dfaEmpty`,
  `realize_wGGraphFormula_dfaEmpty`, `realize_wGGraphFormula_comap_iff`,
  `realize_wGGraphFormula_prodInter_iff`, `realize_wGGraphFormula_compl_iff`,
  `realize_wGGraphFormula_projectLast_iff`.
- Term-graph and formalized Büchi theorem: `term_dfa_exists`, `theorem_Buchi_formalized_ind`,
  `theorem_Buchi_formalized`.

## Source correspondence

- `paper__1_.tex`: Section 3 (`theorem_Buchi_formalized`).

## Formalization Notes

- Minor proof typo in `theorem_Buchi_formalized` (`paper__1_.tex`, line 796): states
  "$\overline{A}$ is a DFA for $\psi$" when $\varphi = \neg \psi$ (formalized faithfully as
  $\neg \psi$).
-/

@[expose] public section

namespace Papers.arxiv_2605_28408

open FirstOrder FirstOrder.Language Structure BoundedFormula

/-! ### 1. Compositional `wGGraphFormula` Equivalences for DFA Operations -/

section CompositionalGGraph

/-- Empty-language 1-state DFA over `Fin m → Fin k`. -/
def dfaEmpty (k m : ℕ) : DFA (Fin m → Fin k) Unit where
  step _ _ := ()
  start := ()
  accept := ∅

theorem dfaEmpty_def (k m : ℕ) :
    dfaEmpty k m = ⟨fun _ _ ↦ (), (), ∅⟩ := rfl

/-- `dfaEmpty k m` is trailing-zero invariant. -/
theorem isTrailingZeroInvariant_dfaEmpty (k m : ℕ) [NeZero k] :
    IsTrailingZeroInvariant k m (dfaEmpty k m) := by
  rw [isTrailingZeroInvariant_iff]; intro _; rfl

/-- `wGGraphFormula k m (dfaEmpty k m)` always realizes to `False`. -/
theorem realize_wGGraphFormula_dfaEmpty {M : Type*} [L_BA.Structure M] (k m : ℕ)
    (xs : Fin m → M) :
    (wGGraphFormula k m (dfaEmpty k m)).Realize Empty.elim xs ↔ False := by
  rw [realize_wGGraphFormula]; simp [dfaEmpty_def]

private lemma exists_mPk_forall_lt {k m : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_ind k] (xs : Fin m → M) :
    ∃ d : M, mPk M d ∧ ∀ i : Fin m, mLt M (xs i) d := by
  obtain ⟨d, _, hg⟩ := exists_mGGraph_le_mSumMulK k M hk xs
  exact ⟨d, mPk_of_mGGraph k M hg, fun i ↦ lt_of_mGGraph k M hg i⟩

/-- Reindexing inputs via `DFA.comap` inside `wGGraphFormula` corresponds to composing `xs ∘ f`
in every model of `T_k_ind k` (`2 ≤ k`). -/
theorem realize_wGGraphFormula_comap_iff {k m n : ℕ} (hk : 2 ≤ k) (M : Type*)
    [L_BA.Structure M] [M ⊨ T_k_ind k] {Q : Type} [Fintype Q]
    (A : DFA (Fin m → Fin k) Q) (hA : @IsTrailingZeroInvariant k m ⟨by omega⟩ Q A)
    (f : Fin m → Fin n) (xs : Fin n → M) :
    (wGGraphFormula k n (A.comap fun a i ↦ a (f i))).Realize Empty.elim xs ↔
      (wGGraphFormula k m A).Realize Empty.elim (xs ∘ f) := by
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨d, hd, hxs⟩ := exists_mPk_forall_lt hk M xs
  have hxs_f : ∀ i : Fin m, mLt M ((xs ∘ f) i) d := fun i ↦ hxs (f i)
  rw [realize_wGGraphFormula_iff_of_isTrailingZeroInvariant hk M _
      (isTrailingZeroInvariant_comap hA f) xs hd hxs,
    realize_wGGraphFormula_iff_of_isTrailingZeroInvariant hk M A hA (xs ∘ f) hd hxs_f]
  exact exists_congr fun q ↦ and_congr Iff.rfl (mWRun_dfaComap_iff hk M A f q xs hd)

/-- Product intersection `A₁.prodInter A₂` inside `wGGraphFormula` realizes as the conjunction
of the two component formulas in every model of `T_k_ind k` (`2 ≤ k`). -/
theorem realize_wGGraphFormula_prodInter_iff {k m : ℕ} (hk : 2 ≤ k) (M : Type*)
    [L_BA.Structure M] [M ⊨ T_k_ind k] {Q₁ Q₂ : Type} [Fintype Q₁] [Fintype Q₂]
    (A₁ : DFA (Fin m → Fin k) Q₁) (A₂ : DFA (Fin m → Fin k) Q₂)
    (h₁ : @IsTrailingZeroInvariant k m ⟨by omega⟩ Q₁ A₁)
    (h₂ : @IsTrailingZeroInvariant k m ⟨by omega⟩ Q₂ A₂) (xs : Fin m → M) :
    (wGGraphFormula k m (A₁.prodInter A₂)).Realize Empty.elim xs ↔
      (wGGraphFormula k m A₁).Realize Empty.elim xs ∧
        (wGGraphFormula k m A₂).Realize Empty.elim xs := by
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨d, hd, hxs⟩ := exists_mPk_forall_lt hk M xs
  rw [realize_wGGraphFormula_iff_of_isTrailingZeroInvariant hk M _
      (isTrailingZeroInvariant_prodInter h₁ h₂) xs hd hxs,
    realize_wGGraphFormula_iff_of_isTrailingZeroInvariant hk M A₁ h₁ xs hd hxs,
    realize_wGGraphFormula_iff_of_isTrailingZeroInvariant hk M A₂ h₂ xs hd hxs]
  exact mWRun_prodInter_iff hk M A₁ A₂ xs hd

/-- Complement DFA `Aᶜ` inside `wGGraphFormula` realizes as the negation of `wGGraphFormula k m A`
in every model of `T_k_ind k` (`2 ≤ k`). -/
theorem realize_wGGraphFormula_compl_iff {k m : ℕ} (hk : 2 ≤ k) (M : Type*)
    [L_BA.Structure M] [M ⊨ T_k_ind k] {Q : Type} [Fintype Q]
    (A : DFA (Fin m → Fin k) Q) (hA : @IsTrailingZeroInvariant k m ⟨by omega⟩ Q A)
    (xs : Fin m → M) :
    (wGGraphFormula k m Aᶜ).Realize Empty.elim xs ↔
      ¬ (wGGraphFormula k m A).Realize Empty.elim xs := by
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨d, hd, hxs⟩ := exists_mPk_forall_lt hk M xs
  rw [realize_wGGraphFormula_iff_of_isTrailingZeroInvariant hk M Aᶜ
      (isTrailingZeroInvariant_compl hA) xs hd hxs,
    realize_wGGraphFormula_iff_of_isTrailingZeroInvariant hk M A hA xs hd hxs]
  exact mWRun_compl_iff hk M A xs hd

/-- Trailing-zero-padded projection `A.projectLast` inside `wGGraphFormula` realizes as existential
quantification over the last coordinate in every model of `T_k_ind k` (`2 ≤ k`). -/
theorem realize_wGGraphFormula_projectLast_iff {k m : ℕ} (hk : 2 ≤ k) (M : Type*)
    [L_BA.Structure M] [M ⊨ T_k_ind k] {Q : Type} [Fintype Q] [Fintype (Set Q)]
    (A : DFA (Fin (m + 1) → Fin k) Q) (hA : @IsTrailingZeroInvariant k (m + 1) ⟨by omega⟩ Q A)
    (xs : Fin m → M) :
    (wGGraphFormula k m A.projectLast).Realize Empty.elim xs ↔
      ∃ y : M, (wGGraphFormula k (m + 1) A).Realize Empty.elim (Fin.snoc xs y) := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨d, hd, hxs⟩ := exists_mPk_forall_lt hk M xs
  rw [realize_wGGraphFormula_iff_of_isTrailingZeroInvariant hk M A.projectLast
      (isTrailingZeroInvariant_projectLast hA) xs hd hxs,
    mWRun_projectLast_iff hk M A xs hd hxs]
  constructor
  · rintro ⟨y, d₁, hd₁, hle_d, hy_lt, hrun⟩
    let xy : Fin (m + 1) → M := Fin.snoc xs y
    have hxy_lt : ∀ i : Fin (m + 1), mLt M (xy i) d₁ := fun i ↦
      Fin.lastCases (by simpa only [xy, Fin.snoc_last] using hy_lt)
        (fun j ↦ by simpa only [xy, Fin.snoc_castSucc] using mLt_of_mLt_of_mLe k M (hxs j) hle_d) i
    exact ⟨y, (realize_wGGraphFormula_iff_of_isTrailingZeroInvariant hk M A hA
      xy hd₁ hxy_lt).mpr hrun⟩
  · rintro ⟨y, hy⟩
    let xy : Fin (m + 1) → M := Fin.snoc xs y
    obtain ⟨d₁, hd₁, hbig⟩ := exists_mPk_forall_lt hk M (Fin.snoc xy d)
    have hxy_lt : ∀ i : Fin (m + 1), mLt M (xy i) d₁ := fun i ↦ by
      simpa only [Fin.snoc_castSucc] using hbig i.castSucc
    have hd_lt : mLt M d d₁ := by simpa only [Fin.snoc_last] using hbig (Fin.last (m + 1))
    have hy_lt : mLt M y d₁ := by simpa only [xy, Fin.snoc_last] using hxy_lt (Fin.last m)
    have hrun := (realize_wGGraphFormula_iff_of_isTrailingZeroInvariant hk M A hA
      xy hd₁ hxy_lt).mp hy
    exact ⟨y, d₁, hd₁, hd_lt.1, hy_lt, hrun⟩

end CompositionalGGraph

/-! ### 2. Base DFA Wrappers, Term-Graph Automata, and `theorem_Buchi_formalized` -/

section BuchiFormalized

private abbrev comapIdx {k m n : ℕ} {Q : Type} (A : DFA (Fin m → Fin k) Q) (f : Fin m → Fin n) :
    DFA (Fin n → Fin k) Q :=
  A.comap fun a i ↦ a (f i)

private lemma realize_of_hilbertProves_alls_ind {k m : ℕ} {φ : L_BA.BoundedFormula Empty m}
    (hprov : (T_k_ind k).HilbertProves φ.alls) (M : Type) [L_BA.Structure M]
    [M ⊨ T_k_ind k] (xs : Fin m → M) : φ.Realize Empty.elim xs := by
  let _ : Nonempty M := ⟨mZero M⟩
  have hreal := Theory.models_sentence_iff.mp (Theory.hilbertProves_iff_models.mp hprov) ⟨M⟩
  rw [Sentence.realize_alls] at hreal
  exact hreal xs

private lemma realize_wGGraphFormula_dfaZero {k : ℕ} (hk : 2 ≤ k) (M : Type)
    [L_BA.Structure M] [M ⊨ T_k_ind k] (x : M) :
    (wGGraphFormula k 1 (dfaZero k)).Realize Empty.elim ![x] ↔ x = mZero M := by
  have h := realize_of_hilbertProves_alls_ind (hilbertProves_zero_iff_wGGraphFormula_ind hk) M ![x]
  simp only [realize_iff, realize_bdEqual, realize_termZero, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero] at h
  exact h.symm

private lemma realize_wGGraphFormula_dfaSucc {k : ℕ} (hk : 2 ≤ k) (M : Type)
    [L_BA.Structure M] [M ⊨ T_k_ind k] (x y : M) :
    (wGGraphFormula k 2 (dfaSucc k)).Realize Empty.elim ![x, y] ↔ mSucc M x = y := by
  have h := realize_of_hilbertProves_alls_ind (hilbertProves_succ_iff_wGGraphFormula_ind hk)
    M ![x, y]
  simp only [realize_iff, realize_bdEqual, realize_termSucc, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  exact h.symm

private lemma realize_wGGraphFormula_dfaAdd {k : ℕ} (hk : 2 ≤ k) (M : Type)
    [L_BA.Structure M] [M ⊨ T_k_ind k] (x y z : M) :
    (wGGraphFormula k 3 (dfaAdd k)).Realize Empty.elim ![x, y, z] ↔ mAdd M x y = z := by
  have h := realize_of_hilbertProves_alls_ind (hilbertProves_add_iff_wGGraphFormula_ind hk)
    M ![x, y, z]
  simp only [realize_iff, realize_bdEqual, realize_termAdd, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  exact h.symm

private lemma realize_wGGraphFormula_dfaVp {k : ℕ} (hk : 2 ≤ k) (M : Type)
    [L_BA.Structure M] [M ⊨ T_k_ind k] (x y : M) :
    (wGGraphFormula k 2 (dfaVp k)).Realize Empty.elim ![x, y] ↔ mVp M x = y := by
  have h := realize_of_hilbertProves_alls_ind (hilbertProves_vp_iff_wGGraphFormula_ind hk)
    M ![x, y]
  simp only [realize_iff, realize_bdEqual, realize_termVp, Term.realize_var,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  exact h.symm

private lemma realize_wGGraphFormula_dfaLe {k : ℕ} (hk : 2 ≤ k) (M : Type)
    [L_BA.Structure M] [M ⊨ T_k_ind k] (x y : M) :
    (wGGraphFormula k 2 (dfaLe k)).Realize Empty.elim ![x, y] ↔ mLe M x y := by
  have h := realize_of_hilbertProves_alls_ind (hilbertProves_le_iff_wGGraphFormula_ind hk)
    M ![x, y]
  simp only [realize_iff, realize_term_le_mLe, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  exact h.symm

private lemma term_graph_unary_dfa {k m : ℕ} (hk : 2 ≤ k)
    {Q₀ Qop : Type} [Fintype Q₀] [Fintype Qop]
    (A₀ : DFA (Fin (m + 1) → Fin k) Q₀) (Aop : DFA (Fin 2 → Fin k) Qop)
    (h₀ : @IsTrailingZeroInvariant k (m + 1) ⟨by omega⟩ Q₀ A₀)
    (hop : @IsTrailingZeroInvariant k 2 ⟨by omega⟩ Qop Aop)
    (tEval : ∀ (M : Type) [L_BA.Structure M], (Fin m → M) → M)
    (opM : ∀ (M : Type) [L_BA.Structure M], M → M → Prop)
    (ht : ∀ (M : Type) [L_BA.Structure M] [M ⊨ T_k_ind k] (xs : Fin m → M) (z : M),
      (wGGraphFormula k (m + 1) A₀).Realize Empty.elim (Fin.snoc xs z) ↔ tEval M xs = z)
    (hop_real : ∀ (M : Type) [L_BA.Structure M] [M ⊨ T_k_ind k] (z y : M),
      (wGGraphFormula k 2 Aop).Realize Empty.elim ![z, y] ↔ opM M z y) :
    ∃ (Q : Type) (_ : Fintype Q) (A : DFA (Fin (m + 1) → Fin k) Q),
      @IsTrailingZeroInvariant k (m + 1) ⟨by omega⟩ Q A ∧
        ∀ (M : Type) [L_BA.Structure M] [M ⊨ T_k_ind k] (xs : Fin m → M) (y : M),
          (wGGraphFormula k (m + 1) A).Realize Empty.elim (Fin.snoc xs y) ↔
            opM M (tEval M xs) y := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  let g₀ : Fin (m + 1) → Fin (m + 2) :=
    Fin.snoc (fun i : Fin m ↦ i.castSucc.castSucc) (Fin.last (m + 1))
  let g₁ : Fin 2 → Fin (m + 2) := ![Fin.last (m + 1), (Fin.last m).castSucc]
  let B := (comapIdx A₀ g₀).prodInter (comapIdx Aop g₁)
  have hB : @IsTrailingZeroInvariant k (m + 2) ⟨by omega⟩ _ B :=
    isTrailingZeroInvariant_prodInter
      (isTrailingZeroInvariant_comap h₀ g₀) (isTrailingZeroInvariant_comap hop g₁)
  refine ⟨Set (Q₀ × Qop), inferInstance, B.projectLast, isTrailingZeroInvariant_projectLast hB, ?_⟩
  intro M _ _ xs y
  rw [realize_wGGraphFormula_projectLast_iff hk M B hB]
  have hex : (∃ z : M, (wGGraphFormula k (m + 2) B).Realize Empty.elim (Fin.snoc (Fin.snoc xs y) z))
      ↔ ∃ z : M, tEval M xs = z ∧ opM M z y := by
    refine exists_congr fun z ↦ ?_
    rw [realize_wGGraphFormula_prodInter_iff hk M _ _
        (isTrailingZeroInvariant_comap h₀ g₀) (isTrailingZeroInvariant_comap hop g₁),
      realize_wGGraphFormula_comap_iff hk M A₀ h₀ g₀,
      realize_wGGraphFormula_comap_iff hk M Aop hop g₁]
    have hg₀ : (Fin.snoc (Fin.snoc xs y) z) ∘ g₀ = Fin.snoc xs z := by
      funext i; refine Fin.lastCases (by simp [g₀]) (fun r ↦ by simp [g₀]) i
    have hg₁ : (Fin.snoc (Fin.snoc xs y) z) ∘ g₁ = ![z, y] := by
      funext i; fin_cases i <;> simp [g₁]
    rw [hg₀, hg₁, ht M xs z, hop_real M z y]
  exact hex.trans ⟨fun ⟨_, hz, h⟩ ↦ hz ▸ h, fun h ↦ ⟨tEval M xs, rfl, h⟩⟩

private lemma binary_term_compose_dfa {k n_in n_out r : ℕ} (hk : 2 ≤ k)
    {Q₀ Q₁ Q₂ : Type} [Fintype Q₀] [Fintype Q₁] [Fintype Q₂]
    (A₀ : DFA (Fin n_in → Fin k) Q₀) (A₁ : DFA (Fin n_in → Fin k) Q₁)
    (A₂ : DFA (Fin r → Fin k) Q₂)
    (h₀ : @IsTrailingZeroInvariant k n_in ⟨by omega⟩ Q₀ A₀)
    (h₁ : @IsTrailingZeroInvariant k n_in ⟨by omega⟩ Q₁ A₁)
    (h₂ : @IsTrailingZeroInvariant k r ⟨by omega⟩ Q₂ A₂)
    (g₀ g₁ : Fin n_in → Fin (n_out + 2)) (g₂ : Fin r → Fin (n_out + 2)) :
    let B := (comapIdx A₀ g₀).prodInter ((comapIdx A₁ g₁).prodInter (comapIdx A₂ g₂))
    @IsTrailingZeroInvariant k n_out ⟨by omega⟩ (Set (Set (Q₀ × (Q₁ × Q₂))))
        B.projectLast.projectLast ∧
      ∀ (M : Type) [L_BA.Structure M] [M ⊨ T_k_ind k] (xs : Fin n_out → M),
        (wGGraphFormula k n_out B.projectLast.projectLast).Realize Empty.elim xs ↔
          ∃ z₀ z₁ : M,
            (wGGraphFormula k n_in A₀).Realize Empty.elim ((Fin.snoc (Fin.snoc xs z₀) z₁) ∘ g₀) ∧
            (wGGraphFormula k n_in A₁).Realize Empty.elim ((Fin.snoc (Fin.snoc xs z₀) z₁) ∘ g₁) ∧
            (wGGraphFormula k r A₂).Realize Empty.elim ((Fin.snoc (Fin.snoc xs z₀) z₁) ∘ g₂) := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  let B₁ := comapIdx A₁ g₁
  let B₂ := comapIdx A₂ g₂
  let B := (comapIdx A₀ g₀).prodInter (B₁.prodInter B₂)
  have hB : @IsTrailingZeroInvariant k (n_out + 2) ⟨by omega⟩ _ B :=
    isTrailingZeroInvariant_prodInter (isTrailingZeroInvariant_comap h₀ g₀)
      (isTrailingZeroInvariant_prodInter (isTrailingZeroInvariant_comap h₁ g₁)
        (isTrailingZeroInvariant_comap h₂ g₂))
  refine ⟨isTrailingZeroInvariant_projectLast (isTrailingZeroInvariant_projectLast hB),
    fun M _ _ xs ↦ ?_⟩
  rw [realize_wGGraphFormula_projectLast_iff hk M _ (isTrailingZeroInvariant_projectLast hB)]
  refine exists_congr fun z₀ ↦ ?_
  rw [realize_wGGraphFormula_projectLast_iff hk M B hB]
  refine exists_congr fun z₁ ↦ ?_
  rw [realize_wGGraphFormula_prodInter_iff hk M _ _
      (isTrailingZeroInvariant_comap h₀ g₀)
      (isTrailingZeroInvariant_prodInter (isTrailingZeroInvariant_comap h₁ g₁)
        (isTrailingZeroInvariant_comap h₂ g₂)),
    realize_wGGraphFormula_prodInter_iff hk M B₁ B₂
      (isTrailingZeroInvariant_comap h₁ g₁) (isTrailingZeroInvariant_comap h₂ g₂),
    realize_wGGraphFormula_comap_iff hk M A₀ h₀ g₀,
    realize_wGGraphFormula_comap_iff hk M A₁ h₁ g₁,
    realize_wGGraphFormula_comap_iff hk M A₂ h₂ g₂]

/-- For every base-`k` (`2 ≤ k`) and every `L_BA`-term `t` in `m` bound variables, there exists a
trailing-zero-invariant DFA `A` over `Fin (m + 1) → Fin k` whose `wGGraphFormula` defines the
graph `t(x̄) = y` uniformly across all models of `T_k_ind k`. -/
theorem term_dfa_exists {k m : ℕ} (hk : 2 ≤ k) (t : L_BA.Term (Empty ⊕ Fin m)) :
    ∃ (Q : Type) (_ : Fintype Q) (A : DFA (Fin (m + 1) → Fin k) Q),
      @IsTrailingZeroInvariant k (m + 1) ⟨by omega⟩ Q A ∧
        ∀ (M : Type) [L_BA.Structure M] [M ⊨ T_k_ind k] (xs : Fin m → M) (y : M),
          (wGGraphFormula k (m + 1) A).Realize Empty.elim (Fin.snoc xs y) ↔
            t.realize (Sum.elim Empty.elim xs) = y := by
  let _ : NeZero k := ⟨by omega⟩
  induction t with
  | var v =>
    rcases v with e | j
    · exact e.elim
    · let f₁ : Fin 2 → Fin (m + 1) := ![j.castSucc, Fin.last m]
      let f₂ : Fin 2 → Fin (m + 1) := ![Fin.last m, j.castSucc]
      let A := (comapIdx (dfaLe k) f₁).prodInter (comapIdx (dfaLe k) f₂)
      refine ⟨Fin 2 × Fin 2, inferInstance, A,
        isTrailingZeroInvariant_prodInter
          (isTrailingZeroInvariant_comap (isTrailingZeroInvariant_dfaLe k) f₁)
          (isTrailingZeroInvariant_comap (isTrailingZeroInvariant_dfaLe k) f₂), ?_⟩
      intro M _ _ xs y
      have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
      rw [realize_wGGraphFormula_prodInter_iff hk M _ _
          (isTrailingZeroInvariant_comap (isTrailingZeroInvariant_dfaLe k) f₁)
          (isTrailingZeroInvariant_comap (isTrailingZeroInvariant_dfaLe k) f₂),
        realize_wGGraphFormula_comap_iff hk M (dfaLe k) (isTrailingZeroInvariant_dfaLe k) f₁,
        realize_wGGraphFormula_comap_iff hk M (dfaLe k) (isTrailingZeroInvariant_dfaLe k) f₂]
      have hf₁ : (Fin.snoc xs y) ∘ f₁ = ![xs j, y] := by
        funext i; fin_cases i <;> simp [f₁]
      have hf₂ : (Fin.snoc xs y) ∘ f₂ = ![y, xs j] := by
        funext i; fin_cases i <;> simp [f₂]
      rw [hf₁, hf₂, realize_wGGraphFormula_dfaLe hk M, realize_wGGraphFormula_dfaLe hk M]
      simp only [Term.realize_var, Sum.elim_inr]
      exact ⟨fun ⟨h1, h2⟩ ↦ mLe_antisymm k M h1 h2, fun h ↦ h ▸ ⟨mLe_refl k M _, mLe_refl k M _⟩⟩
  | @func l f ts ih =>
    rcases f with bf | rf
    · cases bf with
      | zero =>
        let f₀ : Fin 1 → Fin (m + 1) := ![Fin.last m]
        let A := comapIdx (dfaZero k) f₀
        refine ⟨Fin 2, inferInstance, A,
          isTrailingZeroInvariant_comap (isTrailingZeroInvariant_dfaZero k) f₀, ?_⟩
        intro M _ _ xs y
        rw [realize_wGGraphFormula_comap_iff hk M (dfaZero k)
          (isTrailingZeroInvariant_dfaZero k) f₀]
        have hf₀ : (Fin.snoc xs y) ∘ f₀ = ![y] := by funext i; fin_cases i; simp [f₀]
        rw [hf₀, realize_wGGraphFormula_dfaZero hk M]
        change y = mZero M ↔ funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.zeroFunc) _ = y
        rw [funMap_lba_zero]
        exact eq_comm
      | succ =>
        obtain ⟨Q₀, _, A₀, h₀, ht₀⟩ := ih 0
        refine term_graph_unary_dfa hk A₀ (dfaSucc k) h₀ (isTrailingZeroInvariant_dfaSucc k)
          (fun M _ xs ↦ (ts 0).realize (Sum.elim Empty.elim xs))
          (fun M _ z y ↦ mSucc M z = y) ht₀
          (fun M _ _ z y ↦ realize_wGGraphFormula_dfaSucc hk M z y)
          |>.imp fun Q ⟨inst, A, hA, hreal⟩ ↦ ⟨inst, A, hA, fun M _ _ xs y ↦ by
            rw [hreal M xs y]
            change mSucc M _ = y ↔ funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.succFunc) _ = y
            rw [funMap_lba_succ]⟩
      | vp =>
        obtain ⟨Q₀, _, A₀, h₀, ht₀⟩ := ih 0
        refine term_graph_unary_dfa hk A₀ (dfaVp k) h₀ (isTrailingZeroInvariant_dfaVp k)
          (fun M _ xs ↦ (ts 0).realize (Sum.elim Empty.elim xs))
          (fun M _ z y ↦ mVp M z = y) ht₀ (fun M _ _ z y ↦ realize_wGGraphFormula_dfaVp hk M z y)
          |>.imp fun Q ⟨inst, A, hA, hreal⟩ ↦ ⟨inst, A, hA, fun M _ _ xs y ↦ by
            rw [hreal M xs y]
            change mVp M _ = y ↔ funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.vpFunc) _ = y
            rw [funMap_lba_vp]⟩
      | add =>
        classical
        obtain ⟨Q₀, _, A₀, h₀, ht₀⟩ := ih 0
        obtain ⟨Q₁, _, A₁, h₁, ht₁⟩ := ih 1
        let g₀ : Fin (m + 1) → Fin ((m + 1) + 2) :=
          Fin.snoc (fun i : Fin m ↦ i.castSucc.castSucc.castSucc) (Fin.last (m + 1)).castSucc
        let g₁ : Fin (m + 1) → Fin ((m + 1) + 2) :=
          Fin.snoc (fun i : Fin m ↦ i.castSucc.castSucc.castSucc) (Fin.last (m + 2))
        let g₂ : Fin 3 → Fin ((m + 1) + 2) :=
          ![(Fin.last (m + 1)).castSucc, Fin.last (m + 2), (Fin.last m).castSucc.castSucc]
        obtain ⟨hinv, hcomp⟩ := binary_term_compose_dfa hk A₀ A₁ (dfaAdd k) h₀ h₁
          (isTrailingZeroInvariant_dfaAdd k) g₀ g₁ g₂
        refine ⟨_, inferInstance, _, hinv, fun M _ _ xs y ↦ ?_⟩
        rw [hcomp M (Fin.snoc xs y)]
        have hg₀ : ∀ z₀ z₁ : M,
            (Fin.snoc (Fin.snoc (Fin.snoc xs y) z₀) z₁) ∘ g₀ = Fin.snoc xs z₀ := fun z₀ z₁ ↦ by
          funext i; refine Fin.lastCases (by simp [g₀]) (fun r ↦ by simp [g₀]) i
        have hg₁ : ∀ z₀ z₁ : M,
            (Fin.snoc (Fin.snoc (Fin.snoc xs y) z₀) z₁) ∘ g₁ = Fin.snoc xs z₁ := fun z₀ z₁ ↦ by
          funext i; refine Fin.lastCases (by simp [g₁]) (fun r ↦ by simp [g₁]) i
        have hg₂ : ∀ z₀ z₁ : M,
            (Fin.snoc (Fin.snoc (Fin.snoc xs y) z₀) z₁) ∘ g₂ = ![z₀, z₁, y] := fun z₀ z₁ ↦ by
          funext i; fin_cases i <;> simp [g₂]
        have hadd : (∃ z₀ z₁ : M,
            (wGGraphFormula k (m + 1) A₀).Realize Empty.elim
              ((Fin.snoc (Fin.snoc (Fin.snoc xs y) z₀) z₁) ∘ g₀) ∧
            (wGGraphFormula k (m + 1) A₁).Realize Empty.elim
              ((Fin.snoc (Fin.snoc (Fin.snoc xs y) z₀) z₁) ∘ g₁) ∧
            (wGGraphFormula k 3 (dfaAdd k)).Realize Empty.elim
              ((Fin.snoc (Fin.snoc (Fin.snoc xs y) z₀) z₁) ∘ g₂)) ↔
            mAdd M ((ts 0).realize (Sum.elim Empty.elim xs))
              ((ts 1).realize (Sum.elim Empty.elim xs)) = y := by
          simp only [hg₀, hg₁, hg₂, ht₀ M, ht₁ M, realize_wGGraphFormula_dfaAdd hk M]
          exact ⟨fun ⟨_, _, hz₀, hz₁, h⟩ ↦ hz₀ ▸ hz₁ ▸ h, fun h ↦ ⟨_, _, rfl, rfl, h⟩⟩
        change _ ↔ funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.addFunc) _ = y
        rw [funMap_lba_add]
        exact hadd
    · exact isEmptyElim rf

private lemma formula_dfa_exists {k m : ℕ} (hk : 2 ≤ k) (φ : L_BA.BoundedFormula Empty m) :
    ∃ (Q : Type) (_ : Fintype Q) (A : DFA (Fin m → Fin k) Q),
      @IsTrailingZeroInvariant k m ⟨by omega⟩ Q A ∧
        ∀ (M : Type) [L_BA.Structure M] [M ⊨ T_k_ind k] (xs : Fin m → M),
          (wGGraphFormula k m A).Realize Empty.elim xs ↔ φ.Realize Empty.elim xs := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  induction φ with
  | @falsum n =>
    exact ⟨Unit, inferInstance, dfaEmpty k n, isTrailingZeroInvariant_dfaEmpty k n,
      fun M _ _ xs ↦ by rw [realize_wGGraphFormula_dfaEmpty]; rfl⟩
  | @equal n t₁ t₂ =>
    obtain ⟨Q₁, _, A₁, h₁, ht₁⟩ := term_dfa_exists hk t₁
    obtain ⟨Q₂, _, A₂, h₂, ht₂⟩ := term_dfa_exists hk t₂
    let A := (A₁.prodInter A₂).projectLast
    have hprod : @IsTrailingZeroInvariant k (n + 1) ⟨by omega⟩ (Q₁ × Q₂) (A₁.prodInter A₂) :=
      isTrailingZeroInvariant_prodInter h₁ h₂
    refine ⟨Set (Q₁ × Q₂), inferInstance, A, isTrailingZeroInvariant_projectLast hprod,
      fun M _ _ xs ↦ ?_⟩
    rw [realize_wGGraphFormula_projectLast_iff hk M _ hprod]
    change _ ↔ (t₁ =' t₂).Realize Empty.elim xs
    rw [realize_bdEqual]
    simp only [realize_wGGraphFormula_prodInter_iff hk M A₁ A₂ h₁ h₂, ht₁ M xs, ht₂ M xs]
    exact ⟨fun ⟨_, hz₁, hz₂⟩ ↦ hz₁.trans hz₂.symm, fun h ↦ ⟨_, rfl, h.symm⟩⟩
  | @rel n l R ts =>
    rcases R with e | rr
    · exact e.elim
    · match l, rr with
      | 2, .le =>
        obtain ⟨Q₀, _, A₀, h₀, ht₀⟩ := term_dfa_exists hk (ts 0)
        obtain ⟨Q₁, _, A₁, h₁, ht₁⟩ := term_dfa_exists hk (ts 1)
        let g₀ : Fin (n + 1) → Fin (n + 2) :=
          Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc) (Fin.last n).castSucc
        let g₁ : Fin (n + 1) → Fin (n + 2) :=
          Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc) (Fin.last (n + 1))
        let g₂ : Fin 2 → Fin (n + 2) := ![(Fin.last n).castSucc, Fin.last (n + 1)]
        obtain ⟨hinv, hcomp⟩ := binary_term_compose_dfa hk A₀ A₁ (dfaLe k) h₀ h₁
          (isTrailingZeroInvariant_dfaLe k) g₀ g₁ g₂
        refine ⟨_, inferInstance, _, hinv, fun M _ _ xs ↦ ?_⟩
        rw [hcomp M xs]
        have hg₀ : ∀ z₀ z₁ : M,
            (Fin.snoc (Fin.snoc xs z₀) z₁) ∘ g₀ = Fin.snoc xs z₀ := fun z₀ z₁ ↦ by
          funext i; refine Fin.lastCases (by simp [g₀]) (fun r ↦ by simp [g₀]) i
        have hg₁ : ∀ z₀ z₁ : M,
            (Fin.snoc (Fin.snoc xs z₀) z₁) ∘ g₁ = Fin.snoc xs z₁ := fun z₀ z₁ ↦ by
          funext i; refine Fin.lastCases (by simp [g₁]) (fun r ↦ by simp [g₁]) i
        have hg₂ : ∀ z₀ z₁ : M,
            (Fin.snoc (Fin.snoc xs z₀) z₁) ∘ g₂ = ![z₀, z₁] := fun z₀ z₁ ↦ by
          funext i; fin_cases i <;> simp [g₂]
        have hvec : (fun i : Fin 2 ↦ (ts i).realize (Sum.elim Empty.elim xs)) =
            ![(ts 0).realize (Sum.elim Empty.elim xs),
              (ts 1).realize (Sum.elim Empty.elim xs)] :=
          funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
        change _ ↔ RelMap (L := L_BA) (leSymb : L_BA.Relations 2) _
        rw [hvec, ← mLe_def]
        simp only [hg₀, hg₁, hg₂, ht₀ M, ht₁ M, realize_wGGraphFormula_dfaLe hk M]
        exact ⟨fun ⟨_, _, hz₀, hz₁, h⟩ ↦ hz₀ ▸ hz₁ ▸ h, fun h ↦ ⟨_, _, rfl, rfl, h⟩⟩
  | @imp n φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨Q₁, _, A₁, h₁, hφ₁⟩ := ih₁
    obtain ⟨Q₂, _, A₂, h₂, hφ₂⟩ := ih₂
    let A := (A₁.prodInter A₂ᶜ)ᶜ
    have hinv : @IsTrailingZeroInvariant k n ⟨by omega⟩ (Q₁ × Q₂) (A₁.prodInter A₂ᶜ) :=
      isTrailingZeroInvariant_prodInter h₁ (isTrailingZeroInvariant_compl h₂)
    refine ⟨Q₁ × Q₂, inferInstance, A, isTrailingZeroInvariant_compl hinv, fun M _ _ xs ↦ ?_⟩
    rw [realize_wGGraphFormula_compl_iff hk M _ hinv,
      realize_wGGraphFormula_prodInter_iff hk M A₁ A₂ᶜ h₁ (isTrailingZeroInvariant_compl h₂),
      realize_wGGraphFormula_compl_iff hk M A₂ h₂, hφ₁ M xs, hφ₂ M xs, realize_imp]
    tauto
  | @all n ψ ih =>
    obtain ⟨Q, _, Aψ, hψ, hreal⟩ := ih
    let A := (Aψᶜ).projectLastᶜ
    have hproj : @IsTrailingZeroInvariant k n ⟨by omega⟩ (Set Q) (Aψᶜ).projectLast :=
      isTrailingZeroInvariant_projectLast (isTrailingZeroInvariant_compl hψ)
    refine ⟨Set Q, inferInstance, A, isTrailingZeroInvariant_compl hproj, fun M _ _ xs ↦ ?_⟩
    rw [realize_wGGraphFormula_compl_iff hk M _ hproj,
      realize_wGGraphFormula_projectLast_iff hk M Aψᶜ (isTrailingZeroInvariant_compl hψ)]
    simp only [realize_wGGraphFormula_compl_iff hk M Aψ hψ, hreal M, realize_all]
    push Not; rfl

/-- **Formalized Büchi theorem** inside `T_k_ind k` (`2 ≤ k`): every `L_BA`-formula `φ` in `m`
free variables admits a trailing-zero-invariant DFA `A` such that `T_k_ind k` proves
`∀ x̄, (φ(x̄) ↔ wGGraphFormula k m A(x̄))` and `A` recognizes the base-`k` expansions of tuples
satisfying `φ` in `(ℕ, natStructure k)`. -/
theorem theorem_Buchi_formalized_ind {k m : ℕ} (hk : 2 ≤ k) (φ : L_BA.BoundedFormula Empty m) :
    ∃ (Q : Type) (_ : Fintype Q) (A : DFA (Fin m → Fin k) Q),
      @IsTrailingZeroInvariant k m ⟨by omega⟩ Q A ∧
        (T_k_ind k).HilbertProves (φ ⇔ wGGraphFormula k m A).alls ∧
        A.accepts = Nat.buchiLanguage k {v : Fin m → ℕ |
          @BoundedFormula.Realize L_BA ℕ (natStructure k) Empty m φ Empty.elim v} := by
  obtain ⟨Q, hF, A, hA, hreal⟩ := formula_dfa_exists hk φ
  have hprov : (T_k_ind k).HilbertProves (φ ⇔ wGGraphFormula k m A).alls := by
    refine Theory.hilbertProves_iff_models.mpr ?_
    rw [Theory.models_sentence_iff]
    intro M
    rw [Sentence.realize_alls]
    intro xs
    rw [realize_iff]
    exact (hreal M.Carrier xs).symm
  exact ⟨Q, hF, A, hA, hprov, dfa_accepts_eq_buchiLanguage_of_wGGraphFormula hk A hA
    (hilbertProves_of_alls hprov)⟩

/-- **Formalized Büchi theorem** (`theorem_Buchi_formalized`, `paper__1_.tex`) inside `T_k k`
(`2 ≤ k`): every `L_BA`-formula `φ` in `m` free variables admits a trailing-zero-invariant DFA
`A` such that `T_k k` proves `∀ x̄, (φ(x̄) ↔ wGGraphFormula k m A(x̄))` and `A` recognizes the
base-`k` expansions of tuples satisfying `φ` in `(ℕ, natStructure k)`. -/
theorem theorem_Buchi_formalized {k m : ℕ} (hk : 2 ≤ k) (φ : L_BA.BoundedFormula Empty m) :
    ∃ (Q : Type) (_ : Fintype Q) (A : DFA (Fin m → Fin k) Q),
      @IsTrailingZeroInvariant k m ⟨by omega⟩ Q A ∧
        (T_k k).HilbertProves (φ ⇔ wGGraphFormula k m A).alls ∧
        A.accepts = Nat.buchiLanguage k {v : Fin m → ℕ |
          @BoundedFormula.Realize L_BA ℕ (natStructure k) Empty m φ Empty.elim v} := by
  obtain ⟨Q, hF, A, hA, hprov, hacc⟩ := theorem_Buchi_formalized_ind hk φ
  exact ⟨Q, hF, A, hA, hilbertProves_T_k_of_T_k_ind hk hprov, hacc⟩

end BuchiFormalized

end Papers.arxiv_2605_28408
