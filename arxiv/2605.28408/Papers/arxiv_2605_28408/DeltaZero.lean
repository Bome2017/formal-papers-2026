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

public import Papers.arxiv_2605_28408.BasicLemmas

import Mathlib.Tactic.FinCases

/-!
# Standard Numeral Arithmetic, $\Delta_0$-Absoluteness, and $\Delta_0$-Completeness

This module formalizes standard numeral arithmetic in arbitrary models of
$\mathsf{T}_{k,\mathrm{base}}$, term and $\Delta_0$-formula absoluteness between the standard
structure $(\mathbb{N}, 0, S, +, V_k, \le)$ and arbitrary models of $\mathsf{T}_{k,\mathrm{base}}$,
and syntactic $\Delta_0$-completeness (`prop_Delta_0_completeness`) in
$\mathsf{T}_{k,\mathrm{base}}$, $\mathsf{T}_k$, and $\mathsf{T}_{k,\mathrm{ind}}$, together with
concrete positive and negative witnesses.

## Main declarations

- Numeral and order arithmetic (`M ⊨ T_k_base k`): `mLt_mSucc_iff_mLe`, `mAdd_mNumeral`,
  `mMulNat_mNumeral`, `mLe_mNumeral_iff_exists_fin`, `mLt_mNumeral_iff_lt`,
  `mLe_mNumeral_iff_le`, `mNumeral_inj`, and `mVp_mNumeral`.
- Term and $\Delta_0$-formula absoluteness: `realize_term_mNumeral`,
  `realize_isDelta0_mNumeral`, and `realize_sentence_isDelta0_iff`.
- Syntactic $\Delta_0$-completeness and concrete witnesses: `prop_Delta_0_completeness_base`,
  `prop_Delta_0_completeness`, `prop_Delta_0_completeness_ind`,
  `prop_Delta_0_completeness_iff`, `prop_Delta_0_completeness_base_iff`,
  `prop_Delta_0_completeness_ind_iff`, `delta0_witness_vp_two_six`,
  `delta0_witness_not_vp_two_six_four`, `not_hilbertProves_vp_two_six_four`,
  `delta0_witness_vp_four_eight`, and `delta0_witness_bdExLe`.

## Source correspondence

- `paper__1_.tex`: Section 3 (standard numerals,
  $\Delta_0$-absoluteness, and $\Delta_0$-completeness `prop_Delta_0_completeness` in
  $\mathsf{T}_k$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_28408

open FirstOrder FirstOrder.Language Structure BoundedFormula

/-! ### 1. Standard Numeral and Order Arithmetic in `T_k_base k` -/

section NumeralArithmetic

variable (k : ℕ) (M : Type*) [L_BA.Structure M] [M ⊨ T_k_base k]
include k

/-- Discrete order successor equivalence `x < S(y) ↔ x ≤ y` in models of `T_k_base k`. -/
theorem mLt_mSucc_iff_mLe (x y : M) : mLt M x (mSucc M y) ↔ mLe M x y := by
  rw [mLt_iff_mSucc_le k M, mSucc_eq_add_one k M x, mSucc_eq_add_one k M y,
    mAdd_le_add_right_iff k M]

/-- Addition of standard numerals commutes with interpretation in `M ⊨ T_k_base k`. -/
theorem mAdd_mNumeral (a b : ℕ) :
    mAdd M (mNumeral M a) (mNumeral M b) = mNumeral M (a + b) := by
  induction b with
  | zero => rw [mNumeral_zero, mAdd_zero k M, Nat.add_zero]
  | succ b ih =>
    rw [mNumeral_succ, mSucc_eq_add_one k M, ← mAdd_assoc k M, ih, ← mSucc_eq_add_one k M,
      ← mNumeral_succ, Nat.add_assoc]

/-- Scalar multiplication of a standard numeral commutes with interpretation in `M ⊨ T_k_base k`.
-/
theorem mMulNat_mNumeral (a b : ℕ) :
    mMulNat M a (mNumeral M b) = mNumeral M (a * b) := by
  rw [mNumeral_eq_mul_one k M b, mMulNat_assoc k M, ← mNumeral_eq_mul_one k M]

/-- Elements bounded by a standard numeral `\underline{n}` are themselves standard numerals
`\underline{j}` with `j ≤ n`. -/
theorem mLe_mNumeral_iff_exists_fin (x : M) (n : ℕ) :
    mLe M x (mNumeral M n) ↔ ∃ j : Fin (n + 1), x = mNumeral M j.1 := by
  constructor
  · intro h
    induction n generalizing x with
    | zero =>
      refine ⟨0, mLe_antisymm k M h ?_⟩
      simpa only [Fin.val_zero, mNumeral_zero] using mZero_le k M x
    | succ n ih =>
      rcases mLt_or_eq_of_mLe k M h with hlt | rfl
      · rw [mNumeral_succ, mLt_mSucc_iff_mLe k M] at hlt
        obtain ⟨j, hj⟩ := ih x hlt
        exact ⟨j.castSucc, hj⟩
      · exact ⟨Fin.last (n + 1), rfl⟩
  · rintro ⟨j, rfl⟩
    rw [mNumeral_eq_mul_one k M j.1, mNumeral_eq_mul_one k M n]
    exact mMulNat_le_mulNat k M (Nat.le_of_lt_succ j.2) (mOne M)

/-- Strict order on standard numerals matches `<` on `ℕ`. -/
theorem mLt_mNumeral_iff_lt (a b : ℕ) :
    mLt M (mNumeral M a) (mNumeral M b) ↔ a < b := by
  constructor
  · intro h
    by_contra hnot
    rw [Nat.not_lt] at hnot
    have hle : mLe M (mNumeral M b) (mNumeral M a) := by
      rw [mNumeral_eq_mul_one k M b, mNumeral_eq_mul_one k M a]
      exact mMulNat_le_mulNat k M hnot (mOne M)
    exact h.2 hle
  · intro hab
    rw [mNumeral_eq_mul_one k M a, mNumeral_eq_mul_one k M b]
    exact mMulNat_lt_mulNat k M hab (mZero_lt_mOne k M)

/-- Order on standard numerals matches `≤` on `ℕ`. -/
theorem mLe_mNumeral_iff_le (a b : ℕ) :
    mLe M (mNumeral M a) (mNumeral M b) ↔ a ≤ b := by
  rw [← not_mLt_iff_mLe k M, mLt_mNumeral_iff_lt k M, Nat.not_lt]

/-- Standard numerals are injectively embedded into every model of `T_k_base k`. -/
theorem mNumeral_inj (a b : ℕ) : mNumeral M a = mNumeral M b ↔ a = b := by
  refine ⟨fun h ↦ Nat.le_antisymm ?_ ?_, fun h ↦ h ▸ rfl⟩
  · exact (mLe_mNumeral_iff_le k M a b).mp (h ▸ mLe_refl k M (mNumeral M b))
  · exact (mLe_mNumeral_iff_le k M b a).mp (h ▸ mLe_refl k M (mNumeral M a))

/-- Power valuation `V_k` on standard numerals agrees with `Nat.powVal k` when `2 ≤ k`. -/
theorem mVp_mNumeral (hk : 2 ≤ k) (a : ℕ) :
    mVp M (mNumeral M a) = mNumeral M (Nat.powVal k a) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    rcases eq_or_ne a 0 with rfl | ha0_ne
    · rw [mNumeral_zero, mVp_zero k M, Nat.powVal_zero, mNumeral_zero]
    · have ha0 : 0 < a := Nat.pos_of_ne_zero ha0_ne
      by_cases hdvd : k ∣ a
      · obtain ⟨b, rfl⟩ := hdvd
        have hb0 : 0 < b := by
          rcases eq_or_ne b 0 with rfl | hb0_ne
          · exact absurd (Nat.mul_zero k) ha0_ne
          · exact Nat.pos_of_ne_zero hb0_ne
        have hb_lt : b < k * b := by
          calc
            b = 1 * b := (Nat.one_mul b).symm
            _ < k * b := Nat.mul_lt_mul_of_pos_right (by omega) hb0
        rw [← mMulNat_mNumeral k M k b, mVp_mul_k k M, ih b hb_lt, mMulNat_mNumeral k M,
          Nat.powVal_mul_left hk b]
      · have hvp_nat : Nat.powVal k a = 1 := Nat.powVal_eq_one_of_not_dvd hdvd
        rw [hvp_nat, mNumeral_one]
        by_cases hak : a < k
        · rw [mNumeral_eq_mul_one k M a]
          exact mVp_mul_digit k M (mPk_one k M) ha0 hak
        · have hnotmod : ¬ mModK k M (mNumeral M a) (mZero M) := by
            rintro ⟨z, hle, heq⟩
            rw [mAdd_zero k M] at hle
            obtain ⟨j, rfl⟩ := (mLe_mNumeral_iff_exists_fin k M z a).mp hle
            rcases heq with h1 | h2
            · rw [mZero_add k M, mMulNat_mNumeral k M, mNumeral_inj k M] at h1
              exact hdvd ⟨j.1, h1⟩
            · rw [← mNumeral_zero (M := M), mMulNat_mNumeral k M, mAdd_mNumeral k M,
                mNumeral_inj k M] at h2
              omega
          exact mVp_eq_one_of_not_mModK_zero k M hk hnotmod

end NumeralArithmetic

/-! ### 2. Term and $\Delta_0$-Formula Absoluteness -/

section Delta0Absoluteness

private lemma fin_snoc_mNumeral {M : Type*} [L_BA.Structure M] {m : ℕ}
    (vs : Fin m → ℕ) (x : ℕ) :
    Fin.snoc (fun i ↦ mNumeral M (vs i)) (mNumeral M x) =
      fun i ↦ mNumeral M ((Fin.snoc vs x : Fin (m + 1) → ℕ) i) := by
  funext i
  exact Fin.lastCases (by simp) (fun _ ↦ by simp) i

variable (k : ℕ) (M : Type*) [L_BA.Structure M] [M ⊨ T_k_base k]
include k

/-- Evaluating an `L_BA`-term on standard numerals in `M ⊨ T_k_base k` agrees with evaluating it
in `ℕ` under `natStructure k`. -/
theorem realize_term_mNumeral (hk : 2 ≤ k) {n : ℕ} (t : L_BA.Term (Empty ⊕ Fin n))
    (vs : Fin n → ℕ) :
    t.realize (Sum.elim Empty.elim fun i ↦ mNumeral M (vs i)) =
      mNumeral M (@Term.realize L_BA ℕ (natStructure k) _ (Sum.elim Empty.elim vs) t) := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · simp
  | @func l f ts ih =>
    rw [Term.realize_func, @Term.realize_func L_BA ℕ (natStructure k)]
    rcases f with bf | rf
    · cases bf with
      | zero =>
        change funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.zeroFunc) _ =
          mNumeral M (@funMap L_BA ℕ (natStructure k) 0
            (Sum.inl FirstOrder.Buchi.zeroFunc) _)
        rw [funMap_lba_zero, @funMap_lba_zero ℕ (natStructure k), mZero_nat, mNumeral_zero]
      | succ =>
        change funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.succFunc) _ =
          mNumeral M (@funMap L_BA ℕ (natStructure k) 1
            (Sum.inl FirstOrder.Buchi.succFunc) _)
        rw [funMap_lba_succ, @funMap_lba_succ ℕ (natStructure k), ih 0, mSucc_nat, mNumeral_succ]
      | add =>
        change funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.addFunc) _ =
          mNumeral M (@funMap L_BA ℕ (natStructure k) 2
            (Sum.inl FirstOrder.Buchi.addFunc) _)
        rw [funMap_lba_add, @funMap_lba_add ℕ (natStructure k), ih 0, ih 1, mAdd_nat,
          mAdd_mNumeral k M]
      | vp =>
        change funMap (L := L_BA) (Sum.inl FirstOrder.Buchi.vpFunc) _ =
          mNumeral M (@funMap L_BA ℕ (natStructure k) 1
            (Sum.inl FirstOrder.Buchi.vpFunc) _)
        rw [funMap_lba_vp, @funMap_lba_vp ℕ (natStructure k), ih 0, mVp_nat,
          mVp_mNumeral k M hk]
    · exact isEmptyElim rf

/-- Every $\Delta_0$-formula is absolute between `(ℕ, natStructure k)` and `M ⊨ T_k_base k`
when free bound variables are evaluated at standard numerals. -/
theorem realize_isDelta0_mNumeral (hk : 2 ≤ k) {n : ℕ} {φ : L_BA.BoundedFormula Empty n}
    (hφ : IsDelta0 φ) (vs : Fin n → ℕ) :
    φ.Realize Empty.elim (fun i ↦ mNumeral M (vs i)) ↔
      @BoundedFormula.Realize L_BA ℕ (natStructure k) Empty n φ Empty.elim vs := by
  rw [isDelta0_iff] at hφ
  induction hφ with
  | falsum => rfl
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      rw [realize_bdEqual, @BoundedFormula.realize_bdEqual L_BA ℕ (natStructure k)]
      rw [realize_term_mNumeral k M hk t₁ vs, realize_term_mNumeral k M hk t₂ vs]
      exact mNumeral_inj k M _ _
    | @rel l R ts =>
      rcases R with e | rr
      · exact e.elim
      · match l, rr with
        | 2, .le =>
          change RelMap (L := L_BA) (leSymb : L_BA.Relations 2)
              (fun i ↦ (ts i).realize (Sum.elim Empty.elim fun j ↦ mNumeral M (vs j))) ↔
            @RelMap L_BA ℕ (natStructure k) 2 (leSymb : L_BA.Relations 2)
              (fun i ↦ @Term.realize L_BA ℕ (natStructure k) _ (Sum.elim Empty.elim vs) (ts i))
          have hvecM : (fun i : Fin 2 ↦ (ts i).realize
              (Sum.elim Empty.elim fun j ↦ mNumeral M (vs j))) =
              ![(ts 0).realize (Sum.elim Empty.elim fun j ↦ mNumeral M (vs j)),
                (ts 1).realize (Sum.elim Empty.elim fun j ↦ mNumeral M (vs j))] :=
            funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
          have hvecN : (fun i : Fin 2 ↦
              @Term.realize L_BA ℕ (natStructure k) _ (Sum.elim Empty.elim vs) (ts i)) =
              ![@Term.realize L_BA ℕ (natStructure k) _ (Sum.elim Empty.elim vs) (ts 0),
                @Term.realize L_BA ℕ (natStructure k) _ (Sum.elim Empty.elim vs) (ts 1)] :=
            funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
          rw [hvecM, hvecN]
          change mLe M _ _ ↔ @mLe ℕ (natStructure k) _ _
          rw [realize_term_mNumeral k M hk (ts 0) vs, realize_term_mNumeral k M hk (ts 1) vs,
            mLe_mNumeral_iff_le k M, mLe_nat k]
  | imp _ _ ih₁ ih₂ =>
    simp only [realize_imp]
    exact imp_congr (ih₁ vs) (ih₂ vs)
  | @bdAllLe m t ψ _ ih =>
    rw [realize_bdAllLe_mLe, @realize_bdAllLe_mLe _ _ ℕ (natStructure k)]
    rw [realize_term_mNumeral k M hk t vs]
    simp only [mLe_nat k]
    let bound := @Term.realize L_BA ℕ (natStructure k) _ (Sum.elim Empty.elim vs) t
    constructor
    · intro h x hx
      have hM := h (mNumeral M x)
        ((mLe_mNumeral_iff_exists_fin k M (mNumeral M x) bound).mpr
          ⟨⟨x, Nat.lt_succ_of_le hx⟩, rfl⟩)
      rw [fin_snoc_mNumeral] at hM
      exact (ih (Fin.snoc vs x)).mp hM
    · intro h x hx
      obtain ⟨j, rfl⟩ := (mLe_mNumeral_iff_exists_fin k M x bound).mp hx
      rw [fin_snoc_mNumeral]
      exact (ih (Fin.snoc vs j.1)).mpr (h j.1 (Nat.le_of_lt_succ j.2))
  | @bdExLe m t ψ _ ih =>
    rw [realize_bdExLe_mLe, @realize_bdExLe_mLe _ _ ℕ (natStructure k)]
    rw [realize_term_mNumeral k M hk t vs]
    simp only [mLe_nat k]
    let bound := @Term.realize L_BA ℕ (natStructure k) _ (Sum.elim Empty.elim vs) t
    constructor
    · rintro ⟨x, hx, hM⟩
      obtain ⟨j, rfl⟩ := (mLe_mNumeral_iff_exists_fin k M x bound).mp hx
      rw [fin_snoc_mNumeral] at hM
      exact ⟨j.1, Nat.le_of_lt_succ j.2, (ih (Fin.snoc vs j.1)).mp hM⟩
    · rintro ⟨x, hx, hN⟩
      refine ⟨mNumeral M x,
        (mLe_mNumeral_iff_exists_fin k M (mNumeral M x) bound).mpr
          ⟨⟨x, Nat.lt_succ_of_le hx⟩, rfl⟩, ?_⟩
      rw [fin_snoc_mNumeral]
      exact (ih (Fin.snoc vs x)).mpr hN

/-- Sentence-level $\Delta_0$-absoluteness between `(ℕ, natStructure k)` and any model
`M ⊨ T_k_base k` when `2 ≤ k`. -/
theorem realize_sentence_isDelta0_iff (hk : 2 ≤ k) (φ : L_BA.Sentence) (hφ : IsDelta0 φ) :
    M ⊨ φ ↔ @Sentence.Realize L_BA ℕ (natStructure k) φ := by
  rw [Sentence.Realize, Formula.Realize]
  let _ : L_BA.Structure ℕ := natStructure k
  rw [Sentence.Realize, Formula.Realize]
  convert realize_isDelta0_mNumeral k M hk hφ default

end Delta0Absoluteness

/-! ### 3. Syntactic $\Delta_0$-Completeness and Concrete Witnesses -/

section Delta0Completeness

/-- Every true $\Delta_0$-sentence in `(ℕ, natStructure k)` is provable in `T_k_base k`
(`2 ≤ k`). -/
theorem prop_Delta_0_completeness_base {k : ℕ} (hk : 2 ≤ k) {φ : L_BA.Sentence}
    (hφ : IsDelta0 φ) (hnat : @Sentence.Realize L_BA ℕ (natStructure k) φ) :
    (T_k_base k).HilbertProves φ := by
  refine hilbertProves_of_forall_models fun M _ _ _ xs ↦ ?_
  have hv : (Empty.elim : Empty → M) = default := Subsingleton.elim _ _
  have hxs : xs = default := Subsingleton.elim _ _
  rw [hv, hxs]
  change M ⊨ φ
  exact (realize_sentence_isDelta0_iff k M hk φ hφ).mpr hnat

/-- Every true $\Delta_0$-sentence in `(ℕ, natStructure k)` is provable in `T_k k` (`2 ≤ k`). -/
theorem prop_Delta_0_completeness {k : ℕ} (hk : 2 ≤ k) {φ : L_BA.Sentence}
    (hφ : IsDelta0 φ) (hnat : @Sentence.Realize L_BA ℕ (natStructure k) φ) :
    (T_k k).HilbertProves φ :=
  (prop_Delta_0_completeness_base hk hφ hnat).mono (T_k_base_subset_T_k k)

/-- Every true $\Delta_0$-sentence in `(ℕ, natStructure k)` is provable in `T_k_ind k`
(`2 ≤ k`). -/
theorem prop_Delta_0_completeness_ind {k : ℕ} (hk : 2 ≤ k) {φ : L_BA.Sentence}
    (hφ : IsDelta0 φ) (hnat : @Sentence.Realize L_BA ℕ (natStructure k) φ) :
    (T_k_ind k).HilbertProves φ :=
  (prop_Delta_0_completeness_base hk hφ hnat).mono (T_k_base_subset_T_k_ind k)

/-- Provability in `T_k k` of a $\Delta_0$-sentence is equivalent to truth in `(ℕ, natStructure k)`
when `2 ≤ k`. -/
theorem prop_Delta_0_completeness_iff {k : ℕ} (hk : 2 ≤ k) {φ : L_BA.Sentence}
    (hφ : IsDelta0 φ) :
    (T_k k).HilbertProves φ ↔ @Sentence.Realize L_BA ℕ (natStructure k) φ := by
  refine ⟨fun h ↦ ?_, prop_Delta_0_completeness hk hφ⟩
  let _ : L_BA.Structure ℕ := natStructure k
  rw [Sentence.Realize, Formula.Realize]
  convert @Theory.HilbertProves.sound L_BA (T_k k) 0 φ h ℕ (natStructure k)
    inferInstance (nat_models_T_k hk) default

/-- Provability in `T_k_base k` of a $\Delta_0$-sentence is equivalent to truth in
`(ℕ, natStructure k)` when `2 ≤ k`. -/
theorem prop_Delta_0_completeness_base_iff {k : ℕ} (hk : 2 ≤ k) {φ : L_BA.Sentence}
    (hφ : IsDelta0 φ) :
    (T_k_base k).HilbertProves φ ↔ @Sentence.Realize L_BA ℕ (natStructure k) φ := by
  refine ⟨fun h ↦ ?_, prop_Delta_0_completeness_base hk hφ⟩
  let _ : L_BA.Structure ℕ := natStructure k
  rw [Sentence.Realize, Formula.Realize]
  convert @Theory.HilbertProves.sound L_BA (T_k_base k) 0 φ h ℕ (natStructure k)
    inferInstance (nat_models_T_k_base hk) default

/-- Provability in `T_k_ind k` of a $\Delta_0$-sentence is equivalent to truth in
`(ℕ, natStructure k)` when `2 ≤ k`. -/
theorem prop_Delta_0_completeness_ind_iff {k : ℕ} (hk : 2 ≤ k) {φ : L_BA.Sentence}
    (hφ : IsDelta0 φ) :
    (T_k_ind k).HilbertProves φ ↔ @Sentence.Realize L_BA ℕ (natStructure k) φ := by
  refine ⟨fun h ↦ ?_, prop_Delta_0_completeness_ind hk hφ⟩
  let _ : L_BA.Structure ℕ := natStructure k
  rw [Sentence.Realize, Formula.Realize]
  convert @Theory.HilbertProves.sound L_BA (T_k_ind k) 0 φ h ℕ (natStructure k)
    inferInstance (nat_models_T_k_ind hk) default

end Delta0Completeness

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

private lemma powVal_two_six : Nat.powVal 2 6 = 2 := by
  rw [show (6 : ℕ) = 2 * 3 by decide, Nat.powVal_mul_left (by decide),
    Nat.powVal_eq_one_of_not_dvd (by decide), Nat.mul_one]

/-- Positive $\Delta_0$ witness: `T_k_base 2 ⊢ V_2(\underline{6}) = \underline{2}`. -/
theorem delta0_witness_vp_two_six :
    (T_k_base 2).HilbertProves ((termVp (numeral 6) =' numeral 2) : L_BA.Sentence) := by
  let _ : L_BA.Structure ℕ := natStructure 2
  refine prop_Delta_0_completeness_base (by decide) (isDelta0_equal _ _) ?_
  rw [Sentence.Realize, Formula.Realize, realize_bdEqual, realize_termVp, realize_numeral,
    realize_numeral, mNumeral_nat, mNumeral_nat, mVp_nat]
  exact powVal_two_six

/-- Negative $\Delta_0$ refutation witness:
`T_k_base 2 ⊢ ¬(V_2(\underline{6}) = \underline{4})`. -/
theorem delta0_witness_not_vp_two_six_four :
    (T_k_base 2).HilbertProves (∼((termVp (numeral 6) =' numeral 4) : L_BA.Sentence)) := by
  let _ : L_BA.Structure ℕ := natStructure 2
  refine prop_Delta_0_completeness_base (by decide) (isDelta0_not (isDelta0_equal _ _)) ?_
  rw [Sentence.Realize, Formula.Realize, realize_not, realize_bdEqual, realize_termVp,
    realize_numeral, realize_numeral, mNumeral_nat, mNumeral_nat, mVp_nat, powVal_two_six]
  decide

/-- Negative non-provability witness:
`T_k_base 2 ⊬ V_2(\underline{6}) = \underline{4}`. -/
theorem not_hilbertProves_vp_two_six_four :
    ¬ (T_k_base 2).HilbertProves ((termVp (numeral 6) =' numeral 4) : L_BA.Sentence) := by
  let _ : L_BA.Structure ℕ := natStructure 2
  intro h
  have hnat := (prop_Delta_0_completeness_base_iff (by decide) (isDelta0_equal _ _)).mp h
  rw [Sentence.Realize, Formula.Realize, realize_bdEqual, realize_termVp, realize_numeral,
    realize_numeral, mNumeral_nat, mNumeral_nat, mVp_nat, powVal_two_six] at hnat
  omega

/-- Positive $\Delta_0$ witness for a non-prime base `k = 4`:
`T_k 4 ⊢ V_4(\underline{8}) = \underline{4}`. -/
theorem delta0_witness_vp_four_eight :
    (T_k 4).HilbertProves ((termVp (numeral 8) =' numeral 4) : L_BA.Sentence) := by
  let _ : L_BA.Structure ℕ := natStructure 4
  refine prop_Delta_0_completeness (by decide) (isDelta0_equal _ _) ?_
  rw [Sentence.Realize, Formula.Realize, realize_bdEqual, realize_termVp, realize_numeral,
    realize_numeral, mNumeral_nat, mNumeral_nat, mVp_nat]
  exact Nat.powVal_four_eight

/-- Positive bounded-quantifier $\Delta_0$ witness:
`T_k_base 2 ⊢ ∃ x ≤ \underline{3}, x + \underline{2} = \underline{5}`. -/
theorem delta0_witness_bdExLe :
    (T_k_base 2).HilbertProves
      (BoundedFormula.bdExLe (numeral 3)
        (termAdd &(Fin.last 0) (numeral 2) =' numeral 5) : L_BA.Sentence) := by
  let _ : L_BA.Structure ℕ := natStructure 2
  refine prop_Delta_0_completeness_base (by decide)
    (isDelta0_bdExLe _ (isDelta0_equal _ _)) ?_
  rw [Sentence.Realize, Formula.Realize, realize_bdExLe_mLe, realize_numeral, mNumeral_nat]
  refine ⟨3, (mLe_nat 2 3 3).mpr le_rfl, ?_⟩
  rw [realize_bdEqual, realize_termAdd, realize_numeral, realize_numeral, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, mNumeral_nat, mNumeral_nat, mAdd_nat]

end Witnesses

end Papers.arxiv_2605_28408
