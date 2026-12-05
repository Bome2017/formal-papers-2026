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
# Restriction Properties, Run-Extension Digit Helpers, and $g_m$-Bounds

This module establishes the five properties of the restriction predicate $x|_d = y$ inside
$\mathsf{T}_{k,\mathrm{ind}}$ and $\mathsf{T}_k$ from Kovalyov's paper (`arXiv:2605.28408`,
Section 3), together with run-extension digit helpers and bounding properties of $g_m(\vec{x})$.

## Main declarations

- Restriction properties (`M ⊨ T_k_ind k`): `mPk_le_or_mul_k_le`, `mPk_lt_mul_k_iff_le`,
  `mPk_lt_iff_mul_k_le`, `exists_mRestrictEq`, `mRestrictEq_unique`, `mRestrictEq_self_of_lt`,
  `exists_mDigitEq`, `mDigitEq_zero_of_lt`, `mRestrictEq_mDigitEq_iff`, plus syntactic theorems
  `lemma_for_restriction_ind` and `lemma_for_restriction`.
- Run-extension digit helpers and $g_m$-bounds (`M ⊨ T_k_ind k`): `mRestrictEq_one_zero`,
  `mRestrictEq_mul_k_iff`, `mDigitEq_one_one`, `mDigitEq_one_zero`, `mDigitEq_add_mul_k`,
  `mRestrictEq_add_mul`, `mDigitEq_add_mul_of_lt`, `mDigitEq_mRestrictEq_of_le`,
  `exists_mGGraph_le_mSumMulK`, `mPk_of_mGGraph`, `lt_of_mGGraph`, `mGGraph_unique`,
  `mGGraph_le_of_forall_lt`, and `mRestrictEq_of_mGGraph_le`.

## Source correspondence

- `paper__1_.tex`: Section 3 (properties of $x|_d = y$ and
  properties of the bounding function $g_n$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_28408

open FirstOrder FirstOrder.Language Structure BoundedFormula

/-! ### 1. Restriction Properties (`lemma_for_restriction`) -/

section RestrictionSemantic

private def pkIndOrderFormula (k : ℕ) : L_BA.BoundedFormula Empty 1 :=
  bdAllLt' (termMulNat k (Term.var (.inr (0 : Fin 1))))
    (pkFormula (Term.var (.inr (1 : Fin 2))) ⟹
      (Term.var (.inr (1 : Fin 2))).le (Term.var (.inr (0 : Fin 2))))

private lemma isDelta0_pkIndOrderFormula (k : ℕ) : IsDelta0 (pkIndOrderFormula k) :=
  isDelta0_bdAllLt' _ (isDelta0_imp (isDelta0_pkFormula _) (isDelta0_le _ _))

private lemma realize_pkIndOrderFormula (k : ℕ) {M : Type*} [L_BA.Structure M] (d : M) :
    (pkIndOrderFormula k).Realize Empty.elim (Fin.snoc ![] d) ↔
      ∀ d' : M, mLt M d' (mMulNat M k d) → mPk M d' → mLe M d' d := by
  rw [pkIndOrderFormula, realize_bdAllLt'_mLt]
  refine forall_congr' fun d' ↦ imp_congr ?_ (imp_congr ?_ ?_)
  · simp [realize_termMulNat]
  · simp [realize_pkFormula]
  · simp [realize_term_le_mLe]

private def restrictExistsIndFormula : L_BA.BoundedFormula Empty 2 :=
  BoundedFormula.bdExLe (Term.var (.inr (0 : Fin 2)))
    (restrictEq (Term.var (.inr (0 : Fin 3))) (Term.var (.inr (1 : Fin 3)))
      (Term.var (.inr (2 : Fin 3))))

private lemma isDelta0_restrictExistsIndFormula : IsDelta0 restrictExistsIndFormula :=
  isDelta0_bdExLe _ (isDelta0_restrictEq _ _ _)

private lemma realize_restrictExistsIndFormula {M : Type*} [L_BA.Structure M] (x d : M) :
    restrictExistsIndFormula.Realize Empty.elim (Fin.snoc ![x] d) ↔
      ∃ y : M, mLe M y x ∧ mRestrictEq M x d y := by
  rw [restrictExistsIndFormula, realize_bdExLe_mLe]
  refine exists_congr fun y ↦ and_congr ?_ ?_
  · simp
  · simp [realize_restrictEq]

variable (k : ℕ) (M : Type*) [L_BA.Structure M] [M ⊨ T_k_ind k]
include k

private lemma mPk_lt_mul_k_le (hk : 2 ≤ k) {d : M} (hd : mPk M d) :
    ∀ d' : M, mLt M d' (mMulNat M k d) → mPk M d' → mLe M d' d := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  have hind := mIndSchema k M (pkIndOrderFormula k) (isDelta0_pkIndOrderFormula k) ![]
  simp only [realize_pkIndOrderFormula] at hind
  refine hind ?_ ?_ d hd
  · intro d' hd'lt hd'pk
    by_contra hnot
    rw [not_mLe_iff_mLt k M] at hnot
    obtain ⟨d'', hd''pk, hd'eq⟩ := exists_mPk_mul_k_of_mOne_lt k M hk hnot hd'pk
    have h1_le_d'' : mLe M (mOne M) d'' := mOne_le_of_pos k M hd''pk.1
    have hk1_le_d' : mLe M (mMulNat M k (mOne M)) d' :=
      hd'eq ▸ mMulNat_le_mulNat_right k M k h1_le_d''
    exact mLt_irrefl M d' (mLt_of_mLt_of_mLe k M hd'lt hk1_le_d')
  · intro d0 hd0_pk ih d' hd'lt hd'pk
    by_contra hnot
    rw [not_mLe_iff_mLt k M] at hnot
    have h1_le_d0 : mLe M (mOne M) d0 := mOne_le_of_pos k M hd0_pk.1
    have h1_lt_kd0 : mLt M (mOne M) (mMulNat M k d0) :=
      mLt_of_mLe_of_mLt k M h1_le_d0 (mLt_mul_k k M hk hd0_pk.1)
    have h1_lt_d' : mLt M (mOne M) d' := mLt_trans k M h1_lt_kd0 hnot
    obtain ⟨d'', hd''pk, hd'eq⟩ := exists_mPk_mul_k_of_mOne_lt k M hk h1_lt_d' hd'pk
    have hd''_lt_kd0 : mLt M d'' (mMulNat M k d0) := by
      rw [← not_mLe_iff_mLt k M]
      intro hle
      have hmul_le := hd'eq ▸ mMulNat_le_mulNat_right k M k hle
      exact mLt_irrefl M d' (mLt_of_mLt_of_mLe k M hd'lt hmul_le)
    have hd''_le_d0 : mLe M d'' d0 := ih d'' hd''_lt_kd0 hd''pk
    exact mLt_irrefl M d' (mLt_of_mLe_of_mLt k M
      (hd'eq ▸ mMulNat_le_mulNat_right k M k hd''_le_d0) hnot)

/-- Part (i): powers of `k` are linearly ordered in steps of `k`: `d' ≤ d ∨ k * d ≤ d'`. -/
theorem mPk_le_or_mul_k_le (hk : 2 ≤ k) {d d' : M} (hd : mPk M d) (hd' : mPk M d') :
    mLe M d' d ∨ mLe M (mMulNat M k d) d' := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  rcases mLt_or_mGe k M d' (mMulNat M k d) with hlt | hge
  · exact Or.inl (mPk_lt_mul_k_le k M hk hd d' hlt hd')
  · exact Or.inr hge

/-- For `d, d' ∈ P_k`, `d' < k * d ↔ d' ≤ d`. -/
theorem mPk_lt_mul_k_iff_le (hk : 2 ≤ k) {d d' : M} (hd : mPk M d) (hd' : mPk M d') :
    mLt M d' (mMulNat M k d) ↔ mLe M d' d := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  refine ⟨fun hlt ↦ mPk_lt_mul_k_le k M hk hd d' hlt hd', fun hle ↦ ?_⟩
  exact mLt_of_mLe_of_mLt k M hle (mLt_mul_k k M hk hd.1)

/-- For `d, d' ∈ P_k`, `d < d' ↔ k * d ≤ d'`. -/
theorem mPk_lt_iff_mul_k_le (hk : 2 ≤ k) {d d' : M} (hd : mPk M d) (hd' : mPk M d') :
    mLt M d d' ↔ mLe M (mMulNat M k d) d' := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  refine ⟨fun hlt ↦ ?_, fun hle ↦ mLt_of_mLt_of_mLe k M (mLt_mul_k k M hk hd.1) hle⟩
  rcases mPk_le_or_mul_k_le k M hk hd hd' with hd'd | hkd
  · exact absurd (mLt_of_mLt_of_mLe k M hlt hd'd) (mLt_irrefl M d)
  · exact hkd

/-- Part (ii): for every `x` and `d ∈ P_k`, there exists `y ≤ x` with `x|_d = y`. -/
theorem exists_mRestrictEq (hk : 2 ≤ k) {x d : M} (hd : mPk M d) :
    ∃ y : M, mLe M y x ∧ mRestrictEq M x d y := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  have hind := mIndSchema k M restrictExistsIndFormula isDelta0_restrictExistsIndFormula ![x]
  simp only [realize_restrictExistsIndFormula] at hind
  refine hind ?_ ?_ d hd
  · refine ⟨mZero M, mZero_le k M x, mPk_one k M, mZero_lt_mOne k M, x, mLe_refl k M x,
      (mZero_add k M x).symm, ?_⟩
    by_cases hx0 : x = mZero M
    · exact Or.inl hx0
    · have hx_pos : mLt M (mZero M) x := (mZero_lt_iff_ne_zero k M x).mpr hx0
      exact Or.inr (mOne_le_of_pos k M (mVp_mPk_of_pos k M hx_pos).1)
  · intro d0 hd0_pk ih
    obtain ⟨y, hyx, _, hyd0, z, hzx, hxyz, hz_cond⟩ := ih
    have hkd0_pk : mPk M (mMulNat M k d0) := mPk_mul_k k M hk hd0_pk
    have hk_pos : mLt M d0 (mMulNat M k d0) := mLt_mul_k k M hk hd0_pk.1
    by_cases hz0 : z = mZero M
    · rw [hz0, mAdd_zero k M] at hxyz
      exact ⟨y, hyx, hkd0_pk, mLt_trans k M hyd0 hk_pos, mZero M, mZero_le k M x,
        by rw [hxyz, mAdd_zero k M], Or.inl rfl⟩
    · have hz_pos : mLt M (mZero M) z := (mZero_lt_iff_ne_zero k M z).mpr hz0
      have hd0_le_vpz : mLe M d0 (mVp M z) := by
        rcases hz_cond with rfl | hle
        · exact absurd rfl hz0
        · exact hle
      rcases mLt_or_eq_of_mLe k M hd0_le_vpz with hd0_lt_vpz | hd0_eq_vpz
      · have hkd0_le_vpz : mLe M (mMulNat M k d0) (mVp M z) :=
          (mPk_lt_iff_mul_k_le k M hk hd0_pk (mVp_mPk_of_pos k M hz_pos)).mp hd0_lt_vpz
        exact ⟨y, hyx, hkd0_pk, mLt_trans k M hyd0 hk_pos, z, hzx, hxyz, Or.inr hkd0_le_vpz⟩
      · obtain ⟨z', hz'z, a, hz_eq, hz'_cond⟩ := mAxiom_v3 k M hz_pos
        rw [← hd0_eq_vpz] at hz_eq hz'_cond
        let y' := mAdd M y (mMulNat M (a.1 + 1) d0)
        have hx_eq : x = mAdd M y' z' := by
          calc x = mAdd M y (mAdd M z' (mMulNat M (a.1 + 1) d0)) := by rw [hxyz, hz_eq]
            _ = mAdd M y (mAdd M (mMulNat M (a.1 + 1) d0) z') := by
              congr 1; exact mAdd_comm k M _ _
            _ = mAdd M y' z' := (mAdd_assoc k M y _ z').symm
        have hy'x : mLe M y' x := hx_eq ▸ mLe_add_right k M y' z'
        have hy'_lt : mLt M y' (mMulNat M k d0) := by
          have h1 : mLt M y' (mAdd M d0 (mMulNat M (a.1 + 1) d0)) :=
            mAdd_lt_add_right k M hyd0 _
          have h2 : mAdd M d0 (mMulNat M (a.1 + 1) d0) = mMulNat M (a.1 + 2) d0 := by
            calc mAdd M d0 (mMulNat M (a.1 + 1) d0)
                = mAdd M (mMulNat M (a.1 + 1) d0) (mMulNat M 1 d0) := by
                  rw [mAdd_comm k M, mMulNat_one k M]
              _ = mMulNat M (a.1 + 2) d0 := (mMulNat_add k M (a.1 + 1) 1 d0).symm
          have h3 : mLe M (mMulNat M (a.1 + 2) d0) (mMulNat M k d0) :=
            mMulNat_le_mulNat k M (by omega : a.1 + 2 ≤ k) d0
          exact mLt_of_mLt_of_mLe k M (h2 ▸ h1) h3
        refine ⟨y', hy'x, hkd0_pk, hy'_lt, z', mLe_trans k M hz'z hzx, hx_eq, ?_⟩
        rcases hz'_cond with hz'lt | hz'0
        · have hz'ne : z' ≠ mZero M := by
            intro h0
            have h0' : mLt M d0 (mZero M) := by rwa [h0, mVp_zero k M] at hz'lt
            exact mLt_irrefl M (mZero M) (mLt_trans k M hd0_pk.1 h0')
          have hz'pos : mLt M (mZero M) z' := (mZero_lt_iff_ne_zero k M z').mpr hz'ne
          exact Or.inr
            ((mPk_lt_iff_mul_k_le k M hk hd0_pk (mVp_mPk_of_pos k M hz'pos)).mp hz'lt)
        · exact Or.inl hz'0

private lemma mRestrictEq_le_antisymm {x d y y' : M}
    (h₁ : mRestrictEq M x d y) (h₂ : mRestrictEq M x d y') (hyy' : mLe M y y') : y = y' := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  rcases h₁ with ⟨hd, _, z, _, hx1, hz⟩
  rcases h₂ with ⟨_, hy', z', _, hx2, hz'⟩
  by_contra hne
  obtain ⟨w, _, hw⟩ := (mLe_iff_exists_add k M y y').mp hyy'
  have hw_ne : w ≠ mZero M := fun h0 ↦ hne (by rw [← hw, h0, mZero_add k M])
  have hw_pos : mLt M (mZero M) w := (mZero_lt_iff_ne_zero k M w).mpr hw_ne
  have hw_lt : mLt M w d := mLt_of_mLe_of_mLt k M (hw ▸ mLe_add_right k M w y) hy'
  have hw_vp : mLt M (mVp M w) d := mLt_of_mLe_of_mLt k M (mVp_le k M w) hw_lt
  have heq : mAdd M y z = mAdd M y (mAdd M w z') := by
    calc mAdd M y z = x := hx1.symm
      _ = mAdd M (mAdd M w y) z' := by rw [hw, hx2]
      _ = mAdd M y (mAdd M w z') := by rw [mAdd_comm k M w y, mAdd_assoc k M]
  have hz_eq : z = mAdd M w z' := mAdd_left_cancel k M heq
  have hz_ne : z ≠ mZero M :=
    (mZero_lt_iff_ne_zero k M z).mp (hz_eq ▸ mLt_of_mLt_of_mLe k M hw_pos (mLe_add_right k M w z'))
  rcases hz with rfl | hdz
  · exact hz_ne rfl
  · rcases hz' with rfl | hdz'
    · rw [mAdd_zero k M] at hz_eq
      exact mLt_irrefl M d (mLt_of_mLe_of_mLt k M hdz (hz_eq ▸ hw_vp))
    · have hz'_ne : z' ≠ mZero M := by
        intro h0
        have h0' : mLe M d (mZero M) := by rwa [h0, mVp_zero k M] at hdz'
        exact mLt_irrefl M (mZero M) (mLt_of_mLt_of_mLe k M hd.1 h0')
      have hz'_pos : mLt M (mZero M) z' := (mZero_lt_iff_ne_zero k M z').mpr hz'_ne
      have hvp_wz' : mVp M (mAdd M w z') = mVp M w :=
        mVp_add_of_lt k M hw_pos hz'_pos (mLt_of_mLt_of_mLe k M hw_vp hdz')
      exact mLt_irrefl M d (mLt_of_mLe_of_mLt k M hdz (hz_eq ▸ hvp_wz'.symm ▸ hw_vp))

/-- Part (iii): uniqueness of `x|_d = y` in models of `T_k_ind k`. -/
theorem mRestrictEq_unique {x d y y' : M}
    (h₁ : mRestrictEq M x d y) (h₂ : mRestrictEq M x d y') : y = y' := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  rcases mLe_total k M y y' with hyy' | hy'y
  · exact mRestrictEq_le_antisymm k M h₁ h₂ hyy'
  · exact (mRestrictEq_le_antisymm k M h₂ h₁ hy'y).symm

/-- Part (iv): `P_k(d) → x < d → x|_d = x`. -/
theorem mRestrictEq_self_of_lt {x d : M} (hd : mPk M d) (hlt : mLt M x d) :
    mRestrictEq M x d x := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  exact ⟨hd, hlt, mZero M, mZero_le k M x, (mAdd_zero k M x).symm, Or.inl rfl⟩

/-- Every `x` and `d ∈ P_k` has a base-`k` digit `a : Fin k` at `d`. -/
theorem exists_mDigitEq (hk : 2 ≤ k) {x d : M} (hd : mPk M d) :
    ∃ a : Fin k, mDigitEq M x d a.1 := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  obtain ⟨y, _, _, hyd, z, hzx, hxyz, hz_cond⟩ := exists_mRestrictEq k M hk hd (x := x)
  by_cases hz0 : z = mZero M
  · refine ⟨⟨0, by omega⟩, hd, y, hyd, mZero M, mZero_le k M x, ?_, Or.inl rfl⟩
    rw [hz0, mAdd_zero k M] at hxyz
    rw [mMulNat_zero, mAdd_zero k M y, mAdd_zero k M y, hxyz]
  · have hz_pos : mLt M (mZero M) z := (mZero_lt_iff_ne_zero k M z).mpr hz0
    have hd_le_vpz : mLe M d (mVp M z) := by
      rcases hz_cond with rfl | hle
      · exact absurd rfl hz0
      · exact hle
    rcases mLt_or_eq_of_mLe k M hd_le_vpz with hd_lt_vpz | hd_eq_vpz
    · refine ⟨⟨0, by omega⟩, hd, y, hyd, z, hzx, ?_, Or.inr hd_lt_vpz⟩
      rw [mMulNat_zero, mAdd_zero k M, hxyz]
    · obtain ⟨z', hz'z, a, hz_eq, hz'_cond⟩ := mAxiom_v3 k M hz_pos
      rw [← hd_eq_vpz] at hz_eq hz'_cond
      refine ⟨⟨a.1 + 1, by omega⟩, hd, y, hyd, z', mLe_trans k M hz'z hzx, ?_, hz'_cond.symm⟩
      calc x = mAdd M y (mAdd M z' (mMulNat M (a.1 + 1) d)) := by rw [hxyz, hz_eq]
        _ = mAdd M y (mAdd M (mMulNat M (a.1 + 1) d) z') := by congr 1; exact mAdd_comm k M _ _
        _ = mAdd M (mAdd M y (mMulNat M (a.1 + 1) d)) z' := (mAdd_assoc k M _ _ _).symm

/-- When `x < d` and `P_k(d)`, the digit of `x` at `d` is `0`. -/
theorem mDigitEq_zero_of_lt {x d : M} (hlt : mLt M x d) (hd : mPk M d) :
    mDigitEq M x d 0 := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  refine ⟨hd, x, hlt, mZero M, mZero_le k M x, ?_, Or.inl rfl⟩
  rw [mMulNat_zero, mAdd_zero k M, mAdd_zero k M]

private lemma mDigitEq_of_mRestrictEq_mDigitEq (hk : 2 ≤ k) {x d y d' : M} {b : ℕ}
    (hd'd : mLt M d' d) (hres : mRestrictEq M x d y) (hy_dig : mDigitEq M y d' b) :
    mDigitEq M x d' b := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  rcases hres with ⟨_, _, z, _, hx_eq, hz_cond⟩
  rcases hy_dig with ⟨hd', t, htd', u, _, hy_eq, hu_cond⟩
  have hle_sum : mLe M (mAdd M u z) x := by
    have huy : mLe M u y := hy_eq ▸ mLe_add_left k M _ u
    rw [hx_eq]
    exact mAdd_le_add_right k M huy z
  have hx_decomp : x = mAdd M (mAdd M t (mMulNat M b d')) (mAdd M u z) := by
    rw [hx_eq, hy_eq, mAdd_assoc k M]
  refine ⟨hd', t, htd', mAdd M u z, hle_sum, hx_decomp, ?_⟩
  rcases hu_cond with rfl | hu_lt
  · rw [mZero_add k M]
    rcases hz_cond with rfl | hz_le
    · exact Or.inl rfl
    · exact Or.inr (mLt_of_mLt_of_mLe k M hd'd hz_le)
  · rcases hz_cond with rfl | hz_le
    · rw [mAdd_zero k M]; exact Or.inr hu_lt
    · have hu_ne : u ≠ mZero M := by
        intro h0
        have h0' : mLt M d' (mZero M) := by rwa [h0, mVp_zero k M] at hu_lt
        exact mLt_irrefl M (mZero M) (mLt_trans k M hd'.1 h0')
      have hz_ne : z ≠ mZero M := by
        intro h0
        have h0' : mLe M d (mZero M) := by rwa [h0, mVp_zero k M] at hz_le
        have hlt' : mLt M d' (mZero M) := mLt_of_mLt_of_mLe k M hd'd h0'
        exact mLt_irrefl M (mZero M) (mLt_trans k M hd'.1 hlt')
      have hu_pos : mLt M (mZero M) u := (mZero_lt_iff_ne_zero k M u).mpr hu_ne
      have hz_pos : mLt M (mZero M) z := (mZero_lt_iff_ne_zero k M z).mpr hz_ne
      rcases mLe_total k M (mVp M u) (mVp M z) with huv | hvu
      · exact Or.inr (mLt_of_mLt_of_mLe k M hu_lt (mVp_le_mVp_add k M hk hu_pos hz_pos huv))
      · have hle_z := mVp_le_mVp_add k M hk hz_pos hu_pos hvu
        rw [mAdd_comm k M z u] at hle_z
        exact Or.inr (mLt_of_mLt_of_mLe k M (mLt_of_mLt_of_mLe k M hd'd hz_le) hle_z)

/-- Part (v): restricting `x` to `d` preserves all digits at powers `d' < d`. -/
theorem mRestrictEq_mDigitEq_iff (hk : 2 ≤ k) {x d y d' : M}
    (hd' : mPk M d') (hd'd : mLt M d' d) (hres : mRestrictEq M x d y) (a : Fin k) :
    mDigitEq M x d' a.1 ↔ mDigitEq M y d' a.1 := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  refine ⟨fun hx_dig ↦ ?_, mDigitEq_of_mRestrictEq_mDigitEq k M hk hd'd hres⟩
  obtain ⟨b, hy_dig⟩ := exists_mDigitEq k M hk hd' (x := y)
  have hx_dig_b := mDigitEq_of_mRestrictEq_mDigitEq k M hk hd'd hres hy_dig
  have hab : a = b := by
    by_contra hne
    exact mDigitEq_unique_of_fin k M hne hx_dig hx_dig_b
  exact hab ▸ hy_dig

end RestrictionSemantic

section RestrictionSyntactic

/-- Syntactic sentence for `∀^{P_k} d ∀^{P_k} d' (d' ≤ d ∨ k d ≤ d')`. -/
def restrictPart1Sentence (k : ℕ) : L_BA.Sentence :=
  ∀' (pkFormula (Term.var (.inr (0 : Fin 1))) ⟹
    ∀' (pkFormula (Term.var (.inr (1 : Fin 2))) ⟹
      ((Term.var (.inr (1 : Fin 2))).le (Term.var (.inr (0 : Fin 2))) ⊔
        (termMulNat k (Term.var (.inr (0 : Fin 2)))).le (Term.var (.inr (1 : Fin 2))))))

theorem restrictPart1Sentence_def (k : ℕ) :
    restrictPart1Sentence k =
      ∀' (pkFormula (Term.var (.inr (0 : Fin 1))) ⟹
        ∀' (pkFormula (Term.var (.inr (1 : Fin 2))) ⟹
          ((Term.var (.inr (1 : Fin 2))).le (Term.var (.inr (0 : Fin 2))) ⊔
            (termMulNat k (Term.var (.inr (0 : Fin 2)))).le
              (Term.var (.inr (1 : Fin 2)))))) := rfl

/-- Syntactic sentence for `∀ x ∀^{P_k} d ∃ y ≤ x (x|_d = y)`. -/
noncomputable def restrictPart2Sentence : L_BA.Sentence :=
  ∀' ∀' (pkFormula (Term.var (.inr (1 : Fin 2))) ⟹
    BoundedFormula.bdExLe (Term.var (.inr (0 : Fin 2)))
      (restrictEq (Term.var (.inr (0 : Fin 3))) (Term.var (.inr (1 : Fin 3)))
        (Term.var (.inr (2 : Fin 3)))))

theorem restrictPart2Sentence_def :
    restrictPart2Sentence =
      ∀' ∀' (pkFormula (Term.var (.inr (1 : Fin 2))) ⟹
        BoundedFormula.bdExLe (Term.var (.inr (0 : Fin 2)))
          (restrictEq (Term.var (.inr (0 : Fin 3))) (Term.var (.inr (1 : Fin 3)))
            (Term.var (.inr (2 : Fin 3))))) := rfl

/-- Syntactic sentence for `∀ x ∀ y ∀ y' ∀^{P_k} d (x|_d = y ∧ x|_d = y' → y = y')`. -/
def restrictPart3Sentence : L_BA.Sentence :=
  ∀' ∀' ∀' ∀' (pkFormula (Term.var (.inr (3 : Fin 4))) ⟹
    ((restrictEq (Term.var (.inr (0 : Fin 4))) (Term.var (.inr (3 : Fin 4)))
          (Term.var (.inr (1 : Fin 4))) ⊓
        restrictEq (Term.var (.inr (0 : Fin 4))) (Term.var (.inr (3 : Fin 4)))
          (Term.var (.inr (2 : Fin 4)))) ⟹
      (Term.var (.inr (1 : Fin 4)) =' Term.var (.inr (2 : Fin 4)))))

theorem restrictPart3Sentence_def :
    restrictPart3Sentence =
      ∀' ∀' ∀' ∀' (pkFormula (Term.var (.inr (3 : Fin 4))) ⟹
        ((restrictEq (Term.var (.inr (0 : Fin 4))) (Term.var (.inr (3 : Fin 4)))
              (Term.var (.inr (1 : Fin 4))) ⊓
            restrictEq (Term.var (.inr (0 : Fin 4))) (Term.var (.inr (3 : Fin 4)))
              (Term.var (.inr (2 : Fin 4)))) ⟹
          (Term.var (.inr (1 : Fin 4)) =' Term.var (.inr (2 : Fin 4))))) := rfl

/-- Syntactic sentence for `∀ x ∀^{P_k} d (x < d → x|_d = x)`. -/
def restrictPart4Sentence : L_BA.Sentence :=
  ∀' ∀' (pkFormula (Term.var (.inr (1 : Fin 2))) ⟹
    ((Term.var (.inr (0 : Fin 2))).lt (Term.var (.inr (1 : Fin 2))) ⟹
      restrictEq (Term.var (.inr (0 : Fin 2))) (Term.var (.inr (1 : Fin 2)))
        (Term.var (.inr (0 : Fin 2)))))

theorem restrictPart4Sentence_def :
    restrictPart4Sentence =
      ∀' ∀' (pkFormula (Term.var (.inr (1 : Fin 2))) ⟹
        ((Term.var (.inr (0 : Fin 2))).lt (Term.var (.inr (1 : Fin 2))) ⟹
          restrictEq (Term.var (.inr (0 : Fin 2))) (Term.var (.inr (1 : Fin 2)))
            (Term.var (.inr (0 : Fin 2))))) := rfl

/-- Syntactic sentence for
`∀ x ∀^{P_k} d ∀^{P_k} d' < d ∃ y ≤ x (x|_d = y ∧ ⋁ a ((x)_{d'} = a ∧ (y)_{d'} = a))`. -/
noncomputable def restrictPart5Sentence (k : ℕ) : L_BA.Sentence :=
  ∀' ∀' (pkFormula (Term.var (.inr (1 : Fin 2))) ⟹
    bdAllLt' (Term.var (.inr (1 : Fin 2))) (pkFormula (Term.var (.inr (2 : Fin 3))) ⟹
      BoundedFormula.bdExLe (Term.var (.inr (0 : Fin 3)))
        (restrictEq (Term.var (.inr (0 : Fin 4))) (Term.var (.inr (1 : Fin 4)))
            (Term.var (.inr (3 : Fin 4))) ⊓
          BoundedFormula.iSup fun a : Fin k ↦
            digitEq (Term.var (.inr (0 : Fin 4))) (Term.var (.inr (2 : Fin 4))) a.1 ⊓
              digitEq (Term.var (.inr (3 : Fin 4))) (Term.var (.inr (2 : Fin 4))) a.1)))

theorem restrictPart5Sentence_def (k : ℕ) :
    restrictPart5Sentence k =
      ∀' ∀' (pkFormula (Term.var (.inr (1 : Fin 2))) ⟹
        bdAllLt' (Term.var (.inr (1 : Fin 2))) (pkFormula (Term.var (.inr (2 : Fin 3))) ⟹
          BoundedFormula.bdExLe (Term.var (.inr (0 : Fin 3)))
            (restrictEq (Term.var (.inr (0 : Fin 4))) (Term.var (.inr (1 : Fin 4)))
                (Term.var (.inr (3 : Fin 4))) ⊓
              BoundedFormula.iSup fun a : Fin k ↦
                digitEq (Term.var (.inr (0 : Fin 4))) (Term.var (.inr (2 : Fin 4))) a.1 ⊓
                  digitEq (Term.var (.inr (3 : Fin 4))) (Term.var (.inr (2 : Fin 4))) a.1))) :=
  rfl

/-- Conjunction of all five restriction sentences. -/
noncomputable def restrictionSentence (k : ℕ) : L_BA.Sentence :=
  restrictPart1Sentence k ⊓ restrictPart2Sentence ⊓ restrictPart3Sentence ⊓
    restrictPart4Sentence ⊓ restrictPart5Sentence k

theorem restrictionSentence_def (k : ℕ) :
    restrictionSentence k =
      (restrictPart1Sentence k ⊓ restrictPart2Sentence ⊓ restrictPart3Sentence ⊓
        restrictPart4Sentence ⊓ restrictPart5Sentence k) := rfl

private lemma snoc1_0 {α : Type*} (xs : Fin 0 → α) (a : α) :
    (Fin.snoc xs a : Fin 1 → α) 0 = a := by simp [Fin.snoc]

private lemma snoc2_0 {α : Type*} (xs : Fin 0 → α) (a b : α) :
    (Fin.snoc (Fin.snoc xs a : Fin 1 → α) b : Fin 2 → α) 0 = a := by simp [Fin.snoc]

private lemma snoc2_1 {α : Type*} (xs : Fin 0 → α) (a b : α) :
    (Fin.snoc (Fin.snoc xs a : Fin 1 → α) b : Fin 2 → α) 1 = b := by simp [Fin.snoc]

private lemma snoc3_0 {α : Type*} (xs : Fin 0 → α) (a b c : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc xs a : Fin 1 → α) b : Fin 2 → α) c : Fin 3 → α) 0 = a := by
  simp [Fin.snoc]

private lemma snoc3_1 {α : Type*} (xs : Fin 0 → α) (a b c : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc xs a : Fin 1 → α) b : Fin 2 → α) c : Fin 3 → α) 1 = b := by
  simp [Fin.snoc]

private lemma snoc3_2 {α : Type*} (xs : Fin 0 → α) (a b c : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc xs a : Fin 1 → α) b : Fin 2 → α) c : Fin 3 → α) 2 = c := by
  simp [Fin.snoc]

private lemma snoc4_0 {α : Type*} (xs : Fin 0 → α) (a b c d : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs a : Fin 1 → α) b : Fin 2 → α) c : Fin 3 → α)
      d : Fin 4 → α) 0 = a := by
  simp [Fin.snoc]

private lemma snoc4_1 {α : Type*} (xs : Fin 0 → α) (a b c d : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs a : Fin 1 → α) b : Fin 2 → α) c : Fin 3 → α)
      d : Fin 4 → α) 1 = b := by
  simp [Fin.snoc]

private lemma snoc4_2 {α : Type*} (xs : Fin 0 → α) (a b c d : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs a : Fin 1 → α) b : Fin 2 → α) c : Fin 3 → α)
      d : Fin 4 → α) 2 = c := by
  simp [Fin.snoc]

private lemma snoc4_3 {α : Type*} (xs : Fin 0 → α) (a b c d : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs a : Fin 1 → α) b : Fin 2 → α) c : Fin 3 → α)
      d : Fin 4 → α) 3 = d := by
  simp [Fin.snoc]

/-- Provability in `T_k_ind k` of restriction property (i). -/
theorem hilbertProves_restrictPart1_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves (restrictPart1Sentence k) := by
  refine hilbertProves_of_forall_models fun M _ _ _ xs ↦ ?_
  rw [restrictPart1Sentence_def]
  simp only [realize_all, realize_imp, realize_pkFormula, realize_sup, realize_term_le_mLe,
    realize_termMulNat, Term.realize_var, Sum.elim_inr, snoc1_0, snoc2_0, snoc2_1]
  exact fun d hd d' hd' ↦ mPk_le_or_mul_k_le k M hk hd hd'

/-- Provability in `T_k_ind k` of restriction property (ii). -/
theorem hilbertProves_restrictPart2_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves restrictPart2Sentence := by
  refine hilbertProves_of_forall_models fun M _ _ _ xs ↦ ?_
  rw [restrictPart2Sentence_def]
  simp only [realize_all, realize_imp, realize_pkFormula, realize_bdExLe_mLe,
    realize_restrictEq, Term.realize_var, Sum.elim_inr, snoc2_0, snoc2_1, snoc3_0, snoc3_1,
    snoc3_2]
  exact fun _ _ hd ↦ exists_mRestrictEq k M hk hd

/-- Provability in `T_k_ind k` of restriction property (iii). -/
theorem hilbertProves_restrictPart3_ind (k : ℕ) :
    (T_k_ind k).HilbertProves restrictPart3Sentence := by
  refine hilbertProves_of_forall_models fun M _ _ _ xs ↦ ?_
  rw [restrictPart3Sentence_def]
  simp only [realize_all, realize_imp, realize_inf, realize_pkFormula, realize_restrictEq,
    realize_bdEqual, Term.realize_var, Sum.elim_inr, snoc4_0, snoc4_1, snoc4_2, snoc4_3]
  rintro _ _ _ _ _ ⟨h1, h2⟩
  exact mRestrictEq_unique k M h1 h2

/-- Provability in `T_k_ind k` of restriction property (iv). -/
theorem hilbertProves_restrictPart4_ind (k : ℕ) :
    (T_k_ind k).HilbertProves restrictPart4Sentence := by
  refine hilbertProves_of_forall_models fun M _ _ _ xs ↦ ?_
  rw [restrictPart4Sentence_def]
  simp only [realize_all, realize_imp, realize_pkFormula, realize_term_lt_mLt, realize_restrictEq,
    Term.realize_var, Sum.elim_inr, snoc2_0, snoc2_1]
  exact fun _ _ hd hlt ↦ mRestrictEq_self_of_lt k M hd hlt

/-- Provability in `T_k_ind k` of restriction property (v). -/
theorem hilbertProves_restrictPart5_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves (restrictPart5Sentence k) := by
  refine hilbertProves_of_forall_models fun M _ _ _ xs ↦ ?_
  rw [restrictPart5Sentence_def]
  simp only [realize_all, realize_imp, realize_pkFormula, realize_bdAllLt'_mLt,
    realize_bdExLe_mLe, realize_inf, realize_restrictEq, realize_iSup, realize_digitEq,
    Term.realize_var, Sum.elim_inr, snoc2_1, snoc3_0, snoc3_2, snoc4_0, snoc4_1, snoc4_2, snoc4_3]
  intro x d hd d' hd'd hd'pk
  obtain ⟨y, hyx, hres⟩ := exists_mRestrictEq k M hk hd
  obtain ⟨a, hxa⟩ := exists_mDigitEq k M hk hd'pk (x := x)
  have hya := (mRestrictEq_mDigitEq_iff k M hk hd'pk hd'd hres a).mp hxa
  exact ⟨y, hyx, hres, a, hxa, hya⟩

/-- Full 5-part restriction lemma proved syntactically in `T_k_ind k`. -/
theorem lemma_for_restriction_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves (restrictionSentence k) := by
  rw [restrictionSentence_def]
  exact .and_intro (.and_intro (.and_intro (.and_intro
    (hilbertProves_restrictPart1_ind hk)
    (hilbertProves_restrictPart2_ind hk))
    (hilbertProves_restrictPart3_ind k))
    (hilbertProves_restrictPart4_ind k))
    (hilbertProves_restrictPart5_ind hk)

/-- Full 5-part restriction lemma lifted syntactically to `T_k k`. -/
theorem lemma_for_restriction {k : ℕ} (hk : 2 ≤ k) :
    (T_k k).HilbertProves (restrictionSentence k) :=
  hilbertProves_T_k_of_T_k_ind hk (lemma_for_restriction_ind hk)

end RestrictionSyntactic

/-! ### 2. Run-Extension Digit Helpers and `gGraph` Properties -/

section RunExtensionAndGGraph

variable (k : ℕ) (M : Type*) [L_BA.Structure M] [M ⊨ T_k_ind k]
include k

/-- Restriction of any `x` to `1` is `0`: `x|_1 = 0`. -/
theorem mRestrictEq_one_zero (x : M) : mRestrictEq M x (mOne M) (mZero M) := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  refine ⟨mPk_one k M, mZero_lt_mOne k M, x, mLe_refl k M x, (mZero_add k M x).symm, ?_⟩
  by_cases hx0 : x = mZero M
  · exact Or.inl hx0
  · exact Or.inr (mOne_le_of_pos k M
      (mVp_mPk_of_pos k M ((mZero_lt_iff_ne_zero k M x).mpr hx0)).1)

private lemma mLe_mVp_mulNat_of_pos (hk : 2 ≤ k) {d : M} (hd : mPk M d) :
    ∀ a : ℕ, 0 < a → mLe M d (mVp M (mMulNat M a d)) := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha
    let r := a % k
    let q := a / k
    have hdiv : k * q + r = a := Nat.div_add_mod a k
    have hrk : r < k := Nat.mod_lt a (by omega)
    by_cases hr0 : r = 0
    · have hq0 : 0 < q := by
        rcases eq_or_ne q 0 with hq | hq
        · simp [hq, hr0] at hdiv; omega
        · exact Nat.pos_of_ne_zero hq
      have hqa : q < a := by
        have h1 : q < 2 * q := by omega
        have h2 : 2 * q ≤ k * q := Nat.mul_le_mul_right q hk
        omega
      have hih := ih q hqa hq0
      have ha_eq : a = k * q := by omega
      rw [ha_eq, ← mMulNat_assoc k M k q d, mVp_mul_k k M]
      have hkd := mMulNat_le_mulNat_right k M k hih
      exact mLe_trans k M (mLt_mul_k k M hk hd.1).1 hkd
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      have hr_vp : mVp M (mMulNat M r d) = d := mVp_mul_digit k M hd hrpos hrk
      by_cases hq0 : q = 0
      · have har : a = r := by rw [hq0, mul_zero, zero_add] at hdiv; omega
        rw [har, hr_vp]
        exact mLe_refl k M d
      · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
        have hqa : q < a := by
          have h1 : q < 2 * q := by omega
          have h2 : 2 * q ≤ k * q := Nat.mul_le_mul_right q hk
          omega
        have hih := ih q hqa hqpos
        have ha_eq : mMulNat M a d = mAdd M (mMulNat M r d) (mMulNat M k (mMulNat M q d)) := by
          rw [← hdiv, Nat.add_comm, mMulNat_add k M, mMulNat_assoc k M]
        have hr_pos : mLt M (mZero M) (mMulNat M r d) := mMulNat_pos k M hrpos hd.1
        have hkq_pos : mLt M (mZero M) (mMulNat M k (mMulNat M q d)) :=
          mMulNat_pos k M (by omega) (mMulNat_pos k M hqpos hd.1)
        have hlt_vp : mLt M (mVp M (mMulNat M r d)) (mVp M (mMulNat M k (mMulNat M q d))) := by
          rw [hr_vp, mVp_mul_k k M]
          exact mLt_of_mLt_of_mLe k M (mLt_mul_k k M hk hd.1)
            (mMulNat_le_mulNat_right k M k hih)
        rw [ha_eq, mVp_add_of_lt k M hr_pos hkq_pos hlt_vp, hr_vp]
        exact mLe_refl k M d

private lemma mRestrictEq_mul_k_of_parts (hk : 2 ≤ k) {x d y : M} {a : Fin k}
    (hd : mPk M d) (hres : mRestrictEq M x d y) (hdig : mDigitEq M x d a.1) :
    mRestrictEq M x (mMulNat M k d) (mAdd M y (mMulNat M a.1 d)) := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  have hyd : mLt M y d := hres.2.1
  rcases hdig with ⟨_, y₀, hy₀d, z₀, hz₀x, hx_eq, hz₀_cond⟩
  have hres₀ : mRestrictEq M x d y₀ := by
    refine ⟨hd, hy₀d, mAdd M (mMulNat M a.1 d) z₀, ?_, ?_, ?_⟩
    · have hx' : x = mAdd M y₀ (mAdd M (mMulNat M a.1 d) z₀) := by rw [hx_eq, mAdd_assoc k M]
      exact hx' ▸ mLe_add_left k M y₀ _
    · rw [hx_eq, mAdd_assoc k M]
    · by_cases ha0 : a.1 = 0
      · rw [ha0, mMulNat_zero, mZero_add k M]
        rcases hz₀_cond with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr hlt.1
      · have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero ha0
        have ha_vp : mVp M (mMulNat M a.1 d) = d := mVp_mul_digit k M hd ha_pos a.2
        have ha_mpos : mLt M (mZero M) (mMulNat M a.1 d) := mMulNat_pos k M ha_pos hd.1
        rcases hz₀_cond with rfl | hlt
        · rw [mAdd_zero k M, ha_vp]; exact Or.inr (mLe_refl k M d)
        · have hz₀_ne : z₀ ≠ mZero M := by
            intro h0
            have hlt' : mLt M d (mZero M) := by rwa [h0, mVp_zero k M] at hlt
            exact mLt_irrefl M (mZero M) (mLt_trans k M hd.1 hlt')
          have hz₀_pos : mLt M (mZero M) z₀ := (mZero_lt_iff_ne_zero k M z₀).mpr hz₀_ne
          have hlt' : mLt M (mVp M (mMulNat M a.1 d)) (mVp M z₀) := ha_vp.symm ▸ hlt
          rw [mVp_add_of_lt k M ha_mpos hz₀_pos hlt', ha_vp]
          exact Or.inr (mLe_refl k M d)
  have hy_eq : y₀ = y := mRestrictEq_unique k M hres₀ hres
  subst hy_eq
  refine ⟨mPk_mul_k k M hk hd, ?_, z₀, hz₀x, hx_eq, ?_⟩
  · have h1 : mLt M (mAdd M y₀ (mMulNat M a.1 d)) (mAdd M d (mMulNat M a.1 d)) :=
      mAdd_lt_add_right k M hyd _
    have h2 : mAdd M d (mMulNat M a.1 d) = mMulNat M (a.1 + 1) d := by
      calc mAdd M d (mMulNat M a.1 d)
          = mAdd M (mMulNat M a.1 d) (mMulNat M 1 d) := by rw [mAdd_comm k M, mMulNat_one k M]
        _ = mMulNat M (a.1 + 1) d := (mMulNat_add k M a.1 1 d).symm
    have h3 : mLe M (mMulNat M (a.1 + 1) d) (mMulNat M k d) :=
      mMulNat_le_mulNat k M (by omega : a.1 + 1 ≤ k) d
    exact mLt_of_mLt_of_mLe k M (h2 ▸ h1) h3
  · rcases hz₀_cond with rfl | hlt
    · exact Or.inl rfl
    · have hz₀_ne : z₀ ≠ mZero M := by
        intro h0
        have hlt' : mLt M d (mZero M) := by rwa [h0, mVp_zero k M] at hlt
        exact mLt_irrefl M (mZero M) (mLt_trans k M hd.1 hlt')
      have hz₀_pos : mLt M (mZero M) z₀ := (mZero_lt_iff_ne_zero k M z₀).mpr hz₀_ne
      exact Or.inr ((mPk_lt_iff_mul_k_le k M hk hd (mVp_mPk_of_pos k M hz₀_pos)).mp hlt)

/-- Step expansion of restriction from `d` to `k * d`:
`x|_{kd} = y' ↔ ∃ y, ∃ a : Fin k, x|_d = y ∧ (x)_d = a ∧ y' = y + a * d`. -/
theorem mRestrictEq_mul_k_iff (hk : 2 ≤ k) {x d y' : M} (hd : mPk M d) :
    mRestrictEq M x (mMulNat M k d) y' ↔
      ∃ (y : M) (a : Fin k),
        mRestrictEq M x d y ∧ mDigitEq M x d a.1 ∧ y' = mAdd M y (mMulNat M a.1 d) := by
  constructor
  · intro hy'
    obtain ⟨y, _, hres⟩ := exists_mRestrictEq k M hk hd (x := x)
    obtain ⟨a, hdig⟩ := exists_mDigitEq k M hk hd (x := x)
    have hres' := mRestrictEq_mul_k_of_parts k M hk hd hres hdig
    exact ⟨y, a, hres, hdig, mRestrictEq_unique k M hy' hres'⟩
  · rintro ⟨y, a, hres, hdig, rfl⟩
    exact mRestrictEq_mul_k_of_parts k M hk hd hres hdig

/-- Base digit at `1` of `1`: `(1)_1 = 1`. -/
theorem mDigitEq_one_one : mDigitEq M (mOne M) (mOne M) 1 := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  refine ⟨mPk_one k M, mZero M, mZero_lt_mOne k M, mZero M, mZero_le k M (mOne M), ?_,
    Or.inl rfl⟩
  rw [mMulNat_one k M, mZero_add k M, mAdd_zero k M]

/-- Base digit at `1` of `0`: `(0)_1 = 0`. -/
theorem mDigitEq_one_zero : mDigitEq M (mZero M) (mOne M) 0 := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  exact mDigitEq_zero_of_lt k M (mZero_lt_mOne k M) (mPk_one k M)

/-- Digit at `d` of `w + a * d` when `w < d` and `P_k(d)`. -/
theorem mDigitEq_add_mul_k {w d : M} (a : ℕ) (hd : mPk M d) (hw : mLt M w d) :
    mDigitEq M (mAdd M w (mMulNat M a d)) d a := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  exact ⟨hd, w, hw, mZero M, mZero_le k M _, (mAdd_zero k M _).symm, Or.inl rfl⟩

/-- Restriction to `d` of `w + a * d` when `w < d` and `P_k(d)`: `(w + a * d)|_d = w`. -/
theorem mRestrictEq_add_mul (hk : 2 ≤ k) {w d : M} (a : ℕ) (hd : mPk M d)
    (hw : mLt M w d) : mRestrictEq M (mAdd M w (mMulNat M a d)) d w := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  by_cases ha0 : a = 0
  · rw [ha0, mMulNat_zero, mAdd_zero k M]
    exact mRestrictEq_self_of_lt k M hd hw
  · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
    exact ⟨hd, hw, mMulNat M a d, mLe_add_left k M w _, rfl,
      Or.inr (mLe_mVp_mulNat_of_pos k M hk hd a hapos)⟩

/-- Adding `a * d` does not change digits at powers `d' < d` when `w < d`. -/
theorem mDigitEq_add_mul_of_lt (hk : 2 ≤ k) {w d d' : M} (a : ℕ) (hd : mPk M d)
    (hw : mLt M w d) (hd' : mPk M d') (hd'd : mLt M d' d) (b : Fin k) :
    mDigitEq M (mAdd M w (mMulNat M a d)) d' b.1 ↔ mDigitEq M w d' b.1 :=
  mRestrictEq_mDigitEq_iff k M hk hd' hd'd (mRestrictEq_add_mul k M hk a hd hw) b

/-- Restricting `w'` to `k * d` preserves all digits at powers `d' ≤ d`. -/
theorem mDigitEq_mRestrictEq_of_le (hk : 2 ≤ k) {w' d w d' : M}
    (hres : mRestrictEq M w' (mMulNat M k d) w) (hd' : mPk M d') (hd'd : mLe M d' d)
    (b : Fin k) : mDigitEq M w d' b.1 ↔ mDigitEq M w' d' b.1 := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  have hkd_pk : mPk M (mMulNat M k d) := (mRestrictEq_def M w' (mMulNat M k d) w).mp hres |>.1
  have hd : mPk M d := mPk_of_mPk_mul_k k M hk hkd_pk
  have hd'_lt_kd : mLt M d' (mMulNat M k d) :=
    mLt_of_mLe_of_mLt k M hd'd (mLt_mul_k k M hk hd.1)
  exact (mRestrictEq_mDigitEq_iff k M hk hd' hd'_lt_kd hres b).symm

private lemma mOne_le_mSumMulK {m : ℕ} (xs : Fin m → M) :
    mLe M (mOne M) (mSumMulK k M xs) := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  rw [mSumMulK_def]
  induction m with
  | zero => simp only [Fin.foldl_zero]; exact mLe_refl k M (mOne M)
  | succ m ih =>
    rw [Fin.foldl_succ_last]
    exact mLe_trans k M (ih fun i ↦ xs i.castSucc) (mLe_add_right k M _ _)

private lemma mMulNat_le_mSumMulK {m : ℕ} (xs : Fin m → M) (i : Fin m) :
    mLe M (mMulNat M k (xs i)) (mSumMulK k M xs) := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  rw [mSumMulK_def]
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [Fin.foldl_succ_last]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact mLe_add_left k M _ _
    · exact mLe_trans k M (ih (fun r ↦ xs r.castSucc) j) (mLe_add_right k M _ _)

private lemma exists_fin_max {m : ℕ} (i₀ : Fin m) (xs : Fin m → M) :
    ∃ i : Fin m, ∀ j : Fin m, mLe M (xs j) (xs i) := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  induction m with
  | zero => exact Fin.elim0 i₀
  | succ m ih =>
    cases m with
    | zero => exact ⟨0, fun j ↦ by fin_cases j; exact mLe_refl k M _⟩
    | succ m =>
      obtain ⟨i', hi'⟩ := ih (0 : Fin (m + 1)) (fun r ↦ xs r.castSucc)
      rcases mLe_total k M (xs i'.castSucc) (xs (Fin.last (m + 1))) with hle | hge
      · refine ⟨Fin.last (m + 1), Fin.lastCases (mLe_refl k M _) fun j ↦ ?_⟩
        exact mLe_trans k M (hi' j) hle
      · refine ⟨i'.castSucc, Fin.lastCases hge fun j ↦ hi' j⟩

/-- Existence of `g_m(xs)` bounded above by `mSumMulK k M xs`. -/
theorem exists_mGGraph_le_mSumMulK (hk : 2 ≤ k) {m : ℕ} (xs : Fin m → M) :
    ∃ d : M, mLe M d (mSumMulK k M xs) ∧ mGGraph k M xs d := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  by_cases hall0 : ∀ i : Fin m, xs i = mZero M
  · exact ⟨mOne M, mOne_le_mSumMulK k M xs, Or.inl ⟨hall0, rfl⟩⟩
  · push Not at hall0
    obtain ⟨i₀, hi₀⟩ := hall0
    obtain ⟨i, hi_max⟩ := exists_fin_max k M i₀ xs
    have hi₀_pos : mLt M (mZero M) (xs i₀) := (mZero_lt_iff_ne_zero k M _).mpr hi₀
    have hi_pos : mLt M (mZero M) (xs i) := mLt_of_mLt_of_mLe k M hi₀_pos (hi_max i₀)
    obtain ⟨d₀, hd₀_le, hd₀_pk, _, hlt_kd₀⟩ := mAxiom_v4 k M hi_pos
    refine ⟨mMulNat M k d₀, ?_, Or.inr ⟨mPk_mul_k k M hk hd₀_pk, i, hi_max, hlt_kd₀, ?_⟩⟩
    · exact mLe_trans k M (mMulNat_le_mulNat_right k M k hd₀_le) (mMulNat_le_mSumMulK k M xs i)
    · exact mMulNat_le_mulNat_right k M k hd₀_le

/-- Every value `d` satisfying `mGGraph k M xs d` belongs to `P_k`. -/
theorem mPk_of_mGGraph {m : ℕ} {xs : Fin m → M} {d : M} (h : mGGraph k M xs d) : mPk M d := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  rcases h with ⟨_, rfl⟩ | ⟨hpk, _⟩
  · exact mPk_one k M
  · exact hpk

/-- Every coordinate `xs i` is strictly less than `g_m(xs)`. -/
theorem lt_of_mGGraph {m : ℕ} {xs : Fin m → M} {d : M} (h : mGGraph k M xs d) (i : Fin m) :
    mLt M (xs i) d := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  rcases h with ⟨hzero, rfl⟩ | ⟨_, j, hj, hjlt, _⟩
  · rw [hzero i]; exact mZero_lt_mOne k M
  · exact mLt_of_mLe_of_mLt k M (hj i) hjlt

/-- Any power `d' ∈ P_k` strictly above all coordinates `xs i` satisfies `g_m(xs) ≤ d'`. -/
theorem mGGraph_le_of_forall_lt (hk : 2 ≤ k) {m : ℕ} {xs : Fin m → M} {d d' : M}
    (hg : mGGraph k M xs d) (hd' : mPk M d') (hlt : ∀ i : Fin m, mLt M (xs i) d') :
    mLe M d d' := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  rcases hg with ⟨_, rfl⟩ | ⟨hdpk, i, _, _, hle_kxi⟩
  · exact mOne_le_of_pos k M hd'.1
  · by_contra hnot
    rw [not_mLe_iff_mLt k M] at hnot
    have hkd'_le_d : mLe M (mMulNat M k d') d :=
      (mPk_lt_iff_mul_k_le k M hk hd' hdpk).mp hnot
    have hkxi_lt_kd' : mLt M (mMulNat M k (xs i)) (mMulNat M k d') :=
      mMulNat_lt_mulNat_right k M (by omega : 0 < k) (hlt i)
    exact mLt_irrefl M d
      (mLt_of_mLe_of_mLt k M hle_kxi (mLt_of_mLt_of_mLe k M hkxi_lt_kd' hkd'_le_d))

/-- Uniqueness of the graph value `mGGraph k M xs d`. -/
theorem mGGraph_unique (hk : 2 ≤ k) {m : ℕ} {xs : Fin m → M} {d d' : M}
    (h : mGGraph k M xs d) (h' : mGGraph k M xs d') : d = d' := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  exact mLe_antisymm k M
    (mGGraph_le_of_forall_lt k M hk h (mPk_of_mGGraph k M h') (lt_of_mGGraph k M h'))
    (mGGraph_le_of_forall_lt k M hk h' (mPk_of_mGGraph k M h) (lt_of_mGGraph k M h))

/-- Every coordinate `xs i` equals its restriction `(xs i)|_d` for any `d ∈ P_k` with
`d ≥ g_m(xs)`. -/
theorem mRestrictEq_of_mGGraph_le {m : ℕ} {xs : Fin m → M} {d₀ d : M}
    (hg : mGGraph k M xs d₀) (hd : mPk M d) (hle : mLe M d₀ d) (i : Fin m) :
    mRestrictEq M (xs i) d (xs i) := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k_ind k M
  exact mRestrictEq_self_of_lt k M hd (mLt_of_mLt_of_mLe k M (lt_of_mGGraph k M hg i) hle)

end RunExtensionAndGGraph

end Papers.arxiv_2605_28408
