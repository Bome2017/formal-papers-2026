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

public import Papers.arxiv_2605_28408.ModelTheory

/-!
# Basic Arithmetic Lemmas and Comprehension-to-Induction Bridge

This module develops the foundational arithmetic inside $\mathsf{T}_{k,\mathrm{base}}$,
$\mathsf{T}_{k,\mathrm{ind}}$, and $\mathsf{T}_k$ from Kovalyov's paper (`arXiv:2605.28408`,
Section 3). It establishes the eight properties of $V_k$ and base-$k$ digit predicates
$(x)_d = a$, and derives the $\Delta_0$ least-element scheme and $\Delta_0$-induction on $P_k$
from comprehension (giving a syntactic bridge from $\mathsf{T}_{k,\mathrm{ind}}$ to
$\mathsf{T}_k$).

## Main declarations

- Theory inclusions and base-model arithmetic (`M ⊨ T_k_base k`): `model_T_k_base_of_T_k`,
  `model_T_k_base_of_T_k_ind`, `mOne_le_of_pos`, `mMulNat_zero_right`, `mMulNat_le_mulNat_right`,
  `mMulNat_lt_mulNat_right`, `mAdd_eq_zero_iff`, `mAdd_le_add_right_iff`,
  `mAdd_le_add_left_iff`, `mAdd_lt_add_right_iff`, `mAdd_lt_add_left_iff`, `mPk_mul_k`,
  `mPk_of_mPk_mul_k`, `mLt_mul_k`, `mModK_comm`, `mModK_symm`.
- Expansion-coefficient properties: semantic extractors `mVp_mPk_of_pos`, `mVp_le`,
  `mDigitEq_mVp_exists`, `mDigitEq_zero_of_lt_mVp`, `mDigitEq_unique_of_fin`, `mDigitEq_unique`,
  `mVp_eq_one_of_not_mModK_zero`, `exists_mPk_mul_k_of_mOne_lt`, `mVp_le_mVp_add`, together with
  syntactic theorems `lemma_for_coefs_in_expansion_base`, `lemma_for_coefs_in_expansion`, and
  `lemma_for_coefs_in_expansion_ind`.
- Least-element and induction schemes: `mLeastElement`, `leastElementAx`,
  `realize_leastElementAx`, `least_element_scheme`, `mInd_of_T_k`, `induction_scheme`,
  `models_T_k_ind_of_models_T_k`, and `hilbertProves_T_k_of_T_k_ind`.

## Source correspondence

- `paper__1_.tex`: Section 3 (properties of $V_k$ and $(x)_d = a$,
  least-element scheme, and induction scheme on $P_k$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_28408

open FirstOrder FirstOrder.Language Structure BoundedFormula

/-! ### 1. Theory Inclusion Helpers & Base-Model Arithmetic -/

section BaseModelHelpers

variable (k : ℕ) (M : Type*) [L_BA.Structure M]

/-- Every model of `T_k k` is a model of `T_k_base k`. -/
theorem model_T_k_base_of_T_k [M ⊨ T_k k] : M ⊨ T_k_base k :=
  (Theory.model_iff _).mpr fun _ hσ ↦
    Theory.realize_sentence_of_mem (T_k k) (T_k_base_subset_T_k k hσ)

/-- Every model of `T_k_ind k` is a model of `T_k_base k`. -/
theorem model_T_k_base_of_T_k_ind [M ⊨ T_k_ind k] : M ⊨ T_k_base k :=
  (Theory.model_iff _).mpr fun _ hσ ↦
    Theory.realize_sentence_of_mem (T_k_ind k) (T_k_base_subset_T_k_ind k hσ)

section BaseModel

variable [M ⊨ T_k_base k]
include k

/-- Any strictly positive element in a model of `T_k_base k` is at least `1`. -/
theorem mOne_le_of_pos {x : M} (hx : mLt M (mZero M) x) : mLe M (mOne M) x := by
  have hs : mLe M (mSucc M (mZero M)) x := (mLt_iff_mSucc_le k M (mZero M) x).mp hx
  rwa [← mOne_def] at hs

/-- Multiplying `0` by any natural number gives `0`. -/
theorem mMulNat_zero_right (a : ℕ) : mMulNat M a (mZero M) = mZero M := by
  induction a with
  | zero => rfl
  | succ a ih => rw [mMulNat_succ, ih, mAdd_zero k M]

/-- Right monotonicity of `mMulNat` with respect to `mLe`. -/
theorem mMulNat_le_mulNat_right (a : ℕ) {x y : M} (h : mLe M x y) :
    mLe M (mMulNat M a x) (mMulNat M a y) := by
  induction a with
  | zero => simp only [mMulNat_zero]; exact mLe_refl k M (mZero M)
  | succ a ih => simp only [mMulNat_succ]; exact mAdd_le_add k M h ih

/-- Strict right monotonicity of `mMulNat` for `0 < a`. -/
theorem mMulNat_lt_mulNat_right {a : ℕ} (ha : 0 < a) {x y : M} (h : mLt M x y) :
    mLt M (mMulNat M a x) (mMulNat M a y) := by
  induction a with
  | zero => omega
  | succ a ih =>
    cases a with
    | zero => simpa only [mMulNat_one k M] using h
    | succ a =>
      simp only [mMulNat_succ]
      exact mLt_trans k M (mAdd_lt_add_right k M h _)
        (mAdd_lt_add_left k M (ih (Nat.succ_pos a)) y)

/-- A sum equals `0` iff both summands equal `0`. -/
theorem mAdd_eq_zero_iff {x y : M} :
    mAdd M x y = mZero M ↔ x = mZero M ∧ y = mZero M := by
  constructor
  · intro h
    have hx : mLe M x (mZero M) := h ▸ mLe_add_right k M x y
    have hy : mLe M y (mZero M) := h ▸ mLe_add_left k M x y
    exact ⟨mLe_antisymm k M hx (mZero_le k M x), mLe_antisymm k M hy (mZero_le k M y)⟩
  · rintro ⟨rfl, rfl⟩
    exact mAdd_zero k M (mZero M)

/-- Right cancellation for `mLe` under `mAdd`. -/
theorem mAdd_le_add_right_iff {x y z : M} :
    mLe M (mAdd M x z) (mAdd M y z) ↔ mLe M x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ mAdd_le_add_right k M h z⟩
  rcases mLe_total k M x y with hxy | hyx
  · exact hxy
  · have heq := mAdd_right_cancel k M (mLe_antisymm k M h (mAdd_le_add_right k M hyx z))
    exact heq ▸ mLe_refl k M x

/-- Left cancellation for `mLe` under `mAdd`. -/
theorem mAdd_le_add_left_iff {x y z : M} :
    mLe M (mAdd M z x) (mAdd M z y) ↔ mLe M x y := by
  rw [mAdd_comm k M z x, mAdd_comm k M z y]
  exact mAdd_le_add_right_iff k M

/-- Right cancellation for `mLt` under `mAdd`. -/
theorem mAdd_lt_add_right_iff {x y z : M} :
    mLt M (mAdd M x z) (mAdd M y z) ↔ mLt M x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ mAdd_lt_add_right k M h z⟩
  rw [← not_mLe_iff_mLt k M] at h ⊢
  exact fun hyx ↦ h (mAdd_le_add_right k M hyx z)

/-- Left cancellation for `mLt` under `mAdd`. -/
theorem mAdd_lt_add_left_iff {x y z : M} :
    mLt M (mAdd M z x) (mAdd M z y) ↔ mLt M x y := by
  rw [mAdd_comm k M z x, mAdd_comm k M z y]
  exact mAdd_lt_add_right_iff k M

/-- Closure of `mPk` under multiplication by `k` (for `2 ≤ k`). -/
theorem mPk_mul_k (hk : 2 ≤ k) {d : M} (hd : mPk M d) : mPk M (mMulNat M k d) := by
  rw [mPk_def] at hd ⊢
  refine ⟨mMulNat_pos k M (by omega) hd.1, ?_⟩
  rw [mVp_mul_k k M d, hd.2]

/-- If `mPk M (k * d)` and `2 ≤ k`, then `mPk M d`. -/
theorem mPk_of_mPk_mul_k (hk : 2 ≤ k) {d : M} (hd : mPk M (mMulNat M k d)) : mPk M d := by
  rw [mPk_def] at hd ⊢
  have hd0 : d ≠ mZero M := by
    intro h0
    have hmul0 : mMulNat M k d = mZero M := h0 ▸ mMulNat_zero_right k M k
    exact (mZero_lt_iff_ne_zero k M _).mp hd.1 hmul0
  have hvp : mMulNat M k (mVp M d) = mMulNat M k d := by
    rw [← mVp_mul_k k M d, hd.2]
  exact ⟨(mZero_lt_iff_ne_zero k M d).mpr hd0, mMulNat_right_cancel k M (by omega) hvp⟩

/-- Every strictly positive element is strictly smaller than its `k`-multiple when `2 ≤ k`. -/
theorem mLt_mul_k (hk : 2 ≤ k) {x : M} (hx : mLt M (mZero M) x) :
    mLt M x (mMulNat M k x) := by
  simpa only [mMulNat_one k M] using mMulNat_lt_mulNat k M (a := 1) (b := k) (by omega) hx

/-- Symmetry of congruence modulo `k` in models of `T_k_base k`. -/
theorem mModK_comm {x y : M} : mModK k M x y ↔ mModK k M y x := by
  simp only [mModK_def, mAdd_comm k M x y, or_comm]

/-- Symmetry implication for `mModK` in models of `T_k_base k`. -/
theorem mModK_symm {x y : M} (h : mModK k M x y) : mModK k M y x :=
  (mModK_comm k M).mp h

end BaseModel

end BaseModelHelpers

/-! ### 2. Expansion Coefficient Properties (`lemma_for_coefs_in_expansion`) -/

section CoefsSemantic

variable (k : ℕ) (M : Type*) [L_BA.Structure M] [M ⊨ T_k_base k]
include k

/-- Part (i): `x > 0 → P_k(V_k(x))`. -/
theorem mVp_mPk_of_pos {x : M} (hx : mLt M (mZero M) x) : mPk M (mVp M x) := by
  obtain ⟨y, _, a, hx_eq, hrest⟩ := mAxiom_v3 k M hx
  have hvp_ne : mVp M x ≠ mZero M := by
    intro h0
    have hmul0 : mMulNat M (a.1 + 1) (mVp M x) = mZero M := by
      rw [h0, mMulNat_zero_right k M]
    have hxy : x = y := by rw [hx_eq, hmul0, mAdd_zero k M]
    rcases hrest with hlt | hy0
    · rw [hxy] at hlt; exact mLt_irrefl M _ hlt
    · rw [hy0] at hxy; exact (mZero_lt_iff_ne_zero k M x).mp hx hxy
  rw [mPk_def]
  exact ⟨(mZero_lt_iff_ne_zero k M _).mpr hvp_ne, mVp_idem k M x⟩

/-- Part (ii): `V_k(x) ≤ x`. -/
theorem mVp_le (x : M) : mLe M (mVp M x) x := by
  by_cases hx0 : x = mZero M
  · subst hx0; rw [mVp_zero k M]; exact mLe_refl k M (mZero M)
  · have hx : mLt M (mZero M) x := (mZero_lt_iff_ne_zero k M x).mpr hx0
    obtain ⟨y, _, a, hx_eq, _⟩ := mAxiom_v3 k M hx
    have h1 : mLe M (mVp M x) (mMulNat M (a.1 + 1) (mVp M x)) := by
      simpa only [mMulNat_one k M] using mMulNat_le_mulNat k M (by omega : 1 ≤ a.1 + 1) (mVp M x)
    have h2 : mLe M (mMulNat M (a.1 + 1) (mVp M x)) x := by
      conv_rhs => rw [hx_eq]
      exact mLe_add_left k M y (mMulNat M (a.1 + 1) (mVp M x))
    exact mLe_trans k M h1 h2

/-- Part (iii): `x > 0 → ⋁_{a=1}^{k-1} ((x)_{V_k(x)} = a)`. -/
theorem mDigitEq_mVp_exists {x : M} (hx : mLt M (mZero M) x) :
    ∃ a : Fin (k - 1), mDigitEq M x (mVp M x) (a.1 + 1) := by
  obtain ⟨y, hyx, a, hx_eq, hrest⟩ := mAxiom_v3 k M hx
  have hpk := mVp_mPk_of_pos k M hx
  refine ⟨a, hpk, mZero M, hpk.1, y, hyx, ?_, Or.symm hrest⟩
  conv_lhs => rw [hx_eq]
  rw [mZero_add k M, mAdd_comm k M]

/-- Part (iv): `(x > 0 ∧ P_k(d) ∧ d < V_k(x)) → (x)_d = 0`. -/
theorem mDigitEq_zero_of_lt_mVp {x d : M} (_hx : mLt M (mZero M) x) (hd : mPk M d)
    (hlt : mLt M d (mVp M x)) : mDigitEq M x d 0 := by
  rw [mDigitEq_def]
  refine ⟨hd, mZero M, hd.1, x, mLe_refl k M x, ?_, Or.inr hlt⟩
  rw [mMulNat_zero, mAdd_zero k M, mZero_add k M]

private lemma mVp_add_lt_of_digit_tail {d z : M} {c : ℕ} (hd : mPk M d)
    (hc0 : 0 < c) (hck : c < k) (hz : z = mZero M ∨ mLt M d (mVp M z)) :
    mLt M (mZero M) (mAdd M (mMulNat M c d) z) ∧
      mVp M (mAdd M (mMulNat M c d) z) = d := by
  have hcd_pos : mLt M (mZero M) (mMulNat M c d) := mMulNat_pos k M hc0 hd.1
  have hcd_vp : mVp M (mMulNat M c d) = d := mVp_mul_digit k M hd hc0 hck
  have hpos : mLt M (mZero M) (mAdd M (mMulNat M c d) z) :=
    mLt_of_mLt_of_mLe k M hcd_pos (mLe_add_right k M _ z)
  refine ⟨hpos, ?_⟩
  rcases hz with rfl | hlt
  · rw [mAdd_zero k M, hcd_vp]
  · have hz_ne : z ≠ mZero M := by
      intro h0
      have h0' : mLt M d (mZero M) := by rwa [h0, mVp_zero k M] at hlt
      exact mLt_irrefl M (mZero M) (mLt_trans k M hd.1 h0')
    have hz_pos : mLt M (mZero M) z := (mZero_lt_iff_ne_zero k M z).mpr hz_ne
    have hlt' : mLt M (mVp M (mMulNat M c d)) (mVp M z) := hcd_vp.symm ▸ hlt
    rw [mVp_add_of_lt k M hcd_pos hz_pos hlt', hcd_vp]

private lemma mDigitEq_unique_lt {x d : M} {a a' : ℕ} (hlt : a < a') (ha' : a' < k)
    (h₁ : mDigitEq M x d a) (h₂ : mDigitEq M x d a') : False := by
  rw [mDigitEq_def] at h₁ h₂
  rcases h₁ with ⟨hd, y, hy, z, _, hx1, hz⟩
  rcases h₂ with ⟨_, y', hy', z', _, hx2, hz'⟩
  let c := a' - a
  have hc0 : 0 < c := Nat.sub_pos_of_lt hlt
  have hck : c < k := Nat.lt_of_le_of_lt (Nat.sub_le a' a) ha'
  have ha'eq : a + c = a' := Nat.add_sub_cancel' hlt.le
  obtain ⟨htail_pos, htail_vp⟩ := mVp_add_lt_of_digit_tail k M hd hc0 hck hz'
  have hx2' : x = mAdd M y' (mAdd M (mMulNat M a d) (mAdd M (mMulNat M c d) z')) := by
    rw [hx2, ← ha'eq, mMulNat_add k M a c d, mAdd_assoc k M, mAdd_assoc k M]
  have hx1' : x = mAdd M y (mAdd M (mMulNat M a d) z) := by
    rw [hx1, mAdd_assoc k M]
  rcases mLt_trichotomy k M y y' with hyy' | rfl | hy'y
  · obtain ⟨w, _, hw⟩ := (mLe_iff_exists_add k M y y').mp hyy'.1
    have hw_ne : w ≠ mZero M := fun h0 ↦
      hyy'.2 ((by rw [← hw, h0, mZero_add k M] : y' = y) ▸ mLe_refl k M y)
    have hw_pos : mLt M (mZero M) w := (mZero_lt_iff_ne_zero k M w).mpr hw_ne
    have hw_lt : mLt M w d := mLt_of_mLe_of_mLt k M (hw ▸ mLe_add_right k M w y) hy'
    have hw_vp : mLt M (mVp M w) d := mLt_of_mLe_of_mLt k M (mVp_le k M w) hw_lt
    have heq : mAdd M y (mAdd M (mMulNat M a d) z) =
        mAdd M y (mAdd M (mMulNat M a d) (mAdd M w (mAdd M (mMulNat M c d) z'))) := by
      calc mAdd M y (mAdd M (mMulNat M a d) z) = x := hx1'.symm
        _ = mAdd M (mAdd M w y) (mAdd M (mMulNat M a d) (mAdd M (mMulNat M c d) z')) := by
          rw [hw, hx2']
        _ = mAdd M y (mAdd M w (mAdd M (mMulNat M a d) (mAdd M (mMulNat M c d) z'))) := by
          rw [mAdd_comm k M w y, mAdd_assoc k M]
        _ = mAdd M y (mAdd M (mMulNat M a d) (mAdd M w (mAdd M (mMulNat M c d) z'))) := by
          congr 1
          rw [← mAdd_assoc k M w, mAdd_comm k M w (mMulNat M a d), mAdd_assoc k M]
    have hz_eq : z = mAdd M w (mAdd M (mMulNat M c d) z') :=
      mAdd_left_cancel k M (mAdd_left_cancel k M heq)
    have hz_pos : mLt M (mZero M) z :=
      hz_eq ▸ mLt_of_mLt_of_mLe k M hw_pos (mLe_add_right k M w _)
    have hz_ne : z ≠ mZero M := (mZero_lt_iff_ne_zero k M z).mp hz_pos
    rcases hz with rfl | hdz
    · exact hz_ne rfl
    · have hvp_z : mVp M z = mVp M w := by
        rw [hz_eq]
        exact mVp_add_of_lt k M hw_pos htail_pos (htail_vp.symm ▸ hw_vp)
      exact mLt_irrefl M d (mLt_trans k M hdz (hvp_z ▸ hw_vp))
  · have heq := hx1'.symm.trans hx2'
    have hz_eq : z = mAdd M (mMulNat M c d) z' :=
      mAdd_left_cancel k M (mAdd_left_cancel k M heq)
    have hz_ne : z ≠ mZero M := (mZero_lt_iff_ne_zero k M z).mp (hz_eq ▸ htail_pos)
    rcases hz with rfl | hdz
    · exact hz_ne rfl
    · rw [hz_eq, htail_vp] at hdz
      exact mLt_irrefl M d hdz
  · obtain ⟨w, _, hw⟩ := (mLe_iff_exists_add k M y' y).mp hy'y.1
    have hw_ne : w ≠ mZero M := fun h0 ↦
      hy'y.2 ((by rw [← hw, h0, mZero_add k M] : y = y') ▸ mLe_refl k M y')
    have hw_pos : mLt M (mZero M) w := (mZero_lt_iff_ne_zero k M w).mpr hw_ne
    have hw_lt : mLt M w d := mLt_of_mLe_of_mLt k M (hw ▸ mLe_add_right k M w y') hy
    have hw_vp : mLt M (mVp M w) d := mLt_of_mLe_of_mLt k M (mVp_le k M w) hw_lt
    have heq : mAdd M y' (mAdd M (mMulNat M a d) (mAdd M w z)) =
        mAdd M y' (mAdd M (mMulNat M a d) (mAdd M (mMulNat M c d) z')) := by
      calc mAdd M y' (mAdd M (mMulNat M a d) (mAdd M w z))
          = mAdd M y' (mAdd M w (mAdd M (mMulNat M a d) z)) := by
            congr 1; rw [← mAdd_assoc k M, mAdd_comm k M (mMulNat M a d) w, mAdd_assoc k M]
        _ = mAdd M (mAdd M w y') (mAdd M (mMulNat M a d) z) := by
          rw [mAdd_comm k M w y', mAdd_assoc k M]
        _ = x := by rw [hw, ← hx1']
        _ = mAdd M y' (mAdd M (mMulNat M a d) (mAdd M (mMulNat M c d) z')) := hx2'
    have hwz : mAdd M w z = mAdd M (mMulNat M c d) z' :=
      mAdd_left_cancel k M (mAdd_left_cancel k M heq)
    rcases hz with rfl | hdz
    · rw [mAdd_zero k M] at hwz
      have hvp_eq := congrArg (mVp M) hwz
      rw [htail_vp] at hvp_eq
      exact mLt_irrefl M d (hvp_eq ▸ hw_vp)
    · have hz_ne : z ≠ mZero M := by
        intro h0
        have hdz' : mLt M d (mZero M) := by rwa [h0, mVp_zero k M] at hdz
        exact mLt_irrefl M (mZero M) (mLt_trans k M hd.1 hdz')
      have hz_pos : mLt M (mZero M) z := (mZero_lt_iff_ne_zero k M z).mpr hz_ne
      have hvp_wz : mVp M (mAdd M w z) = mVp M w :=
        mVp_add_of_lt k M hw_pos hz_pos (mLt_trans k M hw_vp hdz)
      have hvp_eq : mVp M w = d := by rw [← hvp_wz, hwz, htail_vp]
      exact mLt_irrefl M d (hvp_eq ▸ hw_vp)

/-- Uniqueness of base-`k` digits for `a, a' : Fin k`, without requiring `x > 0`. -/
theorem mDigitEq_unique_of_fin {x d : M} {a a' : Fin k} (hne : a ≠ a')
    (h₁ : mDigitEq M x d a.1) : ¬ mDigitEq M x d a'.1 := by
  intro h₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact mDigitEq_unique_lt k M hlt a'.2 h₁ h₂
  · exact mDigitEq_unique_lt k M hgt a.2 h₂ h₁

/-- Part (v): `((x > 0 ∧ (x)_d = a) → ¬((x)_d = a'))` for distinct `a, a' : Fin k`. -/
theorem mDigitEq_unique {x d : M} {a a' : Fin k} (hne : a ≠ a')
    (_hx : mLt M (mZero M) x) (h₁ : mDigitEq M x d a.1) : ¬ mDigitEq M x d a'.1 :=
  mDigitEq_unique_of_fin k M hne h₁

/-- Part (vi): `¬(x ≡_k 0) → V_k(x) = 1`. -/
theorem mVp_eq_one_of_not_mModK_zero (hk : 2 ≤ k) {x : M}
    (hx : ¬ mModK k M x (mZero M)) : mVp M x = mOne M := by
  obtain ⟨a, ha⟩ := mModK_numeral_exists k M x
  have ha_ne : a.1 ≠ 0 := by
    intro ha0
    apply hx
    simpa only [ha0, mNumeral_zero] using ha
  have ha0 : 0 < a.1 := Nat.pos_of_ne_zero ha_ne
  rw [mModK_def] at ha
  obtain ⟨z, _, hz_eq⟩ := ha
  have hxy : ∃ y : M, x = mAdd M (mMulNat M k y) (mNumeral M a.1) := by
    rcases hz_eq with h1 | h2
    · exact ⟨z, by rw [h1, mAdd_comm k M]⟩
    · have hz0 : z = mZero M := by
        by_contra hne
        have hzpos : mLt M (mZero M) z := (mZero_lt_iff_ne_zero k M z).mpr hne
        have h1z : mLe M (mOne M) z := mOne_le_of_pos k M hzpos
        have hkz : mLe M (mMulNat M k (mOne M)) (mMulNat M k z) :=
          mMulNat_le_mulNat_right k M k h1z
        have hkx : mLe M (mMulNat M k z) (mAdd M x (mMulNat M k z)) :=
          mLe_add_left k M x _
        have hka : mLe M (mMulNat M k (mOne M)) (mNumeral M a.1) :=
          h2 ▸ mLe_trans k M hkz hkx
        have hak : mLt M (mNumeral M a.1) (mMulNat M k (mOne M)) := by
          rw [mNumeral_eq_mul_one k M a.1]
          exact mMulNat_lt_mulNat k M a.2 (mZero_lt_mOne k M)
        exact mLt_irrefl M _ (mLt_of_mLt_of_mLe k M hak hka)
      refine ⟨mZero M, ?_⟩
      rw [hz0, mMulNat_zero_right k M, mAdd_zero k M] at h2
      rw [mMulNat_zero_right k M, mZero_add k M, h2]
  obtain ⟨y, hy⟩ := hxy
  have ha_vp : mVp M (mNumeral M a.1) = mOne M := by
    rw [mNumeral_eq_mul_one k M a.1]
    exact mVp_mul_digit k M (mPk_one k M) ha0 a.2
  have ha_pos : mLt M (mZero M) (mNumeral M a.1) := by
    rw [mNumeral_eq_mul_one k M a.1]
    exact mMulNat_pos k M ha0 (mZero_lt_mOne k M)
  by_cases hy0 : y = mZero M
  · rw [hy0, mMulNat_zero_right k M, mZero_add k M] at hy
    rw [hy, ha_vp]
  · have hy_pos : mLt M (mZero M) y := (mZero_lt_iff_ne_zero k M y).mpr hy0
    have hy_pk : mPk M (mVp M y) := mVp_mPk_of_pos k M hy_pos
    have hky_pos : mLt M (mZero M) (mMulNat M k y) := mMulNat_pos k M (by omega) hy_pos
    have h1_le_vpy : mLe M (mOne M) (mVp M y) := mOne_le_of_pos k M hy_pk.1
    have hlt_kvpy : mLt M (mOne M) (mVp M (mMulNat M k y)) := by
      rw [mVp_mul_k k M y]
      exact mLt_of_mLe_of_mLt k M h1_le_vpy (mLt_mul_k k M hk hy_pk.1)
    rw [hy, mAdd_comm k M, mVp_add_of_lt k M ha_pos hky_pos (ha_vp.symm ▸ hlt_kvpy), ha_vp]

/-- Part (vii): `(1 < d ∧ P_k(d)) → ∃ d', P_k(d') ∧ d = k * d'`. -/
theorem exists_mPk_mul_k_of_mOne_lt (hk : 2 ≤ k) {d : M}
    (hd1 : mLt M (mOne M) d) (hd : mPk M d) :
    ∃ d' : M, mPk M d' ∧ d = mMulNat M k d' := by
  have hmod : mModK k M d (mZero M) := by
    by_contra hnot
    have hv := mVp_eq_one_of_not_mModK_zero k M hk hnot
    rw [hd.2] at hv
    exact mLt_irrefl M d (hv ▸ hd1)
  rw [mModK_def] at hmod
  obtain ⟨d', _, hEq⟩ := hmod
  have hd_eq : d = mMulNat M k d' := by
    rcases hEq with h1 | h2
    · rwa [mZero_add k M] at h1
    · exfalso
      have hd0 : d = mZero M := ((mAdd_eq_zero_iff k M).mp h2.symm).1
      exact (mZero_lt_iff_ne_zero k M d).mp hd.1 hd0
  have hd'pk : mPk M d' := mPk_of_mPk_mul_k k M hk (hd_eq ▸ hd)
  exact ⟨d', hd'pk, hd_eq⟩

private lemma mVp_mul_k_sub_one (hk : 2 ≤ k) {z : M} (hz : mLt M (mZero M) z) :
    mVp M (mMulNat M (k - 1) z) = mVp M z := by
  have hk1_pos : 0 < k - 1 := by omega
  have hkmul_pos : mLt M (mZero M) (mMulNat M (k - 1) z) := mMulNat_pos k M hk1_pos hz
  have hsum : mAdd M (mMulNat M (k - 1) z) z = mMulNat M k z := by
    calc mAdd M (mMulNat M (k - 1) z) z
        = mAdd M (mMulNat M (k - 1) z) (mMulNat M 1 z) := by rw [mMulNat_one k M]
      _ = mMulNat M ((k - 1) + 1) z := (mMulNat_add k M (k - 1) 1 z).symm
      _ = mMulNat M k z := by rw [Nat.sub_add_cancel (by omega)]
  have hvpz_pos : mLt M (mZero M) (mVp M z) := (mVp_mPk_of_pos k M hz).1
  rcases mLt_trichotomy k M (mVp M z) (mVp M (mMulNat M (k - 1) z)) with hlt | heq | hgt
  · exfalso
    have h1 : mVp M (mMulNat M k z) = mVp M z := by
      rw [← hsum, mAdd_comm k M]
      exact mVp_add_of_lt k M hz hkmul_pos hlt
    rw [mVp_mul_k k M z] at h1
    have hlt' := mLt_mul_k k M hk hvpz_pos
    rw [h1] at hlt'
    exact mLt_irrefl M (mVp M z) hlt'
  · exact heq.symm
  · exfalso
    have h1 : mVp M (mMulNat M k z) = mVp M (mMulNat M (k - 1) z) := by
      rw [← hsum]
      exact mVp_add_of_lt k M hkmul_pos hz hgt
    rw [mVp_mul_k k M z] at h1
    have hlt_mul := mLt_mul_k k M hk hvpz_pos
    exact mLt_irrefl M (mVp M z) (mLt_trans k M hlt_mul (h1.symm ▸ hgt))

/-- Part (viii): `(x > 0 ∧ y > 0 ∧ V_k(x) ≤ V_k(y)) → V_k(x) ≤ V_k(x + y)`. -/
theorem mVp_le_mVp_add (hk : 2 ≤ k) {x y : M} (hx : mLt M (mZero M) x)
    (hy : mLt M (mZero M) y) (hle : mLe M (mVp M x) (mVp M y)) :
    mLe M (mVp M x) (mVp M (mAdd M x y)) := by
  rcases mLt_or_eq_of_mLe k M hle with hlt | heq
  · rw [mVp_add_of_lt k M hx hy hlt]
    exact mLe_refl k M (mVp M x)
  · by_contra hnot
    rw [not_mLe_iff_mLt k M] at hnot
    have hxy_pos : mLt M (mZero M) (mAdd M x y) :=
      mLt_of_mLt_of_mLe k M hx (mLe_add_right k M x y)
    have hmul_pos : mLt M (mZero M) (mMulNat M (k - 1) (mAdd M x y)) :=
      mMulNat_pos k M (by omega) hxy_pos
    have hmul_vp : mVp M (mMulNat M (k - 1) (mAdd M x y)) = mVp M (mAdd M x y) :=
      mVp_mul_k_sub_one k M hk hxy_pos
    have hstep1 : mVp M (mAdd M (mMulNat M (k - 1) (mAdd M x y)) x) = mVp M (mAdd M x y) := by
      rw [mVp_add_of_lt k M hmul_pos hx (hmul_vp.symm ▸ hnot), hmul_vp]
    have hstep1_pos : mLt M (mZero M) (mAdd M (mMulNat M (k - 1) (mAdd M x y)) x) :=
      mLt_of_mLt_of_mLe k M hmul_pos (mLe_add_right k M _ x)
    have hstep2 : mVp M (mAdd M (mAdd M (mMulNat M (k - 1) (mAdd M x y)) x) y) =
        mVp M (mAdd M x y) := by
      rw [mVp_add_of_lt k M hstep1_pos hy (hstep1.symm ▸ heq ▸ hnot), hstep1]
    have hsum : mAdd M (mAdd M (mMulNat M (k - 1) (mAdd M x y)) x) y =
        mMulNat M k (mAdd M x y) := by
      rw [mAdd_assoc k M]
      calc mAdd M (mMulNat M (k - 1) (mAdd M x y)) (mAdd M x y)
          = mAdd M (mMulNat M (k - 1) (mAdd M x y)) (mMulNat M 1 (mAdd M x y)) := by
            rw [mMulNat_one k M]
        _ = mMulNat M ((k - 1) + 1) (mAdd M x y) := (mMulNat_add k M (k - 1) 1 _).symm
        _ = mMulNat M k (mAdd M x y) := by rw [Nat.sub_add_cancel (by omega)]
    rw [hsum, mVp_mul_k k M] at hstep2
    have hvpxy_pos : mLt M (mZero M) (mVp M (mAdd M x y)) := (mVp_mPk_of_pos k M hxy_pos).1
    exact mLt_irrefl M _ (hstep2 ▸ mLt_mul_k k M hk hvpxy_pos)

end CoefsSemantic

section CoefsSyntactic

/-- Syntactic formula for `x > 0 → P_k(V_k(x))`. -/
def coefsPart1Formula : L_BA.BoundedFormula Empty 1 :=
  (termZero.lt (Term.var (.inr (0 : Fin 1)))) ⟹
    pkFormula (termVp (Term.var (.inr (0 : Fin 1))))

theorem coefsPart1Formula_def :
    coefsPart1Formula = ((termZero.lt (Term.var (.inr (0 : Fin 1)))) ⟹
      pkFormula (termVp (Term.var (.inr (0 : Fin 1))))) := rfl

/-- Universal closure of `coefsPart1Formula`. -/
def coefsPart1Sentence : L_BA.Sentence := coefsPart1Formula.alls

theorem coefsPart1Sentence_def : coefsPart1Sentence = coefsPart1Formula.alls := rfl

/-- Syntactic formula for `V_k(x) ≤ x`. -/
def coefsPart2Formula : L_BA.BoundedFormula Empty 1 :=
  (termVp (Term.var (.inr (0 : Fin 1)))).le (Term.var (.inr (0 : Fin 1)))

theorem coefsPart2Formula_def :
    coefsPart2Formula =
      ((termVp (Term.var (.inr (0 : Fin 1)))).le (Term.var (.inr (0 : Fin 1)))) := rfl

/-- Universal closure of `coefsPart2Formula`. -/
def coefsPart2Sentence : L_BA.Sentence := coefsPart2Formula.alls

theorem coefsPart2Sentence_def : coefsPart2Sentence = coefsPart2Formula.alls := rfl

/-- Syntactic formula for `x > 0 → ⋁_{a=1}^{k-1} ((x)_{V_k(x)} = a)`. -/
noncomputable def coefsPart3Formula (k : ℕ) : L_BA.BoundedFormula Empty 1 :=
  (termZero.lt (Term.var (.inr (0 : Fin 1)))) ⟹
    BoundedFormula.iSup fun a : Fin (k - 1) ↦
      digitEq (Term.var (.inr (0 : Fin 1))) (termVp (Term.var (.inr (0 : Fin 1)))) (a.1 + 1)

theorem coefsPart3Formula_def (k : ℕ) :
    coefsPart3Formula k =
      ((termZero.lt (Term.var (.inr (0 : Fin 1)))) ⟹
        BoundedFormula.iSup fun a : Fin (k - 1) ↦
          digitEq (Term.var (.inr (0 : Fin 1))) (termVp (Term.var (.inr (0 : Fin 1))))
            (a.1 + 1)) := rfl

/-- Universal closure of `coefsPart3Formula k`. -/
noncomputable def coefsPart3Sentence (k : ℕ) : L_BA.Sentence := (coefsPart3Formula k).alls

theorem coefsPart3Sentence_def (k : ℕ) : coefsPart3Sentence k = (coefsPart3Formula k).alls := rfl

/-- Syntactic formula for `(x > 0 ∧ P_k(d) ∧ d < V_k(x)) → (x)_d = 0`. -/
def coefsPart4Formula : L_BA.BoundedFormula Empty 2 :=
  (termZero.lt (Term.var (.inr (0 : Fin 2))) ⊓ pkFormula (Term.var (.inr (1 : Fin 2))) ⊓
      (Term.var (.inr (1 : Fin 2))).lt (termVp (Term.var (.inr (0 : Fin 2))))) ⟹
    digitEq (Term.var (.inr (0 : Fin 2))) (Term.var (.inr (1 : Fin 2))) 0

theorem coefsPart4Formula_def :
    coefsPart4Formula =
      ((termZero.lt (Term.var (.inr (0 : Fin 2))) ⊓ pkFormula (Term.var (.inr (1 : Fin 2))) ⊓
          (Term.var (.inr (1 : Fin 2))).lt (termVp (Term.var (.inr (0 : Fin 2))))) ⟹
        digitEq (Term.var (.inr (0 : Fin 2))) (Term.var (.inr (1 : Fin 2))) 0) := rfl

/-- Universal closure of `coefsPart4Formula`. -/
def coefsPart4Sentence : L_BA.Sentence := coefsPart4Formula.alls

theorem coefsPart4Sentence_def : coefsPart4Sentence = coefsPart4Formula.alls := rfl

/-- Syntactic formula for `⋀_{a' ≠ a} ((x > 0 ∧ (x)_d = a) → ¬((x)_d = a'))`. -/
noncomputable def coefsPart5Formula (k : ℕ) (a : Fin k) : L_BA.BoundedFormula Empty 2 :=
  BoundedFormula.iInf fun a' : {a' : Fin k // a' ≠ a} ↦
    (termZero.lt (Term.var (.inr (0 : Fin 2))) ⊓
        digitEq (Term.var (.inr (0 : Fin 2))) (Term.var (.inr (1 : Fin 2))) a.1) ⟹
      ∼(digitEq (Term.var (.inr (0 : Fin 2))) (Term.var (.inr (1 : Fin 2))) a'.1.1)

theorem coefsPart5Formula_def (k : ℕ) (a : Fin k) :
    coefsPart5Formula k a =
      BoundedFormula.iInf fun a' : {a' : Fin k // a' ≠ a} ↦
        (termZero.lt (Term.var (.inr (0 : Fin 2))) ⊓
            digitEq (Term.var (.inr (0 : Fin 2))) (Term.var (.inr (1 : Fin 2))) a.1) ⟹
          ∼(digitEq (Term.var (.inr (0 : Fin 2))) (Term.var (.inr (1 : Fin 2))) a'.1.1) := rfl

/-- Universal sentence bundling `coefsPart5Formula k a` across all `a : Fin k`. -/
noncomputable def coefsPart5Sentence (k : ℕ) : L_BA.Sentence :=
  BoundedFormula.iInf fun a : Fin k ↦ (coefsPart5Formula k a).alls

theorem coefsPart5Sentence_def (k : ℕ) :
    coefsPart5Sentence k = BoundedFormula.iInf fun a : Fin k ↦ (coefsPart5Formula k a).alls := rfl

/-- Syntactic formula for `¬(x ≡_k 0) → V_k(x) = 1`. -/
def coefsPart6Formula (k : ℕ) : L_BA.BoundedFormula Empty 1 :=
  ∼(modK k (Term.var (.inr (0 : Fin 1))) termZero) ⟹
    (termVp (Term.var (.inr (0 : Fin 1))) =' termOne)

theorem coefsPart6Formula_def (k : ℕ) :
    coefsPart6Formula k =
      (∼(modK k (Term.var (.inr (0 : Fin 1))) termZero) ⟹
        (termVp (Term.var (.inr (0 : Fin 1))) =' termOne)) := rfl

/-- Universal closure of `coefsPart6Formula k`. -/
def coefsPart6Sentence (k : ℕ) : L_BA.Sentence := (coefsPart6Formula k).alls

theorem coefsPart6Sentence_def (k : ℕ) : coefsPart6Sentence k = (coefsPart6Formula k).alls := rfl

/-- Syntactic formula for `(1 < d ∧ P_k(d)) → ∃^{P_k} d' (d = k d')`. -/
def coefsPart7Formula (k : ℕ) : L_BA.BoundedFormula Empty 1 :=
  (termOne.lt (Term.var (.inr (0 : Fin 1))) ⊓ pkFormula (Term.var (.inr (0 : Fin 1)))) ⟹
    ∃' (pkFormula (Term.var (.inr (1 : Fin 2))) ⊓
      (Term.var (.inr (0 : Fin 2)) =' termMulNat k (Term.var (.inr (1 : Fin 2)))))

theorem coefsPart7Formula_def (k : ℕ) :
    coefsPart7Formula k =
      ((termOne.lt (Term.var (.inr (0 : Fin 1))) ⊓ pkFormula (Term.var (.inr (0 : Fin 1)))) ⟹
        ∃' (pkFormula (Term.var (.inr (1 : Fin 2))) ⊓
          (Term.var (.inr (0 : Fin 2)) =' termMulNat k (Term.var (.inr (1 : Fin 2)))))) := rfl

/-- Universal closure of `coefsPart7Formula k`. -/
def coefsPart7Sentence (k : ℕ) : L_BA.Sentence := (coefsPart7Formula k).alls

theorem coefsPart7Sentence_def (k : ℕ) : coefsPart7Sentence k = (coefsPart7Formula k).alls := rfl

/-- Syntactic formula for `(x > 0 ∧ y > 0 ∧ V_k(x) ≤ V_k(y)) → V_k(x) ≤ V_k(x + y)`. -/
def coefsPart8Formula : L_BA.BoundedFormula Empty 2 :=
  (termZero.lt (Term.var (.inr (0 : Fin 2))) ⊓ termZero.lt (Term.var (.inr (1 : Fin 2))) ⊓
      (termVp (Term.var (.inr (0 : Fin 2)))).le (termVp (Term.var (.inr (1 : Fin 2))))) ⟹
    (termVp (Term.var (.inr (0 : Fin 2)))).le
      (termVp (termAdd (Term.var (.inr (0 : Fin 2))) (Term.var (.inr (1 : Fin 2)))))

theorem coefsPart8Formula_def :
    coefsPart8Formula =
      ((termZero.lt (Term.var (.inr (0 : Fin 2))) ⊓ termZero.lt (Term.var (.inr (1 : Fin 2))) ⊓
          (termVp (Term.var (.inr (0 : Fin 2)))).le (termVp (Term.var (.inr (1 : Fin 2))))) ⟹
        (termVp (Term.var (.inr (0 : Fin 2)))).le
          (termVp (termAdd (Term.var (.inr (0 : Fin 2))) (Term.var (.inr (1 : Fin 2)))))) := rfl

/-- Universal closure of `coefsPart8Formula`. -/
def coefsPart8Sentence : L_BA.Sentence := coefsPart8Formula.alls

theorem coefsPart8Sentence_def : coefsPart8Sentence = coefsPart8Formula.alls := rfl

/-- Conjunction of the universal closures of all eight expansion-coefficient statements. -/
noncomputable def coefsExpansionSentence (k : ℕ) : L_BA.Sentence :=
  coefsPart1Sentence ⊓ coefsPart2Sentence ⊓ coefsPart3Sentence k ⊓ coefsPart4Sentence ⊓
    coefsPart5Sentence k ⊓ coefsPart6Sentence k ⊓ coefsPart7Sentence k ⊓ coefsPart8Sentence

theorem coefsExpansionSentence_def (k : ℕ) :
    coefsExpansionSentence k =
      (coefsPart1Sentence ⊓ coefsPart2Sentence ⊓ coefsPart3Sentence k ⊓ coefsPart4Sentence ⊓
        coefsPart5Sentence k ⊓ coefsPart6Sentence k ⊓ coefsPart7Sentence k ⊓
        coefsPart8Sentence) := rfl

/-- Provability in `T_k_base k` of part (i) of the expansion-coefficient lemma. -/
theorem hilbertProves_coefsPart1_base (k : ℕ) :
    (T_k_base k).HilbertProves coefsPart1Formula := by
  refine hilbertProves_of_forall_models fun M _ _ _ xs ↦ ?_
  rw [coefsPart1Formula_def, realize_imp, realize_term_lt_mLt, realize_termZero,
    realize_pkFormula, realize_termVp, Term.realize_var, Sum.elim_inr]
  exact mVp_mPk_of_pos k M

/-- Provability in `T_k_base k` of part (ii) of the expansion-coefficient lemma. -/
theorem hilbertProves_coefsPart2_base (k : ℕ) :
    (T_k_base k).HilbertProves coefsPart2Formula := by
  refine hilbertProves_of_forall_models fun M _ _ _ xs ↦ ?_
  rw [coefsPart2Formula_def, realize_term_le_mLe, realize_termVp, Term.realize_var, Sum.elim_inr]
  exact mVp_le k M (xs 0)

/-- Provability in `T_k_base k` of part (iii) of the expansion-coefficient lemma. -/
theorem hilbertProves_coefsPart3_base (k : ℕ) :
    (T_k_base k).HilbertProves (coefsPart3Formula k) := by
  refine hilbertProves_of_forall_models fun M _ _ _ xs ↦ ?_
  rw [coefsPart3Formula_def, realize_imp, realize_term_lt_mLt, realize_termZero,
    realize_iSup, Term.realize_var, Sum.elim_inr]
  intro hx
  simpa only [realize_digitEq, realize_termVp, Term.realize_var, Sum.elim_inr] using
    mDigitEq_mVp_exists k M hx

/-- Provability in `T_k_base k` of part (iv) of the expansion-coefficient lemma. -/
theorem hilbertProves_coefsPart4_base (k : ℕ) :
    (T_k_base k).HilbertProves coefsPart4Formula := by
  refine hilbertProves_of_forall_models fun M _ _ _ xs ↦ ?_
  rw [coefsPart4Formula_def, realize_imp, realize_inf, realize_inf, realize_term_lt_mLt,
    realize_termZero, realize_pkFormula, realize_term_lt_mLt, realize_termVp,
    realize_digitEq, Term.realize_var, Sum.elim_inr]
  rintro ⟨⟨hx, hd⟩, hlt⟩
  exact mDigitEq_zero_of_lt_mVp k M hx hd hlt

/-- Provability in `T_k_base k` of part (v) of the expansion-coefficient lemma. -/
theorem hilbertProves_coefsPart5_base (k : ℕ) (a : Fin k) :
    (T_k_base k).HilbertProves (coefsPart5Formula k a) := by
  refine hilbertProves_of_forall_models fun M _ _ _ xs ↦ ?_
  rw [coefsPart5Formula_def, realize_iInf]
  rintro ⟨a', hne⟩
  rw [realize_imp, realize_inf, realize_not, realize_term_lt_mLt, realize_termZero,
    realize_digitEq, realize_digitEq, Term.realize_var, Term.realize_var, Sum.elim_inr,
    Sum.elim_inr]
  rintro ⟨hx, ha⟩
  exact mDigitEq_unique k M hne.symm hx ha

/-- Provability in `T_k_base k` of part (vi) of the expansion-coefficient lemma. -/
theorem hilbertProves_coefsPart6_base {k : ℕ} (hk : 2 ≤ k) :
    (T_k_base k).HilbertProves (coefsPart6Formula k) := by
  refine hilbertProves_of_forall_models fun M _ _ _ xs ↦ ?_
  rw [coefsPart6Formula_def, realize_imp, realize_not, realize_modK, realize_bdEqual,
    realize_termVp, realize_termZero, realize_termOne, Term.realize_var, Sum.elim_inr]
  exact mVp_eq_one_of_not_mModK_zero k M hk

/-- Provability in `T_k_base k` of part (vii) of the expansion-coefficient lemma. -/
theorem hilbertProves_coefsPart7_base {k : ℕ} (hk : 2 ≤ k) :
    (T_k_base k).HilbertProves (coefsPart7Formula k) := by
  refine hilbertProves_of_forall_models fun M _ _ _ xs ↦ ?_
  rw [coefsPart7Formula_def, realize_imp, realize_inf, realize_term_lt_mLt, realize_termOne,
    realize_pkFormula, realize_ex, Term.realize_var, Sum.elim_inr]
  rintro ⟨hd1, hd⟩
  obtain ⟨d', hd', heq⟩ := exists_mPk_mul_k_of_mOne_lt k M hk hd1 hd
  refine ⟨d', ?_⟩
  simp only [realize_inf, realize_pkFormula, realize_bdEqual, realize_termMulNat,
    Term.realize_var, Sum.elim_inr]
  have h0 : (Fin.snoc xs d' : Fin 2 → M) 0 = xs 0 := by simp [Fin.snoc]
  have h1 : (Fin.snoc xs d' : Fin 2 → M) 1 = d' := by simp [Fin.snoc]
  rw [h0, h1]
  exact ⟨hd', heq⟩

/-- Provability in `T_k_base k` of part (viii) of the expansion-coefficient lemma. -/
theorem hilbertProves_coefsPart8_base {k : ℕ} (hk : 2 ≤ k) :
    (T_k_base k).HilbertProves coefsPart8Formula := by
  refine hilbertProves_of_forall_models fun M _ _ _ xs ↦ ?_
  rw [coefsPart8Formula_def, realize_imp, realize_inf, realize_inf, realize_term_lt_mLt,
    realize_term_lt_mLt, realize_term_le_mLe, realize_term_le_mLe, realize_termZero,
    realize_termVp, realize_termVp, realize_termVp, realize_termAdd,
    Term.realize_var, Term.realize_var, Sum.elim_inr, Sum.elim_inr]
  rintro ⟨⟨hx, hy⟩, hle⟩
  exact mVp_le_mVp_add k M hk hx hy hle

/-- Full 8-part expansion-coefficient lemma proved syntactically in `T_k_base k`. -/
theorem lemma_for_coefs_in_expansion_base {k : ℕ} (hk : 2 ≤ k) :
    (T_k_base k).HilbertProves (coefsExpansionSentence k) := by
  rw [coefsExpansionSentence_def]
  have h1 : (T_k_base k).HilbertProves coefsPart1Sentence :=
    .gen (hilbertProves_coefsPart1_base k)
  have h2 : (T_k_base k).HilbertProves coefsPart2Sentence :=
    .gen (hilbertProves_coefsPart2_base k)
  have h3 : (T_k_base k).HilbertProves (coefsPart3Sentence k) :=
    .gen (hilbertProves_coefsPart3_base k)
  have h4 : (T_k_base k).HilbertProves coefsPart4Sentence :=
    .gen (.gen (hilbertProves_coefsPart4_base k))
  have h5 : (T_k_base k).HilbertProves (coefsPart5Sentence k) := by
    refine hilbertProves_of_forall_models fun M _ _ _ xs ↦ ?_
    rw [coefsPart5Sentence_def, realize_iInf]
    intro a
    have hv : (Empty.elim : Empty → M) = default := Subsingleton.elim _ _
    have hxs : xs = default := Subsingleton.elim _ _
    rw [hv, hxs]
    change M ⊨ (coefsPart5Formula k a).alls
    rw [Sentence.realize_alls]
    intro ys
    exact (hilbertProves_coefsPart5_base k a).sound M ys
  have h6 : (T_k_base k).HilbertProves (coefsPart6Sentence k) :=
    .gen (hilbertProves_coefsPart6_base hk)
  have h7 : (T_k_base k).HilbertProves (coefsPart7Sentence k) :=
    .gen (hilbertProves_coefsPart7_base hk)
  have h8 : (T_k_base k).HilbertProves coefsPart8Sentence :=
    .gen (.gen (hilbertProves_coefsPart8_base hk))
  exact .and_intro (.and_intro (.and_intro (.and_intro (.and_intro (.and_intro
    (.and_intro h1 h2) h3) h4) h5) h6) h7) h8

/-- Provability in `T_k k` of part (i) of the expansion-coefficient lemma. -/
theorem hilbertProves_coefsPart1 (k : ℕ) : (T_k k).HilbertProves coefsPart1Formula :=
  (hilbertProves_coefsPart1_base k).mono (T_k_base_subset_T_k k)

/-- Provability in `T_k k` of part (ii) of the expansion-coefficient lemma. -/
theorem hilbertProves_coefsPart2 (k : ℕ) : (T_k k).HilbertProves coefsPart2Formula :=
  (hilbertProves_coefsPart2_base k).mono (T_k_base_subset_T_k k)

/-- Provability in `T_k k` of part (iii) of the expansion-coefficient lemma. -/
theorem hilbertProves_coefsPart3 (k : ℕ) : (T_k k).HilbertProves (coefsPart3Formula k) :=
  (hilbertProves_coefsPart3_base k).mono (T_k_base_subset_T_k k)

/-- Provability in `T_k k` of part (iv) of the expansion-coefficient lemma. -/
theorem hilbertProves_coefsPart4 (k : ℕ) : (T_k k).HilbertProves coefsPart4Formula :=
  (hilbertProves_coefsPart4_base k).mono (T_k_base_subset_T_k k)

/-- Provability in `T_k k` of part (v) of the expansion-coefficient lemma. -/
theorem hilbertProves_coefsPart5 (k : ℕ) (a : Fin k) :
    (T_k k).HilbertProves (coefsPart5Formula k a) :=
  (hilbertProves_coefsPart5_base k a).mono (T_k_base_subset_T_k k)

/-- Provability in `T_k k` of part (vi) of the expansion-coefficient lemma. -/
theorem hilbertProves_coefsPart6 {k : ℕ} (hk : 2 ≤ k) :
    (T_k k).HilbertProves (coefsPart6Formula k) :=
  (hilbertProves_coefsPart6_base hk).mono (T_k_base_subset_T_k k)

/-- Provability in `T_k k` of part (vii) of the expansion-coefficient lemma. -/
theorem hilbertProves_coefsPart7 {k : ℕ} (hk : 2 ≤ k) :
    (T_k k).HilbertProves (coefsPart7Formula k) :=
  (hilbertProves_coefsPart7_base hk).mono (T_k_base_subset_T_k k)

/-- Provability in `T_k k` of part (viii) of the expansion-coefficient lemma. -/
theorem hilbertProves_coefsPart8 {k : ℕ} (hk : 2 ≤ k) :
    (T_k k).HilbertProves coefsPart8Formula :=
  (hilbertProves_coefsPart8_base hk).mono (T_k_base_subset_T_k k)

/-- Full 8-part expansion-coefficient lemma lifted syntactically to `T_k k`. -/
theorem lemma_for_coefs_in_expansion {k : ℕ} (hk : 2 ≤ k) :
    (T_k k).HilbertProves (coefsExpansionSentence k) :=
  (lemma_for_coefs_in_expansion_base hk).mono (T_k_base_subset_T_k k)

/-- Full 8-part expansion-coefficient lemma lifted syntactically to `T_k_ind k`. -/
theorem lemma_for_coefs_in_expansion_ind {k : ℕ} (hk : 2 ≤ k) :
    (T_k_ind k).HilbertProves (coefsExpansionSentence k) :=
  (lemma_for_coefs_in_expansion_base hk).mono (T_k_base_subset_T_k_ind k)

end CoefsSyntactic

/-! ### 3. Least-Element Principle, Induction on `P_k`, and `T_k_ind`-to-`T_k` Bridge -/

section LeastElementAndInduction

/-- Least-element principle on `P_k` for $\Delta_0$-formulas in any model `M ⊨ T_k k`. -/
theorem mLeastElement (k : ℕ) (M : Type*) [L_BA.Structure M] [M ⊨ T_k k] (hk : 2 ≤ k)
    {n : ℕ} (φ : L_BA.BoundedFormula Empty (n + 1)) (hφ : IsDelta0 φ) (ys : Fin n → M)
    (hex : ∃ d : M, mPk M d ∧ φ.Realize Empty.elim (Fin.snoc ys d)) :
    ∃ d₀ : M, mPk M d₀ ∧ φ.Realize Empty.elim (Fin.snoc ys d₀) ∧
      ∀ d' : M, mLt M d' d₀ → mPk M d' → ¬ φ.Realize Empty.elim (Fin.snoc ys d') := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k k M
  obtain ⟨d, hd, hφd⟩ := hex
  have hkd_pk : mPk M (mMulNat M k d) := mPk_mul_k k M hk hd
  have hd_lt_kd : mLt M d (mMulNat M k d) := mLt_mul_k k M hk hd.1
  obtain ⟨x, _, hxall⟩ := mCompSchema k M φ hφ ys hkd_pk
  have hxd_1 : mDigitEq M x d 1 := by
    rcases hxall d hd_lt_kd hd with ⟨h1, _⟩ | ⟨_, hnot⟩
    · exact h1
    · exact absurd hφd hnot
  have hx_ne : x ≠ mZero M := by
    intro hx0
    rw [mDigitEq_def] at hxd_1
    obtain ⟨_, y, _, z, _, heq, _⟩ := hxd_1
    rw [hx0, mMulNat_one k M] at heq
    have h1 := ((mAdd_eq_zero_iff k M).mp heq.symm).1
    have h2 := ((mAdd_eq_zero_iff k M).mp h1).2
    exact (mZero_lt_iff_ne_zero k M d).mp hd.1 h2
  have hx_pos : mLt M (mZero M) x := (mZero_lt_iff_ne_zero k M x).mpr hx_ne
  let d₀ := mVp M x
  have hd₀_pk : mPk M d₀ := mVp_mPk_of_pos k M hx_pos
  have hd₀_lt_kd : mLt M d₀ (mMulNat M k d) :=
    mLt_of_mLe_of_mLt k M (mVp_le k M x) (by assumption)
  obtain ⟨a, ha⟩ := mDigitEq_mVp_exists k M hx_pos
  have ha_lt_k : a.1 + 1 < k := by omega
  have hφd₀ : φ.Realize Empty.elim (Fin.snoc ys d₀) := by
    rcases hxall d₀ hd₀_lt_kd hd₀_pk with ⟨_, hφ⟩ | ⟨h0, _⟩
    · exact hφ
    · exfalso
      have hne : (⟨a.1 + 1, ha_lt_k⟩ : Fin k) ≠ ⟨0, by omega⟩ := by
        intro heq; exact Nat.succ_ne_zero a.1 (congrArg Fin.val heq)
      exact mDigitEq_unique k M hne hx_pos ha h0
  refine ⟨d₀, hd₀_pk, hφd₀, fun d' hd'lt hd'pk hφd' ↦ ?_⟩
  have hxd'_0 : mDigitEq M x d' 0 := mDigitEq_zero_of_lt_mVp k M hx_pos hd'pk hd'lt
  have hd'_lt_kd : mLt M d' (mMulNat M k d) := mLt_trans k M hd'lt hd₀_lt_kd
  rcases hxall d' hd'_lt_kd hd'pk with ⟨h1, _⟩ | ⟨_, hnot⟩
  · have hne : (⟨1, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ := by
      intro heq; exact Nat.one_ne_zero (congrArg Fin.val heq)
    exact mDigitEq_unique k M hne hx_pos h1 hxd'_0
  · exact hnot hφd'

/-- Least-element axiom sentence on `P_k` for a $\Delta_0$-formula `φ(y_0, ..., y_{n-1}, d)`. -/
def leastElementAx {n : ℕ} (φ : L_BA.BoundedFormula Empty (n + 1)) : L_BA.Sentence :=
  ((∃' (pkFormula &(Fin.last n) ⊓ φ)) ⟹
    ∃' (pkFormula &(Fin.last n) ⊓
      (φ ⊓ bdAllLt' &(Fin.last n)
        (pkFormula &(Fin.last (n + 1)) ⟹
          ∼(φ.substBound (Fin.snoc (fun i : Fin n ↦ &(Fin.castSucc (Fin.castSucc i)))
            &(Fin.last (n + 1)))))))).alls

theorem leastElementAx_def {n : ℕ} (φ : L_BA.BoundedFormula Empty (n + 1)) :
    leastElementAx φ =
      ((∃' (pkFormula &(Fin.last n) ⊓ φ)) ⟹
        ∃' (pkFormula &(Fin.last n) ⊓
          (φ ⊓ bdAllLt' &(Fin.last n)
            (pkFormula &(Fin.last (n + 1)) ⟹
              ∼(φ.substBound (Fin.snoc (fun i : Fin n ↦ &(Fin.castSucc (Fin.castSucc i)))
                &(Fin.last (n + 1)))))))).alls := rfl

/-- Semantic characterization of `leastElementAx φ`. -/
theorem realize_leastElementAx {M : Type*} [L_BA.Structure M] {n : ℕ}
    (φ : L_BA.BoundedFormula Empty (n + 1)) :
    M ⊨ leastElementAx φ ↔
      ∀ ys : Fin n → M,
        (∃ d : M, mPk M d ∧ φ.Realize Empty.elim (Fin.snoc ys d)) →
        ∃ d₀ : M, mPk M d₀ ∧ φ.Realize Empty.elim (Fin.snoc ys d₀) ∧
          ∀ d' : M, mLt M d' d₀ → mPk M d' → ¬ φ.Realize Empty.elim (Fin.snoc ys d') := by
  rw [leastElementAx_def, Sentence.realize_alls]
  refine forall_congr' fun ys ↦ ?_
  simp only [realize_imp, realize_ex, realize_inf, realize_pkFormula, realize_bdAllLt'_mLt,
    realize_not, realize_substBound, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last]
  refine imp_congr Iff.rfl (exists_congr fun d₀ ↦ and_congr Iff.rfl (and_congr Iff.rfl ?_))
  refine forall_congr' fun d' ↦ imp_congr Iff.rfl (imp_congr Iff.rfl ?_)
  have hvec : (fun r : Fin (n + 1) ↦ Term.realize
      (Sum.elim Empty.elim (Fin.snoc (Fin.snoc ys d₀) d'))
      (@Fin.snoc n (fun _ ↦ L_BA.Term (Empty ⊕ Fin (n + 2)))
        (fun i : Fin n ↦ Term.var (Sum.inr i.castSucc.castSucc))
        (Term.var (Sum.inr (Fin.last (n + 1)))) r)) =
      Fin.snoc ys d' := by
    funext r
    refine Fin.lastCases (by simp) (fun i ↦ by simp) r
  rw [hvec]

/-- Least-element scheme on `P_k` for $\Delta_0$-formulas in `T_k k`. -/
theorem least_element_scheme {k : ℕ} (hk : 2 ≤ k) {n : ℕ}
    (φ : L_BA.BoundedFormula Empty (n + 1)) (hφ : IsDelta0 φ) :
    (T_k k).HilbertProves (leastElementAx φ) := by
  refine hilbertProves_of_forall_models fun M _ _ _ xs ↦ ?_
  have hv : (Empty.elim : Empty → M) = default := Subsingleton.elim _ _
  have hxs : xs = default := Subsingleton.elim _ _
  rw [hv, hxs]
  change M ⊨ leastElementAx φ
  rw [realize_leastElementAx]
  exact mLeastElement k M hk φ hφ

/-- Induction on `P_k` for $\Delta_0$-formulas holds in every model of `T_k k` (`2 ≤ k`). -/
theorem mInd_of_T_k (k : ℕ) (M : Type*) [L_BA.Structure M] [M ⊨ T_k k] (hk : 2 ≤ k)
    {n : ℕ} (φ : L_BA.BoundedFormula Empty (n + 1)) (hφ : IsDelta0 φ) (ys : Fin n → M)
    (hbase : φ.Realize Empty.elim (Fin.snoc ys (mOne M)))
    (hstep : ∀ d : M, mPk M d → φ.Realize Empty.elim (Fin.snoc ys d) →
      φ.Realize Empty.elim (Fin.snoc ys (mMulNat M k d))) :
    ∀ d : M, mPk M d → φ.Realize Empty.elim (Fin.snoc ys d) := by
  have _ : M ⊨ T_k_base k := model_T_k_base_of_T_k k M
  intro d hd
  by_contra hnot
  obtain ⟨d₀, hd₀_pk, hnot₀, hmin⟩ :=
    mLeastElement k M hk (∼φ) (isDelta0_not hφ) ys ⟨d, hd, hnot⟩
  have h1_le_d₀ : mLe M (mOne M) d₀ := mOne_le_of_pos k M hd₀_pk.1
  rcases mLt_or_eq_of_mLe k M h1_le_d₀ with h1_lt_d₀ | h1_eq_d₀
  · obtain ⟨d', hd'_pk, hd₀_eq⟩ := exists_mPk_mul_k_of_mOne_lt k M hk h1_lt_d₀ hd₀_pk
    have hd'_lt_d₀ : mLt M d' d₀ := hd₀_eq ▸ mLt_mul_k k M hk hd'_pk.1
    have hφd' : φ.Realize Empty.elim (Fin.snoc ys d') := by
      have hnn := hmin d' hd'_lt_d₀ hd'_pk
      rw [realize_not, not_not] at hnn
      exact hnn
    exact hnot₀ (hd₀_eq ▸ hstep d' hd'_pk hφd')
  · exact hnot₀ (h1_eq_d₀ ▸ hbase)

/-- Induction scheme on `P_k` for $\Delta_0$-formulas is provable in `T_k k` (`2 ≤ k`). -/
theorem induction_scheme {k : ℕ} (hk : 2 ≤ k) {n : ℕ}
    (φ : L_BA.BoundedFormula Empty (n + 1)) (hφ : IsDelta0 φ) :
    (T_k k).HilbertProves (indAx k φ) := by
  refine hilbertProves_of_forall_models fun M _ _ _ xs ↦ ?_
  have hv : (Empty.elim : Empty → M) = default := Subsingleton.elim _ _
  have hxs : xs = default := Subsingleton.elim _ _
  rw [hv, hxs]
  change M ⊨ indAx k φ
  rw [realize_indAx]
  intro ys ⟨hbase, hstep⟩
  exact mInd_of_T_k k M hk φ hφ ys hbase hstep

/-- Every model of `T_k k` models `T_k_ind k` when `2 ≤ k`. -/
theorem models_T_k_ind_of_models_T_k {k : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k k] : M ⊨ T_k_ind k := by
  rw [T_k_ind_def, Theory.model_union_iff]
  refine ⟨model_T_k_base_of_T_k k M, (Theory.model_iff _).mpr ?_⟩
  rintro σ ⟨n, φ, hφ, rfl⟩
  rw [realize_indAx]
  intro ys ⟨hbase, hstep⟩
  exact mInd_of_T_k k M hk φ hφ ys hbase hstep

/-- Every formula provable in `T_k_ind k` is provable in `T_k k` when `2 ≤ k`. -/
theorem hilbertProves_T_k_of_T_k_ind {k : ℕ} (hk : 2 ≤ k) {n : ℕ}
    {φ : L_BA.BoundedFormula Empty n} (h : (T_k_ind k).HilbertProves φ) :
    (T_k k).HilbertProves φ := by
  induction h with
  | ax hσ =>
    rw [mem_T_k_ind_iff] at hσ
    rcases hσ with hbase | ⟨m, ψ, hψ, rfl⟩
    · exact .ax (T_k_base_subset_T_k k hbase)
    · exact induction_scheme hk ψ hψ
  | logicAx hlog => exact .logicAx hlog
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | gen _ ih => exact .gen ih
  | weaken _ ih => exact .weaken ih

end LeastElementAndInduction

end Papers.arxiv_2605_28408
