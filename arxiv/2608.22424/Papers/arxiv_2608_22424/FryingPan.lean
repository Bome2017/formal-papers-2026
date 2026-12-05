module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Patrick Cégielski and Irène Guessarian,
"Preorder Preservation versus Congruence Preservation", arXiv:2608.22424 (v1),
https://arxiv.org/abs/2608.22424. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2608_22424.Signatures

import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Congruences on $\mathbb{N}$, Frying Pan Monoids and Semirings, and Preorder Preservation

Formalization of Sections 4.1–4.4 (`\label{s frying pan}`, lines 1488–1880) of Patrick Cégielski
and Irène Guessarian, *Preorder Preservation versus Congruence Preservation*, `arXiv:2608.22424v1`,
under standard Lean axioms.

## Source correspondence

- Lemma `\label{folk0}` (lines 1497–1505): `fryingPanRel`, `fryingPanCongSucc`,
  `fryingPanCongAdd`, `succLanguage_congruence_eq_bot_or_fryingPan`,
  `addLanguage_congruence_eq_bot_or_fryingPan`, `nat_card_fryingPanCong_quotient`.
- Corollary `\label{+CPimpliesXCPN}` (lines 1527–1542): `congruenceSuccEquivAdd`,
  `congruenceAddEquivAddMul`, `congruenceSuccEquivAddMul`,
  `isUnaryCongPreserving_addMulLanguage_nat_iff`, `isUnaryCongPreserving_addLanguage_nat_iff_succ`,
  `isCongPreserving_addMulLanguage_nat_iff`, `isCongPreserving_addLanguage_nat_iff_succ`,
  `isRecognizable_addMulLanguage_nat_iff`, `isRecognizable_addLanguage_nat_iff_succ`.
- Remark `\label{r:morphimes+x}` (lines 1546–1551): `homothetyAddHom`, `homothetyAddMonoidHom`,
  `not_exists_mulLanguage_hom_homothety`, `not_exists_addMulLanguage_hom_homothety`.
- Definition `\label{def:finite monogenic monoids}`, Definition `\label{def:semiring}`, Lemma
  `\label{l:finite monogenic monoids}`, and Example `\label{l:varphi ak morphism semiring}`
  (lines 1558–1687): `fryingPanClamp`, `FryingPan`, `fryingPanMap`, `fryingPanSucc`,
  `fryingPanRingHom`, `fryingPanSuccHom`, `fryingPanAddHom`, `fryingPanAddMulHom`,
  `IsMonogenicAddMonoid`, `isMonogenicAddMonoid_fryingPan`, `exists_addEquiv_fryingPan`,
  `exists_addEquiv_fryingPan_comp`, `instCommSemiringFryingPan`.
- Theorem `\label{thm:CPsurN}` and Remark `\label{exCPnonsurlineaire}` (lines 1693–1754):
  `isUnaryCongPreserving_addLanguage_nat_iff`, `isCongPreserving_addLanguage_nat_iff`,
  `nonOverlinearDivMap`, `exists_dvd_not_isUnaryCongPreserving_addLanguage`.
- Proposition `\label{p:cp non monotone}`, Lemma `\label{l:cp and spp on N}`, and Theorem
  `\label{prop:miracle}` (lines 1770–1880):
  `exists_not_monotone_isUnaryCongPreserving_addLanguage`, `posStepSubmonoid`,
  `negStepSubmonoid`, `posStepSubmonoid_mono`, `negStepSubmonoid_mono`,
  `isUnaryStablePreorderPreserving_addLanguage_nat_iff`,
  `isUnaryStablePreorderPreserving_addMulLanguage_nat_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_22424

open FirstOrder FirstOrder.Language

/-! ### Section 4.1: Congruences on $\langle \mathbb{N}; \mathrm{Suc} \rangle$,
$\langle \mathbb{N}; + \rangle$, and $\langle \mathbb{N}; +, \times \rangle$ -/

section CongruencesOnNat

/-- The frying-pan equivalence relation $\sim_{a,k}$ on `ℕ` (`a : ℕ`, `k : ℕ+`):
`x ~_{a,k} y` iff `x = y` or (`a ≤ x`, `a ≤ y`, and `x ≡ y [MOD k]`). -/
def fryingPanRel (a : ℕ) (k : ℕ+) (x y : ℕ) : Prop :=
  x = y ∨ (a ≤ x ∧ a ≤ y ∧ x ≡ y [MOD k])

theorem fryingPanRel_def (a : ℕ) (k : ℕ+) (x y : ℕ) :
    fryingPanRel a k x y = (x = y ∨ (a ≤ x ∧ a ≤ y ∧ x ≡ y [MOD k])) := by rfl

@[simp, grind =] theorem fryingPanRel_iff {a : ℕ} {k : ℕ+} {x y : ℕ} :
    fryingPanRel a k x y ↔ x = y ∨ (a ≤ x ∧ a ≤ y ∧ x ≡ y [MOD k]) := by rfl

/-- `fryingPanRel a k` is an equivalence relation on `ℕ`. -/
theorem equivalence_fryingPanRel (a : ℕ) (k : ℕ+) : Equivalence (fryingPanRel a k) where
  refl x := Or.inl rfl
  symm := by rintro x y (rfl | ⟨hx, hy, hm⟩); exacts [Or.inl rfl, Or.inr ⟨hy, hx, hm.symm⟩]
  trans := by
    rintro x y z (rfl | ⟨hx, hy, hxy⟩) h₂
    · exact h₂
    · rcases h₂ with rfl | ⟨_, hz, hyz⟩
      exacts [Or.inr ⟨hx, hy, hxy⟩, Or.inr ⟨hx, hz, hxy.trans hyz⟩]

/-- `fryingPanRel a k` is compatible with `Nat.succ` on `ℕ`. -/
theorem isAlgStable_succLanguage_fryingPanRel (a : ℕ) (k : ℕ+) :
    IsAlgStable succLanguage (fryingPanRel a k) := by
  rw [isAlgStable_iff]; intro _ f x y h; cases f
  simp only [succLanguage_funMap_op]
  rcases h 0 with hxy | ⟨hx, hy, hm⟩
  · exact Or.inl (by rw [hxy])
  · exact Or.inr ⟨Nat.le_trans hx (Nat.le_succ _), Nat.le_trans hy (Nat.le_succ _), hm.add_right 1⟩

/-- `fryingPanRel a k` is compatible with addition on `ℕ`. -/
theorem isAlgStable_addLanguage_fryingPanRel (a : ℕ) (k : ℕ+) :
    IsAlgStable addLanguage (fryingPanRel a k) := by
  rw [isAlgStable_iff]; intro _ f x y h; cases f; simp only [addLanguage_funMap_add]
  rcases h 0 with h0 | ⟨hx0, hy0, hm0⟩ <;> rcases h 1 with h1 | ⟨hx1, hy1, hm1⟩
  · exact Or.inl (by rw [h0, h1])
  · exact Or.inr ⟨le_trans hx1 (Nat.le_add_left _ _), le_trans hy1 (Nat.le_add_left _ _),
      h0 ▸ hm1.add_left (x 0)⟩
  · exact Or.inr ⟨le_trans hx0 (Nat.le_add_right _ _), le_trans hy0 (Nat.le_add_right _ _),
      h1 ▸ hm0.add_right (x 1)⟩
  · exact Or.inr ⟨le_trans hx0 (Nat.le_add_right _ _), le_trans hy0 (Nat.le_add_right _ _),
      hm0.add hm1⟩

/-- `fryingPanRel a k` is compatible with both addition and multiplication on `ℕ`. -/
theorem isAlgStable_addMulLanguage_fryingPanRel (a : ℕ) (k : ℕ+) :
    IsAlgStable addMulLanguage (fryingPanRel a k) := by
  rw [isAlgStable_iff]; intro _ f x y h
  cases f with
  | add =>
    have hadd := isAlgStable_iff.mp (isAlgStable_addLanguage_fryingPanRel a k) AddOpFunc.add h
    simpa only [addLanguage_funMap_add, addMulLanguage_funMap_add] using hadd
  | mul =>
    simp only [addMulLanguage_funMap_mul]
    rcases h 0 with h0 | ⟨hx0, hy0, hm0⟩ <;> rcases h 1 with h1 | ⟨hx1, hy1, hm1⟩
    · exact Or.inl (by rw [h0, h1])
    · rcases Nat.eq_zero_or_pos (x 0) with hx00 | hx0p
      · exact Or.inl (by rw [← h0, hx00, zero_mul, zero_mul])
      · exact Or.inr ⟨le_trans hx1 (Nat.le_mul_of_pos_left _ hx0p),
          h0 ▸ le_trans hy1 (Nat.le_mul_of_pos_left _ hx0p), h0 ▸ hm1.mul_left (x 0)⟩
    · rcases Nat.eq_zero_or_pos (x 1) with hx10 | hx1p
      · exact Or.inl (by rw [← h1, hx10, mul_zero, mul_zero])
      · exact Or.inr ⟨le_trans hx0 (Nat.le_mul_of_pos_right _ hx1p),
          h1 ▸ le_trans hy0 (Nat.le_mul_of_pos_right _ hx1p), h1 ▸ hm0.mul_right (x 1)⟩
    · rcases Nat.eq_zero_or_pos a with rfl | hap
      · exact Or.inr ⟨Nat.zero_le _, Nat.zero_le _, hm0.mul hm1⟩
      · exact Or.inr ⟨le_trans hx0 (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le hap hx1)),
          le_trans hy0 (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le hap hy1)), hm0.mul hm1⟩

/-- The frying-pan congruence $\sim_{a,k}$ as a `succLanguage.Congruence ℕ`. -/
def fryingPanCongSucc (a : ℕ) (k : ℕ+) : succLanguage.Congruence ℕ :=
  congruenceOfEquivStable (equivalence_fryingPanRel a k) (isAlgStable_succLanguage_fryingPanRel a k)

@[simp, grind =] theorem fryingPanCongSucc_rel {a : ℕ} {k : ℕ+} {x y : ℕ} :
    fryingPanCongSucc a k x y ↔ fryingPanRel a k x y := by
  rw [fryingPanCongSucc, congruenceOfEquivStable_rel]

/-- The frying-pan congruence $\sim_{a,k}$ as an `addLanguage.Congruence ℕ`. -/
def fryingPanCongAdd (a : ℕ) (k : ℕ+) : addLanguage.Congruence ℕ :=
  congruenceOfEquivStable (equivalence_fryingPanRel a k) (isAlgStable_addLanguage_fryingPanRel a k)

@[simp, grind =] theorem fryingPanCongAdd_rel {a : ℕ} {k : ℕ+} {x y : ℕ} :
    fryingPanCongAdd a k x y ↔ fryingPanRel a k x y := by
  rw [fryingPanCongAdd, congruenceOfEquivStable_rel]

/-- The frying-pan congruence $\sim_{a,k}$ as an `addMulLanguage.Congruence ℕ`. -/
def fryingPanCongAddMul (a : ℕ) (k : ℕ+) : addMulLanguage.Congruence ℕ :=
  congruenceOfEquivStable (equivalence_fryingPanRel a k)
    (isAlgStable_addMulLanguage_fryingPanRel a k)

@[simp, grind =] theorem fryingPanCongAddMul_rel {a : ℕ} {k : ℕ+} {x y : ℕ} :
    fryingPanCongAddMul a k x y ↔ fryingPanRel a k x y := by
  rw [fryingPanCongAddMul, congruenceOfEquivStable_rel]

private theorem fryingPanRel_step (a : ℕ) (k : ℕ+) :
    fryingPanRel a k a (a + k) ∧ a ≠ a + k := by
  have hk : 0 < (k : ℕ) := k.pos
  exact ⟨Or.inr ⟨le_rfl, Nat.le_add_right _ _, by simp [Nat.ModEq]⟩, by omega⟩

theorem fryingPanCongSucc_ne_bot (a : ℕ) (k : ℕ+) : fryingPanCongSucc a k ≠ ⊥ := fun h ↦
  (fryingPanRel_step a k).2 (Congruence.bot_rel.mp (h ▸ fryingPanCongSucc_rel.mpr
    (fryingPanRel_step a k).1))

theorem fryingPanCongAdd_ne_bot (a : ℕ) (k : ℕ+) : fryingPanCongAdd a k ≠ ⊥ := fun h ↦
  (fryingPanRel_step a k).2 (Congruence.bot_rel.mp (h ▸ fryingPanCongAdd_rel.mpr
    (fryingPanRel_step a k).1))

theorem fryingPanCongAddMul_ne_bot (a : ℕ) (k : ℕ+) : fryingPanCongAddMul a k ≠ ⊥ := fun h ↦
  (fryingPanRel_step a k).2 (Congruence.bot_rel.mp (h ▸ fryingPanCongAddMul_rel.mpr
    (fryingPanRel_step a k).1))

private theorem succCong_add_right (c : succLanguage.Congruence ℕ) {x y : ℕ}
    (h : c x y) (n : ℕ) : c (x + n) (y + n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have hstep := c.fun_equiv SuccFunc.op (x := ![x + n]) (y := ![y + n]) fun i ↦ by
      fin_cases i; exact ih
    simpa only [succLanguage_funMap_op, Matrix.cons_val_zero, Nat.succ_eq_add_one,
      Nat.add_assoc] using hstep

private theorem succCong_add_mul_right (c : succLanguage.Congruence ℕ) {a k : ℕ}
    (h : c a (a + k)) (j q : ℕ) : c (a + j) (a + j + q * k) := by
  induction q with
  | zero => simpa using c.refl (a + j)
  | succ q ih =>
    have hstep := succCong_add_right c h (j + q * k)
    have h1 : a + (j + q * k) = a + j + q * k := by ring
    have h2 : a + k + (j + q * k) = a + j + (q + 1) * k := by ring
    rw [h1, h2] at hstep
    exact c.trans ih hstep

private theorem add_modEq_self_iff_dvd {x d k : ℕ} :
    x ≡ x + d [MOD k] ↔ ∃ q : ℕ, d = q * k := by
  constructor
  · intro h
    have h0 : 0 ≡ d [MOD k] := Nat.ModEq.add_left_cancel' x (by simpa using h)
    have hd : d % k = 0 := by have : 0 % k = d % k := h0; simpa using this.symm
    refine ⟨d / k, ?_⟩
    have hdiv := Nat.div_add_mod d k; rw [hd, add_zero, mul_comm] at hdiv; exact hdiv.symm
  · rintro ⟨q, rfl⟩; exact (Nat.add_mul_mod_self_right x q k).symm

/-- Every congruence on $\langle \mathbb{N}; \mathrm{Suc} \rangle$ is either `⊥` or
`fryingPanCongSucc a k` for some `a : ℕ` and `k : ℕ+` (Lemma `\label{folk0}`). -/
theorem succLanguage_congruence_eq_bot_or_fryingPan (c : succLanguage.Congruence ℕ) :
    c = ⊥ ∨ ∃ (a : ℕ) (k : ℕ+), c = fryingPanCongSucc a k := by
  classical
  by_cases hbot : c = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ a : ℕ, ∃ k : ℕ, 0 < k ∧ c a (a + k) := by
      by_contra hnone; apply hbot; ext x y; simp only [Congruence.bot_rel]
      refine ⟨fun hxy ↦ ?_, fun h ↦ h ▸ c.refl x⟩
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact False.elim (hnone ⟨x, y - x, Nat.sub_pos_of_lt hlt,
          by rwa [Nat.add_sub_of_le (le_of_lt hlt)]⟩)
      · rfl
      · exact False.elim (hnone ⟨y, x - y, Nat.sub_pos_of_lt hgt,
          by rw [Nat.add_sub_of_le (le_of_lt hgt)]; exact c.symm hxy⟩)
    let a : ℕ := Nat.find hex
    have ha_spec : ∃ k : ℕ, 0 < k ∧ c a (a + k) := Nat.find_spec hex
    let k0 : ℕ := Nat.find ha_spec
    have hk0_pos : 0 < k0 := (Nat.find_spec ha_spec).1
    have hcak : c a (a + k0) := (Nat.find_spec ha_spec).2
    let k : ℕ+ := ⟨k0, hk0_pos⟩
    have hbwd : ∀ x y : ℕ, fryingPanRel a k x y → c x y := by
      have aux : ∀ x y : ℕ, x ≤ y → fryingPanRel a k x y → c x y := by
        rintro x y hxy (rfl | ⟨hx, _, hmod⟩)
        · exact c.refl x
        · have hmod' : x ≡ x + (y - x) [MOD k0] := by rwa [Nat.add_sub_of_le hxy]
          obtain ⟨q, hq⟩ := add_modEq_self_iff_dvd.mp hmod'
          have hc' := succCong_add_mul_right c hcak (x - a) q
          have hx_eq : a + (x - a) = x := Nat.add_sub_of_le hx
          rw [hx_eq] at hc'
          have hy_eq : x + q * k0 = y := by omega
          rwa [hy_eq] at hc'
      intro x y hr; rcases le_total x y with hxy | hyx
      exacts [aux x y hxy hr, c.symm (aux y x hyx ((equivalence_fryingPanRel a k).symm hr))]
    have hfwd : ∀ x y : ℕ, x ≤ y → c x y → fryingPanRel a k x y := by
      intro x y hxy h
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact Or.inl rfl
      · have hax : a ≤ x := by
          by_contra hxlt
          exact Nat.find_min hex (Nat.lt_of_not_ge hxlt)
            ⟨y - x, Nat.sub_pos_of_lt hlt, by rwa [Nat.add_sub_of_le hxy]⟩
        have hay : a ≤ y := le_trans hax hxy
        let rx := (x - a) % k0; let ry := (y - a) % k0
        have hrx_lt : rx < k0 := Nat.mod_lt _ hk0_pos
        have hry_lt : ry < k0 := Nat.mod_lt _ hk0_pos
        have hrx_mod : a + rx ≡ x [MOD k0] := by
          have := Nat.ModEq.add_left a (Nat.mod_modEq (x - a) k0)
          rwa [Nat.add_sub_of_le hax] at this
        have hry_mod : y ≡ a + ry [MOD k0] := by
          have := (Nat.ModEq.add_left a (Nat.mod_modEq (y - a) k0)).symm
          rwa [Nat.add_sub_of_le hay] at this
        have hcrxy : c (a + rx) (a + ry) :=
          c.trans (hbwd _ _ (Or.inr ⟨Nat.le_add_right _ _, hax, hrx_mod⟩))
            (c.trans h (hbwd _ _ (Or.inr ⟨hay, Nat.le_add_right _ _, hry_mod⟩)))
        by_cases hr_eq : rx = ry
        · exact Or.inr ⟨hax, hay, hrx_mod.symm.trans (hr_eq ▸ hry_mod.symm)⟩
        · exfalso
          have hcontra : ∀ u v : ℕ, u < v → v < k0 → c (a + u) (a + v) → False := by
            intro u v huv hvk hcuv
            have hc_shift := succCong_add_right c hcuv (k0 - v)
            have hj_eq : a + v + (k0 - v) = a + k0 := by omega
            rw [hj_eq] at hc_shift
            have hc_small := c.trans hcak (c.symm hc_shift); rw [Nat.add_assoc] at hc_small
            exact Nat.find_min ha_spec (by omega : u + (k0 - v) < k0) ⟨by omega, hc_small⟩
          rcases lt_or_gt_of_ne hr_eq with hrlt | hrgt
          exacts [hcontra rx ry hrlt hry_lt hcrxy, hcontra ry rx hrgt hrx_lt (c.symm hcrxy)]
    refine ⟨a, k, ?_⟩; ext x y; rw [fryingPanCongSucc_rel]
    refine ⟨fun h ↦ ?_, hbwd x y⟩
    rcases le_total x y with hxy | hyx
    exacts [hfwd x y hxy h, (equivalence_fryingPanRel a k).symm (hfwd y x hyx (c.symm h))]

/-- Order isomorphism between `succLanguage.Congruence ℕ` and `addLanguage.Congruence ℕ`
preserving the underlying equivalence relation on `ℕ`. -/
def congruenceSuccEquivAdd : succLanguage.Congruence ℕ ≃o addLanguage.Congruence ℕ where
  toFun c :=
    { toSetoid := c.toSetoid
      fun_equiv' := fun f x y h ↦ by
        cases f; simp only [Congruence.toSetoid_rel, addLanguage_funMap_add] at h ⊢
        have h0 : c (x 0 + x 1) (y 0 + x 1) := succCong_add_right c (h 0) (x 1)
        have h1 : c (x 1 + y 0) (y 1 + y 0) := succCong_add_right c (h 1) (y 0)
        rw [Nat.add_comm (x 1) (y 0), Nat.add_comm (y 1) (y 0)] at h1
        exact c.trans h0 h1 }
  invFun c :=
    { toSetoid := c.toSetoid
      fun_equiv' := fun f x y h ↦ by
        cases f; simp only [Congruence.toSetoid_rel, succLanguage_funMap_op] at h ⊢
        exact c.fun_equiv AddOpFunc.add (x := ![x 0, 1]) (y := ![y 0, 1]) fun i ↦ by
          fin_cases i; exacts [h 0, c.refl 1] }
  left_inv c := by ext x y; rfl
  right_inv c := by ext x y; rfl
  map_rel_iff' := Iff.rfl

@[simp] theorem congruenceSuccEquivAdd_rel (c : succLanguage.Congruence ℕ) {x y : ℕ} :
    congruenceSuccEquivAdd c x y ↔ c x y := by rfl

@[simp] theorem congruenceSuccEquivAdd_symm_rel (c : addLanguage.Congruence ℕ) {x y : ℕ} :
    congruenceSuccEquivAdd.symm c x y ↔ c x y := by rfl

/-- Order isomorphism between `addLanguage.Congruence ℕ` and `addMulLanguage.Congruence ℕ`
preserving the underlying equivalence relation on `ℕ`. -/
def congruenceAddEquivAddMul : addLanguage.Congruence ℕ ≃o addMulLanguage.Congruence ℕ where
  toFun c :=
    { toSetoid := c.toSetoid
      fun_equiv' := fun f x y h ↦ by
        have hmul_const : ∀ (n u v : ℕ), c u v → c (n * u) (n * v) := by
          intro n u v huv; induction n with
          | zero => simpa using c.refl 0
          | succ n ih =>
            simp only [Nat.add_mul, Nat.one_mul]
            exact c.fun_equiv AddOpFunc.add (x := ![n * u, u]) (y := ![n * v, v]) fun i ↦ by
              fin_cases i <;> assumption
        cases f with
        | add => exact c.fun_equiv AddOpFunc.add h
        | mul =>
          simp only [Congruence.toSetoid_rel, addMulLanguage_funMap_mul] at h ⊢
          have h0 : c (x 0 * x 1) (y 0 * x 1) := by
            rw [Nat.mul_comm (x 0) (x 1), Nat.mul_comm (y 0) (x 1)]
            exact hmul_const (x 1) (x 0) (y 0) (h 0)
          exact c.trans h0 (hmul_const (y 0) (x 1) (y 1) (h 1)) }
  invFun c :=
    { toSetoid := c.toSetoid
      fun_equiv' := fun f x y h ↦ by cases f; exact c.fun_equiv AddMulFunc.add h }
  left_inv c := by ext x y; rfl
  right_inv c := by ext x y; rfl
  map_rel_iff' := Iff.rfl

@[simp] theorem congruenceAddEquivAddMul_rel (c : addLanguage.Congruence ℕ) {x y : ℕ} :
    congruenceAddEquivAddMul c x y ↔ c x y := by rfl

@[simp] theorem congruenceAddEquivAddMul_symm_rel (c : addMulLanguage.Congruence ℕ) {x y : ℕ} :
    congruenceAddEquivAddMul.symm c x y ↔ c x y := by rfl

/-- Order isomorphism between `succLanguage.Congruence ℕ` and `addMulLanguage.Congruence ℕ`
preserving the underlying equivalence relation on `ℕ`. -/
def congruenceSuccEquivAddMul : succLanguage.Congruence ℕ ≃o addMulLanguage.Congruence ℕ :=
  congruenceSuccEquivAdd.trans congruenceAddEquivAddMul

@[simp] theorem congruenceSuccEquivAddMul_rel (c : succLanguage.Congruence ℕ) {x y : ℕ} :
    congruenceSuccEquivAddMul c x y ↔ c x y := by rfl

@[simp] theorem congruenceSuccEquivAddMul_symm_rel (c : addMulLanguage.Congruence ℕ) {x y : ℕ} :
    congruenceSuccEquivAddMul.symm c x y ↔ c x y := by rfl

/-- Every congruence on $\langle \mathbb{N}; + \rangle$ is either `⊥` or `fryingPanCongAdd a k`
(Lemma `\label{folk0}`). -/
theorem addLanguage_congruence_eq_bot_or_fryingPan (c : addLanguage.Congruence ℕ) :
    c = ⊥ ∨ ∃ (a : ℕ) (k : ℕ+), c = fryingPanCongAdd a k := by
  rcases succLanguage_congruence_eq_bot_or_fryingPan (congruenceSuccEquivAdd.symm c) with
    hbot | ⟨a, k, hk⟩
  · left; ext x y; simpa [congruenceSuccEquivAdd_symm_rel] using Congruence.ext_iff.mp hbot x y
  · right; refine ⟨a, k, ?_⟩; ext x y
    simpa [congruenceSuccEquivAdd_symm_rel] using Congruence.ext_iff.mp hk x y

/-- Every congruence on $\langle \mathbb{N}; +, \times \rangle$ is either `⊥` or
`fryingPanCongAddMul a k`. -/
theorem addMulLanguage_congruence_eq_bot_or_fryingPan (c : addMulLanguage.Congruence ℕ) :
    c = ⊥ ∨ ∃ (a : ℕ) (k : ℕ+), c = fryingPanCongAddMul a k := by
  rcases addLanguage_congruence_eq_bot_or_fryingPan (congruenceAddEquivAddMul.symm c) with
    hbot | ⟨a, k, hk⟩
  · left; ext x y; simpa [congruenceAddEquivAddMul_symm_rel] using Congruence.ext_iff.mp hbot x y
  · right; refine ⟨a, k, ?_⟩; ext x y
    simpa [congruenceAddEquivAddMul_symm_rel] using Congruence.ext_iff.mp hk x y

/-- Unary congruence preservation on `ℕ` coincides for $\langle \mathbb{N}; +, \times \rangle$
and $\langle \mathbb{N}; + \rangle$ (Corollary `\label{+CPimpliesXCPN}`). -/
theorem isUnaryCongPreserving_addMulLanguage_nat_iff (f : ℕ → ℕ) :
    IsUnaryCongPreserving addMulLanguage f ↔ IsUnaryCongPreserving addLanguage f := by
  simp only [isUnaryCongPreserving_iff]
  exact ⟨fun h c _ _ hxy ↦ h (congruenceAddEquivAddMul c) hxy,
    fun h c _ _ hxy ↦ h (congruenceAddEquivAddMul.symm c) hxy⟩

/-- Unary congruence preservation on `ℕ` coincides for $\langle \mathbb{N}; + \rangle$ and
$\langle \mathbb{N}; \mathrm{Suc} \rangle$ (Corollary `\label{+CPimpliesXCPN}`). -/
theorem isUnaryCongPreserving_addLanguage_nat_iff_succ (f : ℕ → ℕ) :
    IsUnaryCongPreserving addLanguage f ↔ IsUnaryCongPreserving succLanguage f := by
  simp only [isUnaryCongPreserving_iff]
  exact ⟨fun h c _ _ hxy ↦ h (congruenceSuccEquivAdd c) hxy,
    fun h c _ _ hxy ↦ h (congruenceSuccEquivAdd.symm c) hxy⟩

/-- `p`-ary congruence preservation on `ℕ` coincides for $\langle \mathbb{N}; +, \times \rangle$
and $\langle \mathbb{N}; + \rangle$ (Corollary `\label{+CPimpliesXCPN}`). -/
theorem isCongPreserving_addMulLanguage_nat_iff {p : ℕ} (f : (Fin p → ℕ) → ℕ) :
    IsCongPreserving addMulLanguage f ↔ IsCongPreserving addLanguage f := by
  simp only [isCongPreserving_iff, relCompat_iff]
  exact ⟨fun h c _ _ hxy ↦ h (congruenceAddEquivAddMul c) hxy,
    fun h c _ _ hxy ↦ h (congruenceAddEquivAddMul.symm c) hxy⟩

/-- `p`-ary congruence preservation on `ℕ` coincides for $\langle \mathbb{N}; + \rangle$ and
$\langle \mathbb{N}; \mathrm{Suc} \rangle$ (Corollary `\label{+CPimpliesXCPN}`). -/
theorem isCongPreserving_addLanguage_nat_iff_succ {p : ℕ} (f : (Fin p → ℕ) → ℕ) :
    IsCongPreserving addLanguage f ↔ IsCongPreserving succLanguage f := by
  simp only [isCongPreserving_iff, relCompat_iff]
  exact ⟨fun h c _ _ hxy ↦ h (congruenceSuccEquivAdd c) hxy,
    fun h c _ _ hxy ↦ h (congruenceSuccEquivAdd.symm c) hxy⟩

/-- Recognizability of `S : Set ℕ` coincides for $\langle \mathbb{N}; +, \times \rangle$ and
$\langle \mathbb{N}; + \rangle$ (Corollary `\label{+CPimpliesXCPN}`). -/
theorem isRecognizable_addMulLanguage_nat_iff (S : Set ℕ) :
    IsRecognizable addMulLanguage S ↔ IsRecognizable addLanguage S := by
  simp only [isRecognizable_iff_exists_finiteIndex_saturated, isRelSaturated_iff,
    hasFiniteIndex_iff]
  refine ⟨fun ⟨c, hf, hs⟩ ↦ ⟨congruenceAddEquivAddMul.symm c, ?_, fun _ _ hx hxy ↦ hs hx hxy⟩,
    fun ⟨c, hf, hs⟩ ↦ ⟨congruenceAddEquivAddMul c, ?_, fun _ _ hx hxy ↦ hs hx hxy⟩⟩
  · exact Finite.of_equiv c.Quotient (Quotient.congr (Equiv.refl ℕ) fun _ _ ↦
      (congruenceAddEquivAddMul_symm_rel c).symm)
  · exact Finite.of_equiv c.Quotient (Quotient.congr (Equiv.refl ℕ) fun _ _ ↦
      (congruenceAddEquivAddMul_rel c).symm)

/-- Recognizability of `S : Set ℕ` coincides for $\langle \mathbb{N}; + \rangle$ and
$\langle \mathbb{N}; \mathrm{Suc} \rangle$ (Corollary `\label{+CPimpliesXCPN}`). -/
theorem isRecognizable_addLanguage_nat_iff_succ (S : Set ℕ) :
    IsRecognizable addLanguage S ↔ IsRecognizable succLanguage S := by
  simp only [isRecognizable_iff_exists_finiteIndex_saturated, isRelSaturated_iff,
    hasFiniteIndex_iff]
  refine ⟨fun ⟨c, hf, hs⟩ ↦ ⟨congruenceSuccEquivAdd.symm c, ?_, fun _ _ hx hxy ↦ hs hx hxy⟩,
    fun ⟨c, hf, hs⟩ ↦ ⟨congruenceSuccEquivAdd c, ?_, fun _ _ hx hxy ↦ hs hx hxy⟩⟩
  · exact Finite.of_equiv c.Quotient (Quotient.congr (Equiv.refl ℕ) fun _ _ ↦
      (congruenceSuccEquivAdd_symm_rel c).symm)
  · exact Finite.of_equiv c.Quotient (Quotient.congr (Equiv.refl ℕ) fun _ _ ↦
      (congruenceSuccEquivAdd_rel c).symm)

/-- The homothety `x ↦ k * x` as an `addLanguage`-homomorphism `ℕ →[addLanguage] ℕ`. -/
def homothetyAddHom (k : ℕ) : ℕ →[addLanguage] ℕ where
  toFun x := k * x
  map_fun' f x := by cases f; simp only [addLanguage_funMap_add, Function.comp_apply, Nat.mul_add]
  map_rel' r := r.elim

@[simp] theorem homothetyAddHom_apply (k x : ℕ) : homothetyAddHom k x = k * x := by rfl

/-- The homothety `x ↦ k * x` as an `AddMonoidHom` `ℕ →+ ℕ`. -/
def homothetyAddMonoidHom (k : ℕ) : ℕ →+ ℕ where
  toFun x := k * x
  map_zero' := Nat.mul_zero k
  map_add' x y := Nat.mul_add k x y

@[simp] theorem homothetyAddMonoidHom_apply (k x : ℕ) :
    homothetyAddMonoidHom k x = k * x := by rfl

/-- For `2 ≤ k`, `x ↦ k * x` is not a `mulLanguage`-homomorphism
(Remark `\label{r:morphimes+x}`). -/
theorem not_exists_mulLanguage_hom_homothety {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ φ : ℕ →[mulLanguage] ℕ, ∀ x : ℕ, φ x = k * x := by
  rintro ⟨φ, hφ⟩
  have hmap := φ.map_fun MulOpFunc.mul ![1, 1]
  simp only [mulLanguage_funMap_mul, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, hφ] at hmap
  nlinarith

/-- For `2 ≤ k`, `x ↦ k * x` is not an `addMulLanguage`-homomorphism. -/
theorem not_exists_addMulLanguage_hom_homothety {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ φ : ℕ →[addMulLanguage] ℕ, ∀ x : ℕ, φ x = k * x := by
  rintro ⟨φ, hφ⟩
  have hmap := φ.map_fun AddMulFunc.mul ![1, 1]
  simp only [addMulLanguage_funMap_mul, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, hφ] at hmap
  nlinarith

end CongruencesOnNat

/-! ### Section 4.2: The frying-pan monoids and semirings $M_{a,k}$ -/

section FryingPanAlgebras

/-- Canonical minimum representative map on `ℕ` modulo $\sim_{a,k}$:
`fryingPanClamp a k x = if x < a then x else a + (x - a) % k`. -/
def fryingPanClamp (a : ℕ) (k : ℕ+) (x : ℕ) : ℕ :=
  if x < a then x else a + (x - a) % k

theorem fryingPanClamp_def (a : ℕ) (k : ℕ+) (x : ℕ) :
    fryingPanClamp a k x = if x < a then x else a + (x - a) % k := by rfl

theorem fryingPanClamp_lt (a : ℕ) (k : ℕ+) (x : ℕ) : fryingPanClamp a k x < a + k := by
  rw [fryingPanClamp_def]; split_ifs with hx
  exacts [lt_of_lt_of_le hx (Nat.le_add_right _ _), Nat.add_lt_add_left (Nat.mod_lt _ k.pos) a]

theorem fryingPanClamp_eq_self {a : ℕ} {k : ℕ+} {x : ℕ} (hx : x < a + k) :
    fryingPanClamp a k x = x := by
  rw [fryingPanClamp_def]; split_ifs with hxa
  · rfl
  · rw [Nat.mod_eq_of_lt (by omega : x - a < k)]; omega

theorem fryingPanRel_fryingPanClamp (a : ℕ) (k : ℕ+) (x : ℕ) :
    fryingPanRel a k x (fryingPanClamp a k x) := by
  rw [fryingPanClamp_def]; split_ifs with hxa
  · exact Or.inl rfl
  · have hax : a ≤ x := Nat.le_of_not_lt hxa
    refine Or.inr ⟨hax, Nat.le_add_right _ _, ?_⟩
    have hmod := Nat.ModEq.add_left a (Nat.mod_modEq (x - a) k).symm
    rwa [Nat.add_sub_of_le hax] at hmod

theorem fryingPanClamp_eq_iff (a : ℕ) (k : ℕ+) (x y : ℕ) :
    fryingPanClamp a k x = fryingPanClamp a k y ↔ fryingPanRel a k x y := by
  constructor
  · intro heq
    have h1 := fryingPanRel_fryingPanClamp a k x
    rw [heq] at h1
    exact (equivalence_fryingPanRel a k).trans h1
      ((equivalence_fryingPanRel a k).symm (fryingPanRel_fryingPanClamp a k y))
  · rintro (rfl | ⟨hx, hy, hmod⟩)
    · rfl
    · rw [fryingPanClamp_def, fryingPanClamp_def]; split_ifs with hx' hy' <;> try omega
      congr 1
      exact Nat.ModEq.add_left_cancel' a (by
        simpa [Nat.add_sub_of_le hx, Nat.add_sub_of_le hy] using hmod)

@[simp] theorem fryingPanClamp_zero (a : ℕ) (k : ℕ+) : fryingPanClamp a k 0 = 0 := by
  rw [fryingPanClamp_def]; split_ifs with h0
  · rfl
  · have : a = 0 := Nat.eq_zero_of_not_pos h0; simp [this]

/-- The finite frying-pan algebra $M_{a,k} = \{0, \dots, a + k - 1\}$ (`a : ℕ`, `k : ℕ+`),
represented by its canonical minimum representatives `Fin (a + k)`. -/
@[ext]
structure FryingPan (a : ℕ) (k : ℕ+) where
  /-- The canonical minimum representative in `Fin (a + k)`. -/
  val : Fin (a + k)
  deriving DecidableEq

/-- Canonical equivalence between `FryingPan a k` and `Fin (a + k)`. -/
def fryingPanEquivFin (a : ℕ) (k : ℕ+) : FryingPan a k ≃ Fin (a + k) where
  toFun x := x.val
  invFun i := ⟨i⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instInhabitedFryingPan (a : ℕ) (k : ℕ+) : Inhabited (FryingPan a k) :=
  ⟨⟨⟨0, Nat.add_pos_right a k.pos⟩⟩⟩

instance instFintypeFryingPan (a : ℕ) (k : ℕ+) : Fintype (FryingPan a k) :=
  Fintype.ofEquiv (Fin (a + k)) (fryingPanEquivFin a k).symm

@[simp] theorem card_fryingPan (a : ℕ) (k : ℕ+) : Fintype.card (FryingPan a k) = a + k := by
  rw [Fintype.card_congr (fryingPanEquivFin a k), Fintype.card_fin]

theorem nat_card_fryingPan (a : ℕ) (k : ℕ+) : Nat.card (FryingPan a k) = a + k := by
  rw [Nat.card_eq_fintype_card, card_fryingPan]

/-- Canonical projection $\varphi_{a,k} : \mathbb{N} \to M_{a,k}$. -/
def fryingPanMap (a : ℕ) (k : ℕ+) (x : ℕ) : FryingPan a k :=
  ⟨⟨fryingPanClamp a k x, fryingPanClamp_lt a k x⟩⟩

theorem fryingPanMap_def (a : ℕ) (k : ℕ+) (x : ℕ) :
    fryingPanMap a k x = ⟨⟨fryingPanClamp a k x, fryingPanClamp_lt a k x⟩⟩ := by rfl

@[simp] theorem fryingPanMap_val (a : ℕ) (k : ℕ+) (x : ℕ) :
    (fryingPanMap a k x).val.1 = fryingPanClamp a k x := by rfl

@[simp] theorem fryingPanMap_self (a : ℕ) (k : ℕ+) (x : FryingPan a k) :
    fryingPanMap a k x.val.1 = x :=
  FryingPan.ext (Fin.ext (fryingPanClamp_eq_self x.val.isLt))

theorem fryingPanMap_surjective (a : ℕ) (k : ℕ+) : Function.Surjective (fryingPanMap a k) :=
  fun x ↦ ⟨x.val.1, fryingPanMap_self a k x⟩

@[simp, grind =] theorem fryingPanMap_eq_iff (a : ℕ) (k : ℕ+) (x y : ℕ) :
    fryingPanMap a k x = fryingPanMap a k y ↔ fryingPanRel a k x y :=
  ⟨fun h ↦ (fryingPanClamp_eq_iff a k x y).mp (congrArg (fun z : FryingPan a k ↦ z.val.1) h),
    fun h ↦ FryingPan.ext (Fin.ext ((fryingPanClamp_eq_iff a k x y).mpr h))⟩

instance instZeroFryingPan (a : ℕ) (k : ℕ+) : Zero (FryingPan a k) := ⟨fryingPanMap a k 0⟩
instance instOneFryingPan (a : ℕ) (k : ℕ+) : One (FryingPan a k) := ⟨fryingPanMap a k 1⟩
instance instAddFryingPan (a : ℕ) (k : ℕ+) : Add (FryingPan a k) :=
  ⟨fun x y ↦ fryingPanMap a k (x.val.1 + y.val.1)⟩
instance instMulFryingPan (a : ℕ) (k : ℕ+) : Mul (FryingPan a k) :=
  ⟨fun x y ↦ fryingPanMap a k (x.val.1 * y.val.1)⟩
instance instNatCastFryingPan (a : ℕ) (k : ℕ+) : NatCast (FryingPan a k) := ⟨fryingPanMap a k⟩

theorem fryingPan_zero_def (a : ℕ) (k : ℕ+) : (0 : FryingPan a k) = fryingPanMap a k 0 := by rfl
theorem fryingPan_one_def (a : ℕ) (k : ℕ+) : (1 : FryingPan a k) = fryingPanMap a k 1 := by rfl
theorem fryingPan_add_def (a : ℕ) (k : ℕ+) (x y : FryingPan a k) :
    x + y = fryingPanMap a k (x.val.1 + y.val.1) := by rfl
theorem fryingPan_mul_def (a : ℕ) (k : ℕ+) (x y : FryingPan a k) :
    x * y = fryingPanMap a k (x.val.1 * y.val.1) := by rfl

@[simp] theorem fryingPan_zero_val (a : ℕ) (k : ℕ+) : (0 : FryingPan a k).val.1 = 0 := by
  simp [fryingPan_zero_def]

@[simp] theorem fryingPanMap_zero (a : ℕ) (k : ℕ+) : fryingPanMap a k 0 = 0 := by rfl
@[simp] theorem fryingPanMap_one (a : ℕ) (k : ℕ+) : fryingPanMap a k 1 = 1 := by rfl

@[simp] theorem fryingPanMap_add (a : ℕ) (k : ℕ+) (x y : ℕ) :
    fryingPanMap a k (x + y) = fryingPanMap a k x + fryingPanMap a k y := by
  rw [fryingPan_add_def, fryingPanMap_eq_iff]
  have h := (fryingPanCongAdd a k).fun_equiv AddOpFunc.add
    (x := ![x, y]) (y := ![fryingPanClamp a k x, fryingPanClamp a k y]) fun i ↦ by
      rw [fryingPanCongAdd_rel]; fin_cases i <;> exact fryingPanRel_fryingPanClamp a k _
  simpa only [fryingPanCongAdd_rel, addLanguage_funMap_add, Matrix.cons_val_zero,
    Matrix.cons_val_one, fryingPanMap_val] using h

@[simp] theorem fryingPanMap_mul (a : ℕ) (k : ℕ+) (x y : ℕ) :
    fryingPanMap a k (x * y) = fryingPanMap a k x * fryingPanMap a k y := by
  rw [fryingPan_mul_def, fryingPanMap_eq_iff]
  have h := (fryingPanCongAddMul a k).fun_equiv AddMulFunc.mul
    (x := ![x, y]) (y := ![fryingPanClamp a k x, fryingPanClamp a k y]) fun i ↦ by
      rw [fryingPanCongAddMul_rel]; fin_cases i <;> exact fryingPanRel_fryingPanClamp a k _
  simpa only [fryingPanCongAddMul_rel, addMulLanguage_funMap_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, fryingPanMap_val] using h

/-- The successor operation $\mathrm{Suc}_{a,k}$ on `FryingPan a k`. -/
def fryingPanSucc (a : ℕ) (k : ℕ+) (x : FryingPan a k) : FryingPan a k :=
  fryingPanMap a k (x.val.1 + 1)

theorem fryingPanSucc_def (a : ℕ) (k : ℕ+) (x : FryingPan a k) :
    fryingPanSucc a k x = fryingPanMap a k (x.val.1 + 1) := by rfl

@[simp] theorem fryingPanSucc_eq_add_one (a : ℕ) (k : ℕ+) (x : FryingPan a k) :
    fryingPanSucc a k x = x + 1 := by
  rw [fryingPanSucc_def, fryingPanMap_add, fryingPanMap_self, fryingPanMap_one]

instance instSuccLanguageStructureFryingPan (a : ℕ) (k : ℕ+) :
    succLanguage.Structure (FryingPan a k) where
  funMap | .op, x => fryingPanSucc a k (x 0)
  RelMap r := r.elim

@[simp] theorem succLanguage_funMap_op_fryingPan (a : ℕ) (k : ℕ+)
    (x : Fin 1 → FryingPan a k) :
    Structure.funMap (L := succLanguage) SuccFunc.op x = fryingPanSucc a k (x 0) := by rfl

/-- `FryingPan a k` is a commutative semiring under $+_{a,k}$ and $\times_{a,k}$
(Lemmas `\label{l:finite monogenic monoids}` and `\label{l:varphi ak morphism semiring}`). -/
instance instCommSemiringFryingPan (a : ℕ) (k : ℕ+) : CommSemiring (FryingPan a k) where
  add_assoc x y z := by
    obtain ⟨m, rfl⟩ := fryingPanMap_surjective a k x
    obtain ⟨n, rfl⟩ := fryingPanMap_surjective a k y
    obtain ⟨p, rfl⟩ := fryingPanMap_surjective a k z
    simp only [← fryingPanMap_add, add_assoc]
  zero_add x := by
    obtain ⟨m, rfl⟩ := fryingPanMap_surjective a k x
    simp only [← fryingPanMap_zero, ← fryingPanMap_add, zero_add]
  add_zero x := by
    obtain ⟨m, rfl⟩ := fryingPanMap_surjective a k x
    simp only [← fryingPanMap_zero, ← fryingPanMap_add, add_zero]
  add_comm x y := by
    obtain ⟨m, rfl⟩ := fryingPanMap_surjective a k x
    obtain ⟨n, rfl⟩ := fryingPanMap_surjective a k y
    simp only [← fryingPanMap_add, add_comm]
  nsmul := nsmulRec
  left_distrib x y z := by
    obtain ⟨m, rfl⟩ := fryingPanMap_surjective a k x
    obtain ⟨n, rfl⟩ := fryingPanMap_surjective a k y
    obtain ⟨p, rfl⟩ := fryingPanMap_surjective a k z
    simp only [← fryingPanMap_add, ← fryingPanMap_mul, left_distrib]
  right_distrib x y z := by
    obtain ⟨m, rfl⟩ := fryingPanMap_surjective a k x
    obtain ⟨n, rfl⟩ := fryingPanMap_surjective a k y
    obtain ⟨p, rfl⟩ := fryingPanMap_surjective a k z
    simp only [← fryingPanMap_add, ← fryingPanMap_mul, right_distrib]
  zero_mul x := by
    obtain ⟨m, rfl⟩ := fryingPanMap_surjective a k x
    simp only [← fryingPanMap_zero, ← fryingPanMap_mul, zero_mul]
  mul_zero x := by
    obtain ⟨m, rfl⟩ := fryingPanMap_surjective a k x
    simp only [← fryingPanMap_zero, ← fryingPanMap_mul, mul_zero]
  mul_assoc x y z := by
    obtain ⟨m, rfl⟩ := fryingPanMap_surjective a k x
    obtain ⟨n, rfl⟩ := fryingPanMap_surjective a k y
    obtain ⟨p, rfl⟩ := fryingPanMap_surjective a k z
    simp only [← fryingPanMap_mul, mul_assoc]
  one_mul x := by
    obtain ⟨m, rfl⟩ := fryingPanMap_surjective a k x
    simp only [← fryingPanMap_one, ← fryingPanMap_mul, one_mul]
  mul_one x := by
    obtain ⟨m, rfl⟩ := fryingPanMap_surjective a k x
    simp only [← fryingPanMap_one, ← fryingPanMap_mul, mul_one]
  mul_comm x y := by
    obtain ⟨m, rfl⟩ := fryingPanMap_surjective a k x
    obtain ⟨n, rfl⟩ := fryingPanMap_surjective a k y
    simp only [← fryingPanMap_mul, mul_comm]
  natCast_zero := by rfl
  natCast_succ n := by
    change fryingPanMap a k (n + 1) = fryingPanMap a k n + 1
    rw [fryingPanMap_add, fryingPanMap_one]
  npow := npowRec

theorem fryingPan_nsmul_eq_map (a : ℕ) (k : ℕ+) (n : ℕ) (x : FryingPan a k) :
    n • x = fryingPanMap a k (n * x.val.1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ih]; conv_lhs => rhs; rw [← fryingPanMap_self a k x]
    rw [← fryingPanMap_add, Nat.succ_mul]

/-- Canonical surjective semiring homomorphism $\varphi_{a,k} : \mathbb{N} \to M_{a,k}$
(Example `\label{l:varphi ak morphism semiring}`). -/
def fryingPanRingHom (a : ℕ) (k : ℕ+) : ℕ →+* FryingPan a k where
  toFun := fryingPanMap a k
  map_one' := fryingPanMap_one a k; map_mul' := fryingPanMap_mul a k
  map_zero' := fryingPanMap_zero a k; map_add' := fryingPanMap_add a k

@[simp] theorem coe_fryingPanRingHom (a : ℕ) (k : ℕ+) :
    ⇑(fryingPanRingHom a k) = fryingPanMap a k := by rfl

theorem fryingPanRingHom_surjective (a : ℕ) (k : ℕ+) :
    Function.Surjective (fryingPanRingHom a k) := fryingPanMap_surjective a k

/-- Canonical surjective `succLanguage`-homomorphism `ℕ →[succLanguage] FryingPan a k`. -/
def fryingPanSuccHom (a : ℕ) (k : ℕ+) : ℕ →[succLanguage] FryingPan a k where
  toFun := fryingPanMap a k
  map_fun' f x := by
    cases f
    simp only [succLanguage_funMap_op, succLanguage_funMap_op_fryingPan, Function.comp_apply,
      fryingPanSucc_eq_add_one, Nat.succ_eq_add_one, fryingPanMap_add, fryingPanMap_one]
  map_rel' r := r.elim

@[simp] theorem coe_fryingPanSuccHom (a : ℕ) (k : ℕ+) :
    ⇑(fryingPanSuccHom a k) = fryingPanMap a k := by rfl

/-- Canonical surjective `addLanguage`-homomorphism `ℕ →[addLanguage] FryingPan a k`. -/
def fryingPanAddHom (a : ℕ) (k : ℕ+) : ℕ →[addLanguage] FryingPan a k where
  toFun := fryingPanMap a k
  map_fun' f x := by
    cases f; simp only [addLanguage_funMap_add, Function.comp_apply, fryingPanMap_add]
  map_rel' r := r.elim

@[simp] theorem coe_fryingPanAddHom (a : ℕ) (k : ℕ+) :
    ⇑(fryingPanAddHom a k) = fryingPanMap a k := by rfl

/-- Canonical surjective `addMulLanguage`-homomorphism `ℕ →[addMulLanguage] FryingPan a k`. -/
def fryingPanAddMulHom (a : ℕ) (k : ℕ+) : ℕ →[addMulLanguage] FryingPan a k where
  toFun := fryingPanMap a k
  map_fun' f x := by
    cases f with
    | add => simp only [addMulLanguage_funMap_add, Function.comp_apply, fryingPanMap_add]
    | mul => simp only [addMulLanguage_funMap_mul, Function.comp_apply, fryingPanMap_mul]
  map_rel' r := r.elim

@[simp] theorem coe_fryingPanAddMulHom (a : ℕ) (k : ℕ+) :
    ⇑(fryingPanAddMulHom a k) = fryingPanMap a k := by rfl

/-- Canonical bijection between `FryingPan a k` and `(fryingPanCongAdd a k).Quotient`. -/
def fryingPanEquivQuotientAdd (a : ℕ) (k : ℕ+) :
    FryingPan a k ≃ (fryingPanCongAdd a k).Quotient where
  toFun x := (fryingPanCongAdd a k).toQuotient x.val.1
  invFun q := Quotient.liftOn q (fryingPanMap a k) fun _ _ h ↦
    (fryingPanMap_eq_iff a k _ _).mpr (fryingPanCongAdd_rel.mp h)
  left_inv x := fryingPanMap_self a k x
  right_inv q := by
    induction q using Quotient.inductionOn with
    | _ n =>
      exact Congruence.toQuotient_eq_iff.mpr (fryingPanCongAdd_rel.mpr
        ((equivalence_fryingPanRel a k).symm (fryingPanRel_fryingPanClamp a k n)))

/-- The congruence `fryingPanCongAdd a k` has finite index `a + k` (`Nat.card`). -/
theorem nat_card_fryingPanCong_quotient (a : ℕ) (k : ℕ+) :
    Nat.card (fryingPanCongAdd a k).Quotient = a + k := by
  rw [← Nat.card_congr (fryingPanEquivQuotientAdd a k), nat_card_fryingPan]

/-- The congruence `fryingPanCongAdd a k` has finite index `a + k` (`Fintype.card`). -/
theorem fintype_card_fryingPanCong_quotient (a : ℕ) (k : ℕ+)
    [Fintype (fryingPanCongAdd a k).Quotient] :
    Fintype.card (fryingPanCongAdd a k).Quotient = a + k := by
  rw [← Nat.card_eq_fintype_card, nat_card_fryingPanCong_quotient]

theorem hasFiniteIndex_fryingPanCongAdd (a : ℕ) (k : ℕ+) :
    HasFiniteIndex addLanguage (fryingPanCongAdd a k) := by
  rw [hasFiniteIndex_iff]; exact Finite.of_equiv (FryingPan a k) (fryingPanEquivQuotientAdd a k)

/-- An additive monoid `M` is monogenic if there exists `g : M` such that every nonzero element
of `M` is a positive `ℕ+`-multiple `(n : ℕ) • g`. -/
def IsMonogenicAddMonoid (M : Type*) [AddMonoid M] : Prop :=
  ∃ g : M, ∀ x : M, x ≠ 0 → ∃ n : ℕ+, (n : ℕ) • g = x

theorem isMonogenicAddMonoid_def (M : Type*) [AddMonoid M] :
    IsMonogenicAddMonoid M = ∃ g : M, ∀ x : M, x ≠ 0 → ∃ n : ℕ+, (n : ℕ) • g = x := by rfl

@[simp, grind =] theorem isMonogenicAddMonoid_iff {M : Type*} [AddMonoid M] :
    IsMonogenicAddMonoid M ↔ ∃ g : M, ∀ x : M, x ≠ 0 → ∃ n : ℕ+, (n : ℕ) • g = x := by rfl

theorem isMonogenicAddMonoid_iff_exists_nsmul {M : Type*} [AddMonoid M] :
    IsMonogenicAddMonoid M ↔ ∃ g : M, ∀ x : M, ∃ n : ℕ, n • g = x := by
  constructor
  · rintro ⟨g, hg⟩; refine ⟨g, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    · obtain ⟨n, hn⟩ := hg x hx; exact ⟨n.1, hn⟩
  · rintro ⟨g, hg⟩; refine ⟨g, fun x hx ↦ ?_⟩; obtain ⟨n, hn⟩ := hg x
    have hnpos : 0 < n := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_nsmul] at hn; exact hx hn.symm
    exact ⟨⟨n, hnpos⟩, hn⟩

/-- Every `FryingPan a k` is a monogenic additive monoid (Lemma `\label{l:finite monogenic monoids}`
part 1). -/
theorem isMonogenicAddMonoid_fryingPan (a : ℕ) (k : ℕ+) :
    IsMonogenicAddMonoid (FryingPan a k) := by
  refine ⟨1, fun x hx ↦ ?_⟩
  have hx0 : 0 < x.val.1 := by
    by_contra h0; apply hx; ext; simp [Nat.eq_zero_of_not_pos h0]
  let n : ℕ+ := ⟨x.val.1, hx0⟩
  refine ⟨n, ?_⟩
  simp only [fryingPan_nsmul_eq_map, fryingPan_one_def, fryingPanMap_val]
  have h1 : fryingPanClamp a k 1 = 1 ∨ (a = 0 ∧ (k : ℕ) = 1) := by
    rw [fryingPanClamp_def]
    by_cases ha : 1 < a
    · exact Or.inl (ite_eq_left_iff.mpr fun h ↦ absurd ha h)
    · by_cases ha0 : a = 0
      · subst ha0; by_cases hk1 : (k : ℕ) = 1
        · exact Or.inr ⟨rfl, hk1⟩
        · exact Or.inl (by simp [Nat.mod_eq_of_lt (lt_of_le_of_ne k.pos (Ne.symm hk1))])
      · have : a = 1 := by omega
        subst this; exact Or.inl (by simp)
  rcases h1 with h1 | ⟨rfl, hk1⟩
  · rw [h1, mul_one]; exact fryingPanMap_self a k x
  · have hlt : x.val.1 < 0 + k := x.val.isLt; omega

/-- Every surjective `AddMonoidHom` `ψ : ℕ →+ M` onto a finite `AddMonoid M` factors through
`fryingPanRingHom a k` via an additive monoid isomorphism `θ : FryingPan a k ≃+ M`
(Lemma `\label{l:finite monogenic monoids}` part 3). -/
theorem exists_addEquiv_fryingPan_comp {M : Type*} [AddMonoid M] [Finite M]
    (ψ : ℕ →+ M) (hψ : Function.Surjective ψ) :
    ∃ (a : ℕ) (k : ℕ+) (θ : FryingPan a k ≃+ M),
      θ.toAddMonoidHom.comp (fryingPanRingHom a k).toAddMonoidHom = ψ := by
  let φ : ℕ →[addLanguage] M :=
    { toFun := ψ
      map_fun' := fun f x ↦ by
        cases f; simp only [addLanguage_funMap_add, Function.comp_apply, map_add]
      map_rel' := fun r ↦ r.elim }
  let c : addLanguage.Congruence ℕ := Congruence.ker φ
  have hc_ne : c ≠ ⊥ := by
    intro hbot
    have : Finite ℕ := Finite.of_injective φ ((Congruence.ker_eq_bot_iff φ).mp hbot)
    exact not_finite ℕ
  obtain ⟨a, k, hak⟩ := (addLanguage_congruence_eq_bot_or_fryingPan c).resolve_left hc_ne
  have hrel_iff : ∀ x y : ℕ, ψ x = ψ y ↔ fryingPanRel a k x y := by
    intro x y; have h1 := Congruence.ext_iff.mp hak x y
    rwa [Congruence.ker_rel, fryingPanCongAdd_rel] at h1
  let θ₀ : FryingPan a k →+ M :=
    { toFun := fun x ↦ ψ x.val.1
      map_zero' := by simp
      map_add' := fun x y ↦ by
        change ψ (fryingPanClamp a k (x.val.1 + y.val.1)) = ψ x.val.1 + ψ y.val.1
        rw [← (hrel_iff _ _).mpr (fryingPanRel_fryingPanClamp a k (x.val.1 + y.val.1)), map_add] }
  have hbij : Function.Bijective θ₀ := by
    refine ⟨fun x y hxy ↦ ?_, fun m ↦ ?_⟩
    · have hmap : fryingPanMap a k x.val.1 = fryingPanMap a k y.val.1 :=
        (fryingPanMap_eq_iff a k x.val.1 y.val.1).mpr ((hrel_iff x.val.1 y.val.1).mp hxy)
      simpa [fryingPanMap_self] using hmap
    · obtain ⟨n, rfl⟩ := hψ m
      exact ⟨fryingPanMap a k n, ((hrel_iff _ _).mpr (fryingPanRel_fryingPanClamp a k n)).symm⟩
  refine ⟨a, k, AddEquiv.ofBijective θ₀ hbij, AddMonoidHom.ext fun n ↦ ?_⟩
  exact ((hrel_iff _ _).mpr (fryingPanRel_fryingPanClamp a k n)).symm

/-- Every surjective `addLanguage`-homomorphism `ℕ →[addLanguage] M` onto a finite `AddMonoid M`
factors through `fryingPanRingHom a k`. -/
theorem exists_addEquiv_fryingPan_comp_hom {M : Type*} [AddMonoid M] [Finite M]
    (ψ : ℕ →[addLanguage] M) (hψ : Function.Surjective ψ) :
    ∃ (a : ℕ) (k : ℕ+) (θ : FryingPan a k ≃+ M), ∀ x : ℕ, θ (fryingPanMap a k x) = ψ x := by
  have hzero : ψ 0 = 0 := by
    obtain ⟨m, hm⟩ := hψ 0
    have hadd := ψ.map_fun AddOpFunc.add ![0, m]
    simp only [addLanguage_funMap_add, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_add, hm, add_zero] at hadd
    exact hadd.symm
  let ψ' : ℕ →+ M :=
    { toFun := ψ, map_zero' := hzero
      map_add' := fun x y ↦ by
        have hadd := ψ.map_fun AddOpFunc.add ![x, y]
        simpa only [addLanguage_funMap_add, Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one] using hadd }
  obtain ⟨a, k, θ, hfac⟩ := exists_addEquiv_fryingPan_comp ψ' hψ
  exact ⟨a, k, θ, fun x ↦ DFunLike.congr_fun hfac x⟩

/-- Every finite monogenic additive monoid `M` is isomorphic to `FryingPan a k` for some `a : ℕ`
and `k : ℕ+` (Lemma `\label{l:finite monogenic monoids}` part 2). -/
theorem exists_addEquiv_fryingPan {M : Type*} [AddMonoid M] [Finite M]
    (hM : IsMonogenicAddMonoid M) :
    ∃ (a : ℕ) (k : ℕ+), Nonempty (M ≃+ FryingPan a k) := by
  obtain ⟨g, hg⟩ := isMonogenicAddMonoid_iff_exists_nsmul.mp hM
  let ψ : ℕ →+ M :=
    { toFun := fun n ↦ n • g, map_zero' := zero_nsmul g, map_add' := fun m n ↦ add_nsmul g m n }
  obtain ⟨a, k, θ, _⟩ := exists_addEquiv_fryingPan_comp ψ hg
  exact ⟨a, k, ⟨θ.symm⟩⟩

end FryingPanAlgebras

/-! ### Section 4.3: Congruence preservation and divisibility -/

section CongruencePreservationDivisibility

/-- Characterization of unary congruence preservation on $\langle \mathbb{N}; + \rangle$
(Theorem `\label{thm:CPsurN}`). -/
theorem isUnaryCongPreserving_addLanguage_nat_iff (f : ℕ → ℕ) :
    IsUnaryCongPreserving addLanguage f ↔
      (∀ x y : ℕ, ((x : ℤ) - y) ∣ ((f x : ℤ) - f y)) ∧
        ((∃ c : ℕ, ∀ x : ℕ, f x = c) ∨ ∀ x : ℕ, x ≤ f x) := by
  rw [isUnaryCongPreserving_iff]; constructor
  · intro hf
    have hdvd : ∀ x y : ℕ, ((x : ℤ) - y) ∣ ((f x : ℤ) - f y) := by
      have aux : ∀ x y : ℕ, x < y → ((x : ℤ) - y) ∣ ((f x : ℤ) - f y) := by
        intro x y hxy; let k : ℕ+ := ⟨y - x, Nat.sub_pos_of_lt hxy⟩
        have hrel : fryingPanCongAdd 0 k x y := by
          rw [fryingPanCongAdd_rel]; refine Or.inr ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
          have heq : y = x + 1 * k.1 := by dsimp only [k]; omega
          rw [heq]; exact add_modEq_self_iff_dvd.mpr ⟨1, rfl⟩
        rcases fryingPanCongAdd_rel.mp (hf (fryingPanCongAdd 0 k) hrel) with
          hfeq | ⟨_, _, hfmod⟩
        · simp [hfeq]
        · have hd := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hfmod)
          rw [← neg_sub] at hd
          have hsub : ((x : ℤ) - y) = -((k.1 : ℤ)) := by dsimp only [k]; omega
          rw [hsub]; exact neg_dvd.mpr (dvd_neg.mp hd)
      intro x y; rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact aux x y hlt
      · simp
      · rw [← neg_sub (y : ℤ) x, ← neg_sub (f y : ℤ) (f x), neg_dvd, dvd_neg]; exact aux y x hgt
    refine ⟨hdvd, ?_⟩; classical
    by_cases hover : ∀ x : ℕ, x ≤ f x
    · exact Or.inr hover
    · left
      have hlt : ∃ a : ℕ, f a < a := by push Not at hover; exact hover
      let a : ℕ := Nat.find hlt; have hfa : f a < a := Nat.find_spec hlt
      have hge : ∀ y : ℕ, a ≤ y → f y = f a := by
        intro y hy
        have hrel : fryingPanCongAdd a 1 a y :=
          fryingPanCongAdd_rel.mpr (Or.inr ⟨le_rfl, hy, Nat.modEq_one⟩)
        rcases fryingPanCongAdd_rel.mp (hf (fryingPanCongAdd a 1) hrel) with
          hfeq | ⟨_, _, _⟩
        · exact hfeq.symm
        · exfalso; omega
      refine ⟨f a, fun z ↦ ?_⟩
      rcases le_or_gt a z with haz | hza
      · exact hge z haz
      · let d : ℤ := (f z : ℤ) - f a; let p : ℕ := (a - z) + d.natAbs + 1
        have hp_dvd : (p : ℤ) ∣ d := by
          have hzp := hdvd z (z + p); rw [hge (z + p) (by omega)] at hzp
          have hsub : (z : ℤ) - ((z + p : ℕ) : ℤ) = -(p : ℤ) := by push_cast; ring
          rwa [hsub, neg_dvd] at hzp
        have hd0 : d = 0 := by
          by_contra hdne
          have hle := Int.le_of_dvd (by omega : (0 : ℤ) < d.natAbs) (Int.dvd_natAbs.mpr hp_dvd)
          omega
        omega
  · rintro ⟨hdvd, ⟨c, hc⟩ | hover⟩ c' x y hxy
    · rw [hc x, hc y]; exact c'.refl c
    · rcases addLanguage_congruence_eq_bot_or_fryingPan c' with rfl | ⟨a, k, rfl⟩
      · rw [Congruence.bot_rel] at hxy ⊢; rw [hxy]
      · simp only [fryingPanCongAdd_rel, fryingPanRel_iff] at hxy ⊢
        rcases hxy with rfl | ⟨hx, hy, hmod⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨le_trans hx (hover x), le_trans hy (hover y), ?_⟩
          have hk_xy : ((k : ℕ) : ℤ) ∣ (y : ℤ) - x :=
            Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod)
          exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (dvd_trans hk_xy (hdvd y x)))

/-- Reduction of `p`-ary congruence preservation to unary congruence preservation of all
1-freezifications (from `relCompat_iff_forall_freeze1`). -/
theorem isCongPreserving_iff_forall_isUnaryCongPreserving_freeze1
    {L : Language} {A : Type*} [L.Structure A] {p : ℕ} (f : (Fin p → A) → A) :
    IsCongPreserving L f ↔
      ∀ (i : Fin p) (v : Fin p → A), IsUnaryCongPreserving L (freeze1 f i v) := by
  simp only [isCongPreserving_iff, isUnaryCongPreserving_iff]
  exact ⟨fun hf i v c x y hxy ↦ (relCompat_iff_forall_freeze1 c.refl
      fun {_ _ _} h₁ h₂ ↦ c.trans h₁ h₂).mp (hf c) i v hxy,
    fun hf c ↦ (relCompat_iff_forall_freeze1 c.refl fun {_ _ _} h₁ h₂ ↦ c.trans h₁ h₂).mpr
      fun i v _ _ hxy ↦ hf i v c hxy⟩

/-- Characterization of `p`-ary congruence preservation on $\langle \mathbb{N}; + \rangle$ via
1-freezifications and Theorem `\label{thm:CPsurN}`. -/
theorem isCongPreserving_addLanguage_nat_iff {p : ℕ} (f : (Fin p → ℕ) → ℕ) :
    IsCongPreserving addLanguage f ↔
      ∀ (i : Fin p) (v : Fin p → ℕ),
        (∀ x y : ℕ, ((x : ℤ) - y) ∣
          ((freeze1 (A := ℕ) f i v x : ℕ) : ℤ) - ((freeze1 (A := ℕ) f i v y : ℕ) : ℤ)) ∧
          ((∃ c : ℕ, ∀ x : ℕ, freeze1 f i v x = c) ∨ ∀ x : ℕ, x ≤ freeze1 f i v x) := by
  rw [isCongPreserving_iff_forall_isUnaryCongPreserving_freeze1]
  simp only [isUnaryCongPreserving_addLanguage_nat_iff]

/-- Counterexample $F(x) = x (x - 1)^2$ lifting $0 \mapsto 0, 1 \mapsto 0, 2 \mapsto 2$ on
$\mathbb{Z}/3\mathbb{Z}$ (Remark `\label{exCPnonsurlineaire}`). -/
def nonOverlinearDivMap (x : ℕ) : ℕ := x * (x - 1) ^ 2

theorem nonOverlinearDivMap_def (x : ℕ) :
    nonOverlinearDivMap x = x * (x - 1) ^ 2 := by rfl

@[simp] theorem nonOverlinearDivMap_eval :
    nonOverlinearDivMap 0 = 0 ∧ nonOverlinearDivMap 1 = 0 ∧ nonOverlinearDivMap 2 = 2 := by
  simp [nonOverlinearDivMap_def]

theorem nonOverlinearDivMap_not_const : ¬ ∃ c : ℕ, ∀ x : ℕ, nonOverlinearDivMap x = c := by
  rintro ⟨c, hc⟩; have h1 := hc 1; have h2 := hc 2
  rw [nonOverlinearDivMap_eval.2.1] at h1; rw [nonOverlinearDivMap_eval.2.2] at h2; omega

theorem nonOverlinearDivMap_dvd (x y : ℕ) :
    ((x : ℤ) - y) ∣ ((nonOverlinearDivMap x : ℤ) - nonOverlinearDivMap y) := by
  have hcast : ∀ n : ℕ, (nonOverlinearDivMap n : ℤ) = (n : ℤ) * ((n : ℤ) - 1) ^ 2 := by
    intro n; cases n with
    | zero => simp [nonOverlinearDivMap_def]
    | succ n => rw [nonOverlinearDivMap_def, Nat.succ_sub_one]; push_cast; ring
  rw [hcast x, hcast y]; exact ⟨(x : ℤ) ^ 2 + x * y + y ^ 2 - 2 * x - 2 * y + 1, by ring⟩

theorem not_isUnaryCongPreserving_nonOverlinearDivMap :
    ¬ IsUnaryCongPreserving addLanguage nonOverlinearDivMap := by
  rw [isUnaryCongPreserving_iff]; intro hcp
  have hrel : fryingPanCongAdd 1 1 1 2 :=
    fryingPanCongAdd_rel.mpr (Or.inr ⟨le_rfl, by decide, Nat.modEq_one⟩)
  have hf := fryingPanCongAdd_rel.mp (hcp (fryingPanCongAdd 1 1) hrel)
  simp only [fryingPanRel_iff, nonOverlinearDivMap_eval.2.1,
    nonOverlinearDivMap_eval.2.2] at hf; omega

/-- Overlinearity cannot be omitted in Theorem `\label{thm:CPsurN}`
(Remark `\label{exCPnonsurlineaire}`). -/
theorem exists_dvd_not_isUnaryCongPreserving_addLanguage :
    ∃ F : ℕ → ℕ,
      (¬ ∃ c : ℕ, ∀ x : ℕ, F x = c) ∧
      (∀ x y : ℕ, ((x : ℤ) - y) ∣ ((F x : ℤ) - F y)) ∧
      (F 0 = 0 ∧ F 1 = 0 ∧ F 2 = 2) ∧
      ¬ IsUnaryCongPreserving addLanguage F :=
  ⟨nonOverlinearDivMap, nonOverlinearDivMap_not_const, nonOverlinearDivMap_dvd,
    nonOverlinearDivMap_eval, not_isUnaryCongPreserving_nonOverlinearDivMap⟩

end CongruencePreservationDivisibility

/-! ### Section 4.4: Monotonicity and stable preorder preservation -/

section MonotonicityAndStablePreorders

/-- There exists a non-monotone map `g : ℕ → ℕ` (`g x = (x - 2)^2 + 2` in `ℤ`) that is
`addLanguage`-congruence preserving (Proposition `\label{p:cp non monotone}`). -/
theorem exists_not_monotone_isUnaryCongPreserving_addLanguage :
    ∃ g : ℕ → ℕ, IsUnaryCongPreserving addLanguage g ∧ ¬ Monotone g := by
  let g : ℕ → ℕ := fun x ↦ ((x : ℤ) - 2).natAbs ^ 2 + 2
  have hcast : ∀ n : ℕ, (g n : ℤ) = ((n : ℤ) - 2) ^ 2 + 2 := by
    intro n; dsimp only [g]; push_cast; rw [sq_abs]
  refine ⟨g, (isUnaryCongPreserving_addLanguage_nat_iff g).mpr ⟨?_, Or.inr ?_⟩, ?_⟩
  · intro x y; rw [hcast x, hcast y]; exact ⟨(x : ℤ) + y - 4, by ring⟩
  · intro x
    have hx : (x : ℤ) ≤ ((x : ℤ) - 2) ^ 2 + 2 := by
      have hsq : 0 ≤ ((x : ℤ) - 2) * ((x : ℤ) - 3) := by
        rcases le_or_gt (x : ℤ) 2 with h2 | h2
        exacts [mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega),
          mul_nonneg (by omega) (by omega)]
      linarith
    have := hcast x; omega
  · intro hmono
    have h01 : g 0 ≤ g 1 := hmono (by omega : 0 ≤ 1)
    have hg0 : g 0 = 6 := by decide
    have hg1 : g 1 = 3 := by decide
    omega

private theorem isUnaryStablePreorderPreserving_iff_isUnaryStableOrderPreserving_of_total
    {L : Language} {A : Type*} [L.Structure A] (le : A → A → Prop) (hle : IsStableOrder L le)
    (htot : ∀ x y : A, le x y ∨ le y x) (f : A → A) :
    IsUnaryStablePreorderPreserving L f ↔ IsUnaryStableOrderPreserving L f := by
  refine ⟨IsUnaryStablePreorderPreserving.isUnaryStableOrderPreserving, ?_⟩
  rw [isUnaryStableOrderPreserving_iff, isUnaryStablePreorderPreserving_iff]
  intro hord r hr x y hxy
  rcases isStableOrder_iff.mp hle with ⟨hle_pre, hle_anti⟩
  rcases isStablePreorder_iff.mp hle_pre with ⟨hle_r, hle_t, hle_st⟩
  rcases isStablePreorder_iff.mp hr with ⟨hr_r, hr_t, hr_st⟩
  rcases htot x y with hle_xy | hle_yx
  · let r₁ : A → A → Prop := fun u v ↦ le u v ∧ r u v
    have hr₁ : IsStableOrder L r₁ := by
      rw [isStableOrder_iff, isStablePreorder_iff]
      exact ⟨⟨fun u ↦ ⟨hle_r u, hr_r u⟩,
        fun {_ _ _} h₁ h₂ ↦ ⟨hle_t h₁.1 h₂.1, hr_t h₁.2 h₂.2⟩,
        isAlgStable_iff.mpr fun g a b hab ↦ ⟨isAlgStable_iff.mp hle_st g fun i ↦ (hab i).1,
          isAlgStable_iff.mp hr_st g fun i ↦ (hab i).2⟩⟩,
        fun {_ _} h₁ h₂ ↦ hle_anti h₁.1 h₂.1⟩
    exact (hord hr₁ ⟨hle_xy, hxy⟩).2
  · let r₂ : A → A → Prop := fun u v ↦ le v u ∧ r u v
    have hr₂ : IsStableOrder L r₂ := by
      rw [isStableOrder_iff, isStablePreorder_iff]
      exact ⟨⟨fun u ↦ ⟨hle_r u, hr_r u⟩,
        fun {_ _ _} h₁ h₂ ↦ ⟨hle_t h₂.1 h₁.1, hr_t h₁.2 h₂.2⟩,
        isAlgStable_iff.mpr fun g a b hab ↦ ⟨isAlgStable_iff.mp hle_st g fun i ↦ (hab i).1,
          isAlgStable_iff.mp hr_st g fun i ↦ (hab i).2⟩⟩,
        fun {_ _} h₁ h₂ ↦ hle_anti h₂.1 h₁.1⟩
    exact (hord hr₂ ⟨hle_yx, hxy⟩).2

/-- Positive step submonoid $M^+_a = \{x \mid r\, a\, (a + x)\}$ of `ℕ` associated with an
`addLanguage`-stable preorder `r` (Lemma `\label{l:cp and spp on N}`). -/
def posStepSubmonoid {r : ℕ → ℕ → Prop} (hr : IsStablePreorder addLanguage r) (a : ℕ) :
    AddSubmonoid ℕ where
  carrier := { x : ℕ | r a (a + x) }
  zero_mem' := by
    rcases isStablePreorder_iff.mp hr with ⟨hr_r, _, _⟩
    simpa only [Set.mem_ofPred_eq, add_zero] using hr_r a
  add_mem' {x y} hx hy := by
    rcases isStablePreorder_iff.mp hr with ⟨hr_r, hr_t, hr_st⟩
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have hstep := (isAlgStable_iff.mp hr_st AddOpFunc.add)
      (x := ![a, y]) (y := ![a + x, y]) fun i ↦ by fin_cases i; exacts [hx, hr_r y]
    simp only [addLanguage_funMap_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.add_assoc] at hstep
    exact hr_t hy hstep

@[simp, grind =] theorem mem_posStepSubmonoid {r : ℕ → ℕ → Prop}
    (hr : IsStablePreorder addLanguage r) (a x : ℕ) :
    x ∈ posStepSubmonoid hr a ↔ r a (a + x) := by rfl

/-- Negative step submonoid $M^-_a = \{x \mid r\, (a + x)\, a\}$ of `ℕ` associated with an
`addLanguage`-stable preorder `r` (Lemma `\label{l:cp and spp on N}`). -/
def negStepSubmonoid {r : ℕ → ℕ → Prop} (hr : IsStablePreorder addLanguage r) (a : ℕ) :
    AddSubmonoid ℕ where
  carrier := { x : ℕ | r (a + x) a }
  zero_mem' := by
    rcases isStablePreorder_iff.mp hr with ⟨hr_r, _, _⟩
    simpa only [Set.mem_ofPred_eq, add_zero] using hr_r a
  add_mem' {x y} hx hy := by
    rcases isStablePreorder_iff.mp hr with ⟨hr_r, hr_t, hr_st⟩
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have hstep := (isAlgStable_iff.mp hr_st AddOpFunc.add)
      (x := ![a + x, y]) (y := ![a, y]) fun i ↦ by fin_cases i; exacts [hx, hr_r y]
    simp only [addLanguage_funMap_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.add_assoc] at hstep
    exact hr_t hstep hy

@[simp, grind =] theorem mem_negStepSubmonoid {r : ℕ → ℕ → Prop}
    (hr : IsStablePreorder addLanguage r) (a x : ℕ) :
    x ∈ negStepSubmonoid hr a ↔ r (a + x) a := by rfl

/-- Monotonicity of $M^+_a$ in `a` (`a ≤ b → M^+_a ≤ M^+_b`, Lemma `\label{l:cp and spp on N}`). -/
theorem posStepSubmonoid_mono {r : ℕ → ℕ → Prop} (hr : IsStablePreorder addLanguage r)
    {a b : ℕ} (hab : a ≤ b) : posStepSubmonoid hr a ≤ posStepSubmonoid hr b := by
  intro x hx; rw [mem_posStepSubmonoid] at hx ⊢
  rcases isStablePreorder_iff.mp hr with ⟨hr_r, _, hr_st⟩
  have hstep := (isAlgStable_iff.mp hr_st AddOpFunc.add)
    (x := ![a, b - a]) (y := ![a + x, b - a]) fun i ↦ by fin_cases i; exacts [hx, hr_r (b - a)]
  simp only [addLanguage_funMap_add, Matrix.cons_val_zero, Matrix.cons_val_one] at hstep
  have h1 : a + (b - a) = b := Nat.add_sub_of_le hab
  have h2 : a + x + (b - a) = b + x := by omega
  rwa [h1, h2] at hstep

/-- Monotonicity of $M^-_a$ in `a` (`a ≤ b → M^-_a ≤ M^-_b`, Lemma `\label{l:cp and spp on N}`). -/
theorem negStepSubmonoid_mono {r : ℕ → ℕ → Prop} (hr : IsStablePreorder addLanguage r)
    {a b : ℕ} (hab : a ≤ b) : negStepSubmonoid hr a ≤ negStepSubmonoid hr b := by
  intro x hx; rw [mem_negStepSubmonoid] at hx ⊢
  rcases isStablePreorder_iff.mp hr with ⟨hr_r, _, hr_st⟩
  have hstep := (isAlgStable_iff.mp hr_st AddOpFunc.add)
    (x := ![a + x, b - a]) (y := ![a, b - a]) fun i ↦ by fin_cases i; exacts [hx, hr_r (b - a)]
  simp only [addLanguage_funMap_add, Matrix.cons_val_zero, Matrix.cons_val_one] at hstep
  have h1 : a + (b - a) = b := Nat.add_sub_of_le hab
  have h2 : a + x + (b - a) = b + x := by omega
  rwa [h1, h2] at hstep

private theorem isStableOrder_nat_le_addLanguage :
    IsStableOrder addLanguage (fun x y : ℕ ↦ x ≤ y) := by
  rw [isStableOrder_iff, isStablePreorder_iff]
  refine ⟨⟨le_refl, fun {_ _ _} ↦ le_trans, isAlgStable_iff.mpr fun f x y h ↦ ?_⟩,
    fun {_ _} h₁ h₂ ↦ le_antisymm h₁ h₂⟩
  cases f; exact Nat.add_le_add (h 0) (h 1)

/-- Stable preorders on `ℕ` coincide for $\langle \mathbb{N}; +, \times \rangle$ and
$\langle \mathbb{N}; + \rangle$. -/
theorem isStablePreorder_addMulLanguage_nat_iff {r : ℕ → ℕ → Prop} :
    IsStablePreorder addMulLanguage r ↔ IsStablePreorder addLanguage r := by
  simp only [isStablePreorder_iff]; constructor
  · rintro ⟨hr_r, hr_t, hr_st⟩
    exact ⟨hr_r, hr_t, isAlgStable_iff.mpr fun f _ _ h ↦ by
      cases f; exact isAlgStable_iff.mp hr_st AddMulFunc.add h⟩
  · rintro ⟨hr_r, hr_t, hr_st⟩
    refine ⟨hr_r, hr_t, isAlgStable_iff.mpr fun f x y h ↦ ?_⟩
    cases f with
    | add => exact isAlgStable_iff.mp hr_st AddOpFunc.add h
    | mul =>
      have hmul_const : ∀ (n u v : ℕ), r u v → r (n * u) (n * v) := by
        intro n u v huv; induction n with
        | zero => simpa using hr_r 0
        | succ n ih =>
          simp only [Nat.add_mul, Nat.one_mul]
          exact isAlgStable_iff.mp hr_st AddOpFunc.add (x := ![n * u, u]) (y := ![n * v, v])
            fun i ↦ by fin_cases i <;> assumption
      have h0 : r (x 0 * x 1) (y 0 * x 1) := by
        rw [Nat.mul_comm (x 0) (x 1), Nat.mul_comm (y 0) (x 1)]
        exact hmul_const (x 1) (x 0) (y 0) (h 0)
      exact hr_t h0 (hmul_const (y 0) (x 1) (y 1) (h 1))

/-- Stable preorders on `ℕ` coincide for $\langle \mathbb{N}; + \rangle$ and
$\langle \mathbb{N}; \mathrm{Suc} \rangle$. -/
theorem isStablePreorder_addLanguage_nat_iff_succ {r : ℕ → ℕ → Prop} :
    IsStablePreorder addLanguage r ↔ IsStablePreorder succLanguage r := by
  simp only [isStablePreorder_iff]; constructor
  · rintro ⟨hr_r, hr_t, hr_st⟩
    refine ⟨hr_r, hr_t, isAlgStable_iff.mpr fun f x y h ↦ ?_⟩; cases f
    exact isAlgStable_iff.mp hr_st AddOpFunc.add (x := ![x 0, 1]) (y := ![y 0, 1]) fun i ↦ by
      fin_cases i; exacts [h 0, hr_r 1]
  · rintro ⟨hr_r, hr_t, hr_st⟩
    refine ⟨hr_r, hr_t, isAlgStable_iff.mpr fun f x y h ↦ ?_⟩; cases f
    have hadd_const : ∀ (n u v : ℕ), r u v → r (u + n) (v + n) := by
      intro n u v huv; induction n with
      | zero => simpa using huv
      | succ n ih =>
        have := isAlgStable_iff.mp hr_st SuccFunc.op (x := ![u + n]) (y := ![v + n])
          fun i ↦ by fin_cases i; exact ih
        simpa only [succLanguage_funMap_op, Matrix.cons_val_zero, Nat.succ_eq_add_one,
          Nat.add_assoc] using this
    have h0 : r (x 0 + x 1) (y 0 + x 1) := hadd_const (x 1) (x 0) (y 0) (h 0)
    have h1 : r (y 0 + x 1) (y 0 + y 1) := by
      rw [Nat.add_comm (y 0) (x 1), Nat.add_comm (y 0) (y 1)]
      exact hadd_const (y 0) (x 1) (y 1) (h 1)
    exact hr_t h0 h1

/-- On $\langle \mathbb{N}; + \rangle$, a unary map `f : ℕ → ℕ` preserves all stable preorders
iff it is monotone and congruence preserving (Theorem `\label{prop:miracle}`). -/
theorem isUnaryStablePreorderPreserving_addLanguage_nat_iff (f : ℕ → ℕ) :
    IsUnaryStablePreorderPreserving addLanguage f ↔
      Monotone f ∧ IsUnaryCongPreserving addLanguage f := by
  constructor
  · intro hf
    exact ⟨fun _ _ hxy ↦ isUnaryStablePreorderPreserving_iff.mp hf
        (isStableOrder_iff.mp isStableOrder_nat_le_addLanguage).1 hxy,
      hf.isUnaryCongPreserving⟩
  · rintro ⟨hmono, hcp⟩
    rw [isUnaryStablePreorderPreserving_iff_isUnaryStableOrderPreserving_of_total
      (fun x y : ℕ ↦ x ≤ y) isStableOrder_nat_le_addLanguage le_total f,
      isUnaryStableOrderPreserving_iff]
    obtain ⟨hdvd, ⟨c, hc⟩ | hover⟩ := (isUnaryCongPreserving_addLanguage_nat_iff f).mp hcp
    · intro r hr x y _; rw [hc x, hc y]
      exact (isStablePreorder_iff.mp (isStableOrder_iff.mp hr).1).1 c
    · have hdvd_nat : ∀ u v : ℕ, u ≤ v → (v - u) ∣ (f v - f u) := by
        intro u v huv; have hfuv := hmono huv; have hd := hdvd v u
        have h1 : ((v : ℤ) - u) = ((v - u : ℕ) : ℤ) := by omega
        have h2 : ((f v : ℤ) - f u) = ((f v - f u : ℕ) : ℤ) := by omega
        rw [h1, h2] at hd; exact Int.ofNat_dvd.mp hd
      intro r hr a b hab; have hpre := (isStableOrder_iff.mp hr).1
      rcases le_total a b with hle | hge
      · have hdiff : b - a ∈ posStepSubmonoid hpre a := by
          rw [mem_posStepSubmonoid, Nat.add_sub_of_le hle]; exact hab
        obtain ⟨m, hm⟩ := hdvd_nat a b hle
        have hmem_a : f b - f a ∈ posStepSubmonoid hpre a := by
          rw [hm, mul_comm, ← smul_eq_mul]; exact nsmul_mem hdiff m
        have hmem_fa := posStepSubmonoid_mono hpre (hover a) hmem_a
        rwa [mem_posStepSubmonoid, Nat.add_sub_of_le (hmono hle)] at hmem_fa
      · have hdiff : a - b ∈ negStepSubmonoid hpre b := by
          rw [mem_negStepSubmonoid, Nat.add_sub_of_le hge]; exact hab
        obtain ⟨m, hm⟩ := hdvd_nat b a hge
        have hmem_b : f a - f b ∈ negStepSubmonoid hpre b := by
          rw [hm, mul_comm, ← smul_eq_mul]; exact nsmul_mem hdiff m
        have hmem_fb := negStepSubmonoid_mono hpre (hover b) hmem_b
        rwa [mem_negStepSubmonoid, Nat.add_sub_of_le (hmono hge)] at hmem_fb

/-- On $\langle \mathbb{N}; +, \times \rangle$, a unary map `f : ℕ → ℕ` preserves all stable
preorders iff it is monotone and congruence preserving (Theorem `\label{prop:miracle}`). -/
theorem isUnaryStablePreorderPreserving_addMulLanguage_nat_iff (f : ℕ → ℕ) :
    IsUnaryStablePreorderPreserving addMulLanguage f ↔
      Monotone f ∧ IsUnaryCongPreserving addMulLanguage f := by
  have hsp : IsUnaryStablePreorderPreserving addMulLanguage f ↔
      IsUnaryStablePreorderPreserving addLanguage f := by
    simp only [isUnaryStablePreorderPreserving_iff, isStablePreorder_addMulLanguage_nat_iff]
  rw [hsp, isUnaryStablePreorderPreserving_addLanguage_nat_iff,
    isUnaryCongPreserving_addMulLanguage_nat_iff]

/-- On $\langle \mathbb{N}; \mathrm{Suc} \rangle$, a unary map `f : ℕ → ℕ` preserves all stable
preorders iff it is monotone and congruence preserving. -/
theorem isUnaryStablePreorderPreserving_succLanguage_nat_iff (f : ℕ → ℕ) :
    IsUnaryStablePreorderPreserving succLanguage f ↔
      Monotone f ∧ IsUnaryCongPreserving succLanguage f := by
  have hsp : IsUnaryStablePreorderPreserving succLanguage f ↔
      IsUnaryStablePreorderPreserving addLanguage f := by
    simp only [isUnaryStablePreorderPreserving_iff, ← isStablePreorder_addLanguage_nat_iff_succ]
  rw [hsp, isUnaryStablePreorderPreserving_addLanguage_nat_iff,
    isUnaryCongPreserving_addLanguage_nat_iff_succ]

end MonotonicityAndStablePreorders

end Papers.arxiv_2608_22424
