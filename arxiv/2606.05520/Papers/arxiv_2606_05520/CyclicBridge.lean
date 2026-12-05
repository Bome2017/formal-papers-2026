module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cohomology of Trivial Linear Cycle Sets", arXiv:2606.05520 (v1),
   https://arxiv.org/abs/2606.05520. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05520.Cohomology
public import Papers.arxiv_2606_05520.EndomorphismReduction

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Cyclic Cohomology Bridge and Prime-Power Extension Cycle Sets

Formalization of Subsection 1.5 (`\label{sub 1.11}`, lines 425–463) and the concrete prime-power
extension linear cycle set $E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft}$ (Section 2,
lines 597–623) of `cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex` (`arXiv:2606.05520v1`),
under standard Lean axioms.

## Main declarations

- Cyclic actions & classification: `cyclicActH`, `cyclicActI`,
  `isAdmissibleAction_cyclic_of_isCyclicEndPair`, `isAdmissibleAction_cyclic_iff`,
  `existsUnique_cyclicEndPair_of_isAdmissibleAction`.
- Cocycle map & $\overline{T}$ isomorphism: `alphaCocycleTriv`, `fCocycleTriv`,
  `isFactorSystem_cyclic`, `cyclicCocycleHom`, `cyclicCoboundary1`, `cyclicCocycleHom_SEnd`,
  `TBarHom`, `TBarEquiv`.
- Prime-power specialization: `primePowerActH`, `primePowerActI`, `fCocycleZp`,
  `isAdmissibleAction_primePower`, `primePowerCocycleHom`, `h2ModelZpEquivH2`,
  `h2ModelZpEquivExt`, `fCocycleZp_eq_mul_one`, `isFactorSystem_primePower`.
- Concrete extension: `ExtCycleSet`, `extCycleSetEquivBuilt`, `extElem`, `w1`, `extElem_add`,
  `nsmul_extElem_zero`, `nsmul_w1`, `pow_mul_w1`, `extElem_eq_add_nsmul_w1`, `extElem_lcdot`,
  `mem_socle_extCycleSet_iff`, `mem_socle_extCycleSet_iff_one`, `mem_center_extCycleSet_iff`,
  `extEquivProd`, `natCard_extCycleSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05520

open LeftBrace (LinearCycleSet TrivialLinearCycleSet LinearCycleSetHom LinearCycleSetEquiv)

universe u

/-! ### Private algebraic helpers -/

private lemma end_add_apply' {I : Type u} [AddCommGroup I] (f g : AddMonoid.End I) (x : I) :
    (f + g) x = f x + g x := rfl
private lemma end_sub_apply' {I : Type u} [AddCommGroup I] (f g : AddMonoid.End I) (x : I) :
    (f - g) x = f x - g x := rfl
private lemma end_mul_apply' {I : Type u} [AddCommGroup I] (f g : AddMonoid.End I) (x : I) :
    (f * g) x = f (g x) := rfl
private lemma end_nsmul_apply' {I : Type u} [AddCommGroup I] (n : ℕ) (f : AddMonoid.End I)
    (x : I) : (n • f) x = n • f x := rfl
private lemma end_sum_apply' {I ι : Type*} [AddCommGroup I] (s : Finset ι)
    (f : ι → AddMonoid.End I) (x : I) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, end_add_apply', ih]

private lemma pow_mod_eq_of_pow_eq_one {R : Type*} [Monoid R] {A : R} {d : ℕ}
    (hA : A ^ d = 1) (m : ℕ) : A ^ (m % d) = A ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, hA, one_pow, one_mul]
private lemma nsmul_mod_eq_of_nsmul_eq_zero {I : Type u} [AddCommGroup I] {d : ℕ} {x : I}
    (hx : d • x = 0) (m : ℕ) : (m % d) • x = m • x := by
  conv_rhs => rw [← Nat.div_add_mod m d, add_smul, mul_comm, mul_smul, hx, smul_zero, zero_add]
private lemma mul_pow_of_comm_rel {R : Type*} [Ring R] {A B : R}
    (hbab : B * A - A * B = B * A * B) (k : ℕ) :
    B * A ^ k = A ^ k * B + k • (B * A ^ k * B) := by
  have h1 : B * (A - A * B) = A * B := by rw [mul_sub, ← mul_assoc, ← hbab]; abel
  have hpow : B * (A - A * B) ^ k = A ^ k * B := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, h1, ← mul_assoc, ← pow_succ]
  rw [sub_mul_pow_of_comm_rel hbab k, mul_sub, mul_smul_comm, ← mul_assoc] at hpow
  exact eq_of_sub_eq_zero (by rw [← hpow]; abel)

private lemma zmod_val_one_of_one_lt {d : ℕ} (hd : 1 < d) : (1 : ZMod d).val = 1 :=
  have : Fact (1 < d) := ⟨hd⟩; ZMod.val_one d
private lemma zmod_val_add_lt {d : ℕ} [NeZero d] {a b : ZMod d} (h : a.val + b.val < d) :
    (a + b).val = a.val + b.val := by rw [ZMod.val_add, Nat.mod_eq_of_lt h]
private lemma zmod_val_add_ge {d : ℕ} [NeZero d] {a b : ZMod d} (h : d ≤ a.val + b.val) :
    (a + b).val + d = a.val + b.val := by
  have ha := ZMod.val_lt a; have hb := ZMod.val_lt b
  rw [ZMod.val_add, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
private lemma ofAdd_val_eq {d : ℕ} [NeZero d] (h : TrivialLinearCycleSet (ZMod d)) :
    TrivialLinearCycleSet.ofAdd (h.toAdd.val : ZMod d) = h := TrivialLinearCycleSet.ext (by simp)
private lemma ofAdd_zero_eq {d : ℕ} : TrivialLinearCycleSet.ofAdd ((0 : ℕ) : ZMod d) = 0 :=
  TrivialLinearCycleSet.ext (by simp)
private lemma ofAdd_succ_eq {d : ℕ} (k : ℕ) :
    TrivialLinearCycleSet.ofAdd ((k + 1 : ℕ) : ZMod d) =
      TrivialLinearCycleSet.ofAdd (k : ZMod d) + TrivialLinearCycleSet.ofAdd 1 :=
  TrivialLinearCycleSet.ext (by simp)
private lemma ofAdd_d_sub_one_add_one {d : ℕ} (hd : 1 ≤ d) :
    TrivialLinearCycleSet.ofAdd ((d - 1 : ℕ) : ZMod d) +
      TrivialLinearCycleSet.ofAdd (1 : ZMod d) = 0 :=
  TrivialLinearCycleSet.ext (by simp [← Nat.cast_add_one, Nat.sub_add_cancel hd])

private lemma geomSum_add {R : Type*} [Ring R] (D : R) (m n : ℕ) :
    ∑ j ∈ Finset.range (m + n), D ^ j =
      (∑ j ∈ Finset.range m, D ^ j) + D ^ m * (∑ j ∈ Finset.range n, D ^ j) := by
  rw [Finset.sum_range_add, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ pow_add D m j)
private lemma geomSum_succ_left {R : Type*} [Ring R] (D : R) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), D ^ j = 1 + D * (∑ j ∈ Finset.range n, D ^ j) := by
  rw [Nat.add_comm, geomSum_add]; simp
private lemma eq_of_sub_eq_bridge {G : Type*} [AddCommGroup G] {a b c d : G}
    (h : c = d) (hab : a - b = c - d) : a = b := by
  rw [h, sub_self] at hab; exact sub_eq_zero.mp hab

/-! ### Part 1: Cyclic actions from `(A, B)` and classification -/

section CyclicActions

variable {I : Type u} [AddCommGroup I]

/-- Left cyclic action $h \blackdiamond y = A^{h.\mathrm{val}} y$. -/
def cyclicActH (d : ℕ) (A : AddMonoid.End I) (h : TrivialLinearCycleSet (ZMod d)) (y : I) : I :=
  (A ^ h.toAdd.val) y

/-- Unapplied definitional equality for `cyclicActH`. -/
theorem cyclicActH_def (d : ℕ) (A : AddMonoid.End I) :
    cyclicActH d A = fun h y ↦ (A ^ h.toAdd.val) y := by rfl

/-- Pointwise evaluation of `cyclicActH`. -/
@[simp, grind =]
theorem cyclicActH_apply (d : ℕ) (A : AddMonoid.End I) (h : TrivialLinearCycleSet (ZMod d))
    (y : I) : cyclicActH d A h y = (A ^ h.toAdd.val) y := by rfl

/-- Right cyclic action $y \Yleft h = h.\mathrm{val} \cdot B y$. -/
def cyclicActI (d : ℕ) (B : AddMonoid.End I) (y : I) (h : TrivialLinearCycleSet (ZMod d)) : I :=
  h.toAdd.val • B y

/-- Unapplied definitional equality for `cyclicActI`. -/
theorem cyclicActI_def (d : ℕ) (B : AddMonoid.End I) :
    cyclicActI d B = fun y h ↦ h.toAdd.val • B y := by rfl

/-- Pointwise evaluation of `cyclicActI`. -/
@[simp, grind =]
theorem cyclicActI_apply (d : ℕ) (B : AddMonoid.End I) (y : I)
    (h : TrivialLinearCycleSet (ZMod d)) : cyclicActI d B y h = h.toAdd.val • B y := by rfl

/-- Under `IsCyclicEndPair d A B` ($d \ne 0$), `(cyclicActH d A, cyclicActI d B)` is admissible. -/
theorem isAdmissibleAction_cyclic_of_isCyclicEndPair {d : ℕ} [NeZero d]
    {A B : AddMonoid.End I} (hPair : IsCyclicEndPair d A B) :
    IsAdmissibleAction (cyclicActH d A) (cyclicActI d B) := by
  obtain ⟨hAd, _, hdB, hbab⟩ := isCyclicEndPair_iff.mp hPair
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hhdB : ∀ x : I, d • B x = 0 := fun x ↦ by
    simpa only [end_nsmul_apply', AddMonoid.End.zero_apply] using DFunLike.congr_fun hdB x
  have hAinv_l : A ^ (d - 1) * A = 1 := by rw [← pow_succ, Nat.sub_add_cancel hd_pos, hAd]
  have hAinv_r : A * A ^ (d - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hd_pos, hAd]
  refine
    { zero_actH := fun _ ↦ by simp
      actH_add := fun h y z ↦ map_add (A ^ h.toAdd.val) y z
      bijective_actH := fun h ↦ Function.bijective_iff_has_inverse.mpr
        ⟨fun y ↦ ((A ^ (d - 1)) ^ h.toAdd.val) y, fun y ↦ by
          change ((A ^ (d - 1)) ^ h.toAdd.val * A ^ h.toAdd.val) y = y
          rw [← (Commute.pow_left (Commute.refl A) (d - 1)).mul_pow, hAinv_l, one_pow,
            AddMonoid.End.one_apply],
        fun y ↦ by
          change (A ^ h.toAdd.val * (A ^ (d - 1)) ^ h.toAdd.val) y = y
          rw [← (Commute.pow_right (Commute.refl A) (d - 1)).mul_pow, hAinv_r, one_pow,
            AddMonoid.End.one_apply]⟩
      add_actH := fun h₁ h₂ z ↦ by
        simp only [cyclicActH_apply, TrivialLinearCycleSet.lcdot_eq,
          TrivialLinearCycleSet.toAdd_add, ZMod.val_add]
        rw [pow_mod_eq_of_pow_eq_one hAd, Nat.add_comm, pow_add, end_mul_apply']
      actI_zero_right := fun _ ↦ by simp, zero_actI := fun _ ↦ by simp
      add_actI := fun _ _ _ ↦ by simp [map_add, smul_add]
      actI_add := fun y l₁ l₂ ↦ by
        simp only [cyclicActI_apply, TrivialLinearCycleSet.toAdd_add, ZMod.val_add]
        rw [nsmul_mod_eq_of_nsmul_eq_zero (hhdB y), add_smul]
      actI_lcdot := fun m n w ↦ by
        simp only [cyclicActI_apply, cyclicActH_apply, TrivialLinearCycleSet.lcdot_eq]
        have hcomm := DFunLike.congr_fun (mul_pow_of_comm_rel hbab m.toAdd.val) w
        simp only [end_mul_apply', end_add_apply', end_nsmul_apply'] at hcomm
        have h1 := congrArg (n.toAdd.val • ·) hcomm; simp only [smul_add] at h1
        rw [h1, map_nsmul, map_nsmul, map_nsmul, smul_comm n.toAdd.val m.toAdd.val] }

/-- For $d > 1$, `(cyclicActH d A, cyclicActI d B)` is admissible iff `IsCyclicEndPair d A B`. -/
theorem isAdmissibleAction_cyclic_iff {d : ℕ} (hd : 1 < d) (A B : AddMonoid.End I) :
    IsAdmissibleAction (cyclicActH d A) (cyclicActI d B) ↔ IsCyclicEndPair d A B := by
  have : NeZero d := ⟨by omega⟩
  refine ⟨fun hAct ↦ ?_, isAdmissibleAction_cyclic_of_isCyclicEndPair⟩
  rw [isCyclicEndPair_iff_three]
  have h1val : (1 : ZMod d).val = 1 := zmod_val_one_of_one_lt hd
  have hd1val : ((d - 1 : ℕ) : ZMod d).val = d - 1 := ZMod.val_natCast_of_lt (by omega)
  let e₁ : TrivialLinearCycleSet (ZMod d) := TrivialLinearCycleSet.ofAdd 1
  let eLast : TrivialLinearCycleSet (ZMod d) := TrivialLinearCycleSet.ofAdd ((d - 1 : ℕ) : ZMod d)
  have hsum0 : eLast + e₁ = 0 := ofAdd_d_sub_one_add_one (by omega)
  refine ⟨?_, ?_, ?_⟩
  · ext z; have h := hAct.add_actH eLast e₁ z; rw [hsum0, hAct.zero_actH] at h
    simp only [cyclicActH_apply, TrivialLinearCycleSet.lcdot_eq, eLast, e₁, h1val, hd1val,
      pow_one] at h
    change (A ^ d) z = z
    rw [← Nat.sub_add_cancel (show 1 ≤ d by omega), pow_succ', end_mul_apply']; exact h.symm
  · ext y; have h := hAct.actI_add y eLast e₁; rw [hsum0, hAct.actI_zero_right] at h
    simp only [cyclicActI_apply, eLast, e₁, h1val, hd1val, one_smul] at h
    change d • B y = 0
    rw [← Nat.sub_add_cancel (show 1 ≤ d by omega), succ_nsmul]; exact h.symm
  · ext w; have h := hAct.actI_lcdot e₁ e₁ w
    simp only [cyclicActI_apply, cyclicActH_apply, TrivialLinearCycleSet.lcdot_eq, e₁, h1val,
      pow_one, one_smul] at h
    change B (A w) - A (B w) = B (A (B w)); exact eq_of_sub_eq_bridge h (by abel)

/-- Classification of admissible actions of `TrivialLinearCycleSet (ZMod d)` on $I$ ($d \ne 0$). -/
theorem existsUnique_cyclicEndPair_of_isAdmissibleAction {d : ℕ} [NeZero d]
    {actH : TrivialLinearCycleSet (ZMod d) → I → I} {actI : I → TrivialLinearCycleSet (ZMod d) → I}
    (hAct : IsAdmissibleAction actH actI) :
    ∃! p : AddMonoid.End I × AddMonoid.End I,
      IsCyclicEndPair d p.1 p.2 ∧ actH = cyclicActH d p.1 ∧ actI = cyclicActI d p.2 := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  by_cases hd1 : d = 1
  · subst hd1; refine ⟨(1, 0), ⟨by simp [isCyclicEndPair_iff], ?_, ?_⟩, ?_⟩
    · funext h y; rw [show h = 0 from TrivialLinearCycleSet.ext (Subsingleton.elim _ _)]
      simp [hAct.zero_actH]
    · funext y h; rw [show h = 0 from TrivialLinearCycleSet.ext (Subsingleton.elim _ _)]
      simp [hAct.actI_zero_right]
    · rintro ⟨A', B'⟩ ⟨hP', _, _⟩; obtain ⟨hA', _, hB', _⟩ := isCyclicEndPair_iff.mp hP'
      simp only [pow_one, one_smul] at hA' hB'; exact Prod.ext hA' hB'
  · have hd : 1 < d := by omega
    have h1val : (1 : ZMod d).val = 1 := zmod_val_one_of_one_lt hd
    let mk (k : ℕ) : TrivialLinearCycleSet (ZMod d) := TrivialLinearCycleSet.ofAdd (k : ZMod d)
    let e₁ : TrivialLinearCycleSet (ZMod d) := TrivialLinearCycleSet.ofAdd 1
    let A : AddMonoid.End I := AddMonoidHom.mk' (actH e₁) (hAct.actH_add e₁)
    let B : AddMonoid.End I := AddMonoidHom.mk' (actI · e₁) (fun y₁ y₂ ↦ hAct.add_actI y₁ y₂ e₁)
    have hH_nat : ∀ k y, actH (mk k) y = (A ^ k) y := fun k ↦ by
      induction k with
      | zero => intro y; rw [show mk 0 = 0 from ofAdd_zero_eq, hAct.zero_actH]; rfl
      | succ k ih =>
        intro y; rw [show mk (k + 1) = mk k + e₁ from ofAdd_succ_eq k, hAct.add_actH,
          TrivialLinearCycleSet.lcdot_eq, ih, pow_succ', end_mul_apply']; rfl
    have hI_nat : ∀ k y, actI y (mk k) = k • B y := fun k ↦ by
      induction k with
      | zero => intro y; rw [show mk 0 = 0 from ofAdd_zero_eq, hAct.actI_zero_right, zero_smul]
      | succ k ih =>
        intro y; rw [show mk (k + 1) = mk k + e₁ from ofAdd_succ_eq k, hAct.actI_add, ih,
          succ_nsmul]; rfl
    have hH_eq : actH = cyclicActH d A := funext fun h ↦ funext fun y ↦ by
      conv_lhs => rw [← ofAdd_val_eq h]
      exact hH_nat h.toAdd.val y
    have hI_eq : actI = cyclicActI d B := funext fun y ↦ funext fun h ↦ by
      conv_lhs => rw [← ofAdd_val_eq h]
      exact hI_nat h.toAdd.val y
    have hPair : IsCyclicEndPair d A B := by
      rw [← isAdmissibleAction_cyclic_iff hd A B, ← hH_eq, ← hI_eq]; exact hAct
    refine ⟨(A, B), ⟨hPair, hH_eq, hI_eq⟩, ?_⟩
    rintro ⟨A', B'⟩ ⟨_, hH', hI'⟩
    refine Prod.ext (AddMonoidHom.ext fun y ↦ ?_) (AddMonoidHom.ext fun y ↦ ?_)
    · have h := congrFun (congrFun (hH'.symm.trans hH_eq) e₁) y
      simp only [cyclicActH_apply, e₁, h1val, pow_one] at h; exact h
    · have h := congrFun (congrFun (hI'.symm.trans hI_eq) y) e₁
      simp only [cyclicActI_apply, e₁, h1val, one_smul] at h; exact h

end CyclicActions

/-! ### Part 2: Cyclic cocycle map and cohomology isomorphism $\overline{T}$ -/

section CyclicCohomology

variable {I : Type u} [AddCommGroup I]

/-- Lift of `alphaCocycle d γ` to `TrivialLinearCycleSet (ZMod d)`. -/
def alphaCocycleTriv (d : ℕ) (γ : I) (h l : TrivialLinearCycleSet (ZMod d)) : I :=
  alphaCocycle d γ h.toAdd l.toAdd

/-- Unapplied definitional equality for `alphaCocycleTriv`. -/
theorem alphaCocycleTriv_def (d : ℕ) (γ : I) :
    alphaCocycleTriv d γ = fun h l ↦ alphaCocycle d γ h.toAdd l.toAdd := by rfl

/-- Pointwise evaluation of `alphaCocycleTriv`. -/
@[simp, grind =]
theorem alphaCocycleTriv_apply (d : ℕ) (γ : I) (h l : TrivialLinearCycleSet (ZMod d)) :
    alphaCocycleTriv d γ h l = alphaCocycle d γ h.toAdd l.toAdd := by rfl

/-- Lift of `fCocycle d A B f₀` to `TrivialLinearCycleSet (ZMod d)`. -/
def fCocycleTriv (d : ℕ) (A B : AddMonoid.End I) (f₀ : I)
    (h l : TrivialLinearCycleSet (ZMod d)) : I :=
  fCocycle d A B f₀ h.toAdd l.toAdd

/-- Unapplied definitional equality for `fCocycleTriv`. -/
theorem fCocycleTriv_def (d : ℕ) (A B : AddMonoid.End I) (f₀ : I) :
    fCocycleTriv d A B f₀ = fun h l ↦ fCocycle d A B f₀ h.toAdd l.toAdd := by rfl

/-- Pointwise evaluation of `fCocycleTriv`. -/
@[simp, grind =]
theorem fCocycleTriv_apply (d : ℕ) (A B : AddMonoid.End I) (f₀ : I)
    (h l : TrivialLinearCycleSet (ZMod d)) :
    fCocycleTriv d A B f₀ h l = fCocycle d A B f₀ h.toAdd l.toAdd := by rfl

private lemma alphaCocycle_assoc {d : ℕ} [NeZero d] (γ : I) (h l m : ZMod d) :
    alphaCocycle d γ h l + alphaCocycle d γ (h + l) m =
      alphaCocycle d γ l m + alphaCocycle d γ h (l + m) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hq : ∀ x y : ZMod d, alphaCocycle d γ x y = ((x.val + y.val) / d) • γ := fun x y ↦ by
    have hx := ZMod.val_lt x; have hy := ZMod.val_lt y; rw [alphaCocycle_apply]
    split_ifs with hle
    · rw [show x.val + y.val = (x.val + y.val - d) + d by omega, Nat.add_div_right _ hd_pos,
        Nat.div_eq_of_lt (by omega), zero_add, one_smul]
    · rw [Nat.div_eq_of_lt (by omega), zero_smul]
  have hdiv : ∀ x y z : ZMod d,
      (x.val + y.val) / d + ((x + y).val + z.val) / d = (x.val + y.val + z.val) / d := by
    intro x y z
    have hsplit : x.val + y.val + z.val = ((x + y).val + z.val) + d * ((x.val + y.val) / d) := by
      rw [ZMod.val_add]; have := Nat.div_add_mod (x.val + y.val) d; omega
    rw [hsplit, Nat.add_mul_div_left _ _ hd_pos, Nat.add_comm]
  rw [hq, hq, hq, hq, ← add_smul, ← add_smul, hdiv h l m]
  have hr := hdiv l m h
  rw [add_comm (l + m).val h.val, show l.val + m.val + h.val = h.val + l.val + m.val by omega] at hr
  rw [hr]

/-- For `(A, B)` with `IsCyclicEndPair d A B` and `(γ, f₀) ∈ ker(T₁) ⊓ ker(T₂)`,
`(alphaCocycleTriv d γ, fCocycleTriv d A B f₀)` is a factor system. -/
theorem isFactorSystem_cyclic {d : ℕ} [NeZero d] {A B : AddMonoid.End I}
    (hPair : IsCyclicEndPair d A B) {x : I × I}
    (hx : x ∈ (T1End d A).ker ⊓ (T2End d A B).ker) :
    IsFactorSystem (cyclicActH d A) (cyclicActI d B)
      (alphaCocycleTriv d x.1) (fCocycleTriv d A B x.2) := by
  rcases x with ⟨γ, f₀⟩
  obtain ⟨hAd, _, hdB, hbab⟩ := isCyclicEndPair_iff.mp hPair
  obtain ⟨hT1, hT2⟩ := AddSubgroup.mem_inf.mp hx
  rw [AddMonoidHom.mem_ker, T1End_apply] at hT1; rw [AddMonoidHom.mem_ker, T2End_apply] at hT2
  have hhdB : ∀ y : I, d • B y = 0 := fun y ↦ by
    simpa only [end_nsmul_apply', AddMonoid.End.zero_apply] using DFunLike.congr_fun hdB y
  have hAγ : A γ = γ + d • f₀ := by
    simp only [end_sub_apply', AddMonoid.End.one_apply] at hT1
    exact eq_of_sub_eq_bridge hT1.symm (by abel)
  have hBA_pow_γ : ∀ k : ℕ, B ((A ^ k) γ) = B γ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, end_mul_apply', hAγ, map_add, map_add, map_nsmul, map_nsmul, hhdB, add_zero, ih]
  set D : AddMonoid.End I := A + B * A
  have hDd : D ^ d = 1 := by rw [add_mul_pow_of_comm_rel hbab d, hAd, mul_one, hdB, add_zero]
  have hPd : ∑ j ∈ Finset.range d, (D ^ j) f₀ = B γ := by
    have hop := DFunLike.congr_fun (geom_sum_add_mul_eq_T2_operator d hbab) f₀
    simp only [end_add_apply', end_mul_apply', end_sum_apply', end_nsmul_apply'] at hop
    rw [show ∑ j ∈ Finset.range d, (D ^ j) f₀ =
        ∑ j ∈ Finset.range d, ((A + B * A) ^ j) f₀ from rfl, ← hop]
    exact sub_eq_zero.mp hT2
  have hd_geom : ∀ k : ℕ, d • (∑ j ∈ Finset.range k, (D ^ j) f₀) = (A ^ k) γ - γ := fun k ↦ by
    have hterm : ∀ j : ℕ, d • (D ^ j) f₀ = (A ^ j) (d • f₀) := fun j ↦ by
      rw [add_mul_pow_of_comm_rel hbab j, end_add_apply', end_nsmul_apply', smul_add,
        end_mul_apply', smul_comm d j, hhdB, smul_zero, add_zero, map_nsmul]
    have hsum : ∑ j ∈ Finset.range k, d • (D ^ j) f₀ =
        ∑ j ∈ Finset.range k, ((A ^ (j + 1)) γ - (A ^ j) γ) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hterm j, pow_succ, end_mul_apply', hAγ, map_add]; abel
    rw [Finset.smul_sum, hsum, Finset.sum_range_sub (fun j ↦ (A ^ j) γ) k, pow_zero,
      AddMonoid.End.one_apply]
  refine
    { β_zero_right := fun h ↦ alphaCocycle_zero_right d γ h.toAdd
      zero_β := fun l ↦ alphaCocycle_zero_left d γ l.toAdd
      f_zero_right := fun h ↦ fCocycle_zero_right d A B f₀ h.toAdd
      zero_f := fun l ↦ fCocycle_zero_left d A B f₀ l.toAdd
      β_comm := fun _ _ ↦ by simp only [alphaCocycleTriv_apply, alphaCocycle_apply, Nat.add_comm]
      β_assoc := fun h l m ↦ alphaCocycle_assoc γ h.toAdd l.toAdd m.toAdd
      lcdot_add_compat := fun h l₁ l₂ ↦ ?_, add_lcdot_compat := fun h₁ h₂ l ↦ ?_ }
  · simp only [cyclicActH_apply, alphaCocycleTriv_apply, alphaCocycle_apply, fCocycleTriv_apply,
      TrivialLinearCycleSet.lcdot_eq, TrivialLinearCycleSet.toAdd_add, fCocycle_eq_geom_sum d hbab]
    split_ifs with hle
    · set S : I := ∑ j ∈ Finset.range h.toAdd.val, (D ^ j) f₀
      have hsm : (l₁.toAdd + l₂.toAdd).val • S + d • S = l₁.toAdd.val • S + l₂.toAdd.val • S := by
        rw [← add_smul, ← add_smul, zmod_val_add_ge hle]
      rw [hd_geom h.toAdd.val] at hsm; exact eq_of_sub_eq_bridge hsm (by abel)
    · rw [zmod_val_add_lt (Nat.lt_of_not_ge hle), map_zero, zero_add, add_zero, add_smul]
  · simp only [cyclicActH_apply, cyclicActI_apply, alphaCocycleTriv_apply, alphaCocycle_apply,
      fCocycleTriv_apply, TrivialLinearCycleSet.lcdot_eq, TrivialLinearCycleSet.toAdd_add,
      fCocycle_eq_geom_sum d hbab]
    set S₁ : I := ∑ j ∈ Finset.range h₁.toAdd.val, (D ^ j) f₀
    set S₂ : I := ∑ j ∈ Finset.range h₂.toAdd.val, (D ^ j) f₀
    have hrhs : (A ^ h₂.toAdd.val) (l.toAdd.val • S₁) + l.toAdd.val • S₂ +
        l.toAdd.val • B ((A ^ h₂.toAdd.val) (h₂.toAdd.val • S₁)) =
        l.toAdd.val • ∑ j ∈ Finset.range (h₁.toAdd.val + h₂.toAdd.val), (D ^ j) f₀ := by
      rw [map_nsmul, map_nsmul, map_nsmul, ← smul_add, ← smul_add]; congr 1
      have hDpow : (A ^ h₂.toAdd.val) S₁ + h₂.toAdd.val • B ((A ^ h₂.toAdd.val) S₁) =
          (D ^ h₂.toAdd.val) S₁ := by
        rw [add_mul_pow_of_comm_rel hbab h₂.toAdd.val, end_add_apply', end_nsmul_apply',
          end_mul_apply']
      have hgeom : S₂ + (D ^ h₂.toAdd.val) S₁ =
          ∑ j ∈ Finset.range (h₁.toAdd.val + h₂.toAdd.val), (D ^ j) f₀ := by
        rw [Nat.add_comm h₁.toAdd.val h₂.toAdd.val]
        simpa only [end_add_apply', end_mul_apply', end_sum_apply'] using
          (DFunLike.congr_fun (geomSum_add D h₂.toAdd.val h₁.toAdd.val) f₀).symm
      rw [← hgeom, ← hDpow]; abel
    rw [hrhs]
    split_ifs with hle
    · rw [hBA_pow_γ, ← zmod_val_add_ge hle, ← smul_add]; congr 1
      have h := DFunLike.congr_fun (geomSum_add D d (h₁.toAdd + h₂.toAdd).val) f₀
      simp only [end_add_apply', end_mul_apply', end_sum_apply', hDd, AddMonoid.End.one_apply] at h
      rw [Nat.add_comm (h₁.toAdd + h₂.toAdd).val d, h, hPd, add_comm]
    · rw [zmod_val_add_lt (Nat.lt_of_not_ge hle), map_zero, map_zero, smul_zero, add_zero]

/-- Cocycle homomorphism $T : \ker(T_1) \cap \ker(T_2) \to \widehat{Z}_N^2(\mathbb{Z}_d, I)$
sending $(\gamma, \mathfrak{f}_0) \mapsto (\alpha_\gamma, -f_{\mathfrak{f}_0})$. -/
def cyclicCocycleHom {d : ℕ} [NeZero d] {A B : AddMonoid.End I} (hPair : IsCyclicEndPair d A B) :
    ↥((T1End d A).ker ⊓ (T2End d A B).ker) →+
      Cocycle2 (isAdmissibleAction_cyclic_of_isCyclicEndPair hPair) where
  toFun x :=
    ⟨{ fst := alphaCocycleTriv d x.1.1, snd := -fCocycleTriv d A B x.1.2
       fst_zero_right := fun h ↦ alphaCocycle_zero_right d x.1.1 h.toAdd
       zero_fst := fun l ↦ alphaCocycle_zero_left d x.1.1 l.toAdd
       snd_zero_right := fun _ ↦ by simp, zero_snd := fun _ ↦ by simp },
      by rw [mem_cocycle2_iff, neg_neg]; exact isFactorSystem_cyclic hPair x.2⟩
  map_zero' := by
    apply Subtype.ext; ext h l
    · simp [alphaCocycleTriv_apply, alphaCocycle_apply]
    · simp [fCocycleTriv_apply, fCocycle_apply]
  map_add' x y := by
    apply Subtype.ext; ext h l
    · simp only [AddSubgroup.coe_add, Cochain2.add_fst_apply, alphaCocycleTriv_apply,
        alphaCocycle_apply, Prod.fst_add]; split_ifs <;> simp
    · simp only [AddSubgroup.coe_add, Cochain2.add_snd_apply, Pi.neg_apply, fCocycleTriv_apply,
        fCocycle_apply, Prod.snd_add, map_add, smul_add, Finset.sum_add_distrib]; abel

/-- First coordinate of `cyclicCocycleHom`. -/
@[simp, grind =]
theorem cyclicCocycleHom_coe_fst {d : ℕ} [NeZero d] {A B : AddMonoid.End I}
    (hPair : IsCyclicEndPair d A B) (x : ↥((T1End d A).ker ⊓ (T2End d A B).ker))
    (h l : TrivialLinearCycleSet (ZMod d)) :
    ((cyclicCocycleHom hPair x : Cocycle2 _) : Cochain2 _ I).fst h l =
      alphaCocycleTriv d x.1.1 h l := by rfl

/-- Second coordinate of `cyclicCocycleHom`. -/
@[simp, grind =]
theorem cyclicCocycleHom_coe_snd {d : ℕ} [NeZero d] {A B : AddMonoid.End I}
    (hPair : IsCyclicEndPair d A B) (x : ↥((T1End d A).ker ⊓ (T2End d A B).ker))
    (h l : TrivialLinearCycleSet (ZMod d)) :
    ((cyclicCocycleHom hPair x : Cocycle2 _) : Cochain2 _ I).snd h l =
      -fCocycleTriv d A B x.1.2 h l := by rfl

/-- Normalized $1$-cochain $\varphi_t(h) = h.\mathrm{val} \cdot t$. -/
def cyclicCoboundary1 (d : ℕ) (t : I) : Cochain1 (TrivialLinearCycleSet (ZMod d)) I where
  toFun h := h.toAdd.val • t; map_zero' := by simp

/-- Pointwise evaluation of `cyclicCoboundary1`. -/
@[simp, grind =]
theorem cyclicCoboundary1_apply (d : ℕ) (t : I) (h : TrivialLinearCycleSet (ZMod d)) :
    cyclicCoboundary1 d t h = h.toAdd.val • t := by rfl

/-- Image of `SEnd d A B t` under `cyclicCocycleHom` is the coboundary of
`cyclicCoboundary1 d t`. -/
theorem cyclicCocycleHom_SEnd {d : ℕ} [NeZero d] {A B : AddMonoid.End I}
    (hPair : IsCyclicEndPair d A B) (t : I) :
    cyclicCocycleHom hPair ⟨SEnd d A B t, SEnd_mem_ker hPair t⟩ =
      coboundary1Hom (isAdmissibleAction_cyclic_of_isCyclicEndPair hPair)
        (cyclicCoboundary1 d t) := by
  have hbab := (isCyclicEndPair_iff.mp hPair).2.2.2
  apply Subtype.ext; ext h l
  · simp only [cyclicCocycleHom_coe_fst, coboundary1Hom_coe_fst, cyclicCoboundary1_apply,
      SEnd_apply, alphaCocycleTriv_apply, alphaCocycle_apply, TrivialLinearCycleSet.toAdd_add]
    split_ifs with hle
    · have hsmul : (h.toAdd + l.toAdd).val • t + d • t = h.toAdd.val • t + l.toAdd.val • t := by
        rw [← add_smul, ← add_smul, zmod_val_add_ge hle]
      exact eq_of_sub_eq_bridge hsmul (by abel)
    · rw [zmod_val_add_lt (Nat.lt_of_not_ge hle), add_smul]; abel
  · simp only [cyclicCocycleHom_coe_snd, coboundary1Hom_coe_snd, cyclicCoboundary1_apply,
      SEnd_apply, fCocycleTriv_apply, fCocycle_eq_geom_sum d hbab, cyclicActH_apply,
      cyclicActI_apply, TrivialLinearCycleSet.lcdot_eq, map_nsmul]
    set D : AddMonoid.End I := A + B * A
    have hDt : (B * A) t + A t - t = (D - 1) t := by
      simp only [D, end_sub_apply', end_add_apply', AddMonoid.End.one_apply]; abel
    have hgeom : (∑ j ∈ Finset.range h.toAdd.val, (D ^ j) ((D - 1) t)) =
        (D ^ h.toAdd.val) t - t := by
      simpa only [end_mul_apply', end_sub_apply', end_sum_apply', AddMonoid.End.one_apply] using
        DFunLike.congr_fun (geom_sum_mul D h.toAdd.val) t
    rw [hDt, hgeom, add_mul_pow_of_comm_rel hbab h.toAdd.val, end_add_apply', end_nsmul_apply',
      end_mul_apply', smul_sub, smul_add, smul_comm l.toAdd.val h.toAdd.val]; abel

/-- Induced quotient homomorphism $\overline{T} : \mathrm{CyclicH2Model}\ d\ A\ B \to^+
\mathrm{H}^2_{\blackdiamond, \Yleft}(\mathbb{Z}_d, I)$. -/
def TBarHom {d : ℕ} [NeZero d] {A B : AddMonoid.End I} (hPair : IsCyclicEndPair d A B) :
    CyclicH2Model d A B →+ H2 (isAdmissibleAction_cyclic_of_isCyclicEndPair hPair) :=
  QuotientAddGroup.lift _
    ((H2.mk (isAdmissibleAction_cyclic_of_isCyclicEndPair hPair)).comp (cyclicCocycleHom hPair))
    (fun x hx ↦ by
      rw [AddSubgroup.mem_comap, AddSubgroup.coe_subtype, AddMonoidHom.mem_range] at hx
      obtain ⟨t, ht⟩ := hx
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
        show x = ⟨SEnd d A B t, SEnd_mem_ker hPair t⟩ from Subtype.ext ht.symm,
        cyclicCocycleHom_SEnd hPair t]
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨cyclicCoboundary1 d t, rfl⟩)

/-- Evaluation of `TBarHom` on cosets. -/
theorem TBarHom_mk {d : ℕ} [NeZero d] {A B : AddMonoid.End I} (hPair : IsCyclicEndPair d A B)
    (x : ↥((T1End d A).ker ⊓ (T2End d A B).ker)) :
    TBarHom hPair (QuotientAddGroup.mk x) =
      H2.mk (isAdmissibleAction_cyclic_of_isCyclicEndPair hPair) (cyclicCocycleHom hPair x) := by
  rfl

private theorem injective_TBarHom {d : ℕ} [NeZero d] {A B : AddMonoid.End I}
    (hPair : IsCyclicEndPair d A B) : Function.Injective (TBarHom hPair) := by
  rw [injective_iff_map_eq_zero]; intro q hq
  rcases QuotientAddGroup.mk_surjective q with ⟨⟨⟨γ, f₀⟩, hx⟩, rfl⟩
  rw [TBarHom_mk] at hq
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
    AddMonoidHom.mem_range]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  by_cases hd1 : d = 1
  · subst hd1; obtain ⟨hA, _, hB, _⟩ := isCyclicEndPair_iff.mp hPair
    simp only [pow_one, one_smul] at hA hB; obtain ⟨hT1, _⟩ := AddSubgroup.mem_inf.mp hx
    rw [AddMonoidHom.mem_ker, T1End_apply, hA, sub_self, AddMonoid.End.zero_apply,
      add_zero, one_smul] at hT1
    refine ⟨γ, ?_⟩; rw [SEnd_apply]; change (1 • γ, (B * A) γ + A γ - γ) = (γ, f₀)
    simp [hA, hB, show f₀ = 0 from hT1]
  · have hd : 1 < d := by omega
    have h1val : (1 : ZMod d).val = 1 := zmod_val_one_of_one_lt hd
    have hd1val : ((d - 1 : ℕ) : ZMod d).val = d - 1 := ZMod.val_natCast_of_lt (by omega)
    let hAct := isAdmissibleAction_cyclic_of_isCyclicEndPair hPair
    obtain ⟨φ, hφ⟩ := (QuotientAddGroup.eq_zero_iff _).mp hq
    have hfst : ∀ h l, φ h - φ (h + l) + φ l = alphaCocycleTriv d γ h l := fun h l ↦
      congrArg (fun z : Cocycle2 hAct ↦ (z : Cochain2 _ I).fst h l) hφ
    have hsnd : ∀ h l, φ l - cyclicActH d A h (φ l) -
        cyclicActI d B (cyclicActH d A h (φ h)) l = -fCocycleTriv d A B f₀ h l := fun h l ↦
      congrArg (fun z : Cocycle2 hAct ↦ (z : Cochain2 _ I).snd h l) hφ
    let mk (k : ℕ) : TrivialLinearCycleSet (ZMod d) := TrivialLinearCycleSet.ofAdd (k : ZMod d)
    let e₁ : TrivialLinearCycleSet (ZMod d) := TrivialLinearCycleSet.ofAdd 1; let t : I := φ e₁
    have hφ_nat : ∀ k < d, φ (mk k) = k • t := fun k ↦ by
      induction k with
      | zero => intro _; rw [show mk 0 = 0 from ofAdd_zero_eq, φ.map_zero, zero_smul]
      | succ k ih =>
        intro hk; have hstep := hfst (mk k) e₁
        rw [show mk k + e₁ = mk (k + 1) from (ofAdd_succ_eq k).symm, alphaCocycleTriv_apply,
          alphaCocycle_apply] at hstep; dsimp [mk, e₁] at hstep
        rw [ZMod.val_natCast_of_lt (by omega), h1val, ite_eq_right_iff.mpr (by omega),
          ih (by omega)] at hstep
        rw [succ_nsmul]; exact eq_of_sub_eq_bridge hstep.symm (by abel)
    refine ⟨t, ?_⟩; rw [SEnd_apply]; change (d • t, (B * A) t + A t - t) = (γ, f₀)
    refine Prod.ext ?_ ?_
    · have hlast := hfst (mk (d - 1)) e₁
      rw [show mk (d - 1) + e₁ = 0 from ofAdd_d_sub_one_add_one (by omega), φ.map_zero,
        hφ_nat (d - 1) (by omega), alphaCocycleTriv_apply, alphaCocycle_apply] at hlast
      dsimp [mk, e₁] at hlast; rw [hd1val, h1val, ite_eq_left_iff.mpr (by omega), sub_zero] at hlast
      rw [← Nat.sub_add_cancel (show 1 ≤ d by omega), succ_nsmul]; exact hlast
    · have hf1 := hsnd e₁ e₁
      simp only [cyclicActH_apply, cyclicActI_apply, fCocycleTriv_apply, fCocycle_apply, e₁, h1val,
        pow_one, one_smul, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.sub_self,
        pow_zero, AddMonoid.End.one_apply, Finset.Ico_self, Finset.sum_empty, add_zero] at hf1
      change t - A t - B (A t) = -f₀ at hf1; change B (A t) + A t - t = f₀
      exact eq_of_sub_eq_bridge hf1.symm (by abel)

private theorem surjective_TBarHom {d : ℕ} [NeZero d] {A B : AddMonoid.End I}
    (hPair : IsCyclicEndPair d A B) : Function.Surjective (TBarHom hPair) := by
  let hAct := isAdmissibleAction_cyclic_of_isCyclicEndPair hPair
  intro q; rcases QuotientAddGroup.mk_surjective q with ⟨z, rfl⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  by_cases hd1 : d = 1
  · subst hd1; refine ⟨0, ?_⟩; rw [map_zero]
    have hz0 : z = 0 := by
      apply Subtype.ext; ext h l <;>
        (have hh : h = 0 := TrivialLinearCycleSet.ext (Subsingleton.elim _ _); subst hh
         simp [Cochain2.zero_fst, Cochain2.zero_snd])
    rw [hz0]; rfl
  · have hd : 1 < d := by omega
    have hbab := (isCyclicEndPair_iff.mp hPair).2.2.2
    have h1val : (1 : ZMod d).val = 1 := zmod_val_one_of_one_lt hd
    have hd1val : ((d - 1 : ℕ) : ZMod d).val = d - 1 := ZMod.val_natCast_of_lt (by omega)
    let mk (k : ℕ) : TrivialLinearCycleSet (ZMod d) := TrivialLinearCycleSet.ofAdd (k : ZMod d)
    let e₁ : TrivialLinearCycleSet (ZMod d) := TrivialLinearCycleSet.ofAdd 1
    let ψ : ℕ → I := Nat.rec 0 fun k acc ↦ acc + z.1.fst (mk k) e₁
    have hψ1 : ψ 1 = 0 := by
      change 0 + z.1.fst (mk 0) e₁ = 0
      rw [show mk 0 = 0 from ofAdd_zero_eq, z.1.zero_fst, add_zero]
    let φ : Cochain1 (TrivialLinearCycleSet (ZMod d)) I :=
      { toFun := fun h ↦ -ψ h.toAdd.val, map_zero' := by simp [ψ] }
    have hφ_e1 : φ e₁ = 0 := by change -ψ (1 : ZMod d).val = 0; rw [h1val, hψ1, neg_zero]
    let γ : I := ψ d; let z' : Cocycle2 hAct := z - coboundary1Hom hAct φ
    have hFS' : IsFactorSystem (cyclicActH d A) (cyclicActI d B) z'.1.fst (-z'.1.snd) := z'.2
    have hα_lt : ∀ m, m + 1 < d → alphaCocycleTriv d γ (mk m) e₁ = 0 := fun m hm ↦ by
      rw [alphaCocycleTriv_apply, alphaCocycle_apply]; dsimp [mk, e₁]
      rw [ZMod.val_natCast_of_lt (by omega), h1val, ite_eq_right_iff.mpr (by omega)]
    have hα_last : alphaCocycleTriv d γ (mk (d - 1)) e₁ = γ := by
      rw [alphaCocycleTriv_apply, alphaCocycle_apply]; dsimp [mk, e₁]
      rw [hd1val, h1val, ite_eq_left_iff.mpr (by omega)]
    have hβ'_e1 : ∀ h, z'.1.fst h e₁ = alphaCocycleTriv d γ h e₁ := fun h ↦ by
      have hdef : z'.1.fst h e₁ = z.1.fst h e₁ - (φ h - φ (h + e₁) + φ e₁) := rfl
      rw [hdef, hφ_e1, add_zero, alphaCocycleTriv_apply, alphaCocycle_apply,
        TrivialLinearCycleSet.toAdd_ofAdd, h1val]
      have hh_eq := ofAdd_val_eq h
      split_ifs with hle
      · have hval : h.toAdd.val = d - 1 := by have := ZMod.val_lt h.toAdd; omega
        have hsum0 : h + e₁ = 0 := by rw [← hh_eq, hval]; exact ofAdd_d_sub_one_add_one (by omega)
        rw [hsum0, φ.map_zero]
        change z.1.fst h e₁ - (-ψ h.toAdd.val - 0) = ψ d
        have hγ_step : ψ d = ψ (d - 1) + z.1.fst h e₁ := by
          have h1 : ψ ((d - 1) + 1) = ψ (d - 1) + z.1.fst (mk (d - 1)) e₁ := rfl
          rw [Nat.sub_add_cancel (by omega)] at h1
          rw [h1, ← hval, show mk h.toAdd.val = h from hh_eq]
        rw [hγ_step, hval]; abel
      · have haddval : (h + e₁).toAdd.val = h.toAdd.val + 1 := by
          change (h.toAdd + (1 : ZMod d)).val = h.toAdd.val + 1
          rw [zmod_val_add_lt (by omega), h1val]
        change z.1.fst h e₁ - (-ψ h.toAdd.val - -ψ (h + e₁).toAdd.val) = 0; rw [haddval]
        change z.1.fst h e₁ -
          (-ψ h.toAdd.val - -(ψ h.toAdd.val + z.1.fst (mk h.toAdd.val) e₁)) = 0
        rw [show mk h.toAdd.val = h from hh_eq]; abel
    have hβ'_nat : ∀ m < d, ∀ h, z'.1.fst h (mk m) = alphaCocycleTriv d γ h (mk m) := by
      intro m; induction m with
      | zero =>
        intro _ h; rw [show mk 0 = 0 from ofAdd_zero_eq, hFS'.β_zero_right]
        exact (alphaCocycle_zero_right d γ h.toAdd).symm
      | succ m ih =>
        intro hm h; have hassoc := hFS'.β_assoc h (mk m) e₁
        rw [show mk m + e₁ = mk (m + 1) from (ofAdd_succ_eq m).symm, ih (by omega) h,
          hβ'_e1 (mk m), hβ'_e1 (h + mk m)] at hassoc
        have hα_assoc := alphaCocycle_assoc γ h.toAdd (m : ZMod d) 1
        simp only [alphaCocycleTriv_apply, TrivialLinearCycleSet.toAdd_add] at hassoc ⊢
        rw [show (m : ZMod d) + 1 = ((m + 1 : ℕ) : ZMod d) by simp] at hα_assoc
        exact eq_of_sub_eq_bridge (hassoc.symm.trans hα_assoc) (by abel)
    have hβ'_eq : z'.1.fst = alphaCocycleTriv d γ := funext fun h ↦ funext fun l ↦ by
      conv_lhs => rw [← ofAdd_val_eq l]
      conv_rhs => rw [← ofAdd_val_eq l]
      exact hβ'_nat l.toAdd.val (ZMod.val_lt l.toAdd) h
    set f' : TrivialLinearCycleSet (ZMod d) → TrivialLinearCycleSet (ZMod d) → I := -z'.1.snd
    let f₀ : I := f' e₁ e₁
    have hf'_right : ∀ m < d, ∀ h, f' h (mk m) = m • f' h e₁ := by
      intro m; induction m with
      | zero =>
        intro _ h; rw [show mk 0 = 0 from ofAdd_zero_eq, zero_smul]; exact hFS'.f_zero_right h
      | succ m ih =>
        intro hm h; have hladd := hFS'.lcdot_add_compat h (mk m) e₁
        rw [hβ'_eq, TrivialLinearCycleSet.lcdot_eq, TrivialLinearCycleSet.lcdot_eq,
          hα_lt m hm, cyclicActH_apply, map_zero, zero_add, add_zero] at hladd
        rw [show mk (m + 1) = mk m + e₁ from ofAdd_succ_eq m, succ_nsmul, ← ih (by omega) h]
        exact hladd
    have hf'_right_all : ∀ h l, f' h l = l.toAdd.val • f' h e₁ := fun h l ↦ by
      conv_lhs => rw [← ofAdd_val_eq l]
      exact hf'_right l.toAdd.val (ZMod.val_lt l.toAdd) h
    have hT1 : T1End d A (γ, f₀) = 0 := by
      have hladd := hFS'.lcdot_add_compat e₁ (mk (d - 1)) e₁
      rw [hβ'_eq, show mk (d - 1) + e₁ = 0 from ofAdd_d_sub_one_add_one (by omega),
        TrivialLinearCycleSet.lcdot_eq, TrivialLinearCycleSet.lcdot_eq, hFS'.f_zero_right, hα_last,
        cyclicActH_apply, TrivialLinearCycleSet.toAdd_ofAdd, h1val, pow_one, add_zero,
        hf'_right (d - 1) (by omega) e₁] at hladd
      rw [T1End_apply, end_sub_apply', AddMonoid.End.one_apply,
        ← Nat.sub_add_cancel (show 1 ≤ d by omega), succ_nsmul]
      exact eq_of_sub_eq_bridge hladd.symm (by abel)
    set D : AddMonoid.End I := A + B * A
    have hDsum : ∀ k, ∑ j ∈ Finset.range (k + 1), (D ^ j) f₀ =
        f₀ + A (∑ j ∈ Finset.range k, (D ^ j) f₀) + B (A (∑ j ∈ Finset.range k, (D ^ j) f₀)) :=
      fun k ↦ by
        have hstep := DFunLike.congr_fun (geomSum_succ_left D k) f₀
        simp only [end_add_apply', end_mul_apply', end_sum_apply', AddMonoid.End.one_apply] at hstep
        rw [hstep]; change f₀ + (A _ + B (A _)) = _; abel
    have hf'_left : ∀ k < d, f' (mk k) e₁ = ∑ j ∈ Finset.range k, (D ^ j) f₀ := by
      intro k; induction k with
      | zero =>
        intro _; rw [show mk 0 = 0 from ofAdd_zero_eq, Finset.range_zero, Finset.sum_empty]
        exact hFS'.zero_f e₁
      | succ k ih =>
        intro hk; have hadd := hFS'.add_lcdot_compat (mk k) e₁ e₁
        simp only [hβ'_eq, TrivialLinearCycleSet.lcdot_eq, hα_lt k hk, cyclicActH_apply,
          cyclicActI_apply, map_zero, smul_zero, add_zero, e₁, h1val, pow_one, one_smul] at hadd
        rw [show mk (k + 1) = mk k + e₁ from ofAdd_succ_eq k, hadd, ih (by omega), hDsum k]; abel
    have hT2 : T2End d A B (γ, f₀) = 0 := by
      have hadd := hFS'.add_lcdot_compat (mk (d - 1)) e₁ e₁
      simp only [hβ'_eq, show mk (d - 1) + e₁ = 0 from ofAdd_d_sub_one_add_one (by omega),
        TrivialLinearCycleSet.lcdot_eq, hFS'.zero_f, zero_add, hα_last, cyclicActH_apply,
        cyclicActI_apply, TrivialLinearCycleSet.toAdd_zero, ZMod.val_zero, pow_zero,
        AddMonoid.End.one_apply, e₁, h1val, pow_one, one_smul,
        hf'_left (d - 1) (by omega)] at hadd
      have hPd_eq : ∑ j ∈ Finset.range d, (D ^ j) f₀ = B γ := by
        rw [← Nat.sub_add_cancel (show 1 ≤ d by omega), hDsum (d - 1)]
        exact eq_of_sub_eq_bridge hadd.symm (by abel)
      have hop := DFunLike.congr_fun (geom_sum_add_mul_eq_T2_operator d hbab) f₀
      simp only [end_add_apply', end_mul_apply', end_sum_apply', end_nsmul_apply'] at hop
      rw [T2End_apply, hop]; exact sub_eq_zero.mpr hPd_eq
    have hx : (γ, f₀) ∈ (T1End d A).ker ⊓ (T2End d A B).ker := AddSubgroup.mem_inf.mpr ⟨hT1, hT2⟩
    have hf'_eq : f' = fCocycleTriv d A B f₀ := funext fun h ↦ funext fun l ↦ by
      rw [hf'_right_all h l, fCocycleTriv_apply, fCocycle_eq_geom_sum d hbab]
      conv_lhs => rw [← ofAdd_val_eq h]
      rw [hf'_left h.toAdd.val (ZMod.val_lt h.toAdd)]
    have hz'_eq : z' = cyclicCocycleHom hPair ⟨(γ, f₀), hx⟩ := by
      apply Subtype.ext; ext h l
      · rw [cyclicCocycleHom_coe_fst, hβ'_eq]
      · rw [cyclicCocycleHom_coe_snd]; exact neg_eq_iff_eq_neg.mp (congrFun (congrFun hf'_eq h) l)
    refine ⟨QuotientAddGroup.mk ⟨(γ, f₀), hx⟩, ?_⟩
    rw [TBarHom_mk, ← hz'_eq]; change H2.mk hAct z' = H2.mk hAct z; rw [H2.mk_eq_mk_iff]
    exact ⟨-φ, by rw [map_neg]; dsimp only [z']; abel⟩

/-- Canonical additive isomorphism $\overline{T} : \bigl(\ker T_1 \cap \ker T_2\bigr) /
\mathrm{Im}(S) \simeq^+ \mathrm{H}^2_{\blackdiamond, \Yleft}(\mathbb{Z}_d, I)$. -/
noncomputable def TBarEquiv {d : ℕ} [NeZero d] {A B : AddMonoid.End I}
    (hPair : IsCyclicEndPair d A B) :
    CyclicH2Model d A B ≃+ H2 (isAdmissibleAction_cyclic_of_isCyclicEndPair hPair) :=
  AddEquiv.ofBijective (TBarHom hPair) ⟨injective_TBarHom hPair, surjective_TBarHom hPair⟩

/-- Evaluation of `TBarEquiv` on cosets. -/
theorem TBarEquiv_mk {d : ℕ} [NeZero d] {A B : AddMonoid.End I} (hPair : IsCyclicEndPair d A B)
    (x : ↥((T1End d A).ker ⊓ (T2End d A B).ker)) :
    TBarEquiv hPair (QuotientAddGroup.mk x) =
      H2.mk (isAdmissibleAction_cyclic_of_isCyclicEndPair hPair) (cyclicCocycleHom hPair x) := by
  rfl

end CyclicCohomology

/-! ### Prime-power specialization on $I = \mathbb{Z}_{p^r}$, $H = \mathbb{Z}_{p^\eta}$ -/

section PrimePowerBridge

private lemma neZero_prime_pow (p k : ℕ) [Fact p.Prime] : NeZero (p ^ k) :=
  ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩

/-- Left action $h \blackdiamond y = a^{h.\mathrm{val}} y$ on $\mathbb{Z}_{p^r}$. -/
def primePowerActH (p η r : ℕ) (a : ZMod (p ^ r))
    (h : TrivialLinearCycleSet (ZMod (p ^ η))) (y : ZMod (p ^ r)) : ZMod (p ^ r) :=
  cyclicActH (p ^ η) (mulEnd a) h y

/-- Unapplied definitional equality for `primePowerActH`. -/
theorem primePowerActH_def (p η r : ℕ) (a : ZMod (p ^ r)) :
    primePowerActH p η r a = cyclicActH (p ^ η) (mulEnd a) := by rfl

/-- Pointwise evaluation of `primePowerActH`: $h \blackdiamond y = a^{h.\mathrm{val}} y$. -/
@[simp, grind =]
theorem primePowerActH_apply (p η r : ℕ) (a : ZMod (p ^ r))
    (h : TrivialLinearCycleSet (ZMod (p ^ η))) (y : ZMod (p ^ r)) :
    primePowerActH p η r a h y = a ^ h.toAdd.val * y := by
  rw [primePowerActH_def, cyclicActH_apply, ← mulEnd_pow, mulEnd_apply]

/-- Right action $y \Yleft h = b \cdot h.\mathrm{val} \cdot y$ on $\mathbb{Z}_{p^r}$. -/
def primePowerActI (p η r : ℕ) (b : ZMod (p ^ r))
    (y : ZMod (p ^ r)) (h : TrivialLinearCycleSet (ZMod (p ^ η))) : ZMod (p ^ r) :=
  cyclicActI (p ^ η) (mulEnd b) y h

/-- Unapplied definitional equality for `primePowerActI`. -/
theorem primePowerActI_def (p η r : ℕ) (b : ZMod (p ^ r)) :
    primePowerActI p η r b = cyclicActI (p ^ η) (mulEnd b) := by rfl

/-- Pointwise evaluation of `primePowerActI`: $y \Yleft h = b \cdot h.\mathrm{val} \cdot y$. -/
@[simp, grind =]
theorem primePowerActI_apply (p η r : ℕ) (b : ZMod (p ^ r))
    (y : ZMod (p ^ r)) (h : TrivialLinearCycleSet (ZMod (p ^ η))) :
    primePowerActI p η r b y h = b * (h.toAdd.val : ZMod (p ^ r)) * y := by
  rw [primePowerActI_def, cyclicActI_apply, mulEnd_apply, nsmul_eq_mul]; ring

/-- Explicit $2$-cocycle component $f_{\mathfrak{f}_0}(h, l)$ for prime-power data. -/
def fCocycleZp (p η r : ℕ) (a b f₀ : ZMod (p ^ r)) (h l : ZMod (p ^ η)) : ZMod (p ^ r) :=
  fCocycle (p ^ η) (mulEnd a) (mulEnd b) f₀ h l

/-- Unapplied definitional equality for `fCocycleZp`. -/
theorem fCocycleZp_def (p η r : ℕ) (a b f₀ : ZMod (p ^ r)) :
    fCocycleZp p η r a b f₀ = fCocycle (p ^ η) (mulEnd a) (mulEnd b) f₀ := by rfl

/-- Pointwise evaluation of `fCocycleZp`. -/
@[simp, grind =]
theorem fCocycleZp_apply (p η r : ℕ) (a b f₀ : ZMod (p ^ r)) (h l : ZMod (p ^ η)) :
    fCocycleZp p η r a b f₀ h l = fCocycle (p ^ η) (mulEnd a) (mulEnd b) f₀ h l := by rfl

/-- Left normalization $f_{\mathfrak{f}_0}(0, l) = 0$ for `fCocycleZp`. -/
theorem fCocycleZp_zero_left (p η r : ℕ) (a b f₀ : ZMod (p ^ r)) (l : ZMod (p ^ η)) :
    fCocycleZp p η r a b f₀ 0 l = 0 := fCocycle_zero_left (p ^ η) (mulEnd a) (mulEnd b) f₀ l

/-- Right normalization $f_{\mathfrak{f}_0}(h, 0) = 0$ for `fCocycleZp`. -/
theorem fCocycleZp_zero_right (p η r : ℕ) (a b f₀ : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    fCocycleZp p η r a b f₀ h 0 = 0 := fCocycle_zero_right (p ^ η) (mulEnd a) (mulEnd b) f₀ h

variable {p η r : ℕ} [Fact p.Prime] {a b γ f₀ : ZMod (p ^ r)}

/-- Every admissible prime-power pair `(a, b)` induces an admissible action pair. -/
theorem isAdmissibleAction_primePower (hadm : IsAdmissiblePrimePowerPair p η r a b) :
    IsAdmissibleAction (primePowerActH p η r a) (primePowerActI p η r b) := by
  have := neZero_prime_pow p η
  exact isAdmissibleAction_cyclic_of_isCyclicEndPair
    ((isCyclicEndPair_mulEnd_iff Fact.out a b).mpr hadm)

/-- Prime-power specialization of `cyclicCocycleHom`. -/
def primePowerCocycleHom (hadm : IsAdmissiblePrimePowerPair p η r a b) :
    ↥((T1End (p ^ η) (mulEnd a)).ker ⊓ (T2End (p ^ η) (mulEnd a) (mulEnd b)).ker) →+
      Cocycle2 (isAdmissibleAction_primePower hadm) := by
  have := neZero_prime_pow p η
  exact cyclicCocycleHom ((isCyclicEndPair_mulEnd_iff Fact.out a b).mpr hadm)

/-- Canonical additive isomorphism $\mathrm{H2ModelZp}\ p\ \eta\ r\ a\ b \simeq^+
\mathrm{H}^2_{\blackdiamond, \Yleft}(\mathbb{Z}_{p^\eta}, \mathbb{Z}_{p^r})$. -/
noncomputable def h2ModelZpEquivH2 (hadm : IsAdmissiblePrimePowerPair p η r a b) :
    H2ModelZp p η r a b ≃+ H2 (isAdmissibleAction_primePower hadm) := by
  have := neZero_prime_pow p η; exact TBarEquiv ((isCyclicEndPair_mulEnd_iff Fact.out a b).mpr hadm)

/-- Evaluation of `h2ModelZpEquivH2` on cosets. -/
theorem h2ModelZpEquivH2_mk (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (x : ↥((T1End (p ^ η) (mulEnd a)).ker ⊓ (T2End (p ^ η) (mulEnd a) (mulEnd b)).ker)) :
    h2ModelZpEquivH2 hadm (QuotientAddGroup.mk x) =
      H2.mk (isAdmissibleAction_primePower hadm) (primePowerCocycleHom hadm x) := by rfl

/-- Canonical bijection $\mathrm{H2ModelZp}\ p\ \eta\ r\ a\ b \simeq
\mathrm{Ext}_{\blackdiamond, \Yleft}(\mathbb{Z}_{p^\eta}; \mathbb{Z}_{p^r})$. -/
noncomputable def h2ModelZpEquivExt (hadm : IsAdmissiblePrimePowerPair p η r a b) :
    H2ModelZp p η r a b ≃
      ExtWithActions (TrivialLinearCycleSet (ZMod (p ^ r)))
        (TrivialLinearCycleSet (ZMod (p ^ η)))
        (liftActH (primePowerActH p η r a)) (liftActI (primePowerActI p η r b)) :=
  (h2ModelZpEquivH2 hadm).toEquiv.trans (h2EquivExt (isAdmissibleAction_primePower hadm))

/-- Evaluation of `h2ModelZpEquivExt` on cosets. -/
theorem h2ModelZpEquivExt_mk (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (x : ↥((T1End (p ^ η) (mulEnd a)).ker ⊓ (T2End (p ^ η) (mulEnd a) (mulEnd b)).ker)) :
    h2ModelZpEquivExt hadm (QuotientAddGroup.mk x) =
      ExtWithActions.mk
        (builtExtension (isAdmissibleAction_primePower hadm)
          (Cocycle2.isFactorSystem (primePowerCocycleHom hadm x)))
        (builtExtension_hasInducedActions (isAdmissibleAction_primePower hadm)
          (Cocycle2.isFactorSystem (primePowerCocycleHom hadm x))) := by
  change h2EquivExt _ (h2ModelZpEquivH2 hadm (QuotientAddGroup.mk x)) = _
  rw [h2ModelZpEquivH2_mk, h2EquivExt_mk]

/-- Linearity of `fCocycleZp` in its second argument when $\eta \ge 1$. -/
theorem fCocycleZp_eq_mul_one (hη : 1 ≤ η) (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (f₀ : ZMod (p ^ r)) (h l : ZMod (p ^ η)) :
    fCocycleZp p η r a b f₀ h l = (l.val : ZMod (p ^ r)) * fCocycleZp p η r a b f₀ h 1 := by
  have hp : p.Prime := Fact.out
  have h1val : (1 : ZMod (p ^ η)).val = 1 :=
    zmod_val_one_of_one_lt (one_lt_pow₀ hp.one_lt (by omega))
  have hbab := (isCyclicEndPair_iff.mp ((isCyclicEndPair_mulEnd_iff hp a b).mpr hadm)).2.2.2
  rw [fCocycleZp_apply, fCocycleZp_apply, fCocycle_eq_geom_sum _ hbab,
    fCocycle_eq_geom_sum _ hbab, h1val, one_smul, nsmul_eq_mul]

/-- Factor-system verification for prime-power data `(a, b)` and `(γ, f₀) ∈ ker(T₁) ⊓ ker(T₂)`. -/
theorem isFactorSystem_primePower (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) :
    IsFactorSystem (primePowerActH p η r a) (primePowerActI p η r b)
      (alphaCocycleTriv (p ^ η) γ) (fCocycleTriv (p ^ η) (mulEnd a) (mulEnd b) f₀) := by
  have := neZero_prime_pow p η; rw [T1Zp_def, T2Zp_def] at hker
  exact isFactorSystem_cyclic ((isCyclicEndPair_mulEnd_iff Fact.out a b).mpr hadm) hker

end PrimePowerBridge

/-! ### Part 3: Concrete prime-power extension cycle set $E_{\gamma, \mathfrak{f}_0}$ -/

section ConcreteExtension

/-- Concrete prime-power extension linear cycle set
$E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft} =
\mathbb{Z}_{p^r} \times_{\alpha_\gamma, f_{\mathfrak{f}_0}}^{\blackdiamond, \Yleft}
\mathbb{Z}_{p^\eta}$. -/
structure ExtCycleSet (p η r : ℕ) [Fact p.Prime] (a b γ f₀ : ZMod (p ^ r))
    (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker) : Type where
  /-- Underlying pair in `BuiltExtCarrier (ZMod (p ^ r)) (TrivialLinearCycleSet (ZMod (p ^ η)))`. -/
  toBuilt : BuiltExtCarrier (ZMod (p ^ r)) (TrivialLinearCycleSet (ZMod (p ^ η)))

namespace ExtCycleSet

variable {p η r : ℕ} [Fact p.Prime] {a b γ f₀ : ZMod (p ^ r)}
  {hadm : IsAdmissiblePrimePowerPair p η r a b}
  {hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker}

/-- Extensionality for `ExtCycleSet`. -/
@[ext]
theorem ext {x y : ExtCycleSet p η r a b γ f₀ hadm hker} (h : x.toBuilt = y.toBuilt) : x = y := by
  cases x; cases y; cases h; rfl

/-- Canonical `LinearCycleSet` instance on `ExtCycleSet`, matching `builtLinearCycleSet`. -/
instance instLinearCycleSet : LinearCycleSet (ExtCycleSet p η r a b γ f₀ hadm hker) := by
  let bI := builtLinearCycleSet (isAdmissibleAction_primePower hadm)
    (isFactorSystem_primePower hadm hker)
  refine
    { zero := ⟨builtZero⟩
      add := fun x y ↦ ⟨builtAdd (alphaCocycleTriv (p ^ η) γ) x.toBuilt y.toBuilt⟩
      neg := fun x ↦ ⟨builtNeg (alphaCocycleTriv (p ^ η) γ) x.toBuilt⟩
      sub := fun x y ↦ ⟨bI.sub x.toBuilt y.toBuilt⟩
      nsmul := fun n x ↦ ⟨bI.nsmul n x.toBuilt⟩, zsmul := fun n x ↦ ⟨bI.zsmul n x.toBuilt⟩
      add_assoc := fun x y w ↦ ext (bI.add_assoc x.toBuilt y.toBuilt w.toBuilt)
      zero_add := fun x ↦ ext (bI.zero_add x.toBuilt)
      add_zero := fun x ↦ ext (bI.add_zero x.toBuilt)
      neg_add_cancel := fun x ↦ ext (bI.neg_add_cancel x.toBuilt)
      sub_eq_add_neg := fun x y ↦ ext (bI.sub_eq_add_neg x.toBuilt y.toBuilt)
      nsmul_zero := fun x ↦ ext (bI.nsmul_zero x.toBuilt)
      nsmul_succ := fun n x ↦ ext (bI.nsmul_succ n x.toBuilt)
      zsmul_zero' := fun x ↦ ext (bI.zsmul_zero' x.toBuilt)
      zsmul_succ' := fun n x ↦ ext (bI.zsmul_succ' n x.toBuilt)
      zsmul_neg' := fun n x ↦ ext (bI.zsmul_neg' n x.toBuilt)
      add_comm := fun x y ↦ ext (bI.add_comm x.toBuilt y.toBuilt)
      lcdot := fun x y ↦ ⟨builtLcdot (primePowerActH p η r a) (primePowerActI p η r b)
        (fCocycleTriv (p ^ η) (mulEnd a) (mulEnd b) f₀) x.toBuilt y.toBuilt⟩
      bijective_lcdot := fun x ↦ by
        have hbij := bI.bijective_lcdot x.toBuilt
        exact ⟨fun _ _ hy ↦ ext (hbij.1 (congrArg toBuilt hy)), fun r ↦
          let ⟨q, hq⟩ := hbij.2 r.toBuilt; ⟨⟨q⟩, ext hq⟩⟩
      lcdot_add := fun x y w ↦ ext (bI.lcdot_add x.toBuilt y.toBuilt w.toBuilt)
      add_lcdot := fun x y w ↦ ext (bI.add_lcdot x.toBuilt y.toBuilt w.toBuilt) }

end ExtCycleSet

variable {p η r : ℕ} [Fact p.Prime] {a b γ f₀ : ZMod (p ^ r)}
  (hadm : IsAdmissiblePrimePowerPair p η r a b)
  (hker : (γ, f₀) ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)

/-- Canonical isomorphism of linear cycle sets between `ExtCycleSet` and `builtExtension`. -/
def extCycleSetEquivBuilt :
    LinearCycleSetEquiv (ExtCycleSet p η r a b γ f₀ hadm hker)
      (builtExtension (isAdmissibleAction_primePower hadm)
        (isFactorSystem_primePower hadm hker)).B where
  toFun := ExtCycleSet.toBuilt; invFun := ExtCycleSet.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_lcdot' _ _ := rfl

/-- Canonical element $y + w_h \in E_{\gamma, \mathfrak{f}_0}^{\blackdiamond, \Yleft}$. -/
def extElem (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) : ExtCycleSet p η r a b γ f₀ hadm hker :=
  ⟨⟨y, TrivialLinearCycleSet.ofAdd h⟩⟩

/-- Unapplied definitional equality for `extElem`. -/
theorem extElem_def :
    extElem hadm hker = fun y h ↦ ⟨⟨y, TrivialLinearCycleSet.ofAdd h⟩⟩ := by rfl

/-- Every element of `ExtCycleSet` is of the form `extElem hadm hker y h`. -/
theorem extElem_surj (x : ExtCycleSet p η r a b γ f₀ hadm hker) :
    ∃ y : ZMod (p ^ r), ∃ h : ZMod (p ^ η), extElem hadm hker y h = x :=
  ⟨x.toBuilt.fst, x.toBuilt.snd.toAdd, rfl⟩

/-- Equality criterion for `extElem`. -/
@[simp, grind =]
theorem extElem_eq_iff {y₁ y₂ : ZMod (p ^ r)} {h₁ h₂ : ZMod (p ^ η)} :
    extElem hadm hker y₁ h₁ = extElem hadm hker y₂ h₂ ↔ y₁ = y₂ ∧ h₁ = h₂ :=
  ⟨fun h ↦ ⟨congrArg (fun x ↦ x.toBuilt.fst) h, congrArg (fun x ↦ x.toBuilt.snd.toAdd) h⟩,
    fun ⟨hy, hh⟩ ↦ by rw [hy, hh]⟩

/-- The zero element of `ExtCycleSet` is `extElem hadm hker 0 0`. -/
@[simp, grind =]
theorem extElem_zero_zero : extElem hadm hker 0 0 = 0 := by rfl

/-- Addition formula in `ExtCycleSet`. -/
theorem extElem_add (y₁ y₂ : ZMod (p ^ r)) (h₁ h₂ : ZMod (p ^ η)) :
    extElem hadm hker y₁ h₁ + extElem hadm hker y₂ h₂ =
      extElem hadm hker (y₁ + y₂ + if h₁.val + h₂.val < p ^ η then 0 else γ) (h₁ + h₂) := by
  apply ExtCycleSet.ext; apply BuiltExtCarrier.ext
  · change y₁ + y₂ + alphaCocycle (p ^ η) γ h₁ h₂ =
      y₁ + y₂ + if h₁.val + h₂.val < p ^ η then 0 else γ
    rw [alphaCocycle_apply]; split_ifs <;> first | rfl | omega
  · rfl

/-- Natural-number scalar multiples of kernel elements: $n \cdot (y + w_0) = (n y) + w_0$. -/
theorem nsmul_extElem_zero (n : ℕ) (y : ZMod (p ^ r)) :
    n • extElem hadm hker y 0 = extElem hadm hker ((n : ZMod (p ^ r)) * y) 0 := by
  have hpos : 0 < p ^ η := pow_pos (Fact.out : p.Prime).pos η
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ih, extElem_add]
    simp only [ZMod.val_zero, add_zero, hpos, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    congr 1; ring

/-- Distinguished generator $w_1 = (0, 1) \in E_{\gamma, \mathfrak{f}_0}$. -/
def w1 : ExtCycleSet p η r a b γ f₀ hadm hker := extElem hadm hker 0 1

/-- Definitional equality for `w1`. -/
theorem w1_def : w1 hadm hker = extElem hadm hker 0 1 := by rfl

/-- General $\mathbb{N}$-multiples of $w_1$ when $\eta \ge 1$. -/
theorem nsmul_w1 (hη : 1 ≤ η) (n : ℕ) :
    n • w1 hadm hker =
      extElem hadm hker (((n / p ^ η : ℕ) : ZMod (p ^ r)) * γ) (n : ZMod (p ^ η)) := by
  have hp : p.Prime := Fact.out; have hpos : 0 < p ^ η := pow_pos hp.pos η
  have h1val : (1 : ZMod (p ^ η)).val = 1 :=
    zmod_val_one_of_one_lt (one_lt_pow₀ hp.one_lt (by omega))
  have := neZero_prime_pow p η
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ih, w1_def, extElem_add, ZMod.val_natCast _ n, h1val, add_zero, Nat.cast_add,
      Nat.cast_one]; congr 1
    have hdm := Nat.div_add_mod n (p ^ η); split_ifs with hlt
    · rw [add_zero, show (n + 1) / p ^ η = n / p ^ η by
        rw [show n + 1 = (n % p ^ η + 1) + p ^ η * (n / p ^ η) by omega,
          Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]]
    · have hmod_eq : n % p ^ η + 1 = p ^ η := by have := Nat.mod_lt n hpos; omega
      rw [show (n + 1) / p ^ η = n / p ^ η + 1 by
        rw [show n + 1 = p ^ η * (n / p ^ η + 1) by nlinarith, Nat.mul_div_right _ hpos],
        Nat.cast_add, Nat.cast_one]; ring

/-- Order relation $p^\eta \cdot w_1 = \gamma + w_0$ when $\eta \ge 1$. -/
theorem pow_mul_w1 (hη : 1 ≤ η) : (p ^ η) • w1 hadm hker = extElem hadm hker γ 0 := by
  rw [nsmul_w1 hadm hker hη (p ^ η), Nat.div_self (pow_pos (Fact.out : p.Prime).pos η),
    Nat.cast_one, one_mul, ZMod.natCast_self]

/-- Additive decomposition $y + w_h = (y + w_0) + h.\mathrm{val} \cdot w_1$ in `ExtCycleSet`. -/
theorem extElem_eq_add_nsmul_w1 (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h = extElem hadm hker y 0 + h.val • w1 hadm hker := by
  have := neZero_prime_pow p η
  by_cases hη : η = 0
  · subst hη; have hlt : h.val < 1 := by simpa only [pow_zero] using ZMod.val_lt h
    have hh : h = 0 := by rw [← ZMod.natCast_zmod_val h, show h.val = 0 by omega, Nat.cast_zero]
    subst hh; rw [ZMod.val_zero, zero_smul, add_zero]
  · have hlt : h.val < p ^ η := ZMod.val_lt h
    rw [nsmul_w1 hadm hker (by omega) h.val, Nat.div_eq_of_lt hlt, Nat.cast_zero, zero_mul,
      ZMod.natCast_zmod_val, extElem_add]; simp [hlt]

/-- Cycle-set product formula in `ExtCycleSet`. -/
theorem extElem_lcdot (y z : ZMod (p ^ r)) (h l : ZMod (p ^ η)) :
    LinearCycleSet.lcdot (extElem hadm hker y h) (extElem hadm hker z l) =
      extElem hadm hker
        (a ^ h.val * z + fCocycleZp p η r a b f₀ h l +
          b * a ^ h.val * y * (l.val : ZMod (p ^ r))) l := by
  apply ExtCycleSet.ext; apply BuiltExtCarrier.ext
  · change primePowerActH p η r a (TrivialLinearCycleSet.ofAdd h) z +
        fCocycleTriv (p ^ η) (mulEnd a) (mulEnd b) f₀ (TrivialLinearCycleSet.ofAdd h)
          (TrivialLinearCycleSet.ofAdd l) +
        primePowerActI p η r b (primePowerActH p η r a (TrivialLinearCycleSet.ofAdd h) y)
          (LinearCycleSet.lcdot (TrivialLinearCycleSet.ofAdd h) (TrivialLinearCycleSet.ofAdd l)) =
      a ^ h.val * z + fCocycleZp p η r a b f₀ h l + b * a ^ h.val * y * (l.val : ZMod (p ^ r))
    simp only [primePowerActH_apply, primePowerActI_apply, fCocycleTriv_apply, fCocycleZp_apply,
      TrivialLinearCycleSet.lcdot_eq]; ring
  · rfl

/-- Socle membership criterion in `ExtCycleSet`. -/
theorem mem_socle_extCycleSet_iff (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      a ^ h.val = 1 ∧
        ∀ l : ZMod (p ^ η), fCocycleZp p η r a b f₀ h l = -b * y * (l.val : ZMod (p ^ r)) := by
  rw [LinearCycleSet.mem_socle_iff]; constructor
  · intro hsoc
    have ha : a ^ h.val = 1 := by
      have h1 := hsoc (extElem hadm hker 1 0); rw [extElem_lcdot, extElem_eq_iff] at h1
      simpa using h1.1
    refine ⟨ha, fun l ↦ ?_⟩
    have h2 := hsoc (extElem hadm hker 0 l); rw [extElem_lcdot, extElem_eq_iff] at h2
    have h2' := h2.1; rw [ha, mul_zero, zero_add, mul_one] at h2'
    exact eq_of_sub_eq_bridge h2' (by ring)
  · rintro ⟨ha, hf⟩ x; obtain ⟨z, l, rfl⟩ := extElem_surj hadm hker x
    rw [extElem_lcdot, extElem_eq_iff]; exact ⟨by rw [ha, hf l]; ring, rfl⟩

/-- Simplified socle membership criterion when $\eta \ge 1$. -/
theorem mem_socle_extCycleSet_iff_one (hη : 1 ≤ η) (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      a ^ h.val = 1 ∧ fCocycleZp p η r a b f₀ h 1 = -b * y := by
  have h1val : (1 : ZMod (p ^ η)).val = 1 :=
    zmod_val_one_of_one_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega))
  rw [mem_socle_extCycleSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun hf ↦ by simpa [h1val] using hf 1, fun hf l ↦ ?_⟩
  rw [fCocycleZp_eq_mul_one hη hadm f₀ h l, hf]; ring

/-- Center membership criterion in `ExtCycleSet`. -/
theorem mem_center_extCycleSet_iff (y : ZMod (p ^ r)) (h : ZMod (p ^ η)) :
    extElem hadm hker y h ∈ LinearCycleSet.center (ExtCycleSet p η r a b γ f₀ hadm hker) ↔
      extElem hadm hker y h ∈ LinearCycleSet.socle (ExtCycleSet p η r a b γ f₀ hadm hker) ∧
        b * (h.val : ZMod (p ^ r)) = 0 ∧
        ∀ l : ZMod (p ^ η), y = a ^ l.val * y + fCocycleZp p η r a b f₀ l h := by
  rw [LinearCycleSet.mem_center_iff, ← LinearCycleSet.mem_socle_iff]
  refine and_congr_right fun _ ↦ ⟨fun hfix ↦ ?_, fun ⟨hbh, hy⟩ x ↦ ?_⟩
  · have hbh : b * (h.val : ZMod (p ^ r)) = 0 := by
      have h1 := hfix (extElem hadm hker 1 0); rw [extElem_lcdot, extElem_eq_iff] at h1
      have h1' := h1.1
      simp only [ZMod.val_zero, pow_zero, one_mul, fCocycleZp_zero_left, add_zero, mul_one] at h1'
      exact eq_of_sub_eq_bridge h1' (by ring)
    refine ⟨hbh, fun l ↦ ?_⟩
    have h2 := hfix (extElem hadm hker 0 l); rw [extElem_lcdot, extElem_eq_iff] at h2
    simpa using h2.1.symm
  · obtain ⟨z, l, rfl⟩ := extElem_surj hadm hker x; rw [extElem_lcdot, extElem_eq_iff]
    have hzero : b * a ^ l.val * z * (h.val : ZMod (p ^ r)) = 0 := by
      rw [show b * a ^ l.val * z * (h.val : ZMod (p ^ r)) =
        (b * (h.val : ZMod (p ^ r))) * (a ^ l.val * z) by ring, hbh, zero_mul]
    exact ⟨by rw [hzero, add_zero, ← hy l], rfl⟩

/-- Underlying set-theoretic equivalence `ExtCycleSet ≃ ZMod (p ^ r) × ZMod (p ^ η)`. -/
def extEquivProd : ExtCycleSet p η r a b γ f₀ hadm hker ≃ ZMod (p ^ r) × ZMod (p ^ η) where
  toFun x := (x.toBuilt.fst, x.toBuilt.snd.toAdd); invFun q := extElem hadm hker q.1 q.2
  left_inv _ := rfl; right_inv _ := rfl

/-- `ExtCycleSet` has a `Fintype` instance. -/
instance ExtCycleSet.instFintype : Fintype (ExtCycleSet p η r a b γ f₀ hadm hker) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have : NeZero (p ^ η) := ⟨pow_ne_zero η hp.ne_zero⟩
  exact Fintype.ofEquiv _ (extEquivProd hadm hker).symm

/-- `ExtCycleSet` is finite. -/
instance ExtCycleSet.instFinite : Finite (ExtCycleSet p η r a b γ f₀ hadm hker) :=
  Finite.of_fintype _

/-- `ExtCycleSet` has decidable equality. -/
instance ExtCycleSet.instDecidableEq : DecidableEq (ExtCycleSet p η r a b γ f₀ hadm hker) :=
  (extEquivProd hadm hker).decidableEq

/-- Cardinality of `ExtCycleSet`: $|E_{\gamma, \mathfrak{f}_0}| = p^{r + \eta}$. -/
theorem natCard_extCycleSet : Nat.card (ExtCycleSet p η r a b γ f₀ hadm hker) = p ^ (r + η) := by
  have := neZero_prime_pow p r; have := neZero_prime_pow p η
  rw [Nat.card_congr (extEquivProd hadm hker), Nat.card_prod, Nat.card_zmod, Nat.card_zmod, pow_add]

end ConcreteExtension

end Papers.arxiv_2606_05520
