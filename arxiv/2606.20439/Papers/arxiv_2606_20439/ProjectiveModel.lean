module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Chen, Ken Ono, Richard E. Schwartz,
   Dinesh S. Thakur, "Four-digit Kaprekar dynamics in odd bases", arXiv:2606.20439,
   https://arxiv.org/abs/2606.20439. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_20439/README.md.
-/

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2606_20439.Transient
public import Papers.arxiv_2606_20439.CycleCombinatorics

import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.ZMod.Units
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Projective Doubling Model for Four-Digit Kaprekar Dynamics

This module constructs the projective residue space `P_B = ((ℤ / Bℤ) \ {0}) / {±1}` (`ProjRes B`),
the space of unordered pairs of distinct projective residue classes (`ProjPair B`), the projective
doubling permutation (`doublingProj`, `doublingPair`), the intermediate region `R` (`RSRegion B`),
and the conjugacy equivalence `Φ : StablePair B ≃ ProjPair B` (`phiEquiv`). It establishes the
conjugacy between `kaprekarMapStable` and `doublingPair`, the main structural classification
theorem, and the cycle-count transfer from `kaprekarDigitStep` to `doublingPair`.

## Main declarations

- `projSetoid`, `ProjRes`, `projClass`, `card_projRes`: projective residue classes modulo `B`.
- `ProjPair`, `doublingProj`, `doublingPair`: unordered pairs of distinct classes and doubling.
- `IsRS`, `RSRegion`, `stableEquivRS`, `rsEquivProjPair`, `phiEquiv`: the half-sum /
  half-difference coordinates and bijection `Φ : StablePair B ≃ ProjPair B`.
- `prop_conjugacy`, `thm_structural`: conjugacy with projective doubling and full structural
  classification for odd bases `B > 3`.
- `periodicPtsStableEquiv`, `periodicPtsKaprekarEquivProjPair`, `periodicPtsDigitEquivProjPair`,
  `terminalCycleCount_kaprekarDigitStep_eq`, `totalTerminalCycles_kaprekarDigitStep_eq`,
  `maxTerminalCycleLen_kaprekarDigitStep_eq`: periodic-point bijections and cycle-invariant
  transfer to `doublingPair`.

## Source correspondence

- `arXiv:2606.20439`, Section 1.2 (`eq:intro-rs-coordinates`, `thm:structural`) and
  Section 3 (`eq:Phi`, `lem:bijection`, `eq:Phi1`, `eq:Phi2`, `ex:bijection`,
  `prop:conjugacy`, `eq:conjugacy`, `tab:doubling`, `ex:conjugacy`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_20439

public section

/-! ### Projective residue classes modulo `B` -/

/-- Setoid identifying nonzero elements of `ZMod B` up to sign `{±1}`. -/
def projSetoid (B : ℕ) : Setoid { x : ZMod B // x ≠ 0 } where
  r x y := x.1 = y.1 ∨ x.1 = -y.1
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro _ _ (h | h)
        · exact Or.inl h.symm
        · exact Or.inr (by rw [h, neg_neg])
      trans := by
        rintro _ _ _ (h₁ | h₁) (h₂ | h₂)
        · exact Or.inl (h₁.trans h₂)
        · exact Or.inr (h₁.trans h₂)
        · exact Or.inr (h₁.trans (congrArg Neg.neg h₂))
        · exact Or.inl (h₁.trans ((congrArg Neg.neg h₂).trans (neg_neg _))) }

/-- Projective residue classes `((ℤ / Bℤ) \ {0}) / {±1}`. -/
abbrev ProjRes (B : ℕ) : Type :=
  Quotient (projSetoid B)

/-- Projective residue class `[x] = {x, -x}` of a nonzero residue `x : ZMod B`. -/
def projClass {B : ℕ} (x : ZMod B) (hx : x ≠ 0) : ProjRes B :=
  Quotient.mk (projSetoid B) ⟨x, hx⟩

/-- Quotient constructor normal form for `ProjRes B`. -/
@[simp]
lemma projClass_mk {B : ℕ} (x : { x : ZMod B // x ≠ 0 }) :
    Quotient.mk (projSetoid B) x = projClass x.1 x.2 := by
  unfold projClass
  rfl

/-- Equality of projective residue classes modulo `{±1}`. -/
@[simp]
lemma projClass_eq_iff {B : ℕ} {x y : ZMod B} (hx : x ≠ 0) (hy : y ≠ 0) :
    projClass x hx = projClass y hy ↔ x = y ∨ x = -y := by
  unfold projClass projSetoid
  exact Quotient.eq

/-- Negating a representative leaves its projective residue class unchanged. -/
@[simp]
lemma projClass_neg {B : ℕ} {x : ZMod B} (hnx : -x ≠ 0) :
    projClass (-x) hnx = projClass x (neg_ne_zero.mp hnx) :=
  (projClass_eq_iff hnx (neg_ne_zero.mp hnx)).mpr (Or.inr rfl)

/-- Induction principle on `ProjRes B` via `projClass`. -/
lemma projRes_ind {B : ℕ} {motive : ProjRes B → Prop}
    (h : ∀ (x : ZMod B) (hx : x ≠ 0), motive (projClass x hx)) (q : ProjRes B) :
    motive q :=
  Quotient.inductionOn q fun ⟨x, hx⟩ ↦ h x hx

/-- Decidable equality on `ProjRes B`. -/
instance instDecidableEqProjRes (B : ℕ) : DecidableEq (ProjRes B) :=
  let _ : DecidableRel (projSetoid B).r :=
    fun x y ↦ inferInstanceAs (Decidable (x.1 = y.1 ∨ x.1 = -y.1))
  Quotient.decidableEq

/-- Fintype instance on `ProjRes B` when `B ≠ 0`. -/
instance instFintypeProjRes (B : ℕ) [NeZero B] : Fintype (ProjRes B) :=
  let _ : DecidableRel (projSetoid B).r :=
    fun x y ↦ inferInstanceAs (Decidable (x.1 = y.1 ∨ x.1 = -y.1))
  Quotient.fintype (projSetoid B)

private def projLift {B : ℕ} {α : Sort*} (f : { x : ZMod B // x ≠ 0 } → α)
    (hf : ∀ x y : { x : ZMod B // x ≠ 0 }, x.1 = y.1 ∨ x.1 = -y.1 → f x = f y)
    (q : ProjRes B) : α :=
  Quotient.liftOn q f hf

private lemma projLift_projClass {B : ℕ} {α : Sort*}
    (f : { x : ZMod B // x ≠ 0 } → α)
    (hf : ∀ x y : { x : ZMod B // x ≠ 0 }, x.1 = y.1 ∨ x.1 = -y.1 → f x = f y)
    (x : ZMod B) (hx : x ≠ 0) :
    projLift f hf (projClass x hx) = f ⟨x, hx⟩ :=
  rfl

private lemma natCast_ne_zero_of_pos_of_lt {B n : ℕ} (hn0 : 0 < n) (hnB : n < B) :
    (n : ZMod B) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hn0 hnB

private lemma val_pos_of_ne_zero {B : ℕ} [NeZero B] {x : ZMod B} (hx : x ≠ 0) :
    0 < x.val :=
  Nat.pos_of_ne_zero fun h ↦ hx (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero])

private lemma nat_add_eq_of_cast_eq_neg {B a b : ℕ} (ha0 : 0 < a) (haB : a < B)
    (hb0 : 0 < b) (hbB : b < B) (h : (a : ZMod B) = -(b : ZMod B)) :
    a + b = B := by
  have hz : ((a + b : ℕ) : ZMod B) = 0 := by
    push_cast
    rw [h, neg_add_cancel]
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (a + b) B).mp hz
  rcases k with _ | _ | k
  · omega
  · omega
  · have h2B : B * 2 ≤ B * (k + 2) := Nat.mul_le_mul_left B (by omega)
    rw [mul_comm B 2, ← hk] at h2B
    omega

private lemma val_add_val_eq_of_eq_neg {B : ℕ} [NeZero B] {x y : ZMod B}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x = -y) :
    x.val + y.val = B :=
  nat_add_eq_of_cast_eq_neg (val_pos_of_ne_zero hx) (ZMod.val_lt x)
    (val_pos_of_ne_zero hy) (ZMod.val_lt y) (by simpa [ZMod.natCast_zmod_val] using hxy)

/-- Explicit bijection between `ProjRes B` and `Fin ((B - 1) / 2)` for odd `B`. -/
def projResEquivFin {B : ℕ} (hB_odd : Odd B) : ProjRes B ≃ Fin ((B - 1) / 2) :=
  have hBmod : B % 2 = 1 := Nat.odd_iff.1 hB_odd
  have : NeZero B := ⟨by omega⟩
  { toFun := projLift
      (fun x ↦
        have hx0 : 0 < x.1.val := val_pos_of_ne_zero x.2
        have hxB : x.1.val < B := ZMod.val_lt x.1
        if h : 2 * x.1.val < B then ⟨x.1.val - 1, by omega⟩ else ⟨B - x.1.val - 1, by omega⟩)
      (fun x y hxy ↦ by
        rcases hxy with h | h
        · simp [Subtype.ext h]
        · have hx0 := val_pos_of_ne_zero x.2
          have hy0 := val_pos_of_ne_zero y.2
          have hxB := ZMod.val_lt x.1
          have hyB := ZMod.val_lt y.1
          have hsum := val_add_val_eq_of_eq_neg x.2 y.2 h
          by_cases hx2 : 2 * x.1.val < B
          · have hy2 : ¬ 2 * y.1.val < B := by omega
            simp only [hx2, hy2, ↓reduceDIte, Fin.ext_iff]; omega
          · have hy2 : 2 * y.1.val < B := by omega
            simp only [hx2, hy2, ↓reduceDIte, Fin.ext_iff]; omega)
    invFun := fun i ↦
      projClass ((i.1 + 1 : ℕ) : ZMod B) (natCast_ne_zero_of_pos_of_lt (by omega) (by omega))
    left_inv := fun q ↦ Quotient.inductionOn q fun ⟨x, hx⟩ ↦ by
      have hx0 := val_pos_of_ne_zero hx
      have hxB := ZMod.val_lt x
      rw [projClass_mk, projLift_projClass]
      dsimp only
      split_ifs with h2 <;> rw [projClass_eq_iff]
      · left; rw [Nat.sub_add_cancel hx0, ZMod.natCast_zmod_val]
      · right; rw [Nat.sub_add_cancel (by omega), Nat.cast_sub hxB.le, ZMod.natCast_self,
          zero_sub, ZMod.natCast_zmod_val]
    right_inv := fun i ↦ by
      have hiB : i.1 + 1 < B := by omega
      have hval : ((i.1 + 1 : ℕ) : ZMod B).val = i.1 + 1 := ZMod.val_natCast_of_lt hiB
      dsimp only
      rw [projLift_projClass]
      dsimp only
      split_ifs with h2
      · ext; dsimp only; rw [hval]; omega
      · exfalso; rw [hval] at h2; omega }

/-- For odd `B`, `ProjRes B` has cardinality `(B - 1) / 2`. -/
lemma card_projRes {B : ℕ} [NeZero B] (hB_odd : Odd B) :
    Fintype.card (ProjRes B) = (B - 1) / 2 :=
  (Fintype.card_congr (projResEquivFin hB_odd)).trans (Fintype.card_fin _)

/-- Natural cardinality of `ProjRes B` for odd `B`. -/
lemma natCard_projRes {B : ℕ} (hB_odd : Odd B) :
    Nat.card (ProjRes B) = (B - 1) / 2 :=
  (Nat.card_congr (projResEquivFin hB_odd)).trans (Nat.card_fin _)

/-! ### Unordered projective pairs and doubling map -/

/-- Unordered pairs of distinct nonzero projective residue classes. -/
abbrev ProjPair (B : ℕ) : Type :=
  OffDiagPair (ProjRes B)

/-- Multiplying a nonzero residue modulo an odd integer `B` by `2` stays nonzero. -/
lemma two_mul_ne_zero_of_odd {B : ℕ} (hB_odd : Odd B) {x : ZMod B} (hx : x ≠ 0) :
    2 * x ≠ 0 := by
  have hu : IsUnit (2 : ZMod B) :=
    (ZMod.isUnit_iff_coprime 2 B).mpr (Nat.coprime_two_left.mpr hB_odd)
  simpa [hu.mul_right_eq_zero] using hx

/-- Projective doubling permutation `[x] ↦ [2x]` on `ProjRes B` for odd `B > 1`. -/
def doublingProj (B : ℕ) (hB_odd : Odd B) (hB1 : 1 < B) : Equiv.Perm (ProjRes B) :=
  let _ : NeZero B := ⟨by omega⟩
  let u : (ZMod B)ˣ := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hB_odd)
  have hu : (u : ZMod B) = 2 := ZMod.coe_unitOfCoprime 2 _
  { toFun := projLift
      (fun x ↦ projClass (2 * x.1) (two_mul_ne_zero_of_odd hB_odd x.2))
      (fun x y hxy ↦ by
        rw [projClass_eq_iff]
        rcases hxy with h | h
        · left; rw [h]
        · right; rw [h, mul_neg])
    invFun := projLift
      (fun x ↦ projClass ((u⁻¹ : (ZMod B)ˣ).1 * x.1) fun h0 ↦ x.2 <| by
        have h1 := congrArg ((u : ZMod B) * ·) h0
        rwa [← mul_assoc, Units.mul_inv, one_mul, mul_zero] at h1)
      (fun x y hxy ↦ by
        rw [projClass_eq_iff]
        rcases hxy with h | h
        · left; rw [h]
        · right; rw [h, mul_neg])
    left_inv := fun q ↦ Quotient.inductionOn q fun ⟨x, hx⟩ ↦ by
      rw [projClass_mk]
      dsimp only
      rw [projLift_projClass, projLift_projClass, projClass_eq_iff]
      dsimp only
      left
      rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
    right_inv := fun q ↦ Quotient.inductionOn q fun ⟨x, hx⟩ ↦ by
      rw [projClass_mk]
      dsimp only
      rw [projLift_projClass, projLift_projClass, projClass_eq_iff]
      dsimp only
      left
      rw [← hu, ← mul_assoc, Units.mul_inv, one_mul] }

/-- Action of `doublingProj` on a projective class `projClass x hx`. -/
@[simp]
lemma doublingProj_apply {B : ℕ} (hB_odd : Odd B) (hB1 : 1 < B)
    {x : ZMod B} (hx : x ≠ 0) :
    doublingProj B hB_odd hB1 (projClass x hx) =
      projClass (2 * x) (two_mul_ne_zero_of_odd hB_odd hx) := by
  unfold doublingProj projClass
  rfl

/-- Projective doubling permutation `{[r], [s]} ↦ {[2r], [2s]}` on `ProjPair B`. -/
def doublingPair (B : ℕ) (hB_odd : Odd B) (hB1 : 1 < B) : Equiv.Perm (ProjPair B) :=
  sym2Perm (doublingProj B hB_odd hB1)

/-- Definitional equation for `doublingPair`. -/
lemma doublingPair_def (B : ℕ) (hB_odd : Odd B) (hB1 : 1 < B) :
    doublingPair B hB_odd hB1 = sym2Perm (doublingProj B hB_odd hB1) := by
  unfold doublingPair
  rfl

/-- Underlying unordered pair of `doublingPair B hB_odd hB1 p`. -/
@[simp]
lemma doublingPair_apply_coe (B : ℕ) (hB_odd : Odd B) (hB1 : 1 < B) (p : ProjPair B) :
    (doublingPair B hB_odd hB1 p).1 = p.1.map (doublingProj B hB_odd hB1) := by
  rw [doublingPair_def]
  exact sym2Perm_apply_coe (doublingProj B hB_odd hB1) p

/-- Action of `doublingPair` on an explicit unordered pair `⟨s(x, y), h⟩`. -/
@[simp]
lemma doublingPair_apply_mk (B : ℕ) (hB_odd : Odd B) (hB1 : 1 < B)
    {x y : ProjRes B} (h : ¬ (s(x, y) : Sym2 (ProjRes B)).IsDiag) :
    doublingPair B hB_odd hB1 ⟨s(x, y), h⟩ =
      ⟨s(doublingProj B hB_odd hB1 x, doublingProj B hB_odd hB1 y),
        by simpa [Sym2.mk_isDiag_iff] using h⟩ := by
  rw [doublingPair_def]
  exact sym2Perm_apply_mk (doublingProj B hB_odd hB1) h

/-! ### Intermediate region `R` and the bijection `Φ` -/

/-- Predicate defining the intermediate half-sum / half-difference region `R`:
`0 < s < r`, `r + s < B`, and `r + s` odd. -/
def IsRS (B : ℕ) (p : ℕ × ℕ) : Prop :=
  p.2 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < B ∧ (p.1 + p.2) % 2 = 1

/-- Unfolding characterization of `IsRS`. -/
@[simp]
lemma isRS_iff (B : ℕ) (p : ℕ × ℕ) :
    IsRS B p ↔ p.2 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < B ∧ (p.1 + p.2) % 2 = 1 := by
  unfold IsRS
  rfl

/-- Subtype of coordinate pairs `(r, s)` in the intermediate region `R`. -/
abbrev RSRegion (B : ℕ) : Type :=
  { p : ℕ × ℕ // IsRS B p }

/-- Every element of `RSRegion B` witnesses `3 < B`. -/
lemma RSRegion.base_gt_three {B : ℕ} (q : RSRegion B) : 3 < B := by
  have hq := (isRS_iff B q.1).1 q.2
  omega

/-- Bijection between the stable odd region `StablePair B` and `RSRegion B` via
`(d₁, d₂) ↦ ((d₁ + d₂) / 2, (d₁ - d₂) / 2)`. -/
def stableEquivRS (B : ℕ) : StablePair B ≃ RSRegion B where
  toFun p := ⟨((p.1.d₁ + p.1.d₂) / 2, (p.1.d₁ - p.1.d₂) / 2), by
    have hp := (isStablePair_mod_two_iff p.1).1 p.2
    have hlt := p.1.d₁_lt
    rw [isRS_iff]
    omega⟩
  invFun q :=
    have hq := (isRS_iff B q.1).1 q.2
    ⟨⟨q.1.1 + q.1.2, q.1.1 - q.1.2, by omega, hq.2.2.1, by omega⟩, by
      rw [isStablePair_mod_two_iff]
      dsimp only
      omega⟩
  left_inv p := by
    have hp := (isStablePair_mod_two_iff p.1).1 p.2
    ext <;> dsimp only <;> omega
  right_inv q := by
    have hq := (isRS_iff B q.1).1 q.2
    ext <;> dsimp only <;> omega

/-- Forward formula for `stableEquivRS`. -/
@[simp]
lemma stableEquivRS_apply (B : ℕ) (p : StablePair B) :
    (stableEquivRS B p).1 = ((p.1.d₁ + p.1.d₂) / 2, (p.1.d₁ - p.1.d₂) / 2) := by
  unfold stableEquivRS
  rfl

/-- Outer difference of `(stableEquivRS B).symm q`. -/
@[simp]
lemma stableEquivRS_symm_d₁ (B : ℕ) (q : RSRegion B) :
    ((stableEquivRS B).symm q).1.d₁ = q.1.1 + q.1.2 := by
  unfold stableEquivRS
  rfl

/-- Inner difference of `(stableEquivRS B).symm q`. -/
@[simp]
lemma stableEquivRS_symm_d₂ (B : ℕ) (q : RSRegion B) :
    ((stableEquivRS B).symm q).1.d₂ = q.1.1 - q.1.2 := by
  unfold stableEquivRS
  rfl

/-- Among `(u, v)`, `(u, B - v)`, `(B - u, v)`, `(B - u, B - v)` for distinct projective
representatives `u, v < B` (`u ≠ v`, `u + v ≠ B`) in an odd base `B`, there is a unique ordered
pair with odd sum strictly less than `B`. -/
lemma existsUnique_oddSum_lt_of_projDistinct {B u v : ℕ} (hB_odd : Odd B)
    (huB : u < B) (hvB : v < B) (hne : u ≠ v) (hadd : u + v ≠ B) :
    ∃! p : ℕ × ℕ,
      (p = (u, v) ∨ p = (u, B - v) ∨ p = (B - u, v) ∨ p = (B - u, B - v)) ∧
        p.1 + p.2 < B ∧ (p.1 + p.2) % 2 = 1 := by
  have hBmod : B % 2 = 1 := Nat.odd_iff.1 hB_odd
  have hex : ∃ p : ℕ × ℕ,
      (p = (u, v) ∨ p = (u, B - v) ∨ p = (B - u, v) ∨ p = (B - u, B - v)) ∧
        p.1 + p.2 < B ∧ (p.1 + p.2) % 2 = 1 := by
    by_cases hpar : (u + v) % 2 = 1
    · by_cases hsum : u + v < B
      · exact ⟨(u, v), Or.inl rfl, hsum, hpar⟩
      · exact ⟨(B - u, B - v), Or.inr (Or.inr (Or.inr rfl)), by omega, by omega⟩
    · by_cases hord : u < v
      · exact ⟨(u, B - v), Or.inr (Or.inl rfl), by omega, by omega⟩
      · exact ⟨(B - u, v), Or.inr (Or.inr (Or.inl rfl)), by omega, by omega⟩
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  rcases hp with ⟨hp_mem, hp_lt, hp_odd⟩
  rcases hq with ⟨hq_mem, hq_lt, hq_odd⟩
  rcases hq_mem with rfl | rfl | rfl | rfl <;>
    rcases hp_mem with rfl | rfl | rfl | rfl <;>
    first | rfl | omega

/-- The first coordinate `r` of `q : RSRegion B` is nonzero modulo `B`. -/
lemma rs_fst_ne_zero {B : ℕ} (q : RSRegion B) : (q.1.1 : ZMod B) ≠ 0 := by
  have hq := (isRS_iff B q.1).1 q.2
  exact natCast_ne_zero_of_pos_of_lt (by omega) (by omega)

/-- The second coordinate `s` of `q : RSRegion B` is nonzero modulo `B`. -/
lemma rs_snd_ne_zero {B : ℕ} (q : RSRegion B) : (q.1.2 : ZMod B) ≠ 0 := by
  have hq := (isRS_iff B q.1).1 q.2
  exact natCast_ne_zero_of_pos_of_lt hq.2.1 (by omega)

private lemma projClass_nat_eq_iff {B a b : ℕ} (ha0 : 0 < a) (haB : a < B)
    (hb0 : 0 < b) (hbB : b < B) (ha : (a : ZMod B) ≠ 0) (hb : (b : ZMod B) ≠ 0) :
    projClass (a : ZMod B) ha = projClass (b : ZMod B) hb ↔ a = b ∨ a = B - b := by
  have : NeZero B := ⟨by omega⟩
  rw [projClass_eq_iff]
  constructor
  · rintro (h | h)
    · left
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt haB, ZMod.val_natCast_of_lt hbB] at hv
    · right
      have hsum := nat_add_eq_of_cast_eq_neg ha0 haB hb0 hbB h
      omega
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · right
      rw [Nat.cast_sub hbB.le, ZMod.natCast_self, zero_sub]

private lemma rs_projClass_ne {B : ℕ} (q : RSRegion B) :
    projClass (q.1.1 : ZMod B) (rs_fst_ne_zero q) ≠
      projClass (q.1.2 : ZMod B) (rs_snd_ne_zero q) := by
  have hq := (isRS_iff B q.1).1 q.2
  intro heq
  rw [projClass_nat_eq_iff (by omega) (by omega) hq.2.1 (by omega)] at heq
  omega

private lemma mem_four_of_pair {B u v a b : ℕ}
    (ha : a = u ∨ a = B - u) (hb : b = v ∨ b = B - v) :
    (a, b) = (u, v) ∨ (a, b) = (u, B - v) ∨
      (a, b) = (B - u, v) ∨ (a, b) = (B - u, B - v) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- Bijection `(r, s) ↦ {[r], [s]}` from `RSRegion B` to `ProjPair B` for odd `B > 3`. -/
noncomputable def rsEquivProjPair (B : ℕ) (hB_odd : Odd B) (hB3 : 3 < B) :
    RSRegion B ≃ ProjPair B :=
  have : NeZero B := ⟨by omega⟩
  let φ : RSRegion B → ProjPair B := fun q ↦
    ⟨s(projClass (q.1.1 : ZMod B) (rs_fst_ne_zero q),
       projClass (q.1.2 : ZMod B) (rs_snd_ne_zero q)),
     by simpa [Sym2.mk_isDiag_iff] using rs_projClass_ne q⟩
  Equiv.ofBijective φ
    (by
      constructor
      · intro q₁ q₂ hq
        have h1 := (isRS_iff B q₁.1).1 q₁.2
        have h2 := (isRS_iff B q₂.1).1 q₂.2
        have hsym := congrArg Subtype.val hq
        dsimp only [φ] at hsym
        rw [Sym2.eq_iff] at hsym
        have huniq := existsUnique_oddSum_lt_of_projDistinct hB_odd
          (show q₁.1.1 < B by omega) (show q₁.1.2 < B by omega) (by omega) (by omega)
        have hq1 : q₁.1 = (q₁.1.1, q₁.1.2) ∨ q₁.1 = (q₁.1.1, B - q₁.1.2) ∨
            q₁.1 = (B - q₁.1.1, q₁.1.2) ∨ q₁.1 = (B - q₁.1.1, B - q₁.1.2) := Or.inl rfl
        rcases hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have ha' := (projClass_nat_eq_iff (by omega) (by omega) (by omega) (by omega)
            (rs_fst_ne_zero q₂) (rs_fst_ne_zero q₁)).1 ha.symm
          have hb' := (projClass_nat_eq_iff h2.2.1 (by omega) h1.2.1 (by omega)
            (rs_snd_ne_zero q₂) (rs_snd_ne_zero q₁)).1 hb.symm
          exact Subtype.ext (huniq.unique ⟨hq1, h1.2.2.1, h1.2.2.2⟩
            ⟨mem_four_of_pair ha' hb', h2.2.2.1, h2.2.2.2⟩)
        · have ha' := (projClass_nat_eq_iff h2.2.1 (by omega) (by omega) (by omega)
            (rs_snd_ne_zero q₂) (rs_fst_ne_zero q₁)).1 ha.symm
          have hb' := (projClass_nat_eq_iff (by omega) (by omega) h1.2.1 (by omega)
            (rs_fst_ne_zero q₂) (rs_snd_ne_zero q₁)).1 hb.symm
          have hsw := huniq.unique ⟨mem_four_of_pair ha' hb', by rw [add_comm]; exact h2.2.2.1,
            by rw [add_comm]; exact h2.2.2.2⟩ ⟨hq1, h1.2.2.1, h1.2.2.2⟩
          have hf := congrArg Prod.fst hsw
          have hs := congrArg Prod.snd hsw
          omega
      · rintro ⟨z, hz⟩
        revert hz
        refine Sym2.ind (fun qx qy hz ↦ ?_) z
        revert hz
        refine Quotient.inductionOn qx fun ⟨x, hx⟩ ↦ Quotient.inductionOn qy fun ⟨y, hy⟩ hz ↦ ?_
        have hx0 := val_pos_of_ne_zero hx
        have hy0 := val_pos_of_ne_zero hy
        have hxB := ZMod.val_lt x
        have hyB := ZMod.val_lt y
        have hne_p : projClass x hx ≠ projClass y hy := by
          rw [projClass_mk, projClass_mk, Sym2.mk_isDiag_iff] at hz
          exact hz
        have hne : x.val ≠ y.val := fun h ↦ hne_p <| by
          have hxy : x = y := by rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, h]
          simp [hxy]
        have hadd : x.val + y.val ≠ B := fun h ↦ hne_p <| by
          rw [projClass_eq_iff]
          right
          have hz0 : ((x.val + y.val : ℕ) : ZMod B) = 0 := by rw [h, ZMod.natCast_self]
          push_cast at hz0
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz0
          exact eq_neg_of_add_eq_zero_left hz0
        obtain ⟨⟨a, b⟩, ⟨hmem, hlt, hodd⟩, _⟩ :=
          existsUnique_oddSum_lt_of_projDistinct hB_odd hxB hyB hne hadd
        have ha_mem : a = x.val ∨ a = B - x.val := by
          rcases hmem with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> tauto
        have hb_mem : b = y.val ∨ b = B - y.val := by
          rcases hmem with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> tauto
        have ha0 : 0 < a := by rcases ha_mem with rfl | rfl <;> omega
        have hb0 : 0 < b := by rcases hb_mem with rfl | rfl <;> omega
        have hrs : IsRS B (max a b, min a b) :=
          (isRS_iff B _).2 ⟨by omega, by omega, by omega, by omega⟩
        refine ⟨⟨(max a b, min a b), hrs⟩, Subtype.ext ?_⟩
        have hax : projClass (a : ZMod B) (natCast_ne_zero_of_pos_of_lt ha0 (by omega)) =
            projClass x hx := by
          simpa [ZMod.natCast_zmod_val] using (projClass_nat_eq_iff ha0 (by omega) hx0 hxB
            (natCast_ne_zero_of_pos_of_lt ha0 (by omega))
            (natCast_ne_zero_of_pos_of_lt hx0 hxB)).2 ha_mem
        have hby : projClass (b : ZMod B) (natCast_ne_zero_of_pos_of_lt hb0 (by omega)) =
            projClass y hy := by
          simpa [ZMod.natCast_zmod_val] using (projClass_nat_eq_iff hb0 (by omega) hy0 hyB
            (natCast_ne_zero_of_pos_of_lt hb0 (by omega))
            (natCast_ne_zero_of_pos_of_lt hy0 hyB)).2 hb_mem
        dsimp only [φ]
        rw [projClass_mk, projClass_mk]
        rcases le_total a b with hle | hle
        · rw [Sym2.eq_swap]
          simp only [max_eq_right hle, min_eq_left hle]
          rw [← hax, ← hby, Sym2.eq_iff]
          exact Or.inl ⟨(projClass_eq_iff _ _).2 (Or.inl rfl),
            (projClass_eq_iff _ _).2 (Or.inl rfl)⟩
        · simp only [max_eq_left hle, min_eq_right hle]
          rw [← hax, ← hby, Sym2.eq_iff]
          exact Or.inl ⟨(projClass_eq_iff _ _).2 (Or.inl rfl),
            (projClass_eq_iff _ _).2 (Or.inl rfl)⟩)

/-- Explicit formula for `rsEquivProjPair B hB_odd hB3`. -/
@[simp]
lemma rsEquivProjPair_apply (B : ℕ) (hB_odd : Odd B) (hB3 : 3 < B) (q : RSRegion B) :
    (rsEquivProjPair B hB_odd hB3 q).1 =
      s(projClass (q.1.1 : ZMod B) (rs_fst_ne_zero q),
        projClass (q.1.2 : ZMod B) (rs_snd_ne_zero q)) := by
  unfold rsEquivProjPair
  rfl

/-- Half-sum `(d₁ + d₂) / 2` of a stable pair is nonzero modulo `B`. -/
lemma stable_halfSum_ne_zero {B : ℕ} (p : StablePair B) :
    (((p.1.d₁ + p.1.d₂) / 2 : ℕ) : ZMod B) ≠ 0 :=
  rs_fst_ne_zero (stableEquivRS B p)

/-- Half-difference `(d₁ - d₂) / 2` of a stable pair is nonzero modulo `B`. -/
lemma stable_halfDiff_ne_zero {B : ℕ} (p : StablePair B) :
    (((p.1.d₁ - p.1.d₂) / 2 : ℕ) : ZMod B) ≠ 0 :=
  rs_snd_ne_zero (stableEquivRS B p)

/-- Bijection `Φ : StablePair B ≃ ProjPair B` given by
`(d₁, d₂) ↦ {[(d₁ + d₂) / 2], [(d₁ - d₂) / 2]}`. -/
noncomputable def phiEquiv (B : ℕ) (hB_odd : Odd B) (hB3 : 3 < B) :
    StablePair B ≃ ProjPair B :=
  (stableEquivRS B).trans (rsEquivProjPair B hB_odd hB3)

/-- Definitional factorization of `phiEquiv`. -/
lemma phiEquiv_def (B : ℕ) (hB_odd : Odd B) (hB3 : 3 < B) :
    phiEquiv B hB_odd hB3 = (stableEquivRS B).trans (rsEquivProjPair B hB_odd hB3) := by
  unfold phiEquiv
  rfl

/-- Explicit image of `(d₁, d₂)` under `phiEquiv`. -/
@[simp]
lemma phiEquiv_apply (B : ℕ) (hB_odd : Odd B) (hB3 : 3 < B) (p : StablePair B) :
    (phiEquiv B hB_odd hB3 p).1 =
      s(projClass (((p.1.d₁ + p.1.d₂) / 2 : ℕ) : ZMod B) (stable_halfSum_ne_zero p),
        projClass (((p.1.d₁ - p.1.d₂) / 2 : ℕ) : ZMod B) (stable_halfDiff_ne_zero p)) := by
  rw [phiEquiv_def]
  simp [Equiv.trans_apply]

/-! ### Conjugacy with projective doubling and structural theorem -/

private lemma projClass_eq_two_mul_of_nat {B r x : ℕ} (hx : (x : ZMod B) ≠ 0)
    (hr : 2 * (r : ZMod B) ≠ 0)
    (hcase : x + 2 * r = B ∨ B + x = 2 * r ∨ (x = 1 ∧ (2 * r + 1 = B ∨ 2 * r = B + 1))) :
    projClass (x : ZMod B) hx = projClass (2 * (r : ZMod B)) hr := by
  apply Quotient.sound
  rcases hcase with h | h | ⟨rfl, h | h⟩
  · right
    have hz : ((x + 2 * r : ℕ) : ZMod B) = 0 := by rw [h, ZMod.natCast_self]
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  · left
    have hz : ((B + x : ℕ) : ZMod B) = ((2 * r : ℕ) : ZMod B) := congrArg Nat.cast h
    push_cast at hz
    simpa [ZMod.natCast_self] using hz
  · right
    have hz : ((1 + 2 * r : ℕ) : ZMod B) = 0 := by rw [add_comm, h, ZMod.natCast_self]
    push_cast at hz
    simpa using add_eq_zero_iff_eq_neg.mp hz
  · left
    have hz : ((2 * r : ℕ) : ZMod B) = ((B + 1 : ℕ) : ZMod B) := congrArg Nat.cast h
    push_cast at hz
    simpa [ZMod.natCast_self] using hz.symm

private lemma projClass_eq_of_nat_eq_two_mul {B s x : ℕ} (hx : (x : ZMod B) ≠ 0)
    (hs : 2 * (s : ZMod B) ≠ 0) (heq : x = 2 * s) :
    projClass (x : ZMod B) hx = projClass (2 * (s : ZMod B)) hs := by
  rw [projClass_eq_iff]
  left
  rw [heq]
  push_cast
  rfl

/-- Conjugacy on the stable odd region: `Φ(K_B(p)) = {[2r], [2s]}` for `p ∈ StablePair B`. -/
theorem prop_conjugacy {B : ℕ} (hB_odd : Odd B) (hB3 : 3 < B) (p : StablePair B) :
    phiEquiv B hB_odd hB3 (kaprekarMapStable B hB_odd hB3 p) =
      doublingPair B hB_odd (by omega) (phiEquiv B hB_odd hB3 p) := by
  have hp := (isStablePair_mod_two_iff p.1).1 p.2
  have hp' := (isStablePair_mod_two_iff (kaprekarMapStable B hB_odd hB3 p).1).1
    (kaprekarMapStable B hB_odd hB3 p).2
  have hd1B := p.1.d₁_lt
  have hBmod := Nat.odd_iff.1 hB_odd
  set r := (p.1.d₁ + p.1.d₂) / 2
  set s := (p.1.d₁ - p.1.d₂) / 2
  set p' := kaprekarMapStable B hB_odd hB3 p
  have hp'1 : p'.1.d₁ = (kaprekarMap B p.1).d₁ :=
    congrArg DiffPair.d₁ (kaprekarMapStable_coe B hB_odd hB3 p)
  have hp'2 : p'.1.d₂ = (kaprekarMap B p.1).d₂ :=
    congrArg DiffPair.d₂ (kaprekarMapStable_coe B hB_odd hB3 p)
  set r' := (p'.1.d₁ + p'.1.d₂) / 2
  set s' := (p'.1.d₁ - p'.1.d₂) / 2
  ext1
  simp only [phiEquiv_apply, doublingPair_apply_coe, Sym2.map_mk, doublingProj_apply]
  rcases acde_cases_exhaustive hB_odd hp.2.1 hp.1 with ⟨h1a, h1b⟩ | h25
  · obtain ⟨hd1', hd2'⟩ := kaprekarMap_acde_row1 hp.2.1 hp.1 h1a h1b
    have hp1 : p'.1.d₁ = p.1.d₁ - p.1.d₂ + 1 := hp'1.trans hd1'
    have hp2 : p'.1.d₂ = p.1.d₁ - p.1.d₂ - 1 := hp'2.trans hd2'
    rw [Sym2.eq_swap,
      projClass_eq_two_mul_of_nat (stable_halfDiff_ne_zero p')
        (two_mul_ne_zero_of_odd hB_odd (stable_halfSum_ne_zero p))
        (Or.inr (Or.inr ⟨by omega, by omega⟩)),
      projClass_eq_of_nat_eq_two_mul (stable_halfSum_ne_zero p')
        (two_mul_ne_zero_of_odd hB_odd (stable_halfDiff_ne_zero p)) (by omega)]
  · rcases h25 with h2 | ⟨h3a, h3b, h3c⟩ | ⟨h4a, h4b⟩ | h5
    · obtain ⟨hd1', hd2'⟩ := kaprekarMap_acde_row2 hp.2.1 hp.1 h2
      have hp1 : p'.1.d₁ = B - 2 * p.1.d₂ := hp'1.trans hd1'
      have hp2 : p'.1.d₂ = B - 2 * p.1.d₁ := hp'2.trans hd2'
      rw [projClass_eq_two_mul_of_nat (stable_halfSum_ne_zero p')
          (two_mul_ne_zero_of_odd hB_odd (stable_halfSum_ne_zero p)) (Or.inl (by omega)),
        projClass_eq_of_nat_eq_two_mul (stable_halfDiff_ne_zero p')
          (two_mul_ne_zero_of_odd hB_odd (stable_halfDiff_ne_zero p)) (by omega)]
    · obtain ⟨hd1', hd2'⟩ := kaprekarMap_acde_row3 hp.2.1 hp.1 h3a h3b h3c
      have hp1 : p'.1.d₁ = 2 * p.1.d₁ - B := hp'1.trans hd1'
      have hp2 : p'.1.d₂ = B - 2 * p.1.d₂ := hp'2.trans hd2'
      rw [Sym2.eq_swap,
        projClass_eq_two_mul_of_nat (stable_halfDiff_ne_zero p')
          (two_mul_ne_zero_of_odd hB_odd (stable_halfSum_ne_zero p)) (Or.inr (Or.inl (by omega))),
        projClass_eq_of_nat_eq_two_mul (stable_halfSum_ne_zero p')
          (two_mul_ne_zero_of_odd hB_odd (stable_halfDiff_ne_zero p)) (by omega)]
    · obtain ⟨hd1', hd2'⟩ := kaprekarMap_acde_row4 hp.2.1 hp.1 h4a h4b
      have hp1 : p'.1.d₁ = B - 2 * p.1.d₂ := hp'1.trans hd1'
      have hp2 : p'.1.d₂ = 2 * p.1.d₁ - B := hp'2.trans hd2'
      rw [Sym2.eq_swap,
        projClass_eq_two_mul_of_nat (stable_halfDiff_ne_zero p')
          (two_mul_ne_zero_of_odd hB_odd (stable_halfSum_ne_zero p)) (Or.inl (by omega)),
        projClass_eq_of_nat_eq_two_mul (stable_halfSum_ne_zero p')
          (two_mul_ne_zero_of_odd hB_odd (stable_halfDiff_ne_zero p)) (by omega)]
    · obtain ⟨hd1', hd2'⟩ := kaprekarMap_acde_row5 hp.2.1 hp.1 h5
      have hp1 : p'.1.d₁ = 2 * p.1.d₁ - B := hp'1.trans hd1'
      have hp2 : p'.1.d₂ = 2 * p.1.d₂ - B := hp'2.trans hd2'
      rw [projClass_eq_two_mul_of_nat (stable_halfSum_ne_zero p')
          (two_mul_ne_zero_of_odd hB_odd (stable_halfSum_ne_zero p)) (Or.inr (Or.inl (by omega))),
        projClass_eq_of_nat_eq_two_mul (stable_halfDiff_ne_zero p')
          (two_mul_ne_zero_of_odd hB_odd (stable_halfDiff_ne_zero p)) (by omega)]

/-- Main structural classification for four-digit Kaprekar dynamics in odd bases `B > 3`:
forward invariance of `StablePair B`, three-step absorption from `DiffPair B`, bijectivity of
`phiEquiv`, and semiconjugacy to `doublingPair`. -/
theorem thm_structural {B : ℕ} (hB_odd : Odd B) (hB3 : 3 < B) :
    (∀ {p : DiffPair B}, IsStablePair p → IsStablePair (kaprekarMap B p)) ∧
      (∀ p : DiffPair B, IsStablePair ((kaprekarMap B)^[3] p)) ∧
      Function.Bijective (phiEquiv B hB_odd hB3) ∧
      Function.Semiconj (phiEquiv B hB_odd hB3) (kaprekarMapStable B hB_odd hB3)
        (doublingPair B hB_odd (by omega)) :=
  ⟨fun hp ↦ kaprekarMap_stable_invariant hB_odd hB3 hp,
   kaprekarMap_iterate_three_mem_stable hB_odd hB3,
   (phiEquiv B hB_odd hB3).bijective,
   prop_conjugacy hB_odd hB3⟩

/-! ### Periodic points and cycle-invariant transfer -/

/-- Every point in `StablePair B` is a periodic point of `kaprekarMap B` for odd `B > 3`. -/
theorem stablePair_mem_periodicPts {B : ℕ} (hB_odd : Odd B) (hB3 : 3 < B)
    (p : StablePair B) :
    p.1 ∈ Function.periodicPts (kaprekarMap B) := by
  have : NeZero B := ⟨by omega⟩
  let τ := doublingPair B hB_odd (by omega)
  have hper : phiEquiv B hB_odd hB3 p ∈ Function.periodicPts (τ : ProjPair B → ProjPair B) :=
    τ.injective.mem_periodicPts (phiEquiv B hB_odd hB3 p)
  rcases hper with ⟨n, hn, hfix⟩
  refine ⟨n, hn, ?_⟩
  have hsem : Function.Semiconj (phiEquiv B hB_odd hB3)
      (kaprekarMapStable B hB_odd hB3) τ := prop_conjugacy hB_odd hB3
  have hit : phiEquiv B hB_odd hB3 ((kaprekarMapStable B hB_odd hB3)^[n] p) =
      phiEquiv B hB_odd hB3 p := by
    rw [hsem.iterate_right n p]
    exact hfix
  have hinj : (kaprekarMapStable B hB_odd hB3)^[n] p = p :=
    (phiEquiv B hB_odd hB3).injective hit
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← kaprekarMapStable_iterate_coe B hB_odd hB3 n p,
    hinj]

/-- Equivalence between `Function.periodicPts (kaprekarMap B)` and `StablePair B` for
odd `B > 3`. -/
noncomputable def periodicPtsStableEquiv (B : ℕ) (hB_odd : Odd B) (hB3 : 3 < B) :
    Function.periodicPts (kaprekarMap B) ≃ StablePair B where
  toFun q := ⟨q.1, periodicPt_mem_stable hB_odd hB3 q.2⟩
  invFun p := ⟨p.1, stablePair_mem_periodicPts hB_odd hB3 p⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Underlying difference pair of `periodicPtsStableEquiv B hB_odd hB3 q`. -/
@[simp]
lemma periodicPtsStableEquiv_apply (B : ℕ) (hB_odd : Odd B) (hB3 : 3 < B)
    (q : Function.periodicPts (kaprekarMap B)) :
    (periodicPtsStableEquiv B hB_odd hB3 q).1 = q.1 := by
  unfold periodicPtsStableEquiv
  rfl

/-- Underlying difference pair of `(periodicPtsStableEquiv B hB_odd hB3).symm p`. -/
@[simp]
lemma periodicPtsStableEquiv_symm_apply (B : ℕ) (hB_odd : Odd B) (hB3 : 3 < B)
    (p : StablePair B) :
    ((periodicPtsStableEquiv B hB_odd hB3).symm p).1 = p.1 := by
  unfold periodicPtsStableEquiv
  rfl

/-- `periodicPtsStableEquiv` intertwines `kaprekarMap B` and `kaprekarMapStable`. -/
lemma periodicPtsStableEquiv_semiconj (B : ℕ) (hB_odd : Odd B) (hB3 : 3 < B) :
    Function.Semiconj (periodicPtsStableEquiv B hB_odd hB3)
      (fun q ↦ ⟨kaprekarMap B q.1, (Function.bijOn_periodicPts (kaprekarMap B)).mapsTo q.2⟩)
      (kaprekarMapStable B hB_odd hB3) := by
  intro q
  ext1 <;> rw [periodicPtsStableEquiv_apply, kaprekarMapStable_coe, periodicPtsStableEquiv_apply]

/-- Cycle-preserving equivalence between `Function.periodicPts (kaprekarMap B)` and `ProjPair B`
for odd `B > 3`. -/
noncomputable def periodicPtsKaprekarEquivProjPair (B : ℕ) (hB_odd : Odd B) (hB3 : 3 < B) :
    Function.periodicPts (kaprekarMap B) ≃ ProjPair B :=
  (periodicPtsStableEquiv B hB_odd hB3).trans (phiEquiv B hB_odd hB3)

/-- Definitional factorization of `periodicPtsKaprekarEquivProjPair`. -/
lemma periodicPtsKaprekarEquivProjPair_def (B : ℕ) (hB_odd : Odd B) (hB3 : 3 < B) :
    periodicPtsKaprekarEquivProjPair B hB_odd hB3 =
      (periodicPtsStableEquiv B hB_odd hB3).trans (phiEquiv B hB_odd hB3) := by
  unfold periodicPtsKaprekarEquivProjPair
  rfl

/-- `periodicPtsKaprekarEquivProjPair` intertwines `kaprekarMap B` and `doublingPair`. -/
lemma periodicPtsKaprekarEquivProjPair_semiconj (B : ℕ) (hB_odd : Odd B) (hB3 : 3 < B) :
    Function.Semiconj (periodicPtsKaprekarEquivProjPair B hB_odd hB3)
      (fun q ↦ ⟨kaprekarMap B q.1, (Function.bijOn_periodicPts (kaprekarMap B)).mapsTo q.2⟩)
      (doublingPair B hB_odd (by omega)) := by
  intro q
  rw [periodicPtsKaprekarEquivProjPair_def, Equiv.trans_apply, Equiv.trans_apply,
    periodicPtsStableEquiv_semiconj B hB_odd hB3 q, prop_conjugacy hB_odd hB3]

/-- Cycle-preserving equivalence between periodic digit strings under `kaprekarDigitStep B` and
`ProjPair B` for odd `B > 3`. -/
noncomputable def periodicPtsDigitEquivProjPair (B : ℕ) (hB_odd : Odd B) (hB3 : 3 < B) :
    Function.periodicPts (kaprekarDigitStep B) ≃ ProjPair B :=
  (periodicPtsEquiv B).trans (periodicPtsKaprekarEquivProjPair B hB_odd hB3)

private noncomputable def periodicPtsDigitEquivDoubling (B : ℕ) (hB_odd : Odd B) (hB3 : 3 < B) :
    Function.periodicPts (kaprekarDigitStep B) ≃
      Function.periodicPts (doublingPair B hB_odd (by omega) : ProjPair B → ProjPair B) :=
  have : NeZero B := ⟨by omega⟩
  (periodicPtsDigitEquivProjPair B hB_odd hB3).trans
    { toFun := fun p ↦
        ⟨p, (doublingPair B hB_odd (by omega)).injective.mem_periodicPts p⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma periodicPtsDigitEquivDoubling_semiconj (B : ℕ) (hB_odd : Odd B) (hB3 : 3 < B) :
    Function.Semiconj (periodicPtsDigitEquivDoubling B hB_odd hB3)
      (fun w ↦ ⟨kaprekarDigitStep B w.1,
        (Function.bijOn_periodicPts (kaprekarDigitStep B)).mapsTo w.2⟩)
      (fun p ↦ ⟨doublingPair B hB_odd (by omega) p.1,
        (Function.bijOn_periodicPts
          (doublingPair B hB_odd (by omega) : ProjPair B → ProjPair B)).mapsTo p.2⟩) := by
  intro w
  ext1
  change periodicPtsKaprekarEquivProjPair B hB_odd hB3
      (periodicPtsEquiv B ⟨kaprekarDigitStep B w.1, _⟩) =
    doublingPair B hB_odd (by omega)
      (periodicPtsKaprekarEquivProjPair B hB_odd hB3 (periodicPtsEquiv B w))
  rw [periodicPtsEquiv_semiconj B w]
  exact periodicPtsKaprekarEquivProjPair_semiconj B hB_odd hB3 (periodicPtsEquiv B w)

/-- Number of terminal `L`-cycles of `kaprekarDigitStep B` equals the number of `L`-cycles of
`doublingPair B` for odd `B > 3`. -/
theorem terminalCycleCount_kaprekarDigitStep_eq {B : ℕ} (hB_odd : Odd B) (hB3 : 3 < B)
    (L : ℕ) :
    terminalCycleCount (kaprekarDigitStep B) L =
      permCycleCount (doublingPair B hB_odd (by omega)) L := by
  have : NeZero B := ⟨by omega⟩
  exact (terminalCycleCount_eq_of_semiconj (periodicPtsDigitEquivDoubling B hB_odd hB3)
    (periodicPtsDigitEquivDoubling_semiconj B hB_odd hB3) L).trans
    (terminalCycleCount_perm (doublingPair B hB_odd (by omega)) L)

/-- Total number of terminal cycles of `kaprekarDigitStep B` equals the total number of cycles
of `doublingPair B` for odd `B > 3`. -/
theorem totalTerminalCycles_kaprekarDigitStep_eq {B : ℕ} (hB_odd : Odd B) (hB3 : 3 < B) :
    totalTerminalCycles (kaprekarDigitStep B) =
      Nat.card (PermCycle (doublingPair B hB_odd (by omega))) := by
  have : NeZero B := ⟨by omega⟩
  exact (totalTerminalCycles_eq_of_semiconj (periodicPtsDigitEquivDoubling B hB_odd hB3)
    (periodicPtsDigitEquivDoubling_semiconj B hB_odd hB3)).trans
    (totalTerminalCycles_perm (doublingPair B hB_odd (by omega)))

/-- Maximum terminal cycle length of `kaprekarDigitStep B` equals that of `doublingPair B` for
odd `B > 3`. -/
theorem maxTerminalCycleLen_kaprekarDigitStep_eq {B : ℕ} (hB_odd : Odd B) (hB3 : 3 < B) :
    maxTerminalCycleLen (kaprekarDigitStep B) =
      maxTerminalCycleLen (doublingPair B hB_odd (by omega) : ProjPair B → ProjPair B) :=
  maxTerminalCycleLen_eq_of_semiconj
    (periodicPtsDigitEquivDoubling B hB_odd hB3)
    (periodicPtsDigitEquivDoubling_semiconj B hB_odd hB3)

/-! ### Concrete base-11 checks -/

/-- Base-`11` bijection check: `Φ(7, 3) = {[5], [2]} = {[6], [9]}`. -/
lemma ex_bijection_base11 :
    let p : StablePair 11 :=
      ⟨⟨7, 3, by decide, by decide, by decide⟩, by rw [isStablePair_iff]; decide⟩
    (phiEquiv 11 (by decide) (by decide) p).1 =
        s(projClass (5 : ZMod 11) (by decide), projClass (2 : ZMod 11) (by decide)) ∧
      projClass (2 : ZMod 11) (by decide) = projClass (9 : ZMod 11) (by decide) ∧
      projClass (5 : ZMod 11) (by decide) = projClass (6 : ZMod 11) (by decide) := by
  intro p
  refine ⟨by simp [phiEquiv_apply, p], ?_, ?_⟩
  · exact (projClass_eq_iff _ _).2 (Or.inr (by decide))
  · exact (projClass_eq_iff _ _).2 (Or.inr (by decide))

/-- Base-`11` conjugacy check: `(5, 1) ↦ (9, 1)` corresponds to `{[3], [2]} ↦ {[5], [4]}`. -/
lemma ex_conjugacy_base11 :
    let p : StablePair 11 :=
      ⟨⟨5, 1, by decide, by decide, by decide⟩, by rw [isStablePair_iff]; decide⟩
    let q : StablePair 11 :=
      ⟨⟨9, 1, by decide, by decide, by decide⟩, by rw [isStablePair_iff]; decide⟩
    kaprekarMapStable 11 (by decide) (by decide) p = q ∧
      (phiEquiv 11 (by decide) (by decide) p).1 =
        s(projClass (3 : ZMod 11) (by decide), projClass (2 : ZMod 11) (by decide)) ∧
      (phiEquiv 11 (by decide) (by decide) q).1 =
        s(projClass (5 : ZMod 11) (by decide), projClass (4 : ZMod 11) (by decide)) ∧
      doublingPair 11 (by decide) (by decide) (phiEquiv 11 (by decide) (by decide) p) =
        phiEquiv 11 (by decide) (by decide) q := by
  intro p q
  have hstep : kaprekarMapStable 11 (by decide) (by decide) p = q := by
    have hrow2 := kaprekarMap_acde_row2 (p := p.1) (by decide) (by decide) (by decide)
    have hp1 : p.1.d₁ = 5 := rfl
    have hp2 : p.1.d₂ = 1 := rfl
    have hq1 : q.1.d₁ = 9 := rfl
    have hq2 : q.1.d₂ = 1 := rfl
    rw [hp1, hp2] at hrow2
    ext1 <;> rw [kaprekarMapStable_coe] <;> omega
  refine ⟨hstep, by simp [phiEquiv_apply, p], by simp [phiEquiv_apply, q], ?_⟩
  rw [← hstep]
  exact (prop_conjugacy (by decide) (by decide) p).symm

end

end Papers.arxiv_2606_20439
