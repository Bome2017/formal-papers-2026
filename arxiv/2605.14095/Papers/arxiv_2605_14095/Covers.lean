module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Cocke, Mark L. Lewis, and
   Ryan McCulloch, "The category of centralizer lattices of groups", arXiv:2605.14095 (v1),
   https://arxiv.org/abs/2605.14095. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.PGroup.MaximalClassTwo
public import Papers.arxiv_2605_14095.CentralKernel

/-!
# Central Covers of Maximal-Class $2$-Groups

This module formalizes Lemmas 4.3 (`\label{lem: D_Q}`) and 4.4 (`\label{lem: Q_SD}`) of William
Cocke, Mark L. Lewis, and Ryan McCulloch, *"The category of centralizer lattices of groups"*
(`arXiv:2605.14095v1`):

- **Dihedral–quaternion cover (`DihedralQuaternionCover`)**: for $n > 2$, the order-$2^{n+1}$ split
  metacyclic group $\langle x, y \mid x^{2^{n-1}} = y^4 = 1,\, x^y = x^{-1} \rangle$ has central
  order-$2$ commutator-avoiding subgroups $Z_D = \langle y^2 \rangle$ and
  $Z_Q = \langle x^{2^{n-2}} y^2 \rangle$ with quotients `DihedralGroup (2 ^ (n - 1))` and
  `QuaternionGroup (2 ^ (n - 2))`, giving `dihedralQuaternionCentralizerLatticeIso`.
- **Analysis and repair of the quaternion–semidihedral cover (`PaperSemidihedralCover` and
  `QuaternionSemidihedralCover`)**: we prove all valid properties on the split presentation
  $\langle x, y \mid x^{2^{n-1}} = y^4 = 1,\, x^y = x^{2^{n-2}-1} \rangle$ ($n > 3$), formalize
  counterexamples for the $n = 3$ boundary, the $x^{2^{2n-1}} = 1$ exponent slip, and the split
  $Z_Q$-quotient across all $n > 3$, and construct the repaired order-$2^{n+1}$ cover
  `QuaternionSemidihedralCover n` ($n > 3$) giving `quaternionSemidihedralCentralizerLatticeIso`.

## Main declarations

- `DihedralQuaternionCover`, `dihedralCoverKernel`, `quaternionCoverKernel`,
  `DihedralQuaternionCover.dihedralCoverQuotientMulEquiv`,
  `DihedralQuaternionCover.quaternionCoverQuotientMulEquiv`,
  `dihedralQuaternionCentralizerLatticeIso`.
- `BoundaryThreeCover`,
  `BoundaryThreeCover.not_nonempty_quotient_boundaryThreeCover_mulEquiv_quaternion`,
  `ExponentSlipFourGroup`, `ExponentSlipFourGroup.relations_and_y_sq_not_mem_center`,
  `PaperSemidihedralCover`, `paperKernelQ`, `paperKernelSD`,
  `PaperSemidihedralCover.quotientPaperKernelSDMulEquiv`,
  `PaperSemidihedralCover.quotientPaperKernelQMulEquiv`,
  `PaperSemidihedralCover.not_nonempty_quotientPaperKernelQ_mulEquiv_quaternion`.
- `QuaternionSemidihedralCover`, `qsdQuaternionKernel`, `qsdSemidihedralKernel`,
  `QuaternionSemidihedralCover.qsdQuaternionQuotientMulEquiv`,
  `QuaternionSemidihedralCover.qsdSemidihedralQuotientMulEquiv`,
  `quaternionSemidihedralCentralizerLatticeIso`.

## Source correspondence

- `main.tex` (`\label{lem: D_Q}`, Lemma 4.3):
  `DihedralQuaternionCover`, `dihedralCoverKernel`, `quaternionCoverKernel`,
  `dihedralQuaternionCentralizerLatticeIso`.
- `main.tex` (`\label{lem: Q_SD}`, Lemma 4.4):
  `BoundaryThreeCover`, `ExponentSlipFourGroup`, `PaperSemidihedralCover`,
  `QuaternionSemidihedralCover`, `qsdQuaternionKernel`, `qsdSemidihedralKernel`,
  `quaternionSemidihedralCentralizerLatticeIso`.
-/

public section

namespace Papers.arxiv_2605_14095

open Subgroup
open scoped commutatorElement
/-! ### 0. Reusable Central-Involution Kernel and Quotient Helpers -/

section CentralInvolutionHelpers

private lemma pow_four_of_sq_eq_one {M : Type*} [Monoid M] {q : M} (hq : q ^ 2 = 1) :
    q ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hq, one_pow]
private lemma mem_zpowers_of_sq_eq_one {G : Type*} [Group G] {z u : G} (hz2 : z ^ 2 = 1) :
    u ∈ Subgroup.zpowers z ↔ u = 1 ∨ u = z := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inl (by rw [show m + m = (2 : ℤ) * m by ring, zpow_mul, zpow_two, ← sq, hz2,
        one_zpow])
    · exact Or.inr (by rw [zpow_add, zpow_mul, zpow_two, ← sq, hz2, one_zpow, one_mul, zpow_one])
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers u
private lemma natCard_zpowers_eq_two {G : Type*} [Group G] {z : G}
    (hz2 : z ^ 2 = 1) (hne : z ≠ 1) : Nat.card (Subgroup.zpowers z) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; rw [Nat.card_zpowers, orderOf_eq_prime hz2 hne]
private lemma zpowers_ne_bot_of_ne_one {G : Type*} [Group G] {z : G} (hne : z ≠ 1) :
    Subgroup.zpowers z ≠ ⊥ := by rwa [ne_eq, Subgroup.zpowers_eq_bot]
private lemma not_injective_mk'_of_ne_bot {G : Type*} [Group G] {Z : Subgroup G} [Z.Normal]
    (hne : Z ≠ ⊥) : ¬ Function.Injective (QuotientGroup.mk' Z) := by
  rwa [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk']
private lemma commutatorElement_eq_one_of_mem_zpowers {G : Type*} [Group G] {z : G}
    (hz2 : z ^ 2 = 1) (hnot : z ∉ commutator G) (g h : G)
    (hmem : ⁅g, h⁆ ∈ Subgroup.zpowers z) : ⁅g, h⁆ = 1 :=
  ((mem_zpowers_of_sq_eq_one hz2).mp hmem).resolve_right fun hz ↦
    hnot (hz ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h))

private noncomputable def mulEquivOfSurjectiveLift {G Q : Type*} [Group G] [Group Q]
    [Finite G] (Z : Subgroup G) [Z.Normal] (hcardZ : Nat.card Z = 2)
    (φ : G →* Q) (hsurj : Function.Surjective φ) (hker : Z ≤ φ.ker)
    (hcard : Nat.card G = 2 * Nat.card Q) : (G ⧸ Z) ≃* Q := by
  let f : (G ⧸ Z) →* Q := QuotientGroup.lift Z φ hker
  have hf_surj : Function.Surjective f := fun q ↦
    let ⟨g, hg⟩ := hsurj q; ⟨QuotientGroup.mk g, hg⟩
  have hG_pos : 0 < Nat.card G := Nat.card_pos
  have hcard_quot : Nat.card (G ⧸ Z) = Nat.card Q := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
    rw [hcard, hcardZ] at hmul; omega
  have hmul_ker := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [hcard_quot, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv]
    at hmul_ker
  have hker_bot : f.ker = ⊥ :=
    (Subgroup.eq_of_le_of_card_ge bot_le (by rw [Subgroup.card_bot]; nlinarith)).symm
  exact MulEquiv.ofBijective f ⟨(MonoidHom.ker_eq_bot_iff f).mp hker_bot, hf_surj⟩
private noncomputable def centralizerLatticeIsoOfQuotientSpan {G Q₁ Q₂ : Type*}
    [Group G] [Group Q₁] [Group Q₂] {Z₁ Z₂ : Subgroup G} [Z₁.Normal] [Z₂.Normal]
    (hZ₁ : Z₁ ≤ Subgroup.center G) (hcomm₁ : ∀ x y : G, ⁅x, y⁆ ∈ Z₁ → ⁅x, y⁆ = 1)
    (e₁ : (G ⧸ Z₁) ≃* Q₁) (hZ₂ : Z₂ ≤ Subgroup.center G)
    (hcomm₂ : ∀ x y : G, ⁅x, y⁆ ∈ Z₂ → ⁅x, y⁆ = 1) (e₂ : (G ⧸ Z₂) ≃* Q₂) :
    CentralizerLatticeIso Q₁ Q₂ :=
  ((centralizerLatticeIsoOfMulEquiv e₁.symm).trans
    (quotientCentralizerLatticeIsoOfLeCenter hZ₁ hcomm₁).symm).trans
    ((quotientCentralizerLatticeIsoOfLeCenter hZ₂ hcomm₂).trans
      (centralizerLatticeIsoOfMulEquiv e₂))
private def liftZModHom {Q : Type*} [Group Q] (m : ℕ) (c : Q) (hc : c ^ m = 1) :
    Multiplicative (ZMod m) →* Q :=
  (ZMod.lift m ⟨zmultiplesHom (Additive Q) (Additive.ofMul c), by
    simpa using congrArg Additive.ofMul hc⟩).toMultiplicativeLeft
private lemma liftZModHom_ofAdd_intCast {Q : Type*} [Group Q] (m : ℕ) (c : Q) (hc : c ^ m = 1)
    (z : ℤ) : liftZModHom m c hc (Multiplicative.ofAdd (z : ZMod m)) = c ^ z := by
  have h := ZMod.lift_coe m ⟨zmultiplesHom (Additive Q) (Additive.ofMul c), by
    simpa using congrArg Additive.ofMul hc⟩ z
  simpa only [liftZModHom, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply,
    toAdd_ofAdd, zmultiplesHom_apply, toMul_zsmul, toMul_ofMul] using congrArg Additive.toMul h
private lemma liftZModHom_ofAdd_natCast {Q : Type*} [Group Q] (m : ℕ) (c : Q) (hc : c ^ m = 1)
    (k : ℕ) : liftZModHom m c hc (Multiplicative.ofAdd (k : ZMod m)) = c ^ k := by
  simpa only [Int.cast_natCast, zpow_natCast] using liftZModHom_ofAdd_intCast m c hc k
private lemma liftZModHom_ofAdd_one {Q : Type*} [Group Q] (m : ℕ) (c : Q) (hc : c ^ m = 1) :
    liftZModHom m c hc (Multiplicative.ofAdd 1) = c := by
  simpa using liftZModHom_ofAdd_natCast m c hc 1
private lemma ofAdd_eq_pow_val {m : ℕ} [NeZero m] (x : Multiplicative (ZMod m)) :
    x = (Multiplicative.ofAdd (1 : ZMod m)) ^ ZMod.val (Multiplicative.toAdd x) :=
  Multiplicative.toAdd.injective (by rw [toAdd_pow, toAdd_ofAdd, nsmul_one, ZMod.natCast_zmod_val])
private lemma zmodMultiplicative_hom_ext {Q : Type*} [Group Q] {m : ℕ} [NeZero m]
    {φ ψ : Multiplicative (ZMod m) →* Q}
    (h1 : φ (Multiplicative.ofAdd 1) = ψ (Multiplicative.ofAdd 1)) : φ = ψ :=
  MonoidHom.ext fun x ↦ by rw [ofAdd_eq_pow_val x, map_pow, map_pow, h1]
private def semidirectZModLift {N Q : Type*} [Group N] [Group Q] {d : ℕ} [NeZero d]
    (α : Multiplicative (ZMod d) →* MulAut N) (f : N →* Q) (q : Q) (hq : q ^ d = 1)
    (hstep : f.comp (α (Multiplicative.ofAdd 1)).toMonoidHom =
      (MulAut.conj q).toMonoidHom.comp f) :
    (N ⋊[α] Multiplicative (ZMod d)) →* Q :=
  SemidirectProduct.lift f (liftZModHom d q hq) fun g ↦ by
    have hpow (r : ℕ) : f.comp (α ((Multiplicative.ofAdd 1) ^ r)).toMonoidHom =
        (MulAut.conj (q ^ r)).toMonoidHom.comp f := by
      induction r with
      | zero => exact MonoidHom.ext fun _ ↦ by simp
      | succ r ih =>
        refine MonoidHom.ext fun u ↦ ?_
        have hstep_u := DFunLike.congr_fun hstep (α ((Multiplicative.ofAdd 1) ^ r) u)
        have hih_u := DFunLike.congr_fun ih u
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hstep_u
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hih_u
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        rw [pow_succ', map_mul, MulAut.mul_apply, hstep_u, hih_u, pow_succ']; group
    have hg := ofAdd_eq_pow_val g
    have hqg : liftZModHom d q hq g = q ^ ZMod.val (Multiplicative.toAdd g) := by
      conv_lhs => rw [hg]; rw [map_pow, liftZModHom_ofAdd_one]
    rw [hqg]; conv_lhs => rw [hg]; exact hpow (ZMod.val (Multiplicative.toAdd g))
@[simp]
private lemma semidirectZModLift_inl {N Q : Type*} [Group N] [Group Q] {d : ℕ} [NeZero d]
    (α : Multiplicative (ZMod d) →* MulAut N) (f : N →* Q) (q : Q) (hq : q ^ d = 1)
    (hstep : f.comp (α (Multiplicative.ofAdd 1)).toMonoidHom =
      (MulAut.conj q).toMonoidHom.comp f) (u : N) :
    semidirectZModLift α f q hq hstep (SemidirectProduct.inl u) = f u := by
  simp [semidirectZModLift]
@[simp]
private lemma semidirectZModLift_inr_one {N Q : Type*} [Group N] [Group Q] {d : ℕ} [NeZero d]
    (α : Multiplicative (ZMod d) →* MulAut N) (f : N →* Q) (q : Q) (hq : q ^ d = 1)
    (hstep : f.comp (α (Multiplicative.ofAdd 1)).toMonoidHom =
      (MulAut.conj q).toMonoidHom.comp f) :
    semidirectZModLift α f q hq hstep (SemidirectProduct.inr (Multiplicative.ofAdd 1)) = q := by
  simp [semidirectZModLift, liftZModHom_ofAdd_one]
private def splitMetacyclicLift {m d : ℕ} [NeZero m] [NeZero d] {u : (ZMod m)ˣ} (hu : u ^ d = 1)
    {Q : Type*} [Group Q] (c q : Q) (hc : c ^ m = 1) (hq : q ^ d = 1)
    (hconj : q * c * q⁻¹ = liftZModHom m c hc (Multiplicative.ofAdd (u : ZMod m))) :
    SplitMetacyclicGroup m d u hu →* Q :=
  semidirectZModLift (SplitMetacyclicGroup.action m d u hu) (liftZModHom m c hc) q hq <|
    zmodMultiplicative_hom_ext <| by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        SplitMetacyclicGroup.action_ofAdd_one, mul_one, MulAut.conj_apply, liftZModHom_ofAdd_one]
      exact hconj.symm
@[simp]
private lemma splitMetacyclicLift_a {m d : ℕ} [NeZero m] [NeZero d] {u : (ZMod m)ˣ}
    (hu : u ^ d = 1) {Q : Type*} [Group Q] (c q : Q) (hc : c ^ m = 1) (hq : q ^ d = 1)
    (hconj : q * c * q⁻¹ = liftZModHom m c hc (Multiplicative.ofAdd (u : ZMod m))) :
    splitMetacyclicLift hu c q hc hq hconj (SplitMetacyclicGroup.a m d u hu) = c := by
  simp [splitMetacyclicLift, SplitMetacyclicGroup.a_def, liftZModHom_ofAdd_one]
@[simp]
private lemma splitMetacyclicLift_s {m d : ℕ} [NeZero m] [NeZero d] {u : (ZMod m)ˣ}
    (hu : u ^ d = 1) {Q : Type*} [Group Q] (c q : Q) (hc : c ^ m = 1) (hq : q ^ d = 1)
    (hconj : q * c * q⁻¹ = liftZModHom m c hc (Multiplicative.ofAdd (u : ZMod m))) :
    splitMetacyclicLift hu c q hc hq hconj (SplitMetacyclicGroup.s m d u hu) = q := by
  simp [splitMetacyclicLift, SplitMetacyclicGroup.s_def]
private lemma splitMetacyclic_a_pow {m d : ℕ} {u : (ZMod m)ˣ} (hu : u ^ d = 1) :
    (SplitMetacyclicGroup.a m d u hu) ^ m = 1 := by
  rw [SplitMetacyclicGroup.a_def, ← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self,
    ofAdd_zero, map_one]
private lemma splitMetacyclic_s_pow_four {m : ℕ} {u : (ZMod m)ˣ} (hu : u ^ 4 = 1) :
    (SplitMetacyclicGroup.s m 4 u hu) ^ 4 = 1 := by
  rw [SplitMetacyclicGroup.s_def, ← map_pow, ← ofAdd_nsmul, nsmul_one,
    show ((4 : ℕ) : ZMod 4) = 0 from rfl, ofAdd_zero, map_one]
private lemma splitMetacyclic_s_sq_sq {m : ℕ} {u : (ZMod m)ˣ} (hu : u ^ 4 = 1) :
    ((SplitMetacyclicGroup.s m 4 u hu) ^ 2) ^ 2 = 1 := by
  rw [← pow_mul, splitMetacyclic_s_pow_four]
private lemma splitMetacyclic_s_sq_right {m : ℕ} {u : (ZMod m)ˣ} (hu : u ^ 4 = 1) :
    ((SplitMetacyclicGroup.s m 4 u hu) ^ 2).right = Multiplicative.ofAdd (2 : ZMod 4) := by
  rw [SplitMetacyclicGroup.s_def, sq, ← SemidirectProduct.inr.map_mul,
    SemidirectProduct.right_inr, ← ofAdd_add]; rfl
private lemma splitMetacyclic_mul_s_sq_right {m : ℕ} {u : (ZMod m)ˣ} (hu : u ^ 4 = 1) (k : ℕ) :
    ((SplitMetacyclicGroup.a m 4 u hu) ^ k * (SplitMetacyclicGroup.s m 4 u hu) ^ 2).right =
      Multiplicative.ofAdd (2 : ZMod 4) := by
  rw [SplitMetacyclicGroup.a_def, ← map_pow, SemidirectProduct.mul_right,
    SemidirectProduct.right_inl, one_mul, splitMetacyclic_s_sq_right]
private lemma splitMetacyclic_finite {m : ℕ} (hm : m ≠ 0) {u : (ZMod m)ˣ} (hu : u ^ 4 = 1) :
    Finite (SplitMetacyclicGroup m 4 u hu) :=
  Nat.finite_of_card_ne_zero (by
    rw [SplitMetacyclicGroup.nat_card]; exact mul_ne_zero hm (by decide))
private lemma splitMetacyclic_s_sq_mem_center {m : ℕ} {u : (ZMod m)ˣ} (hu2 : u ^ 2 = 1)
    (hu4 : u ^ 4 = 1) :
    (SplitMetacyclicGroup.s m 4 u hu4) ^ 2 ∈ Subgroup.center (SplitMetacyclicGroup m 4 u hu4) := by
  rw [Subgroup.mem_center_iff]; rintro ⟨x, y⟩
  rw [SplitMetacyclicGroup.s_def, sq, ← SemidirectProduct.inr.map_mul, ← ofAdd_add,
    show (1 : ZMod 4) + 1 = ((2 : ℤ) : ZMod 4) by decide]
  refine SemidirectProduct.ext ?_ (mul_comm y _)
  rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
    SemidirectProduct.right_inr, map_one]; dsimp only; rw [mul_one, one_mul]
  obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [SplitMetacyclicGroup.action_ofAdd_intCast, zpow_two, ← sq, hu2, Units.val_one, one_mul]
private lemma splitMetacyclic_inl_mem_center {m d : ℕ} {u : (ZMod m)ˣ} (hu2 : u ^ 2 = 1)
    (hu : u ^ d = 1) {w : ZMod m} (hw : (u : ZMod m) * w = w) :
    SemidirectProduct.inl (Multiplicative.ofAdd w) ∈
      Subgroup.center (SplitMetacyclicGroup m d u hu) := by
  have hpow (z : ℤ) : ((u ^ z : (ZMod m)ˣ) : ZMod m) * w = w := by
    rcases Int.even_or_odd z with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [show r + r = (2 : ℤ) * r by ring, zpow_mul, zpow_two, ← sq, hu2, one_zpow,
        Units.val_one, one_mul]
    · rw [zpow_add, zpow_mul, zpow_two, ← sq, hu2, one_zpow, one_mul, zpow_one, hw]
  rw [Subgroup.mem_center_iff]; rintro ⟨x, y⟩
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) (by simp)
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    map_one, MulAut.one_apply, toAdd_mul, SplitMetacyclicGroup.action_apply_toAdd, toAdd_ofAdd,
    hpow]
  exact add_comm _ _
private lemma splitMetacyclic_ne_one_and_notMem_commutator {m : ℕ} {u : (ZMod m)ˣ}
    (hu4 : u ^ 4 = 1) {z : SplitMetacyclicGroup m 4 u hu4}
    (hz_right : z.right = Multiplicative.ofAdd (2 : ZMod 4)) :
    z ≠ 1 ∧ z ∉ commutator (SplitMetacyclicGroup m 4 u hu4) := by
  have h2ne : Multiplicative.ofAdd (2 : ZMod 4) ≠ 1 := by decide
  refine ⟨fun h1 ↦ h2ne (hz_right.symm.trans (congrArg SemidirectProduct.right h1)), fun hmem ↦ ?_⟩
  rw [SplitMetacyclicGroup.commutator_eq_zpowers] at hmem
  obtain ⟨i, hi⟩ := (SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff _ z).mp hmem
  exact h2ne (hz_right.symm.trans (congrArg SemidirectProduct.right hi))
private lemma conj_inv_eq_inv_of_conj_eq_inv {G : Type*} [Group G] {x y : G}
    (h : y * x * y⁻¹ = x⁻¹) : y⁻¹ * x * y = x⁻¹ := by
  have h' : y * x⁻¹ * y⁻¹ = x := by
    simpa only [MulAut.conj_apply, h, inv_inv] using (map_inv (MulAut.conj y) x)
  calc y⁻¹ * x * y = y⁻¹ * (y * x⁻¹ * y⁻¹) * y := by conv_lhs => rw [← h']
    _ = x⁻¹ := by group
private lemma quaternion_a_one_pow (m k : ℕ) :
    (QuaternionGroup.a 1 : QuaternionGroup m) ^ k = QuaternionGroup.a (k : ZMod (2 * m)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, QuaternionGroup.a_mul_a, Nat.cast_add, Nat.cast_one]
private lemma quaternion_xa_zero_pow_four (m : ℕ) :
    (QuaternionGroup.xa 0 : QuaternionGroup m) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, QuaternionGroup.xa_sq, sq,
    QuaternionGroup.a_mul_a, ← Nat.cast_add, ← two_mul, ZMod.natCast_self, QuaternionGroup.a_zero]
private lemma quaternion_conj_xa_zero_a_one (m : ℕ) :
    (QuaternionGroup.xa 0 : QuaternionGroup m) * QuaternionGroup.a 1 *
      (QuaternionGroup.xa 0)⁻¹ = (QuaternionGroup.a 1)⁻¹ := by
  have hcinv : (QuaternionGroup.a 1 : QuaternionGroup m)⁻¹ = QuaternionGroup.a (-1) :=
    inv_eq_of_mul_eq_one_right (by rw [QuaternionGroup.a_mul_a, add_neg_cancel]; rfl)
  have hqc : (QuaternionGroup.xa 0 : QuaternionGroup m) * QuaternionGroup.a 1 =
      (QuaternionGroup.a 1)⁻¹ * QuaternionGroup.xa 0 := by
    rw [hcinv]; simp [QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa]
  rw [hqc, mul_inv_cancel_right]
private lemma quaternion_gen_surjective {G : Type*} [Group G] {m : ℕ} [NeZero m]
    (φ : G →* QuaternionGroup m) (x y : G)
    (hx : φ x = QuaternionGroup.a 1) (hy : φ y = QuaternionGroup.xa 0) :
    Function.Surjective φ := by
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  rintro (i | i)
  · exact ⟨x ^ i.val, by rw [map_pow, hx, quaternion_a_one_pow, ZMod.natCast_zmod_val]⟩
  · exact ⟨y * x ^ i.val, by
      rw [map_mul, hy, map_pow, hx, quaternion_a_one_pow, ZMod.natCast_zmod_val,
        QuaternionGroup.xa_mul_a, zero_add]⟩
private lemma semidihedral_inl_one_pow (k : ℕ) :
    (SemidirectProduct.inl (Multiplicative.ofAdd 1) : SemidihedralGroup k) ^ (2 ^ (k + 3)) = 1 := by
  rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one]
private lemma semidihedral_inr_one_sq (k : ℕ) :
    (SemidirectProduct.inr (Multiplicative.ofAdd 1) : SemidihedralGroup k) ^ 2 = 1 := by
  rw [← map_pow, ← ofAdd_nsmul, nsmul_one, show ((2 : ℕ) : ZMod 2) = 0 from rfl, ofAdd_zero,
    map_one]
private lemma semidihedral_gen_surjective {G : Type*} [Group G] {k : ℕ}
    (φ : G →* SemidihedralGroup k)
    (hc : SemidirectProduct.inl (Multiplicative.ofAdd 1) ∈ φ.range)
    (hs : SemidirectProduct.inr (Multiplicative.ofAdd 1) ∈ φ.range) :
    Function.Surjective φ := by
  have : NeZero (2 ^ (k + 3)) := ⟨pow_ne_zero _ two_ne_zero⟩
  rintro ⟨a, b⟩
  have hEq : (⟨a, b⟩ : SemidihedralGroup k) =
      (SemidirectProduct.inl (Multiplicative.ofAdd 1)) ^ ZMod.val (Multiplicative.toAdd a) *
        (SemidirectProduct.inr (Multiplicative.ofAdd 1)) ^ ZMod.val (Multiplicative.toAdd b) := by
    rw [← SemidirectProduct.inl.map_pow, ← SemidirectProduct.inr.map_pow, ← ofAdd_eq_pow_val a,
      ← ofAdd_eq_pow_val b]
    exact SemidirectProduct.ext (by simp) (by simp)
  rw [hEq]; exact mul_mem (pow_mem hc _) (pow_mem hs _)
private lemma two_pow_k_add_two_add_self (k : ℕ) :
    ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)) + ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)) = 0 := by
  rw [← two_mul, ← pow_succ']; exact_mod_cast ZMod.natCast_self (2 ^ (k + 3))
private lemma two_pow_k_add_two_neg (k : ℕ) :
    -((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)) = (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) :=
  neg_eq_iff_add_eq_zero.mpr (two_pow_k_add_two_add_self k)
end CentralInvolutionHelpers

/-! ### 1. Dihedral–Quaternion Common Cover -/

/-- Common central cover $G_n = \langle x, y \mid x^{2^{n-1}} = y^4 = 1,\, x^y = x^{-1} \rangle$
of the dihedral and generalized quaternion groups of order $2^n$ ($n > 2$). -/
abbrev DihedralQuaternionCover (n : ℕ) : Type :=
  SplitMetacyclicGroup (2 ^ (n - 1)) 4 (-1)
    (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_one_sq, one_pow])
namespace DihedralQuaternionCover
/-- Base generator $x = (1, 0)$ of `DihedralQuaternionCover n`. -/
@[expose] def x (n : ℕ) : DihedralQuaternionCover n :=
  SplitMetacyclicGroup.a (2 ^ (n - 1)) 4 (-1)
    (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_one_sq, one_pow])
/-- Definitional expansion of `DihedralQuaternionCover.x`. -/
theorem x_def (n : ℕ) :
    x n = SplitMetacyclicGroup.a (2 ^ (n - 1)) 4 (-1)
      (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_one_sq, one_pow]) := rfl
/-- Acting generator $y = (0, 1)$ of `DihedralQuaternionCover n`. -/
@[expose] def y (n : ℕ) : DihedralQuaternionCover n :=
  SplitMetacyclicGroup.s (2 ^ (n - 1)) 4 (-1)
    (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_one_sq, one_pow])
/-- Definitional expansion of `DihedralQuaternionCover.y`. -/
theorem y_def (n : ℕ) :
    y n = SplitMetacyclicGroup.s (2 ^ (n - 1)) 4 (-1)
      (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_one_sq, one_pow]) := rfl
/-- Defining relation $x^{2^{n-1}} = 1$ in `DihedralQuaternionCover n`. -/
theorem x_pow (n : ℕ) : (x n) ^ (2 ^ (n - 1)) = 1 := splitMetacyclic_a_pow _
/-- Defining relation $y^4 = 1$ in `DihedralQuaternionCover n`. -/
theorem y_pow_four (n : ℕ) : (y n) ^ 4 = 1 := splitMetacyclic_s_pow_four _
/-- Defining conjugation relation $y x y^{-1} = x^{-1}$ in `DihedralQuaternionCover n`. -/
theorem conj_y_x (n : ℕ) : y n * x n * (y n)⁻¹ = (x n)⁻¹ := by
  rw [x_def, y_def, SplitMetacyclicGroup.a_def, SplitMetacyclicGroup.conj_s_inl, Units.val_neg,
    Units.val_one, neg_one_mul, ofAdd_neg, map_inv]
/-- Inverse-conjugation relation $y^{-1} x y = x^{-1}$ in `DihedralQuaternionCover n`. -/
theorem conj_y_inv_x (n : ℕ) : (y n)⁻¹ * x n * y n = (x n)⁻¹ :=
  conj_inv_eq_inv_of_conj_eq_inv (conj_y_x n)
/-- Cardinality of `DihedralQuaternionCover n`: $|G_n| = 2^{n+1}$ for every $n > 2$. -/
theorem nat_card {n : ℕ} (hn : 2 < n) : Nat.card (DihedralQuaternionCover n) = 2 ^ (n + 1) := by
  rw [SplitMetacyclicGroup.nat_card, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
/-- `DihedralQuaternionCover n` is finite for every $n \in \mathbb{N}$. -/
instance instFinite (n : ℕ) : Finite (DihedralQuaternionCover n) :=
  splitMetacyclic_finite (pow_ne_zero _ two_ne_zero) _
end DihedralQuaternionCover
/-- Central subgroup $Z_D = \langle y^2 \rangle$ of `DihedralQuaternionCover n`. -/
@[expose] def dihedralCoverKernel (n : ℕ) : Subgroup (DihedralQuaternionCover n) :=
  Subgroup.zpowers (DihedralQuaternionCover.y n ^ 2)
/-- Definitional expansion of `dihedralCoverKernel`. -/
theorem dihedralCoverKernel_def (n : ℕ) :
    dihedralCoverKernel n = Subgroup.zpowers (DihedralQuaternionCover.y n ^ 2) := rfl
/-- Central subgroup $Z_Q = \langle x^{2^{n-2}} y^2 \rangle$ of `DihedralQuaternionCover n`. -/
@[expose] def quaternionCoverKernel (n : ℕ) : Subgroup (DihedralQuaternionCover n) :=
  Subgroup.zpowers (DihedralQuaternionCover.x n ^ (2 ^ (n - 2)) * DihedralQuaternionCover.y n ^ 2)
/-- Definitional expansion of `quaternionCoverKernel`. -/
theorem quaternionCoverKernel_def (n : ℕ) :
    quaternionCoverKernel n =
      Subgroup.zpowers
        (DihedralQuaternionCover.x n ^ (2 ^ (n - 2)) * DihedralQuaternionCover.y n ^ 2) := rfl
namespace DihedralQuaternionCover
private lemma x_half_mem_center (n : ℕ) :
    x n ^ (2 ^ (n - 2)) ∈ Subgroup.center (DihedralQuaternionCover n) := by
  rcases le_or_gt 2 n with hn | hn
  · rw [x_def, SplitMetacyclicGroup.a_def, ← map_pow, ← ofAdd_nsmul, nsmul_one]
    refine splitMetacyclic_inl_mem_center neg_one_sq _ ?_
    rw [Units.val_neg, Units.val_one, neg_one_mul, neg_eq_iff_add_eq_zero, ← Nat.cast_add,
      ← two_mul, show 2 * 2 ^ (n - 2) = 2 ^ (n - 1) by rw [← pow_succ']; congr 1; omega,
      ZMod.natCast_self]
  · have hn0 : n - 1 = 0 ∧ n - 2 = 0 := by omega
    have hx1 : x n ^ (2 ^ (n - 2)) = 1 := by simpa only [hn0.1, hn0.2] using x_pow n
    exact hx1 ▸ one_mem _
private lemma zQ_gen_sq {n : ℕ} (hn : 2 < n) :
    (x n ^ (2 ^ (n - 2)) * y n ^ 2) ^ 2 = 1 := by
  have hx2 : (x n ^ (2 ^ (n - 2))) ^ 2 = 1 := by
    rw [← pow_mul, show 2 ^ (n - 2) * 2 = 2 ^ (n - 1) by rw [← pow_succ]; congr 1; omega, x_pow]
  have hc : Commute (y n ^ 2) (x n ^ (2 ^ (n - 2))) :=
    Subgroup.mem_center_iff.mp (x_half_mem_center n) (y n ^ 2)
  rw [hc.symm.mul_pow 2, hx2, y_def, splitMetacyclic_s_sq_sq, one_mul]

/-- `dihedralCoverKernel n` is contained in the center of `DihedralQuaternionCover n`. -/
theorem dihedralCoverKernel_le_center (n : ℕ) :
    dihedralCoverKernel n ≤ Subgroup.center (DihedralQuaternionCover n) :=
  Subgroup.zpowers_le.mpr (splitMetacyclic_s_sq_mem_center neg_one_sq _)
/-- `dihedralCoverKernel n` is normal in `DihedralQuaternionCover n`. -/
instance instNormalDihedralCoverKernel (n : ℕ) : (dihedralCoverKernel n).Normal :=
  Subgroup.normal_of_le_center (dihedralCoverKernel_le_center n)
/-- `dihedralCoverKernel n` has cardinality $2$. -/
theorem natCard_dihedralCoverKernel (n : ℕ) : Nat.card (dihedralCoverKernel n) = 2 :=
  natCard_zpowers_eq_two (splitMetacyclic_s_sq_sq _)
    (splitMetacyclic_ne_one_and_notMem_commutator _ (splitMetacyclic_s_sq_right _)).1
/-- `dihedralCoverKernel n` is nontrivial. -/
theorem dihedralCoverKernel_ne_bot (n : ℕ) : dihedralCoverKernel n ≠ ⊥ :=
  zpowers_ne_bot_of_ne_one
    (splitMetacyclic_ne_one_and_notMem_commutator _ (splitMetacyclic_s_sq_right _)).1
/-- `quaternionCoverKernel n` is contained in the center of `DihedralQuaternionCover n`. -/
theorem quaternionCoverKernel_le_center (n : ℕ) :
    quaternionCoverKernel n ≤ Subgroup.center (DihedralQuaternionCover n) :=
  Subgroup.zpowers_le.mpr
    (mul_mem (x_half_mem_center n) (splitMetacyclic_s_sq_mem_center neg_one_sq _))
/-- `quaternionCoverKernel n` is normal in `DihedralQuaternionCover n`. -/
instance instNormalQuaternionCoverKernel (n : ℕ) : (quaternionCoverKernel n).Normal :=
  Subgroup.normal_of_le_center (quaternionCoverKernel_le_center n)
/-- For $n > 2$, `quaternionCoverKernel n` has cardinality $2$. -/
theorem natCard_quaternionCoverKernel {n : ℕ} (hn : 2 < n) :
    Nat.card (quaternionCoverKernel n) = 2 :=
  natCard_zpowers_eq_two (zQ_gen_sq hn)
    (splitMetacyclic_ne_one_and_notMem_commutator _ (splitMetacyclic_mul_s_sq_right _ _)).1
/-- `quaternionCoverKernel n` is nontrivial. -/
theorem quaternionCoverKernel_ne_bot (n : ℕ) : quaternionCoverKernel n ≠ ⊥ :=
  zpowers_ne_bot_of_ne_one
    (splitMetacyclic_ne_one_and_notMem_commutator _ (splitMetacyclic_mul_s_sq_right _ _)).1
/-- `dihedralCoverKernel n` contains no nontrivial commutators `⁅g, h⁆`. -/
theorem commutatorElement_eq_one_of_mem_dihedralCoverKernel (n : ℕ)
    (g h : DihedralQuaternionCover n) (hmem : ⁅g, h⁆ ∈ dihedralCoverKernel n) : ⁅g, h⁆ = 1 :=
  commutatorElement_eq_one_of_mem_zpowers (splitMetacyclic_s_sq_sq _)
    (splitMetacyclic_ne_one_and_notMem_commutator _ (splitMetacyclic_s_sq_right _)).2 g h hmem
/-- Inverse-commutator form for `dihedralCoverKernel n`. -/
theorem inv_commutator_eq_one_of_mem_dihedralCoverKernel (n : ℕ)
    (g h : DihedralQuaternionCover n)
    (hmem : g⁻¹ * h⁻¹ * g * h ∈ dihedralCoverKernel n) : g⁻¹ * h⁻¹ * g * h = 1 :=
  (forall_commutatorElement_mem_eq_one_iff_inv_commutator (dihedralCoverKernel n)).mp
    (commutatorElement_eq_one_of_mem_dihedralCoverKernel n) g h hmem
/-- For $n > 2$, `quaternionCoverKernel n` contains no nontrivial commutators `⁅g, h⁆`. -/
theorem commutatorElement_eq_one_of_mem_quaternionCoverKernel {n : ℕ} (hn : 2 < n)
    (g h : DihedralQuaternionCover n) (hmem : ⁅g, h⁆ ∈ quaternionCoverKernel n) : ⁅g, h⁆ = 1 :=
  commutatorElement_eq_one_of_mem_zpowers (zQ_gen_sq hn)
    (splitMetacyclic_ne_one_and_notMem_commutator _ (splitMetacyclic_mul_s_sq_right _ _)).2 g h hmem
/-- Inverse-commutator form for `quaternionCoverKernel n` ($n > 2$). -/
theorem inv_commutator_eq_one_of_mem_quaternionCoverKernel {n : ℕ} (hn : 2 < n)
    (g h : DihedralQuaternionCover n)
    (hmem : g⁻¹ * h⁻¹ * g * h ∈ quaternionCoverKernel n) : g⁻¹ * h⁻¹ * g * h = 1 :=
  (forall_commutatorElement_mem_eq_one_iff_inv_commutator (quaternionCoverKernel n)).mp
    (commutatorElement_eq_one_of_mem_quaternionCoverKernel hn) g h hmem
/-- `QuotientGroup.mk' (dihedralCoverKernel n)` is centralizer-respecting. -/
theorem isCentralizerRespecting_mk'_dihedralCoverKernel (n : ℕ) :
    IsCentralizerRespecting (QuotientGroup.mk' (dihedralCoverKernel n)) :=
  (isCentralizerRespecting_quotientMk'_of_le_center (dihedralCoverKernel_le_center n)).mpr
    (commutatorElement_eq_one_of_mem_dihedralCoverKernel n)
/-- `QuotientGroup.mk' (dihedralCoverKernel n)` is not injective. -/
theorem not_injective_mk'_dihedralCoverKernel (n : ℕ) :
    ¬ Function.Injective (QuotientGroup.mk' (dihedralCoverKernel n)) :=
  not_injective_mk'_of_ne_bot (dihedralCoverKernel_ne_bot n)
/-- For $n > 2$, `QuotientGroup.mk' (quaternionCoverKernel n)` is centralizer-respecting. -/
theorem isCentralizerRespecting_mk'_quaternionCoverKernel {n : ℕ} (hn : 2 < n) :
    IsCentralizerRespecting (QuotientGroup.mk' (quaternionCoverKernel n)) :=
  (isCentralizerRespecting_quotientMk'_of_le_center (quaternionCoverKernel_le_center n)).mpr
    (commutatorElement_eq_one_of_mem_quaternionCoverKernel hn)
/-- `QuotientGroup.mk' (quaternionCoverKernel n)` is not injective. -/
theorem not_injective_mk'_quaternionCoverKernel (n : ℕ) :
    ¬ Function.Injective (QuotientGroup.mk' (quaternionCoverKernel n)) :=
  not_injective_mk'_of_ne_bot (quaternionCoverKernel_ne_bot n)
private def toDihedralHom (n : ℕ) :
    DihedralQuaternionCover n →* DihedralGroup (2 ^ (n - 1)) :=
  have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  splitMetacyclicLift _ (DihedralGroup.r 1) (DihedralGroup.sr 0)
    (by rw [← zpow_natCast, DihedralGroup.r_zpow, one_mul, Int.cast_natCast, ZMod.natCast_self,
      DihedralGroup.r_zero])
    (pow_four_of_sq_eq_one (by rw [sq, DihedralGroup.sr_mul_self]))
    (by rw [Units.val_neg, Units.val_one, ofAdd_neg, map_inv, liftZModHom_ofAdd_one,
      DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, zero_add, DihedralGroup.sr_mul_sr, zero_sub,
      DihedralGroup.inv_r])
private lemma toDihedralHom_surjective (n : ℕ) : Function.Surjective (toDihedralHom n) := by
  have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  have hx : toDihedralHom n (x n) = DihedralGroup.r 1 := by simp [toDihedralHom, x_def]
  have hy : toDihedralHom n (y n) = DihedralGroup.sr 0 := by simp [toDihedralHom, y_def]
  rintro (i | i)
  · exact ⟨(x n) ^ i.val, by
      rw [map_pow, hx, ← zpow_natCast, DihedralGroup.r_zpow, one_mul, Int.cast_natCast,
        ZMod.natCast_zmod_val]⟩
  · exact ⟨y n * (x n) ^ i.val, by
      rw [map_mul, hy, map_pow, hx, ← zpow_natCast, DihedralGroup.r_zpow, one_mul, Int.cast_natCast,
        ZMod.natCast_zmod_val, DihedralGroup.sr_mul_r, zero_add]⟩
/-- Explicit isomorphism `(DihedralQuaternionCover n ⧸ dihedralCoverKernel n) ≃*
DihedralGroup (2 ^ (n - 1))` for $n > 2$. -/
noncomputable def dihedralCoverQuotientMulEquiv {n : ℕ} (hn : 2 < n) :
    (DihedralQuaternionCover n ⧸ dihedralCoverKernel n) ≃* DihedralGroup (2 ^ (n - 1)) :=
  mulEquivOfSurjectiveLift (dihedralCoverKernel n) (natCard_dihedralCoverKernel n)
    (toDihedralHom n) (toDihedralHom_surjective n)
    (Subgroup.zpowers_le.mpr (by
      have hy : toDihedralHom n (y n) = DihedralGroup.sr 0 := by simp [toDihedralHom, y_def]
      rw [MonoidHom.mem_ker, map_pow, hy, sq, DihedralGroup.sr_mul_self]))
    (by rw [nat_card hn, DihedralGroup.nat_card, ← pow_succ', ← pow_succ']; congr 1; omega)
private def toQuaternionHom {n : ℕ} (hn : 2 < n) :
    DihedralQuaternionCover n →* QuaternionGroup (2 ^ (n - 2)) :=
  have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  have h2m : 2 * 2 ^ (n - 2) = 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  splitMetacyclicLift _ (QuaternionGroup.a 1) (QuaternionGroup.xa 0)
    (by rw [← h2m, quaternion_a_one_pow, ZMod.natCast_self, QuaternionGroup.a_zero])
    (quaternion_xa_zero_pow_four _)
    (by rw [Units.val_neg, Units.val_one, ofAdd_neg, map_inv, liftZModHom_ofAdd_one,
      quaternion_conj_xa_zero_a_one])
/-- Explicit isomorphism `(DihedralQuaternionCover n ⧸ quaternionCoverKernel n) ≃*
QuaternionGroup (2 ^ (n - 2))` for $n > 2$. -/
noncomputable def quaternionCoverQuotientMulEquiv {n : ℕ} (hn : 2 < n) :
    (DihedralQuaternionCover n ⧸ quaternionCoverKernel n) ≃* QuaternionGroup (2 ^ (n - 2)) :=
  have : NeZero (2 ^ (n - 2)) := ⟨pow_ne_zero _ two_ne_zero⟩
  mulEquivOfSurjectiveLift (quaternionCoverKernel n) (natCard_quaternionCoverKernel hn)
    (toQuaternionHom hn)
    (quaternion_gen_surjective (toQuaternionHom hn) (x n) (y n)
      (by simp [toQuaternionHom, x_def]) (by simp [toQuaternionHom, y_def]))
    (Subgroup.zpowers_le.mpr (by
      have hx : toQuaternionHom hn (x n) = QuaternionGroup.a 1 := by simp [toQuaternionHom, x_def]
      have hy : toQuaternionHom hn (y n) = QuaternionGroup.xa 0 := by simp [toQuaternionHom, y_def]
      rw [MonoidHom.mem_ker, map_mul, map_pow, map_pow, hx, hy, quaternion_a_one_pow,
        QuaternionGroup.xa_sq, QuaternionGroup.a_mul_a, ← Nat.cast_add, ← two_mul,
        ZMod.natCast_self, QuaternionGroup.a_zero]))
    (by rw [nat_card hn, QuaternionGroup.nat_card_two_pow, ← pow_succ']; congr 1; omega)
end DihedralQuaternionCover
/-- Centralizer lattice isomorphism between `DihedralGroup (2 ^ (n - 1))` and
`QuaternionGroup (2 ^ (n - 2))` for $n > 2$. -/
noncomputable def dihedralQuaternionCentralizerLatticeIso {n : ℕ} (hn : 2 < n) :
    CentralizerLatticeIso (DihedralGroup (2 ^ (n - 1))) (QuaternionGroup (2 ^ (n - 2))) :=
  centralizerLatticeIsoOfQuotientSpan
    (DihedralQuaternionCover.dihedralCoverKernel_le_center n)
    (DihedralQuaternionCover.commutatorElement_eq_one_of_mem_dihedralCoverKernel n)
    (DihedralQuaternionCover.dihedralCoverQuotientMulEquiv hn)
    (DihedralQuaternionCover.quaternionCoverKernel_le_center n)
    (DihedralQuaternionCover.commutatorElement_eq_one_of_mem_quaternionCoverKernel hn)
    (DihedralQuaternionCover.quaternionCoverQuotientMulEquiv hn)

/-! ### 2. Statement Analysis and Split Semidihedral Cover -/

section SplitSemidihedralAnalysis
/-- At the boundary $n = 3$ ($2^{3-2} - 1 = 1$), the split presentation defines the abelian group
$(\mathbb{Z}/4\mathbb{Z}) \times (\mathbb{Z}/4\mathbb{Z})$ of order $16$. -/
abbrev BoundaryThreeCover : Type := SplitMetacyclicGroup 4 4 1 (one_pow 4)
/-- `BoundaryThreeCover` is commutative (`x^y = x`). -/
instance instIsMulCommutativeBoundaryThreeCover : IsMulCommutative BoundaryThreeCover :=
  (SplitMetacyclicGroup.isMulCommutative_iff 4 4 1 (one_pow 4)).mpr rfl
/-- `BoundaryThreeCover` has order $16$, and no quotient of `BoundaryThreeCover` is isomorphic to
`QuaternionGroup 2` ($Q_8$), showing that $n > 2$ must be strengthened to $n > 3$. -/
theorem not_nonempty_quotient_boundaryThreeCover_mulEquiv_quaternion
    (Z : Subgroup BoundaryThreeCover) [Z.Normal] :
    Nat.card BoundaryThreeCover = 16 ∧
      ¬ Nonempty ((BoundaryThreeCover ⧸ Z) ≃* QuaternionGroup 2) := by
  refine ⟨by rw [SplitMetacyclicGroup.nat_card], fun ⟨e⟩ ↦ ?_⟩
  have hcomm : IsMulCommutative (QuaternionGroup 2) :=
    ⟨⟨fun a b ↦ e.symm.injective (by
      rw [map_mul, map_mul]
      obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (e.symm a)
      obtain ⟨v, hv⟩ := QuotientGroup.mk_surjective (e.symm b)
      rw [← hu, ← hv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mul_comm'])⟩⟩
  exact absurd (QuaternionGroup.commutative_iff.mp hcomm) (by decide)
/-- Universal $2$-generated finite split group for the literal $x^{2^{2n-1}} = 1$ exponent at
$n = 4$ ($x^{128} = y^4 = 1$, $x^y = x^3$, where $x^{16} = 1$), of order $64$. -/
abbrev ExponentSlipFourGroup : Type :=
  SplitMetacyclicGroup 16 4 ⟨3, 11, by decide, by decide⟩ (by decide)
namespace ExponentSlipFourGroup
/-- Base generator $x = (1, 0)$ of `ExponentSlipFourGroup`. -/
@[expose] def x : ExponentSlipFourGroup :=
  SplitMetacyclicGroup.a 16 4 ⟨3, 11, by decide, by decide⟩ (by decide)
/-- Acting generator $y = (0, 1)$ of `ExponentSlipFourGroup`. -/
@[expose] def y : ExponentSlipFourGroup :=
  SplitMetacyclicGroup.s 16 4 ⟨3, 11, by decide, by decide⟩ (by decide)
/-- `ExponentSlipFourGroup` has cardinality $64$ and satisfies the literal $n = 4$ relations
$x^{128} = 1$, $y^4 = 1$, $y x y^{-1} = x^3$ (and $(y^{-1})^{-1} x y^{-1} = x^3$), yet $y^2$ does
not commute with $x$ (`y^2 ∉ Subgroup.center ExponentSlipFourGroup`). -/
theorem relations_and_y_sq_not_mem_center :
    Nat.card ExponentSlipFourGroup = 64 ∧ x ^ (2 ^ (2 * 4 - 1)) = 1 ∧ y ^ 4 = 1 ∧
      y * x * y⁻¹ = x ^ 3 ∧ (y⁻¹)⁻¹ * x * y⁻¹ = x ^ 3 ∧ y ^ 2 * x ≠ x * y ^ 2 ∧
      y ^ 2 ∉ Subgroup.center ExponentSlipFourGroup := by
  have hx128 : x ^ (2 ^ (2 * 4 - 1)) = 1 := by
    rw [show 2 ^ (2 * 4 - 1) = 16 * 8 by decide, pow_mul, x, splitMetacyclic_a_pow, one_pow]
  have hconj : y * x * y⁻¹ = x ^ 3 := by
    rw [x, y, SplitMetacyclicGroup.a_def, SplitMetacyclicGroup.conj_s_inl, ← map_pow,
      ← ofAdd_nsmul, nsmul_one]; rfl
  have hne : y ^ 2 * x ≠ x * y ^ 2 := by
    intro hEq
    have hy2 : y ^ 2 = SemidirectProduct.inr (Multiplicative.ofAdd ((2 : ℤ) : ZMod 4)) := by
      rw [y, SplitMetacyclicGroup.s_def, sq, ← SemidirectProduct.inr.map_mul, ← ofAdd_add]; rfl
    rw [hy2, x, SplitMetacyclicGroup.a_def] at hEq
    have hl := congrArg (fun g : ExponentSlipFourGroup ↦ Multiplicative.toAdd g.left) hEq
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      SemidirectProduct.left_inr, SemidirectProduct.right_inr, map_one, one_mul, mul_one,
      SplitMetacyclicGroup.action_ofAdd_intCast, toAdd_ofAdd] at hl
    revert hl; decide
  exact ⟨by rw [SplitMetacyclicGroup.nat_card], hx128, splitMetacyclic_s_pow_four _, hconj,
    by simpa only [inv_inv] using hconj, hne, fun hmem ↦
      hne (Subgroup.mem_center_iff.mp hmem x).symm⟩
end ExponentSlipFourGroup
/-- Split metacyclic group $\langle x, y \mid x^{2^{n-1}} = y^4 = 1,\, x^y = x^{2^{n-2}-1} \rangle$
of order $2^{n+1}$ for $n > 3$. -/
abbrev PaperSemidihedralCover (n : ℕ) : Type :=
  SplitMetacyclicGroup (2 ^ ((n - 4) + 3)) 4 (SemidihedralGroup.scaleUnit (n - 4))
    (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, SemidihedralGroup.scaleUnit_sq, one_pow])
namespace PaperSemidihedralCover
/-- Base generator $x = (1, 0)$ of `PaperSemidihedralCover n`. -/
@[expose] def x (n : ℕ) : PaperSemidihedralCover n :=
  SplitMetacyclicGroup.a (2 ^ ((n - 4) + 3)) 4 (SemidihedralGroup.scaleUnit (n - 4))
    (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, SemidihedralGroup.scaleUnit_sq, one_pow])
/-- Definitional expansion of `PaperSemidihedralCover.x`. -/
theorem x_def (n : ℕ) :
    x n = SplitMetacyclicGroup.a (2 ^ ((n - 4) + 3)) 4 (SemidihedralGroup.scaleUnit (n - 4))
      (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, SemidihedralGroup.scaleUnit_sq,
        one_pow]) := rfl
/-- Acting generator $y = (0, 1)$ of `PaperSemidihedralCover n`. -/
@[expose] def y (n : ℕ) : PaperSemidihedralCover n :=
  SplitMetacyclicGroup.s (2 ^ ((n - 4) + 3)) 4 (SemidihedralGroup.scaleUnit (n - 4))
    (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, SemidihedralGroup.scaleUnit_sq, one_pow])
/-- Definitional expansion of `PaperSemidihedralCover.y`. -/
theorem y_def (n : ℕ) :
    y n = SplitMetacyclicGroup.s (2 ^ ((n - 4) + 3)) 4 (SemidihedralGroup.scaleUnit (n - 4))
      (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, SemidihedralGroup.scaleUnit_sq,
        one_pow]) := rfl
/-- Cardinality of `PaperSemidihedralCover n`: $|G_n| = 2^{n+1}$ for $n > 3$. -/
theorem nat_card {n : ℕ} (hn : 3 < n) : Nat.card (PaperSemidihedralCover n) = 2 ^ (n + 1) := by
  rw [SplitMetacyclicGroup.nat_card, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
/-- `PaperSemidihedralCover n` is finite for every $n \in \mathbb{N}$. -/
instance instFinite (n : ℕ) : Finite (PaperSemidihedralCover n) :=
  splitMetacyclic_finite (pow_ne_zero _ two_ne_zero) _
/-- For $n > 3$, `(x n) ^ (2 ^ (n - 1)) = 1`. -/
theorem x_pow {n : ℕ} (hn : 3 < n) : (x n) ^ (2 ^ (n - 1)) = 1 := by
  rw [show n - 1 = (n - 4) + 3 by omega]; exact splitMetacyclic_a_pow _
/-- Defining relation `y^4 = 1` in `PaperSemidihedralCover n`. -/
theorem y_pow_four (n : ℕ) : (y n) ^ 4 = 1 := splitMetacyclic_s_pow_four _
/-- For $n > 3$, `y n * x n * (y n)⁻¹ = (x n) ^ (2 ^ (n - 2) - 1)`. -/
theorem conj_y_x {n : ℕ} (hn : 3 < n) :
    y n * x n * (y n)⁻¹ = (x n) ^ (2 ^ (n - 2) - 1) := by
  have hexp : n - 2 = (n - 4) + 2 := by omega
  have h1 : 1 ≤ 2 ^ ((n - 4) + 2) := Nat.one_le_pow _ _ (by decide)
  rw [hexp, x_def, y_def, SplitMetacyclicGroup.a_def, SplitMetacyclicGroup.conj_s_inl, ← map_pow,
    ← ofAdd_nsmul, nsmul_one, SemidihedralGroup.val_scaleUnit, mul_one, Nat.cast_sub h1,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
end PaperSemidihedralCover
/-- Subgroup $Z_Q = \langle x^{2^{n-2}} y^2 \rangle$ of `PaperSemidihedralCover n` ($n > 3$). -/
@[expose] def paperKernelQ (n : ℕ) : Subgroup (PaperSemidihedralCover n) :=
  Subgroup.zpowers
    (PaperSemidihedralCover.x n ^ (2 ^ ((n - 4) + 2)) * PaperSemidihedralCover.y n ^ 2)
/-- Definitional expansion of `paperKernelQ`. -/
theorem paperKernelQ_def (n : ℕ) :
    paperKernelQ n =
      Subgroup.zpowers
        (PaperSemidihedralCover.x n ^ (2 ^ ((n - 4) + 2)) * PaperSemidihedralCover.y n ^ 2) := rfl
/-- For $n > 3$, `paperKernelQ n` equals $\langle x^{2^{n-2}} y^2 \rangle$. -/
theorem paperKernelQ_eq_zpowers {n : ℕ} (hn : 3 < n) :
    paperKernelQ n =
      Subgroup.zpowers
        (PaperSemidihedralCover.x n ^ (2 ^ (n - 2)) * PaperSemidihedralCover.y n ^ 2) := by
  rw [paperKernelQ_def, show (n - 4) + 2 = n - 2 by omega]
/-- Subgroup $Z_{SD} = \langle y^2 \rangle$ of `PaperSemidihedralCover n`. -/
@[expose] def paperKernelSD (n : ℕ) : Subgroup (PaperSemidihedralCover n) :=
  Subgroup.zpowers (PaperSemidihedralCover.y n ^ 2)
/-- Definitional expansion of `paperKernelSD`. -/
theorem paperKernelSD_def (n : ℕ) :
    paperKernelSD n = Subgroup.zpowers (PaperSemidihedralCover.y n ^ 2) := rfl
namespace PaperSemidihedralCover
private lemma x_half_mem_center (n : ℕ) :
    x n ^ (2 ^ ((n - 4) + 2)) ∈ Subgroup.center (PaperSemidihedralCover n) := by
  rw [x_def, SplitMetacyclicGroup.a_def, ← map_pow, ← ofAdd_nsmul, nsmul_one, Nat.cast_pow,
    Nat.cast_ofNat]
  refine splitMetacyclic_inl_mem_center (SemidihedralGroup.scaleUnit_sq _) _ ?_
  let k := n - 4
  have hprod : ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)) * ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)) = 0 := by
    rw [← pow_add]; exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow 2 (by omega))
  change (SemidihedralGroup.scaleUnit k : ZMod (2 ^ (k + 3))) *
      (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) = (2 : ZMod (2 ^ (k + 3))) ^ (k + 2)
  rw [SemidihedralGroup.val_scaleUnit, sub_mul, hprod, zero_sub, one_mul, two_pow_k_add_two_neg]
private lemma zQ_gen_sq (n : ℕ) :
    (x n ^ (2 ^ ((n - 4) + 2)) * y n ^ 2) ^ 2 = 1 := by
  have hx2 : (x n ^ (2 ^ ((n - 4) + 2))) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_succ]; exact splitMetacyclic_a_pow _
  have hc : Commute (y n ^ 2) (x n ^ (2 ^ ((n - 4) + 2))) :=
    Subgroup.mem_center_iff.mp (x_half_mem_center n) (y n ^ 2)
  rw [hc.symm.mul_pow 2, hx2, y_def, splitMetacyclic_s_sq_sq, one_mul]

/-- `paperKernelSD n` is contained in the center of `PaperSemidihedralCover n`. -/
theorem paperKernelSD_le_center (n : ℕ) :
    paperKernelSD n ≤ Subgroup.center (PaperSemidihedralCover n) :=
  Subgroup.zpowers_le.mpr (splitMetacyclic_s_sq_mem_center (SemidihedralGroup.scaleUnit_sq _) _)
/-- `paperKernelSD n` is normal in `PaperSemidihedralCover n`. -/
instance instNormalPaperKernelSD (n : ℕ) : (paperKernelSD n).Normal :=
  Subgroup.normal_of_le_center (paperKernelSD_le_center n)
/-- `paperKernelSD n` has cardinality $2$. -/
theorem natCard_paperKernelSD (n : ℕ) : Nat.card (paperKernelSD n) = 2 :=
  natCard_zpowers_eq_two (splitMetacyclic_s_sq_sq _)
    (splitMetacyclic_ne_one_and_notMem_commutator _ (splitMetacyclic_s_sq_right _)).1
/-- `paperKernelQ n` is contained in the center of `PaperSemidihedralCover n`. -/
theorem paperKernelQ_le_center (n : ℕ) :
    paperKernelQ n ≤ Subgroup.center (PaperSemidihedralCover n) :=
  Subgroup.zpowers_le.mpr
    (mul_mem (x_half_mem_center n)
      (splitMetacyclic_s_sq_mem_center (SemidihedralGroup.scaleUnit_sq _) _))
/-- `paperKernelQ n` is normal in `PaperSemidihedralCover n`. -/
instance instNormalPaperKernelQ (n : ℕ) : (paperKernelQ n).Normal :=
  Subgroup.normal_of_le_center (paperKernelQ_le_center n)
/-- `paperKernelQ n` has cardinality $2$. -/
theorem natCard_paperKernelQ (n : ℕ) : Nat.card (paperKernelQ n) = 2 :=
  natCard_zpowers_eq_two (zQ_gen_sq n)
    (splitMetacyclic_ne_one_and_notMem_commutator _ (splitMetacyclic_mul_s_sq_right _ _)).1
/-- `paperKernelSD n` contains no nontrivial commutators `⁅g, h⁆`. -/
theorem commutatorElement_eq_one_of_mem_paperKernelSD (n : ℕ)
    (g h : PaperSemidihedralCover n) (hmem : ⁅g, h⁆ ∈ paperKernelSD n) : ⁅g, h⁆ = 1 :=
  commutatorElement_eq_one_of_mem_zpowers (splitMetacyclic_s_sq_sq _)
    (splitMetacyclic_ne_one_and_notMem_commutator _ (splitMetacyclic_s_sq_right _)).2 g h hmem
/-- `paperKernelQ n` contains no nontrivial commutators `⁅g, h⁆`. -/
theorem commutatorElement_eq_one_of_mem_paperKernelQ (n : ℕ)
    (g h : PaperSemidihedralCover n) (hmem : ⁅g, h⁆ ∈ paperKernelQ n) : ⁅g, h⁆ = 1 :=
  commutatorElement_eq_one_of_mem_zpowers (zQ_gen_sq n)
    (splitMetacyclic_ne_one_and_notMem_commutator _ (splitMetacyclic_mul_s_sq_right _ _)).2 g h hmem
private lemma liftZModHom_inl_eq (k : ℕ)
    (hc : (SemidirectProduct.inl (Multiplicative.ofAdd 1) : SemidihedralGroup k) ^
      (2 ^ (k + 3)) = 1) :
    liftZModHom (2 ^ (k + 3))
      (SemidirectProduct.inl (Multiplicative.ofAdd 1) : SemidihedralGroup k) hc =
      SemidirectProduct.inl := by
  have : NeZero (2 ^ (k + 3)) := ⟨pow_ne_zero _ two_ne_zero⟩
  exact zmodMultiplicative_hom_ext (liftZModHom_ofAdd_one _ _ hc)
private def toSemidihedralSDHom (n : ℕ) :
    PaperSemidihedralCover n →* SemidihedralGroup (n - 4) :=
  let k := n - 4
  have : NeZero (2 ^ (k + 3)) := ⟨pow_ne_zero _ two_ne_zero⟩
  splitMetacyclicLift _ (SemidirectProduct.inl (Multiplicative.ofAdd 1))
    (SemidirectProduct.inr (Multiplicative.ofAdd 1)) (semidihedral_inl_one_pow k)
    (pow_four_of_sq_eq_one (semidihedral_inr_one_sq k)) (by
      rw [liftZModHom_inl_eq k]
      simpa only [SplitMetacyclicGroup.s_def, mul_one] using
        SplitMetacyclicGroup.conj_s_inl (2 ^ (k + 3)) 2 (SemidihedralGroup.scaleUnit k)
          (SemidihedralGroup.scaleUnit_sq k) 1)
/-- For $n > 3$, `(PaperSemidihedralCover n ⧸ paperKernelSD n) ≃* SemidihedralGroup (n - 4)`. -/
noncomputable def quotientPaperKernelSDMulEquiv {n : ℕ} (hn : 3 < n) :
    (PaperSemidihedralCover n ⧸ paperKernelSD n) ≃* SemidihedralGroup (n - 4) :=
  mulEquivOfSurjectiveLift (paperKernelSD n) (natCard_paperKernelSD n)
    (toSemidihedralSDHom n)
    (semidihedral_gen_surjective (toSemidihedralSDHom n)
      ⟨x n, by simp [toSemidihedralSDHom, x_def]⟩
      ⟨y n, by simp [toSemidihedralSDHom, y_def]⟩)
    (Subgroup.zpowers_le.mpr (by
      have hy : toSemidihedralSDHom n (y n) = SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
        simp [toSemidihedralSDHom, y_def]
      rw [MonoidHom.mem_ker, map_pow, hy, semidihedral_inr_one_sq]))
    (by rw [nat_card hn, SemidihedralGroup.nat_card, ← pow_succ']; congr 1; omega)
private def toSemidihedralQHom (n : ℕ) :
    PaperSemidihedralCover n →* SemidihedralGroup (n - 4) :=
  let k := n - 4
  have : NeZero (2 ^ (k + 3)) := ⟨pow_ne_zero _ two_ne_zero⟩
  let c : SemidihedralGroup k := SemidirectProduct.inl (Multiplicative.ofAdd 1)
  let s : SemidihedralGroup k := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  let q' : SemidihedralGroup k := ⟨Multiplicative.ofAdd (-1), Multiplicative.ofAdd 1⟩
  have hq'_eq : q' = c⁻¹ * s :=
    SemidirectProduct.ext (by simp [q', c, s, ← ofAdd_neg]) (by simp [q', c, s])
  have hq'2 : q' ^ 2 =
      SemidirectProduct.inl (Multiplicative.ofAdd ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2))) := by
    rw [SemidihedralGroup.coset_sq, mul_neg, mul_one, two_pow_k_add_two_neg]
  have hq' : q' ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hq'2, sq, ← map_mul, ← ofAdd_add,
      two_pow_k_add_two_add_self k, ofAdd_zero, map_one]
  have hs_conj : s * c * s⁻¹ =
      SemidirectProduct.inl
        (Multiplicative.ofAdd (SemidihedralGroup.scaleUnit k : ZMod (2 ^ (k + 3)))) := by
    simpa only [c, s, SplitMetacyclicGroup.s_def, mul_one] using
      SplitMetacyclicGroup.conj_s_inl (2 ^ (k + 3)) 2 (SemidihedralGroup.scaleUnit k)
        (SemidihedralGroup.scaleUnit_sq k) 1
  splitMetacyclicLift _ c q' (semidihedral_inl_one_pow k) hq' (by
    rw [liftZModHom_inl_eq k]
    calc q' * c * q'⁻¹ = c⁻¹ * (s * c * s⁻¹) * c := by rw [hq'_eq]; group
      _ = SemidirectProduct.inl
            (Multiplicative.ofAdd (SemidihedralGroup.scaleUnit k : ZMod (2 ^ (k + 3)))) := by
            rw [hs_conj]; dsimp only [c]
            rw [← map_inv, ← map_mul, ← map_mul, ← ofAdd_neg, ← ofAdd_add, ← ofAdd_add]
            congr 2; ring)
/-- **Universal counterexample for the split $Z_Q$-quotient**: for every $n > 3$, sending
$x \mapsto (1, 0)$ and $y \mapsto (-1, 1)$ identifies `PaperSemidihedralCover n ⧸ paperKernelQ n`
with `SemidihedralGroup (n - 4)`. -/
noncomputable def quotientPaperKernelQMulEquiv {n : ℕ} (hn : 3 < n) :
    (PaperSemidihedralCover n ⧸ paperKernelQ n) ≃* SemidihedralGroup (n - 4) :=
  mulEquivOfSurjectiveLift (paperKernelQ n) (natCard_paperKernelQ n)
    (toSemidihedralQHom n)
    (by
      have hx : toSemidihedralQHom n (x n) = SemidirectProduct.inl (Multiplicative.ofAdd 1) := by
        simp [toSemidihedralQHom, x_def]
      have hy : toSemidihedralQHom n (y n) =
          ⟨Multiplicative.ofAdd (-1), Multiplicative.ofAdd 1⟩ := by
        simp [toSemidihedralQHom, y_def]
      refine semidihedral_gen_surjective (toSemidihedralQHom n) ⟨x n, hx⟩ ⟨x n * y n, ?_⟩
      rw [map_mul, hx, hy]; exact SemidirectProduct.ext (by simp) (by simp))
    (Subgroup.zpowers_le.mpr (by
      have hx : toSemidihedralQHom n (x n) = SemidirectProduct.inl (Multiplicative.ofAdd 1) := by
        simp [toSemidihedralQHom, x_def]
      have hy : toSemidihedralQHom n (y n) =
          ⟨Multiplicative.ofAdd (-1), Multiplicative.ofAdd 1⟩ := by
        simp [toSemidihedralQHom, y_def]
      rw [MonoidHom.mem_ker, map_mul, map_pow, map_pow, hx, hy, ← map_pow, ← ofAdd_nsmul,
        nsmul_one, Nat.cast_pow, Nat.cast_ofNat, SemidihedralGroup.coset_sq, mul_neg, mul_one,
        ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]))
    (by rw [nat_card hn, SemidihedralGroup.nat_card, ← pow_succ']; congr 1; omega)
/-- **Disproof of the split $Z_Q$-quotient isomorphism across all $n > 3$**: for every $n > 3$,
`PaperSemidihedralCover n ⧸ paperKernelQ n` is **not** isomorphic to
`QuaternionGroup (2 ^ (n - 2))`. -/
theorem not_nonempty_quotientPaperKernelQ_mulEquiv_quaternion {n : ℕ} (hn : 3 < n) :
    ¬ Nonempty ((PaperSemidihedralCover n ⧸ paperKernelQ n) ≃* QuaternionGroup (2 ^ (n - 2))) := by
  rintro ⟨e⟩
  have hexp : (n - 4) + 2 = n - 2 := by omega
  have e' : QuaternionGroup (2 ^ ((n - 4) + 2)) ≃* SemidihedralGroup (n - 4) :=
    (hexp.symm ▸ e.symm).trans (quotientPaperKernelQMulEquiv hn)
  exact SemidihedralGroup.not_nonempty_mulEquiv_quaternion_semidihedral (n - 4) ⟨e'⟩

end PaperSemidihedralCover

end SplitSemidihedralAnalysis

/-! ### 3. Repaired Quaternion–Semidihedral Common Cover -/

/-- Abelian base $(\mathbb{Z}/2^{(n-4)+3}\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$ (written
multiplicatively) for `QuaternionSemidihedralCover n`. -/
abbrev QsdBase (n : ℕ) : Type :=
  Multiplicative (ZMod (2 ^ ((n - 4) + 3))) × Multiplicative (ZMod 2)
/-- Mod-$2$ reduction $\pi_2 : \mathbb{Z}/2^{(n-4)+3}\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}$. -/
@[expose] def qsdModTwoHom (n : ℕ) : ZMod (2 ^ ((n - 4) + 3)) →+* ZMod 2 :=
  ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero _)) (ZMod 2)
/-- Involutive automorphism $\varphi_n(i, t) = (-i,\, t + \pi_2(i))$ of `QsdBase n`. -/
@[expose] def qsdBaseAut (n : ℕ) : MulAut (QsdBase n) where
  toFun u := (u.1⁻¹, u.2 * Multiplicative.ofAdd (qsdModTwoHom n (Multiplicative.toAdd u.1)))
  invFun u := (u.1⁻¹, u.2 * Multiplicative.ofAdd (qsdModTwoHom n (Multiplicative.toAdd u.1)))
  left_inv u := by
    refine Prod.ext (inv_inv u.1) ?_; dsimp only
    rw [mul_assoc, ← ofAdd_add, toAdd_inv, map_neg, add_neg_cancel, ofAdd_zero, mul_one]
  right_inv u := by
    refine Prod.ext (inv_inv u.1) ?_; dsimp only
    rw [mul_assoc, ← ofAdd_add, toAdd_inv, map_neg, add_neg_cancel, ofAdd_zero, mul_one]
  map_mul' u v := by
    refine Prod.ext (mul_inv _ _) ?_; dsimp only; apply Multiplicative.toAdd.injective
    simp only [Prod.snd_mul, Prod.fst_mul, toAdd_mul, toAdd_ofAdd, map_add]; ring
@[simp]
private lemma qsdBaseAut_apply (n : ℕ) (u : QsdBase n) :
    qsdBaseAut n u =
      (u.1⁻¹, u.2 * Multiplicative.ofAdd (qsdModTwoHom n (Multiplicative.toAdd u.1))) := rfl
private lemma qsdBaseAut_apply_self (n : ℕ) (u : QsdBase n) :
    qsdBaseAut n (qsdBaseAut n u) = u := by
  rw [qsdBaseAut_apply, qsdBaseAut_apply]
  refine Prod.ext (inv_inv u.1) ?_; dsimp only
  rw [mul_assoc, ← ofAdd_add, toAdd_inv, map_neg, add_neg_cancel, ofAdd_zero, mul_one]
private lemma qsdBaseAut_sq (n : ℕ) : (qsdBaseAut n) ^ 2 = 1 := by
  rw [sq]; exact MulEquiv.ext (qsdBaseAut_apply_self n)
private lemma qsdBaseAut_pow_four (n : ℕ) : (qsdBaseAut n) ^ 4 = 1 :=
  pow_four_of_sq_eq_one (qsdBaseAut_sq n)
/-- Action $\psi_n : \mathbb{Z}/4\mathbb{Z} \to \mathrm{Aut}(N_n)$ induced by `qsdBaseAut n`. -/
@[expose] def qsdAction (n : ℕ) : Multiplicative (ZMod 4) →* MulAut (QsdBase n) :=
  (ZMod.lift 4 ⟨zmultiplesHom (Additive (MulAut (QsdBase n))) (Additive.ofMul (qsdBaseAut n)), by
    change (4 : ℕ) • Additive.ofMul (qsdBaseAut n) = 0
    rw [← ofMul_pow, qsdBaseAut_pow_four, ofMul_one]⟩).toMultiplicativeLeft
/-- Ambient semidirect product $\widetilde{G}_n = N_n \rtimes_{\psi_n} (\mathbb{Z}/4\mathbb{Z})$. -/
abbrev WidetildeQsd (n : ℕ) : Type := QsdBase n ⋊[qsdAction n] Multiplicative (ZMod 4)
/-- Defining relation element $\tilde{r}_n = ((2^{(n-4)+2}, 1), 2) \in \widetilde{G}_n$. -/
@[expose] def qsdRelElem (n : ℕ) : WidetildeQsd n :=
  ⟨(Multiplicative.ofAdd ((2 : ZMod (2 ^ ((n - 4) + 3))) ^ ((n - 4) + 2)),
      Multiplicative.ofAdd (1 : ZMod 2)),
    Multiplicative.ofAdd (2 : ZMod 4)⟩
/-- Central order-$2$ relation subgroup $\langle \tilde{r}_n \rangle \le \widetilde{G}_n$. -/
@[expose] def qsdRelSubgroup (n : ℕ) : Subgroup (WidetildeQsd n) :=
  Subgroup.zpowers (qsdRelElem n)
section QsdRelNormal
private lemma qsdAction_eq_liftZModHom (n : ℕ) :
    qsdAction n = liftZModHom 4 (qsdBaseAut n) (qsdBaseAut_pow_four n) := rfl
private lemma qsdAction_ofAdd_one (n : ℕ) :
    qsdAction n (Multiplicative.ofAdd 1) = qsdBaseAut n :=
  liftZModHom_ofAdd_one 4 (qsdBaseAut n) (qsdBaseAut_pow_four n)
private lemma qsdAction_ofAdd_two (n : ℕ) :
    qsdAction n (Multiplicative.ofAdd (2 : ZMod 4)) = 1 := by
  rw [show (2 : ZMod 4) = ((2 : ℤ) : ZMod 4) from rfl, qsdAction_eq_liftZModHom,
    liftZModHom_ofAdd_intCast, zpow_two, ← sq, qsdBaseAut_sq]
private lemma qsdAction_pow_apply_fixed {n : ℕ} {u : QsdBase n} (hu : qsdBaseAut n u = u)
    (b : Multiplicative (ZMod 4)) : qsdAction n b u = u := by
  rw [ofAdd_eq_pow_val b, map_pow, qsdAction_ofAdd_one]
  induction ZMod.val (Multiplicative.toAdd b) with
  | zero => rfl
  | succ r ih => rw [pow_succ' _ r, MulAut.mul_apply, ih, hu]
private lemma tilde_central_of_fixed (n : ℕ) (i : ZMod (2 ^ ((n - 4) + 3))) (t : ZMod 2)
    (hi_neg : -i = i) (hi_mod2 : qsdModTwoHom n i = 0) (j : ZMod 4) (hj : j = 0 ∨ j = 2) :
    (⟨(Multiplicative.ofAdd i, Multiplicative.ofAdd t), Multiplicative.ofAdd j⟩ :
      WidetildeQsd n) ∈ Subgroup.center (WidetildeQsd n) := by
  have hact_j : qsdAction n (Multiplicative.ofAdd j) = 1 := by
    rcases hj with rfl | rfl
    · rw [ofAdd_zero, map_one]
    · exact qsdAction_ofAdd_two n
  have hfix : qsdBaseAut n (Multiplicative.ofAdd i, Multiplicative.ofAdd t) =
      (Multiplicative.ofAdd i, Multiplicative.ofAdd t) := by
    rw [qsdBaseAut_apply]
    exact Prod.ext (by rw [← ofAdd_neg, hi_neg]) (by rw [toAdd_ofAdd, hi_mod2, ofAdd_zero, mul_one])
  rw [Subgroup.mem_center_iff]; rintro ⟨v, b⟩
  refine SemidirectProduct.ext ?_ (mul_comm b _)
  simp only [SemidirectProduct.mul_left, qsdAction_pow_apply_fixed hfix b, hact_j, MulAut.one_apply]
  exact mul_comm v _
private lemma qsdRelElem_sq (n : ℕ) : (qsdRelElem n) ^ 2 = 1 := by
  rw [sq]; refine SemidirectProduct.ext ?_ ?_
  · change _ = (1, 1)
    simp only [qsdRelElem, SemidirectProduct.mul_left, qsdAction_ofAdd_two, MulAut.one_apply,
      Prod.mk_mul_mk]
    exact Prod.ext
      (by dsimp only; rw [← ofAdd_add, two_pow_k_add_two_add_self, ofAdd_zero])
      (by dsimp only; rw [← ofAdd_add, show ((1 : ZMod 2) + 1) = 0 by decide, ofAdd_zero])
  · change Multiplicative.ofAdd (2 : ZMod 4) * Multiplicative.ofAdd 2 = 1
    rw [← ofAdd_add, show ((2 : ZMod 4) + 2) = 0 by decide, ofAdd_zero]
private lemma qsdRelElem_ne_one (n : ℕ) : qsdRelElem n ≠ 1 := fun h1 ↦ by
  have hr : Multiplicative.ofAdd (2 : ZMod 4) = 1 := congrArg SemidirectProduct.right h1
  exact absurd hr (by decide)
/-- `qsdRelSubgroup n` is normal in `WidetildeQsd n`. -/
instance instNormalQsdRelSubgroup (n : ℕ) : (qsdRelSubgroup n).Normal :=
  Subgroup.normal_of_le_center <| Subgroup.zpowers_le.mpr <|
    tilde_central_of_fixed n _ 1 (two_pow_k_add_two_neg (n - 4))
      (by rw [map_pow, map_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_pow (Nat.succ_ne_zero _)])
      2 (Or.inr rfl)
end QsdRelNormal
/-- **Repaired quaternion–semidihedral common cover**: the group $G_n = \widetilde{G}_n /
\langle \tilde{r}_n \rangle$ of order $2^{n+1}$ ($n > 3$) with generators $a, y, z$ satisfying
$a^{2^{n-1}} = y^4 = z^2 = 1$, $z \in Z(G_n)$, $y^2 = a^{2^{n-2}} z$, and
$y a y^{-1} = a^{-1} z$. -/
abbrev QuaternionSemidihedralCover (n : ℕ) : Type := WidetildeQsd n ⧸ qsdRelSubgroup n
namespace QuaternionSemidihedralCover
/-- Generator $a = \overline{((1, 0), 0)}$ of `QuaternionSemidihedralCover n`. -/
@[expose] def a (n : ℕ) : QuaternionSemidihedralCover n :=
  QuotientGroup.mk (SemidirectProduct.inl (Multiplicative.ofAdd 1, 1))
/-- Definitional expansion of `QuaternionSemidihedralCover.a`. -/
theorem a_def (n : ℕ) :
    a n = QuotientGroup.mk (SemidirectProduct.inl (Multiplicative.ofAdd 1, 1)) := rfl
/-- Generator $y = \overline{((0, 0), 1)}$ of `QuaternionSemidihedralCover n`. -/
@[expose] def y (n : ℕ) : QuaternionSemidihedralCover n :=
  QuotientGroup.mk (SemidirectProduct.inr (Multiplicative.ofAdd 1))
/-- Definitional expansion of `QuaternionSemidihedralCover.y`. -/
theorem y_def (n : ℕ) :
    y n = QuotientGroup.mk (SemidirectProduct.inr (Multiplicative.ofAdd 1)) := rfl
/-- Central involution generator $z = \overline{((0, 1), 0)}$ of `QuaternionSemidihedralCover n`. -/
@[expose] def z (n : ℕ) : QuaternionSemidihedralCover n :=
  QuotientGroup.mk (SemidirectProduct.inl (1, Multiplicative.ofAdd 1))
/-- Definitional expansion of `QuaternionSemidihedralCover.z`. -/
theorem z_def (n : ℕ) :
    z n = QuotientGroup.mk (SemidirectProduct.inl (1, Multiplicative.ofAdd 1)) := rfl
private lemma widetilde_nat_card (n : ℕ) : Nat.card (WidetildeQsd n) = 2 ^ ((n - 4) + 6) := by
  rw [SemidirectProduct.card, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
    Nat.card_zmod, Nat.card_zmod]; ring
/-- `QuaternionSemidihedralCover n` is finite for every $n \in \mathbb{N}$. -/
instance instFinite (n : ℕ) : Finite (QuaternionSemidihedralCover n) := by
  have : Finite (WidetildeQsd n) :=
    Nat.finite_of_card_ne_zero (by rw [widetilde_nat_card]; exact pow_ne_zero _ two_ne_zero)
  infer_instance
/-- Cardinality of `QuaternionSemidihedralCover n`: $|G_n| = 2^{n+1}$ for $n > 3$. -/
theorem nat_card {n : ℕ} (hn : 3 < n) : Nat.card (QuaternionSemidihedralCover n) = 2 ^ (n + 1) := by
  have : Finite (WidetildeQsd n) :=
    Nat.finite_of_card_ne_zero (by rw [widetilde_nat_card]; exact pow_ne_zero _ two_ne_zero)
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (qsdRelSubgroup n)
  have hrel : Nat.card (qsdRelSubgroup n) = 2 :=
    natCard_zpowers_eq_two (qsdRelElem_sq n) (qsdRelElem_ne_one n)
  rw [widetilde_nat_card, hrel, show (n - 4) + 6 = (n + 1) + 1 by omega, pow_succ] at hmul
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hmul.symm
/-- For $n > 3$, `(a n) ^ (2 ^ (n - 1)) = 1`. -/
theorem a_pow {n : ℕ} (hn : 3 < n) : (a n) ^ (2 ^ (n - 1)) = 1 := by
  rw [show n - 1 = (n - 4) + 3 by omega, a_def, ← QuotientGroup.mk_pow, ← map_pow, Prod.pow_mk,
    one_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, Prod.mk_one_one, map_one,
    QuotientGroup.mk_one]
/-- `(y n) ^ 4 = 1` in `QuaternionSemidihedralCover n`. -/
theorem y_pow_four (n : ℕ) : (y n) ^ 4 = 1 := by
  rw [y_def, ← QuotientGroup.mk_pow, ← map_pow, ← ofAdd_nsmul, nsmul_one,
    show ((4 : ℕ) : ZMod 4) = 0 from rfl, ofAdd_zero, map_one, QuotientGroup.mk_one]
/-- `(z n) ^ 2 = 1` in `QuaternionSemidihedralCover n`. -/
theorem z_sq (n : ℕ) : (z n) ^ 2 = 1 := by
  rw [z_def, ← QuotientGroup.mk_pow, ← map_pow, Prod.pow_mk, one_pow, ← ofAdd_nsmul, nsmul_one,
    show ((2 : ℕ) : ZMod 2) = 0 from rfl, ofAdd_zero, Prod.mk_one_one, map_one,
    QuotientGroup.mk_one]
/-- `z n` lies in the center of `QuaternionSemidihedralCover n`. -/
theorem z_mem_center (n : ℕ) : z n ∈ Subgroup.center (QuaternionSemidihedralCover n) := by
  have hzt : (SemidirectProduct.inl (1, Multiplicative.ofAdd 1) : WidetildeQsd n) ∈
      Subgroup.center (WidetildeQsd n) :=
    tilde_central_of_fixed n 0 1 neg_zero (map_zero _) 0 (Or.inl rfl)
  rw [Subgroup.mem_center_iff]; intro g; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective g
  rw [z_def, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, Subgroup.mem_center_iff.mp hzt u]
/-- `y n ^ 2` lies in the center of `QuaternionSemidihedralCover n`. -/
theorem y_sq_mem_center (n : ℕ) : (y n) ^ 2 ∈ Subgroup.center (QuaternionSemidihedralCover n) := by
  have hyt : (SemidirectProduct.inr (Multiplicative.ofAdd (2 : ZMod 4)) : WidetildeQsd n) ∈
      Subgroup.center (WidetildeQsd n) :=
    tilde_central_of_fixed n 0 0 neg_zero (map_zero _) 2 (Or.inr rfl)
  have hy2 : (y n) ^ 2 =
      QuotientGroup.mk (SemidirectProduct.inr (Multiplicative.ofAdd (2 : ZMod 4))) := by
    rw [y_def, sq, ← QuotientGroup.mk_mul, ← map_mul, ← ofAdd_add]; rfl
  rw [hy2, Subgroup.mem_center_iff]; intro g; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective g
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, Subgroup.mem_center_iff.mp hyt u]
/-- For $n > 3$, `(y n) ^ 2 = (a n) ^ (2 ^ (n - 2)) * z n`. -/
theorem y_sq_eq {n : ℕ} (hn : 3 < n) : (y n) ^ 2 = (a n) ^ (2 ^ (n - 2)) * z n := by
  have hmk_rel : (QuotientGroup.mk (qsdRelElem n) : QuaternionSemidihedralCover n) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
  have hdecomp : qsdRelElem n =
      (SemidirectProduct.inl (Multiplicative.ofAdd 1, 1)) ^ (2 ^ ((n - 4) + 2)) *
        SemidirectProduct.inl (1, Multiplicative.ofAdd 1) *
        (SemidirectProduct.inr (Multiplicative.ofAdd 1)) ^ 2 := by
    rw [← map_pow, Prod.pow_mk, one_pow, ← ofAdd_nsmul, nsmul_one, Nat.cast_pow, Nat.cast_ofNat,
      ← SemidirectProduct.inl.map_mul, sq, ← SemidirectProduct.inr.map_mul, ← ofAdd_add]
    exact SemidirectProduct.ext (by simp [qsdRelElem]) rfl
  have hprod : (a n) ^ (2 ^ (n - 2)) * z n * (y n) ^ 2 = 1 := by
    rw [show n - 2 = (n - 4) + 2 by omega, a_def, z_def, y_def, ← QuotientGroup.mk_pow,
      ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← hdecomp, hmk_rel]
  have hinv : ((a n) ^ (2 ^ (n - 2)) * z n)⁻¹ = (y n) ^ 2 := inv_eq_of_mul_eq_one_right hprod
  calc (y n) ^ 2
      = ((a n) ^ (2 ^ (n - 2)) * z n) * ((a n) ^ (2 ^ (n - 2)) * z n)⁻¹ * (y n) ^ 2 := by group
    _ = (a n) ^ (2 ^ (n - 2)) * z n := by rw [hinv, mul_assoc, ← pow_add, y_pow_four, mul_one]
/-- Defining conjugation relation `y n * a n * (y n)⁻¹ = (a n)⁻¹ * z n`. -/
theorem conj_y_a (n : ℕ) : y n * a n * (y n)⁻¹ = (a n)⁻¹ * z n := by
  rw [a_def, y_def, z_def, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv,
    ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    ← SemidirectProduct.inr.map_inv, ← SemidirectProduct.inl_aut, qsdAction_ofAdd_one,
    qsdBaseAut_apply, ← SemidirectProduct.inl.map_inv, ← SemidirectProduct.inl.map_mul]
  congr 2; exact Prod.ext (by simp) (by simp)
/-- Inverse-conjugation relation `(y n)⁻¹ * a n * y n = (a n)⁻¹ * z n`. -/
theorem conj_y_inv_a (n : ℕ) : (y n)⁻¹ * a n * y n = (a n)⁻¹ * z n := by
  have hc := (Subgroup.mem_center_iff.mp (y_sq_mem_center n) (a n)).symm
  calc (y n)⁻¹ * a n * y n
      = (y n)⁻¹ * (a n * (y n) ^ 2) * (y n)⁻¹ := by rw [sq]; group
    _ = (y n)⁻¹ * ((y n) ^ 2 * a n) * (y n)⁻¹ := by rw [hc]
    _ = y n * a n * (y n)⁻¹ := by rw [sq]; group
    _ = (a n)⁻¹ * z n := conj_y_a n
end QuaternionSemidihedralCover
/-- Central subgroup $Z_Q = \langle z \rangle$ of `QuaternionSemidihedralCover n`. -/
@[expose] def qsdQuaternionKernel (n : ℕ) : Subgroup (QuaternionSemidihedralCover n) :=
  Subgroup.zpowers (QuaternionSemidihedralCover.z n)
/-- Definitional expansion of `qsdQuaternionKernel`. -/
theorem qsdQuaternionKernel_def (n : ℕ) :
    qsdQuaternionKernel n = Subgroup.zpowers (QuaternionSemidihedralCover.z n) := rfl
/-- Central subgroup $Z_{SD} = \langle y^2 \rangle$ of `QuaternionSemidihedralCover n`. -/
@[expose] def qsdSemidihedralKernel (n : ℕ) : Subgroup (QuaternionSemidihedralCover n) :=
  Subgroup.zpowers (QuaternionSemidihedralCover.y n ^ 2)
/-- Definitional expansion of `qsdSemidihedralKernel`. -/
theorem qsdSemidihedralKernel_def (n : ℕ) :
    qsdSemidihedralKernel n = Subgroup.zpowers (QuaternionSemidihedralCover.y n ^ 2) := rfl
namespace QuaternionSemidihedralCover

private lemma widetilde_action_div_self (n : ℕ) (b : Multiplicative (ZMod 4)) (u : QsdBase n) :
    ∃ s : ZMod (2 ^ ((n - 4) + 3)),
      qsdAction n b u * u⁻¹ =
        (Multiplicative.ofAdd (-(2 * s)), Multiplicative.ofAdd (qsdModTwoHom n s)) := by
  obtain ⟨i, hi⟩ := Multiplicative.ofAdd.surjective u.1
  obtain ⟨t, ht⟩ := Multiplicative.ofAdd.surjective u.2
  have hu_eq : u = (Multiplicative.ofAdd i, Multiplicative.ofAdd t) := Prod.ext hi.symm ht.symm
  have hact_cases (r : ℕ) :
      (qsdBaseAut n ^ r) u = u ∨ (qsdBaseAut n ^ r) u = qsdBaseAut n u := by
    induction r with
    | zero => exact Or.inl rfl
    | succ r ih =>
      rcases ih with h1 | h2
      · exact Or.inr (by rw [pow_succ' _ r, MulAut.mul_apply, h1])
      · exact Or.inl (by rw [pow_succ' _ r, MulAut.mul_apply, h2]; exact qsdBaseAut_apply_self n u)
  have hb_eq : qsdAction n b u = (qsdBaseAut n ^ ZMod.val (Multiplicative.toAdd b)) u := by
    conv_lhs => rw [ofAdd_eq_pow_val b]; rw [map_pow, qsdAction_ofAdd_one]
  rw [hb_eq]
  rcases hact_cases (ZMod.val (Multiplicative.toAdd b)) with h1 | h2
  · exact ⟨0, by rw [h1, mul_inv_cancel]; exact Prod.ext (by simp) (by simp)⟩
  · refine ⟨i, ?_⟩
    rw [h2, hu_eq, qsdBaseAut_apply, Prod.inv_mk, Prod.mk_mul_mk]
    refine Prod.ext ?_ ?_
    · dsimp only; rw [← ofAdd_neg, ← ofAdd_add]; congr 1; ring
    · dsimp only; rw [toAdd_ofAdd, mul_right_comm, mul_inv_cancel, one_mul]
private lemma widetilde_commutator_shape (n : ℕ) (g h : WidetildeQsd n) :
    ∃ s : ZMod (2 ^ ((n - 4) + 3)),
      ⁅g, h⁆ = SemidirectProduct.inl
        (Multiplicative.ofAdd (-(2 * s)), Multiplicative.ofAdd (qsdModTwoHom n s)) := by
  have hgh : ⁅g, h⁆ = (g * h) * (h * g)⁻¹ := by group
  have hright : ⁅g, h⁆.right = 1 := by
    rw [hgh, SemidirectProduct.mul_right, SemidirectProduct.inv_right, SemidirectProduct.mul_right,
      SemidirectProduct.mul_right, mul_comm h.right g.right, mul_inv_cancel]
  have hl := congrArg SemidirectProduct.left (show ⁅g, h⁆ * (h * g) = g * h by
    rw [hgh, inv_mul_cancel_right])
  simp only [SemidirectProduct.mul_left, hright, map_one, MulAut.one_apply] at hl
  have hcomm_left : ⁅g, h⁆.left =
      (qsdAction n g.right h.left * h.left⁻¹) * (qsdAction n h.right g.left * g.left⁻¹)⁻¹ := by
    apply mul_right_cancel (b := h.left * qsdAction n h.right g.left)
    rw [hl]; exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel)
  obtain ⟨s₁, hs₁⟩ := widetilde_action_div_self n g.right h.left
  obtain ⟨s₂, hs₂⟩ := widetilde_action_div_self n h.right g.left
  refine ⟨s₁ - s₂, SemidirectProduct.ext ?_ hright⟩
  rw [hcomm_left, hs₁, hs₂, SemidirectProduct.left_inl, Prod.inv_mk, Prod.mk_mul_mk]
  refine Prod.ext ?_ ?_
  · dsimp only; rw [← ofAdd_neg, ← ofAdd_add]; congr 1; ring
  · dsimp only; rw [← ofAdd_neg, ← ofAdd_add, map_sub, sub_eq_add_neg]
private lemma not_commutator_shape_of_mod_four (n : ℕ) (i : ZMod (2 ^ ((n - 4) + 3)))
    (hi4 : ZMod.castHom (Nat.pow_dvd_pow 2 (by omega : 2 ≤ (n - 4) + 3)) (ZMod 4) i = 0)
    (s : ZMod (2 ^ ((n - 4) + 3))) :
    (Multiplicative.ofAdd (-(2 * s)), Multiplicative.ofAdd (qsdModTwoHom n s)) ≠
      (Multiplicative.ofAdd i, Multiplicative.ofAdd (1 : ZMod 2)) := by
  intro hEq
  let π₄ := ZMod.castHom (Nat.pow_dvd_pow 2 (by omega : 2 ≤ (n - 4) + 3)) (ZMod 4)
  let ρ := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  have h1 : -(2 * s) = i := Multiplicative.ofAdd.injective (congrArg Prod.fst hEq)
  have h2 : qsdModTwoHom n s = 1 := Multiplicative.ofAdd.injective (congrArg Prod.snd hEq)
  have hmod4 : -(2 * π₄ s) = 0 := by
    have hp := congrArg π₄ h1; rw [map_neg, map_mul, map_ofNat, hi4] at hp; exact hp
  have hcomp : ρ (π₄ s) = qsdModTwoHom n s :=
    DFunLike.congr_fun (Subsingleton.elim (ρ.comp π₄) (qsdModTwoHom n)) s
  rw [← hcomp] at h2; generalize π₄ s = w at hmod4 h2; fin_cases w <;> revert hmod4 h2 <;> decide
private lemma commutatorElement_ne_z (n : ℕ) (g h : QuaternionSemidihedralCover n) :
    ⁅g, h⁆ ≠ z n := by
  obtain ⟨u, rfl⟩ := (QuotientGroup.mk'_surjective (qsdRelSubgroup n)) g
  obtain ⟨v, rfl⟩ := (QuotientGroup.mk'_surjective (qsdRelSubgroup n)) h
  rw [← map_commutatorElement, QuotientGroup.mk'_apply, z_def]; intro hEq
  obtain ⟨s, hs⟩ := widetilde_commutator_shape n u v
  rcases (mem_zpowers_of_sq_eq_one (qsdRelElem_sq n)).mp (QuotientGroup.eq.mp hEq.symm) with
    h1 | hrel
  · have hzv := eq_of_inv_mul_eq_one h1; rw [hs] at hzv
    exact not_commutator_shape_of_mod_four n 0 (map_zero _) s
      (SemidirectProduct.inl_injective hzv.symm)
  · have hr := congrArg SemidirectProduct.right hrel
    rw [hs, ← map_inv, ← map_mul, SemidirectProduct.right_inl] at hr
    change (1 : Multiplicative (ZMod 4)) = Multiplicative.ofAdd (2 : ZMod 4) at hr
    exact absurd hr (by decide)
private lemma commutatorElement_ne_y_sq (n : ℕ) (g h : QuaternionSemidihedralCover n) :
    ⁅g, h⁆ ≠ (y n) ^ 2 := by
  obtain ⟨u, rfl⟩ := (QuotientGroup.mk'_surjective (qsdRelSubgroup n)) g
  obtain ⟨v, rfl⟩ := (QuotientGroup.mk'_surjective (qsdRelSubgroup n)) h
  have hy2 : (y n) ^ 2 =
      QuotientGroup.mk (SemidirectProduct.inr (Multiplicative.ofAdd (2 : ZMod 4))) := by
    rw [y_def, sq, ← QuotientGroup.mk_mul, ← map_mul, ← ofAdd_add]; rfl
  rw [← map_commutatorElement, QuotientGroup.mk'_apply, hy2]; intro hEq
  obtain ⟨s, hs⟩ := widetilde_commutator_shape n u v
  rcases (mem_zpowers_of_sq_eq_one (qsdRelElem_sq n)).mp (QuotientGroup.eq.mp hEq.symm) with
    h1 | hrel
  · have hr := congrArg SemidirectProduct.right (eq_of_inv_mul_eq_one h1)
    rw [hs, SemidirectProduct.right_inl, SemidirectProduct.right_inr] at hr
    exact absurd hr (by decide)
  · have hl := congrArg SemidirectProduct.left hrel
    rw [hs, ← SemidirectProduct.inr.map_inv,
      show (Multiplicative.ofAdd (2 : ZMod 4))⁻¹ = Multiplicative.ofAdd (2 : ZMod 4) by decide]
      at hl
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      SemidirectProduct.left_inl, qsdAction_ofAdd_two, MulAut.one_apply, one_mul, qsdRelElem] at hl
    refine not_commutator_shape_of_mod_four n
      ((2 : ZMod (2 ^ ((n - 4) + 3))) ^ ((n - 4) + 2)) ?_ s hl
    rw [map_pow, map_ofNat, show ((n - 4) + 2) = 2 + (n - 4) by omega, pow_add,
      show (2 : ZMod 4) ^ 2 = 0 by decide, zero_mul]

/-- `qsdQuaternionKernel n` is contained in the center of `QuaternionSemidihedralCover n`. -/
theorem qsdQuaternionKernel_le_center (n : ℕ) :
    qsdQuaternionKernel n ≤ Subgroup.center (QuaternionSemidihedralCover n) :=
  Subgroup.zpowers_le.mpr (z_mem_center n)
/-- `qsdQuaternionKernel n` is normal in `QuaternionSemidihedralCover n`. -/
instance instNormalQsdQuaternionKernel (n : ℕ) : (qsdQuaternionKernel n).Normal :=
  Subgroup.normal_of_le_center (qsdQuaternionKernel_le_center n)
/-- `qsdQuaternionKernel n` has cardinality $2$. -/
theorem natCard_qsdQuaternionKernel (n : ℕ) : Nat.card (qsdQuaternionKernel n) = 2 :=
  natCard_zpowers_eq_two (z_sq n) fun h1 ↦
    commutatorElement_ne_z n 1 1 ((commutatorElement_self 1).trans h1.symm)
/-- `qsdQuaternionKernel n` is nontrivial. -/
theorem qsdQuaternionKernel_ne_bot (n : ℕ) : qsdQuaternionKernel n ≠ ⊥ :=
  zpowers_ne_bot_of_ne_one fun h1 ↦
    commutatorElement_ne_z n 1 1 ((commutatorElement_self 1).trans h1.symm)
/-- `qsdSemidihedralKernel n` is contained in the center of `QuaternionSemidihedralCover n`. -/
theorem qsdSemidihedralKernel_le_center (n : ℕ) :
    qsdSemidihedralKernel n ≤ Subgroup.center (QuaternionSemidihedralCover n) :=
  Subgroup.zpowers_le.mpr (y_sq_mem_center n)
/-- `qsdSemidihedralKernel n` is normal in `QuaternionSemidihedralCover n`. -/
instance instNormalQsdSemidihedralKernel (n : ℕ) : (qsdSemidihedralKernel n).Normal :=
  Subgroup.normal_of_le_center (qsdSemidihedralKernel_le_center n)
/-- `qsdSemidihedralKernel n` has cardinality $2$. -/
theorem natCard_qsdSemidihedralKernel (n : ℕ) : Nat.card (qsdSemidihedralKernel n) = 2 :=
  natCard_zpowers_eq_two (by rw [← pow_mul, y_pow_four]) fun h1 ↦
    commutatorElement_ne_y_sq n 1 1 ((commutatorElement_self 1).trans h1.symm)
/-- `qsdSemidihedralKernel n` is nontrivial. -/
theorem qsdSemidihedralKernel_ne_bot (n : ℕ) : qsdSemidihedralKernel n ≠ ⊥ :=
  zpowers_ne_bot_of_ne_one fun h1 ↦
    commutatorElement_ne_y_sq n 1 1 ((commutatorElement_self 1).trans h1.symm)
/-- `qsdQuaternionKernel n` contains no nontrivial commutators `⁅g, h⁆`. -/
theorem commutatorElement_eq_one_of_mem_qsdQuaternionKernel (n : ℕ)
    (g h : QuaternionSemidihedralCover n) (hmem : ⁅g, h⁆ ∈ qsdQuaternionKernel n) : ⁅g, h⁆ = 1 :=
  ((mem_zpowers_of_sq_eq_one (z_sq n)).mp hmem).resolve_right (commutatorElement_ne_z n g h)
/-- Inverse-commutator form for `qsdQuaternionKernel n`. -/
theorem inv_commutator_eq_one_of_mem_qsdQuaternionKernel (n : ℕ)
    (g h : QuaternionSemidihedralCover n)
    (hmem : g⁻¹ * h⁻¹ * g * h ∈ qsdQuaternionKernel n) : g⁻¹ * h⁻¹ * g * h = 1 :=
  (forall_commutatorElement_mem_eq_one_iff_inv_commutator (qsdQuaternionKernel n)).mp
    (commutatorElement_eq_one_of_mem_qsdQuaternionKernel n) g h hmem
/-- `qsdSemidihedralKernel n` contains no nontrivial commutators `⁅g, h⁆`. -/
theorem commutatorElement_eq_one_of_mem_qsdSemidihedralKernel (n : ℕ)
    (g h : QuaternionSemidihedralCover n) (hmem : ⁅g, h⁆ ∈ qsdSemidihedralKernel n) : ⁅g, h⁆ = 1 :=
  ((mem_zpowers_of_sq_eq_one (by rw [← pow_mul, y_pow_four])).mp hmem).resolve_right
    (commutatorElement_ne_y_sq n g h)
/-- Inverse-commutator form for `qsdSemidihedralKernel n`. -/
theorem inv_commutator_eq_one_of_mem_qsdSemidihedralKernel (n : ℕ)
    (g h : QuaternionSemidihedralCover n)
    (hmem : g⁻¹ * h⁻¹ * g * h ∈ qsdSemidihedralKernel n) : g⁻¹ * h⁻¹ * g * h = 1 :=
  (forall_commutatorElement_mem_eq_one_iff_inv_commutator (qsdSemidihedralKernel n)).mp
    (commutatorElement_eq_one_of_mem_qsdSemidihedralKernel n) g h hmem
/-- `QuotientGroup.mk' (qsdQuaternionKernel n)` is centralizer-respecting. -/
theorem isCentralizerRespecting_mk'_qsdQuaternionKernel (n : ℕ) :
    IsCentralizerRespecting (QuotientGroup.mk' (qsdQuaternionKernel n)) :=
  (isCentralizerRespecting_quotientMk'_of_le_center (qsdQuaternionKernel_le_center n)).mpr
    (commutatorElement_eq_one_of_mem_qsdQuaternionKernel n)
/-- `QuotientGroup.mk' (qsdQuaternionKernel n)` is not injective. -/
theorem not_injective_mk'_qsdQuaternionKernel (n : ℕ) :
    ¬ Function.Injective (QuotientGroup.mk' (qsdQuaternionKernel n)) :=
  not_injective_mk'_of_ne_bot (qsdQuaternionKernel_ne_bot n)
/-- `QuotientGroup.mk' (qsdSemidihedralKernel n)` is centralizer-respecting. -/
theorem isCentralizerRespecting_mk'_qsdSemidihedralKernel (n : ℕ) :
    IsCentralizerRespecting (QuotientGroup.mk' (qsdSemidihedralKernel n)) :=
  (isCentralizerRespecting_quotientMk'_of_le_center (qsdSemidihedralKernel_le_center n)).mpr
    (commutatorElement_eq_one_of_mem_qsdSemidihedralKernel n)
/-- `QuotientGroup.mk' (qsdSemidihedralKernel n)` is not injective. -/
theorem not_injective_mk'_qsdSemidihedralKernel (n : ℕ) :
    ¬ Function.Injective (QuotientGroup.mk' (qsdSemidihedralKernel n)) :=
  not_injective_mk'_of_ne_bot (qsdSemidihedralKernel_ne_bot n)

private lemma qsdBase_hom_ext {Q : Type*} [Group Q] {n : ℕ} {φ ψ : QsdBase n →* Q}
    (h1 : φ (Multiplicative.ofAdd 1, 1) = ψ (Multiplicative.ofAdd 1, 1))
    (h2 : φ (1, Multiplicative.ofAdd 1) = ψ (1, Multiplicative.ofAdd 1)) : φ = ψ := by
  have : NeZero (2 ^ ((n - 4) + 3)) := ⟨pow_ne_zero _ two_ne_zero⟩
  have hl := zmodMultiplicative_hom_ext (φ := φ.comp (MonoidHom.inl _ _))
    (ψ := ψ.comp (MonoidHom.inl _ _)) (by simpa using h1)
  have hr := zmodMultiplicative_hom_ext (φ := φ.comp (MonoidHom.inr _ _))
    (ψ := ψ.comp (MonoidHom.inr _ _)) (by simpa using h2)
  refine MonoidHom.ext fun u ↦ ?_
  have hu : u = (u.1, 1) * (1, u.2) := Prod.ext (mul_one u.1).symm (one_mul u.2).symm
  rw [hu, map_mul, map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun hl u.1) (DFunLike.congr_fun hr u.2)
private def widetildeLift {n : ℕ} {Q : Type*} [Group Q]
    (f : QsdBase n →* Q) (q : Q) (hq : q ^ 4 = 1)
    (hconj1 : f (qsdBaseAut n (Multiplicative.ofAdd 1, 1)) =
      q * f (Multiplicative.ofAdd 1, 1) * q⁻¹)
    (hconj2 : f (qsdBaseAut n (1, Multiplicative.ofAdd 1)) =
      q * f (1, Multiplicative.ofAdd 1) * q⁻¹) : WidetildeQsd n →* Q :=
  semidirectZModLift (qsdAction n) f q hq <| by
    rw [qsdAction_ofAdd_one]; exact qsdBase_hom_ext hconj1 hconj2
private def qsdBaseToQuaternion {n : ℕ} (hn : 3 < n) :
    QsdBase n →* QuaternionGroup (2 ^ (n - 2)) :=
  have h2m : 2 * 2 ^ (n - 2) = 2 ^ ((n - 4) + 3) := by rw [← pow_succ']; congr 1; omega
  have hc : (QuaternionGroup.a 1 : QuaternionGroup (2 ^ (n - 2))) ^ (2 ^ ((n - 4) + 3)) = 1 := by
    rw [← h2m, quaternion_a_one_pow, ZMod.natCast_self, QuaternionGroup.a_zero]
  (liftZModHom (2 ^ ((n - 4) + 3)) (QuaternionGroup.a 1) hc).comp (MonoidHom.fst _ _)
@[simp]
private lemma qsdBaseToQuaternion_apply {n : ℕ} (hn : 3 < n) (u : QsdBase n) :
    qsdBaseToQuaternion hn u =
      liftZModHom (2 ^ ((n - 4) + 3)) (QuaternionGroup.a 1)
        (by
          have h2m : 2 * 2 ^ (n - 2) = 2 ^ ((n - 4) + 3) := by rw [← pow_succ']; congr 1; omega
          rw [← h2m, quaternion_a_one_pow, ZMod.natCast_self, QuaternionGroup.a_zero]) u.1 := rfl
private def tildeToQuaternionHom {n : ℕ} (hn : 3 < n) :
    WidetildeQsd n →* QuaternionGroup (2 ^ (n - 2)) :=
  widetildeLift (qsdBaseToQuaternion hn) (QuaternionGroup.xa 0) (quaternion_xa_zero_pow_four _)
    (by
      rw [qsdBaseAut_apply, qsdBaseToQuaternion_apply, qsdBaseToQuaternion_apply, map_inv,
        liftZModHom_ofAdd_one]
      exact (quaternion_conj_xa_zero_a_one _).symm)
    (by rw [qsdBaseAut_apply, qsdBaseToQuaternion_apply, qsdBaseToQuaternion_apply, inv_one,
      map_one, mul_one, mul_inv_cancel])
private def qsdToQuaternionHom {n : ℕ} (hn : 3 < n) :
    QuaternionSemidihedralCover n →* QuaternionGroup (2 ^ (n - 2)) :=
  QuotientGroup.lift (qsdRelSubgroup n) (tildeToQuaternionHom hn) <| Subgroup.zpowers_le.mpr <| by
    rw [MonoidHom.mem_ker]
    have hmk : qsdRelElem n =
        SemidirectProduct.inl
          (Multiplicative.ofAdd ((2 ^ (n - 2) : ℕ) : ZMod (2 ^ ((n - 4) + 3))),
            Multiplicative.ofAdd 1) *
          (SemidirectProduct.inr (Multiplicative.ofAdd 1)) ^ 2 := by
      have hexp : (n - 4) + 2 = n - 2 := by omega
      rw [sq, ← SemidirectProduct.inr.map_mul, ← ofAdd_add]
      exact SemidirectProduct.ext (by simp [qsdRelElem, hexp]) rfl
    rw [hmk, map_mul, map_pow (tildeToQuaternionHom hn)]
    simp only [tildeToQuaternionHom, widetildeLift, semidirectZModLift_inl,
      semidirectZModLift_inr_one, qsdBaseToQuaternion_apply, liftZModHom_ofAdd_natCast,
      quaternion_a_one_pow, QuaternionGroup.xa_sq, QuaternionGroup.a_mul_a]
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self, QuaternionGroup.a_zero]

/-- Explicit isomorphism `(QuaternionSemidihedralCover n ⧸ qsdQuaternionKernel n) ≃*
QuaternionGroup (2 ^ (n - 2))` for $n > 3$. -/
noncomputable def qsdQuaternionQuotientMulEquiv {n : ℕ} (hn : 3 < n) :
    (QuaternionSemidihedralCover n ⧸ qsdQuaternionKernel n) ≃* QuaternionGroup (2 ^ (n - 2)) :=
  have : NeZero (2 ^ (n - 2)) := ⟨pow_ne_zero _ two_ne_zero⟩
  mulEquivOfSurjectiveLift (qsdQuaternionKernel n) (natCard_qsdQuaternionKernel n)
    (qsdToQuaternionHom hn)
    (quaternion_gen_surjective (qsdToQuaternionHom hn) (a n) (y n)
      (by simp [qsdToQuaternionHom, tildeToQuaternionHom, widetildeLift, a_def,
        liftZModHom_ofAdd_one])
      (by simp [qsdToQuaternionHom, tildeToQuaternionHom, widetildeLift, y_def]))
    (Subgroup.zpowers_le.mpr (by
      rw [MonoidHom.mem_ker]
      simp [qsdToQuaternionHom, tildeToQuaternionHom, widetildeLift, z_def]))
    (by rw [nat_card hn, QuaternionGroup.nat_card_two_pow, ← pow_succ']; congr 1; omega)

private def qsdBaseToSemidihedral (n : ℕ) : QsdBase n →* SemidihedralGroup (n - 4) :=
  let k := n - 4
  let w₀ : Multiplicative (ZMod (2 ^ (k + 3))) :=
    Multiplicative.ofAdd ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2))
  have hw₀2 : w₀ ^ 2 = 1 := by
    dsimp only [w₀]; rw [sq, ← ofAdd_add, two_pow_k_add_two_add_self, ofAdd_zero]
  SemidirectProduct.inl.comp (MonoidHom.coprod (MonoidHom.id _) (liftZModHom 2 w₀ hw₀2))
@[simp]
private lemma qsdBaseToSemidihedral_apply (n : ℕ) (u : QsdBase n) :
    qsdBaseToSemidihedral n u =
      SemidirectProduct.inl
        (u.1 * liftZModHom 2
          (Multiplicative.ofAdd ((2 : ZMod (2 ^ ((n - 4) + 3))) ^ ((n - 4) + 2)))
          (by rw [sq, ← ofAdd_add, two_pow_k_add_two_add_self, ofAdd_zero]) u.2) := rfl
private def tildeToSemidihedralHom (n : ℕ) : WidetildeQsd n →* SemidihedralGroup (n - 4) :=
  let k := n - 4
  let q : SemidihedralGroup k := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  have hconj_inl (i : ZMod (2 ^ (k + 3))) :
      q * SemidirectProduct.inl (Multiplicative.ofAdd i) * q⁻¹ =
        SemidirectProduct.inl
          (Multiplicative.ofAdd ((SemidihedralGroup.scaleUnit k : ZMod (2 ^ (k + 3))) * i)) := by
    simpa only [q, SplitMetacyclicGroup.s_def] using
      SplitMetacyclicGroup.conj_s_inl (2 ^ (k + 3)) 2 (SemidihedralGroup.scaleUnit k)
        (SemidihedralGroup.scaleUnit_sq k) i
  widetildeLift (qsdBaseToSemidihedral n) q (pow_four_of_sq_eq_one (semidihedral_inr_one_sq k))
    (by
      rw [qsdBaseAut_apply, qsdBaseToSemidihedral_apply, qsdBaseToSemidihedral_apply]
      simp only [one_mul, toAdd_ofAdd, map_one, liftZModHom_ofAdd_one, mul_one, hconj_inl]
      rw [← ofAdd_neg, ← ofAdd_add, SemidihedralGroup.val_scaleUnit]; congr 2; ring)
    (by
      rw [qsdBaseAut_apply, qsdBaseToSemidihedral_apply, qsdBaseToSemidihedral_apply]
      simp only [inv_one, one_mul, toAdd_one, map_zero, ofAdd_zero, mul_one, liftZModHom_ofAdd_one]
      rw [hconj_inl]; congr 2
      have hprod : ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)) *
          ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)) = 0 := by
        rw [← pow_add]
        exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow 2 (by omega))
      rw [SemidihedralGroup.val_scaleUnit, sub_mul, hprod, zero_sub, one_mul,
        two_pow_k_add_two_neg])
private def qsdToSemidihedralHom (n : ℕ) :
    QuaternionSemidihedralCover n →* SemidihedralGroup (n - 4) :=
  QuotientGroup.lift (qsdRelSubgroup n) (tildeToSemidihedralHom n) <| Subgroup.zpowers_le.mpr <| by
    let k := n - 4
    rw [MonoidHom.mem_ker]
    have hmk : qsdRelElem n =
        SemidirectProduct.inl
          (Multiplicative.ofAdd ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)), Multiplicative.ofAdd 1) *
          (SemidirectProduct.inr (Multiplicative.ofAdd 1)) ^ 2 := by
      rw [sq, ← SemidirectProduct.inr.map_mul, ← ofAdd_add]
      exact SemidirectProduct.ext (by simp [qsdRelElem, k]) rfl
    rw [hmk, map_mul, map_pow (tildeToSemidihedralHom n)]
    simp only [tildeToSemidihedralHom, widetildeLift, semidirectZModLift_inl,
      semidirectZModLift_inr_one, semidihedral_inr_one_sq, mul_one, qsdBaseToSemidihedral_apply,
      liftZModHom_ofAdd_one]
    rw [← ofAdd_add, two_pow_k_add_two_add_self, ofAdd_zero, map_one]

/-- Explicit isomorphism `(QuaternionSemidihedralCover n ⧸ qsdSemidihedralKernel n) ≃*
SemidihedralGroup (n - 4)` for $n > 3$. -/
noncomputable def qsdSemidihedralQuotientMulEquiv {n : ℕ} (hn : 3 < n) :
    (QuaternionSemidihedralCover n ⧸ qsdSemidihedralKernel n) ≃* SemidihedralGroup (n - 4) :=
  mulEquivOfSurjectiveLift (qsdSemidihedralKernel n) (natCard_qsdSemidihedralKernel n)
    (qsdToSemidihedralHom n)
    (semidihedral_gen_surjective (qsdToSemidihedralHom n)
      ⟨a n, by simp [qsdToSemidihedralHom, tildeToSemidihedralHom, widetildeLift, a_def]⟩
      ⟨y n, by simp [qsdToSemidihedralHom, tildeToSemidihedralHom, widetildeLift, y_def]⟩)
    (Subgroup.zpowers_le.mpr (by
      have hy : qsdToSemidihedralHom n (y n) = SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
        simp [qsdToSemidihedralHom, tildeToSemidihedralHom, widetildeLift, y_def]
      rw [MonoidHom.mem_ker, map_pow, hy, semidihedral_inr_one_sq]))
    (by rw [nat_card hn, SemidihedralGroup.nat_card, ← pow_succ']; congr 1; omega)

end QuaternionSemidihedralCover

/-- Centralizer lattice isomorphism between `QuaternionGroup (2 ^ (n - 2))` and
`SemidihedralGroup (n - 4)` for $n > 3$. -/
noncomputable def quaternionSemidihedralCentralizerLatticeIso {n : ℕ} (hn : 3 < n) :
    CentralizerLatticeIso (QuaternionGroup (2 ^ (n - 2))) (SemidihedralGroup (n - 4)) :=
  centralizerLatticeIsoOfQuotientSpan
    (QuaternionSemidihedralCover.qsdQuaternionKernel_le_center n)
    (QuaternionSemidihedralCover.commutatorElement_eq_one_of_mem_qsdQuaternionKernel n)
    (QuaternionSemidihedralCover.qsdQuaternionQuotientMulEquiv hn)
    (QuaternionSemidihedralCover.qsdSemidihedralKernel_le_center n)
    (QuaternionSemidihedralCover.commutatorElement_eq_one_of_mem_qsdSemidihedralKernel n)
    (QuaternionSemidihedralCover.qsdSemidihedralQuotientMulEquiv hn)


end Papers.arxiv_2605_14095

end
