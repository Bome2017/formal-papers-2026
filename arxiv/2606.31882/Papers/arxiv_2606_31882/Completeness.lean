module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Jankovec and Wolfgang Poiger,
   "Pointed Modal Abelian Logic, Algebraically", arXiv:2606.31882
   (EPTCS 447, 2026, pp. 518-531, doi:10.4204/EPTCS.447.29), https://arxiv.org/abs/2606.31882.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31882.TruthLemma

/-!
# Infinitary Algebraic Completeness for Pointed Modal Abelian Logic (`arXiv:2606.31882`)

Formalization of Section 4.2 (*An Infinitary Algebraic Completeness*) and the Section 5
`[p, 0]`-invariance remark of Filip Jankovec and Wolfgang Poiger, *"Pointed Modal Abelian Logic,
Algebraically"* (`arXiv:2606.31882`, EPTCS 447, 2026, pp. 518–531):
- The bounded-valuations rule `(BV)` converse and bounded-truncation stabilization in strongly
  negatively pointed algebras, complex algebras, and bounded Kripke models;
- The principal $\ell$-ideal subalgebra `AddSubgroup.principalLatticeIdeal p` as a strongly
  negatively pointed modal Abelian $\ell$-group when `p ≠ 0`;
- The infinitary algebraic completeness theorem `KripkeValid φ ↔ InfinitaryDerivable φ`;
- Invariance of the interval `Set.Icc p 0` under `box`.

## Main declarations

- `varietyValid_substTrunc_of_varietyValid`: trivial converse of the bounded-valuations rule
  `(BV)`.
- `evalAlg_zero_of_point_eq_zero`, `evalAlg_truncVar_eq_zero_of_point_eq_zero`: vanishing of
  `evalAlg` when `p = 0`.
- `evalAlg_substTrunc_eq_of_isPointedStrongUnit`, `evalAlg_substTrunc_eq_of_bounded`,
  `BoundedKripkeModel.exists_nat_eval_substTrunc_eq`: bounded-truncation stabilization in strongly
  negatively pointed algebras, complex algebras, and bounded Kripke models.
- `box_mem_principalLatticeIdeal`, `principalBox`, `principalBox_def`, `coe_principalBox`,
  `principalPoint`, `principalPoint_def`, `coe_principalPoint`,
  `instIsPointedModalAbelianLGroupPrincipalBox`, `principalPoint_nonpos`,
  `isPointedStrongUnit_principalPoint`, `principalPoint_ne_zero`,
  `evalAlg_truncVar_mem_principalLatticeIdeal`, `coe_evalAlg_principalLatticeIdeal`: closure and
  strongly negatively pointed modal $\ell$-group structure on `AddSubgroup.principalLatticeIdeal p`.
- `completeness`: infinitary algebraic completeness `KripkeValid φ ↔ InfinitaryDerivable φ`.
- `IsPointedModalAbelianLGroup.box_mem_Icc_point_zero`: invariance of `Set.Icc p 0` under `box`.

## Source correspondence (`main.tex`)

- `\label{r:BE*}`: `varietyValid_substTrunc_of_varietyValid`, `evalAlg_zero_of_point_eq_zero`,
  `evalAlg_truncVar_eq_zero_of_point_eq_zero`, `evalAlg_substTrunc_eq_of_bounded`,
  `BoundedKripkeModel.exists_nat_eval_substTrunc_eq`
- `\label{l:soubgroup with strong unit}`: `box_mem_principalLatticeIdeal`, `principalBox`,
  `principalPoint`, `instIsPointedModalAbelianLGroupPrincipalBox`, `principalPoint_nonpos`,
  `isPointedStrongUnit_principalPoint`, `principalPoint_ne_zero`
- `\label{t:completeness}`: `completeness`
- `\label{section:Conclusion}` (`[p, 0]` invariance):
  `IsPointedModalAbelianLGroup.box_mem_Icc_point_zero`
-/

@[expose] public section

namespace Papers.arxiv_2606_31882

open Order
open scoped Papers.arxiv_2606_31882

/-! ### Bounded Valuations and Truncation Helpers -/

section BoundedValuations

universe u

/-- Trivial converse of the bounded-valuations rule `(BV)`: if `φ` is valid in the variety
$\mathsf{mAb}_{\mathsf{p}}^-$, then every truncated substitution instance `φ.substTrunc k` is
also valid in $\mathsf{mAb}_{\mathsf{p}}^-$. -/
theorem varietyValid_substTrunc_of_varietyValid (φ : PointedModalFormula) :
    VarietyValid.{u} φ → ∀ k : ℕ, VarietyValid.{u} (φ.substTrunc k) := by
  rw [varietyValid_iff]
  intro hV k
  rw [varietyValid_iff]
  intro A _ _ _ box p _ hp e
  rw [PointedModalFormula.substTrunc_def, PointedModalFormula.evalAlg_subst]
  exact hV A box p hp fun i ↦ (PointedModalFormula.truncVar i k).evalAlg box p e

/-- If the distinguished point `p = 0` and `∀ i, e i = 0`, then `φ.evalAlg box p e = 0` in every
modal Abelian $\ell$-group `(A, box)`. -/
theorem evalAlg_zero_of_point_eq_zero {A : Type*} [AddCommGroup A] [Lattice A]
    [IsOrderedAddMonoid A] (box : A → A) [IsModalAbelianLGroup box] {p : A} (hp : p = 0)
    {e : ℕ → A} (he : ∀ i : ℕ, e i = 0) (φ : PointedModalFormula) :
    φ.evalAlg box p e = 0 := by
  induction φ with
  | var i => simp [he i]
  | zero => simp
  | point => simp [hp]
  | add φ ψ ih1 ih2 => simp [ih1, ih2]
  | neg φ ih => simp [ih]
  | sup φ ψ ih1 ih2 => simp [ih1, ih2]
  | inf φ ψ ih1 ih2 => simp [ih1, ih2]
  | box φ ih => simp [ih, IsModalAbelianLGroup.box_zero]

/-- If `p = 0`, then every truncated variable `(PointedModalFormula.truncVar i k).evalAlg box p e`
evaluates to `0`. -/
theorem evalAlg_truncVar_eq_zero_of_point_eq_zero {A : Type*} [AddCommGroup A] [Lattice A]
    (box : A → A) {p : A} (hp : p = 0) (e : ℕ → A) (i k : ℕ) :
    (PointedModalFormula.truncVar i k).evalAlg box p e = 0 := by
  rw [PointedModalFormula.truncVar_def, PointedModalFormula.evalAlg_inf,
    PointedModalFormula.evalAlg_sup, PointedModalFormula.evalAlg_var,
    PointedModalFormula.evalAlg_nsmul, PointedModalFormula.evalAlg_point,
    PointedModalFormula.evalAlg_nsmul, PointedModalFormula.evalAlg_neg,
    PointedModalFormula.evalAlg_point, hp, neg_zero, nsmul_zero, inf_eq_right]
  exact le_sup_right

private lemma evalAlg_substTrunc_eq_of_bounds {A : Type*} [AddCommGroup A] [Lattice A]
    (box : A → A) (p : A) (e : ℕ → A) (φ : PointedModalFormula) (k : ℕ)
    (hk : ∀ i ∈ φ.vars, k • p ≤ e i ∧ e i ≤ k • (-p)) :
    (φ.substTrunc k).evalAlg box p e = φ.evalAlg box p e := by
  rw [PointedModalFormula.substTrunc_def, PointedModalFormula.evalAlg_subst]
  refine PointedModalFormula.evalAlg_eq_of_eqOn_vars box p fun i hi ↦ ?_
  rw [PointedModalFormula.truncVar_def, PointedModalFormula.evalAlg_inf,
    PointedModalFormula.evalAlg_sup, PointedModalFormula.evalAlg_var,
    PointedModalFormula.evalAlg_nsmul, PointedModalFormula.evalAlg_point,
    PointedModalFormula.evalAlg_nsmul, PointedModalFormula.evalAlg_neg,
    PointedModalFormula.evalAlg_point, sup_eq_left.mpr (hk i hi).1,
    inf_eq_left.mpr (hk i hi).2]

private lemma exists_nat_bounds_on_finset {A : Type*} [AddCommGroup A] [Lattice A]
    [IsOrderedAddMonoid A] {p : A} (hp_neg : p ≤ 0) (hp_unit : IsPointedStrongUnit p)
    (e : ℕ → A) (s : Finset ℕ) :
    ∃ k : ℕ, ∀ i ∈ s, k • p ≤ e i ∧ e i ≤ k • (-p) := by
  classical
  have hunit := (Order.isStrongOrderUnit_iff_neg_nsmul_le_and_le.mp
    ((isPointedStrongUnit_iff_isStrongOrderUnit_neg hp_neg).mp hp_unit)).2
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert a s _ ih =>
    obtain ⟨k₁, hk₁⟩ := ih
    obtain ⟨k₂, hlo, hhi⟩ := hunit (e a)
    rw [smul_neg, neg_neg] at hlo
    refine ⟨max k₁ k₂, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · refine ⟨?_, hhi.trans (nsmul_le_nsmul_left (neg_nonneg.mpr hp_neg) (le_max_right k₁ k₂))⟩
      exact (neg_le_neg_iff.mp (by
        simpa [smul_neg] using nsmul_le_nsmul_left (neg_nonneg.mpr hp_neg)
          (le_max_right k₁ k₂))).trans hlo
    · obtain ⟨h1, h2⟩ := hk₁ i his
      refine ⟨?_, h2.trans (nsmul_le_nsmul_left (neg_nonneg.mpr hp_neg) (le_max_left k₁ k₂))⟩
      exact (neg_le_neg_iff.mp (by
        simpa [smul_neg] using nsmul_le_nsmul_left (neg_nonneg.mpr hp_neg)
          (le_max_left k₁ k₂))).trans h1

/-- In any strongly negatively pointed Abelian $\ell$-group `(A, p)` (`p ≤ 0`), for every
assignment `e : ℕ → A` and formula `φ`, there exists `k : ℕ` such that
`(φ.substTrunc k).evalAlg box p e = φ.evalAlg box p e`. -/
theorem evalAlg_substTrunc_eq_of_isPointedStrongUnit {A : Type*} [AddCommGroup A] [Lattice A]
    [IsOrderedAddMonoid A] (box : A → A) {p : A} (hp_neg : p ≤ 0)
    (hp_unit : IsPointedStrongUnit p) (e : ℕ → A) (φ : PointedModalFormula) :
    ∃ k : ℕ, (φ.substTrunc k).evalAlg box p e = φ.evalAlg box p e := by
  obtain ⟨k, hk⟩ := exists_nat_bounds_on_finset hp_neg hp_unit e φ.vars
  exact ⟨k, evalAlg_substTrunc_eq_of_bounds box p e φ k hk⟩

/-- In the complex algebra `ComplexAlgebra F` of any Kripke frame `F`, every assignment
`e : ℕ → ComplexAlgebra F` and formula `φ` admit `k : ℕ` such that
`(φ.substTrunc k).evalAlg (complexBox F) (complexPoint F) e =
  φ.evalAlg (complexBox F) (complexPoint F) e`. -/
theorem evalAlg_substTrunc_eq_of_bounded (F : KripkeFrame.{u})
    (e : ℕ → ComplexAlgebra F) (φ : PointedModalFormula) :
    ∃ k : ℕ, (φ.substTrunc k).evalAlg (complexBox F) (complexPoint F) e =
      φ.evalAlg (complexBox F) (complexPoint F) e :=
  evalAlg_substTrunc_eq_of_isPointedStrongUnit (complexBox F) (complexPoint_nonpos F)
    (isPointedStrongUnit_complexPoint F) e φ

/-- In any bounded Kripke model `M`, for every formula `φ` there exists `k : ℕ` such that
`M.eval (φ.substTrunc k) u = M.eval φ u` at every world `u : M.W`. -/
theorem BoundedKripkeModel.exists_nat_eval_substTrunc_eq (M : BoundedKripkeModel.{u})
    (φ : PointedModalFormula) :
    ∃ k : ℕ, ∀ u : M.W, M.eval (φ.substTrunc k) u = M.eval φ u := by
  classical
  have hmem : ∀ i : ℕ, ∃ n : ℕ, ∀ w : M.W, |M.val w i| ≤ n • (1 : ℝ) := fun i ↦ by
    obtain ⟨r, _, hr⟩ := M.bounded i
    obtain ⟨n, hn⟩ := exists_nat_ge r
    refine ⟨n, fun w ↦ ?_⟩
    rw [nsmul_eq_mul, mul_one]
    exact (abs_le.mpr (hr w)).trans hn
  let e : ℕ → ComplexAlgebra M.toKripkeFrame := fun i ↦
    ⟨fun w ↦ M.val w i, (hmem i).choose, (hmem i).choose_spec⟩
  have he : ∀ i (w : M.W), (e i : M.W → ℝ) w = M.val w i := fun _ _ ↦ rfl
  obtain ⟨k, hk⟩ := evalAlg_substTrunc_eq_of_bounded M.toKripkeFrame e φ
  refine ⟨k, fun u ↦ ?_⟩
  rw [BoundedKripkeModel.eval_eq_coe_evalAlg_complexAlgebra M he (φ.substTrunc k) u,
    BoundedKripkeModel.eval_eq_coe_evalAlg_complexAlgebra M he φ u, hk]

end BoundedValuations

/-! ### Principal $\ell$-Ideal Subalgebra with Strong Unit -/

section PrincipalSubgroup

variable {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]

/-- In a negatively pointed modal Abelian $\ell$-group `(A, box, p)` (`p ≤ 0`), the principal
$\ell$-ideal `AddSubgroup.principalLatticeIdeal p` is closed under `box`. -/
theorem box_mem_principalLatticeIdeal (box : A → A) (p : A) [IsPointedModalAbelianLGroup box p]
    (hp : p ≤ 0) {b : A} (hb : b ∈ AddSubgroup.principalLatticeIdeal p) :
    box b ∈ AddSubgroup.principalLatticeIdeal p := by
  rw [AddSubgroup.mem_principalLatticeIdeal_iff] at hb ⊢
  obtain ⟨n, hn⟩ := hb
  rw [abs_of_nonpos hp, smul_neg] at hn
  have hb_lo : n • p ≤ b := by
    simpa [neg_neg] using neg_le.mp ((neg_le_abs b).trans hn)
  have hb_hi : b ≤ -(n • p) := (le_abs_self b).trans hn
  have hbox_lo : box (n • p) ≤ box b := IsModalAbelianLGroup.box_mono hb_lo
  have hbox_hi : box b ≤ box (-(n • p)) := IsModalAbelianLGroup.box_mono hb_hi
  have hbox_np : box (n • p) = n • box p := by
    simpa [IsModalAbelianLGroup.box_zero] using
      IsPointedModalAbelianLGroup.box_add_zsmul_point (box := box) (0 : A) (n : ℤ)
  have hbox_neg_np : box (-(n • p)) = -(n • box p) := by
    rw [IsPointedModalAbelianLGroup.box_neg_nsmul_point (box := box) (p := p) n, hbox_np]
  have hnp_le : n • p ≤ n • box p :=
    nsmul_le_nsmul_right (IsPointedModalAbelianLGroup.point_le_box_point hp) n
  refine ⟨n, ?_⟩
  rw [abs_of_nonpos hp, smul_neg]
  refine sup_le ((hbox_hi.trans_eq hbox_neg_np).trans (neg_le_neg hnp_le)) (neg_le.mp ?_)
  simpa [neg_neg] using hnp_le.trans (hbox_np ▸ hbox_lo)

/-- Restriction of `box` to the principal $\ell$-ideal `AddSubgroup.principalLatticeIdeal p` when
`p ≤ 0`. -/
def principalBox (box : A → A) (p : A) [IsPointedModalAbelianLGroup box p] (hp : p ≤ 0)
    (b : AddSubgroup.principalLatticeIdeal p) : AddSubgroup.principalLatticeIdeal p :=
  ⟨box b.1, box_mem_principalLatticeIdeal box p hp b.2⟩

/-- Definitional unfolding of `principalBox`. -/
lemma principalBox_def (box : A → A) (p : A) [IsPointedModalAbelianLGroup box p] (hp : p ≤ 0)
    (b : AddSubgroup.principalLatticeIdeal p) :
    principalBox box p hp b = ⟨box b.1, box_mem_principalLatticeIdeal box p hp b.2⟩ := rfl

/-- Coercion of `principalBox box p hp b` to `A`. -/
@[simp, grind =] lemma coe_principalBox (box : A → A) (p : A)
    [IsPointedModalAbelianLGroup box p] (hp : p ≤ 0) (b : AddSubgroup.principalLatticeIdeal p) :
    ((principalBox box p hp b : AddSubgroup.principalLatticeIdeal p) : A) = box (b : A) := rfl

/-- The distinguished point `p` viewed as an element of `AddSubgroup.principalLatticeIdeal p`. -/
def principalPoint (p : A) : AddSubgroup.principalLatticeIdeal p :=
  ⟨p, AddSubgroup.mem_principalLatticeIdeal_self p⟩

/-- Definitional unfolding of `principalPoint`. -/
lemma principalPoint_def (p : A) :
    principalPoint p = ⟨p, AddSubgroup.mem_principalLatticeIdeal_self p⟩ := rfl

/-- Coercion of `principalPoint p` to `A`. -/
@[simp, grind =] lemma coe_principalPoint (p : A) :
    ((principalPoint p : AddSubgroup.principalLatticeIdeal p) : A) = p := rfl

/-- When `p ≤ 0`, `AddSubgroup.principalLatticeIdeal p` equipped with `principalBox box p hp` and
`principalPoint p` is a pointed modal Abelian $\ell$-group. -/
instance instIsPointedModalAbelianLGroupPrincipalBox (box : A → A) (p : A)
    [IsPointedModalAbelianLGroup box p] (hp : p ≤ 0) :
    IsPointedModalAbelianLGroup (principalBox box p hp) (principalPoint p) where
  box_sub_le x y := IsModalAbelianLGroup.box_sub_le (x : A) (y : A)
  box_add_self x := Subtype.ext (IsModalAbelianLGroup.box_add_self (x : A))
  box_sup_zero x := Subtype.ext (by simp [IsModalAbelianLGroup.box_sup_zero])
  box_inf_zero x := Subtype.ext (by simp [IsModalAbelianLGroup.box_inf_zero])
  abs_box_inf_abs_box_sub x := Subtype.ext <| by
    have h := IsPointedModalAbelianLGroup.abs_box_inf_abs_box_sub (box := box) (p := p) (x : A)
    simpa [abs] using h
  box_neg_point := Subtype.ext (IsPointedModalAbelianLGroup.box_neg_point (box := box) (p := p))

/-- If `p ≤ 0`, then `principalPoint p ≤ 0` in `AddSubgroup.principalLatticeIdeal p`. -/
theorem principalPoint_nonpos {p : A} (hp : p ≤ 0) : principalPoint p ≤ 0 := hp

/-- If `p ≤ 0`, then `principalPoint p` is a pointed strong unit of
`AddSubgroup.principalLatticeIdeal p`. -/
theorem isPointedStrongUnit_principalPoint {p : A} (hp : p ≤ 0) :
    IsPointedStrongUnit (principalPoint p) := by
  rw [isPointedStrongUnit_iff]
  intro a
  obtain ⟨n, hn⟩ := AddSubgroup.mem_principalLatticeIdeal_iff.mp a.2
  rw [abs_of_nonpos hp] at hn
  refine ⟨-(n : ℤ), ?_⟩
  change (a : A) ≤ ((-(n : ℤ) • principalPoint p : AddSubgroup.principalLatticeIdeal p) : A)
  rw [AddSubgroup.coe_zsmul, coe_principalPoint, neg_zsmul, natCast_zsmul, ← smul_neg]
  exact (le_abs_self (a : A)).trans hn

/-- If `p ≠ 0`, then `principalPoint p ≠ 0` in `AddSubgroup.principalLatticeIdeal p`. -/
theorem principalPoint_ne_zero {p : A} (hp : p ≠ 0) : principalPoint p ≠ 0 := fun h ↦
  hp (by simpa using congrArg Subtype.val h)

/-- For `p ≤ 0`, every truncated variable `(PointedModalFormula.truncVar i k).evalAlg box p e`
belongs to `AddSubgroup.principalLatticeIdeal p`. -/
theorem evalAlg_truncVar_mem_principalLatticeIdeal (box : A → A) {p : A} (hp : p ≤ 0)
    (e : ℕ → A) (i k : ℕ) :
    (PointedModalFormula.truncVar i k).evalAlg box p e ∈
      AddSubgroup.principalLatticeIdeal p := by
  rw [AddSubgroup.mem_principalLatticeIdeal_iff, PointedModalFormula.truncVar_def,
    PointedModalFormula.evalAlg_inf, PointedModalFormula.evalAlg_sup,
    PointedModalFormula.evalAlg_var, PointedModalFormula.evalAlg_nsmul,
    PointedModalFormula.evalAlg_point, PointedModalFormula.evalAlg_nsmul,
    PointedModalFormula.evalAlg_neg, PointedModalFormula.evalAlg_point,
    abs_of_nonpos hp]
  have hle : |(e i ⊔ k • p) ⊓ k • (-p)| ≤ k • (-p) := by
    refine sup_le inf_le_right (neg_le.mp ?_)
    rw [smul_neg, neg_neg]
    exact le_inf le_sup_right ((nsmul_nonpos hp k).trans (neg_nonneg.mpr (nsmul_nonpos hp k)))
  exact ⟨k, hle⟩

/-- Algebraic evaluation in `AddSubgroup.principalLatticeIdeal p` commutes with coercion to `A`. -/
theorem coe_evalAlg_principalLatticeIdeal (box : A → A) {p : A}
    [IsPointedModalAbelianLGroup box p] (hp : p ≤ 0)
    (e : ℕ → AddSubgroup.principalLatticeIdeal p) (φ : PointedModalFormula) :
    ((φ.evalAlg (principalBox box p hp) (principalPoint p) e :
      AddSubgroup.principalLatticeIdeal p) : A) =
      φ.evalAlg box p (fun i ↦ (e i : A)) := by
  induction φ with
  | var _ | zero => rfl
  | point => simp
  | add φ ψ ih1 ih2 => simp [ih1, ih2]
  | neg φ ih => simp [ih]
  | sup φ ψ ih1 ih2 => simp [ih1, ih2]
  | inf φ ψ ih1 ih2 => simp [ih1, ih2]
  | box φ ih => simp [ih]

/-- Non-degenerate witness on `ℝ` with `box = id` and `p = -1`: `principalPoint (-1 : ℝ)` is
nonzero and a pointed strong unit in `AddSubgroup.principalLatticeIdeal (-1 : ℝ)`. -/
theorem principalSubalgebra_real_nondegenerate :
    principalPoint (-1 : ℝ) ≠ 0 ∧ IsPointedStrongUnit (principalPoint (-1 : ℝ)) :=
  ⟨principalPoint_ne_zero (by norm_num), isPointedStrongUnit_principalPoint (by norm_num)⟩

end PrincipalSubgroup

/-! ### Infinitary Algebraic Completeness -/

section InfinitaryCompleteness

universe u

/-- **Infinitary Algebraic Completeness**: a formula `φ` is valid in all bounded real-valued
Kripke models if and only if it is infinitarily derivable (`InfinitaryDerivable φ`). -/
theorem completeness (φ : PointedModalFormula) :
    KripkeValid.{u} φ ↔ InfinitaryDerivable.{u} φ := by
  constructor
  · intro hK
    by_contra hnot
    rw [infinitaryDerivable_iff] at hnot
    push Not at hnot
    obtain ⟨n, k, hnk⟩ := hnot
    rw [varietyValid_iff] at hnk
    push Not at hnk
    obtain ⟨A, _, _, _, box, p, _, hp, e, heval⟩ := hnk
    simp only [PointedModalFormula.evalAlg_sub, PointedModalFormula.evalAlg_nsmul,
      PointedModalFormula.evalAlg_inf, PointedModalFormula.evalAlg_zero,
      PointedModalFormula.evalAlg_point] at heval
    let B := AddSubgroup.principalLatticeIdeal p
    let boxB := principalBox box p hp
    let pB := principalPoint p
    have hpB : pB ≤ 0 := principalPoint_nonpos hp
    have hpB_unit : IsPointedStrongUnit pB := isPointedStrongUnit_principalPoint hp
    let eHat : ℕ → B := fun i ↦
      ⟨(PointedModalFormula.truncVar i k).evalAlg box p e,
        evalAlg_truncVar_mem_principalLatticeIdeal box hp e i k⟩
    let a : B := φ.evalAlg boxB pB eHat ⊓ 0
    have ha_coe : (a : A) = (φ.substTrunc k).evalAlg box p e ⊓ 0 := by
      change ((φ.evalAlg boxB pB eHat ⊓ 0 : B) : A) = _
      rw [coe_inf_principalLatticeIdeal, ZeroMemClass.coe_zero,
        coe_evalAlg_principalLatticeIdeal, PointedModalFormula.substTrunc_def,
        PointedModalFormula.evalAlg_subst]
    have ha_not_pos : ¬ 0 ≤ n • a - pB := by
      intro hle
      have hle' : ((0 : B) : A) ≤ ((n • a - pB : B) : A) := hle
      rw [ZeroMemClass.coe_zero, AddSubgroup.coe_sub, AddSubgroup.coe_nsmul,
        coe_principalPoint, ha_coe] at hle'
      exact heval hle'
    have ha_not_inf : ¬ IsInfinitesimal pB a := by
      rw [isInfinitesimal_iff_neg hpB inf_le_right]
      exact fun h ↦ ha_not_pos (h n)
    have ha_not_rad : a ∉ radical B := by
      rwa [mem_radical_iff_isInfinitesimal hpB_unit a]
    rw [mem_radical_iff] at ha_not_rad
    push Not at ha_not_rad
    obtain ⟨M, hM, haM⟩ := ha_not_rad
    obtain ⟨u, hker⟩ :=
      (isMaximalLatticeIdeal_iff_exists_pointedHom_real hpB hpB_unit).mp hM
    have hua_ne : u a ≠ 0 := fun h0 ↦ haM (hker ▸ AddMonoidHom.mem_ker.mpr h0)
    have ha_nonpos : a ≤ 0 := inf_le_right
    have hua_le : u a ≤ 0 := by simpa only [map_zero] using OrderHomClass.mono u ha_nonpos
    have hua_lt : u a < 0 := lt_of_le_of_ne hua_le hua_ne
    have hmin_lt : u (φ.evalAlg boxB pB eHat) ⊓ 0 < 0 := by
      simpa only [a, map_inf, map_zero] using hua_lt
    have hu_phi_lt : u (φ.evalAlg boxB pB eHat) < 0 :=
      (inf_lt_iff.mp hmin_lt).resolve_right (by simp)
    have hM_lt :
        (canonicalModel B boxB pB hpB hpB_unit u.point_ne_zero eHat).eval φ u < 0 := by
      rw [truth_lemma boxB hpB hpB_unit eHat u φ]
      exact hu_phi_lt
    have hsat :=
      (kripkeValid_iff φ).mp hK (canonicalModel B boxB pB hpB hpB_unit u.point_ne_zero eHat) u
    exact hM_lt.not_ge ((BoundedKripkeModel.satisfies_iff _ _ _).mp hsat)
  · intro hDeriv
    by_contra hnot
    rw [kripkeValid_iff] at hnot
    push Not at hnot
    obtain ⟨M, u, hMu⟩ := hnot
    rw [BoundedKripkeModel.satisfies_iff, not_le] at hMu
    obtain ⟨k, hk⟩ := M.exists_nat_eval_substTrunc_eq φ
    have hMu_k : M.eval (φ.substTrunc k) u < 0 := (hk u).symm ▸ hMu
    classical
    have hmem : ∀ i : ℕ, ∃ n : ℕ, ∀ w : M.W, |M.val w i| ≤ n • (1 : ℝ) := fun i ↦ by
      obtain ⟨r, _, hr⟩ := M.bounded i
      obtain ⟨n, hn⟩ := exists_nat_ge r
      refine ⟨n, fun w ↦ ?_⟩
      rw [nsmul_eq_mul, mul_one]
      exact (abs_le.mpr (hr w)).trans hn
    let e : ℕ → ComplexAlgebra M.toKripkeFrame := fun i ↦
      ⟨fun w ↦ M.val w i, (hmem i).choose, (hmem i).choose_spec⟩
    have he : ∀ i (w : M.W), (e i : M.W → ℝ) w = M.val w i := fun _ _ ↦ rfl
    let f : ComplexAlgebra M.toKripkeFrame :=
      (φ.substTrunc k).evalAlg (complexBox M.toKripkeFrame) (complexPoint M.toKripkeFrame) e
    have hfu : (f : M.W → ℝ) u < 0 := by
      rw [← BoundedKripkeModel.eval_eq_coe_evalAlg_complexAlgebra M he (φ.substTrunc k) u]
      exact hMu_k
    let ev_u : PointedLatticeAddMonoidHom (ComplexAlgebra M.toKripkeFrame) ℝ
        (complexPoint M.toKripkeFrame) (-1) :=
      ⟨AddSubgroup.boundedPiProj (fun _ : M.W ↦ (1 : ℝ)) u, coe_complexPoint M.toKripkeFrame u⟩
    have hmax : AddSubgroup.IsMaximalLatticeIdeal (ComplexAlgebra M.toKripkeFrame)
        (ev_u : ComplexAlgebra M.toKripkeFrame →+ ℝ).ker :=
      PointedLatticeAddMonoidHom.isMaximalLatticeIdeal_ker ev_u
    let g : ComplexAlgebra M.toKripkeFrame := f ⊓ 0
    have hev_g : ev_u g = (f : M.W → ℝ) u := by
      change ((f ⊓ 0 : ComplexAlgebra M.toKripkeFrame) : M.W → ℝ) u = (f : M.W → ℝ) u
      rw [AddSubgroup.coe_inf_boundedPi, Pi.inf_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
      exact inf_eq_left.mpr hfu.le
    have hg_not_ker : g ∉ (ev_u : ComplexAlgebra M.toKripkeFrame →+ ℝ).ker := by
      rw [AddMonoidHom.mem_ker]
      change ev_u g ≠ 0
      rw [hev_g]
      exact hfu.ne
    have hg_not_rad : g ∉ radical (ComplexAlgebra M.toKripkeFrame) := fun hrad ↦
      hg_not_ker (mem_radical_iff.mp hrad _ hmax)
    have hg_not_inf : ¬ IsInfinitesimal (complexPoint M.toKripkeFrame) g := by
      rwa [← mem_radical_iff_isInfinitesimal
        (isPointedStrongUnit_complexPoint M.toKripkeFrame) g]
    have hinf_iff := isInfinitesimal_iff_neg (complexPoint_nonpos M.toKripkeFrame)
      (inf_le_right : g ≤ 0)
    rw [hinf_iff] at hg_not_inf
    push Not at hg_not_inf
    obtain ⟨n, hn⟩ := hg_not_inf
    have hV := ((infinitaryDerivable_iff φ).mp hDeriv n k)
    rw [varietyValid_iff] at hV
    have halg := hV (ComplexAlgebra M.toKripkeFrame) (complexBox M.toKripkeFrame)
      (complexPoint M.toKripkeFrame) (complexPoint_nonpos M.toKripkeFrame) e
    simp only [PointedModalFormula.evalAlg_sub, PointedModalFormula.evalAlg_nsmul,
      PointedModalFormula.evalAlg_inf, PointedModalFormula.evalAlg_zero,
      PointedModalFormula.evalAlg_point] at halg
    exact hn halg

/-- Non-trivial validity witness: `□(x + x) - (□x + □x)` is both infinitarily derivable and
Kripke valid. -/
theorem infinitaryDerivable_and_kripkeValid_box_add_self :
    let φ := PointedModalFormula.sub (.box (.add (.var 0) (.var 0)))
      (.add (.box (.var 0)) (.box (.var 0)))
    InfinitaryDerivable.{u} φ ∧ KripkeValid.{u} φ := by
  intro φ
  have hderiv : InfinitaryDerivable.{u} φ := by
    rw [infinitaryDerivable_iff]
    intro n k
    rw [varietyValid_iff]
    intro A _ _ _ box p _ hp e
    simp only [φ, PointedModalFormula.substTrunc_def, PointedModalFormula.evalAlg_subst,
      PointedModalFormula.evalAlg_sub, PointedModalFormula.evalAlg_nsmul,
      PointedModalFormula.evalAlg_inf, PointedModalFormula.evalAlg_box,
      PointedModalFormula.evalAlg_add, PointedModalFormula.evalAlg_zero,
      PointedModalFormula.evalAlg_point, IsModalAbelianLGroup.box_add_self, sub_self,
      inf_idem, nsmul_zero, zero_sub, Left.nonneg_neg_iff]
    exact hp
  exact ⟨hderiv, (completeness.{u} φ).mpr hderiv⟩

/-- Non-validity witness: the atomic formula `var 0` is neither Kripke valid nor infinitarily
derivable. -/
theorem not_kripkeValid_var_zero :
    ¬ KripkeValid.{u} (.var 0) ∧ ¬ InfinitaryDerivable.{u} (.var 0) := by
  have hnot : ¬ KripkeValid.{u} (.var 0) := by
    rw [kripkeValid_iff]
    intro hK
    let M : BoundedKripkeModel.{u} :=
      { W := PUnit
        nonempty := ⟨PUnit.unit⟩
        rel := fun _ _ ↦ False
        val := fun _ _ ↦ -1
        bounded := fun _ ↦ ⟨1, zero_lt_one, fun _ ↦ ⟨le_rfl, by norm_num⟩⟩ }
    have hsat := (BoundedKripkeModel.satisfies_iff M PUnit.unit (.var 0)).mp (hK M PUnit.unit)
    rw [BoundedKripkeModel.eval_var] at hsat
    norm_num [M] at hsat
  exact ⟨hnot, fun hd ↦ hnot ((completeness.{u} (.var 0)).mpr hd)⟩

end InfinitaryCompleteness

/-! ### Interval `[p, 0]` Invariance -/

namespace IsPointedModalAbelianLGroup

/-- In any negatively pointed modal Abelian $\ell$-group `(A, box, p)` (`p ≤ 0`), the interval
`Set.Icc p 0` is closed under `box`. -/
theorem box_mem_Icc_point_zero {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]
    {box : A → A} {p : A} [IsPointedModalAbelianLGroup box p] (hp : p ≤ 0) {x : A}
    (hx : x ∈ Set.Icc p 0) : box x ∈ Set.Icc p 0 :=
  ⟨(point_le_box_point hp).trans (IsModalAbelianLGroup.box_mono hx.1),
    (IsModalAbelianLGroup.box_mono hx.2).trans_eq IsModalAbelianLGroup.box_zero⟩

end IsPointedModalAbelianLGroup

end Papers.arxiv_2606_31882
