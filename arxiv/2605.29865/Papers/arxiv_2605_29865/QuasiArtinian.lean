module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calvin Tcheka, Guy R. Biyogmam, Bell Bogmis
   N. G, Batkam Mbatchou V. Jacky III, "Descending Chain Conditions on Leibniz Algebras",
   arXiv:2605.29865, https://arxiv.org/abs/2605.29865. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_29865/README.md.
-/

public import Papers.arxiv_2605_29865.Defs
public import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Rat.Lemmas

/-!
# Quasi-Artinian Leibniz Algebras and Chain Characterizations (Section 3)

Formalization of Remark 2.2(2) (strictness of `min-◁_{E U} ⊊ min-◁ U`), Proposition 3.3,
Proposition 3.4(1) and (2) (proving `isSolvable_of_isHypercentral_of_isQuasiArtinian`
unconditionally alongside `isSolvable_of_isQuasiArtinian_of_iInf_derivedSeries_eq_bot`),
Corollary 3.5, Theorem 3.6 (for arbitrary commutative base rings as well as fields of
characteristic `≠ 2`), and Proposition 3.8 from Tcheka, Biyogmam, Bogmis, and Mbatchou,
*Descending Chain Conditions on Leibniz Algebras* (`arXiv:2605.29865`).
-/

public section

namespace Papers.arxiv_2605_29865

open LeftLeibnizAlgebra LeftLeibnizIdeal

universe u v w

/-! ### Remark 2.2(2): Strictness Witness for `min-◁_{E U} ⊊ min-◁ U` -/

section Remark22Strictness

/-- Underlying type of the infinite-dimensional `ℚ`-Leibniz algebra separating `min-◁_{E U}`
from `min-◁ U` (Remark 2.2(2)): finitely supported `ℚ`-valued functions on `Option ℕ`, where
`none` indexes the central generator `z` and `some i` indexes `a_i` (`i ∈ ℕ`). -/
structure Remark22Witness : Type where
  /-- Underlying finitely supported function on `Option ℕ`. -/
  toFinsupp : Option ℕ →₀ ℚ

private theorem r22_ext {x y : Remark22Witness}
    (h : ∀ k : Option ℕ, x.toFinsupp k = y.toFinsupp k) : x = y :=
  congrArg Remark22Witness.mk (Finsupp.ext h)

noncomputable instance : Zero Remark22Witness := ⟨⟨0⟩⟩
noncomputable instance : Add Remark22Witness := ⟨fun x y => ⟨x.toFinsupp + y.toFinsupp⟩⟩
noncomputable instance : Neg Remark22Witness := ⟨fun x => ⟨-x.toFinsupp⟩⟩
noncomputable instance : Sub Remark22Witness := ⟨fun x y => ⟨x.toFinsupp - y.toFinsupp⟩⟩
noncomputable instance : SMul ℕ Remark22Witness := ⟨fun n x => ⟨n • x.toFinsupp⟩⟩
noncomputable instance : SMul ℤ Remark22Witness := ⟨fun n x => ⟨n • x.toFinsupp⟩⟩
noncomputable instance : SMul ℚ Remark22Witness := ⟨fun r x => ⟨r • x.toFinsupp⟩⟩

noncomputable instance : AddCommGroup Remark22Witness where
  add_assoc _ _ _ := congrArg Remark22Witness.mk (add_assoc _ _ _)
  zero_add _ := congrArg Remark22Witness.mk (zero_add _)
  add_zero _ := congrArg Remark22Witness.mk (add_zero _)
  nsmul n a := n • a
  nsmul_zero _ := congrArg Remark22Witness.mk (zero_nsmul _)
  nsmul_succ _ _ := congrArg Remark22Witness.mk (succ_nsmul _ _)
  zsmul n a := n • a
  zsmul_zero' _ := congrArg Remark22Witness.mk (zero_zsmul _)
  zsmul_succ' n a := congrArg Remark22Witness.mk (SubNegMonoid.zsmul_succ' n a.toFinsupp)
  zsmul_neg' n a := congrArg Remark22Witness.mk (SubNegMonoid.zsmul_neg' n a.toFinsupp)
  neg_add_cancel _ := congrArg Remark22Witness.mk (neg_add_cancel _)
  add_comm _ _ := congrArg Remark22Witness.mk (add_comm _ _)
  sub_eq_add_neg _ _ := congrArg Remark22Witness.mk (sub_eq_add_neg _ _)

noncomputable instance : Module ℚ Remark22Witness where
  one_smul _ := congrArg Remark22Witness.mk (one_smul _ _)
  mul_smul _ _ _ := congrArg Remark22Witness.mk (mul_smul _ _ _)
  smul_zero _ := congrArg Remark22Witness.mk (smul_zero _)
  smul_add _ _ _ := congrArg Remark22Witness.mk (smul_add _ _ _)
  add_smul _ _ _ := congrArg Remark22Witness.mk (add_smul _ _ _)
  zero_smul _ := congrArg Remark22Witness.mk (zero_smul _ _)

@[simp] private theorem r22_zero_toFinsupp : (0 : Remark22Witness).toFinsupp = 0 := rfl
@[simp] private theorem r22_add_toFinsupp (x y : Remark22Witness) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl
@[simp] private theorem r22_smul_toFinsupp (r : ℚ) (x : Remark22Witness) :
    (r • x).toFinsupp = r • x.toFinsupp := rfl

/-- The central basis vector `z` of `Remark22Witness`. -/
@[expose] noncomputable def remark22Z : Remark22Witness :=
  ⟨Finsupp.single none 1⟩

/-- The `i`-th basis vector `a_i` of `Remark22Witness`, satisfying `⁅a_i, a_i⁆ = z`. -/
@[expose] noncomputable def remark22A (i : ℕ) : Remark22Witness :=
  ⟨Finsupp.single (some i) 1⟩

private def r22Term (x y : Remark22Witness) : Option ℕ → ℚ
  | none => 0
  | some i => x.toFinsupp (some i) * y.toFinsupp (some i)

private noncomputable def r22Inner (x y : Remark22Witness) : ℚ :=
  ∑ k ∈ x.toFinsupp.support, r22Term x y k

private theorem r22Inner_def (x y : Remark22Witness) :
    r22Inner x y = ∑ k ∈ x.toFinsupp.support, r22Term x y k :=
  rfl

private theorem r22Inner_eq_sum_of_subset {x y : Remark22Witness} {s : Finset (Option ℕ)}
    (hs : x.toFinsupp.support ⊆ s) :
    r22Inner x y = ∑ k ∈ s, r22Term x y k := by
  rw [r22Inner_def]
  refine Finset.sum_subset hs fun k _ hk => ?_
  have hxk : x.toFinsupp k = 0 := Finsupp.notMem_support_iff.mp hk
  cases k with
  | none => rfl
  | some i => simp [r22Term, hxk]

private theorem r22Inner_add_left (x₁ x₂ y : Remark22Witness) :
    r22Inner (x₁ + x₂) y = r22Inner x₁ y + r22Inner x₂ y := by
  classical
  let s : Finset (Option ℕ) := x₁.toFinsupp.support ∪ x₂.toFinsupp.support
  have hs12 : (x₁ + x₂).toFinsupp.support ⊆ s :=
    Finset.Subset.trans Finsupp.support_add Finset.Subset.rfl
  rw [r22Inner_eq_sum_of_subset hs12,
    r22Inner_eq_sum_of_subset Finset.subset_union_left,
    r22Inner_eq_sum_of_subset Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases k with
  | none => simp [r22Term]
  | some i => simp [r22Term, add_mul]

private theorem r22Inner_add_right (x y₁ y₂ : Remark22Witness) :
    r22Inner x (y₁ + y₂) = r22Inner x y₁ + r22Inner x y₂ := by
  rw [r22Inner_def, r22Inner_def, r22Inner_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases k with
  | none => simp [r22Term]
  | some i => simp [r22Term, mul_add]

private theorem r22Inner_smul_left (r : ℚ) (x y : Remark22Witness) :
    r22Inner (r • x) y = r * r22Inner x y := by
  have hs : (r • x).toFinsupp.support ⊆ x.toFinsupp.support := Finsupp.support_smul
  rw [r22Inner_eq_sum_of_subset hs, r22Inner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases k with
  | none => simp [r22Term]
  | some i => simp [r22Term, mul_assoc]

private theorem r22Inner_smul_right (r : ℚ) (x y : Remark22Witness) :
    r22Inner x (r • y) = r * r22Inner x y := by
  rw [r22Inner_def, r22Inner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases k with
  | none => simp [r22Term]
  | some i =>
    simp only [r22Term, r22_smul_toFinsupp, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm]

private theorem r22Inner_z_left (y : Remark22Witness) : r22Inner remark22Z y = 0 := by
  rw [r22Inner_def, remark22Z]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hnone : k = none := Finset.mem_singleton.mp (Finsupp.support_single_subset hk)
  subst hnone
  rfl

private theorem r22Inner_z_right (x : Remark22Witness) : r22Inner x remark22Z = 0 := by
  rw [r22Inner_def, remark22Z]
  refine Finset.sum_eq_zero fun k _ => ?_
  cases k with
  | none => rfl
  | some i => simp [r22Term]

/-- Bilinear bracket coefficient on `Remark22Witness`. -/
noncomputable def r22BracketCoeff (x y : Remark22Witness) : ℚ :=
  r22Inner x y

noncomputable instance : Bracket Remark22Witness Remark22Witness where
  bracket x y := r22BracketCoeff x y • remark22Z

private theorem r22_bracket_def (x y : Remark22Witness) :
    ⁅x, y⁆ = r22Inner x y • remark22Z :=
  rfl

private theorem r22_z_bracket (y : Remark22Witness) : ⁅remark22Z, y⁆ = 0 := by
  rw [r22_bracket_def, r22Inner_z_left, zero_smul]

private theorem r22_bracket_z (x : Remark22Witness) : ⁅x, remark22Z⁆ = 0 := by
  rw [r22_bracket_def, r22Inner_z_right, zero_smul]

noncomputable instance : LeftLeibnizRing Remark22Witness where
  add_lie x₁ x₂ y := by
    simp only [r22_bracket_def, r22Inner_add_left, add_smul]
  lie_add x y₁ y₂ := by
    simp only [r22_bracket_def, r22Inner_add_right, add_smul]
  leibniz_lie x y z := by
    have h1 : ⁅x, ⁅y, z⁆⁆ = 0 := by
      rw [r22_bracket_def y z, r22_bracket_def, r22Inner_smul_right,
        r22Inner_z_right, mul_zero, zero_smul]
    have h2 : ⁅⁅x, y⁆, z⁆ = 0 := by
      rw [r22_bracket_def x y, r22_bracket_def, r22Inner_smul_left,
        r22Inner_z_left, mul_zero, zero_smul]
    have h3 : ⁅y, ⁅x, z⁆⁆ = 0 := by
      rw [r22_bracket_def x z, r22_bracket_def, r22Inner_smul_right,
        r22Inner_z_right, mul_zero, zero_smul]
    rw [h1, h2, h3, add_zero]

noncomputable instance : LeftLeibnizAlgebra ℚ Remark22Witness where
  smul_lie r x y := by
    simp only [r22_bracket_def, r22Inner_smul_left, mul_smul]
  lie_smul r x y := by
    simp only [r22_bracket_def, r22Inner_smul_right, mul_smul]

private theorem r22Z_ne_zero : remark22Z ≠ 0 := by
  intro h
  have h0 : remark22Z.toFinsupp none = 0 := by rw [h]; rfl
  simp [remark22Z] at h0

private theorem r22_eq_smul_z_of_mem_abelian {I : LeftLeibnizIdeal ℚ Remark22Witness}
    (hab : IsAbelian ℚ I) {x : Remark22Witness} (hx : x ∈ I) :
    x = x.toFinsupp none • remark22Z := by
  have hbr0 : ⁅(⟨x, hx⟩ : I), (⟨x, hx⟩ : I)⁆ = 0 :=
    isAbelian_iff_bracket_eq_zero.mp hab ⟨x, hx⟩ ⟨x, hx⟩
  have hxx : ⁅x, x⁆ = 0 := congrArg Subtype.val hbr0
  rw [r22_bracket_def] at hxx
  have hinner0 : r22Inner x x = 0 :=
    (smul_eq_zero.mp hxx).resolve_right r22Z_ne_zero
  have hnonneg : ∀ k ∈ x.toFinsupp.support, 0 ≤ r22Term x x k := by
    intro k _
    cases k with
    | none => exact le_rfl
    | some i => exact mul_self_nonneg _
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hinner0
  apply r22_ext
  intro k
  cases k with
  | none => simp [remark22Z]
  | some i =>
    have hsi : x.toFinsupp (some i) = 0 := by
      by_cases hmem : some i ∈ x.toFinsupp.support
      · exact mul_self_eq_zero.mp (hall0 (some i) hmem)
      · exact Finsupp.notMem_support_iff.mp hmem
    simp [remark22Z, hsi]

private noncomputable def r22CenterIdeal : LeftLeibnizIdeal ℚ Remark22Witness where
  toSubmodule := Submodule.span ℚ {remark22Z}
  lie_mem_left' := fun {x _} hx => by
    rcases Submodule.mem_span_singleton.mp hx with ⟨r, rfl⟩
    rw [LeftLeibnizAlgebra.smul_lie, r22_z_bracket, smul_zero]
    exact Submodule.zero_mem _
  lie_mem_right' := fun {_ y} hy => by
    rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
    rw [LeftLeibnizAlgebra.lie_smul, r22_bracket_z, smul_zero]
    exact Submodule.zero_mem _

private theorem r22_abelian_ideal_eq_bot_or_center {I : LeftLeibnizIdeal ℚ Remark22Witness}
    (hab : IsAbelian ℚ I) :
    I = ⊥ ∨ I = r22CenterIdeal := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    have hne : ∃ x ∈ I, x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hbot
      ext x
      exact ⟨fun hx => hall x hx, fun hx => by rw [mem_bot.mp hx]; exact zero_mem I⟩
    rcases hne with ⟨x, hx, hx0⟩
    have hxeq := r22_eq_smul_z_of_mem_abelian hab hx
    have hc0 : x.toFinsupp none ≠ 0 := by
      intro hc
      apply hx0
      rw [hxeq, hc, zero_smul]
    have hzI : remark22Z ∈ I := by
      have hsm : (x.toFinsupp none)⁻¹ • x ∈ I := SMulMemClass.smul_mem _ hx
      nth_rw 2 [hxeq] at hsm
      rw [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hsm
      exact hsm
    apply le_antisymm
    · intro y hy
      rw [r22_eq_smul_z_of_mem_abelian hab hy]
      exact Submodule.mem_span_singleton.mpr ⟨y.toFinsupp none, rfl⟩
    · intro y hy
      rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
      exact SMulMemClass.smul_mem r hzI

/-- `Remark22Witness` satisfies the minimal condition on abelian two-sided ideals
(`min-◁ U`, Remark 2.2(2)). -/
theorem isMinAbelian_remark22Witness : IsMinAbelian ℚ Remark22Witness := by
  rw [isMinAbelian_iff_antitone_terminates]
  intro I hI hab
  by_cases hex : ∃ m : ℕ, I m = ⊥
  · rcases hex with ⟨m, hm⟩
    refine ⟨m, fun n hmn => ?_⟩
    have hle : I n ≤ ⊥ := hm ▸ hI hmn
    rw [hm, le_bot_iff.mp hle]
  · push Not at hex
    have hall : ∀ n : ℕ, I n = r22CenterIdeal := fun n =>
      (r22_abelian_ideal_eq_bot_or_center (hab n)).resolve_left (hex n)
    refine ⟨0, fun n _ => ?_⟩
    rw [hall n, hall 0]

private noncomputable def r22TailIdeal (k : ℕ) : LeftLeibnizIdeal ℚ Remark22Witness where
  toSubmodule :=
    { carrier := {x : Remark22Witness | ∀ i : ℕ, i < k → x.toFinsupp (some i) = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun hx hy i hi => by
        simp [hx i hi, hy i hi]
      smul_mem' := fun r x hx i hi => by
        simp [hx i hi] }
  lie_mem_left' := fun {_ _} _ i _ => by
    rw [r22_bracket_def]
    simp [remark22Z]
  lie_mem_right' := fun {_ _} _ i _ => by
    rw [r22_bracket_def]
    simp [remark22Z]

private theorem r22TailIdeal_solvable (k : ℕ) : IsSolvable ℚ (r22TailIdeal k) := by
  rw [isSolvable_def]
  refine ⟨2, eq_bot_iff.mpr fun w hw => ?_⟩
  obtain ⟨w₀, hw₀⟩ := w
  have hwL : w₀ ∈ derivedSeries ℚ Remark22Witness 2 :=
    derivedSeries_subalgebra_le (r22TailIdeal k).toLeftLeibnizSubalgebra 2 ⟨⟨w₀, hw₀⟩, hw, rfl⟩
  have hzero : w₀ = 0 := by
    clear hw hw₀
    rw [derivedSeries_succ, idealBracket_def] at hwL
    induction hwL using idealSpan_induction with
    | mem _ ha =>
      rcases ha with ⟨a, ha, b, _, rfl⟩
      rw [derivedSeries_succ, idealBracket_def] at ha
      have ha_sp : a ∈ Submodule.span ℚ {remark22Z} := by
        induction ha using idealSpan_induction with
        | mem _ h0 =>
          rcases h0 with ⟨u, _, v, _, rfl⟩
          exact Submodule.mem_span_singleton.mpr ⟨r22Inner u v, rfl⟩
        | zero => exact Submodule.zero_mem _
        | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
        | smul r _ _ h1 => exact Submodule.smul_mem _ r h1
        | lie_left _ _ _ h1 =>
          rcases Submodule.mem_span_singleton.mp h1 with ⟨r, rfl⟩
          rw [LeftLeibnizAlgebra.smul_lie, r22_z_bracket, smul_zero]
          exact Submodule.zero_mem _
        | lie_right _ _ _ h1 =>
          rcases Submodule.mem_span_singleton.mp h1 with ⟨r, rfl⟩
          rw [LeftLeibnizAlgebra.lie_smul, r22_bracket_z, smul_zero]
          exact Submodule.zero_mem _
      rcases Submodule.mem_span_singleton.mp ha_sp with ⟨r, rfl⟩
      rw [LeftLeibnizAlgebra.smul_lie, r22_z_bracket, smul_zero]
    | zero => rfl
    | add _ _ _ _ h1 h2 => rw [h1, h2, add_zero]
    | smul r _ _ h1 => rw [h1, smul_zero]
    | lie_left _ y _ h1 => rw [h1, LeftLeibnizRing.zero_lie]
    | lie_right x _ _ h1 => rw [h1, LeftLeibnizRing.lie_zero]
  exact Subtype.ext hzero

/-- `Remark22Witness` does NOT satisfy the minimal condition on solvable two-sided ideals
(`min-◁_{E U}`, Remark 2.2(2)), proving strictness `min-◁_{E U} ⊊ min-◁ U`. -/
theorem not_isMinSolvable_remark22Witness : ¬ IsMinSolvable ℚ Remark22Witness := by
  rw [isMinSolvable_iff_antitone_terminates]
  push Not
  refine ⟨r22TailIdeal, ?_, r22TailIdeal_solvable, fun m => ⟨m + 1, Nat.le_succ m, ?_⟩⟩
  · intro a b hab x hx i hi
    exact hx i (lt_of_lt_of_le hi hab)
  · intro heq
    have hmem_m : remark22A m ∈ r22TailIdeal m := by
      intro i hi
      simp only [remark22A]
      rw [Finsupp.single_eq_of_ne]
      exact (Option.some_injective ℕ).ne (Nat.ne_of_lt hi)
    rw [← heq] at hmem_m
    have h1 := hmem_m m (Nat.lt_succ_self m)
    simp [remark22A] at h1

/-- Remark 2.2(2) strictness witness: `min-◁_{E U} ⊊ min-◁ U`. -/
theorem remark22_strictness :
    IsMinAbelian ℚ Remark22Witness ∧ ¬ IsMinSolvable ℚ Remark22Witness :=
  ⟨isMinAbelian_remark22Witness, not_isMinSolvable_remark22Witness⟩

end Remark22Strictness

/-! ### Proposition 3.3: Characterization via Solvable Quotient and Ideal-Bracket DCC -/

section Proposition33

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

private theorem wellFoundedLT_range_iff_antitone_terminates {α β : Type*} [PartialOrder β]
    (f : α → β) :
    WellFoundedLT (Set.range f) ↔
      ∀ H : ℕ → α, Antitone (fun n => f (H n)) →
        ∃ m : ℕ, ∀ n : ℕ, m ≤ n → f (H n) = f (H m) := by
  constructor
  · intro hwf H hanti
    let g : ℕ → Set.range f := fun n => ⟨f (H n), H n, rfl⟩
    have hg : Antitone g := fun a b hab => hanti hab
    have hne : (Set.range g).Nonempty := ⟨g 0, 0, rfl⟩
    rcases hwf.min_mem (Set.range g) hne with ⟨m, hm⟩
    refine ⟨m, fun n hmn => ?_⟩
    have hle : g n ≤ g m := hg hmn
    have hnlt : ¬ g n < g m := by
      have hmin := hwf.not_lt_min (Set.range g) ⟨n, rfl⟩
      rwa [← hm] at hmin
    exact congrArg Subtype.val (eq_of_le_of_not_lt hle hnlt)
  · intro hterm
    refine ⟨fun a => ?_⟩
    by_contra hna
    have hstep : ∀ x : Set.range f,
        ¬ Acc (· < ·) x → ∃ y : Set.range f, y < x ∧ ¬ Acc (· < ·) y := by
      intro x hx
      by_contra hall
      push Not at hall
      exact hx ⟨x, fun y hy => hall y hy⟩
    let P : Type _ := {x : Set.range f // ¬ Acc (· < ·) x}
    let step : P → P := fun p =>
      ⟨Classical.choose (hstep p.1 p.2), (Classical.choose_spec (hstep p.1 p.2)).2⟩
    let seq : ℕ → P := Nat.rec ⟨a, hna⟩ (fun _ prev => step prev)
    let H : ℕ → α := fun n => Classical.choose (seq n).1.2
    have hH : ∀ n : ℕ, f (H n) = (seq n).1.1 := fun n =>
      Classical.choose_spec (seq n).1.2
    have hanti : Antitone (fun n => f (H n)) := by
      intro i j hij
      dsimp only
      rw [hH i, hH j]
      induction hij with
      | refl => exact le_rfl
      | @step m _ ih =>
        exact le_trans (le_of_lt (Classical.choose_spec (hstep (seq m).1 (seq m).2)).1) ih
    rcases hterm H hanti with ⟨m, hm⟩
    have hlt : (seq (m + 1)).1 < (seq m).1 :=
      (Classical.choose_spec (hstep (seq m).1 (seq m).2)).1
    have heq : f (H (m + 1)) = f (H m) := hm (m + 1) (Nat.le_succ m)
    rw [hH (m + 1), hH m] at heq
    exact ne_of_lt hlt (Subtype.ext heq)

private theorem idealBracket_right_self_le (H I : LeftLeibnizIdeal R L) :
    idealBracket H (idealBracket I I) ≤
      idealBracket (idealBracket H I) I ⊔ idealBracket I (idealBracket H I) := by
  let K : LeftLeibnizIdeal R L :=
    idealBracket (idealBracket H I) I ⊔ idealBracket I (idealBracket H I)
  rw [idealBracket_def]
  apply idealSpan_le.mpr
  rintro _ ⟨x, hxH, w, hwII, rfl⟩
  rw [← mem_toSubmodule, idealBracket_self_toSubmodule] at hwII
  induction hwII using Submodule.span_induction with
  | mem _ ha =>
    rcases ha with ⟨y, hyI, z, hzI, rfl⟩
    rw [LeftLeibnizRing.leibniz_lie]
    exact add_mem
      ((le_sup_left : idealBracket (idealBracket H I) I ≤ K)
        (lie_mem_idealBracket (lie_mem_idealBracket hxH hyI) hzI))
      ((le_sup_right : idealBracket I (idealBracket H I) ≤ K)
        (lie_mem_idealBracket hyI (lie_mem_idealBracket hxH hzI)))
  | zero => rw [LeftLeibnizRing.lie_zero]; exact zero_mem K
  | add _ _ _ _ h1 h2 => rw [LeftLeibnizRing.lie_add]; exact add_mem h1 h2
  | smul r _ _ h1 => rw [LeftLeibnizAlgebra.lie_smul]; exact SMulMemClass.smul_mem r h1

private theorem idealBracket_left_self_le (I H : LeftLeibnizIdeal R L) :
    idealBracket (idealBracket I I) H ≤ idealBracket I (idealBracket I H) := by
  let K : LeftLeibnizIdeal R L := idealBracket I (idealBracket I H)
  rw [idealBracket_def]
  apply idealSpan_le.mpr
  rintro _ ⟨w, hwII, z, hzH, rfl⟩
  rw [← mem_toSubmodule, idealBracket_self_toSubmodule] at hwII
  induction hwII using Submodule.span_induction with
  | mem _ ha =>
    rcases ha with ⟨x, hxI, y, hyI, rfl⟩
    have hid : ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆ :=
      eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie x y z).symm
    rw [hid]
    exact sub_mem
      (lie_mem_idealBracket hxI (lie_mem_idealBracket hyI hzH))
      (lie_mem_idealBracket hyI (lie_mem_idealBracket hxI hzH))
  | zero => rw [LeftLeibnizRing.zero_lie]; exact zero_mem K
  | add _ _ _ _ h1 h2 => rw [LeftLeibnizRing.add_lie]; exact add_mem h1 h2
  | smul r _ _ h1 => rw [LeftLeibnizAlgebra.smul_lie]; exact SMulMemClass.smul_mem r h1

/-- Proposition 3.3: `L` is quasi-Artinian if and only if there exists a two-sided ideal `I`
such that `L ⧸ I` is solvable and the ranges `{[H, I] : H ◁ L}` and `{[I, H] : H ◁ L}`
satisfy the minimal condition (`WellFoundedLT`). -/
theorem isQuasiArtinian_iff_exists_solvable_quotient_and_wf :
    IsQuasiArtinian R L ↔
      ∃ I : LeftLeibnizIdeal R L,
        IsSolvable R (L ⧸ I) ∧
        WellFoundedLT (Set.range fun H : LeftLeibnizIdeal R L => idealBracket H I) ∧
        WellFoundedLT (Set.range fun H : LeftLeibnizIdeal R L => idealBracket I H) := by
  constructor
  · intro hQA
    let I : LeftLeibnizIdeal R L := ⨅ k : ℕ, derivedSeries R L k
    rcases (isQuasiArtinian_iff_exists_common R L).mp hQA (derivedSeries R L)
      derivedSeries_antitone with ⟨s, hs, _⟩
    have hs1_le : derivedSeries R L (s + 1) ≤ I :=
      le_iInf fun n => by
        rw [derivedSeries_succ]
        exact hs n
    have hs1_eq : derivedSeries R L (s + 1) = I :=
      le_antisymm hs1_le (iInf_le (derivedSeries R L) (s + 1))
    have hstab : ∀ k : ℕ, s + 1 ≤ k → derivedSeries R L k = I := fun k hk =>
      le_antisymm (hs1_eq ▸ derivedSeries_antitone hk) (iInf_le (derivedSeries R L) k)
    have hII : idealBracket I I = I := by
      calc
        idealBracket I I =
            idealBracket (derivedSeries R L (s + 1)) (derivedSeries R L (s + 1)) := by
          rw [hs1_eq]
        _ = derivedSeries R L (s + 2) := (derivedSeries_succ (s + 1)).symm
        _ = I := hstab (s + 2) (Nat.le_succ (s + 1))
    refine ⟨I, ?_, ?_, ?_⟩
    · rw [isSolvable_def]
      refine ⟨s + 1, ?_⟩
      rw [derivedSeries_quotient_eq_bot_iff]
      exact hs1_le
    · rw [wellFoundedLT_range_iff_antitone_terminates]
      intro H hanti
      rcases (isQuasiArtinian_iff_exists_common R L).mp hQA
        (fun n => idealBracket (H n) I) hanti with ⟨r, hrL, hrR⟩
      let m := max (s + 1) r
      have hm_eq : derivedSeries R L m = I := hstab m (le_max_left _ _)
      have hmr : derivedSeries R L m ≤ derivedSeries R L r :=
        derivedSeries_antitone (le_max_right _ _)
      refine ⟨r, fun n hrn => le_antisymm (hanti hrn) ?_⟩
      have h1 : idealBracket (idealBracket (H r) I) I ≤ idealBracket (H n) I := by
        have h' : idealBracket (idealBracket (H r) I) (derivedSeries R L m) ≤
            idealBracket (H n) I :=
          le_trans (idealBracket_mono le_rfl hmr) (hrR n)
        rwa [hm_eq] at h'
      have h2 : idealBracket I (idealBracket (H r) I) ≤ idealBracket (H n) I := by
        have h' : idealBracket (derivedSeries R L m) (idealBracket (H r) I) ≤
            idealBracket (H n) I :=
          le_trans (idealBracket_mono hmr le_rfl) (hrL n)
        rwa [hm_eq] at h'
      calc
        idealBracket (H r) I = idealBracket (H r) (idealBracket I I) := by rw [hII]
        _ ≤ idealBracket (idealBracket (H r) I) I ⊔ idealBracket I (idealBracket (H r) I) :=
          idealBracket_right_self_le R L (H r) I
        _ ≤ idealBracket (H n) I := sup_le h1 h2
    · rw [wellFoundedLT_range_iff_antitone_terminates]
      intro H hanti
      rcases (isQuasiArtinian_iff_exists_common R L).mp hQA
        (fun n => idealBracket I (H n)) hanti with ⟨r, hrL, _⟩
      let m := max (s + 1) r
      have hm_eq : derivedSeries R L m = I := hstab m (le_max_left _ _)
      have hmr : derivedSeries R L m ≤ derivedSeries R L r :=
        derivedSeries_antitone (le_max_right _ _)
      refine ⟨r, fun n hrn => le_antisymm (hanti hrn) ?_⟩
      have h1 : idealBracket I (idealBracket I (H r)) ≤ idealBracket I (H n) := by
        have h' : idealBracket (derivedSeries R L m) (idealBracket I (H r)) ≤
            idealBracket I (H n) :=
          le_trans (idealBracket_mono hmr le_rfl) (hrL n)
        rwa [hm_eq] at h'
      calc
        idealBracket I (H r) = idealBracket (idealBracket I I) (H r) := by rw [hII]
        _ ≤ idealBracket I (idealBracket I (H r)) := idealBracket_left_self_le R L I (H r)
        _ ≤ idealBracket I (H n) := h1
  · rintro ⟨I, hsol, hwfR, hwfL⟩
    rcases isSolvable_def.mp hsol with ⟨n₀, hn₀⟩
    rw [derivedSeries_quotient_eq_bot_iff] at hn₀
    rw [wellFoundedLT_range_iff_antitone_terminates] at hwfR hwfL
    rw [isQuasiArtinian_iff_exists_common]
    intro J hJ
    rcases hwfL J (fun a b hab => idealBracket_mono le_rfl (hJ hab)) with ⟨s₁, hs₁⟩
    rcases hwfR J (fun a b hab => idealBracket_mono (hJ hab) le_rfl) with ⟨s₂, hs₂⟩
    let m := max n₀ (max s₁ s₂)
    have hdm : derivedSeries R L m ≤ I :=
      le_trans (derivedSeries_antitone (le_max_left _ _)) hn₀
    refine ⟨m, fun k => ?_, fun k => ?_⟩
    · rcases le_total k m with hkm | hmk
      · exact le_trans (idealBracket_le_right _ _) (hJ hkm)
      · have hs₁m : s₁ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
        have hs₁k : s₁ ≤ k := le_trans hs₁m hmk
        calc
          idealBracket (derivedSeries R L m) (J m) ≤ idealBracket I (J m) :=
            idealBracket_mono hdm le_rfl
          _ = idealBracket I (J s₁) := hs₁ m hs₁m
          _ = idealBracket I (J k) := (hs₁ k hs₁k).symm
          _ ≤ J k := idealBracket_le_right _ _
    · rcases le_total k m with hkm | hmk
      · exact le_trans (idealBracket_le_left _ _) (hJ hkm)
      · have hs₂m : s₂ ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
        have hs₂k : s₂ ≤ k := le_trans hs₂m hmk
        calc
          idealBracket (J m) (derivedSeries R L m) ≤ idealBracket (J m) I :=
            idealBracket_mono le_rfl hdm
          _ = idealBracket (J s₂) I := hs₂ m hs₂m
          _ = idealBracket (J k) I := (hs₂ k hs₂k).symm
          _ ≤ J k := idealBracket_le_left _ _

end Proposition33

/-! ### Proposition 3.4(1), Proposition 3.4(2), and Corollary 3.5 -/

section Proposition34AndCorollary35

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Proposition 3.4(1): every solvable left Leibniz algebra is quasi-Artinian. -/
theorem isQuasiArtinian_of_isSolvable (hsol : IsSolvable R L) : IsQuasiArtinian R L := by
  rw [isQuasiArtinian_iff_exists_common]
  rcases isSolvable_def.mp hsol with ⟨m, hm⟩
  intro I _
  refine ⟨m, fun n => ?_, fun n => ?_⟩
  · rw [hm, bot_idealBracket]; exact bot_le
  · rw [hm, idealBracket_bot]; exact bot_le

private theorem subsingleton_of_isHypercentral_of_derivedIdeal_eq_top
    (G : Type v) [LeftLeibnizRing G] [LeftLeibnizAlgebra R G]
    (hHyp : IsHypercentral R G) (hDer : derivedIdeal R G = ⊤) : Subsingleton G := by
  by_contra hns
  have hnt : Nontrivial G := not_subsingleton_iff_nontrivial.mp hns
  have hcenter_ne : center R G ≠ ⊤ := by
    intro htop
    have hab : IsAbelian R G := by
      rw [isAbelian_iff_bracket_eq_zero]
      intro x y
      have hx : x ∈ center R G := htop ▸ LeftLeibnizIdeal.mem_top x
      exact (mem_center_iff.mp hx).1 y
    have hbot : derivedIdeal R G = ⊥ := by
      rw [← derivedSeries_one, ← isAbelian_def]
      exact hab
    rw [hDer] at hbot
    rcases @exists_pair_ne G hnt with ⟨a, b, hab'⟩
    have ha : a = 0 := LeftLeibnizIdeal.mem_bot.mp (hbot.symm ▸ LeftLeibnizIdeal.mem_top a)
    have hb : b = 0 := LeftLeibnizIdeal.mem_bot.mp (hbot.symm ▸ LeftLeibnizIdeal.mem_top b)
    exact hab' (ha.trans hb.symm)
  let S : Set Ordinal.{v} := {α : Ordinal.{v} | ¬ (upperCentralSeries R G α ≤ center R G)}
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hall : ∀ α : Ordinal.{v}, upperCentralSeries R G α ≤ center R G := by
      intro α
      by_contra hnot
      have hmem : α ∈ S := hnot
      rw [h_empty] at hmem
      exact hmem
    apply hcenter_ne
    rw [eq_top_iff, ← isHypercentral_def.mp hHyp, hypercenter_eq_iSup]
    exact iSup_le hall
  let wf : WellFounded (· < · : Ordinal.{v} → Ordinal.{v} → Prop) := wellFounded_lt
  let α₀ : Ordinal.{v} := wf.min S hS_ne
  have hα₀_mem : α₀ ∈ S := wf.min_mem S hS_ne
  have hα₀_min : ∀ β < α₀, upperCentralSeries R G β ≤ center R G := fun β hβ => by
    by_contra hnot
    exact wf.not_lt_min S hnot hβ
  rcases Ordinal.zero_or_succ_or_isSuccLimit α₀ with h0 | ⟨β, hβ_eq⟩ | hlim
  · apply hα₀_mem
    rw [h0, upperCentralSeries_zero]
    exact bot_le
  · have hβ_lt : β < α₀ := hβ_eq ▸ Order.lt_succ β
    rw [Order.succ_eq_add_one] at hβ_eq
    have hβ_le : upperCentralSeries R G β ≤ center R G := hα₀_min β hβ_lt
    apply hα₀_mem
    rw [← hβ_eq]
    intro x hx
    rw [mem_upperCentralSeries_add_one_iff] at hx
    let K : Submodule R G :=
      { carrier := {y : G | ⁅x, y⁆ = 0 ∧ ⁅y, x⁆ = 0}
        zero_mem' := ⟨LeftLeibnizRing.lie_zero x, LeftLeibnizRing.zero_lie x⟩
        add_mem' := fun ha hb =>
          ⟨by rw [LeftLeibnizRing.lie_add, ha.1, hb.1, add_zero],
            by rw [LeftLeibnizRing.add_lie, ha.2, hb.2, add_zero]⟩
        smul_mem' := fun r _ ha =>
          ⟨by rw [LeftLeibnizAlgebra.lie_smul, ha.1, smul_zero],
            by rw [LeftLeibnizAlgebra.smul_lie, ha.2, smul_zero]⟩ }
    have hbr_le : bracketSubmodule R G ⊤ ⊤ ≤ K := by
      rw [bracketSubmodule_le_iff]
      intro a _ b _
      have hxa : ⁅x, a⁆ ∈ center R G := hβ_le (hx.2 a)
      have hxb : ⁅x, b⁆ ∈ center R G := hβ_le (hx.2 b)
      have hax : ⁅a, x⁆ ∈ center R G := hβ_le (hx.1 a)
      have hbx : ⁅b, x⁆ ∈ center R G := hβ_le (hx.1 b)
      refine ⟨?_, ?_⟩
      · rw [LeftLeibnizRing.leibniz_lie,
          (mem_center_iff.mp hxa).1 b, (mem_center_iff.mp hxb).2 a, add_zero]
      · have hid : ⁅⁅a, b⁆, x⁆ = ⁅a, ⁅b, x⁆⁆ - ⁅b, ⁅a, x⁆⁆ :=
          eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie a b x).symm
        rw [hid, (mem_center_iff.mp hbx).2 a, (mem_center_iff.mp hax).2 b, sub_self]
    have htop_le : (⊤ : Submodule R G) ≤ K := by
      rw [← LeftLeibnizIdeal.top_toSubmodule, ← hDer, derivedIdeal_toSubmodule]
      exact hbr_le
    rw [mem_center_iff]
    exact ⟨fun y => (htop_le trivial).1, fun y => (htop_le trivial).2⟩
  · apply hα₀_mem
    rw [upperCentralSeries_limit hlim]
    exact iSup_le fun μ => hα₀_min μ.1 μ.2

/-- Proposition 3.4(2): every hypercentral quasi-Artinian left Leibniz algebra is solvable. -/
theorem isSolvable_of_isHypercentral_of_isQuasiArtinian
    (hHyp : IsHypercentral R L) (hQA : IsQuasiArtinian R L) : IsSolvable R L := by
  rcases (isQuasiArtinian_iff_exists_common R L).mp hQA (derivedSeries R L)
    derivedSeries_antitone with ⟨s, hs, _⟩
  let J : LeftLeibnizIdeal R L := derivedSeries R L (s + 1)
  have hJ_le : ∀ n : ℕ, J ≤ derivedSeries R L n := fun n => by
    change derivedSeries R L (s + 1) ≤ derivedSeries R L n
    rw [derivedSeries_succ]
    exact hs n
  have hJJ : idealBracket J J = J := by
    apply le_antisymm (idealBracket_le_left J J)
    change J ≤ idealBracket (derivedSeries R L (s + 1)) (derivedSeries R L (s + 1))
    rw [← derivedSeries_succ (s + 1)]
    exact hJ_le (s + 2)
  have hJ_hyp : IsHypercentral R J := by
    let Z : Ordinal.{v} → LeftLeibnizIdeal R J := fun α =>
      (upperCentralSeries R L α).comap J.incl
    have hZ : ∀ α : Ordinal.{v}, Z α ≤ upperCentralSeries R J α := by
      intro α
      induction α using Ordinal.limitRecOn with
      | zero =>
        intro x hx
        change (x : L) ∈ upperCentralSeries R L 0 at hx
        rw [upperCentralSeries_zero, LeftLeibnizIdeal.mem_bot] at hx
        rw [upperCentralSeries_zero, LeftLeibnizIdeal.mem_bot]
        exact Subtype.ext hx
      | add_one α ih =>
        intro x hx
        change (x : L) ∈ upperCentralSeries R L (α + 1) at hx
        rw [mem_upperCentralSeries_add_one_iff] at hx ⊢
        exact ⟨fun y => ih (hx.1 y.1), fun y => ih (hx.2 y.1)⟩
      | limit o ho ih =>
        intro x hx
        change (x : L) ∈ upperCentralSeries R L o at hx
        rw [mem_upperCentralSeries_limit_iff ho] at hx
        rcases hx with ⟨μ, hμ, hxμ⟩
        rw [upperCentralSeries_limit ho]
        exact le_iSup (fun γ : Set.Iio o => upperCentralSeries R J γ.1) ⟨μ, hμ⟩ (ih μ hμ hxμ)
    rw [isHypercentral_def, hypercenter_eq_iSup, eq_top_iff]
    intro x _
    have hxL : (x : L) ∈ hypercenter R L := by
      rw [isHypercentral_def.mp hHyp]
      exact LeftLeibnizIdeal.mem_top _
    rw [hypercenter_eq_iSup, LeftLeibnizIdeal.mem_iSup_of_directed] at hxL
    · rcases hxL with ⟨α, hxα⟩
      exact le_iSup (upperCentralSeries R J) α (hZ α hxα)
    · intro α β
      exact ⟨max α β, upperCentralSeries_monotone (le_max_left α β),
        upperCentralSeries_monotone (le_max_right α β)⟩
  have hJ_der : derivedIdeal R J = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx1 : x.1 ∈ idealDerivedSeries J 1 := by
      rw [idealDerivedSeries_succ, idealDerivedSeries_zero, hJJ]
      exact x.2
    rcases (mem_idealDerivedSeries_iff J 1 x.1).mp hx1 with ⟨_, hxmem⟩
    rw [← derivedSeries_one]
    exact hxmem
  have hss : Subsingleton J :=
    subsingleton_of_isHypercentral_of_derivedIdeal_eq_top R J hJ_hyp hJ_der
  rw [isSolvable_def]
  refine ⟨s + 1, eq_bot_iff.mpr fun x hx => ?_⟩
  rw [LeftLeibnizIdeal.mem_bot]
  exact congrArg Subtype.val (@Subsingleton.elim J hss ⟨x, hx⟩ 0)

/-- Sufficient-condition variant of Proposition 3.4(2): if `L` is quasi-Artinian and
`⨅ k : ℕ, L^(k) = ⊥`, then `L` is solvable. -/
theorem isSolvable_of_isQuasiArtinian_of_iInf_derivedSeries_eq_bot
    (hQA : IsQuasiArtinian R L) (hinf : (⨅ k : ℕ, derivedSeries R L k) = ⊥) :
    IsSolvable R L := by
  rcases (isQuasiArtinian_iff_exists_common R L).mp hQA (derivedSeries R L)
    derivedSeries_antitone with ⟨s, hs, _⟩
  rw [isSolvable_def]
  refine ⟨s + 1, eq_bot_iff.mpr ?_⟩
  rw [← hinf]
  refine le_iInf fun n => ?_
  rw [derivedSeries_succ]
  exact hs n

/-- Corollary 3.5(1): an extension of a solvable ideal `H` by a solvable quotient `L ⧸ H` is
quasi-Artinian. -/
theorem isQuasiArtinian_of_ideal_and_quotient_solvable
    (H : LeftLeibnizIdeal R L) (hH : IsSolvable R H) (hQ : IsSolvable R (L ⧸ H)) :
    IsQuasiArtinian R L :=
  isQuasiArtinian_of_isSolvable R L (isSolvable_of_ideal_and_quotient H hH hQ)

/-- Corollary 3.5(2): a left Leibniz algebra admitting a finite subnormal series of subalgebras
`0 = H_0 ◁ H_1 ◁ ... ◁ H_n = L` with abelian factors is quasi-Artinian. -/
theorem isQuasiArtinian_of_abelian_series
    (n : ℕ) (H : Fin (n + 1) → LeftLeibnizSubalgebra R L)
    (h0 : H 0 = ⊥) (hn : H (Fin.last n) = ⊤)
    (hle : ∀ i : Fin n, H i.castSucc ≤ H i.succ)
    (hl : ∀ i : Fin n, ∀ x ∈ H i.castSucc, ∀ y ∈ H i.succ, ⁅x, y⁆ ∈ H i.castSucc)
    (hr : ∀ i : Fin n, ∀ x ∈ H i.succ, ∀ y ∈ H i.castSucc, ⁅x, y⁆ ∈ H i.castSucc)
    (hab : ∀ i : Fin n,
      IsAbelian R (↥(H i.succ) ⧸ subalgebraIdealOfLe R (hle i) (hl i) (hr i))) :
    IsQuasiArtinian R L :=
  isQuasiArtinian_of_isSolvable R L
    ((extClass_isAbelian_iff_isSolvable R (L := L)).mp
      ((extClass_def R (fun G _ _ => IsAbelian R G) L).mpr
        ⟨n, H, h0, hn, fun i => ⟨hle i, hl i, hr i, hab i⟩⟩))

end Proposition34AndCorollary35

/-! ### Theorem 3.6: Uniform Derived-Ideal Termination and Minimal-Ideal-Like Characterization -/

section Theorem36

private theorem idealBracket_left_right_le {R : Type u} {L : Type v} [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] (M I : LeftLeibnizIdeal R L) :
    idealBracket M (idealBracket I M) ≤
      idealBracket I (idealBracket M M) ⊔ idealBracket (idealBracket I M) M := by
  let K : LeftLeibnizIdeal R L :=
    idealBracket I (idealBracket M M) ⊔ idealBracket (idealBracket I M) M
  let J₀ : LeftLeibnizIdeal R L :=
    { toSubmodule :=
        { carrier := {w : L | w ∈ idealBracket I M ∧ ∀ y ∈ M, ⁅y, w⁆ ∈ K}
          zero_mem' :=
            ⟨zero_mem _, fun _ _ => by rw [LeftLeibnizRing.lie_zero]; exact zero_mem K⟩
          add_mem' := fun ha hb =>
            ⟨add_mem ha.1 hb.1, fun y hy => by
              rw [LeftLeibnizRing.lie_add]
              exact add_mem (ha.2 y hy) (hb.2 y hy)⟩
          smul_mem' := fun r _ ha =>
            ⟨SMulMemClass.smul_mem r ha.1, fun y hy => by
              rw [LeftLeibnizAlgebra.lie_smul]
              exact SMulMemClass.smul_mem r (ha.2 y hy)⟩ }
      lie_mem_left' := fun {w u} hw =>
        ⟨(idealBracket I M).lie_mem_left (y := u) hw.1, fun y hy => by
          rw [LeftLeibnizRing.leibniz_lie]
          exact add_mem
            (K.lie_mem_left (y := u) (hw.2 y hy))
            ((le_sup_right : idealBracket (idealBracket I M) M ≤ K)
              (lie_mem_idealBracket hw.1 (M.lie_mem_left (y := u) hy)))⟩
      lie_mem_right' := fun {u w} hw =>
        ⟨(idealBracket I M).lie_mem_right (x := u) hw.1, fun y hy => by
          rw [LeftLeibnizRing.leibniz_lie]
          exact add_mem
            (hw.2 ⁅y, u⁆ (M.lie_mem_left (y := u) hy))
            (K.lie_mem_right (x := u) (hw.2 y hy))⟩ }
  have hle : idealBracket I M ≤ J₀ := by
    rw [idealBracket_def]
    apply idealSpan_le.mpr
    rintro _ ⟨x, hxI, z, hzM, rfl⟩
    refine ⟨lie_mem_idealBracket hxI hzM, fun y hyM => ?_⟩
    have hid : ⁅y, ⁅x, z⁆⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅⁅x, y⁆, z⁆ :=
      eq_sub_of_add_eq' (LeftLeibnizRing.leibniz_lie x y z).symm
    rw [hid]
    exact sub_mem
      ((le_sup_left : idealBracket I (idealBracket M M) ≤ K)
        (lie_mem_idealBracket hxI (lie_mem_idealBracket hyM hzM)))
      ((le_sup_right : idealBracket (idealBracket I M) M ≤ K)
        (lie_mem_idealBracket (lie_mem_idealBracket hxI hyM) hzM))
  rw [idealBracket_def]
  apply idealSpan_le.mpr
  rintro _ ⟨y, hyM, w, hw, rfl⟩
  exact (hle hw).2 y hyM

/-- Theorem 3.6: over a commutative ring `R`, the following are equivalent for a left
Leibniz `R`-algebra `L`:
(i) `L` is quasi-Artinian;
(ii) there exists `m : ℕ` such that for every antitone chain `(I_n)` of ideals of `L`, both
`[L^(m), I_n]` and `[I_n, L^(m)]` terminate;
(iii) every nonempty collection `C` of ideals of `L` admits `I ∈ C` and `m : ℕ` with
`[L^(m), I] ≤ J` and `[I, L^(m)] ≤ J` for all `J ∈ C` with `J ≤ I`. -/
theorem isQuasiArtinian_tfae (R : Type u) (L : Type v)
    [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] :
    List.TFAE
      [ IsQuasiArtinian R L,
        ∃ m : ℕ, ∀ I : ℕ → LeftLeibnizIdeal R L, Antitone I →
          (∃ k₁ : ℕ, ∀ n : ℕ, k₁ ≤ n →
            idealBracket (derivedSeries R L m) (I n) =
              idealBracket (derivedSeries R L m) (I k₁)) ∧
          (∃ k₂ : ℕ, ∀ n : ℕ, k₂ ≤ n →
            idealBracket (I n) (derivedSeries R L m) =
              idealBracket (I k₂) (derivedSeries R L m)),
        ∀ C : Set (LeftLeibnizIdeal R L), C.Nonempty →
          ∃ I ∈ C, ∃ m : ℕ, ∀ J ∈ C, J ≤ I →
            idealBracket (derivedSeries R L m) I ≤ J ∧
            idealBracket I (derivedSeries R L m) ≤ J ] := by
  tfae_have 1 → 2 := by
    intro hQA
    rcases (isQuasiArtinian_iff_exists_common R L).mp hQA (derivedSeries R L)
      derivedSeries_antitone with ⟨s, hs, _⟩
    let m := s + 1
    have hstab : ∀ p : ℕ, m ≤ p → derivedSeries R L p = derivedSeries R L m := by
      intro p hp
      refine le_antisymm (derivedSeries_antitone hp) ?_
      change derivedSeries R L (s + 1) ≤ derivedSeries R L p
      rw [derivedSeries_succ]
      exact hs p
    have hMM :
        idealBracket (derivedSeries R L m) (derivedSeries R L m) = derivedSeries R L m := by
      rw [← derivedSeries_succ]
      exact hstab (m + 1) (Nat.le_succ m)
    refine ⟨m, fun I hI => ?_⟩
    rcases (isQuasiArtinian_iff_exists_common R L).mp hQA I hI with ⟨t, htL, htR⟩
    let p := max m t
    have hpm : derivedSeries R L p = derivedSeries R L m := hstab p (le_max_left m t)
    have hpt : derivedSeries R L p ≤ derivedSeries R L t :=
      derivedSeries_antitone (le_max_right m t)
    have hMI_le : ∀ n : ℕ, idealBracket (derivedSeries R L m) (I t) ≤ I n := fun n => by
      rw [← hpm]
      exact le_trans (idealBracket_mono hpt le_rfl) (htL n)
    have hIM_le : ∀ n : ℕ, idealBracket (I t) (derivedSeries R L m) ≤ I n := fun n => by
      rw [← hpm]
      exact le_trans (idealBracket_mono le_rfl hpt) (htR n)
    have hanti' : Antitone (fun k => idealBracket (I k) (derivedSeries R L m)) :=
      fun a b hab => idealBracket_mono (hI hab) le_rfl
    rcases (isQuasiArtinian_iff_exists_common R L).mp hQA
      (fun k => idealBracket (I k) (derivedSeries R L m)) hanti' with ⟨t', ht'L, ht'R⟩
    let p' := max m t'
    have hp'm : derivedSeries R L p' = derivedSeries R L m := hstab p' (le_max_left m t')
    have hp't' : derivedSeries R L p' ≤ derivedSeries R L t' :=
      derivedSeries_antitone (le_max_right m t')
    have hM_IM_le : ∀ n : ℕ,
        idealBracket (derivedSeries R L m) (idealBracket (I t') (derivedSeries R L m)) ≤
          idealBracket (I n) (derivedSeries R L m) := fun n => by
      have h' : idealBracket (derivedSeries R L p') (idealBracket (I t') (derivedSeries R L m)) ≤
          idealBracket (I n) (derivedSeries R L m) :=
        le_trans (idealBracket_mono hp't' le_rfl) (ht'L n)
      rwa [hp'm] at h'
    have hIM_M_le : ∀ n : ℕ,
        idealBracket (idealBracket (I t') (derivedSeries R L m)) (derivedSeries R L m) ≤
          idealBracket (I n) (derivedSeries R L m) := fun n => by
      have h' : idealBracket (idealBracket (I t') (derivedSeries R L m)) (derivedSeries R L p') ≤
          idealBracket (I n) (derivedSeries R L m) :=
        le_trans (idealBracket_mono le_rfl hp't') (ht'R n)
      rwa [hp'm] at h'
    refine ⟨⟨t, fun n htn => ?_⟩, ⟨t', fun n ht'n => ?_⟩⟩
    · refine le_antisymm (idealBracket_mono le_rfl (hI htn)) ?_
      calc
        idealBracket (derivedSeries R L m) (I t) =
            idealBracket (idealBracket (derivedSeries R L m) (derivedSeries R L m)) (I t) := by
          rw [hMM]
        _ ≤ idealBracket (derivedSeries R L m) (idealBracket (derivedSeries R L m) (I t)) :=
          idealBracket_left_self_le R L (derivedSeries R L m) (I t)
        _ ≤ idealBracket (derivedSeries R L m) (I n) :=
          idealBracket_mono le_rfl (hMI_le n)
    · refine le_antisymm (idealBracket_mono (hI ht'n) le_rfl) ?_
      calc
        idealBracket (I t') (derivedSeries R L m) =
            idealBracket (I t') (idealBracket (derivedSeries R L m) (derivedSeries R L m)) := by
          rw [hMM]
        _ ≤ idealBracket (idealBracket (I t') (derivedSeries R L m)) (derivedSeries R L m) ⊔
            idealBracket (derivedSeries R L m) (idealBracket (I t') (derivedSeries R L m)) :=
          idealBracket_right_self_le R L (I t') (derivedSeries R L m)
        _ ≤ idealBracket (I n) (derivedSeries R L m) := sup_le (hIM_M_le n) (hM_IM_le n)
  tfae_have 2 → 3 := by
    rintro ⟨m, hm⟩ C ⟨I₀, hI₀⟩
    by_contra hnot
    push Not at hnot
    have hstep : ∀ I ∈ C, ∃ J ∈ C, J ≤ I ∧
        ¬ (idealBracket (derivedSeries R L m) I ≤ J ∧
          idealBracket I (derivedSeries R L m) ≤ J) := by
      intro I hI
      rcases hnot I hI m with ⟨J, hJC, hJI, himp⟩
      exact ⟨J, hJC, hJI, fun ⟨h1, h2⟩ => himp h1 h2⟩
    let P := {I : LeftLeibnizIdeal R L // I ∈ C}
    let next : P → P := fun p =>
      ⟨Classical.choose (hstep p.1 p.2), (Classical.choose_spec (hstep p.1 p.2)).1⟩
    let seq : ℕ → P := Nat.rec ⟨I₀, hI₀⟩ (fun _ prev => next prev)
    have hanti : Antitone (fun n => (seq n).1) := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | @step k _ ih =>
        exact le_trans (Classical.choose_spec (hstep (seq k).1 (seq k).2)).2.1 ih
    rcases hm (fun n => (seq n).1) hanti with ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    let k := max k₁ k₂
    have heqL : idealBracket (derivedSeries R L m) (seq (k + 1)).1 =
        idealBracket (derivedSeries R L m) (seq k).1 := by
      rw [hk₁ (k + 1) (le_trans (le_max_left k₁ k₂) (Nat.le_succ k)),
        hk₁ k (le_max_left k₁ k₂)]
    have heqR : idealBracket (seq (k + 1)).1 (derivedSeries R L m) =
        idealBracket (seq k).1 (derivedSeries R L m) := by
      rw [hk₂ (k + 1) (le_trans (le_max_right k₁ k₂) (Nat.le_succ k)),
        hk₂ k (le_max_right k₁ k₂)]
    have hbad := (Classical.choose_spec (hstep (seq k).1 (seq k).2)).2.2
    refine hbad ⟨?_, ?_⟩
    · calc
        idealBracket (derivedSeries R L m) (seq k).1 =
            idealBracket (derivedSeries R L m) (seq (k + 1)).1 := heqL.symm
        _ ≤ (seq (k + 1)).1 := idealBracket_le_right _ _
    · calc
        idealBracket (seq k).1 (derivedSeries R L m) =
            idealBracket (seq (k + 1)).1 (derivedSeries R L m) := heqR.symm
        _ ≤ (seq (k + 1)).1 := idealBracket_le_left _ _
  tfae_have 3 → 1 := by
    intro hC
    rw [isQuasiArtinian_iff_exists_common]
    intro I hI
    rcases hC (Set.range I) ⟨I 0, 0, rfl⟩ with ⟨_, ⟨s₀, rfl⟩, r, hr⟩
    let m := max r s₀
    have hrm : derivedSeries R L m ≤ derivedSeries R L r :=
      derivedSeries_antitone (le_max_left r s₀)
    have hIm : I m ≤ I s₀ := hI (le_max_right r s₀)
    refine ⟨m, fun n => ?_, fun n => ?_⟩
    · rcases le_total s₀ n with hsn | hns
      · have hbase := (hr (I n) ⟨n, rfl⟩ (hI hsn)).1
        exact le_trans (idealBracket_mono hrm hIm) hbase
      · have hbase : idealBracket (derivedSeries R L r) (I s₀) ≤ I n :=
          le_trans (idealBracket_le_right _ _) (hI hns)
        exact le_trans (idealBracket_mono hrm hIm) hbase
    · rcases le_total s₀ n with hsn | hns
      · have hbase := (hr (I n) ⟨n, rfl⟩ (hI hsn)).2
        exact le_trans (idealBracket_mono hIm hrm) hbase
      · have hbase : idealBracket (I s₀) (derivedSeries R L r) ≤ I n :=
          le_trans (idealBracket_le_left _ _) (hI hns)
        exact le_trans (idealBracket_mono hIm hrm) hbase
  tfae_finish

/-- Field specialization of Theorem 3.6 (holding in arbitrary characteristic as a special case of
`isQuasiArtinian_tfae`). -/
theorem isQuasiArtinian_tfae_of_field (K : Type u) (L : Type v)
    [Field K] [LeftLeibnizRing L] [LeftLeibnizAlgebra K L] :
    List.TFAE
      [ IsQuasiArtinian K L,
        ∃ m : ℕ, ∀ I : ℕ → LeftLeibnizIdeal K L, Antitone I →
          (∃ k₁ : ℕ, ∀ n : ℕ, k₁ ≤ n →
            idealBracket (derivedSeries K L m) (I n) =
              idealBracket (derivedSeries K L m) (I k₁)) ∧
          (∃ k₂ : ℕ, ∀ n : ℕ, k₂ ≤ n →
            idealBracket (I n) (derivedSeries K L m) =
              idealBracket (I k₂) (derivedSeries K L m)),
        ∀ C : Set (LeftLeibnizIdeal K L), C.Nonempty →
          ∃ I ∈ C, ∃ m : ℕ, ∀ J ∈ C, J ≤ I →
            idealBracket (derivedSeries K L m) I ≤ J ∧
            idealBracket I (derivedSeries K L m) ≤ J ] :=
  isQuasiArtinian_tfae K L

/-- Equivalence between (i) and (ii) in Theorem 3.6. -/
theorem isQuasiArtinian_iff_uniform_bracket_terminates (R : Type u) (L : Type v)
    [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] :
    IsQuasiArtinian R L ↔
      ∃ m : ℕ, ∀ I : ℕ → LeftLeibnizIdeal R L, Antitone I →
        (∃ k₁ : ℕ, ∀ n : ℕ, k₁ ≤ n →
          idealBracket (derivedSeries R L m) (I n) =
            idealBracket (derivedSeries R L m) (I k₁)) ∧
        (∃ k₂ : ℕ, ∀ n : ℕ, k₂ ≤ n →
          idealBracket (I n) (derivedSeries R L m) =
            idealBracket (I k₂) (derivedSeries R L m)) :=
  (isQuasiArtinian_tfae R L).out 1 2 (by simp) (by simp)

/-- Equivalence between (i) and (iii) in Theorem 3.6. -/
theorem isQuasiArtinian_iff_nonempty_collection_min (R : Type u) (L : Type v)
    [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] :
    IsQuasiArtinian R L ↔
      ∀ C : Set (LeftLeibnizIdeal R L), C.Nonempty →
        ∃ I ∈ C, ∃ m : ℕ, ∀ J ∈ C, J ≤ I →
          idealBracket (derivedSeries R L m) I ≤ J ∧
          idealBracket I (derivedSeries R L m) ≤ J :=
  (isQuasiArtinian_tfae R L).out 1 3 (by simp) (by simp)

end Theorem36

/-! ### Proposition 3.8: Quotient Closure (`Q`-Closure) of Quasi-Artinian Leibniz Algebras -/

section Proposition38

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

private theorem isQuasiArtinian_of_surjective {L₂ : Type w}
    [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
    (f : LeibnizHom R L L₂) (hf : Function.Surjective f) (hL : IsQuasiArtinian R L) :
    IsQuasiArtinian R L₂ := by
  rw [isQuasiArtinian_iff_exists_common] at hL ⊢
  intro J hJ
  let I : ℕ → LeftLeibnizIdeal R L := fun n => (J n).comap f
  have hI : Antitone I := fun a b hab x hx => hJ hab hx
  rcases hL I hI with ⟨m, hmL, hmR⟩
  have hmap_comap : ∀ n : ℕ, (I n).map f = J n := by
    intro n
    ext y
    rcases hf y with ⟨x, rfl⟩
    rw [LeftLeibnizIdeal.mem_map_of_surjective hf]
    exact ⟨fun ⟨z, hz, hzx⟩ => hzx ▸ hz, fun hx => ⟨x, hx, rfl⟩⟩
  refine ⟨m, fun n => ?_, fun n => ?_⟩
  · have h1 := LeftLeibnizIdeal.map_le_map f (hmL n)
    rw [map_idealBracket_of_surjective hf, map_derivedSeries_of_surjective hf,
      hmap_comap m, hmap_comap n] at h1
    exact h1
  · have h1 := LeftLeibnizIdeal.map_le_map f (hmR n)
    rw [map_idealBracket_of_surjective hf, map_derivedSeries_of_surjective hf,
      hmap_comap m, hmap_comap n] at h1
    exact h1

/-- Proposition 3.8 (pointwise): every quotient of a quasi-Artinian left Leibniz algebra is
quasi-Artinian (`L ∈ (q min-◁)^Q`). -/
theorem isQuasiArtinian_quotient (hQA : IsQuasiArtinian R L) (J : LeftLeibnizIdeal R L) :
    IsQuasiArtinian R (L ⧸ J) :=
  isQuasiArtinian_of_surjective R L J.mkQ J.mkQ_surjective hQA

/-- Proposition 3.8: a left Leibniz algebra has all quotients quasi-Artinian if and only if
it is quasi-Artinian (`(q min-◁)^Q = q min-◁`). -/
theorem isQuasiArtinian_quotient_iff :
    (∀ J : LeftLeibnizIdeal R L, IsQuasiArtinian R (L ⧸ J)) ↔
      IsQuasiArtinian R L :=
  ⟨fun hQ =>
    isQuasiArtinian_of_surjective R _ LeftLeibnizIdeal.quotEquivOfBot.toLeibnizHom
      LeftLeibnizIdeal.quotEquivOfBot.surjective (hQ ⊥),
    isQuasiArtinian_quotient R L⟩

/-- Proposition 3.8 (`IsQClosed` class form): the class `q min-◁` of quasi-Artinian left
Leibniz `R`-algebras is `Q`-closed. -/
theorem isQClosed_isQuasiArtinian :
    IsQClosed R (fun (M : Type v) _ _ => IsQuasiArtinian R M) :=
  (isQClosed_def R _).mpr fun M _ _ =>
    (quotClass_def R _ M).trans (isQuasiArtinian_quotient_iff R M)

end Proposition38

end Papers.arxiv_2605_29865
