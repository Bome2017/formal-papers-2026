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

public import PaperLib.Algebra.NonAssociative.Leibniz.Series
public import Mathlib.Order.WellFounded
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Core Definitions for *Descending Chain Conditions on Leibniz Algebras*

Shared definitions, class operators, chain-condition predicates, and foundational remarks
(Remark 2.2, Definition 3.1, Remark 3.2, Definitions 5.1, 5.4, and 5.6) from
Tcheka, Biyogmam, Bogmis, and Mbatchou, *Descending Chain Conditions on Leibniz Algebras*
(`arXiv:2605.29865`).
-/

public section

namespace Papers.arxiv_2605_29865

open LeftLeibnizAlgebra LeftLeibnizIdeal

universe u v w

section OrderHelpers

private theorem wellFoundedLT_iff_antitone_terminates {α : Type*} [PartialOrder α] :
    WellFoundedLT α ↔
      ∀ I : ℕ → α, Antitone I → ∃ m : ℕ, ∀ n : ℕ, m ≤ n → I n = I m := by
  constructor
  · intro hwf I hI
    have hne : (Set.range I).Nonempty := ⟨I 0, 0, rfl⟩
    rcases hwf.min_mem (Set.range I) hne with ⟨m, hm⟩
    refine ⟨m, fun n hmn => ?_⟩
    have hle : I n ≤ I m := hI hmn
    have hnlt : ¬ I n < I m := by
      have hmin := hwf.not_lt_min (Set.range I) ⟨n, rfl⟩
      rwa [← hm] at hmin
    exact eq_of_le_of_not_lt hle hnlt
  · intro hterm
    refine ⟨fun a => ?_⟩
    by_contra hna
    have hstep : ∀ x : α, ¬ Acc (· < ·) x → ∃ y : α, y < x ∧ ¬ Acc (· < ·) y := by
      intro x hx
      by_contra hall
      push Not at hall
      exact hx ⟨x, fun y hy => hall y hy⟩
    let P : Type _ := {x : α // ¬ Acc (· < ·) x}
    let step : P → P := fun p =>
      ⟨Classical.choose (hstep p.1 p.2), (Classical.choose_spec (hstep p.1 p.2)).2⟩
    let seq : ℕ → P := Nat.rec ⟨a, hna⟩ (fun _ prev => step prev)
    have hanti : Antitone (fun n => (seq n).1) := by
      intro i j hij
      induction hij with
      | refl => exact le_rfl
      | @step m _ ih =>
        exact le_trans (le_of_lt (Classical.choose_spec (hstep (seq m).1 (seq m).2)).1) ih
    rcases hterm (fun n => (seq n).1) hanti with ⟨m, hm⟩
    have hlt : (seq (m + 1)).1 < (seq m).1 :=
      (Classical.choose_spec (hstep (seq m).1 (seq m).2)).1
    exact ne_of_lt hlt (hm (m + 1) (Nat.le_succ m))

private theorem wellFoundedGT_iff_monotone_terminates {α : Type*} [PartialOrder α] :
    WellFoundedGT α ↔
      ∀ I : ℕ → α, Monotone I → ∃ m : ℕ, ∀ n : ℕ, m ≤ n → I n = I m := by
  constructor
  · intro hwf I hI
    have hne : (Set.range I).Nonempty := ⟨I 0, 0, rfl⟩
    rcases hwf.min_mem (Set.range I) hne with ⟨m, hm⟩
    refine ⟨m, fun n hmn => ?_⟩
    have hle : I m ≤ I n := hI hmn
    have hnlt : ¬ I m < I n := by
      have hmin := hwf.not_lt_min (Set.range I) ⟨n, rfl⟩
      change ¬ I n > I m
      rwa [← hm] at hmin
    exact (eq_of_le_of_not_lt hle hnlt).symm
  · intro hterm
    refine ⟨fun a => ?_⟩
    by_contra hna
    have hstep : ∀ x : α, ¬ Acc (· > ·) x → ∃ y : α, x < y ∧ ¬ Acc (· > ·) y := by
      intro x hx
      by_contra hall
      push Not at hall
      exact hx ⟨x, fun y hy => hall y hy⟩
    let P : Type _ := {x : α // ¬ Acc (· > ·) x}
    let step : P → P := fun p =>
      ⟨Classical.choose (hstep p.1 p.2), (Classical.choose_spec (hstep p.1 p.2)).2⟩
    let seq : ℕ → P := Nat.rec ⟨a, hna⟩ (fun _ prev => step prev)
    have hmono : Monotone (fun n => (seq n).1) := by
      intro i j hij
      induction hij with
      | refl => exact le_rfl
      | @step m _ ih =>
        exact le_trans ih (le_of_lt (Classical.choose_spec (hstep (seq m).1 (seq m).2)).1)
    rcases hterm (fun n => (seq n).1) hmono with ⟨m, hm⟩
    have hlt : (seq m).1 < (seq (m + 1)).1 :=
      (Classical.choose_spec (hstep (seq m).1 (seq m).2)).1
    exact ne_of_lt hlt (hm (m + 1) (Nat.le_succ m)).symm

end OrderHelpers

section ChainConditions

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- The minimal condition on two-sided ideals (`min-◁`, Artinian Leibniz algebra). -/
def IsArtinianLeibniz : Prop :=
  WellFoundedLT (LeftLeibnizIdeal R L)

theorem isArtinianLeibniz_def :
    IsArtinianLeibniz R L ↔ WellFoundedLT (LeftLeibnizIdeal R L) :=
  Iff.rfl

/-- Characterization of Artinian Leibniz algebras by termination of antitone chains of ideals. -/
theorem isArtinianLeibniz_iff_antitone_terminates :
    IsArtinianLeibniz R L ↔
      ∀ I : ℕ → LeftLeibnizIdeal R L, Antitone I → ∃ m : ℕ, ∀ n : ℕ, m ≤ n → I n = I m := by
  rw [isArtinianLeibniz_def]
  exact wellFoundedLT_iff_antitone_terminates

/-- The maximal condition on two-sided ideals (`max-◁`, Noetherian Leibniz algebra). -/
def IsNoetherianLeibniz : Prop :=
  WellFoundedGT (LeftLeibnizIdeal R L)

theorem isNoetherianLeibniz_def :
    IsNoetherianLeibniz R L ↔ WellFoundedGT (LeftLeibnizIdeal R L) :=
  Iff.rfl

/-- Characterization of Noetherian Leibniz algebras by termination of monotone chains of
ideals. -/
theorem isNoetherianLeibniz_iff_monotone_terminates :
    IsNoetherianLeibniz R L ↔
      ∀ I : ℕ → LeftLeibnizIdeal R L, Monotone I → ∃ m : ℕ, ∀ n : ℕ, m ≤ n → I n = I m := by
  rw [isNoetherianLeibniz_def]
  exact wellFoundedGT_iff_monotone_terminates

/-- The minimal condition on solvable two-sided ideals (`min-◁_{E U}`, Remark 2.2(2)). -/
def IsMinSolvable : Prop :=
  WellFoundedLT {I : LeftLeibnizIdeal R L // IsSolvable R I}

theorem isMinSolvable_def :
    IsMinSolvable R L ↔ WellFoundedLT {I : LeftLeibnizIdeal R L // IsSolvable R I} :=
  Iff.rfl

/-- Antitone-chain characterization of `min-◁_{E U}`. -/
theorem isMinSolvable_iff_antitone_terminates :
    IsMinSolvable R L ↔
      ∀ I : ℕ → LeftLeibnizIdeal R L, Antitone I → (∀ n : ℕ, IsSolvable R (I n)) →
        ∃ m : ℕ, ∀ n : ℕ, m ≤ n → I n = I m := by
  rw [isMinSolvable_def, wellFoundedLT_iff_antitone_terminates]
  constructor
  · intro h I hI hsol
    rcases h (fun n => ⟨I n, hsol n⟩) (fun a b hab => hI hab) with ⟨m, hm⟩
    exact ⟨m, fun n hn => congrArg Subtype.val (hm n hn)⟩
  · intro h J hJ
    rcases h (fun n => (J n).1) (fun a b hab => hJ hab) (fun n => (J n).2) with ⟨m, hm⟩
    exact ⟨m, fun n hn => Subtype.ext (hm n hn)⟩

/-- The minimal condition on abelian two-sided ideals (`min-◁ U`, Remark 2.2(2)). -/
def IsMinAbelian : Prop :=
  WellFoundedLT {I : LeftLeibnizIdeal R L // IsAbelian R I}

theorem isMinAbelian_def :
    IsMinAbelian R L ↔ WellFoundedLT {I : LeftLeibnizIdeal R L // IsAbelian R I} :=
  Iff.rfl

/-- Antitone-chain characterization of `min-◁ U`. -/
theorem isMinAbelian_iff_antitone_terminates :
    IsMinAbelian R L ↔
      ∀ I : ℕ → LeftLeibnizIdeal R L, Antitone I → (∀ n : ℕ, IsAbelian R (I n)) →
        ∃ m : ℕ, ∀ n : ℕ, m ≤ n → I n = I m := by
  rw [isMinAbelian_def, wellFoundedLT_iff_antitone_terminates]
  constructor
  · intro h I hI hab
    rcases h (fun n => ⟨I n, hab n⟩) (fun a b hab' => hI hab') with ⟨m, hm⟩
    exact ⟨m, fun n hn => congrArg Subtype.val (hm n hn)⟩
  · intro h J hJ
    rcases h (fun n => (J n).1) (fun a b hab => hJ hab) (fun n => (J n).2) with ⟨m, hm⟩
    exact ⟨m, fun n hn => Subtype.ext (hm n hn)⟩

/-- Remark 2.2(2) (inclusion direction): `min-◁_{E U} ⊆ min-◁ U`, since every abelian ideal is
solvable. Strictness is proved in `QuasiArtinian.lean`. -/
theorem isMinAbelian_of_isMinSolvable (h : IsMinSolvable R L) : IsMinAbelian R L := by
  rw [isMinAbelian_iff_antitone_terminates]
  rw [isMinSolvable_iff_antitone_terminates] at h
  intro I hI hab
  exact h I hI (fun n => (hab n).isSolvable)

/-- Solvable of derived length at most `d` (`U^d`, Section 2). -/
def IsSolvableOfDerivedLengthLe (d : ℕ) : Prop :=
  derivedSeries R L d = ⊥

theorem isSolvableOfDerivedLengthLe_def (d : ℕ) :
    IsSolvableOfDerivedLengthLe R L d ↔ derivedSeries R L d = ⊥ :=
  Iff.rfl

/-- Solvability agrees with having bounded derived length (`E U = ⋃_d U^d`). -/
theorem isSolvable_iff_exists_isSolvableOfDerivedLengthLe :
    IsSolvable R L ↔ ∃ d : ℕ, IsSolvableOfDerivedLengthLe R L d := by
  rw [isSolvable_def]
  exact exists_congr fun d => (isSolvableOfDerivedLengthLe_def R L d).symm

/-- Nilpotent of class at most `c` (`N_c`, Section 2), defined via the 0-based two-sided lower
central series so `c = 0` is trivial and `c = 1` is abelian. -/
def IsNilpotentOfClassLe (c : ℕ) : Prop :=
  twoSidedLowerCentralSeries R L c = ⊥

theorem isNilpotentOfClassLe_def (c : ℕ) :
    IsNilpotentOfClassLe R L c ↔ twoSidedLowerCentralSeries R L c = ⊥ :=
  Iff.rfl

/-- Equivalence between `IsNilpotentOfClassLe R L c` and `lowerCentralSeries R L (c + 1) = ⊥`
(the 1-based ordinal lower central series). -/
theorem isNilpotentOfClassLe_iff_lowerCentralSeries (c : ℕ) :
    IsNilpotentOfClassLe R L c ↔ lowerCentralSeries R L ((c + 1 : ℕ) : Ordinal.{v}) = ⊥ := by
  rw [isNilpotentOfClassLe_def, ← toSubmodule_inj, bot_toSubmodule,
    twoSidedLowerCentralSeries_toSubmodule]

/-- Equivalence between `IsNilpotentOfClassLe R L c` and `upperCentralSeries R L c = ⊤`. -/
theorem isNilpotentOfClassLe_iff_upperCentralSeries (c : ℕ) :
    IsNilpotentOfClassLe R L c ↔ upperCentralSeries R L (c : ℕ) = ⊤ := by
  rw [isNilpotentOfClassLe_iff_lowerCentralSeries]
  exact lowerDCentralSeries_eq_bot_iff_upperDCentralSeries_eq_top L (adSubalgebra R L) le_rfl c

/-- Nilpotency agrees with being nilpotent of some finite class `c`. -/
theorem isNilpotent_iff_exists_isNilpotentOfClassLe :
    IsNilpotent R L ↔ ∃ c : ℕ, IsNilpotentOfClassLe R L c := by
  rw [isNilpotent_iff_twoSidedLowerCentralSeries]
  exact exists_congr fun c => (isNilpotentOfClassLe_def R L c).symm

/-- The class `R` of Leibniz algebras in Remark 2.2(1): every nonzero element `x` satisfies
`x ∉ [x, L] ∪ [L, x]` (equivalently `∀ y : L, ⁅x, y⁆ ≠ x ∧ ⁅y, x⁆ ≠ x`, see
`isClassR_iff_lie_ne_self`). -/
def IsClassR : Prop :=
  ∀ x : L, x ≠ 0 →
    x ∉ bracketSubmodule R L (Submodule.span R {x}) ⊤ ∧
    x ∉ bracketSubmodule R L ⊤ (Submodule.span R {x})

theorem isClassR_def :
    IsClassR R L ↔
      ∀ x : L, x ≠ 0 →
        x ∉ bracketSubmodule R L (Submodule.span R {x}) ⊤ ∧
        x ∉ bracketSubmodule R L ⊤ (Submodule.span R {x}) :=
  Iff.rfl

private theorem mem_bracketSubmodule_span_singleton_left (x z : L) :
    z ∈ bracketSubmodule R L (Submodule.span R {x}) ⊤ ↔ ∃ y : L, ⁅x, y⁆ = z := by
  constructor
  · intro hz
    let S : Submodule R L :=
      { carrier := {w : L | ∃ y : L, ⁅x, y⁆ = w}
        zero_mem' := ⟨0, LeftLeibnizRing.lie_zero x⟩
        add_mem' := by
          rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
          exact ⟨y₁ + y₂, LeftLeibnizRing.lie_add x y₁ y₂⟩
        smul_mem' := by
          rintro r _ ⟨y, rfl⟩
          exact ⟨r • y, LeftLeibnizAlgebra.lie_smul r x y⟩ }
    have hle : bracketSubmodule R L (Submodule.span R {x}) ⊤ ≤ S := by
      rw [bracketSubmodule_le_iff]
      intro u hu v _
      rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
      exact ⟨r • v, by rw [LeftLeibnizAlgebra.lie_smul, LeftLeibnizAlgebra.smul_lie]⟩
    exact hle hz
  · rintro ⟨y, rfl⟩
    exact bracketSubmodule_le_iff.mp le_rfl x
      (Submodule.subset_span (Set.mem_singleton x)) y trivial

private theorem mem_bracketSubmodule_span_singleton_right (x z : L) :
    z ∈ bracketSubmodule R L ⊤ (Submodule.span R {x}) ↔ ∃ y : L, ⁅y, x⁆ = z := by
  constructor
  · intro hz
    let S : Submodule R L :=
      { carrier := {w : L | ∃ y : L, ⁅y, x⁆ = w}
        zero_mem' := ⟨0, LeftLeibnizRing.zero_lie x⟩
        add_mem' := by
          rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
          exact ⟨y₁ + y₂, LeftLeibnizRing.add_lie y₁ y₂ x⟩
        smul_mem' := by
          rintro r _ ⟨y, rfl⟩
          exact ⟨r • y, LeftLeibnizAlgebra.smul_lie r y x⟩ }
    have hle : bracketSubmodule R L ⊤ (Submodule.span R {x}) ≤ S := by
      rw [bracketSubmodule_le_iff]
      intro u _ v hv
      rcases Submodule.mem_span_singleton.mp hv with ⟨r, rfl⟩
      exact ⟨r • u, by rw [LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul]⟩
    exact hle hz
  · rintro ⟨y, rfl⟩
    exact bracketSubmodule_le_iff.mp le_rfl y trivial x
      (Submodule.subset_span (Set.mem_singleton x))

/-- Elementwise characterization of `IsClassR`: `x ∉ [R∙x, L]` and `x ∉ [L, R∙x]` is equivalent
to `∀ y : L, ⁅x, y⁆ ≠ x ∧ ⁅y, x⁆ ≠ x`. -/
theorem isClassR_iff_lie_ne_self :
    IsClassR R L ↔ ∀ x : L, x ≠ 0 → ∀ y : L, ⁅x, y⁆ ≠ x ∧ ⁅y, x⁆ ≠ x := by
  rw [isClassR_def]
  refine forall₂_congr fun x _ => ?_
  simp only [mem_bracketSubmodule_span_singleton_left, mem_bracketSubmodule_span_singleton_right,
    not_exists, forall_and]

/-- Elementwise form of Remark 2.2(1): in a class-`R` Leibniz algebra, no nonzero `x`
satisfies `⁅x, y⁆ = x` or `⁅y, x⁆ = x`. -/
theorem IsClassR.lie_ne_self (hR : IsClassR R L) {x : L} (hx0 : x ≠ 0) (y : L) :
    ⁅x, y⁆ ≠ x ∧ ⁅y, x⁆ ≠ x :=
  (isClassR_iff_lie_ne_self R L).mp hR x hx0 y

/-- Submodule form of Remark 2.2(1): for nonzero `x` in a class-`R` algebra,
`x ∉ [R∙x, L]` on the left. -/
theorem IsClassR.notMem_bracketSubmodule_left (hR : IsClassR R L) {x : L} (hx0 : x ≠ 0) :
    x ∉ bracketSubmodule R L (Submodule.span R {x}) ⊤ :=
  ((isClassR_def R L).mp hR x hx0).1

/-- Submodule form of Remark 2.2(1): for nonzero `x` in a class-`R` algebra,
`x ∉ [L, R∙x]` on the right. -/
theorem IsClassR.notMem_bracketSubmodule_right (hR : IsClassR R L) {x : L} (hx0 : x ≠ 0) :
    x ∉ bracketSubmodule R L ⊤ (Submodule.span R {x}) :=
  ((isClassR_def R L).mp hR x hx0).2

/-- Remark 2.2(1): every locally nilpotent Leibniz algebra belongs to class `R` (`L N ⊆ R`). -/
theorem isClassR_of_isLocallyNilpotent (hLN : IsLocallyNilpotent R L) : IsClassR R L := by
  classical
  rw [isClassR_iff_lie_ne_self]
  intro x hx0 y
  let T : Finset L := {x, y}
  let H : LeftLeibnizSubalgebra R L := LeftLeibnizSubalgebra.subalgebraSpan R L (T : Set L)
  have hxH : x ∈ H := LeftLeibnizSubalgebra.subset_subalgebraSpan
    (Finset.mem_coe.mpr (Finset.mem_insert_self x {y}))
  have hyH : y ∈ H := LeftLeibnizSubalgebra.subset_subalgebraSpan
    (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
  rw [isLocallyNilpotent_def] at hLN
  rcases isNilpotent_iff_twoSidedLowerCentralSeries.mp (hLN T) with ⟨c, hc⟩
  set x₀ : H := ⟨x, hxH⟩
  set y₀ : H := ⟨y, hyH⟩
  constructor
  · intro hxy
    have hiter : ∀ k : ℕ, x₀ ∈ twoSidedLowerCentralSeries R H k := by
      intro k
      induction k with
      | zero => rw [twoSidedLowerCentralSeries_zero]; exact mem_top _
      | succ k ih =>
        rw [twoSidedLowerCentralSeries_succ]
        have hmem : ⁅x₀, y₀⁆ ∈ idealBracket (twoSidedLowerCentralSeries R H k) ⊤ :=
          lie_mem_idealBracket ih (mem_top y₀)
        have hxy₀ : ⁅x₀, y₀⁆ = x₀ := Subtype.ext hxy
        rw [hxy₀] at hmem
        exact mem_sup.mpr ⟨0, zero_mem _, x₀, hmem, zero_add _⟩
    have hbot : x₀ ∈ (⊥ : LeftLeibnizIdeal R H) := hc ▸ hiter c
    exact hx0 (Subtype.ext_iff.mp (mem_bot.mp hbot))
  · intro hyx
    have hiter : ∀ k : ℕ, x₀ ∈ twoSidedLowerCentralSeries R H k := by
      intro k
      induction k with
      | zero => rw [twoSidedLowerCentralSeries_zero]; exact mem_top _
      | succ k ih =>
        rw [twoSidedLowerCentralSeries_succ]
        have hmem : ⁅y₀, x₀⁆ ∈ idealBracket ⊤ (twoSidedLowerCentralSeries R H k) :=
          lie_mem_idealBracket (mem_top y₀) ih
        have hyx₀ : ⁅y₀, x₀⁆ = x₀ := Subtype.ext hyx
        rw [hyx₀] at hmem
        exact mem_sup.mpr ⟨x₀, hmem, 0, zero_mem _, add_zero _⟩
    have hbot : x₀ ∈ (⊥ : LeftLeibnizIdeal R H) := hc ▸ hiter c
    exact hx0 (Subtype.ext_iff.mp (mem_bot.mp hbot))

/-- Bracket-submodule form of Remark 2.2(1): in a locally nilpotent Leibniz algebra,
no nonzero `x` lies in `[R∙x, L]` or `[L, R∙x]`. -/
theorem notMem_bracketSubmodule_of_isLocallyNilpotent (hLN : IsLocallyNilpotent R L) {x : L}
    (hx0 : x ≠ 0) :
    x ∉ bracketSubmodule R L (Submodule.span R {x}) ⊤ ∧
    x ∉ bracketSubmodule R L ⊤ (Submodule.span R {x}) :=
  have hR := isClassR_of_isLocallyNilpotent R L hLN
  ⟨hR.notMem_bracketSubmodule_left R L hx0, hR.notMem_bracketSubmodule_right R L hx0⟩

/-- Elementwise form of Remark 2.2(1): in a locally nilpotent Leibniz algebra,
`⁅x, y⁆ ≠ x` and `⁅y, x⁆ ≠ x` for every `x ≠ 0` and `y`. -/
theorem lie_ne_self_of_isLocallyNilpotent (hLN : IsLocallyNilpotent R L) {x : L} (hx0 : x ≠ 0)
    (y : L) : ⁅x, y⁆ ≠ x ∧ ⁅y, x⁆ ≠ x :=
  (isClassR_of_isLocallyNilpotent R L hLN).lie_ne_self R L hx0 y

/-- A simple left Leibniz algebra in the general (possibly non-Lie) sense: `[L, L] ≰ Leib(L)`
(so the Liezation `L ⧸ Leib(L)` is non-abelian) and the only two-sided ideals of `L` are `⊥`,
`leibnizKernelIdeal R L`, and `⊤`. On Lie algebras (`Leib(L) = ⊥`), this coincides with
non-abelian `IsSimple R L`; on non-Lie Leibniz algebras (such as `sl₂(ℚ) ⋉ ℚ²`), it captures
the canonical 3-ideal lattice `{⊥, Leib(L), ⊤}`. -/
def IsSimpleLeibniz : Prop :=
  ¬ (derivedIdeal R L ≤ leibnizKernelIdeal R L) ∧
    ∀ I : LeftLeibnizIdeal R L, I = ⊥ ∨ I = leibnizKernelIdeal R L ∨ I = ⊤

theorem isSimpleLeibniz_def :
    IsSimpleLeibniz R L ↔
      ¬ (derivedIdeal R L ≤ leibnizKernelIdeal R L) ∧
        ∀ I : LeftLeibnizIdeal R L, I = ⊥ ∨ I = leibnizKernelIdeal R L ∨ I = ⊤ :=
  Iff.rfl

/-- Every non-abelian ideal-simple (`IsSimple`) left Leibniz algebra is Leibniz-simple
(`IsSimpleLeibniz`). -/
theorem isSimpleLeibniz_of_isSimple (hS : IsSimple R L) (hNA : ¬ IsAbelian R L) :
    IsSimpleLeibniz R L := by
  have hS' := (isSimple_def R L).mp hS
  have hker_bot : leibnizKernelIdeal R L = ⊥ := by
    rcases hS'.2 (leibnizKernelIdeal R L) with hbot | htop
    · exact hbot
    · exfalso
      apply hNA
      rw [isAbelian_def, derivedSeries_one, ← idealBracket_top_top_eq_derivedIdeal]
      rw [← htop]
      exact idealBracket_leibnizKernelIdeal_left R L _
  rw [isSimpleLeibniz_def]
  refine ⟨?_, fun I => ?_⟩
  · rw [hker_bot]
    intro hle
    apply hNA
    rw [isAbelian_def, derivedSeries_one]
    exact le_antisymm hle bot_le
  · rcases hS'.2 I with hbot | htop
    · exact Or.inl hbot
    · exact Or.inr (Or.inr htop)

/-- On a Lie algebra (`Leib(L) = ⊥`), `IsSimpleLeibniz` coincides with non-abelian `IsSimple`. -/
theorem isSimpleLeibniz_iff_of_lie (hLie : leibnizKernelIdeal R L = ⊥) :
    IsSimpleLeibniz R L ↔ IsSimple R L ∧ ¬ IsAbelian R L := by
  constructor
  · intro hSL
    obtain ⟨hnder, hall⟩ := (isSimpleLeibniz_def R L).mp hSL
    have hNA : ¬ IsAbelian R L := by
      intro hAb
      apply hnder
      rw [hLie, ← derivedSeries_one, isAbelian_def.mp hAb]
    refine ⟨(isSimple_def R L).mpr ⟨?_, fun I => ?_⟩, hNA⟩
    · by_contra hss
      have hss' := not_nontrivial_iff_subsingleton.mp hss
      apply hNA
      rw [isAbelian_def, eq_bot_iff]
      intro x _
      rw [mem_bot]
      exact Subsingleton.elim x 0
    · rcases hall I with hbot | hker | htop
      · exact Or.inl hbot
      · exact Or.inl (hker.trans hLie)
      · exact Or.inr htop
  · rintro ⟨hS, hNA⟩
    exact isSimpleLeibniz_of_isSimple R L hS hNA

end ChainConditions

section ClassOperators

variable (R : Type u) [CommRing R]

/-- A class of left Leibniz algebras over `R` in universe `v`. -/
abbrev LeibnizClass :=
  ∀ (L : Type v) [LeftLeibnizRing L] [LeftLeibnizAlgebra R L], Prop

/-- Subalgebra closure operator `S X` (Section 2). -/
def SubClass (X : LeibnizClass.{u, v} R) : LeibnizClass.{u, v} R :=
  fun L _ _ =>
    ∃ (G : Type v) (_ : LeftLeibnizRing G) (_ : LeftLeibnizAlgebra R G)
      (H : LeftLeibnizSubalgebra R G), X G ∧ Nonempty (LeibnizEquiv R L H)

theorem subClass_def (X : LeibnizClass.{u, v} R) (L : Type v)
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] :
    SubClass R X L ↔
      ∃ (G : Type v) (_ : LeftLeibnizRing G) (_ : LeftLeibnizAlgebra R G)
        (H : LeftLeibnizSubalgebra R G), X G ∧ Nonempty (LeibnizEquiv R L H) :=
  Iff.rfl

/-- View a smaller subalgebra `H₁ ≤ H₂` stable under left and right brackets from `H₂` as a
two-sided ideal of `H₂`. -/
def subalgebraIdealOfLe {L : Type v} [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    {H₁ H₂ : LeftLeibnizSubalgebra R L} (_hle : H₁ ≤ H₂)
    (hleft : ∀ x ∈ H₁, ∀ y ∈ H₂, ⁅x, y⁆ ∈ H₁)
    (hright : ∀ x ∈ H₂, ∀ y ∈ H₁, ⁅x, y⁆ ∈ H₁) : LeftLeibnizIdeal R H₂ where
  toSubmodule :=
    { carrier := {x : H₂ | (x : L) ∈ H₁}
      zero_mem' := zero_mem H₁
      add_mem' := fun ha hb => add_mem ha hb
      smul_mem' := fun r _ ha => SMulMemClass.smul_mem r ha }
  lie_mem_left' := fun {x y} hx => hleft x.1 hx y.1 y.2
  lie_mem_right' := fun {x y} hy => hright x.1 x.2 y.1 hy

@[simp] theorem mem_subalgebraIdealOfLe {L : Type v} [LeftLeibnizRing L]
    [LeftLeibnizAlgebra R L] {H₁ H₂ : LeftLeibnizSubalgebra R L} (hle : H₁ ≤ H₂)
    {hleft : ∀ x ∈ H₁, ∀ y ∈ H₂, ⁅x, y⁆ ∈ H₁}
    {hright : ∀ x ∈ H₂, ∀ y ∈ H₁, ⁅x, y⁆ ∈ H₁} {x : H₂} :
    x ∈ subalgebraIdealOfLe R hle hleft hright ↔ (x : L) ∈ H₁ :=
  Iff.rfl

/-- Pullback of a smaller ideal `I ≤ J` of `L` as a two-sided ideal of `J`. -/
def idealOfLe {L : Type v} [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    {I J : LeftLeibnizIdeal R L} (_h : I ≤ J) : LeftLeibnizIdeal R J where
  toSubmodule :=
    { carrier := {x : J | (x : L) ∈ I}
      zero_mem' := zero_mem I
      add_mem' := fun ha hb => add_mem ha hb
      smul_mem' := fun r _ ha => SMulMemClass.smul_mem r ha }
  lie_mem_left' := fun {_ _} hx => I.lie_mem_left hx
  lie_mem_right' := fun {_ _} hy => I.lie_mem_right hy

@[simp] theorem mem_idealOfLe {L : Type v} [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    {I J : LeftLeibnizIdeal R L} (h : I ≤ J) {x : J} :
    x ∈ idealOfLe R h ↔ (x : L) ∈ I :=
  Iff.rfl

/-- Extension closure operator `E X` via finite subnormal series
`0 = H_0 ◁ H_1 ◁ ... ◁ H_n = L` with quotients `H_{i+1} / H_i ∈ X` (Section 2). -/
def ExtClass (X : LeibnizClass.{u, v} R) : LeibnizClass.{u, v} R :=
  fun L _ _ =>
    ∃ (n : ℕ) (H : Fin (n + 1) → LeftLeibnizSubalgebra R L),
      H 0 = ⊥ ∧ H (Fin.last n) = ⊤ ∧
      ∀ i : Fin n,
        ∃ (hle : H i.castSucc ≤ H i.succ)
          (hl : ∀ x ∈ H i.castSucc, ∀ y ∈ H i.succ, ⁅x, y⁆ ∈ H i.castSucc)
          (hr : ∀ x ∈ H i.succ, ∀ y ∈ H i.castSucc, ⁅x, y⁆ ∈ H i.castSucc),
          X (↥(H i.succ) ⧸ subalgebraIdealOfLe R hle hl hr)

theorem extClass_def (X : LeibnizClass.{u, v} R) (L : Type v)
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] :
    ExtClass R X L ↔
      ∃ (n : ℕ) (H : Fin (n + 1) → LeftLeibnizSubalgebra R L),
        H 0 = ⊥ ∧ H (Fin.last n) = ⊤ ∧
        ∀ i : Fin n,
          ∃ (hle : H i.castSucc ≤ H i.succ)
            (hl : ∀ x ∈ H i.castSucc, ∀ y ∈ H i.succ, ⁅x, y⁆ ∈ H i.castSucc)
            (hr : ∀ x ∈ H i.succ, ∀ y ∈ H i.castSucc, ⁅x, y⁆ ∈ H i.castSucc),
            X (↥(H i.succ) ⧸ subalgebraIdealOfLe R hle hl hr) :=
  Iff.rfl

/-- Section 2 identity `E U = solvable`: a left Leibniz algebra lies in the extension closure of
abelian algebras if and only if it is solvable. -/
theorem extClass_isAbelian_iff_isSolvable {L : Type v}
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] :
    ExtClass R (fun G _ _ => IsAbelian R G) L ↔ IsSolvable R L := by
  rw [extClass_def]
  constructor
  · rintro ⟨n, H, h0, hn, hstep⟩
    have hind : ∀ (k : ℕ) (hk : k ≤ n), IsSolvable R ↥(H ⟨k, Nat.lt_succ_of_le hk⟩) := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [isSolvable_def]
        refine ⟨1, eq_bot_iff.mpr fun x _ => ?_⟩
        have hxH : x.1 ∈ H 0 := x.2
        rw [h0, LeftLeibnizSubalgebra.mem_bot] at hxH
        exact LeftLeibnizIdeal.mem_bot.mpr (Subtype.ext hxH)
      | succ k ih =>
        intro hk
        have hk' : k < n := Nat.lt_of_succ_le hk
        let i : Fin n := ⟨k, hk'⟩
        have hsol_prev : IsSolvable R ↥(H i.castSucc) := ih (le_of_lt hk')
        rcases hstep i with ⟨hle, hl, hr, hab⟩
        let J := subalgebraIdealOfLe R hle hl hr
        let φ : LeibnizHom R ↥(H i.castSucc) ↥J :=
          { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            map_lie' := fun _ _ => rfl }
        have hφ : Function.Surjective φ := fun y =>
          ⟨⟨y.1.1, y.2⟩, Subtype.ext (Subtype.ext rfl)⟩
        have hJ : IsSolvable R ↥J := isSolvable_of_surjective hφ hsol_prev
        exact isSolvable_of_ideal_and_quotient J hJ hab.isSolvable
    have htop : IsSolvable R ↥(H (Fin.last n)) := hind n le_rfl
    let ψ : LeibnizHom R ↥(H (Fin.last n)) L :=
      { toFun := Subtype.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        map_lie' := fun _ _ => rfl }
    have hψ : Function.Surjective ψ := fun x =>
      ⟨⟨x, by rw [hn]; exact LeftLeibnizSubalgebra.mem_top x⟩, rfl⟩
    exact isSolvable_of_surjective hψ htop
  · intro hsol
    rcases isSolvable_def.mp hsol with ⟨n, hn⟩
    let Hseq : Fin (n + 1) → LeftLeibnizSubalgebra R L :=
      fun i => (derivedSeries R L (n - i.1)).toLeftLeibnizSubalgebra
    refine ⟨n, Hseq, ?_, ?_, ?_⟩
    · simp [Hseq, hn]
      rfl
    · simp [Hseq]
      rfl
    · intro i
      have hi : i.1 < n := i.2
      have hsucc_eq : n - i.castSucc.1 = (n - i.succ.1) + 1 := by
        change n - i.1 = (n - (i.1 + 1)) + 1; omega
      have hle : Hseq i.castSucc ≤ Hseq i.succ := fun _ hx =>
        derivedSeries_antitone (by change n - (i.1 + 1) ≤ n - i.1; omega) hx
      have hl : ∀ x ∈ Hseq i.castSucc, ∀ y ∈ Hseq i.succ, ⁅x, y⁆ ∈ Hseq i.castSucc :=
        fun _ hx _ _ => LeftLeibnizIdeal.lie_mem_left _ hx
      have hr : ∀ x ∈ Hseq i.succ, ∀ y ∈ Hseq i.castSucc, ⁅x, y⁆ ∈ Hseq i.castSucc :=
        fun _ _ _ hy => LeftLeibnizIdeal.lie_mem_right _ hy
      refine ⟨hle, hl, hr, ?_⟩
      rw [isAbelian_iff_bracket_eq_zero]
      intro a b
      induction a using Quotient.inductionOn' with
      | _ a =>
        induction b using Quotient.inductionOn' with
        | _ b =>
          change (subalgebraIdealOfLe R hle hl hr).mkQ ⁅a, b⁆ = 0
          rw [LeftLeibnizIdeal.mkQ_eq_zero_iff, mem_subalgebraIdealOfLe]
          change ⁅(a : L), (b : L)⁆ ∈ derivedSeries R L (n - i.castSucc.1)
          rw [hsucc_eq, derivedSeries_succ]
          exact LeftLeibnizIdeal.lie_mem_idealBracket a.2 b.2

/-- Residual closure operator `R X` modulo `Leib(L)` (Section 2). -/
def ResClass (X : LeibnizClass.{u, v} R) : LeibnizClass.{u, v} R :=
  fun L _ _ =>
    ∃ (ι : Type v) (I : ι → LeftLeibnizIdeal R L),
      (∀ α : ι, X (L ⧸ I α)) ∧
      (⨅ α : ι, I α) = leibnizKernelIdeal R L

theorem resClass_def (X : LeibnizClass.{u, v} R) (L : Type v)
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] :
    ResClass R X L ↔
      ∃ (ι : Type v) (I : ι → LeftLeibnizIdeal R L),
        (∀ α : ι, X (L ⧸ I α)) ∧
        (⨅ α : ι, I α) = leibnizKernelIdeal R L :=
  Iff.rfl

/-- Quotient closure operator `X^Q` (Section 2). -/
def QuotClass (X : LeibnizClass.{u, v} R) : LeibnizClass.{u, v} R :=
  fun L _ _ => ∀ I : LeftLeibnizIdeal R L, X (L ⧸ I)

theorem quotClass_def (X : LeibnizClass.{u, v} R) (L : Type v)
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] :
    QuotClass R X L ↔ ∀ I : LeftLeibnizIdeal R L, X (L ⧸ I) :=
  Iff.rfl

/-- A class `X` is `E`-closed if `E X = X` (Section 2). -/
def IsEClosed (X : LeibnizClass.{u, v} R) : Prop :=
  ∀ (L : Type v) [LeftLeibnizRing L] [LeftLeibnizAlgebra R L], ExtClass R X L ↔ X L

theorem isEClosed_def (X : LeibnizClass.{u, v} R) :
    IsEClosed R X ↔
      ∀ (L : Type v) [LeftLeibnizRing L] [LeftLeibnizAlgebra R L], ExtClass R X L ↔ X L :=
  Iff.rfl

/-- A class `X` is `R`-closed if `R X = X` (Section 2). -/
def IsRClosed (X : LeibnizClass.{u, v} R) : Prop :=
  ∀ (L : Type v) [LeftLeibnizRing L] [LeftLeibnizAlgebra R L], ResClass R X L ↔ X L

theorem isRClosed_def (X : LeibnizClass.{u, v} R) :
    IsRClosed R X ↔
      ∀ (L : Type v) [LeftLeibnizRing L] [LeftLeibnizAlgebra R L], ResClass R X L ↔ X L :=
  Iff.rfl

/-- A class `X` is `Q`-closed if `X^Q = X` (Section 2). -/
def IsQClosed (X : LeibnizClass.{u, v} R) : Prop :=
  ∀ (L : Type v) [LeftLeibnizRing L] [LeftLeibnizAlgebra R L], QuotClass R X L ↔ X L

theorem isQClosed_def (X : LeibnizClass.{u, v} R) :
    IsQClosed R X ↔
      ∀ (L : Type v) [LeftLeibnizRing L] [LeftLeibnizAlgebra R L], QuotClass R X L ↔ X L :=
  Iff.rfl

/-- Every algebra in `X^Q` lies in `X`, via the quotient by `⊥`. -/
theorem quotClass_self {X : LeibnizClass.{u, v} R}
    (hinv : ∀ (A B : Type v) [LeftLeibnizRing A] [LeftLeibnizAlgebra R A]
      [LeftLeibnizRing B] [LeftLeibnizAlgebra R B], LeibnizEquiv R A B → X A → X B)
    {L : Type v} [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hQ : QuotClass R X L) : X L :=
  hinv _ L LeftLeibnizIdeal.quotEquivOfBot ((quotClass_def R X L).mp hQ ⊥)

/-- Monotonicity of `QuotClass`: if `X ⊆ Y`, then `X^Q ⊆ Y^Q`. -/
theorem quotClass_mono {X Y : LeibnizClass.{u, v} R}
    (hXY : ∀ (L : Type v) [LeftLeibnizRing L] [LeftLeibnizAlgebra R L], X L → Y L)
    {L : Type v} [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hX : QuotClass R X L) : QuotClass R Y L :=
  fun I => hXY _ ((quotClass_def R X L).mp hX I)

end ClassOperators

section QuasiArtinianDefs

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Left quasi-Artinian Leibniz algebra (`q min-◁_l`, Definition 3.1). -/
def IsLeftQuasiArtinian : Prop :=
  ∀ I : ℕ → LeftLeibnizIdeal R L, Antitone I →
    ∃ m_l : ℕ, ∀ n : ℕ,
      idealBracket (derivedSeries R L m_l) (I m_l) ≤ I n

theorem isLeftQuasiArtinian_def :
    IsLeftQuasiArtinian R L ↔
      ∀ I : ℕ → LeftLeibnizIdeal R L, Antitone I →
        ∃ m_l : ℕ, ∀ n : ℕ,
          idealBracket (derivedSeries R L m_l) (I m_l) ≤ I n :=
  Iff.rfl

/-- Right quasi-Artinian Leibniz algebra (`q min-◁_r`, Definition 3.1). -/
def IsRightQuasiArtinian : Prop :=
  ∀ I : ℕ → LeftLeibnizIdeal R L, Antitone I →
    ∃ m_r : ℕ, ∀ n : ℕ,
      idealBracket (I m_r) (derivedSeries R L m_r) ≤ I n

theorem isRightQuasiArtinian_def :
    IsRightQuasiArtinian R L ↔
      ∀ I : ℕ → LeftLeibnizIdeal R L, Antitone I →
        ∃ m_r : ℕ, ∀ n : ℕ,
          idealBracket (I m_r) (derivedSeries R L m_r) ≤ I n :=
  Iff.rfl

/-- Quasi-Artinian Leibniz algebra (`q min-◁`, Definition 3.1): both left and right
quasi-Artinian. -/
def IsQuasiArtinian : Prop :=
  IsLeftQuasiArtinian R L ∧ IsRightQuasiArtinian R L

theorem isQuasiArtinian_def :
    IsQuasiArtinian R L ↔ IsLeftQuasiArtinian R L ∧ IsRightQuasiArtinian R L :=
  Iff.rfl

/-- Common-index characterization of quasi-Artinian Leibniz algebras. -/
theorem isQuasiArtinian_iff_exists_common :
    IsQuasiArtinian R L ↔
      ∀ I : ℕ → LeftLeibnizIdeal R L, Antitone I →
        ∃ s : ℕ,
          (∀ n : ℕ, idealBracket (derivedSeries R L s) (I s) ≤ I n) ∧
          (∀ n : ℕ, idealBracket (I s) (derivedSeries R L s) ≤ I n) := by
  rw [isQuasiArtinian_def]
  constructor
  · rintro ⟨hL, hR⟩ I hI
    rcases hL I hI with ⟨ml, hml⟩
    rcases hR I hI with ⟨mr, hmr⟩
    refine ⟨max ml mr, fun n => ?_, fun n => ?_⟩
    · exact le_trans (idealBracket_mono (derivedSeries_antitone (le_max_left ml mr))
        (hI (le_max_left ml mr))) (hml n)
    · exact le_trans (idealBracket_mono (hI (le_max_right ml mr))
        (derivedSeries_antitone (le_max_right ml mr))) (hmr n)
  · intro h
    exact ⟨fun I hI => let ⟨s, hs, _⟩ := h I hI; ⟨s, hs⟩,
      fun I hI => let ⟨s, _, hs⟩ := h I hI; ⟨s, hs⟩⟩

/-- Remark 3.2(4): `L` is quasi-Artinian iff for every descending chain `(I_i)` there exists `s`
with `[L^(s), I_s] ≤ ⨅ i, I_i` and `[I_s, L^(s)] ≤ ⨅ i, I_i`. -/
theorem isQuasiArtinian_iff_le_iInf :
    IsQuasiArtinian R L ↔
      ∀ I : ℕ → LeftLeibnizIdeal R L, Antitone I →
        ∃ s : ℕ,
          idealBracket (derivedSeries R L s) (I s) ≤ (⨅ n : ℕ, I n) ∧
          idealBracket (I s) (derivedSeries R L s) ≤ (⨅ n : ℕ, I n) := by
  rw [isQuasiArtinian_iff_exists_common]
  refine forall₂_congr fun I _ => exists_congr fun s => ?_
  simp only [le_iInf_iff]

/-- Positive-integer variant of Remark 3.2(4): `L` is quasi-Artinian iff for every descending chain
`(I_i)` there exists `0 < s` with `[L^(s), I_s] ≤ ⨅ i, I_i` and `[I_s, L^(s)] ≤ ⨅ i, I_i`. -/
theorem isQuasiArtinian_iff_pos_le_iInf :
    IsQuasiArtinian R L ↔
      ∀ I : ℕ → LeftLeibnizIdeal R L, Antitone I →
        ∃ s : ℕ, 0 < s ∧
          idealBracket (derivedSeries R L s) (I s) ≤ (⨅ n : ℕ, I n) ∧
          idealBracket (I s) (derivedSeries R L s) ≤ (⨅ n : ℕ, I n) := by
  rw [isQuasiArtinian_iff_le_iInf]
  constructor
  · intro h I hI
    rcases h I hI with ⟨s, hL, hR⟩
    refine ⟨s + 1, Nat.succ_pos s, ?_, ?_⟩
    · exact le_trans (idealBracket_mono (derivedSeries_antitone (Nat.le_succ s))
        (hI (Nat.le_succ s))) hL
    · exact le_trans (idealBracket_mono (hI (Nat.le_succ s))
        (derivedSeries_antitone (Nat.le_succ s))) hR
  · intro h I hI
    rcases h I hI with ⟨s, _, hL, hR⟩
    exact ⟨s, hL, hR⟩

/-- Remark 3.2(1): every Artinian Leibniz algebra is quasi-Artinian. -/
theorem IsArtinianLeibniz.isQuasiArtinian (hArt : IsArtinianLeibniz R L) :
    IsQuasiArtinian R L := by
  rw [isQuasiArtinian_iff_exists_common]
  rw [isArtinianLeibniz_iff_antitone_terminates] at hArt
  intro I hI
  rcases hArt I hI with ⟨m, hm⟩
  refine ⟨m, fun n => ?_, fun n => ?_⟩
  · rcases le_total m n with hmn | hnm
    · rw [hm n hmn]; exact idealBracket_le_right _ _
    · exact le_trans (idealBracket_le_right _ _) (hI hnm)
  · rcases le_total m n with hmn | hnm
    · rw [hm n hmn]; exact idealBracket_le_left _ _
    · exact le_trans (idealBracket_le_left _ _) (hI hnm)

end QuasiArtinianDefs

section FiniteDim

variable (K : Type u) (L : Type v) [Field K] [LeftLeibnizRing L] [LeftLeibnizAlgebra K L]
  [FiniteDimensional K L]

/-- Remark 3.2(2) (first part): any finite-dimensional Leibniz algebra over a field is
Artinian. -/
theorem isArtinianLeibniz_of_finiteDimensional :
    IsArtinianLeibniz K L := by
  rw [isArtinianLeibniz_iff_antitone_terminates]
  intro I hI
  let f : ℕ → ℕ := fun n => Module.finrank K (I n).toSubmodule
  have hf : Antitone f := fun a b hab => Submodule.finrank_mono (hI hab)
  have hrange : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  rcases Nat.sInf_mem hrange with ⟨m, hm_eq⟩
  refine ⟨m, fun n hmn => ?_⟩
  have hle_sub : (I n).toSubmodule ≤ (I m).toSubmodule := hI hmn
  have hfr_le : f n ≤ f m := hf hmn
  have hfr_ge : f m ≤ f n := hm_eq ▸ Nat.sInf_le ⟨n, rfl⟩
  have hsub_eq : (I n).toSubmodule = (I m).toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq hle_sub (Nat.le_antisymm hfr_le hfr_ge)
  exact LeftLeibnizIdeal.toSubmodule_injective hsub_eq

/-- Remark 3.2(2) (second part): any finite-dimensional Leibniz algebra over a field is
quasi-Artinian. -/
theorem isQuasiArtinian_of_finiteDimensional :
    IsQuasiArtinian K L :=
  (isArtinianLeibniz_of_finiteDimensional K L).isQuasiArtinian

end FiniteDim

section Section5Defs

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- A subalgebra `H` is a 2-step subideal (`H ◁ K ◁ L`, an ideal of an ideal of `L`,
Section 5). -/
def IsTwoStepSubideal (H : LeftLeibnizSubalgebra R L) : Prop :=
  ∃ K : LeftLeibnizIdeal R L, H ≤ K.toLeftLeibnizSubalgebra ∧
    ∀ x ∈ K, ∀ y ∈ H, ⁅x, y⁆ ∈ H ∧ ⁅y, x⁆ ∈ H

theorem isTwoStepSubideal_def (H : LeftLeibnizSubalgebra R L) :
    IsTwoStepSubideal R L H ↔
      ∃ K : LeftLeibnizIdeal R L, H ≤ K.toLeftLeibnizSubalgebra ∧
        ∀ x ∈ K, ∀ y ∈ H, ⁅x, y⁆ ∈ H ∧ ⁅y, x⁆ ∈ H :=
  Iff.rfl

/-- Characterization of 2-step subideals `H ◁ K ◁ L` as images of two-sided ideals `J` of an
ideal `K` of `L`. -/
theorem isTwoStepSubideal_iff_exists_ideal (H : LeftLeibnizSubalgebra R L) :
    IsTwoStepSubideal R L H ↔
      ∃ K : LeftLeibnizIdeal R L, ∃ J : LeftLeibnizIdeal R K,
        J.toLeftLeibnizSubalgebra.map K.incl = H := by
  rw [isTwoStepSubideal_def]
  constructor
  · rintro ⟨K, hHK, hinv⟩
    let J : LeftLeibnizIdeal R K :=
      { toSubmodule :=
          { carrier := {x : K | (x : L) ∈ H}
            zero_mem' := zero_mem H
            add_mem' := fun ha hb => add_mem ha hb
            smul_mem' := fun r _ ha => SMulMemClass.smul_mem r ha }
        lie_mem_left' := fun {x y} hx => (hinv y.1 y.2 x.1 hx).2
        lie_mem_right' := fun {x y} hy => (hinv x.1 x.2 y.1 hy).1 }
    refine ⟨K, J, ?_⟩
    ext z
    rw [LeftLeibnizSubalgebra.mem_map]
    exact ⟨fun ⟨w, hw, h⟩ => by rw [← h, LeftLeibnizIdeal.incl_apply]; exact hw,
      fun hz => ⟨⟨z, hHK hz⟩, hz, rfl⟩⟩
  · rintro ⟨K, J, rfl⟩
    refine ⟨K, ?_, ?_⟩
    · intro z hz
      rw [LeftLeibnizSubalgebra.mem_map] at hz
      rcases hz with ⟨w, _, rfl⟩
      exact w.2
    · intro x hx y hy
      rw [LeftLeibnizSubalgebra.mem_map] at hy
      rcases hy with ⟨w, hw, rfl⟩
      rw [LeftLeibnizSubalgebra.mem_map]
      refine ⟨⟨⁅⟨x, hx⟩, w⁆, J.lie_mem_right hw, rfl⟩,
        ⟨⁅w, ⟨x, hx⟩⁆, J.lie_mem_left hw, rfl⟩⟩

/-- Ascending chain condition on 2-step subideals (`H ◁ K ◁ L`, Proposition 5.2). -/
def HasAccTwoStepSubideals : Prop :=
  WellFoundedGT {H : LeftLeibnizSubalgebra R L // IsTwoStepSubideal R L H}

theorem hasAccTwoStepSubideals_def :
    HasAccTwoStepSubideals R L ↔
      WellFoundedGT {H : LeftLeibnizSubalgebra R L // IsTwoStepSubideal R L H} :=
  Iff.rfl

/-- Monotone-chain characterization of `HasAccTwoStepSubideals`. -/
theorem hasAccTwoStepSubideals_iff_monotone_terminates :
    HasAccTwoStepSubideals R L ↔
      ∀ H : ℕ → LeftLeibnizSubalgebra R L, Monotone H → (∀ n : ℕ, IsTwoStepSubideal R L (H n)) →
        ∃ m : ℕ, ∀ n : ℕ, m ≤ n → H n = H m := by
  rw [hasAccTwoStepSubideals_def, wellFoundedGT_iff_monotone_terminates]
  constructor
  · intro h H hH hsub
    rcases h (fun n => ⟨H n, hsub n⟩) (fun a b hab => hH hab) with ⟨m, hm⟩
    exact ⟨m, fun n hn => congrArg Subtype.val (hm n hn)⟩
  · intro h J hJ
    rcases h (fun n => (J n).1) (fun a b hab => hJ hab) (fun n => (J n).2) with ⟨m, hm⟩
    exact ⟨m, fun n hn => Subtype.ext (hm n hn)⟩

/-- Descending chain condition on 2-step subideals (`H ◁ K ◁ L`, Proposition 5.2). -/
def HasDccTwoStepSubideals : Prop :=
  WellFoundedLT {H : LeftLeibnizSubalgebra R L // IsTwoStepSubideal R L H}

theorem hasDccTwoStepSubideals_def :
    HasDccTwoStepSubideals R L ↔
      WellFoundedLT {H : LeftLeibnizSubalgebra R L // IsTwoStepSubideal R L H} :=
  Iff.rfl

/-- Antitone-chain characterization of `HasDccTwoStepSubideals`. -/
theorem hasDccTwoStepSubideals_iff_antitone_terminates :
    HasDccTwoStepSubideals R L ↔
      ∀ H : ℕ → LeftLeibnizSubalgebra R L, Antitone H → (∀ n : ℕ, IsTwoStepSubideal R L (H n)) →
        ∃ m : ℕ, ∀ n : ℕ, m ≤ n → H n = H m := by
  rw [hasDccTwoStepSubideals_def, wellFoundedLT_iff_antitone_terminates]
  constructor
  · intro h H hH hsub
    rcases h (fun n => ⟨H n, hsub n⟩) (fun a b hab => hH hab) with ⟨m, hm⟩
    exact ⟨m, fun n hn => congrArg Subtype.val (hm n hn)⟩
  · intro h J hJ
    rcases h (fun n => (J n).1) (fun a b hab => hJ hab) (fun n => (J n).2) with ⟨m, hm⟩
    exact ⟨m, fun n hn => Subtype.ext (hm n hn)⟩

/-- The `Leib(L)`-socle component `S₂` (Definition 5.4): supremum of all minimal nonzero
two-sided ideals of `L` contained in `Leib(L)` (equivalently, simple `A`-submodules of `Leib(L)`
for any complement `A` of `Leib(L)`). -/
def leibnizKernelSocle : LeftLeibnizIdeal R L :=
  sSup {M : LeftLeibnizIdeal R L | IsAtom M ∧ M ≤ leibnizKernelIdeal R L}

theorem leibnizKernelSocle_def :
    leibnizKernelSocle R L =
      sSup {M : LeftLeibnizIdeal R L | IsAtom M ∧ M ≤ leibnizKernelIdeal R L} := by
  unfold leibnizKernelSocle; rfl

theorem leibnizKernelSocle_le_leibnizKernelIdeal :
    leibnizKernelSocle R L ≤ leibnizKernelIdeal R L := by
  rw [leibnizKernelSocle_def]
  exact sSup_le fun _ hM => hM.2

/-- The Lie-quotient socle in `L / Leib(L)` (Definition 5.4): supremum of all simple two-sided
ideals of `L / Leib(L)`. -/
def liezationSocle : LeftLeibnizIdeal R (L ⧸ leibnizKernelIdeal R L) :=
  sSup {I : LeftLeibnizIdeal R (L ⧸ leibnizKernelIdeal R L) | IsSimple R I}

theorem liezationSocle_def :
    liezationSocle R L =
      sSup {I : LeftLeibnizIdeal R (L ⧸ leibnizKernelIdeal R L) | IsSimple R I} := by
  unfold liezationSocle; rfl

/-- The Lie-complement socle component `S₁(A)` (Definition 5.4): sum of all simple two-sided
ideals of a subalgebra `A` (intended as a Lie complement `L = A ⊕ Leib(L)` from Remark 5.3(1)),
viewed as a subalgebra of `L`. -/
def lieComplSocle (A : LeftLeibnizSubalgebra R L) : LeftLeibnizSubalgebra R L :=
  (sSup {I : LeftLeibnizIdeal R ↥A | IsSimple R I}).toLeftLeibnizSubalgebra.map A.incl

theorem lieComplSocle_def (A : LeftLeibnizSubalgebra R L) :
    lieComplSocle R L A =
      (sSup {I : LeftLeibnizIdeal R ↥A | IsSimple R I}).toLeftLeibnizSubalgebra.map A.incl := by
  unfold lieComplSocle; rfl

theorem lieComplSocle_le (A : LeftLeibnizSubalgebra R L) :
    lieComplSocle R L A ≤ A := by
  intro x hx
  rw [lieComplSocle_def, LeftLeibnizSubalgebra.mem_map] at hx
  rcases hx with ⟨a, _, rfl⟩
  exact a.2

/-- **Definition 5.4 (socle of a complemented Leibniz algebra)**: Given a subalgebra `A`
(intended as a Lie complement `L = A ⊕ Leib(L)` in Remark 5.3(1)), `leibnizSocle R L A` is the
subalgebra `S := S₁ + S₂`, where `S₁ = lieComplSocle R L A` is the sum of simple ideals of `A`
and `S₂ = leibnizKernelSocle R L` is the sum of minimal nonzero ideals of `L` inside `Leib(L)`
(equivalently, simple `A`-submodules of `Leib(L)`). -/
def leibnizSocle (A : LeftLeibnizSubalgebra R L) : LeftLeibnizSubalgebra R L where
  toSubmodule := (lieComplSocle R L A).toSubmodule ⊔ (leibnizKernelSocle R L).toSubmodule
  lie_mem' := by
    intro x y hx hy
    rcases Submodule.mem_sup.mp hx with ⟨a₁, ha₁, k₁, hk₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨a₂, ha₂, k₂, hk₂, rfl⟩
    have hk₁_ker : k₁ ∈ leibnizKernel R L :=
      (LeftLeibnizAlgebra.mem_leibnizKernelIdeal R L).mp
        (leibnizKernelSocle_le_leibnizKernelIdeal R L hk₁)
    rw [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add,
      lie_eq_zero_of_mem_leibnizKernel hk₁_ker, add_zero]
    exact Submodule.add_mem_sup
      ((lieComplSocle R L A).lie_mem ha₁ ha₂)
      ((leibnizKernelSocle R L).lie_mem_right hk₂)

theorem leibnizSocle_toSubmodule (A : LeftLeibnizSubalgebra R L) :
    (leibnizSocle R L A).toSubmodule =
      (lieComplSocle R L A).toSubmodule ⊔ (leibnizKernelSocle R L).toSubmodule := by
  unfold leibnizSocle; rfl

theorem mem_leibnizSocle_iff (A : LeftLeibnizSubalgebra R L) {x : L} :
    x ∈ leibnizSocle R L A ↔
      ∃ a ∈ lieComplSocle R L A, ∃ k ∈ leibnizKernelSocle R L, a + k = x := by
  change x ∈ (leibnizSocle R L A).toSubmodule ↔ _
  rw [leibnizSocle_toSubmodule, Submodule.mem_sup]
  rfl

/-- Prime Leibniz algebra (Definition 5.6(i)): `Leib(L)` is a prime two-sided ideal of `L`
(i.e. `Leib(L) ≠ ⊤` and `[h₁, h₂] ≤ Leib(L)` implies `h₁ ≤ Leib(L)` or `h₂ ≤ Leib(L)`). -/
def IsPrimeLeibniz : Prop :=
  (leibnizKernelIdeal R L).IsPrime

theorem isPrimeLeibniz_def :
    IsPrimeLeibniz R L ↔ (leibnizKernelIdeal R L).IsPrime :=
  Iff.rfl

/-- Semiprime Leibniz algebra (Definition 5.6(iii)): `Leib(L)` is a semiprime two-sided ideal
of `L` (i.e. `Leib(L) ≠ ⊤` and `[h, h] ≤ Leib(L)` implies `h ≤ Leib(L)`). -/
def IsSemiprimeLeibniz : Prop :=
  (leibnizKernelIdeal R L).IsSemiprime

theorem isSemiprimeLeibniz_def :
    IsSemiprimeLeibniz R L ↔ (leibnizKernelIdeal R L).IsSemiprime :=
  Iff.rfl

private theorem leibnizKernelIdeal_ne_top_iff :
    leibnizKernelIdeal R L ≠ ⊤ ↔ Nontrivial L := by
  constructor
  · intro hne
    by_contra hss
    apply hne
    exact eq_top_iff.mpr fun x _ => by
      have := not_nontrivial_iff_subsingleton.mp hss
      rw [Subsingleton.elim x 0]
      exact zero_mem _
  · intro hnt htop
    have h0 : ∀ x y : L, ⁅x, y⁆ = 0 := fun x y => by
      have hx : x ∈ leibnizKernel R L :=
        (LeftLeibnizAlgebra.mem_leibnizKernelIdeal R L).mp (htop ▸ mem_top x)
      exact lie_eq_zero_of_mem_leibnizKernel hx y
    have hk : leibnizKernelIdeal R L = ⊥ := by
      apply toSubmodule_injective
      rw [leibnizKernelIdeal_toSubmodule, bot_toSubmodule, leibnizKernel_def,
        Submodule.span_eq_bot]
      rintro _ ⟨x, rfl⟩
      exact h0 x x
    rw [hk] at htop
    rcases exists_pair_ne L with ⟨a, b, hab⟩
    have ha : a = 0 := mem_bot.mp (htop.symm ▸ mem_top a)
    have hb : b = 0 := mem_bot.mp (htop.symm ▸ mem_top b)
    exact hab (ha.trans hb.symm)

/-- Expanded characterization of `IsPrimeLeibniz` with `Nontrivial L`. -/
theorem isPrimeLeibniz_iff :
    IsPrimeLeibniz R L ↔
      Nontrivial L ∧ ∀ h₁ h₂ : LeftLeibnizIdeal R L,
        idealBracket h₁ h₂ ≤ leibnizKernelIdeal R L →
        h₁ ≤ leibnizKernelIdeal R L ∨ h₂ ≤ leibnizKernelIdeal R L := by
  rw [isPrimeLeibniz_def, LeftLeibnizIdeal.isPrime_def, leibnizKernelIdeal_ne_top_iff]

/-- Expanded characterization of `IsSemiprimeLeibniz` with `Nontrivial L`. -/
theorem isSemiprimeLeibniz_iff :
    IsSemiprimeLeibniz R L ↔
      Nontrivial L ∧ ∀ h : LeftLeibnizIdeal R L,
        idealBracket h h ≤ leibnizKernelIdeal R L → h ≤ leibnizKernelIdeal R L := by
  rw [isSemiprimeLeibniz_def, LeftLeibnizIdeal.isSemiprime_def, leibnizKernelIdeal_ne_top_iff]

/-- Maximal two-sided ideal of `L` (Definition 5.6(v)). -/
def IsMaximalIdeal (J : LeftLeibnizIdeal R L) : Prop :=
  IsCoatom J

theorem isMaximalIdeal_def (J : LeftLeibnizIdeal R L) :
    IsMaximalIdeal R L J ↔ IsCoatom J :=
  Iff.rfl

theorem isMaximalIdeal_iff (J : LeftLeibnizIdeal R L) :
    IsMaximalIdeal R L J ↔
      J ≠ ⊤ ∧ ∀ I : LeftLeibnizIdeal R L, J ≤ I → I ≤ ⊤ → J = I ∨ I = ⊤ := by
  change (J ≠ ⊤ ∧ ∀ I : LeftLeibnizIdeal R L, J < I → I = ⊤) ↔ _
  refine and_congr_right fun _ => ?_
  constructor
  · intro h I hJI _
    rcases eq_or_lt_of_le hJI with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (h I hlt)
  · intro h I hlt
    rcases h I (le_of_lt hlt) le_top with rfl | htop
    · exact False.elim (lt_irrefl _ hlt)
    · exact htop

end Section5Defs

end Papers.arxiv_2605_29865
