module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, "Turn Complexity and
   Bounded Languages", arXiv:2608.24259, https://arxiv.org/abs/2608.24259, DOI:
   https://doi.org/10.4204/EPTCS.451.18. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
public import Papers.arxiv_2608_24259.PDA

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Semilinear Min/Max Slices, Linear Projections, and Linear Growth

This module formalizes Lemmas 1 and 2 from Section 2.2 of Giovanni Pighizzini, *Turn Complexity
and Bounded Languages* (`arXiv:2608.24259`), built directly on Mathlib's `IsLinearSet` and
`IsSemilinearSet`:

- `minSlice`, `maxSlice`, `weightedImage`: the constructions of `Lemma \ref{lemma:minSemilinear}`
  (`main.tex:374–392`).
- `lemma_minSemilinear_min`, `lemma_minSemilinear_max`, `lemma_minSemilinear_linear`,
  `lemma_minSemilinear_semilinear`: `Lemma \ref{lemma:minSemilinear}`.
- `semilinearFun`: the partial-to-total function `f_S` of `Lemma \ref{lemma:linearGrow}`
  (`main.tex:423–439`).
- `semilinearFun_isBigO_linear`, `lemma_linearGrow`: `Lemma \ref{lemma:linearGrow}` showing that
  any unbounded function represented by a functional semilinear subset of `ℕ × ℕ` belongs to
  `O(n) \ o(n)`.
-/

public section

namespace Papers.arxiv_2608_24259

open Asymptotics Filter Set Pointwise

/-! ### `Lemma \ref{lemma:minSemilinear}` (`main.tex:374–392`) -/

/-- The minimum first-coordinate slice `S_min` (`main.tex:380–381`). -/
def minSlice {ι : Type*} (S : Set (ℕ × (ι → ℕ))) : Set (ℕ × (ι → ℕ)) :=
  {p ∈ S | ∀ k : ℕ, (k, p.2) ∈ S → p.1 ≤ k}

theorem mem_minSlice_iff {ι : Type*} {S : Set (ℕ × (ι → ℕ))} {p : ℕ × (ι → ℕ)} :
    p ∈ minSlice S ↔ p ∈ S ∧ ∀ k : ℕ, (k, p.2) ∈ S → p.1 ≤ k := Iff.rfl

/-- The maximum first-coordinate slice `S_max` (`main.tex:384–385`). -/
def maxSlice {ι : Type*} (S : Set (ℕ × (ι → ℕ))) : Set (ℕ × (ι → ℕ)) :=
  {p ∈ S | ∀ k : ℕ, (k, p.2) ∈ S → k ≤ p.1}

theorem mem_maxSlice_iff {ι : Type*} {S : Set (ℕ × (ι → ℕ))} {p : ℕ × (ι → ℕ)} :
    p ∈ maxSlice S ↔ p ∈ S ∧ ∀ k : ℕ, (k, p.2) ∈ S → k ≤ p.1 := Iff.rfl

/-- The weighted projection `T = {(i₀, ∑ j, α j * i_j) | (i₀, i) ∈ S}` (`main.tex:389`). -/
def weightedImage {ι : Type*} [Fintype ι] (α : ι → ℕ) (S : Set (ℕ × (ι → ℕ))) : Set (ℕ × ℕ) :=
  {q | ∃ p ∈ S, q = (p.1, ∑ j : ι, α j * p.2 j)}

theorem mem_weightedImage_iff {ι : Type*} [Fintype ι] {α : ι → ℕ} {S : Set (ℕ × (ι → ℕ))}
    {q : ℕ × ℕ} :
    q ∈ weightedImage α S ↔ ∃ p ∈ S, q = (p.1, ∑ j : ι, α j * p.2 j) := Iff.rfl

private def weightedHom {ι : Type*} [Fintype ι] (α : ι → ℕ) : (ℕ × (ι → ℕ)) →+ (ℕ × ℕ) where
  toFun p := (p.1, ∑ j : ι, α j * p.2 j)
  map_zero' := by simp
  map_add' p q := by
    ext
    · rfl
    · simp only [Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- `Lemma \ref{lemma:minSemilinear}` (part 1, `S_min`, `main.tex:378–382`):
if `S ⊆ ℕ × ℕ^ι` is semilinear (with `ι` finite), then `minSlice S` is semilinear. -/
theorem lemma_minSemilinear_min {ι : Type*} [Finite ι] {S : Set (ℕ × (ι → ℕ))}
    (hS : IsSemilinearSet S) : IsSemilinearSet (minSlice S) := by
  let projS : ((ℕ × (ι → ℕ)) × (ℕ × ℕ)) →+ (ℕ × (ι → ℕ)) :=
    { toFun := fun z ↦ (z.2.1, z.1.2)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let lhsHom : ((ℕ × (ι → ℕ)) × (ℕ × ℕ)) →+ ℕ :=
    { toFun := fun z ↦ z.2.1 + z.2.2
      map_zero' := rfl
      map_add' := fun x y ↦ by dsimp; omega }
  let rhsHom : ((ℕ × (ι → ℕ)) × (ℕ × ℕ)) →+ ℕ :=
    { toFun := fun z ↦ z.1.1
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hpre : IsSemilinearSet (projS ⁻¹' S) := hS.preimage projS
  have heq : IsSemilinearSet {z : (ℕ × (ι → ℕ)) × (ℕ × ℕ) | 1 + lhsHom z = 0 + rhsHom z} :=
    isSemilinearSet_setOfPred_eq 1 0 lhsHom rhsHom
  have hdom : IsSemilinearSet (Prod.fst '' (projS ⁻¹' S ∩
      {z : (ℕ × (ι → ℕ)) × (ℕ × ℕ) | 1 + lhsHom z = 0 + rhsHom z})) :=
    (hpre.inter heq).image (AddMonoidHom.fst (ℕ × (ι → ℕ)) (ℕ × ℕ))
  convert hS.sdiff hdom using 1
  ext ⟨i₀, x⟩
  simp only [minSlice, mem_ofPred_eq, Set.mem_sdiff, mem_image, mem_inter_iff, mem_preimage,
    Prod.exists, projS, lhsHom, rhsHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    zero_add]
  constructor
  · rintro ⟨hmem, hmin⟩
    refine ⟨hmem, ?_⟩
    rintro ⟨a, y, k, d, ⟨hk, hkd⟩, hpair⟩
    cases hpair
    have hle := hmin k hk
    omega
  · rintro ⟨hmem, hno⟩
    refine ⟨hmem, fun k hk ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    refine hno ⟨i₀, x, k, i₀ - k - 1, ⟨hk, by omega⟩, rfl⟩

/-- `Lemma \ref{lemma:minSemilinear}` (part 1, `S_max`, `main.tex:378–386`):
if `S ⊆ ℕ × ℕ^ι` is semilinear (with `ι` finite), then `maxSlice S` is semilinear. -/
theorem lemma_minSemilinear_max {ι : Type*} [Finite ι] {S : Set (ℕ × (ι → ℕ))}
    (hS : IsSemilinearSet S) : IsSemilinearSet (maxSlice S) := by
  let projS : ((ℕ × (ι → ℕ)) × (ℕ × ℕ)) →+ (ℕ × (ι → ℕ)) :=
    { toFun := fun z ↦ (z.2.1, z.1.2)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let lhsHom : ((ℕ × (ι → ℕ)) × (ℕ × ℕ)) →+ ℕ :=
    { toFun := fun z ↦ z.1.1 + z.2.2
      map_zero' := rfl
      map_add' := fun x y ↦ by dsimp; omega }
  let rhsHom : ((ℕ × (ι → ℕ)) × (ℕ × ℕ)) →+ ℕ :=
    { toFun := fun z ↦ z.2.1
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hpre : IsSemilinearSet (projS ⁻¹' S) := hS.preimage projS
  have heq : IsSemilinearSet {z : (ℕ × (ι → ℕ)) × (ℕ × ℕ) | 1 + lhsHom z = 0 + rhsHom z} :=
    isSemilinearSet_setOfPred_eq 1 0 lhsHom rhsHom
  have hdom : IsSemilinearSet (Prod.fst '' (projS ⁻¹' S ∩
      {z : (ℕ × (ι → ℕ)) × (ℕ × ℕ) | 1 + lhsHom z = 0 + rhsHom z})) :=
    (hpre.inter heq).image (AddMonoidHom.fst (ℕ × (ι → ℕ)) (ℕ × ℕ))
  convert hS.sdiff hdom using 1
  ext ⟨i₀, x⟩
  simp only [maxSlice, mem_ofPred_eq, Set.mem_sdiff, mem_image, mem_inter_iff, mem_preimage,
    Prod.exists, projS, lhsHom, rhsHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    zero_add]
  constructor
  · rintro ⟨hmem, hmax⟩
    refine ⟨hmem, ?_⟩
    rintro ⟨a, y, k, d, ⟨hk, hkd⟩, hpair⟩
    cases hpair
    have hle := hmax k hk
    omega
  · rintro ⟨hmem, hno⟩
    refine ⟨hmem, fun k hk ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    refine hno ⟨i₀, x, k, k - i₀ - 1, ⟨hk, by omega⟩, rfl⟩

/-- `Lemma \ref{lemma:minSemilinear}` (part 2, linear case, `main.tex:387–390`):
weighted linear projection preserves linearity. -/
theorem lemma_minSemilinear_linear {ι : Type*} [Fintype ι] (α : ι → ℕ)
    {S : Set (ℕ × (ι → ℕ))} (hS : IsLinearSet S) : IsLinearSet (weightedImage α S) := by
  have himg : weightedImage α S = (weightedHom α) '' S := by
    ext q
    simp [weightedImage, weightedHom, eq_comm]
  rw [himg]
  exact hS.image (weightedHom α)

/-- `Lemma \ref{lemma:minSemilinear}` (part 2, semilinear case, `main.tex:387–390`):
weighted linear projection preserves semilinearity. -/
theorem lemma_minSemilinear_semilinear {ι : Type*} [Fintype ι] (α : ι → ℕ)
    {S : Set (ℕ × (ι → ℕ))} (hS : IsSemilinearSet S) : IsSemilinearSet (weightedImage α S) := by
  have himg : weightedImage α S = (weightedHom α) '' S := by
    ext q
    simp [weightedImage, weightedHom, eq_comm]
  rw [himg]
  exact hS.image (weightedHom α)

/-- Convenience specialization of `lemma_minSemilinear_max` to `S ⊆ ℕ × ℕ` (used in `th:lowerBound`
and `th:accept`). -/
theorem isSemilinearSet_maxSlice_pair {S : Set (ℕ × ℕ)} (hS : IsSemilinearSet S) :
    IsSemilinearSet {p : ℕ × ℕ | p ∈ S ∧ ∀ k : ℕ, (k, p.2) ∈ S → k ≤ p.1} := by
  let e : (ℕ × (Fin 1 → ℕ)) ≃+ (ℕ × ℕ) :=
    { toFun := fun p ↦ (p.1, p.2 0)
      invFun := fun q ↦ (q.1, fun _ ↦ q.2)
      left_inv := fun ⟨a, f⟩ ↦ by ext <;> simp [Fin.eq_zero]
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hS' : IsSemilinearSet (e.symm '' S) := hS.image e.symm
  have hmax := lemma_minSemilinear_max hS'
  convert hmax.image e using 1
  ext ⟨i₀, n⟩
  simp only [mem_image, maxSlice, mem_ofPred_eq, e, AddEquiv.coe_mk,
    Equiv.coe_fn_mk, AddEquiv.symm_mk, Equiv.coe_fn_symm_mk]
  constructor
  · rintro ⟨hmem, hmax⟩
    refine ⟨(i₀, fun _ ↦ n), ⟨⟨(i₀, n), hmem, rfl⟩, ?_⟩, rfl⟩
    rintro k ⟨⟨b, m⟩, hbm, hpair⟩
    have hb : b = k := congrArg Prod.fst hpair
    have hm : m = n := congrFun (congrArg Prod.snd hpair) 0
    subst hb; subst hm
    exact hmax b hbm
  · rintro ⟨⟨a, f⟩, ⟨⟨⟨b, m⟩, hbm, hbf⟩, hmaxf⟩, haf⟩
    have ha : a = i₀ := congrArg Prod.fst haf
    have hf : f 0 = n := congrArg Prod.snd haf
    have hba : b = a := congrArg Prod.fst hbf
    have hmf : (fun _ : Fin 1 ↦ m) = f := congrArg Prod.snd hbf
    have hmn : m = n := by rw [← hf, ← hmf]
    subst ha; subst hba; subst hmn
    refine ⟨hbm, fun k hk ↦ ?_⟩
    have hmem' : (k, f) ∈
        (fun q : ℕ × ℕ ↦ (q.1, fun _ : Fin 1 ↦ q.2)) '' S :=
      ⟨(k, m), hk, Prod.ext rfl hmf⟩
    exact hmaxf k hmem'

/-! ### `Lemma \ref{lemma:linearGrow}` (`main.tex:423–439`) -/

/-- A subset `S ⊆ ℕ × ℕ` is functional in its second coordinate if each `n` has at most one `i₀`
with `(i₀, n) ∈ S`. -/
def IsFunctionalInSnd (S : Set (ℕ × ℕ)) : Prop :=
  ∀ n i₁ i₂ : ℕ, (i₁, n) ∈ S → (i₂, n) ∈ S → i₁ = i₂

theorem isFunctionalInSnd_iff {S : Set (ℕ × ℕ)} :
    IsFunctionalInSnd S ↔ ∀ n i₁ i₂ : ℕ, (i₁, n) ∈ S → (i₂, n) ∈ S → i₁ = i₂ := Iff.rfl

/-- The function `f_S : ℕ → ℕ` associated with `S ⊆ ℕ × ℕ` in `Lemma \ref{lemma:linearGrow}`
(`main.tex:428–432`): `f_S(n) = i₀` if `(i₀, n) ∈ S`, and `0` otherwise. -/
noncomputable def semilinearFun (S : Set (ℕ × ℕ)) (n : ℕ) : ℕ :=
  by
    classical
    exact if h : ∃ i₀ : ℕ, (i₀, n) ∈ S then h.choose else 0

/-- If `S` is functional in its second coordinate and `(i₀, n) ∈ S`, then
`semilinearFun S n = i₀`. -/
theorem semilinearFun_eq_of_mem {S : Set (ℕ × ℕ)} (hfunc : IsFunctionalInSnd S)
    {i₀ n : ℕ} (hmem : (i₀, n) ∈ S) : semilinearFun S n = i₀ := by
  classical
  have hex : ∃ i : ℕ, (i, n) ∈ S := ⟨i₀, hmem⟩
  simp only [semilinearFun, hex, ↓reduceDIte]
  exact hfunc n hex.choose i₀ hex.choose_spec hmem

/-- If no `i₀` satisfies `(i₀, n) ∈ S`, then `semilinearFun S n = 0`. -/
theorem semilinearFun_eq_zero_of_forall_notMem {S : Set (ℕ × ℕ)} {n : ℕ}
    (hno : ∀ i₀ : ℕ, (i₀, n) ∉ S) : semilinearFun S n = 0 := by
  classical
  have hnot : ¬ ∃ i : ℕ, (i, n) ∈ S := by simpa using hno
  simp [semilinearFun, hnot]

private lemma linear_set_linear_bound {T : Set (ℕ × ℕ)} (hT : IsLinearSet T)
    (hfunc : IsFunctionalInSnd T) :
    ∃ C₀ C₁ : ℕ, ∀ p ∈ T, p.1 ≤ C₀ + C₁ * p.2 := by
  rw [isLinearSet_iff] at hT
  rcases hT with ⟨a, t, rfl⟩
  have hper : ∀ v ∈ t, v.2 = 0 → v.1 = 0 := by
    intro v hv hv2
    have h0 : a ∈ a +ᵥ (AddSubmonoid.closure (t : Set (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
      ⟨0, zero_mem _, by simp⟩
    have h1 : a + v ∈ a +ᵥ (AddSubmonoid.closure (t : Set (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
      ⟨v, AddSubmonoid.subset_closure hv, by simp⟩
    have hpair : (a.1 + v.1, a.2) = a + v := by ext <;> simp [hv2]
    have heq := hfunc a.2 (a.1 + v.1) a.1 (hpair.symm ▸ h1) h0
    omega
  refine ⟨a.1, t.sup Prod.fst, ?_⟩
  rintro p ⟨u, hu, rfl⟩
  simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add]
  suffices h : u.1 ≤ t.sup Prod.fst * u.2 by
    calc a.1 + u.1 ≤ a.1 + t.sup Prod.fst * u.2 := Nat.add_le_add_left h a.1
      _ ≤ a.1 + t.sup Prod.fst * (a.2 + u.2) := by
          gcongr
          omega
  induction hu using AddSubmonoid.closure_induction with
  | mem v hv =>
    by_cases hv2 : v.2 = 0
    · rw [hper v hv hv2]
      exact Nat.zero_le _
    · have hv2_pos : 1 ≤ v.2 := Nat.pos_of_ne_zero hv2
      have hv1 : v.1 ≤ t.sup Prod.fst := Finset.le_sup (f := Prod.fst) hv
      calc v.1 ≤ t.sup Prod.fst * 1 := by simpa using hv1
        _ ≤ t.sup Prod.fst * v.2 := Nat.mul_le_mul_left _ hv2_pos
  | zero => simp
  | add x y _ _ ihx ihy =>
    simp only [Prod.fst_add, Prod.snd_add, mul_add]
    omega

/-- Any function represented by a functional semilinear subset `S ⊆ ℕ × ℕ` grows at most linearly
(`f_S(n) = O(n)`). -/
theorem semilinearFun_isBigO_linear {S : Set (ℕ × ℕ)} (hS : IsSemilinearSet S)
    (hfunc : IsFunctionalInSnd S) :
    (fun n : ℕ ↦ (semilinearFun S n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  classical
  rw [isSemilinearSet_iff] at hS
  rcases hS with ⟨F, hF, rfl⟩
  have hcomp : ∀ T ∈ F, ∃ C₀ C₁ : ℕ, ∀ p ∈ T, p.1 ≤ C₀ + C₁ * p.2 := by
    intro T hTF
    refine linear_set_linear_bound (hF T hTF) ?_
    intro n i₁ i₂ h₁ h₂
    exact hfunc n i₁ i₂ ⟨T, hTF, h₁⟩ ⟨T, hTF, h₂⟩
  choose C₀ C₁ hC using hcomp
  let B₀ : ℕ := F.attach.sup fun T ↦ C₀ T.1 T.2
  let B₁ : ℕ := F.attach.sup fun T ↦ C₁ T.1 T.2
  rw [Asymptotics.isBigO_iff]
  refine ⟨((B₀ + B₁ : ℕ) : ℝ), Filter.eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩⟩
  simp only [Real.norm_natCast]
  suffices hnat : semilinearFun (⋃₀ (F : Set (Set (ℕ × ℕ)))) n ≤ (B₀ + B₁) * n by
    exact_mod_cast hnat
  by_cases hex : ∃ i₀ : ℕ, (i₀, n) ∈ ⋃₀ (F : Set (Set (ℕ × ℕ)))
  · rcases hex with ⟨i₀, hi₀⟩
    rw [semilinearFun_eq_of_mem hfunc hi₀]
    rcases hi₀ with ⟨T, hTF, hp⟩
    have hle := hC T hTF (i₀, n) hp
    have hB0 : C₀ T hTF ≤ B₀ := Finset.le_sup (f := fun X : {X // X ∈ F} ↦ C₀ X.1 X.2)
      (Finset.mem_attach F ⟨T, hTF⟩)
    have hB1 : C₁ T hTF ≤ B₁ := Finset.le_sup (f := fun X : {X // X ∈ F} ↦ C₁ X.1 X.2)
      (Finset.mem_attach F ⟨T, hTF⟩)
    calc i₀ ≤ C₀ T hTF + C₁ T hTF * n := hle
      _ ≤ B₀ + B₁ * n := by gcongr
      _ ≤ B₀ * n + B₁ * n := by
          have : B₀ ≤ B₀ * n := Nat.le_mul_of_pos_right B₀ (by omega)
          omega
      _ = (B₀ + B₁) * n := by rw [Nat.add_mul]
  · push Not at hex
    rw [semilinearFun_eq_zero_of_forall_notMem hex]
    exact Nat.zero_le _

/-- `Lemma \ref{lemma:linearGrow}` (`main.tex:423–439`): if `S ⊆ ℕ × ℕ` is semilinear and
functional in its second coordinate, and `f_S(n) ∉ O(1)`, then `f_S(n) ∈ O(n) \ o(n)`. -/
theorem lemma_linearGrow {S : Set (ℕ × ℕ)} (hS : IsSemilinearSet S)
    (hfunc : IsFunctionalInSnd S)
    (hunb : ¬ ((fun n : ℕ ↦ (semilinearFun S n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)))) :
    ((fun n : ℕ ↦ (semilinearFun S n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
    ¬ ((fun n : ℕ ↦ (semilinearFun S n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ))) := by
  refine ⟨semilinearFun_isBigO_linear hS hfunc, ?_⟩
  rw [isBigO_one_iff_bounded] at hunb
  push Not at hunb
  rw [isSemilinearSet_iff] at hS
  rcases hS with ⟨F, hF, hFeq⟩
  -- Some linear component `T ∈ F` has unbounded first coordinate.
  have hexT : ∃ T ∈ F, ∀ B : ℕ, ∃ p ∈ T, B < p.1 := by
    by_contra hAll
    push Not at hAll
    choose B hB using hAll
    let M : ℕ := F.attach.sup fun T ↦ B T.1 T.2
    rcases hunb M with ⟨n, hn⟩
    have hex : ∃ i₀ : ℕ, (i₀, n) ∈ S := by
      by_contra hno
      push Not at hno
      rw [semilinearFun_eq_zero_of_forall_notMem hno] at hn
      omega
    rcases hex with ⟨i₀, hi₀⟩
    rw [semilinearFun_eq_of_mem hfunc hi₀] at hn
    rw [hFeq] at hi₀
    rcases hi₀ with ⟨T, hTF, hp⟩
    have hle := hB T hTF (i₀, n) hp
    have hBM : B T hTF ≤ M := Finset.le_sup (f := fun X : {X // X ∈ F} ↦ B X.1 X.2)
      (Finset.mem_attach F ⟨T, hTF⟩)
    omega
  rcases hexT with ⟨T, hTF, hTunb⟩
  have hTlin := hF T hTF
  rw [isLinearSet_iff] at hTlin
  rcases hTlin with ⟨a, t, rfl⟩
  -- Some period vector `v ∈ t` must have `v.1 > 0`.
  have hexv : ∃ v ∈ t, 0 < v.1 := by
    by_contra hzero
    push Not at hzero
    rcases hTunb a.1 with ⟨p, ⟨u, hu, rfl⟩, hgt⟩
    have hu1 : u.1 = 0 := by
      clear hgt
      induction hu using AddSubmonoid.closure_induction with
      | mem v hv =>
        have := hzero v hv
        omega
      | zero => rfl
      | add x y _ _ ihx ihy =>
        simp only [Prod.fst_add, ihx, ihy, add_zero]
    simp [hu1] at hgt
  rcases hexv with ⟨v, hv, hv1⟩
  -- Functionality forces `v.2 > 0`.
  have hv2 : 0 < v.2 := by
    by_contra hv2_zero
    have hv2_eq : v.2 = 0 := by omega
    have ha_mem : a ∈ S := hFeq ▸ ⟨_, hTF, ⟨0, zero_mem _, by simp⟩⟩
    have hav_mem : a + v ∈ S :=
      hFeq ▸ ⟨_, hTF, ⟨v, AddSubmonoid.subset_closure hv, by simp⟩⟩
    have hpair : (a.1 + v.1, a.2) = a + v := by ext <;> simp [hv2_eq]
    have heq := hfunc a.2 (a.1 + v.1) a.1 (hpair.symm ▸ hav_mem) ha_mem
    omega
  -- Along the arithmetic progression `n_k = a.2 + k * v.2`, `f_S(n_k) = a.1 + k * v.1`.
  intro hlo
  rw [Asymptotics.isLittleO_iff] at hlo
  have hc_pos : (0 : ℝ) < (v.1 : ℝ) / (2 * (v.2 : ℝ)) := by positivity
  rcases Filter.eventually_atTop.1 (hlo hc_pos) with ⟨N, hN⟩
  let k : ℕ := max N (a.2 + 1)
  let n : ℕ := a.2 + k * v.2
  have hn_ge : N ≤ n := by
    have hk1 : N ≤ k := le_max_left _ _
    have hv2_ge : 1 ≤ v.2 := hv2
    calc N ≤ k := hk1
      _ = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * v.2 := Nat.mul_le_mul_left k hv2_ge
      _ ≤ a.2 + k * v.2 := Nat.le_add_left _ _
  have hmem : (a.1 + k * v.1, n) ∈ S := by
    rw [hFeq]
    refine ⟨_, hTF, ⟨k • v, nsmul_mem (AddSubmonoid.subset_closure hv) k, ?_⟩⟩
    ext <;> simp [n, vadd_eq_add]
  have hf_eq : semilinearFun S n = a.1 + k * v.1 := semilinearFun_eq_of_mem hfunc hmem
  have hbound := hN n hn_ge
  rw [hf_eq] at hbound
  simp only [Real.norm_natCast] at hbound
  have hv2_r : (0 : ℝ) < (v.2 : ℝ) := by exact_mod_cast hv2
  have hmul : ((a.1 + k * v.1 : ℕ) : ℝ) * (2 * (v.2 : ℝ)) ≤ (v.1 : ℝ) * (n : ℝ) := by
    have h2v2 : (0 : ℝ) < 2 * (v.2 : ℝ) := by positivity
    have := (le_div_iff₀ h2v2).1 (by
      simpa only [div_mul_eq_mul_div] using hbound)
    linarith
  have hnat_ineq : (a.1 + k * v.1) * (2 * v.2) ≤ v.1 * (a.2 + k * v.2) := by
    have : ((a.1 + k * v.1 : ℕ) : ℝ) * ((2 * v.2 : ℕ) : ℝ) ≤
        (v.1 : ℝ) * ((a.2 + k * v.2 : ℕ) : ℝ) := by
      simp only [n] at hmul
      push_cast at hmul ⊢
      exact hmul
    exact_mod_cast this
  have hka : a.2 < k := Nat.lt_of_succ_le (le_max_right N (a.2 + 1))
  have hprod_lt : v.1 * a.2 < v.1 * (k * v.2) := by
    refine Nat.mul_lt_mul_of_pos_left ?_ hv1
    calc a.2 < k := hka
      _ = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * v.2 := Nat.mul_le_mul_left k hv2
  nlinarith

end Papers.arxiv_2608_24259
