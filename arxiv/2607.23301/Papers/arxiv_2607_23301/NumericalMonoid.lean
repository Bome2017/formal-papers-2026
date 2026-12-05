module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anwita Bhowmik, Salvatore Tringali, "On the
   automorphisms of numerical power monoids", arXiv:2607.23301,
   https://arxiv.org/abs/2607.23301. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23301.Autocorrelation
public import TauCeti.NumberTheory.NumericalSemigroup.Basic
public import Mathlib.Data.Finset.Max

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Rigidity of Automorphisms of Numerical Power Monoids

This module formalizes Section 3 (`sec_03.tex`) of Bhowmik and
Tringali (`arXiv:2607.23301`), establishing the rigidity lemmas for automorphisms of the reduced
finitary power monoid $\mathcal{P}_{\mathrm{fin}, 0}(H)$ of a numerical monoid $H$:

1. **Maximum API**: `natMax` and `rawNatMax` on `ReducedFinAddPowerMonoid S` ($S \le \mathbb{N}$)
   and `ReducedFinAddPowerMonoid ℕ`, with `@[simp]` lemmas for $0$, $\{0, x\}$, `+`, and `•`.
2. **Triviality of pullbacks** (Lemma 3.1): Every automorphism $f$ of
   $\mathcal{P}_{\mathrm{fin}, 0}(H)$ has trivial pullback
   $\mathrm{addPullback}(f) = \mathrm{id}_H$, equivalently $f(\{0, x\}) = \{0, x\}$ for $x \in H$.
3. **Preservation of maxima** (Lemma 3.2): $\max f(A) = \max A$ for every
   $A \in \mathcal{P}_{\mathrm{fin}, 0}(H)$.
4. **Conductor lower bound & three-element seed rigidity** (Lemma 3.3): For a proper numerical
   monoid $H \neq \mathbb{N}$, the conductor satisfies $c \ge 2$; if $f$ fails to fix
   $E_\alpha = \{0, \alpha, \alpha + 1\}$ for some $\alpha \ge c$, then $H = \mathbb{N}$ and
   $f(E_\alpha) = \{0, 1, \alpha + 1\}$.
5. **Fixed interval-union sets** (Lemma 3.4): If $f$ fixes $\{0, c + 2, c + 3\}$, then $f$ fixes
   $\{0, \alpha, \alpha + 1\}$ for all $\alpha \ge c + 2$ and hence fixes
   $\{0\} \cup [a, na + \frac{1}{2}n(n + 1)]$ for all $a \ge c + 2$ and $n \ge a + 1$.
6. **Global rigidity from a single seed** (Lemma 3.5): If $f$ fixes $\{0, c + 2, c + 3\}$, then
   $f = \mathrm{id}$.

## Main declarations

- `Papers.arxiv_2607_23301.natMax`, `Papers.arxiv_2607_23301.rawNatMax`: maximum natural-number
  element of an element of `ReducedFinAddPowerMonoid S` or `ReducedFinAddPowerMonoid ℕ`.
- `Papers.arxiv_2607_23301.addPullback_eq_refl_of_isNumericalSemigroup`,
  `Papers.arxiv_2607_23301.apply_pair_eq_of_isNumericalSemigroup`: Lemma 3.1.
- `Papers.arxiv_2607_23301.natMax_apply_eq_of_isNumericalSemigroup`: Lemma 3.2.
- `Papers.arxiv_2607_23301.two_le_numericalConductor_of_ne_top`: conductor lower bound $c \ge 2$
  for $S \neq \top$.
- `Papers.arxiv_2607_23301.tripleSeed`,
  `Papers.arxiv_2607_23301.eq_top_and_apply_tripleSeed_of_ne`: Lemma 3.3.
- `Papers.arxiv_2607_23301.zeroUnionIcc`,
  `Papers.arxiv_2607_23301.apply_zeroUnionIcc_eq_of_fix_seed`: Lemma 3.4.
- `Papers.arxiv_2607_23301.eq_refl_of_fix_seed`: Lemma 3.5.

## Source correspondence

- Source file: `sec_03.tex` (Section 3, lines 1–248)
  - `\label{lem:two-element-sets-are-fixed}` (Lemma 3.1):
    `addPullback_eq_refl_of_isNumericalSemigroup`, `apply_pair_eq_of_isNumericalSemigroup`.
  - `\label{lem:max-is-preserved}` (Lemma 3.2): `natMax_apply_eq_of_isNumericalSemigroup`.
  - `sec_03.tex:57`: `two_le_numericalConductor_of_ne_top`.
  - `\label{lem:3-element-sets}` (Lemma 3.3): `tripleSeed`, `eq_top_and_apply_tripleSeed_of_ne`.
  - `\label{lem:sets-fixed-by-f}` (Lemma 3.4): `zeroUnionIcc`, `apply_zeroUnionIcc_eq_of_fix_seed`.
  - `\label{lem:fix-one-to-fix-them-all}` (Lemma 3.5): `eq_refl_of_fix_seed`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23301

open scoped Pointwise
open ReducedFinAddPowerMonoid

section MaximumAPI

/-- Maximum natural-number element of `A : ReducedFinAddPowerMonoid S` for `S : AddSubmonoid ℕ`. -/
noncomputable def natMax {S : AddSubmonoid ℕ} (A : ReducedFinAddPowerMonoid S) : ℕ :=
  (A.coe_finite.image Subtype.val).toFinset.max' ⟨0, by simp [A.zero_mem]⟩

/-- Maximum element of `A : ReducedFinAddPowerMonoid ℕ`. -/
noncomputable def rawNatMax (A : ReducedFinAddPowerMonoid ℕ) : ℕ :=
  A.coe_finite.toFinset.max' ⟨0, A.coe_finite.mem_toFinset.mpr A.zero_mem⟩

/-- `natMax A` is the value of an element of `A`. -/
lemma natMax_mem_image {S : AddSubmonoid ℕ} (A : ReducedFinAddPowerMonoid S) :
    natMax A ∈ Subtype.val '' (A : Set S) :=
  (A.coe_finite.image Subtype.val).mem_toFinset.mp
    (Finset.max'_mem (A.coe_finite.image Subtype.val).toFinset ⟨0, by simp [A.zero_mem]⟩)

/-- `natMax A` belongs to the ambient submonoid `S`. -/
lemma natMax_mem {S : AddSubmonoid ℕ} (A : ReducedFinAddPowerMonoid S) : natMax A ∈ S := by
  obtain ⟨x, _, hx⟩ := natMax_mem_image A; exact hx ▸ x.2

/-- Every element of `A` has value at most `natMax A`. -/
lemma le_natMax {S : AddSubmonoid ℕ} {A : ReducedFinAddPowerMonoid S} {x : S} (hx : x ∈ A) :
    (x : ℕ) ≤ natMax A :=
  Finset.le_max' _ (x : ℕ) ((A.coe_finite.image Subtype.val).mem_toFinset.mpr ⟨x, hx, rfl⟩)

/-- Characterization of `natMax A` as the largest natural-number value in `A`. -/
lemma natMax_eq_of_mem_of_forall_le {S : AddSubmonoid ℕ} {A : ReducedFinAddPowerMonoid S}
    {m : ℕ} (hm : m ∈ Subtype.val '' (A : Set S)) (hle : ∀ x ∈ A, (x : ℕ) ≤ m) :
    natMax A = m :=
  le_antisymm (by obtain ⟨x, hx, hxeq⟩ := natMax_mem_image A; exact hxeq ▸ hle x hx)
    (by obtain ⟨x, hx, rfl⟩ := hm; exact le_natMax hx)

/-- `natMax` of `{0}` is `0`. -/
@[simp]
lemma natMax_zero {S : AddSubmonoid ℕ} : natMax (0 : ReducedFinAddPowerMonoid S) = 0 :=
  natMax_eq_of_mem_of_forall_le ⟨0, mem_zero_iff.mpr rfl, rfl⟩ fun _ hx ↦ by
    simp [mem_zero_iff.mp hx]

/-- `natMax` of `{0, x}` is `(x : ℕ)`. -/
@[simp]
lemma natMax_pair {S : AddSubmonoid ℕ} (x : S) : natMax (pair x) = (x : ℕ) :=
  natMax_eq_of_mem_of_forall_le ⟨x, mem_pair_iff.mpr (Or.inr rfl), rfl⟩ fun _ hy ↦ by
    rcases mem_pair_iff.mp hy with rfl | rfl; exacts [Nat.zero_le _, le_rfl]

/-- `natMax` is additive on `ReducedFinAddPowerMonoid S`. -/
@[simp]
lemma natMax_add {S : AddSubmonoid ℕ} (A B : ReducedFinAddPowerMonoid S) :
    natMax (A + B) = natMax A + natMax B := by
  obtain ⟨a, ha, haval⟩ := natMax_mem_image A; obtain ⟨b, hb, hbval⟩ := natMax_mem_image B
  refine natMax_eq_of_mem_of_forall_le
    ⟨a + b, mem_add.mpr ⟨a, ha, b, hb, rfl⟩, by simp [haval, hbval]⟩ ?_
  intro _ hz; obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
  exact Nat.add_le_add (le_natMax hx) (le_natMax hy)

/-- `natMax` commutes with natural-number scalar multiplication. -/
@[simp]
lemma natMax_nsmul {S : AddSubmonoid ℕ} (n : ℕ) (A : ReducedFinAddPowerMonoid S) :
    natMax (n • A) = n * natMax A := by
  induction n with | zero => simp | succ n ih => rw [succ_nsmul, natMax_add, ih, Nat.succ_mul]

/-- `rawNatMax A` belongs to `A`. -/
@[simp]
lemma rawNatMax_mem (A : ReducedFinAddPowerMonoid ℕ) : rawNatMax A ∈ A :=
  A.coe_finite.mem_toFinset.mp
    (Finset.max'_mem A.coe_finite.toFinset ⟨0, A.coe_finite.mem_toFinset.mpr A.zero_mem⟩)

/-- Every element of `A : ReducedFinAddPowerMonoid ℕ` is at most `rawNatMax A`. -/
lemma le_rawNatMax {A : ReducedFinAddPowerMonoid ℕ} {x : ℕ} (hx : x ∈ A) : x ≤ rawNatMax A :=
  Finset.le_max' _ x (A.coe_finite.mem_toFinset.mpr hx)

/-- Characterization of `rawNatMax A` as the maximum element of `A`. -/
lemma rawNatMax_eq_of_mem_of_forall_le {A : ReducedFinAddPowerMonoid ℕ} {m : ℕ}
    (hm : m ∈ A) (hle : ∀ x ∈ A, x ≤ m) : rawNatMax A = m :=
  le_antisymm (hle _ (rawNatMax_mem A)) (le_rawNatMax hm)

/-- `rawNatMax` of `{0}` is `0`. -/
@[simp]
lemma rawNatMax_zero : rawNatMax (0 : ReducedFinAddPowerMonoid ℕ) = 0 :=
  rawNatMax_eq_of_mem_of_forall_le (mem_zero_iff.mpr rfl) fun _ hx ↦ by rw [mem_zero_iff.mp hx]

/-- `rawNatMax` of `{0, x}` is `x`. -/
@[simp]
lemma rawNatMax_pair (x : ℕ) : rawNatMax (pair x) = x :=
  rawNatMax_eq_of_mem_of_forall_le (mem_pair_iff.mpr (Or.inr rfl)) fun _ hy ↦ by
    rcases mem_pair_iff.mp hy with rfl | rfl; exacts [Nat.zero_le _, le_rfl]

/-- `rawNatMax` is additive on `ReducedFinAddPowerMonoid ℕ`. -/
@[simp]
lemma rawNatMax_add (A B : ReducedFinAddPowerMonoid ℕ) :
    rawNatMax (A + B) = rawNatMax A + rawNatMax B := by
  refine rawNatMax_eq_of_mem_of_forall_le
    (mem_add.mpr ⟨rawNatMax A, rawNatMax_mem A, rawNatMax B, rawNatMax_mem B, rfl⟩) ?_
  intro _ hz; obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
  exact Nat.add_le_add (le_rawNatMax hx) (le_rawNatMax hy)

/-- `rawNatMax` commutes with natural-number scalar multiplication. -/
@[simp]
lemma rawNatMax_nsmul (n : ℕ) (A : ReducedFinAddPowerMonoid ℕ) :
    rawNatMax (n • A) = n * rawNatMax A := by
  induction n with | zero => simp | succ n ih => rw [succ_nsmul, rawNatMax_add, ih, Nat.succ_mul]

end MaximumAPI

section PullbackAndMax

private lemma injective_nsmul_of_ne_zero {S : AddSubmonoid ℕ} {a : S} (ha : a ≠ 0) :
    Function.Injective (fun n : ℕ ↦ n • a) := fun _ _ hrs ↦
  Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero fun h0 ↦ ha (Subtype.ext h0))
    (by simpa using congrArg Subtype.val hrs)

private lemma exists_infinite_order_of_isNumericalSemigroup {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : ∃ a : S, ¬ IsOfFinAddOrder a := by
  obtain ⟨d, hd, _⟩ := hS.exists_pos
  refine ⟨⟨d, hd⟩, ?_⟩; rw [isOfFinAddOrder_iff_nsmul_eq_zero]; rintro ⟨n, _, hna⟩
  have hval : n * d = 0 := by simpa using congrArg Subtype.val hna
  rcases mul_eq_zero.mp hval with rfl | rfl <;> omega

/-- **Lemma 3.1 (pullback formulation)**: If $S$ is a
numerical semigroup and $f$ is an automorphism of $\mathcal{P}_{\mathrm{fin}, 0}(S)$, then the
additive pullback of $f$ is the identity on $S$. -/
theorem addPullback_eq_refl_of_isNumericalSemigroup {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (f : AddAut (ReducedFinAddPowerMonoid S)) :
    addPullback f = Equiv.refl S := by
  set g := addPullback f
  have hcross : ∀ a b : S, a ≠ 0 → b ≠ 0 → (b : ℕ) * (g a : ℕ) = (a : ℕ) * (g b : ℕ) := by
    intro a b ha hb
    have hgab := congrArg (fun x : S ↦ (g x : ℕ))
      (Subtype.ext (by simp [Nat.mul_comm]) : (b : ℕ) • a = (a : ℕ) • b)
    rw [addPullback_nsmul_of_injective_nsmul f (injective_nsmul_of_ne_zero ha),
      addPullback_nsmul_of_injective_nsmul f (injective_nsmul_of_ne_zero hb)] at hgab
    simpa using hgab
  set c := S.numericalConductor + 1; have hcpos : 0 < c := Nat.succ_pos _
  let u : S := ⟨c, S.mem_of_numericalConductor_le hS (by omega)⟩
  let v : S := ⟨c + 1, S.mem_of_numericalConductor_le hS (by omega)⟩
  have hu0 : u ≠ 0 := fun h ↦ by have := congrArg Subtype.val h; dsimp [u, c] at this; omega
  have hv0 : v ≠ 0 := fun h ↦ by have := congrArg Subtype.val h; dsimp [v, c] at this; omega
  obtain ⟨k, hk⟩ : c ∣ (g u : ℕ) :=
    (by simp : Nat.Coprime c (c + 1)).dvd_of_dvd_mul_left ⟨(g v : ℕ), hcross u v hu0 hv0⟩
  have hlin : ∀ x : S, (g x : ℕ) = k * (x : ℕ) := by
    intro x; by_cases hx : x = 0
    · subst hx; simp [g]
    · have hcx : c * (g x : ℕ) = (x : ℕ) * (c * k) := by
        simpa [u, hk] using (hcross u x hu0 hx).symm
      exact Nat.eq_of_mul_eq_mul_left hcpos (by linarith)
  let m := S.numericalMultiplicity
  obtain ⟨x, hx⟩ := g.surjective ⟨m, S.numericalMultiplicity_mem hS⟩
  have hxm : m = k * (x : ℕ) := (congrArg Subtype.val hx).symm.trans (hlin x)
  have hmpos : 0 < m := S.numericalMultiplicity_pos hS
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by rw [hk0, zero_mul] at hxm; omega
  have hxpos : 0 < (x : ℕ) := Nat.pos_of_ne_zero fun hx0 ↦ by rw [hx0, mul_zero] at hxm; omega
  have hmx : m ≤ (x : ℕ) := S.numericalMultiplicity_le x.2 hxpos
  have hk1 : k = 1 := by nlinarith
  ext x; rw [Equiv.refl_apply, hlin x, hk1, one_mul]

@[instance_reducible]
private def instAddCancelMonoidSubmonoidNat (S : AddSubmonoid ℕ) : AddCancelMonoid S where
  add_left_cancel _ _ _ := add_left_cancel
  add_right_cancel _ _ _ := add_right_cancel

private lemma ncard_apply_eq_of_isNumericalSemigroup {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (f : AddAut (ReducedFinAddPowerMonoid S))
    (A : ReducedFinAddPowerMonoid S) : (f A : Set S).ncard = (A : Set S).ncard := by
  let _ : AddCancelMonoid S := instAddCancelMonoidSubmonoidNat S
  exact ncard_addApply_eq (exists_infinite_order_of_isNumericalSemigroup hS) f A

private lemma addAutocorrelation_apply_eq_of_isNumericalSemigroup {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (f : AddAut (ReducedFinAddPowerMonoid S))
    (h : S) (A : ReducedFinAddPowerMonoid S) :
    addAutocorrelation h (f A).toFinAddPowerSemigroup =
      addAutocorrelation h A.toFinAddPowerSemigroup := by
  let _ : AddCancelMonoid S := instAddCancelMonoidSubmonoidNat S
  exact addAutocorrelation_apply_of_addPullback_eq_id
    (exists_infinite_order_of_isNumericalSemigroup hS) f
    (addPullback_eq_refl_of_isNumericalSemigroup hS f) h A

/-- **Lemma 3.1 (two-element set formulation)**: If $S$
is a numerical semigroup and $f$ is an automorphism of $\mathcal{P}_{\mathrm{fin}, 0}(S)$, then
$f(\{0, x\}) = \{0, x\}$ for every $x \in S$. -/
theorem apply_pair_eq_of_isNumericalSemigroup {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (f : AddAut (ReducedFinAddPowerMonoid S)) (x : S) :
    f (pair x) = pair x := by
  rw [addPullback_pair, addPullback_eq_refl_of_isNumericalSemigroup hS f, Equiv.refl_apply]

private lemma val_finset_sum {S : AddSubmonoid ℕ} {ι : Type*} (s : Finset ι) (f : ι → S) :
    ((∑ i ∈ s, f i : S) : ℕ) = ∑ i ∈ s, (f i : ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma mem_nsmul_iff_exists_fin_sum {M : Type*} [AddCommMonoid M]
    (A : ReducedFinAddPowerMonoid M) (k : ℕ) (z : M) :
    z ∈ k • A ↔ ∃ a : Fin k → M, (∀ i, a i ∈ A) ∧ ∑ i, a i = z := by
  induction k generalizing z with
  | zero =>
    rw [zero_nsmul, mem_zero_iff]
    exact ⟨fun hz ↦ ⟨Fin.elim0, fun i ↦ i.elim0, by simp [hz]⟩,
      fun ⟨_, _, hsum⟩ ↦ by simpa using hsum.symm⟩
  | succ k ih =>
    rw [succ_nsmul, mem_add]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, v, hv, rfl⟩; obtain ⟨a, ha, rfl⟩ := (ih u).mp hu
      exact ⟨Fin.snoc a v, Fin.lastCases (by simpa using hv) (fun j ↦ by simpa using ha j), by simp⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨∑ i : Fin k, a i.castSucc, (ih _).mpr ⟨fun i ↦ a i.castSucc,
        fun i ↦ ha i.castSucc, rfl⟩, a (Fin.last k), ha (Fin.last k),
        (Fin.sum_univ_castSucc a).symm⟩

private lemma exists_nsmul_succ_eq_add_pair_natMax {S : AddSubmonoid ℕ}
    (A : ReducedFinAddPowerMonoid S) :
    ∃ n : ℕ, (n + 1) • A = n • A + pair ⟨natMax A, natMax_mem A⟩ := by
  set m := natMax A; let mS : S := ⟨m, natMax_mem A⟩
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · refine ⟨0, ?_⟩
    have hpair0 : pair (⟨natMax A, natMax_mem A⟩ : S) = 0 := pair_eq_zero_iff.mpr (Subtype.ext hm0)
    rw [zero_add, one_nsmul, zero_nsmul, zero_add, hpair0]; ext x; rw [mem_zero_iff]
    exact ⟨fun hx ↦ Subtype.ext (Nat.le_zero.mp (hm0 ▸ le_natMax hx)), fun h ↦ h ▸ A.zero_mem⟩
  · refine ⟨m, le_antisymm ?_ ?_⟩
    · intro z hz; obtain ⟨a, ha, rfl⟩ := (mem_nsmul_iff_exists_fin_sum A (m + 1) z).mp hz
      by_cases hhit : ∃ i₀ : Fin (m + 1), a i₀ = mS
      · obtain ⟨i₀, hi₀⟩ := hhit; let E := Finset.univ.erase i₀
        have hEcard : E.card = m := by simp [E]
        let e : Fin m ≃ {i : Fin (m + 1) // i ∈ E} :=
          (finCongr hEcard.symm).trans (Finset.equivFin E).symm
        refine mem_add.mpr ⟨∑ j : Fin m, a (e j).1,
          (mem_nsmul_iff_exists_fin_sum A m _).mpr ⟨fun j ↦ a (e j).1, fun j ↦ ha (e j).1, rfl⟩,
          mS, mem_pair_iff.mpr (Or.inr rfl), ?_⟩
        have hsum_erase : ∑ j : Fin m, a (e j).1 = ∑ i ∈ E, a i := by
          rw [← Finset.sum_coe_sort E]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
        rw [hsum_erase, ← hi₀, Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
      · push Not at hhit
        have hlt : ∀ i : Fin (m + 1), (a i : ℕ) < m := fun i ↦
          lt_of_le_of_ne (le_natMax (ha i)) fun heq ↦ hhit i (Subtype.ext heq)
        let P : Fin (m + 1) → ℕ := fun k ↦
          ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < k.1), (a i : ℕ)
        obtain ⟨k₁, k₂, hne, hmod⟩ := Fintype.exists_ne_map_eq_of_card_lt
          (fun k : Fin (m + 1) ↦ (⟨P k % m, Nat.mod_lt _ hmpos⟩ : Fin m)) (by simp)
        wlog hkl : k₁.1 < k₂.1 generalizing k₁ k₂
        · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
          exacts [False.elim (hkl h1), this k₂ k₁ hne.symm hmod.symm h2]
        let I₁ := Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < k₁.1)
        let I₂ := Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < k₂.1)
        let Bset := Finset.univ.filter (fun i : Fin (m + 1) ↦ k₁.1 ≤ i.1 ∧ i.1 < k₂.1)
        have hI₂_split : I₂ = I₁ ∪ Bset := by
          ext i; simp only [I₁, I₂, Bset, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union]; omega
        have hI₁B_disj : Disjoint I₁ Bset := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          simp only [I₁, Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
        have hP2 : P k₂ = P k₁ + ∑ i ∈ Bset, (a i : ℕ) := by
          change ∑ i ∈ I₂, (a i : ℕ) = ∑ i ∈ I₁, (a i : ℕ) + ∑ i ∈ Bset, (a i : ℕ)
          rw [hI₂_split, Finset.sum_union hI₁B_disj]
        let SB := ∑ i ∈ Bset, (a i : ℕ)
        have hdiv1 := Nat.div_add_mod (P k₁) m; have hdiv2 := Nat.div_add_mod (P k₁ + SB) m
        have hmod2 : (P k₁ + SB) % m = P k₁ % m := hP2 ▸ (congrArg Fin.val hmod).symm
        rw [hmod2] at hdiv2; let q := (P k₁ + SB) / m - P k₁ / m
        have hq : SB = q * m := by
          have h1 : m * ((P k₁ + SB) / m) = m * (P k₁ / m) + SB := by linarith
          dsimp [q]; rw [Nat.mul_sub_right_distrib, Nat.mul_comm _ m, h1, Nat.mul_comm _ m,
            Nat.add_sub_cancel_left]
        have hBcard : Bset.card = k₂.1 - k₁.1 := by
          have hmap : Bset = (Finset.Ico k₁.1 k₂.1).attachFin (fun x hx ↦ by
            rw [Finset.mem_Ico] at hx; omega) := by
            ext i; simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_attachFin, Finset.mem_Ico]
          rw [hmap, Finset.card_attachFin, Nat.card_Ico]
        have hBlt : SB < Bset.card * m := by
          calc SB < ∑ _i ∈ Bset, m := Finset.sum_lt_sum_of_nonempty
                (Finset.card_pos.mp (by omega)) (fun i _ ↦ hlt i)
            _ = Bset.card * m := by simp
        have hqlt : q < Bset.card := by nlinarith
        let eB : {i : Fin (m + 1) // i ∈ Bset} ≃ Fin Bset.card := Finset.equivFin Bset
        let build : Fin (m + 1) → S := fun i ↦
          if hi : i ∈ Bset then if (eB ⟨i, hi⟩).1 < q then mS else 0 else a i
        let iDrop := (eB.symm ⟨q, hqlt⟩).1
        have hiDropVal : build iDrop = 0 := by
          dsimp [build, iDrop]; split_ifs with h1 h2
          · rw [Equiv.apply_symm_apply] at h2; exact absurd h2 (lt_irrefl q)
          · rfl
          · exact absurd (eB.symm ⟨q, hqlt⟩).2 h1
        let E := Finset.univ.erase iDrop; have hEcard : E.card = m := by simp [E]
        let e : Fin m ≃ {i : Fin (m + 1) // i ∈ E} :=
          (finCongr hEcard.symm).trans (Finset.equivFin E).symm
        refine mem_add.mpr ⟨∑ j : Fin m, build (e j).1,
          (mem_nsmul_iff_exists_fin_sum A m _).mpr ⟨fun j ↦ build (e j).1, fun j ↦ ?_, rfl⟩,
          0, mem_pair_iff.mpr (Or.inl rfl), ?_⟩
        · dsimp [build]; split_ifs
          · obtain ⟨y, hy, hyval⟩ := natMax_mem_image A; exact (Subtype.ext hyval : y = mS) ▸ hy
          · exact A.zero_mem
          · exact ha _
        · apply Subtype.ext; rw [add_zero, val_finset_sum, val_finset_sum]
          have hsumE : ∑ j : Fin m, (build (e j).1 : ℕ) = ∑ i : Fin (m + 1), (build i : ℕ) := by
            have h1 : ∑ j : Fin m, (build (e j).1 : ℕ) = ∑ i ∈ E, (build i : ℕ) := by
              rw [← Finset.sum_coe_sort E]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
            have hiDrop0 : (0 : ℕ) = (build iDrop : ℕ) := (congrArg Subtype.val hiDropVal).symm
            rw [h1, ← zero_add (∑ i ∈ E, (build i : ℕ)), hiDrop0]
            exact Finset.add_sum_erase Finset.univ (fun i : Fin (m + 1) ↦ (build i : ℕ))
              (Finset.mem_univ iDrop)
          rw [hsumE, (Finset.sdiff_union_of_subset (Finset.subset_univ Bset)).symm,
            Finset.sum_union disjoint_sdiff_self_left, Finset.sum_union disjoint_sdiff_self_left]
          congr 1
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            dsimp [build]; split_ifs with h1 h2
            exacts [absurd h1 (Finset.mem_sdiff.mp hi).2,
              absurd h1 (Finset.mem_sdiff.mp hi).2, rfl]
          · rw [← Finset.sum_coe_sort Bset]
            have hBsum : ∑ i : {i : Fin (m + 1) // i ∈ Bset}, (build i.1 : ℕ) =
                ∑ t : Fin Bset.card, if t.1 < q then m else 0 := by
              refine Fintype.sum_equiv eB _ _ fun i ↦ ?_
              dsimp [build]; split_ifs with h <;> first | exact absurd i.2 h | rfl
            have hcardLt : (Finset.univ.filter (fun t : Fin Bset.card ↦ t.1 < q)).card = q := by
              have hmap : Finset.univ.filter (fun t : Fin Bset.card ↦ t.1 < q) =
                  (Finset.range q).attachFin (fun x hx ↦
                    lt_trans (Finset.mem_range.mp hx) hqlt) := by ext t; simp [Finset.mem_range]
              rw [hmap, Finset.card_attachFin, Finset.card_range]
            rw [hBsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              smul_eq_mul, hcardLt]; exact hq.symm
    · rw [succ_nsmul]; intro y hy; rw [mem_add] at hy ⊢; obtain ⟨u, hu, v, hv, rfl⟩ := hy
      refine ⟨u, hu, v, ?_, rfl⟩
      rcases mem_pair_iff.mp hv with rfl | rfl
      · exact A.zero_mem
      · obtain ⟨x, hx, hxval⟩ := natMax_mem_image A
        exact (Subtype.ext hxval : x = ⟨natMax A, natMax_mem A⟩) ▸ hx

/-- **Lemma 3.2**: If $S$ is a numerical semigroup and $f$ is an
automorphism of $\mathcal{P}_{\mathrm{fin}, 0}(S)$, then $\max f(A) = \max A$ for every
$A \in \mathcal{P}_{\mathrm{fin}, 0}(S)$. -/
theorem natMax_apply_eq_of_isNumericalSemigroup {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (f : AddAut (ReducedFinAddPowerMonoid S))
    (A : ReducedFinAddPowerMonoid S) : natMax (f A) = natMax A := by
  obtain ⟨n, hn⟩ := exists_nsmul_succ_eq_add_pair_natMax A
  have hfn : (n + 1) • f A = n • f A + pair ⟨natMax A, natMax_mem A⟩ := by
    calc (n + 1) • f A = f ((n + 1) • A) := (map_nsmul f (n + 1) A).symm
      _ = f (n • A + pair ⟨natMax A, natMax_mem A⟩) := congrArg f hn
      _ = n • f A + pair ⟨natMax A, natMax_mem A⟩ := by
        rw [map_add, map_nsmul, apply_pair_eq_of_isNumericalSemigroup hS f]
  have hmax := congrArg natMax hfn; simp only [natMax_nsmul, natMax_add, natMax_pair] at hmax
  linarith

end PullbackAndMax

section ThreeElementSeeds

/-- Conductor lower bound (`sec_03.tex:57`): a proper numerical semigroup $S \neq \top$ has
conductor $c \ge 2$. -/
theorem two_le_numericalConductor_of_ne_top {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) : 2 ≤ S.numericalConductor := by
  have hc0 : S.numericalConductor ≠ 0 := (S.numericalConductor_eq_zero_iff hS).not.mpr hne
  have hc1 : S.numericalConductor ≠ 1 := fun h1 ↦ hne (top_unique fun n _ ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    exacts [S.zero_mem, S.mem_of_numericalConductor_le hS (by omega)])
  omega

/-- The three-element seed $E_\alpha = \{0, \alpha, \alpha + 1\} \in
\mathcal{P}_{\mathrm{fin}, 0}(S)$ for $\alpha \ge c$. -/
def tripleSeed (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (α : ℕ)
    (hα : S.numericalConductor ≤ α) : ReducedFinAddPowerMonoid S :=
  ⟨{0, ⟨α, S.mem_of_numericalConductor_le hS hα⟩,
    ⟨α + 1, S.mem_of_numericalConductor_le hS (by omega)⟩},
    ((Set.finite_singleton _).insert _).insert _, Set.mem_insert 0 _⟩

/-- Underlying set of `tripleSeed`. -/
@[simp]
lemma coe_tripleSeed (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (α : ℕ)
    (hα : S.numericalConductor ≤ α) :
    (tripleSeed S hS α hα : Set S) =
      {0, ⟨α, S.mem_of_numericalConductor_le hS hα⟩,
        ⟨α + 1, S.mem_of_numericalConductor_le hS (by omega)⟩} := rfl

/-- Membership characterization for `tripleSeed`. -/
lemma mem_tripleSeed_iff (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (α : ℕ)
    (hα : S.numericalConductor ≤ α) {x : S} :
    x ∈ tripleSeed S hS α hα ↔ x = 0 ∨ (x : ℕ) = α ∨ (x : ℕ) = α + 1 := by
  change x ∈ ({0, ⟨α, S.mem_of_numericalConductor_le hS hα⟩,
    ⟨α + 1, S.mem_of_numericalConductor_le hS (by omega)⟩} : Set S) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff, ZeroMemClass.coe_zero]

/-- Maximum element of `tripleSeed S hS α hα` is `α + 1`. -/
@[simp]
lemma natMax_tripleSeed (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (α : ℕ)
    (hα : S.numericalConductor ≤ α) : natMax (tripleSeed S hS α hα) = α + 1 := by
  refine natMax_eq_of_mem_of_forall_le
    ⟨⟨α + 1, S.mem_of_numericalConductor_le hS (by omega)⟩,
      (mem_tripleSeed_iff _ _ _ _).mpr (Or.inr (Or.inr rfl)), rfl⟩ ?_
  intro x hx; rcases (mem_tripleSeed_iff _ _ _ _).mp hx with rfl | h1 | h2
  · exact Nat.zero_le _
  · change (x : ℕ) = α at h1; omega
  · change (x : ℕ) = α + 1 at h2; omega

private lemma ncard_tripleSeed_of_two_le (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    {α : ℕ} (hα : S.numericalConductor ≤ α) (hα2 : 2 ≤ α) :
    (tripleSeed S hS α hα : Set S).ncard = 3 := by
  rw [coe_tripleSeed, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
  · simp only [Set.mem_singleton_iff, Subtype.ext_iff]; omega
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff,
      ZeroMemClass.coe_zero]; omega

private lemma addAutocorrelation_tripleSeed {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {α : ℕ} (hα : S.numericalConductor ≤ α) (hα2 : 2 ≤ α) :
    addAutocorrelation ⟨α, S.mem_of_numericalConductor_le hS hα⟩
      (tripleSeed S hS α hα).toFinAddPowerSemigroup = 1 := by
  let a : S := ⟨α, S.mem_of_numericalConductor_le hS hα⟩
  rw [addAutocorrelation_eq_ncard_inter (add_right_injective a)]
  have hinter : ((tripleSeed S hS α hα).toFinAddPowerSemigroup : Set S) ∩
      ((fun y ↦ a + y) '' ((tripleSeed S hS α hα).toFinAddPowerSemigroup : Set S)) = {a} := by
    ext z; simp only [coe_toFinAddPowerSemigroup, Set.mem_inter_iff, Set.mem_image,
      SetLike.mem_coe, mem_tripleSeed_iff, Set.mem_singleton_iff, Subtype.ext_iff,
      AddSubmonoid.coe_add, ZeroMemClass.coe_zero, a]
    refine ⟨?_, fun hz ↦ ⟨Or.inr (Or.inl hz), ⟨0, Or.inl rfl, hz.symm⟩⟩⟩
    rintro ⟨hz1, y, hy, hyz⟩
    rcases hz1 with hz0 | hzα | hzα1 <;> rcases hy with hy0 | hyα | hyα1 <;> omega
  rw [hinter, Set.ncard_singleton]

private lemma two_le_of_apply_tripleSeed_ne {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (f : AddAut (ReducedFinAddPowerMonoid S)) {α : ℕ} (hα : S.numericalConductor ≤ α)
    (hne : f (tripleSeed S hS α hα) ≠ tripleSeed S hS α hα) : 2 ≤ α := by
  by_contra hlt
  rcases (by omega : α = 0 ∨ α = 1) with rfl | rfl
  · have hStop : S = ⊤ := (S.numericalConductor_eq_zero_iff hS).mp (by omega)
    let u1 : S := ⟨1, by rw [hStop]; trivial⟩
    have hE0 : tripleSeed S hS 0 hα = pair u1 := by
      ext x; rw [mem_tripleSeed_iff, mem_pair_iff, Subtype.ext_iff, Subtype.ext_iff]
      simp only [ZeroMemClass.coe_zero]; dsimp [u1]; omega
    exact hne (hE0 ▸ apply_pair_eq_of_isNumericalSemigroup hS f u1)
  · have hStop : S = ⊤ := top_unique fun n _ ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      exacts [S.zero_mem, S.mem_of_numericalConductor_le hS (by omega)]
    let u1 : S := ⟨1, by rw [hStop]; trivial⟩
    have hE1 : tripleSeed S hS 1 hα = 2 • pair u1 := by
      ext x; rw [two_nsmul, mem_add, mem_tripleSeed_iff]
      refine ⟨?_, fun ⟨a, ha, b, hb, hab⟩ ↦ ?_⟩
      · rintro (rfl | h1 | h2)
        exacts [⟨0, mem_pair_iff.mpr (Or.inl rfl), 0, mem_pair_iff.mpr (Or.inl rfl), zero_add 0⟩,
          ⟨u1, mem_pair_iff.mpr (Or.inr rfl), 0, mem_pair_iff.mpr (Or.inl rfl),
            (add_zero u1).trans (Subtype.ext h1).symm⟩,
          ⟨u1, mem_pair_iff.mpr (Or.inr rfl), u1, mem_pair_iff.mpr (Or.inr rfl),
            (Subtype.ext h2).symm⟩]
      · rw [mem_pair_iff] at ha hb
        have hval := congrArg Subtype.val hab; simp only [AddSubmonoid.coe_add] at hval
        rw [Subtype.ext_iff, ZeroMemClass.coe_zero]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          (dsimp [u1] at hval
           first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) |
             exact Or.inr (Or.inr (by omega)))
    exact hne (by rw [hE1, map_nsmul, apply_pair_eq_of_isNumericalSemigroup hS f])

private lemma exists_middle_of_apply_tripleSeed_ne {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (f : AddAut (ReducedFinAddPowerMonoid S)) {α : ℕ}
    (hα : S.numericalConductor ≤ α) (hne : f (tripleSeed S hS α hα) ≠ tripleSeed S hS α hα) :
    ∃ x : S, (x : ℕ) = 1 ∧
      (f (tripleSeed S hS α hα) : Set S) =
        {0, x, ⟨α + 1, S.mem_of_numericalConductor_le hS (by omega)⟩} := by
  have hα2 : 2 ≤ α := two_le_of_apply_tripleSeed_ne hS f hα hne
  let E := tripleSeed S hS α hα
  have hcardfE : (f E : Set S).ncard = 3 :=
    (ncard_apply_eq_of_isNumericalSemigroup hS f E).trans (ncard_tripleSeed_of_two_le S hS hα hα2)
  have hmaxfE : natMax (f E) = α + 1 :=
    (natMax_apply_eq_of_isNumericalSemigroup hS f E).trans (natMax_tripleSeed S hS α hα)
  let topEl : S := ⟨α + 1, S.mem_of_numericalConductor_le hS (by omega)⟩
  have htopMem : topEl ∈ f E := by
    obtain ⟨y, hy, hyval⟩ := natMax_mem_image (f E)
    exact (Subtype.ext (hyval.trans hmaxfE) : y = topEl) ▸ hy
  have hsub2 : ({0, topEl} : Set S) ⊆ (f E : Set S) := fun y hy ↦ by
    rcases hy with rfl | rfl; exacts [(f E).zero_mem, htopMem]
  have h0neTop : (0 : S) ≠ topEl := fun h ↦ by
    have := congrArg Subtype.val h; dsimp [topEl] at this; omega
  have hdiffCard : ((f E : Set S) \ {0, topEl}).ncard = 1 := by
    rw [Set.ncard_sdiff hsub2, hcardfE, Set.ncard_pair h0neTop]
  obtain ⟨x, hxMem, hxNot⟩ := Set.nonempty_of_ncard_ne_zero (hdiffCard ▸ Nat.one_ne_zero)
  have hsetEq : (f E : Set S) = {0, x, topEl} := by
    have hins : insert x ({0, topEl} : Set S) ⊆ (f E : Set S) := Set.insert_subset hxMem hsub2
    have hcardIns : (insert x ({0, topEl} : Set S)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem hxNot, Set.ncard_pair h0neTop]
    have hcomm : ({0, x, topEl} : Set S) = insert x {0, topEl} := by
      ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hcomm]; exact (Set.eq_of_subset_of_ncard_le hins (by omega) (f E).coe_finite).symm
  have hx0 : (x : ℕ) ≠ 0 := fun h ↦ hxNot (Or.inl (Subtype.ext h))
  have hxTop : (x : ℕ) ≠ α + 1 := fun h ↦
    hxNot (Or.inr (Set.mem_singleton_iff.mpr (Subtype.ext h)))
  have hxLe : (x : ℕ) ≤ α := by have := le_natMax hxMem; omega
  have hxNeα : (x : ℕ) ≠ α := fun hαx ↦ hne (SetLike.coe_injective (by
    change (f E : Set S) = (E : Set S)
    rw [hsetEq, coe_tripleSeed, (Subtype.ext hαx : x = ⟨α, S.mem_of_numericalConductor_le hS hα⟩)]))
  let a : S := ⟨α, S.mem_of_numericalConductor_le hS hα⟩
  have hcorr := (addAutocorrelation_apply_eq_of_isNumericalSemigroup hS f a E).trans
    (addAutocorrelation_tripleSeed hS hα hα2)
  have hx1 : (x : ℕ) = 1 := by
    by_contra hxne1; have hxgt1 : 1 < (x : ℕ) := by omega
    have hcorrfE : addAutocorrelation a (f E).toFinAddPowerSemigroup = 0 := by
      rw [addAutocorrelation_eq_ncard_inter (add_right_injective a),
        coe_toFinAddPowerSemigroup, Set.ncard_eq_zero ((f E).coe_finite.inter_of_left _)]
      ext z; simp only [Set.mem_inter_iff, Set.mem_image, SetLike.mem_coe,
        Set.mem_empty_iff_false, iff_false, not_and, not_exists]
      have hmemf : ∀ y : S, y ∈ f E ↔ y = 0 ∨ y = x ∨ y = topEl := fun y ↦ by
        rw [← SetLike.mem_coe, hsetEq]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      intro hz1 y hy hyz; have hzval := congrArg Subtype.val hyz
      simp only [AddSubmonoid.coe_add] at hzval
      rcases (hmemf z).mp hz1 with rfl | rfl | rfl <;>
        rcases (hmemf y).mp hy with rfl | rfl | rfl <;> (dsimp [topEl, a] at hzval; omega)
    omega
  exact ⟨x, hx1, hsetEq⟩

/-- If an automorphism of $\mathcal{P}_{\mathrm{fin}, 0}(S)$ does not fix
$E_\alpha = \{0, \alpha, \alpha + 1\}$ ($\alpha \ge c$), then $1 \in S$. -/
lemma one_mem_of_apply_tripleSeed_ne {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (f : AddAut (ReducedFinAddPowerMonoid S)) {α : ℕ} (hα : S.numericalConductor ≤ α)
    (hne : f (tripleSeed S hS α hα) ≠ tripleSeed S hS α hα) : (1 : ℕ) ∈ S := by
  obtain ⟨x, hx1, _⟩ := exists_middle_of_apply_tripleSeed_ne hS f hα hne; exact hx1 ▸ x.2

/-- **Lemma 3.3**: Let $S$ be a numerical semigroup with conductor
$c$ and $f$ be an automorphism of $\mathcal{P}_{\mathrm{fin}, 0}(S)$. If $f$ does not fix
$E_\alpha = \{0, \alpha, \alpha + 1\}$ for some $\alpha \ge c$, then $S = \top$ and
$f(E_\alpha) = \{0, 1, \alpha + 1\}$. -/
theorem eq_top_and_apply_tripleSeed_of_ne {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (f : AddAut (ReducedFinAddPowerMonoid S)) {α : ℕ} (hα : S.numericalConductor ≤ α)
    (hne : f (tripleSeed S hS α hα) ≠ tripleSeed S hS α hα) :
    S = ⊤ ∧ (f (tripleSeed S hS α hα) : Set S) =
      {0, ⟨1, one_mem_of_apply_tripleSeed_ne hS f hα hne⟩,
        ⟨α + 1, S.mem_of_numericalConductor_le hS (by omega)⟩} := by
  obtain ⟨x, hx1, hsetEq⟩ := exists_middle_of_apply_tripleSeed_ne hS f hα hne
  refine ⟨top_unique fun n _ ↦ ?_, ?_⟩
  · have hmem : n • (1 : ℕ) ∈ S := S.nsmul_mem (hx1 ▸ x.2) n
    rw [smul_eq_mul, mul_one] at hmem; exact hmem
  · rw [hsetEq, (Subtype.ext hx1 : x = ⟨1, one_mem_of_apply_tripleSeed_ne hS f hα hne⟩)]

end ThreeElementSeeds

section FixedIntervalSets

/-- The set $\{0\} \cup [a, b] \in \mathcal{P}_{\mathrm{fin}, 0}(S)$. -/
def zeroUnionIcc (S : AddSubmonoid ℕ) (a b : ℕ) (_ha : ∀ k ∈ Set.Icc a b, k ∈ S) :
    ReducedFinAddPowerMonoid S :=
  ⟨insert 0 (Subtype.val ⁻¹' Set.Icc a b),
    Set.Finite.insert 0 ((Set.finite_Icc a b).preimage Subtype.val_injective.injOn),
    Set.mem_insert 0 _⟩

/-- Underlying set of `zeroUnionIcc`. -/
@[simp]
lemma coe_zeroUnionIcc (S : AddSubmonoid ℕ) (a b : ℕ) (ha : ∀ k ∈ Set.Icc a b, k ∈ S) :
    (zeroUnionIcc S a b ha : Set S) = insert 0 (Subtype.val ⁻¹' Set.Icc a b) := rfl

/-- Membership characterization for `zeroUnionIcc`. -/
lemma mem_zeroUnionIcc_iff (S : AddSubmonoid ℕ) (a b : ℕ) (ha : ∀ k ∈ Set.Icc a b, k ∈ S)
    {x : S} : x ∈ zeroUnionIcc S a b ha ↔ x = 0 ∨ (a ≤ (x : ℕ) ∧ (x : ℕ) ≤ b) := by
  change x ∈ insert (0 : S) (Subtype.val ⁻¹' Set.Icc a b) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_preimage, Set.mem_Icc]

private lemma ncard_nat_filter_eq_of_addAutocorrelation {S : AddSubmonoid ℕ}
    (hStop : S = ⊤) {X Y : ReducedFinAddPowerMonoid S}
    (hcorr : ∀ h : S,
      addAutocorrelation h X.toFinAddPowerSemigroup =
        addAutocorrelation h Y.toFinAddPowerSemigroup) (d : ℕ) :
    {u ∈ Subtype.val '' (X : Set S) | u + d ∈ Subtype.val '' (X : Set S)}.ncard =
      {u ∈ Subtype.val '' (Y : Set S) | u + d ∈ Subtype.val '' (Y : Set S)}.ncard := by
  let hd : S := ⟨d, by rw [hStop]; trivial⟩
  have hc := hcorr hd; simp only [addAutocorrelation_toFinAddPowerSemigroup] at hc
  have hbij : ∀ W : ReducedFinAddPowerMonoid S,
      {z ∈ (W : Set S) | hd + z ∈ (W : Set S)}.ncard =
        {u ∈ Subtype.val '' (W : Set S) | u + d ∈ Subtype.val '' (W : Set S)}.ncard := by
    intro W
    have hbijW : Set.BijOn Subtype.val {z ∈ (W : Set S) | hd + z ∈ (W : Set S)}
        {u ∈ Subtype.val '' (W : Set S) | u + d ∈ Subtype.val '' (W : Set S)} := by
      refine ⟨fun z hz ↦ ⟨⟨z, hz.1, rfl⟩, ⟨hd + z, hz.2, by simp [hd, Nat.add_comm]⟩⟩,
        Subtype.val_injective.injOn, ?_⟩
      rintro u ⟨⟨z, hzW, rfl⟩, ⟨w, hwW, hwu⟩⟩
      exact ⟨z, ⟨hzW, (Subtype.ext (by simp [hd, Nat.add_comm, hwu]) : hd + z = w) ▸ hwW⟩, rfl⟩
    rw [← hbijW.injOn.ncard_image, hbijW.image_eq]
  rwa [← hbij X, ← hbij Y]

private lemma finset_filter_ncard (F : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    {u ∈ (F : Set ℕ) | p u}.ncard = (F.filter p).card := by
  have hcoe : ((F.filter p : Finset ℕ) : Set ℕ) = {u ∈ (F : Set ℕ) | p u} := by ext u; simp
  rw [← hcoe, Set.ncard_coe_finset]

private lemma val_image_tripleSeed_add {S : AddSubmonoid ℕ} (hStop : S = ⊤)
    {X : ReducedFinAddPowerMonoid S} {b c : ℕ}
    (hX : ∀ y : S, y ∈ X ↔ y = 0 ∨ (y : ℕ) = b ∨ (y : ℕ) = c) :
    Subtype.val '' ((tripleSeed S (by rw [hStop]; exact AddSubmonoid.isNumericalSemigroup_top)
        2 (by rw [hStop, AddSubmonoid.numericalConductor_top]; exact Nat.zero_le 2) + X :
        ReducedFinAddPowerMonoid S) : Set S) =
      {0, 2, 3, b, 2 + b, 3 + b, c, 2 + c, 3 + c} := by
  ext u
  simp only [Set.mem_image, SetLike.mem_coe, mem_add, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    rw [mem_tripleSeed_iff] at hx; rw [hX] at hy
    simp only [Subtype.ext_iff, ZeroMemClass.coe_zero, AddSubmonoid.coe_add] at hx hy ⊢
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> omega
  · have hmemS : ∀ n : ℕ, n ∈ S := fun n ↦ by rw [hStop]; trivial
    have hE2 : ∀ k : ℕ, k = 0 ∨ k = 2 ∨ k = 3 →
        ⟨k, hmemS k⟩ ∈ tripleSeed S (by rw [hStop]; exact AddSubmonoid.isNumericalSemigroup_top)
          2 (by rw [hStop, AddSubmonoid.numericalConductor_top]; exact Nat.zero_le 2) :=
      fun k hk ↦ (mem_tripleSeed_iff _ _ _ _).mpr (by
      rcases hk with rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)])
    have hX' : ∀ k : ℕ, k = 0 ∨ k = b ∨ k = c → ⟨k, hmemS k⟩ ∈ X := fun k hk ↦ (hX _).mpr (by
      rcases hk with rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)])
    rintro (hu | hu | hu | hu | hu | hu | hu | hu | hu)
    exacts [⟨_, ⟨_, hE2 0 (Or.inl rfl), _, hX' 0 (Or.inl rfl), rfl⟩, by simp [hu]⟩,
      ⟨_, ⟨_, hE2 2 (Or.inr (Or.inl rfl)), _, hX' 0 (Or.inl rfl), rfl⟩, by simp [hu]⟩,
      ⟨_, ⟨_, hE2 3 (Or.inr (Or.inr rfl)), _, hX' 0 (Or.inl rfl), rfl⟩, by simp [hu]⟩,
      ⟨_, ⟨_, hE2 0 (Or.inl rfl), _, hX' b (Or.inr (Or.inl rfl)), rfl⟩, by simp [hu]⟩,
      ⟨_, ⟨_, hE2 2 (Or.inr (Or.inl rfl)), _, hX' b (Or.inr (Or.inl rfl)), rfl⟩, by simp [hu]⟩,
      ⟨_, ⟨_, hE2 3 (Or.inr (Or.inr rfl)), _, hX' b (Or.inr (Or.inl rfl)), rfl⟩, by simp [hu]⟩,
      ⟨_, ⟨_, hE2 0 (Or.inl rfl), _, hX' c (Or.inr (Or.inr rfl)), rfl⟩, by simp [hu]⟩,
      ⟨_, ⟨_, hE2 2 (Or.inr (Or.inl rfl)), _, hX' c (Or.inr (Or.inr rfl)), rfl⟩, by simp [hu]⟩,
      ⟨_, ⟨_, hE2 3 (Or.inr (Or.inr rfl)), _, hX' c (Or.inr (Or.inr rfl)), rfl⟩, by simp [hu]⟩]

private lemma apply_tripleSeed_eq_of_fix_seed {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (f : AddAut (ReducedFinAddPowerMonoid S))
    (hseed : f (tripleSeed S hS (S.numericalConductor + 2) (by omega)) =
      tripleSeed S hS (S.numericalConductor + 2) (by omega))
    {α : ℕ} (hα : S.numericalConductor + 2 ≤ α) :
    f (tripleSeed S hS α (by omega)) = tripleSeed S hS α (by omega) := by
  by_contra hne
  obtain ⟨hStop, hfEα⟩ := eq_top_and_apply_tripleSeed_of_ne hS f (by omega) hne
  have hc0 : S.numericalConductor = 0 := (S.numericalConductor_eq_zero_iff hS).mpr hStop
  have hα2 : 2 ≤ α := by omega
  let E₂ := tripleSeed S hS 2 (by omega); let Eα := tripleSeed S hS α (by omega)
  have hfE₂ : f E₂ = E₂ := by
    have heq : tripleSeed S hS (S.numericalConductor + 2) (by omega) = E₂ := by
      ext x; simp only [mem_tripleSeed_iff, E₂, hc0, zero_add]
    simpa [heq] using hseed
  have hcorr : ∀ h : S,
      addAutocorrelation h (E₂ + f Eα).toFinAddPowerSemigroup =
        addAutocorrelation h (E₂ + Eα).toFinAddPowerSemigroup := fun h ↦ by
    conv_lhs => rw [← hfE₂, ← map_add]
    exact addAutocorrelation_apply_eq_of_isNumericalSemigroup hS f h (E₂ + Eα)
  have hvalZ := val_image_tripleSeed_add hStop fun _ ↦ mem_tripleSeed_iff S hS α (by omega)
  have hvalY := val_image_tripleSeed_add hStop (X := f Eα) (b := 1) (c := α + 1) fun y ↦ by
    rw [← SetLike.mem_coe, hfEα]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      Subtype.ext_iff, ZeroMemClass.coe_zero]
  have hcorrNat : ∀ d : ℕ,
      {u ∈ ({0, 2, 3, 1, 2 + 1, 3 + 1, α + 1, 2 + (α + 1), 3 + (α + 1)} : Set ℕ) |
        u + d ∈ ({0, 2, 3, 1, 2 + 1, 3 + 1, α + 1, 2 + (α + 1), 3 + (α + 1)} : Set ℕ)}.ncard =
      {u ∈ ({0, 2, 3, α, 2 + α, 3 + α, α + 1, 2 + (α + 1), 3 + (α + 1)} : Set ℕ) |
        u + d ∈ ({0, 2, 3, α, 2 + α, 3 + α, α + 1, 2 + (α + 1), 3 + (α + 1)} : Set ℕ)}.ncard :=
    fun d ↦ by
      have hc := ncard_nat_filter_eq_of_addAutocorrelation hStop hcorr d; rwa [hvalY, hvalZ] at hc
  by_cases hα7 : α ≤ 6
  · rcases (by omega : α = 2 ∨ α = 3 ∨ α = 4 ∨ α = 5 ∨ α = 6) with h2 | h3 | h4 | h5 | h6
    · exact hne (by subst h2; exact hfE₂)
    · have hc := hcorrNat 2; rw [h3] at hc
      simp only [Nat.reduceAdd, ← Finset.coe_singleton, ← Finset.coe_insert,
        finset_filter_ncard] at hc; revert hc; decide
    · have hc := hcorrNat 2; rw [h4] at hc
      simp only [Nat.reduceAdd, ← Finset.coe_singleton, ← Finset.coe_insert,
        finset_filter_ncard] at hc; revert hc; decide
    · have hc := hcorrNat 3; rw [h5] at hc
      simp only [Nat.reduceAdd, ← Finset.coe_singleton, ← Finset.coe_insert,
        finset_filter_ncard] at hc; revert hc; decide
    · have hc := hcorrNat 4; rw [h6] at hc
      simp only [Nat.reduceAdd, ← Finset.coe_singleton, ← Finset.coe_insert,
        finset_filter_ncard] at hc; revert hc; decide
  · have hαge7 : 7 ≤ α := by omega
    have h7 := hcorrNat (α - 2)
    have hY7 : {u ∈ ({0, 2, 3, 1, 2 + 1, 3 + 1, α + 1, 2 + (α + 1), 3 + (α + 1)} : Set ℕ) |
        u + (α - 2) ∈
          ({0, 2, 3, 1, 2 + 1, 3 + 1, α + 1, 2 + (α + 1), 3 + (α + 1)} : Set ℕ)} = {3} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    have hZ7 : {u ∈ ({0, 2, 3, α, 2 + α, 3 + α, α + 1, 2 + (α + 1), 3 + (α + 1)} : Set ℕ) |
        u + (α - 2) ∈
          ({0, 2, 3, α, 2 + α, 3 + α, α + 1, 2 + (α + 1), 3 + (α + 1)} : Set ℕ)} = {2, 3} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    rw [hY7, hZ7, Set.ncard_singleton, Set.ncard_pair (by omega)] at h7; omega

private def natTriple (α : ℕ) : Set ℕ := {0, α, α + 1}
private def natZeroIcc (a b : ℕ) : Set ℕ := insert 0 (Set.Icc a b)
private def tri (k : ℕ) : ℕ := k * (k + 1) / 2

private lemma two_mul_tri (k : ℕ) : 2 * tri k = k * (k + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))

private lemma tri_succ (k : ℕ) : tri (k + 1) = tri k + (k + 1) := by
  have h1 := two_mul_tri k; have h2 := two_mul_tri (k + 1)
  have hpoly : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
  rw [hpoly, ← h1] at h2; omega

private def natTriL (a j : ℕ) : ℕ := j * a + tri (j - 1)
private def natTriU (a j k : ℕ) : ℕ := natTriL a j + j * (k + 1 - j) + j

private lemma natTriL_succ (a j : ℕ) (hj : 1 ≤ j) :
    natTriL a (j + 1) = natTriL a j + a + j := by
  dsimp [natTriL]
  have h2 : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
  have h3 : tri j = tri (j - 1) + j := by
    calc tri j = tri ((j - 1) + 1) := congrArg tri h2
      _ = tri (j - 1) + ((j - 1) + 1) := tri_succ (j - 1)
      _ = tri (j - 1) + j := by omega
  rw [Nat.succ_mul, h3]; omega

private lemma zero_mem_finset_sum_natTriple (a k : ℕ) :
    (0 : ℕ) ∈ (Finset.range k).sum (fun i ↦ natTriple (a + i)) := by
  induction k with
  | zero => simp | succ k ih => rw [Finset.sum_range_succ]; exact ⟨0, ih, 0, Or.inl rfl, rfl⟩

private lemma add_natTriple_covers {a k j' : ℕ} {S_k : Set ℕ}
    (hsub : Set.Icc (natTriL a j') (natTriU a j' k) ⊆ S_k) :
    Set.Icc (natTriL a j' + a + (k + 1)) (natTriU a j' k + a + (k + 2)) ⊆
      S_k + natTriple (a + (k + 1)) := by
  intro m hm; rw [Set.mem_Icc] at hm; rw [Set.mem_add]
  by_cases hm_top : m ≤ natTriU a j' k + (a + (k + 1))
  · exact ⟨m - (a + (k + 1)), hsub ⟨by omega, by omega⟩, a + (k + 1), Or.inr (Or.inl rfl), by omega⟩
  · exact ⟨natTriU a j' k, hsub ⟨by dsimp [natTriU]; omega, le_rfl⟩, a + (k + 1) + 1,
      Or.inr (Or.inr rfl), by omega⟩

private lemma natTri_step (a k : ℕ) : ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 →
    Set.Icc (natTriL a j) (natTriU a j k) ⊆
      (Finset.range (k + 1)).sum (fun i ↦ natTriple (a + i)) := by
  induction k with
  | zero =>
    intro j hj1 hj2 m hm; have hj : j = 1 := by omega
    subst hj; rw [Finset.range_one, Finset.sum_singleton]
    simp only [natTriL, natTriU, tri, Set.mem_Icc] at hm
    simp only [natTriple, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  | succ k ih =>
    intro j hj1 hj2; rw [Finset.sum_range_succ]
    by_cases hj_eq1 : j = 1
    · subst hj_eq1; intro m hm; rw [Set.mem_Icc] at hm
      by_cases hmle : m ≤ natTriU a 1 k
      · exact ⟨m, ih 1 le_rfl (by omega) ⟨hm.1, hmle⟩, 0, Or.inl rfl, add_zero m⟩
      · have hU1 : natTriU a 1 k = a + k + 1 := by dsimp [natTriU, natTriL, tri]; omega
        have hU1' : natTriU a 1 (k + 1) = a + k + 2 := by dsimp [natTriU, natTriL, tri]; omega
        exact ⟨0, zero_mem_finset_sum_natTriple a (k + 1), a + (k + 1) + 1, Or.inr (Or.inr rfl),
          by simp only [zero_add]; omega⟩
    · set j' := j - 1
      have hj_eq : j = j' + 1 := (Nat.sub_add_cancel hj1).symm
      have hLdiff : natTriL a j = natTriL a j' + a + j' := hj_eq ▸ natTriL_succ a j' (by omega)
      have hU_step : natTriU a j' k + a + (k + 2) = natTriU a j (k + 1) := by
        dsimp [natTriU]; rw [hLdiff]
        have hmul1 : j * (k + 2 - j) = j' * (k + 2 - j) + (k + 2 - j) := by
          rw [hj_eq, Nat.succ_mul]
        have hsub_eq : k + 2 - j = k + 1 - j' := by omega
        rw [hmul1, hsub_eq]; omega
      intro m hm; rw [Set.mem_Icc] at hm
      by_cases hjle : j ≤ k + 1
      · have hL_step : natTriL a j' + a + (k + 1) ≤ natTriU a j k + 1 := by
          dsimp [natTriU]; rw [hLdiff]
          have h1 : j' * (k + 1 - j) ≥ 0 := Nat.zero_le _
          have h2 : j * (k + 1 - j) = j' * (k + 1 - j) + (k + 1 - j) := by
            rw [hj_eq, Nat.succ_mul]
          omega
        by_cases hmle : m ≤ natTriU a j k
        · exact ⟨m, ih j hj1 hjle ⟨hm.1, hmle⟩, 0, Or.inl rfl, add_zero m⟩
        · exact add_natTriple_covers (ih j' (by omega) (by omega)) ⟨by omega, by omega⟩
      · exact add_natTriple_covers (ih j' (by omega) (by omega)) ⟨by omega, by omega⟩

private lemma finset_sum_natTriple_eq (a n : ℕ) (hn : a + 1 ≤ n) :
    (Finset.range n).sum (fun i ↦ natTriple (a + i)) = natZeroIcc a (n * a + tri n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    ext m
    have hsub : ∀ k : ℕ, ∀ x ∈ (Finset.range k).sum (fun i ↦ natTriple (a + i)),
        x = 0 ∨ (a ≤ x ∧ x ≤ k * a + tri k) := by
      intro k; induction k with
      | zero =>
        intro x hx; simp only [Finset.range_zero, Finset.sum_empty, Set.mem_zero] at hx
        exact Or.inl hx
      | succ k ih =>
        intro x hx; rw [Finset.sum_range_succ, Set.mem_add] at hx
        obtain ⟨u, hu, v, hv, rfl⟩ := hx
        have hka : (k + 1) * a = k * a + a := Nat.succ_mul k a
        have hkt : tri (k + 1) = tri k + (k + 1) := tri_succ k
        rcases ih u hu with rfl | ⟨hu1, hu2⟩ <;> rcases hv with rfl | rfl | rfl
        all_goals first | exact Or.inl rfl | (right; omega)
    refine ⟨hsub (a + 1) m, ?_⟩
    rintro (rfl | ⟨hma, hmb⟩)
    · exact zero_mem_finset_sum_natTriple a (a + 1)
    · have hcover : ∀ r : ℕ, 1 ≤ r → r ≤ a + 1 →
          ∀ x : ℕ, a ≤ x → x ≤ natTriU a r a →
            x ∈ (Finset.range (a + 1)).sum (fun i ↦ natTriple (a + i)) := by
        intro r hr1 hr2; induction r with
        | zero => omega
        | succ r ihr =>
          intro x hxa hxU
          rcases Nat.eq_zero_or_pos r with rfl | hrpos
          · exact natTri_step a a 1 le_rfl (by omega) ⟨by simpa [natTriL, tri] using hxa, hxU⟩
          · by_cases hxUr : x ≤ natTriU a r a
            · exact ihr hrpos (by omega) x hxa hxUr
            · have hoverlap : natTriL a (r + 1) ≤ natTriU a r a := by
                rw [natTriL_succ a r hrpos]; dsimp [natTriU]
                have hprod : a ≤ r * (a + 1 - r) := by
                  have hr_le : r ≤ a := by omega
                  have hid : r * (a + 1 - r) = a + (r - 1) * (a - r) := by
                    zify [hrpos, hr_le, show r ≤ a + 1 by omega]; ring
                  omega
                omega
              exact natTri_step a a (r + 1) (by omega) hr2 ⟨by omega, hxU⟩
      have hUtop : natTriU a (a + 1) a = (a + 1) * a + tri (a + 1) := by
        rcases Nat.eq_zero_or_pos a with rfl | hapos
        · simp [natTriU, natTriL, tri]
        · rw [natTriU, natTriL_succ a a hapos, Nat.sub_self, mul_zero, add_zero]
          dsimp [natTriL]
          have h2 : a = (a - 1) + 1 := (Nat.sub_add_cancel hapos).symm
          have h3 : (a + 1) * a = a * a + a := Nat.succ_mul a a
          have h4 : tri (a + 1) = tri a + (a + 1) := tri_succ a
          have h5 : tri a = tri (a - 1) + a := by
            calc tri a = tri ((a - 1) + 1) := congrArg tri h2
              _ = tri (a - 1) + ((a - 1) + 1) := tri_succ (a - 1)
              _ = tri (a - 1) + a := by omega
          omega
      refine hcover (a + 1) (by omega) le_rfl m hma ?_; rw [hUtop]; exact hmb
  | succ n hn ih =>
    rw [Finset.sum_range_succ, ih]; ext m
    have hna : (n + 1) * a = n * a + a := Nat.succ_mul n a
    have hnt : tri (n + 1) = tri n + (n + 1) := tri_succ n
    simp only [natZeroIcc, natTriple, Set.mem_add, Set.mem_insert_iff, Set.mem_Icc,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, rfl | ⟨hu1, hu2⟩, v, rfl | rfl | rfl, rfl⟩
      all_goals first | exact Or.inl rfl | (right; omega)
    · rintro (rfl | ⟨hm1, hm2⟩)
      · exact ⟨0, Or.inl rfl, 0, Or.inl rfl, rfl⟩
      · by_cases hle : m ≤ n * a + tri n
        · exact ⟨m, Or.inr ⟨hm1, hle⟩, 0, Or.inl rfl, add_zero m⟩
        · have htri_ge : n ≤ tri n := by have := two_mul_tri n; nlinarith
          have ha_sq : a ≤ a * a := Nat.le_mul_self a
          have hgap : a + (a + n) ≤ n * a + tri n + 1 := by
            have : (a + 1) * a ≤ n * a := Nat.mul_le_mul_right a hn
            have : (a + 1) * a = a * a + a := Nat.succ_mul a a; omega
          by_cases htop : m = (n + 1) * a + tri (n + 1)
          · have hlo : a ≤ n * a + tri n := by
              have : 1 * a ≤ n * a := Nat.mul_le_mul_right a (by omega); omega
            exact ⟨n * a + tri n, Or.inr ⟨hlo, le_rfl⟩, a + n + 1, Or.inr (Or.inr rfl), by omega⟩
          · exact ⟨m - (a + n), Or.inr ⟨by omega, by omega⟩, a + n, Or.inr (Or.inl rfl), by omega⟩

private lemma val_image_add {S : AddSubmonoid ℕ} (s t : Set S) :
    Subtype.val '' (s + t) = (Subtype.val '' s) + (Subtype.val '' t) := by
  ext u; simp only [Set.mem_image, Set.mem_add]
  exact ⟨fun ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨x + y, ⟨x, hx, y, hy, rfl⟩, h⟩⟩

private lemma val_finset_sum_tripleSeed {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {a : ℕ} (ha : S.numericalConductor ≤ a) (k : ℕ) :
    Subtype.val '' ((∑ i ∈ Finset.range k, tripleSeed S hS (a + i) (by omega) :
        ReducedFinAddPowerMonoid S) : Set S) =
      (Finset.range k).sum (fun i ↦ natTriple (a + i)) := by
  induction k with
  | zero => rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty]; ext u; simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hcoe_sum : (((∑ i ∈ Finset.range k, tripleSeed S hS (a + i) (by omega)) +
        tripleSeed S hS (a + k) (by omega) : ReducedFinAddPowerMonoid S) : Set S) =
        ((∑ i ∈ Finset.range k, tripleSeed S hS (a + i) (by omega) :
          ReducedFinAddPowerMonoid S) : Set S) +
          (tripleSeed S hS (a + k) (by omega) : Set S) := rfl
    rw [hcoe_sum, val_image_add, ih]; congr 1; ext u
    simp only [Set.mem_image, SetLike.mem_coe, mem_tripleSeed_iff, natTriple,
      Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff, ZeroMemClass.coe_zero]
    refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hx, ?_⟩
    rintro (rfl | rfl | rfl)
    exacts [⟨0, Or.inl rfl, rfl⟩,
      ⟨⟨a + k, S.mem_of_numericalConductor_le hS (by omega)⟩, Or.inr (Or.inl rfl), rfl⟩,
      ⟨⟨a + k + 1, S.mem_of_numericalConductor_le hS (by omega)⟩, Or.inr (Or.inr rfl), rfl⟩]

/-- **Lemma 3.4**: Let $S$ be a numerical semigroup with conductor
$c$, and let $f$ be an automorphism of $\mathcal{P}_{\mathrm{fin}, 0}(S)$ fixing
$\{0, c + 2, c + 3\}$. Then $f$ fixes $\{0\} \cup [a, na + \frac{1}{2}n(n + 1)]$ for all
$a \ge c + 2$ and $n \ge a + 1$. -/
theorem apply_zeroUnionIcc_eq_of_fix_seed {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (f : AddAut (ReducedFinAddPowerMonoid S))
    (hseed : f (tripleSeed S hS (S.numericalConductor + 2) (by omega)) =
      tripleSeed S hS (S.numericalConductor + 2) (by omega))
    {a n : ℕ} (ha : S.numericalConductor + 2 ≤ a) (hn : a + 1 ≤ n)
    (ha_mem : ∀ k ∈ Set.Icc a (n * a + n * (n + 1) / 2), k ∈ S) :
    f (zeroUnionIcc S a (n * a + n * (n + 1) / 2) ha_mem) =
      zeroUnionIcc S a (n * a + n * (n + 1) / 2) ha_mem := by
  have heq : zeroUnionIcc S a (n * a + n * (n + 1) / 2) ha_mem =
      ∑ i ∈ Finset.range n, tripleSeed S hS (a + i) (by omega) := by
    apply SetLike.coe_injective; apply Subtype.val_injective.image_injective
    rw [val_finset_sum_tripleSeed hS (by omega : S.numericalConductor ≤ a) n,
      finset_sum_natTriple_eq a n hn]
    ext u; simp only [coe_zeroUnionIcc, Set.mem_image, Set.mem_insert_iff, Set.mem_preimage,
      Set.mem_Icc, natZeroIcc, tri, Subtype.ext_iff, ZeroMemClass.coe_zero]
    exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hx, fun h ↦ h.elim (fun h0 ↦ ⟨0, Or.inl rfl, h0.symm⟩)
      fun hx ↦ ⟨⟨u, ha_mem u hx⟩, Or.inr hx, rfl⟩⟩
  rw [heq, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ apply_tripleSeed_eq_of_fix_seed hS f hseed (by omega)

end FixedIntervalSets

section GlobalRigidity

private lemma add_zeroUnionIcc_eq_union {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {X : ReducedFinAddPowerMonoid S} {m a n : ℕ} (hm : natMax X = m)
    (ha : S.numericalConductor ≤ a) (han : a + m ≤ n)
    (hB : ∀ k ∈ Set.Icc a n, k ∈ S) :
    Subtype.val '' ((X + zeroUnionIcc S a n hB : ReducedFinAddPowerMonoid S) : Set S) =
      (Subtype.val '' (X : Set S)) ∪ Set.Icc a (m + n) := by
  ext u
  simp only [Set.mem_image, SetLike.mem_coe, mem_add, mem_zeroUnionIcc_iff, Set.mem_union,
    Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    simp only [AddSubmonoid.coe_add]
    rcases hy with rfl | ⟨hy1, hy2⟩
    · exact Or.inl ⟨x, hx, by simp⟩
    · right; have hxm : (x : ℕ) ≤ m := hm ▸ le_natMax hx; omega
  · rintro (⟨x, hx, rfl⟩ | ⟨hu1, hu2⟩)
    · exact ⟨x, ⟨x, hx, 0, Or.inl rfl, add_zero x⟩, rfl⟩
    · by_cases hun : u ≤ n
      · have huS : u ∈ S := S.mem_of_numericalConductor_le hS (ha.trans hu1)
        exact ⟨⟨u, huS⟩, ⟨0, X.zero_mem, ⟨u, huS⟩, Or.inr ⟨hu1, hun⟩, zero_add _⟩, rfl⟩
      · obtain ⟨x₀, hx₀, hx₀val⟩ := natMax_mem_image X
        have hm_eq : (x₀ : ℕ) = m := hx₀val.trans hm
        have hv1 : a ≤ u - m := by omega
        have hv2 : u - m ≤ n := by omega
        have hvS : u - m ∈ S := S.mem_of_numericalConductor_le hS (ha.trans hv1)
        refine ⟨x₀ + ⟨u - m, hvS⟩, ⟨x₀, hx₀, ⟨u - m, hvS⟩, Or.inr ⟨hv1, hv2⟩, rfl⟩, ?_⟩
        simp only [AddSubmonoid.coe_add, hm_eq]; omega

private lemma addAutocorrelation_union_Icc {S : AddSubmonoid ℕ}
    {X B : ReducedFinAddPowerMonoid S} {m a n : ℕ} (hmaxX : natMax X = m) (ha2m : 2 * m + 1 ≤ a)
    (han : a + m ≤ n) (hXB : Subtype.val '' ((X + B : ReducedFinAddPowerMonoid S) : Set S) =
      (Subtype.val '' (X : Set S)) ∪ Set.Icc a (m + n))
    {x : S} (hxm : (x : ℕ) ≤ m) {hNat : ℕ} (hhNat : hNat = a - (x : ℕ)) (h : S)
    (hh : (h : ℕ) = hNat) :
    addAutocorrelation h (X + B).toFinAddPowerSemigroup =
      ((Subtype.val '' (X : Set S)) ∩ Set.Icc (x : ℕ) m).ncard +
        {u ∈ Set.Icc a (m + n) | u + hNat ∈ Set.Icc a (m + n)}.ncard := by
  let I : Set ℕ := Set.Icc a (m + n); simp only [addAutocorrelation_toFinAddPowerSemigroup]
  have hbij : Set.BijOn Subtype.val {z ∈ (X + B : Set S) | h + z ∈ (X + B : Set S)}
      {u ∈ (Subtype.val '' (X : Set S)) ∪ I | u + hNat ∈ (Subtype.val '' (X : Set S)) ∪ I} := by
    refine ⟨fun z hz ↦ ?_, Subtype.val_injective.injOn, ?_⟩
    · rw [← hXB]; exact ⟨⟨z, hz.1, rfl⟩, ⟨h + z, hz.2, by simp [hh, Nat.add_comm]⟩⟩
    · rintro u ⟨hu1, hu2⟩; rw [← hXB] at hu1 hu2
      obtain ⟨z, hzXB, rfl⟩ := hu1; obtain ⟨w, hwXB, hwu⟩ := hu2
      have hhz : h + z = w := Subtype.ext (by simp only [AddSubmonoid.coe_add]; omega)
      exact ⟨z, ⟨hzXB, hhz ▸ hwXB⟩, rfl⟩
  change {z ∈ (X + B : Set S) | h + z ∈ (X + B : Set S)}.ncard = _
  rw [← hbij.injOn.ncard_image, hbij.image_eq]
  have hset : {u ∈ (Subtype.val '' (X : Set S)) ∪ I |
      u + hNat ∈ (Subtype.val '' (X : Set S)) ∪ I} =
      ((Subtype.val '' (X : Set S)) ∩ Set.Icc (x : ℕ) m) ∪ {u ∈ I | u + hNat ∈ I} := by
    ext u; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Icc, Set.mem_image,
      SetLike.mem_coe, I]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨y, hyX, rfl⟩ | ⟨hu1, hu2⟩, ⟨w, hwX, hwu⟩ | ⟨h1, h2⟩⟩
      · have hwm : (w : ℕ) ≤ m := hmaxX ▸ le_natMax hwX; omega
      · left; have hym : (y : ℕ) ≤ m := hmaxX ▸ le_natMax hyX
        exact ⟨⟨y, hyX, rfl⟩, by omega, hym⟩
      · have hwm : (w : ℕ) ≤ m := hmaxX ▸ le_natMax hwX; omega
      · right; exact ⟨⟨hu1, hu2⟩, h1, h2⟩
    · rintro (⟨⟨y, hyX, rfl⟩, hyx, hym⟩ | ⟨⟨hu1, hu2⟩, h1, h2⟩)
      · exact ⟨Or.inl ⟨y, hyX, rfl⟩, Or.inr ⟨by omega, by omega⟩⟩
      · exact ⟨Or.inr ⟨hu1, hu2⟩, Or.inr ⟨h1, h2⟩⟩
  have hdisj : Disjoint ((Subtype.val '' (X : Set S)) ∩ Set.Icc (x : ℕ) m)
      {u ∈ I | u + hNat ∈ I} := by
    rw [Set.disjoint_left]; rintro u ⟨_, _, hum⟩ ⟨⟨hu1, _⟩, _⟩; omega
  rw [hset, Set.ncard_union_eq hdisj
    (hs := (X.coe_finite.image Subtype.val).inter_of_left _)
    (ht := (Set.finite_Icc a (m + n)).sep _)]

/-- **Lemma 3.5**: Let $S$ be a numerical semigroup with
conductor $c$, and let $f$ be an automorphism of $\mathcal{P}_{\mathrm{fin}, 0}(S)$. If $f$ fixes
$\{0, c + 2, c + 3\}$, then $f$ is the identity automorphism. -/
theorem eq_refl_of_fix_seed {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (f : AddAut (ReducedFinAddPowerMonoid S))
    (hseed : f (tripleSeed S hS (S.numericalConductor + 2) (by omega)) =
      tripleSeed S hS (S.numericalConductor + 2) (by omega)) :
    f = AddEquiv.refl (ReducedFinAddPowerMonoid S) := by
  classical
  ext A; rw [AddEquiv.refl_apply]
  let m := natMax A; have hmA : natMax A = m := rfl
  have hmaxfA : natMax (f A) = m := natMax_apply_eq_of_isNumericalSemigroup hS f A
  let a := max (2 * m + 1) (m + S.numericalConductor + 2)
  have ha_c2 : S.numericalConductor + 2 ≤ a := le_trans (by omega) (le_max_right _ _)
  have ha_2m : 2 * m + 1 ≤ a := le_max_left _ _
  have ha_mc : m + S.numericalConductor + 2 ≤ a := le_max_right _ _
  let k := a + 1; let n := k * a + k * (k + 1) / 2
  have han : a + m ≤ n := by
    have h2 := two_mul_tri k; have hk : k = a + 1 := rfl; have hn : n = k * a + tri k := rfl
    have hka : (a + 1) * a = a * a + a := Nat.succ_mul a a; nlinarith
  have hBmem : ∀ u ∈ Set.Icc a n, u ∈ S := fun _ hu ↦
    S.mem_of_numericalConductor_le hS (by have := hu.1; omega)
  let B := zeroUnionIcc S a n hBmem
  have hfB : f B = B := apply_zeroUnionIcc_eq_of_fix_seed hS f hseed ha_c2 (by omega) hBmem
  have hAB := add_zeroUnionIcc_eq_union hS hmA (by omega) han hBmem
  have hfAB := add_zeroUnionIcc_eq_union hS hmaxfA (by omega) han hBmem
  have htail_eq : ∀ x : S, (x : ℕ) ≤ m →
      ((Subtype.val '' (A : Set S)) ∩ Set.Icc (x : ℕ) m).ncard =
        ((Subtype.val '' (f A : Set S)) ∩ Set.Icc (x : ℕ) m).ncard := by
    intro x hxm; let hNat := a - (x : ℕ)
    let h : S := ⟨hNat, S.mem_of_numericalConductor_le hS (by dsimp [hNat]; omega)⟩
    have hcorr : addAutocorrelation h (f A + B).toFinAddPowerSemigroup =
        addAutocorrelation h (A + B).toFinAddPowerSemigroup := by
      have hfab : f (A + B) = f A + B := by rw [map_add, hfB]
      rw [← hfab]; exact addAutocorrelation_apply_eq_of_isNumericalSemigroup hS f h (A + B)
    rw [addAutocorrelation_union_Icc hmaxfA ha_2m han hfAB hxm rfl h rfl,
      addAutocorrelation_union_Icc hmA ha_2m han hAB hxm rfl h rfl] at hcorr
    exact (Nat.add_right_cancel hcorr).symm
  by_contra hne
  have hneSet : Subtype.val '' (A : Set S) ≠ Subtype.val '' (f A : Set S) := fun h ↦
    hne (SetLike.ext_iff.mp
      (SetLike.coe_injective (Subtype.val_injective.image_injective h)).symm _)
  let D : Set ℕ := symmDiff (Subtype.val '' (A : Set S)) (Subtype.val '' (f A : Set S))
  have hDfin : D.Finite :=
    (A.coe_finite.image Subtype.val).symmDiff ((f A).coe_finite.image Subtype.val)
  have hDne : D.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    refine hneSet (Set.ext fun u ↦ ?_)
    have hu : u ∉ D := by rw [hemp]; exact Set.notMem_empty u
    rw [Set.mem_symmDiff] at hu; tauto
  let x₀ := hDfin.toFinset.max' (hDfin.toFinset_nonempty.mpr hDne)
  have hx₀D : x₀ ∈ D := hDfin.mem_toFinset.mp (Finset.max'_mem _ (hDfin.toFinset_nonempty.mpr hDne))
  have hx₀_le_all : ∀ u ∈ D, u ≤ x₀ := fun u hu ↦ Finset.le_max' _ u (hDfin.mem_toFinset.mpr hu)
  have hx₀S : x₀ ∈ S ∧ x₀ ≤ m := by
    rcases Set.mem_symmDiff.mp hx₀D with ⟨⟨y, hy, hyx₀⟩, _⟩ | ⟨⟨y, hy, hyx₀⟩, _⟩
    · exact ⟨hyx₀ ▸ y.2, hyx₀ ▸ le_natMax hy⟩
    · exact ⟨hyx₀ ▸ y.2, hyx₀ ▸ (hmaxfA ▸ le_natMax hy)⟩
  have h_above_eq : (Subtype.val '' (A : Set S)) ∩ Set.Icc (x₀ + 1) m =
      (Subtype.val '' (f A : Set S)) ∩ Set.Icc (x₀ + 1) m := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Icc]
    refine ⟨fun ⟨huA, hu1, hum⟩ ↦ ⟨?_, hu1, hum⟩, fun ⟨hufA, hu1, hum⟩ ↦ ⟨?_, hu1, hum⟩⟩
    · by_contra hufA; have := hx₀_le_all u (Set.mem_symmDiff.mpr (Or.inl ⟨huA, hufA⟩)); omega
    · by_contra huA; have := hx₀_le_all u (Set.mem_symmDiff.mpr (Or.inr ⟨hufA, huA⟩)); omega
  have hIcc_split : Set.Icc x₀ m = insert x₀ (Set.Icc (x₀ + 1) m) := by
    ext u; simp only [Set.mem_Icc, Set.mem_insert_iff]; omega
  have hcount : ∀ W : Set ℕ, W.Finite →
      (W ∩ Set.Icc x₀ m).ncard =
        (if x₀ ∈ W then 1 else 0) + (W ∩ Set.Icc (x₀ + 1) m).ncard := by
    intro W hW; rw [hIcc_split]
    by_cases hxW : x₀ ∈ W
    · have hinter : W ∩ insert x₀ (Set.Icc (x₀ + 1) m) =
          insert x₀ (W ∩ Set.Icc (x₀ + 1) m) := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_insert_iff]
        refine ⟨?_, fun h ↦ h.elim (fun hux ↦ ⟨hux ▸ hxW, Or.inl hux⟩)
          (fun ⟨huW, huI⟩ ↦ ⟨huW, Or.inr huI⟩)⟩
        rintro ⟨huW, hux | huI⟩; exacts [Or.inl hux, Or.inr ⟨huW, huI⟩]
      rw [hinter, Set.ncard_insert_of_notMem (by simp) (hW.inter_of_left _), add_comm]; simp [hxW]
    · have hinter : W ∩ insert x₀ (Set.Icc (x₀ + 1) m) = W ∩ Set.Icc (x₀ + 1) m := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_insert_iff]
        refine ⟨?_, fun ⟨huW, huI⟩ ↦ ⟨huW, Or.inr huI⟩⟩
        rintro ⟨huW, hux | huI⟩; exacts [False.elim (hxW (hux ▸ huW)), ⟨huW, huI⟩]
      rw [hinter]; simp [hxW]
  have htail₀ := htail_eq ⟨x₀, hx₀S.1⟩ hx₀S.2
  rw [hcount _ (A.coe_finite.image Subtype.val),
    hcount _ ((f A).coe_finite.image Subtype.val), h_above_eq] at htail₀
  rcases Set.mem_symmDiff.mp hx₀D with ⟨hxA, hxfA⟩ | ⟨hxfA, hxA⟩ <;> simp [hxA, hxfA] at htail₀

end GlobalRigidity

end Papers.arxiv_2607_23301
