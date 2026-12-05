module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weibo Fu, Qian Qin, Guanyang Wang,
   "Spectral Gap for the Binary Fixed-Margin Swap Chain", arXiv:2606.22636,
   https://arxiv.org/abs/2606.22636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.SupIndep

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.Finset.Basic
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Johnson Harmonics and Disjointness Averaging

This module develops the harmonic decomposition of real-valued functions on the Boolean slice
`Slice E a = {S : Finset E // S.card = a}` of a finite ground set `E`, together with the
disjointness averaging identity for lifted Johnson harmonic functions.

## Source Correspondence

Formalizes Section 5.3.1 of Weibo Fu, Qian Qin, and Guanyang Wang, *Spectral Gap for the Binary
Fixed-Margin Swap Chain*, `arXiv:2606.22636`:
- Harmonic subspaces `johnsonHarmonic`, upward lifts `harmonicLift`, up/down operators `upOp` and
  `downOp`, the commutator identity `downOp_upOp_sub_upOp_downOp`, and the constant eigenvalue
  identity `downOp_upOp_harmonicLift`.
- Lemma 5.5 (`johnson_harmonic_decomp`, `exists_harmonic_decomp`,
  `iSupIndep_liftedHarmonicSubspace`, `sliceInner_liftedHarmonicSubspace_eq_zero`): orthogonal
  Johnson harmonic decomposition of `Slice E a → ℝ`.
- Lemma 5.6 (`sum_disjoint_harmonic`, `disjoint_average_harmonicLift`,
  `disjoint_average_harmonicLift_of_le`): disjointness averaging of lifted harmonic functions.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_22636

/-! ### Slices and Counting Inner Product -/

/-- The Boolean slice of `r`-element subsets of a ground set `E`. -/
abbrev Slice (E : Type*) (r : ℕ) : Type _ :=
  {S : Finset E // S.card = r}

/-- The cardinality of the `r`-slice of a finite set `E` is `(|E|).choose r`. -/
theorem card_slice (E : Type*) [Fintype E] (r : ℕ) :
    Fintype.card (Slice E r) = (Fintype.card E).choose r := by
  rw [Fintype.card_subtype]
  have hfilter :
      (Finset.univ.filter fun S : Finset E => S.card = r) =
        (Finset.univ : Finset E).powersetCard r := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [hfilter, Finset.card_powersetCard, Finset.card_univ]

section SliceInner

variable {E : Type*} [Fintype E]

/-- The standard counting inner product on functions over the `r`-slice of `E`. -/
def sliceInner {r : ℕ} (f g : Slice E r → ℝ) : ℝ :=
  ∑ S : Slice E r, f S * g S

/-- Definitional expansion of `sliceInner`. -/
theorem sliceInner_def {r : ℕ} (f g : Slice E r → ℝ) :
    sliceInner f g = ∑ S : Slice E r, f S * g S := by
  rw [sliceInner]

/-- Symmetry of the counting inner product on a slice. -/
theorem sliceInner_comm {r : ℕ} (f g : Slice E r → ℝ) :
    sliceInner f g = sliceInner g f := by
  simp only [sliceInner_def, mul_comm]

@[simp]
theorem sliceInner_zero_left {r : ℕ} (g : Slice E r → ℝ) :
    sliceInner (0 : Slice E r → ℝ) g = 0 := by
  simp [sliceInner_def]

@[simp]
theorem sliceInner_zero_right {r : ℕ} (f : Slice E r → ℝ) :
    sliceInner f (0 : Slice E r → ℝ) = 0 := by
  simp [sliceInner_def]

/-- Left additivity of the counting inner product on a slice. -/
theorem sliceInner_add_left {r : ℕ} (f₁ f₂ g : Slice E r → ℝ) :
    sliceInner (f₁ + f₂) g = sliceInner f₁ g + sliceInner f₂ g := by
  simp only [sliceInner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of the counting inner product on a slice. -/
theorem sliceInner_add_right {r : ℕ} (f g₁ g₂ : Slice E r → ℝ) :
    sliceInner f (g₁ + g₂) = sliceInner f g₁ + sliceInner f g₂ := by
  simp only [sliceInner_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left subtractivity of the counting inner product on a slice. -/
theorem sliceInner_sub_left {r : ℕ} (f₁ f₂ g : Slice E r → ℝ) :
    sliceInner (f₁ - f₂) g = sliceInner f₁ g - sliceInner f₂ g := by
  simp only [sliceInner_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Right subtractivity of the counting inner product on a slice. -/
theorem sliceInner_sub_right {r : ℕ} (f g₁ g₂ : Slice E r → ℝ) :
    sliceInner f (g₁ - g₂) = sliceInner f g₁ - sliceInner f g₂ := by
  simp only [sliceInner_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

@[simp]
theorem sliceInner_neg_left {r : ℕ} (f g : Slice E r → ℝ) :
    sliceInner (-f) g = -sliceInner f g := by
  simp [sliceInner_def, Finset.sum_neg_distrib]

@[simp]
theorem sliceInner_neg_right {r : ℕ} (f g : Slice E r → ℝ) :
    sliceInner f (-g) = -sliceInner f g := by
  simp [sliceInner_def, Finset.sum_neg_distrib]

@[simp]
theorem sliceInner_smul_left {r : ℕ} (c : ℝ) (f g : Slice E r → ℝ) :
    sliceInner (c • f) g = c * sliceInner f g := by
  simp only [sliceInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp]
theorem sliceInner_smul_right {r : ℕ} (c : ℝ) (f g : Slice E r → ℝ) :
    sliceInner f (c • g) = c * sliceInner f g := by
  rw [sliceInner_comm, sliceInner_smul_left, sliceInner_comm]

/-- Left linearity of `sliceInner` over finite sums. -/
theorem sliceInner_sum_left {ι : Type*} {r : ℕ} (s : Finset ι)
    (f : ι → Slice E r → ℝ) (g : Slice E r → ℝ) :
    sliceInner (∑ i ∈ s, f i) g = ∑ i ∈ s, sliceInner (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, sliceInner_add_left, ih, Finset.sum_insert hi]

/-- Right linearity of `sliceInner` over finite sums. -/
theorem sliceInner_sum_right {ι : Type*} {r : ℕ} (s : Finset ι)
    (f : Slice E r → ℝ) (g : ι → Slice E r → ℝ) :
    sliceInner f (∑ i ∈ s, g i) = ∑ i ∈ s, sliceInner f (g i) := by
  rw [sliceInner_comm, sliceInner_sum_left]
  exact Finset.sum_congr rfl fun i _ => sliceInner_comm _ _

/-- Nonnegativity of the squared norm under `sliceInner`. -/
theorem sliceInner_self_nonneg {r : ℕ} (f : Slice E r → ℝ) :
    0 ≤ sliceInner f f := by
  rw [sliceInner_def]
  exact Finset.sum_nonneg fun S _ => mul_self_nonneg (f S)

/-- Positive-definiteness of `sliceInner`. -/
@[simp]
theorem sliceInner_self_eq_zero {r : ℕ} (f : Slice E r → ℝ) :
    sliceInner f f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [sliceInner_def, Finset.sum_eq_zero_iff_of_nonneg fun S _ => mul_self_nonneg (f S)] at h
    ext S
    exact mul_self_eq_zero.mp (h S (Finset.mem_univ S))
  · rintro rfl
    simp

end SliceInner

/-! ### Private Combinatorial Counting Helpers -/

section Helpers

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Count of `k`-subsets of `E` sandwiched between `T` and `A` when `T ⊆ A` and `T.card ≤ k`. -/
private theorem card_slice_between {T A : Finset E} {k : ℕ} (hTA : T ⊆ A) (hTk : T.card ≤ k) :
    (Finset.univ.filter fun B : Slice E k => T ⊆ B.1 ∧ B.1 ⊆ A).card =
      (A.card - T.card).choose (k - T.card) := by
  have hcard :
      ((A \ T).powersetCard (k - T.card)).card = (A.card - T.card).choose (k - T.card) := by
    rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hTA]
  rw [← hcard]
  refine Finset.card_bij
    (fun (B : Slice E k) _ => B.1 \ T) ?_ ?_ ?_
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff hB.2 Finset.Subset.rfl, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB.1, B.2]
  · intro B₁ hB₁ B₂ hB₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB₁ hB₂
    apply Subtype.ext
    rw [← Finset.union_sdiff_of_subset hB₁.1, ← Finset.union_sdiff_of_subset hB₂.1, heq]
  · intro C hC
    rw [Finset.mem_powersetCard] at hC
    have hdisj : Disjoint T C := Finset.disjoint_sdiff.mono_right hC.1
    have hcard_union : (T ∪ C).card = k := by
      rw [Finset.card_union_of_disjoint hdisj, hC.2]
      omega
    refine ⟨⟨T ∪ C, hcard_union⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.subset_union_left, Finset.union_subset hTA (hC.1.trans Finset.sdiff_subset)⟩
    · exact Finset.union_sdiff_cancel_left hdisj

/-- Real-valued sum version of `card_slice_between`. -/
private theorem sum_indicator_slice_between {T A : Finset E} {k : ℕ}
    (hTA : T ⊆ A) (hTk : T.card ≤ k) :
    (∑ B : Slice E k, if T ⊆ B.1 ∧ B.1 ⊆ A then (1 : ℝ) else 0) =
      ((A.card - T.card).choose (k - T.card) : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_slice_between hTA hTk]

/-- Binomial-to-falling-factorial identity for `ℓ ≤ b ≤ M`. -/
private theorem choose_inv_mul_choose_sub_eq_descFactorial_div {M b ℓ : ℕ}
    (hℓb : ℓ ≤ b) (hbM : b ≤ M) :
    ((M.choose b : ℝ)⁻¹) * (((M - ℓ).choose (b - ℓ) : ℕ) : ℝ) =
      (b.descFactorial ℓ : ℝ) / (M.descFactorial ℓ : ℝ) := by
  have hℓM : ℓ ≤ M := hℓb.trans hbM
  have hchoose_pos : (0 : ℝ) < (M.choose b : ℝ) := by
    exact_mod_cast Nat.choose_pos hbM
  have hdesc_pos : (0 : ℝ) < (M.descFactorial ℓ : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hℓM
  have hnat : (M - ℓ).choose (b - ℓ) * M.descFactorial ℓ = b.descFactorial ℓ * M.choose b := by
    have h1 :
        (M - ℓ).choose (b - ℓ) * (b - ℓ).factorial * (M - b).factorial = (M - ℓ).factorial := by
      have hsub : M - ℓ - (b - ℓ) = M - b := by omega
      have h := Nat.choose_mul_factorial_mul_factorial (show b - ℓ ≤ M - ℓ by omega)
      rwa [hsub] at h
    have h2 : M.choose b * b.factorial * (M - b).factorial = M.factorial :=
      Nat.choose_mul_factorial_mul_factorial hbM
    have h3 : (M - ℓ).factorial * M.descFactorial ℓ = M.factorial :=
      Nat.factorial_mul_descFactorial hℓM
    have h4 : (b - ℓ).factorial * b.descFactorial ℓ = b.factorial :=
      Nat.factorial_mul_descFactorial hℓb
    have hpos : 0 < (b - ℓ).factorial * (M - b).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    calc
      (M - ℓ).choose (b - ℓ) * M.descFactorial ℓ * ((b - ℓ).factorial * (M - b).factorial)
          = ((M - ℓ).choose (b - ℓ) * (b - ℓ).factorial * (M - b).factorial) *
              M.descFactorial ℓ := by ring
      _ = (M - ℓ).factorial * M.descFactorial ℓ := by rw [h1]
      _ = M.factorial := h3
      _ = M.choose b * b.factorial * (M - b).factorial := h2.symm
      _ = M.choose b * ((b - ℓ).factorial * b.descFactorial ℓ) * (M - b).factorial := by rw [h4]
      _ = b.descFactorial ℓ * M.choose b * ((b - ℓ).factorial * (M - b).factorial) := by ring
  have hreal :
      (((M - ℓ).choose (b - ℓ) : ℕ) : ℝ) * (M.descFactorial ℓ : ℝ) =
        (b.descFactorial ℓ : ℝ) * (M.choose b : ℝ) := by
    exact_mod_cast hnat
  field_simp [hchoose_pos.ne', hdesc_pos.ne']
  linarith

end Helpers

/-! ### Up and Down Operators and Commutation Identities -/

section Operators

/-- The upward incidence operator `U_r` mapping functions on `r`-subsets to `(r + 1)`-subsets. -/
def upOp (E : Type*) [Fintype E] [DecidableEq E] (r : ℕ) :
    (Slice E r → ℝ) →ₗ[ℝ] (Slice E (r + 1) → ℝ) where
  toFun f A := ∑ B : Slice E r, if B.1 ⊆ A.1 then f B else 0
  map_add' f g := by
    ext A
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
  map_smul' c f := by
    ext A
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun B _ => by split_ifs <;> ring

/-- The downward incidence operator `D_{r+1}` mapping `(r + 1)`-subset functions to
`r`-subsets. -/
def downOp (E : Type*) [Fintype E] [DecidableEq E] (r : ℕ) :
    (Slice E (r + 1) → ℝ) →ₗ[ℝ] (Slice E r → ℝ) where
  toFun f B := ∑ A : Slice E (r + 1), if B.1 ⊆ A.1 then f A else 0
  map_add' f g := by
    ext B
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
  map_smul' c f := by
    ext B
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ => by split_ifs <;> ring

variable {E : Type*} [Fintype E] [DecidableEq E]

@[simp]
theorem upOp_apply {r : ℕ} (f : Slice E r → ℝ) (A : Slice E (r + 1)) :
    upOp E r f A = ∑ B : Slice E r, if B.1 ⊆ A.1 then f B else 0 := by
  simp only [upOp, LinearMap.coe_mk, AddHom.coe_mk]

@[simp]
theorem downOp_apply {r : ℕ} (f : Slice E (r + 1) → ℝ) (B : Slice E r) :
    downOp E r f B = ∑ A : Slice E (r + 1), if B.1 ⊆ A.1 then f A else 0 := by
  simp only [downOp, LinearMap.coe_mk, AddHom.coe_mk]

/-- `downOp E r` is the adjoint of `upOp E r` with respect to `sliceInner`. -/
theorem sliceInner_upOp_eq_downOp {r : ℕ} (f : Slice E r → ℝ) (g : Slice E (r + 1) → ℝ) :
    sliceInner (upOp E r f) g = sliceInner f (downOp E r g) := by
  simp only [sliceInner_def, upOp_apply, downOp_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => ?_
  split_ifs <;> ring

/-- At level `0`, `D_1 U_0 = |E| · I`. -/
theorem downOp_upOp_zero (f : Slice E 0 → ℝ) :
    downOp E 0 (upOp E 0 f) = (Fintype.card E : ℝ) • f := by
  ext S
  have hS : S.1 = ∅ := Finset.card_eq_zero.mp S.2
  simp only [downOp_apply, upOp_apply, Pi.smul_apply, smul_eq_mul]
  have hinner : ∀ A : Slice E 1,
      (∑ B : Slice E 0, if B.1 ⊆ A.1 then f B else 0) = f S := fun A => by
    rw [Finset.sum_eq_single S]
    · simp [hS]
    · intro B _ hBS
      exfalso
      apply hBS
      exact Subtype.ext ((Finset.card_eq_zero.mp B.2).trans hS.symm)
    · intro h
      exact (h (Finset.mem_univ S)).elim
  have hsum :
      (∑ A : Slice E 1, if S.1 ⊆ A.1 then ∑ B : Slice E 0, if B.1 ⊆ A.1 then f B else 0 else 0) =
        ∑ _A : Slice E 1, f S := by
    refine Finset.sum_congr rfl fun A _ => ?_
    simp [hS, hinner A]
  rw [hsum, Finset.sum_const, Finset.card_univ, card_slice, Nat.choose_one_right, nsmul_eq_mul]

/-- The fundamental commutator identity `D_{r+2} U_{r+1} - U_r D_{r+1} = (|E| - 2(r + 1)) · I`. -/
theorem downOp_upOp_sub_upOp_downOp (r : ℕ) (f : Slice E (r + 1) → ℝ) :
    downOp E (r + 1) (upOp E (r + 1) f) - upOp E r (downOp E r f) =
      ((Fintype.card E : ℝ) - 2 * (r + 1 : ℝ)) • f := by
  ext S
  simp only [Pi.sub_apply, downOp_apply, upOp_apply, Pi.smul_apply, smul_eq_mul]
  have h1 :
      (∑ A : Slice E (r + 2),
          if S.1 ⊆ A.1 then ∑ T : Slice E (r + 1), if T.1 ⊆ A.1 then f T else 0 else 0) =
        ∑ T : Slice E (r + 1),
          (∑ A : Slice E (r + 2), if S.1 ∪ T.1 ⊆ A.1 then (1 : ℝ) else 0) * f T := by
    trans (∑ A : Slice E (r + 2),
        ∑ T : Slice E (r + 1), if S.1 ∪ T.1 ⊆ A.1 then f T else 0)
    · refine Finset.sum_congr rfl fun A _ => ?_
      by_cases hSA : S.1 ⊆ A.1
      · rw [ite_eq_left hSA]
        refine Finset.sum_congr rfl fun T _ => ?_
        simp [Finset.union_subset_iff, hSA]
      · rw [ite_eq_right hSA]
        symm
        refine Finset.sum_eq_zero fun T _ => ?_
        rw [ite_eq_right]
        intro h
        exact hSA ((Finset.union_subset_iff.mp h).1)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
  have h2 :
      (∑ B : Slice E r,
          if B.1 ⊆ S.1 then ∑ T : Slice E (r + 1), if B.1 ⊆ T.1 then f T else 0 else 0) =
        ∑ T : Slice E (r + 1),
          (∑ B : Slice E r, if B.1 ⊆ S.1 ∩ T.1 then (1 : ℝ) else 0) * f T := by
    trans (∑ B : Slice E r,
        ∑ T : Slice E (r + 1), if B.1 ⊆ S.1 ∩ T.1 then f T else 0)
    · refine Finset.sum_congr rfl fun B _ => ?_
      by_cases hBS : B.1 ⊆ S.1
      · rw [ite_eq_left hBS]
        refine Finset.sum_congr rfl fun T _ => ?_
        simp [Finset.subset_inter_iff, hBS]
      · rw [ite_eq_right hBS]
        symm
        refine Finset.sum_eq_zero fun T _ => ?_
        rw [ite_eq_right]
        intro h
        exact hBS ((Finset.subset_inter_iff.mp h).1)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have hterm : ∀ T : Slice E (r + 1),
      (∑ A : Slice E (r + 2), if S.1 ∪ T.1 ⊆ A.1 then (1 : ℝ) else 0) * f T -
        (∑ B : Slice E r, if B.1 ⊆ S.1 ∩ T.1 then (1 : ℝ) else 0) * f T =
      if T = S then ((Fintype.card E : ℝ) - 2 * (r + 1 : ℝ)) * f S else 0 := by
    intro T
    by_cases hTS : T = S
    · rw [hTS]
      rw [ite_eq_left rfl, Finset.union_idempotent, Finset.inter_self]
      have hcardS : r + 1 ≤ Fintype.card E := by
        rw [← S.2, ← Finset.card_univ]
        exact Finset.card_le_card (Finset.subset_univ S.1)
      have hup :
          (∑ A : Slice E (r + 2), if S.1 ⊆ A.1 then (1 : ℝ) else 0) =
            (Fintype.card E : ℝ) - (r + 1 : ℝ) := by
        have hc := sum_indicator_slice_between (T := S.1) (A := Finset.univ) (k := r + 2)
          (Finset.subset_univ S.1) (by omega)
        have heq : (∑ A : Slice E (r + 2), if S.1 ⊆ A.1 then (1 : ℝ) else 0) =
            ∑ A : Slice E (r + 2), if S.1 ⊆ A.1 ∧ A.1 ⊆ Finset.univ then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun A _ => by simp
        rw [heq, hc, Finset.card_univ, S.2]
        have hsub : r + 2 - (r + 1) = 1 := by omega
        rw [hsub, Nat.choose_one_right, Nat.cast_sub hcardS]
        push_cast
        ring
      have hdown :
          (∑ B : Slice E r, if B.1 ⊆ S.1 then (1 : ℝ) else 0) = (r + 1 : ℝ) := by
        have hc := sum_indicator_slice_between (T := ∅) (A := S.1) (k := r)
          (Finset.empty_subset S.1) (Nat.zero_le r)
        have heq : (∑ B : Slice E r, if B.1 ⊆ S.1 then (1 : ℝ) else 0) =
            ∑ B : Slice E r, if ∅ ⊆ B.1 ∧ B.1 ⊆ S.1 then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun B _ => by simp
        rw [heq, hc, Finset.card_empty, S.2, Nat.sub_zero, Nat.sub_zero,
          Nat.choose_succ_self_right]
        push_cast
        ring
      rw [hup, hdown]
      ring
    · rw [ite_eq_right hTS]
      have hcard_inter_lt : (S.1 ∩ T.1).card < r + 1 := by
        have hle : (S.1 ∩ T.1).card ≤ S.1.card := Finset.card_le_card Finset.inter_subset_left
        have hne : S.1 ∩ T.1 ≠ S.1 := by
          intro heq
          apply hTS
          apply Subtype.ext
          have hsub : S.1 ⊆ T.1 := by
            rw [← heq]
            exact Finset.inter_subset_right
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [S.2, T.2])).symm
        have hlt : (S.1 ∩ T.1).card < S.1.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne⟩)
        rwa [S.2] at hlt
      have hcard_union : (S.1 ∪ T.1).card + (S.1 ∩ T.1).card = 2 * (r + 1) := by
        rw [Finset.card_union_add_card_inter, S.2, T.2]
        ring
      by_cases hinter : (S.1 ∩ T.1).card = r
      · have hunion : (S.1 ∪ T.1).card = r + 2 := by omega
        have hup : (∑ A : Slice E (r + 2), if S.1 ∪ T.1 ⊆ A.1 then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single ⟨S.1 ∪ T.1, hunion⟩]
          · simp
          · intro A _ hAne
            rw [ite_eq_right]
            intro hsub
            apply hAne
            exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [hunion, A.2])).symm
          · intro h
            exact (h (Finset.mem_univ _)).elim
        have hdown : (∑ B : Slice E r, if B.1 ⊆ S.1 ∩ T.1 then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single ⟨S.1 ∩ T.1, hinter⟩]
          · simp
          · intro B _ hBne
            rw [ite_eq_right]
            intro hsub
            apply hBne
            exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [hinter, B.2]))
          · intro h
            exact (h (Finset.mem_univ _)).elim
        rw [hup, hdown]
        ring
      · have hinter_lt : (S.1 ∩ T.1).card < r := by omega
        have hunion_gt : r + 2 < (S.1 ∪ T.1).card := by omega
        have hup : (∑ A : Slice E (r + 2), if S.1 ∪ T.1 ⊆ A.1 then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun A _ => ?_
          rw [ite_eq_right]
          intro hsub
          have hle := Finset.card_le_card hsub
          rw [A.2] at hle
          omega
        have hdown : (∑ B : Slice E r, if B.1 ⊆ S.1 ∩ T.1 then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun B _ => ?_
          rw [ite_eq_right]
          intro hsub
          have hle := Finset.card_le_card hsub
          rw [B.2] at hle
          omega
        rw [hup, hdown]
        ring
  rw [Finset.sum_congr rfl fun T _ => hterm T]
  simp

end Operators

/-! ### Johnson Harmonic Subspaces and Lifts -/

section Harmonic

/-- The space `H_E^ℓ` of Johnson harmonic functions on `ℓ`-subsets of `E`, consisting of
functions whose lower shadows over every strictly smaller subset vanish. -/
def johnsonHarmonic (E : Type*) [Fintype E] [DecidableEq E] (ℓ : ℕ) :
    Submodule ℝ (Slice E ℓ → ℝ) where
  carrier :=
    {h : Slice E ℓ → ℝ |
      ∀ T : Finset E, T.card < ℓ → (∑ L : Slice E ℓ, if T ⊆ L.1 then h L else 0) = 0}
  add_mem' {h₁ h₂} hh₁ hh₂ T hT := by
    have hsum :
        (∑ L : Slice E ℓ, if T ⊆ L.1 then (h₁ + h₂) L else 0) =
          (∑ L : Slice E ℓ, if T ⊆ L.1 then h₁ L else 0) +
            (∑ L : Slice E ℓ, if T ⊆ L.1 then h₂ L else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun L _ => by simp only [Pi.add_apply]; split_ifs <;> ring
    rw [hsum, hh₁ T hT, hh₂ T hT, add_zero]
  zero_mem' T _ := by simp
  smul_mem' c {h} hh T hT := by
    have hsum :
        (∑ L : Slice E ℓ, if T ⊆ L.1 then (c • h) L else 0) =
          c * ∑ L : Slice E ℓ, if T ⊆ L.1 then h L else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun L _ => by
        simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
    rw [hsum, hh T hT, mul_zero]

section

variable {E : Type*} [Fintype E] [DecidableEq E]

@[simp]
theorem mem_johnsonHarmonic_iff {ℓ : ℕ} {h : Slice E ℓ → ℝ} :
    h ∈ johnsonHarmonic E ℓ ↔
      ∀ T : Finset E, T.card < ℓ → (∑ L : Slice E ℓ, if T ⊆ L.1 then h L else 0) = 0 :=
  Iff.rfl

@[simp]
theorem johnsonHarmonic_zero : johnsonHarmonic E 0 = ⊤ := by
  rw [eq_top_iff]
  intro h _
  rw [mem_johnsonHarmonic_iff]
  intro T hT
  exact (Nat.not_lt_zero _ hT).elim

/-- At positive degree `ℓ + 1`, the lower-shadow condition is equivalent to `downOp E ℓ h = 0`. -/
theorem mem_johnsonHarmonic_succ_iff_ker_downOp (ℓ : ℕ) (h : Slice E (ℓ + 1) → ℝ) :
    h ∈ johnsonHarmonic E (ℓ + 1) ↔ downOp E ℓ h = 0 := by
  constructor
  · intro hh
    ext B
    rw [downOp_apply, Pi.zero_apply]
    exact mem_johnsonHarmonic_iff.mp hh B.1 (by rw [B.2]; omega)
  · intro hker
    rw [mem_johnsonHarmonic_iff]
    intro T hT
    have hTle : T.card ≤ ℓ := by omega
    have hzero : (∑ B : Slice E ℓ, if T ⊆ B.1 then downOp E ℓ h B else 0) = 0 := by
      refine Finset.sum_eq_zero fun B _ => ?_
      rw [hker, Pi.zero_apply, ite_self]
    have hswap :
        (∑ B : Slice E ℓ, if T ⊆ B.1 then downOp E ℓ h B else 0) =
          ((ℓ + 1 - T.card : ℕ) : ℝ) * ∑ L : Slice E (ℓ + 1), if T ⊆ L.1 then h L else 0 := by
      simp only [downOp_apply]
      trans (∑ B : Slice E ℓ, ∑ L : Slice E (ℓ + 1),
          if T ⊆ B.1 ∧ B.1 ⊆ L.1 then h L else 0)
      · refine Finset.sum_congr rfl fun B _ => ?_
        by_cases hTB : T ⊆ B.1
        · rw [ite_eq_left hTB]
          exact Finset.sum_congr rfl fun L _ => by simp [hTB]
        · rw [ite_eq_right hTB]
          symm
          exact Finset.sum_eq_zero fun L _ => by simp [hTB]
      · rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun L _ => ?_
        by_cases hTL : T ⊆ L.1
        · rw [ite_eq_left hTL]
          have hpull :
              (∑ B : Slice E ℓ, if T ⊆ B.1 ∧ B.1 ⊆ L.1 then h L else 0) =
                (∑ B : Slice E ℓ, if T ⊆ B.1 ∧ B.1 ⊆ L.1 then (1 : ℝ) else 0) * h L := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
          rw [hpull, sum_indicator_slice_between hTL hTle, L.2]
          have hsymm : (ℓ + 1 - T.card).choose (ℓ - T.card) = ℓ + 1 - T.card := by
            have h1 : ℓ + 1 - T.card - (ℓ - T.card) = 1 := by omega
            rw [← Nat.choose_symm (show ℓ - T.card ≤ ℓ + 1 - T.card by omega), h1,
              Nat.choose_one_right]
          rw [hsymm]
        · rw [ite_eq_right hTL, mul_zero]
          refine Finset.sum_eq_zero fun B _ => ?_
          rw [ite_eq_right]
          intro hBL
          exact hTL (hBL.1.trans hBL.2)
    rw [hswap] at hzero
    have hpos : ((ℓ + 1 - T.card : ℕ) : ℝ) ≠ 0 := by
      have : 0 < ℓ + 1 - T.card := by omega
      exact_mod_cast this.ne'
    exact (mul_eq_zero.mp hzero).resolve_left hpos

/-- For positive degree, `johnsonHarmonic E (ℓ + 1)` equals the kernel of `downOp E ℓ`. -/
theorem johnsonHarmonic_succ_eq_ker_downOp (ℓ : ℕ) :
    johnsonHarmonic E (ℓ + 1) = LinearMap.ker (downOp E ℓ) := by
  ext h
  exact mem_johnsonHarmonic_succ_iff_ker_downOp ℓ h

end

/-- The lift operator sending functions on `ℓ`-subsets to functions on `a`-subsets by summing over
contained `ℓ`-subsets (identically zero when `a < ℓ`). -/
def harmonicLift (E : Type*) [Fintype E] [DecidableEq E] (ℓ a : ℕ) :
    (Slice E ℓ → ℝ) →ₗ[ℝ] (Slice E a → ℝ) where
  toFun h A := ∑ L : Slice E ℓ, if L.1 ⊆ A.1 then h L else 0
  map_add' h₁ h₂ := by
    ext A
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun L _ => by split_ifs <;> ring
  map_smul' c h := by
    ext A
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun L _ => by split_ifs <;> ring

variable {E : Type*} [Fintype E] [DecidableEq E]

@[simp]
theorem harmonicLift_apply {ℓ a : ℕ} (h : Slice E ℓ → ℝ) (A : Slice E a) :
    harmonicLift E ℓ a h A = ∑ L : Slice E ℓ, if L.1 ⊆ A.1 then h L else 0 := by
  simp only [harmonicLift, LinearMap.coe_mk, AddHom.coe_mk]

/-- Lifting from level `ℓ` to level `ℓ` is the identity. -/
@[simp]
theorem harmonicLift_self {ℓ : ℕ} (h : Slice E ℓ → ℝ) :
    harmonicLift E ℓ ℓ h = h := by
  ext A
  rw [harmonicLift_apply, Finset.sum_eq_single A]
  · simp
  · intro L _ hLA
    rw [ite_eq_right]
    intro hsub
    exact hLA (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [L.2, A.2])))
  · intro hA
    exact (hA (Finset.mem_univ A)).elim

/-- Lifting from level `ℓ` to a strictly smaller level `a < ℓ` is identically zero. -/
theorem harmonicLift_of_lt {ℓ a : ℕ} (h : a < ℓ) :
    harmonicLift E ℓ a = 0 := by
  refine LinearMap.ext fun f => funext fun A => ?_
  simp only [harmonicLift_apply, LinearMap.zero_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun L _ => ?_
  rw [ite_eq_right]
  intro hsub
  have hle := Finset.card_le_card hsub
  rw [L.2, A.2] at hle
  omega

/-- Lifting a degree-`0` function to any level `a` yields the constant function with value at
`∅`. -/
theorem harmonicLift_zero (a : ℕ) (h : Slice E 0 → ℝ) (A : Slice E a) :
    harmonicLift E 0 a h A = h ⟨∅, Finset.card_empty⟩ := by
  rw [harmonicLift_apply, Finset.sum_eq_single ⟨∅, Finset.card_empty⟩]
  · simp
  · intro L _ hL
    exfalso
    exact hL (Subtype.ext (Finset.card_eq_zero.mp L.2))
  · intro h0
    exact (h0 (Finset.mem_univ _)).elim

/-- Applying `upOp E a` to a lift `harmonicLift E ℓ a h` scales `harmonicLift E ℓ (a + 1) h`
by `a + 1 - ℓ`. -/
theorem upOp_harmonicLift {ℓ a : ℕ} (hℓa : ℓ ≤ a) (h : Slice E ℓ → ℝ) :
    upOp E a (harmonicLift E ℓ a h) =
      ((a + 1 - ℓ : ℕ) : ℝ) • harmonicLift E ℓ (a + 1) h := by
  ext A
  simp only [upOp_apply, harmonicLift_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  trans (∑ B : Slice E a, ∑ L : Slice E ℓ, if L.1 ⊆ B.1 ∧ B.1 ⊆ A.1 then h L else 0)
  · refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hBA : B.1 ⊆ A.1
    · rw [ite_eq_left hBA]
      exact Finset.sum_congr rfl fun L _ => by simp [hBA]
    · rw [ite_eq_right hBA]
      symm
      exact Finset.sum_eq_zero fun L _ => by simp [hBA]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ => ?_
    by_cases hLA : L.1 ⊆ A.1
    · rw [ite_eq_left hLA]
      have hpull :
          (∑ B : Slice E a, if L.1 ⊆ B.1 ∧ B.1 ⊆ A.1 then h L else 0) =
            (∑ B : Slice E a, if L.1 ⊆ B.1 ∧ B.1 ⊆ A.1 then (1 : ℝ) else 0) * h L := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
      rw [hpull, sum_indicator_slice_between hLA (by rw [L.2]; exact hℓa), A.2, L.2]
      have hsymm : (a + 1 - ℓ).choose (a - ℓ) = a + 1 - ℓ := by
        have h1 : a + 1 - ℓ - (a - ℓ) = 1 := by omega
        rw [← Nat.choose_symm (show a - ℓ ≤ a + 1 - ℓ by omega), h1, Nat.choose_one_right]
      rw [hsymm]
    · rw [ite_eq_right hLA, mul_zero]
      refine Finset.sum_eq_zero fun B _ => ?_
      rw [ite_eq_right]
      intro hLBA
      exact hLA (hLBA.1.trans hLBA.2)

/-- The constant eigenvalue identity `D_{r+1} U_r = (r + 1 - ℓ)(|E| - r - ℓ) · I` on lifted
Johnson harmonic functions of degree `ℓ ≤ r`. -/
theorem downOp_upOp_harmonicLift {ℓ r : ℕ} (hℓr : ℓ ≤ r)
    {h : Slice E ℓ → ℝ} (hh : h ∈ johnsonHarmonic E ℓ) :
    downOp E r (upOp E r (harmonicLift E ℓ r h)) =
      (((r + 1 - ℓ : ℕ) : ℝ) * ((Fintype.card E : ℝ) - (r : ℝ) - (ℓ : ℝ))) •
        harmonicLift E ℓ r h := by
  induction r, hℓr using Nat.le_induction with
  | base =>
    rw [harmonicLift_self]
    have hsub : ℓ + 1 - ℓ = 1 := by omega
    rw [hsub, Nat.cast_one, one_mul]
    cases ℓ with
    | zero =>
      simpa using downOp_upOp_zero h
    | succ k =>
      have hcomm := downOp_upOp_sub_upOp_downOp k h
      have hker : downOp E k h = 0 := (mem_johnsonHarmonic_succ_iff_ker_downOp k h).mp hh
      rw [hker, map_zero, sub_zero] at hcomm
      rw [hcomm]
      congr 1
      push_cast
      ring
  | succ r hℓr ih =>
    have hcomm := downOp_upOp_sub_upOp_downOp r (harmonicLift E ℓ (r + 1) h)
    have hup := upOp_harmonicLift hℓr h
    have hdown_up :
        ((r + 1 - ℓ : ℕ) : ℝ) • downOp E r (harmonicLift E ℓ (r + 1) h) =
          (((r + 1 - ℓ : ℕ) : ℝ) * ((Fintype.card E : ℝ) - (r : ℝ) - (ℓ : ℝ))) •
            harmonicLift E ℓ r h := by
      rw [← map_smul, ← hup, ih]
    have hc_ne : ((r + 1 - ℓ : ℕ) : ℝ) ≠ 0 := by
      have : 0 < r + 1 - ℓ := by omega
      exact_mod_cast this.ne'
    have hdown :
        downOp E r (harmonicLift E ℓ (r + 1) h) =
          ((Fintype.card E : ℝ) - (r : ℝ) - (ℓ : ℝ)) • harmonicLift E ℓ r h := by
      apply smul_right_injective (Slice E r → ℝ) hc_ne
      dsimp only
      rw [hdown_up, smul_smul]
    have hup_down :
        upOp E r (downOp E r (harmonicLift E ℓ (r + 1) h)) =
          (((r + 1 - ℓ : ℕ) : ℝ) * ((Fintype.card E : ℝ) - (r : ℝ) - (ℓ : ℝ))) •
            harmonicLift E ℓ (r + 1) h := by
      rw [hdown, map_smul, hup, smul_smul, mul_comm]
    have hres := eq_add_of_sub_eq hcomm
    rw [hres, hup_down, ← add_smul]
    congr 1
    have hcast1 : ((r + 1 - ℓ : ℕ) : ℝ) = (r : ℝ) + 1 - (ℓ : ℝ) := by
      rw [Nat.cast_sub (by omega : ℓ ≤ r + 1)]
      push_cast
      ring
    have hcast2 : ((r + 1 + 1 - ℓ : ℕ) : ℝ) = (r : ℝ) + 2 - (ℓ : ℝ) := by
      rw [Nat.cast_sub (by omega : ℓ ≤ r + 1 + 1)]
      push_cast
      ring
    rw [hcast1, hcast2]
    push_cast
    ring

/-- Action of `downOp E r` on a lifted Johnson harmonic function of degree `ℓ ≤ r`. -/
theorem downOp_harmonicLift {ℓ r : ℕ} (hℓr : ℓ ≤ r)
    {h : Slice E ℓ → ℝ} (hh : h ∈ johnsonHarmonic E ℓ) :
    downOp E r (harmonicLift E ℓ (r + 1) h) =
      ((Fintype.card E : ℝ) - (r : ℝ) - (ℓ : ℝ)) • harmonicLift E ℓ r h := by
  have hc_ne : ((r + 1 - ℓ : ℕ) : ℝ) ≠ 0 := by
    have : 0 < r + 1 - ℓ := by omega
    exact_mod_cast this.ne'
  apply smul_right_injective (Slice E r → ℝ) hc_ne
  dsimp only
  rw [← map_smul, ← upOp_harmonicLift hℓr h, downOp_upOp_harmonicLift hℓr hh, smul_smul]

end Harmonic

/-! ### Johnson Harmonic Decomposition -/

section Decomposition

/-- The degree-`ℓ` lifted Johnson harmonic subspace inside `Slice E a → ℝ`. -/
def liftedHarmonicSubspace (E : Type*) [Fintype E] [DecidableEq E] (a ℓ : ℕ) :
    Submodule ℝ (Slice E a → ℝ) :=
  (johnsonHarmonic E ℓ).map (harmonicLift E ℓ a)

variable {E : Type*} [Fintype E] [DecidableEq E]

@[simp]
theorem mem_liftedHarmonicSubspace_iff {a ℓ : ℕ} {f : Slice E a → ℝ} :
    f ∈ liftedHarmonicSubspace E a ℓ ↔
      ∃ h ∈ johnsonHarmonic E ℓ, harmonicLift E ℓ a h = f :=
  Iff.rfl

/-- Orthogonality of lifted harmonic functions when `ℓ₁ < ℓ₂`. -/
private theorem sliceInner_harmonicLift_eq_zero_of_lt {a ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ < ℓ₂)
    {h₁ : Slice E ℓ₁ → ℝ} {h₂ : Slice E ℓ₂ → ℝ} (hh₂ : h₂ ∈ johnsonHarmonic E ℓ₂) :
    sliceInner (harmonicLift E ℓ₁ a h₁) (harmonicLift E ℓ₂ a h₂) = 0 := by
  by_cases ha : a < ℓ₂
  · rw [harmonicLift_of_lt ha, LinearMap.zero_apply, sliceInner_zero_right]
  · have hℓ₂a : ℓ₂ ≤ a := by omega
    clear ha
    induction a, hℓ₂a using Nat.le_induction with
    | base =>
      cases ℓ₂ with
      | zero => omega
      | succ k =>
        have hℓ₁k : ℓ₁ ≤ k := by omega
        have hc_ne : ((k + 1 - ℓ₁ : ℕ) : ℝ) ≠ 0 := by
          have : 0 < k + 1 - ℓ₁ := by omega
          exact_mod_cast this.ne'
        have hmul :
            ((k + 1 - ℓ₁ : ℕ) : ℝ) *
              sliceInner (harmonicLift E ℓ₁ (k + 1) h₁)
                (harmonicLift E (k + 1) (k + 1) h₂) = 0 := by
          rw [harmonicLift_self, ← sliceInner_smul_left, ← upOp_harmonicLift hℓ₁k h₁,
            sliceInner_upOp_eq_downOp, (mem_johnsonHarmonic_succ_iff_ker_downOp k h₂).mp hh₂,
            sliceInner_zero_right]
        exact (mul_eq_zero.mp hmul).resolve_left hc_ne
    | succ a hℓ₂a ih =>
      have hℓ₁a : ℓ₁ ≤ a := hℓ.le.trans hℓ₂a
      have hc_ne : ((a + 1 - ℓ₁ : ℕ) : ℝ) ≠ 0 := by
        have : 0 < a + 1 - ℓ₁ := by omega
        exact_mod_cast this.ne'
      have hmul :
          ((a + 1 - ℓ₁ : ℕ) : ℝ) *
            sliceInner (harmonicLift E ℓ₁ (a + 1) h₁) (harmonicLift E ℓ₂ (a + 1) h₂) = 0 := by
        rw [← sliceInner_smul_left, ← upOp_harmonicLift hℓ₁a h₁, sliceInner_upOp_eq_downOp,
          downOp_harmonicLift hℓ₂a hh₂, sliceInner_smul_right, ih, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left hc_ne

/-- Lifted Johnson harmonic functions of distinct degrees are orthogonal under `sliceInner`. -/
theorem sliceInner_harmonicLift_eq_zero_of_ne {a ℓ₁ ℓ₂ : ℕ} (hne : ℓ₁ ≠ ℓ₂)
    {h₁ : Slice E ℓ₁ → ℝ} (hh₁ : h₁ ∈ johnsonHarmonic E ℓ₁)
    {h₂ : Slice E ℓ₂ → ℝ} (hh₂ : h₂ ∈ johnsonHarmonic E ℓ₂) :
    sliceInner (harmonicLift E ℓ₁ a h₁) (harmonicLift E ℓ₂ a h₂) = 0 := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact sliceInner_harmonicLift_eq_zero_of_lt hlt hh₂
  · rw [sliceInner_comm]
    exact sliceInner_harmonicLift_eq_zero_of_lt hgt hh₁

/-- Distinct lifted harmonic subspaces are pairwise orthogonal under `sliceInner`. -/
theorem sliceInner_liftedHarmonicSubspace_eq_zero {a ℓ₁ ℓ₂ : ℕ} (hne : ℓ₁ ≠ ℓ₂)
    {f₁ f₂ : Slice E a → ℝ}
    (hf₁ : f₁ ∈ liftedHarmonicSubspace E a ℓ₁)
    (hf₂ : f₂ ∈ liftedHarmonicSubspace E a ℓ₂) :
    sliceInner f₁ f₂ = 0 := by
  rcases mem_liftedHarmonicSubspace_iff.mp hf₁ with ⟨h₁, hh₁, rfl⟩
  rcases mem_liftedHarmonicSubspace_iff.mp hf₂ with ⟨h₂, hh₂, rfl⟩
  exact sliceInner_harmonicLift_eq_zero_of_ne hne hh₁ hh₂

omit [DecidableEq E] in
/-- Any pairwise `sliceInner`-orthogonal family of submodules is independent (`iSupIndep`). -/
private theorem iSupIndep_of_pairwise_sliceInner_eq_zero {ι : Type*} {a : ℕ}
    (W : ι → Submodule ℝ (Slice E a → ℝ))
    (horth : ∀ ⦃i j⦄, i ≠ j → ∀ f ∈ W i, ∀ g ∈ W j, sliceInner f g = 0) :
    iSupIndep W := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum j hj
  have h0 : sliceInner (v j) (∑ i ∈ s, v i) = 0 := by
    rw [hsum, sliceInner_zero_right]
  rw [sliceInner_sum_right, Finset.sum_eq_single j] at h0
  · exact (sliceInner_self_eq_zero (v j)).mp h0
  · intro i hi hij
    exact horth hij.symm (v j) (hv j hj) (v i) (hv i hi)
  · intro hj'
    exact (hj' hj).elim

/-- The lifted harmonic subspaces form an independent family over `ℕ`. -/
theorem iSupIndep_liftedHarmonicSubspace (a : ℕ) :
    iSupIndep (fun ℓ : ℕ => liftedHarmonicSubspace E a ℓ) :=
  iSupIndep_of_pairwise_sliceInner_eq_zero _ fun _ _ hne _ hf₁ _ hf₂ =>
    sliceInner_liftedHarmonicSubspace_eq_zero hne hf₁ hf₂

/-- The lifted harmonic subspaces indexed by `Fin m` form an independent family. -/
theorem iSupIndep_liftedHarmonicSubspace_fin (a m : ℕ) :
    iSupIndep (fun ℓ : Fin m => liftedHarmonicSubspace E a ℓ.1) :=
  iSupIndep_of_pairwise_sliceInner_eq_zero _ fun _ _ hne _ hf₁ _ hf₂ =>
    sliceInner_liftedHarmonicSubspace_eq_zero (Fin.val_ne_of_ne hne) hf₁ hf₂

/-- On `johnsonHarmonic E ℓ`, the lift to level `a` is injective whenever `ℓ ≤ a` and
`a + ℓ ≤ |E|`. -/
theorem harmonicLift_injective_on_johnsonHarmonic {a ℓ : ℕ}
    (hℓa : ℓ ≤ a) (hℓN : a + ℓ ≤ Fintype.card E)
    {h : Slice E ℓ → ℝ} (hh : h ∈ johnsonHarmonic E ℓ)
    (h0 : harmonicLift E ℓ a h = 0) : h = 0 := by
  induction a, hℓa using Nat.le_induction with
  | base =>
    simpa [harmonicLift_self] using h0
  | succ a hℓa ih =>
    have hdown := downOp_harmonicLift hℓa hh
    rw [h0, map_zero] at hdown
    have hc_ne : ((Fintype.card E : ℝ) - (a : ℝ) - (ℓ : ℝ)) ≠ 0 := by
      have hlt : (a : ℝ) + (ℓ : ℝ) < (Fintype.card E : ℝ) := by
        exact_mod_cast (show a + ℓ < Fintype.card E by omega)
      linarith
    have hprev : harmonicLift E ℓ a h = 0 :=
      (smul_eq_zero.mp hdown.symm).resolve_left hc_ne
    exact ih (by omega) hprev

/-- When `ℓ ≤ a` and `a + ℓ ≤ |E|`, lifting preserves the dimension of `johnsonHarmonic E ℓ`. -/
theorem finrank_liftedHarmonicSubspace {a ℓ : ℕ}
    (hℓa : ℓ ≤ a) (hℓN : a + ℓ ≤ Fintype.card E) :
    Module.finrank ℝ (liftedHarmonicSubspace E a ℓ) =
      Module.finrank ℝ (johnsonHarmonic E ℓ) := by
  let L : johnsonHarmonic E ℓ →ₗ[ℝ] (Slice E a → ℝ) :=
    (harmonicLift E ℓ a).domRestrict (johnsonHarmonic E ℓ)
  have hrange : LinearMap.range L = liftedHarmonicSubspace E a ℓ := by
    ext f
    simp only [LinearMap.mem_range, mem_liftedHarmonicSubspace_iff, L,
      LinearMap.domRestrict_apply]
    exact ⟨fun ⟨⟨h, hh⟩, hf⟩ => ⟨h, hh, hf⟩, fun ⟨h, hh, hf⟩ => ⟨⟨h, hh⟩, hf⟩⟩
  have hker : LinearMap.ker L = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro ⟨h, hh⟩ hmem
    have h0 : harmonicLift E ℓ a h = 0 := hmem
    exact Subtype.ext (harmonicLift_injective_on_johnsonHarmonic hℓa hℓN hh h0)
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, hker, finrank_bot, add_zero] at hrk
  exact hrk

/-- Injectivity of `upOp E ℓ` on the full slice space when `2 * (ℓ + 1) ≤ |E|`. -/
private theorem upOp_injective_of_two_mul_succ_le {ℓ : ℕ}
    (hℓ : 2 * (ℓ + 1) ≤ Fintype.card E) :
    Function.Injective (upOp E ℓ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hdu : downOp E ℓ (upOp E ℓ f) = 0 := by rw [hf, map_zero]
  cases ℓ with
  | zero =>
    rw [downOp_upOp_zero] at hdu
    have hN : (Fintype.card E : ℝ) ≠ 0 := by
      have : 0 < Fintype.card E := by omega
      exact_mod_cast this.ne'
    exact (smul_eq_zero.mp hdu).resolve_left hN
  | succ k =>
    have hcomm := downOp_upOp_sub_upOp_downOp k f
    rw [hdu, zero_sub] at hcomm
    have hinner :
        sliceInner (upOp E k (downOp E k f)) f +
          ((Fintype.card E : ℝ) - 2 * (k + 1 : ℝ)) * sliceInner f f = 0 := by
      have h1 :
          upOp E k (downOp E k f) + ((Fintype.card E : ℝ) - 2 * (k + 1 : ℝ)) • f = 0 := by
        have := congrArg Neg.neg hcomm
        simp only [neg_neg] at this
        rw [this, neg_add_cancel]
      have h2 := congrArg (fun g => sliceInner g f) h1
      simpa only [sliceInner_add_left, sliceInner_smul_left, sliceInner_zero_left] using h2
    rw [sliceInner_upOp_eq_downOp] at hinner
    have hnn1 : 0 ≤ sliceInner (downOp E k f) (downOp E k f) := sliceInner_self_nonneg _
    have hnn2 : 0 ≤ sliceInner f f := sliceInner_self_nonneg _
    have hpos : (0 : ℝ) < (Fintype.card E : ℝ) - 2 * (k + 1 : ℝ) := by
      have hlt : 2 * (k + 1) < Fintype.card E := by omega
      have hlt' : (2 * (k + 1 : ℕ) : ℝ) < (Fintype.card E : ℝ) := by exact_mod_cast hlt
      push_cast at hlt'
      linarith
    have hff : sliceInner f f = 0 := by nlinarith
    exact (sliceInner_self_eq_zero f).mp hff

/-- Exact additive rank relation `(|E|).choose ℓ + dim H_E^{ℓ+1} = (|E|).choose (ℓ + 1)`
when `2 * (ℓ + 1) ≤ |E|`. -/
private theorem choose_add_finrank_johnsonHarmonic_succ {ℓ : ℕ}
    (hℓ : 2 * (ℓ + 1) ≤ Fintype.card E) :
    (Fintype.card E).choose ℓ + Module.finrank ℝ (johnsonHarmonic E (ℓ + 1)) =
      (Fintype.card E).choose (ℓ + 1) := by
  let T : (Slice E ℓ → ℝ) →ₗ[ℝ] (Slice E ℓ → ℝ) := (downOp E ℓ).comp (upOp E ℓ)
  have hkerT : LinearMap.ker T = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    have h0 : sliceInner (upOp E ℓ f) (upOp E ℓ f) = 0 := by
      rw [sliceInner_upOp_eq_downOp]
      change sliceInner f (T f) = 0
      rw [show T f = 0 from hf, sliceInner_zero_right]
    have huf : upOp E ℓ f = 0 := (sliceInner_self_eq_zero _).mp h0
    exact upOp_injective_of_two_mul_succ_le hℓ (by simpa using huf)
  have hrangeT : LinearMap.range T = ⊤ :=
    (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank rfl).mp hkerT
  have hrange_down : LinearMap.range (downOp E ℓ) = ⊤ := by
    rw [eq_top_iff, ← hrangeT]
    rintro g ⟨f, rfl⟩
    exact ⟨upOp E ℓ f, rfl⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker (downOp E ℓ)
  rw [hrange_down, ← johnsonHarmonic_succ_eq_ker_downOp, finrank_top,
    Module.finrank_pi, Module.finrank_pi, card_slice, card_slice] at hrk
  exact hrk

/-- The degree-`0` Johnson harmonic space is `1`-dimensional (the constants). -/
theorem finrank_johnsonHarmonic_zero :
    Module.finrank ℝ (johnsonHarmonic E 0) = 1 := by
  rw [johnsonHarmonic_zero, finrank_top, Module.finrank_pi, card_slice, Nat.choose_zero_right]

/-- Dimension formula for the degree-`(ℓ + 1)` Johnson harmonic space when `2 * (ℓ + 1) ≤ |E|`. -/
theorem finrank_johnsonHarmonic_succ {ℓ : ℕ} (hℓ : 2 * (ℓ + 1) ≤ Fintype.card E) :
    Module.finrank ℝ (johnsonHarmonic E (ℓ + 1)) =
      (Fintype.card E).choose (ℓ + 1) - (Fintype.card E).choose ℓ := by
  have h := choose_add_finrank_johnsonHarmonic_succ hℓ
  omega

/-- Telescoping sum of dimensions of the lifted harmonic subspaces up to degree `k`. -/
private theorem sum_finrank_liftedHarmonicSubspace {a k : ℕ}
    (ha : a ≤ Fintype.card E) (hk : k ≤ min a (Fintype.card E - a)) :
    (∑ ℓ : Fin (k + 1), Module.finrank ℝ (liftedHarmonicSubspace E a ℓ.1)) =
      (Fintype.card E).choose k := by
  induction k with
  | zero =>
    rw [Fin.sum_univ_one, Fin.val_zero,
      finrank_liftedHarmonicSubspace (Nat.zero_le a) (by omega),
      finrank_johnsonHarmonic_zero, Nat.choose_zero_right]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega),
      finrank_liftedHarmonicSubspace (by omega) (by omega)]
    exact choose_add_finrank_johnsonHarmonic_succ (by omega)

/-- Johnson harmonic decomposition: the orthogonal lifted harmonic subspaces of degrees
`0 ≤ ℓ ≤ min(a, |E| - a)` span the entire slice function space `Slice E a → ℝ`. -/
theorem johnson_harmonic_decomp {a : ℕ} (ha : a ≤ Fintype.card E) :
    (⨆ ℓ : Fin (min a (Fintype.card E - a) + 1), liftedHarmonicSubspace E a ℓ.1) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep
      (iSupIndep_liftedHarmonicSubspace_fin a _),
    sum_finrank_liftedHarmonicSubspace ha le_rfl, Module.finrank_pi, card_slice]
  by_cases hle : a ≤ Fintype.card E - a
  · rw [min_eq_left hle]
  · rw [min_eq_right (by omega), Nat.choose_symm ha]

/-- Every function on the `a`-slice admits a decomposition as a sum of lifted Johnson harmonic
functions of degrees `0 ≤ ℓ ≤ min(a, |E| - a)`. -/
theorem exists_harmonic_decomp {a : ℕ} (ha : a ≤ Fintype.card E) (f : Slice E a → ℝ) :
    ∃ h : (ℓ : Fin (min a (Fintype.card E - a) + 1)) → johnsonHarmonic E ℓ.1,
      f = ∑ ℓ, harmonicLift E ℓ.1 a (h ℓ).1 := by
  classical
  have hmem :
      f ∈ ⨆ ℓ ∈ (Finset.univ : Finset (Fin (min a (Fintype.card E - a) + 1))),
        liftedHarmonicSubspace E a ℓ.1 := by
    simp [johnson_harmonic_decomp ha]
  rcases (Submodule.mem_iSup_finset_iff_exists_sum _ f).mp hmem with ⟨μ, hμ⟩
  have hex : ∀ ℓ : Fin (min a (Fintype.card E - a) + 1),
      ∃ h : johnsonHarmonic E ℓ.1, harmonicLift E ℓ.1 a h.1 = (μ ℓ).1 := fun ℓ => by
    rcases mem_liftedHarmonicSubspace_iff.mp (μ ℓ).2 with ⟨h, hh, hlift⟩
    exact ⟨⟨h, hh⟩, hlift⟩
  choose h hh using hex
  refine ⟨h, ?_⟩
  rw [← hμ]
  exact Finset.sum_congr rfl fun ℓ _ => (hh ℓ).symm

/-- Uniqueness of the Johnson harmonic decomposition of a function on `Slice E a`. -/
theorem harmonic_decomp_unique {a : ℕ} (ha : a ≤ Fintype.card E)
    {h₁ h₂ : (ℓ : Fin (min a (Fintype.card E - a) + 1)) → johnsonHarmonic E ℓ.1}
    (heq : ∑ ℓ, harmonicLift E ℓ.1 a (h₁ ℓ).1 = ∑ ℓ, harmonicLift E ℓ.1 a (h₂ ℓ).1) :
    h₁ = h₂ := by
  have hind := (iSupIndep_iff_finsetSum_eq_imp_eq
    (fun ℓ : Fin (min a (Fintype.card E - a) + 1) => liftedHarmonicSubspace E a ℓ.1)).mp
    (iSupIndep_liftedHarmonicSubspace_fin a (min a (Fintype.card E - a) + 1))
  have hterm := hind Finset.univ
    (fun ℓ => harmonicLift E ℓ.1 a (h₁ ℓ).1)
    (fun ℓ => harmonicLift E ℓ.1 a (h₂ ℓ).1)
    (fun ℓ _ => ⟨⟨(h₁ ℓ).1, (h₁ ℓ).2, rfl⟩, ⟨(h₂ ℓ).1, (h₂ ℓ).2, rfl⟩⟩)
    heq
  ext ℓ S
  have hdiff : harmonicLift E ℓ.1 a ((h₁ ℓ).1 - (h₂ ℓ).1) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hterm ℓ (Finset.mem_univ ℓ)
  have hsub_mem : (h₁ ℓ).1 - (h₂ ℓ).1 ∈ johnsonHarmonic E ℓ.1 :=
    Submodule.sub_mem _ (h₁ ℓ).2 (h₂ ℓ).2
  have hzero := harmonicLift_injective_on_johnsonHarmonic
    (by omega) (by omega) hsub_mem hdiff
  exact congrFun (sub_eq_zero.mp hzero) S

end Decomposition

/-! ### Disjointness Averaging -/

section DisjointAverage

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Inclusion-exclusion identity: the sum of a Johnson harmonic function `h` over `ℓ`-subsets
disjoint from `A` equals `(-1)^ℓ` times the lift of `h` at `A`. -/
theorem sum_disjoint_harmonic {ℓ a : ℕ} {h : Slice E ℓ → ℝ}
    (hh : h ∈ johnsonHarmonic E ℓ) (A : Slice E a) :
    (∑ L : Slice E ℓ, if Disjoint A.1 L.1 then h L else 0) =
      (-1 : ℝ) ^ ℓ * harmonicLift E ℓ a h A := by
  have hstep1 :
      (∑ L : Slice E ℓ, if Disjoint A.1 L.1 then h L else 0) =
        ∑ J ∈ A.1.powerset, (-1 : ℝ) ^ J.card *
          (∑ L : Slice E ℓ, if J ⊆ L.1 then h L else 0) := by
    trans (∑ L : Slice E ℓ,
        ∑ J ∈ A.1.powerset, if J ⊆ L.1 then (-1 : ℝ) ^ J.card * h L else 0)
    · refine Finset.sum_congr rfl fun L _ => ?_
      have hie := Finset.sum_powerset_neg_one_pow_card_of_ring (R := ℝ) (A.1 ∩ L.1)
      have hdisj : Disjoint A.1 L.1 ↔ A.1 ∩ L.1 = ∅ := Finset.disjoint_iff_inter_eq_empty
      have hfilt :
          (∑ J ∈ A.1.powerset, if J ⊆ L.1 then (-1 : ℝ) ^ J.card else 0) =
            ∑ J ∈ (A.1 ∩ L.1).powerset, (-1 : ℝ) ^ J.card := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext J
        simp [Finset.mem_powerset, Finset.subset_inter_iff]
      have hmul :
          (∑ J ∈ A.1.powerset, if J ⊆ L.1 then (-1 : ℝ) ^ J.card * h L else 0) =
            (∑ J ∈ A.1.powerset, if J ⊆ L.1 then (-1 : ℝ) ^ J.card else 0) * h L := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun J _ => by split_ifs <;> ring
      rw [hmul, hfilt, hie]
      by_cases hd : Disjoint A.1 L.1
      · rw [ite_eq_left hd, ite_eq_left (hdisj.mp hd), one_mul]
      · rw [ite_eq_right hd, ite_eq_right (mt hdisj.mpr hd), zero_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun L _ => by split_ifs <;> ring
  rw [hstep1, harmonicLift_apply, Finset.mul_sum]
  have hrestrict :
      (∑ J ∈ A.1.powerset,
          (-1 : ℝ) ^ J.card * ∑ L : Slice E ℓ, if J ⊆ L.1 then h L else 0) =
        ∑ J ∈ A.1.powersetCard ℓ,
          (-1 : ℝ) ^ J.card * ∑ L : Slice E ℓ, if J ⊆ L.1 then h L else 0 := by
    have hpc : A.1.powersetCard ℓ = A.1.powerset.filter (fun J => J.card = ℓ) := by
      ext J
      simp [Finset.mem_powersetCard, Finset.mem_powerset]
    rw [hpc, Finset.sum_filter]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases hJ : J.card = ℓ
    · rw [ite_eq_left hJ]
    · rw [ite_eq_right hJ]
      rcases Nat.lt_or_gt_of_ne hJ with hlt | hgt
      · rw [mem_johnsonHarmonic_iff.mp hh J hlt, mul_zero]
      · have hzero : (∑ L : Slice E ℓ, if J ⊆ L.1 then h L else 0) = 0 := by
          refine Finset.sum_eq_zero fun L _ => ?_
          rw [ite_eq_right]
          intro hsub
          have hle := Finset.card_le_card hsub
          rw [L.2] at hle
          omega
        rw [hzero, mul_zero]
  rw [hrestrict]
  have hfilt_rhs :
      (∑ L : Slice E ℓ, (-1 : ℝ) ^ ℓ * if L.1 ⊆ A.1 then h L else 0) =
        ∑ L ∈ Finset.univ.filter (fun L : Slice E ℓ => L.1 ⊆ A.1), (-1 : ℝ) ^ ℓ * h L := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun L _ => by split_ifs <;> ring
  rw [hfilt_rhs]
  refine Finset.sum_bij (fun J hJ => ⟨J, (Finset.mem_powersetCard.mp hJ).2⟩) ?_ ?_ ?_ ?_
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_powersetCard.mp hJ).1
  · intro J₁ _ J₂ _ heq
    exact congrArg Subtype.val heq
  · intro L hL
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
    exact ⟨L.1, Finset.mem_powersetCard.mpr ⟨hL, L.2⟩, rfl⟩
  · intro J hJ
    have hcard : J.card = ℓ := (Finset.mem_powersetCard.mp hJ).2
    have hpow : (-1 : ℝ) ^ J.card = (-1 : ℝ) ^ ℓ := congrArg (fun n => (-1 : ℝ) ^ n) hcard
    rw [hpow]
    congr 1
    rw [Finset.sum_eq_single ⟨J, hcard⟩]
    · simp
    · intro L _ hLne
      rw [ite_eq_right]
      intro hsub
      apply hLne
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, L.2])).symm
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim

/-- Disjointness averaging identity for a lifted Johnson harmonic function `harmonicLift E ℓ b h`,
including the degenerate case `(Fintype.card E - a).descFactorial ℓ = 0`. -/
theorem disjoint_average_harmonicLift {ℓ a b : ℕ} {h : Slice E ℓ → ℝ}
    (hh : h ∈ johnsonHarmonic E ℓ) (A : Slice E a) (hb : b ≤ Fintype.card E - a) :
    (((Fintype.card E - a).choose b : ℝ)⁻¹) *
        (∑ B : Slice E b, if Disjoint A.1 B.1 then harmonicLift E ℓ b h B else 0) =
      if (Fintype.card E - a).descFactorial ℓ = 0 then 0
      else (-1 : ℝ) ^ ℓ *
        ((b.descFactorial ℓ : ℝ) / ((Fintype.card E - a).descFactorial ℓ : ℝ)) *
        harmonicLift E ℓ a h A := by
  by_cases hdesc : (Fintype.card E - a).descFactorial ℓ = 0
  · rw [ite_eq_left hdesc]
    have hlt : Fintype.card E - a < ℓ := Nat.descFactorial_eq_zero_iff_lt.mp hdesc
    have hbl : b < ℓ := lt_of_le_of_lt hb hlt
    rw [harmonicLift_of_lt hbl]
    simp
  · rw [ite_eq_right hdesc]
    have hℓM : ℓ ≤ Fintype.card E - a :=
      Nat.not_lt.mp (mt Nat.descFactorial_eq_zero_iff_lt.mpr hdesc)
    by_cases hbl : b < ℓ
    · rw [harmonicLift_of_lt hbl, Nat.descFactorial_eq_zero_iff_lt.mpr hbl]
      simp
    · have hℓb : ℓ ≤ b := Nat.not_lt.mp hbl
      have hswap :
          (∑ B : Slice E b, if Disjoint A.1 B.1 then harmonicLift E ℓ b h B else 0) =
            (((Fintype.card E - a - ℓ).choose (b - ℓ) : ℕ) : ℝ) *
              ∑ L : Slice E ℓ, if Disjoint A.1 L.1 then h L else 0 := by
        simp only [harmonicLift_apply]
        trans (∑ B : Slice E b, ∑ L : Slice E ℓ,
            if L.1 ⊆ B.1 ∧ B.1 ⊆ A.1ᶜ then h L else 0)
        · refine Finset.sum_congr rfl fun B _ => ?_
          have hdisjB : Disjoint A.1 B.1 ↔ B.1 ⊆ A.1ᶜ :=
            Finset.subset_compl_iff_disjoint_left.symm
          by_cases hBA : B.1 ⊆ A.1ᶜ
          · rw [ite_eq_left (hdisjB.mpr hBA)]
            exact Finset.sum_congr rfl fun L _ => by simp [hBA]
          · rw [ite_eq_right (mt hdisjB.mp hBA)]
            symm
            exact Finset.sum_eq_zero fun L _ => by simp [hBA]
        · rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun L _ => ?_
          have hdisjL : Disjoint A.1 L.1 ↔ L.1 ⊆ A.1ᶜ :=
            Finset.subset_compl_iff_disjoint_left.symm
          by_cases hLA : L.1 ⊆ A.1ᶜ
          · rw [ite_eq_left (hdisjL.mpr hLA)]
            have hpull :
                (∑ B : Slice E b, if L.1 ⊆ B.1 ∧ B.1 ⊆ A.1ᶜ then h L else 0) =
                  (∑ B : Slice E b, if L.1 ⊆ B.1 ∧ B.1 ⊆ A.1ᶜ then (1 : ℝ) else 0) * h L := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
            rw [hpull, sum_indicator_slice_between hLA (by rw [L.2]; exact hℓb),
              Finset.card_compl, A.2, L.2]
          · rw [ite_eq_right (mt hdisjL.mp hLA), mul_zero]
            refine Finset.sum_eq_zero fun B _ => ?_
            rw [ite_eq_right]
            intro hLB
            exact hLA (hLB.1.trans hLB.2)
      rw [hswap, sum_disjoint_harmonic hh A, ← mul_assoc,
        choose_inv_mul_choose_sub_eq_descFactorial_div hℓb hb]
      ring

/-- Disjointness averaging identity in the non-degenerate regime `ℓ ≤ |E| - a`. -/
theorem disjoint_average_harmonicLift_of_le {ℓ a b : ℕ} {h : Slice E ℓ → ℝ}
    (hh : h ∈ johnsonHarmonic E ℓ) (A : Slice E a)
    (hb : b ≤ Fintype.card E - a) (hℓ : ℓ ≤ Fintype.card E - a) :
    (((Fintype.card E - a).choose b : ℝ)⁻¹) *
        (∑ B : Slice E b, if Disjoint A.1 B.1 then harmonicLift E ℓ b h B else 0) =
      (-1 : ℝ) ^ ℓ *
        ((b.descFactorial ℓ : ℝ) / ((Fintype.card E - a).descFactorial ℓ : ℝ)) *
        harmonicLift E ℓ a h A := by
  rw [disjoint_average_harmonicLift hh A hb,
    ite_eq_right (Nat.descFactorial_pos.mpr hℓ).ne']

end DisjointAverage

end Papers.arxiv_2606_22636

end
