module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanmin Guo and Ruihu Li, "Construction of EAQECCs with imperfect ebits", arXiv:2605.23119 (v1,
2026-05-22), https://arxiv.org/abs/2605.23119. Original paper copyright (c) 2026 Guanmin Guo and
Ruihu Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2605_23119.QuadraticCodes

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.Four

/-!
# Unified Binary Pair-Doubled Degenerate EAQECCs (`arXiv:2605.23119v1`)

Formalization of the unified binary pair-doubled degenerate EAQECC construction over `𝔽_4` for
parameters `p ≥ 1` and `t : ℕ` with `(p + 1 + t) % 2 = 1`, yielding symplectic stabilizer
subspaces `S ≤ SymplecticSpace (ZMod 2) (Fin (2 * p + t))` of parameters
`[[2p + t, 1, p + t + 1; t + 1]]_2` with radical dimension `2p - 2`.

## Main declarations

- `Papers.arxiv_2605_23119.pairDoubledIsotropic`: the isotropic `K`-subspace `S_I` of
  pair-doubled, zero-sum, zero-tail vectors on `Fin (2 * p + t)`.
- `Papers.arxiv_2605_23119.pairDoubledVec`: the distinguished vector `v₀` with pairs `(0, 1)`,
  final pair `(ω, ω ^ 2)`, and all-one tail.
- `Papers.arxiv_2605_23119.pairDoubledDual`: the `p`-dimensional dual code `D = S_I ⊔ K·v₀`.
- `Papers.arxiv_2605_23119.pairDoubledCode`: the `(p + t)`-dimensional Hermitian dual
  `D^{⊥_h}`.
- `Papers.arxiv_2605_23119.exists_pairDoubled_symplecticSubspace`: symplectic realization over
  `ZMod 2` via `phiLinearEquiv`.
-/

public section

namespace Papers.arxiv_2605_23119

/-! ### 1. Pair-Doubled Construction over `𝔽_4` -/

section PairDoubledConstruction

/-- The isotropic `K`-submodule `S_I ≤ (Fin (2 * p + t) → K)` consisting of vectors that are
pair-doubled on the first `p` pairs, have zero pair-representative sum, and vanish on the tail
of length `t`. -/
def pairDoubledIsotropic (K : Type*) [Semiring K] (p t : ℕ) :
    Submodule K (Fin (2 * p + t) → K) where
  carrier := {w |
    (∀ i : Fin p, w ⟨2 * i.1, by omega⟩ = w ⟨2 * i.1 + 1, by omega⟩) ∧
    (∑ i : Fin p, w ⟨2 * i.1, by omega⟩ = 0) ∧
    (∀ j : Fin t, w ⟨2 * p + j.1, by omega⟩ = 0)}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    refine ⟨fun i ↦ ?_, ?_, fun j ↦ ?_⟩
    · simp [hu.1 i, hv.1 i]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, hu.2.1, hv.2.1, add_zero]
    · simp [hu.2.2 j, hv.2.2 j]
  smul_mem' c {u} hu := by
    refine ⟨fun i ↦ ?_, ?_, fun j ↦ ?_⟩
    · simp [hu.1 i]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu.2.1, mul_zero]
    · simp [hu.2.2 j]

/-- Membership criterion for `pairDoubledIsotropic`. -/
@[simp]
theorem mem_pairDoubledIsotropic_iff {K : Type*} [Semiring K] {p t : ℕ}
    (w : Fin (2 * p + t) → K) :
    w ∈ pairDoubledIsotropic K p t ↔
      (∀ i : Fin p, w ⟨2 * i.1, by omega⟩ = w ⟨2 * i.1 + 1, by omega⟩) ∧
      (∑ i : Fin p, w ⟨2 * i.1, by omega⟩ = 0) ∧
      (∀ j : Fin t, w ⟨2 * p + j.1, by omega⟩ = 0) :=
  Iff.rfl

/-- Distinguished generator `v₀ : Fin (2 * p + t) → K` with `p - 1` pairs `(0, 1)`, final pair
`(ω, ω ^ 2)`, and tail `1`. -/
def pairDoubledVec {K : Type*} [Semiring K] (ω : K) (p t : ℕ)
    (k : Fin (2 * p + t)) : K :=
  if k.1 < 2 * p then
    if k.1 / 2 + 1 < p then
      if k.1 % 2 = 0 then 0 else 1
    else
      if k.1 % 2 = 0 then ω else ω ^ 2
  else
    1

/-- The `K`-linear code `D = S_I ⊔ span K {v₀}` on `Fin (2 * p + t)`. -/
def pairDoubledDual {K : Type*} [Semiring K] (ω : K) (p t : ℕ) :
    Submodule K (Fin (2 * p + t) → K) :=
  pairDoubledIsotropic K p t ⊔ Submodule.span K {pairDoubledVec ω p t}

/-- Definitional expansion of `pairDoubledDual`. -/
theorem pairDoubledDual_def {K : Type*} [Semiring K] (ω : K) (p t : ℕ) :
    pairDoubledDual ω p t =
      pairDoubledIsotropic K p t ⊔ Submodule.span K {pairDoubledVec ω p t} := by rfl

/-- The Hermitian dual code `C = D^{⊥_h}` on `Fin (2 * p + t)`. -/
noncomputable def pairDoubledCode (K : Type*) [Field K] [Finite K] [Algebra (ZMod 2) K]
    (ω : K) (p t : ℕ) : Submodule K (Fin (2 * p + t) → K) :=
  hermitianDual (ZMod 2) K (pairDoubledDual ω p t)

/-- Definitional expansion of `pairDoubledCode`. -/
theorem pairDoubledCode_def (K : Type*) [Field K] [Finite K] [Algebra (ZMod 2) K]
    (ω : K) (p t : ℕ) :
    pairDoubledCode K ω p t = hermitianDual (ZMod 2) K (pairDoubledDual ω p t) := by rfl

/-! ### 2. Private Arithmetic and Index-Splitting Helpers -/

private lemma sum_fin_pairs {M : Type*} [AddCommMonoid M] (p : ℕ) (g : Fin (2 * p) → M) :
    (∑ k : Fin (2 * p), g k) =
      ∑ i : Fin p, (g ⟨2 * i.1, by omega⟩ + g ⟨2 * i.1 + 1, by omega⟩) := by
  induction p with
  | zero => simp
  | succ p ih =>
    let g' : Fin (2 * p + 2) → M := fun k ↦ g ⟨k.1, by omega⟩
    have heq : (∑ k : Fin (2 * (p + 1)), g k) = ∑ k : Fin (2 * p + 2), g' k :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ fun k ↦ rfl
    rw [heq, Fin.sum_univ_add, Fin.sum_univ_two, ih (fun k ↦ g' (Fin.castAdd 2 k)),
      Fin.sum_univ_castSucc]
    simp [g', Fin.castAdd, Fin.castSucc, Fin.natAdd, Fin.last]

private lemma sum_fin_pairDoubled {M : Type*} [AddCommMonoid M] (p t : ℕ)
    (f : Fin (2 * p + t) → M) :
    (∑ k : Fin (2 * p + t), f k) =
      (∑ i : Fin p, (f ⟨2 * i.1, by omega⟩ + f ⟨2 * i.1 + 1, by omega⟩)) +
        ∑ j : Fin t, f ⟨2 * p + j.1, by omega⟩ := by
  rw [Fin.sum_univ_add, sum_fin_pairs]
  simp [Fin.castAdd, Fin.natAdd]

private lemma pairDoubledVec_even_lt {K : Type*} [Semiring K] {ω : K} {p t i : ℕ}
    (hi : i + 1 < p) :
    pairDoubledVec ω p t ⟨2 * i, by omega⟩ = 0 := by
  simp only [pairDoubledVec, show 2 * i < 2 * p by omega,
    show (2 * i) / 2 + 1 < p by omega, show (2 * i) % 2 = 0 by omega, ↓reduceIte]

private lemma pairDoubledVec_odd_lt {K : Type*} [Semiring K] {ω : K} {p t i : ℕ}
    (hi : i + 1 < p) :
    pairDoubledVec ω p t ⟨2 * i + 1, by omega⟩ = 1 := by
  simp only [pairDoubledVec, show 2 * i + 1 < 2 * p by omega,
    show (2 * i + 1) / 2 + 1 < p by omega, show ¬ ((2 * i + 1) % 2 = 0) by omega, ↓reduceIte]

private lemma pairDoubledVec_even_last {K : Type*} [Semiring K] {ω : K} {p t i : ℕ}
    (hi : i + 1 = p) :
    pairDoubledVec ω p t ⟨2 * i, by omega⟩ = ω := by
  simp only [pairDoubledVec, show 2 * i < 2 * p by omega,
    show ¬ ((2 * i) / 2 + 1 < p) by omega, show (2 * i) % 2 = 0 by omega, ↓reduceIte]

private lemma pairDoubledVec_odd_last {K : Type*} [Semiring K] {ω : K} {p t i : ℕ}
    (hi : i + 1 = p) :
    pairDoubledVec ω p t ⟨2 * i + 1, by omega⟩ = ω ^ 2 := by
  simp only [pairDoubledVec, show 2 * i + 1 < 2 * p by omega,
    show ¬ ((2 * i + 1) / 2 + 1 < p) by omega, show ¬ ((2 * i + 1) % 2 = 0) by omega, ↓reduceIte]

private lemma pairDoubledVec_tail {K : Type*} [Semiring K] (ω : K) (p t j : ℕ) (hj : j < t) :
    pairDoubledVec ω p t ⟨2 * p + j, by omega⟩ = 1 := by
  simp only [pairDoubledVec, show ¬ (2 * p + j < 2 * p) by omega, ↓reduceIte]

private lemma quadConj_zmodTwo_apply {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (z : K) : quadConj (ZMod 2) K z = z ^ 2 := by
  rw [quadConj_apply, Nat.card_eq_fintype_card, ZMod.card]

private lemma finrank_zmodTwo_of_natCard_eq_four {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] (hK : Nat.card K = 4) :
    Module.finrank (ZMod 2) K = 2 := by
  let _ := Fintype.ofFinite K
  have hcard : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := K), ZMod.card]
  rw [← Nat.card_eq_fintype_card, hK] at hcard
  have hpow : 2 ^ 2 = 2 ^ Module.finrank (ZMod 2) K := by omega
  exact (Nat.pow_right_injective (by omega) hpow).symm

private lemma add_omega_sq_eq_one {K : Type*} [Field K]
    (hK : Nat.card K = 4) {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    ω + ω ^ 2 = 1 := by
  have h2 : (2 : K) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hK
  linear_combination hω - h2

private lemma omega_ne_omega_sq {K : Type*} [Field K]
    (hK : Nat.card K = 4) {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    ω ≠ ω ^ 2 := by
  intro heq
  have h2 : (2 : K) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hK
  have h1 : (1 : K) = 0 := by linear_combination hω + heq - ω * h2
  exact one_ne_zero h1

private lemma nat_cast_eq_one_of_mod_two_eq_one {K : Type*} [CommRing K]
    (h2 : (2 : K) = 0) {m : ℕ} (hm : m % 2 = 1) : (m : K) = 1 := by
  have hdecomp : m = 2 * (m / 2) + 1 := by omega
  conv_lhs => rw [hdecomp]
  push_cast
  rw [h2, zero_mul, zero_add]

private lemma add_eq_zero_iff_eq_of_two_eq_zero {K : Type*} [CommRing K]
    (h2 : (2 : K) = 0) (x y : K) : x + y = 0 ↔ x = y := by
  constructor
  · intro h; linear_combination h - y * h2
  · rintro rfl; linear_combination x * h2

private lemma sum_eq_zero_or_one {K : Type*} [CommRing K] (h2 : (2 : K) = 0)
    {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i = 0 ∨ f i = 1) :
    (∑ i ∈ s, f i) = 0 ∨ (∑ i ∈ s, f i) = 1 := by
  classical
  induction s using Finset.induction with
  | empty => left; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rcases hfa with ha0 | ha1 <;> rcases ih' with hs0 | hs1
    · left; rw [ha0, hs0, add_zero]
    · right; rw [ha0, hs1, zero_add]
    · right; rw [ha1, hs0, add_zero]
    · left; rw [ha1, hs1]; linear_combination h2

private lemma hammingNorm_smul_eq {K J : Type*} [Field K] [Fintype J] [DecidableEq K]
    {c : K} (hc : c ≠ 0) (w : J → K) :
    hammingNorm (c • w) = hammingNorm w := by
  simp only [hammingNorm, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hc, false_or]

private lemma hermitianInner_add_left {K J : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    [Fintype J] (u₁ u₂ v : J → K) :
    hermitianInner (ZMod 2) K (u₁ + u₂) v =
      hermitianInner (ZMod 2) K u₁ v + hermitianInner (ZMod 2) K u₂ v := by
  simp only [hermitianInner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma hermitianInner_smul_left {K J : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    [Fintype J] (c : K) (u v : J → K) :
    hermitianInner (ZMod 2) K (c • u) v = c * hermitianInner (ZMod 2) K u v := by
  simp only [hermitianInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma hermitianInner_add_right {K J : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    [Fintype J] (u v₁ v₂ : J → K) :
    hermitianInner (ZMod 2) K u (v₁ + v₂) =
      hermitianInner (ZMod 2) K u v₁ + hermitianInner (ZMod 2) K u v₂ := by
  simp only [hermitianInner_def, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

private lemma hermitianInner_smul_right {K J : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    [Fintype J] (c : K) (u v : J → K) :
    hermitianInner (ZMod 2) K u (c • v) =
      quadConj (ZMod 2) K c * hermitianInner (ZMod 2) K u v := by
  simp only [hermitianInner_def, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma hermitianInner_conj_symm {K J : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (hdeg : Module.finrank (ZMod 2) K = 2) [Fintype J] (u v : J → K) :
    quadConj (ZMod 2) K (hermitianInner (ZMod 2) K u v) =
      hermitianInner (ZMod 2) K v u := by
  simp only [hermitianInner_def, map_sum, map_mul, quadConj_quadConj (ZMod 2) K hdeg]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma finrank_restrictScalars_zmodTwo {K V : Type*} [Field K]
    [Algebra (ZMod 2) K] [AddCommGroup V] [Module K V] [Module (ZMod 2) V]
    [IsScalarTower (ZMod 2) K V] (hdeg : Module.finrank (ZMod 2) K = 2)
    (M : Submodule K V) :
    Module.finrank (ZMod 2) (M.restrictScalars (ZMod 2)) = 2 * Module.finrank K M := by
  let e : (M.restrictScalars (ZMod 2)) ≃ₗ[ZMod 2] M :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [LinearEquiv.finrank_eq e, ← Module.finrank_mul_finrank (ZMod 2) K M, hdeg]

/-! ### 3. Orthogonality, Dimension, Radical, and Distance Theorems -/

/-- Property 1: `S_I` is Hermitian self-orthogonal (`S_I ≤ S_I^{⊥_h}`) over `𝔽_4`. -/
theorem pairDoubledIsotropic_le_hermitianDual {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] (hK : Nat.card K = 4) (p t : ℕ) :
    pairDoubledIsotropic K p t ≤ hermitianDual (ZMod 2) K (pairDoubledIsotropic K p t) := by
  intro v hv
  rw [mem_hermitianDual_iff]
  intro u hu
  have h2 : (2 : K) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hK
  rw [hermitianInner_def, sum_fin_pairDoubled]
  have hpairs : ∑ i : Fin p,
      (u ⟨2 * i.1, by omega⟩ * quadConj (ZMod 2) K (v ⟨2 * i.1, by omega⟩) +
       u ⟨2 * i.1 + 1, by omega⟩ * quadConj (ZMod 2) K (v ⟨2 * i.1 + 1, by omega⟩)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hu.1 i, hv.1 i]
    linear_combination (u ⟨2 * i.1 + 1, by omega⟩ *
      quadConj (ZMod 2) K (v ⟨2 * i.1 + 1, by omega⟩)) * h2
  have htail : ∑ j : Fin t,
      u ⟨2 * p + j.1, by omega⟩ * quadConj (ZMod 2) K (v ⟨2 * p + j.1, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hu.2.2 j, zero_mul]
  rw [hpairs, htail, add_zero]

/-- Property 2: `Module.finrank K S_I = p - 1` whenever `1 ≤ p`. -/
theorem finrank_pairDoubledIsotropic {K : Type*} [Field K] (p t : ℕ) (hp : 1 ≤ p) :
    Module.finrank K (pairDoubledIsotropic K p t) = p - 1 := by
  let sumMap : (Fin p → K) →ₗ[K] K :=
    { toFun := fun a ↦ ∑ i : Fin p, a i
      map_add' := fun a b ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by simp [Finset.mul_sum] }
  let e : pairDoubledIsotropic K p t ≃ₗ[K] LinearMap.ker sumMap :=
    { toFun := fun w ↦ ⟨fun i ↦ w.1 ⟨2 * i.1, by omega⟩, w.2.2.1⟩
      invFun := fun a ↦ ⟨fun k ↦ if hk : k.1 < 2 * p then a.1 ⟨k.1 / 2, by omega⟩ else 0,
        ⟨fun i ↦ by
          dsimp only
          split_ifs with h1 h2
          · exact congrArg a.1 (Fin.ext (by dsimp; omega))
          · omega
          · omega
          · rfl,
         by
          have hsum : (∑ i : Fin p,
              if hk : 2 * i.1 < 2 * p then a.1 ⟨(2 * i.1) / 2, by omega⟩ else 0) =
              ∑ i : Fin p, a.1 i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs with h1
            · exact congrArg a.1 (Fin.ext (by dsimp; omega))
            · omega
          simpa [sumMap] using hsum.trans a.2,
         fun j ↦ by
          dsimp only
          split_ifs with h1
          · omega
          · rfl⟩⟩
      left_inv := fun w ↦ by
        ext k
        dsimp only
        split_ifs with hk
        · by_cases hev : k.1 % 2 = 0
          · exact congrArg w.1 (Fin.ext (by dsimp; omega))
          · rw [w.2.1 ⟨k.1 / 2, by omega⟩]
            exact congrArg w.1 (Fin.ext (by dsimp; omega))
        · have htail := w.2.2.2 ⟨k.1 - 2 * p, by omega⟩
          have hk_eq : (⟨2 * p + (k.1 - 2 * p), by omega⟩ : Fin (2 * p + t)) = k :=
            Fin.ext (by dsimp; omega)
          rw [hk_eq] at htail
          exact htail.symm
      right_inv := fun a ↦ by
        ext i
        dsimp only
        split_ifs with h1
        · exact congrArg a.1 (Fin.ext (by dsimp; omega))
        · omega
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective sumMap := fun c ↦ by
    refine ⟨Pi.single ⟨0, hp⟩ c, ?_⟩
    simp [sumMap]
  have hrange : Module.finrank K (LinearMap.range sumMap) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hker := sumMap.finrank_range_add_finrank_ker
  rw [hrange, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hker
  rw [LinearEquiv.finrank_eq e]
  omega

/-- Property 3: `v₀ ∈ S_I^{⊥_h}`. -/
theorem pairDoubledVec_mem_hermitianDual_pairDoubledIsotropic {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] (hK : Nat.card K = 4) {ω : K} (hω : ω ^ 2 + ω + 1 = 0)
    (p t : ℕ) :
    pairDoubledVec ω p t ∈ hermitianDual (ZMod 2) K (pairDoubledIsotropic K p t) := by
  rw [mem_hermitianDual_iff]
  intro u hu
  have hω1 : ω + ω ^ 2 = 1 := add_omega_sq_eq_one hK hω
  rw [hermitianInner_def, sum_fin_pairDoubled]
  have hpairs : ∑ i : Fin p,
      (u ⟨2 * i.1, by omega⟩ * quadConj (ZMod 2) K (pairDoubledVec ω p t ⟨2 * i.1, by omega⟩) +
       u ⟨2 * i.1 + 1, by omega⟩ *
         quadConj (ZMod 2) K (pairDoubledVec ω p t ⟨2 * i.1 + 1, by omega⟩)) =
      ∑ i : Fin p, u ⟨2 * i.1, by omega⟩ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hu.1 i]
    by_cases hi : i.1 + 1 < p
    · rw [pairDoubledVec_even_lt hi, pairDoubledVec_odd_lt hi, map_zero, map_one,
        mul_zero, mul_one, zero_add]
    · have hi_eq : i.1 + 1 = p := by omega
      rw [pairDoubledVec_even_last hi_eq, pairDoubledVec_odd_last hi_eq,
        ← mul_add, ← map_add, hω1, map_one, mul_one]
  have htail : ∑ j : Fin t,
      u ⟨2 * p + j.1, by omega⟩ *
        quadConj (ZMod 2) K (pairDoubledVec ω p t ⟨2 * p + j.1, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hu.2.2 j, zero_mul]
  rw [hpairs, htail, hu.2.1, add_zero]

/-- Property 4a: `(v₀, v₀)_h = 1` whenever `1 ≤ p` and `(p + 1 + t) % 2 = 1`. -/
theorem hermitianInner_pairDoubledVec_self {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] (hK : Nat.card K = 4) {ω : K} (hω : ω ^ 2 + ω + 1 = 0)
    (p t : ℕ) (hp : 1 ≤ p) (hodd : (p + 1 + t) % 2 = 1) :
    hermitianInner (ZMod 2) K (pairDoubledVec ω p t) (pairDoubledVec ω p t) = 1 := by
  have h2 : (2 : K) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hK
  have hω3 : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [hermitianInner_def, sum_fin_pairDoubled, Fin.sum_univ_castSucc]
  have hlt : ∑ i : Fin p',
      (pairDoubledVec ω (p' + 1) t ⟨2 * i.1, by omega⟩ *
         quadConj (ZMod 2) K (pairDoubledVec ω (p' + 1) t ⟨2 * i.1, by omega⟩) +
       pairDoubledVec ω (p' + 1) t ⟨2 * i.1 + 1, by omega⟩ *
         quadConj (ZMod 2) K (pairDoubledVec ω (p' + 1) t ⟨2 * i.1 + 1, by omega⟩)) =
      (p' : K) := by
    have hconst : ∀ i : Fin p',
        pairDoubledVec ω (p' + 1) t ⟨2 * i.1, by omega⟩ *
          quadConj (ZMod 2) K (pairDoubledVec ω (p' + 1) t ⟨2 * i.1, by omega⟩) +
        pairDoubledVec ω (p' + 1) t ⟨2 * i.1 + 1, by omega⟩ *
          quadConj (ZMod 2) K (pairDoubledVec ω (p' + 1) t ⟨2 * i.1 + 1, by omega⟩) =
        1 := fun i ↦ by
      have hi : i.1 + 1 < p' + 1 := Nat.succ_lt_succ i.2
      rw [pairDoubledVec_even_lt hi, pairDoubledVec_odd_lt hi, map_zero, map_one,
        zero_mul, mul_one, zero_add]
    rw [Finset.sum_congr rfl fun i _ ↦ hconst i]
    simp
  have hlast :
      pairDoubledVec ω (p' + 1) t ⟨2 * (Fin.last p').1, by omega⟩ *
        quadConj (ZMod 2) K (pairDoubledVec ω (p' + 1) t ⟨2 * (Fin.last p').1, by omega⟩) +
      pairDoubledVec ω (p' + 1) t ⟨2 * (Fin.last p').1 + 1, by omega⟩ *
        quadConj (ZMod 2) K (pairDoubledVec ω (p' + 1) t ⟨2 * (Fin.last p').1 + 1, by omega⟩) =
      0 := by
    have hi_eq : (Fin.last p').1 + 1 = p' + 1 := rfl
    rw [pairDoubledVec_even_last hi_eq, pairDoubledVec_odd_last hi_eq,
      quadConj_zmodTwo_apply, quadConj_zmodTwo_apply]
    have hcalc : ω * ω ^ 2 + ω ^ 2 * (ω ^ 2) ^ 2 = 2 * ω ^ 3 := by
      linear_combination ω ^ 3 * hω3
    rw [hcalc, h2, zero_mul]
  have htail : ∑ j : Fin t,
      pairDoubledVec ω (p' + 1) t ⟨2 * (p' + 1) + j.1, by omega⟩ *
        quadConj (ZMod 2) K (pairDoubledVec ω (p' + 1) t ⟨2 * (p' + 1) + j.1, by omega⟩) =
      (t : K) := by
    have hconst : ∀ j : Fin t,
        pairDoubledVec ω (p' + 1) t ⟨2 * (p' + 1) + j.1, by omega⟩ *
          quadConj (ZMod 2) K (pairDoubledVec ω (p' + 1) t ⟨2 * (p' + 1) + j.1, by omega⟩) =
        1 := fun j ↦ by
      rw [pairDoubledVec_tail ω (p' + 1) t j.1 j.2, map_one, mul_one]
    rw [Finset.sum_congr rfl fun j _ ↦ hconst j]
    simp
  change (∑ i : Fin p',
      (pairDoubledVec ω (p' + 1) t ⟨2 * i.1, by omega⟩ *
         quadConj (ZMod 2) K (pairDoubledVec ω (p' + 1) t ⟨2 * i.1, by omega⟩) +
       pairDoubledVec ω (p' + 1) t ⟨2 * i.1 + 1, by omega⟩ *
         quadConj (ZMod 2) K (pairDoubledVec ω (p' + 1) t ⟨2 * i.1 + 1, by omega⟩))) + _ + _ = 1
  rw [hlt, hlast, htail, add_zero, ← Nat.cast_add]
  exact nat_cast_eq_one_of_mod_two_eq_one h2 (by omega)

/-- Property 4b: `v₀ ∉ S_I`. -/
theorem pairDoubledVec_notMem_pairDoubledIsotropic {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] (hK : Nat.card K = 4) {ω : K} (hω : ω ^ 2 + ω + 1 = 0)
    (p t : ℕ) (hp : 1 ≤ p) (hodd : (p + 1 + t) % 2 = 1) :
    pairDoubledVec ω p t ∉ pairDoubledIsotropic K p t := by
  intro hv
  have h0 := (mem_hermitianDual_iff (ZMod 2) K (pairDoubledIsotropic K p t)
    (pairDoubledVec ω p t)).mp
    (pairDoubledVec_mem_hermitianDual_pairDoubledIsotropic hK hω p t)
    (pairDoubledVec ω p t) hv
  rw [hermitianInner_pairDoubledVec_self hK hω p t hp hodd] at h0
  exact one_ne_zero h0

/-- Property 4c: `Module.finrank K D = p`. -/
theorem finrank_pairDoubledDual {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (hK : Nat.card K = 4) {ω : K} (hω : ω ^ 2 + ω + 1 = 0)
    (p t : ℕ) (hp : 1 ≤ p) (hodd : (p + 1 + t) % 2 = 1) :
    Module.finrank K (pairDoubledDual ω p t) = p := by
  have hv_not := pairDoubledVec_notMem_pairDoubledIsotropic hK hω p t hp hodd
  have hv_ne : pairDoubledVec ω p t ≠ 0 := fun h0 ↦
    hv_not (h0 ▸ (pairDoubledIsotropic K p t).zero_mem)
  have hdisj : Disjoint (pairDoubledIsotropic K p t)
      (Submodule.span K {pairDoubledVec ω p t}) := by
    rw [Submodule.disjoint_def]
    intro x hxS hxV
    rw [Submodule.mem_span_singleton] at hxV
    obtain ⟨c, rfl⟩ := hxV
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have hmem : pairDoubledVec ω p t ∈ pairDoubledIsotropic K p t := by
        simpa [hc] using (pairDoubledIsotropic K p t).smul_mem c⁻¹ hxS
      exact hv_not hmem
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (pairDoubledIsotropic K p t) (Submodule.span K {pairDoubledVec ω p t})
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_pairDoubledIsotropic p t hp,
    finrank_span_singleton hv_ne] at hsum
  rw [pairDoubledDual_def, hsum]
  omega

/-- Property 4d: `hermitianRadical (ZMod 2) K D = S_I`. -/
theorem hermitianRadical_pairDoubledDual {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (hK : Nat.card K = 4) {ω : K} (hω : ω ^ 2 + ω + 1 = 0)
    (p t : ℕ) (hp : 1 ≤ p) (hodd : (p + 1 + t) % 2 = 1) :
    hermitianRadical (ZMod 2) K (pairDoubledDual ω p t) = pairDoubledIsotropic K p t := by
  have hdeg := finrank_zmodTwo_of_natCard_eq_four hK
  apply le_antisymm
  · intro w hw
    rw [mem_hermitianRadical_iff, pairDoubledDual_def, Submodule.mem_sup] at hw
    rcases hw with ⟨⟨s, hs, v, hv, rfl⟩, hdual⟩
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    have hv0_mem : pairDoubledVec ω p t ∈ pairDoubledDual ω p t :=
      Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    have hinner := (mem_hermitianDual_iff (ZMod 2) K (pairDoubledDual ω p t) _).mp
      hdual (pairDoubledVec ω p t) hv0_mem
    rw [hermitianInner_add_right, hermitianInner_smul_right,
      hermitianInner_pairDoubledVec_self hK hω p t hp hodd, mul_one] at hinner
    have hs_dual := pairDoubledVec_mem_hermitianDual_pairDoubledIsotropic hK hω p t
    have hsv0 : hermitianInner (ZMod 2) K (pairDoubledVec ω p t) s = 0 := by
      have h1 : hermitianInner (ZMod 2) K s (pairDoubledVec ω p t) = 0 :=
        (mem_hermitianDual_iff (ZMod 2) K (pairDoubledIsotropic K p t) _).mp hs_dual s hs
      rw [← hermitianInner_conj_symm hdeg, h1, map_zero]
    rw [hsv0, zero_add, map_eq_zero_iff (quadConj (ZMod 2) K) (quadConj (ZMod 2) K).injective]
      at hinner
    subst hinner
    simpa using hs
  · rw [hermitianRadical_def]
    refine le_inf (pairDoubledDual_def ω p t ▸ le_sup_left) ?_
    intro u hu
    rw [mem_hermitianDual_iff]
    intro w hw
    rw [pairDoubledDual_def, Submodule.mem_sup] at hw
    obtain ⟨s, hs, v, hv, rfl⟩ := hw
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    have h1 : hermitianInner (ZMod 2) K s u = 0 :=
      (mem_hermitianDual_iff (ZMod 2) K (pairDoubledIsotropic K p t) u).mp
        (pairDoubledIsotropic_le_hermitianDual hK p t hu) s hs
    have h2 : hermitianInner (ZMod 2) K (pairDoubledVec ω p t) u = 0 := by
      have h2' := (mem_hermitianDual_iff (ZMod 2) K (pairDoubledIsotropic K p t) _).mp
        (pairDoubledVec_mem_hermitianDual_pairDoubledIsotropic hK hω p t) u hu
      rw [← hermitianInner_conj_symm hdeg, h2', map_zero]
    rw [hermitianInner_add_left, hermitianInner_smul_left, h1, h2, mul_zero, add_zero]

/-- Property 5: every `w ∈ D \ S_I` has Hamming weight at least `p + t + 1`. -/
theorem le_hammingNorm_of_mem_pairDoubledDual {K : Type*} [Field K] [DecidableEq K]
    (hK : Nat.card K = 4) {ω : K} (hω : ω ^ 2 + ω + 1 = 0)
    {p t : ℕ} (hp : 1 ≤ p) {w : Fin (2 * p + t) → K}
    (hw : w ∈ pairDoubledDual ω p t) (hw_not : w ∉ pairDoubledIsotropic K p t) :
    p + t + 1 ≤ hammingNorm w := by
  rw [pairDoubledDual_def, Submodule.mem_sup] at hw
  obtain ⟨s, hs, v, hv, rfl⟩ := hw
  rw [Submodule.mem_span_singleton] at hv
  obtain ⟨c, rfl⟩ := hv
  have hc : c ≠ 0 := by
    rintro rfl
    apply hw_not
    simpa using hs
  let s' : Fin (2 * p + t) → K := c⁻¹ • s
  have hs' : s' ∈ pairDoubledIsotropic K p t := (pairDoubledIsotropic K p t).smul_mem c⁻¹ hs
  let w' : Fin (2 * p + t) → K := s' + pairDoubledVec ω p t
  have hw'_eq : c⁻¹ • (s + c • pairDoubledVec ω p t) = w' := by
    ext k
    simp only [w', s', Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [← hammingNorm_smul_eq (inv_ne_zero hc), hw'_eq]
  have h2 : (2 : K) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hK
  have hω_ne : ω ≠ 0 ∧ ω ≠ 1 :=
    (TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hK).mp hω
  have hω2_ne : ω ^ 2 ≠ 0 ∧ ω ^ 2 ≠ 1 :=
    (TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hK).mp
      (TauCeti.sq_sq_add_sq_add_one_eq_zero hω)
  have hω_neq : ω ≠ ω ^ 2 := omega_ne_omega_sq hK hω
  let pairWt (i : Fin p) : ℕ :=
    (if w' ⟨2 * i.1, by omega⟩ ≠ 0 then 1 else 0) +
      (if w' ⟨2 * i.1 + 1, by omega⟩ ≠ 0 then 1 else 0)
  have hnorm_split : hammingNorm w' =
      (∑ i : Fin p, pairWt i) +
        ∑ j : Fin t, (if w' ⟨2 * p + j.1, by omega⟩ ≠ 0 then 1 else 0) := by
    rw [hammingNorm, Finset.card_filter, sum_fin_pairDoubled]
  have htail : ∑ j : Fin t, (if w' ⟨2 * p + j.1, by omega⟩ ≠ 0 then 1 else 0) = t := by
    have h1 : ∀ j : Fin t, w' ⟨2 * p + j.1, by omega⟩ ≠ 0 := fun j ↦ by
      simp [w', hs'.2.2 j, pairDoubledVec_tail ω p t j.1 j.2]
    simp [h1]
  have hpair_ge1 : ∀ i : Fin p, 1 ≤ pairWt i := fun i ↦ by
    dsimp [pairWt]
    by_cases hi : i.1 + 1 < p
    · have ha0 : w' ⟨2 * i.1, by omega⟩ = s' ⟨2 * i.1, by omega⟩ := by
        simp [w', pairDoubledVec_even_lt hi]
      have ha1 : w' ⟨2 * i.1 + 1, by omega⟩ = s' ⟨2 * i.1, by omega⟩ + 1 := by
        simp [w', hs'.1 i, pairDoubledVec_odd_lt hi]
      by_cases hz : s' ⟨2 * i.1, by omega⟩ = 0
      · have hne1 : s' ⟨2 * i.1, by omega⟩ + 1 ≠ 0 := by rw [hz, zero_add]; exact one_ne_zero
        simp [ha0, ha1, hne1]
      · simp [ha0, hz]
    · have hi_eq : i.1 + 1 = p := by omega
      have ha0 : w' ⟨2 * i.1, by omega⟩ = s' ⟨2 * i.1, by omega⟩ + ω := by
        simp [w', pairDoubledVec_even_last hi_eq]
      have ha1 : w' ⟨2 * i.1 + 1, by omega⟩ = s' ⟨2 * i.1, by omega⟩ + ω ^ 2 := by
        simp [w', hs'.1 i, pairDoubledVec_odd_last hi_eq]
      by_cases hz : s' ⟨2 * i.1, by omega⟩ + ω = 0
      · have hne : s' ⟨2 * i.1, by omega⟩ + ω ^ 2 ≠ 0 := by
          intro hz2
          have hs_eq1 : s' ⟨2 * i.1, by omega⟩ = ω :=
            (add_eq_zero_iff_eq_of_two_eq_zero h2 _ _).mp hz
          have hs_eq2 : s' ⟨2 * i.1, by omega⟩ = ω ^ 2 :=
            (add_eq_zero_iff_eq_of_two_eq_zero h2 _ _).mp hz2
          exact hω_neq (hs_eq1.symm.trans hs_eq2)
        simp [ha0, ha1, hz, hne]
      · simp [ha0, hz]
  have hex2 : ∃ i₀ : Fin p, 2 ≤ pairWt i₀ := by
    by_contra! hlt
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    have h01 : ∀ i : Fin p',
        s' ⟨2 * i.1, by omega⟩ = 0 ∨ s' ⟨2 * i.1, by omega⟩ = 1 := fun i ↦ by
      have hi : i.1 + 1 < p' + 1 := Nat.succ_lt_succ i.2
      have hwt := hlt i.castSucc
      dsimp [pairWt] at hwt
      have ha0 : w' ⟨2 * i.1, by omega⟩ = s' ⟨2 * i.1, by omega⟩ := by
        change s' ⟨2 * i.1, by omega⟩ + pairDoubledVec ω (p' + 1) t ⟨2 * i.1, by omega⟩ = _
        rw [pairDoubledVec_even_lt hi, add_zero]
      have ha1 : w' ⟨2 * i.1 + 1, by omega⟩ = s' ⟨2 * i.1, by omega⟩ + 1 := by
        have hsi := hs'.1 i.castSucc
        simp only [Fin.val_castSucc] at hsi
        change s' ⟨2 * i.1 + 1, by omega⟩ + pairDoubledVec ω (p' + 1) t ⟨2 * i.1 + 1, by omega⟩ = _
        rw [pairDoubledVec_odd_lt hi, hsi]
      simp only [ha0, ha1] at hwt
      by_cases hz : s' ⟨2 * i.1, by omega⟩ = 0
      · exact Or.inl hz
      · right
        by_contra hne1
        have hnz1 : s' ⟨2 * i.1, by omega⟩ + 1 ≠ 0 :=
          mt (add_eq_zero_iff_eq_of_two_eq_zero h2 _ _).mp hne1
        simp [hz, hnz1] at hwt
    have hsum01 := sum_eq_zero_or_one h2 Finset.univ
      (fun i : Fin p' ↦ s' ⟨2 * i.1, by omega⟩) (fun i _ ↦ h01 i)
    have hsum_eq : (∑ i : Fin p', s' ⟨2 * i.1, by omega⟩) +
        s' ⟨2 * p', by omega⟩ = 0 := by
      have htot := hs'.2.1
      rw [Fin.sum_univ_castSucc] at htot
      exact htot
    have hlast_eq : s' ⟨2 * p', by omega⟩ = ∑ i : Fin p', s' ⟨2 * i.1, by omega⟩ :=
      ((add_eq_zero_iff_eq_of_two_eq_zero h2 _ _).mp hsum_eq).symm
    have hlast01 : s' ⟨2 * p', by omega⟩ = 0 ∨ s' ⟨2 * p', by omega⟩ = 1 := by
      rw [hlast_eq]; exact hsum01
    have hwt_last := hlt (Fin.last p')
    dsimp [pairWt] at hwt_last
    have hi_eq : p' + 1 = p' + 1 := rfl
    have ha0 : w' ⟨2 * p', by omega⟩ = s' ⟨2 * p', by omega⟩ + ω := by
      change s' ⟨2 * p', by omega⟩ + pairDoubledVec ω (p' + 1) t ⟨2 * p', by omega⟩ = _
      rw [pairDoubledVec_even_last hi_eq]
    have ha1 : w' ⟨2 * p' + 1, by omega⟩ = s' ⟨2 * p', by omega⟩ + ω ^ 2 := by
      have hsi := hs'.1 (Fin.last p')
      simp only [Fin.val_last] at hsi
      change s' ⟨2 * p' + 1, by omega⟩ + pairDoubledVec ω (p' + 1) t ⟨2 * p' + 1, by omega⟩ = _
      rw [pairDoubledVec_odd_last hi_eq, hsi]
    simp only [ha0, ha1] at hwt_last
    have hlast_ω : s' ⟨2 * p', by omega⟩ = ω ∨ s' ⟨2 * p', by omega⟩ = ω ^ 2 := by
      by_cases h1 : s' ⟨2 * p', by omega⟩ + ω = 0
      · exact Or.inl ((add_eq_zero_iff_eq_of_two_eq_zero h2 _ _).mp h1)
      · right
        by_contra h2_ne
        have h2nz : s' ⟨2 * p', by omega⟩ + ω ^ 2 ≠ 0 :=
          mt (add_eq_zero_iff_eq_of_two_eq_zero h2 _ _).mp h2_ne
        simp [h1, h2nz] at hwt_last
    rcases hlast01 with h0 | h1 <;> rcases hlast_ω with hω_eq | hω2_eq
    · exact hω_ne.1 (hω_eq.symm.trans h0)
    · exact hω2_ne.1 (hω2_eq.symm.trans h0)
    · exact hω_ne.2 (hω_eq.symm.trans h1)
    · exact hω2_ne.2 (hω2_eq.symm.trans h1)
  obtain ⟨i₀, hi₀⟩ := hex2
  have hsum_ge : p + 1 ≤ ∑ i : Fin p, pairWt i := by
    rw [← Finset.add_sum_erase Finset.univ pairWt (Finset.mem_univ i₀)]
    have hrest : p - 1 ≤ ∑ i ∈ Finset.univ.erase i₀, pairWt i := by
      calc
        p - 1 = (Finset.univ.erase i₀ : Finset (Fin p)).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
        _ = ∑ _ ∈ Finset.univ.erase i₀, 1 := by simp
        _ ≤ ∑ i ∈ Finset.univ.erase i₀, pairWt i :=
          Finset.sum_le_sum fun i _ ↦ hpair_ge1 i
    omega
  rw [hnorm_split, htail]
  omega

/-- Property 6: `hammingNorm v₀ = p + t + 1`. -/
theorem hammingNorm_pairDoubledVec {K : Type*} [Field K] [DecidableEq K]
    (hK : Nat.card K = 4) {ω : K} (hω : ω ^ 2 + ω + 1 = 0)
    (p t : ℕ) (hp : 1 ≤ p) :
    hammingNorm (pairDoubledVec ω p t) = p + t + 1 := by
  have hω_ne : ω ≠ 0 ∧ ω ≠ 1 :=
    (TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hK).mp hω
  have hω2_ne : ω ^ 2 ≠ 0 ∧ ω ^ 2 ≠ 1 :=
    (TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hK).mp
      (TauCeti.sq_sq_add_sq_add_one_eq_zero hω)
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [hammingNorm, Finset.card_filter, sum_fin_pairDoubled, Fin.sum_univ_castSucc]
  have hlt : ∑ i : Fin p',
      ((if pairDoubledVec ω (p' + 1) t ⟨2 * i.1, by omega⟩ ≠ 0 then 1 else 0) +
       (if pairDoubledVec ω (p' + 1) t ⟨2 * i.1 + 1, by omega⟩ ≠ 0 then 1 else 0)) =
      p' := by
    have hconst : ∀ i : Fin p',
        (if pairDoubledVec ω (p' + 1) t ⟨2 * i.1, by omega⟩ ≠ 0 then 1 else 0) +
        (if pairDoubledVec ω (p' + 1) t ⟨2 * i.1 + 1, by omega⟩ ≠ 0 then 1 else 0) =
        1 := fun i ↦ by
      have hi : i.1 + 1 < p' + 1 := Nat.succ_lt_succ i.2
      rw [pairDoubledVec_even_lt hi, pairDoubledVec_odd_lt hi]
      simp
    rw [Finset.sum_congr rfl fun i _ ↦ hconst i]
    simp
  have hlast :
      (if pairDoubledVec ω (p' + 1) t ⟨2 * (Fin.last p').1, by omega⟩ ≠ 0 then 1 else 0) +
      (if pairDoubledVec ω (p' + 1) t ⟨2 * (Fin.last p').1 + 1, by omega⟩ ≠ 0 then 1 else 0) =
      2 := by
    have hi_eq : (Fin.last p').1 + 1 = p' + 1 := rfl
    rw [pairDoubledVec_even_last hi_eq, pairDoubledVec_odd_last hi_eq]
    simp [hω_ne.1, hω2_ne.1]
  have htail : ∑ j : Fin t,
      (if pairDoubledVec ω (p' + 1) t ⟨2 * (p' + 1) + j.1, by omega⟩ ≠ 0 then 1 else 0) = t := by
    have hconst : ∀ j : Fin t,
        (if pairDoubledVec ω (p' + 1) t ⟨2 * (p' + 1) + j.1, by omega⟩ ≠ 0 then 1 else 0) =
        1 := fun j ↦ by
      rw [pairDoubledVec_tail ω (p' + 1) t j.1 j.2]
      simp
    rw [Finset.sum_congr rfl fun j _ ↦ hconst j]
    simp
  change (∑ i : Fin p',
      ((if pairDoubledVec ω (p' + 1) t ⟨2 * i.1, by omega⟩ ≠ 0 then 1 else 0) +
       (if pairDoubledVec ω (p' + 1) t ⟨2 * i.1 + 1, by omega⟩ ≠ 0 then 1 else 0))) + _ + _ = _
  rw [hlt, hlast, htail]
  omega

/-- Dimension of the Hermitian dual code `C = D^{⊥_h}`: `Module.finrank K C = p + t`. -/
theorem finrank_pairDoubledCode {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (hK : Nat.card K = 4) {ω : K} (hω : ω ^ 2 + ω + 1 = 0)
    (p t : ℕ) (hp : 1 ≤ p) (hodd : (p + 1 + t) % 2 = 1) :
    Module.finrank K (pairDoubledCode K ω p t) = p + t := by
  have hsum := RingEquiv.finrank_add_finrank_galoisDual (quadConj (ZMod 2) K).toRingEquiv
    (pairDoubledDual ω p t)
  have hD := finrank_pairDoubledDual hK hω p t hp hodd
  rw [Fintype.card_fin] at hsum
  rw [pairDoubledCode_def, hermitianDual_def]
  omega

end PairDoubledConstruction

/-! ### 4. Symplectic Realization Over `ZMod 2` -/

section SymplecticRealization

/-- **Unified binary pair-doubled degenerate EAQECC**: for all `p ≥ 1` and `t : ℕ` with
`(p + 1 + t) % 2 = 1`, there exists a `(ZMod 2)`-linear subspace
`S ≤ SymplecticSpace (ZMod 2) (Fin (2 * p + t))` with radical dimension `2 * p - 2`,
dimension `(2 * p - 2) + 2 * (t + 1)`, and entanglement-assisted minimum distance
`p + t + 1`. -/
theorem exists_pairDoubled_symplecticSubspace (p t : ℕ) (hp : 1 ≤ p)
    (hodd : (p + 1 + t) % 2 = 1) :
    ∃ S : Submodule (ZMod 2) (SymplecticSpace (ZMod 2) (Fin (2 * p + t))),
      Module.finrank (ZMod 2) (symplecticRadical S) = 2 * p - 2 ∧
      Module.finrank (ZMod 2) S = (2 * p - 2) + 2 * (t + 1) ∧
      (∀ w ∈ symplecticDual S, w ∉ symplecticRadical S → p + t + 1 ≤ symplecticWeight w) ∧
      ∃ w₀ ∈ symplecticDual S, w₀ ∉ symplecticRadical S ∧ symplecticWeight w₀ = p + t + 1 := by
  classical
  let K := GaloisField 2 2
  have hK : Nat.card K = 4 := by
    rw [GaloisField.card 2 2 (by omega)]
    norm_num
  have hdeg : Module.finrank (ZMod 2) K = 2 := GaloisField.finrank 2 (by omega)
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hK
  have h2 : (2 : K) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hK
  have hω3 : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have hβ : ω ^ 2 - (quadConj (ZMod 2) K ω) ^ 2 ≠ 0 := by
    rw [quadConj_zmodTwo_apply]
    have hcalc : ω ^ 2 - (ω ^ 2) ^ 2 = 1 := by
      linear_combination hω - h2 - ω * hω3 - ω * h2
    rw [hcalc]
    exact one_ne_zero
  let e := phiLinearEquiv (ZMod 2) K hdeg hβ (Fin (2 * p + t))
  let D : Submodule K (Fin (2 * p + t) → K) := pairDoubledDual ω p t
  let C : Submodule K (Fin (2 * p + t) → K) := pairDoubledCode K ω p t
  let S : Submodule (ZMod 2) (SymplecticSpace (ZMod 2) (Fin (2 * p + t))) :=
    (C.restrictScalars (ZMod 2)).comap e.toLinearMap
  have hS_map : S.map e.toLinearMap = C.restrictScalars (ZMod 2) :=
    Submodule.map_comap_eq_of_surjective e.surjective _
  have hdual_map : (symplecticDual S).map e.toLinearMap = D.restrictScalars (ZMod 2) := by
    rw [map_symplecticDual_phiLinearEquiv (ZMod 2) K hdeg hβ S, hS_map,
      ← hermitianDual_eq_additiveAltDual (ZMod 2) K hβ C]
    dsimp only [C]
    rw [pairDoubledCode_def, hermitianDual_def, hermitianDual_def,
      RingEquiv.galoisDual_galoisDual (quadConj (ZMod 2) K).toRingEquiv
        (quadConj_quadConj (ZMod 2) K hdeg) D]
  have hrad_map : (symplecticRadical S).map e.toLinearMap =
      (pairDoubledIsotropic K p t).restrictScalars (ZMod 2) := by
    rw [symplecticRadical_def, Submodule.map_inf _ e.injective, hS_map, hdual_map]
    have hrad_eq : C.restrictScalars (ZMod 2) ⊓ D.restrictScalars (ZMod 2) =
        (pairDoubledIsotropic K p t).restrictScalars (ZMod 2) := by
      ext x
      simp only [Submodule.mem_inf, Submodule.restrictScalars_mem]
      have hr := hermitianRadical_pairDoubledDual hK hω p t hp hodd
      rw [hermitianRadical_def] at hr
      change x ∈ C ∧ x ∈ D ↔ x ∈ pairDoubledIsotropic K p t
      rw [← hr, Submodule.mem_inf, and_comm]
      rfl
    exact hrad_eq
  have hfin_rad : Module.finrank (ZMod 2) (symplecticRadical S) = 2 * p - 2 := by
    rw [← LinearEquiv.finrank_map_eq e (symplecticRadical S)]
    change Module.finrank (ZMod 2) ((symplecticRadical S).map e.toLinearMap) = 2 * p - 2
    rw [hrad_map, finrank_restrictScalars_zmodTwo hdeg, finrank_pairDoubledIsotropic p t hp]
    omega
  have hfin_C : Module.finrank K C = p + t := finrank_pairDoubledCode hK hω p t hp hodd
  have hfin_S : Module.finrank (ZMod 2) S = (2 * p - 2) + 2 * (t + 1) := by
    rw [← LinearEquiv.finrank_map_eq e S]
    change Module.finrank (ZMod 2) (S.map e.toLinearMap) = (2 * p - 2) + 2 * (t + 1)
    rw [hS_map, finrank_restrictScalars_zmodTwo hdeg, hfin_C]
    omega
  have hdist : ∀ w ∈ symplecticDual S, w ∉ symplecticRadical S →
      p + t + 1 ≤ symplecticWeight w := by
    intro w hw hnot
    have hew_D : e w ∈ D := by
      have hm : e w ∈ (symplecticDual S).map e.toLinearMap := Submodule.mem_map_of_mem hw
      rwa [hdual_map, Submodule.restrictScalars_mem] at hm
    have hew_not : e w ∉ pairDoubledIsotropic K p t := by
      intro hmem
      have hm : e w ∈ (symplecticRadical S).map e.toLinearMap := by
        rwa [hrad_map, Submodule.restrictScalars_mem]
      obtain ⟨w', hw', hww'⟩ := Submodule.mem_map.mp hm
      exact hnot (e.injective hww' ▸ hw')
    rw [← hammingNorm_phiMap (ZMod 2) K hdeg hβ w, ← phiLinearEquiv_apply (ZMod 2) K hdeg hβ]
    exact le_hammingNorm_of_mem_pairDoubledDual hK hω hp hew_D hew_not
  let w₀ := e.symm (pairDoubledVec ω p t)
  have hw₀_dual : w₀ ∈ symplecticDual S := by
    have hm : e w₀ ∈ (symplecticDual S).map e.toLinearMap := by
      rw [hdual_map, Submodule.restrictScalars_mem, LinearEquiv.apply_symm_apply]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    obtain ⟨w', hw', hww'⟩ := Submodule.mem_map.mp hm
    exact e.injective hww' ▸ hw'
  have hw₀_not : w₀ ∉ symplecticRadical S := by
    intro hmem
    have hm : e w₀ ∈ (symplecticRadical S).map e.toLinearMap := Submodule.mem_map_of_mem hmem
    rw [hrad_map, Submodule.restrictScalars_mem, LinearEquiv.apply_symm_apply] at hm
    exact pairDoubledVec_notMem_pairDoubledIsotropic hK hω p t hp hodd hm
  have hw₀_wt : symplecticWeight w₀ = p + t + 1 := by
    rw [← hammingNorm_phiMap (ZMod 2) K hdeg hβ w₀, ← phiLinearEquiv_apply (ZMod 2) K hdeg hβ]
    change hammingNorm (e w₀) = p + t + 1
    rw [LinearEquiv.apply_symm_apply]
    exact hammingNorm_pairDoubledVec hK hω p t hp
  exact ⟨S, hfin_rad, hfin_S, hdist, w₀, hw₀_dual, hw₀_not, hw₀_wt⟩

end SymplecticRealization

end Papers.arxiv_2605_23119
