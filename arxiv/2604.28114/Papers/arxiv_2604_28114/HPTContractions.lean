module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djordje Bogdanović, Marija Dimitrijević
   Ćirić, Stefan Djordjević, Richard J. Szabo, "BV quantization of $ϕ^3$-theory on $λ$-Minkowski
   space: Tree-level correlation functions", arXiv:2604.28114 (v1),
   https://arxiv.org/abs/2604.28114. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_28114.FormalTwist
public import Papers.arxiv_2604_28114.Kinematics

import Mathlib.GroupTheory.Perm.Fin

/-!
# Algebraic BV HPT Wick Contractions, Braided Phases, and Tree-Level Word Classification

Formalization of the algebraic Batalin--Vilkovisky homological perturbation theory (HPT)
combinatorics for standard (`⊙`) and braided (`⊙_R`) 3- and 4-point tree-level correlators in
`arXiv:2604.28114v1`, using standard Lean axioms:

1. **Standard `S₃` and `S₄` HPT Wick contractions** (`stdHPT3Coeff`, `stdHPT3_perm_partition`,
   `stdHPT4ChannelFactor`, `stdHPT4Channels`, `stdHPT4_perm_partition`).
2. **Braided permutation phases and master cancellation** (`braidPhaseFin`, `braidPermPhase`,
   `braidPhaseFin_sub_comp_perm`, `braidPermPhase_mul_exp_neg_braidPhaseFin`,
   `braidedHPT3Phase_eq_perm_contraction`, `braidedHPT4ChannelPhase_eq_external`,
   `braidedHPT3_neg_one_pow_cancel`, `braidedHPT4_neg_one_pow_cancel`).
3. **1PI tree-level HPT operator-word classification** (`BVOp`, `TreeComp`, `WickStep`,
   `WickPath`, `AdmitsConnectedTreeContraction`, `hpt3_tree_word_iff`, `hpt4_tree_word_iff`):
   proves that the unique 3-step word for `n = 3` is `[.int, .bvl, .bvl]` (`D² A`,
   `\label{G3Tree}` L423 & `\label{C3Tree}` L731) and the precisely two 5-step words for `n = 4`
   are `[.int, .int, .bvl, .bvl, .bvl]` (`D³ A²`, L482 & L811) and
   `[.int, .bvl, .int, .bvl, .bvl]` (`D² A D A`, L481 & L810) matching `\label{G4TreeTypical}`
   and `\label{C4TreeTypical}`.
-/

public section

noncomputable section

open Complex Real
open scoped BigOperators

namespace Papers.arxiv_2604_28114

/-! ### 1. Standard `S₃` and `S₄` HPT Wick contraction factors -/

/-- Standard 3-point HPT propagator-vertex coefficient `(iℏ)² (-g/6) G̃(p₁) G̃(p₂) G̃(p₃)`
(`\label{G3TreeTypicalResult}` L428). -/
def stdHPT3Coeff (g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ) (p₁ p₂ p₃ : Minkowski4) : ℂ :=
  (Complex.I * hbar) ^ 2 * (-(g / 6 : ℂ)) * feynmanProp m eps heps p₁ *
    feynmanProp m eps heps p₂ * feynmanProp m eps heps p₃

theorem stdHPT3Coeff_def (g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ) (p₁ p₂ p₃ : Minkowski4) :
    stdHPT3Coeff g m eps heps hbar p₁ p₂ p₃ = (Complex.I * hbar) ^ 2 * (-(g / 6 : ℂ)) *
      feynmanProp m eps heps p₁ * feynmanProp m eps heps p₂ * feynmanProp m eps heps p₃ := by rfl

theorem stdHPT3Coeff_symm (g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (σ : Equiv.Perm (Fin 3)) (p : Fin 3 → Minkowski4) :
    stdHPT3Coeff g m eps heps hbar (p (σ 0)) (p (σ 1)) (p (σ 2)) =
      stdHPT3Coeff g m eps heps hbar (p 0) (p 1) (p 2) := by
  rw [stdHPT3Coeff_def, stdHPT3Coeff_def]
  have hp := Fintype.prod_equiv σ (fun i ↦ feynmanProp m eps heps (p (σ i)))
    (fun i ↦ feynmanProp m eps heps (p i)) (fun _ ↦ rfl)
  simp only [Fin.prod_univ_three] at hp
  linear_combination (Complex.I * hbar) ^ 2 * -(g / 6 : ℂ) * hp

/-- Explicit six-term expansion of a sum over `Equiv.Perm (Fin 3)` via `decomposeFin`. -/
theorem sum_perm_fin3_apply {α : Type*} [AddCommMonoid α] (f : Equiv.Perm (Fin 3) → α) :
    (∑ τ : Equiv.Perm (Fin 3), f τ) = f (Equiv.Perm.decomposeFin.symm (0, 1)) +
      f (Equiv.Perm.decomposeFin.symm (0, Equiv.swap 0 1)) +
      f (Equiv.Perm.decomposeFin.symm (1, 1)) +
      f (Equiv.Perm.decomposeFin.symm (1, Equiv.swap 0 1)) +
      f (Equiv.Perm.decomposeFin.symm (2, 1)) +
      f (Equiv.Perm.decomposeFin.symm (2, Equiv.swap 0 1)) := by
  rw [Fintype.sum_equiv Equiv.Perm.decomposeFin _
      (fun q ↦ f (Equiv.Perm.decomposeFin.symm q)) (fun _ ↦ by simp),
    Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [show ∀ g : Equiv.Perm (Fin 2) → α, (∑ ρ, g ρ) = g 1 + g (Equiv.swap 0 1) from
    fun g ↦ by rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} from
      by decide, Finset.sum_pair (by decide)], add_assoc]

/-- Standard `S₃` Wick contraction partition: any cyclic 3-point weight summed over `Perm (Fin 3)`
splits into 3 copies of `(p₀, p₁, p₂)` plus 3 copies of `(p₁, p₀, p₂)`. -/
theorem stdHPT3_perm_partition (V : Minkowski4 → Minkowski4 → Minkowski4 → ℂ)
    (hcyc : ∀ a b c, V a b c = V b c a) (p : Fin 3 → Minkowski4) :
    (∑ σ : Equiv.Perm (Fin 3), V (-p (σ 0)) (-p (σ 1)) (-p (σ 2))) =
      3 * (V (-p 0) (-p 1) (-p 2) + V (-p 1) (-p 0) (-p 2)) := by
  have hcyc2 a b c : V a b c = V c a b := by rw [hcyc, hcyc]
  rw [sum_perm_fin3_apply]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, show (1 : Fin 3) = Fin.succ 0 from rfl,
    show (2 : Fin 3) = Fin.succ 1 from rfl, Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.Perm.one_apply, Equiv.swap_apply_def]; norm_num [Fin.ext_iff]
  rw [← hcyc (-p 0) (-p 1) (-p 2), ← hcyc2 (-p 0) (-p 1) (-p 2),
    ← hcyc (-p 1) (-p 0) (-p 2), ← hcyc2 (-p 1) (-p 0) (-p 2)]; ring

/-- Single-channel 4-point standard BV HPT factor (`\label{DDSDSstandardS}` L490). -/
def stdHPT4ChannelFactor (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p₁ p₂ p₃ p₄ : Minkowski4) : ℂ :=
  (-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 * feynmanProp m eps heps p₁ *
    feynmanProp m eps heps p₂ * feynmanProp m eps heps p₃ * feynmanProp m eps heps p₄ *
    feynmanProp m eps heps (starAdd lam (-p₂) (-p₁))

theorem stdHPT4ChannelFactor_def (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p₁ p₂ p₃ p₄ : Minkowski4) :
    stdHPT4ChannelFactor lam g m eps heps hbar p₁ p₂ p₃ p₄ =
      (-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 * feynmanProp m eps heps p₁ *
        feynmanProp m eps heps p₂ * feynmanProp m eps heps p₃ * feynmanProp m eps heps p₄ *
        feynmanProp m eps heps (starAdd lam (-p₂) (-p₁)) := by rfl

/-- Standard 4-point `(s, t, u)` channel triple (`\label{DDSDSstandardS}`,
`\label{DDSDSstandardT}`, `\label{DDSDSstandardU}`). -/
def stdHPT4Channels (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p₁ p₂ p₃ p₄ : Minkowski4) : ℂ × ℂ × ℂ :=
  (stdHPT4ChannelFactor lam g m eps heps hbar p₁ p₂ p₃ p₄,
   stdHPT4ChannelFactor lam g m eps heps hbar p₁ p₃ p₂ p₄,
   stdHPT4ChannelFactor lam g m eps heps hbar p₁ p₄ p₂ p₃)

theorem stdHPT4Channels_s (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p₁ p₂ p₃ p₄ : Minkowski4) : (stdHPT4Channels lam g m eps heps hbar p₁ p₂ p₃ p₄).1 =
      stdHPT4ChannelFactor lam g m eps heps hbar p₁ p₂ p₃ p₄ := by rfl

theorem stdHPT4Channels_t (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p₁ p₂ p₃ p₄ : Minkowski4) : (stdHPT4Channels lam g m eps heps hbar p₁ p₂ p₃ p₄).2.1 =
      stdHPT4ChannelFactor lam g m eps heps hbar p₁ p₃ p₂ p₄ := by rfl

theorem stdHPT4Channels_u (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p₁ p₂ p₃ p₄ : Minkowski4) : (stdHPT4Channels lam g m eps heps hbar p₁ p₂ p₃ p₄).2.2 =
      stdHPT4ChannelFactor lam g m eps heps hbar p₁ p₄ p₂ p₃ := by rfl

theorem stdHPT4ChannelFactor_axial_eq (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (E₁ kz₁ E₂ kz₂ : ℝ) (p₃ p₄ : Minkowski4) :
    stdHPT4ChannelFactor lam g m eps heps hbar (axialMomentum E₁ kz₁)
        (axialMomentum E₂ kz₂) p₃ p₄ =
      (-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 * feynmanProp m eps heps (axialMomentum E₁ kz₁) *
        feynmanProp m eps heps (axialMomentum E₂ kz₂) * feynmanProp m eps heps p₃ *
        feynmanProp m eps heps p₄ *
        feynmanProp m eps heps (axialMomentum (E₁ + E₂) (kz₁ + kz₂)) := by
  simp only [stdHPT4ChannelFactor_def, neg_axialMomentum, starAdd_def, lambdaRot_axialMomentum,
    axialMomentum_add]
  rw [← neg_add E₂ E₁, ← neg_add kz₂ kz₁, ← neg_axialMomentum, feynmanProp_neg, add_comm E₂ E₁,
    add_comm kz₂ kz₁]

/-- Standard `S₄` Wick contraction decomposition into `s`, `t`, `u` channel blocks. -/
theorem stdHPT4_perm_partition (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ)
    (hswap : ∀ a b c d, F a b c d = F c d a b) :
    (∑ σ : Equiv.Perm (Fin 4), F (σ 0) (σ 1) (σ 2) (σ 3)) =
      2 * (F 0 1 2 3 + F 0 1 3 2 + F 1 0 2 3 + F 1 0 3 2) +
      2 * (F 0 2 1 3 + F 0 2 3 1 + F 2 0 1 3 + F 2 0 3 1) +
      2 * (F 0 3 1 2 + F 0 3 2 1 + F 3 0 1 2 + F 3 0 2 1) := by
  rw [Fintype.sum_equiv Equiv.Perm.decomposeFin _ (fun q ↦ F (Equiv.Perm.decomposeFin.symm q 0)
      (Equiv.Perm.decomposeFin.symm q 1) (Equiv.Perm.decomposeFin.symm q 2)
      (Equiv.Perm.decomposeFin.symm q 3)) (fun _ ↦ by simp), Fintype.sum_prod_type,
    Fin.sum_univ_four]
  simp_rw [sum_perm_fin3_apply]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, show (1 : Fin 4) = Fin.succ 0 from rfl,
    show (2 : Fin 4) = Fin.succ 1 from rfl, show (3 : Fin 4) = Fin.succ 2 from rfl,
    show (1 : Fin 3) = Fin.succ 0 from rfl, show (2 : Fin 3) = Fin.succ 1 from rfl,
    Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.Perm.one_apply, Equiv.swap_apply_def]
  norm_num [Fin.ext_iff]
  rw [hswap 2 3 0 1, hswap 2 3 1 0, hswap 3 2 0 1, hswap 3 2 1 0, hswap 1 3 0 2, hswap 1 3 2 0,
    hswap 3 1 0 2, hswap 3 1 2 0, hswap 1 2 0 3, hswap 1 2 3 0, hswap 2 1 0 3, hswap 2 1 3 0]; ring

/-! ### 2. Braided permutation phases and master Wick cancellation -/

/-- `n`-ary braided phase `(1 / 2) ∑_{i < j} twistPhase lam (p i) (p j)`. -/
def braidPhaseFin {n : ℕ} (lam : ℝ) (p : Fin n → CylMomentum) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, if i < j then twistPhase lam (p i) (p j) else 0

theorem braidPhaseFin_def {n : ℕ} (lam : ℝ) (p : Fin n → CylMomentum) :
    braidPhaseFin lam p = (1 / 2 : ℝ) *
      ∑ i : Fin n, ∑ j : Fin n, if i < j then twistPhase lam (p i) (p j) else 0 := by rfl

@[simp] theorem braidPhaseFin_three (lam : ℝ) (k₁ k₂ k₃ : CylMomentum) :
    braidPhaseFin lam ![k₁, k₂, k₃] = braidPhase3 lam k₁ k₂ k₃ := by
  simp only [braidPhaseFin_def, Fin.sum_univ_three, braidPhase3_def, twistPhase_def]
  norm_num [Fin.lt_def]; ring

theorem braidPhaseFin_four (lam : ℝ) (p : Fin 4 → CylMomentum) :
    braidPhaseFin lam p = (lam / 2) *
      ((p 0).kz * (p 1).l - (p 1).kz * (p 0).l + ((p 0).kz * (p 2).l - (p 2).kz * (p 0).l) +
       ((p 0).kz * (p 3).l - (p 3).kz * (p 0).l) + ((p 1).kz * (p 2).l - (p 2).kz * (p 1).l) +
       ((p 1).kz * (p 3).l - (p 3).kz * (p 1).l) + ((p 2).kz * (p 3).l - (p 3).kz * (p 2).l)) := by
  simp only [braidPhaseFin_def, Fin.sum_univ_four, twistPhase_def]; norm_num [Fin.lt_def]; ring

/-- Sum of pairwise twist phases over inversions of `σ : Equiv.Perm (Fin n)`. -/
def braidPermTwistSum {n : ℕ} (lam : ℝ) (p : Fin n → CylMomentum) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j ∧ σ j < σ i then twistPhase lam (p (σ j)) (p (σ i)) else 0

theorem braidPermTwistSum_def {n : ℕ} (lam : ℝ) (p : Fin n → CylMomentum)
    (σ : Equiv.Perm (Fin n)) :
    braidPermTwistSum lam p σ = ∑ i : Fin n, ∑ j : Fin n,
      if i < j ∧ σ j < σ i then twistPhase lam (p (σ j)) (p (σ i)) else 0 := by rfl

/-- Complex `R⁻¹`-reordering phase `exp (-i * braidPermTwistSum lam p σ)`. -/
def braidPermPhase {n : ℕ} (lam : ℝ) (p : Fin n → CylMomentum) (σ : Equiv.Perm (Fin n)) : ℂ :=
  Complex.exp (-Complex.I * (braidPermTwistSum lam p σ : ℂ))

theorem braidPermPhase_def {n : ℕ} (lam : ℝ) (p : Fin n → CylMomentum) (σ : Equiv.Perm (Fin n)) :
    braidPermPhase lam p σ = Complex.exp (-Complex.I * (braidPermTwistSum lam p σ : ℂ)) := by rfl

/-- Exact coboundary identity `braidPhaseFin lam p - braidPhaseFin lam (p ∘ σ) =
braidPermTwistSum`. -/
theorem braidPhaseFin_sub_comp_perm {n : ℕ} (lam : ℝ) (p : Fin n → CylMomentum)
    (σ : Equiv.Perm (Fin n)) :
    braidPhaseFin lam p - braidPhaseFin lam (p ∘ σ) = braidPermTwistSum lam p σ := by
  let f (i j : Fin n) : ℝ := twistPhase lam (p (σ i)) (p (σ j))
  have hp : braidPhaseFin lam p = (1 / 2 : ℝ) *
      ∑ i : Fin n, ∑ j : Fin n, if σ i < σ j then f i j else 0 := by
    rw [braidPhaseFin_def]; congr 1
    rw [← Fintype.sum_equiv σ (fun i ↦ ∑ j : Fin n,
      if σ i < j then twistPhase lam (p (σ i)) (p j) else 0) _ (fun _ ↦ rfl)]
    exact Finset.sum_congr rfl fun i _ ↦
      (Fintype.sum_equiv σ (fun j ↦ if σ i < σ j then f i j else 0) _ (fun _ ↦ rfl)).symm
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, if σ i < σ j then f i j else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ σ i < σ j then f i j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if j < i ∧ σ i < σ j then f i j else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp
    · simp [h, h.not_gt]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i ∧ σ i < σ j then f i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ σ j < σ i then -f i j else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i < j ∧ σ j < σ i
    · simp only [h, and_self, ↓reduceIte, f]; rw [twistPhase_symm_neg]
    · simp [h]
  rw [hp, show braidPhaseFin lam (p ∘ σ) = (1 / 2 : ℝ) *
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 from rfl, hsplit, hswap,
    braidPermTwistSum_def]
  simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  · by_cases hs : σ j < σ i
    · dsimp only [f]; simp [hij, hs, lt_asymm hs, twistPhase_symm_neg lam (p (σ j)) (p (σ i))]; ring
    · by_cases hsi : σ i < σ j
      · simp [hij, hs, hsi]
      · exact absurd (σ.injective (le_antisymm (not_lt.mp hs) (not_lt.mp hsi))) hij.ne
  · simp [hij]

@[simp] theorem braidPermPhase_refl {n : ℕ} (lam : ℝ) (p : Fin n → CylMomentum) :
    braidPermPhase lam p (Equiv.refl (Fin n)) = 1 := by
  simp [braidPermPhase_def, show braidPermTwistSum lam p (Equiv.refl (Fin n)) = 0 from by
    rw [← braidPhaseFin_sub_comp_perm]; simp]

theorem braidPermPhase_mul {n : ℕ} (lam : ℝ) (p : Fin n → CylMomentum)
    (σ τ : Equiv.Perm (Fin n)) :
    braidPermPhase lam p (σ * τ) = braidPermPhase lam p σ * braidPermPhase lam (p ∘ σ) τ := by
  have hcomp : p ∘ ⇑(σ * τ) = (p ∘ ⇑σ) ∘ ⇑τ := rfl
  simp only [braidPermPhase_def, ← braidPhaseFin_sub_comp_perm, hcomp, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem braidPermPhase_adjSwap {n : ℕ} (lam : ℝ) (p : Fin n → CylMomentum)
    (k : ℕ) (hk : k + 1 < n) :
    braidPermPhase lam p (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) =
      cylRMatrixPhase lam (p ⟨k, by omega⟩) (p ⟨k + 1, hk⟩) := by
  let a : Fin n := ⟨k, by omega⟩; let b : Fin n := ⟨k + 1, hk⟩; let s := Equiv.swap a b
  have hterm (i j : Fin n) :
      (if i < j ∧ s j < s i then twistPhase lam (p (s j)) (p (s i)) else 0) =
        if i = a ∧ j = b then twistPhase lam (p a) (p b) else 0 := by
    by_cases h : i = a ∧ j = b
    · rcases h with ⟨rfl, rfl⟩; simp [show a < b from by simp [Fin.lt_def, a, b], s]
    · suffices hnot : ¬ (i < j ∧ s j < s i) by simp [h, hnot]
      rintro ⟨hij, hsji⟩; rw [Fin.lt_def] at hij hsji
      by_cases hi1 : i = a <;> by_cases hi2 : i = b <;> by_cases hj1 : j = a <;>
        by_cases hj2 : j = b <;> simp_all [s, a, b, Fin.ext_iff, Equiv.swap_apply_def] <;> omega
  rw [braidPermPhase_def, cylRMatrixPhase_def, braidPermTwistSum_def]
  simp_rw [show Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ = s from rfl, hterm]
  rw [Finset.sum_eq_single a (fun i _ hia ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hia])
      (fun ha ↦ absurd (Finset.mem_univ a) ha),
    Finset.sum_eq_single b (fun j _ hjb ↦ by simp [hjb]) (fun hb ↦ absurd (Finset.mem_univ b) hb)]
  simp [a, b]

/-- Master braided Wick cancellation identity for arbitrary `n` and `σ : Equiv.Perm (Fin n)`:
the `R⁻¹` permutation phase cancels the permuted `braidPhaseFin`, yielding
`exp(-i braidPhaseFin p)`. -/
theorem braidPermPhase_mul_exp_neg_braidPhaseFin {n : ℕ} (lam : ℝ) (p : Fin n → CylMomentum)
    (σ : Equiv.Perm (Fin n)) :
    braidPermPhase lam p σ * Complex.exp (-Complex.I * (braidPhaseFin lam (p ∘ σ) : ℂ)) =
      Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ)) := by
  rw [braidPermPhase_def, ← Complex.exp_add, ← braidPhaseFin_sub_comp_perm]
  congr 1; push_cast; ring

/-- External braided 3-point phase `exp (-i * braidPhase3 lam p₁ p₂ p₃)`
(`\label{C3TreeTypicalResult2}` L796). -/
def braidedHPT3Phase (lam : ℝ) (p₁ p₂ p₃ : CylMomentum) : ℂ :=
  Complex.exp (-Complex.I * (braidPhase3 lam p₁ p₂ p₃ : ℂ))

theorem braidedHPT3Phase_def (lam : ℝ) (p₁ p₂ p₃ : CylMomentum) :
    braidedHPT3Phase lam p₁ p₂ p₃ =
      Complex.exp (-Complex.I * (braidPhase3 lam p₁ p₂ p₃ : ℂ)) := by rfl

theorem braidedHPT3Phase_of_sum_zero (lam : ℝ) {p₁ p₂ p₃ : CylMomentum}
    (hkz : p₁.kz + p₂.kz + p₃.kz = 0) (hl : p₁.l + p₂.l + p₃.l = 0) :
    braidedHPT3Phase lam p₁ p₂ p₃ =
      Complex.exp (-Complex.I * ((lam / 2 * (p₁.kz * p₂.l - p₂.kz * p₁.l) : ℝ) : ℂ)) := by
  rw [braidedHPT3Phase_def, braidPhase3_eq_of_sum_zero lam hkz hl]

/-- Every `S₃` Wick contraction produces the identical external phase `braidedHPT3Phase`. -/
theorem braidedHPT3Phase_eq_perm_contraction (lam : ℝ) (p : Fin 3 → CylMomentum)
    (σ : Equiv.Perm (Fin 3)) :
    braidPermPhase lam p σ * Complex.exp (Complex.I *
        (braidPhase3 lam (p (σ 2)).negFlip (p (σ 1)).negFlip (p (σ 0)).negFlip : ℂ)) =
      braidedHPT3Phase lam (p 0) (p 1) (p 2) := by
  rw [show braidPhase3 lam (p (σ 2)).negFlip (p (σ 1)).negFlip (p (σ 0)).negFlip =
      -braidPhaseFin lam (p ∘ σ) from by
    rw [braidPhase3_rev_negFlip, show (p ∘ σ) = ![p (σ 0), p (σ 1), p (σ 2)] from
      funext fun i ↦ by fin_cases i <;> rfl, braidPhaseFin_three],
    Complex.ofReal_neg, mul_neg, ← neg_mul, braidPermPhase_mul_exp_neg_braidPhaseFin lam p σ,
    show p = ![p 0, p 1, p 2] from funext fun i ↦ by fin_cases i <;> rfl, braidPhaseFin_three]
  rfl

/-- Two-vertex braided 4-point phase along permutation `σ : Equiv.Perm (Fin 4)`. -/
def braidedHPT4ChannelPhase (lam : ℝ) (p : Fin 4 → CylMomentum) (σ : Equiv.Perm (Fin 4)) : ℂ :=
  let k : CylMomentum := ⟨(p (σ 0)).E + (p (σ 1)).E, 0, (p (σ 0)).l + (p (σ 1)).l,
    (p (σ 0)).kz + (p (σ 1)).kz⟩
  braidPermPhase lam p σ * Complex.exp (Complex.I *
    ((braidPhase3 lam (p (σ 3)).negFlip (p (σ 2)).negFlip k.negFlip +
      braidPhase3 lam k (p (σ 1)).negFlip (p (σ 0)).negFlip : ℝ) : ℂ))

theorem braidedHPT4ChannelPhase_def (lam : ℝ) (p : Fin 4 → CylMomentum)
    (σ : Equiv.Perm (Fin 4)) :
    braidedHPT4ChannelPhase lam p σ =
      let k : CylMomentum := ⟨(p (σ 0)).E + (p (σ 1)).E, 0, (p (σ 0)).l + (p (σ 1)).l,
        (p (σ 0)).kz + (p (σ 1)).kz⟩
      braidPermPhase lam p σ * Complex.exp (Complex.I *
        ((braidPhase3 lam (p (σ 3)).negFlip (p (σ 2)).negFlip k.negFlip +
          braidPhase3 lam k (p (σ 1)).negFlip (p (σ 0)).negFlip : ℝ) : ℂ)) := by rfl

/-- The `(s, t, u)` channel braided phases (`\label{DDSDSbraided}` L818). -/
def braidedHPT4ChannelPhases (lam : ℝ) (p : Fin 4 → CylMomentum) : ℂ × ℂ × ℂ :=
  (braidedHPT4ChannelPhase lam p (Equiv.refl (Fin 4)),
   braidedHPT4ChannelPhase lam p (Equiv.swap 1 2),
   braidedHPT4ChannelPhase lam p (Equiv.swap 1 3 * Equiv.swap 2 3))

theorem braidedHPT4ChannelPhases_def (lam : ℝ) (p : Fin 4 → CylMomentum) :
    braidedHPT4ChannelPhases lam p =
      (braidedHPT4ChannelPhase lam p (Equiv.refl (Fin 4)),
       braidedHPT4ChannelPhase lam p (Equiv.swap 1 2),
       braidedHPT4ChannelPhase lam p (Equiv.swap 1 3 * Equiv.swap 2 3)) := by rfl

/-- Master braided 4-point channel theorem: for EVERY `σ : Equiv.Perm (Fin 4)` under conservation
`∑ p_i.kz = 0` and `∑ p_i.l = 0`, `braidedHPT4ChannelPhase` equals the unique external phase
`exp (-i * braidPhaseFin lam p)`. -/
theorem braidedHPT4ChannelPhase_eq_external (lam : ℝ) {p : Fin 4 → CylMomentum}
    (hkz : ∑ i : Fin 4, (p i).kz = 0) (hl : ∑ i : Fin 4, (p i).l = 0)
    (σ : Equiv.Perm (Fin 4)) :
    braidedHPT4ChannelPhase lam p σ = Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ)) := by
  have hkzσ : (p (σ 0)).kz + (p (σ 1)).kz + (p (σ 2)).kz + (p (σ 3)).kz = 0 := by
    simpa [Fin.sum_univ_four] using
      (Fintype.sum_equiv σ (fun i ↦ (p (σ i)).kz) _ fun _ ↦ rfl).trans hkz
  have hlσ : (p (σ 0)).l + (p (σ 1)).l + (p (σ 2)).l + (p (σ 3)).l = 0 := by
    simpa [Fin.sum_univ_four] using
      (Fintype.sum_equiv σ (fun i ↦ (p (σ i)).l) _ fun _ ↦ rfl).trans hl
  let k : CylMomentum := ⟨(p (σ 0)).E + (p (σ 1)).E, 0, (p (σ 0)).l + (p (σ 1)).l,
    (p (σ 0)).kz + (p (σ 1)).kz⟩
  have hv1 : braidPhase3 lam (p (σ 3)).negFlip (p (σ 2)).negFlip k.negFlip =
      -(lam / 2 * ((p (σ 2)).kz * (p (σ 3)).l - (p (σ 3)).kz * (p (σ 2)).l)) := by
    rw [braidPhase3_eq_of_sum_zero lam (by simp [k]; linarith) (by simp [k]; omega)]
    simp [CylMomentum.negFlip_kz, CylMomentum.negFlip_l]; ring
  have hv2 : braidPhase3 lam k (p (σ 1)).negFlip (p (σ 0)).negFlip =
      -(lam / 2 * ((p (σ 0)).kz * (p (σ 1)).l - (p (σ 1)).kz * (p (σ 0)).l)) := by
    rw [braidPhase3_eq_of_sum_zero lam (by simp [k]) (by simp [k])]
    simp [k, CylMomentum.negFlip_kz, CylMomentum.negFlip_l]; ring
  have h4 : braidPhaseFin lam (p ∘ σ) =
      lam / 2 * ((p (σ 0)).kz * (p (σ 1)).l - (p (σ 1)).kz * (p (σ 0)).l) +
      lam / 2 * ((p (σ 2)).kz * (p (σ 3)).l - (p (σ 3)).kz * (p (σ 2)).l) := by
    rw [braidPhaseFin_four]; simp only [Function.comp_apply]
    linear_combination (lam / 2) * ((p (σ 0)).kz + (p (σ 1)).kz) * (by exact_mod_cast hlσ :
      ((p (σ 0)).l : ℝ) + (p (σ 1)).l + (p (σ 2)).l + (p (σ 3)).l = 0) -
      (lam / 2) * (((p (σ 0)).l : ℝ) + (p (σ 1)).l) * hkzσ
  rw [braidedHPT4ChannelPhase_def]
  change braidPermPhase lam p σ * Complex.exp (Complex.I *
    ((braidPhase3 lam (p (σ 3)).negFlip (p (σ 2)).negFlip k.negFlip +
      braidPhase3 lam k (p (σ 1)).negFlip (p (σ 0)).negFlip : ℝ) : ℂ)) = _
  rw [show braidPhase3 lam (p (σ 3)).negFlip (p (σ 2)).negFlip k.negFlip +
      braidPhase3 lam k (p (σ 1)).negFlip (p (σ 0)).negFlip = -(braidPhaseFin lam (p ∘ σ)) by
    rw [hv1, hv2, h4]; ring, Complex.ofReal_neg, mul_neg, ← neg_mul,
    braidPermPhase_mul_exp_neg_braidPhaseFin lam p σ]

theorem braidedHPT4ChannelPhases_eq (lam : ℝ) {p : Fin 4 → CylMomentum}
    (hkz : ∑ i : Fin 4, (p i).kz = 0) (hl : ∑ i : Fin 4, (p i).l = 0) :
    braidedHPT4ChannelPhases lam p =
      (Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ)),
       Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ)),
       Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ))) := by
  simp only [braidedHPT4ChannelPhases_def, braidedHPT4ChannelPhase_eq_external lam hkz hl]

/-- Cancellation of `(-1)^l` propagator signs under 3-point angular-momentum conservation. -/
theorem braidedHPT3_neg_one_pow_cancel {l₁ l₂ l₃ : ℤ} (hl : l₁ + l₂ + l₃ = 0) :
    (-1 : ℂ) ^ l₁ * (-1 : ℂ) ^ l₂ * (-1 : ℂ) ^ l₃ = 1 := by
  rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), hl, zpow_zero]

/-- Cancellation of `(-1)^l` propagator signs under 4-point angular-momentum conservation. -/
theorem braidedHPT4_neg_one_pow_cancel {l₁ l₂ l₃ l₄ : ℤ} (hl : l₁ + l₂ + l₃ + l₄ = 0) :
    (-1 : ℂ) ^ l₁ * (-1 : ℂ) ^ l₂ * (-1 : ℂ) ^ l₃ * (-1 : ℂ) ^ l₄ = 1 := by
  rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), hl,
    zpow_zero]

/-! ### 3. 1PI tree-level HPT operator-word classification -/

/-- Elementary HPT expansion operators: `bvl` represents `-iℏ Δ_BV H` (pairing two open
antifield legs, reducing leg count by `2`) and `int` represents `-{S_int, -} H` (attaching one
cubic vertex onto an open antifield leg, increasing leg count by `1`). -/
inductive BVOp : Type
  | bvl : BVOp
  | int : BVOp
  deriving DecidableEq, Repr

/-- Exhaustive enumeration of all `2^m` HPT operator words of length `m`. -/
def allBVWords : ℕ → List (List BVOp)
  | 0 => [[]]
  | m + 1 => (allBVWords m).map (BVOp.bvl :: ·) ++ (allBVWords m).map (BVOp.int :: ·)

theorem allBVWords_zero : allBVWords 0 = [[]] := by rfl

theorem allBVWords_succ (m : ℕ) :
    allBVWords (m + 1) =
      (allBVWords m).map (BVOp.bvl :: ·) ++ (allBVWords m).map (BVOp.int :: ·) := by rfl

theorem mem_allBVWords_iff : ∀ (m : ℕ) (w : List BVOp), w ∈ allBVWords m ↔ w.length = m
  | 0, [] => by simp [allBVWords_zero]
  | 0, _ :: _ => by simp [allBVWords_zero]
  | m + 1, [] => by simp [allBVWords_succ]
  | m + 1, op :: w => by cases op <;> simp [allBVWords_succ, mem_allBVWords_iff m w]

/-- Net change in open antifield leg count produced by one HPT step. -/
def bvOpLegDelta : BVOp → ℤ
  | .bvl => -2
  | .int => 1

/-- Net vertex count contribution of one HPT step. -/
def bvOpVertexDelta : BVOp → ℕ
  | .bvl => 0
  | .int => 1

/-- Step-by-step leg-count admissibility starting from `legs` open legs: `int` requires
`1 ≤ legs` and yields `legs + 1`, `bvl` requires `2 ≤ legs` and yields `legs - 2`, and the
final leg count must be `0`. -/
def hasValidBVLegHistory : ℕ → List BVOp → Bool
  | legs, [] => legs == 0
  | legs, .int :: w => decide (1 ≤ legs) && hasValidBVLegHistory (legs + 1) w
  | legs, .bvl :: w => decide (2 ≤ legs) && hasValidBVLegHistory (legs - 2) w

@[simp] theorem hasValidBVLegHistory_nil (legs : ℕ) :
    hasValidBVLegHistory legs [] = (legs == 0) := by rfl

@[simp] theorem hasValidBVLegHistory_int (legs : ℕ) (w : List BVOp) :
    hasValidBVLegHistory legs (BVOp.int :: w) =
      (decide (1 ≤ legs) && hasValidBVLegHistory (legs + 1) w) := by rfl

@[simp] theorem hasValidBVLegHistory_bvl (legs : ℕ) (w : List BVOp) :
    hasValidBVLegHistory legs (BVOp.bvl :: w) =
      (decide (2 ≤ legs) && hasValidBVLegHistory (legs - 2) w) := by rfl

/-- Connected component of a partially contracted $\phi^3$ Wick diagram: `verts` cubic
vertices, `openLegs` uncontracted antifield legs, and `loops` internal self-contraction loops. -/
@[ext]
structure TreeComp where
  /-- Number of cubic vertices in the component. -/
  verts : ℕ
  /-- Number of open uncontracted antifield legs in the component. -/
  openLegs : ℕ
  /-- Number of internal self-contraction loops in the component. -/
  loops : ℕ
  deriving DecidableEq, Repr

/-- Total number of open antifield legs across all components. -/
def totalOpenLegs (cs : List TreeComp) : ℕ :=
  (cs.map TreeComp.openLegs).sum

/-- Total number of cubic vertices across all components. -/
def totalVertices (cs : List TreeComp) : ℕ :=
  (cs.map TreeComp.verts).sum

/-- Total number of internal loop contractions across all components. -/
def totalLoops (cs : List TreeComp) : ℕ :=
  (cs.map TreeComp.loops).sum

/-- Single BV HPT Wick contraction step on a list of connected diagram components:
* `int`: attaches one new cubic vertex onto an open leg (`openLegs ≥ 1`) of component `i`.
* `bvlMerge`: contracts one open leg of component `i` with one open leg of a distinct
  component `j` (`i < j`), merging them without forming a loop.
* `bvlSelf`: contracts two open legs (`openLegs ≥ 2`) inside component `i`, creating a loop. -/
inductive WickStep : List TreeComp → BVOp → List TreeComp → Prop
  | int {cs : List TreeComp} (i : Fin cs.length) (hi : 0 < cs[i].openLegs) :
      WickStep cs .int
        (cs.set i ⟨cs[i].verts + 1, cs[i].openLegs + 1, cs[i].loops⟩)
  | bvlMerge {cs : List TreeComp} (i j : Fin cs.length) (hij : i < j)
      (hi : 0 < cs[i].openLegs) (hj : 0 < cs[j].openLegs) :
      WickStep cs .bvl
        ((cs.set i ⟨cs[i].verts + cs[j].verts,
          cs[i].openLegs + cs[j].openLegs - 2,
          cs[i].loops + cs[j].loops⟩).eraseIdx j)
  | bvlSelf {cs : List TreeComp} (i : Fin cs.length) (hi : 2 ≤ cs[i].openLegs) :
      WickStep cs .bvl
        (cs.set i ⟨cs[i].verts, cs[i].openLegs - 2, cs[i].loops + 1⟩)

/-- Multi-step BV Wick contraction path along operator word `w` (applied left-to-right). -/
inductive WickPath : List TreeComp → List BVOp → List TreeComp → Prop
  | nil (cs : List TreeComp) : WickPath cs [] cs
  | cons {cs₁ cs₂ cs₃ : List TreeComp} {op : BVOp} {w : List BVOp} :
      WickStep cs₁ op cs₂ → WickPath cs₂ w cs₃ → WickPath cs₁ (op :: w) cs₃

/-- Word `w` admits a connected 1PI tree-level Wick contraction from `n` external antifield legs
iff a `WickPath` takes `n` isolated external legs `⟨0, 1, 0⟩` to a single connected loop-free
fully contracted tree component `[⟨v, 0, 0⟩]`. -/
def AdmitsConnectedTreeContraction (n : ℕ) (w : List BVOp) : Prop :=
  ∃ v : ℕ, WickPath (List.replicate n ⟨0, 1, 0⟩) w [⟨v, 0, 0⟩]

/-- Loop-free BV Wick contraction step (disallowing `bvlSelf` tadpole/loop steps). -/
inductive TreeWickStep : List TreeComp → BVOp → List TreeComp → Prop
  | int {cs : List TreeComp} (i : Fin cs.length) (hi : 0 < cs[i].openLegs) :
      TreeWickStep cs .int
        (cs.set i ⟨cs[i].verts + 1, cs[i].openLegs + 1, cs[i].loops⟩)
  | bvlMerge {cs : List TreeComp} (i j : Fin cs.length) (hij : i < j)
      (hi : 0 < cs[i].openLegs) (hj : 0 < cs[j].openLegs) :
      TreeWickStep cs .bvl
        ((cs.set i ⟨cs[i].verts + cs[j].verts,
          cs[i].openLegs + cs[j].openLegs - 2,
          cs[i].loops + cs[j].loops⟩).eraseIdx j)

/-- Multi-step loop-free Wick contraction path along `w`. -/
inductive TreeWickPath : List TreeComp → List BVOp → List TreeComp → Prop
  | nil (cs : List TreeComp) : TreeWickPath cs [] cs
  | cons {cs₁ cs₂ cs₃ : List TreeComp} {op : BVOp} {w : List BVOp} :
      TreeWickStep cs₁ op cs₂ → TreeWickPath cs₂ w cs₃ → TreeWickPath cs₁ (op :: w) cs₃

private lemma sum_map_set (f : TreeComp → ℕ) :
    ∀ (cs : List TreeComp) (i : ℕ) (x : TreeComp) (hi : i < cs.length),
      ((cs.set i x).map f).sum + f cs[i] = (cs.map f).sum + f x
  | _ :: _, 0, _, _ => by simp; omega
  | _ :: cs, i + 1, x, hi => by
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      have ih := sum_map_set f cs i x (by simpa using hi); omega

private lemma sum_map_eraseIdx (f : TreeComp → ℕ) :
    ∀ (cs : List TreeComp) (j : ℕ) (hj : j < cs.length),
      ((cs.eraseIdx j).map f).sum + f cs[j] = (cs.map f).sum
  | _ :: _, 0, _ => by simp; omega
  | _ :: cs, j + 1, hj => by
      simp only [List.eraseIdx_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      have ih := sum_map_eraseIdx f cs j (by simpa using hj); omega

private lemma getElem_le_sum_map (f : TreeComp → ℕ) :
    ∀ (cs : List TreeComp) (i : ℕ) (hi : i < cs.length), f cs[i] ≤ (cs.map f).sum
  | _ :: _, 0, _ => by simp
  | _ :: cs, i + 1, hi => by
      simp only [List.map_cons, List.sum_cons, List.getElem_cons_succ]
      exact Nat.le_add_left_of_le (getElem_le_sum_map f cs i (by simpa using hi))

private lemma totalOpenLegs_wickStep {cs cs' : List TreeComp} {op : BVOp}
    (h : WickStep cs op cs') :
    match op with
    | .int => 1 ≤ totalOpenLegs cs ∧ totalOpenLegs cs' = totalOpenLegs cs + 1
    | .bvl => 2 ≤ totalOpenLegs cs ∧ totalOpenLegs cs' = totalOpenLegs cs - 2 := by
  cases h with
  | int i hi =>
      have hs := sum_map_set TreeComp.openLegs cs i
        ⟨cs[i].verts + 1, cs[i].openLegs + 1, cs[i].loops⟩ i.isLt
      have hle := getElem_le_sum_map TreeComp.openLegs cs i i.isLt
      dsimp only [totalOpenLegs] at *; simp only [Fin.getElem_fin] at *; omega
  | bvlMerge i j hij hi hj =>
      let m : TreeComp := ⟨cs[i].verts + cs[j].verts,
        cs[i].openLegs + cs[j].openLegs - 2, cs[i].loops + cs[j].loops⟩
      have hgetj : (cs.set i m)[(j : ℕ)] = cs[(j : ℕ)] :=
        List.getElem_set_ne (Nat.ne_of_lt hij) _
      have he := sum_map_eraseIdx TreeComp.openLegs (cs.set i m) j (by simp)
      have hs := sum_map_set TreeComp.openLegs cs i m i.isLt
      rw [hgetj] at he
      dsimp only [totalOpenLegs, m] at *; simp only [Fin.getElem_fin] at *; omega
  | bvlSelf i hi =>
      have hs := sum_map_set TreeComp.openLegs cs i
        ⟨cs[i].verts, cs[i].openLegs - 2, cs[i].loops + 1⟩ i.isLt
      have hle := getElem_le_sum_map TreeComp.openLegs cs i i.isLt
      dsimp only [totalOpenLegs] at *; simp only [Fin.getElem_fin] at *; omega

private lemma totalLoops_wickStep {cs cs' : List TreeComp} {op : BVOp}
    (h : WickStep cs op cs') : totalLoops cs ≤ totalLoops cs' := by
  cases h with
  | int i _ =>
      have hs := sum_map_set TreeComp.loops cs i
        ⟨cs[i].verts + 1, cs[i].openLegs + 1, cs[i].loops⟩ i.isLt
      dsimp only [totalLoops] at *; simp only [Fin.getElem_fin] at *; omega
  | bvlMerge i j hij _ _ =>
      let m : TreeComp := ⟨cs[i].verts + cs[j].verts,
        cs[i].openLegs + cs[j].openLegs - 2, cs[i].loops + cs[j].loops⟩
      have hgetj : (cs.set i m)[(j : ℕ)] = cs[(j : ℕ)] :=
        List.getElem_set_ne (Nat.ne_of_lt hij) _
      have he := sum_map_eraseIdx TreeComp.loops (cs.set i m) j (by simp)
      have hs := sum_map_set TreeComp.loops cs i m i.isLt
      rw [hgetj] at he
      dsimp only [totalLoops, m] at *; simp only [Fin.getElem_fin] at *; omega
  | bvlSelf i _ =>
      have hs := sum_map_set TreeComp.loops cs i
        ⟨cs[i].verts, cs[i].openLegs - 2, cs[i].loops + 1⟩ i.isLt
      dsimp only [totalLoops] at *; simp only [Fin.getElem_fin] at *; omega

private lemma totalLoops_pos_of_bvlSelf {cs cs' : List TreeComp} (i : Fin cs.length)
    (_hi : 2 ≤ cs[i].openLegs)
    (heq : cs' = cs.set i ⟨cs[i].verts, cs[i].openLegs - 2, cs[i].loops + 1⟩) :
    0 < totalLoops cs' := by
  subst heq
  have hs := sum_map_set TreeComp.loops cs i
    ⟨cs[i].verts, cs[i].openLegs - 2, cs[i].loops + 1⟩ i.isLt
  dsimp only [totalLoops] at *; simp only [Fin.getElem_fin] at *; omega

private lemma totalLoops_wickPath {cs cs' : List TreeComp} {w : List BVOp}
    (h : WickPath cs w cs') : totalLoops cs ≤ totalLoops cs' := by
  induction h with
  | nil _ => exact le_rfl
  | cons hs _ ih => exact (totalLoops_wickStep hs).trans ih

private lemma treeWickStep_of_wickStep_zero {cs cs' : List TreeComp} {op : BVOp}
    (h : WickStep cs op cs') (h0 : totalLoops cs' = 0) : TreeWickStep cs op cs' := by
  cases h with
  | int i hi => exact TreeWickStep.int i hi
  | bvlMerge i j hij hi hj => exact TreeWickStep.bvlMerge i j hij hi hj
  | bvlSelf i hi => exact absurd (totalLoops_pos_of_bvlSelf i hi rfl) (by omega)

private lemma wickStep_of_treeWickStep {cs cs' : List TreeComp} {op : BVOp}
    (h : TreeWickStep cs op cs') : WickStep cs op cs' := by
  cases h with
  | int i hi => exact WickStep.int i hi
  | bvlMerge i j hij hi hj => exact WickStep.bvlMerge i j hij hi hj

private lemma treeWickPath_iff_wickPath_of_zero {cs cs' : List TreeComp} {w : List BVOp}
    (h0 : totalLoops cs' = 0) : TreeWickPath cs w cs' ↔ WickPath cs w cs' := by
  constructor
  · intro hp; induction hp with
    | nil _ => exact WickPath.nil _
    | cons hs _ ih => exact WickPath.cons (wickStep_of_treeWickStep hs) (ih h0)
  · intro hp; induction hp with
    | nil _ => exact TreeWickPath.nil _
    | @cons _ cs₂ _ _ _ hs hp' ih =>
        have hmid : totalLoops cs₂ = 0 := by have := totalLoops_wickPath hp'; omega
        exact TreeWickPath.cons (treeWickStep_of_wickStep_zero hs hmid) (ih h0)

private lemma hasValidBVLegHistory_of_wickPath {cs : List TreeComp} {w : List BVOp} {v : ℕ}
    (h : WickPath cs w [⟨v, 0, 0⟩]) : hasValidBVLegHistory (totalOpenLegs cs) w = true := by
  generalize he : ([⟨v, 0, 0⟩] : List TreeComp) = csEnd at h
  induction h with
  | nil cs => subst he; simp [totalOpenLegs, hasValidBVLegHistory]
  | @cons cs₁ cs₂ cs₃ op w hs hp ih =>
      have hopen := totalOpenLegs_wickStep hs
      cases op with
      | int =>
          rcases hopen with ⟨hge, hnext⟩; simp [hasValidBVLegHistory_int, hge, ← hnext, ih he]
      | bvl =>
          rcases hopen with ⟨hge, hnext⟩; simp [hasValidBVLegHistory_bvl, hge, ← hnext, ih he]

/-- Any connected 1PI tree contraction along `w` satisfies the step-by-step leg-count history. -/
theorem admitsConnectedTreeContraction_imp_validLegHistory (n : ℕ) (w : List BVOp)
    (h : AdmitsConnectedTreeContraction n w) : hasValidBVLegHistory n w = true := by
  rcases h with ⟨v, hp⟩
  have htot : totalOpenLegs (List.replicate n ⟨0, 1, 0⟩) = n := by
    simp [totalOpenLegs, List.map_replicate, List.sum_replicate]
  simpa [htot] using hasValidBVLegHistory_of_wickPath hp

private def HasDeadComp (cs : List TreeComp) : Prop :=
  2 ≤ cs.length ∧ ∃ c ∈ cs, c.openLegs = 0

private lemma hasDeadComp_wickStep {cs cs' : List TreeComp} {op : BVOp}
    (hd : HasDeadComp cs) (hs : WickStep cs op cs') : HasDeadComp cs' := by
  rcases hd with ⟨hlen, c, hc, hc0⟩
  rw [List.mem_iff_getElem] at hc; rcases hc with ⟨k, hk, hck⟩
  cases hs with
  | int i hi =>
      refine ⟨by simpa using hlen, c, List.mem_iff_getElem.mpr ⟨k, by simpa using hk, ?_⟩, hc0⟩
      have hki : k ≠ i := fun h ↦ by
        subst h; simp only [Fin.getElem_fin] at hi; rw [hck, hc0] at hi; exact lt_irrefl 0 hi
      rw [List.getElem_set_ne (Ne.symm hki), hck]
  | bvlSelf i hi =>
      refine ⟨by simpa using hlen, c, List.mem_iff_getElem.mpr ⟨k, by simpa using hk, ?_⟩, hc0⟩
      have hki : k ≠ i := fun h ↦ by
        subst h; simp only [Fin.getElem_fin] at hi; rw [hck, hc0] at hi; omega
      rw [List.getElem_set_ne (Ne.symm hki), hck]
  | bvlMerge i j hij hi hj =>
      let m : TreeComp := ⟨cs[i].verts + cs[j].verts,
        cs[i].openLegs + cs[j].openLegs - 2, cs[i].loops + cs[j].loops⟩
      have hki : k ≠ i := fun h ↦ by
        subst h; simp only [Fin.getElem_fin] at hi; rw [hck, hc0] at hi; exact lt_irrefl 0 hi
      have hkj : k ≠ j := fun h ↦ by
        subst h; simp only [Fin.getElem_fin] at hj; rw [hck, hc0] at hj; exact lt_irrefl 0 hj
      have hij' : (i : ℕ) < (j : ℕ) := hij
      have hlen3 : 3 ≤ cs.length := by
        have := i.isLt; have := j.isLt; omega
      have hlen_er : ((cs.set i m).eraseIdx j).length = cs.length - 1 := by
        rw [List.length_eraseIdx_of_lt (by rw [List.length_set]; exact j.isLt), List.length_set]
      refine ⟨by rw [hlen_er]; omega, c, ?_, hc0⟩
      rw [List.mem_iff_getElem]
      by_cases hlt : k < (j : ℕ)
      · have hk_er : k < ((cs.set i m).eraseIdx j).length := by rw [hlen_er]; omega
        exact ⟨k, hk_er, by
          rw [List.getElem_eraseIdx_of_lt hk_er hlt, List.getElem_set_ne (Ne.symm hki), hck]⟩
      · have hk_er : k - 1 < ((cs.set i m).eraseIdx j).length := by rw [hlen_er]; omega
        have hk1 : k - 1 + 1 = k := by omega
        have hset : (cs.set (↑i) m)[k - 1 + 1]'(by rw [List.length_set]; omega) =
            (cs.set (↑i) m)[k]'(by rw [List.length_set]; exact hk) := by congr 1
        exact ⟨k - 1, hk_er, by
          rw [List.getElem_eraseIdx_of_ge hk_er (by omega), hset,
            List.getElem_set_ne (Ne.symm hki), hck]⟩

private lemma hasDeadComp_wickPath {cs cs' : List TreeComp} {w : List BVOp}
    (hd : HasDeadComp cs) (hp : WickPath cs w cs') : HasDeadComp cs' := by
  induction hp with
  | nil _ => exact hd
  | cons hs _ ih => exact ih (hasDeadComp_wickStep hd hs)

/-- For `n ≥ 3`, the first step of any connected 1PI tree contraction cannot be `BVOp.bvl`:
pairing two external legs immediately forms a disconnected `⟨0, 0, 0⟩` two-point component. -/
theorem admitsConnectedTreeContraction_not_head_bvl {n : ℕ} (hn : 3 ≤ n) (w : List BVOp) :
    ¬ AdmitsConnectedTreeContraction n (BVOp.bvl :: w) := by
  rintro ⟨v, hp⟩
  cases hp with
  | @cons _ cs₂ _ _ _ hs hp' =>
      have hd : HasDeadComp cs₂ := by
        cases hs with
        | bvlMerge i j hij _ _ =>
            let cs₀ : List TreeComp := List.replicate n ⟨0, 1, 0⟩
            have hci : cs₀[(i : ℕ)] = ⟨0, 1, 0⟩ := by simp [cs₀]
            have hcj : cs₀[(j : ℕ)] = ⟨0, 1, 0⟩ := by simp [cs₀]
            let m : TreeComp := ⟨cs₀[i].verts + cs₀[j].verts,
              cs₀[i].openLegs + cs₀[j].openLegs - 2, cs₀[i].loops + cs₀[j].loops⟩
            have hm_eq : m = ⟨0, 0, 0⟩ := by
              change TreeComp.mk (cs₀[(i : ℕ)].verts + cs₀[(j : ℕ)].verts)
                (cs₀[(i : ℕ)].openLegs + cs₀[(j : ℕ)].openLegs - 2)
                (cs₀[(i : ℕ)].loops + cs₀[(j : ℕ)].loops) = ⟨0, 0, 0⟩
              rw [hci, hcj]; rfl
            have hlen_er : ((cs₀.set i m).eraseIdx j).length = n - 1 := by
              rw [List.length_eraseIdx_of_lt (by rw [List.length_set]; exact j.isLt),
                List.length_set, List.length_replicate]
            have hjlt : (j : ℕ) < n := by simpa [cs₀] using j.isLt
            have hij' : (i : ℕ) < (j : ℕ) := hij
            have hi_er : (i : ℕ) < ((cs₀.set i m).eraseIdx j).length := by rw [hlen_er]; omega
            refine ⟨by rw [hlen_er]; omega, ⟨0, 0, 0⟩,
              List.mem_iff_getElem.mpr ⟨i, hi_er, ?_⟩, rfl⟩
            change ((cs₀.set i m).eraseIdx j)[(i : ℕ)] = ⟨0, 0, 0⟩
            rw [List.getElem_eraseIdx_of_lt hi_er hij,
              List.getElem_set_self (by rw [List.length_set]; exact i.isLt), hm_eq]
        | bvlSelf i hi =>
            have hci : (List.replicate n (⟨0, 1, 0⟩ : TreeComp))[(i : ℕ)] = ⟨0, 1, 0⟩ := by simp
            simp only [Fin.getElem_fin] at hi; rw [hci] at hi; simp at hi
      exact absurd (hasDeadComp_wickPath hd hp') (by simp [HasDeadComp])

/-- Computable single-step successor states for loop-free BV tree Wick contractions. -/
def treeStepList (cs : List TreeComp) : BVOp → List (List TreeComp)
  | .int =>
      (List.finRange cs.length).filterMap fun (i : Fin cs.length) ↦
        let c := cs[i]
        if 0 < c.openLegs then
          some (cs.set i ⟨c.verts + 1, c.openLegs + 1, c.loops⟩)
        else none
  | .bvl =>
      (List.finRange cs.length).flatMap fun (i : Fin cs.length) ↦
        (List.finRange cs.length).filterMap fun (j : Fin cs.length) ↦
          let ci := cs[i]
          let cj := cs[j]
          if i < j ∧ 0 < ci.openLegs ∧ 0 < cj.openLegs then
            some ((cs.set i ⟨ci.verts + cj.verts, ci.openLegs + cj.openLegs - 2,
              ci.loops + cj.loops⟩).eraseIdx j)
          else none

/-- Reachable loop-free component states along operator word `w` starting from `n` external
legs. -/
def treeReachableStates (n : ℕ) (w : List BVOp) : List (List TreeComp) :=
  w.foldl (fun ss op ↦ (ss.flatMap fun cs ↦ treeStepList cs op).eraseDups)
    [List.replicate n ⟨0, 1, 0⟩]

/-- Computable decision procedure for connected 1PI tree-level Wick contraction along `w`. -/
def admitsTreeContractionBool (n : ℕ) (w : List BVOp) : Bool :=
  (treeReachableStates n w).any fun cs ↦
    match cs with
    | [⟨_, 0, 0⟩] => true
    | _ => false

private lemma mem_treeStepList_iff (cs cs' : List TreeComp) (op : BVOp) :
    cs' ∈ treeStepList cs op ↔ TreeWickStep cs op cs' := by
  cases op with
  | int =>
      simp only [treeStepList, List.mem_filterMap, List.mem_finRange, true_and]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
      · split_ifs at hi with hpos; cases hi; exact TreeWickStep.int i hpos
      · cases h with | int i hi =>
          refine ⟨i, ?_⟩; simp only [Fin.getElem_fin] at hi ⊢
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hi hnot]
  | bvl =>
      simp only [treeStepList, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
      refine ⟨fun ⟨i, j, hij⟩ ↦ ?_, fun h ↦ ?_⟩
      · split_ifs at hij with hcond; cases hij
        exact TreeWickStep.bvlMerge i j hcond.1 hcond.2.1 hcond.2.2
      · cases h with | bvlMerge i j hij hi hj =>
          refine ⟨i, j, ?_⟩; simp only [Fin.getElem_fin] at hi hj ⊢
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hij, hi, hj⟩ hnot]

private lemma mem_foldl_treeStepList_iff (ss : List (List TreeComp)) (w : List BVOp)
    (cs' : List TreeComp) :
    cs' ∈ w.foldl (fun acc op ↦ (acc.flatMap fun cs ↦ treeStepList cs op).eraseDups) ss ↔
      ∃ cs₀ ∈ ss, TreeWickPath cs₀ w cs' := by
  induction w generalizing ss with
  | nil =>
      simp only [List.foldl_nil]
      exact ⟨fun h ↦ ⟨cs', h, TreeWickPath.nil _⟩, fun ⟨_, h₀, hp⟩ ↦ by cases hp; exact h₀⟩
  | cons op w ih =>
      simp only [List.foldl_cons]; rw [ih]
      constructor
      · rintro ⟨_, hmem, hp⟩
        rw [List.mem_eraseDups, List.mem_flatMap] at hmem
        rcases hmem with ⟨cs₀, h₀, hstep⟩
        exact ⟨cs₀, h₀, TreeWickPath.cons ((mem_treeStepList_iff _ _ _).mp hstep) hp⟩
      · rintro ⟨cs₀, h₀, hp⟩
        cases hp with | cons hstep hp' =>
          exact ⟨_, List.mem_eraseDups.mpr
            (List.mem_flatMap.mpr ⟨cs₀, h₀, (mem_treeStepList_iff _ _ _).mpr hstep⟩), hp'⟩

/-- Soundness and completeness of the computable connected-tree contraction checker. -/
theorem admitsTreeContractionBool_eq_true_iff (n : ℕ) (w : List BVOp) :
    admitsTreeContractionBool n w = true ↔ AdmitsConnectedTreeContraction n w := by
  simp only [admitsTreeContractionBool, List.any_eq_true, treeReachableStates]
  constructor
  · rintro ⟨cs, hcs, hpat⟩
    rcases cs with _ | ⟨⟨v, _ | o, _ | l⟩, _ | _⟩
    · simp at hpat
    · rw [mem_foldl_treeStepList_iff] at hcs
      rcases hcs with ⟨cs₀, h₀, hp⟩; simp only [List.mem_singleton] at h₀; subst h₀
      exact ⟨v, (treeWickPath_iff_wickPath_of_zero (by simp [totalLoops])).mp hp⟩
    all_goals simp at hpat
  · rintro ⟨v, hp⟩
    have htp : TreeWickPath (List.replicate n ⟨0, 1, 0⟩) w [⟨v, 0, 0⟩] :=
      (treeWickPath_iff_wickPath_of_zero (by simp [totalLoops])).mpr hp
    refine ⟨[⟨v, 0, 0⟩], (mem_foldl_treeStepList_iff _ _ _).mpr
      ⟨List.replicate n ⟨0, 1, 0⟩, by simp, htp⟩, rfl⟩

/-- Unique 1PI tree-level HPT word classification for `n = 3` (`\label{G3Tree}` L423 and
`\label{C3Tree}` L731): among all `2³ = 8` words of length `3`, `[BVOp.int, BVOp.bvl, BVOp.bvl]`
(composition `D² A`) is the unique word admitting a connected 1PI tree contraction. -/
theorem hpt3_tree_word_iff (w : List BVOp) (hw : w.length = 3) :
    AdmitsConnectedTreeContraction 3 w ↔ w = [BVOp.int, BVOp.bvl, BVOp.bvl] := by
  rw [← admitsTreeContractionBool_eq_true_iff]
  have hmem : w ∈ allBVWords 3 := (mem_allBVWords_iff 3 w).mpr hw
  have hall : (allBVWords 3).all
      (fun u ↦ decide (admitsTreeContractionBool 3 u = true ↔
        u = [BVOp.int, BVOp.bvl, BVOp.bvl])) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) w hmem)

/-- Exact 1PI tree-level HPT word classification for `n = 4` (`\label{G4TreeTypical}` L481–482
and `\label{C4TreeTypical}` L810–811): among all `2⁵ = 32` words of length `5`, precisely
`[BVOp.int, BVOp.int, BVOp.bvl, BVOp.bvl, BVOp.bvl]` (`D³ A²`) and
`[BVOp.int, BVOp.bvl, BVOp.int, BVOp.bvl, BVOp.bvl]` (`D² A D A`) survive. -/
theorem hpt4_tree_word_iff (w : List BVOp) (hw : w.length = 5) :
    AdmitsConnectedTreeContraction 4 w ↔
      w = [BVOp.int, BVOp.int, BVOp.bvl, BVOp.bvl, BVOp.bvl] ∨
      w = [BVOp.int, BVOp.bvl, BVOp.int, BVOp.bvl, BVOp.bvl] := by
  rw [← admitsTreeContractionBool_eq_true_iff]
  have hmem : w ∈ allBVWords 5 := (mem_allBVWords_iff 5 w).mpr hw
  have hall : (allBVWords 5).all
      (fun u ↦ decide (admitsTreeContractionBool 4 u = true ↔
        u = [BVOp.int, BVOp.int, BVOp.bvl, BVOp.bvl, BVOp.bvl] ∨
        u = [BVOp.int, BVOp.bvl, BVOp.int, BVOp.bvl, BVOp.bvl])) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) w hmem)

/-- `Fin 5 → BVOp` form of the `n = 4` connected 1PI tree-level HPT classification over all `2⁵`
operator sequences. -/
theorem hpt4_tree_word_fin5_iff (w : Fin 5 → BVOp) :
    AdmitsConnectedTreeContraction 4 (List.ofFn w) ↔
      List.ofFn w = [BVOp.int, BVOp.int, BVOp.bvl, BVOp.bvl, BVOp.bvl] ∨
      List.ofFn w = [BVOp.int, BVOp.bvl, BVOp.int, BVOp.bvl, BVOp.bvl] :=
  hpt4_tree_word_iff (List.ofFn w) (List.length_ofFn)

/-- Explicit obstruction to performing two `bvl` contractions before the second cubic vertex
for `n = 4`: after one `int`, vertex `1` has only `2` free legs, so two consecutive `bvl` steps
force a disconnected external pair, a 1-loop tadpole, or a saturated 3-point component leaving
the 4th external leg isolated. -/
theorem admitsConnectedTreeContraction_four_not_int_bvl_bvl (op₄ op₅ : BVOp) :
    ¬ AdmitsConnectedTreeContraction 4 [BVOp.int, BVOp.bvl, BVOp.bvl, op₄, op₅] := by
  intro h
  have hmem := (hpt4_tree_word_iff _ rfl).mp h
  rcases hmem with h1 | h1 <;> simp at h1

end Papers.arxiv_2604_28114

end
