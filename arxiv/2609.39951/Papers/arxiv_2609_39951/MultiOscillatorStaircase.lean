module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Cieliebak, Urs Frauenfelder, "Spectral
   Numbers in Tate Rabinowitz Floer Homology", arXiv:2609.39951,
   https://arxiv.org/abs/2609.39951, DOI: https://doi.org/10.3842/SIGMA.2026.098. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39951.MultiOscillatorComplex

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Staircase Subcomplex, `U`-Coset Decomposition, and Proposition 6.2

This module formalizes the staircase subcomplex `(B_n, ∂^B)` inside `(C_n, ∂)` along the
staircase vectors `β^±_ν(ℓ)`, the `ZeroSumSubgroup m` (`U`)-coset product decompositions
`C_n ≃+ (U → B_n)` and `H_n ≃+ (U → H^B_n)`, the degree-`+2` shift isomorphism
`H^B_{2ν+1} ≃+ H^B_{2(ν+1)+1}`, and Proposition 6.2 (`torprop1`) establishing even-degree
vanishing `H_{2ν} = {0}` and odd-degree nontriviality `H_{2ν+1} ≠ {0}` (via exactness of
finite-positive-support chains and non-exactness of positively bounded infinite-positive-support
chains) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_39951.StaircaseChain`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.staircaseEmbed`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.staircaseBoundary`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.StaircaseHomology`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.chainDecompEquiv`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.homologyDecompEquiv`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.staircaseHomologyShift`:
  staircase subcomplex `(B_n, ∂^B)`, coset product decompositions `C_n ≃+ (U → B_n)` and
  `H_n ≃+ (U → H^B_n)`, and degree-shift equivalence `H^B_{2ν+1} ≃+ H^B_{2(ν+1)+1}`.
* `Papers.arxiv_2609_39951.HasFinitePosSupport`,
  `Papers.arxiv_2609_39951.HasInfinitePosSupport`,
  `Papers.arxiv_2609_39951.IsPositivelyBounded`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.ker_staircaseBoundary_even_eq_bot`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.mem_range_staircaseBoundary_of_hasFinitePos`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.notMem_range_staircaseBoundary_of_hasInfPos`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.instSubsingletonMultiHomologyEven`,
  `Papers.arxiv_2609_39951.MultiOscillatorSpectrum.instNontrivialMultiHomologyOdd`:
  homological vanishing in even degrees `H_{2ν} = {0}` and nonvanishing in odd degrees
  `H_{2ν+1} ≠ {0}` (Proposition 6.2).

## Source correspondence

* `rabquant16.tex`, Section 6 ("Several uncoupled harmonic
  oscillators", lines 941–1070: staircase subcomplex `B_*`, `U`-coset product decomposition,
  degree-shift isomorphism, and Proposition `\ref{torprop1}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_39951

/-! ### Staircase Subcomplex `(B_n, ∂^B)` and `U`-Coset Product Decompositions -/

/-- Degree-`n` staircase subcomplex chain group `B_n` represented by `ℤ → ℤ`. -/
abbrev StaircaseChain (_n : ℤ) : Type :=
  ℤ → ℤ

/-- Extensionality for `StaircaseChain n`. -/
@[ext]
theorem StaircaseChain.ext {n : ℤ} {ξ₁ ξ₂ : StaircaseChain n} (h : ∀ ℓ : ℤ, ξ₁ ℓ = ξ₂ ℓ) :
    ξ₁ = ξ₂ :=
  funext h

/-- Transport equivalence between `StaircaseChain n₁` and `StaircaseChain n₂` along `n₁ = n₂`. -/
def staircaseChainCast {n₁ n₂ : ℤ} (hn : n₁ = n₂) :
    StaircaseChain n₁ ≃+ StaircaseChain n₂ :=
  hn ▸ AddEquiv.refl (StaircaseChain n₁)

@[simp]
theorem staircaseChainCast_apply {n₁ n₂ : ℤ} (hn : n₁ = n₂)
    (ξ : StaircaseChain n₁) (ℓ : ℤ) :
    staircaseChainCast hn ξ ℓ = ξ ℓ := by
  subst hn
  rfl

namespace MultiOscillatorSpectrum

section StaircaseComplex

variable {m : ℕ} {ϖ : Fin m → ℝ} (S : MultiOscillatorSpectrum ϖ)

/-- Coset parameterization `(u, ℓ) ↦ k` in `Fin m → ℤ` in degree `n`: `betaMinus` when
`(n - (m - 1)) % 2 = 0` (`n = ν.twoMul`) and `betaPlus` otherwise (`n = ν.twoMul + 1`). -/
def degreeCosetEquiv (n : ℤ) : ZeroSumSubgroup m × ℤ ≃ (Fin m → ℤ) :=
  if (n - ((m : ℤ) - 1)) % 2 = 0 then
    S.betaMinusCosetEquiv (evenIndexOfDeg m n)
  else
    S.betaPlusCosetEquiv ⟨(n - (m : ℤ)) / 2⟩

lemma degreeCosetEquiv_twoMul (ν : ShiftedIndex m) :
    S.degreeCosetEquiv ν.twoMul = S.betaMinusCosetEquiv ν := by
  have hm : (ν.twoMul - ((m : ℤ) - 1)) % 2 = 0 := by rw [ShiftedIndex.twoMul_def]; omega
  rw [degreeCosetEquiv, ite_eq_left_iff.mpr fun h ↦ absurd hm h, evenIndexOfDeg_twoMul]

lemma degreeCosetEquiv_twoMul_add_one (ν : ShiftedIndex m) :
    S.degreeCosetEquiv (ν.twoMul + 1) = S.betaPlusCosetEquiv ν := by
  have hm : (ν.twoMul + 1 - ((m : ℤ) - 1)) % 2 ≠ 0 := by
    rw [ShiftedIndex.twoMul_def]; omega
  rw [degreeCosetEquiv, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
  congr 1; ext; rw [ShiftedIndex.twoMul_def]
  have h : 2 * ν.offset + (m : ℤ) - 1 + 1 - (m : ℤ) = ν.offset * 2 := by ring
  rw [h, Int.mul_ediv_cancel _ (by omega)]

/-- Staircase vector `β_n(ℓ) ∈ ℤ^m` at degree `n` (`β^-_ν(ℓ)` at `2ν`, `β^+_ν(ℓ)` at `2ν + 1`). -/
def staircaseVec (n ℓ : ℤ) : Fin m → ℤ :=
  S.degreeCosetEquiv n (0, ℓ)

lemma staircaseVec_twoMul (ν : ShiftedIndex m) (ℓ : ℤ) :
    S.staircaseVec ν.twoMul ℓ = S.betaMinus ν ℓ := by
  rw [staircaseVec, degreeCosetEquiv_twoMul, S.betaMinusCosetEquiv_apply]
  simp

lemma staircaseVec_twoMul_add_one (ν : ShiftedIndex m) (ℓ : ℤ) :
    S.staircaseVec (ν.twoMul + 1) ℓ = S.betaPlus ν ℓ := by
  rw [staircaseVec, degreeCosetEquiv_twoMul_add_one, S.betaPlusCosetEquiv_apply]
  simp

@[simp, grind =]
lemma zetaVec_staircaseVec (n ℓ : ℤ) : zetaVec (S.staircaseVec n ℓ) = ℓ := by
  rw [staircaseVec, degreeCosetEquiv]
  split_ifs
  · rw [S.betaMinusCosetEquiv_apply]; simp
  · rw [S.betaPlusCosetEquiv_apply]; simp

@[simp]
lemma degreeCosetEquiv_symm_snd (n : ℤ) (k : Fin m → ℤ) :
    ((S.degreeCosetEquiv n).symm k).2 = zetaVec k := by
  rw [degreeCosetEquiv]
  split_ifs <;> simp

/-- Decomposition `k = β_n(ζ_k) + u_k` in degree `n`. -/
lemma degreeCosetEquiv_add (n : ℤ) (u : ZeroSumSubgroup m) (ℓ : ℤ) :
    S.degreeCosetEquiv n (u, ℓ) = S.staircaseVec n ℓ + u.1 := by
  rw [staircaseVec, degreeCosetEquiv]
  split_ifs <;> simp

/-- **Coset chain-complex decomposition** `C_n ≃+ (ZeroSumSubgroup m → StaircaseChain n)`. -/
def chainDecompEquiv (n : ℤ) :
    MultiOscillatorChain m n ≃+ (ZeroSumSubgroup m → StaircaseChain n) where
  toFun ξ u ℓ := ξ (S.degreeCosetEquiv n (u, ℓ))
  invFun f k := f ((S.degreeCosetEquiv n).symm k).1 ((S.degreeCosetEquiv n).symm k).2
  left_inv ξ := funext fun k ↦ by
    have h := (S.degreeCosetEquiv n).apply_symm_apply k
    change ξ (S.degreeCosetEquiv n ((S.degreeCosetEquiv n).symm k)) = ξ k
    rw [h]
  right_inv f := funext fun u ↦ funext fun ℓ ↦ by simp
  map_add' _ _ := rfl

@[simp, grind =]
theorem chainDecompEquiv_apply (n : ℤ) (ξ : MultiOscillatorChain m n) (u : ZeroSumSubgroup m)
    (ℓ : ℤ) : S.chainDecompEquiv n ξ u ℓ = ξ (S.degreeCosetEquiv n (u, ℓ)) :=
  rfl

@[simp, grind =]
theorem chainDecompEquiv_symm_apply (n : ℤ) (f : ZeroSumSubgroup m → StaircaseChain n)
    (k : Fin m → ℤ) :
    (S.chainDecompEquiv n).symm f k =
      f ((S.degreeCosetEquiv n).symm k).1 ((S.degreeCosetEquiv n).symm k).2 :=
  rfl

/-- Splitting projection `C_n →+ B_n` onto the `u = 0` staircase component. -/
def staircaseProj (n : ℤ) : MultiOscillatorChain m n →+ StaircaseChain n where
  toFun ξ := S.chainDecompEquiv n ξ 0
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem staircaseProj_apply (n : ℤ) (ξ : MultiOscillatorChain m n) (ℓ : ℤ) :
    S.staircaseProj n ξ ℓ = ξ (S.staircaseVec n ℓ) :=
  rfl

/-- Canonical embedding `B_n →+ C_n` supported on the `u = 0` coset `β_n(ℓ)`. -/
def staircaseEmbed (n : ℤ) : StaircaseChain n →+ MultiOscillatorChain m n where
  toFun ξ := by
    classical
    exact (S.chainDecompEquiv n).symm (Pi.single 0 ξ)
  map_zero' := by classical simp
  map_add' ξ₁ ξ₂ := by classical simp [Pi.single_add]

theorem staircaseEmbed_apply (n : ℤ) (ξ : StaircaseChain n) (k : Fin m → ℤ) :
    S.staircaseEmbed n ξ k =
      if ((S.degreeCosetEquiv n).symm k).1 = 0 then ξ (zetaVec k) else 0 := by
  classical
  dsimp only [staircaseEmbed, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [chainDecompEquiv_symm_apply, S.degreeCosetEquiv_symm_snd, Pi.single_apply]
  split_ifs <;> rfl

@[simp]
theorem staircaseEmbed_apply_staircaseVec (n : ℤ) (ξ : StaircaseChain n) (ℓ : ℤ) :
    S.staircaseEmbed n ξ (S.staircaseVec n ℓ) = ξ ℓ := by
  rw [staircaseEmbed_apply, staircaseVec, Equiv.symm_apply_apply]
  change (if (0 : ZeroSumSubgroup m) = 0 then ξ (zetaVec (S.degreeCosetEquiv n (0, ℓ))) else 0) =
    ξ ℓ
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  exact congrArg ξ (S.zetaVec_staircaseVec n ℓ)

@[simp]
theorem staircaseProj_staircaseEmbed (n : ℤ) (ξ : StaircaseChain n) :
    S.staircaseProj n (S.staircaseEmbed n ξ) = ξ := by
  ext ℓ
  rw [staircaseProj_apply, staircaseEmbed_apply_staircaseVec]

theorem staircaseEmbed_injective (n : ℤ) : Function.Injective (S.staircaseEmbed n) :=
  Function.LeftInverse.injective (S.staircaseProj_staircaseEmbed n)

/-- Subgroup `B_n ⊂ C_n` as the range of `S.staircaseEmbed n`. -/
def StaircaseSubgroup (n : ℤ) : AddSubgroup (MultiOscillatorChain m n) :=
  (S.staircaseEmbed n).range

/-- Restricted boundary operator `∂^B : B_n →+ B_{n - 1}` on `StaircaseChain n`:
when `n = ν.twoMul`, `(∂^B ξ) ℓ = ξ ℓ + S.mult (ν.shift (-ℓ - 1)) * ξ (ℓ + 1)`;
otherwise `∂^B = 0`. -/
def staircaseBoundary (n : ℤ) : StaircaseChain n →+ StaircaseChain (n - 1) where
  toFun ξ :=
    if (n - ((m : ℤ) - 1)) % 2 = 0 then
      let ν : ShiftedIndex m := evenIndexOfDeg m n
      fun ℓ ↦ ξ ℓ + S.mult (ν.shift (-ℓ - 1)) * ξ (ℓ + 1)
    else
      0
  map_zero' := by
    split_ifs
    · ext ℓ; simp
    · rfl
  map_add' ξ₁ ξ₂ := by
    split_ifs
    · ext ℓ; simp only [Pi.add_apply]; ring
    · simp

theorem staircaseBoundary_def (n : ℤ) (ξ : StaircaseChain n) :
    S.staircaseBoundary n ξ =
      if (n - ((m : ℤ) - 1)) % 2 = 0 then
        let ν : ShiftedIndex m := evenIndexOfDeg m n
        fun ℓ ↦ ξ ℓ + S.mult (ν.shift (-ℓ - 1)) * ξ (ℓ + 1)
      else
        0 :=
  rfl

@[simp, grind =]
theorem staircaseBoundary_twoMul_apply (ν : ShiftedIndex m) (ξ : StaircaseChain ν.twoMul)
    (ℓ : ℤ) :
    S.staircaseBoundary ν.twoMul ξ ℓ =
      ξ ℓ + S.mult (ν.shift (-ℓ - 1)) * ξ (ℓ + 1) := by
  have hm : (ν.twoMul - ((m : ℤ) - 1)) % 2 = 0 := by rw [ShiftedIndex.twoMul_def]; omega
  rw [staircaseBoundary_def, ite_eq_left_iff.mpr fun h ↦ absurd hm h, evenIndexOfDeg_twoMul]

theorem staircaseBoundary_of_mod_ne_zero {n : ℤ} (hn : (n - ((m : ℤ) - 1)) % 2 ≠ 0) :
    S.staircaseBoundary n = 0 := by
  ext ξ ℓ
  rw [staircaseBoundary_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
  rfl

@[simp]
theorem staircaseBoundary_twoMul_add_one (ν : ShiftedIndex m) :
    S.staircaseBoundary (ν.twoMul + 1) = 0 :=
  S.staircaseBoundary_of_mod_ne_zero (by rw [ShiftedIndex.twoMul_def]; omega)

@[simp]
theorem staircaseBoundary_twoMul_sub_one (ν : ShiftedIndex m) :
    S.staircaseBoundary (ν.twoMul - 1) = 0 :=
  S.staircaseBoundary_of_mod_ne_zero (by rw [ShiftedIndex.twoMul_def]; omega)

@[simp]
theorem staircaseBoundary_comp_staircaseBoundary (n : ℤ) :
    (S.staircaseBoundary (n - 1)).comp (S.staircaseBoundary n) = 0 := by
  by_cases hn : (n - ((m : ℤ) - 1)) % 2 = 0
  · rw [S.staircaseBoundary_of_mod_ne_zero (n := n - 1) (by omega), AddMonoidHom.zero_comp]
  · rw [S.staircaseBoundary_of_mod_ne_zero hn, AddMonoidHom.comp_zero]

@[simp]
theorem staircaseBoundary_staircaseBoundary (n : ℤ) (ξ : StaircaseChain n) :
    S.staircaseBoundary (n - 1) (S.staircaseBoundary n ξ) = 0 :=
  DFunLike.congr_fun (S.staircaseBoundary_comp_staircaseBoundary n) ξ

private lemma degreeCosetEquiv_step_twoMul (ν : ShiftedIndex m) (u : ZeroSumSubgroup m) (ℓ : ℤ) :
    S.degreeCosetEquiv ν.twoMul (u, ℓ) + S.basisMap (ν.shift (-ℓ - 1)) =
      S.degreeCosetEquiv ν.twoMul (u, ℓ + 1) ∧
    S.degreeCosetEquiv (ν.twoMul - 1) (u, ℓ) + S.basisMap (ν.shift (-ℓ - 1)) =
      S.degreeCosetEquiv ν.twoMul (u, ℓ + 1) := by
  have h1 : S.betaMinus ν ℓ + S.basisMap (ν.shift (-ℓ - 1)) = S.betaMinus ν (ℓ + 1) := by
    rw [S.betaMinus_def, S.betaMinus_def]
    have hp := S.betaPlus_add_one (ν.shift (-1)) ℓ
    rw [ShiftedIndex.shift_shift] at hp
    have hidx : (-1 : ℤ) + (-ℓ) = -ℓ - 1 := by omega
    rw [hidx] at hp
    exact hp.symm
  have h2 : ν.twoMul - 1 = (ν.shift (-1)).twoMul + 1 := by
    rw [ShiftedIndex.twoMul_shift]; omega
  have h3 : S.degreeCosetEquiv (ν.twoMul - 1) (u, ℓ) =
      S.degreeCosetEquiv ν.twoMul (u, ℓ) := by
    rw [h2, degreeCosetEquiv_twoMul_add_one, degreeCosetEquiv_twoMul,
      S.betaPlusCosetEquiv_apply, S.betaMinusCosetEquiv_apply, S.betaMinus_def]
  rw [h3, degreeCosetEquiv_twoMul, S.betaMinusCosetEquiv_apply, S.betaMinusCosetEquiv_apply]
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [← h1]
    abel
  · dsimp only
    rw [← h1]
    abel

/-- **Coset decomposition intertwines `∂` with coordinatewise `∂^B`**:
`chainDecompEquiv (n - 1) (∂ ξ) u = ∂^B (chainDecompEquiv n ξ u)`. -/
theorem chainDecompEquiv_multiBoundary (n : ℤ) (ξ : MultiOscillatorChain m n)
    (u : ZeroSumSubgroup m) :
    S.chainDecompEquiv (n - 1) (S.multiBoundary n ξ) u =
      S.staircaseBoundary n (S.chainDecompEquiv n ξ u) := by
  ext ℓ
  by_cases hn : (n - ((m : ℤ) - 1)) % 2 = 0
  · obtain ⟨ν, hν⟩ := (ShiftedIndex.exists_twoMul_iff_mod n).mpr hn
    subst hν
    rw [chainDecompEquiv_apply, multiBoundary_twoMul_apply, staircaseBoundary_twoMul_apply,
      chainDecompEquiv_apply]
    have hstep := S.degreeCosetEquiv_step_twoMul ν u ℓ
    have h2 : ν.twoMul - 1 = (ν.shift (-1)).twoMul + 1 := by
      rw [ShiftedIndex.twoMul_shift]; omega
    have hζ : zetaVec (S.degreeCosetEquiv (ν.twoMul - 1) (u, ℓ)) = ℓ := by
      rw [h2, degreeCosetEquiv_twoMul_add_one, S.betaPlusCosetEquiv_apply, map_add,
        S.zetaVec_betaPlus, mem_zeroSumSubgroup_iff.mp u.2, add_zero]
    have hcos_eq : S.degreeCosetEquiv (ν.twoMul - 1) (u, ℓ) =
        S.degreeCosetEquiv ν.twoMul (u, ℓ) := by
      rw [h2, degreeCosetEquiv_twoMul_add_one, degreeCosetEquiv_twoMul,
        S.betaPlusCosetEquiv_apply, S.betaMinusCosetEquiv_apply, S.betaMinus_def]
    rw [hζ, hstep.2, hcos_eq]
    rfl
  · rw [S.multiBoundary_of_mod_ne_zero hn, S.staircaseBoundary_of_mod_ne_zero hn]
    rfl

/-- **Subcomplex invariance `∂(B_n) ⊆ B_{n - 1}`**: `∂ ∘ staircaseEmbed n =
staircaseEmbed (n - 1) ∘ ∂^B`. -/
theorem multiBoundary_staircaseEmbed (n : ℤ) (ξ : StaircaseChain n) :
    S.multiBoundary n (S.staircaseEmbed n ξ) =
      S.staircaseEmbed (n - 1) (S.staircaseBoundary n ξ) := by
  classical
  apply (S.chainDecompEquiv (n - 1)).injective
  ext u ℓ
  have h1 := congrFun (S.chainDecompEquiv_multiBoundary n (S.staircaseEmbed n ξ) u) ℓ
  have hleft : S.chainDecompEquiv n (S.staircaseEmbed n ξ) u =
      if u = 0 then ξ else 0 := by
    dsimp only [staircaseEmbed, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [AddEquiv.apply_symm_apply]
    simp [Pi.single_apply]
  have hright : S.chainDecompEquiv (n - 1) (S.staircaseEmbed (n - 1) (S.staircaseBoundary n ξ)) u =
      if u = 0 then S.staircaseBoundary n ξ else 0 := by
    dsimp only [staircaseEmbed, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [AddEquiv.apply_symm_apply]
    simp [Pi.single_apply]
  rw [h1, hleft, hright]
  by_cases hu0 : u = 0
  · subst hu0; simp
  · simp [hu0]

/-- Projection compatibility `∂^B ∘ staircaseProj n = staircaseProj (n - 1) ∘ ∂`. -/
theorem staircaseProj_multiBoundary (n : ℤ) (ξ : MultiOscillatorChain m n) :
    S.staircaseProj (n - 1) (S.multiBoundary n ξ) =
      S.staircaseBoundary n (S.staircaseProj n ξ) :=
  S.chainDecompEquiv_multiBoundary n ξ 0

/-- Staircase cycles subgroup `ker ∂^B_n ≤ StaircaseChain n`. -/
def StaircaseCycles (n : ℤ) : AddSubgroup (StaircaseChain n) :=
  (S.staircaseBoundary n).ker

/-- Staircase boundaries subgroup `(im ∂^B_{n+1}) ≤ StaircaseCycles n`. -/
def StaircaseBoundaries (n : ℤ) : AddSubgroup (S.StaircaseCycles n) :=
  ((S.staircaseBoundary (n + 1)).range).comap (S.StaircaseCycles n).subtype

/-- **Staircase subcomplex homology** `H^B_n = ker ∂^B_n / im ∂^B_{n+1}`. -/
abbrev StaircaseHomology (n : ℤ) : Type :=
  S.StaircaseCycles n ⧸ S.StaircaseBoundaries n

/-- Quotient map `[ξ] ∈ H^B_n` from a staircase cycle `ξ : S.StaircaseCycles n`. -/
def staircaseHomologyMk (n : ℤ) : S.StaircaseCycles n →+ S.StaircaseHomology n :=
  QuotientAddGroup.mk' (S.StaircaseBoundaries n)

theorem staircaseHomologyMk_surjective (n : ℤ) :
    Function.Surjective (S.staircaseHomologyMk n) :=
  QuotientAddGroup.mk'_surjective (S.StaircaseBoundaries n)

@[simp]
theorem staircaseHomologyMk_eq_zero_iff (n : ℤ) (ξ : S.StaircaseCycles n) :
    S.staircaseHomologyMk n ξ = 0 ↔ ξ.1 ∈ (S.staircaseBoundary (n + 1)).range :=
  QuotientAddGroup.eq_zero_iff ξ

theorem staircaseHomologyMk_eq_iff (n : ℤ) (ξ₁ ξ₂ : S.StaircaseCycles n) :
    S.staircaseHomologyMk n ξ₁ = S.staircaseHomologyMk n ξ₂ ↔
      ξ₁.1 - ξ₂.1 ∈ (S.staircaseBoundary (n + 1)).range := by
  rw [← sub_eq_zero, ← map_sub, S.staircaseHomologyMk_eq_zero_iff, AddSubgroup.coe_sub]

/-- Every chain in `StaircaseChain (ν.twoMul + 1)` is a staircase cycle. -/
def staircaseOddCycleOfChain (ν : ShiftedIndex m) :
    StaircaseChain (ν.twoMul + 1) ≃+ S.StaircaseCycles (ν.twoMul + 1) where
  toFun ξ := ⟨ξ, by
    change S.staircaseBoundary (ν.twoMul + 1) ξ = 0
    rw [S.staircaseBoundary_twoMul_add_one]
    rfl⟩
  invFun ξ := ξ.1
  left_inv _ := rfl
  right_inv ξ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

@[simp]
theorem coe_staircaseOddCycleOfChain (ν : ShiftedIndex m) (ξ : StaircaseChain (ν.twoMul + 1)) :
    (S.staircaseOddCycleOfChain ν ξ).1 = ξ :=
  rfl

/-- Transport isomorphism on `StaircaseHomology` along a degree equality `n₁ = n₂`. -/
def staircaseHomologyCast {n₁ n₂ : ℤ} (hn : n₁ = n₂) :
    S.StaircaseHomology n₁ ≃+ S.StaircaseHomology n₂ :=
  hn ▸ AddEquiv.refl (S.StaircaseHomology n₁)

@[simp]
theorem staircaseHomologyCast_refl (n : ℤ) :
    S.staircaseHomologyCast (rfl : n = n) = AddEquiv.refl (S.StaircaseHomology n) :=
  rfl

/-- Coset decomposition of cycles `ker ∂_n ≃+ (U → ker ∂^B_n)`. -/
def cyclesDecompEquiv (n : ℤ) :
    S.MultiCycles n ≃+ (ZeroSumSubgroup m → S.StaircaseCycles n) where
  toFun ξ u := ⟨S.chainDecompEquiv n ξ.1 u, by
    change S.staircaseBoundary n (S.chainDecompEquiv n ξ.1 u) = 0
    rw [← S.chainDecompEquiv_multiBoundary]
    have hξ : S.multiBoundary n ξ.1 = 0 := ξ.2
    rw [hξ, map_zero]
    rfl⟩
  invFun f := ⟨(S.chainDecompEquiv n).symm (fun u ↦ (f u).1), by
    change S.multiBoundary n ((S.chainDecompEquiv n).symm (fun u ↦ (f u).1)) = 0
    apply (S.chainDecompEquiv (n - 1)).injective
    ext u ℓ
    rw [S.chainDecompEquiv_multiBoundary, (S.chainDecompEquiv n).apply_symm_apply]
    have hfu : S.staircaseBoundary n (f u).1 = 0 := (f u).2
    rw [hfu]
    rfl⟩
  left_inv ξ := Subtype.ext ((S.chainDecompEquiv n).symm_apply_apply ξ.1)
  right_inv f := funext fun u ↦ Subtype.ext (by
    change S.chainDecompEquiv n ((S.chainDecompEquiv n).symm (fun v ↦ (f v).1)) u = (f u).1
    rw [(S.chainDecompEquiv n).apply_symm_apply])
  map_add' _ _ := rfl

lemma mem_boundaries_iff_pi (n : ℤ) (ξ : S.MultiCycles n) :
    ξ ∈ S.MultiBoundaries n ↔
      ∀ u : ZeroSumSubgroup m, S.cyclesDecompEquiv n ξ u ∈ S.StaircaseBoundaries n := by
  change ξ.1 ∈ (S.multiBoundary (n + 1)).range ↔
    ∀ u : ZeroSumSubgroup m, (S.cyclesDecompEquiv n ξ u).1 ∈ (S.staircaseBoundary (n + 1)).range
  have hcast : ∀ (a b : ℤ) (hab : a = b) (η : MultiOscillatorChain m a)
      (u : ZeroSumSubgroup m) (ℓ : ℤ),
      S.chainDecompEquiv b (hab ▸ η : MultiOscillatorChain m b) u ℓ =
        S.chainDecompEquiv a η u ℓ := by
    rintro a _ rfl _ _ _; rfl
  have hdeg : n + 1 - 1 = n := by omega
  constructor
  · rintro ⟨ζ, hζ⟩ u
    refine ⟨S.chainDecompEquiv (n + 1) ζ u, ?_⟩
    ext ℓ
    have hℓ := congrFun (S.chainDecompEquiv_multiBoundary (n + 1) ζ u) ℓ
    change S.staircaseBoundary (n + 1) (S.chainDecompEquiv (n + 1) ζ u) ℓ =
      S.chainDecompEquiv n ξ.1 u ℓ
    rw [← hℓ, ← hcast (n + 1 - 1) n hdeg]
    have heq : (hdeg ▸ S.multiBoundary (n + 1) ζ : MultiOscillatorChain m n) = ξ.1 := by
      rw [← hζ]
      ext k
      have hk : ∀ (a b : ℤ) (hab : a = b) (η : MultiOscillatorChain m a),
          (hab ▸ η : MultiOscillatorChain m b) k = η k := by rintro a _ rfl _; rfl
      exact hk _ _ hdeg _
    rw [heq]
  · intro hall
    choose ζ hζ using hall
    refine ⟨(S.chainDecompEquiv (n + 1)).symm ζ, ?_⟩
    apply (S.chainDecompEquiv n).injective
    ext u ℓ
    have h := congrFun (S.chainDecompEquiv_multiBoundary (n + 1)
      ((S.chainDecompEquiv (n + 1)).symm ζ) u) ℓ
    rw [(S.chainDecompEquiv (n + 1)).apply_symm_apply] at h
    have hbd_eq' : S.chainDecompEquiv n
        (hdeg ▸ S.multiBoundary (n + 1) ((S.chainDecompEquiv (n + 1)).symm ζ)) u ℓ =
        S.chainDecompEquiv (n + 1 - 1)
        (S.multiBoundary (n + 1) ((S.chainDecompEquiv (n + 1)).symm ζ)) u ℓ :=
      hcast _ _ hdeg _ _ _
    have htr : (hdeg ▸ S.multiBoundary (n + 1) ((S.chainDecompEquiv (n + 1)).symm ζ) :
        MultiOscillatorChain m n) =
        S.multiBoundary (n + 1) ((S.chainDecompEquiv (n + 1)).symm ζ) := by
      ext k
      have hk : ∀ (a b : ℤ) (hab : a = b) (η : MultiOscillatorChain m a),
          (hab ▸ η : MultiOscillatorChain m b) k = η k := by rintro a _ rfl _; rfl
      exact hk _ _ hdeg _
    change S.chainDecompEquiv n
        (S.multiBoundary (n + 1) ((S.chainDecompEquiv (n + 1)).symm ζ)) u ℓ =
      S.chainDecompEquiv n ξ.1 u ℓ
    rw [← htr, hbd_eq', h]
    exact congrFun (hζ u) ℓ

/-- Product projection `H_n →+ (U → H^B_n)`. -/
def homologyDecompToFun (n : ℤ) :
    S.MultiHomology n →+ (ZeroSumSubgroup m → S.StaircaseHomology n) :=
  AddMonoidHom.pi fun u ↦
    QuotientAddGroup.map (S.MultiBoundaries n) (S.StaircaseBoundaries n)
      ((Pi.evalAddMonoidHom (fun _ : ZeroSumSubgroup m ↦ S.StaircaseCycles n) u).comp
        (S.cyclesDecompEquiv n).toAddMonoidHom)
      fun _ h ↦ (S.mem_boundaries_iff_pi n _).mp h u

/-- Inverse section `(U → H^B_n) →+ H_n`. -/
def homologyDecompInvFun (n : ℤ) :
    (ZeroSumSubgroup m → S.StaircaseHomology n) →+ S.MultiHomology n where
  toFun f := by
    classical
    let rep : ZeroSumSubgroup m → S.StaircaseCycles n :=
      fun u ↦ Classical.choose (S.staircaseHomologyMk_surjective n (f u))
    exact S.multiHomologyMk n ((S.cyclesDecompEquiv n).symm rep)
  map_zero' := by
    classical
    rw [S.multiHomologyMk_eq_zero_iff]
    have hmem : (S.cyclesDecompEquiv n).symm (fun _ ↦
        Classical.choose (S.staircaseHomologyMk_surjective n (0 : S.StaircaseHomology n))) ∈
        S.MultiBoundaries n := by
      rw [S.mem_boundaries_iff_pi]
      intro u
      rw [(S.cyclesDecompEquiv n).apply_symm_apply]
      rw [← QuotientAddGroup.eq_zero_iff]
      exact Classical.choose_spec (S.staircaseHomologyMk_surjective n 0)
    exact hmem
  map_add' f₁ f₂ := by
    classical
    rw [← sub_eq_zero]
    let rSum : S.MultiCycles n := (S.cyclesDecompEquiv n).symm
      (fun u ↦ Classical.choose (S.staircaseHomologyMk_surjective n ((f₁ + f₂) u)))
    let r1 : S.MultiCycles n := (S.cyclesDecompEquiv n).symm
      (fun u ↦ Classical.choose (S.staircaseHomologyMk_surjective n (f₁ u)))
    let r2 : S.MultiCycles n := (S.cyclesDecompEquiv n).symm
      (fun u ↦ Classical.choose (S.staircaseHomologyMk_surjective n (f₂ u)))
    change S.multiHomologyMk n rSum - (S.multiHomologyMk n r1 + S.multiHomologyMk n r2) = 0
    rw [← map_add, ← map_sub, S.multiHomologyMk_eq_zero_iff]
    have hmem : rSum - (r1 + r2) ∈ S.MultiBoundaries n := by
      rw [S.mem_boundaries_iff_pi]
      intro u
      simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, rSum, r1, r2,
        (S.cyclesDecompEquiv n).apply_symm_apply]
      rw [← QuotientAddGroup.eq_zero_iff]
      change S.staircaseHomologyMk n _ = 0
      rw [map_sub, map_add,
        Classical.choose_spec (S.staircaseHomologyMk_surjective n ((f₁ + f₂) u)),
        Classical.choose_spec (S.staircaseHomologyMk_surjective n (f₁ u)),
        Classical.choose_spec (S.staircaseHomologyMk_surjective n (f₂ u)), Pi.add_apply, sub_self]
    exact hmem

/-- **Homological product decomposition** `H_n ≃+ (U → H^B_n)`: every homology class in `H_n`
is uniquely represented by a `ZeroSumSubgroup m`-indexed family of classes in `H^B_n`. -/
def homologyDecompEquiv (n : ℤ) :
    S.MultiHomology n ≃+ (ZeroSumSubgroup m → S.StaircaseHomology n) where
  toFun := S.homologyDecompToFun n
  invFun := S.homologyDecompInvFun n
  left_inv α := by
    obtain ⟨ξ, rfl⟩ := S.multiHomologyMk_surjective n α
    dsimp only [homologyDecompInvFun, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [S.multiHomologyMk_eq_iff]
    have hmem : (S.cyclesDecompEquiv n).symm (fun u ↦ Classical.choose
        (S.staircaseHomologyMk_surjective n
          (S.homologyDecompToFun n (S.multiHomologyMk n ξ) u))) - ξ ∈
        S.MultiBoundaries n := by
      rw [S.mem_boundaries_iff_pi]
      intro u
      simp only [map_sub, Pi.sub_apply, (S.cyclesDecompEquiv n).apply_symm_apply]
      rw [← QuotientAddGroup.eq_zero_iff]
      change S.staircaseHomologyMk n _ = 0
      rw [map_sub, Classical.choose_spec (S.staircaseHomologyMk_surjective n _)]
      change S.staircaseHomologyMk n (S.cyclesDecompEquiv n ξ u) -
        S.staircaseHomologyMk n (S.cyclesDecompEquiv n ξ u) = 0
      exact sub_self _
    exact hmem
  right_inv f := by
    ext u
    dsimp only [homologyDecompToFun, homologyDecompInvFun, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    change S.staircaseHomologyMk n
      (S.cyclesDecompEquiv n ((S.cyclesDecompEquiv n).symm _) u) = f u
    rw [(S.cyclesDecompEquiv n).apply_symm_apply]
    exact Classical.choose_spec (S.staircaseHomologyMk_surjective n (f u))
  map_add' := map_add _

@[simp]
theorem homologyDecompEquiv_mk (n : ℤ) (ξ : S.MultiCycles n) (u : ZeroSumSubgroup m) :
    S.homologyDecompEquiv n (S.multiHomologyMk n ξ) u =
      S.staircaseHomologyMk n (S.cyclesDecompEquiv n ξ u) :=
  rfl

/-- Split-injective embedding `H^B_n →+ H_n` induced by `B_n ↪ C_n`. -/
def staircaseHomologyEmbed (n : ℤ) : S.StaircaseHomology n →+ S.MultiHomology n :=
  QuotientAddGroup.map (S.StaircaseBoundaries n) (S.MultiBoundaries n)
    { toFun ξ := ⟨S.staircaseEmbed n ξ.1, by
        change S.multiBoundary n (S.staircaseEmbed n ξ.1) = 0
        have hξ : S.staircaseBoundary n ξ.1 = 0 := ξ.2
        rw [S.multiBoundary_staircaseEmbed, hξ, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' _ _ := Subtype.ext (map_add _ _ _) }
    (fun ξ ⟨ζ, hζ⟩ ↦ ⟨S.staircaseEmbed (n + 1) ζ, by
      have hdeg : n + 1 - 1 = n := by omega
      have hcast : ∀ (a b : ℤ) (hab : a = b) (η : MultiOscillatorChain m a),
          (hab ▸ η : MultiOscillatorChain m b) = η := by
        rintro a _ rfl _; rfl
      have hs : S.multiBoundary (n + 1) (S.staircaseEmbed (n + 1) ζ) = S.staircaseEmbed n ξ.1 := by
        rw [S.multiBoundary_staircaseEmbed]
        have heq : S.staircaseEmbed (n + 1 - 1) (S.staircaseBoundary (n + 1) ζ) =
            S.staircaseEmbed n ξ.1 := by
          have hst : ∀ (a b : ℤ) (hab : a = b) (η : StaircaseChain a) (k : Fin m → ℤ),
              S.staircaseEmbed b (hab ▸ η) k = S.staircaseEmbed a η k := by
            rintro a _ rfl _ _; rfl
          ext k
          rw [← hst (n + 1 - 1) n hdeg (S.staircaseBoundary (n + 1) ζ) k]
          have heq2 : (hdeg ▸ S.staircaseBoundary (n + 1) ζ : StaircaseChain n) = ξ.1 := by
            rw [hζ]
            ext ℓ
            have hl : ∀ (a b : ℤ) (hab : a = b) (η : StaircaseChain a),
                (hab ▸ η : StaircaseChain b) ℓ = η ℓ := by rintro a _ rfl _; rfl
            exact hl _ _ hdeg _
          rw [heq2]
        exact heq
      exact hs⟩)

@[simp]
theorem staircaseHomologyEmbed_mk (n : ℤ) (ξ : S.StaircaseCycles n) :
    S.staircaseHomologyEmbed n (S.staircaseHomologyMk n ξ) =
      S.multiHomologyMk n ⟨S.staircaseEmbed n ξ.1, by
        change S.multiBoundary n (S.staircaseEmbed n ξ.1) = 0
        have hξ : S.staircaseBoundary n ξ.1 = 0 := ξ.2
        rw [S.multiBoundary_staircaseEmbed, hξ, map_zero]⟩ :=
  rfl

/-- Splitting projection `H_n →+ H^B_n` induced by `staircaseProj`. -/
def staircaseHomologyProj (n : ℤ) : S.MultiHomology n →+ S.StaircaseHomology n :=
  (Pi.evalAddMonoidHom (fun _ : ZeroSumSubgroup m ↦ S.StaircaseHomology n) 0).comp
    (S.homologyDecompEquiv n).toAddMonoidHom

@[simp]
theorem staircaseHomologyProj_staircaseHomologyEmbed (n : ℤ) (α : S.StaircaseHomology n) :
    S.staircaseHomologyProj n (S.staircaseHomologyEmbed n α) = α := by
  obtain ⟨ξ, rfl⟩ := S.staircaseHomologyMk_surjective n α
  rw [staircaseHomologyEmbed_mk, staircaseHomologyProj, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom]
  change S.homologyDecompEquiv n (S.multiHomologyMk n ⟨S.staircaseEmbed n ξ.1, _⟩) 0 =
    S.staircaseHomologyMk n ξ
  rw [S.homologyDecompEquiv_mk]
  refine congrArg (S.staircaseHomologyMk n) (Subtype.ext ?_)
  change S.chainDecompEquiv n (S.staircaseEmbed n ξ.1) 0 = ξ.1
  exact S.staircaseProj_staircaseEmbed n ξ.1

theorem staircaseHomologyEmbed_injective (n : ℤ) :
    Function.Injective (S.staircaseHomologyEmbed n) :=
  Function.LeftInverse.injective (S.staircaseHomologyProj_staircaseHomologyEmbed n)

@[simp]
theorem staircaseHomologyEmbed_eq_zero_iff (n : ℤ) (α : S.StaircaseHomology n) :
    S.staircaseHomologyEmbed n α = 0 ↔ α = 0 :=
  map_eq_zero_iff (S.staircaseHomologyEmbed n) (S.staircaseHomologyEmbed_injective n)

@[simp]
theorem homologyDecompEquiv_staircaseHomologyEmbed (n : ℤ) (α : S.StaircaseHomology n)
    (u : ZeroSumSubgroup m) :
    S.homologyDecompEquiv n (S.staircaseHomologyEmbed n α) u = if u = 0 then α else 0 := by
  obtain ⟨ξ, rfl⟩ := S.staircaseHomologyMk_surjective n α
  rw [staircaseHomologyEmbed_mk, homologyDecompEquiv_mk]
  by_cases hu : u = 0
  · subst hu
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    refine congrArg (S.staircaseHomologyMk n) (Subtype.ext ?_)
    exact S.staircaseProj_staircaseEmbed n ξ.1
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu, staircaseHomologyMk_eq_zero_iff]
    refine ⟨0, ?_⟩
    rw [map_zero]
    ext ℓ
    change 0 = S.chainDecompEquiv n (S.staircaseEmbed n ξ.1) u ℓ
    rw [chainDecompEquiv_apply, staircaseEmbed_apply]
    have hsymm : ((S.degreeCosetEquiv n).symm (S.degreeCosetEquiv n (u, ℓ))).1 = u := by
      rw [Equiv.symm_apply_apply]
    rw [hsymm, ite_eq_right_iff.mpr fun h ↦ absurd h hu]

/-- Degree-`+2` chain shift on the odd staircase subcomplex `B_{2ν+1} ≃+ B_{2(ν+1)+1}`, induced
by `ξ ↦ (ℓ ↦ ξ (ℓ - 1))` (using `β^+_{ν + 1}(ℓ + 1) = β^+_ν(ℓ) + ε(ν + 1)`). -/
def staircaseChainShift (ν : ShiftedIndex m) :
    StaircaseChain (ν.twoMul + 1) ≃+ StaircaseChain ((ν.shift 1).twoMul + 1) where
  toFun ξ ℓ := ξ (ℓ - 1)
  invFun ξ ℓ := ξ (ℓ + 1)
  left_inv ξ := funext fun ℓ ↦ by simp
  right_inv ξ := funext fun ℓ ↦ by simp
  map_add' _ _ := rfl

@[simp, grind =]
theorem staircaseChainShift_apply {ν : ShiftedIndex m} (ξ : StaircaseChain (ν.twoMul + 1))
    (ℓ : ℤ) : staircaseChainShift ν ξ ℓ = ξ (ℓ - 1) :=
  rfl

/-- Compatibility of `multiShiftChainSingle (S.coordIdx (ν.shift 1))` with
`staircaseChainShift ν` along `staircaseEmbed`. -/
theorem multiShiftChainSingle_staircaseEmbed (ν : ShiftedIndex m)
    (ξ : StaircaseChain (ν.twoMul + 1)) :
    multiShiftChainSingle (S.coordIdx (ν.shift 1)) (ν.twoMul + 1)
        (S.staircaseEmbed (ν.twoMul + 1) ξ) =
      multiChainCast (by rw [ShiftedIndex.twoMul_shift]; omega)
        (S.staircaseEmbed ((ν.shift 1).twoMul + 1) (staircaseChainShift ν ξ)) := by
  ext k
  rw [multiChainCast_apply, multiShiftChainSingle_apply, staircaseEmbed_apply,
    staircaseEmbed_apply]
  have heq1 : S.degreeCosetEquiv (ν.twoMul + 1) = S.betaPlusCosetEquiv ν :=
    S.degreeCosetEquiv_twoMul_add_one ν
  have heq2 : S.degreeCosetEquiv ((ν.shift 1).twoMul + 1) =
      S.betaPlusCosetEquiv (ν.shift 1) := S.degreeCosetEquiv_twoMul_add_one (ν.shift 1)
  rw [heq1, heq2]
  simp only [map_sub, zetaVec_stdBasisInt]
  have hfst1 : ((S.betaPlusCosetEquiv ν).symm
      (k - stdBasisInt m (S.coordIdx (ν.shift 1)))).1.1 =
      k - stdBasisInt m (S.coordIdx (ν.shift 1)) - S.betaPlus ν (zetaVec k - 1) := by
    have h := S.betaPlusCosetEquiv_symm_fst_coe ν (k - stdBasisInt m (S.coordIdx (ν.shift 1)))
    have hz : zetaVec (k - stdBasisInt m (S.coordIdx (ν.shift 1))) = zetaVec k - 1 := by
      rw [map_sub, zetaVec_stdBasisInt]
    rwa [hz] at h
  have hfst2 : ((S.betaPlusCosetEquiv (ν.shift 1)).symm k).1.1 =
      k - S.betaPlus (ν.shift 1) (zetaVec k) :=
    S.betaPlusCosetEquiv_symm_fst_coe (ν.shift 1) k
  have hβ := S.betaPlus_shift_one_add_one ν (zetaVec k - 1)
  rw [sub_add_cancel, S.basisMap_def] at hβ
  have hdiff : ((S.betaPlusCosetEquiv ν).symm
      (k - stdBasisInt m (S.coordIdx (ν.shift 1)))).1.1 =
      ((S.betaPlusCosetEquiv (ν.shift 1)).symm k).1.1 := by
    rw [hfst1, hfst2, hβ]; abel
  have hsub : ((S.betaPlusCosetEquiv ν).symm
      (k - stdBasisInt m (S.coordIdx (ν.shift 1)))).1 = 0 ↔
      ((S.betaPlusCosetEquiv (ν.shift 1)).symm k).1 = 0 := by
    simp only [Subtype.ext_iff, ZeroMemClass.coe_zero, hdiff]
  by_cases ha : ((S.betaPlusCosetEquiv ν).symm
      (k - stdBasisInt m (S.coordIdx (ν.shift 1)))).1 = 0
  · have hb : ((S.betaPlusCosetEquiv (ν.shift 1)).symm k).1 = 0 := hsub.mp ha
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, ite_eq_left_iff.mpr fun h ↦ absurd hb h,
      staircaseChainShift_apply]
  · have hb : ((S.betaPlusCosetEquiv (ν.shift 1)).symm k).1 ≠ 0 := mt hsub.mpr ha
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, ite_eq_right_iff.mpr fun h ↦ absurd h hb]

private lemma staircaseBoundary_twoMul_add_one_add_one_apply (ν : ShiftedIndex m)
    (ζ : StaircaseChain ((ν.twoMul + 1) + 1)) (ℓ : ℤ) :
    S.staircaseBoundary ((ν.twoMul + 1) + 1) ζ ℓ =
      ζ ℓ + S.mult ((ν.shift 1).shift (-ℓ - 1)) * ζ (ℓ + 1) := by
  have hm : (((ν.twoMul + 1) + 1) - ((m : ℤ) - 1)) % 2 = 0 := by
    rw [ShiftedIndex.twoMul_def]; omega
  rw [staircaseBoundary_def, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  have hev : evenIndexOfDeg m ((ν.twoMul + 1) + 1) = ν.shift 1 := by
    have hdeg : (ν.twoMul + 1) + 1 = (ν.shift 1).twoMul := by
      rw [ShiftedIndex.twoMul_shift]; omega
    rw [hdeg, evenIndexOfDeg_twoMul]
  rw [hev]

/-- Boundary compatibility of `staircaseChainShift ν` on boundaries `∂^B_{2ν+2}`. -/
theorem staircaseChainShift_mem_boundaries (ν : ShiftedIndex m)
    {ξ : StaircaseChain (ν.twoMul + 1)}
    (hξ : ξ ∈ (S.staircaseBoundary ((ν.twoMul + 1) + 1)).range) :
    staircaseChainShift ν ξ ∈ (S.staircaseBoundary (((ν.shift 1).twoMul + 1) + 1)).range := by
  obtain ⟨ζ, hζ⟩ := hξ
  refine ⟨fun ℓ ↦ ζ (ℓ - 1), ?_⟩
  ext ℓ
  have hpt : S.staircaseBoundary ((ν.twoMul + 1) + 1) ζ (ℓ - 1) = ξ (ℓ - 1) :=
    congrFun hζ (ℓ - 1)
  rw [S.staircaseBoundary_twoMul_add_one_add_one_apply] at hpt
  rw [S.staircaseBoundary_twoMul_add_one_add_one_apply (ν.shift 1)]
  have hsh2 : ((ν.shift 1).shift 1).shift (-ℓ - 1) = (ν.shift 1).shift (-(ℓ - 1) - 1) := by
    ext; simp [ShiftedIndex.offset_shift]; omega
  rw [hsh2, show ℓ + 1 - 1 = ℓ - 1 + 1 by omega]
  exact hpt

/-- **Odd-degree staircase homology shift isomorphism**
`H^B_{2ν+1} ≃+ H^B_{2(ν+1)+1}`, commuting with `staircaseHomologyEmbed` and
`multiShiftHomologySingle (S.coordIdx (ν.shift 1))`. -/
def staircaseHomologyShift (ν : ShiftedIndex m) :
    S.StaircaseHomology (ν.twoMul + 1) ≃+ S.StaircaseHomology ((ν.shift 1).twoMul + 1) where
  toFun := QuotientAddGroup.map (S.StaircaseBoundaries (ν.twoMul + 1))
    (S.StaircaseBoundaries ((ν.shift 1).twoMul + 1))
    { toFun ξ := S.staircaseOddCycleOfChain (ν.shift 1) (staircaseChainShift ν ξ.1)
      map_zero' := Subtype.ext rfl
      map_add' _ _ := Subtype.ext rfl }
    (fun _ h ↦ S.staircaseChainShift_mem_boundaries ν h)
  invFun := QuotientAddGroup.map (S.StaircaseBoundaries ((ν.shift 1).twoMul + 1))
    (S.StaircaseBoundaries (ν.twoMul + 1))
    { toFun ξ := S.staircaseOddCycleOfChain ν ((staircaseChainShift ν).symm ξ.1)
      map_zero' := Subtype.ext rfl
      map_add' _ _ := Subtype.ext rfl }
    (fun ξ ⟨ζ, hζ⟩ ↦ ⟨fun ℓ ↦ ζ (ℓ + 1), by
      ext ℓ
      have hpt := congrFun hζ (ℓ + 1)
      rw [S.staircaseBoundary_twoMul_add_one_add_one_apply (ν.shift 1)] at hpt
      rw [S.staircaseBoundary_twoMul_add_one_add_one_apply ν]
      have hsh2 : (ν.shift 1).shift (-ℓ - 1) = ((ν.shift 1).shift 1).shift (-(ℓ + 1) - 1) := by
        ext; simp [ShiftedIndex.offset_shift]; omega
      rw [hsh2]
      exact hpt⟩)
  left_inv α := by
    obtain ⟨ξ, rfl⟩ := S.staircaseHomologyMk_surjective (ν.twoMul + 1) α
    refine congrArg (S.staircaseHomologyMk (ν.twoMul + 1)) (Subtype.ext ?_)
    exact (staircaseChainShift ν).symm_apply_apply ξ.1
  right_inv α := by
    obtain ⟨ξ, rfl⟩ := S.staircaseHomologyMk_surjective ((ν.shift 1).twoMul + 1) α
    refine congrArg (S.staircaseHomologyMk ((ν.shift 1).twoMul + 1)) (Subtype.ext ?_)
    exact (staircaseChainShift ν).apply_symm_apply ξ.1
  map_add' := map_add _

@[simp]
theorem staircaseHomologyShift_mk (ν : ShiftedIndex m)
    (ξ : S.StaircaseCycles (ν.twoMul + 1)) :
    S.staircaseHomologyShift ν (S.staircaseHomologyMk (ν.twoMul + 1) ξ) =
      S.staircaseHomologyMk ((ν.shift 1).twoMul + 1)
        (S.staircaseOddCycleOfChain (ν.shift 1) (staircaseChainShift ν ξ.1)) :=
  rfl

/-- Iterated shift `S.staircaseHomologyShift` identifies `H^B_{2ν+1}` with
`H^B_{2(ν+r)+1}` via `multiShiftHomologySingle` along `staircaseHomologyEmbed`. -/
theorem multiShiftHomologySingle_staircaseHomologyEmbed (ν : ShiftedIndex m)
    (α : S.StaircaseHomology (ν.twoMul + 1)) :
    S.multiShiftHomologySingle (S.coordIdx (ν.shift 1)) (ν.twoMul + 1)
        (S.staircaseHomologyEmbed (ν.twoMul + 1) α) =
      S.multiHomologyCast (by rw [ShiftedIndex.twoMul_shift]; omega)
        (S.staircaseHomologyEmbed ((ν.shift 1).twoMul + 1) (S.staircaseHomologyShift ν α)) := by
  obtain ⟨ξ, rfl⟩ := S.staircaseHomologyMk_surjective (ν.twoMul + 1) α
  rw [staircaseHomologyEmbed_mk, multiShiftHomologySingle_mk, staircaseHomologyShift_mk,
    staircaseHomologyEmbed_mk]
  have hdeg : (ν.twoMul + 1) + 2 = (ν.shift 1).twoMul + 1 := by
    rw [ShiftedIndex.twoMul_shift]; omega
  have hcm : ∀ (a b : ℤ) (h : a = b) (η : S.MultiCycles a),
      S.multiHomologyCast h (S.multiHomologyMk a η) =
        S.multiHomologyMk b (h ▸ η) := by rintro a _ rfl _; rfl
  change S.multiHomologyMk (ν.twoMul + 1 + 2) _ =
    S.multiHomologyCast hdeg.symm
      (S.multiHomologyMk ((ν.shift 1).twoMul + 1) _)
  rw [hcm _ _ hdeg.symm]
  refine congrArg (S.multiHomologyMk ((ν.twoMul + 1) + 2)) (Subtype.ext ?_)
  have hval : ∀ (a b : ℤ) (h : a = b) (η : S.MultiCycles a) (k : Fin m → ℤ),
      (h ▸ η : S.MultiCycles b).1 k = η.1 k := by rintro a _ rfl _ _; rfl
  ext k
  rw [hval _ _ hdeg.symm]
  have hsc := congrFun (S.multiShiftChainSingle_staircaseEmbed ν ξ.1) k
  rw [multiChainCast_apply] at hsc
  exact hsc

end StaircaseComplex

end MultiOscillatorSpectrum

/-! ### Proposition 6.2 (`torprop1`): Vanishing of `H_{2ν}` and Nontriviality of `H_{2ν+1}` -/

/-- Chain `ξ : ℤ → ℤ` has finite positive support (`ξ ℓ = 0` for all sufficiently large `ℓ`). -/
def StaircaseHasFinitePosSupport (ξ : ℤ → ℤ) : Prop :=
  ∃ L : ℤ, ∀ ℓ : ℤ, L < ℓ → ξ ℓ = 0

lemma staircaseHasFinitePosSupport_def (ξ : ℤ → ℤ) :
    StaircaseHasFinitePosSupport ξ ↔ ∃ L : ℤ, ∀ ℓ : ℤ, L < ℓ → ξ ℓ = 0 :=
  Iff.rfl

/-- Chain `ξ : ℤ → ℤ` has infinite positive support (`¬ StaircaseHasFinitePosSupport ξ`). -/
def StaircaseHasInfinitePosSupport (ξ : ℤ → ℤ) : Prop :=
  ¬ StaircaseHasFinitePosSupport ξ

lemma staircaseHasInfinitePosSupport_iff (ξ : ℤ → ℤ) :
    StaircaseHasInfinitePosSupport ξ ↔ ∀ L : ℤ, ∃ ℓ : ℤ, L < ℓ ∧ ξ ℓ ≠ 0 := by
  rw [StaircaseHasInfinitePosSupport, staircaseHasFinitePosSupport_def]
  push Not
  rfl

/-- Chain `ξ : ℤ → ℤ` is positively bounded (`∃ N : ℕ, ∀ ℓ : ℕ, 1 ≤ ℓ → |ξ ℓ| ≤ N`). -/
def IsStaircasePositivelyBounded (ξ : ℤ → ℤ) : Prop :=
  ∃ N : ℕ, ∀ ℓ : ℕ, 1 ≤ ℓ → |ξ (ℓ : ℤ)| ≤ (N : ℤ)

lemma isStaircasePositivelyBounded_def (ξ : ℤ → ℤ) :
    IsStaircasePositivelyBounded ξ ↔ ∃ N : ℕ, ∀ ℓ : ℕ, 1 ≤ ℓ → |ξ (ℓ : ℤ)| ≤ (N : ℤ) :=
  Iff.rfl

namespace MultiOscillatorSpectrum

section Proposition62

variable {m : ℕ} {ϖ : Fin m → ℝ} (S : MultiOscillatorSpectrum ϖ)

private def multiDownwardPrimitiveAux (ν : ShiftedIndex m) (L : ℤ) (η : ℤ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
    η (L - (k : ℤ)) - S.mult (ν.shift (-(L - (k : ℤ)) - 1)) *
      multiDownwardPrimitiveAux ν L η k

/-- Finite-positive-support exactness on the staircase subcomplex: every
`ξ : StaircaseChain (ν.twoMul + 1)` with finite positive support lies in
`(S.staircaseBoundary ((ν.shift 1).twoMul)).range`. -/
theorem mem_range_staircaseBoundary_of_hasFinitePos (ν : ShiftedIndex m)
    {ξ : StaircaseChain (ν.twoMul + 1)} (hξ : StaircaseHasFinitePosSupport ξ) :
    staircaseChainCast (by rw [ShiftedIndex.twoMul_shift]; omega :
      ν.twoMul + 1 = (ν.shift 1).twoMul - 1) ξ ∈
      (S.staircaseBoundary (ν.shift 1).twoMul).range := by
  obtain ⟨L, hL⟩ := hξ
  let ν' := ν.shift 1
  let ζ : StaircaseChain ν'.twoMul := fun ℓ ↦
    if ℓ ≤ L then multiDownwardPrimitiveAux S ν' L ξ (L + 1 - ℓ).toNat else 0
  refine ⟨ζ, ?_⟩
  ext ℓ
  rw [staircaseChainCast_apply, S.staircaseBoundary_twoMul_apply]
  by_cases hℓ : ℓ ≤ L
  · let k : ℕ := (L - ℓ).toNat
    have hk_eq : (k : ℤ) = L - ℓ := Int.toNat_of_nonneg (by omega)
    have hℓ_eq : ℓ = L - (k : ℤ) := by omega
    have hidx1 : (L + 1 - ℓ).toNat = k + 1 := by omega
    have hζ1 : ζ ℓ = multiDownwardPrimitiveAux S ν' L ξ (k + 1) := by
      dsimp only [ζ]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hℓ h, hidx1]
    have hζ2 : ζ (ℓ + 1) = multiDownwardPrimitiveAux S ν' L ξ k := by
      dsimp only [ζ]
      by_cases hℓL : ℓ = L
      · subst hℓL
        have hk0 : k = 0 := by dsimp only [k]; simp
        rw [ite_eq_right_iff.mpr (by omega), hk0]
        rfl
      · have hlt : ℓ + 1 ≤ L := by omega
        have hidx2 : (L + 1 - (ℓ + 1)).toNat = k := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, hidx2]
    rw [hζ1, hζ2]
    dsimp only [multiDownwardPrimitiveAux]
    rw [← hℓ_eq]
    ring
  · have h1 : ¬ ℓ + 1 ≤ L := by omega
    have hζ1 : ζ ℓ = 0 := by dsimp only [ζ]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hℓ
    have hζ2 : ζ (ℓ + 1) = 0 := by dsimp only [ζ]; exact ite_eq_right_iff.mpr fun h ↦ absurd h h1
    rw [hζ1, hζ2, hL ℓ (by omega)]
    ring

lemma exists_abs_mult_shift_ge (ν : ShiftedIndex m) (K : ℤ) :
    ∃ L₀ : ℤ, ∀ ℓ : ℤ, L₀ ≤ ℓ → K ≤ |S.mult (ν.shift (-ℓ - 1))| := by
  have ht := S.tendsto_abs_mult_pos_shift_atTop
  rw [Filter.tendsto_atTop_atTop] at ht
  obtain ⟨N₀, hN₀⟩ := ht K
  let d : ℤ := ν.offset + (m : ℤ) - 2
  refine ⟨(N₀ : ℤ) + d, fun ℓ hℓ ↦ ?_⟩
  let r : ℕ := (ℓ - d).toNat
  have hr_ge : N₀ ≤ r := by omega
  have hr_eq : (r : ℤ) = ℓ - d := Int.toNat_of_nonneg (by omega)
  have hsh : ν.shift (-ℓ - 1) = -((ShiftedIndex.posHalfDim m).shift (r : ℤ)) := by
    ext
    rw [ShiftedIndex.offset_shift, ShiftedIndex.offset_neg, ShiftedIndex.offset_shift,
      ShiftedIndex.offset_posHalfDim]
    dsimp only [d] at hr_eq
    omega
  rw [hsh, S.mult_neg, abs_neg]
  exact hN₀ r hr_ge

/-- Non-exactness of positively bounded infinite-positive-support staircase chains:
if `ξ : StaircaseChain (ν.twoMul + 1)` has infinite positive support and is positively bounded,
then `ξ` does not lie in `(S.staircaseBoundary ((ν.shift 1).twoMul)).range`. -/
theorem notMem_range_staircaseBoundary_of_hasInfPos (ν : ShiftedIndex m)
    {ξ : StaircaseChain (ν.twoMul + 1)} (hinf : StaircaseHasInfinitePosSupport ξ)
    (hbdd : IsStaircasePositivelyBounded ξ) :
    staircaseChainCast (by rw [ShiftedIndex.twoMul_shift]; omega :
      ν.twoMul + 1 = (ν.shift 1).twoMul - 1) ξ ∉
      (S.staircaseBoundary (ν.shift 1).twoMul).range := by
  rintro ⟨ζ, hζ⟩
  obtain ⟨N, hN⟩ := hbdd
  let ν' := ν.shift 1
  obtain ⟨L₁₀, hL₁₀⟩ := S.exists_abs_mult_shift_ge ν' 2
  let L₁ : ℤ := max L₁₀ 1
  have hrec (ℓ : ℤ) :
      |S.mult (ν'.shift (-ℓ - 1))| * |ζ (ℓ + 1)| ≤ |ζ ℓ| + |ξ ℓ| := by
    have hpt := congrFun hζ ℓ
    rw [S.staircaseBoundary_twoMul_apply, staircaseChainCast_apply] at hpt
    have hmul : S.mult (ν'.shift (-ℓ - 1)) * ζ (ℓ + 1) = ξ ℓ - ζ ℓ := by linarith
    rw [← abs_mul, hmul]
    exact (abs_sub (ξ ℓ) (ζ ℓ)).trans (by rw [add_comm])
  have hξ_bdd (ℓ : ℤ) (hℓ : 1 ≤ ℓ) : |ξ ℓ| ≤ (N : ℤ) := by
    let idx : ℕ := ℓ.toNat
    have hidx : (idx : ℤ) = ℓ := Int.toNat_of_nonneg (by omega)
    have hb := hN idx (by omega)
    rwa [hidx] at hb
  let M : ℤ := |ζ L₁| + (N : ℤ)
  have hbound_M (d : ℕ) : |ζ (L₁ + (d : ℤ))| ≤ M := by
    induction d with
    | zero =>
      simp only [Nat.cast_zero, add_zero, M]
      omega
    | succ d ih =>
      have hℓ1 : 1 ≤ L₁ + (d : ℤ) := by omega
      have hℓ2 : L₁₀ ≤ L₁ + (d : ℤ) := by omega
      have hm2 : 2 ≤ |S.mult (ν'.shift (-(L₁ + (d : ℤ)) - 1))| := hL₁₀ _ hℓ2
      have hr := hrec (L₁ + (d : ℤ))
      have hb := hξ_bdd (L₁ + (d : ℤ)) hℓ1
      have hidx : L₁ + ((d + 1 : ℕ) : ℤ) = L₁ + (d : ℤ) + 1 := by push_cast; omega
      rw [hidx]
      have h2le : 2 * |ζ (L₁ + (d : ℤ) + 1)| ≤ |S.mult (ν'.shift (-(L₁ + (d : ℤ)) - 1))| *
          |ζ (L₁ + (d : ℤ) + 1)| :=
        mul_le_mul_of_nonneg_right hm2 (abs_nonneg _)
      have h1le : 2 * |ζ (L₁ + (d : ℤ) + 1)| ≤ M + (N : ℤ) := by linarith
      have hnot : ¬ M < |ζ (L₁ + (d : ℤ) + 1)| := by
        intro hlt
        have hM_eq : M = |ζ L₁| + (N : ℤ) := rfl
        have hnonnegN : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
        have hnonnegZ : 0 ≤ |ζ L₁| := abs_nonneg _
        linarith
      exact not_lt.mp hnot
  obtain ⟨L₂₀, hL₂₀⟩ := S.exists_abs_mult_shift_ge ν' (M + (N : ℤ) + 1)
  let L₂ : ℤ := max L₁ L₂₀
  have hvanish (ℓ : ℤ) (hℓ : L₂ ≤ ℓ) : ζ (ℓ + 1) = 0 := by
    let d : ℕ := (ℓ - L₁).toNat
    have hd : L₁ + (d : ℤ) = ℓ := by omega
    have hM : |ζ ℓ| ≤ M := by rw [← hd]; exact hbound_M d
    have hℓ1 : 1 ≤ ℓ := by omega
    have hb := hξ_bdd ℓ hℓ1
    have hbig : M + (N : ℤ) + 1 ≤ |S.mult (ν'.shift (-ℓ - 1))| := hL₂₀ ℓ (by omega)
    have hr := hrec ℓ
    have hM_nonneg : 0 ≤ M := by dsimp only [M]; positivity
    by_contra hne
    have h1 : 1 ≤ |ζ (ℓ + 1)| := Int.one_le_abs hne
    nlinarith
  apply hinf
  refine ⟨L₂, fun ℓ hℓ ↦ ?_⟩
  have hpt := congrFun hζ ℓ
  rw [S.staircaseBoundary_twoMul_apply, staircaseChainCast_apply] at hpt
  have hz1 : ζ ℓ = 0 := by
    have := hvanish (ℓ - 1) (by omega)
    rwa [show ℓ - 1 + 1 = ℓ by omega] at this
  have hz2 : ζ (ℓ + 1) = 0 := hvanish ℓ (by omega)
  rw [hz1, hz2, mul_zero, add_zero] at hpt
  exact hpt.symm

/-- Vanishing of the even staircase kernel: `ker (∂^B : B_{2ν} → B_{2ν-1}) = {0}`. -/
theorem ker_staircaseBoundary_even_eq_bot (ν : ShiftedIndex m) :
    (S.staircaseBoundary ν.twoMul).ker = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro ζ hζ
  have hrec (ℓ : ℤ) :
      |S.mult (ν.shift (-ℓ - 1))| * |ζ (ℓ + 1)| = |ζ ℓ| := by
    have hpt := congrFun hζ ℓ
    rw [S.staircaseBoundary_twoMul_apply] at hpt
    have hpt0 : ζ ℓ + S.mult (ν.shift (-ℓ - 1)) * ζ (ℓ + 1) = 0 := hpt
    have hmul : S.mult (ν.shift (-ℓ - 1)) * ζ (ℓ + 1) = -ζ ℓ := by linarith
    rw [← abs_mul, hmul, abs_neg]
  obtain ⟨L₀, hL₀⟩ := S.exists_abs_mult_shift_ge ν 2
  let L₁ : ℤ := max L₀ 1
  have hbound (d : ℕ) : |ζ (L₁ + (d : ℤ))| ≤ |ζ L₁| := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hm := hL₀ (L₁ + (d : ℤ)) (by omega)
      have hr := hrec (L₁ + (d : ℤ))
      have hidx : L₁ + ((d + 1 : ℕ) : ℤ) = L₁ + (d : ℤ) + 1 := by push_cast; omega
      rw [hidx]
      have hnonneg : 0 ≤ |ζ (L₁ + (d : ℤ) + 1)| := abs_nonneg _
      nlinarith
  obtain ⟨L₂₀, hL₂₀⟩ := S.exists_abs_mult_shift_ge ν (|ζ L₁| + 1)
  let L₂ : ℤ := max L₁ L₂₀
  have hvanish_ge (ℓ : ℤ) (hℓ : L₂ ≤ ℓ) : ζ (ℓ + 1) = 0 := by
    let d : ℕ := (ℓ - L₁).toNat
    have hd : L₁ + (d : ℤ) = ℓ := by omega
    have hb : |ζ ℓ| ≤ |ζ L₁| := by rw [← hd]; exact hbound d
    have hbig : |ζ L₁| + 1 ≤ |S.mult (ν.shift (-ℓ - 1))| := hL₂₀ ℓ (by omega)
    have hr := hrec ℓ
    by_contra hne
    have h1 : 1 ≤ |ζ (ℓ + 1)| := Int.one_le_abs hne
    have hnonneg : 0 ≤ |ζ L₁| := abs_nonneg _
    nlinarith
  have hdown (d : ℕ) : ζ (L₂ + 1 - (d : ℤ)) = 0 := by
    induction d with
    | zero => simpa using hvanish_ge L₂ le_rfl
    | succ d ih =>
      have hr := hrec (L₂ + 1 - ((d + 1 : ℕ) : ℤ))
      have hidx : L₂ + 1 - ((d + 1 : ℕ) : ℤ) + 1 = L₂ + 1 - (d : ℤ) := by omega
      rw [hidx, ih, abs_zero, mul_zero] at hr
      exact abs_eq_zero.mp hr.symm
  ext ℓ
  by_cases hℓ : L₂ + 1 ≤ ℓ
  · have h := hvanish_ge (ℓ - 1) (by omega)
    rw [show ℓ - 1 + 1 = ℓ by omega] at h
    exact h
  · let d : ℕ := (L₂ + 1 - ℓ).toNat
    have hd : L₂ + 1 - (d : ℤ) = ℓ := by omega
    rw [← hd]
    exact hdown d

/-- Vanishing of even-degree staircase homology `H_{2ν}^B = {0}`. -/
instance instSubsingletonStaircaseHomologyEven (ν : ShiftedIndex m) :
    Subsingleton (S.StaircaseHomology ν.twoMul) := by
  have hcyc : Subsingleton (S.StaircaseCycles ν.twoMul) := by
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    have hx : x.1 ∈ (S.staircaseBoundary ν.twoMul).ker := x.2
    have hy : y.1 ∈ (S.staircaseBoundary ν.twoMul).ker := y.2
    rw [S.ker_staircaseBoundary_even_eq_bot, AddSubgroup.mem_bot] at hx hy
    rw [hx, hy]
  refine ⟨fun α β ↦ ?_⟩
  obtain ⟨x, rfl⟩ := S.staircaseHomologyMk_surjective ν.twoMul α
  obtain ⟨y, rfl⟩ := S.staircaseHomologyMk_surjective ν.twoMul β
  exact congrArg (S.staircaseHomologyMk ν.twoMul) (Subsingleton.elim x y)

/-- Vanishing of even-degree multi-oscillator Tate Rabinowitz Floer homology `H_{2ν} = {0}`. -/
instance instSubsingletonMultiHomologyEven (ν : ShiftedIndex m) :
    Subsingleton (S.MultiHomology ν.twoMul) :=
  (S.homologyDecompEquiv ν.twoMul).toEquiv.subsingleton

/-- Nontriviality of odd-degree staircase homology `H_{2ν+1}^B ≠ {0}`. -/
instance instNontrivialStaircaseHomologyOdd (ν : ShiftedIndex m) :
    Nontrivial (S.StaircaseHomology (ν.twoMul + 1)) := by
  let ξ : StaircaseChain (ν.twoMul + 1) := fun _ ↦ 1
  have hinf : StaircaseHasInfinitePosSupport ξ := by
    rw [staircaseHasInfinitePosSupport_iff]
    exact fun L ↦ ⟨L + 1, by omega, one_ne_zero⟩
  have hbdd : IsStaircasePositivelyBounded ξ := ⟨1, fun _ _ ↦ by simp [ξ]⟩
  have hnot := S.notMem_range_staircaseBoundary_of_hasInfPos ν hinf hbdd
  refine ⟨⟨S.staircaseHomologyMk (ν.twoMul + 1) (S.staircaseOddCycleOfChain ν ξ), 0, ?_⟩⟩
  rw [Ne, S.staircaseHomologyMk_eq_zero_iff]
  rintro ⟨ζ, hζ⟩
  apply hnot
  have hdeg : (ν.twoMul + 1) + 1 = (ν.shift 1).twoMul := by
    rw [ShiftedIndex.twoMul_shift]; omega
  refine ⟨staircaseChainCast hdeg ζ, ?_⟩
  ext ℓ
  have hpt : S.staircaseBoundary ((ν.twoMul + 1) + 1) ζ ℓ = ξ ℓ := congrFun hζ ℓ
  rw [staircaseChainCast_apply, S.staircaseBoundary_twoMul_apply]
  have hev := S.staircaseBoundary_twoMul_add_one_add_one_apply ν ζ ℓ
  rw [hev] at hpt
  simpa [staircaseChainCast_apply] using hpt

/-- Nontriviality of odd-degree multi-oscillator Tate Rabinowitz Floer homology
`H_{2ν+1} ≠ {0}`. -/
instance instNontrivialMultiHomologyOdd (ν : ShiftedIndex m) :
    Nontrivial (S.MultiHomology (ν.twoMul + 1)) := by
  obtain ⟨α, β, hne⟩ := (inferInstance : Nontrivial (S.StaircaseHomology (ν.twoMul + 1)))
  exact ⟨⟨S.staircaseHomologyEmbed _ α, S.staircaseHomologyEmbed _ β,
    fun h ↦ hne (S.staircaseHomologyEmbed_injective _ h)⟩⟩

end Proposition62

end MultiOscillatorSpectrum

end Papers.arxiv_2609_39951
