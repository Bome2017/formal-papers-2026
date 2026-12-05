module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehang Du, Hangfeng He, Weijie Su,
   "Uncovering Symmetry Transfer in Large Language Models via Layer-Peeled Optimization",
   arXiv:2605.12756 (v1), https://arxiv.org/abs/2605.12756. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import Papers.arxiv_2605_12756.GroupOrbits

/-!
# Direct-Sum and Direct-Product Permutation Symmetries and Commutants

This module formalizes the direct-sum and direct-product permutation symmetry groups and commutant
block characterizations from Section 7.1–7.2 of `arXiv:2605.12756`:

1. **Direct-sum permutation action and commutant (Section 7.1)**: action of
   `∀ b : Fin r, Equiv.Perm (Fin (sizes b))`, block extraction `directSumBlock`, commutant theorem
   `commute_permMatrix_directSum_iff`, and concrete examples `directSumExample1`,
   `directSumExample2`.
2. **Direct-product permutation action and commutant (Section 7.2)**: row-major action of
   `Equiv.Perm (Fin a) × Equiv.Perm (Fin l)` on `Fin (a * l)`, `vecRowMajor`, `gridBlock`,
   commutant theorem `commute_permMatrix_directProd_iff`, and examples
   `directProdExample1`–`directProdExample3`.

## Main declarations

- **General commutant helpers**: `exists_perm_map_pair`, `eq_block_of_perm_inv`,
  `permMatrix_mul_eq_mul_permMatrix_iff`.
- **Direct-sum symmetry**: `directSumVec`, `directSumBlock`, `permMatrix_directSum_mulVec`,
  `commute_permMatrix_directSum_iff`, `directSumExample1`, `directSumExample1_spec`,
  `directSumExample2`, `directSumExample2_spec`.
- **Direct-product symmetry**: `vecRowMajor`, `gridBlock`, `isSimplexWeightOn_vecRowMajor`,
  `permMatrix_directProd_mulVec_vecRowMajor`, `commute_permMatrix_directProd_iff`,
  `directProdExample1`, `directProdExample2`, `directProdExample3`, `directProdExamples_spec`.

## Source correspondence

From `main.tex` (`arXiv:2605.12756`):
- Section 7.1 (`\label{fig:ds1}`, `\label{fig:ds2}`): `directSumVec`, `directSumBlock`,
  `commute_permMatrix_directSum_iff`, `directSumExample1`, `directSumExample2`.
- Section 7.2 (`\label{fig:dp1}`, `\label{fig:dp2}`, `\label{fig:dp3}`): `vecRowMajor`,
  `gridBlock`, `commute_permMatrix_directProd_iff`, `directProdExample1`, `directProdExample2`,
  `directProdExample3`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open scoped Matrix

/-! ### Composite Permutation Symmetries and Commutants (Section 7.1–7.2) -/

section CompositeSymmetries

/-- Existence of a permutation mapping a distinct pair `(i₁, i₂)` to `(j₁, j₂)`. -/
theorem exists_perm_map_pair {α : Type*} {i₁ i₂ j₁ j₂ : α}
    (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    ∃ σ : Equiv.Perm α, σ i₁ = j₁ ∧ σ i₂ = j₂ := by
  classical
  let τ₁ : Equiv.Perm α := Equiv.swap i₁ j₁
  have h1 : τ₁ i₁ = j₁ := Equiv.swap_apply_left i₁ j₁
  have hne : τ₁ i₂ ≠ j₁ := fun h ↦ hi (τ₁.injective (h1.trans h.symm))
  refine ⟨Equiv.swap (τ₁ i₂) j₂ * τ₁, ?_, by simp⟩
  simp [h1, Equiv.swap_apply_of_ne_of_ne hne.symm hj]

/-- Any `m × m` real matrix invariant under simultaneous symmetric-group conjugation equals
`α • 1 + β • (allOnesMatrix - 1)`. -/
theorem eq_block_of_perm_inv {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : ∀ (σ : Equiv.Perm (Fin m)) (j₁ j₂ : Fin m), B (σ j₁) (σ j₂) = B j₁ j₂) :
    ∃ α β : ℝ,
      B = α • (1 : Matrix (Fin m) (Fin m) ℝ) + β • (Matrix.allOnesMatrix (Fin m) (Fin m) - 1) := by
  let α : ℝ := if h : 1 ≤ m then B ⟨0, h⟩ ⟨0, h⟩ else 0
  let β : ℝ := if h : 2 ≤ m then B ⟨0, by omega⟩ ⟨1, h⟩ else 0
  refine ⟨α, β, Matrix.ext fun j₁ j₂ ↦ ?_⟩
  have hm1 : 1 ≤ m := Fin.pos j₁
  by_cases hj : j₁ = j₂
  · subst hj
    have hd := hB (Equiv.swap ⟨0, hm1⟩ j₁) ⟨0, hm1⟩ ⟨0, hm1⟩
    simp only [Equiv.swap_apply_left] at hd
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.allOnesMatrix_apply, ↓reduceIte, sub_self, smul_eq_mul, mul_one, mul_zero, add_zero,
      α, dite_eq_left_of_eq_true (eq_true hm1)]
    exact hd
  · have hm2 : 2 ≤ m := by
      have := j₁.isLt; have := j₂.isLt; have := Fin.val_ne_of_ne hj; omega
    obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_map_pair
      (show (⟨0, by omega⟩ : Fin m) ≠ ⟨1, hm2⟩ by
        intro h; exact absurd (congrArg Fin.val h) (by norm_num)) hj
    have ho := hB σ ⟨0, by omega⟩ ⟨1, hm2⟩
    simp only [hσ0, hσ1] at ho
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.allOnesMatrix_apply, hj, ↓reduceIte, sub_zero, smul_eq_mul, mul_zero, mul_one,
      zero_add, β, dite_eq_left_of_eq_true (eq_true hm2)]
    exact ho

/-- General criterion: a real `m × m` matrix `M` commutes with `permMatrix g` for every `g : G`
if and only if `M (g • i) (g • j) = M i j` for all `g, i, j`. -/
theorem permMatrix_mul_eq_mul_permMatrix_iff {m : ℕ} {G : Type*} [Group G] [MulAction G (Fin m)]
    (M : Matrix (Fin m) (Fin m) ℝ) :
    (∀ g : G, permMatrix g * M = M * permMatrix g) ↔
      ∀ (g : G) (i j : Fin m), M (g • i) (g • j) = M i j := by
  have hL (g : G) (i j : Fin m) : (permMatrix (m := m) g * M) i j = M (g⁻¹ • i) j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (g⁻¹ • i)]
    · simp [permMatrix_apply]
    · intro r _ hr
      have hne : i ≠ g • r := fun h ↦ hr (inv_smul_eq_iff.mpr h).symm
      simp [permMatrix_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hR (g : G) (i j : Fin m) : (M * permMatrix (m := m) g) i j = M i (g • j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (g • j)]
    · simp [permMatrix_apply]
    · intro r _ hr; simp [permMatrix_apply, hr]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  refine ⟨fun h g i j ↦ ?_, fun h g ↦ Matrix.ext fun i j ↦ ?_⟩
  · have hij := congrFun (congrFun (h g) (g • i)) j
    rw [hL, hR, inv_smul_smul] at hij; exact hij.symm
  · rw [hL, hR]; simpa [smul_inv_smul] using (h g (g⁻¹ • i) j).symm

/-! #### 1. Direct-Sum Permutation Action and Commutant -/

section DirectSum

/-- Coordinatewise action of `∀ b : Fin r, Equiv.Perm (Fin (sizes b))` on
`Σ b : Fin r, Fin (sizes b)`. -/
scoped instance instMulActionDirectSumSigma {r : ℕ} {sizes : Fin r → ℕ} :
    MulAction (∀ b : Fin r, Equiv.Perm (Fin (sizes b))) (Σ b : Fin r, Fin (sizes b)) where
  smul τ p := ⟨p.1, τ p.1 p.2⟩
  one_smul p := by cases p; rfl
  mul_smul _ _ p := by cases p; rfl
@[simp, grind =] lemma directSum_smul_sigma {r : ℕ} {sizes : Fin r → ℕ}
    (τ : ∀ b : Fin r, Equiv.Perm (Fin (sizes b))) (b : Fin r) (i : Fin (sizes b)) :
    τ • (⟨b, i⟩ : Σ b', Fin (sizes b')) = ⟨b, τ b i⟩ := rfl

/-- Direct-sum action transported to `Fin (∑ b : Fin r, sizes b)` along `finSigmaFinEquiv`. -/
scoped instance instMulActionDirectSumFin {r : ℕ} {sizes : Fin r → ℕ} :
    MulAction (∀ b : Fin r, Equiv.Perm (Fin (sizes b))) (Fin (∑ b : Fin r, sizes b)) where
  smul τ k := finSigmaFinEquiv (τ • finSigmaFinEquiv.symm k)
  one_smul k := by
    change finSigmaFinEquiv ((1 : ∀ b, Equiv.Perm (Fin (sizes b))) • finSigmaFinEquiv.symm k) = k
    rw [one_smul, finSigmaFinEquiv.apply_symm_apply]
  mul_smul σ τ k := by
    change finSigmaFinEquiv ((σ * τ) • finSigmaFinEquiv.symm k) =
      finSigmaFinEquiv (σ • finSigmaFinEquiv.symm (finSigmaFinEquiv (τ • finSigmaFinEquiv.symm k)))
    rw [finSigmaFinEquiv.symm_apply_apply, mul_smul]
@[simp, grind =] lemma directSum_smul_finSigmaFinEquiv {r : ℕ} {sizes : Fin r → ℕ}
    (τ : ∀ b : Fin r, Equiv.Perm (Fin (sizes b))) (b : Fin r) (i : Fin (sizes b)) :
    τ • (finSigmaFinEquiv (⟨b, i⟩ : Σ b', Fin (sizes b'))) = finSigmaFinEquiv ⟨b, τ b i⟩ :=
  show finSigmaFinEquiv (τ • finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨b, i⟩)) =
      finSigmaFinEquiv ⟨b, τ b i⟩ by
    rw [finSigmaFinEquiv.symm_apply_apply]; rfl

private lemma card_directSumPerm {r : ℕ} (sizes : Fin r → ℕ) :
    Fintype.card (∀ b : Fin r, Equiv.Perm (Fin (sizes b))) =
      ∏ b : Fin r, (sizes b).factorial := by
  simp [Fintype.card_pi, Fintype.card_perm]

/-- Concatenated probability/logit vector on `Fin (∑ b : Fin r, sizes b)` assembled from per-block
vectors `yBlk : ∀ b : Fin r, Fin (sizes b) → ℝ`. -/
def directSumVec {r : ℕ} {sizes : Fin r → ℕ} (yBlk : ∀ b : Fin r, Fin (sizes b) → ℝ) :
    Fin (∑ b : Fin r, sizes b) → ℝ :=
  fun k ↦ let p := finSigmaFinEquiv.symm k; yBlk p.1 p.2
lemma directSumVec_def {r : ℕ} {sizes : Fin r → ℕ} (yBlk : ∀ b : Fin r, Fin (sizes b) → ℝ) :
    directSumVec yBlk = fun k ↦ let p := finSigmaFinEquiv.symm k; yBlk p.1 p.2 := rfl
@[simp, grind =] lemma directSumVec_apply_finSigmaFinEquiv {r : ℕ} {sizes : Fin r → ℕ}
    (yBlk : ∀ b : Fin r, Fin (sizes b) → ℝ) (b : Fin r) (i : Fin (sizes b)) :
    directSumVec yBlk (finSigmaFinEquiv ⟨b, i⟩) = yBlk b i := by
  change (let p := finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨b, i⟩); yBlk p.1 p.2) = yBlk b i
  rw [finSigmaFinEquiv.symm_apply_apply]

/-- `permMatrix τ` acts blockwise on `directSumVec yBlk`. -/
theorem permMatrix_directSum_mulVec {r : ℕ} {sizes : Fin r → ℕ}
    (τ : ∀ b : Fin r, Equiv.Perm (Fin (sizes b))) (yBlk : ∀ b : Fin r, Fin (sizes b) → ℝ) :
    permMatrix τ *ᵥ directSumVec yBlk = directSumVec fun b ↦ permMatrix (τ b) *ᵥ yBlk b := by
  ext k; obtain ⟨⟨b, i⟩, rfl⟩ := finSigmaFinEquiv.surjective k
  rw [permMatrix_mulVec, permActionVec_apply, directSum_smul_finSigmaFinEquiv,
    directSumVec_apply_finSigmaFinEquiv, directSumVec_apply_finSigmaFinEquiv, permMatrix_mulVec,
    permActionVec_apply]
  rfl

/-- The `(b₁, b₂)` sub-block of `M : Matrix (Fin (∑ b, sizes b)) (Fin (∑ b, sizes b)) ℝ`. -/
def directSumBlock {r : ℕ} {sizes : Fin r → ℕ}
    (M : Matrix (Fin (∑ b : Fin r, sizes b)) (Fin (∑ b : Fin r, sizes b)) ℝ)
    (b₁ b₂ : Fin r) : Matrix (Fin (sizes b₁)) (Fin (sizes b₂)) ℝ :=
  Matrix.of fun i j ↦ M (finSigmaFinEquiv ⟨b₁, i⟩) (finSigmaFinEquiv ⟨b₂, j⟩)
lemma directSumBlock_def {r : ℕ} {sizes : Fin r → ℕ}
    (M : Matrix (Fin (∑ b : Fin r, sizes b)) (Fin (∑ b : Fin r, sizes b)) ℝ) (b₁ b₂ : Fin r) :
    directSumBlock M b₁ b₂ =
      Matrix.of fun i j ↦ M (finSigmaFinEquiv ⟨b₁, i⟩) (finSigmaFinEquiv ⟨b₂, j⟩) := rfl
@[simp, grind =] lemma directSumBlock_apply {r : ℕ} {sizes : Fin r → ℕ}
    (M : Matrix (Fin (∑ b : Fin r, sizes b)) (Fin (∑ b : Fin r, sizes b)) ℝ)
    (b₁ b₂ : Fin r) (i : Fin (sizes b₁)) (j : Fin (sizes b₂)) :
    directSumBlock M b₁ b₂ i j = M (finSigmaFinEquiv ⟨b₁, i⟩) (finSigmaFinEquiv ⟨b₂, j⟩) := rfl

/-- Commutant block theorem for the direct-sum symmetric group: `M` commutes with all direct-sum
permutation matrices iff every diagonal block `directSumBlock M b b` has the form
`a b • 1 + c b • allOnesMatrix` and every off-diagonal block `directSumBlock M b₁ b₂` (`b₁ ≠ b₂`)
is `κ b₁ b₂ • allOnesMatrix`. -/
theorem commute_permMatrix_directSum_iff {r : ℕ} {sizes : Fin r → ℕ}
    (M : Matrix (Fin (∑ b : Fin r, sizes b)) (Fin (∑ b : Fin r, sizes b)) ℝ) :
    (∀ τ : ∀ b : Fin r, Equiv.Perm (Fin (sizes b)), permMatrix τ * M = M * permMatrix τ) ↔
      ∃ (a c : Fin r → ℝ) (κ : Fin r → Fin r → ℝ),
        (∀ b : Fin r, directSumBlock M b b =
          a b • (1 : Matrix (Fin (sizes b)) (Fin (sizes b)) ℝ) +
            c b • Matrix.allOnesMatrix (Fin (sizes b)) (Fin (sizes b))) ∧
        ∀ b₁ b₂ : Fin r, b₁ ≠ b₂ → directSumBlock M b₁ b₂ =
          κ b₁ b₂ • Matrix.allOnesMatrix (Fin (sizes b₁)) (Fin (sizes b₂)) := by
  rw [permMatrix_mul_eq_mul_permMatrix_iff]
  refine ⟨fun hinv ↦ ?_, fun ⟨a, c, κ, hdiag, hoff⟩ τ p q ↦ ?_⟩
  · have hblk (τ : ∀ b : Fin r, Equiv.Perm (Fin (sizes b))) (b₁ b₂ : Fin r)
        (i : Fin (sizes b₁)) (j : Fin (sizes b₂)) :
        directSumBlock M b₁ b₂ (τ b₁ i) (τ b₂ j) = directSumBlock M b₁ b₂ i j := by
      simpa [directSumBlock_apply] using
        hinv τ (finSigmaFinEquiv ⟨b₁, i⟩) (finSigmaFinEquiv ⟨b₂, j⟩)
    have hdiag_ex (b : Fin r) : ∃ a₀ c₀ : ℝ, directSumBlock M b b =
        a₀ • (1 : Matrix (Fin (sizes b)) (Fin (sizes b)) ℝ) +
          c₀ • Matrix.allOnesMatrix (Fin (sizes b)) (Fin (sizes b)) := by
      obtain ⟨α, β, hB⟩ := eq_block_of_perm_inv (B := directSumBlock M b b) fun σ j₁ j₂ ↦ by
        simpa using hblk (Function.update 1 b σ) b b j₁ j₂
      exact ⟨α - β, β, by rw [hB]; module⟩
    choose aFun cFun hdiag using hdiag_ex
    let κFun : Fin r → Fin r → ℝ := fun b₁ b₂ ↦
      if hb : 1 ≤ sizes b₁ ∧ 1 ≤ sizes b₂ then directSumBlock M b₁ b₂ ⟨0, hb.1⟩ ⟨0, hb.2⟩ else 0
    refine ⟨aFun, cFun, κFun, hdiag, fun b₁ b₂ hne ↦ Matrix.ext fun i j ↦ ?_⟩
    have hb : 1 ≤ sizes b₁ ∧ 1 ≤ sizes b₂ := ⟨Fin.pos i, Fin.pos j⟩
    let τ : ∀ b' : Fin r, Equiv.Perm (Fin (sizes b')) :=
      Function.update (Function.update 1 b₁ (Equiv.swap ⟨0, hb.1⟩ i)) b₂ (Equiv.swap ⟨0, hb.2⟩ j)
    have h12 := hblk τ b₁ b₂ ⟨0, hb.1⟩ ⟨0, hb.2⟩
    simp only [τ, Function.update_of_ne hne, Function.update_self, Equiv.swap_apply_left] at h12
    simp only [Matrix.smul_apply, Matrix.allOnesMatrix_apply, smul_eq_mul, mul_one,
      κFun, dite_eq_left_of_eq_true (eq_true hb)]
    exact h12
  · obtain ⟨⟨b₁, i⟩, rfl⟩ := finSigmaFinEquiv.surjective p
    obtain ⟨⟨b₂, j⟩, rfl⟩ := finSigmaFinEquiv.surjective q
    rw [directSum_smul_finSigmaFinEquiv, directSum_smul_finSigmaFinEquiv]
    change directSumBlock M b₁ b₂ (τ b₁ i) (τ b₂ j) = directSumBlock M b₁ b₂ i j
    by_cases hb : b₁ = b₂
    · subst hb; rw [hdiag b₁]; simp [Matrix.one_apply, (τ b₁).injective.eq_iff]
    · rw [hoff b₁ b₂ hb]; simp

/-- First Section 7.1 concrete direct-sum example (`S₂ × S₃`, `[0, 1/4 | 1/2, 1/6, 1/12]`). -/
noncomputable def directSumExample1 : Fin (∑ b : Fin 2, (![2, 3] : Fin 2 → ℕ) b) → ℝ :=
  directSumVec (sizes := ![2, 3]) fun b ↦
    match b with | 0 => ![(0 : ℝ), 1 / 4] | 1 => ![(1 : ℝ) / 2, 1 / 6, 1 / 12]

/-- Verification of Section 7.1 first configuration (`S₂ × S₃`, orbit size `12`). -/
theorem directSumExample1_spec :
    Finset.univ.IsSimplexWeightOn directSumExample1 ∧
      IsNonuniformDist directSumExample1 ∧
      Fintype.card (∀ b : Fin 2, Equiv.Perm (Fin ((![2, 3] : Fin 2 → ℕ) b))) = 12 ∧
      IsGroupOrbitBlock (∀ b : Fin 2, Equiv.Perm (Fin ((![2, 3] : Fin 2 → ℕ) b)))
        directSumExample1
        (orbitMatrix (G := ∀ b : Fin 2, Equiv.Perm (Fin ((![2, 3] : Fin 2 → ℕ) b)))
          directSumExample1) := by
  have hsimp : Finset.univ.IsSimplexWeightOn directSumExample1 := by
    refine ⟨fun k _ ↦ ?_, ?_⟩
    · obtain ⟨⟨b, i⟩, rfl⟩ := finSigmaFinEquiv.surjective k
      rw [directSumExample1, directSumVec_apply_finSigmaFinEquiv]
      fin_cases b <;> fin_cases i <;> simp
    · rw [← finSigmaFinEquiv.sum_comp]
      simp only [Fintype.sum_sigma, directSumExample1, directSumVec_apply_finSigmaFinEquiv,
        Fin.sum_univ_two]
      change (∑ x : Fin 2, ![(0 : ℝ), 1 / 4] x) +
        (∑ x : Fin 3, ![(1 : ℝ) / 2, 1 / 6, 1 / 12] x) = 1
      rw [Fin.sum_univ_two, Fin.sum_univ_three]
      norm_num
  refine ⟨hsimp, ⟨hsimp, finSigmaFinEquiv (n := ![2, 3]) ⟨0, ⟨0, by decide⟩⟩,
    finSigmaFinEquiv (n := ![2, 3]) ⟨0, ⟨1, by decide⟩⟩, ?_⟩,
    by rw [card_directSumPerm, Fin.prod_univ_two]; norm_num [Nat.factorial],
    isGroupOrbitBlock_orbitMatrix _ hsimp⟩
  rw [directSumExample1, directSumVec_apply_finSigmaFinEquiv, directSumVec_apply_finSigmaFinEquiv]
  simp

/-- Second Section 7.1 concrete direct-sum example
(`S₂ × S₃ × S₂`, `[1/16, 1/3 | 1/4, 3/16, 0 | 1/8, 1/24]`). -/
noncomputable def directSumExample2 : Fin (∑ b : Fin 3, (![2, 3, 2] : Fin 3 → ℕ) b) → ℝ :=
  directSumVec (sizes := ![2, 3, 2]) fun b ↦
    match b with
    | 0 => ![(1 : ℝ) / 16, 1 / 3]
    | 1 => ![(1 : ℝ) / 4, 3 / 16, 0]
    | 2 => ![(1 : ℝ) / 8, 1 / 24]

/-- Verification of Section 7.1 second configuration (`S₂ × S₃ × S₂`, orbit size `24`). -/
theorem directSumExample2_spec :
    Finset.univ.IsSimplexWeightOn directSumExample2 ∧
      IsNonuniformDist directSumExample2 ∧
      Fintype.card (∀ b : Fin 3, Equiv.Perm (Fin ((![2, 3, 2] : Fin 3 → ℕ) b))) = 24 ∧
      IsGroupOrbitBlock (∀ b : Fin 3, Equiv.Perm (Fin ((![2, 3, 2] : Fin 3 → ℕ) b)))
        directSumExample2
        (orbitMatrix (G := ∀ b : Fin 3, Equiv.Perm (Fin ((![2, 3, 2] : Fin 3 → ℕ) b)))
          directSumExample2) := by
  have hsimp : Finset.univ.IsSimplexWeightOn directSumExample2 := by
    refine ⟨fun k _ ↦ ?_, ?_⟩
    · obtain ⟨⟨b, i⟩, rfl⟩ := finSigmaFinEquiv.surjective k
      rw [directSumExample2, directSumVec_apply_finSigmaFinEquiv]
      (fin_cases b <;> fin_cases i <;> simp); norm_num
    · rw [← finSigmaFinEquiv.sum_comp]
      simp only [Fintype.sum_sigma, directSumExample2, directSumVec_apply_finSigmaFinEquiv,
        Fin.sum_univ_three]
      change (∑ x : Fin 2, ![(1 : ℝ) / 16, 1 / 3] x) +
        (∑ x : Fin 3, ![(1 : ℝ) / 4, 3 / 16, 0] x) +
        (∑ x : Fin 2, ![(1 : ℝ) / 8, 1 / 24] x) = 1
      rw [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_two]
      norm_num
  refine ⟨hsimp, ⟨hsimp, finSigmaFinEquiv (n := ![2, 3, 2]) ⟨0, ⟨0, by decide⟩⟩,
    finSigmaFinEquiv (n := ![2, 3, 2]) ⟨0, ⟨1, by decide⟩⟩, ?_⟩,
    by rw [card_directSumPerm, Fin.prod_univ_three]; norm_num [Nat.factorial],
    isGroupOrbitBlock_orbitMatrix _ hsimp⟩
  rw [directSumExample2, directSumVec_apply_finSigmaFinEquiv, directSumVec_apply_finSigmaFinEquiv]
  simp

end DirectSum

/-! #### 2. Direct-Product Permutation Action and Commutant -/

section DirectProduct

/-- Coordinatewise action of `Equiv.Perm (Fin a) × Equiv.Perm (Fin l)` on `Fin a × Fin l`. -/
scoped instance instMulActionDirectProd {a l : ℕ} :
    MulAction (Equiv.Perm (Fin a) × Equiv.Perm (Fin l)) (Fin a × Fin l) where
  smul τ p := (τ.1 p.1, τ.2 p.2)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
@[simp, grind =] lemma directProd_smul_mk {a l : ℕ} (τ : Equiv.Perm (Fin a) × Equiv.Perm (Fin l))
    (i : Fin a) (j : Fin l) : τ • (i, j) = (τ.1 i, τ.2 j) := rfl

/-- Row-major action of `Equiv.Perm (Fin a) × Equiv.Perm (Fin l)` on `Fin (a * l)` via
`finProdFinEquiv`. -/
scoped instance instMulActionDirectProdFin {a l : ℕ} :
    MulAction (Equiv.Perm (Fin a) × Equiv.Perm (Fin l)) (Fin (a * l)) where
  smul τ k := finProdFinEquiv (τ • finProdFinEquiv.symm k)
  one_smul k := by
    change finProdFinEquiv ((1 : Equiv.Perm (Fin a) × Equiv.Perm (Fin l)) •
      finProdFinEquiv.symm k) = k
    rw [one_smul, finProdFinEquiv.apply_symm_apply]
  mul_smul σ τ k := by
    change finProdFinEquiv ((σ * τ) • finProdFinEquiv.symm k) =
      finProdFinEquiv (σ • finProdFinEquiv.symm (finProdFinEquiv (τ • finProdFinEquiv.symm k)))
    rw [finProdFinEquiv.symm_apply_apply, mul_smul]
@[simp, grind =] lemma directProd_smul_finProdFinEquiv {a l : ℕ}
    (τ : Equiv.Perm (Fin a) × Equiv.Perm (Fin l)) (i : Fin a) (j : Fin l) :
    τ • finProdFinEquiv (i, j) = finProdFinEquiv (τ.1 i, τ.2 j) :=
  show finProdFinEquiv (τ • finProdFinEquiv.symm (finProdFinEquiv (i, j))) =
      finProdFinEquiv (τ.1 i, τ.2 j) by
    rw [finProdFinEquiv.symm_apply_apply]; rfl

private lemma card_directProdPerm (a l : ℕ) :
    Fintype.card (Equiv.Perm (Fin a) × Equiv.Perm (Fin l)) = a.factorial * l.factorial := by
  simp [Fintype.card_prod, Fintype.card_perm]

/-- Row-major vectorization `vec(P)` of `P : Matrix (Fin a) (Fin l) ℝ` onto `Fin (a * l) → ℝ`. -/
def vecRowMajor {a l : ℕ} (P : Matrix (Fin a) (Fin l) ℝ) : Fin (a * l) → ℝ :=
  fun k ↦ let p := finProdFinEquiv.symm k; P p.1 p.2
lemma vecRowMajor_def {a l : ℕ} (P : Matrix (Fin a) (Fin l) ℝ) :
    vecRowMajor P = fun k ↦ let p := finProdFinEquiv.symm k; P p.1 p.2 := rfl
@[simp, grind =] lemma vecRowMajor_apply_finProdFinEquiv {a l : ℕ} (P : Matrix (Fin a) (Fin l) ℝ)
    (i : Fin a) (j : Fin l) : vecRowMajor P (finProdFinEquiv (i, j)) = P i j := by
  change (let p := finProdFinEquiv.symm (finProdFinEquiv (i, j)); P p.1 p.2) = P i j
  rw [finProdFinEquiv.symm_apply_apply]

/-- Row/column relabeling identity `permMatrix τ *ᵥ vecRowMajor P = vecRowMajor (P_{τ₁} P P_{τ₂}ᵀ)`.
-/
theorem permMatrix_directProd_mulVec_vecRowMajor {a l : ℕ}
    (τ : Equiv.Perm (Fin a) × Equiv.Perm (Fin l)) (P : Matrix (Fin a) (Fin l) ℝ) :
    permMatrix τ *ᵥ vecRowMajor P =
      vecRowMajor (permMatrix (m := a) τ.1 * P * (permMatrix (m := l) τ.2)ᵀ) := by
  ext k; obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [permMatrix_mulVec, permActionVec_apply]
  change vecRowMajor P (τ⁻¹ • finProdFinEquiv (i, j)) = _
  rw [directProd_smul_finProdFinEquiv, vecRowMajor_apply_finProdFinEquiv,
    vecRowMajor_apply_finProdFinEquiv, Matrix.mul_apply, Finset.sum_eq_single (τ.2⁻¹ • j)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (τ.1⁻¹ • i)]
    · simp [permMatrix_apply]
    · intro r _ hr
      have hne : i ≠ τ.1 • r := fun h ↦ hr (inv_smul_eq_iff.mpr h).symm
      simp only [permMatrix_apply]
      exact ite_eq_right_iff.mpr (fun h ↦ (hne h).elim) ▸ zero_mul _
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro c _ hc
    have hne : j ≠ τ.2 • c := fun h ↦ hc (inv_smul_eq_iff.mpr h).symm
    simp only [Matrix.transpose_apply, permMatrix_apply]
    exact ite_eq_right_iff.mpr (fun h ↦ (hne h).elim) ▸ mul_zero _
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- The `(i₁, i₂)` sub-block of size `l × l` extracted from `M` under the row-major `a × l` grid
convention. -/
def gridBlock {a l : ℕ} (M : Matrix (Fin (a * l)) (Fin (a * l)) ℝ) (i₁ i₂ : Fin a) :
    Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun j₁ j₂ ↦ M (finProdFinEquiv (i₁, j₁)) (finProdFinEquiv (i₂, j₂))
lemma gridBlock_def {a l : ℕ} (M : Matrix (Fin (a * l)) (Fin (a * l)) ℝ) (i₁ i₂ : Fin a) :
    gridBlock M i₁ i₂ =
      Matrix.of fun j₁ j₂ ↦ M (finProdFinEquiv (i₁, j₁)) (finProdFinEquiv (i₂, j₂)) := rfl
@[simp, grind =] lemma gridBlock_apply {a l : ℕ} (M : Matrix (Fin (a * l)) (Fin (a * l)) ℝ)
    (i₁ i₂ : Fin a) (j₁ j₂ : Fin l) :
    gridBlock M i₁ i₂ j₁ j₂ = M (finProdFinEquiv (i₁, j₁)) (finProdFinEquiv (i₂, j₂)) := rfl

/-- Commutant block theorem for `Equiv.Perm (Fin a) × Equiv.Perm (Fin l)`: a matrix `M` commutes
with all direct-product permutation matrices iff there exist scalars `α, β, α', β'` such that
every diagonal block equals `α • 1 + β • (allOnesMatrix - 1)` and every off-diagonal block equals
`α' • 1 + β' • (allOnesMatrix - 1)`. -/
theorem commute_permMatrix_directProd_iff {a l : ℕ}
    (M : Matrix (Fin (a * l)) (Fin (a * l)) ℝ) :
    (∀ τ : Equiv.Perm (Fin a) × Equiv.Perm (Fin l), permMatrix τ * M = M * permMatrix τ) ↔
      ∃ α β α' β' : ℝ,
        (∀ i : Fin a, gridBlock M i i =
          α • (1 : Matrix (Fin l) (Fin l) ℝ) + β • (Matrix.allOnesMatrix (Fin l) (Fin l) - 1)) ∧
        ∀ i₁ i₂ : Fin a, i₁ ≠ i₂ → gridBlock M i₁ i₂ =
          α' • (1 : Matrix (Fin l) (Fin l) ℝ) +
            β' • (Matrix.allOnesMatrix (Fin l) (Fin l) - 1) := by
  rw [permMatrix_mul_eq_mul_permMatrix_iff]
  refine ⟨fun hinv ↦ ?_, fun ⟨α, β, α', β', hdiag, hoff⟩ τ p q ↦ ?_⟩
  · have hgrid (τ₁ : Equiv.Perm (Fin a)) (τ₂ : Equiv.Perm (Fin l)) (i₁ i₂ : Fin a)
        (j₁ j₂ : Fin l) :
        gridBlock M (τ₁ i₁) (τ₁ i₂) (τ₂ j₁) (τ₂ j₂) = gridBlock M i₁ i₂ j₁ j₂ := by
      simpa [gridBlock_apply] using
        hinv (τ₁, τ₂) (finProdFinEquiv (i₁, j₁)) (finProdFinEquiv (i₂, j₂))
    have hd_ex : ∃ α β : ℝ, ∀ i : Fin a, gridBlock M i i =
        α • (1 : Matrix (Fin l) (Fin l) ℝ) + β • (Matrix.allOnesMatrix (Fin l) (Fin l) - 1) := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact ⟨0, 0, fun i ↦ i.elim0⟩
      · obtain ⟨α, β, h0⟩ := eq_block_of_perm_inv (B := gridBlock M ⟨0, ha⟩ ⟨0, ha⟩) fun σ j₁ j₂ ↦
          hgrid 1 σ ⟨0, ha⟩ ⟨0, ha⟩ j₁ j₂
        refine ⟨α, β, fun i ↦ ?_⟩
        have hi : gridBlock M i i = gridBlock M ⟨0, ha⟩ ⟨0, ha⟩ := Matrix.ext fun j₁ j₂ ↦ by
          simpa using hgrid (Equiv.swap ⟨0, ha⟩ i) 1 ⟨0, ha⟩ ⟨0, ha⟩ j₁ j₂
        exact hi.trans h0
    have ho_ex : ∃ α' β' : ℝ, ∀ i₁ i₂ : Fin a, i₁ ≠ i₂ → gridBlock M i₁ i₂ =
        α' • (1 : Matrix (Fin l) (Fin l) ℝ) + β' • (Matrix.allOnesMatrix (Fin l) (Fin l) - 1) := by
      by_cases ha2 : 2 ≤ a
      · obtain ⟨α', β', h01⟩ := eq_block_of_perm_inv
          (B := gridBlock M ⟨0, by omega⟩ ⟨1, ha2⟩) fun σ j₁ j₂ ↦
            hgrid 1 σ ⟨0, by omega⟩ ⟨1, ha2⟩ j₁ j₂
        refine ⟨α', β', fun i₁ i₂ hi ↦ ?_⟩
        obtain ⟨τ₁, hτ₁0, hτ₁1⟩ := exists_perm_map_pair
          (show (⟨0, by omega⟩ : Fin a) ≠ ⟨1, ha2⟩ by
            intro h; exact absurd (congrArg Fin.val h) (by norm_num)) hi
        have hij : gridBlock M i₁ i₂ = gridBlock M ⟨0, by omega⟩ ⟨1, ha2⟩ :=
          Matrix.ext fun j₁ j₂ ↦ by
            simpa [hτ₁0, hτ₁1] using hgrid τ₁ 1 ⟨0, by omega⟩ ⟨1, ha2⟩ j₁ j₂
        exact hij.trans h01
      · refine ⟨0, 0, fun i₁ i₂ hi ↦ False.elim (hi (Fin.ext ?_))⟩
        have := i₁.isLt; have := i₂.isLt; omega
    obtain ⟨α, β, hdiag⟩ := hd_ex
    obtain ⟨α', β', hoff⟩ := ho_ex
    exact ⟨α, β, α', β', hdiag, hoff⟩
  · obtain ⟨⟨i₁, j₁⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨i₂, j₂⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [directProd_smul_finProdFinEquiv, directProd_smul_finProdFinEquiv]
    change gridBlock M (τ.1 i₁) (τ.1 i₂) (τ.2 j₁) (τ.2 j₂) = gridBlock M i₁ i₂ j₁ j₂
    by_cases hi : i₁ = i₂
    · subst hi; rw [hdiag (τ.1 i₁), hdiag i₁]; simp [Matrix.one_apply, τ.2.injective.eq_iff]
    · have hi' : τ.1 i₁ ≠ τ.1 i₂ := fun h ↦ hi (τ.1.injective h)
      rw [hoff _ _ hi', hoff _ _ hi]; simp [Matrix.one_apply, τ.2.injective.eq_iff]

/-- Any entrywise nonnegative `a × l` matrix summing to `1` vectorizes via `vecRowMajor` to a
simplex weight on `Fin (a * l)`. -/
theorem isSimplexWeightOn_vecRowMajor {a l : ℕ} {P : Matrix (Fin a) (Fin l) ℝ}
    (hnn : ∀ i j, 0 ≤ P i j) (hsum : ∑ i : Fin a, ∑ j : Fin l, P i j = 1) :
    Finset.univ.IsSimplexWeightOn (vecRowMajor P) := by
  refine ⟨fun k _ ↦ ?_, ?_⟩
  · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k; simpa using hnn i j
  · rw [← finProdFinEquiv.sum_comp]; simpa [Fintype.sum_prod_type] using hsum

/-- First Section 7.2 direct-product example (`S₂ × S₃`, `2 × 3` grid). -/
noncomputable def directProdExample1 : Fin (2 * 3) → ℝ :=
  vecRowMajor (Matrix.of ![![(1 : ℝ) / 12, 2 / 12, 1 / 6], ![(1 : ℝ) / 12, 1 / 10, 4 / 10]])

/-- Second Section 7.2 direct-product example (`S₃ × S₂`, `3 × 2` grid). -/
noncomputable def directProdExample2 : Fin (3 * 2) → ℝ :=
  vecRowMajor
    (Matrix.of ![![(1 : ℝ) / 12, 2 / 12], ![(1 : ℝ) / 6, 1 / 12], ![(1 : ℝ) / 10, 4 / 10]])

/-- Third Section 7.2 direct-product example (`S₃ × S₃`, `3 × 3` grid). -/
noncomputable def directProdExample3 : Fin (3 * 3) → ℝ :=
  vecRowMajor (Matrix.of
    ![![(0 : ℝ), 1 / 9, 1 / 18], ![(1 : ℝ) / 18, 1 / 9, 1 / 6], ![(1 : ℝ) / 12, 1 / 6, 1 / 4]])

/-- Verification of all three Section 7.2 direct-product configurations (`S₂ × S₃` with `n = 12`,
`S₃ × S₂` with `n = 12`, and `S₃ × S₃` with `n = 36`). -/
theorem directProdExamples_spec :
    (Finset.univ.IsSimplexWeightOn directProdExample1 ∧
      IsNonuniformDist directProdExample1 ∧
      Fintype.card (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3)) = 12 ∧
      IsGroupOrbitBlock (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3)) directProdExample1
        (orbitMatrix (G := Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3)) directProdExample1)) ∧
    (Finset.univ.IsSimplexWeightOn directProdExample2 ∧
      IsNonuniformDist directProdExample2 ∧
      Fintype.card (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2)) = 12 ∧
      IsGroupOrbitBlock (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2)) directProdExample2
        (orbitMatrix (G := Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2)) directProdExample2)) ∧
    (Finset.univ.IsSimplexWeightOn directProdExample3 ∧
      IsNonuniformDist directProdExample3 ∧
      Fintype.card (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) = 36 ∧
      IsGroupOrbitBlock (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) directProdExample3
        (orbitMatrix (G := Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) directProdExample3)) := by
  have h1 : Finset.univ.IsSimplexWeightOn directProdExample1 :=
    isSimplexWeightOn_vecRowMajor (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num)
      (by simp [Fin.sum_univ_two, Fin.sum_univ_three]; norm_num)
  have h2 : Finset.univ.IsSimplexWeightOn directProdExample2 :=
    isSimplexWeightOn_vecRowMajor (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num)
      (by simp [Fin.sum_univ_three, Fin.sum_univ_two]; norm_num)
  have h3 : Finset.univ.IsSimplexWeightOn directProdExample3 :=
    isSimplexWeightOn_vecRowMajor (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num)
      (by simp [Fin.sum_univ_three]; norm_num)
  refine ⟨⟨h1, ⟨h1, finProdFinEquiv ((0 : Fin 2), (0 : Fin 3)),
      finProdFinEquiv ((0 : Fin 2), (1 : Fin 3)), ?_⟩,
      by rw [card_directProdPerm]; norm_num [Nat.factorial],
      isGroupOrbitBlock_orbitMatrix _ h1⟩,
    ⟨h2, ⟨h2, finProdFinEquiv ((0 : Fin 3), (0 : Fin 2)),
      finProdFinEquiv ((0 : Fin 3), (1 : Fin 2)), ?_⟩,
      by rw [card_directProdPerm]; norm_num [Nat.factorial],
      isGroupOrbitBlock_orbitMatrix _ h2⟩,
    ⟨h3, ⟨h3, finProdFinEquiv ((0 : Fin 3), (0 : Fin 3)),
      finProdFinEquiv ((0 : Fin 3), (1 : Fin 3)), ?_⟩,
      by rw [card_directProdPerm]; norm_num [Nat.factorial],
      isGroupOrbitBlock_orbitMatrix _ h3⟩⟩
  · rw [directProdExample1, vecRowMajor_apply_finProdFinEquiv, vecRowMajor_apply_finProdFinEquiv]
    norm_num
  · rw [directProdExample2, vecRowMajor_apply_finProdFinEquiv, vecRowMajor_apply_finProdFinEquiv]
    norm_num
  · rw [directProdExample3, vecRowMajor_apply_finProdFinEquiv, vecRowMajor_apply_finProdFinEquiv]
    norm_num

end DirectProduct

end CompositeSymmetries

end Papers.arxiv_2605_12756
