module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg N. German, "On the spectrum of
   Diophantine exponents of lattices", arXiv:2603.06016, https://arxiv.org/abs/2603.06016.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06016.HyperbolicShift
public import Papers.arxiv_2603_06016.MetricLemma

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Subspace Lifting and Complement Lattice Bridge

Formalizes Sections 4 and 5 of Oleg N. German's *On the spectrum of Diophantine exponents of
lattices* (`arXiv:2603.06016v1`): the embedding $L : \mathbb{R}^2 \to \mathbb{R}^d$ ($d = n + 2 \ge
3$) associated with parameters $0 < a_i, b_i < 1/2$, the $2$-dimensional subspace
$\mathcal{L} = L\mathbb{R}^2$, the lifted rank-$2$ lattice $\Gamma_\mathcal{L} = L\Gamma$,
Lemma 4 (`norm_liftLinearMap`, `coordGeomMean_liftLinearMap`), choice of a positive-coordinate
basis $(\mathbf{v}_1, \mathbf{v}_2)$ of $\Gamma_\mathcal{L}$, construction of a diagonally dominant
complement cube $\mathbf{B}$ ensuring linear independence throughout $\mathbf{B}$, and Lemma 5
(`diophantineExponent_complementLattice_eq_max`, `weakUniformExponent_complementLattice_eq_max`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_06016.liftLinearMap`, `liftForms`, `liftedSubspace`, `liftedLattice`:
  the embedding $L : \mathbb{R}^2 \to \mathbb{R}^{n+2}$, coordinate forms $\ell_i$, subspace
  $\mathcal{L}$, and lattice $\Gamma_\mathcal{L} = L\Gamma$.
* `Papers.arxiv_2603_06016.norm_liftLinearMap`, `coordGeomMean_liftLinearMap`: Lemma 4.
* `Papers.arxiv_2603_06016.exists_pos_basis_liftedLattice`: existence of a positive-coordinate
  $\mathbb{Z}$-basis $(\mathbf{v}_1, \mathbf{v}_2)$ of $\Gamma_\mathcal{L}$.
* `Papers.arxiv_2603_06016.exists_unitProductCube_linearIndependent`: existence of a unit
  product cube $\mathbf{B}$ on which $(\mathbf{v}_1, \mathbf{v}_2, \mathbf{e}_1, \dots,
  \mathbf{e}_n)$ is linearly independent everywhere.
* `Papers.arxiv_2603_06016.diophantineExponent_complementLattice_eq_max`,
  `weakUniformExponent_complementLattice_eq_max`: Lemma 5.

## Source correspondence

* Section 4, Lemma 4, and Section 5, Lemma 5, lines 547--710 of Oleg N. German, *On the spectrum of
  Diophantine exponents of lattices*, `arXiv:2603.06016v1`.
-/

@[expose] public section

open Filter Set
open scoped Pointwise Topology ENNReal

namespace Papers.arxiv_2603_06016

/-! ### Section 4: The linear embedding $L : \mathbb{R}^2 \to \mathbb{R}^d$ and Lemma 4 -/

/-- The tuple of $n = d - 2$ linear forms $\ell_i(x_1, x_2) = a_i x_1 + b_i x_2$ on
$\mathbb{R}^2$. -/
def liftForms {n : ℕ} (a b : Fin n → ℝ) : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) :=
  fun i ↦
    { toFun := fun x ↦ a i * x 0 + b i * x 1
      map_add' := fun x y ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun c x ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

@[simp, grind =]
theorem liftForms_apply {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) (x : Fin 2 → ℝ) :
    liftForms a b i x = a i * x 0 + b i * x 1 := rfl

theorem hasNonzeroCoeffs_liftForms {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) : HasNonzeroCoeffs (liftForms a b) := by
  intro i j
  fin_cases j
  · simp [(ha i).ne']
  · simp [(hb i).ne']

theorem pairwiseNonProportional_liftForms {n : ℕ} {a b : Fin n → ℝ}
    (hb : ∀ i, b i ≠ 0) (hinj : Function.Injective (fun i ↦ a i / b i)) :
    PairwiseNonProportional (liftForms a b) := by
  intro i j hij c hc
  have h0 := LinearMap.congr_fun hc (Pi.single 0 1)
  have h1 := LinearMap.congr_fun hc (Pi.single 1 1)
  simp only [liftForms_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one,
    mul_zero, add_zero, zero_add, LinearMap.smul_apply, smul_eq_mul] at h0 h1
  have hratio : a i / b i = a j / b j := by
    rw [h0, h1]
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp only [zero_mul] at h1
      exact absurd h1 (hb i)
    field_simp [hc0, hb j]
  exact hij (hinj hratio)

/-- The linear embedding $L : \mathbb{R}^2 \to \mathbb{R}^{n+2}$ sending $(x_1, x_2)$ to
$(x_1, x_2, \ell_1(\mathbf{x}), \dots, \ell_n(\mathbf{x}))$. -/
def liftLinearMap {n : ℕ} (a b : Fin n → ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) where
  toFun x k :=
    if hk0 : k.val = 0 then x 0
    else if hk1 : k.val = 1 then x 1
    else liftForms a b ⟨k.val - 2, by omega⟩ x
  map_add' x y := by
    ext k
    simp only [Pi.add_apply]
    split_ifs <;> simp [map_add]
  map_smul' c x := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp [map_smul]

@[grind =]
theorem liftLinearMap_zero {n : ℕ} (a b : Fin n → ℝ) (x : Fin 2 → ℝ) :
    liftLinearMap a b x ⟨0, by omega⟩ = x 0 := rfl

@[grind =]
theorem liftLinearMap_one {n : ℕ} (a b : Fin n → ℝ) (x : Fin 2 → ℝ) :
    liftLinearMap a b x ⟨1, by omega⟩ = x 1 := rfl

@[simp]
theorem liftLinearMap_apply_zero {n : ℕ} (a b : Fin n → ℝ) (x : Fin 2 → ℝ) :
    liftLinearMap a b x 0 = x 0 := rfl

@[simp]
theorem liftLinearMap_apply_one {n : ℕ} (a b : Fin n → ℝ) (x : Fin 2 → ℝ) :
    liftLinearMap a b x 1 = x 1 := rfl

@[simp, grind =]
theorem liftLinearMap_add_two {n : ℕ} (a b : Fin n → ℝ) (x : Fin 2 → ℝ) (i : Fin n) :
    liftLinearMap a b x ⟨i.val + 2, by omega⟩ = liftForms a b i x := by
  simp only [liftLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  have h2 : i.val + 2 ≠ 1 := by omega
  simp [h2]

theorem liftLinearMap_injective {n : ℕ} (a b : Fin n → ℝ) :
    Function.Injective (liftLinearMap a b) := by
  intro x y hxy
  ext j
  fin_cases j
  · exact (liftLinearMap_zero a b x).symm.trans ((congrFun hxy ⟨0, by omega⟩).trans
      (liftLinearMap_zero a b y))
  · exact (liftLinearMap_one a b x).symm.trans ((congrFun hxy ⟨1, by omega⟩).trans
      (liftLinearMap_one a b y))

/-- **Lemma 4, norm identity**: whenever $0 < a_i, b_i <
1/2$ for all $i$, $|L\mathbf{x}|_\infty = |\mathbf{x}|_\infty$. -/
theorem norm_liftLinearMap {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i ∧ a i < 1 / 2) (hb : ∀ i, 0 < b i ∧ b i < 1 / 2) (x : Fin 2 → ℝ) :
    ‖liftLinearMap a b x‖ = ‖x‖ := by
  rw [Pi.norm_def, Pi.norm_def]
  let s : NNReal := (Finset.univ : Finset (Fin 2)).sup (fun j ↦ ‖x j‖₊)
  have hle : (Finset.univ : Finset (Fin (n + 2))).sup (fun k ↦ ‖liftLinearMap a b x k‖₊) ≤ s := by
    refine Finset.sup_le fun k _ ↦ ?_
    by_cases hk0 : k.val = 0
    · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk, liftLinearMap_zero]
      exact Finset.le_sup (f := fun j : Fin 2 ↦ ‖x j‖₊) (Finset.mem_univ (0 : Fin 2))
    · by_cases hk1 : k.val = 1
      · have hk : k = ⟨1, by omega⟩ := Fin.ext hk1
        rw [hk, liftLinearMap_one]
        exact Finset.le_sup (f := fun j : Fin 2 ↦ ‖x j‖₊) (Finset.mem_univ (1 : Fin 2))
      · let i : Fin n := ⟨k.val - 2, by omega⟩
        have hk : k = ⟨i.val + 2, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        rw [hk, liftLinearMap_add_two, liftForms_apply]
        have hx0_le : ‖x 0‖₊ ≤ s :=
          Finset.le_sup (f := fun j : Fin 2 ↦ ‖x j‖₊) (Finset.mem_univ (0 : Fin 2))
        have hx1_le : ‖x 1‖₊ ≤ s :=
          Finset.le_sup (f := fun j : Fin 2 ↦ ‖x j‖₊) (Finset.mem_univ (1 : Fin 2))
        have h_real : |a i * x 0 + b i * x 1| ≤ (s : ℝ) := by
          have h0 : |x 0| ≤ (s : ℝ) := by exact_mod_cast hx0_le
          have h1 : |x 1| ≤ (s : ℝ) := by exact_mod_cast hx1_le
          calc |a i * x 0 + b i * x 1|
              ≤ |a i * x 0| + |b i * x 1| := abs_add_le _ _
            _ = a i * |x 0| + b i * |x 1| := by
                rw [abs_mul, abs_mul, abs_of_pos (ha i).1, abs_of_pos (hb i).1]
            _ ≤ (1 / 2) * |x 0| + (1 / 2) * |x 1| := by
                gcongr <;> [exact (ha i).2.le; exact (hb i).2.le]
            _ ≤ (1 / 2) * (s : ℝ) + (1 / 2) * (s : ℝ) := by gcongr
            _ = (s : ℝ) := by ring
        change ((‖a i * x 0 + b i * x 1‖₊ : NNReal) : ℝ) ≤ (s : ℝ) at h_real
        exact_mod_cast h_real
  have hge : s ≤ (Finset.univ : Finset (Fin (n + 2))).sup (fun k ↦ ‖liftLinearMap a b x k‖₊) := by
    refine Finset.sup_le fun j _ ↦ ?_
    fin_cases j
    · change ‖x 0‖₊ ≤ _
      rw [← liftLinearMap_zero a b x]
      exact Finset.le_sup (f := fun k : Fin (n + 2) ↦ ‖liftLinearMap a b x k‖₊)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin (n + 2)))
    · change ‖x 1‖₊ ≤ _
      rw [← liftLinearMap_one a b x]
      exact Finset.le_sup (f := fun k : Fin (n + 2) ↦ ‖liftLinearMap a b x k‖₊)
        (Finset.mem_univ (⟨1, by omega⟩ : Fin (n + 2)))
  exact_mod_cast le_antisymm hle hge

/-- **Lemma 4, geometric mean identity**:
$\Pi(L\mathbf{x}) = \Pi_\mathbf{L}(\mathbf{x})$ for all $\mathbf{x} \in \mathbb{R}^2$. -/
@[simp]
theorem coordGeomMean_liftLinearMap {n : ℕ} (a b : Fin n → ℝ) (x : Fin 2 → ℝ) :
    coordGeomMean (liftLinearMap a b x) = formsGeomMean (liftForms a b) x := by
  rw [coordGeomMean_def, formsGeomMean_def]
  have hprod : (∏ k : Fin (n + 2), |liftLinearMap a b x k|) =
      |x 0 * x 1 * ∏ i : Fin n, liftForms a b i x| := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h0 : liftLinearMap a b x 0 = x 0 := rfl
    have h1 : liftLinearMap a b x (Fin.succ 0) = x 1 := rfl
    have hrest : (∏ i : Fin n, |liftLinearMap a b x (Fin.succ (Fin.succ i))|) =
        ∏ i : Fin n, |liftForms a b i x| := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change |liftLinearMap a b x ⟨i.val + 2, by omega⟩| = |liftForms a b i x|
      rw [liftLinearMap_add_two]
    rw [h0, h1, hrest, abs_mul, abs_mul, Finset.abs_prod, mul_assoc]
  rw [hprod, Nat.cast_add, Nat.cast_ofNat]

/-- The $2$-dimensional linear subspace $\mathcal{L} = L\mathbb{R}^2 \subseteq \mathbb{R}^{n+2}$. -/
def liftedSubspace {n : ℕ} (a b : Fin n → ℝ) : Submodule ℝ (Fin (n + 2) → ℝ) :=
  LinearMap.range (liftLinearMap a b)

@[simp, grind =]
theorem mem_liftedSubspace_iff {n : ℕ} (a b : Fin n → ℝ) (y : Fin (n + 2) → ℝ) :
    y ∈ liftedSubspace a b ↔ ∃ x : Fin 2 → ℝ, liftLinearMap a b x = y := Iff.rfl

/-- For every choice of $a, b \in \mathbb{R}^n$, the subspace $\mathcal{L} = L\mathbb{R}^2$ has
dimension $2$. -/
theorem finrank_liftedSubspace {n : ℕ} (a b : Fin n → ℝ) :
    Module.finrank ℝ (liftedSubspace a b) = 2 := by
  rw [liftedSubspace, LinearMap.finrank_range_of_inj (liftLinearMap_injective a b),
    Module.finrank_fin_fun]

/-- The lifted rank-$2$ lattice $\Gamma_\mathcal{L} = L\Gamma \subseteq \mathbb{R}^{n+2}$. -/
def liftedLattice {n : ℕ} (a b : Fin n → ℝ) (Γ : Submodule ℤ (Fin 2 → ℝ)) :
    Submodule ℤ (Fin (n + 2) → ℝ) :=
  Γ.map ((liftLinearMap a b).restrictScalars ℤ)

theorem liftedLattice_def {n : ℕ} (a b : Fin n → ℝ) (Γ : Submodule ℤ (Fin 2 → ℝ)) :
    liftedLattice a b Γ = Γ.map ((liftLinearMap a b).restrictScalars ℤ) := rfl

theorem mem_liftedSubspace_of_mem_liftedLattice {n : ℕ} {a b : Fin n → ℝ}
    {Γ : Submodule ℤ (Fin 2 → ℝ)} {y : Fin (n + 2) → ℝ} (hy : y ∈ liftedLattice a b Γ) :
    y ∈ liftedSubspace a b := by
  rcases hy with ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

/-! ### Section 5: Positive-coordinate basis, complement cube, and Lemma 5 -/

/-- Every rank-$2$ lattice $\Gamma_\mathcal{L} = L\Gamma$ ($0 < a_i, b_i < 1/2$) admits a
$\mathbb{Z}$-basis $(\mathbf{v}_1, \mathbf{v}_2)$ whose coordinates are all strictly positive. -/
theorem exists_pos_basis_liftedLattice {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (Γ : Submodule ℤ (Fin 2 → ℝ)) [DiscreteTopology Γ] [IsZLattice ℝ Γ] :
    ∃ v₁ v₂ : Fin (n + 2) → ℝ, (∀ k, 0 < v₁ k) ∧ (∀ k, 0 < v₂ k) ∧
      LinearIndependent ℝ ![v₁, v₂] ∧
      liftedLattice a b Γ = Submodule.span ℤ {v₁, v₂} := by
  let B := (IsZLattice.basis Γ).ofZLatticeBasis ℝ
  have hlinB : LinearIndependent ℝ (⇑B) := B.linearIndependent
  have hspanΓ : Submodule.span ℤ (Set.range (⇑B)) = Γ :=
    (IsZLattice.basis Γ).ofZLatticeBasis_span ℝ
  have h_exists_pos : ∃ u₁ u₂ : Fin 2 → ℝ, u₁ ∈ Γ ∧ u₂ ∈ Γ ∧
      0 < u₁ 0 ∧ 0 < u₁ 1 ∧ 0 < u₂ 0 ∧ 0 < u₂ 1 ∧
      Submodule.span ℤ ({u₁, u₂} : Set (Fin 2 → ℝ)) = Γ ∧
      LinearIndependent ℝ ![u₁, u₂] := by
    have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 ≠ 0 := by
      intro h0
      let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun j i : Fin 2 ↦ B i j)
      have hdet_mat : M.det = 0 := by
        rw [Matrix.det_fin_two]; dsimp [M]; linear_combination h0
      rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet_mat
      obtain ⟨w, hw0, hmul⟩ := hdet_mat
      have hcomb : ∑ i : Fin 2, w i • B i = 0 := by
        ext j
        have hj := congrFun hmul j
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.of_apply, M,
          Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] at hj ⊢
        exact hj
      exact hw0 (funext (Fintype.linearIndependent_iff.mp hlinB w hcomb))
    let x₀ : ℝ := (B 1 1 - B 1 0) / (B 0 0 * B 1 1 - B 0 1 * B 1 0)
    let x₁ : ℝ := (B 0 0 - B 0 1) / (B 0 0 * B 1 1 - B 0 1 * B 1 0)
    have hx_sol0 : x₀ * B 0 0 + x₁ * B 1 0 = 1 := by
      dsimp [x₀, x₁]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hdet]
      ring
    have hx_sol1 : x₀ * B 0 1 + x₁ * B 1 1 = 1 := by
      dsimp [x₀, x₁]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hdet]
      ring
    let K_err : ℝ := |B 0 0| + |B 1 0| + |B 0 1| + |B 1 1|
    obtain ⟨N, hN⟩ := exists_nat_gt K_err
    have hN1 : 1 ≤ N := by
      have : (0 : ℝ) ≤ K_err := by positivity
      exact_mod_cast (by linarith : (0 : ℝ) < N)
    let a₀ : ℤ := ⌊(N : ℝ) * x₀⌋
    let a₁ : ℤ := ⌊(N : ℝ) * x₁⌋
    have ha₀_err : |(a₀ : ℝ) - (N : ℝ) * x₀| ≤ 1 := by
      rw [abs_le]
      constructor <;>
        linarith [Int.floor_le ((N : ℝ) * x₀), Int.lt_floor_add_one ((N : ℝ) * x₀)]
    have ha₁_err : |(a₁ : ℝ) - (N : ℝ) * x₁| ≤ 1 := by
      rw [abs_le]
      constructor <;>
        linarith [Int.floor_le ((N : ℝ) * x₁), Int.lt_floor_add_one ((N : ℝ) * x₁)]
    have hw_pos0 : 0 < (a₀ : ℝ) * B 0 0 + (a₁ : ℝ) * B 1 0 := by
      have hdiff : ((a₀ : ℝ) - (N : ℝ) * x₀) * B 0 0 +
          ((a₁ : ℝ) - (N : ℝ) * x₁) * B 1 0 ≥ -K_err := by
        have h1 : |((a₀ : ℝ) - (N : ℝ) * x₀) * B 0 0| ≤ |B 0 0| := by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha₀_err
        have h2 : |((a₁ : ℝ) - (N : ℝ) * x₁) * B 1 0| ≤ |B 1 0| := by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha₁_err
        have h3 := (abs_le.mp h1).1
        have h4 := (abs_le.mp h2).1
        dsimp [K_err]; linarith [abs_nonneg (B 0 1), abs_nonneg (B 1 1)]
      have hmain : (N : ℝ) * (x₀ * B 0 0 + x₁ * B 1 0) = (N : ℝ) := by rw [hx_sol0, mul_one]
      linarith
    have hw_pos1 : 0 < (a₀ : ℝ) * B 0 1 + (a₁ : ℝ) * B 1 1 := by
      have hdiff : ((a₀ : ℝ) - (N : ℝ) * x₀) * B 0 1 +
          ((a₁ : ℝ) - (N : ℝ) * x₁) * B 1 1 ≥ -K_err := by
        have h1 : |((a₀ : ℝ) - (N : ℝ) * x₀) * B 0 1| ≤ |B 0 1| := by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha₀_err
        have h2 : |((a₁ : ℝ) - (N : ℝ) * x₁) * B 1 1| ≤ |B 1 1| := by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha₁_err
        have h3 := (abs_le.mp h1).1
        have h4 := (abs_le.mp h2).1
        dsimp [K_err]; linarith [abs_nonneg (B 0 0), abs_nonneg (B 1 0)]
      have hmain : (N : ℝ) * (x₀ * B 0 1 + x₁ * B 1 1) = (N : ℝ) := by rw [hx_sol1, mul_one]
      linarith
    have ha_ne : a₀ ≠ 0 ∨ a₁ ≠ 0 := by
      by_contra! h0
      simp [h0.1, h0.2] at hw_pos0
    let g : ℤ := (Int.gcd a₀ a₁ : ℤ)
    have hgcd_pos : 0 < Int.gcd a₀ a₁ := by
      rcases ha_ne with h | h
      · exact Int.gcd_pos_of_ne_zero_left a₁ h
      · exact Int.gcd_pos_of_ne_zero_right a₀ h
    have hg_pos : (0 : ℤ) < g := Int.natCast_pos.mpr hgcd_pos
    let p : ℤ := a₀ / g
    let q : ℤ := a₁ / g
    have hp_mul : p * g = a₀ := Int.ediv_mul_cancel (Int.gcd_dvd_left a₀ a₁)
    have hq_mul : q * g = a₁ := Int.ediv_mul_cancel (Int.gcd_dvd_right a₀ a₁)
    have hcop : Int.gcd p q = 1 := by
      have hdiv : Int.gcd (p * g) (q * g) = g.natAbs * Int.gcd p q := by
        rw [mul_comm p g, mul_comm q g, Int.gcd_mul_left]
      have hg_nat : g.natAbs = Int.gcd a₀ a₁ := by simp [g]
      rw [hp_mul, hq_mul, hg_nat] at hdiv
      have hmul_eq : Int.gcd a₀ a₁ * Int.gcd p q = Int.gcd a₀ a₁ * 1 := by
        rw [mul_one]; exact hdiv.symm
      exact mul_left_cancel₀ hgcd_pos.ne' hmul_eq
    let r : ℤ := -Int.gcdB p q
    let s : ℤ := Int.gcdA p q
    have hbez : p * s - q * r = 1 := by
      have h := Int.gcd_eq_gcd_ab p q
      rw [hcop, Nat.cast_one] at h
      dsimp [r, s]; linarith
    let u₁ : Fin 2 → ℝ := p • B 0 + q • B 1
    let v_raw : Fin 2 → ℝ := r • B 0 + s • B 1
    have hg_pos_r : (0 : ℝ) < g := by exact_mod_cast hg_pos
    have hu₁_pos0 : 0 < u₁ 0 := by
      have heq : (g : ℝ) * u₁ 0 = (a₀ : ℝ) * B 0 0 + (a₁ : ℝ) * B 1 0 := by
        dsimp [u₁]
        rw [← hp_mul, ← hq_mul]
        simp [zsmul_eq_mul]; ring
      nlinarith
    have hu₁_pos1 : 0 < u₁ 1 := by
      have heq : (g : ℝ) * u₁ 1 = (a₀ : ℝ) * B 0 1 + (a₁ : ℝ) * B 1 1 := by
        dsimp [u₁]
        rw [← hp_mul, ← hq_mul]
        simp [zsmul_eq_mul]; ring
      nlinarith
    obtain ⟨M, hM0, hM1⟩ : ∃ M : ℤ, 0 < (v_raw + M • u₁) 0 ∧ 0 < (v_raw + M • u₁) 1 := by
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((-v_raw 0) / u₁ 0)
      obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((-v_raw 1) / u₁ 1)
      let M : ℤ := (max M₀ M₁ : ℕ)
      have hM_gt0 : (-v_raw 0) / u₁ 0 < (M : ℝ) := by
        have h1 : ((max M₀ M₁ : ℕ) : ℝ) = (M : ℝ) := by dsimp [M]; simp
        rw [← h1]
        exact hM₀.trans_le (by exact_mod_cast le_max_left M₀ M₁)
      have hM_gt1 : (-v_raw 1) / u₁ 1 < (M : ℝ) := by
        have h1 : ((max M₀ M₁ : ℕ) : ℝ) = (M : ℝ) := by dsimp [M]; simp
        rw [← h1]
        exact hM₁.trans_le (by exact_mod_cast le_max_right M₀ M₁)
      refine ⟨M, ?_, ?_⟩
      · change 0 < v_raw 0 + ((M : ℤ) • u₁) 0
        rw [Pi.smul_apply, zsmul_eq_mul]
        have := (div_lt_iff₀ hu₁_pos0).mp hM_gt0
        linarith
      · change 0 < v_raw 1 + ((M : ℤ) • u₁) 1
        rw [Pi.smul_apply, zsmul_eq_mul]
        have := (div_lt_iff₀ hu₁_pos1).mp hM_gt1
        linarith
    let u₂ : Fin 2 → ℝ := v_raw + M • u₁
    have hB0_mem : B 0 ∈ Γ := hspanΓ ▸ Submodule.subset_span (Set.mem_range_self 0)
    have hB1_mem : B 1 ∈ Γ := hspanΓ ▸ Submodule.subset_span (Set.mem_range_self 1)
    have hu₁_mem : u₁ ∈ Γ :=
      add_mem (Submodule.smul_mem _ p hB0_mem) (Submodule.smul_mem _ q hB1_mem)
    have hv_mem : v_raw ∈ Γ :=
      add_mem (Submodule.smul_mem _ r hB0_mem) (Submodule.smul_mem _ s hB1_mem)
    have hu₂_mem : u₂ ∈ Γ := add_mem hv_mem (Submodule.smul_mem _ M hu₁_mem)
    have hspan_eq : Submodule.span ℤ ({u₁, u₂} : Set (Fin 2 → ℝ)) = Γ := by
      refine le_antisymm (Submodule.span_le.mpr ?_) ?_
      · rintro y (rfl | rfl) <;> assumption
      · rw [← hspanΓ, Submodule.span_le]
        rintro y ⟨i, rfl⟩
        have hv_in : v_raw ∈ Submodule.span ℤ ({u₁, u₂} : Set (Fin 2 → ℝ)) := by
          have heq : v_raw = u₂ - M • u₁ := by dsimp [u₂]; abel
          rw [heq]
          exact sub_mem (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
            (Submodule.smul_mem _ M (Submodule.subset_span (Set.mem_insert _ _)))
        have hu1_in : u₁ ∈ Submodule.span ℤ ({u₁, u₂} : Set (Fin 2 → ℝ)) :=
          Submodule.subset_span (Set.mem_insert _ _)
        fin_cases i
        · have hB0_eq : B 0 = s • u₁ - q • v_raw := by
            calc B 0 = (p * s - q * r) • B 0 := by rw [hbez, one_smul]
              _ = s • u₁ - q • v_raw := by dsimp [u₁, v_raw]; module
          change B 0 ∈ Submodule.span ℤ ({u₁, u₂} : Set (Fin 2 → ℝ))
          rw [hB0_eq]
          exact sub_mem (Submodule.smul_mem _ s hu1_in) (Submodule.smul_mem _ q hv_in)
        · have hB1_eq : B 1 = p • v_raw - r • u₁ := by
            calc B 1 = (p * s - q * r) • B 1 := by rw [hbez, one_smul]
              _ = p • v_raw - r • u₁ := by dsimp [u₁, v_raw]; module
          change B 1 ∈ Submodule.span ℤ ({u₁, u₂} : Set (Fin 2 → ℝ))
          rw [hB1_eq]
          exact sub_mem (Submodule.smul_mem _ p hv_in) (Submodule.smul_mem _ r hu1_in)
    have hlindep_u : LinearIndependent ℝ ![u₁, u₂] := by
      refine Fintype.linearIndependent_iff.mpr fun w hw ↦ ?_
      have hw' : w 0 • u₁ + w 1 • u₂ = 0 := by simpa [Fin.sum_univ_two] using hw
      have hB_comb : ((w 0 + w 1 * (M : ℝ)) * (p : ℝ) + w 1 * (r : ℝ)) • B 0 +
          ((w 0 + w 1 * (M : ℝ)) * (q : ℝ) + w 1 * (s : ℝ)) • B 1 = 0 := by
        dsimp [u₂, u₁, v_raw] at hw'
        convert hw' using 1
        module
      have hzero := Fintype.linearIndependent_iff.mp hlinB
        ![(w 0 + w 1 * (M : ℝ)) * (p : ℝ) + w 1 * (r : ℝ),
          (w 0 + w 1 * (M : ℝ)) * (q : ℝ) + w 1 * (s : ℝ)]
        (by simpa [Fin.sum_univ_two] using hB_comb)
      have h0 := hzero 0
      have h1 := hzero 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
      have hbezR : (p : ℝ) * (s : ℝ) - (q : ℝ) * (r : ℝ) = 1 := by exact_mod_cast hbez
      have hw1 : w 1 = 0 := by
        linear_combination (p : ℝ) * h1 - (q : ℝ) * h0 - w 1 * hbezR
      have hw0_mul_p : w 0 * (p : ℝ) = 0 := by
        rw [hw1] at h0; simpa using h0
      have hw0_mul_q : w 0 * (q : ℝ) = 0 := by
        rw [hw1] at h1; simpa using h1
      have hw0 : w 0 = 0 := by
        linear_combination (s : ℝ) * hw0_mul_p - (r : ℝ) * hw0_mul_q - w 0 * hbezR
      intro i; fin_cases i <;> assumption
    exact ⟨u₁, u₂, hu₁_mem, hu₂_mem, hu₁_pos0, hu₁_pos1, hM0, hM1, hspan_eq, hlindep_u⟩
  obtain ⟨u₁, u₂, hu₁Γ, hu₂Γ, hu₁0, hu₁1, hu₂0, hu₂1, hspan_u, hlindep_u⟩ := h_exists_pos
  refine ⟨liftLinearMap a b u₁, liftLinearMap a b u₂, ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases hk0 : k.val = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]; exact hu₁0
    · by_cases hk1 : k.val = 1
      · rw [show k = ⟨1, by omega⟩ from Fin.ext hk1]; exact hu₁1
      · let i : Fin n := ⟨k.val - 2, by omega⟩
        have hk_eq : k = ⟨i.val + 2, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        rw [hk_eq, liftLinearMap_add_two, liftForms_apply]
        exact add_pos (mul_pos (ha _) hu₁0) (mul_pos (hb _) hu₁1)
  · intro k
    by_cases hk0 : k.val = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]; exact hu₂0
    · by_cases hk1 : k.val = 1
      · rw [show k = ⟨1, by omega⟩ from Fin.ext hk1]; exact hu₂1
      · let i : Fin n := ⟨k.val - 2, by omega⟩
        have hk_eq : k = ⟨i.val + 2, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        rw [hk_eq, liftLinearMap_add_two, liftForms_apply]
        exact add_pos (mul_pos (ha _) hu₂0) (mul_pos (hb _) hu₂1)
  · refine Fintype.linearIndependent_iff.mpr fun w hw ↦ ?_
    have hw' : w 0 • liftLinearMap a b u₁ + w 1 • liftLinearMap a b u₂ = 0 := by
      simpa [Fin.sum_univ_two] using hw
    have hmap : liftLinearMap a b (w 0 • u₁ + w 1 • u₂) = 0 := by
      simpa [map_add, map_smul] using hw'
    have hu_comb : w 0 • u₁ + w 1 • u₂ = 0 :=
      liftLinearMap_injective a b (hmap.trans (map_zero (liftLinearMap a b)).symm)
    exact Fintype.linearIndependent_iff.mp hlindep_u w (by simpa [Fin.sum_univ_two] using hu_comb)
  · rw [liftedLattice_def, ← hspan_u, Submodule.map_span]
    simp

/-- Given linearly independent $\mathbf{v}_1, \mathbf{v}_2 \in \mathbb{R}^{n+2}$ ($n \ge 1$) with
$\mathbf{v}_1$ having strictly positive coordinates, there exists a lower corner
$b \in (\mathbb{R}^{n+2})^n$ with strictly positive coordinates such that on the entire unit product
cube $\mathbf{B} = \prod_{i=1}^n [b_{i,j}, b_{i,j} + 1]$, the $n + 2$ vectors
$(\mathbf{v}_1, \mathbf{v}_2, \mathbf{e}_1, \dots, \mathbf{e}_n)$ are $\mathbb{R}$-linearly
independent. -/
theorem exists_unitProductCube_linearIndependent {n : ℕ} (hn : 1 ≤ n)
    {v₁ v₂ : Fin (n + 2) → ℝ} (hv₁ : ∀ k, 0 < v₁ k)
    (hlindep : LinearIndependent ℝ ![v₁, v₂]) :
    ∃ b : Fin ((n + 2) - 2) → Fin (n + 2) → ℝ,
      (∀ i j, 0 < b i j) ∧
      ∀ E ∈ unitProductCube b,
        LinearIndependent ℝ (basisFamily (by omega : 3 ≤ n + 2) v₁ v₂ E) := by
  classical
  let d := n + 2
  have hd : 3 ≤ d := by omega
  let S : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (Set.range ![v₁, v₂])
  obtain ⟨T, hST⟩ := S.exists_isCompl
  have hfin_S : Module.finrank ℝ S = 2 := by
    rw [finrank_span_eq_card hlindep, Fintype.card_fin]
  have hfin_T : Module.finrank ℝ T = n := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hST
    rw [Module.finrank_fin_fun, hfin_S] at hsum
    omega
  let bT := (Module.finBasis ℝ T).reindex (finCongr hfin_T)
  let E₀ : Fin (d - 2) → (Fin d → ℝ) := fun i ↦ (bT ⟨i.val, by omega⟩ : Fin d → ℝ)
  have hsum_basis : ∀ (E : Fin (d - 2) → Fin d → ℝ) (w : Fin d → ℝ),
      ∑ k : Fin d, w k • basisFamily hd v₁ v₂ E k =
        w ⟨0, by omega⟩ • v₁ + w ⟨1, by omega⟩ • v₂ +
          ∑ i : Fin (d - 2), w ⟨i.val + 2, by omega⟩ • E i := by
    intro E w
    have hd_eq : d = (d - 2) + 2 := by omega
    have h1 : ∀ (m : ℕ) (hdm : d = m + 2),
        ∑ k : Fin (m + 2), w ⟨k.val, by omega⟩ • basisFamily hd v₁ v₂ E ⟨k.val, by omega⟩ =
        w ⟨0, by omega⟩ • basisFamily hd v₁ v₂ E ⟨0, by omega⟩ +
        w ⟨1, by omega⟩ • basisFamily hd v₁ v₂ E ⟨1, by omega⟩ +
        ∑ i : Fin m, w ⟨i.val + 2, by omega⟩ • basisFamily hd v₁ v₂ E ⟨i.val + 2, by omega⟩ := by
      intro m hdm
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
      have h0 : (⟨↑(0 : Fin (m + 2)), by omega⟩ : Fin d) = ⟨0, by omega⟩ := by
        apply Fin.ext; simp
      have h1' : (⟨↑(Fin.succ (0 : Fin (m + 1))), by omega⟩ : Fin d) = ⟨1, by omega⟩ := by
        apply Fin.ext; simp
      rw [h0, h1']
      simp only [Fin.val_succ, add_assoc]
    have hsub : ∑ k : Fin d, w k • basisFamily hd v₁ v₂ E k =
        ∑ k : Fin ((d - 2) + 2),
          w ⟨k.val, by omega⟩ • basisFamily hd v₁ v₂ E ⟨k.val, by omega⟩ := by
      refine Finset.sum_bij (fun k _ ↦ ⟨k.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun a b _ _ h ↦ Fin.ext (congrArg Fin.val h))
        (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsub, h1 (d - 2) hd_eq, basisFamily_zero, basisFamily_one]
    simp only [basisFamily_add_two]
  have hlindep_B₀ : LinearIndependent ℝ (basisFamily hd v₁ v₂ E₀) := by
    refine Fintype.linearIndependent_iff.mpr fun w hw ↦ ?_
    rw [hsum_basis E₀ w] at hw
    let uS : Fin d → ℝ := w ⟨0, by omega⟩ • v₁ + w ⟨1, by omega⟩ • v₂
    let uT : Fin d → ℝ := ∑ i : Fin (d - 2), w ⟨i.val + 2, by omega⟩ • E₀ i
    have huS : uS ∈ S := add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have huT : uT ∈ T := Submodule.sum_mem T fun i _ ↦
      Submodule.smul_mem T _ (bT ⟨i.val, by omega⟩).2
    have hsum0 : uS + uT = 0 := hw
    have huST : uS = 0 ∧ uT = 0 := by
      have huS_eq : uS = -uT := eq_neg_of_add_eq_zero_left hsum0
      have huS_T : uS ∈ T := huS_eq ▸ T.neg_mem huT
      have h0 : uS = 0 := (Submodule.mem_bot ℝ).mp (hST.disjoint.le_bot ⟨huS, huS_T⟩)
      exact ⟨h0, by rw [h0, zero_add] at hsum0; exact hsum0⟩
    have hw01 := Fintype.linearIndependent_iff.mp hlindep ![w ⟨0, by omega⟩, w ⟨1, by omega⟩]
      (by simpa [Fin.sum_univ_two, uS] using huST.1)
    have hw_T : ∀ i : Fin (d - 2), w ⟨i.val + 2, by omega⟩ = 0 := by
      have huT_coe : (∑ i : Fin n, w ⟨i.val + 2, by omega⟩ • bT i : T) = 0 := by
        apply Subtype.ext
        have : ∑ i : Fin n, w ⟨i.val + 2, by omega⟩ • (bT i : Fin d → ℝ) = uT := by
          dsimp [uT, E₀]
          refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun i₁ i₂ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ ↦ rfl)
        simpa [huST.2] using this
      have hlinT := Fintype.linearIndependent_iff.mp bT.linearIndependent
        (fun i : Fin n ↦ w ⟨i.val + 2, by omega⟩) huT_coe
      intro i; exact hlinT ⟨i.val, by omega⟩
    intro k
    by_cases hk0 : k.val = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]; exact hw01 0
    · by_cases hk1 : k.val = 1
      · rw [show k = ⟨1, by omega⟩ from Fin.ext hk1]; exact hw01 1
      · let i : Fin (d - 2) := ⟨k.val - 2, by omega⟩
        have hk_eq : k = ⟨i.val + 2, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        rw [hk_eq]
        exact hw_T i
  let B₀ : Module.Basis (Fin d) ℝ (Fin d → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hlindep_B₀ (by simp)
  have hB₀_apply : ∀ k : Fin d, B₀ k = basisFamily hd v₁ v₂ E₀ k := fun k ↦ by
    dsimp [B₀]; rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  let C_coord : ℝ := (∑ j : Fin d, ∑ k : Fin d, |B₀.coord k (Pi.single j 1)|) + 1
  have hC_pos : 0 < C_coord := by positivity
  have hcoord_le : ∀ (k : Fin d) (x : Fin d → ℝ), |B₀.coord k x| ≤ C_coord * ‖x‖ := by
    intro k x
    have hx : x = ∑ j : Fin d, x j • Pi.single j (1 : ℝ) := by ext m; simp [Pi.single_apply]
    have hmap : B₀.coord k x = ∑ j : Fin d, x j * B₀.coord k (Pi.single j 1) := by
      conv_lhs => rw [hx]
      simp [map_sum, map_smul, smul_eq_mul]
    rw [hmap]
    calc |∑ j : Fin d, x j * B₀.coord k (Pi.single j 1)|
        ≤ ∑ j : Fin d, |x j * B₀.coord k (Pi.single j 1)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |x j| * |B₀.coord k (Pi.single j 1)| :=
          Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin d, ‖x‖ * |B₀.coord k (Pi.single j 1)| :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (norm_le_pi_norm x j) (abs_nonneg _)
      _ = ‖x‖ * ∑ j : Fin d, |B₀.coord k (Pi.single j 1)| := by
          rw [← Finset.mul_sum]
      _ = (∑ j : Fin d, |B₀.coord k (Pi.single j 1)|) * ‖x‖ := by ring
      _ ≤ C_coord * ‖x‖ := by
          gcongr
          have h1 : ∑ j : Fin d, |B₀.coord k (Pi.single j 1)| ≤
              ∑ j : Fin d, ∑ k' : Fin d, |B₀.coord k' (Pi.single j 1)| := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact Finset.single_le_sum (f := fun k' : Fin d ↦ |B₀.coord k' (Pi.single j 1)|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
          dsimp [C_coord]; linarith
  let M : ℝ := ((d : ℝ) + 1) * C_coord + 1
  have hM_pos : 0 < M := by positivity
  let m_v1 : ℝ := Finset.univ.inf' Finset.univ_nonempty v₁
  have hm_v1_pos : 0 < m_v1 := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hv₁ j
  have hv₁_ge_m : ∀ j : Fin d, m_v1 ≤ v₁ j := fun j ↦ Finset.inf'_le v₁ (Finset.mem_univ j)
  let hfin_d2 : Nonempty (Fin (d - 2)) := ⟨⟨0, by omega⟩⟩
  let max_neg : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin (d - 2) ↦
    Finset.univ.sup' Finset.univ_nonempty fun j : Fin d ↦ |M * E₀ i j| + 1
  let K_shift : ℝ := max_neg / m_v1 + 1
  have hK_shift_pos : 0 < K_shift := by
    have : 0 ≤ max_neg := by
      let i₀ : Fin (d - 2) := ⟨0, by omega⟩
      let j₀ : Fin d := ⟨0, by omega⟩
      have h1 : 0 ≤ |M * E₀ i₀ j₀| + 1 := by positivity
      have h2 : |M * E₀ i₀ j₀| + 1 ≤ max_neg :=
        (Finset.le_sup' (fun j ↦ |M * E₀ i₀ j| + 1) (Finset.mem_univ j₀)).trans
          (Finset.le_sup' (fun i ↦ Finset.univ.sup' Finset.univ_nonempty
            fun j ↦ |M * E₀ i j| + 1) (Finset.mem_univ i₀))
      exact h1.trans h2
    positivity
  let b : Fin (d - 2) → Fin d → ℝ := fun i j ↦ M * E₀ i j + K_shift * v₁ j
  refine ⟨b, fun i j ↦ ?_, fun E hE ↦ ?_⟩
  · have h_abs_le : |M * E₀ i j| + 1 ≤ max_neg :=
      (Finset.le_sup' (fun j' ↦ |M * E₀ i j'| + 1) (Finset.mem_univ j)).trans
        (Finset.le_sup' (fun i' ↦ Finset.univ.sup' Finset.univ_nonempty
          fun j' ↦ |M * E₀ i' j'| + 1) (Finset.mem_univ i))
    have hKv : max_neg < K_shift * v₁ j := by
      have h1 : max_neg / m_v1 < K_shift := by dsimp [K_shift]; linarith
      have h2 : max_neg < K_shift * m_v1 := (div_lt_iff₀ hm_v1_pos).mp h1
      have h3 : K_shift * m_v1 ≤ K_shift * v₁ j :=
        mul_le_mul_of_nonneg_left (hv₁_ge_m j) hK_shift_pos.le
      exact h2.trans_le h3
    have h_neg : -(|M * E₀ i j| + 1) ≤ M * E₀ i j := by linarith [neg_abs_le (M * E₀ i j)]
    dsimp [b]; linarith
  · refine Fintype.linearIndependent_iff.mpr fun w hw ↦ ?_
    rw [hsum_basis E w] at hw
    let δ : Fin (d - 2) → Fin d → ℝ := fun i ↦ E i - (M • E₀ i + K_shift • v₁)
    have hδ_norm : ∀ i : Fin (d - 2), ‖δ i‖ ≤ 1 := fun i ↦ by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
      have hEj := hE i j
      rw [Real.norm_eq_abs, abs_le]
      dsimp [δ, b] at hEj ⊢
      exact ⟨by linarith [hEj.1], by linarith [hEj.2]⟩
    have h_decomp : (w ⟨0, by omega⟩ + K_shift * ∑ i : Fin (d - 2), w ⟨i.val + 2, by omega⟩) • v₁ +
        w ⟨1, by omega⟩ • v₂ +
        ∑ i : Fin (d - 2), (M * w ⟨i.val + 2, by omega⟩) • E₀ i +
        ∑ i : Fin (d - 2), w ⟨i.val + 2, by omega⟩ • δ i = 0 := by
      calc (w ⟨0, by omega⟩ + K_shift * ∑ i : Fin (d - 2), w ⟨i.val + 2, by omega⟩) • v₁ +
              w ⟨1, by omega⟩ • v₂ +
              ∑ i : Fin (d - 2), (M * w ⟨i.val + 2, by omega⟩) • E₀ i +
              ∑ i : Fin (d - 2), w ⟨i.val + 2, by omega⟩ • δ i
          = w ⟨0, by omega⟩ • v₁ + w ⟨1, by omega⟩ • v₂ +
              ∑ i : Fin (d - 2), w ⟨i.val + 2, by omega⟩ • (M • E₀ i + K_shift • v₁ + δ i) := by
            simp only [smul_add, Finset.sum_add_distrib, smul_smul]
            have hs1 : (K_shift * ∑ i : Fin (d - 2), w ⟨i.val + 2, by omega⟩) • v₁ =
                ∑ i : Fin (d - 2), (w ⟨i.val + 2, by omega⟩ * K_shift) • v₁ := by
              rw [Finset.mul_sum, Finset.sum_smul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [mul_comm]
            have hs2 : ∑ i : Fin (d - 2), (M * w ⟨i.val + 2, by omega⟩) • E₀ i =
                ∑ i : Fin (d - 2), (w ⟨i.val + 2, by omega⟩ * M) • E₀ i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [mul_comm]
            rw [add_smul, hs1, hs2]
            abel
        _ = w ⟨0, by omega⟩ • v₁ + w ⟨1, by omega⟩ • v₂ +
              ∑ i : Fin (d - 2), w ⟨i.val + 2, by omega⟩ • E i := by
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp [δ]; rw [add_sub_cancel]
        _ = 0 := hw
    have hcoord_zero_v1 : ∀ i : Fin (d - 2), B₀.coord ⟨i.val + 2, by omega⟩ v₁ = 0 := fun i ↦ by
      have hv1_eq : v₁ = B₀ ⟨0, by omega⟩ := by
        rw [hB₀_apply]; exact (basisFamily_zero hd v₁ v₂ E₀).symm
      rw [hv1_eq, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs with h
      · exfalso; have hval := congrArg Fin.val h; simp at hval
      · rfl
    have hcoord_zero_v2 : ∀ i : Fin (d - 2), B₀.coord ⟨i.val + 2, by omega⟩ v₂ = 0 := fun i ↦ by
      have hv2_eq : v₂ = B₀ ⟨1, by omega⟩ := by
        rw [hB₀_apply]; exact (basisFamily_one hd v₁ v₂ E₀).symm
      rw [hv2_eq, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs with h
      · exfalso; have hval := congrArg Fin.val h; simp at hval
      · rfl
    have hcoord_E0 : ∀ i r : Fin (d - 2),
        B₀.coord ⟨i.val + 2, by omega⟩ (E₀ r) = if i = r then 1 else 0 := fun i r ↦ by
      have hEr_eq : E₀ r = B₀ ⟨r.val + 2, by omega⟩ := by
        rw [hB₀_apply]; exact (basisFamily_add_two hd v₁ v₂ E₀ r).symm
      rw [hEr_eq, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; ext
        have hval := congrArg Fin.val h1
        dsimp at hval
        exact (Nat.add_right_cancel hval).symm
      · exfalso; apply h1; subst h2; rfl
      · rfl
    have hw_tail : ∀ i : Fin (d - 2), w ⟨i.val + 2, by omega⟩ = 0 := by
      let W_max : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        fun i : Fin (d - 2) ↦ |w ⟨i.val + 2, by omega⟩|
      have hW_ge : ∀ i : Fin (d - 2), |w ⟨i.val + 2, by omega⟩| ≤ W_max := fun i ↦
        Finset.le_sup' (fun i' : Fin (d - 2) ↦ |w ⟨i'.val + 2, by omega⟩|) (Finset.mem_univ i)
      have hW_bd : ∀ i : Fin (d - 2), M * |w ⟨i.val + 2, by omega⟩| ≤
          ((d - 2 : ℕ) : ℝ) * C_coord * W_max := by
        intro i
        have h_app := congrArg (B₀.coord ⟨i.val + 2, by omega⟩) h_decomp
        simp only [map_add, map_smul, map_sum, map_zero, smul_eq_mul, hcoord_zero_v1 i,
          hcoord_zero_v2 i, mul_zero, zero_add, hcoord_E0 i, mul_ite, mul_one,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h_app
        have heq_M : M * w ⟨i.val + 2, by omega⟩ =
            -(∑ r : Fin (d - 2),
              w ⟨r.val + 2, by omega⟩ * B₀.coord ⟨i.val + 2, by omega⟩ (δ r)) := by
          linarith
        calc M * |w ⟨i.val + 2, by omega⟩| = |M * w ⟨i.val + 2, by omega⟩| := by
              rw [abs_mul, abs_of_pos hM_pos]
          _ = |∑ r : Fin (d - 2), w ⟨r.val + 2, by omega⟩ *
                B₀.coord ⟨i.val + 2, by omega⟩ (δ r)| := by rw [heq_M, abs_neg]
          _ ≤ ∑ r : Fin (d - 2), |w ⟨r.val + 2, by omega⟩ *
                B₀.coord ⟨i.val + 2, by omega⟩ (δ r)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ r : Fin (d - 2), |w ⟨r.val + 2, by omega⟩| *
                |B₀.coord ⟨i.val + 2, by omega⟩ (δ r)| :=
              Finset.sum_congr rfl fun r _ ↦ abs_mul _ _
          _ ≤ ∑ _r : Fin (d - 2), W_max * C_coord := by
              refine Finset.sum_le_sum fun r _ ↦ mul_le_mul (hW_ge r) ?_ (abs_nonneg _) ?_
              · exact (hcoord_le _ (δ r)).trans (mul_le_of_le_one_right hC_pos.le (hδ_norm r))
              · exact (abs_nonneg _).trans (hW_ge r)
          _ = ((d - 2 : ℕ) : ℝ) * C_coord * W_max := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      have hW_max_bd : M * W_max ≤ ((d - 2 : ℕ) : ℝ) * C_coord * W_max := by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
          (fun i : Fin (d - 2) ↦ |w ⟨i.val + 2, by omega⟩|)
        change M * (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          fun i : Fin (d - 2) ↦ |w ⟨i.val + 2, by omega⟩|) ≤ _
        rw [hi₀]; exact hW_bd i₀
      have hW0 : W_max = 0 := by
        by_contra hne
        have hW_pos : 0 < W_max := lt_of_le_of_ne
          ((abs_nonneg _).trans (hW_ge ⟨0, by omega⟩)) (Ne.symm hne)
        have h_dm2 : ((d - 2 : ℕ) : ℝ) < (d : ℝ) + 1 := by
          exact_mod_cast (by omega : d - 2 < d + 1)
        have hM_gt : ((d - 2 : ℕ) : ℝ) * C_coord < M := by
          dsimp [M]; nlinarith
        have : ((d - 2 : ℕ) : ℝ) * C_coord * W_max < M * W_max :=
          mul_lt_mul_of_pos_right hM_gt hW_pos
        linarith
      intro i
      exact abs_eq_zero.mp (le_antisymm (hW_ge i |>.trans hW0.le) (abs_nonneg _))
    have hw_front : w ⟨0, by omega⟩ • v₁ + w ⟨1, by omega⟩ • v₂ = 0 := by
      simpa [hw_tail] using hw
    have hw01 := Fintype.linearIndependent_iff.mp hlindep ![w ⟨0, by omega⟩, w ⟨1, by omega⟩]
      (by simpa [Fin.sum_univ_two] using hw_front)
    intro k
    by_cases hk0 : k.val = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]; exact hw01 0
    · by_cases hk1 : k.val = 1
      · rw [show k = ⟨1, by omega⟩ from Fin.ext hk1]; exact hw01 1
      · let i : Fin (d - 2) := ⟨k.val - 2, by omega⟩
        have hk_eq : k = ⟨i.val + 2, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        rw [hk_eq]
        exact hw_tail i

/-! ### Section 5, Lemma 5: Diophantine exponents of $\Lambda_{\mathbf{E}}$ reduce to
$(\Gamma, \mathbf{L})$ -/

private theorem span_pair_eq_liftedLattice_image {n : ℕ} {a b : Fin n → ℝ}
    (Γ : Submodule ℤ (Fin 2 → ℝ)) {v₁ v₂ : Fin (n + 2) → ℝ}
    (hspan_L : liftedLattice a b Γ = Submodule.span ℤ {v₁, v₂}) (x : Fin (n + 2) → ℝ) :
    x ∈ Submodule.span ℤ ({v₁, v₂} : Set (Fin (n + 2) → ℝ)) ↔
      ∃ y ∈ Γ, x = liftLinearMap a b y := by
  rw [← hspan_L, liftedLattice_def, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, hyx.symm⟩, fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, hyx.symm⟩⟩

private theorem liftedLattice_subset_complementLattice {n : ℕ} {a b : Fin n → ℝ}
    (Γ : Submodule ℤ (Fin 2 → ℝ)) {v₁ v₂ : Fin (n + 2) → ℝ}
    (hspan_L : liftedLattice a b Γ = Submodule.span ℤ {v₁, v₂})
    (E : Fin ((n + 2) - 2) → Fin (n + 2) → ℝ) :
    ∀ y ∈ Γ, liftLinearMap a b y ∈ complementLattice v₁ v₂ E := by
  intro y hy
  have hmem : liftLinearMap a b y ∈ Submodule.span ℤ ({v₁, v₂} : Set (Fin (n + 2) → ℝ)) :=
    (span_pair_eq_liftedLattice_image Γ hspan_L _).mpr ⟨y, hy, rfl⟩
  rw [complementLattice_def]
  exact Submodule.span_mono Set.subset_union_right hmem

/-- **Lemma 5**: Let $d = n + 2 \ge 3$ ($n \ge 1$), $0 < a_i, b_i <
1/2$, $\Gamma \subseteq \mathbb{R}^2$ a full-rank lattice, $\mathbf{L}$ the associated linear
forms, and $\Lambda_\mathbf{E} = \mathbb{Z}\mathbf{e}_1 + \dots + \mathbb{Z}\mathbf{e}_n +
\mathbb{Z}\mathbf{v}_1 + \mathbb{Z}\mathbf{v}_2$ where $(\mathbf{v}_1, \mathbf{v}_2)$ is a
$\mathbb{Z}$-basis of $\Gamma_\mathcal{L} = L\Gamma$. Assume there exist $\varepsilon > 0$ and
$c > 0$ such that $\Pi(\mathbf{v}) > c / \log^{1+\varepsilon}(1 + \|\mathbf{v}\|)$ for all
$\mathbf{v} \in \Lambda_\mathbf{E} \setminus \Gamma_\mathcal{L}$. Then
$\omega(\Lambda_\mathbf{E}) = \max(0, \omega_\mathbf{L}(\Gamma))$ and
$\bar\omega(\Lambda_\mathbf{E}) = \max(0, \bar\omega_\mathbf{L}(\Gamma))$. -/
theorem diophantineExponent_complementLattice_eq_max {n : ℕ} (hn : 1 ≤ n)
    {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1 / 2) (hb : ∀ i, 0 < b i ∧ b i < 1 / 2)
    (Γ : Submodule ℤ (Fin 2 → ℝ)) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {v₁ v₂ : Fin (n + 2) → ℝ} (hspan_L : liftedLattice a b Γ = Submodule.span ℤ {v₁, v₂})
    (E : Fin ((n + 2) - 2) → Fin (n + 2) → ℝ)
    (hlindep : LinearIndependent ℝ (basisFamily (by omega : 3 ≤ n + 2) v₁ v₂ E))
    (hbad : ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ v ∈ complementLattice v₁ v₂ E, v ∉ Submodule.span ℤ ({v₁, v₂} : Set (Fin (n + 2) → ℝ)) →
        c / (Real.log (1 + ‖v‖)) ^ (1 + ε) < coordGeomMean v) :
    let _ := discreteTopology_complementLattice (by omega : 3 ≤ n + 2) hlindep
    diophantineExponent (complementLattice v₁ v₂ E) =
      max (0 : EReal) (formsDiophantineExponent (liftForms a b) Γ) := by
  classical
  let _ := discreteTopology_complementLattice (by omega : 3 ≤ n + 2) hlindep
  have _ : IsZLattice ℝ (complementLattice v₁ v₂ E) :=
    isZLattice_complementLattice (by omega : 3 ≤ n + 2) hlindep
  let Λ := complementLattice v₁ v₂ E
  let L := liftForms a b
  obtain ⟨ε, c, hε, hc, hbad_v⟩ := hbad
  have hlog_littleO : ∀ γ : ℝ, 0 < γ →
      (fun t : ℝ ↦ (Real.log (1 + t)) ^ (1 + ε)) =o[Filter.atTop] (fun t : ℝ ↦ t ^ γ) := by
    intro γ hγ
    have h1 := isLittleO_log_rpow_rpow_atTop (1 + ε) hγ
    have h2 := h1.comp_tendsto
      (Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ) tendsto_id)
    have h3 : (fun t : ℝ ↦ (1 + t) ^ γ) =O[Filter.atTop] (fun t : ℝ ↦ t ^ γ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨2 ^ γ, (Filter.eventually_ge_atTop 1).mono fun t ht ↦ ?_⟩
      have hp1 : 0 ≤ (1 + t) ^ γ := Real.rpow_nonneg (by positivity) _
      have hpt : 0 ≤ t ^ γ := Real.rpow_nonneg (by positivity) _
      rw [Real.norm_of_nonneg hp1, Real.norm_of_nonneg hpt,
        ← Real.mul_rpow zero_le_two (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hγ.le
    exact (h2.congr' (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun _ ↦ rfl)).trans_isBigO h3
  obtain ⟨y₀, hy₀Γ, hy₀_ne⟩ := exists_ne_zero_mem_of_isZLattice (by decide : 1 ≤ 2) Γ
  have hy₀_norm : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀_ne
  let T₀ : ℝ := max ‖y₀‖ 1
  have hpsi_le_forms : ∀ t ≥ T₀, irrationalityMeasure Λ t ≤ formsIrrationalityMeasure L Γ t := by
    intro t ht
    have hne : {y : Fin 2 → ℝ | y ∈ Γ ∧ 0 < ‖y‖ ∧ ‖y‖ ≤ t}.Nonempty :=
      ⟨y₀, hy₀Γ, hy₀_norm, (le_max_left _ _).trans ht⟩
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨y, ⟨hyΓ, hypos, hyle⟩, rfl⟩
    rw [← coordGeomMean_liftLinearMap a b y]
    refine irrationalityMeasure_le_of_mem
      (liftedLattice_subset_complementLattice Γ hspan_L E y hyΓ) ?_ ?_
    · rwa [norm_liftLinearMap ha hb]
    · rwa [norm_liftLinearMap ha hb]
  have h_dichotomy : ∀ t ≥ T₀,
      irrationalityMeasure Λ t = formsIrrationalityMeasure L Γ t ∨
        c / (Real.log (1 + t)) ^ (1 + ε) < irrationalityMeasure Λ t := by
    intro t ht
    have h_shell_ne : {v : Fin (n + 2) → ℝ | v ∈ Λ ∧ 0 < ‖v‖ ∧ ‖v‖ ≤ t}.Nonempty := by
      refine ⟨liftLinearMap a b y₀,
        liftedLattice_subset_complementLattice Γ hspan_L E y₀ hy₀Γ, ?_, ?_⟩
      · rwa [norm_liftLinearMap ha hb]
      · rw [norm_liftLinearMap ha hb]; exact (le_max_left _ _).trans ht
    obtain ⟨v, hvΛ, hvpos, hvle, hv_eq⟩ :=
      exists_mem_eq_irrationalityMeasure_of_nonempty Λ h_shell_ne
    by_cases hv_in : v ∈ Submodule.span ℤ ({v₁, v₂} : Set (Fin (n + 2) → ℝ))
    · left
      rw [span_pair_eq_liftedLattice_image Γ hspan_L v] at hv_in
      obtain ⟨y, hyΓ, rfl⟩ := hv_in
      refine le_antisymm (hpsi_le_forms t ht) ?_
      rw [← hv_eq, coordGeomMean_liftLinearMap]
      refine formsIrrationalityMeasure_le_of_mem hyΓ ?_ ?_
      · rwa [← norm_liftLinearMap ha hb y]
      · rwa [← norm_liftLinearMap ha hb y]
    · right
      rw [← hv_eq]
      have hbad_pt := hbad_v v hvΛ hv_in
      have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
      have hlogv_pos : 0 < Real.log (1 + ‖v‖) := Real.log_pos (by linarith)
      have hlog_le : Real.log (1 + ‖v‖) ≤ Real.log (1 + t) :=
        Real.log_le_log (by linarith) (by linarith)
      have hpow_le : (Real.log (1 + ‖v‖)) ^ (1 + ε) ≤ (Real.log (1 + t)) ^ (1 + ε) :=
        Real.rpow_le_rpow hlogv_pos.le hlog_le (by positivity)
      have hdiv_le : c / (Real.log (1 + t)) ^ (1 + ε) ≤ c / (Real.log (1 + ‖v‖)) ^ (1 + ε) :=
        div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos hlogv_pos _) hpow_le
      exact hdiv_le.trans_lt hbad_pt
  have h_zero_le_Λ : (0 : EReal) ≤ diophantineExponent Λ :=
    zero_le_diophantineExponent (by omega : 1 ≤ n + 2) Λ
  have h_forms_le_Λ : formsDiophantineExponent L Γ ≤ diophantineExponent Λ := by
    rw [formsDiophantineExponent_def, diophantineExponent_def]
    refine sSup_le fun e ⟨γ, hγ, he⟩ ↦ ?_
    subst he
    refine le_sSup ⟨γ, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, liminf_rpow_mul_irrationalityMeasure_lt_top_iff]
    rw [Set.mem_ofPred_eq, liminf_rpow_mul_formsIrrationalityMeasure_lt_top_iff] at hγ
    obtain ⟨C, hCpos, hfreq⟩ := hγ
    refine ⟨C, hCpos, fun T ↦ ?_⟩
    obtain ⟨t, ht, htle⟩ := hfreq (max T T₀)
    have htT₀ : T₀ ≤ t := (le_max_right T T₀).trans ht
    have ht_pos : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) htT₀
    refine ⟨t, (le_max_left T T₀).trans ht, ?_⟩
    calc t ^ γ * irrationalityMeasure Λ t
        ≤ t ^ γ * formsIrrationalityMeasure L Γ t :=
          mul_le_mul_of_nonneg_left (hpsi_le_forms t htT₀) (Real.rpow_nonneg ht_pos.le γ)
      _ ≤ C := htle
  refine le_antisymm ?_ (max_le h_zero_le_Λ h_forms_le_Λ)
  rw [diophantineExponent_def]
  refine sSup_le fun e ⟨γ, hγ, he⟩ ↦ ?_
  subst he
  by_cases hγ_pos : γ ≤ 0
  · exact le_trans (EReal.coe_le_coe_iff.mpr hγ_pos) (le_max_left _ _)
  · push Not at hγ_pos
    rw [Set.mem_ofPred_eq, liminf_rpow_mul_irrationalityMeasure_lt_top_iff] at hγ
    obtain ⟨C, hCpos, hfreq⟩ := hγ
    obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp ((hlog_littleO γ hγ_pos).bound
      (show 0 < c / (2 * C) by positivity))
    refine le_trans ?_ (le_max_right _ _)
    rw [formsDiophantineExponent_def]
    refine le_sSup ⟨γ, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, liminf_rpow_mul_formsIrrationalityMeasure_lt_top_iff]
    refine ⟨C, hCpos, fun T ↦ ?_⟩
    let T' : ℝ := max T (max T₀ (max T₁ 1))
    obtain ⟨t, ht, htle⟩ := hfreq T'
    have htT : T ≤ t := (le_max_left _ _).trans ht
    have htT₀ : T₀ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
    have htT₁ : T₁ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ht))
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ht))
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    rcases h_dichotomy t htT₀ with heq | hgt_log
    · exact ⟨t, htT, by rwa [← heq]⟩
    · exfalso
      have hbd := hT₁ t htT₁
      have hlogp : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
      have hp1 : 0 ≤ (Real.log (1 + t)) ^ (1 + ε) := Real.rpow_nonneg hlogp.le _
      have hp2 : 0 ≤ t ^ γ := Real.rpow_nonneg ht_pos.le _
      rw [Real.norm_of_nonneg hp1, Real.norm_of_nonneg hp2] at hbd
      have h2C_le : 2 * C ≤ t ^ γ * (c / (Real.log (1 + t)) ^ (1 + ε)) := by
        have hpos_den : 0 < (Real.log (1 + t)) ^ (1 + ε) := Real.rpow_pos_of_pos hlogp _
        have hmul1 : (Real.log (1 + t)) ^ (1 + ε) * (2 * C) ≤ c * t ^ γ := by
          have h1 : (Real.log (1 + t)) ^ (1 + ε) ≤ (c / (2 * C)) * t ^ γ := hbd
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * C)
          have h3 : (c / (2 * C)) * t ^ γ * (2 * C) = c * t ^ γ := by
            field_simp [hCpos.ne']
          linarith
        rw [mul_div_assoc', le_div_iff₀ hpos_den]
        linarith
      have hlt_C : C < t ^ γ * irrationalityMeasure Λ t := by
        have h1 : t ^ γ * (c / (Real.log (1 + t)) ^ (1 + ε)) < t ^ γ * irrationalityMeasure Λ t :=
          mul_lt_mul_of_pos_left hgt_log (Real.rpow_pos_of_pos ht_pos _)
        linarith
      linarith

/-- Weak uniform exponent half of **Lemma 5**: under the same
hypotheses, $\bar\omega(\Lambda_\mathbf{E}) = \max(0, \bar\omega_\mathbf{L}(\Gamma))$. -/
theorem weakUniformExponent_complementLattice_eq_max {n : ℕ} (hn : 1 ≤ n)
    {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1 / 2) (hb : ∀ i, 0 < b i ∧ b i < 1 / 2)
    (Γ : Submodule ℤ (Fin 2 → ℝ)) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {v₁ v₂ : Fin (n + 2) → ℝ} (hspan_L : liftedLattice a b Γ = Submodule.span ℤ {v₁, v₂})
    (E : Fin ((n + 2) - 2) → Fin (n + 2) → ℝ)
    (hlindep : LinearIndependent ℝ (basisFamily (by omega : 3 ≤ n + 2) v₁ v₂ E))
    (hbad : ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ v ∈ complementLattice v₁ v₂ E, v ∉ Submodule.span ℤ ({v₁, v₂} : Set (Fin (n + 2) → ℝ)) →
        c / (Real.log (1 + ‖v‖)) ^ (1 + ε) < coordGeomMean v) :
    let _ := discreteTopology_complementLattice (by omega : 3 ≤ n + 2) hlindep
    weakUniformExponent (complementLattice v₁ v₂ E) =
      max (0 : EReal) (formsWeakUniformExponent (liftForms a b) Γ) := by
  classical
  let _ := discreteTopology_complementLattice (by omega : 3 ≤ n + 2) hlindep
  have _ : IsZLattice ℝ (complementLattice v₁ v₂ E) :=
    isZLattice_complementLattice (by omega : 3 ≤ n + 2) hlindep
  let Λ := complementLattice v₁ v₂ E
  let L := liftForms a b
  obtain ⟨ε, c, hε, hc, hbad_v⟩ := hbad
  have hlog_littleO : ∀ γ : ℝ, 0 < γ →
      (fun t : ℝ ↦ (Real.log (1 + t)) ^ (1 + ε)) =o[Filter.atTop] (fun t : ℝ ↦ t ^ γ) := by
    intro γ hγ
    have h1 := isLittleO_log_rpow_rpow_atTop (1 + ε) hγ
    have h2 := h1.comp_tendsto
      (Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ) tendsto_id)
    have h3 : (fun t : ℝ ↦ (1 + t) ^ γ) =O[Filter.atTop] (fun t : ℝ ↦ t ^ γ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨2 ^ γ, (Filter.eventually_ge_atTop 1).mono fun t ht ↦ ?_⟩
      have hp1 : 0 ≤ (1 + t) ^ γ := Real.rpow_nonneg (by positivity) _
      have hpt : 0 ≤ t ^ γ := Real.rpow_nonneg (by positivity) _
      rw [Real.norm_of_nonneg hp1, Real.norm_of_nonneg hpt,
        ← Real.mul_rpow zero_le_two (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hγ.le
    exact (h2.congr' (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun _ ↦ rfl)).trans_isBigO h3
  obtain ⟨y₀, hy₀Γ, hy₀_ne⟩ := exists_ne_zero_mem_of_isZLattice (by decide : 1 ≤ 2) Γ
  have hy₀_norm : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀_ne
  let T₀ : ℝ := max ‖y₀‖ 1
  have hpsi_le_forms : ∀ t ≥ T₀, irrationalityMeasure Λ t ≤ formsIrrationalityMeasure L Γ t := by
    intro t ht
    have hne : {y : Fin 2 → ℝ | y ∈ Γ ∧ 0 < ‖y‖ ∧ ‖y‖ ≤ t}.Nonempty :=
      ⟨y₀, hy₀Γ, hy₀_norm, (le_max_left _ _).trans ht⟩
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨y, ⟨hyΓ, hypos, hyle⟩, rfl⟩
    rw [← coordGeomMean_liftLinearMap a b y]
    refine irrationalityMeasure_le_of_mem
      (liftedLattice_subset_complementLattice Γ hspan_L E y hyΓ) ?_ ?_
    · rwa [norm_liftLinearMap ha hb]
    · rwa [norm_liftLinearMap ha hb]
  have h_dichotomy : ∀ t ≥ T₀,
      irrationalityMeasure Λ t = formsIrrationalityMeasure L Γ t ∨
        c / (Real.log (1 + t)) ^ (1 + ε) < irrationalityMeasure Λ t := by
    intro t ht
    have h_shell_ne : {v : Fin (n + 2) → ℝ | v ∈ Λ ∧ 0 < ‖v‖ ∧ ‖v‖ ≤ t}.Nonempty := by
      refine ⟨liftLinearMap a b y₀,
        liftedLattice_subset_complementLattice Γ hspan_L E y₀ hy₀Γ, ?_, ?_⟩
      · rwa [norm_liftLinearMap ha hb]
      · rw [norm_liftLinearMap ha hb]; exact (le_max_left _ _).trans ht
    obtain ⟨v, hvΛ, hvpos, hvle, hv_eq⟩ :=
      exists_mem_eq_irrationalityMeasure_of_nonempty Λ h_shell_ne
    by_cases hv_in : v ∈ Submodule.span ℤ ({v₁, v₂} : Set (Fin (n + 2) → ℝ))
    · left
      rw [span_pair_eq_liftedLattice_image Γ hspan_L v] at hv_in
      obtain ⟨y, hyΓ, rfl⟩ := hv_in
      refine le_antisymm (hpsi_le_forms t ht) ?_
      rw [← hv_eq, coordGeomMean_liftLinearMap]
      refine formsIrrationalityMeasure_le_of_mem hyΓ ?_ ?_
      · rwa [← norm_liftLinearMap ha hb y]
      · rwa [← norm_liftLinearMap ha hb y]
    · right
      rw [← hv_eq]
      have hbad_pt := hbad_v v hvΛ hv_in
      have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
      have hlogv_pos : 0 < Real.log (1 + ‖v‖) := Real.log_pos (by linarith)
      have hlog_le : Real.log (1 + ‖v‖) ≤ Real.log (1 + t) :=
        Real.log_le_log (by linarith) (by linarith)
      have hpow_le : (Real.log (1 + ‖v‖)) ^ (1 + ε) ≤ (Real.log (1 + t)) ^ (1 + ε) :=
        Real.rpow_le_rpow hlogv_pos.le hlog_le (by positivity)
      have hdiv_le : c / (Real.log (1 + t)) ^ (1 + ε) ≤ c / (Real.log (1 + ‖v‖)) ^ (1 + ε) :=
        div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos hlogv_pos _) hpow_le
      exact hdiv_le.trans_lt hbad_pt
  have h_zero_le_Λ : (0 : EReal) ≤ weakUniformExponent Λ :=
    zero_le_weakUniformExponent (by omega : 1 ≤ n + 2) Λ
  have h_forms_le_Λ : formsWeakUniformExponent L Γ ≤ weakUniformExponent Λ := by
    rw [formsWeakUniformExponent_def, weakUniformExponent_def]
    refine sSup_le fun e ⟨γ, hγ, he⟩ ↦ ?_
    subst he
    refine le_sSup ⟨γ, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, limsup_rpow_mul_irrationalityMeasure_lt_top_iff]
    rw [Set.mem_ofPred_eq, limsup_rpow_mul_formsIrrationalityMeasure_lt_top_iff] at hγ
    obtain ⟨C, hCpos, T, hT⟩ := hγ
    refine ⟨C, hCpos, max T T₀, fun t ht ↦ ?_⟩
    have htT₀ : T₀ ≤ t := (le_max_right T T₀).trans ht
    have ht_pos : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) htT₀
    calc t ^ γ * irrationalityMeasure Λ t
        ≤ t ^ γ * formsIrrationalityMeasure L Γ t :=
          mul_le_mul_of_nonneg_left (hpsi_le_forms t htT₀) (Real.rpow_nonneg ht_pos.le γ)
      _ ≤ C := hT t ((le_max_left T T₀).trans ht)
  refine le_antisymm ?_ (max_le h_zero_le_Λ h_forms_le_Λ)
  rw [weakUniformExponent_def]
  refine sSup_le fun e ⟨γ, hγ, he⟩ ↦ ?_
  subst he
  by_cases hγ_pos : γ ≤ 0
  · exact le_trans (EReal.coe_le_coe_iff.mpr hγ_pos) (le_max_left _ _)
  · push Not at hγ_pos
    rw [Set.mem_ofPred_eq, limsup_rpow_mul_irrationalityMeasure_lt_top_iff] at hγ
    obtain ⟨C, hCpos, T, hT⟩ := hγ
    obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp ((hlog_littleO γ hγ_pos).bound
      (show 0 < c / (2 * C) by positivity))
    refine le_trans ?_ (le_max_right _ _)
    rw [formsWeakUniformExponent_def]
    refine le_sSup ⟨γ, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, limsup_rpow_mul_formsIrrationalityMeasure_lt_top_iff]
    refine ⟨C, hCpos, max T (max T₀ (max T₁ 1)), fun t ht ↦ ?_⟩
    have htT : T ≤ t := (le_max_left _ _).trans ht
    have htT₀ : T₀ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
    have htT₁ : T₁ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ht))
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ht))
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    rcases h_dichotomy t htT₀ with heq | hgt_log
    · exact heq ▸ hT t htT
    · exfalso
      have hle := hT t htT
      have hbd := hT₁ t htT₁
      have hlogp : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
      have hp1 : 0 ≤ (Real.log (1 + t)) ^ (1 + ε) := Real.rpow_nonneg hlogp.le _
      have hp2 : 0 ≤ t ^ γ := Real.rpow_nonneg ht_pos.le _
      rw [Real.norm_of_nonneg hp1, Real.norm_of_nonneg hp2] at hbd
      have h2C_le : 2 * C ≤ t ^ γ * (c / (Real.log (1 + t)) ^ (1 + ε)) := by
        have hpos_den : 0 < (Real.log (1 + t)) ^ (1 + ε) := Real.rpow_pos_of_pos hlogp _
        have hmul1 : (Real.log (1 + t)) ^ (1 + ε) * (2 * C) ≤ c * t ^ γ := by
          have h1 : (Real.log (1 + t)) ^ (1 + ε) ≤ (c / (2 * C)) * t ^ γ := hbd
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * C)
          have h3 : (c / (2 * C)) * t ^ γ * (2 * C) = c * t ^ γ := by
            field_simp [hCpos.ne']
          linarith
        rw [mul_div_assoc', le_div_iff₀ hpos_den]
        linarith
      have hlt_C : C < t ^ γ * irrationalityMeasure Λ t := by
        have h1 : t ^ γ * (c / (Real.log (1 + t)) ^ (1 + ε)) < t ^ γ * irrationalityMeasure Λ t :=
          mul_lt_mul_of_pos_left hgt_log (Real.rpow_pos_of_pos ht_pos _)
        linarith
      linarith

end Papers.arxiv_2603_06016
