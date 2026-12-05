module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioanna Evtushevskaya-Konovalova, Alexander
   Tiskin, "Communication-efficient parallel Bruhat decomposition", arXiv:2608.07724,
   https://arxiv.org/abs/2608.07724. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2608_07724.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BSP Dense and Banded Matrix Multiplication

This module formalizes Section 3.2 (BSP matrix multiplication, `main.tex:105-124`) and
Section 5.1 Lemmas 1 and 2 (bandwidth doubling and BSP multiplication of lower-banded matrices,
`main.tex:520-567`, Figure 3) of Evtushevskaya-Konovalova and Tiskin (`arXiv:2608.07724`).

## Main definitions

- `matrixBlock`: $d \times d$ sub-block $A[i, j]$ of a $(q d) \times (q d)$ matrix (`main.tex:107`).
- `bspMatMulSchedule`: 2-superstep 3D BSP matrix multiplication schedule on $p = q^3$ processors
  (`main.tex:113-123`).
- `lowerBandedTriples`: set of nonzero elementary multiplication triples $(i, r, j)$ for two
  lower-banded matrices of bandwidth $m$.
- `cuboidTileSize`, `cuboidTileProc`, `bspBandedMatMulSchedule`: 3D cuboid/parallelogram (for
  $n \le m p$, Figure 3) and 1D row-block (for $m p < n$) BSP schedules for multiplying two
  lower-banded $n \times n$ matrices of bandwidth $m$ on $p$ processors (`main.tex:524-567`).

## Main results

- `blockMul_eq_sum`: block matrix multiplication identity $C[i, j] = \sum_k A[i, k] B[k, j]$
  (`main.tex:110`).
- `bspMatMulSchedule_totalWork_le`, `bspMatMulSchedule_totalComm_le`,
  `bspMatMulSchedule_supersteps_eq`: exact BSP complexity bounds $W = O(n^3/p)$,
  $H = O(n^2/p^{2/3})$, $S = O(1)$ (`main.tex:118-122`), with `Asymptotics.IsBigO` corollaries.
- `isLowerBanded_mul`, `lemma1_isLowerBanded_mul`, `lemma1_isUpperBanded_mul`: Lemma 1
  (`main.tex:520-522`), product of bandwidth-$k$ lower- (resp. upper-) banded matrices has
  bandwidth $2k$.
- `lowerBanded_mul_eq_sum_cuboid_procs`: exact processor-partition correctness of the 3D
  cuboid/parallelogram decomposition.
- `lemma2_bspBandedMatMul_cost`: Lemma 2 (`main.tex:524-567`), BSP multiplication of lower-banded
  matrices of bandwidth $m$ on $p$ processors achieves $W = O(m^2 n / p)$,
  $H = O(m^{4/3} n^{2/3} / p^{2/3})$, $S = O(1)$, together with `Asymptotics.IsBigO` corollaries.
-/

public section

namespace Papers.arxiv_2608_07724

open Matrix Finset Asymptotics Filter

/-! ### Section 3.2: BSP Dense Matrix Multiplication (`main.tex:105-124`) -/

/-- The `(i, j)`-th $d \times d$ block $A[i, j]$ of a $(q d) \times (q d)$ matrix `A`
(`main.tex:107`). -/
def matrixBlock {q d : ℕ} {R : Type*} (A : Matrix (Fin (q * d)) (Fin (q * d)) R)
    (i j : Fin q) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun r c ↦ A (finProdFinEquiv (i, r)) (finProdFinEquiv (j, c))

lemma matrixBlock_apply {q d : ℕ} {R : Type*} (A : Matrix (Fin (q * d)) (Fin (q * d)) R)
    (i j : Fin q) (r c : Fin d) :
    matrixBlock A i j r c = A (finProdFinEquiv (i, r)) (finProdFinEquiv (j, c)) := by
  rfl

/-- Block matrix multiplication identity (`main.tex:110`):
$C[i, j] = \sum_{k=0}^{q-1} A[i, k] B[k, j]$. -/
theorem blockMul_eq_sum {q d : ℕ} {R : Type*} [Semiring R]
    (A B : Matrix (Fin (q * d)) (Fin (q * d)) R) (i j : Fin q) :
    matrixBlock (A * B) i j = ∑ k : Fin q, matrixBlock A i k * matrixBlock B k j := by
  ext r c
  rw [matrixBlock_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply]
  rfl

/-- Explicit 2-superstep 3D BSP schedule for multiplying two $(q d) \times (q d)$ matrices on
$p = q^3$ processors (`main.tex:113-123`). -/
@[expose] def bspMatMulSchedule (q d : ℕ) : BSPSchedule (q ^ 3) where
  supersteps := 2
  compCost := fun k _ ↦
    if k.val = 0 then (2 : ℝ) * (d : ℝ) ^ 3
    else ((q * ((d ^ 2 + q - 1) / q) : ℕ) : ℝ)
  commCost := fun k _ ↦
    if k.val = 0 then (3 : ℝ) * (d : ℝ) ^ 2
    else ((q * ((d ^ 2 + q - 1) / q) : ℕ) : ℝ)
  compCost_nonneg := fun k _ ↦ by split_ifs <;> positivity
  commCost_nonneg := fun k _ ↦ by split_ifs <;> positivity

lemma bspMatMulSchedule_supersteps_eq (q d : ℕ) :
    (bspMatMulSchedule q d).supersteps = 2 :=
  rfl

private lemma sum_fin_two_eq (f : Fin 2 → ℝ) :
    (∑ k : Fin 2, f k) = f ⟨0, Nat.zero_lt_two⟩ + f ⟨1, Nat.one_lt_two⟩ :=
  Fin.sum_univ_two f

private lemma mul_ceilDiv_le (a q : ℕ) (hq : 0 < q) :
    q * ((a + q - 1) / q) ≤ a + q := by
  have h1 : (a + q - 1) / q * q ≤ a + q - 1 := Nat.div_mul_le_self (a + q - 1) q
  have h2 : q * ((a + q - 1) / q) = (a + q - 1) / q * q := mul_comm _ _
  omega

/-- Computation cost bound for 3D BSP matrix multiplication (`main.tex:119`):
for $n = q d$, $p = q^3$, $1 \le q \le d^2$, and $1 \le d$, $W(n, p) \le 4 n^3 / p$. -/
theorem bspMatMulSchedule_totalWork_le {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (hslack : q ≤ d ^ 2) :
    (bspMatMulSchedule q d).totalWork (pow_pos hq 3) ≤
      4 * (((q * d : ℕ) : ℝ) ^ 3 / ((q ^ 3 : ℕ) : ℝ)) := by
  have hp : 0 < q ^ 3 := pow_pos hq 3
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hstep0 : (bspMatMulSchedule q d).stepWork hp ⟨0, Nat.zero_lt_two⟩ ≤ 2 * (d : ℝ) ^ 3 :=
    BSPSchedule.stepWork_le hp _ _ fun _ ↦ by simp [bspMatMulSchedule]
  have hred_nat : q * ((d ^ 2 + q - 1) / q) ≤ 2 * d ^ 2 := by
    have h1 := mul_ceilDiv_le (d ^ 2) q hq
    omega
  have hstep1 : (bspMatMulSchedule q d).stepWork hp ⟨1, Nat.one_lt_two⟩ ≤ 2 * (d : ℝ) ^ 2 :=
    BSPSchedule.stepWork_le hp _ _ fun _ ↦ by
      simp only [bspMatMulSchedule, one_ne_zero, ↓reduceIte]
      exact_mod_cast hred_nat
  have htot : (bspMatMulSchedule q d).totalWork hp =
      (bspMatMulSchedule q d).stepWork hp ⟨0, Nat.zero_lt_two⟩ +
      (bspMatMulSchedule q d).stepWork hp ⟨1, Nat.one_lt_two⟩ :=
    (BSPSchedule.totalWork_eq_sum hp _).trans
      (sum_fin_two_eq fun k : Fin 2 ↦ (bspMatMulSchedule q d).stepWork hp k)
  have hd2_le_d3 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by
    have h0 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hratio : ((q * d : ℕ) : ℝ) ^ 3 / ((q ^ 3 : ℕ) : ℝ) = (d : ℝ) ^ 3 := by
    push_cast
    rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 3 hqpos.ne')]
  rw [htot, hratio]
  linarith

/-- Communication cost bound for 3D BSP matrix multiplication (`main.tex:120`):
for $n = q d$, $p = q^3$, $1 \le q \le d^2$, $H(n, p) \le 5 n^2 / p^{2/3}$. -/
theorem bspMatMulSchedule_totalComm_le {q d : ℕ} (hq : 0 < q) (hslack : q ≤ d ^ 2) :
    (bspMatMulSchedule q d).totalComm (pow_pos hq 3) ≤
      5 * (((q * d : ℕ) : ℝ) ^ 2 / (((q ^ 3 : ℕ) : ℝ) ^ ((2 : ℝ) / 3))) := by
  have hp : 0 < q ^ 3 := pow_pos hq 3
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
  have hstep0 : (bspMatMulSchedule q d).stepComm hp ⟨0, Nat.zero_lt_two⟩ ≤ 3 * (d : ℝ) ^ 2 :=
    BSPSchedule.stepComm_le hp _ _ fun _ ↦ by simp [bspMatMulSchedule]
  have hred_nat : q * ((d ^ 2 + q - 1) / q) ≤ 2 * d ^ 2 := by
    have h1 := mul_ceilDiv_le (d ^ 2) q hq
    omega
  have hstep1 : (bspMatMulSchedule q d).stepComm hp ⟨1, Nat.one_lt_two⟩ ≤ 2 * (d : ℝ) ^ 2 :=
    BSPSchedule.stepComm_le hp _ _ fun _ ↦ by
      simp only [bspMatMulSchedule, one_ne_zero, ↓reduceIte]
      exact_mod_cast hred_nat
  have htot : (bspMatMulSchedule q d).totalComm hp =
      (bspMatMulSchedule q d).stepComm hp ⟨0, Nat.zero_lt_two⟩ +
      (bspMatMulSchedule q d).stepComm hp ⟨1, Nat.one_lt_two⟩ :=
    (BSPSchedule.totalComm_eq_sum hp _).trans
      (sum_fin_two_eq fun k : Fin 2 ↦ (bspMatMulSchedule q d).stepComm hp k)
  have hp23 : (((q ^ 3 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) = (q : ℝ) ^ 2 := by
    push_cast
    rw [← Real.rpow_natCast (q : ℝ) 3, ← Real.rpow_mul hqpos.le]
    norm_num
  have hratio : ((q * d : ℕ) : ℝ) ^ 2 / (((q ^ 3 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) = (d : ℝ) ^ 2 := by
    rw [hp23]
    push_cast
    rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hqpos.ne')]
  rw [htot, hratio]
  linarith

/-- Asymptotic `IsBigO` summary for Section 3.2 BSP matrix multiplication (`main.tex:118-122`)
over all valid parameter triples `(q, d)` satisfying $1 \le q \le d^2$ and $1 \le d$. -/
theorem bspMatMul_isBigO :
    let D := { x : ℕ × ℕ // 0 < x.1 ∧ 0 < x.2 ∧ x.1 ≤ x.2 ^ 2 }
    ((fun x : D ↦ (bspMatMulSchedule x.1.1 x.1.2).totalWork (pow_pos x.2.1 3)) =O[⊤]
      (fun x : D ↦ ((x.1.1 * x.1.2 : ℕ) : ℝ) ^ 3 / ((x.1.1 ^ 3 : ℕ) : ℝ))) ∧
    ((fun x : D ↦ (bspMatMulSchedule x.1.1 x.1.2).totalComm (pow_pos x.2.1 3)) =O[⊤]
      (fun x : D ↦ ((x.1.1 * x.1.2 : ℕ) : ℝ) ^ 2 /
        (((x.1.1 ^ 3 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)))) ∧
    ((fun x : D ↦ ((bspMatMulSchedule x.1.1 x.1.2).supersteps : ℝ)) =O[⊤]
      (fun _ : D ↦ (1 : ℝ))) := by
  intro D
  refine ⟨?_, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 4 (Filter.eventually_top.2 fun x ↦ ?_)
    rw [Real.norm_of_nonneg (BSPSchedule.totalWork_nonneg _ _),
      Real.norm_of_nonneg (by positivity)]
    exact bspMatMulSchedule_totalWork_le x.2.1 x.2.2.1 x.2.2.2
  · refine Asymptotics.IsBigO.of_bound 5 (Filter.eventually_top.2 fun x ↦ ?_)
    rw [Real.norm_of_nonneg (BSPSchedule.totalComm_nonneg _ _),
      Real.norm_of_nonneg (by positivity)]
    exact bspMatMulSchedule_totalComm_le x.2.1 x.2.2.2
  · refine Asymptotics.IsBigO.of_bound 2 (Filter.eventually_top.2 fun x ↦ ?_)
    simp [bspMatMulSchedule_supersteps_eq]

/-! ### Section 5.1 Lemma 1: Product of Banded Matrices (`main.tex:520-522`) -/

/-- The product of a lower-banded matrix of bandwidth `k₁` and a lower-banded matrix of bandwidth
`k₂` is lower-banded of bandwidth `k₁ + k₂`. -/
theorem isLowerBanded_mul {n k₁ k₂ : ℕ} {R : Type*} [Semiring R]
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : IsLowerBanded k₁ A) (hB : IsLowerBanded k₂ B) :
    IsLowerBanded (k₁ + k₂) (A * B) := by
  rw [isLowerBanded_iff] at hA hB ⊢
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  have hAr : A i r ≠ 0 := fun h ↦ hr (by simp [h])
  have hBr : B r j ≠ 0 := fun h ↦ hr (by simp [h])
  have h1 := hA i r hAr
  have h2 := hB r j hBr
  omega

/-- **Lemma 1** (`main.tex:520-522`): If `A` and `B` are lower banded of bandwidth `k`, then
`A * B` is lower banded of bandwidth `2 * k`. -/
theorem lemma1_isLowerBanded_mul {n k : ℕ} {R : Type*} [Semiring R]
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : IsLowerBanded k A) (hB : IsLowerBanded k B) :
    IsLowerBanded (2 * k) (A * B) := by
  simpa [two_mul] using isLowerBanded_mul hA hB

/-- The product of an upper-banded matrix of bandwidth `k₁` and an upper-banded matrix of
bandwidth `k₂` is upper-banded of bandwidth `k₁ + k₂`. -/
theorem isUpperBanded_mul {n k₁ k₂ : ℕ} {R : Type*} [Semiring R]
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : IsUpperBanded k₁ A) (hB : IsUpperBanded k₂ B) :
    IsUpperBanded (k₁ + k₂) (A * B) := by
  rw [isUpperBanded_iff] at hA hB ⊢
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  have hAr : A i r ≠ 0 := fun h ↦ hr (by simp [h])
  have hBr : B r j ≠ 0 := fun h ↦ hr (by simp [h])
  have h1 := hA i r hAr
  have h2 := hB r j hBr
  omega

/-- Symmetric version of Lemma 1 (`main.tex:520-522`) for upper-banded matrices: if `A` and `B`
are upper banded of bandwidth `k`, then `A * B` is upper banded of bandwidth `2 * k`. -/
theorem lemma1_isUpperBanded_mul {n k : ℕ} {R : Type*} [Semiring R]
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : IsUpperBanded k A) (hB : IsUpperBanded k B) :
    IsUpperBanded (2 * k) (A * B) := by
  simpa [two_mul] using isUpperBanded_mul hA hB

/-! ### Section 5.1 Lemma 2: BSP Multiplication of Lower-Banded Matrices (`main.tex:524-567`) -/

/-- Exact filtered summation formula for the product of two lower-banded matrices of bandwidth
`m`. -/
theorem lowerBanded_mul_apply {n m : ℕ} {R : Type*} [Semiring R]
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : IsLowerBanded m A) (hB : IsLowerBanded m B) (i j : Fin n) :
    (A * B) i j =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦
        j.val ≤ r.val ∧ r.val ≤ i.val ∧ i.val - r.val ≤ m ∧ r.val - j.val ≤ m),
        A i r * B r j := by
  rw [isLowerBanded_iff] at hA hB
  rw [Matrix.mul_apply]
  refine (Finset.sum_filter_of_ne (p := fun r : Fin n ↦
    j.val ≤ r.val ∧ r.val ≤ i.val ∧ i.val - r.val ≤ m ∧ r.val - j.val ≤ m) ?_).symm
  intro r _ hr
  have hAr : A i r ≠ 0 := fun h ↦ hr (by simp [h])
  have hBr : B r j ≠ 0 := fun h ↦ hr (by simp [h])
  exact ⟨(hB r j hBr).1, (hA i r hAr).1, (hA i r hAr).2, (hB r j hBr).2⟩

/-- The set of all potentially nonzero elementary multiplication triples `(i, r, j)` for two
lower-banded $n \times n$ matrices of bandwidth `m`. -/
def lowerBandedTriples (n m : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t ↦
    t.2.2.val ≤ t.2.1.val ∧ t.2.1.val ≤ t.1.val ∧
    t.1.val - t.2.1.val ≤ m ∧ t.2.1.val - t.2.2.val ≤ m

/-- Total number of nonzero elementary multiplications for two lower-banded $n \times n$ matrices
of bandwidth `m` is at most $(m + 1)^2 n$ (`main.tex:534`). -/
theorem card_lowerBandedTriples_le (n m : ℕ) :
    (lowerBandedTriples n m).card ≤ (m + 1) ^ 2 * n := by
  let f : Fin n × Fin n × Fin n → ℕ × ℕ × Fin n := fun t ↦
    (t.1.val - t.2.1.val, t.2.1.val - t.2.2.val, t.2.1)
  have hinj : Set.InjOn f (lowerBandedTriples n m) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rcases (Finset.mem_filter.1 ht₁).2 with ⟨h1a, h1b, _, _⟩
    rcases (Finset.mem_filter.1 ht₂).2 with ⟨h2a, h2b, _, _⟩
    have hu : t₁.1.val - t₁.2.1.val = t₂.1.val - t₂.2.1.val := congrArg (fun x ↦ x.1) heq
    have hv : t₁.2.1.val - t₁.2.2.val = t₂.2.1.val - t₂.2.2.val := congrArg (fun x ↦ x.2.1) heq
    have hr : t₁.2.1 = t₂.2.1 := congrArg (fun x ↦ x.2.2) heq
    have hrval : t₁.2.1.val = t₂.2.1.val := congrArg Fin.val hr
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext hr (Fin.ext (by omega)))
  have hsub : (lowerBandedTriples n m).image f ⊆
      Finset.range (m + 1) ×ˢ (Finset.range (m + 1) ×ˢ (Finset.univ : Finset (Fin n))) := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨t, ht, rfl⟩
    rcases (Finset.mem_filter.1 ht).2 with ⟨_, _, h1c, h1d⟩
    simp only [f, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    exact ⟨Nat.lt_succ_of_le h1c, Nat.lt_succ_of_le h1d⟩
  calc (lowerBandedTriples n m).card
      = ((lowerBandedTriples n m).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (m + 1) ×ˢ
          (Finset.range (m + 1) ×ˢ (Finset.univ : Finset (Fin n)))).card :=
        Finset.card_le_card hsub
    _ = (m + 1) ^ 2 * n := by simp [pow_two, mul_assoc]

/-- Integer cuboid tile side length $s = \lceil (m^2 n / p)^{1/3} \rceil$ matching Figure 3
(`main.tex:549, 561`). -/
noncomputable def cuboidTileSize (n m p : ℕ) : ℕ :=
  Nat.ceil (((m : ℝ) ^ 2 * (n : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / 3))

lemma cuboidTileSize_pos {n m p : ℕ} (hn : 0 < n) (hm : 0 < m) (hp : 0 < p) :
    0 < cuboidTileSize n m p := by
  rw [cuboidTileSize, Nat.ceil_pos]
  positivity

/-- Number of tiles along each band-offset axis (`u = i - r` and `v = r - j`). -/
noncomputable def cuboidBandTiles (n m p : ℕ) : ℕ :=
  (m + 1 + cuboidTileSize n m p - 1) / cuboidTileSize n m p

/-- Number of tiles along the diagonal index axis (`r`). -/
noncomputable def cuboidDiagTiles (n m p : ℕ) : ℕ :=
  (n + cuboidTileSize n m p - 1) / cuboidTileSize n m p

/-- Processor assignment for a 3D cuboid tile `(a, b, c)` onto `Fin p` (round-robin over the
linearized cuboid grid). -/
noncomputable def cuboidTileProc {n m p : ℕ} (hp : 0 < p) (a b c : ℕ) : Fin p :=
  ⟨((a * cuboidBandTiles n m p + b) * cuboidDiagTiles n m p + c) % p,
   Nat.mod_lt _ hp⟩

/-- Processor assigned to an elementary multiplication triple `(i, r, j)` in the 3D cuboid
partition. -/
noncomputable def cuboidTripleProc {n m p : ℕ} (hp : 0 < p) (i r j : Fin n) : Fin p :=
  let s := cuboidTileSize n m p
  cuboidTileProc (n := n) (m := m) hp ((i.val - r.val) / s) ((r.val - j.val) / s) (r.val / s)

/-- Partial sum contributed by processor `proc` to output entry `(i, j)` in the 3D cuboid
partition of `A * B`. -/
noncomputable def cuboidPartialSum {n m p : ℕ} {R : Type*} [Semiring R] (hp : 0 < p)
    (A B : Matrix (Fin n) (Fin n) R) (proc : Fin p) (i j : Fin n) : R :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦
    j.val ≤ r.val ∧ r.val ≤ i.val ∧ i.val - r.val ≤ m ∧ r.val - j.val ≤ m ∧
    cuboidTripleProc (n := n) (m := m) hp i r j = proc), A i r * B r j

/-- Exact algebraic correctness of the 3D cuboid/parallelogram processor decomposition:
summing the processor-local partial sums over all `p` processors recovers `(A * B) i j`. -/
theorem lowerBanded_mul_eq_sum_cuboid_procs {n m p : ℕ} {R : Type*} [Semiring R] (hp : 0 < p)
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsLowerBanded m A) (hB : IsLowerBanded m B)
    (i j : Fin n) :
    (A * B) i j = ∑ proc : Fin p, cuboidPartialSum (n := n) (m := m) hp A B proc i j := by
  rw [lowerBanded_mul_apply hA hB]
  let S := Finset.univ.filter (fun r : Fin n ↦
    j.val ≤ r.val ∧ r.val ≤ i.val ∧ i.val - r.val ≤ m ∧ r.val - j.val ≤ m)
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := S) (t := (Finset.univ : Finset (Fin p)))
    (g := fun r : Fin n ↦ cuboidTripleProc (n := n) (m := m) hp i r j)
    (f := fun r : Fin n ↦ A i r * B r j)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfiber]
  refine Finset.sum_congr rfl fun proc _ ↦ ?_
  unfold cuboidPartialSum
  congr 1
  ext r
  simp [S, and_assoc]

private lemma eq_of_div_eq_and_mod_eq {x y s : ℕ} (hdiv : x / s = y / s) (hmod : x % s = y % s) :
    x = y := by
  rw [← Nat.div_add_mod x s, ← Nat.div_add_mod y s, hdiv, hmod]

/-- Number of elementary multiplication triples inside a single cuboid tile `(a, b, c)` is at most
$s^3$, and the entries of `A` (resp. `B`) accessed by that tile form a parallelogram of size at
most $s^2$ (Figure 3, `main.tex:534-566`). -/
theorem card_cuboidTile_triples_and_parallelograms {n m s : ℕ} (hs : 0 < s) (a b c : ℕ) :
    let tile := (lowerBandedTriples n m).filter fun t ↦
      (t.1.val - t.2.1.val) / s = a ∧ (t.2.1.val - t.2.2.val) / s = b ∧ t.2.1.val / s = c
    tile.card ≤ s ^ 3 ∧
    (tile.image fun t ↦ (t.1, t.2.1)).card ≤ s ^ 2 ∧
    (tile.image fun t ↦ (t.2.1, t.2.2)).card ≤ s ^ 2 := by
  intro tile
  refine ⟨?_, ?_, ?_⟩
  · let g : Fin n × Fin n × Fin n → Fin s × Fin s × Fin s := fun t ↦
      (⟨(t.1.val - t.2.1.val) % s, Nat.mod_lt _ hs⟩,
       ⟨(t.2.1.val - t.2.2.val) % s, Nat.mod_lt _ hs⟩,
       ⟨t.2.1.val % s, Nat.mod_lt _ hs⟩)
    have hinj : Set.InjOn g tile := by
      intro t₁ ht₁ t₂ ht₂ heq
      rcases Finset.mem_filter.1 ht₁ with ⟨hm₁, ha₁, hb₁, hc₁⟩
      rcases Finset.mem_filter.1 ht₂ with ⟨hm₂, ha₂, hb₂, hc₂⟩
      rcases (Finset.mem_filter.1 hm₁).2 with ⟨h1j, h1i, _, _⟩
      rcases (Finset.mem_filter.1 hm₂).2 with ⟨h2j, h2i, _, _⟩
      simp only [g, Prod.mk.injEq, Fin.ext_iff] at heq
      rcases heq with ⟨hmu, hmv, hmr⟩
      have hu := eq_of_div_eq_and_mod_eq (ha₁.trans ha₂.symm) hmu
      have hv := eq_of_div_eq_and_mod_eq (hb₁.trans hb₂.symm) hmv
      have hr := eq_of_div_eq_and_mod_eq (hc₁.trans hc₂.symm) hmr
      exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext hr) (Fin.ext (by omega)))
    calc tile.card = (tile.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin s × Fin s × Fin s)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = s ^ 3 := by simp [pow_succ, mul_assoc]
  · let gA : Fin n × Fin n → Fin s × Fin s := fun p ↦
      (⟨(p.1.val - p.2.val) % s, Nat.mod_lt _ hs⟩, ⟨p.2.val % s, Nat.mod_lt _ hs⟩)
    have hinj : Set.InjOn gA (tile.image fun t ↦ (t.1, t.2.1)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_image.1 hp₁ with ⟨t₁, ht₁, rfl⟩
      rcases Finset.mem_image.1 hp₂ with ⟨t₂, ht₂, rfl⟩
      rcases Finset.mem_filter.1 ht₁ with ⟨hm₁, ha₁, _, hc₁⟩
      rcases Finset.mem_filter.1 ht₂ with ⟨hm₂, ha₂, _, hc₂⟩
      rcases (Finset.mem_filter.1 hm₁).2 with ⟨_, h1i, _, _⟩
      rcases (Finset.mem_filter.1 hm₂).2 with ⟨_, h2i, _, _⟩
      simp only [gA, Prod.mk.injEq, Fin.ext_iff] at heq
      rcases heq with ⟨hmu, hmr⟩
      have hu := eq_of_div_eq_and_mod_eq (ha₁.trans ha₂.symm) hmu
      have hr := eq_of_div_eq_and_mod_eq (hc₁.trans hc₂.symm) hmr
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext hr)
    calc (tile.image fun t ↦ (t.1, t.2.1)).card
        = ((tile.image fun t ↦ (t.1, t.2.1)).image gA).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin s × Fin s)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = s ^ 2 := by simp [pow_two]
  · let gB : Fin n × Fin n → Fin s × Fin s := fun p ↦
      (⟨(p.1.val - p.2.val) % s, Nat.mod_lt _ hs⟩, ⟨p.1.val % s, Nat.mod_lt _ hs⟩)
    have hinj : Set.InjOn gB (tile.image fun t ↦ (t.2.1, t.2.2)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_image.1 hp₁ with ⟨t₁, ht₁, rfl⟩
      rcases Finset.mem_image.1 hp₂ with ⟨t₂, ht₂, rfl⟩
      rcases Finset.mem_filter.1 ht₁ with ⟨hm₁, _, hb₁, hc₁⟩
      rcases Finset.mem_filter.1 ht₂ with ⟨hm₂, _, hb₂, hc₂⟩
      rcases (Finset.mem_filter.1 hm₁).2 with ⟨h1j, _, _, _⟩
      rcases (Finset.mem_filter.1 hm₂).2 with ⟨h2j, _, _, _⟩
      simp only [gB, Prod.mk.injEq, Fin.ext_iff] at heq
      rcases heq with ⟨hmv, hmr⟩
      have hv := eq_of_div_eq_and_mod_eq (hb₁.trans hb₂.symm) hmv
      have hr := eq_of_div_eq_and_mod_eq (hc₁.trans hc₂.symm) hmr
      exact Prod.ext (Fin.ext hr) (Fin.ext (by dsimp only; omega))
    calc (tile.image fun t ↦ (t.2.1, t.2.2)).card
        = ((tile.image fun t ↦ (t.2.1, t.2.2)).image gB).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin s × Fin s)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = s ^ 2 := by simp [pow_two]

/-- 1D row-block halo correctness for the thin-band regime $m p < n$: when rows are partitioned
into `p` contiguous blocks of size $L = \lceil n / p \rceil > m$, computing row `i` of `A * B`
inside block `t` only reads rows of `B` in block `t` and the last `m` rows of block `t - 1`. -/
theorem lowerBanded_rowBlock_halo {n m p : ℕ} (hp : 0 < p) (hthin : m * p < n)
    {i r j : Fin n} (_h1 : j.val ≤ r.val) (h2 : r.val ≤ i.val) (h3 : i.val - r.val ≤ m) :
    let L := (n + p - 1) / p
    let t := i.val / L
    r.val / L = t ∨ (0 < t ∧ r.val / L + 1 = t ∧ t * L - m ≤ r.val) := by
  intro L t
  have hL_ge : m < L := by
    have hdiv : (m + 1) * p ≤ n + p - 1 := by
      rw [add_mul, one_mul]; omega
    have hle : m + 1 ≤ (n + p - 1) / p := (Nat.le_div_iff_mul_le hp).2 hdiv
    omega
  have hL_pos : 0 < L := lt_of_le_of_lt (Nat.zero_le m) hL_ge
  have hi_lo : t * L ≤ i.val := Nat.div_mul_le_self i.val L
  have hi_hi : i.val < (t + 1) * L := by
    have := Nat.lt_div_mul_add (a := i.val) (b := L) hL_pos
    simpa [t, add_mul, one_mul] using this
  by_cases hr_ge : t * L ≤ r.val
  · left
    exact Nat.div_eq_of_lt_le hr_ge (lt_of_le_of_lt h2 hi_hi)
  · right
    have ht_ne : t ≠ 0 := by
      intro ht0
      rw [ht0, zero_mul] at hr_ge
      exact hr_ge (Nat.zero_le _)
    have ht_pos : 0 < t := Nat.pos_of_ne_zero ht_ne
    obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero ht_ne
    have ht1 : t = t' + 1 := ht'
    have hr_lo : t' * L ≤ r.val := by
      have hmul : (t' + 1) * L = t' * L + L := by rw [add_mul, one_mul]
      rw [ht1] at hi_lo
      omega
    have hr_hi : r.val < (t' + 1) * L := by
      rw [← ht1]
      exact lt_of_not_ge hr_ge
    have hdiv : r.val / L = t' := Nat.div_eq_of_lt_le hr_lo hr_hi
    refine ⟨ht_pos, by omega, by omega⟩

/-- Concrete 2-superstep BSP schedule for multiplying two lower-banded $n \times n$ matrices of
bandwidth `m` on `p` processors (Lemma 2, `main.tex:524-567`), using:
- the 3D cuboid/parallelogram partition (Figure 3) when $n \le m p$, and
- the 1D contiguous row-block partition with halo exchange when $m p < n$. -/
@[expose] noncomputable def bspBandedMatMulSchedule (n m p : ℕ) : BSPSchedule p where
  supersteps := 2
  compCost := fun k _ ↦
    if n ≤ m * p then
      let s := cuboidTileSize n m p
      let ku := cuboidBandTiles n m p
      let kr := cuboidDiagTiles n m p
      let tilesPerProc := (ku * ku * kr + p - 1) / p
      let outPerProc := ((2 * m + 1) * n + p - 1) / p
      if k.val = 0 then ((2 * tilesPerProc * s ^ 3 : ℕ) : ℝ)
      else ((4 * ku * outPerProc : ℕ) : ℝ)
    else
      let L := (n + p - 1) / p
      if k.val = 0 then ((2 * (m + 1) ^ 2 * L : ℕ) : ℝ)
      else 0
  commCost := fun k _ ↦
    if n ≤ m * p then
      let s := cuboidTileSize n m p
      let ku := cuboidBandTiles n m p
      let kr := cuboidDiagTiles n m p
      let tilesPerProc := (ku * ku * kr + p - 1) / p
      let outPerProc := ((2 * m + 1) * n + p - 1) / p
      if k.val = 0 then ((6 * tilesPerProc * s ^ 2 : ℕ) : ℝ)
      else ((4 * ku * outPerProc : ℕ) : ℝ)
    else
      if k.val = 0 then ((2 * m * (m + 1) : ℕ) : ℝ)
      else 0
  compCost_nonneg := fun k _ ↦ by split_ifs <;> positivity
  commCost_nonneg := fun k _ ↦ by split_ifs <;> positivity

lemma bspBandedMatMulSchedule_supersteps_eq (n m p : ℕ) :
    (bspBandedMatMulSchedule n m p).supersteps = 2 :=
  rfl

private lemma nat_ceil_div_le_real (a b : ℕ) (hb : 0 < b) :
    (((a + b - 1) / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) + 1 := by
  have h1 : (a + b - 1) / b * b ≤ a + b - 1 := Nat.div_mul_le_self _ _
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.2 hb
  have hnat : (a + b - 1) / b * b ≤ a + b := h1.trans (Nat.sub_le _ _)
  have h2 : (((a + b - 1) / b : ℕ) : ℝ) * (b : ℝ) ≤ (a : ℝ) + (b : ℝ) := by
    exact_mod_cast hnat
  have h3 : (((a + b - 1) / b : ℕ) : ℝ) ≤ ((a : ℝ) + (b : ℝ)) / (b : ℝ) :=
    (le_div_iff₀ hbpos).2 h2
  rw [add_div, div_self hbpos.ne'] at h3
  exact h3

private lemma rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_one_third_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ 2 = x ^ ((2 : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_two_third_eq {m n p : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : 0 < p) :
    (m ^ 2 * n / p) ^ ((2 : ℝ) / 3) =
      m ^ ((4 : ℝ) / 3) * n ^ ((2 : ℝ) / 3) / p ^ ((2 : ℝ) / 3) := by
  rw [Real.div_rpow (by positivity) hp.le, Real.mul_rpow (sq_nonneg m) hn,
    ← Real.rpow_natCast m 2, ← Real.rpow_mul hm]
  norm_num

private lemma lemma2_regime_cuboid {n m p : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (hp : 0 < p) (hpn : p ≤ n) (hreg : n ≤ m * p) :
    (bspBandedMatMulSchedule n m p).totalWork hp ≤
      400 * ((m : ℝ) ^ 2 * (n : ℝ) / (p : ℝ)) ∧
    (bspBandedMatMulSchedule n m p).totalComm hp ≤
      512 * ((m : ℝ) ^ ((4 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) / (p : ℝ) ^ ((2 : ℝ) / 3)) := by
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hpnR : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn
  let x : ℝ := ((m : ℝ) ^ 2 * (n : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / 3)
  have hx_pos : 0 < x := by positivity
  have hx3 : x ^ 3 = (m : ℝ) ^ 2 * (n : ℝ) / (p : ℝ) := rpow_one_third_cube (by positivity)
  have hx2 : x ^ 2 = (m : ℝ) ^ ((4 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) /
      (p : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [rpow_one_third_sq (by positivity), rpow_two_third_eq hmR.le hnR.le hpR]
  have hx_ge_one : 1 ≤ x := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 * (n : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hpR, one_mul]
      have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      nlinarith
    exact Real.one_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hx_le_m : x ≤ (m : ℝ) := by
    have hle : (m : ℝ) ^ 2 * (n : ℝ) / (p : ℝ) ≤ (m : ℝ) ^ 3 := by
      rw [div_le_iff₀ hpR]
      have hregR : (n : ℝ) ≤ (m : ℝ) * (p : ℝ) := by exact_mod_cast hreg
      nlinarith [sq_nonneg (m : ℝ)]
    have hpow := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hm3 : ((m : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = (m : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hmR.le]; norm_num
    exact hpow.trans_eq hm3
  have hx_le_n : x ≤ (n : ℝ) := hx_le_m.trans hmnR
  let s := cuboidTileSize n m p
  have hs_pos : 0 < s := cuboidTileSize_pos hn hm hp
  have hx_le_s : x ≤ (s : ℝ) := Nat.le_ceil x
  have hs_le_2x : (s : ℝ) ≤ 2 * x := by
    have hlt : (s : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
    linarith
  let ku := cuboidBandTiles n m p
  let kr := cuboidDiagTiles n m p
  have hku_le : (ku : ℝ) ≤ 3 * (m : ℝ) / x := by
    have h1 : (ku : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (s : ℝ) + 1 := nat_ceil_div_le_real (m + 1) s hs_pos
    have h2 : ((m + 1 : ℕ) : ℝ) / (s : ℝ) ≤ 2 * (m : ℝ) / x := by
      have hnum : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by push_cast; linarith
      exact (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg s)).trans
        (div_le_div_of_nonneg_left (by positivity) hx_pos hx_le_s)
    have h3 : (1 : ℝ) ≤ (m : ℝ) / x := (one_le_div hx_pos).2 hx_le_m
    have h4 : 2 * (m : ℝ) / x + (m : ℝ) / x = 3 * (m : ℝ) / x := by ring
    linarith
  have hkr_le : (kr : ℝ) ≤ 2 * (n : ℝ) / x := by
    have h1 : (kr : ℝ) ≤ (n : ℝ) / (s : ℝ) + 1 := nat_ceil_div_le_real n s hs_pos
    have h2 : (n : ℝ) / (s : ℝ) ≤ (n : ℝ) / x :=
      div_le_div_of_nonneg_left hnR.le hx_pos hx_le_s
    have h3 : (1 : ℝ) ≤ (n : ℝ) / x := (one_le_div hx_pos).2 hx_le_n
    have h4 : (n : ℝ) / x + (n : ℝ) / x = 2 * (n : ℝ) / x := by ring
    linarith
  have htiles_le : (((ku * ku * kr + p - 1) / p : ℕ) : ℝ) ≤ 19 := by
    have h1 := nat_ceil_div_le_real (ku * ku * kr) p hp
    have hprod : ((ku * ku * kr : ℕ) : ℝ) ≤ 18 * (p : ℝ) := by
      push_cast
      calc (ku : ℝ) * (ku : ℝ) * (kr : ℝ)
          ≤ (3 * (m : ℝ) / x) * (3 * (m : ℝ) / x) * (2 * (n : ℝ) / x) := by gcongr
        _ = 18 * ((m : ℝ) ^ 2 * (n : ℝ) / x ^ 3) := by ring
        _ = 18 * (p : ℝ) := by rw [hx3]; field_simp [hpR.ne']
    have hdiv : ((ku * ku * kr : ℕ) : ℝ) / (p : ℝ) ≤ 18 := (div_le_iff₀ hpR).2 hprod
    linarith
  have hout_le : ((((2 * m + 1) * n + p - 1) / p : ℕ) : ℝ) ≤ 4 * (m : ℝ) * (n : ℝ) / (p : ℝ) := by
    have h1 := nat_ceil_div_le_real ((2 * m + 1) * n) p hp
    have hnum : (((2 * m + 1) * n : ℕ) : ℝ) ≤ 3 * (m : ℝ) * (n : ℝ) := by push_cast; nlinarith
    have h2 : (((2 * m + 1) * n : ℕ) : ℝ) / (p : ℝ) ≤ 3 * (m : ℝ) * (n : ℝ) / (p : ℝ) :=
      div_le_div_of_nonneg_right hnum hpR.le
    have h3 : (1 : ℝ) ≤ (m : ℝ) * (n : ℝ) / (p : ℝ) := by rw [one_le_div hpR]; nlinarith
    have h4 : 3 * (m : ℝ) * (n : ℝ) / (p : ℝ) + (m : ℝ) * (n : ℝ) / (p : ℝ) =
        4 * (m : ℝ) * (n : ℝ) / (p : ℝ) := by ring
    linarith
  have hred_le : ((4 * ku * (((2 * m + 1) * n + p - 1) / p) : ℕ) : ℝ) ≤ 48 * x ^ 2 := by
    push_cast
    calc 4 * (ku : ℝ) * ((((2 * m + 1) * n + p - 1) / p : ℕ) : ℝ)
        ≤ 4 * (3 * (m : ℝ) / x) * (4 * (m : ℝ) * (n : ℝ) / (p : ℝ)) := by gcongr
      _ = 48 * (((m : ℝ) ^ 2 * (n : ℝ) / (p : ℝ)) / x) := by ring
      _ = 48 * (x ^ 3 / x) := by rw [hx3]
      _ = 48 * x ^ 2 := by field_simp [hx_pos.ne']
  have hs3 : (s : ℝ) ^ 3 ≤ 8 * x ^ 3 := by
    have h : (s : ℝ) ^ 3 ≤ (2 * x) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le_2x 3
    linarith [show (2 * x) ^ 3 = 8 * x ^ 3 by ring]
  have hs2 : (s : ℝ) ^ 2 ≤ 4 * x ^ 2 := by
    have h : (s : ℝ) ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le_2x 2
    linarith [show (2 * x) ^ 2 = 4 * x ^ 2 by ring]
  have hW0 : (bspBandedMatMulSchedule n m p).stepWork hp ⟨0, Nat.zero_lt_two⟩ ≤ 304 * x ^ 3 := by
    refine BSPSchedule.stepWork_le hp _ _ fun _ ↦ ?_
    simp only [bspBandedMatMulSchedule, hreg, ↓reduceIte]
    push_cast
    calc 2 * (((ku * ku * kr + p - 1) / p : ℕ) : ℝ) * (s : ℝ) ^ 3
        ≤ 2 * 19 * (8 * x ^ 3) := by gcongr
      _ = 304 * x ^ 3 := by ring
  have hW1 : (bspBandedMatMulSchedule n m p).stepWork hp ⟨1, Nat.one_lt_two⟩ ≤ 48 * x ^ 3 := by
    refine BSPSchedule.stepWork_le hp _ _ fun _ ↦ ?_
    simp only [bspBandedMatMulSchedule, hreg, ↓reduceIte, one_ne_zero]
    have hx23 : x ^ 2 ≤ x ^ 3 := by
      have : x ^ 2 * 1 ≤ x ^ 2 * x := mul_le_mul_of_nonneg_left hx_ge_one (sq_nonneg x)
      linarith [show x ^ 2 * x = x ^ 3 by ring]
    exact hred_le.trans (by linarith)
  have hH0 : (bspBandedMatMulSchedule n m p).stepComm hp ⟨0, Nat.zero_lt_two⟩ ≤ 456 * x ^ 2 := by
    refine BSPSchedule.stepComm_le hp _ _ fun _ ↦ ?_
    simp only [bspBandedMatMulSchedule, hreg, ↓reduceIte]
    push_cast
    calc 6 * (((ku * ku * kr + p - 1) / p : ℕ) : ℝ) * (s : ℝ) ^ 2
        ≤ 6 * 19 * (4 * x ^ 2) := by gcongr
      _ = 456 * x ^ 2 := by ring
  have hH1 : (bspBandedMatMulSchedule n m p).stepComm hp ⟨1, Nat.one_lt_two⟩ ≤ 48 * x ^ 2 := by
    refine BSPSchedule.stepComm_le hp _ _ fun _ ↦ ?_
    simp only [bspBandedMatMulSchedule, hreg, ↓reduceIte, one_ne_zero]
    exact hred_le
  have hWtot : (bspBandedMatMulSchedule n m p).totalWork hp =
      (bspBandedMatMulSchedule n m p).stepWork hp ⟨0, Nat.zero_lt_two⟩ +
      (bspBandedMatMulSchedule n m p).stepWork hp ⟨1, Nat.one_lt_two⟩ :=
    (BSPSchedule.totalWork_eq_sum hp _).trans
      (sum_fin_two_eq fun k : Fin 2 ↦ (bspBandedMatMulSchedule n m p).stepWork hp k)
  have hHtot : (bspBandedMatMulSchedule n m p).totalComm hp =
      (bspBandedMatMulSchedule n m p).stepComm hp ⟨0, Nat.zero_lt_two⟩ +
      (bspBandedMatMulSchedule n m p).stepComm hp ⟨1, Nat.one_lt_two⟩ :=
    (BSPSchedule.totalComm_eq_sum hp _).trans
      (sum_fin_two_eq fun k : Fin 2 ↦ (bspBandedMatMulSchedule n m p).stepComm hp k)
  have hx3_nonneg : 0 ≤ x ^ 3 := pow_nonneg hx_pos.le 3
  have hx2_nonneg : 0 ≤ x ^ 2 := sq_nonneg x
  refine ⟨?_, ?_⟩
  · rw [hWtot, ← hx3]; linarith
  · rw [hHtot, ← hx2]; linarith

private lemma lemma2_regime_thin {n m p : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (hp : 0 < p) (hpn : p ≤ n) (hreg : ¬ n ≤ m * p) :
    (bspBandedMatMulSchedule n m p).totalWork hp ≤
      400 * ((m : ℝ) ^ 2 * (n : ℝ) / (p : ℝ)) ∧
    (bspBandedMatMulSchedule n m p).totalComm hp ≤
      512 * ((m : ℝ) ^ ((4 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) / (p : ℝ) ^ ((2 : ℝ) / 3)) := by
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpnR : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn
  have hmp_lt : m * p < n := lt_of_not_ge hreg
  have hL_le : (((n + p - 1) / p : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (p : ℝ) := by
    have h1 := nat_ceil_div_le_real n p hp
    have h2 : (1 : ℝ) ≤ (n : ℝ) / (p : ℝ) := (one_le_div hpR).2 hpnR
    have h3 : (n : ℝ) / (p : ℝ) + (n : ℝ) / (p : ℝ) = 2 * (n : ℝ) / (p : ℝ) := by ring
    linarith
  have hW0 : (bspBandedMatMulSchedule n m p).stepWork hp ⟨0, Nat.zero_lt_two⟩ ≤
      16 * ((m : ℝ) ^ 2 * (n : ℝ) / (p : ℝ)) := by
    refine BSPSchedule.stepWork_le hp _ _ fun _ ↦ ?_
    simp only [bspBandedMatMulSchedule, hreg, ↓reduceIte]
    push_cast
    have hm_sq : ((m : ℝ) + 1) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by nlinarith
    calc 2 * ((m : ℝ) + 1) ^ 2 * (((n + p - 1) / p : ℕ) : ℝ)
        ≤ 2 * (4 * (m : ℝ) ^ 2) * (2 * (n : ℝ) / (p : ℝ)) := by gcongr
      _ = 16 * ((m : ℝ) ^ 2 * (n : ℝ) / (p : ℝ)) := by ring
  have hW1 : (bspBandedMatMulSchedule n m p).stepWork hp ⟨1, Nat.one_lt_two⟩ ≤ 0 :=
    BSPSchedule.stepWork_le hp _ _ fun _ ↦ by simp [bspBandedMatMulSchedule, hreg]
  have hH0 : (bspBandedMatMulSchedule n m p).stepComm hp ⟨0, Nat.zero_lt_two⟩ ≤
      4 * ((m : ℝ) ^ ((4 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) / (p : ℝ) ^ ((2 : ℝ) / 3)) := by
    refine BSPSchedule.stepComm_le hp _ _ fun _ ↦ ?_
    simp only [bspBandedMatMulSchedule, hreg, ↓reduceIte]
    push_cast
    have hmpR : (m : ℝ) * (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmp_lt.le
    have hm2_le : (m : ℝ) ^ 2 ≤
        (m : ℝ) ^ ((4 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) / (p : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← rpow_two_third_eq hmR.le hnR.le hpR]
      have h3 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 2 * (n : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hpR]; nlinarith [sq_nonneg (m : ℝ)]
      have hpow := Real.rpow_le_rpow (by positivity) h3 (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have hm32 : ((m : ℝ) ^ 3) ^ ((2 : ℝ) / 3) = (m : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hmR.le]; norm_num
      exact hm32 ▸ hpow
    nlinarith
  have hH1 : (bspBandedMatMulSchedule n m p).stepComm hp ⟨1, Nat.one_lt_two⟩ ≤ 0 :=
    BSPSchedule.stepComm_le hp _ _ fun _ ↦ by simp [bspBandedMatMulSchedule, hreg]
  have hWtot : (bspBandedMatMulSchedule n m p).totalWork hp =
      (bspBandedMatMulSchedule n m p).stepWork hp ⟨0, Nat.zero_lt_two⟩ +
      (bspBandedMatMulSchedule n m p).stepWork hp ⟨1, Nat.one_lt_two⟩ :=
    (BSPSchedule.totalWork_eq_sum hp _).trans
      (sum_fin_two_eq fun k : Fin 2 ↦ (bspBandedMatMulSchedule n m p).stepWork hp k)
  have hHtot : (bspBandedMatMulSchedule n m p).totalComm hp =
      (bspBandedMatMulSchedule n m p).stepComm hp ⟨0, Nat.zero_lt_two⟩ +
      (bspBandedMatMulSchedule n m p).stepComm hp ⟨1, Nat.one_lt_two⟩ :=
    (BSPSchedule.totalComm_eq_sum hp _).trans
      (sum_fin_two_eq fun k : Fin 2 ↦ (bspBandedMatMulSchedule n m p).stepComm hp k)
  have hWpos : (0 : ℝ) ≤ (m : ℝ) ^ 2 * (n : ℝ) / (p : ℝ) := by positivity
  have hHpos : (0 : ℝ) ≤
      (m : ℝ) ^ ((4 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) / (p : ℝ) ^ ((2 : ℝ) / 3) := by
    positivity
  refine ⟨?_, ?_⟩
  · rw [hWtot]; linarith
  · rw [hHtot]; linarith

/-- **Lemma 2** (`main.tex:524-567`): Multiplying two lower-banded $n \times n$ matrices of
bandwidth $m$ on $p$ processors ($1 \le m \le n$, $1 \le p \le n$) achieves BSP costs
$W \le 400 m^2 n / p$, $H \le 512 m^{4/3} n^{2/3} / p^{2/3}$, and $S = 2$. -/
theorem lemma2_bspBandedMatMul_cost {n m p : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (hp : 0 < p) (hpn : p ≤ n) :
    (bspBandedMatMulSchedule n m p).totalWork hp ≤
      400 * ((m : ℝ) ^ 2 * (n : ℝ) / (p : ℝ)) ∧
    (bspBandedMatMulSchedule n m p).totalComm hp ≤
      512 * ((m : ℝ) ^ ((4 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) / (p : ℝ) ^ ((2 : ℝ) / 3)) ∧
    (bspBandedMatMulSchedule n m p).supersteps = 2 := by
  by_cases hreg : n ≤ m * p
  · obtain ⟨hW, hH⟩ := lemma2_regime_cuboid hm hmn hp hpn hreg
    exact ⟨hW, hH, rfl⟩
  · obtain ⟨hW, hH⟩ := lemma2_regime_thin hm hmn hp hpn hreg
    exact ⟨hW, hH, rfl⟩

/-- Asymptotic `IsBigO` formulation of Lemma 2 (`main.tex:527-529`) over all valid parameter
triples `(n, m, p)` with $1 \le m \le n$ and $1 \le p \le n$. -/
theorem lemma2_bspBandedMatMul_isBigO :
    let D := { x : ℕ × ℕ × ℕ // 0 < x.2.1 ∧ x.2.1 ≤ x.1 ∧ 0 < x.2.2 ∧ x.2.2 ≤ x.1 }
    ((fun x : D ↦ (bspBandedMatMulSchedule x.1.1 x.1.2.1 x.1.2.2).totalWork x.2.2.2.1) =O[⊤]
      (fun x : D ↦ (x.1.2.1 : ℝ) ^ 2 * (x.1.1 : ℝ) / (x.1.2.2 : ℝ))) ∧
    ((fun x : D ↦ (bspBandedMatMulSchedule x.1.1 x.1.2.1 x.1.2.2).totalComm x.2.2.2.1) =O[⊤]
      (fun x : D ↦ (x.1.2.1 : ℝ) ^ ((4 : ℝ) / 3) * (x.1.1 : ℝ) ^ ((2 : ℝ) / 3) /
        (x.1.2.2 : ℝ) ^ ((2 : ℝ) / 3))) ∧
    ((fun x : D ↦ ((bspBandedMatMulSchedule x.1.1 x.1.2.1 x.1.2.2).supersteps : ℝ)) =O[⊤]
      (fun _ : D ↦ (1 : ℝ))) := by
  intro D
  refine ⟨?_, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 400 (Filter.eventually_top.2 fun x ↦ ?_)
    rw [Real.norm_of_nonneg (BSPSchedule.totalWork_nonneg _ _),
      Real.norm_of_nonneg (by positivity)]
    exact (lemma2_bspBandedMatMul_cost x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).1
  · refine Asymptotics.IsBigO.of_bound 512 (Filter.eventually_top.2 fun x ↦ ?_)
    rw [Real.norm_of_nonneg (BSPSchedule.totalComm_nonneg _ _),
      Real.norm_of_nonneg (by positivity)]
    exact (lemma2_bspBandedMatMul_cost x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).2.1
  · refine Asymptotics.IsBigO.of_bound 2 (Filter.eventually_top.2 fun x ↦ ?_)
    simp [bspBandedMatMulSchedule_supersteps_eq]

/-- Non-degenerate concrete witness verifying Lemma 2 on $n = 64, m = 8, p = 8$ (3D cuboid regime)
and $n = 64, m = 2, p = 8$ (1D thin-band regime). -/
theorem witness_lemma2_nondegenerate :
    (bspBandedMatMulSchedule 64 8 8).totalWork (by decide) ≤
      400 * ((8 : ℝ) ^ 2 * 64 / 8) ∧
    (bspBandedMatMulSchedule 64 2 8).totalComm (by decide) ≤
      512 * ((2 : ℝ) ^ ((4 : ℝ) / 3) * (64 : ℝ) ^ ((2 : ℝ) / 3) / (8 : ℝ) ^ ((2 : ℝ) / 3)) :=
  ⟨(lemma2_bspBandedMatMul_cost (n := 64) (m := 8) (p := 8) (by decide) (by decide)
      (by decide) (by decide)).1,
   (lemma2_bspBandedMatMul_cost (n := 64) (m := 2) (p := 8) (by decide) (by decide)
      (by decide) (by decide)).2.1⟩

end Papers.arxiv_2608_07724
