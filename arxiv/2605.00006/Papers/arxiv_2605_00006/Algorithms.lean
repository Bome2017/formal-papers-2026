module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Roychowdhury, "Discrete
   Quantization on Spherical Geometries: Explicit Models, Computations, and Didactic
   Exposition", arXiv:2605.00006, https://arxiv.org/abs/2605.00006. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00006.Defs
public import Papers.arxiv_2605_00006.ModelIIAndIII

import Papers.arxiv_2605_00006.BlockEngine
import Papers.arxiv_2605_00006.SigmaProperties

/-!
# Linear-Time Quantization Algorithms and Exactness Verification

This module formalizes the linear-time codebook construction, boundary-case evaluations, and exact
block-distortion summation routines of `arXiv:2605.00006`
(`Revisioin2.tex`, Sections 8.3--8.4 and Appendix D), proved under
standard Lean axioms without unfolding imported definitions.

## Main declarations

- `algoBlockDist`: small-circle block distortion routine `S_smallcircle(s, φ₀, M)`.
- `algoOneCircleError`, `algoTwoCircleError`: single-circle (`V_onecircle`) and two-circle
  (`V_twocircles`) exact quantization error evaluators.
- `algoBlockSize`, `algoBlockOffset`: single-pass contiguous block schedule placing `N % n`
  blocks of size `N / n + 1` followed by `n - N % n` blocks of size `N / n`.
- `algoOneCircleCodebook`, `algoTwoCircleCodebook`: explicit midpoint codebooks constructed by the
  single-circle and two-circle linear-time procedures.
- `algoBlockDist_eq_smallCircleBlockDist`, `algoBlockDist_zero_eq_blockTotalDistEquator`: exact
  agreement of the algorithmic block sum with `smallCircleBlockDist` and equatorial
  `blockTotalDistEquator`.
- `algoOneCircleError_eq_modelIII`, `algoOneCircleError_zero_eq_modelI`,
  `algoOneCircleError_eq_zero_of_le`, `algoOneCircleError_one`, `algoTwoCircleError_eq_modelII`:
  exactness of the error evaluators across Models I--III and the boundary regimes `n ≥ N` and
  `n = 1`.
- `algoOneCircleCodebook_optimal`, `algoOneCircleCodebook_zero_optimal`,
  `algoOneCircleCodebook_one`, `algoTwoCircleCodebook_optimal`: admissibility, exact cardinality,
  exact distortion attainment, and antipodal symmetry (for even `M`) of the constructed codebooks.

## Source correspondence

- Section 8.3 (`Revisioin2.tex:1934-1985`): `algoBlockSize`, `algoBlockOffset`,
  `algoOneCircleCodebook`, `algoTwoCircleCodebook`, `algoBlockDist_zero_eq_blockTotalDistEquator`,
  `algoOneCircleCodebook_optimal`, `algoOneCircleCodebook_zero_optimal`,
  `algoTwoCircleCodebook_optimal`.
- Section 8.4 (`Revisioin2.tex:1987-1996`): `algoOneCircleError_eq_zero_of_le`,
  `algoOneCircleError_one`, `algoOneCircleCodebook_one`.
- Appendix D (`\label{app:algo}`, `Revisioin2.tex:2518-2598`): `algoBlockDist`,
  `algoOneCircleError`, `algoTwoCircleError`, `algoBlockDist_eq_smallCircleBlockDist`,
  `algoOneCircleError_eq_modelIII`, `algoOneCircleError_zero_eq_modelI`,
  `algoTwoCircleError_eq_modelII`.
-/

namespace Papers.arxiv_2605_00006

noncomputable section

public section

/-! ### 1. Algorithmic Definitions -/

/-- Algorithmic small-circle block distortion routine evaluating the centered squared geodesic sum
over `s` consecutive longitudes with spacing `2π / M` at latitude `φ₀`. -/
def algoBlockDist (φ₀ : ℝ) (M s : ℕ) : ℝ :=
  ∑ j : Fin s, sigma φ₀ (((j : ℝ) - ((s : ℝ) - 1) / 2) * (2 * Real.pi / (M : ℝ))) ^ 2

/-- Definitional equation for `algoBlockDist`. -/
lemma algoBlockDist_def (φ₀ : ℝ) (M s : ℕ) :
    algoBlockDist φ₀ M s =
      ∑ j : Fin s, sigma φ₀ (((j : ℝ) - ((s : ℝ) - 1) / 2) * (2 * Real.pi / (M : ℝ))) ^ 2 := by
  rfl

/-- Algorithmic single-circle quantization error combining `n - N % n` blocks of size `N / n` and
`N % n` blocks of size `N / n + 1`. -/
def algoOneCircleError (φ₀ : ℝ) (N n : ℕ) : ℝ :=
  let m := N / n
  let r := N % n
  (1 / (N : ℝ)) *
    (((n - r : ℕ) : ℝ) * algoBlockDist φ₀ N m + (r : ℝ) * algoBlockDist φ₀ N (m + 1))

/-- Definitional equation for `algoOneCircleError`. -/
lemma algoOneCircleError_def (φ₀ : ℝ) (N n : ℕ) :
    algoOneCircleError φ₀ N n =
      (1 / (N : ℝ)) *
        (((n - N % n : ℕ) : ℝ) * algoBlockDist φ₀ N (N / n) +
          ((N % n : ℕ) : ℝ) * algoBlockDist φ₀ N (N / n + 1)) := by
  rfl

/-- Algorithmic two-circle quantization error using `k = n / 2` codepoints per latitude circle
and block size `m = M / k`. -/
def algoTwoCircleError (φ₀ : ℝ) (M n : ℕ) : ℝ :=
  let k := n / 2
  let m := M / k
  ((k : ℝ) / (M : ℝ)) * algoBlockDist φ₀ M m

/-- Definitional equation for `algoTwoCircleError`. -/
lemma algoTwoCircleError_def (φ₀ : ℝ) (M n : ℕ) :
    algoTwoCircleError φ₀ M n =
      (((n / 2 : ℕ) : ℝ) / (M : ℝ)) * algoBlockDist φ₀ M (M / (n / 2)) := by
  rfl

/-- Balanced block-size schedule placing `N % n` blocks of size `N / n + 1` followed by
`n - N % n` blocks of size `N / n`. -/
def algoBlockSize (N n : ℕ) (i : Fin n) : ℕ :=
  if (i : ℕ) < N % n then N / n + 1 else N / n

/-- Definitional equation for `algoBlockSize`. -/
lemma algoBlockSize_def (N n : ℕ) (i : Fin n) :
    algoBlockSize N n i = if (i : ℕ) < N % n then N / n + 1 else N / n := by
  rfl

/-- Prefix sample index of block `i` under the balanced single-pass schedule `algoBlockSize`. -/
def algoBlockOffset (N n : ℕ) (i : Fin n) : ℕ :=
  if (i : ℕ) < N % n then (i : ℕ) * (N / n + 1)
  else (N % n) * (N / n + 1) + ((i : ℕ) - N % n) * (N / n)

/-- Definitional equation for `algoBlockOffset`. -/
lemma algoBlockOffset_def (N n : ℕ) (i : Fin n) :
    algoBlockOffset N n i =
      if (i : ℕ) < N % n then (i : ℕ) * (N / n + 1)
      else (N % n) * (N / n + 1) + ((i : ℕ) - N % n) * (N / n) := by
  rfl

/-- Single-pass midpoint codebook on `smallCircle φ₀` placing `N % n` blocks of size `N / n + 1`
followed by `n - N % n` blocks of size `N / n`, each represented by its azimuthal midpoint. -/
def algoOneCircleCodebook (φ₀ : ℝ) (N n : ℕ) : Finset UnitSphere2 :=
  @Finset.image _ _ (Classical.decEq _)
    (fun i : Fin n ↦
      spherePoint φ₀
        (((algoBlockOffset N n i : ℝ) + ((algoBlockSize N n i : ℝ) - 1) / 2) *
          (2 * Real.pi / (N : ℝ))))
    Finset.univ

/-- Definitional equation for `algoOneCircleCodebook`. -/
lemma algoOneCircleCodebook_def (φ₀ : ℝ) (N n : ℕ) :
    algoOneCircleCodebook φ₀ N n =
      @Finset.image _ _ (Classical.decEq _)
        (fun i : Fin n ↦
          spherePoint φ₀
            (((algoBlockOffset N n i : ℝ) + ((algoBlockSize N n i : ℝ) - 1) / 2) *
              (2 * Real.pi / (N : ℝ))))
        Finset.univ := by
  rfl

/-- Membership characterization for `algoOneCircleCodebook`. -/
@[simp]
theorem mem_algoOneCircleCodebook {φ₀ : ℝ} {N n : ℕ} {p : UnitSphere2} :
    p ∈ algoOneCircleCodebook φ₀ N n ↔
      ∃ i : Fin n,
        spherePoint φ₀
          (((algoBlockOffset N n i : ℝ) + ((algoBlockSize N n i : ℝ) - 1) / 2) *
            (2 * Real.pi / (N : ℝ))) = p := by
  rw [algoOneCircleCodebook_def, @Finset.mem_image _ _ (Classical.decEq _)]
  simp

/-- Two-circle codebook placing `k = n / 2` regular midpoint codepoints on `smallCircle φ₀` and
`k = n / 2` half-turn-shifted regular midpoint codepoints on `smallCircle (-φ₀)`. -/
def algoTwoCircleCodebook (φ₀ : ℝ) (M n : ℕ) : Finset UnitSphere2 :=
  let k := n / 2
  smallCircleRegularCodebook φ₀ M k 0 ∪
    smallCircleRegularCodebook (-φ₀) M k (((M / 2 : ℕ) : ℝ) * (2 * Real.pi / (M : ℝ)))

/-- Definitional equation for `algoTwoCircleCodebook`. -/
lemma algoTwoCircleCodebook_def (φ₀ : ℝ) (M n : ℕ) :
    algoTwoCircleCodebook φ₀ M n =
      smallCircleRegularCodebook φ₀ M (n / 2) 0 ∪
        smallCircleRegularCodebook (-φ₀) M (n / 2)
          (((M / 2 : ℕ) : ℝ) * (2 * Real.pi / (M : ℝ))) := by
  rfl

/-- Membership characterization for `algoTwoCircleCodebook`. -/
@[simp]
theorem mem_algoTwoCircleCodebook {φ₀ : ℝ} {M n : ℕ} {p : UnitSphere2} :
    p ∈ algoTwoCircleCodebook φ₀ M n ↔
      p ∈ smallCircleRegularCodebook φ₀ M (n / 2) 0 ∨
        p ∈ smallCircleRegularCodebook (-φ₀) M (n / 2)
          (((M / 2 : ℕ) : ℝ) * (2 * Real.pi / (M : ℝ))) := by
  rw [algoTwoCircleCodebook_def, Finset.mem_union]

/-! ### 2. Exact Error Evaluation and Boundary Cases -/

/-- The algorithmic block distortion routine agrees identically with `smallCircleBlockDist`. -/
theorem algoBlockDist_eq_smallCircleBlockDist (φ₀ : ℝ) (M s : ℕ) :
    algoBlockDist φ₀ M s = smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) s := by
  rw [algoBlockDist_def, smallCircleBlockDist_def]

/-- Along the equator (`φ₀ = 0`), the algorithmic block distortion reduces to the closed-form
quadratic block distortion `blockTotalDistEquator` whenever `s ≤ M`. -/
theorem algoBlockDist_zero_eq_blockTotalDistEquator {M s : ℕ} (hM : 1 ≤ M) (hs : s ≤ M) :
    algoBlockDist 0 M s = blockTotalDistEquator (2 * Real.pi / (M : ℝ)) s := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [algoBlockDist_eq_smallCircleBlockDist]
  apply smallCircleBlockDist_zero_lat (by positivity)
  rw [mul_div_assoc', div_le_iff₀ hMpos]
  have hsM : (s : ℝ) ≤ (M : ℝ) := by exact_mod_cast hs
  nlinarith [Real.pi_pos]

/-- Exactness of `algoOneCircleError` for circle-constrained single-circle quantization on
`smallCircle φ₀` (`φ₀ ∈ [0, π / 2)`). -/
theorem algoOneCircleError_eq_modelIII {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    algoOneCircleError φ₀ N n =
      constrainedQuantError (smallCircle φ₀) (smallCircleSample φ₀ N) n := by
  rw [algoOneCircleError_def, algoBlockDist_eq_smallCircleBlockDist,
    algoBlockDist_eq_smallCircleBlockDist, modelIII_nondivisible_exact h0 hπ hN hn]

/-- Exactness of `algoOneCircleError` at zero latitude for equatorial quantization. -/
theorem algoOneCircleError_zero_eq_modelI {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    algoOneCircleError 0 N n = constrainedQuantError equator (equatorSample N) n := by
  rw [algoOneCircleError_eq_modelIII le_rfl Real.pi_div_two_pos hN hn, modelIII_zero_lat_eq_modelI]

/-- Boundary regime `n ≥ N`: both the algorithmic evaluator and the optimal single-circle
quantization error vanish identically. -/
theorem algoOneCircleError_eq_zero_of_le {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N n : ℕ} (hN : 1 ≤ N) (hNn : N ≤ n) :
    algoOneCircleError φ₀ N n = 0 ∧
      constrainedQuantError (smallCircle φ₀) (smallCircleSample φ₀ N) n = 0 := by
  have hn : 1 ≤ n := le_trans hN hNn
  have hzero : algoOneCircleError φ₀ N n = 0 := by
    rw [algoOneCircleError_def, algoBlockDist_eq_smallCircleBlockDist,
      algoBlockDist_eq_smallCircleBlockDist]
    rcases eq_or_lt_of_le hNn with rfl | hlt
    · simp [Nat.div_self (by omega : 0 < N)]
    · simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
  exact ⟨hzero, by rw [← algoOneCircleError_eq_modelIII h0 hπ hN hn, hzero]⟩

/-- Boundary regime `n = 1`: all `N` samples form a single block, and both the algorithmic
evaluator and the optimal single-circle error equal `(1 / N) · smallCircleBlockDist`. -/
theorem algoOneCircleError_one {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N : ℕ} (hN : 1 ≤ N) :
    algoOneCircleError φ₀ N 1 =
        (1 / (N : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) N ∧
      constrainedQuantError (smallCircle φ₀) (smallCircleSample φ₀ N) 1 =
        (1 / (N : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) N := by
  have hone : algoOneCircleError φ₀ N 1 =
      (1 / (N : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ)) N := by
    rw [algoOneCircleError_def, algoBlockDist_eq_smallCircleBlockDist,
      algoBlockDist_eq_smallCircleBlockDist]
    simp [Nat.mod_one]
  exact ⟨hone, by rw [← algoOneCircleError_eq_modelIII h0 hπ hN le_rfl, hone]⟩

/-- For `n = 1`, `algoOneCircleCodebook` reduces to the singleton circular midpoint codebook. -/
theorem algoOneCircleCodebook_one (φ₀ : ℝ) (N : ℕ) :
    algoOneCircleCodebook φ₀ N 1 =
      {spherePoint φ₀ (((N : ℝ) - 1) / 2 * (2 * Real.pi / (N : ℝ)))} := by
  ext p
  rw [mem_algoOneCircleCodebook, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [hi, algoBlockOffset_def, algoBlockSize_def]
    simp [Nat.mod_one]
  · rintro rfl
    refine ⟨⟨0, by omega⟩, ?_⟩
    rw [algoBlockOffset_def, algoBlockSize_def]
    simp [Nat.mod_one]

/-- Exactness of `algoTwoCircleError` for circle-constrained two-circle quantization in the even
divisible case `n = 2k`, `k ∣ M`, `φ₀ ∈ (π / 4, π / 2)`. -/
theorem algoTwoCircleError_eq_modelII {φ₀ : ℝ} (hlo : Real.pi / 4 < φ₀)
    (hhi : φ₀ < Real.pi / 2) {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hdvd : k ∣ M) :
    algoTwoCircleError φ₀ M (2 * k) =
      constrainedQuantError (twoSmallCircles φ₀) (twoCircleSample φ₀ M) (2 * k) := by
  rw [algoTwoCircleError_def, show 2 * k / 2 = k by omega,
    algoBlockDist_eq_smallCircleBlockDist, modelII_divisible_exact hlo hhi hM hk hdvd]

/-! ### 3. Exact Optimality of the Algorithmic Codebooks -/

private lemma algoBlockOffset_add_size_le_offset {N n : ℕ} {i j : Fin n} (hij : i < j) :
    algoBlockOffset N n i + algoBlockSize N n i ≤ algoBlockOffset N n j := by
  rw [algoBlockOffset_def, algoBlockOffset_def, algoBlockSize_def]
  have hij_lt : (i : ℕ) < (j : ℕ) := hij
  split_ifs with hi hj hj
  · calc (i : ℕ) * (N / n + 1) + (N / n + 1)
        = ((i : ℕ) + 1) * (N / n + 1) := by ring
      _ ≤ (j : ℕ) * (N / n + 1) := Nat.mul_le_mul_right _ hij_lt
  · calc (i : ℕ) * (N / n + 1) + (N / n + 1)
        = ((i : ℕ) + 1) * (N / n + 1) := by ring
      _ ≤ (N % n) * (N / n + 1) := Nat.mul_le_mul_right _ hi
      _ ≤ (N % n) * (N / n + 1) + ((j : ℕ) - N % n) * (N / n) := Nat.le_add_right _ _
  · omega
  · have hsub : (i : ℕ) - N % n + 1 ≤ (j : ℕ) - N % n := by omega
    calc (N % n) * (N / n + 1) + ((i : ℕ) - N % n) * (N / n) + N / n
        = (N % n) * (N / n + 1) + ((i : ℕ) - N % n + 1) * (N / n) := by ring
      _ ≤ (N % n) * (N / n + 1) + ((j : ℕ) - N % n) * (N / n) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hsub) _

private lemma algoBlockOffset_add_size_le {N n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    algoBlockOffset N n i + algoBlockSize N n i ≤ N := by
  rw [algoBlockOffset_def, algoBlockSize_def]
  have hmod : N % n < n := Nat.mod_lt N (by omega)
  have hdiv : n * (N / n) + N % n = N := Nat.div_add_mod N n
  have hilt : (i : ℕ) < n := i.is_lt
  split_ifs with hi
  · calc (i : ℕ) * (N / n + 1) + (N / n + 1)
        = ((i : ℕ) + 1) * (N / n + 1) := by ring
      _ ≤ (N % n) * (N / n + 1) := Nat.mul_le_mul_right _ hi
      _ = (N % n) * (N / n) + N % n := by ring
      _ ≤ n * (N / n) + N % n := Nat.add_le_add_right (Nat.mul_le_mul_right _ hmod.le) _
      _ = N := hdiv
  · have hrew : N % n + ((i : ℕ) - N % n) + 1 = (i : ℕ) + 1 := by omega
    calc (N % n) * (N / n + 1) + ((i : ℕ) - N % n) * (N / n) + N / n
        = (N % n + ((i : ℕ) - N % n) + 1) * (N / n) + N % n := by ring
      _ = ((i : ℕ) + 1) * (N / n) + N % n := by rw [hrew]
      _ ≤ n * (N / n) + N % n := Nat.add_le_add_right (Nat.mul_le_mul_right _ hilt) _
      _ = N := hdiv

private lemma card_filter_lt_mod {n r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r)).card = r := by
  have hbij : (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r)).card =
      (Finset.univ : Finset (Fin r)).card := by
    symm
    refine Finset.card_bij (fun i _ ↦ ⟨(i : ℕ), by omega⟩)
      (fun i _ ↦ by simp [i.is_lt])
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
      (fun k hk ↦ ⟨⟨(k : ℕ), (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  simpa using hbij

private lemma card_filter_not_lt_mod {n r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < r)).card = n - r := by
  have hbij : (Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < r)).card =
      (Finset.univ : Finset (Fin (n - r))).card := by
    symm
    refine Finset.card_bij (fun i _ ↦ ⟨r + (i : ℕ), by omega⟩)
      (fun i _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨⟨(k : ℕ) - r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
  simpa using hbij

private lemma algoBlockSize_cost_sum {N n : ℕ} (hn : 1 ≤ n) (S : ℕ → ℝ) :
    ∑ i : Fin n, S (algoBlockSize N n i) =
      ((n - N % n : ℕ) : ℝ) * S (N / n) + ((N % n : ℕ) : ℝ) * S (N / n + 1) := by
  have hmod : N % n ≤ n := (Nat.mod_lt N (by omega)).le
  have h1 := card_filter_lt_mod hmod
  have h2 := card_filter_not_lt_mod hmod
  simp_rw [algoBlockSize_def, apply_ite S, Finset.sum_ite, Finset.sum_const, h1, h2, nsmul_eq_mul]
  ring

private lemma algoBlockSize_sum {N n : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin n, algoBlockSize N n i = N := by
  have hR := algoBlockSize_cost_sum (N := N) hn (fun x : ℕ ↦ (x : ℝ))
  simp only [← Nat.cast_sum] at hR
  have hmod : N % n ≤ n := (Nat.mod_lt N (by omega)).le
  have hdiv := Nat.div_add_mod N n
  have hnat : ((n - N % n : ℕ) : ℝ) * ((N / n : ℕ) : ℝ) +
      ((N % n : ℕ) : ℝ) * ((N / n + 1 : ℕ) : ℝ) = (N : ℝ) := by
    rw [Nat.cast_sub hmod, Nat.cast_add, Nat.cast_one]
    have hdivR : (n : ℝ) * ((N / n : ℕ) : ℝ) + ((N % n : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast hdiv
    linarith
  exact_mod_cast hR.trans hnat

/-- Exact optimality of the single-pass midpoint codebook `algoOneCircleCodebook`: for every
`φ₀ ∈ [0, π / 2)` and `1 ≤ n ≤ N`, the codebook is nonempty, has exact cardinality `n`, lies on
`smallCircle φ₀`, and attains distortion equal to `algoOneCircleError φ₀ N n`. -/
theorem algoOneCircleCodebook_optimal {φ₀ : ℝ} (h0 : 0 ≤ φ₀) (hπ : φ₀ < Real.pi / 2)
    {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    let Q := algoOneCircleCodebook φ₀ N n
    Q.Nonempty ∧ Q.card = n ∧ (↑Q : Set UnitSphere2) ⊆ smallCircle φ₀ ∧
      discreteDistortion (smallCircleSample φ₀ N) Q = algoOneCircleError φ₀ N n := by
  classical
  intro Q
  have hN : 1 ≤ N := le_trans hn hnN
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hΔpos : 0 < 2 * Real.pi / (N : ℝ) := by positivity
  have hcos : Real.cos φ₀ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hπ⟩).ne'
  have hq1 : 1 ≤ N / n := Nat.div_pos hnN (by omega)
  have hsz1 : ∀ i : Fin n, 1 ≤ algoBlockSize N n i := fun i ↦ by
    rw [algoBlockSize_def]
    split_ifs <;> omega
  have hadd_le : ∀ i : Fin n, algoBlockOffset N n i + algoBlockSize N n i ≤ N :=
    algoBlockOffset_add_size_le hn
  have hsz_le : ∀ i : Fin n, algoBlockSize N n i ≤ N := fun i ↦ by
    have := hadd_le i; omega
  let θ : Fin n → ℝ := fun i ↦
    ((algoBlockOffset N n i : ℝ) + ((algoBlockSize N n i : ℝ) - 1) / 2) *
      (2 * Real.pi / (N : ℝ))
  have hθ_range : ∀ i : Fin n, 0 ≤ θ i ∧ θ i < 2 * Real.pi := fun i ↦ by
    have h1 : (1 : ℝ) ≤ (algoBlockSize N n i : ℝ) := by exact_mod_cast hsz1 i
    have hle : (algoBlockOffset N n i : ℝ) + (algoBlockSize N n i : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hadd_le i
    constructor
    · exact mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (algoBlockOffset N n i)]) hΔpos.le
    · have hlt : (algoBlockOffset N n i : ℝ) + ((algoBlockSize N n i : ℝ) - 1) / 2 < (N : ℝ) := by
        linarith
      calc θ i < (N : ℝ) * (2 * Real.pi / (N : ℝ)) := mul_lt_mul_of_pos_right hlt hΔpos
        _ = 2 * Real.pi := by field_simp [hNposR.ne']
  have hθ_strict : StrictMono θ := fun i j hij ↦ by
    have hi1 : (1 : ℝ) ≤ (algoBlockSize N n i : ℝ) := by exact_mod_cast hsz1 i
    have hj1 : (1 : ℝ) ≤ (algoBlockSize N n j : ℝ) := by exact_mod_cast hsz1 j
    have hle : (algoBlockOffset N n i : ℝ) + (algoBlockSize N n i : ℝ) ≤
        (algoBlockOffset N n j : ℝ) := by
      exact_mod_cast algoBlockOffset_add_size_le_offset hij
    exact mul_lt_mul_of_pos_right (by linarith) hΔpos
  have hinj : Function.Injective (fun i : Fin n ↦ spherePoint φ₀ (θ i)) := fun i j hij ↦ by
    obtain ⟨k, hk⟩ := (spherePoint_eq_iff hcos).mp hij
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hlt1 : (k : ℝ) < 1 := by nlinarith [hθ_range i, hθ_range j]
    have hgt1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [hθ_range i, hθ_range j]
    have hk0 : k = 0 := by
      have h1 : k < 1 := by exact_mod_cast hlt1
      have h2 : -1 < k := by exact_mod_cast hgt1
      omega
    have hθeq : θ i = θ j := by
      rw [hk0, Int.cast_zero, zero_mul] at hk
      linarith
    exact hθ_strict.injective hθeq
  have hQne : Q.Nonempty := ⟨spherePoint φ₀ (θ ⟨0, by omega⟩),
    mem_algoOneCircleCodebook.mpr ⟨⟨0, by omega⟩, rfl⟩⟩
  have hQcard : Q.card = n := by
    have hbij : Q.card = (Finset.univ : Finset (Fin n)).card := by
      symm
      refine Finset.card_bij (fun i _ ↦ spherePoint φ₀ (θ i))
        (fun i _ ↦ mem_algoOneCircleCodebook.mpr ⟨i, rfl⟩)
        (fun _ _ _ _ h ↦ hinj h)
        (fun p hp ↦ by
          obtain ⟨i, rfl⟩ := mem_algoOneCircleCodebook.mp hp
          exact ⟨i, Finset.mem_univ i, rfl⟩)
    simpa using hbij
  have hQsub : (↑Q : Set UnitSphere2) ⊆ smallCircle φ₀ := fun p hp ↦ by
    obtain ⟨i, rfl⟩ := mem_algoOneCircleCodebook.mp (Finset.mem_coe.mp hp)
    exact spherePoint_mem_smallCircle φ₀ (θ i)
  have hdisj : ∀ i j : Fin n, i ≠ j →
      Disjoint (cyclicBlock N (algoBlockOffset N n i) (algoBlockSize N n i) hNpos)
        (cyclicBlock N (algoBlockOffset N n j) (algoBlockSize N n j) hNpos) := fun i j hij ↦ by
    rw [Finset.disjoint_left]
    intro r hri hrj
    obtain ⟨ji, hji, hei⟩ := mem_cyclicBlock.mp hri
    obtain ⟨jj, hjj, hej⟩ := mem_cyclicBlock.mp hrj
    rw [Nat.mod_eq_of_lt (by have := hadd_le i; omega)] at hei
    rw [Nat.mod_eq_of_lt (by have := hadd_le j; omega)] at hej
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle := algoBlockOffset_add_size_le_offset (N := N) hlt
      omega
    · have hle := algoBlockOffset_add_size_le_offset (N := N) hgt
      omega
  have hcover :
      Finset.univ.biUnion
          (fun i : Fin n ↦ cyclicBlock N (algoBlockOffset N n i) (algoBlockSize N n i) hNpos) =
        Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion fun i _ j _ hij ↦ hdisj i j hij, Fintype.card_fin,
      Finset.sum_congr rfl fun i _ ↦ card_cyclicBlock hNpos (hsz_le i), algoBlockSize_sum hn]
  have hmid := discreteDistortion_midpointCodebook_le φ₀ hNpos hn le_rfl
    (algoBlockOffset N n) (algoBlockSize N n) hsz_le hdisj hcover
  have hQ_eq : (Finset.univ.image fun i : Fin n ↦ spherePoint φ₀ (θ i)) = Q := by
    ext p
    rw [Finset.mem_image, mem_algoOneCircleCodebook]
    simp [θ]
  have hupper : discreteDistortion (smallCircleSample φ₀ N) Q ≤ algoOneCircleError φ₀ N n := by
    have hdist := hmid.2.2.2
    rw [hQ_eq] at hdist
    refine hdist.trans_eq ?_
    rw [algoBlockSize_cost_sum hn (smallCircleBlockDist φ₀ (2 * Real.pi / (N : ℝ))),
      algoOneCircleError_def, algoBlockDist_eq_smallCircleBlockDist,
      algoBlockDist_eq_smallCircleBlockDist]
  have hlower : algoOneCircleError φ₀ N n ≤ discreteDistortion (smallCircleSample φ₀ N) Q := by
    rw [algoOneCircleError_eq_modelIII h0 hπ hN hn]
    exact constrainedQuantError_le hQne hQcard.le hQsub
  exact ⟨hQne, hQcard, hQsub, le_antisymm hupper hlower⟩

/-- Exact optimality of the single-pass midpoint codebook along the equator (`φ₀ = 0`). -/
theorem algoOneCircleCodebook_zero_optimal {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    let Q := algoOneCircleCodebook 0 N n
    Q.Nonempty ∧ Q.card = n ∧ (↑Q : Set UnitSphere2) ⊆ equator ∧
      discreteDistortion (equatorSample N) Q = algoOneCircleError 0 N n := by
  have h := algoOneCircleCodebook_optimal (le_refl (0 : ℝ)) Real.pi_div_two_pos hn hnN
  have hs : equatorSample N = smallCircleSample 0 N :=
    funext fun k ↦ by rw [equatorSample_def, smallCircleSample_def]
  rw [equator_def, hs]
  exact h

private lemma smallCircle_disjoint_neg_lat {φ₀ : ℝ} (h0 : 0 < φ₀) (hπ : φ₀ < Real.pi / 2) :
    Disjoint (smallCircle φ₀) (smallCircle (-φ₀)) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  rw [smallCircle_def] at hp1 hp2
  obtain ⟨θ₁, rfl⟩ := hp1
  obtain ⟨θ₂, hθ₂⟩ := hp2
  have hz := congr_arg (fun q : UnitSphere2 ↦ (q : EuclideanSpace ℝ (Fin 3)) 2) hθ₂
  simp only [coe_spherePoint, sphereVec_two, Real.sin_neg] at hz
  have hsin : 0 < Real.sin φ₀ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  linarith

private lemma sphereSetDist_reflectXY_eq {Q Q' : Finset UnitSphere2}
    (hQ' : ∀ q', q' ∈ Q' ↔ ∃ q ∈ Q, reflectXY q = q') (x : UnitSphere2) :
    Metric.sphereSetDist Q' (reflectXY x) = Metric.sphereSetDist Q x := by
  by_cases hQ : Q.Nonempty
  · have hQ'_ne : Q'.Nonempty := by
      obtain ⟨q, hq⟩ := hQ
      exact ⟨reflectXY q, (hQ' _).mpr ⟨q, hq, rfl⟩⟩
    apply le_antisymm
    · obtain ⟨q, hq, hEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ x
      rw [← hEq, ← sphericalDist_reflectXY]
      exact Metric.sphereSetDist_le ((hQ' _).mpr ⟨q, hq, rfl⟩) _
    · obtain ⟨q', hq', hEq⟩ := Metric.exists_mem_sphereSetDist_eq hQ'_ne (reflectXY x)
      obtain ⟨q, hq, rfl⟩ := (hQ' q').mp hq'
      rw [sphericalDist_reflectXY] at hEq
      rw [← hEq]
      exact Metric.sphereSetDist_le hq x
  · have hQ'_empty : ¬ Q'.Nonempty := by
      rintro ⟨q', hq'⟩
      obtain ⟨q, hq, _⟩ := (hQ' q').mp hq'
      exact hQ ⟨q, hq⟩
    rw [Metric.sphereSetDist_def, Metric.sphereSetDist_def,
      dite_eq_right_iff.mpr fun h ↦ absurd h hQ'_empty,
      dite_eq_right_iff.mpr fun h ↦ absurd h hQ]

private lemma discreteDistortion_neg_lat_reflectXY (φ₀ : ℝ) (M : ℕ) {Q Q' : Finset UnitSphere2}
    (hQ' : ∀ q', q' ∈ Q' ↔ ∃ q ∈ Q, reflectXY q = q') :
    discreteDistortion (smallCircleSample (-φ₀) M) Q =
      discreteDistortion (smallCircleSample φ₀ M) Q' := by
  rw [discreteDistortion_def, discreteDistortion_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsample : smallCircleSample (-φ₀) M k = reflectXY (smallCircleSample φ₀ M k) := by
    rw [smallCircleSample_def, smallCircleSample_def, reflectXY_spherePoint]
  have hQ_rev : ∀ q, q ∈ Q ↔ ∃ q' ∈ Q', reflectXY q' = q := fun q ↦
    ⟨fun hq ↦ ⟨reflectXY q, (hQ' _).mpr ⟨q, hq, rfl⟩, reflectXY_reflectXY q⟩,
      fun ⟨q', hq', hEq⟩ ↦ by
        obtain ⟨q₁, hq₁, rfl⟩ := (hQ' q').mp hq'
        rw [reflectXY_reflectXY] at hEq
        rwa [← hEq]⟩
  rw [hsample, sphereSetDist_reflectXY_eq hQ_rev]

/-- Exact optimality of the two-circle algorithmic codebook `algoTwoCircleCodebook`: for
`φ₀ ∈ (π / 4, π / 2)` and `k ∣ M`, the codebook is nonempty, has exact cardinality `2k`, lies on
`twoSmallCircles φ₀`, attains distortion equal to `algoTwoCircleError φ₀ M (2 * k)`, and is
antipodally symmetric whenever `M` is even. -/
theorem algoTwoCircleCodebook_optimal {φ₀ : ℝ} (hlo : Real.pi / 4 < φ₀)
    (hhi : φ₀ < Real.pi / 2) {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hdvd : k ∣ M) :
    let Q := algoTwoCircleCodebook φ₀ M (2 * k)
    Q.Nonempty ∧ Q.card = 2 * k ∧ (↑Q : Set UnitSphere2) ⊆ twoSmallCircles φ₀ ∧
      discreteDistortion (twoCircleSample φ₀ M) Q = algoTwoCircleError φ₀ M (2 * k) ∧
      (Even M → ∀ q ∈ Q, -q ∈ Q) := by
  intro Q
  have h0 : 0 < φ₀ := by linarith [Real.pi_pos]
  have hcos : Real.cos φ₀ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hhi⟩).ne'
  have hcos_neg : Real.cos (-φ₀) ≠ 0 := by rwa [Real.cos_neg]
  set s : ℕ := M / 2
  set Qp : Finset UnitSphere2 := smallCircleRegularCodebook φ₀ M k 0
  set Qm : Finset UnitSphere2 :=
    smallCircleRegularCodebook (-φ₀) M k ((s : ℝ) * (2 * Real.pi / (M : ℝ)))
  have hQ_eq : Q = Qp ∪ Qm := by
    rw [show Q = algoTwoCircleCodebook φ₀ M (2 * k) from rfl, algoTwoCircleCodebook_def,
      show 2 * k / 2 = k by omega]
  have hQ_mem : ∀ q, q ∈ Q ↔ q ∈ Qp ∨ q ∈ Qm := fun q ↦ by rw [hQ_eq, Finset.mem_union]
  have hQp_ne : Qp.Nonempty := smallCircleRegularCodebook_nonempty φ₀ M hk 0
  have hQm_ne : Qm.Nonempty := smallCircleRegularCodebook_nonempty (-φ₀) M hk _
  have hQp_sub : (↑Qp : Set UnitSphere2) ⊆ smallCircle φ₀ :=
    smallCircleRegularCodebook_subset φ₀ M k 0
  have hQm_sub : (↑Qm : Set UnitSphere2) ⊆ smallCircle (-φ₀) :=
    smallCircleRegularCodebook_subset (-φ₀) M k _
  have hdisj : Disjoint Qp Qm := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
    Set.disjoint_left.mp (smallCircle_disjoint_neg_lat h0 hhi)
      (hQp_sub (Finset.mem_coe.mpr hp1)) (hQm_sub (Finset.mem_coe.mpr hp2))
  have hQne : Q.Nonempty := hQ_eq ▸ hQp_ne.mono Finset.subset_union_left
  have hQcard : Q.card = 2 * k := by
    rw [hQ_eq, Finset.card_union_of_disjoint hdisj,
      smallCircleRegularCodebook_card hcos hM hk hdvd 0,
      smallCircleRegularCodebook_card hcos_neg hM hk hdvd _]
    omega
  have hQsub : (↑Q : Set UnitSphere2) ⊆ twoSmallCircles φ₀ := fun p hp ↦ by
    rw [twoSmallCircles_def]
    rcases (hQ_mem p).mp (Finset.mem_coe.mp hp) with h1 | h2
    · exact Or.inl (hQp_sub (Finset.mem_coe.mpr h1))
    · exact Or.inr (hQm_sub (Finset.mem_coe.mpr h2))
  have hdec := (modelII_no_cross_circle_of_gt_pi_div_four hlo hhi hQp_sub hQm_sub hQ_mem
    hQp_ne hQm_ne).2.2 M
  have hdist_p : discreteDistortion (smallCircleSample φ₀ M) Qp =
      ((k : ℝ) / (M : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (M / k) := by
    have hopt := (modelIII_divisible_optimal_codebook h0.le hhi hM hk hdvd 0).2.2.2
    simp only [Nat.cast_zero, zero_mul] at hopt
    rw [hopt, modelIII_divisible_exact h0.le hhi hM hk hdvd]
  have hdist_m : discreteDistortion (smallCircleSample (-φ₀) M) Qm =
      ((k : ℝ) / (M : ℝ)) * smallCircleBlockDist φ₀ (2 * Real.pi / (M : ℝ)) (M / k) := by
    set Qm' : Finset UnitSphere2 :=
      smallCircleRegularCodebook φ₀ M k ((s : ℝ) * (2 * Real.pi / (M : ℝ)))
    have hQ'_mem : ∀ q', q' ∈ Qm' ↔ ∃ q ∈ Qm, reflectXY q = q' := fun q' ↦ by
      rw [mem_smallCircleRegularCodebook]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨_, mem_smallCircleRegularCodebook.mpr ⟨i, rfl⟩,
          by rw [reflectXY_spherePoint, neg_neg]⟩
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨i, rfl⟩ := mem_smallCircleRegularCodebook.mp hq
        exact ⟨i, by rw [reflectXY_spherePoint, neg_neg]⟩
    rw [discreteDistortion_neg_lat_reflectXY φ₀ M hQ'_mem,
      (modelIII_divisible_optimal_codebook h0.le hhi hM hk hdvd s).2.2.2,
      modelIII_divisible_exact h0.le hhi hM hk hdvd]
  have hdist : discreteDistortion (twoCircleSample φ₀ M) Q = algoTwoCircleError φ₀ M (2 * k) := by
    rw [hdec, hdist_p, hdist_m, algoTwoCircleError_def, show 2 * k / 2 = k by omega,
      algoBlockDist_eq_smallCircleBlockDist]
    ring
  refine ⟨hQne, hQcard, hQsub, hdist, ?_⟩
  rintro ⟨r, hr⟩ q hq
  have hs_eq : (s : ℝ) * (2 * Real.pi / (M : ℝ)) = Real.pi := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have h2s : (2 : ℝ) * (s : ℝ) = (M : ℝ) := by exact_mod_cast (show 2 * s = M by omega)
    field_simp [hM_pos.ne']
    linarith
  rcases (hQ_mem q).mp hq with hqp | hqm
  · obtain ⟨i, rfl⟩ := mem_smallCircleRegularCodebook.mp hqp
    refine (hQ_mem _).mpr (Or.inr (mem_smallCircleRegularCodebook.mpr ⟨i, ?_⟩))
    rw [neg_spherePoint, hs_eq]
    congr 1
    ring
  · obtain ⟨i, rfl⟩ := mem_smallCircleRegularCodebook.mp hqm
    refine (hQ_mem _).mpr (Or.inl (mem_smallCircleRegularCodebook.mpr ⟨i, ?_⟩))
    rw [neg_spherePoint, neg_neg, hs_eq]
    have harg : Real.pi +
        ((i : ℝ) * ((M / k : ℕ) : ℝ) + (((M / k : ℕ) : ℝ) - 1) / 2) *
          (2 * Real.pi / (M : ℝ)) + Real.pi =
        (0 + ((i : ℝ) * ((M / k : ℕ) : ℝ) + (((M / k : ℕ) : ℝ) - 1) / 2) *
          (2 * Real.pi / (M : ℝ))) + 2 * Real.pi := by
      ring
    rw [harg, spherePoint_add_two_pi]

end

end

end Papers.arxiv_2605_00006
