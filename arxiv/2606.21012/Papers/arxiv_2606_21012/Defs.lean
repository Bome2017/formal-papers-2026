module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiming Guo, Ayush Bhandari, "Asynchronous
   Multi-Channel USF: Modified CRT for Modulo Unfolding", arXiv:2606.21012 (v1),
   https://arxiv.org/abs/2606.21012. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asynchronous Multi-Channel Unlimited Sensing: Core Definitions

Core definitions and algebraic API for asynchronous multi-channel unlimited sensing (`MC-USF`):

1. **Centered modulo operator and integer folding index**:
   `centeredMod` ($\mathscr{M}_\lambda$) and `foldIndex` ($\gamma$), with exact sample
   decomposition $x = \mathscr{M}_\lambda(x) + 2\lambda \gamma$, range $[-\lambda, \lambda)$,
   and $2\lambda\mathbb{Z}$-periodicity.
2. **Complete-graph incidence matrix and $\ell_\infty$ norm**:
   `CompleteEdge`, `completeGraphIncidence` ($\mathbf{B} \in \mathbb{Z}^{L(L-1)/2 \times L}$),
   and `finLinftyNorm`, establishing the pairwise difference identity and null-space
   characterization $\mathbf{B}\mathbf{v} = \mathbf{0} \iff v_{l_1} = v_{l_2}$.
3. **Asynchronous multi-channel architecture and integer program**:
   `channelThreshold`, `lcmThreshold`, `channelSample`, `foldedMeasurement`,
   `groundTruthResidue`, `centerOffset`, `offsetSpread`, `maxOffsetSpread`,
   `offsetPerturbation`, `graphSmoothnessBound`, `residueBoxBound`, `IsFeasibleResidue`,
   `integerProgramObjective`, `IsConstrainedMinimizer`, and `reconstructSample`.

## Main declarations

* `centeredMod`, `foldIndex`, `centeredMod_eq_sub`, `sample_decomp`, `centeredMod_mem_Ico`
* `CompleteEdge`, `completeGraphIncidence`, `finLinftyNorm`,
  `completeGraphIncidence_mulVec_int_eq_zero_iff`
* `channelThreshold`, `maxThreshold`, `lcmThreshold`, `channelSample`, `foldedMeasurement`,
  `groundTruthResidue`, `centerOffset`, `offsetSpread`, `maxOffsetSpread`,
  `offsetPerturbation`, `graphSmoothnessBound`, `residueBoxBound`, `IsFeasibleResidue`,
  `integerProgramObjective`, `IsConstrainedMinimizer`, `reconstructSample`

## Source correspondence

From `main.tex` (`arXiv:2606.21012v1`, Section 2):
* Equations `(1)`–`(3)`: `channelSample`, `centeredMod`, `foldIndex`, `foldedMeasurement`,
  `groundTruthResidue`, `sample_decomp`
* Equations `(4)`–`(5)`: `CompleteEdge`, `completeGraphIncidence`, `finLinftyNorm`,
  `integerProgramObjective`
* Equations `(6)`–`(9)`: `centerOffset`, `offsetSpread`, `offsetPerturbation`,
  `graphSmoothnessBound`
* Equations `(10)`–`(13)`: `lcmThreshold`, `residueBoxBound`, `IsFeasibleResidue`,
  `IsConstrainedMinimizer`

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_21012

open scoped Matrix

public section

/-! ### 1. Centered Modulo Operator and Integer Folding Index -/

/-- Centered modulo folding operator $\mathscr{M}_\lambda(x) =
2\lambda(\llbracket x/(2\lambda) + 1/2 \rrbracket - 1/2)$ with threshold $\lambda > 0$. -/
noncomputable def centeredMod (lam x : ℝ) : ℝ :=
  2 * lam * (Int.fract (x / (2 * lam) + 1 / 2) - 1 / 2)

/-- Integer folding residue index $\gamma = \lfloor x/(2\lambda) + 1/2 \rfloor$. -/
noncomputable def foldIndex (lam x : ℝ) : ℤ :=
  ⌊x / (2 * lam) + 1 / 2⌋

theorem centeredMod_def (lam x : ℝ) :
    centeredMod lam x = 2 * lam * (Int.fract (x / (2 * lam) + 1 / 2) - 1 / 2) := by
  unfold centeredMod; rfl

theorem foldIndex_def (lam x : ℝ) :
    foldIndex lam x = ⌊x / (2 * lam) + 1 / 2⌋ := by
  unfold foldIndex; rfl

/-- Exact decomposition $\mathscr{M}_\lambda(x) = x - 2\lambda \lfloor x/(2\lambda) + 1/2 \rfloor$
for nonzero threshold $\lambda \ne 0$. -/
theorem centeredMod_eq_sub {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    centeredMod lam x = x - 2 * lam * (foldIndex lam x : ℝ) := by
  rw [centeredMod_def, foldIndex_def]
  have hfl : Int.fract (x / (2 * lam) + 1 / 2) =
      (x / (2 * lam) + 1 / 2) - (⌊x / (2 * lam) + 1 / 2⌋ : ℝ) :=
    eq_sub_of_add_eq (Int.fract_add_floor _)
  rw [hfl]
  have h2 : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam
  field_simp [h2]
  ring

/-- Sample decomposition identity $x = \mathscr{M}_\lambda(x) + 2\lambda \gamma$. -/
theorem sample_decomp {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    x = centeredMod lam x + 2 * lam * (foldIndex lam x : ℝ) := by
  rw [centeredMod_eq_sub hlam]
  ring

/-- The centered modulo output lies in the half-open interval $[-\lambda, \lambda)$ for
$\lambda > 0$. -/
theorem centeredMod_mem_Ico {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    centeredMod lam x ∈ Set.Ico (-lam) lam := by
  rw [centeredMod_def]
  have h0 : 0 ≤ Int.fract (x / (2 * lam) + 1 / 2) := Int.fract_nonneg _
  have h1 : Int.fract (x / (2 * lam) + 1 / 2) < 1 := Int.fract_lt_one _
  constructor <;> nlinarith

/-- Uniform amplitude bound $|\mathscr{M}_\lambda(x)| \le \lambda$ for $\lambda > 0$. -/
theorem abs_centeredMod_le {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    |centeredMod lam x| ≤ lam := by
  obtain ⟨hlo, hhi⟩ := centeredMod_mem_Ico hlam x
  exact abs_le.mpr ⟨hlo, le_of_lt hhi⟩

/-- Shifting by an integer multiple of $2\lambda$ increments `foldIndex` by that integer. -/
theorem foldIndex_add_two_mul_int {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) (k : ℤ) :
    foldIndex lam (x + 2 * lam * (k : ℝ)) = foldIndex lam x + k := by
  rw [foldIndex_def, foldIndex_def]
  have h2 : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam
  have heq : (x + 2 * lam * (k : ℝ)) / (2 * lam) + 1 / 2 =
      (x / (2 * lam) + 1 / 2) + (k : ℝ) := by
    field_simp [h2]
    ring
  rw [heq, Int.floor_add_intCast]

/-- Periodicity $\mathscr{M}_\lambda(x + 2\lambda k) = \mathscr{M}_\lambda(x)$ for
$k \in \mathbb{Z}$ and $\lambda \ne 0$. -/
theorem centeredMod_add_two_mul_int {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) (k : ℤ) :
    centeredMod lam (x + 2 * lam * (k : ℝ)) = centeredMod lam x := by
  rw [centeredMod_eq_sub hlam, centeredMod_eq_sub hlam, foldIndex_add_two_mul_int hlam]
  push_cast
  ring

/-- On $[-\lambda, \lambda)$, the folding residue index vanishes. -/
theorem foldIndex_eq_zero {lam : ℝ} (hlam : 0 < lam) {x : ℝ} (hx : x ∈ Set.Ico (-lam) lam) :
    foldIndex lam x = 0 := by
  rw [foldIndex_def, Int.floor_eq_zero_iff, Set.mem_Ico]
  have h2 : 0 < 2 * lam := by linarith
  have heq : x / (2 * lam) + 1 / 2 = (x + lam) / (2 * lam) := by
    field_simp [hlam.ne']
  rw [heq]
  constructor
  · exact div_nonneg (by linarith [hx.1]) h2.le
  · exact (div_lt_one h2).mpr (by linarith [hx.2])

/-- On $[-\lambda, \lambda)$, the centered modulo operator acts as the identity. -/
theorem centeredMod_eq_self {lam : ℝ} (hlam : 0 < lam) {x : ℝ} (hx : x ∈ Set.Ico (-lam) lam) :
    centeredMod lam x = x := by
  rw [centeredMod_eq_sub hlam.ne', foldIndex_eq_zero hlam hx]
  simp

/-! ### 2. Complete-Graph Incidence Matrix and $\ell_\infty$ Vector Norm -/

/-- Oriented edges `(l₁, l₂)` with `l₁ < l₂` of the complete graph $K_L$. -/
abbrev CompleteEdge (L : ℕ) := { p : Fin L × Fin L // p.1 < p.2 }

/-- Incidence matrix $\mathbf{B} \in \mathbb{Z}^{\binom{L}{2} \times L}$ of the complete graph
$K_L$, with $+1$ at the tail `e.1.1`, $-1$ at the head `e.1.2`, and $0$ elsewhere. -/
def completeGraphIncidence (L : ℕ) : Matrix (CompleteEdge L) (Fin L) ℤ :=
  Matrix.of fun e l ↦ if l = e.1.1 then 1 else if l = e.1.2 then -1 else 0

theorem completeGraphIncidence_def (L : ℕ) :
    completeGraphIncidence L =
      Matrix.of fun e l ↦ if l = e.1.1 then 1 else if l = e.1.2 then -1 else 0 := by
  unfold completeGraphIncidence; rfl

@[simp]
theorem completeGraphIncidence_apply (L : ℕ) (e : CompleteEdge L) (l : Fin L) :
    completeGraphIncidence L e l = if l = e.1.1 then 1 else if l = e.1.2 then -1 else 0 := by
  unfold completeGraphIncidence; rfl

/-- Entries of $\mathbf{B}$ lie in $\{-1, 0, 1\}$. -/
theorem completeGraphIncidence_mem_trichotomy (L : ℕ) (e : CompleteEdge L) (l : Fin L) :
    completeGraphIncidence L e l = 1 ∨ completeGraphIncidence L e l = -1 ∨
      completeGraphIncidence L e l = 0 := by
  simp only [completeGraphIncidence_apply]
  split_ifs <;> simp

/-- Applying $\mathbf{B}$ to an integer vector yields pairwise differences `v e.1.1 - v e.1.2`. -/
@[simp]
theorem completeGraphIncidence_mulVec_int_apply (L : ℕ) (v : Fin L → ℤ) (e : CompleteEdge L) :
    (completeGraphIncidence L *ᵥ v) e = v e.1.1 - v e.1.2 := by
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_add e.1.1 e.1.2 hne]
  · simp [hne.symm, sub_eq_add_neg]
  · intro l _ hl
    simp [hl.1, hl.2]
  · intro hl
    exact absurd (Finset.mem_univ _) hl
  · intro hl
    exact absurd (Finset.mem_univ _) hl

/-- Applying the real-cast incidence matrix $\mathbf{B}$ to a real vector yields pairwise
differences `v e.1.1 - v e.1.2`. -/
@[simp]
theorem completeGraphIncidence_map_mulVec_apply (L : ℕ) (v : Fin L → ℝ) (e : CompleteEdge L) :
    ((completeGraphIncidence L).map (Int.cast : ℤ → ℝ) *ᵥ v) e = v e.1.1 - v e.1.2 := by
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_add e.1.1 e.1.2 hne]
  · simp [hne.symm, sub_eq_add_neg]
  · intro l _ hl
    simp [hl.1, hl.2]
  · intro hl
    exact absurd (Finset.mem_univ _) hl
  · intro hl
    exact absurd (Finset.mem_univ _) hl

/-- The null space of $\mathbf{B}$ on $\mathbb{Z}^L$ consists of constant vectors $c \mathbf{1}$. -/
theorem completeGraphIncidence_mulVec_int_eq_zero_iff (L : ℕ) (v : Fin L → ℤ) :
    completeGraphIncidence L *ᵥ v = 0 ↔ ∀ l₁ l₂ : Fin L, v l₁ = v l₂ := by
  constructor
  · intro h l₁ l₂
    rcases lt_trichotomy l₁ l₂ with hlt | rfl | hgt
    · have h0 := congr_fun h ⟨(l₁, l₂), hlt⟩
      simp only [completeGraphIncidence_mulVec_int_apply, Pi.zero_apply, sub_eq_zero] at h0
      exact h0
    · rfl
    · have h0 := congr_fun h ⟨(l₂, l₁), hgt⟩
      simp only [completeGraphIncidence_mulVec_int_apply, Pi.zero_apply, sub_eq_zero] at h0
      exact h0.symm
  · intro h
    ext e
    simp [h e.1.1 e.1.2]

/-- Supremum $\ell_\infty$ vector norm $\|v\|_{\ell_\infty} = \sup_i |v_i|$. -/
noncomputable def finLinftyNorm {ι : Type*} (v : ι → ℝ) : ℝ :=
  sSup (Set.range fun i : ι ↦ |v i|)

theorem finLinftyNorm_def {ι : Type*} (v : ι → ℝ) :
    finLinftyNorm v = sSup (Set.range fun i : ι ↦ |v i|) := by
  unfold finLinftyNorm; rfl

/-- Nonnegativity of `finLinftyNorm` (including on empty index types where `sSup ∅ = 0`). -/
theorem finLinftyNorm_nonneg {ι : Type*} [Finite ι] (v : ι → ℝ) :
    0 ≤ finLinftyNorm v := by
  rw [finLinftyNorm_def]
  rcases isEmpty_or_nonempty ι with hemp | hne
  · rw [Set.range_eq_empty_iff.mpr hemp, Real.sSup_empty]
  · obtain ⟨i₀⟩ := hne
    exact (abs_nonneg (v i₀)).trans (le_csSup (Set.finite_range _).bddAbove ⟨i₀, rfl⟩)

/-- Every coordinate magnitude is bounded by `finLinftyNorm v`. -/
theorem abs_apply_le_finLinftyNorm {ι : Type*} [Finite ι] (v : ι → ℝ) (i : ι) :
    |v i| ≤ finLinftyNorm v := by
  rw [finLinftyNorm_def]
  exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

/-- Characterization of `finLinftyNorm v ≤ C` for `0 ≤ C`. -/
theorem finLinftyNorm_le_iff {ι : Type*} [Finite ι] (v : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    finLinftyNorm v ≤ C ↔ ∀ i : ι, |v i| ≤ C := by
  constructor
  · intro h i
    exact (abs_apply_le_finLinftyNorm v i).trans h
  · intro h
    rw [finLinftyNorm_def]
    rcases isEmpty_or_nonempty ι with hemp | hne
    · rw [Set.range_eq_empty_iff.mpr hemp, Real.sSup_empty]
      exact hC
    · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact h i)

/-- Characterization of `finLinftyNorm v < C` for `0 < C`. -/
theorem finLinftyNorm_lt_iff {ι : Type*} [Finite ι] (v : ι → ℝ) {C : ℝ} (hC : 0 < C) :
    finLinftyNorm v < C ↔ ∀ i : ι, |v i| < C := by
  constructor
  · intro h i
    exact lt_of_le_of_lt (abs_apply_le_finLinftyNorm v i) h
  · intro h
    rw [finLinftyNorm_def]
    rcases isEmpty_or_nonempty ι with hemp | hne
    · rw [Set.range_eq_empty_iff.mpr hemp, Real.sSup_empty]
      exact hC
    · let _ := Fintype.ofFinite ι
      obtain ⟨imax, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i : ι ↦ |v i|)
        Finset.univ_nonempty
      have hsup : sSup (Set.range fun i : ι ↦ |v i|) ≤ |v imax| :=
        csSup_le (Set.range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact hmax i (Finset.mem_univ i))
      exact lt_of_le_of_lt hsup (h imax)

/-- Triangle inequality for `finLinftyNorm`. -/
theorem finLinftyNorm_add_le {ι : Type*} [Finite ι] (u v : ι → ℝ) :
    finLinftyNorm (u + v) ≤ finLinftyNorm u + finLinftyNorm v := by
  rw [finLinftyNorm_le_iff _ (add_nonneg (finLinftyNorm_nonneg u) (finLinftyNorm_nonneg v))]
  intro i
  exact (abs_add_le (u i) (v i)).trans
    (add_le_add (abs_apply_le_finLinftyNorm u i) (abs_apply_le_finLinftyNorm v i))

/-- Subadditivity of `finLinftyNorm` for differences. -/
theorem finLinftyNorm_sub_le {ι : Type*} [Finite ι] (u v : ι → ℝ) :
    finLinftyNorm (u - v) ≤ finLinftyNorm u + finLinftyNorm v := by
  rw [finLinftyNorm_le_iff _ (add_nonneg (finLinftyNorm_nonneg u) (finLinftyNorm_nonneg v))]
  intro i
  exact (abs_sub (u i) (v i)).trans
    (add_le_add (abs_apply_le_finLinftyNorm u i) (abs_apply_le_finLinftyNorm v i))

/-- Scalar homogeneity of `finLinftyNorm`. -/
theorem finLinftyNorm_smul {ι : Type*} [Finite ι] (c : ℝ) (v : ι → ℝ) :
    finLinftyNorm (c • v) = |c| * finLinftyNorm v := by
  apply le_antisymm
  · rw [finLinftyNorm_le_iff _ (mul_nonneg (abs_nonneg c) (finLinftyNorm_nonneg v))]
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_finLinftyNorm v i) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp only [zero_smul, abs_zero, zero_mul]
      exact finLinftyNorm_nonneg _
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos, finLinftyNorm_le_iff _
        (div_nonneg (finLinftyNorm_nonneg _) hpos.le)]
      intro i
      rw [le_div_iff₀' hpos]
      have hi := abs_apply_le_finLinftyNorm (c • v) i
      simpa [Pi.smul_apply, smul_eq_mul, abs_mul] using hi

/-- The $\ell_\infty$ norm of $\mathbf{B}\mathbf{v}$ bounds all pairwise differences
$|v_{l_1} - v_{l_2}|$. -/
theorem finLinftyNorm_completeGraphIncidence_mulVec_le_iff (L : ℕ) (v : Fin L → ℝ)
    {C : ℝ} (hC : 0 ≤ C) :
    finLinftyNorm ((completeGraphIncidence L).map (Int.cast : ℤ → ℝ) *ᵥ v) ≤ C ↔
      ∀ l₁ l₂ : Fin L, |v l₁ - v l₂| ≤ C := by
  rw [finLinftyNorm_le_iff _ hC]
  constructor
  · intro h l₁ l₂
    rcases lt_trichotomy l₁ l₂ with hlt | rfl | hgt
    · simpa using h ⟨(l₁, l₂), hlt⟩
    · simpa using hC
    · rw [abs_sub_comm]
      simpa using h ⟨(l₂, l₁), hgt⟩
  · intro h e
    simpa using h e.1.1 e.1.2

/-! ### 3. Asynchronous Multi-Channel USF Architecture and Integer Program -/

/-- Folding threshold $\lambda_l = \lambda \kappa_l$ of channel $l$. -/
def channelThreshold {L : ℕ} (lam : ℝ) (κ : Fin L → ℕ) (l : Fin L) : ℝ :=
  lam * (κ l : ℝ)

/-- Maximum channel threshold $\max_{l \in \mathbb{I}_L} \lambda_l$. -/
noncomputable def maxThreshold {L : ℕ} (lam : ℝ) (κ : Fin L → ℕ) : ℝ :=
  sSup (Set.range (channelThreshold lam κ))

/-- Dynamic-range scale $\lambda_{\mathrm{lcm}} = \lambda \prod_{l \in \mathbb{I}_L} \kappa_l$. -/
def lcmThreshold {L : ℕ} (lam : ℝ) (κ : Fin L → ℕ) : ℝ :=
  lam * ∏ l : Fin L, (κ l : ℝ)

/-- Unfolded multi-channel sample $g_l^n = g(nT + T_l^n)$ at time index $n$ and channel $l$. -/
def channelSample {N L : ℕ} (g : ℝ → ℝ) (T : ℝ) (offset : Fin N → Fin L → ℝ)
    (n : Fin N) (l : Fin L) : ℝ :=
  g ((n.val : ℝ) * T + offset n l)

/-- Folded measurement $y_l^n = \mathscr{M}_{\lambda_l}(g(nT + T_l^n))$. -/
noncomputable def foldedMeasurement {N L : ℕ} (g : ℝ → ℝ) (T lam : ℝ) (κ : Fin L → ℕ)
    (offset : Fin N → Fin L → ℝ) (n : Fin N) (l : Fin L) : ℝ :=
  centeredMod (channelThreshold lam κ l) (channelSample g T offset n l)

/-- Ground-truth integer residue $\gamma_l^n = \lfloor g_l^n / (2\lambda_l) + 1/2 \rfloor$. -/
noncomputable def groundTruthResidue {N L : ℕ} (g : ℝ → ℝ) (T lam : ℝ) (κ : Fin L → ℕ)
    (offset : Fin N → Fin L → ℝ) (n : Fin N) (l : Fin L) : ℤ :=
  foldIndex (channelThreshold lam κ l) (channelSample g T offset n l)

/-- Minimum channel offset $\min_{l \in \mathbb{I}_L} T_l^n$ at frame $n$. -/
noncomputable def minChannelOffset {N L : ℕ} (offset : Fin N → Fin L → ℝ) (n : Fin N) : ℝ :=
  sInf (Set.range (offset n))

/-- Maximum channel offset $\max_{l \in \mathbb{I}_L} T_l^n$ at frame $n$. -/
noncomputable def maxChannelOffset {N L : ℕ} (offset : Fin N → Fin L → ℝ) (n : Fin N) : ℝ :=
  sSup (Set.range (offset n))

/-- Center offset $T_c^n = (\max_l T_l^n + \min_l T_l^n)/2$ at frame $n$. -/
noncomputable def centerOffset {N L : ℕ} (offset : Fin N → Fin L → ℝ) (n : Fin N) : ℝ :=
  (maxChannelOffset offset n + minChannelOffset offset n) / 2

/-- Maximal pairwise offset spread $t_c^n = \max_{l_1, l_2} |T_{l_1}^n - T_{l_2}^n|$
at frame $n$. -/
noncomputable def offsetSpread {N L : ℕ} (offset : Fin N → Fin L → ℝ) (n : Fin N) : ℝ :=
  finLinftyNorm (fun p : Fin L × Fin L ↦ offset n p.1 - offset n p.2)

/-- Global maximum offset spread $\max_{n \in \mathbb{I}_N} t_c^n$ across all frames. -/
noncomputable def maxOffsetSpread {N L : ℕ} (offset : Fin N → Fin L → ℝ) : ℝ :=
  finLinftyNorm (offsetSpread offset)

/-- Offset perturbation $\eta_l^n = g(nT + T_c^n) - g(nT + T_l^n)$. -/
noncomputable def offsetPerturbation {N L : ℕ} (g : ℝ → ℝ) (T : ℝ)
    (offset : Fin N → Fin L → ℝ) (n : Fin N) (l : Fin L) : ℝ :=
  g ((n.val : ℝ) * T + centerOffset offset n) - channelSample g T offset n l

/-- Graph smoothness upper bound $\tau_n = \Omega t_c^n \|g\|_{L_\infty}$. -/
noncomputable def graphSmoothnessBound {N L : ℕ} (Ω gNorm : ℝ)
    (offset : Fin N → Fin L → ℝ) (n : Fin N) : ℝ :=
  Ω * offsetSpread offset n * gNorm

/-- Dynamic-range integer box bound $\Gamma_l = \lfloor (\|g\|_{L_\infty} + \lambda_l) /
(2\lambda_l) \rfloor$. -/
noncomputable def residueBoxBound {L : ℕ} (gNorm lam : ℝ) (κ : Fin L → ℕ) (l : Fin L) : ℤ :=
  ⌊(gNorm + channelThreshold lam κ l) / (2 * channelThreshold lam κ l)⌋

/-- Feasibility box constraint $|[\widetilde{\boldsymbol{\gamma}}_n]_l| <
\lambda_{\mathrm{lcm}} / (2\lambda_l)$ for all $l \in \mathbb{I}_L$. -/
def IsFeasibleResidue {L : ℕ} (lam : ℝ) (κ : Fin L → ℕ) (γ : Fin L → ℤ) : Prop :=
  ∀ l : Fin L, |(γ l : ℝ)| < lcmThreshold lam κ / (2 * channelThreshold lam κ l)

/-- Integer programming objective
$\|\mathbf{B}\mathbf{y}_n + 2\mathbf{B}\boldsymbol{\Lambda}\widetilde{\boldsymbol{\gamma}}\|$
in $\ell_\infty$ at a fixed frame. -/
noncomputable def integerProgramObjective (L : ℕ) (lam : ℝ) (κ : Fin L → ℕ)
    (y : Fin L → ℝ) (γ : Fin L → ℤ) : ℝ :=
  finLinftyNorm ((completeGraphIncidence L).map (Int.cast : ℤ → ℝ) *ᵥ
    fun l : Fin L ↦ y l + 2 * channelThreshold lam κ l * (γ l : ℝ))

/-- A candidate residue vector $\gamma \in \mathbb{Z}^L$ is a constrained minimizer if it satisfies
`IsFeasibleResidue lam κ γ` and minimizes `integerProgramObjective L lam κ y` over all feasible
residue vectors. -/
def IsConstrainedMinimizer (L : ℕ) (lam : ℝ) (κ : Fin L → ℕ)
    (y : Fin L → ℝ) (γ : Fin L → ℤ) : Prop :=
  IsFeasibleResidue lam κ γ ∧
    ∀ γ' : Fin L → ℤ, IsFeasibleResidue lam κ γ' →
      integerProgramObjective L lam κ y γ ≤ integerProgramObjective L lam κ y γ'

/-- Reconstructed unfolded samples $\widehat{g}_l = y_l + 2\lambda_l \gamma_l$. -/
def reconstructSample {L : ℕ} (lam : ℝ) (κ : Fin L → ℕ)
    (y : Fin L → ℝ) (γ : Fin L → ℤ) (l : Fin L) : ℝ :=
  y l + 2 * channelThreshold lam κ l * (γ l : ℝ)

theorem channelThreshold_def {L : ℕ} (lam : ℝ) (κ : Fin L → ℕ) (l : Fin L) :
    channelThreshold lam κ l = lam * (κ l : ℝ) := by
  unfold channelThreshold; rfl

theorem maxThreshold_def {L : ℕ} (lam : ℝ) (κ : Fin L → ℕ) :
    maxThreshold lam κ = sSup (Set.range (channelThreshold lam κ)) := by
  unfold maxThreshold; rfl

theorem lcmThreshold_def {L : ℕ} (lam : ℝ) (κ : Fin L → ℕ) :
    lcmThreshold lam κ = lam * ∏ l : Fin L, (κ l : ℝ) := by
  unfold lcmThreshold; rfl

theorem channelSample_def {N L : ℕ} (g : ℝ → ℝ) (T : ℝ) (offset : Fin N → Fin L → ℝ)
    (n : Fin N) (l : Fin L) :
    channelSample g T offset n l = g ((n.val : ℝ) * T + offset n l) := by
  unfold channelSample; rfl

theorem foldedMeasurement_def {N L : ℕ} (g : ℝ → ℝ) (T lam : ℝ) (κ : Fin L → ℕ)
    (offset : Fin N → Fin L → ℝ) (n : Fin N) (l : Fin L) :
    foldedMeasurement g T lam κ offset n l =
      centeredMod (channelThreshold lam κ l) (channelSample g T offset n l) := by
  unfold foldedMeasurement; rfl

theorem groundTruthResidue_def {N L : ℕ} (g : ℝ → ℝ) (T lam : ℝ) (κ : Fin L → ℕ)
    (offset : Fin N → Fin L → ℝ) (n : Fin N) (l : Fin L) :
    groundTruthResidue g T lam κ offset n l =
      foldIndex (channelThreshold lam κ l) (channelSample g T offset n l) := by
  unfold groundTruthResidue; rfl

theorem minChannelOffset_def {N L : ℕ} (offset : Fin N → Fin L → ℝ) (n : Fin N) :
    minChannelOffset offset n = sInf (Set.range (offset n)) := by
  unfold minChannelOffset; rfl

theorem maxChannelOffset_def {N L : ℕ} (offset : Fin N → Fin L → ℝ) (n : Fin N) :
    maxChannelOffset offset n = sSup (Set.range (offset n)) := by
  unfold maxChannelOffset; rfl

theorem centerOffset_def {N L : ℕ} (offset : Fin N → Fin L → ℝ) (n : Fin N) :
    centerOffset offset n = (maxChannelOffset offset n + minChannelOffset offset n) / 2 := by
  unfold centerOffset; rfl

theorem offsetSpread_def {N L : ℕ} (offset : Fin N → Fin L → ℝ) (n : Fin N) :
    offsetSpread offset n =
      finLinftyNorm (fun p : Fin L × Fin L ↦ offset n p.1 - offset n p.2) := by
  unfold offsetSpread; rfl

theorem maxOffsetSpread_def {N L : ℕ} (offset : Fin N → Fin L → ℝ) :
    maxOffsetSpread offset = finLinftyNorm (offsetSpread offset) := by
  unfold maxOffsetSpread; rfl

theorem offsetPerturbation_def {N L : ℕ} (g : ℝ → ℝ) (T : ℝ)
    (offset : Fin N → Fin L → ℝ) (n : Fin N) (l : Fin L) :
    offsetPerturbation g T offset n l =
      g ((n.val : ℝ) * T + centerOffset offset n) - channelSample g T offset n l := by
  unfold offsetPerturbation; rfl

theorem graphSmoothnessBound_def {N L : ℕ} (Ω gNorm : ℝ)
    (offset : Fin N → Fin L → ℝ) (n : Fin N) :
    graphSmoothnessBound Ω gNorm offset n = Ω * offsetSpread offset n * gNorm := by
  unfold graphSmoothnessBound; rfl

theorem residueBoxBound_def {L : ℕ} (gNorm lam : ℝ) (κ : Fin L → ℕ) (l : Fin L) :
    residueBoxBound gNorm lam κ l =
      ⌊(gNorm + channelThreshold lam κ l) / (2 * channelThreshold lam κ l)⌋ := by
  unfold residueBoxBound; rfl

theorem isFeasibleResidue_def {L : ℕ} (lam : ℝ) (κ : Fin L → ℕ) (γ : Fin L → ℤ) :
    IsFeasibleResidue lam κ γ =
      (∀ l : Fin L, |(γ l : ℝ)| < lcmThreshold lam κ / (2 * channelThreshold lam κ l)) := by
  unfold IsFeasibleResidue; rfl

@[simp]
theorem isFeasibleResidue_iff {L : ℕ} {lam : ℝ} {κ : Fin L → ℕ} {γ : Fin L → ℤ} :
    IsFeasibleResidue lam κ γ ↔
      ∀ l : Fin L, |(γ l : ℝ)| < lcmThreshold lam κ / (2 * channelThreshold lam κ l) :=
  Iff.rfl

theorem integerProgramObjective_def (L : ℕ) (lam : ℝ) (κ : Fin L → ℕ)
    (y : Fin L → ℝ) (γ : Fin L → ℤ) :
    integerProgramObjective L lam κ y γ =
      finLinftyNorm ((completeGraphIncidence L).map (Int.cast : ℤ → ℝ) *ᵥ
        fun l : Fin L ↦ y l + 2 * channelThreshold lam κ l * (γ l : ℝ)) := by
  unfold integerProgramObjective; rfl

theorem isConstrainedMinimizer_def (L : ℕ) (lam : ℝ) (κ : Fin L → ℕ)
    (y : Fin L → ℝ) (γ : Fin L → ℤ) :
    IsConstrainedMinimizer L lam κ y γ =
      (IsFeasibleResidue lam κ γ ∧
        ∀ γ' : Fin L → ℤ, IsFeasibleResidue lam κ γ' →
          integerProgramObjective L lam κ y γ ≤ integerProgramObjective L lam κ y γ') := by
  unfold IsConstrainedMinimizer; rfl

@[simp]
theorem isConstrainedMinimizer_iff {L : ℕ} {lam : ℝ} {κ : Fin L → ℕ}
    {y : Fin L → ℝ} {γ : Fin L → ℤ} :
    IsConstrainedMinimizer L lam κ y γ ↔
      IsFeasibleResidue lam κ γ ∧
        ∀ γ' : Fin L → ℤ, IsFeasibleResidue lam κ γ' →
          integerProgramObjective L lam κ y γ ≤ integerProgramObjective L lam κ y γ' :=
  Iff.rfl

theorem reconstructSample_def {L : ℕ} (lam : ℝ) (κ : Fin L → ℕ)
    (y : Fin L → ℝ) (γ : Fin L → ℤ) (l : Fin L) :
    reconstructSample lam κ y γ l = y l + 2 * channelThreshold lam κ l * (γ l : ℝ) := by
  unfold reconstructSample; rfl

/-- Ground-truth sample decomposition $g_l^n = y_l^n + 2\lambda_l \gamma_l^n$. -/
theorem channelSample_eq_reconstructSample {N L : ℕ} (g : ℝ → ℝ) (T : ℝ)
    {lam : ℝ} (hlam : 0 < lam) {κ : Fin L → ℕ} (hκ : ∀ l, 0 < κ l)
    (offset : Fin N → Fin L → ℝ) (n : Fin N) (l : Fin L) :
    channelSample g T offset n l =
      reconstructSample lam κ (foldedMeasurement g T lam κ offset n)
        (groundTruthResidue g T lam κ offset n) l := by
  have htl : channelThreshold lam κ l ≠ 0 := by
    rw [channelThreshold_def]
    exact mul_ne_zero hlam.ne' (Nat.cast_ne_zero.mpr (hκ l).ne')
  exact sample_decomp htl _

end

end Papers.arxiv_2606_21012
