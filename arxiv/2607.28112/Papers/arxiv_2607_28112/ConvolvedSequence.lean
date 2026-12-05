module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On convolved weight
   matrices and local solvability with controlled loss of regularity", arXiv:2607.28112,
   https://arxiv.org/abs/2607.28112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28112.LogConvexMinorant

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Convolved Sequences, Greedy Quotient Merging, and Convolved Weight Matrices

Formalizes sequence convolution `\eqref{convolvesequ}` in anisotropic (`convolveSeq`) and 1D
(`convolveSeq1D`) settings under standard Lean axioms, together with:
- Properties `(a)`–`(d)` (commutativity, normalization, upper bounds, mixed moderate growth);
- Komatsu's greedy quotient merge (`mergeIdx`, `mergeStep`), log-convexity and $\mathcal{LC}$
  closure `(e)`, counting-function additivity `\eqref{countingadditive}` `(f)`, and
  `Remark \ref{commentfrem}`;
- `Lemma \ref{anisoassofctadditivelemma}`, `Corollary \ref{anisoassofctadditivecor}`,
  `Proposition \ref{basicprop}`, and `Lemma \ref{nqaconvolvelemma}`;
- Convolved weight matrices (`convolveMatrix`, `convolveMatrix1D`, `convolveMatrixConst`,
  `convolveMatrix1DConst`) and their preservation properties.

## Main declarations

- `convolveSeq`, `convolveSeq1D`, `isotropicLift_convolveSeq1D`, `isWeightSeq_convolveSeq`,
  `isWeightSeq1D_convolveSeq1D`, `convolveSeq_comm`, `convolveSeq_le_min_mul`,
  `seqLeGrowth_convolveSeq_iff`, `hasMixedModGrowth_iff_seqLeGrowth_convolveSeq`,
  `hasModGrowth_iff_seqEquiv_convolveSeq`.
- `mergeIdx`, `mergeStep`, `monotone_mergeStep`, `convolveSeq1D_eq_mul_prod_mergeStep`,
  `isLCSeq_convolveSeq1D`, `countingFun_convolveSeq1D`, `seqLiminf_convolveSeq1D_eq_min`.
- `assocFun_convolveSeq`, `hasOmega6Aniso_of_hasMixedModGrowth`,
  `hasMixedModGrowth_of_hasOmega6Aniso`, `AnisoFunLe.convolveSeq`, `AnisoFunLittleO.convolveSeq`,
  `isNonQuasianalytic1D_convolveSeq1D_iff`, `nqaconvolvelemma`.
- `convolveMatrix`, `convolveMatrix1D`, `convolveMatrixConst`, `convolveMatrix1DConst`,
  `isStdLCMatrix_convolveMatrix1D`, `isNonQuasianalyticMatrix1D_convolveMatrix1D_iff`,
  `matrixRoumieuEquiv_convolveMatrixConst`, `matrixBeurlingEquiv_convolveMatrixConst`.

## Source correspondence

- `Convolvedweights.tex`: Section 3.1
  and Section 3.2 intro (`\label{convolvedmatrixsection}`, `\eqref{convolvedmatrix}`,
  `\eqref{convolvedconstmatrix}`, `\eqref{convolvedfunctionmatrix}`).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2607_28112
open Filter Finset Set MultiIndex Real
open scoped Topology

private lemma wpos {d : ℕ} {M : MultiIndex d → ℝ} (hM : IsWeightSeq M) (α : MultiIndex d) :
    0 < M α := isPosSeq_iff.mp (isWeightSeq_iff.mp hM).1 α

private lemma tendsto_const_inv_pow {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℕ ↦ c ^ ((p : ℝ)⁻¹)) atTop (𝓝 1) := by
  simpa using Tendsto.rpow tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) (Or.inl hc.ne')

/-! ### Convolved Sequences and Basic API -/

section ConvolveDefs
/-- Anisotropic convolved sequence `\eqref{convolvesequ}`:
$(M \star N)_\beta := \min_{0 \le \alpha \le \beta} M_\alpha N_{\beta - \alpha}$. -/
noncomputable def convolveSeq {d : ℕ} (M N : MultiIndex d → ℝ) (β : MultiIndex d) : ℝ :=
  (iicFinset β).inf' ⟨0, zero_mem_iicFinset β⟩ fun α ↦ M α * N (β - α)
theorem convolveSeq_def {d : ℕ} (M N : MultiIndex d → ℝ) (β : MultiIndex d) :
    convolveSeq M N β =
      (iicFinset β).inf' ⟨0, zero_mem_iicFinset β⟩ fun α ↦ M α * N (β - α) := by rfl
/-- One-dimensional convolved sequence: $(m \star n)_q := \min_{0 \le p \le q} m_p n_{q - p}$. -/
noncomputable def convolveSeq1D (m n : ℕ → ℝ) (q : ℕ) : ℝ :=
  (Finset.range (q + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos q)⟩
    fun p ↦ m p * n (q - p)
theorem convolveSeq1D_def (m n : ℕ → ℝ) (q : ℕ) :
    convolveSeq1D m n q = (Finset.range (q + 1)).inf'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos q)⟩ fun p ↦ m p * n (q - p) := by rfl
@[simp, grind =]
theorem convolveSeq_zero {d : ℕ} (M N : MultiIndex d → ℝ) : convolveSeq M N 0 = M 0 * N 0 := by
  simp [convolveSeq_def, show (0 : MultiIndex d) - 0 = 0 from rfl]
@[simp, grind =]
theorem convolveSeq1D_zero (m n : ℕ → ℝ) : convolveSeq1D m n 0 = m 0 * n 0 := by
  simp [convolveSeq1D_def]
/-- Pointwise term upper bound $(M \star N)_\beta \le M_\alpha N_{\beta - \alpha}$ for
$\alpha \le \beta$. -/
theorem convolveSeq_le {d : ℕ} (M N : MultiIndex d → ℝ) {α β : MultiIndex d} (hα : α ≤ β) :
    convolveSeq M N β ≤ M α * N (β - α) := by
  rw [convolveSeq_def]; exact Finset.inf'_le _ (mem_iicFinset_iff.mpr hα)
/-- 1D pointwise term upper bound $(m \star n)_q \le m_p n_{q - p}$ for $p \le q$. -/
theorem convolveSeq1D_le (m n : ℕ → ℝ) {p q : ℕ} (hp : p ≤ q) :
    convolveSeq1D m n q ≤ m p * n (q - p) := by
  rw [convolveSeq1D_def]; exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))
/-- Additive term bound $(M \star N)_{\alpha + \beta} \le M_\alpha N_\beta$. -/
theorem convolveSeq_le_add {d : ℕ} (M N : MultiIndex d → ℝ) (α β : MultiIndex d) :
    convolveSeq M N (α + β) ≤ M α * N β :=
  (convolveSeq_le M N (fun i ↦ Nat.le_add_right _ _)).trans_eq (by
    congr 2; ext i; exact Nat.add_sub_cancel_left _ _)
/-- 1D additive term bound $(m \star n)_{p + r} \le m_p n_r$. -/
theorem convolveSeq1D_le_add (m n : ℕ → ℝ) (p r : ℕ) :
    convolveSeq1D m n (p + r) ≤ m p * n r := by
  simpa using convolveSeq1D_le m n (Nat.le_add_right p r)
/-- Lower bound criterion for `convolveSeq M N β`. -/
theorem le_convolveSeq {d : ℕ} {M N : MultiIndex d → ℝ} {β : MultiIndex d} {c : ℝ}
    (h : ∀ α ≤ β, c ≤ M α * N (β - α)) : c ≤ convolveSeq M N β := by
  rw [convolveSeq_def]; exact Finset.le_inf' _ _ fun α hα ↦ h α (mem_iicFinset_iff.mp hα)
/-- Lower bound criterion for `convolveSeq1D m n q`. -/
theorem le_convolveSeq1D {m n : ℕ → ℝ} {q : ℕ} {c : ℝ} (h : ∀ p ≤ q, c ≤ m p * n (q - p)) :
    c ≤ convolveSeq1D m n q := by
  rw [convolveSeq1D_def]
  exact Finset.le_inf' _ _ fun p hp ↦ h p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
/-- Attainment of the minimum in `convolveSeq M N β`. -/
theorem exists_eq_convolveSeq {d : ℕ} (M N : MultiIndex d → ℝ) (β : MultiIndex d) :
    ∃ α ≤ β, convolveSeq M N β = M α * N (β - α) := by
  rw [convolveSeq_def]
  obtain ⟨α, hα, heq⟩ := Finset.exists_mem_eq_inf'
    (⟨0, zero_mem_iicFinset β⟩ : (iicFinset β).Nonempty) fun α ↦ M α * N (β - α)
  exact ⟨α, mem_iicFinset_iff.mp hα, heq⟩
/-- Attainment of the minimum in `convolveSeq1D m n q`. -/
theorem exists_eq_convolveSeq1D (m n : ℕ → ℝ) (q : ℕ) :
    ∃ p ≤ q, convolveSeq1D m n q = m p * n (q - p) := by
  rw [convolveSeq1D_def]
  obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_inf'
    (⟨0, Finset.mem_range.mpr (Nat.succ_pos q)⟩ : (Finset.range (q + 1)).Nonempty)
    fun p ↦ m p * n (q - p)
  exact ⟨p, Nat.lt_succ_iff.mp (Finset.mem_range.mp hp), heq⟩
/-- Strict positivity of `convolveSeq M N` for positive sequences `M`, `N`. -/
theorem isPosSeq_convolveSeq {d : ℕ} {M N : MultiIndex d → ℝ} (hM : IsPosSeq M)
    (hN : IsPosSeq N) : IsPosSeq (convolveSeq M N) := by
  rw [isPosSeq_iff] at hM hN ⊢; intro β
  obtain ⟨α, _, heq⟩ := exists_eq_convolveSeq M N β
  rw [heq]; exact mul_pos (hM α) (hN (β - α))
/-- Strict positivity of `convolveSeq1D m n` for positive 1D sequences `m`, `n`. -/
theorem isPosSeq1D_convolveSeq1D {m n : ℕ → ℝ} (hm : IsPosSeq1D m) (hn : IsPosSeq1D n) :
    IsPosSeq1D (convolveSeq1D m n) := by
  rw [isPosSeq1D_iff] at hm hn ⊢; intro q
  obtain ⟨p, _, heq⟩ := exists_eq_convolveSeq1D m n q
  rw [heq]; exact mul_pos (hm p) (hn (q - p))
private lemma exists_le_degree_eq {d : ℕ} (β : MultiIndex d) {p : ℕ} (hp : p ≤ β.degree) :
    ∃ α ≤ β, α.degree = p := by
  induction p with
  | zero => exact ⟨0, fun _ ↦ Nat.zero_le _, degree_zero⟩
  | succ p ih =>
    obtain ⟨α, hα, hdeg⟩ := ih (Nat.le_of_succ_le hp)
    have hlt : ∃ i : Fin d, α i < β i := by
      by_contra! hle; have hbd : β.degree ≤ α.degree := Finset.sum_le_sum fun i _ ↦ hle i; omega
    obtain ⟨i, hi⟩ := hlt
    refine ⟨α + Pi.single i 1, fun j ↦ ?_, by rw [degree_add, degree_single, hdeg]⟩
    by_cases hj : j = i
    · subst hj; simpa using hi
    · simpa [hj] using hα j
/-- Compatibility of `isotropicLift` with sequence convolution. -/
theorem isotropicLift_convolveSeq1D {d : ℕ} (m n : ℕ → ℝ) :
    isotropicLift (d := d) (convolveSeq1D m n) =
      convolveSeq (isotropicLift (d := d) m) (isotropicLift (d := d) n) := by
  ext β; rw [isotropicLift_apply]; refine le_antisymm ?_ ?_
  · refine le_convolveSeq fun α hα ↦ ?_
    simp only [isotropicLift_apply, degree_sub hα]
    exact convolveSeq1D_le m n (Finset.sum_le_sum fun i _ ↦ hα i)
  · refine le_convolveSeq1D fun p hp ↦ ?_
    obtain ⟨α, hα, hdeg⟩ := exists_le_degree_eq β hp
    simpa [isotropicLift_apply, degree_sub hα, hdeg] using
      convolveSeq_le (isotropicLift (d := d) m) (isotropicLift (d := d) n) hα
private lemma exists_const_mul_pow_le {d : ℕ} {M : MultiIndex d → ℝ} (hM : IsWeightSeq M)
    {B : ℝ} (hB : 0 < B) : ∃ c > (0 : ℝ), ∀ α : MultiIndex d, c * B ^ α.degree ≤ M α := by
  obtain ⟨K, hK⟩ := exists_pow_le_of_isWeightSeq hM hB.le
  let S := iicFinset (fun _ : Fin d ↦ max K 1)
  let c := min 1 (S.inf' ⟨0, zero_mem_iicFinset _⟩ fun α ↦ M α / B ^ α.degree)
  refine ⟨c, lt_min zero_lt_one ((Finset.lt_inf'_iff _).mpr fun α _ ↦
    div_pos (wpos hM α) (pow_pos hB _)), fun α ↦ ?_⟩
  by_cases hdeg : max K 1 ≤ α.degree
  · exact (mul_le_of_le_one_left (pow_nonneg hB.le _) (min_le_left _ _)).trans (hK α hdeg)
  · have hmem : α ∈ S := mem_iicFinset_iff.mpr fun i ↦ (apply_le_degree α i).trans (by omega)
    exact (le_div_iff₀ (pow_pos hB α.degree)).mp
      ((min_le_right _ _).trans (Finset.inf'_le (fun α ↦ M α / B ^ α.degree) hmem))
/-- Weight sequence closure under anisotropic convolution. -/
theorem isWeightSeq_convolveSeq {d : ℕ} {M N : MultiIndex d → ℝ} (hM : IsWeightSeq M)
    (hN : IsWeightSeq N) : IsWeightSeq (convolveSeq M N) := by
  refine isWeightSeq_iff.mpr ⟨isPosSeq_convolveSeq (isWeightSeq_iff.mp hM).1
    (isWeightSeq_iff.mp hN).1, ?_⟩
  rw [tendsto_atTop]; intro B; let B₀ := max B 1
  have h2B : 0 < 2 * B₀ := by positivity
  obtain ⟨cM, hcM, hMlow⟩ := exists_const_mul_pow_le hM h2B
  obtain ⟨cN, hcN, hNlow⟩ := exists_const_mul_pow_le hN h2B
  have hconv : ∀ β : MultiIndex d, (cM * cN) * (2 * B₀) ^ β.degree ≤ convolveSeq M N β :=
    fun β ↦ le_convolveSeq fun α hα ↦ by
      have hdeg : α.degree + (β - α).degree = β.degree := by
        rw [degree_sub hα]; exact Nat.add_sub_of_le (Finset.sum_le_sum fun i _ ↦ hα i)
      calc (cM * cN) * (2 * B₀) ^ β.degree
          = (cM * (2 * B₀) ^ α.degree) * (cN * (2 * B₀) ^ (β - α).degree) := by
            rw [← hdeg, pow_add]; ring
        _ ≤ M α * N (β - α) := mul_le_mul (hMlow α) (hNlow (β - α)) (by positivity) (wpos hM α).le
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_const_inv_pow (mul_pos hcM hcN)).eventually
    (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  rw [atTopDegree_def, eventually_comap, eventually_atTop]; refine ⟨max K 1, fun p hp β hβ ↦ ?_⟩
  have hpr : (β.degree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr := rpow_le_rpow (by positivity) (hconv β) (inv_nonneg.mpr (Nat.cast_nonneg β.degree))
  rw [mul_rpow (by positivity) (pow_nonneg h2B.le _), ← rpow_natCast, ← rpow_mul h2B.le,
    mul_inv_cancel₀ hpr, rpow_one] at hr
  have hhalf : 1 / 2 ≤ (cM * cN) ^ ((β.degree : ℝ)⁻¹) := hβ ▸ hK p (by omega)
  exact ((le_max_left B 1).trans (by nlinarith)).trans hr
/-- Weight sequence closure under 1D convolution. -/
theorem isWeightSeq1D_convolveSeq1D {m n : ℕ → ℝ} (hm : IsWeightSeq1D m) (hn : IsWeightSeq1D n) :
    IsWeightSeq1D (convolveSeq1D m n) := by
  rw [← isWeightSeq_isotropicLift_iff (d := 1), isotropicLift_convolveSeq1D]
  exact isWeightSeq_convolveSeq (isWeightSeq_isotropicLift_iff.mpr hm)
    (isWeightSeq_isotropicLift_iff.mpr hn)
end ConvolveDefs

/-! ### Properties (a)–(d): Commutativity, Normalization, Bounds, and Moderate Growth -/

section BasicProperties
/-- Property (a): commutativity of anisotropic sequence convolution. -/
theorem convolveSeq_comm {d : ℕ} (M N : MultiIndex d → ℝ) :
    convolveSeq M N = convolveSeq N M := by
  ext β; refine le_antisymm ?_ ?_
  · refine le_convolveSeq fun α hα ↦ ?_
    have hle := convolveSeq_le M N (show β - α ≤ β from fun i ↦ Nat.sub_le (β i) (α i))
    rwa [MultiIndex.sub_sub_self hα, mul_comm] at hle
  · refine le_convolveSeq fun α hα ↦ ?_
    have hle := convolveSeq_le N M (show β - α ≤ β from fun i ↦ Nat.sub_le (β i) (α i))
    rwa [MultiIndex.sub_sub_self hα, mul_comm] at hle
/-- Property (a): commutativity of 1D sequence convolution. -/
theorem convolveSeq1D_comm (m n : ℕ → ℝ) : convolveSeq1D m n = convolveSeq1D n m := by
  ext q; refine le_antisymm ?_ ?_
  · refine le_convolveSeq1D fun p hp ↦ ?_
    have hle := convolveSeq1D_le m n (Nat.sub_le q p); rwa [Nat.sub_sub_self hp, mul_comm] at hle
  · refine le_convolveSeq1D fun p hp ↦ ?_
    have hle := convolveSeq1D_le n m (Nat.sub_le q p); rwa [Nat.sub_sub_self hp, mul_comm] at hle
/-- Property (b): normalization $(M \star N)_0 = 1$ when $M_0 = 1$ and $N_0 = 1$. -/
theorem convolveSeq_zero_eq_one {d : ℕ} {M N : MultiIndex d → ℝ} (hM : M 0 = 1) (hN : N 0 = 1) :
    convolveSeq M N 0 = 1 := by simp [hM, hN]
/-- Property (b): 1D normalization $(m \star n)_0 = 1$ when $m_0 = 1$ and $n_0 = 1$. -/
theorem convolveSeq1D_zero_eq_one {m n : ℕ → ℝ} (hm : m 0 = 1) (hn : n 0 = 1) :
    convolveSeq1D m n 0 = 1 := by simp [hm, hn]
/-- Property (c): $(M \star N)_\alpha \le M_\alpha N_0$. -/
theorem convolveSeq_le_left_mul {d : ℕ} (M N : MultiIndex d → ℝ) (α : MultiIndex d) :
    convolveSeq M N α ≤ M α * N 0 :=
  (convolveSeq_le M N le_rfl).trans_eq
    (by rw [show α - α = 0 from funext fun i ↦ Nat.sub_self (α i)])
/-- Property (c): $(M \star N)_\alpha \le M_0 N_\alpha$. -/
theorem convolveSeq_le_right_mul {d : ℕ} (M N : MultiIndex d → ℝ) (α : MultiIndex d) :
    convolveSeq M N α ≤ M 0 * N α :=
  (convolveSeq_le M N (fun _ ↦ Nat.zero_le _)).trans_eq (by
    rw [show (fun _ : Fin d ↦ (0 : ℕ)) = 0 from rfl,
      show α - (0 : MultiIndex d) = α from funext fun i ↦ Nat.sub_zero (α i)])
/-- Property (c): $(M \star N)_\alpha \le \max(M_0, N_0) \min(M_\alpha, N_\alpha)$. -/
theorem convolveSeq_le_min_mul {d : ℕ} {M N : MultiIndex d → ℝ} (hM : ∀ α, 0 ≤ M α)
    (hN : ∀ α, 0 ≤ N α) (α : MultiIndex d) :
    convolveSeq M N α ≤ max (M 0) (N 0) * min (M α) (N α) := by
  rcases le_total (M α) (N α) with hle | hle
  · rw [min_eq_left hle]; exact (convolveSeq_le_left_mul M N α).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hM α))
  · rw [min_eq_right hle]; exact (convolveSeq_le_right_mul M N α).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hN α))
/-- Property (c): $(M \star N)_\alpha \le \min(M_\alpha, N_\alpha)$ when $M_0 = N_0 = 1$. -/
theorem convolveSeq_le_min_of_zero_eq_one {d : ℕ} {M N : MultiIndex d → ℝ} (hM0 : M 0 = 1)
    (hN0 : N 0 = 1) (α : MultiIndex d) : convolveSeq M N α ≤ min (M α) (N α) :=
  le_min ((convolveSeq_le_left_mul M N α).trans_eq (by rw [hN0, mul_one]))
    ((convolveSeq_le_right_mul M N α).trans_eq (by rw [hM0, one_mul]))
/-- Property (c), 1D: $(m \star n)_p \le m_p n_0$. -/
theorem convolveSeq1D_le_left_mul (m n : ℕ → ℝ) (p : ℕ) : convolveSeq1D m n p ≤ m p * n 0 := by
  simpa using convolveSeq1D_le m n le_rfl
/-- Property (c), 1D: $(m \star n)_p \le m_0 n_p$. -/
theorem convolveSeq1D_le_right_mul (m n : ℕ → ℝ) (p : ℕ) : convolveSeq1D m n p ≤ m 0 * n p := by
  simpa using convolveSeq1D_le m n (Nat.zero_le p)
/-- Property (c), 1D: $(m \star n)_p \le \max(m_0, n_0) \min(m_p, n_p)$. -/
theorem convolveSeq1D_le_min_mul {m n : ℕ → ℝ} (hm : ∀ p, 0 ≤ m p) (hn : ∀ p, 0 ≤ n p)
    (p : ℕ) : convolveSeq1D m n p ≤ max (m 0) (n 0) * min (m p) (n p) := by
  rcases le_total (m p) (n p) with hle | hle
  · rw [min_eq_left hle]; exact (convolveSeq1D_le_left_mul m n p).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hm p))
  · rw [min_eq_right hle]; exact (convolveSeq1D_le_right_mul m n p).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hn p))
/-- Property (c), 1D: $(m \star n)_p \le \min(m_p, n_p)$ when $m_0 = n_0 = 1$. -/
theorem convolveSeq1D_le_min_of_zero_eq_one {m n : ℕ → ℝ} (hm0 : m 0 = 1) (hn0 : n 0 = 1)
    (p : ℕ) : convolveSeq1D m n p ≤ min (m p) (n p) :=
  le_min ((convolveSeq1D_le_left_mul m n p).trans_eq (by rw [hn0, mul_one]))
    ((convolveSeq1D_le_right_mul m n p).trans_eq (by rw [hm0, one_mul]))
/-- Property (d): $L \preceq M \star N$ iff $\exists C \ge 1, \forall \alpha \beta,
L_{\alpha + \beta} \le C^{|\alpha| + |\beta| + 1} M_\alpha N_\beta$. -/
theorem seqLeGrowth_convolveSeq_iff {d : ℕ} (L M N : MultiIndex d → ℝ) :
    SeqLeGrowth L (convolveSeq M N) ↔
      ∃ C ≥ (1 : ℝ), ∀ α β, L (α + β) ≤ C ^ (α.degree + β.degree + 1) * M α * N β := by
  rw [seqLeGrowth_iff]; refine ⟨fun ⟨C, hC, hb⟩ ↦ ⟨C, hC, fun α β ↦ ?_⟩, fun ⟨C, hC, hb⟩ ↦
    ⟨C, hC, fun γ ↦ ?_⟩⟩
  · have hpow : 0 ≤ C ^ ((α + β).degree + 1) := pow_nonneg (by linarith) _
    simpa [degree_add, mul_assoc] using
      (hb (α + β)).trans (mul_le_mul_of_nonneg_left (convolveSeq_le_add M N α β) hpow)
  · obtain ⟨α, hα, heq⟩ := exists_eq_convolveSeq M N γ
    have hadd : α + (γ - α) = γ := by rw [add_comm]; exact MultiIndex.sub_add_cancel hα
    have hdeg : α.degree + (γ - α).degree = γ.degree := by rw [← degree_add, hadd]
    have h1 := hb α (γ - α); rwa [hadd, hdeg, mul_assoc, ← heq] at h1
/-- Property (d): $(L, N)_{\mathrm{mg}} \iff L \preceq N \star N$. -/
theorem hasMixedModGrowth_iff_seqLeGrowth_convolveSeq {d : ℕ} (L N : MultiIndex d → ℝ) :
    HasMixedModGrowth L N ↔ SeqLeGrowth L (convolveSeq N N) := by
  rw [hasMixedModGrowth_iff, seqLeGrowth_convolveSeq_iff]
/-- Property (d): $M$ satisfies $(\mathrm{mg})$ iff $M \approx M \star M$ (for positive $M$). -/
theorem hasModGrowth_iff_seqEquiv_convolveSeq {d : ℕ} {M : MultiIndex d → ℝ} (hM : IsPosSeq M) :
    HasModGrowth M ↔ SeqEquiv M (convolveSeq M M) := by
  rw [hasModGrowth_def, hasMixedModGrowth_iff_seqLeGrowth_convolveSeq, seqEquiv_iff]
  refine ⟨fun h ↦ ⟨h, seqLeGrowth_iff.mpr ⟨max 1 (M 0), le_max_left _ _, fun α ↦ ?_⟩⟩, (·.1)⟩
  have hMα := (isPosSeq_iff.mp hM α).le
  calc convolveSeq M M α ≤ M α * M 0 := convolveSeq_le_left_mul M M α
    _ ≤ max 1 (M 0) * M α := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hMα
    _ ≤ (max 1 (M 0)) ^ (α.degree + 1) * M α := mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_right₀ (le_max_left 1 (M 0)) (Nat.le_add_left 1 α.degree)) hMα
/-- Property (d), 1D: $l \preceq m \star n$ iff $\exists C \ge 1, \forall p q,
l_{p + q} \le C^{p + q + 1} m_p n_q$. -/
theorem seqLeGrowth1D_convolveSeq1D_iff (l m n : ℕ → ℝ) :
    SeqLeGrowth1D l (convolveSeq1D m n) ↔
      ∃ C ≥ (1 : ℝ), ∀ p q, l (p + q) ≤ C ^ (p + q + 1) * m p * n q := by
  rw [seqLeGrowth1D_iff]; refine ⟨fun ⟨C, hC, hb⟩ ↦ ⟨C, hC, fun p q ↦ ?_⟩, fun ⟨C, hC, hb⟩ ↦
    ⟨C, hC, fun q ↦ ?_⟩⟩
  · have hpow : 0 ≤ C ^ (p + q + 1) := pow_nonneg (by linarith) _
    simpa [mul_assoc] using
      (hb (p + q)).trans (mul_le_mul_of_nonneg_left (convolveSeq1D_le_add m n p q) hpow)
  · obtain ⟨p, hp, heq⟩ := exists_eq_convolveSeq1D m n q
    have h1 := hb p (q - p); rwa [Nat.add_sub_of_le hp, mul_assoc, ← heq] at h1
/-- Property (d), 1D: $(l, n)_{\mathrm{mg}} \iff l \preceq n \star n$. -/
theorem hasMixedModGrowth1D_iff_seqLeGrowth1D_convolveSeq1D (l n : ℕ → ℝ) :
    HasMixedModGrowth1D l n ↔ SeqLeGrowth1D l (convolveSeq1D n n) := by
  rw [hasMixedModGrowth1D_iff, seqLeGrowth1D_convolveSeq1D_iff]
/-- Property (d), 1D: $m$ satisfies $(\mathrm{mg})$ iff $m \approx m \star m$
(for positive $m$). -/
theorem hasModGrowth1D_iff_seqEquiv1D_convolveSeq1D {m : ℕ → ℝ} (hm : IsPosSeq1D m) :
    HasModGrowth1D m ↔ SeqEquiv1D m (convolveSeq1D m m) := by
  rw [← hasModGrowth_isotropicLift_iff (d := 1), ← seqEquiv_isotropicLift_iff (d := 1),
    isotropicLift_convolveSeq1D]
  exact hasModGrowth_iff_seqEquiv_convolveSeq (isPosSeq_isotropicLift_iff.mpr hm)
end BasicProperties

/-! ### Parts (e) and (f): Greedy Quotient Merge and `Remark \ref{commentfrem}` -/

section GreedyMerge
/-- Greedy merge index pairs `(p_q, r_q)` tracking how many quotients are drawn from
`μ` vs `ν`. -/
noncomputable def mergeIdx (μ ν : ℕ → ℝ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | q + 1 =>
    let (p, r) := mergeIdx μ ν q
    if μ (p + 1) ≤ ν (r + 1) then (p + 1, r) else (p, r + 1)
theorem mergeIdx_def (μ ν : ℕ → ℝ) :
    mergeIdx μ ν = fun q ↦ match q with
      | 0 => (0, 0)
      | q + 1 => let (p, r) := mergeIdx μ ν q
        if μ (p + 1) ≤ ν (r + 1) then (p + 1, r) else (p, r + 1) := by
  funext q; cases q <;> rfl
@[simp, grind =] theorem mergeIdx_zero (μ ν : ℕ → ℝ) : mergeIdx μ ν 0 = (0, 0) := by rfl
@[simp, grind =] theorem mergeIdx_succ (μ ν : ℕ → ℝ) (q : ℕ) :
    mergeIdx μ ν (q + 1) = let (p, r) := mergeIdx μ ν q
      if μ (p + 1) ≤ ν (r + 1) then (p + 1, r) else (p, r + 1) := by rfl
/-- Greedy merged quotient value at step `q`: $\min(\mu_{p_q + 1}, \nu_{r_q + 1})$. -/
noncomputable def mergeStep (μ ν : ℕ → ℝ) (q : ℕ) : ℝ :=
  let (p, r) := mergeIdx μ ν q
  if μ (p + 1) ≤ ν (r + 1) then μ (p + 1) else ν (r + 1)
theorem mergeStep_def (μ ν : ℕ → ℝ) (q : ℕ) :
    mergeStep μ ν q = let (p, r) := mergeIdx μ ν q
      if μ (p + 1) ≤ ν (r + 1) then μ (p + 1) else ν (r + 1) := by rfl
@[simp, grind =] theorem mergeStep_apply (μ ν : ℕ → ℝ) (q : ℕ) :
    mergeStep μ ν q = min (μ ((mergeIdx μ ν q).1 + 1)) (ν ((mergeIdx μ ν q).2 + 1)) := by
  rw [mergeStep_def]; dsimp only; split_ifs with h <;> simp [h, le_of_not_ge]
private lemma mergeIdx_fst_add_snd (μ ν : ℕ → ℝ) (q : ℕ) :
    (mergeIdx μ ν q).1 + (mergeIdx μ ν q).2 = q := by
  induction q with
  | zero => simp
  | succ q ih => rw [mergeIdx_succ]; dsimp only; split_ifs <;> dsimp only <;> omega
private lemma mergeIdx_cross_le {μ ν : ℕ → ℝ} (hμ : MonotoneOn μ (Ici 1))
    (hν : MonotoneOn ν (Ici 1)) (q : ℕ) :
    (1 ≤ (mergeIdx μ ν q).1 → μ (mergeIdx μ ν q).1 ≤ ν ((mergeIdx μ ν q).2 + 1)) ∧
    (1 ≤ (mergeIdx μ ν q).2 → ν (mergeIdx μ ν q).2 ≤ μ ((mergeIdx μ ν q).1 + 1)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [mergeIdx_succ]; dsimp only; split_ifs with h <;> dsimp only
    · refine ⟨fun _ ↦ h, fun hr ↦ (ih.2 hr).trans
        (hμ (show 1 ≤ (mergeIdx μ ν q).1 + 1 by omega)
          (show 1 ≤ (mergeIdx μ ν q).1 + 2 by omega) (by omega))⟩
    · refine ⟨fun hp ↦ (ih.1 hp).trans
        (hν (show 1 ≤ (mergeIdx μ ν q).2 + 1 by omega)
          (show 1 ≤ (mergeIdx μ ν q).2 + 2 by omega) (by omega)), fun _ ↦ (lt_of_not_ge h).le⟩
private lemma prod_mergeStep_eq (μ ν : ℕ → ℝ) (q : ℕ) :
    ∏ i ∈ Finset.range q, mergeStep μ ν i =
      (∏ i ∈ Finset.Icc 1 (mergeIdx μ ν q).1, μ i) *
        (∏ j ∈ Finset.Icc 1 (mergeIdx μ ν q).2, ν j) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.prod_range_succ, ih, mergeIdx_succ, mergeStep_def]; dsimp only
    split_ifs <;> [rw [Finset.prod_Icc_succ_top (Nat.succ_pos _)];
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos _)]] <;> ring
/-- Monotonicity of `mergeStep μ ν` when `μ, ν` are non-decreasing on `[1, ∞)`. -/
theorem monotone_mergeStep {μ ν : ℕ → ℝ} (hμ : MonotoneOn μ (Ici 1))
    (hν : MonotoneOn ν (Ici 1)) : Monotone (mergeStep μ ν) := by
  refine monotone_nat_of_le_succ fun q ↦ ?_
  rw [mergeStep_def, mergeStep_def, mergeIdx_succ]; dsimp only
  split_ifs with h1 h2 h2
  · exact hμ (show 1 ≤ (mergeIdx μ ν q).1 + 1 by omega)
      (show 1 ≤ (mergeIdx μ ν q).1 + 1 + 1 by omega) (by omega)
  · exact h1
  · exact (lt_of_not_ge h1).le
  · exact hν (show 1 ≤ (mergeIdx μ ν q).2 + 1 by omega)
      (show 1 ≤ (mergeIdx μ ν q).2 + 1 + 1 by omega) (by omega)
private lemma prod_Icc_le_prod_Icc {α β : ℕ → ℝ} (hα : MonotoneOn α (Ici 1))
    (hβ : MonotoneOn β (Ici 1)) (hαp : ∀ i, 0 < α i) (hβp : ∀ j, 0 < β j)
    (a b c d : ℕ) (ha : a < b) (heq : b - a = c - d) (hcross : α b ≤ β (d + 1)) :
    ∏ i ∈ Finset.Icc (a + 1) b, α i ≤ ∏ j ∈ Finset.Icc (d + 1) c, β j := by
  calc ∏ i ∈ Finset.Icc (a + 1) b, α i
      ≤ ∏ _i ∈ Finset.Icc (a + 1) b, α b := Finset.prod_le_prod₀ (fun _ _ ↦ (hαp _).le)
        fun i hi ↦ have hi' := Finset.mem_Icc.mp hi
        hα (show 1 ≤ i by omega) (show 1 ≤ b by omega) hi'.2
    _ = (α b) ^ (b - a) := by simp [Nat.card_Icc]
    _ ≤ (β (d + 1)) ^ (c - d) := by rw [heq]; exact pow_le_pow_left₀ (hαp _).le hcross _
    _ = ∏ _j ∈ Finset.Icc (d + 1) c, β (d + 1) := by simp [Nat.card_Icc]
    _ ≤ ∏ j ∈ Finset.Icc (d + 1) c, β j := Finset.prod_le_prod₀ (fun _ _ ↦ (hβp _).le)
        fun j hj ↦ have hj' := Finset.mem_Icc.mp hj
        hβ (show 1 ≤ d + 1 by omega) (show 1 ≤ j by omega) hj'.1
/-- **Komatsu Lemma 3.5** product formula: for log-convex `m, n`,
$(m \star n)_q = m_0 n_0 \prod_{i=0}^{q-1} (\mathrm{mergeStep}\; \mu\; \nu\; i)$. -/
theorem convolveSeq1D_eq_mul_prod_mergeStep {m n : ℕ → ℝ} (hm : IsLogConvex1D m)
    (hn : IsLogConvex1D n) (q : ℕ) :
    convolveSeq1D m n q =
      m 0 * n 0 * ∏ i ∈ Finset.range q, mergeStep (stepQuot m) (stepQuot n) i := by
  set μ := stepQuot m; set ν := stepQuot n
  have hmp := (isLogConvex1D_iff.mp hm).1; have hnp := (isLogConvex1D_iff.mp hn).1
  have hm0 := isPosSeq1D_iff.mp hmp; have hn0 := isPosSeq1D_iff.mp hnp
  have hμ := (isLogConvex1D_iff_monotoneOn_stepQuot.mp hm).2
  have hν := (isLogConvex1D_iff_monotoneOn_stepQuot.mp hn).2
  have hμp := stepQuot_pos hmp; have hνp := stepQuot_pos hnp
  have hterm : ∀ k ≤ q, m k * n (q - k) = m 0 * n 0 *
      ((∏ i ∈ Finset.Icc 1 k, μ i) * (∏ j ∈ Finset.Icc 1 (q - k), ν j)) := fun k _ ↦ by
    have hk := div_zero_eq_prod_stepQuot hmp k; have hl := div_zero_eq_prod_stepQuot hnp (q - k)
    rw [div_eq_iff (hm0 0).ne'] at hk; rw [div_eq_iff (hn0 0).ne'] at hl; rw [hk, hl]; ring
  set p := (mergeIdx μ ν q).1; set r := (mergeIdx μ ν q).2
  have hpr : p + r = q := mergeIdx_fst_add_snd μ ν q
  have hcross := mergeIdx_cross_le hμ hν q
  refine le_antisymm ?_ (le_convolveSeq1D fun k hk ↦ ?_)
  · have hle := convolveSeq1D_le m n (p := p) (q := q) (by omega)
    rwa [hterm p (by omega), show q - p = r by omega, ← prod_mergeStep_eq] at hle
  · rw [hterm k hk, prod_mergeStep_eq]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos (hm0 0) (hn0 0)).le
    have hsplit : ∀ (a b : ℕ) (f : ℕ → ℝ), a ≤ b →
        ∏ i ∈ Finset.Icc 1 b, f i =
          (∏ i ∈ Finset.Icc 1 a, f i) * (∏ i ∈ Finset.Icc (a + 1) b, f i) := fun a b f hab ↦ by
      rw [show Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b by ext i; simp; omega,
        Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp at h1 h2; omega)]
    rcases le_total p k with hpk | hkp
    · rcases eq_or_lt_of_le hpk with rfl | hpk'; · rw [show q - p = r by omega]
      rw [hsplit p k μ hpk, hsplit (q - k) r ν (by omega : q - k ≤ r)]
      have hr1 : 1 ≤ r := by omega
      have hmid := prod_Icc_le_prod_Icc hν hμ hνp hμp (q - k) r k p (by omega) (by omega)
        (hcross.2 hr1)
      calc (∏ i ∈ Finset.Icc 1 p, μ i) * ((∏ j ∈ Finset.Icc 1 (q - k), ν j) *
            ∏ j ∈ Finset.Icc (q - k + 1) r, ν j)
          ≤ (∏ i ∈ Finset.Icc 1 p, μ i) * ((∏ j ∈ Finset.Icc 1 (q - k), ν j) *
            ∏ i ∈ Finset.Icc (p + 1) k, μ i) := by
            gcongr; exacts [Finset.prod_nonneg fun _ _ ↦ (hμp _).le,
              Finset.prod_nonneg fun _ _ ↦ (hνp _).le]
        _ = ((∏ i ∈ Finset.Icc 1 p, μ i) * ∏ i ∈ Finset.Icc (p + 1) k, μ i) *
            ∏ j ∈ Finset.Icc 1 (q - k), ν j := by ring
    · rcases eq_or_lt_of_le hkp with rfl | hkp'; · rw [show q - p = r by omega]
      rw [hsplit k p μ hkp, hsplit r (q - k) ν (by omega : r ≤ q - k)]
      have hp1 : 1 ≤ p := by omega
      have hmid := prod_Icc_le_prod_Icc hμ hν hμp hνp k p (q - k) r hkp' (by omega)
        (hcross.1 hp1)
      calc ((∏ i ∈ Finset.Icc 1 k, μ i) * ∏ i ∈ Finset.Icc (k + 1) p, μ i) *
            ∏ j ∈ Finset.Icc 1 r, ν j
          ≤ ((∏ i ∈ Finset.Icc 1 k, μ i) * ∏ j ∈ Finset.Icc (r + 1) (q - k), ν j) *
            ∏ j ∈ Finset.Icc 1 r, ν j := by
            gcongr; exacts [Finset.prod_nonneg fun _ _ ↦ (hνp _).le,
              Finset.prod_nonneg fun _ _ ↦ (hμp _).le]
        _ = (∏ i ∈ Finset.Icc 1 k, μ i) * ((∏ j ∈ Finset.Icc 1 r, ν j) *
            ∏ j ∈ Finset.Icc (r + 1) (q - k), ν j) := by ring
/-- Step quotient identity for `convolveSeq1D m n`: for $q \ge 1$,
$\mu_{m \star n, q} = \mathrm{mergeStep}(\mu, \nu, q - 1)$. -/
theorem stepQuot_convolveSeq1D_eq_mergeStep {m n : ℕ → ℝ} (hm : IsLogConvex1D m)
    (hn : IsLogConvex1D n) {q : ℕ} (hq : 1 ≤ q) :
    stepQuot (convolveSeq1D m n) q = mergeStep (stepQuot m) (stepQuot n) (q - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  rw [stepQuot_succ, convolveSeq1D_eq_mul_prod_mergeStep hm hn (r + 1),
    convolveSeq1D_eq_mul_prod_mergeStep hm hn r, Finset.prod_range_succ]
  have hpos : m 0 * n 0 * ∏ i ∈ Finset.range r, mergeStep (stepQuot m) (stepQuot n) i ≠ 0 := by
    rw [← convolveSeq1D_eq_mul_prod_mergeStep hm hn r]
    exact (isPosSeq1D_iff.mp (isPosSeq1D_convolveSeq1D
      (isLogConvex1D_iff.mp hm).1 (isLogConvex1D_iff.mp hn).1) r).ne'
  rw [Nat.add_sub_cancel, ← mul_assoc, mul_div_cancel_left₀ _ hpos]
/-- Property (e): closure of 1D log-convexity under convolution. -/
theorem isLogConvex1D_convolveSeq1D {m n : ℕ → ℝ} (hm : IsLogConvex1D m) (hn : IsLogConvex1D n) :
    IsLogConvex1D (convolveSeq1D m n) := by
  refine isLogConvex1D_iff_monotoneOn_stepQuot.mpr
    ⟨isPosSeq1D_convolveSeq1D (isLogConvex1D_iff.mp hm).1 (isLogConvex1D_iff.mp hn).1,
      fun a ha b hb hab ↦ ?_⟩
  rw [stepQuot_convolveSeq1D_eq_mergeStep hm hn ha, stepQuot_convolveSeq1D_eq_mergeStep hm hn hb]
  exact monotone_mergeStep (isLogConvex1D_iff_monotoneOn_stepQuot.mp hm).2
    (isLogConvex1D_iff_monotoneOn_stepQuot.mp hn).2 (Nat.sub_le_sub_right hab 1)
/-- Property (e): closure of 1D normalization $1 = m_0 \le m_1$ under convolution. -/
theorem isNormalized1D_convolveSeq1D {m n : ℕ → ℝ} (hm : IsNormalized1D m)
    (hn : IsNormalized1D n) : IsNormalized1D (convolveSeq1D m n) := by
  rw [isNormalized1D_iff] at hm hn ⊢
  refine ⟨convolveSeq1D_zero_eq_one hm.1 hn.1, ?_⟩
  rw [convolveSeq1D_zero_eq_one hm.1 hn.1]; refine le_convolveSeq1D fun p hp ↦ ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with rfl | rfl
  · simpa [hm.1, hn.1] using hn.2
  · simpa [hm.1, hn.1] using hm.2
/-- Property (e): closure of the standard class $\mathcal{LC}$ under convolution. -/
theorem isLCSeq_convolveSeq1D {m n : ℕ → ℝ} (hm : IsLCSeq m) (hn : IsLCSeq n) :
    IsLCSeq (convolveSeq1D m n) := by
  rw [isLCSeq_iff] at hm hn ⊢
  exact ⟨isLogConvex1D_convolveSeq1D hm.1 hn.1, isNormalized1D_convolveSeq1D hm.2.1 hn.2.1,
    isWeightSeq1D_convolveSeq1D hm.2.2 hn.2.2⟩
/-- Property (f), `\eqref{countingadditive}`:
$\Sigma_{m \star n}(t) = \Sigma_m(t) + \Sigma_n(t)$ for log-convex weight sequences. -/
theorem countingFun_convolveSeq1D {m n : ℕ → ℝ} (hm_lc : IsLogConvex1D m) (hm_w : IsWeightSeq1D m)
    (hn_lc : IsLogConvex1D n) (hn_w : IsWeightSeq1D n) (t : ℝ) :
    countingFun (convolveSeq1D m n) t = countingFun m t + countingFun n t := by
  let μ := stepQuot m; let ν := stepQuot n
  let S := countingFun m t; let T := countingFun n t
  have hlc := isLogConvex1D_convolveSeq1D hm_lc hn_lc
  have hw := isWeightSeq1D_convolveSeq1D hm_w hn_w
  have hS1 : t < μ (S + 1) := by
    by_contra! hle; have := (le_countingFun_iff hm_lc hm_w t (Nat.succ_pos S)).mpr hle; omega
  have hT1 : t < ν (T + 1) := by
    by_contra! hle; have := (le_countingFun_iff hn_lc hn_w t (Nat.succ_pos T)).mpr hle; omega
  have hinv : ∀ q ≤ S + T, (mergeIdx μ ν q).1 ≤ S ∧ (mergeIdx μ ν q).2 ≤ T := fun q hq ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      obtain ⟨hp, hr⟩ := ih (Nat.le_of_succ_le hq)
      have hsum := mergeIdx_fst_add_snd μ ν q
      rw [mergeIdx_succ]; dsimp only; split_ifs with h <;> dsimp only
      · refine ⟨?_, hr⟩; by_contra! hgt
        have hpeq : (mergeIdx μ ν q).1 = S := by omega
        have hνle := (le_countingFun_iff hn_lc hn_w t
          (Nat.succ_pos (mergeIdx μ ν q).2)).mp (by omega : (mergeIdx μ ν q).2 + 1 ≤ T)
        rw [hpeq] at h; linarith
      · refine ⟨hp, ?_⟩; by_contra! hgt
        have hreq : (mergeIdx μ ν q).2 = T := by omega
        have hμle := (le_countingFun_iff hm_lc hm_w t
          (Nat.succ_pos (mergeIdx μ ν q).1)).mp (by omega : (mergeIdx μ ν q).1 + 1 ≤ S)
        rw [hreq] at h; linarith
  obtain ⟨hS_le, hT_le⟩ := hinv (S + T) le_rfl
  have hsum_eq := mergeIdx_fst_add_snd μ ν (S + T)
  have hmerge_eq : mergeIdx μ ν (S + T) = (S, T) := Prod.ext (by omega) (by omega)
  have hlow : S + T ≤ countingFun (convolveSeq1D m n) t := by
    rcases Nat.eq_zero_or_pos (S + T) with h0 | hpos; · omega
    refine (le_countingFun_iff hlc hw t hpos).mpr ?_
    rw [stepQuot_convolveSeq1D_eq_mergeStep hm_lc hn_lc hpos, mergeStep_def]
    have hsucc : mergeIdx μ ν (S + T - 1 + 1) = (S, T) := by
      simpa [Nat.sub_add_cancel hpos] using hmerge_eq
    rw [mergeIdx_succ] at hsucc; dsimp only at hsucc ⊢
    split_ifs at hsucc ⊢ with h
    · have hpS : (mergeIdx μ ν (S + T - 1)).1 + 1 = S := by
        simpa using congrArg Prod.fst hsucc
      rw [hpS]; exact (le_countingFun_iff hm_lc hm_w t (by omega : 1 ≤ S)).mp le_rfl
    · have hrT : (mergeIdx μ ν (S + T - 1)).2 + 1 = T := by
        simpa using congrArg Prod.snd hsucc
      rw [hrT]; exact (le_countingFun_iff hn_lc hn_w t (by omega : 1 ≤ T)).mp le_rfl
  have hhigh : countingFun (convolveSeq1D m n) t < S + T + 1 := by
    by_contra! hle
    have hq := (le_countingFun_iff hlc hw t (Nat.succ_pos (S + T))).mp hle
    rw [stepQuot_convolveSeq1D_eq_mergeStep hm_lc hn_lc (Nat.succ_pos (S + T)),
      Nat.succ_eq_add_one, Nat.add_sub_cancel, mergeStep_apply, hmerge_eq] at hq
    exact (lt_min hS1 hT1).not_ge hq
  omega
private lemma intervalIntegrable_countingFun_div {m : ℕ → ℝ} (hlc : IsLogConvex1D m)
    (hw : IsWeightSeq1D m) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun u : ℝ ↦ (countingFun m u : ℝ) / u) MeasureTheory.volume 0 t := by
  have hm := (isWeightSeq1D_iff.mp hw).1
  have hμ1 : 0 < stepQuot m 1 := stepQuot_pos hm 1
  have hmeas : Measurable (fun u : ℝ ↦ (countingFun m u : ℝ) / u) :=
    (Nat.mono_cast.comp (countingFun_mono hlc hw)).measurable.div measurable_id
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  refine (MeasureTheory.integrableOn_const
    (C := (countingFun m t : ℝ) / stepQuot m 1) (hs := by simp)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hu.1.le)]
  by_cases hlt : u < stepQuot m 1
  · rw [countingFun_eq_zero_of_lt hlc hw hlt]; simp only [Nat.cast_zero, zero_div]
    exact div_nonneg (Nat.cast_nonneg _) hμ1.le
  · exact div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (countingFun_mono hlc hw hu.2))
      hμ1 (not_lt.mp hlt)
/-- Property (f), `\eqref{assofctadditive}` via `\eqref{assointrepr}` for log-convex weight
sequences. -/
theorem assocFun1D_convolveSeq1D_of_logConvex {m n : ℕ → ℝ} (hm_lc : IsLogConvex1D m)
    (hm_w : IsWeightSeq1D m) (hn_lc : IsLogConvex1D n) (hn_w : IsWeightSeq1D n) (t : ℝ) :
    assocFun1D (convolveSeq1D m n) t = assocFun1D m t + assocFun1D n t := by
  rw [← assocFun1D_abs _ t, ← assocFun1D_abs m t, ← assocFun1D_abs n t]
  have ht : 0 ≤ |t| := abs_nonneg t
  rw [assocFun1D_eq_integral_countingFun (isLogConvex1D_convolveSeq1D hm_lc hn_lc)
    (isWeightSeq1D_convolveSeq1D hm_w hn_w) ht, assocFun1D_eq_integral_countingFun hm_lc hm_w ht,
    assocFun1D_eq_integral_countingFun hn_lc hn_w ht]
  have heq : (fun u : ℝ ↦ (countingFun (convolveSeq1D m n) u : ℝ) / u) =
      fun u ↦ (countingFun m u : ℝ) / u + (countingFun n u : ℝ) / u := by
    ext u; rw [countingFun_convolveSeq1D hm_lc hm_w hn_lc hn_w u, Nat.cast_add, add_div]
  rw [heq, intervalIntegral.integral_add (intervalIntegrable_countingFun_div hm_lc hm_w ht)
    (intervalIntegrable_countingFun_div hn_lc hn_w ht)]
private lemma seqLiminf_isotropicLift_one_eq_iSup {a : ℕ → ℝ} (ha : IsLogConvex1D a) :
    seqLiminf (isotropicLift (d := 1) a) = ⨆ p : ℕ, ((stepQuot a (p + 1) : ℝ) : EReal) := by
  set μ := stepQuot a; have hap := (isLogConvex1D_iff.mp ha).1
  have ha0 := isPosSeq1D_iff.mp hap; have hμp := stepQuot_pos hap
  have hmono := (isLogConvex1D_iff_monotoneOn_stepQuot.mp ha).2
  rw [← seqLiminf_eq_div_zero (d := 1) (by rw [isotropicLift_apply, degree_zero]; exact ha0 0)]
  let u : MultiIndex 1 → EReal := fun α ↦
    (((isotropicLift (d := 1) a α / isotropicLift (d := 1) a 0) ^ ((α.degree : ℝ)⁻¹) : ℝ) : EReal)
  change Filter.liminf u (atTopDegree 1) = ⨆ p : ℕ, ((μ (p + 1) : ℝ) : EReal)
  refine le_antisymm ?_ (iSup_le fun k ↦ le_of_forall_lt fun w hw ↦ ?_)
  · have hev : ∀ᶠ α in atTopDegree 1, u α ≤ ⨆ p : ℕ, ((μ (p + 1) : ℝ) : EReal) := by
      rw [atTopDegree_def]
      filter_upwards [Filter.preimage_mem_comap (Filter.eventually_ge_atTop 1)] with α hα
      have hα1 : 1 ≤ α.degree := hα
      obtain ⟨k, hk⟩ : ∃ k, α.degree = k + 1 := ⟨α.degree - 1, by omega⟩
      have hprod : a (k + 1) / a 0 ≤ (μ (k + 1)) ^ (k + 1) := by
        rw [div_zero_eq_prod_stepQuot hap (k + 1)]
        calc ∏ i ∈ Finset.Icc 1 (k + 1), μ i
            ≤ ∏ _i ∈ Finset.Icc 1 (k + 1), μ (k + 1) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ (hμp _).le) fun i hi ↦
                hmono (Finset.mem_Icc.mp hi).1 (show 1 ≤ k + 1 by omega)
                  (Finset.mem_Icc.mp hi).2
          _ = (μ (k + 1)) ^ (k + 1) := by
              rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
      have hp0 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hr := rpow_le_rpow (div_nonneg (ha0 _).le (ha0 0).le) hprod (inv_nonneg.mpr hp0.le)
      rw [← rpow_natCast, ← rpow_mul (hμp _).le, mul_inv_cancel₀ hp0.ne', rpow_one] at hr
      exact le_trans (by
        rw [EReal.coe_le_coe_iff]; simp only [isotropicLift_apply, degree_zero, hk]; exact hr)
        (le_iSup (fun p : ℕ ↦ ((μ (p + 1) : ℝ) : EReal)) k)
    rw [Filter.liminf_eq]
    exact sSup_le fun x hx ↦ let ⟨_, h1, h2⟩ := (hx.and hev).exists; h1.trans h2
  · induction w with
    | bot =>
      have hpos_lift : ∀ α : MultiIndex 1, 0 ≤ isotropicLift (d := 1) a α := fun α ↦ by
        rw [isotropicLift_apply]; exact (ha0 _).le
      rw [Filter.liminf_eq]; exact lt_of_lt_of_le (EReal.bot_lt_coe 0)
        (le_sSup (Filter.Eventually.of_forall fun α ↦ EReal.coe_le_coe_iff.mpr
          (rpow_nonneg (div_nonneg (hpos_lift α) (hpos_lift 0)) _)))
    | top => exact absurd hw (not_lt_of_ge le_top)
    | coe r =>
      have hr : r < μ (k + 1) := EReal.coe_lt_coe_iff.mp hw
      let r' := (max r 0 + μ (k + 1)) / 2
      have hrr' : r < r' := by dsimp only [r']; linarith [le_max_left r 0, hr]
      have hr'lt : r' < μ (k + 1) := by dsimp only [r']; linarith [max_lt hr (hμp (k + 1))]
      let Ck : ℝ := (∏ i ∈ Finset.Icc 1 k, μ i) / (μ (k + 1)) ^ k
      have hCk : 0 < Ck := div_pos (Finset.prod_pos fun i _ ↦ hμp i) (pow_pos (hμp (k + 1)) k)
      have hc_ev := (tendsto_const_inv_pow hCk).eventually
        (le_mem_nhds ((div_lt_one (hμp (k + 1))).mpr hr'lt))
      have hev : ∀ᶠ α in atTopDegree 1, ((r' : ℝ) : EReal) ≤ u α := by
        rw [atTopDegree_def]
        filter_upwards [Filter.preimage_mem_comap (Filter.eventually_ge_atTop (k + 1)),
          Filter.preimage_mem_comap hc_ev] with α hα1 hαc
        have hk1 : k + 1 ≤ α.degree := hα1
        have hprod : Ck * (μ (k + 1)) ^ α.degree ≤ a α.degree / a 0 := by
          rw [div_zero_eq_prod_stepQuot hap α.degree,
            show Finset.Icc 1 α.degree = Finset.Icc 1 k ∪ Finset.Icc (k + 1) α.degree by
              ext i; simp; omega,
            Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by simp at h1 h2; omega)]
          have htail : (μ (k + 1)) ^ (α.degree - k) ≤ ∏ i ∈ Finset.Icc (k + 1) α.degree, μ i := by
            calc (μ (k + 1)) ^ (α.degree - k)
                = ∏ _i ∈ Finset.Icc (k + 1) α.degree, μ (k + 1) := by
                  rw [Finset.prod_const, Nat.card_Icc, Nat.succ_sub_succ_eq_sub]
              _ ≤ ∏ i ∈ Finset.Icc (k + 1) α.degree, μ i :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ (hμp _).le) fun i hi ↦
                    have hi' := Finset.mem_Icc.mp hi
                    hmono (show 1 ≤ k + 1 by omega) (show 1 ≤ i by omega) hi'.1
          rw [show (μ (k + 1)) ^ α.degree = (μ (k + 1)) ^ k * (μ (k + 1)) ^ (α.degree - k) by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]]
          dsimp only [Ck]
          rw [← mul_assoc, div_mul_cancel₀ _ (pow_pos (hμp (k + 1)) k).ne']
          exact mul_le_mul_of_nonneg_left htail (Finset.prod_nonneg fun _ _ ↦ (hμp _).le)
        have hp0 : (0 : ℝ) < α.degree := Nat.cast_pos.mpr (by omega)
        have hrp := rpow_le_rpow (mul_nonneg hCk.le (pow_nonneg (hμp _).le _))
          hprod (inv_nonneg.mpr hp0.le)
        rw [mul_rpow hCk.le (pow_nonneg (hμp _).le _), ← rpow_natCast, ← rpow_mul (hμp _).le,
          mul_inv_cancel₀ hp0.ne', rpow_one] at hrp
        simp only [u, isotropicLift_apply, degree_zero]
        exact EReal.coe_le_coe_iff.mpr (((div_le_iff₀ (hμp (k + 1))).mp hαc).trans hrp)
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hrr')
        (by rw [Filter.liminf_eq]; exact le_sSup hev)
/-- `Remark \ref{commentfrem}`: for every 1D log-convex sequence $m$, $\mathbf{m}_\iota > 0$. -/
theorem seqLiminf_pos_of_isLogConvex1D {m : ℕ → ℝ} (hm : IsLogConvex1D m) :
    (0 : EReal) < seqLiminf (isotropicLift (d := 1) m) := by
  rw [seqLiminf_isotropicLift_one_eq_iSup hm]
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (stepQuot_pos (isLogConvex1D_iff.mp hm).1 1))
    (le_iSup (fun p : ℕ ↦ ((stepQuot m (p + 1) : ℝ) : EReal)) 0)
/-- `Remark \ref{commentfrem}`: if $t > \mathbf{m}_\iota$, then $\omega_m(t) = +\infty$ in
$\overline{\mathbb{R}}$. -/
theorem assocFunEReal_eq_top_of_seqLiminf_lt {m : ℕ → ℝ} (hm : IsLogConvex1D m) {t : ℝ}
    (ht : seqLiminf (isotropicLift (d := 1) m) < (t : EReal)) :
    assocFunEReal (isotropicLift (d := 1) m) (fun _ ↦ t) = ⊤ := by
  let L := seqLiminf (isotropicLift (d := 1) m)
  have hmp := (isLogConvex1D_iff.mp hm).1
  have hLpos : (0 : EReal) < L := seqLiminf_pos_of_isLogConvex1D hm
  have hLcoe : ((L.toReal : ℝ) : EReal) = L :=
    EReal.coe_toReal (lt_trans ht (EReal.coe_lt_top t)).ne (lt_trans EReal.bot_lt_zero hLpos).ne'
  have hlpos : 0 < L.toReal := EReal.coe_lt_coe_iff.mp (hLcoe.symm ▸ hLpos)
  have hlt : L.toReal < t := EReal.coe_lt_coe_iff.mp (hLcoe.symm ▸ ht)
  have htpos : 0 < t := lt_trans hlpos hlt
  have hμ : ∀ p : ℕ, stepQuot m (p + 1) ≤ L.toReal := fun p ↦ by
    have hsup : ((stepQuot m (p + 1) : ℝ) : EReal) ≤ seqLiminf (isotropicLift (d := 1) m) := by
      rw [seqLiminf_isotropicLift_one_eq_iSup hm]
      exact le_iSup (fun k : ℕ ↦ ((stepQuot m (k + 1) : ℝ) : EReal)) p
    change ((stepQuot m (p + 1) : ℝ) : EReal) ≤ L at hsup
    rw [← hLcoe, EReal.coe_le_coe_iff] at hsup; exact hsup
  have hm_ub : ∀ p : ℕ, m p ≤ m 0 * L.toReal ^ p := fun p ↦ by
    have hp := div_zero_eq_prod_stepQuot hmp p
    rw [div_eq_iff (isPosSeq1D_iff.mp hmp 0).ne'] at hp
    rw [hp, mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (isPosSeq1D_iff.mp hmp 0).le
    exact (Finset.prod_le_prod₀ (fun i _ ↦ (stepQuot_pos hmp i).le) fun i hi ↦ by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by have := (Finset.mem_Icc.mp hi).1; omega⟩
      exact hμ j : ∏ i ∈ Finset.Icc 1 p, stepQuot m i ≤
        ∏ _i ∈ Finset.Icc 1 p, L.toReal).trans_eq (by simp [Nat.card_Icc])
  rw [eq_top_iff]; refine le_of_forall_lt fun w hw ↦ ?_
  induction w with
  | bot => exact lt_of_lt_of_le (EReal.bot_lt_coe 0) (assocFunEReal_nonneg _ _)
  | top => exact absurd hw (not_lt_of_ge le_top)
  | coe B =>
    have hlog_pos : 0 < log (t / L.toReal) := log_pos ((one_lt_div hlpos).mpr hlt)
    obtain ⟨p, hp⟩ := exists_nat_gt (B / log (t / L.toReal))
    have hterm : (p : ℝ) * log (t / L.toReal) ≤ log (m 0 * |t| ^ p / m p) := by
      rw [← log_pow, abs_of_pos htpos]; refine log_le_log (pow_pos (div_pos htpos hlpos) p) ?_
      rw [div_pow, le_div_iff₀ (isPosSeq1D_iff.mp hmp p), div_mul_eq_mul_div,
        div_le_iff₀ (pow_pos hlpos p)]
      calc t ^ p * m p ≤ t ^ p * (m 0 * L.toReal ^ p) :=
            mul_le_mul_of_nonneg_left (hm_ub p) (pow_nonneg htpos.le p)
        _ = m 0 * t ^ p * L.toReal ^ p := by ring
    refine lt_of_lt_of_le
      (EReal.coe_lt_coe_iff.mpr (((div_lt_iff₀ hlog_pos).mp hp).trans_le hterm)) ?_
    rw [assocFunEReal_def]; refine le_iSup_of_le (fun _ : Fin 1 ↦ p) ?_
    simp [monomial_def, htpos.ne', isotropicLift_apply, degree_def]
/-- `Remark \ref{commentfrem}`: for 1D log-convex sequences $m, n$,
$(m \star n)_\iota = \min(m_\iota, n_\iota)$. -/
theorem seqLiminf_convolveSeq1D_eq_min {m n : ℕ → ℝ} (hm : IsLogConvex1D m)
    (hn : IsLogConvex1D n) :
    seqLiminf (isotropicLift (d := 1) (convolveSeq1D m n)) =
      min (seqLiminf (isotropicLift (d := 1) m)) (seqLiminf (isotropicLift (d := 1) n)) := by
  set μ := stepQuot m; set ν := stepQuot n
  have hμ := (isLogConvex1D_iff_monotoneOn_stepQuot.mp hm).2
  have hν := (isLogConvex1D_iff_monotoneOn_stepQuot.mp hn).2
  rw [seqLiminf_isotropicLift_one_eq_iSup (isLogConvex1D_convolveSeq1D hm hn),
    seqLiminf_isotropicLift_one_eq_iSup hm, seqLiminf_isotropicLift_one_eq_iSup hn]
  have hstep : ∀ q, stepQuot (convolveSeq1D m n) (q + 1) = mergeStep μ ν q := fun q ↦ by
    rw [stepQuot_convolveSeq1D_eq_mergeStep hm hn (by omega : 1 ≤ q + 1), Nat.add_sub_cancel]
  simp_rw [hstep]
  refine le_antisymm (le_min (iSup_le fun q ↦ ?_) (iSup_le fun q ↦ ?_))
    (le_of_forall_lt fun w hw ↦ ?_)
  · have hp : (mergeIdx μ ν q).1 ≤ q := by have := mergeIdx_fst_add_snd μ ν q; omega
    exact (EReal.coe_le_coe_iff.mpr ((mergeStep_apply μ ν q ▸ min_le_left _ _).trans
      (hμ (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_le_succ hp)))).trans
      (le_iSup (fun p ↦ ((μ (p + 1) : ℝ) : EReal)) q)
  · have hr : (mergeIdx μ ν q).2 ≤ q := by have := mergeIdx_fst_add_snd μ ν q; omega
    exact (EReal.coe_le_coe_iff.mpr ((mergeStep_apply μ ν q ▸ min_le_right _ _).trans
      (hν (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_le_succ hr)))).trans
      (le_iSup (fun r ↦ ((ν (r + 1) : ℝ) : EReal)) q)
  · obtain ⟨hw1, hw2⟩ := lt_min_iff.mp hw
    obtain ⟨P, hP⟩ := lt_iSup_iff.mp hw1; obtain ⟨R, hR⟩ := lt_iSup_iff.mp hw2
    let q := P + R + 1
    set p := (mergeIdx μ ν q).1; set r := (mergeIdx μ ν q).2
    have hsum : p + r = P + R + 1 := mergeIdx_fst_add_snd μ ν q
    have hcross := mergeIdx_cross_le hμ hν q
    have hge : min (μ (P + 1)) (ν (R + 1)) ≤ mergeStep μ ν q := by
      rw [mergeStep_apply]; refine le_min ?_ ?_
      · by_cases hPq : P + 1 ≤ p
        · exact (min_le_left _ _).trans (hμ (Nat.succ_pos P) (Nat.succ_pos _) (by omega))
        · have hr1 : 1 ≤ r := by omega
          exact (min_le_right _ _).trans
            ((hν (Nat.succ_pos R) hr1 (by omega)).trans (hcross.2 hr1))
      · by_cases hPq : P + 1 ≤ p
        · have hp1 : 1 ≤ p := by omega
          exact (min_le_left _ _).trans ((hμ (Nat.succ_pos P) hp1 hPq).trans (hcross.1 hp1))
        · exact (min_le_right _ _).trans (hν (Nat.succ_pos R) (Nat.succ_pos _) (by omega))
    have hmin_lt : w < ((min (μ (P + 1)) (ν (R + 1)) : ℝ) : EReal) := by
      rcases le_total (μ (P + 1)) (ν (R + 1)) with hle | hle
      · rwa [min_eq_left hle]
      · rwa [min_eq_right hle]
    exact lt_of_lt_of_le (lt_of_lt_of_le hmin_lt (EReal.coe_le_coe_iff.mpr hge))
      (le_iSup (fun j : ℕ ↦ ((mergeStep μ ν j : ℝ) : EReal)) q)
end GreedyMerge

/-! ### Associated Weight Additivity, `nqaconvolvelemma`, `basicprop` -/

section AssocAdditivityAndPreservation
/-- `Lemma \ref{anisoassofctadditivelemma}`: $\omega_{\mathbf{M} \star \mathbf{N}}(t) =
\omega_{\mathbf{M}}(t) + \omega_{\mathbf{N}}(t)$ for all anisotropic weight sequences $M, N$ and
all $t \in \mathbb{R}^d$. -/
theorem assocFun_convolveSeq {d : ℕ} {M N : MultiIndex d → ℝ} (hM : IsWeightSeq M)
    (hN : IsWeightSeq N) (t : Fin d → ℝ) :
    assocFun (convolveSeq M N) t = assocFun M t + assocFun N t := by
  have hMN := isWeightSeq_convolveSeq hM hN
  refine le_antisymm ?_ ?_
  · rw [← EReal.coe_le_coe_iff, coe_assocFun_eq_assocFunEReal hMN, assocFunEReal_def]
    refine iSup_le fun γ ↦ ?_; split_ifs with h0; · exact bot_le
    rw [EReal.coe_le_coe_iff]
    obtain ⟨α, hα, heq⟩ := exists_eq_convolveSeq M N γ; let β := γ - α
    have hγ : α + β = γ := by rw [add_comm]; exact MultiIndex.sub_add_cancel hα
    have hmonγ : 0 < |monomial t γ| := by
      rw [abs_monomial]; exact lt_of_le_of_ne (by
        rw [monomial_def]; exact Finset.prod_nonneg fun i _ ↦ pow_nonneg (abs_nonneg _) _)
        (Ne.symm h0)
    have hm_mul : |monomial t γ| = |monomial t α| * |monomial t β| := by
      rw [← hγ, monomial_add_right, abs_mul]
    have hmonα : monomial (fun i ↦ |t i|) α ≠ 0 := fun ha ↦ by
      rw [abs_monomial t α, ha, zero_mul] at hm_mul; linarith
    have hmonβ : monomial (fun i ↦ |t i|) β ≠ 0 := fun hb ↦ by
      rw [abs_monomial t β, hb, mul_zero] at hm_mul; linarith
    have hposα : 0 < M 0 * |monomial t α| / M α := by
      rw [← abs_monomial] at hmonα
      exact div_pos (mul_pos (wpos hM 0) (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hmonα)))
        (wpos hM α)
    have hposβ : 0 < N 0 * |monomial t β| / N β := by
      rw [← abs_monomial] at hmonβ
      exact div_pos (mul_pos (wpos hN 0) (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hmonβ)))
        (wpos hN β)
    rw [convolveSeq_zero, heq, hm_mul,
      show M 0 * N 0 * (|monomial t α| * |monomial t β|) / (M α * N β) =
        (M 0 * |monomial t α| / M α) * (N 0 * |monomial t β| / N β) by ring,
      log_mul hposα.ne' hposβ.ne']
    exact add_le_add (le_assocFun hM t hmonα) (le_assocFun hN t hmonβ)
  · have hstep : ∀ α : MultiIndex d, monomial (fun i ↦ |t i|) α ≠ 0 →
        log (M 0 * |monomial t α| / M α) ≤ assocFun (convolveSeq M N) t - assocFun N t :=
      fun α hmonα ↦ le_sub_iff_add_le.mpr (by
        rw [add_comm, ← le_sub_iff_add_le, ← EReal.coe_le_coe_iff,
          coe_assocFun_eq_assocFunEReal hN, assocFunEReal_def]
        refine iSup_le fun β ↦ ?_; split_ifs with hmonβ; · exact bot_le
        rw [EReal.coe_le_coe_iff, le_sub_iff_add_le]
        have hmon_add : monomial (fun i ↦ |t i|) (α + β) ≠ 0 := by
          rw [monomial_add_right]; exact mul_ne_zero hmonα hmonβ
        have hposα : 0 < M 0 * |monomial t α| / M α := by
          rw [← abs_monomial] at hmonα
          exact div_pos (mul_pos (wpos hM 0) (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hmonα)))
            (wpos hM α)
        have hposβ : 0 < N 0 * |monomial t β| / N β := by
          rw [← abs_monomial] at hmonβ
          exact div_pos (mul_pos (wpos hN 0) (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hmonβ)))
            (wpos hN β)
        have hle := log_le_log (mul_pos hposα hposβ) (show
            (M 0 * |monomial t α| / M α) * (N 0 * |monomial t β| / N β) ≤
              convolveSeq M N 0 * |monomial t (α + β)| / convolveSeq M N (α + β) by
          rw [convolveSeq_zero, monomial_add_right, abs_mul]
          calc (M 0 * |monomial t α| / M α) * (N 0 * |monomial t β| / N β)
              = (M 0 * N 0 * (|monomial t α| * |monomial t β|)) / (M α * N β) := by ring
            _ ≤ (M 0 * N 0 * (|monomial t α| * |monomial t β|)) / convolveSeq M N (α + β) :=
              div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (wpos hM 0).le (wpos hN 0).le)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))) (wpos hMN (α + β))
                (convolveSeq_le_add M N α β))
        rw [log_mul hposα.ne' hposβ.ne'] at hle
        linarith [hle.trans (le_assocFun hMN t hmon_add)])
    rw [← le_sub_iff_add_le, ← EReal.coe_le_coe_iff, coe_assocFun_eq_assocFunEReal hM,
      assocFunEReal_def]
    refine iSup_le fun α ↦ ?_; split_ifs with h0; · exact bot_le
    exact EReal.coe_le_coe_iff.mpr (hstep α h0)
/-- 1D associated-function additivity `\eqref{assofctadditive}` without log-convexity:
$\omega_{m \star n}(t) = \omega_m(t) + \omega_n(t)$. -/
theorem assocFun1D_convolveSeq1D {m n : ℕ → ℝ} (hm : IsWeightSeq1D m) (hn : IsWeightSeq1D n)
    (t : ℝ) : assocFun1D (convolveSeq1D m n) t = assocFun1D m t + assocFun1D n t := by
  simp only [assocFun1D_def, isotropicLift_convolveSeq1D (d := 1)]
  exact assocFun_convolveSeq (isWeightSeq_isotropicLift_iff.mpr hm)
    (isWeightSeq_isotropicLift_iff.mpr hn) (fun _ ↦ t)
/-- `Corollary \ref{anisoassofctadditivecor}` (i): $(L, N)_{\mathrm{mg}}$ implies
$\exists H \ge 1, \forall t \in \mathbb{R}^d, 2 \omega_N(t) \le \omega_L(H t) + H$. -/
theorem hasOmega6Aniso_of_hasMixedModGrowth {d : ℕ} {L N : MultiIndex d → ℝ} (hL : IsWeightSeq L)
    (hN : IsWeightSeq N) (hmg : HasMixedModGrowth L N) :
    ∃ H ≥ (1 : ℝ), ∀ t : Fin d → ℝ, 2 * assocFun N t ≤ assocFun L (H • t) + H := by
  have hNN := isWeightSeq_convolveSeq hN hN
  obtain ⟨C, hC, h, hh, hb⟩ := inclusioncharacterization_le hL (isWeightSeq_iff.mp hNN).1
    ((hasMixedModGrowth_iff_seqLeGrowth_convolveSeq L N).mp hmg)
  refine ⟨max h C, le_trans hh (le_max_left _ _), fun t ↦ ?_⟩
  have hmono : assocFun L (h • t) ≤ assocFun L ((max h C) • t) := by
    rw [← assocFun_abs L (h • t), ← assocFun_abs L ((max h C) • t)]
    refine assocFun_monoOn hL (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) fun i ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ h),
      abs_of_nonneg (by linarith [le_max_left h C] : 0 ≤ max h C)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have h2 := hb t; rw [assocFun_convolveSeq hN hN t, ← two_mul] at h2; linarith [le_max_right h C]
/-- `Corollary \ref{anisoassofctadditivecor}` (ii): for anisotropically log-convex $L$,
$\exists H \ge 1, \forall t, 2 \omega_N(t) \le \omega_L(H t) + H$ implies
$(L, N)_{\mathrm{mg}}$. -/
theorem hasMixedModGrowth_of_hasOmega6Aniso {d : ℕ} {L N : MultiIndex d → ℝ}
    (hLlc : IsAnisoLogConvex L) (hLw : IsWeightSeq L) (hNw : IsWeightSeq N)
    (h6 : ∃ H ≥ (1 : ℝ), ∀ t : Fin d → ℝ, 2 * assocFun N t ≤ assocFun L (H • t) + H) :
    HasMixedModGrowth L N := by
  obtain ⟨H, hH, hb⟩ := h6
  refine (hasMixedModGrowth_iff_seqLeGrowth_convolveSeq L N).mpr
    (inclusioncharacterization_le_of_logConvex hLlc hLw (isWeightSeq_convolveSeq hNw hNw)
      ⟨H, hH, H, hH, fun t ↦ ?_⟩)
  rw [assocFun_convolveSeq hNw hNw t, ← two_mul]; exact hb t
/-- `Proposition \ref{basicprop}` (a): monotonicity of `convolveSeq`. -/
theorem convolveSeq_mono {d : ℕ} {M N R S : MultiIndex d → ℝ} (hM : ∀ α, 0 ≤ M α)
    (hN : ∀ α, 0 ≤ N α) (hMR : M ≤ R) (hNS : N ≤ S) :
    convolveSeq M N ≤ convolveSeq R S := fun β ↦ by
  obtain ⟨α, hα, heq⟩ := exists_eq_convolveSeq R S β
  exact (convolveSeq_le M N hα).trans ((mul_le_mul (hMR α) (hNS (β - α))
    (hN (β - α)) (le_trans (hM α) (hMR α))).trans_eq heq.symm)
/-- `Proposition \ref{basicprop}` (a), 1D: monotonicity of `convolveSeq1D`. -/
theorem convolveSeq1D_mono {m n r s : ℕ → ℝ} (hm : ∀ p, 0 ≤ m p) (hn : ∀ p, 0 ≤ n p)
    (hmr : m ≤ r) (hns : n ≤ s) : convolveSeq1D m n ≤ convolveSeq1D r s := fun q ↦ by
  obtain ⟨p, hp, heq⟩ := exists_eq_convolveSeq1D r s q
  exact (convolveSeq1D_le m n hp).trans ((mul_le_mul (hmr p) (hns (q - p))
    (hn (q - p)) (le_trans (hm p) (hmr p))).trans_eq heq.symm)
/-- `Proposition \ref{basicprop}` (a): preservation of `SeqLeGrowth` under convolution. -/
theorem SeqLeGrowth.convolveSeq {d : ℕ} {M N R S : MultiIndex d → ℝ} (hM : IsPosSeq M)
    (hN : IsPosSeq N) (hMR : SeqLeGrowth M R) (hNS : SeqLeGrowth N S) :
    SeqLeGrowth (arxiv_2607_28112.convolveSeq M N) (arxiv_2607_28112.convolveSeq R S) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := seqLeGrowth_iff.mp hMR
  obtain ⟨C₂, hC₂, hb₂⟩ := seqLeGrowth_iff.mp hNS
  let C := max C₁ C₂; have hC : 1 ≤ C := le_trans hC₁ (le_max_left _ _)
  have hR : ∀ α, 0 ≤ R α := fun α ↦ nonneg_of_mul_nonneg_right
    ((isPosSeq_iff.mp hM α).le.trans (hb₁ α)) (pow_pos (by linarith) _)
  have hS : ∀ α, 0 ≤ S α := fun α ↦ nonneg_of_mul_nonneg_right
    ((isPosSeq_iff.mp hN α).le.trans (hb₂ α)) (pow_pos (by linarith) _)
  refine seqLeGrowth_iff.mpr ⟨C ^ 2, by nlinarith, fun β ↦ ?_⟩
  obtain ⟨α, hα, heq⟩ := exists_eq_convolveSeq R S β
  have hdeg : α.degree + (β - α).degree = β.degree := by
    rw [degree_sub hα]; exact Nat.add_sub_of_le (Finset.sum_le_sum fun i _ ↦ hα i)
  have hb1' : M α ≤ C ^ (α.degree + 1) * R α := (hb₁ α).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (le_max_left _ _) _) (hR α))
  have hb2' : N (β - α) ≤ C ^ ((β - α).degree + 1) * S (β - α) := (hb₂ (β - α)).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) (le_max_right _ _) _) (hS (β - α)))
  have hprod : M α * N (β - α) ≤ C ^ (β.degree + 2) * (R α * S (β - α)) := by
    calc M α * N (β - α)
        ≤ (C ^ (α.degree + 1) * R α) * (C ^ ((β - α).degree + 1) * S (β - α)) :=
          mul_le_mul hb1' hb2' (isPosSeq_iff.mp hN (β - α)).le
            (mul_nonneg (pow_nonneg (by linarith) _) (hR α))
      _ = C ^ (β.degree + 2) * (R α * S (β - α)) := by
          rw [← hdeg, pow_add]; ring
  have hpow : C ^ (β.degree + 2) ≤ (C ^ 2) ^ (β.degree + 1) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hC (by omega)
  exact (convolveSeq_le M N hα).trans (hprod.trans (by
    rw [heq]; exact mul_le_mul_of_nonneg_right hpow (mul_nonneg (hR α) (hS (β - α)))))
/-- `Proposition \ref{basicprop}` (a), 1D: preservation of `SeqLeGrowth1D` under convolution. -/
theorem SeqLeGrowth1D.convolveSeq1D {m n r s : ℕ → ℝ} (hm : IsPosSeq1D m) (hn : IsPosSeq1D n)
    (hmr : SeqLeGrowth1D m r) (hns : SeqLeGrowth1D n s) :
    SeqLeGrowth1D (arxiv_2607_28112.convolveSeq1D m n)
      (arxiv_2607_28112.convolveSeq1D r s) := by
  rw [← seqLeGrowth_isotropicLift_iff (d := 1), isotropicLift_convolveSeq1D,
    isotropicLift_convolveSeq1D]
  exact (seqLeGrowth_isotropicLift_iff.mpr hmr).convolveSeq
    (isPosSeq_isotropicLift_iff.mpr hm) (isPosSeq_isotropicLift_iff.mpr hn)
    (seqLeGrowth_isotropicLift_iff.mpr hns)
/-- `Proposition \ref{basicprop}` (a): preservation of `SeqEquiv` under convolution. -/
theorem SeqEquiv.convolveSeq {d : ℕ} {M N R S : MultiIndex d → ℝ} (hM : IsPosSeq M)
    (hN : IsPosSeq N) (hMR : SeqEquiv M R) (hNS : SeqEquiv N S) :
    SeqEquiv (arxiv_2607_28112.convolveSeq M N) (arxiv_2607_28112.convolveSeq R S) := by
  rw [seqEquiv_iff] at hMR hNS ⊢
  have hR : IsPosSeq R := isPosSeq_iff.mpr fun α ↦ by
    obtain ⟨C, hC, hb⟩ := seqLeGrowth_iff.mp hMR.1
    exact pos_of_mul_pos_right (lt_of_lt_of_le (isPosSeq_iff.mp hM α) (hb α))
      (pow_nonneg (by linarith) _)
  have hS : IsPosSeq S := isPosSeq_iff.mpr fun α ↦ by
    obtain ⟨C, hC, hb⟩ := seqLeGrowth_iff.mp hNS.1
    exact pos_of_mul_pos_right (lt_of_lt_of_le (isPosSeq_iff.mp hN α) (hb α))
      (pow_nonneg (by linarith) _)
  exact ⟨hMR.1.convolveSeq hM hN hNS.1, hMR.2.convolveSeq hR hS hNS.2⟩
/-- `Proposition \ref{basicprop}` (a), 1D: preservation of `SeqEquiv1D` under convolution. -/
theorem SeqEquiv1D.convolveSeq1D {m n r s : ℕ → ℝ} (hm : IsPosSeq1D m) (hn : IsPosSeq1D n)
    (hmr : SeqEquiv1D m r) (hns : SeqEquiv1D n s) :
    SeqEquiv1D (arxiv_2607_28112.convolveSeq1D m n)
      (arxiv_2607_28112.convolveSeq1D r s) := by
  rw [← seqEquiv_isotropicLift_iff (d := 1), isotropicLift_convolveSeq1D,
    isotropicLift_convolveSeq1D]
  exact (seqEquiv_isotropicLift_iff.mpr hmr).convolveSeq
    (isPosSeq_isotropicLift_iff.mpr hm) (isPosSeq_isotropicLift_iff.mpr hn)
    (seqEquiv_isotropicLift_iff.mpr hns)
/-- `Proposition \ref{basicprop}` (a): preservation of `SeqLittleO` under convolution. -/
theorem SeqLittleO.convolveSeq {d : ℕ} {M N R S : MultiIndex d → ℝ} (hM : IsPosSeq M)
    (hN : IsPosSeq N) (hMR : SeqLittleO M R) (hNS : SeqLittleO N S) :
    SeqLittleO (arxiv_2607_28112.convolveSeq M N) (arxiv_2607_28112.convolveSeq R S) := by
  rw [seqLittleO_iff]; intro h hh
  obtain ⟨C₁, hC₁, hb₁⟩ := seqLittleO_iff.mp hMR h hh
  obtain ⟨C₂, hC₂, hb₂⟩ := seqLittleO_iff.mp hNS h hh
  refine ⟨C₁ * C₂, by nlinarith, fun β ↦ ?_⟩
  obtain ⟨α, hα, heq⟩ := exists_eq_convolveSeq R S β
  have hdeg : α.degree + (β - α).degree = β.degree := by
    rw [degree_sub hα]; exact Nat.add_sub_of_le (Finset.sum_le_sum fun i _ ↦ hα i)
  have hRα : 0 ≤ R α := nonneg_of_mul_nonneg_right
    ((isPosSeq_iff.mp hM α).le.trans (hb₁ α)) (mul_pos (by linarith) (pow_pos hh _))
  calc arxiv_2607_28112.convolveSeq M N β ≤ M α * N (β - α) := convolveSeq_le M N hα
    _ ≤ (C₁ * h ^ α.degree * R α) * (C₂ * h ^ (β - α).degree * S (β - α)) :=
      mul_le_mul (hb₁ α) (hb₂ (β - α)) (isPosSeq_iff.mp hN (β - α)).le
        (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hh.le _)) hRα)
    _ = C₁ * C₂ * h ^ β.degree * arxiv_2607_28112.convolveSeq R S β := by
      rw [← hdeg, pow_add, heq]; ring
/-- `Proposition \ref{basicprop}` (a), 1D: preservation of `SeqLittleO1D` under convolution. -/
theorem SeqLittleO1D.convolveSeq1D {m n r s : ℕ → ℝ} (hm : IsPosSeq1D m) (hn : IsPosSeq1D n)
    (hmr : SeqLittleO1D m r) (hns : SeqLittleO1D n s) :
    SeqLittleO1D (arxiv_2607_28112.convolveSeq1D m n)
      (arxiv_2607_28112.convolveSeq1D r s) := by
  rw [← seqLittleO_isotropicLift_iff (d := 1), isotropicLift_convolveSeq1D,
    isotropicLift_convolveSeq1D]
  exact (seqLittleO_isotropicLift_iff.mpr hmr).convolveSeq
    (isPosSeq_isotropicLift_iff.mpr hm) (isPosSeq_isotropicLift_iff.mpr hn)
    (seqLittleO_isotropicLift_iff.mpr hns)
/-- `Proposition \ref{basicprop}` (b), global bound: mixed $(\omega_1)$ is preserved by
convolution. -/
theorem aniso_mixed_omega1_convolveSeq {d : ℕ} {M N R S : MultiIndex d → ℝ} (hM : IsWeightSeq M)
    (hN : IsWeightSeq N) (hR : IsWeightSeq R) (hS : IsWeightSeq S) {L₁ L₂ : ℝ} (hL₁ : 1 ≤ L₁)
    (hb₁ : ∀ t : Fin d → ℝ, assocFun M ((2 : ℝ) • t) ≤ L₁ * assocFun R t + L₁)
    (hb₂ : ∀ t : Fin d → ℝ, assocFun N ((2 : ℝ) • t) ≤ L₂ * assocFun S t + L₂) :
    ∃ L ≥ (1 : ℝ), ∀ t : Fin d → ℝ,
      assocFun (convolveSeq M N) ((2 : ℝ) • t) ≤ L * assocFun (convolveSeq R S) t + L := by
  refine ⟨2 * max L₁ L₂, by linarith [le_max_left L₁ L₂], fun t ↦ ?_⟩
  rw [assocFun_convolveSeq hM hN, assocFun_convolveSeq hR hS]
  have h1 := hb₁ t; have h2 := hb₂ t
  have hR0 := assocFun_nonneg R t; have hS0 := assocFun_nonneg S t
  nlinarith [le_max_left L₁ L₂, le_max_right L₁ L₂]
/-- `Proposition \ref{basicprop}` (b), `AnisoFunLe` version along `cocompact`. -/
theorem anisoFunLe_two_smul_convolveSeq {d : ℕ} {M N R S : MultiIndex d → ℝ}
    (hM : IsWeightSeq M) (hN : IsWeightSeq N) (hR : IsWeightSeq R) (hS : IsWeightSeq S)
    (hMR : AnisoFunLe (assocFun R) (fun t ↦ assocFun M ((2 : ℝ) • t)))
    (hNS : AnisoFunLe (assocFun S) (fun t ↦ assocFun N ((2 : ℝ) • t))) :
    AnisoFunLe (assocFun (convolveSeq R S))
      (fun t ↦ assocFun (convolveSeq M N) ((2 : ℝ) • t)) := by
  obtain ⟨C₁, hC₁, hev₁⟩ := anisoFunLe_iff.mp hMR
  obtain ⟨C₂, hC₂, hev₂⟩ := anisoFunLe_iff.mp hNS
  refine anisoFunLe_iff.mpr ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _),
    (hev₁.and hev₂).mono fun t ⟨ht₁, ht₂⟩ ↦ ?_⟩
  rw [assocFun_convolveSeq hM hN, assocFun_convolveSeq hR hS]
  nlinarith [assocFun_nonneg R t, assocFun_nonneg S t, le_max_left C₁ C₂, le_max_right C₁ C₂]
/-- `Proposition \ref{basicprop}` (b), 1D `WeightFunLe` version. -/
theorem weightFunLe_two_mul_convolveSeq1D {m n r s : ℕ → ℝ} (hm : IsWeightSeq1D m)
    (hn : IsWeightSeq1D n) (hr : IsWeightSeq1D r) (hs : IsWeightSeq1D s)
    (hmr : WeightFunLe (assocFun1D r) (fun t ↦ assocFun1D m (2 * t)))
    (hns : WeightFunLe (assocFun1D s) (fun t ↦ assocFun1D n (2 * t))) :
    WeightFunLe (assocFun1D (convolveSeq1D r s))
      (fun t ↦ assocFun1D (convolveSeq1D m n) (2 * t)) := by
  obtain ⟨C₁, hC₁, hev₁⟩ := weightFunLe_iff.mp hmr
  obtain ⟨C₂, hC₂, hev₂⟩ := weightFunLe_iff.mp hns
  refine weightFunLe_iff.mpr ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _),
    (hev₁.and hev₂).mono fun t ⟨ht₁, ht₂⟩ ↦ ?_⟩
  rw [assocFun1D_convolveSeq1D hm hn, assocFun1D_convolveSeq1D hr hs]
  nlinarith [assocFun1D_nonneg r t, assocFun1D_nonneg s t, le_max_left C₁ C₂, le_max_right C₁ C₂]
/-- `Proposition \ref{basicprop}` (c), tight form: mixed $(\omega_6)$ gives
$2 \omega_{M \star N}(t) \le \omega_{R \star S}(H t) + 2 H$. -/
theorem aniso_mixed_omega6_convolveSeq_le {d : ℕ} {M N R S : MultiIndex d → ℝ}
    (hM : IsWeightSeq M) (hN : IsWeightSeq N) (hR : IsWeightSeq R) (hS : IsWeightSeq S)
    {H : ℝ} (hb₁ : ∀ t : Fin d → ℝ, 2 * assocFun M t ≤ assocFun R (H • t) + H)
    (hb₂ : ∀ t : Fin d → ℝ, 2 * assocFun N t ≤ assocFun S (H • t) + H) (t : Fin d → ℝ) :
    2 * assocFun (convolveSeq M N) t ≤ assocFun (convolveSeq R S) (H • t) + 2 * H := by
  rw [assocFun_convolveSeq hM hN, assocFun_convolveSeq hR hS]; linarith [hb₁ t, hb₂ t]
/-- `Proposition \ref{basicprop}` (c): mixed $(\omega_6)$ gives
$2 \omega_{M \star N}(t) \le \omega_{R \star S}(2 H t) + 2 H$. -/
theorem aniso_mixed_omega6_convolveSeq {d : ℕ} {M N R S : MultiIndex d → ℝ} (hM : IsWeightSeq M)
    (hN : IsWeightSeq N) (hR : IsWeightSeq R) (hS : IsWeightSeq S) {H : ℝ} (hH : 0 ≤ H)
    (hb₁ : ∀ t : Fin d → ℝ, 2 * assocFun M t ≤ assocFun R (H • t) + H)
    (hb₂ : ∀ t : Fin d → ℝ, 2 * assocFun N t ≤ assocFun S (H • t) + H) (t : Fin d → ℝ) :
    2 * assocFun (convolveSeq M N) t ≤ assocFun (convolveSeq R S) ((2 * H) • t) + 2 * H := by
  refine (aniso_mixed_omega6_convolveSeq_le hM hN hR hS hb₁ hb₂ t).trans ?_
  rw [← assocFun_abs (convolveSeq R S) (H • t), ← assocFun_abs (convolveSeq R S) ((2 * H) • t)]
  refine add_le_add (assocFun_monoOn (isWeightSeq_convolveSeq hR hS)
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) fun i ↦ ?_) le_rfl
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hH,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
/-- `Proposition \ref{basicprop}` (d): `AnisoFunLe` preservation under convolution. -/
theorem AnisoFunLe.convolveSeq {d : ℕ} {M N R S : MultiIndex d → ℝ} (hM : IsWeightSeq M)
    (hN : IsWeightSeq N) (hR : IsWeightSeq R) (hS : IsWeightSeq S)
    (hMR : AnisoFunLe (assocFun M) (assocFun R)) (hNS : AnisoFunLe (assocFun N) (assocFun S)) :
    AnisoFunLe (assocFun (arxiv_2607_28112.convolveSeq M N))
      (assocFun (arxiv_2607_28112.convolveSeq R S)) := by
  obtain ⟨C₁, hC₁, hev₁⟩ := anisoFunLe_iff.mp hMR
  obtain ⟨C₂, hC₂, hev₂⟩ := anisoFunLe_iff.mp hNS
  refine anisoFunLe_iff.mpr ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _),
    (hev₁.and hev₂).mono fun t ⟨ht₁, ht₂⟩ ↦ ?_⟩
  rw [assocFun_convolveSeq hM hN, assocFun_convolveSeq hR hS]
  nlinarith [assocFun_nonneg M t, assocFun_nonneg N t, le_max_left C₁ C₂, le_max_right C₁ C₂]
/-- `Proposition \ref{basicprop}` (d): `AnisoFunEquiv` preservation under convolution. -/
theorem AnisoFunEquiv.convolveSeq {d : ℕ} {M N R S : MultiIndex d → ℝ} (hM : IsWeightSeq M)
    (hN : IsWeightSeq N) (hR : IsWeightSeq R) (hS : IsWeightSeq S)
    (hMR : AnisoFunEquiv (assocFun M) (assocFun R))
    (hNS : AnisoFunEquiv (assocFun N) (assocFun S)) :
    AnisoFunEquiv (assocFun (arxiv_2607_28112.convolveSeq M N))
      (assocFun (arxiv_2607_28112.convolveSeq R S)) := by
  rw [anisoFunEquiv_iff] at hMR hNS ⊢
  exact ⟨hMR.1.convolveSeq hM hN hR hS hNS.1, hMR.2.convolveSeq hR hS hM hN hNS.2⟩
/-- `Proposition \ref{basicprop}` (d): `AnisoFunLittleO` preservation under convolution for
$d \ge 1$. -/
theorem AnisoFunLittleO.convolveSeq {d : ℕ} [NeZero d] {M N R S : MultiIndex d → ℝ}
    (hM : IsWeightSeq M) (hN : IsWeightSeq N) (hR : IsWeightSeq R) (hS : IsWeightSeq S)
    (hMR : AnisoFunLittleO (assocFun M) (assocFun R))
    (hNS : AnisoFunLittleO (assocFun N) (assocFun S)) :
    AnisoFunLittleO (assocFun (arxiv_2607_28112.convolveSeq M N))
      (assocFun (arxiv_2607_28112.convolveSeq R S)) := by
  rw [anisoFunLittleO_iff] at hMR hNS ⊢
  refine squeeze_zero' (Filter.Eventually.of_forall fun t ↦ div_nonneg
    (assocFun_nonneg (arxiv_2607_28112.convolveSeq R S) t)
    (assocFun_nonneg (arxiv_2607_28112.convolveSeq M N) t)) ?_ (by simpa using hMR.add hNS)
  filter_upwards [(tendsto_assocFun_cocompact (NeZero.pos d) hM).eventually_gt_atTop 0,
    (tendsto_assocFun_cocompact (NeZero.pos d) hN).eventually_gt_atTop 0] with t hMt hNt
  rw [assocFun_convolveSeq hM hN, assocFun_convolveSeq hR hS, add_div]
  exact add_le_add (div_le_div_of_nonneg_left (assocFun_nonneg R t) hMt (by linarith))
    (div_le_div_of_nonneg_left (assocFun_nonneg S t) hNt (by linarith))
/-- `Proposition \ref{basicprop}` (d), 1D: `WeightFunLe` preservation under convolution. -/
theorem WeightFunLe.convolveSeq1D {m n r s : ℕ → ℝ} (hm : IsWeightSeq1D m)
    (hn : IsWeightSeq1D n) (hr : IsWeightSeq1D r) (hs : IsWeightSeq1D s)
    (hmr : WeightFunLe (assocFun1D m) (assocFun1D r))
    (hns : WeightFunLe (assocFun1D n) (assocFun1D s)) :
    WeightFunLe (assocFun1D (arxiv_2607_28112.convolveSeq1D m n))
      (assocFun1D (arxiv_2607_28112.convolveSeq1D r s)) := by
  obtain ⟨C₁, hC₁, hev₁⟩ := weightFunLe_iff.mp hmr
  obtain ⟨C₂, hC₂, hev₂⟩ := weightFunLe_iff.mp hns
  refine weightFunLe_iff.mpr ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _),
    (hev₁.and hev₂).mono fun t ⟨ht₁, ht₂⟩ ↦ ?_⟩
  rw [assocFun1D_convolveSeq1D hm hn, assocFun1D_convolveSeq1D hr hs]
  nlinarith [assocFun1D_nonneg m t, assocFun1D_nonneg n t, le_max_left C₁ C₂, le_max_right C₁ C₂]
/-- `Proposition \ref{basicprop}` (d), 1D: `WeightFunEquiv` preservation under convolution. -/
theorem WeightFunEquiv.convolveSeq1D {m n r s : ℕ → ℝ} (hm : IsWeightSeq1D m)
    (hn : IsWeightSeq1D n) (hr : IsWeightSeq1D r) (hs : IsWeightSeq1D s)
    (hmr : WeightFunEquiv (assocFun1D m) (assocFun1D r))
    (hns : WeightFunEquiv (assocFun1D n) (assocFun1D s)) :
    WeightFunEquiv (assocFun1D (arxiv_2607_28112.convolveSeq1D m n))
      (assocFun1D (arxiv_2607_28112.convolveSeq1D r s)) := by
  rw [weightFunEquiv_iff] at hmr hns ⊢
  exact ⟨hmr.1.convolveSeq1D hm hn hr hs hns.1, hmr.2.convolveSeq1D hr hs hm hn hns.2⟩
/-- `Proposition \ref{basicprop}` (d), 1D: `WeightFunLittleO` preservation under convolution. -/
theorem WeightFunLittleO.convolveSeq1D {m n r s : ℕ → ℝ} (hm : IsWeightSeq1D m)
    (hn : IsWeightSeq1D n) (hr : IsWeightSeq1D r) (hs : IsWeightSeq1D s)
    (hmr : WeightFunLittleO (assocFun1D m) (assocFun1D r))
    (hns : WeightFunLittleO (assocFun1D n) (assocFun1D s)) :
    WeightFunLittleO (assocFun1D (arxiv_2607_28112.convolveSeq1D m n))
      (assocFun1D (arxiv_2607_28112.convolveSeq1D r s)) := by
  rw [weightFunLittleO_iff] at hmr hns ⊢
  refine squeeze_zero' (Filter.Eventually.of_forall fun t ↦ div_nonneg
    (assocFun1D_nonneg (arxiv_2607_28112.convolveSeq1D r s) t)
    (assocFun1D_nonneg (arxiv_2607_28112.convolveSeq1D m n) t)) ?_ (by simpa using hmr.add hns)
  filter_upwards [(assocFun1D_tendsto_atTop hm).eventually_gt_atTop 0,
    (assocFun1D_tendsto_atTop hn).eventually_gt_atTop 0] with t hmt hnt
  rw [assocFun1D_convolveSeq1D hm hn, assocFun1D_convolveSeq1D hr hs, add_div]
  exact add_le_add (div_le_div_of_nonneg_left (assocFun1D_nonneg r t) hmt (by linarith))
    (div_le_div_of_nonneg_left (assocFun1D_nonneg s t) hnt (by linarith))
private lemma summable_root_inv_of_le_mul {a b : ℕ → ℝ} (ha : IsPosSeq1D a) (hb : IsPosSeq1D b)
    {c : ℝ} (hc : 1 ≤ c) (hle : ∀ p, a (p + 1) ≤ c * b (p + 1))
    (hsum : Summable (fun p : ℕ ↦ ((a (p + 1)) ^ ((p + 1 : ℝ)⁻¹))⁻¹)) :
    Summable (fun p : ℕ ↦ ((b (p + 1)) ^ ((p + 1 : ℝ)⁻¹))⁻¹) := by
  have ha0 := isPosSeq1D_iff.mp ha; have hb0 := isPosSeq1D_iff.mp hb
  refine Summable.of_nonneg_of_le (fun p ↦ inv_nonneg.mpr (rpow_nonneg (hb0 _).le _))
    (fun p ↦ ?_) (hsum.mul_left c)
  have hr := rpow_le_rpow (ha0 _).le (hle p) (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ p + 1))
  rw [mul_rpow (by linarith) (hb0 _).le] at hr
  have hcr : c ^ ((p + 1 : ℝ)⁻¹) ≤ c := (rpow_le_rpow_of_exponent_le hc
    (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos p))).trans_eq (rpow_one c)
  have hpow : (a (p + 1)) ^ ((p + 1 : ℝ)⁻¹) ≤ c * (b (p + 1)) ^ ((p + 1 : ℝ)⁻¹) :=
    hr.trans (mul_le_mul_of_nonneg_right hcr (rpow_nonneg (hb0 _).le _))
  have hpa : 0 < (a (p + 1)) ^ ((p + 1 : ℝ)⁻¹) := rpow_pos_of_pos (ha0 _) _
  have hpb : 0 < (b (p + 1)) ^ ((p + 1 : ℝ)⁻¹) := rpow_pos_of_pos (hb0 _) _
  rw [← one_div (b (p + 1) ^ ((p + 1 : ℝ)⁻¹)), ← one_div (a (p + 1) ^ ((p + 1 : ℝ)⁻¹)),
    mul_one_div, div_le_div_iff₀ hpb hpa, one_mul]
  exact hpow
/-- `Lemma \ref{nqaconvolvelemma}` (non-quasianalyticity equivalence for 1D log-convex
sequences): $m \star n$ is non-quasianalytic iff both $m$ and $n$ are non-quasianalytic. -/
theorem isNonQuasianalytic1D_convolveSeq1D_iff {m n : ℕ → ℝ} (hm : IsLogConvex1D m)
    (hn : IsLogConvex1D n) :
    IsNonQuasianalytic1D (convolveSeq1D m n) ↔
      IsNonQuasianalytic1D m ∧ IsNonQuasianalytic1D n := by
  let μ := stepQuot m; let ν := stepQuot n
  have hmp := (isLogConvex1D_iff.mp hm).1; have hnp := (isLogConvex1D_iff.mp hn).1
  have hlc := isLogConvex1D_convolveSeq1D hm hn; have hcp := (isLogConvex1D_iff.mp hlc).1
  have hinv_sum : ∀ Q : ℕ, ∑ q ∈ Finset.range Q, (mergeStep μ ν q)⁻¹ =
      (∑ i ∈ Finset.range (mergeIdx μ ν Q).1, (μ (i + 1))⁻¹) +
        (∑ j ∈ Finset.range (mergeIdx μ ν Q).2, (ν (j + 1))⁻¹) := fun Q ↦ by
    induction Q with
    | zero => simp
    | succ Q ih =>
      rw [Finset.sum_range_succ, ih, mergeIdx_succ, mergeStep_def]; dsimp only
      split_ifs <;> [rw [Finset.sum_range_succ]; rw [Finset.sum_range_succ]] <;> ring
  refine ⟨fun hnq ↦ ?_, fun ⟨hm_nq, hn_nq⟩ ↦ ?_⟩
  · have hsum := (isNonQuasianalytic1D_iff_summable_root_inv hlc).mp hnq
    exact ⟨(isNonQuasianalytic1D_iff_summable_root_inv hm).mpr
        (summable_root_inv_of_le_mul hcp hmp (le_max_left 1 (n 0)) (fun p ↦
          (convolveSeq1D_le_left_mul m n _).trans (by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _)
              (isPosSeq1D_iff.mp hmp _).le)) hsum),
      (isNonQuasianalytic1D_iff_summable_root_inv hn).mpr
        (summable_root_inv_of_le_mul hcp hnp (le_max_left 1 (m 0)) (fun p ↦
          (convolveSeq1D_le_right_mul m n _).trans (mul_le_mul_of_nonneg_right
            (le_max_right _ _) (isPosSeq1D_iff.mp hnp _).le)) hsum)⟩
  · rw [isNonQuasianalytic1D_iff] at hm_nq hn_nq ⊢
    have heq : (fun q : ℕ ↦ (stepQuot (convolveSeq1D m n) (q + 1))⁻¹) =
        fun q : ℕ ↦ (mergeStep μ ν q)⁻¹ := by
      ext q
      rw [stepQuot_convolveSeq1D_eq_mergeStep hm hn (by omega : 1 ≤ q + 1), Nat.add_sub_cancel]
    rw [heq]
    refine summable_of_sum_range_le (fun q ↦ inv_nonneg.mpr
      (mergeStep_apply μ ν q ▸ le_min (stepQuot_pos hmp _).le (stepQuot_pos hnp _).le))
      (c := (∑' i, (μ (i + 1))⁻¹) + (∑' j, (ν (j + 1))⁻¹)) fun Q ↦ ?_
    rw [hinv_sum Q]
    exact add_le_add (hm_nq.sum_le_tsum _ fun _ _ ↦ inv_nonneg.mpr (stepQuot_pos hmp _).le)
      (hn_nq.sum_le_tsum _ fun _ _ ↦ inv_nonneg.mpr (stepQuot_pos hnp _).le)
/-- `Lemma \ref{nqaconvolvelemma}`: for log-convex weight sequences $m, n$, $m \star n$ is a
log-convex weight sequence and is non-quasianalytic iff both $m$ and $n$ are. -/
theorem nqaconvolvelemma {m n : ℕ → ℝ} (hm_lc : IsLogConvex1D m) (hm_w : IsWeightSeq1D m)
    (hn_lc : IsLogConvex1D n) (hn_w : IsWeightSeq1D n) :
    IsLogConvex1D (convolveSeq1D m n) ∧ IsWeightSeq1D (convolveSeq1D m n) ∧
      (IsNonQuasianalytic1D (convolveSeq1D m n) ↔
        IsNonQuasianalytic1D m ∧ IsNonQuasianalytic1D n) :=
  ⟨isLogConvex1D_convolveSeq1D hm_lc hn_lc, isWeightSeq1D_convolveSeq1D hm_w hn_w,
    isNonQuasianalytic1D_convolveSeq1D_iff hm_lc hn_lc⟩
end AssocAdditivityAndPreservation

/-! ### Convolved Weight Matrices (`Section \ref{convolvedmatrixsection}`) -/

section ConvolvedMatrices
/-- Convolved anisotropic weight matrix `\eqref{convolvedmatrix}`:
$(\mathcal{M} \star \mathcal{N})^{(\iota)} := \mathbf{M}^{(\iota)} \star \mathbf{N}^{(\iota)}$. -/
noncomputable def convolveMatrix {d : ℕ} (𝓜 𝓝' : ℝ → MultiIndex d → ℝ) (ι : ℝ) :
    MultiIndex d → ℝ := convolveSeq (𝓜 ι) (𝓝' ι)
theorem convolveMatrix_def {d : ℕ} (𝓜 𝓝' : ℝ → MultiIndex d → ℝ) (ι : ℝ) :
    convolveMatrix 𝓜 𝓝' ι = convolveSeq (𝓜 ι) (𝓝' ι) := by rfl
@[simp, grind =]
theorem convolveMatrix_apply {d : ℕ} (𝓜 𝓝' : ℝ → MultiIndex d → ℝ) (ι : ℝ) (α : MultiIndex d) :
    convolveMatrix 𝓜 𝓝' ι α = convolveSeq (𝓜 ι) (𝓝' ι) α := by rfl
/-- Convolved 1D weight matrix $(W \star V)^{(\iota)} := W^{(\iota)} \star V^{(\iota)}$. -/
noncomputable def convolveMatrix1D (W V : ℝ → ℕ → ℝ) (ι : ℝ) : ℕ → ℝ := convolveSeq1D (W ι) (V ι)
theorem convolveMatrix1D_def (W V : ℝ → ℕ → ℝ) (ι : ℝ) :
    convolveMatrix1D W V ι = convolveSeq1D (W ι) (V ι) := by rfl
@[simp, grind =]
theorem convolveMatrix1D_apply (W V : ℝ → ℕ → ℝ) (ι : ℝ) (p : ℕ) :
    convolveMatrix1D W V ι p = convolveSeq1D (W ι) (V ι) p := by rfl
/-- Convolved anisotropic weight matrix with a constant factor `\eqref{convolvedconstmatrix}`:
$(\mathcal{M} \star \mathbf{N})^{(\iota)} := \mathbf{M}^{(\iota)} \star \mathbf{N}$. -/
noncomputable def convolveMatrixConst {d : ℕ} (𝓜 : ℝ → MultiIndex d → ℝ) (N : MultiIndex d → ℝ)
    (ι : ℝ) : MultiIndex d → ℝ := convolveSeq (𝓜 ι) N
theorem convolveMatrixConst_def {d : ℕ} (𝓜 : ℝ → MultiIndex d → ℝ) (N : MultiIndex d → ℝ)
    (ι : ℝ) : convolveMatrixConst 𝓜 N ι = convolveSeq (𝓜 ι) N := by rfl
@[simp, grind =]
theorem convolveMatrixConst_apply {d : ℕ} (𝓜 : ℝ → MultiIndex d → ℝ) (N : MultiIndex d → ℝ)
    (ι : ℝ) (α : MultiIndex d) : convolveMatrixConst 𝓜 N ι α = convolveSeq (𝓜 ι) N α := by rfl
/-- Convolved 1D weight matrix with a constant sequence:
$(W \star n)^{(\iota)} := W^{(\iota)} \star n$. -/
noncomputable def convolveMatrix1DConst (W : ℝ → ℕ → ℝ) (n : ℕ → ℝ) (ι : ℝ) : ℕ → ℝ :=
  convolveSeq1D (W ι) n
theorem convolveMatrix1DConst_def (W : ℝ → ℕ → ℝ) (n : ℕ → ℝ) (ι : ℝ) :
    convolveMatrix1DConst W n ι = convolveSeq1D (W ι) n := by rfl
@[simp, grind =]
theorem convolveMatrix1DConst_apply (W : ℝ → ℕ → ℝ) (n : ℕ → ℝ) (ι : ℝ) (p : ℕ) :
    convolveMatrix1DConst W n ι p = convolveSeq1D (W ι) n p := by rfl
/-- Closure of anisotropic weight matrices under convolution. -/
theorem isWeightMatrix_convolveMatrix {d : ℕ} {𝓜 𝓝' : ℝ → MultiIndex d → ℝ}
    (h𝓜 : IsWeightMatrix 𝓜) (h𝓝 : IsWeightMatrix 𝓝') : IsWeightMatrix (convolveMatrix 𝓜 𝓝') := by
  rw [isWeightMatrix_iff] at h𝓜 h𝓝 ⊢
  exact ⟨fun ι hι ↦ isPosSeq_convolveSeq (h𝓜.1 ι hι) (h𝓝.1 ι hι), fun ι ι₁ hι hι₁ α ↦
    convolveSeq_mono (fun β ↦ (isPosSeq_iff.mp (h𝓜.1 ι hι) β).le)
      (fun β ↦ (isPosSeq_iff.mp (h𝓝.1 ι hι) β).le) (h𝓜.2 hι hι₁) (h𝓝.2 hι hι₁) α⟩
/-- Closure of 1D weight matrices under convolution. -/
theorem isWeightMatrix1D_convolveMatrix1D {W V : ℝ → ℕ → ℝ} (hW : IsWeightMatrix1D W)
    (hV : IsWeightMatrix1D V) : IsWeightMatrix1D (convolveMatrix1D W V) := by
  rw [isWeightMatrix1D_iff] at hW hV ⊢
  exact ⟨fun ι hι ↦ isPosSeq1D_convolveSeq1D (hW.1 ι hι) (hV.1 ι hι), fun ι ι₁ hι hι₁ p ↦
    convolveSeq1D_mono (fun q ↦ (isPosSeq1D_iff.mp (hW.1 ι hι) q).le)
      (fun q ↦ (isPosSeq1D_iff.mp (hV.1 ι hι) q).le) (hW.2 hι hι₁) (hV.2 hι hι₁) p⟩
/-- Commutativity of anisotropic weight matrix convolution. -/
theorem convolveMatrix_comm {d : ℕ} (𝓜 𝓝' : ℝ → MultiIndex d → ℝ) :
    convolveMatrix 𝓜 𝓝' = convolveMatrix 𝓝' 𝓜 := by
  ext ι α; rw [convolveMatrix_apply, convolveMatrix_apply, convolveSeq_comm]
/-- Commutativity of 1D weight matrix convolution. -/
theorem convolveMatrix1D_comm (W V : ℝ → ℕ → ℝ) :
    convolveMatrix1D W V = convolveMatrix1D V W := by
  ext ι p; rw [convolveMatrix1D_apply, convolveMatrix1D_apply, convolveSeq1D_comm]
/-- Constant matrix closure under anisotropic convolution. -/
theorem isConstantMatrix_convolveMatrix {d : ℕ} {𝓜 𝓝' : ℝ → MultiIndex d → ℝ}
    (h𝓜 : IsConstantMatrix 𝓜) (h𝓝 : IsConstantMatrix 𝓝') :
    IsConstantMatrix (convolveMatrix 𝓜 𝓝') := by
  rw [isConstantMatrix_iff] at h𝓜 h𝓝 ⊢
  exact ⟨isWeightMatrix_convolveMatrix h𝓜.1 h𝓝.1, fun ι hι ι₁ hι₁ ↦
    (h𝓜.2 ι hι ι₁ hι₁).convolveSeq ((isWeightMatrix_iff.mp h𝓜.1).1 ι hι)
      ((isWeightMatrix_iff.mp h𝓝.1).1 ι hι) (h𝓝.2 ι hι ι₁ hι₁)⟩
/-- Constant matrix closure under 1D convolution. -/
theorem isConstantMatrix1D_convolveMatrix1D {W V : ℝ → ℕ → ℝ} (hW : IsConstantMatrix1D W)
    (hV : IsConstantMatrix1D V) : IsConstantMatrix1D (convolveMatrix1D W V) := by
  rw [isConstantMatrix1D_iff] at hW hV ⊢
  exact ⟨isWeightMatrix1D_convolveMatrix1D hW.1 hV.1, fun ι hι ι₁ hι₁ ↦
    (hW.2 ι hι ι₁ hι₁).convolveSeq1D ((isWeightMatrix1D_iff.mp hW.1).1 ι hι)
      ((isWeightMatrix1D_iff.mp hV.1).1 ι hι) (hV.2 ι hι ι₁ hι₁)⟩
/-- Standard log-convex matrix closure under 1D convolution. -/
theorem isStdLCMatrix_convolveMatrix1D {W V : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W)
    (hV : IsStdLCMatrix V) : IsStdLCMatrix (convolveMatrix1D W V) := by
  rw [isStdLCMatrix_iff] at hW hV ⊢
  exact ⟨isWeightMatrix1D_convolveMatrix1D hW.1 hV.1,
    fun ι hι ↦ isLCSeq_convolveSeq1D (hW.2 ι hι) (hV.2 ι hι)⟩
/-- Non-quasianalyticity characterization for convolved 1D log-convex matrices. -/
theorem isNonQuasianalyticMatrix1D_convolveMatrix1D_iff {W V : ℝ → ℕ → ℝ}
    (hW : IsWeightMatrix1D W) (hWlc : ∀ ι > 0, IsLogConvex1D (W ι))
    (hV : IsWeightMatrix1D V) (hVlc : ∀ ι > 0, IsLogConvex1D (V ι)) :
    IsNonQuasianalyticMatrix1D (convolveMatrix1D W V) ↔
      IsNonQuasianalyticMatrix1D W ∧ IsNonQuasianalyticMatrix1D V := by
  rw [isNonQuasianalyticMatrix1D_iff, isNonQuasianalyticMatrix1D_iff,
    isNonQuasianalyticMatrix1D_iff]
  refine ⟨fun ⟨_, hnq⟩ ↦ ⟨⟨hW, fun ι hι ↦
      ((isNonQuasianalytic1D_convolveSeq1D_iff (hWlc ι hι) (hVlc ι hι)).mp (hnq ι hι)).1⟩,
    ⟨hV, fun ι hι ↦
      ((isNonQuasianalytic1D_convolveSeq1D_iff (hWlc ι hι) (hVlc ι hι)).mp (hnq ι hι)).2⟩⟩,
    fun ⟨⟨_, hWnq⟩, ⟨_, hVnq⟩⟩ ↦ ⟨isWeightMatrix1D_convolveMatrix1D hW hV, fun ι hι ↦
      (isNonQuasianalytic1D_convolveSeq1D_iff (hWlc ι hι) (hVlc ι hι)).mpr
        ⟨hWnq ι hι, hVnq ι hι⟩⟩⟩
/-- Non-quasianalyticity characterization for convolved standard log-convex matrices. -/
theorem IsStdLCMatrix.isNonQuasianalyticMatrix1D_convolveMatrix1D_iff {W V : ℝ → ℕ → ℝ}
    (hW : IsStdLCMatrix W) (hV : IsStdLCMatrix V) :
    IsNonQuasianalyticMatrix1D (convolveMatrix1D W V) ↔
      IsNonQuasianalyticMatrix1D W ∧ IsNonQuasianalyticMatrix1D V :=
  arxiv_2607_28112.isNonQuasianalyticMatrix1D_convolveMatrix1D_iff (isStdLCMatrix_iff.mp hW).1
    (fun ι hι ↦ (isLCSeq_iff.mp ((isStdLCMatrix_iff.mp hW).2 ι hι)).1)
    (isStdLCMatrix_iff.mp hV).1
    (fun ι hι ↦ (isLCSeq_iff.mp ((isStdLCMatrix_iff.mp hV).2 ι hι)).1)
private lemma seqEquiv_convolveMatrixConst {d : ℕ} {𝓜 𝓝' : ℝ → MultiIndex d → ℝ}
    (h𝓜 : IsWeightMatrix 𝓜) (h𝓝 : IsConstantMatrix 𝓝') {ι ι₀ : ℝ} (hι : 0 < ι) (hι₀ : 0 < ι₀) :
    SeqEquiv (convolveMatrix 𝓜 𝓝' ι) (convolveMatrixConst 𝓜 (𝓝' ι₀) ι) := by
  have h𝓜p := (isWeightMatrix_iff.mp h𝓜).1
  have h𝓝c := isConstantMatrix_iff.mp h𝓝; have h𝓝p := (isWeightMatrix_iff.mp h𝓝c.1).1
  have hE := seqEquiv_iff.mp (h𝓝c.2 ι hι ι₀ hι₀)
  refine seqEquiv_iff.mpr ⟨?_, ?_⟩
  · exact (seqLeGrowth_iff.mpr ⟨1, le_rfl, fun α ↦ by simp⟩).convolveSeq
      (h𝓜p ι hι) (h𝓝p ι hι) hE.1
  · exact (seqLeGrowth_iff.mpr ⟨1, le_rfl, fun α ↦ by simp⟩).convolveSeq
      (h𝓜p ι hι) (h𝓝p ι₀ hι₀) hE.2
/-- Roumieu equivalence between $\mathcal{M} \star \mathcal{N}$ and
$\mathcal{M} \star \mathbf{N}^{(\iota_0)}$ when $\mathcal{N}$ is constant. -/
theorem matrixRoumieuEquiv_convolveMatrixConst {d : ℕ} {𝓜 𝓝' : ℝ → MultiIndex d → ℝ}
    (h𝓜 : IsWeightMatrix 𝓜) (h𝓝 : IsConstantMatrix 𝓝') {ι₀ : ℝ} (hι₀ : 0 < ι₀) :
    MatrixRoumieuEquiv (convolveMatrix 𝓜 𝓝') (convolveMatrixConst 𝓜 (𝓝' ι₀)) := by
  rw [matrixRoumieuEquiv_iff, matrixRoumieuLe_iff, matrixRoumieuLe_iff]
  exact ⟨fun ι hι ↦ ⟨ι, hι, (seqEquiv_iff.mp (seqEquiv_convolveMatrixConst h𝓜 h𝓝 hι hι₀)).1⟩,
    fun ι hι ↦ ⟨ι, hι, (seqEquiv_iff.mp (seqEquiv_convolveMatrixConst h𝓜 h𝓝 hι hι₀)).2⟩⟩
/-- Beurling equivalence between $\mathcal{M} \star \mathcal{N}$ and
$\mathcal{M} \star \mathbf{N}^{(\iota_0)}$ when $\mathcal{N}$ is constant. -/
theorem matrixBeurlingEquiv_convolveMatrixConst {d : ℕ} {𝓜 𝓝' : ℝ → MultiIndex d → ℝ}
    (h𝓜 : IsWeightMatrix 𝓜) (h𝓝 : IsConstantMatrix 𝓝') {ι₀ : ℝ} (hι₀ : 0 < ι₀) :
    MatrixBeurlingEquiv (convolveMatrix 𝓜 𝓝') (convolveMatrixConst 𝓜 (𝓝' ι₀)) := by
  rw [matrixBeurlingEquiv_iff, matrixBeurlingLe_iff, matrixBeurlingLe_iff]
  exact ⟨fun ι hι ↦ ⟨ι, hι, (seqEquiv_iff.mp (seqEquiv_convolveMatrixConst h𝓜 h𝓝 hι hι₀)).1⟩,
    fun ι hι ↦ ⟨ι, hι, (seqEquiv_iff.mp (seqEquiv_convolveMatrixConst h𝓜 h𝓝 hι hι₀)).2⟩⟩
private lemma seqEquiv1D_convolveMatrix1DConst {W V : ℝ → ℕ → ℝ} (hW : IsWeightMatrix1D W)
    (hV : IsConstantMatrix1D V) {ι ι₀ : ℝ} (hι : 0 < ι) (hι₀ : 0 < ι₀) :
    SeqEquiv1D (convolveMatrix1D W V ι) (convolveMatrix1DConst W (V ι₀) ι) := by
  have hWp := (isWeightMatrix1D_iff.mp hW).1
  have hVc := isConstantMatrix1D_iff.mp hV; have hVp := (isWeightMatrix1D_iff.mp hVc.1).1
  have hE := seqEquiv1D_iff.mp (hVc.2 ι hι ι₀ hι₀)
  refine seqEquiv1D_iff.mpr ⟨?_, ?_⟩
  · exact (seqLeGrowth1D_iff.mpr ⟨1, le_rfl, fun p ↦ by simp⟩).convolveSeq1D
      (hWp ι hι) (hVp ι hι) hE.1
  · exact (seqLeGrowth1D_iff.mpr ⟨1, le_rfl, fun p ↦ by simp⟩).convolveSeq1D
      (hWp ι hι) (hVp ι₀ hι₀) hE.2
/-- 1D Roumieu equivalence between $W \star V$ and $W \star V^{(\iota_0)}$ when $V$ is
constant. -/
theorem matrixRoumieuEquiv1D_convolveMatrix1DConst {W V : ℝ → ℕ → ℝ} (hW : IsWeightMatrix1D W)
    (hV : IsConstantMatrix1D V) {ι₀ : ℝ} (hι₀ : 0 < ι₀) :
    MatrixRoumieuEquiv1D (convolveMatrix1D W V) (convolveMatrix1DConst W (V ι₀)) := by
  rw [matrixRoumieuEquiv1D_iff, matrixRoumieuLe1D_iff, matrixRoumieuLe1D_iff]
  exact ⟨fun ι hι ↦ ⟨ι, hι,
      (seqEquiv1D_iff.mp (seqEquiv1D_convolveMatrix1DConst hW hV hι hι₀)).1⟩,
    fun ι hι ↦ ⟨ι, hι,
      (seqEquiv1D_iff.mp (seqEquiv1D_convolveMatrix1DConst hW hV hι hι₀)).2⟩⟩
/-- 1D Beurling equivalence between $W \star V$ and $W \star V^{(\iota_0)}$ when $V$ is
constant. -/
theorem matrixBeurlingEquiv1D_convolveMatrix1DConst {W V : ℝ → ℕ → ℝ} (hW : IsWeightMatrix1D W)
    (hV : IsConstantMatrix1D V) {ι₀ : ℝ} (hι₀ : 0 < ι₀) :
    MatrixBeurlingEquiv1D (convolveMatrix1D W V) (convolveMatrix1DConst W (V ι₀)) := by
  rw [matrixBeurlingEquiv1D_iff, matrixBeurlingLe1D_iff, matrixBeurlingLe1D_iff]
  exact ⟨fun ι hι ↦ ⟨ι, hι,
      (seqEquiv1D_iff.mp (seqEquiv1D_convolveMatrix1DConst hW hV hι hι₀)).1⟩,
    fun ι hι ↦ ⟨ι, hι,
      (seqEquiv1D_iff.mp (seqEquiv1D_convolveMatrix1DConst hW hV hι hι₀)).2⟩⟩
/-- Associated function identity `\eqref{convolvedfunctionmatrix}` for convolved matrices:
$\omega_{\mathbf{M}^{(\iota)} \star \mathbf{N}^{(\iota)}}(t) =
\omega_{\mathbf{M}^{(\iota)}}(t) + \omega_{\mathbf{N}^{(\iota)}}(t)$. -/
theorem assocFun_convolveMatrix_eq_add {d : ℕ} {𝓜 𝓝' : ℝ → MultiIndex d → ℝ}
    (h𝓜 : ∀ ι > 0, IsWeightSeq (𝓜 ι)) (h𝓝 : ∀ ι > 0, IsWeightSeq (𝓝' ι)) {ι : ℝ} (hι : 0 < ι)
    (t : Fin d → ℝ) :
    assocFun (convolveMatrix 𝓜 𝓝' ι) t = assocFun (𝓜 ι) t + assocFun (𝓝' ι) t := by
  rw [convolveMatrix_def]; exact assocFun_convolveSeq (h𝓜 ι hι) (h𝓝 ι hι) t
/-- 1D associated function identity `\eqref{convolvedfunctionmatrix}` for convolved matrices. -/
theorem assocFun1D_convolveMatrix1D_eq_add {W V : ℝ → ℕ → ℝ}
    (hW : ∀ ι > 0, IsWeightSeq1D (W ι)) (hV : ∀ ι > 0, IsWeightSeq1D (V ι)) {ι : ℝ} (hι : 0 < ι)
    (t : ℝ) :
    assocFun1D (convolveMatrix1D W V ι) t = assocFun1D (W ι) t + assocFun1D (V ι) t := by
  rw [convolveMatrix1D_def]; exact assocFun1D_convolveSeq1D (hW ι hι) (hV ι hι) t
/-- Anti-monotonicity in the matrix parameter $\iota \le \iota_1$ of
$\omega_{\mathbf{M}^{(\iota)} \star \mathbf{N}^{(\iota)}}$ when row-$0$ entries are constant. -/
theorem assocFun_convolveMatrix_antitone_of_zero_eq {d : ℕ} {𝓜 𝓝' : ℝ → MultiIndex d → ℝ}
    (h𝓜 : IsWeightMatrix 𝓜) (h𝓝 : IsWeightMatrix 𝓝')
    (h𝓜w : ∀ ι > 0, IsWeightSeq (𝓜 ι)) (h𝓝w : ∀ ι > 0, IsWeightSeq (𝓝' ι))
    (h𝓜0 : ∀ ⦃ι ι₁ : ℝ⦄, 0 < ι → ι ≤ ι₁ → 𝓜 ι 0 = 𝓜 ι₁ 0)
    (h𝓝0 : ∀ ⦃ι ι₁ : ℝ⦄, 0 < ι → ι ≤ ι₁ → 𝓝' ι 0 = 𝓝' ι₁ 0)
    {ι ι₁ : ℝ} (hι : 0 < ι) (hι₁ : ι ≤ ι₁) (t : Fin d → ℝ) :
    assocFun (convolveMatrix 𝓜 𝓝' ι₁) t ≤ assocFun (convolveMatrix 𝓜 𝓝' ι) t := by
  have hcw := isWeightMatrix_convolveMatrix h𝓜 h𝓝
  have hle := (isWeightMatrix_iff.mp hcw).2 hι hι₁
  have h0 : convolveMatrix 𝓜 𝓝' ι 0 = convolveMatrix 𝓜 𝓝' ι₁ 0 := by
    simp [h𝓜0 hι hι₁, h𝓝0 hι hι₁]
  exact assocFun_le_of_le (isWeightSeq_convolveSeq (h𝓜w ι hι) (h𝓝w ι hι))
    ((isWeightMatrix_iff.mp hcw).1 ι₁ (lt_of_lt_of_le hι hι₁)) hle h0 t
/-- Anti-monotonicity in the matrix parameter $\iota \le \iota_1$ of
$\omega_{W^{(\iota)} \star V^{(\iota)}}$ for standard log-convex 1D matrices. -/
theorem assocFun1D_convolveMatrix1D_antitone {W V : ℝ → ℕ → ℝ} (hW : IsStdLCMatrix W)
    (hV : IsStdLCMatrix V) {ι ι₁ : ℝ} (hι : 0 < ι) (hι₁ : ι ≤ ι₁) (t : ℝ) :
    assocFun1D (convolveMatrix1D W V ι₁) t ≤ assocFun1D (convolveMatrix1D W V ι) t := by
  have hWc := isStdLCMatrix_iff.mp hW; have hVc := isStdLCMatrix_iff.mp hV
  have hcw := isWeightMatrix1D_convolveMatrix1D hWc.1 hVc.1
  have hle : ∀ α : MultiIndex 1, isotropicLift (d := 1) (convolveMatrix1D W V ι) α ≤
      isotropicLift (d := 1) (convolveMatrix1D W V ι₁) α := fun α ↦ by
    rw [isotropicLift_apply, isotropicLift_apply]
    exact (isWeightMatrix1D_iff.mp hcw).2 hι hι₁ α.degree
  have h0 : isotropicLift (d := 1) (convolveMatrix1D W V ι) 0 =
      isotropicLift (d := 1) (convolveMatrix1D W V ι₁) 0 := by
    have hW0 : ∀ j > 0, W j 0 = 1 := fun j hj ↦
      (isNormalized1D_iff.mp (isLCSeq_iff.mp (hWc.2 j hj)).2.1).1
    have hV0 : ∀ j > 0, V j 0 = 1 := fun j hj ↦
      (isNormalized1D_iff.mp (isLCSeq_iff.mp (hVc.2 j hj)).2.1).1
    simp [isotropicLift_apply, hW0 ι hι, hW0 ι₁ (lt_of_lt_of_le hι hι₁),
      hV0 ι hι, hV0 ι₁ (lt_of_lt_of_le hι hι₁)]
  rw [assocFun1D_def, assocFun1D_def]
  exact assocFun_le_of_le (isWeightSeq_isotropicLift_iff.mpr (isWeightSeq1D_convolveSeq1D
      (hW.isWeightSeq1D hι) (hV.isWeightSeq1D hι)))
    (isPosSeq_isotropicLift_iff.mpr ((isWeightMatrix1D_iff.mp hcw).1 ι₁ (lt_of_lt_of_le hι hι₁)))
    hle h0 (fun _ ↦ t)
end ConvolvedMatrices

end Papers.arxiv_2607_28112
end
