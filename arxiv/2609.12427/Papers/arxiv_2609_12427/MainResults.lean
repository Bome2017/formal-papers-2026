module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili,
"Polynomial growth of Bohnenblust--Hille constants on the Hamming cube",
arXiv:2609.12427 (v1), https://arxiv.org/abs/2609.12427.
Original paper copyright (c) 2026 Paata Ivanisvili, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_12427.HighDegree
public import Papers.arxiv_2609_12427.LowDegree

/-!
# Polynomial Growth of Bohnenblust–Hille Constants on the Hamming Cube

Closure of the fixed-dimension weighted square-function bootstrap and deduction of the polynomial
Boolean Bohnenblust–Hille bounds on the Hamming cube, formalizing the main theorems of Section 1
(`lines 57–140`) and the concluding bootstrap argument of Section 2 (`lines 270–282, 610–636`) in
Paata Ivanisvili, *"Polynomial growth of Bohnenblust--Hille constants on the Hamming cube"*
(`arXiv:2609.12427v1`, https://arxiv.org/abs/2609.12427), under standard Lean axioms.

Combining the low-degree Markov–Bohnenblust–Hille head estimate $H(g) \le K m^{22}\|g\|_\infty$
with the high-degree random-partition hypercontractive contraction $T_m(g) \le \frac{3}{4} M$ yields
$M \le K m^{22} + \frac{3}{4} M$ at fixed finite index type $\iota$, hence $M \le 4 K m^{22}$ and
the dimension-free weighted square-function inequality $S_m(f) \le 4 K m^{22}\|f\|_\infty$.
Restoring the polynomial weight $r^5 \le m^5$ and the elementary factor $m^{1/(2m)} \le 2$ then
gives the polynomial Bohnenblust–Hille inequality
$\left(\sum_{|S| \le m} \|\widehat{f}(S)\|^{2m/(m+1)}\right)^{(m+1)/(2m)} \le K' m^{27}\|f\|_\infty$
with $K' = 1 + 8 K$, establishing finiteness, least-constant characterizations across arbitrary and
restricted dimensions $m \le n$, and the polynomial growth bound $\mathsf{B}_m \le K' m^{27}$ for
every $m \ge 1$.

## Main declarations

- **Weighted square-function bootstrap closure**:
  - `Papers.«arxiv-2609.12427».weightedBhConst`, `Papers.«arxiv-2609.12427».weightedBhConst_def`,
    `Papers.«arxiv-2609.12427».weightedBhConst_pos`,
    `Papers.«arxiv-2609.12427».cubeWeightedSup_le_weightedBhConst_mul_pow`,
    `Papers.«arxiv-2609.12427».weightedSquareFun_le_weightedBhConst_mul_pow`,
    `Papers.«arxiv-2609.12427».weighted_levelCoeffNorm_sum_le`,
    `Papers.«arxiv-2609.12427».exists_weighted_bohnenblust_hille_bound`.
- **Polynomial Bohnenblust–Hille coefficient norm bound**:
  - `Papers.«arxiv-2609.12427».mainBhConst`, `Papers.«arxiv-2609.12427».mainBhConst_def`,
    `Papers.«arxiv-2609.12427».mainBhConst_pos`, `Papers.«arxiv-2609.12427».one_lt_mainBhConst`,
    `Papers.«arxiv-2609.12427».bhCoeffNorm_le_mainBhConst_mul_pow`,
    `Papers.«arxiv-2609.12427».sum_fourierCoeffC_rpow_le_mainBhConst`.
- **Extremal Bohnenblust–Hille constant $\mathsf{B}_m$ and polynomial bound**:
  - `Papers.«arxiv-2609.12427».bddAbove_bhRatioSet`, `Papers.«arxiv-2609.12427».one_le_bhConst`,
    `Papers.«arxiv-2609.12427».bhCoeffNorm_le_bhConst_mul_norm`,
    `Papers.«arxiv-2609.12427».bhConst_le_iff`, `Papers.«arxiv-2609.12427».bhConst_le_iff_of_le`,
    `Papers.«arxiv-2609.12427».bhConst_le_mainBhConst_mul_pow`,
    `Papers.«arxiv-2609.12427».exists_bohnenblust_hille_poly_bound`.

## Source correspondence

- `mainV15.tex`:
  - Section 1 (`lines 57–67, 113–122`, `\label{eq:BH-intro}`, `\label{thm:main}`,
    `\label{eq:main}`) and Section 2 (`lines 624–636`):
    `Papers.«arxiv-2609.12427».mainBhConst`, `Papers.«arxiv-2609.12427».mainBhConst_pos`,
    `Papers.«arxiv-2609.12427».one_lt_mainBhConst`,
    `Papers.«arxiv-2609.12427».bhCoeffNorm_le_mainBhConst_mul_pow`,
    `Papers.«arxiv-2609.12427».sum_fourierCoeffC_rpow_le_mainBhConst`,
    `Papers.«arxiv-2609.12427».bddAbove_bhRatioSet`, `Papers.«arxiv-2609.12427».one_le_bhConst`,
    `Papers.«arxiv-2609.12427».bhCoeffNorm_le_bhConst_mul_norm`,
    `Papers.«arxiv-2609.12427».bhConst_le_iff`, `Papers.«arxiv-2609.12427».bhConst_le_iff_of_le`,
    `Papers.«arxiv-2609.12427».bhConst_le_mainBhConst_mul_pow`,
    `Papers.«arxiv-2609.12427».exists_bohnenblust_hille_poly_bound`.
  - Section 1 (`lines 130–137`, `\label{thm:weighted}`, `\label{eq:weighted-intro}`) and Section 2
    (`lines 270–282, 610–622`, `\label{eq:weighted}`):
    `Papers.«arxiv-2609.12427».weightedBhConst`, `Papers.«arxiv-2609.12427».weightedBhConst_pos`,
    `Papers.«arxiv-2609.12427».cubeWeightedSup_le_weightedBhConst_mul_pow`,
    `Papers.«arxiv-2609.12427».weightedSquareFun_le_weightedBhConst_mul_pow`,
    `Papers.«arxiv-2609.12427».weighted_levelCoeffNorm_sum_le`,
    `Papers.«arxiv-2609.12427».exists_weighted_bohnenblust_hille_bound`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2609_12427

open BooleanFunction

open scoped BigOperators BooleanFunction

private lemma boolCube_norm_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℂ) :
    @norm ((ι → Bool) → ℂ)
      (@NormedRing.toNorm ((ι → Bool) → ℂ)
        (@Pi.normedRing (ι → Bool) (fun _ ↦ ℂ) instFintypeBoolCube
          (fun _ ↦ NormedField.toNormedCommRing.toNormedRing))) f =
      ‖f‖ := by
  have h : (instFintypeBoolCube : Fintype (ι → Bool)) = Pi.instFintype := Subsingleton.elim _ _
  rw [h]

/-! ### Weighted Bootstrap Closure and Weighted Bohnenblust–Hille Bound -/

section WeightedBootstrap

/-- Dimension- and degree-independent constant $4K$ (`4 * Papers.«arxiv-2609.12427».headConst`)
controlling the weighted Walsh–Fourier square function $S_m(f)$. -/
def weightedBhConst : ℝ :=
  4 * headConst

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».weightedBhConst`. -/
lemma weightedBhConst_def : weightedBhConst = 4 * headConst := rfl

/-- Strict positivity $0 < \mathrm{weightedBhConst}$ of `Papers.«arxiv-2609.12427».weightedBhConst`.
-/
theorem weightedBhConst_pos : 0 < weightedBhConst := by
  rw [weightedBhConst_def]
  linarith [headConst_pos]

/-- Fixed-dimension bootstrap closure: on any finite index type $\iota$ and degree bound $m \ge 1$,
the extremal weighted square-function supremum $M = \mathrm{cubeWeightedSup}\,\iota\,m$ satisfies
$M \le 4 K m^{22}$. -/
theorem cubeWeightedSup_le_weightedBhConst_mul_pow (ι : Type*) [Fintype ι] {m : ℕ} (hm : 1 ≤ m) :
    cubeWeightedSup ι m ≤ weightedBhConst * (m : ℝ) ^ 22 := by
  have hK_pos : 0 < headConst := headConst_pos
  have hM_nn : 0 ≤ cubeWeightedSup ι m := cubeWeightedSup_nonneg ι m
  have hboot : cubeWeightedSup ι m ≤
      headConst * (m : ℝ) ^ 22 + ((3 : ℝ) / 4) * cubeWeightedSup ι m := by
    refine (cubeWeightedSup_le_iff (by positivity)).mpr fun g hg hnorm ↦ ?_
    have hlow : lowDegreeSquareFun g ≤ headConst * (m : ℝ) ^ 22 :=
      (lowDegreeSquareFun_le hm hg).trans
        ((mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq (mul_one _))
    have hhigh : highDegreeSquareFun m g ≤ ((3 : ℝ) / 4) * cubeWeightedSup ι m :=
      highDegreeSquareFun_le_three_fourths_cubeWeightedSup hg hnorm
    exact (weightedSquareFun_le_add_low_high m g).trans (add_le_add hlow hhigh)
  rw [weightedBhConst_def]
  linarith

/-- Uniform weighted square-function bound $S_m(f) \le \mathrm{weightedBhConst} \cdot m^{22} \cdot
\|f\|_\infty$ for every $m \ge 1$ and every complex function
$f : (\iota \to \mathrm{Bool}) \to \mathbb{C}$ of Walsh–Fourier degree at most $m$. -/
theorem weightedSquareFun_le_weightedBhConst_mul_pow {ι : Type*} [Fintype ι]
    {m : ℕ} (hm : 1 ≤ m) {f : (ι → Bool) → ℂ} (hf : HasFourierDegreeLEC m f) :
    weightedSquareFun m f ≤ weightedBhConst * (m : ℝ) ^ 22 * ‖f‖ :=
  (weightedSquareFun_le_cubeWeightedSup_mul_norm hf).trans
    (mul_le_mul_of_nonneg_right (cubeWeightedSup_le_weightedBhConst_mul_pow ι hm) (norm_nonneg f))

/-- Explicit weighted level-norm sum bound
$\left(\sum_{r = 1}^m \frac{\mathcal{S}_r(f)^2}{r^{10}}\right)^{1/2} \le
\mathrm{weightedBhConst} \cdot m^{22} \cdot \|f\|_\infty$ for every $m \ge 1$ and every complex
function $f : (\iota \to \mathrm{Bool}) \to \mathbb{C}$ of Walsh–Fourier degree at most $m$. -/
theorem weighted_levelCoeffNorm_sum_le {ι : Type*} [Fintype ι] {m : ℕ}
    (hm : 1 ≤ m) {f : (ι → Bool) → ℂ} (hf : HasFourierDegreeLEC m f) :
    (∑ r ∈ Finset.Icc 1 m, levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10) ^ ((1 : ℝ) / 2) ≤
      weightedBhConst * (m : ℝ) ^ 22 * ‖f‖ := by
  rw [← weightedSquareFun_def]
  exact weightedSquareFun_le_weightedBhConst_mul_pow hm hf

/-- Existence of an absolute positive constant $K > 0$ such that for all integers $1 \le m \le n$
and every complex function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{C}$ of Walsh–Fourier
degree at most $m$,
$\left(\sum_{r = 1}^m \frac{\mathcal{S}_r(f)^2}{r^{10}}\right)^{1/2} \le K m^{22}\,\|f\|_\infty$. -/
theorem exists_weighted_bohnenblust_hille_bound :
    ∃ K : ℝ, 0 < K ∧
      ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → ∀ {f : (Fin n → Bool) → ℂ}, HasFourierDegreeLEC m f →
        (∑ r ∈ Finset.Icc 1 m, levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10) ^ ((1 : ℝ) / 2) ≤
          K * (m : ℝ) ^ 22 * ‖f‖ := by
  refine ⟨weightedBhConst, weightedBhConst_pos, ?_⟩
  rintro m n hm - f hf
  simpa only [boolCube_norm_eq] using weighted_levelCoeffNorm_sum_le hm hf

end WeightedBootstrap

/-! ### Polynomial Bohnenblust–Hille Coefficient Norm Bound -/

section PolynomialBound

/-- Dimension- and degree-independent constant $K' := 1 + 8K$ (`1 + 8 *
Papers.«arxiv-2609.12427».headConst`) controlling the degree-$\le m$ Bohnenblust–Hille coefficient
norm. -/
def mainBhConst : ℝ :=
  1 + 8 * headConst

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».mainBhConst`. -/
lemma mainBhConst_def : mainBhConst = 1 + 8 * headConst := rfl

/-- Strict positivity $0 < \mathrm{mainBhConst}$ of `Papers.«arxiv-2609.12427».mainBhConst`. -/
theorem mainBhConst_pos : 0 < mainBhConst := by
  rw [mainBhConst_def]
  linarith [headConst_pos]

/-- Strict lower bound $1 < \mathrm{mainBhConst}$. -/
theorem one_lt_mainBhConst : 1 < mainBhConst := by
  rw [mainBhConst_def]
  linarith [headConst_pos]

/-- Polynomial Boolean Bohnenblust–Hille inequality: for every finite index type $\iota$, every
$m \ge 1$, and every complex function $f : (\iota \to \mathrm{Bool}) \to \mathbb{C}$ of
Walsh–Fourier degree at most $m$,
$\mathrm{bhCoeffNorm}\,m\,f \le \mathrm{mainBhConst} \cdot m^{27} \cdot \|f\|_\infty$. -/
theorem bhCoeffNorm_le_mainBhConst_mul_pow {ι : Type*} [Fintype ι] {m : ℕ}
    (hm : 1 ≤ m) {f : (ι → Bool) → ℂ} (hf : HasFourierDegreeLEC m f) :
    bhCoeffNorm m f ≤ mainBhConst * (m : ℝ) ^ 27 * ‖f‖ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hm27 : (1 : ℝ) ≤ (m : ℝ) ^ 27 := one_le_pow₀ hm1
  have hexp_le : (m : ℝ) ^ ((5 : ℝ) + 1 / (2 * (m : ℝ))) ≤ 2 * (m : ℝ) ^ 5 := by
    have hsplit : (m : ℝ) ^ ((5 : ℝ) + 1 / (2 * (m : ℝ))) =
        (m : ℝ) ^ 5 * (m : ℝ) ^ (1 / (2 * (m : ℝ))) := by
      rw [Real.rpow_add hm_pos, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hsplit]
    exact (mul_le_mul_of_nonneg_left (nat_rpow_one_div_two_mul_le_two hm)
      (by positivity)).trans_eq (mul_comm _ _)
  have hS_le : weightedSquareFun m f ≤ weightedBhConst * (m : ℝ) ^ 22 * ‖f‖ :=
    weightedSquareFun_le_weightedBhConst_mul_pow hm hf
  have hprod_le : (m : ℝ) ^ ((5 : ℝ) + 1 / (2 * (m : ℝ))) * weightedSquareFun m f ≤
      8 * headConst * (m : ℝ) ^ 27 * ‖f‖ := by
    refine (mul_le_mul hexp_le hS_le (weightedSquareFun_nonneg m f)
      (by positivity)).trans_eq ?_
    rw [weightedBhConst_def]
    ring
  have hnorm_le : ‖f‖ ≤ (m : ℝ) ^ 27 * ‖f‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hm27 (norm_nonneg f)
  refine (bhCoeffNorm_le_norm_add_weightedSquareFun hm f).trans ?_
  refine (add_le_add hnorm_le hprod_le).trans_eq ?_
  rw [mainBhConst_def]
  ring

/-- Explicit-exponent polynomial Bohnenblust–Hille bound: for every finite index type $\iota$,
every $m \ge 1$, and every complex function $f : (\iota \to \mathrm{Bool}) \to \mathbb{C}$ of
Walsh–Fourier degree at most $m$,
$\left(\sum_{|S| \le m} \|\widehat{f}(S)\|^{2m/(m+1)}\right)^{(m+1)/(2m)} \le
\mathrm{mainBhConst} \cdot m^{27} \cdot \|f\|_\infty$. -/
theorem sum_fourierCoeffC_rpow_le_mainBhConst {ι : Type*} [Fintype ι] {m : ℕ}
    (hm : 1 ≤ m) {f : (ι → Bool) → ℂ} (hf : HasFourierDegreeLEC m f) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ m),
      ‖fourierCoeffC f S‖ ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1))) ^
      (((m : ℝ) + 1) / (2 * (m : ℝ))) ≤
      mainBhConst * (m : ℝ) ^ 27 * ‖f‖ := by
  rw [← bhCoeffNorm_eq_literal hm f]
  exact bhCoeffNorm_le_mainBhConst_mul_pow hm hf

end PolynomialBound

/-! ### Extremal Bohnenblust–Hille Constant $\mathsf{B}_m$ and Polynomial Growth -/

section ExtremalConstant

private lemma norm_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (f : (ι' → Bool) → ℂ) :
    ‖fun x : ι → Bool ↦ f (x ∘ e)‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun x ↦ norm_le_pi_norm f (x ∘ e)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun y ↦ ?_
    have hy : f y = (fun x : ι → Bool ↦ f (x ∘ e)) (y ∘ e.symm) :=
      congr_arg f (funext fun i ↦ by simp)
    rw [hy]
    exact norm_le_pi_norm (fun x : ι → Bool ↦ f (x ∘ e)) (y ∘ e.symm)

private lemma hasFourierDegreeLEC_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) {m : ℕ} {f : (ι' → Bool) → ℂ} (hf : HasFourierDegreeLEC m f) :
    HasFourierDegreeLEC m (fun x : ι → Bool ↦ f (x ∘ e)) := by
  rw [hasFourierDegreeLEC_iff]
  intro S hS
  rw [fourierCoeffC_comp_equiv]
  exact hasFourierDegreeLEC_iff.mp hf (S.map e.symm.toEmbedding) (by simpa using hS)

private lemma sum_filter_card_le_eq_sum_range {α : Type*} [Fintype α] (m : ℕ)
    (φ : Finset α → ℝ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ S.card ≤ m), φ S =
      ∑ d ∈ Finset.range (m + 1),
        ∑ S ∈ Finset.powersetCard d (Finset.univ : Finset α), φ S := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2))]
  refine Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr ?_ fun S _ ↦ by rfl
  have hdm : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
    Finset.subset_univ]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hdm, h⟩⟩

private lemma bhCoeffNorm_freezeRight {ι : Type*} [Fintype ι] {m : ℕ} (hm : 1 ≤ m)
    (ω : ι → Bool) (f : (ι → Bool) → ℂ) (y : {j : ι // ω j = true} → Bool) :
    bhCoeffNorm m (freezeRight ω f y) =
      bhCoeffNorm m (fun x ↦ f (partitionGlue ω x y)) := by
  rw [bhCoeffNorm_def, bhCoeffNorm_def, sum_filter_card_le_eq_sum_range,
    sum_filter_card_le_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  clear hd
  exact sum_powersetCard_norm_fourierCoeffC_freezeRight ω f y d (bhExponent_pos hm)

/-- For every $m \ge 1$, the set `Papers.«arxiv-2609.12427».bhRatioSet m` of dimension-independent
Bohnenblust–Hille ratios is bounded above. -/
theorem bddAbove_bhRatioSet {m : ℕ} (hm : 1 ≤ m) : BddAbove (bhRatioSet m) := by
  refine ⟨mainBhConst * (m : ℝ) ^ 27, ?_⟩
  intro c hc
  rcases mem_bhRatioSet_iff.mp hc with ⟨n, f, hf_deg, hf_ne, rfl⟩
  have hbnd : bhCoeffNorm m f ≤ mainBhConst * (m : ℝ) ^ 27 * ‖f‖ := by
    simpa only [boolCube_norm_eq] using bhCoeffNorm_le_mainBhConst_mul_pow hm hf_deg
  exact (div_le_iff₀ (norm_pos_iff.mpr hf_ne)).mpr hbnd

/-- Lower bound $1 \le \mathsf{B}_m$ on `Papers.«arxiv-2609.12427».bhConst` for every $m \ge 1$. -/
theorem one_le_bhConst {m : ℕ} (hm : 1 ≤ m) : 1 ≤ bhConst m := by
  rw [bhConst_def]
  exact le_csSup (bddAbove_bhRatioSet hm) (one_mem_bhRatioSet hm)

/-- Sharp dimension-independent Bohnenblust–Hille inequality: for every finite index type $\iota$,
every $m \ge 1$, and every complex function $f : (\iota \to \mathrm{Bool}) \to \mathbb{C}$ of
Walsh–Fourier degree at most $m$,
$\mathrm{bhCoeffNorm}\,m\,f \le \mathsf{B}_m \cdot \|f\|_\infty$. -/
theorem bhCoeffNorm_le_bhConst_mul_norm {ι : Type*} [Fintype ι] {m : ℕ}
    (hm : 1 ≤ m) {f : (ι → Bool) → ℂ} (hf : HasFourierDegreeLEC m f) :
    bhCoeffNorm m f ≤ bhConst m * ‖f‖ := by
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let g : (Fin n → Bool) → ℂ := fun x ↦ f (x ∘ e)
  have hg_deg : HasFourierDegreeLEC m g := hasFourierDegreeLEC_comp_equiv e hf
  have hg_bh : bhCoeffNorm m g = bhCoeffNorm m f := bhCoeffNorm_comp_equiv e m f
  have hg_norm : ‖g‖ = ‖f‖ := by
    simpa only [boolCube_norm_eq, g] using norm_comp_equiv e f
  by_cases hg0 : g = 0
  · rw [← hg_bh, hg0, bhCoeffNorm_zero_fun hm]
    exact mul_nonneg (bhConst_nonneg m) (norm_nonneg f)
  · have hpos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    have hmem : bhCoeffNorm m g / ‖g‖ ∈ bhRatioSet m :=
      mem_bhRatioSet_iff.mpr ⟨n, g, hg_deg, hg0, rfl⟩
    have hle : bhCoeffNorm m g / ‖g‖ ≤ bhConst m := by
      rw [bhConst_def]
      exact le_csSup (bddAbove_bhRatioSet hm) hmem
    rw [← hg_bh, ← hg_norm]
    exact (div_le_iff₀ hpos).mp hle

/-- Least-constant characterization of $\mathsf{B}_m$ (`Papers.«arxiv-2609.12427».bhConst`) across
all ambient dimensions $n \in \mathbb{N}$ for $m \ge 1$. -/
theorem bhConst_le_iff {m : ℕ} (hm : 1 ≤ m) {B : ℝ} :
    bhConst m ≤ B ↔
      ∀ (n : ℕ) (f : (Fin n → Bool) → ℂ), HasFourierDegreeLEC m f → bhCoeffNorm m f ≤ B * ‖f‖ := by
  refine ⟨fun h n f hf ↦ ?_, fun h ↦ ?_⟩
  · have hbh : bhCoeffNorm m f ≤ bhConst m * ‖f‖ := by
      simpa only [boolCube_norm_eq] using bhCoeffNorm_le_bhConst_mul_norm hm hf
    exact hbh.trans (mul_le_mul_of_nonneg_right h (norm_nonneg f))
  · rw [bhConst_def]
    refine csSup_le (nonempty_bhRatioSet hm) fun c hc ↦ ?_
    rcases mem_bhRatioSet_iff.mp hc with ⟨n, f, hf_deg, hf_ne, rfl⟩
    exact (div_le_iff₀ (norm_pos_iff.mpr hf_ne)).mpr (h n f hf_deg)

/-- Least-constant characterization of $\mathsf{B}_m$ (`Papers.«arxiv-2609.12427».bhConst`)
restricted to dimensions $n \ge m$ for $m \ge 1$: restricting the Bohnenblust–Hille inequality to $m
\le n$ determines the exact same extremal constant $\mathsf{B}_m$. -/
theorem bhConst_le_iff_of_le {m : ℕ} (hm : 1 ≤ m) {B : ℝ} :
    bhConst m ≤ B ↔
      ∀ {n : ℕ}, m ≤ n → ∀ (f : (Fin n → Bool) → ℂ),
        HasFourierDegreeLEC m f → bhCoeffNorm m f ≤ B * ‖f‖ := by
  constructor
  · rintro h n - f hf
    exact (bhConst_le_iff hm).mp h n f hf
  · intro h
    refine (bhConst_le_iff hm).mpr fun n f hf ↦ ?_
    rcases le_or_gt m n with hmn | hnm
    · exact h hmn f hf
    · have hnm_le : n ≤ m := hnm.le
      let ω : Fin m → Bool := fun k ↦ decide (n ≤ k.1)
      let e : Fin n ≃ {k : Fin m // ω k = false} :=
        { toFun := fun i ↦ ⟨Fin.castLE hnm_le i, decide_eq_false (not_le_of_gt i.2)⟩
          invFun := fun k ↦ ⟨k.1.1, lt_of_not_ge (of_decide_eq_false k.2)⟩
          left_inv := fun i ↦ by ext; rfl
          right_inv := fun k ↦ by ext; rfl }
      let f₁ : ({k : Fin m // ω k = false} → Bool) → ℂ := fun x ↦ f (x ∘ e)
      let g : (Fin m → Bool) → ℂ := fun z ↦ f₁ (fun i ↦ z i.1)
      let y₀ : {j : Fin m // ω j = true} → Bool := Function.const _ false
      have hg_freeze : freezeRight ω g y₀ = g := funext fun z ↦ by
        rw [freezeRight_apply]
        exact congr_arg f₁ (funext fun i ↦ partitionGlue_left ω (fun i' ↦ z i'.1) y₀ i)
      have hg_slice : (fun x ↦ g (partitionGlue ω x y₀)) = f₁ :=
        funext fun x ↦ congr_arg f₁ (funext fun i ↦ partitionGlue_left ω x y₀ i)
      have hg_deg : HasFourierDegreeLEC m g := by
        rw [hasFourierDegreeLEC_iff]
        intro S hS
        exact absurd hS (not_lt_of_ge (S.card_le_univ.trans_eq (Fintype.card_fin m)))
      have hg_bh : bhCoeffNorm m g = bhCoeffNorm m f := by
        calc
          bhCoeffNorm m g = bhCoeffNorm m (freezeRight ω g y₀) := by rw [hg_freeze]
          _ = bhCoeffNorm m (fun x ↦ g (partitionGlue ω x y₀)) :=
            bhCoeffNorm_freezeRight hm ω g y₀
          _ = bhCoeffNorm m f₁ := by rw [hg_slice]
          _ = bhCoeffNorm m f := bhCoeffNorm_comp_equiv e m f
      have hg_norm : ‖g‖ = ‖f‖ := by
        have hg_le : ‖g‖ ≤ ‖f₁‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg f₁)).mpr fun z ↦
            norm_le_pi_norm f₁ (fun i ↦ z i.1)
        have hf₁_le : ‖f₁‖ ≤ ‖g‖ := by
          rw [← hg_slice]
          simpa only [boolCube_norm_eq] using norm_slice_left_le ω g y₀
        have hf₁_eq : ‖f₁‖ = ‖f‖ := by
          simpa only [boolCube_norm_eq, f₁] using norm_comp_equiv e f
        exact (le_antisymm hg_le hf₁_le).trans hf₁_eq
      rw [← hg_bh, ← hg_norm]
      exact h le_rfl g hg_deg

/-- Polynomial upper bound $\mathsf{B}_m \le \mathrm{mainBhConst} \cdot m^{27}$ on the Boolean
Bohnenblust–Hille constant for every $m \ge 1$. -/
theorem bhConst_le_mainBhConst_mul_pow {m : ℕ} (hm : 1 ≤ m) :
    bhConst m ≤ mainBhConst * (m : ℝ) ^ 27 := by
  refine (bhConst_le_iff hm).mpr fun n f hf ↦ ?_
  simpa only [boolCube_norm_eq] using bhCoeffNorm_le_mainBhConst_mul_pow hm hf

/-- Existence of an absolute positive constant $K > 0$ such that for all integers $1 \le m \le n$
and every complex function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{C}$ of Walsh–Fourier
degree at most $m$,
$\left(\sum_{|S| \le m} \|\widehat{f}(S)\|^{2m/(m+1)}\right)^{(m+1)/(2m)} \le
K m^{27}\,\|f\|_\infty$, and consequently $\mathsf{B}_m \le K m^{27}$ for every $m \ge 1$. -/
theorem exists_bohnenblust_hille_poly_bound :
    ∃ K : ℝ, 0 < K ∧
      (∀ {m n : ℕ}, 1 ≤ m → m ≤ n → ∀ {f : (Fin n → Bool) → ℂ}, HasFourierDegreeLEC m f →
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ m),
          ‖fourierCoeffC f S‖ ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1))) ^
          (((m : ℝ) + 1) / (2 * (m : ℝ))) ≤
          K * (m : ℝ) ^ 27 * ‖f‖) ∧
      ∀ {m : ℕ}, 1 ≤ m → bhConst m ≤ K * (m : ℝ) ^ 27 := by
  refine ⟨mainBhConst, mainBhConst_pos, ?_, fun hm ↦ bhConst_le_mainBhConst_mul_pow hm⟩
  rintro m n hm - f hf
  simpa only [boolCube_norm_eq] using sum_fourierCoeffC_rpow_le_mainBhConst hm hf

end ExtremalConstant

end Papers.arxiv_2609_12427
end
