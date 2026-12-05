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

public import PaperLib.Data.Finset.MultiIndex
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Anisotropic and 1D Weight Sequences: Growth Relations, Moderate Growth, and Derivation Closedness

This module formalizes the foundational definitions and basic lemmas for multi-index sequences
$M : \mathbb{N}_0^d \to \mathbb{R}$ and one-dimensional sequences $m : \mathbb{N} \to \mathbb{R}$:
Euclidean norm bounds, positivity, isotropy, asymptotic root liminf, exponential scaling, weight
sequences, asymptotic growth relations ($\preceq$, $\approx$, $\vartriangleleft$), and (mixed)
moderate growth and derivation closedness.

## Main declarations

- **Euclidean and monomial helpers**: `Papers.arxiv_2607_28112.euclidNorm`,
  `abs_apply_le_euclidNorm`, `exists_abs_ge_euclidNorm_div_sqrt`, `abs_monomial`,
  `abs_monomial_smul`.
- **Positivity, isotropy, scaling, and weight sequences**: `IsPosSeq`, `IsPosSeq1D`,
  `IsIsotropicSeq`, `isotropicLift`, `atTopDegree`, `seqLiminf`, `seqLiminf_eq_div_zero`,
  `scaleSeq`, `scaleSeq1D`, `IsWeightSeq`, `IsWeightSeq1D`.
- **Growth relations**: `SeqLeGrowth`, `SeqLeGrowth1D`, `SeqEquiv`, `SeqEquiv1D`, `SeqLittleO`,
  `SeqLittleO1D`, `not_seqLittleO_self`, `not_seqLittleO1D_self`.
- **Moderate growth and derivation closedness**: `HasMixedModGrowth`, `HasModGrowth`,
  `HasMixedDerivClosed`, `HasDerivClosed`, `HasMixedModGrowth1D`, `HasModGrowth1D`,
  `HasMixedDerivClosed1D`, `HasDerivClosed1D`, `HasMixedModGrowth.hasMixedDerivClosed`,
  `hasMixedModGrowth_iff_pow_add_of_zero_eq_one`.

## Source correspondence

- `Convolvedweights.tex`:
  - Section 2.1 (`Basic notation`): `euclidNorm`, `abs_apply_le_euclidNorm`,
    `exists_abs_ge_euclidNorm_div_sqrt`, `abs_monomial`, `abs_monomial_smul`.
  - Section 2.2: `IsPosSeq`, `IsIsotropicSeq`, `isotropicLift`, `seqLiminf`,
    `seqLiminf_eq_div_zero`, `scaleSeq`, `IsWeightSeq`, `SeqLeGrowth`, `SeqEquiv`,
    `seqEquiv_iff_sInf_pos_and_bddAbove`, `seqEquiv_scaleSeq`, `SeqLittleO`,
    `seqLittleO_iff_tendsto`, `HasMixedModGrowth`, `HasModGrowth`, `HasMixedDerivClosed`,
    `HasDerivClosed`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_28112

open Filter Finset Set
open scoped Topology

/-! ### Basic Euclidean Norm and Multi-Index Monomial Helpers -/

section BasicNotation

/-- The Euclidean norm $|t| := \sqrt{\sum_{i=0}^{d-1} t_i^2}$ of a coordinate tuple
$t : \mathrm{Fin}\, d \to \mathbb{R}$. -/
noncomputable def euclidNorm {d : ℕ} (t : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (t i) ^ 2)

theorem euclidNorm_def {d : ℕ} (t : Fin d → ℝ) :
    euclidNorm t = Real.sqrt (∑ i : Fin d, (t i) ^ 2) := by rfl

@[simp, grind =]
theorem euclidNorm_zero {d : ℕ} : euclidNorm (0 : Fin d → ℝ) = 0 := by
  simp [euclidNorm]

/-- Nonnegativity of `euclidNorm`. -/
theorem euclidNorm_nonneg {d : ℕ} (t : Fin d → ℝ) : 0 ≤ euclidNorm t :=
  Real.sqrt_nonneg _

/-- Every coordinate $|t_i|$ is bounded above by the Euclidean norm `euclidNorm t`. -/
theorem abs_apply_le_euclidNorm {d : ℕ} (t : Fin d → ℝ) (i : Fin d) :
    |t i| ≤ euclidNorm t := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (t j)) (Finset.mem_univ i))

/-- Positive homogeneity of `euclidNorm` under scalar multiplication: $|c \cdot t| = |c| \, |t|$. -/
@[simp, grind =]
theorem euclidNorm_smul {d : ℕ} (c : ℝ) (t : Fin d → ℝ) :
    euclidNorm (c • t) = |c| * euclidNorm t := by
  simp only [euclidNorm, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- For $d \ge 1$, every tuple $t : \mathrm{Fin}\, d \to \mathbb{R}$ admits a coordinate $i$ with
$|t| / \sqrt{d} \le |t_i|$. -/
theorem exists_abs_ge_euclidNorm_div_sqrt {d : ℕ} [NeZero d] (t : Fin d → ℝ) :
    ∃ i : Fin d, euclidNorm t / Real.sqrt d ≤ |t i| := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |t j|) Finset.univ_nonempty
  refine ⟨i, (div_le_iff₀' (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d)))).mpr ?_⟩
  rw [← Real.sqrt_sq (abs_nonneg (t i)), ← Real.sqrt_mul (Nat.cast_nonneg d), euclidNorm]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ j : Fin d, (t j) ^ 2
      ≤ ∑ _j : Fin d, |t i| ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (t j)) (hi j (Finset.mem_univ j)) 2
    _ = (d : ℝ) * |t i| ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Absolute value of a coordinate monomial equals the monomial of coordinate absolute values. -/
theorem abs_monomial {d : ℕ} (t : Fin d → ℝ) (α : MultiIndex d) :
    |MultiIndex.monomial t α| = MultiIndex.monomial (fun i ↦ |t i|) α := by
  simp [MultiIndex.monomial_def, Finset.abs_prod]

/-- Scaling identity $|(h \cdot t)^\alpha| = |h|^{|\alpha|} |t^\alpha|$ for coordinate monomials. -/
theorem abs_monomial_smul {d : ℕ} (h : ℝ) (t : Fin d → ℝ) (α : MultiIndex d) :
    |MultiIndex.monomial (h • t) α| = |h| ^ α.degree * |MultiIndex.monomial t α| := by
  rw [MultiIndex.monomial_smul, abs_mul, abs_pow]

end BasicNotation

/-! ### Positivity, Isotropy, Asymptotic Root Liminf, Scaling, and Weight Sequences -/

section WeightSequences

/-- Strict positivity $M_\alpha > 0$ for all $\alpha \in \mathbb{N}_0^d$. -/
def IsPosSeq {d : ℕ} (M : MultiIndex d → ℝ) : Prop := ∀ α, 0 < M α
theorem isPosSeq_def {d : ℕ} (M : MultiIndex d → ℝ) : IsPosSeq M = ∀ α, 0 < M α := by rfl
@[simp, grind =]
theorem isPosSeq_iff {d : ℕ} {M : MultiIndex d → ℝ} : IsPosSeq M ↔ ∀ α, 0 < M α := Iff.rfl

/-- Strict positivity $m_p > 0$ for all $p \in \mathbb{N}$. -/
def IsPosSeq1D (m : ℕ → ℝ) : Prop := ∀ p, 0 < m p
theorem isPosSeq1D_def (m : ℕ → ℝ) : IsPosSeq1D m = ∀ p, 0 < m p := by rfl
@[simp, grind =]
theorem isPosSeq1D_iff {m : ℕ → ℝ} : IsPosSeq1D m ↔ ∀ p, 0 < m p := Iff.rfl

/-- Isotropy of a multi-index sequence: $M_\alpha = M_\beta$ whenever $|\alpha| = |\beta|$. -/
def IsIsotropicSeq {d : ℕ} (M : MultiIndex d → ℝ) : Prop :=
  ∀ α β, α.degree = β.degree → M α = M β
theorem isIsotropicSeq_def {d : ℕ} (M : MultiIndex d → ℝ) :
    IsIsotropicSeq M = ∀ α β, α.degree = β.degree → M α = M β := by rfl
@[simp, grind =]
theorem isIsotropicSeq_iff {d : ℕ} {M : MultiIndex d → ℝ} :
    IsIsotropicSeq M ↔ ∀ α β, α.degree = β.degree → M α = M β := Iff.rfl

/-- Isotropic lift $\alpha \mapsto m_{|\alpha|}$ of a one-dimensional sequence $m : \mathbb{N} \to
\mathbb{R}$ to $\mathbb{N}_0^d$. -/
def isotropicLift {d : ℕ} (m : ℕ → ℝ) (α : MultiIndex d) : ℝ := m α.degree
theorem isotropicLift_def {d : ℕ} (m : ℕ → ℝ) (α : MultiIndex d) :
    isotropicLift m α = m α.degree := by rfl
@[simp, grind =]
theorem isotropicLift_apply {d : ℕ} (m : ℕ → ℝ) (α : MultiIndex d) :
    isotropicLift m α = m α.degree := by rfl

/-- Every sequence obtained via `isotropicLift` is isotropic. -/
theorem isIsotropicSeq_isotropicLift {d : ℕ} (m : ℕ → ℝ) :
    IsIsotropicSeq (isotropicLift (d := d) m) := fun _ _ h ↦ congrArg m h

/-- In dimension $d \le 1$, every multi-index sequence is automatically isotropic. -/
theorem isIsotropicSeq_of_le_one {d : ℕ} (hd : d ≤ 1) (M : MultiIndex d → ℝ) :
    IsIsotropicSeq M := by
  intro α β hdeg
  congr 1; ext k
  have hsub : Subsingleton (Fin d) := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Fin.ext (by omega)⟩
  have hdeg_eq : ∀ γ : MultiIndex d, γ k = γ.degree := fun γ ↦ by
    rw [MultiIndex.degree_def, Finset.sum_eq_single k
      (fun j _ hj ↦ absurd (Subsingleton.elim j k) hj) (by simp)]
  rw [hdeg_eq α, hdeg_eq β, hdeg]

private lemma degree_surjective {d : ℕ} [NeZero d] :
    Function.Surjective (MultiIndex.degree (d := d)) :=
  fun p ↦ ⟨(Pi.single 0 p : MultiIndex d), MultiIndex.degree_single 0 p⟩

/-- For $d \ge 1$, the isotropic lift of $m$ is strictly positive iff $m$ is strictly positive. -/
theorem isPosSeq_isotropicLift_iff {d : ℕ} [NeZero d] {m : ℕ → ℝ} :
    IsPosSeq (isotropicLift (d := d) m) ↔ IsPosSeq1D m :=
  ⟨fun h p ↦ by simpa using h (Pi.single 0 p), fun h α ↦ h α.degree⟩

/-- Filter on $\mathbb{N}_0^d$ along which the total multi-index degree $|\alpha|$ tends to
$+\infty$. -/
def atTopDegree (d : ℕ) : Filter (MultiIndex d) :=
  Filter.comap MultiIndex.degree Filter.atTop

theorem atTopDegree_def (d : ℕ) :
    atTopDegree d = Filter.comap MultiIndex.degree Filter.atTop := by rfl

/-- For $d \ge 1$, the degree filter `atTopDegree d` is nontrivial. -/
instance instNeBotAtTopDegree (d : ℕ) [NeZero d] : (atTopDegree d).NeBot :=
  Filter.comap_neBot fun _ hs ↦
    let ⟨p, hp⟩ := Filter.nonempty_of_mem hs
    ⟨(Pi.single 0 p : MultiIndex d), by simpa using hp⟩

/-- Named non-emptiness theorem for `atTopDegree d` when $d \ge 1$. -/
theorem atTopDegree_neBot (d : ℕ) [NeZero d] : (atTopDegree d).NeBot := inferInstance

/-- Asymptotic root lower limit $\mathbf{M}_\iota := \liminf_{|\alpha| \to \infty}
M_\alpha^{1/|\alpha|}$ in $\overline{\mathbb{R}}$. -/
noncomputable def seqLiminf {d : ℕ} (M : MultiIndex d → ℝ) : EReal :=
  Filter.liminf (fun α : MultiIndex d ↦ (((M α) ^ ((α.degree : ℝ)⁻¹) : ℝ) : EReal)) (atTopDegree d)

theorem seqLiminf_def {d : ℕ} (M : MultiIndex d → ℝ) :
    seqLiminf M = Filter.liminf
      (fun α : MultiIndex d ↦ (((M α) ^ ((α.degree : ℝ)⁻¹) : ℝ) : EReal)) (atTopDegree d) := by
  rfl

private lemma div_rpow_of_pos (a : ℝ) {b : ℝ} (hb : 0 < b) (y : ℝ) :
    (a / b) ^ y = a ^ y / b ^ y := by
  rcases le_or_gt 0 a with ha | ha
  · exact Real.div_rpow ha hb.le y
  · have hab : a / b < 0 := div_neg_of_neg_of_pos ha hb
    rw [Real.rpow_def_of_neg hab, Real.rpow_def_of_neg ha, Real.rpow_def_of_pos hb,
      Real.log_div ha.ne hb.ne', sub_mul, Real.exp_sub, mul_div_right_comm]

private lemma liminf_ereal_mul_le {α : Type*} {l : Filter α} [l.NeBot] {c u : α → ℝ}
    (hc : Tendsto c l (𝓝 1)) :
    Filter.liminf (fun x ↦ ((u x : ℝ) : EReal)) l ≤
      Filter.liminf (fun x ↦ ((c x * u x : ℝ) : EReal)) l := by
  rw [Filter.liminf_eq, Filter.liminf_eq]
  refine sSup_le fun z hz ↦ ?_
  induction z with
  | bot => exact bot_le
  | top =>
    exfalso
    rcases (hz : ∀ᶠ x in l, (⊤ : EReal) ≤ (u x : EReal)).exists with ⟨x, hx⟩
    exact not_le_of_gt (EReal.coe_lt_top (u x)) hx
  | coe r' =>
    refine le_of_forall_lt fun w hw ↦ ?_
    have hcoe : ∀ r : ℝ, r < r' →
        (r : EReal) ≤ sSup {a : EReal | ∀ᶠ n in l, a ≤ ((c n * u n : ℝ) : EReal)} := by
      intro r hrr'
      refine le_sSup ?_
      let ε := min (1 / 2 : ℝ) ((r' - r) / (2 * (|r'| + 1)))
      have hε : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have hc_ev := hc.eventually (Metric.closedBall_mem_nhds 1 hε)
      filter_upwards [hz, hc_ev] with x hx hcx
      rw [EReal.coe_le_coe_iff] at hx ⊢
      rw [Real.dist_eq, abs_le] at hcx
      have hc_pos : 1 / 2 ≤ c x := by linarith [min_le_left (1 / 2) ((r' - r) / (2 * (|r'| + 1)))]
      have hε_bound : ε * (|r'| + 1) ≤ (r' - r) / 2 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
          (by field_simp)
      rcases le_or_gt 0 (u x) with hux | hux
      · rcases le_or_gt 0 r' with hr'0 | hr'0
        · have : (1 - ε) * r' ≤ c x * u x :=
            mul_le_mul (by linarith) hx hr'0 (by linarith)
          have : ε * r' ≤ ε * (|r'| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [le_abs_self r']) hε.le
          linarith
        · nlinarith
      · have habs : |u x| ≤ |r'| := by rw [abs_of_neg hux, abs_of_neg (hx.trans_lt hux)]; linarith
        have hdiff : |(c x - 1) * u x| ≤ ε * |r'| := by
          rw [abs_mul]; exact mul_le_mul (abs_le.mpr ⟨hcx.1, hcx.2⟩) habs (abs_nonneg _) hε.le
        linarith [neg_abs_le ((c x - 1) * u x)]
    induction w with
    | bot => exact lt_of_lt_of_le (EReal.bot_lt_coe (r' - 1)) (hcoe (r' - 1) (by linarith))
    | top => exact absurd hw (not_lt_of_ge le_top)
    | coe r =>
      have hr : r < r' := EReal.coe_lt_coe_iff.mp hw
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith : r < (r + r') / 2))
        (hcoe ((r + r') / 2) (by linarith))

/-- Normalization invariance of `seqLiminf`: dividing by $M_0 > 0$ leaves the asymptotic root
liminf unchanged when $d \ge 1$. -/
theorem seqLiminf_eq_div_zero {d : ℕ} [NeZero d] {M : MultiIndex d → ℝ} (hM0 : 0 < M 0) :
    Filter.liminf (fun α : MultiIndex d ↦ (((M α / M 0) ^ ((α.degree : ℝ)⁻¹) : ℝ) : EReal))
      (atTopDegree d) = seqLiminf M := by
  let c : MultiIndex d → ℝ := fun α ↦ ((M 0) ^ ((α.degree : ℝ)⁻¹))⁻¹
  have hc : Tendsto c (atTopDegree d) (𝓝 1) := by
    have hinv : Tendsto (fun p : ℕ ↦ ((M 0) ^ ((p : ℝ)⁻¹))⁻¹) atTop (𝓝 1) := by
      have hpow : Tendsto (fun p : ℕ ↦ (M 0) ^ ((p : ℝ)⁻¹)) atTop (𝓝 (M 0 ^ (0 : ℝ))) :=
        Filter.Tendsto.rpow tendsto_const_nhds
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) (Or.inl hM0.ne')
      simpa using hpow.inv₀ (by positivity)
    exact hinv.comp Filter.tendsto_comap
  have hcinv : Tendsto (fun α ↦ (c α)⁻¹) (atTopDegree d) (𝓝 1) := by
    simpa using hc.inv₀ one_ne_zero
  have heq : (fun α : MultiIndex d ↦ (((M α / M 0) ^ ((α.degree : ℝ)⁻¹) : ℝ) : EReal)) =
      fun α ↦ ((c α * (M α) ^ ((α.degree : ℝ)⁻¹) : ℝ) : EReal) := by
    ext α; congr 1
    rw [div_rpow_of_pos (M α) hM0, div_eq_inv_mul]
  rw [heq, seqLiminf_def]
  refine le_antisymm ?_ (liminf_ereal_mul_le hc)
  refine (liminf_ereal_mul_le hcinv).trans_eq ?_
  congr 1; ext α; congr 1
  have hne : (M 0) ^ ((α.degree : ℝ)⁻¹) ≠ 0 := (Real.rpow_pos_of_pos hM0 _).ne'
  simp [c, hne]

/-- Exponential scaling $\mathbf{M}^c := (c^{|\alpha|} M_\alpha)_{\alpha \in \mathbb{N}_0^d}$ of a
multi-index sequence. -/
def scaleSeq {d : ℕ} (M : MultiIndex d → ℝ) (c : ℝ) (α : MultiIndex d) : ℝ :=
  c ^ α.degree * M α

theorem scaleSeq_def {d : ℕ} (M : MultiIndex d → ℝ) (c : ℝ) (α : MultiIndex d) :
    scaleSeq M c α = c ^ α.degree * M α := by rfl

@[simp, grind =]
theorem scaleSeq_zero {d : ℕ} (M : MultiIndex d → ℝ) (c : ℝ) : scaleSeq M c 0 = M 0 := by
  simp [scaleSeq]

/-- Exponential scaling $m^c := (c^p m_p)_{p \in \mathbb{N}}$ of a 1D sequence. -/
def scaleSeq1D (m : ℕ → ℝ) (c : ℝ) (p : ℕ) : ℝ := c ^ p * m p

theorem scaleSeq1D_def (m : ℕ → ℝ) (c : ℝ) (p : ℕ) : scaleSeq1D m c p = c ^ p * m p := by rfl

@[simp, grind =]
theorem scaleSeq1D_zero (m : ℕ → ℝ) (c : ℝ) : scaleSeq1D m c 0 = m 0 := by simp [scaleSeq1D]

/-- Compatibility of `isotropicLift` with exponential scaling. -/
theorem isotropicLift_scaleSeq1D {d : ℕ} (m : ℕ → ℝ) (c : ℝ) :
    isotropicLift (d := d) (scaleSeq1D m c) = scaleSeq (isotropicLift m) c := by
  ext α; rfl

/-- An anisotropic weight sequence is a strictly positive sequence $M : \mathbb{N}_0^d \to
\mathbb{R}$ satisfying $\lim_{|\alpha| \to \infty} M_\alpha^{1/|\alpha|} = +\infty$. -/
def IsWeightSeq {d : ℕ} (M : MultiIndex d → ℝ) : Prop :=
  IsPosSeq M ∧ Filter.Tendsto (fun α : MultiIndex d ↦ (M α) ^ ((α.degree : ℝ)⁻¹))
    (atTopDegree d) Filter.atTop

theorem isWeightSeq_def {d : ℕ} (M : MultiIndex d → ℝ) :
    IsWeightSeq M = (IsPosSeq M ∧ Filter.Tendsto
      (fun α : MultiIndex d ↦ (M α) ^ ((α.degree : ℝ)⁻¹)) (atTopDegree d) Filter.atTop) := by rfl

@[simp, grind =]
theorem isWeightSeq_iff {d : ℕ} {M : MultiIndex d → ℝ} :
    IsWeightSeq M ↔ IsPosSeq M ∧ Filter.Tendsto
      (fun α : MultiIndex d ↦ (M α) ^ ((α.degree : ℝ)⁻¹)) (atTopDegree d) Filter.atTop := Iff.rfl

/-- A one-dimensional weight sequence is a strictly positive sequence $m : \mathbb{N} \to
\mathbb{R}$ satisfying $\lim_{p \to \infty} m_p^{1/p} = +\infty$. -/
def IsWeightSeq1D (m : ℕ → ℝ) : Prop :=
  IsPosSeq1D m ∧ Filter.Tendsto (fun p : ℕ ↦ (m p) ^ ((p : ℝ)⁻¹)) Filter.atTop Filter.atTop

theorem isWeightSeq1D_def (m : ℕ → ℝ) :
    IsWeightSeq1D m = (IsPosSeq1D m ∧
      Filter.Tendsto (fun p : ℕ ↦ (m p) ^ ((p : ℝ)⁻¹)) Filter.atTop Filter.atTop) := by rfl

@[simp, grind =]
theorem isWeightSeq1D_iff {m : ℕ → ℝ} :
    IsWeightSeq1D m ↔ IsPosSeq1D m ∧
      Filter.Tendsto (fun p : ℕ ↦ (m p) ^ ((p : ℝ)⁻¹)) Filter.atTop Filter.atTop := Iff.rfl

private lemma tendsto_atTopDegree_comp_iff {d : ℕ} [NeZero d] {X : Type*} {f : ℕ → X}
    {l : Filter X} :
    Tendsto (fun α : MultiIndex d ↦ f α.degree) (atTopDegree d) l ↔ Tendsto f atTop l := by
  change Tendsto (f ∘ MultiIndex.degree)
    (Filter.comap MultiIndex.degree atTop) l ↔ Tendsto f atTop l
  exact Filter.tendsto_comap'_iff
    (Set.range_eq_univ.mpr (degree_surjective (d := d)) ▸ Filter.univ_mem)

/-- For $d \ge 1$, the isotropic lift of $m$ is a weight sequence iff $m$ is a 1D weight
sequence. -/
theorem isWeightSeq_isotropicLift_iff {d : ℕ} [NeZero d] {m : ℕ → ℝ} :
    IsWeightSeq (isotropicLift (d := d) m) ↔ IsWeightSeq1D m := by
  rw [isWeightSeq_iff, isWeightSeq1D_iff, isPosSeq_isotropicLift_iff]
  simp only [isotropicLift_apply]
  exact and_congr_right fun _ ↦
    tendsto_atTopDegree_comp_iff (d := d) (f := fun p ↦ m p ^ (p : ℝ)⁻¹)

/-- Scaling by $c > 0$ preserves `IsWeightSeq`. -/
theorem isWeightSeq_scaleSeq_iff {d : ℕ} {M : MultiIndex d → ℝ} {c : ℝ} (hc : 0 < c) :
    IsWeightSeq (scaleSeq M c) ↔ IsWeightSeq M := by
  have hpos : IsPosSeq (scaleSeq M c) ↔ IsPosSeq M :=
    forall_congr' fun α ↦ mul_pos_iff_of_pos_left (pow_pos hc α.degree)
  rw [isWeightSeq_iff, isWeightSeq_iff, hpos]
  refine and_congr_right fun hM ↦ ?_
  have hev : ∀ᶠ α : MultiIndex d in atTopDegree d,
      (scaleSeq M c α) ^ ((α.degree : ℝ)⁻¹) = c * (M α) ^ ((α.degree : ℝ)⁻¹) := by
    filter_upwards [Filter.preimage_mem_comap (Filter.eventually_ge_atTop 1)] with α hα
    have hα' : 1 ≤ α.degree := hα
    have hdeg : (α.degree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [scaleSeq, Real.mul_rpow (pow_nonneg hc.le _) (hM α).le, ← Real.rpow_natCast,
      ← Real.rpow_mul hc.le, mul_inv_cancel₀ hdeg, Real.rpow_one]
  rw [tendsto_congr' hev]
  exact ⟨fun h ↦ by simpa [inv_mul_cancel_left₀ hc.ne'] using h.const_mul_atTop (inv_pos.mpr hc),
    fun h ↦ h.const_mul_atTop hc⟩

/-- Scaling by $c > 0$ preserves `IsWeightSeq1D`. -/
theorem isWeightSeq1D_scaleSeq1D_iff {m : ℕ → ℝ} {c : ℝ} (hc : 0 < c) :
    IsWeightSeq1D (scaleSeq1D m c) ↔ IsWeightSeq1D m := by
  rw [← isWeightSeq_isotropicLift_iff (d := 1), ← isWeightSeq_isotropicLift_iff (d := 1),
    isotropicLift_scaleSeq1D, isWeightSeq_scaleSeq_iff hc]

/-! ### Growth Relations: `SeqLeGrowth`, `SeqEquiv`, `SeqLittleO` -/

/-- Exponential growth domination $M \preceq N$. -/
def SeqLeGrowth {d : ℕ} (M N : MultiIndex d → ℝ) : Prop :=
  ∃ C ≥ (1 : ℝ), ∀ α, M α ≤ C ^ (α.degree + 1) * N α
theorem seqLeGrowth_def {d : ℕ} (M N : MultiIndex d → ℝ) :
    SeqLeGrowth M N = (∃ C ≥ (1 : ℝ), ∀ α, M α ≤ C ^ (α.degree + 1) * N α) := by rfl
@[simp, grind =] theorem seqLeGrowth_iff {d : ℕ} {M N : MultiIndex d → ℝ} :
    SeqLeGrowth M N ↔ ∃ C ≥ (1 : ℝ), ∀ α, M α ≤ C ^ (α.degree + 1) * N α := Iff.rfl

/-- 1D exponential growth domination $m \preceq n$. -/
def SeqLeGrowth1D (m n : ℕ → ℝ) : Prop := ∃ C ≥ (1 : ℝ), ∀ p, m p ≤ C ^ (p + 1) * n p
theorem seqLeGrowth1D_def (m n : ℕ → ℝ) :
    SeqLeGrowth1D m n = (∃ C ≥ (1 : ℝ), ∀ p, m p ≤ C ^ (p + 1) * n p) := by rfl
@[simp, grind =] theorem seqLeGrowth1D_iff {m n : ℕ → ℝ} :
    SeqLeGrowth1D m n ↔ ∃ C ≥ (1 : ℝ), ∀ p, m p ≤ C ^ (p + 1) * n p := Iff.rfl

/-- Isotropic lift preserves `SeqLeGrowth` for $d \ge 1$. -/
theorem seqLeGrowth_isotropicLift_iff {d : ℕ} [NeZero d] {m n : ℕ → ℝ} :
    SeqLeGrowth (isotropicLift (d := d) m) (isotropicLift (d := d) n) ↔ SeqLeGrowth1D m n :=
  ⟨fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun p ↦ by simpa using h (Pi.single 0 p)⟩,
    fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun α ↦ h α.degree⟩⟩

/-- Root-quotient boundedness characterization of `SeqLeGrowth` for positive sequences. -/
theorem seqLeGrowth_iff_bddAbove {d : ℕ} {M N : MultiIndex d → ℝ} (hM : IsPosSeq M)
    (hN : IsPosSeq N) : SeqLeGrowth M N ↔ BddAbove
      ((fun α : MultiIndex d ↦ (M α / N α) ^ ((α.degree : ℝ)⁻¹)) '' {α | α ≠ 0}) := by
  refine ⟨fun ⟨C, hC, h⟩ ↦ ⟨C ^ 2, ?_⟩, fun ⟨B, hB⟩ ↦ ?_⟩
  · rintro _ ⟨α, hα, rfl⟩
    have hdeg : 1 ≤ α.degree := Nat.pos_of_ne_zero (mt MultiIndex.eq_zero_of_degree_eq_zero hα)
    have hdiv : M α / N α ≤ (C ^ 2) ^ α.degree := by
      rw [div_le_iff₀ (hN α), ← pow_mul]
      exact (h α).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (by omega)) (hN α).le)
    exact (Real.rpow_le_rpow (div_nonneg (hM α).le (hN α).le) hdiv (by positivity)).trans_eq
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one])
  · let C := max 1 (max B (M 0 / N 0))
    have hC1 : 1 ≤ C := le_max_left _ _
    refine ⟨C, hC1, fun α ↦ ?_⟩
    by_cases hα : α = 0
    · subst hα; simpa using (div_le_iff₀ (hN 0)).mp ((le_max_right _ _).trans (le_max_right _ _))
    · have hdeg : 1 ≤ α.degree := Nat.pos_of_ne_zero (mt MultiIndex.eq_zero_of_degree_eq_zero hα)
      have hroot : (M α / N α) ^ ((α.degree : ℝ)⁻¹) ≤ C :=
        (hB ⟨α, hα, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (div_nonneg (hM α).le (hN α).le) _) hroot (Nat.cast_nonneg α.degree)
      rw [← Real.rpow_mul (div_nonneg (hM α).le (hN α).le),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one, Real.rpow_natCast,
        div_le_iff₀ (hN α)] at hpow
      exact hpow.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 (by omega)) (hN α).le)

/-- 1D root-quotient boundedness characterization of `SeqLeGrowth1D`. -/
theorem seqLeGrowth1D_iff_bddAbove {m n : ℕ → ℝ} (hm : IsPosSeq1D m) (hn : IsPosSeq1D n) :
    SeqLeGrowth1D m n ↔ BddAbove ((fun p : ℕ ↦ (m p / n p) ^ ((p : ℝ)⁻¹)) '' {p | p ≠ 0}) := by
  rw [← seqLeGrowth_isotropicLift_iff (d := 1),
    seqLeGrowth_iff_bddAbove (isPosSeq_isotropicLift_iff.mpr hm)
      (isPosSeq_isotropicLift_iff.mpr hn)]
  suffices h : ((fun α : MultiIndex 1 ↦ (isotropicLift m α / isotropicLift n α) ^
        ((α.degree : ℝ)⁻¹)) '' {α | α ≠ 0}) =
      (fun p : ℕ ↦ (m p / n p) ^ ((p : ℝ)⁻¹)) '' {p | p ≠ 0} by rw [h]
  ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, isotropicLift_apply]
  exact ⟨fun ⟨α, hα, hx⟩ ↦ ⟨α.degree, mt MultiIndex.degree_eq_zero_iff.mp hα, hx⟩,
    fun ⟨p, hp, hx⟩ ↦ ⟨(Pi.single 0 p : MultiIndex 1), by simp [hp], by simpa using hx⟩⟩

/-- Mutual exponential growth equivalence $M \approx N$. -/
def SeqEquiv {d : ℕ} (M N : MultiIndex d → ℝ) : Prop := SeqLeGrowth M N ∧ SeqLeGrowth N M
theorem seqEquiv_def {d : ℕ} (M N : MultiIndex d → ℝ) :
    SeqEquiv M N = (SeqLeGrowth M N ∧ SeqLeGrowth N M) := by rfl
@[simp, grind =] theorem seqEquiv_iff {d : ℕ} {M N : MultiIndex d → ℝ} :
    SeqEquiv M N ↔ SeqLeGrowth M N ∧ SeqLeGrowth N M := Iff.rfl

/-- 1D mutual exponential growth equivalence $m \approx n$. -/
def SeqEquiv1D (m n : ℕ → ℝ) : Prop := SeqLeGrowth1D m n ∧ SeqLeGrowth1D n m
theorem seqEquiv1D_def (m n : ℕ → ℝ) :
    SeqEquiv1D m n = (SeqLeGrowth1D m n ∧ SeqLeGrowth1D n m) := by rfl
@[simp, grind =] theorem seqEquiv1D_iff {m n : ℕ → ℝ} :
    SeqEquiv1D m n ↔ SeqLeGrowth1D m n ∧ SeqLeGrowth1D n m := Iff.rfl

/-- Isotropic lift preserves `SeqEquiv` for $d \ge 1$. -/
theorem seqEquiv_isotropicLift_iff {d : ℕ} [NeZero d] {m n : ℕ → ℝ} :
    SeqEquiv (isotropicLift (d := d) m) (isotropicLift (d := d) n) ↔ SeqEquiv1D m n := by
  rw [seqEquiv_iff, seqEquiv1D_iff, seqLeGrowth_isotropicLift_iff, seqLeGrowth_isotropicLift_iff]

/-- Root-quotient infimum/supremum characterization of `SeqEquiv` when $d \ge 1$. -/
theorem seqEquiv_iff_sInf_pos_and_bddAbove {d : ℕ} [NeZero d] {M N : MultiIndex d → ℝ}
    (hM : IsPosSeq M) (hN : IsPosSeq N) : SeqEquiv M N ↔
      0 < sInf ((fun α : MultiIndex d ↦ (M α / N α) ^ ((α.degree : ℝ)⁻¹)) '' {α | α ≠ 0}) ∧
      sInf ((fun α : MultiIndex d ↦ (M α / N α) ^ ((α.degree : ℝ)⁻¹)) '' {α | α ≠ 0}) ≤
        sSup ((fun α : MultiIndex d ↦ (M α / N α) ^ ((α.degree : ℝ)⁻¹)) '' {α | α ≠ 0}) ∧
      BddAbove ((fun α : MultiIndex d ↦ (M α / N α) ^ ((α.degree : ℝ)⁻¹)) '' {α | α ≠ 0}) := by
  let S := (fun α : MultiIndex d ↦ (M α / N α) ^ ((α.degree : ℝ)⁻¹)) '' {α | α ≠ 0}
  have hSne : S.Nonempty := ⟨_, ⟨(Pi.single 0 1 : MultiIndex d), by simp, rfl⟩⟩
  have hSbdd0 : BddBelow S :=
    ⟨0, by rintro _ ⟨α, _, rfl⟩; exact Real.rpow_nonneg (div_nonneg (hM α).le (hN α).le) _⟩
  rw [seqEquiv_iff, seqLeGrowth_iff_bddAbove hM hN, seqLeGrowth_iff_bddAbove hN hM]
  refine ⟨fun ⟨hbM, B, hBN⟩ ↦ ?_, fun ⟨hpos, _, hbM⟩ ↦ ⟨hbM, (sInf S)⁻¹, ?_⟩⟩
  · have hBpos : 0 < max B 1 := by positivity
    have hlow : (max B 1)⁻¹ ≤ sInf S := le_csInf hSne fun x hx ↦ by
      rcases hx with ⟨α, hα, rfl⟩
      rw [inv_le_comm₀ hBpos (Real.rpow_pos_of_pos (div_pos (hM α) (hN α)) _),
        ← Real.inv_rpow (div_nonneg (hM α).le (hN α).le), inv_div]
      exact (hBN ⟨α, hα, rfl⟩).trans (le_max_left B 1)
    exact ⟨lt_of_lt_of_le (inv_pos.mpr hBpos) hlow,
      (csInf_le hSbdd0 hSne.some_mem).trans (le_csSup hbM hSne.some_mem), hbM⟩
  · rintro _ ⟨α, hα, rfl⟩
    dsimp only
    rw [show (N α / M α) ^ ((α.degree : ℝ)⁻¹) = ((M α / N α) ^ ((α.degree : ℝ)⁻¹))⁻¹ by
      rw [← Real.inv_rpow (div_nonneg (hM α).le (hN α).le), inv_div]]
    exact inv_anti₀ hpos (csInf_le hSbdd0 ⟨α, hα, rfl⟩)

/-- Exponential scaling $\mathbf{M}^c$ is equivalent to $\mathbf{M}$ for every $c > 0$. -/
theorem seqEquiv_scaleSeq {d : ℕ} {M : MultiIndex d → ℝ} {c : ℝ} (hc : 0 < c) (hM : IsPosSeq M) :
    SeqEquiv (scaleSeq M c) M := by
  refine ⟨⟨max c 1, le_max_right _ _, fun α ↦ ?_⟩, ⟨max c⁻¹ 1, le_max_right _ _, fun α ↦ ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le (le_max_left _ _) _) (hM α).le).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_right _ _) (by omega)) (hM α).le)
  · rw [show M α = (c⁻¹) ^ α.degree * scaleSeq M c α by
      rw [scaleSeq, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]]
    have hsc : 0 ≤ scaleSeq M c α := (mul_pos (pow_pos hc _) (hM α)).le
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _)
      hsc).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_right _ _) (by omega)) hsc)

/-- 1D exponential scaling $m^c$ is equivalent to $m$ for every $c > 0$. -/
theorem seqEquiv1D_scaleSeq1D {m : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hm : IsPosSeq1D m) :
    SeqEquiv1D (scaleSeq1D m c) m := by
  rw [← seqEquiv_isotropicLift_iff (d := 1), isotropicLift_scaleSeq1D]
  exact seqEquiv_scaleSeq hc (isPosSeq_isotropicLift_iff.mpr hm)

/-- Strong asymptotic domination $M \vartriangleleft N$. -/
def SeqLittleO {d : ℕ} (M N : MultiIndex d → ℝ) : Prop :=
  ∀ h > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ α, M α ≤ C * h ^ α.degree * N α
theorem seqLittleO_def {d : ℕ} (M N : MultiIndex d → ℝ) :
    SeqLittleO M N = (∀ h > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ α, M α ≤ C * h ^ α.degree * N α) := by rfl
@[simp, grind =] theorem seqLittleO_iff {d : ℕ} {M N : MultiIndex d → ℝ} :
    SeqLittleO M N ↔ ∀ h > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ α, M α ≤ C * h ^ α.degree * N α := Iff.rfl

/-- 1D strong asymptotic domination $m \vartriangleleft n$. -/
def SeqLittleO1D (m n : ℕ → ℝ) : Prop :=
  ∀ h > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ p, m p ≤ C * h ^ p * n p
theorem seqLittleO1D_def (m n : ℕ → ℝ) :
    SeqLittleO1D m n = (∀ h > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ p, m p ≤ C * h ^ p * n p) := by rfl
@[simp, grind =] theorem seqLittleO1D_iff {m n : ℕ → ℝ} :
    SeqLittleO1D m n ↔ ∀ h > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ p, m p ≤ C * h ^ p * n p := Iff.rfl

/-- Isotropic lift preserves `SeqLittleO` for $d \ge 1$. -/
theorem seqLittleO_isotropicLift_iff {d : ℕ} [NeZero d] {m n : ℕ → ℝ} :
    SeqLittleO (isotropicLift (d := d) m) (isotropicLift (d := d) n) ↔ SeqLittleO1D m n :=
  ⟨fun H h hh ↦ let ⟨C, hC, hb⟩ := H h hh; ⟨C, hC, fun p ↦ by simpa using hb (Pi.single 0 p)⟩,
    fun H h hh ↦ let ⟨C, hC, hb⟩ := H h hh; ⟨C, hC, fun α ↦ hb α.degree⟩⟩

/-- Root-quotient zero-limit characterization of `SeqLittleO` for positive sequences. -/
theorem seqLittleO_iff_tendsto {d : ℕ} {M N : MultiIndex d → ℝ} (hM : IsPosSeq M)
    (hN : IsPosSeq N) : SeqLittleO M N ↔
      Tendsto (fun α : MultiIndex d ↦ (M α / N α) ^ ((α.degree : ℝ)⁻¹)) (atTopDegree d) (𝓝 0) := by
  constructor
  · intro H; refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨C, hC, hb⟩ := H (ε / 2) (half_pos hε)
    have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
    have hClim : Tendsto (fun p : ℕ ↦ C ^ ((p : ℝ)⁻¹)) atTop (𝓝 1) := by
      simpa using Filter.Tendsto.rpow tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) (Or.inl hCpos.ne')
    have hevC : ∀ᶠ α : MultiIndex d in atTopDegree d, C ^ ((α.degree : ℝ)⁻¹) < 3 / 2 :=
      (hClim.comp Filter.tendsto_comap).eventually (gt_mem_nhds (by norm_num))
    filter_upwards [Filter.preimage_mem_comap (Filter.eventually_ge_atTop 1), hevC] with α hα hcα
    have hα' : 1 ≤ α.degree := hα
    have hdeg : (α.degree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (div_nonneg (hM α).le (hN α).le) _)]
    have hr := Real.rpow_le_rpow (div_nonneg (hM α).le (hN α).le)
      ((div_le_iff₀ (hN α)).mpr (hb α)) (by positivity : (0 : ℝ) ≤ (α.degree : ℝ)⁻¹)
    rw [Real.mul_rpow hCpos.le (pow_nonneg (half_pos hε).le _), ← Real.rpow_natCast,
      ← Real.rpow_mul (half_pos hε).le, mul_inv_cancel₀ hdeg, Real.rpow_one] at hr
    nlinarith
  · intro htend h hh
    have hev := htend.eventually (gt_mem_nhds hh)
    rw [atTopDegree, Filter.eventually_comap, Filter.eventually_atTop] at hev
    obtain ⟨K, hK⟩ := hev
    let SK := MultiIndex.iicFinset (fun _ : Fin d ↦ K)
    let C := max 1 (SK.sup' ⟨0, MultiIndex.zero_mem_iicFinset _⟩
      fun α ↦ M α / (h ^ α.degree * N α))
    refine ⟨C, le_max_left _ _, fun α ↦ ?_⟩
    by_cases hle : α.degree ≤ K
    · have hmem : α ∈ SK := MultiIndex.mem_iicFinset_iff.mpr fun i ↦
        (MultiIndex.apply_le_degree α i).trans hle
      have hsup : M α / (h ^ α.degree * N α) ≤ C :=
        (Finset.le_sup' (fun β ↦ M β / (h ^ β.degree * N β)) hmem).trans (le_max_right _ _)
      simpa [mul_assoc] using (div_le_iff₀ (mul_pos (pow_pos hh _) (hN α))).mp hsup
    · push Not at hle
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (hM α).le (hN α).le) _)
        (hK α.degree (by omega) α rfl).le (Nat.cast_nonneg α.degree)
      rw [← Real.rpow_mul (div_nonneg (hM α).le (hN α).le),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one, Real.rpow_natCast,
        div_le_iff₀ (hN α)] at hpow
      calc M α ≤ h ^ α.degree * N α := hpow
        _ ≤ C * (h ^ α.degree * N α) :=
          le_mul_of_one_le_left (mul_pos (pow_pos hh _) (hN α)).le (le_max_left _ _)
        _ = C * h ^ α.degree * N α := by ring

/-- 1D root-quotient zero-limit characterization of `SeqLittleO1D`. -/
theorem seqLittleO1D_iff_tendsto {m n : ℕ → ℝ} (hm : IsPosSeq1D m) (hn : IsPosSeq1D n) :
    SeqLittleO1D m n ↔ Tendsto (fun p : ℕ ↦ (m p / n p) ^ ((p : ℝ)⁻¹)) atTop (𝓝 0) := by
  rw [← seqLittleO_isotropicLift_iff (d := 1),
    seqLittleO_iff_tendsto (isPosSeq_isotropicLift_iff.mpr hm)
      (isPosSeq_isotropicLift_iff.mpr hn)]
  simpa only [isotropicLift_apply] using
    (tendsto_atTopDegree_comp_iff (d := 1) (f := fun p : ℕ ↦ (m p / n p) ^ ((p : ℝ)⁻¹))
      (l := 𝓝 0))

/-- Strong domination $M \vartriangleleft N$ implies $M \preceq N$ for positive $N$. -/
theorem SeqLittleO.seqLeGrowth {d : ℕ} {M N : MultiIndex d → ℝ} (h : SeqLittleO M N)
    (hN : IsPosSeq N) : SeqLeGrowth M N := by
  obtain ⟨C, hC, hb⟩ := h 1 zero_lt_one
  refine ⟨C, hC, fun α ↦ ?_⟩
  calc M α ≤ C * (1 : ℝ) ^ α.degree * N α := hb α
    _ = C * N α := by simp
    _ ≤ C ^ (α.degree + 1) * N α := mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_right₀ hC (Nat.le_add_left 1 α.degree)) (hN α).le

/-- 1D strong domination $m \vartriangleleft n$ implies $m \preceq n$ for positive $n$. -/
theorem SeqLittleO1D.seqLeGrowth1D {m n : ℕ → ℝ} (h : SeqLittleO1D m n) (hn : IsPosSeq1D n) :
    SeqLeGrowth1D m n :=
  seqLeGrowth_isotropicLift_iff (d := 1).mp
    ((seqLittleO_isotropicLift_iff.mpr h).seqLeGrowth (isPosSeq_isotropicLift_iff.mpr hn))

/-- Irreflexivity of `SeqLittleO` on positive sequences in dimension $d \ge 1$. -/
theorem not_seqLittleO_self {d : ℕ} [NeZero d] {M : MultiIndex d → ℝ} (hM : IsPosSeq M) :
    ¬ SeqLittleO M M := by
  intro h; obtain ⟨C, _, hb⟩ := h (1 / 2) (by norm_num)
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have h2 : 1 ≤ C * (1 / 2 : ℝ) ^ p :=
    le_of_mul_le_mul_right (by simpa using hb (Pi.single 0 p)) (hM (Pi.single 0 p))
  rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)] at h2
  linarith

/-- Irreflexivity of `SeqLittleO1D` on positive 1D sequences. -/
theorem not_seqLittleO1D_self {m : ℕ → ℝ} (hm : IsPosSeq1D m) : ¬ SeqLittleO1D m m :=
  mt (seqLittleO_isotropicLift_iff (d := 1).mpr)
    (not_seqLittleO_self (isPosSeq_isotropicLift_iff.mpr hm))

/-! ### Mixed Moderate Growth and Derivation Closedness -/

/-- Mixed moderate growth $(M, N)_{\mathrm{mg}}$. -/
def HasMixedModGrowth {d : ℕ} (M N : MultiIndex d → ℝ) : Prop :=
  ∃ C ≥ (1 : ℝ), ∀ α β, M (α + β) ≤ C ^ (α.degree + β.degree + 1) * N α * N β
theorem hasMixedModGrowth_def {d : ℕ} (M N : MultiIndex d → ℝ) :
    HasMixedModGrowth M N =
      (∃ C ≥ (1 : ℝ), ∀ α β, M (α + β) ≤ C ^ (α.degree + β.degree + 1) * N α * N β) := by rfl
@[simp, grind =] theorem hasMixedModGrowth_iff {d : ℕ} {M N : MultiIndex d → ℝ} :
    HasMixedModGrowth M N ↔
      ∃ C ≥ (1 : ℝ), ∀ α β, M (α + β) ≤ C ^ (α.degree + β.degree + 1) * N α * N β := Iff.rfl

/-- Moderate growth $(\mathrm{mg})$ of an anisotropic sequence $M$. -/
def HasModGrowth {d : ℕ} (M : MultiIndex d → ℝ) : Prop := HasMixedModGrowth M M
theorem hasModGrowth_def {d : ℕ} (M : MultiIndex d → ℝ) :
    HasModGrowth M = HasMixedModGrowth M M := by rfl
@[simp, grind =] theorem hasModGrowth_iff {d : ℕ} {M : MultiIndex d → ℝ} :
    HasModGrowth M ↔
      ∃ C ≥ (1 : ℝ), ∀ α β, M (α + β) ≤ C ^ (α.degree + β.degree + 1) * M α * M β := Iff.rfl

/-- Mixed derivation closedness $(M, N)_{\mathrm{dc}}$. -/
def HasMixedDerivClosed {d : ℕ} (M N : MultiIndex d → ℝ) : Prop :=
  ∃ C ≥ (1 : ℝ), ∀ (α : MultiIndex d) (j : Fin d),
    M (α + Pi.single j 1) ≤ C ^ (α.degree + 1) * N α
theorem hasMixedDerivClosed_def {d : ℕ} (M N : MultiIndex d → ℝ) :
    HasMixedDerivClosed M N = (∃ C ≥ (1 : ℝ), ∀ (α : MultiIndex d) (j : Fin d),
      M (α + Pi.single j 1) ≤ C ^ (α.degree + 1) * N α) := by rfl
@[simp, grind =] theorem hasMixedDerivClosed_iff {d : ℕ} {M N : MultiIndex d → ℝ} :
    HasMixedDerivClosed M N ↔ ∃ C ≥ (1 : ℝ), ∀ (α : MultiIndex d) (j : Fin d),
      M (α + Pi.single j 1) ≤ C ^ (α.degree + 1) * N α := Iff.rfl

/-- Derivation closedness $(\mathrm{dc})$ of an anisotropic sequence $M$. -/
def HasDerivClosed {d : ℕ} (M : MultiIndex d → ℝ) : Prop := HasMixedDerivClosed M M
theorem hasDerivClosed_def {d : ℕ} (M : MultiIndex d → ℝ) :
    HasDerivClosed M = HasMixedDerivClosed M M := by rfl
@[simp, grind =] theorem hasDerivClosed_iff {d : ℕ} {M : MultiIndex d → ℝ} :
    HasDerivClosed M ↔ ∃ C ≥ (1 : ℝ), ∀ (α : MultiIndex d) (j : Fin d),
      M (α + Pi.single j 1) ≤ C ^ (α.degree + 1) * M α := Iff.rfl

/-- 1D mixed moderate growth $(m, n)_{\mathrm{mg}}$. -/
def HasMixedModGrowth1D (m n : ℕ → ℝ) : Prop :=
  ∃ C ≥ (1 : ℝ), ∀ p q, m (p + q) ≤ C ^ (p + q + 1) * n p * n q
theorem hasMixedModGrowth1D_def (m n : ℕ → ℝ) :
    HasMixedModGrowth1D m n = (∃ C ≥ (1 : ℝ), ∀ p q, m (p + q) ≤ C ^ (p + q + 1) * n p * n q) := by
  rfl
@[simp, grind =] theorem hasMixedModGrowth1D_iff {m n : ℕ → ℝ} :
    HasMixedModGrowth1D m n ↔ ∃ C ≥ (1 : ℝ), ∀ p q, m (p + q) ≤ C ^ (p + q + 1) * n p * n q :=
  Iff.rfl

/-- 1D moderate growth $(\mathrm{mg})$. -/
def HasModGrowth1D (m : ℕ → ℝ) : Prop := HasMixedModGrowth1D m m
theorem hasModGrowth1D_def (m : ℕ → ℝ) : HasModGrowth1D m = HasMixedModGrowth1D m m := by rfl
@[simp, grind =] theorem hasModGrowth1D_iff {m : ℕ → ℝ} :
    HasModGrowth1D m ↔ ∃ C ≥ (1 : ℝ), ∀ p q, m (p + q) ≤ C ^ (p + q + 1) * m p * m q := Iff.rfl

/-- 1D mixed derivation closedness $(m, n)_{\mathrm{dc}}$. -/
def HasMixedDerivClosed1D (m n : ℕ → ℝ) : Prop :=
  ∃ C ≥ (1 : ℝ), ∀ p, m (p + 1) ≤ C ^ (p + 1) * n p
theorem hasMixedDerivClosed1D_def (m n : ℕ → ℝ) :
    HasMixedDerivClosed1D m n = (∃ C ≥ (1 : ℝ), ∀ p, m (p + 1) ≤ C ^ (p + 1) * n p) := by rfl
@[simp, grind =] theorem hasMixedDerivClosed1D_iff {m n : ℕ → ℝ} :
    HasMixedDerivClosed1D m n ↔ ∃ C ≥ (1 : ℝ), ∀ p, m (p + 1) ≤ C ^ (p + 1) * n p := Iff.rfl

/-- 1D derivation closedness $(\mathrm{dc})$. -/
def HasDerivClosed1D (m : ℕ → ℝ) : Prop := HasMixedDerivClosed1D m m
theorem hasDerivClosed1D_def (m : ℕ → ℝ) : HasDerivClosed1D m = HasMixedDerivClosed1D m m := by rfl
@[simp, grind =] theorem hasDerivClosed1D_iff {m : ℕ → ℝ} :
    HasDerivClosed1D m ↔ ∃ C ≥ (1 : ℝ), ∀ p, m (p + 1) ≤ C ^ (p + 1) * m p := Iff.rfl

/-- Isotropic lift preserves `HasMixedModGrowth` for $d \ge 1$. -/
theorem hasMixedModGrowth_isotropicLift_iff {d : ℕ} [NeZero d] {m n : ℕ → ℝ} :
    HasMixedModGrowth (isotropicLift (d := d) m) (isotropicLift (d := d) n) ↔
      HasMixedModGrowth1D m n :=
  ⟨fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun p q ↦ by
      simpa [← Pi.single_add] using h (Pi.single 0 p) (Pi.single 0 q)⟩,
    fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun α β ↦ by simpa using h α.degree β.degree⟩⟩

/-- Isotropic lift preserves `HasModGrowth` for $d \ge 1$. -/
theorem hasModGrowth_isotropicLift_iff {d : ℕ} [NeZero d] {m : ℕ → ℝ} :
    HasModGrowth (isotropicLift (d := d) m) ↔ HasModGrowth1D m :=
  hasMixedModGrowth_isotropicLift_iff

/-- Isotropic lift preserves `HasMixedDerivClosed` for $d \ge 1$. -/
theorem hasMixedDerivClosed_isotropicLift_iff {d : ℕ} [NeZero d] {m n : ℕ → ℝ} :
    HasMixedDerivClosed (isotropicLift (d := d) m) (isotropicLift (d := d) n) ↔
      HasMixedDerivClosed1D m n :=
  ⟨fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun p ↦ by simpa using h (Pi.single 0 p) 0⟩,
    fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun α _ ↦ by simpa using h α.degree⟩⟩

/-- Isotropic lift preserves `HasDerivClosed` for $d \ge 1$. -/
theorem hasDerivClosed_isotropicLift_iff {d : ℕ} [NeZero d] {m : ℕ → ℝ} :
    HasDerivClosed (isotropicLift (d := d) m) ↔ HasDerivClosed1D m :=
  hasMixedDerivClosed_isotropicLift_iff

/-- Mixed moderate growth $(M, N)_{\mathrm{mg}}$ implies mixed derivation closedness
$(M, N)_{\mathrm{dc}}$ for positive $N$. -/
theorem HasMixedModGrowth.hasMixedDerivClosed {d : ℕ} {M N : MultiIndex d → ℝ}
    (h : HasMixedModGrowth M N) (hN : IsPosSeq N) : HasMixedDerivClosed M N := by
  obtain ⟨C, hC, hb⟩ := h
  let K : ℝ := 1 + ∑ k : Fin d, N (Pi.single k 1)
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ (hN _).le)
  refine ⟨C ^ 2 * K, by nlinarith, fun α j ↦ ?_⟩
  have hj : N (Pi.single j 1) ≤ K ^ (α.degree + 1) := by
    calc N (Pi.single j 1)
        ≤ ∑ k : Fin d, N (Pi.single k 1 : MultiIndex d) :=
          Finset.single_le_sum (f := fun k : Fin d ↦ N (Pi.single k 1 : MultiIndex d))
            (fun k _ ↦ (hN _).le) (Finset.mem_univ j)
      _ ≤ K := le_add_of_nonneg_left zero_le_one
      _ = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ (α.degree + 1) := pow_le_pow_right₀ hK1 (Nat.le_add_left 1 α.degree)
  have hCpow : C ^ (α.degree + 1 + 1) ≤ (C ^ 2) ^ (α.degree + 1) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hC (by omega)
  let ej : MultiIndex d := Pi.single j 1
  calc M (α + ej)
      ≤ C ^ (α.degree + ej.degree + 1) * N α * N ej := hb α ej
    _ = C ^ (α.degree + 1 + 1) * N ej * N α := by
        rw [show ej.degree = 1 from MultiIndex.degree_single j 1]; ring
    _ ≤ (C ^ 2 * K) ^ (α.degree + 1) * N α := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hCpow hj (hN _).le (by positivity)) (hN α).le

/-- 1D mixed moderate growth implies 1D mixed derivation closedness for positive $n$. -/
theorem HasMixedModGrowth1D.hasMixedDerivClosed1D {m n : ℕ → ℝ} (h : HasMixedModGrowth1D m n)
    (hn : IsPosSeq1D n) : HasMixedDerivClosed1D m n :=
  hasMixedDerivClosed_isotropicLift_iff (d := 1).mp
    ((hasMixedModGrowth_isotropicLift_iff.mpr h).hasMixedDerivClosed
      (isPosSeq_isotropicLift_iff.mpr hn))

/-- Under $M_0 = 1$ and $N_0 = 1$, mixed moderate growth is equivalent to the bound with
$C^{|\alpha| + |\beta|}$. -/
theorem hasMixedModGrowth_iff_pow_add_of_zero_eq_one {d : ℕ} {M N : MultiIndex d → ℝ}
    (hM0 : M 0 = 1) (hN0 : N 0 = 1) (hN : IsPosSeq N) : HasMixedModGrowth M N ↔
      ∃ C ≥ (1 : ℝ), ∀ α β, M (α + β) ≤ C ^ (α.degree + β.degree) * N α * N β := by
  refine ⟨fun ⟨C, hC, hb⟩ ↦ ⟨C ^ 2, by nlinarith, fun α β ↦ ?_⟩,
    fun ⟨C, hC, hb⟩ ↦ ⟨C, hC, fun α β ↦ (hb α β).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (by omega)) (hN α).le) (hN β).le)⟩⟩
  rcases Nat.eq_zero_or_pos (α.degree + β.degree) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : α = 0 ∧ β = 0 :=
      ⟨MultiIndex.eq_zero_of_degree_eq_zero (by omega),
        MultiIndex.eq_zero_of_degree_eq_zero (by omega)⟩
    simp [hM0, hN0]
  · have hpow : C ^ (α.degree + β.degree + 1) ≤ (C ^ 2) ^ (α.degree + β.degree) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hC (by omega)
    exact (hb α β).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow (hN α).le) (hN β).le)

end WeightSequences

end Papers.arxiv_2607_28112

end
