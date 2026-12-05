module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawen Zhang, Jingming Zhu, "Quantitative
   decomposition and approximation for quasi-local operators", arXiv:2609.23004,
   https://arxiv.org/abs/2609.23004. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23004/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2609_23004.Basic
public import Papers.arxiv_2609_23004.Cheeger
public import Papers.arxiv_2609_23004.Expansion
public import Papers.arxiv_2609_23004.MarkovKernel
public import Papers.arxiv_2609_23004.Operators
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Markov Operators, Finite-Propagation Approximation, and Theorem 3.1

This module formalizes Section 4.2 and Theorem 3.1 of Jiawen Zhang and Jingming Zhu, *Quantitative
decomposition and approximation for quasi-local operators* (`arXiv:2609.23004`), under standard
Lean axioms.

## Main definitions and results

* `Papers.arxiv_2609_23004.approxStepL`, `Papers.arxiv_2609_23004.rankOneL`,
  `Papers.arxiv_2609_23004.approxStepK`, `Papers.arxiv_2609_23004.rankOneH`:
  the explicit parameter functions $L(\varepsilon)$, $K(\varepsilon, N)$, and
  $h(\varepsilon, R, N) = K(\varepsilon, N) L(\varepsilon) R$ with positivity, monotonicity, and
  decay bounds.
* `Papers.arxiv_2609_23004.activeIdx`, `Papers.arxiv_2609_23004.sigmaY`,
  `Papers.arxiv_2609_23004.PiY`, `Papers.arxiv_2609_23004.nuY`,
  `Papers.arxiv_2609_23004.markovKernelY`:
  the reversible Markov kernel $(\Pi_Y, \tilde{\mu}_Y)$ on $Y$, Lemma 4.5 (`sigmaY_bounds`),
  Equation (4.3) (`PiY_reversible`), and Lemma 4.6 (`hasCheegerLowerBound_markovKernelY`,
  `cheegerConst_markovKernelY_ge`).
* `Papers.arxiv_2609_23004.weightedEmbed`:
  the contractive embedding $J = U \circ I \circ V : \ell^2(Y; \mathbb{C}) \to
  \ell^2(X; \mathbb{C})$, Equation (4.5) (`weightedEmbed_comp_stationaryProj_comp_adjoint`),
  Equation (4.6) (`norm_markovApprox_sub_rankOneProj_indicator_le`), and projection perturbation.
* `Papers.arxiv_2609_23004.exists_finiteProp_approx_rankOneProj_complex` and
  `Papers.arxiv_2609_23004.exists_finiteProp_approx_rankOne_complex_thm`:
  full-support reduction and Theorem 3.1 for complex rank-one orthogonal projections.
-/

public section

open scoped ENNReal InnerProductSpace lp

namespace Papers.arxiv_2609_23004

universe u v

/-! ## Section 1: Explicit Parameter Functions $L$, $K$, and $h$ -/

section Parameters

/-- Integer step parameter $L(\varepsilon) = \lceil -\log(4\varepsilon^2) / \log(29/28) \rceil$
used in the boundary expansion iteration. -/
noncomputable def approxStepL (ε : ℝ) : ℕ :=
  Nat.ceil (-Real.log (4 * ε ^ 2) / Real.log (29 / 28))

lemma approxStepL_def (ε : ℝ) :
    approxStepL ε = Nat.ceil (-Real.log (4 * ε ^ 2) / Real.log (29 / 28)) := by rfl

/-- Real-valued scale function $L : (0, 1/10) \to (0, \infty)$. -/
noncomputable def rankOneL (ε : ℝ) : ℝ := (approxStepL ε : ℝ)

lemma rankOneL_def (ε : ℝ) : rankOneL ε = (approxStepL ε : ℝ) := by rfl

/-- Markov iteration count
$K(\varepsilon, N) = \lceil (64 N^4 / \varepsilon^4) \log(N^{3/2} / \varepsilon^2) \rceil$. -/
noncomputable def approxStepK (ε N : ℝ) : ℕ :=
  Nat.ceil ((64 * N ^ 4 / ε ^ 4) * Real.log (N ^ (3 / 2 : ℝ) / ε ^ 2))

lemma approxStepK_def (ε N : ℝ) :
    approxStepK ε N =
      Nat.ceil ((64 * N ^ 4 / ε ^ 4) * Real.log (N ^ (3 / 2 : ℝ) / ε ^ 2)) := by rfl

/-- Propagation bound function $h(\varepsilon, R, N) = K(\varepsilon, N) L(\varepsilon) R$. -/
noncomputable def rankOneH (ε R N : ℝ) : ℝ := (approxStepK ε N : ℝ) * rankOneL ε * R

lemma rankOneH_def (ε R N : ℝ) :
    rankOneH ε R N = (approxStepK ε N : ℝ) * rankOneL ε * R := by rfl

private theorem log_29_div_28_pos : 0 < Real.log (29 / 28 : ℝ) := Real.log_pos (by norm_num)

theorem approxStepL_pos {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 10)) : 0 < approxStepL ε := by
  rw [approxStepL_def]
  exact Nat.ceil_pos.mpr (div_pos (neg_pos.mpr
    (Real.log_neg (by nlinarith [hε.1]) (by nlinarith [hε.1, hε.2]))) log_29_div_28_pos)

theorem rankOneL_pos {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 10)) : 0 < rankOneL ε :=
  Nat.cast_pos.mpr (approxStepL_pos hε)

theorem rankOneL_antitoneOn : AntitoneOn rankOneL (Set.Ioo (0 : ℝ) (1 / 10)) := by
  intro ε₁ hε₁ ε₂ hε₂ h12
  rw [rankOneL_def, rankOneL_def]
  refine Nat.cast_le.mpr (Nat.ceil_mono (div_le_div_of_nonneg_right ?_ log_29_div_28_pos.le))
  exact neg_le_neg (Real.log_le_log (by nlinarith [hε₁.1]) (by nlinarith [hε₁.1, hε₂.1]))

theorem one_div_four_sq_le_pow_approxStepL {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 10)) :
    1 / (4 * ε ^ 2) ≤ (1 + 1 / 28 : ℝ) ^ approxStepL ε := by
  have h4pos : 0 < 4 * ε ^ 2 := by nlinarith [hε.1]
  rw [show (1 + 1 / 28 : ℝ) = 29 / 28 by norm_num]
  have hlog : Real.log (1 / (4 * ε ^ 2)) ≤ Real.log ((29 / 28 : ℝ) ^ approxStepL ε) := by
    rw [one_div, Real.log_inv, Real.log_pow]
    exact (div_le_iff₀ log_29_div_28_pos).mp (Nat.le_ceil _)
  exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog

theorem approxStepK_pos {ε N : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 10)) (hN : 1 ≤ N) :
    0 < approxStepK ε N := by
  rw [approxStepK_def]
  have hNpos : 0 < N := by linarith
  have hεpos : 0 < ε := hε.1
  refine Nat.ceil_pos.mpr (mul_pos (by positivity) (Real.log_pos ?_))
  exact (one_lt_div (sq_pos_of_pos hεpos)).mpr
    (lt_of_lt_of_le (by nlinarith [hε.1, hε.2]) (Real.one_le_rpow hN (by norm_num)))

theorem rankOneH_pos {ε R N : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 10))
    (hR : 0 < R) (hN : 1 ≤ N) : 0 < rankOneH ε R N := by
  rw [rankOneH_def]
  have hK : (0 : ℝ) < (approxStepK ε N : ℝ) := Nat.cast_pos.mpr (approxStepK_pos hε hN)
  have hL : 0 < rankOneL ε := rankOneL_pos hε
  positivity

theorem rankOneH_antitoneOn_eps {R N : ℝ} (hR : 0 < R) (hN : 1 ≤ N) :
    AntitoneOn (fun ε ↦ rankOneH ε R N) (Set.Ioo (0 : ℝ) (1 / 10)) := by
  intro ε₁ hε₁ ε₂ hε₂ h12
  dsimp only; rw [rankOneH_def, rankOneH_def]
  have hK : (approxStepK ε₂ N : ℝ) ≤ (approxStepK ε₁ N : ℝ) := by
    have hNpos : 0 < N := by linarith
    have hε₁_pos : 0 < ε₁ := hε₁.1
    have hε₂_pos : 0 < ε₂ := hε₂.1
    refine Nat.cast_le.mpr (Nat.ceil_mono (mul_le_mul ?_ ?_ ?_ (by positivity)))
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hε₁_pos.le h12 4)
    · exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_left₀ hε₁_pos.le h12 2))
    · exact Real.log_nonneg ((one_le_div (by positivity)).mpr
        ((by nlinarith [hε₂.1, hε₂.2] : ε₂ ^ 2 ≤ 1).trans (Real.one_le_rpow hN (by norm_num))))
  exact mul_le_mul_of_nonneg_right (mul_le_mul hK (rankOneL_antitoneOn hε₁ hε₂ h12)
    (rankOneL_pos hε₂).le (Nat.cast_nonneg _)) hR.le

theorem rankOneH_monotoneOn_growth {ε R : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 10)) (hR : 0 < R) :
    MonotoneOn (fun N ↦ rankOneH ε R N) (Set.Ici (1 : ℝ)) := by
  intro N₁ hN₁ N₂ hN₂ h12
  dsimp only; rw [rankOneH_def, rankOneH_def, mul_assoc, mul_assoc]
  have hK : (approxStepK ε N₁ : ℝ) ≤ (approxStepK ε N₂ : ℝ) := by
    have hN₁pos : 0 < N₁ := by linarith [Set.mem_Ici.mp hN₁]
    have hεpos : 0 < ε := hε.1
    refine Nat.cast_le.mpr (Nat.ceil_mono (mul_le_mul ?_ ?_ ?_ (by positivity)))
    · exact div_le_div_of_nonneg_right
        (by linarith [pow_le_pow_left₀ hN₁pos.le h12 4]) (by positivity)
    · exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow hN₁pos.le h12 (by norm_num)) (by positivity))
    · exact Real.log_nonneg ((one_le_div (by positivity)).mpr
        ((by nlinarith [hε.1, hε.2] : ε ^ 2 ≤ 1).trans
          (Real.one_le_rpow (Set.mem_Ici.mp hN₁) (by norm_num))))
  exact mul_le_mul_of_nonneg_right hK (mul_nonneg (rankOneL_pos hε).le hR.le)

theorem one_sub_pow_approxStepK_le {ε N : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 10)) (hN : 1 ≤ N) :
    (1 - ε ^ 4 / (64 * N ^ 4)) ^ approxStepK ε N ≤ ε ^ 2 / N ^ (3 / 2 : ℝ) := by
  have hεpos : 0 < ε := hε.1; have hNpos : 0 < N := by linarith
  let t : ℝ := ε ^ 4 / (64 * N ^ 4)
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 := (div_le_one (by positivity)).mpr (by
    linarith [pow_le_one₀ (n := 4) hεpos.le (by linarith [hε.2] : ε ≤ 1), one_le_pow₀ (n := 4) hN])
  have h1t : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hpow_le : (1 - t) ^ approxStepK ε N ≤ Real.exp (-(approxStepK ε N : ℝ) * t) :=
    (pow_le_pow_left₀ (sub_nonneg.mpr ht_le) h1t _).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring)
  have hkt : Real.log (N ^ (3 / 2 : ℝ) / ε ^ 2) ≤ (approxStepK ε N : ℝ) * t := by
    have hcancel : (64 * N ^ 4 / ε ^ 4) * t = 1 := by dsimp only [t]; field_simp
    have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil
      ((64 * N ^ 4 / ε ^ 4) * Real.log (N ^ (3 / 2 : ℝ) / ε ^ 2))) ht_pos.le
    rw [mul_right_comm, hcancel, one_mul] at h1; exact h1
  have hneg : -(approxStepK ε N : ℝ) * t ≤ Real.log (ε ^ 2 / N ^ (3 / 2 : ℝ)) := by
    rw [show Real.log (ε ^ 2 / N ^ (3 / 2 : ℝ)) = -Real.log (N ^ (3 / 2 : ℝ) / ε ^ 2) by
      rw [← Real.log_inv, inv_div]]; linarith
  exact hpow_le.trans ((Real.exp_le_exp.mpr hneg).trans_eq (Real.exp_log (by positivity)))

end Parameters

/-! ## Section 2: Weighted Subtype Embeddings into $\ell^2(X; \mathbb{C})$ -/

section SubtypeEmbed

variable {X : Type u}

private theorem norm_conj_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →L[ℂ] F} (hJ : ‖J‖ ≤ 1) (A : E →L[ℂ] E) :
    ‖J.comp (A.comp J.adjoint)‖ ≤ ‖A‖ := by
  have hJadj : ‖J.adjoint‖ ≤ 1 := by rw [ContinuousLinearMap.adjoint.norm_map]; exact hJ
  calc
    ‖J.comp (A.comp J.adjoint)‖ ≤ ‖J‖ * ‖A.comp J.adjoint‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖A‖ * ‖J.adjoint‖) :=
        mul_le_mul hJ (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖A‖ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJadj (norm_nonneg _)) zero_le_one
    _ = ‖A‖ := by ring

private noncomputable def subtypeWeightedRaw (S : Set X) (w : S → ℂ) (g : Ell2 S ℂ) (x : X) : ℂ :=
  by classical exact if hx : x ∈ S then w ⟨x, hx⟩ * g ⟨x, hx⟩ else 0

private noncomputable def extendNormSq (S : Set X) (g : Ell2 S ℂ) (x : X) : ℝ :=
  by classical exact if hx : x ∈ S then ‖g ⟨x, hx⟩‖ ^ 2 else 0

private theorem summable_extendNormSq (S : Set X) (g : Ell2 S ℂ) :
    Summable (extendNormSq S g) := by
  classical
  have hind : extendNormSq S g = Set.indicator S (extendNormSq S g) := by
    ext x; by_cases hx : x ∈ S <;> simp [extendNormSq, hx]
  rw [hind, ← summable_subtype_iff_indicator]
  have heq : extendNormSq S g ∘ Subtype.val = fun y : S ↦ ‖g y‖ ^ 2 := by
    ext y; simp [extendNormSq, y.2]
  rw [heq]; exact ell2_summable_norm_sq g

private theorem tsum_extendNormSq (S : Set X) (g : Ell2 S ℂ) :
    (∑' x : X, extendNormSq S g x) = ‖g‖ ^ 2 := by
  classical
  have hind : extendNormSq S g = Set.indicator S (extendNormSq S g) := by
    ext x; by_cases hx : x ∈ S <;> simp [extendNormSq, hx]
  rw [hind, ← tsum_subtype S]
  have heq : (fun y : S ↦ extendNormSq S g y.1) = fun y : S ↦ ‖g y‖ ^ 2 := by
    ext y; simp [extendNormSq, y.2]
  rw [heq, ell2_norm_sq_eq_tsum]

private theorem subtypeWeightedRaw_norm_sq_le (S : Set X) (w : S → ℂ)
    (hw : ∀ y : S, ‖w y‖ ≤ 1) (g : Ell2 S ℂ) (x : X) :
    ‖subtypeWeightedRaw S w g x‖ ^ 2 ≤ extendNormSq S g x := by
  classical
  by_cases hx : x ∈ S
  · simp only [subtypeWeightedRaw, extendNormSq, hx, ↓reduceDIte, norm_mul, mul_pow]
    have h1 : ‖w ⟨x, hx⟩‖ ^ 2 ≤ 1 := by
      have := hw ⟨x, hx⟩; nlinarith [norm_nonneg (w ⟨x, hx⟩)]
    nlinarith [sq_nonneg ‖g ⟨x, hx⟩‖]
  · simp [subtypeWeightedRaw, extendNormSq, hx]

private theorem subtypeWeightedRaw_memℓp (S : Set X) (w : S → ℂ)
    (hw : ∀ y : S, ‖w y‖ ≤ 1) (g : Ell2 S ℂ) : Memℓp (subtypeWeightedRaw S w g) 2 :=
  (memℓp_gen_iff (p := 2) (by norm_num)).mpr <| by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (summable_extendNormSq S g).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) (subtypeWeightedRaw_norm_sq_le S w hw g)

private noncomputable def subtypeWeightedEmbed (S : Set X) (w : S → ℂ)
    (hw : ∀ y : S, ‖w y‖ ≤ 1) : Ell2 S ℂ →L[ℂ] Ell2 X ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨subtypeWeightedRaw S w g, subtypeWeightedRaw_memℓp S w hw g⟩
      map_add' := fun f g ↦ by
        classical
        ext x
        change (if h : x ∈ S then w ⟨x, h⟩ * (f ⟨x, h⟩ + g ⟨x, h⟩) else 0) =
          (if h : x ∈ S then w ⟨x, h⟩ * f ⟨x, h⟩ else 0) +
            (if h : x ∈ S then w ⟨x, h⟩ * g ⟨x, h⟩ else 0)
        by_cases hx : x ∈ S <;> simp [hx, mul_add]
      map_smul' := fun c f ↦ by
        classical
        ext x
        change (if h : x ∈ S then w ⟨x, h⟩ * (c * f ⟨x, h⟩) else 0) =
          c * (if h : x ∈ S then w ⟨x, h⟩ * f ⟨x, h⟩ else 0)
        by_cases hx : x ∈ S <;> simp [hx, mul_left_comm] }
    1
    (fun g ↦ by
      rw [one_mul]
      let v : Ell2 X ℂ := ⟨subtypeWeightedRaw S w g, subtypeWeightedRaw_memℓp S w hw g⟩
      have hsq : ‖v‖ ^ 2 ≤ ‖g‖ ^ 2 := by
        rw [ell2_norm_sq_eq_tsum, ← tsum_extendNormSq S g]
        exact (ell2_summable_norm_sq v).tsum_le_tsum
          (subtypeWeightedRaw_norm_sq_le S w hw g) (summable_extendNormSq S g)
      exact le_of_sq_le_sq hsq (norm_nonneg g))

private theorem subtypeWeightedEmbed_apply_of_mem {S : Set X} {w : S → ℂ}
    {hw : ∀ y : S, ‖w y‖ ≤ 1} (g : Ell2 S ℂ) {x : X} (hx : x ∈ S) :
    subtypeWeightedEmbed S w hw g x = w ⟨x, hx⟩ * g ⟨x, hx⟩ := by
  classical
  change (if h : x ∈ S then w ⟨x, h⟩ * g ⟨x, h⟩ else 0) = _
  simp [hx]

private theorem subtypeWeightedEmbed_apply_of_notMem {S : Set X} {w : S → ℂ}
    {hw : ∀ y : S, ‖w y‖ ≤ 1} (g : Ell2 S ℂ) {x : X} (hx : x ∉ S) :
    subtypeWeightedEmbed S w hw g x = 0 := by
  classical
  change (if h : x ∈ S then w ⟨x, h⟩ * g ⟨x, h⟩ else 0) = 0
  simp [hx]

private theorem norm_subtypeWeightedEmbed_le_one (S : Set X) (w : S → ℂ)
    (hw : ∀ y : S, ‖w y‖ ≤ 1) : ‖subtypeWeightedEmbed S w hw‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem subtypeWeightedEmbed_adjoint_apply (S : Set X) (w : S → ℂ)
    (hw : ∀ y : S, ‖w y‖ ≤ 1) (f : Ell2 X ℂ) (y : S) :
    (subtypeWeightedEmbed S w hw).adjoint f y = star (w y) * f y.1 := by
  have hdt : subtypeWeightedEmbed S w hw (deltaTensor y (1 : ℂ)) = deltaTensor y.1 (w y) := by
    ext x
    by_cases hxy : x = y.1
    · subst hxy; rw [subtypeWeightedEmbed_apply_of_mem _ y.2, Subtype.eta, deltaTensor_apply_self,
        deltaTensor_apply_self, mul_one]
    · rw [deltaTensor_apply_ne hxy]
      by_cases hx : x ∈ S
      · rw [subtypeWeightedEmbed_apply_of_mem _ hx,
          deltaTensor_apply_ne (fun h ↦ hxy (congrArg Subtype.val h)), mul_zero]
      · exact subtypeWeightedEmbed_apply_of_notMem _ hx
  have h1 : (subtypeWeightedEmbed S w hw).adjoint f y =
      ⟪deltaTensor y (1 : ℂ), (subtypeWeightedEmbed S w hw).adjoint f⟫_ℂ := by
    rw [inner_deltaTensor_left]; simp
  rw [h1, ContinuousLinearMap.adjoint_inner_right, hdt, inner_deltaTensor_left]; simp [mul_comm]

private theorem hasPropagationLE_subtypeWeightedEmbed_conj [PseudoMetricSpace X]
    (S : Set X) (w : S → ℂ) (hw : ∀ y : S, ‖w y‖ ≤ 1)
    {r : ℝ} {T : Ell2 S ℂ →L[ℂ] Ell2 S ℂ} (hT : HasPropagationLE r T) :
    HasPropagationLE r
      ((subtypeWeightedEmbed S w hw).comp (T.comp (subtypeWeightedEmbed S w hw).adjoint)) := by
  rw [hasPropagationLE_iff] at hT ⊢
  refine ⟨hT.1, fun x y hxy ↦ ContinuousLinearMap.ext fun ξ ↦ ?_⟩
  rw [matrixEntry_apply]; simp only [ContinuousLinearMap.comp_apply, zero_apply]
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · have hadj : (subtypeWeightedEmbed S w hw).adjoint (deltaTensor y ξ) =
          deltaTensor (⟨y, hy⟩ : S) (star (w ⟨y, hy⟩) * ξ) := by
        ext z; rw [subtypeWeightedEmbed_adjoint_apply]
        by_cases hzy : z = ⟨y, hy⟩
        · subst hzy; rw [deltaTensor_apply_self, deltaTensor_apply_self]
        · rw [deltaTensor_apply_ne (fun h ↦ hzy (Subtype.ext h)), deltaTensor_apply_ne hzy,
            mul_zero]
      rw [subtypeWeightedEmbed_apply_of_mem _ hx, hadj]
      have hval : T (deltaTensor (⟨y, hy⟩ : S) (star (w ⟨y, hy⟩) * ξ)) ⟨x, hx⟩ = 0 := by
        rw [← matrixEntry_apply, hT.2 ⟨x, hx⟩ ⟨y, hy⟩ hxy]; simp
      rw [hval, mul_zero]
    · have hadj : (subtypeWeightedEmbed S w hw).adjoint (deltaTensor y ξ) = 0 := by
        ext z; have hne : z.1 ≠ y := fun h ↦ hy (by rw [← h]; exact z.2)
        rw [subtypeWeightedEmbed_adjoint_apply, deltaTensor_apply_ne hne, mul_zero]; rfl
      rw [hadj, map_zero, map_zero]; rfl
  · exact subtypeWeightedEmbed_apply_of_notMem _ hx

private theorem muSet_image_eq_tsum_indicator (u : Ell2 X ℂ) (Y : Set X) (B : Set Y) :
    muSet u (Subtype.val '' B) = ∑' y : Y, Set.indicator B (fun z : Y ↦ muPt u z.1) y := by
  classical
  rw [muSet_eq_tsum u (Subtype.val '' B)]
  have hind : (fun x : X ↦ if x ∈ Subtype.val '' B then muPt u x else 0) =
      Set.indicator Y (fun x : X ↦ if x ∈ Subtype.val '' B then muPt u x else 0) := by
    ext x; by_cases hx : x ∈ Y
    · simp [hx]
    · have hnot : x ∉ Subtype.val '' B := by rintro ⟨y, -, rfl⟩; exact hx y.2
      simp [hx, hnot]
  rw [hind, ← tsum_subtype Y]
  refine tsum_congr fun y ↦ ?_
  have hmem : y.1 ∈ Subtype.val '' B ↔ y ∈ B :=
    ⟨fun ⟨z, hz, hzy⟩ ↦ Subtype.ext hzy ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
  by_cases hy : y ∈ B <;> simp [hy, hmem]

end SubtypeEmbed

/-! ## Section 3: Markov Kernel on the Expansion Domain $Y$ (Section 4.2, Lemmas 4.5–4.6) -/

section MarkovOnY

variable {X : Type u} [PseudoMetricSpace X]

/-- Active index set $K_{Y, x} = \{i \in \mathrm{Fin}\, N : x \in D_i \text{ and }
\tau_i(x) \in Y\}$ for a symmetric partial translation cover and subset $Y \subseteq X$. -/
noncomputable def activeIdx {r : ℝ} {N : ℕ}
    (cover : SymmetricPartialTranslationCover X r N) (Y : Set X) (x : X) : Finset (Fin N) :=
  by classical exact Finset.univ.filter (fun i : Fin N ↦ x ∈ cover.dom i ∧ cover.tau i x ∈ Y)

lemma activeIdx_def {r : ℝ} {N : ℕ}
    (cover : SymmetricPartialTranslationCover X r N) (Y : Set X) (x : X)
    [DecidablePred (fun i : Fin N ↦ x ∈ cover.dom i ∧ cover.tau i x ∈ Y)] :
    activeIdx cover Y x =
      Finset.univ.filter (fun i : Fin N ↦ x ∈ cover.dom i ∧ cover.tau i x ∈ Y) := by
  classical ext i; simp [activeIdx]

@[simp]
theorem mem_activeIdx_iff {r : ℝ} {N : ℕ}
    (cover : SymmetricPartialTranslationCover X r N) (Y : Set X) (x : X) (i : Fin N) :
    i ∈ activeIdx cover Y x ↔ x ∈ cover.dom i ∧ cover.tau i x ∈ Y := by
  classical simp [activeIdx]

/-- Normalizing weight $\sigma_Y(x) = \sum_{i \in K_{Y, x}} \mathfrak{R}_i(x)^{1/2}$. -/
noncomputable def sigmaY {r : ℝ} {N : ℕ} (u : Ell2 X ℂ)
    (cover : SymmetricPartialTranslationCover X r N) (Y : Set X) (x : Y) : ℝ :=
  ∑ i ∈ activeIdx cover Y x.1, Real.sqrt (cover.ratio u i x.1)

lemma sigmaY_def {r : ℝ} {N : ℕ} (u : Ell2 X ℂ)
    (cover : SymmetricPartialTranslationCover X r N) (Y : Set X) (x : Y) :
    sigmaY u cover Y x = ∑ i ∈ activeIdx cover Y x.1, Real.sqrt (cover.ratio u i x.1) := by rfl

/-- Normalized Markov transition kernel $\Pi_Y(x, y)$ on $Y$. -/
noncomputable def PiY {r : ℝ} {N : ℕ} (u : Ell2 X ℂ)
    (cover : SymmetricPartialTranslationCover X r N) (Y : Set X) (x y : Y) : ℝ :=
  by classical
  exact (1 / sigmaY u cover Y x) *
    ∑ i ∈ activeIdx cover Y x.1,
      if cover.tau i x.1 = y.1 then Real.sqrt (cover.ratio u i x.1) else 0

lemma PiY_def {r : ℝ} {N : ℕ} (u : Ell2 X ℂ)
    (cover : SymmetricPartialTranslationCover X r N) (Y : Set X) (x y : Y) [DecidableEq X] :
    PiY u cover Y x y =
      (1 / sigmaY u cover Y x) *
        ∑ i ∈ activeIdx cover Y x.1,
          if cover.tau i x.1 = y.1 then Real.sqrt (cover.ratio u i x.1) else 0 := by
  classical
  simp only [PiY]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : cover.tau i x.1 = y.1 <;> simp [h]

/-- Reversing measure $\tilde{\mu}_Y(x) = \sigma_Y(x) \mu(x)$ on $Y$. -/
noncomputable def nuY {r : ℝ} {N : ℕ} (u : Ell2 X ℂ)
    (cover : SymmetricPartialTranslationCover X r N) (Y : Set X) (x : Y) : ℝ :=
  sigmaY u cover Y x * muPt u x.1

lemma nuY_def {r : ℝ} {N : ℕ} (u : Ell2 X ℂ)
    (cover : SymmetricPartialTranslationCover X r N) (Y : Set X) (x : Y) :
    nuY u cover Y x = sigmaY u cover Y x * muPt u x.1 := by rfl

private theorem PiY_eq_zero_of_forall_ne {r : ℝ} {N : ℕ} (u : Ell2 X ℂ)
    (cover : SymmetricPartialTranslationCover X r N) (Y : Set X) {x y : Y}
    (hne : ∀ i ∈ activeIdx cover Y x.1, cover.tau i x.1 ≠ y.1) : PiY u cover Y x y = 0 := by
  classical
  rw [PiY_def, Finset.sum_eq_zero fun i hi ↦ by simp [hne i hi], mul_zero]

theorem PiY_eq_zero_of_dist_gt {r : ℝ} {N : ℕ} (u : Ell2 X ℂ)
    (cover : SymmetricPartialTranslationCover X r N) (Y : Set X)
    {x y : Y} (hxy : r < dist x y) : PiY u cover Y x y = 0 :=
  PiY_eq_zero_of_forall_ne u cover Y fun i hi hEq ↦ by
    have hle : dist x y ≤ r := by
      change dist x.1 y.1 ≤ r; rw [← hEq]
      exact cover.dist_tau_le ((mem_activeIdx_iff cover Y x.1 i).mp hi).1
    linarith

private theorem PiY_eq_zero_of_notMem_image {r : ℝ} {N : ℕ} (u : Ell2 X ℂ)
    (cover : SymmetricPartialTranslationCover X r N) (Y : Set X) (x : Y) :
    let S : Finset Y := by
      classical
      exact (activeIdx cover Y x.1).attach.image fun i ↦
        ⟨cover.tau i.1 x.1, ((mem_activeIdx_iff cover Y x.1 i.1).mp i.2).2⟩
    ∀ y : Y, y ∉ S → PiY u cover Y x y = 0 := by
  classical
  intro S y hyS
  exact PiY_eq_zero_of_forall_ne u cover Y fun i hi hEq ↦ hyS <|
    Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, Subtype.ext hEq⟩

section KernelData

variable {r : ℝ} (hr : 0 ≤ r) {N : ℕ} (hN : 0 < N)
variable {u : Ell2 X ℂ} (hsupp : ∀ x : X, u x ≠ 0)
variable (cover : SymmetricPartialTranslationCover X r N) {Y : Set X} {ε : ℝ} (hε : 0 < ε)
variable (hY_ratio : ∀ (i : Fin N) (x : X), x ∈ cover.dom i → x ∈ Y → cover.tau i x ∈ Y →
  ε ^ 2 / (N : ℝ) ≤ cover.ratio u i x ∧ cover.ratio u i x ≤ (N : ℝ) / ε ^ 2)

include hr hN hsupp hε hY_ratio

/-- **Lemma 4.5** (`lem:app sigma geq 1`, `Quantitative_decomposition.tex`, lines 739–749):
for every $x \in Y$, $1 \le \sigma_Y(x) \le N^{3/2} / \varepsilon$. -/
theorem sigmaY_bounds (x : Y) :
    1 ≤ sigmaY u cover Y x ∧ sigmaY u cover Y x ≤ (N : ℝ) ^ (3 / 2 : ℝ) / ε := by
  constructor
  · have hdiag : (x.1, x.1) ∈ ⋃ i : Fin N, cover.K i := by rw [cover.cover]; simp [hr]
    rcases Set.mem_iUnion.mp hdiag with ⟨i₀, hi₀⟩
    have hdom : x.1 ∈ cover.dom i₀ := cover.mem_dom_iff.mpr ⟨x.1, hi₀⟩
    have htau : cover.tau i₀ x.1 = x.1 := cover.tau_eq_of_mem_K hi₀
    have hmem : i₀ ∈ activeIdx cover Y x.1 :=
      (mem_activeIdx_iff cover Y x.1 i₀).mpr ⟨hdom, by rw [htau]; exact x.2⟩
    have hratio : cover.ratio u i₀ x.1 = 1 := by
      rw [cover.ratio_def, htau]
      exact div_self ((muPt_pos_iff u x.1).mpr (hsupp x.1)).ne'
    rw [sigmaY_def]
    calc
      (1 : ℝ) = Real.sqrt (cover.ratio u i₀ x.1) := by rw [hratio, Real.sqrt_one]
      _ ≤ ∑ i ∈ activeIdx cover Y x.1, Real.sqrt (cover.ratio u i x.1) :=
        Finset.single_le_sum (f := fun i ↦ Real.sqrt (cover.ratio u i x.1))
          (fun _ _ ↦ Real.sqrt_nonneg _) hmem
  · rw [sigmaY_def]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hterm : ∀ i ∈ activeIdx cover Y x.1,
        Real.sqrt (cover.ratio u i x.1) ≤ Real.sqrt (N : ℝ) / ε := fun i hi ↦ by
      rcases (mem_activeIdx_iff cover Y x.1 i).mp hi with ⟨hdom, htauY⟩
      exact (Real.sqrt_le_sqrt (hY_ratio i x.1 hdom x.2 htauY).2).trans_eq
        (by rw [Real.sqrt_div hNpos.le, Real.sqrt_sq hε.le])
    calc
      ∑ i ∈ activeIdx cover Y x.1, Real.sqrt (cover.ratio u i x.1)
          ≤ ((activeIdx cover Y x.1).card : ℝ) * (Real.sqrt (N : ℝ) / ε) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
      _ ≤ (N : ℝ) * (Real.sqrt (N : ℝ) / ε) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (by simpa [Fintype.card_fin] using
              Finset.card_le_univ (activeIdx cover Y x.1) : (activeIdx cover Y x.1).card ≤ N)
      _ = (N : ℝ) ^ (3 / 2 : ℝ) / ε := by
            rw [mul_div_assoc', Real.sqrt_eq_rpow]
            rw [show (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) by
              rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hNpos, Real.rpow_one]]

private theorem PiY_mul_nuY_eq_sum (x y : Y) :
    PiY u cover Y x y * nuY u cover Y x =
      by classical exact ∑ i : Fin N,
        if (x.1, y.1) ∈ cover.K i then Real.sqrt (muPt u x.1 * muPt u y.1) else 0 := by
  classical
  have hsig_ne : sigmaY u cover Y x ≠ 0 := by
    linarith [(sigmaY_bounds hr hN hsupp cover hε hY_ratio x).1]
  have hmu_pos : 0 < muPt u x.1 := (muPt_pos_iff u x.1).mpr (hsupp x.1)
  rw [PiY_def, nuY_def]
  have hcancel :
      (1 / sigmaY u cover Y x) * (∑ i ∈ activeIdx cover Y x.1,
          if cover.tau i x.1 = y.1 then Real.sqrt (cover.ratio u i x.1) else 0) *
        (sigmaY u cover Y x * muPt u x.1) = ∑ i ∈ activeIdx cover Y x.1,
          (if cover.tau i x.1 = y.1 then Real.sqrt (cover.ratio u i x.1) else 0) * muPt u x.1 := by
    rw [← Finset.sum_mul]; field_simp [hsig_ne]
  rw [hcancel, activeIdx_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hmem : (x.1, y.1) ∈ cover.K i
  · have hdom : x.1 ∈ cover.dom i := cover.mem_dom_iff.mpr ⟨y.1, hmem⟩
    have htau : cover.tau i x.1 = y.1 := cover.tau_eq_of_mem_K hmem
    simp only [hmem, ↓reduceIte, hdom, htau, y.2, and_self]
    rw [cover.ratio_def, htau, Real.sqrt_div (muPt_nonneg u y.1)]
    have hmul : Real.sqrt (muPt u y.1) / Real.sqrt (muPt u x.1) * muPt u x.1 =
        Real.sqrt (muPt u x.1) * Real.sqrt (muPt u y.1) := by
      rw [div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hmu_pos).ne']
      nth_rw 1 [← Real.mul_self_sqrt hmu_pos.le]; ring
    rw [hmul, ← Real.sqrt_mul hmu_pos.le]
  · have hnot : ¬((x.1 ∈ cover.dom i ∧ cover.tau i x.1 ∈ Y) ∧ cover.tau i x.1 = y.1) :=
      fun ⟨⟨hdom, _⟩, htau⟩ ↦ hmem (cover.mem_K_iff_dom_tau.mpr ⟨hdom, htau⟩)
    by_cases h1 : x.1 ∈ cover.dom i ∧ cover.tau i x.1 ∈ Y
    · have h2 : cover.tau i x.1 ≠ y.1 := fun h ↦ hnot ⟨h1, h⟩
      simp only [hmem, ↓reduceIte, h1, h2, zero_mul, ite_self]
    · simp only [hmem, ↓reduceIte, h1]

/-- **Equation (4.3)** (`EQ:app reversible`, `Quantitative_decomposition.tex`, line 761):
the Markov kernel $\Pi_Y$ is reversible with respect to $\tilde{\mu}_Y$. -/
theorem PiY_reversible (x y : Y) :
    PiY u cover Y x y * nuY u cover Y x = PiY u cover Y y x * nuY u cover Y y := by
  classical
  rw [PiY_mul_nuY_eq_sum hr hN hsupp cover hε hY_ratio x y,
    PiY_mul_nuY_eq_sum hr hN hsupp cover hε hY_ratio y x]
  refine Finset.sum_equiv ⟨cover.inv, cover.inv, cover.inv_inv, cover.inv_inv⟩
    (fun _ ↦ by simp) fun i _ ↦ ?_
  have hiff : (x.1, y.1) ∈ cover.K i ↔ (y.1, x.1) ∈ cover.K (cover.inv i) := by
    rw [cover.K_inv, mem_relInv_iff]
  change (if (x.1, y.1) ∈ cover.K i then Real.sqrt (muPt u x.1 * muPt u y.1) else 0) =
    if (y.1, x.1) ∈ cover.K (cover.inv i) then Real.sqrt (muPt u y.1 * muPt u x.1) else 0
  rw [mul_comm (muPt u x.1) (muPt u y.1), hiff]

/-- The reversible finite-support Markov kernel $(\Pi_Y, \tilde{\mu}_Y)$ on the expansion domain
$Y$, packaged as a `ReversibleMarkovKernel Y`. -/
noncomputable def markovKernelY : ReversibleMarkovKernel Y where
  nu := nuY u cover Y
  nu_pos := fun x ↦ mul_pos
    (lt_of_lt_of_le zero_lt_one (sigmaY_bounds hr hN hsupp cover hε hY_ratio x).1)
    ((muPt_pos_iff u x.1).mpr (hsupp x.1))
  nu_summable :=
    ((summable_muPt_subtype u Y).mul_left ((N : ℝ) ^ (3 / 2 : ℝ) / ε)).of_nonneg_of_le
      (fun x ↦ mul_nonneg (zero_le_one.trans (sigmaY_bounds hr hN hsupp cover hε hY_ratio x).1)
        (muPt_nonneg u x.1))
      (fun x ↦ mul_le_mul_of_nonneg_right (sigmaY_bounds hr hN hsupp cover hε hY_ratio x).2
        (muPt_nonneg u x.1))
  Pi := PiY u cover Y
  Pi_nonneg := fun x y ↦ by
    classical rw [PiY_def]
    exact mul_nonneg
      (one_div_nonneg.mpr (zero_le_one.trans (sigmaY_bounds hr hN hsupp cover hε hY_ratio x).1))
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  Pi_finite_support := fun x ↦ by
    classical
    let S : Finset Y := (activeIdx cover Y x.1).attach.image fun i ↦
      ⟨cover.tau i.1 x.1, ((mem_activeIdx_iff cover Y x.1 i.1).mp i.2).2⟩
    refine S.finite_toSet.subset fun y hy ↦ ?_
    rw [Finset.mem_coe]; by_contra hyS
    exact hy (PiY_eq_zero_of_notMem_image u cover Y x y hyS)
  Pi_sum_one := fun x ↦ by
    classical
    let S : Finset Y := (activeIdx cover Y x.1).attach.image fun i ↦
      ⟨cover.tau i.1 x.1, ((mem_activeIdx_iff cover Y x.1 i.1).mp i.2).2⟩
    rw [tsum_eq_sum (PiY_eq_zero_of_notMem_image u cover Y x)]
    simp_rw [PiY_def]; rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ i ∈ activeIdx cover Y x.1,
        (∑ y ∈ S, if cover.tau i x.1 = y.1 then Real.sqrt (cover.ratio u i x.1) else 0) =
          Real.sqrt (cover.ratio u i x.1) := fun i hi ↦ by
      let y₀ : Y := ⟨cover.tau i x.1, ((mem_activeIdx_iff cover Y x.1 i).mp hi).2⟩
      rw [Finset.sum_eq_single y₀]
      · simp [y₀]
      · intro y _ hne; simp [show cover.tau i x.1 ≠ y.1 from fun h ↦ hne (Subtype.ext h.symm)]
      · intro hnot; exact absurd (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩) hnot
    rw [Finset.sum_congr rfl hinner, ← sigmaY_def]
    exact one_div_mul_cancel (by linarith [(sigmaY_bounds hr hN hsupp cover hε hY_ratio x).1])
  reversible := PiY_reversible hr hN hsupp cover hε hY_ratio

private theorem nuSet_markovKernelY_bounds (A : Set Y) :
    muSet u (Subtype.val '' A) ≤ (markovKernelY hr hN hsupp cover hε hY_ratio).nuSet A ∧
      (markovKernelY hr hN hsupp cover hε hY_ratio).nuSet A ≤
        ((N : ℝ) ^ (3 / 2 : ℝ) / ε) * muSet u (Subtype.val '' A) := by
  let K := markovKernelY hr hN hsupp cover hε hY_ratio
  have hsumm_mu := (summable_muPt_subtype u Y).indicator A
  constructor
  · rw [muSet_image_eq_tsum_indicator u Y A, K.nuSet_def]
    refine hsumm_mu.tsum_le_tsum (fun x ↦ ?_) (K.summable_nu_indicator A)
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
      change muPt u x.1 ≤ sigmaY u cover Y x * muPt u x.1
      nlinarith [(sigmaY_bounds hr hN hsupp cover hε hY_ratio x).1, muPt_nonneg u x.1]
    · simp [hx]
  · rw [muSet_image_eq_tsum_indicator u Y A, K.nuSet_def, ← tsum_mul_left]
    refine (K.summable_nu_indicator A).tsum_le_tsum (fun x ↦ ?_) (hsumm_mu.mul_left _)
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
      change sigmaY u cover Y x * muPt u x.1 ≤ ((N : ℝ) ^ (3 / 2 : ℝ) / ε) * muPt u x.1
      exact mul_le_mul_of_nonneg_right (sigmaY_bounds hr hN hsupp cover hε hY_ratio x).2
        (muPt_nonneg u x.1)
    · simp [hx]

private theorem edgeBoundary_markovKernelY_ge (A : Set Y) :
    (ε / Real.sqrt (N : ℝ)) * muSet u (relBoundary Y r (Subtype.val '' A)) ≤
      (markovKernelY hr hN hsupp cover hε hY_ratio).edgeBoundary A := by
  classical
  let K := markovKernelY hr hN hsupp cover hε hY_ratio
  let B : Set Y := {y : Y | y.1 ∈ relBoundary Y r (Subtype.val '' A)}
  have hBimg : Subtype.val '' B = relBoundary Y r (Subtype.val '' A) := by
    ext x; exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, (mem_relBoundary_iff.mp hx).2.2⟩, hx, rfl⟩⟩
  have hcomm_summ : Summable (fun p : Y × Y ↦
      Set.indicator (A ×ˢ Aᶜ) (fun q : Y × Y ↦ K.edgeWeight q.1 q.2) (p.2, p.1)) :=
    (Equiv.prodComm Y Y).summable_iff.mpr (K.summable_edgeBoundary_prod A)
  have hnn_ind : ∀ q : Y × Y,
      0 ≤ Set.indicator (A ×ˢ Aᶜ) (fun p : Y × Y ↦ K.edgeWeight p.1 p.2) q := fun q ↦ by
    by_cases hq : q ∈ A ×ˢ Aᶜ
    · rw [Set.indicator_of_mem hq]; exact K.edgeWeight_nonneg q.1 q.2
    · rw [Set.indicator_of_notMem hq]
  have hedge_eq : K.edgeBoundary A =
      ∑' y : Y, ∑' x : Y,
        Set.indicator (A ×ˢ Aᶜ) (fun q : Y × Y ↦ K.edgeWeight q.1 q.2) (x, y) := by
    rw [K.edgeBoundary_eq_tsum_prod A, ← (Equiv.prodComm Y Y).tsum_eq
      (fun p : Y × Y ↦ Set.indicator (A ×ˢ Aᶜ) (fun q : Y × Y ↦ K.edgeWeight q.1 q.2) p)]
    simpa only [Equiv.prodComm_apply, Prod.swap] using hcomm_summ.tsum_prod
  rw [← hBimg, muSet_image_eq_tsum_indicator, ← tsum_mul_left, hedge_eq]
  refine (((summable_muPt_subtype u Y).indicator B).mul_left _).tsum_le_tsum (fun y ↦ ?_)
    (((summable_prod_of_nonneg (fun p ↦ hnn_ind (p.2, p.1))).mp hcomm_summ).2)
  by_cases hy : y ∈ B
  · simp only [Set.indicator_of_mem hy]
    rcases mem_relBoundary_iff.mp hy with ⟨⟨_, ⟨x₀, hx₀A, rfl⟩, hdist⟩, hyNotA, -⟩
    have hyAc : y ∈ Aᶜ := fun hyA ↦ hyNotA ⟨y, hyA, rfl⟩
    have hmemU : (x₀.1, y.1) ∈ ⋃ i : Fin N, cover.K i := by
      rw [cover.cover]; exact show dist x₀.1 y.1 ≤ r by rwa [dist_comm]
    rcases Set.mem_iUnion.mp hmemU with ⟨i₀, hi₀⟩
    have htau : cover.tau i₀ x₀.1 = y.1 := cover.tau_eq_of_mem_K hi₀
    have hratio : cover.ratio u i₀ x₀.1 ≤ (N : ℝ) / ε ^ 2 :=
      (hY_ratio i₀ x₀.1 (cover.mem_dom_iff.mpr ⟨y.1, hi₀⟩) x₀.2 (by rw [htau]; exact y.2)).2
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hmux_pos : 0 < muPt u x₀.1 := (muPt_pos_iff u x₀.1).mpr (hsupp x₀.1)
    have hmuy_pos : 0 < muPt u y.1 := (muPt_pos_iff u y.1).mpr (hsupp y.1)
    have hmu_ineq : (ε ^ 2 / (N : ℝ)) * muPt u y.1 ≤ muPt u x₀.1 := by
      rw [cover.ratio_def, htau] at hratio
      have h1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hmux_pos).mp hratio)
        (show 0 ≤ ε ^ 2 / (N : ℝ) by positivity)
      have hcancel : (ε ^ 2 / (N : ℝ)) * ((N : ℝ) / ε ^ 2) = 1 := by field_simp
      linarith [show (ε ^ 2 / (N : ℝ)) * (((N : ℝ) / ε ^ 2) * muPt u x₀.1) = muPt u x₀.1 by
        rw [← mul_assoc, hcancel, one_mul]]
    have hsqrt_ineq : (ε / Real.sqrt (N : ℝ)) * muPt u y.1 ≤
        Real.sqrt (muPt u x₀.1 * muPt u y.1) := by
      have hsq : ((ε / Real.sqrt (N : ℝ)) * muPt u y.1) ^ 2 ≤ muPt u x₀.1 * muPt u y.1 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hNpos.le]
        linarith [mul_le_mul_of_nonneg_right hmu_ineq hmuy_pos.le]
      rw [← Real.sqrt_sq (show 0 ≤ (ε / Real.sqrt (N : ℝ)) * muPt u y.1 by positivity)]
      exact Real.sqrt_le_sqrt hsq
    have hweight_ge : Real.sqrt (muPt u x₀.1 * muPt u y.1) ≤ K.edgeWeight x₀ y := by
      rw [K.edgeWeight_apply]
      change Real.sqrt (muPt u x₀.1 * muPt u y.1) ≤ PiY u cover Y x₀ y * nuY u cover Y x₀
      rw [PiY_mul_nuY_eq_sum hr hN hsupp cover hε hY_ratio x₀ y]
      simpa [hi₀] using Finset.single_le_sum
        (f := fun i : Fin N ↦
          if (x₀.1, y.1) ∈ cover.K i then Real.sqrt (muPt u x₀.1 * muPt u y.1) else 0)
        (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i₀)
    calc
      (ε / Real.sqrt (N : ℝ)) * muPt u y.1 ≤ K.edgeWeight x₀ y := hsqrt_ineq.trans hweight_ge
      _ = Set.indicator (A ×ˢ Aᶜ) (fun q : Y × Y ↦ K.edgeWeight q.1 q.2) (x₀, y) := by
          rw [Set.indicator_of_mem (Set.mk_mem_prod hx₀A hyAc)]
      _ ≤ ∑' x : Y, Set.indicator (A ×ˢ Aᶜ) (fun q : Y × Y ↦ K.edgeWeight q.1 q.2) (x, y) :=
          (hcomm_summ.prod_factor y).le_tsum x₀ (fun x _ ↦ hnn_ind (x, y))
  · simp only [Set.indicator_of_notMem hy, mul_zero]; exact tsum_nonneg fun x ↦ hnn_ind (x, y)

/-- **Lemma 4.6** (`lem:app lower bound for kappa`, `Quantitative_decomposition.tex`, lines
774–798), formulated as `HasCheegerLowerBound`: the Cheeger constant of $\Pi_Y$ is bounded below
by $\varepsilon^2 / (4 N^2)$. -/
theorem hasCheegerLowerBound_markovKernelY
    (hY_exp : ∀ A ⊆ Y, 0 < muSet u A → muSet u A ≤ (1 / 2) * muSet u Y →
      (1 / 4 : ℝ) * muSet u A < muSet u (relBoundary Y r A)) :
    (markovKernelY hr hN hsupp cover hε hY_ratio).HasCheegerLowerBound
      (ε ^ 2 / (4 * (N : ℝ) ^ 2)) := by
  let K := markovKernelY hr hN hsupp cover hε hY_ratio
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcase : ∀ B : Set Y, 0 < K.nuSet B →
      muSet u (Subtype.val '' B) ≤ (1 / 2) * muSet u Y →
      (ε ^ 2 / (4 * (N : ℝ) ^ 2)) * K.nuSet B ≤ K.edgeBoundary B := fun B hBpos hBhalf ↦ by
    have hbounds := nuSet_markovKernelY_bounds hr hN hsupp cover hε hY_ratio B
    have hmuB_pos : 0 < muSet u (Subtype.val '' B) := by
      by_contra hle
      have h0 : muSet u (Subtype.val '' B) = 0 :=
        le_antisymm (not_lt.mp hle) (muSet_nonneg u _)
      linarith [show K.nuSet B ≤ 0 by simpa [h0] using hbounds.2]
    have hNpow : Real.sqrt (N : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]; norm_num
    have hcoeff : (ε ^ 2 / (4 * (N : ℝ) ^ 2)) * ((N : ℝ) ^ (3 / 2 : ℝ) / ε) =
        (ε / Real.sqrt (N : ℝ)) * (1 / 4 : ℝ) := by
      rw [← hNpow]; field_simp [(Real.sqrt_pos.mpr hNpos).ne', hNpos.ne', hε.ne']
    calc
      (ε ^ 2 / (4 * (N : ℝ) ^ 2)) * K.nuSet B
          ≤ (ε / Real.sqrt (N : ℝ)) * ((1 / 4 : ℝ) * muSet u (Subtype.val '' B)) := by
            rw [← mul_assoc, ← hcoeff, mul_assoc]
            exact mul_le_mul_of_nonneg_left hbounds.2 (by positivity)
      _ ≤ (ε / Real.sqrt (N : ℝ)) * muSet u (relBoundary Y r (Subtype.val '' B)) :=
            mul_le_mul_of_nonneg_left
              (hY_exp (Subtype.val '' B) (Subtype.coe_image_subset Y B) hmuB_pos hBhalf).le
              (by positivity)
      _ ≤ K.edgeBoundary B := edgeBoundary_markovKernelY_ge hr hN hsupp cover hε hY_ratio B
  refine (K.hasCheegerLowerBound_iff _).mpr ⟨by positivity, fun A hApos hAhalf ↦ ?_⟩
  by_cases hmuA : muSet u (Subtype.val '' A) ≤ (1 / 2) * muSet u Y
  · exact hcase A hApos hmuA
  · have hadd : muSet u (Subtype.val '' A) + muSet u (Subtype.val '' Aᶜ) = muSet u Y := by
      rw [← muSet_union_of_disjoint u
        (Set.disjoint_image_of_injective Subtype.val_injective disjoint_compl_right),
        ← Set.image_union, Set.union_compl_self, Set.image_univ, Subtype.range_coe]
    have hAc_ge : K.nuSet A ≤ K.nuSet Aᶜ := by linarith [K.nuSet_add_compl A]
    have hAc_bound := hcase Aᶜ (lt_of_lt_of_le hApos hAc_ge) (by linarith)
    rw [K.edgeBoundary_compl A] at hAc_bound
    exact (mul_le_mul_of_nonneg_left hAc_ge (by positivity)).trans hAc_bound

/-- **Lemma 4.6** (`lem:app lower bound for kappa`, `Quantitative_decomposition.tex`, lines
774–798) in `cheegerConst` form whenever $Y$ has at least two elements. -/
theorem cheegerConst_markovKernelY_ge (hY_nontriv : Y.Nontrivial)
    (hY_exp : ∀ A ⊆ Y, 0 < muSet u A → muSet u A ≤ (1 / 2) * muSet u Y →
      (1 / 4 : ℝ) * muSet u A < muSet u (relBoundary Y r A)) :
    ε ^ 2 / (4 * (N : ℝ) ^ 2) ≤
      (markovKernelY hr hN hsupp cover hε hY_ratio).cheegerConst := by
  let K := markovKernelY hr hN hsupp cover hε hY_ratio
  refine K.le_cheegerConst_of_hasCheegerLowerBound
    (hasCheegerLowerBound_markovKernelY hr hN hsupp cover hε hY_ratio hY_exp) ?_
  rcases hY_nontriv with ⟨x₁, hx₁, x₂, hx₂, hne⟩
  let y₁ : Y := ⟨x₁, hx₁⟩
  let y₂ : Y := ⟨x₂, hx₂⟩
  have hsum : K.nuSet {y₁} + K.nuSet {y₂} ≤ K.nuSet Set.univ :=
    K.nuSet_disjoint_add_le (Set.disjoint_singleton.mpr fun h ↦ hne (congrArg Subtype.val h))
  have hpos : ∀ y : Y, 0 < K.nuSet {y} := fun y ↦ by
    have h := K.nuSet_finset ({y} : Finset Y)
    simp only [Finset.coe_singleton, Finset.sum_singleton] at h
    rw [h]; exact K.nu_pos y
  by_cases hhalf : K.nuSet {y₁} ≤ (1 / 2) * K.nuSet Set.univ
  · exact ⟨K.edgeBoundary {y₁} / K.nuSet {y₁}, {y₁}, hpos y₁, hhalf, rfl⟩
  · exact ⟨K.edgeBoundary {y₂} / K.nuSet {y₂}, {y₂}, hpos y₂, by linarith, rfl⟩

/-! ## Section 4: Weighted Embedding, Equations (4.5)–(4.6), and Perturbation Bound -/

omit hr hN hsupp hε hY_ratio in
private noncomputable def embedWeight (y : Y) : ℂ :=
  (u y.1 / (‖u y.1‖ : ℂ)) * ((1 / Real.sqrt (sigmaY u cover Y y) : ℝ) : ℂ)

/-- The contractive embedding $J = U \circ I \circ V : \ell^2(Y; \mathbb{C}) \to
\ell^2(X; \mathbb{C})$ given by $g \mapsto \mathbf{1}_Y (u / |u|) \sigma_Y^{-1/2} g$. -/
noncomputable def weightedEmbed : Ell2 Y ℂ →L[ℂ] Ell2 X ℂ :=
  subtypeWeightedEmbed Y (embedWeight (u := u) cover (Y := Y)) fun y ↦ by
    have hsqrt : 1 ≤ Real.sqrt (sigmaY u cover Y y) := by
      simpa using Real.sqrt_le_sqrt (sigmaY_bounds hr hN hsupp cover hε hY_ratio y).1
    rw [embedWeight, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (hsupp y.1)), one_mul,
      Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ hsqrt (by positivity)

theorem weightedEmbed_apply_of_mem (g : Ell2 Y ℂ) {x : X} (hx : x ∈ Y) :
    weightedEmbed hr hN hsupp cover hε hY_ratio g x =
      (u x / (‖u x‖ : ℂ)) * ((1 / Real.sqrt (sigmaY u cover Y ⟨x, hx⟩) : ℝ) : ℂ) * g ⟨x, hx⟩ :=
  subtypeWeightedEmbed_apply_of_mem g hx

theorem weightedEmbed_apply_of_notMem (g : Ell2 Y ℂ) {x : X} (hx : x ∉ Y) :
    weightedEmbed hr hN hsupp cover hε hY_ratio g x = 0 :=
  subtypeWeightedEmbed_apply_of_notMem g hx

theorem norm_weightedEmbed_le_one :
    ‖weightedEmbed hr hN hsupp cover hε hY_ratio‖ ≤ 1 :=
  norm_subtypeWeightedEmbed_le_one Y _ _

theorem weightedEmbed_stationaryVec :
    weightedEmbed hr hN hsupp cover hε hY_ratio
      (markovKernelY hr hN hsupp cover hε hY_ratio).stationaryVec =
      indicatorProj Y u := by
  ext x
  by_cases hx : x ∈ Y
  · rw [weightedEmbed_apply_of_mem hr hN hsupp cover hε hY_ratio _ hx,
      indicatorProj_apply_of_mem u hx, ReversibleMarkovKernel.stationaryVec_apply]
    change (u x / (‖u x‖ : ℂ)) * ((1 / Real.sqrt (sigmaY u cover Y ⟨x, hx⟩) : ℝ) : ℂ) *
        (Real.sqrt (nuY u cover Y ⟨x, hx⟩) : ℂ) = u x
    rw [nuY_def, muPt_def]
    have hsig_pos : 0 < sigmaY u cover Y ⟨x, hx⟩ :=
      lt_of_lt_of_le zero_lt_one (sigmaY_bounds hr hN hsupp cover hε hY_ratio ⟨x, hx⟩).1
    have hsqrt_ne : (Real.sqrt (sigmaY u cover Y ⟨x, hx⟩) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hsig_pos).ne'
    have hnorm_ne : (‖u x‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hsupp x))
    rw [Real.sqrt_mul hsig_pos.le, Real.sqrt_sq (norm_nonneg (u x))]
    push_cast; field_simp [hsqrt_ne, hnorm_ne]
  · rw [weightedEmbed_apply_of_notMem hr hN hsupp cover hε hY_ratio _ hx,
      indicatorProj_apply_of_notMem u hx]

/-- **Equation (4.5)** (`EQ:relation between P and tildeP`, `Quantitative_decomposition.tex`,
line 818): conjugating the stationary projection $\tilde{P}_Y$ by $J$ yields
$(\mu(Y) / \tilde{\mu}_Y(Y)) P_Y$. -/
theorem weightedEmbed_comp_stationaryProj_comp_adjoint (hY_pos : 0 < muSet u Y) :
    let J := weightedEmbed hr hN hsupp cover hε hY_ratio
    let K := markovKernelY hr hN hsupp cover hε hY_ratio
    (J.comp K.stationaryProj).comp J.adjoint =
      ((muSet u Y / K.nuSet Set.univ : ℝ) : ℂ) • rankOneProj (indicatorProj Y u) := by
  intro J K
  have hJstat : J K.stationaryVec = indicatorProj Y u :=
    weightedEmbed_stationaryVec hr hN hsupp cover hε hY_ratio
  have hmu_ne : ((muSet u Y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY_pos.ne'
  have hnu_pos : 0 < K.nuSet Set.univ := by
    have h := (nuSet_markovKernelY_bounds hr hN hsupp cover hε hY_ratio Set.univ).1
    rw [Set.image_univ, Subtype.range_coe] at h; exact lt_of_lt_of_le hY_pos h
  have hnu_ne : ((K.nuSet Set.univ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnu_pos.ne'
  ext f x
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ReversibleMarkovKernel.stationaryProj_def, rankOneProj_apply, map_smul,
    ContinuousLinearMap.adjoint_inner_right, hJstat,
    ReversibleMarkovKernel.norm_stationaryVec_sq]
  rw [show ‖indicatorProj Y u‖ ^ 2 = muSet u Y from (muSet_def u Y).symm]
  have hscalar : ⟪indicatorProj Y u, f⟫_ℂ / ((K.nuSet Set.univ : ℝ) : ℂ) =
      ((muSet u Y / K.nuSet Set.univ : ℝ) : ℂ) *
        (⟪indicatorProj Y u, f⟫_ℂ / ((muSet u Y : ℝ) : ℂ)) := by
    push_cast; field_simp [hmu_ne, hnu_ne]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; rw [hscalar, mul_assoc]

theorem hasPropagationLE_markovApprox (k : ℕ) :
    let J := weightedEmbed hr hN hsupp cover hε hY_ratio
    let K := markovKernelY hr hN hsupp cover hε hY_ratio
    HasPropagationLE ((k : ℝ) * r)
      (((K.nuSet Set.univ / muSet u Y : ℝ) : ℂ) •
        (J.comp ((K.lazyMarkovOp ^ k).comp J.adjoint))) := by
  intro J K
  exact (hasPropagationLE_subtypeWeightedEmbed_conj Y _ _
    (K.hasPropagationLE_lazyMarkovOp_pow hr
      (fun _ _ hxy ↦ PiY_eq_zero_of_dist_gt u cover Y hxy) k)).smul _

end KernelData

/-- **Equation (4.6)** (`EQ: app for proj`, `Quantitative_decomposition.tex`, line 828):
for every $k \in \mathbb{N}$, the normalized lazy-Markov approximant approximates
$P_{\chi_Y u}$ within $(N^{3/2}/\varepsilon) (1 - \varepsilon^4 / (64 N^4))^k$. -/
theorem norm_markovApprox_sub_rankOneProj_indicator_le {r : ℝ} (hr : 0 ≤ r) {N : ℕ} (hN : 0 < N)
    {u : Ell2 X ℂ} (hsupp : ∀ x : X, u x ≠ 0)
    (cover : SymmetricPartialTranslationCover X r N) {Y : Set X} (hY_pos : 0 < muSet u Y)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 10))
    (hY_exp : ∀ A ⊆ Y, 0 < muSet u A → muSet u A ≤ (1 / 2) * muSet u Y →
      (1 / 4 : ℝ) * muSet u A < muSet u (relBoundary Y r A))
    (hY_ratio : ∀ (i : Fin N) (x : X), x ∈ cover.dom i → x ∈ Y → cover.tau i x ∈ Y →
      ε ^ 2 / (N : ℝ) ≤ cover.ratio u i x ∧ cover.ratio u i x ≤ (N : ℝ) / ε ^ 2)
    (k : ℕ) :
    let J := weightedEmbed hr hN hsupp cover hε.1 hY_ratio
    let K := markovKernelY hr hN hsupp cover hε.1 hY_ratio
    let Tk := ((K.nuSet Set.univ / muSet u Y : ℝ) : ℂ) •
      (J.comp ((K.lazyMarkovOp ^ k).comp J.adjoint))
    ‖Tk - rankOneProj (indicatorProj Y u)‖ ≤
      ((N : ℝ) ^ (3 / 2 : ℝ) / ε) * (1 - ε ^ 4 / (64 * (N : ℝ) ^ 4)) ^ k := by
  intro J K Tk
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hεpos : 0 < ε := hε.1
  have hbounds := nuSet_markovKernelY_bounds hr hN hsupp cover hεpos hY_ratio Set.univ
  rw [Set.image_univ, Subtype.range_coe] at hbounds
  have hnu_pos : 0 < K.nuSet Set.univ := lt_of_lt_of_le hY_pos hbounds.1
  have hratio_le : K.nuSet Set.univ / muSet u Y ≤ (N : ℝ) ^ (3 / 2 : ℝ) / ε :=
    (div_le_iff₀ hY_pos).mpr (by simpa [mul_comm] using hbounds.2)
  have hEq45 :=
    weightedEmbed_comp_stationaryProj_comp_adjoint hr hN hsupp cover hεpos hY_ratio hY_pos
  have hP_eq : rankOneProj (indicatorProj Y u) =
      ((K.nuSet Set.univ / muSet u Y : ℝ) : ℂ) • (J.comp (K.stationaryProj.comp J.adjoint)) := by
    rw [show J.comp (K.stationaryProj.comp J.adjoint) =
      (J.comp K.stationaryProj).comp J.adjoint by ext f x; rfl, hEq45, smul_smul]
    have hcancel : ((K.nuSet Set.univ / muSet u Y : ℝ) : ℂ) *
        ((muSet u Y / K.nuSet Set.univ : ℝ) : ℂ) = 1 := by
      exact_mod_cast (by field_simp [hY_pos.ne', hnu_pos.ne'] :
        (K.nuSet Set.univ / muSet u Y) * (muSet u Y / K.nuSet Set.univ) = 1)
    rw [hcancel, one_smul]
  have hdiff : Tk - rankOneProj (indicatorProj Y u) =
      ((K.nuSet Set.univ / muSet u Y : ℝ) : ℂ) •
        (J.comp (((K.lazyMarkovOp ^ k) - K.stationaryProj).comp J.adjoint)) := by
    rw [hP_eq, ← smul_sub]; congr 1; ext f x; simp
  have hκ_le : ε ^ 2 / (4 * (N : ℝ) ^ 2) ≤ 2 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [hε.1, hε.2])
  have hcheeger := K.norm_lazyMarkovOp_pow_sub_stationaryProj_le
    (hasCheegerLowerBound_markovKernelY hr hN hsupp cover hεpos hY_ratio hY_exp) hκ_le k
  rw [show (ε ^ 2 / (4 * (N : ℝ) ^ 2)) ^ 2 / 4 = ε ^ 4 / (64 * (N : ℝ) ^ 4) by ring] at hcheeger
  rw [hdiff, norm_smul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hnu_pos.le hY_pos.le)]
  exact (mul_le_mul_of_nonneg_left
    (norm_conj_le (norm_weightedEmbed_le_one hr hN hsupp cover hεpos hY_ratio) _)
    (div_nonneg hnu_pos.le hY_pos.le)).trans
    (mul_le_mul hratio_le hcheeger (norm_nonneg _) (by positivity))

omit [PseudoMetricSpace X] in
/-- Projection perturbation bound (`Quantitative_decomposition.tex`, line 840):
for any unit vector $u \in \ell^2(X; \mathbb{C})$ and subset $Y \subseteq X$ with $\mu(Y) > 0$,
$\|P_{\chi_Y u} - P_u\| \le \sqrt{\mu(Y^c)}$. -/
theorem norm_rankOneProj_indicatorProj_sub_le {u : Ell2 X ℂ} (hu : ‖u‖ = 1)
    {Y : Set X} (hY_pos : 0 < muSet u Y) :
    ‖rankOneProj (indicatorProj Y u) - rankOneProj u‖ ≤ Real.sqrt (muSet u Yᶜ) := by
  let v := indicatorProj Y u
  let w := indicatorProj Yᶜ u
  have huvw : v + w = u := by
    change indicatorProj Y u + indicatorProj Yᶜ u = u
    rw [← add_apply, indicatorProj_add_compl, ContinuousLinearMap.id_apply]
  have horth : ⟪v, w⟫_ℂ = 0 := by
    change ⟪indicatorProj Y u, indicatorProj Yᶜ u⟫_ℂ = 0
    rw [inner_indicatorProj_left, ← ContinuousLinearMap.comp_apply,
      indicatorProj_comp_indicatorProj, Set.inter_compl_self, indicatorProj_empty]; simp
  have ha : ‖v‖ ^ 2 = muSet u Y := (muSet_def u Y).symm
  have hb : ‖w‖ ^ 2 = muSet u Yᶜ := (muSet_def u Yᶜ).symm
  have hab : muSet u Y + muSet u Yᶜ = 1 := by rw [muSet_add_compl, hu, one_pow]
  rcases eq_or_lt_of_le (muSet_nonneg u Yᶜ) with hb0 | hb_pos
  · have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hb, ← hb0]))
    have hvu : v = u := by rw [← huvw, hw0, add_zero]
    rw [show rankOneProj (indicatorProj Y u) = rankOneProj u from congrArg rankOneProj hvu,
      sub_self, norm_zero]
    exact Real.sqrt_nonneg _
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
    let a : ℝ := muSet u Y; let b : ℝ := muSet u Yᶜ
    let p : ℂ := ⟪v, f⟫_ℂ; let q : ℂ := ⟪w, f⟫_ℂ
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY_pos.ne'
    have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
    have hdiff_f : (rankOneProj v - rankOneProj u) f =
        (((b / a : ℝ) : ℂ) * p - q) • v + (-(p + q)) • w := by
      have hu_eq : ⟪u, f⟫_ℂ • u = (p + q) • (v + w) := by rw [← huvw, inner_add_left]
      rw [sub_apply, rankOneProj_apply, ha, rankOneProj_apply_of_norm_eq_one hu, hu_eq,
        smul_add, sub_add_eq_sub_sub, ← sub_smul, sub_eq_add_neg, ← neg_smul]
      congr 2
      have hba : (1 : ℂ) / (a : ℂ) - 1 = ((b / a : ℝ) : ℂ) := by
        push_cast; field_simp [ha_ne]; exact_mod_cast (by linarith : (1 : ℝ) - a = b)
      change p / (a : ℂ) - (p + q) = ((b / a : ℝ) : ℂ) * p - q; linear_combination p * hba
    have hnorm_sq : ‖(rankOneProj v - rankOneProj u) f‖ ^ 2 = (b / a) * ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
      have hvw_orth : ⟪(((b / a : ℝ) : ℂ) * p - q) • v, (-(p + q)) • w⟫_ℂ = 0 := by
        rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
      rw [hdiff_f, norm_add_sq (𝕜 := ℂ), hvw_orth, map_zero, mul_zero, add_zero,
        norm_smul, norm_smul, mul_pow, mul_pow, ha, hb, norm_neg]
      have hre1 : RCLike.re ⟪((b / a : ℝ) : ℂ) * p, q⟫_ℂ = (b / a) * (star p * q).re := by
        have : ⟪((b / a : ℝ) : ℂ) * p, q⟫_ℂ = ((b / a : ℝ) : ℂ) * (star p * q) := by simp; ring
        change (⟪((b / a : ℝ) : ℂ) * p, q⟫_ℂ).re = _; rw [this, Complex.re_ofReal_mul]
      have hre2 : RCLike.re ⟪p, q⟫_ℂ = (star p * q).re := by
        change (q * (starRingEnd ℂ) p).re = ((starRingEnd ℂ) p * q).re; rw [mul_comm]
      rw [norm_sub_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hb_pos.le hY_pos.le), mul_pow, hre1, hre2]
      have hba_eq : (b / a) ^ 2 * a + b = b / a := by
        have ha_neR : a ≠ 0 := hY_pos.ne'
        field_simp [ha_neR]; linear_combination b * (hab : a + b = 1)
      linear_combination ‖p‖ ^ 2 * hba_eq -
        2 * (star p * q).re * (div_mul_cancel₀ b hY_pos.ne') + ‖q‖ ^ 2 * (hab : a + b = 1)
    have hbessel : ‖p‖ ^ 2 / a + ‖q‖ ^ 2 / b ≤ ‖f‖ ^ 2 := by
      let g : Ell2 X ℂ := (p / (a : ℂ)) • v + (q / (b : ℂ)) • w
      have hgv : ⟪(p / (a : ℂ)) • v, (q / (b : ℂ)) • w⟫_ℂ = 0 := by
        rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
      have hg_norm : ‖g‖ ^ 2 = ‖p‖ ^ 2 / a + ‖q‖ ^ 2 / b := by
        rw [norm_add_sq (𝕜 := ℂ), hgv, map_zero, mul_zero, add_zero,
          norm_smul, norm_smul, mul_pow, mul_pow, ha, hb, norm_div, norm_div,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hY_pos.le,
          Real.norm_of_nonneg hb_pos.le, div_pow, div_pow]
        dsimp only [a, b]; field_simp [hY_pos.ne', hb_pos.ne']
      have hvv : ⟪v, v⟫_ℂ = (a : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]; exact congrArg Complex.ofReal ha
      have hww : ⟪w, w⟫_ℂ = (b : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]; exact congrArg Complex.ofReal hb
      have hwv : ⟪w, v⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
      have hgf : ⟪g, f - g⟫_ℂ = 0 := by
        simp only [g, inner_sub_right, inner_add_left, inner_add_right,
          inner_smul_left, inner_smul_right, hvv, hww, horth, hwv, mul_zero, add_zero, zero_add]
        change (starRingEnd ℂ) (p / (a : ℂ)) * p + (starRingEnd ℂ) (q / (b : ℂ)) * q -
          ((p / (a : ℂ)) * ((starRingEnd ℂ) (p / (a : ℂ)) * (a : ℂ)) +
            (q / (b : ℂ)) * ((starRingEnd ℂ) (q / (b : ℂ)) * (b : ℂ))) = 0
        rw [mul_left_comm (p / (a : ℂ)), mul_comm (p / (a : ℂ)), mul_div_cancel₀ _ ha_ne,
          mul_left_comm (q / (b : ℂ)), mul_comm (q / (b : ℂ)), mul_div_cancel₀ _ hb_ne, sub_self]
      have hpyth : ‖f‖ ^ 2 = ‖g‖ ^ 2 + ‖f - g‖ ^ 2 := by
        conv_lhs => rw [show f = g + (f - g) by abel]
        rw [norm_add_sq (𝕜 := ℂ), hgf, map_zero, mul_zero, add_zero]
      rw [← hg_norm]; linarith [sq_nonneg ‖f - g‖]
    have hsq_le : ‖(rankOneProj v - rankOneProj u) f‖ ^ 2 ≤ (Real.sqrt b * ‖f‖) ^ 2 := by
      rw [hnorm_sq, mul_pow, Real.sq_sqrt hb_pos.le]
      have hmul := mul_le_mul_of_nonneg_left hbessel hb_pos.le
      have hEq : b * (‖p‖ ^ 2 / a + ‖q‖ ^ 2 / b) = (b / a) * ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
        dsimp only [a, b]; field_simp [hY_pos.ne', hb_pos.ne']
      linarith
    exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg b) (norm_nonneg f))

/-- Full-support case of Theorem 3.1: when $u \in \ell^2(X; \mathbb{C})$ has full support and
$P_u$ is $(\varepsilon, R)$-quasi-local, there exists $T \in \mathfrak{B}(\ell^2(X; \mathbb{C}))$
with propagation at most $h(\varepsilon, R, 4 N_X(L(\varepsilon) R))$ and
$\|T - P_u\| \le 4 \varepsilon$. -/
theorem exists_finiteProp_approx_rankOneProj_of_fullSupport
    (hX : HasBoundedGeometry X) {u : Ell2 X ℂ} (hu : ‖u‖ = 1) (hsupp : ∀ x : X, u x ≠ 0)
    {ε R : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 10)) (hR : 0 < R)
    (hql : IsQuasiLocalAt ε R (rankOneProj u)) :
    ∃ T : Ell2 X ℂ →L[ℂ] Ell2 X ℂ,
      HasPropagationLE (rankOneH ε R (4 * (ballGrowth X (rankOneL ε * R) : ℝ))) T ∧
      ‖T - rankOneProj u‖ ≤ 4 * ε := by
  have hcnt : Countable X := countable_of_fullSupport hsupp
  have hne : Nonempty X := by
    by_contra h
    have hu0 : u = 0 := by ext x; exact (h ⟨x⟩).elim
    rw [hu0, norm_zero] at hu; norm_num at hu
  let L : ℕ := approxStepL ε
  have hr_nn : 0 ≤ (L : ℝ) * R := mul_nonneg (Nat.cast_nonneg L) hR.le
  let N : ℕ := 4 * ballGrowth X ((L : ℝ) * R)
  have hN_pos : 0 < N := Nat.mul_pos (by norm_num) (hX.pos_ballGrowth hr_nn)
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
  obtain ⟨cover⟩ := exists_symmetricPartialTranslationCover (X := X) hX hr_nn
  obtain ⟨Y, hY_meas, hY_exp, hY_ratio⟩ := exists_expansion_domain hu hsupp hε hR hql
    (one_div_four_sq_le_pow_approxStepL hε) hN_pos cover
  have hY_pos : 0 < muSet u Y := by nlinarith [hε.1, hε.2]
  let J := weightedEmbed hr_nn hN_pos hsupp cover hε.1 hY_ratio
  let K := markovKernelY hr_nn hN_pos hsupp cover hε.1 hY_ratio
  let k : ℕ := approxStepK ε (N : ℝ)
  let T : Ell2 X ℂ →L[ℂ] Ell2 X ℂ :=
    ((K.nuSet Set.univ / muSet u Y : ℝ) : ℂ) • (J.comp ((K.lazyMarkovOp ^ k).comp J.adjoint))
  refine ⟨T, ?_, ?_⟩
  · have hr_eq : (k : ℝ) * ((L : ℝ) * R) =
        rankOneH ε R (4 * (ballGrowth X (rankOneL ε * R) : ℝ)) := by
      rw [rankOneH_def, rankOneL_def]
      have hNcast : (N : ℝ) = 4 * (ballGrowth X ((L : ℝ) * R) : ℝ) := by simp [N]
      simp only [k, L, hNcast]; ring
    rw [← hr_eq]
    exact hasPropagationLE_markovApprox hr_nn hN_pos hsupp cover hε.1 hY_ratio k
  · have hεpos : 0 < ε := hε.1
    have hpart1 : ‖T - rankOneProj (indicatorProj Y u)‖ ≤ ε :=
      (norm_markovApprox_sub_rankOneProj_indicator_le hr_nn hN_pos hsupp cover hY_pos hε hY_exp
        hY_ratio k).trans <| (mul_le_mul_of_nonneg_left (one_sub_pow_approxStepK_le hε hN_ge1)
          (by positivity)).trans_eq (by
            have hNpow_ne : (N : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
            field_simp [hNpow_ne, hεpos.ne'])
    have hpart2 : ‖rankOneProj (indicatorProj Y u) - rankOneProj u‖ ≤ 3 * ε := by
      have hYc : muSet u Yᶜ ≤ (3 * ε) ^ 2 := by
        rw [muSet_compl_of_norm_eq_one hu]; nlinarith [sq_nonneg (ε ^ 2)]
      exact (norm_rankOneProj_indicatorProj_sub_le hu hY_pos).trans
        ((Real.sqrt_le_sqrt hYc).trans_eq (Real.sqrt_sq (by linarith)))
    calc
      ‖T - rankOneProj u‖ = ‖(T - rankOneProj (indicatorProj Y u)) +
          (rankOneProj (indicatorProj Y u) - rankOneProj u)‖ := by congr 1; abel
      _ ≤ ‖T - rankOneProj (indicatorProj Y u)‖ +
            ‖rankOneProj (indicatorProj Y u) - rankOneProj u‖ := norm_add_le _ _
      _ ≤ 4 * ε := by linarith

end MarkovOnY

/-! ## Section 5: Full-Support Reduction and Theorem 3.1 -/

section Theorem31

theorem hasBoundedGeometry_subtype {X : Type u} [PseudoMetricSpace X]
    (hX : HasBoundedGeometry X) (S : Set X) : HasBoundedGeometry S := by
  rw [hasBoundedGeometry_iff] at hX ⊢
  intro r hr
  obtain ⟨M, hM⟩ := hX r hr
  refine ⟨M, fun x ↦ ?_⟩
  have hsub : Subtype.val '' Metric.closedBall x r ⊆ Metric.closedBall x.1 r :=
    fun _ ⟨_, hy, h⟩ ↦ h ▸ hy
  refine ⟨((hM x.1).1.subset hsub).of_finite_image Subtype.val_injective.injOn, ?_⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact (Set.ncard_le_ncard hsub (hM x.1).1).trans (hM x.1).2

theorem ballGrowth_subtype_le {X : Type u} [PseudoMetricSpace X]
    (hX : HasBoundedGeometry X) (S : Set X) {r : ℝ} (hr : 0 ≤ r) :
    ballGrowth S r ≤ ballGrowth X r := by
  by_cases hne : Nonempty S
  · rw [ballGrowth_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    have hsub : Subtype.val '' Metric.closedBall x r ⊆ Metric.closedBall x.1 r :=
      fun _ ⟨_, hy, h⟩ ↦ h ▸ hy
    dsimp only; rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact (Set.ncard_le_ncard hsub (hX.finite_closedBall hr x.1)).trans
      (hX.ncard_closedBall_le_ballGrowth hr x.1)
  · have hemp : (Set.range fun x : S ↦ (Metric.closedBall x r).ncard) = ∅ := by
      ext n; simp [not_nonempty_iff.mp hne]
    rw [ballGrowth_def, hemp, csSup_empty]; exact Nat.zero_le _

/-- Every rank-one orthogonal projection $P \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ is of the
form $P = P_u$ for some unit vector $u \in \ell^2(X; \mathcal{H}_0)$. -/
theorem eq_rankOneProj_of_rank_one_proj {X : Type u} {H₀ : Type v}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    {P : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hsa : P.adjoint = P) (hidem : P.comp P = P) (hrank : HasRank 1 P) :
    ∃ u : Ell2 X H₀, ‖u‖ = 1 ∧ P = rankOneProj u := by
  rcases (hasRank_iff 1 P).mp hrank with ⟨hfin, hdim⟩
  let R := LinearMap.range (P : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)
  change Module.finrank ℂ R = 1 at hdim
  obtain ⟨v, hvR, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show R ≠ ⊥ from fun hbot ↦ by
    rw [hbot, finrank_bot] at hdim; norm_num at hdim)
  let u : Ell2 X H₀ := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  have huR : u ∈ R := Submodule.smul_mem R _ hvR
  have hPu : P u = u := by
    rcases huR with ⟨w, hw⟩; change P w = u at hw
    rw [← hw, ← ContinuousLinearMap.comp_apply, hidem]
  have hspan_eq : ℂ ∙ u = R := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem u R).mpr huR)
    (by rw [hdim, finrank_span_singleton hu_ne])
  refine ⟨u, hu_norm, ?_⟩
  ext f x
  have hPfR : P f ∈ ℂ ∙ u := hspan_eq.symm ▸ ⟨f, rfl⟩
  rcases Submodule.mem_span_singleton.mp hPfR with ⟨c, hc⟩
  have hinner : ⟪u, P f⟫_ℂ = c := by
    rw [← hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]; simp
  have hinner' : ⟪u, P f⟫_ℂ = ⟪u, f⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hsa, hPu]
  rw [rankOneProj_apply_of_norm_eq_one hu_norm, ← hc, ← hinner, hinner']

/-- **Theorem 3.1** (`thm:quantitative version of rank one complex case`, explicit vector form):
for any bounded-geometry metric space $(X, d)$, unit vector $u \in \ell^2(X; \mathbb{C})$,
$\varepsilon \in (0, 1/10)$, and $R > 0$ such that $P_u$ is $(\varepsilon, R)$-quasi-local,
there exists $T \in \mathfrak{B}(\ell^2(X; \mathbb{C}))$ with propagation at most
$h(\varepsilon, R, 4 N_X(L(\varepsilon) R))$ and $\|T - P_u\| \le 4\varepsilon$. -/
theorem exists_finiteProp_approx_rankOneProj_complex {X : Type u} [PseudoMetricSpace X]
    (hX : HasBoundedGeometry X) {u : Ell2 X ℂ} (hu : ‖u‖ = 1)
    {ε R : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 10)) (hR : 0 < R)
    (hql : IsQuasiLocalAt ε R (rankOneProj u)) :
    ∃ T : Ell2 X ℂ →L[ℂ] Ell2 X ℂ,
      HasPropagationLE (rankOneH ε R (4 * (ballGrowth X (rankOneL ε * R) : ℝ))) T ∧
      ‖T - rankOneProj u‖ ≤ 4 * ε := by
  let S : Set X := {x : X | u x ≠ 0}
  let ι : Ell2 S ℂ →L[ℂ] Ell2 X ℂ :=
    subtypeWeightedEmbed S (fun _ ↦ (1 : ℂ)) (fun _ ↦ by simp)
  let uS : Ell2 S ℂ := ι.adjoint u
  have huS_apply : ∀ y : S, uS y = u y.1 := fun y ↦ by
    simp [uS, ι, subtypeWeightedEmbed_adjoint_apply]
  have huS_supp : ∀ y : S, uS y ≠ 0 := fun y ↦ by rw [huS_apply]; exact y.2
  have hι_uS : ι uS = u := by
    ext x; by_cases hx : x ∈ S
    · rw [subtypeWeightedEmbed_apply_of_mem _ hx, one_mul, huS_apply]
    · rw [subtypeWeightedEmbed_apply_of_notMem _ hx]; exact (not_not.mp hx).symm
  have hnorm_eq : ∀ C : Set S, ‖indicatorProj C uS‖ = ‖indicatorProj (Subtype.val '' C) u‖ := by
    intro C
    have hsq : ‖indicatorProj C uS‖ ^ 2 = ‖indicatorProj (Subtype.val '' C) u‖ ^ 2 := by
      classical
      rw [← muSet_def, ← muSet_def, muSet_image_eq_tsum_indicator u S C, muSet_eq_tsum]
      refine tsum_congr fun y ↦ ?_
      by_cases hy : y ∈ C <;> simp [hy, muPt_def, huS_apply]
    nlinarith [norm_nonneg (indicatorProj C uS),
      norm_nonneg (indicatorProj (Subtype.val '' C) u)]
  have huS_norm : ‖uS‖ = 1 := by
    have h1 := hnorm_eq Set.univ
    rw [indicatorProj_univ, ContinuousLinearMap.id_apply, Set.image_univ, Subtype.range_coe] at h1
    have hSu : indicatorProj S u = u := by
      ext x; by_cases hx : x ∈ S
      · exact indicatorProj_apply_of_mem u hx
      · rw [indicatorProj_apply_of_notMem u hx]; exact (not_not.mp hx).symm
    rw [h1, hSu, hu]
  have hneS : Nonempty S := by
    by_contra h
    have hu0 : uS = 0 := by ext y; exact (h ⟨y⟩).elim
    rw [hu0, norm_zero] at huS_norm; norm_num at huS_norm
  have hqlS : IsQuasiLocalAt ε R (rankOneProj uS) := by
    rw [isQuasiLocalAt_iff]
    intro A B hAB
    rw [norm_indicatorProj_comp_rankOneProj_comp_indicatorProj huS_norm, hnorm_eq A, hnorm_eq B,
      ← norm_indicatorProj_comp_rankOneProj_comp_indicatorProj hu]
    refine (isQuasiLocalAt_iff ε R (rankOneProj u)).mp hql _ _ ?_
    rw [setSeparatedGt_iff] at hAB ⊢
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact hAB a ha b hb
  have hS : HasBoundedGeometry S := hasBoundedGeometry_subtype hX S
  obtain ⟨TS, hTS_prop, hTS_norm⟩ :=
    exists_finiteProp_approx_rankOneProj_of_fullSupport hS huS_norm huS_supp hε hR hqlS
  let T : Ell2 X ℂ →L[ℂ] Ell2 X ℂ := ι.comp (TS.comp ι.adjoint)
  refine ⟨T, ?_, ?_⟩
  · have hprop_S : HasPropagationLE
        (rankOneH ε R (4 * (ballGrowth S (rankOneL ε * R) : ℝ))) T :=
      hasPropagationLE_subtypeWeightedEmbed_conj S (fun _ ↦ (1 : ℂ)) (fun _ ↦ by simp) hTS_prop
    have hr_nn : 0 ≤ rankOneL ε * R := mul_nonneg (rankOneL_pos hε).le hR.le
    have hbg_pos : (1 : ℝ) ≤ (ballGrowth S (rankOneL ε * R) : ℝ) := by
      exact_mod_cast hS.pos_ballGrowth hr_nn
    have hbg_le : (ballGrowth S (rankOneL ε * R) : ℝ) ≤ (ballGrowth X (rankOneL ε * R) : ℝ) := by
      exact_mod_cast ballGrowth_subtype_le hX S hr_nn
    exact hprop_S.mono (rankOneH_monotoneOn_growth hε hR
      (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith))
  · have hPu_conj : ι.comp ((rankOneProj uS).comp ι.adjoint) = rankOneProj u := by
      ext f x
      simp only [ContinuousLinearMap.comp_apply, rankOneProj_apply_of_norm_eq_one huS_norm,
        rankOneProj_apply_of_norm_eq_one hu, map_smul, ContinuousLinearMap.adjoint_inner_right,
        hι_uS]
    have hdiff : T - rankOneProj u = ι.comp ((TS - rankOneProj uS).comp ι.adjoint) := by
      rw [← hPu_conj]; ext f x; simp [T]
    rw [hdiff]
    exact (norm_conj_le (norm_subtypeWeightedEmbed_le_one S _ _) _).trans hTS_norm

/-- **Theorem 3.1** (`thm:quantitative version of rank one complex case`,
`Quantitative_decomposition.tex`, lines 491–497): there exist functions
$L : (0, 1/10) \to (0, \infty)$ (non-increasing) and
$h : (0, 1/10) \times (0, \infty) \times [1, \infty) \to (0, \infty)$ (non-increasing in the
first variable and non-decreasing in the third) such that every $(\varepsilon, R)$-quasi-local
rank-one orthogonal projection $P$ on $\ell^2(X; \mathbb{C})$ over a bounded-geometry space $X$
is approximated within $4\varepsilon$ by an operator $T$ of propagation at most
$h(\varepsilon, R, 4 N_X(L(\varepsilon) R))$. -/
theorem exists_finiteProp_approx_rankOne_complex_thm :
    ∃ (L : ℝ → ℝ) (h : ℝ → ℝ → ℝ → ℝ),
      (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 10), 0 < L ε) ∧
      AntitoneOn L (Set.Ioo (0 : ℝ) (1 / 10)) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 10), ∀ R > (0 : ℝ), ∀ N ≥ (1 : ℝ), 0 < h ε R N) ∧
      (∀ R > (0 : ℝ), ∀ N ≥ (1 : ℝ),
        AntitoneOn (fun ε ↦ h ε R N) (Set.Ioo (0 : ℝ) (1 / 10))) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 10), ∀ R > (0 : ℝ),
        MonotoneOn (fun N ↦ h ε R N) (Set.Ici (1 : ℝ))) ∧
      (∀ (X : Type u) [PseudoMetricSpace X], HasBoundedGeometry X →
        ∀ (P : Ell2 X ℂ →L[ℂ] Ell2 X ℂ),
          P.adjoint = P → P.comp P = P → HasRank 1 P →
          ∀ {ε R : ℝ}, ε ∈ Set.Ioo (0 : ℝ) (1 / 10) → 0 < R →
            IsQuasiLocalAt ε R P →
            ∃ T : Ell2 X ℂ →L[ℂ] Ell2 X ℂ,
              HasPropagationLE (h ε R (4 * (ballGrowth X (L ε * R) : ℝ))) T ∧
              ‖T - P‖ ≤ 4 * ε) := by
  refine ⟨rankOneL, rankOneH,
    fun _ hε ↦ rankOneL_pos hε,
    rankOneL_antitoneOn,
    fun _ hε _ hR _ hN ↦ rankOneH_pos hε hR hN,
    fun _ hR _ hN ↦ rankOneH_antitoneOn_eps hR hN,
    fun _ hε _ hR ↦ rankOneH_monotoneOn_growth hε hR,
    fun X _ hX P hsa hidem hrank ε R hε hR hql ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := eq_rankOneProj_of_rank_one_proj hsa hidem hrank
  exact exists_finiteProp_approx_rankOneProj_complex hX hu hε hR hql

end Theorem31

end Papers.arxiv_2609_23004
