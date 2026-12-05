module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, Rajarshi Mukherjee, James
   M. Robins, Zixiao Wang, "Improved Variance Estimation in Homoskedastic Nonparametric
   Random-Design Regression via a Two-Scale Approach", arXiv:2609.08783v1,
   https://arxiv.org/abs/2609.08783. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08783.CertificateBoxes
public import Papers.arxiv_2609_08783.DyadicPartition
public import Papers.arxiv_2609_08783.HolderClasses
public import Papers.arxiv_2609_08783.ModelAndDesign
public import Papers.arxiv_2609_08783.PolySpace
public import Papers.arxiv_2609_08783.ProjectionMatrices
public import Papers.arxiv_2609_08783.TaylorCellBounds
public import Papers.arxiv_2609_08783.WitnessScreen
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Worst-Case Cell Bias and Projected Close-Pair Bias Bound

Defines the worst-case squared cell regression contrast `worstCaseCellBias`, the ideal polynomial
annihilation feasible set `idealCellFeasibleSet`, and the optimal cell value `idealCellOptVal`
from Section 3.2 of Dobriban, Mukherjee, Robins, and Wang (`arXiv:2609.08783v1`), proves
compactness, nonemptiness, attainment, and uniform Lipschitz regularity on bounded contrasts and
`[0, 1]^d`, and establishes the deterministic projected close-pair bias bound
(`lem:pe-bias bound`).

## Main declarations

* `Papers.«arxiv-2609.08783».worstCaseCellBias`, `idealCellFeasibleSet`, `idealCellOptVal`:
  worst-case squared bias `ℬ_Q(a)`, feasible unit annihilators `𝒜_Q`, and optimal value
  (`m.tex:484--496`).
* `Papers.«arxiv-2609.08783».isCompact_idealCellFeasibleSet`, `nonempty_idealCellFeasibleSet`,
  `exists_idealCellContrast_min`: compactness, nonemptiness for `q + 1 ≤ m`, and attainment.
* `Papers.«arxiv-2609.08783».lipschitzOnWith_worstCaseCellBias_closedBall`,
  `continuousOn_worstCaseCellBias`: uniform Lipschitz bound on `unitCube × closedBall 0 1`
  (hence on `unitCube × sphere 0 1`) and joint continuity.
* `Papers.«arxiv-2609.08783».projected_pair_bias_bound_local`, `projected_pair_bias_bound`,
  `feasibleContrastVec_worstCaseCellBias_le`, `feasibleCellContrastGlobal_bias_bound`:
  deterministic bias reduction `|(d_eᵀ R_Q f_Q) / √v_e| ≤ C H_n^{β_b} t` (`lem:pe-bias bound`).

## Source correspondence

* `m.tex`, Section 3.2 (`eq:ideal-cell-objective`, `eq:ideal-cell-optimization`, lines 484--496).
* `m.tex`, Section 3.4 (`lem:pe-bias bound`, lines 662--670) and Appendix A.1 (`m.tex:1130--1188`).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix NNReal Topology

namespace Papers.arxiv_2609_08783

/-! ### 1. Worst-case cell bias, ideal feasible set, and joint continuity -/

/-- Worst-case squared regression contrast `ℬ_Q(a) = sup_{f ∈ ℋ^{β_b}(L; U)} (aᵀ f_Q)²`
(`eq:ideal-cell-objective`, `m.tex:485--487`). -/
noncomputable def worstCaseCellBias (c : ModelConstants) {m : ℕ}
    (X_sub : Fin m → EuclideanSpace ℝ (Fin c.d)) (a : Fin m → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ f ∈ HolderBall c.β_b c.L c.U, r = (∑ k : Fin m, a k * f (X_sub k)) ^ 2}

lemma worstCaseCellBias_def (c : ModelConstants) {m : ℕ}
    (X_sub : Fin m → EuclideanSpace ℝ (Fin c.d)) (a : Fin m → ℝ) :
    worstCaseCellBias c X_sub a = sSup {r : ℝ |
      ∃ f ∈ HolderBall c.β_b c.L c.U, r = (∑ k : Fin m, a k * f (X_sub k)) ^ 2} := by
  rfl

/-- Ideal feasible contrast set `𝒜_Q = {a : ‖a‖₂ = 1, Φ_Qᵀ a = 0}`
(`eq:ideal-cell-optimization`, `m.tex:491--495`). -/
def idealCellFeasibleSet {d ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (X_sub : Fin m → EuclideanSpace ℝ (Fin d)) : Set (Fin m → ℝ) :=
  {a | a ⬝ᵥ a = 1 ∧ (designMatrix ψ (normCoord Q ∘ X_sub))ᵀ *ᵥ a = 0}

lemma idealCellFeasibleSet_def {d ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (X_sub : Fin m → EuclideanSpace ℝ (Fin d)) :
    idealCellFeasibleSet ψ Q X_sub =
      {a | a ⬝ᵥ a = 1 ∧ (designMatrix ψ (normCoord Q ∘ X_sub))ᵀ *ᵥ a = 0} := by
  rfl

@[simp]
lemma mem_idealCellFeasibleSet_iff {d ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (X_sub : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ) :
    a ∈ idealCellFeasibleSet ψ Q X_sub ↔
      a ⬝ᵥ a = 1 ∧ (designMatrix ψ (normCoord Q ∘ X_sub))ᵀ *ᵥ a = 0 := by
  rfl

/-- Optimal worst-case cell bias `inf_{a ∈ 𝒜_Q} ℬ_Q(a)` (`eq:ideal-cell-optimization`). -/
noncomputable def idealCellOptVal (c : ModelConstants) {ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) (Q : CellIndex c.d r)
    (X_sub : Fin m → EuclideanSpace ℝ (Fin c.d)) : ℝ :=
  sInf (worstCaseCellBias c X_sub '' idealCellFeasibleSet ψ Q X_sub)

lemma idealCellOptVal_def (c : ModelConstants) {ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) (Q : CellIndex c.d r)
    (X_sub : Fin m → EuclideanSpace ℝ (Fin c.d)) :
    idealCellOptVal c ψ Q X_sub =
      sInf (worstCaseCellBias c X_sub '' idealCellFeasibleSet ψ Q X_sub) := by
  rfl

lemma worstCaseCellBias_nonneg (c : ModelConstants) {m : ℕ}
    (X_sub : Fin m → EuclideanSpace ℝ (Fin c.d)) (a : Fin m → ℝ) :
    0 ≤ worstCaseCellBias c X_sub a := by
  rw [worstCaseCellBias_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hr⟩ => hr ▸ sq_nonneg _

private lemma holderBall_nonempty (c : ModelConstants) :
    (HolderBall c.β_b c.L c.U).Nonempty := by
  have hU : c.U.Nonempty := (nonempty_unitCube c.d).mono c.unitCube_subset_U
  exact ⟨fun _ => 0, const_mem_holderBall 0 hU (by simpa using c.zero_lt_L.le)⟩

lemma worstCaseCellBias_bddAbove (c : ModelConstants) {m : ℕ}
    {X_sub : Fin m → EuclideanSpace ℝ (Fin c.d)} (hX : ∀ k : Fin m, X_sub k ∈ c.U)
    (a : Fin m → ℝ) :
    BddAbove {r : ℝ |
      ∃ f ∈ HolderBall c.β_b c.L c.U, r = (∑ k : Fin m, a k * f (X_sub k)) ^ 2} := by
  refine ⟨(c.L * ∑ k : Fin m, |a k|) ^ 2, ?_⟩
  rintro r ⟨f, hf, rfl⟩
  have hL : 0 ≤ c.L := c.zero_lt_L.le
  have hsum : |∑ k : Fin m, a k * f (X_sub k)| ≤ c.L * ∑ k : Fin m, |a k| := by
    calc
      |∑ k : Fin m, a k * f (X_sub k)|
          ≤ ∑ k : Fin m, |a k * f (X_sub k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin m, |a k| * c.L := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_le_of_memHolderBall hf (hX k)) (abs_nonneg _)
      _ = c.L * ∑ k : Fin m, |a k| := by rw [← Finset.sum_mul, mul_comm]
  rw [← sq_abs (∑ k : Fin m, a k * f (X_sub k))]
  exact pow_le_pow_left₀ (abs_nonneg _) hsum 2

lemma worstCaseCellBias_bddAbove_unitCube (c : ModelConstants) {m : ℕ}
    {X_sub : Fin m → EuclideanSpace ℝ (Fin c.d)} (hX : ∀ k : Fin m, X_sub k ∈ unitCube c.d)
    (a : Fin m → ℝ) :
    BddAbove {r : ℝ |
      ∃ f ∈ HolderBall c.β_b c.L c.U, r = (∑ k : Fin m, a k * f (X_sub k)) ^ 2} :=
  worstCaseCellBias_bddAbove c (fun k => c.unitCube_subset_U (hX k)) a

lemma worstCaseCellBias_le_mul_dotProduct (c : ModelConstants) {m : ℕ}
    {X_sub : Fin m → EuclideanSpace ℝ (Fin c.d)} (hX : ∀ k : Fin m, X_sub k ∈ c.U)
    (a : Fin m → ℝ) :
    worstCaseCellBias c X_sub a ≤ c.L ^ 2 * (m : ℝ) * (a ⬝ᵥ a) := by
  rw [worstCaseCellBias_def]
  obtain ⟨f₀, hf₀⟩ := holderBall_nonempty c
  refine csSup_le ⟨_, ⟨f₀, hf₀, rfl⟩⟩ ?_
  rintro r ⟨f, hf, rfl⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun k => f (X_sub k))
  have hf_sq : ∑ k : Fin m, f (X_sub k) ^ 2 ≤ (m : ℝ) * c.L ^ 2 := by
    calc
      ∑ k : Fin m, f (X_sub k) ^ 2 ≤ ∑ _k : Fin m, c.L ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← sq_abs (f (X_sub k))]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_of_memHolderBall hf (hX k)) 2
      _ = (m : ℝ) * c.L ^ 2 := by simp
  have ha_sq : (∑ k : Fin m, a k ^ 2) = a ⬝ᵥ a := by
    simp [dotProduct, sq]
  calc
    (∑ k : Fin m, a k * f (X_sub k)) ^ 2
        ≤ (∑ k : Fin m, a k ^ 2) * ∑ k : Fin m, f (X_sub k) ^ 2 := hcs
    _ ≤ (a ⬝ᵥ a) * ((m : ℝ) * c.L ^ 2) := by
        rw [ha_sq]
        exact mul_le_mul_of_nonneg_left hf_sq (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    _ = c.L ^ 2 * (m : ℝ) * (a ⬝ᵥ a) := by ring

lemma abs_dotProduct_sq_le_worstCaseCellBias (c : ModelConstants) {m : ℕ}
    {X_sub : Fin m → EuclideanSpace ℝ (Fin c.d)} (hX : ∀ k : Fin m, X_sub k ∈ c.U)
    (a : Fin m → ℝ) {f : EuclideanSpace ℝ (Fin c.d) → ℝ} (hf : f ∈ HolderBall c.β_b c.L c.U) :
    (a ⬝ᵥ (fun k => f (X_sub k))) ^ 2 ≤ worstCaseCellBias c X_sub a := by
  rw [worstCaseCellBias_def]
  exact le_csSup (worstCaseCellBias_bddAbove c hX a) ⟨f, hf, rfl⟩

lemma theta_dotProduct_sq_le_worstCaseCellBias {c : ModelConstants} {θ : RegressionParam c.d}
    (hθ : InTheta c θ) {m : ℕ} {X_sub : Fin m → EuclideanSpace ℝ (Fin c.d)}
    (hX : ∀ k : Fin m, X_sub k ∈ unitCube c.d) (a : Fin m → ℝ) :
    (a ⬝ᵥ (fun k => θ.f (X_sub k))) ^ 2 ≤ worstCaseCellBias c X_sub a := by
  rw [InTheta_def] at hθ
  rcases hθ.2.1 with ⟨fExt, hfExt, hEq⟩
  have hdot : a ⬝ᵥ (fun k => θ.f (X_sub k)) = a ⬝ᵥ (fun k => fExt (X_sub k)) := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [hEq (X_sub k) (hX k)]
  rw [hdot]
  exact abs_dotProduct_sq_le_worstCaseCellBias c (fun k => c.unitCube_subset_U (hX k)) a hfExt

lemma worstCaseCellBias_le_of_forall (c : ModelConstants) {m : ℕ}
    (X_sub : Fin m → EuclideanSpace ℝ (Fin c.d)) (a : Fin m → ℝ) {B : ℝ} (_hB : 0 ≤ B)
    (h : ∀ f ∈ HolderBall c.β_b c.L c.U, (a ⬝ᵥ (fun k => f (X_sub k))) ^ 2 ≤ B) :
    worstCaseCellBias c X_sub a ≤ B := by
  rw [worstCaseCellBias_def]
  obtain ⟨f₀, hf₀⟩ := holderBall_nonempty c
  refine csSup_le ⟨_, ⟨f₀, hf₀, rfl⟩⟩ ?_
  rintro r ⟨f, hf, rfl⟩
  exact h f hf

lemma isClosed_idealCellFeasibleSet {d ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (X_sub : Fin m → EuclideanSpace ℝ (Fin d)) :
    IsClosed (idealCellFeasibleSet ψ Q X_sub) := by
  let M : Matrix (Fin q) (Fin m) ℝ := (designMatrix ψ (normCoord Q ∘ X_sub))ᵀ
  have h1 : IsClosed {a : Fin m → ℝ | a ⬝ᵥ a = 1} := by
    have hc : Continuous fun a : Fin m → ℝ => a ⬝ᵥ a := by
      simp only [dotProduct]
      fun_prop
    exact isClosed_singleton.preimage hc
  have h2 : IsClosed {a : Fin m → ℝ | M *ᵥ a = 0} := by
    have hc : Continuous fun a : Fin m → ℝ => M *ᵥ a :=
      continuous_pi fun i => by
        simp only [Matrix.mulVec, dotProduct]
        fun_prop
    exact isClosed_singleton.preimage hc
  rw [idealCellFeasibleSet_def]
  exact h1.inter h2

lemma idealCellFeasibleSet_subset_closedBall {d ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (X_sub : Fin m → EuclideanSpace ℝ (Fin d)) :
    idealCellFeasibleSet ψ Q X_sub ⊆ Metric.closedBall (0 : Fin m → ℝ) 1 := by
  intro a ha
  rw [mem_idealCellFeasibleSet_iff] at ha
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  have hsq : (a k) ^ 2 ≤ 1 := by
    have hle : a k * a k ≤ ∑ j : Fin m, a j * a j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (a j)) (Finset.mem_univ k)
    rw [← sq] at hle
    exact hle.trans_eq ha.1
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_one.mpr hsq

lemma isCompact_idealCellFeasibleSet {d ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (X_sub : Fin m → EuclideanSpace ℝ (Fin d)) :
    IsCompact (idealCellFeasibleSet ψ Q X_sub) :=
  (isCompact_closedBall (0 : Fin m → ℝ) 1).of_isClosed_subset
    (isClosed_idealCellFeasibleSet ψ Q X_sub) (idealCellFeasibleSet_subset_closedBall ψ Q X_sub)

theorem nonempty_idealCellFeasibleSet {d ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r)
    (X_sub : Fin m → EuclideanSpace ℝ (Fin d)) (hm : q + 1 ≤ m) :
    (idealCellFeasibleSet ψ Q X_sub).Nonempty := by
  let A : Matrix (Fin q) (Fin m) ℝ := (designMatrix ψ (normCoord Q ∘ X_sub))ᵀ
  let T : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ) := A.mulVecLin
  have hnull := LinearMap.finrank_range_add_finrank_ker T
  have hdom : Module.finrank ℝ (Fin m → ℝ) = m := Module.finrank_fin_fun ℝ
  have hrange : Module.finrank ℝ (LinearMap.range T) ≤ q := by
    calc
      Module.finrank ℝ (LinearMap.range T) ≤ Module.finrank ℝ (Fin q → ℝ) :=
        Submodule.finrank_le _
      _ = q := Module.finrank_fin_fun ℝ
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact (lt_irrefl 0) hker_pos
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hv_dot_pos : 0 < v ⬝ᵥ v := by
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h0 : v ⬝ᵥ v = 0 := le_antisymm hle hnn
    exact hv_ne (dotProduct_self_eq_zero.mp h0)
  let s : ℝ := Real.sqrt (v ⬝ᵥ v)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hv_dot_pos
  refine ⟨s⁻¹ • v, ?_⟩
  rw [mem_idealCellFeasibleSet_iff]
  refine ⟨?_, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hv_dot_pos.le, inv_mul_cancel₀ hv_dot_pos.ne']
  · have hTv : A *ᵥ v = 0 := LinearMap.mem_ker.mp hv_ker
    rw [Matrix.mulVec_smul, hTv, smul_zero]

lemma idealCellOptVal_nonneg (c : ModelConstants) {ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) (Q : CellIndex c.d r)
    (X_sub : Fin m → EuclideanSpace ℝ (Fin c.d)) :
    0 ≤ idealCellOptVal c ψ Q X_sub := by
  rw [idealCellOptVal_def]
  exact Real.sInf_nonneg fun _ ⟨a, _, ha⟩ => ha ▸ worstCaseCellBias_nonneg c X_sub a

lemma idealCellOptVal_le_of_mem (c : ModelConstants) {ℓ m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) (Q : CellIndex c.d r)
    (X_sub : Fin m → EuclideanSpace ℝ (Fin c.d)) {a : Fin m → ℝ}
    (ha : a ∈ idealCellFeasibleSet ψ Q X_sub) :
    idealCellOptVal c ψ Q X_sub ≤ worstCaseCellBias c X_sub a := by
  rw [idealCellOptVal_def]
  refine csInf_le ?_ ⟨a, ha, rfl⟩
  exact ⟨0, fun _ ⟨b, _, hb⟩ => hb ▸ worstCaseCellBias_nonneg c X_sub b⟩

private lemma iteratedFDeriv_one_eq_of_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) {n : ℕ} (hn : n = 1) (v : Fin n → E) (w : E) (hv : ∀ k, v k = w) :
    iteratedFDeriv ℝ n f x v = iteratedFDeriv ℝ 1 f x (fun _ => w) := by
  subst hn
  congr 1
  ext k
  exact hv k

lemma abs_sub_le_of_memHolderBall_unitCube (c : ModelConstants)
    {f : EuclideanSpace ℝ (Fin c.d) → ℝ} (hf : f ∈ HolderBall c.β_b c.L c.U)
    {x y : EuclideanSpace ℝ (Fin c.d)} (hx : x ∈ unitCube c.d) (hy : y ∈ unitCube c.d) :
    |f x - f y| ≤ (c.d : ℝ) * c.L * ‖x - y‖ := by
  have hfB : MemHolderBall c.β_b c.L c.U f := mem_holderBall_iff.mp hf
  have hℓ : 1 ≤ ellSmooth c.β_b := one_le_ellSmooth c.one_lt_βb
  have hdiff : ∀ z ∈ unitCube c.d, DifferentiableAt ℝ f z := fun z hz =>
    (hfB.contDiffOn.contDiffAt (c.isOpen_U.mem_nhds (c.unitCube_subset_U hz))).differentiableAt
      (by exact_mod_cast Nat.ne_of_gt hℓ)
  have hL_nn : 0 ≤ c.L := c.zero_lt_L.le
  have hbound : ∀ z ∈ unitCube c.d, ‖fderiv ℝ f z‖ ≤ (c.d : ℝ) * c.L := by
    intro z hz
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv_sum : v = ∑ j : Fin c.d, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    have hfd_sum : fderiv ℝ f z v =
        ∑ j : Fin c.d, v j * fderiv ℝ f z (EuclideanSpace.single j (1 : ℝ)) := by
      conv_lhs => rw [hv_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
    have hpartial : ∀ j : Fin c.d,
        |fderiv ℝ f z (EuclideanSpace.single j (1 : ℝ))| ≤ c.L := by
      intro j
      let ν : Fin c.d → ℕ := Pi.single j 1
      have hν_sum : ∑ i : Fin c.d, ν i = 1 := by simp [ν]
      have hν_mem : ν ∈ multiIndexFinsetLe c.d (ellSmooth c.β_b) :=
        mem_multiIndexFinsetLe_iff.mpr (hν_sum ▸ hℓ)
      have hbas : ∀ k : Fin (∑ i : Fin c.d, ν i),
          basisTuple ν k = EuclideanSpace.single j (1 : ℝ) := by
        intro k
        rw [basisTuple_def]
        dsimp only
        have hm : 0 < ν (finSigmaFinEquiv.symm k).1 :=
          Nat.pos_of_ne_zero (Fin.pos (finSigmaFinEquiv.symm k).2).ne'
        have hij : (finSigmaFinEquiv.symm k).1 = j := by
          by_contra hne
          simp [ν, hne] at hm
        rw [hij]
      have heq : fderiv ℝ f z (EuclideanSpace.single j (1 : ℝ)) = partialDeriv ν f z := by
        rw [← iteratedFDeriv_one_apply (f := f) (x := z)
          (fun _ : Fin 1 => EuclideanSpace.single j (1 : ℝ)), partialDeriv_def]
        exact (iteratedFDeriv_one_eq_of_sum f z hν_sum (basisTuple ν)
          (EuclideanSpace.single j (1 : ℝ)) hbas).symm
      rw [heq]
      exact abs_partialDeriv_le_of_memHolderBall hf hν_mem (c.unitCube_subset_U hz)
    calc
      ‖fderiv ℝ f z v‖ = |∑ j : Fin c.d, v j * fderiv ℝ f z (EuclideanSpace.single j (1 : ℝ))| := by
        rw [Real.norm_eq_abs, hfd_sum]
      _ ≤ ∑ j : Fin c.d, |v j * fderiv ℝ f z (EuclideanSpace.single j (1 : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin c.d, ‖v‖ * c.L := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul (PiLp.norm_apply_le v j) (hpartial j) (abs_nonneg _) (norm_nonneg _)
      _ = (c.d : ℝ) * c.L * ‖v‖ := by simp; ring
  simpa [Real.norm_eq_abs] using
    (convex_unitCube c.d).norm_image_sub_le_of_norm_fderiv_le hdiff hbound hy hx

private lemma abs_worstCaseCellBias_sub_le_aux (c : ModelConstants) {m : ℕ}
    {X_sub X_sub' : Fin m → EuclideanSpace ℝ (Fin c.d)}
    (hX : ∀ k : Fin m, X_sub k ∈ unitCube c.d)
    (hX' : ∀ k : Fin m, X_sub' k ∈ unitCube c.d) (a a' : Fin m → ℝ) :
    worstCaseCellBias c X_sub a - worstCaseCellBias c X_sub' a' ≤
      (m : ℝ) ^ 2 * c.L ^ 2 * (‖a‖ + ‖a'‖) *
        (‖a - a'‖ + (c.d : ℝ) * max ‖a‖ ‖a'‖ * ‖X_sub - X_sub'‖) := by
  have hL_nn : 0 ≤ c.L := c.zero_lt_L.le
  let Δ : ℝ := (m : ℝ) ^ 2 * c.L ^ 2 * (‖a‖ + ‖a'‖) *
    (‖a - a'‖ + (c.d : ℝ) * max ‖a‖ ‖a'‖ * ‖X_sub - X_sub'‖)
  have hΔ_nn : 0 ≤ Δ := by positivity
  rw [sub_le_iff_le_add]
  refine worstCaseCellBias_le_of_forall c X_sub a
    (add_nonneg hΔ_nn (worstCaseCellBias_nonneg c X_sub' a')) fun f hf => ?_
  let u : ℝ := a ⬝ᵥ (fun k => f (X_sub k))
  let v : ℝ := a' ⬝ᵥ (fun k => f (X_sub' k))
  have hu_le : |u| ≤ (m : ℝ) * c.L * ‖a‖ := by
    calc
      |u| ≤ ∑ k : Fin m, |a k * f (X_sub k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin m, ‖a‖ * c.L := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm a k)
          (abs_le_of_memHolderBall hf (c.unitCube_subset_U (hX k))) (abs_nonneg _) (norm_nonneg _)
      _ = (m : ℝ) * c.L * ‖a‖ := by simp; ring
  have hv_le : |v| ≤ (m : ℝ) * c.L * ‖a'‖ := by
    calc
      |v| ≤ ∑ k : Fin m, |a' k * f (X_sub' k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin m, ‖a'‖ * c.L := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm a' k)
          (abs_le_of_memHolderBall hf (c.unitCube_subset_U (hX' k))) (abs_nonneg _) (norm_nonneg _)
      _ = (m : ℝ) * c.L * ‖a'‖ := by simp; ring
  have huv_add : |u + v| ≤ (m : ℝ) * c.L * (‖a‖ + ‖a'‖) :=
    (abs_add_le u v).trans (by linarith)
  have huv_sub : |u - v| ≤
      (m : ℝ) * c.L * (‖a - a'‖ + (c.d : ℝ) * max ‖a‖ ‖a'‖ * ‖X_sub - X_sub'‖) := by
    have hsplit : u - v =
        ∑ k : Fin m, ((a k - a' k) * f (X_sub k) + a' k * (f (X_sub k) - f (X_sub' k))) := by
      simp only [u, v, dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsplit]
    calc
      |∑ k : Fin m, ((a k - a' k) * f (X_sub k) + a' k * (f (X_sub k) - f (X_sub' k)))|
          ≤ ∑ k : Fin m, |(a k - a' k) * f (X_sub k) + a' k * (f (X_sub k) - f (X_sub' k))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin m, (c.L * ‖a - a'‖ + max ‖a‖ ‖a'‖ * ((c.d : ℝ) * c.L * ‖X_sub - X_sub'‖)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, mul_comm (c.L)]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (a - a') k)
            (abs_le_of_memHolderBall hf (c.unitCube_subset_U (hX k))) (abs_nonneg _) (norm_nonneg _)
        · rw [abs_mul]
          refine mul_le_mul ((norm_le_pi_norm a' k).trans (le_max_right _ _)) ?_ (abs_nonneg _)
            (le_trans (norm_nonneg _) (le_max_right _ _))
          exact (abs_sub_le_of_memHolderBall_unitCube c hf (hX k) (hX' k)).trans
            (mul_le_mul_of_nonneg_left (norm_le_pi_norm (X_sub - X_sub') k) (by positivity))
      _ = (m : ℝ) * c.L * (‖a - a'‖ + (c.d : ℝ) * max ‖a‖ ‖a'‖ * ‖X_sub - X_sub'‖) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
  have hsq_diff : u ^ 2 - v ^ 2 ≤ Δ := by
    calc
      u ^ 2 - v ^ 2 ≤ |u ^ 2 - v ^ 2| := le_abs_self _
      _ = |u - v| * |u + v| := by rw [show u ^ 2 - v ^ 2 = (u - v) * (u + v) by ring, abs_mul]
      _ ≤ ((m : ℝ) * c.L * (‖a - a'‖ + (c.d : ℝ) * max ‖a‖ ‖a'‖ * ‖X_sub - X_sub'‖)) *
          ((m : ℝ) * c.L * (‖a‖ + ‖a'‖)) :=
        mul_le_mul huv_sub huv_add (abs_nonneg _) (by positivity)
      _ = Δ := by dsimp only [Δ]; ring
  have hv_le_bias : v ^ 2 ≤ worstCaseCellBias c X_sub' a' :=
    abs_dotProduct_sq_le_worstCaseCellBias c (fun k => c.unitCube_subset_U (hX' k)) a' hf
  linarith

lemma abs_worstCaseCellBias_sub_le (c : ModelConstants) {m : ℕ}
    {X_sub X_sub' : Fin m → EuclideanSpace ℝ (Fin c.d)}
    (hX : ∀ k : Fin m, X_sub k ∈ unitCube c.d)
    (hX' : ∀ k : Fin m, X_sub' k ∈ unitCube c.d) (a a' : Fin m → ℝ) :
    |worstCaseCellBias c X_sub a - worstCaseCellBias c X_sub' a'| ≤
      (m : ℝ) ^ 2 * c.L ^ 2 * (‖a‖ + ‖a'‖) *
        (‖a - a'‖ + (c.d : ℝ) * max ‖a‖ ‖a'‖ * ‖X_sub - X_sub'‖) := by
  refine abs_sub_le_iff.mpr ⟨abs_worstCaseCellBias_sub_le_aux c hX hX' a a', ?_⟩
  have hsym := abs_worstCaseCellBias_sub_le_aux c hX' hX a' a
  rwa [add_comm ‖a'‖ ‖a‖, norm_sub_rev a' a, max_comm ‖a'‖ ‖a‖, norm_sub_rev X_sub' X_sub] at hsym

theorem lipschitzOnWith_worstCaseCellBias_closedBall (c : ModelConstants) (m : ℕ) :
    LipschitzOnWith
      ⟨2 * (m : ℝ) ^ 2 * c.L ^ 2 * (1 + (c.d : ℝ)), by positivity⟩
      (fun p : (Fin m → EuclideanSpace ℝ (Fin c.d)) × (Fin m → ℝ) =>
        worstCaseCellBias c p.1 p.2)
      ({X_sub | ∀ k : Fin m, X_sub k ∈ unitCube c.d} ×ˢ
        Metric.closedBall (0 : Fin m → ℝ) 1) := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun p hp q hq => ?_
  have ha : ‖p.2‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2
  have ha' : ‖q.2‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2
  have h1 : ‖p.2 - q.2‖ ≤ dist p q :=
    (dist_eq_norm p.2 q.2).symm.trans_le
      ((le_max_right _ _).trans_eq (Prod.dist_eq (x := p) (y := q)).symm)
  have h2 : ‖p.1 - q.1‖ ≤ dist p q :=
    (dist_eq_norm p.1 q.1).symm.trans_le
      ((le_max_left _ _).trans_eq (Prod.dist_eq (x := p) (y := q)).symm)
  have hdiff := abs_worstCaseCellBias_sub_le c hp.1 hq.1 p.2 q.2
  rw [Real.dist_eq]
  refine hdiff.trans ?_
  have hL : 0 ≤ c.L := c.zero_lt_L.le
  have hsum_norm : ‖p.2‖ + ‖q.2‖ ≤ 2 := by linarith
  have hmax : max ‖p.2‖ ‖q.2‖ ≤ 1 := max_le ha ha'
  have hfactor : ‖p.2 - q.2‖ + (c.d : ℝ) * max ‖p.2‖ ‖q.2‖ * ‖p.1 - q.1‖ ≤
      (1 + (c.d : ℝ)) * dist p q := by
    calc
      ‖p.2 - q.2‖ + (c.d : ℝ) * max ‖p.2‖ ‖q.2‖ * ‖p.1 - q.1‖
          ≤ dist p q + (c.d : ℝ) * 1 * dist p q := by gcongr
      _ = (1 + (c.d : ℝ)) * dist p q := by ring
  calc
    (m : ℝ) ^ 2 * c.L ^ 2 * (‖p.2‖ + ‖q.2‖) *
        (‖p.2 - q.2‖ + (c.d : ℝ) * max ‖p.2‖ ‖q.2‖ * ‖p.1 - q.1‖)
        ≤ (m : ℝ) ^ 2 * c.L ^ 2 * 2 * ((1 + (c.d : ℝ)) * dist p q) := by
          gcongr
    _ = 2 * (m : ℝ) ^ 2 * c.L ^ 2 * (1 + (c.d : ℝ)) * dist p q := by ring

theorem uniformContinuousOn_worstCaseCellBias_sphere (c : ModelConstants) (m : ℕ) :
    UniformContinuousOn
      (fun p : (Fin m → EuclideanSpace ℝ (Fin c.d)) × (Fin m → ℝ) =>
        worstCaseCellBias c p.1 p.2)
      ({X_sub | ∀ k : Fin m, X_sub k ∈ unitCube c.d} ×ˢ Metric.sphere (0 : Fin m → ℝ) 1) :=
  (lipschitzOnWith_worstCaseCellBias_closedBall c m).uniformContinuousOn.mono
    (Set.prod_mono Subset.rfl Metric.sphere_subset_closedBall)

theorem continuousOn_worstCaseCellBias (c : ModelConstants) (m : ℕ) :
    ContinuousOn
      (fun p : (Fin m → EuclideanSpace ℝ (Fin c.d)) × (Fin m → ℝ) =>
        worstCaseCellBias c p.1 p.2)
      ({X_sub | ∀ k : Fin m, X_sub k ∈ unitCube c.d} ×ˢ Set.univ) := by
  intro p hp
  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
  let K : ℝ := (m : ℝ) ^ 2 * c.L ^ 2 * (2 * ‖p.2‖ + 1) * (1 + (c.d : ℝ) * (‖p.2‖ + 1)) + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK_pos), fun q hq hd => ?_⟩
  have hq2 : ‖q.2‖ ≤ ‖p.2‖ + 1 := by
    have hdist : dist q.2 p.2 < 1 :=
      ((le_max_right _ _).trans_eq (Prod.dist_eq (x := q) (y := p)).symm).trans_lt
        (hd.trans_le (min_le_left _ _))
    calc
      ‖q.2‖ ≤ ‖p.2‖ + ‖q.2 - p.2‖ := norm_le_insert' q.2 p.2
      _ ≤ ‖p.2‖ + 1 := by linarith [dist_eq_norm q.2 p.2 ▸ hdist.le]
  have h1 : ‖q.2 - p.2‖ ≤ dist q p :=
    (dist_eq_norm q.2 p.2).symm.trans_le
      ((le_max_right _ _).trans_eq (Prod.dist_eq (x := q) (y := p)).symm)
  have h2 : ‖q.1 - p.1‖ ≤ dist q p :=
    (dist_eq_norm q.1 p.1).symm.trans_le
      ((le_max_left _ _).trans_eq (Prod.dist_eq (x := q) (y := p)).symm)
  have hL : 0 ≤ c.L := c.zero_lt_L.le
  have hdiff := abs_worstCaseCellBias_sub_le c hq.1 hp.1 q.2 p.2
  rw [Real.dist_eq]
  calc
    |worstCaseCellBias c q.1 q.2 - worstCaseCellBias c p.1 p.2|
        ≤ (m : ℝ) ^ 2 * c.L ^ 2 * (‖q.2‖ + ‖p.2‖) *
          (‖q.2 - p.2‖ + (c.d : ℝ) * max ‖q.2‖ ‖p.2‖ * ‖q.1 - p.1‖) := hdiff
    _ ≤ (m : ℝ) ^ 2 * c.L ^ 2 * (2 * ‖p.2‖ + 1) *
          (dist q p + (c.d : ℝ) * (‖p.2‖ + 1) * dist q p) := by
        have hsum : ‖q.2‖ + ‖p.2‖ ≤ 2 * ‖p.2‖ + 1 := by linarith [hq2]
        have hmax : max ‖q.2‖ ‖p.2‖ ≤ ‖p.2‖ + 1 := max_le hq2 (by linarith)
        have hfac : ‖q.2 - p.2‖ + (c.d : ℝ) * max ‖q.2‖ ‖p.2‖ * ‖q.1 - p.1‖ ≤
            dist q p + (c.d : ℝ) * (‖p.2‖ + 1) * dist q p := by gcongr
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity)) hfac
          (by positivity) (by positivity)
    _ = (K - 1) * dist q p := by dsimp only [K]; ring
    _ < K * (ε / K) := by
        have hlt : dist q p < ε / K := hd.trans_le (min_le_right _ _)
        nlinarith [dist_nonneg (x := q) (y := p)]
    _ = ε := mul_div_cancel₀ ε hK_pos.ne'

/-- Existence of a minimizer `a ∈ 𝒜_Q` attaining `idealCellOptVal` (`lem:existence_aqstar`,
`m.tex:546--556, 1130--1157`). -/
theorem exists_idealCellContrast_min (c : ModelConstants) {m q r : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (Q : CellIndex c.d r) {X_sub : Fin m → EuclideanSpace ℝ (Fin c.d)}
    (hm : q + 1 ≤ m) (hX : ∀ k : Fin m, X_sub k ∈ unitCube c.d) :
    ∃ a ∈ idealCellFeasibleSet ψ Q X_sub,
      worstCaseCellBias c X_sub a = idealCellOptVal c ψ Q X_sub := by
  have hcomp := isCompact_idealCellFeasibleSet ψ Q X_sub
  have hne := nonempty_idealCellFeasibleSet ψ Q X_sub hm
  have hcont : ContinuousOn (fun a : Fin m → ℝ => worstCaseCellBias c X_sub a)
      (idealCellFeasibleSet ψ Q X_sub) := by
    have hf : Continuous (fun a : Fin m → ℝ => (X_sub, a)) :=
      continuous_const.prodMk continuous_id
    have hcomp' := (continuousOn_worstCaseCellBias c m).comp hf.continuousOn
      (fun a (_ : a ∈ idealCellFeasibleSet ψ Q X_sub) => ⟨hX, Set.mem_univ a⟩)
    exact hcomp'
  obtain ⟨a, ha_mem, ha_min⟩ := hcomp.exists_isMinOn hne hcont
  refine ⟨a, ha_mem, le_antisymm ?_ (idealCellOptVal_le_of_mem c ψ Q X_sub ha_mem)⟩
  rw [idealCellOptVal_def]
  exact le_csInf (hne.image _) fun _ ⟨b, hb, hb_eq⟩ => hb_eq ▸ ha_min hb

/-! ### 2. Projected close-pair bias bound (`lem:pe-bias bound`, `m.tex:662--670, 1161--1188`) -/

private lemma posSemidef_dotProduct_mulVec_cauchy_schwarz {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.PosSemidef) (u w : Fin q → ℝ) :
    |u ⬝ᵥ (M *ᵥ w)| ≤ Real.sqrt (u ⬝ᵥ (M *ᵥ u)) * Real.sqrt (w ⬝ᵥ (M *ᵥ w)) := by
  have hsym : Mᵀ = M := hM.isHermitian.eq
  have hquad : ∀ s : ℝ, 0 ≤ (s • u + w) ⬝ᵥ (M *ᵥ (s • u + w)) := fun s =>
    by simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (s • u + w)
  have hexp : ∀ s : ℝ, (s • u + w) ⬝ᵥ (M *ᵥ (s • u + w)) =
      (u ⬝ᵥ (M *ᵥ u)) * s ^ 2 + 2 * (u ⬝ᵥ (M *ᵥ w)) * s + (w ⬝ᵥ (M *ᵥ w)) := by
    intro s
    have hwu : w ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ w) := by
      calc
        w ⬝ᵥ (M *ᵥ u) = (Mᵀ *ᵥ w) ⬝ᵥ u := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = (M *ᵥ w) ⬝ᵥ u := by rw [hsym]
        _ = u ⬝ᵥ (M *ᵥ w) := dotProduct_comm _ _
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hwu]
    ring
  set A := u ⬝ᵥ (M *ᵥ u)
  set B := u ⬝ᵥ (M *ᵥ w)
  set C := w ⬝ᵥ (M *ᵥ w)
  have hA : 0 ≤ A := by simpa [A] using hM.dotProduct_mulVec_nonneg u
  have hC : 0 ≤ C := by simpa [C] using hM.dotProduct_mulVec_nonneg w
  have hsq : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hBne
        have hlt := hquad (-(C + 1) / (2 * B))
        rw [hexp, hA0, zero_mul, zero_add] at hlt
        have heq : 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by
          field_simp [hBne]
          ring
        linarith
      rw [hB0, hA0]
      norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hmin := hquad (-B / A)
      rw [hexp] at hmin
      have heq : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
        field_simp [hA0]
        ring
      rw [heq, le_div_iff₀' hA_pos] at hmin
      linarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hA]
  exact Real.sqrt_le_sqrt hsq

/-- Deterministic projected close-pair bias bound (`lem:pe-bias bound`,
`m.tex:662--670, 1161--1188`). -/
theorem projected_pair_bias_bound_local (c : ModelConstants) (hd : 0 < c.d) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    {κ v0 : ℝ} (hκ : 0 < κ) (hv0 : 0 < v0) :
    ∃ C > 0, ∀ (r : ℕ) (Q : CellIndex c.d r) {m : ℕ} (_hm : 0 < m)
      (X_sub : Fin m → EuclideanSpace ℝ (Fin c.d)),
      (∀ k : Fin m, X_sub k ∈ cellSet hd r Q) →
      κ ≤ scaledGramMinEig ψ (normCoord Q ∘ X_sub) →
      ∀ {r₀ s₀ : Fin m} {t : ℝ},
      0 ≤ t → t ≤ 1 →
      linfNorm (normCoord Q (X_sub r₀) - normCoord Q (X_sub s₀)) ≤ t →
      v0 ≤ pairResidNormSq ψ (normCoord Q ∘ X_sub) r₀ s₀ →
      ∀ f ∈ HolderBall c.β_b c.L c.U,
        let U := normCoord Q ∘ X_sub
        let v := pairResidNormSq ψ U r₀ s₀
        let fVec := fun k => f (X_sub k)
        |(pairContrast r₀ s₀ ⬝ᵥ (residMatrix ψ U *ᵥ fVec)) / Real.sqrt v| ≤
          C * ((2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)) ^ c.β_b * t := by
  obtain ⟨CT, hCT_pos, hCT⟩ := cell_taylor_remainder_bounds c.one_lt_βb c.zero_lt_L.le
    (by norm_num : (0 : ℝ) < 2) c.isOpen_U c.unitCube_subset_U
  obtain ⟨Bψ, hBψ_pos, hBψ⟩ := (basis_bounded_and_lipschitz ψ).1
  obtain ⟨Lψ, hLψ_pos, hLψ⟩ := (basis_bounded_and_lipschitz ψ).2
  let C : ℝ := (CT * Real.sqrt c.d + κ⁻¹ * Lψ * Real.sqrt c.d * Bψ * CT) / Real.sqrt v0 + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun r Q m hm X_sub hX hscr r₀ s₀ t ht0 _ht1 hclose hv f hf => ?_⟩
  have hq : 0 < q := basis_dim_pos ψ
  let U : Fin m → EuclideanSpace ℝ (Fin c.d) := normCoord Q ∘ X_sub
  let v : ℝ := pairResidNormSq ψ U r₀ s₀
  let fVec : Fin m → ℝ := fun k => f (X_sub k)
  let H : ℝ := (2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)
  have hH_nn : 0 ≤ H := by positivity
  have hU_cube : ∀ k : Fin m, U k ∈ unitCube c.d := fun k =>
    normCoord_mem_unitCube_of_mem_cellSet (hX k)
  have hside : ∀ j : Fin c.d, 0 ≤ cellSide c.d r j ∧ cellSide c.d r j ≤ 2 * H := fun j =>
    ⟨(cellSide_pos c.d r j).le, (cellSide_aspect_bounds hd r j).2⟩
  have hcube_map : ∀ u ∈ unitCube c.d,
      cellBase Q + WithLp.toLp 2 (fun j : Fin c.d => cellSide c.d r j * u j) ∈ unitCube c.d :=
    fun u hu => by
      have hmem := cellMap_mem_unitCube Q hu
      rwa [show cellMap Q u =
        cellBase Q + WithLp.toLp 2 (fun j : Fin c.d => cellSide c.d r j * u j) by
        ext j; exact cellMap_apply Q u j] at hmem
  obtain ⟨hTQ_mem, hrQ_val, hrQ_lip⟩ :=
    hCT H hH_nn (cellBase Q) (cellSide c.d r) hside hcube_map f hf
  let φ : EuclideanSpace ℝ (Fin c.d) → EuclideanSpace ℝ (Fin c.d) :=
    fun u => cellBase Q + WithLp.toLp 2 (fun j : Fin c.d => cellSide c.d r j * u j)
  let xQ := φ (WithLp.toLp 2 (fun _ => (1 / 2 : ℝ)))
  let TQ : EuclideanSpace ℝ (Fin c.d) → ℝ :=
    fun u => Optimization.highOrderTaylorPoly f (ellSmooth c.β_b) xQ (φ u)
  let rQ : EuclideanSpace ℝ (Fin c.d) → ℝ := fun u => f (φ u) - TQ u
  have hφ_eq : ∀ u, φ u = cellMap Q u := fun u => by
    ext j; exact (cellMap_apply Q u j).symm
  have hf_split : fVec = (fun k => TQ (U k)) + (fun k => rQ (U k)) := by
    ext k
    simp only [fVec, Pi.add_apply, rQ, hφ_eq, U, Function.comp_apply, cellMap_normCoord]
    ring
  have hG_pd : (gramMatrix ψ U).PosDef :=
    gramMatrix_posDef_of_scaledGramMinEig_pos ψ U hq hm (lt_of_lt_of_le hκ hscr)
  have hTQ_zero : residMatrix ψ U *ᵥ (fun k => TQ (U k)) = 0 :=
    residMatrix_mulVec_poly_eq_zero ψ U hG_pd hTQ_mem
  let rVec : Fin m → ℝ := fun k => rQ (U k)
  have hres_eq : residMatrix ψ U *ᵥ fVec = residMatrix ψ U *ᵥ rVec := by
    rw [hf_split, Matrix.mulVec_add, hTQ_zero, zero_add]
  let w : Fin q → ℝ := (designMatrix ψ U)ᵀ *ᵥ rVec
  let Δ : Fin q → ℝ := deltaBasis ψ (U r₀) (U s₀)
  have hdecomp : pairContrast r₀ s₀ ⬝ᵥ (residMatrix ψ U *ᵥ fVec) =
      (rVec r₀ - rVec s₀) - Δ ⬝ᵥ ((gramMatrix ψ U)⁻¹ *ᵥ w) := by
    rw [hres_eq, residMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    have h1 : pairContrast r₀ s₀ ⬝ᵥ rVec = rVec r₀ - rVec s₀ := by
      simp only [pairContrast_def, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    have h2 : pairContrast r₀ s₀ ⬝ᵥ (projMatrix ψ U *ᵥ rVec) = Δ ⬝ᵥ ((gramMatrix ψ U)⁻¹ *ᵥ w) := by
      calc
        pairContrast r₀ s₀ ⬝ᵥ (projMatrix ψ U *ᵥ rVec)
            = pairContrast r₀ s₀ ⬝ᵥ
                (designMatrix ψ U *ᵥ ((gramMatrix ψ U)⁻¹ *ᵥ w)) := by
              rw [projMatrix_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = ((designMatrix ψ U)ᵀ *ᵥ pairContrast r₀ s₀) ⬝ᵥ ((gramMatrix ψ U)⁻¹ *ᵥ w) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = Δ ⬝ᵥ ((gramMatrix ψ U)⁻¹ *ᵥ w) := by
              rw [designMatrix_transpose_mulVec_pairContrast]
    rw [h1, h2]
  have hterm1 : |rVec r₀ - rVec s₀| ≤ CT * Real.sqrt c.d * H ^ c.β_b * t := by
    calc
      |rVec r₀ - rVec s₀| ≤ CT * H ^ c.β_b * ‖U r₀ - U s₀‖ :=
        hrQ_lip (U r₀) (hU_cube r₀) (U s₀) (hU_cube s₀)
      _ ≤ CT * H ^ c.β_b * (Real.sqrt c.d * linfNorm (U r₀ - U s₀)) :=
        mul_le_mul_of_nonneg_left (norm_le_sqrt_mul_linfNorm _) (by positivity)
      _ ≤ CT * H ^ c.β_b * (Real.sqrt c.d * t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hclose (Real.sqrt_nonneg _))
          (by positivity)
      _ = CT * Real.sqrt c.d * H ^ c.β_b * t := by ring
  have hmin_ge : κ * (m : ℝ) ≤ minGramEig ψ U := by
    rw [scaledGramMinEig_eq ψ U hm] at hscr
    exact (le_div_iff₀ (Nat.cast_pos.mpr hm)).mp hscr
  have hmin_pos : 0 < minGramEig ψ U := lt_of_lt_of_le (by positivity) hmin_ge
  have hinv_le : (minGramEig ψ U)⁻¹ ≤ (κ * (m : ℝ))⁻¹ := inv_anti₀ (by positivity) hmin_ge
  have hΔ_norm : Real.sqrt (Δ ⬝ᵥ Δ) ≤ Lψ * Real.sqrt c.d * t := by
    have hsq : Δ ⬝ᵥ Δ = ‖WithLp.toLp 2 Δ‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp [dotProduct, Real.norm_eq_abs, sq]
    have hΔ_eq : WithLp.toLp 2 Δ =
        WithLp.toLp 2 (fun k : Fin q =>
          (ψ k : EuclideanSpace ℝ (Fin c.d) → ℝ) (U r₀) -
            (ψ k : EuclideanSpace ℝ (Fin c.d) → ℝ) (U s₀)) := by
      congr 1
      ext k
      exact deltaBasis_apply ψ (U r₀) (U s₀) k
    rw [hsq, Real.sqrt_sq (norm_nonneg _), hΔ_eq]
    calc
      ‖WithLp.toLp 2 (fun k : Fin q =>
          (ψ k : EuclideanSpace ℝ (Fin c.d) → ℝ) (U r₀) -
            (ψ k : EuclideanSpace ℝ (Fin c.d) → ℝ) (U s₀))‖
          ≤ Lψ * ‖U r₀ - U s₀‖ := hLψ (U r₀) (hU_cube r₀) (U s₀) (hU_cube s₀)
      _ ≤ Lψ * (Real.sqrt c.d * linfNorm (U r₀ - U s₀)) :=
        mul_le_mul_of_nonneg_left (norm_le_sqrt_mul_linfNorm _) hLψ_pos.le
      _ ≤ Lψ * (Real.sqrt c.d * t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hclose (Real.sqrt_nonneg _))
          hLψ_pos.le
      _ = Lψ * Real.sqrt c.d * t := by ring
  have hw_norm : Real.sqrt (w ⬝ᵥ w) ≤ (m : ℝ) * (CT * H ^ c.β_b * Bψ) := by
    have hsq : w ⬝ᵥ w = ‖WithLp.toLp 2 w‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]
    have hw_vec : w = ∑ k : Fin m, rVec k •
        (fun j : Fin q => (ψ j : EuclideanSpace ℝ (Fin c.d) → ℝ) (U k)) := by
      ext j
      simp only [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply, designMatrix_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    let φ_vec : Fin m → EuclideanSpace ℝ (Fin q) :=
      fun k => WithLp.toLp 2 (fun j : Fin q => (ψ j : EuclideanSpace ℝ (Fin c.d) → ℝ) (U k))
    have hw_sum : WithLp.toLp 2 w = ∑ k : Fin m, rVec k • φ_vec k := by
      rw [hw_vec]
      exact map_sum (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm
        (fun k => rVec k • fun j : Fin q => (ψ j : EuclideanSpace ℝ (Fin c.d) → ℝ) (U k))
        Finset.univ
    rw [hw_sum]
    calc
      ‖∑ k : Fin m, rVec k • φ_vec k‖
          ≤ ∑ k : Fin m, ‖rVec k • φ_vec k‖ := norm_sum_le _ _
      _ = ∑ k : Fin m, |rVec k| * ‖φ_vec k‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _k : Fin m, (CT * H ^ c.β_b) * Bψ :=
          Finset.sum_le_sum fun k _ => mul_le_mul (hrQ_val (U k) (hU_cube k))
            (hBψ (U k) (hU_cube k)) (norm_nonneg _) (by positivity)
      _ = (m : ℝ) * (CT * H ^ c.β_b * Bψ) := by simp [mul_assoc]
  have hterm2 : |Δ ⬝ᵥ ((gramMatrix ψ U)⁻¹ *ᵥ w)| ≤
      κ⁻¹ * Lψ * Real.sqrt c.d * Bψ * CT * H ^ c.β_b * t := by
    have hcs := posSemidef_dotProduct_mulVec_cauchy_schwarz hG_pd.inv.posSemidef Δ w
    have hΔ_bd : Δ ⬝ᵥ ((gramMatrix ψ U)⁻¹ *ᵥ Δ) ≤ (κ * (m : ℝ))⁻¹ * (Δ ⬝ᵥ Δ) :=
      (dotProduct_gramMatrix_inv_le ψ U hq hmin_pos Δ).trans
        (mul_le_mul_of_nonneg_right hinv_le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
    have hw_bd : w ⬝ᵥ ((gramMatrix ψ U)⁻¹ *ᵥ w) ≤ (κ * (m : ℝ))⁻¹ * (w ⬝ᵥ w) :=
      (dotProduct_gramMatrix_inv_le ψ U hq hmin_pos w).trans
        (mul_le_mul_of_nonneg_right hinv_le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
    have h1_sqrt : Real.sqrt (Δ ⬝ᵥ ((gramMatrix ψ U)⁻¹ *ᵥ Δ)) ≤
        Real.sqrt (κ * (m : ℝ))⁻¹ * Real.sqrt (Δ ⬝ᵥ Δ) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hΔ_bd
    have h2_sqrt : Real.sqrt (w ⬝ᵥ ((gramMatrix ψ U)⁻¹ *ᵥ w)) ≤
        Real.sqrt (κ * (m : ℝ))⁻¹ * Real.sqrt (w ⬝ᵥ w) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hw_bd
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    calc
      |Δ ⬝ᵥ ((gramMatrix ψ U)⁻¹ *ᵥ w)|
          ≤ Real.sqrt (Δ ⬝ᵥ ((gramMatrix ψ U)⁻¹ *ᵥ Δ)) *
              Real.sqrt (w ⬝ᵥ ((gramMatrix ψ U)⁻¹ *ᵥ w)) := hcs
      _ ≤ (Real.sqrt (κ * (m : ℝ))⁻¹ * Real.sqrt (Δ ⬝ᵥ Δ)) *
            (Real.sqrt (κ * (m : ℝ))⁻¹ * Real.sqrt (w ⬝ᵥ w)) :=
          mul_le_mul h1_sqrt h2_sqrt (Real.sqrt_nonneg _) (by positivity)
      _ = (Real.sqrt (κ * (m : ℝ))⁻¹ * Real.sqrt (κ * (m : ℝ))⁻¹) *
            (Real.sqrt (Δ ⬝ᵥ Δ) * Real.sqrt (w ⬝ᵥ w)) := by ring
      _ = (κ * (m : ℝ))⁻¹ * (Real.sqrt (Δ ⬝ᵥ Δ) * Real.sqrt (w ⬝ᵥ w)) := by
          rw [Real.mul_self_sqrt (by positivity)]
      _ ≤ (κ * (m : ℝ))⁻¹ * ((Lψ * Real.sqrt c.d * t) * ((m : ℝ) * (CT * H ^ c.β_b * Bψ))) := by
          gcongr
      _ = κ⁻¹ * Lψ * Real.sqrt c.d * Bψ * CT * H ^ c.β_b * t := by
          field_simp [hκ.ne', hm_ne]
  have hnum : |pairContrast r₀ s₀ ⬝ᵥ (residMatrix ψ U *ᵥ fVec)| ≤
      (CT * Real.sqrt c.d + κ⁻¹ * Lψ * Real.sqrt c.d * Bψ * CT) * H ^ c.β_b * t := by
    rw [hdecomp]
    calc
      |(rVec r₀ - rVec s₀) - Δ ⬝ᵥ ((gramMatrix ψ U)⁻¹ *ᵥ w)|
          ≤ |rVec r₀ - rVec s₀| + |Δ ⬝ᵥ ((gramMatrix ψ U)⁻¹ *ᵥ w)| := abs_sub _ _
      _ ≤ CT * Real.sqrt c.d * H ^ c.β_b * t +
            κ⁻¹ * Lψ * Real.sqrt c.d * Bψ * CT * H ^ c.β_b * t := add_le_add hterm1 hterm2
      _ = (CT * Real.sqrt c.d + κ⁻¹ * Lψ * Real.sqrt c.d * Bψ * CT) * H ^ c.β_b * t := by ring
  have hv_pos : 0 < v := lt_of_lt_of_le hv0 hv
  have hsqrt_v0 : Real.sqrt v0 ≤ Real.sqrt v := Real.sqrt_le_sqrt hv
  dsimp only
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hv_pos), div_le_iff₀ (Real.sqrt_pos.mpr hv_pos)]
  calc
    |pairContrast r₀ s₀ ⬝ᵥ (residMatrix ψ U *ᵥ fVec)|
        ≤ (CT * Real.sqrt c.d + κ⁻¹ * Lψ * Real.sqrt c.d * Bψ * CT) * H ^ c.β_b * t := hnum
    _ = ((CT * Real.sqrt c.d + κ⁻¹ * Lψ * Real.sqrt c.d * Bψ * CT) / Real.sqrt v0) *
          Real.sqrt v0 * H ^ c.β_b * t := by
        field_simp [(Real.sqrt_pos.mpr hv0).ne']
    _ ≤ C * Real.sqrt v * H ^ c.β_b * t := by
        have hC_sub : (CT * Real.sqrt c.d + κ⁻¹ * Lψ * Real.sqrt c.d * Bψ * CT) / Real.sqrt v0 ≤
            C := by
          dsimp only [C]
          linarith
        gcongr
    _ = C * H ^ c.β_b * t * Real.sqrt v := by ring

/-- Specialization of `projected_pair_bias_bound_local` at `r = dyadicScaleExp lam0 n` with
`cellScale c.d lam0 n`. -/
theorem projected_pair_bias_bound (c : ModelConstants) (hd : 0 < c.d) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    {κ v0 : ℝ} (hκ : 0 < κ) (hv0 : 0 < v0) :
    ∃ C > 0, ∀ (lam0 : ℝ) (n : ℕ) (Q : CellIndex c.d (dyadicScaleExp lam0 n))
      {m : ℕ} (_hm : 0 < m) (X_sub : Fin m → EuclideanSpace ℝ (Fin c.d)),
      (∀ k : Fin m, X_sub k ∈ cellSet hd (dyadicScaleExp lam0 n) Q) →
      κ ≤ scaledGramMinEig ψ (normCoord Q ∘ X_sub) →
      ∀ {r₀ s₀ : Fin m} {t : ℝ},
      0 ≤ t → t ≤ 1 →
      linfNorm (normCoord Q (X_sub r₀) - normCoord Q (X_sub s₀)) ≤ t →
      v0 ≤ pairResidNormSq ψ (normCoord Q ∘ X_sub) r₀ s₀ →
      ∀ f ∈ HolderBall c.β_b c.L c.U,
        let U := normCoord Q ∘ X_sub
        let v := pairResidNormSq ψ U r₀ s₀
        let fVec := fun k => f (X_sub k)
        |(pairContrast r₀ s₀ ⬝ᵥ (residMatrix ψ U *ᵥ fVec)) / Real.sqrt v| ≤
          C * (cellScale c.d lam0 n) ^ c.β_b * t := by
  obtain ⟨C, hC_pos, hC⟩ := projected_pair_bias_bound_local c hd ψ hκ hv0
  refine ⟨C, hC_pos, fun lam0 n Q m hm X_sub hX hscr r₀ s₀ t ht0 ht1 hclose hv f hf => ?_⟩
  simpa [cellScale_def, cellCount_def] using
    hC (dyadicScaleExp lam0 n) Q hm X_sub hX hscr ht0 ht1 hclose hv f hf

/-- Normalized feasible witness contrast `ã_Q` satisfies the worst-case bias bound
`ℬ_Q(ã_Q) ≤ C² H_n^{2 β_b} h²` (`m.tex:518--521, 662--670`). -/
theorem feasibleContrastVec_worstCaseCellBias_le (c : ModelConstants) (hd : 0 < c.d) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    {κ v0 : ℝ} (hκ : 0 < κ) (hv0 : 0 < v0) :
    ∃ C > 0, ∀ (r : ℕ) (Q : CellIndex c.d r) {m : ℕ} (_hm : 0 < m)
      (X_sub : Fin m → EuclideanSpace ℝ (Fin c.d)),
      (∀ k : Fin m, X_sub k ∈ cellSet hd r Q) →
      κ ≤ scaledGramMinEig ψ (normCoord Q ∘ X_sub) →
      ∀ {h : ℝ}, 0 ≤ h → h ≤ 1 →
      (eligiblePairFinset ψ (normCoord Q ∘ X_sub) h v0).Nonempty →
      worstCaseCellBias c X_sub (feasibleContrastVec ψ (normCoord Q ∘ X_sub) κ h v0) ≤
        C ^ 2 * ((2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)) ^ (2 * c.β_b) * h ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := projected_pair_bias_bound_local c hd ψ hκ hv0
  refine ⟨C, hC_pos, fun r Q m hm X_sub hX hscr h hh0 hh1 hne => ?_⟩
  let U : Fin m → EuclideanSpace ℝ (Fin c.d) := normCoord Q ∘ X_sub
  let e := firstEligiblePair ψ U h v0 hne
  have he_mem :=
    (mem_eligiblePairFinset_iff ψ U h v0 e).mp (firstEligiblePair_mem ψ U h v0 hne)
  have hcon_eq := feasibleContrastVec_of_eligible ψ U hscr hne
  let H : ℝ := (2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)
  have hH_nn : 0 ≤ H := by positivity
  refine worstCaseCellBias_le_of_forall c X_sub (feasibleContrastVec ψ U κ h v0)
    (by positivity) fun f hf => ?_
  let fVec : Fin m → ℝ := fun k => f (X_sub k)
  let v : ℝ := pairResidNormSq ψ U e.1 e.2
  have hbound := hC r Q hm X_sub hX hscr hh0 hh1 he_mem.2.1 he_mem.2.2 f hf
  dsimp only at hbound
  have hdot : feasibleContrastVec ψ U κ h v0 ⬝ᵥ fVec =
      (pairContrast e.1 e.2 ⬝ᵥ (residMatrix ψ U *ᵥ fVec)) / Real.sqrt v := by
    rw [hcon_eq]
    dsimp only [e, v]
    rw [smul_dotProduct, smul_eq_mul, div_eq_inv_mul]
    congr 1
    calc
      (residMatrix ψ U *ᵥ pairContrast e.1 e.2) ⬝ᵥ fVec
          = fVec ⬝ᵥ (residMatrix ψ U *ᵥ pairContrast e.1 e.2) := dotProduct_comm _ _
      _ = ((residMatrix ψ U)ᵀ *ᵥ fVec) ⬝ᵥ pairContrast e.1 e.2 := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = (residMatrix ψ U *ᵥ fVec) ⬝ᵥ pairContrast e.1 e.2 := by
            rw [(residMatrix_isSymm ψ U).eq]
      _ = pairContrast e.1 e.2 ⬝ᵥ (residMatrix ψ U *ᵥ fVec) := dotProduct_comm _ _
  rw [hdot, ← sq_abs]
  calc
    |(pairContrast e.1 e.2 ⬝ᵥ (residMatrix ψ U *ᵥ fVec)) / Real.sqrt v| ^ 2
        ≤ (C * H ^ c.β_b * h) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbound 2
    _ = C ^ 2 * (H ^ c.β_b) ^ 2 * h ^ 2 := by ring
    _ = C ^ 2 * H ^ (2 * c.β_b) * h ^ 2 := by
        congr 2
        rw [← Real.rpow_natCast (H ^ c.β_b) 2, ← Real.rpow_mul hH_nn, Nat.cast_ofNat, mul_comm]

/-- Global lifted witness contrast `ã_Q` satisfies `(ã_Qᵀ f)² ≤ C² H_n^{2 β_b} h²` on every
good `(h, κ)`-witness cell (`lem:pe-bias bound`, `m.tex:518--521, 662--670`). -/
theorem feasibleCellContrastGlobal_bias_bound (c : ModelConstants) (hd : 0 < c.d) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    {κ v0 : ℝ} (hκ : 0 < κ) (hv0 : 0 < v0) :
    ∃ C > 0, ∀ (r : ℕ) (Q : CellIndex c.d r) {n : ℕ}
      (X : Fin n → EuclideanSpace ℝ (Fin c.d)) {h : ℝ},
      0 ≤ h → h ≤ 1 → Q ∈ goodWitnessCells hd r ψ X κ h v0 →
      ∀ {θ : RegressionParam c.d}, InTheta c θ →
        (feasibleCellContrastGlobal hd r ψ Q X κ h v0 ⬝ᵥ (fun i => θ.f (X i))) ^ 2 ≤
          C ^ 2 * ((2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)) ^ (2 * c.β_b) * h ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := feasibleContrastVec_worstCaseCellBias_le c hd ψ hκ hv0
  refine ⟨C, hC_pos, fun r Q n X h hh0 hh1 hQ θ hθ => ?_⟩
  have hgood := (isGoodWitnessCell_def hd r ψ Q X κ h v0).mp
    ((mem_goodWitnessCells_iff hd r ψ X κ h v0 Q).mp hQ)
  rcases hgood with ⟨hocc, hscr, hne⟩
  let S : Finset (Fin n) := cellIndices hd r Q X
  let X_sub : Fin S.card → EuclideanSpace ℝ (Fin c.d) :=
    fun k => X ((S.orderIsoOfFin rfl k).1)
  have hcard : S.card = q + 2 := by rw [← cellOccupancy_def, hocc]
  have hm_pos : 0 < S.card := by omega
  have hX_cell : ∀ k : Fin S.card, X_sub k ∈ cellSet hd r Q := fun k =>
    (mem_cellIndices_iff hd r Q X _).mp (S.orderIsoOfFin rfl k).2
  have hX_cube : ∀ k : Fin S.card, X_sub k ∈ unitCube c.d := fun k =>
    cellSet_subset_unitCube hd r Q (hX_cell k)
  have hscr' : κ ≤ scaledGramMinEig ψ (finsetNormCoords Q S X) := by
    rwa [← finsetNormCoords_cellIndices_comp hd r Q X,
      scaledGramMinEig_comp_cast (cellOccupancy_def hd r Q X)] at hscr
  have hne' : (eligiblePairFinset ψ (finsetNormCoords Q S X) h v0).Nonempty := by
    rwa [← finsetNormCoords_cellIndices_comp hd r Q X,
      eligiblePairFinset_nonempty_cast_iff (cellOccupancy_def hd r Q X)] at hne
  have hU_eq : finsetNormCoords Q S X = normCoord Q ∘ X_sub :=
    funext fun k => finsetNormCoords_apply Q S X k
  rw [hU_eq] at hscr' hne'
  have hdot : feasibleCellContrastGlobal hd r ψ Q X κ h v0 ⬝ᵥ (fun i => θ.f (X i)) =
      feasibleContrastVec ψ (normCoord Q ∘ X_sub) κ h v0 ⬝ᵥ (fun k => θ.f (X_sub k)) := by
    rw [feasibleCellContrastGlobal_def, finsetLiftVec_dotProduct_fn, hU_eq]
    rfl
  rw [hdot]
  exact (theta_dotProduct_sq_le_worstCaseCellBias hθ hX_cube _).trans
    (hC r Q hm_pos X_sub hX_cell hscr' hh0 hh1 hne')

end Papers.arxiv_2609_08783
