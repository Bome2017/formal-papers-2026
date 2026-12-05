module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alamgir Hossain, "Study of attractors and
   fractal functions on the product spaces and Dimensional aspects", arXiv:2603.12890,
   https://arxiv.org/abs/2603.12890v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12890.FractalInterpolation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Benchmark Instantiation and Source Discrepancy Counterexamples

Non-degenerate 2D nonlinear Product Fractal Interpolation Function (PFIF) benchmark verifying joint
satisfiability of all hypotheses in Section 2.7 and Section 5 of `arXiv:2603.12890v1`, together
with Lean counterexamples establishing the strict-inequality erratum in Lemma `contlm` and
Lemma 5.1.
-/

@[expose] public section

namespace Papers.arxiv_2603_12890.Benchmarks

open Set Filter TopologicalSpace Metric
open scoped NNReal Topology

section NonDegenerate2DBenchmark

/-- Dimension $m = 2$ with $N_0 = N_1 = 2$ subintervals on $I = [0, 2] \times [0, 2]$. -/
abbrev benchN : Fin 2 → ℕ := fun _ ↦ 2

lemma benchN_pos : ∀ k : Fin 2, 0 < benchN k := by decide

/-- Grid partition $x_{k, 0} = 0 < x_{k, 1} = 1 < x_{k, 2} = 2$ for $k \in \{0, 1\}$. -/
def benchX (_ : Fin 2) (i : Fin 3) : ℝ := (i : ℝ)

lemma benchX_strictMono (k : Fin 2) : StrictMono (benchX k) :=
  fun _ _ hij ↦ Nat.cast_lt.mpr hij

/-- Interpolation values $y_{0, \cdot} = (0, 1, 0)$ and $y_{1, \cdot} = (1, 0, 1)$. -/
def benchY (k : Fin 2) : Fin 3 → ℝ :=
  if k = 0 then ![0, 1, 0] else ![1, 0, 1]

/-- Horizontal affine contractions $L_{k, 0}(u) = u / 2$ and $L_{k, 1}(u) = 1 + u / 2$. -/
noncomputable def benchL (_ : Fin 2) (i : Fin 2) (u : ℝ) : ℝ :=
  (i : ℝ) + u / 2

lemma benchL_0 (k : Fin 2) (i : Fin 2) :
    benchL k i (benchX k 0) = benchX k i.castSucc := by
  simp [benchL, benchX]

lemma benchL_N (k : Fin 2) (i : Fin 2) :
    benchL k i (benchX k (Fin.last 2)) = benchX k i.succ := by
  simp [benchL, benchX]

lemma benchL_maps (k : Fin 2) (i : Fin 2) :
    MapsTo (benchL k i) (Icc (benchX k 0) (benchX k (Fin.last 2)))
      (Icc (benchX k i.castSucc) (benchX k i.succ)) := by
  intro u hu
  simp only [benchX, benchL, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, Fin.val_last,
    Nat.cast_ofNat, mem_Icc, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at hu ⊢
  constructor <;> linarith

lemma benchL_cont (k : Fin 2) (i : Fin 2) :
    ContinuousOn (benchL k i) (Icc (benchX k 0) (benchX k (Fin.last 2))) := by
  unfold benchL
  fun_prop

lemma benchL_inj (k : Fin 2) (i : Fin 2) :
    InjOn (benchL k i) (Icc (benchX k 0) (benchX k (Fin.last 2))) := by
  intro u _ v _ huv
  unfold benchL at huv
  linarith

lemma benchL_lip (k : Fin 2) (i : Fin 2)
    (u : ℝ) (_ : u ∈ Icc (benchX k 0) (benchX k (Fin.last 2)))
    (v : ℝ) (_ : v ∈ Icc (benchX k 0) (benchX k (Fin.last 2))) :
    |benchL k i u - benchL k i v| ≤ (1 / 2 : ℝ) * |u - v| := by
  unfold benchL
  rw [show ((i : ℝ) + u / 2) - ((i : ℝ) + v / 2) = (1 / 2) * (u - v) by ring,
    abs_mul, abs_of_pos (by norm_num)]

/-- Nonlinear vertical maps $F_{k, i}(u, z) = (1 - u/2) y_{k, i} + (u/2) y_{k, i+1} +
\frac{1}{4 \pi} \sin(\pi (z - y_{k, 0}))$. -/
noncomputable def benchF (k : Fin 2) (i : Fin 2) (u z : ℝ) : ℝ :=
  (1 - u / 2) * benchY k i.castSucc + (u / 2) * benchY k i.succ +
    (1 / (4 * Real.pi)) * Real.sin (Real.pi * (z - benchY k 0))

lemma benchF_0 (k : Fin 2) (i : Fin 2) :
    benchF k i (benchX k 0) (benchY k 0) = benchY k i.castSucc := by
  simp [benchF, benchX]

lemma benchF_N (k : Fin 2) (i : Fin 2) :
    benchF k i (benchX k (Fin.last 2)) (benchY k (Fin.last 2)) =
      benchY k i.succ := by
  fin_cases k <;> simp [benchF, benchX, benchY]

lemma benchF_lip1 (k : Fin 2) (i : Fin 2)
    (u : ℝ) (_ : u ∈ Icc (benchX k 0) (benchX k (Fin.last 2)))
    (v : ℝ) (_ : v ∈ Icc (benchX k 0) (benchX k (Fin.last 2))) (z : ℝ) :
    |benchF k i u z - benchF k i v z| ≤ |(1 / 2 : ℝ)| * |u - v| := by
  have hdiff : benchF k i u z - benchF k i v z =
      ((benchY k i.succ - benchY k i.castSucc) / 2) * (u - v) := by
    unfold benchF
    ring
  rw [hdiff, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  fin_cases k <;> fin_cases i <;> simp [benchY] <;> norm_num

lemma benchF_lip2 (k : Fin 2) (i : Fin 2)
    (u : ℝ) (_ : u ∈ Icc (benchX k 0) (benchX k (Fin.last 2))) (z w : ℝ) :
    |benchF k i u z - benchF k i u w| ≤ |(1 / 4 : ℝ)| * |z - w| := by
  have hdiff : benchF k i u z - benchF k i u w =
      (1 / (4 * Real.pi)) *
        (Real.sin (Real.pi * (z - benchY k 0)) - Real.sin (Real.pi * (w - benchY k 0))) := by
    unfold benchF
    ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity)]
  have hsin : |Real.sin (Real.pi * (z - benchY k 0)) - Real.sin (Real.pi * (w - benchY k 0))| ≤
      Real.pi * |z - w| := by
    have h := Real.lipschitzWith_sin.dist_le_mul
      (Real.pi * (z - benchY k 0)) (Real.pi * (w - benchY k 0))
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul,
      show Real.pi * (z - benchY k 0) - Real.pi * (w - benchY k 0) = Real.pi * (z - w) by ring,
      abs_mul, abs_of_pos Real.pi_pos] using h
  calc (1 / (4 * Real.pi)) *
        |Real.sin (Real.pi * (z - benchY k 0)) - Real.sin (Real.pi * (w - benchY k 0))|
      ≤ (1 / (4 * Real.pi)) * (Real.pi * |z - w|) :=
          mul_le_mul_of_nonneg_left hsin (by positivity)
    _ = (1 / 4 : ℝ) * (Real.pi / Real.pi) * |z - w| := by ring
    _ = (1 / 4 : ℝ) * |z - w| := by rw [div_self Real.pi_ne_zero, mul_one]
    _ = |(1 / 4 : ℝ)| * |z - w| := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]

lemma benchF_cont (k : Fin 2) (i : Fin 2) :
    ContinuousOn (fun p : ℝ × ℝ ↦ benchF k i p.1 p.2)
      (Icc (benchX k 0) (benchX k (Fin.last 2)) ×ˢ univ) :=
  continuousOn_prod_of_lipschitz (benchF_lip1 k i) (benchF_lip2 k i)

/-- Instantiated 2D nonlinear PFIF on $[0, 2]^2$. -/
noncomputable def benchPFIF : C(prodDom benchN benchX, EuclideanSpace ℝ (Fin 2)) :=
  pfif benchN_pos benchX benchY benchX_strictMono benchL benchF (fun _ _ ↦ 1 / 4)
    benchL_0 benchL_N benchL_maps benchL_cont benchL_inj benchF_cont benchF_0 benchF_N
    benchF_lip2 (fun _ _ ↦ by norm_num)

/-- Verification of grid-vertex interpolation on all $3 \times 3$ grid vertices of $[0, 2]^2$. -/
theorem benchPFIF_gridVertex (i : ∀ _ : Fin 2, Fin 3) :
    benchPFIF (prodGridX benchX benchX_strictMono i) = prodGridY benchY i :=
  pfif_gridVertex benchN_pos benchX benchY benchX_strictMono benchL benchF (fun _ _ ↦ 1 / 4)
    benchL_0 benchL_N benchL_maps benchL_cont benchL_inj benchF_cont benchF_0 benchF_N
    benchF_lip2 (fun _ _ ↦ by norm_num) i

/-- Verification of weighted skew-product hyperbolicity on the 2D nonlinear benchmark with
$\theta = 1 / 2$ ($|c|_\infty + \theta |a|_\infty = 3 / 4 < 1$). -/
theorem bench_isHyperbolicIFSWith :
    let _ : Fact (0 < (1 / 2 : ℝ)) := ⟨by norm_num⟩
    Dynamics.IsHyperbolicIFSWith
      ⟨max (prodCInf benchN_pos (fun _ _ ↦ (1 / 2 : ℝ)) +
            (1 / 2 : ℝ) * prodAInf benchN_pos (fun _ _ ↦ (1 / 2 : ℝ)))
           (prodBInf benchN_pos (fun _ _ ↦ (1 / 4 : ℝ))),
        (prodBInf_nonneg benchN_pos (fun _ _ ↦ (1 / 4 : ℝ))).trans (le_max_right _ _)⟩
      (prodWeightedW benchX benchX_strictMono benchL benchF benchL_maps (1 / 2)) := by
  let _ : Fact (0 < (1 / 2 : ℝ)) := ⟨by norm_num⟩
  refine isHyperbolicIFSWith_prodWeightedW_inf benchN_pos benchX_strictMono benchL_maps
    benchL_lip (fun _ _ ↦ by norm_num) benchF_lip1 benchF_lip2 (fun _ _ ↦ by norm_num) ?_
  have hc : prodCInf benchN_pos (fun _ _ ↦ (1 / 2 : ℝ)) ≤ 1 / 2 :=
    Finset.sup'_le _ _ fun k _ ↦ Finset.sup'_le _ _ fun i _ ↦ le_rfl
  have ha : prodAInf benchN_pos (fun _ _ ↦ (1 / 2 : ℝ)) ≤ 1 / 2 :=
    Finset.sup'_le _ _ fun k _ ↦ Finset.sup'_le _ _ fun i _ ↦
      by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

end NonDegenerate2DBenchmark

section ErrataCounterexamples

/-- Partition nodes $\{0, 1, 2\}$ on $[0, 2]$ for the strict-weight counterexample. -/
def errX (i : Fin 3) : ℝ := (i : ℝ)

lemma errX_strictMono : StrictMono errX :=
  fun _ _ hij ↦ Nat.cast_lt.mpr hij

/-- Horizontal affine contractions $L_n(u) = n + u/2$ on $[0, 2]$ for the strict-weight
counterexample. -/
noncomputable def errL (n : Fin 2) (u : ℝ) : ℝ :=
  (n : ℝ) + u / 2

lemma errL_maps (n : Fin 2) :
    MapsTo (errL n) (Icc (errX 0) (errX (Fin.last 2))) (Icc (errX n.castSucc) (errX n.succ)) := by
  intro u hu
  simp only [errX, errL, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, Fin.val_last,
    Nat.cast_ofNat, mem_Icc, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at hu ⊢
  constructor <;> linarith

/-- Vertical maps $F_n(u, z)$ with Lipschitz constants $|a_n| = 1/4$ and $|b_n| = 1/2$ for the
strict-weight counterexample. -/
noncomputable def errF (n : Fin 2) (u z : ℝ) : ℝ :=
  if n = 0 then u / 4 + z / 2 else 1 / 2 - u / 4 + z / 2

/-- Counterexample to equality $\theta = \min_n (1 - |c_n|) / \max_n |a_n|$ in Lemma `contlm`
(Section 2.7): with $c_n = 1/2$, $|a_n| = 1/4$, $|b_n| = 1/2$, the equality formula gives
$\theta = 2$, at which `univariateWeightedW ... 2 0` is an isometry along $((0, 0), (2, 0))$ and
hence not a `ContractingWith r` map for any $r < 1$. -/
theorem erratum_univariate_equality_not_contracting :
    let _ : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    (∀ n : Fin 2, ∀ u ∈ Icc (errX 0) (errX (Fin.last 2)),
      ∀ v ∈ Icc (errX 0) (errX (Fin.last 2)),
      |errL n u - errL n v| ≤ (1 / 2 : ℝ) * |u - v|) ∧
    (∀ n : Fin 2, ∀ u ∈ Icc (errX 0) (errX (Fin.last 2)),
      ∀ v ∈ Icc (errX 0) (errX (Fin.last 2)), ∀ z : ℝ,
      |errF n u z - errF n v z| ≤ |(1 / 4 : ℝ)| * |u - v|) ∧
    (∀ n : Fin 2, ∀ u ∈ Icc (errX 0) (errX (Fin.last 2)), ∀ z w : ℝ,
      |errF n u z - errF n u w| ≤ |(1 / 2 : ℝ)| * |z - w|) ∧
    (∀ r : ℝ≥0, r < 1 →
      ¬ ContractingWith r (univariateWeightedW errX errX_strictMono errL errF errL_maps 2 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n u _ v _
    dsimp only [errL]
    rw [show ((n : ℝ) + u / 2) - ((n : ℝ) + v / 2) = (1 / 2) * (u - v) by ring,
      abs_mul, abs_of_pos (by norm_num)]
  · intro n u _ v _ z
    dsimp only [errF]
    split_ifs
    · rw [show (u / 4 + z / 2) - (v / 4 + z / 2) = (1 / 4) * (u - v) by ring, abs_mul]
    · rw [show (1 / 2 - u / 4 + z / 2) - (1 / 2 - v / 4 + z / 2) = (-1 / 4) * (u - v) by ring,
        abs_mul]
      norm_num
  · intro n u _ z w
    dsimp only [errF]
    split_ifs
    · rw [show (u / 4 + z / 2) - (u / 4 + w / 2) = (1 / 2) * (z - w) by ring, abs_mul]
    · rw [show (1 / 2 - u / 4 + z / 2) - (1 / 2 - u / 4 + w / 2) = (1 / 2) * (z - w) by ring,
        abs_mul]
  · intro r hr hcw
    let _ : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let p : Dynamics.WeightedSkewProd (Icc (errX 0) (errX (Fin.last 2))) ℝ 2 :=
      Dynamics.WeightedSkewProd.ofProd (⟨0, by simp [errX]⟩, 0)
    let q : Dynamics.WeightedSkewProd (Icc (errX 0) (errX (Fin.last 2))) ℝ 2 :=
      Dynamics.WeightedSkewProd.ofProd (⟨2, by simp [errX]⟩, 0)
    have hdist_pq : dist p q = 2 := by
      simp only [p, q, Dynamics.WeightedSkewProd.dist_eq]
      change |(0 : ℝ) - 2| + 2 * |(0 : ℝ) - 0| = 2
      norm_num
    have hdist_W :
        dist (univariateWeightedW errX errX_strictMono errL errF errL_maps 2 0 p)
             (univariateWeightedW errX errX_strictMono errL errF errL_maps 2 0 q) = 2 := by
      rw [univariateWeightedW_apply, univariateW_apply, univariateWeightedW_apply,
        univariateW_apply, Dynamics.WeightedSkewProd.dist_eq]
      change |(((0 : Fin 2) : ℝ) + 0 / 2) - (((0 : Fin 2) : ℝ) + 2 / 2)| +
        2 * |(0 / 4 + 0 / 2 : ℝ) - (2 / 4 + 0 / 2)| = 2
      norm_num
    have hlip := hcw.dist_le_mul p q
    rw [hdist_W, hdist_pq] at hlip
    have hr_lt : (r : ℝ) < 1 := hr
    linarith

/-- Counterexample to equality $\theta = \min (1 - |c_{i_1 \dots i_m}|_\infty) /
\max |a_{i_1 \dots i_m}|_\infty$ in Lemma 5.1 (Section 5) for $m = 2$, $N_0 = N_1 = 2$:
at $\theta = 2$, `prodWeightedW` is non-contractive along $((0, 0), (0, 0)) \leftrightarrow
((2, 0), (0, 0))$. -/
theorem erratum_product_equality_not_contracting (_ : Fact (0 < (2 : ℝ))) :
    ∀ r : ℝ≥0, r < 1 →
      ¬ ContractingWith r
        (prodWeightedW benchX benchX_strictMono (fun _ ↦ errL) (fun _ ↦ errF)
          (fun _ ↦ errL_maps) 2 (fun _ ↦ 0)) := by
  intro r hr hcw
  let u₀ : prodDom benchN benchX :=
    WithLp.toLp 2 fun _ : Fin 2 ↦ ⟨0, by simp [benchX]⟩
  let u₁ : prodDom benchN benchX :=
    WithLp.toLp 2 fun k : Fin 2 ↦ if k = 0 then ⟨2, by simp [benchX]⟩ else ⟨0, by simp [benchX]⟩
  let p : Dynamics.WeightedSkewProd (prodDom benchN benchX) (EuclideanSpace ℝ (Fin 2)) 2 :=
    Dynamics.WeightedSkewProd.ofProd (u₀, 0)
  let q : Dynamics.WeightedSkewProd (prodDom benchN benchX) (EuclideanSpace ℝ (Fin 2)) 2 :=
    Dynamics.WeightedSkewProd.ofProd (u₁, 0)
  have hdist_u : dist u₀ u₁ = 2 := by
    rw [PiLp.dist_eq_sum (by norm_num), Fin.sum_univ_two]
    simp only [u₀, u₁, Fin.reduceEq, ↓reduceIte, ENNReal.toReal_ofNat, Real.rpow_two,
      Subtype.dist_eq, Real.dist_eq]
    norm_num
  have hdist_pq : dist p q = 2 := by
    simp [p, q, Dynamics.WeightedSkewProd.dist_eq, hdist_u]
  have hdist_L :
      dist (prodL benchX benchX_strictMono (fun _ ↦ errL) (fun _ ↦ errL_maps) (fun _ ↦ 0) u₀)
           (prodL benchX benchX_strictMono (fun _ ↦ errL) (fun _ ↦ errL_maps) (fun _ ↦ 0) u₁) =
        1 := by
    rw [PiLp.dist_eq_sum (by norm_num), Fin.sum_univ_two, Subtype.dist_eq, Subtype.dist_eq]
    change ((|errL 0 0 - errL 0 2|) ^ (2 : ℝ) + (|errL 0 0 - errL 0 0|) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = 1
    dsimp only [errL]
    norm_num
  have hdist_F :
      dist (prodF benchX (fun _ ↦ errF) (fun _ ↦ 0) u₀ 0)
           (prodF benchX (fun _ ↦ errF) (fun _ ↦ 0) u₁ 0) = 1 / 2 := by
    rw [PiLp.dist_eq_sum (by norm_num), Fin.sum_univ_two]
    simp only [u₀, u₁, prodF_apply, errF, Fin.reduceEq, ↓reduceIte, ENNReal.toReal_ofNat,
      Real.rpow_two, PiLp.zero_apply, Real.dist_eq]
    norm_num
  have hdist_W :
      dist (prodWeightedW benchX benchX_strictMono (fun _ ↦ errL) (fun _ ↦ errF)
              (fun _ ↦ errL_maps) 2 (fun _ ↦ 0) p)
           (prodWeightedW benchX benchX_strictMono (fun _ ↦ errL) (fun _ ↦ errF)
              (fun _ ↦ errL_maps) 2 (fun _ ↦ 0) q) = 2 := by
    change dist (prodL benchX benchX_strictMono (fun _ ↦ errL) (fun _ ↦ errL_maps) (fun _ ↦ 0) u₀)
          (prodL benchX benchX_strictMono (fun _ ↦ errL) (fun _ ↦ errL_maps) (fun _ ↦ 0) u₁) +
        2 * dist (prodF benchX (fun _ ↦ errF) (fun _ ↦ 0) u₀ 0)
          (prodF benchX (fun _ ↦ errF) (fun _ ↦ 0) u₁ 0) = 2
    rw [hdist_L, hdist_F]
    norm_num
  have hlip := hcw.dist_le_mul p q
  rw [hdist_W, hdist_pq] at hlip
  have hr_lt : (r : ℝ) < 1 := hr
  linarith

end ErrataCounterexamples

end Papers.arxiv_2603_12890.Benchmarks
