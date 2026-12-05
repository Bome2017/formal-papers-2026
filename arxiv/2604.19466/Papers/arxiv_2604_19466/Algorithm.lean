module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjiang Bu, Haotian Zeng, Qingying
   Zhang, "The eigenvector centrality of hypergraphs", arXiv:2604.19466 (v1),
   https://arxiv.org/abs/2604.19466. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19466.CentralityTheory
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Zhou–Qi–Wu Power-Type Algorithm and Global Convergence for Hypergraph Eigenvector Centrality

Formalizes Section 4.1 (*Algorithm for computing HEC*, Algorithm 1) of Changjiang Bu,
Haotian Zeng, and Qingying Zhang, *The eigenvector centrality of hypergraphs*
(`arXiv:2604.19466v1`): shifted tensor `ℬ_H = 𝒜_H + ℐ`, spectral shift `ρ(ℬ_H) = ρ(𝒜_H) + 1`, ZQW
iterates `zqwY`/`zqwX`, Collatz–Wielandt bounds `zqwLowerBound`/`zqwUpperBound`, monotonicity,
exactness of the stopping criterion, and global convergence to `hec H`.

## Main declarations

* `Papers.arxiv_2604_19466.shiftedAdjacencyTensor`,
  `Papers.arxiv_2604_19466.isEigenvector_shiftedAdjacencyTensor_iff`,
  `Papers.arxiv_2604_19466.spectralRadius_shiftedAdjacencyTensor`
* `Papers.arxiv_2604_19466.lpNorm`, `Papers.arxiv_2604_19466.rpowVec`,
  `Papers.arxiv_2604_19466.zqwStep`, `Papers.arxiv_2604_19466.zqwY`,
  `Papers.arxiv_2604_19466.zqwX`, `Papers.arxiv_2604_19466.zqwLowerBound`,
  `Papers.arxiv_2604_19466.zqwUpperBound`
* `Papers.arxiv_2604_19466.zqwLowerBound_le_spectralRadius_add_one`,
  `Papers.arxiv_2604_19466.spectralRadius_add_one_le_zqwUpperBound`,
  `Papers.arxiv_2604_19466.zqwLowerBound_mono`, `Papers.arxiv_2604_19466.zqwUpperBound_anti`,
  `Papers.arxiv_2604_19466.zqwLowerBound_eq_zqwUpperBound_iff`,
  `Papers.arxiv_2604_19466.tendsto_zqwY_hec`,
  `Papers.arxiv_2604_19466.tendsto_zqwLowerBound_sub_one`,
  `Papers.arxiv_2604_19466.tendsto_zqwUpperBound_sub_one`

## Source correspondence

* `1126.tex`, Section 4.1, Algorithm 1 (lines 374–406):
  Steps 3–5 and Zhou–Qi–Wu convergence -> `shiftedAdjacencyTensor`, `zqwY`, `zqwX`, `zqwLowerBound`,
  `zqwUpperBound`, `zqwLowerBound_eq_zqwUpperBound_iff`, `tendsto_zqwY_hec`,
  `tendsto_zqwLowerBound_sub_one`, `tendsto_zqwUpperBound_sub_one`.
-/

public section

namespace Papers.arxiv_2604_19466

open Filter Finset Hypergraph Hypermatrix Topology

section Algorithm

/-- Coordinatewise real power `x^{[α]}` sending `i` to `(x i)^α`. -/
noncomputable def rpowVec {V : Type*} (α : ℝ) (x : V → ℝ) : V → ℝ := fun i ↦ (x i) ^ α
lemma rpowVec_def {V : Type*} (α : ℝ) (x : V → ℝ) : rpowVec α x = fun i ↦ (x i) ^ α := by rfl
@[simp] theorem rpowVec_apply {V : Type*} (α : ℝ) (x : V → ℝ) (i : V) :
    rpowVec α x i = (x i) ^ α := by rfl

/-- Coordinatewise real power preserves `posOrthant V`. -/
theorem rpowVec_mem_posOrthant {V : Type*} (α : ℝ) {x : V → ℝ} (hx : x ∈ posOrthant V) :
    rpowVec α x ∈ posOrthant V :=
  mem_posOrthant.mpr fun i ↦ Real.rpow_pos_of_pos (mem_posOrthant.mp hx i) α

private lemma rpow_inv_nat_pow {s : ℕ} (hs : 1 ≤ s) {a : ℝ} (ha : 0 ≤ a) :
    (a ^ (1 / (s : ℝ))) ^ s = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

variable {V : Type*} [Fintype V]

/-- The finite-dimensional `ℓ_p` norm `(∑ i, |w i|^p)^{1/p}` of a real vector `w : V → ℝ`. -/
noncomputable def lpNorm (p : ℕ) (w : V → ℝ) : ℝ := (∑ i : V, |w i| ^ p) ^ (1 / (p : ℝ))
lemma lpNorm_def (p : ℕ) (w : V → ℝ) : lpNorm p w = (∑ i : V, |w i| ^ p) ^ (1 / (p : ℝ)) := by rfl

/-- For `w ∈ posOrthant V` on nonempty `V`, `lpNorm p w` is strictly positive. -/
theorem lpNorm_pos_of_mem_posOrthant [Nonempty V] (p : ℕ) {w : V → ℝ} (hw : w ∈ posOrthant V) :
    0 < lpNorm p w := Real.rpow_pos_of_pos (Finset.sum_pos
  (fun i _ ↦ pow_pos (abs_pos.mpr (mem_posOrthant.mp hw i).ne') p) Finset.univ_nonempty) _

/-- Normalizing `w ∈ posOrthant V` by `lpNorm p w` (`1 ≤ p`) lands on `unitSphereNonneg p V`. -/
theorem inv_lpNorm_smul_mem_unitSphereNonneg [Nonempty V] {p : ℕ} (hp : 1 ≤ p) {w : V → ℝ}
    (hw : w ∈ posOrthant V) : (1 / lpNorm p w) • w ∈ unitSphereNonneg p V := by
  have hlp := lpNorm_pos_of_mem_posOrthant p hw; have hw_pos := mem_posOrthant.mp hw
  have hpow : lpNorm p w ^ p = ∑ i : V, w i ^ p := by
    rw [lpNorm_def, Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_pos (hw_pos i)],
      ← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ pow_nonneg (hw_pos i).le p),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  refine mem_unitSphereNonneg.mpr ⟨fun i ↦ mul_nonneg (by positivity) (hw_pos i).le, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← hpow, one_div, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero p hlp.ne')]

private lemma contract_mono_vec {r : ℕ} {A : Hypermatrix (r + 1) V ℝ} (hA : A.IsNonneg)
    {u v : V → ℝ} (hu : ∀ j, 0 ≤ u j) (huv : ∀ j, u j ≤ v j) (i : V) :
    contract A u i ≤ contract A v i := by
  rw [contract_apply_succ, contract_apply_succ]
  refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ ((isNonneg_iff _).mp hA _)
  gcongr <;> [exact fun k _ ↦ hu (m k); exact huv (m _)]

variable [DecidableEq V]

/-- The identity-shifted hypergraph adjacency tensor `ℬ_H = 𝒜_H + ℐ` of order `lcmOrder H + 1`. -/
noncomputable def shiftedAdjacencyTensor (H : Hypergraph V) : Hypermatrix (lcmOrder H + 1) V ℝ :=
  adjacencyTensor H + unitTensor (lcmOrder H + 1) V
lemma shiftedAdjacencyTensor_def (H : Hypergraph V) :
    shiftedAdjacencyTensor H = adjacencyTensor H + unitTensor (lcmOrder H + 1) V := by rfl
@[simp] theorem shiftedAdjacencyTensor_apply (H : Hypergraph V) (m : Fin (lcmOrder H + 1) → V) :
    shiftedAdjacencyTensor H m = adjacencyTensor H m +
      (unitTensor (lcmOrder H + 1) V : Hypermatrix (lcmOrder H + 1) V ℝ) m := by rfl

/-- Every entry of `shiftedAdjacencyTensor H` is nonnegative. -/
theorem isNonneg_shiftedAdjacencyTensor (H : Hypergraph V) : (shiftedAdjacencyTensor H).IsNonneg :=
  (isNonneg_adjacencyTensor H).add (isNonneg_unitTensor (lcmOrder H + 1) V)
/-- Every diagonal entry `shiftedAdjacencyTensor H (fun _ ↦ i)` is at least `1`. -/
theorem one_le_shiftedAdjacencyTensor_const (H : Hypergraph V) (i : V) :
    1 ≤ shiftedAdjacencyTensor H (fun _ ↦ i) := by
  rw [shiftedAdjacencyTensor_apply, unitTensor_def,
    diagonalTensor_const (Nat.succ_pos _) (fun _ ↦ (1 : ℝ)) i]
  linarith [(isNonneg_iff _).mp (isNonneg_adjacencyTensor H) (fun _ ↦ i)]
/-- Contraction of `shiftedAdjacencyTensor H` shifts `contract (adjacencyTensor H) y` by `y_i^s`. -/
theorem contract_shiftedAdjacencyTensor_apply (H : Hypergraph V) (y : V → ℝ) (i : V) :
    contract (shiftedAdjacencyTensor H) y i =
      contract (adjacencyTensor H) y i + y i ^ lcmOrder H := by
  rw [shiftedAdjacencyTensor_def, contract_add, Pi.add_apply,
    contract_unitTensor_apply (Nat.le_add_left 1 _), Nat.add_sub_cancel]
/-- Contraction of `shiftedAdjacencyTensor H` maps `posOrthant V` into `posOrthant V`. -/
theorem contract_shiftedAdjacencyTensor_mem_posOrthant (H : Hypergraph V) {y : V → ℝ}
    (hy : y ∈ posOrthant V) : contract (shiftedAdjacencyTensor H) y ∈ posOrthant V := by
  rw [mem_posOrthant] at hy ⊢; intro i; rw [contract_shiftedAdjacencyTensor_apply]
  linarith [contract_nonneg (isNonneg_adjacencyTensor H) (fun j ↦ (hy j).le) i,
    pow_pos (hy i) (lcmOrder H)]
/-- Eigenpair shift equivalence between `shiftedAdjacencyTensor H` and `adjacencyTensor H`. -/
theorem isEigenvector_shiftedAdjacencyTensor_iff (H : Hypergraph V) (lam : ℝ) (y : V → ℝ) :
    (shiftedAdjacencyTensor H).IsEigenvector (lam + 1) y ↔
      (adjacencyTensor H).IsEigenvector lam y := by
  rw [isEigenvector_iff, isEigenvector_iff]; refine and_congr_right fun _ ↦ ?_
  simp only [Nat.add_sub_cancel, funext_iff, contract_shiftedAdjacencyTensor_apply,
    Pi.smul_apply, powVec_apply, smul_eq_mul]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- For connected `H`, `hec H` is an eigenvector of `shiftedAdjacencyTensor H` for `ρ(𝒜_H) + 1`. -/
theorem isEigenvector_shiftedAdjacencyTensor_hec [Nonempty V] {H : Hypergraph V}
    (hV : V(H) = Set.univ) (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) (hConn : H.IsConnected) :
    (shiftedAdjacencyTensor H).IsEigenvector ((adjacencyTensor H).spectralRadius + 1) (hec H) :=
  (isEigenvector_shiftedAdjacencyTensor_iff H _ _).mpr (isEigenvector_hec hV h2 hConn)
/-- For connected `H`, `(shiftedAdjacencyTensor H).spectralRadius = ρ(𝒜_H) + 1`. -/
theorem spectralRadius_shiftedAdjacencyTensor [Nonempty V] {H : Hypergraph V}
    (hV : V(H) = Set.univ) (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) (hConn : H.IsConnected) :
    (shiftedAdjacencyTensor H).spectralRadius = (adjacencyTensor H).spectralRadius + 1 :=
  (eq_spectralRadius_of_isNonneg_of_isEigenvector_of_mem_posOrthant (Nat.le_add_left 1 _)
    (isNonneg_shiftedAdjacencyTensor H) (hec_mem_posOrthant H)
    (isEigenvector_shiftedAdjacencyTensor_hec hV h2 hConn)).symm

/-- One step of the ZQW map: contract `shiftedAdjacencyTensor H`, take `1 / s` power, and
normalize in `ℓ_{s + 1}` norm. -/
noncomputable def zqwStep (H : Hypergraph V) (y : V → ℝ) : V → ℝ :=
  let w := rpowVec (1 / (lcmOrder H : ℝ)) (contract (shiftedAdjacencyTensor H) y)
  (1 / lpNorm (lcmOrder H + 1) w) • w
lemma zqwStep_def (H : Hypergraph V) (y : V → ℝ) :
    zqwStep H y = let w := rpowVec (1 / (lcmOrder H : ℝ)) (contract (shiftedAdjacencyTensor H) y)
      (1 / lpNorm (lcmOrder H + 1) w) • w := by rfl
@[simp] theorem zqwStep_apply (H : Hypergraph V) (y : V → ℝ) (i : V) :
    zqwStep H y i = (1 / lpNorm (lcmOrder H + 1)
      (rpowVec (1 / (lcmOrder H : ℝ)) (contract (shiftedAdjacencyTensor H) y))) *
        (contract (shiftedAdjacencyTensor H) y i) ^ (1 / (lcmOrder H : ℝ)) := by rfl

/-- Primary vector sequence `y^{(t)}` of the ZQW algorithm starting from `y₀`. -/
noncomputable def zqwY (H : Hypergraph V) (y₀ : V → ℝ) : ℕ → V → ℝ
  | 0 => y₀ | t + 1 => zqwStep H (zqwY H y₀ t)
@[simp] theorem zqwY_zero (H : Hypergraph V) (y₀ : V → ℝ) : zqwY H y₀ 0 = y₀ := by rfl
@[simp] theorem zqwY_succ (H : Hypergraph V) (y₀ : V → ℝ) (t : ℕ) :
    zqwY H y₀ (t + 1) = zqwStep H (zqwY H y₀ t) := by rfl

/-- Contracted iterate sequence `x^{(t)} = ℬ_H (y^{(t)})^s` of the ZQW algorithm. -/
noncomputable def zqwX (H : Hypergraph V) (y₀ : V → ℝ) (t : ℕ) : V → ℝ :=
  contract (shiftedAdjacencyTensor H) (zqwY H y₀ t)
lemma zqwX_def (H : Hypergraph V) (y₀ : V → ℝ) (t : ℕ) :
    zqwX H y₀ t = contract (shiftedAdjacencyTensor H) (zqwY H y₀ t) := by rfl
@[simp] theorem zqwX_apply (H : Hypergraph V) (y₀ : V → ℝ) (t : ℕ) (i : V) :
    zqwX H y₀ t i = contract (shiftedAdjacencyTensor H) (zqwY H y₀ t) i := by rfl
/-- Initial contracted vector `x^{(0)} = ℬ_H (y^{(0)})^s`. -/
theorem zqwX_zero (H : Hypergraph V) (y₀ : V → ℝ) :
    zqwX H y₀ 0 = contract (shiftedAdjacencyTensor H) y₀ := by rfl
/-- Next iterate `y^{(t+1)}` expressed by normalizing `(x^{(t)})^{[1/s]}` in `ℓ_{s+1}` norm. -/
theorem zqwY_succ_eq_smul_rpowVec_zqwX (H : Hypergraph V) (y₀ : V → ℝ) (t : ℕ) :
    zqwY H y₀ (t + 1) =
      (1 / lpNorm (lcmOrder H + 1) (rpowVec (1 / (lcmOrder H : ℝ)) (zqwX H y₀ t))) •
        rpowVec (1 / (lcmOrder H : ℝ)) (zqwX H y₀ t) := by rfl

/-- Collatz–Wielandt lower Rayleigh quotient `min_i x_i^{(t)} / (y_i^{(t)})^s`. -/
noncomputable def zqwLowerBound [Nonempty V] (H : Hypergraph V) (y₀ : V → ℝ) (t : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ zqwX H y₀ t i / (zqwY H y₀ t i) ^ lcmOrder H
lemma zqwLowerBound_def [Nonempty V] (H : Hypergraph V) (y₀ : V → ℝ) (t : ℕ) :
    zqwLowerBound H y₀ t = Finset.univ.inf' Finset.univ_nonempty
      fun i ↦ zqwX H y₀ t i / (zqwY H y₀ t i) ^ lcmOrder H := by rfl
/-- Collatz–Wielandt upper Rayleigh quotient `max_i x_i^{(t)} / (y_i^{(t)})^s`. -/
noncomputable def zqwUpperBound [Nonempty V] (H : Hypergraph V) (y₀ : V → ℝ) (t : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ zqwX H y₀ t i / (zqwY H y₀ t i) ^ lcmOrder H
lemma zqwUpperBound_def [Nonempty V] (H : Hypergraph V) (y₀ : V → ℝ) (t : ℕ) :
    zqwUpperBound H y₀ t = Finset.univ.sup' Finset.univ_nonempty
      fun i ↦ zqwX H y₀ t i / (zqwY H y₀ t i) ^ lcmOrder H := by rfl

/-- `zqwStep H` preserves strict positivity on `posOrthant V`. -/
theorem zqwStep_mem_posOrthant (H : Hypergraph V) {y : V → ℝ} (hy : y ∈ posOrthant V) :
    zqwStep H y ∈ posOrthant V := by
  rcases isEmpty_or_nonempty V with hEmpty | _
  · exact mem_posOrthant.mpr fun i ↦ IsEmpty.elim hEmpty i
  · have hw := rpowVec_mem_posOrthant (1 / (lcmOrder H : ℝ))
      (contract_shiftedAdjacencyTensor_mem_posOrthant H hy)
    exact mem_posOrthant.mpr fun i ↦
      mul_pos (one_div_pos.mpr (lpNorm_pos_of_mem_posOrthant _ hw)) (mem_posOrthant.mp hw i)
/-- Every iterate `zqwY H y₀ t` remains strictly positive whenever `y₀ ∈ posOrthant V`. -/
theorem zqwY_mem_posOrthant (H : Hypergraph V) {y₀ : V → ℝ} (hy₀ : y₀ ∈ posOrthant V) (t : ℕ) :
    zqwY H y₀ t ∈ posOrthant V := Nat.rec hy₀ (fun _ ih ↦ zqwStep_mem_posOrthant H ih) t
/-- Every contracted iterate `zqwX H y₀ t` is strictly positive whenever `y₀ ∈ posOrthant V`. -/
theorem zqwX_mem_posOrthant (H : Hypergraph V) {y₀ : V → ℝ} (hy₀ : y₀ ∈ posOrthant V) (t : ℕ) :
    zqwX H y₀ t ∈ posOrthant V :=
  contract_shiftedAdjacencyTensor_mem_posOrthant H (zqwY_mem_posOrthant H hy₀ t)
/-- From `t + 1 ≥ 1` onward, `zqwY H y₀ (t + 1)` lies on `unitSphereNonneg (lcmOrder H + 1) V`. -/
theorem zqwY_succ_mem_unitSphereNonneg [Nonempty V] (H : Hypergraph V) {y₀ : V → ℝ}
    (hy₀ : y₀ ∈ posOrthant V) (t : ℕ) :
    zqwY H y₀ (t + 1) ∈ unitSphereNonneg (lcmOrder H + 1) V :=
  inv_lpNorm_smul_mem_unitSphereNonneg (Nat.le_add_left 1 _)
    (rpowVec_mem_posOrthant _ (zqwX_mem_posOrthant H hy₀ t))
/-- Filtering `Finset.univ` by `0 < zqwY H y₀ t i` yields `Finset.univ` for `y₀ ∈ posOrthant V`. -/
theorem filter_zqwY_pos_eq_univ (H : Hypergraph V) {y₀ : V → ℝ} (hy₀ : y₀ ∈ posOrthant V) (t : ℕ) :
    (Finset.univ.filter fun i : V ↦ 0 < zqwY H y₀ t i) = Finset.univ :=
  Finset.filter_true_of_mem fun i _ ↦ mem_posOrthant.mp (zqwY_mem_posOrthant H hy₀ t) i

private lemma zqwY_succ_pow_eq {H : Hypergraph V} (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard)
    {y₀ : V → ℝ} (hy₀ : y₀ ∈ posOrthant V) (t : ℕ) (j : V) :
    zqwY H y₀ (t + 1) j ^ lcmOrder H =
      (1 / lpNorm (lcmOrder H + 1) (rpowVec (1 / (lcmOrder H : ℝ)) (zqwX H y₀ t))) ^ lcmOrder H *
        zqwX H y₀ t j := by
  rw [zqwY_succ_eq_smul_rpowVec_zqwX, Pi.smul_apply, smul_eq_mul, rpowVec_apply, mul_pow,
    rpow_inv_nat_pow (one_le_lcmOrder h2) (mem_posOrthant.mp (zqwX_mem_posOrthant H hy₀ t) j).le]

private lemma contract_smul_zqwY_eq {H : Hypergraph V} (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard)
    {y₀ : V → ℝ} (hy₀ : y₀ ∈ posOrthant V) (t : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) (i : V) :
    contract (shiftedAdjacencyTensor H)
      (((1 / lpNorm (lcmOrder H + 1) (rpowVec (1 / (lcmOrder H : ℝ)) (zqwX H y₀ t))) *
        μ ^ (1 / (lcmOrder H : ℝ))) • zqwY H y₀ t) i = μ * zqwY H y₀ (t + 1) i ^ lcmOrder H := by
  rw [contract_smul_right (Nat.le_add_left 1 _), Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul,
    mul_pow, rpow_inv_nat_pow (one_le_lcmOrder h2) hμ, zqwY_succ_pow_eq h2 hy₀ t i, zqwX_apply]
  ring

variable [Nonempty V]

/-- Collatz–Wielandt lower bound: `zqwLowerBound H y₀ t ≤ ρ(𝒜_H) + 1` at every iteration `t`. -/
theorem zqwLowerBound_le_spectralRadius_add_one {H : Hypergraph V}
    (hV : V(H) = Set.univ) (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) (hConn : H.IsConnected)
    {y₀ : V → ℝ} (hy₀ : y₀ ∈ posOrthant V) (t : ℕ) :
    zqwLowerBound H y₀ t ≤ (adjacencyTensor H).spectralRadius + 1 := by
  have hy := zqwY_mem_posOrthant H hy₀ t; obtain ⟨i₀⟩ := ‹Nonempty V›
  refine ge_of_isEigenvector_of_le_contract_of_mem_posOrthant (Nat.le_add_left 1 _)
    (isNonneg_shiftedAdjacencyTensor H) (hec_mem_posOrthant H)
    (isEigenvector_shiftedAdjacencyTensor_hec hV h2 hConn) (posOrthant_subset_nonnegOrthant V hy)
    (fun h0 ↦ (mem_posOrthant.mp hy i₀).ne' (congrFun h0 i₀)) fun i ↦ ?_
  simp only [Nat.add_sub_cancel]
  exact (le_div_iff₀ (pow_pos (mem_posOrthant.mp hy i) _)).mp (Finset.inf'_le _ (Finset.mem_univ i))

/-- Collatz–Wielandt upper bound: `ρ(𝒜_H) + 1 ≤ zqwUpperBound H y₀ t` at every iteration `t`. -/
theorem spectralRadius_add_one_le_zqwUpperBound {H : Hypergraph V}
    (hV : V(H) = Set.univ) (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) (hConn : H.IsConnected)
    {y₀ : V → ℝ} (hy₀ : y₀ ∈ posOrthant V) (t : ℕ) :
    (adjacencyTensor H).spectralRadius + 1 ≤ zqwUpperBound H y₀ t := by
  have hy := zqwY_mem_posOrthant H hy₀ t
  refine le_of_isEigenvector_of_contract_le_of_mem_posOrthant (Nat.le_add_left 1 _)
    (isNonneg_shiftedAdjacencyTensor H) (posOrthant_subset_nonnegOrthant V (hec_mem_posOrthant H))
    (isEigenvector_shiftedAdjacencyTensor_hec hV h2 hConn) hy fun i ↦ ?_
  simp only [Nat.add_sub_cancel]
  exact (div_le_iff₀ (pow_pos (mem_posOrthant.mp hy i) _)).mp
    (Finset.le_sup' (fun j ↦ zqwX H y₀ t j / (zqwY H y₀ t j) ^ lcmOrder H) (Finset.mem_univ i))

/-- The Collatz–Wielandt lower sequence `zqwLowerBound H y₀` is monotonically nondecreasing. -/
theorem zqwLowerBound_mono {H : Hypergraph V} (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) {y₀ : V → ℝ}
    (hy₀ : y₀ ∈ posOrthant V) (t : ℕ) : zqwLowerBound H y₀ t ≤ zqwLowerBound H y₀ (t + 1) := by
  set s := lcmOrder H; have hs : 1 ≤ s := one_le_lcmOrder h2; let α := zqwLowerBound H y₀ t
  have hy := zqwY_mem_posOrthant H hy₀ t; have hx := zqwX_mem_posOrthant H hy₀ t
  have hy' := zqwY_mem_posOrthant H hy₀ (t + 1)
  let c := 1 / lpNorm (s + 1) (rpowVec (1 / (s : ℝ)) (zqwX H y₀ t))
  have hc : 0 < c := one_div_pos.mpr (lpNorm_pos_of_mem_posOrthant _ (rpowVec_mem_posOrthant _ hx))
  have hα : 0 < α := (Finset.lt_inf'_iff _).mpr fun i _ ↦
    div_pos (mem_posOrthant.mp hx i) (pow_pos (mem_posOrthant.mp hy i) s)
  refine Finset.le_inf' _ _ fun i _ ↦ (le_div_iff₀ (pow_pos (mem_posOrthant.mp hy' i) s)).mpr ?_
  rw [← contract_smul_zqwY_eq h2 hy₀ t hα.le i, zqwX_apply]
  refine contract_mono_vec (isNonneg_shiftedAdjacencyTensor H)
    (fun j ↦ mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hα.le _)) (mem_posOrthant.mp hy j).le)
    (fun j ↦ le_of_pow_le_pow_left₀ (by omega : s ≠ 0) (mem_posOrthant.mp hy' j).le ?_) i
  rw [mul_pow, mul_pow, rpow_inv_nat_pow hs hα.le, zqwY_succ_pow_eq h2 hy₀ t j, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos (mem_posOrthant.mp hy j) s)).mp
    (Finset.inf'_le (f := fun k ↦ zqwX H y₀ t k / zqwY H y₀ t k ^ s) (Finset.mem_univ j)))
    (pow_nonneg hc.le s)

/-- The Collatz–Wielandt upper sequence `zqwUpperBound H y₀` is monotonically nonincreasing. -/
theorem zqwUpperBound_anti {H : Hypergraph V} (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) {y₀ : V → ℝ}
    (hy₀ : y₀ ∈ posOrthant V) (t : ℕ) : zqwUpperBound H y₀ (t + 1) ≤ zqwUpperBound H y₀ t := by
  set s := lcmOrder H; have hs : 1 ≤ s := one_le_lcmOrder h2; obtain ⟨i₀⟩ := ‹Nonempty V›
  have hy := zqwY_mem_posOrthant H hy₀ t; have hx := zqwX_mem_posOrthant H hy₀ t
  have hy' := zqwY_mem_posOrthant H hy₀ (t + 1); let β := zqwUpperBound H y₀ t
  let c := 1 / lpNorm (s + 1) (rpowVec (1 / (s : ℝ)) (zqwX H y₀ t))
  have hc : 0 < c := one_div_pos.mpr (lpNorm_pos_of_mem_posOrthant _ (rpowVec_mem_posOrthant _ hx))
  have hβ : 0 < β := (div_pos (mem_posOrthant.mp hx i₀)
    (pow_pos (mem_posOrthant.mp hy i₀) s)).trans_le
    (Finset.le_sup' (fun j ↦ zqwX H y₀ t j / zqwY H y₀ t j ^ s) (Finset.mem_univ i₀))
  refine Finset.sup'_le _ _ fun i _ ↦ (div_le_iff₀ (pow_pos (mem_posOrthant.mp hy' i) s)).mpr ?_
  rw [← contract_smul_zqwY_eq h2 hy₀ t hβ.le i, zqwX_apply]
  refine contract_mono_vec (isNonneg_shiftedAdjacencyTensor H)
    (fun j ↦ (mem_posOrthant.mp hy' j).le) (fun j ↦ le_of_pow_le_pow_left₀ (by omega : s ≠ 0)
      (mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hβ.le _)) (mem_posOrthant.mp hy j).le) ?_) i
  rw [mul_pow, mul_pow, rpow_inv_nat_pow hs hβ.le, zqwY_succ_pow_eq h2 hy₀ t j, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos (mem_posOrthant.mp hy j) s)).mp
    (Finset.le_sup' (fun k ↦ zqwX H y₀ t k / zqwY H y₀ t k ^ s) (Finset.mem_univ j)))
    (pow_nonneg hc.le s)

/-- When the Collatz–Wielandt bounds coincide, `zqwLowerBound H y₀ t - 1 = ρ(𝒜_H)`. -/
theorem zqwLowerBound_sub_one_eq_spectralRadius_of_eq {H : Hypergraph V}
    (hV : V(H) = Set.univ) (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) (hConn : H.IsConnected) {y₀ : V → ℝ}
    (hy₀ : y₀ ∈ posOrthant V) {t : ℕ} (heq : zqwLowerBound H y₀ t = zqwUpperBound H y₀ t) :
    zqwLowerBound H y₀ t - 1 = (adjacencyTensor H).spectralRadius := by
  linarith [zqwLowerBound_le_spectralRadius_add_one hV h2 hConn hy₀ t,
    spectralRadius_add_one_le_zqwUpperBound hV h2 hConn hy₀ t]

/-- For `t ≥ 1`, `zqwLowerBound H y₀ t = zqwUpperBound H y₀ t` iff `zqwY H y₀ t = hec H`. -/
theorem zqwLowerBound_eq_zqwUpperBound_iff {H : Hypergraph V}
    (hV : V(H) = Set.univ) (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) (hConn : H.IsConnected)
    {y₀ : V → ℝ} (hy₀ : y₀ ∈ posOrthant V) {t : ℕ} (ht : 1 ≤ t) :
    zqwLowerBound H y₀ t = zqwUpperBound H y₀ t ↔ zqwY H y₀ t = hec H := by
  refine ⟨fun heq ↦ ?_, fun hy_eq ↦ ?_⟩
  · rcases t with _ | k; · omega
    have hsph := zqwY_succ_mem_unitSphereNonneg H hy₀ k
    have hy_pos := zqwY_mem_posOrthant H hy₀ (k + 1)
    have hμ := zqwLowerBound_sub_one_eq_spectralRadius_of_eq hV h2 hConn hy₀ heq
    have heigB : (shiftedAdjacencyTensor H).IsEigenvector
        ((adjacencyTensor H).spectralRadius + 1) (zqwY H y₀ (k + 1)) :=
      (isEigenvector_iff _ _ _).mpr ⟨ne_zero_of_mem_unitSphereNonneg (Nat.le_add_left 1 _) hsph,
        funext fun i ↦ by
          simp only [Nat.add_sub_cancel, Pi.smul_apply, powVec_apply, smul_eq_mul]
          have h1 : zqwLowerBound H y₀ (k + 1) ≤ _ := Finset.inf'_le _ (Finset.mem_univ i)
          have h2' : _ ≤ zqwUpperBound H y₀ (k + 1) := Finset.le_sup'
            (fun j ↦ zqwX H y₀ (k + 1) j / zqwY H y₀ (k + 1) j ^ lcmOrder H) (Finset.mem_univ i)
          rw [zqwX_apply] at h1 h2'
          exact (div_eq_iff (pow_pos (mem_posOrthant.mp hy_pos i) _).ne').mp (by linarith)⟩
    exact (existsUnique_hec hV h2 hConn).unique
      ⟨hsph, hy_pos, (isEigenvector_shiftedAdjacencyTensor_iff H _ _).mp heigB⟩
      ⟨hec_mem_unitSphereNonneg H, hec_mem_posOrthant H, isEigenvector_hec hV h2 hConn⟩
  · have heig := (isEigenvector_iff _ _ _).mp (isEigenvector_shiftedAdjacencyTensor_hec hV h2 hConn)
    have hquot : ∀ i, zqwX H y₀ t i / (zqwY H y₀ t i) ^ lcmOrder H =
        (adjacencyTensor H).spectralRadius + 1 := fun i ↦ by
      rw [zqwX_apply, hy_eq]; have hcon := congrFun heig.2 i
      simp only [Nat.add_sub_cancel, Pi.smul_apply, powVec_apply, smul_eq_mul] at hcon
      rw [hcon, mul_div_cancel_right₀ _
        (pow_pos (mem_posOrthant.mp (hec_mem_posOrthant H) i) _).ne']
    rw [zqwLowerBound_def, zqwUpperBound_def]; simp_rw [hquot]
    rw [Finset.inf'_const, Finset.sup'_const]

end Algorithm

section GlobalConvergence

variable {V : Type*} [Fintype V] [Nonempty V]

private noncomputable def minRatio (H : Hypergraph V) (y : V → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ y i / hec H i
private noncomputable def maxRatio (H : Hypergraph V) (y : V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ y i / hec H i
private noncomputable def hilbertRatio (H : Hypergraph V) (y : V → ℝ) : ℝ :=
  minRatio H y / maxRatio H y
private lemma minRatio_pos (H : Hypergraph V) {y : V → ℝ} (hy : y ∈ posOrthant V) :
    0 < minRatio H y := (Finset.lt_inf'_iff _).mpr fun i _ ↦
  div_pos (mem_posOrthant.mp hy i) (mem_posOrthant.mp (hec_mem_posOrthant H) i)
private lemma minRatio_le_maxRatio (H : Hypergraph V) (y : V → ℝ) : minRatio H y ≤ maxRatio H y :=
  let ⟨i₀⟩ := ‹Nonempty V›
  (Finset.inf'_le _ (Finset.mem_univ i₀)).trans
    (Finset.le_sup' (fun i ↦ y i / hec H i) (Finset.mem_univ i₀))
private lemma maxRatio_pos (H : Hypergraph V) {y : V → ℝ} (hy : y ∈ posOrthant V) :
    0 < maxRatio H y := (minRatio_pos H hy).trans_le (minRatio_le_maxRatio H y)

private lemma minRatio_le_one_and_one_le_maxRatio (H : Hypergraph V)
    {z : V → ℝ} (hz : z ∈ unitSphereNonneg (lcmOrder H + 1) V) :
    minRatio H z ≤ 1 ∧ 1 ≤ maxRatio H z := by
  have hu_sph := mem_unitSphereNonneg.mp (hec_mem_unitSphereNonneg H)
  have hz_sph := mem_unitSphereNonneg.mp hz; have hu_pos := mem_posOrthant.mp (hec_mem_posOrthant H)
  refine ⟨?_, ?_⟩
  · rcases le_or_gt (minRatio H z) 0 with hle0 | hpos
    · exact hle0.trans zero_le_one
    · refine le_of_pow_le_pow_left₀ (Nat.succ_ne_zero (lcmOrder H)) zero_le_one ?_
      rw [one_pow, ← hz_sph.2, ← mul_one (minRatio H z ^ (lcmOrder H + 1)), ← hu_sph.2,
        Finset.mul_sum]; simp_rw [← mul_pow]
      exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (mul_nonneg hpos.le (hu_pos i).le)
        ((le_div_iff₀ (hu_pos i)).mp (Finset.inf'_le _ (Finset.mem_univ i))) _
  · obtain ⟨i₀⟩ := ‹Nonempty V›
    refine le_of_pow_le_pow_left₀ (Nat.succ_ne_zero (lcmOrder H))
      ((div_nonneg (hz_sph.1 i₀) (hu_pos i₀).le).trans
        (Finset.le_sup' (fun j ↦ z j / hec H j) (Finset.mem_univ i₀))) ?_
    rw [one_pow, ← hz_sph.2, ← mul_one (maxRatio H z ^ (lcmOrder H + 1)), ← hu_sph.2,
      Finset.mul_sum]; simp_rw [← mul_pow]
    exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hz_sph.1 i)
      ((div_le_iff₀ (hu_pos i)).mp (Finset.le_sup' (fun j ↦ z j / hec H j) (Finset.mem_univ i))) _

omit [Nonempty V] in
private lemma continuous_contract {r : ℕ} (A : Hypermatrix (r + 1) V ℝ) : Continuous (contract A) :=
  by refine continuous_pi fun i ↦ ?_; simp_rw [contract_apply_succ]; fun_prop

variable [DecidableEq V]

private noncomputable def badSet (H : Hypergraph V) (γ : ℝ) (y : V → ℝ) : Finset V :=
  Finset.univ.filter fun i ↦ y i / hec H i ≤ γ
omit [Nonempty V] in
private lemma iterate_zqwStep_pos (H : Hypergraph V) {y : V → ℝ} (hy : y ∈ posOrthant V) (n : ℕ) :
    (zqwStep H)^[n] y ∈ posOrthant V :=
  Nat.rec hy (fun _ ih ↦ by rw [Function.iterate_succ_apply']; exact zqwStep_mem_posOrthant H ih) n

private lemma zqwStep_scale_factor {H : Hypergraph V} (hV : V(H) = Set.univ)
    (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) (hConn : H.IsConnected) {z : V → ℝ} (hz : z ∈ posOrthant V) :
    ∃ a : ℝ, 0 < a ∧
      (∀ {γ : ℝ}, 0 ≤ γ → (∀ j, γ ≤ z j / hec H j) → ∀ i, a * γ ≤ zqwStep H z i / hec H i) ∧
      (∀ {β : ℝ}, 0 ≤ β → (∀ j, z j / hec H j ≤ β) → ∀ i, zqwStep H z i / hec H i ≤ a * β) ∧
      (∀ {γ : ℝ}, 0 < γ → (∀ j, γ ≤ z j / hec H j) →
        ∀ {i : V} {t : Fin (lcmOrder H) → V}, 0 < shiftedAdjacencyTensor H (Fin.cons i t) →
        ∀ {k₀ : Fin (lcmOrder H)}, γ < z (t k₀) / hec H (t k₀) →
        a * γ < zqwStep H z i / hec H i) := by
  have hs_ne : (lcmOrder H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := one_le_lcmOrder h2; omega)
  have hu_pos := mem_posOrthant.mp (hec_mem_posOrthant H)
  let c := 1 / lpNorm (lcmOrder H + 1)
    (rpowVec (1 / (lcmOrder H : ℝ)) (contract (shiftedAdjacencyTensor H) z))
  have hc : 0 < c := one_div_pos.mpr (lpNorm_pos_of_mem_posOrthant _
    (rpowVec_mem_posOrthant _ (contract_shiftedAdjacencyTensor_mem_posOrthant H hz)))
  let q := ((adjacencyTensor H).spectralRadius + 1) ^ (1 / (lcmOrder H : ℝ))
  have hρ : 0 < (adjacencyTensor H).spectralRadius + 1 :=
    by linarith [spectralRadius_nonneg (adjacencyTensor H)]
  have hBhec : ∀ (d : ℝ) (hd : 0 ≤ d) (i : V),
      (contract (shiftedAdjacencyTensor H) (d • hec H) i) ^ (1 / (lcmOrder H : ℝ)) =
        d * q * hec H i := fun d hd i ↦ by
    have hcon := congrFun
      ((isEigenvector_iff _ _ _).mp (isEigenvector_shiftedAdjacencyTensor_hec hV h2 hConn)).2 i
    simp only [Nat.add_sub_cancel, Pi.smul_apply, powVec_apply, smul_eq_mul] at hcon
    rw [contract_smul_right (Nat.le_add_left 1 _), Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul,
      hcon, Real.mul_rpow (pow_nonneg hd _) (mul_nonneg hρ.le (pow_nonneg (hu_pos i).le _)),
      Real.mul_rpow hρ.le (pow_nonneg (hu_pos i).le _), ← Real.rpow_natCast d, ← Real.rpow_mul hd,
      ← Real.rpow_natCast (hec H i), ← Real.rpow_mul (hu_pos i).le, mul_one_div_cancel hs_ne,
      Real.rpow_one, Real.rpow_one, mul_assoc]
  refine ⟨c * q, mul_pos hc (Real.rpow_pos_of_pos hρ _), fun {γ} hγ hlo i ↦ ?_,
    fun {β} hβ hhi i ↦ ?_, fun {γ} hγ hlo {i} {t} hB {k₀} hk₀ ↦ ?_⟩
  · rw [le_div_iff₀ (hu_pos i), zqwStep_apply, show c * q * γ * hec H i = c * (γ * q * hec H i) by
      ring, ← hBhec γ hγ i]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (contract_nonneg (isNonneg_shiftedAdjacencyTensor H) (fun j ↦ mul_nonneg hγ (hu_pos j).le) i)
      (contract_mono_vec (isNonneg_shiftedAdjacencyTensor H) (fun j ↦ mul_nonneg hγ (hu_pos j).le)
        (fun j ↦ (le_div_iff₀ (hu_pos j)).mp (hlo j)) i) (by positivity)) hc.le
  · rw [div_le_iff₀ (hu_pos i), zqwStep_apply, show c * q * β * hec H i = c * (β * q * hec H i) by
      ring, ← hBhec β hβ i]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (contract_nonneg (isNonneg_shiftedAdjacencyTensor H) (fun j ↦ (mem_posOrthant.mp hz j).le) i)
      (contract_mono_vec (isNonneg_shiftedAdjacencyTensor H) (fun j ↦ (mem_posOrthant.mp hz j).le)
        (fun j ↦ (div_le_iff₀ (hu_pos j)).mp (hhi j)) i) (by positivity)) hc.le
  · have hvec : ∀ j, γ * hec H j ≤ z j := fun j ↦ (le_div_iff₀ (hu_pos j)).mp (hlo j)
    have hk₀_lt : γ * hec H (t k₀) < z (t k₀) := (lt_div_iff₀ (hu_pos (t k₀))).mp hk₀
    have hprod_lt : (∏ k, (γ * hec H (t k))) < ∏ k, z (t k) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
      refine (mul_lt_mul_of_pos_right hk₀_lt
        (Finset.prod_pos fun k _ ↦ mul_pos hγ (hu_pos (t k)))).trans_le
        (mul_le_mul_of_nonneg_left ?_ ((mul_pos hγ (hu_pos (t k₀))).trans hk₀_lt).le)
      gcongr <;> [exact fun k _ ↦ mul_nonneg hγ.le (hu_pos (t k)).le; exact hvec (t _)]
    have hcontr_lt : contract (shiftedAdjacencyTensor H) (γ • hec H) i <
        contract (shiftedAdjacencyTensor H) z i := by
      rw [contract_apply_succ, contract_apply_succ]
      refine Finset.sum_lt_sum (fun m _ ↦ mul_le_mul_of_nonneg_left ?_
        ((isNonneg_iff _).mp (isNonneg_shiftedAdjacencyTensor H) _))
        ⟨t, Finset.mem_univ t, mul_lt_mul_of_pos_left hprod_lt hB⟩
      gcongr <;> [exact fun k _ ↦ mul_nonneg hγ.le (hu_pos (m k)).le; exact hvec (m _)]
    rw [lt_div_iff₀ (hu_pos i), zqwStep_apply, show c * q * γ * hec H i = c * (γ * q * hec H i) by
      ring, ← hBhec γ hγ.le i]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow
      (contract_nonneg (isNonneg_shiftedAdjacencyTensor H)
        (fun j ↦ mul_nonneg hγ.le (hu_pos j).le) i) hcontr_lt (by positivity)) hc
private lemma hilbertRatio_le_and_lt_iterate {H : Hypergraph V}
    (hV : V(H) = Set.univ) (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) (hConn : H.IsConnected)
    {y : V → ℝ} (hy : y ∈ posOrthant V) :
    hilbertRatio H y ≤ hilbertRatio H (zqwStep H y) ∧
      (hilbertRatio H y < 1 → hilbertRatio H y < hilbertRatio H ((zqwStep H)^[Fintype.card V] y)) :=
  by
  have hs : 1 ≤ lcmOrder H := one_le_lcmOrder h2; refine ⟨?_, fun hlt1 ↦ ?_⟩
  · obtain ⟨a, ha, hlo, hhi, _⟩ := zqwStep_scale_factor hV h2 hConn hy
    have hmin : a * minRatio H y ≤ minRatio H (zqwStep H y) := Finset.le_inf' _ _ fun i _ ↦
      hlo (minRatio_pos H hy).le (fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)) i
    have hmax : maxRatio H (zqwStep H y) ≤ a * maxRatio H y := Finset.sup'_le _ _ fun i _ ↦
      hhi (maxRatio_pos H hy).le
        (fun j ↦ Finset.le_sup' (fun k ↦ y k / hec H k) (Finset.mem_univ j)) i
    have hmpos := maxRatio_pos H (zqwStep_mem_posOrthant H hy)
    exact ((mul_div_mul_left _ _ ha.ne').symm.trans_le
      (div_le_div_of_nonneg_left (mul_pos ha (minRatio_pos H hy)).le hmpos hmax)).trans
      (div_le_div_of_nonneg_right hmin hmpos.le)
  · have hBIrr : (shiftedAdjacencyTensor H).IsWeaklyIrreducible :=
      ((isWeaklyIrreducible_adjacencyTensor_iff hV h2).mpr hConn).mono fun m ↦
        le_add_of_nonneg_right ((isNonneg_iff _).mp (isNonneg_unitTensor _ V) m)
    have hcard0 : #(badSet H (minRatio H y) y) ≤ Fintype.card V - 1 := by
      obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        fun i ↦ y i / hec H i
      have hnot : imax ∉ badSet H (minRatio H y) y := by
        simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        exact himax.symm ▸ (div_lt_one (maxRatio_pos H hy)).mp hlt1
      have hlt_c : #(badSet H (minRatio H y) y) < #Finset.univ := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, fun heq ↦ hnot (heq ▸ Finset.mem_univ imax)⟩)
      rw [Finset.card_univ] at hlt_c; omega
    have hiter : ∀ k : ℕ, ∃ b : ℝ, 0 < b ∧
        (∀ i, b * minRatio H y ≤ ((zqwStep H)^[k] y) i / hec H i) ∧
        maxRatio H ((zqwStep H)^[k] y) ≤ b * maxRatio H y ∧
        #(badSet H (b * minRatio H y) ((zqwStep H)^[k] y)) ≤ Fintype.card V - 1 - k := fun k ↦ by
      induction k with
      | zero =>
        refine ⟨1, zero_lt_one, fun i ↦ ?_, by simp, by simpa using hcard0⟩
        rw [one_mul, Function.iterate_zero, id_eq]; exact Finset.inf'_le _ (Finset.mem_univ i)
      | succ k ih =>
        obtain ⟨b, hb, hlow, hup, hcardk⟩ := ih
        obtain ⟨a, ha, hlo_s, hhi_s, hstr_s⟩ :=
          zqwStep_scale_factor hV h2 hConn (iterate_zqwStep_pos H hy k)
        have hγk : 0 < b * minRatio H y := mul_pos hb (minRatio_pos H hy)
        have hsub : badSet H (a * (b * minRatio H y)) (zqwStep H ((zqwStep H)^[k] y)) ⊆
            badSet H (b * minRatio H y) ((zqwStep H)^[k] y) := fun i hi ↦ by
          by_contra hni
          simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi hni
          have hB : 0 < shiftedAdjacencyTensor H (Fin.cons i fun _ ↦ i) := by
            rw [show Fin.cons i (fun _ : Fin (lcmOrder H) ↦ i) = fun _ ↦ i from
              funext fun idx ↦ Fin.cases rfl (fun _ ↦ rfl) idx]
            linarith [one_le_shiftedAdjacencyTensor_const H i]
          linarith [hstr_s hγk hlow hB (k₀ := (⟨0, by omega⟩ : Fin (lcmOrder H))) hni]
        refine ⟨a * b, mul_pos ha hb, fun i ↦ ?_, ?_, ?_⟩
        · rw [Function.iterate_succ_apply', mul_assoc]; exact hlo_s hγk.le hlow i
        · rw [Function.iterate_succ_apply', mul_assoc]
          exact Finset.sup'_le _ _ fun i _ ↦ hhi_s (mul_pos hb (maxRatio_pos H hy)).le
            (fun j ↦ (Finset.le_sup' (fun m ↦ ((zqwStep H)^[k] y) m / hec H m)
              (Finset.mem_univ j)).trans hup) i
        · rw [Function.iterate_succ_apply', mul_assoc]
          rcases (badSet H (b * minRatio H y) ((zqwStep H)^[k] y)).eq_empty_or_nonempty with
            hemp | hne
          · rw [hemp, Finset.subset_empty] at hsub; simp [hsub]
          · have hprop : badSet H (b * minRatio H y) ((zqwStep H)^[k] y) ≠ Finset.univ := fun hu ↦
              by rw [hu, Finset.card_univ] at hcardk; have := Fintype.card_pos (α := V); omega
            obtain ⟨m, hBm, hm0, j, hmj⟩ :=
              (isWeaklyIrreducible_iff_of_pos (Nat.succ_pos _) (shiftedAdjacencyTensor H)).mp hBIrr
                _ (Finset.coe_nonempty.mpr hne) (fun hu ↦ hprop (Finset.coe_eq_univ.mp hu))
            obtain ⟨k₀, rfl⟩ := Fin.eq_succ_of_ne_zero (fun h0 : j = 0 ↦ hmj (h0 ▸ hm0))
            simp only [Finset.mem_coe, badSet, Finset.mem_filter, Finset.mem_univ, true_and,
              not_le] at hmj
            have hstrict := hstr_s hγk hlow ((Fin.cons_self_tail m).symm ▸ hBm) hmj
            have hlt_step := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hsub, fun heq ↦ by
                have hmem : m 0 ∈ badSet H (a * (b * minRatio H y))
                  (zqwStep H ((zqwStep H)^[k] y)) := heq ▸ Finset.mem_coe.mp hm0
                simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem; linarith⟩)
            omega
    let N := Fintype.card V; obtain ⟨b, hb, _, hmaxN, hcardN⟩ := hiter N
    rw [show Fintype.card V - 1 - N = 0 by omega, Nat.le_zero, Finset.card_eq_zero] at hcardN
    have hstrict_min : b * minRatio H y < minRatio H ((zqwStep H)^[N] y) :=
      (Finset.lt_inf'_iff _).mpr fun i _ ↦ by
        have hni : i ∉ badSet H (b * minRatio H y) ((zqwStep H)^[N] y) := by simp [hcardN]
        simpa [badSet] using hni
    have hmpos := maxRatio_pos H (iterate_zqwStep_pos H hy N)
    exact ((mul_div_mul_left _ _ hb.ne').symm.trans_le
      (div_le_div_of_nonneg_left (mul_pos hb (minRatio_pos H hy)).le hmpos hmaxN)).trans_lt
      (div_lt_div_of_pos_right hstrict_min hmpos)
private lemma continuousAt_iterate_zqwStep (H : Hypergraph V) (n : ℕ) {y : V → ℝ}
    (hy : y ∈ posOrthant V) : ContinuousAt ((zqwStep H)^[n]) y := by
  have hstep : ∀ {z : V → ℝ}, z ∈ posOrthant V → ContinuousAt (zqwStep H) z := fun {z} hz ↦ by
    have hx_pos := contract_shiftedAdjacencyTensor_mem_posOrthant H hz
    have hw : ContinuousAt
        (fun v ↦ rpowVec (1 / (lcmOrder H : ℝ)) (contract (shiftedAdjacencyTensor H) v)) z :=
      continuousAt_pi.mpr fun i ↦ ((continuous_apply i).comp
        (continuous_contract (shiftedAdjacencyTensor H))).continuousAt.rpow
        continuousAt_const (Or.inl (mem_posOrthant.mp hx_pos i).ne')
    have hsum : Continuous (fun v : V → ℝ ↦ ∑ i : V, |v i| ^ (lcmOrder H + 1)) := by fun_prop
    exact (continuousAt_const.div
      ((hsum.rpow continuous_const fun _ ↦ Or.inr (by positivity)).continuousAt.comp hw)
      (lpNorm_pos_of_mem_posOrthant _ (rpowVec_mem_posOrthant _ hx_pos)).ne').smul hw
  exact Nat.rec continuousAt_id (fun n ih ↦ by
    rw [Function.iterate_succ']; exact ContinuousAt.comp (hstep (iterate_zqwStep_pos H hy n)) ih) n

/-- Global iterate convergence of the ZQW algorithm: starting from any strictly positive initial
vector `y₀ ∈ posOrthant V`, `zqwY H y₀ t` converges to `hec H` as `t → ∞`. -/
theorem tendsto_zqwY_hec {H : Hypergraph V} (hV : V(H) = Set.univ)
    (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) (hConn : H.IsConnected) {y₀ : V → ℝ} (hy₀ : y₀ ∈ posOrthant V) :
    Tendsto (zqwY H y₀) atTop (nhds (hec H)) := by
  let seq : ℕ → V → ℝ := fun k ↦ zqwY H y₀ (k + 1); let r : ℕ → ℝ := fun k ↦ hilbertRatio H (seq k)
  have hseq_pos : ∀ k, seq k ∈ posOrthant V := fun k ↦ zqwY_mem_posOrthant H hy₀ (k + 1)
  have hseq_sph : ∀ k, seq k ∈ unitSphereNonneg (lcmOrder H + 1) V :=
    fun k ↦ zqwY_succ_mem_unitSphereNonneg H hy₀ k
  have hr_le1 : ∀ k, r k ≤ 1 := fun k ↦
    (div_le_one (maxRatio_pos H (hseq_pos k))).mpr (minRatio_le_maxRatio H (seq k))
  have hr_mono : Monotone r := monotone_nat_of_le_succ fun k ↦
    (hilbertRatio_le_and_lt_iterate hV h2 hConn (hseq_pos k)).1
  let rStar := ⨆ k, r k
  have hr_lim : Tendsto r atTop (nhds rStar) :=
    tendsto_atTop_ciSup hr_mono ⟨1, by rintro _ ⟨k, rfl⟩; exact hr_le1 k⟩
  obtain ⟨yStar, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_unitSphereNonneg (Nat.le_add_left 1 _) V).tendsto_subseq hseq_sph
  have hyStar_pos : yStar ∈ posOrthant V := mem_posOrthant.mpr fun i ↦ by
    have hu_pos := mem_posOrthant.mp (hec_mem_posOrthant H) i
    have hr0_pos : 0 < r 0 := div_pos (minRatio_pos H (hseq_pos 0)) (maxRatio_pos H (hseq_pos 0))
    refine (mul_pos hr0_pos hu_pos).trans_le
      (ge_of_tendsto' ((tendsto_pi_nhds.mp hφ_lim) i) fun m ↦ (le_div_iff₀ hu_pos).mp ?_)
    exact ((le_mul_of_one_le_right hr0_pos.le
      (minRatio_le_one_and_one_le_maxRatio H (hseq_sph (φ m))).2).trans
      ((le_div_iff₀ (maxRatio_pos H (hseq_pos (φ m)))).mp (hr_mono (Nat.zero_le _)))).trans
      (Finset.inf'_le _ (Finset.mem_univ i))
  have hcont_r : ∀ {z : V → ℝ}, z ∈ posOrthant V → ContinuousAt (hilbertRatio H) z := fun hz ↦
    (Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
      ((continuous_apply i : Continuous fun x : V → ℝ ↦ x i)).div_const (hec H i)).continuousAt.div
      (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
        ((continuous_apply i : Continuous fun x : V → ℝ ↦ x i)).div_const
          (hec H i)).continuousAt (maxRatio_pos H hz).ne'
  have hrStar_eq : hilbertRatio H yStar = rStar :=
    tendsto_nhds_unique ((hcont_r hyStar_pos).tendsto.comp hφ_lim)
      (hr_lim.comp hφ_mono.tendsto_atTop)
  let N := Fintype.card V
  have hzqw_add : ∀ t n, zqwY H y₀ (t + n) = (zqwStep H)^[n] (zqwY H y₀ t) := fun t ↦
    Nat.rec (by simp) fun n ih ↦ by rw [Nat.add_succ, zqwY_succ, ih, Function.iterate_succ_apply']
  have hrN_lim2 : Tendsto (fun m ↦ r (φ m + N)) atTop
      (nhds (hilbertRatio H ((zqwStep H)^[N] yStar))) := by
    have hshift : ∀ m, r (φ m + N) = hilbertRatio H ((zqwStep H)^[N] (seq (φ m))) := fun m ↦ by
      change hilbertRatio H (zqwY H y₀ ((φ m + N) + 1)) = _
      rw [show (φ m + N) + 1 = (φ m + 1) + N by omega, hzqw_add]
    simp_rw [hshift]; exact (((hcont_r (iterate_zqwStep_pos H hyStar_pos N)).comp
      (continuousAt_iterate_zqwStep H N hyStar_pos)).tendsto).comp hφ_lim
  have hrN_eq : hilbertRatio H ((zqwStep H)^[N] yStar) = hilbertRatio H yStar :=
    (tendsto_nhds_unique hrN_lim2 (hr_lim.comp
      (tendsto_atTop_mono (fun m ↦ Nat.le_add_right (φ m) N) hφ_mono.tendsto_atTop))).trans
      hrStar_eq.symm
  have hrStar_one : rStar = 1 := by
    by_contra hne1; exact ((hilbertRatio_le_and_lt_iterate hV h2 hConn hyStar_pos).2
      (hrStar_eq.trans_lt (lt_of_le_of_ne (ciSup_le hr_le1) hne1))).ne hrN_eq.symm
  rw [hrStar_one] at hr_lim
  have hmin_lim : Tendsto (fun k ↦ minRatio H (seq k)) atTop (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hr_lim tendsto_const_nhds
      (fun k ↦ div_le_self (minRatio_pos H (hseq_pos k)).le
        (minRatio_le_one_and_one_le_maxRatio H (hseq_sph k)).2)
      (fun k ↦ (minRatio_le_one_and_one_le_maxRatio H (hseq_sph k)).1)
  have hmax_lim : Tendsto (fun k ↦ maxRatio H (seq k)) atTop (nhds 1) := by
    have hmax_eq : ∀ k, maxRatio H (seq k) = minRatio H (seq k) / r k := fun k ↦
      (div_div_cancel₀ (minRatio_pos H (hseq_pos k)).ne').symm
    simp_rw [hmax_eq]; have hdiv := hmin_lim.div hr_lim one_ne_zero; rwa [div_one] at hdiv
  refine (tendsto_add_atTop_iff_nat 1).mp (tendsto_pi_nhds.mpr fun i ↦ ?_)
  have hu_pos := mem_posOrthant.mp (hec_mem_posOrthant H) i
  have hlo_lim := hmin_lim.mul_const (hec H i); rw [one_mul] at hlo_lim
  have hhi_lim := hmax_lim.mul_const (hec H i); rw [one_mul] at hhi_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim hhi_lim
    (fun k ↦ (le_div_iff₀ hu_pos).mp (Finset.inf'_le _ (Finset.mem_univ i)))
    (fun k ↦ (div_le_iff₀ hu_pos).mp
      (Finset.le_sup' (fun j ↦ seq k j / hec H j) (Finset.mem_univ i)))
private lemma tendsto_rayleighQuot_zqwY {H : Hypergraph V} (hV : V(H) = Set.univ)
    (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) (hConn : H.IsConnected) {y₀ : V → ℝ} (hy₀ : y₀ ∈ posOrthant V) :
    Tendsto (fun t : ℕ ↦ fun i : V ↦ zqwX H y₀ t i / (zqwY H y₀ t i) ^ lcmOrder H) atTop
      (nhds fun _ : V ↦ (adjacencyTensor H).spectralRadius + 1) := by
  rw [tendsto_pi_nhds]; intro i; have hy_lim := tendsto_zqwY_hec hV h2 hConn hy₀
  have hnum : Tendsto (fun t ↦ zqwX H y₀ t i) atTop
      (nhds (contract (shiftedAdjacencyTensor H) (hec H) i)) := by
    simp_rw [zqwX_apply]; exact (((continuous_apply i).comp
      (continuous_contract (shiftedAdjacencyTensor H))).continuousAt).tendsto.comp hy_lim
  have hpow_ne := (pow_pos (mem_posOrthant.mp (hec_mem_posOrthant H) i) (lcmOrder H)).ne'
  have hcon := congrFun
    ((isEigenvector_iff _ _ _).mp (isEigenvector_shiftedAdjacencyTensor_hec hV h2 hConn)).2 i
  simp only [Nat.add_sub_cancel, Pi.smul_apply, powVec_apply, smul_eq_mul] at hcon
  rw [show (adjacencyTensor H).spectralRadius + 1 =
    contract (shiftedAdjacencyTensor H) (hec H) i / (hec H i) ^ lcmOrder H by
      rw [hcon, mul_div_cancel_right₀ _ hpow_ne]]
  exact hnum.div (((tendsto_pi_nhds.mp hy_lim) i).pow _) hpow_ne

/-- Global convergence of the shifted lower Rayleigh bound: `zqwLowerBound H y₀ t - 1` converges to
`(adjacencyTensor H).spectralRadius` as `t → ∞`. -/
theorem tendsto_zqwLowerBound_sub_one {H : Hypergraph V} (hV : V(H) = Set.univ)
    (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) (hConn : H.IsConnected) {y₀ : V → ℝ} (hy₀ : y₀ ∈ posOrthant V) :
    Tendsto (fun t ↦ zqwLowerBound H y₀ t - 1) atTop (nhds (adjacencyTensor H).spectralRadius) := by
  have hlim := (Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
    continuous_apply i).continuousAt.tendsto.comp (tendsto_rayleighQuot_zqwY hV h2 hConn hy₀)
  rw [Finset.inf'_const] at hlim; have hsub := hlim.sub_const 1; rwa [add_sub_cancel_right] at hsub

/-- Global convergence of the shifted upper Rayleigh bound: `zqwUpperBound H y₀ t - 1` converges to
`(adjacencyTensor H).spectralRadius` as `t → ∞`. -/
theorem tendsto_zqwUpperBound_sub_one {H : Hypergraph V} (hV : V(H) = Set.univ)
    (h2 : ∀ f ∈ E(H), 2 ≤ f.ncard) (hConn : H.IsConnected) {y₀ : V → ℝ} (hy₀ : y₀ ∈ posOrthant V) :
    Tendsto (fun t ↦ zqwUpperBound H y₀ t - 1) atTop (nhds (adjacencyTensor H).spectralRadius) := by
  have hlim := (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
    continuous_apply i).continuousAt.tendsto.comp (tendsto_rayleighQuot_zqwY hV h2 hConn hy₀)
  rw [Finset.sup'_const] at hlim; have hsub := hlim.sub_const 1; rwa [add_sub_cancel_right] at hsub
end GlobalConvergence

end Papers.arxiv_2604_19466
