module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Molodtsov, Alexander Miasnikov,
   Aleksandr Beznosikov, "Hierarchical Mixture-of-Experts with Two-Stage Optimization",
   arXiv:2605.08292 (v1), https://arxiv.org/abs/2605.08292v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08292.Defs

/-!
# Hierarchical Mixture-of-Experts Layers, Regularizers, and Factorization

Sparse and grouped Mixture-of-Experts forward computation, GShard auxiliary load-balancing loss,
post-Top-`K` sparsified routing weights, inter- and intra-group quadratic regularizers, and
hierarchical routing probability factorization with squared `ℓ₂` concentration decomposition.

## Main declarations

* `Papers.arxiv_2605_08292.sparseMoE`, `Papers.arxiv_2605_08292.groupedMoE`,
  `Papers.arxiv_2605_08292.residualMoEUpdate`: flat and grouped Top-`K` sparse MoE layers and
  residual stream update on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2605_08292.batchDispatchFraction`, `Papers.arxiv_2605_08292.batchMeanProb`,
  `Papers.arxiv_2605_08292.gshardLoadLoss`: GShard auxiliary load-balancing loss and batch
  dispatch/probability histograms.
* `Papers.arxiv_2605_08292.postTopKWeights`, `Papers.arxiv_2605_08292.interGroupReg`,
  `Papers.arxiv_2605_08292.intraGroupReg`, `Papers.arxiv_2605_08292.hiMoEObjective`:
  sparsified post-Top-`K` routing weights, inter-group and intra-group regularizers, and combined
  `Hi-MoE` objective.
* `Papers.arxiv_2605_08292.inducedGroupMass`, `Papers.arxiv_2605_08292.inducedGroupDist`,
  `Papers.arxiv_2605_08292.batchGroupLoad`,
  `Papers.arxiv_2605_08292.hierarchical_group_mass_eq`,
  `Papers.arxiv_2605_08292.hierarchical_l2_sq_eq`,
  `Papers.arxiv_2605_08292.conditionalGroupProb`: hierarchical routing factorization and squared
  `ℓ₂` concentration decomposition.

## Source correspondence

* `arXiv:2605.08292v1` (`main_arxiv.tex` Sections 2--3): `\label{eq:standard_moe}`, and grouped
  MoE /
  residual equations (`main_arxiv.tex:254-318`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_08292

open scoped BigOperators

private theorem norm_toLp_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ ^ 2 = ∑ i : ι, v i ^ 2 := by
  simpa using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)

/-! ### Sparse MoE, grouped MoE, GShard loss, and `Hi-MoE` regularizers -/

/-- Standard flat Top-`K` sparse MoE output `∑_{i ∈ TopK(π(x))} π_i(x) f_i(x)` on `ℝ^d`. -/
noncomputable def sparseMoE {d N : ℕ}
    (experts : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (π : EuclideanSpace ℝ (Fin d) → Fin N → ℝ) (K : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin N, (if i ∈ topKSet (π x) K then π x i else 0) • experts i x

theorem sparseMoE_def {d N : ℕ}
    (experts : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (π : EuclideanSpace ℝ (Fin d) → Fin N → ℝ) (K : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    sparseMoE experts π K x =
      ∑ i : Fin N, (if i ∈ topKSet (π x) K then π x i else 0) • experts i x := by
  rfl

/-- Grouped Top-`K_m` sparse MoE output
`∑_{m=1}^M ∑_{i ∈ 𝒢_m} (p_i(x) 𝕀{i ∈ Top-K_m(p_{𝒢_m}(x))}) f_i(x)`. -/
noncomputable def groupedMoE {d M N : ℕ}
    (P : ExpertGroupPartition M N)
    (experts : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → Fin N → ℝ) (K : Fin M → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ m : Fin M, ∑ i ∈ P.groups m,
    (if i ∈ groupTopKSet (p x) (P.groups m) (K m) then p x i else 0) • experts i x

theorem groupedMoE_def {d M N : ℕ}
    (P : ExpertGroupPartition M N)
    (experts : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → Fin N → ℝ) (K : Fin M → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    groupedMoE P experts p K x =
      ∑ m : Fin M, ∑ i ∈ P.groups m,
        (if i ∈ groupTopKSet (p x) (P.groups m) (K m) then p x i else 0) • experts i x := by
  rfl

/-- Residual stream MoE block update `x⁺ = x + MoE(x)` on `ℝ^d`. -/
def residualMoEUpdate {d : ℕ}
    (moe : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + moe x

theorem residualMoEUpdate_def {d : ℕ}
    (moe : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    residualMoEUpdate moe x = x + moe x := by
  rfl

@[simp]
theorem residualMoEUpdate_apply {d : ℕ}
    (moe : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    residualMoEUpdate moe x j = x j + moe x j := by
  rfl

/-- Fraction `h_i = B⁻¹ ∑_{b=1}^B 𝕀{i ∈ TopK(π(x_b))}` of batch tokens dispatched to expert `i`. -/
noncomputable def batchDispatchFraction {X : Type*} {B N : ℕ}
    (π : X → Fin N → ℝ) (K : ℕ) (batch : Fin B → X) (i : Fin N) : ℝ :=
  (∑ b : Fin B, if i ∈ topKSet (π (batch b)) K then (1 : ℝ) else 0) / B

theorem batchDispatchFraction_def {X : Type*} {B N : ℕ}
    (π : X → Fin N → ℝ) (K : ℕ) (batch : Fin B → X) (i : Fin N) :
    batchDispatchFraction π K batch i =
      (∑ b : Fin B, if i ∈ topKSet (π (batch b)) K then (1 : ℝ) else 0) / B := by
  rfl

/-- Mean routing probability `P_i = B⁻¹ ∑_{b=1}^B π_i(x_b)` for expert `i` on a batch. -/
noncomputable def batchMeanProb {X : Type*} {B N : ℕ}
    (π : X → Fin N → ℝ) (batch : Fin B → X) (i : Fin N) : ℝ :=
  (∑ b : Fin B, π (batch b) i) / B

theorem batchMeanProb_def {X : Type*} {B N : ℕ}
    (π : X → Fin N → ℝ) (batch : Fin B → X) (i : Fin N) :
    batchMeanProb π batch i = (∑ b : Fin B, π (batch b) i) / B := by
  rfl

/-- GShard auxiliary load-balancing loss `α · N · ∑_{i=1}^N h_i · P_i`. -/
noncomputable def gshardLoadLoss {X : Type*} {B N : ℕ}
    (α : ℝ) (π : X → Fin N → ℝ) (K : ℕ) (batch : Fin B → X) : ℝ :=
  α * (N : ℝ) * ∑ i : Fin N, batchDispatchFraction π K batch i * batchMeanProb π batch i

theorem gshardLoadLoss_def {X : Type*} {B N : ℕ}
    (α : ℝ) (π : X → Fin N → ℝ) (K : ℕ) (batch : Fin B → X) :
    gshardLoadLoss α π K batch =
      α * (N : ℝ) * ∑ i : Fin N, batchDispatchFraction π K batch i * batchMeanProb π batch i := by
  rfl

/-- Nonnegativity of `gshardLoadLoss` for nonnegative coefficient `α` and nonnegative routing
weights `π`. -/
theorem gshardLoadLoss_nonneg {X : Type*} {B N : ℕ}
    {α : ℝ} (hα : 0 ≤ α) {π : X → Fin N → ℝ} (hπ : ∀ x i, 0 ≤ π x i)
    (K : ℕ) (batch : Fin B → X) :
    0 ≤ gshardLoadLoss α π K batch := by
  rw [gshardLoadLoss_def]
  refine mul_nonneg (mul_nonneg hα (Nat.cast_nonneg N)) (Finset.sum_nonneg fun i _ ↦ ?_)
  refine mul_nonneg ?_ ?_
  · rw [batchDispatchFraction_def]
    refine div_nonneg (Finset.sum_nonneg fun b _ ↦ ?_) (Nat.cast_nonneg B)
    split_ifs <;> norm_num
  · rw [batchMeanProb_def]
    exact div_nonneg (Finset.sum_nonneg fun b _ ↦ hπ (batch b) i) (Nat.cast_nonneg B)

/-- Sparsified post-selection routing vector `π̃(x)` obtained by applying the group-local
Top-`K_m` indicator mask within each group `𝒢_m` and zeroing non-selected entries. -/
noncomputable def postTopKWeights {M N : ℕ}
    (P : ExpertGroupPartition M N) (K : Fin M → ℕ) (p : Fin N → ℝ) : Fin N → ℝ :=
  fun e ↦ ∑ m : Fin M,
    if e ∈ groupTopKSet p (P.groups m) (K m) then p e else 0

theorem postTopKWeights_def {M N : ℕ}
    (P : ExpertGroupPartition M N) (K : Fin M → ℕ) (p : Fin N → ℝ) :
    postTopKWeights P K p =
      fun e ↦ ∑ m : Fin M, if e ∈ groupTopKSet p (P.groups m) (K m) then p e else 0 := by
  rfl

/-- Within group `𝒢_m`, `postTopKWeights P K p e` equals `p e` if `e` is selected in `𝒢_m` and
`0` otherwise. -/
theorem postTopKWeights_of_mem_group {M N : ℕ}
    (P : ExpertGroupPartition M N) (K : Fin M → ℕ) (p : Fin N → ℝ)
    {m : Fin M} {e : Fin N} (he : e ∈ P.groups m) :
    postTopKWeights P K p e =
      if e ∈ groupTopKSet p (P.groups m) (K m) then p e else 0 := by
  rw [postTopKWeights_def]
  dsimp only
  rw [Finset.sum_eq_single m]
  · intro m' _ hm'
    have hdisj : Disjoint (P.groups m) (P.groups m') :=
      P.pairwiseDisjoint (Set.mem_univ m) (Set.mem_univ m') hm'.symm
    have hnotG : e ∉ P.groups m' := Finset.disjoint_left.mp hdisj he
    have hnotTop : e ∉ groupTopKSet p (P.groups m') (K m') := fun hmem ↦
      hnotG (groupTopKSet_subset p (P.groups m') (K m') hmem)
    simp [hnotTop]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

/-- Nonnegativity of `p` is preserved by `postTopKWeights`. -/
theorem postTopKWeights_nonneg {M N : ℕ}
    (P : ExpertGroupPartition M N) (K : Fin M → ℕ) {p : Fin N → ℝ}
    (hp : ∀ e : Fin N, 0 ≤ p e) (e : Fin N) :
    0 ≤ postTopKWeights P K p e := by
  rw [postTopKWeights_def]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  split_ifs
  · exact hp e
  · exact le_rfl

/-- For entrywise nonnegative `p`, `postTopKWeights P K p e` is bounded above by `p e`. -/
theorem postTopKWeights_le_of_nonneg {M N : ℕ}
    (P : ExpertGroupPartition M N) (K : Fin M → ℕ) {p : Fin N → ℝ}
    (hp : ∀ e : Fin N, 0 ≤ p e) (e : Fin N) :
    postTopKWeights P K p e ≤ p e := by
  have heUniv : e ∈ Finset.univ.biUnion P.groups := by
    rw [P.biUnion_eq_univ]
    exact Finset.mem_univ e
  rcases Finset.mem_biUnion.mp heUniv with ⟨m, _, hem⟩
  rw [postTopKWeights_of_mem_group P K p hem]
  split_ifs
  · exact le_rfl
  · exact hp e

/-- Grouped MoE computation equals the `postTopKWeights`-weighted sum of expert outputs. -/
theorem groupedMoE_eq_sum_postTopKWeights {d M N : ℕ}
    (P : ExpertGroupPartition M N)
    (experts : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → Fin N → ℝ) (K : Fin M → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    groupedMoE P experts p K x =
      ∑ e : Fin N, postTopKWeights P K (p x) e • experts e x := by
  rw [groupedMoE_def, ← P.sum_groups]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun e he ↦ ?_
  rw [postTopKWeights_of_mem_group P K (p x) he]

/-- Inter-group regularizer `ℛ_inter(x) = lamInter · ‖π̃(x)‖₂²`. -/
noncomputable def interGroupReg {N : ℕ} (lamInter : ℝ) (πTilde : Fin N → ℝ) : ℝ :=
  lamInter * ‖(WithLp.toLp 2 πTilde : EuclideanSpace ℝ (Fin N))‖ ^ 2

theorem interGroupReg_def {N : ℕ} (lamInter : ℝ) (πTilde : Fin N → ℝ) :
    interGroupReg lamInter πTilde =
      lamInter * ‖(WithLp.toLp 2 πTilde : EuclideanSpace ℝ (Fin N))‖ ^ 2 := by
  rfl

@[simp]
theorem interGroupReg_eq_mul_sum_sq {N : ℕ} (lamInter : ℝ) (πTilde : Fin N → ℝ) :
    interGroupReg lamInter πTilde = lamInter * ∑ e : Fin N, πTilde e ^ 2 := by
  rw [interGroupReg_def, norm_toLp_sq]

/-- Intra-group anti-concentration regularizer `ℛ_intra(x) = -lamIntra · ‖π(x)‖₂²`. -/
noncomputable def intraGroupReg {N : ℕ} (lamIntra : ℝ) (π : Fin N → ℝ) : ℝ :=
  -lamIntra * ‖(WithLp.toLp 2 π : EuclideanSpace ℝ (Fin N))‖ ^ 2

theorem intraGroupReg_def {N : ℕ} (lamIntra : ℝ) (π : Fin N → ℝ) :
    intraGroupReg lamIntra π =
      -lamIntra * ‖(WithLp.toLp 2 π : EuclideanSpace ℝ (Fin N))‖ ^ 2 := by
  rfl

@[simp]
theorem intraGroupReg_eq_neg_mul_sum_sq {N : ℕ} (lamIntra : ℝ) (π : Fin N → ℝ) :
    intraGroupReg lamIntra π = -lamIntra * ∑ e : Fin N, π e ^ 2 := by
  rw [intraGroupReg_def, norm_toLp_sq]

/-- Combined `Hi-MoE` training objective `ℒ = ℒ_task + ℒ_load + ℛ_intra + ℛ_inter`. -/
def hiMoEObjective (lossTask lossLoad regIntra regInter : ℝ) : ℝ :=
  lossTask + lossLoad + regIntra + regInter

theorem hiMoEObjective_def (lossTask lossLoad regIntra regInter : ℝ) :
    hiMoEObjective lossTask lossLoad regIntra regInter =
      lossTask + lossLoad + regIntra + regInter := by
  rfl

/-! ### Hierarchical routing factorization and `ℓ₂` decomposition -/

/-- Induced group mass `p(g | x) = ∑_{e ∈ 𝒢_g} p(e | x)` aggregating expert weights within each
group `𝒢_g`. -/
def inducedGroupMass {M N : ℕ} (P : ExpertGroupPartition M N) (p : Fin N → ℝ) : Fin M → ℝ :=
  fun g ↦ ∑ e ∈ P.groups g, p e

theorem inducedGroupMass_def {M N : ℕ} (P : ExpertGroupPartition M N) (p : Fin N → ℝ) :
    inducedGroupMass P p = fun g ↦ ∑ e ∈ P.groups g, p e := by
  rfl

@[simp]
theorem inducedGroupMass_apply {M N : ℕ} (P : ExpertGroupPartition M N)
    (p : Fin N → ℝ) (g : Fin M) :
    inducedGroupMass P p g = ∑ e ∈ P.groups g, p e := by
  rfl

/-- Sum of `inducedGroupMass P p` across all `M` groups equals the global sum of `p`. -/
theorem sum_inducedGroupMass {M N : ℕ} (P : ExpertGroupPartition M N) (p : Fin N → ℝ) :
    ∑ g : Fin M, inducedGroupMass P p g = ∑ e : Fin N, p e :=
  P.sum_groups p

/-- Induced group probability distribution in `Convexity.StdSimplex ℝ (Fin M)` from an expert
routing distribution in `Convexity.StdSimplex ℝ (Fin N)`. -/
noncomputable def inducedGroupDist {M N : ℕ} (P : ExpertGroupPartition M N)
    (p : Convexity.StdSimplex ℝ (Fin N)) : Convexity.StdSimplex ℝ (Fin M) :=
  mkStdSimplex (inducedGroupMass P ⇑p.weights)
    (fun g ↦ by
      rw [inducedGroupMass_apply]
      exact Finset.sum_nonneg fun e _ ↦ p.weights_nonneg e)
    (by rw [sum_inducedGroupMass, p.total_of_fintype])

@[simp]
theorem weights_inducedGroupDist_apply {M N : ℕ} (P : ExpertGroupPartition M N)
    (p : Convexity.StdSimplex ℝ (Fin N)) (g : Fin M) :
    (inducedGroupDist P p).weights g = ∑ e ∈ P.groups g, p.weights e := by
  unfold inducedGroupDist
  rw [weights_mkStdSimplex_apply, inducedGroupMass_apply]

/-- Soft group load `L_g = ∑_{b=1}^B p(g | x_b)` aggregated across a batch of `B` tokens. -/
def batchGroupLoad {X : Type*} {B M N : ℕ}
    (P : ExpertGroupPartition M N) (p : X → Fin N → ℝ) (batch : Fin B → X) : Fin M → ℝ :=
  fun g ↦ ∑ b : Fin B, inducedGroupMass P (p (batch b)) g

theorem batchGroupLoad_def {X : Type*} {B M N : ℕ}
    (P : ExpertGroupPartition M N) (p : X → Fin N → ℝ) (batch : Fin B → X) :
    batchGroupLoad P p batch = fun g ↦ ∑ b : Fin B, inducedGroupMass P (p (batch b)) g := by
  rfl

@[simp]
theorem batchGroupLoad_apply {X : Type*} {B M N : ℕ}
    (P : ExpertGroupPartition M N) (p : X → Fin N → ℝ) (batch : Fin B → X) (g : Fin M) :
    batchGroupLoad P p batch g = ∑ b : Fin B, ∑ e ∈ P.groups g, p (batch b) e := by
  simp [batchGroupLoad_def]

/-- If a global expert distribution `p` factorizes hierarchically as `p(e) = p_G(g) · p_cond(e | g)`
for `e ∈ 𝒢_g` with normalized within-group conditionals `∑_{e ∈ 𝒢_g} p_cond(e | g) = 1`, then
`p_G` equals `inducedGroupMass P p`. -/
theorem hierarchical_group_mass_eq {M N : ℕ} (P : ExpertGroupPartition M N)
    {p : Fin N → ℝ} {pG : Fin M → ℝ} {pCond : Fin M → Fin N → ℝ}
    (hfac : ∀ g : Fin M, ∀ e ∈ P.groups g, p e = pG g * pCond g e)
    (hcond : ∀ g : Fin M, ∑ e ∈ P.groups g, pCond g e = 1) :
    inducedGroupMass P p = pG := by
  ext g
  calc
    inducedGroupMass P p g = ∑ e ∈ P.groups g, pG g * pCond g e :=
      Finset.sum_congr rfl fun e he ↦ hfac g e he
    _ = pG g * ∑ e ∈ P.groups g, pCond g e := (Finset.mul_sum _ _ _).symm
    _ = pG g := by rw [hcond g, mul_one]

/-- Squared Euclidean `ℓ₂` concentration decomposition under hierarchical routing factorization:
`‖p‖₂² = ∑_{g=1}^M p_G(g)² · ∑_{e ∈ 𝒢_g} p_cond(e | g)²`. -/
theorem hierarchical_l2_sq_eq {M N : ℕ} (P : ExpertGroupPartition M N)
    {p : Fin N → ℝ} {pG : Fin M → ℝ} {pCond : Fin M → Fin N → ℝ}
    (hfac : ∀ g : Fin M, ∀ e ∈ P.groups g, p e = pG g * pCond g e) :
    ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Fin N))‖ ^ 2 =
      ∑ g : Fin M, pG g ^ 2 * ∑ e ∈ P.groups g, pCond g e ^ 2 := by
  rw [norm_toLp_sq, ← P.sum_groups]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  calc
    ∑ e ∈ P.groups g, p e ^ 2 = ∑ e ∈ P.groups g, (pG g ^ 2 * pCond g e ^ 2) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [hfac g e he, mul_pow]
    _ = pG g ^ 2 * ∑ e ∈ P.groups g, pCond g e ^ 2 := (Finset.mul_sum _ _ _).symm

/-- Canonical within-group conditional routing distribution `p(e | x, g)` associated with `p`:
equals `p_e / p(g)` when `e ∈ 𝒢_g` and `p(g) ≠ 0`, uniform `|𝒢_g|⁻¹` on `𝒢_g` when `p(g) = 0`,
and `0` outside `𝒢_g`. -/
noncomputable def conditionalGroupProb {M N : ℕ} (P : ExpertGroupPartition M N)
    (p : Fin N → ℝ) (g : Fin M) (e : Fin N) : ℝ :=
  if e ∈ P.groups g then
    if inducedGroupMass P p g = 0 then ((P.groups g).card : ℝ)⁻¹
    else p e / inducedGroupMass P p g
  else 0

theorem conditionalGroupProb_def {M N : ℕ} (P : ExpertGroupPartition M N)
    (p : Fin N → ℝ) (g : Fin M) (e : Fin N) :
    conditionalGroupProb P p g e =
      if e ∈ P.groups g then
        if inducedGroupMass P p g = 0 then ((P.groups g).card : ℝ)⁻¹
        else p e / inducedGroupMass P p g
      else 0 := by
  rfl

/-- Every nonnegative routing vector `p` canonically satisfies the hierarchical product rule
`p(e) = inducedGroupMass P p g · conditionalGroupProb P p g e` for `e ∈ 𝒢_g` with normalized
nonnegative within-group conditionals summing to `1`. -/
theorem conditionalGroupProb_spec {M N : ℕ} (P : ExpertGroupPartition M N)
    {p : Fin N → ℝ} (hp : ∀ e : Fin N, 0 ≤ p e) (g : Fin M) :
    (∀ e : Fin N, 0 ≤ conditionalGroupProb P p g e) ∧
      (∑ e ∈ P.groups g, conditionalGroupProb P p g e = 1) ∧
      (∀ e ∈ P.groups g, p e = inducedGroupMass P p g * conditionalGroupProb P p g e) := by
  have hcard_pos : (0 : ℝ) < (P.groups g).card :=
    Nat.cast_pos.mpr (P.groups_nonempty g).card_pos
  refine ⟨?_, ?_, ?_⟩
  · intro e
    rw [conditionalGroupProb_def]
    split_ifs with he hz
    · exact inv_nonneg.mpr hcard_pos.le
    · exact div_nonneg (hp e) (Finset.sum_nonneg fun j _ ↦ hp j)
    · exact le_rfl
  · by_cases hz : inducedGroupMass P p g = 0
    · calc
        ∑ e ∈ P.groups g, conditionalGroupProb P p g e
            = ∑ _e ∈ P.groups g, ((P.groups g).card : ℝ)⁻¹ := by
              refine Finset.sum_congr rfl fun e he ↦ ?_
              simp only [conditionalGroupProb_def, he, hz, ↓reduceIte]
        _ = 1 := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
    · calc
        ∑ e ∈ P.groups g, conditionalGroupProb P p g e
            = ∑ e ∈ P.groups g, p e / inducedGroupMass P p g := by
              refine Finset.sum_congr rfl fun e he ↦ ?_
              simp only [conditionalGroupProb_def, he, hz, ↓reduceIte]
        _ = (∑ e ∈ P.groups g, p e) / inducedGroupMass P p g := (Finset.sum_div _ _ _).symm
        _ = 1 := by
              rw [← inducedGroupMass_apply]
              exact div_self hz
  · intro e he
    by_cases hz : inducedGroupMass P p g = 0
    · have hsum0 : ∑ j ∈ P.groups g, p j = 0 := by simpa [inducedGroupMass_apply] using hz
      have hpe : p e = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hp j).mp hsum0 e he
      simp only [conditionalGroupProb_def, he, hz, ↓reduceIte, zero_mul, hpe]
    · simp only [conditionalGroupProb_def, he, hz, ↓reduceIte]
      exact (mul_div_cancel₀ _ hz).symm

end Papers.arxiv_2605_08292
