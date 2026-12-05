module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Hu, Chao Sun, Chen Bo, Jianzheng Wang,
   Zheming Wang, "Random Reshuffling-Based Distributed Nash Equilibrium Seeking",
   arXiv:2604.02858 (v2), https://arxiv.org/abs/2604.02858v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02858.NetworkMatrix
public import Papers.arxiv_2604_02858.ProblemSetup

/-!
# Partial-Information RR Dynamics, Local Domains, and Inner-Loop Boundedness

Formalizes Algorithm 1 (partial-decision-information random reshuffling), compact disagreement
dynamics, local domains $\Omega_R$, $\mathcal{C}_R$, $\mathcal{D}_{R,Y}$, stepsize threshold
$\bar{\alpha}_Y$, and uniform inner-loop boundedness (Lemma 1) for `arXiv:2604.02858v2` under
standard Lean axioms (`autosam1.tex`, Sections 3.1–3.2 and Appendix A).
-/

public section

namespace Papers.arxiv_2604_02858

open Filter Set Topology
open scoped Matrix

/-! ### Kronecker Lifting, Estimate Slices, and Disagreement -/

section KroneckerDisagreement

/-- Kronecker lifting $\mathbf{1}_n \otimes x \in \mathbb{R}^{n \times n}$. -/
def onesKron {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n × Fin n) :=
  WithLp.toLp 2 (fun p : Fin n × Fin n ↦ x p.2)

theorem onesKron_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    onesKron x = WithLp.toLp 2 (fun p : Fin n × Fin n ↦ x p.2) := by rfl

@[simp, grind =]
theorem onesKron_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (p : Fin n × Fin n) :
    onesKron x p = x p.2 := by rfl

theorem norm_onesKron_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖onesKron x‖ ^ 2 = (n : ℝ) * ‖x‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, onesKron_apply, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]

theorem norm_onesKron {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖onesKron x‖ = Real.sqrt n * ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (onesKron x)), norm_onesKron_sq,
    Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg x)]

theorem onesKron_sub {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    onesKron x₁ - onesKron x₂ = onesKron (x₁ - x₂) := by ext p; simp [onesKron_apply]

theorem onesKron_add {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    onesKron x₁ + onesKron x₂ = onesKron (x₁ + x₂) := by ext p; simp [onesKron_apply]

theorem onesKron_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    c • onesKron x = onesKron (c • x) := by ext p; simp [onesKron_apply]

theorem continuous_onesKron {n : ℕ} : Continuous (@onesKron n) := by
  rw [show (@onesKron n) = fun x ↦ WithLp.toLp 2 (fun p : Fin n × Fin n ↦ x p.2) from
    funext onesKron_def]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin n ↦ ℝ)).comp
    (continuous_pi fun p ↦ PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) p.2)

/-- Player `i`'s local action-profile estimate slice $\mathbf{y}_i \in \mathbb{R}^n$. -/
def estSlice {n : ℕ} (y : EuclideanSpace ℝ (Fin n × Fin n)) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) := GameTheory.blockSlice y i

theorem estSlice_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n × Fin n)) (i : Fin n) :
    estSlice y i = GameTheory.blockSlice y i := by rfl

@[simp, grind =]
theorem estSlice_apply {n : ℕ} (y : EuclideanSpace ℝ (Fin n × Fin n)) (i j : Fin n) :
    estSlice y i j = y (i, j) := by exact GameTheory.blockSlice_apply y i j

@[simp, grind =]
theorem estSlice_onesKron {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    estSlice (onesKron x) i = x := by ext j; simp [estSlice_apply, onesKron_apply]

/-- Network disagreement vector $\bar{\mathbf{y}} = \mathbf{y} - \mathbf{1}_n \otimes x$. -/
def disagreement {n : ℕ} (y : EuclideanSpace ℝ (Fin n × Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n × Fin n) := y - onesKron x

theorem disagreement_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n × Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : disagreement y x = y - onesKron x := by rfl

@[simp, grind =]
theorem disagreement_apply {n : ℕ} (y : EuclideanSpace ℝ (Fin n × Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : Fin n × Fin n) :
    disagreement y x p = y p - x p.2 := by rfl

theorem disagreement_norm_sq_eq_sum {n : ℕ} (y : EuclideanSpace ℝ (Fin n × Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖disagreement y x‖ ^ 2 = ∑ i : Fin n, ‖estSlice y i - x‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, disagreement_apply, estSlice_apply, PiLp.sub_apply,
    Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]

/-- Local-estimate component pseudo-gradient $\widehat{G}_q(\mathbf{y})$. -/
def estPseudoGrad {n m : ℕ} (g : Fin n → Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (q : Fin n → Fin m) (y : EuclideanSpace ℝ (Fin n × Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ g i (q i) (estSlice y i))

theorem estPseudoGrad_def {n m : ℕ} (g : Fin n → Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (q : Fin n → Fin m) (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    estPseudoGrad g q y = WithLp.toLp 2 (fun i ↦ g i (q i) (estSlice y i)) := by rfl

@[simp, grind =]
theorem estPseudoGrad_apply {n m : ℕ} (g : Fin n → Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (q : Fin n → Fin m) (y : EuclideanSpace ℝ (Fin n × Fin n)) (i : Fin n) :
    estPseudoGrad g q y i = g i (q i) (estSlice y i) := by rfl

theorem estPseudoGrad_onesKron {n m : ℕ} (f : Fin n → Fin m → (Fin n → ℝ) → ℝ)
    (q : Fin n → Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    estPseudoGrad (partialGrad f) q (onesKron x) = compPseudoGrad f q x := by
  ext i; simp [estPseudoGrad_apply, compPseudoGrad_apply, estSlice_onesKron]

end KroneckerDisagreement

/-! ### Algorithm 1 Updates and Compact Dynamics -/

section Algorithm1Operators

variable {n m : ℕ}

section InnerOps

variable (A : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → Fin m → EuclideanSpace ℝ (Fin n) → ℝ)

section ActionStepDefs
variable (q : Fin n → Fin m) (α : ℝ) (x : EuclideanSpace ℝ (Fin n))
  (y : EuclideanSpace ℝ (Fin n × Fin n))

/-- Unprojected inner action update $x - \alpha \widehat{G}_q(\mathbf{y})$ of Algorithm 1. -/
def partialInfoActionStepUnproj : EuclideanSpace ℝ (Fin n) := x - α • estPseudoGrad g q y

theorem partialInfoActionStepUnproj_def :
    partialInfoActionStepUnproj g q α x y = x - α • estPseudoGrad g q y := by rfl

@[simp, grind =]
theorem partialInfoActionStepUnproj_apply (i : Fin n) :
    partialInfoActionStepUnproj g q α x y i = x i - α * g i (q i) (estSlice y i) := by rfl
end ActionStepDefs

section EstStepDefs
variable (w : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n × Fin n))

/-- Consensus-plus-pinning local estimate update of Algorithm 1. -/
def partialInfoEstStep : EuclideanSpace ℝ (Fin n × Fin n) :=
  WithLp.toLp 2 fun p : Fin n × Fin n ↦
    y p - w * ((∑ s : Fin n, A p.1 s * (y p - y (s, p.2))) + A p.1 p.2 * (y p - x p.2))

theorem partialInfoEstStep_def : partialInfoEstStep A w x y = WithLp.toLp 2 fun p : Fin n × Fin n ↦
    y p - w * ((∑ s : Fin n, A p.1 s * (y p - y (s, p.2))) + A p.1 p.2 * (y p - x p.2)) := by rfl

@[simp, grind =]
theorem partialInfoEstStep_apply (p : Fin n × Fin n) : partialInfoEstStep A w x y p =
    y p - w * ((∑ s : Fin n, A p.1 s * (y p - y (s, p.2))) + A p.1 p.2 * (y p - x p.2)) := by rfl

theorem partialInfoEstStep_eq_sub_networkMatrix :
    partialInfoEstStep A w x y =
      y - w • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp (disagreement y x)) := by
  ext ⟨i, j⟩
  rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, partialInfoEstStep_apply]
  change y (i, j) - w * ((∑ s : Fin n, A i s * (y (i, j) - y (s, j))) +
      A i j * (y (i, j) - x j)) =
    y (i, j) - w * (networkMatrix A *ᵥ WithLp.ofLp (disagreement y x)) (i, j)
  rw [networkMatrix_mulVec_apply]; simp only [disagreement_apply, sub_sub_sub_cancel_right]
end EstStepDefs

section InnerStepDefs
variable (q : Fin n → Fin m) (α w : ℝ)
  (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n × Fin n))

/-- Unprojected inner step of Algorithm 1 updating `(x, y)` simultaneously. -/
def partialInfoInnerStep : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n × Fin n) :=
  (partialInfoActionStepUnproj g q α state.1 state.2, partialInfoEstStep A w state.1 state.2)

theorem partialInfoInnerStep_def : partialInfoInnerStep A g q α w state =
    (partialInfoActionStepUnproj g q α state.1 state.2,
      partialInfoEstStep A w state.1 state.2) := by
  rfl

@[simp, grind =]
theorem partialInfoInnerStep_apply : partialInfoInnerStep A g q α w state =
    (partialInfoActionStepUnproj g q α state.1 state.2,
      partialInfoEstStep A w state.1 state.2) := by
  rfl
end InnerStepDefs

section FoldDefs
variable (π : Fin n → Equiv.Perm (Fin m)) (α w : ℝ)
  (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n × Fin n))

/-- Prefix of `r` unprojected inner steps within one epoch along permutations `π`. -/
def partialInfoInnerFold : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n × Fin n) :=
  Nat.rec state fun j st ↦
    if h : j < m then partialInfoInnerStep A g (fun i ↦ π i ⟨j, h⟩) α w st else st

theorem partialInfoInnerFold_def (r : ℕ) : partialInfoInnerFold A g π α w state r =
    @Nat.rec (fun _ ↦ EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n × Fin n)) state
      (fun j st ↦ if h : j < m then partialInfoInnerStep A g (fun i ↦ π i ⟨j, h⟩) α w st else st)
      r := by rfl

@[simp, grind =]
theorem partialInfoInnerFold_zero : partialInfoInnerFold A g π α w state 0 = state := by rfl

@[simp, grind =]
theorem partialInfoInnerFold_succ (r : ℕ) :
    partialInfoInnerFold A g π α w state (r + 1) =
      if h : r < m then
        partialInfoInnerStep A g (fun i ↦ π i ⟨r, h⟩) α w (partialInfoInnerFold A g π α w state r)
      else partialInfoInnerFold A g π α w state r := by rfl

theorem partialInfoInnerFold_m_eq_foldl : partialInfoInnerFold A g π α w state m =
    Fin.foldl m (fun st ℓ ↦ partialInfoInnerStep A g (fun i ↦ π i ℓ) α w st) state := by
  exact rec_fin_eq_foldl m (fun st ℓ ↦ partialInfoInnerStep A g (fun i ↦ π i ℓ) α w st) state
end FoldDefs

end InnerOps

section EpochIterates

variable (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Fin n → Set ℝ) (hne : ∀ i, (Ω i).Nonempty)
  (hcomp : ∀ i, IsCompact (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
  (g : Fin n → Fin m → EuclideanSpace ℝ (Fin n) → ℝ)

section EpochDefs
variable (π : Fin n → Equiv.Perm (Fin m)) (α w : ℝ)
  (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n × Fin n))

/-- One full epoch of Algorithm 1: `m` unprojected inner steps followed by action projection. -/
noncomputable def partialInfoEpoch : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n × Fin n) :=
  let res := Fin.foldl m (fun st ℓ ↦ partialInfoInnerStep A g (fun i ↦ π i ℓ) α w st) state
  (projJoint Ω hne hcomp hconv res.1, res.2)

theorem partialInfoEpoch_def : partialInfoEpoch A Ω hne hcomp hconv g π α w state =
    let res := Fin.foldl m (fun st ℓ ↦ partialInfoInnerStep A g (fun i ↦ π i ℓ) α w st) state
    (projJoint Ω hne hcomp hconv res.1, res.2) := by rfl

@[simp, grind =]
theorem partialInfoEpoch_apply : partialInfoEpoch A Ω hne hcomp hconv g π α w state =
    let res := Fin.foldl m (fun st ℓ ↦ partialInfoInnerStep A g (fun i ↦ π i ℓ) α w st) state
    (projJoint Ω hne hcomp hconv res.1, res.2) := by rfl
end EpochDefs

section IterDefs
variable (ξ : ℕ → Fin n → Equiv.Perm (Fin m)) (α w : ℕ → ℝ)
  (state₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n × Fin n))

/-- Outer-loop iterate sequence $(\mathbf{x}_k, \mathbf{y}_k)$ generated by Algorithm 1. -/
noncomputable def partialInfoIterates :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n × Fin n) :=
  Nat.rec state₀ fun k st ↦ partialInfoEpoch A Ω hne hcomp hconv g (ξ k) (α k) (w k) st

theorem partialInfoIterates_def : partialInfoIterates A Ω hne hcomp hconv g ξ α w state₀ =
    Nat.rec state₀ fun k st ↦ partialInfoEpoch A Ω hne hcomp hconv g (ξ k) (α k) (w k) st := by rfl

@[simp, grind =]
theorem partialInfoIterates_zero :
    partialInfoIterates A Ω hne hcomp hconv g ξ α w state₀ 0 = state₀ := by rfl

@[simp, grind =]
theorem partialInfoIterates_succ (k : ℕ) :
    partialInfoIterates A Ω hne hcomp hconv g ξ α w state₀ (k + 1) =
      partialInfoEpoch A Ω hne hcomp hconv g (ξ k) (α k) (w k)
        (partialInfoIterates A Ω hne hcomp hconv g ξ α w state₀ k) := by rfl
end IterDefs

end EpochIterates

/-- Unrolled inner action recursion. -/
theorem partialInfoInnerFold_fst_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (π : Fin n → Equiv.Perm (Fin m))
    (α w : ℝ) (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n × Fin n)) (r : ℕ) :
    (partialInfoInnerFold A g π α w state r).1 = state.1 - α • ∑ ℓ ∈ Finset.range r,
      if h : ℓ < m then estPseudoGrad g (fun i ↦ π i ⟨ℓ, h⟩)
        (partialInfoInnerFold A g π α w state ℓ).2 else 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [partialInfoInnerFold_succ, Finset.sum_range_succ]
    split_ifs with hrm
    · rw [partialInfoInnerStep_apply, partialInfoActionStepUnproj_def, ih, smul_add]; abel
    · simpa using ih

/-- Epoch-end action projection identity. -/
theorem partialInfoEpoch_fst_eq_projJoint (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Fin n → Set ℝ)
    (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsCompact (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (g : Fin n → Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (π : Fin n → Equiv.Perm (Fin m))
    (α w : ℝ) (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n × Fin n)) :
    (partialInfoEpoch A Ω hne hcomp hconv g π α w state).1 =
      projJoint Ω hne hcomp hconv (state.1 - α • ∑ ℓ : Fin m,
        estPseudoGrad g (fun i ↦ π i ℓ) (partialInfoInnerFold A g π α w state ℓ.val).2) := by
  rw [partialInfoEpoch_def]; dsimp only
  rw [← partialInfoInnerFold_m_eq_foldl, partialInfoInnerFold_fst_eq, Finset.sum_fin_eq_sum_range]

/-- Compact inner-step disagreement dynamics. -/
theorem disagreement_partialInfoInnerStep_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (q : Fin n → Fin m) (α w : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n × Fin n)) :
    let st' := partialInfoInnerStep A g q α w (x, y)
    disagreement st'.2 st'.1 =
      (disagreement y x - w • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp (disagreement y x))) +
        α • onesKron (estPseudoGrad g q y) := by
  dsimp only
  rw [partialInfoInnerStep_apply, disagreement_def, partialInfoActionStepUnproj_def,
    partialInfoEstStep_eq_sub_networkMatrix]
  ext p
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesKron_apply,
    disagreement_apply]; ring

end Algorithm1Operators

/-! ### Local Analysis Domains and Stepsize Threshold -/

section LocalDomains

/-- Enlarged $R$-neighborhood $\Omega_R = \{x \in \mathbb{R}^n :
\mathrm{dist}(x, \Omega) \le R\}$. -/
def localActionSet {n : ℕ} (Ω : Fin n → Set ℝ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | Metric.infDist x (jointActionSet Ω) ≤ R}

theorem localActionSet_def {n : ℕ} (Ω : Fin n → Set ℝ) (R : ℝ) :
    localActionSet Ω R = {x | Metric.infDist x (jointActionSet Ω) ≤ R} := by rfl

@[simp, grind =]
theorem mem_localActionSet_iff {n : ℕ} {Ω : Fin n → Set ℝ} {R : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ localActionSet Ω R ↔ Metric.infDist x (jointActionSet Ω) ≤ R := by exact Iff.rfl

theorem jointActionSet_subset_localActionSet {n : ℕ} {Ω : Fin n → Set ℝ} {R : ℝ} (hR : 0 ≤ R) :
    jointActionSet Ω ⊆ localActionSet Ω R := fun x hx ↦ by
  rw [mem_localActionSet_iff, Metric.infDist_zero_of_mem hx]; exact hR

theorem mem_localActionSet_of_dist_le {n : ℕ} {Ω : Fin n → Set ℝ} {R : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ jointActionSet Ω) (hdist : dist x y ≤ R) :
    x ∈ localActionSet Ω R := (Metric.infDist_le_dist_of_mem hy).trans hdist

private lemma isCompact_infDist_le {E : Type*} [MetricSpace E] [ProperSpace E]
    {S : Set E} (hne : S.Nonempty) (hcomp : IsCompact S) (r : ℝ) :
    IsCompact {x : E | Metric.infDist x S ≤ r} := by
  have ⟨x₀, _⟩ := hne
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp hcomp.isBounded
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (Metric.continuous_infDist_pt S) continuous_const)
    ((Metric.isBounded_closedBall (x := x₀) (r := r + C)).subset fun x hx ↦ ?_)
  obtain ⟨z, hzS, hz⟩ := hcomp.exists_infDist_eq_dist hne x
  exact Metric.mem_closedBall.mpr
    ((dist_triangle x z x₀).trans (add_le_add (hz ▸ hx) (Metric.mem_closedBall.mp (hC hzS))))

theorem isCompact_localActionSet {n : ℕ} {Ω : Fin n → Set ℝ} (hne : ∀ i, (Ω i).Nonempty)
    (hcomp : ∀ i, IsCompact (Ω i)) (R : ℝ) : IsCompact (localActionSet Ω R) :=
  isCompact_infDist_le (nonempty_jointActionSet hne) (isCompact_jointActionSet hcomp) R

/-- Consensus manifold $\mathcal{C}_R = \{\mathbf{1}_n \otimes x : x \in \Omega_R\}$. -/
def localConsensusManifold {n : ℕ} (Ω : Fin n → Set ℝ) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin n × Fin n)) := onesKron '' localActionSet Ω R

theorem localConsensusManifold_def {n : ℕ} (Ω : Fin n → Set ℝ) (R : ℝ) :
    localConsensusManifold Ω R = onesKron '' localActionSet Ω R := by rfl

theorem onesKron_mem_localConsensusManifold {n : ℕ} {Ω : Fin n → Set ℝ} {R : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ localActionSet Ω R) :
    onesKron x ∈ localConsensusManifold Ω R := ⟨x, hx, rfl⟩

theorem isCompact_localConsensusManifold {n : ℕ} {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsCompact (Ω i)) (R : ℝ) :
    IsCompact (localConsensusManifold Ω R) :=
  (isCompact_localActionSet hne hcomp R).image continuous_onesKron

/-- Estimate neighborhood $\mathcal{D}_{R,Y} = \{\mathbf{y} :
\mathrm{dist}(\mathbf{y}, \mathcal{C}_R) \le Y\}$. -/
def localEstSet {n : ℕ} (Ω : Fin n → Set ℝ) (R Y : ℝ) :
    Set (EuclideanSpace ℝ (Fin n × Fin n)) :=
  {y | Metric.infDist y (localConsensusManifold Ω R) ≤ Y}

theorem localEstSet_def {n : ℕ} (Ω : Fin n → Set ℝ) (R Y : ℝ) :
    localEstSet Ω R Y = {y | Metric.infDist y (localConsensusManifold Ω R) ≤ Y} := by rfl

@[simp, grind =]
theorem mem_localEstSet_iff {n : ℕ} {Ω : Fin n → Set ℝ} {R Y : ℝ}
    {y : EuclideanSpace ℝ (Fin n × Fin n)} :
    y ∈ localEstSet Ω R Y ↔ Metric.infDist y (localConsensusManifold Ω R) ≤ Y := by exact Iff.rfl

theorem mem_localEstSet_of_disagreement_le {n : ℕ} {Ω : Fin n → Set ℝ} {R Y : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n × Fin n)}
    (hx : x ∈ localActionSet Ω R) (hdis : ‖disagreement y x‖ ≤ Y) :
    y ∈ localEstSet Ω R Y :=
  (Metric.infDist_le_dist_of_mem (onesKron_mem_localConsensusManifold hx)).trans
    (by simpa only [dist_eq_norm, disagreement_def] using hdis)

theorem localConsensusManifold_subset_localEstSet {n : ℕ} {Ω : Fin n → Set ℝ} {R Y : ℝ}
    (hY : 0 ≤ Y) : localConsensusManifold Ω R ⊆ localEstSet Ω R Y := fun y hy ↦ by
  rw [mem_localEstSet_iff, Metric.infDist_zero_of_mem hy]; exact hY

theorem isCompact_localEstSet {n : ℕ} {Ω : Fin n → Set ℝ} (hne : ∀ i, (Ω i).Nonempty)
    (hcomp : ∀ i, IsCompact (Ω i)) {R : ℝ} (hR : 0 ≤ R) (Y : ℝ) :
    IsCompact (localEstSet Ω R Y) := by
  obtain ⟨x₀, hx₀⟩ := nonempty_jointActionSet hne
  exact isCompact_infDist_le
    ⟨onesKron x₀, onesKron_mem_localConsensusManifold (jointActionSet_subset_localActionSet hR hx₀)⟩
    (isCompact_localConsensusManifold hne hcomp R) Y

/-- Finite uniform norm bound $G_R \ge 0$ for component pseudo-gradients on `localActionSet Ω R`. -/
theorem exists_compGradBound_localActionSet {n m : ℕ} {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsCompact (Ω i))
    {f : Fin n → Fin m → (Fin n → ℝ) → ℝ} {R L_x : ℝ}
    (hlip_x : ∀ q : Fin n → Fin m, ∀ x ∈ localActionSet Ω R, ∀ z ∈ localActionSet Ω R,
      ‖compPseudoGrad f q x - compPseudoGrad f q z‖ ≤ L_x * ‖x - z‖) :
    ∃ G_R : ℝ, 0 ≤ G_R ∧ ∀ q : Fin n → Fin m, ∀ x ∈ localActionSet Ω R,
      ‖compPseudoGrad f q x‖ ≤ G_R := by
  have hbound_each : ∀ q : Fin n → Fin m, ∃ B : ℝ, ∀ x ∈ localActionSet Ω R,
      ‖compPseudoGrad f q x‖ ≤ B := fun q ↦ by
    have hcont : ContinuousOn (fun x ↦ ‖compPseudoGrad f q x‖) (localActionSet Ω R) :=
      continuous_norm.comp_continuousOn <| Metric.continuousOn_iff.mpr fun x hx ε hε ↦
        ⟨ε / (|L_x| + 1), div_pos hε (by positivity), fun z hz hzx ↦ by
          rw [dist_eq_norm] at hzx ⊢
          have h1 := (hlip_x q z hz x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self L_x)
            (norm_nonneg _))
          have h2 : |L_x| * (ε / (|L_x| + 1)) < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < |L_x| + 1)]; nlinarith
          exact (h1.trans (mul_le_mul_of_nonneg_left hzx.le (abs_nonneg L_x))).trans_lt h2⟩
    obtain ⟨B, hB⟩ := (isCompact_localActionSet hne hcomp R).exists_bound_of_continuousOn hcont
    exact ⟨B, fun x hx ↦ (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hB x hx))⟩
  choose B hB using hbound_each
  by_cases hne_q : (Finset.univ : Finset (Fin n → Fin m)).Nonempty
  · exact ⟨Finset.univ.sup' hne_q (fun q ↦ max 0 (B q)),
      (le_max_left 0 _).trans (Finset.le_sup' (fun q ↦ max 0 (B q)) (Finset.mem_univ hne_q.choose)),
      fun q x hx ↦ (hB q x hx).trans ((le_max_right 0 _).trans
        (Finset.le_sup' (fun q ↦ max 0 (B q)) (Finset.mem_univ q)))⟩
  · exact ⟨0, le_rfl, fun q _ _ ↦ absurd ⟨q, Finset.mem_univ q⟩ hne_q⟩

/-- Stepsize threshold $\bar{\alpha}_Y$ ensuring inner-loop boundedness and domain invariance. -/
noncomputable def alphaBarY (R Y : ℝ) (n m : ℕ) (q M_Y : ℝ) : ℝ :=
  min (R / ((m : ℝ) * M_Y))
    (min ((1 - q) * Y / (Real.sqrt n * M_Y))
      ((1 - q ^ m) * Y / (Real.sqrt n * M_Y * ((1 - q ^ m) / (1 - q) + (m : ℝ)))))

theorem alphaBarY_def (R Y : ℝ) (n m : ℕ) (q M_Y : ℝ) :
    alphaBarY R Y n m q M_Y =
      min (R / ((m : ℝ) * M_Y))
        (min ((1 - q) * Y / (Real.sqrt n * M_Y))
          ((1 - q ^ m) * Y / (Real.sqrt n * M_Y * ((1 - q ^ m) / (1 - q) + (m : ℝ))))) := by
  rfl

theorem alphaBarY_pos {R Y : ℝ} {n m : ℕ} {q M_Y : ℝ} (hR : 0 < R) (hY : 0 < Y) (hn : 0 < n)
    (hm : 0 < m) (hq_nn : 0 ≤ q) (hq_lt : q < 1) (hMY : 0 < M_Y) :
    0 < alphaBarY R Y n m q M_Y := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  have h1qm : 0 < 1 - q ^ m := sub_pos.mpr (pow_lt_one₀ hq_nn hq_lt hm.ne')
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [alphaBarY_def]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

end LocalDomains

/-! ### Lemma 1: Uniform Inner-Loop Boundedness and Domain Invariance -/

section Lemma1Boundedness

/-- Local bound $\|\widehat{G}_q(\mathbf{y})\| \le G_R + \max\{L_x, L_y\} Y$. -/
theorem estPseudoGrad_norm_le_of_local {n m : ℕ} {Ω : Fin n → Set ℝ}
    {f : Fin n → Fin m → (Fin n → ℝ) → ℝ} {R Y L_x L_y G_R : ℝ} (hLy : 0 ≤ L_y)
    (hG : ∀ q : Fin n → Fin m, ∀ x ∈ localActionSet Ω R, ‖compPseudoGrad f q x‖ ≤ G_R)
    (hlip_y : ∀ q : Fin n → Fin m, ∀ y₁ ∈ localEstSet Ω R Y, ∀ y₂ ∈ localEstSet Ω R Y,
      ‖estPseudoGrad (partialGrad f) q y₁ - estPseudoGrad (partialGrad f) q y₂‖ ≤
        L_y * ‖y₁ - y₂‖)
    (q : Fin n → Fin m) {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n × Fin n)}
    (hx : x ∈ localActionSet Ω R) (hdis : ‖disagreement y x‖ ≤ Y) :
    ‖estPseudoGrad (partialGrad f) q y‖ ≤ G_R + max L_x L_y * Y := by
  have hY : 0 ≤ Y := (norm_nonneg (disagreement y x)).trans hdis
  have hdiff : ‖estPseudoGrad (partialGrad f) q y -
      estPseudoGrad (partialGrad f) q (onesKron x)‖ ≤ L_y * ‖disagreement y x‖ := by
    simpa only [disagreement_def] using hlip_y q y (mem_localEstSet_of_disagreement_le hx hdis)
      (onesKron x)
      (localConsensusManifold_subset_localEstSet hY (onesKron_mem_localConsensusManifold hx))
  have hbase : ‖estPseudoGrad (partialGrad f) q (onesKron x)‖ ≤ G_R := by
    rw [estPseudoGrad_onesKron]; exact hG q x hx
  linarith [norm_le_norm_add_norm_sub'
      (estPseudoGrad (partialGrad f) q y) (estPseudoGrad (partialGrad f) q (onesKron x)),
    mul_le_mul_of_nonneg_right (le_max_right L_x L_y) (norm_nonneg (disagreement y x)),
    mul_le_mul_of_nonneg_left hdis (le_trans hLy (le_max_right L_x L_y))]

private lemma alphaBarY_bounds {R Y : ℝ} {n m : ℕ} {q M_Y α : ℝ} (hR : 0 ≤ R) (hY : 0 ≤ Y)
    (hq_nn : 0 ≤ q) (hq_lt : q < 1) (hMY : 0 ≤ M_Y) (hα : α ≤ alphaBarY R Y n m q M_Y) :
    α * (m : ℝ) * M_Y ≤ R ∧ α * Real.sqrt n * M_Y ≤ (1 - q) * Y ∧
      α * Real.sqrt n * M_Y * ((1 - q ^ m) / (1 - q) + (m : ℝ)) ≤ (1 - q ^ m) * Y := by
  have hdiv {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ≤ c / b) : a * b ≤ c := by
    by_cases hb0 : b = 0
    · simp [hb0, hc]
    · exact (le_div_iff₀ (lt_of_le_of_ne hb (Ne.symm hb0))).mp h
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  have h1qm : 0 ≤ 1 - q ^ m := sub_nonneg.mpr (pow_le_one₀ hq_nn hq_lt.le)
  refine ⟨(mul_assoc _ _ _).trans_le (hdiv (by positivity) hR (hα.trans (min_le_left _ _))),
    (mul_assoc _ _ _).trans_le (hdiv (by positivity) (mul_nonneg h1q.le hY)
      (hα.trans ((min_le_right _ _).trans (min_le_left _ _)))), ?_⟩
  rw [show α * Real.sqrt n * M_Y * ((1 - q ^ m) / (1 - q) + (m : ℝ)) =
      α * (Real.sqrt n * M_Y * ((1 - q ^ m) / (1 - q) + (m : ℝ))) by ring]
  exact hdiv (by positivity) (mul_nonneg h1qm hY)
    (hα.trans ((min_le_right _ _).trans (min_le_right _ _)))

private lemma geometric_disagreement_le_Y {Y q C : ℝ} {ℓ : ℕ} (hq_nn : 0 ≤ q) (hq_lt : q < 1)
    (hC : C ≤ (1 - q) * Y) : q ^ ℓ * Y + C * ((1 - q ^ ℓ) / (1 - q)) ≤ Y := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  have hterm : C * ((1 - q ^ ℓ) / (1 - q)) ≤ (1 - q ^ ℓ) * Y :=
    (mul_le_mul_of_nonneg_right hC
      (div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq_nn hq_lt.le)) h1q.le)).trans_eq (by field_simp)
  linarith

section BoundednessTheorems
variable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {Ω : Fin n → Set ℝ}
  (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsCompact (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
  {f : Fin n → Fin m → (Fin n → ℝ) → ℝ} {R Y L_x L_y G_R : ℝ}
  (hR : 0 ≤ R) (hG_nn : 0 ≤ G_R) (hLy : 0 ≤ L_y)
  (hG : ∀ q : Fin n → Fin m, ∀ x ∈ localActionSet Ω R, ‖compPseudoGrad f q x‖ ≤ G_R)
  (hlip_y : ∀ q : Fin n → Fin m, ∀ y₁ ∈ localEstSet Ω R Y, ∀ y₂ ∈ localEstSet Ω R Y,
    ‖estPseudoGrad (partialGrad f) q y₁ - estPseudoGrad (partialGrad f) q y₂‖ ≤ L_y * ‖y₁ - y₂‖)
include hR hG_nn hLy hG hlip_y

private lemma inner_fold_step_aux (π : Fin n → Equiv.Perm (Fin m)) (α_k w_k q : ℝ)
    (hα_nn : 0 ≤ α_k) (hq_nn : 0 ≤ q) (hq_lt : q < 1)
    (hα_le : α_k ≤ alphaBarY R Y n m q (G_R + max L_x L_y * Y))
    (hcontr : ∀ v : EuclideanSpace ℝ (Fin n × Fin n),
      ‖v - w_k • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)‖ ≤ q * ‖v‖)
    (x_k : EuclideanSpace ℝ (Fin n)) (y_k : EuclideanSpace ℝ (Fin n × Fin n))
    (hx_mem : x_k ∈ jointActionSet Ω) (hy_dis : ‖disagreement y_k x_k‖ ≤ Y) :
    let M_Y := G_R + max L_x L_y * Y
    let fold := partialInfoInnerFold A (partialGrad f) π α_k w_k (x_k, y_k)
    ∀ ℓ ≤ m, (fold ℓ).1 ∈ localActionSet Ω R ∧ ‖(fold ℓ).1 - x_k‖ ≤ α_k * (ℓ : ℝ) * M_Y ∧
      ‖disagreement (fold ℓ).2 (fold ℓ).1‖ ≤
        q ^ ℓ * Y + α_k * Real.sqrt n * M_Y * ((1 - q ^ ℓ) / (1 - q)) := by
  intro M_Y fold ℓ hℓ
  have hY : 0 ≤ Y := (norm_nonneg (disagreement y_k x_k)).trans hy_dis
  have hMY_nn : 0 ≤ M_Y := add_nonneg hG_nn (mul_nonneg (le_trans hLy (le_max_right L_x L_y)) hY)
  obtain ⟨hm_bound, hq_bound, _⟩ := alphaBarY_bounds hR hY hq_nn hq_lt hMY_nn hα_le
  induction ℓ with
  | zero => simpa only [fold, partialInfoInnerFold_zero, Nat.cast_zero, mul_zero, zero_mul,
      sub_self, norm_zero, le_refl, pow_zero, one_mul, zero_div, add_zero, true_and] using
      ⟨jointActionSet_subset_localActionSet hR hx_mem, hy_dis⟩
  | succ ℓ ih =>
    have hℓ_lt : ℓ < m := hℓ
    obtain ⟨hx_l, hdiff_l, hdis_l⟩ := ih (Nat.le_of_succ_le hℓ)
    have hdis_Y := hdis_l.trans (geometric_disagreement_le_Y hq_nn hq_lt hq_bound)
    let qSel : Fin n → Fin m := fun i ↦ π i ⟨ℓ, hℓ_lt⟩
    let g_l := estPseudoGrad (partialGrad f) qSel (fold ℓ).2
    have hg_l : ‖g_l‖ ≤ M_Y := estPseudoGrad_norm_le_of_local hLy hG hlip_y qSel hx_l hdis_Y
    have hfold_succ : fold (ℓ + 1) =
        partialInfoInnerStep A (partialGrad f) qSel α_k w_k ((fold ℓ).1, (fold ℓ).2) := by
      simp [fold, partialInfoInnerFold_succ, hℓ_lt, qSel]
    have hnorm_step : ‖(fold (ℓ + 1)).1 - (fold ℓ).1‖ ≤ α_k * M_Y := by
      rw [hfold_succ, partialInfoInnerStep_apply, partialInfoActionStepUnproj_def,
        sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hα_nn]
      exact mul_le_mul_of_nonneg_left hg_l hα_nn
    have hdiff_succ : ‖(fold (ℓ + 1)).1 - x_k‖ ≤ α_k * ((ℓ + 1 : ℕ) : ℝ) * M_Y :=
      (norm_sub_le_norm_sub_add_norm_sub _ (fold ℓ).1 _).trans
        ((add_le_add hnorm_step hdiff_l).trans_eq (by push_cast; ring))
    have hx_succ_mem : (fold (ℓ + 1)).1 ∈ localActionSet Ω R :=
      mem_localActionSet_of_dist_le hx_mem <| (dist_eq_norm (fold (ℓ + 1)).1 x_k).trans_le <|
        hdiff_succ.trans
          ((by gcongr : α_k * ((ℓ + 1 : ℕ) : ℝ) * M_Y ≤ α_k * (m : ℝ) * M_Y).trans hm_bound)
    have hdis_succ : ‖disagreement (fold (ℓ + 1)).2 (fold (ℓ + 1)).1‖ ≤
        q ^ (ℓ + 1) * Y + α_k * Real.sqrt n * M_Y * ((1 - q ^ (ℓ + 1)) / (1 - q)) := by
      rw [hfold_succ, disagreement_partialInfoInnerStep_eq]
      let v := disagreement (fold ℓ).2 (fold ℓ).1
      have h2 : ‖α_k • onesKron g_l‖ ≤ α_k * Real.sqrt n * M_Y := by
        rw [norm_smul, Real.norm_of_nonneg hα_nn, norm_onesKron, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_l (Real.sqrt_nonneg n)) hα_nn
      have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq_lt).ne'
      calc ‖(v - w_k • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)) + α_k • onesKron g_l‖
          ≤ q * ‖v‖ + α_k * Real.sqrt n * M_Y := (norm_add_le _ _).trans (add_le_add (hcontr v) h2)
        _ ≤ q * (q ^ ℓ * Y + α_k * Real.sqrt n * M_Y * ((1 - q ^ ℓ) / (1 - q))) +
              α_k * Real.sqrt n * M_Y := add_le_add (mul_le_mul_of_nonneg_left hdis_l hq_nn) le_rfl
        _ = q ^ (ℓ + 1) * Y + α_k * Real.sqrt n * M_Y * ((1 - q ^ (ℓ + 1)) / (1 - q)) := by
            field_simp; ring
    exact ⟨hx_succ_mem, hdiff_succ, hdis_succ⟩

/-- **One-epoch inner boundedness and invariance (Lemma 1 step)**. -/
theorem partialInfoEpoch_inner_boundedness (π : Fin n → Equiv.Perm (Fin m)) (α_k w_k q : ℝ)
    (hα_nn : 0 ≤ α_k) (hq_nn : 0 ≤ q) (hq_lt : q < 1)
    (hα_le : α_k ≤ alphaBarY R Y n m q (G_R + max L_x L_y * Y))
    (hcontr : ∀ v : EuclideanSpace ℝ (Fin n × Fin n),
      ‖v - w_k • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)‖ ≤ q * ‖v‖)
    (x_k : EuclideanSpace ℝ (Fin n)) (y_k : EuclideanSpace ℝ (Fin n × Fin n))
    (hx_mem : x_k ∈ jointActionSet Ω) (hy_dis : ‖disagreement y_k x_k‖ ≤ Y) :
    let M_Y := G_R + max L_x L_y * Y
    let fold := partialInfoInnerFold A (partialGrad f) π α_k w_k (x_k, y_k)
    let next := partialInfoEpoch A Ω hne hcomp hconv (partialGrad f) π α_k w_k (x_k, y_k)
    (∀ ℓ ≤ m, (fold ℓ).1 ∈ localActionSet Ω R ∧ ‖disagreement (fold ℓ).2 (fold ℓ).1‖ ≤ Y ∧
      ‖(fold ℓ).1 - x_k‖ ≤ α_k * (ℓ : ℝ) * M_Y) ∧
    next.1 ∈ jointActionSet Ω ∧ ‖disagreement next.2 next.1‖ ≤ Y := by
  intro M_Y fold next
  have hY : 0 ≤ Y := (norm_nonneg (disagreement y_k x_k)).trans hy_dis
  have hMY_nn : 0 ≤ M_Y := add_nonneg hG_nn (mul_nonneg (le_trans hLy (le_max_right L_x L_y)) hY)
  obtain ⟨_, hq_bound, hepoch_bound⟩ := alphaBarY_bounds hR hY hq_nn hq_lt hMY_nn hα_le
  have hinner := inner_fold_step_aux hR hG_nn hLy hG hlip_y π α_k w_k q hα_nn hq_nn hq_lt
    hα_le hcontr x_k y_k hx_mem hy_dis
  refine ⟨fun ℓ hℓ ↦ ⟨(hinner ℓ hℓ).1,
    (hinner ℓ hℓ).2.2.trans (geometric_disagreement_le_Y hq_nn hq_lt hq_bound), (hinner ℓ hℓ).2.1⟩,
    projJoint_mem Ω hne hcomp hconv _, ?_⟩
  have hnext_eq : next = (projJoint Ω hne hcomp hconv (fold m).1, (fold m).2) := by
    simp only [next, partialInfoEpoch_def, fold, ← partialInfoInnerFold_m_eq_foldl]
  have hsplit : disagreement next.2 next.1 =
      disagreement (fold m).2 (fold m).1 + onesKron ((fold m).1 - next.1) := by
    rw [hnext_eq]; dsimp only; rw [disagreement_def, disagreement_def, ← onesKron_sub]; abel
  have hones_dist : ‖onesKron ((fold m).1 - next.1)‖ ≤ α_k * Real.sqrt n * (m : ℝ) * M_Y := by
    rw [norm_onesKron]
    have hproj : ‖(fold m).1 - next.1‖ ≤ α_k * (m : ℝ) * M_Y := hnext_eq ▸
      (norm_sub_projJoint_le hne hcomp hconv (fold m).1 hx_mem).trans (hinner m le_rfl).2.1
    exact (mul_le_mul_of_nonneg_left hproj (Real.sqrt_nonneg n)).trans_eq (by ring)
  calc ‖disagreement next.2 next.1‖
      ≤ ‖disagreement (fold m).2 (fold m).1‖ + ‖onesKron ((fold m).1 - next.1)‖ :=
        hsplit ▸ norm_add_le _ _
    _ ≤ q ^ m * Y + α_k * Real.sqrt n * M_Y * ((1 - q ^ m) / (1 - q) + (m : ℝ)) :=
        (add_le_add (hinner m le_rfl).2.2 hones_dist).trans_eq (by ring)
    _ ≤ q ^ m * Y + (1 - q ^ m) * Y := add_le_add le_rfl hepoch_bound
    _ = Y := by ring

/-- **Lemma 1**: uniform inner-loop domain invariance,
consensus error bound, and inner-trajectory drift across all epochs `k : ℕ` and `ℓ ≤ m`. -/
theorem partialInfo_inner_boundedness (ξ : ℕ → Fin n → Equiv.Perm (Fin m)) (α w : ℕ → ℝ)
    (q : ℝ) (hq_nn : 0 ≤ q) (hq_lt : q < 1) (hα_nn : ∀ k, 0 ≤ α k)
    (hα_le : ∀ k, α k ≤ alphaBarY R Y n m q (G_R + max L_x L_y * Y))
    (hcontr : ∀ k, ∀ v : EuclideanSpace ℝ (Fin n × Fin n),
      ‖v - w k • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)‖ ≤ q * ‖v‖)
    (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ : EuclideanSpace ℝ (Fin n × Fin n))
    (hx₀ : x₀ ∈ jointActionSet Ω) (hy₀ : ‖disagreement y₀ x₀‖ ≤ Y) :
    let M_Y := G_R + max L_x L_y * Y
    let iter := partialInfoIterates A Ω hne hcomp hconv (partialGrad f) ξ α w (x₀, y₀)
    ∀ k : ℕ, (iter k).1 ∈ jointActionSet Ω ∧ ‖disagreement (iter k).2 (iter k).1‖ ≤ Y ∧
      ∀ ℓ ≤ m,
        let st := partialInfoInnerFold A (partialGrad f) (ξ k) (α k) (w k) (iter k) ℓ
        st.1 ∈ localActionSet Ω R ∧ ‖disagreement st.2 st.1‖ ≤ Y ∧
        ‖st.1 - (iter k).1‖ ≤ α k * (ℓ : ℝ) * M_Y := by
  intro M_Y iter
  have hstep (k : ℕ) (hx : (iter k).1 ∈ jointActionSet Ω)
      (hy : ‖disagreement (iter k).2 (iter k).1‖ ≤ Y) :=
    partialInfoEpoch_inner_boundedness hne hcomp hconv hR hG_nn hLy hG hlip_y
      (ξ k) (α k) (w k) q (hα_nn k) hq_nn hq_lt (hα_le k) (hcontr k) (iter k).1 (iter k).2 hx hy
  have houter (k : ℕ) :
      (iter k).1 ∈ jointActionSet Ω ∧ ‖disagreement (iter k).2 (iter k).1‖ ≤ Y := by
    induction k with
    | zero => exact ⟨hx₀, hy₀⟩
    | succ k ih => exact ⟨(hstep k ih.1 ih.2).2.1, (hstep k ih.1 ih.2).2.2⟩
  exact fun k ↦ ⟨(houter k).1, (houter k).2, (hstep k (houter k).1 (houter k).2).1⟩

end BoundednessTheorems
end Lemma1Boundedness
end Papers.arxiv_2604_02858
