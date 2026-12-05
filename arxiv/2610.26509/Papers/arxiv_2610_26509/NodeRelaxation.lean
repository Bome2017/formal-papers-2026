module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Pivi, Jiachang Liu, Andrea Lodi,
   "First-Order Primal-Dual Repairs for Scalable Branch and Bound", arXiv:2610.26509,
   https://arxiv.org/abs/2610.26509. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.Convex.ConjugateSmoothness
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Node Relaxation, Fenchel Duality, and Safe Dual Lower Bounds (`arXiv:2610.26509`)

Formalization under standard Lean axioms of the MINLP node-relaxation formulation, lifted
Fenchel dual, absorbing dual repair, residual-corrected dual lower bounds, matrix-free quadratic
conjugate evaluation, and branch-and-bound pruning / early-termination rules from Sections 3–4 and
Appendices A, D, and E of *First-Order Primal-Dual Repairs for Scalable Branch and Bound* by
Francesco Pivi, Jiachang Liu, and Andrea Lodi (`arXiv:2610.26509`).

## Main declarations

* **Spaces, Stacked Identity, and Node Boxes**: `PrimalSpace`, `DualConstraintSpace`,
  `stackedIdOp`, `adjoint_stackedIdOp_apply`, `opNorm_stackedIdOp_sq_le`,
  `opNorm_stackedIdOp_sq`, `nodeBox`, `convex_nodeBox`, `isClosed_nodeBox`,
  `nodeBox_nonempty_iff`, `isCompact_nodeBox_of_coe`, `mem_nodeBox_branch_cases`,
  `mem_nodeBox_int_branch_cases`.
* **Support Functions and Separable Indicators**: `supportFun`, `supportFun_eq_sSup`,
  `supportFun_sub_singleton`, `supportFun_nodeBox_of_coe`, `supportFun_ne_top_of_isCompact`,
  `nodeConstraintBlock`, `nodeConstraintIndicator`, `isProper_nodeConstraintIndicator`,
  `convex_epigraph_nodeConstraintIndicator`, `lowerSemicontinuous_nodeConstraintIndicator`,
  `fenchelConjugate_nodeConstraintIndicator`.
* **MINLP, Node Relaxation, and Fenchel Duality**: `minlpFeasible`, `nodeFeasible`,
  `nodePrimalObj`, `nodeOptimalValue`, `minlpOptimalValue`, `nodeOptimalValue_eq_sInf_feasible`,
  `nodeOptimalValue_le_minlpOptimalValue`, `dualObj`, `dualViolation`, `dualOptimalValue`,
  `dualObj_add_inner_dualViolation_le_nodePrimalObj`, `weak_duality`, `kkt_strong_duality`,
  `reduced_dual_eq_dualOptimalValue`.
* **Dual Repairs and Bounded-Domain Conjugates**: `repairedDualU`, `lbRepair`,
  `proposition_absorbing_repair`, `fenchelConjugate_le_of_bounded_domain`,
  `fenchelConjugate_ne_top_of_bounded_domain`, `lbViolation`, `proposition_residual_correction`.
* **Matrix-Free and Quadratic-Loss Conjugates**: `fenchelConjugate_grad_eq`, `quadLoss`,
  `hasFDerivAt_quadLoss`, `convexOn_quadLoss`, `fenchelConjugate_quadLoss_grad`, `posOpPinv`,
  `fenchelConjugate_quadLoss_of_mem_range`, `fenchelConjugate_quadLoss_of_notMem_range`.
* **Branch-and-Bound Pruning and Early Termination**: `primalSegmentRepair`,
  `exists_min_primalSegmentRepair_coeff`, `safeUpperBound_ge_nodeOptimalValue`,
  `prune_of_safeLowerBound_ge_incumbent`, `earlyStop_of_safeUpperBound_lt_incumbent`,
  `incumbentUpdate_of_primalSegmentRepair_int`.
-/

@[expose] public section

namespace Papers.arxiv_2610_26509

open scoped InnerProduct RealInnerProductSpace

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  simp [EReal.add_eq_bot_iff, ha, hb]

private noncomputable def realToERealAddHom : ℝ →+ EReal where
  toFun := (↑)
  map_zero' := EReal.coe_zero
  map_add' := EReal.coe_add

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) :=
  map_sum realToERealAddHom f s

/-! ### 1. Primal/Dual Spaces, Stacked-Identity Operator, and Node Boxes -/

/-- The `p`-dimensional Euclidean primal decision space. -/
abbrev PrimalSpace (p : ℕ) := EuclideanSpace ℝ (Fin p)

/-- The `(m + 1) * p`-dimensional `L²`-product dual constraint space. -/
abbrev DualConstraintSpace (m p : ℕ) := PiLp 2 (fun _ : Fin (m + 1) ↦ PrimalSpace p)

/-- The stacked-identity linear operator `K : ℝ^p → ℝ^{(m+1)p}` mapping `β ↦ (β, ..., β)`. -/
noncomputable def stackedIdOp (m p : ℕ) : PrimalSpace p →L[ℝ] DualConstraintSpace m p :=
  LinearMap.mkContinuous
    { toFun := fun β ↦ WithLp.toLp 2 (fun _ : Fin (m + 1) ↦ β)
      map_add' := fun _ _ ↦ by ext _ _; rfl
      map_smul' := fun _ _ ↦ by ext _ _; rfl }
    (√(m + 1 : ℝ))
    fun β ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        Real.sq_sqrt (by positivity), PiLp.norm_sq_eq_of_L2]
      simp

@[simp]
theorem stackedIdOp_apply (m p : ℕ) (β : PrimalSpace p) (i : Fin (m + 1)) :
    stackedIdOp m p β i = β :=
  rfl

/-- The adjoint `K†` sums the `m + 1` blocks of `ν : DualConstraintSpace m p`. -/
theorem adjoint_stackedIdOp_apply (m p : ℕ) (ν : DualConstraintSpace m p) :
    ContinuousLinearMap.adjoint (stackedIdOp m p) ν = ∑ i : Fin (m + 1), ν i := by
  refine ext_inner_right ℝ fun β ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [stackedIdOp_apply]

/-- Operator-norm bound `‖K‖ ≤ √(m + 1)`. -/
theorem opNorm_stackedIdOp_le_sqrt (m p : ℕ) : ‖stackedIdOp m p‖ ≤ √(m + 1 : ℝ) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Squared operator-norm upper bound `‖K‖^2 ≤ m + 1`. -/
theorem opNorm_stackedIdOp_sq_le (m p : ℕ) : ‖stackedIdOp m p‖ ^ 2 ≤ (m + 1 : ℝ) := by
  have hpos : (0 : ℝ) ≤ m + 1 := by positivity
  have hle := pow_le_pow_left₀ (norm_nonneg _) (opNorm_stackedIdOp_le_sqrt m p) 2
  rwa [Real.sq_sqrt hpos] at hle

/-- Exact squared operator norm `‖K‖^2 = m + 1` whenever `0 < p`. -/
theorem opNorm_stackedIdOp_sq (m p : ℕ) (hp : 0 < p) :
    ‖stackedIdOp m p‖ ^ 2 = (m + 1 : ℝ) := by
  refine le_antisymm (opNorm_stackedIdOp_sq_le m p) ?_
  let β₀ : PrimalSpace p := EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ)
  have hβ₀ : ‖β₀‖ = 1 := by simp [β₀]
  have hK : ‖stackedIdOp m p β₀‖ ^ 2 = (m + 1 : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [hβ₀]
  have hop : ‖stackedIdOp m p β₀‖ ≤ ‖stackedIdOp m p‖ := by
    simpa [hβ₀] using (stackedIdOp m p).le_opNorm β₀
  have hop_sq := pow_le_pow_left₀ (norm_nonneg _) hop 2
  linarith

/-- The branch-and-bound node box `B_N = {β ∈ ℝ^p : l_j ≤ β_j ≤ u_j for j ∈ J}`. -/
def nodeBox {p : ℕ} (J : Set (Fin p)) (l u : Fin p → EReal) : Set (PrimalSpace p) :=
  {β | ∀ j ∈ J, l j ≤ (β j : EReal) ∧ (β j : EReal) ≤ u j}

@[simp]
theorem mem_nodeBox_iff {p : ℕ} {J : Set (Fin p)} {l u : Fin p → EReal} {β : PrimalSpace p} :
    β ∈ nodeBox J l u ↔ ∀ j ∈ J, l j ≤ (β j : EReal) ∧ (β j : EReal) ≤ u j :=
  Iff.rfl

private lemma ereal_le_coe_comb {a : EReal} {x y s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) (hx : a ≤ (x : EReal)) (hy : a ≤ (y : EReal)) :
    a ≤ ((s * x + t * y : ℝ) : EReal) := by
  induction a with
  | bot => exact bot_le
  | top => exact absurd (top_le_iff.1 hx) (EReal.coe_ne_top x)
  | coe r =>
    rw [EReal.coe_le_coe_iff] at hx hy ⊢
    have h1 := mul_le_mul_of_nonneg_left hx hs
    have h2 := mul_le_mul_of_nonneg_left hy ht
    have h3 : s * r + t * r = r := by rw [← add_mul, hst, one_mul]
    linarith

private lemma coe_comb_le_ereal {b : EReal} {x y s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) (hx : (x : EReal) ≤ b) (hy : (y : EReal) ≤ b) :
    ((s * x + t * y : ℝ) : EReal) ≤ b := by
  induction b with
  | bot => exact absurd (le_bot_iff.1 hx) (EReal.coe_ne_bot x)
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_le_coe_iff] at hx hy ⊢
    have h1 := mul_le_mul_of_nonneg_left hx hs
    have h2 := mul_le_mul_of_nonneg_left hy ht
    have h3 : s * r + t * r = r := by rw [← add_mul, hst, one_mul]
    linarith

/-- Every node box `nodeBox J l u` is convex. -/
theorem convex_nodeBox {p : ℕ} (J : Set (Fin p)) (l u : Fin p → EReal) :
    Convex ℝ (nodeBox J l u) := by
  intro β₁ h₁ β₂ h₂ s t hs ht hst j hj
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨ereal_le_coe_comb hs ht hst (h₁ j hj).1 (h₂ j hj).1,
    coe_comb_le_ereal hs ht hst (h₁ j hj).2 (h₂ j hj).2⟩

/-- Every node box `nodeBox J l u` is closed in `PrimalSpace p`. -/
theorem isClosed_nodeBox {p : ℕ} (J : Set (Fin p)) (l u : Fin p → EReal) :
    IsClosed (nodeBox J l u) := by
  have heq : nodeBox J l u =
      ⋂ j ∈ J, ({β : PrimalSpace p | l j ≤ (β j : EReal)} ∩
        {β : PrimalSpace p | (β j : EReal) ≤ u j}) := by
    ext β; simp [nodeBox]
  rw [heq]
  refine isClosed_biInter fun j _ ↦ IsClosed.inter ?_ ?_
  · exact isClosed_le continuous_const
      (continuous_coe_real_ereal.comp (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j))
  · exact isClosed_le
      (continuous_coe_real_ereal.comp (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j))
      continuous_const

private noncomputable def witnessInERealInterval (a b : EReal) : ℝ :=
  if a = ⊥ then (if b = ⊤ then 0 else b.toReal) else a.toReal

private lemma mem_witnessInERealInterval {a b : EReal} (hab : a ≤ b) (ha : a ≠ ⊤)
    (hb : b ≠ ⊥) :
    a ≤ (witnessInERealInterval a b : EReal) ∧
      (witnessInERealInterval a b : EReal) ≤ b := by
  induction a with
  | bot =>
    simp only [witnessInERealInterval, ↓reduceIte, bot_le, true_and]
    induction b with
    | bot => exact absurd rfl hb
    | top => exact le_top
    | coe y => simp
  | top => exact absurd rfl ha
  | coe x =>
    simp only [witnessInERealInterval, EReal.coe_ne_bot, ↓reduceIte, EReal.toReal_coe,
      le_refl, true_and]
    exact hab

/-- Characterization of nonemptiness of a node box `nodeBox J l u`. -/
theorem nodeBox_nonempty_iff {p : ℕ} (J : Set (Fin p)) (l u : Fin p → EReal) :
    (nodeBox J l u).Nonempty ↔ ∀ j ∈ J, l j ≤ u j ∧ l j ≠ ⊤ ∧ u j ≠ ⊥ := by
  classical
  constructor
  · rintro ⟨β, hβ⟩ j hj
    obtain ⟨hl, hu⟩ := hβ j hj
    exact ⟨hl.trans hu, fun h ↦ EReal.coe_ne_top (β j) (top_le_iff.1 (h ▸ hl)),
      fun h ↦ EReal.coe_ne_bot (β j) (le_bot_iff.1 (h ▸ hu))⟩
  · intro h
    refine ⟨WithLp.toLp 2 (fun j ↦ if j ∈ J then witnessInERealInterval (l j) (u j) else 0),
      fun j hj ↦ ?_⟩
    obtain ⟨hlu, hl, hu⟩ := h j hj
    simpa [hj] using mem_witnessInERealInterval hlu hl hu

/-- Any finite coordinate box `∏ j, [L j, U j]` is compact in `PrimalSpace p`. -/
theorem isCompact_nodeBox_of_coe {p : ℕ} (L U : Fin p → ℝ) :
    IsCompact (nodeBox Set.univ (fun j ↦ (L j : EReal)) (fun j ↦ (U j : EReal))) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_nodeBox _ _ _, ?_⟩
  let R : ℝ := √(∑ j : Fin p, max |L j| |U j| ^ 2)
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨R, fun β hβ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right,
    ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), PiLp.norm_sq_eq_of_L2,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  obtain ⟨hl, hu⟩ := hβ j (Set.mem_univ j)
  rw [EReal.coe_le_coe_iff] at hl hu
  rw [Real.norm_eq_abs, sq_abs]
  have habs : |β j| ≤ max |L j| |U j| := abs_le.mpr
    ⟨by linarith [neg_abs_le (L j), le_max_left |L j| |U j|],
     le_trans hu (le_trans (le_abs_self (U j)) (le_max_right |L j| |U j|))⟩
  have hsq : |β j| ^ 2 ≤ max |L j| |U j| ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 2
  simpa [sq_abs] using hsq

/-- Branching at coordinate `j₀` and threshold `c : ℝ` partitions a node box into two child
boxes. -/
theorem mem_nodeBox_branch_cases {p : ℕ} {J : Set (Fin p)} {l u : Fin p → EReal}
    (j₀ : Fin p) (c : ℝ) {β : PrimalSpace p} (hβ : β ∈ nodeBox J l u) :
    β ∈ nodeBox J l (Function.update u j₀ (c : EReal)) ∨
      β ∈ nodeBox J (Function.update l j₀ (c : EReal)) u := by
  rcases le_total (β j₀) c with hle | hge
  · left; intro j hj; by_cases h : j = j₀
    · subst h; simp [hβ j hj, hle]
    · simp [h, hβ j hj]
  · right; intro j hj; by_cases h : j = j₀
    · subst h; simp [hβ j hj, hge]
    · simp [h, hβ j hj]

/-- Equivalence for branching a node box at `j₀` and `c : ℝ` when `l j₀ ≤ c ≤ u j₀`. -/
theorem mem_nodeBox_branch_cases_iff {p : ℕ} {J : Set (Fin p)} {l u : Fin p → EReal}
    (j₀ : Fin p) (c : ℝ) (hlc : l j₀ ≤ (c : EReal)) (hcu : (c : EReal) ≤ u j₀)
    {β : PrimalSpace p} :
    β ∈ nodeBox J l u ↔
      β ∈ nodeBox J l (Function.update u j₀ (c : EReal)) ∨
        β ∈ nodeBox J (Function.update l j₀ (c : EReal)) u := by
  refine ⟨mem_nodeBox_branch_cases j₀ c, ?_⟩
  rintro (h | h) j hj <;> have hjj := h j hj <;> rcases eq_or_ne j j₀ with rfl | hne
  · simp only [Function.update_self] at hjj; exact ⟨hjj.1, hjj.2.trans hcu⟩
  · simpa [hne] using hjj
  · simp only [Function.update_self] at hjj; exact ⟨hlc.trans hjj.1, hjj.2⟩
  · simpa [hne] using hjj

/-- Every integer `k : ℤ` satisfies either `k ≤ ⌊x⌋` or `⌈x⌉ ≤ k` for any real `x : ℝ`. -/
theorem int_le_floor_or_ceil_le (x : ℝ) (k : ℤ) : k ≤ ⌊x⌋ ∨ ⌈x⌉ ≤ k := by
  by_cases hk : (k : ℝ) ≤ x
  · exact Or.inl (Int.le_floor.2 hk)
  · exact Or.inr (Int.ceil_le.2 (le_of_not_ge hk))

/-- Integer rounding split on coordinate `j₀`: if `β j₀` is an integer `k : ℤ`, then `β` lies in
either the `⌊x⌋`-upper-bounded child node or the `⌈x⌉`-lower-bounded child node. -/
theorem mem_nodeBox_int_branch_cases {p : ℕ} {J : Set (Fin p)} {l u : Fin p → EReal}
    (j₀ : Fin p) (x : ℝ) {β : PrimalSpace p} (hβ : β ∈ nodeBox J l u)
    {k : ℤ} (hk : β j₀ = (k : ℝ)) :
    β ∈ nodeBox J l (Function.update u j₀ ((⌊x⌋ : ℝ) : EReal)) ∨
      β ∈ nodeBox J (Function.update l j₀ ((⌈x⌉ : ℝ) : EReal)) u := by
  rcases int_le_floor_or_ceil_le x k with hfl | hce
  · have hle : β j₀ ≤ (⌊x⌋ : ℝ) := by rw [hk]; exact Int.cast_le.2 hfl
    left; intro j hj; by_cases h : j = j₀
    · subst h; simp [hβ j hj, hle]
    · simp [h, hβ j hj]
  · have hge : (⌈x⌉ : ℝ) ≤ β j₀ := by rw [hk]; exact Int.cast_le.2 hce
    right; intro j hj; by_cases h : j = j₀
    · subst h; simp [hβ j hj, hge]
    · simp [h, hβ j hj]

/-! ### 2. Support Functions and Separable Constraint Indicators -/

/-- The support function `σ_C(v) = sup_{x ∈ C} ⟪x, v⟫` defined as the Fenchel conjugate of
`TauCeti.erealIndicator C`. -/
noncomputable def supportFun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : Set H) (v : H) : EReal :=
  TauCeti.fenchelConjugate (innerₗ H) (TauCeti.erealIndicator C) v

theorem supportFun_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : Set H) (v : H) :
    supportFun C v = TauCeti.fenchelConjugate (innerₗ H) (TauCeti.erealIndicator C) v :=
  rfl

/-- Upper bound for any `x ∈ C` against `supportFun C v`. -/
theorem le_supportFun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Set H} {v x : H} (hx : x ∈ C) :
    (⟪x, v⟫ : EReal) ≤ supportFun C v := by
  simpa [supportFun_def, hx] using
    TauCeti.sub_le_fenchelConjugate (innerₗ H) (TauCeti.erealIndicator C) x v

/-- Characterization of upper bounds on `supportFun C v`. -/
theorem supportFun_le_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Set H} {v : H} {a : EReal} :
    supportFun C v ≤ a ↔ ∀ x ∈ C, (⟪x, v⟫ : EReal) ≤ a := by
  rw [supportFun_def, TauCeti.fenchelConjugate_le_iff]
  refine ⟨fun h x hx ↦ by simpa [hx] using h x, fun h x ↦ ?_⟩
  by_cases hx : x ∈ C <;> simp [hx, h]

/-- `supportFun C v` as the supremum of `(⟪x, v⟫ : EReal)` over `x ∈ C`. -/
theorem supportFun_eq_sSup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : Set H) (v : H) :
    supportFun C v = sSup ((fun x ↦ (⟪x, v⟫ : EReal)) '' C) := by
  refine le_antisymm (supportFun_le_iff.2 fun x hx ↦ le_sSup ⟨x, hx, rfl⟩) (sSup_le ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact le_supportFun hx

/-- `supportFun C v` as an indexed supremum over `x ∈ C`. -/
theorem supportFun_eq_biSup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : Set H) (v : H) :
    supportFun C v = ⨆ x ∈ C, (⟪x, v⟫ : EReal) := by
  rw [supportFun_eq_sSup, sSup_image]

/-- When `C` is nonempty, `supportFun C v ≠ ⊥`. -/
theorem supportFun_ne_bot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Set H} (hC : C.Nonempty) (v : H) : supportFun C v ≠ ⊥ := by
  obtain ⟨x, hx⟩ := hC
  have hx_top : TauCeti.erealIndicator C x ≠ ⊤ := by
    rw [TauCeti.erealIndicator_of_mem hx]
    exact EReal.zero_ne_top
  exact TauCeti.fenchelConjugate_ne_bot (innerₗ H) hx_top v

/-- When `C` is compact, `supportFun C v ≠ ⊤`. -/
theorem supportFun_ne_top_of_isCompact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {C : Set H} (hC : IsCompact C) (v : H) :
    supportFun C v ≠ ⊤ := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ne_top_of_le_ne_top (EReal.coe_ne_top 0)
      (supportFun_le_iff.2 fun _ hx ↦ False.elim hx)
  · have hcont : ContinuousOn (fun x : H ↦ ⟪x, v⟫) C :=
      ((continuous_id : Continuous fun x : H ↦ x).inner continuous_const).continuousOn
    obtain ⟨x₀, _, hx₀⟩ := hC.exists_isMaxOn hne hcont
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _)
      (supportFun_le_iff.2 fun x hx ↦ EReal.coe_le_coe_iff.2 (hx₀ hx))

/-- Translation identity `σ_{C - x₀}(-v) = σ_C(-v) + ⟪x₀, v⟫`. -/
theorem supportFun_sub_singleton {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : Set H) (x₀ v : H) :
    supportFun ((fun x ↦ x - x₀) '' C) (-v) =
      supportFun C (-v) + (⟪x₀, v⟫ : EReal) := by
  have hinner : ∀ x : H, (⟪x - x₀, -v⟫ : EReal) = (⟪x, -v⟫ : EReal) + (⟪x₀, v⟫ : EReal) := by
    intro x
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff, inner_sub_left, inner_neg_right, inner_neg_right]
    ring
  refine le_antisymm ?_ ?_
  · rw [supportFun_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [hinner x]
    exact add_le_add (le_supportFun hx) le_rfl
  · rw [← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
      supportFun_le_iff]
    intro x hx
    rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)), ← hinner x]
    exact le_supportFun ⟨x, hx, rfl⟩

/-- Coordinatewise closed-form support function of a nonempty finite coordinate box. -/
theorem supportFun_nodeBox_of_coe {p : ℕ} {L U : Fin p → ℝ} (hLU : ∀ j, L j ≤ U j)
    (v : PrimalSpace p) :
    supportFun (nodeBox Set.univ (fun j ↦ (L j : EReal)) (fun j ↦ (U j : EReal))) v =
      ((∑ j : Fin p, max (L j * v j) (U j * v j) : ℝ) : EReal) := by
  let D := nodeBox Set.univ (fun j ↦ (L j : EReal)) (fun j ↦ (U j : EReal))
  refine le_antisymm ?_ ?_
  · rw [supportFun_le_iff]
    intro β hβ
    rw [EReal.coe_le_coe_iff, PiLp.inner_apply]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    obtain ⟨hl, hu⟩ := hβ j (Set.mem_univ j)
    rw [EReal.coe_le_coe_iff] at hl hu
    simp only [RCLike.inner_apply, conj_trivial]
    rw [mul_comm (v j) (β j)]
    rcases le_total 0 (v j) with hv | hv
    · exact (mul_le_mul_of_nonneg_right hu hv).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right hl hv).trans (le_max_left _ _)
  · let βStar : PrimalSpace p := WithLp.toLp 2 (fun j ↦ if 0 ≤ v j then U j else L j)
    have hβStar : βStar ∈ D := fun j _ ↦ by
      dsimp only [βStar]
      split_ifs
      · exact ⟨EReal.coe_le_coe_iff.2 (hLU j), le_rfl⟩
      · exact ⟨le_rfl, EReal.coe_le_coe_iff.2 (hLU j)⟩
    have hinner : ⟪βStar, v⟫ = ∑ j : Fin p, max (L j * v j) (U j * v j) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      rw [mul_comm (v j)]
      dsimp only [βStar]
      split_ifs with hv
      · exact (max_eq_right (mul_le_mul_of_nonneg_right (hLU j) hv)).symm
      · exact (max_eq_left (mul_le_mul_of_nonpos_right (hLU j) (le_of_not_ge hv))).symm
    rw [← hinner]
    exact le_supportFun hβStar

/-- Block `i` of the constraint set family `(C₀, C₁, ..., C_m)`. -/
noncomputable def nodeConstraintBlock {m p : ℕ} (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) : Fin (m + 1) → Set (PrimalSpace p) :=
  Fin.cases C₀ C

@[simp]
theorem nodeConstraintBlock_zero {m p : ℕ} (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) :
    nodeConstraintBlock C₀ C 0 = C₀ :=
  rfl

@[simp]
theorem nodeConstraintBlock_succ {m p : ℕ} (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (i : Fin m) :
    nodeConstraintBlock C₀ C i.succ = C i :=
  rfl

/-- Separable indicator function `h(q₀, ..., q_m) = ∑_{i=0}^m δ_{C_i}(q_i)`. -/
noncomputable def nodeConstraintIndicator {m p : ℕ} (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (q : DualConstraintSpace m p) : EReal :=
  ∑ i : Fin (m + 1), TauCeti.erealIndicator (nodeConstraintBlock C₀ C i) (q i)

theorem nodeConstraintIndicator_def {m p : ℕ} (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (q : DualConstraintSpace m p) :
    nodeConstraintIndicator C₀ C q =
      ∑ i : Fin (m + 1), TauCeti.erealIndicator (nodeConstraintBlock C₀ C i) (q i) :=
  rfl

private lemma finset_sum_ereal_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ereal_add_ne_bot (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_sum_ereal_eq_top_of_mem {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hbot : ∀ i ∈ s, f i ≠ ⊥) {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : f i₀ = ⊤) :
    ∑ i ∈ s, f i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f hi₀, htop]
  exact EReal.top_add_of_ne_bot
    (finset_sum_ereal_ne_bot (s.erase i₀) fun i hi ↦ hbot i (Finset.mem_of_mem_erase hi))

/-- `nodeConstraintIndicator C₀ C q` never takes the value `⊥`. -/
theorem nodeConstraintIndicator_ne_bot {m p : ℕ} (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (q : DualConstraintSpace m p) :
    nodeConstraintIndicator C₀ C q ≠ ⊥ :=
  finset_sum_ereal_ne_bot Finset.univ fun _ _ ↦ TauCeti.erealIndicator_ne_bot _ _

/-- `nodeConstraintIndicator C₀ C q` is always nonnegative. -/
theorem nodeConstraintIndicator_nonneg {m p : ℕ} (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (q : DualConstraintSpace m p) :
    0 ≤ nodeConstraintIndicator C₀ C q :=
  Finset.sum_nonneg fun _ _ ↦ TauCeti.erealIndicator_nonneg _ _

/-- `nodeConstraintIndicator C₀ C q = 0` iff every block `q i` lies in
`nodeConstraintBlock C₀ C i`. -/
theorem nodeConstraintIndicator_eq_zero_iff {m p : ℕ} (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (q : DualConstraintSpace m p) :
    nodeConstraintIndicator C₀ C q = 0 ↔
      ∀ i : Fin (m + 1), q i ∈ nodeConstraintBlock C₀ C i := by
  rw [nodeConstraintIndicator_def,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ TauCeti.erealIndicator_nonneg _ _]
  simp

/-- If any block `q i₀` lies outside `nodeConstraintBlock C₀ C i₀`, then
`nodeConstraintIndicator C₀ C q = ⊤`. -/
theorem nodeConstraintIndicator_eq_top_of_notMem {m p : ℕ} (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) {q : DualConstraintSpace m p} {i₀ : Fin (m + 1)}
    (hi₀ : q i₀ ∉ nodeConstraintBlock C₀ C i₀) :
    nodeConstraintIndicator C₀ C q = ⊤ :=
  finset_sum_ereal_eq_top_of_mem Finset.univ
    (fun _ _ ↦ TauCeti.erealIndicator_ne_bot _ _) (Finset.mem_univ i₀)
    (TauCeti.erealIndicator_of_notMem hi₀)

/-- `nodeConstraintIndicator C₀ C` coincides with the indicator of the product block set. -/
theorem nodeConstraintIndicator_eq_erealIndicator {m p : ℕ} (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) :
    nodeConstraintIndicator C₀ C =
      TauCeti.erealIndicator
        {q : DualConstraintSpace m p | ∀ i : Fin (m + 1), q i ∈ nodeConstraintBlock C₀ C i} := by
  ext q
  by_cases hq : ∀ i : Fin (m + 1), q i ∈ nodeConstraintBlock C₀ C i
  · rw [(nodeConstraintIndicator_eq_zero_iff C₀ C q).2 hq, TauCeti.erealIndicator_of_mem hq]
  · have hnot : ¬ ∀ i : Fin (m + 1), q i ∈ nodeConstraintBlock C₀ C i := hq
    push Not at hq
    obtain ⟨i₀, hi₀⟩ := hq
    rw [nodeConstraintIndicator_eq_top_of_notMem C₀ C hi₀, TauCeti.erealIndicator_of_notMem hnot]

/-- On `stackedIdOp m p β`, `nodeConstraintIndicator C₀ C` vanishes iff `β ∈ C₀` and
`∀ i, β ∈ C i`. -/
theorem nodeConstraintIndicator_stackedIdOp_eq_zero_iff {m p : ℕ} (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (β : PrimalSpace p) :
    nodeConstraintIndicator C₀ C (stackedIdOp m p β) = 0 ↔
      β ∈ C₀ ∧ ∀ i : Fin m, β ∈ C i := by
  rw [nodeConstraintIndicator_eq_zero_iff, Fin.forall_fin_succ]
  simp

/-- Properness of `nodeConstraintIndicator C₀ C` when `(C₀ ∩ ⋂ i, C i).Nonempty`. -/
theorem isProper_nodeConstraintIndicator {m p : ℕ} {C₀ : Set (PrimalSpace p)}
    {C : Fin m → Set (PrimalSpace p)} (hne : (C₀ ∩ ⋂ i, C i).Nonempty) :
    TauCeti.IsProper (nodeConstraintIndicator C₀ C) := by
  obtain ⟨β, hβ₀, hβ⟩ := hne
  rw [TauCeti.isProper_iff]
  refine ⟨nodeConstraintIndicator_ne_bot C₀ C, stackedIdOp m p β, ?_⟩
  rw [(nodeConstraintIndicator_stackedIdOp_eq_zero_iff C₀ C β).2 ⟨hβ₀, Set.mem_iInter.1 hβ⟩]
  exact EReal.zero_ne_top

/-- Convexity of the real epigraph of `nodeConstraintIndicator C₀ C` when all blocks are convex. -/
theorem convex_epigraph_nodeConstraintIndicator {m p : ℕ} {C₀ : Set (PrimalSpace p)}
    {C : Fin m → Set (PrimalSpace p)} (hC₀ : Convex ℝ C₀) (hC : ∀ i, Convex ℝ (C i)) :
    Convex ℝ {qr : DualConstraintSpace m p × ℝ | nodeConstraintIndicator C₀ C qr.1 ≤ qr.2} := by
  rw [nodeConstraintIndicator_eq_erealIndicator, TauCeti.convex_epigraph_erealIndicator_iff]
  intro q₁ h₁ q₂ h₂ s t hs ht hst i
  cases i using Fin.cases with
  | zero => exact hC₀ (h₁ 0) (h₂ 0) hs ht hst
  | succ i => exact hC i (h₁ i.succ) (h₂ i.succ) hs ht hst

/-- Lower semicontinuity of `nodeConstraintIndicator C₀ C` when all blocks are closed. -/
theorem lowerSemicontinuous_nodeConstraintIndicator {m p : ℕ} {C₀ : Set (PrimalSpace p)}
    {C : Fin m → Set (PrimalSpace p)} (hC₀ : IsClosed C₀) (hC : ∀ i, IsClosed (C i)) :
    LowerSemicontinuous (nodeConstraintIndicator C₀ C) := by
  rw [nodeConstraintIndicator_eq_erealIndicator, TauCeti.lowerSemicontinuous_erealIndicator_iff]
  have heq :
      {q : DualConstraintSpace m p | ∀ i : Fin (m + 1), q i ∈ nodeConstraintBlock C₀ C i} =
        ⋂ i : Fin (m + 1),
          (fun q : DualConstraintSpace m p ↦ q i) ⁻¹' nodeConstraintBlock C₀ C i := by
    ext q; simp
  rw [heq]
  refine isClosed_iInter fun i ↦ IsClosed.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ PrimalSpace p) i) ?_
  cases i using Fin.cases with
  | zero => exact hC₀
  | succ i => exact hC i

/-- Fenchel conjugate of the separable indicator `nodeConstraintIndicator C₀ C`. -/
theorem fenchelConjugate_nodeConstraintIndicator {m p : ℕ} {C₀ : Set (PrimalSpace p)}
    {C : Fin m → Set (PrimalSpace p)} (hne : (C₀ ∩ ⋂ i, C i).Nonempty)
    (ν : DualConstraintSpace m p) :
    TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
        (nodeConstraintIndicator C₀ C) ν =
      ∑ i : Fin (m + 1), supportFun (nodeConstraintBlock C₀ C i) (ν i) := by
  classical
  let B := nodeConstraintBlock C₀ C
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le _ fun q ↦ ?_
    by_cases hq : ∀ i : Fin (m + 1), q i ∈ B i
    · rw [(nodeConstraintIndicator_eq_zero_iff C₀ C q).2 hq, sub_zero, innerₗ_apply_apply,
        PiLp.inner_apply, coe_finset_sum_ereal]
      exact Finset.sum_le_sum fun i _ ↦ le_supportFun (hq i)
    · push Not at hq; obtain ⟨i₀, hi₀⟩ := hq
      rw [nodeConstraintIndicator_eq_top_of_notMem C₀ C hi₀, sub_eq_add_neg, EReal.neg_top,
        EReal.add_bot]
      exact bot_le
  · obtain ⟨β₀, hβ₀, hβ⟩ := hne
    have hq₀ : ∀ i : Fin (m + 1), (stackedIdOp m p β₀) i ∈ B i := by
      rw [← nodeConstraintIndicator_eq_zero_iff, nodeConstraintIndicator_stackedIdOp_eq_zero_iff]
      exact ⟨hβ₀, Set.mem_iInter.1 hβ⟩
    let Q : Set (DualConstraintSpace m p) := {q | ∀ i : Fin (m + 1), q i ∈ B i}
    have hind : ∀ s : Finset (Fin (m + 1)),
        ∑ i ∈ s, supportFun (B i) (ν i) ≤ ⨆ q ∈ Q, ∑ i ∈ s, (⟪q i, ν i⟫ : EReal) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact le_iSup_of_le (stackedIdOp m p β₀) (le_iSup_of_le hq₀ le_rfl)
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine EReal.add_le_of_forall_lt fun r₁ hr₁ r₂ hr₂ ↦ ?_
        rw [supportFun_eq_biSup] at hr₁
        obtain ⟨x, hxB, hx⟩ := lt_biSup_iff.1 hr₁
        obtain ⟨q, hqQ, hq⟩ := lt_biSup_iff.1 (hr₂.trans_le ih)
        let q' : DualConstraintSpace m p := WithLp.toLp 2 (Function.update q a x)
        have hq'Q : q' ∈ Q := fun i ↦ by
          by_cases h : i = a
          · subst h; simpa [q'] using hxB
          · simpa [q', h] using hqQ i
        have hsum : ∑ i ∈ insert a s, (⟪q' i, ν i⟫ : EReal) =
            (⟪x, ν a⟫ : EReal) + ∑ i ∈ s, (⟪q i, ν i⟫ : EReal) := by
          rw [Finset.sum_insert ha]
          refine congrArg₂ (· + ·) (by simp [q']) (Finset.sum_congr rfl fun i hi ↦ ?_)
          have hne_ia : i ≠ a := fun h ↦ ha (h ▸ hi)
          simp [q', hne_ia]
        refine (add_le_add hx.le hq.le).trans ?_
        rw [← hsum]
        exact le_iSup_of_le q' (le_iSup_of_le hq'Q le_rfl)
    refine (hind Finset.univ).trans (iSup₂_le fun q hqQ ↦ ?_)
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) q ν
    rwa [(nodeConstraintIndicator_eq_zero_iff C₀ C q).2 hqQ, sub_zero, innerₗ_apply_apply,
      PiLp.inner_apply, coe_finset_sum_ereal] at hle

/-! ### 3. MINLP, Node Relaxation, Fenchel Dual, and Duality Theorems -/

/-- MINLP feasibility: inequality constraints `h_i(β) ≤ 0` and integrality `β_j ∈ ℤ` for `j ∈ J`. -/
def minlpFeasible {m p : ℕ} (J : Set (Fin p)) (h : Fin m → PrimalSpace p → EReal)
    (β : PrimalSpace p) : Prop :=
  (∀ i : Fin m, h i β ≤ 0) ∧ ∀ j ∈ J, ∃ k : ℤ, β j = k

/-- Node relaxation feasibility: `β ∈ C₀` (node box) and `β ∈ C_i` for all `i : Fin m`. -/
def nodeFeasible {m p : ℕ} (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (β : PrimalSpace p) : Prop :=
  β ∈ C₀ ∧ ∀ i : Fin m, β ∈ C i

theorem nodeFeasible_iff_mem_inter {m p : ℕ} (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (β : PrimalSpace p) :
    nodeFeasible C₀ C β ↔ β ∈ C₀ ∩ ⋂ i, C i := by
  simp [nodeFeasible]

/-- Composite node relaxation objective `p_N(β) = f(A β) + g(β) + h(K β)`. -/
noncomputable def nodePrimalObj {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    (β : PrimalSpace p) : EReal :=
  (f (A β) : EReal) + g β + nodeConstraintIndicator C₀ C (stackedIdOp m p β)

/-- Optimal value `p_N⋆ = inf_β p_N(β)` of the node relaxation. -/
noncomputable def nodeOptimalValue {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p)) : EReal :=
  sInf (Set.range (nodePrimalObj f A g C₀ C))

/-- Global MINLP optimal value `OPT = inf_{β feasible} (f(A β) + g(β))`. -/
noncomputable def minlpOptimalValue {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (J : Set (Fin p)) (h : Fin m → PrimalSpace p → EReal) : EReal :=
  sInf ((fun β ↦ (f (A β) : EReal) + g β) '' {β | minlpFeasible J h β})

/-- Equivalence between the composite infimum `nodeOptimalValue` and the constrained infimum
over `{β | nodeFeasible C₀ C β}` when `g` never takes the value `⊥`. -/
theorem nodeOptimalValue_eq_sInf_feasible {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) {g : PrimalSpace p → EReal}
    (hg_bot : ∀ β, g β ≠ ⊥) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) :
    nodeOptimalValue f A g C₀ C =
      sInf ((fun β ↦ (f (A β) : EReal) + g β) '' {β | nodeFeasible C₀ C β}) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨β, hβ, rfl⟩
    have hind : nodeConstraintIndicator C₀ C (stackedIdOp m p β) = 0 :=
      (nodeConstraintIndicator_stackedIdOp_eq_zero_iff C₀ C β).2 hβ
    change nodeOptimalValue f A g C₀ C ≤ (f (A β) : EReal) + g β
    have hobj : (f (A β) : EReal) + g β = nodePrimalObj f A g C₀ C β := by
      simp [nodePrimalObj, hind]
    rw [hobj]
    exact sInf_le ⟨β, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨β, rfl⟩
    by_cases hβ : nodeFeasible C₀ C β
    · have hind : nodeConstraintIndicator C₀ C (stackedIdOp m p β) = 0 :=
        (nodeConstraintIndicator_stackedIdOp_eq_zero_iff C₀ C β).2 hβ
      have hobj : nodePrimalObj f A g C₀ C β = (f (A β) : EReal) + g β := by
        simp [nodePrimalObj, hind]
      rw [hobj]
      exact sInf_le ⟨β, hβ, rfl⟩
    · have hnot : ∃ i : Fin (m + 1), (stackedIdOp m p β) i ∉ nodeConstraintBlock C₀ C i := by
        by_contra hall
        push Not at hall
        exact hβ ((nodeConstraintIndicator_stackedIdOp_eq_zero_iff C₀ C β).1
          ((nodeConstraintIndicator_eq_zero_iff C₀ C (stackedIdOp m p β)).2 hall))
      obtain ⟨i₀, hi₀⟩ := hnot
      have hne_bot : (f (A β) : EReal) + g β ≠ ⊥ :=
        ereal_add_ne_bot (EReal.coe_ne_bot _) (hg_bot β)
      have htop : nodePrimalObj f A g C₀ C β = ⊤ := by
        rw [nodePrimalObj, nodeConstraintIndicator_eq_top_of_notMem C₀ C hi₀,
          EReal.add_top_of_ne_bot hne_bot]
      rw [htop]
      exact le_top

/-- The root node relaxation (with `C₀ = univ` and `C_i = {β | h_i(β) ≤ 0}`) lower-bounds the
global MINLP optimal value. -/
theorem nodeOptimalValue_le_minlpOptimalValue {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) {g : PrimalSpace p → EReal}
    (hg_bot : ∀ β, g β ≠ ⊥) (J : Set (Fin p)) (h : Fin m → PrimalSpace p → EReal) :
    nodeOptimalValue f A g Set.univ (fun i ↦ {β | h i β ≤ 0}) ≤
      minlpOptimalValue f A g J h := by
  rw [nodeOptimalValue_eq_sInf_feasible f A hg_bot]
  refine sInf_le_sInf ?_
  rintro _ ⟨β, ⟨hh, _⟩, rfl⟩
  exact ⟨β, ⟨Set.mem_univ β, hh⟩, rfl⟩

/-- Lifted Fenchel dual objective `d(ζ, u, ν) = -f⋆(ζ) - g⋆(u) - h⋆(ν)`. -/
noncomputable def dualObj {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (_A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    (ζ : PrimalSpace n) (u : PrimalSpace p) (ν : DualConstraintSpace m p) : EReal :=
  -TauCeti.fenchelConjugate (innerₗ (PrimalSpace n)) (fun y ↦ (f y : EReal)) ζ -
    TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u -
    TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) ν

/-- Dual linear equality violation `V(ζ, u, ν) = A† ζ + u + K† ν`. -/
noncomputable def dualViolation {n p : ℕ} (A : PrimalSpace p →L[ℝ] PrimalSpace n)
    (m : ℕ) (ζ : PrimalSpace n) (u : PrimalSpace p)
    (ν : DualConstraintSpace m p) : PrimalSpace p :=
  ContinuousLinearMap.adjoint A ζ + u + ContinuousLinearMap.adjoint (stackedIdOp m p) ν

/-- Optimal value `d⋆ = sup {d(ζ, u, ν) : V(ζ, u, ν) = 0}` of the lifted Fenchel dual. -/
noncomputable def dualOptimalValue {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p)) : EReal :=
  sSup {val | ∃ ζ u ν, dualViolation A m ζ u ν = 0 ∧ val = dualObj f A g C₀ C ζ u ν}

/-- Inner-product identity `⟪β, V(ζ, u, ν)⟫ = ⟪A β, ζ⟫ + ⟪β, u⟫ + ⟪K β, ν⟫`. -/
theorem inner_dualViolation_eq {m n p : ℕ} (A : PrimalSpace p →L[ℝ] PrimalSpace n)
    (β : PrimalSpace p) (ζ : PrimalSpace n) (u : PrimalSpace p)
    (ν : DualConstraintSpace m p) :
    ⟪β, dualViolation A m ζ u ν⟫ =
      ⟪A β, ζ⟫ + ⟪β, u⟫ + ⟪stackedIdOp m p β, ν⟫ := by
  rw [dualViolation, inner_add_right, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]

/-- Infimum of `⟪β, V(ζ, u, ν)⟫` over `β ∈ ℝ^p`: equals `0` if `V = 0` and `⊥` if `V ≠ 0`. -/
theorem iInf_inner_dualViolation_eq {m n p : ℕ} (A : PrimalSpace p →L[ℝ] PrimalSpace n)
    (ζ : PrimalSpace n) (u : PrimalSpace p) (ν : DualConstraintSpace m p) :
    (⨅ β : PrimalSpace p, (⟪β, dualViolation A m ζ u ν⟫ : EReal)) =
      if dualViolation A m ζ u ν = 0 then 0 else ⊥ := by
  split_ifs with hV
  · simp [hV]
  · let V := dualViolation A m ζ u ν
    have hV_pos : 0 < ‖V‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hV)
    have hbelow : ∀ r : ℝ, (⨅ β : PrimalSpace p, (⟪β, V⟫ : EReal)) ≤ (r : EReal) := by
      intro r
      let t : ℝ := (|r| + 1) / ‖V‖ ^ 2
      refine (iInf_le (fun β : PrimalSpace p ↦ (⟪β, V⟫ : EReal)) ((-t) • V)).trans ?_
      rw [EReal.coe_le_coe_iff, real_inner_smul_left, real_inner_self_eq_norm_sq,
        neg_mul, div_mul_cancel₀ _ hV_pos.ne']
      linarith [neg_abs_le r]
    induction h : (⨅ β : PrimalSpace p, (⟪β, V⟫ : EReal)) with
    | bot => rfl
    | top =>
      have h0 := hbelow 0; rw [h] at h0
      exact absurd (top_le_iff.1 h0) (EReal.coe_ne_top 0)
    | coe r =>
      have hr := hbelow (r - 1); rw [h, EReal.coe_le_coe_iff] at hr
      linarith

private lemma ereal_neg_sub_sub_eq_bot_of_top {a b c : EReal}
    (h : a = ⊤ ∨ b = ⊤ ∨ c = ⊤) : -a - b - c = ⊥ := by
  rcases h with rfl | rfl | rfl <;> simp [sub_eq_add_neg]

/-- Pointwise Lagrangian bound `d(ζ, u, ν) + ⟪β, V(ζ, u, ν)⟫ ≤ p_N(β)` holding unconditionally
for all primal and dual variables. -/
theorem dualObj_add_inner_dualViolation_le_nodePrimalObj {m n p : ℕ}
    (f : PrimalSpace n → ℝ) (A : PrimalSpace p →L[ℝ] PrimalSpace n)
    (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (β : PrimalSpace p) (ζ : PrimalSpace n)
    (u : PrimalSpace p) (ν : DualConstraintSpace m p) :
    dualObj f A g C₀ C ζ u ν + (⟪β, dualViolation A m ζ u ν⟫ : EReal) ≤
      nodePrimalObj f A g C₀ C β := by
  let fStar := TauCeti.fenchelConjugate (innerₗ (PrimalSpace n)) (fun y ↦ (f y : EReal)) ζ
  let gStar := TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u
  let hStar := TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
    (nodeConstraintIndicator C₀ C) ν
  have hfStar_bot : fStar ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ (PrimalSpace n)) (EReal.coe_ne_top (f 0)) ζ
  rcases eq_or_ne (g β) ⊥ with hg_bot | hg_bot
  · have hgStar_top : gStar = ⊤ :=
      TauCeti.fenchelConjugate_eq_top_of_eq_bot (innerₗ (PrimalSpace p)) hg_bot u
    have hd_bot : dualObj f A g C₀ C ζ u ν = ⊥ :=
      ereal_neg_sub_sub_eq_bot_of_top (Or.inr (Or.inl hgStar_top))
    rw [hd_bot, EReal.bot_add]; exact bot_le
  rcases eq_or_ne (g β) ⊤ with hg_top | hg_top
  · have hp_top : nodePrimalObj f A g C₀ C β = ⊤ := by
      rw [nodePrimalObj, hg_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (nodeConstraintIndicator_ne_bot C₀ C _)]
    rw [hp_top]; exact le_top
  rcases eq_or_ne (nodeConstraintIndicator C₀ C (stackedIdOp m p β)) ⊤ with hh_top | hh_top
  · have hp_top : nodePrimalObj f A g C₀ C β = ⊤ := by
      rw [nodePrimalObj, hh_top,
        EReal.add_top_of_ne_bot (ereal_add_ne_bot (EReal.coe_ne_bot _) hg_bot)]
    rw [hp_top]; exact le_top
  have hgStar_bot : gStar ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ (PrimalSpace p)) hg_top u
  have hhStar_bot : hStar ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ (DualConstraintSpace m p)) hh_top ν
  by_cases htop : fStar = ⊤ ∨ gStar = ⊤ ∨ hStar = ⊤
  · have hd_bot : dualObj f A g C₀ C ζ u ν = ⊥ := ereal_neg_sub_sub_eq_bot_of_top htop
    rw [hd_bot, EReal.bot_add]; exact bot_le
  push Not at htop
  obtain ⟨hfStar_top, hgStar_top, hhStar_top⟩ := htop
  have h1 := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ (PrimalSpace n))
    (f := fun y ↦ (f y : EReal)) (x := A β) (y := ζ)
    (EReal.coe_ne_top (f (A β))) hfStar_top
  have h2 := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ (PrimalSpace p))
    (f := g) (x := β) (y := u) hg_top hgStar_top
  have h3 := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ (DualConstraintSpace m p))
    (f := nodeConstraintIndicator C₀ C) (x := stackedIdOp m p β) (y := ν)
    hh_top hhStar_top
  simp only [innerₗ_apply_apply, EReal.toReal_coe] at h1 h2 h3
  have hd_coe : dualObj f A g C₀ C ζ u ν =
      ((-fStar.toReal - gStar.toReal - hStar.toReal : ℝ) : EReal) := by
    change -fStar - gStar - hStar = _
    rw [← EReal.coe_toReal hfStar_top hfStar_bot,
      ← EReal.coe_toReal hgStar_top hgStar_bot,
      ← EReal.coe_toReal hhStar_top hhStar_bot,
      ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_sub]
    simp only [EReal.toReal_coe]
  have hp_coe : nodePrimalObj f A g C₀ C β =
      ((f (A β) + (g β).toReal +
        (nodeConstraintIndicator C₀ C (stackedIdOp m p β)).toReal : ℝ) : EReal) := by
    rw [nodePrimalObj, ← EReal.coe_toReal hg_top hg_bot,
      ← EReal.coe_toReal hh_top (nodeConstraintIndicator_ne_bot C₀ C _),
      ← EReal.coe_add, ← EReal.coe_add]
    simp only [EReal.toReal_coe]
  rw [hd_coe, hp_coe, ← EReal.coe_add, EReal.coe_le_coe_iff,
    inner_dualViolation_eq A β ζ u ν]
  linarith

/-- Weak duality `d⋆ ≤ p_N⋆` between the lifted Fenchel dual and the node relaxation. -/
theorem weak_duality {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p)) :
    dualOptimalValue f A g C₀ C ≤ nodeOptimalValue f A g C₀ C := by
  refine sSup_le ?_
  rintro _ ⟨ζ, u, ν, hV, rfl⟩
  refine le_sInf ?_
  rintro _ ⟨β, rfl⟩
  have h := dualObj_add_inner_dualViolation_le_nodePrimalObj f A g C₀ C β ζ u ν
  simpa [hV] using h

/-- KKT strong duality: any primal-dual KKT tuple attains both optima and closes the duality
gap `d⋆ = p_N⋆`. -/
theorem kkt_strong_duality {m n p : ℕ} {f : PrimalSpace n → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (A : PrimalSpace p →L[ℝ] PrimalSpace n)
    (g : PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) (βStar : PrimalSpace p)
    (ζStar : PrimalSpace n) (uStar : PrimalSpace p) (νStar : DualConstraintSpace m p)
    (hderiv : HasFDerivAt f (innerSL ℝ ζStar) (A βStar))
    (hu : uStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p)) g βStar)
    (hν : νStar ∈ TauCeti.subdifferential (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) (stackedIdOp m p βStar))
    (hV : dualViolation A m ζStar uStar νStar = 0) :
    nodePrimalObj f A g C₀ C βStar = dualObj f A g C₀ C ζStar uStar νStar ∧
      dualOptimalValue f A g C₀ C = nodeOptimalValue f A g C₀ C ∧
      IsMinOn (nodePrimalObj f A g C₀ C) Set.univ βStar ∧
      ∀ ζ u ν, dualViolation A m ζ u ν = 0 →
        dualObj f A g C₀ C ζ u ν ≤ dualObj f A g C₀ C ζStar uStar νStar := by
  have hfConj := TauCeti.fenchelConjugate_coe_grad_eq (g := fun _ ↦ ζStar) hf hderiv
  have hgConj : TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g uStar =
      (⟪βStar, uStar⟫ : EReal) - g βStar := by
    simpa [innerₗ_apply_apply] using
      TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ (PrimalSpace p)) hu
  have hhConj : TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
        (nodeConstraintIndicator C₀ C) νStar =
      (⟪stackedIdOp m p βStar, νStar⟫ : EReal) -
        nodeConstraintIndicator C₀ C (stackedIdOp m p βStar) := by
    simpa [innerₗ_apply_apply] using
      TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ (DualConstraintSpace m p)) hν
  have hg_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ (PrimalSpace p)) hu
  have hg_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ (PrimalSpace p)) hu
  have hh_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ (DualConstraintSpace m p)) hν
  have hh_bot := nodeConstraintIndicator_ne_bot C₀ C (stackedIdOp m p βStar)
  have hinner0 : ⟪A βStar, ζStar⟫ + ⟪βStar, uStar⟫ + ⟪stackedIdOp m p βStar, νStar⟫ = 0 := by
    rw [← inner_dualViolation_eq A βStar ζStar uStar νStar, hV, inner_zero_right]
  have hobj : nodePrimalObj f A g C₀ C βStar = dualObj f A g C₀ C ζStar uStar νStar := by
    rw [nodePrimalObj, dualObj, hfConj, hgConj, hhConj,
      ← EReal.coe_toReal hg_top hg_bot, ← EReal.coe_toReal hh_top hh_bot,
      ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_sub,
      ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    linarith
  have hd_le : dualObj f A g C₀ C ζStar uStar νStar ≤ dualOptimalValue f A g C₀ C :=
    le_sSup ⟨ζStar, uStar, νStar, hV, rfl⟩
  have hp_le : nodeOptimalValue f A g C₀ C ≤ nodePrimalObj f A g C₀ C βStar :=
    sInf_le ⟨βStar, rfl⟩
  have hgap : dualOptimalValue f A g C₀ C = nodeOptimalValue f A g C₀ C :=
    le_antisymm (weak_duality f A g C₀ C) (hp_le.trans (hobj.symm ▸ hd_le))
  have hmin : IsMinOn (nodePrimalObj f A g C₀ C) Set.univ βStar := fun β _ ↦ by
    rw [hobj]
    simpa [hV] using dualObj_add_inner_dualViolation_le_nodePrimalObj
      f A g C₀ C β ζStar uStar νStar
  have hmax : ∀ ζ u ν, dualViolation A m ζ u ν = 0 →
      dualObj f A g C₀ C ζ u ν ≤ dualObj f A g C₀ C ζStar uStar νStar := fun ζ u ν hV' ↦ by
    rw [← hobj]
    simpa [hV'] using dualObj_add_inner_dualViolation_le_nodePrimalObj f A g C₀ C βStar ζ u ν
  exact ⟨hobj, hgap, hmin, hmax⟩

/-! ### 4. Absorbing Dual Repair and Residual-Corrected Lower Bounds -/

/-- Repaired dual multiplier `ũ = -A† ζ - K† ν` enforcing `V(ζ, ũ, ν) = 0`. -/
noncomputable def repairedDualU {n p : ℕ} (A : PrimalSpace p →L[ℝ] PrimalSpace n)
    (m : ℕ) (ζ : PrimalSpace n) (ν : DualConstraintSpace m p) : PrimalSpace p :=
  -ContinuousLinearMap.adjoint A ζ - ContinuousLinearMap.adjoint (stackedIdOp m p) ν

/-- Repaired safe lower bound `LB_repair(ζ, ν) = d(ζ, ũ, ν)`. -/
noncomputable def lbRepair {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    (ζ : PrimalSpace n) (ν : DualConstraintSpace m p) : EReal :=
  dualObj f A g C₀ C ζ (repairedDualU A m ζ ν) ν

/-- Substituting `repairedDualU A m ζ ν` eliminates the dual equality violation. -/
@[simp]
theorem dualViolation_repairedDualU {n p : ℕ} (A : PrimalSpace p →L[ℝ] PrimalSpace n)
    (m : ℕ) (ζ : PrimalSpace n) (ν : DualConstraintSpace m p) :
    dualViolation A m ζ (repairedDualU A m ζ ν) ν = 0 := by
  simp [dualViolation, repairedDualU, sub_eq_add_neg]

/-- `lbRepair` is always bounded above by `dualOptimalValue`. -/
theorem lbRepair_le_dualOptimalValue {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    (ζ : PrimalSpace n) (ν : DualConstraintSpace m p) :
    lbRepair f A g C₀ C ζ ν ≤ dualOptimalValue f A g C₀ C :=
  le_sSup ⟨ζ, repairedDualU A m ζ ν, ν, dualViolation_repairedDualU A m ζ ν, rfl⟩

/-- Equivalent reduced dual obtained by eliminating `u = -A† ζ - K† ν`. -/
theorem reduced_dual_eq_dualOptimalValue {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p)) :
    sSup {val | ∃ ζ ν, val = lbRepair f A g C₀ C ζ ν} =
      dualOptimalValue f A g C₀ C := by
  congr 1
  ext val
  constructor
  · rintro ⟨ζ, ν, rfl⟩
    exact ⟨ζ, repairedDualU A m ζ ν, ν, dualViolation_repairedDualU A m ζ ν, rfl⟩
  · rintro ⟨ζ, u, ν, hV, rfl⟩
    have hu : u = repairedDualU A m ζ ν := by
      have hV' : ContinuousLinearMap.adjoint A ζ + u +
          ContinuousLinearMap.adjoint (stackedIdOp m p) ν = 0 := hV
      calc u = (ContinuousLinearMap.adjoint A ζ + u +
              ContinuousLinearMap.adjoint (stackedIdOp m p) ν) -
            ContinuousLinearMap.adjoint A ζ -
            ContinuousLinearMap.adjoint (stackedIdOp m p) ν := by abel
        _ = 0 - ContinuousLinearMap.adjoint A ζ -
            ContinuousLinearMap.adjoint (stackedIdOp m p) ν := by rw [hV']
        _ = repairedDualU A m ζ ν := by simp [repairedDualU, sub_eq_add_neg]
    exact ⟨ζ, ν, by simp [lbRepair, hu]⟩

/-- Indexed-supremum form of the reduced dual. -/
theorem dualOptimalValue_eq_iSup {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p)) :
    dualOptimalValue f A g C₀ C = ⨆ ζ, ⨆ ν, lbRepair f A g C₀ C ζ ν := by
  rw [← reduced_dual_eq_dualOptimalValue]
  refine le_antisymm ?_ ?_
  · exact sSup_le fun _ ⟨ζ, ν, hEq⟩ ↦ hEq ▸ le_iSup_of_le ζ (le_iSup_of_le ν le_rfl)
  · exact iSup_le fun ζ ↦ iSup_le fun ν ↦ le_sSup ⟨ζ, ν, rfl⟩

private lemma dualObj_ne_top_and_ne_bot {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    (ζ : PrimalSpace n) (u : PrimalSpace p) (ν : DualConstraintSpace m p)
    (hg_bot : TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u ≠ ⊥)
    (hh_bot : TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) ν ≠ ⊥)
    (hf_top : TauCeti.fenchelConjugate (innerₗ (PrimalSpace n)) (fun y ↦ (f y : EReal)) ζ ≠ ⊤)
    (hg_top : TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u ≠ ⊤)
    (hh_top : TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) ν ≠ ⊤) :
    dualObj f A g C₀ C ζ u ν ≠ ⊤ ∧ dualObj f A g C₀ C ζ u ν ≠ ⊥ := by
  have hf_bot : TauCeti.fenchelConjugate (innerₗ (PrimalSpace n))
      (fun y ↦ (f y : EReal)) ζ ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ (PrimalSpace n)) (EReal.coe_ne_top (f 0)) ζ
  rw [dualObj, ← EReal.coe_toReal hf_top hf_bot, ← EReal.coe_toReal hg_top hg_bot,
    ← EReal.coe_toReal hh_top hh_bot, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_sub]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- Proposition (Absorbing repair): `repairedDualU` satisfies the dual equality, `lbRepair`
provides a valid lower bound `lbRepair ≤ dualOptimalValue ≤ nodeOptimalValue`, and `lbRepair` is
finite whenever the three conjugate terms are finite. -/
theorem proposition_absorbing_repair {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) {g : PrimalSpace p → EReal}
    (hg : TauCeti.IsProper g) {C₀ : Set (PrimalSpace p)}
    {C : Fin m → Set (PrimalSpace p)} (hfeas : {β | nodeFeasible C₀ C β}.Nonempty)
    (ζ : PrimalSpace n) (ν : DualConstraintSpace m p)
    (hf_top : TauCeti.fenchelConjugate (innerₗ (PrimalSpace n)) (fun y ↦ (f y : EReal)) ζ ≠ ⊤)
    (hg_top : TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g
      (repairedDualU A m ζ ν) ≠ ⊤)
    (hh_top : TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) ν ≠ ⊤) :
    dualViolation A m ζ (repairedDualU A m ζ ν) ν = 0 ∧
      lbRepair f A g C₀ C ζ ν ≤ dualOptimalValue f A g C₀ C ∧
      dualOptimalValue f A g C₀ C ≤ nodeOptimalValue f A g C₀ C ∧
      lbRepair f A g C₀ C ζ ν ≠ ⊤ ∧ lbRepair f A g C₀ C ζ ν ≠ ⊥ := by
  obtain ⟨β₀, hβ₀⟩ := hfeas
  have hne : (C₀ ∩ ⋂ i, C i).Nonempty := ⟨β₀, (nodeFeasible_iff_mem_inter C₀ C β₀).1 hβ₀⟩
  have hg_bot : TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g
      (repairedDualU A m ζ ν) ≠ ⊥ :=
    hg.fenchelConjugate_ne_bot (innerₗ (PrimalSpace p)) _
  have hh_bot : TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) ν ≠ ⊥ :=
    (isProper_nodeConstraintIndicator hne).fenchelConjugate_ne_bot
      (innerₗ (DualConstraintSpace m p)) _
  obtain ⟨htop, hbot⟩ := dualObj_ne_top_and_ne_bot f A g C₀ C ζ (repairedDualU A m ζ ν) ν
    hg_bot hh_bot hf_top hg_top hh_top
  exact ⟨dualViolation_repairedDualU A m ζ ν, lbRepair_le_dualOptimalValue f A g C₀ C ζ ν,
    weak_duality f A g C₀ C, htop, hbot⟩

/-- Explicit upper bound `g⋆(u) ≤ R_g ‖u‖ - g_min` when `dom g` is bounded in norm by `R_g`
and `g` is bounded below by `g_min`. -/
theorem fenchelConjugate_le_of_bounded_domain {p : ℕ} {g : PrimalSpace p → EReal}
    (hg : TauCeti.IsProper g) {Rg gMin : ℝ}
    (hbound : ∀ β, g β ≠ ⊤ → ‖β‖ ≤ Rg ∧ (gMin : EReal) ≤ g β) (u : PrimalSpace p) :
    TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u ≤ ((Rg * ‖u‖ - gMin : ℝ) : EReal) := by
  refine TauCeti.fenchelConjugate_le _ fun β ↦ ?_
  by_cases hβ : g β = ⊤
  · rw [hβ, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]; exact bot_le
  · obtain ⟨hnorm, hgmin⟩ := hbound β hβ
    have hbot : g β ≠ ⊥ := hg.ne_bot β
    rw [← EReal.coe_toReal hβ hbot] at hgmin ⊢
    rw [EReal.coe_le_coe_iff] at hgmin
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hcs : ⟪β, u⟫ ≤ Rg * ‖u‖ :=
      (real_inner_le_norm β u).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg u))
    linarith

/-- Full-domain conjugate finiteness (`dom g⋆ = ℝ^p`) when `g` is proper, has norm-bounded
effective domain, and is bounded below on its domain. -/
theorem fenchelConjugate_ne_top_of_bounded_domain {p : ℕ} {g : PrimalSpace p → EReal}
    (hg : TauCeti.IsProper g)
    (hbound : ∃ Rg ≥ 0, ∃ gMin : ℝ, ∀ β, g β ≠ ⊤ → ‖β‖ ≤ Rg ∧ (gMin : EReal) ≤ g β) :
    ∀ u : PrimalSpace p, TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u ≠ ⊤ := by
  obtain ⟨Rg, _, gMin, h⟩ := hbound
  intro u
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (fenchelConjugate_le_of_bounded_domain hg h u)

/-- Residual-corrected lower bound `LB_violation(ζ, u, ν) = d(ζ, u, ν) - σ_D(-V(ζ, u, ν))`. -/
noncomputable def lbViolation {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    (D : Set (PrimalSpace p)) (ζ : PrimalSpace n) (u : PrimalSpace p)
    (ν : DualConstraintSpace m p) : EReal :=
  dualObj f A g C₀ C ζ u ν - supportFun D (-dualViolation A m ζ u ν)

/-- Soundness of the residual-corrected lower bound `lbViolation ≤ nodeOptimalValue`. -/
theorem lbViolation_le_nodeOptimalValue {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    {D : Set (PrimalSpace p)} (hD : D.Nonempty)
    (hsub : {β | nodePrimalObj f A g C₀ C β ≠ ⊤} ⊆ D)
    (ζ : PrimalSpace n) (u : PrimalSpace p) (ν : DualConstraintSpace m p) :
    lbViolation f A g C₀ C D ζ u ν ≤ nodeOptimalValue f A g C₀ C := by
  refine le_sInf ?_
  rintro _ ⟨β, rfl⟩
  by_cases hβ : nodePrimalObj f A g C₀ C β = ⊤
  · rw [hβ]; exact le_top
  have hβD : β ∈ D := hsub hβ
  have hlag := dualObj_add_inner_dualViolation_le_nodePrimalObj f A g C₀ C β ζ u ν
  let V := dualViolation A m ζ u ν
  let s := supportFun D (-V)
  have hs_bot : s ≠ ⊥ := supportFun_ne_bot hD (-V)
  rcases eq_or_ne s ⊤ with hs_top | hs_top
  · change dualObj f A g C₀ C ζ u ν - s ≤ nodePrimalObj f A g C₀ C β
    rw [hs_top, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]; exact bot_le
  have hs_le : ((-⟪β, V⟫ : ℝ) : EReal) ≤ s := by
    simpa [s, inner_neg_right] using le_supportFun hβD (v := -V)
  rw [← EReal.coe_toReal hs_top hs_bot, EReal.coe_le_coe_iff] at hs_le
  have hle_coe : ((-s.toReal : ℝ) : EReal) ≤ (⟪β, V⟫ : EReal) :=
    EReal.coe_le_coe_iff.2 (by linarith)
  change dualObj f A g C₀ C ζ u ν - s ≤ nodePrimalObj f A g C₀ C β
  rw [← EReal.coe_toReal hs_top hs_bot, sub_eq_add_neg, ← EReal.coe_neg]
  exact (add_le_add le_rfl hle_coe).trans hlag

/-- Proposition (Residual correction): `lbViolation` is a valid lower bound on
`nodeOptimalValue` and is finite whenever the conjugates and support penalty are finite. -/
theorem proposition_residual_correction {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) {g : PrimalSpace p → EReal}
    (hg : TauCeti.IsProper g) {C₀ : Set (PrimalSpace p)}
    {C : Fin m → Set (PrimalSpace p)} (hfeas : {β | nodeFeasible C₀ C β}.Nonempty)
    {D : Set (PrimalSpace p)} (hD : D.Nonempty)
    (hsub : {β | nodePrimalObj f A g C₀ C β ≠ ⊤} ⊆ D)
    (ζ : PrimalSpace n) (u : PrimalSpace p) (ν : DualConstraintSpace m p)
    (hf_top : TauCeti.fenchelConjugate (innerₗ (PrimalSpace n)) (fun y ↦ (f y : EReal)) ζ ≠ ⊤)
    (hg_top : TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u ≠ ⊤)
    (hh_top : TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) ν ≠ ⊤)
    (hs_top : supportFun D (-dualViolation A m ζ u ν) ≠ ⊤) :
    lbViolation f A g C₀ C D ζ u ν ≤ nodeOptimalValue f A g C₀ C ∧
      lbViolation f A g C₀ C D ζ u ν ≠ ⊤ ∧
      lbViolation f A g C₀ C D ζ u ν ≠ ⊥ := by
  obtain ⟨β₀, hβ₀⟩ := hfeas
  have hne : (C₀ ∩ ⋂ i, C i).Nonempty := ⟨β₀, (nodeFeasible_iff_mem_inter C₀ C β₀).1 hβ₀⟩
  have hg_bot : TauCeti.fenchelConjugate (innerₗ (PrimalSpace p)) g u ≠ ⊥ :=
    hg.fenchelConjugate_ne_bot (innerₗ (PrimalSpace p)) u
  have hh_bot : TauCeti.fenchelConjugate (innerₗ (DualConstraintSpace m p))
      (nodeConstraintIndicator C₀ C) ν ≠ ⊥ :=
    (isProper_nodeConstraintIndicator hne).fenchelConjugate_ne_bot
      (innerₗ (DualConstraintSpace m p)) ν
  obtain ⟨hd_top, hd_bot⟩ :=
    dualObj_ne_top_and_ne_bot f A g C₀ C ζ u ν hg_bot hh_bot hf_top hg_top hh_top
  have hs_bot : supportFun D (-dualViolation A m ζ u ν) ≠ ⊥ :=
    supportFun_ne_bot hD (-dualViolation A m ζ u ν)
  refine ⟨lbViolation_le_nodeOptimalValue f A g C₀ C hD hsub ζ u ν, ?_⟩
  rw [lbViolation, ← EReal.coe_toReal hd_top hd_bot,
    ← EReal.coe_toReal hs_top hs_bot, ← EReal.coe_sub]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

/-- Coordinatewise formula for `lbViolation` over a finite coordinate box `∏ j, [L j, U j]`. -/
theorem lbViolation_nodeBox_of_coe {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    (L U : Fin p → ℝ) (hLU : ∀ j, L j ≤ U j)
    (ζ : PrimalSpace n) (u : PrimalSpace p) (ν : DualConstraintSpace m p) :
    lbViolation f A g C₀ C
        (nodeBox Set.univ (fun j ↦ (L j : EReal)) (fun j ↦ (U j : EReal))) ζ u ν =
      dualObj f A g C₀ C ζ u ν -
        ((∑ j : Fin p,
          max (L j * (-dualViolation A m ζ u ν) j)
            (U j * (-dualViolation A m ζ u ν) j) : ℝ) : EReal) := by
  rw [lbViolation, supportFun_nodeBox_of_coe hLU]

/-! ### 5. Matrix-Free Conjugate and Quadratic-Loss Conjugate Formula -/

/-- Matrix-free Fenchel conjugate evaluation at a gradient: if `f : H → ℝ` is globally convex
and has gradient `ζ` at `y`, then `f⋆(ζ) = ⟪ζ, y⟫ - f(y)`. -/
theorem fenchelConjugate_grad_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {y ζ : H} (hf : ConvexOn ℝ Set.univ f)
    (hd : HasFDerivAt f (innerSL ℝ ζ) y) :
    TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) ζ =
      ((⟪ζ, y⟫ - f y : ℝ) : EReal) := by
  rw [real_inner_comm y ζ]
  exact TauCeti.fenchelConjugate_coe_grad_eq (g := fun _ ↦ ζ) hf hd

/-- Quadratic loss `quadLoss W b y = (1 / 2) ⟪y, W y⟫ - ⟪b, y⟫`. -/
noncomputable def quadLoss {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : H →L[ℝ] H) (b y : H) : ℝ :=
  (1 / 2 : ℝ) * ⟪y, W y⟫ - ⟪b, y⟫

/-- Fréchet derivative of `quadLoss W b` at `y` when `W` is symmetric:
`∇(quadLoss W b)(y) = W y - b`. -/
theorem hasFDerivAt_quadLoss {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : H →L[ℝ] H} (hW : W.IsSymmetric) (b y : H) :
    HasFDerivAt (quadLoss W b) (innerSL ℝ (W y - b)) y := by
  have hquad : HasFDerivAt (fun z : H ↦ (1 / 2 : ℝ) * ⟪z, W z⟫) (innerSL ℝ (W y)) y := by
    have h1 := (hasFDerivAt_id (𝕜 := ℝ) y).inner ℝ (W.hasFDerivAt)
    have h2 := h1.const_mul (1 / 2 : ℝ)
    have hder : (1 / 2 : ℝ) • ((fderivInnerCLM ℝ (id y, W y)).comp
        ((ContinuousLinearMap.id ℝ H).prod W)) = innerSL ℝ (W y) := by
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        innerSL_apply_apply, smul_eq_mul, id_eq]
      have hsym : ⟪W v, y⟫ = ⟪v, W y⟫ := hW v y
      rw [real_inner_comm (W v) y, hsym, real_inner_comm (W y) v]
      ring
    rwa [hder] at h2
  have hlin : HasFDerivAt (fun z : H ↦ ⟪b, z⟫) (innerSL ℝ b) y := (innerSL ℝ b).hasFDerivAt
  have hsub := hquad.sub hlin
  have hder : innerSL ℝ (W y) - innerSL ℝ b = innerSL ℝ (W y - b) := by ext v; simp
  rwa [hder] at hsub

/-- Global convexity of `quadLoss W b` when `W` is positive semidefinite (`W.IsPositive`). -/
theorem convexOn_quadLoss {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : H →L[ℝ] H} (hW : W.IsPositive) (b : H) :
    ConvexOn ℝ Set.univ (quadLoss W b) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  have hpos : 0 ≤ (1 / 2 : ℝ) * (s * t) * ⟪x - y, W (x - y)⟫ :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hs ht)) (hW.inner_nonneg_right (x - y))
  have hid : s * quadLoss W b x + t * quadLoss W b y - quadLoss W b (s • x + t • y) =
      (1 / 2 : ℝ) * (s * t) * ⟪x - y, W (x - y)⟫ := by
    simp only [quadLoss, map_add, map_smul, map_sub, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, conj_trivial]
    have hsym : ⟪y, W x⟫ = ⟪W y, x⟫ := (hW.isSymmetric y x).symm
    have hs1 : s ^ 2 = s - s * t := by rw [sq]; linear_combination s * hst
    have ht1 : t ^ 2 = t - s * t := by rw [sq]; linear_combination t * hst
    rw [hsym]
    ring_nf
    rw [hs1, ht1]
    ring
  simp only [smul_eq_mul]
  linarith

/-- Matrix-free conjugate of `quadLoss W b` at `ζ = W y - b`, in both `y`-quadratic and
`ζ + b` inner-product forms. -/
theorem fenchelConjugate_quadLoss_grad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {W : H →L[ℝ] H} (hW : W.IsPositive) (b y : H) :
    TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (quadLoss W b z : EReal)) (W y - b) =
        (((1 / 2 : ℝ) * ⟪y, W y⟫ : ℝ) : EReal) ∧
      TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (quadLoss W b z : EReal)) (W y - b) =
        (((1 / 2 : ℝ) * ⟪y, (W y - b) + b⟫ : ℝ) : EReal) := by
  have hgrad := fenchelConjugate_grad_eq (convexOn_quadLoss hW b)
    (hasFDerivAt_quadLoss hW.isSymmetric b y)
  have hval1 : ⟪W y - b, y⟫ - quadLoss W b y = (1 / 2 : ℝ) * ⟪y, W y⟫ := by
    simp only [quadLoss, inner_sub_left, real_inner_comm]; ring
  have hval2 : (1 / 2 : ℝ) * ⟪y, W y⟫ = (1 / 2 : ℝ) * ⟪y, (W y - b) + b⟫ := by simp
  rw [hgrad, hval1]
  exact ⟨rfl, by rw [hval2]⟩

/-- Spectral Moore–Penrose pseudoinverse of a positive self-adjoint operator `W` on a
finite-dimensional real inner product space. -/
noncomputable def posOpPinv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {W : H →L[ℝ] H} (hW : W.IsPositive) : H →L[ℝ] H :=
  let bW := hW.isSymmetric.eigenvectorBasis rfl
  let lam := hW.isSymmetric.eigenvalues rfl
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ bW.repr.symm (WithLp.toLp 2
        (fun i ↦ if lam i = 0 then 0 else bW.repr x i / lam i))
      map_add' := fun x₁ x₂ ↦ by
        apply bW.repr.injective; ext i
        simp only [LinearIsometryEquiv.apply_symm_apply, PiLp.toLp_apply, map_add, PiLp.add_apply]
        split_ifs <;> simp [add_div]
      map_smul' := fun c x ↦ by
        apply bW.repr.injective; ext i
        simp only [LinearIsometryEquiv.apply_symm_apply, PiLp.toLp_apply, map_smul,
          PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp [mul_div_assoc] }

private lemma posOpPinv_repr_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {W : H →L[ℝ] H} (hW : W.IsPositive) (x : H)
    (i : Fin (Module.finrank ℝ H)) :
    (hW.isSymmetric.eigenvectorBasis rfl).repr (posOpPinv hW x) i =
      if hW.isSymmetric.eigenvalues rfl i = 0 then 0
      else (hW.isSymmetric.eigenvectorBasis rfl).repr x i /
        hW.isSymmetric.eigenvalues rfl i := by
  simp [posOpPinv]

private lemma mem_range_toLinearMap_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {W : H →L[ℝ] H}
    (hW : W.IsPositive) (v : H) :
    v ∈ LinearMap.range W.toLinearMap ↔
      ∀ i : Fin (Module.finrank ℝ H),
        hW.isSymmetric.eigenvalues rfl i = 0 →
          (hW.isSymmetric.eigenvectorBasis rfl).repr v i = 0 := by
  let bW := hW.isSymmetric.eigenvectorBasis rfl
  constructor
  · rintro ⟨y, rfl⟩ i hi
    change bW.repr (W.toLinearMap y) i = 0
    rw [hW.isSymmetric.eigenvectorBasis_apply_self_apply rfl y i]; simp [hi]
  · intro hv
    refine ⟨posOpPinv hW v, ?_⟩
    apply bW.repr.injective; ext i
    change bW.repr (W.toLinearMap (posOpPinv hW v)) i = bW.repr v i
    rw [hW.isSymmetric.eigenvectorBasis_apply_self_apply rfl (posOpPinv hW v) i]
    dsimp only [bW]; rw [posOpPinv_repr_apply hW v i]
    split_ifs with hi
    · simp [hv i hi]
    · exact mul_div_cancel₀ _ hi

/-- On `LinearMap.range W.toLinearMap`, `posOpPinv hW` is a right inverse of `W`. -/
theorem apply_posOpPinv_of_mem_range {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {W : H →L[ℝ] H}
    (hW : W.IsPositive) {v : H} (hv : v ∈ LinearMap.range W.toLinearMap) :
    W (posOpPinv hW v) = v := by
  let bW := hW.isSymmetric.eigenvectorBasis rfl
  have hcoord := (mem_range_toLinearMap_iff hW v).1 hv
  apply bW.repr.injective; ext i
  change bW.repr (W.toLinearMap (posOpPinv hW v)) i = bW.repr v i
  rw [hW.isSymmetric.eigenvectorBasis_apply_self_apply rfl (posOpPinv hW v) i]
  dsimp only [bW]; rw [posOpPinv_repr_apply hW v i]
  split_ifs with hi
  · simp [hcoord i hi]
  · exact mul_div_cancel₀ _ hi

/-- The pseudoinverse `posOpPinv hW` is itself positive semidefinite. -/
theorem isPositive_posOpPinv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {W : H →L[ℝ] H} (hW : W.IsPositive) :
    (posOpPinv hW).IsPositive := by
  let bW := hW.isSymmetric.eigenvectorBasis rfl
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪posOpPinv hW x, y⟫ = ⟪x, posOpPinv hW y⟫
    rw [← bW.repr.inner_map_map (posOpPinv hW x) y,
      ← bW.repr.inner_map_map x (posOpPinv hW y), PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]; dsimp only [bW]
    rw [posOpPinv_repr_apply hW x i, posOpPinv_repr_apply hW y i]
    split_ifs <;> ring
  · change 0 ≤ ⟪posOpPinv hW x, x⟫
    rw [← bW.repr.inner_map_map (posOpPinv hW x) x, PiLp.inner_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]; dsimp only [bW]
    rw [posOpPinv_repr_apply hW x i]
    split_ifs
    · simp
    · have hlam : 0 ≤ hW.isSymmetric.eigenvalues rfl i :=
        hW.toLinearMap.nonneg_eigenvalues rfl i
      have hsq : bW.repr x i * (bW.repr x i / hW.isSymmetric.eigenvalues rfl i) =
          (bW.repr x i) ^ 2 / hW.isSymmetric.eigenvalues rfl i := by ring
      dsimp only [bW] at hsq; rw [hsq]
      exact div_nonneg (sq_nonneg _) hlam

/-- Closed-form pseudoinverse formula `(quadLoss W b)⋆(ζ) = (1 / 2) ⟪ζ + b, W†(ζ + b)⟫`
when `ζ + b ∈ range W` in finite dimensions. -/
theorem fenchelConjugate_quadLoss_of_mem_range {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {W : H →L[ℝ] H}
    (hW : W.IsPositive) (b ζ : H) (hv : ζ + b ∈ LinearMap.range W.toLinearMap) :
    TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (quadLoss W b z : EReal)) ζ =
      (((1 / 2 : ℝ) * ⟪ζ + b, posOpPinv hW (ζ + b)⟫ : ℝ) : EReal) := by
  let y := posOpPinv hW (ζ + b)
  have hy : W y - b = ζ := by rw [apply_posOpPinv_of_mem_range hW hv, add_sub_cancel_right]
  have hgrad := (fenchelConjugate_quadLoss_grad hW b y).2
  rw [hy] at hgrad
  rw [hgrad, real_inner_comm (ζ + b) y]

/-- Off `range W`, the Fenchel conjugate of `quadLoss W b` takes the value `⊤`. -/
theorem fenchelConjugate_quadLoss_of_notMem_range {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {W : H →L[ℝ] H}
    (hW : W.IsPositive) (b ζ : H) (hv : ζ + b ∉ LinearMap.range W.toLinearMap) :
    TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (quadLoss W b z : EReal)) ζ = ⊤ := by
  let bW := hW.isSymmetric.eigenvectorBasis rfl
  have hnot := (mem_range_toLinearMap_iff hW (ζ + b)).not.1 hv
  push Not at hnot
  obtain ⟨i₀, hlam, hc⟩ := hnot
  set c : ℝ := bW.repr (ζ + b) i₀
  let u₀ : H := bW i₀
  have hWu₀ : W u₀ = 0 := by
    have heig := hW.isSymmetric.apply_eigenvectorBasis rfl i₀
    change W u₀ = hW.isSymmetric.eigenvalues rfl i₀ • u₀ at heig
    rw [heig, hlam, zero_smul]
  have hu₀_inner : ⟪ζ + b, u₀⟫ = c := by
    rw [real_inner_comm, ← bW.repr_apply_apply (ζ + b) i₀]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have habove : ∀ M : ℝ,
      (M : EReal) ≤ TauCeti.fenchelConjugate (innerₗ H)
        (fun z ↦ (quadLoss W b z : EReal)) ζ := by
    intro M
    let t : ℝ := (M + 1) / c ^ 2
    let y : H := (t * c) • u₀
    have hWy : W y = 0 := by simp [y, map_smul, hWu₀]
    have hval : ⟪y, ζ⟫ - quadLoss W b y = M + 1 := by
      rw [quadLoss, hWy, inner_zero_right, mul_zero, zero_sub, sub_neg_eq_add,
        real_inner_comm ζ y, ← inner_add_left, real_inner_smul_right, hu₀_inner]
      calc (t * c) * c = t * c ^ 2 := by ring
        _ = M + 1 := div_mul_cancel₀ _ hc2.ne'
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ H)
      (fun z ↦ (quadLoss W b z : EReal)) y ζ
    rw [innerₗ_apply_apply, ← EReal.coe_sub, hval] at hle
    exact (EReal.coe_le_coe_iff.2 (by linarith)).trans hle
  induction h : TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (quadLoss W b z : EReal)) ζ with
  | top => rfl
  | bot =>
    exact absurd h (TauCeti.fenchelConjugate_ne_bot (innerₗ H)
      (EReal.coe_ne_top (quadLoss W b 0)) ζ)
  | coe M =>
    have hM := habove (M + 1)
    rw [h, EReal.coe_le_coe_iff] at hM
    linarith

/-! ### 6. Branch-and-Bound Pruning, Segment Repair, and Early Termination -/

/-- Convex-combination primal segment repair `(1 - α) • β + α • aN`. -/
noncomputable def primalSegmentRepair {p : ℕ} (β aN : PrimalSpace p) (α : ℝ) : PrimalSpace p :=
  (1 - α) • β + α • aN

/-- At `α = 1`, `primalSegmentRepair β aN 1 = aN` is node feasible whenever `aN` is
node feasible. -/
theorem mem_nodeFeasible_primalSegmentRepair_one {m p : ℕ}
    {C₀ : Set (PrimalSpace p)} {C : Fin m → Set (PrimalSpace p)}
    (β : PrimalSpace p) {aN : PrimalSpace p} (haN : nodeFeasible C₀ C aN) :
    nodeFeasible C₀ C (primalSegmentRepair β aN 1) := by
  simpa [primalSegmentRepair] using haN

/-- Convexity persistence along the primal repair segment: if `C₀` and each `C i` are convex
and `primalSegmentRepair β aN α₀` is node feasible, then `primalSegmentRepair β aN α` is
node feasible for every `α ∈ [α₀, 1]`. -/
theorem mem_nodeFeasible_primalSegmentRepair_of_le {m p : ℕ}
    {C₀ : Set (PrimalSpace p)} {C : Fin m → Set (PrimalSpace p)}
    (hC₀ : Convex ℝ C₀) (hC : ∀ i, Convex ℝ (C i))
    {β aN : PrimalSpace p} (haN : nodeFeasible C₀ C aN) {α₀ α : ℝ}
    (hα₀ : nodeFeasible C₀ C (primalSegmentRepair β aN α₀))
    (hle : α₀ ≤ α) (hα1 : α ≤ 1) :
    nodeFeasible C₀ C (primalSegmentRepair β aN α) := by
  rcases eq_or_lt_of_le (hle.trans hα1) with hEq1 | hlt
  · have hEq : α = 1 := le_antisymm hα1 (hEq1 ▸ hle)
    subst hEq; exact mem_nodeFeasible_primalSegmentRepair_one β haN
  · have hpos : 0 < 1 - α₀ := sub_pos.2 hlt
    let t : ℝ := (1 - α) / (1 - α₀)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hα1) hpos.le
    have ht1 : 0 ≤ 1 - t := by rw [sub_nonneg, div_le_one hpos]; linarith
    have hcomb : primalSegmentRepair β aN α =
        t • primalSegmentRepair β aN α₀ + (1 - t) • aN := by
      have ht_mul : t * (1 - α₀) = 1 - α := div_mul_cancel₀ _ hpos.ne'
      ext j
      simp only [primalSegmentRepair, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc (1 - α) * β j + α * aN j
          = (t * (1 - α₀)) * β j + (1 - t * (1 - α₀)) * aN j := by rw [ht_mul]; ring
        _ = t * ((1 - α₀) * β j + α₀ * aN j) + (1 - t) * aN j := by ring
    rw [hcomb]
    exact ⟨hC₀ hα₀.1 haN.1 ht0 ht1 (add_sub_cancel t 1),
      fun i ↦ hC i (hα₀.2 i) (haN.2 i) ht0 ht1 (add_sub_cancel t 1)⟩

/-- Existence of the minimum feasible segment parameter `α⋆ ∈ [0, 1]` for full-block primal
repair when the constraint sets are closed and `aN` is node feasible. -/
theorem exists_min_primalSegmentRepair_coeff {m p : ℕ}
    {C₀ : Set (PrimalSpace p)} {C : Fin m → Set (PrimalSpace p)}
    (hC₀_closed : IsClosed C₀) (hC_closed : ∀ i, IsClosed (C i))
    (β aN : PrimalSpace p) (haN : nodeFeasible C₀ C aN) :
    let S : Set ℝ := {α ∈ Set.Icc (0 : ℝ) 1 | nodeFeasible C₀ C (primalSegmentRepair β aN α)}
    sInf S ∈ S ∧ ∀ α ∈ S, sInf S ≤ α := by
  intro S
  have h1 : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, mem_nodeFeasible_primalSegmentRepair_one β haN⟩
  have hcont : Continuous (fun α : ℝ ↦ primalSegmentRepair β aN α) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hfeas_closed : IsClosed {α : ℝ | nodeFeasible C₀ C (primalSegmentRepair β aN α)} := by
    have heq : {α : ℝ | nodeFeasible C₀ C (primalSegmentRepair β aN α)} =
        ((fun α ↦ primalSegmentRepair β aN α) ⁻¹' C₀) ∩
          ⋂ i : Fin m, ((fun α ↦ primalSegmentRepair β aN α) ⁻¹' C i) := by
      ext α; simp [nodeFeasible]
    rw [heq]
    exact (hC₀_closed.preimage hcont).inter (isClosed_iInter fun i ↦ (hC_closed i).preimage hcont)
  have hS_closed : IsClosed S := isClosed_Icc.inter hfeas_closed
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
  exact ⟨hS_closed.csInf_mem ⟨1, h1⟩ hS_bdd, fun _ h ↦ csInf_le hS_bdd h⟩

/-- Any node-feasible primal segment point yields a finite upper bound on `nodeOptimalValue`
when `g` is convex and finite at both endpoints. -/
theorem safeUpperBound_ge_nodeOptimalValue {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) {g : PrimalSpace p → EReal}
    (hg_conv : Convex ℝ {qr : PrimalSpace p × ℝ | g qr.1 ≤ qr.2})
    (hg_bot : ∀ x, g x ≠ ⊥) (C₀ : Set (PrimalSpace p))
    (C : Fin m → Set (PrimalSpace p)) {β aN : PrimalSpace p}
    (hgβ : g β ≠ ⊤) (hga : g aN ≠ ⊤) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hfeas : nodeFeasible C₀ C (primalSegmentRepair β aN α)) :
    let βRep := primalSegmentRepair β aN α
    let ub : EReal := (f (A βRep) : EReal) + g βRep
    nodeOptimalValue f A g C₀ C ≤ ub ∧ ub ≠ ⊤ ∧ ub ≠ ⊥ := by
  intro βRep ub
  have hind : nodeConstraintIndicator C₀ C (stackedIdOp m p βRep) = 0 :=
    (nodeConstraintIndicator_stackedIdOp_eq_zero_iff C₀ C βRep).2 hfeas
  have hle : nodeOptimalValue f A g C₀ C ≤ ub := by
    have hobj : ub = nodePrimalObj f A g C₀ C βRep := by simp [ub, nodePrimalObj, hind]
    rw [hobj]; exact sInf_le ⟨βRep, rfl⟩
  have hcomb : g βRep ≤ (((1 - α) * (g β).toReal + α * (g aN).toReal : ℝ) : EReal) :=
    TauCeti.le_coe_of_convex_epigraph hg_conv hgβ hga (sub_nonneg.2 hα1) hα0 (sub_add_cancel 1 α)
  have hgRep_top : g βRep ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb
  exact ⟨hle, EReal.add_ne_top (EReal.coe_ne_top _) hgRep_top,
    ereal_add_ne_bot (EReal.coe_ne_bot _) (hg_bot βRep)⟩

/-- Branch-and-bound node pruning rule: if a safe lower bound `lb ≤ nodeOptimalValue` satisfies
`uIncum ≤ lb`, then no MINLP-feasible solution in the node box `C₀` can strictly improve
upon the incumbent `uIncum`. -/
theorem prune_of_safeLowerBound_ge_incumbent {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (J : Set (Fin p)) (h : Fin m → PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) {lb uIncum : EReal}
    (hlb : lb ≤ nodeOptimalValue f A g C₀ (fun i ↦ {β | h i β ≤ 0})) (hge : uIncum ≤ lb) :
    uIncum ≤ nodeOptimalValue f A g C₀ (fun i ↦ {β | h i β ≤ 0}) ∧
      ∀ β ∈ C₀, minlpFeasible J h β → uIncum ≤ (f (A β) : EReal) + g β := by
  have hu_node : uIncum ≤ nodeOptimalValue f A g C₀ (fun i ↦ {β | h i β ≤ 0}) := hge.trans hlb
  refine ⟨hu_node, fun β hβ₀ ⟨hh, _⟩ ↦ ?_⟩
  have hind : nodeConstraintIndicator C₀ (fun i ↦ {β | h i β ≤ 0}) (stackedIdOp m p β) = 0 :=
    (nodeConstraintIndicator_stackedIdOp_eq_zero_iff C₀ _ β).2 ⟨hβ₀, hh⟩
  have hnode_le : nodeOptimalValue f A g C₀ (fun i ↦ {β | h i β ≤ 0}) ≤
      (f (A β) : EReal) + g β := by
    have hobj : (f (A β) : EReal) + g β =
        nodePrimalObj f A g C₀ (fun i ↦ {β | h i β ≤ 0}) β := by simp [nodePrimalObj, hind]
    rw [hobj]; exact sInf_le ⟨β, rfl⟩
  exact hu_node.trans hnode_le

/-- Early-termination rule from a safe upper bound: if `nodeOptimalValue ≤ ub` and
`ub < uIncum`, then `nodeOptimalValue < uIncum` (the relaxation cannot prune the node). -/
theorem earlyStop_of_safeUpperBound_lt_incumbent {m n p : ℕ} (f : PrimalSpace n → ℝ)
    (A : PrimalSpace p →L[ℝ] PrimalSpace n) (g : PrimalSpace p → EReal)
    (C₀ : Set (PrimalSpace p)) (C : Fin m → Set (PrimalSpace p))
    {ub uIncum : EReal} (hub : nodeOptimalValue f A g C₀ C ≤ ub) (hlt : ub < uIncum) :
    nodeOptimalValue f A g C₀ C < uIncum :=
  lt_of_le_of_lt hub hlt

/-- Incumbent update rule: if a node-feasible repaired primal point also satisfies the
integrality requirements on `J`, then its objective value upper-bounds `minlpOptimalValue`. -/
theorem incumbentUpdate_of_primalSegmentRepair_int {m n p : ℕ}
    (f : PrimalSpace n → ℝ) (A : PrimalSpace p →L[ℝ] PrimalSpace n)
    (g : PrimalSpace p → EReal) (J : Set (Fin p))
    (h : Fin m → PrimalSpace p → EReal) (C₀ : Set (PrimalSpace p)) {βRep : PrimalSpace p}
    (hfeas : nodeFeasible C₀ (fun i ↦ {β | h i β ≤ 0}) βRep)
    (hint : ∀ j ∈ J, ∃ k : ℤ, βRep j = k) :
    minlpOptimalValue f A g J h ≤ (f (A βRep) : EReal) + g βRep :=
  sInf_le ⟨βRep, ⟨hfeas.2, hint⟩, rfl⟩

end Papers.arxiv_2610_26509
