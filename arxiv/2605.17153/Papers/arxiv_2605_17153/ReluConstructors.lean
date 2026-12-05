module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Troxell, Yulia Alexandr, Sofia Hunt,
   Stephanie Lei, Guido Montúfar, "Stress-Testing Neural Network Verifiers with Provably Robust
   Instances", arXiv:2605.17153 (v1), https://arxiv.org/abs/2605.17153v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17153.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.Composition
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.Analysis.PolyhedralBanach.Hyperrectangle
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Jensen

/-!
# ReLU Network Constructors for Robust Verification Instances
Formalizes Section 2.1 and Appendix A.1–A.3 of `arXiv:2605.17153v1` under standard Lean axioms:
(1) MILP exact-radius, (2) constant-on-box embedding, (3) MEAP, (4) input-corner stress, and
(5) non-vacuity joint witness (`reluConstructors_joint_witness`). Source discrepancies: None. -/

public section

namespace Papers.arxiv_2605_17153

open scoped BigOperators
open Matrix NeuralNetwork

/-! ### 1. Exact-Radius via MILP -/

/-- Big-$M$ binary MILP characterization of `z = relu s` given valid bounds `l ≤ s ≤ u`. -/
theorem relu_eq_iff_exists_binary_milp {l s u z : ℝ} (hl : l ≤ s) (hu : s ≤ u) :
    z = relu s ↔ ∃ a : ℝ, (a = 0 ∨ a = 1) ∧ 0 ≤ z ∧ s ≤ z ∧ z ≤ u * a ∧ z ≤ s - l * (1 - a) := by
  constructor
  · rintro rfl; rcases le_or_gt s 0 with hs | hs
    · refine ⟨0, Or.inl rfl, relu_nonneg s, ?_⟩
      rw [relu_eq_zero_of_nonpos hs]; exact ⟨hs, by simp, by linarith⟩
    · refine ⟨1, Or.inr rfl, relu_nonneg s, ?_⟩
      rw [relu_eq_self_of_nonneg (le_of_lt hs)]; exact ⟨le_rfl, by simpa using hu, by linarith⟩
  · rintro ⟨a, rfl | rfl, hz0, hzs, hzu, hzl⟩
    · rw [le_antisymm (by simpa using hzu) hz0] at hzs ⊢; exact (relu_eq_zero_of_nonpos hzs).symm
    · rw [le_antisymm (by simpa using hzl) hzs] at hz0 ⊢; exact (relu_eq_self_of_nonneg hz0).symm

/-- Layerwise lower/upper preactivation interval bounds attached to an `ANNChain`. -/
@[expose] def ChainBounds : {m n : ℕ} → ANNChain m n → Type
  | _, _, .single _ => Unit
  | _, _, @ANNChain.cons _ k _ _ tail => (Fin k → ℝ) × (Fin k → ℝ) × ChainBounds tail

/-- Recursive validity of `ChainBounds` on input set `S`. -/
def ValidChainBounds : {m n : ℕ} → (c : ANNChain m n) → ChainBounds c → Set (Fin m → ℝ) → Prop
  | _, _, .single _, _, _ => True
  | _, _, .cons head tail, bounds, S =>
      (∀ x ∈ S, ∀ j, bounds.1 j ≤ head.eval x j ∧ head.eval x j ≤ bounds.2.1 j) ∧
        ValidChainBounds tail bounds.2.2 ((fun x ↦ multidimAct relu (head.eval x)) '' S)

@[simp] lemma validChainBounds_single {m n : ℕ} (L : AffineLayer m n)
    (b : ChainBounds (.single L)) (S : Set (Fin m → ℝ)) : ValidChainBounds (.single L) b S :=
  trivial
@[simp] lemma validChainBounds_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (l u : Fin k → ℝ) (rest : ChainBounds tail) (S : Set (Fin m → ℝ)) :
    ValidChainBounds (.cons head tail) (l, u, rest) S ↔
      (∀ x ∈ S, ∀ j, l j ≤ head.eval x j ∧ head.eval x j ≤ u j) ∧
        ValidChainBounds tail rest ((fun x ↦ multidimAct relu (head.eval x)) '' S) := Iff.rfl

lemma ValidChainBounds.mono {m n : ℕ} {c : ANNChain m n} {bounds : ChainBounds c}
    {S₁ S₂ : Set (Fin m → ℝ)} (hsub : S₁ ⊆ S₂) (hvalid : ValidChainBounds c bounds S₂) :
    ValidChainBounds c bounds S₁ := by
  induction c with
  | single L => simp
  | cons _ _ ih => rcases bounds with ⟨l, u, rest⟩; rw [validChainBounds_cons] at hvalid ⊢
                   exact ⟨fun x hx ↦ hvalid.1 x (hsub hx), ih (Set.image_mono hsub) hvalid.2⟩

/-- Recursive big-$M$ binary MILP feasibility predicate relating input `x` and output `v`. -/
def ChainMilpFeasible : {m n : ℕ} → (c : ANNChain m n) →
    ChainBounds c → (Fin m → ℝ) → (Fin n → ℝ) → Prop
  | _, _, .single layer, _, x, v => v = layer.eval x
  | _, _, @ANNChain.cons _ k _ head tail, bounds, x, v =>
      ∃ (s z a : Fin k → ℝ), s = head.eval x ∧
        (∀ j, (a j = 0 ∨ a j = 1) ∧ 0 ≤ z j ∧ s j ≤ z j ∧
          z j ≤ bounds.2.1 j * a j ∧ z j ≤ s j - bounds.1 j * (1 - a j)) ∧
        ChainMilpFeasible tail bounds.2.2 z v

@[simp] lemma chainMilpFeasible_single {m n : ℕ} (layer : AffineLayer m n)
    (b : ChainBounds (.single layer)) (x : Fin m → ℝ) (v : Fin n → ℝ) :
    ChainMilpFeasible (.single layer) b x v ↔ v = layer.eval x := Iff.rfl
@[simp] lemma chainMilpFeasible_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (l u : Fin k → ℝ) (rest : ChainBounds tail) (x : Fin m → ℝ) (v : Fin n → ℝ) :
    ChainMilpFeasible (.cons head tail) (l, u, rest) x v ↔
      ∃ (s z a : Fin k → ℝ), s = head.eval x ∧
        (∀ j, (a j = 0 ∨ a j = 1) ∧ 0 ≤ z j ∧ s j ≤ z j ∧
          z j ≤ u j * a j ∧ z j ≤ s j - l j * (1 - a j)) ∧
        ChainMilpFeasible tail rest z v := Iff.rfl

/-- Equivalence between MILP feasibility and ReLU realization under valid bounds. -/
theorem chainMilpFeasible_iff_realize {m n : ℕ} (c : ANNChain m n) (bounds : ChainBounds c)
    {S : Set (Fin m → ℝ)} (hvalid : ValidChainBounds c bounds S) {x : Fin m → ℝ} (hx : x ∈ S)
    (v : Fin n → ℝ) : ChainMilpFeasible c bounds x v ↔ v = c.realize relu x := by
  induction c with
  | single layer => simp
  | cons head tail ih =>
    rcases bounds with ⟨l, u, rest⟩
    rw [validChainBounds_cons] at hvalid; rw [chainMilpFeasible_cons, ANNChain.realize_cons]
    constructor
    · rintro ⟨s, z, a, rfl, hmilp, htail⟩
      have hz : z = multidimAct relu (head.eval x) := by
        ext j; exact (relu_eq_iff_exists_binary_milp (hvalid.1 x hx j).1
          (hvalid.1 x hx j).2).mpr ⟨a j, hmilp j⟩
      subst hz; exact (ih rest hvalid.2 ⟨x, hx, rfl⟩ v).mp htail
    · intro hv; let hex (j) := (relu_eq_iff_exists_binary_milp (hvalid.1 x hx j).1
        (hvalid.1 x hx j).2).mp (rfl : relu (head.eval x j) = relu (head.eval x j))
      exact ⟨head.eval x, multidimAct relu (head.eval x), fun j ↦ (hex j).choose, rfl,
        fun j ↦ (hex j).choose_spec, (ih rest hvalid.2 ⟨x, hx, rfl⟩ v).mpr hv⟩

private lemma castVec_sub_eq {m n : ℕ} (h : m = n) (x y : Fin n → ℝ) :
    castVec h (x - y) = castVec h x - castVec h y := by subst h; rfl
private lemma norm_castVec_eq {m n : ℕ} (h : m = n) (x : Fin n → ℝ) :
    ‖castVec h x‖ = ‖x‖ := by subst h; rfl

/-- Exact-radius robustness certificate via MILP: if `tStar k` lower-bounds every MILP-feasible
adversarial radius `t ≥ 0` on `linftyClosedBall x₀ ε` and `ε < tStar k`, then `Φ` is robust. -/
theorem exactRadius_milp_robust {d c : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = c)
    (bounds : ChainBounds Φ.chain) (x₀ : Fin d → ℝ) (ε : ℝ)
    (hvalid : ValidChainBounds Φ.chain bounds (linftyClosedBall (castVec hin x₀) ε))
    (y : Fin c) (tStar : Fin c → ℝ) (hopt : ∀ k ≠ y, ∀ (t : ℝ) (δ : Fin d → ℝ),
      0 ≤ t → ‖δ‖ ≤ t → x₀ + δ ∈ linftyClosedBall x₀ ε →
      (∃ v : Fin Φ.outDim → ℝ, ChainMilpFeasible Φ.chain bounds (castVec hin (x₀ + δ)) v ∧
        castVec hout.symm v y ≤ castVec hout.symm v k) → tStar k ≤ t)
    (hr : ∀ k ≠ y, ε < tStar k) :
    IsRobustOn (Φ.realizeAt relu hin hout) y (linftyClosedBall x₀ ε) := by
  rw [isRobustOn_iff]; intro x hx k hky; by_contra hle; rw [not_lt] at hle
  have hmem : castVec hin x ∈ linftyClosedBall (castVec hin x₀) ε := by
    rw [mem_linftyClosedBall_iff] at hx ⊢; rwa [← castVec_sub_eq, norm_castVec_eq]
  have hfeas := (chainMilpFeasible_iff_realize Φ.chain bounds hvalid hmem
    (Φ.realize relu (castVec hin x))).mpr rfl
  have ht := hopt k hky ε (x - x₀) ((norm_nonneg _).trans (mem_linftyClosedBall_iff.mp hx))
    (mem_linftyClosedBall_iff.mp hx) (by simpa using hx) ⟨_, by simpa using hfeas, hle⟩
  exact absurd (lt_of_le_of_lt ht (hr k hky)) (lt_irrefl _)

/-- Corollary expressing exact-radius robustness in terms of `rStar = min_{k ≠ y} tStar k`. -/
theorem exactRadius_milp_robust_of_lt_inf' {d c : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = c) (bounds : ChainBounds Φ.chain) (x₀ : Fin d → ℝ) (ε : ℝ)
    (hvalid : ValidChainBounds Φ.chain bounds (linftyClosedBall (castVec hin x₀) ε))
    (y : Fin c) (hne : (Finset.univ.erase y).Nonempty) (tStar : Fin c → ℝ)
    (hopt : ∀ k ≠ y, ∀ (t : ℝ) (δ : Fin d → ℝ), 0 ≤ t → ‖δ‖ ≤ t →
      x₀ + δ ∈ linftyClosedBall x₀ ε → (∃ v : Fin Φ.outDim → ℝ,
        ChainMilpFeasible Φ.chain bounds (castVec hin (x₀ + δ)) v ∧
        castVec hout.symm v y ≤ castVec hout.symm v k) → tStar k ≤ t)
    (hr : ε < (Finset.univ.erase y).inf' hne tStar) :
    IsRobustOn (Φ.realizeAt relu hin hout) y (linftyClosedBall x₀ ε) :=
  exactRadius_milp_robust Φ hin hout bounds x₀ ε hvalid y tStar hopt fun k hk ↦
    lt_of_lt_of_le hr (Finset.inf'_le tStar (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩))

/-! ### 2. Constant-on-Box Embedding -/

/-- 1D box-collapsing identity `t + relu (α - x) + relu (x - β) = t` on `[x₀ - ε, x₀ + ε]`. -/
theorem constOnBox_scalar {x₀ ε α β t x : ℝ} (hα : α ≤ x₀ - ε) (hβ : x₀ + ε ≤ β)
    (hx : |x - x₀| ≤ ε) : t + relu (α - x) + relu (x - β) = t := by
  have hx' := abs_le.mp hx
  rw [relu_eq_zero_of_nonpos (by linarith), relu_eq_zero_of_nonpos (by linarith)]; ring

/-- Robustness of `ψ ∘ proj` when `proj` is constant `t` on `B` and `ψ` has margin `γ > 0`. -/
theorem constOnBox_robust {X Z C : Type*} (ψ : Z → C → ℝ) (proj : X → Z)
    (B : Set X) (t : Z) (y : C) (γ : ℝ) (hconst : ∀ x ∈ B, proj x = t) (hγ : 0 < γ)
    (hmargin : ∀ k ≠ y, γ ≤ ψ t y - ψ t k) : IsRobustWithMarginOn (fun x ↦ ψ (proj x)) y B γ := by
  rw [isRobustWithMarginOn_iff]
  exact ⟨hγ, fun x hx k hky ↦ by rw [hconst x hx]; exact hmargin k hky⟩

/-- Depth-2 ReLU MLP collapsing the box `∏ i, [α i, β i]` to `t`. -/
def constOnBoxProjANN {d : ℕ} (α β t : Fin d → ℝ) : ANN :=
  ⟨d, d, ANNChain.cons
    { weight := Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ if i₁ = j then (-1 : ℝ) else 0)
        (fun i₂ ↦ if i₂ = j then (1 : ℝ) else 0) i, bias := Fin.addCases α (fun i ↦ -β i) }
    (ANNChain.single
      { weight := Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ if j₁ = i then (1 : ℝ) else 0)
          (fun j₂ ↦ if j₂ = i then (1 : ℝ) else 0) j, bias := t })⟩
@[simp] lemma inDim_constOnBoxProjANN {d : ℕ} (α β t : Fin d → ℝ) :
    (constOnBoxProjANN α β t).inDim = d := by rfl
@[simp] lemma outDim_constOnBoxProjANN {d : ℕ} (α β t : Fin d → ℝ) :
    (constOnBoxProjANN α β t).outDim = d := by rfl
@[simp] lemma length_constOnBoxProjANN {d : ℕ} (α β t : Fin d → ℝ) :
    (constOnBoxProjANN α β t).length = 2 := by rfl
@[simp] lemma dimAt_constOnBoxProjANN_one {d : ℕ} (α β t : Fin d → ℝ) :
    (constOnBoxProjANN α β t).dimAt 1 = d + d := by rfl

/-- Exact coordinatewise formula realized by `constOnBoxProjANN`. -/
theorem realizeAt_constOnBoxProjANN {d : ℕ} (α β t x : Fin d → ℝ) (i : Fin d) :
    (constOnBoxProjANN α β t).realizeAt relu
      (inDim_constOnBoxProjANN α β t) (outDim_constOnBoxProjANN α β t) x i =
      t i + relu (α i - x i) + relu (x i - β i) := by
  rw [ANN.realizeAt_apply]
  change (ANNChain.cons
    { weight := Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ if i₁ = j then (-1 : ℝ) else 0)
        (fun i₂ ↦ if i₂ = j then (1 : ℝ) else 0) i, bias := Fin.addCases α (fun i ↦ -β i) }
    (ANNChain.single
      { weight := Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ if j₁ = i then (1 : ℝ) else 0)
          (fun j₂ ↦ if j₂ = i then (1 : ℝ) else 0) j, bias := t })).realize relu x i = _
  simp only [ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_apply,
    Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_add, Fin.addCases_left,
    Fin.addCases_right, multidimAct_apply, ite_mul, neg_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_eq_add_neg]
  rw [add_comm (-x i) (α i)]; ring

/-- Downstream ReLU composition with `constOnBoxProjANN α β t` is `IsRobustWithMarginOn`. -/
theorem constOnBoxProjANN_comp_robust {d c : ℕ} (ψ : ANN) (hψin : ψ.inDim = d)
    (hψout : ψ.outDim = c) (α β t x₀ : Fin d → ℝ) {ε γ : ℝ} (hα : ∀ i, α i ≤ x₀ i - ε)
    (hβ : ∀ i, x₀ i + ε ≤ β i) (y : Fin c) (hγ : 0 < γ)
    (hmargin : ∀ k ≠ y, γ ≤ ψ.realizeAt relu hψin hψout t y - ψ.realizeAt relu hψin hψout t k) :
    IsRobustWithMarginOn ((ψ.comp (constOnBoxProjANN α β t)
      (hψin.trans (outDim_constOnBoxProjANN α β t).symm)).realizeAt relu
      (inDim_constOnBoxProjANN α β t) hψout) y (linftyClosedBall x₀ ε) γ := by
  rw [show ((ψ.comp (constOnBoxProjANN α β t)
      (hψin.trans (outDim_constOnBoxProjANN α β t).symm)).realizeAt relu
      (inDim_constOnBoxProjANN α β t) hψout) = fun x ↦ ψ.realizeAt relu hψin hψout
      ((constOnBoxProjANN α β t).realizeAt relu (inDim_constOnBoxProjANN α β t)
        (outDim_constOnBoxProjANN α β t) x) from funext fun x ↦ ANN.realizeAt_comp ψ
      (constOnBoxProjANN α β t) _ relu _ _ hψin hψout x]
  refine constOnBox_robust (ψ.realizeAt relu hψin hψout) _ (linftyClosedBall x₀ ε) t y γ
    (fun x hx ↦ ?_) hγ hmargin
  have hε : 0 ≤ ε := (norm_nonneg (x - x₀)).trans (mem_linftyClosedBall_iff.mp hx)
  ext i; rw [realizeAt_constOnBoxProjANN]
  exact constOnBox_scalar (hα i) (hβ i) ((mem_linftyClosedBall_coord_iff hε).mp hx i)

/-! ### 3. MEAP Constructor -/

section MEAPDefs
variable {d : ℕ} {ι : Type*} (w : ι → Fin d → ℝ) (γp : ι → ℝ) (x₀ : Fin d → ℝ)

/-- First bias `b_{p,1} = γ_p - w_p ⬝ᵥ x₀` of the `p`-th MEAP pair. -/
def meapB1 (p : ι) : ℝ := γp p - dotProduct (w p) x₀
lemma meapB1_def (p : ι) : meapB1 w γp x₀ p = γp p - dotProduct (w p) x₀ := by rfl
/-- Second bias `b_{p,2} = γ_p + w_p ⬝ᵥ x₀` of the `p`-th MEAP pair. -/
def meapB2 (p : ι) : ℝ := γp p + dotProduct (w p) x₀
lemma meapB2_def (p : ι) : meapB2 w γp x₀ p = γp p + dotProduct (w p) x₀ := by rfl
/-- First paired preactivation `z_{p,1}(x) = w_p ⬝ᵥ x + b_{p,1}`. -/
def meapZ1 (p : ι) (x : Fin d → ℝ) : ℝ := dotProduct (w p) x + meapB1 w γp x₀ p
lemma meapZ1_def (p : ι) (x : Fin d → ℝ) :
    meapZ1 w γp x₀ p x = dotProduct (w p) x + meapB1 w γp x₀ p := by rfl
/-- Second paired preactivation `z_{p,2}(x) = -w_p ⬝ᵥ x + b_{p,2}`. -/
def meapZ2 (p : ι) (x : Fin d → ℝ) : ℝ := -(dotProduct (w p) x) + meapB2 w γp x₀ p
lemma meapZ2_def (p : ι) (x : Fin d → ℝ) :
    meapZ2 w γp x₀ p x = -(dotProduct (w p) x) + meapB2 w γp x₀ p := by rfl
/-- MEAP pair score `r_p(x) = max (relu (z_{p,1}(x))) (relu (z_{p,2}(x)))`. -/
def meapPairScore (p : ι) (x : Fin d → ℝ) : ℝ :=
  max (relu (meapZ1 w γp x₀ p x)) (relu (meapZ2 w γp x₀ p x))
lemma meapPairScore_def (p : ι) (x : Fin d → ℝ) : meapPairScore w γp x₀ p x =
    max (relu (meapZ1 w γp x₀ p x)) (relu (meapZ2 w γp x₀ p x)) := by rfl

/-- MEAP classifier logits: `min_p r_p(x)` at target class `y`, and `0` at every `k ≠ y`. -/
def meapClassifier {C : Type*} [Fintype ι] [Nonempty ι] [DecidableEq C]
    (y : C) (x : Fin d → ℝ) (k : C) : ℝ :=
  if k = y then Finset.univ.inf' Finset.univ_nonempty (fun p ↦ meapPairScore w γp x₀ p x) else 0
lemma meapClassifier_def {C : Type*} [Fintype ι] [Nonempty ι] [DecidableEq C]
    (y : C) (x : Fin d → ℝ) (k : C) : meapClassifier w γp x₀ y x k = if k = y then
      Finset.univ.inf' Finset.univ_nonempty (fun p ↦ meapPairScore w γp x₀ p x) else 0 := by rfl
@[simp] lemma meapClassifier_self {C : Type*} [Fintype ι] [Nonempty ι] [DecidableEq C]
    (y : C) (x : Fin d → ℝ) : meapClassifier w γp x₀ y x y = Finset.univ.inf'
      Finset.univ_nonempty (fun p ↦ meapPairScore w γp x₀ p x) := by simp [meapClassifier_def]
@[simp] lemma meapClassifier_of_ne {C : Type*} [Fintype ι] [Nonempty ι] [DecidableEq C]
    {y k : C} (hk : k ≠ y) (x : Fin d → ℝ) : meapClassifier w γp x₀ y x k = 0 := by
  simp [meapClassifier_def, hk]

lemma meapB1_add_meapB2 (p : ι) : meapB1 w γp x₀ p + meapB2 w γp x₀ p = 2 * γp p := by
  rw [meapB1_def, meapB2_def]; ring
@[simp] lemma meapZ1_nominal (p : ι) : meapZ1 w γp x₀ p x₀ = γp p := by
  rw [meapZ1_def, meapB1_def]; ring
@[simp] lemma meapZ2_nominal (p : ι) : meapZ2 w γp x₀ p x₀ = γp p := by
  rw [meapZ2_def, meapB2_def]; ring
lemma meapZ1_add_meapZ2 (p : ι) (x : Fin d → ℝ) :
    meapZ1 w γp x₀ p x + meapZ2 w γp x₀ p x = 2 * γp p := by
  rw [meapZ1_def, meapZ2_def, meapB1_def, meapB2_def]; ring

/-- Reduction of the MEAP pair score `r_p(x)` to `max 0 (max z_{p,1}(x) z_{p,2}(x))`. -/
theorem meapPairScore_eq_max_three (p : ι) (x : Fin d → ℝ) :
    meapPairScore w γp x₀ p x = max 0 (max (meapZ1 w γp x₀ p x) (meapZ2 w γp x₀ p x)) := by
  rw [meapPairScore_def, relu_def, relu_def]
  rcases le_total (meapZ1 w γp x₀ p x) 0 with h1 | h1 <;>
    rcases le_total (meapZ2 w γp x₀ p x) 0 with h2 | h2 <;> rcases le_total
      (meapZ1 w γp x₀ p x) (meapZ2 w γp x₀ p x) with h12 | h12 <;> simp [h1, h2, h12] <;> linarith

/-- Global pair lower bound `γ_p ≤ r_p(x)` for every input `x`. -/
theorem meapPairScore_ge (p : ι) (x : Fin d → ℝ) : γp p ≤ meapPairScore w γp x₀ p x := by
  rw [meapPairScore_eq_max_three]; have := meapZ1_add_meapZ2 w γp x₀ p x
  linarith [(le_max_left (meapZ1 w γp x₀ p x) (meapZ2 w γp x₀ p x)).trans (le_max_right 0 _),
    (le_max_right (meapZ1 w γp x₀ p x) (meapZ2 w γp x₀ p x)).trans (le_max_right 0 _)]

/-- Global MEAP robustness certificate on `Set.univ` with margin `min_p γ_p`. -/
theorem meap_robust {C : Type*} [Fintype ι] [Nonempty ι] [DecidableEq C] (y : C)
    (hγ : ∀ p, 0 < γp p) : IsRobustWithMarginOn (meapClassifier w γp x₀ y) y Set.univ
      (Finset.univ.inf' Finset.univ_nonempty γp) := by
  rw [isRobustWithMarginOn_iff]
  refine ⟨(Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hγ p, fun x _ k hky ↦ ?_⟩
  rw [meapClassifier_self, meapClassifier_of_ne w γp x₀ hky, sub_zero,
    Finset.le_inf'_iff Finset.univ_nonempty]
  exact fun p _ ↦ (Finset.inf'_le γp (Finset.mem_univ p)).trans (meapPairScore_ge w γp x₀ p x)

/-- MEAP robustness restricted to `linftyClosedBall x₀ ε`. -/
theorem meap_robust_on_ball {C : Type*} [Fintype ι] [Nonempty ι] [DecidableEq C] (ε : ℝ)
    (y : C) (hγ : ∀ p, 0 < γp p) : IsRobustWithMarginOn (meapClassifier w γp x₀ y) y
      (linftyClosedBall x₀ ε) (Finset.univ.inf' Finset.univ_nonempty γp) := by
  have h := meap_robust w γp x₀ y hγ; rw [isRobustWithMarginOn_iff] at h ⊢
  exact ⟨h.1, fun x _ k hky ↦ h.2 x (Set.mem_univ x) k hky⟩

private lemma meapZ1_sub_eq (p : ι) (x : Fin d → ℝ) :
    meapZ1 w γp x₀ p x = γp p + dotProduct (w p) (x - x₀) := by
  simp only [meapZ1_def, meapB1_def, dotProduct_sub]; ring
private lemma meapZ2_sub_eq (p : ι) (x : Fin d → ℝ) :
    meapZ2 w γp x₀ p x = γp p - dotProduct (w p) (x - x₀) := by
  simp only [meapZ2_def, meapB2_def, dotProduct_sub]; ring

/-- Exact box bounds and corner attainment for MEAP preactivations on `linftyClosedBall x₀ ε`. -/
theorem meap_box_min_max {ε : ℝ} (hε : 0 ≤ ε) (p : ι) :
    (∀ x ∈ linftyClosedBall x₀ ε, γp p - ε * l1Norm (w p) ≤ meapZ1 w γp x₀ p x ∧
      meapZ1 w γp x₀ p x ≤ γp p + ε * l1Norm (w p) ∧ γp p - ε * l1Norm (w p) ≤
      meapZ2 w γp x₀ p x ∧ meapZ2 w γp x₀ p x ≤ γp p + ε * l1Norm (w p)) ∧
    (∃ x_min ∈ linftyClosedBall x₀ ε, meapZ1 w γp x₀ p x_min = γp p - ε * l1Norm (w p) ∧
      meapZ2 w γp x₀ p x_min = γp p + ε * l1Norm (w p)) ∧
    (∃ x_max ∈ linftyClosedBall x₀ ε, meapZ1 w γp x₀ p x_max = γp p + ε * l1Norm (w p) ∧
      meapZ2 w γp x₀ p x_max = γp p - ε * l1Norm (w p)) := by
  let s : Fin d → ℝ := fun i ↦ if 0 ≤ w p i then 1 else -1
  let x_max := x₀ + ε • s; let x_min := x₀ - ε • s
  have hx_max : x_max ∈ linftyClosedBall x₀ ε := (mem_linftyClosedBall_coord_iff hε).mpr
    fun i ↦ by by_cases hi : 0 ≤ w p i <;> simp [x_max, s, hi, abs_of_nonneg hε]
  have hx_min : x_min ∈ linftyClosedBall x₀ ε := (mem_linftyClosedBall_coord_iff hε).mpr
    fun i ↦ by by_cases hi : 0 ≤ w p i <;> simp [x_min, s, hi, abs_of_nonneg hε]
  have hdot_max : dotProduct (w p) (x_max - x₀) = ε * l1Norm (w p) := by
    simp only [x_max, add_sub_cancel_left, dotProduct, Pi.smul_apply, smul_eq_mul, l1Norm_def,
      Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 0 ≤ w p i <;> [simp [s, hi, abs_of_nonneg hi];
      simp [s, hi, abs_of_neg (lt_of_not_ge hi)]] <;> ring
  have hdot_min : dotProduct (w p) (x_min - x₀) = -(ε * l1Norm (w p)) := by
    rw [show x_min - x₀ = -(x_max - x₀) by simp [x_min, x_max], dotProduct_neg, hdot_max]
  refine ⟨fun x hx ↦ ?_, ⟨x_min, hx_min, by rw [meapZ1_sub_eq, hdot_min]; ring,
    by rw [meapZ2_sub_eq, hdot_min]; ring⟩,
    ⟨x_max, hx_max, by rw [meapZ1_sub_eq, hdot_max], by rw [meapZ2_sub_eq, hdot_max]⟩⟩
  · have hab := abs_le.mp (show |dotProduct (w p) (x - x₀)| ≤ ε * l1Norm (w p) by
      have hle := mul_le_mul_of_nonneg_left (mem_linftyClosedBall_iff.mp hx) (l1Norm_nonneg (w p))
      linarith [abs_dotProduct_le_l1Norm_mul_linfty (w p) (x - x₀)])
    rw [meapZ1_sub_eq, meapZ2_sub_eq]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- If `0 < γ_p < ε ‖w_p‖_1`, both MEAP units strictly cross zero on `linftyClosedBall x₀ ε`. -/
theorem meap_unstable_of_lt {ε : ℝ} (hε : 0 ≤ ε) (p : ι) (hγ : 0 < γp p)
    (hlt : γp p < ε * l1Norm (w p)) :
    (∃ x ∈ linftyClosedBall x₀ ε, 0 < meapZ1 w γp x₀ p x) ∧
    (∃ x ∈ linftyClosedBall x₀ ε, meapZ1 w γp x₀ p x < 0) ∧
    (∃ x ∈ linftyClosedBall x₀ ε, 0 < meapZ2 w γp x₀ p x) ∧
    (∃ x ∈ linftyClosedBall x₀ ε, meapZ2 w γp x₀ p x < 0) := by
  obtain ⟨_, ⟨x1, hx1, hz1, _⟩, ⟨x2, hx2, _, hz2⟩⟩ := meap_box_min_max w γp x₀ hε p
  exact ⟨⟨x₀, mem_linftyClosedBall_self x₀ hε, by simpa using hγ⟩, ⟨x1, hx1, by linarith⟩,
    ⟨x₀, mem_linftyClosedBall_self x₀ hε, by simpa using hγ⟩, ⟨x2, hx2, by linarith⟩⟩

end MEAPDefs

/-- ReLU representation of pairwise maximum: `max a b = b + relu (a - b)`. -/
theorem max_eq_add_relu_sub (a b : ℝ) : max a b = b + relu (a - b) := by
  rw [relu_def]; rcases le_total a b with h | h <;> simp [h]

/-- ReLU representation of pairwise minimum: `min a b = a - relu (a - b)`. -/
theorem min_eq_sub_relu_sub (a b : ℝ) : min a b = a - relu (a - b) := by
  rw [relu_def]; rcases le_total a b with h | h <;> simp [h]

/-- Explicit depth-3 ReLU network realizing a single MEAP pair score `r_p(x)`. -/
def meapPairANN {d : ℕ} (w : Fin d → ℝ) (γp : ℝ) (x₀ : Fin d → ℝ) : ANN :=
  ⟨d, 1, ANNChain.cons
    { weight := Matrix.of fun i j ↦ if i = 0 then w j else -w j
      bias := ![γp - dotProduct w x₀, γp + dotProduct w x₀] }
    (ANNChain.cons { weight := Matrix.of ![![1, -1], ![0, 1]], bias := 0 }
      (ANNChain.single { weight := Matrix.of ![![1, 1]], bias := 0 }))⟩
@[simp] lemma inDim_meapPairANN {d : ℕ} (w : Fin d → ℝ) (γp : ℝ) (x₀ : Fin d → ℝ) :
    (meapPairANN w γp x₀).inDim = d := by rfl
@[simp] lemma outDim_meapPairANN {d : ℕ} (w : Fin d → ℝ) (γp : ℝ) (x₀ : Fin d → ℝ) :
    (meapPairANN w γp x₀).outDim = 1 := by rfl
@[simp] lemma length_meapPairANN {d : ℕ} (w : Fin d → ℝ) (γp : ℝ) (x₀ : Fin d → ℝ) :
    (meapPairANN w γp x₀).length = 3 := by rfl

/-- Exact realization of `meapPairANN`: outputs `meapPairScore`. -/
theorem realizeAt_meapPairANN {d : ℕ} {ι : Type*} (w : ι → Fin d → ℝ) (γp : ι → ℝ)
    (x₀ : Fin d → ℝ) (p : ι) (x : Fin d → ℝ) :
    (meapPairANN (w p) (γp p) x₀).realizeAt relu (inDim_meapPairANN (w p) (γp p) x₀)
      (outDim_meapPairANN (w p) (γp p) x₀) x 0 = meapPairScore w γp x₀ p x := by
  rw [ANN.realizeAt_apply]
  let L1 : AffineLayer d 2 :=
    { weight := Matrix.of fun i j ↦ if i = 0 then w p j else -w p j
      bias := ![γp p - dotProduct (w p) x₀, γp p + dotProduct (w p) x₀] }
  let L2 : AffineLayer 2 2 := { weight := Matrix.of ![![1, -1], ![0, 1]], bias := 0 }
  let L3 : AffineLayer 2 1 := { weight := Matrix.of ![![1, 1]], bias := 0 }
  change (ANNChain.cons L1 (ANNChain.cons L2 (ANNChain.single L3))).realize relu x 0 = _
  have hz1 : L1.eval x 0 = meapZ1 w γp x₀ p x := by
    simp [L1, meapZ1_def, meapB1_def, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  have hz2 : L1.eval x 1 = meapZ2 w γp x₀ p x := by
    simp [L1, meapZ2_def, meapB2_def, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, neg_mul]
  rw [ANNChain.realize_cons, ANNChain.realize_cons, ANNChain.realize_single]
  have h20 : L2.eval (multidimAct relu (L1.eval x)) 0 =
      relu (meapZ1 w γp x₀ p x) - relu (meapZ2 w γp x₀ p x) := by
    rw [AffineLayer.eval_apply]; simp only [L2, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, add_zero,
      multidimAct_apply, one_mul, neg_mul, hz1, hz2]; ring
  have h21 : L2.eval (multidimAct relu (L1.eval x)) 1 = relu (meapZ2 w γp x₀ p x) := by
    rw [AffineLayer.eval_apply]; simp only [L2, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, add_zero,
      multidimAct_apply, zero_mul, one_mul, zero_add, hz2]
  rw [AffineLayer.eval_apply]; simp only [L3, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.zero_apply, add_zero, multidimAct_apply, one_mul, h20, h21,
    relu_eq_self_of_nonneg (relu_nonneg (meapZ2 w γp x₀ p x))]
  rw [add_comm, ← max_eq_add_relu_sub, ← meapPairScore_def]

/-! ### 4. Input-Corner Stress -/

/-- Restriction of `x : ι → ℝ` onto active coordinates `A : Finset ι`. -/
def activeRestrict {ι : Type*} (A : Finset ι) (x : ι → ℝ) : A → ℝ := fun i ↦ x i.1
lemma activeRestrict_def {ι : Type*} (A : Finset ι) (x : ι → ℝ) :
    activeRestrict A x = fun i ↦ x i.1 := by rfl
@[simp] lemma activeRestrict_apply {ι : Type*} (A : Finset ι) (x : ι → ℝ) (i : A) :
    activeRestrict A x i = x i.1 := by rfl
/-- Projection of `linftyClosedBall x₀ ε` onto active coordinates `A`, via `Convex.piBox`. -/
def activeBox {ι : Type*} (x₀ : ι → ℝ) (A : Finset ι) (ε : ℝ) : Set (A → ℝ) :=
  Convex.piBox (fun i : A ↦ x₀ i.1 - ε) (fun i : A ↦ x₀ i.1 + ε)
lemma activeBox_def {ι : Type*} (x₀ : ι → ℝ) (A : Finset ι) (ε : ℝ) :
    activeBox x₀ A ε = Convex.piBox (fun i : A ↦ x₀ i.1 - ε) (fun i : A ↦ x₀ i.1 + ε) := by rfl
@[simp] lemma mem_activeBox_iff {ι : Type*} {x₀ : ι → ℝ} {A : Finset ι} {ε : ℝ} {u : A → ℝ} :
    u ∈ activeBox x₀ A ε ↔ ∀ i : A, x₀ i.1 - ε ≤ u i ∧ u i ≤ x₀ i.1 + ε := by
  rw [activeBox_def, Convex.mem_piBox_iff]
lemma activeRestrict_mem_activeBox {ι : Type*} [Fintype ι] {x₀ x : ι → ℝ} (A : Finset ι)
    {ε : ℝ} (hε : 0 ≤ ε) (hx : x ∈ linftyClosedBall x₀ ε) :
    activeRestrict A x ∈ activeBox x₀ A ε := mem_activeBox_iff.mpr fun i ↦ by
  have hi := abs_le.mp ((mem_linftyClosedBall_coord_iff hε).mp hx i.1)
  rw [activeRestrict_apply]; exact ⟨by linarith, by linarith⟩
/-- Corner of `activeBox x₀ A ε` indexed by `b : A → Bool`. -/
def activeCornerProj {ι : Type*} (x₀ : ι → ℝ) (A : Finset ι) (ε : ℝ) (b : A → Bool) : A → ℝ :=
  fun i ↦ if b i then x₀ i.1 + ε else x₀ i.1 - ε
lemma activeCornerProj_def {ι : Type*} (x₀ : ι → ℝ) (A : Finset ι) (ε : ℝ) (b : A → Bool) :
    activeCornerProj x₀ A ε b = fun i ↦ if b i then x₀ i.1 + ε else x₀ i.1 - ε := by rfl
@[simp] lemma activeCornerProj_apply {ι : Type*} (x₀ : ι → ℝ) (A : Finset ι) (ε : ℝ)
    (b : A → Bool) (i : A) :
    activeCornerProj x₀ A ε b i = if b i then x₀ i.1 + ε else x₀ i.1 - ε := by rfl
lemma activeCornerProj_mem_activeBox {ι : Type*} (x₀ : ι → ℝ) (A : Finset ι) {ε : ℝ}
    (hε : 0 ≤ ε) (b : A → Bool) : activeCornerProj x₀ A ε b ∈ activeBox x₀ A ε :=
  mem_activeBox_iff.mpr fun i ↦ by cases hbi : b i <;> simp [hbi] <;> linarith
/-- Ambient corner in `ι → ℝ` differing from `x₀` by `±ε` on `A` and `0` outside `A`. -/
def activeCorner {ι : Type*} [DecidableEq ι] (x₀ : ι → ℝ) (A : Finset ι) (ε : ℝ) (b : A → Bool) :
    ι → ℝ := fun i ↦ if hi : i ∈ A then (if b ⟨i, hi⟩ then x₀ i + ε else x₀ i - ε) else x₀ i
lemma activeCorner_def {ι : Type*} [DecidableEq ι] (x₀ : ι → ℝ) (A : Finset ι) (ε : ℝ)
    (b : A → Bool) : activeCorner x₀ A ε b = fun i ↦
      if hi : i ∈ A then (if b ⟨i, hi⟩ then x₀ i + ε else x₀ i - ε) else x₀ i := by rfl
@[simp] lemma activeRestrict_activeCorner {ι : Type*} [DecidableEq ι] (x₀ : ι → ℝ)
    (A : Finset ι) (ε : ℝ) (b : A → Bool) :
    activeRestrict A (activeCorner x₀ A ε b) = activeCornerProj x₀ A ε b := by
  ext i; simp [activeRestrict_apply, activeCorner_def, i.2]
lemma activeCorner_mem_linftyClosedBall {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : ι → ℝ) (A : Finset ι) {ε : ℝ} (hε : 0 ≤ ε) (b : A → Bool) :
    activeCorner x₀ A ε b ∈ linftyClosedBall x₀ ε := by
  rw [mem_linftyClosedBall_coord_iff hε]; intro i; by_cases hi : i ∈ A
  · cases hbi : b ⟨i, hi⟩ <;> simp [activeCorner_def, hi, hbi, abs_of_nonneg hε]
  · simp [activeCorner_def, hi, hε]

/-- Input-corner robustness certificate on `linftyClosedBall x₀ ε`. -/
theorem inputCorner_robust {ι C : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq C]
    (x₀ : ι → ℝ) (A : Finset ι) {ε γ : ℝ} (hε : 0 ≤ ε) (hγ : 0 < γ) (y : C)
    (h : C → (A → ℝ) → ℝ) (β : C → ℝ) (hconv : ∀ k ≠ y, ConvexOn ℝ (activeBox x₀ A ε) (h k))
    (hβ : ∀ k ≠ y, β k = Finset.univ.sup' Finset.univ_nonempty
      (fun b : A → Bool ↦ h k (activeCornerProj x₀ A ε b)) + γ) : IsRobustWithMarginOn
      (fun x k ↦ if k = y then (0 : ℝ) else h k (activeRestrict A x) - β k)
      y (linftyClosedBall x₀ ε) γ := by
  rw [isRobustWithMarginOn_iff]; refine ⟨hγ, fun x hx k hky ↦ ?_⟩
  simp only [↓reduceIte, hky, zero_sub, neg_sub]
  have hbox : activeBox x₀ A ε = convexHull ℝ (Set.range (activeCornerProj x₀ A ε)) := by
    rw [activeBox_def, Convex.piBox_eq_convexHull_range_bool (fun i : A ↦ by linarith)]; rfl
  have hu_hull := hbox ▸ activeRestrict_mem_activeBox A hε hx
  rw [convexHull_eq] at hu_hull; rcases hu_hull with ⟨κ, t, w, z, hw0, hw1, hz, hu⟩
  have hj := (hconv k hky).map_centerMass_le hw0 (by linarith) fun i hi ↦
    let ⟨b, hb⟩ := hz i hi; hb ▸ activeCornerProj_mem_activeBox x₀ A hε b
  rw [hu, Finset.centerMass_eq_of_sum_1 _ _ hw1] at hj
  set M : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun b : A → Bool ↦ h k (activeCornerProj x₀ A ε b))
  have hsum : ∑ i ∈ t, w i • (h k ∘ z) i ≤ M := by
    have h1 : ∑ i ∈ t, w i * h k (z i) ≤ ∑ i ∈ t, w i * M := Finset.sum_le_sum fun i hi ↦
      let ⟨b, hzb⟩ := hz i hi; mul_le_mul_of_nonneg_left (hzb ▸ Finset.le_sup'
        (fun b : A → Bool ↦ h k (activeCornerProj x₀ A ε b)) (Finset.mem_univ b)) (hw0 i hi)
    simpa [smul_eq_mul, ← Finset.sum_mul, hw1] using h1
  rw [hβ k hky]; linarith [hj.trans hsum]

/-- Nonnegative linear combination of ReLU hinges `∑ j, c j * relu (a j ⬝ᵥ u + b j)`. -/
def reluHingeSum {J κ : Type*} [Fintype J] [Fintype κ]
    (c : J → ℝ) (a : J → κ → ℝ) (b : J → ℝ) (u : κ → ℝ) : ℝ :=
  ∑ j : J, c j * relu (dotProduct (a j) u + b j)
lemma reluHingeSum_def {J κ : Type*} [Fintype J] [Fintype κ]
    (c : J → ℝ) (a : J → κ → ℝ) (b : J → ℝ) (u : κ → ℝ) :
    reluHingeSum c a b u = ∑ j : J, c j * relu (dotProduct (a j) u + b j) := by rfl

private lemma convexOn_relu_affine {κ : Type*} [Fintype κ] {s : Set (κ → ℝ)} (hs : Convex ℝ s)
    (w : κ → ℝ) (b₀ : ℝ) : ConvexOn ℝ s (fun u ↦ relu (dotProduct w u + b₀)) := by
  refine ⟨hs, fun u _ v _ α β hα hβ hab ↦ ?_⟩
  have haff : dotProduct w (α • u + β • v) + b₀ =
      α * (dotProduct w u + b₀) + β * (dotProduct w v + b₀) := by
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; linear_combination -b₀ * hab
  dsimp only; rw [haff, smul_eq_mul, smul_eq_mul, relu_def, relu_def, relu_def]
  exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ))
    (add_nonneg (mul_nonneg hα (le_max_right _ _)) (mul_nonneg hβ (le_max_right _ _)))

/-- Convexity of `reluHingeSum c a b` on any convex domain `s` when `∀ j, 0 ≤ c j`. -/
theorem convexOn_reluHingeSum {J κ : Type*} [Fintype J] [Fintype κ] {s : Set (κ → ℝ)}
    (hs : Convex ℝ s) {c : J → ℝ} (hc : ∀ j, 0 ≤ c j) (a : J → κ → ℝ) (b : J → ℝ) :
    ConvexOn ℝ s (reluHingeSum c a b) := by
  refine ⟨hs, fun u hu v hv α β hα hβ hab ↦ ?_⟩
  simp only [reluHingeSum_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have ht := (convexOn_relu_affine hs (a j) (b j)).2 hu hv hα hβ hab
  dsimp only at ht; rw [smul_eq_mul, smul_eq_mul] at ht
  linarith [mul_le_mul_of_nonneg_left ht (hc j)]

/-- Convexity of `activeBox x₀ A ε`. -/
lemma convex_activeBox {ι : Type*} (x₀ : ι → ℝ) (A : Finset ι) (ε : ℝ) :
    Convex ℝ (activeBox x₀ A ε) := by
  rw [activeBox_def, Convex.piBox_eq_univ_pi]; exact convex_pi fun _ _ ↦ convex_Icc _ _

/-- Instability interval for centered ReLU hinges `b j = -(a j ⬝ᵥ activeRestrict A x₀)`. -/
theorem reluHingeSum_instability_interval {ι J : Type*} (x₀ : ι → ℝ) (A : Finset ι) {ε : ℝ}
    (hε : 0 ≤ ε) (a : J → A → ℝ) (b : J → ℝ)
    (hb : ∀ j, b j = -(dotProduct (a j) (activeRestrict A x₀))) (j : J) :
    (∀ u ∈ activeBox x₀ A ε,
      dotProduct (a j) u + b j ∈ Set.Icc (-(ε * l1Norm (a j))) (ε * l1Norm (a j))) ∧
    dotProduct (a j) (activeRestrict A x₀) + b j = 0 ∧
    (∃ b_min : A → Bool,
      dotProduct (a j) (activeCornerProj x₀ A ε b_min) + b j = -(ε * l1Norm (a j))) ∧
    (∃ b_max : A → Bool,
      dotProduct (a j) (activeCornerProj x₀ A ε b_max) + b j = ε * l1Norm (a j)) := by
  have hpre (u : A → ℝ) : dotProduct (a j) u + b j = dotProduct (a j)
      (u - activeRestrict A x₀) := by rw [hb j, dotProduct_sub]; ring
  refine ⟨fun u hu ↦ ?_, by simp [hpre],
    ⟨fun i ↦ decide (a j i < 0), ?_⟩, ⟨fun i ↦ decide (0 ≤ a j i), ?_⟩⟩
  · have hnorm : ‖u - activeRestrict A x₀‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε).mpr fun i ↦ by
      have hi := (mem_activeBox_iff.mp hu) i; rw [Pi.sub_apply, activeRestrict_apply]
      exact Real.norm_eq_abs _ ▸ abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hpre, Set.mem_Icc]; exact abs_le.mp ((abs_dotProduct_le_l1Norm_mul_linfty _ _).trans
      (by rw [mul_comm ε]; exact mul_le_mul_of_nonneg_left hnorm (l1Norm_nonneg (a j))))
  · rw [hpre, dotProduct, l1Norm_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : a j i < 0 <;> [simp [hi, abs_of_neg hi];
      simp [hi, abs_of_nonneg (not_lt.mp hi)]] <;> ring
  · rw [hpre, dotProduct, l1Norm_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 0 ≤ a j i <;> [simp [hi, abs_of_nonneg hi];
      simp [hi, abs_of_neg (not_le.mp hi)]] <;> ring

/-! ### 5. Non-Vacuity Joint Witness -/

/-- Joint `d = 2, C = 2` non-degenerate witness exercising all four ReLU constructors. -/
theorem reluConstructors_joint_witness :
    let x₀ : Fin 2 → ℝ := 0; let ε : ℝ := 1; let y : Fin 2 := 0
    let w : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 1]; let γp : Fin 1 → ℝ := fun _ ↦ 1
    let ψ : ANN := ANN.idRelu 2; let t : Fin 2 → ℝ := ![2, 0]
    let projAnn : ANN := constOnBoxProjANN (-1) 1 t
    let compAnn : ANN :=
      ψ.comp projAnn ((ANN.inDim_idRelu 2).trans (outDim_constOnBoxProjANN (-1) 1 t).symm)
    let A : Finset (Fin 2) := Finset.univ; let aHinge : Fin 1 → A → ℝ := fun _ _ ↦ 1
    let cHinge : Fin 1 → ℝ := fun _ ↦ 1
    let bHinge : Fin 1 → ℝ := fun j ↦ -(dotProduct (aHinge j) (activeRestrict A x₀))
    let hCorner : Fin 2 → (A → ℝ) → ℝ :=
      fun k u ↦ if k = y then 0 else reluHingeSum cHinge aHinge bHinge u
    let βCorner : Fin 2 → ℝ := ![0, 3]
    let l1 : AffineLayer 2 4 :=
      { weight := Matrix.of ![![-1, 0], ![0, -1], ![1, 0], ![0, 1]], bias := -1 }
    let l2 : AffineLayer 4 2 :=
      { weight := Matrix.of ![![1, 0, 1, 0], ![0, 1, 0, 1]], bias := t }
    let milpAnn : ANN := ⟨2, 2, ANNChain.cons l1 (ANNChain.single l2)⟩
    let bounds : ChainBounds milpAnn.chain := (fun _ ↦ -2, fun _ ↦ 0, ())
    IsRobustWithMarginOn (meapClassifier w γp x₀ y) y (linftyClosedBall x₀ ε) 1 ∧
      ((∃ x ∈ linftyClosedBall x₀ ε, 0 < meapZ1 w γp x₀ 0 x) ∧
        (∃ x ∈ linftyClosedBall x₀ ε, meapZ1 w γp x₀ 0 x < 0) ∧
        (∃ x ∈ linftyClosedBall x₀ ε, 0 < meapZ2 w γp x₀ 0 x) ∧
        (∃ x ∈ linftyClosedBall x₀ ε, meapZ2 w γp x₀ 0 x < 0)) ∧
      (∀ x, (meapPairANN (w 0) (γp 0) x₀).realizeAt relu
        (inDim_meapPairANN (w 0) (γp 0) x₀) (outDim_meapPairANN (w 0) (γp 0) x₀) x 0 =
        meapPairScore w γp x₀ 0 x) ∧
      IsRobustWithMarginOn (compAnn.realizeAt relu
        (inDim_constOnBoxProjANN (-1) 1 t) (ANN.outDim_idRelu 2)) y (linftyClosedBall x₀ ε) 2 ∧
      IsRobustWithMarginOn
        (fun x k ↦ if k = y then 0 else hCorner k (activeRestrict A x) - βCorner k)
        y (linftyClosedBall x₀ ε) 1 ∧
      (ValidChainBounds milpAnn.chain bounds (linftyClosedBall x₀ ε) ∧
        ChainMilpFeasible milpAnn.chain bounds x₀ t ∧
        IsRobustOn (milpAnn.realizeAt relu rfl rfl) y (linftyClosedBall x₀ ε)) := by
  intro x₀ ε y w γp ψ t projAnn compAnn A aHinge cHinge bHinge hCorner βCorner
    l1 l2 milpAnn bounds
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
  have hl1_eval : ∀ x : Fin 2 → ℝ, l1.eval x = ![-1 - x 0, -1 - x 1, x 0 - 1, x 1 - 1] :=
    fun x ↦ by ext j; fin_cases j <;>
      simp [l1, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hreal_milp : ∀ x, milpAnn.chain.realize relu x = fun i ↦
      t i + relu (-1 - x i) + relu (x i - 1) := fun x ↦ by
    change (ANNChain.cons l1 (ANNChain.single l2)).realize relu x = _
    rw [ANNChain.realize_cons, ANNChain.realize_single, hl1_eval]; ext i
    rw [AffineLayer.eval_apply]; rcases hfin2 i with rfl | rfl <;>
      simp [l2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, multidimAct_apply] <;> ring
  have hvalid : ValidChainBounds milpAnn.chain bounds (linftyClosedBall x₀ ε) := by
    refine ⟨fun x hx j ↦ ?_, trivial⟩
    have hc (i : Fin 2) := abs_le.mp (by simpa [x₀, ε] using
      (mem_linftyClosedBall_coord_iff (by norm_num : 0 ≤ ε)).mp hx i)
    rw [hl1_eval]; fin_cases j <;> simp [bounds] <;> constructor <;> linarith [hc 0, hc 1]
  exact ⟨by simpa [γp] using meap_robust_on_ball w γp x₀ ε y (fun _ ↦ by norm_num),
    meap_unstable_of_lt w γp x₀ (by norm_num) 0 (by norm_num)
      (by simp [ε, w, l1Norm_def, Fin.sum_univ_two]; norm_num),
    realizeAt_meapPairANN w γp x₀ 0,
    (by refine constOnBoxProjANN_comp_robust ψ (ANN.inDim_idRelu 2) (ANN.outDim_idRelu 2)
          (-1) 1 t x₀ (fun _ ↦ by norm_num [x₀, ε]) (fun _ ↦ by norm_num [x₀, ε]) y
          (by norm_num) fun k hk ↦ ?_
        rw [ANN.realize_idRelu 2 t]; obtain rfl : k = 1 := (hfin2 k).resolve_left hk
        simp [y, t]),
    (by refine inputCorner_robust x₀ A (by norm_num) (by norm_num) y hCorner βCorner (fun k hk ↦
          by simp only [hCorner, hk, ↓reduceIte]; exact convexOn_reluHingeSum
               (convex_activeBox x₀ A ε) (fun _ ↦ by norm_num) aHinge bHinge) fun k hk ↦ ?_
        obtain rfl : k = 1 := (hfin2 k).resolve_left hk
        have hsup : Finset.univ.sup' Finset.univ_nonempty
            (fun b : A → Bool ↦ hCorner 1 (activeCornerProj x₀ A ε b)) = 2 := by
          refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ ?_) ?_
          · have hi := (reluHingeSum_instability_interval x₀ A (by norm_num : 0 ≤ ε) aHinge
              bHinge (fun _ ↦ rfl) 0).1 _ (activeCornerProj_mem_activeBox x₀ A (by norm_num) b)
            simp only [hCorner, hk, ↓reduceIte, reluHingeSum_def, Finset.univ_unique,
              Fin.default_eq_zero, Finset.sum_singleton, cHinge, one_mul, relu_def]
            exact max_le (by simpa [ε, aHinge, l1Norm_def, A] using hi.2) (by norm_num)
          · have hval : hCorner 1 (activeCornerProj x₀ A ε (fun _ ↦ true)) = 2 := by
              simp [hCorner, hk, reluHingeSum_def, cHinge, bHinge, aHinge, x₀, ε, dotProduct, A]
              norm_num [relu_def]
            exact hval ▸ Finset.le_sup'
              (fun b : A → Bool ↦ hCorner 1 (activeCornerProj x₀ A ε b)) (Finset.mem_univ _)
        rw [hsup]; simp [βCorner]; norm_num),
    hvalid,
    (by rw [chainMilpFeasible_iff_realize milpAnn.chain bounds hvalid
          (mem_linftyClosedBall_self x₀ (by norm_num)) t, hreal_milp]
        ext i; simp [x₀, t, relu_def]),
    (by refine exactRadius_milp_robust milpAnn rfl rfl bounds x₀ ε hvalid y (fun _ ↦ 2) ?_
          (fun _ _ ↦ by norm_num [ε])
        intro k hk t' δ _ _ hδ ⟨v, hfv, hle⟩
        have hreal := (chainMilpFeasible_iff_realize milpAnn.chain bounds hvalid hδ v).mp hfv
        have hc := (mem_linftyClosedBall_coord_iff (by norm_num : 0 ≤ ε)).mp hδ
        have hv (i : Fin 2) : v i = t i := (congrFun hreal i).trans ((congrFun (hreal_milp _)
          i).trans (constOnBox_scalar (by norm_num [x₀, ε]) (by norm_num [x₀, ε]) (hc i)))
        obtain rfl : k = 1 := (hfin2 k).resolve_left hk
        have h0 := hv 0; have h1 := hv 1; simp [t] at h0 h1; change v 0 ≤ v 1 at hle; linarith)⟩

end Papers.arxiv_2605_17153
