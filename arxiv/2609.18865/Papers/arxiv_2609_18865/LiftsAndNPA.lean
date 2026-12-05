module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, Chenghua Liu,
   "Quantum Behaviors Are Not Semialgebraic", arXiv:2609.18865 (v1),
   https://arxiv.org/abs/2609.18865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.Spectrahedron
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2609_18865.Dilations
public import Papers.arxiv_2609_18865.QuadraticCurve
public import TauCeti.LinearAlgebra.Matrix.Realify

import PaperLib.Analysis.TotalPositivity.PosDefCriterion
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Semialgebraic Lifts, Spectrahedra, the NPA Hierarchy, and Analytic Lift Witnesses

Finite semialgebraic projection lifts and real/complex semidefinite lifts, the complete
Navascués–Pironio–Acín (NPA) semidefinite hierarchy
$\mathcal{Q}_\ell$ and the almost-quantum level $\tilde{\mathcal{Q}} = \mathcal{Q}_{1+AB}$
(L473–493, L1178–1194), and punctured/unbounded real-analytic lift witnesses for
$\alpha_m = 2 - 2/m$ (Remark *Scope of the analytic statement*, L1128–1142).

## Main declarations

* `Papers.arxiv_2609_18865.isSemialgebraicBehaviorSet_of_exists_aux`,
  `Papers.arxiv_2609_18865.isSemialgebraic_spectrahedron_real`,
  `Papers.arxiv_2609_18865.isSemialgebraicBehaviorSet_of_realSDPLift`:
  Tarski–Seidenberg projection closure and semialgebraicity of real symmetric SDP lifts.
* `Papers.arxiv_2609_18865.complexLmiEval`,
  `Papers.arxiv_2609_18865.posSemidef_iff_posSemidef_realify`,
  `Papers.arxiv_2609_18865.isSemialgebraic_complexSpectrahedron`,
  `Papers.arxiv_2609_18865.isSemialgebraicBehaviorSet_of_complexSDPLift`:
  complex Hermitian LMIs, realification of positive semidefiniteness, and complex SDP lifts.
* `Papers.arxiv_2609_18865.NPAWordIdx`, `Papers.arxiv_2609_18865.stammerReduce`,
  `Papers.arxiv_2609_18865.npaNormalForm`, `Papers.arxiv_2609_18865.NPAHierarchyLevel`,
  `Papers.arxiv_2609_18865.commutingOperatorCorrelations_subset_npaHierarchyLevel`,
  `Papers.arxiv_2609_18865.npaHierarchyLevel_antitone`,
  `Papers.arxiv_2609_18865.isSemialgebraicBehaviorSet_npaHierarchyLevel`,
  `Papers.arxiv_2609_18865.AlmostQuantumCorrelations`,
  `Papers.arxiv_2609_18865.commutingOperatorCorrelations_subset_almostQuantumCorrelations`,
  `Papers.arxiv_2609_18865.isSemialgebraicBehaviorSet_almostQuantumCorrelations`:
  NPA levels $\mathcal{Q}_\ell$ and almost-quantum set $\tilde{\mathcal{Q}}$, inclusions of
  $C_{qc}$, antitonicity, and semialgebraicity.
* `Papers.arxiv_2609_18865.punctured_sin_zero_iff_discreteAlpha`,
  `Papers.arxiv_2609_18865.analyticOnNhd_punctured_sin`,
  `Papers.arxiv_2609_18865.unbounded_analytic_lift_iff_discreteAlpha`,
  `Papers.arxiv_2609_18865.analyticOnNhd_unbounded_lift_constraints`:
  punctured-domain and unbounded-auxiliary real-analytic descriptions of $\alpha_m = 2 - 2/m$.

## Source correspondence & errata

`prl-Nonsemialgebraicity.tex`, ,  (L444–456, L1145–1161);
L473–493, L1178–1194; Remark *Scope of the analytic statement* (L1128–1142). Errata: None.
Built solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix Topology
open CStarAlgebra Matrix Set

namespace Papers.arxiv_2609_18865

/-! ### 1. Finite Semialgebraic Projections and Real/Complex SDP Lifts -/

/-- **Tarski–Seidenberg projection for behavior sets (`eq:lift`, `supp:cor:lifts`).** -/
theorem isSemialgebraicBehaviorSet_of_exists_aux {X Y A B τ : Type*} [Finite τ]
    {Z : Set (((X × Y × A × B) ⊕ τ) → ℝ)} (hZ : TauCeti.IsSemialgebraic Z) :
    IsSemialgebraicBehaviorSet
      {p : BipartiteCorrelation X Y A B |
        ∃ z : τ → ℝ, Sum.elim (behaviorFlattenEquiv X Y A B p) z ∈ Z} := by
  rw [isSemialgebraicBehaviorSet_iff]
  convert hZ.setOf_exists_sumElim using 1; ext v; simp

/-- **Semialgebraicity of real symmetric spectrahedra (`supp:cor:lifts`).** -/
theorem isSemialgebraic_spectrahedron_real {d : ℕ} {σ : Type*} [Fintype σ]
    (H₀ : Matrix (Fin d) (Fin d) ℝ) (H : σ → Matrix (Fin d) (Fin d) ℝ)
    (hH₀ : H₀.IsSymm) (hH : ∀ l, (H l).IsSymm) :
    TauCeti.IsSemialgebraic (Matrix.spectrahedron H₀ H) := by
  let P : Matrix (Fin d) (Fin d) (MvPolynomial σ ℝ) :=
    Matrix.of fun i j ↦ MvPolynomial.C (H₀ i j) + ∑ l : σ, MvPolynomial.C (H l i j) * .X l
  have hmap (u : σ → ℝ) : P.map (MvPolynomial.eval u) = Matrix.lmiEval H₀ H u := by
    ext i j; simp [P, Matrix.lmiEval_apply, mul_comm]
  have heq : Matrix.spectrahedron H₀ H =
      ⋂ s : Finset (Fin d), {u : σ → ℝ | 0 ≤ MvPolynomial.eval u (P.principalMinor s)} := by
    ext u; simp only [Matrix.mem_spectrahedron_iff, Set.mem_iInter, Set.mem_ofPred]
    rw [(Matrix.isHermitian_iff_isSymm.mpr
      (Matrix.isSymm_lmiEval hH₀ hH u)).posSemidef_iff_principalMinor_nonneg]
    exact forall_congr' fun s ↦ by rw [← hmap u, Matrix.principalMinor_map]
  rw [heq]
  exact TauCeti.IsSemialgebraic.iInter fun s ↦
    TauCeti.isSemialgebraic_eval_nonneg (P.principalMinor s)

private lemma isSemialgebraic_affine_eq_zero {ι : Type*} [Fintype ι] (c₀ : ℝ) (c : ι → ℝ) :
    TauCeti.IsSemialgebraic {u : ι → ℝ | c₀ + ∑ l : ι, u l * c l = 0} := by
  convert TauCeti.isSemialgebraic_eval_eq_zero
    (MvPolynomial.C c₀ + ∑ l : ι, MvPolynomial.C (c l) * MvPolynomial.X l) using 1
  ext u; simp [mul_comm]

/-- **Semialgebraicity of finite real semidefinite lifts (`supp:cor:lifts`).** -/
theorem isSemialgebraicBehaviorSet_of_realSDPLift
    {X Y A B τ κ μ : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype τ]
    [Finite κ] [Finite μ] (d : κ → ℕ) (H₀ : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (H : ∀ k : κ, ((X × Y × A × B) ⊕ τ) → Matrix (Fin (d k)) (Fin (d k)) ℝ)
    (hH₀ : ∀ k, (H₀ k).IsSymm) (hH : ∀ k l, (H k l).IsSymm)
    (c₀ : μ → ℝ) (c : μ → ((X × Y × A × B) ⊕ τ) → ℝ) :
    IsSemialgebraicBehaviorSet
      {p : BipartiteCorrelation X Y A B | ∃ z : τ → ℝ,
        (∀ k : κ,
          Sum.elim (behaviorFlattenEquiv X Y A B p) z ∈ Matrix.spectrahedron (H₀ k) (H k)) ∧
        (∀ m : μ, c₀ m + ∑ l, Sum.elim (behaviorFlattenEquiv X Y A B p) z l * c m l = 0)} := by
  have hZ : TauCeti.IsSemialgebraic
      ((⋂ k : κ, Matrix.spectrahedron (H₀ k) (H k)) ∩
        (⋂ m : μ, {u | c₀ m + ∑ l, u l * c m l = 0})) :=
    (TauCeti.IsSemialgebraic.iInter fun k ↦
      isSemialgebraic_spectrahedron_real (H₀ k) (H k) (hH₀ k) (hH k)).inter
      (TauCeti.IsSemialgebraic.iInter fun m ↦ isSemialgebraic_affine_eq_zero (c₀ m) (c m))
  convert isSemialgebraicBehaviorSet_of_exists_aux hZ using 1; ext p; simp

/-- Complex Hermitian affine matrix pencil evaluation $H_0 + \sum_{l \in \iota} u_l H_l$. -/
def complexLmiEval {ι n : Type*} [Fintype ι] (H₀ : Matrix n n ℂ)
    (H : ι → Matrix n n ℂ) (u : ι → ℝ) : Matrix n n ℂ :=
  H₀ + ∑ l : ι, (u l : ℂ) • H l

/-- Definitional formula for `complexLmiEval`. -/
theorem complexLmiEval_def {ι n : Type*} [Fintype ι] (H₀ : Matrix n n ℂ)
    (H : ι → Matrix n n ℂ) (u : ι → ℝ) :
    complexLmiEval H₀ H u = H₀ + ∑ l : ι, (u l : ℂ) • H l := by rfl

/-- Entrywise evaluation of `complexLmiEval`. -/
@[simp, grind =]
theorem complexLmiEval_apply {ι n : Type*} [Fintype ι] (H₀ : Matrix n n ℂ)
    (H : ι → Matrix n n ℂ) (u : ι → ℝ) (i j : n) :
    complexLmiEval H₀ H u i j = H₀ i j + ∑ l : ι, (u l : ℂ) * H l i j := by
  simp [complexLmiEval, Matrix.sum_apply]

/-- `complexLmiEval H₀ H u` is Hermitian whenever `H₀` and all `H l` are Hermitian. -/
theorem isHermitian_complexLmiEval {ι n : Type*} [Fintype ι] {H₀ : Matrix n n ℂ}
    {H : ι → Matrix n n ℂ} (hH₀ : H₀.IsHermitian) (hH : ∀ l, (H l).IsHermitian)
    (u : ι → ℝ) : (complexLmiEval H₀ H u).IsHermitian := by
  rw [Matrix.IsHermitian, complexLmiEval_def, conjTranspose_add, conjTranspose_sum, hH₀.eq]
  exact congrArg (H₀ + ·) (Finset.sum_congr rfl fun l _ ↦ by
    rw [conjTranspose_smul, (hH l).eq]; simp)

private lemma isHermitian_realify_iff {n : Type*} {M : Matrix n n ℂ} :
    M.realify.IsHermitian ↔ M.IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  change M.realifyᵀ = M.realify ↔ Mᴴ = M
  rw [← Matrix.realify_conjTranspose, Matrix.realify_inj]

private lemma im_star_dotProduct_mulVec_eq_zero {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (z : n → ℂ) : (star z ⬝ᵥ (M *ᵥ z)).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
    starRingEnd_self_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (starRingEnd ℂ) (M j i) = M i j from congr_fun (congr_fun hM.eq i) j]; ring

/-- **Realification of complex positive semidefiniteness (`supp:cor:lifts`).** -/
theorem posSemidef_iff_posSemidef_realify {n : Type*} [Finite n] {M : Matrix n n ℂ} :
    M.PosSemidef ↔ M.realify.PosSemidef := by
  cases nonempty_fintype n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec,
    isHermitian_realify_iff]
  refine and_congr_right fun hM ↦ ⟨fun hpos v ↦ ?_, fun hpos z ↦ ?_⟩
  · let z : n → ℂ := fun i ↦ ⟨v (Sum.inl i), v (Sum.inr i)⟩
    have hv : Sum.elim (fun i ↦ RCLike.re (z i)) (fun i ↦ RCLike.im (z i)) = v := by
      ext (i | i) <;> rfl
    have h2 := Matrix.dotProduct_realify_mulVec M z
    rw [hv, RCLike.re_to_complex] at h2
    rw [star_trivial, h2]; exact (Complex.nonneg_iff.mp (hpos z)).1
  · rw [Complex.nonneg_iff]
    refine ⟨?_, (im_star_dotProduct_mulVec_eq_zero hM z).symm⟩
    have h1 := hpos (Sum.elim (fun i ↦ RCLike.re (z i)) (fun i ↦ RCLike.im (z i)))
    have h2 := Matrix.dotProduct_realify_mulVec M z
    rw [star_trivial] at h1; rw [RCLike.re_to_complex] at h2; rwa [← h2]

private lemma realify_complexLmiEval {ι n : Type*} [Fintype ι] (H₀ : Matrix n n ℂ)
    (H : ι → Matrix n n ℂ) (u : ι → ℝ) :
    (complexLmiEval H₀ H u).realify = Matrix.lmiEval H₀.realify (fun l ↦ (H l).realify) u := by
  ext (i | i) (j | j) <;>
    simp [complexLmiEval_apply, Matrix.lmiEval_apply, Matrix.realify_apply_inl_inl,
      Matrix.realify_apply_inl_inr, Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr,
      Complex.re_sum, Complex.im_sum]; ring

/-- **Semialgebraicity of complex Hermitian spectrahedra (`supp:cor:lifts`).** -/
theorem isSemialgebraic_complexSpectrahedron {d : ℕ} {σ : Type*} [Fintype σ]
    (H₀ : Matrix (Fin d) (Fin d) ℂ) (H : σ → Matrix (Fin d) (Fin d) ℂ)
    (hH₀ : H₀.IsHermitian) (hH : ∀ l, (H l).IsHermitian) :
    TauCeti.IsSemialgebraic {u : σ → ℝ | (complexLmiEval H₀ H u).PosSemidef} := by
  let e : Fin (d + d) ≃ Fin d ⊕ Fin d := finSumFinEquiv.symm
  let B₀ : Matrix (Fin (d + d)) (Fin (d + d)) ℝ := H₀.realify.submatrix e e
  let B : σ → Matrix (Fin (d + d)) (Fin (d + d)) ℝ := fun l ↦ (H l).realify.submatrix e e
  convert isSemialgebraic_spectrahedron_real B₀ B (hH₀.isSymm_realify.submatrix e)
    (fun l ↦ (hH l).isSymm_realify.submatrix e) using 1
  ext u
  rw [Set.mem_ofPred, posSemidef_iff_posSemidef_realify, ← Matrix.posSemidef_submatrix_equiv e,
    realify_complexLmiEval, Matrix.mem_spectrahedron_iff]
  rw [show (Matrix.lmiEval H₀.realify (fun l ↦ (H l).realify) u).submatrix e e =
    Matrix.lmiEval B₀ B u by ext i j; simp [B₀, B, Matrix.lmiEval_apply]]

/-- **Semialgebraicity of finite complex Hermitian semidefinite lifts (`supp:cor:lifts`).** -/
theorem isSemialgebraicBehaviorSet_of_complexSDPLift
    {X Y A B τ κ μ : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype τ]
    [Finite κ] [Finite μ] (d : κ → ℕ) (H₀ : ∀ k : κ, Matrix (Fin (d k)) (Fin (d k)) ℂ)
    (H : ∀ k : κ, ((X × Y × A × B) ⊕ τ) → Matrix (Fin (d k)) (Fin (d k)) ℂ)
    (hH₀ : ∀ k, (H₀ k).IsHermitian) (hH : ∀ k l, (H k l).IsHermitian)
    (c₀ : μ → ℝ) (c : μ → ((X × Y × A × B) ⊕ τ) → ℝ) :
    IsSemialgebraicBehaviorSet
      {p : BipartiteCorrelation X Y A B | ∃ z : τ → ℝ,
        (∀ k : κ, (complexLmiEval (H₀ k) (H k)
          (Sum.elim (behaviorFlattenEquiv X Y A B p) z)).PosSemidef) ∧
        (∀ m : μ, c₀ m + ∑ l, Sum.elim (behaviorFlattenEquiv X Y A B p) z l * c m l = 0)} := by
  have hZ : TauCeti.IsSemialgebraic
      ((⋂ k : κ, {u | (complexLmiEval (H₀ k) (H k) u).PosSemidef}) ∩
        (⋂ m : μ, {u | c₀ m + ∑ l, u l * c m l = 0})) :=
    (TauCeti.IsSemialgebraic.iInter fun k ↦
      isSemialgebraic_complexSpectrahedron (H₀ k) (H k) (hH₀ k) (hH k)).inter
      (TauCeti.IsSemialgebraic.iInter fun m ↦ isSemialgebraic_affine_eq_zero (c₀ m) (c m))
  convert isSemialgebraicBehaviorSet_of_exists_aux hZ using 1; ext p; simp

/-! ### 2. The Navascués–Pironio–Acín (NPA) Hierarchy and Almost-Quantum Set -/

/-- Finite index type of Alice/Bob projector words of length `≤ ℓ` at NPA level `ℓ`. -/
abbrev NPAWordIdx (X Y : Type*) (ℓ : ℕ) : Type _ :=
  Σ k : Fin (ℓ + 1), Fin k.1 → X ⊕ Y

/-- Adjacent idempotent stammer reduction (`a :: a :: rest ↦ a :: rest`) for $P^2 = P$. -/
def stammerReduce {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: rest =>
    if a = b then stammerReduce (b :: rest) else a :: stammerReduce (b :: rest)

@[simp, grind =]
theorem stammerReduce_nil {α : Type*} [DecidableEq α] :
    stammerReduce ([] : List α) = [] := by rfl

@[simp, grind =]
theorem stammerReduce_singleton {α : Type*} [DecidableEq α] (a : α) :
    stammerReduce [a] = [a] := by rfl

@[simp, grind =]
theorem stammerReduce_cons_cons {α : Type*} [DecidableEq α] (a b : α) (rest : List α) :
    stammerReduce (a :: b :: rest) =
      if a = b then stammerReduce (b :: rest) else a :: stammerReduce (b :: rest) := by rfl

/-- Canonical normal form of a bipartite projector word under $[A_x, B_y] = 0$, $A_x^2 = A_x$, and
$B_y^2 = B_y$: filter Alice and Bob letters in order, then apply `stammerReduce` to each. -/
def npaNormalForm {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (w : List (X ⊕ Y)) : List X × List Y :=
  (stammerReduce (w.filterMap Sum.getLeft?), stammerReduce (w.filterMap Sum.getRight?))

/-- Definitional formula for `npaNormalForm`. -/
theorem npaNormalForm_def {X Y : Type*} [DecidableEq X] [DecidableEq Y] (w : List (X ⊕ Y)) :
    npaNormalForm w =
      (stammerReduce (w.filterMap Sum.getLeft?), stammerReduce (w.filterMap Sum.getRight?)) := by
  rfl

@[simp, grind =]
theorem npaNormalForm_nil {X Y : Type*} [DecidableEq X] [DecidableEq Y] :
    npaNormalForm ([] : List (X ⊕ Y)) = ([], []) := by rfl

/-- Length-`1` Alice word index for input `x : X` at NPA level `ℓ ≥ 1`. -/
def npaAliceIdx {X Y : Type*} {ℓ : ℕ} (h1 : 1 ≤ ℓ) (x : X) : NPAWordIdx X Y ℓ :=
  ⟨⟨1, by omega⟩, fun _ ↦ Sum.inl x⟩

/-- Length-`1` Bob word index for input `y : Y` at NPA level `ℓ ≥ 1`. -/
def npaBobIdx {X Y : Type*} {ℓ : ℕ} (h1 : 1 ≤ ℓ) (y : Y) : NPAWordIdx X Y ℓ :=
  ⟨⟨1, by omega⟩, fun _ ↦ Sum.inr y⟩

/-- **Level-`ℓ` Navascués–Pironio–Acín (NPA) hierarchy $\mathcal{Q}_\ell$** (L473–485,
L1178–1194). -/
def NPAHierarchyLevel (X Y : Type*) [DecidableEq X] [DecidableEq Y]
    (ℓ : ℕ) : Set (BipartiteCorrelation X Y Output2 Output2) :=
  {p | ∃ Γ : Matrix (NPAWordIdx X Y ℓ) (NPAWordIdx X Y ℓ) ℂ,
    Γ.PosSemidef ∧ Γ ⟨0, Fin.elim0⟩ ⟨0, Fin.elim0⟩ = 1 ∧
    (∀ u₁ v₁ u₂ v₂ : NPAWordIdx X Y ℓ,
      npaNormalForm ((List.ofFn u₁.2).reverse ++ List.ofFn v₁.2) =
        npaNormalForm ((List.ofFn u₂.2).reverse ++ List.ofFn v₂.2) → Γ u₁ v₁ = Γ u₂ v₂) ∧
    (∀ (h1 : 1 ≤ ℓ) (x : X) (y : Y),
      p x y 1 1 = (Γ (npaAliceIdx h1 x) (npaBobIdx h1 y)).re ∧
      p x y 1 0 =
        (Γ ⟨0, Fin.elim0⟩ (npaAliceIdx h1 x) - Γ (npaAliceIdx h1 x) (npaBobIdx h1 y)).re ∧
      p x y 0 1 =
        (Γ ⟨0, Fin.elim0⟩ (npaBobIdx h1 y) - Γ (npaAliceIdx h1 x) (npaBobIdx h1 y)).re ∧
      p x y 0 0 =
        (1 - Γ ⟨0, Fin.elim0⟩ (npaAliceIdx h1 x) - Γ ⟨0, Fin.elim0⟩ (npaBobIdx h1 y) +
          Γ (npaAliceIdx h1 x) (npaBobIdx h1 y)).re)}

/-- Membership characterization for `NPAHierarchyLevel`. -/
@[simp, grind =]
theorem mem_npaHierarchyLevel_iff {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {ℓ : ℕ} {p : BipartiteCorrelation X Y Output2 Output2} :
    p ∈ NPAHierarchyLevel X Y ℓ ↔
      ∃ Γ : Matrix (NPAWordIdx X Y ℓ) (NPAWordIdx X Y ℓ) ℂ,
        Γ.PosSemidef ∧ Γ ⟨0, Fin.elim0⟩ ⟨0, Fin.elim0⟩ = 1 ∧
        (∀ u₁ v₁ u₂ v₂ : NPAWordIdx X Y ℓ,
          npaNormalForm ((List.ofFn u₁.2).reverse ++ List.ofFn v₁.2) =
            npaNormalForm ((List.ofFn u₂.2).reverse ++ List.ofFn v₂.2) → Γ u₁ v₁ = Γ u₂ v₂) ∧
        (∀ (h1 : 1 ≤ ℓ) (x : X) (y : Y),
          p x y 1 1 = (Γ (npaAliceIdx h1 x) (npaBobIdx h1 y)).re ∧
          p x y 1 0 =
            (Γ ⟨0, Fin.elim0⟩ (npaAliceIdx h1 x) - Γ (npaAliceIdx h1 x) (npaBobIdx h1 y)).re ∧
          p x y 0 1 =
            (Γ ⟨0, Fin.elim0⟩ (npaBobIdx h1 y) - Γ (npaAliceIdx h1 x) (npaBobIdx h1 y)).re ∧
          p x y 0 0 =
            (1 - Γ ⟨0, Fin.elim0⟩ (npaAliceIdx h1 x) - Γ ⟨0, Fin.elim0⟩ (npaBobIdx h1 y) +
              Γ (npaAliceIdx h1 x) (npaBobIdx h1 y)).re) := by rfl

private lemma prod_map_stammerReduce {α M : Type*} [DecidableEq α] [Monoid M]
    (P : α → M) (hP : ∀ a, P a * P a = P a) :
    ∀ l : List α, ((stammerReduce l).map P).prod = (l.map P).prod
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    rw [stammerReduce_cons_cons]; split_ifs with hab
    · subst hab; rw [prod_map_stammerReduce P hP (a :: rest)]
      simp only [List.map_cons, List.prod_cons, ← mul_assoc, hP a]
    · simp only [List.map_cons, List.prod_cons, prod_map_stammerReduce P hP (b :: rest)]

private lemma commute_prod_map {α M : Type*} [Monoid M] (P : α → M) (q : M)
    (hq : ∀ a, P a * q = q * P a) : ∀ l : List α, (l.map P).prod * q = q * (l.map P).prod
  | [] => by simp
  | a :: rest => by
    simp only [List.map_cons, List.prod_cons, mul_assoc, commute_prod_map P q hq rest]
    rw [← mul_assoc, hq a, mul_assoc]

private def evalWord {X Y H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : X → H →L[ℂ] H) (B : Y → H →L[ℂ] H) (w : List (X ⊕ Y)) : H →L[ℂ] H :=
  (w.map (Sum.elim A B)).prod

private lemma evalWord_append {X Y H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : X → H →L[ℂ] H) (B : Y → H →L[ℂ] H) (w₁ w₂ : List (X ⊕ Y)) :
    evalWord A B (w₁ ++ w₂) = evalWord A B w₁ * evalWord A B w₂ := by
  simp [evalWord, List.map_append, List.prod_append]

private lemma star_evalWord {X Y H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : X → H →L[ℂ] H} {B : Y → H →L[ℂ] H}
    (hA : ∀ x, IsStarProjection (A x)) (hB : ∀ y, IsStarProjection (B y)) :
    ∀ w : List (X ⊕ Y), star (evalWord A B w) = evalWord A B w.reverse
  | [] => by simp [evalWord]
  | s :: rest => by
    have hs : star (Sum.elim A B s) = Sum.elim A B s := by
      cases s with
      | inl x => exact (hA x).isSelfAdjoint.star_eq
      | inr y => exact (hB y).isSelfAdjoint.star_eq
    calc star (evalWord A B (s :: rest))
        = star (evalWord A B rest) * star (Sum.elim A B s) := by simp [evalWord, star_mul]
      _ = evalWord A B rest.reverse * evalWord A B [s] := by
            rw [star_evalWord hA hB rest, hs]; simp [evalWord]
      _ = evalWord A B (s :: rest).reverse := by rw [List.reverse_cons, evalWord_append]

private lemma evalWord_eq_normalForm {X Y H : Type*} [DecidableEq X] [DecidableEq Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : X → H →L[ℂ] H} {B : Y → H →L[ℂ] H}
    (hA : ∀ x, IsStarProjection (A x)) (hB : ∀ y, IsStarProjection (B y))
    (hAB : ∀ x y, A x * B y = B y * A x) (w : List (X ⊕ Y)) :
    evalWord A B w = ((npaNormalForm w).1.map A).prod * ((npaNormalForm w).2.map B).prod := by
  rw [npaNormalForm_def, prod_map_stammerReduce A (fun x ↦ (hA x).isIdempotentElem),
    prod_map_stammerReduce B (fun y ↦ (hB y).isIdempotentElem)]
  induction w with
  | nil => simp [evalWord]
  | cons s rest ih =>
    cases s with
    | inl x =>
      simp only [evalWord, List.map_cons, List.prod_cons, Sum.elim_inl, List.filterMap_cons,
        Sum.getLeft?_inl, Sum.getRight?_inl, mul_assoc]; rw [← ih]; rfl
    | inr y =>
      simp only [evalWord, List.map_cons, List.prod_cons, Sum.elim_inr, List.filterMap_cons,
        Sum.getLeft?_inr, Sum.getRight?_inr]
      have hcomm := commute_prod_map A (B y) (fun x ↦ hAB x y) (rest.filterMap Sum.getLeft?)
      rw [show (List.map (Sum.elim A B) rest).prod = evalWord A B rest from rfl, ih, ← mul_assoc,
        ← hcomm, mul_assoc]

private lemma posSemidef_gramMatrix {W H : Type*} [Finite W] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (φ : W → H) :
    (Matrix.of fun u v ↦ ⟪φ u, φ v⟫_ℂ).PosSemidef := by
  cases nonempty_fintype W
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext u v; simp [Matrix.conjTranspose_apply], fun c ↦ ?_⟩
  have hsum : star c ⬝ᵥ ((Matrix.of fun u v ↦ ⟪φ u, φ v⟫_ℂ) *ᵥ c) =
      ⟪∑ u : W, c u • φ u, ∑ v : W, c v • φ v⟫_ℂ := by
    rw [sum_inner]
    simp only [dotProduct, mulVec, Matrix.of_apply, inner_sum, inner_smul_left, inner_smul_right,
      Finset.mul_sum, Pi.star_apply, RCLike.star_def]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  have hv : ⟪∑ u : W, c u • φ u, ∑ v : W, c v • φ v⟫_ℂ =
      ((‖∑ u : W, c u • φ u‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [hsum, hv]
  exact Complex.nonneg_iff.mpr
    ⟨by rw [Complex.ofReal_re]; exact sq_nonneg _, by rw [Complex.ofReal_im]⟩

/-- **Inclusion $C_{qc} \subseteq \mathcal{Q}_\ell$ (`L473–474`, `L1178–1180`).** -/
theorem commutingOperatorCorrelations_subset_npaHierarchyLevel
    (X Y : Type*) [Finite X] [Finite Y] [DecidableEq X] [DecidableEq Y] (ℓ : ℕ) :
    CommutingOperatorCorrelations X Y Output2 Output2 ⊆ NPAHierarchyLevel X Y ℓ := by
  intro p hp
  obtain ⟨H, _, _, _, A, B, ψ, hψ, hA, hB, hAB, hp_eq⟩ :=
    exists_commuting_projection_repr_of_mem_cqc hp
  let φ : NPAWordIdx X Y ℓ → H := fun u ↦ evalWord A B (List.ofFn u.2) ψ
  let Γ : Matrix (NPAWordIdx X Y ℓ) (NPAWordIdx X Y ℓ) ℂ := Matrix.of fun u v ↦ ⟪φ u, φ v⟫_ℂ
  have hΓ_entry (u v : NPAWordIdx X Y ℓ) :
      Γ u v = ⟪ψ, evalWord A B ((List.ofFn u.2).reverse ++ List.ofFn v.2) ψ⟫_ℂ := by
    change ⟪evalWord A B (List.ofFn u.2) ψ, evalWord A B (List.ofFn v.2) ψ⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      star_evalWord hA hB, evalWord_append]; rfl
  refine ⟨Γ, posSemidef_gramMatrix φ, ?_, fun u₁ v₁ u₂ v₂ hnf ↦ ?_, fun h1 x y ↦ ?_⟩
  · change ⟪evalWord A B (List.ofFn (Fin.elim0 : Fin 0 → X ⊕ Y)) ψ,
        evalWord A B (List.ofFn (Fin.elim0 : Fin 0 → X ⊕ Y)) ψ⟫_ℂ = 1
    simp [evalWord, inner_self_eq_norm_sq_to_K, hψ]
  · rw [hΓ_entry, hΓ_entry, evalWord_eq_normalForm hA hB hAB,
      evalWord_eq_normalForm hA hB hAB, hnf]
  · have ha : evalWord A B (List.ofFn (npaAliceIdx (Y := Y) h1 x).2) = A x := by
      simp [npaAliceIdx, evalWord]
    have hb : evalWord A B (List.ofFn (npaBobIdx (X := X) h1 y).2) = B y := by
      simp [npaBobIdx, evalWord]
    have he : evalWord A B (List.ofFn (⟨0, Fin.elim0⟩ : NPAWordIdx X Y ℓ).2) = 1 := by
      simp [evalWord]
    have hΓab : Γ (npaAliceIdx h1 x) (npaBobIdx h1 y) = ⟪ψ, (A x * B y) ψ⟫_ℂ := by
      change ⟪evalWord A B _ ψ, evalWord A B _ ψ⟫_ℂ = _
      rw [ha, hb, ← ContinuousLinearMap.adjoint_inner_right, (hA x).isSelfAdjoint.adjoint_eq]; rfl
    have hΓea : Γ ⟨0, Fin.elim0⟩ (npaAliceIdx h1 x) = ⟪ψ, A x ψ⟫_ℂ := by
      change ⟪evalWord A B _ ψ, evalWord A B _ ψ⟫_ℂ = _; rw [he, ha]; rfl
    have hΓeb : Γ ⟨0, Fin.elim0⟩ (npaBobIdx h1 y) = ⟪ψ, B y ψ⟫_ℂ := by
      change ⟪evalWord A B _ ψ, evalWord A B _ ψ⟫_ℂ = _; rw [he, hb]; rfl
    refine ⟨by rw [hp_eq x y 1 1, hΓab]; simp, ?_, ?_, ?_⟩
    · rw [hp_eq x y 1 0, hΓea, hΓab]
      simp [show (A x * (1 - B y)) ψ = A x ψ - (A x * B y) ψ by simp [mul_sub]]
    · rw [hp_eq x y 0 1, hΓeb, hΓab]
      simp [show ((1 - A x) * B y) ψ = B y ψ - (A x * B y) ψ by simp [sub_mul]]
    · have hop : ((1 - A x) * (1 - B y)) ψ = ψ - A x ψ - B y ψ + (A x * B y) ψ := by
        rw [show (1 - A x) * (1 - B y) = 1 - A x - B y + A x * B y by noncomm_ring]; simp
      rw [hp_eq x y 0 0, hΓea, hΓeb, hΓab]; simp [hop, hψ]

/-- **Antitonicity of the NPA hierarchy**: $\mathcal{Q}_{\ell_2} \subseteq \mathcal{Q}_{\ell_1}$
whenever $\ell_1 \le \ell_2$. -/
theorem npaHierarchyLevel_antitone {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    NPAHierarchyLevel X Y ℓ₂ ⊆ NPAHierarchyLevel X Y ℓ₁ := by
  rintro p ⟨Γ, hΓpos, hΓ0, hΓsym, hΓborn⟩
  let emb : NPAWordIdx X Y ℓ₁ → NPAWordIdx X Y ℓ₂ :=
    fun w ↦ ⟨Fin.castLE (Nat.succ_le_succ h) w.1, w.2⟩
  refine ⟨Γ.submatrix emb emb, hΓpos.submatrix emb, ?_,
    fun u₁ v₁ u₂ v₂ hnf ↦ hΓsym (emb u₁) (emb v₁) (emb u₂) (emb v₂) hnf,
    fun h1 x y ↦ hΓborn (h1.trans h) x y⟩
  simpa [Matrix.submatrix_apply, hΓ0] using
    hΓsym (emb ⟨0, Fin.elim0⟩) (emb ⟨0, Fin.elim0⟩) ⟨0, Fin.elim0⟩ ⟨0, Fin.elim0⟩ rfl

/-- Word index type for the almost-quantum correlation set (level `1 + AB`, L488–490). -/
abbrev AlmostQuantumWordIdx (X Y : Type*) [DecidableEq X] [DecidableEq Y] : Type _ :=
  {w : NPAWordIdx X Y 2 //
    (npaNormalForm (List.ofFn w.2)).1.length ≤ 1 ∧ (npaNormalForm (List.ofFn w.2)).2.length ≤ 1}

/-- Empty word index in `AlmostQuantumWordIdx X Y`. -/
def aqEmptyIdx (X Y : Type*) [DecidableEq X] [DecidableEq Y] : AlmostQuantumWordIdx X Y :=
  ⟨⟨0, Fin.elim0⟩, by simp⟩

/-- Single Alice word index in `AlmostQuantumWordIdx X Y`. -/
def aqAliceIdx {X Y : Type*} [DecidableEq X] [DecidableEq Y] (x : X) : AlmostQuantumWordIdx X Y :=
  ⟨npaAliceIdx (by decide : 1 ≤ 2) x, by simp [npaAliceIdx, npaNormalForm, List.filterMap]⟩

/-- Single Bob word index in `AlmostQuantumWordIdx X Y`. -/
def aqBobIdx {X Y : Type*} [DecidableEq X] [DecidableEq Y] (y : Y) : AlmostQuantumWordIdx X Y :=
  ⟨npaBobIdx (by decide : 1 ≤ 2) y, by simp [npaBobIdx, npaNormalForm, List.filterMap]⟩

/-- **The almost-quantum correlation set $\tilde{\mathcal{Q}} = \mathcal{Q}_{1+AB}$** (L488–490). -/
def AlmostQuantumCorrelations (X Y : Type*) [DecidableEq X] [DecidableEq Y] :
    Set (BipartiteCorrelation X Y Output2 Output2) :=
  {p | ∃ Γ : Matrix (AlmostQuantumWordIdx X Y) (AlmostQuantumWordIdx X Y) ℂ,
    Γ.PosSemidef ∧ Γ (aqEmptyIdx X Y) (aqEmptyIdx X Y) = 1 ∧
    (∀ u₁ v₁ u₂ v₂ : AlmostQuantumWordIdx X Y,
      npaNormalForm ((List.ofFn u₁.1.2).reverse ++ List.ofFn v₁.1.2) =
        npaNormalForm ((List.ofFn u₂.1.2).reverse ++ List.ofFn v₂.1.2) → Γ u₁ v₁ = Γ u₂ v₂) ∧
    (∀ (x : X) (y : Y),
      p x y 1 1 = (Γ (aqAliceIdx x) (aqBobIdx y)).re ∧
      p x y 1 0 = (Γ (aqEmptyIdx X Y) (aqAliceIdx x) - Γ (aqAliceIdx x) (aqBobIdx y)).re ∧
      p x y 0 1 = (Γ (aqEmptyIdx X Y) (aqBobIdx y) - Γ (aqAliceIdx x) (aqBobIdx y)).re ∧
      p x y 0 0 = (1 - Γ (aqEmptyIdx X Y) (aqAliceIdx x) - Γ (aqEmptyIdx X Y) (aqBobIdx y) +
        Γ (aqAliceIdx x) (aqBobIdx y)).re)}

/-- Membership characterization for `AlmostQuantumCorrelations`. -/
@[simp, grind =]
theorem mem_almostQuantumCorrelations_iff {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {p : BipartiteCorrelation X Y Output2 Output2} :
    p ∈ AlmostQuantumCorrelations X Y ↔
      ∃ Γ : Matrix (AlmostQuantumWordIdx X Y) (AlmostQuantumWordIdx X Y) ℂ,
        Γ.PosSemidef ∧ Γ (aqEmptyIdx X Y) (aqEmptyIdx X Y) = 1 ∧
        (∀ u₁ v₁ u₂ v₂ : AlmostQuantumWordIdx X Y,
          npaNormalForm ((List.ofFn u₁.1.2).reverse ++ List.ofFn v₁.1.2) =
            npaNormalForm ((List.ofFn u₂.1.2).reverse ++ List.ofFn v₂.1.2) → Γ u₁ v₁ = Γ u₂ v₂) ∧
        (∀ (x : X) (y : Y),
          p x y 1 1 = (Γ (aqAliceIdx x) (aqBobIdx y)).re ∧
          p x y 1 0 = (Γ (aqEmptyIdx X Y) (aqAliceIdx x) - Γ (aqAliceIdx x) (aqBobIdx y)).re ∧
          p x y 0 1 = (Γ (aqEmptyIdx X Y) (aqBobIdx y) - Γ (aqAliceIdx x) (aqBobIdx y)).re ∧
          p x y 0 0 = (1 - Γ (aqEmptyIdx X Y) (aqAliceIdx x) - Γ (aqEmptyIdx X Y) (aqBobIdx y) +
            Γ (aqAliceIdx x) (aqBobIdx y)).re) := by rfl

/-- Level `2` of the NPA hierarchy is contained in the almost-quantum set
($\mathcal{Q}_2 \subseteq \tilde{\mathcal{Q}}$). -/
theorem npaHierarchyLevel_two_subset_almostQuantumCorrelations
    (X Y : Type*) [DecidableEq X] [DecidableEq Y] :
    NPAHierarchyLevel X Y 2 ⊆ AlmostQuantumCorrelations X Y := by
  rintro p ⟨Γ, hΓpos, hΓ0, hΓsym, hΓborn⟩
  exact ⟨Γ.submatrix Subtype.val Subtype.val, hΓpos.submatrix Subtype.val, hΓ0,
    fun u₁ v₁ u₂ v₂ hnf ↦ hΓsym u₁.1 v₁.1 u₂.1 v₂.1 hnf,
    fun x y ↦ hΓborn (by decide : 1 ≤ 2) x y⟩

/-- **Inclusion $C_{qc} \subseteq \tilde{\mathcal{Q}}$ (`L488–490`).** -/
theorem commutingOperatorCorrelations_subset_almostQuantumCorrelations
    (X Y : Type*) [Finite X] [Finite Y] [DecidableEq X] [DecidableEq Y] :
    CommutingOperatorCorrelations X Y Output2 Output2 ⊆ AlmostQuantumCorrelations X Y :=
  (commutingOperatorCorrelations_subset_npaHierarchyLevel X Y 2).trans
    (npaHierarchyLevel_two_subset_almostQuantumCorrelations X Y)

/-! #### Semialgebraicity of Moment-Matrix Relaxations -/

private def matOfCoords {W : Type*} (z : (W × W) ⊕ (W × W) → ℝ) : Matrix W W ℂ :=
  Matrix.of fun u v ↦ (z (Sum.inl (u, v)) : ℂ) + Complex.I * (z (Sum.inr (u, v)) : ℂ)

private def realifyCoordPoly {W : Type*} :
    W ⊕ W → W ⊕ W → MvPolynomial ((W × W) ⊕ (W × W)) ℝ
  | Sum.inl u, Sum.inl v => MvPolynomial.X (Sum.inl (u, v))
  | Sum.inl u, Sum.inr v => -MvPolynomial.X (Sum.inr (u, v))
  | Sum.inr u, Sum.inl v => MvPolynomial.X (Sum.inr (u, v))
  | Sum.inr u, Sum.inr v => MvPolynomial.X (Sum.inl (u, v))

private lemma isSemialgebraic_posSemidef_matOfCoords {W : Type*} [Finite W] :
    TauCeti.IsSemialgebraic {z : (W × W) ⊕ (W × W) → ℝ | (matOfCoords z).PosSemidef} := by
  classical
  cases nonempty_fintype (W ⊕ W)
  let d := Fintype.card (W ⊕ W)
  let e : Fin d ≃ W ⊕ W := (Fintype.equivFin (W ⊕ W)).symm
  let P : Matrix (Fin d) (Fin d) (MvPolynomial ((W × W) ⊕ (W × W)) ℝ) :=
    Matrix.of fun a b ↦ realifyCoordPoly (e a) (e b)
  have hmap (z : (W × W) ⊕ (W × W) → ℝ) :
      P.map (MvPolynomial.eval z) = (matOfCoords z).realify.submatrix e e := by
    ext a b
    rcases hp : e a with u | u <;> rcases hq : e b with v | v <;>
      simp [P, hp, hq, realifyCoordPoly, matOfCoords, Matrix.realify_apply_inl_inl,
        Matrix.realify_apply_inl_inr, Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr]
  have heq : {z : (W × W) ⊕ (W × W) → ℝ | (matOfCoords z).PosSemidef} =
      (⋂ a : Fin d, ⋂ b : Fin d,
        {z | MvPolynomial.eval z (P b a) = MvPolynomial.eval z (P a b)}) ∩
      (⋂ s : Finset (Fin d), {z | 0 ≤ MvPolynomial.eval z (P.principalMinor s)}) := by
    ext z; simp only [Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter]
    rw [posSemidef_iff_posSemidef_realify, ← Matrix.posSemidef_submatrix_equiv e, ← hmap z]
    refine ⟨fun hpos ↦ ⟨fun a b ↦ ?_, fun s ↦ ?_⟩, fun ⟨hsym, hmin⟩ ↦ ?_⟩
    · simpa [P] using congr_fun (congr_fun (Matrix.isHermitian_iff_isSymm.mp hpos.1).eq a) b
    · rw [← Matrix.principalMinor_map]
      exact hpos.1.posSemidef_iff_principalMinor_nonneg.mp hpos s
    · have hH : (P.map (MvPolynomial.eval z)).IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr (by ext a b; simpa [P] using hsym a b)
      exact hH.posSemidef_iff_principalMinor_nonneg.mpr fun s ↦ by
        rw [Matrix.principalMinor_map]; exact hmin s
  rw [heq]
  exact (TauCeti.IsSemialgebraic.iInter fun a ↦ TauCeti.IsSemialgebraic.iInter fun b ↦
    TauCeti.isSemialgebraic_eval_eq _ _).inter
    (TauCeti.IsSemialgebraic.iInter fun s ↦ TauCeti.isSemialgebraic_eval_nonneg _)

private lemma isSemialgebraicBehaviorSet_momentRelaxation
    {X Y W κ : Type*} [Finite X] [Finite Y] [Finite W] [Finite κ]
    (e₀ : W) (rel : W → W → W → W → Prop) (aW : κ → X → W) (bW : κ → Y → W) :
    IsSemialgebraicBehaviorSet
      {p : BipartiteCorrelation X Y Output2 Output2 | ∃ Γ : Matrix W W ℂ,
        Γ.PosSemidef ∧ Γ e₀ e₀ = 1 ∧
        (∀ u₁ v₁ u₂ v₂ : W, rel u₁ v₁ u₂ v₂ → Γ u₁ v₁ = Γ u₂ v₂) ∧
        (∀ (k : κ) (x : X) (y : Y),
          p x y 1 1 = (Γ (aW k x) (bW k y)).re ∧
          p x y 1 0 = (Γ e₀ (aW k x) - Γ (aW k x) (bW k y)).re ∧
          p x y 0 1 = (Γ e₀ (bW k y) - Γ (aW k x) (bW k y)).re ∧
          p x y 0 0 =
            (1 - Γ e₀ (aW k x) - Γ e₀ (bW k y) + Γ (aW k x) (bW k y)).re)} := by
  let Ω := (X × Y × Output2 × Output2) ⊕ ((W × W) ⊕ (W × W))
  let reV (u v : W) : MvPolynomial Ω ℝ := MvPolynomial.X (Sum.inr (Sum.inl (u, v)))
  let imV (u v : W) : MvPolynomial Ω ℝ := MvPolynomial.X (Sum.inr (Sum.inr (u, v)))
  let pV (x : X) (y : Y) (a b : Output2) : MvPolynomial Ω ℝ := MvPolynomial.X (Sum.inl (x, y, a, b))
  let Srel : Set (W × W × W × W) := {q | rel q.1 q.2.1 q.2.2.1 q.2.2.2}
  let Z : Set (Ω → ℝ) :=
    ((fun w : Ω → ℝ ↦ w ∘ Sum.inr) ⁻¹' {z | (matOfCoords z).PosSemidef}) ∩
    (({w | MvPolynomial.eval w (reV e₀ e₀) = MvPolynomial.eval w 1} ∩
      {w | MvPolynomial.eval w (imV e₀ e₀) = 0}) ∩
    ((⋂ q ∈ Srel,
      {w | MvPolynomial.eval w (reV q.1 q.2.1) = MvPolynomial.eval w (reV q.2.2.1 q.2.2.2)} ∩
        {w | MvPolynomial.eval w (imV q.1 q.2.1) = MvPolynomial.eval w (imV q.2.2.1 q.2.2.2)}) ∩
    (⋂ k : κ, ⋂ x : X, ⋂ y : Y,
      {w | MvPolynomial.eval w (pV x y 1 1) = MvPolynomial.eval w (reV (aW k x) (bW k y))} ∩
      ({w | MvPolynomial.eval w (pV x y 1 0) =
          MvPolynomial.eval w (reV e₀ (aW k x) - reV (aW k x) (bW k y))} ∩
      ({w | MvPolynomial.eval w (pV x y 0 1) =
          MvPolynomial.eval w (reV e₀ (bW k y) - reV (aW k x) (bW k y))} ∩
        {w | MvPolynomial.eval w (pV x y 0 0) = MvPolynomial.eval w
          (1 - reV e₀ (aW k x) - reV e₀ (bW k y) + reV (aW k x) (bW k y))})))))
  have hZ : TauCeti.IsSemialgebraic Z :=
    (isSemialgebraic_posSemidef_matOfCoords.preimage_comp Sum.inr).inter
      (((TauCeti.isSemialgebraic_eval_eq _ _).inter (TauCeti.isSemialgebraic_eval_eq_zero _)).inter
        ((TauCeti.IsSemialgebraic.biInter Srel.toFinite fun _ _ ↦
            (TauCeti.isSemialgebraic_eval_eq _ _).inter
              (TauCeti.isSemialgebraic_eval_eq _ _)).inter
          (TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.IsSemialgebraic.iInter fun _ ↦
            TauCeti.IsSemialgebraic.iInter fun _ ↦
              (TauCeti.isSemialgebraic_eval_eq _ _).inter
                ((TauCeti.isSemialgebraic_eval_eq _ _).inter
                  ((TauCeti.isSemialgebraic_eval_eq _ _).inter
                    (TauCeti.isSemialgebraic_eval_eq _ _))))))
  convert isSemialgebraicBehaviorSet_of_exists_aux hZ using 1; ext p; simp only [Set.mem_ofPred]
  constructor
  · rintro ⟨Γ, hpos, h0, hsym, hborn⟩
    let z : (W × W) ⊕ (W × W) → ℝ := Sum.elim (fun q ↦ (Γ q.1 q.2).re) (fun q ↦ (Γ q.1 q.2).im)
    have hmat : matOfCoords z = Γ := by ext u v; simp [matOfCoords, z, mul_comm Complex.I]
    refine ⟨z, by change (matOfCoords z).PosSemidef; rwa [hmat], by simp [reV, imV, z, h0], ?_, ?_⟩
    · simp only [Srel, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred, reV, imV]
      intro q hq; simp [z, hsym q.1 q.2.1 q.2.2.1 q.2.2.2 hq]
    · simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred, pV, reV]
      intro k x y; obtain ⟨h11, h10, h01, h00⟩ := hborn k x y; simp [z, h11, h10, h01, h00]
  · rintro ⟨z, hzpos, hz0, hzsym, hzborn⟩
    refine ⟨matOfCoords z, hzpos, ?_, fun u₁ v₁ u₂ v₂ hrel ↦ ?_, fun k x y ↦ ?_⟩
    · simp only [Set.mem_inter_iff, Set.mem_ofPred, reV, imV, map_one, MvPolynomial.eval_X,
        Sum.elim_inr] at hz0
      simp [matOfCoords, hz0.1, hz0.2]
    · simp only [Srel, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred, reV, imV,
        MvPolynomial.eval_X, Sum.elim_inr] at hzsym
      obtain ⟨hre, him⟩ := hzsym (u₁, v₁, u₂, v₂) hrel; simp [matOfCoords, hre, him]
    · simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred, pV, reV, map_add, map_sub,
        map_one, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr,
        behaviorFlattenEquiv_apply] at hzborn
      obtain ⟨h11, h10, h01, h00⟩ := hzborn k x y; simp [matOfCoords, h11, h10, h01, h00]

/-- **Semialgebraicity of each finite NPA level $\mathcal{Q}_\ell$ (`L473–475`, `L1178–1181`).** -/
theorem isSemialgebraicBehaviorSet_npaHierarchyLevel
    (X Y : Type*) [Finite X] [Finite Y] [DecidableEq X] [DecidableEq Y] (ℓ : ℕ) :
    IsSemialgebraicBehaviorSet (NPAHierarchyLevel X Y ℓ) := by
  convert isSemialgebraicBehaviorSet_momentRelaxation (X := X) (Y := Y)
    (W := NPAWordIdx X Y ℓ) (κ := PLift (1 ≤ ℓ)) ⟨0, Fin.elim0⟩
    (fun u₁ v₁ u₂ v₂ ↦ npaNormalForm ((List.ofFn u₁.2).reverse ++ List.ofFn v₁.2) =
      npaNormalForm ((List.ofFn u₂.2).reverse ++ List.ofFn v₂.2))
    (fun h x ↦ npaAliceIdx h.down x) (fun h y ↦ npaBobIdx h.down y) using 1
  ext p; simp only [mem_npaHierarchyLevel_iff, Set.mem_ofPred]
  exact exists_congr fun Γ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h k ↦ h k.down, fun h h1 ↦ h ⟨h1⟩⟩

/-- **Semialgebraicity of the almost-quantum correlation set $\tilde{\mathcal{Q}}$ (`L488–490`).**
-/
theorem isSemialgebraicBehaviorSet_almostQuantumCorrelations
    (X Y : Type*) [Finite X] [Finite Y] [DecidableEq X] [DecidableEq Y] :
    IsSemialgebraicBehaviorSet (AlmostQuantumCorrelations X Y) := by
  convert isSemialgebraicBehaviorSet_momentRelaxation (X := X) (Y := Y)
    (W := AlmostQuantumWordIdx X Y) (κ := Unit) (aqEmptyIdx X Y)
    (fun u₁ v₁ u₂ v₂ ↦ npaNormalForm ((List.ofFn u₁.1.2).reverse ++ List.ofFn v₁.1.2) =
      npaNormalForm ((List.ofFn u₂.1.2).reverse ++ List.ofFn v₂.1.2))
    (fun _ x ↦ aqAliceIdx x) (fun _ y ↦ aqBobIdx y) using 1
  ext p; simp only [mem_almostQuantumCorrelations_iff, Set.mem_ofPred]
  exact exists_congr fun Γ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h _ ↦ h, fun h ↦ h ()⟩

/-! ### 3. Remark S10: Punctured Analytic & Unbounded Analytic Lift Witnesses -/

private lemma exists_discreteAlpha_of_int_mul_eq_two {α : ℝ} {k : ℤ}
    (hk2 : (2 : ℝ) < (k : ℝ)) (hmul : (k : ℝ) * (2 - α) = 2) :
    ∃ m : ℕ, 3 ≤ m ∧ α = discreteAlpha m := by
  have hk_int : (2 : ℤ) < k := by exact_mod_cast hk2
  let m : ℕ := k.toNat
  have hm3 : 3 ≤ m := by omega
  have hmk : (m : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k)
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have h2 : (m : ℝ) * (2 - α) = 2 := by rwa [hmk]
  have hdiv : 2 - α = 2 / (m : ℝ) :=
    mul_left_cancel₀ hm_ne (by rw [h2, mul_div_cancel₀ _ hm_ne])
  exact ⟨m, hm3, by rw [discreteAlpha_def]; linarith⟩

/-- **Punctured real-analytic zero locus (Remark *Scope of the analytic statement*, L1130–1132).**
Restricted to `α ∈ (1, 2)`, `sin(2π / (2 - α)) = 0` cuts out `α = discreteAlpha m` (`m ≥ 3`). -/
theorem punctured_sin_zero_iff_discreteAlpha {α : ℝ} (hα : α ∈ Set.Ioo (1 : ℝ) 2) :
    Real.sin (2 * Real.pi / (2 - α)) = 0 ↔ ∃ m : ℕ, 3 ≤ m ∧ α = discreteAlpha m := by
  have hsub_pos : 0 < 2 - α := by linarith [hα.2]
  have hsub_lt : 2 - α < 1 := by linarith [hα.1]
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hk_eq : (k : ℝ) = 2 / (2 - α) := mul_right_cancel₀ Real.pi_ne_zero
      (by rw [hk, div_mul_eq_mul_div, mul_div_right_comm])
    have hmul : (k : ℝ) * (2 - α) = 2 := by rw [hk_eq, div_mul_cancel₀ _ (ne_of_gt hsub_pos)]
    have hk_pos : 0 < (k : ℝ) := by rw [hk_eq]; positivity
    exact exists_discreteAlpha_of_int_mul_eq_two (by nlinarith) hmul
  · rintro ⟨m, hm, rfl⟩
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    exact ⟨(m : ℤ), by rw [discreteAlpha_def]; push_cast; field_simp; ring⟩

/-- **Punctured real-analyticity on `(-∞, 2)` (Remark *Scope of the analytic statement*,
L1130–1131).** -/
theorem analyticOnNhd_punctured_sin :
    AnalyticOnNhd ℝ (fun α : ℝ ↦ Real.sin (2 * Real.pi / (2 - α))) (Set.Iio 2) := by
  intro α hα
  exact Real.analyticAt_sin.comp (analyticAt_const.div (analyticAt_const.sub analyticAt_id)
    (by linarith [Set.mem_Iio.mp hα]))

/-- **Unbounded real-analytic lift of the discrete sequence (Remark *Scope of the analytic
statement*, L1132–1136).** -/
theorem unbounded_analytic_lift_iff_discreteAlpha (α : ℝ) :
    (∃ t : ℝ, (2 - α) * t = 2 ∧ Real.sin (Real.pi * t) = 0 ∧ 3 ≤ t) ↔
      ∃ m : ℕ, 3 ≤ m ∧ α = discreteAlpha m := by
  constructor
  · rintro ⟨t, ht1, ht2, ht3⟩
    rw [mul_comm, Real.sin_eq_zero_iff] at ht2
    obtain ⟨k, hk⟩ := ht2
    have htk : t = (k : ℝ) := (mul_left_cancel₀ Real.pi_ne_zero
      (mul_comm (k : ℝ) Real.pi ▸ (mul_comm t Real.pi ▸ hk))).symm
    exact exists_discreteAlpha_of_int_mul_eq_two (by linarith) (by rw [← htk, mul_comm, ht1])
  · rintro ⟨m, hm, rfl⟩
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    exact ⟨(m : ℝ), by rw [discreteAlpha_def]; field_simp; ring,
      by rw [mul_comm]; simp, by exact_mod_cast hm⟩

/-- Both defining equations `(α, t) ↦ (2 - α) * t - 2` and `(α, t) ↦ sin(π * t)` of the unbounded
lift in `unbounded_analytic_lift_iff_discreteAlpha` are globally real-analytic on `ℝ × ℝ`. -/
theorem analyticOnNhd_unbounded_lift_constraints :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ (2 - p.1) * p.2 - 2) Set.univ ∧
      AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ Real.sin (Real.pi * p.2)) Set.univ :=
  ⟨fun _ _ ↦ ((analyticAt_const.sub analyticAt_fst).mul analyticAt_snd).sub analyticAt_const,
    fun _ _ ↦ Real.analyticAt_sin.comp (analyticAt_const.mul analyticAt_snd)⟩

end Papers.arxiv_2609_18865
