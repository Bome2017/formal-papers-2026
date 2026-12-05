module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Minh Thuan Tran, Thi Thanh
   Tien Pham, Kim Thuong Vo, "Reducing the Lipschitz Constant in Tseng Algorithm and the
   Convergence Analysis", arXiv:2609.29552, https://arxiv.org/abs/2609.29552v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Preliminaries on Monotone Operators, Opial's Lemma, and Matrix-Normal-Cone Resolvents

Foundational operator-splitting definitions, counterexamples, weak-convergence criteria, and
closed-form resolvent identities for `arXiv:2609.29552v1` (Ba Khiet Le, Minh Thuan Tran,
Thi Thanh Tien Pham, and Kim Thuong Vo, *Reducing the Lipschitz Constant in Tseng Algorithm and
the Convergence Analysis*, `LTTT_2026.tex`, Sections 1–2):

1. **Reflected resolvents, Douglas–Rachford equivalence, and forward-backward divergence**:
   `reflectedResolvent`, equivalence between $0 \in (A + B)(x)$ and the Douglas–Rachford system
   $x = J_{\gamma B}(z)$, $z = R_{\gamma A}(R_{\gamma B}(z))$
   (`mem_zeroSet_opAdd_iff_exists_resolvent_reflectedResolvent`), `forwardBackwardStep` and
   `forwardBackwardSeq`, and the planar skew-symmetric rotation `planarSkewRot` on
   `EuclideanSpace ℝ (Fin 2)` whose forward-backward iterates with $A = 0$ satisfy
   $\|x_{k+1}\|^2 = (1 + \gamma^2)\|x_k\|^2$ and diverge in norm to $+\infty$ whenever $\gamma > 0$
   and $x_0 \neq 0$.
2. **Graph-inclusion maximality, Opial's weak-convergence lemma, and matrix-normal-cone
   resolvents**: strict-supergraph characterization of `IsMaximalMonotone`
   (`isMaximalMonotone_iff_not_exists_strictSupergraph`), Opial's lemma directly from existence of
   anchor-norm limits and sequential weak cluster-point membership
   (`exists_mem_and_tendsto_toWeakSpace_of_opial`,
   `existsUnique_mem_and_tendsto_toWeakSpace_of_opial`), and closed-form evaluation of the resolvent
   of $N_K + A$ on `EuclideanSpace ℝ (Fin n)` via $I + A = B^T B$ and metric projection onto $B K$
   (`eq_resolvent_convexNormalCone_add_posSemidef_iff`,
   `resolvent_convexNormalCone_add_posSemidef_one`,
   `resolvent_convexNormalCone_add_posSemidef`,
   `resolvent_convexNormalCone_add_zero_one`).

## Main declarations

- `reflectedResolvent`,
  `mem_zeroSet_opAdd_iff_exists_resolvent_reflectedResolvent`
- `forwardBackwardStep`, `forwardBackwardSeq`
- `planarSkewRot`,
  `lipschitzWith_one_planarSkewRot`,
  `isMaximalMonotone_ofFun_planarSkewRot`,
  `zeroSet_planarSkewRot`,
  `norm_forwardBackwardSeq_planarSkewRot_succ_sq`,
  `norm_forwardBackwardSeq_planarSkewRot_sq`,
  `tendsto_norm_forwardBackwardSeq_planarSkewRot_atTop`
- `isMaximalMonotone_iff_not_exists_strictSupergraph`
- `exists_mem_and_tendsto_toWeakSpace_of_opial`,
  `existsUnique_mem_and_tendsto_toWeakSpace_of_opial`
- `isMaximalMonotone_convexNormalCone_add_posSemidef`,
  `eq_resolvent_convexNormalCone_add_posSemidef_iff`,
  `resolvent_convexNormalCone_add_posSemidef_one`,
  `resolvent_convexNormalCone_add_posSemidef`,
  `resolvent_convexNormalCone_add_zero_one`

## Source correspondence

Anchored to `LTTT_2026.tex`:
- `\label{main}` and Section 1 (lines 288–316): `reflectedResolvent`,
  `mem_zeroSet_opAdd_iff_exists_resolvent_reflectedResolvent`, `forwardBackwardStep`,
  `forwardBackwardSeq`, `planarSkewRot`,
  `lipschitzWith_one_planarSkewRot`, `isMaximalMonotone_ofFun_planarSkewRot`,
  `zeroSet_planarSkewRot`, `norm_forwardBackwardSeq_planarSkewRot_succ_sq`,
  `norm_forwardBackwardSeq_planarSkewRot_sq`,
  `tendsto_norm_forwardBackwardSeq_planarSkewRot_atTop`.
- `\label{sec2}` (line 366): `isMaximalMonotone_iff_not_exists_strictSupergraph`.
- `\label{l:Opial}` (lines 367–377): `exists_mem_and_tendsto_toWeakSpace_of_opial`,
  `existsUnique_mem_and_tendsto_toWeakSpace_of_opial`.
- `\label{sumn}` and its zero-matrix specialization (lines 379–399):
  `isMaximalMonotone_convexNormalCone_add_posSemidef`,
  `eq_resolvent_convexNormalCone_add_posSemidef_iff`,
  `resolvent_convexNormalCone_add_posSemidef_one`,
  `resolvent_convexNormalCone_add_posSemidef`,
  `resolvent_convexNormalCone_add_zero_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2609_29552

open MonotoneOperator

/-! ### Section 1: Reflected Resolvent, Douglas–Rachford, and Forward-Backward Divergence -/

section OperatorSplittingDefs

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The reflected resolvent $R_{\gamma A}(x) = 2 J_{\gamma A}(x) - x$ of a set-valued operator
$A : H \to \mathcal{P}(H)$ with step parameter $\gamma \in \mathbb{R}$. -/
noncomputable def reflectedResolvent (A : H → Set H) (γ : ℝ) (x : H) : H :=
  (2 : ℝ) • resolvent A γ x - x

/-- Definitional unfolding of `reflectedResolvent`. -/
theorem reflectedResolvent_def (A : H → Set H) (γ : ℝ) :
    reflectedResolvent A γ = fun x ↦ (2 : ℝ) • resolvent A γ x - x := rfl

@[simp, grind =]
theorem reflectedResolvent_apply (A : H → Set H) (γ : ℝ) (x : H) :
    reflectedResolvent A γ x = (2 : ℝ) • resolvent A γ x - x := rfl

/-- Single forward-backward splitting step $x \mapsto J_{\gamma A}(x - \gamma B(x))$ for a
set-valued operator $A : H \to \mathcal{P}(H)$, a single-valued operator $B : H \to H$, and step
parameter $\gamma \in \mathbb{R}$. -/
noncomputable def forwardBackwardStep (A : H → Set H) (B : H → H) (γ : ℝ) (x : H) : H :=
  resolvent A γ (x - γ • B x)

/-- Definitional unfolding of `forwardBackwardStep`. -/
theorem forwardBackwardStep_def (A : H → Set H) (B : H → H) (γ : ℝ) :
    forwardBackwardStep A B γ = fun x ↦ resolvent A γ (x - γ • B x) := rfl

@[simp, grind =]
theorem forwardBackwardStep_apply (A : H → Set H) (B : H → H) (γ : ℝ) (x : H) :
    forwardBackwardStep A B γ x = resolvent A γ (x - γ • B x) := rfl

/-- Iterate sequence generated by the forward-backward step
$x_{k+1} = J_{\gamma A}(x_k - \gamma B(x_k))$ from an initial point $x_0 \in H$. -/
noncomputable def forwardBackwardSeq (A : H → Set H) (B : H → H) (γ : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => forwardBackwardStep A B γ (forwardBackwardSeq A B γ x₀ k)

/-- Definitional unfolding of `forwardBackwardSeq`. -/
theorem forwardBackwardSeq_def (A : H → Set H) (B : H → H) (γ : ℝ) (x₀ : H) :
    ∀ k : ℕ, forwardBackwardSeq A B γ x₀ k =
      match k with
      | 0 => x₀
      | m + 1 => forwardBackwardStep A B γ (forwardBackwardSeq A B γ x₀ m)
  | 0 => rfl
  | _ + 1 => rfl

@[simp, grind =]
theorem forwardBackwardSeq_zero (A : H → Set H) (B : H → H) (γ : ℝ) (x₀ : H) :
    forwardBackwardSeq A B γ x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem forwardBackwardSeq_succ (A : H → Set H) (B : H → H) (γ : ℝ) (x₀ : H) (k : ℕ) :
    forwardBackwardSeq A B γ x₀ (k + 1) =
      forwardBackwardStep A B γ (forwardBackwardSeq A B γ x₀ k) := rfl

end OperatorSplittingDefs

section DouglasRachfordEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Douglas–Rachford inclusion characterization**: for maximally monotone operators
$A, B : H \to \mathcal{P}(H)$ on a real Hilbert space $H$ and $\gamma > 0$, a point $x \in H$
satisfies $0 \in (A + B)(x)$ if and only if there exists $z \in H$ such that
$x = J_{\gamma B}(z)$ and $z = R_{\gamma A}(R_{\gamma B}(z))$. -/
theorem mem_zeroSet_opAdd_iff_exists_resolvent_reflectedResolvent {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) {γ : ℝ} (hγ : 0 < γ) {x : H} :
    x ∈ zeroSet (opAdd A B) ↔
      ∃ z : H, x = resolvent B γ z ∧ z = reflectedResolvent A γ (reflectedResolvent B γ z) := by
  constructor
  · rw [mem_zeroSet_iff, mem_opAdd_iff]
    rintro ⟨u, hu, v, hv, huv⟩
    let z : H := x + γ • v
    have hxB : x = resolvent B γ z := (hB.eq_resolvent_iff hγ).mpr ⟨v, hv, rfl⟩
    have hw_eq : reflectedResolvent B γ z = x - γ • v := by
      rw [reflectedResolvent_apply, ← hxB, two_smul]
      dsimp only [z]
      abel
    have hu_eq : u = -v := eq_neg_of_add_eq_zero_left huv
    have hxA : x = resolvent A γ (x - γ • v) :=
      (hA.eq_resolvent_iff hγ).mpr ⟨u, hu, by rw [hu_eq, smul_neg, ← sub_eq_add_neg]⟩
    refine ⟨z, hxB, ?_⟩
    rw [hw_eq, reflectedResolvent_apply, ← hxA, two_smul]
    dsimp only [z]
    abel
  · rintro ⟨z, hxB, hz⟩
    set w : H := reflectedResolvent B γ z with hw_eq
    have hw_def : w = (2 : ℝ) • x - z := by rw [hw_eq, reflectedResolvent_apply, ← hxB]
    have h2 : (2 : ℝ) • resolvent A γ w = (2 : ℝ) • x := by
      have h1 : z + w = (2 : ℝ) • resolvent A γ w := by
        rw [hz, reflectedResolvent_apply, sub_add_cancel]
      rw [← h1, hw_def]
      abel
    have hxA : x = resolvent A γ w :=
      (smul_right_injective H (by norm_num : (2 : ℝ) ≠ 0) h2).symm
    have hvB : γ⁻¹ • (z - x) ∈ B x := (hB.eq_resolvent_iff_mem hγ).mp hxB
    have huA : γ⁻¹ • (w - x) ∈ A x := (hA.eq_resolvent_iff_mem hγ).mp hxA
    have hw_sub : w - x = -(z - x) := by rw [hw_def, two_smul]; abel
    rw [mem_zeroSet_iff, mem_opAdd_iff]
    exact ⟨γ⁻¹ • (w - x), huA, γ⁻¹ • (z - x), hvB, by rw [hw_sub, smul_neg, neg_add_cancel]⟩

end DouglasRachfordEquivalence

section PlanarSkewRotCounterexample

/-- The planar skew-symmetric rotation $B(x_0, x_1) = (x_1, -x_0)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarSkewRot (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 1, -x.ofLp 0]

/-- Definitional unfolding of `planarSkewRot`. -/
theorem planarSkewRot_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarSkewRot x = WithLp.toLp 2 ![x.ofLp 1, -x.ofLp 0] := rfl

@[simp, grind =]
theorem planarSkewRot_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarSkewRot x 0 = x 1 := rfl

@[simp, grind =]
theorem planarSkewRot_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarSkewRot x 1 = -x 0 := rfl

private lemma planarSkewRot_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    planarSkewRot x - planarSkewRot y = planarSkewRot (x - y) := by
  ext i
  fin_cases i
  · rfl
  · change -x 0 - -y 0 = -(x 0 - y 0)
    ring

@[simp]
private lemma inner_planarSkewRot_self (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarSkewRot x, x⟫_ℝ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Fin.isValue, planarSkewRot_apply_zero, planarSkewRot_apply_one]
  ring

@[simp]
private lemma norm_planarSkewRot (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planarSkewRot x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.isValue, planarSkewRot_apply_zero,
    planarSkewRot_apply_one, Real.norm_eq_abs, sq_abs]
  congr 1
  ring

/-- The planar skew-symmetric rotation `planarSkewRot` is globally $1$-Lipschitz on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_one_planarSkewRot : LipschitzWith 1 planarSkewRot := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, planarSkewRot_sub, norm_planarSkewRot, le_rfl]

/-- The single-valued lift `ofFun planarSkewRot` is maximally monotone on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isMaximalMonotone_ofFun_planarSkewRot : IsMaximalMonotone (ofFun planarSkewRot) :=
  isMaximalMonotone_ofFun_of_continuous
    (fun x y ↦ by rw [planarSkewRot_sub, inner_planarSkewRot_self])
    lipschitzWith_one_planarSkewRot.continuous

/-- The zero set of $0 + B$ for `B = planarSkewRot` on `EuclideanSpace ℝ (Fin 2)` is `{0}`. -/
theorem zeroSet_planarSkewRot :
    zeroSet
        (opAdd (ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
          (ofFun planarSkewRot)) = {0} := by
  ext x
  simp only [opAdd_ofFun, Pi.zero_apply, zero_add, zeroSet_ofFun, mem_ofPred_eq, mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by subst hx; ext i; fin_cases i <;> simp⟩
  have hn : ‖x‖ = 0 := by rw [← norm_planarSkewRot, hx, norm_zero]
  exact norm_eq_zero.mp hn

private lemma resolvent_ofFun_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {γ : ℝ} (hγ : 0 < γ) (y : H) :
    resolvent (ofFun (0 : H → H)) γ y = y := by
  symm
  rw [isMaximalMonotone_zero.eq_resolvent_iff_mem hγ]
  simp

/-- One-step squared-norm growth of forward-backward splitting on `EuclideanSpace ℝ (Fin 2)` with
$A = 0$, $B = \mathrm{planarSkewRot}$, and $\gamma > 0$:
$\|x_{k+1}\|^2 = (1 + \gamma^2)\|x_k\|^2$. -/
theorem norm_forwardBackwardSeq_planarSkewRot_succ_sq {γ : ℝ} (hγ : 0 < γ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ‖forwardBackwardSeq (ofFun 0) planarSkewRot γ x₀ (k + 1)‖ ^ 2 =
      (1 + γ ^ 2) * ‖forwardBackwardSeq (ofFun 0) planarSkewRot γ x₀ k‖ ^ 2 := by
  set xk := forwardBackwardSeq (ofFun 0) planarSkewRot γ x₀ k with hxk
  rw [forwardBackwardSeq_succ, ← hxk, forwardBackwardStep_apply, resolvent_ofFun_zero hγ,
    norm_sub_sq_real, real_inner_smul_right, real_inner_comm (planarSkewRot xk) xk,
    inner_planarSkewRot_self, mul_zero, mul_zero, sub_zero, norm_smul, Real.norm_of_nonneg hγ.le,
    mul_pow, norm_planarSkewRot]
  ring

/-- Closed-form squared-norm growth of forward-backward splitting on `EuclideanSpace ℝ (Fin 2)`
with $A = 0$, $B = \mathrm{planarSkewRot}$, and $\gamma > 0$:
$\|x_k\|^2 = (1 + \gamma^2)^k \|x_0\|^2$. -/
theorem norm_forwardBackwardSeq_planarSkewRot_sq {γ : ℝ} (hγ : 0 < γ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ‖forwardBackwardSeq (ofFun 0) planarSkewRot γ x₀ k‖ ^ 2 = (1 + γ ^ 2) ^ k * ‖x₀‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [norm_forwardBackwardSeq_planarSkewRot_succ_sq hγ, ih]
    ring

/-- Divergence in norm to $+\infty$ of forward-backward splitting on `EuclideanSpace ℝ (Fin 2)`
with $A = 0$, $B = \mathrm{planarSkewRot}$, step size $\gamma > 0$, and nonzero initial point
$x_0 \neq 0$. -/
theorem tendsto_norm_forwardBackwardSeq_planarSkewRot_atTop {γ : ℝ} (hγ : 0 < γ)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ≠ 0) :
    Tendsto (fun k ↦ ‖forwardBackwardSeq (ofFun 0) planarSkewRot γ x₀ k‖)
      Filter.atTop Filter.atTop := by
  have h1 : 1 < 1 + γ ^ 2 := by nlinarith [sq_pos_of_pos hγ]
  have hx₀_sq : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  have hsq_top : Tendsto (fun k : ℕ ↦ (1 + γ ^ 2) ^ k * ‖x₀‖ ^ 2) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt h1).atTop_mul_const hx₀_sq
  rw [tendsto_atTop] at hsq_top ⊢
  intro B
  let M : ℝ := max 0 B
  have hM0 : 0 ≤ M := le_max_left 0 B
  filter_upwards [hsq_top (M ^ 2)] with k hk
  rw [← norm_forwardBackwardSeq_planarSkewRot_sq hγ x₀ k] at hk
  have hle : M ≤ ‖forwardBackwardSeq (ofFun 0) planarSkewRot γ x₀ k‖ := by
    nlinarith [norm_nonneg (forwardBackwardSeq (ofFun 0) planarSkewRot γ x₀ k)]
  exact (le_max_right 0 B).trans hle

end PlanarSkewRotCounterexample

/-! ### Section 2: Graph-Inclusion Maximality, Opial's Lemma, and Matrix-Normal-Cone Resolvents -/

section StrictSupergraphMaximality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Strict-supergraph characterization of maximal monotonicity**: on any real inner product
space $H$, a set-valued operator $F : H \to \mathcal{P}(H)$ is maximally monotone if and only if
$F$ is monotone and no monotone operator $G : H \to \mathcal{P}(H)$ has graph strictly containing
$\mathrm{gra}(F)$. -/
theorem isMaximalMonotone_iff_not_exists_strictSupergraph {F : H → Set H} :
    IsMaximalMonotone F ↔
      IsSetMonotone F ∧ ¬ ∃ G : H → Set H, IsSetMonotone G ∧ graph F ⊂ graph G := by
  constructor
  · intro hF
    refine ⟨hF.isSetMonotone, ?_⟩
    rintro ⟨G, hG, hssub⟩
    obtain ⟨⟨x, u⟩, hpG, hpF⟩ := Set.exists_of_ssubset hssub
    have huG : u ∈ G x := mem_graph_iff.mp hpG
    have huF : u ∉ F x := fun h ↦ hpF (mem_graph_iff.mpr h)
    refine huF (hF.mem_of_monotone fun y v hv ↦ ?_)
    have hpyv : (y, v) ∈ graph F := mem_graph_iff.mpr hv
    exact hG huG (mem_graph_iff.mp (hssub.subset hpyv))
  · rintro ⟨hF_mono, hno⟩
    refine ⟨hF_mono, fun x₀ u₀ hrel ↦ ?_⟩
    by_contra hu₀
    let G : H → Set H := fun z ↦ F z ∪ {w | z = x₀ ∧ w = u₀}
    have hG_mono : IsSetMonotone G := by
      intro x y u v hu hv
      rcases hu with huF | ⟨hx, hu'⟩ <;> rcases hv with hvF | ⟨hy, hv'⟩
      · exact hF_mono huF hvF
      · rw [hy, hv', show x - x₀ = -(x₀ - x) by abel, show u - u₀ = -(u₀ - u) by abel,
          inner_neg_left, inner_neg_right, neg_neg]
        exact hrel huF
      · rw [hx, hu']
        exact hrel hvF
      · rw [hx, hu', hy, hv']
        simp
    have hssub : graph F ⊂ graph G := by
      refine ssubset_iff_subset_not_subset.mpr ⟨fun _ hp ↦ Or.inl hp, fun hsub ↦ hu₀ ?_⟩
      have hpG : (x₀, u₀) ∈ graph G := mem_graph_iff.mpr (Or.inr ⟨rfl, rfl⟩)
      exact mem_graph_iff.mp (hsub hpG)
    exact hno ⟨G, hG_mono, hssub⟩

end StrictSupergraphMaximality

section OpialLemma

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma eq_of_tendsto_norm_sub_of_tendsto_subseq_toWeakSpace {S : Set H} {x : ℕ → H}
    (hlim : ∀ xStar ∈ S, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - xStar‖) atTop (𝓝 l))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ) {z₁ z₂ : H}
    (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S)
    (hlim₁ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)))
    (hlim₂ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z₂))) :
    z₁ = z₂ := by
  obtain ⟨l₁, hl₁⟩ := hlim z₁ hz₁
  obtain ⟨l₂, hl₂⟩ := hlim z₂ hz₂
  have hdiff : Tendsto (fun k ↦ ‖x k - z₁‖ ^ 2 - ‖x k - z₂‖ ^ 2) atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hid : ∀ w : H, ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ :=
    fun w ↦ by
      rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
      have hin : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
        rw [← inner_sub_right, real_inner_comm]
      linarith
  have hφ_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, x (φ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (z₁ - z₂))
  have hψ_inner : Tendsto (fun k ↦ ⟪z₁ - z₂, x (ψ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (z₁ - z₂))
  have heq₁ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hφ.tendsto_atTop)
      ((tendsto_const_nhds.sub (hφ_inner.const_mul 2)).congr fun k ↦ (hid (x (φ k))).symm)
  have heq₂ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hψ.tendsto_atTop)
      ((tendsto_const_nhds.sub (hψ_inner.const_mul 2)).congr fun k ↦ (hid (x (ψ k))).symm)
  have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

variable [CompleteSpace H]

private lemma surjective_inclusionInDoubleDual_hilbert :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let e : H ≃L[ℝ] StrongDual ℝ H := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  let x : H := e.symm (Φ.comp e.toContinuousLinearMap)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hfe : f = e (e.symm f) := (e.apply_symm_apply f).symm
  conv_lhs => rw [hfe]
  conv_rhs => rw [hfe]
  change (InnerProductSpace.toDual ℝ H (e.symm f)) x = (Φ.comp e.toContinuousLinearMap) (e.symm f)
  simp only [InnerProductSpace.toDual_apply_apply]
  rw [real_inner_comm]
  exact DFunLike.congr_fun (e.apply_symm_apply (Φ.comp e.toContinuousLinearMap)) (e.symm f)

/-- **Opial's lemma (unique weak limit form)**: in a real Hilbert space $H$, if $S \subseteq H$ is
nonempty, $\lim_{k \to \infty} \|x_k - x^*\|$ exists for every $x^* \in S$, and every sequential
weak cluster point of $(x_k)_{k \in \mathbb{N}}$ belongs to $S$, then $(x_k)_{k \in \mathbb{N}}$
converges weakly to a unique point $x_\infty \in S$. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_of_opial {S : Set H} {x : ℕ → H}
    (hS : S.Nonempty)
    (hlim : ∀ xStar ∈ S, ∃ l : ℝ, Filter.Tendsto (fun k ↦ ‖x k - xStar‖) Filter.atTop (nhds l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Filter.Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) Filter.atTop (nhds (toWeakSpace ℝ H z)) →
        z ∈ S) :
    ∃! xInf : H, xInf ∈ S ∧
      Filter.Tendsto (fun k ↦ toWeakSpace ℝ H (x k))
        Filter.atTop (nhds (toWeakSpace ℝ H xInf)) := by
  obtain ⟨s₀, hs₀⟩ := hS
  obtain ⟨l₀, hl₀⟩ := hlim s₀ hs₀
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl₀ 1 zero_lt_one
  let C : ℝ := (∑ j ∈ Finset.range N, ‖x j - s₀‖) + (|l₀| + 1)
  let R : ℝ := C + ‖s₀‖
  have hx_ball : ∀ k : ℕ, x k ∈ Metric.closedBall (0 : H) R := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hk : ‖x k - s₀‖ ≤ C := by
      rcases lt_or_ge k N with hkN | hkN
      · have hle := Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j - s₀))
          (Finset.mem_range.mpr hkN)
        dsimp only [C]
        linarith [abs_nonneg l₀]
      · have hd : |‖x k - s₀‖ - l₀| < 1 := by simpa [Real.dist_eq] using hN k hkN
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, ‖x j - s₀‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hl_le : l₀ ≤ |l₀| := le_abs_self l₀
        have habs : ‖x k - s₀‖ - l₀ ≤ |‖x k - s₀‖ - l₀| := le_abs_self _
        dsimp only [C]
        linarith
    calc ‖x k‖ = ‖(x k - s₀) + s₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x k - s₀‖ + ‖s₀‖ := norm_add_le _ _
      _ ≤ C + ‖s₀‖ := add_le_add_left hk _
  have hK_seq : IsSeqCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall surjective_inclusionInDoubleDual_hilbert 0 R)
  obtain ⟨_, ⟨xInf, -, rfl⟩, φ₀, hφ₀, hlim₀⟩ :=
    hK_seq (fun k ↦ mem_image_of_mem _ (hx_ball k))
  have hxInf_S : xInf ∈ S := hcluster φ₀ hφ₀ xInf hlim₀
  have hfull : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xInf)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨_, ⟨z, -, rfl⟩, τ, hτ, hlim_z⟩ :=
      hK_seq (x := fun k ↦ toWeakSpace ℝ H (x (ν (σ k))))
        (fun k ↦ mem_image_of_mem _ (hx_ball (ν (σ k))))
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_S : z ∈ S := hcluster (fun k ↦ ν (σ (τ k))) hψ z hlim_z
    have hz_eq : z = xInf :=
      eq_of_tendsto_norm_sub_of_tendsto_subseq_toWeakSpace hlim hψ hφ₀ hz_S hxInf_S hlim_z hlim₀
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  refine ⟨xInf, ⟨hxInf_S, hfull⟩, ?_⟩
  rintro y ⟨hy_S, hy_lim⟩
  exact eq_of_tendsto_norm_sub_of_tendsto_subseq_toWeakSpace hlim strictMono_id strictMono_id
    hy_S hxInf_S hy_lim hfull

/-- **Opial's lemma**: in a real Hilbert space $H$, if $S \subseteq H$ is nonempty,
$\lim_{k \to \infty} \|x_k - x^*\|$ exists for every $x^* \in S$, and every sequential weak cluster
point of $(x_k)_{k \in \mathbb{N}}$ belongs to $S$, then $(x_k)_{k \in \mathbb{N}}$ converges
weakly to some point $x_\infty \in S$. -/
theorem exists_mem_and_tendsto_toWeakSpace_of_opial {S : Set H} {x : ℕ → H}
    (hS : S.Nonempty)
    (hlim : ∀ xStar ∈ S, ∃ l : ℝ, Filter.Tendsto (fun k ↦ ‖x k - xStar‖) Filter.atTop (nhds l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Filter.Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) Filter.atTop (nhds (toWeakSpace ℝ H z)) →
        z ∈ S) :
    ∃ xInf ∈ S,
      Filter.Tendsto (fun k ↦ toWeakSpace ℝ H (x k))
        Filter.atTop (nhds (toWeakSpace ℝ H xInf)) := by
  obtain ⟨xInf, ⟨hxInf_S, hfull⟩, -⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_of_opial hS hlim hcluster
  exact ⟨xInf, hxInf_S, hfull⟩

end OpialLemma

section NormalConePlusPosSemidefResolvent

private lemma inner_toEuclideanLin_left {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin M u, v⟫_ℝ = ⟪u, Matrix.toEuclideanLin M.transpose v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
    dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪v, Matrix.toEuclideanLin A v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
  rw [dotProduct_comm]
  simpa using hA.dotProduct_mulVec_nonneg v.ofLp

/-- On `EuclideanSpace ℝ (Fin n)`, the sum of the normal cone of a nonempty closed convex set $K$
and a positive semidefinite matrix operator `Matrix.toEuclideanLin A` is maximally monotone. -/
theorem isMaximalMonotone_convexNormalCone_add_posSemidef {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    IsMaximalMonotone
      (opAdd (VariationalAnalysis.convexNormalCone K) (ofFun (Matrix.toEuclideanLin A))) := by
  let SA : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  exact (isMaximalMonotone_convexNormalCone hK_ne hK_closed hK_conv).add_continuousLinearMap
    (S := SA) (fun v ↦ inner_toEuclideanLin_nonneg_of_posSemidef hA v)

/-- **Resolvent characterization for $N_K + A$**: for a nonempty closed convex set
$K \subseteq \mathbb{R}^n$, a positive semidefinite matrix $A \in \mathbb{R}^{n \times n}$, and an
invertible matrix $B \in \mathbb{R}^{n \times n}$ satisfying $I + A = B^T B$, setting
$P = (B^T)^{-1}$ and $D = B K$ gives
$y = J_{N_K + A}(x) \iff y = P^T \mathrm{Proj}_D(P x)$. -/
theorem eq_resolvent_convexNormalCone_add_posSemidef_iff {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hB : IsUnit B.det) (hfac : 1 + A = B.transpose * B)
    {x y : EuclideanSpace ℝ (Fin n)} :
    y = resolvent
        (opAdd (VariationalAnalysis.convexNormalCone K) (ofFun (Matrix.toEuclideanLin A))) 1 x ↔
      y = Matrix.toEuclideanLin B.transpose⁻¹.transpose
        (Metric.nearestPointProj (Matrix.toEuclideanLin B '' K)
          (Matrix.toEuclideanLin B.transpose⁻¹ x)) := by
  set P : Matrix (Fin n) (Fin n) ℝ := B.transpose⁻¹
  set D : Set (EuclideanSpace ℝ (Fin n)) := Matrix.toEuclideanLin B '' K
  have hBt_det : IsUnit B.transpose.det := by rwa [Matrix.det_transpose]
  have hBtP : B.transpose * P = 1 := Matrix.mul_nonsing_inv B.transpose hBt_det
  have hPBt : P * B.transpose = 1 := Matrix.nonsing_inv_mul B.transpose hBt_det
  have hPtB : P.transpose * B = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using
      congrArg Matrix.transpose hBtP
  have hBPt : B * P.transpose = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using
      congrArg Matrix.transpose hPBt
  have hPtB_apply : ∀ w : EuclideanSpace ℝ (Fin n),
      Matrix.toEuclideanLin P.transpose (Matrix.toEuclideanLin B w) = w := fun w ↦ by
    have h := LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 P.transpose B) w
    simpa only [hPtB, Matrix.toLpLin_one, LinearMap.id_apply, LinearMap.comp_apply] using h.symm
  have hBPt_apply : ∀ w : EuclideanSpace ℝ (Fin n),
      Matrix.toEuclideanLin B (Matrix.toEuclideanLin P.transpose w) = w := fun w ↦ by
    have h := LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 B P.transpose) w
    simpa only [hBPt, Matrix.toLpLin_one, LinearMap.id_apply, LinearMap.comp_apply] using h.symm
  have hBtP_apply : ∀ w : EuclideanSpace ℝ (Fin n),
      Matrix.toEuclideanLin B.transpose (Matrix.toEuclideanLin P w) = w := fun w ↦ by
    have h := LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 B.transpose P) w
    simpa only [hBtP, Matrix.toLpLin_one, LinearMap.id_apply, LinearMap.comp_apply] using h.symm
  have hD_pre : D = (Matrix.toEuclideanLin P.transpose) ⁻¹' K := by
    ext w
    simp only [D, mem_image, mem_preimage]
    exact ⟨fun ⟨k, hk, hkw⟩ ↦ by rw [← hkw, hPtB_apply]; exact hk,
      fun hw ↦ ⟨Matrix.toEuclideanLin P.transpose w, hw, hBPt_apply w⟩⟩
  have hD_ne : D.Nonempty := hK_ne.image _
  have hD_closed : IsClosed D := by
    rw [hD_pre]
    exact hK_closed.preimage (Matrix.toEuclideanLin P.transpose).continuous_of_finiteDimensional
  have hD_conv : Convex ℝ D := hK_conv.linear_image (Matrix.toEuclideanLin B)
  have hMax := isMaximalMonotone_convexNormalCone_add_posSemidef hK_ne hK_closed hK_conv hA
  rw [hMax.eq_resolvent_iff_mem zero_lt_one, inv_one, one_smul]
  have hmem_opAdd : x - y ∈
      opAdd (VariationalAnalysis.convexNormalCone K) (ofFun (Matrix.toEuclideanLin A)) y ↔
      x - Matrix.toEuclideanLin (B.transpose * B) y ∈
        VariationalAnalysis.convexNormalCone K y := by
    simp only [mem_opAdd_iff, mem_ofFun_iff]
    have hlin : x - y - Matrix.toEuclideanLin A y =
        x - Matrix.toEuclideanLin (B.transpose * B) y := by
      rw [← hfac, map_add, LinearMap.add_apply, Matrix.toLpLin_one, LinearMap.id_apply]
      abel
    exact ⟨fun ⟨u, hu, _, h1, h2⟩ ↦ by
        have hu_eq : u = x - y - Matrix.toEuclideanLin A y := by rw [← h2, h1]; abel
        rwa [← hlin, ← hu_eq],
      fun h ↦ ⟨x - y - Matrix.toEuclideanLin A y, by rwa [hlin],
        Matrix.toEuclideanLin A y, rfl, sub_add_cancel _ _⟩⟩
  rw [hmem_opAdd]
  set z : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin B y with hz_def
  have hBt_diff : x - Matrix.toEuclideanLin (B.transpose * B) y =
      Matrix.toEuclideanLin B.transpose (Matrix.toEuclideanLin P x - z) := by
    have hmul := LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 B.transpose B) y
    rw [map_sub, hBtP_apply, hmul]
    rfl
  have hcone_equiv :
      x - Matrix.toEuclideanLin (B.transpose * B) y ∈ VariationalAnalysis.convexNormalCone K y ↔
        Matrix.toEuclideanLin P x - z ∈ VariationalAnalysis.convexNormalCone D z := by
    rw [hBt_diff, VariationalAnalysis.mem_convexNormalCone_iff,
      VariationalAnalysis.mem_convexNormalCone_iff]
    have hyK_iff : y ∈ K ↔ z ∈ D := by
      rw [hD_pre, mem_preimage, hPtB_apply]
    refine and_congr hyK_iff ⟨fun hall d hd ↦ ?_, fun hall k hk ↦ ?_⟩
    · obtain ⟨k, hk, rfl⟩ := hd
      have hk_le := hall k hk
      rwa [inner_toEuclideanLin_left, map_sub] at hk_le
    · rw [inner_toEuclideanLin_left, map_sub]
      exact hall (Matrix.toEuclideanLin B k) (mem_image_of_mem _ hk)
  rw [hcone_equiv]
  have hproj_iff :
      Matrix.toEuclideanLin P x - z ∈ VariationalAnalysis.convexNormalCone D z ↔
        z = Metric.nearestPointProj D (Matrix.toEuclideanLin P x) := by
    rw [← resolvent_convexNormalCone_eq_nearestPointProj hD_ne hD_closed hD_conv zero_lt_one,
      (isMaximalMonotone_convexNormalCone hD_ne hD_closed hD_conv).eq_resolvent_iff_mem zero_lt_one,
      inv_one, one_smul]
  rw [hproj_iff]
  exact ⟨fun hz ↦ by rw [← hPtB_apply y, ← hz_def, hz],
    fun hy ↦ by rw [hz_def, hy, hBPt_apply]⟩

/-- Closed-form unit-step resolvent formula for $N_K + A$ on `EuclideanSpace ℝ (Fin n)`:
if $K$ is nonempty, closed, and convex, $A \succeq 0$, and $I + A = B^T B$ with $B$ invertible,
then $J_{N_K + A}(x) = P^T \mathrm{Proj}_{B K}(P x)$ for $P = (B^T)^{-1}$. -/
theorem resolvent_convexNormalCone_add_posSemidef_one {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hB : IsUnit B.det) (hfac : 1 + A = B.transpose * B)
    (x : EuclideanSpace ℝ (Fin n)) :
    resolvent
        (opAdd (VariationalAnalysis.convexNormalCone K) (ofFun (Matrix.toEuclideanLin A))) 1 x =
      Matrix.toEuclideanLin B.transpose⁻¹.transpose
        (Metric.nearestPointProj (Matrix.toEuclideanLin B '' K)
          (Matrix.toEuclideanLin B.transpose⁻¹ x)) :=
  (eq_resolvent_convexNormalCone_add_posSemidef_iff hK_ne hK_closed hK_conv hA hB hfac
    (x := x)).mp rfl

/-- Scaled closed-form resolvent formula for $N_K + A$ on `EuclideanSpace ℝ (Fin n)` with step
size $\gamma > 0$: if $1 + \gamma A = B^T B$ with $A \succeq 0$ and $B$ invertible, then
$J_{\gamma(N_K + A)}(x) = P^T \mathrm{Proj}_{B K}(P x)$ for $P = (B^T)^{-1}$. -/
theorem resolvent_convexNormalCone_add_posSemidef {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {γ : ℝ} (hγ : 0 < γ) (hB : IsUnit B.det) (hfac : 1 + γ • A = B.transpose * B)
    (x : EuclideanSpace ℝ (Fin n)) :
    resolvent
        (opAdd (VariationalAnalysis.convexNormalCone K) (ofFun (Matrix.toEuclideanLin A))) γ x =
      Matrix.toEuclideanLin B.transpose⁻¹.transpose
        (Metric.nearestPointProj (Matrix.toEuclideanLin B '' K)
          (Matrix.toEuclideanLin B.transpose⁻¹ x)) := by
  have hMax := isMaximalMonotone_convexNormalCone_add_posSemidef hK_ne hK_closed hK_conv hA
  have hγA : (γ • A).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [Matrix.IsHermitian]
      ext i j
      have hij := congrArg (fun M ↦ M i j) hA.isHermitian.eq
      simpa [Matrix.conjTranspose_apply] using congrArg (γ * ·) hij
    · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg hγ.le (hA.dotProduct_mulVec_nonneg v)
  have hscale :
      opSmul γ (opAdd (VariationalAnalysis.convexNormalCone K) (ofFun (Matrix.toEuclideanLin A))) =
        opAdd (VariationalAnalysis.convexNormalCone K)
          (ofFun (Matrix.toEuclideanLin (γ • A))) := by
    funext z
    ext w
    simp only [mem_opSmul_iff, mem_opAdd_iff, mem_ofFun_iff, map_smul, LinearMap.smul_apply]
    constructor
    · rintro ⟨_, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
      exact ⟨γ • u, VariationalAnalysis.smul_mem_convexNormalCone hγ.le hu,
        γ • Matrix.toEuclideanLin A z, rfl, (smul_add γ u _).symm⟩
    · rintro ⟨u, hu, _, rfl, rfl⟩
      refine ⟨γ⁻¹ • u + Matrix.toEuclideanLin A z,
        ⟨γ⁻¹ • u, VariationalAnalysis.smul_mem_convexNormalCone (inv_nonneg.mpr hγ.le) hu,
          Matrix.toEuclideanLin A z, rfl, rfl⟩, ?_⟩
      rw [smul_add, smul_inv_smul₀ hγ.ne']
  have hres_smul := hMax.resolvent_opSmul hγ zero_lt_one x
  rw [one_mul] at hres_smul
  rw [← hres_smul, hscale]
  exact resolvent_convexNormalCone_add_posSemidef_one hK_ne hK_closed hK_conv hγA hB hfac x

/-- Zero-matrix specialization ($A = 0$, $B = I$): the unit-step resolvent of $N_K + 0$ on
`EuclideanSpace ℝ (Fin n)` coincides with `Metric.nearestPointProj K`. -/
theorem resolvent_convexNormalCone_add_zero_one {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (x : EuclideanSpace ℝ (Fin n)) :
    resolvent
        (opAdd (VariationalAnalysis.convexNormalCone K)
          (ofFun (Matrix.toEuclideanLin (0 : Matrix (Fin n) (Fin n) ℝ)))) 1 x =
      Metric.nearestPointProj K x := by
  have hdet : IsUnit (1 : Matrix (Fin n) (Fin n) ℝ).det := by rw [Matrix.det_one]; exact isUnit_one
  have hfac : (1 : Matrix (Fin n) (Fin n) ℝ) + 0 = (1 : Matrix (Fin n) (Fin n) ℝ).transpose * 1 :=
    by simp
  have hinv1 : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 := by
    simpa only [one_mul] using Matrix.mul_nonsing_inv (1 : Matrix (Fin n) (Fin n) ℝ) hdet
  have h := resolvent_convexNormalCone_add_posSemidef_one hK_ne hK_closed hK_conv
    Matrix.PosSemidef.zero hdet hfac x
  simpa only [Matrix.transpose_one, hinv1, Matrix.toLpLin_one, LinearMap.id_apply,
    Set.image_id'] using h

end NormalConePlusPosSemidefResolvent

end Papers.arxiv_2609_29552
