module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eigil Fjeldgren Rischel, "Convex Duality
   Made Difficult", arXiv:2603.09429 (v1), https://arxiv.org/abs/2603.09429, DOI:
   https://doi.org/10.4204/EPTCS.442.1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2603_09429.EMinmaxBifibration
public import «Papers».arxiv_2603_09429.MinimaxSeparating
public import «Papers».arxiv_2603_09429.LegendreTransform

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Source Formalization Notes (`arXiv:2603.09429v1`)

This module provides compiling Lean counterexamples on canonical carriers under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), witnessing the seven formalization notes in
`Papers/arxiv-2603.09429/README.md` (`## Formalization Notes`), together with a standing-hypothesis
non-vacuity witness:

1. **`Proposition efr-002H` (`convex.tex`, lines 113–115)**:
   `counterexample_efr002H_affine_decomp` shows that for $X = \mathbb{R}$, $V = \mathbb{R}$,
   $A = (1, 2) \subset \mathbb{R}$ (open convex subset with $0 \notin A$), and
   $L(x, a) = x^2(a - 1)$, $L$ is convex in $x$ and affine in $a$, yet the unique decomposition
   $L(x, a) = f(x) + \langle g(x), a \rangle$ has $f(x) = -x^2$, which is not convex.
2. **`Proposition efr-0023` (`convex.tex`, line 132)**:
   `counterexample_efr0023_real_bifibration` shows in every universe `u` that real-valued
   `MinmaxProblem` / `MinmaxObj` fails to be an unrestricted Grothendieck bifibration: for
   $L(x, *) = x_{\downarrow}$ on `ULift.{u} ℝ × PUnit.{u + 1}`, `IsEmpty (MinmaxHom L K)` for
   every `K : MinmaxProblem PUnit.{u + 1} PUnit.{u + 1}`, and dually for $L'(*, y) = y_{\downarrow}$
   on `PUnit.{u + 1} × ULift.{u} ℝ`, `IsEmpty (MinmaxHom K L')` for every
   `K : MinmaxProblem PUnit.{u + 1} PUnit.{u + 1}` (so `minmaxForget.{u}` is neither opfibered nor
   fibered), whereas `eminmaxForget.{u}` is unconditionally both `IsFibered` and `IsOpfibered`.
3. **`Proposition efr-0023` (3) (`convex.tex`, line 135)**:
   `counterexample_efr0023_backwards_cartesian` shows that defining a backwards Cartesian lift of
   $L'(*, b) = b$ on $(*, [0, 1])$ along $\phi : [0, 1] \to *$ via the infimum formula
   $L_{\inf}(*, *) = \inf_{\phi(b) = *} L'(*, b) = 0$ fails the Cartesian universal property on
   $K(*, *) = 1$, whereas the supremum lift $L_{\sup}(*, *) = \sup_{\phi(b) = *} L'(*, b) = 1$
   satisfies `MinmaxProblem.isCartesian_backwards`.
4. **`Definition efr-001N` (`convex.tex`, lines 161–166)**:
   `counterexample_efr001N_convexTensor_toProd_not_injective` shows for $X = [0, 1]$ and the zero
   minmax problem $L : X \times X \to \mathbb{R}$ that `L.convexTensorProd L.flipDual` admits
   distinct states $\varphi_1 \neq \varphi_2 : I \to L \otimes_\Delta L^*$ projecting to the same
   point under `ConvexTensor.toProd`, whereas `MinmaxProblem.stateEquivNashEquilibrium` gives an
   exact bijection between `MinmaxHom MinmaxProblem.unitProblem (L.tensorProd L.flipDual)` and
   pairs $(x, y) \in X \times X$.
5. **`Proposition efr-002W` (`convex.tex`, lines 218 & 224)**:
   `counterexample_efr002W_not_open` refutes line 224's proof step claiming that every continuous
   surjection between compact Hausdorff spaces is open by exhibiting an explicit continuous
   affine surjection $f : E \to B$ between compact Hausdorff convex subsets $E \subset \mathbb{R}^3$
   and $B \subset \mathbb{R}^2$ that fails `IsOpenMap`, and a continuous payoff $L_{\mathrm{cone}}$
   on $E \times *$ whose fiberwise infimum pushforward $(f_! L_{\mathrm{cone}})(b) =
   \inf_{f(e)=b} L_{\mathrm{cone}}(e, *)$ is discontinuous. Proposition `efr-002W` itself holds
   without `IsOpenMap f` via `IsSolvablePair.of_affine_surjection` in `MinimaxSeparating.lean`.
6. **`Lemma efr-002X` & `Corollary efr-002Y` (`convex.tex`, lines 258–268)**:
   `counterexample_efr002Y_empty_pair` shows that for $X = \emptyset$ and $A = \emptyset$, $X$ is
   a compact topological convex space and $(X, \Delta^n)$ is solvable for every $n \ge 0$ (since
   $\Delta^n$ is nonempty), yet $(X, A) = (\emptyset, \emptyset)$ fails strong duality because
   $(L^+)^- = \inf \emptyset = \top \ne \bot = \sup \emptyset = (L^-)^+$.
7. **`Proposition efr-001T` (`convex.tex`, line 292)**:
   `counterexample_efr001T_zero_constraint` shows on $X = \mathbb{R}$, $Y = *$, $L(x, *) = 0$
   that $(L|_0)^+(0) = 0 = L^+(0)$ and $(L|_0)^+(1) = \top$, reversing the swapped cases $x = 0$
   and $x \ne 0$ stated on line 292.

Additionally, `formalizationNotes_standing_hypotheses_nonempty` provides a joint non-degenerate
witness for the standing hypotheses.
-/

@[expose] public section

namespace Papers.arxiv_2603_09429

open scoped Papers.arxiv_2603_09429

open CategoryTheory Convexity

/-- **Counterexample to `Proposition efr-002H` (`convex.tex`, lines 113–115)**:
On $X = \mathbb{R}$, $V = \mathbb{R}$, $A = (1, 2) \subset \mathbb{R}$ (an open convex subset with
$0 \notin A$), and $L(x, a) = x^2 (a - 1)$, $L$ is convex in $x$ and affine in $a$, yet any
decomposition $L(x, a) = f(x) + \langle g(x), a \rangle$ forces $f(x) = -x^2$, which fails
`IsConvexFn f` (and $g(x)(-1) = -x^2$ likewise fails convexity). -/
theorem counterexample_efr002H_affine_decomp :
    let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
    let _ : IsModuleConvexSpace ℝ ℝ := IsModuleConvexSpace.of_module
    let A : Set ℝ := Set.Ioo (1 : ℝ) 2
    have hA : Convex ℝ A := convex_Ioo (1 : ℝ) 2
    let _ : ConvexSpace ℝ A := convexSpaceOfConvex hA
    let L : @MinmaxProblem ℝ A ConvexSpace.ofModule (convexSpaceOfConvex hA) :=
      { payoff := fun p ↦ p.1 ^ 2 * (p.2.1 - 1)
        convex_left := fun a x₁ x₂ θ h0 h1 ↦ by
          dsimp only
          rw [convexCombPair_eq_sum]
          have ha_pos : 0 < a.1 - 1 := sub_pos.mpr a.2.1
          have hsq : (θ * x₁ + (1 - θ) * x₂) ^ 2 ≤ θ * x₁ ^ 2 + (1 - θ) * x₂ ^ 2 := by
            have : θ * x₁ ^ 2 + (1 - θ) * x₂ ^ 2 - (θ * x₁ + (1 - θ) * x₂) ^ 2 =
                θ * (1 - θ) * (x₁ - x₂) ^ 2 := by ring
            have hnonneg : 0 ≤ θ * (1 - θ) * (x₁ - x₂) ^ 2 :=
              mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (x₁ - x₂))
            linarith
          simp only [smul_eq_mul]
          nlinarith
        concave_right := fun x ↦ by
          rw [isConcaveFn_iff]
          intro a₁ a₂ θ h0 h1
          dsimp only
          have hval : ((convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1)
              a₁ a₂ : A) : ℝ) = θ * a₁.1 + (1 - θ) * a₂.1 := by
            have hv := isAffineMap_subtypeVal A
              (IsConvexSet.of_convexCombPair_mem (K := ℝ) fun c d hc hd hcd u hu w hw ↦ by
                rw [convexCombPair_eq_sum]
                exact hA hu hw hc hd hcd)
            rw [hv.map_convexCombPair, convexCombPair_eq_sum (x := (a₁ : ℝ))]
            rfl
          rw [hval]
          have : x ^ 2 * (θ * a₁.1 + (1 - θ) * a₂.1 - 1) =
              θ * (x ^ 2 * (a₁.1 - 1)) + (1 - θ) * (x ^ 2 * (a₂.1 - 1)) := by ring
          linarith }
    (interior A).Nonempty ∧ (0 : ℝ) ∉ A ∧
      (∀ x : ℝ, IsAffineMap ℝ (fun a : A ↦ L.payoff (x, a))) ∧
      ∀ (f : ℝ → ℝ) (g : ℝ → (ℝ →ₗ[ℝ] ℝ)),
        (∀ (x : ℝ) (a : A), L.payoff (x, a) = f x + g x a.1) →
          ¬ @IsConvexFn ℝ ConvexSpace.ofModule f := by
  intro _ _ A hA _ L
  refine ⟨⟨3 / 2, by rw [IsOpen.interior_eq isOpen_Ioo]; norm_num⟩,
    by simp only [A, Set.mem_Ioo]; norm_num, ?_, ?_⟩
  · intro x
    have hv := isAffineMap_subtypeVal A
      (IsConvexSet.of_convexCombPair_mem (K := ℝ) fun c d hc hd hcd u hu w hw ↦ by
        rw [convexCombPair_eq_sum]
        exact hA hu hw hc hd hcd)
    have hlin : IsAffineMap ℝ (fun y : ℝ ↦ x ^ 2 * (y - 1)) :=
      (isVectorAffine_iff_isAffineMap (fun y : ℝ ↦ x ^ 2 * (y - 1))).mp
        fun n w ys hw ↦ by
          simp only [smul_eq_mul]
          calc
            x ^ 2 * ((∑ i, w i * ys i) - 1)
                = x ^ 2 * (∑ i, w i * ys i) - x ^ 2 * ∑ i, w i := by rw [hw, mul_one]; ring
            _ = ∑ i, w i * (x ^ 2 * (ys i - 1)) := by
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  ring
    exact hlin.comp hv
  intro f g hfg hf_conv
  let a₁ : A := ⟨5 / 4, by simp only [A, Set.mem_Ioo]; norm_num⟩
  let a₂ : A := ⟨3 / 2, by simp only [A, Set.mem_Ioo]; norm_num⟩
  have hf_eq : ∀ x : ℝ, f x = -x ^ 2 := by
    intro x
    have h1 := hfg x a₁
    have h2 := hfg x a₂
    dsimp only [L, a₁, a₂] at h1 h2
    have hg1 : g x (5 / 4 : ℝ) = (5 / 4 : ℝ) * g x 1 := by
      simpa [smul_eq_mul] using (g x).map_smul (5 / 4 : ℝ) (1 : ℝ)
    have hg2 : g x (3 / 2 : ℝ) = (3 / 2 : ℝ) * g x 1 := by
      simpa [smul_eq_mul] using (g x).map_smul (3 / 2 : ℝ) (1 : ℝ)
    linarith
  have h0 := hf_conv (1 : ℝ) (-1 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
  rw [convexCombPair_eq_sum] at h0
  simp only [smul_eq_mul, hf_eq] at h0
  norm_num at h0

section
universe u

/-- **Counterexample to `Proposition efr-0023` (`convex.tex`, line 132)**:
Real-valued `MinmaxProblem` / `MinmaxObj` fails to be an unrestricted Grothendieck bifibration
in every universe `u`: for $L(x, *) = x_{\downarrow}$ on `ULift.{u} ℝ × PUnit.{u + 1}`, there
is no morphism $L \to K$ to any `K : MinmaxProblem PUnit.{u + 1} PUnit.{u + 1}` (so
`minmaxForget.{u}` is not opfibered), and dually for $L'(*, y) = y_{\downarrow}$ on
`PUnit.{u + 1} × ULift.{u} ℝ`, there is no morphism $K \to L'$ from any
`K : MinmaxProblem PUnit.{u + 1} PUnit.{u + 1}` (so `minmaxForget.{u}` is not fibered), whereas
`eminmaxForget.{u}` is unconditionally both fibered and opfibered. -/
theorem counterexample_efr0023_real_bifibration :
    let _ : ConvexSpace ℝ (ULift.{u} ℝ) := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ PUnit.{u + 1} := instConvexSpacePUnit
    let L : @MinmaxProblem (ULift.{u} ℝ) PUnit.{u + 1}
        ConvexSpace.ofModule instConvexSpacePUnit :=
      { payoff := fun p ↦ p.1.down
        convex_left := fun _ x₁ x₂ θ h0 h1 ↦ by
          let _ : ConvexSpace ℝ (ULift.{u} ℝ) := ConvexSpace.ofModule
          let _ : IsModuleConvexSpace ℝ (ULift.{u} ℝ) := IsModuleConvexSpace.of_module
          dsimp only
          rw [convexCombPair_eq_sum]
          simp [smul_eq_mul]
        concave_right := fun _ ↦ by
          rw [isConcaveFn_iff]
          intro _ _ _ _ _
          dsimp only
          linarith }
    let L' : @MinmaxProblem PUnit.{u + 1} (ULift.{u} ℝ)
        instConvexSpacePUnit ConvexSpace.ofModule :=
      { payoff := fun p ↦ p.2.down
        convex_left := fun _ _ _ _ _ _ ↦ by
          dsimp only
          linarith
        concave_right := fun _ ↦ by
          let _ : ConvexSpace ℝ (ULift.{u} ℝ) := ConvexSpace.ofModule
          let _ : IsModuleConvexSpace ℝ (ULift.{u} ℝ) := IsModuleConvexSpace.of_module
          rw [isConcaveFn_iff]
          intro y₁ y₂ θ h0 h1
          dsimp only
          rw [convexCombPair_eq_sum]
          simp [smul_eq_mul] }
    (∀ K : @MinmaxProblem PUnit.{u + 1} PUnit.{u + 1}
          instConvexSpacePUnit instConvexSpacePUnit,
        IsEmpty (MinmaxHom L K)) ∧
      (∀ K : @MinmaxProblem PUnit.{u + 1} PUnit.{u + 1}
          instConvexSpacePUnit instConvexSpacePUnit,
        IsEmpty (MinmaxHom K L')) ∧
      ¬ minmaxForget.{u}.IsOpfibered ∧
      ¬ minmaxForget.{u}.IsFibered ∧
      eminmaxForget.{u}.IsFibered ∧
      eminmaxForget.{u}.IsOpfibered := by
  intro _ _ L L'
  refine ⟨fun K ↦ ⟨fun φ ↦ ?_⟩, fun K ↦ ⟨fun ψ ↦ ?_⟩, ?_, ?_,
    eminmaxForget_isFibered, eminmaxForget_isOpfibered⟩
  · let c : ℝ := K.payoff (PUnit.unit, PUnit.unit)
    have hle := φ.payoff_le ⟨c - 1⟩ PUnit.unit
    change K.payoff (PUnit.unit, PUnit.unit) ≤ c - 1 at hle
    linarith
  · let c : ℝ := K.payoff (PUnit.unit, PUnit.unit)
    have hle := ψ.payoff_le PUnit.unit ⟨c + 1⟩
    change c + 1 ≤ K.payoff (PUnit.unit, PUnit.unit) at hle
    linarith
  · intro h_op
    let _ := h_op
    let M : MinmaxObj.{u, u} :=
      ⟨ULift.{u} ℝ, PUnit.{u + 1}, ConvexSpace.ofModule, instConvexSpacePUnit, L⟩
    let P : ConvexSpaceObj.{u} := ⟨PUnit.{u + 1}, instConvexSpacePUnit⟩
    let f : minmaxForget.obj M ⟶ (P, Opposite.op P) :=
      (ConvexSpace.AffineMap.const (R := ℝ) (X := ULift.{u} ℝ) PUnit.unit,
        𝟙 (Opposite.op P))
    obtain ⟨B, φ, hcocart⟩ := (Functor.isPreOpfibered_iff minmaxForget.{u}).mp inferInstance f
    let _ : minmaxForget.IsHomLift f φ := hcocart.toIsHomLift
    have hcod := IsHomLift.codomain_eq minmaxForget f φ
    have hprimal : B.primal = PUnit.{u + 1} := congr_arg (fun q ↦ q.1.carrier) hcod
    have hdual : B.dual = PUnit.{u + 1} := congr_arg (fun q ↦ q.2.unop.carrier) hcod
    have hsub : Subsingleton B.primal := hprimal ▸ inferInstance
    let b₀ : B.primal := φ.fwd ⟨0⟩
    let d₀ : B.dual := cast hdual.symm PUnit.unit
    let c : ℝ := B.problem.payoff (b₀, d₀)
    have hle := φ.payoff_le ⟨c - 1⟩ d₀
    have hfwd_eq : φ.fwd ⟨c - 1⟩ = b₀ := hsub.elim _ _
    rw [hfwd_eq] at hle
    change c ≤ c - 1 at hle
    linarith
  · intro h_fib
    let _ := h_fib
    let M' : MinmaxObj.{u, u} :=
      ⟨PUnit.{u + 1}, ULift.{u} ℝ, instConvexSpacePUnit, ConvexSpace.ofModule, L'⟩
    let P : ConvexSpaceObj.{u} := ⟨PUnit.{u + 1}, instConvexSpacePUnit⟩
    let f' : (P, Opposite.op P) ⟶ minmaxForget.obj M' :=
      (𝟙 P, Opposite.op (ConvexSpace.AffineMap.const (R := ℝ) (X := ULift.{u} ℝ) PUnit.unit))
    obtain ⟨A, ψ, hcart⟩ :=
      IsPreFibered.exists_isCartesian minmaxForget (R := (P, Opposite.op P)) rfl f'
    let _ : minmaxForget.IsHomLift f' ψ := hcart.toIsHomLift
    have hdom := IsHomLift.domain_eq minmaxForget f' ψ
    have hprimal : A.primal = PUnit.{u + 1} := congr_arg (fun q ↦ q.1.carrier) hdom
    have hdual : A.dual = PUnit.{u + 1} := congr_arg (fun q ↦ q.2.unop.carrier) hdom
    have hsub : Subsingleton A.dual := hdual ▸ inferInstance
    let a₀ : A.primal := cast hprimal.symm PUnit.unit
    let d₀ : A.dual := ψ.bwd ⟨0⟩
    let c : ℝ := A.problem.payoff (a₀, d₀)
    have hle := ψ.payoff_le a₀ ⟨c + 1⟩
    have hbwd_eq : ψ.bwd ⟨c + 1⟩ = d₀ := hsub.elim _ _
    rw [hbwd_eq] at hle
    change c + 1 ≤ c at hle
    linarith

end

/-- **Counterexample to `Proposition efr-0023` (3) (`convex.tex`, line 135)**:
On $X = *$, $A = *$, $B = [0, 1]$, $\phi : [0, 1] \to *$ the unique affine map, and
$L'(*, b) = b$, the infimum candidate $L_{\inf}(*, *) = \inf_{\phi(b) = *} L'(*, b) = 0$ admits no
morphism $(1_*, \phi) : (*, *, L_{\inf}) \to (*, [0, 1], L')$ at all
(`IsEmpty (MinmaxHom L_inf L')`), whereas the supremum formula gives
$L_{\sup}(*, *) = \sup_{\phi(b) = *} L'(*, b) = 1$. -/
theorem counterexample_efr0023_backwards_cartesian :
    let L' : MinmaxProblem PUnit.{1} (Set.Icc (0 : ℝ) 1) :=
      { payoff := fun p ↦ p.2.1
        convex_left := fun _ _ _ θ _ _ ↦ by
          dsimp only
          linarith
        concave_right := fun _ ↦ by
          rw [isConcaveFn_iff]
          intro b₁ b₂ θ h0 h1
          dsimp only
          have hval : ((convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1)
              b₁ b₂ : Set.Icc (0 : ℝ) 1) : ℝ) = θ * b₁.1 + (1 - θ) * b₂.1 := by
            let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
            let _ : IsModuleConvexSpace ℝ ℝ := IsModuleConvexSpace.of_module
            have hv := isAffineMap_subtypeVal (Set.Icc (0 : ℝ) 1)
              (IsConvexSet.of_convexCombPair_mem (K := ℝ) fun c d hc hd hcd x hx y hy ↦ by
                rw [convexCombPair_eq_sum]
                exact convex_Icc (0 : ℝ) 1 hx hy hc hd hcd)
            rw [hv.map_convexCombPair, convexCombPair_eq_sum (x := (b₁ : ℝ))]
            rfl
          rw [hval] }
    let L_inf : MinmaxProblem PUnit.{1} PUnit.{1} :=
      { payoff := fun _ ↦
          ⨅ b : {_b : Set.Icc (0 : ℝ) 1 // (PUnit.unit : PUnit.{1}) = PUnit.unit},
            L'.payoff (PUnit.unit, b.1)
        convex_left := fun _ _ _ θ _ _ ↦ by
          change (⨅ b : {_b : Set.Icc (0 : ℝ) 1 // (PUnit.unit : PUnit.{1}) = PUnit.unit},
              L'.payoff (PUnit.unit, b.1)) ≤
            θ * (⨅ b : {_b : Set.Icc (0 : ℝ) 1 // (PUnit.unit : PUnit.{1}) = PUnit.unit},
                L'.payoff (PUnit.unit, b.1)) +
              (1 - θ) * (⨅ b : {_b : Set.Icc (0 : ℝ) 1 // (PUnit.unit : PUnit.{1}) = PUnit.unit},
                L'.payoff (PUnit.unit, b.1))
          linarith
        concave_right := fun _ ↦ by
          rw [isConcaveFn_iff]
          intro _ _ θ _ _
          linarith }
    let L_sup : MinmaxProblem PUnit.{1} PUnit.{1} :=
      { payoff := fun _ ↦
          ⨆ b : {_b : Set.Icc (0 : ℝ) 1 // (PUnit.unit : PUnit.{1}) = PUnit.unit},
            L'.payoff (PUnit.unit, b.1)
        convex_left := fun _ _ _ θ _ _ ↦ by
          change (⨆ b : {_b : Set.Icc (0 : ℝ) 1 // (PUnit.unit : PUnit.{1}) = PUnit.unit},
              L'.payoff (PUnit.unit, b.1)) ≤
            θ * (⨆ b : {_b : Set.Icc (0 : ℝ) 1 // (PUnit.unit : PUnit.{1}) = PUnit.unit},
                L'.payoff (PUnit.unit, b.1)) +
              (1 - θ) * (⨆ b : {_b : Set.Icc (0 : ℝ) 1 // (PUnit.unit : PUnit.{1}) = PUnit.unit},
                L'.payoff (PUnit.unit, b.1))
          linarith
        concave_right := fun _ ↦ by
          rw [isConcaveFn_iff]
          intro _ _ θ _ _
          linarith }
    L_inf.payoff (PUnit.unit, PUnit.unit) = 0 ∧
      IsEmpty (MinmaxHom L_inf L') ∧
      L_sup.payoff (PUnit.unit, PUnit.unit) = 1 := by
  intro L' L_inf L_sup
  have hinf0 : L_inf.payoff (PUnit.unit, PUnit.unit) = 0 := by
    dsimp only [L_inf, L']
    let _ : Nonempty {b : Set.Icc (0 : ℝ) 1 // (PUnit.unit : PUnit.{1}) = PUnit.unit} :=
      ⟨⟨⟨0, by norm_num⟩, rfl⟩⟩
    refine le_antisymm ?_ ?_
    · refine ciInf_le
        (f := fun b : {b : Set.Icc (0 : ℝ) 1 // (PUnit.unit : PUnit.{1}) = PUnit.unit} ↦ b.1.1)
        ⟨0, fun _ ⟨b, hb⟩ ↦ hb ▸ b.1.2.1⟩ ⟨⟨0, by norm_num⟩, rfl⟩
    · refine le_ciInf fun b ↦ ?_
      exact b.1.2.1
  refine ⟨hinf0, ⟨fun f ↦ ?_⟩, ?_⟩
  · have hle := f.payoff_le PUnit.unit ⟨1, by norm_num⟩
    rw [hinf0] at hle
    change (1 : ℝ) ≤ 0 at hle
    linarith
  · dsimp only [L_sup, L']
    let _ : Nonempty {b : Set.Icc (0 : ℝ) 1 // (PUnit.unit : PUnit.{1}) = PUnit.unit} :=
      ⟨⟨⟨0, by norm_num⟩, rfl⟩⟩
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun b ↦ ?_
      exact b.1.2.2
    · refine le_ciSup
        (f := fun b : {b : Set.Icc (0 : ℝ) 1 // (PUnit.unit : PUnit.{1}) = PUnit.unit} ↦ b.1.1)
        ⟨1, fun _ ⟨b, hb⟩ ↦ hb ▸ b.1.2.2⟩ ⟨⟨1, by norm_num⟩, rfl⟩

/-- **Counterexample to using `ConvexTensor` as the monoidal product of minmax problems
(`Definition efr-001N`, `convex.tex`, lines 161–166)**:
For $X = [0, 1]$ and the zero minmax problem $L : X \times X \to \mathbb{R}$, the pullback
`L.convexTensorProd L.flipDual` admits distinct states
`φ₁ ≠ φ₂ : MinmaxHom MinmaxProblem.unitProblem (L.convexTensorProd L.flipDual)` with the same
projection under `ConvexTensor.toProd`, whereas `MinmaxProblem.stateEquivNashEquilibrium` gives an
exact bijection between `MinmaxHom MinmaxProblem.unitProblem (L.tensorProd L.flipDual)` and pairs
`(x, y) ∈ X × X`. -/
theorem counterexample_efr001N_convexTensor_toProd_not_injective :
    let L : MinmaxProblem (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
      { payoff := fun _ ↦ 0
        convex_left := fun _ _ _ _ _ _ ↦ by
          change (0 : ℝ) ≤ _
          linarith
        concave_right := fun _ ↦ by
          rw [isConcaveFn_iff]
          intro _ _ _ _ _
          linarith }
    (∃ φ₁ φ₂ : MinmaxHom MinmaxProblem.unitProblem (L.convexTensorProd L.flipDual),
        φ₁ ≠ φ₂ ∧
          ConvexTensor.toProd (φ₁.fwd PUnit.unit) =
            ConvexTensor.toProd (φ₂.fwd PUnit.unit)) ∧
      Nonempty (MinmaxHom MinmaxProblem.unitProblem (L.tensorProd L.flipDual) ≃
        Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) ∧
      Function.Bijective
        (fun ψ : MinmaxHom MinmaxProblem.unitProblem (L.tensorProd L.flipDual) ↦
          ψ.fwd PUnit.unit) := by
  intro L
  have hnot := convexTensor_toProd_not_injective
  rw [Function.Injective] at hnot
  push Not at hnot
  obtain ⟨z₁, z₂, hprod, hne⟩ := hnot
  let φ₁ : MinmaxHom MinmaxProblem.unitProblem (L.convexTensorProd L.flipDual) :=
    { fwd := ConvexSpace.AffineMap.const (R := ℝ) (X := PUnit.{1}) z₁
      bwd := ConvexSpace.AffineMap.const (R := ℝ)
        (X := ConvexTensor (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)) (PUnit.unit : PUnit.{1})
      payoff_le := fun _ q ↦ by
        rw [MinmaxProblem.convexTensorProd_payoff, MinmaxProblem.tensorProd_payoff,
          MinmaxProblem.flipDual_payoff, MinmaxProblem.unitProblem_payoff]
        dsimp only [L]
        linarith }
  let φ₂ : MinmaxHom MinmaxProblem.unitProblem (L.convexTensorProd L.flipDual) :=
    { fwd := ConvexSpace.AffineMap.const (R := ℝ) (X := PUnit.{1}) z₂
      bwd := ConvexSpace.AffineMap.const (R := ℝ)
        (X := ConvexTensor (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)) (PUnit.unit : PUnit.{1})
      payoff_le := fun _ q ↦ by
        rw [MinmaxProblem.convexTensorProd_payoff, MinmaxProblem.tensorProd_payoff,
          MinmaxProblem.flipDual_payoff, MinmaxProblem.unitProblem_payoff]
        dsimp only [L]
        linarith }
  have hφ_ne : φ₁ ≠ φ₂ := fun h ↦ hne (congr_arg (fun φ ↦ φ.fwd PUnit.unit) h)
  let e : MinmaxHom MinmaxProblem.unitProblem (L.tensorProd L.flipDual) ≃
      Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 :=
    (L.stateEquivNashEquilibrium).trans
      (Equiv.subtypeUnivEquiv fun (_ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) _ _ ↦ le_rfl)
  exact ⟨⟨φ₁, φ₂, hφ_ne, hprod⟩, ⟨e⟩, e.bijective⟩

/-- **Counterexample to the openness proof step of `Proposition efr-002W`
(`convex.tex`, lines 218 & 224)**:
On the compact Hausdorff convex sets $B = \{(x, y) \in \mathbb{R}^2 \mid x^2 + y^2 \le 1\}$ and
$E = \{((x, y), z) \in \mathbb{R}^2 \times \mathbb{R} \mid 0 \le z \le 1 \land
(x - z)^2 + y^2 \le (1 - z)^2\}$, the projection $f((x, y), z) = (x, y)$ is a continuous
affine surjection between compact Hausdorff topological convex spaces that fails `IsOpenMap`,
refuting `convex.tex:224`'s proof step claiming continuous surjections between compact Hausdorff
spaces are open; moreover, the continuous payoff $L_{\mathrm{cone}}(((x, y), z), *) = -z$ has a
discontinuous fiberwise infimum pushforward $b \mapsto \inf_{f(e) = b} L_{\mathrm{cone}}(e, *)$.
Proposition `efr-002W` itself nevertheless holds without `IsOpenMap f` via
`IsSolvablePair.of_affine_surjection` in `MinimaxSeparating.lean`. -/
theorem counterexample_efr002W_not_open :
    let B : Set (ℝ × ℝ) := {b | b.1 ^ 2 + b.2 ^ 2 ≤ 1}
    let E : Set ((ℝ × ℝ) × ℝ) :=
      {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ (p.1.1 - p.2) ^ 2 + p.1.2 ^ 2 ≤ (1 - p.2) ^ 2}
    have hB_conv : Convex ℝ B := by
      intro x hx y hy a b ha hb hab
      have hx' : x.1 ^ 2 + x.2 ^ 2 ≤ 1 := hx
      have hy' : y.1 ^ 2 + y.2 ^ 2 ≤ 1 := hy
      have hcs : (x.1 * y.1 + x.2 * y.2) ^ 2 ≤ (x.1 ^ 2 + x.2 ^ 2) * (y.1 ^ 2 + y.2 ^ 2) := by
        nlinarith [sq_nonneg (x.1 * y.2 - x.2 * y.1)]
      have hmul : x.1 * y.1 + x.2 * y.2 ≤ 1 := by
        by_contra! hgt
        have h1 : 1 < (x.1 * y.1 + x.2 * y.2) ^ 2 := by nlinarith
        have h2 : (x.1 ^ 2 + x.2 ^ 2) * (y.1 ^ 2 + y.2 ^ 2) ≤ 1 := by
          nlinarith [add_nonneg (sq_nonneg x.1) (sq_nonneg x.2)]
        linarith
      change (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 ≤ 1
      have hsum : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
      have hexp : (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 =
          a ^ 2 * (x.1 ^ 2 + x.2 ^ 2) + 2 * (a * b) * (x.1 * y.1 + x.2 * y.2) +
            b ^ 2 * (y.1 ^ 2 + y.2 ^ 2) := by ring
      have ha2 : a ^ 2 * (x.1 ^ 2 + x.2 ^ 2) ≤ a ^ 2 := by nlinarith [sq_nonneg a]
      have hb2 : b ^ 2 * (y.1 ^ 2 + y.2 ^ 2) ≤ b ^ 2 := by nlinarith [sq_nonneg b]
      have hab2 : 2 * (a * b) * (x.1 * y.1 + x.2 * y.2) ≤ 2 * (a * b) := by
        nlinarith [mul_nonneg ha hb]
      rw [hexp]
      linarith
    have hE_conv : Convex ℝ E := by
      intro x hx y hy a b ha hb hab
      have hx0 : 0 ≤ x.2 := hx.1
      have hx1 : x.2 ≤ 1 := hx.2.1
      have hx_cone : (x.1.1 - x.2) ^ 2 + x.1.2 ^ 2 ≤ (1 - x.2) ^ 2 := hx.2.2
      have hy0 : 0 ≤ y.2 := hy.1
      have hy1 : y.2 ≤ 1 := hy.2.1
      have hy_cone : (y.1.1 - y.2) ^ 2 + y.1.2 ^ 2 ≤ (1 - y.2) ^ 2 := hy.2.2
      have hz0 : 0 ≤ (a • x + b • y).2 := by
        change 0 ≤ a * x.2 + b * y.2
        nlinarith
      have hz1 : (a • x + b • y).2 ≤ 1 := by
        change a * x.2 + b * y.2 ≤ 1
        nlinarith
      refine ⟨hz0, hz1, ?_⟩
      have h1 : 0 ≤ 1 - x.2 := sub_nonneg.mpr hx1
      have h2 : 0 ≤ 1 - y.2 := sub_nonneg.mpr hy1
      have hcs : ((x.1.1 - x.2) * (y.1.1 - y.2) + x.1.2 * y.1.2) ^ 2 ≤
          ((x.1.1 - x.2) ^ 2 + x.1.2 ^ 2) * ((y.1.1 - y.2) ^ 2 + y.1.2 ^ 2) := by
        nlinarith [sq_nonneg ((x.1.1 - x.2) * y.1.2 - (y.1.1 - y.2) * x.1.2)]
      have hmul : (x.1.1 - x.2) * (y.1.1 - y.2) + x.1.2 * y.1.2 ≤ (1 - x.2) * (1 - y.2) := by
        by_contra! hgt
        have hlt1 : ((1 - x.2) * (1 - y.2)) ^ 2 <
            ((x.1.1 - x.2) * (y.1.1 - y.2) + x.1.2 * y.1.2) ^ 2 := by
          nlinarith [mul_nonneg h1 h2]
        have hle2 : ((x.1.1 - x.2) ^ 2 + x.1.2 ^ 2) * ((y.1.1 - y.2) ^ 2 + y.1.2 ^ 2) ≤
            ((1 - x.2) * (1 - y.2)) ^ 2 := by
          have hnon2 : 0 ≤ (y.1.1 - y.2) ^ 2 + y.1.2 ^ 2 := by positivity
          exact (mul_le_mul hx_cone hy_cone hnon2 (sq_nonneg (1 - x.2))).trans_eq (by ring)
        linarith
      change ((a * x.1.1 + b * y.1.1) - (a * x.2 + b * y.2)) ^ 2 +
          (a * x.1.2 + b * y.1.2) ^ 2 ≤ (1 - (a * x.2 + b * y.2)) ^ 2
      have hlin1 : a * x.1.1 + b * y.1.1 - (a * x.2 + b * y.2) =
          a * (x.1.1 - x.2) + b * (y.1.1 - y.2) := by ring
      have hlin2 : 1 - (a * x.2 + b * y.2) = a * (1 - x.2) + b * (1 - y.2) := by
        calc 1 - (a * x.2 + b * y.2) = (a + b) - (a * x.2 + b * y.2) := by rw [hab]
        _ = a * (1 - x.2) + b * (1 - y.2) := by ring
      rw [hlin1, hlin2]
      have hexpL : (a * (x.1.1 - x.2) + b * (y.1.1 - y.2)) ^ 2 +
            (a * x.1.2 + b * y.1.2) ^ 2 =
          a ^ 2 * ((x.1.1 - x.2) ^ 2 + x.1.2 ^ 2) +
            2 * (a * b) * ((x.1.1 - x.2) * (y.1.1 - y.2) + x.1.2 * y.1.2) +
            b ^ 2 * ((y.1.1 - y.2) ^ 2 + y.1.2 ^ 2) := by ring
      have hexpR : (a * (1 - x.2) + b * (1 - y.2)) ^ 2 =
          a ^ 2 * (1 - x.2) ^ 2 + 2 * (a * b) * ((1 - x.2) * (1 - y.2)) +
            b ^ 2 * (1 - y.2) ^ 2 := by ring
      have ha2 : a ^ 2 * ((x.1.1 - x.2) ^ 2 + x.1.2 ^ 2) ≤ a ^ 2 * (1 - x.2) ^ 2 :=
        mul_le_mul_of_nonneg_left hx_cone (sq_nonneg a)
      have hb2 : b ^ 2 * ((y.1.1 - y.2) ^ 2 + y.1.2 ^ 2) ≤ b ^ 2 * (1 - y.2) ^ 2 :=
        mul_le_mul_of_nonneg_left hy_cone (sq_nonneg b)
      have hab2 : 2 * (a * b) * ((x.1.1 - x.2) * (y.1.1 - y.2) + x.1.2 * y.1.2) ≤
          2 * (a * b) * ((1 - x.2) * (1 - y.2)) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
      rw [hexpL, hexpR]
      linarith
    let _ : ConvexSpace ℝ B := convexSpaceOfConvex hB_conv
    let _ : ConvexSpace ℝ E := convexSpaceOfConvex hE_conv
    let f : ConvexSpace.AffineMap ℝ E B :=
      { toFun := fun p ↦ ⟨p.1.1, by
          have hz0 : 0 ≤ p.1.2 := p.2.1
          have hz1 : p.1.2 ≤ 1 := p.2.2.1
          have hcone : (p.1.1.1 - p.1.2) ^ 2 + p.1.1.2 ^ 2 ≤ (1 - p.1.2) ^ 2 := p.2.2.2
          have hx1 : p.1.1.1 ≤ 1 := by
            by_contra! hgt
            have h1z : 0 ≤ 1 - p.1.2 := sub_nonneg.mpr hz1
            nlinarith [h1z, sq_nonneg p.1.1.2]
          change p.1.1.1 ^ 2 + p.1.1.2 ^ 2 ≤ 1
          have hprod : 0 ≤ p.1.2 * (1 - p.1.1.1) := mul_nonneg hz0 (sub_nonneg.mpr hx1)
          have hid : p.1.1.1 ^ 2 + p.1.1.2 ^ 2 + 2 * (p.1.2 * (1 - p.1.1.1)) - 1 =
              (p.1.1.1 - p.1.2) ^ 2 + p.1.1.2 ^ 2 - (1 - p.1.2) ^ 2 := by ring
          linarith [hid, hprod, hcone]⟩
        isAffineMap_toFun := ⟨fun w ↦ by
          apply Subtype.ext
          let _ : ConvexSpace ℝ ((ℝ × ℝ) × ℝ) := ConvexSpace.ofModule
          let _ : ConvexSpace ℝ (ℝ × ℝ) := ConvexSpace.ofModule
          have hEset : IsConvexSet ℝ E :=
            IsConvexSet.of_convexCombPair_mem (K := ℝ) fun c d hc hd hcd u hu v hv ↦ by
              rw [convexCombPair_eq_sum]
              exact hE_conv hu hv hc hd hcd
          have hBset : IsConvexSet ℝ B :=
            IsConvexSet.of_convexCombPair_mem (K := ℝ) fun c d hc hd hcd u hu v hv ↦ by
              rw [convexCombPair_eq_sum]
              exact hB_conv hu hv hc hd hcd
          have hLHS : (w.sConvexComb : (ℝ × ℝ) × ℝ) = w.iConvexComb (Subtype.val : E → _) :=
            subtypeVal_sConvexComb E hEset w
          have hRHS : ((w.map (fun p : E ↦ (⟨p.1.1, by
              have hz0 : 0 ≤ p.1.2 := p.2.1
              have hz1 : p.1.2 ≤ 1 := p.2.2.1
              have hcone : (p.1.1.1 - p.1.2) ^ 2 + p.1.1.2 ^ 2 ≤ (1 - p.1.2) ^ 2 := p.2.2.2
              have hx1 : p.1.1.1 ≤ 1 := by
                by_contra! hgt
                have h1z : 0 ≤ 1 - p.1.2 := sub_nonneg.mpr hz1
                nlinarith [h1z, sq_nonneg p.1.1.2]
              change p.1.1.1 ^ 2 + p.1.1.2 ^ 2 ≤ 1
              have hprod : 0 ≤ p.1.2 * (1 - p.1.1.1) := mul_nonneg hz0 (sub_nonneg.mpr hx1)
              have hid : p.1.1.1 ^ 2 + p.1.1.2 ^ 2 + 2 * (p.1.2 * (1 - p.1.1.1)) - 1 =
                  (p.1.1.1 - p.1.2) ^ 2 + p.1.1.2 ^ 2 - (1 - p.1.2) ^ 2 := by ring
              linarith [hid, hprod, hcone]⟩ : B))).sConvexComb : ℝ × ℝ) =
              w.iConvexComb (fun p : E ↦ p.1.1) := by
            rw [subtypeVal_sConvexComb B hBset, iConvexComb_map]
          have hfst : IsAffineMap ℝ (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) :=
            isAffineMap_of_linear (LinearMap.fst ℝ (ℝ × ℝ) ℝ)
          change (w.sConvexComb : (ℝ × ℝ) × ℝ).1 = _
          rw [hLHS, hfst.map_iConvexComb, hRHS]
          rfl⟩ }
    let L_cone : MinmaxProblem E PUnit.{1} :=
      { payoff := fun p ↦ -p.1.1.2
        convex_left := fun _ x₁ x₂ θ h0 h1 ↦ by
          dsimp only
          let _ : ConvexSpace ℝ ((ℝ × ℝ) × ℝ) := ConvexSpace.ofModule
          let _ : IsModuleConvexSpace ℝ ((ℝ × ℝ) × ℝ) := IsModuleConvexSpace.of_module
          have hEset : IsConvexSet ℝ E :=
            IsConvexSet.of_convexCombPair_mem (K := ℝ) fun c d hc hd hcd u hu v hv ↦ by
              rw [convexCombPair_eq_sum]
              exact hE_conv hu hv hc hd hcd
          have hval := isAffineMap_subtypeVal E hEset
          have hcomb : ((convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1)
              x₁ x₂ : E) : (ℝ × ℝ) × ℝ) =
              θ • x₁.1 + (1 - θ) • x₂.1 := by
            rw [hval.map_convexCombPair, convexCombPair_eq_sum (x := (x₁ : (ℝ × ℝ) × ℝ))]
          have h2 : (convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1)
              x₁ x₂ : E).1.2 = θ * x₁.1.2 + (1 - θ) * x₂.1.2 :=
            congrArg Prod.snd hcomb
          rw [h2]
          linarith
        concave_right := fun _ ↦ by
          rw [isConcaveFn_iff]
          intro _ _ _ _ _
          dsimp only
          linarith }
    Convex ℝ B ∧ IsCompact B ∧ Convex ℝ E ∧ IsCompact E ∧
      CompactSpace E ∧ CompactSpace B ∧ T2Space E ∧ T2Space B ∧
      TopConvexSpace E ∧ TopConvexSpace B ∧
      Continuous f ∧ Function.Surjective f ∧ ¬ IsOpenMap f ∧
      Continuous L_cone.payoff ∧
      ¬ Continuous (fun b : B ↦
        ⨅ e : {e : E // f e = b}, L_cone.payoff (e.1, PUnit.unit)) := by
  intro B E hB_conv hE_conv _ _ f L_cone
  have hB_closed : IsClosed B :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hB_sub : B ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    rintro ⟨x, y⟩ hxy
    change x ^ 2 + y ^ 2 ≤ 1 at hxy
    exact ⟨⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩,
      ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩⟩
  have hB_comp : IsCompact B :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hB_closed hB_sub
  have hE_closed : IsClosed E :=
    (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_const).inter
        (isClosed_le
          (((continuous_fst.comp continuous_fst).sub continuous_snd).pow 2 |>.add
            ((continuous_snd.comp continuous_fst).pow 2))
          ((continuous_const.sub continuous_snd).pow 2)))
  have hE_sub : E ⊆ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨⟨x, y⟩, z⟩ ⟨hz0, hz1, hcone⟩
    have hx1 : x ≤ 1 := by
      by_contra! hgt
      have h1z : 0 ≤ 1 - z := sub_nonneg.mpr hz1
      nlinarith [sq_nonneg y]
    have hprod : 0 ≤ z * (1 - x) := mul_nonneg hz0 (sub_nonneg.mpr hx1)
    have hid : x ^ 2 + y ^ 2 + 2 * (z * (1 - x)) - 1 = (x - z) ^ 2 + y ^ 2 - (1 - z) ^ 2 := by
      ring
    have hxy : x ^ 2 + y ^ 2 ≤ 1 := by linarith
    exact ⟨⟨⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩,
      ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩⟩, ⟨hz0, hz1⟩⟩
  have hE_comp : IsCompact E :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).of_isClosed_subset hE_closed hE_sub
  have hE_compact : CompactSpace E := isCompact_iff_compactSpace.mp hE_comp
  have hB_compact : CompactSpace B := isCompact_iff_compactSpace.mp hB_comp
  have hf_cont : Continuous f := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hf_surj : Function.Surjective f := fun b ↦
    ⟨⟨(b.1, 0), le_rfl, zero_le_one, by
        change (b.1.1 - 0) ^ 2 + b.1.2 ^ 2 ≤ (1 - 0) ^ 2
        simp only [sub_zero, one_pow]
        exact b.2⟩,
      Subtype.ext rfl⟩
  have hL_cont : Continuous L_cone.payoff :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).neg
  let γ : ℝ → B := fun t ↦
    ⟨((1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2)), by
      have hpos : 0 < 1 + t ^ 2 := by positivity
      have hid : ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + ((2 * t) / (1 + t ^ 2)) ^ 2 = 1 := by
        field_simp [hpos.ne']
        ring
      exact hid.le⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (continuous_const.sub (continuous_id.pow 2)).div
        (continuous_const.add (continuous_id.pow 2)) fun t ↦ by positivity
    · exact (continuous_const.mul continuous_id).div
        (continuous_const.add (continuous_id.pow 2)) fun t ↦ by positivity
  let b₀ : B := ⟨(1, 0), by change (1 : ℝ) ^ 2 + 0 ^ 2 ≤ 1; norm_num⟩
  have hγ0 : γ 0 = b₀ := by
    apply Subtype.ext
    apply Prod.ext <;> norm_num [γ, b₀]
  have hγ_circ : ∀ t : ℝ, (γ t).1.1 ^ 2 + (γ t).1.2 ^ 2 = 1 := fun t ↦ by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    dsimp only [γ]
    field_simp [hpos.ne']
    ring
  have hγ_lt : ∀ t : ℝ, t ≠ 0 → (γ t).1.1 < 1 := fun t ht ↦ by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hsq : 0 < t ^ 2 := sq_pos_iff.mpr ht
    dsimp only [γ]
    rw [div_lt_one hpos]
    linarith
  have hfib_zero : ∀ t : ℝ, t ≠ 0 → ∀ e : E, f e = γ t → e.1.2 = 0 := by
    intro t ht e he
    have hx : e.1.1.1 = (γ t).1.1 := congrArg (fun b : B ↦ b.1.1) he
    have hy : e.1.1.2 = (γ t).1.2 := congrArg (fun b : B ↦ b.1.2) he
    have hcirc : e.1.1.1 ^ 2 + e.1.1.2 ^ 2 = 1 := by rw [hx, hy]; exact hγ_circ t
    have hlt1 : e.1.1.1 < 1 := by rw [hx]; exact hγ_lt t ht
    have hz0 : 0 ≤ e.1.2 := e.2.1
    have hcone : (e.1.1.1 - e.1.2) ^ 2 + e.1.1.2 ^ 2 ≤ (1 - e.1.2) ^ 2 := e.2.2.2
    have hmul_nonpos : 2 * e.1.2 * (1 - e.1.1.1) ≤ 0 := by
      have hid : 2 * e.1.2 * (1 - e.1.1.1) =
          ((e.1.1.1 - e.1.2) ^ 2 + e.1.1.2 ^ 2) - (1 - e.1.2) ^ 2 +
            (1 - (e.1.1.1 ^ 2 + e.1.1.2 ^ 2)) := by ring
      linarith
    have h1x_pos : 0 < 1 - e.1.1.1 := sub_pos.mpr hlt1
    have hz_nonpos : e.1.2 ≤ 0 := by nlinarith
    exact le_antisymm hz_nonpos hz0
  have hnot_open : ¬ IsOpenMap f := by
    intro hf_open
    let U : Set E := {e : E | (1 / 2 : ℝ) < e.1.2}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
    have hfU_open : IsOpen (f '' U) := hf_open U hU_open
    let e₀ : E := ⟨((1, 0), 1), zero_le_one, le_rfl, by norm_num⟩
    have hb₀_mem : b₀ ∈ f '' U := ⟨e₀, by simp [U, e₀]; norm_num, Subtype.ext rfl⟩
    have hnhds : γ ⁻¹' (f '' U) ∈ nhds (0 : ℝ) := by
      have hmem : f '' U ∈ nhds b₀ := hfU_open.mem_nhds hb₀_mem
      rw [← hγ0] at hmem
      exact hγ_cont.continuousAt.preimage_mem_nhds hmem
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds
    let t : ℝ := δ / 2
    have ht_pos : 0 < t := half_pos hδ_pos
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact half_lt_self hδ_pos
    obtain ⟨e, heU, he_eq⟩ := hball ht_ball
    have hz0 : e.1.2 = 0 := hfib_zero t ht_pos.ne' e he_eq
    have hz_gt : (1 / 2 : ℝ) < e.1.2 := heU
    linarith
  have hnot_cont :
      ¬ Continuous (fun b : B ↦ ⨅ e : {e : E // f e = b}, L_cone.payoff (e.1, PUnit.unit)) := by
    intro hg_cont
    let g : B → ℝ := fun b ↦ ⨅ e : {e : E // f e = b}, L_cone.payoff (e.1, PUnit.unit)
    have hg0 : g b₀ = -1 := by
      let e₀ : E := ⟨((1, 0), 1), zero_le_one, le_rfl, by norm_num⟩
      have he₀ : f e₀ = b₀ := Subtype.ext rfl
      have hbdd :
          BddBelow (Set.range fun e : {e : E // f e = b₀} ↦ L_cone.payoff (e.1, PUnit.unit)) := by
        refine ⟨-1, ?_⟩
        rintro _ ⟨e, rfl⟩
        change -1 ≤ -e.1.1.2
        linarith [e.1.2.2.1]
      refine le_antisymm ?_ ?_
      · exact ciInf_le hbdd ⟨e₀, he₀⟩
      · have hne : Nonempty {e : E // f e = b₀} := ⟨⟨e₀, he₀⟩⟩
        refine le_ciInf fun e ↦ ?_
        change -1 ≤ -e.1.1.2
        linarith [e.1.2.2.1]
    have hg_pos : ∀ t : ℝ, t ≠ 0 → g (γ t) = 0 := by
      intro t ht
      let e_t : E := ⟨((γ t).1, 0), le_rfl, zero_le_one, by simpa using (hγ_circ t).le⟩
      have he_t : f e_t = γ t := Subtype.ext rfl
      have hne : Nonempty {e : E // f e = γ t} := ⟨⟨e_t, he_t⟩⟩
      have hconst : (fun e : {e : E // f e = γ t} ↦ L_cone.payoff (e.1, PUnit.unit)) =
          fun _ ↦ (0 : ℝ) := by
        ext e
        change -e.1.1.2 = 0
        rw [hfib_zero t ht e.1 e.2, neg_zero]
      dsimp only [g]
      rw [hconst]
      exact Real.iInf_const_zero
    have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim1 : Filter.Tendsto (fun n : ℕ ↦ g (γ ((1 : ℝ) / ((n : ℝ) + 1))))
        Filter.atTop (nhds (-1 : ℝ)) := by
      rw [← hg0, ← hγ0]
      exact (hg_cont.comp hγ_cont).continuousAt.tendsto.comp hlim
    have hlim2 : Filter.Tendsto (fun n : ℕ ↦ g (γ ((1 : ℝ) / ((n : ℝ) + 1))))
        Filter.atTop (nhds (0 : ℝ)) := by
      have hseq : (fun n : ℕ ↦ g (γ ((1 : ℝ) / ((n : ℝ) + 1)))) = fun _ ↦ (0 : ℝ) := by
        ext n
        exact hg_pos _ (by positivity)
      rw [hseq]
      exact tendsto_const_nhds
    have hcontr := tendsto_nhds_unique hlim1 hlim2
    norm_num at hcontr
  exact ⟨hB_conv, hB_comp, hE_conv, hE_comp, hE_compact, hB_compact, inferInstance, inferInstance,
    topConvexSpaceOfConvex hE_conv, topConvexSpaceOfConvex hB_conv,
    hf_cont, hf_surj, hnot_open, hL_cont, hnot_cont⟩

/-- **Counterexample to `Lemma efr-002X` & `Corollary efr-002Y` (`convex.tex`, lines 258–268)**:
When $X = \emptyset$ and $A = \emptyset$, $X$ is a compact topological convex space and
$(X, \Delta^n)$ is solvable for every $n \ge 0$ (since $\Delta^n$ is nonempty), yet
$(X, A) = (\emptyset, \emptyset)$ is not solvable because $(L^+)^- = \inf \emptyset = \top \ne
\bot = \sup \emptyset = (L^-)^+$. -/
theorem counterexample_efr002Y_empty_pair :
    let _ : ConvexSpace ℝ Empty :=
      { sConvexComb := fun w ↦
          False.elim (by
            obtain ⟨x, _⟩ := w.weights.support_nonempty_iff.mpr (fun h0 ↦ by
              have htot := w.total
              rw [h0, Finsupp.sum_zero_index] at htot
              exact zero_ne_one htot)
            exact x.elim)
        sConvexComb_single := fun x ↦ x.elim
        assoc := fun w ↦
          False.elim (by
            obtain ⟨s, _⟩ := w.weights.support_nonempty_iff.mpr (fun h0 ↦ by
              have htot := w.total
              rw [h0, Finsupp.sum_zero_index] at htot
              exact zero_ne_one htot)
            obtain ⟨x, _⟩ := s.weights.support_nonempty_iff.mpr (fun h0 ↦ by
              have htot := s.total
              rw [h0, Finsupp.sum_zero_index] at htot
              exact zero_ne_one htot)
            exact x.elim) }
    let _ : TopConvexSpace Empty :=
      { continuous_affine_simplex := fun _ f ↦
          continuous_def.mpr fun U _ ↦ by
            have hemp : f ⁻¹' U = ∅ := by
              ext z
              exact (f z).elim
            rw [hemp]
            exact isOpen_empty }
    let L : MinmaxProblem Empty Empty :=
      { payoff := fun p ↦ p.1.elim
        convex_left := fun y ↦ y.elim
        concave_right := fun x ↦ x.elim }
    CompactSpace Empty ∧
      (∀ n : ℕ, IsSolvablePair Empty (StdSimplex ℝ (Fin (n + 1)))) ∧
      Continuous L.payoff ∧
      L.primalOptVal = ⊤ ∧
      L.dualOptVal = ⊥ ∧
      ¬ IsSolvablePair Empty Empty := by
  intro _ _ L
  refine ⟨inferInstance, fun n M _ ↦ ?_, continuous_of_discreteTopology, ?_, ?_, fun hsol ↦ ?_⟩
  · rw [MinmaxProblem.hasStrongDuality_def, MinmaxProblem.primalOptVal_def,
      MinmaxProblem.dualOptVal_def]
    have hinf : (⨅ x : Empty, M.primalVal x) = ⊤ := iInf_of_empty _
    have hdual : ∀ a : StdSimplex ℝ (Fin (n + 1)), M.dualVal a = ⊤ := fun a ↦ by
      rw [MinmaxProblem.dualVal_def]
      exact iInf_of_empty _
    simp_rw [hdual]
    rw [hinf, iSup_const]
  · rw [MinmaxProblem.primalOptVal_def]
    exact iInf_of_empty _
  · rw [MinmaxProblem.dualOptVal_def]
    exact iSup_of_empty _
  · have hsd : L.HasStrongDuality := hsol L continuous_of_discreteTopology
    rw [MinmaxProblem.hasStrongDuality_def, MinmaxProblem.primalOptVal_def,
      MinmaxProblem.dualOptVal_def, iInf_of_empty, iSup_of_empty] at hsd
    exact top_ne_bot hsd

/-- **Counterexample to `Proposition efr-001T` (`convex.tex`, line 292)**:
For $X = \mathbb{R}$, $Y = *$, and $L(x, *) = 0$, we have $(L|_0)^+(0) = 0 = L^+(0)$ and
$(L|_0)^+(1) = \top$, showing that the cases $x = 0$ and $x \ne 0$ are swapped on line 292. -/
theorem counterexample_efr001T_zero_constraint :
    let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ ℝ) := ConvexSpace.ofModule
    let L : @MinmaxProblem ℝ PUnit.{1} ConvexSpace.ofModule instConvexSpacePUnit :=
      { payoff := fun _ ↦ 0
        convex_left := fun _ _ _ θ _ _ ↦ by
          change (0 : ℝ) ≤ θ * 0 + (1 - θ) * 0
          linarith
        concave_right := fun _ ↦ by
          rw [isConcaveFn_iff]
          intro _ _ θ _ _
          linarith }
    (zeroConstrainedLeft L).primalVal (0 : ℝ) = L.primalVal (0 : ℝ) ∧
      L.primalVal (0 : ℝ) = (0 : EReal) ∧
      (zeroConstrainedLeft L).primalVal (1 : ℝ) = ⊤ := by
  intro _ _ L
  refine ⟨zeroConstrainedLeft_primalVal_zero L, ?_,
    zeroConstrainedLeft_primalVal_ne_zero L one_ne_zero⟩
  rw [MinmaxProblem.primalVal_def]
  dsimp only [L]
  exact iSup_const

/-- **Standing-hypothesis non-vacuity witness**: Exhibits concrete non-degenerate canonical
carriers jointly satisfying the repaired hypotheses of Propositions `efr-002H`, `efr-001T`,
`efr-0023` (3), and Corollary `efr-002Y` ($A = (-1, 1) \subset \mathbb{R}$ convex with
$0 \in \mathrm{int}(A)$, non-constant quadratic-linear payoff $L(x, a) = x^2(1 + a)$, and
nonempty compact topological convex spaces $[0, 1]$ forming a solvable pair). -/
theorem formalizationNotes_standing_hypotheses_nonempty :
    let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
    let _ : ConvexSpace ℝ (Module.Dual ℝ ℝ) := ConvexSpace.ofModule
    let A : Set ℝ := Set.Ioo (-1 : ℝ) 1
    have hA : Convex ℝ A := convex_Ioo (-1 : ℝ) 1
    let _ : ConvexSpace ℝ A := convexSpaceOfConvex hA
    (interior A).Nonempty ∧
      (0 : ℝ) ∈ A ∧
      (∃ (L : @MinmaxProblem ℝ A ConvexSpace.ofModule (convexSpaceOfConvex hA)),
        (∀ x : ℝ, IsAffineMap ℝ (fun a : A ↦ L.payoff (x, a))) ∧
        (zeroConstrainedLeft L).primalVal (0 : ℝ) = L.primalVal (0 : ℝ) ∧
        (zeroConstrainedLeft L).primalVal (1 : ℝ) = ⊤) ∧
      (Nonempty (Set.Icc (0 : ℝ) 1) ∧
        IsSolvablePair (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)) := by
  intro _ _ A hA _
  obtain ⟨hint, h0, L, haff, _, _, _, _, _, _, _⟩ :=
    existsUnique_affine_decomp_nondegenerate_witness
  let _ : Nonempty A := ⟨⟨0, h0⟩⟩
  refine ⟨hint, h0, ⟨L, haff, zeroConstrainedLeft_primalVal_zero L,
    zeroConstrainedLeft_primalVal_ne_zero L one_ne_zero⟩,
    ⟨⟨⟨0, le_rfl, zero_le_one⟩⟩, isSolvablePair_unitInterval⟩⟩

end Papers.arxiv_2603_09429
