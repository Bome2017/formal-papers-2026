module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Godard and Lucas Reis,
   "Graphs from quadratic forms and vector spaces over finite fields", arXiv:2605.21866 (v1),
   https://arxiv.org/abs/2605.21866v1. Original paper copyright (c) 2026 Jean Godard and Lucas Reis,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2605_21866.CharacterSums
public import Papers.arxiv_2605_21866.Defs

import TauCeti.FieldTheory.Finite.EulerCriterion

/-!
# Clique Bounds, Diameter-Two Connectivity, and Sharpness for $Q_b(X, Y) = X^2 + b X Y + Y^2$

This module formalizes the clique-number estimates, diameter-two connectivity theorem, intermediate
subfield optimality and disconnectedness constructions, intended-domain non-vacuity witness, and
even-characteristic failure witness for the one-parameter quadratic subspace graphs
$\Gamma(Q_b, V)$ associated to $Q_b(X, Y) = X^2 + b X Y + Y^2$ ($b \neq 0$) from Jean Godard and
Lucas Reis, *Graphs from quadratic forms and vector spaces over finite fields*
(`arXiv:2605.21866v1`).

Given a finite extension $E / F$ of finite fields, a proper $F$-subspace $V \subsetneq E$, and a
nonzero parameter $b \in E^\times$, the undirected simple graph `graphParam b V` on vertex set $E$
has edges $\{x, y\}$ whenever $x \neq y$ and $x^2 + b x y + y^2 \in V$. We prove:

1. **Uniform square-root clique bound and subfield optimality**:
   via the bilinear additive character sum estimate `norm_sum_addChar_quadParam_apply_le`, every
   proper $F$-subspace $V \neq \top$ and $b \neq 0$ (in arbitrary characteristic) satisfies
   `(graphParam b V).cliqueNum ≤ √(#E) + 2` (`cliqueNum_graphParam_le_sqrt_add_two`). When
   `[E : F] = 2 * k` (`1 ≤ k`), the half-degree Frobenius-fixed subfield
   `U = (IntermediateField.frobeniusPow F E k).toSubmodule` has cardinality `(#F) ^ k` and, for
   every nonzero `b ∈ IntermediateField.frobeniusPow F E k`, induces a clique in `graphParam b U`,
   yielding the sharp integer sandwich `(#F) ^ k ≤ (graphParam b U).cliqueNum ≤ (#F) ^ k + 2`
   (`cliqueNum_graphParam_frobeniusPow_bounds`).
2. **Diameter-$2$ connectivity above the $3 n / 4$ threshold**:
   in odd characteristic (`ringChar E ≠ 2`), `graphParam b V ≠ ⊤` whenever `V ≠ ⊤`
   (`graphParam_ne_top_of_ne_top`). Using trace-dual indicator sums and Weil's univariate character
   bound, whenever `(#F : ℝ) ^ (3 * ([E : F] : ℝ) / 4) ≤ (#V : ℝ)` and `b ≠ 0`, every pair of
   distinct non-adjacent vertices `x ≠ y` in `graphParam b V` admits a common neighbor
   (`exists_common_neighbor_graphParam_of_not_adj`). Consequently, for `V ≠ ⊤` and `b ≠ 0`,
   `graphParam b V` is connected with extended diameter `ediam = 2` and diameter `diam = 2`
   (`thm_diam`).
3. **Half-dimension disconnectedness threshold**:
   in odd characteristic with `[E : F] = 2 * k` (`1 ≤ k`), every element of
   `IntermediateField.frobeniusPow F E k` is a square in `E` (`isSquare_of_mem_frobeniusPow_half`).
   Scaling by any nonsquare `α : E` produces an $F$-subspace `U` of cardinality `(#F) ^ k` in which
   `0` is an isolated vertex of `graphParam b U` for every `b : E`, so `graphParam b U` is
   disconnected (`isolated_zero_and_not_connected_graphParam_scale_frobeniusPow`,
   `exists_subspace_card_eq_pow_not_connected_graphParam`).
4. **Concrete witnesses in odd and even characteristic**:
   over `GaloisField 3 4` (`q = 3, n = 4`), the trace hyperplane
   `V = LinearMap.ker (Algebra.trace (ZMod 3) (GaloisField 3 4))` has `#V = 27 = 3 ^ (3 * 4 / 4)`
   and `graphParam 1 V` is connected of diameter `2`
   (`nonvacuity_thm_diam_galoisField_three_four`). By contrast, over `GaloisField 2 4`
   (`q = 2, n = 4`, characteristic `2`), the trace hyperplane of size `8 = 2 ^ (3 * 4 / 4)` admits
   `b ≠ 0` for which `b⁻¹` is isolated in `graphParam b V`, so `graphParam b V` is disconnected
   with `ediam = ⊤` (`exists_not_connected_graphParam_galoisField_two_four`).

## Main declarations

* `QuadraticSubspaceGraph.norm_sum_addChar_quadParam_apply_le`: bilinear additive character sum
  bound restated directly for `quadParam b (x, y)`.
* `QuadraticSubspaceGraph.cliqueNum_graphParam_le_sqrt_add_two`: uniform upper bound
  `((graphParam b V).cliqueNum : ℝ) ≤ Real.sqrt (Fintype.card E) + 2` for `V ≠ ⊤` and `b ≠ 0`.
* `QuadraticSubspaceGraph.cliqueNum_graphParam_frobeniusPow_bounds`: subfield optimality sandwich
  `(Fintype.card F) ^ k ≤ (graphParam b U).cliqueNum ≤ (Fintype.card F) ^ k + 2` for
  `U = (IntermediateField.frobeniusPow F E k).toSubmodule` at `[E : F] = 2 * k`.
* `QuadraticSubspaceGraph.graphParam_ne_top_of_ne_top`: non-completeness `graphParam b V ≠ ⊤` for
  proper subspaces `V ≠ ⊤` in odd characteristic.
* `QuadraticSubspaceGraph.exists_common_neighbor_graphParam_of_not_adj`: existence of a common
  neighbor for distinct non-adjacent vertices when `(#F) ^ (3 n / 4) ≤ #V` in odd characteristic.
* `QuadraticSubspaceGraph.thm_diam`:
  connectedness and exact diameter `ediam = 2`, `diam = 2` for `graphParam b V` above the
  `(#F) ^ (3 n / 4)` threshold in odd characteristic.
* `QuadraticSubspaceGraph.isSquare_of_mem_frobeniusPow_half`,
  `QuadraticSubspaceGraph.isolated_zero_and_not_connected_graphParam_scale_frobeniusPow`,
  `QuadraticSubspaceGraph.exists_subspace_card_eq_pow_not_connected_graphParam`: nonsquare-scaled
  half-degree subfields have isolated `0` and yield disconnected `graphParam b U` of size
  `(#F) ^ k`.
* `QuadraticSubspaceGraph.nonvacuity_thm_diam_galoisField_three_four`: concrete intended-domain
  witness over `GaloisField 3 4` (`q = 3, n = 4, #V = 27`).
* `QuadraticSubspaceGraph.exists_not_connected_graphParam_galoisField_two_four`: characteristic-$2$
  counterexample over `GaloisField 2 4` (`q = 2, n = 4, #V = 8`).
* `QuadraticSubspaceGraph.cliqueNum_graphParam_bot_counterexample`: counterexample over
  `GaloisField 7 2` showing $\omega(Q_1, \bot) = 3 > 2 = 2 \#\bot$ at $V = \bot$.

## Source correspondence

* `godard-reis.tex` (`arXiv:2605.21866v1`):
  * Section 1 trivial clique bound (`lines 117–118`, $V = \bot$ case for $Q_b$):
    `QuadraticSubspaceGraph.cliqueNum_graphParam_bot_counterexample`.
  * Lemma 2.5 (`lines 233–236`):
    `QuadraticSubspaceGraph.norm_sum_addChar_quadParam_apply_le`.
  * Theorem 1.3(iv) (`line 135`, and Section 4.2 `lines 323–326`):
    `QuadraticSubspaceGraph.cliqueNum_graphParam_le_sqrt_add_two`.
  * Remark 1.4 (`lines 150–153`):
    `QuadraticSubspaceGraph.cliqueNum_graphParam_frobeniusPow_bounds`.
  * Theorem 1.5 (`lines 157–159`, and Section 4.3 `lines 333–341`, together
    with Section 5 `lines 363–368` at `q = 3, n = 4`):
    `QuadraticSubspaceGraph.graphParam_ne_top_of_ne_top`,
    `QuadraticSubspaceGraph.exists_common_neighbor_graphParam_of_not_adj`,
    `QuadraticSubspaceGraph.thm_diam`,
    `QuadraticSubspaceGraph.nonvacuity_thm_diam_galoisField_three_four`.
  * Remark 1.6 (`lines 163–165`):
    `QuadraticSubspaceGraph.isSquare_of_mem_frobeniusPow_half`,
    `QuadraticSubspaceGraph.isolated_zero_and_not_connected_graphParam_scale_frobeniusPow`,
    `QuadraticSubspaceGraph.exists_subspace_card_eq_pow_not_connected_graphParam`.
  * Section 5.1, characteristic-$2$ failure of the $Q_b$ connectivity bound (`line 370`):
    `QuadraticSubspaceGraph.exists_not_connected_graphParam_galoisField_two_four`.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2605_21866

namespace QuadraticSubspaceGraph

/-! ### 1. Square-Root Clique Bound and Frobenius-Subfield Optimality -/

section CliqueBound

/-- Over a finite field $E$, for any nonzero $b \in E$, any nontrivial complex additive character
$\psi$ of $E$, and any finsets $A, B \subseteq E$, the bilinear character sum of
$\psi(Q_b(x, y))$ over $(x, y) \in A \times B$ has norm at most $\sqrt{\# E \cdot \# A \cdot \# B}$.
-/
theorem norm_sum_addChar_quadParam_apply_le {E : Type*} [Field E] [Fintype E]
    {b : E} (hb : b ≠ 0) {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) (A B : Finset E) :
    ‖∑ x ∈ A, ∑ y ∈ B, ψ (quadParam b (x, y))‖ ≤
      Real.sqrt ((Fintype.card E : ℝ) * (A.card : ℝ) * (B.card : ℝ)) := by
  simpa only [quadParam_apply] using norm_sum_addChar_quadParam_le hb hψ A B

/-- For any finite field extension $E / F$, any proper $F$-subspace $V \neq \top$ of $E$, and any
nonzero $b \in E$, the clique number of $\Gamma(Q_b, V)$ satisfies
$\omega(Q_b, V) \le \sqrt{\# E} + 2$. -/
theorem cliqueNum_graphParam_le_sqrt_add_two {F E : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] {V : Submodule F E} (hV : V ≠ ⊤) {b : E} (hb : b ≠ 0) :
    ((graphParam b V).cliqueNum : ℝ) ≤ Real.sqrt (Fintype.card E) + 2 := by
  classical
  set M := (graphParam b V).cliqueNum
  rcases eq_zero_or_pos M with hM0 | hMpos
  · rw [hM0, Nat.cast_zero]
    positivity
  · obtain ⟨S, hS⟩ := (graphParam b V).exists_isNClique_cliqueNum
    have hScard : S.card = M := hS.card_eq
    obtain ⟨ψ, hψ_ne, hψ_V⟩ := exists_nontrivial_addChar_submodule_eq_one_of_ne_top hV
    have hoff_val : ∀ x ∈ S, ∀ y ∈ S.erase x, ψ (quadParam b (x, y)) = 1 := by
      intro x hx y hy
      obtain ⟨hyx, hyS⟩ := Finset.mem_erase.mp hy
      have hadj : (graphParam b V).Adj x y := hS.isClique hx hyS hyx.symm
      rw [quadParam_apply]
      exact hψ_V _ ((graphParam_adj b V x y).mp hadj).2
    have hsplit : (∑ x ∈ S, ∑ y ∈ S, ψ (quadParam b (x, y))) =
        (∑ x ∈ S, ψ (quadParam b (x, x))) + ∑ x ∈ S, ∑ y ∈ S.erase x, ψ (quadParam b (x, y)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact (Finset.add_sum_erase S (fun y ↦ ψ (quadParam b (x, y))) hx).symm
    have hoff_eq : (∑ x ∈ S, ∑ y ∈ S.erase x, ψ (quadParam b (x, y))) =
        ((M : ℂ) * ((M : ℂ) - 1)) := by
      have hinner : ∀ x ∈ S, (∑ y ∈ S.erase x, ψ (quadParam b (x, y))) = ((M - 1 : ℕ) : ℂ) := by
        intro x hx
        rw [Finset.sum_congr rfl (hoff_val x hx), Finset.sum_const,
          Finset.card_erase_of_mem hx, hScard, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, hScard, nsmul_eq_mul,
        Nat.cast_sub hMpos, Nat.cast_one]
    have hdiag_norm : ‖∑ x ∈ S, ψ (quadParam b (x, x))‖ ≤ (M : ℝ) := by
      calc
        ‖∑ x ∈ S, ψ (quadParam b (x, x))‖
          ≤ ∑ x ∈ S, ‖ψ (quadParam b (x, x))‖ := norm_sum_le _ _
        _ = ∑ _x ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun x _ ↦ ψ.norm_apply _
        _ = (M : ℝ) := by rw [Finset.sum_const, hScard, nsmul_eq_mul, mul_one]
    have hM1_nonneg : 0 ≤ (M : ℝ) - 1 := by
      have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
      linarith
    have hoff_norm : ‖∑ x ∈ S, ∑ y ∈ S.erase x, ψ (quadParam b (x, y))‖ =
        (M : ℝ) * ((M : ℝ) - 1) := by
      rw [hoff_eq, norm_mul, Complex.norm_natCast]
      have hsub : ((M : ℂ) - 1) = (((M : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg hM1_nonneg]
    have htri : (M : ℝ) * ((M : ℝ) - 1) ≤
        ‖∑ x ∈ S, ∑ y ∈ S, ψ (quadParam b (x, y))‖ + ‖∑ x ∈ S, ψ (quadParam b (x, x))‖ := by
      rw [← hoff_norm]
      have heq : (∑ x ∈ S, ∑ y ∈ S.erase x, ψ (quadParam b (x, y))) =
          (∑ x ∈ S, ∑ y ∈ S, ψ (quadParam b (x, y))) - ∑ x ∈ S, ψ (quadParam b (x, x)) := by
        linear_combination -hsplit
      rw [heq]
      exact norm_sub_le _ _
    have hgs := norm_sum_addChar_quadParam_apply_le hb hψ_ne S S
    rw [hScard] at hgs
    have hsqrt_eq : Real.sqrt ((Fintype.card E : ℝ) * (M : ℝ) * (M : ℝ)) =
        Real.sqrt (Fintype.card E) * (M : ℝ) := by
      have hmul : (Fintype.card E : ℝ) * (M : ℝ) * (M : ℝ) =
          (Fintype.card E : ℝ) * ((M : ℝ) ^ 2) := by ring
      rw [hmul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    rw [hsqrt_eq] at hgs
    have hineq : (M : ℝ) * ((M : ℝ) - 1) ≤ Real.sqrt (Fintype.card E) * (M : ℝ) + (M : ℝ) :=
      htri.trans (add_le_add hgs hdiag_norm)
    have hM_pos_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
    nlinarith

/-- Sharpness of the uniform clique bound in even-degree extensions: when $[E : F] = 2 k$ with
$k \ge 1$ and $U = \mathrm{frobeniusPow}(F, E, k)$ is the intermediate field of size $(\# F)^k$, for
every nonzero $b \in U$ the subspace $U$ is proper, induces a clique in $\Gamma(Q_b, U)$, and
satisfies $(\# F)^k \le \omega(Q_b, U) \le (\# F)^k + 2$. -/
theorem cliqueNum_graphParam_frobeniusPow_bounds {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] {k : ℕ} (hk : 1 ≤ k) (hfin : Module.finrank F E = 2 * k) {b : E}
    (hb_mem : b ∈ IntermediateField.frobeniusPow F E k) (hb0 : b ≠ 0) :
    let U : Submodule F E := (IntermediateField.frobeniusPow F E k).toSubmodule
    U ≠ ⊤ ∧
      Fintype.card U = (Fintype.card F) ^ k ∧
      (graphParam b U).IsClique (U : Set E) ∧
      ((Fintype.card F) ^ k ≤ (graphParam b U).cliqueNum ∧
        (graphParam b U).cliqueNum ≤ (Fintype.card F) ^ k + 2) := by
  classical
  set L : IntermediateField F E := IntermediateField.frobeniusPow F E k
  set U : Submodule F E := L.toSubmodule
  have hdvd : k ∣ Module.finrank F E := ⟨2, by omega⟩
  have hfinU : Module.finrank F U = k :=
    IntermediateField.finrank_frobeniusPow_of_dvd (K := F) (L := E) hdvd
  have hU_ne_top : U ≠ ⊤ := by
    intro htop
    have htop_rk : Module.finrank F U = Module.finrank F E := by
      rw [htop, finrank_top]
    omega
  have hcardU : Fintype.card U = (Fintype.card F) ^ k := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card L = (Fintype.card F) ^ k
    rw [IntermediateField.natCard_frobeniusPow_of_dvd hdvd, Nat.card_eq_fintype_card]
  have hclique : (graphParam b U).IsClique (U : Set E) := by
    intro x hx y hy hxy
    rw [graphParam_adj]
    refine ⟨hxy, ?_⟩
    change x ^ 2 + b * x * y + y ^ 2 ∈ L
    have hx2 : x ^ 2 ∈ L := by rw [sq]; exact L.mul_mem hx hx
    have hy2 : y ^ 2 ∈ L := by rw [sq]; exact L.mul_mem hy hy
    exact L.add_mem (L.add_mem hx2 (L.mul_mem (L.mul_mem hb_mem hx) hy)) hy2
  have hlow : (Fintype.card F) ^ k ≤ (graphParam b U).cliqueNum := by
    let S : Finset E := (U : Set E).toFinset
    have hS_clique : (graphParam b U).IsClique (S : Set E) := by
      simpa [S] using hclique
    have hS_card : S.card = (Fintype.card F) ^ k := by
      rw [Set.toFinset_card]
      exact (congrArg (@Fintype.card U) (Subsingleton.elim _ _)).trans hcardU
    rw [← hS_card]
    exact hS_clique.card_le_cliqueNum
  have hupp : (graphParam b U).cliqueNum ≤ (Fintype.card F) ^ k + 2 := by
    have hreal := cliqueNum_graphParam_le_sqrt_add_two hU_ne_top hb0
    have hcardE : Fintype.card E = ((Fintype.card F) ^ k) ^ 2 := by
      rw [Module.card_eq_pow_finrank (K := F) (V := E), hfin, mul_comm, pow_mul]
    have hsqrtE : Real.sqrt (Fintype.card E) = (((Fintype.card F) ^ k : ℕ) : ℝ) := by
      rw [hcardE, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
    rw [hsqrtE] at hreal
    exact_mod_cast hreal
  exact ⟨hU_ne_top, hcardU, hclique, hlow, hupp⟩

end CliqueBound

/-! ### 2. Diameter-Two Connectivity Theorem (`ringChar E ≠ 2`) -/

section DiameterTwo

/-- In odd characteristic (`ringChar E ≠ 2`), for every proper $F$-subspace $V \neq \top$ of a
field extension $E / F$ and every $b \in E$, the graph $\Gamma(Q_b, V)$ is not the complete graph
$\top$. -/
theorem graphParam_ne_top_of_ne_top {F E : Type*} [Field F] [Field E] [Algebra F E]
    (hchar : ringChar E ≠ 2) {V : Submodule F E} (hV : V ≠ ⊤) (b : E) :
    graphParam b V ≠ ⊤ := by
  intro htop
  have hsq_mem : ∀ z : E, z ^ 2 ∈ V := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · rw [zero_pow two_ne_zero]
      exact V.zero_mem
    · have hadj : (graphParam b V).Adj 0 z := by
        rw [htop]
        simp [hz.symm]
      have hmem := ((graphParam_adj b V 0 z).mp hadj).2
      simpa using hmem
  have hcharF : ringChar F ≠ 2 := by
    rwa [Algebra.ringChar_eq F E]
  have h2F : (2 : F) ≠ 0 := Ring.two_ne_zero hcharF
  have h4F : (4 : F) ≠ 0 := by
    have h22 : (4 : F) = 2 * 2 := by norm_num
    rw [h22]
    exact mul_ne_zero h2F h2F
  apply hV
  rw [Submodule.eq_top_iff']
  intro w
  have h4w : (4 : E) * w ∈ V := by
    have hdiff : (4 : E) * w = (w + 1) ^ 2 - (w - 1) ^ 2 := by ring
    rw [hdiff]
    exact V.sub_mem (hsq_mem (w + 1)) (hsq_mem (w - 1))
  have h4w_smul : (4 : F) • w ∈ V := by
    rw [Algebra.smul_def, map_ofNat]
    exact h4w
  simpa [inv_smul_smul₀ h4F] using V.smul_mem (4 : F)⁻¹ h4w_smul

private lemma card_traceDualSubmodule_sq_le_sqrt_of_rpow_le {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {V : Submodule F E}
    (hcard : (Fintype.card F : ℝ) ^ (3 * (Module.finrank F E : ℝ) / 4) ≤ (Fintype.card V : ℝ)) :
    ((Fintype.card (traceDualSubmodule V) : ℝ) ^ 2) ≤ Real.sqrt (Fintype.card E) := by
  let W := traceDualSubmodule V
  set q : ℝ := (Fintype.card F : ℝ)
  set n : ℝ := (Module.finrank F E : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hcardE_eq : (Fintype.card E : ℝ) = q ^ n := by
    rw [Module.card_eq_pow_finrank (K := F) (V := E), Nat.cast_pow, Real.rpow_natCast]
  have hVW : (Fintype.card V : ℝ) * (Fintype.card W : ℝ) = q ^ n := by
    rw [← hcardE_eq]
    exact_mod_cast card_mul_card_traceDualSubmodule V
  have hW_pos : 0 < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hW_le : (Fintype.card W : ℝ) ≤ q ^ (n / 4) := by
    have hmul : q ^ (3 * n / 4) * (Fintype.card W : ℝ) ≤ q ^ (3 * n / 4) * q ^ (n / 4) := by
      calc
        q ^ (3 * n / 4) * (Fintype.card W : ℝ)
          ≤ (Fintype.card V : ℝ) * (Fintype.card W : ℝ) :=
            mul_le_mul_of_nonneg_right hcard hW_pos.le
        _ = q ^ n := hVW
        _ = q ^ (3 * n / 4 + n / 4) := by congr 1; ring
        _ = q ^ (3 * n / 4) * q ^ (n / 4) := Real.rpow_add hq_pos _ _
    exact le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos hq_pos _)
  have hsqrtE_eq : Real.sqrt (Fintype.card E) = q ^ (n / 2) := by
    have hqn2 : q ^ n = (q ^ (n / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
      congr 1
      ring
    rw [hcardE_eq, hqn2, Real.sqrt_sq (Real.rpow_nonneg hq_pos.le _)]
  calc
    (Fintype.card W : ℝ) ^ 2
      ≤ (q ^ (n / 4)) ^ 2 := pow_le_pow_left₀ hW_pos.le hW_le 2
    _ = q ^ (n / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
          congr 1
          ring
    _ = Real.sqrt (Fintype.card E) := hsqrtE_eq.symm

/-- Character-sum common-neighbor theorem for $\Gamma(Q_b, V)$: over a finite field extension
$E / F$ of odd characteristic, if $(\# F)^{3 [E : F] / 4} \le \# V$ and $b \neq 0$, then every pair
of distinct non-adjacent vertices $x \neq y$ in $\Gamma(Q_b, V)$ has a common neighbor $z \in E$. -/
theorem exists_common_neighbor_graphParam_of_not_adj {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (hchar : ringChar E ≠ 2) {V : Submodule F E}
    (hcard : (Fintype.card F : ℝ) ^ (3 * (Module.finrank F E : ℝ) / 4) ≤ (Fintype.card V : ℝ))
    {b : E} (hb : b ≠ 0) {x y : E} (hxy : x ≠ y) (hnadj : ¬ (graphParam b V).Adj x y) :
    ∃ z : E, (graphParam b V).Adj x z ∧ (graphParam b V).Adj z y := by
  classical
  have hQxy : quadParam b (x, y) ∉ V := fun hmem ↦
    hnadj ((graphParam_adj b V x y).mpr ⟨hxy, by simpa only [quadParam_apply] using hmem⟩)
  have hQyx : quadParam b (y, x) ∉ V := by
    have hsymm : quadParam b (y, x) = quadParam b (x, y) := by
      simp only [quadParam_apply]; ring
    rwa [hsymm]
  by_contra hno
  have hdisj : ∀ z : E, ¬ (quadParam b (x, z) ∈ V ∧ quadParam b (y, z) ∈ V) := by
    intro z ⟨hxz, hyz⟩
    rcases eq_or_ne z x with rfl | hzx
    · exact hQyx hyz
    · rcases eq_or_ne z y with rfl | hzy
      · exact hQxy hxz
      · refine hno ⟨z, ?_, ?_⟩
        · exact (graphParam_adj b V x z).mpr ⟨hzx.symm, by simpa only [quadParam_apply] using hxz⟩
        · exact ((graphParam_adj b V y z).mpr
            ⟨hzy.symm, by simpa only [quadParam_apply] using hyz⟩).symm
  set p := ringChar E
  have hp_prime : Fact p.Prime := ⟨CharP.char_is_prime E p⟩
  let _ : CharP E p := ringChar.charP E
  set ψ₁ : AddChar E ℂ := FiniteField.traceAddChar p E
  have hψ₁_ne : ψ₁ ≠ 1 := FiniteField.traceAddChar_ne_one p E
  let W := traceDualSubmodule V
  let f : E → E → Polynomial E := fun u v ↦
    Polynomial.C (u + v) * Polynomial.X ^ 2 +
      Polynomial.C (b * (u * x + v * y)) * Polynomial.X +
      Polynomial.C (u * x ^ 2 + v * y ^ 2)
  let σ : E → E → ℂ := fun u v ↦ ∑ z : E, ψ₁ ((f u v).eval z)
  have hf_eval : ∀ u v z : E,
      (f u v).eval z = u * quadParam b (x, z) + v * quadParam b (y, z) := by
    intro u v z
    simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, quadParam_apply]
    ring
  have hprod_zero : ∀ z : E,
      (∑ u : W, ψ₁.mulShift u.1 (quadParam b (x, z))) *
        (∑ v : W, ψ₁.mulShift v.1 (quadParam b (y, z))) = 0 := by
    intro z
    rw [sum_traceAddChar_traceDualSubmodule p V (quadParam b (x, z)),
      sum_traceAddChar_traceDualSubmodule p V (quadParam b (y, z))]
    by_cases hxz : quadParam b (x, z) ∈ V
    · have hyz : quadParam b (y, z) ∉ V := fun hyz ↦ hdisj z ⟨hxz, hyz⟩
      rw [ite_eq_left hxz, ite_eq_right hyz, mul_zero]
    · rw [ite_eq_right hxz, zero_mul]
  have hΔ_zero : ∑ p : W × W, σ p.1.1 p.2.1 = 0 := by
    calc
      ∑ p : W × W, σ p.1.1 p.2.1
        = ∑ u : W, ∑ v : W, ∑ z : E, ψ₁ ((f u.1 v.1).eval z) := Fintype.sum_prod_type _
      _ = ∑ u : W, ∑ z : E, ∑ v : W, ψ₁ ((f u.1 v.1).eval z) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ z : E, ∑ u : W, ∑ v : W,
            ψ₁.mulShift u.1 (quadParam b (x, z)) * ψ₁.mulShift v.1 (quadParam b (y, z)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [hf_eval, ψ₁.map_add_eq_mul, AddChar.mulShift_apply, AddChar.mulShift_apply]
      _ = ∑ z : E, (∑ u : W, ψ₁.mulShift u.1 (quadParam b (x, z))) *
            (∑ v : W, ψ₁.mulShift v.1 (quadParam b (y, z))) := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
      _ = 0 := by simp_rw [hprod_zero, Finset.sum_const_zero]
  have hσ00 : σ 0 0 = (Fintype.card E : ℂ) := by
    simp [σ, f]
  have hcop2 : Nat.Coprime 2 (Fintype.card E) := by
    have hoddE : Odd (Fintype.card E) :=
      Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hchar)
    have hndvd : ¬ 2 ∣ Fintype.card E := fun hd ↦
      (Nat.not_even_iff_odd.mpr hoddE) (even_iff_two_dvd.mpr hd)
    exact Nat.prime_two.coprime_iff_not_dvd.mpr hndvd
  have hσ_bound : ∀ p : W × W, p ≠ (0, 0) → ‖σ p.1.1 p.2.1‖ ≤ Real.sqrt (Fintype.card E) := by
    rintro ⟨u, v⟩ hp0
    dsimp only [σ]
    by_cases huv : u.1 + v.1 = 0
    · have hu0 : u.1 ≠ 0 := by
        intro hu0
        have hv0 : v.1 = 0 := by linear_combination huv - hu0
        exact hp0 (Prod.ext (Subtype.ext hu0) (Subtype.ext hv0))
      have hv_eq : v.1 = -u.1 := by linear_combination huv
      have huxvy : u.1 * x + v.1 * y ≠ 0 := by
        have hlin : u.1 * x + v.1 * y = u.1 * (x - y) := by rw [hv_eq]; ring
        rw [hlin]
        exact mul_ne_zero hu0 (sub_ne_zero.mpr hxy)
      have hf_lin : f u.1 v.1 =
          Polynomial.C (b * (u.1 * x + v.1 * y)) * Polynomial.X +
            Polynomial.C (u.1 * x ^ 2 + v.1 * y ^ 2) := by
        dsimp only [f]
        rw [huv, Polynomial.C_0, zero_mul, zero_add]
      have hdeg1 : (f u.1 v.1).natDegree = 1 := by
        rw [hf_lin]
        compute_degree!
      have hweil := norm_sum_addChar_eval_le (f := f u.1 v.1) (by omega)
        (hdeg1 ▸ Nat.coprime_one_left _) hψ₁_ne
      rw [hdeg1, Nat.cast_one, sub_self, zero_mul] at hweil
      exact hweil.trans (Real.sqrt_nonneg _)
    · have hdeg2 : (f u.1 v.1).natDegree = 2 := by
        dsimp only [f]
        compute_degree!
      have hweil := norm_sum_addChar_eval_le (f := f u.1 v.1) (by omega) (hdeg2 ▸ hcop2) hψ₁_ne
      rw [hdeg2] at hweil
      norm_num at hweil
      exact hweil
  have hsplit_W : σ 0 0 + ∑ p ∈ (Finset.univ : Finset (W × W)).erase (0, 0), σ p.1.1 p.2.1 = 0 := by
    have h := Finset.add_sum_erase (Finset.univ : Finset (W × W))
      (fun p : W × W ↦ σ p.1.1 p.2.1) (Finset.mem_univ (0, 0))
    simpa only [Prod.fst_zero, Prod.snd_zero, Submodule.coe_zero, hΔ_zero] using h
  have hcardE_le : (Fintype.card E : ℝ) ≤
      (((Fintype.card W ^ 2 - 1 : ℕ) : ℝ)) * Real.sqrt (Fintype.card E) := by
    have hneg_eq : σ 0 0 = -∑ p ∈ (Finset.univ : Finset (W × W)).erase (0, 0), σ p.1.1 p.2.1 :=
      eq_neg_of_add_eq_zero_left hsplit_W
    have hnorm0 : ‖σ 0 0‖ = (Fintype.card E : ℝ) := by
      rw [hσ00, Complex.norm_natCast]
    calc
      (Fintype.card E : ℝ)
        = ‖-∑ p ∈ (Finset.univ : Finset (W × W)).erase (0, 0), σ p.1.1 p.2.1‖ := by
            rw [← hnorm0, hneg_eq]
      _ = ‖∑ p ∈ (Finset.univ : Finset (W × W)).erase (0, 0), σ p.1.1 p.2.1‖ := norm_neg _
      _ ≤ ∑ p ∈ (Finset.univ : Finset (W × W)).erase (0, 0), ‖σ p.1.1 p.2.1‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (W × W)).erase (0, 0), Real.sqrt (Fintype.card E) :=
            Finset.sum_le_sum fun p hp ↦ hσ_bound p (Finset.mem_erase.mp hp).1
      _ = (((Fintype.card W ^ 2 - 1 : ℕ) : ℝ)) * Real.sqrt (Fintype.card E) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_prod, ← sq, nsmul_eq_mul]
  have hW2_le : ((Fintype.card W : ℝ) ^ 2) ≤ Real.sqrt (Fintype.card E) :=
    card_traceDualSubmodule_sq_le_sqrt_of_rpow_le hcard
  have hW_ge_one : 1 ≤ Fintype.card W ^ 2 := Nat.one_le_pow 2 _ Fintype.card_pos
  have hsub_cast : (((Fintype.card W ^ 2 - 1 : ℕ) : ℝ)) = (Fintype.card W : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub hW_ge_one, Nat.cast_pow, Nat.cast_one]
  rw [hsub_cast] at hcardE_le
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card E) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hsq_sqrt : Real.sqrt (Fintype.card E) * Real.sqrt (Fintype.card E) = (Fintype.card E : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  nlinarith

/-- **Diameter-two connectivity theorem for $\Gamma(Q_b, V)$**: over a finite field extension
$E / F$ of odd characteristic (`ringChar E ≠ 2`), every proper $F$-subspace $V \subsetneq E$ with
$(\# F)^{3 [E : F] / 4} \le \# V$ and every nonzero $b \in E$ yields a connected graph
$\Gamma(Q_b, V)$ of extended diameter $2$ and diameter $2$. -/
theorem thm_diam {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (hchar : ringChar E ≠ 2) {V : Submodule F E} (hV : V ≠ ⊤)
    (hcard : (Fintype.card F : ℝ) ^ (3 * (Module.finrank F E : ℝ) / 4) ≤ (Fintype.card V : ℝ))
    {b : E} (hb : b ≠ 0) :
    (graphParam b V).Connected ∧ (graphParam b V).ediam = 2 ∧ (graphParam b V).diam = 2 := by
  classical
  set G := graphParam b V
  have hed2 : ∀ x y : E, G.edist x y ≤ 2 := by
    intro x y
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · by_cases hadj : G.Adj x y
      · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
        decide
      · obtain ⟨z, hxz, hzy⟩ :=
          exists_common_neighbor_graphParam_of_not_adj hchar hcard hb hxy hadj
        calc
          G.edist x y ≤ G.edist x z + G.edist z y := G.edist_triangle
          _ = 1 + 1 := by
                rw [SimpleGraph.edist_eq_one_iff_adj.mpr hxz,
                  SimpleGraph.edist_eq_one_iff_adj.mpr hzy]
          _ = 2 := rfl
  have hediam_le : G.ediam ≤ 2 := SimpleGraph.ediam_le_of_edist_le hed2
  have hediam_ne_top : G.ediam ≠ ⊤ := ne_top_of_le_ne_top (by decide) hediam_le
  have hconn : G.Connected := G.connected_of_ediam_ne_top hediam_ne_top
  have hediam_ne_zero : G.ediam ≠ 0 := SimpleGraph.ediam_ne_zero
  have hediam_ne_one : G.ediam ≠ 1 := by
    rw [ne_eq, SimpleGraph.ediam_eq_one]
    exact graphParam_ne_top_of_ne_top hchar hV b
  have hediam_eq : G.ediam = 2 := by
    have hnat : G.ediam = (G.diam : ℕ∞) :=
      (SimpleGraph.natCast_diam_eq_ediam_iff.mpr hediam_ne_top).symm
    have hle_nat : G.diam ≤ 2 := by
      have : (G.diam : ℕ∞) ≤ 2 := hnat ▸ hediam_le
      exact_mod_cast this
    have hne0 : G.diam ≠ 0 := fun h0 ↦ hediam_ne_zero (by rw [hnat, h0, Nat.cast_zero])
    have hne1 : G.diam ≠ 1 := fun h1 ↦ hediam_ne_one (by rw [hnat, h1, Nat.cast_one])
    have hdiam2 : G.diam = 2 := by omega
    rw [hnat, hdiam2, Nat.cast_ofNat]
  have hdiam_eq : G.diam = 2 := by
    rw [SimpleGraph.diam, hediam_eq]
    rfl
  exact ⟨hconn, hediam_eq, hdiam_eq⟩

end DiameterTwo

/-! ### 3. Disconnectedness at Half Dimension (`[E : F] = 2 * k`) -/

section HalfDimensionDisconnected

/-- In an even-degree extension $E / F$ of finite fields ($[E : F] = 2 k$) of odd characteristic,
every element of the half-degree Frobenius-fixed intermediate field
$\mathrm{frobeniusPow}(F, E, k)$ is a square in $E$. -/
theorem isSquare_of_mem_frobeniusPow_half {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] (hchar : ringChar E ≠ 2) {k : ℕ} (hfin : Module.finrank F E = 2 * k)
    {u : E} (hu : u ∈ IntermediateField.frobeniusPow F E k) :
    IsSquare u := by
  rcases eq_or_ne u 0 with rfl | hu0
  · exact IsSquare.zero
  · by_contra hns
    let _ := Fintype.ofFinite F
    let _ := Fintype.ofFinite E
    set q := Nat.card F
    have hpow_qk : u ^ (q ^ k) = u := IntermediateField.mem_frobeniusPow.mp hu
    have hu_sub : u ^ (q ^ k - 1) = 1 := by
      have hqk_pos : 1 ≤ q ^ k := Nat.one_le_pow k q Nat.card_pos
      apply mul_right_cancel₀ hu0
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel hqk_pos, hpow_qk]
    have hcardE : Nat.card E = (q ^ k) ^ 2 := by
      rw [Module.natCard_eq_pow_finrank (K := F) (V := E), hfin, mul_comm, pow_mul]
    have hoddE : Odd (Nat.card E) := by
      rw [Nat.card_eq_fintype_card]
      exact Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hchar)
    have hodd_qk : Odd (q ^ k) := by
      by_contra hev
      rw [Nat.not_odd_iff_even] at hev
      exact (Nat.not_even_iff_odd.mpr (hcardE ▸ hoddE)) (hev.pow_of_ne_zero two_ne_zero)
    obtain ⟨m, hm⟩ := hodd_qk
    have hdiv : Nat.card E / 2 = (q ^ k - 1) * (m + 1) := by
      have h2_div : 2 * (Nat.card E / 2) = Nat.card E - 1 := by
        rcases hoddE with ⟨r, hr⟩
        omega
      have h1_le_qk : 1 ≤ q ^ k := by omega
      have hmul2 : 2 * (Nat.card E / 2) = 2 * ((q ^ k - 1) * (m + 1)) := by
        have hsq : (2 * m + 1) ^ 2 = 4 * m ^ 2 + 4 * m + 1 := by ring
        have hrhs : 2 * ((2 * m + 1 - 1) * (m + 1)) = 4 * m ^ 2 + 4 * m := by
          have hsub : 2 * m + 1 - 1 = 2 * m := by omega
          rw [hsub]
          ring
        rw [h2_div, hcardE, hm, hsq, hrhs]
        omega
      omega
    have hone : u ^ (Nat.card E / 2) = 1 := by
      rw [hdiv, pow_mul, hu_sub, one_pow]
    have hneg : u ^ (Nat.card E / 2) = -1 :=
      TauCeti.FiniteField.pow_card_div_two_eq_neg_one hns
    exact Ring.neg_one_ne_one_of_char_ne_two hchar (hneg.symm.trans hone)

/-- In odd characteristic with $[E : F] = 2 k$ ($k \ge 1$), scaling the intermediate field
$\mathrm{frobeniusPow}(F, E, k)$ by any nonsquare $\alpha \in E$ produces a nontrivial proper
$F$-subspace $U$ of cardinality $(\# F)^k$ such that for every $b \in E$, the vertex $0$ has no
neighbors in $\Gamma(Q_b, U)$ and $\Gamma(Q_b, U)$ is disconnected. -/
theorem isolated_zero_and_not_connected_graphParam_scale_frobeniusPow {F E : Type*} [Field F]
    [Fintype F] [Field E] [Fintype E] [Algebra F E] (hchar : ringChar E ≠ 2) {k : ℕ}
    (hk : 1 ≤ k) (hfin : Module.finrank F E = 2 * k) {α : E} (hα : ¬ IsSquare α) :
    let U : Submodule F E := scaleSubmodule α (IntermediateField.frobeniusPow F E k).toSubmodule
    U ≠ ⊤ ∧
      U ≠ ⊥ ∧
      Fintype.card U = (Fintype.card F) ^ k ∧
      ∀ b : E, (∀ z : E, ¬ (graphParam b U).Adj 0 z) ∧ ¬ (graphParam b U).Connected := by
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact hα IsSquare.zero
  set L : IntermediateField F E := IntermediateField.frobeniusPow F E k
  set U : Submodule F E := scaleSubmodule α L.toSubmodule
  have hdvd : k ∣ Module.finrank F E := ⟨2, by omega⟩
  have hfinL : Module.finrank F L.toSubmodule = k :=
    IntermediateField.finrank_frobeniusPow_of_dvd (K := F) (L := E) hdvd
  have hfinU : Module.finrank F U = k := by
    rw [finrank_scaleSubmodule hα0, hfinL]
  have hU_ne_top : U ≠ ⊤ := by
    intro htop
    have hrk : Module.finrank F U = Module.finrank F E := by rw [htop, finrank_top]
    omega
  have hU_ne_bot : U ≠ ⊥ := by
    intro hbot
    have hrk : Module.finrank F U = 0 := by rw [hbot, finrank_bot]
    omega
  have hcardU : Fintype.card U = (Fintype.card F) ^ k := by
    rw [← Nat.card_eq_fintype_card, natCard_scaleSubmodule hα0]
    change Nat.card L = (Fintype.card F) ^ k
    rw [IntermediateField.natCard_frobeniusPow_of_dvd hdvd, Nat.card_eq_fintype_card]
  refine ⟨hU_ne_top, hU_ne_bot, hcardU, fun b ↦ ?_⟩
  have hiso : ∀ z : E, ¬ (graphParam b U).Adj 0 z := by
    intro z hadj
    obtain ⟨h0z, hmem⟩ := (graphParam_adj b U 0 z).mp hadj
    have hz_ne : z ≠ 0 := h0z.symm
    have hz2_mem : z ^ 2 ∈ U := by simpa using hmem
    rw [mem_scaleSubmodule_iff hα0] at hz2_mem
    have hsq_inv : IsSquare (α⁻¹ * z ^ 2) :=
      isSquare_of_mem_frobeniusPow_half hchar hfin hz2_mem
    have hinv_ne : α⁻¹ * z ^ 2 ≠ 0 := mul_ne_zero (inv_ne_zero hα0) (pow_ne_zero 2 hz_ne)
    rcases hsq_inv with ⟨w, hw⟩
    have hw_ne : w ≠ 0 := by
      rintro rfl
      exact hinv_ne (by simpa using hw)
    have hα_eq : α = (z * w⁻¹) * (z * w⁻¹) := by
      have hw2 : w * w ≠ 0 := mul_ne_zero hw_ne hw_ne
      apply mul_right_cancel₀ hw2
      calc
        α * (w * w) = α * (α⁻¹ * z ^ 2) := by rw [hw]
        _ = (α * α⁻¹) * z ^ 2 := by ring
        _ = z ^ 2 := by rw [mul_inv_cancel₀ hα0, one_mul]
        _ = z * z * (w * w⁻¹) * (w * w⁻¹) := by
              rw [mul_inv_cancel₀ hw_ne, mul_one, mul_one, sq]
        _ = (z * w⁻¹) * (z * w⁻¹) * (w * w) := by ring
    exact hα ⟨z * w⁻¹, hα_eq⟩
  have hnconn : ¬ (graphParam b U).Connected := by
    intro hconn
    obtain ⟨p⟩ := hconn 0 1
    have hnot : ∀ u v : E, (graphParam b U).Walk u v → u = 0 → v ≠ 0 → False := by
      intro u v w hu hv
      cases w with
      | nil => exact hv hu
      | @cons _ w' _ hadj _ => exact hiso w' (hu ▸ hadj)
    exact hnot 0 1 p rfl one_ne_zero
  exact ⟨hiso, hnconn⟩

/-- Existential form of the half-dimension disconnectedness construction: in odd characteristic with
$[E : F] = 2 k$ ($k \ge 1$), there exists a nontrivial proper $F$-subspace $U \subsetneq E$ of
cardinality $(\# F)^k$ such that for every $b \in E$, the vertex $0$ is isolated in
$\Gamma(Q_b, U)$ and $\Gamma(Q_b, U)$ is disconnected. -/
theorem exists_subspace_card_eq_pow_not_connected_graphParam {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] (hchar : ringChar E ≠ 2) {k : ℕ} (hk : 1 ≤ k)
    (hfin : Module.finrank F E = 2 * k) :
    ∃ U : Submodule F E,
      U ≠ ⊤ ∧
      U ≠ ⊥ ∧
      Fintype.card U = (Fintype.card F) ^ k ∧
      ∀ b : E, (∀ z : E, ¬ (graphParam b U).Adj 0 z) ∧ ¬ (graphParam b U).Connected := by
  obtain ⟨α, hα⟩ := FiniteField.exists_nonsquare hchar
  exact ⟨scaleSubmodule α (IntermediateField.frobeniusPow F E k).toSubmodule,
    isolated_zero_and_not_connected_graphParam_scale_frobeniusPow hchar hk hfin hα⟩

end HalfDimensionDisconnected

/-! ### 4. Concrete Intended-Domain and Even-Characteristic Sharpness Witnesses -/

section ConcreteWitnesses

/-- Scoped `Fintype` structure on `GaloisField p n` for finite-field cardinality statements. -/
noncomputable scoped instance instFintypeGaloisField (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Fintype (GaloisField p n) :=
  Fintype.ofFinite (GaloisField p n)

/-- Concrete intended-domain witness over $F = \mathbb{F}_3$ and $E = \mathbb{F}_{3^4}$
($q = 3, n = 4$): the trace-zero hyperplane $V = \ker(\mathrm{Tr}_{\mathbb{F}_{3^4}/\mathbb{F}_3})$
is a nontrivial proper $\mathbb{F}_3$-subspace of cardinality $27 = 3^{3 \cdot 4 / 4}$, and
$\Gamma(Q_1, V)$ is connected with extended diameter $2$ and diameter $2$. -/
theorem nonvacuity_thm_diam_galoisField_three_four :
    let V : Submodule (ZMod 3) (GaloisField 3 4) :=
      LinearMap.ker (Algebra.trace (ZMod 3) (GaloisField 3 4))
    V ≠ ⊤ ∧
      V ≠ ⊥ ∧
      Fintype.card V = 27 ∧
      (3 : ℝ) ^ (3 * (4 : ℝ) / 4) ≤ (Fintype.card V : ℝ) ∧
      ((graphParam (1 : GaloisField 3 4) V).Connected ∧
        (graphParam (1 : GaloisField 3 4) V).ediam = 2 ∧
        (graphParam (1 : GaloisField 3 4) V).diam = 2) := by
  set V : Submodule (ZMod 3) (GaloisField 3 4) :=
    LinearMap.ker (Algebra.trace (ZMod 3) (GaloisField 3 4))
  have hfinE : Module.finrank (ZMod 3) (GaloisField 3 4) = 4 :=
    GaloisField.finrank 3 (by decide)
  have hfinV : Module.finrank (ZMod 3) V = 3 := by
    rw [FiniteField.finrank_ker_trace, hfinE]
  have hV_ne_top : V ≠ ⊤ := by
    intro htop
    have hrk : Module.finrank (ZMod 3) V = Module.finrank (ZMod 3) (GaloisField 3 4) := by
      rw [htop, finrank_top]
    omega
  have hV_ne_bot : V ≠ ⊥ := by
    intro hbot
    have hrk : Module.finrank (ZMod 3) V = 0 := by rw [hbot, finrank_bot]
    omega
  have hcardV : Fintype.card V = 27 := by
    rw [← Nat.card_eq_fintype_card, FiniteField.natCard_ker_trace, hfinE, Nat.card_zmod]
    norm_num
  have hthresh : (3 : ℝ) ^ (3 * (4 : ℝ) / 4) ≤ (Fintype.card V : ℝ) := by
    rw [hcardV]
    norm_num
  have hchar : ringChar (GaloisField 3 4) ≠ 2 := by
    rw [ringChar.eq (GaloisField 3 4) 3]
    decide
  have hcard_thm : (Fintype.card (ZMod 3) : ℝ) ^
      (3 * (Module.finrank (ZMod 3) (GaloisField 3 4) : ℝ) / 4) ≤ (Fintype.card V : ℝ) := by
    rw [ZMod.card 3, hfinE]
    simpa using hthresh
  have hdiam := thm_diam hchar hV_ne_top hcard_thm
    (one_ne_zero : (1 : GaloisField 3 4) ≠ 0)
  exact ⟨hV_ne_top, hV_ne_bot, hcardV, hthresh, hdiam⟩

/-- Even-characteristic failure of the $3 n / 4$ diameter-two theorem over $F = \mathbb{F}_2$ and
$E = \mathbb{F}_{2^4}$ ($q = 2, n = 4$): the trace-zero hyperplane
$V = \ker(\mathrm{Tr}_{\mathbb{F}_{2^4}/\mathbb{F}_2})$ is a proper $\mathbb{F}_2$-subspace of
cardinality $8 = 2^{3 \cdot 4 / 4}$, yet there exists $b \in \mathbb{F}_{2^4}^\times$ for which
$b^{-1}$ is isolated in $\Gamma(Q_b, V)$, so $\Gamma(Q_b, V)$ is disconnected with
$\mathrm{ediam} = \top$. -/
theorem exists_not_connected_graphParam_galoisField_two_four :
    let V : Submodule (ZMod 2) (GaloisField 2 4) :=
      LinearMap.ker (Algebra.trace (ZMod 2) (GaloisField 2 4))
    V ≠ ⊤ ∧
      Fintype.card V = 8 ∧
      (2 : ℝ) ^ (3 * (4 : ℝ) / 4) ≤ (Fintype.card V : ℝ) ∧
      ∃ b : GaloisField 2 4,
        b ≠ 0 ∧
        (∀ z : GaloisField 2 4, ¬ (graphParam b V).Adj b⁻¹ z) ∧
        ¬ (graphParam b V).Connected ∧
        (graphParam b V).ediam = ⊤ := by
  set V : Submodule (ZMod 2) (GaloisField 2 4) :=
    LinearMap.ker (Algebra.trace (ZMod 2) (GaloisField 2 4))
  have hfinE : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 :=
    GaloisField.finrank 2 (by decide)
  have hfinV : Module.finrank (ZMod 2) V = 3 := by
    rw [FiniteField.finrank_ker_trace, hfinE]
  have hV_ne_top : V ≠ ⊤ := by
    intro htop
    have hrk : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) (GaloisField 2 4) := by
      rw [htop, finrank_top]
    omega
  have hcardV : Fintype.card V = 8 := by
    rw [← Nat.card_eq_fintype_card, FiniteField.natCard_ker_trace, hfinE, Nat.card_zmod]
    norm_num
  have hthresh : (2 : ℝ) ^ (3 * (4 : ℝ) / 4) ≤ (Fintype.card V : ℝ) := by
    rw [hcardV]
    norm_num
  obtain ⟨u, hu_tr⟩ :=
    FiniteField.trace_surjective (K := ZMod 2) (L := GaloisField 2 4) (1 : ZMod 2)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [map_zero] at hu_tr
    exact zero_ne_one hu_tr
  set b : GaloisField 2 4 := u⁻¹
  have hb0 : b ≠ 0 := inv_ne_zero hu0
  have hbinv : b⁻¹ = u := inv_inv u
  have htr_sq_sub : ∀ w : GaloisField 2 4,
      Algebra.trace (ZMod 2) (GaloisField 2 4) (w ^ 2 - w) = 0 := by
    intro w
    rw [FiniteField.trace_eq_zero_iff_exists_pow_natCard_sub, Nat.card_zmod]
    exact ⟨w, rfl⟩
  have hiso : ∀ z : GaloisField 2 4, ¬ (graphParam b V).Adj b⁻¹ z := by
    intro z hadj
    have hmem := ((graphParam_adj b V b⁻¹ z).mp hadj).2
    have htr0 : Algebra.trace (ZMod 2) (GaloisField 2 4)
        ((b⁻¹) ^ 2 + b * b⁻¹ * z + z ^ 2) = 0 := LinearMap.mem_ker.mp hmem
    have hexpr : (b⁻¹) ^ 2 + b * b⁻¹ * z + z ^ 2 = (u ^ 2 - u) + u + (z ^ 2 - z) := by
      rw [mul_inv_cancel₀ hb0, one_mul, hbinv]
      have h20 : (2 : GaloisField 2 4) = 0 := CharTwo.two_eq_zero
      calc
        u ^ 2 + z + z ^ 2 = (u ^ 2 - u) + u + (z ^ 2 - z) + (2 : GaloisField 2 4) * z := by ring
        _ = (u ^ 2 - u) + u + (z ^ 2 - z) := by rw [h20, zero_mul, add_zero]
    rw [hexpr, map_add, map_add, htr_sq_sub u, htr_sq_sub z, hu_tr, zero_add, add_zero] at htr0
    exact one_ne_zero htr0
  have hnconn : ¬ (graphParam b V).Connected := by
    intro hconn
    have hne : b⁻¹ ≠ 0 := inv_ne_zero hb0
    obtain ⟨p⟩ := hconn b⁻¹ 0
    have hnot : ∀ x y : GaloisField 2 4,
        (graphParam b V).Walk x y → x = b⁻¹ → x ≠ y → False := by
      intro x y w hx hxy
      cases w with
      | nil => exact hxy rfl
      | @cons _ w' _ hadj _ => exact hiso w' (hx ▸ hadj)
    exact hnot b⁻¹ 0 p rfl hne
  have hediam_top : (graphParam b V).ediam = ⊤ :=
    SimpleGraph.ediam_eq_top_of_not_connected hnconn
  exact ⟨hV_ne_top, hcardV, hthresh, b, hb0, hiso, hnconn, hediam_top⟩

/-- Sharpness and necessity of $V \neq \bot$ in `cliqueNum_graphParam_le_two_mul_card`: over
$F = \mathbb{Z}/7\mathbb{Z}$ and $E = \mathrm{GaloisField}\,7\,2 \cong \mathbb{F}_{49}$
(`ringChar E ≠ 2`, `[E : F] = 2`), at the trivial subspace $V = \bot$ ($\#V = 1$) and $b = 1$,
the vertices $\{1, 2, 4\}$ form a triangle in $\Gamma(Q_1, \bot)$, so
$\omega(Q_1, \bot) = 3 > 2 = 2 \# \bot$. -/
theorem cliqueNum_graphParam_bot_counterexample :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let E := GaloisField 7 2
    let V : Submodule (ZMod 7) E := ⊥
    ringChar E ≠ 2 ∧
      Module.finrank (ZMod 7) E = 2 ∧
      V ≠ ⊤ ∧
      (1 : E) ≠ 0 ∧
      (graphParam (1 : E) V).cliqueNum = 3 ∧
      2 * Nat.card V < (graphParam (1 : E) V).cliqueNum := by
  classical
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let E := GaloisField 7 2
  let V : Submodule (ZMod 7) E := ⊥
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype V := Fintype.ofFinite V
  have hinj : Function.Injective (algebraMap (ZMod 7) E) := (algebraMap (ZMod 7) E).injective
  have hchar : ringChar E ≠ 2 := by
    rw [ringChar.eq E 7]
    decide
  have hfinE : Module.finrank (ZMod 7) E = 2 := GaloisField.finrank 7 (by decide)
  have hV_top : V ≠ ⊤ := fun htop ↦
    one_ne_zero ((Submodule.mem_bot (ZMod 7)).mp (htop ▸ Submodule.mem_top))
  have h12 : (1 : E) ≠ 2 := by
    simpa only [map_one, map_ofNat] using hinj.ne (by decide : (1 : ZMod 7) ≠ 2)
  have h14 : (1 : E) ≠ 4 := by
    simpa only [map_one, map_ofNat] using hinj.ne (by decide : (1 : ZMod 7) ≠ 4)
  have h24 : (2 : E) ≠ 4 := by
    simpa only [map_ofNat] using hinj.ne (by decide : (2 : ZMod 7) ≠ 4)
  have h12_adj : (graphParam (1 : E) V).Adj 1 2 := by
    rw [graphParam_adj]
    refine ⟨h12, (Submodule.mem_bot (ZMod 7)).mpr ?_⟩
    simpa only [map_add, map_mul, map_pow, map_one, map_ofNat, map_zero] using
      congrArg (algebraMap (ZMod 7) E) (by decide : (1 ^ 2 + 1 * 1 * 2 + 2 ^ 2 : ZMod 7) = 0)
  have h14_adj : (graphParam (1 : E) V).Adj 1 4 := by
    rw [graphParam_adj]
    refine ⟨h14, (Submodule.mem_bot (ZMod 7)).mpr ?_⟩
    simpa only [map_add, map_mul, map_pow, map_one, map_ofNat, map_zero] using
      congrArg (algebraMap (ZMod 7) E) (by decide : (1 ^ 2 + 1 * 1 * 4 + 4 ^ 2 : ZMod 7) = 0)
  have h24_adj : (graphParam (1 : E) V).Adj 2 4 := by
    rw [graphParam_adj]
    refine ⟨h24, (Submodule.mem_bot (ZMod 7)).mpr ?_⟩
    simpa only [map_add, map_mul, map_pow, map_one, map_ofNat, map_zero] using
      congrArg (algebraMap (ZMod 7) E) (by decide : (2 ^ 2 + 1 * 2 * 4 + 4 ^ 2 : ZMod 7) = 0)
  let S : Finset E := {1, 2, 4}
  have hS_card : S.card = 3 := by simp [S, h12, h14, h24]
  have hS_clique : (graphParam (1 : E) V).IsClique (S : Set E) := by
    intro x hx y hy hxy
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact h12_adj
    · exact h14_adj
    · exact h12_adj.symm
    · exact absurd rfl hxy
    · exact h24_adj
    · exact h14_adj.symm
    · exact h24_adj.symm
    · exact absurd rfl hxy
  have hge3 : 3 ≤ (graphParam (1 : E) V).cliqueNum :=
    hS_card ▸ hS_clique.card_le_cliqueNum
  have hcardV : Fintype.card V = 1 := Fintype.card_unique
  have hle3 : (graphParam (1 : E) V).cliqueNum ≤ 3 := by
    have h := cliqueNum_graphParam_le_two_mul_card_add_one (1 : E) V
    omega
  have hclique : (graphParam (1 : E) V).cliqueNum = 3 := le_antisymm hle3 hge3
  have hnatCard : Nat.card V = 1 := Nat.card_unique
  refine ⟨hchar, hfinE, hV_top, one_ne_zero, hclique, ?_⟩
  rw [hnatCard, hclique]
  decide

end ConcreteWitnesses

end QuadraticSubspaceGraph

end Papers.arxiv_2605_21866
