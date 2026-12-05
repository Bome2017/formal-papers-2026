# New Generalized Dual Banach Frames (`arXiv:2609.28803`)

Lean 4 formalization of S. Shahsavand and M. Abolghasemi, *New Generalized Dual Banach Frames* (`arXiv:2609.28803`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of S. Shahsavand and M. Abolghasemi, *New Generalized Dual Banach Frames* (`arXiv:2609.28803`), together with compiling Lean 4 counterexamples in [`Examples.lean`](Papers/arxiv_2609_28803/Examples.lean) and the sharp amended statements proved in the formalization.

---

### 1. Section 1 (Preliminaries): Lower Bound on `‖S_I‖`

- **Source location**: Section 1, Preliminaries (text following Definition 1.1).
- **Note**: For a Banach frame `({f_i}_{i ∈ I}, S_I)` with frame bounds `A, B > 0` (`A ‖x‖ ≤ ‖U x‖_{X_a} ≤ B ‖x‖`) and `S_I U = I_X`, the preprint states `‖S_I‖ ≥ 1 / A`. From `‖x‖ = ‖S_I U x‖ ≤ ‖S_I‖ ‖U x‖ ≤ ‖S_I‖ B ‖x‖`, the bound implied by the hypotheses is `‖S_I‖ ≥ 1 / B` (whereas `1 / A` can strictly exceed `‖S_I‖` whenever `A < B`).
- **Counterexample**: `erratum_sec1_opNorm_bound` in [`Examples.lean`](Papers/arxiv_2609_28803/Examples.lean), taking `X = X_a = ℝ`, `U = 10 I`, `S_I = (1 / 10) I`, `A = 5`, and `B = 20`: the frame inequalities hold with constants `A = 5` and `B = 20`, yet `‖S_I‖ = 1 / 10 < 1 / 5 = 1 / A`.
- **Formalized statement**: `one_div_le_opNorm_reconstruction` in [`Defs.lean`](Papers/arxiv_2609_28803/Defs.lean), proving `1 / B ≤ ‖S_I‖` on any nontrivial normed space `X`.

---

### 2. Section 1, Example 1.2: Scaled Reconstruction vs Exact Identity Reconstruction

- **Source location**: Section 1, Example 1.2.
- **Note**: With `X = ℓ^1`, `X_a = ℓ^∞`, `f_i(x) = x_i`, and `S_l({c_i}) = {c_i / i^2}` (`c_i / (i + 1)^2` in 0-indexed `ℕ`), the text observes that `S_l({f_i(x)}) = {x_i / i^2}` provides a scaled representation of `x`, and then concludes that `({f_i}, S_l)` forms a Banach frame for `ℓ^1` with respect to `ℓ^∞` under Definition 1.1. Under Definition 1.1(3), a Banach frame requires exact reconstruction `S_l({f_i(x)}) = x`, which fails for the damped operator `S_l`.
- **Counterexample**: `erratum_example1_2_not_exact_reconstruct` in [`Examples.lean`](Papers/arxiv_2609_28803/Examples.lean), showing `¬ IsBanachFrame` because `(S_l (U e_1))_1 = 1 / 4 ≠ 1`.
- **Formalized statement**: `example1_2_damping_and_scaled_reconstruct` in [`Examples.lean`](Papers/arxiv_2609_28803/Examples.lean), formalizing the boundedness of `S_l : ℓ^∞ →L[𝕜] ℓ^1`, the scaled identity `S_l (U x) i = x i / (i + 1)^2`, and the two-sided damping estimate `(1 / C) ‖S_l (U x)‖ ≤ ‖U x‖ ≤ ‖x‖` with `C = ∑' i, 1 / (i + 1)^2`.

---

### 3. Section 1, Example 1.4: Coefficient Space `ℓ^∞` vs `ℓ^1` for `X = c_0`, `X^* = ℓ^1`

- **Source location**: Section 1, Example 1.4.
- **Note**: Taking `X = c_0`, `X^* = ℓ^1`, `x_i = e_i`, and `X_a = ℓ^∞`, the preprint writes `S_r : c_0 → ℓ^1` by `S_r(f) = {f(x_i)}` and deduces a uniform lower frame bound `A > 0` on `X^* = ℓ^1` from the finite-support inequality `‖f‖_{ℓ^1} = ∑ |a_i| ≤ n · sup_i |a_i|`. Because `n` depends on the support size, no uniform constant `A > 0` exists over `X_a = ℓ^∞`, and the reconstruction operator in Definition 1.3 must map `X_a → X^*`.
- **Counterexample**: `erratum_example1_4_no_lower_bound_lp_infty` in [`Examples.lean`](Papers/arxiv_2609_28803/Examples.lean), showing `¬ ∃ S_r, IsDualSpaceBanachFrame (lpToSeqLM 𝕜 ∞) (fun i ↦ single i 1) S_r` by testing `φ_N = ∑_{i < N} e_i^*` (`‖φ_N‖ = N` while `‖{φ_N(e_i)}‖_{ℓ^∞} = 1`).
- **Formalized statement**: `example1_4_dualSpaceBanachFrame_lp_one` in [`Examples.lean`](Papers/arxiv_2609_28803/Examples.lean), taking `X_a = ℓ^1` and the canonical isometric duality map `S_r : ℓ^1 →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜)`, which yields a Banach frame for `c_0^*` with sharp bounds `A = B = 1`.

---

### 4. Section 2, Theorems 2.6, 2.7, and 2.10: CB-Space (`IsAKSpace`) Hypothesis, `X^*` Typo in Theorem 2.6, and Explicit Bessel Hypotheses in Theorem 2.7

- **Source location**: Section 2, Theorems 2.6, 2.7, and 2.10.
- **Note**: The statements of Theorems 2.6, 2.7, and 2.10 assume only a BK-space `X_a` (and Theorem 2.6 contains a typographical slip writing `{x̃_i}_{i ∈ I} ⊂ X^*` instead of `{x̃_i}_{i ∈ I} ⊂ X`), whereas their proofs immediately expand arbitrary elements of `X_a` along the canonical unit vectors `{e_i}_{i ∈ I}`. Over a general BK-space such as `ℓ^∞` (which is not a CB-/AK-space; see `not_isAKSpace_lp_infty`), the canonical unit vectors do not form a Schauder basis. In Theorem 2.7, the proof additionally establishes synthesis convergence `∑ c_i f̃_i = A⁻¹ S_r(c)` in `X^*` for `c ∈ X_a`, which does not automatically yield the analysis `X_a`-Bessel condition for `f̃` on `X` or the synthesis `X_a`-Bessel condition for `x`.
- **Formalized statement**: `isGDualBanachFrameWith_inv_reconstruct_unitVec` and `exists_gDualBanachFrame_of_isBanachFrame` (Theorem 2.6), `tendsto_sum_dualSpace_inv_reconstruct_unitVec`, `isDualSpaceGDualBanachFrameWith_inv_reconstruct_unitVec`, and `exists_dualSpaceGDualBanachFrame_of_isDualSpaceBanachFrame` (Theorem 2.7), and `isGDualBanachFrameWith_of_leftInverse` (Theorem 2.10) in [`Construction.lean`](Papers/arxiv_2609_28803/Construction.lean). Each assumes a CB-/AK-space (`SequenceSpace.IsAKSpace ι`); Theorem 2.6 constructs `x_tilde : ℕ → X`; and Theorem 2.7 proves the dual-space expansion series unconditionally over any CB-space while carrying explicit `IsSynthesisBessel ι x` and `IsAnalysisBessel ι f_tilde` hypotheses when packaging the conclusion into `IsDualSpaceGDualBanachFrameWith`.

---

### 5. Section 2, Theorem 2.11 and Section 3, Theorem 3.4(6): RCB-Space Hypothesis for Dual-Space Expansions

- **Source location**: Section 2, Theorem 2.11 and Section 3, Theorem 3.4(6).
- **Note**: Norm convergence of dual-space frame expansions `φ = ∑ φ(x_i) f_i` via the adjoint composition `U^* V^*` relies on expanding functionals in `X_a^*` along the coordinate functionals `{e_i^*}`. Over a general BK-space—or even a non-reflexive CB-space such as `ℓ^1` or `c_0` (witnessed by `not_isRCBSpace_lp_one`, `not_isRCBSpace_c0`, and `not_isRCBSpace_lp_infty` in [`Defs.lean`](Papers/arxiv_2609_28803/Defs.lean))—the coordinate functionals need not form a Schauder basis of `X_a^*`.
- **Formalized statement**: `isDualSpaceGDualBanachFrameWith_of_rightInverse` in [`Construction.lean`](Papers/arxiv_2609_28803/Construction.lean), `isDualSpaceDualBanachFrame_iff_of_isRCBSpace` and `isDualSpaceGDualBanachFrameWith_iff_comp_eq_symm_of_isRCBSpace` in [`Defs.lean`](Papers/arxiv_2609_28803/Defs.lean), and `isDualSpaceGDualBanachFrame_iff_isDualSpacePseudoDualBanachFrame` in [`Perturbation.lean`](Papers/arxiv_2609_28803/Perturbation.lean), each stated over an RCB-space (`IsRCBSpace ι`), where `IsRCBSpace.dualSchauderBasis` ensures norm convergence of coordinate-functional expansions in `X_a^*`.

---

### 6. Section 2, Theorem 2.12: Perturbation Operator Domain, Trailing Factor `V`, and Bounded Linearity of `φ_{X_a}`

- **Source location**: Section 1 (`X_a`-frame operator) and Section 2, Theorem 2.12.
- **Note**: In Theorem 2.12(1), the text writes `W ∈ B(X, X_a)` in `S_l + W(I_{X_a} - U S_l)`, whereas `W` must belong to `B(X_a, X)` for the composition to be defined. In Theorem 2.12(2), the second displayed expression omits the trailing factor `V` in `(I_{X_a} - φ_{X_a} V^* S_Λ⁻¹ V) W`. In addition, the `X_a`-frame operators `S_Γ = U^* ∘ φ_{X_a} ∘ U` and `S_Λ = V ∘ φ_{X_a} ∘ V^*` are treated as bounded linear operators, which requires bounded linearity of the duality map `φ_{X_a}` (in general Banach spaces the normalized duality mapping is homogeneous but nonlinear).
- **Formalized statement**: `xaFrameOperator` in [`Defs.lean`](Papers/arxiv_2609_28803/Defs.lean) and `leftInverse_eq_add_comp_sub_id`, `isLeftInverse_iff_exists_add_comp_sub_id`, `isLeftInverse_iff_xaFrameOperator`, `rightInverse_eq_add_sub_id_comp`, `isRightInverse_iff_exists_add_sub_id_comp`, and `isRightInverse_iff_dualFrameOperator` in [`Construction.lean`](Papers/arxiv_2609_28803/Construction.lean), using `W : X_a →L[𝕜] X` in part (1), `I_{X_a} - S_0 ∘ V` in part (2), and continuous linear duality maps `φ_Xa`.

---

### 7. Section 2, Theorem 2.15: Canonical Dual Frame Hypothesis in Affine Combinations

- **Source location**: Section 2, Theorem 2.15.
- **Note**: The statement sets `g_i := α f_i + β (A⁻¹)^* S_Γ⁻¹(x_i)` for an arbitrary invertible operator `S_Γ : X_a → X` and scalars `α + β = 1`, without assuming that `{S_Γ⁻¹(x_i)}` is a dual Banach frame for `{x_i}` (indeed `S_Γ` has domain `X_a` rather than `X^*`, and for an arbitrary invertible operator `S` the series `∑ ((A⁻¹)^* S⁻¹(x_i))(A x) x_i = ∑ (S⁻¹ x_i)(x) x_i` need not equal `x`).
- **Counterexample**: `erratum_thm2_15_arbitrary_invertible_fails` in [`Examples.lean`](Papers/arxiv_2609_28803/Examples.lean), on `X = X_a = ℝ` with `f_0 = id`, `x_0 = 1`, `A = id`, `S_Γ⁻¹(r) = 2 r · id`, and `α = 0, β = 1`: `(f, x)` is a `g`-dual Banach frame with `A = id`, whereas `g_0 = 2 · id` fails `g`-duality for `A = id`.
- **Formalized statement**: `isGDualBanachFrameWith_affine_comb` and `isGDualBanachFrameWith_canonicalDual_affine_comb` in [`Construction.lean`](Papers/arxiv_2609_28803/Construction.lean), proving that `g_i = α • f_i + β • (dualMap A).symm (h_i)` is a `g`-dual Banach frame with operator `A` whenever `α + β = 1` and `{h_i}` is a dual Banach frame for `{x_i}` (in particular, `h_i = S_Λ⁻¹(x_i)` when `S_Λ : X^* ≃L[𝕜] X` induces a dual Banach frame for `{x_i}`).

---

### 8. Section 2, Theorem 2.17: Associated Operator `R⁻¹ A R` under Sequence Equivalence

- **Source location**: Section 2, proof of Theorem 2.17.
- **Note**: The statement of Theorem 2.17 concludes that `{y_i}` is a `g`-dual Banach frame for `{g_i}` with respect to a suitable invertible operator on `X`, while the proof writes `∑ (R^* f_i)(A x) R⁻¹ x_i = ∑ f_i(A x) x_i`, which requires `R` and `A` to commute. In general, with `g_i = R^* f_i` and `y_i = R⁻¹ x_i`, the exact associated invertible operator is `R⁻¹ A R`.
- **Formalized statement**: `isGDualBanachFrameWith_of_equiv_dual` (exhibiting the operator `R⁻¹ A R`, written `R.trans (A.trans R.symm)`) and `exists_equiv_gDualBanachFrame_of_equiv_dual` in [`Construction.lean`](Papers/arxiv_2609_28803/Construction.lean).

---

### 9. Section 2, Theorem 2.18 Proof & Example 2.19: Conjugated Operator Formula

- **Source location**: Section 2, proof of Theorem 2.18 and Example 2.19.
- **Note**: While Theorem 2.18 is valid as an existential equivalence, its proof and Example 2.19 set `y_i = ψ(x_i)`, `g_i = ψ^*(f_i) = f_i ∘ ψ`, and `Ã = ψ A ψ⁻¹`, and then evaluate `g_i(Ã x) = f_i(ψ A ψ⁻¹ x)` instead of `f_i(ψ^2 A ψ⁻¹ x)`. With `g_i = ψ^*(f_i)` and `y_i = ψ(x_i)`, the exact reconstruction identity `∑ g_i(Ã x) y_i = x` requires `Ã = ψ⁻¹ A ψ⁻¹`.
- **Counterexample**: `erratum_thm2_18_conj_operator` in [`Examples.lean`](Papers/arxiv_2609_28803/Examples.lean), on `X = X_a = ℝ` with `f_0 = id`, `x_0 = 1`, `A = id`, and `ψ = 2 · id`: `ψ A ψ⁻¹ = id` gives `∑ g_i(id 1) y_i = 4 ≠ 1`, whereas `ψ⁻¹ A ψ⁻¹ = (1 / 4) · id` restores `g`-duality.
- **Formalized statement**: `isGDualBanachFrameWith_map` and `isGDualBanachFrameWith_map_iff` in [`Construction.lean`](Papers/arxiv_2609_28803/Construction.lean), establishing `IsGDualBanachFrameWith ι (dualMap ψ ∘ f) (ψ ∘ x) (ψ⁻¹ A ψ⁻¹)` and the equivalence `IsGDualBanachFrameWith ι (dualMap ψ ∘ f) (ψ ∘ x) A ↔ IsGDualBanachFrameWith ι f x (ψ A ψ)`.

---

### 10. Section 3, Example 3.6: Inverse of the Rank-One Reflection `A = I_X - 2R`

- **Source location**: Section 3, Example 3.6.
- **Note**: For a rank-one projection `R` (`R^2 = R`) and `A := I_X - 2R`, the text writes `A⁻¹ = I_X + R`. In fact, `(I_X - 2R)(I_X + R) = I_X - 3R ≠ I_X`, whereas `(I_X - 2R)^2 = I_X`, so `A⁻¹ = I_X - 2R` (while `I_X + R` is the inverse of `I_X - (1 / 2) R`). The main conclusion of Example 3.6—that `(f, x)` with `x_i = A⁻¹ e_i` is a `g`-dual Banach frame that is not approximately dual—remains valid with `A⁻¹ = I_X - 2R`, giving `‖I_X - V U‖ = ‖2R‖ = 2 π / √6 > 1`.
- **Counterexample**: `erratum_example3_6_inverse_formula` in [`Examples.lean`](Papers/arxiv_2609_28803/Examples.lean), showing `(id - 2R) ∘ (id + R) ≠ id` on `ℓ^2(ℕ, ℝ)`.
- **Formalized statement**: `example3_6_opCLE` and `example3_6_gDual_and_not_approxDual` in [`Examples.lean`](Papers/arxiv_2609_28803/Examples.lean), proving `A⁻¹ = id - 2R` and verifying that `(f, x)` is a `g`-dual Banach frame with `‖id - V U‖ ≥ 2 > 1`.

---

### 11. Section 3, Theorem 3.8: Smallness Condition in Synthesis Perturbation Stability

- **Source location**: Section 3, Theorem 3.8.
- **Note**: Under the synthesis perturbation estimate `‖∑ c_i (x_i - y_i)‖ ≤ λ ‖∑ c_i x_i‖ + μ ‖c‖_{X_a}`, the theorem statement assumes `λ ‖A⁻¹‖ + μ B ‖A‖ < 1`. In the proof, substituting `V_x U A = I_X` gives `‖(V_y U A - I_X) x‖ ≤ λ ‖x‖ + μ ‖U A x‖ ≤ (λ + μ B ‖A‖) ‖x‖` (or `(λ B + μ) B ‖A‖ ‖x‖` using `‖V_x c‖ ≤ B ‖c‖`). When `‖A‖ > 1` so `‖A⁻¹‖` is small, `λ ‖A⁻¹‖ + μ B ‖A‖ < 1` allows `λ ≥ 1`, where `V_y U A` need not be invertible.
- **Counterexample**: `erratum_thm3_8_norm_inv_bound` in [`Examples.lean`](Papers/arxiv_2609_28803/Examples.lean), on `X = X_a = ℝ` with `f_0 = id`, `x_0 = 1 / 10`, `A = 10 · id`, `B = 1`, `y = 0`, `λ = 1`, and `μ = 0`: `λ ‖A⁻¹‖ + μ B ‖A‖ = 1 / 10 < 1` holds, yet `y = 0` is not a `g`-dual Banach frame.
- **Formalized statement**: `isGDualBanachFrameWith_of_synthesis_perturbation_sharp` (under `λ + μ B ‖A‖ < 1`) and `isGDualBanachFrameWith_of_synthesis_perturbation_proof_bound` (under `(λ B + μ) B ‖A‖ < 1`) in [`Perturbation.lean`](Papers/arxiv_2609_28803/Perturbation.lean).

---

### Modeling Conventions

- **Ordered partial-sum convergence and 0-based indexing**: Countable frame and basis expansions are indexed by `ℕ` (0-based) and formalized via norm convergence of ordered partial sums (`Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, ...) atTop (𝓝 ...)`), matching Schauder-basis and AK-space (`SequenceSpace.IsAKSpace`) convergence.
- **Sequence-space hierarchy**: BK-spaces (`SequenceSpace.IsBKSpace`), CB-/AK-spaces (`SequenceSpace.IsAKSpace`), and RCB-spaces (`IsRCBSpace`, i.e., reflexive CB-spaces whose coordinate functionals form a dual Schauder basis of `X_a^*` via `IsRCBSpace.dualSchauderBasis`) are tracked explicitly on each theorem.
- **`X_a`-Bessel conventions**: `IsAnalysisBessel ι f` (`U : X →L[𝕜] X_a`) and `IsSynthesisBessel ι x` (`V : X_a →L[𝕜] X`) are used uniformly across both primal-space and dual-space duality definitions (`IsDualBanachFrame`, `IsGDualBanachFrameWith`, `IsDualSpaceDualBanachFrame`, `IsDualSpaceGDualBanachFrameWith`, `IsDualSpacePseudoDualBanachFrame`). In Theorem 2.7, `isDualSpaceGDualBanachFrameWith_inv_reconstruct_unitVec` states those `X_a`-Bessel hypotheses explicitly alongside `tendsto_sum_dualSpace_inv_reconstruct_unitVec`, whereas Theorems 2.11 and 3.4(6) operate over an RCB-space where the adjoint `U^* ∘ V^*` expands directly along the dual Schauder basis `{e_i^*}` of `X_a^*`.
- **Bounded linearity of `φ_{X_a}`**: The duality map `φ_{X_a}` appearing in the `X_a`-frame operator and Theorem 2.12 is modeled as a continuous linear map (`X_a →L[𝕜] StrongDual 𝕜 X_a` / `StrongDual 𝕜 X_a →L[𝕜] X_a`).

## Source & Attribution

- **Title**: *New Generalized Dual Banach Frames*
- **Author(s)**: S. Shahsavand, M. Abolghasemi
- **Copyright**: Copyright © 2026 S. Shahsavand, M. Abolghasemi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.28803 (`arXiv:2609.28803`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, remarks, and examples across Sections 1–3 of `arXiv:2609.28803` are formalized in Lean 4 inside the isolated namespace `Papers.arxiv_2609_28803` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where a statement or calculation in the source preprint contains a subtle mathematical discrepancy (such as a swapped bound `1/A` vs `1/B`, a missing CB-/RCB-space, `X_a`-Bessel, or canonical-dual hypothesis, a transposed operator product `ψ A ψ⁻¹` vs `ψ⁻¹ A ψ⁻¹`, a reflection inverse `I + R` vs `I - 2R`, or a perturbation norm condition `λ ‖A⁻¹‖ + μ B ‖A‖ < 1`), the formalization proves the sharp amended theorem and provides compiling counterexamples where applicable; see `## Formalization Notes` for full details.

## Module Structure

- [`Papers/arxiv_2609_28803.lean`](Papers/arxiv_2609_28803/): Root module re-exporting all submodules.
- [`Papers/arxiv_2609_28803/Defs.lean`](Papers/arxiv_2609_28803/Defs.lean): BK-, CB- (AK-), and RCB-spaces; `X_a`-Bessel sequences and analysis/synthesis operators; Banach frames in `X` and `X*`; `X_a`-frame operators; and dual, `g`-dual, pseudo-dual, and approximately dual Banach frames.
- [`Papers/arxiv_2609_28803/Construction.lean`](Papers/arxiv_2609_28803/Construction.lean): Existence of `g`-dual Banach frames from Banach frames in `X` and `X*`, left- and right-inverse characterizations, duality transfer, affine combinations, sequence equivalence, similarity invariance, and sums of `g`-dual frames.
- [`Papers/arxiv_2609_28803/Perturbation.lean`](Papers/arxiv_2609_28803/Perturbation.lean): Duality hierarchy between dual, approximately dual, pseudo-dual, and `g`-dual Banach frames; dual-space equivalence over RCB-spaces; and stability under bounded analysis and synthesis perturbations.
- [`Papers/arxiv_2609_28803/Examples.lean`](Papers/arxiv_2609_28803/Examples.lean): Concrete instantiations on `ℓ^1`, `ℓ^2`, `ℓ^∞`, `c_0`, and Hilbert spaces, together with counterexamples for the items in `## Formalization Notes`.

## Source-to-Lean Correspondence

| Paper Reference | Topic | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 1 (`Preliminaries`) | BK-, CB-, and RCB-spaces | `SequenceSpace.IsBKSpace`, `SequenceSpace.IsAKSpace`, `IsRCBSpace`, `isRCBSpace_lp` |
| Definition 1.1 & inline bounds | Banach frames for `X` and operator norm bounds | `IsBanachFrame`, `banachFrameAnalysisCLM`, `one_div_le_opNorm_reconstruction` |
| Example 1.2 | Damped operator `S_l : ℓ^∞ → ℓ^1` | `example1_2_reconstructCLM`, `example1_2_damping_and_scaled_reconstruct` |
| Definition 1.3 | Banach frames for `X*` | `IsDualSpaceBanachFrame`, `dualSpaceBanachFrameAnalysisCLM` |
| Example 1.4 | Dual-space Banach frame for `c_0*` over `ℓ^1` | `example1_4_dualSpaceBanachFrame_lp_one`, `erratum_example1_4_no_lower_bound_lp_infty` |
| Section 1 (`X_a`-frame operator) | Frame operator `S_T = U* ∘ φ_{X_a} ∘ U` and canonical dual | `xaFrameOperator`, `canonicalDualVec` |
| Definition 2.1 | Dual Banach frames in `X` and `X*` | `IsDualBanachFrame`, `IsDualSpaceDualBanachFrame` |
| Example 2.2 | Canonical dual frame in `ℓ^1` and weak*/`c_0` dual expansion | `example2_2_isDualBanachFrame`, `example2_2_dual_weakStar_and_c0_norm` |
| Definition 2.3 | `g`-dual Banach frames in `X` and `X*` | `IsGDualBanachFrameWith`, `IsGDualBanachFrame`, `IsDualSpaceGDualBanachFrameWith`, `IsDualSpaceGDualBanachFrame` |
| Examples 2.4 & 2.5 | Duplicated Hilbert-space basis frames and rescaled `g`-duals | `example2_4_isDualBanachFrame`, `example2_4_isGDualBanachFrameWith`, `example2_5_isDualBanachFrame`, `example2_5_isGDualBanachFrameWith` |
| Theorem 2.6 | Existence of `g`-dual Banach frame from a Banach frame in `X` | `isGDualBanachFrameWith_inv_reconstruct_unitVec`, `exists_gDualBanachFrame_of_isBanachFrame` |
| Theorem 2.7 & Remark 2.8 | Existence of `g`-dual Banach frame from a Banach frame in `X*` | `tendsto_sum_dualSpace_inv_reconstruct_unitVec`, `isDualSpaceGDualBanachFrameWith_inv_reconstruct_unitVec`, `exists_dualSpaceGDualBanachFrame_of_isDualSpaceBanachFrame` |
| Theorem 2.9 | Every `g`-dual Banach frame for a Bessel sequence is a Banach frame | `isBanachFrame_of_isGDualBanachFrameWith`, `exists_isBanachFrame_of_isGDualBanachFrame` |
| Theorem 2.10 | `g`-dual Banach frame from a bounded left inverse of `U` | `isGDualBanachFrameWith_of_leftInverse` |
| Theorem 2.11 | Dual-space `g`-dual Banach frame from a bounded right inverse of `V` | `isDualSpaceGDualBanachFrameWith_of_rightInverse` |
| Theorem 2.12 | Characterization of all bounded left and right inverses | `leftInverse_eq_add_comp_sub_id`, `isLeftInverse_iff_exists_add_comp_sub_id`, `isLeftInverse_iff_xaFrameOperator`, `rightInverse_eq_add_sub_id_comp`, `isRightInverse_iff_exists_add_sub_id_comp`, `isRightInverse_iff_dualFrameOperator` |
| Theorem 2.13 | Precomposition `{f_i ∘ A}` gives a classical dual Banach frame | `IsGDualBanachFrameWith.isDualBanachFrame_comp` |
| Example 2.14 | Diagonal invertible operator on `ℓ^2` | `example2_14_isGDualBanachFrameWith` |
| Theorem 2.15 | Affine combinations of `g`-dual and dual Banach frames | `isGDualBanachFrameWith_affine_comb`, `isGDualBanachFrameWith_canonicalDual_affine_comb` |
| Remark 2.16 & Theorem 2.17 | Equivalence of sequences and `g`-duality preservation | `AreEquivSeq`, `AreEquivDualSeq`, `isGDualBanachFrameWith_of_equiv_dual`, `exists_equiv_gDualBanachFrame_of_equiv_dual` |
| Theorem 2.18 & Example 2.19 | Invariance under bounded invertible transformations | `isGDualBanachFrameWith_map`, `isGDualBanachFrameWith_map_iff`, `isGDualBanachFrame_map_iff` |
| Theorem 2.20 | Additive combination `{x_i + y_i}` of `g`-dual Banach frames | `isGDualBanachFrameWith_add`, `isGDualBanachFrame_add` |
| Definition 3.1 | Pseudo-dual and approximately dual Banach frames | `IsPseudoDualBanachFrame`, `IsApproxDualBanachFrame`, `IsDualSpacePseudoDualBanachFrame`, `IsDualSpaceApproxDualBanachFrame` |
| Examples 3.2 & 3.3 | Scalar multiples `λ e_i^*` on `ℓ^2` (`λ = 1/2` vs `λ = 2`) | `example3_2_isPseudoDualBanachFrame`, `example3_2_isApproxDualBanachFrame`, `example3_2_half`, `example3_2_two` |
| Theorem 3.4 (1)–(6) | Duality hierarchy, similarity invariance, and RCB dual equivalence | `IsDualBanachFrame.isApproxDualBanachFrame`, `IsApproxDualBanachFrame.isPseudoDualBanachFrame`, `IsPseudoDualBanachFrame.conj`, `IsPseudoDualBanachFrame.isGDualBanachFrameWith`, `IsPseudoDualBanachFrame.isDualBanachFrame_inv`, `isDualSpaceGDualBanachFrame_iff_isDualSpacePseudoDualBanachFrame` |
| Remark 3.5 & Example 3.6 | `g`-dual Banach frame on `ℓ^2` that is not approximately dual | `example3_6_opCLE`, `example3_6_gDual_and_not_approxDual` |
| Theorem 3.7 | Stability of Banach frames under analysis perturbations | `isBanachFrame_of_analysis_perturbation`, `exists_isBanachFrame_of_analysis_perturbation` |
| Theorem 3.8 | Stability of `g`-dual Banach frames under synthesis perturbations | `isGDualBanachFrameWith_of_synthesis_perturbation_sharp`, `isGDualBanachFrameWith_of_synthesis_perturbation_proof_bound`, `isGDualBanachFrame_of_synthesis_perturbation_sharp` |
