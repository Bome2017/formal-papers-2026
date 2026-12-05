module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wang, "Geometry of BPS Attractor,
   Hessian, and Spectral Flows", arXiv:2606.29190 (v3), https://arxiv.org/abs/2606.29190.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29190.Defs
public import Papers.arxiv_2606_29190.KahlerFlows
public import Papers.arxiv_2606_29190.CompletedQuantumTorus
public import Papers.arxiv_2606_29190.QuantumTorusRefutations
public import Papers.arxiv_2606_29190.QuantumPentagon
public import Papers.arxiv_2606_29190.SpectralNetworks

namespace Papers.arxiv_2606_29190

/-!
# Geometry of BPS Attractor, Hessian, and Spectral Flows (`arXiv:2606.29190v3`)

This root module aggregates the Lean 4 formalization of Qiang Wang, *Geometry of BPS Attractor,
Hessian, and Spectral Flows* (`arXiv:2606.29190v3`). All declarations in this formalization
compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope and Refuted Key Results

This formalization establishes every logically independent sound differential-geometric,
combinatorial, quantum-pentagon, and analytic statement in `arXiv:2606.29190v3`, while proving
formal Lean counterexamples and repairs for the discrepancies in Sections 1.3, 5, 6, 7.6, and 8.4:

* **Rank-1 (`|m| = 1`) quantum pentagon (`Lemma 6.2`)**: `disprove_lemma6_2_rank1` and
  `disprove_lemma6_2_rank1_swapped_order` show that under the Section 6.1 conventions (`E(x) =
  ∏_{n=0}^∞ (1 - q^{n+1/2} x)⁻¹`), the literal sign-free `m = 1` equation fails in both outer
  orderings, while `coneSeriesDilog_pentagon_m_eq_one`, `coneSeriesDilog_pentagon_m_eq_neg_one`,
  and `coneSeriesDilog_pentagon_of_pairing_eq_one` prove the repaired all-orders identity with
  quadratic-refinement sign `-U_{Γ₁ + Γ₂}` across arbitrary regular `qHalf : ℂˣ` in
  `CompletedConeQT m qHalf` (and `coneDilog_pentagon_m_eq_one` / `coneDilog_pentagon_m_eq_neg_one`
  at `qHalfHalfUnit`).
* **Refuted higher-pairing (`|m| > 1`) mutation-sequence splitting (`Lemma 6.2`, `Lemma 6.3`)**:
  `disprove_lemma6_2_mutation_sequence`, `disprove_lemma6_2_mutation_sequence_swapped`, and
  `disprove_lemma6_3_indstep` prove at `m = 2` inside `CompletedConeQT 2 qHalfHalfUnit` that no
  finite sequence of signed integer powers of intermediate quantum dilogarithms bridges the
  `(1, 1)` parity obstruction (`1 ≠ 16 + 6 * K`), accompanied by `nonvacuity_lemma6_2_hypotheses`.
  Downstream `Theorem 1.3` (`thm:KS`) and the `m ≥ 2` derivations in Sections 7.2, 7.5, and 7.6
  depend directly on `Lemma 6.2`, `Lemma 6.3`, and `Theorem 1.2` and are omitted.
* **Refuted spectral network lift-projection duality (`Theorem 1.2`)**:
  `disprove_theorem1_2_su2`, `disprove_su2LiftProjection_seibergWitten`,
  `disprove_su2_lift_uniqueness`, `disprove_theorem1_2_su2_lift_uniqueness`,
  `airyBranchAnchoredNetwork_fst_eq_univ`, and `disprove_airy_lift_projection` prove that
  rank-2 spectral cover lifts are non-unique and base projections cover open/full subsets outside
  marginal stability walls, accompanied by `nonvacuity_theorem1_2_hypotheses`.
* **Refuted tropical classical-limit commutativity (`Corollary 8.1`)**:
  `disprove_corollary8_1_classical_commutativity` and
  `disprove_corollary8_1_automorphism_commutativity` prove that neither infinitesimal Poisson
  wall-crossing derivations on `QuantumTorus (1 : ℝˣ)` nor birational cluster scattering
  automorphisms for `A_2` simple roots commute.

## Module Structure

* `Papers.arxiv_2606_29190.Defs`: Central-charge phases, walls of marginal stability, Riemannian
  split attractor and Hessian vector fields via `TauCeti.Manifold.mgradient`, special Kähler
  potentials, split attractor trees, Cecotti–Vafa Narayana index formula, tropical disk terms,
  and faithful positive-cone quantum torus and rank-2 spectral network predicates.
* `Papers.arxiv_2606_29190.KahlerFlows`: Holomorphic rigid central charges, wall additivity,
  Kähler orthogonality (`Proposition 1.1` on `TauCeti.SmoothTwoForm.IsKahler` and
  `IsHermitianMetric`), symplectic dissipation, Hamiltonian characteristic Hessian flow, flat
  coordinate identities (Appendix A), and straight-line tropical trajectories.
* `Papers.arxiv_2606_29190.CompletedQuantumTorus`: Non-nilpotent completed positive-cone quantum
  torus `CompletedConeQT m qHalf` over `ℂ` (`ℕ × ℕ → ℂ` under twisted Cauchy convolution),
  bigraded quotient `HeisenbergParamTrunc4C`, algebra projection `coneTruncHom`, and central-unit
  power lemmas.
* `Papers.arxiv_2606_29190.QuantumTorusRefutations`: Convergent infinite-product quantum
  dilogarithm `coneDilog`, `coneQuantumDilogRep`, `coneQuantumDilogRep1`, `v3` `Lemma 6.2` and
  `Lemma 6.3` refutations, and split attractor tree depth/leaf bounds.
* `Papers.arxiv_2606_29190.QuantumPentagon`: Noncommutative `q`-binomial theorem on
  `QAnalogue.qBinom` / `QAnalogue.qPochhammer`, infinite-product convergence for `‖q‖ < 1`, and
  all-orders `|m| = 1` quantum pentagon identities under the quadratic-refinement sign
  `-U_{Γ₁ + Γ₂}`.
* `Papers.arxiv_2606_29190.SpectralNetworks`: Rank-2 and Airy spectral network refutations of
  `Theorem 1.2`, `Corollary 8.1` commutativity refutations on `PaperLib`'s `QuantumTorus`,
  Section 7.6 Narayana noncrossing-partition identification (`TauCeti.NoncrossingPartition`) and
  boundary-value checks, and tropical disk multiple-cover resummation.
-/

@[expose] public section

end

end Papers.arxiv_2606_29190
