# Structural Functional Identifiability and Model Discovery in Differential Equation Models

Lean 4 formalization of Torkel E Loman, Alexander P Browning, and Ruth E Baker,
*Structural functional identifiability and model discovery in differential equation models*
(`arXiv:2606.30289`).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source of
Torkel E Loman, Alexander P Browning, and Ruth E Baker, *Structural functional identifiability and
model discovery in differential equation models* (`arXiv:2606.30289`,
`main.tex`), together with the corresponding genuine-carrier
counterexamples and sharp amended theorems formalized in `Papers/arxiv_2606_30289/`.

---

### 1. Two-Parameter Mutual Activation Loop with $X_1$ Observed (`prop:diffalg_two_parameter_identifiability`(i))

- **Compiled location**: `main.tex`, Proposition 4.2(i)
  (`\label{prop:diffalg_two_parameter_identifiability}`, line 316)
  and Appendix A.2.2 (`\label{appendix:proof_case3}`, lines 764–798).
- **Statement in `arXiv:2606.30289`**: For $\dot{X}_1 = f(X_2) - c X_1$,
  $\dot{X}_2 = X_1 - d X_2$ with unknown $f : \mathbb{R} \to \mathbb{R}$ and $c, d \in \mathbb{R}$,
  when only $X_1$ is observable, provided $f$ is locally invertible and $c \neq 0$:
  (a) if $f^{-1}$ is non-affine, $f$, $c$, and $d$ are globally structurally identifiable;
  (b) if $f^{-1}$ is affine, $c$, $d$, and $f$ are each locally identifiable and the slope of
  $f^{-1}$ is globally identifiable.
- **Discrepancies on autonomous ODE trajectories**:
  1. **Zero decay rate $d = 0$**: Unlike Proposition 4.1(ii) (line 273), Proposition 4.2(i) only
     excludes $c = 0$ and permits $d = 0$. When $d = 0$, $\dot{X}_2 = X_1$ is invariant under
     constant shifts $X_{2,2}(t) = X_{2,1}(t) - k$ paired with $f_2(x) = f_1(x + k)$ for every
     $k \in \mathbb{R}$. For the smooth globally invertible non-affine function
     $f_1(x) = x + \frac{1}{2}\sin x$ (as well as affine $f_1(x) = x$) at $(c_1, d_1) = (1, 0)$,
     $\sup_{x \in \mathbb{R}} |f_1(x + k) - f_1(x)| \le \frac{3}{2}|k| \to 0$ as $k \to 0$, so $f$
     is structurally non-identifiable over $\mathbb{R}$. In the proof (lines 785 and 794), deducing
     $g_1 = g_2$ from $d_1 g_1(u) = d_1 g_2(u)$ and $b_2 = b_1 d_1 / c_1$ from
     $b_1 d_1 = b_2 d_2$ implicitly divides by $d_1$.
  2. **Affine $f^{-1}$ with unknown slope**: When $f(y) = s y + t$ ($s \neq 0$, so
     $f^{-1}(u) = u / s - t / s$ is affine), eliminating $X_2$ yields the autonomous second-order
     equation $\ddot{X}_1 + (c + d)\dot{X}_1 + (c d - s) X_1 - d t = 0$. Because $\ddot{X}_1$ is
     determined by $(X_1, \dot{X}_1)$ along trajectories rather than varying independently (line
     782), only the three invariants $(c + d,\; c d - s,\; d t)$ are determined by $X_1$
     observations. Varying $c_2$ continuously near $c_1$ with $d_2 = c_1 + d_1 - c_2$,
     $s_2 = c_2 d_2 - (c_1 d_1 - s_1)$, and $t_2 = d_1 t_1 / d_2$ produces a continuous family of
     observationally equivalent admissible triples, so neither the slope of $f^{-1}$ is globally
     identifiable nor are $c$, $d$, $f$ locally identifiable unless the slope $s$ is fixed.
- **Counterexamples & amended theorems**:
  - Counterexamples: `Papers.arxiv_2606_30289.mutualAct2_case3_d_zero_nonAffine_counterexample`,
    `Papers.arxiv_2606_30289.mutualAct2_case3_d_zero_affine_counterexample`, and
    `Papers.arxiv_2606_30289.mutualAct2_case3_affine_unknownSlope_counterexample` in
    `Papers/arxiv_2606_30289/ErrataCounterexamples.lean` (plus
    `Papers.arxiv_2606_30289.mutualAct2_case3_affine_c_not_locallyIdentifiable` in
    `Papers/arxiv_2606_30289/MutualActivation.lean`).
  - Repairs in `Papers/arxiv_2606_30289/MutualActivation.lean`:
    `mutualAct2_case3_nonAffine_c_globallyIdentifiable`,
    `mutualAct2_case3_nonAffine_f_globallyIdentifiable`, and
    `mutualAct2_case3_nonAffine_d_globallyIdentifiable` prove global identifiability of
    $(f, c, d)$ for non-affine locally invertible $f_1$ with $c_1 \neq 0$ and $d_1 \neq 0$;
    `mutualAct2_case3_affine_sameObservedOutputs_iff` characterizes exact invariants in the affine
    regime, and `mutualAct2_case3_affine_fixedSlope_{f,c,d}_locallyIdentifiable` proves two-fold
    local identifiability when the slope is fixed.

---

### 2. Chemical Reaction Network with $X_1$ Observed (`prop:chemical reaction network_Xobs`)

- **Compiled location**: `main.tex`, Proposition 6.2
  (`\label{prop:chemical reaction network_Xobs}`, lines 466–475) and Appendix A.4.2
  (`\label{appendix:proof_chemical reaction network_Xobs}`, lines 931–948).
- **Statement in `arXiv:2606.30289`**: For $\dot{X}_1 = f(X_2) - d X_1$,
  $\dot{X}_2 = X_1 - f(X_2)$, when only $X_1$ is observable, $f$ is structurally non-identifiable
  but $d$ is structurally identifiable, provided $f$ is locally invertible.
- **Discrepancy on autonomous ODE trajectories**: When $f_1(x) = a_1 x + b_1$ ($a_1 \neq 0$) is
  affine (hence globally invertible), every $X_1$ trajectory satisfies
  $\ddot{X}_1 + (a_1 + d_1)\dot{X}_1 - a_1(1 - d_1) X_1 = 0$. In lines 941–947, $\ddot{X}_1$ is
  treated as independent of $(X_1, \dot{X}_1)$ in
  $(1 - d_i) X_1 - d_i g_i'(u_i)\dot{X}_1 - g_i'(u_i)\ddot{X}_1 = \dot{X}_1$. Taking
  $(f_1(x), d_1) = (x, 3)$ and $(f_2(x), d_2) = (2x, 2)$ (both smooth, globally invertible, with
  positive decay rates), the linear state conjugacy
  $(x_1, x_2) \mapsto (x_1, (x_2 - x_1)/2)$ intertwines all trajectories of the two systems while
  preserving $X_1(t)$ identically, even though $d_1 = 3 \neq 2 = d_2$.
- **Counterexample & amended theorems**:
  - Counterexample: `Papers.arxiv_2606_30289.crn_fst_affine_d_counterexample` in
    `Papers/arxiv_2606_30289/ErrataCounterexamples.lean`.
  - Repairs in `Papers/arxiv_2606_30289/Applications.lean`:
    `crn_fst_globallyIdentifiable_d_of_not_affine` proves that $d$ is globally structurally
    identifiable whenever $f_1$ is locally invertible and non-affine (matching the non-affinity
    condition of Proposition 6.1), and `crn_fst_locallyIdentifiable_d_of_affine` proves that for
    affine $f_1(x) = a_1 x + b_1$ ($a_1 \neq 0$), $d$ is locally identifiable with
    $d_2 \in \{d_1, a_1 + 1\}$.

---

### 3. Lotka–Volterra Model 2 with Both States Observed (`prop:LV2_observability`(iii))

- **Compiled location**: `main.tex`, Proposition 6.4(iii)
  (`\label{prop:LV2_observability}`, line 523) and Appendix A.4.3 (lines
  998–1004).
- **Statement in `arXiv:2606.30289`**: For $\dot{X}_1 = \alpha X_1 + f(X_1, X_2)$,
  $\dot{X}_2 = \gamma f(X_1, X_2) + \delta X_2$, when both $X_1$ and $X_2$ are observable, $f$,
  $\alpha$, $\gamma$, and $\delta$ are all structurally identifiable.
- **Discrepancy on autonomous ODE trajectories**: In a first-order autonomous system,
  $(\dot{X}_1, \dot{X}_2)$ is determined by $(X_1, X_2)$ rather than varying independently (line
  1003). Two choices $(f_1, \alpha_1, \gamma_1, \delta_1)$ and
  $(f_2, \alpha_2, \gamma_2, \delta_2)$ generate identical full-state trajectories if and only if
  $f_2(x_1, x_2) = f_1(x_1, x_2) + (\alpha_1 - \alpha_2) x_1$ and
  $(\gamma_2 - \gamma_1) f_1(x_1, x_2) + \gamma_2(\alpha_1 - \alpha_2) x_1 + (\delta_2 - \delta_1) x_2 = 0$
  for all $(x_1, x_2) \in \mathbb{R}^2$. Consequently, identifiability fails both when
  $\gamma_1 = 0$ (noted parenthetically at line 1003) and, even for $\gamma_1 \neq 0$, whenever
  $f_1(x_1, x_2) = a x_1 + b x_2$ is homogeneous linear: for instance,
  $(x_1 + x_2, 1, 1, 1)$ and $(\frac{1}{2} x_1 + x_2, \frac{3}{2}, 2, 0)$ yield identical vector
  fields $(2 X_1 + X_2, X_1 + 2 X_2)$ everywhere on $\mathbb{R}^2$ with all four components
  distinct.
- **Counterexamples & amended theorems**:
  - Counterexamples: `Papers.arxiv_2606_30289.lv2_both_linear_counterexample` and
    `Papers.arxiv_2606_30289.lv2_both_gamma_zero_counterexample` in
    `Papers/arxiv_2606_30289/ErrataCounterexamples.lean`.
  - Repairs in `Papers/arxiv_2606_30289/Applications.lean`:
    `lv2_id_globallyIdentifiable_iff` and `lv2_id_components_globallyIdentifiable_iff` establish
    that $(f, \alpha, \gamma, \delta)$ are globally identifiable under full-state observation if
    and only if $\gamma_1 \neq 0$ and $f_1$ is not homogeneous linear, instantiated on classical
    bilinear predator–prey interaction $f_1(x_1, x_2) = -\beta x_1 x_2$ ($\beta \neq 0$,
    $\gamma_1 \neq 0$) in `lv2_id_globallyIdentifiable_bilinear`.

---

### 4. Two-Element Equivalence Classes vs. Tangential Branch Switching (`prop:local_global` & Appendix C)

- **Compiled location**: `main.tex`, Proposition 5.3
  (`\label{prop:local_global}`, lines 428–435; proof remark at line 871) and Appendix C (lines
  1117–1196).
- **Statement in `arXiv:2606.30289`**: Proposition 5.3 states that in
  $\dot{X} = f(X) + 1/f(X)$, $f$ is determined up to the two-element equivalence class
  $\{f, 1/f\}$ and is locally structurally identifiable, while the proof remark (line 871) and the
  analogous remarks in Appendix C (lines 1130, 1152, 1174, 1196) note that continuous solutions may
  switch branches at coincidence points $f_1(x^*) = f_2(x^*)$.
- **Formalization resolution**: Even for $C^1$ admissible functions, tangential coincidence points
  allow smooth branch switching outside the two-element global symmetry orbit (for example,
  $f_1(x) = e^{x^2}$ vs. $f_2(x) = e^{x|x|}$ in $\dot{X} = f(X) + 1/f(X)$, and $f_1(x) = x^2$ vs.
  $f_2(x) = x|x|$ in $\dot{X} = f(X)^2$). Under generic transverse crossings at coincidence points
  (e.g. $f_1(x)^2 = 1 \implies f_1'(x) \neq 0$ in Proposition 5.3), two-branch rigidity holds
  globally across $\mathbb{R}$ and implies local structural identifiability in the uniform
  supremum sense of Definition 2.1.
- **Witnesses & amended theorems**: Both the $C^1$ tangential branch-switching witnesses
  (`reciprocal_exists_branch_switch`, `signAmbiguity_exists_branch_switch`,
  `labelPerm_exists_branch_switch`, `argReflect_exists_branch_switch`,
  `coordSwap_exists_branch_switch`) and the transverse two-branch rigidity and local
  identifiability theorems (`reciprocal_eq_or_inv_of_sameObservedOutputs`,
  `reciprocal_isLocallyIdentifiable`, and their Appendix C counterparts) are formalized in
  `Papers/arxiv_2606_30289/NonIdentifiabilityTypes.lean`.

## Source & Attribution

- **Title**: *Structural functional identifiability and model discovery in differential equation models*
- **Author(s)**: Torkel E Loman, Alexander P Browning, Ruth E Baker
- **Copyright**: Copyright © 2026 Torkel E Loman, Alexander P Browning, Ruth E Baker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.30289 (`arXiv:2606.30289`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, remark proof, counter-proof, and appendix example
model in `main.tex` is formalized inside
`namespace Papers.arxiv_2606_30289` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture
hypotheses. Schematic workflow and numerical simulation plots (`fig:ude_workflow`, with Figure 2's
analytical self-activation model `X' = f(X) - d X` formalized algebraically and dynamically in
`GeneralClasses.lean`) are non-theorem illustrations. Where subtle boundary cases arise in
differential-algebra jet elimination or branch switching on autonomous ODE trajectories, both the
amended statements and compiling genuine-trajectory counterexamples are provided and documented
in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2606_30289/Defs.lean` | Autonomous ODE trajectory predicate `IsAutonomousSolutionOn` (built on `IsIntegralCurveOn`), observational equivalence `SameObservedOutputs`, Definition 2.1 (`IsGloballyIdentifiable`, `IsLocallyIdentifiableOn`, `IsLocallyIdentifiable`, `IsStructurallyNonIdentifiableOn`, `IsStructurallyNonIdentifiable`), Remark A.1 (`IsLocallyInvertible`), and Baire local-branch selection. |
| `Papers/arxiv_2606_30289/GeneralClasses.lean` | Section 3, Appendix A.1, and Appendix B: scalar hybrid ODEs (`prop:1var_nonident`, Figure 2, and B.1 showcase models), partially augmented systems (`prop:multivar_nonident`, damped oscillator, A.1.3 repeated-function counter-proof, and B.2 showcase models), fully augmented systems (`prop:complete_UDE_nonident`, biomass–nutrient, and B.3 showcase models), and neural ODEs (`prop:nonident_neural_odes`). |
| `Papers/arxiv_2606_30289/MutualActivation.lean` | Section 4 and Appendix A.2: four-parameter linear ODE invariants, inverse-derivative Lemmas A.1 and A.2 (`lemma:g_prime_equality`, `lemma:constant_g_prime`), single-parameter mutual activation loop (`prop:diffalg_one_parameter_identifiability`), and two-parameter mutual activation loop (`prop:diffalg_two_parameter_identifiability` and Appendix A.2.3 known initial conditions). |
| `Papers/arxiv_2606_30289/NonIdentifiabilityTypes.lean` | Section 5, Appendix A.3, and Appendix C: function-to-function non-identifiability (`prop:f2f_nonident`), intrinsic scaling non-identifiability (`prop:pure_nonident`), parametric Hill and reciprocal local-vs.-global identifiability (`prop:local_global`), and all four Appendix C symmetry models (`signAmbiguity`, `labelPerm`, `argReflect`, `coordSwap`) with transverse two-branch rigidity and tangential branch-switching witnesses. |
| `Papers/arxiv_2606_30289/Applications.lean` | Section 6, Appendix A.4, and Appendix D: chemical reaction network mass-action derivation and identifiability (`prop:chemical reaction network`, `prop:chemical reaction network_Xobs`) and Lotka–Volterra Models 1 and 2 (`prop:LV1_nonident`, `prop:LV2_observability`). |
| `Papers/arxiv_2606_30289/ErrataCounterexamples.lean` | Genuine ODE trajectory counterexamples corresponding to `## Formalization Notes` and concrete intended-domain joint non-vacuity benchmarks (`Real.sin`, perturbed sinusoidal diffeomorphism, cubic mass-action kinetics, and bilinear predator–prey dynamics). |
