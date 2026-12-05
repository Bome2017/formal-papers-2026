module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Cichocki, Piergiulio Tempesta,
   "Group Entropies and Mirror Duality: A Class of Flexible Mirror Descent Updates for Machine
   Learning", arXiv:2603.08651 (v2), https://arxiv.org/abs/2603.08651. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.InformationTheory.Entropy.GroupEntropy
public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Shared Definitions for Group Entropies, Mirror Duality, and Dual Mirror Descent

This module defines the shared mathematical objects of Andrzej Cichocki and Piergiulio Tempesta,
*Group Entropies and Mirror Duality: A Class of Flexible Mirror Descent Updates for Machine
Learning* (`arXiv:2603.08651v2`), under standard Lean axioms on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers (`InformationTheory.groupLog`, `InformationTheory.groupExp`,
`Real.lambertW`, `Optimization.stdSimplex`, and `bregmanDivergence`).

## Main declarations

- Parametric group logarithm and exponential families: `tsallisGen`, `tsallisLog`, `tsallisExp`,
  `kaniadakisGen`, `kaniadakisInvGen`, `kaniadakisLog`, `kaniadakisExp`, `kaniadakisCompLaw`,
  `eulerAbelGen`, `eulerLog`, `IsTempestaAdmissible`, `tempestaPhiLog`, `kaniadakisThreeLog`,
  `superExpGen`, `superExpLog`, `superExpEntropy`, `superExpPsi`, `superExpPsiInv`,
  `superExpCompLaw`, `stretchedExpLog`, `stretchedExp`, `stretchedExpEntropy`.
- Separable mirror-descent operators, group-theoretical link functions, GEG, DMD, and chain group
  logarithms: `separablePotential`, `vecLink`, `vecGroupLog`, `vecGroupExp`, `groupLink`,
  `vecGroupMul`, `centeredGrad`, `l1Norm`, `l1Normalize`, `explicitMDStep`, `normalizedMDStep`,
  `mmdStep`, `normalizedMMDStep`, `eguStep`, `egStep`, `gegStep`, `gegNormalizedStep`,
  `dmdCoordStep`, `dmdStep`, `dmdNormalizedStep`, `chainGroupLog`, `chainComp`, `chainGroupExp`,
  `chainInvComp`, `vecChainLink`, `vecChainInvLink`, `chainMDStep`, `chainNormalizedMDStep`,
  `tsallisKaniadakisLink`, `tsallisKaniadakisInvLink`.
- DMD and GEG potentials, curvature functionals, truncated simplex, and quadratic simplex
  benchmarks: `dmdScalarPotential`, `dmdPotential`, `dmdLink`, `dmdCurvature`,
  `dmdStrongConvexity`, `dmdSmoothness`, `dmdConditionNumber`, `gegScalarPotential`,
  `gegPotential`, `gegLink`, `gegCurvature`, `gegStrongConvexity`, `truncatedSimplex`,
  `gegTruncatedSmoothness`, `gegTruncatedConditionNumber`, `scqpObj`, `frankWolfeGap`.

## Source correspondence

In `Cichocki_Tempesta_MD_Group_entropies_arXiv_v2_29_may_2026.tex` (`arXiv:2603.08651v2`):
- Section 2 (`\label{Sec2}`): `\label{defglog}`, `\label{defgexp}`, `\label{Tslog}`,
  `\label{Abelexp}`, `\label{admis}`, `\label{ineq}`, `\label{eq:templog}`,
  `\label{superexpEnt}`.
- Section 3 (`\label{Sec3}`): `\label{Bregman1}`, `\label{Eq-1a}`, `\label{eq:27}`,
  `\label{f-1fDT}`, `\label{eq:33}`, `\label{diagMD}`, `\label{EGU}`, `\label{eq:38}`,
  `\label{EG}`.
- Section 4 (`\label{Sec4}`): `\label{eq:41}`, `\label{Grad-Lparc}`, `\label{eq:43}`,
  `\label{diagMDL}`, `\label{diagDMMD}`, `\label{CMD}`, `\label{lnexpk}`.
- Section 5 (`\label{Sec5}`): `\label{eq:SCQP}`, `\label{eq:FWgap}`.
- Section 6 (`\label{Sec6}`): `\label{eq:condition_number}`, `\label{lem:DMD_curve}`,
  `\label{thm:DMD_wellcond}`, `\label{eq:54}`, `\label{thm:GEG_illcond}`,
  `\label{prop:DMD_stepsize}`, `\label{prop:GEG_stepsize}`, `\label{thm:DMD_conv}`,
  `\label{thm:GEG_conv}`.
-/

public section

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Finset InformationTheory Optimization ProbabilityTheory Set

namespace Papers.arxiv_2603_08651

/-! ### 1. Parametric Group Logarithm and Exponential Families -/

/-- The Tsallis generator $G_q(t)$, equal to $t$ at $q = 1$ and $(e^{(1-q)t} - 1) / (1 - q)$ for
$q \neq 1$. -/
def tsallisGen (q t : ℝ) : ℝ :=
  if q = 1 then t else (Real.exp ((1 - q) * t) - 1) / (1 - q)

lemma tsallisGen_def (q t : ℝ) :
    tsallisGen q t = if q = 1 then t else (Real.exp ((1 - q) * t) - 1) / (1 - q) := by rfl

@[simp, grind =]
lemma tsallisGen_one (t : ℝ) : tsallisGen 1 t = t := by simp [tsallisGen_def]

lemma tsallisGen_of_ne_one {q : ℝ} (hq : q ≠ 1) (t : ℝ) :
    tsallisGen q t = (Real.exp ((1 - q) * t) - 1) / (1 - q) := by
  simp [tsallisGen_def, hq]

/-- The real-valued Tsallis $q$-logarithm $\log_q(x)$, equal to $\ln x$ at $q = 1$ and
$(x^{1-q} - 1) / (1 - q)$ for $q \neq 1$. -/
def tsallisLog (q x : ℝ) : ℝ :=
  if q = 1 then Real.log x else (x ^ (1 - q) - 1) / (1 - q)

lemma tsallisLog_def (q x : ℝ) :
    tsallisLog q x = if q = 1 then Real.log x else (x ^ (1 - q) - 1) / (1 - q) := by rfl

@[simp, grind =]
lemma tsallisLog_one (x : ℝ) : tsallisLog 1 x = Real.log x := by simp [tsallisLog_def]

lemma tsallisLog_of_ne_one {q : ℝ} (hq : q ≠ 1) (x : ℝ) :
    tsallisLog q x = (x ^ (1 - q) - 1) / (1 - q) := by
  simp [tsallisLog_def, hq]

/-- The real-valued Tsallis $q$-exponential $\exp_q(y) = [1 + (1-q)y]_+^{1/(1-q)}$, equal to
$e^y$ at $q = 1$. -/
def tsallisExp (q y : ℝ) : ℝ :=
  if q = 1 then Real.exp y else (max 0 (1 + (1 - q) * y)) ^ (1 - q)⁻¹

lemma tsallisExp_def (q y : ℝ) :
    tsallisExp q y = if q = 1 then Real.exp y else (max 0 (1 + (1 - q) * y)) ^ (1 - q)⁻¹ := by rfl

@[simp, grind =]
lemma tsallisExp_one (y : ℝ) : tsallisExp 1 y = Real.exp y := by simp [tsallisExp_def]

lemma tsallisExp_of_ne_one {q : ℝ} (hq : q ≠ 1) (y : ℝ) :
    tsallisExp q y = (max 0 (1 + (1 - q) * y)) ^ (1 - q)⁻¹ := by
  simp [tsallisExp_def, hq]

/-- The Kaniadakis generator $G_\kappa(t) = (e^{\kappa t} - e^{-\kappa t}) / (2\kappa)$, extended
by $t$ at $\kappa = 0$. -/
def kaniadakisGen (κ t : ℝ) : ℝ :=
  if κ = 0 then t else (Real.exp (κ * t) - Real.exp (-(κ * t))) / (2 * κ)

lemma kaniadakisGen_def (κ t : ℝ) :
    kaniadakisGen κ t =
      if κ = 0 then t else (Real.exp (κ * t) - Real.exp (-(κ * t))) / (2 * κ) := by rfl

@[simp, grind =]
lemma kaniadakisGen_zero (t : ℝ) : kaniadakisGen 0 t = t := by simp [kaniadakisGen_def]

lemma kaniadakisGen_of_ne_zero {κ : ℝ} (hκ : κ ≠ 0) (t : ℝ) :
    kaniadakisGen κ t = (Real.exp (κ * t) - Real.exp (-(κ * t))) / (2 * κ) := by
  simp [kaniadakisGen_def, hκ]

/-- The Kaniadakis inverse generator $G_\kappa^{-1}(y) = \kappa^{-1} \mathrm{arsinh}(\kappa y)$,
extended by $y$ at $\kappa = 0$. -/
def kaniadakisInvGen (κ y : ℝ) : ℝ :=
  if κ = 0 then y else Real.arsinh (κ * y) / κ

lemma kaniadakisInvGen_def (κ y : ℝ) :
    kaniadakisInvGen κ y = if κ = 0 then y else Real.arsinh (κ * y) / κ := by rfl

@[simp, grind =]
lemma kaniadakisInvGen_zero (y : ℝ) : kaniadakisInvGen 0 y = y := by
  simp [kaniadakisInvGen_def]

lemma kaniadakisInvGen_of_ne_zero {κ : ℝ} (hκ : κ ≠ 0) (y : ℝ) :
    kaniadakisInvGen κ y = Real.arsinh (κ * y) / κ := by
  simp [kaniadakisInvGen_def, hκ]

/-- The Kaniadakis $\kappa$-logarithm $\log_\kappa(x) = (x^\kappa - x^{-\kappa}) / (2\kappa)$,
extended by $\ln x$ at $\kappa = 0$. -/
def kaniadakisLog (κ x : ℝ) : ℝ :=
  if κ = 0 then Real.log x else (x ^ κ - x ^ (-κ)) / (2 * κ)

lemma kaniadakisLog_def (κ x : ℝ) :
    kaniadakisLog κ x = if κ = 0 then Real.log x else (x ^ κ - x ^ (-κ)) / (2 * κ) := by rfl

@[simp, grind =]
lemma kaniadakisLog_zero (x : ℝ) : kaniadakisLog 0 x = Real.log x := by
  simp [kaniadakisLog_def]

lemma kaniadakisLog_of_ne_zero {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) :
    kaniadakisLog κ x = (x ^ κ - x ^ (-κ)) / (2 * κ) := by
  simp [kaniadakisLog_def, hκ]

/-- The Kaniadakis $\kappa$-exponential
$\exp_\kappa(y) = (\sqrt{1 + \kappa^2 y^2} + \kappa y)^{1/\kappa}$, extended by $e^y$ at
$\kappa = 0$. -/
def kaniadakisExp (κ y : ℝ) : ℝ :=
  if κ = 0 then Real.exp y else (Real.sqrt (1 + κ ^ 2 * y ^ 2) + κ * y) ^ κ⁻¹

lemma kaniadakisExp_def (κ y : ℝ) :
    kaniadakisExp κ y =
      if κ = 0 then Real.exp y else (Real.sqrt (1 + κ ^ 2 * y ^ 2) + κ * y) ^ κ⁻¹ := by rfl

@[simp, grind =]
lemma kaniadakisExp_zero (y : ℝ) : kaniadakisExp 0 y = Real.exp y := by
  simp [kaniadakisExp_def]

lemma kaniadakisExp_of_ne_zero {κ : ℝ} (hκ : κ ≠ 0) (y : ℝ) :
    kaniadakisExp κ y = (Real.sqrt (1 + κ ^ 2 * y ^ 2) + κ * y) ^ κ⁻¹ := by
  simp [kaniadakisExp_def, hκ]

/-- The Kaniadakis group composition law
$\Phi_\kappa(u, v) = u \sqrt{1 + \kappa^2 v^2} + v \sqrt{1 + \kappa^2 u^2}$. -/
def kaniadakisCompLaw (κ u v : ℝ) : ℝ :=
  u * Real.sqrt (1 + κ ^ 2 * v ^ 2) + v * Real.sqrt (1 + κ ^ 2 * u ^ 2)

lemma kaniadakisCompLaw_def (κ u v : ℝ) :
    kaniadakisCompLaw κ u v =
      u * Real.sqrt (1 + κ ^ 2 * v ^ 2) + v * Real.sqrt (1 + κ ^ 2 * u ^ 2) := by rfl

/-- The Euler–Abel two-parameter generator $G_{a,b}(t) = (e^{at} - e^{bt}) / (a - b)$. -/
def eulerAbelGen (a b t : ℝ) : ℝ :=
  (Real.exp (a * t) - Real.exp (b * t)) / (a - b)

lemma eulerAbelGen_def (a b t : ℝ) :
    eulerAbelGen a b t = (Real.exp (a * t) - Real.exp (b * t)) / (a - b) := by rfl

/-- The Euler two-parameter generalized logarithm
$\log_{\mathrm{Euler}}(x) = (x^a - x^b) / (a - b)$. -/
def eulerLog (a b x : ℝ) : ℝ :=
  (x ^ a - x ^ b) / (a - b)

lemma eulerLog_def (a b x : ℝ) : eulerLog a b x = (x ^ a - x ^ b) / (a - b) := by rfl

/-- Tempesta's admissibility predicate for a generating function $\varphi : \mathbb{R} \to
\mathbb{R}$ with parameter bounds $l_a, l_\sigma \in (0, 1)$: $\varphi$ is smooth on $(0, 1)$,
continuous on $[0, 1)$, and satisfies the strict differential positivity condition on $[0, 1]$. -/
def IsTempestaAdmissible (l_a l_σ : ℝ) (φ : ℝ → ℝ) : Prop :=
  l_a ∈ Set.Ioo 0 1 ∧ l_σ ∈ Set.Ioo 0 1 ∧
    ContDiffOn ℝ (⊤ : ℕ∞) φ (Set.Ioo 0 1) ∧ ContinuousOn φ (Set.Ico 0 1) ∧
    ∀ a ∈ Set.Ioo 0 l_a, ∀ σ ∈ Set.Ioo 0 l_σ, ∀ x ∈ Set.Icc 0 1,
      0 < (1 - a * deriv φ (a * x ^ σ) -
        a ^ 2 * x ^ σ * (σ / (1 + σ)) * deriv (deriv φ) (a * x ^ σ)) / (1 - a * deriv φ a)

lemma isTempestaAdmissible_def (l_a l_σ : ℝ) (φ : ℝ → ℝ) :
    IsTempestaAdmissible l_a l_σ φ =
      (l_a ∈ Set.Ioo 0 1 ∧ l_σ ∈ Set.Ioo 0 1 ∧
        ContDiffOn ℝ (⊤ : ℕ∞) φ (Set.Ioo 0 1) ∧ ContinuousOn φ (Set.Ico 0 1) ∧
        ∀ a ∈ Set.Ioo 0 l_a, ∀ σ ∈ Set.Ioo 0 l_σ, ∀ x ∈ Set.Icc 0 1,
          0 < (1 - a * deriv φ (a * x ^ σ) -
            a ^ 2 * x ^ σ * (σ / (1 + σ)) * deriv (deriv φ) (a * x ^ σ)) /
              (1 - a * deriv φ a)) := by
  rfl

@[simp, grind =]
lemma isTempestaAdmissible_iff {l_a l_σ : ℝ} {φ : ℝ → ℝ} :
    IsTempestaAdmissible l_a l_σ φ ↔
      l_a ∈ Set.Ioo 0 1 ∧ l_σ ∈ Set.Ioo 0 1 ∧
        ContDiffOn ℝ (⊤ : ℕ∞) φ (Set.Ioo 0 1) ∧ ContinuousOn φ (Set.Ico 0 1) ∧
        ∀ a ∈ Set.Ioo 0 l_a, ∀ σ ∈ Set.Ioo 0 l_σ, ∀ x ∈ Set.Icc 0 1,
          0 < (1 - a * deriv φ (a * x ^ σ) -
            a ^ 2 * x ^ σ * (σ / (1 + σ)) * deriv (deriv φ) (a * x ^ σ)) /
              (1 - a * deriv φ a) := by rfl

/-- Tempesta's $\varphi$-deformed generalized logarithm
$\log_\varphi(x) = (1 - a \varphi'(a))^{-1} ((\varphi(a x^{-\sigma}) - x^{-\sigma})/\sigma +
(1 - \varphi(a))/\sigma)$. -/
def tempestaPhiLog (φ : ℝ → ℝ) (a σ x : ℝ) : ℝ :=
  (1 - a * deriv φ a)⁻¹ * ((φ (a * x ^ (-σ)) - x ^ (-σ)) / σ + (1 - φ a) / σ)

lemma tempestaPhiLog_def (φ : ℝ → ℝ) (a σ x : ℝ) :
    tempestaPhiLog φ a σ x =
      (1 - a * deriv φ a)⁻¹ * ((φ (a * x ^ (-σ)) - x ^ (-σ)) / σ + (1 - φ a) / σ) := by rfl

/-- Three-parameter Kaniadakis generalized logarithm $\log_{\kappa, r, \lambda}(x)$. -/
def kaniadakisThreeLog (κ r lam x : ℝ) : ℝ :=
  (lam ^ κ * x ^ (r + κ) - lam ^ (-κ) * x ^ (r - κ) - lam ^ κ + lam ^ (-κ)) /
    ((r + κ) * lam ^ κ - (r - κ) * lam ^ (-κ))

lemma kaniadakisThreeLog_def (κ r lam x : ℝ) :
    kaniadakisThreeLog κ r lam x =
      (lam ^ κ * x ^ (r + κ) - lam ^ (-κ) * x ^ (r - κ) - lam ^ κ + lam ^ (-κ)) /
        ((r + κ) * lam ^ κ - (r - κ) * lam ^ (-κ)) := by rfl

/-- Super-exponential generator $G_{\alpha,\gamma}^{\mathrm{sup}}(t) =
(1 - \alpha)(\exp(\mathcal{L}(t) / (\gamma (1 - \alpha))) - 1)$ built from the principal branch
`Real.lambertW` of the Lambert $W$ function. -/
def superExpGen (α γ t : ℝ) : ℝ :=
  (1 - α) * (Real.exp (Real.lambertW t / (γ * (1 - α))) - 1)

lemma superExpGen_def (α γ t : ℝ) :
    superExpGen α γ t = (1 - α) * (Real.exp (Real.lambertW t / (γ * (1 - α))) - 1) := by rfl

/-- Super-exponential group logarithm $\log_{\alpha,\gamma}^{\mathrm{sup}}(x) =
G_{\alpha,\gamma}^{\mathrm{sup}}(\ln x)$. -/
def superExpLog (α γ x : ℝ) : ℝ :=
  groupLog (superExpGen α γ) x

lemma superExpLog_def (α γ x : ℝ) :
    superExpLog α γ x = groupLog (superExpGen α γ) x := by rfl

/-- Super-exponential entropy functional
$S[p] = \lambda (\exp(\mathcal{L}(\ln(\sum_i p_i^\alpha) / (\gamma (1 - \alpha)))) - 1)$. -/
def superExpEntropy {n : ℕ} (lam α γ : ℝ) (p : Fin n → ℝ) : ℝ :=
  lam * (Real.exp (Real.lambertW (Real.log (∑ i : Fin n, (p i) ^ α) / (γ * (1 - α)))) - 1)

lemma superExpEntropy_def {n : ℕ} (lam α γ : ℝ) (p : Fin n → ℝ) :
    superExpEntropy lam α γ p =
      lam * (Real.exp (Real.lambertW (Real.log (∑ i : Fin n, (p i) ^ α) / (γ * (1 - α)))) - 1) := by
  rfl

/-- Odd-extended forward generator $\psi_\lambda(r)$ of the super-exponential composition law,
equal to $\lambda (\exp(\mathcal{L}(r)) - 1)$ for $r \ge 0$ and
$-\lambda (\exp(\mathcal{L}(-r)) - 1)$ for $r < 0$. -/
def superExpPsi (lam r : ℝ) : ℝ :=
  if 0 ≤ r then lam * (Real.exp (Real.lambertW r) - 1)
  else -lam * (Real.exp (Real.lambertW (-r)) - 1)

lemma superExpPsi_def (lam r : ℝ) :
    superExpPsi lam r =
      if 0 ≤ r then lam * (Real.exp (Real.lambertW r) - 1)
      else -lam * (Real.exp (Real.lambertW (-r)) - 1) := by rfl

/-- Odd-extended inverse generator $\psi_\lambda^{-1}(u)$ of the super-exponential composition law,
equal to $(1 + u / \lambda) \ln(1 + u / \lambda)$ for $u \ge 0$ and
$-(1 - u / \lambda) \ln(1 - u / \lambda)$ for $u < 0$. -/
def superExpPsiInv (lam u : ℝ) : ℝ :=
  if 0 ≤ u then (1 + u / lam) * Real.log (1 + u / lam)
  else -((1 - u / lam) * Real.log (1 - u / lam))

lemma superExpPsiInv_def (lam u : ℝ) :
    superExpPsiInv lam u =
      if 0 ≤ u then (1 + u / lam) * Real.log (1 + u / lam)
      else -((1 - u / lam) * Real.log (1 - u / lam)) := by rfl

/-- Global group composition law $\Phi_\lambda^{\mathrm{sup}}(u, v) =
\psi_\lambda(\psi_\lambda^{-1}(u) + \psi_\lambda^{-1}(v))$ on $\mathbb{R}$ associated with the
super-exponential entropy `superExpEntropy`. -/
def superExpCompLaw (lam u v : ℝ) : ℝ :=
  superExpPsi lam (superExpPsiInv lam u + superExpPsiInv lam v)

lemma superExpCompLaw_def (lam u v : ℝ) :
    superExpCompLaw lam u v =
      superExpPsi lam (superExpPsiInv lam u + superExpPsiInv lam v) := by rfl

/-- Stretched-exponential group logarithm
$\log_{\alpha,\gamma}(x) = (1 - \alpha) (\ln x / (1 - \alpha))^{1/\gamma}$. -/
def stretchedExpLog (α γ x : ℝ) : ℝ :=
  (1 - α) * (Real.log x / (1 - α)) ^ γ⁻¹

lemma stretchedExpLog_def (α γ x : ℝ) :
    stretchedExpLog α γ x = (1 - α) * (Real.log x / (1 - α)) ^ γ⁻¹ := by rfl

/-- Stretched-exponential group exponential
$\exp_{\alpha,\gamma}(y) = \exp((1 - \alpha) (y / (1 - \alpha))^\gamma)$. -/
def stretchedExp (α γ y : ℝ) : ℝ :=
  Real.exp ((1 - α) * (y / (1 - α)) ^ γ)

lemma stretchedExp_def (α γ y : ℝ) :
    stretchedExp α γ y = Real.exp ((1 - α) * (y / (1 - α)) ^ γ) := by rfl

/-- Stretched-exponential entropy functional
$S_{\alpha,\gamma}[p] = k (\ln(\sum_i p_i^\alpha) / (1 - \alpha))^{1/\gamma}$. -/
def stretchedExpEntropy {n : ℕ} (k α γ : ℝ) (p : Fin n → ℝ) : ℝ :=
  k * (Real.log (∑ i : Fin n, (p i) ^ α) / (1 - α)) ^ γ⁻¹

lemma stretchedExpEntropy_def {n : ℕ} (k α γ : ℝ) (p : Fin n → ℝ) :
    stretchedExpEntropy k α γ p =
      k * (Real.log (∑ i : Fin n, (p i) ^ α) / (1 - α)) ^ γ⁻¹ := by rfl

/-! ### 2. Separable Mirror Descent, Mirror Duality, GEG, DMD, and Chain Link Functions -/

/-- Separable potential function $F(w) = \sum_{i=1}^n h(w_i)$ on `EuclideanSpace ℝ (Fin n)`. -/
def separablePotential {n : ℕ} (h : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, h (w i)

lemma separablePotential_def {n : ℕ} (h : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    separablePotential h w = ∑ i : Fin n, h (w i) := by rfl

/-- Componentwise vector link map $f(w) = [f(w_1), \dots, f(w_n)]^\top$ on
`EuclideanSpace ℝ (Fin n)`. -/
def vecLink {n : ℕ} (f : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ f (w i)

lemma vecLink_def {n : ℕ} (f : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    vecLink f w = WithLp.toLp 2 fun i ↦ f (w i) := by rfl

@[simp, grind =]
lemma vecLink_apply {n : ℕ} (f : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecLink f w i = f (w i) := by rfl

/-- Componentwise Hadamard product $(u \odot v)_i = u_i v_i$ on `EuclideanSpace ℝ (Fin n)`. -/
def hadamardMul {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ u i * v i

lemma hadamardMul_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    hadamardMul u v = WithLp.toLp 2 fun i ↦ u i * v i := by rfl

@[simp, grind =]
lemma hadamardMul_apply {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hadamardMul u v i = u i * v i := by rfl

/-- Componentwise positive-part clipping $[w]_+ = [\max(0, w_1), \dots, \max(0, w_n)]^\top$. -/
def vecPosPart {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ max 0 (w i)

lemma vecPosPart_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    vecPosPart w = WithLp.toLp 2 fun i ↦ max 0 (w i) := by rfl

@[simp, grind =]
lemma vecPosPart_apply {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecPosPart w i = max 0 (w i) := by rfl

/-- $\ell_1$-norm $\|w\|_1 = \sum_{i=1}^n |w_i|$ of a vector in `EuclideanSpace ℝ (Fin n)`. -/
def l1Norm {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, |w i|

lemma l1Norm_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    l1Norm w = ∑ i : Fin n, |w i| := by rfl

/-- $\ell_1$-normalization $w \mapsto |w| / \|w\|_1$ onto the probability simplex when
$\|w\|_1 > 0$. -/
def l1Normalize {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ |w i| / l1Norm w

lemma l1Normalize_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    l1Normalize w = WithLp.toLp 2 fun i ↦ |w i| / l1Norm w := by rfl

@[simp, grind =]
lemma l1Normalize_apply {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    l1Normalize w i = |w i| / l1Norm w := by rfl

/-- Group-logarithm vector $\mathbf{log}_G(w) = [\log_G(w_1), \dots, \log_G(w_n)]^\top$. -/
def vecGroupLog {n : ℕ} (G : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  vecLink (groupLog G) w

lemma vecGroupLog_def {n : ℕ} (G : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    vecGroupLog G w = vecLink (groupLog G) w := by rfl

@[simp, grind =]
lemma vecGroupLog_apply {n : ℕ} (G : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecGroupLog G w i = groupLog G (w i) := by rfl

/-- Group-exponential vector
$\mathbf{exp}_{G^{-1}}(w) = [\exp_{G^{-1}}(w_1), \dots, \exp_{G^{-1}}(w_n)]^\top$. -/
def vecGroupExp {n : ℕ} (Ginv : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  vecLink (groupExp Ginv) w

lemma vecGroupExp_def {n : ℕ} (Ginv : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    vecGroupExp Ginv w = vecLink (groupExp Ginv) w := by rfl

@[simp, grind =]
lemma vecGroupExp_apply {n : ℕ} (Ginv : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecGroupExp Ginv w i = groupExp Ginv (w i) := by rfl

/-- Group-theoretical link function $f_G(w) = \mathbf{log}_G(w)$. -/
def groupLink {n : ℕ} (G : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  vecGroupLog G w

lemma groupLink_def {n : ℕ} (G : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    groupLink G w = vecGroupLog G w := by rfl

@[simp, grind =]
lemma groupLink_apply {n : ℕ} (G : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    groupLink G w i = groupLog G (w i) := by rfl

/-- Componentwise generalized $G$-product $(x \otimes_G u)_i =
\exp_{G^{-1}}(\log_G(x_i) + \log_G(u_i))$, so that
$x \otimes_G \mathbf{exp}_{G^{-1}}(y) = \mathbf{exp}_{G^{-1}}(\mathbf{log}_G(x) + y)$. -/
def vecGroupMul {n : ℕ} (G Ginv : ℝ → ℝ) (x u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ groupExp Ginv (groupLog G (x i) + groupLog G (u i))

lemma vecGroupMul_def {n : ℕ} (G Ginv : ℝ → ℝ) (x u : EuclideanSpace ℝ (Fin n)) :
    vecGroupMul G Ginv x u =
      WithLp.toLp 2 fun i ↦ groupExp Ginv (groupLog G (x i) + groupLog G (u i)) := by rfl

@[simp, grind =]
lemma vecGroupMul_apply {n : ℕ} (G Ginv : ℝ → ℝ) (x u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecGroupMul G Ginv x u i = groupExp Ginv (groupLog G (x i) + groupLog G (u i)) := by rfl

/-- Centered gradient $\nabla \widehat{L}(w) = g - \langle w, g \rangle \mathbf{1}$ associated with
weight vector $w$ and gradient $g = \nabla L(w)$. -/
def centeredGrad {n : ℕ} (w g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ g i - ⟪w, g⟫ * 1

lemma centeredGrad_def {n : ℕ} (w g : EuclideanSpace ℝ (Fin n)) :
    centeredGrad w g = WithLp.toLp 2 fun i ↦ g i - ⟪w, g⟫ * 1 := by rfl

@[simp, grind =]
lemma centeredGrad_apply {n : ℕ} (w g : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    centeredGrad w g i = g i - ⟪w, g⟫ := by
  simp [centeredGrad_def]

/-- Unnormalized explicit mirror descent update
$w_{t+1} = f^{(-1)}(f(w_t) - \eta g_t)$ with scalar link $f$ and inverse link $f^{(-1)}$. -/
def explicitMDStep {n : ℕ} (f finv : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  vecLink finv (vecLink f w - η • g)

lemma explicitMDStep_def {n : ℕ} (f finv : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) :
    explicitMDStep f finv η w g = vecLink finv (vecLink f w - η • g) := by rfl

@[simp, grind =]
lemma explicitMDStep_apply {n : ℕ} (f finv : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    explicitMDStep f finv η w g i = finv (f (w i) - η * g i) := by rfl

/-- Normalized explicit mirror descent update $\ell_1$-rescaled onto the simplex. -/
def normalizedMDStep {n : ℕ} (f finv : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  l1Normalize (explicitMDStep f finv η w g)

lemma normalizedMDStep_def {n : ℕ} (f finv : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) :
    normalizedMDStep f finv η w g = l1Normalize (explicitMDStep f finv η w g) := by rfl

/-- Unnormalized discrete mirrorless mirror descent (MMD) update
$[w_t - \eta\,\mathrm{diag}((f'(w_t))^{-1}) g_t]_+$. -/
def mmdStep {n : ℕ} (fDeriv : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ max 0 (w i - η * (fDeriv (w i))⁻¹ * g i)

lemma mmdStep_def {n : ℕ} (fDeriv : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) :
    mmdStep fDeriv η w g =
      WithLp.toLp 2 fun i ↦ max 0 (w i - η * (fDeriv (w i))⁻¹ * g i) := by rfl

@[simp, grind =]
lemma mmdStep_apply {n : ℕ} (fDeriv : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    mmdStep fDeriv η w g i = max 0 (w i - η * (fDeriv (w i))⁻¹ * g i) := by rfl

/-- Normalized discrete mirrorless mirror descent (MMD) update. -/
def normalizedMMDStep {n : ℕ} (fDeriv : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  l1Normalize (mmdStep fDeriv η w g)

lemma normalizedMMDStep_def {n : ℕ} (fDeriv : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) :
    normalizedMMDStep fDeriv η w g = l1Normalize (mmdStep fDeriv η w g) := by rfl

/-- Unnormalized Exponentiated Gradient (EGU) update $\exp(\ln w_t - \eta g_t)$. -/
def eguStep {n : ℕ} (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  explicitMDStep Real.log Real.exp η w g

lemma eguStep_def {n : ℕ} (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) :
    eguStep η w g = explicitMDStep Real.log Real.exp η w g := by rfl

/-- Normalized Exponentiated Gradient (EG) update
$w_{i, t+1} = w_{i, t} \exp(-\eta g_i) / \sum_j w_{j, t} \exp(-\eta g_j)$. -/
def egStep {n : ℕ} (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    w i * Real.exp (-η * g i) / ∑ j : Fin n, w j * Real.exp (-η * g j)

lemma egStep_def {n : ℕ} (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) :
    egStep η w g = WithLp.toLp 2 fun i ↦
      w i * Real.exp (-η * g i) / ∑ j : Fin n, w j * Real.exp (-η * g j) := by rfl

@[simp, grind =]
lemma egStep_apply {n : ℕ} (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    egStep η w g i =
      w i * Real.exp (-η * g i) / ∑ j : Fin n, w j * Real.exp (-η * g j) := by rfl

/-- Unnormalized Generalized Exponentiated Gradient (GEG) update
$\mathbf{exp}_{G^{-1}}(\mathbf{log}_G(w_t) - \eta \nabla \widehat{L}(w_t))$. -/
def gegStep {n : ℕ} (G Ginv : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  explicitMDStep (groupLog G) (groupExp Ginv) η w (centeredGrad w g)

lemma gegStep_def {n : ℕ} (G Ginv : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) :
    gegStep G Ginv η w g =
      explicitMDStep (groupLog G) (groupExp Ginv) η w (centeredGrad w g) := by rfl

@[simp, grind =]
lemma gegStep_apply {n : ℕ} (G Ginv : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    gegStep G Ginv η w g i =
      groupExp Ginv (groupLog G (w i) - η * centeredGrad w g i) := by rfl

/-- Normalized Generalized Exponentiated Gradient (GEG) update projected onto the unit simplex via
$\ell_1$-normalization. -/
def gegNormalizedStep {n : ℕ} (G Ginv : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  l1Normalize (gegStep G Ginv η w g)

lemma gegNormalizedStep_def {n : ℕ} (G Ginv : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) :
    gegNormalizedStep G Ginv η w g = l1Normalize (gegStep G Ginv η w g) := by rfl

/-- Scalar Dual Mirror Descent (DMD) two-branch update coordinate: uses the dual convex-link branch
$[\log_G(\exp_G(w_i) - \eta \hat{g}_i)]_+$ when $\exp_G(w_i) - \eta \hat{g}_i > 0$ (where
$\log_G$ is defined on $(0, \infty)$), and falls back to the primal GEG branch
$\exp_G(\log_G(w_i) - \eta \hat{g}_i)$ otherwise. -/
def dmdCoordStep (logG expG : ℝ → ℝ) (η w_i gHat_i : ℝ) : ℝ :=
  if 0 < expG w_i - η * gHat_i then max 0 (logG (expG w_i - η * gHat_i))
  else expG (logG w_i - η * gHat_i)

lemma dmdCoordStep_def (logG expG : ℝ → ℝ) (η w_i gHat_i : ℝ) :
    dmdCoordStep logG expG η w_i gHat_i =
      if 0 < expG w_i - η * gHat_i then max 0 (logG (expG w_i - η * gHat_i))
      else expG (logG w_i - η * gHat_i) := by rfl

/-- Unnormalized Dual Mirror Descent (DMD) vector update using centered gradients. -/
def dmdStep {n : ℕ} (logG expG : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ dmdCoordStep logG expG η (w i) (centeredGrad w g i)

lemma dmdStep_def {n : ℕ} (logG expG : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) :
    dmdStep logG expG η w g =
      WithLp.toLp 2 fun i ↦ dmdCoordStep logG expG η (w i) (centeredGrad w g i) := by rfl

@[simp, grind =]
lemma dmdStep_apply {n : ℕ} (logG expG : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    dmdStep logG expG η w g i = dmdCoordStep logG expG η (w i) (centeredGrad w g i) := by rfl

/-- Normalized Dual Mirror Descent (DMD) vector update $\ell_1$-rescaled onto the simplex. -/
def dmdNormalizedStep {n : ℕ} (logG expG : ℝ → ℝ) (η : ℝ) (w g : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  l1Normalize (dmdStep logG expG η w g)

lemma dmdNormalizedStep_def {n : ℕ} (logG expG : ℝ → ℝ) (η : ℝ)
    (w g : EuclideanSpace ℝ (Fin n)) :
    dmdNormalizedStep logG expG η w g = l1Normalize (dmdStep logG expG η w g) := by rfl

/-- Scalar chain group logarithm associated with a list of generator–inverse pairs
$[(G_1, G_2^{-1}), \dots, (G_{2m-1}, G_{2m}^{-1})]$, representing
$(\log_{G_1} \circ \exp_{G_2} \circ \cdots \circ \log_{G_{2m-1}} \circ \exp_{G_{2m}} \circ
\ln)(x)$. -/
def chainGroupLog : List ((ℝ → ℝ) × (ℝ → ℝ)) → ℝ → ℝ
  | [], x => Real.log x
  | (G, Ginv) :: rest, x => groupLog G (groupExp Ginv (chainGroupLog rest x))

@[simp, grind =]
lemma chainGroupLog_nil (x : ℝ) : chainGroupLog [] x = Real.log x := by rfl

@[simp, grind =]
lemma chainGroupLog_cons (G Ginv : ℝ → ℝ) (rest : List ((ℝ → ℝ) × (ℝ → ℝ))) (x : ℝ) :
    chainGroupLog ((G, Ginv) :: rest) x =
      groupLog G (groupExp Ginv (chainGroupLog rest x)) := by rfl

/-- Alternating composite generator
$\chi = G_1 \circ G_2^{-1} \circ \cdots \circ G_{2m-1} \circ G_{2m}^{-1}$ of a chain link
function. -/
def chainComp : List ((ℝ → ℝ) × (ℝ → ℝ)) → ℝ → ℝ
  | [] => id
  | (G, Ginv) :: rest => G ∘ Ginv ∘ chainComp rest

@[simp, grind =]
lemma chainComp_nil : chainComp [] = id := by rfl

@[simp, grind =]
lemma chainComp_cons (G Ginv : ℝ → ℝ) (rest : List ((ℝ → ℝ) × (ℝ → ℝ))) :
    chainComp ((G, Ginv) :: rest) = G ∘ Ginv ∘ chainComp rest := by rfl

/-- Scalar chain group exponential associated with the inverse list
$[(G_1^{-1}, G_2), \dots, (G_{2m-1}^{-1}, G_{2m})]$, representing
$(\exp \circ \log_{G_{2m}} \circ \exp_{G_{2m-1}} \circ \cdots \circ \log_{G_2} \circ
\exp_{G_1})(y)$. -/
def chainGroupExp : List ((ℝ → ℝ) × (ℝ → ℝ)) → ℝ → ℝ
  | [], y => Real.exp y
  | (Ginv, G) :: rest, y => chainGroupExp rest (groupLog G (groupExp Ginv y))

@[simp, grind =]
lemma chainGroupExp_nil (y : ℝ) : chainGroupExp [] y = Real.exp y := by rfl

@[simp, grind =]
lemma chainGroupExp_cons (Ginv G : ℝ → ℝ) (rest : List ((ℝ → ℝ) × (ℝ → ℝ))) (y : ℝ) :
    chainGroupExp ((Ginv, G) :: rest) y =
      chainGroupExp rest (groupLog G (groupExp Ginv y)) := by rfl

/-- Alternating composite inverse generator
$\chi^{-1} = G_{2m} \circ G_{2m-1}^{-1} \circ \cdots \circ G_2 \circ G_1^{-1}$. -/
def chainInvComp : List ((ℝ → ℝ) × (ℝ → ℝ)) → ℝ → ℝ
  | [] => id
  | (Ginv, G) :: rest => chainInvComp rest ∘ G ∘ Ginv

@[simp, grind =]
lemma chainInvComp_nil : chainInvComp [] = id := by rfl

@[simp, grind =]
lemma chainInvComp_cons (Ginv G : ℝ → ℝ) (rest : List ((ℝ → ℝ) × (ℝ → ℝ))) :
    chainInvComp ((Ginv, G) :: rest) = chainInvComp rest ∘ G ∘ Ginv := by rfl

/-- Vector chain link function $f_{G_1, \dots, G_{2m}}(w)$ acting componentwise on
`EuclideanSpace ℝ (Fin n)`. -/
def vecChainLink {n : ℕ} (links : List ((ℝ → ℝ) × (ℝ → ℝ)))
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  vecLink (chainGroupLog links) w

lemma vecChainLink_def {n : ℕ} (links : List ((ℝ → ℝ) × (ℝ → ℝ)))
    (w : EuclideanSpace ℝ (Fin n)) :
    vecChainLink links w = vecLink (chainGroupLog links) w := by rfl

@[simp, grind =]
lemma vecChainLink_apply {n : ℕ} (links : List ((ℝ → ℝ) × (ℝ → ℝ)))
    (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecChainLink links w i = chainGroupLog links (w i) := by rfl

/-- Vector chain group exponential $f^{(-1)}_{G_1, \dots, G_{2m}}(w)$ acting componentwise on
`EuclideanSpace ℝ (Fin n)`. -/
def vecChainInvLink {n : ℕ} (invLinks : List ((ℝ → ℝ) × (ℝ → ℝ)))
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  vecLink (chainGroupExp invLinks) w

lemma vecChainInvLink_def {n : ℕ} (invLinks : List ((ℝ → ℝ) × (ℝ → ℝ)))
    (w : EuclideanSpace ℝ (Fin n)) :
    vecChainInvLink invLinks w = vecLink (chainGroupExp invLinks) w := by rfl

@[simp, grind =]
lemma vecChainInvLink_apply {n : ℕ} (invLinks : List ((ℝ → ℝ) × (ℝ → ℝ)))
    (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecChainInvLink invLinks w i = chainGroupExp invLinks (w i) := by rfl

/-- Unnormalized chain mirror descent update. -/
def chainMDStep {n : ℕ} (links invLinks : List ((ℝ → ℝ) × (ℝ → ℝ))) (η : ℝ)
    (w g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  explicitMDStep (chainGroupLog links) (chainGroupExp invLinks) η w g

lemma chainMDStep_def {n : ℕ} (links invLinks : List ((ℝ → ℝ) × (ℝ → ℝ))) (η : ℝ)
    (w g : EuclideanSpace ℝ (Fin n)) :
    chainMDStep links invLinks η w g =
      explicitMDStep (chainGroupLog links) (chainGroupExp invLinks) η w g := by rfl

/-- Normalized chain mirror descent update. -/
def chainNormalizedMDStep {n : ℕ} (links invLinks : List ((ℝ → ℝ) × (ℝ → ℝ))) (η : ℝ)
    (w g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  l1Normalize (chainMDStep links invLinks η w g)

lemma chainNormalizedMDStep_def {n : ℕ} (links invLinks : List ((ℝ → ℝ) × (ℝ → ℝ))) (η : ℝ)
    (w g : EuclideanSpace ℝ (Fin n)) :
    chainNormalizedMDStep links invLinks η w g =
      l1Normalize (chainMDStep links invLinks η w g) := by rfl

/-- Scalar Tsallis–Kaniadakis chain link function
$f_{q,\kappa}(x) = \log_q(\exp_\kappa(\ln x))$. -/
def tsallisKaniadakisLink (q κ x : ℝ) : ℝ :=
  tsallisLog q (kaniadakisExp κ (Real.log x))

lemma tsallisKaniadakisLink_def (q κ x : ℝ) :
    tsallisKaniadakisLink q κ x = tsallisLog q (kaniadakisExp κ (Real.log x)) := by rfl

/-- Scalar inverse Tsallis–Kaniadakis chain link function
$f_{q,\kappa}^{(-1)}(y) = \exp(\log_\kappa(\exp_q(y)))$. -/
def tsallisKaniadakisInvLink (q κ y : ℝ) : ℝ :=
  Real.exp (kaniadakisLog κ (tsallisExp q y))

lemma tsallisKaniadakisInvLink_def (q κ y : ℝ) :
    tsallisKaniadakisInvLink q κ y = Real.exp (kaniadakisLog κ (tsallisExp q y)) := by rfl

/-! ### 3. DMD and GEG Potentials, Curvatures, Condition Numbers, and Truncated Simplex -/

/-- Scalar Dual Mirror Descent (DMD) potential generator
$h_{\mathrm{DMD}, q}(w) = ([1 + (1-q)w]_+^{(2-q)/(1-q)} - 1) / (2 - q)$ whose derivative on
$[0, \infty)$ for $q \in (0, 1)$ is $\exp_q(w) = (1 + (1-q)w)^{1/(1-q)}$. -/
def dmdScalarPotential (q w : ℝ) : ℝ :=
  ((max 0 (1 + (1 - q) * w)) ^ ((2 - q) / (1 - q)) - 1) / (2 - q)

lemma dmdScalarPotential_def (q w : ℝ) :
    dmdScalarPotential q w =
      ((max 0 (1 + (1 - q) * w)) ^ ((2 - q) / (1 - q)) - 1) / (2 - q) := by rfl

/-- Separable DMD potential $F_{\mathrm{DMD}, q}(w) = \sum_{i=1}^n h_{\mathrm{DMD}, q}(w_i)$ on
`EuclideanSpace ℝ (Fin n)`. -/
def dmdPotential {n : ℕ} (q : ℝ) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  separablePotential (dmdScalarPotential q) w

lemma dmdPotential_def {n : ℕ} (q : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    dmdPotential q w = separablePotential (dmdScalarPotential q) w := by rfl

/-- DMD convex link vector
$\mathbf{f}_{\mathrm{DMD}, q}(w) = [\exp_q(w_1), \dots, \exp_q(w_n)]^\top$. -/
def dmdLink {n : ℕ} (q : ℝ) (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  vecLink (tsallisExp q) w

lemma dmdLink_def {n : ℕ} (q : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    dmdLink q w = vecLink (tsallisExp q) w := by rfl

@[simp, grind =]
lemma dmdLink_apply {n : ℕ} (q : ℝ) (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    dmdLink q w i = tsallisExp q (w i) := by rfl

/-- Local DMD scalar curvature $h''_{\mathrm{DMD}, q}(w) = (1 + (1-q)w)^{q/(1-q)}$. -/
def dmdCurvature (q w : ℝ) : ℝ :=
  (1 + (1 - q) * w) ^ (q / (1 - q))

lemma dmdCurvature_def (q w : ℝ) :
    dmdCurvature q w = (1 + (1 - q) * w) ^ (q / (1 - q)) := by rfl

/-- DMD strong convexity constant $\mu_F = \inf_{w \in [0, 1]} h''_{\mathrm{DMD}, q}(w)$. -/
def dmdStrongConvexity (q : ℝ) : ℝ :=
  sInf (dmdCurvature q '' Set.Icc 0 1)

lemma dmdStrongConvexity_def (q : ℝ) :
    dmdStrongConvexity q = sInf (dmdCurvature q '' Set.Icc 0 1) := by rfl

/-- DMD global smoothness constant $L_F = \sup_{w \in [0, 1]} h''_{\mathrm{DMD}, q}(w)$. -/
def dmdSmoothness (q : ℝ) : ℝ :=
  sSup (dmdCurvature q '' Set.Icc 0 1)

lemma dmdSmoothness_def (q : ℝ) :
    dmdSmoothness q = sSup (dmdCurvature q '' Set.Icc 0 1) := by rfl

/-- DMD potential condition number $\kappa_F = L_F / \mu_F$. -/
def dmdConditionNumber (q : ℝ) : ℝ :=
  dmdSmoothness q / dmdStrongConvexity q

lemma dmdConditionNumber_def (q : ℝ) :
    dmdConditionNumber q = dmdSmoothness q / dmdStrongConvexity q := by rfl

/-- Scalar GEG potential generator
$h_{\mathrm{GEG}, q}(w) = (w^{2-q} - (2-q)w + (1-q)) / ((1-q)(2-q))$ for $q \in (0, 1)$,
continuous on $[0, \infty)$ with derivative $\log_q(w) = (w^{1-q} - 1)/(1 - q)$ on $(0, \infty)$. -/
def gegScalarPotential (q w : ℝ) : ℝ :=
  ((max 0 w) ^ (2 - q) - (2 - q) * w + (1 - q)) / ((1 - q) * (2 - q))

lemma gegScalarPotential_def (q w : ℝ) :
    gegScalarPotential q w =
      ((max 0 w) ^ (2 - q) - (2 - q) * w + (1 - q)) / ((1 - q) * (2 - q)) := by rfl

/-- Separable GEG potential $F_{\mathrm{GEG}, q}(w) = \sum_{i=1}^n h_{\mathrm{GEG}, q}(w_i)$ on
`EuclideanSpace ℝ (Fin n)`. -/
def gegPotential {n : ℕ} (q : ℝ) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  separablePotential (gegScalarPotential q) w

lemma gegPotential_def {n : ℕ} (q : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    gegPotential q w = separablePotential (gegScalarPotential q) w := by rfl

/-- GEG concave link vector
$\mathbf{f}_{\mathrm{GEG}, q}(w) = [\log_q(w_1), \dots, \log_q(w_n)]^\top$. -/
def gegLink {n : ℕ} (q : ℝ) (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  vecLink (tsallisLog q) w

lemma gegLink_def {n : ℕ} (q : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    gegLink q w = vecLink (tsallisLog q) w := by rfl

@[simp, grind =]
lemma gegLink_apply {n : ℕ} (q : ℝ) (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gegLink q w i = tsallisLog q (w i) := by rfl

/-- Local GEG scalar curvature $h''_{\mathrm{GEG}, q}(w) = w^{-q}$ for $w > 0$. -/
def gegCurvature (q w : ℝ) : ℝ :=
  w ^ (-q)

lemma gegCurvature_def (q w : ℝ) : gegCurvature q w = w ^ (-q) := by rfl

/-- GEG strong convexity constant $\mu_F = \inf_{w \in (0, 1]} h''_{\mathrm{GEG}, q}(w)$. -/
def gegStrongConvexity (q : ℝ) : ℝ :=
  sInf (gegCurvature q '' Set.Ioc 0 1)

lemma gegStrongConvexity_def (q : ℝ) :
    gegStrongConvexity q = sInf (gegCurvature q '' Set.Ioc 0 1) := by rfl

/-- Truncated probability simplex
$\Delta_n^\delta = \{w \in \Delta_n \mid \forall i,\, \delta \le w_i\}$ inside
`EuclideanSpace ℝ (Fin n)`. -/
def truncatedSimplex (n : ℕ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w ∈ Optimization.stdSimplex (Fin n) | ∀ i : Fin n, δ ≤ w i}

lemma truncatedSimplex_def (n : ℕ) (δ : ℝ) :
    truncatedSimplex n δ = {w ∈ Optimization.stdSimplex (Fin n) | ∀ i : Fin n, δ ≤ w i} := by rfl

@[simp, grind =]
lemma mem_truncatedSimplex_iff {n : ℕ} {δ : ℝ} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ truncatedSimplex n δ ↔
      w ∈ Optimization.stdSimplex (Fin n) ∧ ∀ i : Fin n, δ ≤ w i := by rfl

/-- GEG smoothness constant $L_F(\delta) = \sup_{w \in [\delta, 1]} h''_{\mathrm{GEG}, q}(w)$ on
the truncated interval $[\delta, 1]$. -/
def gegTruncatedSmoothness (q δ : ℝ) : ℝ :=
  sSup (gegCurvature q '' Set.Icc δ 1)

lemma gegTruncatedSmoothness_def (q δ : ℝ) :
    gegTruncatedSmoothness q δ = sSup (gegCurvature q '' Set.Icc δ 1) := by rfl

/-- GEG strong convexity constant
$\mu_F(\delta) = \inf_{w \in [\delta, 1]} h''_{\mathrm{GEG}, q}(w)$ on the truncated interval
$[\delta, 1]$. -/
def gegTruncatedStrongConvexity (q δ : ℝ) : ℝ :=
  sInf (gegCurvature q '' Set.Icc δ 1)

lemma gegTruncatedStrongConvexity_def (q δ : ℝ) :
    gegTruncatedStrongConvexity q δ = sInf (gegCurvature q '' Set.Icc δ 1) := by rfl

/-- GEG condition number $\kappa_F(\delta) = L_F(\delta) / \mu_F(\delta)$ on the truncated
simplex. -/
def gegTruncatedConditionNumber (q δ : ℝ) : ℝ :=
  gegTruncatedSmoothness q δ / gegTruncatedStrongConvexity q δ

lemma gegTruncatedConditionNumber_def (q δ : ℝ) :
    gegTruncatedConditionNumber q δ =
      gegTruncatedSmoothness q δ / gegTruncatedStrongConvexity q δ := by rfl

/-- Simplex-Constrained Quadratic Programming (SCQP) objective
$L(w) = \frac{1}{2} \langle w, Q w \rangle + \langle c, w \rangle$ on
`EuclideanSpace ℝ (Fin n)`. -/
def scqpObj {n : ℕ} (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (c w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪w, Q w⟫ + ⟪c, w⟫

lemma scqpObj_def {n : ℕ} (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (c w : EuclideanSpace ℝ (Fin n)) :
    scqpObj Q c w = (1 / 2 : ℝ) * ⟪w, Q w⟫ + ⟪c, w⟫ := by rfl

/-- Frank–Wolfe duality gap $g_{\mathrm{FW}}(w) = \langle w, g \rangle - \min_i g_i$ on the
nonempty simplex `Optimization.stdSimplex (Fin (n + 1))`. -/
def frankWolfeGap {n : ℕ} (w g : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ⟪w, g⟫ - Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (n + 1) ↦ g i)

lemma frankWolfeGap_def {n : ℕ} (w g : EuclideanSpace ℝ (Fin (n + 1))) :
    frankWolfeGap w g =
      ⟪w, g⟫ - Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (n + 1) ↦ g i) := by rfl

end Papers.arxiv_2603_08651
