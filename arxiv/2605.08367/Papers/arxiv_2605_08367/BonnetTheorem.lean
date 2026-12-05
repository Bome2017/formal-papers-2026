module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Maksimović, Velichka Milousheva,
   "Canonical parameters on marginally trapped surfaces in the Minkowski 4-space",
   arXiv:2605.08367 (v1), https://arxiv.org/abs/2605.08367. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2605_08367.BasicSystem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.ODE.Frobenius

/-!
# Bonnet-Type Fundamental Theorem for Marginally Trapped Surfaces in Minkowski 4-Space

This module formalizes the Bonnet-type existence and uniqueness theorem for marginally trapped
surfaces in $\mathbb{R}^4_1$ parametrized by principal parameters (Ganchev–Milousheva 2012,
Theorem 4.1, cited in Section 2 line 210 and Section 4 line 595 of `canpmts.tex`) under standard
Lean axioms, using the local Frobenius integrability theorem `TauCeti.Analysis.ODE.Frobenius`:

1. **Existence (`bonnet_exists_marginallyTrapped_of_basicSystem`)**: Given smooth functions
   $\sqrt{E}, \sqrt{G} > 0$, $\mu \neq 0$, and $\nu, \lambda, \gamma_1, \gamma_2, \beta_1, \beta_2$
   on an open domain $D \subseteq \mathbb{R}^2$ satisfying
   $(\sqrt{E})_v = -\sqrt{E}\sqrt{G}\gamma_1$, $(\sqrt{G})_u = -\sqrt{E}\sqrt{G}\gamma_2$, and
   the six Gauss–Codazzi–Ricci compatibility PDEs `SatisfiesBasicSystemOn`, there exists a smooth
   marginally trapped surface $z : I \times J \to \mathbb{R}^4_1$ on an open rectangle
   $p_0 \in I \times J \subseteq D$ parametrized by principal parameters whose metric and seven
   geometric functions match the prescribed data.
2. **Uniqueness (`bonnet_unique_of_principalParam`)**: Two marginally trapped surfaces on an open
   preconnected domain $U \subseteq \mathbb{R}^2$ in principal parameters with identical $E, G$ and
   seven geometric functions are congruent by a rigid motion of $\mathbb{R}^4_1$.

## Main declarations

- `Papers.arxiv_2605_08367.bonnet_exists_marginallyTrapped_of_basicSystem`
- `Papers.arxiv_2605_08367.bonnet_unique_of_principalParam`

## Source correspondence

- `canpmts.tex`, Section 2 (line 210) and Section 4 (line 595),
  citing G. Ganchev and V. Milousheva (2012), Theorem 4.1:
  - Existence part: `bonnet_exists_marginallyTrapped_of_basicSystem`
  - Uniqueness part: `bonnet_unique_of_principalParam`

## Formalization Notes

None.
-/

public section

open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2605_08367

section LinearPDE

private abbrev BonnetState : Type := Fin 5 → Minkowski31
private abbrev Mat5 : Type := Fin 5 → Fin 5 → ℝ
private abbrev Mat4 : Type := Fin 4 → Fin 4 → ℝ

private def mkState (z x y n₁ n₂ : Minkowski31) : BonnetState := fun i ↦
  match i.val with
  | 0 => z
  | 1 => x
  | 2 => y
  | 3 => n₁
  | _ => n₂

private noncomputable def pairCLM {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] :
    (W × W) →L[ℝ] ((ℝ × ℝ) →L[ℝ] W) :=
  ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) W (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
    (ContinuousLinearMap.fst ℝ W W)) +
  ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) W (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
    (ContinuousLinearMap.snd ℝ W W))

private lemma pairCLM_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a b : W) (d : ℝ × ℝ) : pairCLM (a, b) d = d.1 • a + d.2 • b := rfl

private lemma hasFDerivAt_pairCLM_of_differentiableAt {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {u : ℝ × ℝ → W} {p : ℝ × ℝ} (hu : DifferentiableAt ℝ u p) :
    HasFDerivAt u (pairCLM (partialU u p, partialV u p)) p := by
  have hL : fderiv ℝ u p = pairCLM (partialU u p, partialV u p) :=
    ContinuousLinearMap.ext fun d ↦ by
      rw [hasFDerivAt_apply_eq_partialU_add_partialV hu.hasFDerivAt, pairCLM_apply]
  exact hL ▸ hu.hasFDerivAt

private lemma partialU_pi_apply {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {u : ℝ × ℝ → (ι → V)} {p : ℝ × ℝ} (hu : DifferentiableAt ℝ u p) (i : ι) :
    partialU u p i = partialU (fun q ↦ u q i) p := by
  have hcomp : HasFDerivAt (fun q ↦ u q i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ V) i).comp (fderiv ℝ u p)) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ V) i).hasFDerivAt.comp p hu.hasFDerivAt
  rw [partialU_eq_of_hasFDerivAt hu.hasFDerivAt, partialU_eq_of_hasFDerivAt hcomp]; rfl

private lemma partialV_pi_apply {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {u : ℝ × ℝ → (ι → V)} {p : ℝ × ℝ} (hu : DifferentiableAt ℝ u p) (i : ι) :
    partialV u p i = partialV (fun q ↦ u q i) p := by
  have hcomp : HasFDerivAt (fun q ↦ u q i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ V) i).comp (fderiv ℝ u p)) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ V) i).hasFDerivAt.comp p hu.hasFDerivAt
  rw [partialV_eq_of_hasFDerivAt hu.hasFDerivAt, partialV_eq_of_hasFDerivAt hcomp]; rfl

private noncomputable def linRHS {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A B : ℝ × ℝ → W →L[ℝ] W) (q : (ℝ × ℝ) × W) : (ℝ × ℝ) →L[ℝ] W :=
  pairCLM (A q.1 q.2, B q.1 q.2)

private lemma linRHS_apply_fst {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A B : ℝ × ℝ → W →L[ℝ] W) (p : ℝ × ℝ) (y : W) :
    linRHS A B (p, y) (1, 0) = A p y := by simp [linRHS, pairCLM_apply]

private lemma linRHS_apply_snd {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A B : ℝ × ℝ → W →L[ℝ] W) (p : ℝ × ℝ) (y : W) :
    linRHS A B (p, y) (0, 1) = B p y := by simp [linRHS, pairCLM_apply]

private lemma contDiffOn_linRHS {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A B : ℝ × ℝ → W →L[ℝ] W} {D : Set (ℝ × ℝ)}
    (hA : ContDiffOn ℝ ∞ A D) (hB : ContDiffOn ℝ ∞ B D) :
    ContDiffOn ℝ ∞ (linRHS A B) (D ×ˢ Set.univ) :=
  pairCLM.contDiff.comp_contDiffOn
    (((hA.comp (contDiffOn_fst (s := D ×ˢ Set.univ)) fun _ h ↦ h.1).clm_apply contDiffOn_snd).prodMk
      ((hB.comp (contDiffOn_fst (s := D ×ˢ Set.univ)) fun _ h ↦ h.1).clm_apply contDiffOn_snd))

private lemma isFrobeniusIntegrableAt_linRHS {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {A B : ℝ × ℝ → W →L[ℝ] W} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hA : ContDiffOn ℝ ∞ A D) (hB : ContDiffOn ℝ ∞ B D) {p : ℝ × ℝ} (hp : p ∈ D) (y : W)
    (hcomm : partialU B p y + B p (A p y) = partialV A p y + A p (B p y)) :
    TauCeti.IsFrobeniusIntegrableAt (linRHS A B) (p, y) := by
  have hdA := hasFDerivAt_pairCLM_of_differentiableAt
    ((hA.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp))
  have hdB := hasFDerivAt_pairCLM_of_differentiableAt
    ((hB.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp))
  have hfst : HasFDerivAt (Prod.fst : (ℝ × ℝ) × W → ℝ × ℝ)
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) W) (p, y) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : (ℝ × ℝ) × W → W)
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) W) (p, y) := hasFDerivAt_snd
  have h1 := (hdA.comp (p, y) hfst).clm_apply hsnd
  have h2 := (hdB.comp (p, y) hfst).clm_apply hsnd
  have hfd : HasFDerivAt (linRHS A B) _ (p, y) :=
    (pairCLM (W := W)).hasFDerivAt.comp (p, y) (h1.prodMk h2)
  have hF_eval : ∀ v w : ℝ × ℝ,
      fderiv ℝ (linRHS A B) (p, y) (v, linRHS A B (p, y) v) w =
        (w.1 * v.1) • (partialU A p y + A p (A p y)) +
        (w.1 * v.2) • (partialV A p y + A p (B p y)) +
        (w.2 * v.1) • (partialU B p y + B p (A p y)) +
        (w.2 * v.2) • (partialV B p y + B p (B p y)) := fun v w ↦ by
    rw [hfd.fderiv]
    simp [linRHS, pairCLM_apply, smul_add, smul_smul]
    abel
  rw [TauCeti.isFrobeniusIntegrableAt_iff]
  intro v w
  rw [hF_eval v w, hF_eval w v, hcomm]
  simp only [mul_comm w.1 v.1, mul_comm w.2 v.2, mul_comm w.1 v.2, mul_comm w.2 v.1]
  abel

private lemma eqOn_of_hasFDerivAt_on_isPreconnected {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ U) {f : (ℝ × ℝ) × W → (ℝ × ℝ) →L[ℝ] W}
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ Set.univ)) {u₁ u₂ : ℝ × ℝ → W}
    (hu₁ : ∀ p ∈ U, HasFDerivAt u₁ (f (p, u₁ p)) p)
    (hu₂ : ∀ p ∈ U, HasFDerivAt u₂ (f (p, u₂ p)) p) (h₀ : u₁ p₀ = u₂ p₀) :
    ∀ p ∈ U, u₁ p = u₂ p := by
  classical
  let S : Set (ℝ × ℝ) := {p ∈ U | u₁ p = u₂ p}
  let T : Set (ℝ × ℝ) := {p ∈ U | u₁ p ≠ u₂ p}
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun p hp ↦ by
    have hf1 : ContDiffAt ℝ 1 f (p, u₁ p) :=
      (hf.contDiffAt ((hU_open.prod isOpen_univ).mem_nhds ⟨hp.1, Set.mem_univ _⟩)).of_le (by simp)
    obtain ⟨K, s, hs, hLip⟩ := hf1.exists_lipschitzOnWith
    have hev₁ : ∀ᶠ q in 𝓝 p, HasFDerivAt u₁ (f (q, u₁ q)) q := by
      filter_upwards [hU_open.mem_nhds hp.1] with q hq using hu₁ q hq
    have hev₂ : ∀ᶠ q in 𝓝 p, HasFDerivAt u₂ (f (q, u₂ q)) q := by
      filter_upwards [hU_open.mem_nhds hp.1] with q hq using hu₂ q hq
    have heq := TauCeti.eventuallyEq_of_eventually_hasFDerivAt hs hLip hev₁ hev₂ hp.2
    filter_upwards [hU_open.mem_nhds hp.1, heq] with q hq hqe using ⟨hq, hqe⟩
  have hT_open : IsOpen T := isOpen_iff_mem_nhds.mpr fun p hp ↦ by
    have hne : ∀ᶠ q in 𝓝 p, u₁ q ≠ u₂ q :=
      ((hu₁ p hp.1).continuousAt.prodMk (hu₂ p hp.1).continuousAt).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds hp.2)
    filter_upwards [hU_open.mem_nhds hp.1, hne] with q hq hqne using ⟨hq, hqne⟩
  intro p hp
  by_contra hne
  have hsub : U ⊆ S ∪ T := fun q hq ↦
    if h : u₁ q = u₂ q then Or.inl ⟨hq, h⟩ else Or.inr ⟨hq, h⟩
  obtain ⟨q, -, hqS, hqT⟩ := hU_conn S T hS_open hT_open hsub ⟨p₀, hp₀, hp₀, h₀⟩ ⟨p, hp, hp, hne⟩
  exact hqT.2 hqS.2

private noncomputable def matCLM : Mat5 →L[ℝ] (BonnetState →L[ℝ] BonnetState) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ LinearMap.toContinuousLinearMap
        { toFun := fun y i ↦ ∑ j : Fin 5, M i j • y j
          map_add' := fun y₁ y₂ ↦ by ext i k; simp [Finset.sum_add_distrib, smul_add]
          map_smul' := fun c y ↦ by ext i k; simp [Finset.mul_sum, mul_left_comm] }
      map_add' := fun M₁ M₂ ↦ by ext y i k; simp [Finset.sum_add_distrib, add_smul]
      map_smul' := fun c M ↦ by ext y i k; simp [Finset.mul_sum, mul_assoc] }

private lemma matCLM_apply (M : Mat5) (y : BonnetState) (i : Fin 5) :
    matCLM M y i = ∑ j : Fin 5, M i j • y j := rfl

private lemma partialU_matCLM_comp {M : ℝ × ℝ → Mat5} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hM : ContDiffOn ℝ ∞ M D) {p : ℝ × ℝ} (hp : p ∈ D) (y : BonnetState) (i : Fin 5) :
    partialU (fun q ↦ matCLM (M q)) p y i =
      ∑ j : Fin 5, partialU (fun q ↦ M q i j) p • y j := by
  have hdM := (hM.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)
  have hcomp : HasFDerivAt (fun q ↦ matCLM (M q)) (matCLM.comp (fderiv ℝ M p)) p :=
    matCLM.hasFDerivAt.comp p hdM.hasFDerivAt
  rw [partialU_eq_of_hasFDerivAt hcomp, ContinuousLinearMap.comp_apply,
    ← partialU_eq_of_hasFDerivAt hdM.hasFDerivAt, matCLM_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdMi : DifferentiableAt ℝ (fun q ↦ M q i) p :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ Fin 5 → ℝ) i).hasFDerivAt.comp
      p hdM.hasFDerivAt).differentiableAt
  rw [partialU_pi_apply hdM i, partialU_pi_apply hdMi j]

private lemma partialV_matCLM_comp {M : ℝ × ℝ → Mat5} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hM : ContDiffOn ℝ ∞ M D) {p : ℝ × ℝ} (hp : p ∈ D) (y : BonnetState) (i : Fin 5) :
    partialV (fun q ↦ matCLM (M q)) p y i =
      ∑ j : Fin 5, partialV (fun q ↦ M q i j) p • y j := by
  have hdM := (hM.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)
  have hcomp : HasFDerivAt (fun q ↦ matCLM (M q)) (matCLM.comp (fderiv ℝ M p)) p :=
    matCLM.hasFDerivAt.comp p hdM.hasFDerivAt
  rw [partialV_eq_of_hasFDerivAt hcomp, ContinuousLinearMap.comp_apply,
    ← partialV_eq_of_hasFDerivAt hdM.hasFDerivAt, matCLM_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdMi : DifferentiableAt ℝ (fun q ↦ M q i) p :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ Fin 5 → ℝ) i).hasFDerivAt.comp
      p hdM.hasFDerivAt).differentiableAt
  rw [partialV_pi_apply hdM i, partialV_pi_apply hdMi j]

private lemma matCLM_comp_apply (M N : Mat5) (y : BonnetState) (i : Fin 5) :
    matCLM M (matCLM N y) i = ∑ k : Fin 5, (∑ j : Fin 5, M i j * N j k) • y k := by
  simp only [matCLM_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]

private lemma isFrobeniusIntegrableAt_matCLM {M N : ℝ × ℝ → Mat5} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hM : ContDiffOn ℝ ∞ M D) (hN : ContDiffOn ℝ ∞ N D)
    {p : ℝ × ℝ} (hp : p ∈ D)
    (hzc : ∀ i k : Fin 5,
      partialU (fun q ↦ N q i k) p + ∑ j : Fin 5, N p i j * M p j k =
      partialV (fun q ↦ M q i k) p + ∑ j : Fin 5, M p i j * N p j k)
    (y : BonnetState) :
    TauCeti.IsFrobeniusIntegrableAt (linRHS (fun q ↦ matCLM (M q)) (fun q ↦ matCLM (N q)))
      (p, y) := by
  have hMA : ContDiffOn ℝ ∞ (fun q ↦ matCLM (M q)) D := matCLM.contDiff.comp_contDiffOn hM
  have hNB : ContDiffOn ℝ ∞ (fun q ↦ matCLM (N q)) D := matCLM.contDiff.comp_contDiffOn hN
  refine isFrobeniusIntegrableAt_linRHS hD hMA hNB hp y ?_
  funext i
  change partialU (fun q ↦ matCLM (N q)) p y i + matCLM (N p) (matCLM (M p) y) i =
    partialV (fun q ↦ matCLM (M q)) p y i + matCLM (M p) (matCLM (N p) y) i
  rw [partialU_matCLM_comp hD hN hp, partialV_matCLM_comp hD hM hp, matCLM_comp_apply,
    matCLM_comp_apply, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← add_smul, ← add_smul, hzc i k]

end LinearPDE

section FrenetSystem

private def frenetMatU (sE ν lam μ γ₁ β₁ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Mat5 := fun i j ↦
  match i.val, j.val with
  | 0, 1 => sE p
  | 1, 2 => sE p * γ₁ p
  | 1, 3 => sE p * (1 + ν p)
  | 2, 1 => -(sE p * γ₁ p)
  | 2, 3 => sE p * lam p
  | 2, 4 => sE p * μ p
  | 3, 2 => sE p * μ p
  | 3, 3 => sE p * β₁ p
  | 4, 1 => sE p * (1 + ν p)
  | 4, 2 => sE p * lam p
  | 4, 4 => -(sE p * β₁ p)
  | _, _ => 0

private def frenetMatV (sG ν lam μ γ₂ β₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Mat5 := fun i j ↦
  match i.val, j.val with
  | 0, 2 => sG p
  | 1, 2 => -(sG p * γ₂ p)
  | 1, 3 => sG p * lam p
  | 1, 4 => sG p * μ p
  | 2, 1 => sG p * γ₂ p
  | 2, 3 => sG p * (1 - ν p)
  | 3, 1 => sG p * μ p
  | 3, 3 => sG p * β₂ p
  | 4, 1 => sG p * lam p
  | 4, 2 => sG p * (1 - ν p)
  | 4, 4 => -(sG p * β₂ p)
  | _, _ => 0

private noncomputable def frenetRHS (sE sG ν lam μ γ₁ γ₂ β₁ β₂ : ℝ × ℝ → ℝ) :
    (ℝ × ℝ) × BonnetState → (ℝ × ℝ) →L[ℝ] BonnetState :=
  linRHS (fun q ↦ matCLM (frenetMatU sE ν lam μ γ₁ β₁ q))
    (fun q ↦ matCLM (frenetMatV sG ν lam μ γ₂ β₂ q))

private lemma contDiffOn_frenetMatU {D : Set (ℝ × ℝ)} {sE ν lam μ γ₁ β₁ : ℝ × ℝ → ℝ}
    (hsE : ContDiffOn ℝ ∞ sE D) (hν : ContDiffOn ℝ ∞ ν D) (hlam : ContDiffOn ℝ ∞ lam D)
    (hμ : ContDiffOn ℝ ∞ μ D) (hγ₁ : ContDiffOn ℝ ∞ γ₁ D) (hβ₁ : ContDiffOn ℝ ∞ β₁ D) :
    ContDiffOn ℝ ∞ (frenetMatU sE ν lam μ γ₁ β₁) D :=
  contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [frenetMatU]
    all_goals first
      | exact contDiffOn_const | exact hsE | exact hsE.mul hγ₁ | exact (hsE.mul hγ₁).neg
      | exact hsE.mul (contDiffOn_const.add hν) | exact hsE.mul hlam | exact hsE.mul hμ
      | exact hsE.mul hβ₁ | exact (hsE.mul hβ₁).neg

private lemma contDiffOn_frenetMatV {D : Set (ℝ × ℝ)} {sG ν lam μ γ₂ β₂ : ℝ × ℝ → ℝ}
    (hsG : ContDiffOn ℝ ∞ sG D) (hν : ContDiffOn ℝ ∞ ν D) (hlam : ContDiffOn ℝ ∞ lam D)
    (hμ : ContDiffOn ℝ ∞ μ D) (hγ₂ : ContDiffOn ℝ ∞ γ₂ D) (hβ₂ : ContDiffOn ℝ ∞ β₂ D) :
    ContDiffOn ℝ ∞ (frenetMatV sG ν lam μ γ₂ β₂) D :=
  contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [frenetMatV]
    all_goals first
      | exact contDiffOn_const | exact hsG | exact hsG.mul hγ₂ | exact (hsG.mul hγ₂).neg
      | exact hsG.mul (contDiffOn_const.sub hν) | exact hsG.mul hlam | exact hsG.mul hμ
      | exact hsG.mul hβ₂ | exact (hsG.mul hβ₂).neg

private lemma frenetMat_zeroCurvature_rows012 {p : ℝ × ℝ}
    {sE sG ν lam μ γ₁ γ₂ β₁ β₂ : ℝ × ℝ → ℝ}
    (hsE_v : partialV sE p = -sE p * sG p * γ₁ p)
    (hsG_u : partialU sG p = -sE p * sG p * γ₂ p)
    (hγ : sG p * partialU γ₂ p + sE p * partialV γ₁ p =
      sE p * sG p * (2 * lam p * μ p + γ₁ p ^ 2 + γ₂ p ^ 2))
    (hlam_ν : sG p * partialU lam p - sE p * partialV ν p =
      sE p * sG p *
        (2 * lam p * γ₂ p - 2 * ν p * γ₁ p - lam p * β₁ p + (1 + ν p) * β₂ p))
    (hν_lam : sG p * partialU ν p + sE p * partialV lam p =
      sE p * sG p *
        (2 * lam p * γ₁ p + 2 * ν p * γ₂ p + (1 - ν p) * β₁ p - lam p * β₂ p))
    (hU_sGγ₂ : partialU (fun q ↦ sG q * γ₂ q) p =
      -sE p * sG p * γ₂ p ^ 2 + sG p * partialU γ₂ p)
    (hU_sGlam : partialU (fun q ↦ sG q * lam q) p =
      -sE p * sG p * γ₂ p * lam p + sG p * partialU lam p)
    (hU_sGμ : partialU (fun q ↦ sG q * μ q) p =
      sE p * sG p * (μ p * γ₂ p + μ p * β₁ p))
    (hU_sG1ν : partialU (fun q ↦ sG q * (1 - ν q)) p =
      -sE p * sG p * γ₂ p * (1 - ν p) - sG p * partialU ν p)
    (hV_sEγ₁ : partialV (fun q ↦ sE q * γ₁ q) p =
      -sE p * sG p * γ₁ p ^ 2 + sE p * partialV γ₁ p)
    (hV_sE1ν : partialV (fun q ↦ sE q * (1 + ν q)) p =
      -sE p * sG p * γ₁ p * (1 + ν p) + sE p * partialV ν p)
    (hV_sElam : partialV (fun q ↦ sE q * lam q) p =
      -sE p * sG p * γ₁ p * lam p + sE p * partialV lam p)
    (hV_sEμ : partialV (fun q ↦ sE q * μ q) p =
      sE p * sG p * (μ p * γ₁ p + μ p * β₂ p))
    (i : Fin 3) (k : Fin 5) :
    partialU (fun q ↦ frenetMatV sG ν lam μ γ₂ β₂ q i.castSucc.castSucc k) p +
      ∑ j : Fin 5, frenetMatV sG ν lam μ γ₂ β₂ p i.castSucc.castSucc j *
        frenetMatU sE ν lam μ γ₁ β₁ p j k =
    partialV (fun q ↦ frenetMatU sE ν lam μ γ₁ β₁ q i.castSucc.castSucc k) p +
      ∑ j : Fin 5, frenetMatU sE ν lam μ γ₁ β₁ p i.castSucc.castSucc j *
        frenetMatV sG ν lam μ γ₂ β₂ p j k := by
  rw [Fin.sum_univ_five, Fin.sum_univ_five]
  fin_cases i <;> fin_cases k
  · simp [frenetMatU, frenetMatV, partialU_const, partialV_const]
  · simp [frenetMatU, frenetMatV, partialU_const, hsE_v]; ring
  · simp [frenetMatU, frenetMatV, partialV_const, hsG_u]; ring
  · simp [frenetMatU, frenetMatV, partialU_const, partialV_const]; ring
  · simp [frenetMatU, frenetMatV, partialU_const, partialV_const]; ring
  · simp [frenetMatU, frenetMatV, partialU_const, partialV_const]
  · simp [frenetMatU, frenetMatV, partialU_const, partialV_const]; ring
  · simp [frenetMatU, frenetMatV, partialU_neg, hU_sGγ₂, hV_sEγ₁]; linear_combination -hγ
  · simp [frenetMatU, frenetMatV, hU_sGlam, hV_sE1ν]; linear_combination hlam_ν
  · simp [frenetMatU, frenetMatV, partialV_const, hU_sGμ]; ring
  · simp [frenetMatU, frenetMatV, partialU_const, partialV_const]
  · simp [frenetMatU, frenetMatV, partialV_neg, hU_sGγ₂, hV_sEγ₁]; linear_combination hγ
  · simp [frenetMatU, frenetMatV, partialU_const, partialV_const]; ring
  · simp [frenetMatU, frenetMatV, hU_sG1ν, hV_sElam]; linear_combination -hν_lam
  · simp [frenetMatU, frenetMatV, partialU_const, hV_sEμ]; ring

private lemma frenetMat_zeroCurvature_rows34 {p : ℝ × ℝ}
    {sE sG ν lam μ γ₁ γ₂ β₁ β₂ : ℝ × ℝ → ℝ}
    (hlam_ν : sG p * partialU lam p - sE p * partialV ν p =
      sE p * sG p *
        (2 * lam p * γ₂ p - 2 * ν p * γ₁ p - lam p * β₁ p + (1 + ν p) * β₂ p))
    (hν_lam : sG p * partialU ν p + sE p * partialV lam p =
      sE p * sG p *
        (2 * lam p * γ₁ p + 2 * ν p * γ₂ p + (1 - ν p) * β₁ p - lam p * β₂ p))
    (hβ : -sG p * partialU β₂ p + sE p * partialV β₁ p =
      sE p * sG p * (γ₁ p * β₁ p - γ₂ p * β₂ p + 2 * ν p * μ p))
    (hU_sGlam : partialU (fun q ↦ sG q * lam q) p =
      -sE p * sG p * γ₂ p * lam p + sG p * partialU lam p)
    (hU_sGμ : partialU (fun q ↦ sG q * μ q) p =
      sE p * sG p * (μ p * γ₂ p + μ p * β₁ p))
    (hU_sG1ν : partialU (fun q ↦ sG q * (1 - ν q)) p =
      -sE p * sG p * γ₂ p * (1 - ν p) - sG p * partialU ν p)
    (hU_sGβ₂ : partialU (fun q ↦ sG q * β₂ q) p =
      -sE p * sG p * γ₂ p * β₂ p + sG p * partialU β₂ p)
    (hV_sE1ν : partialV (fun q ↦ sE q * (1 + ν q)) p =
      -sE p * sG p * γ₁ p * (1 + ν p) + sE p * partialV ν p)
    (hV_sElam : partialV (fun q ↦ sE q * lam q) p =
      -sE p * sG p * γ₁ p * lam p + sE p * partialV lam p)
    (hV_sEμ : partialV (fun q ↦ sE q * μ q) p =
      sE p * sG p * (μ p * γ₁ p + μ p * β₂ p))
    (hV_sEβ₁ : partialV (fun q ↦ sE q * β₁ q) p =
      -sE p * sG p * γ₁ p * β₁ p + sE p * partialV β₁ p)
    (i : Fin 2) (k : Fin 5) :
    partialU (fun q ↦ frenetMatV sG ν lam μ γ₂ β₂ q (i.natAdd 3) k) p +
      ∑ j : Fin 5, frenetMatV sG ν lam μ γ₂ β₂ p (i.natAdd 3) j *
        frenetMatU sE ν lam μ γ₁ β₁ p j k =
    partialV (fun q ↦ frenetMatU sE ν lam μ γ₁ β₁ q (i.natAdd 3) k) p +
      ∑ j : Fin 5, frenetMatU sE ν lam μ γ₁ β₁ p (i.natAdd 3) j *
        frenetMatV sG ν lam μ γ₂ β₂ p j k := by
  rw [Fin.sum_univ_five, Fin.sum_univ_five]
  fin_cases i <;> fin_cases k
  · simp [frenetMatU, frenetMatV, partialU_const, partialV_const]
  · simp [frenetMatU, frenetMatV, partialV_const, hU_sGμ]; ring
  · simp [frenetMatU, frenetMatV, partialU_const, hV_sEμ]; ring
  · simp [frenetMatU, frenetMatV, hU_sGβ₂, hV_sEβ₁]; linear_combination -hβ
  · simp [frenetMatU, frenetMatV, partialU_const, partialV_const]
  · simp [frenetMatU, frenetMatV, partialU_const, partialV_const]
  · simp [frenetMatU, frenetMatV, hU_sGlam, hV_sE1ν]; linear_combination hlam_ν
  · simp [frenetMatU, frenetMatV, hU_sG1ν, hV_sElam]; linear_combination -hν_lam
  · simp [frenetMatU, frenetMatV, partialU_const, partialV_const]; ring
  · simp [frenetMatU, frenetMatV, partialU_neg, partialV_neg, hU_sGβ₂, hV_sEβ₁]
    linear_combination hβ

private lemma frenetMat_zeroCurvature {D : Set (ℝ × ℝ)} (hD : IsOpen D) {p : ℝ × ℝ} (hp : p ∈ D)
    {sE sG ν lam μ γ₁ γ₂ β₁ β₂ : ℝ × ℝ → ℝ}
    (hsE_cd : ContDiffOn ℝ ∞ sE D) (hsG_cd : ContDiffOn ℝ ∞ sG D)
    (hν_cd : ContDiffOn ℝ ∞ ν D) (hlam_cd : ContDiffOn ℝ ∞ lam D)
    (hμ_cd : ContDiffOn ℝ ∞ μ D) (hγ₁_cd : ContDiffOn ℝ ∞ γ₁ D)
    (hγ₂_cd : ContDiffOn ℝ ∞ γ₂ D) (hβ₁_cd : ContDiffOn ℝ ∞ β₁ D)
    (hβ₂_cd : ContDiffOn ℝ ∞ β₂ D)
    (hsE_pos : 0 < sE p) (hsG_pos : 0 < sG p)
    (hsE_v : partialV sE p = -sE p * sG p * γ₁ p)
    (hsG_u : partialU sG p = -sE p * sG p * γ₂ p)
    (hsys : SatisfiesBasicSystemOn sE sG ν lam μ γ₁ γ₂ β₁ β₂ D)
    (i k : Fin 5) :
    partialU (fun q ↦ frenetMatV sG ν lam μ γ₂ β₂ q i k) p +
      ∑ j : Fin 5, frenetMatV sG ν lam μ γ₂ β₂ p i j * frenetMatU sE ν lam μ γ₁ β₁ p j k =
    partialV (fun q ↦ frenetMatU sE ν lam μ γ₁ β₁ q i k) p +
      ∑ j : Fin 5, frenetMatU sE ν lam μ γ₁ β₁ p i j * frenetMatV sG ν lam μ γ₂ β₂ p j k := by
  have hsE_ne : sE p ≠ 0 := hsE_pos.ne'
  have hsG_ne : sG p ≠ 0 := hsG_pos.ne'
  obtain ⟨heq1, heq2, heq3, heq4, heq5, heq6⟩ := hsys p hp
  have hμ_u : partialU μ p = sE p * (2 * μ p * γ₂ p + μ p * β₁ p) := by
    rw [eq_div_iff hsE_ne] at heq1; linarith
  have hμ_v : partialV μ p = sG p * (2 * μ p * γ₁ p + μ p * β₂ p) := by
    rw [eq_div_iff hsG_ne] at heq2; linarith
  have hγ : sG p * partialU γ₂ p + sE p * partialV γ₁ p =
      sE p * sG p * (2 * lam p * μ p + γ₁ p ^ 2 + γ₂ p ^ 2) := by
    have h := congr_arg (fun t ↦ sE p * sG p * t) heq3; field_simp [hsE_ne, hsG_ne] at h; linarith
  have hlam_ν : sG p * partialU lam p - sE p * partialV ν p =
      sE p * sG p *
        (2 * lam p * γ₂ p - 2 * ν p * γ₁ p - lam p * β₁ p + (1 + ν p) * β₂ p) := by
    have h := congr_arg (fun t ↦ sE p * sG p * t) heq4; field_simp [hsE_ne, hsG_ne] at h; linarith
  have hν_lam : sG p * partialU ν p + sE p * partialV lam p =
      sE p * sG p *
        (2 * lam p * γ₁ p + 2 * ν p * γ₂ p + (1 - ν p) * β₁ p - lam p * β₂ p) := by
    have h := congr_arg (fun t ↦ sE p * sG p * t) heq5; field_simp [hsE_ne, hsG_ne] at h; linarith
  have hβ : -sG p * partialU β₂ p + sE p * partialV β₁ p =
      sE p * sG p * (γ₁ p * β₁ p - γ₂ p * β₂ p + 2 * ν p * μ p) := by
    have h := congr_arg (fun t ↦ sE p * sG p * t) heq6; field_simp [hsE_ne, hsG_ne] at h; linarith
  have dsE_v := differentiableAt_sliceV_of_contDiffOn hsE_cd hD hp
  have dsG_u := differentiableAt_sliceU_of_contDiffOn hsG_cd hD hp
  have dν_u := differentiableAt_sliceU_of_contDiffOn hν_cd hD hp
  have dν_v := differentiableAt_sliceV_of_contDiffOn hν_cd hD hp
  have dlam_u := differentiableAt_sliceU_of_contDiffOn hlam_cd hD hp
  have dlam_v := differentiableAt_sliceV_of_contDiffOn hlam_cd hD hp
  have dμ_u := differentiableAt_sliceU_of_contDiffOn hμ_cd hD hp
  have dμ_v := differentiableAt_sliceV_of_contDiffOn hμ_cd hD hp
  have dγ₁_v := differentiableAt_sliceV_of_contDiffOn hγ₁_cd hD hp
  have dγ₂_u := differentiableAt_sliceU_of_contDiffOn hγ₂_cd hD hp
  have dβ₁_v := differentiableAt_sliceV_of_contDiffOn hβ₁_cd hD hp
  have dβ₂_u := differentiableAt_sliceU_of_contDiffOn hβ₂_cd hD hp
  have hU_1sub : partialU (fun q ↦ 1 - ν q) p = -partialU ν p := by
    rw [partialU_sub (differentiableAt_const 1) dν_u, partialU_const, zero_sub]
  have hV_1add : partialV (fun q ↦ 1 + ν q) p = partialV ν p := by
    rw [partialV_add (differentiableAt_const 1) dν_v, partialV_const, zero_add]
  have hU_sGγ₂ : partialU (fun q ↦ sG q * γ₂ q) p =
      -sE p * sG p * γ₂ p ^ 2 + sG p * partialU γ₂ p := by
    rw [partialU_mul dsG_u dγ₂_u, hsG_u]; ring
  have hU_sGlam : partialU (fun q ↦ sG q * lam q) p =
      -sE p * sG p * γ₂ p * lam p + sG p * partialU lam p := by
    rw [partialU_mul dsG_u dlam_u, hsG_u]
  have hU_sGμ : partialU (fun q ↦ sG q * μ q) p =
      sE p * sG p * (μ p * γ₂ p + μ p * β₁ p) := by
    rw [partialU_mul dsG_u dμ_u, hsG_u, hμ_u]; ring
  have hU_sG1ν : partialU (fun q ↦ sG q * (1 - ν q)) p =
      -sE p * sG p * γ₂ p * (1 - ν p) - sG p * partialU ν p := by
    rw [partialU_mul dsG_u ((differentiableAt_const 1).sub dν_u), hsG_u, hU_1sub]; ring
  have hU_sGβ₂ : partialU (fun q ↦ sG q * β₂ q) p =
      -sE p * sG p * γ₂ p * β₂ p + sG p * partialU β₂ p := by
    rw [partialU_mul dsG_u dβ₂_u, hsG_u]
  have hV_sEγ₁ : partialV (fun q ↦ sE q * γ₁ q) p =
      -sE p * sG p * γ₁ p ^ 2 + sE p * partialV γ₁ p := by
    rw [partialV_mul dsE_v dγ₁_v, hsE_v]; ring
  have hV_sE1ν : partialV (fun q ↦ sE q * (1 + ν q)) p =
      -sE p * sG p * γ₁ p * (1 + ν p) + sE p * partialV ν p := by
    rw [partialV_mul dsE_v ((differentiableAt_const 1).add dν_v), hsE_v, hV_1add]
  have hV_sElam : partialV (fun q ↦ sE q * lam q) p =
      -sE p * sG p * γ₁ p * lam p + sE p * partialV lam p := by
    rw [partialV_mul dsE_v dlam_v, hsE_v]
  have hV_sEμ : partialV (fun q ↦ sE q * μ q) p =
      sE p * sG p * (μ p * γ₁ p + μ p * β₂ p) := by
    rw [partialV_mul dsE_v dμ_v, hsE_v, hμ_v]; ring
  have hV_sEβ₁ : partialV (fun q ↦ sE q * β₁ q) p =
      -sE p * sG p * γ₁ p * β₁ p + sE p * partialV β₁ p := by
    rw [partialV_mul dsE_v dβ₁_v, hsE_v]
  fin_cases i
  · exact frenetMat_zeroCurvature_rows012 hsE_v hsG_u hγ hlam_ν hν_lam
      hU_sGγ₂ hU_sGlam hU_sGμ hU_sG1ν hV_sEγ₁ hV_sE1ν hV_sElam hV_sEμ 0 k
  · exact frenetMat_zeroCurvature_rows012 hsE_v hsG_u hγ hlam_ν hν_lam
      hU_sGγ₂ hU_sGlam hU_sGμ hU_sG1ν hV_sEγ₁ hV_sE1ν hV_sElam hV_sEμ 1 k
  · exact frenetMat_zeroCurvature_rows012 hsE_v hsG_u hγ hlam_ν hν_lam
      hU_sGγ₂ hU_sGlam hU_sGμ hU_sG1ν hV_sEγ₁ hV_sE1ν hV_sElam hV_sEμ 2 k
  · exact frenetMat_zeroCurvature_rows34 hlam_ν hν_lam hβ
      hU_sGlam hU_sGμ hU_sG1ν hU_sGβ₂ hV_sE1ν hV_sElam hV_sEμ hV_sEβ₁ 0 k
  · exact frenetMat_zeroCurvature_rows34 hlam_ν hν_lam hβ
      hU_sGlam hU_sGμ hU_sG1ν hU_sGβ₂ hV_sE1ν hV_sElam hV_sEμ hV_sEβ₁ 1 k

end FrenetSystem

section GramPreservation

private def targetGram : Mat4 := fun i j ↦
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 3 => -1
  | 3, 2 => -1
  | _, _ => 0

private noncomputable def initialFrame : BonnetState :=
  mkState 0 ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 0, 1, 1] ![0, 0, -(1 / 2 : ℝ), 1 / 2]

private lemma initialFrame_gram (i j : Fin 4) :
    minkowski31Inner (initialFrame i.succ) (initialFrame j.succ) = targetGram i j := by
  fin_cases i <;> fin_cases j <;>
    simp [initialFrame, mkState, targetGram, minkowski31Inner_apply] <;> norm_num

private noncomputable def gramOp : Mat4 →L[ℝ] (Mat4 →L[ℝ] Mat4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun C ↦ LinearMap.toContinuousLinearMap
        { toFun := fun M i j ↦ ∑ k : Fin 4, C i k * M k j + ∑ k : Fin 4, C j k * M i k
          map_add' := fun M₁ M₂ ↦ by ext i j; simp [mul_add, Finset.sum_add_distrib]; ring
          map_smul' := fun c M ↦ by ext i j; simp [Finset.mul_sum, mul_left_comm, mul_add] }
      map_add' := fun C₁ C₂ ↦ by ext M i j; simp [add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun c C ↦ by ext M i j; simp [Finset.mul_sum, mul_assoc, mul_add] }

private lemma gramOp_apply (C M : Mat4) (i j : Fin 4) :
    gramOp C M i j = ∑ k : Fin 4, C i k * M k j + ∑ k : Fin 4, C j k * M i k := rfl

private def subMat4 (M : Mat5) : Mat4 := fun i j ↦ M i.succ j.succ

private lemma gramOp_frenetU_targetGram (sE ν lam μ γ₁ β₁ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    gramOp (subMat4 (frenetMatU sE ν lam μ γ₁ β₁ p)) targetGram = 0 := by
  ext i j
  rw [gramOp_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [subMat4, frenetMatU, targetGram]

private lemma gramOp_frenetV_targetGram (sG ν lam μ γ₂ β₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    gramOp (subMat4 (frenetMatV sG ν lam μ γ₂ β₂ p)) targetGram = 0 := by
  ext i j
  rw [gramOp_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [subMat4, frenetMatV, targetGram]

private lemma minkowski31Inner_sum_left (c : Fin 4 → ℝ) (v : Fin 4 → Minkowski31)
    (w : Minkowski31) :
    minkowski31Inner (∑ m : Fin 4, c m • v m) w =
      ∑ m : Fin 4, c m * minkowski31Inner (v m) w := by
  simp only [Fin.sum_univ_four, minkowski31Inner_add_left, minkowski31Inner_smul_left]

private lemma minkowski31Inner_sum_right (c : Fin 4 → ℝ) (v : Fin 4 → Minkowski31)
    (w : Minkowski31) :
    minkowski31Inner w (∑ m : Fin 4, c m • v m) =
      ∑ m : Fin 4, c m * minkowski31Inner w (v m) := by
  simp only [Fin.sum_univ_four, minkowski31Inner_add_right, minkowski31Inner_smul_right]

private lemma gram_eq_targetGram_of_frenet {R : Set (ℝ × ℝ)}
    (hR_open : IsOpen R) (hR_conn : IsPreconnected R) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ R)
    {sE sG ν lam μ γ₁ γ₂ β₁ β₂ : ℝ × ℝ → ℝ}
    (hsE_cd : ContDiffOn ℝ ∞ sE R) (hsG_cd : ContDiffOn ℝ ∞ sG R)
    (hν_cd : ContDiffOn ℝ ∞ ν R) (hlam_cd : ContDiffOn ℝ ∞ lam R)
    (hμ_cd : ContDiffOn ℝ ∞ μ R) (hγ₁_cd : ContDiffOn ℝ ∞ γ₁ R)
    (hγ₂_cd : ContDiffOn ℝ ∞ γ₂ R) (hβ₁_cd : ContDiffOn ℝ ∞ β₁ R)
    (hβ₂_cd : ContDiffOn ℝ ∞ β₂ R)
    {sol : ℝ × ℝ → BonnetState} (hsol_cd : ContDiffOn ℝ ∞ sol R)
    (hsol_pde : ∀ p ∈ R,
      HasFDerivAt sol (frenetRHS sE sG ν lam μ γ₁ γ₂ β₁ β₂ (p, sol p)) p)
    (hsol_init : sol p₀ = initialFrame) :
    ∀ p ∈ R, ∀ i j : Fin 4,
      minkowski31Inner (sol p i.succ) (sol p j.succ) = targetGram i j := by
  let A₄ : ℝ × ℝ → Mat4 := fun p ↦ subMat4 (frenetMatU sE ν lam μ γ₁ β₁ p)
  let B₄ : ℝ × ℝ → Mat4 := fun p ↦ subMat4 (frenetMatV sG ν lam μ γ₂ β₂ p)
  let Δ : ℝ × ℝ → Mat4 := fun p i j ↦
    minkowski31Inner (sol p i.succ) (sol p j.succ) - targetGram i j
  let G_RHS : (ℝ × ℝ) × Mat4 → (ℝ × ℝ) →L[ℝ] Mat4 :=
    linRHS (fun p ↦ gramOp (A₄ p)) (fun p ↦ gramOp (B₄ p))
  have hA₄_cd : ContDiffOn ℝ ∞ A₄ R :=
    contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦
      contDiffOn_pi.mp (contDiffOn_pi.mp
        (contDiffOn_frenetMatU hsE_cd hν_cd hlam_cd hμ_cd hγ₁_cd hβ₁_cd) i.succ) j.succ
  have hB₄_cd : ContDiffOn ℝ ∞ B₄ R :=
    contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦
      contDiffOn_pi.mp (contDiffOn_pi.mp
        (contDiffOn_frenetMatV hsG_cd hν_cd hlam_cd hμ_cd hγ₂_cd hβ₂_cd) i.succ) j.succ
  have hGRHS_cd : ContDiffOn ℝ ∞ G_RHS (R ×ˢ Set.univ) :=
    contDiffOn_linRHS (gramOp.contDiff.comp_contDiffOn hA₄_cd)
      (gramOp.contDiff.comp_contDiffOn hB₄_cd)
  have hΔ_cd : ContDiffOn ℝ ∞ Δ R := contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦
    (ContDiffOn.minkowski31Inner (contDiffOn_pi.mp hsol_cd i.succ)
      (contDiffOn_pi.mp hsol_cd j.succ)).sub contDiffOn_const
  have hΔ_pde : ∀ p ∈ R, HasFDerivAt Δ (G_RHS (p, Δ p)) p := fun p hp ↦ by
    have hdΔ := (hΔ_cd.contDiffAt (hR_open.mem_nhds hp)).differentiableAt (by simp)
    have hsol_d := (hsol_pde p hp).differentiableAt
    have hU_sol : ∀ k : Fin 4,
        partialU (fun q ↦ sol q k.succ) p = ∑ m : Fin 4, A₄ p k m • sol p m.succ := fun k ↦ by
      rw [← partialU_pi_apply hsol_d k.succ, partialU_eq_of_hasFDerivAt (hsol_pde p hp),
        frenetRHS, linRHS_apply_fst, matCLM_apply, Fin.sum_univ_succ]
      have h0 : frenetMatU sE ν lam μ γ₁ β₁ p k.succ 0 = 0 := by fin_cases k <;> rfl
      simp [A₄, subMat4, h0]
    have hV_sol : ∀ k : Fin 4,
        partialV (fun q ↦ sol q k.succ) p = ∑ m : Fin 4, B₄ p k m • sol p m.succ := fun k ↦ by
      rw [← partialV_pi_apply hsol_d k.succ, partialV_eq_of_hasFDerivAt (hsol_pde p hp),
        frenetRHS, linRHS_apply_snd, matCLM_apply, Fin.sum_univ_succ]
      have h0 : frenetMatV sG ν lam μ γ₂ β₂ p k.succ 0 = 0 := by fin_cases k <;> rfl
      simp [B₄, subMat4, h0]
    have hU_Δ : partialU Δ p = gramOp (A₄ p) (Δ p) := by
      ext i j
      have hdΔi : DifferentiableAt ℝ (fun q ↦ Δ q i) p :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ Fin 4 → ℝ) i).hasFDerivAt.comp
          p hdΔ.hasFDerivAt).differentiableAt
      have hdi := differentiableAt_sliceU_of_contDiffOn (contDiffOn_pi.mp hsol_cd i.succ) hR_open hp
      have hdj := differentiableAt_sliceU_of_contDiffOn (contDiffOn_pi.mp hsol_cd j.succ) hR_open hp
      rw [partialU_pi_apply hdΔ i, partialU_pi_apply hdΔi j]
      have hsub : partialU (fun q ↦ Δ q i j) p =
          minkowski31Inner (partialU (fun q ↦ sol q i.succ) p) (sol p j.succ) +
          minkowski31Inner (sol p i.succ) (partialU (fun q ↦ sol q j.succ) p) := by
        dsimp only [Δ]
        rw [partialU_sub (PseudoEuclidean.hasDerivAt_signedInner minkowski31Sign
            hdi.hasDerivAt hdj.hasDerivAt).differentiableAt (differentiableAt_const _),
          partialU_const, sub_zero, partialU_minkowski31Inner hdi hdj]
      have h0 : gramOp (A₄ p) targetGram i j = 0 := by rw [gramOp_frenetU_targetGram]; rfl
      rw [hsub, hU_sol i, hU_sol j, minkowski31Inner_sum_left, minkowski31Inner_sum_right]
      rw [gramOp_apply] at h0 ⊢; simp only [Δ, mul_sub, Finset.sum_sub_distrib]; linarith
    have hV_Δ : partialV Δ p = gramOp (B₄ p) (Δ p) := by
      ext i j
      have hdΔi : DifferentiableAt ℝ (fun q ↦ Δ q i) p :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ Fin 4 → ℝ) i).hasFDerivAt.comp
          p hdΔ.hasFDerivAt).differentiableAt
      have hdi := differentiableAt_sliceV_of_contDiffOn (contDiffOn_pi.mp hsol_cd i.succ) hR_open hp
      have hdj := differentiableAt_sliceV_of_contDiffOn (contDiffOn_pi.mp hsol_cd j.succ) hR_open hp
      rw [partialV_pi_apply hdΔ i, partialV_pi_apply hdΔi j]
      have hsub : partialV (fun q ↦ Δ q i j) p =
          minkowski31Inner (partialV (fun q ↦ sol q i.succ) p) (sol p j.succ) +
          minkowski31Inner (sol p i.succ) (partialV (fun q ↦ sol q j.succ) p) := by
        dsimp only [Δ]
        rw [partialV_sub (PseudoEuclidean.hasDerivAt_signedInner minkowski31Sign
            hdi.hasDerivAt hdj.hasDerivAt).differentiableAt (differentiableAt_const _),
          partialV_const, sub_zero, partialV_minkowski31Inner hdi hdj]
      have h0 : gramOp (B₄ p) targetGram i j = 0 := by rw [gramOp_frenetV_targetGram]; rfl
      rw [hsub, hV_sol i, hV_sol j, minkowski31Inner_sum_left, minkowski31Inner_sum_right]
      rw [gramOp_apply] at h0 ⊢; simp only [Δ, mul_sub, Finset.sum_sub_distrib]; linarith
    have hfd := hasFDerivAt_pairCLM_of_differentiableAt hdΔ
    rw [hU_Δ, hV_Δ] at hfd; exact hfd
  have h0_pde : ∀ p ∈ R, HasFDerivAt (fun _ : ℝ × ℝ ↦ (0 : Mat4)) (G_RHS (p, 0)) p := fun p _ ↦
    (ContinuousLinearMap.ext fun d ↦ by ext i j; simp [G_RHS, linRHS, pairCLM_apply] :
      G_RHS (p, 0) = 0) ▸ hasFDerivAt_const (0 : Mat4) p
  have hΔ_init : Δ p₀ = 0 := by
    ext i j; simp only [Δ, hsol_init, initialFrame_gram, sub_self]; rfl
  have hΔ_zero := eqOn_of_hasFDerivAt_on_isPreconnected hR_open hR_conn hp₀ hGRHS_cd
    hΔ_pde h0_pde hΔ_init
  intro p hp i j
  exact sub_eq_zero.mp (show Δ p i j = 0 by rw [hΔ_zero p hp]; rfl)

end GramPreservation

section BonnetExistence

/-- Bonnet-type existence theorem for marginally trapped surfaces in Minkowski 4-space:
smooth positive metric scales `sE, sG` and smooth geometric functions `ν, lam, μ, γ₁, γ₂, β₁, β₂`
with `μ ≠ 0` satisfying the metric derivative relations and the six Gauss–Codazzi–Ricci PDEs
`SatisfiesBasicSystemOn` on an open domain `D` are realized locally around any `p₀ ∈ D` by a
smooth marginally trapped surface `z` in principal parameters on an open rectangle `I ×ˢ J ⊆ D`. -/
theorem bonnet_exists_marginallyTrapped_of_basicSystem
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ D)
    {sE sG ν lam μ γ₁ γ₂ β₁ β₂ : ℝ × ℝ → ℝ}
    (hsE_cd : ContDiffOn ℝ ∞ sE D) (hsG_cd : ContDiffOn ℝ ∞ sG D)
    (hν_cd : ContDiffOn ℝ ∞ ν D) (hlam_cd : ContDiffOn ℝ ∞ lam D)
    (hμ_cd : ContDiffOn ℝ ∞ μ D) (hγ₁_cd : ContDiffOn ℝ ∞ γ₁ D)
    (hγ₂_cd : ContDiffOn ℝ ∞ γ₂ D) (hβ₁_cd : ContDiffOn ℝ ∞ β₁ D)
    (hβ₂_cd : ContDiffOn ℝ ∞ β₂ D)
    (hsE_pos : ∀ p ∈ D, 0 < sE p) (hsG_pos : ∀ p ∈ D, 0 < sG p)
    (hμ_ne : ∀ p ∈ D, μ p ≠ 0)
    (hsE_v : ∀ p ∈ D, partialV sE p = -sE p * sG p * γ₁ p)
    (hsG_u : ∀ p ∈ D, partialU sG p = -sE p * sG p * γ₂ p)
    (hsys : SatisfiesBasicSystemOn sE sG ν lam μ γ₁ γ₂ β₁ β₂ D) :
    ∃ (I J : Set ℝ) (z : ℝ × ℝ → Minkowski31),
      IsOpen I ∧ Convex ℝ I ∧ IsOpen J ∧ Convex ℝ J ∧
      p₀ ∈ I ×ˢ J ∧ I ×ˢ J ⊆ D ∧
      IsPrincipalParamOn z (I ×ˢ J) ∧
      ∀ p ∈ I ×ˢ J,
        firstFundE z p = sE p ^ 2 ∧
        firstFundG z p = sG p ^ 2 ∧
        geomNu z p = ν p ∧
        geomLambda z p = lam p ∧
        geomMu z p = μ p ∧
        geomGamma1 z p = γ₁ p ∧
        geomGamma2 z p = γ₂ p ∧
        geomBeta1 z p = β₁ p ∧
        geomBeta2 z p = β₂ p := by
  let M := frenetMatU sE ν lam μ γ₁ β₁
  let N := frenetMatV sG ν lam μ γ₂ β₂
  let F := frenetRHS sE sG ν lam μ γ₁ γ₂ β₁ β₂
  have hM_cd : ContDiffOn ℝ ∞ M D :=
    contDiffOn_frenetMatU hsE_cd hν_cd hlam_cd hμ_cd hγ₁_cd hβ₁_cd
  have hN_cd : ContDiffOn ℝ ∞ N D :=
    contDiffOn_frenetMatV hsG_cd hν_cd hlam_cd hμ_cd hγ₂_cd hβ₂_cd
  have hF_cd0 : ContDiffOn ℝ ∞ F (D ×ˢ Set.univ) :=
    contDiffOn_linRHS (matCLM.contDiff.comp_contDiffOn hM_cd)
      (matCLM.contDiff.comp_contDiffOn hN_cd)
  have hF_cd : ContDiffOn ℝ (((⊤ : ℕ∞) + 1 : ℕ∞) : ℕ∞ω) F (D ×ˢ Set.univ) := by
    simpa using hF_cd0
  have hs_nhds : D ×ˢ (Set.univ : Set BonnetState) ∈ 𝓝 (p₀, initialFrame) :=
    (hD.prod isOpen_univ).mem_nhds ⟨hp₀, Set.mem_univ _⟩
  have hint : ∀ᶠ q in 𝓝 (p₀, initialFrame), TauCeti.IsFrobeniusIntegrableAt F q := by
    filter_upwards [hs_nhds] with q hq
    exact isFrobeniusIntegrableAt_matCLM hD hM_cd hN_cd hq.1
      (frenetMat_zeroCurvature hD hq.1 hsE_cd hsG_cd hν_cd hlam_cd hμ_cd hγ₁_cd hγ₂_cd hβ₁_cd
        hβ₂_cd (hsE_pos q.1 hq.1) (hsG_pos q.1 hq.1) (hsE_v q.1 hq.1) (hsG_u q.1 hq.1) hsys) q.2
  obtain ⟨u, U, hU_open, hp₀U, hu_cd, hu₀, -, hu_sol⟩ :=
    TauCeti.exists_contDiffOn_solution_family_of_isFrobeniusIntegrableAt hF_cd hs_nhds hint
  let V : Set (ℝ × ℝ) := (fun p ↦ (p, initialFrame)) ⁻¹' U
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
    ((hU_open.preimage (continuous_id.prodMk continuous_const)).inter hD) p₀ ⟨hp₀U, hp₀⟩
  let I : Set ℝ := Set.Ioo (p₀.1 - r) (p₀.1 + r)
  let J : Set ℝ := Set.Ioo (p₀.2 - r) (p₀.2 + r)
  let R : Set (ℝ × ℝ) := I ×ˢ J
  have hR_open : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have hR_conn : IsPreconnected R := ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
  have hp₀R : p₀ ∈ R := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hR_ball : R ⊆ Metric.ball p₀ r := fun q hq ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (abs_sub_lt_iff.mpr ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩)
      (abs_sub_lt_iff.mpr ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩)
  have hR_V : R ⊆ V := fun q hq ↦ (hr_sub (hR_ball hq)).1
  have hR_D : R ⊆ D := fun q hq ↦ (hr_sub (hR_ball hq)).2
  let sol : ℝ × ℝ → BonnetState := fun p ↦ u (p, initialFrame)
  have hsol_cd : ContDiffOn ℝ ∞ sol R :=
    (show ContDiffOn ℝ ∞ u U by simpa using hu_cd).comp
      (contDiffOn_id.prodMk contDiffOn_const) fun _ hp ↦ hR_V hp
  have hsol_pde : ∀ p ∈ R, HasFDerivAt sol (F (p, sol p)) p :=
    fun p hp ↦ hu_sol (p, initialFrame) (hR_V hp)
  have hgram := gram_eq_targetGram_of_frenet hR_open hR_conn hp₀R
    (hsE_cd.mono hR_D) (hsG_cd.mono hR_D) (hν_cd.mono hR_D) (hlam_cd.mono hR_D)
    (hμ_cd.mono hR_D) (hγ₁_cd.mono hR_D) (hγ₂_cd.mono hR_D) (hβ₁_cd.mono hR_D)
    (hβ₂_cd.mono hR_D) hsol_cd hsol_pde hu₀
  let z : ℝ × ℝ → Minkowski31 := fun p ↦ sol p 0
  let x : ℝ × ℝ → Minkowski31 := fun p ↦ sol p 1
  let y : ℝ × ℝ → Minkowski31 := fun p ↦ sol p 2
  let n₁ : ℝ × ℝ → Minkowski31 := fun p ↦ sol p 3
  let n₂ : ℝ × ℝ → Minkowski31 := fun p ↦ sol p 4
  have hU_sol : ∀ p ∈ R, ∀ i : Fin 5,
      partialU (fun q ↦ sol q i) p = ∑ j : Fin 5, M p i j • sol p j := fun p hp i ↦ by
    rw [← partialU_pi_apply (hsol_pde p hp).differentiableAt i,
      partialU_eq_of_hasFDerivAt (hsol_pde p hp)]
    dsimp only [F, frenetRHS]; rw [linRHS_apply_fst, matCLM_apply]
  have hV_sol : ∀ p ∈ R, ∀ i : Fin 5,
      partialV (fun q ↦ sol q i) p = ∑ j : Fin 5, N p i j • sol p j := fun p hp i ↦ by
    rw [← partialV_pi_apply (hsol_pde p hp).differentiableAt i,
      partialV_eq_of_hasFDerivAt (hsol_pde p hp)]
    dsimp only [F, frenetRHS]; rw [linRHS_apply_snd, matCLM_apply]
  have hzu : ∀ p ∈ R, partialU z p = sE p • x p := fun p hp ↦ by
    simpa [z, x, M, frenetMatU, Fin.sum_univ_five] using hU_sol p hp 0
  have hzv : ∀ p ∈ R, partialV z p = sG p • y p := fun p hp ↦ by
    simpa [z, y, N, frenetMatV, Fin.sum_univ_five] using hV_sol p hp 0
  have hxu : ∀ p ∈ R, partialU x p = (sE p * γ₁ p) • y p + (sE p * (1 + ν p)) • n₁ p :=
    fun p hp ↦ by simpa [x, y, n₁, M, frenetMatU, Fin.sum_univ_five] using hU_sol p hp 1
  have hyu : ∀ p ∈ R, partialU y p =
      (-(sE p * γ₁ p)) • x p + (sE p * lam p) • n₁ p + (sE p * μ p) • n₂ p := fun p hp ↦ by
    simpa [x, y, n₁, n₂, M, frenetMatU, Fin.sum_univ_five, add_assoc] using hU_sol p hp 2
  have hyv : ∀ p ∈ R, partialV y p = (sG p * γ₂ p) • x p + (sG p * (1 - ν p)) • n₁ p :=
    fun p hp ↦ by simpa [x, y, n₁, N, frenetMatV, Fin.sum_univ_five] using hV_sol p hp 2
  have hn1u : ∀ p ∈ R, partialU n₁ p = (sE p * μ p) • y p + (sE p * β₁ p) • n₁ p :=
    fun p hp ↦ by simpa [y, n₁, M, frenetMatU, Fin.sum_univ_five] using hU_sol p hp 3
  have hn1v : ∀ p ∈ R, partialV n₁ p = (sG p * μ p) • x p + (sG p * β₂ p) • n₁ p :=
    fun p hp ↦ by simpa [x, n₁, N, frenetMatV, Fin.sum_univ_five] using hV_sol p hp 3
  have hE_eq : ∀ p ∈ R, firstFundE z p = sE p ^ 2 := fun p hp ↦ by
    rw [firstFundE_def, hzu p hp, minkowski31Inner_smul_left, minkowski31Inner_smul_right,
      show minkowski31Inner (x p) (x p) = 1 from hgram p hp 0 0]; ring
  have hF_eq : ∀ p ∈ R, firstFundF z p = 0 := fun p hp ↦ by
    rw [firstFundF_def, hzu p hp, hzv p hp, minkowski31Inner_smul_left,
      minkowski31Inner_smul_right, show minkowski31Inner (x p) (y p) = 0 from hgram p hp 0 1]; ring
  have hG_eq : ∀ p ∈ R, firstFundG z p = sG p ^ 2 := fun p hp ↦ by
    rw [firstFundG_def, hzv p hp, minkowski31Inner_smul_left, minkowski31Inner_smul_right,
      show minkowski31Inner (y p) (y p) = 1 from hgram p hp 1 1]; ring
  have hDisc_eq : ∀ p ∈ R, firstFundDisc z p = sE p ^ 2 * sG p ^ 2 := fun p hp ↦ by
    rw [firstFundDisc_def, hE_eq p hp, hF_eq p hp, hG_eq p hp]; ring
  have hSL : IsSpacelikeSurfaceOn z R :=
    ⟨hR_open, contDiffOn_pi.mp hsol_cd 0, fun p hp ↦
      ⟨hE_eq p hp ▸ sq_pos_of_pos (hsE_pos p (hR_D hp)),
       hDisc_eq p hp ▸ mul_pos (sq_pos_of_pos (hsE_pos p (hR_D hp)))
         (sq_pos_of_pos (hsG_pos p (hR_D hp)))⟩⟩
  have hsqrtE : ∀ p ∈ R, Real.sqrt (firstFundE z p) = sE p := fun p hp ↦ by
    rw [hE_eq p hp, Real.sqrt_sq (hsE_pos p (hR_D hp)).le]
  have hsqrtG : ∀ p ∈ R, Real.sqrt (firstFundG z p) = sG p := fun p hp ↦ by
    rw [hG_eq p hp, Real.sqrt_sq (hsG_pos p (hR_D hp)).le]
  have hgeomX : ∀ p ∈ R, geomX z p = x p := fun p hp ↦ by
    rw [geomX_def, hsqrtE p hp, hzu p hp, smul_smul, inv_mul_cancel₀ (hsE_pos p (hR_D hp)).ne',
      one_smul]
  have hgeomY : ∀ p ∈ R, geomY z p = y p := fun p hp ↦ by
    rw [geomY_def, hsqrtG p hp, hzv p hp, smul_smul, inv_mul_cancel₀ (hsG_pos p (hR_D hp)).ne',
      one_smul]
  have hn1_mem : ∀ p ∈ R, n₁ p ∈ normalSubspace z p := fun p hp ↦ by
    rw [mem_normalSubspace_iff, hzu p hp, hzv p hp, minkowski31Inner_smul_right,
      minkowski31Inner_smul_right, minkowski31Inner_comm (n₁ p) (x p),
      minkowski31Inner_comm (n₁ p) (y p),
      show minkowski31Inner (x p) (n₁ p) = 0 from hgram p hp 0 2,
      show minkowski31Inner (y p) (n₁ p) = 0 from hgram p hp 1 2]; simp
  have hn2_mem : ∀ p ∈ R, n₂ p ∈ normalSubspace z p := fun p hp ↦ by
    rw [mem_normalSubspace_iff, hzu p hp, hzv p hp, minkowski31Inner_smul_right,
      minkowski31Inner_smul_right, minkowski31Inner_comm (n₂ p) (x p),
      minkowski31Inner_comm (n₂ p) (y p),
      show minkowski31Inner (x p) (n₂ p) = 0 from hgram p hp 0 3,
      show minkowski31Inner (y p) (n₂ p) = 0 from hgram p hp 1 3]; simp
  have hnx : ∀ p ∈ R, normalProj z p (x p) = 0 := fun p hp ↦
    normalProj_eq_zero_of_mem_tangentSubspace (hSL.firstFundDisc_ne_zero hp) (by
      simpa [tangentEmbed_def, hzu p hp, smul_smul, inv_mul_cancel₀ (hsE_pos p (hR_D hp)).ne']
        using tangentEmbed_mem_tangentSubspace z p ((sE p)⁻¹, 0))
  have hny : ∀ p ∈ R, normalProj z p (y p) = 0 := fun p hp ↦
    normalProj_eq_zero_of_mem_tangentSubspace (hSL.firstFundDisc_ne_zero hp) (by
      simpa [tangentEmbed_def, hzv p hp, smul_smul, inv_mul_cancel₀ (hsG_pos p (hR_D hp)).ne']
        using tangentEmbed_mem_tangentSubspace z p (0, (sG p)⁻¹))
  have hσ11 : ∀ p ∈ R, secondFundForm z p (1, 0) (1, 0) = (sE p ^ 2 * (1 + ν p)) • n₁ p :=
    fun p hp ↦ by
      have heqU : partialU z =ᶠ[𝓝 p] fun q ↦ sE q • x q := by
        filter_upwards [hR_open.mem_nhds hp] with q hq using hzu q hq
      rw [secondFundForm_def]
      simp only [mul_one, mul_zero, add_zero, zero_smul, one_smul]
      rw [EventuallyEq.partialU_eq heqU,
        partialU_smul (differentiableAt_sliceU_of_contDiffOn (hsE_cd.mono hR_D) hR_open hp)
          (differentiableAt_sliceU_of_contDiffOn (contDiffOn_pi.mp hsol_cd 1) hR_open hp),
        hxu p hp, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hnx p hp, hny p hp,
        normalProj_eq_self_of_mem_normalSubspace (hn1_mem p hp)]
      simp only [smul_zero, zero_add, smul_smul]; congr 1; ring
  have hσ12 : ∀ p ∈ R, secondFundForm z p (1, 0) (0, 1) =
      (sE p * sG p * lam p) • n₁ p + (sE p * sG p * μ p) • n₂ p := fun p hp ↦ by
    have heqV : partialV z =ᶠ[𝓝 p] fun q ↦ sG q • y q := by
      filter_upwards [hR_open.mem_nhds hp] with q hq using hzv q hq
    rw [secondFundForm_def]
    simp only [mul_one, mul_zero, add_zero, zero_add, zero_smul, one_smul]
    rw [EventuallyEq.partialU_eq heqV,
      partialU_smul (differentiableAt_sliceU_of_contDiffOn (hsG_cd.mono hR_D) hR_open hp)
        (differentiableAt_sliceU_of_contDiffOn (contDiffOn_pi.mp hsol_cd 2) hR_open hp),
      hyu p hp, map_add, map_smul, map_smul, map_add, map_add, map_smul, map_smul, map_smul,
      hnx p hp, hny p hp, normalProj_eq_self_of_mem_normalSubspace (hn1_mem p hp),
      normalProj_eq_self_of_mem_normalSubspace (hn2_mem p hp)]
    simp only [smul_zero, zero_add, smul_add, smul_smul]; congr 1 <;> congr 1 <;> ring
  have hσ22 : ∀ p ∈ R, secondFundForm z p (0, 1) (0, 1) = (sG p ^ 2 * (1 - ν p)) • n₁ p :=
    fun p hp ↦ by
      have heqV : partialV z =ᶠ[𝓝 p] fun q ↦ sG q • y q := by
        filter_upwards [hR_open.mem_nhds hp] with q hq using hzv q hq
      rw [secondFundForm_def]
      simp only [mul_one, mul_zero, add_zero, zero_add, zero_smul, one_smul]
      rw [EventuallyEq.partialV_eq heqV,
        partialV_smul (differentiableAt_sliceV_of_contDiffOn (hsG_cd.mono hR_D) hR_open hp)
          (differentiableAt_sliceV_of_contDiffOn (contDiffOn_pi.mp hsol_cd 2) hR_open hp),
        hyv p hp, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hnx p hp, hny p hp,
        normalProj_eq_self_of_mem_normalSubspace (hn1_mem p hp)]
      simp only [smul_zero, zero_add, smul_smul]; congr 1; ring
  have hH_eq : ∀ p ∈ R, meanCurvatureVec z p = n₁ p := fun p hp ↦ by
    rw [meanCurvatureVec_def, hDisc_eq p hp, hE_eq p hp, hF_eq p hp, hG_eq p hp,
      hσ11 p hp, hσ22 p hp]
    simp only [mul_zero, zero_smul, sub_zero, smul_smul, ← add_smul]
    have hc : (2 * (sE p ^ 2 * sG p ^ 2))⁻¹ *
        (sG p ^ 2 * (sE p ^ 2 * (1 + ν p)) + sE p ^ 2 * (sG p ^ 2 * (1 - ν p))) = 1 := by
      field_simp [(hsE_pos p (hR_D hp)).ne', (hsG_pos p (hR_D hp)).ne']; ring
    rw [hc, one_smul]
  have hMT : IsMarginallyTrappedOn z R :=
    ⟨hSL, fun p hp ↦ ⟨fun h0 ↦ by
      have h12 : minkowski31Inner (n₁ p) (n₂ p) = -1 := hgram p hp 2 3
      rw [hH_eq p hp] at h0; rw [h0, minkowski31Inner_zero_left] at h12; norm_num at h12,
      by rw [hH_eq p hp]; exact hgram p hp 2 2⟩⟩
  have hPP : IsPrincipalParamOn z R :=
    ⟨hMT, fun p hp ↦ ⟨hF_eq p hp,
      by rw [hσ11 p hp, hH_eq p hp, minkowski31Inner_smul_left,
          show minkowski31Inner (n₁ p) (n₁ p) = 0 from hgram p hp 2 2, mul_zero],
      by rw [hσ22 p hp, hH_eq p hp, minkowski31Inner_smul_left,
          show minkowski31Inner (n₁ p) (n₁ p) = 0 from hgram p hp 2 2, mul_zero],
      by
        rw [hσ12 p hp, hH_eq p hp, minkowski31Inner_add_left, minkowski31Inner_smul_left,
          minkowski31Inner_smul_left, show minkowski31Inner (n₁ p) (n₁ p) = 0 from hgram p hp 2 2,
          minkowski31Inner_comm (n₂ p) (n₁ p),
          show minkowski31Inner (n₁ p) (n₂ p) = -1 from hgram p hp 2 3]
        have hmul : sE p * sG p * μ p ≠ 0 := mul_ne_zero
          (mul_ne_zero (hsE_pos p (hR_D hp)).ne' (hsG_pos p (hR_D hp)).ne') (hμ_ne p (hR_D hp))
        intro h0; apply hmul; linarith⟩⟩
  have hgeomN2 : ∀ p ∈ R, geomN2 z p = n₂ p := fun p hp ↦
    (hMT.eq_conjugateNullNormal_of_mem_normalSubspace hp (hn2_mem p hp)
      (hgram p hp 3 3) (by rw [hH_eq p hp]; exact hgram p hp 2 3)).symm
  refine ⟨I, J, z, isOpen_Ioo, convex_Ioo _ _, isOpen_Ioo, convex_Ioo _ _, hp₀R, hR_D, hPP, ?_⟩
  intro p hp
  have hsE_ne : sE p ≠ 0 := (hsE_pos p (hR_D hp)).ne'
  have hsG_ne : sG p ≠ 0 := (hsG_pos p (hR_D hp)).ne'
  have heqX : geomX z =ᶠ[𝓝 p] x := by
    filter_upwards [hR_open.mem_nhds hp] with q hq using hgeomX q hq
  have heqY : geomY z =ᶠ[𝓝 p] y := by
    filter_upwards [hR_open.mem_nhds hp] with q hq using hgeomY q hq
  have heqN1 : geomN1 z =ᶠ[𝓝 p] n₁ := by
    filter_upwards [hR_open.mem_nhds hp] with q hq using hH_eq q hq
  have hdxX : derivAlongX z (geomX z) p = γ₁ p • y p + (1 + ν p) • n₁ p := by
    rw [derivAlongX_def, hsqrtE p hp, EventuallyEq.partialU_eq heqX, hxu p hp,
      smul_add, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hsE_ne,
      one_mul, one_mul]
  have hdxY : derivAlongX z (geomY z) p = (-γ₁ p) • x p + lam p • n₁ p + μ p • n₂ p := by
    rw [derivAlongX_def, hsqrtE p hp, EventuallyEq.partialU_eq heqY, hyu p hp,
      smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    congr 1 <;> [congr 1; skip] <;> congr 1 <;> field_simp [hsE_ne]
  have hdyY : derivAlongY z (geomY z) p = γ₂ p • x p + (1 - ν p) • n₁ p := by
    rw [derivAlongY_def, hsqrtG p hp, EventuallyEq.partialV_eq heqY, hyv p hp,
      smul_add, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hsG_ne,
      one_mul, one_mul]
  have hdxN1 : derivAlongX z (geomN1 z) p = μ p • y p + β₁ p • n₁ p := by
    rw [derivAlongX_def, hsqrtE p hp, EventuallyEq.partialU_eq heqN1, hn1u p hp,
      smul_add, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hsE_ne,
      one_mul, one_mul]
  have hdyN1 : derivAlongY z (geomN1 z) p = μ p • x p + β₂ p • n₁ p := by
    rw [derivAlongY_def, hsqrtG p hp, EventuallyEq.partialV_eq heqN1, hn1v p hp,
      smul_add, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hsG_ne,
      one_mul, one_mul]
  have hxx : minkowski31Inner (x p) (x p) = 1 := hgram p hp 0 0
  have hyy : minkowski31Inner (y p) (y p) = 1 := hgram p hp 1 1
  have hxn1 : minkowski31Inner (x p) (n₁ p) = 0 := hgram p hp 0 2
  have hxn2 : minkowski31Inner (x p) (n₂ p) = 0 := hgram p hp 0 3
  have hyn1 : minkowski31Inner (y p) (n₁ p) = 0 := hgram p hp 1 2
  have hyn2 : minkowski31Inner (y p) (n₂ p) = 0 := hgram p hp 1 3
  have hn11 : minkowski31Inner (n₁ p) (n₁ p) = 0 := hgram p hp 2 2
  have hn12 : minkowski31Inner (n₁ p) (n₂ p) = -1 := hgram p hp 2 3
  have hn22 : minkowski31Inner (n₂ p) (n₂ p) = 0 := hgram p hp 3 3
  refine ⟨hE_eq p hp, hG_eq p hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [geomNu_def, hdxX, hgeomN2 p hp, minkowski31Inner_add_left, minkowski31Inner_smul_left,
      minkowski31Inner_smul_left, hyn2, hn12]; ring
  · rw [geomLambda_def, hdxY, hgeomN2 p hp, minkowski31Inner_add_left, minkowski31Inner_add_left,
      minkowski31Inner_smul_left, minkowski31Inner_smul_left, minkowski31Inner_smul_left,
      hxn2, hn12, hn22]; ring
  · rw [geomMu_def, hdxY, geomN1_def, hH_eq p hp, minkowski31Inner_add_left,
      minkowski31Inner_add_left, minkowski31Inner_smul_left, minkowski31Inner_smul_left,
      minkowski31Inner_smul_left, hxn1, hn11, minkowski31Inner_comm (n₂ p) (n₁ p), hn12]; ring
  · rw [geomGamma1_def, hdxX, hgeomY p hp, minkowski31Inner_add_left, minkowski31Inner_smul_left,
      minkowski31Inner_smul_left, hyy, minkowski31Inner_comm (n₁ p) (y p), hyn1]; ring
  · rw [geomGamma2_def, hdyY, hgeomX p hp, minkowski31Inner_add_left, minkowski31Inner_smul_left,
      minkowski31Inner_smul_left, hxx, minkowski31Inner_comm (n₁ p) (x p), hxn1]; ring
  · rw [geomBeta1_def, hdxN1, hgeomN2 p hp, minkowski31Inner_add_left, minkowski31Inner_smul_left,
      minkowski31Inner_smul_left, hyn2, hn12]; ring
  · rw [geomBeta2_def, hdyN1, hgeomN2 p hp, minkowski31Inner_add_left, minkowski31Inner_smul_left,
      minkowski31Inner_smul_left, hxn2, hn12]; ring

end BonnetExistence

section BonnetUniqueness

private noncomputable def frameIsoFwd (x₁ y₁ n₁₁ n₂₁ x₂ y₂ n₁₂ n₂₂ : Minkowski31) :
    Minkowski31 →ₗ[ℝ] Minkowski31 :=
  (minkowski31Bilin.flip x₁).smulRight x₂ +
  (minkowski31Bilin.flip y₁).smulRight y₂ -
  (minkowski31Bilin.flip n₂₁).smulRight n₁₂ -
  (minkowski31Bilin.flip n₁₁).smulRight n₂₂

private lemma frameIsoFwd_apply (x₁ y₁ n₁₁ n₂₁ x₂ y₂ n₁₂ n₂₂ w : Minkowski31) :
    frameIsoFwd x₁ y₁ n₁₁ n₂₁ x₂ y₂ n₁₂ n₂₂ w =
      minkowski31Inner w x₁ • x₂ + minkowski31Inner w y₁ • y₂ -
        minkowski31Inner w n₂₁ • n₁₂ - minkowski31Inner w n₁₁ • n₂₂ := rfl

private lemma frameIsoFwd_basis {U : Set (ℝ × ℝ)} {z : ℝ × ℝ → Minkowski31}
    (hz : IsPrincipalParamOn z U) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ U)
    (x₂ y₂ n₁₂ n₂₂ : Minkowski31) :
    let f := frameIsoFwd (geomX z p₀) (geomY z p₀) (geomN1 z p₀) (geomN2 z p₀) x₂ y₂ n₁₂ n₂₂
    f (geomX z p₀) = x₂ ∧ f (geomY z p₀) = y₂ ∧
    f (geomN1 z p₀) = n₁₂ ∧ f (geomN2 z p₀) = n₂₂ := by
  have hg := hz.frame_gram hp₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [frameIsoFwd_apply, hg.1, hg.2.2.1, hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.1,
      one_smul, zero_smul, add_zero, sub_zero]
  · simp only [frameIsoFwd_apply, minkowski31Inner_comm (geomY z p₀) (geomX z p₀),
      hg.2.1, hg.2.2.1, hg.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2,
      one_smul, zero_smul, zero_add, sub_zero]
  · simp only [frameIsoFwd_apply, minkowski31Inner_comm (geomN1 z p₀) (geomX z p₀),
      minkowski31Inner_comm (geomN1 z p₀) (geomY z p₀), hg.2.2.2.1, hg.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.1, zero_smul, add_zero, sub_zero, neg_smul,
      one_smul, zero_sub, neg_neg]
  · simp only [frameIsoFwd_apply, minkowski31Inner_comm (geomN2 z p₀) (geomX z p₀),
      minkowski31Inner_comm (geomN2 z p₀) (geomY z p₀),
      minkowski31Inner_comm (geomN2 z p₀) (geomN1 z p₀), hg.2.2.2.2.1, hg.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2, zero_smul, add_zero, sub_zero, neg_smul,
      one_smul, zero_sub, neg_neg]

private lemma minkowski31Inner_eq_frame_coords {z : ℝ × ℝ → Minkowski31} {U : Set (ℝ × ℝ)}
    (hz : IsPrincipalParamOn z U) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ U) (u v : Minkowski31) :
    minkowski31Inner u v =
      minkowski31Inner u (geomX z p₀) * minkowski31Inner v (geomX z p₀) +
      minkowski31Inner u (geomY z p₀) * minkowski31Inner v (geomY z p₀) -
      minkowski31Inner u (geomN2 z p₀) * minkowski31Inner v (geomN1 z p₀) -
      minkowski31Inner u (geomN1 z p₀) * minkowski31Inner v (geomN2 z p₀) := by
  have hg := hz.frame_gram hp₀
  conv_lhs => rw [hz.expand_in_frame hp₀ u, hz.expand_in_frame hp₀ v]
  simp only [minkowski31Inner_add_left, minkowski31Inner_add_right, minkowski31Inner_smul_left,
    minkowski31Inner_smul_right, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1,
    hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.1,
    hg.2.2.2.2.2.2.2.2.2, minkowski31Inner_comm (geomY z p₀) (geomX z p₀),
    minkowski31Inner_comm (geomN1 z p₀) (geomX z p₀),
    minkowski31Inner_comm (geomN2 z p₀) (geomX z p₀),
    minkowski31Inner_comm (geomN1 z p₀) (geomY z p₀),
    minkowski31Inner_comm (geomN2 z p₀) (geomY z p₀),
    minkowski31Inner_comm (geomN2 z p₀) (geomN1 z p₀)]
  ring

private lemma exists_frame_isometry {U : Set (ℝ × ℝ)} {z₁ z₂ : ℝ × ℝ → Minkowski31}
    (hz₁ : IsPrincipalParamOn z₁ U) (hz₂ : IsPrincipalParamOn z₂ U)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ U) :
    ∃ L : Minkowski31 ≃ₗ[ℝ] Minkowski31,
      IsMinkowski31LinearIsometry L ∧
      L (geomX z₁ p₀) = geomX z₂ p₀ ∧ L (geomY z₁ p₀) = geomY z₂ p₀ ∧
      L (geomN1 z₁ p₀) = geomN1 z₂ p₀ ∧ L (geomN2 z₁ p₀) = geomN2 z₂ p₀ := by
  let f := frameIsoFwd (geomX z₁ p₀) (geomY z₁ p₀) (geomN1 z₁ p₀) (geomN2 z₁ p₀)
    (geomX z₂ p₀) (geomY z₂ p₀) (geomN1 z₂ p₀) (geomN2 z₂ p₀)
  let g := frameIsoFwd (geomX z₂ p₀) (geomY z₂ p₀) (geomN1 z₂ p₀) (geomN2 z₂ p₀)
    (geomX z₁ p₀) (geomY z₁ p₀) (geomN1 z₁ p₀) (geomN2 z₁ p₀)
  obtain ⟨hf_x, hf_y, hf_n1, hf_n2⟩ := frameIsoFwd_basis hz₁ hp₀
    (geomX z₂ p₀) (geomY z₂ p₀) (geomN1 z₂ p₀) (geomN2 z₂ p₀)
  obtain ⟨hg_x, hg_y, hg_n1, hg_n2⟩ := frameIsoFwd_basis hz₂ hp₀
    (geomX z₁ p₀) (geomY z₁ p₀) (geomN1 z₁ p₀) (geomN2 z₁ p₀)
  have hgf : g.comp f = LinearMap.id := LinearMap.ext fun w ↦ by
    rw [LinearMap.comp_apply, LinearMap.id_apply,
      show f w = _ from frameIsoFwd_apply _ _ _ _ _ _ _ _ w,
      map_sub, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
      hg_x, hg_y, hg_n1, hg_n2]
    conv_rhs => rw [hz₁.expand_in_frame hp₀ w]
    simp only [neg_smul, sub_eq_add_neg]
  have hfg : f.comp g = LinearMap.id := LinearMap.ext fun w ↦ by
    rw [LinearMap.comp_apply, LinearMap.id_apply,
      show g w = _ from frameIsoFwd_apply _ _ _ _ _ _ _ _ w,
      map_sub, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
      hf_x, hf_y, hf_n1, hf_n2]
    conv_rhs => rw [hz₂.expand_in_frame hp₀ w]
    simp only [neg_smul, sub_eq_add_neg]
  let L : Minkowski31 ≃ₗ[ℝ] Minkowski31 := LinearEquiv.ofLinearMap f g hfg hgf
  have hg₂ := hz₂.frame_gram hp₀
  refine ⟨L, ?_, hf_x, hf_y, hf_n1, hf_n2⟩
  intro u v
  rw [minkowski31Inner_eq_frame_coords hz₁ hp₀ u v]
  change minkowski31Inner (f u) (f v) = _
  simp only [f, frameIsoFwd_apply, minkowski31Inner_sub_left, minkowski31Inner_sub_right,
    minkowski31Inner_add_left, minkowski31Inner_add_right, minkowski31Inner_smul_left,
    minkowski31Inner_smul_right, hg₂.1, hg₂.2.1, hg₂.2.2.1, hg₂.2.2.2.1,
    hg₂.2.2.2.2.1, hg₂.2.2.2.2.2.1, hg₂.2.2.2.2.2.2.1, hg₂.2.2.2.2.2.2.2.1,
    hg₂.2.2.2.2.2.2.2.2.1, hg₂.2.2.2.2.2.2.2.2.2,
    minkowski31Inner_comm (geomY z₂ p₀) (geomX z₂ p₀),
    minkowski31Inner_comm (geomN1 z₂ p₀) (geomX z₂ p₀),
    minkowski31Inner_comm (geomN2 z₂ p₀) (geomX z₂ p₀),
    minkowski31Inner_comm (geomN1 z₂ p₀) (geomY z₂ p₀),
    minkowski31Inner_comm (geomN2 z₂ p₀) (geomY z₂ p₀),
    minkowski31Inner_comm (geomN2 z₂ p₀) (geomN1 z₂ p₀)]
  ring

private lemma partialU_linearMap_comp {L : Minkowski31 →ₗ[ℝ] Minkowski31}
    {W : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hW : ContDiffOn ℝ ∞ W D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU (fun q ↦ L (W q)) p = L (partialU W p) := by
  let Lc := L.toContinuousLinearMap
  have hdW := (hW.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)
  have hcomp : HasFDerivAt (fun q ↦ L (W q)) (Lc.comp (fderiv ℝ W p)) p :=
    Lc.hasFDerivAt.comp p hdW.hasFDerivAt
  rw [partialU_eq_of_hasFDerivAt hcomp, ContinuousLinearMap.comp_apply,
    ← partialU_eq_of_hasFDerivAt hdW.hasFDerivAt]; rfl

private lemma partialV_linearMap_comp {L : Minkowski31 →ₗ[ℝ] Minkowski31}
    {W : ℝ × ℝ → Minkowski31} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hW : ContDiffOn ℝ ∞ W D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV (fun q ↦ L (W q)) p = L (partialV W p) := by
  let Lc := L.toContinuousLinearMap
  have hdW := (hW.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)
  have hcomp : HasFDerivAt (fun q ↦ L (W q)) (Lc.comp (fderiv ℝ W p)) p :=
    Lc.hasFDerivAt.comp p hdW.hasFDerivAt
  rw [partialV_eq_of_hasFDerivAt hcomp, ContinuousLinearMap.comp_apply,
    ← partialV_eq_of_hasFDerivAt hdW.hasFDerivAt]; rfl

private lemma hasFDerivAt_principalFrame_affine {U : Set (ℝ × ℝ)} {z : ℝ × ℝ → Minkowski31}
    (hz : IsPrincipalParamOn z U) (L : Minkowski31 →ₗ[ℝ] Minkowski31) (a : Minkowski31)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    HasFDerivAt
      (fun q ↦ mkState (L (z q) + a) (L (geomX z q)) (L (geomY z q))
        (L (geomN1 z q)) (L (geomN2 z q)))
      (frenetRHS (fun q ↦ Real.sqrt (firstFundE z q)) (fun q ↦ Real.sqrt (firstFundG z q))
        (geomNu z) (geomLambda z) (geomMu z) (geomGamma1 z) (geomGamma2 z)
        (geomBeta1 z) (geomBeta2 z)
        (p, mkState (L (z p) + a) (L (geomX z p)) (L (geomY z p))
          (L (geomN1 z p)) (L (geomN2 z p)))) p := by
  let u : ℝ × ℝ → BonnetState := fun q ↦
    mkState (L (z q) + a) (L (geomX z q)) (L (geomY z q)) (L (geomN1 z q)) (L (geomN2 z q))
  have hS := hz.isSpacelikeSurfaceOn
  have hM := hz.isMarginallyTrappedOn
  have hU := hS.isOpen
  let Lc := L.toContinuousLinearMap
  have hLz_cd : ContDiffOn ℝ ∞ (fun q ↦ L (z q)) U := Lc.contDiff.comp_contDiffOn hS.contDiffOn
  have hu_cd : ContDiffOn ℝ ∞ u U := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact hLz_cd.add contDiffOn_const
    · exact Lc.contDiff.comp_contDiffOn hS.contDiffOn_geomX
    · exact Lc.contDiff.comp_contDiffOn hS.contDiffOn_geomY
    · exact Lc.contDiff.comp_contDiffOn hS.contDiffOn_geomN1
    · exact Lc.contDiff.comp_contDiffOn hM.contDiffOn_geomN2
  have hdu := (hu_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hfd := hasFDerivAt_pairCLM_of_differentiableAt hdu
  have hsE_ne : Real.sqrt (firstFundE z p) ≠ 0 := (Real.sqrt_pos.mpr (hS.firstFundE_pos hp)).ne'
  have hsG_ne : Real.sqrt (firstFundG z p) ≠ 0 := (Real.sqrt_pos.mpr (hS.firstFundG_pos hp)).ne'
  have hpu_dx : ∀ W : ℝ × ℝ → Minkowski31,
      partialU W p = Real.sqrt (firstFundE z p) • derivAlongX z W p := fun W ↦ by
    rw [derivAlongX_def, smul_smul, mul_inv_cancel₀ hsE_ne, one_smul]
  have hpv_dy : ∀ W : ℝ × ℝ → Minkowski31,
      partialV W p = Real.sqrt (firstFundG z p) • derivAlongY z W p := fun W ↦ by
    rw [derivAlongY_def, smul_smul, mul_inv_cancel₀ hsG_ne, one_smul]
  have hU_eq : partialU u p =
      matCLM (frenetMatU (fun q ↦ Real.sqrt (firstFundE z q))
        (geomNu z) (geomLambda z) (geomMu z) (geomGamma1 z) (geomBeta1 z) p) (u p) := by
    funext i
    rw [partialU_pi_apply hdu i, matCLM_apply, Fin.sum_univ_five]
    fin_cases i
    · change partialU (fun q ↦ L (z q) + a) p = _
      rw [partialU_add (g := fun _ ↦ a) (differentiableAt_sliceU_of_contDiffOn hLz_cd hU hp)
          (differentiableAt_const a),
        partialU_const, add_zero, partialU_linearMap_comp hU hS.contDiffOn hp,
        show partialU z p = Real.sqrt (firstFundE z p) • geomX z p by
          rw [geomX_def, smul_smul, mul_inv_cancel₀ hsE_ne, one_smul], map_smul]
      simp [u, mkState, frenetMatU]
    · change partialU (fun q ↦ L (geomX z q)) p = _
      rw [partialU_linearMap_comp hU hS.contDiffOn_geomX hp, hpu_dx, hz.derivAlongX_geomX hp,
        map_smul, map_add, map_smul, map_smul]
      simp [u, mkState, frenetMatU, smul_add, smul_smul]
    · change partialU (fun q ↦ L (geomY z q)) p = _
      rw [partialU_linearMap_comp hU hS.contDiffOn_geomY hp, hpu_dx, hz.derivAlongX_geomY hp,
        map_smul, map_add, map_add, map_smul, map_smul, map_smul]
      simp [u, mkState, frenetMatU, smul_add, smul_smul]
    · change partialU (fun q ↦ L (geomN1 z q)) p = _
      rw [partialU_linearMap_comp hU hS.contDiffOn_geomN1 hp, hpu_dx, hz.derivAlongX_geomN1 hp,
        map_smul, map_add, map_smul, map_smul]
      simp [u, mkState, frenetMatU, smul_add, smul_smul]
    · change partialU (fun q ↦ L (geomN2 z q)) p = _
      rw [partialU_linearMap_comp hU hM.contDiffOn_geomN2 hp, hpu_dx, hz.derivAlongX_geomN2 hp,
        map_smul, map_sub, map_add, map_smul, map_smul, map_smul]
      simp [u, mkState, frenetMatU, smul_add, smul_smul, sub_eq_add_neg]
  have hV_eq : partialV u p =
      matCLM (frenetMatV (fun q ↦ Real.sqrt (firstFundG z q))
        (geomNu z) (geomLambda z) (geomMu z) (geomGamma2 z) (geomBeta2 z) p) (u p) := by
    funext i
    rw [partialV_pi_apply hdu i, matCLM_apply, Fin.sum_univ_five]
    fin_cases i
    · change partialV (fun q ↦ L (z q) + a) p = _
      rw [partialV_add (g := fun _ ↦ a) (differentiableAt_sliceV_of_contDiffOn hLz_cd hU hp)
          (differentiableAt_const a),
        partialV_const, add_zero, partialV_linearMap_comp hU hS.contDiffOn hp,
        show partialV z p = Real.sqrt (firstFundG z p) • geomY z p by
          rw [geomY_def, smul_smul, mul_inv_cancel₀ hsG_ne, one_smul], map_smul]
      simp [u, mkState, frenetMatV]
    · change partialV (fun q ↦ L (geomX z q)) p = _
      rw [partialV_linearMap_comp hU hS.contDiffOn_geomX hp, hpv_dy, hz.derivAlongY_geomX hp,
        map_smul, map_add, map_add, map_smul, map_smul, map_smul]
      simp [u, mkState, frenetMatV, smul_add, smul_smul]
    · change partialV (fun q ↦ L (geomY z q)) p = _
      rw [partialV_linearMap_comp hU hS.contDiffOn_geomY hp, hpv_dy, hz.derivAlongY_geomY hp,
        map_smul, map_add, map_smul, map_smul]
      simp [u, mkState, frenetMatV, smul_add, smul_smul]
    · change partialV (fun q ↦ L (geomN1 z q)) p = _
      rw [partialV_linearMap_comp hU hS.contDiffOn_geomN1 hp, hpv_dy, hz.derivAlongY_geomN1 hp,
        map_smul, map_add, map_smul, map_smul]
      simp [u, mkState, frenetMatV, smul_add, smul_smul]
    · change partialV (fun q ↦ L (geomN2 z q)) p = _
      rw [partialV_linearMap_comp hU hM.contDiffOn_geomN2 hp, hpv_dy, hz.derivAlongY_geomN2 hp,
        map_smul, map_sub, map_add, map_smul, map_smul, map_smul]
      simp [u, mkState, frenetMatV, smul_add, smul_smul, sub_eq_add_neg]
  rw [hU_eq, hV_eq] at hfd; exact hfd

/-- Bonnet-type uniqueness theorem for marginally trapped surfaces in Minkowski 4-space:
two marginally trapped surfaces on an open preconnected domain `U` in principal parameters with
equal metric coefficients `E, G` and equal seven geometric functions are related by a rigid motion
of Minkowski 4-space on `U`. -/
theorem bonnet_unique_of_principalParam
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {z₁ z₂ : ℝ × ℝ → Minkowski31}
    (hz₁ : IsPrincipalParamOn z₁ U) (hz₂ : IsPrincipalParamOn z₂ U)
    (hE : ∀ p ∈ U, firstFundE z₁ p = firstFundE z₂ p)
    (hG : ∀ p ∈ U, firstFundG z₁ p = firstFundG z₂ p)
    (hν : ∀ p ∈ U, geomNu z₁ p = geomNu z₂ p)
    (hlam : ∀ p ∈ U, geomLambda z₁ p = geomLambda z₂ p)
    (hμ : ∀ p ∈ U, geomMu z₁ p = geomMu z₂ p)
    (hγ₁ : ∀ p ∈ U, geomGamma1 z₁ p = geomGamma1 z₂ p)
    (hγ₂ : ∀ p ∈ U, geomGamma2 z₁ p = geomGamma2 z₂ p)
    (hβ₁ : ∀ p ∈ U, geomBeta1 z₁ p = geomBeta1 z₂ p)
    (hβ₂ : ∀ p ∈ U, geomBeta2 z₁ p = geomBeta2 z₂ p) :
    RelatedByMinkowski31MotionOn z₁ z₂ U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨LinearEquiv.refl ℝ Minkowski31, 0, IsMinkowski31LinearIsometry.refl, fun _ hp ↦ hp.elim⟩
  obtain ⟨L, hL_iso, hLx, hLy, hLn1, hLn2⟩ := exists_frame_isometry hz₁ hz₂ hp₀
  let a : Minkowski31 := z₂ p₀ - L (z₁ p₀)
  let u₁ : ℝ × ℝ → BonnetState := fun q ↦
    mkState (L (z₁ q) + a) (L (geomX z₁ q)) (L (geomY z₁ q)) (L (geomN1 z₁ q)) (L (geomN2 z₁ q))
  let u₂ : ℝ × ℝ → BonnetState := fun q ↦
    mkState (z₂ q) (geomX z₂ q) (geomY z₂ q) (geomN1 z₂ q) (geomN2 z₂ q)
  let F := frenetRHS (fun q ↦ Real.sqrt (firstFundE z₂ q)) (fun q ↦ Real.sqrt (firstFundG z₂ q))
    (geomNu z₂) (geomLambda z₂) (geomMu z₂) (geomGamma1 z₂) (geomGamma2 z₂)
    (geomBeta1 z₂) (geomBeta2 z₂)
  have hS₂ := hz₂.isSpacelikeSurfaceOn
  have hM₂ := hz₂.isMarginallyTrappedOn
  have hF_cd : ContDiffOn ℝ ∞ F (U ×ˢ Set.univ) :=
    contDiffOn_linRHS
      (matCLM.contDiff.comp_contDiffOn (contDiffOn_frenetMatU hS₂.contDiffOn_sqrt_firstFundE
        hM₂.contDiffOn_geomNu hM₂.contDiffOn_geomLambda hM₂.contDiffOn_geomMu
        hM₂.contDiffOn_geomGamma1 hM₂.contDiffOn_geomBeta1))
      (matCLM.contDiff.comp_contDiffOn (contDiffOn_frenetMatV hS₂.contDiffOn_sqrt_firstFundG
        hM₂.contDiffOn_geomNu hM₂.contDiffOn_geomLambda hM₂.contDiffOn_geomMu
        hM₂.contDiffOn_geomGamma2 hM₂.contDiffOn_geomBeta2))
  have hu₁_sol : ∀ p ∈ U, HasFDerivAt u₁ (F (p, u₁ p)) p := fun p hp ↦ by
    have h1 := hasFDerivAt_principalFrame_affine hz₁ L.toLinearMap a hp
    have hU : frenetMatU (fun q ↦ Real.sqrt (firstFundE z₁ q)) (geomNu z₁) (geomLambda z₁)
        (geomMu z₁) (geomGamma1 z₁) (geomBeta1 z₁) p =
        frenetMatU (fun q ↦ Real.sqrt (firstFundE z₂ q)) (geomNu z₂) (geomLambda z₂)
          (geomMu z₂) (geomGamma1 z₂) (geomBeta1 z₂) p := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [frenetMatU, hE p hp, hν p hp, hlam p hp, hμ p hp, hγ₁ p hp, hβ₁ p hp]
    have hV : frenetMatV (fun q ↦ Real.sqrt (firstFundG z₁ q)) (geomNu z₁) (geomLambda z₁)
        (geomMu z₁) (geomGamma2 z₁) (geomBeta2 z₁) p =
        frenetMatV (fun q ↦ Real.sqrt (firstFundG z₂ q)) (geomNu z₂) (geomLambda z₂)
          (geomMu z₂) (geomGamma2 z₂) (geomBeta2 z₂) p := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [frenetMatV, hG p hp, hν p hp, hlam p hp, hμ p hp, hγ₂ p hp, hβ₂ p hp]
    have hFeq :
        frenetRHS (fun q ↦ Real.sqrt (firstFundE z₁ q)) (fun q ↦ Real.sqrt (firstFundG z₁ q))
          (geomNu z₁) (geomLambda z₁) (geomMu z₁) (geomGamma1 z₁) (geomGamma2 z₁)
          (geomBeta1 z₁) (geomBeta2 z₁) (p, u₁ p) = F (p, u₁ p) := by
      simp only [F, frenetRHS, linRHS, hU, hV]
    exact hFeq ▸ h1
  have hu₂_sol : ∀ p ∈ U, HasFDerivAt u₂ (F (p, u₂ p)) p := fun p hp ↦ by
    simpa [u₂, F] using hasFDerivAt_principalFrame_affine hz₂ LinearMap.id 0 hp
  have hu_init : u₁ p₀ = u₂ p₀ := by
    funext i; fin_cases i <;> simp [u₁, u₂, mkState, a, hLx, hLy, hLn1, hLn2]
  have heq := eqOn_of_hasFDerivAt_on_isPreconnected hU_open hU_conn hp₀ hF_cd
    hu₁_sol hu₂_sol hu_init
  exact ⟨L, a, hL_iso, fun p hp ↦ (congr_fun (heq p hp) 0).symm⟩

end BonnetUniqueness

end Papers.arxiv_2605_08367
