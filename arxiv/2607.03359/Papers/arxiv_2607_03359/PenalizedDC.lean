module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Rahimi Baghbadorani, Ali Nikseresht,
   Jehum Cho, Yashar Ghiassi-Farrokhfal, "Dynamic Congestion Pricing in Distribution Networks
   via a Convex-Analytic Bilevel Reformulation", arXiv:2607.03359,
   https://arxiv.org/abs/2607.03359v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03359.FenchelYoungBilevel
public import PaperLib.Optimization.FirstOrder.DifferenceOfConvex

import TauCeti.Data.EReal.Operations

/-!
# Penalized Single-Level Objective and DC Polarization Split

Formalization of Sections III.D (`subsec:penalized_reformulation`, `subsec:dc_decomposition`) and
Appendix A (`app:proofs` `L1904-1918`) of Baghbadorani, Nikseresht, Cho, and Ghiassi-Farrokhfal
(`arXiv:2607.03359v1`), *"Dynamic Congestion Pricing in Distribution Networks via a
Convex-Analytic Bilevel Reformulation"*:

1. **Penalized single-level reformulation** (`subsec:penalized_reformulation`,
   `eq:penalized_objective`, `eq:penalized_problem`): `SCAVarSpace`, `penalizedObj`,
   `penalizedExtendedObj`, nonnegativity of the Fenchel--Young penalty, and exactness on the
   zero-residual locus (`IsSingleLevelFYFeasible`).
2. **Difference-of-convex polarization split & majorizer** (`subsec:dc_decomposition`,
   `eq:polarization`--`eq:majorized_gap_no_constants`, `app:proofs` `L1918`): `dcPlus`, `dcMinus`,
   `majorizedGap`, `majorizedGapNoConst`, exact `(1/4)‖x_k - λ_k‖^2` constant alignment, global
   majorization, tightness at the expansion point, $\Gamma_0$ regularity, and the Appendix A
   counterexample showing sign reversal destroys majorization.

## Main declarations

- `Papers.arxiv_2607_03359.SCAVarSpace`, `Papers.arxiv_2607_03359.penalizedObj`,
  `Papers.arxiv_2607_03359.penalizedExtendedObj`.
- `Papers.arxiv_2607_03359.dcPlus`, `Papers.arxiv_2607_03359.dcMinus`,
  `Papers.arxiv_2607_03359.fy_gap_eq_dcPlus_sub_dcMinus`,
  `Papers.arxiv_2607_03359.majorizedGap`, `Papers.arxiv_2607_03359.majorizedGapNoConst`,
  `Papers.arxiv_2607_03359.majorizedGap_eq_majorizedGapNoConst_add_const`,
  `Papers.arxiv_2607_03359.exists_sign_flipped_majorizedGap_violation`.

## Source correspondence

Compiled source `arXiv_v1.tex` (`arXiv:2607.03359v1`):

- `subsec:penalized_reformulation` (`eq:penalized_objective`, `eq:penalized_problem`):
  `penalizedObj`, `penalizedExtendedObj`, `leaderObj_le_penalizedObj`,
  `penalizedObj_eq_of_isSingleLevelFYFeasible`.
- `subsec:dc_decomposition` (`eq:polarization`--`eq:majorized_gap_no_constants`) & `app:proofs`
  (`L1904-1918`): `dcPlus`, `dcMinus`, `majorizedGap`, `majorizedGapNoConst`,
  `majorizedGap_eq_majorizedGapNoConst_add_const`, `fenchelYoungGap_le_majorizedGap`,
  `exists_sign_flipped_majorizedGap_violation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_03359

open Filter Set Topology
open TauCeti (fenchelConjugate)
open VariationalAnalysis (InGamma0 IsProperPotential charIndicator fenchelYoungGap)
open scoped BigOperators Gradient InnerProductSpace Topology

/-! ### Private `EReal` arithmetic helpers -/

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) (a : ι → EReal)
    (ha : ∀ i ∈ s, a i ≠ ⊥) : (∑ i ∈ s, a i) ≠ ⊥ :=
  Finset.sum_induction a (· ≠ ⊥)
    (fun _ _ h₁ h₂ ↦ EReal.add_ne_bot_iff.2 ⟨h₁, h₂⟩) (by simp) ha

private lemma ereal_sum_nonneg {ι : Type*} (s : Finset ι) (a : ι → EReal)
    (ha : ∀ i ∈ s, 0 ≤ a i) : 0 ≤ ∑ i ∈ s, a i :=
  Finset.sum_induction a (0 ≤ ·) (fun _ _ h₁ h₂ ↦ add_nonneg h₁ h₂) le_rfl ha

private lemma ereal_coe_mul_ne_bot {r : ℝ} (hr : 0 ≤ r) {a : EReal} (ha : a ≠ ⊥) :
    (r : EReal) * a ≠ ⊥ := by
  induction a with
  | bot => exact absurd rfl ha
  | top =>
    rcases eq_or_lt_of_le hr with rfl | hp
    · simp
    · rw [EReal.coe_mul_top_of_pos hp]; exact top_ne_bot
  | coe s => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _

private lemma ereal_add_eq_zero_iff_of_nonneg {a b : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro hab
    induction a with
    | bot => exact absurd ha (not_le_of_gt (EReal.bot_lt_coe 0))
    | top =>
      rw [EReal.top_add_of_ne_bot (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hb))] at hab
      exact absurd hab EReal.top_ne_zero
    | coe x =>
      induction b with
      | bot => exact absurd hb (not_le_of_gt (EReal.bot_lt_coe 0))
      | top => rw [EReal.coe_add_top] at hab; exact absurd hab EReal.top_ne_zero
      | coe y =>
        rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hab
        rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at ha hb
        exact ⟨by rw [← EReal.coe_zero, EReal.coe_eq_coe_iff]; linarith,
          by rw [← EReal.coe_zero, EReal.coe_eq_coe_iff]; linarith⟩
  · rintro ⟨rfl, rfl⟩; simp

private lemma ereal_sum_eq_zero_iff_forall_eq_zero {ι : Type*} (s : Finset ι) (a : ι → EReal)
    (ha : ∀ i ∈ s, 0 ≤ a i) : (∑ i ∈ s, a i = 0) ↔ ∀ i ∈ s, a i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have ha_i : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
    have ha_s : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hsum_nn : 0 ≤ ∑ j ∈ s, a j := ereal_sum_nonneg s a ha_s
    rw [ereal_add_eq_zero_iff_of_nonneg ha_i hsum_nn, ih ha_s]
    constructor
    · rintro ⟨hi0, hs0⟩ j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hi0
      · exact hs0 j hj'
    · intro h
      exact ⟨h i (Finset.mem_insert_self i s), fun j hj ↦ h j (Finset.mem_insert_of_mem hj)⟩

/-! ### 1. Aggregate Variable Space and Penalized Single-Level Reformulation
(`subsec:penalized_reformulation`, `eq:penalized_objective`, `eq:penalized_problem`) -/

section PenalizedReformulation

/-- Joint decision-variable Hilbert space $(x, \delta) \in \bigl(\prod_i \mathbb{R}^{n_i}\bigr)
\times \Delta$ for the SCA subproblems and DC criticality analysis. -/
abbrev SCAVarSpace (Hubs : Type*) (Idx : Hubs → Type*) (Delta : Type*) :=
  WithLp 2 (HubResponseSpace Hubs Idx × Delta)

/-- Penalized single-level objective (`eq:penalized_objective`):
$\mathcal{P}_\rho(x, \delta) = F(x, \delta) + \rho \sum_{i \in \mathcal{H}}
D_{\phi_i}(x_i, -\lambda_i(\delta))$. -/
noncomputable def penalizedObj {Hubs Delta : Type*} [Fintype Hubs] {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (q : (i : Hubs) → Idx i → ℝ) (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i))
    (F : HubResponseSpace Hubs Idx → Delta → ℝ) (ρ : ℝ)
    (x : HubResponseSpace Hubs Idx) (δ : Delta) : EReal :=
  (F x δ : EReal) + (ρ : EReal) * ∑ i : Hubs,
    fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Idx i)))
      (phiExtended (Q i) (q i) (X i)) (x i) (-lam i δ)

/-- Definitional unfolding of `penalizedObj`. -/
theorem penalizedObj_def {Hubs Delta : Type*} [Fintype Hubs] {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (q : (i : Hubs) → Idx i → ℝ) (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i))
    (F : HubResponseSpace Hubs Idx → Delta → ℝ) (ρ : ℝ)
    (x : HubResponseSpace Hubs Idx) (δ : Delta) :
    penalizedObj Q q X lam F ρ x δ =
      (F x δ : EReal) + (ρ : EReal) * ∑ i : Hubs,
        fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Idx i)))
          (phiExtended (Q i) (q i) (X i)) (x i) (-lam i δ) := rfl

/-- Under Assumption (i) and nonnegative penalty $\rho \ge 0$, `penalizedObj` never takes the
value $-\infty$. -/
theorem penalizedObj_ne_bot {Hubs Delta : Type*} [Fintype Hubs] {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ}
    {q : (i : Hubs) → Idx i → ℝ} {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))}
    (h1 : IsConvexPriceResponse Q X) (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i))
    (F : HubResponseSpace Hubs Idx → Delta → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : HubResponseSpace Hubs Idx) (δ : Delta) :
    penalizedObj Q q X lam F ρ x δ ≠ ⊥ := by
  rw [penalizedObj_def]
  have hsum : (∑ i : Hubs, fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Idx i)))
      (phiExtended (Q i) (q i) (X i)) (x i) (-lam i δ)) ≠ ⊥ :=
    ereal_sum_ne_bot Finset.univ _ fun i _ ↦
      VariationalAnalysis.fenchelYoungGap_ne_bot _ (h1.inGamma0 q i).isProperPotential _ _
  exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, ereal_coe_mul_ne_bot hρ hsum⟩

/-- Under Assumption (i) and $\rho \ge 0$, the penalized objective globally majorizes the leader
objective: $F(x, \delta) \le \mathcal{P}_\rho(x, \delta)$. -/
theorem leaderObj_le_penalizedObj {Hubs Delta : Type*} [Fintype Hubs] {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ}
    {q : (i : Hubs) → Idx i → ℝ} {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))}
    (h1 : IsConvexPriceResponse Q X) (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i))
    (F : HubResponseSpace Hubs Idx → Delta → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : HubResponseSpace Hubs Idx) (δ : Delta) :
    (F x δ : EReal) ≤ penalizedObj Q q X lam F ρ x δ := by
  have hgap_nn : ∀ i : Hubs, 0 ≤ fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Idx i)))
      (phiExtended (Q i) (q i) (X i)) (x i) (-lam i δ) := fun i ↦
    VariationalAnalysis.fenchelYoungGap_nonneg _ (h1.inGamma0 q i).isProperPotential _ _
  have hpen_nn : 0 ≤ (ρ : EReal) * ∑ i : Hubs, fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Idx i)))
      (phiExtended (Q i) (q i) (X i)) (x i) (-lam i δ) :=
    mul_nonneg (EReal.coe_nonneg.2 hρ) (ereal_sum_nonneg Finset.univ _ fun i _ ↦ hgap_nn i)
  rw [penalizedObj_def]
  exact le_add_of_nonneg_right hpen_nn

/-- At any single-level Fenchel--Young feasible point (`IsSingleLevelFYFeasible`), the penalty
vanishes and `penalizedObj` equals the exact leader objective $F(x, \delta)$. -/
theorem penalizedObj_eq_of_isSingleLevelFYFeasible {Hubs Delta : Type*} [Fintype Hubs]
    {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]
    {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ} {q : (i : Hubs) → Idx i → ℝ}
    {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))}
    {lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)} {D : Set Delta}
    (F : HubResponseSpace Hubs Idx → Delta → ℝ) (ρ : ℝ)
    {x : HubResponseSpace Hubs Idx} {δ : Delta}
    (hfeas : IsSingleLevelFYFeasible Q q X lam D x δ) :
    penalizedObj Q q X lam F ρ x δ = (F x δ : EReal) := by
  have hsum : ∑ i : Hubs, fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Idx i)))
      (phiExtended (Q i) (q i) (X i)) (x i) (-lam i δ) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hfeas.2 i
  rw [penalizedObj_def, hsum, mul_zero, add_zero]

/-- For $\rho > 0$ and $\delta \in \mathcal{D}$ under Assumption (i), `penalizedObj` recovers the
exact leader objective $F(x, \delta)$ if and only if $(x, \delta)$ is single-level Fenchel--Young
feasible (`IsSingleLevelFYFeasible`). -/
theorem penalizedObj_eq_coe_iff_isSingleLevelFYFeasible {Hubs Delta : Type*} [Fintype Hubs]
    {Idx : Hubs → Type*} [∀ i, Fintype (Idx i)]
    {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ} {q : (i : Hubs) → Idx i → ℝ}
    {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))} (h1 : IsConvexPriceResponse Q X)
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) {D : Set Delta}
    (F : HubResponseSpace Hubs Idx → Delta → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {x : HubResponseSpace Hubs Idx} {δ : Delta} (hδ : δ ∈ D) :
    penalizedObj Q q X lam F ρ x δ = (F x δ : EReal) ↔
      IsSingleLevelFYFeasible Q q X lam D x δ := by
  constructor
  · intro heq
    rw [penalizedObj_def] at heq
    set S := ∑ i : Hubs, fenchelYoungGap (innerₗ (EuclideanSpace ℝ (Idx i)))
      (phiExtended (Q i) (q i) (X i)) (x i) (-lam i δ)
    have hS_nn : 0 ≤ S := ereal_sum_nonneg Finset.univ _ fun i _ ↦
      VariationalAnalysis.fenchelYoungGap_nonneg _ (h1.inGamma0 q i).isProperPotential _ _
    have hmul_zero : (ρ : EReal) * S = 0 := by
      have h0 : (F x δ : EReal) + (ρ : EReal) * S = (F x δ : EReal) + 0 := by
        simpa using heq
      cases hP : (ρ : EReal) * S with
      | bot =>
        have : 0 ≤ (ρ : EReal) * S := mul_nonneg (EReal.coe_nonneg.2 hρ.le) hS_nn
        rw [hP] at this; exact absurd this (not_le_of_gt (EReal.bot_lt_coe 0))
      | top =>
        rw [hP, EReal.coe_add_top] at h0
        exact absurd h0 (EReal.coe_ne_top _).symm
      | coe r =>
        rw [hP, add_zero, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h0
        congr 1; linarith
    have hS_zero : S = 0 := by
      generalize hT : S = T at hS_nn hmul_zero
      cases T with
      | bot => exact absurd (EReal.bot_lt_coe 0) (not_lt_of_ge hS_nn)
      | top =>
        rw [EReal.coe_mul_top_of_pos hρ] at hmul_zero
        exact absurd hmul_zero EReal.top_ne_zero
      | coe s =>
        rw [← EReal.coe_mul, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hmul_zero
        rcases mul_eq_zero.1 hmul_zero with h | h
        · exact absurd h hρ.ne'
        · simp [h]
    have hgaps := (ereal_sum_eq_zero_iff_forall_eq_zero Finset.univ _ fun i _ ↦
      VariationalAnalysis.fenchelYoungGap_nonneg _ (h1.inGamma0 q i).isProperPotential _ _).1
      hS_zero
    exact ⟨hδ, fun i ↦ hgaps i (Finset.mem_univ i)⟩
  · exact penalizedObj_eq_of_isSingleLevelFYFeasible F ρ

/-- Extended-real objective for the penalized problem `eq:penalized_problem` on `SCAVarSpace`,
absorbing the upper-level constraint $\delta \in \mathcal{D}$ via `charIndicator D`. -/
noncomputable def penalizedExtendedObj {Hubs Delta : Type*} [Fintype Hubs] {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (q : (i : Hubs) → Idx i → ℝ) (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta)
    (F : HubResponseSpace Hubs Idx → Delta → ℝ) (ρ : ℝ)
    (z : SCAVarSpace Hubs Idx Delta) : EReal :=
  penalizedObj Q q X lam F ρ z.fst z.snd + charIndicator D z.snd

/-- Definitional unfolding of `penalizedExtendedObj`. -/
theorem penalizedExtendedObj_def {Hubs Delta : Type*} [Fintype Hubs] {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (q : (i : Hubs) → Idx i → ℝ) (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) (D : Set Delta)
    (F : HubResponseSpace Hubs Idx → Delta → ℝ) (ρ : ℝ)
    (z : SCAVarSpace Hubs Idx Delta) :
    penalizedExtendedObj Q q X lam D F ρ z =
      penalizedObj Q q X lam F ρ z.fst z.snd + charIndicator D z.snd := rfl

@[simp]
theorem penalizedExtendedObj_of_mem {Hubs Delta : Type*} [Fintype Hubs] {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] (Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ)
    (q : (i : Hubs) → Idx i → ℝ) (X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i)))
    (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i)) {D : Set Delta}
    (F : HubResponseSpace Hubs Idx → Delta → ℝ) (ρ : ℝ)
    {z : SCAVarSpace Hubs Idx Delta} (hz : z.snd ∈ D) :
    penalizedExtendedObj Q q X lam D F ρ z = penalizedObj Q q X lam F ρ z.fst z.snd := by
  rw [penalizedExtendedObj_def, VariationalAnalysis.charIndicator_of_mem hz, add_zero]

/-- Outside `D`, `penalizedExtendedObj` equals `+∞` whenever Assumption (i) and `0 ≤ ρ` hold. -/
theorem penalizedExtendedObj_of_notMem {Hubs Delta : Type*} [Fintype Hubs] {Idx : Hubs → Type*}
    [∀ i, Fintype (Idx i)] {Q : (i : Hubs) → Matrix (Idx i) (Idx i) ℝ}
    {q : (i : Hubs) → Idx i → ℝ} {X : (i : Hubs) → Set (EuclideanSpace ℝ (Idx i))}
    (h1 : IsConvexPriceResponse Q X) (lam : (i : Hubs) → Delta → EuclideanSpace ℝ (Idx i))
    {D : Set Delta} (F : HubResponseSpace Hubs Idx → Delta → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {z : SCAVarSpace Hubs Idx Delta} (hz : z.snd ∉ D) :
    penalizedExtendedObj Q q X lam D F ρ z = ⊤ := by
  rw [penalizedExtendedObj_def, VariationalAnalysis.charIndicator_of_notMem hz,
    EReal.add_top_of_ne_bot (penalizedObj_ne_bot h1 lam F hρ z.fst z.snd)]

end PenalizedReformulation

/-! ### 2. Difference-of-Convex Decomposition and Majorized Gap
(`subsec:dc_decomposition`, `eq:polarization`--`eq:majorized_gap_no_constants`, `app:proofs`) -/

section DCDecomposition

/-- Differentiable convex DC component $o(x, \lambda) = \frac{1}{4}\|x - \lambda\|^2$ (`eq:o_i`).
-/
noncomputable def dcMinus {H : Type*} [Norm H] [Sub H] (x lam : H) : ℝ :=
  (1 / 4 : ℝ) * ‖x - lam‖ ^ 2

/-- Definitional unfolding of `dcMinus`. -/
theorem dcMinus_def {H : Type*} [Norm H] [Sub H] (x lam : H) :
    dcMinus x lam = (1 / 4 : ℝ) * ‖x - lam‖ ^ 2 := rfl

section SingleFollower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Convex DC component $h(x, \lambda) = \phi(x) + \phi^*(-\lambda) + \frac{1}{4}\|x + \lambda\|^2$
of the Fenchel--Young gap (`eq:h_i`). -/
noncomputable def dcPlus (φ : H → EReal) (x lam : H) : EReal :=
  φ x + fenchelConjugate (innerₗ H) φ (-lam) + (((1 / 4 : ℝ) * ‖x + lam‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `dcPlus`. -/
theorem dcPlus_def (φ : H → EReal) (x lam : H) :
    dcPlus φ x lam =
      φ x + fenchelConjugate (innerₗ H) φ (-lam) +
        (((1 / 4 : ℝ) * ‖x + lam‖ ^ 2 : ℝ) : EReal) := rfl

/-- When $\phi$ is proper, `dcPlus φ x lam` never takes the value $-\infty$. -/
theorem dcPlus_ne_bot {φ : H → EReal} (hφ : IsProperPotential φ) (x lam : H) :
    dcPlus φ x lam ≠ ⊥ := by
  obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
  rw [dcPlus_def]
  exact EReal.add_ne_bot_iff.2
    ⟨EReal.add_ne_bot_iff.2 ⟨hφ.ne_bot x, TauCeti.fenchelConjugate_ne_bot (innerₗ H) hz₀ (-lam)⟩,
      EReal.coe_ne_bot _⟩

/-- Exact DC polarization decomposition (`eq:polarization`, `eq:dc_gap`):
$D_\phi(x, -\lambda) = h(x, \lambda) - o(x, \lambda)$. -/
theorem fy_gap_eq_dcPlus_sub_dcMinus (φ : H → EReal) (x lam : H) :
    fenchelYoungGap (innerₗ H) φ x (-lam) = dcPlus φ x lam - (dcMinus x lam : EReal) :=
  VariationalAnalysis.fenchelYoungGap_innerₗ_neg_eq_sub φ x lam

/-- When $\phi \in \Gamma_0(H)$, the product potential $(x, \lambda) \mapsto h(x, \lambda)$
belongs to $\Gamma_0(H \times_2 H)$. -/
theorem inGamma0_dcPlus [CompleteSpace H] {φ : H → EReal} (hφ : InGamma0 φ)
    (hdom : ∃ x₀ lam₀ : H, φ x₀ ≠ ⊤ ∧ fenchelConjugate (innerₗ H) φ (-lam₀) ≠ ⊤) :
    InGamma0 (fun p : WithLp 2 (H × H) ↦ dcPlus φ p.fst p.snd) := by
  obtain ⟨x₀, lam₀, hx₀, hlam₀⟩ := hdom
  have hconj_neg : InGamma0 (fun lam : H ↦ fenchelConjugate (innerₗ H) φ (-lam)) :=
    hφ.fenchelConjugate.comp_neg
  have hsep := VariationalAnalysis.inGamma0_fst_add_snd_prodL2 hφ hconj_neg
  have hquad := VariationalAnalysis.inGamma0_quarter_norm_sq_add_prodL2 (H := H)
  exact hsep.add_of_exists_ne_top hquad
    ⟨WithLp.toLp 2 (x₀, lam₀), EReal.add_ne_top hx₀ hlam₀, EReal.coe_ne_top _⟩

/-- Convexity of $(x, \lambda) \mapsto o(x, \lambda) = \frac{1}{4}\|x - \lambda\|^2$ on
`WithLp 2 (H × H)`. -/
theorem convexOn_dcMinus :
    ConvexOn ℝ Set.univ (fun p : WithLp 2 (H × H) ↦ dcMinus p.fst p.snd) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  have hsq : ConvexOn ℝ Set.univ (fun z : H ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2) :=
    ((convexOn_univ_norm (E := H)).pow (fun _ _ ↦ norm_nonneg _) 2).smul (by norm_num)
  have hcomb : (a • p₁ + b • p₂).fst - (a • p₁ + b • p₂).snd =
      a • (p₁.fst - p₁.snd) + b • (p₂.fst - p₂.snd) := by
    simp only [WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd, WithLp.smul_snd]
    module
  simpa only [dcMinus_def, hcomb, smul_eq_mul] using
    hsq.2 (Set.mem_univ (p₁.fst - p₁.snd)) (Set.mem_univ (p₂.fst - p₂.snd)) ha hb hab

/-- Exact gradient of `dcMinus` on `WithLp 2 (H × H)` (`eq:majorized_gap`). -/
theorem hasGradientAt_dcMinus [CompleteSpace H] (p : WithLp 2 (H × H)) :
    HasGradientAt (fun q : WithLp 2 (H × H) ↦ dcMinus q.fst q.snd)
      (WithLp.toLp 2 ((1 / 2 : ℝ) • (p.fst - p.snd), -(1 / 2 : ℝ) • (p.fst - p.snd))) p :=
  VariationalAnalysis.hasGradientAt_quarter_norm_sq_sub_prodL2 p

/-- Everywhere differentiability of `dcMinus` on `WithLp 2 (H × H)`. -/
theorem differentiable_dcMinus [CompleteSpace H] :
    Differentiable ℝ (fun p : WithLp 2 (H × H) ↦ dcMinus p.fst p.snd) := fun p ↦
  (hasGradientAt_dcMinus p).differentiableAt

/-- Convex majorized Fenchel--Young gap (`eq:majorized_gap`):
$\widehat D^k(x, \lambda) = h(x, \lambda) - o(x^k, \lambda^k) -
\langle \nabla o(x^k, \lambda^k), (x - x^k, \lambda - \lambda^k) \rangle$. -/
noncomputable def majorizedGap (φ : H → EReal) (x_k lam_k x lam : H) : EReal :=
  dcPlus φ x lam -
    ((dcMinus x_k lam_k +
      ⟪(1 / 2 : ℝ) • (x_k - lam_k), x - x_k⟫_ℝ +
      ⟪-(1 / 2 : ℝ) • (x_k - lam_k), lam - lam_k⟫_ℝ : ℝ) : EReal)

/-- Definitional unfolding of `majorizedGap`. -/
theorem majorizedGap_def (φ : H → EReal) (x_k lam_k x lam : H) :
    majorizedGap φ x_k lam_k x lam =
      dcPlus φ x lam -
        ((dcMinus x_k lam_k +
          ⟪(1 / 2 : ℝ) • (x_k - lam_k), x - x_k⟫_ℝ +
          ⟪-(1 / 2 : ℝ) • (x_k - lam_k), lam - lam_k⟫_ℝ : ℝ) : EReal) := rfl

/-- When $\phi$ is proper, `majorizedGap φ x_k lam_k x lam` never takes the value $-\infty$. -/
theorem majorizedGap_ne_bot {φ : H → EReal} (hφ : IsProperPotential φ) (x_k lam_k x lam : H) :
    majorizedGap φ x_k lam_k x lam ≠ ⊥ := by
  rw [majorizedGap_def, sub_eq_add_neg, ← EReal.coe_neg]
  exact EReal.add_ne_bot_iff.2 ⟨dcPlus_ne_bot hφ x lam, EReal.coe_ne_bot _⟩

/-- Constant-dropped form of the majorized Fenchel--Young gap (`eq:majorized_gap_no_constants`):
$\phi(x) + \phi^*(-\lambda) + \frac{1}{4}\|x + \lambda\|^2 -
\frac{1}{2}\langle x^k - \lambda^k, x - \lambda\rangle$. -/
noncomputable def majorizedGapNoConst (φ : H → EReal) (x_k lam_k x lam : H) : EReal :=
  dcPlus φ x lam - (((1 / 2 : ℝ) * ⟪x_k - lam_k, x - lam⟫_ℝ : ℝ) : EReal)

/-- Definitional unfolding of `majorizedGapNoConst`. -/
theorem majorizedGapNoConst_def (φ : H → EReal) (x_k lam_k x lam : H) :
    majorizedGapNoConst φ x_k lam_k x lam =
      dcPlus φ x lam - (((1 / 2 : ℝ) * ⟪x_k - lam_k, x - lam⟫_ℝ : ℝ) : EReal) := rfl

/-- Exact algebraic equivalence (`eq:majorized_gap_no_constants`) between `majorizedGap` and
`majorizedGapNoConst`: they differ strictly by the constant $\frac{1}{4}\|x^k - \lambda^k\|^2$.
-/
theorem majorizedGap_eq_majorizedGapNoConst_add_const (φ : H → EReal) (x_k lam_k x lam : H) :
    majorizedGap φ x_k lam_k x lam =
      majorizedGapNoConst φ x_k lam_k x lam +
        (((1 / 4 : ℝ) * ‖x_k - lam_k‖ ^ 2 : ℝ) : EReal) := by
  have halg : dcMinus x_k lam_k +
      ⟪(1 / 2 : ℝ) • (x_k - lam_k), x - x_k⟫_ℝ +
      ⟪-(1 / 2 : ℝ) • (x_k - lam_k), lam - lam_k⟫_ℝ =
      (1 / 2 : ℝ) * ⟪x_k - lam_k, x - lam⟫_ℝ - (1 / 4 : ℝ) * ‖x_k - lam_k‖ ^ 2 := by
    rw [dcMinus_def, ← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_left]
    simp only [inner_sub_left, inner_sub_right, real_inner_comm lam_k x_k]
    ring
  rw [majorizedGap_def, majorizedGapNoConst_def, halg]
  induction (dcPlus φ x lam) with
  | bot => simp [sub_eq_add_neg]
  | top => simp only [EReal.top_sub_coe, EReal.top_add_coe]
  | coe s => simp only [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring

/-- Tightness of the majorizer at the expansion point:
$\widehat D^k(x^k, \lambda^k) = D_\phi(x^k, -\lambda^k)$. -/
@[simp]
theorem majorizedGap_self (φ : H → EReal) (x_k lam_k : H) :
    majorizedGap φ x_k lam_k x_k lam_k = fenchelYoungGap (innerₗ H) φ x_k (-lam_k) := by
  simp only [majorizedGap_def, sub_self, inner_zero_right, add_zero,
    ← fy_gap_eq_dcPlus_sub_dcMinus]

/-- Exact identification of `majorizedGap` with `Optimization.dcMajorizer` of `(dcPlus, dcMinus)`
on `WithLp 2 (H × H)`. -/
theorem majorizedGap_eq_dcMajorizer [CompleteSpace H] (φ : H → EReal) (x_k lam_k x lam : H) :
    majorizedGap φ x_k lam_k x lam =
      Optimization.dcMajorizer
        (fun p : WithLp 2 (H × H) ↦ dcPlus φ p.fst p.snd)
        (fun p : WithLp 2 (H × H) ↦ dcMinus p.fst p.snd)
        (gradient (fun p : WithLp 2 (H × H) ↦ dcMinus p.fst p.snd))
        (WithLp.toLp 2 (x_k, lam_k)) (WithLp.toLp 2 (x, lam)) := by
  rw [Optimization.dcMajorizer_def, (hasGradientAt_dcMinus (WithLp.toLp 2 (x_k, lam_k))).gradient]
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
    WithLp.toLp_fst, WithLp.toLp_snd]
  rw [← add_assoc]
  rfl

/-- **Global majorization property**: $D_\phi(x, -\lambda) \le \widehat D^k(x, \lambda)$ for all
$(x, \lambda)$. -/
theorem fenchelYoungGap_le_majorizedGap [CompleteSpace H] (φ : H → EReal) (x_k lam_k x lam : H) :
    fenchelYoungGap (innerₗ H) φ x (-lam) ≤ majorizedGap φ x_k lam_k x lam := by
  rw [fy_gap_eq_dcPlus_sub_dcMinus, majorizedGap_eq_dcMajorizer]
  exact Optimization.dcObj_le_dcMajorizer_gradient convexOn_dcMinus
    (differentiable_dcMinus (WithLp.toLp 2 (x_k, lam_k)))
    (fun p : WithLp 2 (H × H) ↦ dcPlus φ p.fst p.snd) (WithLp.toLp 2 (x, lam))

/-- When $\phi \in \Gamma_0(H)$ and `(dcPlus φ)` is finite at some point, `majorizedGap` belongs
to $\Gamma_0(H \times_2 H)$. -/
theorem inGamma0_majorizedGap [CompleteSpace H] {φ : H → EReal} (hφ : InGamma0 φ)
    (hdom : ∃ x₀ lam₀ : H, φ x₀ ≠ ⊤ ∧ fenchelConjugate (innerₗ H) φ (-lam₀) ≠ ⊤)
    (x_k lam_k : H) :
    InGamma0 (fun p : WithLp 2 (H × H) ↦ majorizedGap φ x_k lam_k p.fst p.snd) := by
  have heq : (fun p : WithLp 2 (H × H) ↦ majorizedGap φ x_k lam_k p.fst p.snd) =
      Optimization.dcMajorizer
        (fun p : WithLp 2 (H × H) ↦ dcPlus φ p.fst p.snd)
        (fun p : WithLp 2 (H × H) ↦ dcMinus p.fst p.snd)
        (gradient (fun p : WithLp 2 (H × H) ↦ dcMinus p.fst p.snd))
        (WithLp.toLp 2 (x_k, lam_k)) := by
    ext p
    exact majorizedGap_eq_dcMajorizer φ x_k lam_k p.fst p.snd
  rw [heq]
  exact Optimization.inGamma0_dcMajorizer (inGamma0_dcPlus hφ hdom) _ _ _

/-- **Appendix A sign-sensitivity theorem (`app:proofs` `L1918`)**: on any nontrivial real Hilbert
space $H$, reversing the sign of the linearized tangent term $-\frac{1}{2}\langle x^k - \lambda^k,
x - \lambda\rangle$ to $+\frac{1}{2}\langle x^k - \lambda^k, x - \lambda\rangle$ violates global
majorization of the Fenchel--Young gap (`< D_φ`). -/
theorem exists_sign_flipped_majorizedGap_violation [Nontrivial H] :
    ∃ (φ : H → EReal) (x_k lam_k x lam : H),
      InGamma0 φ ∧
      dcPlus φ x lam -
          ((dcMinus x_k lam_k -
            ⟪(1 / 2 : ℝ) • (x_k - lam_k), x - x_k⟫_ℝ -
            ⟪-(1 / 2 : ℝ) • (x_k - lam_k), lam - lam_k⟫_ℝ : ℝ) : EReal) <
        fenchelYoungGap (innerₗ H) φ x (-lam) := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  let φ : H → EReal := VariationalAnalysis.halfNormSq
  have hφ : InGamma0 φ := VariationalAnalysis.inGamma0_halfNormSq
  let x_k : H := u
  let lam_k : H := 0
  let x : H := 0
  let lam : H := 0
  have hconj : fenchelConjugate (innerₗ H) φ (-lam) = (0 : EReal) := by
    have h0 := congrFun
      (VariationalAnalysis.fenchelConjugate_coe_mul_halfNormSq (H := H)
        (by norm_num : (0 : ℝ) < 1)) (0 : H)
    simp only [lam, φ, VariationalAnalysis.halfNormSq_apply, neg_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, EReal.coe_zero, inv_one,
      EReal.coe_one, one_mul] at h0 ⊢
    exact h0
  have hplus : dcPlus φ x lam = (0 : EReal) := by
    rw [dcPlus_def, hconj]
    simp [φ, x, lam, VariationalAnalysis.halfNormSq_apply]
  have hgap : fenchelYoungGap (innerₗ H) φ x (-lam) = (0 : EReal) := by
    rw [fy_gap_eq_dcPlus_sub_dcMinus, hplus, dcMinus_def]
    simp [x, lam]
  have hflip : dcPlus φ x lam -
      ((dcMinus x_k lam_k -
        ⟪(1 / 2 : ℝ) • (x_k - lam_k), x - x_k⟫_ℝ -
        ⟪-(1 / 2 : ℝ) • (x_k - lam_k), lam - lam_k⟫_ℝ : ℝ) : EReal) =
      ((-((3 / 4 : ℝ) * ‖u‖ ^ 2) : ℝ) : EReal) := by
    rw [hplus, dcMinus_def]
    have h1 : x_k - lam_k = u := by simp [x_k, lam_k]
    have h2 : x - x_k = -u := by simp [x, x_k]
    have h3 : lam - lam_k = 0 := by simp [lam, lam_k]
    rw [h1, h2, h3, inner_zero_right, sub_zero, inner_neg_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ← EReal.coe_zero, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    ring
  refine ⟨φ, x_k, lam_k, x, lam, hφ, ?_⟩
  rw [hflip, hgap, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  have hupos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hu)
  linarith

end SingleFollower

end DCDecomposition

end Papers.arxiv_2607_03359
